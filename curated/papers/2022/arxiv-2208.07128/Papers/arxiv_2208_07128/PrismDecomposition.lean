module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aman Timalsina, Matthew G. Knepley,
   "Tetrahedralization of a Hexahedral Mesh", arXiv:2208.07128 (v1),
   https://arxiv.org/abs/2208.07128. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07128.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triangular Prism Decomposition and Degenerate Configuration Classification

This module formalizes the triangular prism tetrahedralization theory of Section 2.1.1 of
Timalsina and Knepley, *Tetrahedralization of a Hexahedral Mesh* (`arXiv:2208.07128v1`), under
standard Lean axioms:

1. **Summit-Vertex Proof of the Meeting-Cuts Necessary Condition**:
   - In any tetrahedral decomposition of the triangular prism, a tetrahedron $T$ covering one of
     the triangular bases `prismTriBase b` has a unique opposite summit vertex $s = (i_s, !b)$ on
     `prismTriBase (!b)` (`exists_summit_of_prismTriBase_subset`).
   - Of the three edges connecting the base vertices $u, v, x \in \mathrm{prismTriBase}(b)$ to the
     summit $s$, the vertical edge $\{(i_s, b), (i_s, !b)\}$ is the unique original prism edge,
     while the other two edges $\{u, s\}$ and $\{v, s\}$ must belong to `prismConfigCuts c` and
     meet at the common summit vertex $s$ (`two_cuts_meet_at_summit_of_base_tet`,
     `prismCutsMeetAtVertex_of_base_tet`, `prismCutsMeetAtVertex_of_decomposition`).
2. **Characterization of Degenerate Prism Configurations (`RRR` and `FFF`)**:
   - At least two exterior face cuts meet at a prism vertex if and only if the configuration is not
     all-rising (`RRR`) or all-falling (`FFF`) (`prismCutsMeetAtVertex_iff_not_degenerate`).
   - For the degenerate configurations `prismConfigRRR` and `prismConfigFFF`, the 12-edge graph of
     allowed edges is $K_4$-free (`no_four_clique_of_isDegenerate`), so no tetrahedral
     decomposition exists (`isEmpty_prismTetDecomposition_of_isDegenerate`).
   - Combinatorially, exactly 6 of the 8 face-cut configurations of a triangular prism are valid
     (`card_validPrismCutConfigs`).
3. **Explicit Canonical 3-Tetrahedron Decompositions for All 6 Valid Configurations**:
   - Each of the 6 non-degenerate configurations corresponds to a total ordering $(i_0, i_1, i_2)$
     of the 3 base indices $\mathrm{Fin}\, 3$ (`prismConfigOrder`), yielding a maximal chain of 3
     tetrahedra `canonicalPrismTets c` in $\Delta^2 \times \Delta^1$.
   - Using explicit 2D base barycentric coordinates `prismBaseBaryCoord` and 3D tetrahedral
     barycentric coordinates `prismChainBary1`, `prismChainBary2`, `prismChainBary3`, we prove
     affine independence, pairwise face-intersection compatibility, and full geometric coverage of
     `unitPrismSet`, constructing `canonicalPrismDecomposition` and establishing the main
     equivalences `nonempty_prismTetDecomposition_iff_not_isDegenerate` and
     `nonempty_prismTetDecomposition_iff_cutsMeetAtVertex`.

## Source correspondence
- Section 2.1.1, Figure 1,
  Figure 2, Observation 2.1,
  Figure 3, and Figure 4.
-/

public section

namespace Papers.arxiv_2208_07128

open Finset Set

/-! ### 1. Summit-Vertex Proof of the Meeting-Cuts Necessary Condition -/

/-- Both triangular bases `prismTriBase false` and `prismTriBase true` belong to the boundary
triangles of the split prism under any face-cut configuration `c`. -/
theorem prismTriBase_mem_prismBoundaryTriangles (c : PrismCutConfig) (b : Bool) :
    prismTriBase b ∈ prismBoundaryTriangles c := by
  revert c b
  decide

/-- A prism vertex $v = (i, b')$ lies on `prismTriBase b` if and only if its vertical coordinate
flag $b'$ equals $b$. -/
@[simp]
theorem mem_prismTriBase_iff {b : Bool} {v : PrismVertex} :
    v ∈ prismTriBase b ↔ v.2 = b := by
  rcases v with ⟨i, b'⟩
  fin_cases i <;> cases b <;> cases b' <;> decide

private theorem exists_summit_aux :
    ∀ (T : Finset PrismVertex) (b : Bool),
      T.card = 4 → prismTriBase b ⊆ T →
      (∃ i_s : Fin 3, (i_s, !b) ∈ T ∧ ∀ j : Fin 3, (j, !b) ∈ T → j = i_s) ∧
        (∃ i_s : Fin 3, T = insert (i_s, !b) (prismTriBase b)) := by
  decide

/-- Every 4-vertex subset $T \subseteq \mathrm{PrismVertex}$ containing `prismTriBase b` has a
unique summit vertex $s = (i_s, !b)$ on the opposite triangular base `prismTriBase (!b)`. -/
theorem exists_summit_of_prismTriBase_subset {T : Finset PrismVertex} {b : Bool}
    (hcard : T.card = 4) (hbase : prismTriBase b ⊆ T) :
    ∃! i_s : Fin 3, (i_s, !b) ∈ T :=
  (exists_summit_aux T b hcard hbase).1

/-- Every 4-vertex subset $T \subseteq \mathrm{PrismVertex}$ containing `prismTriBase b` is equal
to `insert (i_s, !b) (prismTriBase b)` for its summit index $i_s \in \mathrm{Fin}\, 3$. -/
theorem eq_insert_summit_of_prismTriBase_subset {T : Finset PrismVertex} {b : Bool}
    (hcard : T.card = 4) (hbase : prismTriBase b ⊆ T) :
    ∃ i_s : Fin 3, T = insert (i_s, !b) (prismTriBase b) :=
  (exists_summit_aux T b hcard hbase).2

/-- Every edge connecting a vertex $(j, b)$ on `prismTriBase b` to a vertex $(i_s, !b)$ on the
opposite base `prismTriBase (!b)` has cardinality 2. -/
theorem card_base_to_summit_edge (j i_s : Fin 3) (b : Bool) :
    ({(j, b), (i_s, !b)} : Finset PrismVertex).card = 2 := by
  revert j i_s b
  decide

/-- The vertical edge connecting $(i_s, b)$ to $(i_s, !b)$ is one of the 9 original prism edges. -/
theorem vertical_edge_mem_prismOrigEdges (i_s : Fin 3) (b : Bool) :
    ({(i_s, b), (i_s, !b)} : Finset PrismVertex) ∈ prismOrigEdges := by
  revert i_s b
  decide

/-- An edge connecting $(j, b)$ on `prismTriBase b` to the summit $(i_s, !b)$ on the opposite base
belongs to `prismOrigEdges` if and only if $j = i_s$ (the unique vertical prism edge incident to
the summit). -/
@[simp]
theorem base_to_summit_mem_prismOrigEdges_iff (j i_s : Fin 3) (b : Bool) :
    ({(j, b), (i_s, !b)} : Finset PrismVertex) ∈ prismOrigEdges ↔ j = i_s := by
  revert j i_s b
  decide

/-- For any base vertex $(j, b)$ with $j \neq i_s$, the edge connecting $(j, b)$ to the summit
$(i_s, !b)$ is not an original prism edge. -/
theorem base_to_summit_notMem_prismOrigEdges {j i_s : Fin 3} (hj : j ≠ i_s) (b : Bool) :
    ({(j, b), (i_s, !b)} : Finset PrismVertex) ∉ prismOrigEdges := by
  rw [base_to_summit_mem_prismOrigEdges_iff]
  exact hj

/-- Any allowed prism edge that is not one of the 9 original prism edges must be one of the 3
chosen exterior diagonal face cuts in `prismConfigCuts c`. -/
theorem mem_prismConfigCuts_of_mem_allowed_of_notMem_orig {c : PrismCutConfig}
    {e : Finset PrismVertex} (ha : e ∈ prismAllowedEdges c) (ho : e ∉ prismOrigEdges) :
    e ∈ prismConfigCuts c :=
  (Finset.mem_union.mp ha).resolve_left ho

/-- Two distinct exterior face cuts in `prismConfigCuts c` that share a common vertex witness
`prismCutsMeetAtVertex c`. -/
theorem prismCutsMeetAtVertex_of_two_configCuts {c : PrismCutConfig}
    {e₁ e₂ : Finset PrismVertex} {s : PrismVertex}
    (he₁ : e₁ ∈ prismConfigCuts c) (he₂ : e₂ ∈ prismConfigCuts c)
    (hne : e₁ ≠ e₂) (hs₁ : s ∈ e₁) (hs₂ : s ∈ e₂) :
    prismCutsMeetAtVertex c := by
  rcases Finset.mem_image.mp he₁ with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp he₂ with ⟨j, _, rfl⟩
  refine ⟨i, j, fun hij ↦ hne (hij ▸ rfl), ⟨s, Finset.mem_inter.mpr ⟨hs₁, hs₂⟩⟩⟩

/-- In any 4-vertex tetrahedron $T \subseteq \mathrm{PrismVertex}$ containing `prismTriBase b`
whose 2-element edges belong to `prismAllowedEdges c`, the unique summit vertex $s = (i_s, !b)$ on
the opposite base is connected to the two non-vertical base vertices $u = (i_s + 1, b)$ and
$v = (i_s + 2, b)$ by two distinct exterior face cuts in `prismConfigCuts c` meeting at $s$. -/
theorem two_cuts_meet_at_summit_of_base_tet {c : PrismCutConfig} {T : Finset PrismVertex}
    {b : Bool} (hcard : T.card = 4) (hbase : prismTriBase b ⊆ T)
    (hedges : ∀ e ⊆ T, e.card = 2 → e ∈ prismAllowedEdges c) :
    ∃ i_s : Fin 3, (i_s, !b) ∈ T ∧
      ({(i_s + 1, b), (i_s, !b)} : Finset PrismVertex) ∈ prismConfigCuts c ∧
      ({(i_s + 2, b), (i_s, !b)} : Finset PrismVertex) ∈ prismConfigCuts c := by
  rcases eq_insert_summit_of_prismTriBase_subset hcard hbase with ⟨i_s, rfl⟩
  have hne1 : i_s + 1 ≠ i_s := by
    fin_cases i_s <;> decide
  have hne2 : i_s + 2 ≠ i_s := by
    fin_cases i_s <;> decide
  have hs : (i_s, !b) ∈ insert (i_s, !b) (prismTriBase b) := Finset.mem_insert_self _ _
  have hu : (i_s + 1, b) ∈ insert (i_s, !b) (prismTriBase b) :=
    Finset.mem_insert_of_mem (mem_prismTriBase_iff.mpr rfl)
  have hv : (i_s + 2, b) ∈ insert (i_s, !b) (prismTriBase b) :=
    Finset.mem_insert_of_mem (mem_prismTriBase_iff.mpr rfl)
  have hus_sub : ({(i_s + 1, b), (i_s, !b)} : Finset PrismVertex) ⊆
      insert (i_s, !b) (prismTriBase b) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hu
    · exact hs
  have hvs_sub : ({(i_s + 2, b), (i_s, !b)} : Finset PrismVertex) ⊆
      insert (i_s, !b) (prismTriBase b) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hv
    · exact hs
  have hus_allow := hedges _ hus_sub (card_base_to_summit_edge (i_s + 1) i_s b)
  have hvs_allow := hedges _ hvs_sub (card_base_to_summit_edge (i_s + 2) i_s b)
  have hus_cut := mem_prismConfigCuts_of_mem_allowed_of_notMem_orig hus_allow
    (base_to_summit_notMem_prismOrigEdges hne1 b)
  have hvs_cut := mem_prismConfigCuts_of_mem_allowed_of_notMem_orig hvs_allow
    (base_to_summit_notMem_prismOrigEdges hne2 b)
  exact ⟨i_s, hs, hus_cut, hvs_cut⟩

/-- If a 4-vertex tetrahedron $T \subseteq \mathrm{PrismVertex}$ is adjacent to a triangular base
`prismTriBase b` and all 2-element edges of $T$ belong to `prismAllowedEdges c`, then at least two
exterior face cuts of `c` meet at the summit vertex of $T$. -/
theorem prismCutsMeetAtVertex_of_base_tet {c : PrismCutConfig} {T : Finset PrismVertex}
    {b : Bool} (hcard : T.card = 4) (hbase : prismTriBase b ⊆ T)
    (hedges : ∀ e ⊆ T, e.card = 2 → e ∈ prismAllowedEdges c) :
    prismCutsMeetAtVertex c := by
  rcases two_cuts_meet_at_summit_of_base_tet hcard hbase hedges with
    ⟨i_s, _, hus_cut, hvs_cut⟩
  have hne : ({(i_s + 1, b), (i_s, !b)} : Finset PrismVertex) ≠
      ({(i_s + 2, b), (i_s, !b)} : Finset PrismVertex) := by
    fin_cases i_s <;> cases b <;> decide
  have hs1 : (i_s, !b) ∈ ({(i_s + 1, b), (i_s, !b)} : Finset PrismVertex) := by simp
  have hs2 : (i_s, !b) ∈ ({(i_s + 2, b), (i_s, !b)} : Finset PrismVertex) := by simp
  exact prismCutsMeetAtVertex_of_two_configCuts hus_cut hvs_cut hne hs1 hs2

/-- In any tetrahedral decomposition of a triangular prism conforming to face-cut configuration
`c`, at least two exterior face cuts of `c` must meet at a common prism vertex. -/
theorem prismCutsMeetAtVertex_of_decomposition {c : PrismCutConfig}
    (D : PrismTetDecomposition c) :
    prismCutsMeetAtVertex c := by
  rcases D.boundary_covered (prismTriBase false)
    (prismTriBase_mem_prismBoundaryTriangles c false) with ⟨T, hT, hbase⟩
  exact prismCutsMeetAtVertex_of_base_tet (D.card_eq_four T hT) hbase (D.edges_allowed T hT)

/-! ### 2. Characterization of Degenerate Configurations (`RRR` and `FFF`) -/

/-- At least two exterior face cuts of a prism configuration `c` meet at a common vertex if and
only if `c` is not degenerate (`c ≠ prismConfigRRR` and `c ≠ prismConfigFFF`). -/
theorem prismCutsMeetAtVertex_iff_not_degenerate (c : PrismCutConfig) :
    prismCutsMeetAtVertex c ↔ ¬IsDegeneratePrismConfig c := by
  revert c
  decide

/-- In the all-rising configuration `prismConfigRRR`, no two exterior face cuts meet at a common
prism vertex. -/
theorem not_prismCutsMeetAtVertex_RRR : ¬prismCutsMeetAtVertex prismConfigRRR := by
  decide

/-- In the all-falling configuration `prismConfigFFF`, no two exterior face cuts meet at a common
prism vertex. -/
theorem not_prismCutsMeetAtVertex_FFF : ¬prismCutsMeetAtVertex prismConfigFFF := by
  decide

/-- In the all-rising configuration `prismConfigRRR`, the 12-edge graph of allowed prism edges is
$K_4$-free: no 4-element subset of `PrismVertex` has all $\binom{4}{2} = 6$ of its 2-element edges
in `prismAllowedEdges prismConfigRRR`. -/
theorem no_four_clique_prismConfigRRR (T : Finset PrismVertex) (hcard : T.card = 4) :
    ¬(∀ e ⊆ T, e.card = 2 → e ∈ prismAllowedEdges prismConfigRRR) := by
  revert T hcard
  decide

/-- In the all-falling configuration `prismConfigFFF`, the 12-edge graph of allowed prism edges is
$K_4$-free: no 4-element subset of `PrismVertex` has all $\binom{4}{2} = 6$ of its 2-element edges
in `prismAllowedEdges prismConfigFFF`. -/
theorem no_four_clique_prismConfigFFF (T : Finset PrismVertex) (hcard : T.card = 4) :
    ¬(∀ e ⊆ T, e.card = 2 → e ∈ prismAllowedEdges prismConfigFFF) := by
  revert T hcard
  decide

/-- For any degenerate prism configuration (`RRR` or `FFF`), no 4-element subset of `PrismVertex`
has all 6 of its 2-element edges in `prismAllowedEdges c`. -/
theorem no_four_clique_of_isDegenerate {c : PrismCutConfig} (hc : IsDegeneratePrismConfig c)
    (T : Finset PrismVertex) (hcard : T.card = 4) :
    ¬(∀ e ⊆ T, e.card = 2 → e ∈ prismAllowedEdges c) := by
  rcases hc with rfl | rfl
  · exact no_four_clique_prismConfigRRR T hcard
  · exact no_four_clique_prismConfigFFF T hcard

/-- Any prism face-cut configuration `c` admitting a tetrahedral decomposition is non-degenerate. -/
theorem not_isDegenerate_of_decomposition {c : PrismCutConfig}
    (D : PrismTetDecomposition c) :
    ¬IsDegeneratePrismConfig c :=
  (prismCutsMeetAtVertex_iff_not_degenerate c).mp (prismCutsMeetAtVertex_of_decomposition D)

/-- No valid 3-tetrahedron decomposition of the prism exists for a degenerate face-cut
configuration (`RRR` or `FFF`). -/
theorem isEmpty_prismTetDecomposition_of_isDegenerate {c : PrismCutConfig}
    (hc : IsDegeneratePrismConfig c) :
    IsEmpty (PrismTetDecomposition c) :=
  ⟨fun D ↦ not_isDegenerate_of_decomposition D hc⟩

/-- Exactly 2 of the 8 prism face-cut configurations are degenerate (`RRR` and `FFF`). -/
theorem card_degeneratePrismCutConfigs :
    (Finset.univ.filter (fun c : PrismCutConfig ↦ IsDegeneratePrismConfig c)).card = 2 := by
  decide

/-- Exactly 6 of the 8 prism face-cut configurations are non-degenerate (valid). -/
theorem card_validPrismCutConfigs :
    (Finset.univ.filter (fun c : PrismCutConfig ↦ ¬IsDegeneratePrismConfig c)).card = 6 := by
  decide

/-- Equivalently, exactly 6 of the 8 prism face-cut configurations have at least two exterior face
cuts meeting at a common vertex. -/
theorem card_prismCutsMeetAtVertexConfigs :
    (Finset.univ.filter (fun c : PrismCutConfig ↦ prismCutsMeetAtVertex c)).card = 6 := by
  decide

/-! ### 3. Explicit Canonical 3-Tetrahedron Decompositions for All 6 Valid Configurations -/

/-- Total ordering $(i_0, i_1, i_2)$ of the three prism base indices $\mathrm{Fin}\, 3$ induced by
a face-cut configuration `c : PrismCutConfig`:
- On quadrilateral face $k$ (connecting $k$ to $k + 1$), a `.rising` cut $\{(k, \mathrm{false}),
  (k + 1, \mathrm{true})\}$ orders $k$ before $k + 1$, whereas a `.falling` cut
  $\{(k, \mathrm{true}), (k + 1, \mathrm{false})\}$ orders $k + 1$ before $k$.
- The 6 acyclic orientations of the 3-cycle $0 \to 1 \to 2 \to 0$ (the 6 non-degenerate
  configurations) biject with the $3! = 6$ permutations of $(0, 1, 2)$. -/
def prismConfigOrder (c : PrismCutConfig) : Fin 3 × Fin 3 × Fin 3 :=
  match c 0, c 1, c 2 with
  | .rising, .rising, .falling => (0, 1, 2)
  | .falling, .rising, .rising => (1, 2, 0)
  | .rising, .falling, .rising => (2, 0, 1)
  | .rising, .falling, .falling => (0, 2, 1)
  | .falling, .rising, .falling => (1, 0, 2)
  | .falling, .falling, .rising => (2, 1, 0)
  | .rising, .rising, .rising => (0, 1, 2)
  | .falling, .falling, .falling => (0, 1, 2)

private theorem prismConfigOrder_pairwise_ne_aux (c : PrismCutConfig) :
    (prismConfigOrder c).1 ≠ (prismConfigOrder c).2.1 ∧
    (prismConfigOrder c).1 ≠ (prismConfigOrder c).2.2 ∧
    (prismConfigOrder c).2.1 ≠ (prismConfigOrder c).2.2 := by
  revert c
  decide

/-- For every `c : PrismCutConfig`, the three indices `(i₀, i₁, i₂) = prismConfigOrder c` are
pairwise distinct. -/
theorem prismConfigOrder_pairwise_ne (c : PrismCutConfig) :
    (prismConfigOrder c).1 ≠ (prismConfigOrder c).2.1 ∧
    (prismConfigOrder c).1 ≠ (prismConfigOrder c).2.2 ∧
    (prismConfigOrder c).2.1 ≠ (prismConfigOrder c).2.2 :=
  prismConfigOrder_pairwise_ne_aux c

/-- The first tetrahedron in the 3-simplex product chain of $\Delta^2 \times \Delta^1$ for base
ordering $(i_0, i_1, i_2)$, sharing the bottom triangular base `prismTriBase false` and summit
$(i_2, \mathrm{true})$. -/
def prismChainTet1 (i₀ i₁ i₂ : Fin 3) : Finset PrismVertex :=
  {(i₀, false), (i₁, false), (i₂, false), (i₂, true)}

/-- The middle tetrahedron in the 3-simplex product chain of $\Delta^2 \times \Delta^1$ for base
ordering $(i_0, i_1, i_2)$, with two bottom vertices $(i_0, \mathrm{false}), (i_1, \mathrm{false})$
and two top vertices $(i_1, \mathrm{true}), (i_2, \mathrm{true})$. -/
def prismChainTet2 (i₀ i₁ i₂ : Fin 3) : Finset PrismVertex :=
  {(i₀, false), (i₁, false), (i₁, true), (i₂, true)}

/-- The third tetrahedron in the 3-simplex product chain of $\Delta^2 \times \Delta^1$ for base
ordering $(i_0, i_1, i_2)$, sharing the top triangular base `prismTriBase true` and summit
$(i_0, \mathrm{false})$. -/
def prismChainTet3 (i₀ i₁ i₂ : Fin 3) : Finset PrismVertex :=
  {(i₀, false), (i₀, true), (i₁, true), (i₂, true)}

/-- The 3 tetrahedra forming the canonical decomposition of the triangular prism under face-cut
configuration `c`. -/
def canonicalPrismTets (c : PrismCutConfig) : Finset (Finset PrismVertex) :=
  let (i₀, i₁, i₂) := prismConfigOrder c
  {prismChainTet1 i₀ i₁ i₂, prismChainTet2 i₀ i₁ i₂, prismChainTet3 i₀ i₁ i₂}

private theorem card_canonicalPrismTets_aux (c : PrismCutConfig) :
    (canonicalPrismTets c).card = 3 := by
  revert c
  decide

@[simp]
theorem card_canonicalPrismTets (c : PrismCutConfig) :
    (canonicalPrismTets c).card = 3 :=
  card_canonicalPrismTets_aux c

private theorem card_eq_four_canonicalPrismTets_aux :
    ∀ c : PrismCutConfig, ∀ T ∈ canonicalPrismTets c, T.card = 4 := by
  decide

theorem card_eq_four_of_mem_canonicalPrismTets {c : PrismCutConfig} {T : Finset PrismVertex}
    (hT : T ∈ canonicalPrismTets c) :
    T.card = 4 :=
  card_eq_four_canonicalPrismTets_aux c T hT

private theorem edges_allowed_canonicalPrismTets_aux :
    ∀ c : PrismCutConfig, ¬IsDegeneratePrismConfig c →
      ∀ T ∈ canonicalPrismTets c, ∀ e ⊆ T, e.card = 2 → e ∈ prismAllowedEdges c := by
  decide

theorem edges_allowed_canonicalPrismTets {c : PrismCutConfig} (hc : ¬IsDegeneratePrismConfig c) :
    ∀ T ∈ canonicalPrismTets c, ∀ e ⊆ T, e.card = 2 → e ∈ prismAllowedEdges c :=
  edges_allowed_canonicalPrismTets_aux c hc

private theorem boundary_covered_canonicalPrismTets_aux :
    ∀ c : PrismCutConfig, ¬IsDegeneratePrismConfig c →
      ∀ B ∈ prismBoundaryTriangles c, ∃ T ∈ canonicalPrismTets c, B ⊆ T := by
  decide

theorem boundary_covered_canonicalPrismTets {c : PrismCutConfig}
    (hc : ¬IsDegeneratePrismConfig c) :
    ∀ B ∈ prismBoundaryTriangles c, ∃ T ∈ canonicalPrismTets c, B ⊆ T :=
  boundary_covered_canonicalPrismTets_aux c hc

/-! ### 4. Barycentric Coordinate Machinery on the Reference Triangular Prism -/

private theorem fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide

private theorem fin3_perm_eq {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    (i₀ = 0 ∧ i₁ = 1 ∧ i₂ = 2) ∨
    (i₀ = 0 ∧ i₁ = 2 ∧ i₂ = 1) ∨
    (i₀ = 1 ∧ i₁ = 0 ∧ i₂ = 2) ∨
    (i₀ = 1 ∧ i₁ = 2 ∧ i₂ = 0) ∨
    (i₀ = 2 ∧ i₁ = 0 ∧ i₂ = 1) ∨
    (i₀ = 2 ∧ i₁ = 1 ∧ i₂ = 0) := by
  revert i₀ i₁ i₂ h01 h02 h12
  decide

/-- Two-dimensional barycentric coordinate $L_i(x)$ of the vertical projection $(x_0, x_1)$ with
respect to vertex $i \in \mathrm{Fin}\, 3$ of the reference base triangle
$\{(0, 0), (1, 0), (1, 1)\}$:
$L_0(x) = 1 - x_0$, $L_1(x) = x_0 - x_1$, and $L_2(x) = x_1$. -/
def prismBaseBaryCoord (i : Fin 3) (x : Euclid3) : ℝ :=
  match i with
  | 0 => 1 - x 0
  | 1 => x 0 - x 1
  | 2 => x 1

@[simp]
theorem prismBaseBaryCoord_zero (x : Euclid3) : prismBaseBaryCoord 0 x = 1 - x 0 := by
  simp [prismBaseBaryCoord]

@[simp]
theorem prismBaseBaryCoord_one (x : Euclid3) : prismBaseBaryCoord 1 x = x 0 - x 1 := by
  simp [prismBaseBaryCoord]

@[simp]
theorem prismBaseBaryCoord_two (x : Euclid3) : prismBaseBaryCoord 2 x = x 1 := by
  simp [prismBaseBaryCoord]

/-- The three 2D base barycentric coordinates sum to $1$ at every point $x \in \mathbb{R}^3$. -/
theorem prismBaseBaryCoord_sum (x : Euclid3) :
    prismBaseBaryCoord 0 x + prismBaseBaryCoord 1 x + prismBaseBaryCoord 2 x = 1 := by
  simp only [prismBaseBaryCoord_zero, prismBaseBaryCoord_one, prismBaseBaryCoord_two]
  ring

/-- For any permutation $(i_0, i_1, i_2)$ of $\mathrm{Fin}\, 3$, the 2D base barycentric
coordinates $L_{i_0}(x) + L_{i_1}(x) + L_{i_2}(x)$ sum to $1$. -/
theorem prismBaseBaryCoord_perm_sum {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (x : Euclid3) :
    prismBaseBaryCoord i₀ x + prismBaseBaryCoord i₁ x + prismBaseBaryCoord i₂ x = 1 := by
  rcases fin3_perm_eq h01 h02 h12 with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (dsimp [prismBaseBaryCoord]; ring)

/-- A point $x \in \mathbb{R}^3$ belongs to `unitPrismSet` if and only if its three 2D base
barycentric coordinates are nonnegative and $0 \le x_2 \le 1$. -/
theorem mem_unitPrismSet_iff_baryCoord {x : Euclid3} :
    x ∈ unitPrismSet ↔
      (∀ i : Fin 3, 0 ≤ prismBaseBaryCoord i x) ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 := by
  rw [mem_unitPrismSet]
  constructor
  · rintro ⟨hx1, hx10, hx0, hx2, hx21⟩
    refine ⟨fun i ↦ ?_, hx2, hx21⟩
    rcases fin3_eq i with rfl | rfl | rfl <;>
      dsimp [prismBaseBaryCoord] <;>
      linarith
  · rintro ⟨hb, hx2, hx21⟩
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    simp only [prismBaseBaryCoord_zero, prismBaseBaryCoord_one, prismBaseBaryCoord_two] at h0 h1 h2
    refine ⟨by linarith, by linarith, by linarith, hx2, hx21⟩

/-- Barycentric coordinate of $v \in \mathrm{PrismVertex}$ at $x \in \mathrm{Euclid3}$ with respect
to the first chain tetrahedron
$T_1 = \{(i_0, \mathrm{false}), (i_1, \mathrm{false}), (i_2, \mathrm{false}),
(i_2, \mathrm{true})\}$. -/
def prismChainBary1 (i₀ i₁ i₂ : Fin 3) (x : Euclid3) (v : PrismVertex) : ℝ :=
  if v = (i₀, false) then prismBaseBaryCoord i₀ x
  else if v = (i₁, false) then prismBaseBaryCoord i₁ x
  else if v = (i₂, false) then prismBaseBaryCoord i₂ x - x 2
  else if v = (i₂, true) then x 2
  else 0

/-- Barycentric coordinate of $v \in \mathrm{PrismVertex}$ at $x \in \mathrm{Euclid3}$ with respect
to the second chain tetrahedron
$T_2 = \{(i_0, \mathrm{false}), (i_1, \mathrm{false}), (i_1, \mathrm{true}),
(i_2, \mathrm{true})\}$. -/
def prismChainBary2 (i₀ i₁ i₂ : Fin 3) (x : Euclid3) (v : PrismVertex) : ℝ :=
  if v = (i₀, false) then prismBaseBaryCoord i₀ x
  else if v = (i₁, false) then prismBaseBaryCoord i₁ x + prismBaseBaryCoord i₂ x - x 2
  else if v = (i₁, true) then x 2 - prismBaseBaryCoord i₂ x
  else if v = (i₂, true) then prismBaseBaryCoord i₂ x
  else 0

/-- Barycentric coordinate of $v \in \mathrm{PrismVertex}$ at $x \in \mathrm{Euclid3}$ with respect
to the third chain tetrahedron
$T_3 = \{(i_0, \mathrm{false}), (i_0, \mathrm{true}), (i_1, \mathrm{true}),
(i_2, \mathrm{true})\}$. -/
def prismChainBary3 (i₀ i₁ i₂ : Fin 3) (x : Euclid3) (v : PrismVertex) : ℝ :=
  if v = (i₀, false) then 1 - x 2
  else if v = (i₀, true) then x 2 - prismBaseBaryCoord i₁ x - prismBaseBaryCoord i₂ x
  else if v = (i₁, true) then prismBaseBaryCoord i₁ x
  else if v = (i₂, true) then prismBaseBaryCoord i₂ x
  else 0

private theorem sum_prismVertex (f : PrismVertex → ℝ) :
    ∑ u : PrismVertex, f u =
      f (0, false) + f (0, true) + f (1, false) + f (1, true) + f (2, false) + f (2, true) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_bool]
  ring

private theorem prismEmbed_coord_values :
    prismEmbed (0, false) 0 = 0 ∧ prismEmbed (0, true) 0 = 0 ∧
    prismEmbed (1, false) 0 = 1 ∧ prismEmbed (1, true) 0 = 1 ∧
    prismEmbed (2, false) 0 = 1 ∧ prismEmbed (2, true) 0 = 1 ∧
    prismEmbed (0, false) 1 = 0 ∧ prismEmbed (0, true) 1 = 0 ∧
    prismEmbed (1, false) 1 = 0 ∧ prismEmbed (1, true) 1 = 0 ∧
    prismEmbed (2, false) 1 = 1 ∧ prismEmbed (2, true) 1 = 1 ∧
    prismEmbed (0, false) 2 = 0 ∧ prismEmbed (0, true) 2 = 1 ∧
    prismEmbed (1, false) 2 = 0 ∧ prismEmbed (1, true) 2 = 1 ∧
    prismEmbed (2, false) 2 = 0 ∧ prismEmbed (2, true) 2 = 1 := by
  simp

private theorem sum_prismEmbed_apply (w : PrismVertex → ℝ) (k : Fin 3) :
    (∑ u : PrismVertex, w u • prismEmbed u) k =
      w (0, false) * prismEmbed (0, false) k + w (0, true) * prismEmbed (0, true) k +
      w (1, false) * prismEmbed (1, false) k + w (1, true) * prismEmbed (1, true) k +
      w (2, false) * prismEmbed (2, false) k + w (2, true) * prismEmbed (2, true) k := by
  rw [euclid3_sum_apply, sum_prismVertex]
  simp only [PiLp.smul_apply, smul_eq_mul]

private theorem sum_prismEmbed_coord0 (w : PrismVertex → ℝ) :
    (∑ u : PrismVertex, w u • prismEmbed u) 0 =
      w (1, false) + w (1, true) + w (2, false) + w (2, true) := by
  rcases prismEmbed_coord_values with
    ⟨h00, h01, h10, h11, h20, h21, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rw [sum_prismEmbed_apply, h00, h01, h10, h11, h20, h21]
  ring

private theorem sum_prismEmbed_coord1 (w : PrismVertex → ℝ) :
    (∑ u : PrismVertex, w u • prismEmbed u) 1 =
      w (2, false) + w (2, true) := by
  rcases prismEmbed_coord_values with
    ⟨_, _, _, _, _, _, h00, h01, h10, h11, h20, h21, _, _, _, _, _, _⟩
  rw [sum_prismEmbed_apply, h00, h01, h10, h11, h20, h21]
  ring

private theorem sum_prismEmbed_coord2 (w : PrismVertex → ℝ) :
    (∑ u : PrismVertex, w u • prismEmbed u) 2 =
      w (0, true) + w (1, true) + w (2, true) := by
  rcases prismEmbed_coord_values with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h00, h01, h10, h11, h20, h21⟩
  rw [sum_prismEmbed_apply, h00, h01, h10, h11, h20, h21]
  ring

/-! #### Support, Partition of Unity, and Reconstruction for `prismChainBary1..3` -/

private theorem prismChainBary1_eq_zero_of_notMem (i₀ i₁ i₂ : Fin 3) (x : Euclid3)
    {v : PrismVertex} (hv : v ∉ prismChainTet1 i₀ i₁ i₂) :
    prismChainBary1 i₀ i₁ i₂ x v = 0 := by
  simp only [prismChainTet1, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  rcases hv with ⟨h1, h2, h3, h4⟩
  simp [prismChainBary1, h1, h2, h3, h4]

private theorem prismChainBary2_eq_zero_of_notMem (i₀ i₁ i₂ : Fin 3) (x : Euclid3)
    {v : PrismVertex} (hv : v ∉ prismChainTet2 i₀ i₁ i₂) :
    prismChainBary2 i₀ i₁ i₂ x v = 0 := by
  simp only [prismChainTet2, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  rcases hv with ⟨h1, h2, h3, h4⟩
  simp [prismChainBary2, h1, h2, h3, h4]

private theorem prismChainBary3_eq_zero_of_notMem (i₀ i₁ i₂ : Fin 3) (x : Euclid3)
    {v : PrismVertex} (hv : v ∉ prismChainTet3 i₀ i₁ i₂) :
    prismChainBary3 i₀ i₁ i₂ x v = 0 := by
  simp only [prismChainTet3, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  rcases hv with ⟨h1, h2, h3, h4⟩
  simp [prismChainBary3, h1, h2, h3, h4]

private theorem sum_prismChainBary1 {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (x : Euclid3) :
    ∑ v : PrismVertex, prismChainBary1 i₀ i₁ i₂ x v = 1 := by
  rw [sum_prismVertex]
  rcases fin3_perm_eq h01 h02 h12 with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (dsimp [prismChainBary1, prismBaseBaryCoord]; ring)

private theorem sum_prismChainBary2 {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (x : Euclid3) :
    ∑ v : PrismVertex, prismChainBary2 i₀ i₁ i₂ x v = 1 := by
  rw [sum_prismVertex]
  rcases fin3_perm_eq h01 h02 h12 with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (dsimp [prismChainBary2, prismBaseBaryCoord]; ring)

private theorem sum_prismChainBary3 {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (x : Euclid3) :
    ∑ v : PrismVertex, prismChainBary3 i₀ i₁ i₂ x v = 1 := by
  rw [sum_prismVertex]
  rcases fin3_perm_eq h01 h02 h12 with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (dsimp [prismChainBary3, prismBaseBaryCoord]; ring)

private theorem eval_prismChainBary1 {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (x : Euclid3) :
    ∑ v : PrismVertex, prismChainBary1 i₀ i₁ i₂ x v • prismEmbed v = x := by
  apply euclid3_ext
  · rw [sum_prismEmbed_coord0]
    rcases fin3_perm_eq h01 h02 h12 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (dsimp [prismChainBary1, prismBaseBaryCoord]; ring)
  · rw [sum_prismEmbed_coord1]
    rcases fin3_perm_eq h01 h02 h12 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (dsimp [prismChainBary1, prismBaseBaryCoord]; ring)
  · rw [sum_prismEmbed_coord2]
    rcases fin3_perm_eq h01 h02 h12 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (dsimp [prismChainBary1, prismBaseBaryCoord]; ring)

private theorem eval_prismChainBary2 {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (x : Euclid3) :
    ∑ v : PrismVertex, prismChainBary2 i₀ i₁ i₂ x v • prismEmbed v = x := by
  apply euclid3_ext
  · rw [sum_prismEmbed_coord0]
    rcases fin3_perm_eq h01 h02 h12 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (dsimp [prismChainBary2, prismBaseBaryCoord]; ring)
  · rw [sum_prismEmbed_coord1]
    rcases fin3_perm_eq h01 h02 h12 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (dsimp [prismChainBary2, prismBaseBaryCoord]; ring)
  · rw [sum_prismEmbed_coord2]
    rcases fin3_perm_eq h01 h02 h12 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (dsimp [prismChainBary2, prismBaseBaryCoord]; ring)

private theorem eval_prismChainBary3 {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (x : Euclid3) :
    ∑ v : PrismVertex, prismChainBary3 i₀ i₁ i₂ x v • prismEmbed v = x := by
  apply euclid3_ext
  · rw [sum_prismEmbed_coord0]
    rcases fin3_perm_eq h01 h02 h12 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (dsimp [prismChainBary3, prismBaseBaryCoord]; ring)
  · rw [sum_prismEmbed_coord1]
    rcases fin3_perm_eq h01 h02 h12 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (dsimp [prismChainBary3, prismBaseBaryCoord]; ring)
  · rw [sum_prismEmbed_coord2]
    rcases fin3_perm_eq h01 h02 h12 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (dsimp [prismChainBary3, prismBaseBaryCoord]; ring)

private theorem sum_prismEmbed_coords_eq (w : PrismVertex → ℝ) (x : Euclid3)
    (heval : ∑ u : PrismVertex, w u • prismEmbed u = x) :
    w (1, false) + w (1, true) + w (2, false) + w (2, true) = x 0 ∧
    w (2, false) + w (2, true) = x 1 ∧
    w (0, true) + w (1, true) + w (2, true) = x 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← sum_prismEmbed_coord0, heval]
  · rw [← sum_prismEmbed_coord1, heval]
  · rw [← sum_prismEmbed_coord2, heval]

/-! #### Weight Uniqueness and Affine Independence of the Chain Tetrahedra -/

private theorem unique_weights_prismChainTet1 {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {w : PrismVertex → ℝ} (hsupp : ∀ v ∉ prismChainTet1 i₀ i₁ i₂, w v = 0)
    (x : Euclid3) (hsum : ∑ u : PrismVertex, w u = 1)
    (heval : ∑ u : PrismVertex, w u • prismEmbed u = x) :
    ∀ v : PrismVertex, w v = prismChainBary1 i₀ i₁ i₂ x v
  | (j, b) => by
    have hw0 : w (i₀, true) = 0 := hsupp (i₀, true) (by simp [prismChainTet1, h02])
    have hw1 : w (i₁, true) = 0 := hsupp (i₁, true) (by simp [prismChainTet1, h12])
    rcases sum_prismEmbed_coords_eq w x heval with ⟨hc0, hc1, hc2⟩
    rw [sum_prismVertex] at hsum
    rcases fin3_perm_eq h01 h02 h12 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases fin3_eq j with rfl | rfl | rfl <;>
      cases b <;> dsimp [prismChainBary1, prismBaseBaryCoord] <;> linarith

private theorem unique_weights_prismChainTet2 {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {w : PrismVertex → ℝ} (hsupp : ∀ v ∉ prismChainTet2 i₀ i₁ i₂, w v = 0)
    (x : Euclid3) (hsum : ∑ u : PrismVertex, w u = 1)
    (heval : ∑ u : PrismVertex, w u • prismEmbed u = x) :
    ∀ v : PrismVertex, w v = prismChainBary2 i₀ i₁ i₂ x v
  | (j, b) => by
    have hw0 : w (i₀, true) = 0 := hsupp (i₀, true) (by simp [prismChainTet2, h01, h02])
    have hw2 : w (i₂, false) = 0 :=
      hsupp (i₂, false) (by simp [prismChainTet2, Ne.symm h02, Ne.symm h12])
    rw [sum_prismVertex] at hsum
    rcases sum_prismEmbed_coords_eq w x heval with ⟨hc0, hc1, hc2⟩
    rcases fin3_perm_eq h01 h02 h12 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases fin3_eq j with rfl | rfl | rfl <;>
      cases b <;> dsimp [prismChainBary2, prismBaseBaryCoord] <;> linarith

private theorem unique_weights_prismChainTet3 {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {w : PrismVertex → ℝ} (hsupp : ∀ v ∉ prismChainTet3 i₀ i₁ i₂, w v = 0)
    (x : Euclid3) (hsum : ∑ u : PrismVertex, w u = 1)
    (heval : ∑ u : PrismVertex, w u • prismEmbed u = x) :
    ∀ v : PrismVertex, w v = prismChainBary3 i₀ i₁ i₂ x v
  | (j, b) => by
    have hw1 : w (i₁, false) = 0 := hsupp (i₁, false) (by simp [prismChainTet3, Ne.symm h01])
    have hw2 : w (i₂, false) = 0 := hsupp (i₂, false) (by simp [prismChainTet3, Ne.symm h02])
    rcases fin3_eq j with rfl | rfl | rfl <;>
      rcases sum_prismEmbed_coords_eq w x heval with ⟨hc0, hc1, hc2⟩ <;>
      rw [sum_prismVertex] at hsum <;>
      rcases fin3_perm_eq h01 h02 h12 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      cases b <;> dsimp [prismChainBary3, prismBaseBaryCoord] <;> linarith

/-- Helper to deduce `AffineIndependent` of `T.image prismEmbed` from weight uniqueness on `T`. -/
private theorem affineIndependent_of_zero_weights {T : Finset PrismVertex}
    (hzero : ∀ w : PrismVertex → ℝ, (∀ v ∉ T, w v = 0) →
      ∑ u : PrismVertex, w u = 0 → ∑ u : PrismVertex, w u • prismEmbed u = 0 →
      ∀ v : PrismVertex, w v = 0) :
    AffineIndependent ℝ ((↑) : ↥(T.image prismEmbed : Set Euclid3) → Euclid3) := by
  have hindepT : AffineIndependent ℝ (fun v : ↥(T : Set PrismVertex) ↦ prismEmbed v.1) := by
    rw [affineIndependent_iff_of_fintype]
    intro w' hw' hcomb ⟨v, hv⟩
    let w : PrismVertex → ℝ := fun u ↦ if hu : u ∈ T then w' ⟨u, hu⟩ else 0
    have hsupp : ∀ u ∉ T, w u = 0 := by
      intro u hu
      simp [w, hu]
    have hsum : ∑ u : PrismVertex, w u = 0 := by
      have h1 : ∑ u : PrismVertex, w u = ∑ u ∈ T, w u := by
        symm
        apply Finset.sum_subset (Finset.subset_univ T)
        intro u _ hu
        exact hsupp u hu
      rw [h1, ← Finset.sum_attach T]
      have h2 : (∑ u ∈ T.attach, w u.1) = ∑ u : ↥(T : Set PrismVertex), w' u := by
        apply Finset.sum_congr rfl
        intro ⟨u, hu⟩ _
        simp [w, hu]
      rw [h2, hw']
    have heval : ∑ u : PrismVertex, w u • prismEmbed u = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw' (0 : Euclid3),
        Finset.weightedVSubOfPoint_apply] at hcomb
      simp only [vsub_eq_sub, sub_zero] at hcomb
      have h1 : ∑ u : PrismVertex, w u • prismEmbed u = ∑ u ∈ T, w u • prismEmbed u := by
        symm
        apply Finset.sum_subset (Finset.subset_univ T)
        intro u _ hu
        simp [hsupp u hu]
      rw [h1, ← Finset.sum_attach T]
      have h2 : (∑ u ∈ T.attach, w u.1 • prismEmbed u.1) =
          ∑ u : ↥(T : Set PrismVertex), w' u • prismEmbed u.1 := by
        apply Finset.sum_congr rfl
        intro ⟨u, hu⟩ _
        simp [w, hu]
      rw [h2, hcomb]
    have hres : ∀ h : v ∈ T, w' ⟨v, h⟩ = 0 := by
      simpa [w] using hzero w hsupp hsum heval v
    exact hres (Finset.mem_coe.mp hv)
  have hinj : Function.Injective (fun v : ↥(T : Set PrismVertex) ↦ prismEmbed v.1) :=
    fun u v h ↦ Subtype.ext (prismEmbed_injective h)
  let e : ↥(T : Set PrismVertex) ≃ ↥(T.image prismEmbed : Set Euclid3) :=
    Equiv.ofBijective
      (fun v ↦ ⟨prismEmbed v.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ v.2)⟩)
      ⟨fun u v h ↦ hinj (Subtype.ext_iff.mp h), by
        rintro ⟨y, hy⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, rfl⟩⟩
  have hcomp : ((↑) : ↥(T.image prismEmbed : Set Euclid3) → Euclid3) =
      (fun v : ↥(T : Set PrismVertex) ↦ prismEmbed v.1) ∘ e.symm.toEmbedding := by
    funext y
    exact (congr_arg Subtype.val (e.apply_symm_apply y)).symm
  rw [hcomp]
  exact hindepT.comp_embedding e.symm.toEmbedding

private theorem affineIndependent_of_unique_bary {T : Finset PrismVertex}
    {bary : Euclid3 → PrismVertex → ℝ}
    (hsupp : ∀ v ∉ T, bary 0 v = 0)
    (hsum : ∑ v : PrismVertex, bary 0 v = 1)
    (heval : ∑ v : PrismVertex, bary 0 v • prismEmbed v = 0)
    (hunique : ∀ w : PrismVertex → ℝ, (∀ v ∉ T, w v = 0) →
      ∀ x : Euclid3, ∑ u : PrismVertex, w u = 1 → ∑ u : PrismVertex, w u • prismEmbed u = x →
        ∀ v : PrismVertex, w v = bary x v) :
    AffineIndependent ℝ ((↑) : ↥(T.image prismEmbed : Set Euclid3) → Euclid3) := by
  apply affineIndependent_of_zero_weights
  intro w hw hsum0 heval0 v
  let w' : PrismVertex → ℝ := fun u ↦ w u + bary 0 u
  have hw'supp : ∀ u ∉ T, w' u = 0 := fun u hu ↦ by simp [w', hw u hu, hsupp u hu]
  have hw'sum : ∑ u : PrismVertex, w' u = 1 := by
    simp [w', Finset.sum_add_distrib, hsum0, hsum]
  have hw'eval : ∑ u : PrismVertex, w' u • prismEmbed u = 0 := by
    simp [w', add_smul, Finset.sum_add_distrib, heval0, heval]
  have h := hunique w' hw'supp 0 hw'sum hw'eval v
  dsimp [w'] at h
  linarith

/-- The 4 embedded vertices of every tetrahedron in `canonicalPrismTets c` are affinely
independent in $\mathbb{R}^3$. -/
theorem affineIndependent_canonicalPrismTets (c : PrismCutConfig) :
    ∀ T ∈ canonicalPrismTets c,
      AffineIndependent ℝ ((↑) : ↥(T.image prismEmbed : Set Euclid3) → Euclid3) := by
  rcases prismConfigOrder_pairwise_ne c with ⟨h01, h02, h12⟩
  intro T hT
  simp only [canonicalPrismTets, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl
  · exact affineIndependent_of_unique_bary
      (fun _ hv ↦ prismChainBary1_eq_zero_of_notMem _ _ _ 0 hv)
      (sum_prismChainBary1 h01 h02 h12 0)
      (eval_prismChainBary1 h01 h02 h12 0)
      (fun _ hw ↦ unique_weights_prismChainTet1 h01 h02 h12 hw)
  · exact affineIndependent_of_unique_bary
      (fun _ hv ↦ prismChainBary2_eq_zero_of_notMem _ _ _ 0 hv)
      (sum_prismChainBary2 h01 h02 h12 0)
      (eval_prismChainBary2 h01 h02 h12 0)
      (fun _ hw ↦ unique_weights_prismChainTet2 h01 h02 h12 hw)
  · exact affineIndependent_of_unique_bary
      (fun _ hv ↦ prismChainBary3_eq_zero_of_notMem _ _ _ 0 hv)
      (sum_prismChainBary3 h01 h02 h12 0)
      (eval_prismChainBary3 h01 h02 h12 0)
      (fun _ hw ↦ unique_weights_prismChainTet3 h01 h02 h12 hw)

/-! #### Convex Hull Characterization and Pairwise Intersection Compatibility -/

private theorem mem_convexHull_prismEmbed_iff {s : Finset PrismVertex} {x : Euclid3} :
    x ∈ convexHull ℝ (prismEmbed '' (s : Set PrismVertex)) ↔
      ∃ w : PrismVertex → ℝ,
        (∀ v ∉ s, w v = 0) ∧
        (∀ v, 0 ≤ w v) ∧
        ∑ v : PrismVertex, w v = 1 ∧
        ∑ v : PrismVertex, w v • prismEmbed v = x := by
  classical
  rw [← Finset.coe_image, Finset.mem_convexHull']
  constructor
  · rintro ⟨w', hw'0, hw'1, hw'x⟩
    let w : PrismVertex → ℝ := fun v ↦ if v ∈ s then w' (prismEmbed v) else 0
    have hsupp : ∀ v ∉ s, w v = 0 := by
      intro v hv
      simp [w, hv]
    refine ⟨w, hsupp, ?_, ?_, ?_⟩
    · intro v
      by_cases hv : v ∈ s
      · simp only [w, ite_eq_left hv]
        exact hw'0 _ (Finset.mem_image_of_mem _ hv)
      · simp [w, hv]
    · have h1 : ∑ v : PrismVertex, w v = ∑ v ∈ s, w' (prismEmbed v) := by
        rw [← Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ hsupp v hv)]
        apply Finset.sum_congr rfl
        intro v hv
        simp [w, hv]
      rw [Finset.sum_image (fun u _ v _ h ↦ prismEmbed_injective h)] at hw'1
      rw [h1, hw'1]
    · have h1 : ∑ v : PrismVertex, w v • prismEmbed v =
          ∑ v ∈ s, w' (prismEmbed v) • prismEmbed v := by
        rw [← Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ by simp [hsupp v hv])]
        apply Finset.sum_congr rfl
        intro v hv
        simp [w, hv]
      rw [Finset.sum_image (fun u _ v _ h ↦ prismEmbed_injective h)] at hw'x
      rw [h1, hw'x]
  · rintro ⟨w, hsupp, hw0, hw1, hwx⟩
    let liftW : Euclid3 → ℝ :=
      fun y ↦ ∑ v : PrismVertex, if prismEmbed v = y then w v else 0
    have hlift : ∀ u : PrismVertex, liftW (prismEmbed u) = w u := by
      intro u
      simp [liftW, prismEmbed_injective.eq_iff]
    refine ⟨liftW, ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      rw [hlift]
      exact hw0 v
    · rw [Finset.sum_image (fun u _ v _ h ↦ prismEmbed_injective h)]
      simp only [hlift]
      rw [Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ hsupp v hv), hw1]
    · rw [Finset.sum_image (fun u _ v _ h ↦ prismEmbed_injective h)]
      simp only [hlift]
      rw [Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ by simp [hsupp v hv]), hwx]

/-- Unified characterization of `convexHull ℝ (prismEmbed '' s)` for any subface $s \subseteq T$
in terms of the barycentric coordinate map $\lambda$ of $T$. -/
private theorem mem_convexHull_subface_iff_bary {T s : Finset PrismVertex} (hs : s ⊆ T)
    {bary : Euclid3 → PrismVertex → ℝ}
    (hsum : ∀ x : Euclid3, ∑ v : PrismVertex, bary x v = 1)
    (heval : ∀ x : Euclid3, ∑ v : PrismVertex, bary x v • prismEmbed v = x)
    (hunique : ∀ w : PrismVertex → ℝ, (∀ v ∉ T, w v = 0) →
      ∀ x : Euclid3, ∑ u : PrismVertex, w u = 1 → ∑ u : PrismVertex, w u • prismEmbed u = x →
        ∀ v : PrismVertex, w v = bary x v)
    (x : Euclid3) :
    x ∈ convexHull ℝ (prismEmbed '' (s : Set PrismVertex)) ↔
      (∀ v : PrismVertex, 0 ≤ bary x v) ∧ (∀ v ∉ s, bary x v = 0) := by
  rw [mem_convexHull_prismEmbed_iff]
  constructor
  · rintro ⟨w, hwsupp, hw0, hw1, hwx⟩
    have hwT : ∀ v ∉ T, w v = 0 := fun v hv ↦ hwsupp v (fun hvs ↦ hv (hs hvs))
    have hwbary := hunique w hwT x hw1 hwx
    refine ⟨fun v ↦ hwbary v ▸ hw0 v, fun v hv ↦ (hwbary v).symm.trans (hwsupp v hv)⟩
  · rintro ⟨hnonneg, hzero_s⟩
    refine ⟨bary x, hzero_s, hnonneg, hsum x, heval x⟩

/-- Indexed barycentric coordinate map $\lambda_k$ for the three tetrahedra $k \in \mathrm{Fin}\, 3$
in the chain $(i_0, i_1, i_2)$. -/
private def prismChainTetAt (i₀ i₁ i₂ : Fin 3) (k : Fin 3) : Finset PrismVertex :=
  match k with
  | 0 => prismChainTet1 i₀ i₁ i₂
  | 1 => prismChainTet2 i₀ i₁ i₂
  | 2 => prismChainTet3 i₀ i₁ i₂

private def prismChainBaryAt (i₀ i₁ i₂ : Fin 3) (k : Fin 3) (x : Euclid3) (v : PrismVertex) : ℝ :=
  match k with
  | 0 => prismChainBary1 i₀ i₁ i₂ x v
  | 1 => prismChainBary2 i₀ i₁ i₂ x v
  | 2 => prismChainBary3 i₀ i₁ i₂ x v

private theorem mem_convexHull_prismChainTetAt_subface_iff {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (k : Fin 3) {s : Finset PrismVertex} (hs : s ⊆ prismChainTetAt i₀ i₁ i₂ k) (x : Euclid3) :
    x ∈ convexHull ℝ (prismEmbed '' (s : Set PrismVertex)) ↔
      (∀ v : PrismVertex, 0 ≤ prismChainBaryAt i₀ i₁ i₂ k x v) ∧
      (∀ v ∉ s, prismChainBaryAt i₀ i₁ i₂ k x v = 0) := by
  rcases fin3_eq k with rfl | rfl | rfl
  · exact mem_convexHull_subface_iff_bary hs
      (sum_prismChainBary1 h01 h02 h12)
      (eval_prismChainBary1 h01 h02 h12)
      (fun _ hw ↦ unique_weights_prismChainTet1 h01 h02 h12 hw) x
  · exact mem_convexHull_subface_iff_bary hs
      (sum_prismChainBary2 h01 h02 h12)
      (eval_prismChainBary2 h01 h02 h12)
      (fun _ hw ↦ unique_weights_prismChainTet2 h01 h02 h12 hw) x
  · exact mem_convexHull_subface_iff_bary hs
      (sum_prismChainBary3 h01 h02 h12)
      (eval_prismChainBary3 h01 h02 h12)
      (fun _ hw ↦ unique_weights_prismChainTet3 h01 h02 h12 hw) x

private theorem prismChainBary1_eq_prismChainBary2_of_nonneg {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (x : Euclid3)
    (h₁ : ∀ v : PrismVertex, 0 ≤ prismChainBary1 i₀ i₁ i₂ x v)
    (h₂ : ∀ v : PrismVertex, 0 ≤ prismChainBary2 i₀ i₁ i₂ x v) :
    ∀ v : PrismVertex, prismChainBary1 i₀ i₁ i₂ x v = prismChainBary2 i₀ i₁ i₂ x v := by
  have ha : 0 ≤ prismBaseBaryCoord i₂ x - x 2 := by
    have h := h₁ (i₂, false)
    simpa [prismChainBary1, Ne.symm h02, Ne.symm h12] using h
  have hb : 0 ≤ x 2 - prismBaseBaryCoord i₂ x := by
    have h := h₂ (i₁, true)
    simpa [prismChainBary2] using h
  have hsupp : ∀ v ∉ prismChainTet2 i₀ i₁ i₂, prismChainBary1 i₀ i₁ i₂ x v = 0 := by
    intro v hv
    by_cases hv1 : v ∈ prismChainTet1 i₀ i₁ i₂
    · simp only [prismChainTet1, prismChainTet2, Finset.mem_insert,
        Finset.mem_singleton] at hv1 hv
      push Not at hv
      rcases hv1 with rfl | rfl | rfl | rfl
      · exact False.elim (hv.1 rfl)
      · exact False.elim (hv.2.1 rfl)
      · simp only [prismChainBary1, Prod.mk.injEq, and_true, Ne.symm h02, Ne.symm h12, ↓reduceIte]
        linarith
      · exact False.elim (hv.2.2.2 rfl)
    · exact prismChainBary1_eq_zero_of_notMem i₀ i₁ i₂ x hv1
  exact unique_weights_prismChainTet2 h01 h02 h12 hsupp x
    (sum_prismChainBary1 h01 h02 h12 x) (eval_prismChainBary1 h01 h02 h12 x)

private theorem prismChainBary2_eq_prismChainBary3_of_nonneg {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (x : Euclid3)
    (h₁ : ∀ v : PrismVertex, 0 ≤ prismChainBary2 i₀ i₁ i₂ x v)
    (h₂ : ∀ v : PrismVertex, 0 ≤ prismChainBary3 i₀ i₁ i₂ x v) :
    ∀ v : PrismVertex, prismChainBary2 i₀ i₁ i₂ x v = prismChainBary3 i₀ i₁ i₂ x v := by
  have ha : 0 ≤ prismBaseBaryCoord i₁ x + prismBaseBaryCoord i₂ x - x 2 := by
    have h := h₁ (i₁, false)
    simpa [prismChainBary2, Ne.symm h01] using h
  have hb : 0 ≤ x 2 - prismBaseBaryCoord i₁ x - prismBaseBaryCoord i₂ x := by
    have h := h₂ (i₀, true)
    simpa [prismChainBary3] using h
  have hsupp : ∀ v ∉ prismChainTet3 i₀ i₁ i₂, prismChainBary2 i₀ i₁ i₂ x v = 0 := by
    intro v hv
    by_cases hv2 : v ∈ prismChainTet2 i₀ i₁ i₂
    · simp only [prismChainTet2, prismChainTet3, Finset.mem_insert,
        Finset.mem_singleton] at hv2 hv
      push Not at hv
      rcases hv2 with rfl | rfl | rfl | rfl
      · exact False.elim (hv.1 rfl)
      · simp only [prismChainBary2, Prod.mk.injEq, and_true, Ne.symm h01, ↓reduceIte]
        linarith
      · exact False.elim (hv.2.2.1 rfl)
      · exact False.elim (hv.2.2.2 rfl)
    · exact prismChainBary2_eq_zero_of_notMem i₀ i₁ i₂ x hv2
  exact unique_weights_prismChainTet3 h01 h02 h12 hsupp x
    (sum_prismChainBary2 h01 h02 h12 x) (eval_prismChainBary2 h01 h02 h12 x)

private theorem prismChainBary1_eq_prismChainBary3_of_nonneg {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (x : Euclid3)
    (h₁ : ∀ v : PrismVertex, 0 ≤ prismChainBary1 i₀ i₁ i₂ x v)
    (h₂ : ∀ v : PrismVertex, 0 ≤ prismChainBary3 i₀ i₁ i₂ x v) :
    ∀ v : PrismVertex, prismChainBary1 i₀ i₁ i₂ x v = prismChainBary3 i₀ i₁ i₂ x v := by
  have ha1 : 0 ≤ prismBaseBaryCoord i₁ x := by
    have h := h₁ (i₁, false)
    simpa [prismChainBary1, Ne.symm h01] using h
  have ha2 : 0 ≤ prismBaseBaryCoord i₂ x - x 2 := by
    have h := h₁ (i₂, false)
    simpa [prismChainBary1, Ne.symm h02, Ne.symm h12] using h
  have hb : 0 ≤ x 2 - prismBaseBaryCoord i₁ x - prismBaseBaryCoord i₂ x := by
    have h := h₂ (i₀, true)
    simpa [prismChainBary3] using h
  have hsupp : ∀ v ∉ prismChainTet3 i₀ i₁ i₂, prismChainBary1 i₀ i₁ i₂ x v = 0 := by
    intro v hv
    by_cases hv1 : v ∈ prismChainTet1 i₀ i₁ i₂
    · simp only [prismChainTet1, prismChainTet3, Finset.mem_insert,
        Finset.mem_singleton] at hv1 hv
      push Not at hv
      rcases hv1 with rfl | rfl | rfl | rfl
      · exact False.elim (hv.1 rfl)
      · simp only [prismChainBary1, Prod.mk.injEq, and_true, Ne.symm h01, ↓reduceIte]
        linarith
      · simp only [prismChainBary1, Prod.mk.injEq, and_true, Ne.symm h02, Ne.symm h12, ↓reduceIte]
        linarith
      · exact False.elim (hv.2.2.2 rfl)
    · exact prismChainBary1_eq_zero_of_notMem i₀ i₁ i₂ x hv1
  exact unique_weights_prismChainTet3 h01 h02 h12 hsupp x
    (sum_prismChainBary1 h01 h02 h12 x) (eval_prismChainBary1 h01 h02 h12 x)

/-- Whenever a point $x \in \mathbb{R}^3$ has nonnegative barycentric coordinates with respect to
two chain tetrahedra $T_{k_1}$ and $T_{k_2}$, its barycentric coordinates with respect to $T_{k_1}$
and $T_{k_2}$ agree at every prism vertex. -/
private theorem prismChainBaryAt_eq_of_nonneg {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (k₁ k₂ : Fin 3) (x : Euclid3)
    (h₁ : ∀ v : PrismVertex, 0 ≤ prismChainBaryAt i₀ i₁ i₂ k₁ x v)
    (h₂ : ∀ v : PrismVertex, 0 ≤ prismChainBaryAt i₀ i₁ i₂ k₂ x v) :
    ∀ v : PrismVertex, prismChainBaryAt i₀ i₁ i₂ k₁ x v = prismChainBaryAt i₀ i₁ i₂ k₂ x v := by
  intro v
  rcases fin3_eq k₁ with rfl | rfl | rfl <;> rcases fin3_eq k₂ with rfl | rfl | rfl
  · rfl
  · exact prismChainBary1_eq_prismChainBary2_of_nonneg h01 h02 h12 x h₁ h₂ v
  · exact prismChainBary1_eq_prismChainBary3_of_nonneg h01 h02 h12 x h₁ h₂ v
  · exact (prismChainBary1_eq_prismChainBary2_of_nonneg h01 h02 h12 x h₂ h₁ v).symm
  · rfl
  · exact prismChainBary2_eq_prismChainBary3_of_nonneg h01 h02 h12 x h₁ h₂ v
  · exact (prismChainBary1_eq_prismChainBary3_of_nonneg h01 h02 h12 x h₂ h₁ v).symm
  · exact (prismChainBary2_eq_prismChainBary3_of_nonneg h01 h02 h12 x h₂ h₁ v).symm
  · rfl

/-- Any two subfaces of tetrahedra in `canonicalPrismTets c` intersect in the convex hull of their
common vertices. -/
theorem inter_convexHull_canonicalPrismTets (c : PrismCutConfig) :
    ∀ T₁ ∈ canonicalPrismTets c, ∀ T₂ ∈ canonicalPrismTets c,
      ∀ s ⊆ T₁, ∀ t ⊆ T₂,
        convexHull ℝ (prismEmbed '' (s : Set PrismVertex)) ∩
          convexHull ℝ (prismEmbed '' (t : Set PrismVertex)) ⊆
          convexHull ℝ (prismEmbed '' ((s ∩ t : Finset PrismVertex) : Set PrismVertex)) := by
  rcases prismConfigOrder_pairwise_ne c with ⟨h01, h02, h12⟩
  set i₀ := (prismConfigOrder c).1
  set i₁ := (prismConfigOrder c).2.1
  set i₂ := (prismConfigOrder c).2.2
  have hmem_iff : ∀ T ∈ canonicalPrismTets c, ∃ k : Fin 3, T = prismChainTetAt i₀ i₁ i₂ k := by
    intro T hT
    simp only [canonicalPrismTets, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  intro T₁ hT₁ T₂ hT₂ s hs t ht x ⟨hxs, hxt⟩
  rcases hmem_iff T₁ hT₁ with ⟨k₁, rfl⟩
  rcases hmem_iff T₂ hT₂ with ⟨k₂, rfl⟩
  rw [mem_convexHull_prismChainTetAt_subface_iff h01 h02 h12 k₁ hs] at hxs
  rw [mem_convexHull_prismChainTetAt_subface_iff h01 h02 h12 k₂ ht] at hxt
  have hst : s ∩ t ⊆ prismChainTetAt i₀ i₁ i₂ k₁ := Finset.inter_subset_left.trans hs
  rw [mem_convexHull_prismChainTetAt_subface_iff h01 h02 h12 k₁ hst]
  have heq := prismChainBaryAt_eq_of_nonneg h01 h02 h12 k₁ k₂ x hxs.1 hxt.1
  refine ⟨hxs.1, fun v hv ↦ ?_⟩
  rw [Finset.mem_inter, not_and_or] at hv
  rcases hv with hvs | hvt
  · exact hxs.2 v hvs
  · rw [heq v]
    exact hxt.2 v hvt

private theorem exists_prismChainTetAt_of_mem_unitPrismSet {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) {x : Euclid3} (hx : x ∈ unitPrismSet) :
    ∃ k : Fin 3,
      x ∈ convexHull ℝ (prismEmbed '' (prismChainTetAt i₀ i₁ i₂ k : Set PrismVertex)) := by
  rw [mem_unitPrismSet_iff_baryCoord] at hx
  rcases hx with ⟨hbary, hx2_0, hx2_1⟩
  have hL0 := hbary 0
  have hL1 := hbary 1
  have hL2 := hbary 2
  have hsum := prismBaseBaryCoord_perm_sum h01 h02 h12 x
  rcases le_total (x 2) (prismBaseBaryCoord i₂ x) with h12_cut | h12_cut
  · refine ⟨0, ?_⟩
    rw [mem_convexHull_prismChainTetAt_subface_iff h01 h02 h12 0 Finset.Subset.rfl]
    refine ⟨?_, fun v hv ↦ prismChainBary1_eq_zero_of_notMem i₀ i₁ i₂ x hv⟩
    rintro ⟨j, b⟩
    rcases fin3_perm_eq h01 h02 h12 with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases fin3_eq j with rfl | rfl | rfl <;>
      cases b <;>
      dsimp [prismChainBaryAt, prismChainBary1, prismBaseBaryCoord] at * <;>
      linarith
  · rcases le_total (x 2) (prismBaseBaryCoord i₁ x + prismBaseBaryCoord i₂ x) with
      h23_cut | h23_cut
    · refine ⟨1, ?_⟩
      rw [mem_convexHull_prismChainTetAt_subface_iff h01 h02 h12 1 Finset.Subset.rfl]
      refine ⟨?_, fun v hv ↦ prismChainBary2_eq_zero_of_notMem i₀ i₁ i₂ x hv⟩
      rintro ⟨j, b⟩
      rcases fin3_perm_eq h01 h02 h12 with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases fin3_eq j with rfl | rfl | rfl <;>
        cases b <;>
        dsimp [prismChainBaryAt, prismChainBary2, prismBaseBaryCoord] at * <;>
        linarith
    · refine ⟨2, ?_⟩
      rw [mem_convexHull_prismChainTetAt_subface_iff h01 h02 h12 2 Finset.Subset.rfl]
      refine ⟨?_, fun v hv ↦ prismChainBary3_eq_zero_of_notMem i₀ i₁ i₂ x hv⟩
      rintro ⟨j, b⟩
      rcases fin3_perm_eq h01 h02 h12 with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases fin3_eq j with rfl | rfl | rfl <;>
        cases b <;>
        dsimp [prismChainBaryAt, prismChainBary3, prismBaseBaryCoord] at * <;>
        linarith

/-- The union of the convex hulls of the 3 tetrahedra in `canonicalPrismTets c` equals the solid
reference triangular prism `unitPrismSet`. -/
theorem union_convexHull_canonicalPrismTets (c : PrismCutConfig) :
    (⋃ T ∈ canonicalPrismTets c, convexHull ℝ (prismEmbed '' (T : Set PrismVertex))) =
      unitPrismSet := by
  rcases prismConfigOrder_pairwise_ne c with ⟨h01, h02, h12⟩
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun T _ ↦ convexHull_min ?_ convex_unitPrismSet
    rintro _ ⟨v, _, rfl⟩
    exact prismEmbed_mem_unitPrismSet v
  · intro x hx
    rcases exists_prismChainTetAt_of_mem_unitPrismSet h01 h02 h12 hx with ⟨k, hxk⟩
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨prismChainTetAt (prismConfigOrder c).1 (prismConfigOrder c).2.1
      (prismConfigOrder c).2.2 k, ?_, hxk⟩
    rcases fin3_eq k with rfl | rfl | rfl <;>
      simp [canonicalPrismTets, prismChainTetAt]

/-! ### 5. Canonical Prism Decomposition and Main Equivalences -/

private theorem card_canonicalPrismTets_valid_image_aux :
    ((Finset.univ.filter (fun c : PrismCutConfig ↦ ¬IsDegeneratePrismConfig c)).image
      canonicalPrismTets).card = 6 := by
  decide

/-- The 6 non-degenerate prism configurations yield 6 distinct 3-tetrahedron triangulations. -/
theorem card_canonicalPrismTets_valid_image :
    ((Finset.univ.filter (fun c : PrismCutConfig ↦ ¬IsDegeneratePrismConfig c)).image
      canonicalPrismTets).card = 6 :=
  card_canonicalPrismTets_valid_image_aux

/-- Canonical 3-tetrahedron decomposition of the reference triangular prism for any non-degenerate
exterior face-cut configuration `c` (`¬IsDegeneratePrismConfig c`). -/
noncomputable def canonicalPrismDecomposition {c : PrismCutConfig}
    (hc : ¬IsDegeneratePrismConfig c) :
    PrismThreeTetDecomposition c where
  tets := canonicalPrismTets c
  card_tets := by exact card_canonicalPrismTets c
  card_eq_four := by exact fun _ hT ↦ card_eq_four_of_mem_canonicalPrismTets hT
  edges_allowed := by exact edges_allowed_canonicalPrismTets hc
  boundary_covered := by exact boundary_covered_canonicalPrismTets hc
  affineIndependent := by exact affineIndependent_canonicalPrismTets c
  inter_convexHull := by exact inter_convexHull_canonicalPrismTets c
  union_convexHull := by exact union_convexHull_canonicalPrismTets c

@[simp]
theorem canonicalPrismDecomposition_tets {c : PrismCutConfig}
    (hc : ¬IsDegeneratePrismConfig c) :
    (canonicalPrismDecomposition hc).tets = canonicalPrismTets c := by
  simp [canonicalPrismDecomposition]

/-- The underlying geometric space of the simplicial complex of `canonicalPrismDecomposition hc`
equals `unitPrismSet`. -/
theorem canonicalPrismDecomposition_simplicialComplex_space {c : PrismCutConfig}
    (hc : ¬IsDegeneratePrismConfig c) :
    (canonicalPrismDecomposition hc).toPrismTetDecomposition.toSimplicialComplex.space =
      unitPrismSet :=
  (canonicalPrismDecomposition hc).toSimplicialComplex_space

/-- Transporting `canonicalPrismDecomposition hc` along any affine equivalence `A` triangulates
`A '' unitPrismSet`. -/
theorem canonicalPrismDecomposition_toAffineSimplicialComplex_space {c : PrismCutConfig}
    (hc : ¬IsDegeneratePrismConfig c) (A : Euclid3 ≃ᵃ[ℝ] Euclid3) :
    ((canonicalPrismDecomposition hc).toPrismTetDecomposition.toAffineSimplicialComplex
      A).space = A '' unitPrismSet :=
  (canonicalPrismDecomposition hc).toPrismTetDecomposition.toAffineSimplicialComplex_space A

/-- A tetrahedral decomposition of the triangular prism conforming to face-cut configuration `c`
exists if and only if `c` is not degenerate (`c ≠ prismConfigRRR` and `c ≠ prismConfigFFF`). -/
theorem nonempty_prismTetDecomposition_iff_not_isDegenerate (c : PrismCutConfig) :
    Nonempty (PrismTetDecomposition c) ↔ ¬IsDegeneratePrismConfig c :=
  ⟨fun ⟨D⟩ ↦ not_isDegenerate_of_decomposition D,
   fun hc ↦ ⟨(canonicalPrismDecomposition hc).toPrismTetDecomposition⟩⟩

/-- A tetrahedral decomposition of the triangular prism conforming to face-cut configuration `c`
exists if and only if at least two exterior face cuts of `c` meet at a common prism vertex. -/
theorem nonempty_prismTetDecomposition_iff_cutsMeetAtVertex (c : PrismCutConfig) :
    Nonempty (PrismTetDecomposition c) ↔ prismCutsMeetAtVertex c := by
  rw [nonempty_prismTetDecomposition_iff_not_isDegenerate,
    prismCutsMeetAtVertex_iff_not_degenerate]

/-- A 3-tetrahedron decomposition of the triangular prism conforming to face-cut configuration `c`
exists if and only if `c` is not degenerate (`c ≠ prismConfigRRR` and `c ≠ prismConfigFFF`). -/
theorem nonempty_prismThreeTetDecomposition_iff_not_isDegenerate (c : PrismCutConfig) :
    Nonempty (PrismThreeTetDecomposition c) ↔ ¬IsDegeneratePrismConfig c :=
  ⟨fun ⟨D⟩ ↦ not_isDegenerate_of_decomposition D.toPrismTetDecomposition,
   fun hc ↦ ⟨canonicalPrismDecomposition hc⟩⟩

/-- A 3-tetrahedron decomposition of the triangular prism conforming to face-cut configuration `c`
exists if and only if at least two exterior face cuts of `c` meet at a common prism vertex. -/
theorem nonempty_prismThreeTetDecomposition_iff_cutsMeetAtVertex (c : PrismCutConfig) :
    Nonempty (PrismThreeTetDecomposition c) ↔ prismCutsMeetAtVertex c := by
  rw [nonempty_prismThreeTetDecomposition_iff_not_isDegenerate,
    prismCutsMeetAtVertex_iff_not_degenerate]

end Papers.arxiv_2208_07128
