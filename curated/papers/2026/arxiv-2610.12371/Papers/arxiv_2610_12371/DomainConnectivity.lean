module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gorski, Xin Liang, Hanqi Guo, Bei
   Wang, "FeatureZ: A General Framework for Feature-Preserving Compression via Pointwise Bounds
   and Star Classification", arXiv:2610.12371 (v1), https://arxiv.org/abs/2610.12371. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import Papers.arxiv_2610_12371.ContourTree
public import Papers.arxiv_2610_12371.ContourTreeBounds
public import Papers.arxiv_2610_12371.Features
public import Papers.arxiv_2610_12371.MergeTree
public import Papers.arxiv_2610_12371.Quantization
public import Papers.arxiv_2610_12371.SimplicialField
public import Papers.arxiv_2610_12371.SimplifiedMergeTree
public import Papers.arxiv_2610_12371.SimulationOfSimplicity
public import Papers.arxiv_2610_12371.StarCorrection
public import TauCeti.AlgebraicTopology.SimplicialComplex.IsCone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone

/-!
# Simplicial Domain Connectivity and Concrete Mesh Utilities

Proves contractibility, simple connectivity, and 1-skeleton connectivity of the unit 3D
Freudenthal–Kuhn tetrahedral complex (`structuredGrid3D 1 1 1`) and finite 1D path complexes
(`pathComplex`), together with topological link, edge-path barrier, and contour-tree peeling
lemmas used by the intended-domain witnesses and compiled-source discrepancy counterexamples for
Gorski,
Liang, Guo, and Wang (`arXiv:2610.12371v1`).

## Main declarations

- `Papers.arxiv_2610_12371.isCone_structuredGrid3D_zero`,
  `Papers.arxiv_2610_12371.contractibleSpace_realization_structuredGrid3D_one`,
  `Papers.arxiv_2610_12371.simplyConnectedSpace_realization_structuredGrid3D_one`,
  `Papers.arxiv_2610_12371.isConnectedComplex_structuredGrid3D_one`: unit 3D Kuhn cell
  connectivity.
- `Papers.arxiv_2610_12371.pathComplex`,
  `Papers.arxiv_2610_12371.contractibleSpace_realization_pathComplex`,
  `Papers.arxiv_2610_12371.simplyConnectedSpace_realization_pathComplex`: finite path complex
  connectivity via vertex domination collapse.
- `Papers.arxiv_2610_12371.injective_of_abs_sub_le`,
  `Papers.arxiv_2610_12371.peelContourTree_four_zig_zag`,
  `Papers.arxiv_2610_12371.grid111_node_facts`: shared mesh and contour-tree lemmas.
-/

@[expose] public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section KuhnGridConnectivity

/-- For grid dimensions `nx, ny, nz ≤ 1`, the structured 3D Freudenthal–Kuhn complex
`structuredGrid3D nx ny nz` is a combinatorial cone with apex `(0, 0, 0)`. -/
theorem isCone_structuredGrid3D_zero (nx ny nz : ℕ) (h : nx ≤ 1 ∧ ny ≤ 1 ∧ nz ≤ 1) :
    PreAbstractSimplicialComplex.IsCone
      (structuredGrid3D nx ny nz).toPreAbstractSimplicialComplex (0, 0, 0) where
  apex_mem := (structuredGrid3D nx ny nz).singleton_mem (0, 0, 0)
  insert_mem σ hσ := by
    refine ⟨Finset.insert_nonempty _ _, fun p hp q hq ↦ ?_⟩
    have hcoord : ∀ c : ℕ, c ≤ 1 →
        ((c : ℤ) - 0 ∈ ({0, 1} : Set ℤ)) ∧ ((0 : ℤ) - c ∈ ({0, -1} : Set ℤ)) := by
      intro c hc
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;> simp
    rcases Finset.mem_insert.mp hp with rfl | hpσ <;>
      rcases Finset.mem_insert.mp hq with rfl | hqσ
    · exact Or.inl ⟨by simp, by simp, by simp⟩
    · refine Or.inl ⟨(hcoord q.1 (by omega)).1, (hcoord q.2.1 (by omega)).1,
        (hcoord q.2.2 (by omega)).1⟩
    · refine Or.inr ⟨(hcoord p.1 (by omega)).2, (hcoord p.2.1 (by omega)).2,
        (hcoord p.2.2 (by omega)).2⟩
    · exact hσ.2 p hpσ q hqσ

/-- The geometric realization of the unit 3D Kuhn cell `structuredGrid3D 1 1 1` is contractible. -/
theorem contractibleSpace_realization_structuredGrid3D_one :
    ContractibleSpace (Realization (structuredGrid3D 1 1 1)) :=
  contractibleSpace_realization_of_isCone
    (isCone_structuredGrid3D_zero 1 1 1 ⟨le_rfl, le_rfl, le_rfl⟩)

/-- The geometric realization of the unit 3D Kuhn cell `structuredGrid3D 1 1 1` is simply
connected. -/
theorem simplyConnectedSpace_realization_structuredGrid3D_one :
    SimplyConnectedSpace (Realization (structuredGrid3D 1 1 1)) := by
  have := contractibleSpace_realization_structuredGrid3D_one
  exact SimplyConnectedSpace.ofContractible (Realization (structuredGrid3D 1 1 1))

/-- The unit 3D Kuhn cell `structuredGrid3D 1 1 1` is 1-skeleton connected. -/
theorem isConnectedComplex_structuredGrid3D_one :
    IsConnectedComplex (structuredGrid3D 1 1 1) := by
  have := simplyConnectedSpace_realization_structuredGrid3D_one
  exact isConnectedComplex_of_simplyConnectedSpace (structuredGrid3D 1 1 1)

end KuhnGridConnectivity

section PathComplexes

/-- Finite 1-dimensional path simplicial complex on `Fin n` with edges `{i, i + 1}`. -/
def pathComplex (n : ℕ) : AbstractSimplicialComplex (Fin n) where
  faces := {σ | σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, (u : ℕ) ≤ v + 1 ∧ (v : ℕ) ≤ u + 1}
  isRelLowerSet_faces := by
    rintro σ ⟨_, hcmp⟩
    exact ⟨‹_›, fun {τ} hτσ hτne ↦ ⟨hτne, fun u hu v hv ↦ hcmp u (hτσ hu) v (hτσ hv)⟩⟩
  singleton_mem v := ⟨⟨v, Finset.mem_singleton_self v⟩, fun u hu w hw ↦ by
    rw [Finset.mem_singleton] at hu hw; subst hu hw; exact ⟨Nat.le_succ _, Nat.le_succ _⟩⟩

/-- Pair `{u, v}` is an edge of `pathComplex n` iff `|u - v| ≤ 1`. -/
theorem pair_mem_pathComplex_iff {n : ℕ} (u v : Fin n) :
    ({u, v} : Finset (Fin n)) ∈ pathComplex n ↔ (u : ℕ) ≤ v + 1 ∧ (v : ℕ) ≤ u + 1 := by
  refine ⟨fun h ↦ h.2 u (Finset.mem_insert_self u {v}) v (by simp), fun huv ↦
    ⟨Finset.insert_nonempty u {v}, fun a ha b hb ↦ ?_⟩⟩
  rcases Finset.mem_insert.mp ha with rfl | ha
  · rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
    · rw [Finset.mem_singleton] at hb; subst hb; exact huv
  · rw [Finset.mem_singleton] at ha; subst ha
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact huv.symm
    · rw [Finset.mem_singleton] at hb; subst hb; exact ⟨Nat.le_succ _, Nat.le_succ _⟩

/-- Link neighbor characterization in `pathComplex n`. -/
theorem mem_linkVertices_pathComplex_iff {n : ℕ} {u w : Fin n} :
    w ∈ linkVertices (pathComplex n) u ↔ w ≠ u ∧ (u : ℕ) ≤ w + 1 ∧ (w : ℕ) ≤ u + 1 := by
  rw [mem_linkVertices_iff, pair_mem_pathComplex_iff]

/-- Local minimum characterization on `pathComplex n`. -/
theorem isLocalMin_pathComplex_iff {n : ℕ} {f : Fin n → ℝ} {m : Fin n} :
    IsLocalMin (pathComplex n) f m ↔
      ∀ w : Fin n, w ≠ m → (m : ℕ) ≤ w + 1 → (w : ℕ) ≤ m + 1 → f m < f w := by
  simp only [isLocalMin_iff, mem_linkVertices_pathComplex_iff, and_imp]

/-- Disqualification of join saddles on `pathComplex n` when at most one neighbor lies below. -/
theorem not_isJoinSaddle_pathComplex {n : ℕ} {g : Fin n → ℝ} {s : Fin n} (w : Fin n)
    (hw : ∀ u : Fin n, u ≠ s → (s : ℕ) ≤ u + 1 → (u : ℕ) ≤ s + 1 → u = w ∨ g s ≤ g u) :
    ¬ IsJoinSaddle (pathComplex n) g s := by
  rintro ⟨w₁, hw₁, w₂, hw₂, hnot⟩
  rw [mem_belowLinkVerticesBy_iff, mem_linkVertices_pathComplex_iff] at hw₁ hw₂
  rcases hw w₁ hw₁.1.1 hw₁.1.2.1 hw₁.1.2.2 with h1 | h1
  · rcases hw w₂ hw₂.1.1 hw₂.1.2.1 hw₂.1.2.2 with h2 | h2
    · rw [h1, h2] at hnot; exact hnot (EdgePathIn.refl _ _ w)
    · exact absurd hw₂.2 (not_lt_of_ge h2)
  · exact absurd hw₁.2 (not_lt_of_ge h1)

/-- Disqualification of join saddles on `pathComplex 4` when at most one neighbor lies below. -/
theorem not_isJoinSaddle_pathComplex4 {g : Fin 4 → ℝ} {s : Fin 4} (w : Fin 4)
    (hw : ∀ u : Fin 4, u ≠ s → (s : ℕ) ≤ u + 1 → (u : ℕ) ≤ s + 1 → u = w ∨ g s ≤ g u) :
    ¬ IsJoinSaddle (pathComplex 4) g s :=
  not_isJoinSaddle_pathComplex w hw

/-- Barrier separation along `pathComplex n` when `u < z < v` and `¬ P z`. -/
theorem not_edgePathIn_pathComplex_of_barrier {n : ℕ} {P : Fin n → Prop} {u z v : Fin n}
    (huz : (u : ℕ) < z) (hzv : (z : ℕ) < v) (hz : ¬ P z) :
    ¬ EdgePathIn (pathComplex n) P u v := by
  intro hpath
  have hlt : ∀ {w : Fin n}, EdgePathIn (pathComplex n) P u w → (w : ℕ) < z := by
    intro w hw
    induction hw with
    | refl => exact huz
    | @tail a b _ hab ih =>
      have hba : (b : ℕ) ≤ a + 1 := ((pair_mem_pathComplex_iff a b).mp hab.2.2).2
      have hne : b ≠ z := fun h ↦ hz (h ▸ hab.2.1)
      omega
  exact absurd (hlt hpath) (not_lt_of_gt hzv)

private lemma collapsible_pathComplex (n : ℕ) :
    PreAbstractSimplicialComplex.Collapsible
      (pathComplex (n + 1)).toPreAbstractSimplicialComplex := by
  induction n with
  | zero =>
    rw [PreAbstractSimplicialComplex.collapsible_iff]
    refine ⟨(0 : Fin 1), ?_⟩
    convert PreAbstractSimplicialComplex.CollapsesTo.refl
      (PreAbstractSimplicialComplex.point (0 : Fin 1))
    ext σ
    change σ ∈ (pathComplex 1).toPreAbstractSimplicialComplex ↔
      σ ∈ PreAbstractSimplicialComplex.point (0 : Fin 1)
    rw [PreAbstractSimplicialComplex.mem_point]
    exact ⟨fun ⟨hne, _⟩ ↦ Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hne, fun x _ ↦ Fin.eq_zero x⟩, fun h ↦ h ▸ (pathComplex 1).singleton_mem 0⟩
  | succ k ih =>
    let v : Fin (k + 2) := Fin.last (k + 1)
    let w : Fin (k + 2) := Fin.castSucc (Fin.last k)
    have hdom : ∀ σ ∈ (pathComplex (k + 2)).toPreAbstractSimplicialComplex,
        v ∈ σ → insert w σ ∈ (pathComplex (k + 2)).toPreAbstractSimplicialComplex := by
      intro σ hσ hvσ
      refine ⟨Finset.insert_nonempty _ _, fun a ha b hb ↦ ?_⟩
      have hbound : ∀ x ∈ σ, k ≤ (x : ℕ) + 1 ∧ (x : ℕ) ≤ k + 1 := fun x hx ↦ by
        have h1 : (v : ℕ) ≤ x + 1 := (hσ.2 v hvσ x hx).1
        have h2 : (x : ℕ) < k + 2 := x.isLt; simp only [v, Fin.val_last] at h1; omega
      rcases Finset.mem_insert.mp ha with rfl | ha <;>
        rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
      · simpa [w] using hbound b hb
      · simpa [w] using (hbound a ha).symm
      · exact hσ.2 a ha b hb
    have hcol := PreAbstractSimplicialComplex.collapsesTo_deletion_vertex_of_dominated
      (by simp [v, w, Fin.ext_iff] : w ≠ v) (Set.toFinite _) hdom
    have hdel : PreAbstractSimplicialComplex.deletion
        (pathComplex (k + 2)).toPreAbstractSimplicialComplex {v} =
        (pathComplex (k + 1)).toPreAbstractSimplicialComplex.map Fin.castSucc := by
      ext σ
      change σ ∈ PreAbstractSimplicialComplex.deletion
          (pathComplex (k + 2)).toPreAbstractSimplicialComplex {v} ↔
        σ ∈ (pathComplex (k + 1)).toPreAbstractSimplicialComplex.map Fin.castSucc
      rw [PreAbstractSimplicialComplex.mem_deletion, PreAbstractSimplicialComplex.mem_map_iff,
        Finset.singleton_subset_iff]
      constructor
      · rintro ⟨hσ, hvσ⟩
        let τ : Finset (Fin (k + 1)) := Finset.univ.filter fun u ↦ Fin.castSucc u ∈ σ
        have himg : τ.image Fin.castSucc = σ := by
          ext x; simp only [τ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ?_⟩
          have hne : (x : ℕ) ≠ k + 1 := fun h ↦ hvσ ((Fin.ext h : x = v) ▸ hx)
          exact ⟨⟨x, by have := x.isLt; omega⟩, hx, rfl⟩
        refine ⟨τ, ⟨?_, fun a ha b hb ↦ ?_⟩, himg⟩
        · obtain ⟨x, hx⟩ := hσ.1; obtain ⟨u, hu, _⟩ := Finset.mem_image.mp (himg ▸ hx)
          exact ⟨u, hu⟩
        · simp only [τ, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          simpa using hσ.2 (Fin.castSucc a) ha (Fin.castSucc b) hb
      · rintro ⟨τ, hτ, rfl⟩
        refine ⟨⟨Finset.Nonempty.image hτ.1 _, fun a ha b hb ↦ ?_⟩, ?_⟩
        · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb; simpa using hτ.2 a' ha' b' hb'
        · simp only [Finset.mem_image, not_exists, not_and]; intro u _ huv
          have hlt := u.isLt; have hval : (Fin.castSucc u : ℕ) = (v : ℕ) := congrArg Fin.val huv
          simp [v] at hval; omega
    rw [hdel] at hcol
    exact PreAbstractSimplicialComplex.Collapsible.of_collapsesTo hcol
      ((PreAbstractSimplicialComplex.Collapsible.map_iff_of_injective
        Fin.castSucc (Fin.castSucc_injective (n := k + 1))).mpr ih)

/-- The geometric realization of any nonempty path complex `pathComplex (n + 1)` is
contractible. -/
theorem contractibleSpace_realization_pathComplex (n : ℕ) :
    ContractibleSpace (Realization (pathComplex (n + 1))) :=
  (collapsible_pathComplex n).contractibleSpace_realization

/-- The geometric realization of any nonempty path complex `pathComplex (n + 1)` is simply
connected. -/
theorem simplyConnectedSpace_realization_pathComplex (n : ℕ) :
    SimplyConnectedSpace (Realization (pathComplex (n + 1))) := by
  have := contractibleSpace_realization_pathComplex n
  exact SimplyConnectedSpace.ofContractible (Realization (pathComplex (n + 1)))

end PathComplexes

section WitnessSupport

/-- Any perturbation `f'` within `|f' x - f x| ≤ ξ` of a `2ξ`-separated scalar field `f` is
strictly vertex-injective. -/
theorem injective_of_abs_sub_le {V : Type*} {f f' : V → ℝ} {ξ : ℝ}
    (hsep : ∀ u v : V, u ≠ v → 2 * ξ < |f u - f v|)
    (herr : ∀ x : V, |f' x - f x| ≤ ξ) : Function.Injective f' := by
  intro u v huv
  by_contra hne
  have h1 : |f u - f v| ≤ |f' u - f u| + |f' v - f v| := by
    rw [show f u - f v = (f' v - f v) - (f' u - f u) by linarith]
    exact (abs_sub _ _).trans_eq (add_comm _ _)
  linarith [hsep u v hne, herr u, herr v]

/-- Quantization at `ξ = 1/2` terminates at precision `0` whenever `n` is the unique admissible
integer at precision `0`. -/
theorem initQuant_eq_of_unique_int {V : Type*} (L U f g : V → ℝ) (P : ℕ) {x : V} {n : ℤ}
    (hL : L x < g x + (n : ℝ)) (hU : g x + (n : ℝ) < U x)
    (herr : |g x + (n : ℝ) - f x| ≤ (1 / 2 : ℝ))
    (huniq : ∀ m : ℤ, L x < g x + (m : ℝ) → g x + (m : ℝ) < U x →
      |g x + (m : ℝ) - f x| ≤ (1 / 2 : ℝ) → m = n) :
    (initQuantState L U f g (1 / 2) P).val x = g x + (n : ℝ) ∧
      (initQuantState L U f g (1 / 2) P).prec x = 0 := by
  have hrw : ∀ m : ℤ, logQuantReconstruct (g x) (1 / 2) 0 m = g x + (m : ℝ) := fun m ↦ by
    rw [logQuantReconstruct_def, logQuantWidth_zero]; ring
  have h := logQuantizeWithPrec_eq_zero_of_min (by norm_num : (0 : ℝ) < 1 / 2) P n
    ((hrw n).symm ▸ hL) ((hrw n).symm ▸ hU) ((hrw n).symm ▸ herr) fun m hmL hmU hmerr ↦ by
      rw [huniq m ((hrw m) ▸ hmL) ((hrw m) ▸ hmU) ((hrw m) ▸ hmerr)]
      exact Or.inr ⟨rfl, le_rfl⟩
  rw [initQuantState_val, initQuantState_prec, logQuantize_def, h, hrw n]
  exact ⟨rfl, rfl⟩

/-- An edge path in `{z | P z}` cannot cross out of a `P`-closed boolean barrier `B`. -/
theorem edgePathIn_closed_of_barrier {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) {P : V → Prop} (B : V → Bool) (u v : V)
    (hu : B u = true) (hv : B v = false)
    (hstep : ∀ a b : V, P a → P b → ({a, b} : Finset V) ∈ K → B a = true → B b = true) :
    ¬ EdgePathIn K P u v := by
  intro h
  have hB : ∀ {w : V}, EdgePathIn K P u w → B w = true := by
    intro w hw
    induction hw with
    | refl => exact hu
    | @tail a b _ hab ih => exact hstep a b hab.1 hab.2.1 hab.2.2 ih
  have := hB h; rw [hv] at this; cases this

/-- A vertex `s` whose entire `belowLinkVertices` connects directly to `hub` (`f hub < f s`) is not
a join saddle. -/
theorem not_isJoinSaddle_of_hub {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] {f : V → ℝ} {s hub : V} (hhub : f hub < f s)
    (hstep : ∀ w ∈ belowLinkVertices K f s, ({w, hub} : Finset V) ∈ K ∨ w = hub) :
    ¬ IsJoinSaddle K f s := by
  rintro ⟨w₁, hw₁, w₂, hw₂, hnot⟩
  have pathTo : ∀ w ∈ belowLinkVertices K f s, EdgePathIn K (fun z ↦ f z < f s) w hub := by
    intro w hw
    rcases hstep w hw with hK | rfl
    · exact EdgePathIn.single K ((mem_belowLinkVertices_iff K).mp hw).2 hhub hK
    · exact EdgePathIn.refl K _ _
  exact hnot ((pathTo w₁ hw₁).trans (pathTo w₂ hw₂).symm)

/-- A combinatorial cone link subcomplex has contractible geometric realization. -/
theorem contractible_of_linkCone {V : Type*} [DecidableEq V]
    (P : PreAbstractSimplicialComplex V) (apex : V) (hapex : ({apex} : Finset V) ∈ P)
    (hcone : ∀ σ ∈ P, insert apex σ ∈ P) :
    ContractibleSpace (Realization (linkSubcomplex P)) := by
  let a : {w : V // ({w} : Finset V) ∈ P} := ⟨apex, hapex⟩
  refine contractibleSpace_realization_of_isCone (v := a) ⟨?_, fun σ hσ ↦ ?_⟩
  · change ({a} : Finset {w : V // ({w} : Finset V) ∈ P}) ∈ linkSubcomplex P
    rw [mem_linkSubcomplex_iff, Finset.image_singleton]
    exact hapex
  · change insert a σ ∈ linkSubcomplex P
    rw [mem_linkSubcomplex_iff, Finset.image_insert]
    exact hcone _ hσ

/-- A combinatorial cone link subcomplex has simply connected geometric realization. -/
theorem simplyConnected_of_linkCone {V : Type*} [DecidableEq V]
    (P : PreAbstractSimplicialComplex V) (apex : V) (hapex : ({apex} : Finset V) ∈ P)
    (hcone : ∀ σ ∈ P, insert apex σ ∈ P) :
    SimplyConnectedSpace (Realization (linkSubcomplex P)) := by
  have := contractible_of_linkCone P apex hapex hcone
  exact SimplyConnectedSpace.ofContractible _

/-- A contractible simplicial realization has `Nat.card (ConnectedComponents _) = 1`. -/
theorem card_cc_eq_one_of_contractible {W : Type*} (X : AbstractSimplicialComplex W)
    (hc : ContractibleSpace (Realization X)) :
    Nat.card (ConnectedComponents (Realization X)) = 1 := by
  have : SimplyConnectedSpace (Realization X) := SimplyConnectedSpace.ofContractible _
  have : ConnectedSpace (Realization X) := PathConnectedSpace.connectedSpace
  have : Unique (ConnectedComponents (Realization X)) :=
    ⟨⟨ConnectedComponents.mk (Classical.arbitrary _)⟩, fun c ↦ Subsingleton.elim c _⟩
  exact Nat.card_unique

private lemma plExtension_two_val_const {W : Type*} (C : AbstractSimplicialComplex W) (b : W → ℝ)
    (hb : ∀ σ ∈ C, ∀ u ∈ σ, ∀ v ∈ σ, b u = b v)
    (hb01 : ∀ w : W, b w = 0 ∨ b w = 1) (p : Realization C) :
    plExtension C b p = 0 ∨ plExtension C b p = 1 := by
  obtain ⟨w₀, hw₀⟩ := (C.isRelLowerSet_faces (support_mem C p)).1
  have hsum : plExtension C b p = b w₀ := by
    rw [plExtension_def, Finsupp.sum]
    have h1 : (∑ w ∈ p.1.support, p.1 w * b w) = ∑ w ∈ p.1.support, p.1 w * b w₀ :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [hb p.1.support (support_mem C p) w hw w₀ hw₀]
    have hs : ∑ w ∈ p.1.support, p.1 w = 1 := Realization.sum_eq_one C p
    rw [h1, ← Finset.sum_mul, hs, one_mul]
  exact hsum ▸ hb01 w₀

private lemma isClopen_plExtension_lt_half {W : Type*} (C : AbstractSimplicialComplex W)
    (b : W → ℝ) (hb : ∀ σ ∈ C, ∀ u ∈ σ, ∀ v ∈ σ, b u = b v)
    (hb01 : ∀ w : W, b w = 0 ∨ b w = 1) :
    IsClopen {p : Realization C | plExtension C b p < 1 / 2} := by
  have hcont := continuous_plExtension C b
  have hopen : IsOpen {p : Realization C | plExtension C b p < 1 / 2} :=
    isOpen_Iio.preimage hcont
  have heq : {p : Realization C | plExtension C b p < 1 / 2} =
      {p : Realization C | plExtension C b p ≤ 1 / 2} := by
    ext p
    rcases plExtension_two_val_const C b hb hb01 p with h0 | h1
    · simp only [Set.mem_ofPred_eq, h0]; norm_num
    · simp only [Set.mem_ofPred_eq, h1]; norm_num
  have hclosed : IsClosed {p : Realization C | plExtension C b p < 1 / 2} :=
    heq ▸ isClosed_Iic.preimage hcont
  exact ⟨hclosed, hopen⟩

/-- Any `{0, 1}`-valued simplex-constant PL map hitting both `0` and `1` disproves simple
connectivity. -/
theorem not_simplyConnected_of_two_val_pl {W : Type*} (C : AbstractSimplicialComplex W)
    (b : W → ℝ) (hb : ∀ σ ∈ C, ∀ u ∈ σ, ∀ v ∈ σ, b u = b v)
    (hb01 : ∀ w : W, b w = 0 ∨ b w = 1) (v₀ v₁ : W) (hv0 : b v₀ = 0) (hv1 : b v₁ = 1) :
    ¬ SimplyConnectedSpace (Realization C) := by
  intro hsc
  have : PreconnectedSpace (Realization C) := PathConnectedSpace.connectedSpace.toPreconnectedSpace
  have hcl := isClopen_plExtension_lt_half C b hb hb01
  rcases isClopen_iff.mp hcl with hem | huniv
  · have hmem : vertex C v₀ ∈ {p : Realization C | plExtension C b p < 1 / 2} := by
      simp [hv0]
    rw [hem] at hmem
    exact hmem
  · have hmem : vertex C v₁ ∈ ({p : Realization C | plExtension C b p < 1 / 2} : Set _) := by
      rw [huniv]; trivial
    simp [hv1] at hmem; norm_num at hmem

/-- A two-point realization separated by a `{0, 1}`-valued simplex-constant map has exactly two
connected components. -/
theorem card_cc_two_of_two_pts {W : Type*} (C : AbstractSimplicialComplex W) (b : W → ℝ)
    (hb : ∀ σ ∈ C, ∀ u ∈ σ, ∀ v ∈ σ, b u = b v) (hb01 : ∀ w : W, b w = 0 ∨ b w = 1)
    (v₀ v₁ : W) (hv0 : b v₀ = 0) (hv1 : b v₁ = 1)
    (hall : ∀ p : Realization C, p = vertex C v₀ ∨ p = vertex C v₁) :
    Nat.card (ConnectedComponents (Realization C)) = 2 := by
  classical
  let U : Set (Realization C) := {p | plExtension C b p < 1 / 2}
  have hcl := isClopen_plExtension_lt_half C b hb hb01
  have hv0U : vertex C v₀ ∈ U := by simp [U, hv0]
  have hc01 : ConnectedComponents.mk (vertex C v₀) ≠ ConnectedComponents.mk (vertex C v₁) := by
    intro heq
    have hmem : vertex C v₁ ∈ connectedComponent (vertex C v₀) :=
      ConnectedComponents.coe_eq_coe'.mp heq.symm
    have hv1U : vertex C v₁ ∈ U := hcl.connectedComponent_subset hv0U hmem
    simp only [U, Set.mem_ofPred_eq, plExtension_vertex, hv1] at hv1U
    norm_num at hv1U
  have hall_cc : ∀ c : ConnectedComponents (Realization C),
      c = ConnectedComponents.mk (vertex C v₀) ∨ c = ConnectedComponents.mk (vertex C v₁) := by
    intro c
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    exact (hall p).imp (congrArg ConnectedComponents.mk) (congrArg ConnectedComponents.mk)
  let φ : ConnectedComponents (Realization C) → Bool :=
    fun c ↦ decide (c = ConnectedComponents.mk (vertex C v₀))
  have hbij : Function.Bijective φ := by
    refine ⟨fun c₁ c₂ heq ↦ ?_, fun k ↦ ?_⟩
    · rcases hall_cc c₁ with rfl | rfl <;> rcases hall_cc c₂ with rfl | rfl
      · rfl
      · dsimp only [φ] at heq
        rw [decide_eq_true rfl, decide_eq_false hc01.symm] at heq
        cases heq
      · dsimp only [φ] at heq
        rw [decide_eq_false hc01.symm, decide_eq_true rfl] at heq
        cases heq
      · rfl
    · cases k
      · exact ⟨ConnectedComponents.mk (vertex C v₁), by simp [φ, hc01.symm]⟩
      · exact ⟨ConnectedComponents.mk (vertex C v₀), by simp [φ]⟩
  rw [Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Shared 4-node zig-zag contour-tree peeling evaluation `{u₀, u₁, u₂, u₃}`. -/
theorem peelContourTree_four_zig_zag {V : Type*} [DecidableEq V] {u₀ u₁ u₂ u₃ : V}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) {M S : V → V → Prop}
    (hM0 : ∀ v : V, v ∈ ({u₀, u₁, u₂, u₃} : Finset V) → (M v u₀ ↔ v = u₀))
    (hM1 : ∀ v : V, v ∈ ({u₀, u₁, u₂, u₃} : Finset V) →
      (M u₀ v ↔ v = u₀ ∨ v = u₁ ∨ v = u₃) ∧ (M v u₁ ↔ v = u₀ ∨ v = u₁ ∨ v = u₂))
    (hM2 : ∀ v : V, v ∈ ({u₀, u₁, u₂, u₃} : Finset V) →
      (M u₂ v ↔ v = u₂ ∨ v = u₁ ∨ v = u₃) ∧ (M v u₂ ↔ v = u₂))
    (hM3 : ∀ v : V, v ∈ ({u₀, u₁, u₂, u₃} : Finset V) →
      (M v u₃ ↔ v = u₀ ∨ v = u₁ ∨ v = u₂ ∨ v = u₃) ∧ (M u₃ v ↔ v = u₃))
    (hS0 : ∀ v : V, v ∈ ({u₀, u₁, u₂, u₃} : Finset V) →
      (S u₀ v ↔ v = u₀) ∧ (S v u₀ ↔ v = u₀ ∨ v = u₁ ∨ v = u₂ ∨ v = u₃))
    (hS123 : (S u₁ u₂ ∧ ¬ S u₂ u₁) ∧ (S u₃ u₂ ∧ ¬ S u₂ u₃) ∧ (¬ S u₁ u₃ ∧ ¬ S u₃ u₁)) :
    peelContourTree ({u₀, u₁, u₂, u₃} : Finset V) M S = {s(u₀, u₁), s(u₃, u₂), s(u₂, u₁)} := by
  classical
  let A : Finset V := {u₀, u₁, u₂, u₃}
  have hmemA : u₀ ∈ A ∧ u₁ ∈ A ∧ u₂ ∈ A ∧ u₃ ∈ A := by simp [A]
  have hcard : 1 < A.card := by
    have h0mem : u₀ ∉ ({u₁, u₂, u₃} : Finset V) := by simp [h01, h02, h03]
    have h1mem : u₁ ∉ ({u₂, u₃} : Finset V) := by simp [h12, h13]
    rw [Finset.card_insert_of_notMem h0mem, Finset.card_insert_of_notMem h1mem,
      Finset.card_pair h23]
    omega
  have hleaf0 : IsPeelableLeaf A M S u₀ := by
    refine ⟨Finset.mem_insert_self u₀ _, ?_, ⟨u₁, mem_activeAncestors_iff.mpr
      ⟨hmemA.2.1, h01.symm, (hM1 u₁ hmemA.2.1).1.mpr (Or.inr (Or.inl rfl))⟩⟩, ?_⟩
    · ext w; simp only [mem_activeDescendants_iff, Finset.notMem_empty, iff_false, not_and]
      intro hw hne hM; exact hne ((hM0 w hw).mp hM)
    · have hsub : activeChildren A S u₀ ⊆ {u₂} := fun w hw ↦ by
        rcases mem_activeDescendants_iff.mp (Finset.mem_filter.mp hw).1 with ⟨hwA, hne, _⟩
        have hch := (Finset.mem_filter.mp hw).2
        have hS2 : u₂ ∈ activeDescendants A S u₀ := mem_activeDescendants_iff.mpr
          ⟨hmemA.2.2.1, h02.symm, (hS0 u₂ hmemA.2.2.1).2.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
        rcases Finset.mem_insert.mp hwA with h | hw'
        · exact absurd h hne
        · rcases Finset.mem_insert.mp hw' with h | hw''
          · have h2w := hch u₂ hS2 (h ▸ hS123.1.1)
            rw [h] at h2w; exact False.elim (h12 h2w.symm)
          · rcases Finset.mem_insert.mp hw'' with h | hw'''
            · rw [h]; exact Finset.mem_singleton_self u₂
            · rw [Finset.mem_singleton] at hw'''
              have h2w := hch u₂ hS2 (hw''' ▸ hS123.2.1.1)
              rw [hw'''] at h2w; exact False.elim (h23 h2w)
      exact (Finset.card_le_card hsub).trans (by simp)
  have huniq : ∀ v : V, IsPeelableLeaf A M S v ↔ v = u₀ := by
    intro v
    refine ⟨fun ⟨hvA, hdesc, _, _⟩ ↦ ?_, fun hv ↦ hv ▸ hleaf0⟩
    rcases Finset.mem_insert.mp hvA with h | hv'
    · exact h
    · rcases Finset.mem_insert.mp hv' with h | hv''
      · have hm : u₀ ∈ activeDescendants A M v := mem_activeDescendants_iff.mpr
          ⟨hmemA.1, h ▸ h01, h ▸ (hM1 u₀ hmemA.1).2.mpr (Or.inl rfl)⟩
        rw [hdesc] at hm; exact False.elim (Finset.notMem_empty u₀ hm)
      · rcases Finset.mem_insert.mp hv'' with h | hv'''
        · have hsub : {u₁, u₃} ⊆ activeChildren A S v := by
            have h1d : u₁ ∈ activeDescendants A S v :=
              mem_activeDescendants_iff.mpr ⟨hmemA.2.1, h ▸ h12, h ▸ hS123.1.1⟩
            have h3d : u₃ ∈ activeDescendants A S v :=
              mem_activeDescendants_iff.mpr ⟨hmemA.2.2.2, h ▸ h23.symm, h ▸ hS123.2.1.1⟩
            intro w hw
            rcases Finset.mem_insert.mp hw with hw1 | hw'
            · refine Finset.mem_filter.mpr ⟨hw1 ▸ h1d, fun y hy hSy ↦ ?_⟩
              rcases mem_activeDescendants_iff.mp hy with ⟨hyA, hy2, hSyv⟩
              rcases Finset.mem_insert.mp hyA with hy0 | hy'
              · exact absurd ((hS0 u₂ hmemA.2.2.1).1.mp (h ▸ hy0 ▸ hSyv)) h02.symm
              · rcases Finset.mem_insert.mp hy' with hy1 | hy''
                · exact hy1.trans hw1.symm
                · rcases Finset.mem_insert.mp hy'' with hy2' | hy'''
                  · exact absurd (hy2'.trans h.symm) hy2
                  · rw [Finset.mem_singleton] at hy'''
                    exact absurd (hy''' ▸ hw1 ▸ hSy) hS123.2.2.1
            · rw [Finset.mem_singleton] at hw'
              refine Finset.mem_filter.mpr ⟨hw' ▸ h3d, fun y hy hSy ↦ ?_⟩
              rcases mem_activeDescendants_iff.mp hy with ⟨hyA, hy2, hSyv⟩
              rcases Finset.mem_insert.mp hyA with hy0 | hy'
              · exact absurd ((hS0 u₂ hmemA.2.2.1).1.mp (h ▸ hy0 ▸ hSyv)) h02.symm
              · rcases Finset.mem_insert.mp hy' with hy1 | hy''
                · exact absurd (hy1 ▸ hw' ▸ hSy) hS123.2.2.2
                · rcases Finset.mem_insert.mp hy'' with hy2' | hy'''
                  · exact absurd (hy2'.trans h.symm) hy2
                  · rw [Finset.mem_singleton] at hy'''; exact hy'''.trans hw'.symm
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair h13] at hle; omega
        · rw [Finset.mem_singleton] at hv'''
          have hm : u₁ ∈ activeDescendants A M v := mem_activeDescendants_iff.mpr
            ⟨hmemA.2.1, hv''' ▸ h13, hv''' ▸ (hM3 u₁ hmemA.2.1).1.mpr (Or.inr (Or.inl rfl))⟩
          rw [hdesc] at hm; exact False.elim (Finset.notMem_empty u₁ hm)
  have her : A.erase u₀ = {u₁, u₂, u₃} := by
    ext x; simp only [A, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, h | h | h | h⟩
      · exact absurd h hne
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (rfl | rfl | rfl)
      · exact ⟨h01.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨h02.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨h03.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have hstep := peelContourTree_step_merge hcard huniq
    (mem_activeAncestors_iff.mpr ⟨hmemA.2.1, h01.symm,
      (hM1 u₁ hmemA.2.1).1.mpr (Or.inr (Or.inl rfl))⟩)
    (fun w hw hne ↦ by
      rcases mem_activeAncestors_iff.mp hw with ⟨hwA, hw0, hM0w⟩
      rcases (hM1 w hwA).1.mp hM0w with h | h | h
      · exact absurd h hw0
      · exact absurd h hne
      · rw [h]; exact (hM3 u₁ hmemA.2.1).1.mpr (Or.inr (Or.inl rfl)))
    (fun w hw hMw1 ↦ by
      rcases mem_activeAncestors_iff.mp hw with ⟨hwA, hw0, hM0w⟩
      rcases (hM1 w hwA).2.mp hMw1 with h | h | h
      · exact absurd h hw0
      · exact h
      · exfalso
        rcases (hM1 u₂ hmemA.2.2.1).1.mp (h ▸ hM0w) with h' | h' | h'
        · exact h02 h'.symm
        · exact h12 h'.symm
        · exact h23 h')
  have h3 : peelContourTree ({u₁, u₂, u₃} : Finset V) M S = {s(u₁, u₂), s(u₃, u₂)} := by
    rw [show ({u₁, u₂, u₃} : Finset V) = {u₁, u₃, u₂} by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
    exact peelContourTree_three_split h13 h12 h23.symm hS123.1 hS123.2.1 hS123.2.2
      ⟨(hM1 u₂ hmemA.2.2.1).2.mpr (Or.inr (Or.inr rfl)),
        fun h ↦ h12 ((hM2 u₁ hmemA.2.1).2.mp h)⟩
      ⟨(hM3 u₂ hmemA.2.2.1).1.mpr (Or.inr (Or.inr (Or.inl rfl))),
        fun h ↦ h23 ((hM3 u₂ hmemA.2.2.1).2.mp h)⟩
      ⟨(hM3 u₁ hmemA.2.1).1.mpr (Or.inr (Or.inl rfl)),
        fun h ↦ h13 ((hM3 u₁ hmemA.2.1).2.mp h)⟩
  rw [hstep, her, h3, Sym2.eq_swap (a := u₁) (b := u₂)]
  ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

end WitnessSupport

section Grid3DWitnessData

/-- Boolean adjacency predicate on the unit 3D Freudenthal–Kuhn complex `structuredGrid3D 1 1 1`. -/
def grid111Adj (p q : GridPoint3D 1 1 1) : Bool :=
  (p.1 ≤ q.1 && p.2.1 ≤ q.2.1 && p.2.2 ≤ q.2.2) ||
    (q.1 ≤ p.1 && q.2.1 ≤ p.2.1 && q.2.2 ≤ p.2.2)

private lemma sub_fin2_iff (a b : Fin 2) :
    ((b : ℤ) - (a : ℤ) ∈ ({0, 1} : Set ℤ) ↔ a ≤ b) ∧
      ((b : ℤ) - (a : ℤ) ∈ ({0, -1} : Set ℤ) ↔ b ≤ a) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Edge membership characterization on `structuredGrid3D 1 1 1`. -/
theorem pair_mem_grid111_iff {p q : GridPoint3D 1 1 1} :
    ({p, q} : Finset (GridPoint3D 1 1 1)) ∈ structuredGrid3D 1 1 1 ↔ grid111Adj p q = true := by
  constructor
  · intro h
    rcases h.2 p (Finset.mem_insert_self p {q}) q (by simp) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [grid111Adj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inl ⟨⟨(sub_fin2_iff p.1 q.1).1.mp h1, (sub_fin2_iff p.2.1 q.2.1).1.mp h2⟩,
        (sub_fin2_iff p.2.2 q.2.2).1.mp h3⟩
    · simp only [grid111Adj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨⟨(sub_fin2_iff p.1 q.1).2.mp h1, (sub_fin2_iff p.2.1 q.2.1).2.mp h2⟩,
        (sub_fin2_iff p.2.2 q.2.2).2.mp h3⟩
  · intro hadj
    refine ⟨Finset.insert_nonempty p {q}, fun a ha b hb ↦ ?_⟩
    simp only [grid111Adj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
    have hself : ∀ x : GridPoint3D 1 1 1,
        (x.1 : ℤ) - x.1 ∈ ({0, 1} : Set ℤ) ∧ (x.2.1 : ℤ) - x.2.1 ∈ ({0, 1} : Set ℤ) ∧
          (x.2.2 : ℤ) - x.2.2 ∈ ({0, 1} : Set ℤ) := fun _ ↦ ⟨by simp, by simp, by simp⟩
    rcases Finset.mem_insert.mp ha with haeq | ha <;>
      rcases Finset.mem_insert.mp hb with hbeq | hb
    · rw [haeq, hbeq]; exact Or.inl (hself p)
    · rw [Finset.mem_singleton] at hb; rw [haeq, hb]
      rcases hadj with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inl ⟨(sub_fin2_iff _ _).1.mpr h1, (sub_fin2_iff _ _).1.mpr h2,
          (sub_fin2_iff _ _).1.mpr h3⟩
      · exact Or.inr ⟨(sub_fin2_iff _ _).2.mpr h1, (sub_fin2_iff _ _).2.mpr h2,
          (sub_fin2_iff _ _).2.mpr h3⟩
    · rw [Finset.mem_singleton] at ha; rw [ha, hbeq]
      rcases hadj with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inr ⟨(sub_fin2_iff _ _).2.mpr h1, (sub_fin2_iff _ _).2.mpr h2,
          (sub_fin2_iff _ _).2.mpr h3⟩
      · exact Or.inl ⟨(sub_fin2_iff _ _).1.mpr h1, (sub_fin2_iff _ _).1.mpr h2,
          (sub_fin2_iff _ _).1.mpr h3⟩
    · rw [Finset.mem_singleton] at ha hb; rw [ha, hb]; exact Or.inl (hself q)

/-- Link neighbor characterization on `structuredGrid3D 1 1 1`. -/
theorem mem_linkVertices_grid111_iff {p q : GridPoint3D 1 1 1} :
    q ∈ linkVertices (structuredGrid3D 1 1 1) p ↔ q ≠ p ∧ grid111Adj p q = true := by
  rw [mem_linkVertices_iff, pair_mem_grid111_iff]

/-- Decidable scaled integer table for the 3D multi-saddle non-vacuity field on
`structuredGrid3D 1 1 1`. -/
def f3Val : GridPoint3D 1 1 1 → ℤ
  | (0, 0, 1) => 2
  | (1, 1, 0) => 22
  | (0, 0, 0) => 42
  | (1, 1, 1) => 62
  | (1, 0, 1) => 82
  | (1, 0, 0) => 86
  | (0, 1, 1) => 102
  | (0, 1, 0) => 122

/-- Non-grid-aligned 3D witness scalar field `(f3Val p : ℝ) / 10` on `structuredGrid3D 1 1 1`. -/
noncomputable def f3Fn (p : GridPoint3D 1 1 1) : ℝ :=
  (f3Val p : ℝ) / 10

/-- Definitional formula for `f3Fn`. -/
theorem f3Fn_def (p : GridPoint3D 1 1 1) : f3Fn p = (f3Val p : ℝ) / 10 :=
  rfl

private lemma f3Fn_eq_div (p : GridPoint3D 1 1 1) (n : ℤ) (h : f3Val p = n) :
    f3Fn p = (n : ℝ) / 10 := by
  rw [← h]; rfl

/-- Exact rational values of `f3Fn` at all 8 vertices of `structuredGrid3D 1 1 1`. -/
theorem grid111_f3Fn_val_eq :
    f3Fn (0, 0, 1) = 2 / 10 ∧ f3Fn (1, 1, 0) = 22 / 10 ∧ f3Fn (0, 0, 0) = 42 / 10 ∧
    f3Fn (1, 1, 1) = 62 / 10 ∧ f3Fn (1, 0, 1) = 82 / 10 ∧ f3Fn (1, 0, 0) = 86 / 10 ∧
    f3Fn (0, 1, 1) = 102 / 10 ∧ f3Fn (0, 1, 0) = 122 / 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first
      | rw [f3Fn_eq_div _ 2 rfl]
      | rw [f3Fn_eq_div _ 22 rfl]
      | rw [f3Fn_eq_div _ 42 rfl]
      | rw [f3Fn_eq_div _ 62 rfl]
      | rw [f3Fn_eq_div _ 82 rfl]
      | rw [f3Fn_eq_div _ 86 rfl]
      | rw [f3Fn_eq_div _ 102 rfl]
      | rw [f3Fn_eq_div _ 122 rfl]) <;>
    norm_num

/-- Strict order on `f3Fn` reduces to integer comparison on `f3Val`. -/
theorem f3Fn_lt_iff (p q : GridPoint3D 1 1 1) : f3Fn p < f3Fn q ↔ f3Val p < f3Val q := by
  simp only [f3Fn]
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10)).trans Int.cast_lt

/-- Injectivity of `f3Fn`. -/
theorem f3Fn_inj : Function.Injective f3Fn := by
  intro p q h
  have hval : f3Val p = f3Val q := by
    apply Int.cast_injective (α := ℝ)
    simp only [f3Fn] at h; linarith
  clear h
  revert p q hval; decide

/-- Global minimum of `f3Fn` is `(0, 0, 1)`. -/
theorem f3Fn_globalMin : globalMin f3Fn = (0, 0, 1) :=
  (globalMin_eq_iff f3Fn_inj (0, 0, 1)).mpr fun v ↦
    not_lt.mp ((f3Fn_lt_iff v (0, 0, 1)).not.mpr (by revert v; decide))

/-- Global maximum of `f3Fn` is `(0, 1, 0)`. -/
theorem f3Fn_globalMax : globalMax f3Fn = (0, 1, 0) :=
  (globalMax_eq_iff f3Fn_inj (0, 1, 0)).mpr fun v ↦
    not_lt.mp ((f3Fn_lt_iff (0, 1, 0) v).not.mpr (by revert v; decide))

/-- Local minima of `f3Fn` on `structuredGrid3D 1 1 1`. -/
theorem isLocalMin_f3Fn_iff {p : GridPoint3D 1 1 1} :
    IsLocalMin (structuredGrid3D 1 1 1) f3Fn p ↔ p = (0, 0, 1) ∨ p = (1, 1, 0) := by
  simp only [isLocalMin_iff, mem_linkVertices_grid111_iff, f3Fn_lt_iff]
  constructor
  · intro h; revert p h; decide
  · rintro (rfl | rfl) q ⟨hne, hadj⟩ <;> revert q hne hadj <;> decide

/-- Local maxima of `f3Fn` on `structuredGrid3D 1 1 1`. -/
theorem isLocalMax_f3Fn_iff {p : GridPoint3D 1 1 1} :
    IsLocalMax (structuredGrid3D 1 1 1) f3Fn p ↔ p = (1, 0, 0) ∨ p = (0, 1, 0) := by
  simp only [isLocalMax_iff, mem_linkVertices_grid111_iff, f3Fn_lt_iff]
  constructor
  · intro h; revert p h; decide
  · rintro (rfl | rfl) q ⟨hne, hadj⟩ <;> revert q hne hadj <;> decide

private lemma f3Val_compMin_le_22 (w : GridPoint3D 1 1 1) (hw : f3Val w < 42) :
    f3Val (compMin (structuredGrid3D 1 1 1) f3Fn (0, 0, 0) w) ≤ 22 := by
  have hlt := (f3Fn_lt_iff _ (0, 0, 0)).mp (lt_of_le_of_lt
    (compMin_le (structuredGrid3D 1 1 1) f3Fn (0, 0, 0) w (self_mem_sublevelComp _ _ _ _))
    ((f3Fn_lt_iff w (0, 0, 0)).mpr hw))
  exact (by decide : ∀ x, f3Val x < 42 → f3Val x ≤ 22) _ hlt

private lemma f3Val_compMin_neg_ge_82 (w : GridPoint3D 1 1 1) (hw : 62 < f3Val w) :
    82 ≤ f3Val (compMin (structuredGrid3D 1 1 1) (fun z ↦ -f3Fn z) (1, 1, 1) w) := by
  have hlt : f3Fn (1, 1, 1) <
      f3Fn (compMin (structuredGrid3D 1 1 1) (fun z ↦ -f3Fn z) (1, 1, 1) w) :=
    neg_lt_neg_iff.mp (lt_of_le_of_lt
      (compMin_le (structuredGrid3D 1 1 1) (fun z ↦ -f3Fn z) (1, 1, 1) w
        (self_mem_sublevelComp _ _ _ _)) (neg_lt_neg_iff.mpr ((f3Fn_lt_iff (1, 1, 1) w).mpr hw)))
  exact (by decide : ∀ x, 62 < f3Val x → 82 ≤ f3Val x) _ ((f3Fn_lt_iff (1, 1, 1) _).mp hlt)

/-- Exact simplified join saddle, split saddle, merge node, and split node classification of `f3Fn`
on `structuredGrid3D 1 1 1` for all `ε ≤ 1`. -/
theorem grid111_node_facts {ε : ℝ} (hε1 : ε ≤ 1) :
    IsSimplifiedJoinSaddle (structuredGrid3D 1 1 1) f3Fn ε (0, 0, 0) ∧
      IsSimplifiedSplitSaddle (structuredGrid3D 1 1 1) f3Fn ε (1, 1, 1) ∧
      (∀ v : GridPoint3D 1 1 1,
        IsSimplifiedMergeNode (structuredGrid3D 1 1 1) f3Fn ε v ↔
          v = (0, 0, 1) ∨ v = (1, 1, 0) ∨ v = (0, 0, 0) ∨ v = (0, 1, 0)) ∧
      (∀ v : GridPoint3D 1 1 1,
        IsSimplifiedSplitNode (structuredGrid3D 1 1 1) f3Fn ε v ↔
          v = (0, 1, 0) ∨ v = (1, 0, 0) ∨ v = (1, 1, 1) ∨ v = (0, 0, 1)) := by
  let K := structuredGrid3D 1 1 1
  have hconn : IsConnectedComplex K := isConnectedComplex_structuredGrid3D_one
  have h110_death : f3Fn (0, 0, 0) ≤ f3Fn (elderDeath K f3Fn (1, 1, 0)) := by
    by_cases hcand : (deathCandidates K f3Fn (1, 1, 0)).Nonempty
    · have hm := (mem_deathCandidates_iff K).mp (elderDeath_spec_of_nonempty K hcand).1
      set s := elderDeath K f3Fn (1, 1, 0)
      by_contra hlt; push Not at hlt
      obtain ⟨z, hz_mem, hz_lt⟩ : ∃ z ∈ closedSublevelComp K f3Fn s (1, 1, 0),
          f3Fn z < f3Fn (1, 1, 0) := by
        by_contra hnone; push Not at hnone
        exact hm.2 ((closedCompMin_eq_iff K f3Fn_inj s (1, 1, 0) (1, 1, 0)).mpr
          ⟨self_mem_closedSublevelComp K f3Fn s (1, 1, 0), fun w hw ↦ hnone w hw⟩)
      have hz_eq : z = (0, 0, 1) :=
        (by decide : ∀ z, f3Val z < f3Val (1, 1, 0) → z = (0, 0, 1)) z
          ((f3Fn_lt_iff z (1, 1, 0)).mp hz_lt)
      subst hz_eq
      have hpath : EdgePathIn K (fun w ↦ f3Val w < 42) (1, 1, 0) (0, 0, 1) :=
        edgePath_mono K (fun w hw ↦ (f3Fn_lt_iff w (0, 0, 0)).mp (lt_of_le_of_lt hw hlt))
          ((mem_closedSublevelComp_iff K).mp hz_mem)
      exact edgePathIn_closed_of_barrier K (fun w ↦ decide (w = (1, 1, 0)))
        (1, 1, 0) (0, 0, 1) (by decide) (by decide) (fun a b ha hb hK hBa ↦ by
          rw [pair_mem_grid111_iff] at hK; revert a b ha hb hK hBa; decide) hpath
    · rw [elderDeath_eq_globalMax K hcand, f3Fn_globalMax]; norm_num [f3Fn, f3Val]
  have h100_death : f3Fn (elderDeath K (fun z ↦ -f3Fn z) (1, 0, 0)) ≤ f3Fn (1, 1, 1) := by
    by_cases hcand : (deathCandidates K (fun z ↦ -f3Fn z) (1, 0, 0)).Nonempty
    · have hm := (mem_deathCandidates_iff K).mp (elderDeath_spec_of_nonempty K hcand).1
      set s := elderDeath K (fun z ↦ -f3Fn z) (1, 0, 0)
      by_contra hlt; push Not at hlt
      obtain ⟨z, hz_mem, hz_lt⟩ : ∃ z ∈ closedSublevelComp K (fun w ↦ -f3Fn w) s (1, 0, 0),
          f3Fn (1, 0, 0) < f3Fn z := by
        by_contra hnone; push Not at hnone
        exact hm.2 ((closedCompMin_eq_iff K (fun _ _ h ↦ f3Fn_inj (neg_inj.mp h)) s
          (1, 0, 0) (1, 0, 0)).mpr ⟨self_mem_closedSublevelComp _ _ s _,
            fun w hw ↦ neg_le_neg (hnone w hw)⟩)
      have hpath : EdgePathIn K (fun w ↦ 62 < f3Val w) (1, 0, 0) z :=
        edgePath_mono K (fun w (hw : -f3Fn w ≤ -f3Fn s) ↦ by
          have hs_le : f3Val s ≤ f3Val w := not_lt.mp fun h ↦
            not_le_of_gt ((f3Fn_lt_iff w s).mpr h) (neg_le_neg_iff.mp hw)
          have h111 : f3Val (1, 1, 1) = 62 := rfl
          have hs_gt := (f3Fn_lt_iff (1, 1, 1) s).mp hlt
          omega) ((mem_closedSublevelComp_iff K).mp hz_mem)
      have hz_x0 : z.1 = 0 :=
        (by decide : ∀ w, f3Val (1, 0, 0) < f3Val w → w.1 = 0) z
          ((f3Fn_lt_iff (1, 0, 0) z).mp hz_lt)
      exact edgePathIn_closed_of_barrier K (fun w ↦ decide (w.1 = 1)) (1, 0, 0) z
        (by decide) (by rw [hz_x0]; decide) (fun a b ha hb hK hBa ↦ by
          rw [pair_mem_grid111_iff] at hK; revert a b ha hb hK hBa; decide) hpath
    · rw [elderDeath_eq_globalMax K hcand]
      have hgm : globalMax (fun w ↦ -f3Fn w) = (0, 0, 1) :=
        (globalMax_eq_iff (fun _ _ h ↦ f3Fn_inj (neg_inj.mp h)) (0, 0, 1)).mpr fun v ↦
          neg_le_neg (not_lt.mp ((f3Fn_lt_iff v (0, 0, 1)).not.mpr (by revert v; decide)))
      rw [hgm]; norm_num [f3Fn, f3Val]
  have hjoin : IsSimplifiedJoinSaddle K f3Fn ε (0, 0, 0) := by
    refine ⟨(0, 0, 1), (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩, by norm_num [f3Fn, f3Val]⟩,
      (1, 1, 0), (mem_belowLinkVertices_iff K).mpr ⟨mem_linkVertices_grid111_iff.mpr
        ⟨by decide, by decide⟩, by norm_num [f3Fn, f3Val]⟩, ?_, ?_, ?_⟩
    · intro hp
      exact edgePathIn_closed_of_barrier K (fun w ↦ decide (w = (0, 0, 1)))
        (0, 0, 1) (1, 1, 0) (by decide) (by decide) (fun a b ha hb hK hBa ↦ by
          rw [pair_mem_grid111_iff] at hK
          have ha' := (f3Fn_lt_iff a (0, 0, 0)).mp ha
          have hb' := (f3Fn_lt_iff b (0, 0, 0)).mp hb
          exact (by decide : ∀ x y : GridPoint3D 1 1 1,
            f3Val x < f3Val (0, 0, 0) → f3Val y < f3Val (0, 0, 0) →
            grid111Adj x y = true → decide (x = (0, 0, 1)) = true →
            decide (y = (0, 0, 1)) = true) a b ha' hb' hK hBa) hp
    · have hle : (f3Val (compMin K f3Fn (0, 0, 0) (0, 0, 1)) : ℝ) ≤ 22 :=
        Int.cast_le.mpr (f3Val_compMin_le_22 (0, 0, 1) (by decide))
      dsimp [f3Fn, f3Val] at hle ⊢; linarith
    · have hle : (f3Val (compMin K f3Fn (0, 0, 0) (1, 1, 0)) : ℝ) ≤ 22 :=
        Int.cast_le.mpr (f3Val_compMin_le_22 (1, 1, 0) (by decide))
      dsimp [f3Fn, f3Val] at hle ⊢; linarith
  have hsplit : IsSimplifiedSplitSaddle K f3Fn ε (1, 1, 1) := by
    rw [isSimplifiedSplitSaddle_iff]
    refine ⟨(1, 0, 0), (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩, by norm_num [f3Fn, f3Val]⟩,
      (0, 1, 0), (mem_belowLinkVertices_iff K).mpr ⟨mem_linkVertices_grid111_iff.mpr
        ⟨by decide, by decide⟩, by norm_num [f3Fn, f3Val]⟩, ?_, ?_, ?_⟩
    · intro hp
      exact edgePathIn_closed_of_barrier K (fun w ↦ decide (w.1 = 1)) (1, 0, 0) (0, 1, 0)
        (by decide) (by decide) (fun a b ha hb hK hBa ↦ by
          rw [pair_mem_grid111_iff] at hK
          have ha' := (f3Fn_lt_iff (1, 1, 1) a).mp (neg_lt_neg_iff.mp ha)
          have hb' := (f3Fn_lt_iff (1, 1, 1) b).mp (neg_lt_neg_iff.mp hb)
          exact (by decide : ∀ x y : GridPoint3D 1 1 1,
            f3Val (1, 1, 1) < f3Val x → f3Val (1, 1, 1) < f3Val y →
            grid111Adj x y = true → decide (x.1 = 1) = true →
            decide (y.1 = 1) = true) a b ha' hb' hK hBa) hp
    · have hge : (82 : ℝ) ≤ f3Val (compMin K (fun w ↦ -f3Fn w) (1, 1, 1) (1, 0, 0)) :=
        Int.cast_le.mpr (f3Val_compMin_neg_ge_82 (1, 0, 0) (by decide))
      change ε < -f3Fn (1, 1, 1) - -f3Fn (compMin K (fun w ↦ -f3Fn w) (1, 1, 1) (1, 0, 0))
      dsimp [f3Fn, f3Val] at hge ⊢; linarith
    · have hge : (82 : ℝ) ≤ f3Val (compMin K (fun w ↦ -f3Fn w) (1, 1, 1) (0, 1, 0)) :=
        Int.cast_le.mpr (f3Val_compMin_neg_ge_82 (0, 1, 0) (by decide))
      change ε < -f3Fn (1, 1, 1) - -f3Fn (compMin K (fun w ↦ -f3Fn w) (1, 1, 1) (0, 1, 0))
      dsimp [f3Fn, f3Val] at hge ⊢; linarith
  have hm_nodes : ∀ v : GridPoint3D 1 1 1,
      IsSimplifiedMergeNode K f3Fn ε v ↔
        v = (0, 0, 1) ∨ v = (1, 1, 0) ∨ v = (0, 0, 0) ∨ v = (0, 1, 0) := by
    intro v
    constructor
    · rintro (⟨hmin, _⟩ | hsad | hmax)
      · rcases isLocalMin_f3Fn_iff.mp hmin with rfl | rfl <;> simp
      · by_cases hv : v = (0, 0, 0)
        · exact Or.inr (Or.inr (Or.inl hv))
        · exfalso
          by_cases hlt : f3Val (0, 0, 0) < f3Val v
          · exact not_isJoinSaddle_of_hub K ((f3Fn_lt_iff (0, 0, 0) v).mpr hlt) (fun w _ ↦
              Or.inl (pair_mem_grid111_iff.mpr
                ((by decide : ∀ x, grid111Adj x (0, 0, 0) = true) w))) hsad.isJoinSaddle
          · obtain ⟨w₁, hw₁, w₂, hw₂, _⟩ := hsad.isJoinSaddle
            rw [mem_belowLinkVerticesBy_iff, mem_linkVertices_grid111_iff] at hw₁ hw₂
            have h1 := (f3Fn_lt_iff w₁ v).mp hw₁.2
            have h2 := (f3Fn_lt_iff w₂ v).mp hw₂.2
            exact (by decide : ∀ a b c : GridPoint3D 1 1 1,
              a ≠ (0, 0, 0) → ¬ f3Val (0, 0, 0) < f3Val a →
              (b ≠ a ∧ grid111Adj a b = true) → f3Val b < f3Val a →
              (c ≠ a ∧ grid111Adj a c = true) → f3Val c < f3Val a → False)
              v w₁ w₂ hv hlt hw₁.1 h1 hw₂.1 h2
      · rw [← globalMax_eq_iff f3Fn_inj, f3Fn_globalMax] at hmax; subst hmax; simp
    · rintro (rfl | rfl | rfl | rfl)
      · refine Or.inl ⟨isLocalMin_f3Fn_iff.mpr (Or.inl rfl), ?_⟩
        rw [minPersistence_def, ← f3Fn_globalMin, elderDeath_globalMin K f3Fn_inj, f3Fn_globalMin,
          f3Fn_globalMax]
        norm_num [f3Fn, f3Val]; linarith
      · refine Or.inl ⟨isLocalMin_f3Fn_iff.mpr (Or.inr rfl), ?_⟩
        rw [minPersistence_def]
        have : f3Fn (0, 0, 0) = 42 / 10 := by norm_num [f3Fn, f3Val]
        have : f3Fn (1, 1, 0) = 22 / 10 := by norm_num [f3Fn, f3Val]
        linarith
      · exact Or.inr (Or.inl hjoin)
      · rw [← f3Fn_globalMax]; exact isSimplifiedMergeNode_globalMax K f3Fn ε
  have hs_nodes : ∀ v : GridPoint3D 1 1 1,
      IsSimplifiedSplitNode K f3Fn ε v ↔
        v = (0, 1, 0) ∨ v = (1, 0, 0) ∨ v = (1, 1, 1) ∨ v = (0, 0, 1) := by
    intro v
    rw [isSimplifiedSplitNode_iff]
    constructor
    · rintro (⟨hmin, _⟩ | hsad | hmax)
      · have hmax' : IsLocalMax K f3Fn v := fun w hw ↦ neg_lt_neg_iff.mp (hmin w hw)
        rcases isLocalMax_f3Fn_iff.mp hmax' with rfl | rfl <;> simp
      · by_cases hv : v = (1, 1, 1)
        · exact Or.inr (Or.inr (Or.inl hv))
        · exfalso
          by_cases hlt : f3Val v < f3Val (1, 1, 1)
          · exact not_isJoinSaddle_of_hub K (f := fun z ↦ -f3Fn z) (hub := (1, 1, 1))
              (neg_lt_neg_iff.mpr ((f3Fn_lt_iff v (1, 1, 1)).mpr hlt))
              (fun w _ ↦ Or.inl (pair_mem_grid111_iff.mpr
                ((by decide : ∀ x, grid111Adj x (1, 1, 1) = true) w)))
              hsad.isJoinSaddle
          · by_cases h101 : v = (1, 0, 1)
            · subst h101
              exact not_isJoinSaddle_of_hub K (f := fun z ↦ -f3Fn z) (hub := (1, 0, 0))
                (by norm_num [f3Fn, f3Val]) (fun w hw ↦ by
                  rw [mem_belowLinkVertices_iff, mem_linkVertices_grid111_iff] at hw
                  have hlt' := (f3Fn_lt_iff (1, 0, 1) w).mp (neg_lt_neg_iff.mp hw.2)
                  left; exact pair_mem_grid111_iff.mpr
                    ((by decide : ∀ x, (x ≠ (1, 0, 1) ∧ grid111Adj (1, 0, 1) x = true) →
                      f3Val (1, 0, 1) < f3Val x → grid111Adj x (1, 0, 0) = true) w hw.1 hlt'))
                hsad.isJoinSaddle
            · by_cases h011 : v = (0, 1, 1)
              · subst h011
                exact not_isJoinSaddle_of_hub K (f := fun z ↦ -f3Fn z) (hub := (0, 1, 0))
                  (by norm_num [f3Fn, f3Val]) (fun w hw ↦ by
                    rw [mem_belowLinkVertices_iff, mem_linkVertices_grid111_iff] at hw
                    have hlt' := (f3Fn_lt_iff (0, 1, 1) w).mp (neg_lt_neg_iff.mp hw.2)
                    left; exact pair_mem_grid111_iff.mpr
                      ((by decide : ∀ x, (x ≠ (0, 1, 1) ∧ grid111Adj (0, 1, 1) x = true) →
                        f3Val (0, 1, 1) < f3Val x → grid111Adj x (0, 1, 0) = true) w hw.1 hlt'))
                  hsad.isJoinSaddle
              · obtain ⟨w₁, hw₁, _⟩ := hsad.isJoinSaddle
                rw [mem_belowLinkVerticesBy_iff, mem_linkVertices_grid111_iff] at hw₁
                have h1 := (f3Fn_lt_iff v w₁).mp (neg_lt_neg_iff.mp hw₁.2)
                have hno : ∀ a b : GridPoint3D 1 1 1,
                    a ≠ (1, 1, 1) → ¬ f3Val a < f3Val (1, 1, 1) →
                    a ≠ (1, 0, 1) → a ≠ (0, 1, 1) →
                    grid111Adj a b = true → f3Val a < f3Val b → False := by
                  intro a b ha111 ha_ge ha101 ha011 hadjb hfb
                  fin_cases a <;>
                    first
                    | exact absurd rfl ha111
                    | exact absurd rfl ha101
                    | exact absurd rfl ha011
                    | (revert ha_ge; decide)
                    | (fin_cases b <;> revert hadjb hfb <;> decide)
                exact hno v w₁ hv hlt h101 h011 hw₁.1.2 h1
      · have hmin' : IsGlobalMin f3Fn v := fun w ↦ neg_le_neg_iff.mp (hmax w)
        rw [← globalMin_eq_iff f3Fn_inj, f3Fn_globalMin] at hmin'; subst hmin'; simp
    · rintro (rfl | rfl | rfl | rfl)
      · refine Or.inl ⟨fun w hw ↦ neg_lt_neg_iff.mpr (isLocalMax_f3Fn_iff.mpr (Or.inr rfl) w hw),
          ?_⟩
        rw [minPersistence_def]
        have hgm : elderDeath K (fun z ↦ -f3Fn z) (0, 1, 0) = (0, 0, 1) := by
          have hgmin : (0, 1, 0) = globalMin (fun z ↦ -f3Fn z) := by
            rw [eq_comm, globalMin_eq_iff (fun _ _ h ↦ f3Fn_inj (neg_inj.mp h))]
            intro w; exact neg_le_neg (by rw [← f3Fn_globalMax]; exact isGlobalMax_globalMax f3Fn w)
          rw [hgmin, elderDeath_globalMin K (fun _ _ h ↦ f3Fn_inj (neg_inj.mp h)),
            globalMax_eq_iff (fun _ _ h ↦ f3Fn_inj (neg_inj.mp h))]
          intro w; exact neg_le_neg (by rw [← f3Fn_globalMin]; exact isGlobalMin_globalMin f3Fn w)
        rw [hgm]; norm_num [f3Fn, f3Val]; linarith
      · refine Or.inl ⟨fun w hw ↦ neg_lt_neg_iff.mpr (isLocalMax_f3Fn_iff.mpr (Or.inl rfl) w hw),
          ?_⟩
        rw [minPersistence_def]
        change ε < -f3Fn (elderDeath K (fun z ↦ -f3Fn z) (1, 0, 0)) - -f3Fn (1, 0, 0)
        have h111 : f3Fn (1, 1, 1) = 62 / 10 := by norm_num [f3Fn, f3Val]
        have h100 : f3Fn (1, 0, 0) = 86 / 10 := by norm_num [f3Fn, f3Val]
        linarith
      · exact Or.inr (Or.inl hsplit)
      · refine Or.inr (Or.inr fun w ↦ neg_le_neg ?_)
        rw [← f3Fn_globalMin]; exact isGlobalMin_globalMin f3Fn w
  exact ⟨hjoin, hsplit, hm_nodes, hs_nodes⟩

end Grid3DWitnessData

section Path7WitnessData

/-- Decidable scaled integer table for the 7-vertex path witness field (`0.3, 2.3, 6.3, 3.1,
4.2, 4.4, 9.3`) with both join saddle `2`, split saddle `3`, and close off-node pair `(4, 5)`. -/
def f7Val : Fin 7 → ℤ
  | 0 => 3
  | 1 => 23
  | 2 => 63
  | 3 => 31
  | 4 => 42
  | 5 => 44
  | 6 => 93

/-- Non-grid-aligned 7-vertex witness scalar field `(f7Val i : ℝ) / 10` on `pathComplex 7`. -/
noncomputable def f7Fn (i : Fin 7) : ℝ :=
  (f7Val i : ℝ) / 10

/-- Strict order on `f7Fn` reduces to integer comparison on `f7Val`. -/
theorem f7Fn_lt_iff (i j : Fin 7) : f7Fn i < f7Fn j ↔ f7Val i < f7Val j := by
  simp only [f7Fn]
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10)).trans Int.cast_lt

/-- Injectivity of `f7Fn`. -/
theorem f7Fn_inj : Function.Injective f7Fn := by
  intro i j h
  have hval : f7Val i = f7Val j := by
    apply Int.cast_injective (α := ℝ)
    simp only [f7Fn] at h; linarith
  clear h
  revert i j hval; decide

/-- Global minimum of `f7Fn` is `0`. -/
theorem f7Fn_globalMin : globalMin f7Fn = 0 :=
  (globalMin_eq_iff f7Fn_inj 0).mpr fun v ↦
    not_lt.mp ((f7Fn_lt_iff v 0).not.mpr (by revert v; decide))

/-- Global maximum of `f7Fn` is `6`. -/
theorem f7Fn_globalMax : globalMax f7Fn = 6 :=
  (globalMax_eq_iff f7Fn_inj 6).mpr fun v ↦
    not_lt.mp ((f7Fn_lt_iff 6 v).not.mpr (by revert v; decide))

/-- Local minima of `f7Fn` on `pathComplex 7`. -/
theorem isLocalMin_f7Fn_iff {i : Fin 7} :
    IsLocalMin (pathComplex 7) f7Fn i ↔ i = 0 ∨ i = 3 := by
  simp only [isLocalMin_iff, mem_linkVertices_pathComplex_iff, f7Fn_lt_iff]
  constructor
  · intro h; revert i h; decide
  · rintro (rfl | rfl) w ⟨hne, h1, h2⟩ <;> revert w hne h1 h2 <;> decide

/-- Local maxima of `f7Fn` on `pathComplex 7`. -/
theorem isLocalMax_f7Fn_iff {i : Fin 7} :
    IsLocalMax (pathComplex 7) f7Fn i ↔ i = 2 ∨ i = 6 := by
  simp only [isLocalMax_iff, mem_linkVertices_pathComplex_iff, f7Fn_lt_iff]
  constructor
  · intro h; revert i h; decide
  · rintro (rfl | rfl) w ⟨hne, h1, h2⟩ <;> revert w hne h1 h2 <;> decide

private lemma f7Val_compMin_2_1_le : f7Val (compMin (pathComplex 7) f7Fn 2 1) ≤ 23 := by
  have hle : f7Fn (compMin (pathComplex 7) f7Fn 2 1) ≤ f7Fn 1 :=
    compMin_le (pathComplex 7) f7Fn 2 1 (self_mem_sublevelComp _ _ _ _)
  exact not_lt.mp ((f7Fn_lt_iff 1 _).not.mp (not_lt_of_ge hle))

private lemma f7Val_compMin_2_3_le : f7Val (compMin (pathComplex 7) f7Fn 2 3) ≤ 31 := by
  have hle : f7Fn (compMin (pathComplex 7) f7Fn 2 3) ≤ f7Fn 3 :=
    compMin_le (pathComplex 7) f7Fn 2 3 (self_mem_sublevelComp _ _ _ _)
  exact not_lt.mp ((f7Fn_lt_iff 3 _).not.mp (not_lt_of_ge hle))

private lemma f7Val_compMin_neg_3_2_ge :
    63 ≤ f7Val (compMin (pathComplex 7) (fun z ↦ -f7Fn z) 3 2) := by
  have hle : (-f7Fn) (compMin (pathComplex 7) (fun z ↦ -f7Fn z) 3 2) ≤ (-f7Fn) 2 :=
    compMin_le (pathComplex 7) (fun z ↦ -f7Fn z) 3 2 (self_mem_sublevelComp _ _ _ _)
  have hle' : f7Fn 2 ≤ f7Fn (compMin (pathComplex 7) (fun z ↦ -f7Fn z) 3 2) := by
    change -f7Fn _ ≤ -f7Fn 2 at hle; linarith
  exact not_lt.mp ((f7Fn_lt_iff _ 2).not.mp (not_lt_of_ge hle'))

private lemma f7Val_compMin_neg_3_4_ge :
    93 ≤ f7Val (compMin (pathComplex 7) (fun z ↦ -f7Fn z) 3 4) := by
  have hp : EdgePathIn (pathComplex 7) (fun z ↦ -f7Fn z < -f7Fn 3) 4 6 :=
    (EdgePathIn.single (pathComplex 7) (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
      ((pair_mem_pathComplex_iff 4 5).mpr (by decide))).trans
      (EdgePathIn.single (pathComplex 7) (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
        ((pair_mem_pathComplex_iff 5 6).mpr (by decide)))
  have h6 : 6 ∈ sublevelComp (pathComplex 7) (fun z ↦ -f7Fn z) 3 4 :=
    (mem_sublevelComp_iff (pathComplex 7)).mpr hp
  have hle : (-f7Fn) (compMin (pathComplex 7) (fun z ↦ -f7Fn z) 3 4) ≤ (-f7Fn) 6 :=
    compMin_le (pathComplex 7) (fun z ↦ -f7Fn z) 3 4 h6
  have hle' : f7Fn 6 ≤ f7Fn (compMin (pathComplex 7) (fun z ↦ -f7Fn z) 3 4) := by
    change -f7Fn _ ≤ -f7Fn 6 at hle; linarith
  exact not_lt.mp ((f7Fn_lt_iff _ 6).not.mp (not_lt_of_ge hle'))

/-- Exact simplified merge/split node classification and ancestor order for `f7Fn` on
`pathComplex 7` for all `η ≤ 2`. -/
theorem f7_node_facts {η : ℝ} (hη : η ≤ 2) :
    IsSimplifiedJoinSaddle (pathComplex 7) f7Fn η 2 ∧
      IsSimplifiedSplitSaddle (pathComplex 7) f7Fn η 3 ∧
      (∀ v : Fin 7,
        IsSimplifiedMergeNode (pathComplex 7) f7Fn η v ↔
          v = 0 ∨ v = 3 ∨ v = 2 ∨ v = 6) ∧
      (∀ v : Fin 7,
        IsSimplifiedSplitNode (pathComplex 7) f7Fn η v ↔
          v = 0 ∨ v = 3 ∨ v = 2 ∨ v = 6) ∧
      (MergeTreeLe (pathComplex 7) f7Fn 0 2 ∧ MergeTreeLe (pathComplex 7) f7Fn 3 2 ∧
        MergeTreeLe (pathComplex 7) f7Fn 2 6 ∧ MergeTreeLe (pathComplex 7) f7Fn 3 6 ∧
        ¬ MergeTreeLe (pathComplex 7) f7Fn 0 3) ∧
      (MergeTreeLe (pathComplex 7) (fun z ↦ -f7Fn z) 2 3 ∧
        MergeTreeLe (pathComplex 7) (fun z ↦ -f7Fn z) 6 3 ∧
        MergeTreeLe (pathComplex 7) (fun z ↦ -f7Fn z) 3 0 ∧
        ¬ MergeTreeLe (pathComplex 7) (fun z ↦ -f7Fn z) 6 2) := by
  let K := pathComplex 7
  have h3_death : f7Fn 2 ≤ f7Fn (elderDeath K f7Fn 3) := by
    by_cases hcand : (deathCandidates K f7Fn 3).Nonempty
    · have hm := (mem_deathCandidates_iff K).mp (elderDeath_spec_of_nonempty K hcand).1
      set s := elderDeath K f7Fn 3
      by_contra hlt; push Not at hlt
      obtain ⟨z, hz_mem, hz_lt⟩ : ∃ z ∈ closedSublevelComp K f7Fn s 3, f7Fn z < f7Fn 3 := by
        by_contra hnone; push Not at hnone
        exact hm.2 ((closedCompMin_eq_iff K f7Fn_inj s 3 3).mpr
          ⟨self_mem_closedSublevelComp K f7Fn s 3, fun w hw ↦ hnone w hw⟩)
      have hz_lt2 : (z : ℕ) < 2 :=
        (by decide : ∀ w : Fin 7, f7Val w < f7Val 3 → (w : ℕ) < 2) z
          ((f7Fn_lt_iff z 3).mp hz_lt)
      have hpath : EdgePathIn K (fun w ↦ f7Val w < 63) z 3 :=
        edgePath_mono K (fun w hw ↦ (f7Fn_lt_iff w 2).mp (lt_of_le_of_lt hw hlt))
          ((mem_closedSublevelComp_iff K).mp hz_mem).symm
      exact not_edgePathIn_pathComplex_of_barrier (u := z) (z := 2) (v := 3) hz_lt2 (by decide)
        (by decide) hpath
    · rw [elderDeath_eq_globalMax K hcand, f7Fn_globalMax]; norm_num [f7Fn, f7Val]
  have h2_death : f7Fn (elderDeath K (fun z ↦ -f7Fn z) 2) ≤ f7Fn 3 := by
    by_cases hcand : (deathCandidates K (fun z ↦ -f7Fn z) 2).Nonempty
    · have hm := (mem_deathCandidates_iff K).mp (elderDeath_spec_of_nonempty K hcand).1
      set s := elderDeath K (fun z ↦ -f7Fn z) 2
      by_contra hlt; push Not at hlt
      obtain ⟨z, hz_mem, hz_lt⟩ :
          ∃ z ∈ closedSublevelComp K (fun w ↦ -f7Fn w) s 2, f7Fn 2 < f7Fn z := by
        by_contra hnone; push Not at hnone
        exact hm.2 ((closedCompMin_eq_iff K (fun _ _ h ↦ f7Fn_inj (neg_inj.mp h)) s 2 2).mpr
          ⟨self_mem_closedSublevelComp _ _ s _, fun w hw ↦ neg_le_neg (hnone w hw)⟩)
      have hz_eq6 : z = 6 := (by decide : ∀ w, f7Val 2 < f7Val w → w = 6) z
        ((f7Fn_lt_iff 2 z).mp hz_lt)
      subst hz_eq6
      have hpath : EdgePathIn K (fun w ↦ 31 < f7Val w) 2 6 :=
        edgePath_mono K (fun w (hw : -f7Fn w ≤ -f7Fn s) ↦ by
          have hs_le : f7Val s ≤ f7Val w := not_lt.mp fun h ↦
            not_le_of_gt ((f7Fn_lt_iff w s).mpr h) (neg_le_neg_iff.mp hw)
          have hs_gt := (f7Fn_lt_iff 3 s).mp hlt
          have h3 : f7Val 3 = 31 := rfl
          omega) ((mem_closedSublevelComp_iff K).mp hz_mem)
      exact not_edgePathIn_pathComplex_of_barrier (u := 2) (z := 3) (v := 6) (by decide)
        (by decide) (by decide) hpath
    · rw [elderDeath_eq_globalMax K hcand]
      have hgm : globalMax (fun w ↦ -f7Fn w) = 0 :=
        (globalMax_eq_iff (fun _ _ h ↦ f7Fn_inj (neg_inj.mp h)) 0).mpr fun v ↦
          neg_le_neg (not_lt.mp ((f7Fn_lt_iff v 0).not.mpr (by revert v; decide)))
      rw [hgm]; norm_num [f7Fn, f7Val]
  have hjoin : IsSimplifiedJoinSaddle K f7Fn η 2 := by
    refine ⟨1, (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f7Fn, f7Val]⟩,
      3, (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f7Fn, f7Val]⟩,
      not_edgePathIn_pathComplex_of_barrier (u := 1) (z := 2) (v := 3)
        (by decide) (by decide) (lt_irrefl _), ?_, ?_⟩
    · have hle : (f7Val (compMin K f7Fn 2 1) : ℝ) ≤ 23 :=
        Int.cast_le.mpr f7Val_compMin_2_1_le
      dsimp [f7Fn, f7Val] at hle ⊢; linarith
    · have hle : (f7Val (compMin K f7Fn 2 3) : ℝ) ≤ 31 :=
        Int.cast_le.mpr f7Val_compMin_2_3_le
      dsimp [f7Fn, f7Val] at hle ⊢; linarith
  have hsplit : IsSimplifiedSplitSaddle K f7Fn η 3 := by
    rw [isSimplifiedSplitSaddle_iff]
    refine ⟨2, (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f7Fn, f7Val]⟩,
      4, (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f7Fn, f7Val]⟩,
      not_edgePathIn_pathComplex_of_barrier (u := 2) (z := 3) (v := 4)
        (by decide) (by decide) (lt_irrefl _), ?_, ?_⟩
    · have hge : (63 : ℝ) ≤ f7Val (compMin K (fun z ↦ -f7Fn z) 3 2) :=
        Int.cast_le.mpr f7Val_compMin_neg_3_2_ge
      change η < -f7Fn 3 - -f7Fn (compMin K (fun z ↦ -f7Fn z) 3 2)
      dsimp [f7Fn, f7Val] at hge ⊢; linarith
    · have hge : (93 : ℝ) ≤ f7Val (compMin K (fun z ↦ -f7Fn z) 3 4) :=
        Int.cast_le.mpr f7Val_compMin_neg_3_4_ge
      change η < -f7Fn 3 - -f7Fn (compMin K (fun z ↦ -f7Fn z) 3 4)
      dsimp [f7Fn, f7Val] at hge ⊢; linarith
  have hm_nodes : ∀ v : Fin 7,
      IsSimplifiedMergeNode K f7Fn η v ↔ v = 0 ∨ v = 3 ∨ v = 2 ∨ v = 6 := by
    intro v
    constructor
    · rintro (⟨hmin, _⟩ | hsad | hmax)
      · rcases isLocalMin_f7Fn_iff.mp hmin with rfl | rfl <;> simp
      · by_cases hv : v = 2
        · exact Or.inr (Or.inr (Or.inl hv))
        · obtain ⟨w₁, hw₁, w₂, hw₂, hnot⟩ := hsad.isJoinSaddle
          rw [mem_belowLinkVerticesBy_iff, mem_linkVertices_pathComplex_iff] at hw₁ hw₂
          have hwne : w₁ ≠ w₂ := fun h ↦ hnot (h ▸ EdgePathIn.refl _ _ w₁)
          exact False.elim ((by decide : ∀ a b c : Fin 7, a ≠ 2 → b ≠ c →
            (b ≠ a ∧ (a : ℕ) ≤ b + 1 ∧ (b : ℕ) ≤ a + 1) → f7Val b < f7Val a →
            (c ≠ a ∧ (a : ℕ) ≤ c + 1 ∧ (c : ℕ) ≤ a + 1) → f7Val c < f7Val a → False)
            v w₁ w₂ hv hwne hw₁.1 ((f7Fn_lt_iff w₁ v).mp hw₁.2) hw₂.1
            ((f7Fn_lt_iff w₂ v).mp hw₂.2))
      · rw [← globalMax_eq_iff f7Fn_inj, f7Fn_globalMax] at hmax; subst hmax; simp
    · rintro (rfl | rfl | rfl | rfl)
      · refine Or.inl ⟨isLocalMin_f7Fn_iff.mpr (Or.inl rfl), ?_⟩
        rw [minPersistence_def, ← f7Fn_globalMin, elderDeath_globalMin K f7Fn_inj, f7Fn_globalMin,
          f7Fn_globalMax]
        norm_num [f7Fn, f7Val]; linarith
      · refine Or.inl ⟨isLocalMin_f7Fn_iff.mpr (Or.inr rfl), ?_⟩
        rw [minPersistence_def]
        have h2 : f7Fn 2 = 63 / 10 := by norm_num [f7Fn, f7Val]
        have h3 : f7Fn 3 = 31 / 10 := by norm_num [f7Fn, f7Val]
        linarith
      · exact Or.inr (Or.inl hjoin)
      · rw [← f7Fn_globalMax]; exact isSimplifiedMergeNode_globalMax K f7Fn η
  have hs_nodes : ∀ v : Fin 7,
      IsSimplifiedSplitNode K f7Fn η v ↔ v = 0 ∨ v = 3 ∨ v = 2 ∨ v = 6 := by
    intro v
    rw [isSimplifiedSplitNode_iff]
    constructor
    · rintro (⟨hmin, _⟩ | hsad | hmax)
      · have hmax' : IsLocalMax K f7Fn v := fun w hw ↦ neg_lt_neg_iff.mp (hmin w hw)
        rcases isLocalMax_f7Fn_iff.mp hmax' with rfl | rfl <;> simp
      · by_cases hv : v = 3
        · exact Or.inr (Or.inl hv)
        · obtain ⟨w₁, hw₁, w₂, hw₂, hnot⟩ := hsad.isJoinSaddle
          rw [mem_belowLinkVerticesBy_iff, mem_linkVertices_pathComplex_iff] at hw₁ hw₂
          have hwne : w₁ ≠ w₂ := fun h ↦ hnot (h ▸ EdgePathIn.refl _ _ w₁)
          exact False.elim ((by decide : ∀ a b c : Fin 7, a ≠ 3 → b ≠ c →
            (b ≠ a ∧ (a : ℕ) ≤ b + 1 ∧ (b : ℕ) ≤ a + 1) → f7Val a < f7Val b →
            (c ≠ a ∧ (a : ℕ) ≤ c + 1 ∧ (c : ℕ) ≤ a + 1) → f7Val a < f7Val c → False)
            v w₁ w₂ hv hwne hw₁.1 ((f7Fn_lt_iff v w₁).mp (neg_lt_neg_iff.mp hw₁.2))
            hw₂.1 ((f7Fn_lt_iff v w₂).mp (neg_lt_neg_iff.mp hw₂.2)))
      · have hmin' : IsGlobalMin f7Fn v := fun w ↦ neg_le_neg_iff.mp (hmax w)
        rw [← globalMin_eq_iff f7Fn_inj, f7Fn_globalMin] at hmin'; subst hmin'; simp
    · rintro (rfl | rfl | rfl | rfl)
      · refine Or.inr (Or.inr fun w ↦ neg_le_neg ?_)
        rw [← f7Fn_globalMin]; exact isGlobalMin_globalMin f7Fn w
      · exact Or.inr (Or.inl hsplit)
      · refine Or.inl ⟨fun w hw ↦ neg_lt_neg_iff.mpr (isLocalMax_f7Fn_iff.mpr (Or.inl rfl) w hw),
          ?_⟩
        rw [minPersistence_def]
        change η < -f7Fn (elderDeath K (fun z ↦ -f7Fn z) 2) - -f7Fn 2
        have h2 : f7Fn 2 = 63 / 10 := by norm_num [f7Fn, f7Val]
        have h3 : f7Fn 3 = 31 / 10 := by norm_num [f7Fn, f7Val]
        linarith
      · refine Or.inl ⟨fun w hw ↦ neg_lt_neg_iff.mpr (isLocalMax_f7Fn_iff.mpr (Or.inr rfl) w hw),
          ?_⟩
        rw [minPersistence_def]
        have hgm : elderDeath K (fun z ↦ -f7Fn z) 6 = 0 := by
          have hgmin : (6 : Fin 7) = globalMin (fun z ↦ -f7Fn z) := by
            rw [eq_comm, globalMin_eq_iff (fun _ _ h ↦ f7Fn_inj (neg_inj.mp h))]
            intro w; exact neg_le_neg (by rw [← f7Fn_globalMax]; exact isGlobalMax_globalMax f7Fn w)
          rw [hgmin, elderDeath_globalMin K (fun _ _ h ↦ f7Fn_inj (neg_inj.mp h)),
            globalMax_eq_iff (fun _ _ h ↦ f7Fn_inj (neg_inj.mp h))]
          intro w; exact neg_le_neg (by rw [← f7Fn_globalMin]; exact isGlobalMin_globalMin f7Fn w)
        rw [hgm]; norm_num [f7Fn, f7Val]; linarith
  have hinj_neg : Function.Injective (fun z ↦ -f7Fn z) := fun _ _ h ↦ f7Fn_inj (neg_inj.mp h)
  have hm02 : MergeTreeLe K f7Fn 0 2 := (mergeTreeLe_iff_edgePath K f7Fn_inj 0 2).mpr
    ⟨by norm_num [f7Fn, f7Val],
      (EdgePathIn.single K (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
        ((pair_mem_pathComplex_iff 0 1).mpr (by decide))).trans
        (EdgePathIn.single K (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
          ((pair_mem_pathComplex_iff 1 2).mpr (by decide)))⟩
  have hm32 : MergeTreeLe K f7Fn 3 2 := (mergeTreeLe_iff_edgePath K f7Fn_inj 3 2).mpr
    ⟨by norm_num [f7Fn, f7Val], EdgePathIn.single K (by norm_num [f7Fn, f7Val])
      (by norm_num [f7Fn, f7Val]) ((pair_mem_pathComplex_iff 3 2).mpr (by decide))⟩
  have hm36 : MergeTreeLe K f7Fn 3 6 := (mergeTreeLe_iff_edgePath K f7Fn_inj 3 6).mpr
    ⟨by norm_num [f7Fn, f7Val],
      ((EdgePathIn.single K (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
        ((pair_mem_pathComplex_iff 3 4).mpr (by decide))).trans
        (EdgePathIn.single K (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
          ((pair_mem_pathComplex_iff 4 5).mpr (by decide)))).trans
        (EdgePathIn.single K (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
          ((pair_mem_pathComplex_iff 5 6).mpr (by decide)))⟩
  have hm26 : MergeTreeLe K f7Fn 2 6 := (mergeTreeLe_iff_edgePath K f7Fn_inj 2 6).mpr
    ⟨by norm_num [f7Fn, f7Val],
      (EdgePathIn.single K (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
        ((pair_mem_pathComplex_iff 2 3).mpr (by decide))).trans
        ((mergeTreeLe_iff_edgePath K f7Fn_inj 3 6).mp hm36).2⟩
  have hm03_not : ¬ MergeTreeLe K f7Fn 0 3 := fun h ↦
    not_edgePathIn_pathComplex_of_barrier (u := 0) (z := 2) (v := 3) (by decide) (by decide)
      (by norm_num [f7Fn, f7Val]) ((mergeTreeLe_iff_edgePath K f7Fn_inj 0 3).mp h).2
  have hs23 : MergeTreeLe K (fun z ↦ -f7Fn z) 2 3 :=
    (mergeTreeLe_iff_edgePath K hinj_neg 2 3).mpr ⟨by norm_num [f7Fn, f7Val],
      EdgePathIn.single K (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
        ((pair_mem_pathComplex_iff 2 3).mpr (by decide))⟩
  have hs63 : MergeTreeLe K (fun z ↦ -f7Fn z) 6 3 :=
    (mergeTreeLe_iff_edgePath K hinj_neg 6 3).mpr ⟨by norm_num [f7Fn, f7Val],
      ((EdgePathIn.single K (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
        ((pair_mem_pathComplex_iff 6 5).mpr (by decide))).trans
        (EdgePathIn.single K (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
          ((pair_mem_pathComplex_iff 5 4).mpr (by decide)))).trans
        (EdgePathIn.single K (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
          ((pair_mem_pathComplex_iff 4 3).mpr (by decide)))⟩
  have hs30 : MergeTreeLe K (fun z ↦ -f7Fn z) 3 0 :=
    (mergeTreeLe_iff_edgePath K hinj_neg 3 0).mpr ⟨by norm_num [f7Fn, f7Val],
      ((EdgePathIn.single K (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
        ((pair_mem_pathComplex_iff 3 2).mpr (by decide))).trans
        (EdgePathIn.single K (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
          ((pair_mem_pathComplex_iff 2 1).mpr (by decide)))).trans
        (EdgePathIn.single K (by norm_num [f7Fn, f7Val]) (by norm_num [f7Fn, f7Val])
          ((pair_mem_pathComplex_iff 1 0).mpr (by decide)))⟩
  have hs62_not : ¬ MergeTreeLe K (fun z ↦ -f7Fn z) 6 2 := fun h ↦
    not_edgePathIn_pathComplex_of_barrier (u := 2) (z := 3) (v := 6) (by decide) (by decide)
      (by norm_num [f7Fn, f7Val])
      ((mergeTreeLe_iff_edgePath K hinj_neg 6 2).mp h).2.symm
  exact ⟨hjoin, hsplit, hm_nodes, hs_nodes, ⟨hm02, hm32, hm26, hm36, hm03_not⟩,
    ⟨hs23, hs63, hs30, hs62_not⟩⟩

end Path7WitnessData

end Papers.arxiv_2610_12371
