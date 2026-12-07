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

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2610_12371.SimplicialField
public import Papers.arxiv_2610_12371.SimulationOfSimplicity

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Merge Trees, Elder Rule Persistence Pairing, Split Trees, and Contour Trees

Formalizes merge trees, split trees, Elder Rule persistence pairing, persistence simplification,
and merge-tree-induced segmentations on piecewise-linear scalar fields from Sections 2.2, 3.2,
and A.4.1 of Gorski, Liang, Guo, and Wang (`arXiv:2610.12371v1`), both for injective scalar fields
and under general strict total tie-breaking orders (`*By` / Simulation of Simplicity `*SOS`).

## Main declarations

- `Papers.arxiv_2610_12371.IsConnectedComplex`, `Papers.arxiv_2610_12371.IsLocalMin`,
  `Papers.arxiv_2610_12371.IsLocalMax`, `Papers.arxiv_2610_12371.IsJoinSaddle`,
  `Papers.arxiv_2610_12371.IsSplitSaddle`, and order-parameterized `*By` variants.
- `Papers.arxiv_2610_12371.MergeTreeLe`, `Papers.arxiv_2610_12371.MergeTreeLeBy`,
  `Papers.arxiv_2610_12371.MergeTreeLeSOS`: merge tree ancestor partial orders and topological
  sublevel path equivalences.
- `Papers.arxiv_2610_12371.compMin`, `Papers.arxiv_2610_12371.compMinBy`,
  `Papers.arxiv_2610_12371.elderDeath`, `Papers.arxiv_2610_12371.elderDeathBy`,
  `Papers.arxiv_2610_12371.minPersistence`, `Papers.arxiv_2610_12371.minPersistenceBy`:
  Elder Rule persistence pairing of local minima with join saddles (and global minimum with
  global maximum).
- `Papers.arxiv_2610_12371.IsSimplifiedMergeNode`,
  `Papers.arxiv_2610_12371.IsSimplifiedMergeEdge`,
  `Papers.arxiv_2610_12371.InSimplifiedMergeRegion`, and `*By`/`*SOS` counterparts:
  persistence-simplified merge tree `M_ε(f)` and induced continuous segmentation.
-/

@[expose] public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section ExtremaAndSaddles

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V]

/-- A simplicial complex `K` is 1-skeleton connected if any two vertices are joined by a
combinatorial edge path in `K`. -/
def IsConnectedComplex : Prop :=
  ∀ u v : V, EdgePathIn K (fun _ ↦ True) u v

/-- Definitional equation for `IsConnectedComplex`. -/
theorem isConnectedComplex_def :
    IsConnectedComplex K ↔ ∀ u v : V, EdgePathIn K (fun _ ↦ True) u v :=
  Iff.rfl

/-- Characterization of `IsConnectedComplex`. -/
@[simp, grind =]
theorem isConnectedComplex_iff :
    IsConnectedComplex K ↔ ∀ u v : V, EdgePathIn K (fun _ ↦ True) u v :=
  Iff.rfl

variable [Fintype V]

/-- Link neighbors `w ∈ Lk(s)` satisfying `lt w s`. -/
noncomputable def belowLinkVerticesBy (lt : V → V → Prop) (s : V) : Finset V := by
  classical
  exact (linkVertices K s).filter fun w ↦ lt w s

/-- Membership in `belowLinkVerticesBy`. -/
@[simp, grind =]
theorem mem_belowLinkVerticesBy_iff {lt : V → V → Prop} {s w : V} :
    w ∈ belowLinkVerticesBy K lt s ↔ w ∈ linkVertices K s ∧ lt w s := by
  classical
  simp [belowLinkVerticesBy]

/-- Link neighbors of `s` with strictly smaller scalar value `f w < f s`. -/
noncomputable def belowLinkVertices (f : V → ℝ) (s : V) : Finset V :=
  belowLinkVerticesBy K (fun u v ↦ f u < f v) s

/-- Definitional equation for `belowLinkVertices`. -/
theorem belowLinkVertices_def (f : V → ℝ) (s : V) :
    belowLinkVertices K f s = belowLinkVerticesBy K (fun u v ↦ f u < f v) s :=
  rfl

/-- Membership in `belowLinkVertices`. -/
@[simp, grind =]
theorem mem_belowLinkVertices_iff {f : V → ℝ} {s w : V} :
    w ∈ belowLinkVertices K f s ↔ w ∈ linkVertices K s ∧ f w < f s :=
  mem_belowLinkVerticesBy_iff K

/-- Link neighbors `w ∈ Lk(s)` satisfying `lt s w`. -/
noncomputable def aboveLinkVerticesBy (lt : V → V → Prop) (s : V) : Finset V := by
  classical
  exact (linkVertices K s).filter fun w ↦ lt s w

/-- Membership in `aboveLinkVerticesBy`. -/
@[simp, grind =]
theorem mem_aboveLinkVerticesBy_iff {lt : V → V → Prop} {s w : V} :
    w ∈ aboveLinkVerticesBy K lt s ↔ w ∈ linkVertices K s ∧ lt s w := by
  classical
  simp [aboveLinkVerticesBy]

/-- `belowLinkVerticesBy` with reversed relation equals `aboveLinkVerticesBy`. -/
@[simp]
theorem belowLinkVerticesBy_flip (lt : V → V → Prop) (s : V) :
    belowLinkVerticesBy K (fun u v ↦ lt v u) s = aboveLinkVerticesBy K lt s := by
  ext w; simp

/-- Link neighbors of `s` with strictly larger scalar value `f s < f w`. -/
noncomputable def aboveLinkVertices (f : V → ℝ) (s : V) : Finset V :=
  aboveLinkVerticesBy K (fun u v ↦ f u < f v) s

/-- Membership in `aboveLinkVertices`. -/
@[simp, grind =]
theorem mem_aboveLinkVertices_iff {f : V → ℝ} {s w : V} :
    w ∈ aboveLinkVertices K f s ↔ w ∈ linkVertices K s ∧ f s < f w :=
  mem_aboveLinkVerticesBy_iff K

/-- `aboveLinkVertices K f s` equals `belowLinkVertices K (-f) s`. -/
@[simp]
theorem belowLinkVertices_neg (f : V → ℝ) (s : V) :
    belowLinkVertices K (fun v ↦ -f v) s = aboveLinkVertices K f s := by
  ext w
  simp only [mem_belowLinkVertices_iff, mem_aboveLinkVertices_iff, neg_lt_neg_iff]

/-- A vertex `m` is a local minimum under strict order `lt` if `lt m w` for all `w ∈ Lk(m)`. -/
def IsLocalMinBy (lt : V → V → Prop) (m : V) : Prop :=
  ∀ w ∈ linkVertices K m, lt m w

/-- Characterization of `IsLocalMinBy`. -/
@[simp, grind =]
theorem isLocalMinBy_iff {lt : V → V → Prop} {m : V} :
    IsLocalMinBy K lt m ↔ ∀ w ∈ linkVertices K m, lt m w :=
  Iff.rfl

/-- A vertex `m` is a strict local minimum of `f` on `K` if `f m < f w` for all `w ∈ Lk(m)`. -/
def IsLocalMin (f : V → ℝ) (m : V) : Prop :=
  IsLocalMinBy K (fun u v ↦ f u < f v) m

/-- Definitional equation for `IsLocalMin`. -/
theorem isLocalMin_def (f : V → ℝ) (m : V) :
    IsLocalMin K f m ↔ ∀ w ∈ linkVertices K m, f m < f w :=
  Iff.rfl

/-- Characterization of `IsLocalMin`. -/
@[simp, grind =]
theorem isLocalMin_iff {f : V → ℝ} {m : V} :
    IsLocalMin K f m ↔ ∀ w ∈ linkVertices K m, f m < f w :=
  Iff.rfl

/-- A vertex `m` is a local maximum under strict order `lt` if `lt w m` for all `w ∈ Lk(m)`. -/
def IsLocalMaxBy (lt : V → V → Prop) (m : V) : Prop :=
  ∀ w ∈ linkVertices K m, lt w m

/-- Characterization of `IsLocalMaxBy`. -/
@[simp, grind =]
theorem isLocalMaxBy_iff {lt : V → V → Prop} {m : V} :
    IsLocalMaxBy K lt m ↔ ∀ w ∈ linkVertices K m, lt w m :=
  Iff.rfl

/-- `IsLocalMinBy` under reversed `lt` coincides with `IsLocalMaxBy`. -/
theorem isLocalMinBy_flip_iff (lt : V → V → Prop) (m : V) :
    IsLocalMinBy K (fun u v ↦ lt v u) m ↔ IsLocalMaxBy K lt m :=
  Iff.rfl

/-- A vertex `m` is a strict local maximum of `f` on `K` if `f w < f m` for all `w ∈ Lk(m)`. -/
def IsLocalMax (f : V → ℝ) (m : V) : Prop :=
  IsLocalMaxBy K (fun u v ↦ f u < f v) m

/-- Definitional equation for `IsLocalMax`. -/
theorem isLocalMax_def (f : V → ℝ) (m : V) :
    IsLocalMax K f m ↔ ∀ w ∈ linkVertices K m, f w < f m :=
  Iff.rfl

/-- Characterization of `IsLocalMax`. -/
@[simp, grind =]
theorem isLocalMax_iff {f : V → ℝ} {m : V} :
    IsLocalMax K f m ↔ ∀ w ∈ linkVertices K m, f w < f m :=
  Iff.rfl

/-- `IsLocalMin K (-f) m` is equivalent to `IsLocalMax K f m`. -/
theorem isLocalMin_neg_iff (f : V → ℝ) (m : V) :
    IsLocalMin K (fun v ↦ -f v) m ↔ IsLocalMax K f m := by
  simp only [isLocalMin_iff, isLocalMax_iff, neg_lt_neg_iff]

/-- `m` is a global minimum under `lt` if no vertex satisfies `lt v m`. -/
def IsGlobalMinBy (lt : V → V → Prop) (m : V) : Prop :=
  ∀ v : V, ¬ lt v m

/-- `r` is a global maximum under `lt` if no vertex satisfies `lt r v`. -/
def IsGlobalMaxBy (lt : V → V → Prop) (r : V) : Prop :=
  ∀ v : V, ¬ lt r v

/-- `m` is a global minimum of `f` on `V`. -/
def IsGlobalMin (f : V → ℝ) (m : V) : Prop :=
  ∀ v : V, f m ≤ f v

/-- `r` is a global maximum of `f` on `V`. -/
def IsGlobalMax (f : V → ℝ) (r : V) : Prop :=
  ∀ v : V, f v ≤ f r

omit [DecidableEq V] [Fintype V] in
/-- Characterization of `IsGlobalMin` as `IsGlobalMinBy`. -/
theorem isGlobalMin_iff_isGlobalMinBy (f : V → ℝ) (m : V) :
    IsGlobalMin f m ↔ IsGlobalMinBy (fun u v ↦ f u < f v) m :=
  forall_congr' fun _ ↦ not_lt.symm

omit [DecidableEq V] [Fintype V] in
/-- Characterization of `IsGlobalMax` as `IsGlobalMaxBy`. -/
theorem isGlobalMax_iff_isGlobalMaxBy (f : V → ℝ) (r : V) :
    IsGlobalMax f r ↔ IsGlobalMaxBy (fun u v ↦ f u < f v) r :=
  forall_congr' fun _ ↦ not_lt.symm

/-- Every global minimum under a strict total order `lt` is a strict local minimum. -/
theorem isLocalMinBy_of_isGlobalMinBy {lt : V → V → Prop} [IsStrictTotalOrder V lt] {m : V}
    (hm : IsGlobalMinBy lt m) : IsLocalMinBy K lt m := fun w hw ↦ by
  have hw_ne := ((mem_linkVertices_iff K).mp hw).1
  rcases trichotomous_of lt m w with h | h | h
  · exact h
  · exact False.elim (hw_ne h.symm)
  · exact False.elim (hm w h)

/-- Every global maximum under a strict total order `lt` is a strict local maximum. -/
theorem isLocalMaxBy_of_isGlobalMaxBy {lt : V → V → Prop} [IsStrictTotalOrder V lt] {r : V}
    (hr : IsGlobalMaxBy lt r) : IsLocalMaxBy K lt r :=
  @isLocalMinBy_of_isGlobalMinBy V K _ _ (fun u v ↦ lt v u) inferInstance r hr

/-- Every global minimum of a vertex-injective field is a strict local minimum. -/
theorem isLocalMin_of_isGlobalMin {f : V → ℝ} (hinj : Function.Injective f) {m : V}
    (hm : IsGlobalMin f m) : IsLocalMin K f m :=
  have := isStrictTotalOrder_lt_of_injective hinj
  isLocalMinBy_of_isGlobalMinBy K ((isGlobalMin_iff_isGlobalMinBy f m).mp hm)

/-- Every global maximum of a vertex-injective field is a strict local maximum. -/
theorem isLocalMax_of_isGlobalMax {f : V → ℝ} (hinj : Function.Injective f) {r : V}
    (hr : IsGlobalMax f r) : IsLocalMax K f r :=
  have := isStrictTotalOrder_lt_of_injective hinj
  isLocalMaxBy_of_isGlobalMaxBy K ((isGlobalMax_iff_isGlobalMaxBy f r).mp hr)

/-- A vertex `s` is a join saddle under strict order `lt` if at least two distinct connected
components of `{z | lt z s}` meet `belowLinkVerticesBy K lt s`. -/
def IsJoinSaddleBy (lt : V → V → Prop) (s : V) : Prop :=
  ∃ w₁ ∈ belowLinkVerticesBy K lt s, ∃ w₂ ∈ belowLinkVerticesBy K lt s,
    ¬ EdgePathIn K (fun z ↦ lt z s) w₁ w₂

/-- Characterization of `IsJoinSaddleBy`. -/
@[simp, grind =]
theorem isJoinSaddleBy_iff {lt : V → V → Prop} {s : V} :
    IsJoinSaddleBy K lt s ↔
      ∃ w₁ ∈ belowLinkVerticesBy K lt s, ∃ w₂ ∈ belowLinkVerticesBy K lt s,
        ¬ EdgePathIn K (fun z ↦ lt z s) w₁ w₂ :=
  Iff.rfl

/-- A vertex `s` is a join saddle (interior node of the merge tree `M(f)`) if at least two
distinct connected components of `f⁻¹(-∞, f(s))` meet `Lk⁻(s)`. -/
def IsJoinSaddle (f : V → ℝ) (s : V) : Prop :=
  IsJoinSaddleBy K (fun u v ↦ f u < f v) s

/-- Definitional equation for `IsJoinSaddle`. -/
theorem isJoinSaddle_def (f : V → ℝ) (s : V) :
    IsJoinSaddle K f s ↔
      ∃ w₁ ∈ belowLinkVertices K f s, ∃ w₂ ∈ belowLinkVertices K f s,
        ¬ EdgePathIn K (fun z ↦ f z < f s) w₁ w₂ :=
  Iff.rfl

/-- Characterization of `IsJoinSaddle`. -/
@[simp, grind =]
theorem isJoinSaddle_iff {f : V → ℝ} {s : V} :
    IsJoinSaddle K f s ↔
      ∃ w₁ ∈ belowLinkVertices K f s, ∃ w₂ ∈ belowLinkVertices K f s,
        ¬ EdgePathIn K (fun z ↦ f z < f s) w₁ w₂ :=
  Iff.rfl

/-- A vertex `s` is a split saddle under `lt` if it is a join saddle under reversed `lt`. -/
def IsSplitSaddleBy (lt : V → V → Prop) (s : V) : Prop :=
  IsJoinSaddleBy K (fun u v ↦ lt v u) s

/-- Characterization of `IsSplitSaddleBy`. -/
@[simp, grind =]
theorem isSplitSaddleBy_iff {lt : V → V → Prop} {s : V} :
    IsSplitSaddleBy K lt s ↔
      ∃ w₁ ∈ aboveLinkVerticesBy K lt s, ∃ w₂ ∈ aboveLinkVerticesBy K lt s,
        ¬ EdgePathIn K (fun z ↦ lt s z) w₁ w₂ := by
  simp [IsSplitSaddleBy]

/-- A vertex `s` is a split saddle (interior node of the split tree `M(-f)`) if at least two
distinct connected components of `f⁻¹(f(s), ∞)` meet `Lk⁺(s)`. -/
def IsSplitSaddle (f : V → ℝ) (s : V) : Prop :=
  IsJoinSaddle K (fun v ↦ -f v) s

/-- Characterization of `IsSplitSaddle` in terms of superlevel edge paths. -/
@[simp, grind =]
theorem isSplitSaddle_iff {f : V → ℝ} {s : V} :
    IsSplitSaddle K f s ↔
      ∃ w₁ ∈ aboveLinkVertices K f s, ∃ w₂ ∈ aboveLinkVertices K f s,
        ¬ EdgePathIn K (fun z ↦ f s < f z) w₁ w₂ := by
  simp [IsSplitSaddle, isJoinSaddle_iff]

/-- Equivalence between `IsSplitSaddle K f s` and `IsSplitSaddleBy K (fun u v ↦ f u < f v) s`. -/
theorem isSplitSaddle_iff_isSplitSaddleBy (f : V → ℝ) (s : V) :
    IsSplitSaddle K f s ↔ IsSplitSaddleBy K (fun u v ↦ f u < f v) s := by
  simp only [isSplitSaddle_iff, isSplitSaddleBy_iff, mem_aboveLinkVertices_iff,
    mem_aboveLinkVerticesBy_iff]

end ExtremaAndSaddles

section MergeTreeOrder

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]

/-- Merge tree ancestor partial order `u ≤_{M(lt)} s` under strict order `lt`. -/
def MergeTreeLeBy (lt : V → V → Prop) (u s : V) : Prop :=
  u = s ∨ (lt u s ∧
    ∃ w ∈ linkVertices K s, lt w s ∧ EdgePathIn K (fun z ↦ lt z s) u w)

/-- Definitional equation for `MergeTreeLeBy`. -/
theorem mergeTreeLeBy_def (lt : V → V → Prop) (u s : V) :
    MergeTreeLeBy K lt u s ↔
      u = s ∨ (lt u s ∧
        ∃ w ∈ linkVertices K s, lt w s ∧ EdgePathIn K (fun z ↦ lt z s) u w) :=
  Iff.rfl

/-- Reflexivity of `MergeTreeLeBy`. -/
@[simp]
theorem mergeTreeLeBy_refl (lt : V → V → Prop) (u : V) : MergeTreeLeBy K lt u u :=
  Or.inl rfl

/-- Strict merge tree ancestry under `MergeTreeLeBy` implies `lt u s`. -/
theorem mergeTreeLeBy_lt_of_ne {lt : V → V → Prop} {u s : V} (h : MergeTreeLeBy K lt u s)
    (hne : u ≠ s) : lt u s := by
  rcases h with rfl | ⟨hlt, _⟩
  · exact False.elim (hne rfl)
  · exact hlt

/-- Antisymmetry of `MergeTreeLeBy` for any strict order `lt`. -/
theorem mergeTreeLeBy_antisymm {lt : V → V → Prop} [IsStrictOrder V lt] {u s : V}
    (h1 : MergeTreeLeBy K lt u s) (h2 : MergeTreeLeBy K lt s u) : u = s := by
  rcases h1 with rfl | ⟨hlt1, _⟩
  · rfl
  · rcases h2 with rfl | ⟨hlt2, _⟩
    · rfl
    · exact False.elim (asymm_of lt hlt1 hlt2)

omit [Fintype V] in
/-- Monotonicity of `EdgePathIn` under weakening the vertex predicate. -/
theorem edgePath_mono {P Q : V → Prop} (hPQ : ∀ z, P z → Q z) {u v : V}
    (h : EdgePathIn K P u v) : EdgePathIn K Q u v := by
  induction h with
  | refl => exact EdgePathIn.refl K Q u
  | @tail a b _ hab ih =>
    exact ih.trans (EdgePathIn.single K (hPQ a hab.1) (hPQ b hab.2.1) hab.2.2)

/-- Transitivity of `MergeTreeLeBy` for any strict order `lt`. -/
theorem mergeTreeLeBy_trans {lt : V → V → Prop} [IsStrictOrder V lt] {u s r : V}
    (h1 : MergeTreeLeBy K lt u s) (h2 : MergeTreeLeBy K lt s r) : MergeTreeLeBy K lt u r := by
  rcases h1 with rfl | ⟨hus, w₁, hw₁_lk, hw₁_lt, hpath1⟩
  · exact h2
  · rcases h2 with rfl | ⟨hsr, w₂, hw₂_lk, hw₂_lt, hpath2⟩
    · exact Or.inr ⟨hus, w₁, hw₁_lk, hw₁_lt, hpath1⟩
    · refine Or.inr ⟨trans_of lt hus hsr, w₂, hw₂_lk, hw₂_lt, ?_⟩
      have h1' : EdgePathIn K (fun z ↦ lt z r) u w₁ :=
        edgePath_mono K (fun _ hz ↦ trans_of lt hz hsr) hpath1
      have hws : EdgePathIn K (fun z ↦ lt z r) w₁ s :=
        EdgePathIn.single K (P := fun z ↦ lt z r) (trans_of lt hw₁_lt hsr) hsr
          (Finset.pair_comm s w₁ ▸ ((mem_linkVertices_iff K).mp hw₁_lk).2)
      exact (h1'.trans hws).trans hpath2

/-- `MergeTreeLeBy K lt` is a partial order whenever `lt` is a strict order. -/
instance instIsPartialOrderMergeTreeLeBy (lt : V → V → Prop) [IsStrictOrder V lt] :
    IsPartialOrder V (MergeTreeLeBy K lt) where
  refl := mergeTreeLeBy_refl K lt
  trans _ _ _ := mergeTreeLeBy_trans K
  antisymm _ _ := mergeTreeLeBy_antisymm K

/-- Under a strict total order `lt`, `MergeTreeLeBy K lt u s` holds iff `¬ lt s u` and `u` is
connected to `s` by a simplicial edge path satisfying `¬ lt s z`. -/
theorem mergeTreeLeBy_iff_edgePath {lt : V → V → Prop} [IsStrictTotalOrder V lt] (u s : V) :
    MergeTreeLeBy K lt u s ↔ ¬ lt s u ∧ EdgePathIn K (fun z ↦ ¬ lt s z) u s := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rcases h with rfl | ⟨hlt, _⟩
      · exact irrefl_of lt _
      · exact asymm_of lt hlt
    · rcases h with rfl | ⟨_, w, hw_lk, hw_lt, hpath⟩
      · exact EdgePathIn.refl K _ u
      · have hpath' := edgePath_mono K (fun _ hz ↦ asymm_of lt hz) hpath
        exact hpath'.trans (EdgePathIn.single K (P := fun z ↦ ¬ lt s z)
          (asymm_of lt hw_lt) (irrefl_of lt s)
          (Finset.pair_comm s w ▸ ((mem_linkVertices_iff K).mp hw_lk).2))
  · rintro ⟨hle, hpath⟩
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl rfl
    | @head a b hab h_bs ih =>
      by_cases has : a = s
      · exact has ▸ Or.inl rfl
      · have halt : lt a s :=
          ((trichotomous_of lt a s).resolve_right (Or.rec has hab.1))
        rcases ih hab.2.1 with rfl | ⟨hblt, w, hw_lk, hw_lt, hbw⟩
        · exact Or.inr ⟨halt, a, (mem_linkVertices_iff K).mpr
            ⟨has, Finset.pair_comm a b ▸ hab.2.2⟩, halt, EdgePathIn.refl K _ a⟩
        · exact Or.inr ⟨halt, w, hw_lk, hw_lt,
            (EdgePathIn.single K (P := fun z ↦ lt z s) halt hblt hab.2.2).trans hbw⟩

/-- Ancestors of any vertex `u` in `MergeTreeLeBy` form a chain ordered by `lt`. -/
theorem mergeTreeLeBy_chain_of_le {lt : V → V → Prop} [IsStrictTotalOrder V lt] {u s₁ s₂ : V}
    (h1 : MergeTreeLeBy K lt u s₁) (h2 : MergeTreeLeBy K lt u s₂) (hle : ¬ lt s₂ s₁) :
    MergeTreeLeBy K lt s₁ s₂ := by
  rw [mergeTreeLeBy_iff_edgePath K] at h1 h2 ⊢
  refine ⟨hle, (edgePath_mono K (fun x hx hs2x ↦ ?_) h1.2).symm.trans h2.2⟩
  rcases trichotomous_of lt s₂ s₁ with hc | rfl | hc
  · exact hle hc
  · exact hx hs2x
  · exact hx (trans_of lt hc hs2x)

/-- Any two ancestors of `u` in `MergeTreeLeBy` are comparable. -/
theorem mergeTreeLeBy_total_ancestors {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    {u s₁ s₂ : V} (h1 : MergeTreeLeBy K lt u s₁) (h2 : MergeTreeLeBy K lt u s₂) :
    MergeTreeLeBy K lt s₁ s₂ ∨ MergeTreeLeBy K lt s₂ s₁ := by
  rcases trichotomous_of lt s₁ s₂ with h | rfl | h
  · exact Or.inl (mergeTreeLeBy_chain_of_le K h1 h2 (asymm_of lt h))
  · exact Or.inl (mergeTreeLeBy_refl K lt _)
  · exact Or.inr (mergeTreeLeBy_chain_of_le K h2 h1 (asymm_of lt h))

/-- Strict sublevel edge connectivity preserves strict merge tree ancestry under `MergeTreeLeBy`.
-/
theorem mergeTreeLeBy_of_edgePath_strict {lt : V → V → Prop} [IsStrictOrder V lt] {u v s : V}
    (huv : EdgePathIn K (fun z ↦ lt z s) u v) (hv : MergeTreeLeBy K lt v s) :
    MergeTreeLeBy K lt u s := by
  induction huv using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | @head a b hab _ ih =>
    rcases ih with rfl | ⟨_, w, hw_lk, hw_lt, hbw⟩
    · exact absurd hab.2.1 (irrefl_of lt _)
    · exact Or.inr ⟨hab.1, w, hw_lk, hw_lt,
        (EdgePathIn.single K (P := fun z ↦ lt z s) hab.1 hab.2.1 hab.2.2).trans hbw⟩

/-- On a connected complex `K`, every vertex descends in `MergeTreeLeBy` from a global maximum.
-/
theorem mergeTreeLeBy_globalMax (hconn : IsConnectedComplex K) {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {r : V} (hr : IsGlobalMaxBy lt r) (u : V) :
    MergeTreeLeBy K lt u r :=
  (mergeTreeLeBy_iff_edgePath K u r).mpr
    ⟨hr u, edgePath_mono K (fun z _ ↦ hr z) (hconn u r)⟩

/-- Merge tree ancestor partial order `u ≤_{M(f)} s` (`s` is an ancestor of `u` in `M(f)`):
either `u = s`, or `f u < f s` and `u` is connected in `f⁻¹(-∞, f(s))` to a neighbor `w ∈ Lk⁻(s)`.
-/
def MergeTreeLe (f : V → ℝ) (u s : V) : Prop :=
  MergeTreeLeBy K (fun a b ↦ f a < f b) u s

/-- Definitional equation for `MergeTreeLe`. -/
theorem mergeTreeLe_def (f : V → ℝ) (u s : V) :
    MergeTreeLe K f u s ↔
      u = s ∨ (f u < f s ∧
        ∃ w ∈ linkVertices K s, f w < f s ∧ EdgePathIn K (fun z ↦ f z < f s) u w) :=
  Iff.rfl

/-- Reflexivity of `MergeTreeLe`. -/
@[simp]
theorem mergeTreeLe_refl (f : V → ℝ) (u : V) : MergeTreeLe K f u u :=
  mergeTreeLeBy_refl K _ u

/-- `MergeTreeLe K f u s` implies `f u ≤ f s`. -/
theorem mergeTreeLe_le {f : V → ℝ} {u s : V} (h : MergeTreeLe K f u s) : f u ≤ f s := by
  rcases h with rfl | ⟨hlt, _⟩
  · exact le_rfl
  · exact hlt.le

/-- Strict merge tree ancestry `MergeTreeLe K f u s ∧ u ≠ s` implies `f u < f s`. -/
theorem mergeTreeLe_lt_of_ne {f : V → ℝ} {u s : V} (h : MergeTreeLe K f u s) (hne : u ≠ s) :
    f u < f s :=
  mergeTreeLeBy_lt_of_ne K h hne

/-- Antisymmetry of `MergeTreeLe`. -/
theorem mergeTreeLe_antisymm {f : V → ℝ} {u s : V}
    (h1 : MergeTreeLe K f u s) (h2 : MergeTreeLe K f s u) : u = s :=
  have : IsStrictOrder V (fun a b ↦ f a < f b) :=
    { irrefl := fun _ ↦ lt_irrefl _, trans := fun _ _ _ ↦ lt_trans }
  mergeTreeLeBy_antisymm K h1 h2

/-- Transitivity of `MergeTreeLe`. -/
theorem mergeTreeLe_trans {f : V → ℝ} {u s r : V}
    (h1 : MergeTreeLe K f u s) (h2 : MergeTreeLe K f s r) : MergeTreeLe K f u r :=
  have : IsStrictOrder V (fun a b ↦ f a < f b) :=
    { irrefl := fun _ ↦ lt_irrefl _, trans := fun _ _ _ ↦ lt_trans }
  mergeTreeLeBy_trans K h1 h2

/-- `MergeTreeLe K f` is a partial order on `V`. -/
instance instIsPartialOrderMergeTreeLe (f : V → ℝ) : IsPartialOrder V (MergeTreeLe K f) where
  refl := mergeTreeLe_refl K f
  trans _ _ _ := mergeTreeLe_trans K
  antisymm _ _ := mergeTreeLe_antisymm K

/-- For a vertex-injective field `f`, `MergeTreeLe K f u s` holds iff `f u ≤ f s` and `u` is
connected to `s` by a simplicial edge path staying at or below `f s`. -/
theorem mergeTreeLe_iff_edgePath {f : V → ℝ} (hinj : Function.Injective f) (u s : V) :
    MergeTreeLe K f u s ↔ f u ≤ f s ∧ EdgePathIn K (fun z ↦ f z ≤ f s) u s := by
  have := isStrictTotalOrder_lt_of_injective hinj
  simpa only [MergeTreeLe, not_lt] using
    mergeTreeLeBy_iff_edgePath K (lt := fun a b ↦ f a < f b) u s

/-- Topological sublevel path equivalence for `MergeTreeLe` on `Realization K`. -/
theorem mergeTreeLe_iff_joinedIn {f : V → ℝ} (hinj : Function.Injective f) (u s : V) :
    MergeTreeLe K f u s ↔
      f u ≤ f s ∧ JoinedIn (sublevelSet K f (f s)) (vertex K u) (vertex K s) := by
  rw [mergeTreeLe_iff_edgePath K hinj]
  exact and_congr_right fun hu ↦
    ⟨joinedIn_sublevel_of_edgePath K hu, edgePath_of_joinedIn_sublevel K⟩

/-- Ancestors of any vertex `u` in `MergeTreeLe` form a chain ordered by `f`. -/
theorem mergeTreeLe_chain_of_le {f : V → ℝ} (hinj : Function.Injective f) {u s₁ s₂ : V}
    (h1 : MergeTreeLe K f u s₁) (h2 : MergeTreeLe K f u s₂) (hle : f s₁ ≤ f s₂) :
    MergeTreeLe K f s₁ s₂ :=
  have := isStrictTotalOrder_lt_of_injective hinj
  mergeTreeLeBy_chain_of_le K h1 h2 (not_lt.mpr hle)

/-- Any two ancestors of `u` in `MergeTreeLe` are comparable. -/
theorem mergeTreeLe_total_ancestors {f : V → ℝ} (hinj : Function.Injective f) {u s₁ s₂ : V}
    (h1 : MergeTreeLe K f u s₁) (h2 : MergeTreeLe K f u s₂) :
    MergeTreeLe K f s₁ s₂ ∨ MergeTreeLe K f s₂ s₁ :=
  have := isStrictTotalOrder_lt_of_injective hinj
  mergeTreeLeBy_total_ancestors K h1 h2

/-- Strict sublevel edge connectivity preserves strict merge tree ancestry. -/
theorem mergeTreeLe_of_edgePath_strict {f : V → ℝ} {u v s : V}
    (huv : EdgePathIn K (fun z ↦ f z < f s) u v) (hv : MergeTreeLe K f v s) :
    MergeTreeLe K f u s :=
  have : IsStrictOrder V (fun a b ↦ f a < f b) :=
    { irrefl := fun _ ↦ lt_irrefl _, trans := fun _ _ _ ↦ lt_trans }
  mergeTreeLeBy_of_edgePath_strict K huv hv

/-- On a connected complex `K`, every vertex descends in `MergeTreeLe` from the global maximum. -/
theorem mergeTreeLe_globalMax (hconn : IsConnectedComplex K) {f : V → ℝ}
    (hinj : Function.Injective f) {r : V} (hr : IsGlobalMax f r) (u : V) :
    MergeTreeLe K f u r :=
  have := isStrictTotalOrder_lt_of_injective hinj
  mergeTreeLeBy_globalMax K hconn ((isGlobalMax_iff_isGlobalMaxBy f r).mp hr) u

end MergeTreeOrder

section ElderRuleAndPersistence

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]

/-- Finite set of vertices reachable from `x` in `{w | lt w s}`. -/
noncomputable def sublevelCompBy (lt : V → V → Prop) (s x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun z ↦ EdgePathIn K (fun w ↦ lt w s) x z

/-- Membership in `sublevelCompBy`. -/
@[simp, grind =]
theorem mem_sublevelCompBy_iff {lt : V → V → Prop} {s x z : V} :
    z ∈ sublevelCompBy K lt s x ↔ EdgePathIn K (fun w ↦ lt w s) x z := by
  classical
  simp [sublevelCompBy]

/-- Reflexive membership in `sublevelCompBy`. -/
theorem self_mem_sublevelCompBy (lt : V → V → Prop) (s x : V) :
    x ∈ sublevelCompBy K lt s x :=
  (mem_sublevelCompBy_iff K).mpr (EdgePathIn.refl K _ x)

/-- Two vertices joined in `{w | lt w s}` induce identical `sublevelCompBy` sets. -/
theorem sublevelCompBy_eq_of_edgePath {lt : V → V → Prop} {s x y : V}
    (h : EdgePathIn K (fun w ↦ lt w s) x y) :
    sublevelCompBy K lt s x = sublevelCompBy K lt s y := by
  ext z
  simp only [mem_sublevelCompBy_iff]
  exact ⟨fun hxz ↦ h.symm.trans hxz, fun hyz ↦ h.trans hyz⟩

/-- Canonical `lt`-minimum vertex in the connected component of `x` in `{w | lt w s}`. -/
noncomputable def compMinBy (lt : V → V → Prop) [IsStrictTotalOrder V lt] (s x : V) : V :=
  minRel lt (sublevelCompBy K lt s x) ⟨x, self_mem_sublevelCompBy K lt s x⟩

/-- `compMinBy K lt s x` belongs to `sublevelCompBy K lt s x`. -/
theorem compMinBy_mem (lt : V → V → Prop) [IsStrictTotalOrder V lt] (s x : V) :
    compMinBy K lt s x ∈ sublevelCompBy K lt s x :=
  minRel_mem lt _ _

/-- No vertex in `sublevelCompBy K lt s x` is `lt`-smaller than `compMinBy K lt s x`. -/
theorem compMinBy_not_lt (lt : V → V → Prop) [IsStrictTotalOrder V lt] (s x : V) {z : V}
    (hz : z ∈ sublevelCompBy K lt s x) : ¬ lt z (compMinBy K lt s x) :=
  minRel_not_lt lt _ _ hz

/-- If `lt` extends `<` on `f`, `compMinBy K lt s x` minimizes `f` on `sublevelCompBy K lt s x`. -/
theorem compMinBy_le_f {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (hlt : ∀ {u v : V}, f u < f v → lt u v) (s x : V) {z : V}
    (hz : z ∈ sublevelCompBy K lt s x) : f (compMinBy K lt s x) ≤ f z := by
  by_contra hnot
  exact compMinBy_not_lt K lt s x hz (hlt (not_le.mp hnot))

/-- Uniqueness characterization of `compMinBy`. -/
theorem compMinBy_eq_iff (lt : V → V → Prop) [IsStrictTotalOrder V lt] (s x m : V) :
    compMinBy K lt s x = m ↔
      m ∈ sublevelCompBy K lt s x ∧ ∀ z ∈ sublevelCompBy K lt s x, ¬ lt z m :=
  minRel_eq_iff lt _ _ m

/-- `w` is connected to `compMinBy K lt s w` in `{z | lt z s}`. -/
theorem compMinBy_edgePath {lt : V → V → Prop} [IsStrictTotalOrder V lt] (s w : V) :
    EdgePathIn K (fun z ↦ lt z s) w (compMinBy K lt s w) :=
  (mem_sublevelCompBy_iff K).mp (compMinBy_mem K lt s w)

/-- Invariance of `compMinBy` across connected vertices in `{w | lt w s}`. -/
theorem compMinBy_congr (lt : V → V → Prop) [IsStrictTotalOrder V lt] {s x y : V}
    (h : EdgePathIn K (fun w ↦ lt w s) x y) : compMinBy K lt s x = compMinBy K lt s y := by
  rw [compMinBy_eq_iff, sublevelCompBy_eq_of_edgePath K h]
  exact ⟨compMinBy_mem K lt s y, fun _ hz ↦ compMinBy_not_lt K lt s y hz⟩

private lemma lt_of_mem_sublevelCompBy {lt : V → V → Prop} {s x z : V} (hx : lt x s)
    (hz : z ∈ sublevelCompBy K lt s x) : lt z s := by
  rw [mem_sublevelCompBy_iff] at hz
  induction hz with
  | refl => exact hx
  | @tail _ _ _ hab _ => exact hab.2.1

/-- Whenever `lt x s`, `compMinBy K lt s x` is a strict local minimum under `lt`. -/
theorem isLocalMinBy_compMinBy (lt : V → V → Prop) [IsStrictTotalOrder V lt] {s x : V}
    (hx : lt x s) : IsLocalMinBy K lt (compMinBy K lt s x) := by
  intro w hw
  have hm_mem := compMinBy_mem K lt s x
  have hm_lt : lt (compMinBy K lt s x) s := lt_of_mem_sublevelCompBy K hx hm_mem
  have hw_ne : w ≠ compMinBy K lt s x := ((mem_linkVertices_iff K).mp hw).1
  by_contra hnot
  have hw_lt : lt w (compMinBy K lt s x) :=
    (trichotomous_of lt w (compMinBy K lt s x)).resolve_right (Or.rec hw_ne hnot)
  have hw_mem : w ∈ sublevelCompBy K lt s x := by
    rw [mem_sublevelCompBy_iff] at hm_mem ⊢
    exact hm_mem.trans (EdgePathIn.single K (P := fun z ↦ lt z s) hm_lt (trans_of lt hw_lt hm_lt)
      ((mem_linkVertices_iff K).mp hw).2)
  exact compMinBy_not_lt K lt s x hw_mem hw_lt

/-- Finite set of vertices reachable from `x` in `f⁻¹(-∞, f(s))`. -/
noncomputable def sublevelComp (f : V → ℝ) (s x : V) : Finset V :=
  sublevelCompBy K (fun u v ↦ f u < f v) s x

/-- Membership in `sublevelComp`. -/
@[simp, grind =]
theorem mem_sublevelComp_iff {f : V → ℝ} {s x z : V} :
    z ∈ sublevelComp K f s x ↔ EdgePathIn K (fun w ↦ f w < f s) x z :=
  mem_sublevelCompBy_iff K

/-- Reflexive membership in `sublevelComp`. -/
theorem self_mem_sublevelComp (f : V → ℝ) (s x : V) :
    x ∈ sublevelComp K f s x :=
  self_mem_sublevelCompBy K _ s x

/-- Two vertices joined in `f⁻¹(-∞, f(s))` induce identical `sublevelComp` sets. -/
theorem sublevelComp_eq_of_edgePath {f : V → ℝ} {s x y : V}
    (h : EdgePathIn K (fun w ↦ f w < f s) x y) :
    sublevelComp K f s x = sublevelComp K f s y :=
  sublevelCompBy_eq_of_edgePath K h

/-- Canonical minimum-value vertex in the connected component of `x` in `f⁻¹(-∞, f(s))`. -/
noncomputable def compMin (f : V → ℝ) (s x : V) : V :=
  Classical.choose ((sublevelComp K f s x).exists_min_image f ⟨x, self_mem_sublevelComp K f s x⟩)

/-- `compMin K f s x` belongs to `sublevelComp K f s x`. -/
theorem compMin_mem (f : V → ℝ) (s x : V) :
    compMin K f s x ∈ sublevelComp K f s x :=
  (Classical.choose_spec
    ((sublevelComp K f s x).exists_min_image f ⟨x, self_mem_sublevelComp K f s x⟩)).1

/-- `compMin K f s x` minimizes `f` across `sublevelComp K f s x`. -/
theorem compMin_le (f : V → ℝ) (s x : V) {z : V} (hz : z ∈ sublevelComp K f s x) :
    f (compMin K f s x) ≤ f z :=
  (Classical.choose_spec
    ((sublevelComp K f s x).exists_min_image f ⟨x, self_mem_sublevelComp K f s x⟩)).2 z hz

/-- When `f` is vertex-injective, `compMinBy` for `<` coincides with `compMin`. -/
theorem compMinBy_eq_compMin {f : V → ℝ} (hinj : Function.Injective f) (s x : V) :
    @compMinBy V K _ _ (fun u v ↦ f u < f v) (isStrictTotalOrder_lt_of_injective hinj) s x =
      compMin K f s x := by
  have := isStrictTotalOrder_lt_of_injective hinj
  exact hinj (le_antisymm
    (compMinBy_le_f K (lt := fun u v ↦ f u < f v) (fun h ↦ h) s x (compMin_mem K f s x))
    (compMin_le K f s x (compMinBy_mem K (fun u v ↦ f u < f v) s x)))

/-- When `f` is vertex-injective, `compMinBy` for flipped `<` coincides with `compMin (-f)`. -/
theorem compMinBy_flip_eq_compMin_neg {f : V → ℝ} (hinj : Function.Injective f) (s x : V) :
    @compMinBy V K _ _ (fun u v ↦ f v < f u)
      (have := isStrictTotalOrder_lt_of_injective hinj; inferInstance) s x =
      compMin K (fun v ↦ -f v) s x := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have hlt : ∀ {u v : V}, -f u < -f v → f v < f u := fun h ↦ neg_lt_neg_iff.mp h
  have heq : sublevelCompBy K (fun u v ↦ f v < f u) s x = sublevelComp K (fun v ↦ -f v) s x := by
    ext z; simp only [mem_sublevelCompBy_iff, mem_sublevelComp_iff, neg_lt_neg_iff]
  have h1 := compMinBy_le_f K (f := fun v ↦ -f v) (lt := fun u v ↦ f v < f u) hlt s x
    (heq.symm ▸ compMin_mem K (fun v ↦ -f v) s x)
  have h2 := compMin_le K (fun v ↦ -f v) s x
    (heq ▸ @compMinBy_mem V K _ _ (fun u v ↦ f v < f u) inferInstance s x)
  exact hinj (neg_inj.mp (le_antisymm h1 h2))

/-- Uniqueness characterization of `compMin` for vertex-injective fields. -/
theorem compMin_eq_iff {f : V → ℝ} (hinj : Function.Injective f) (s x m : V) :
    compMin K f s x = m ↔
      m ∈ sublevelComp K f s x ∧ ∀ z ∈ sublevelComp K f s x, f m ≤ f z := by
  have := isStrictTotalOrder_lt_of_injective hinj
  rw [← compMinBy_eq_compMin K hinj]
  simpa only [sublevelComp, not_lt] using compMinBy_eq_iff K (fun u v ↦ f u < f v) s x m

/-- Invariance of `compMin` across connected vertices in `f⁻¹(-∞, f(s))`. -/
theorem compMin_congr {f : V → ℝ} (hinj : Function.Injective f) {s x y : V}
    (h : EdgePathIn K (fun w ↦ f w < f s) x y) :
    compMin K f s x = compMin K f s y := by
  have := isStrictTotalOrder_lt_of_injective hinj
  rw [← compMinBy_eq_compMin K hinj, ← compMinBy_eq_compMin K hinj]
  exact compMinBy_congr K (fun u v ↦ f u < f v) h

/-- For a vertex-injective field `f` and `f x < f s`, `compMin K f s x` is a strict local
minimum. -/
theorem isLocalMin_compMin {f : V → ℝ} (hinj : Function.Injective f) {s x : V}
    (hx : f x < f s) : IsLocalMin K f (compMin K f s x) := by
  have := isStrictTotalOrder_lt_of_injective hinj
  rw [← compMinBy_eq_compMin K hinj]
  exact isLocalMinBy_compMinBy K (fun u v ↦ f u < f v) hx

/-- Finite set of vertices reachable from `x` in `{w | ¬ lt s w}`. -/
noncomputable def closedSublevelCompBy (lt : V → V → Prop) (s x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun z ↦ EdgePathIn K (fun w ↦ ¬ lt s w) x z

/-- Membership in `closedSublevelCompBy`. -/
@[simp, grind =]
theorem mem_closedSublevelCompBy_iff {lt : V → V → Prop} {s x z : V} :
    z ∈ closedSublevelCompBy K lt s x ↔ EdgePathIn K (fun w ↦ ¬ lt s w) x z := by
  classical
  simp [closedSublevelCompBy]

/-- Reflexive membership in `closedSublevelCompBy`. -/
theorem self_mem_closedSublevelCompBy (lt : V → V → Prop) (s x : V) :
    x ∈ closedSublevelCompBy K lt s x :=
  (mem_closedSublevelCompBy_iff K).mpr (EdgePathIn.refl K _ x)

/-- Canonical `lt`-minimum vertex in `closedSublevelCompBy K lt s x`. -/
noncomputable def closedCompMinBy (lt : V → V → Prop) [IsStrictTotalOrder V lt] (s x : V) : V :=
  minRel lt (closedSublevelCompBy K lt s x) ⟨x, self_mem_closedSublevelCompBy K lt s x⟩

/-- `closedCompMinBy K lt s x` belongs to `closedSublevelCompBy K lt s x`. -/
theorem closedCompMinBy_mem (lt : V → V → Prop) [IsStrictTotalOrder V lt] (s x : V) :
    closedCompMinBy K lt s x ∈ closedSublevelCompBy K lt s x :=
  minRel_mem lt _ _

/-- No vertex in `closedSublevelCompBy K lt s x` is `lt`-smaller than `closedCompMinBy`. -/
theorem closedCompMinBy_not_lt (lt : V → V → Prop) [IsStrictTotalOrder V lt] (s x : V) {z : V}
    (hz : z ∈ closedSublevelCompBy K lt s x) : ¬ lt z (closedCompMinBy K lt s x) :=
  minRel_not_lt lt _ _ hz

/-- Uniqueness characterization of `closedCompMinBy`. -/
theorem closedCompMinBy_eq_iff (lt : V → V → Prop) [IsStrictTotalOrder V lt] (s x m : V) :
    closedCompMinBy K lt s x = m ↔
      m ∈ closedSublevelCompBy K lt s x ∧ ∀ z ∈ closedSublevelCompBy K lt s x, ¬ lt z m :=
  minRel_eq_iff lt _ _ m

/-- Finite set of vertices reachable from `x` in the closed sublevel set `f⁻¹(-∞, f(s)]`. -/
noncomputable def closedSublevelComp (f : V → ℝ) (s x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun z ↦ EdgePathIn K (fun w ↦ f w ≤ f s) x z

/-- Membership in `closedSublevelComp`. -/
@[simp, grind =]
theorem mem_closedSublevelComp_iff {f : V → ℝ} {s x z : V} :
    z ∈ closedSublevelComp K f s x ↔ EdgePathIn K (fun w ↦ f w ≤ f s) x z := by
  classical
  simp [closedSublevelComp]

/-- Reflexive membership in `closedSublevelComp`. -/
theorem self_mem_closedSublevelComp (f : V → ℝ) (s x : V) :
    x ∈ closedSublevelComp K f s x :=
  (mem_closedSublevelComp_iff K).mpr (EdgePathIn.refl K _ x)

/-- Canonical minimum-value vertex in the connected component of `x` in `f⁻¹(-∞, f(s)]`. -/
noncomputable def closedCompMin (f : V → ℝ) (s x : V) : V :=
  Classical.choose
    ((closedSublevelComp K f s x).exists_min_image f ⟨x, self_mem_closedSublevelComp K f s x⟩)

/-- `closedCompMin K f s x` belongs to `closedSublevelComp K f s x`. -/
theorem closedCompMin_mem (f : V → ℝ) (s x : V) :
    closedCompMin K f s x ∈ closedSublevelComp K f s x :=
  (Classical.choose_spec
    ((closedSublevelComp K f s x).exists_min_image f
      ⟨x, self_mem_closedSublevelComp K f s x⟩)).1

/-- `closedCompMin K f s x` minimizes `f` across `closedSublevelComp K f s x`. -/
theorem closedCompMin_le (f : V → ℝ) (s x : V) {z : V} (hz : z ∈ closedSublevelComp K f s x) :
    f (closedCompMin K f s x) ≤ f z :=
  (Classical.choose_spec
    ((closedSublevelComp K f s x).exists_min_image f
      ⟨x, self_mem_closedSublevelComp K f s x⟩)).2 z hz

private lemma closedSublevelCompBy_eq_closedSublevelComp (f : V → ℝ) (s x : V) :
    closedSublevelCompBy K (fun u v ↦ f u < f v) s x = closedSublevelComp K f s x := by
  ext z; simp only [mem_closedSublevelCompBy_iff, mem_closedSublevelComp_iff, not_lt]

/-- When `f` is vertex-injective, `closedCompMinBy` for `<` coincides with `closedCompMin`. -/
theorem closedCompMinBy_eq_closedCompMin {f : V → ℝ} (hinj : Function.Injective f) (s x : V) :
    @closedCompMinBy V K _ _ (fun u v ↦ f u < f v) (isStrictTotalOrder_lt_of_injective hinj) s x =
      closedCompMin K f s x := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have heq := closedSublevelCompBy_eq_closedSublevelComp K f s x
  have hmem1 : closedCompMinBy K (fun u v ↦ f u < f v) s x ∈ closedSublevelComp K f s x :=
    heq ▸ closedCompMinBy_mem K _ s x
  have hmem2 : closedCompMin K f s x ∈ closedSublevelCompBy K (fun u v ↦ f u < f v) s x :=
    heq ▸ closedCompMin_mem K f s x
  exact hinj (le_antisymm
    (not_lt.mp (closedCompMinBy_not_lt K _ s x hmem2)) (closedCompMin_le K f s x hmem1))

/-- Uniqueness characterization of `closedCompMin` for vertex-injective fields. -/
theorem closedCompMin_eq_iff {f : V → ℝ} (hinj : Function.Injective f) (s x m : V) :
    closedCompMin K f s x = m ↔
      m ∈ closedSublevelComp K f s x ∧ ∀ z ∈ closedSublevelComp K f s x, f m ≤ f z := by
  have := isStrictTotalOrder_lt_of_injective hinj
  rw [← closedCompMinBy_eq_closedCompMin K hinj, closedCompMinBy_eq_iff]
  simp only [closedSublevelCompBy_eq_closedSublevelComp, not_lt]

/-- Global minimum vertex under strict total order `lt`. -/
noncomputable def globalMinBy [Nonempty V] (lt : V → V → Prop) [IsStrictTotalOrder V lt] : V :=
  minRel lt Finset.univ Finset.univ_nonempty

omit [DecidableEq V] in
/-- `globalMinBy lt` satisfies `IsGlobalMinBy lt`. -/
theorem isGlobalMinBy_globalMinBy [Nonempty V] (lt : V → V → Prop) [IsStrictTotalOrder V lt] :
    IsGlobalMinBy lt (globalMinBy lt) := fun v ↦ minRel_not_lt lt _ _ (Finset.mem_univ v)

omit [DecidableEq V] in
/-- Uniqueness characterization of `globalMinBy`. -/
theorem globalMinBy_eq_iff [Nonempty V] (lt : V → V → Prop) [IsStrictTotalOrder V lt] (m : V) :
    globalMinBy lt = m ↔ IsGlobalMinBy lt m := by
  simpa only [globalMinBy, IsGlobalMinBy, Finset.mem_univ, true_and, forall_const] using
    minRel_eq_iff lt Finset.univ Finset.univ_nonempty m

/-- Global maximum vertex under strict total order `lt`. -/
noncomputable def globalMaxBy [Nonempty V] (lt : V → V → Prop) [IsStrictTotalOrder V lt] : V :=
  maxRel lt Finset.univ Finset.univ_nonempty

omit [DecidableEq V] in
/-- `globalMaxBy lt` satisfies `IsGlobalMaxBy lt`. -/
theorem isGlobalMaxBy_globalMaxBy [Nonempty V] (lt : V → V → Prop) [IsStrictTotalOrder V lt] :
    IsGlobalMaxBy lt (globalMaxBy lt) := fun v ↦ maxRel_not_lt lt _ _ (Finset.mem_univ v)

omit [DecidableEq V] in
/-- Uniqueness characterization of `globalMaxBy`. -/
theorem globalMaxBy_eq_iff [Nonempty V] (lt : V → V → Prop) [IsStrictTotalOrder V lt] (r : V) :
    globalMaxBy lt = r ↔ IsGlobalMaxBy lt r := by
  simpa only [globalMaxBy, IsGlobalMaxBy, Finset.mem_univ, true_and, forall_const] using
    maxRel_eq_iff lt Finset.univ Finset.univ_nonempty r

/-- Global minimum vertex of `f` on a nonempty finite vertex set `V`. -/
noncomputable def globalMin [Nonempty V] (f : V → ℝ) : V :=
  Classical.choose (Finset.univ.exists_min_image f Finset.univ_nonempty)

omit [DecidableEq V] in
/-- `globalMin` minimizes `f` across `V`. -/
theorem isGlobalMin_globalMin [Nonempty V] (f : V → ℝ) : IsGlobalMin f (globalMin f) :=
  fun v ↦ (Classical.choose_spec
    (Finset.univ.exists_min_image f Finset.univ_nonempty)).2 v (Finset.mem_univ v)

omit [DecidableEq V] in
/-- When `f` is vertex-injective, `globalMinBy` for `<` coincides with `globalMin f`. -/
theorem globalMinBy_eq_globalMin [Nonempty V] {f : V → ℝ} (hinj : Function.Injective f) :
    @globalMinBy V _ _ (fun u v ↦ f u < f v) (isStrictTotalOrder_lt_of_injective hinj) =
      globalMin f := by
  have := isStrictTotalOrder_lt_of_injective hinj
  exact hinj (le_antisymm
    (not_lt.mp (isGlobalMinBy_globalMinBy (fun u v ↦ f u < f v) (globalMin f)))
    (isGlobalMin_globalMin f (globalMinBy (fun u v ↦ f u < f v))))

omit [DecidableEq V] in
/-- Uniqueness characterization of `globalMin` for vertex-injective fields. -/
theorem globalMin_eq_iff [Nonempty V] {f : V → ℝ} (hinj : Function.Injective f) (m : V) :
    globalMin f = m ↔ IsGlobalMin f m :=
  ⟨fun h ↦ h ▸ isGlobalMin_globalMin f,
   fun hm ↦ hinj (le_antisymm (isGlobalMin_globalMin f m) (hm (globalMin f)))⟩

/-- Global maximum vertex of `f` on a nonempty finite vertex set `V`. -/
noncomputable def globalMax [Nonempty V] (f : V → ℝ) : V :=
  Classical.choose (Finset.univ.exists_max_image f Finset.univ_nonempty)

omit [DecidableEq V] in
/-- `globalMax` maximizes `f` across `V`. -/
theorem isGlobalMax_globalMax [Nonempty V] (f : V → ℝ) : IsGlobalMax f (globalMax f) :=
  fun v ↦ (Classical.choose_spec
    (Finset.univ.exists_max_image f Finset.univ_nonempty)).2 v (Finset.mem_univ v)

omit [DecidableEq V] in
/-- When `f` is vertex-injective, `globalMaxBy` for `<` coincides with `globalMax f`. -/
theorem globalMaxBy_eq_globalMax [Nonempty V] {f : V → ℝ} (hinj : Function.Injective f) :
    @globalMaxBy V _ _ (fun u v ↦ f u < f v) (isStrictTotalOrder_lt_of_injective hinj) =
      globalMax f := by
  have := isStrictTotalOrder_lt_of_injective hinj
  exact hinj (le_antisymm
    (isGlobalMax_globalMax f (globalMaxBy (fun u v ↦ f u < f v)))
    (not_lt.mp (isGlobalMaxBy_globalMaxBy (fun u v ↦ f u < f v) (globalMax f))))

omit [DecidableEq V] in
/-- Uniqueness characterization of `globalMax` for vertex-injective fields. -/
theorem globalMax_eq_iff [Nonempty V] {f : V → ℝ} (hinj : Function.Injective f) (r : V) :
    globalMax f = r ↔ IsGlobalMax f r :=
  ⟨fun h ↦ h ▸ isGlobalMax_globalMax f,
   fun hr ↦ hinj (le_antisymm (hr (globalMax f)) (isGlobalMax_globalMax f r))⟩

omit [DecidableEq V] in
/-- When `lt` extends `f u < f v`, `f (globalMinBy lt) = f (globalMin f)`. -/
theorem globalMinBy_f_eq [Nonempty V] {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (hlt : ∀ {u v : V}, f u < f v → lt u v) : f (globalMinBy lt) = f (globalMin f) :=
  le_antisymm (not_lt.mp fun h ↦ isGlobalMinBy_globalMinBy lt (globalMin f) (hlt h))
    (isGlobalMin_globalMin f (globalMinBy lt))

omit [DecidableEq V] in
/-- When `lt` extends `f u < f v`, `f (globalMaxBy lt) = f (globalMax f)`. -/
theorem globalMaxBy_f_eq [Nonempty V] {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (hlt : ∀ {u v : V}, f u < f v → lt u v) : f (globalMaxBy lt) = f (globalMax f) :=
  le_antisymm (isGlobalMax_globalMax f (globalMaxBy lt))
    (not_lt.mp fun h ↦ isGlobalMaxBy_globalMaxBy lt (globalMax f) (hlt h))

/-- Candidate vertices `s` with `¬ lt s m` where `{w | ¬ lt s w}` connects `m` to a strictly lower
vertex (`closedCompMinBy K lt s m ≠ m`). -/
noncomputable def deathCandidatesBy (lt : V → V → Prop) [IsStrictTotalOrder V lt] (m : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun s ↦ ¬ lt s m ∧ closedCompMinBy K lt s m ≠ m

/-- Membership characterization for `deathCandidatesBy`. -/
@[simp, grind =]
theorem mem_deathCandidatesBy_iff {lt : V → V → Prop} [IsStrictTotalOrder V lt] {m s : V} :
    s ∈ deathCandidatesBy K lt m ↔ ¬ lt s m ∧ closedCompMinBy K lt s m ≠ m := by
  classical
  simp [deathCandidatesBy]

/-- Elder Rule death vertex paired with a local minimum `m` under strict total order `lt`. -/
noncomputable def elderDeathBy [Nonempty V] (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (m : V) : V := by
  classical
  exact if h : (deathCandidatesBy K lt m).Nonempty then
    minRel lt (deathCandidatesBy K lt m) h
  else
    globalMaxBy lt

/-- When `deathCandidatesBy K lt m` is nonempty, `elderDeathBy K lt m` belongs to it and is minimal
under `lt`. -/
theorem elderDeathBy_spec_of_nonempty [Nonempty V] {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    {m : V} (hcand : (deathCandidatesBy K lt m).Nonempty) :
    elderDeathBy K lt m ∈ deathCandidatesBy K lt m ∧
      ∀ s ∈ deathCandidatesBy K lt m, ¬ lt s (elderDeathBy K lt m) := by
  classical
  have hdef : elderDeathBy K lt m = minRel lt (deathCandidatesBy K lt m) hcand := by
    simp [elderDeathBy, hcand]
  rw [hdef]
  exact ⟨minRel_mem lt _ _, fun _ hs ↦ minRel_not_lt lt _ _ hs⟩

/-- When `deathCandidatesBy K lt m` is empty, `elderDeathBy K lt m = globalMaxBy lt`. -/
theorem elderDeathBy_eq_globalMaxBy [Nonempty V] {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    {m : V} (hnot : ¬ (deathCandidatesBy K lt m).Nonempty) :
    elderDeathBy K lt m = globalMaxBy lt := by
  classical
  simp [elderDeathBy, hnot]

/-- Persistence `f (elderDeathBy K lt m) - f m` of local minimum `m` under strict total order `lt`.
-/
noncomputable def minPersistenceBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (m : V) : ℝ :=
  f (elderDeathBy K lt m) - f m

/-- Definitional equation for `minPersistenceBy`. -/
theorem minPersistenceBy_def [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (m : V) :
    minPersistenceBy K f lt m = f (elderDeathBy K lt m) - f m :=
  rfl

/-- Candidate vertices `s ≥ f m` where the closed sublevel component of `m` acquires a strictly
lower minimum (`closedCompMin K f s m ≠ m`). -/
noncomputable def deathCandidates (f : V → ℝ) (m : V) : Finset V := by
  classical
  exact Finset.univ.filter fun s ↦ f m ≤ f s ∧ closedCompMin K f s m ≠ m

/-- Membership characterization for `deathCandidates`. -/
@[simp, grind =]
theorem mem_deathCandidates_iff {f : V → ℝ} {m s : V} :
    s ∈ deathCandidates K f m ↔ f m ≤ f s ∧ closedCompMin K f s m ≠ m := by
  classical
  simp [deathCandidates]

/-- Elder Rule death vertex paired with a local minimum `m`: the lowest vertex `s` where `m`'s
component merges with a strictly lower minimum, or `globalMax f` if `m` is the global minimum. -/
noncomputable def elderDeath [Nonempty V] (f : V → ℝ) (m : V) : V := by
  classical
  exact if h : (deathCandidates K f m).Nonempty then
    Classical.choose ((deathCandidates K f m).exists_min_image f h)
  else
    globalMax f

/-- When `deathCandidates K f m` is nonempty, `elderDeath K f m` belongs to `deathCandidates K f m`
and minimizes `f` over it. -/
theorem elderDeath_spec_of_nonempty [Nonempty V] {f : V → ℝ} {m : V}
    (hcand : (deathCandidates K f m).Nonempty) :
    elderDeath K f m ∈ deathCandidates K f m ∧
      ∀ s ∈ deathCandidates K f m, f (elderDeath K f m) ≤ f s := by
  classical
  have hdef : elderDeath K f m =
      Classical.choose ((deathCandidates K f m).exists_min_image f hcand) := by
    simp [elderDeath, hcand]
  rw [hdef]
  exact Classical.choose_spec ((deathCandidates K f m).exists_min_image f hcand)

/-- When `deathCandidates K f m` is empty, `elderDeath K f m = globalMax f`. -/
theorem elderDeath_eq_globalMax [Nonempty V] {f : V → ℝ} {m : V}
    (hnot : ¬ (deathCandidates K f m).Nonempty) :
    elderDeath K f m = globalMax f := by
  classical
  simp [elderDeath, hnot]

/-- Persistence `f (elderDeath K f m) - f m` of local minimum `m` under the Elder Rule. -/
noncomputable def minPersistence [Nonempty V] (f : V → ℝ) (m : V) : ℝ :=
  f (elderDeath K f m) - f m

/-- Definitional equation for `minPersistence`. -/
theorem minPersistence_def [Nonempty V] (f : V → ℝ) (m : V) :
    minPersistence K f m = f (elderDeath K f m) - f m :=
  rfl

private lemma deathCandidatesBy_eq_deathCandidates {f : V → ℝ} (hinj : Function.Injective f)
    (m : V) :
    @deathCandidatesBy V K _ _ (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) m = deathCandidates K f m := by
  ext s
  simp only [mem_deathCandidatesBy_iff, mem_deathCandidates_iff, not_lt,
    closedCompMinBy_eq_closedCompMin K hinj]

/-- When `f` is vertex-injective, `elderDeathBy` for `<` coincides with `elderDeath`. -/
theorem elderDeathBy_eq_elderDeath [Nonempty V] {f : V → ℝ} (hinj : Function.Injective f)
    (m : V) :
    @elderDeathBy V K _ _ _ (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) m = elderDeath K f m := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have hc := deathCandidatesBy_eq_deathCandidates K hinj m
  by_cases hcand : (deathCandidates K f m).Nonempty
  · have hcand' : (deathCandidatesBy K (fun u v ↦ f u < f v) m).Nonempty := hc ▸ hcand
    have h1 := elderDeathBy_spec_of_nonempty K hcand'
    have h2 := elderDeath_spec_of_nonempty K hcand
    exact hinj (le_antisymm (not_lt.mp (h1.2 _ (hc ▸ h2.1))) (h2.2 _ (hc ▸ h1.1)))
  · have hcand' : ¬ (deathCandidatesBy K (fun u v ↦ f u < f v) m).Nonempty := hc ▸ hcand
    rw [elderDeathBy_eq_globalMaxBy K hcand', elderDeath_eq_globalMax K hcand,
      globalMaxBy_eq_globalMax hinj]

/-- When `f` is vertex-injective, `elderDeathBy` for flipped `<` coincides with `elderDeath (-f)`.
-/
theorem elderDeathBy_flip_eq_elderDeath_neg [Nonempty V] {f : V → ℝ} (hinj : Function.Injective f)
    (m : V) :
    @elderDeathBy V K _ _ _ (fun u v ↦ f v < f u)
      (have := isStrictTotalOrder_lt_of_injective hinj; inferInstance) m =
      elderDeath K (fun v ↦ -f v) m := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have hinj_neg : Function.Injective (fun v ↦ -f v) := fun _ _ h ↦ hinj (neg_inj.mp h)
  have hcl : ∀ s x : V,
      closedSublevelCompBy K (fun u v ↦ f v < f u) s x =
        closedSublevelComp K (fun v ↦ -f v) s x := fun s x ↦ by
    ext z; simp only [mem_closedSublevelCompBy_iff, mem_closedSublevelComp_iff, neg_le_neg_iff,
      not_lt]
  have hmin : ∀ s x : V,
      @closedCompMinBy V K _ _ (fun u v ↦ f v < f u) inferInstance s x =
        closedCompMin K (fun v ↦ -f v) s x := fun s x ↦ by
    have heq := hcl s x
    have hm1 : @closedCompMinBy V K _ _ (fun u v ↦ f v < f u) inferInstance s x ∈
        closedSublevelComp K (fun v ↦ -f v) s x := heq ▸ closedCompMinBy_mem K _ s x
    have hm2 : closedCompMin K (fun v ↦ -f v) s x ∈
        closedSublevelCompBy K (fun u v ↦ f v < f u) s x := heq ▸ closedCompMin_mem K _ s x
    exact hinj_neg (le_antisymm
      (neg_le_neg_iff.mpr (not_lt.mp (closedCompMinBy_not_lt K (fun u v ↦ f v < f u) s x hm2)))
      (closedCompMin_le K (fun v ↦ -f v) s x hm1))
  have hc : @deathCandidatesBy V K _ _ (fun u v ↦ f v < f u) inferInstance m =
      deathCandidates K (fun v ↦ -f v) m := by
    ext s; simp only [mem_deathCandidatesBy_iff, mem_deathCandidates_iff, hmin, not_lt,
      neg_le_neg_iff]
  by_cases hcand : (deathCandidates K (fun v ↦ -f v) m).Nonempty
  · have hcand' : (@deathCandidatesBy V K _ _ (fun u v ↦ f v < f u) inferInstance m).Nonempty :=
      hc ▸ hcand
    have h1 := elderDeathBy_spec_of_nonempty K hcand'
    have h2 := elderDeath_spec_of_nonempty K hcand
    exact hinj_neg (le_antisymm
      (neg_le_neg_iff.mpr (not_lt.mp (h1.2 _ (hc ▸ h2.1))))
      (h2.2 _ (hc ▸ h1.1)))
  · have hcand' : ¬ (@deathCandidatesBy V K _ _ (fun u v ↦ f v < f u) inferInstance m).Nonempty :=
      hc ▸ hcand
    rw [elderDeathBy_eq_globalMaxBy K hcand', elderDeath_eq_globalMax K hcand]
    exact hinj_neg (le_antisymm
      (isGlobalMax_globalMax (fun v ↦ -f v) (globalMaxBy (fun u v ↦ f v < f u)))
      (neg_le_neg (not_lt.mp
        (isGlobalMaxBy_globalMaxBy (fun u v ↦ f v < f u) (globalMax (fun v ↦ -f v))))))

/-- When `f` is vertex-injective, `minPersistenceBy` for `<` coincides with `minPersistence`. -/
theorem minPersistenceBy_eq_minPersistence [Nonempty V] {f : V → ℝ} (hinj : Function.Injective f)
    (m : V) :
    @minPersistenceBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) m = minPersistence K f m := by
  dsimp only [minPersistenceBy, minPersistence]
  rw [elderDeathBy_eq_elderDeath K hinj]

private lemma closedSublevelCompBy_at_localMinBy {lt : V → V → Prop}
    {m : V} (hm : IsLocalMinBy K lt m) {z : V} (hz : EdgePathIn K (fun w ↦ ¬ lt m w) m z) :
    z = m := by
  induction hz with
  | refl => rfl
  | @tail a b _ hab ih =>
    subst ih
    by_cases hbm : b = a
    · exact hbm
    · exact False.elim (hab.2.1 (hm b ((mem_linkVertices_iff K).mpr ⟨hbm, hab.2.2⟩)))

omit [Fintype V] in
/-- Every nontrivial `EdgePathIn` attains a maximum vertex `s` under any strict total order `lt`. -/
theorem exists_max_rel_on_edgePath {lt : V → V → Prop} [IsStrictTotalOrder V lt] {P : V → Prop}
    {u v : V} (hu : P u) (h : EdgePathIn K P u v) :
    ∃ s : V, P s ∧ ¬ lt s u ∧ ¬ lt s v ∧ EdgePathIn K (fun z ↦ ¬ lt s z) u v := by
  induction h with
  | refl => exact ⟨u, hu, irrefl_of lt u, irrefl_of lt u, EdgePathIn.refl K _ u⟩
  | @tail a b _ hbc ih =>
    obtain ⟨s₁, hPs₁, hus₁, has₁, hpath₁⟩ := ih
    rcases trichotomous_of lt b s₁ with hbs₁ | rfl | hs₁b
    · exact ⟨s₁, hPs₁, hus₁, asymm_of lt hbs₁,
        hpath₁.trans (EdgePathIn.single K has₁ (asymm_of lt hbs₁) hbc.2.2)⟩
    · exact ⟨b, hPs₁, hus₁, irrefl_of lt b,
        hpath₁.trans (EdgePathIn.single K has₁ (irrefl_of lt b) hbc.2.2)⟩
    · exact ⟨b, hbc.2.1, fun hbu ↦ hus₁ (trans_of lt hs₁b hbu), irrefl_of lt b,
        (edgePath_mono K (fun _ hz hbz ↦ hz (trans_of lt hs₁b hbz)) hpath₁).trans
          (EdgePathIn.single K (fun hba ↦ has₁ (trans_of lt hs₁b hba)) (irrefl_of lt b) hbc.2.2)⟩

omit [Fintype V] in
/-- Every nontrivial `EdgePathIn` attains a maximum vertex `s` along the path. -/
theorem exists_max_on_edgePath (f : V → ℝ) {P : V → Prop} {u v : V}
    (hu : P u) (h : EdgePathIn K P u v) :
    ∃ s : V, P s ∧ f u ≤ f s ∧ f v ≤ f s ∧ EdgePathIn K (fun z ↦ f z ≤ f s) u v := by
  induction h with
  | refl => exact ⟨u, hu, le_rfl, le_rfl, EdgePathIn.refl K _ u⟩
  | @tail a b _ hbc ih =>
    obtain ⟨s₁, hPs₁, hus₁, has₁, hpath₁⟩ := ih
    rcases le_total (f b) (f s₁) with hbs₁ | hs₁b
    · exact ⟨s₁, hPs₁, hus₁, hbs₁, hpath₁.trans (EdgePathIn.single K has₁ hbs₁ hbc.2.2)⟩
    · exact ⟨b, hbc.2.1, le_trans hus₁ hs₁b, le_rfl,
        (edgePath_mono K (fun _ hz ↦ le_trans hz hs₁b) hpath₁).trans
          (EdgePathIn.single K (le_trans has₁ hs₁b) le_rfl hbc.2.2)⟩

/-- Splits a closed sublevel edge path at `s` under strict total order `lt` into either a strict
sublevel path or paths entering `belowLinkVerticesBy K lt s`. -/
theorem edgePathBy_le_split {lt : V → V → Prop} [IsStrictTotalOrder V lt] {s u v : V}
    (hus : u ≠ s) (hule : ¬ lt s u) (h : EdgePathIn K (fun z ↦ ¬ lt s z) u v) :
    (v ≠ s ∧ EdgePathIn K (fun z ↦ lt z s) u v) ∨
      (∃ w₁ ∈ belowLinkVerticesBy K lt s, EdgePathIn K (fun z ↦ lt z s) u w₁ ∧
        (v = s ∨ ∃ w₂ ∈ belowLinkVerticesBy K lt s, EdgePathIn K (fun z ↦ lt z s) v w₂)) := by
  induction h with
  | refl => exact Or.inl ⟨hus, EdgePathIn.refl K _ u⟩
  | @tail a b _ hbc ih =>
    rcases ih with ⟨has, hua⟩ | ⟨w₁, hw₁, huw₁, has_or⟩
    · have halt : lt a s := (trichotomous_of lt a s).resolve_right (Or.rec has hbc.1)
      by_cases hbs : b = s
      · subst hbs
        have ha_mem : a ∈ belowLinkVerticesBy K lt b :=
          (mem_belowLinkVerticesBy_iff K).mpr
            ⟨(mem_linkVertices_iff K).mpr ⟨has, Finset.pair_comm a b ▸ hbc.2.2⟩, halt⟩
        exact Or.inr ⟨a, ha_mem, hua, Or.inl rfl⟩
      · have hblt : lt b s := (trichotomous_of lt b s).resolve_right (Or.rec hbs hbc.2.1)
        exact Or.inl ⟨hbs, hua.trans (EdgePathIn.single K (P := fun z ↦ lt z s) halt hblt hbc.2.2)⟩
    · by_cases hbs : b = s
      · exact Or.inr ⟨w₁, hw₁, huw₁, Or.inl hbs⟩
      · have hblt : lt b s := (trichotomous_of lt b s).resolve_right (Or.rec hbs hbc.2.1)
        refine Or.inr ⟨w₁, hw₁, huw₁, Or.inr ?_⟩
        rcases has_or with rfl | ⟨w₂, hw₂, haw₂⟩
        · have hb_mem : b ∈ belowLinkVerticesBy K lt a :=
            (mem_belowLinkVerticesBy_iff K).mpr
              ⟨(mem_linkVertices_iff K).mpr ⟨hbs, hbc.2.2⟩, hblt⟩
          exact ⟨b, hb_mem, EdgePathIn.refl K _ b⟩
        · by_cases has : a = s
          · subst has
            have hb_mem : b ∈ belowLinkVerticesBy K lt a :=
              (mem_belowLinkVerticesBy_iff K).mpr
                ⟨(mem_linkVertices_iff K).mpr ⟨hbs, hbc.2.2⟩, hblt⟩
            exact ⟨b, hb_mem, EdgePathIn.refl K _ b⟩
          · have halt : lt a s := (trichotomous_of lt a s).resolve_right (Or.rec has hbc.1)
            exact ⟨w₂, hw₂,
              (EdgePathIn.single K (P := fun z ↦ lt z s) hblt halt
                (Finset.pair_comm a b ▸ hbc.2.2)).trans haw₂⟩

/-- Splits a closed sublevel edge path at `s` into either a strict sublevel path or paths entering
`belowLinkVertices K f s`. -/
theorem edgePath_le_split {f : V → ℝ} (hinj : Function.Injective f) {s u v : V}
    (hus : u ≠ s) (hule : f u ≤ f s) (h : EdgePathIn K (fun z ↦ f z ≤ f s) u v) :
    (v ≠ s ∧ EdgePathIn K (fun z ↦ f z < f s) u v) ∨
      (∃ w₁ ∈ belowLinkVertices K f s, EdgePathIn K (fun z ↦ f z < f s) u w₁ ∧
        (v = s ∨ ∃ w₂ ∈ belowLinkVertices K f s, EdgePathIn K (fun z ↦ f z < f s) v w₂)) :=
  have := isStrictTotalOrder_lt_of_injective hinj
  edgePathBy_le_split K (lt := fun a b ↦ f a < f b) hus (not_lt.mpr hule)
    (edgePath_mono K (fun _ hz ↦ not_lt.mpr hz) h)

/-- No vertex strictly `lt`-below `m` is reachable from `m` below `elderDeathBy K lt m`. -/
theorem not_edgePath_lt_of_elderDeathBy [Nonempty V] {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {m v : V} (hcand : (deathCandidatesBy K lt m).Nonempty)
    (hv : lt v m) : ¬ EdgePathIn K (fun z ↦ lt z (elderDeathBy K lt m)) m v := by
  intro hpath
  set s := elderDeathBy K lt m
  have hs_min := (elderDeathBy_spec_of_nonempty K hcand).2
  have hm_ne_v : m ≠ v := fun h ↦ irrefl_of lt v (h ▸ hv)
  have hm_lt_s : lt m s := by
    cases hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd rfl hm_ne_v
    | @head _ _ hab _ => exact hab.1
  obtain ⟨s', hs'_lt, hm_le_s', _, hpath'⟩ :=
    exists_max_rel_on_edgePath K (lt := lt) (P := fun z ↦ lt z s) hm_lt_s hpath
  have hv_mem : v ∈ closedSublevelCompBy K lt s' m := (mem_closedSublevelCompBy_iff K).mpr hpath'
  have hmin_ne : closedCompMinBy K lt s' m ≠ m := fun heq ↦
    closedCompMinBy_not_lt K lt s' m hv_mem (by rw [heq]; exact hv)
  have hs'_cand : s' ∈ deathCandidatesBy K lt m :=
    (mem_deathCandidatesBy_iff K).mpr ⟨hm_le_s', hmin_ne⟩
  exact hs_min s' hs'_cand hs'_lt

/-- No vertex strictly below `f m` is reachable from `m` in `f⁻¹(-∞, f(elderDeath K f m))`. -/
theorem not_edgePath_lt_of_elderDeath [Nonempty V] {f : V → ℝ}
    {m v : V} (hcand : (deathCandidates K f m).Nonempty) (hv : f v < f m) :
    ¬ EdgePathIn K (fun z ↦ f z < f (elderDeath K f m)) m v := by
  intro hpath
  set s := elderDeath K f m
  have hs_min := (elderDeath_spec_of_nonempty K hcand).2
  have hm_ne_v : m ≠ v := fun h ↦ absurd (h ▸ hv) (lt_irrefl _)
  have hm_lt_s : f m < f s := by
    cases hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd rfl hm_ne_v
    | @head _ _ hab _ => exact hab.1
  obtain ⟨s', hs'_lt, hm_le_s', _, hpath'⟩ := exists_max_on_edgePath K f hm_lt_s hpath
  have hv_mem : v ∈ closedSublevelComp K f s' m := (mem_closedSublevelComp_iff K).mpr hpath'
  have hmin_ne : closedCompMin K f s' m ≠ m := fun heq ↦
    absurd (lt_of_le_of_lt (closedCompMin_le K f s' m hv_mem) hv) (by rw [heq]; exact lt_irrefl _)
  have hs'_cand : s' ∈ deathCandidates K f m :=
    (mem_deathCandidates_iff K).mpr ⟨hm_le_s', hmin_ne⟩
  exact absurd (hs_min s' hs'_cand) (not_le_of_gt hs'_lt)

/-- At a local minimum `m` under strict total order `lt`, `closedCompMinBy K lt m m = m`. -/
theorem closedCompMinBy_self_of_isLocalMinBy {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    {m : V} (hm : IsLocalMinBy K lt m) : closedCompMinBy K lt m m = m := by
  rw [closedCompMinBy_eq_iff]
  refine ⟨self_mem_closedSublevelCompBy K lt m m, fun z hz ↦ ?_⟩
  rw [closedSublevelCompBy_at_localMinBy K hm ((mem_closedSublevelCompBy_iff K).mp hz)]
  exact irrefl_of lt m

/-- At a strict local minimum `m`, `closedCompMin K f m m = m`. -/
theorem closedCompMin_self_of_isLocalMin {f : V → ℝ} (hinj : Function.Injective f)
    {m : V} (hm : IsLocalMin K f m) : closedCompMin K f m m = m := by
  have := isStrictTotalOrder_lt_of_injective hinj
  rw [← closedCompMinBy_eq_closedCompMin K hinj]
  exact closedCompMinBy_self_of_isLocalMinBy K hm

/-- For any local minimum `m` under `lt` on a connected complex with at least two vertices,
`lt m (elderDeathBy K lt m)`. -/
theorem elderDeathBy_gt_of_ne [Nonempty V] (hconn : IsConnectedComplex K) {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {m : V} (hm : IsLocalMinBy K lt m) (hne : ∃ v : V, v ≠ m) :
    lt m (elderDeathBy K lt m) := by
  by_cases hcand : (deathCandidatesBy K lt m).Nonempty
  · have hs_mem := (mem_deathCandidatesBy_iff K).mp (elderDeathBy_spec_of_nonempty K hcand).1
    have hne_ms : elderDeathBy K lt m ≠ m := fun heq ↦
      hs_mem.2 ((congrArg (fun s ↦ closedCompMinBy K lt s m) heq).trans
        (closedCompMinBy_self_of_isLocalMinBy K hm))
    exact (trichotomous_of lt m (elderDeathBy K lt m)).resolve_right
      (Or.rec hne_ms.symm hs_mem.1)
  · rw [elderDeathBy_eq_globalMaxBy K hcand]
    obtain ⟨v, hvm⟩ := hne
    have hlt : lt m v := by
      by_contra hnot
      have hv_lt : lt v m := (trichotomous_of lt v m).resolve_right (Or.rec hvm hnot)
      have hv_mem : v ∈ closedSublevelCompBy K lt (globalMaxBy lt) m :=
        (mem_closedSublevelCompBy_iff K).mpr
          (edgePath_mono K (fun z _ ↦ isGlobalMaxBy_globalMaxBy lt z) (hconn m v))
      exact False.elim (hcand ⟨globalMaxBy lt, (mem_deathCandidatesBy_iff K).mpr
        ⟨isGlobalMaxBy_globalMaxBy lt m, fun heq ↦
          closedCompMinBy_not_lt K lt (globalMaxBy lt) m hv_mem (by rw [heq]; exact hv_lt)⟩⟩)
    exact (trichotomous_of lt m (globalMaxBy lt)).elim id fun h ↦ h.elim
      (fun heq ↦ False.elim (isGlobalMaxBy_globalMaxBy lt v (by rw [← heq]; exact hlt)))
      (fun hgt ↦ False.elim (isGlobalMaxBy_globalMaxBy lt v (trans_of lt hgt hlt)))

/-- For any local minimum `m` on a connected complex with at least two vertices, `elderDeath K f m`
has strictly larger scalar value `f m < f (elderDeath K f m)`. -/
theorem elderDeath_gt_of_ne [Nonempty V] (hconn : IsConnectedComplex K) {f : V → ℝ}
    (hinj : Function.Injective f) {m : V} (hm : IsLocalMin K f m) (hne : ∃ v : V, v ≠ m) :
    f m < f (elderDeath K f m) := by
  have := isStrictTotalOrder_lt_of_injective hinj
  rw [← elderDeathBy_eq_elderDeath K hinj]
  exact elderDeathBy_gt_of_ne K hconn hm hne

/-- **Elder Rule (`elderDeathBy_isJoinSaddleBy`)**: every local minimum `m` with nonempty
`deathCandidatesBy K lt m` pairs with a join saddle `elderDeathBy K lt m` under `lt`. -/
theorem elderDeathBy_isJoinSaddleBy [Nonempty V] {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    {m : V} (hm : IsLocalMinBy K lt m) (hcand : (deathCandidatesBy K lt m).Nonempty) :
    IsJoinSaddleBy K lt (elderDeathBy K lt m) := by
  set s := elderDeathBy K lt m
  have hs_mem := (mem_deathCandidatesBy_iff K).mp (elderDeathBy_spec_of_nonempty K hcand).1
  have hm_le_s : ¬ lt s m := hs_mem.1
  set v := closedCompMinBy K lt s m
  have hv_lt_m : lt v m := (trichotomous_of lt v m).resolve_right (Or.rec hs_mem.2
    (closedCompMinBy_not_lt K lt s m (self_mem_closedSublevelCompBy K lt s m)))
  have hm_ne_s : m ≠ s := fun heq ↦ hs_mem.2
    ((congrArg (fun u ↦ closedCompMinBy K lt u m) heq.symm).trans
      (closedCompMinBy_self_of_isLocalMinBy K hm))
  have hv_ne_s : v ≠ s := fun h ↦ hm_le_s (h ▸ hv_lt_m)
  have hpath : EdgePathIn K (fun z ↦ ¬ lt s z) m v :=
    (mem_closedSublevelCompBy_iff K).mp (closedCompMinBy_mem K lt s m)
  rcases edgePathBy_le_split K hm_ne_s hm_le_s hpath with
    ⟨_, hlt⟩ | ⟨w₁, hw₁, hmw₁, hvs | ⟨w₂, hw₂, hvw₂⟩⟩
  · exact absurd hlt (not_edgePath_lt_of_elderDeathBy K hcand hv_lt_m)
  · exact absurd hvs hv_ne_s
  · exact ⟨w₁, hw₁, w₂, hw₂, fun hw₁w₂ ↦
      not_edgePath_lt_of_elderDeathBy K hcand hv_lt_m (hmw₁.trans (hw₁w₂.trans hvw₂.symm))⟩

/-- **Elder Rule (`elderDeath_isJoinSaddle`)**: Every local minimum `m` whose sublevel component
merges with a lower minimum (`(deathCandidates K f m).Nonempty`, equivalently `m ≠ globalMin f`
on a connected complex) pairs with a join saddle `elderDeath K f m`. -/
theorem elderDeath_isJoinSaddle [Nonempty V] {f : V → ℝ} (hinj : Function.Injective f) {m : V}
    (hm : IsLocalMin K f m) (hcand : (deathCandidates K f m).Nonempty) :
    IsJoinSaddle K f (elderDeath K f m) := by
  have := isStrictTotalOrder_lt_of_injective hinj
  rw [← elderDeathBy_eq_elderDeath K hinj]
  exact elderDeathBy_isJoinSaddleBy K hm ((deathCandidatesBy_eq_deathCandidates K hinj m).symm ▸
    hcand)

/-- On a connected complex `K`, every local minimum `m` under `lt` descends in `MergeTreeLeBy`
from `elderDeathBy K lt m`. -/
theorem elderDeathBy_mergeTreeLeBy [Nonempty V] (hconn : IsConnectedComplex K)
    {lt : V → V → Prop} [IsStrictTotalOrder V lt] {m : V} (hm : IsLocalMinBy K lt m) :
    MergeTreeLeBy K lt m (elderDeathBy K lt m) := by
  by_cases hcand : (deathCandidatesBy K lt m).Nonempty
  · set s := elderDeathBy K lt m
    have hs_mem := (mem_deathCandidatesBy_iff K).mp (elderDeathBy_spec_of_nonempty K hcand).1
    have hm_le_s : ¬ lt s m := hs_mem.1
    set v := closedCompMinBy K lt s m
    have hv_lt_m : lt v m := (trichotomous_of lt v m).resolve_right (Or.rec hs_mem.2
      (closedCompMinBy_not_lt K lt s m (self_mem_closedSublevelCompBy K lt s m)))
    have hm_ne_s : m ≠ s := fun heq ↦ hs_mem.2
      ((congrArg (fun u ↦ closedCompMinBy K lt u m) heq.symm).trans
        (closedCompMinBy_self_of_isLocalMinBy K hm))
    have hm_lt_s : lt m s := (trichotomous_of lt m s).resolve_right (Or.rec hm_ne_s hm_le_s)
    have hpath : EdgePathIn K (fun z ↦ ¬ lt s z) m v :=
      (mem_closedSublevelCompBy_iff K).mp (closedCompMinBy_mem K lt s m)
    rcases edgePathBy_le_split K hm_ne_s hm_le_s hpath with
      ⟨_, hlt⟩ | ⟨w₁, hw₁, hmw₁, _⟩
    · exact absurd hlt (not_edgePath_lt_of_elderDeathBy K hcand hv_lt_m)
    · rw [mem_belowLinkVerticesBy_iff] at hw₁
      exact Or.inr ⟨hm_lt_s, w₁, hw₁.1, hw₁.2, hmw₁⟩
  · rw [elderDeathBy_eq_globalMaxBy K hcand]
    exact mergeTreeLeBy_globalMax K hconn (isGlobalMaxBy_globalMaxBy lt) m

/-- On a connected complex `K`, every local minimum `m` descends in `MergeTreeLe` from its Elder
Rule death vertex `elderDeath K f m`. -/
theorem elderDeath_mergeTreeLe [Nonempty V] (hconn : IsConnectedComplex K) {f : V → ℝ}
    (hinj : Function.Injective f) {m : V} (hm : IsLocalMin K f m) :
    MergeTreeLe K f m (elderDeath K f m) := by
  have := isStrictTotalOrder_lt_of_injective hinj
  rw [← elderDeathBy_eq_elderDeath K hinj]
  exact elderDeathBy_mergeTreeLeBy K hconn hm

/-- Under `lt`, the component minimum `m = compMinBy K lt b w` survives at least up to `b`:
`¬ lt (elderDeathBy K lt m) b`. -/
theorem le_elderDeathBy_compMinBy [Nonempty V] (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (b w : V) : ¬ lt (elderDeathBy K lt (compMinBy K lt b w)) b := by
  set m := compMinBy K lt b w
  by_cases hcand : (deathCandidatesBy K lt m).Nonempty
  · set s := elderDeathBy K lt m
    have hs_mem := (mem_deathCandidatesBy_iff K).mp (elderDeathBy_spec_of_nonempty K hcand).1
    intro hs_lt_b
    set v := closedCompMinBy K lt s m
    have hv_lt_m : lt v m := (trichotomous_of lt v m).resolve_right (Or.rec hs_mem.2
      (closedCompMinBy_not_lt K lt s m (self_mem_closedSublevelCompBy K lt s m)))
    have hmv : EdgePathIn K (fun z ↦ lt z b) m v :=
      edgePath_mono K (fun z hz ↦ by
        rcases trichotomous_of lt z s with hzs | rfl | hsz
        · exact trans_of lt hzs hs_lt_b
        · exact hs_lt_b
        · exact False.elim (hz hsz))
        ((mem_closedSublevelCompBy_iff K).mp (closedCompMinBy_mem K lt s m))
    have hwv : v ∈ sublevelCompBy K lt b w :=
      (mem_sublevelCompBy_iff K).mpr
        (((mem_sublevelCompBy_iff K).mp (compMinBy_mem K lt b w)).trans hmv)
    exact compMinBy_not_lt K lt b w hwv hv_lt_m
  · rw [elderDeathBy_eq_globalMaxBy K hcand]
    exact isGlobalMaxBy_globalMaxBy lt b

/-- For any vertex `b` and vertex `w`, the component minimum `m = compMin K f b w` survives at
least up to `b`: `f b ≤ f (elderDeath K f m)`. -/
theorem le_elderDeath_compMin [Nonempty V] {f : V → ℝ} (hinj : Function.Injective f)
    (b w : V) : f b ≤ f (elderDeath K f (compMin K f b w)) := by
  have := isStrictTotalOrder_lt_of_injective hinj
  rw [← compMinBy_eq_compMin K hinj, ← elderDeathBy_eq_elderDeath K hinj]
  exact not_lt.mp (le_elderDeathBy_compMinBy K (fun u v ↦ f u < f v) b w)

/-- Global minimum under `lt` has `deathCandidatesBy = ∅` and pairs with `globalMaxBy lt`. -/
theorem elderDeathBy_globalMinBy [Nonempty V] (lt : V → V → Prop) [IsStrictTotalOrder V lt] :
    elderDeathBy K lt (globalMinBy lt) = globalMaxBy lt := by
  have hnot : ¬ (deathCandidatesBy K lt (globalMinBy lt)).Nonempty := by
    rintro ⟨s, hs⟩
    rw [mem_deathCandidatesBy_iff] at hs
    have hmin_eq : closedCompMinBy K lt s (globalMinBy lt) = globalMinBy lt :=
      (closedCompMinBy_eq_iff K lt s (globalMinBy lt) (globalMinBy lt)).mpr
        ⟨self_mem_closedSublevelCompBy K lt s (globalMinBy lt),
          fun z _ ↦ isGlobalMinBy_globalMinBy lt z⟩
    exact hs.2 hmin_eq
  exact elderDeathBy_eq_globalMaxBy K hnot

/-- Global minimum of `f` has `deathCandidates K f (globalMin f) = ∅` and therefore pairs with
`globalMax f`. -/
theorem elderDeath_globalMin [Nonempty V] {f : V → ℝ} (hinj : Function.Injective f) :
    elderDeath K f (globalMin f) = globalMax f := by
  have := isStrictTotalOrder_lt_of_injective hinj
  rw [← globalMinBy_eq_globalMin hinj, ← elderDeathBy_eq_elderDeath K hinj,
    ← globalMaxBy_eq_globalMax hinj]
  exact elderDeathBy_globalMinBy K _

end ElderRuleAndPersistence

end Papers.arxiv_2610_12371
