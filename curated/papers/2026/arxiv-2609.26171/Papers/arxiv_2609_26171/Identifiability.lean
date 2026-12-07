module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Bingham, "When Concealed Links
   Cannot Be Recovered: A Structural Identifiability Bound and Evaluation Pitfalls in Offshore
   Leak Networks", arXiv:2609.26171 (v1), https://arxiv.org/abs/2609.26171v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.RocAuc
public import Papers.arxiv_2609_26171.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-!
# Structural Identifiability Floor and Isolation Floor

Formalization of the structural identifiability floor, the isolation
floor, and concrete intended-domain non-vacuity and separation witnesses
from Bingham (`arXiv:2609.26171v1`, Section 4, lines 287–331).

## Main declarations
- `autInvariant_score_const_on_indistClass` and `structural_score_const_on_indistClass`:
  constancy of automorphism-invariant and isomorphism-invariant link-prediction scores across
  every target-entity stabilizer orbit `indistClass G e o`.
- `structural_empiricalAuc_eq_half`, `structural_empiricalAuc_erase_eq_half`, and
  `structural_distributionalAuc_eq_half`: chance-level expected ROC-AUC (`1 / 2`) on any
  finite subset or probability distribution supported on `indistClass G e o`.
- `topOneProb`, `topOneProb_le_inv_card`, `linearExtensions`, and
  `linearExtensions_topOne_card_le`: tie-broken fractional top-1 probability and linear-extension
  permutation counting bounds `≤ 1 / |C|` for candidates indistinguishable from the true owner.
- `isolatedSwap`, `isolatedSwap_mem_entityStab`, `isolatedPerm`, `isolatedPerm_injective`,
  `isolatedPermOfNotMem`, `isolatedPermOfNotMem_injective`,
  `isolatedClass_diff_singleton_subset_indistClass`, `isolatedClass_eq_indistClass`,
  `isolation_floor_empiricalAuc_eq_half`, and `isolation_floor_distributionalAuc_eq_half`:
  transpositions and full symmetric-group embedding of isolated vertices of common type into
  `entityStab G e`, collapse of isolated nodes into a single indistinguishability class, and exact
  `1 / 2` isolation ROC-AUC floor.
- `LeakNodeType`, `leakWitnessGraph`, `exists_nondegenerate_isolation_floor`, and
  `exists_disconnected_not_isolated`: non-degenerate 6-vertex offshore-leak witness and
  separation between observed-graph disconnection and vertex isolation.

## Source correspondence
- `main.tex`, Section 4.1 (`Setup`, lines 272–286): footprint degree $d_{\mathrm{obs}}(v)$,
  isolated officers vs. disconnected pairs, $\mathrm{Stab}(e)$, and $H \cdot o$.
- `main.tex`, Section 4.2 (`Main theorem`, lines 288–322): Theorem 1 (Indistinguishability floor)
  and Corollary 1 (Isolation floor).

## Formalization Notes
None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_26171

universe u v

/-! ### Score constancy on stabilizer orbits -/

section ScoreConstancy

/-- An automorphism-invariant scoring rule assigns identical scores $s(o', e) = s(o'', e)$ to any
two vertices in the same $\mathrm{Stab}(e)$-orbit. -/
theorem autInvariant_score_const_on_indistClass {V : Type u} {T : Type v}
    {G : TypedGraph V T} {s : V → V → ℝ} (hs : IsAutInvariant G s)
    {e o o' o'' : V} (ho' : o' ∈ indistClass G e o) (ho'' : o'' ∈ indistClass G e o) :
    s o' e = s o'' e := by
  have ho''_in : o'' ∈ indistClass G e o' := by
    rwa [indistClass_eq_of_mem ho']
  obtain ⟨φ, hφ, hφo⟩ := mem_indistClass_iff.mp ho''_in
  have hφe : φ e = e := mem_entityStab_iff.mp hφ
  calc
    s o' e = s (φ o') (φ e) := (hs φ o' e).symm
    _ = s o'' e := by rw [hφo, hφe]

/-- Every structural (isomorphism-invariant) recovery rule is constant on `indistClass G e o`. -/
theorem structural_score_const_on_indistClass {V : Type u} {T : Type v}
    {G : TypedGraph V T} {s : ∀ {W : Type u}, TypedGraph W T → W → W → ℝ}
    (hs : IsStructuralRule s) {e o o' o'' : V}
    (ho' : o' ∈ indistClass G e o) (ho'' : o'' ∈ indistClass G e o) :
    s G o' e = s G o'' e :=
  autInvariant_score_const_on_indistClass (hs.isAutInvariant G) ho' ho''

end ScoreConstancy

/-! ### Expected ROC-AUC on indistinguishability classes -/

section ExpectedRocAuc

/-- Ranking a true owner `o` against any nonempty finite subset `C` of `indistClass G e o`
under a structural rule yields empirical ROC-AUC equal to `1 / 2`. -/
theorem structural_empiricalAuc_eq_half {V : Type u} {T : Type v}
    {G : TypedGraph V T} {s : ∀ {W : Type u}, TypedGraph W T → W → W → ℝ}
    (hs : IsStructuralRule s) {e o : V} {C : Finset V}
    (hC : ∀ w ∈ C, w ∈ indistClass G e o) (hne : C.Nonempty) :
    ProbabilityTheory.empiricalAuc
      (fun _ : Unit ↦ s G o e) (fun w : C ↦ s G w.1 e) = 1 / 2 := by
  have : Nonempty C := hne.to_subtype
  have hcard : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ProbabilityTheory.empiricalAuc_def, Fintype.card_unit, Nat.cast_one, one_mul]
  have hsum :
      ∑ _i : Unit, ∑ w : C, ProbabilityTheory.rocIndicator (s G o e) (s G w.1 e) =
        (Fintype.card C : ℝ) * (1 / 2 : ℝ) := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have hterm : ∀ w : C,
        ProbabilityTheory.rocIndicator (s G o e) (s G w.1 e) = 1 / 2 := fun w ↦ by
      have heq : s G o e = s G w.1 e :=
        structural_score_const_on_indistClass hs (self_mem_indistClass G e o) (hC w.1 w.2)
      rw [← heq, ProbabilityTheory.rocIndicator_self]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ hcard]

/-- Ranking a true owner `o` against the remaining candidates `C.erase o` in a finite
indistinguishability set `C` of size at least `2` yields empirical ROC-AUC equal to `1 / 2`. -/
theorem structural_empiricalAuc_erase_eq_half {V : Type u} {T : Type v} [DecidableEq V]
    {G : TypedGraph V T} {s : ∀ {W : Type u}, TypedGraph W T → W → W → ℝ}
    (hs : IsStructuralRule s) {e o : V} {C : Finset V}
    (hC : ∀ w ∈ C, w ∈ indistClass G e o) (hcard : 2 ≤ C.card) :
    ProbabilityTheory.empiricalAuc
      (fun _ : Unit ↦ s G o e) (fun w : C.erase o ↦ s G w.1 e) = 1 / 2 := by
  have hne : (C.erase o).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : C.card ≤ 1 := by
      have hpred : C.card - 1 ≤ (C.erase o).card := Finset.pred_card_le_card_erase
      rw [hemp, Finset.card_empty] at hpred
      omega
    omega
  exact structural_empiricalAuc_eq_half hs
    (fun w hw ↦ hC w (Finset.mem_of_mem_erase hw)) hne

/-- Any two probability measures `P₁, P₀` on `V` supported on `indistClass G e o` induce score
distributions whose distributional ROC-AUC under any structural rule is `1 / 2`. -/
theorem structural_distributionalAuc_eq_half {V : Type u} {T : Type v}
    {G : TypedGraph V T} {s : ∀ {W : Type u}, TypedGraph W T → W → W → ℝ}
    (hs : IsStructuralRule s) {e o : V} [MeasurableSpace V]
    (P₁ P₀ : MeasureTheory.Measure V)
    [MeasureTheory.IsProbabilityMeasure P₁] [MeasureTheory.IsProbabilityMeasure P₀]
    (hP₁ : P₁ (indistClass G e o)ᶜ = 0) (hP₀ : P₀ (indistClass G e o)ᶜ = 0) :
    ProbabilityTheory.distributionalAuc
      (P₁.map (fun w ↦ s G w e)) (P₀.map (fun w ↦ s G w e)) = 1 / 2 := by
  have hae₁ : (fun w ↦ s G w e) =ᶠ[MeasureTheory.ae P₁] fun _ : V ↦ s G o e := by
    filter_upwards [MeasureTheory.ae_iff.mpr hP₁] with w hw
    exact structural_score_const_on_indistClass hs hw (self_mem_indistClass G e o)
  have hae₀ : (fun w ↦ s G w e) =ᶠ[MeasureTheory.ae P₀] fun _ : V ↦ s G o e := by
    filter_upwards [MeasureTheory.ae_iff.mpr hP₀] with w hw
    exact structural_score_const_on_indistClass hs hw (self_mem_indistClass G e o)
  rw [MeasureTheory.Measure.map_congr hae₁, MeasureTheory.Measure.map_congr hae₀,
    MeasureTheory.Measure.map_const, MeasureTheory.Measure.map_const,
    MeasureTheory.measure_univ, MeasureTheory.measure_univ]
  simp only [one_smul]
  exact ProbabilityTheory.distributionalAuc_self (MeasureTheory.Measure.dirac (s G o e))

end ExpectedRocAuc

/-! ### Top-1 ranking probability bounds -/

section TopOneRanking

/-- Tie-broken fractional top-1 probability of candidate `o` within a finite candidate pool `S`:
if `o ∈ S` attains the maximum score on `S`, `o` shares the top rank uniformly among all tied
maximizers; otherwise the top-1 probability is `0`. -/
@[expose] noncomputable def topOneProb {V : Type u}
    (score : V → ℝ) (S : Finset V) (o : V) : ℝ := by
  classical
  exact if o ∈ S ∧ ∀ w ∈ S, score w ≤ score o then
    1 / ((S.filter (fun w ↦ score w = score o)).card : ℝ)
  else 0

/-- Formula for `topOneProb` when `o ∈ S` attains the maximum score on `S`. -/
theorem topOneProb_of_top {V : Type u} {score : V → ℝ} {S : Finset V} {o : V}
    (ho : o ∈ S) (hmax : ∀ w ∈ S, score w ≤ score o) :
    topOneProb score S o = 1 / ((S.filter (fun w ↦ score w = score o)).card : ℝ) := by
  classical
  change (if o ∈ S ∧ ∀ w ∈ S, score w ≤ score o then
    1 / ((S.filter (fun w ↦ score w = score o)).card : ℝ) else 0) = _
  split_ifs with h
  · rfl
  · exact absurd ⟨ho, hmax⟩ h

/-- Formula for `topOneProb` when `o` is either outside `S` or strictly beaten on `S`. -/
theorem topOneProb_of_not_top {V : Type u} {score : V → ℝ} {S : Finset V} {o : V}
    (h : ¬ (o ∈ S ∧ ∀ w ∈ S, score w ≤ score o)) :
    topOneProb score S o = 0 := by
  classical
  change (if o ∈ S ∧ ∀ w ∈ S, score w ≤ score o then
    1 / ((S.filter (fun w ↦ score w = score o)).card : ℝ) else 0) = 0
  split_ifs
  rfl

/-- `topOneProb` is nonnegative. -/
theorem topOneProb_nonneg {V : Type u} (score : V → ℝ) (S : Finset V) (o : V) :
    0 ≤ topOneProb score S o := by
  by_cases htop : o ∈ S ∧ ∀ w ∈ S, score w ≤ score o
  · rw [topOneProb_of_top htop.1 htop.2]
    positivity
  · rw [topOneProb_of_not_top htop]

/-- Under any automorphism-invariant scoring rule, the tie-broken top-1 probability of `o`
inside any finite candidate set `S` containing a nonempty indistinguishable subset `C` is at
most `1 / |C|`. -/
theorem autInvariant_topOneProb_le_inv_card {V : Type u} {T : Type v}
    {G : TypedGraph V T} {s : V → V → ℝ} (hs : IsAutInvariant G s)
    {e o : V} {S C : Finset V} (hCS : C ⊆ S)
    (hC : ∀ w ∈ C, w ∈ indistClass G e o) (hCne : C.Nonempty) :
    topOneProb (fun w ↦ s w e) S o ≤ 1 / (C.card : ℝ) := by
  by_cases htop : o ∈ S ∧ ∀ w ∈ S, s w e ≤ s o e
  · rw [topOneProb_of_top htop.1 htop.2]
    have hsub : C ⊆ S.filter (fun w ↦ s w e = s o e) := by
      intro w hw
      refine Finset.mem_filter.mpr ⟨hCS hw, ?_⟩
      exact autInvariant_score_const_on_indistClass hs (hC w hw) (self_mem_indistClass G e o)
    have hcard_le : (C.card : ℝ) ≤ ((S.filter (fun w ↦ s w e = s o e)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hCne)
    exact one_div_le_one_div_of_le hpos hcard_le
  · rw [topOneProb_of_not_top htop]
    positivity

/-- Under any structural recovery rule, the tie-broken top-1 probability of `o` inside any
finite candidate set `S` containing a nonempty indistinguishable subset `C` is at most
`1 / |C|`. -/
theorem topOneProb_le_inv_card {V : Type u} {T : Type v}
    {G : TypedGraph V T} {s : ∀ {W : Type u}, TypedGraph W T → W → W → ℝ}
    (hs : IsStructuralRule s) {e o : V} {S C : Finset V} (hCS : C ⊆ S)
    (hC : ∀ w ∈ C, w ∈ indistClass G e o) (hCne : C.Nonempty) :
    topOneProb (fun w ↦ s G w e) S o ≤ 1 / (C.card : ℝ) :=
  autInvariant_topOneProb_le_inv_card (hs.isAutInvariant G) hCS hC hCne

/-- The set of all linear-extension permutations `σ : Equiv.Perm S` (assigning rank
`S.equivFin (σ w) ∈ Fin |S|`) compatible with strict score order
`score v < score u → S.equivFin (σ u) < S.equivFin (σ v)`. -/
@[expose] noncomputable def linearExtensions {V : Type u}
    [DecidableEq V] (score : V → ℝ) (S : Finset V) : Finset (Equiv.Perm S) :=
  Finset.univ.filter fun σ : Equiv.Perm S ↦
    ∀ u v : S, score v.1 < score u.1 → S.equivFin (σ u) < S.equivFin (σ v)

/-- Membership characterization for `linearExtensions`. -/
@[simp]
theorem mem_linearExtensions_iff {V : Type u} [DecidableEq V]
    {score : V → ℝ} {S : Finset V} {σ : Equiv.Perm S} :
    σ ∈ linearExtensions score S ↔
      ∀ u v : S, score v.1 < score u.1 → S.equivFin (σ u) < S.equivFin (σ v) := by
  classical
  simp [linearExtensions]

/-- Swapping two vertices on which `score` agrees preserves membership in
`linearExtensions score S`. -/
private lemma mul_swap_mem_linearExtensions {V : Type u} [DecidableEq V]
    {score : V → ℝ} {S : Finset V} {σ : Equiv.Perm S}
    (hσ : σ ∈ linearExtensions score S) {a b : S} (hab : score a.1 = score b.1) :
    σ * Equiv.swap a b ∈ linearExtensions score S := by
  rw [mem_linearExtensions_iff] at hσ ⊢
  intro u v huv
  have hscore : ∀ x : S, score (Equiv.swap a b x).1 = score x.1 := fun x ↦ by
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxb : x = b
      · subst hxb; simp [hab]
      · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have huv' : score (Equiv.swap a b v).1 < score (Equiv.swap a b u).1 := by
    rw [hscore v, hscore u]; exact huv
  exact hσ (Equiv.swap a b u) (Equiv.swap a b v) huv'

/-- Among all linear extensions of `score` on `S`, the number of rankings placing `o ∈ C` at
top rank `0` is at most `(linearExtensions score S).card / C.card` whenever `score` is
constant on `C ⊆ S`. -/
theorem linearExtensions_topOne_card_le {V : Type u} [DecidableEq V]
    {score : V → ℝ} {S C : Finset V} {o : V}
    (hCS : C ⊆ S) (hconst : ∀ w ∈ C, score w = score o) (hoC : o ∈ C) :
    ((linearExtensions score S).filter
        (fun σ ↦ (S.equivFin (σ ⟨o, hCS hoC⟩)).val = 0)).card ≤
      (linearExtensions score S).card / C.card := by
  let fiber : V → Finset (Equiv.Perm S) := fun c ↦
    if hc : c ∈ C then
      (linearExtensions score S).filter (fun σ ↦ (S.equivFin (σ ⟨c, hCS hc⟩)).val = 0)
    else ∅
  have hfiber_spec : ∀ {c : V} (hc : c ∈ C),
      fiber c =
        (linearExtensions score S).filter (fun σ ↦ (S.equivFin (σ ⟨c, hCS hc⟩)).val = 0) :=
    fun hc ↦ by simp [fiber, hc]
  have hcard_eq : ∀ c ∈ C, (fiber o).card ≤ (fiber c).card := by
    intro c hc
    rw [hfiber_spec hoC, hfiber_spec hc]
    let a : S := ⟨o, hCS hoC⟩
    let b : S := ⟨c, hCS hc⟩
    refine Finset.card_le_card_of_injOn (fun σ ↦ σ * Equiv.swap a b) ?_ ?_
    · intro σ hσ
      obtain ⟨hlin, hrank⟩ := Finset.mem_filter.mp hσ
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact mul_swap_mem_linearExtensions (a := a) (b := b) hlin (hconst c hc).symm
      · simp [a, b, hrank]
    · intro σ₁ _ σ₂ _ hmul
      exact mul_right_cancel hmul
  have hdisj : Set.PairwiseDisjoint (C : Set V) fiber := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ hσ₁ hσ₂
    rw [hfiber_spec hc₁, Finset.mem_filter] at hσ₁
    rw [hfiber_spec hc₂, Finset.mem_filter] at hσ₂
    have hfin : S.equivFin (σ ⟨c₁, hCS hc₁⟩) = S.equivFin (σ ⟨c₂, hCS hc₂⟩) :=
      Fin.ext (hσ₁.2.trans hσ₂.2.symm)
    have hsub : (⟨c₁, hCS hc₁⟩ : S) = ⟨c₂, hCS hc₂⟩ :=
      σ.injective (S.equivFin.injective hfin)
    exact hne (congrArg Subtype.val hsub)
  have hunion_sub : C.biUnion fiber ⊆ linearExtensions score S := by
    intro σ hσ
    obtain ⟨c, hc, hσc⟩ := Finset.mem_biUnion.mp hσ
    rw [hfiber_spec hc, Finset.mem_filter] at hσc
    exact hσc.1
  have hmul_le : C.card * (fiber o).card ≤ (linearExtensions score S).card := by
    calc
      C.card * (fiber o).card = ∑ _c ∈ C, (fiber o).card := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ C, (fiber c).card := Finset.sum_le_sum hcard_eq
      _ = (C.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (linearExtensions score S).card := Finset.card_le_card hunion_sub
  rw [hfiber_spec hoC] at hmul_le
  exact (Nat.le_div_iff_mul_le (Finset.card_pos.mpr ⟨o, hoC⟩)).mpr
    (by simpa [mul_comm] using hmul_le)

/-- Uniform linear-extension top-1 probability bound `≤ 1 / |C|` in `ℝ`. -/
theorem linearExtensions_topOne_prob_le {V : Type u} [DecidableEq V]
    {score : V → ℝ} {S C : Finset V} {o : V}
    (hCS : C ⊆ S) (hconst : ∀ w ∈ C, score w = score o) (hoC : o ∈ C)
    (hne : (linearExtensions score S).Nonempty) :
    (((linearExtensions score S).filter
        (fun σ ↦ (S.equivFin (σ ⟨o, hCS hoC⟩)).val = 0)).card : ℝ) /
      ((linearExtensions score S).card : ℝ) ≤ 1 / (C.card : ℝ) := by
  have hdiv := linearExtensions_topOne_card_le hCS hconst hoC
  have hmul_nat :
      C.card * ((linearExtensions score S).filter
          (fun σ ↦ (S.equivFin (σ ⟨o, hCS hoC⟩)).val = 0)).card ≤
        (linearExtensions score S).card := by
    have h1 := Nat.mul_le_mul_left C.card hdiv
    exact h1.trans (Nat.mul_div_le _ _)
  have hmul :
      (C.card : ℝ) *
        (((linearExtensions score S).filter
            (fun σ ↦ (S.equivFin (σ ⟨o, hCS hoC⟩)).val = 0)).card : ℝ) ≤
        ((linearExtensions score S).card : ℝ) := by
    exact_mod_cast hmul_nat
  have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨o, hoC⟩)
  have hLpos : (0 : ℝ) < ((linearExtensions score S).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  rw [div_le_div_iff₀ hLpos hCpos, one_mul, mul_comm]
  exact hmul

/-- Specialization of the linear-extension top-1 probability bound to a structural recovery rule
and an indistinguishability subset `C ⊆ S`. -/
theorem structural_linearExtensions_topOne_prob_le {V : Type u} {T : Type v} [DecidableEq V]
    {G : TypedGraph V T} {s : ∀ {W : Type u}, TypedGraph W T → W → W → ℝ}
    (hs : IsStructuralRule s) {e o : V} {S C : Finset V}
    (hCS : C ⊆ S) (hC : ∀ w ∈ C, w ∈ indistClass G e o) (hoC : o ∈ C)
    (hne : (linearExtensions (fun w ↦ s G w e) S).Nonempty) :
    (((linearExtensions (fun w ↦ s G w e) S).filter
        (fun σ ↦ (S.equivFin (σ ⟨o, hCS hoC⟩)).val = 0)).card : ℝ) /
      ((linearExtensions (fun w ↦ s G w e) S).card : ℝ) ≤ 1 / (C.card : ℝ) :=
  linearExtensions_topOne_prob_le hCS
    (fun w hw ↦ structural_score_const_on_indistClass hs (hC w hw) (self_mem_indistClass G e o))
    hoC hne

end TopOneRanking

/-! ### Corollary 1: Isolation floor -/

section IsolationFloor

/-- The transposition `isolatedSwap G t hu hv : TypedAut G` swapping two isolated vertices
`u, v ∈ isolatedClass G t` while fixing every other vertex. -/
@[expose] def isolatedSwap {V : Type u} {T : Type v} [DecidableEq V]
    (G : TypedGraph V T) (t : T) {u v : V}
    (hu : u ∈ isolatedClass G t) (hv : v ∈ isolatedClass G t) : TypedAut G where
  toIso :=
    { toEquiv := Equiv.swap u v
      map_rel_iff' := by
        intro a b
        have hu_iso : IsIsolated G u := (mem_isolatedClass_iff.mp hu).2
        have hv_iso : IsIsolated G v := (mem_isolatedClass_iff.mp hv).2
        by_cases hau : a = u
        · rw [hau]; simp [hu_iso _, hv_iso _]
        · by_cases hav : a = v
          · rw [hav]; simp [hu_iso _, hv_iso _]
          · by_cases hbu : b = u
            · rw [hbu]
              have h1 : ¬ G.graph.Adj (Equiv.swap u v a) v :=
                fun h ↦ hv_iso _ ((G.graph.adj_comm _ _).mp h)
              have h2 : ¬ G.graph.Adj a u :=
                fun h ↦ hu_iso _ ((G.graph.adj_comm _ _).mp h)
              simp [h1, h2]
            · by_cases hbv : b = v
              · rw [hbv]
                have h1 : ¬ G.graph.Adj (Equiv.swap u v a) u :=
                  fun h ↦ hu_iso _ ((G.graph.adj_comm _ _).mp h)
                have h2 : ¬ G.graph.Adj a v :=
                  fun h ↦ hv_iso _ ((G.graph.adj_comm _ _).mp h)
                simp [h1, h2]
              · simp [Equiv.swap_apply_of_ne_of_ne hau hav,
                  Equiv.swap_apply_of_ne_of_ne hbu hbv] }
  type_eq := by
    intro w
    have hu_t : G.nodeType u = t := (mem_isolatedClass_iff.mp hu).1
    have hv_t : G.nodeType v = t := (mem_isolatedClass_iff.mp hv).1
    by_cases hwu : w = u
    · rw [hwu]; simp [hu_t, hv_t]
    · by_cases hwv : w = v
      · rw [hwv]; simp [hu_t, hv_t]
      · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv]

@[simp]
theorem isolatedSwap_apply {V : Type u} {T : Type v} [DecidableEq V]
    (G : TypedGraph V T) (t : T) {u v : V}
    (hu : u ∈ isolatedClass G t) (hv : v ∈ isolatedClass G t) (w : V) :
    isolatedSwap G t hu hv w = Equiv.swap u v w :=
  rfl

/-- Swapping two isolated vertices distinct from `e` belongs to `entityStab G e`. -/
theorem isolatedSwap_mem_entityStab {V : Type u} {T : Type v} [DecidableEq V]
    (G : TypedGraph V T) (t : T) {e u v : V}
    (hu : u ∈ isolatedClass G t) (hv : v ∈ isolatedClass G t)
    (hue : u ≠ e) (hve : v ≠ e) :
    isolatedSwap G t hu hv ∈ entityStab G e := by
  rw [mem_entityStab_iff, isolatedSwap_apply G t hu hv]
  exact Equiv.swap_apply_of_ne_of_ne hue.symm hve.symm

private noncomputable def isolatedPermEquiv {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) (e : V)
    (σ : Equiv.Perm {w : V // w ∈ isolatedClass G t \ {e}}) : Equiv.Perm V where
  toFun w :=
    let _ := Classical.propDecidable (w ∈ isolatedClass G t \ {e})
    if hw : w ∈ isolatedClass G t \ {e} then (σ ⟨w, hw⟩).1 else w
  invFun w :=
    let _ := Classical.propDecidable (w ∈ isolatedClass G t \ {e})
    if hw : w ∈ isolatedClass G t \ {e} then (σ⁻¹ ⟨w, hw⟩).1 else w
  left_inv w := by
    classical
    by_cases hw : w ∈ isolatedClass G t \ {e}
    · have hσ : (σ ⟨w, hw⟩).1 ∈ isolatedClass G t \ {e} := (σ ⟨w, hw⟩).2
      simp [hw, hσ]
    · simp [hw]
  right_inv w := by
    classical
    by_cases hw : w ∈ isolatedClass G t \ {e}
    · have _ : (σ⁻¹ ⟨w, hw⟩).1 ∈ isolatedClass G t \ {e} := (σ⁻¹ ⟨w, hw⟩).2
      simp [hw]
    · simp [hw]

/-- **Corollary 1 (Symmetric-group embedding)**: extending any permutation of
`isolatedClass G t \ {e}` by the identity outside embeds the symmetric group on isolated vertices
of type `t` (distinct from `e`) as a subgroup of `entityStab G e`. -/
noncomputable def isolatedPerm {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) (e : V) :
    Equiv.Perm {w : V // w ∈ isolatedClass G t \ {e}} →* entityStab G e where
  toFun σ :=
    ⟨{ toIso :=
        { toEquiv := isolatedPermEquiv G t e σ
          map_rel_iff' := by
            intro a b
            classical
            change G.graph.Adj (isolatedPermEquiv G t e σ a) (isolatedPermEquiv G t e σ b) ↔
              G.graph.Adj a b
            simp only [isolatedPermEquiv, Equiv.coe_fn_mk]
            split_ifs with ha hb hb
            · exact ⟨fun h ↦ False.elim ((σ ⟨a, ha⟩).2.1.2 _ h),
                fun h ↦ False.elim (ha.1.2 _ h)⟩
            · exact ⟨fun h ↦ False.elim ((σ ⟨a, ha⟩).2.1.2 _ h),
                fun h ↦ False.elim (ha.1.2 _ h)⟩
            · exact ⟨fun h ↦ False.elim ((σ ⟨b, hb⟩).2.1.2 _ h.symm),
                fun h ↦ False.elim (hb.1.2 _ h.symm)⟩
            · rfl }
       type_eq := fun w ↦ by
        classical
        change G.nodeType (isolatedPermEquiv G t e σ w) = G.nodeType w
        simp only [isolatedPermEquiv, Equiv.coe_fn_mk]
        split_ifs with hw
        · exact (σ ⟨w, hw⟩).2.1.1.trans hw.1.1.symm
        · rfl },
      by
        classical
        change isolatedPermEquiv G t e σ e = e
        simp [isolatedPermEquiv]⟩
  map_one' := by
    ext w
    classical
    change isolatedPermEquiv G t e 1 w = w
    simp [isolatedPermEquiv]
  map_mul' σ τ := by
    ext w
    classical
    change isolatedPermEquiv G t e (σ * τ) w =
      isolatedPermEquiv G t e σ (isolatedPermEquiv G t e τ w)
    simp only [isolatedPermEquiv, Equiv.coe_fn_mk]
    by_cases hw : w ∈ isolatedClass G t \ {e}
    · have hτw : (τ ⟨w, hw⟩).1 ∈ isolatedClass G t \ {e} := (τ ⟨w, hw⟩).2
      simp [hw, hτw]
    · simp [hw]

theorem isolatedPerm_apply_mem {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) (e : V)
    (σ : Equiv.Perm {w : V // w ∈ isolatedClass G t \ {e}}) {w : V}
    (hw : w ∈ isolatedClass G t \ {e}) :
    ((isolatedPerm G t e σ : TypedAut G) w) = (σ ⟨w, hw⟩).1 := by
  classical
  have h_eq : ((isolatedPerm G t e σ : TypedAut G) w) = isolatedPermEquiv G t e σ w := by
    simp only [isolatedPerm]
    rfl
  rw [h_eq]
  simp only [isolatedPermEquiv, Equiv.coe_fn_mk]
  split_ifs
  rfl

theorem isolatedPerm_apply_notMem {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) (e : V)
    (σ : Equiv.Perm {w : V // w ∈ isolatedClass G t \ {e}}) {w : V}
    (hw : w ∉ isolatedClass G t \ {e}) :
    ((isolatedPerm G t e σ : TypedAut G) w) = w := by
  classical
  have h_eq : ((isolatedPerm G t e σ : TypedAut G) w) = isolatedPermEquiv G t e σ w := by
    simp only [isolatedPerm]
    rfl
  rw [h_eq]
  simp only [isolatedPermEquiv, Equiv.coe_fn_mk]
  split_ifs
  rfl

theorem isolatedPerm_injective {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) (e : V) :
    Function.Injective (isolatedPerm G t e) := by
  intro σ τ h
  ext ⟨w, hw⟩
  have hw_eq := congrArg (fun φ : entityStab G e ↦ (φ : TypedAut G) w) h
  rw [isolatedPerm_apply_mem G t e σ hw, isolatedPerm_apply_mem G t e τ hw] at hw_eq
  exact hw_eq

/-- When `e ∉ isolatedClass G t` (in particular, when `e` is non-isolated or of a different type),
the full symmetric group `Equiv.Perm (isolatedClass G t)` embeds injectively into
`entityStab G e`. -/
noncomputable def isolatedPermOfNotMem {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) {e : V} (he : e ∉ isolatedClass G t) :
    Equiv.Perm {w : V // w ∈ isolatedClass G t} →* entityStab G e :=
  let eSub : {w : V // w ∈ isolatedClass G t} ≃ {w : V // w ∈ isolatedClass G t \ {e}} :=
    Equiv.subtypeEquivRight fun w ↦
      ⟨fun hw ↦ ⟨hw, fun heq ↦ he (heq ▸ hw)⟩, fun hw ↦ hw.1⟩
  (isolatedPerm G t e).comp
    { toFun := Equiv.permCongr eSub
      map_one' := by ext x; simp
      map_mul' := fun σ τ ↦ by ext x; simp }

theorem isolatedPermOfNotMem_apply_mem {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) {e : V} (he : e ∉ isolatedClass G t)
    (σ : Equiv.Perm {w : V // w ∈ isolatedClass G t}) {w : V}
    (hw : w ∈ isolatedClass G t) :
    ((isolatedPermOfNotMem G t he σ : TypedAut G) w) = (σ ⟨w, hw⟩).1 := by
  have hwe : w ≠ e := fun heq ↦ he (heq ▸ hw)
  have hw' : w ∈ isolatedClass G t \ {e} := ⟨hw, hwe⟩
  change ((isolatedPerm G t e (Equiv.permCongr _ σ) : TypedAut G) w) = _
  rw [isolatedPerm_apply_mem G t e _ hw']
  rfl

theorem isolatedPermOfNotMem_apply_notMem {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) {e : V} (he : e ∉ isolatedClass G t)
    (σ : Equiv.Perm {w : V // w ∈ isolatedClass G t}) {w : V}
    (hw : w ∉ isolatedClass G t) :
    ((isolatedPermOfNotMem G t he σ : TypedAut G) w) = w := by
  have hw' : w ∉ isolatedClass G t \ {e} := fun h ↦ hw h.1
  change ((isolatedPerm G t e (Equiv.permCongr _ σ) : TypedAut G) w) = _
  exact isolatedPerm_apply_notMem G t e _ hw'

theorem isolatedPermOfNotMem_injective {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) {e : V} (he : e ∉ isolatedClass G t) :
    Function.Injective (isolatedPermOfNotMem G t he) := by
  intro σ τ h
  ext ⟨w, hw⟩
  have hw_eq := congrArg (fun φ : entityStab G e ↦ (φ : TypedAut G) w) h
  rw [isolatedPermOfNotMem_apply_mem G t he σ hw,
    isolatedPermOfNotMem_apply_mem G t he τ hw] at hw_eq
  exact hw_eq

/-- Every isolated vertex of type `t` distinct from `e` lies in the indistinguishability class
`indistClass G e o` of any isolated vertex `o ∈ isolatedClass G t \ {e}`. -/
theorem isolatedClass_diff_singleton_subset_indistClass {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) {e o : V}
    (ho : o ∈ isolatedClass G t \ {e}) :
    isolatedClass G t \ {e} ⊆ indistClass G e o := by
  classical
  intro w hw
  have ho_iso : o ∈ isolatedClass G t := ho.1
  have hoe : o ≠ e := ho.2
  have hw_iso : w ∈ isolatedClass G t := hw.1
  have hwe : w ≠ e := hw.2
  refine mem_indistClass_iff.mpr ⟨isolatedSwap G t ho_iso hw_iso,
    isolatedSwap_mem_entityStab G t ho_iso hw_iso hoe hwe, ?_⟩
  simp

/-- Exact identification `indistClass G e o = isolatedClass G t \ {e}` for any isolated vertex
`o ∈ isolatedClass G t \ {e}`. -/
theorem indistClass_eq_isolatedClass_diff_singleton {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) {e o : V}
    (ho : o ∈ isolatedClass G t \ {e}) :
    indistClass G e o = isolatedClass G t \ {e} := by
  refine Set.Subset.antisymm ?_ (isolatedClass_diff_singleton_subset_indistClass G t ho)
  intro w hw
  obtain ⟨φ, hφ, rfl⟩ := mem_indistClass_iff.mp hw
  have ho_t : G.nodeType o = t := (mem_isolatedClass_iff.mp ho.1).1
  have ho_iso : IsIsolated G o := (mem_isolatedClass_iff.mp ho.1).2
  have hφe : φ e = e := mem_entityStab_iff.mp hφ
  refine ⟨mem_isolatedClass_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [φ.type_eq o, ho_t]
  · intro z hadj
    have hadj' : G.graph.Adj (φ o) (φ (φ.symm z)) := by simpa using hadj
    exact ho_iso (φ.symm z) (φ.map_adj_iff.mp hadj')
  · intro hwe
    exact ho.2 (φ.bijective.1 (hwe.trans hφe.symm))

/-- When `e ∉ isolatedClass G t`, all isolated vertices of type `t` collapse into a single
indistinguishability class `isolatedClass G t = indistClass G e o`. -/
theorem isolatedClass_eq_indistClass {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) {e o : V}
    (he : e ∉ isolatedClass G t) (ho : o ∈ isolatedClass G t) :
    isolatedClass G t = indistClass G e o := by
  have hoe : o ≠ e := fun h ↦ he (h ▸ ho)
  rw [indistClass_eq_isolatedClass_diff_singleton G t ⟨ho, hoe⟩,
    Set.sdiff_singleton_eq_self he]

/-- Special case of `isolatedClass_eq_indistClass` when `e` is non-isolated. -/
theorem isolatedClass_eq_indistClass_of_not_isIsolated {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) {e o : V}
    (he : ¬ IsIsolated G e) (ho : o ∈ isolatedClass G t) :
    isolatedClass G t = indistClass G e o :=
  isolatedClass_eq_indistClass G t (fun h ↦ he (mem_isolatedClass_iff.mp h).2) ho

/-- Special case of `isolatedClass_eq_indistClass` when `e` has type distinct from `t`. -/
theorem isolatedClass_eq_indistClass_of_nodeType_ne {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) {e o : V}
    (he : G.nodeType e ≠ t) (ho : o ∈ isolatedClass G t) :
    isolatedClass G t = indistClass G e o :=
  isolatedClass_eq_indistClass G t (fun h ↦ he (mem_isolatedClass_iff.mp h).1) ho

/-- **Isolation floor (empirical ROC-AUC)**: ranking an isolated true owner
`o ∈ isolatedClass G t` (`o ≠ e`) against any nonempty finite set `D` of isolated decoys of
type `t` (distinct from `e`) under any structural rule yields empirical ROC-AUC `= 1 / 2`. -/
theorem isolation_floor_empiricalAuc_eq_half {V : Type u} {T : Type v}
    {G : TypedGraph V T} {s : ∀ {W : Type u}, TypedGraph W T → W → W → ℝ}
    (hs : IsStructuralRule s) {t : T} {e o : V}
    (ho : o ∈ isolatedClass G t) (hoe : o ≠ e) {D : Finset V}
    (hD : ∀ w ∈ D, w ∈ isolatedClass G t ∧ w ≠ e) (hDne : D.Nonempty) :
    ProbabilityTheory.empiricalAuc
      (fun _ : Unit ↦ s G o e) (fun w : D ↦ s G w.1 e) = 1 / 2 :=
  structural_empiricalAuc_eq_half hs
    (fun w hw ↦ isolatedClass_diff_singleton_subset_indistClass G t ⟨ho, hoe⟩ (hD w hw)) hDne

/-- **Isolation floor (distributional ROC-AUC)**: for an isolated true owner
`o ∈ isolatedClass G t` (`o ≠ e`) and any structural rule `s`, any two probability measures
supported on `isolatedClass G t \ {e}` yield distributional ROC-AUC `= 1 / 2`. -/
theorem isolation_floor_distributionalAuc_eq_half {V : Type u} {T : Type v}
    {G : TypedGraph V T} {s : ∀ {W : Type u}, TypedGraph W T → W → W → ℝ}
    (hs : IsStructuralRule s) {t : T} {e o : V}
    (ho : o ∈ isolatedClass G t) (hoe : o ≠ e) [MeasurableSpace V]
    (P₁ P₀ : MeasureTheory.Measure V)
    [MeasureTheory.IsProbabilityMeasure P₁] [MeasureTheory.IsProbabilityMeasure P₀]
    (hP₁ : P₁ (isolatedClass G t \ {e})ᶜ = 0) (hP₀ : P₀ (isolatedClass G t \ {e})ᶜ = 0) :
    ProbabilityTheory.distributionalAuc
      (P₁.map (fun w ↦ s G w e)) (P₀.map (fun w ↦ s G w e)) = 1 / 2 := by
  have hsub : (indistClass G e o)ᶜ ⊆ (isolatedClass G t \ {e})ᶜ :=
    Set.compl_subset_compl.mpr (isolatedClass_diff_singleton_subset_indistClass G t ⟨ho, hoe⟩)
  exact structural_distributionalAuc_eq_half hs P₁ P₀
    (MeasureTheory.measure_mono_null hsub hP₁)
    (MeasureTheory.measure_mono_null hsub hP₀)

end IsolationFloor

/-! ### Intended-domain non-vacuity and separation witnesses -/

section NonVacuityWitnesses

/-- The four vertex types of an offshore leak network. -/
inductive LeakNodeType where
  | entity
  | officer
  | address
  | intermediary
  deriving DecidableEq, Repr

/-- Concrete 6-vertex typed graph exhibiting a non-isolated target shell entity (`0`) joined to
an address (`1`), a nominal director (`2`), and an intermediary (`3`), together with two
isolated officers (`4` and `5`) of common type `.officer`. -/
@[expose] def leakWitnessGraph : TypedGraph (Fin 6) LeakNodeType where
  graph :=
    { Adj := fun u v ↦
        (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3))
      symm := ⟨fun u v h ↦ by omega⟩
      loopless := ⟨fun u h ↦ by omega⟩ }
  nodeType := fun u ↦
    match u with
    | 0 => .entity
    | 1 => .address
    | 2 => .officer
    | 3 => .intermediary
    | 4 => .officer
    | 5 => .officer

/-- Finite neighbor-set instance for `leakWitnessGraph`. -/
scoped instance instFintypeNeighborSetLeakWitnessGraph (w : Fin 6) :
    Fintype (leakWitnessGraph.graph.neighborSet w) :=
  @Subtype.fintype (Fin 6) (· ∈ leakWitnessGraph.graph.neighborSet w)
    (fun z ↦ by simp only [SimpleGraph.mem_neighborSet, leakWitnessGraph]; infer_instance)
    inferInstance

/-- In `leakWitnessGraph`, vertex `4` is isolated (`footprintDeg = 0`). -/
theorem leakWitnessGraph_isIsolated_four :
    IsIsolated leakWitnessGraph 4 ∧ footprintDeg leakWitnessGraph 4 = 0 := by
  have hiso : IsIsolated leakWitnessGraph 4 := by
    intro z h
    fin_cases z <;> simp [leakWitnessGraph] at h
  exact ⟨hiso, (footprintDeg_eq_zero_iff_isIsolated leakWitnessGraph 4).mpr hiso⟩

/-- In `leakWitnessGraph`, vertex `5` is isolated (`footprintDeg = 0`). -/
theorem leakWitnessGraph_isIsolated_five :
    IsIsolated leakWitnessGraph 5 ∧ footprintDeg leakWitnessGraph 5 = 0 := by
  have hiso : IsIsolated leakWitnessGraph 5 := by
    intro z h
    fin_cases z <;> simp [leakWitnessGraph] at h
  exact ⟨hiso, (footprintDeg_eq_zero_iff_isIsolated leakWitnessGraph 5).mpr hiso⟩

/-- In `leakWitnessGraph`, the target entity `0` has observed footprint degree `3`. -/
theorem leakWitnessGraph_footprintDeg_zero :
    footprintDeg leakWitnessGraph 0 = 3 := by
  rw [footprintDeg_def, SimpleGraph.degree]
  have hnbr : leakWitnessGraph.graph.neighborFinset 0 = {1, 2, 3} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    fin_cases x <;> simp [leakWitnessGraph]
  rw [hnbr]
  decide

/-- The isolated officers of `leakWitnessGraph` are exactly `{4, 5}`. -/
theorem leakWitnessGraph_mem_isolatedClass_officer (w : Fin 6) :
    w ∈ isolatedClass leakWitnessGraph .officer ↔ w = 4 ∨ w = 5 := by
  fin_cases w <;> simp [mem_isolatedClass_iff, leakWitnessGraph]

/-- The indistinguishability class `indistClass leakWitnessGraph 0 4` is `{4, 5}` (size `2`). -/
theorem leakWitnessGraph_mem_indistClass_four (w : Fin 6) :
    w ∈ indistClass leakWitnessGraph 0 4 ↔ w = 4 ∨ w = 5 := by
  have he : (0 : Fin 6) ∉ isolatedClass leakWitnessGraph .officer := by
    rw [leakWitnessGraph_mem_isolatedClass_officer]
    decide
  have ho : (4 : Fin 6) ∈ isolatedClass leakWitnessGraph .officer := by
    rw [leakWitnessGraph_mem_isolatedClass_officer]
    decide
  rw [← isolatedClass_eq_indistClass leakWitnessGraph .officer he ho]
  exact leakWitnessGraph_mem_isolatedClass_officer w

/-- Concrete intended-domain witness: on `leakWitnessGraph`, every structural rule achieves
empirical ROC-AUC `= 1 / 2` and top-1 probability `≤ 1 / 2` on
`indistClass leakWitnessGraph 0 4`. -/
theorem exists_nondegenerate_isolation_floor :
    ∃ (G : TypedGraph (Fin 6) LeakNodeType) (e o : Fin 6) (C : Finset (Fin 6)),
      G.graph.Adj e 1 ∧
      G.graph.Adj e 2 ∧
      G.graph.Adj e 3 ∧
      IsIsolated G o ∧
      C.card = 2 ∧
      (∀ w : Fin 6, w ∈ indistClass G e o ↔ w ∈ C) ∧
      ∀ (s : ∀ {W : Type}, TypedGraph W LeakNodeType → W → W → ℝ),
        IsStructuralRule s →
          ProbabilityTheory.empiricalAuc
            (fun _ : Unit ↦ s G o e) (fun w : C ↦ s G w.1 e) = 1 / 2 ∧
          topOneProb (fun w ↦ s G w e) Finset.univ o ≤ 1 / 2 := by
  refine ⟨leakWitnessGraph, 0, 4, {4, 5}, ?_, ?_, ?_,
    leakWitnessGraph_isIsolated_four.1, by decide, ?_, ?_⟩
  · simp [leakWitnessGraph]
  · simp [leakWitnessGraph]
  · simp [leakWitnessGraph]
  · intro w
    rw [leakWitnessGraph_mem_indistClass_four]
    simp
  · intro s hs
    have hC : ∀ w ∈ ({4, 5} : Finset (Fin 6)), w ∈ indistClass leakWitnessGraph 0 4 := by
      intro w hw
      rw [leakWitnessGraph_mem_indistClass_four]
      simpa using hw
    refine ⟨structural_empiricalAuc_eq_half hs hC ⟨4, by simp⟩, ?_⟩
    have hle := topOneProb_le_inv_card hs (Finset.subset_univ ({4, 5} : Finset (Fin 6)))
      hC ⟨4, by simp⟩
    have hcard : (({4, 5} : Finset (Fin 6)).card : ℝ) = 2 := by norm_num
    rwa [hcard] at hle

/-- Two-component 4-vertex typed graph on `Fin 4` separating disconnection from isolation:
edges join `{0, 1}` and `{2, 3}`, so officer `2` has footprint degree `1` (`¬ IsIsolated`) yet
is unreachable from target entity `0`. -/
@[expose] def disconnectionWitnessGraph :
    TypedGraph (Fin 4) LeakNodeType where
  graph :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      symm := ⟨fun u v h ↦ by omega⟩
      loopless := ⟨fun u h ↦ by omega⟩ }
  nodeType := fun u ↦
    match u with
    | 0 => .entity
    | 1 => .address
    | 2 => .officer
    | 3 => .address

/-- Disconnection does not imply isolation: there exists a typed graph with an officer `o`
disconnected from target entity `e` (`¬ G.graph.Reachable o e`) that nevertheless has a
nonzero observed footprint (`¬ IsIsolated G o`). -/
theorem exists_disconnected_not_isolated :
    ∃ (V : Type) (T : Type) (G : TypedGraph V T) (e o : V),
      ¬ G.graph.Reachable o e ∧ ¬ IsIsolated G o := by
  refine ⟨Fin 4, LeakNodeType, disconnectionWitnessGraph, 0, 2, ?_, ?_⟩
  · rintro ⟨p⟩
    have hcomp : ∀ {a b : Fin 4}, disconnectionWitnessGraph.graph.Walk a b →
        (a = 2 ∨ a = 3) → (b = 2 ∨ b = 3) := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hadj _ ih =>
        intro hx
        have hy : y = 2 ∨ y = 3 := by
          simp only [disconnectionWitnessGraph] at hadj
          omega
        exact ih hy
    have h0 := hcomp p (Or.inl rfl)
    omega
  · exact not_isIsolated_of_adj (z := 3) (by simp [disconnectionWitnessGraph])

end NonVacuityWitnesses

end Papers.arxiv_2609_26171
