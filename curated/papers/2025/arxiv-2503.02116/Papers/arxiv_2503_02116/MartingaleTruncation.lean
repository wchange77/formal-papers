module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Soheil Mohajer, Behrouz
   Touri, "Multi-Agent Fact Checking", arXiv:2503.02116 (v1), https://arxiv.org/abs/2503.02116.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02116.MeanField
public import PaperLib.Probability.StochasticApproximation.StepSize
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.StepDescent

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Step-Size Schedules, Truncation Covers, Resetting Estimator, and Martingale Noise

Formalization in Lean 4 under standard Lean axioms of Robbins–Monro step sizes, the supervised
add-`β` estimator, weak and compact-exhausting truncation covers, the coordinate-band truncation
family, the resetting online estimator and its stochastic approximation decomposition, martingale
noise convergence, and a three-agent counterexample showing the necessity of compact exhaustion
from Verma, Mohajer, and Touri, "Multi-Agent Fact Checking" (`arXiv:2503.02116v1`).

## Main declarations
`IsStepSizeSeq`, `isStepSizeSeq_one_div_succ`, `addBetaEstimator`, `addBetaStepSize`,
`addBetaEstimator_zero`, `addBetaEstimator_succ`, `IsWeakTruncationCover`,
`IsExpandingTruncationCover`, `explicitTruncationSet`,
`isExpandingTruncationCover_explicitTruncationSet`, `resettingPair`, `resettingEstimator`,
`resettingCounter`, `resettingEstimator_mem_active`, `resettingEstimator_mem_extendedCube`,
`resettingMartingaleDiff`, `resettingEstimator_eq_expandingTruncationIter`,
`resettingCounter_eq_expandingTruncationIndex`, `resettingCorrection`,
`resettingEstimator_eq_sa_correction`, `resettingCorrection_eq_zero_iff`, `onlineMartingaleDiff`,
`onlineEstimator_eq_sa`, `verdictFiltration`, `onlineEstimatorFiltration`,
`isMartingaleDifference_onlineMartingaleDiff`, `isMartingaleDifference_resettingMartingaleDiff`,
`convergenceEvent`, `ae_mem_convergenceEvent`, `measure_convergenceEvent_eq_one`,
`puncturedTruncationSet`, `isWeakTruncationCover_puncturedTruncationSet`,
`not_isExpandingTruncationCover_puncturedTruncationSet`,
`not_bddAbove_resettingCounter_puncturedTruncationSet_on_convergenceEvent`.

## Source correspondence
* Section 3.2 (`\label{asmp:stepsizes}`, `main.tex:315-342` in `arXiv:2503.02116v1`):
  `IsStepSizeSeq`, `isStepSizeSeq_one_div_succ`, `addBetaEstimator`, `addBetaStepSize`,
  `addBetaEstimator_zero`, `addBetaEstimator_succ`.
* Section 3.3 (`main.tex:345-357` in `arXiv:2503.02116v1`): `IsWeakTruncationCover`,
  `IsExpandingTruncationCover`, `explicitTruncationSet`,
  `isExpandingTruncationCover_explicitTruncationSet`.
* Section 3.4 & 5.1, Eqs. (11)–(12) & (17) (`\label{eq:projected_update_rule}`,
  `main.tex:359-376, 486-494`): `resettingPair`,
  `resettingEstimator`, `resettingCounter`, `resettingMartingaleDiff`,
  `resettingEstimator_eq_expandingTruncationIter`,
  `resettingCounter_eq_expandingTruncationIndex`, `resettingCorrection`,
  `resettingEstimator_eq_sa_correction`, `resettingCorrection_eq_zero_iff`.
* Section 5.1, Section 5.4, Appendix B & E, Lemma 2, Lemma 6, and Eq. (20) (`\label{eq:omegaConv}`,
  `main.tex:440-457, 618-631, 682-694, 902-912`): `onlineMartingaleDiff`,
  `onlineEstimator_eq_sa`, `verdictFiltration`, `onlineEstimatorFiltration`,
  `isMartingaleDifference_onlineMartingaleDiff`, `isMartingaleDifference_resettingMartingaleDiff`,
  `convergenceEvent`, `ae_mem_convergenceEvent`, `measure_convergenceEvent_eq_one`.

## Formalization Notes
* In Section 3.3 (`main.tex:350` of `arXiv:2503.02116v1`), conditions (i)–(iii) on `{K_t}` omit
  compact exhaustion of `extendedCube n`, which holds for `explicitTruncationSet`
  (`isExpandingTruncationCover_explicitTruncationSet`) but fails for `puncturedTruncationSet`
  (`not_isExpandingTruncationCover_puncturedTruncationSet`), where `resettingCounter` diverges on
  every path in `convergenceEvent`.
-/

public section
open Filter Finset Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2503_02116

/-! ### Step-Size Schedules and Supervised Add-`β` Estimator -/

/-- Positive, nonincreasing, non-summable, square-summable Robbins–Monro step-size sequence. -/
def IsStepSizeSeq (η : ℕ → ℝ) : Prop :=
  (∀ t, 0 < η t) ∧ Antitone η ∧ ¬ Summable η ∧ Summable (fun t ↦ (η t) ^ 2)
/-- Definitional unfolding lemma for `IsStepSizeSeq`. -/
theorem isStepSizeSeq_def (η : ℕ → ℝ) : IsStepSizeSeq η =
    ((∀ t, 0 < η t) ∧ Antitone η ∧ ¬ Summable η ∧ Summable (fun t ↦ (η t) ^ 2)) := by rfl
@[simp, grind =] theorem isStepSizeSeq_iff {η : ℕ → ℝ} : IsStepSizeSeq η ↔
    (∀ t, 0 < η t) ∧ Antitone η ∧ ¬ Summable η ∧ Summable (fun t ↦ (η t) ^ 2) := by rfl
/-- Every `IsStepSizeSeq` schedule satisfies `ProbabilityTheory.IsRobbinsMonroStepSize`. -/
theorem IsStepSizeSeq.isRobbinsMonroStepSize {η : ℕ → ℝ} (h : IsStepSizeSeq η) :
    ProbabilityTheory.IsRobbinsMonroStepSize η :=
  ProbabilityTheory.isRobbinsMonroStepSize_iff.2 ⟨fun t ↦ (h.1 t).le, h.2.2.1, h.2.2.2⟩
/-- Every `IsStepSizeSeq` schedule converges to `0` as `t → ∞`. -/
theorem IsStepSizeSeq.tendsto_zero {η : ℕ → ℝ} (h : IsStepSizeSeq η) : Tendsto η atTop (𝓝 0) :=
  h.isRobbinsMonroStepSize.tendsto_zero

private lemma isStepSizeSeq_div_add {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    IsStepSizeSeq (fun t : ℕ ↦ c / ((t : ℝ) + γ)) := by
  have hrm : ProbabilityTheory.IsRobbinsMonroStepSize (fun t : ℕ ↦ c / ((t : ℝ) + γ)) := by
    rw [show (fun t : ℕ ↦ c / ((t : ℝ) + γ)) = ProbabilityTheory.polyStepSize c γ 1 by
      ext t; rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_one]]
    exact ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_one hc hγ
  exact ⟨fun _ ↦ div_pos hc (by positivity), fun _ _ _ ↦
    div_le_div_of_nonneg_left hc.le (by positivity) (by gcongr), hrm.not_summable, hrm.summable_sq⟩

/-- The canonical harmonic step-size sequence `t ↦ 1 / (t + 1)` satisfies `IsStepSizeSeq`. -/
theorem isStepSizeSeq_one_div_succ : IsStepSizeSeq (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) :=
  isStepSizeSeq_div_add one_pos one_pos

/-- Supervised add-`β` estimator `Q_i(t) = (β + ∑_{k=1}^t 1_{R_i(k) ≠ S(k)}) / (t + 2β)`. -/
noncomputable def addBetaEstimator {n : ℕ} (β : ℝ) (S : ℕ → Bool) (R : ℕ → Verdict n) (t : ℕ)
    (i : Fin n) : ℝ :=
  (β + ∑ k ∈ Finset.range t, if R (k + 1) i ≠ S (k + 1) then (1 : ℝ) else 0) / ((t : ℝ) + 2 * β)
/-- Definitional unfolding lemma for `addBetaEstimator`. -/
theorem addBetaEstimator_def {n : ℕ} (β : ℝ) (S : ℕ → Bool) (R : ℕ → Verdict n) (t : ℕ)
    (i : Fin n) : addBetaEstimator β S R t i = (β + ∑ k ∈ Finset.range t,
      if R (k + 1) i ≠ S (k + 1) then (1 : ℝ) else 0) / ((t : ℝ) + 2 * β) := by rfl
/-- Step-size schedule `η'_t = 1 / (t + 1 + 2β)` associated with `addBetaEstimator`. -/
noncomputable def addBetaStepSize (β : ℝ) (t : ℕ) : ℝ := 1 / ((t : ℝ) + 1 + 2 * β)
/-- Definitional unfolding lemma for `addBetaStepSize`. -/
theorem addBetaStepSize_def (β : ℝ) (t : ℕ) :
    addBetaStepSize β t = 1 / ((t : ℝ) + 1 + 2 * β) := by rfl
/-- For `0 < β`, `addBetaEstimator` starts at `1 / 2` at `t = 0`. -/
theorem addBetaEstimator_zero {n : ℕ} {β : ℝ} (hβ : 0 < β) (S : ℕ → Bool) (R : ℕ → Verdict n)
    (i : Fin n) : addBetaEstimator β S R 0 i = 1 / 2 := by
  rw [addBetaEstimator_def, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero, zero_add]
  have := hβ.ne'; field_simp
/-- Recursive update `Q_i(t + 1) = (1 - η'_t) Q_i(t) + η'_t 1_{R_i(t+1) ≠ S(t+1)}`. -/
theorem addBetaEstimator_succ {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (S : ℕ → Bool) (R : ℕ → Verdict n)
    {t : ℕ} (ht : 0 < β ∨ 1 ≤ t) (i : Fin n) :
    addBetaEstimator β S R (t + 1) i = (1 - addBetaStepSize β t) * addBetaEstimator β S R t i +
      addBetaStepSize β t * (if R (t + 1) i ≠ S (t + 1) then 1 else 0) := by
  have hden1 : (t : ℝ) + 2 * β ≠ 0 :=
    ht.elim (fun _ ↦ by positivity) (fun ht1 ↦ by linarith [show (1 : ℝ) ≤ t by exact_mod_cast ht1])
  have hden2 : (t : ℝ) + 2 * β + 1 ≠ 0 := by positivity
  rw [addBetaEstimator_def, addBetaEstimator_def, addBetaStepSize_def, Finset.sum_range_succ,
    Nat.cast_add, Nat.cast_one, show (t : ℝ) + 1 + 2 * β = (t : ℝ) + 2 * β + 1 by ring,
    one_sub_div hden2, add_sub_cancel_right, div_mul_div_comm,
    mul_comm ((t : ℝ) + 2 * β + 1) ((t : ℝ) + 2 * β), mul_div_mul_left _ _ hden1,
    one_div_mul_eq_div, ← add_div]; ring

/-! ### Truncation Covers and Explicit Coordinate-Band Truncation Family -/

section TruncationCovers
variable {n : ℕ}

/-- Monotone sequence of compact subsets whose union equals `extendedCube n`. -/
def IsWeakTruncationCover (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (⋃ t : ℕ, K t) = extendedCube n ∧ (∀ t : ℕ, IsCompact (K t)) ∧ Monotone K
/-- Definitional unfolding lemma for `IsWeakTruncationCover`. -/
theorem isWeakTruncationCover_def (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) :
    IsWeakTruncationCover K =
      ((⋃ t : ℕ, K t) = extendedCube n ∧ (∀ t : ℕ, IsCompact (K t)) ∧ Monotone K) := by rfl
@[simp, grind =] theorem isWeakTruncationCover_iff {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} :
    IsWeakTruncationCover K ↔
      (⋃ t : ℕ, K t) = extendedCube n ∧ (∀ t : ℕ, IsCompact (K t)) ∧ Monotone K := by rfl
/-- Every set in a weak truncation cover is contained in `extendedCube n`. -/
theorem IsWeakTruncationCover.subset_extendedCube {K : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsWeakTruncationCover K) (t : ℕ) : K t ⊆ extendedCube n :=
  (Set.subset_iUnion K t).trans hK.1.le

/-- Weak truncation cover exhausting all compact subsets of `extendedCube n`. -/
def IsExpandingTruncationCover (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsWeakTruncationCover K ∧
    ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsCompact C → C ⊆ extendedCube n → ∃ q : ℕ, C ⊆ K q
/-- Definitional unfolding lemma for `IsExpandingTruncationCover`. -/
theorem isExpandingTruncationCover_def (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) :
    IsExpandingTruncationCover K = (IsWeakTruncationCover K ∧
      ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsCompact C → C ⊆ extendedCube n → ∃ q : ℕ, C ⊆ K q) :=
  by rfl
@[simp, grind =] theorem isExpandingTruncationCover_iff {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} :
    IsExpandingTruncationCover K ↔ IsWeakTruncationCover K ∧
      ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsCompact C → C ⊆ extendedCube n → ∃ q : ℕ, C ⊆ K q :=
  by rfl

/-- Explicit coordinate-band truncation set `⋃ i, {x ∈ [0, 1]^n | ∀ j ≠ i, |x_j - 1 / 2| ≤ r_t}`. -/
def explicitTruncationSet (r : ℕ → ℝ) (t : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ i : Fin n, {x ∈ closedCube n | ∀ j : Fin n, j ≠ i → |x j - 1 / 2| ≤ r t}
/-- Definitional unfolding lemma for `explicitTruncationSet`. -/
theorem explicitTruncationSet_def (r : ℕ → ℝ) (t : ℕ) : explicitTruncationSet (n := n) r t =
    ⋃ i : Fin n, {x ∈ closedCube n | ∀ j : Fin n, j ≠ i → |x j - 1 / 2| ≤ r t} := by rfl
@[simp, grind =] theorem mem_explicitTruncationSet_iff {r : ℕ → ℝ} {t : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ explicitTruncationSet r t ↔
      ∃ i : Fin n, x ∈ closedCube n ∧ ∀ j : Fin n, j ≠ i → |x j - 1 / 2| ≤ r t := by
  simp [explicitTruncationSet]

/-- For `[NeZero n]` and strictly increasing `r_t → 1 / 2`, `explicitTruncationSet r` is an
`IsExpandingTruncationCover` of `extendedCube n`. -/
theorem isExpandingTruncationCover_explicitTruncationSet [NeZero n] {r : ℕ → ℝ}
    (hmono : StrictMono r) (htend : Tendsto r atTop (𝓝 (1 / 2))) :
    IsExpandingTruncationCover (explicitTruncationSet (n := n) r) := by
  let U (q : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ i : Fin n, {x | ∀ j : Fin n, j ≠ i → |x j - 1 / 2| < r q}
  have hU_open (q : ℕ) : IsOpen (U q) := isOpen_iUnion fun i ↦ by
    simp_rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt ((PiLp.continuous_apply 2 _ j).sub continuous_const).abs continuous_const
  have hU_mono : Monotone U := fun _ _ h12 _ hx ↦ let ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    Set.mem_iUnion.2 ⟨i, fun j hji ↦ (hi j hji).trans_le (hmono.monotone h12)⟩
  have hU_cover : ∀ x ∈ extendedCube n, ∃ q : ℕ, x ∈ U q := fun x hx ↦ by
    have ⟨i, hi⟩ : ∃ i : Fin n, ∀ j : Fin n, j ≠ i → |x j - 1 / 2| < 1 / 2 := by
      rcases mem_extendedCube_iff.1 hx with hxo | hxb
      · exact ⟨0, fun j _ ↦ abs_lt.2 ⟨by linarith [(mem_openCube_iff.1 hxo j).1],
          by linarith [(mem_openCube_iff.1 hxo j).2]⟩⟩
      · obtain ⟨i, hxi⟩ := mem_boundarySet_iff.1 hxb
        exact ⟨i, fun j hji ↦ abs_lt.2 ⟨by linarith [((mem_boundarySetAt_iff.1 hxi).2 j hji).1],
          by linarith [((mem_boundarySetAt_iff.1 hxi).2 j hji).2]⟩⟩
    obtain ⟨q, hq⟩ := (eventually_all.2 fun j : Fin n ↦
      if hji : j = i then Eventually.of_forall fun _ hne ↦ absurd hji hne
      else (htend.eventually (lt_mem_nhds (hi j hji))).mono fun _ h _ ↦ h).exists
    exact ⟨q, Set.mem_iUnion.2 ⟨i, hq⟩⟩
  have hsub (t : ℕ) : explicitTruncationSet (n := n) r t ⊆ extendedCube n := fun x hx ↦ by
    obtain ⟨i, hx_cl, hband⟩ := mem_explicitTruncationSet_iff.1 hx
    have hrt : r t < 1 / 2 := (hmono (Nat.lt_succ_self t)).trans_le <|
      ge_of_tendsto htend ((eventually_ge_atTop (t + 1)).mono fun _ hk ↦ hmono.monotone hk)
    have hother (j : Fin n) (hji : j ≠ i) : 0 < x j ∧ x j < 1 :=
      ⟨by linarith [(abs_lt.1 ((hband j hji).trans_lt hrt)).1],
       by linarith [(abs_lt.1 ((hband j hji).trans_lt hrt)).2]⟩
    obtain ⟨hi0, hi1⟩ := mem_closedCube_iff.1 hx_cl i
    by_cases hopen : 0 < x i ∧ x i < 1
    · exact openCube_subset_extendedCube n (mem_openCube_iff.2 fun j ↦
        if hji : j = i then hji ▸ hopen else hother j hji)
    · exact boundarySet_subset_extendedCube n (mem_boundarySet_iff.2 ⟨i,
        mem_boundarySetAt_iff.2 ⟨(eq_or_lt_of_le hi0).elim (Or.inl ∘ Eq.symm) fun hi0_pos ↦
          Or.inr ((eq_or_lt_of_le hi1).resolve_right fun hi1_lt ↦ hopen ⟨hi0_pos, hi1_lt⟩),
          hother⟩⟩)
  have hcomp (t : ℕ) : IsCompact (explicitTruncationSet (n := n) r t) := by
    rw [explicitTruncationSet_def]; refine isCompact_iUnion fun i ↦ ?_
    change IsCompact (closedCube n ∩ {x | ∀ j : Fin n, j ≠ i → |x j - 1 / 2| ≤ r t})
    simp_rw [Set.ofPred_forall]
    exact (isCompact_closedCube n).inter_right (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le ((PiLp.continuous_apply 2 _ j).sub continuous_const).abs continuous_const)
  have hexh (C : Set (EuclideanSpace ℝ (Fin n))) (hC : IsCompact C) (hC_sub : C ⊆ extendedCube n) :
      ∃ q : ℕ, C ⊆ explicitTruncationSet r q := by
    obtain ⟨s, hs⟩ := hC.elim_finite_subcover U hU_open fun x hx ↦
      Set.mem_iUnion.2 (hU_cover x (hC_sub hx))
    refine ⟨s.sup id, fun x hx ↦ ?_⟩
    obtain ⟨q, hq_mem, hxq⟩ := Set.mem_iUnion₂.1 (hs hx)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU_mono (Finset.le_sup (f := id) hq_mem) hxq)
    exact mem_explicitTruncationSet_iff.2
      ⟨i, extendedCube_subset_closedCube n (hC_sub hx), fun j hji ↦ (hi j hji).le⟩
  refine ⟨⟨Set.Subset.antisymm (Set.iUnion_subset hsub) fun x hx ↦ ?_, hcomp,
    fun _ _ h12 _ hx ↦ let ⟨i, hcl, hb⟩ := mem_explicitTruncationSet_iff.1 hx
      mem_explicitTruncationSet_iff.2 ⟨i, hcl, fun j hji ↦ (hb j hji).trans (hmono.monotone h12)⟩⟩,
    hexh⟩
  obtain ⟨q, hq⟩ := hexh {x} isCompact_singleton (Set.singleton_subset_iff.2 hx)
  exact Set.mem_iUnion.2 ⟨q, hq (Set.mem_singleton x)⟩
end TruncationCovers

/-! ### Estimator with Resettings and Stochastic Approximation Correction Form -/

section ResettingDefs
variable {n : ℕ} {Ω : Type*} (K : ℕ → Set (EuclideanSpace ℝ (Fin n)))
  (P_reset P_init : EuclideanSpace ℝ (Fin n)) (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n)

/-- Recursive pair `(P_{\mathrm{pr}}(t), γ(t))` of the resetting online estimator and counter. -/
noncomputable def resettingPair : ℕ → Ω → EuclideanSpace ℝ (Fin n) × ℕ
  | 0, _ => (P_init, 0)
  | t + 1, ω =>
    let p := resettingPair t ω
    let y := p.1 + η t • stochasticUpdateField (R (t + 1) ω) p.1
    by classical exact if y ∈ K p.2 then (y, p.2) else (P_reset, p.2 + 1)
/-- Definitional unfolding lemma for `resettingPair`. -/
theorem resettingPair_def (t : ℕ) (ω : Ω) : resettingPair K P_reset P_init η R t ω = match t with
    | 0 => (P_init, 0)
    | m + 1 =>
      let p := resettingPair K P_reset P_init η R m ω
      let y := p.1 + η m • stochasticUpdateField (R (m + 1) ω) p.1
      by classical exact if y ∈ K p.2 then (y, p.2) else (P_reset, p.2 + 1) := by cases t <;> rfl
@[simp, grind =] theorem resettingPair_zero (ω : Ω) :
    resettingPair K P_reset P_init η R 0 ω = (P_init, 0) := by rfl
@[simp, grind =] theorem resettingPair_succ (t : ℕ) (ω : Ω) :
    resettingPair K P_reset P_init η R (t + 1) ω = (
      let p := resettingPair K P_reset P_init η R t ω
      let y := p.1 + η t • stochasticUpdateField (R (t + 1) ω) p.1
      by classical exact if y ∈ K p.2 then (y, p.2) else (P_reset, p.2 + 1)) := by rfl
/-- Resetting online estimator `P_{\mathrm{pr}}(t)` with expanding truncation cover `K`. -/
noncomputable def resettingEstimator (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (resettingPair K P_reset P_init η R t ω).1
/-- Definitional unfolding lemma for `resettingEstimator`. -/
theorem resettingEstimator_def (t : ℕ) (ω : Ω) :
    resettingEstimator K P_reset P_init η R t ω = (resettingPair K P_reset P_init η R t ω).1 := by
  rfl
/-- Cumulative truncation-set reset counter `γ(t)` associated with `resettingEstimator`. -/
noncomputable def resettingCounter (t : ℕ) (ω : Ω) : ℕ := (resettingPair K P_reset P_init η R t ω).2
/-- Definitional unfolding lemma for `resettingCounter`. -/
theorem resettingCounter_def (t : ℕ) (ω : Ω) :
    resettingCounter K P_reset P_init η R t ω = (resettingPair K P_reset P_init η R t ω).2 := by rfl
@[simp, grind =] theorem resettingEstimator_zero (ω : Ω) :
    resettingEstimator K P_reset P_init η R 0 ω = P_init := by rfl
@[simp, grind =] theorem resettingCounter_zero (ω : Ω) :
    resettingCounter K P_reset P_init η R 0 ω = 0 := by rfl
@[simp, grind =] theorem resettingEstimator_succ (t : ℕ) (ω : Ω) :
    resettingEstimator K P_reset P_init η R (t + 1) ω = (by
      classical
      exact if resettingEstimator K P_reset P_init η R t ω +
          η t • stochasticUpdateField (R (t + 1) ω) (resettingEstimator K P_reset P_init η R t ω) ∈
          K (resettingCounter K P_reset P_init η R t ω)
        then resettingEstimator K P_reset P_init η R t ω +
          η t • stochasticUpdateField (R (t + 1) ω) (resettingEstimator K P_reset P_init η R t ω)
        else P_reset) := by
  classical rw [resettingEstimator_def, resettingPair_succ]; dsimp only
  rw [← resettingEstimator_def, ← resettingCounter_def]; split_ifs <;> rfl
@[simp, grind =] theorem resettingCounter_succ (t : ℕ) (ω : Ω) :
    resettingCounter K P_reset P_init η R (t + 1) ω = resettingCounter K P_reset P_init η R t ω +
      (by
        classical
        exact if resettingEstimator K P_reset P_init η R t ω + η t •
            stochasticUpdateField (R (t + 1) ω) (resettingEstimator K P_reset P_init η R t ω) ∉
            K (resettingCounter K P_reset P_init η R t ω) then 1 else 0) := by
  classical rw [resettingCounter_def, resettingPair_succ]; dsimp only
  rw [← resettingEstimator_def, ← resettingCounter_def]; split_ifs <;> simp
/-- Reset correction vector `ρ(t + 1) = (1 / η_t) 1_{γ(t + 1) ≠ γ(t)} (P_reset - y)`. -/
noncomputable def resettingCorrection (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  if resettingCounter K P_reset P_init η R (t + 1) ω ≠
      resettingCounter K P_reset P_init η R t ω then
    (1 / η t) • (P_reset - (resettingEstimator K P_reset P_init η R t ω +
      η t • stochasticUpdateField (R (t + 1) ω) (resettingEstimator K P_reset P_init η R t ω)))
  else 0
/-- Definitional unfolding lemma for `resettingCorrection`. -/
theorem resettingCorrection_def (t : ℕ) (ω : Ω) : resettingCorrection K P_reset P_init η R t ω =
    if resettingCounter K P_reset P_init η R (t + 1) ω ≠
        resettingCounter K P_reset P_init η R t ω then
      (1 / η t) • (P_reset - (resettingEstimator K P_reset P_init η R t ω +
        η t • stochasticUpdateField (R (t + 1) ω) (resettingEstimator K P_reset P_init η R t ω)))
    else 0 := by rfl
end ResettingDefs

section ResettingBridge
variable {n : ℕ} {Ω : Type*}

section ResettingWithParam
variable (π : EuclideanSpace ℝ (Fin n)) (K : ℕ → Set (EuclideanSpace ℝ (Fin n)))
  (P_reset P_init : EuclideanSpace ℝ (Fin n))

/-- Martingale-difference noise `f̃(R(t + 1), P_{\mathrm{pr}}(t)) - f(P_{\mathrm{pr}}(t))` of
`resettingEstimator` (index `t` represents `M(t + 1)`). -/
noncomputable def resettingMartingaleDiff (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  stochasticUpdateField (R (t + 1) ω) (resettingEstimator K P_reset P_init η R t ω) -
    meanField π (resettingEstimator K P_reset P_init η R t ω)
/-- Definitional unfolding lemma for `resettingMartingaleDiff`. -/
theorem resettingMartingaleDiff_def (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    resettingMartingaleDiff π K P_reset P_init η R t ω =
      stochasticUpdateField (R (t + 1) ω) (resettingEstimator K P_reset P_init η R t ω) -
        meanField π (resettingEstimator K P_reset P_init η R t ω) := by rfl
/-- Stochastic-approximation decomposition with reset correction when `η t ≠ 0`. -/
theorem resettingEstimator_eq_sa_correction {η : ℕ → ℝ} {t : ℕ} (hη : η t ≠ 0)
    (R : ℕ → Ω → Verdict n) (ω : Ω) :
    resettingEstimator K P_reset P_init η R (t + 1) ω =
      resettingEstimator K P_reset P_init η R t ω +
        η t • (meanField π (resettingEstimator K P_reset P_init η R t ω) +
          resettingMartingaleDiff π K P_reset P_init η R t ω +
          resettingCorrection K P_reset P_init η R t ω) := by
  classical rw [resettingMartingaleDiff_def, add_sub_cancel, resettingCorrection_def,
    resettingEstimator_succ, resettingCounter_succ]
  split_ifs with hy hcnt hcnt
  · simp at hcnt
  · simp
  · rw [smul_add, ← add_assoc, smul_smul, mul_one_div_cancel hη, one_smul, add_sub_cancel]
  · simp at hcnt
end ResettingWithParam

private lemma abs_stochasticUpdateField_sub_meanField_le_two {π x : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ closedCube n) (hx : x ∈ extendedCube n) (r : Verdict n) (i : Fin n) :
    |(stochasticUpdateField r x - meanField π x) i| ≤ 2 := by
  rw [PiLp.sub_apply]; exact (abs_sub _ _).trans (by
    linarith [abs_stochasticUpdateField_le_one (r := r) hx i, abs_meanField_le_one hπ hx i])
private lemma norm_sq_stochasticUpdateField_sub_meanField_le {π x : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ closedCube n) (hx : x ∈ extendedCube n) (r : Verdict n) :
    ‖stochasticUpdateField r x - meanField π x‖ ^ 2 ≤ 4 * (n : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact (Finset.sum_le_sum (g := fun _ ↦ (4 : ℝ)) fun i _ ↦ by
    rw [Real.norm_eq_abs]; nlinarith [abs_stochasticUpdateField_sub_meanField_le_two hπ hx r i,
      abs_nonneg ((stochasticUpdateField r x - meanField π x) i)]).trans_eq (by simp [mul_comm])
private lemma norm_stochasticUpdateField_sub_meanField_le {π x : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ closedCube n) (hx : x ∈ extendedCube n) (r : Verdict n) :
    ‖stochasticUpdateField r x - meanField π x‖ ≤ 2 * Real.sqrt n := by
  have hsq : ‖stochasticUpdateField r x - meanField π x‖ ^ 2 ≤ (2 * Real.sqrt n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact norm_sq_stochasticUpdateField_sub_meanField_le hπ hx r
  nlinarith [norm_nonneg (stochasticUpdateField r x - meanField π x), Real.sqrt_nonneg n]

section ImplicitTruncation
variable {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} {P_reset P_init : EuclideanSpace ℝ (Fin n)}

/-- Every iterate `resettingEstimator ... t ω` lies in `K (resettingCounter ... t ω)` when
`Monotone K` and `P_init, P_reset ∈ K 0`. -/
theorem resettingEstimator_mem_active (hmono : Monotone K) (hinit : P_init ∈ K 0)
    (hreset : P_reset ∈ K 0) (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    resettingEstimator K P_reset P_init η R t ω ∈
      K (resettingCounter K P_reset P_init η R t ω) := by
  classical cases t with
  | zero => simpa using hinit
  | succ _ =>
    rw [resettingEstimator_succ, resettingCounter_succ]
    split_ifs with hy; · simpa using hy
    exact hmono (Nat.zero_le _) hreset

/-- Every iterate `resettingEstimator ... t ω` lies in `extendedCube n` when
`∀ q, K q ⊆ extendedCube n`, `Monotone K`, and `P_init, P_reset ∈ K 0`. -/
theorem resettingEstimator_mem_extendedCube (hK : ∀ q : ℕ, K q ⊆ extendedCube n)
    (hmono : Monotone K) (hinit : P_init ∈ K 0) (hreset : P_reset ∈ K 0) (η : ℕ → ℝ)
    (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    resettingEstimator K P_reset P_init η R t ω ∈ extendedCube n :=
  hK _ (resettingEstimator_mem_active hmono hinit hreset η R t ω)

/-- When `Monotone K`, `P_reset ∈ K 0`, and `η t ≠ 0`, `resettingCorrection ... t ω = 0` iff no
reset occurs at step `t`. -/
theorem resettingCorrection_eq_zero_iff (hmono : Monotone K) (hreset : P_reset ∈ K 0)
    {η : ℕ → ℝ} {t : ℕ} (hη : η t ≠ 0) (R : ℕ → Ω → Verdict n) (ω : Ω) :
    resettingCorrection K P_reset P_init η R t ω = 0 ↔
      resettingCounter K P_reset P_init η R (t + 1) ω =
        resettingCounter K P_reset P_init η R t ω := by
  classical refine ⟨fun hzero ↦ ?_, fun h ↦ by
    rw [resettingCorrection_def, ite_eq_right_iff.2 fun hne ↦ absurd h hne]⟩
  by_contra hne
  rw [resettingCorrection_def, ite_eq_left_iff.2 fun hnot ↦ absurd hne hnot, smul_eq_zero] at hzero
  have hy : resettingEstimator K P_reset P_init η R t ω +
      η t • stochasticUpdateField (R (t + 1) ω) (resettingEstimator K P_reset P_init η R t ω) ∈
      K (resettingCounter K P_reset P_init η R t ω) :=
    (sub_eq_zero.1 (hzero.resolve_left (one_div_ne_zero hη))) ▸ hmono (Nat.zero_le _) hreset
  apply hne; rw [resettingCounter_succ]; simp [hy]

private lemma resettingPair_eq_expandingTruncationPair (π : EuclideanSpace ℝ (Fin n))
    (hK : ∀ q : ℕ, K q ⊆ extendedCube n) (hmono : Monotone K) (hinit : P_init ∈ K 0)
    (hreset : P_reset ∈ K 0) (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    resettingPair K P_reset P_init η R t ω =
      ProbabilityTheory.expandingTruncationPair K P_reset (smoothMeanField π) η
        (fun k ↦ resettingMartingaleDiff π K P_reset P_init η R k ω) P_init t := by
  classical induction t with
  | zero => simp
  | succ m ih =>
    rw [resettingPair_succ, ProbabilityTheory.expandingTruncationPair_succ]; dsimp only
    rw [← ih, ← resettingEstimator_def,
      ← meanField_eq_smooth π (resettingEstimator_mem_extendedCube hK hmono hinit hreset η R m ω),
      resettingMartingaleDiff_def, add_sub_cancel]

/-- Pathwise identification of `resettingEstimator` with `expandingTruncationIter`. -/
theorem resettingEstimator_eq_expandingTruncationIter (π : EuclideanSpace ℝ (Fin n))
    (hK : ∀ q : ℕ, K q ⊆ extendedCube n) (hmono : Monotone K) (hinit : P_init ∈ K 0)
    (hreset : P_reset ∈ K 0) (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    resettingEstimator K P_reset P_init η R t ω =
      ProbabilityTheory.expandingTruncationIter K P_reset (smoothMeanField π) η
        (fun k ↦ resettingMartingaleDiff π K P_reset P_init η R k ω) P_init t :=
  congrArg Prod.fst (resettingPair_eq_expandingTruncationPair π hK hmono hinit hreset η R t ω)
/-- Pathwise identification of `resettingCounter` with `expandingTruncationIndex`. -/
theorem resettingCounter_eq_expandingTruncationIndex (π : EuclideanSpace ℝ (Fin n))
    (hK : ∀ q : ℕ, K q ⊆ extendedCube n) (hmono : Monotone K) (hinit : P_init ∈ K 0)
    (hreset : P_reset ∈ K 0) (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    resettingCounter K P_reset P_init η R t ω =
      ProbabilityTheory.expandingTruncationIndex K P_reset (smoothMeanField π) η
        (fun k ↦ resettingMartingaleDiff π K P_reset P_init η R k ω) P_init t :=
  congrArg Prod.snd (resettingPair_eq_expandingTruncationPair π hK hmono hinit hreset η R t ω)

/-- Coordinate bound `|resettingMartingaleDiff ... t ω i| ≤ 2`. -/
theorem abs_resettingMartingaleDiff_le_two {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ closedCube n)
    (hK : ∀ q : ℕ, K q ⊆ extendedCube n) (hmono : Monotone K) (hinit : P_init ∈ K 0)
    (hreset : P_reset ∈ K 0) (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) (i : Fin n) :
    |resettingMartingaleDiff π K P_reset P_init η R t ω i| ≤ 2 :=
  abs_stochasticUpdateField_sub_meanField_le_two hπ
    (resettingEstimator_mem_extendedCube hK hmono hinit hreset η R t ω) (R (t + 1) ω) i
/-- Euclidean squared-norm bound `‖resettingMartingaleDiff ... t ω‖ ^ 2 ≤ 4 * n`. -/
theorem norm_sq_resettingMartingaleDiff_le {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ closedCube n)
    (hK : ∀ q : ℕ, K q ⊆ extendedCube n) (hmono : Monotone K) (hinit : P_init ∈ K 0)
    (hreset : P_reset ∈ K 0) (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    ‖resettingMartingaleDiff π K P_reset P_init η R t ω‖ ^ 2 ≤ 4 * (n : ℝ) :=
  norm_sq_stochasticUpdateField_sub_meanField_le hπ
    (resettingEstimator_mem_extendedCube hK hmono hinit hreset η R t ω) (R (t + 1) ω)
/-- Euclidean norm bound `‖resettingMartingaleDiff ... t ω‖ ≤ 2 * √n`. -/
theorem norm_resettingMartingaleDiff_le {π : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ closedCube n)
    (hK : ∀ q : ℕ, K q ⊆ extendedCube n) (hmono : Monotone K) (hinit : P_init ∈ K 0)
    (hreset : P_reset ∈ K 0) (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    ‖resettingMartingaleDiff π K P_reset P_init η R t ω‖ ≤ 2 * Real.sqrt n :=
  norm_stochasticUpdateField_sub_meanField_le hπ
    (resettingEstimator_mem_extendedCube hK hmono hinit hreset η R t ω) (R (t + 1) ω)
end ImplicitTruncation
end ResettingBridge

/-! ### Martingale-Difference Structure, Norm Bounds, and Noise-Series Convergence -/

section OnlineSA
variable {n : ℕ} {Ω : Type*} (π P₀ : EuclideanSpace ℝ (Fin n))
  (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω)

/-- Martingale-difference noise `M(t + 1) = f̃(R(t + 1), P(t)) - f(P(t))` of `onlineEstimator`. -/
noncomputable def onlineMartingaleDiff : EuclideanSpace ℝ (Fin n) :=
  stochasticUpdateField (R (t + 1) ω) (onlineEstimator P₀ η R t ω) -
    meanField π (onlineEstimator P₀ η R t ω)
/-- Definitional unfolding lemma for `onlineMartingaleDiff`. -/
theorem onlineMartingaleDiff_def : onlineMartingaleDiff π P₀ η R t ω =
    stochasticUpdateField (R (t + 1) ω) (onlineEstimator P₀ η R t ω) -
      meanField π (onlineEstimator P₀ η R t ω) := by rfl
/-- Stochastic-approximation decomposition `P(t + 1) = P(t) + η_t • (f(P(t)) + M(t + 1))`. -/
theorem onlineEstimator_eq_sa : onlineEstimator P₀ η R (t + 1) ω = onlineEstimator P₀ η R t ω +
    η t • (meanField π (onlineEstimator P₀ η R t ω) + onlineMartingaleDiff π P₀ η R t ω) := by
  rw [onlineEstimator_succ, onlineMartingaleDiff_def, add_sub_cancel]
end OnlineSA

section OnlineNormsAndEvent
variable {n : ℕ} {Ω : Type*}

/-- Coordinate bound `|onlineMartingaleDiff ... t ω i| ≤ 2`. -/
theorem abs_onlineMartingaleDiff_le_two {π P₀ : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ closedCube n)
    (hP₀ : P₀ ∈ openCube n) {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k ∧ η k ≤ 1) (R : ℕ → Ω → Verdict n)
    (t : ℕ) (ω : Ω) (i : Fin n) : |onlineMartingaleDiff π P₀ η R t ω i| ≤ 2 :=
  abs_stochasticUpdateField_sub_meanField_le_two hπ
    (openCube_subset_extendedCube n (onlineEstimator_mem_openCube hP₀ hη R t ω)) (R (t + 1) ω) i
/-- Euclidean squared-norm bound `‖onlineMartingaleDiff ... t ω‖ ^ 2 ≤ 4 * n`. -/
theorem norm_sq_onlineMartingaleDiff_le {π P₀ : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ closedCube n)
    (hP₀ : P₀ ∈ openCube n) {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k ∧ η k ≤ 1) (R : ℕ → Ω → Verdict n)
    (t : ℕ) (ω : Ω) : ‖onlineMartingaleDiff π P₀ η R t ω‖ ^ 2 ≤ 4 * (n : ℝ) :=
  norm_sq_stochasticUpdateField_sub_meanField_le hπ
    (openCube_subset_extendedCube n (onlineEstimator_mem_openCube hP₀ hη R t ω)) (R (t + 1) ω)
/-- Euclidean norm bound `‖onlineMartingaleDiff ... t ω‖ ≤ 2 * √n`. -/
theorem norm_onlineMartingaleDiff_le {π P₀ : EuclideanSpace ℝ (Fin n)} (hπ : π ∈ closedCube n)
    (hP₀ : P₀ ∈ openCube n) {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k ∧ η k ≤ 1) (R : ℕ → Ω → Verdict n)
    (t : ℕ) (ω : Ω) : ‖onlineMartingaleDiff π P₀ η R t ω‖ ≤ 2 * Real.sqrt n :=
  norm_stochasticUpdateField_sub_meanField_le hπ
    (openCube_subset_extendedCube n (onlineEstimator_mem_openCube hP₀ hη R t ω)) (R (t + 1) ω)

/-- Sample-path event `Ω_{\mathrm{conv}}` where `∑ η_t • resettingMartingaleDiff ... t ω`
converges. -/
def convergenceEvent (π : EuclideanSpace ℝ (Fin n)) (K : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (P_reset P_init : EuclideanSpace ℝ (Fin n)) (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) : Set Ω :=
  {ω : Ω | ∃ L : EuclideanSpace ℝ (Fin n),
    Tendsto (fun N ↦ ∑ t ∈ Finset.range N, η t • resettingMartingaleDiff π K P_reset P_init η R t ω)
      atTop (𝓝 L)}
/-- Definitional unfolding lemma for `convergenceEvent`. -/
theorem convergenceEvent_def (π : EuclideanSpace ℝ (Fin n))
    (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) (P_reset P_init : EuclideanSpace ℝ (Fin n))
    (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) : convergenceEvent π K P_reset P_init η R =
      {ω : Ω | ∃ L : EuclideanSpace ℝ (Fin n), Tendsto
        (fun N ↦ ∑ t ∈ Finset.range N, η t • resettingMartingaleDiff π K P_reset P_init η R t ω)
        atTop (𝓝 L)} := by rfl
@[simp, grind =] theorem mem_convergenceEvent_iff {π : EuclideanSpace ℝ (Fin n)}
    {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} {P_reset P_init : EuclideanSpace ℝ (Fin n)}
    {η : ℕ → ℝ} {R : ℕ → Ω → Verdict n} {ω : Ω} :
    ω ∈ convergenceEvent π K P_reset P_init η R ↔ ∃ L : EuclideanSpace ℝ (Fin n), Tendsto
      (fun N ↦ ∑ t ∈ Finset.range N, η t • resettingMartingaleDiff π K P_reset P_init η R t ω)
      atTop (𝓝 L) := by rfl
end OnlineNormsAndEvent

private def verdictHistory {Ω : Type*} {n : ℕ} (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    Fin t → Verdict n := fun j ↦ R (j.val + 1) ω
/-- Natural discrete filtration `ℱ_t = σ(R(1), ..., R(t))` generated by verdicts up to step `t`. -/
def verdictFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} (R : ℕ → Ω → Verdict n)
    (hR : ∀ k, Measurable (R k)) : Filtration ℕ mΩ where
  seq t := ⨆ k ∈ Set.Icc 1 t, MeasurableSpace.comap (R k) inferInstance
  mono' _ _ hst := biSup_mono fun _ hk ↦ ⟨hk.1, hk.2.trans hst⟩
  le' _ := iSup₂_le fun k _ ↦ (hR k).comap_le
/-- Definitional characterization of `verdictFiltration` at step `t`. -/
theorem verdictFiltration_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (R : ℕ → Ω → Verdict n)
    (hR : ∀ k, Measurable (R k)) (t : ℕ) : verdictFiltration R hR t =
      ⨆ k ∈ Set.Icc 1 t, MeasurableSpace.comap (R k) inferInstance := by rfl
@[simp, grind =] theorem verdictFiltration_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : ℕ → Ω → Verdict n) (hR : ∀ k, Measurable (R k)) : verdictFiltration R hR 0 = ⊥ := by
  simp [verdictFiltration_apply]
private lemma measurable_verdictHistory {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : ℕ → Ω → Verdict n) (hR : ∀ k, Measurable (R k)) (t : ℕ) :
    Measurable[verdictFiltration R hR t] (verdictHistory R t) :=
  @Measurable.of_eval Ω (Fin t) (fun _ ↦ Verdict n) (verdictFiltration R hR t) _ _ fun j ↦
    (comap_measurable (R (j.val + 1))).mono
      (le_iSup₂ (f := fun k (_ : k ∈ Set.Icc 1 t) ↦ MeasurableSpace.comap (R k) inferInstance)
        (j.val + 1) ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt j.isLt⟩) le_rfl
private lemma stronglyMeasurable_of_finite_dom {α E : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [NormedAddCommGroup E] (g : α → E) : StronglyMeasurable g := by
  classical cases nonempty_fintype α
  convert Finset.stronglyMeasurable_sum Finset.univ fun x _ ↦
    (stronglyMeasurable_const (b := g x)).indicator (measurableSet_singleton x) using 1
  ext a; rw [Finset.sum_apply, Finset.sum_eq_single a] <;> simp +contextual [eq_comm]
private lemma memLp_two_comp_finite {Ω α E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [NormedAddCommGroup E] (g : α → E) {Z : Ω → α} (hZ : Measurable Z) :
    MemLp (fun ω ↦ g (Z ω)) 2 μ :=
  let ⟨C, hC⟩ := (Set.finite_range fun a ↦ ‖g a‖).bddAbove
  MemLp.of_bound ((stronglyMeasurable_of_finite_dom g).comp_measurable hZ).aestronglyMeasurable
    C (ae_of_all _ fun ω ↦ hC ⟨Z ω, rfl⟩)
private noncomputable def onlineDet {n : ℕ} (P₀ : EuclideanSpace ℝ (Fin n)) (η : ℕ → ℝ) :
    (t : ℕ) → (Fin t → Verdict n) → EuclideanSpace ℝ (Fin n)
  | 0, _ => P₀
  | t + 1, hist => let x := onlineDet P₀ η t (fun j : Fin t ↦ hist j.castSucc)
    x + η t • stochasticUpdateField (hist (Fin.last t)) x
private lemma onlineEstimator_eq_onlineDet {n : ℕ} {Ω : Type*} (P₀ : EuclideanSpace ℝ (Fin n))
    (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    onlineEstimator P₀ η R t ω = onlineDet P₀ η t (verdictHistory R t ω) := by
  induction t with
  | zero => exact onlineEstimator_zero P₀ η R ω
  | succ _ ih => rw [onlineEstimator_succ, ih]; rfl
private noncomputable def resettingPairDet {n : ℕ} (K : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (P_reset P_init : EuclideanSpace ℝ (Fin n)) (η : ℕ → ℝ) :
    (t : ℕ) → (Fin t → Verdict n) → EuclideanSpace ℝ (Fin n) × ℕ
  | 0, _ => (P_init, 0)
  | t + 1, hist =>
    let p := resettingPairDet K P_reset P_init η t (fun j : Fin t ↦ hist j.castSucc)
    let y := p.1 + η t • stochasticUpdateField (hist (Fin.last t)) p.1
    by classical exact if y ∈ K p.2 then (y, p.2) else (P_reset, p.2 + 1)
private lemma resettingPair_eq_resettingPairDet {n : ℕ} {Ω : Type*}
    (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) (P_reset P_init : EuclideanSpace ℝ (Fin n))
    (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    resettingPair K P_reset P_init η R t ω =
      resettingPairDet K P_reset P_init η t (verdictHistory R t ω) := by
  induction t with
  | zero => exact resettingPair_zero K P_reset P_init η R ω
  | succ _ ih => rw [resettingPair_succ, ih]; rfl
private lemma isMartingaleDifference_update_diff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {π : EuclideanSpace ℝ (Fin n)} {S : ℕ → Ω → Bool}
    {R : ℕ → Ω → Verdict n} (h : IsBSCFactCheckingProcess μ π S R)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (g : (t : ℕ) → (Fin t → Verdict n) → EuclideanSpace ℝ (Fin n))
    (hX : ∀ t ω, X t ω = g t (verdictHistory R t ω)) :
    IsMartingaleDifference (fun t ω ↦ stochasticUpdateField (R (t + 1) ω) (X t ω) -
      meanField π (X t ω)) (verdictFiltration R h.measurable_verdict) μ := by
  let ℱ := verdictFiltration R h.measurable_verdict
  let G (t : ℕ) (hist : Fin (t + 1) → Verdict n) : EuclideanSpace ℝ (Fin n) :=
    let x := g t (fun i : Fin t ↦ hist i.castSucc)
    stochasticUpdateField (hist (Fin.last t)) x - meanField π x
  have hG (t : ℕ) : (fun ω ↦ stochasticUpdateField (R (t + 1) ω) (X t ω) - meanField π (X t ω)) =
      fun ω ↦ G t (verdictHistory R (t + 1) ω) := funext fun ω ↦ by rw [hX t ω]; rfl
  rw [MeasureTheory.isMartingaleDifference_iff]
  refine ⟨fun t ↦ hG t ▸ (stronglyMeasurable_of_finite_dom (G t)).comp_measurable
    (measurable_verdictHistory R h.measurable_verdict (t + 1)), fun t ↦ hG t ▸
      (memLp_two_comp_finite (G t) ((measurable_verdictHistory R h.measurable_verdict (t + 1)).mono
        (ℱ.le (t + 1)) le_rfl)).integrable one_le_two, fun t ↦ ?_⟩
  let F (r : Verdict n) (hist : Fin t → Verdict n) : EuclideanSpace ℝ (Fin n) :=
    stochasticUpdateField r (g t hist) - meanField π (g t hist)
  have hind : Indep (MeasurableSpace.comap (R (t + 1)) inferInstance) (ℱ t) μ :=
    indep_of_indep_of_le_right (h.indep_verdict_past t)
      (iSup₂_le fun k hk ↦ le_iSup₂_of_le k hk.2 le_rfl)
  rw [show (fun ω ↦ stochasticUpdateField (R (t + 1) ω) (X t ω) - meanField π (X t ω)) =
    fun ω ↦ F (R (t + 1) ω) (verdictHistory R t ω) from funext fun ω ↦ by simp [F, hX t ω]]
  filter_upwards [h.condExp_eval_comp (t + 1) (ℱ.le t) hind F
    (measurable_verdictHistory R h.measurable_verdict t) (fun r ↦ stronglyMeasurable_of_finite_dom
      (F r)) (fun r ↦ (memLp_two_comp_finite (F r) ((measurable_verdictHistory R
        h.measurable_verdict t).mono (ℱ.le t) le_rfl)).integrable one_le_two)] with ω hω
  refine hω.trans ?_; dsimp only [F]
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_outputProb_eq_one, one_smul,
    ← meanField_def, sub_self]; rfl

section OnlineFiltration
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
  (π P₀ : EuclideanSpace ℝ (Fin n)) (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (hR : ∀ k, Measurable (R k))
private lemma comap_verdictHistory_comp_le {k t : ℕ} (hkt : k ≤ t)
    (g : (Fin k → Verdict n) → EuclideanSpace ℝ (Fin n)) :
    MeasurableSpace.comap (fun ω ↦ g (verdictHistory R k ω)) (borel _) ≤
      verdictFiltration R hR t := by
  let : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
  exact (((stronglyMeasurable_of_finite_dom g).comp_measurable
    (measurable_verdictHistory R hR k)).mono
    ((verdictFiltration R hR).mono hkt)).measurable.comap_le
private lemma onlineEstimatorFiltration_seq_le_verdict (t : ℕ) :
    (⨆ k ≤ t, MeasurableSpace.comap (onlineEstimator P₀ η R k) (borel _)) ⊔
      (⨆ j < t, MeasurableSpace.comap (onlineMartingaleDiff π P₀ η R j) (borel _)) ≤
      verdictFiltration R hR t := by
  refine sup_le (iSup₂_le fun k hkt ↦ ?_) (iSup₂_le fun j hjt ↦ ?_)
  · rw [show onlineEstimator P₀ η R k = fun ω ↦ onlineDet P₀ η k (verdictHistory R k ω) from
      funext (onlineEstimator_eq_onlineDet P₀ η R k)]
    exact comap_verdictHistory_comp_le R hR hkt _
  · let d (hist : Fin (j + 1) → Verdict n) : EuclideanSpace ℝ (Fin n) :=
      let x := onlineDet P₀ η j (fun i : Fin j ↦ hist i.castSucc)
      stochasticUpdateField (hist (Fin.last j)) x - meanField π x
    rw [show onlineMartingaleDiff π P₀ η R j = fun ω ↦ d (verdictHistory R (j + 1) ω) from
      funext fun ω ↦ by rw [onlineMartingaleDiff_def, onlineEstimator_eq_onlineDet]; rfl]
    exact comap_verdictHistory_comp_le R hR (Nat.succ_le_of_lt hjt) d
/-- Filtration `σ(P(k) : k ≤ t; M(j + 1) : j < t)` of `onlineEstimator` iterates and noises. -/
noncomputable def onlineEstimatorFiltration : Filtration ℕ mΩ where
  seq t := (⨆ k ≤ t, MeasurableSpace.comap (onlineEstimator P₀ η R k) (borel _)) ⊔
    (⨆ j < t, MeasurableSpace.comap (onlineMartingaleDiff π P₀ η R j) (borel _))
  mono' _ _ hst := sup_le_sup (biSup_mono fun _ hk ↦ hk.trans hst)
    (biSup_mono fun _ hj ↦ lt_of_lt_of_le hj hst)
  le' t := (onlineEstimatorFiltration_seq_le_verdict π P₀ η R hR t).trans
    ((verdictFiltration R hR).le t)
/-- Definitional characterization of `onlineEstimatorFiltration` at step `t`. -/
theorem onlineEstimatorFiltration_apply (t : ℕ) : onlineEstimatorFiltration π P₀ η R hR t =
    (⨆ k ≤ t, MeasurableSpace.comap (onlineEstimator P₀ η R k) (borel _)) ⊔
      (⨆ j < t, MeasurableSpace.comap (onlineMartingaleDiff π P₀ η R j) (borel _)) := by rfl
/-- At every step `t`, `onlineEstimatorFiltration` is a sub-filtration of `verdictFiltration`. -/
theorem onlineEstimatorFiltration_le_verdictFiltration (t : ℕ) :
    onlineEstimatorFiltration π P₀ η R hR t ≤ verdictFiltration R hR t :=
  onlineEstimatorFiltration_seq_le_verdict π P₀ η R hR t
end OnlineFiltration

section MartingaleAndConvergence
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
  {π : EuclideanSpace ℝ (Fin n)} {S : ℕ → Ω → Bool} {R : ℕ → Ω → Verdict n}
/-- `onlineMartingaleDiff π P₀ η R` is a martingale-difference sequence wrt `verdictFiltration`. -/
theorem isMartingaleDifference_onlineMartingaleDiff (h : IsBSCFactCheckingProcess μ π S R)
    (P₀ : EuclideanSpace ℝ (Fin n)) (η : ℕ → ℝ) :
    IsMartingaleDifference (onlineMartingaleDiff π P₀ η R)
      (verdictFiltration R h.measurable_verdict) μ :=
  isMartingaleDifference_update_diff h (onlineDet P₀ η) (onlineEstimator_eq_onlineDet P₀ η R)
/-- Zero conditional expectation of `onlineMartingaleDiff ... t` given `verdictFiltration ... t`. -/
theorem condExp_onlineMartingaleDiff_verdictFiltration (h : IsBSCFactCheckingProcess μ π S R)
    (P₀ : EuclideanSpace ℝ (Fin n)) (η : ℕ → ℝ) (t : ℕ) :
    μ[onlineMartingaleDiff π P₀ η R t | verdictFiltration R h.measurable_verdict t] =ᵐ[μ] 0 :=
  (isMartingaleDifference_onlineMartingaleDiff h P₀ η).condExp_ae_eq_zero t
/-- Zero conditional expectation of `onlineMartingaleDiff ... t` given
`onlineEstimatorFiltration ... t`. -/
theorem condExp_onlineMartingaleDiff_onlineEstimatorFiltration
    (h : IsBSCFactCheckingProcess μ π S R) (P₀ : EuclideanSpace ℝ (Fin n)) (η : ℕ → ℝ) (t : ℕ) :
    μ[onlineMartingaleDiff π P₀ η R t |
      onlineEstimatorFiltration π P₀ η R h.measurable_verdict t] =ᵐ[μ] 0 :=
  (condExp_condExp_of_le (onlineEstimatorFiltration_le_verdictFiltration π P₀ η R
    h.measurable_verdict t) ((verdictFiltration R h.measurable_verdict).le t)
    (f := onlineMartingaleDiff π P₀ η R t) (μ := μ)).symm.trans ((condExp_congr_ae
      (condExp_onlineMartingaleDiff_verdictFiltration h P₀ η t)).trans (by rw [condExp_zero]))
/-- `resettingMartingaleDiff` is a martingale-difference sequence wrt `verdictFiltration`, requiring
no measurability assumptions on `K`. -/
theorem isMartingaleDifference_resettingMartingaleDiff (h : IsBSCFactCheckingProcess μ π S R)
    (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) (P_reset P_init : EuclideanSpace ℝ (Fin n))
    (η : ℕ → ℝ) : IsMartingaleDifference (resettingMartingaleDiff π K P_reset P_init η R)
      (verdictFiltration R h.measurable_verdict) μ :=
  isMartingaleDifference_update_diff h (fun t hist ↦ (resettingPairDet K P_reset P_init η t hist).1)
    (fun t ω ↦ congrArg Prod.fst (resettingPair_eq_resettingPairDet K P_reset P_init η R t ω))
private lemma ae_tendsto_weighted_bdd_martingaleDiff {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {d : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hd : IsMartingaleDifference d ℱ μ) {B : ℝ}
    (hbdd : ∀ t ω, ‖d t ω‖ ≤ B) {η : ℕ → ℝ} (hη_sq : Summable (fun t ↦ (η t) ^ 2)) :
    ∀ᵐ ω ∂μ, ∃ L : EuclideanSpace ℝ (Fin n),
      Tendsto (fun N ↦ ∑ t ∈ Finset.range N, η t • d t ω) atTop (𝓝 L) := by
  have hw_L2 (t : ℕ) : MemLp (fun ω ↦ η t • d t ω) 2 μ := MemLp.of_bound
    (((hd.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))).const_smul (η t)).aestronglyMeasurable
    (|η t| * B) (ae_of_all _ fun ω ↦ by rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hbdd t ω)
  have hsum : Summable (fun t ↦ ∫ ω, (η t) ^ 2 * ‖d t ω‖ ^ 2 ∂μ) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun t ↦ (integral_mono (g := fun _ ↦ (η t) ^ 2 * B ^ 2) (by
        rw [show (fun ω ↦ (η t) ^ 2 * ‖d t ω‖ ^ 2) = fun ω ↦ ‖η t • d t ω‖ ^ 2 by
          ext ω; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]
        exact (hw_L2 t).integrable_norm_pow (by norm_num)) (integrable_const _) fun ω ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbdd t ω) 2)
          (sq_nonneg _)).trans_eq (by simp)) (hη_sq.mul_right (B ^ 2))
  obtain ⟨S_lim, _, _, hae⟩ := hd.exists_memLp_two_and_ae_tendsto_weightedNoiseSum
    (w := fun t _ ↦ η t) (fun _ ↦ stronglyMeasurable_const) hw_L2 hsum
  filter_upwards [hae] with ω hω
  exact ⟨S_lim ω, hω.congr fun N ↦ MeasureTheory.weightedNoiseSum_def _ _ N ω⟩
/-- Almost-sure membership in `convergenceEvent` for square-summable `η`. -/
theorem ae_mem_convergenceEvent (h : IsBSCFactCheckingProcess μ π S R)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} {P_reset P_init : EuclideanSpace ℝ (Fin n)}
    (hK : IsWeakTruncationCover K) (hinit : P_init ∈ K 0) (hreset : P_reset ∈ K 0)
    {η : ℕ → ℝ} (hη_sq : Summable (fun t ↦ (η t) ^ 2)) :
    ∀ᵐ ω ∂μ, ω ∈ convergenceEvent π K P_reset P_init η R :=
  ae_tendsto_weighted_bdd_martingaleDiff
    (isMartingaleDifference_resettingMartingaleDiff h K P_reset P_init η)
    (norm_resettingMartingaleDiff_le (openCube_subset_closedCube n h.param_mem_openCube)
      hK.subset_extendedCube hK.2.2 hinit hreset η R) hη_sq
/-- Full probability `μ (convergenceEvent π K P_reset P_init η R) = 1` for square-summable `η`. -/
theorem measure_convergenceEvent_eq_one (h : IsBSCFactCheckingProcess μ π S R)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} {P_reset P_init : EuclideanSpace ℝ (Fin n)}
    (hK : IsWeakTruncationCover K) (hinit : P_init ∈ K 0) (hreset : P_reset ∈ K 0)
    {η : ℕ → ℝ} (hη_sq : Summable (fun t ↦ (η t) ^ 2)) :
    μ (convergenceEvent π K P_reset P_init η R) = 1 := by
  let E := convergenceEvent π K P_reset P_init η R
  have h0 : μ Eᶜ = 0 := ae_iff.1 (ae_mem_convergenceEvent h hK hinit hreset hη_sq)
  refine le_antisymm prob_le_one ((?_ : (1 : ℝ≥0∞) ≤ μ E + μ Eᶜ).trans_eq (by rw [h0, add_zero]))
  rw [← measure_univ (μ := μ), ← Set.union_compl_self E]; exact measure_union_le E Eᶜ
/-- Almost-sure convergence of `∑_{t=0}^{N-1} η_t • onlineMartingaleDiff π P₀ η R t ω` when
`P₀ ∈ openCube n`, `0 ≤ η t ≤ 1`, and `Summable (fun t ↦ (η t) ^ 2)`. -/
theorem ae_exists_tendsto_sum_onlineMartingaleDiff {P₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsBSCFactCheckingProcess μ π S R) (hP₀ : P₀ ∈ openCube n)
    {η : ℕ → ℝ} (hη_bdd : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hη_sq : Summable (fun t ↦ (η t) ^ 2)) :
    ∀ᵐ ω ∂μ, ∃ L : EuclideanSpace ℝ (Fin n),
      Tendsto (fun N ↦ ∑ t ∈ Finset.range N, η t • onlineMartingaleDiff π P₀ η R t ω)
        atTop (𝓝 L) :=
  ae_tendsto_weighted_bdd_martingaleDiff (isMartingaleDifference_onlineMartingaleDiff h P₀ η)
    (norm_onlineMartingaleDiff_le (openCube_subset_closedCube n h.param_mem_openCube) hP₀ hη_bdd R)
    hη_sq
end MartingaleAndConvergence

/-! ### Counterexample to Finite Resetting Without Compact Exhaustion -/

/-- Singly-extreme boundary anchor `(0, 1 / 2, 1 / 2) ∈ boundarySetAt 3 0 ⊆ extendedCube 3`. -/
noncomputable def puncturedAnchor : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, (1 / 2 : ℝ), 1 / 2]
/-- Strictly increasing radius sequence `r_q = 1 / 2 - 1 / (q + 3) → 1 / 2`. -/
noncomputable def puncturedRadiusSeq (q : ℕ) : ℝ := 1 / 2 - 1 / ((q : ℝ) + 3)
/-- Weak truncation cover on `extendedCube 3` failing compact exhaustion at `puncturedAnchor`. -/
noncomputable def puncturedTruncationSet (q : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {puncturedAnchor} ∪
    (explicitTruncationSet puncturedRadiusSeq q ∩ {x | 1 / ((q : ℝ) + 1) ≤ ‖x - puncturedAnchor‖})
/-- Scaled harmonic step-size sequence `η_t = 1 / (2 (t + 1))`. -/
noncomputable def puncturedStepSize (t : ℕ) : ℝ := 1 / (2 * ((t : ℝ) + 1))
/-- Interior three-agent BSC crossover parameter `(1 / 4, 1 / 4, 1 / 4) ∈ openCube 3`. -/
noncomputable def puncturedTrueParam : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4]
/-- `puncturedAnchor` lies in `boundarySetAt 3 0`. -/
theorem puncturedAnchor_mem_boundarySetAt : puncturedAnchor ∈ boundarySetAt 3 0 := by
  refine mem_boundarySetAt_iff.2 ⟨Or.inl rfl, fun j hj ↦ ?_⟩
  fin_cases j <;> first | exact absurd rfl hj | (simp [puncturedAnchor]; norm_num)
/-- `puncturedAnchor` belongs to `puncturedTruncationSet 0`. -/
theorem puncturedAnchor_mem_puncturedTruncationSet_zero :
    puncturedAnchor ∈ puncturedTruncationSet 0 := Or.inl rfl
/-- `puncturedStepSize` satisfies `IsStepSizeSeq`. -/
theorem isStepSizeSeq_puncturedStepSize : IsStepSizeSeq puncturedStepSize := by
  rw [show puncturedStepSize = fun t : ℕ ↦ (1 / 2 : ℝ) / ((t : ℝ) + 1) by
    ext t; rw [puncturedStepSize, div_div, mul_comm]]
  exact isStepSizeSeq_div_add (by norm_num) one_pos
private lemma isExpandingTruncationCover_puncturedRadiusSeq :
    IsExpandingTruncationCover (explicitTruncationSet (n := 3) puncturedRadiusSeq) := by
  refine isExpandingTruncationCover_explicitTruncationSet (fun a b hab ↦ ?_) ?_
  · dsimp only [puncturedRadiusSeq]
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (a : ℝ) + 3)
      (by exact_mod_cast Nat.add_lt_add_right hab 3 : (a : ℝ) + 3 < (b : ℝ) + 3)]
  · have hinv : Tendsto (fun q : ℕ ↦ 1 / ((q : ℝ) + 3)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun q ↦
        congrArg ((1 : ℝ) / ·) (by dsimp; push_cast; ring)
    change Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) - 1 / ((q : ℝ) + 3)) atTop (𝓝 (1 / 2))
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hinv
/-- `puncturedTruncationSet` satisfies all three conditions of `IsWeakTruncationCover`. -/
theorem isWeakTruncationCover_puncturedTruncationSet :
    IsWeakTruncationCover puncturedTruncationSet := by
  have hexp := isExpandingTruncationCover_puncturedRadiusSeq.1
  have hanc : puncturedAnchor ∈ extendedCube 3 := boundarySet_subset_extendedCube 3
    (boundarySetAt_subset_boundarySet 3 0 puncturedAnchor_mem_boundarySetAt)
  refine ⟨Set.Subset.antisymm (Set.iUnion_subset fun q x hx ↦ hx.elim (fun h ↦ h ▸ hanc)
    fun h ↦ hexp.subset_extendedCube q h.1) fun x hx ↦ ?_,
    fun q ↦ isCompact_singleton.union ((hexp.2.1 q).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)),
    fun q₁ q₂ h12 _ hx ↦ hx.imp id fun ⟨hx_exp, hnorm⟩ ↦ ⟨hexp.2.2 h12 hx_exp,
      (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (q₁ : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right h12 1)).trans hnorm⟩⟩
  by_cases hxa : x = puncturedAnchor; · exact Set.mem_iUnion.2 ⟨0, Or.inl hxa⟩
  obtain ⟨q₁, hq₁⟩ := Set.mem_iUnion.1 (hexp.1.symm ▸ hx)
  obtain ⟨q₂, hq₂⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (norm_sub_pos_iff.2 hxa))).exists
  exact Set.mem_iUnion.2 ⟨max q₁ q₂, Or.inr ⟨hexp.2.2 (le_max_left _ _) hq₁,
    (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (q₂ : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right (le_max_right q₁ q₂) 1)).trans hq₂.le⟩⟩
/-- `puncturedTruncationSet` fails `IsExpandingTruncationCover`. -/
theorem not_isExpandingTruncationCover_puncturedTruncationSet :
    ¬ IsExpandingTruncationCover puncturedTruncationSet := by
  intro hexp
  let seg (s : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![s, (1 / 2 : ℝ), 1 / 2]
  have hseg_cont : Continuous seg :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hC_sub : seg '' Set.Icc 0 (1 / 2) ⊆ extendedCube 3 := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · exact boundarySet_subset_extendedCube 3
        (boundarySetAt_subset_boundarySet 3 0 puncturedAnchor_mem_boundarySetAt)
    · refine openCube_subset_extendedCube 3 (mem_openCube_iff.2 fun i ↦ ?_)
      fin_cases i
      · exact ⟨hs_pos, by change s < 1; linarith⟩
      · change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1; norm_num
      · change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨q, hq⟩ := hexp.2 _ (isCompact_Icc.image hseg_cont) hC_sub
  let sq : ℝ := 1 / (2 * ((q : ℝ) + 1))
  have hsq_pos : 0 < sq := by positivity
  rcases hq ⟨sq, ⟨hsq_pos.le, div_le_div_of_nonneg_left zero_le_one two_pos (by linarith)⟩, rfl⟩
      with heq | ⟨_, hnorm⟩
  · have h0 : seg sq 0 = puncturedAnchor 0 := congrArg (fun v ↦ v 0) heq
    change sq = 0 at h0; linarith
  · rw [Set.mem_ofPred_eq] at hnorm
    have hnsq : ‖seg sq - puncturedAnchor‖ ^ 2 = sq ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_three]; simp [seg, puncturedAnchor]
    have hlt : sq < 1 / ((q : ℝ) + 1) :=
      div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
    nlinarith [hnsq, norm_nonneg (seg sq - puncturedAnchor)]
private lemma norm_sq_stochasticUpdateField_puncturedAnchor (r : Verdict 3) :
    ‖stochasticUpdateField r puncturedAnchor‖ ^ 2 = 1 / 2 := by
  have hlrf : likelihoodRatioFactor r puncturedAnchor = -signOfBool (r 0) := by
    rw [likelihoodRatioFactor_eq_of_mem_boundarySetAt puncturedAnchor_mem_boundarySetAt]
    have h0 : puncturedAnchor 0 = 0 := rfl; cases r 0 <;> simp [h0]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, stochasticUpdateField_apply, hlrf]
  rw [show puncturedAnchor 0 = 0 from rfl, show puncturedAnchor 1 = 1 / 2 from rfl,
    show puncturedAnchor 2 = 1 / 2 from rfl]
  cases r 0 <;> cases r 1 <;> cases r 2 <;> norm_num
private lemma resettingPair_puncturedTruncationSet_eq {Ω : Type*} (R : ℕ → Ω → Verdict 3) (t : ℕ)
    (ω : Ω) : resettingPair puncturedTruncationSet puncturedAnchor puncturedAnchor
      puncturedStepSize R t ω = (puncturedAnchor, t) := by
  classical induction t with
  | zero => rfl
  | succ q ih =>
    rw [resettingPair_succ, ih]; dsimp only
    set y := puncturedAnchor +
      puncturedStepSize q • stochasticUpdateField (R (q + 1) ω) puncturedAnchor
    refine ite_eq_right_iff.2 fun hy ↦ absurd hy ?_
    have hnsq : ‖y - puncturedAnchor‖ ^ 2 = (puncturedStepSize q) ^ 2 * (1 / 2) := by
      rw [show y - puncturedAnchor = puncturedStepSize q •
          stochasticUpdateField (R (q + 1) ω) puncturedAnchor from add_sub_cancel_left _ _,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_stochasticUpdateField_puncturedAnchor]
    rintro (heq | ⟨_, hge⟩)
    · rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at hnsq
      nlinarith [sq_pos_of_pos (isStepSizeSeq_puncturedStepSize.1 q)]
    · rw [Set.mem_ofPred_eq] at hge
      have hsq_ge := pow_le_pow_left₀ (by positivity) hge 2
      rw [hnsq, puncturedStepSize] at hsq_ge
      have : (q : ℝ) + 1 ≠ 0 := by positivity
      field_simp at hsq_ge; linarith
/-- On `puncturedTruncationSet`, `resettingEstimator` stays frozen at `puncturedAnchor`. -/
theorem resettingEstimator_puncturedTruncationSet_eq {Ω : Type*} (R : ℕ → Ω → Verdict 3) (t : ℕ)
    (ω : Ω) : resettingEstimator puncturedTruncationSet puncturedAnchor puncturedAnchor
      puncturedStepSize R t ω = puncturedAnchor :=
  congrArg Prod.fst (resettingPair_puncturedTruncationSet_eq R t ω)
/-- On `puncturedTruncationSet`, `resettingCounter` equals `t` for every `t : ℕ` and `ω : Ω`. -/
theorem resettingCounter_puncturedTruncationSet_eq {Ω : Type*} (R : ℕ → Ω → Verdict 3) (t : ℕ)
    (ω : Ω) : resettingCounter puncturedTruncationSet puncturedAnchor puncturedAnchor
      puncturedStepSize R t ω = t :=
  congrArg Prod.snd (resettingPair_puncturedTruncationSet_eq R t ω)
/-- `puncturedTrueParam` belongs to `openCube 3`, and `puncturedAnchor` is not in
`equilibriumSet puncturedTrueParam`. -/
theorem puncturedTrueParam_mem_openCube_and_anchor_notMem_equilibriumSet :
    puncturedTrueParam ∈ openCube 3 ∧ puncturedAnchor ∉ equilibriumSet puncturedTrueParam := by
  refine ⟨mem_openCube_iff.2 fun i ↦ by fin_cases i <;> simp [puncturedTrueParam] <;> norm_num, ?_⟩
  rw [mem_equilibriumSet_iff]; rintro (hint | hbd)
  · have h0 := (mem_openCube_iff.1 (mem_interiorEquilibriumSet_iff.1 hint).1 0).1
    simp [puncturedAnchor] at h0
  · obtain ⟨i, _, hxi, hxj⟩ := mem_boundaryEquilibriumSet_iff.1 hbd
    fin_cases i
    · have hj1 := hxj 1 (by decide)
      simp [puncturedAnchor, puncturedTrueParam, agreementProb_def] at hj1; norm_num at hj1
    · simp [puncturedAnchor] at hxi
    · simp [puncturedAnchor] at hxi

/-- On `(ℕ → Bool × Verdict 3, canonicalBSCMeasure 3 puncturedTrueParam)`, `convergenceEvent` has
probability `1`, yet for every `ω ∈ convergenceEvent` the reset counter diverges to `+∞`. -/
theorem not_bddAbove_resettingCounter_puncturedTruncationSet_on_convergenceEvent :
    let μ := canonicalBSCMeasure 3 puncturedTrueParam
    let R : ℕ → (ℕ → Bool × Verdict 3) → Verdict 3 := fun t ω ↦ (ω t).2
    μ (convergenceEvent puncturedTrueParam puncturedTruncationSet puncturedAnchor puncturedAnchor
        puncturedStepSize R) = 1 ∧
      ∀ ω ∈ convergenceEvent puncturedTrueParam puncturedTruncationSet puncturedAnchor
          puncturedAnchor puncturedStepSize R,
        Tendsto (fun t ↦ resettingCounter puncturedTruncationSet puncturedAnchor puncturedAnchor
          puncturedStepSize R t ω) atTop atTop ∧
        ¬ BddAbove (Set.range fun t ↦ resettingCounter puncturedTruncationSet puncturedAnchor
          puncturedAnchor puncturedStepSize R t ω) := by
  let S : ℕ → (ℕ → Bool × Verdict 3) → Bool := fun t ω ↦ (ω t).1
  let R : ℕ → (ℕ → Bool × Verdict 3) → Verdict 3 := fun t ω ↦ (ω t).2
  let hproc : IsBSCFactCheckingProcess (canonicalBSCMeasure 3 puncturedTrueParam)
      puncturedTrueParam S R := isBSCFactCheckingProcess_canonicalBSCMeasure
    puncturedTrueParam_mem_openCube_and_anchor_notMem_equilibriumSet.1
  refine ⟨measure_convergenceEvent_eq_one hproc isWeakTruncationCover_puncturedTruncationSet
    puncturedAnchor_mem_puncturedTruncationSet_zero puncturedAnchor_mem_puncturedTruncationSet_zero
    isStepSizeSeq_puncturedStepSize.2.2.2, fun ω _ ↦ ?_⟩
  simp_rw [resettingCounter_puncturedTruncationSet_eq]
  exact ⟨tendsto_id, fun ⟨B, hB⟩ ↦ Nat.not_succ_le_self B (hB ⟨B + 1, rfl⟩)⟩

end Papers.arxiv_2503_02116
