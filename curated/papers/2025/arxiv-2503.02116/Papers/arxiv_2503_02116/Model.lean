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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Multi-Agent Fact-Checking Model, Domains, and Observation Distribution

Formalization in Lean 4 under standard Lean axioms of the multi-agent distributed fact-checking
parameter domains, observation distribution, smooth ambient neighborhood, linear threshold
estimator, and binary symmetric channel stochastic process from Verma, Mohajer, and Touri,
"Multi-Agent Fact Checking" (`arXiv:2503.02116v1`).

## Main declarations

`Verdict`, `signOfBool`, `verdictVec`, `openCube`, `closedCube`, `boundarySetAt`, `boundarySet`,
`extendedCube`, `isOpen_openCube`, `isCompact_closedCube`, `extendedCube_subset_closedCube`,
`disjoint_openCube_boundarySet`, `pairwiseDisjoint_boundarySetAt`, `convex_openCube`,
`convex_extendedCube`, `posBranchProb`, `negBranchProb`, `outputProb`,
`posBranchProb_eq_of_mem_boundarySetAt`, `negBranchProb_eq_of_mem_boundarySetAt`,
`outputProb_eq_rpow_of_mem_openCube`, `outputProb_eq_of_mem_boundarySetAt`,
`outputProb_pos_of_mem_extendedCube`, `sum_outputProb_eq_one`, `outputPMF`, `outputMeasure`,
`smoothDomain`, `isOpen_smoothDomain`, `extendedCube_subset_smoothDomain`, `contDiff_outputProb`,
`linearThresholdEstimator`, `IsBSCFactCheckingProcess`, `iIndepFun_verdict`,
`coord_marginal_eq_half`, `cond_iIndepFun_coord`, `verdict_prob_eq_outputProb`, `condExp_comp`,
`condExp_eval_comp`, `canonicalBSCMeasure`, `isBSCFactCheckingProcess_canonicalBSCMeasure`.

## Source correspondence

* Section 1.1, Definition 1, and Figure 1: `openCube`, `closedCube`, `boundarySetAt`,
  `boundarySet`, `extendedCube`.
* Section 2, Eq. (1), and Properties (i)–(iii): `outputProb`,
  `linearThresholdEstimator`, `IsBSCFactCheckingProcess`, `canonicalBSCMeasure`,
  `isBSCFactCheckingProcess_canonicalBSCMeasure`.
* Section 5.2, Eq. (19): `outputProb_eq_of_mem_boundarySetAt`,
  `smoothDomain`, `extendedCube_subset_smoothDomain`.

## Formalization Notes

* In Section 5.2, the boundary extension display equation (Eq. (19), `\label{eq:gx_extend}` in
  `arXiv:2503.02116v1`) omits the `1 / 2` normalization factor before the off-boundary product,
  whereas Appendix D (`main.tex:783`) and Lemma 4(i) (`main.tex:571`) include `(1 ± r_1) / 4 =
  1 / 2` so that the distribution sums to `1`. `outputProb` and
  `outputProb_eq_of_mem_boundarySetAt` include `1 / 2` consistently across `openCube` and
  `boundarySet`.
-/

public section

open Filter Finset Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2503_02116

private lemma sum_prod_filter {R : Type*} [CommSemiring R] {n : ℕ}
    (w : Fin n → Bool → R) (P : Fin n → Bool → Prop)
    [DecidablePred fun r : Fin n → Bool ↦ ∀ i, P i (r i)]
    [∀ i, Decidable (P i true)] [∀ i, Decidable (P i false)] :
    (∑ r : Fin n → Bool, if ∀ i, P i (r i) then ∏ i : Fin n, w i (r i) else 0) =
      ∏ i : Fin n, ((if P i true then w i true else 0) + (if P i false then w i false else 0)) := by
  classical
  have h1 : (∑ r : Fin n → Bool, if ∀ i, P i (r i) then ∏ i : Fin n, w i (r i) else 0) =
      ∑ r : Fin n → Bool, ∏ i : Fin n, (by classical exact if P i (r i) then w i (r i) else 0) :=
    Finset.sum_congr rfl fun r _ ↦ by
      by_cases hP : ∀ i, P i (r i)
      · rw [ite_eq_left hP]
        exact (Finset.prod_congr rfl fun i _ ↦ by convert ite_eq_left (hP i)).symm
      · rw [ite_eq_right hP]; push Not at hP; obtain ⟨i, hi⟩ := hP
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by convert ite_eq_right hi)).symm
  rw [h1, ← Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦ if P i b then w i b else 0)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]; refine congrArg₂ (· + ·) (by congr 1) (by congr 1)

/-! ### Verdicts and Parameter Domains -/

/-- Binary assessment vector of `n` agents, representing `{+1, -1}^n` via `Bool`. -/
abbrev Verdict (n : ℕ) : Type := Fin n → Bool

/-- Maps `true` to `+1` and `false` to `-1` in `ℝ`. -/
def signOfBool (b : Bool) : ℝ := if b then (1 : ℝ) else -1
/-- Definitional unfolding lemma for `signOfBool`. -/
theorem signOfBool_def (b : Bool) : signOfBool b = if b then (1 : ℝ) else -1 := by rfl
@[simp, grind =] theorem signOfBool_true : signOfBool true = 1 := by rfl
@[simp, grind =] theorem signOfBool_false : signOfBool false = -1 := by rfl
@[simp, grind =] theorem signOfBool_not (b : Bool) : signOfBool (!b) = -signOfBool b := by
  cases b <;> norm_num
@[simp, grind =] theorem signOfBool_sq (b : Bool) : signOfBool b ^ 2 = 1 := by
  cases b <;> norm_num
@[simp, grind =] theorem abs_signOfBool (b : Bool) : |signOfBool b| = 1 := by
  cases b <;> norm_num

/-- Every `signOfBool b` equals `1` or `-1`. -/
theorem signOfBool_mem_pair (b : Bool) : signOfBool b = 1 ∨ signOfBool b = -1 := by
  cases b <;> simp

/-- `signOfBool` is injective. -/
theorem signOfBool_injective : Function.Injective signOfBool := by
  intro a b h; cases a <;> cases b <;> first | rfl | norm_num at h

/-- Embeds a binary verdict `r : Verdict n` into `EuclideanSpace ℝ (Fin n)` with `±1` entries. -/
def verdictVec {n : ℕ} (r : Verdict n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ signOfBool (r i)
/-- Definitional unfolding lemma for `verdictVec`. -/
theorem verdictVec_def {n : ℕ} (r : Verdict n) :
    verdictVec r = WithLp.toLp 2 fun i ↦ signOfBool (r i) := by rfl
@[simp, grind =] theorem verdictVec_apply {n : ℕ} (r : Verdict n) (i : Fin n) :
    verdictVec r i = signOfBool (r i) := by rfl
@[simp] theorem verdictVec_not {n : ℕ} (r : Verdict n) :
    verdictVec (fun i ↦ !r i) = -verdictVec r := by ext i; simp

/-- Inner product of a vector with `verdictVec r` as a coordinate sum. -/
theorem inner_verdictVec_eq_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : Verdict n) :
    inner ℝ x (verdictVec r) = ∑ i : Fin n, x i * signOfBool (r i) := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Inner product of `verdictVec r` with a vector as a coordinate sum. -/
theorem verdictVec_inner_eq_sum {n : ℕ} (r : Verdict n) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (verdictVec r) x = ∑ i : Fin n, signOfBool (r i) * x i := by
  rw [real_inner_comm, inner_verdictVec_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Open unit cube `(0, 1)^n` in `EuclideanSpace ℝ (Fin n)`. -/
def openCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, 0 < x i ∧ x i < 1}
/-- Closed unit cube `[0, 1]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def closedCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1}
/-- Singly-extreme boundary face where `x i ∈ {0, 1}` and `x j ∈ (0, 1)` for `j ≠ i`. -/
def boundarySetAt (n : ℕ) (i : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (x i = 0 ∨ x i = 1) ∧ ∀ j : Fin n, j ≠ i → 0 < x j ∧ x j < 1}
/-- Union of all singly-extreme boundary faces in `[0, 1]^n`. -/
def boundarySet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : Fin n, boundarySetAt n i
/-- Extended parameter domain `(0, 1)^n ∪ boundarySet n` with at most one extreme coordinate. -/
def extendedCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := openCube n ∪ boundarySet n
/-- Definitional unfolding lemma for `openCube`. -/
theorem openCube_def (n : ℕ) : openCube n = {x | ∀ i : Fin n, 0 < x i ∧ x i < 1} := by rfl
/-- Definitional unfolding lemma for `closedCube`. -/
theorem closedCube_def (n : ℕ) : closedCube n = {x | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1} := by rfl
/-- Definitional unfolding lemma for `boundarySetAt`. -/
theorem boundarySetAt_def (n : ℕ) (i : Fin n) :
    boundarySetAt n i = {x | (x i = 0 ∨ x i = 1) ∧ ∀ j : Fin n, j ≠ i → 0 < x j ∧ x j < 1} := by
  rfl
/-- Definitional unfolding lemma for `boundarySet`. -/
theorem boundarySet_def (n : ℕ) : boundarySet n = ⋃ i : Fin n, boundarySetAt n i := by rfl
/-- Definitional unfolding lemma for `extendedCube`. -/
theorem extendedCube_def (n : ℕ) : extendedCube n = openCube n ∪ boundarySet n := by rfl
@[simp, grind =] theorem mem_openCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openCube n ↔ ∀ i : Fin n, 0 < x i ∧ x i < 1 := by rfl
@[simp, grind =] theorem mem_closedCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedCube n ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 := by rfl
@[simp, grind =] theorem mem_boundarySetAt_iff {n : ℕ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boundarySetAt n i ↔ (x i = 0 ∨ x i = 1) ∧ ∀ j : Fin n, j ≠ i → 0 < x j ∧ x j < 1 := by
  rfl
@[simp, grind =] theorem mem_boundarySet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boundarySet n ↔ ∃ i : Fin n, x ∈ boundarySetAt n i := Set.mem_iUnion
@[simp, grind =] theorem mem_extendedCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ extendedCube n ↔ x ∈ openCube n ∨ x ∈ boundarySet n := by rfl

/-- The open cube is contained in the extended cube. -/
theorem openCube_subset_extendedCube (n : ℕ) : openCube n ⊆ extendedCube n := fun _ ↦ Or.inl
/-- Each singly-extreme face is contained in `boundarySet n`. -/
theorem boundarySetAt_subset_boundarySet (n : ℕ) (i : Fin n) :
    boundarySetAt n i ⊆ boundarySet n := Set.subset_iUnion (boundarySetAt n) i
/-- `boundarySet n` is contained in `extendedCube n`. -/
theorem boundarySet_subset_extendedCube (n : ℕ) : boundarySet n ⊆ extendedCube n := fun _ ↦ Or.inr

/-- `extendedCube n` is contained in `closedCube n`. -/
theorem extendedCube_subset_closedCube (n : ℕ) : extendedCube n ⊆ closedCube n := by
  intro x hx i; rcases hx with hx | hx_bd
  · exact ⟨(hx i).1.le, (hx i).2.le⟩
  · obtain ⟨j, hj, hother⟩ := mem_boundarySet_iff.1 hx_bd
    by_cases hij : i = j
    · subst hij; rcases hj with h | h <;> simp [h]
    · exact ⟨(hother i hij).1.le, (hother i hij).2.le⟩

/-- The open cube is contained in the closed cube. -/
theorem openCube_subset_closedCube (n : ℕ) : openCube n ⊆ closedCube n :=
  (openCube_subset_extendedCube n).trans (extendedCube_subset_closedCube n)

/-- The open unit cube `(0, 1)^n` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_openCube (n : ℕ) : IsOpen (openCube n) := by
  rw [show openCube n = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Ioo 0 1
    by ext x; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

/-- The closed unit cube `[0, 1]^n` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_closedCube (n : ℕ) : IsCompact (closedCube n) := by
  rw [show closedCube n = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm ''
      (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) from Set.ext fun x ↦ by
    simp only [mem_closedCube_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      true_implies]
    exact ⟨fun hx ↦ ⟨fun i ↦ x i, hx, rfl⟩, fun ⟨y, hy, hyx⟩ i ↦ by rw [← hyx]; exact hy i⟩]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous

/-- The open cube and the singly-extreme boundary set are disjoint. -/
theorem disjoint_openCube_boundarySet (n : ℕ) : Disjoint (openCube n) (boundarySet n) := by
  rw [Set.disjoint_left]; intro x hx_open hx_bd
  rcases mem_boundarySet_iff.1 hx_bd with ⟨i, hi, _⟩
  rcases hi with h | h <;> linarith [(hx_open i).1, (hx_open i).2]

/-- Distinct singly-extreme boundary faces are pairwise disjoint. -/
theorem pairwiseDisjoint_boundarySetAt (n : ℕ) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (boundarySetAt n) := by
  intro i _ j _ hij; refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
  rcases hxi.1 with h | h <;> linarith [(hxj.2 i hij).1, (hxj.2 i hij).2]

private lemma convex_comb_mem_Ioo_of_left_mem_Ioo {x y a b : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < a * x + b * y ∧ a * x + b * y < 1 :=
  ⟨add_pos_of_pos_of_nonneg (mul_pos ha hx0) (mul_nonneg hb hy0), by nlinarith⟩

/-- The open unit cube is convex. -/
theorem convex_openCube (n : ℕ) : Convex ℝ (openCube n) := by
  intro x hx y hy a b ha hb hab i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hy i
  · exact convex_comb_mem_Ioo_of_left_mem_Ioo
      (hx i).1 (hx i).2 (hy i).1.le (hy i).2.le ha_pos hb hab

/-- The closed unit cube is convex. -/
theorem convex_closedCube (n : ℕ) : Convex ℝ (closedCube n) := by
  intro x hx y hy a b ha hb hab i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1),
    by nlinarith [(hx i).2, (hy i).2]⟩

private lemma mem_boundarySet_of_convex_comb_extreme {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extendedCube n) (hy : y ∈ extendedCube n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    {i : Fin n} (hzi : (a • x + b • y) i = 0 ∨ (a • x + b • y) i = 1) :
    a • x + b • y ∈ boundarySet n := by
  have hy_cl := extendedCube_subset_closedCube n hy
  have hxi_not_open : ¬ (0 < x i ∧ x i < 1) := by
    rintro ⟨hx0, hx1⟩
    obtain ⟨h0, h1⟩ := convex_comb_mem_Ioo_of_left_mem_Ioo hx0 hx1
      (hy_cl i).1 (hy_cl i).2 ha hb hab
    rcases hzi with h | h <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h <;>
      linarith
  rcases hx with hx_open | hx_bd
  · exact absurd (hx_open i) hxi_not_open
  · obtain ⟨j, _, hx_other⟩ := mem_boundarySet_iff.1 hx_bd
    obtain rfl : i = j := by by_contra hij; exact hxi_not_open (hx_other i hij)
    exact mem_boundarySet_iff.2 ⟨i, hzi, fun k hki ↦ convex_comb_mem_Ioo_of_left_mem_Ioo
      (hx_other k hki).1 (hx_other k hki).2 (hy_cl k).1 (hy_cl k).2 ha hb hab⟩

/-- The extended cube `(0, 1)^n ∪ boundarySet n` is convex. -/
theorem convex_extendedCube (n : ℕ) : Convex ℝ (extendedCube n) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hy
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simpa using hx
  have hz_cl := convex_closedCube n
    (extendedCube_subset_closedCube n hx) (extendedCube_subset_closedCube n hy) ha hb hab
  by_cases h_open : a • x + b • y ∈ openCube n
  · exact Or.inl h_open
  · right; simp only [mem_openCube_iff, not_forall, not_and_or, not_lt] at h_open
    obtain ⟨i, hi | hi⟩ := h_open <;>
      exact mem_boundarySet_of_convex_comb_extreme hx hy ha_pos hb hab
        (by first | exact Or.inl (le_antisymm hi (hz_cl i).1)
                  | exact Or.inr (le_antisymm (hz_cl i).2 hi))

/-! ### Output Distribution and Smooth Open Neighborhood -/

/-- Likelihood product of verdict `r` conditional on `S = +1` under parameter `x`. -/
def posBranchProb {n : ℕ} (r : Verdict n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, if r i then 1 - x i else x i
/-- Likelihood product of verdict `r` conditional on `S = -1` under parameter `x`. -/
def negBranchProb {n : ℕ} (r : Verdict n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, if r i then x i else 1 - x i
/-- Marginal probability `g_x(r)` of verdict `r` under symmetric Rademacher prior and `x`. -/
noncomputable def outputProb {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : Verdict n) : ℝ :=
  (posBranchProb r x + negBranchProb r x) / 2

/-- Definitional unfolding lemma for `posBranchProb`. -/
theorem posBranchProb_def {n : ℕ} (r : Verdict n) (x : EuclideanSpace ℝ (Fin n)) :
    posBranchProb r x = ∏ i : Fin n, if r i then 1 - x i else x i := by rfl
/-- Definitional unfolding lemma for `negBranchProb`. -/
theorem negBranchProb_def {n : ℕ} (r : Verdict n) (x : EuclideanSpace ℝ (Fin n)) :
    negBranchProb r x = ∏ i : Fin n, if r i then x i else 1 - x i := by rfl
/-- Definitional unfolding lemma for `outputProb`. -/
theorem outputProb_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : Verdict n) :
    outputProb x r = (posBranchProb r x + negBranchProb r x) / 2 := by rfl
@[simp] theorem posBranchProb_not {n : ℕ} (r : Verdict n)
    (x : EuclideanSpace ℝ (Fin n)) : posBranchProb (fun i ↦ !r i) x = negBranchProb r x :=
  Finset.prod_congr rfl fun i _ ↦ by cases hri : r i <;> simp [hri]
@[simp] theorem negBranchProb_not {n : ℕ} (r : Verdict n)
    (x : EuclideanSpace ℝ (Fin n)) : negBranchProb (fun i ↦ !r i) x = posBranchProb r x :=
  Finset.prod_congr rfl fun i _ ↦ by cases hri : r i <;> simp [hri]
@[simp] theorem outputProb_neg_verdict {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (r : Verdict n) : outputProb x (fun i ↦ !r i) = outputProb x r := by
  simp [outputProb, add_comm]
@[simp] theorem posBranchProb_one_sub {n : ℕ} (r : Verdict n)
    (x : EuclideanSpace ℝ (Fin n)) :
    posBranchProb r (WithLp.toLp 2 fun i ↦ 1 - x i) = negBranchProb r x :=
  Finset.prod_congr rfl fun i _ ↦ by cases r i <;> simp
@[simp] theorem negBranchProb_one_sub {n : ℕ} (r : Verdict n)
    (x : EuclideanSpace ℝ (Fin n)) :
    negBranchProb r (WithLp.toLp 2 fun i ↦ 1 - x i) = posBranchProb r x :=
  Finset.prod_congr rfl fun i _ ↦ by cases r i <;> simp
@[simp] theorem outputProb_one_sub {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (r : Verdict n) : outputProb (WithLp.toLp 2 fun i ↦ 1 - x i) r = outputProb x r := by
  simp [outputProb, add_comm]

/-- For `x ∈ openCube n`, `negBranchProb r x` is strictly positive. -/
theorem negBranchProb_pos_of_mem_openCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openCube n) (r : Verdict n) : 0 < negBranchProb r x :=
  Finset.prod_pos fun i _ ↦ by cases r i <;> [exact sub_pos.2 (hx i).2; exact (hx i).1]
/-- For `x ∈ openCube n`, `posBranchProb r x` is strictly positive. -/
theorem posBranchProb_pos_of_mem_openCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openCube n) (r : Verdict n) : 0 < posBranchProb r x :=
  negBranchProb_not r x ▸ negBranchProb_pos_of_mem_openCube hx (fun i ↦ !r i)
/-- For `x ∈ closedCube n`, `negBranchProb r x` is nonnegative. -/
theorem negBranchProb_nonneg_of_mem_closedCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closedCube n) (r : Verdict n) : 0 ≤ negBranchProb r x :=
  Finset.prod_nonneg fun i _ ↦ by cases r i <;> [exact sub_nonneg.2 (hx i).2; exact (hx i).1]
/-- For `x ∈ closedCube n`, `posBranchProb r x` is nonnegative. -/
theorem posBranchProb_nonneg_of_mem_closedCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closedCube n) (r : Verdict n) : 0 ≤ posBranchProb r x :=
  negBranchProb_not r x ▸ negBranchProb_nonneg_of_mem_closedCube hx (fun i ↦ !r i)
/-- For `x ∈ closedCube n`, `outputProb x r` is nonnegative. -/
theorem outputProb_nonneg_of_mem_closedCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closedCube n) (r : Verdict n) : 0 ≤ outputProb x r :=
  div_nonneg (add_nonneg (posBranchProb_nonneg_of_mem_closedCube hx r)
    (negBranchProb_nonneg_of_mem_closedCube hx r)) zero_le_two

/-- On `boundarySetAt n i`, `posBranchProb r x` vanishes unless `r i = decide (x i = 0)`, in which
case it equals the off-boundary product over `k ≠ i`. -/
theorem posBranchProb_eq_of_mem_boundarySetAt {n : ℕ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundarySetAt n i) (r : Verdict n) :
    posBranchProb r x = if r i = decide (x i = 0) then
      ∏ k ∈ Finset.univ.erase i, if r k then 1 - x k else x k else 0 := by
  rw [posBranchProb, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rcases hx.1 with h | h <;> cases r i <;> simp [h]

/-- On `boundarySetAt n i`, `negBranchProb r x` vanishes when `r i = decide (x i = 0)`, and
otherwise equals the off-boundary product over `k ≠ i`. -/
theorem negBranchProb_eq_of_mem_boundarySetAt {n : ℕ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundarySetAt n i) (r : Verdict n) :
    negBranchProb r x = if r i = decide (x i = 0) then 0
      else ∏ k ∈ Finset.univ.erase i, if r k then x k else 1 - x k := by
  rw [negBranchProb, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rcases hx.1 with h | h <;> cases r i <;> simp [h]

/-- On `extendedCube n`, `outputProb x r` is strictly positive for every verdict `r`. -/
theorem outputProb_pos_of_mem_extendedCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ extendedCube n) (r : Verdict n) : 0 < outputProb x r := by
  rcases hx with hx_open | hx_bd
  · exact half_pos (add_pos (posBranchProb_pos_of_mem_openCube hx_open r)
      (negBranchProb_pos_of_mem_openCube hx_open r))
  · obtain ⟨i, hxi⟩ := mem_boundarySet_iff.1 hx_bd
    rw [outputProb, posBranchProb_eq_of_mem_boundarySetAt hxi,
      negBranchProb_eq_of_mem_boundarySetAt hxi]
    split_ifs
    · refine half_pos (add_pos_of_pos_of_nonneg (Finset.prod_pos fun k hk ↦ ?_) le_rfl)
      obtain ⟨hk0, hk1⟩ := hxi.2 k (Finset.ne_of_mem_erase hk)
      cases r k <;> [exact hk0; exact sub_pos.2 hk1]
    · refine half_pos (add_pos_of_nonneg_of_pos le_rfl (Finset.prod_pos fun k hk ↦ ?_))
      obtain ⟨hk0, hk1⟩ := hxi.2 k (Finset.ne_of_mem_erase hk)
      cases r k <;> [exact sub_pos.2 hk1; exact hk0]

private lemma factor_eq_rpow_neg_of_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (b : Bool) :
    (if b then a else 1 - a) =
      a ^ ((1 + signOfBool b) / 2) * (1 - a) ^ ((1 - signOfBool b) / 2) := by
  have ha1' : 0 < 1 - a := sub_pos.2 ha1
  cases b <;> simp [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos ha1',
    Real.exp_log ha0, Real.exp_log ha1']

private lemma factor_eq_rpow_pos_of_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (b : Bool) :
    (if b then 1 - a else a) =
      a ^ ((1 - signOfBool b) / 2) * (1 - a) ^ ((1 + signOfBool b) / 2) := by
  have ha1' : 0 < 1 - a := sub_pos.2 ha1
  cases b <;> simp [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos ha1',
    Real.exp_log ha0, Real.exp_log ha1']

/-- Equivalence of `outputProb x r` on `openCube n` with the paper's `rpow` product formula. -/
theorem outputProb_eq_rpow_of_mem_openCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openCube n) (r : Verdict n) :
    outputProb x r =
      ((∏ i : Fin n, x i ^ ((1 + signOfBool (r i)) / 2) *
          (1 - x i) ^ ((1 - signOfBool (r i)) / 2)) +
        (∏ i : Fin n, x i ^ ((1 - signOfBool (r i)) / 2) *
          (1 - x i) ^ ((1 + signOfBool (r i)) / 2))) / 2 := by
  rw [outputProb, add_comm (posBranchProb r x) (negBranchProb r x)]
  congr 1; congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ factor_eq_rpow_neg_of_mem_Ioo (hx i).1 (hx i).2 (r i)
  · exact Finset.prod_congr rfl fun i _ ↦ factor_eq_rpow_pos_of_mem_Ioo (hx i).1 (hx i).2 (r i)

/-- Equivalence of `outputProb x r` on `boundarySetAt n i` with the normalized boundary product
formula over off-boundary coordinates. -/
theorem outputProb_eq_of_mem_boundarySetAt {n : ℕ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundarySetAt n i) (r : Verdict n) :
    outputProb x r =
      (if r i = decide (x i = 0) then
        ∏ k ∈ Finset.univ.erase i,
          x k ^ ((1 - signOfBool (r k)) / 2) * (1 - x k) ^ ((1 + signOfBool (r k)) / 2)
      else
        ∏ k ∈ Finset.univ.erase i,
          x k ^ ((1 + signOfBool (r k)) / 2) * (1 - x k) ^ ((1 - signOfBool (r k)) / 2)) / 2 := by
  rw [outputProb, posBranchProb_eq_of_mem_boundarySetAt hx,
    negBranchProb_eq_of_mem_boundarySetAt hx]
  split_ifs
  · simp only [add_zero]; congr 1
    exact Finset.prod_congr rfl fun k hk ↦ factor_eq_rpow_pos_of_mem_Ioo
      (hx.2 k (Finset.ne_of_mem_erase hk)).1 (hx.2 k (Finset.ne_of_mem_erase hk)).2 (r k)
  · simp only [zero_add]; congr 1
    exact Finset.prod_congr rfl fun k hk ↦ factor_eq_rpow_neg_of_mem_Ioo
      (hx.2 k (Finset.ne_of_mem_erase hk)).1 (hx.2 k (Finset.ne_of_mem_erase hk)).2 (r k)

/-- For every `x`, `negBranchProb r x` sums to `1` over all `r : Verdict n`. -/
theorem sum_negBranchProb_eq_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ r : Verdict n, negBranchProb r x = 1 := by
  simp only [negBranchProb]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦ if b then x i else 1 - x i)]
  exact Finset.prod_eq_one fun i _ ↦ by simp

/-- For every `x`, `posBranchProb r x` sums to `1` over all `r : Verdict n`. -/
theorem sum_posBranchProb_eq_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ r : Verdict n, posBranchProb r x = 1 := by
  have h := sum_negBranchProb_eq_one (WithLp.toLp 2 fun i ↦ 1 - x i)
  simpa only [negBranchProb_one_sub] using h

/-- For every `x`, `outputProb x r` sums to `1` over all `r : Verdict n`. -/
theorem sum_outputProb_eq_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ r : Verdict n, outputProb x r = 1 := by
  simp only [outputProb, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_posBranchProb_eq_one, sum_negBranchProb_eq_one]; norm_num

/-- Output distribution `g_x` as a `PMF (Verdict n)` for `x ∈ closedCube n`. -/
noncomputable def outputPMF {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ closedCube n) : PMF (Verdict n) :=
  PMF.ofFintype (fun r ↦ ENNReal.ofReal (outputProb x r)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ outputProb_nonneg_of_mem_closedCube hx r),
      sum_outputProb_eq_one, ENNReal.ofReal_one]

/-- Definitional unfolding lemma for `outputPMF`. -/
theorem outputPMF_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closedCube n) :
    outputPMF x hx = PMF.ofFintype (fun r ↦ ENNReal.ofReal (outputProb x r)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ outputProb_nonneg_of_mem_closedCube hx r),
        sum_outputProb_eq_one, ENNReal.ofReal_one]) := by rfl
@[simp, grind =] theorem outputPMF_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ closedCube n) (r : Verdict n) :
    outputPMF x hx r = ENNReal.ofReal (outputProb x r) := by rfl

/-- Output distribution `g_x` as a `Measure (Verdict n)` for `x ∈ closedCube n`. -/
noncomputable def outputMeasure {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ closedCube n) : Measure (Verdict n) :=
  (outputPMF x hx).toMeasure
/-- Definitional unfolding lemma for `outputMeasure`. -/
theorem outputMeasure_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closedCube n) :
    outputMeasure x hx = (outputPMF x hx).toMeasure := by rfl
instance instIsProbabilityMeasureOutputMeasure {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ closedCube n) : IsProbabilityMeasure (outputMeasure x hx) :=
  PMF.toMeasure.isProbabilityMeasure (outputPMF x hx)
@[simp, grind =] theorem outputMeasure_singleton {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ closedCube n) (r : Verdict n) :
    outputMeasure x hx {r} = ENNReal.ofReal (outputProb x r) := by
  rw [outputMeasure, PMF.toMeasure_apply_singleton _ r (measurableSet_singleton r), outputPMF_apply]

/-- Real-valued singleton measure under `outputMeasure x hx`. -/
theorem outputMeasure_real_singleton {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ closedCube n) (r : Verdict n) :
    (outputMeasure x hx).real {r} = outputProb x r := by
  rw [measureReal_def, outputMeasure_singleton,
    ENNReal.toReal_ofReal (outputProb_nonneg_of_mem_closedCube hx r)]

/-- Expectation of any function `f : Verdict n → E` under `outputMeasure x hx`. -/
theorem integral_outputMeasure {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closedCube n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Verdict n → E) :
    ∫ r, f r ∂(outputMeasure x hx) = ∑ r : Verdict n, outputProb x r • f r := by
  rw [outputMeasure, PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [outputPMF_apply, ENNReal.toReal_ofReal (outputProb_nonneg_of_mem_closedCube hx r)]

/-- Open domain `{x | ∀ r : Verdict n, 0 < outputProb x r}` of strictly positive verdict probs. -/
def smoothDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ r : Verdict n, 0 < outputProb x r}
/-- Definitional unfolding lemma for `smoothDomain`. -/
theorem smoothDomain_def (n : ℕ) :
    smoothDomain n = {x | ∀ r : Verdict n, 0 < outputProb x r} := by rfl
@[simp, grind =] theorem mem_smoothDomain_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ smoothDomain n ↔ ∀ r : Verdict n, 0 < outputProb x r := by rfl

private lemma contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `negBranchProb r` is smooth (`C^ω`) on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_negBranchProb {n : ℕ} (r : Verdict n) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ negBranchProb r x) :=
  contDiff_finset_prod Finset.univ _ fun i _ ↦ by
    cases r i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- `posBranchProb r` is smooth (`C^ω`) on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_posBranchProb {n : ℕ} (r : Verdict n) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ posBranchProb r x) := by
  simpa only [negBranchProb_not] using contDiff_negBranchProb (fun i ↦ !r i)

/-- `outputProb · r` is smooth (`C^ω`) on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_outputProb {n : ℕ} (r : Verdict n) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ outputProb x r) :=
  ((contDiff_posBranchProb r).add (contDiff_negBranchProb r)).div_const 2

/-- `smoothDomain n` is an open subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_smoothDomain (n : ℕ) : IsOpen (smoothDomain n) := by
  rw [show smoothDomain n =
    ⋂ r : Verdict n, (fun x : EuclideanSpace ℝ (Fin n) ↦ outputProb x r) ⁻¹' Set.Ioi 0
    by ext x; simp]
  exact isOpen_iInter_of_finite fun r ↦ isOpen_Ioi.preimage (contDiff_outputProb r).continuous

/-- `extendedCube n` is contained in the open set `smoothDomain n`. -/
theorem extendedCube_subset_smoothDomain (n : ℕ) : extendedCube n ⊆ smoothDomain n :=
  fun _ hx r ↦ outputProb_pos_of_mem_extendedCube hx r

/-! ### Linear Threshold Estimator and BSC Fact-Checking Stochastic Model -/

/-- Weighted linear threshold estimator `sgn(∑ i, α_i r_i - τ)` returning `±1`. -/
noncomputable def linearThresholdEstimator {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (r : Verdict n) : ℝ :=
  if 0 ≤ inner ℝ α (verdictVec r) - τ then 1 else -1
/-- Definitional unfolding lemma for `linearThresholdEstimator`. -/
theorem linearThresholdEstimator_def {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (r : Verdict n) :
    linearThresholdEstimator α τ r = if 0 ≤ inner ℝ α (verdictVec r) - τ then 1 else -1 := by rfl

/-- Explicit coordinate-sum characterization of `linearThresholdEstimator`. -/
theorem linearThresholdEstimator_eq_ite_sum {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (r : Verdict n) :
    linearThresholdEstimator α τ r =
      if τ ≤ ∑ i : Fin n, α i * signOfBool (r i) then 1 else -1 := by
  rw [linearThresholdEstimator, inner_verdictVec_eq_sum]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (sub_nonneg.1 h1) h2
  · exact absurd (sub_nonneg.2 h2) h1
  · rfl

@[simp, grind =] theorem abs_linearThresholdEstimator_eq_one {n : ℕ}
    (α : EuclideanSpace ℝ (Fin n)) (τ : ℝ) (r : Verdict n) :
    |linearThresholdEstimator α τ r| = 1 := by
  rw [linearThresholdEstimator]; split_ifs <;> norm_num

private lemma unit_weight_sum_eq_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (s : Bool) :
    ENNReal.ofReal (if true = s then 1 - a else a) +
      ENNReal.ofReal (if false = s then 1 - a else a) = 1 := by
  cases s <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
  · rw [← ENNReal.ofReal_add ha0 (sub_nonneg.2 ha1), add_sub_cancel, ENNReal.ofReal_one]
  · rw [← ENNReal.ofReal_add (sub_nonneg.2 ha1) ha0, sub_add_cancel, ENNReal.ofReal_one]

private lemma prod_unit_weight_sum_eq_one {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (s : Bool) :
    (∏ i : Fin n, ∑ b : Bool, ENNReal.ofReal (if b = s then 1 - q i else q i)) = 1 :=
  Finset.prod_eq_one fun i _ ↦ by
    rw [Fintype.sum_bool]; exact unit_weight_sum_eq_one (hq i).1 (hq i).2 s

/-- Multi-agent BSC fact-checking process: an i.i.d. symmetric Rademacher source `S : ℕ → Ω → Bool`
observed through `n` memoryless binary symmetric channels with crossover probabilities
`π ∈ (0, 1)^n`. -/
structure IsBSCFactCheckingProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) (S : ℕ → Ω → Bool)
    (R : ℕ → Ω → Verdict n) : Prop where
  param_mem_openCube : π ∈ openCube n
  measurable_source : ∀ t : ℕ, Measurable (S t)
  measurable_verdict : ∀ t : ℕ, Measurable (R t)
  iIndepFun_pair : iIndepFun (fun t ω ↦ (S t ω, R t ω)) μ
  source_prob : ∀ t : ℕ, ∀ s : Bool, μ {ω | S t ω = s} = 1 / 2
  channel_cond_prob : ∀ t : ℕ, ∀ s : Bool, ∀ r : Verdict n,
    μ ({ω | S t ω = s} ∩ {ω | R t ω = r}) =
      (1 / 2 : ℝ≥0∞) * ∏ i : Fin n, ENNReal.ofReal (if r i = s then 1 - π i else π i)

namespace IsBSCFactCheckingProcess

section Core

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {π : EuclideanSpace ℝ (Fin n)} {S : ℕ → Ω → Bool} {R : ℕ → Ω → Verdict n}

/-- The verdict vector process `{R(t)}_{t ∈ ℕ}` is mutually independent across time. -/
theorem iIndepFun_verdict (h : IsBSCFactCheckingProcess μ π S R) : iIndepFun R μ :=
  h.iIndepFun_pair.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)

/-- The hidden statement label process `{S(t)}_{t ∈ ℕ}` is mutually independent across time. -/
theorem iIndepFun_source (h : IsBSCFactCheckingProcess μ π S R) : iIndepFun S μ :=
  h.iIndepFun_pair.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)

private lemma measure_eq_sum_source_inter (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ)
    {A : Set Ω} (hA : MeasurableSet A) :
    μ A = μ ({ω | S t ω = true} ∩ A) + μ ({ω | S t ω = false} ∩ A) := by
  have hdisj : Disjoint ({ω | S t ω = true} ∩ A) ({ω | S t ω = false} ∩ A) :=
    Set.disjoint_left.2 fun ω ⟨h1, _⟩ ⟨h2, _⟩ ↦ Bool.noConfusion (h1.symm.trans h2)
  have hunion : ({ω | S t ω = true} ∩ A) ∪ ({ω | S t ω = false} ∩ A) = A :=
    Set.ext fun ω ↦ by cases hS : S t ω <;> simp [hS]
  conv_lhs => rw [← hunion]
  exact measure_union hdisj ((h.measurable_source t (measurableSet_singleton false)).inter hA)

private lemma meas_inter_verdict_eq_sum_ennreal
    (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ) (s : Bool) (P : Verdict n → Prop)
    [DecidablePred P] :
    μ ({ω | S t ω = s} ∩ {ω | P (R t ω)}) =
      (1 / 2 : ℝ≥0∞) * ∑ r : Verdict n, if P r then
        ∏ i : Fin n, ENNReal.ofReal (if r i = s then 1 - π i else π i) else 0 := by
  rw [show {ω | S t ω = s} ∩ {ω | P (R t ω)} =
      ⋃ r ∈ Finset.univ.filter P, ({ω | S t ω = s} ∩ {ω | R t ω = r}) by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨hs, hP⟩ ↦ ⟨R t ω, hP, hs, rfl⟩, fun ⟨r, hP, hs, hr⟩ ↦ ⟨hs, hr ▸ hP⟩⟩,
    measure_biUnion_finset]
  · rw [← Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ h.channel_cond_prob t s r
  · intro r₁ _ r₂ _ hne; simp only [Function.onFun, Set.disjoint_left]
    intro ω ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
  · intro r _; exact (h.measurable_source t (measurableSet_singleton s)).inter
      (h.measurable_verdict t (measurableSet_singleton r))

/-- Conditional probability `μ.real ({S t = s} ∩ {R t = r}) / μ.real {S t = s}` equals the product
of the `n` BSC crossover factors. -/
theorem cond_verdict_prob (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ) (s : Bool)
    (r : Verdict n) :
    μ.real ({ω | S t ω = s} ∩ {ω | R t ω = r}) / μ.real {ω | S t ω = s} =
      ∏ i : Fin n, if r i = s then 1 - π i else π i := by
  have hnn : ∀ i : Fin n, 0 ≤ if r i = s then 1 - π i else π i := fun i ↦ by
    obtain ⟨h0, h1⟩ := h.param_mem_openCube i; split_ifs <;> linarith
  rw [measureReal_def, h.channel_cond_prob t s r, ENNReal.toReal_mul,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hnn i),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ hnn i),
    show μ.real {ω | S t ω = s} = 1 / 2 by rw [measureReal_def, h.source_prob t s]; norm_num,
    show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]
  ring

private lemma cond_biInter_verdict (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ) (s : Bool)
    (K : Finset (Fin n)) (sets : Fin n → Set Bool) :
    μ[|{ω | S t ω = s}] (⋂ i ∈ K, (fun ω ↦ R t ω i) ⁻¹' sets i) =
      ∏ i ∈ K, (by classical exact
        (if true ∈ sets i then ENNReal.ofReal (if true = s then 1 - π i else π i) else 0) +
        (if false ∈ sets i then ENNReal.ofReal (if false = s then 1 - π i else π i) else 0)) := by
  classical
  let w : Fin n → Bool → ℝ≥0∞ := fun i b ↦ ENNReal.ofReal (if b = s then 1 - π i else π i)
  have hw : ∀ i, w i true + w i false = 1 :=
    fun i ↦ unit_weight_sum_eq_one (h.param_mem_openCube i).1.le (h.param_mem_openCube i).2.le s
  rw [show {ω | S t ω = s} = S t ⁻¹' {s} from rfl,
    ProbabilityTheory.cond_apply (h.measurable_source t (measurableSet_singleton s))]
  rw [show S t ⁻¹' {s} = {ω | S t ω = s} from rfl, h.source_prob t s,
    show (⋂ i ∈ K, (fun ω ↦ R t ω i) ⁻¹' sets i) =
      {ω | ∀ i : Fin n, (i ∈ K → R t ω i ∈ sets i)} by ext ω; simp,
    meas_inter_verdict_eq_sum_ennreal h t s (fun r ↦ ∀ i, i ∈ K → r i ∈ sets i),
    ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul,
    sum_prod_filter w (fun i b ↦ i ∈ K → b ∈ sets i),
    ← Finset.prod_filter_not_mul_prod_filter Finset.univ (· ∈ K),
    Finset.prod_eq_one (fun i hi ↦ by simp only [(Finset.mem_filter.1 hi).2]; exact hw i),
    one_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [hi, w]

/-- Conditioned on `S(t) = s`, the coordinate verdicts `{R_i(t)}_{i=0}^{n-1}` are mutually
independent. -/
theorem cond_iIndepFun_coord (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ) (s : Bool) :
    iIndepFun (fun i : Fin n ↦ fun ω ↦ R t ω i) (μ[|{ω | S t ω = s}]) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro J sets _
  rw [cond_biInter_verdict h t s J sets]
  exact Finset.prod_congr rfl fun i _ ↦ by simpa using (cond_biInter_verdict h t s {i} sets).symm

/-- Extended nonnegative marginal probability of coordinate `R_i(t) = b` equals `1 / 2`. -/
theorem coord_marginal_eq_half_ennreal (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ)
    (i : Fin n) (b : Bool) : μ {ω | R t ω i = b} = 1 / 2 := by
  classical
  have hm : MeasurableSet {ω | R t ω i = b} :=
    (measurable_pi_apply i).comp (h.measurable_verdict t) (measurableSet_singleton b)
  rw [measure_eq_sum_source_inter h t hm]
  have h_branch (s : Bool) : μ ({ω | S t ω = s} ∩ {ω | R t ω i = b}) =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (if s = b then 1 - π i else π i) := by
    rw [show {ω | S t ω = s} ∩ {ω | R t ω i = b} =
        {ω | S t ω = s} ∩ {ω | ∀ k : Fin n, k = i → R t ω k = b} by ext ω; simp,
      meas_inter_verdict_eq_sum_ennreal h t s (fun r ↦ ∀ k, k = i → r k = b),
      sum_prod_filter (fun k c ↦ ENNReal.ofReal (if c = s then 1 - π k else π k))
        (fun k c ↦ k = i → c = b), Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
    · cases s <;> cases b <;> simp
    · intro k _ hki
      rw [ite_eq_left (fun e ↦ absurd e hki), ite_eq_left (fun e ↦ absurd e hki)]
      exact unit_weight_sum_eq_one (h.param_mem_openCube k).1.le (h.param_mem_openCube k).2.le s
  rw [h_branch true, h_branch false, ← mul_add,
    unit_weight_sum_eq_one (h.param_mem_openCube i).1.le (h.param_mem_openCube i).2.le b, mul_one]

/-- Each agent's verdict `R_i(t)` has the symmetric Rademacher distribution
(`μ.real {ω | R t ω i = b} = 1 / 2`). -/
theorem coord_marginal_eq_half (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ)
    (i : Fin n) (b : Bool) : μ.real {ω | R t ω i = b} = 1 / 2 := by
  rw [measureReal_def, h.coord_marginal_eq_half_ennreal t i b]; norm_num

/-- Extended nonnegative marginal probability of `R(t) = r` equals
`ENNReal.ofReal (outputProb π r)`. -/
theorem verdict_prob_eq_outputProb_ennreal (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ)
    (r : Verdict n) : μ {ω | R t ω = r} = ENNReal.ofReal (outputProb π r) := by
  have hm : MeasurableSet {ω | R t ω = r} := h.measurable_verdict t (measurableSet_singleton r)
  rw [measure_eq_sum_source_inter h t hm,
    h.channel_cond_prob t true r, h.channel_cond_prob t false r]
  have h_prod (s : Bool) : (∏ i : Fin n, ENNReal.ofReal (if r i = s then 1 - π i else π i)) =
      ENNReal.ofReal (if s then posBranchProb r π else negBranchProb r π) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by
      obtain ⟨h0, h1⟩ := h.param_mem_openCube i; split_ifs <;> linarith]
    congr 1; cases s <;> refine Finset.prod_congr rfl fun i _ ↦ by cases r i <;> rfl
  have hcl := openCube_subset_closedCube n h.param_mem_openCube
  rw [h_prod true, h_prod false]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two]; simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (posBranchProb_nonneg_of_mem_closedCube hcl r))
      (mul_nonneg (by norm_num) (negBranchProb_nonneg_of_mem_closedCube hcl r))]
  congr 1; simp [outputProb]; ring

/-- The marginal distribution of `R(t)` is `outputProb π`. -/
theorem verdict_prob_eq_outputProb (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ)
    (r : Verdict n) : μ.real {ω | R t ω = r} = outputProb π r := by
  rw [measureReal_def, h.verdict_prob_eq_outputProb_ennreal t r,
    ENNReal.toReal_ofReal (outputProb_nonneg_of_mem_closedCube
      (openCube_subset_closedCube n h.param_mem_openCube) r)]

/-- The pushforward measure of `R(t)` under `μ` equals `outputMeasure π`. -/
theorem map_verdict_eq_outputMeasure (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ) :
    μ.map (R t) = outputMeasure π (openCube_subset_closedCube n h.param_mem_openCube) := by
  refine Measure.ext_of_singleton fun r ↦ ?_
  rw [Measure.map_apply (h.measurable_verdict t) (measurableSet_singleton r),
    outputMeasure_singleton]
  exact h.verdict_prob_eq_outputProb_ennreal t r

/-- Unconditional expectation of `ψ (R t ω)` equals the finite weighted sum against
`outputProb π`. -/
theorem integral_verdict_comp (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ψ : Verdict n → E) :
    ∫ ω, ψ (R t ω) ∂μ = ∑ r : Verdict n, outputProb π r • ψ r := by
  let term : Verdict n → Ω → E := fun r ↦ (R t ⁻¹' {r}).indicator (fun _ ↦ ψ r)
  have h_int : ∀ r : Verdict n, Integrable (term r) μ :=
    fun r ↦ (integrable_const (ψ r)).indicator (h.measurable_verdict t (measurableSet_singleton r))
  have h_sum : ∀ s : Finset (Verdict n),
      Integrable (∑ r ∈ s, term r) μ ∧ ∫ ω, (∑ r ∈ s, term r) ω ∂μ = ∑ r ∈ s, ∫ ω, term r ω ∂μ :=
    fun s ↦ by
      induction s using Finset.induction_on with
      | empty => exact ⟨integrable_zero _ _ _, by simp⟩
      | insert r s hr ih =>
        simp only [Finset.sum_insert hr]
        refine ⟨(h_int r).add ih.1, ?_⟩
        rw [Pi.add_def, integral_add (h_int r) ih.1, ih.2]
  rw [show (fun ω ↦ ψ (R t ω)) = ∑ r : Verdict n, term r from funext fun ω ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (R t ω) (Finset.mem_univ (R t ω))] <;>
      simp +contextual [term, eq_comm], (h_sum Finset.univ).2]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_indicator (h.measurable_verdict t (measurableSet_singleton r)), setIntegral_const]
  congr 1; exact h.verdict_prob_eq_outputProb t r

/-- The verdict `R(t + 1)` is independent of the past σ-algebra generated by `{R(k) : k ≤ t}`. -/
theorem indep_verdict_past (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ) :
    Indep (MeasurableSpace.comap (R (t + 1)) inferInstance)
      (⨆ k ≤ t, MeasurableSpace.comap (R k) inferInstance) μ := by
  have hind := indep_iSup_of_disjoint (fun k ↦ (h.measurable_verdict k).comap_le)
    h.iIndepFun_verdict.iIndep (S := {t + 1}) (T := {k | k ≤ t})
    (Set.disjoint_left.2 fun k hk1 hk2 ↦ by
      rw [Set.mem_singleton_iff] at hk1; subst hk1; exact Nat.not_succ_le_self t hk2)
  rwa [_root_.iSup_singleton] at hind

end Core

section CondExp

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {π : EuclideanSpace ℝ (Fin n)} {S : ℕ → Ω → Bool} {R : ℕ → Ω → Verdict n}

/-- Conditional expectation of `ψ ∘ R t` given any independent sub-σ-algebra `m ≤ mΩ`. -/
theorem condExp_comp (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ) (hm : m ≤ mΩ)
    (hind : Indep (MeasurableSpace.comap (R t) inferInstance) m μ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ψ : Verdict n → E) :
    μ[fun ω ↦ ψ (R t ω) | m] =ᵐ[μ] fun _ ↦ ∑ r : Verdict n, outputProb π r • ψ r := by
  have hsm : StronglyMeasurable[MeasurableSpace.comap (R t) inferInstance] (fun ω ↦ ψ (R t ω)) := by
    have hsum : ∀ s : Finset (Verdict n),
        StronglyMeasurable[MeasurableSpace.comap (R t) inferInstance]
          (fun ω ↦ ∑ r ∈ s, Set.indicator {r} (fun _ ↦ ψ r) (R t ω)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => exact stronglyMeasurable_zero
      | insert r s hr ih =>
        simp only [Finset.sum_insert hr]
        exact ((stronglyMeasurable_const.indicator (measurableSet_singleton r)).comp_measurable
          (comap_measurable (R t))).add ih
    convert hsum Finset.univ using 1; ext ω
    rw [Finset.sum_eq_single_of_mem (R t ω) (Finset.mem_univ (R t ω))] <;>
      simp +contextual [eq_comm]
  filter_upwards [condExp_indep_eq (h.measurable_verdict t).comap_le hm hsm hind] with ω hω
  simpa [h.integral_verdict_comp t ψ] using hω

/-- Conditional expectation of `F (R t ω) (Z ω)` given an independent sub-σ-algebra `m ≤ mΩ` when
`Z` is `m`-measurable. -/
theorem condExp_eval_comp (h : IsBSCFactCheckingProcess μ π S R) (t : ℕ) (hm : m ≤ mΩ)
    (hind : Indep (MeasurableSpace.comap (R t) inferInstance) m μ)
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Verdict n → X → E) {Z : Ω → X} (hZ : Measurable[m] Z)
    (hF_sm : ∀ r, StronglyMeasurable (F r))
    (hF_int : ∀ r, Integrable (fun ω ↦ F r (Z ω)) μ) :
    μ[fun ω ↦ F (R t ω) (Z ω) | m] =ᵐ[μ]
      fun ω ↦ ∑ r : Verdict n, outputProb π r • F r (Z ω) := by
  let term : Verdict n → Ω → E :=
    fun r ω ↦ (R t ⁻¹' {r}).indicator (fun _ ↦ (1 : ℝ)) ω • F r (Z ω)
  have h_int : ∀ r : Verdict n, Integrable (term r) μ := fun r ↦ by
    rw [show term r = (R t ⁻¹' {r}).indicator (fun ω ↦ F r (Z ω)) from
      funext fun ω ↦ by by_cases hω : ω ∈ R t ⁻¹' {r} <;> simp [term, hω]]
    exact (hF_int r).indicator (h.measurable_verdict t (measurableSet_singleton r))
  have h_each : ∀ r : Verdict n,
      μ[term r | m] =ᵐ[μ] fun ω ↦ outputProb π r • F r (Z ω) := fun r ↦ by
    have h_ce : μ[(R t ⁻¹' {r}).indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
        fun _ ↦ outputProb π r := by
      filter_upwards [h.condExp_comp t hm hind (Set.indicator {r} fun _ ↦ (1 : ℝ))] with ω hω
      have h_ind : (R t ⁻¹' {r}).indicator (fun _ ↦ (1 : ℝ)) =
          fun ω ↦ Set.indicator {r} (fun _ ↦ (1 : ℝ)) (R t ω) := rfl
      rw [h_ind, hω, Finset.sum_eq_single_of_mem r (Finset.mem_univ r)] <;>
        simp +contextual [eq_comm]
    filter_upwards [condExp_smul_of_aestronglyMeasurable_right
      ((integrable_const (1 : ℝ)).indicator (h.measurable_verdict t (measurableSet_singleton r)))
      (h_int r) ((hF_sm r).comp_measurable hZ).aestronglyMeasurable, h_ce] with ω hp hc
    change μ[((R t ⁻¹' {r}).indicator fun _ ↦ (1 : ℝ)) • fun ω ↦ F r (Z ω) | m] ω =
      outputProb π r • F r (Z ω)
    rw [hp]
    change μ[(R t ⁻¹' {r}).indicator (fun _ ↦ (1 : ℝ)) | m] ω • F r (Z ω) =
      outputProb π r • F r (Z ω)
    rw [hc]
  have h_sum : ∀ s : Finset (Verdict n),
      Integrable (∑ r ∈ s, term r) μ ∧ μ[∑ r ∈ s, term r | m] =ᵐ[μ] ∑ r ∈ s, μ[term r | m] :=
    fun s ↦ by
      induction s using Finset.induction_on with
      | empty => exact ⟨integrable_zero _ _ _, by simp⟩
      | insert r s hr ih =>
        simp only [Finset.sum_insert hr]
        refine ⟨(h_int r).add ih.1, ?_⟩
        filter_upwards [condExp_add (h_int r) ih.1 m, ih.2] with ω h1 h2
        simp only [Pi.add_apply, Finset.sum_apply] at h1 h2 ⊢; rw [h1, h2]
  have h_eq : (fun ω ↦ F (R t ω) (Z ω)) = ∑ r : Verdict n, term r := funext fun ω ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (R t ω) (Finset.mem_univ (R t ω))] <;>
      simp +contextual [term, eq_comm]
  rw [h_eq]
  filter_upwards [(h_sum Finset.univ).2, ae_all_iff.2 h_each] with ω hs hω
  simp only [Finset.sum_apply] at hs ⊢; rw [hs]; exact Finset.sum_congr rfl fun r _ ↦ hω r

end CondExp

end IsBSCFactCheckingProcess

private noncomputable def stepBSCPMF (n : ℕ) (π : EuclideanSpace ℝ (Fin n)) :
    PMF (Bool × Verdict n) :=
  let q : Fin n → ℝ := fun i ↦ max 0 (min 1 (π i))
  have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun i ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  PMF.ofFintype (fun p : Bool × Verdict n ↦
    (1 / 2 : ℝ≥0∞) * ∏ i : Fin n, ENNReal.ofReal (if p.2 i = p.1 then 1 - q i else q i)) <| by
    rw [Fintype.sum_prod_type]
    have h_inner (s : Bool) : (∑ r : Verdict n, (1 / 2 : ℝ≥0∞) *
        ∏ i : Fin n, ENNReal.ofReal (if r i = s then 1 - q i else q i)) = 1 / 2 := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum
        (fun (i : Fin n) (b : Bool) ↦ ENNReal.ofReal (if b = s then 1 - q i else q i)),
        prod_unit_weight_sum_eq_one hq s, mul_one]
    rw [Fintype.sum_bool, h_inner true, h_inner false]; exact ENNReal.add_halves 1

private lemma stepBSCPMF_apply_of_mem_openCube {n : ℕ} {π : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ openCube n) (s : Bool) (r : Verdict n) :
    stepBSCPMF n π (s, r) =
      (1 / 2 : ℝ≥0∞) * ∏ i : Fin n, ENNReal.ofReal (if r i = s then 1 - π i else π i) := by
  rw [stepBSCPMF, PMF.ofFintype_apply]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by
    dsimp only; rw [min_eq_right (hπ i).2.le, max_eq_right (hπ i).1.le]

/-- Canonical infinite-product probability measure on `ℕ → Bool × Verdict n` realizing the
multi-agent BSC fact-checking process with crossover probabilities `π`. -/
noncomputable def canonicalBSCMeasure (n : ℕ) (π : EuclideanSpace ℝ (Fin n)) :
    Measure (ℕ → Bool × Verdict n) :=
  Measure.infinitePi (fun _ : ℕ ↦ (stepBSCPMF n π).toMeasure)
instance instIsProbabilityMeasureCanonicalBSCMeasure (n : ℕ)
    (π : EuclideanSpace ℝ (Fin n)) : IsProbabilityMeasure (canonicalBSCMeasure n π) := by
  rw [canonicalBSCMeasure]; infer_instance

/-- Joint non-vacuity: for every `n : ℕ` and `π ∈ openCube n`, the coordinate projections on
`(ℕ → Bool × Verdict n, canonicalBSCMeasure n π)` form a valid `IsBSCFactCheckingProcess`. -/
theorem isBSCFactCheckingProcess_canonicalBSCMeasure {n : ℕ} {π : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ openCube n) :
    IsBSCFactCheckingProcess (canonicalBSCMeasure n π) π
      (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2) where
  param_mem_openCube := hπ
  measurable_source t := measurable_fst.comp (measurable_pi_apply t)
  measurable_verdict t := measurable_snd.comp (measurable_pi_apply t)
  iIndepFun_pair := iIndepFun_infinitePi fun _ ↦ measurable_id
  source_prob t s := by
    rw [show {ω : ℕ → Bool × Verdict n | (ω t).1 = s} =
        (fun ω ↦ ω t) ⁻¹' {p | p.1 = s} from rfl,
      ← Measure.map_apply (measurable_pi_apply t) MeasurableSet.of_discrete,
      canonicalBSCMeasure, Measure.infinitePi_map_eval, PMF.toMeasure_apply_fintype,
      show (∑ p : Bool × Verdict n, {p' : Bool × Verdict n | p'.1 = s}.indicator
          (stepBSCPMF n π) p) = ∑ r : Verdict n, stepBSCPMF n π (s, r) by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem s (Finset.mem_univ s)] <;>
          simp +contextual [eq_comm]]
    simp_rw [stepBSCPMF_apply_of_mem_openCube hπ s, ← Finset.mul_sum, ← Fintype.prod_sum
      (fun (i : Fin n) (b : Bool) ↦ ENNReal.ofReal (if b = s then 1 - π i else π i)),
      prod_unit_weight_sum_eq_one (fun i ↦ ⟨(hπ i).1.le, (hπ i).2.le⟩) s, mul_one]
  channel_cond_prob t s r := by
    rw [show {ω : ℕ → Bool × Verdict n | (ω t).1 = s} ∩ {ω | (ω t).2 = r} =
        (fun ω ↦ ω t) ⁻¹' {(s, r)} by ext ω; simp [Prod.ext_iff],
      ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton (s, r)),
      canonicalBSCMeasure, Measure.infinitePi_map_eval, PMF.toMeasure_apply_singleton _ (s, r)
        (measurableSet_singleton (s, r)), stepBSCPMF_apply_of_mem_openCube hπ s r]

end Papers.arxiv_2503_02116
