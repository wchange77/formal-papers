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

public import Papers.arxiv_2503_02116.Model

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Indistinguishable Parameters, Mean-Field Vector Field, and Equilibrium Sets

Formalization in Lean 4 under standard Lean axioms of the indistinguishable parameter set
characterization, online likelihood-ratio update field, mean-field ODE vector field, hyperbolic
representations, unprojected online estimator recursion, and interior and boundary equilibrium sets
from Verma, Mohajer, and Touri, "Multi-Agent Fact Checking" (`arXiv:2503.02116v1`).

## Main declarations

`indistinguishableSet`, `indistinguishableSet_eq_pair`, `likelihoodRatio`, `labelEstimate`,
`likelihoodRatioFactor`, `stochasticUpdateField`, `meanField`, `logOddsVec`, `smoothUpdateField`,
`smoothMeanField`, `contDiffOn_smoothUpdateField`, `contDiffOn_smoothMeanField`,
`outputProb_eq_cosh_mul_prod_sqrt`, `stochasticUpdateField_eq_tanh`,
`abs_stochasticUpdateField_le_one`, `abs_meanField_le_one`,
`add_smul_stochasticUpdateField_mem_openCube`, `add_smul_stochasticUpdateField_mem_extendedCube`,
`onlineEstimator`, `onlineEstimator_mem_openCube`, `agreementProb`, `interiorEquilibriumSet`,
`boundaryEquilibriumPoint`, `boundaryEquilibriumSet`, `equilibriumSet`.

## Source correspondence

* Section 2, Problem 1, Eq. (2), and Lemma 1: `indistinguishableSet`,
  `indistinguishableSet_eq_pair`.
* Sections 3–3.1 & 5.1, Eqs. (3)–(10), Lemma 3, and Eqs. (15)–(16): `likelihoodRatio`,
  `labelEstimate`, `likelihoodRatioFactor`, `stochasticUpdateField`, `meanField`, `onlineEstimator`,
  `smoothUpdateField`, `smoothMeanField`, `logOddsVec`, `outputProb_eq_cosh_mul_prod_sqrt`,
  `stochasticUpdateField_eq_tanh`.
* Section 4, Eq. (13): `agreementProb`, `interiorEquilibriumSet`,
  `boundaryEquilibriumPoint`, `boundaryEquilibriumSet`, `equilibriumSet`.

## Formalization Notes

None.
-/

public section

open Filter Finset Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2503_02116

private lemma piLp_sum_apply {ι α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ ι) (i : ι) : (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by simp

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
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h]
        exact (Finset.prod_congr rfl fun i _ ↦ by
          convert ite_eq_left_iff.mpr fun h ↦ absurd (hP i) h).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP]; push Not at hP; obtain ⟨i, hi⟩ := hP
        exact (Finset.prod_eq_zero (Finset.mem_univ i)
          (by convert ite_eq_right_iff.mpr fun h ↦ absurd h hi)).symm
  rw [h1, ← Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦ if P i b then w i b else 0)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]; refine congrArg₂ (· + ·) (by congr 1) (by congr 1)

private lemma convex_comb_mem_Ioo_of_left_mem_Ioo {x y a b : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < a * x + b * y ∧ a * x + b * y < 1 :=
  ⟨add_pos_of_pos_of_nonneg (mul_pos ha hx0) (mul_nonneg hb hy0), by nlinarith⟩

/-! ### Indistinguishable Parameter Set and Characterization -/

/-- Set of parameters `x ∈ openCube n` inducing `outputProb x = outputProb π`. -/
def indistinguishableSet {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ openCube n | ∀ r : Verdict n, outputProb x r = outputProb π r}
/-- Definitional unfolding lemma for `indistinguishableSet`. -/
theorem indistinguishableSet_def {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) :
    indistinguishableSet π =
      {x ∈ openCube n | ∀ r : Verdict n, outputProb x r = outputProb π r} := by rfl
@[simp, grind =] theorem mem_indistinguishableSet_iff {n : ℕ}
    {π x : EuclideanSpace ℝ (Fin n)} :
    x ∈ indistinguishableSet π ↔
      x ∈ openCube n ∧ ∀ r : Verdict n, outputProb x r = outputProb π r := by rfl

/-- Every `π ∈ openCube n` belongs to `indistinguishableSet π`. -/
theorem self_mem_indistinguishableSet {n : ℕ} {π : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ openCube n) : π ∈ indistinguishableSet π := ⟨hπ, fun _ ↦ rfl⟩

/-- For `π ∈ openCube n`, the flipped parameter `1 - π` belongs to `indistinguishableSet π`. -/
theorem one_sub_mem_indistinguishableSet {n : ℕ} {π : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ openCube n) :
    (WithLp.toLp 2 fun i ↦ 1 - π i) ∈ indistinguishableSet π :=
  ⟨mem_openCube_iff.2 fun i ↦
    ⟨sub_pos.2 (mem_openCube_iff.1 hπ i).2, sub_lt_self 1 (mem_openCube_iff.1 hπ i).1⟩,
    fun r ↦ outputProb_one_sub π r⟩

private lemma sum_branch_filter_pair {n : ℕ} (f : Fin n → Bool → ℝ)
    (hf1 : ∀ k, f k true + f k false = 1) {i j : Fin n} (hij : i ≠ j) :
    (∑ r : Verdict n, if r i = true ∧ r j = true then ∏ k : Fin n, f k (r k) else 0) =
      f i true * f j true := by
  classical
  let P : Fin n → Bool → Prop := fun k b ↦ (k = i → b = true) ∧ (k = j → b = true)
  simp_rw [show ∀ r : Verdict n, (r i = true ∧ r j = true) ↔ ∀ k, P k (r k) from fun r ↦
    ⟨fun ⟨hi, hj⟩ k ↦ ⟨fun hki ↦ hki ▸ hi, fun hkj ↦ hkj ▸ hj⟩, fun h ↦ ⟨(h i).1 rfl, (h j).2 rfl⟩⟩,
    sum_prod_filter f P]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
    show (if P i true then f i true else 0) + (if P i false then f i false else 0) =
      f i true by simp [P],
    show (if P j true then f j true else 0) + (if P j false then f j false else 0) =
      f j true by simp [P],
    Finset.prod_eq_one fun k hk ↦ by
      simp [P, (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1, (Finset.mem_erase.1 hk).1, hf1 k],
    mul_one]

/-- Marginal probability that distinct agents `i` and `j` both output `true` under
`outputProb x`. -/
theorem sum_outputProb_filter_pair {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    (∑ r ∈ Finset.univ.filter (fun r : Verdict n ↦ r i = true ∧ r j = true), outputProb x r) =
      (x i * x j + (1 - x i) * (1 - x j)) / 2 := by
  have hpos := sum_branch_filter_pair (fun k b ↦ if b then 1 - x k else x k) (fun _ ↦ by simp) hij
  have hneg := sum_branch_filter_pair (fun k b ↦ if b then x k else 1 - x k) (fun _ ↦ by simp) hij
  rw [Finset.sum_filter,
    show (∑ r : Verdict n, if r i = true ∧ r j = true then outputProb x r else 0) =
      ((∑ r : Verdict n, if r i = true ∧ r j = true then posBranchProb r x else 0) +
        (∑ r : Verdict n, if r i = true ∧ r j = true then negBranchProb r x else 0)) / 2 by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [outputProb_def]; split_ifs <;> ring]
  simp only [posBranchProb_def, negBranchProb_def, ↓reduceIte] at hpos hneg ⊢
  rw [hpos, hneg, add_comm]

private lemma exists_two_distinct_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∃ j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  by_cases hi0 : i.val = 0
  · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff, hi0]
  · by_cases hi1 : i.val = 1
    · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff, hi1]
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
        fun h ↦ hi0 (congrArg Fin.val h), fun h ↦ hi1 (congrArg Fin.val h), by simp [Fin.ext_iff]⟩

/-- For `n ≥ 3`, `π ∈ openCube n`, and `π_i ≠ 1 / 2` for all `i`, the indistinguishable parameter
set `indistinguishableSet π` consists solely of `π` and `1 - π`. -/
theorem indistinguishableSet_eq_pair {n : ℕ} (hn : 3 ≤ n) {π : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ openCube n) (hπ_half : ∀ i : Fin n, π i ≠ 1 / 2) :
    indistinguishableSet π = {π, WithLp.toLp 2 fun i ↦ 1 - π i} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hg⟩
    let u : Fin n → ℝ := fun i ↦ 1 / 2 - x i
    let v : Fin n → ℝ := fun i ↦ 1 / 2 - π i
    have hv_ne : ∀ i : Fin n, v i ≠ 0 := fun i ↦ sub_ne_zero.2 (hπ_half i).symm
    have huv_pair : ∀ i j : Fin n, i ≠ j → u i * u j = v i * v j := fun i j hij ↦ by
      have heq := Finset.sum_congr
        (rfl : Finset.univ.filter (fun r : Verdict n ↦ r i = true ∧ r j = true) = _) fun r _ ↦ hg r
      rw [sum_outputProb_filter_pair x hij, sum_outputProb_filter_pair π hij] at heq
      dsimp [u, v]; linarith
    have huv_pm : ∀ i : Fin n, u i = v i ∨ u i = -v i := fun i ↦ by
      obtain ⟨j, k, hij, hik, hjk⟩ := exists_two_distinct_ne hn i
      exact sq_eq_sq_iff_eq_or_eq_neg.1 (mul_right_cancel₀ (mul_ne_zero (hv_ne j) (hv_ne k)) (by
        calc u i ^ 2 * (v j * v k) = u i ^ 2 * (u j * u k) := by rw [huv_pair j k hjk]
          _ = (u i * u j) * (u i * u k) := by ring
          _ = (v i * v j) * (v i * v k) := by rw [huv_pair i j hij, huv_pair i k hik]
          _ = v i ^ 2 * (v j * v k) := by ring))
    by_cases h_all : ∀ i : Fin n, u i = v i
    · left; ext i; have hi := h_all i; dsimp [u, v] at hi; linarith
    · right; push Not at h_all; obtain ⟨i₀, hi₀⟩ := h_all
      have hi₀_neg : u i₀ = -v i₀ := (huv_pm i₀).resolve_left hi₀
      ext i; suffices u i = -v i by dsimp [u, v] at this; linarith
      by_cases hii₀ : i = i₀
      · exact hii₀ ▸ hi₀_neg
      · refine (huv_pm i).resolve_left fun hi_pos ↦ ?_
        have hprod : u i * u i₀ = v i * v i₀ := huv_pair i i₀ hii₀
        rw [hi_pos, hi₀_neg] at hprod
        rcases mul_eq_zero.1 (by linarith : v i * v i₀ = 0) with h | h <;> exact absurd h (hv_ne _)
  · rintro (rfl | rfl)
    · exact self_mem_indistinguishableSet hπ
    · exact one_sub_mem_indistinguishableSet hπ

/-! ### Likelihood Ratio, Update Vector Field, Mean-Field ODE, and Hyperbolic Form -/

/-- Likelihood ratio `L(r, x) = ∏ i, (x_i / (1 - x_i))^{r_i}` between `S = -1` and `S = +1`. -/
noncomputable def likelihoodRatio {n : ℕ} (r : Verdict n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, (x i / (1 - x i)) ^ signOfBool (r i)
/-- Definitional unfolding lemma for `likelihoodRatio`. -/
theorem likelihoodRatio_def {n : ℕ} (r : Verdict n) (x : EuclideanSpace ℝ (Fin n)) :
    likelihoodRatio r x = ∏ i : Fin n, (x i / (1 - x i)) ^ signOfBool (r i) := by rfl

/-- Product form of `likelihoodRatio` without real powers. -/
theorem likelihoodRatio_eq_prod_ite {n : ℕ} (r : Verdict n) (x : EuclideanSpace ℝ (Fin n)) :
    likelihoodRatio r x = ∏ i : Fin n, if r i then x i / (1 - x i) else (1 - x i) / x i := by
  rw [likelihoodRatio]
  exact Finset.prod_congr rfl fun i _ ↦ by cases r i <;> simp [Real.rpow_neg_one, inv_div]

/-- On `openCube n`, `likelihoodRatio r x` equals `negBranchProb r x / posBranchProb r x`. -/
theorem likelihoodRatio_eq_div_of_mem_openCube {n : ℕ} {r : Verdict n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openCube n) :
    likelihoodRatio r x = negBranchProb r x / posBranchProb r x := by
  rw [likelihoodRatio, negBranchProb_def, posBranchProb_def, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨hx0, hx1⟩ := mem_openCube_iff.1 hx i
  have hpos : 0 < x i / (1 - x i) := div_pos hx0 (sub_pos.2 hx1)
  cases r i
  · rw [signOfBool_false, Real.rpow_def_of_pos hpos, mul_neg_one, Real.exp_neg, Real.exp_log hpos,
      inv_div]; rfl
  · rw [signOfBool_true, Real.rpow_def_of_pos hpos, mul_one, Real.exp_log hpos]; rfl

/-- On `openCube n`, `likelihoodRatio r x` is strictly positive. -/
theorem likelihoodRatio_pos_of_mem_openCube {n : ℕ} {r : Verdict n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openCube n) : 0 < likelihoodRatio r x := by
  rw [likelihoodRatio_eq_div_of_mem_openCube hx]
  exact div_pos (negBranchProb_pos_of_mem_openCube hx r) (posBranchProb_pos_of_mem_openCube hx r)

/-- Binary statement label estimate `2 * I_{L < 1} - 1` (`+1` if `L < 1`, `-1` if `L ≥ 1`). -/
noncomputable def labelEstimate (L : ℝ) : ℝ := if L < 1 then 1 else -1
/-- Definitional unfolding lemma for `labelEstimate`. -/
theorem labelEstimate_def (L : ℝ) : labelEstimate L = if L < 1 then 1 else -1 := by rfl

/-- Indicator-algebra form `2 * I_{L < 1} - 1` of `labelEstimate`. -/
theorem labelEstimate_eq_two_mul_sub_one (L : ℝ) :
    labelEstimate L = 2 * (if L < 1 then (1 : ℝ) else 0) - 1 := by
  rw [labelEstimate]; split_ifs <;> norm_num

/-- Extended likelihood-ratio factor `(L(r, x) - 1) / (L(r, x) + 1)` on `extendedCube n`. -/
noncomputable def likelihoodRatioFactor {n : ℕ} (r : Verdict n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : ∃ i : Fin n, x i = 0 ∨ x i = 1 then
    let i := Classical.choose h; if r i = decide (x i = 0) then -1 else 1
  else (likelihoodRatio r x - 1) / (likelihoodRatio r x + 1)
/-- Definitional unfolding lemma for `likelihoodRatioFactor`. -/
theorem likelihoodRatioFactor_def {n : ℕ} (r : Verdict n) (x : EuclideanSpace ℝ (Fin n)) :
    likelihoodRatioFactor r x =
      if h : ∃ i : Fin n, x i = 0 ∨ x i = 1 then
        let i := Classical.choose h; if r i = decide (x i = 0) then -1 else 1
      else (likelihoodRatio r x - 1) / (likelihoodRatio r x + 1) := by rfl

/-- On `openCube n`, `likelihoodRatioFactor r x` equals `(L(r, x) - 1) / (L(r, x) + 1)`. -/
theorem likelihoodRatioFactor_eq_of_mem_openCube {n : ℕ} {r : Verdict n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openCube n) :
    likelihoodRatioFactor r x = (likelihoodRatio r x - 1) / (likelihoodRatio r x + 1) := by
  rw [likelihoodRatioFactor]
  exact dite_eq_right_iff.mpr fun ⟨i, hi⟩ ↦ by
    obtain ⟨hx0, hx1⟩ := mem_openCube_iff.1 hx i
    rcases hi with h0 | h1 <;> linarith

/-- On `boundarySetAt n i`, `likelihoodRatioFactor r x` equals `-1` if `r i = decide (x i = 0)` and
`+1` otherwise. -/
theorem likelihoodRatioFactor_eq_of_mem_boundarySetAt {n : ℕ} {i : Fin n} {r : Verdict n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundarySetAt n i) :
    likelihoodRatioFactor r x = if r i = decide (x i = 0) then -1 else 1 := by
  obtain ⟨hxi, hx_other⟩ := mem_boundarySetAt_iff.1 hx
  have hex : ∃ k : Fin n, x k = 0 ∨ x k = 1 := ⟨i, hxi⟩
  rw [likelihoodRatioFactor, dite_eq_left hex]
  have hchoose : Classical.choose hex = i := by
    by_contra hne; obtain ⟨h0, h1⟩ := hx_other (Classical.choose hex) hne
    rcases Classical.choose_spec hex with hc | hc <;> linarith
  simp [hchoose]

/-- On `extendedCube n`, `likelihoodRatioFactor r x` agrees with the smooth rational expression
`(negBranchProb r x - posBranchProb r x) / (2 * outputProb x r)`. -/
theorem likelihoodRatioFactor_eq_div_of_mem_extendedCube {n : ℕ} {r : Verdict n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extendedCube n) :
    likelihoodRatioFactor r x =
      (negBranchProb r x - posBranchProb r x) / (2 * outputProb x r) := by
  rw [show 2 * outputProb x r = posBranchProb r x + negBranchProb r x by rw [outputProb_def]; ring]
  rcases mem_extendedCube_iff.1 hx with hx_open | hx_bd
  · have hp : 0 < posBranchProb r x := posBranchProb_pos_of_mem_openCube hx_open r
    rw [likelihoodRatioFactor_eq_of_mem_openCube hx_open,
      likelihoodRatio_eq_div_of_mem_openCube hx_open]
    field_simp; ring
  · obtain ⟨i, hxi⟩ := mem_boundarySet_iff.1 hx_bd
    obtain ⟨_, hxi_other⟩ := mem_boundarySetAt_iff.1 hxi
    rw [likelihoodRatioFactor_eq_of_mem_boundarySetAt hxi,
      posBranchProb_eq_of_mem_boundarySetAt hxi, negBranchProb_eq_of_mem_boundarySetAt hxi]
    have hp : ∀ b : Bool, 0 < ∏ k ∈ Finset.univ.erase i, if r k = b then 1 - x k else x k :=
      fun b ↦ Finset.prod_pos fun k hk ↦ by
        obtain ⟨h0, h1⟩ := hxi_other k (Finset.ne_of_mem_erase hk)
        cases r k <;> cases b <;> simp [h0, sub_pos.2 h1]
    by_cases hcond : r i = decide (x i = 0)
    · have h := hp true; simp only [hcond, ↓reduceIte, zero_sub, add_zero] at h ⊢; field_simp
    · have h : 0 < ∏ k ∈ Finset.univ.erase i, if r k = true then x k else 1 - x k := by
        convert hp false using 2 with k _; cases r k <;> rfl
      simp only [hcond, ↓reduceIte, sub_zero, zero_add]; field_simp

/-- Stochastic update vector field `f̃(r, x)` on `extendedCube n`. -/
noncomputable def stochasticUpdateField {n : ℕ} (r : Verdict n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (1 + likelihoodRatioFactor r x * signOfBool (r i)) / 2 - x i
/-- Definitional unfolding lemma for `stochasticUpdateField`. -/
theorem stochasticUpdateField_def {n : ℕ} (r : Verdict n) (x : EuclideanSpace ℝ (Fin n)) :
    stochasticUpdateField r x =
      WithLp.toLp 2 fun i ↦ (1 + likelihoodRatioFactor r x * signOfBool (r i)) / 2 - x i := by rfl
@[simp, grind =] theorem stochasticUpdateField_apply {n : ℕ} (r : Verdict n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    stochasticUpdateField r x i =
      (1 + likelihoodRatioFactor r x * signOfBool (r i)) / 2 - x i := by rfl

/-- Mean-field ODE vector field `f(x) = E_{R ~ g_π}[f̃(R, x)]`. -/
noncomputable def meanField {n : ℕ} (π x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ r : Verdict n, outputProb π r • stochasticUpdateField r x
/-- Definitional unfolding lemma for `meanField`. -/
theorem meanField_def {n : ℕ} (π x : EuclideanSpace ℝ (Fin n)) :
    meanField π x = ∑ r : Verdict n, outputProb π r • stochasticUpdateField r x := by rfl
@[simp, grind =] theorem meanField_apply {n : ℕ} (π x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    meanField π x i = ∑ r : Verdict n, outputProb π r * stochasticUpdateField r x i := by
  rw [meanField, piLp_sum_apply]; exact Finset.sum_congr rfl fun r _ ↦ rfl

/-- Log-odds vector `ℓ_x` with `i`-th entry `log ((1 - x_i) / x_i)`. -/
noncomputable def logOddsVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ Real.log ((1 - x i) / x i)
/-- Definitional unfolding lemma for `logOddsVec`. -/
theorem logOddsVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    logOddsVec x = WithLp.toLp 2 fun i ↦ Real.log ((1 - x i) / x i) := by rfl
@[simp, grind =] theorem logOddsVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    logOddsVec x i = Real.log ((1 - x i) / x i) := by rfl

private lemma likelihoodRatio_eq_exp_neg_inner {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openCube n) (r : Verdict n) :
    likelihoodRatio r x = Real.exp (-inner ℝ (verdictVec r) (logOddsVec x)) := by
  rw [likelihoodRatio_eq_prod_ite, verdictVec_inner_eq_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨h0, h1⟩ := mem_openCube_iff.1 hx i
  cases r i
  · simp [Real.exp_log (div_pos (sub_pos.2 h1) h0)]
  · simp only [signOfBool_true, one_mul, logOddsVec_apply, ↓reduceIte]
    rw [← Real.log_inv, inv_div]; exact (Real.exp_log (div_pos h0 (sub_pos.2 h1))).symm

/-- Connection between `labelEstimate (likelihoodRatio r x)` and `linearThresholdEstimator` when
the log-odds inner product is nonzero. -/
theorem labelEstimate_likelihoodRatio_eq_linearThresholdEstimator {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openCube n) (r : Verdict n)
    (hne : inner ℝ (logOddsVec x) (verdictVec r) ≠ 0) :
    labelEstimate (likelihoodRatio r x) = linearThresholdEstimator (logOddsVec x) 0 r := by
  rw [labelEstimate, linearThresholdEstimator_def,
    show likelihoodRatio r x = Real.exp (-inner ℝ (logOddsVec x) (verdictVec r)) by
      rw [real_inner_comm]; exact likelihoodRatio_eq_exp_neg_inner hx r, sub_zero]
  split_ifs with h1 h2 h2
  · rfl
  · rw [Real.exp_lt_one_iff, neg_lt_zero] at h1; exact absurd h1.le h2
  · rw [Real.exp_lt_one_iff, neg_lt_zero] at h1; exact absurd (lt_of_le_of_ne h2 hne.symm) h1
  · rfl

/-- Smooth rational version of the stochastic update vector field on `smoothDomain n`. -/
noncomputable def smoothUpdateField {n : ℕ} (r : Verdict n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    (1 + ((negBranchProb r x - posBranchProb r x) / (2 * outputProb x r)) *
      signOfBool (r i)) / 2 - x i
/-- Definitional unfolding lemma for `smoothUpdateField`. -/
theorem smoothUpdateField_def {n : ℕ} (r : Verdict n) (x : EuclideanSpace ℝ (Fin n)) :
    smoothUpdateField r x =
      WithLp.toLp 2 fun i ↦
        (1 + ((negBranchProb r x - posBranchProb r x) / (2 * outputProb x r)) *
          signOfBool (r i)) / 2 - x i := by rfl
@[simp, grind =] theorem smoothUpdateField_apply {n : ℕ} (r : Verdict n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    smoothUpdateField r x i =
      (1 + ((negBranchProb r x - posBranchProb r x) / (2 * outputProb x r)) *
        signOfBool (r i)) / 2 - x i := by rfl

/-- Smooth rational version of the mean-field ODE vector field on `smoothDomain n`. -/
noncomputable def smoothMeanField {n : ℕ} (π x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ r : Verdict n, outputProb π r • smoothUpdateField r x
/-- Definitional unfolding lemma for `smoothMeanField`. -/
theorem smoothMeanField_def {n : ℕ} (π x : EuclideanSpace ℝ (Fin n)) :
    smoothMeanField π x = ∑ r : Verdict n, outputProb π r • smoothUpdateField r x := by rfl
@[simp, grind =] theorem smoothMeanField_apply {n : ℕ} (π x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    smoothMeanField π x i = ∑ r : Verdict n, outputProb π r * smoothUpdateField r x i := by
  rw [smoothMeanField, piLp_sum_apply]; exact Finset.sum_congr rfl fun r _ ↦ rfl

/-- `stochasticUpdateField` agrees with `smoothUpdateField` everywhere on `extendedCube n`. -/
theorem stochasticUpdateField_eq_smooth {n : ℕ} {r : Verdict n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extendedCube n) :
    stochasticUpdateField r x = smoothUpdateField r x := by
  ext i; rw [stochasticUpdateField_apply, smoothUpdateField_apply,
    likelihoodRatioFactor_eq_div_of_mem_extendedCube hx]

/-- `meanField` agrees with `smoothMeanField` everywhere on `extendedCube n`. -/
theorem meanField_eq_smooth {n : ℕ} (π : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extendedCube n) :
    meanField π x = smoothMeanField π x :=
  Finset.sum_congr rfl fun r _ ↦ by rw [stochasticUpdateField_eq_smooth hx]

/-- `smoothUpdateField r` is smooth (`C^ω`) on the open neighborhood `smoothDomain n`. -/
theorem contDiffOn_smoothUpdateField {n : ℕ} (r : Verdict n) :
    ContDiffOn ℝ ⊤ (smoothUpdateField r) (smoothDomain n) := by
  rw [contDiffOn_piLp]; intro i; simp only [smoothUpdateField_apply]
  have hdiv := ((contDiff_negBranchProb r).sub (contDiff_posBranchProb r)).contDiffOn.div
    (contDiff_const.mul (contDiff_outputProb r)).contDiffOn
    fun x hx ↦ mul_ne_zero two_ne_zero ((mem_smoothDomain_iff.1 hx) r).ne'
  exact ((contDiffOn_const.add (hdiv.mul contDiffOn_const)).div_const 2).sub
    (contDiffOn_piLp_apply 2)

/-- `smoothMeanField π` is smooth (`C^ω`) on the open neighborhood `smoothDomain n`. -/
theorem contDiffOn_smoothMeanField {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ⊤ (smoothMeanField π) (smoothDomain n) := by
  classical
  have hsum : ∀ s : Finset (Verdict n),
      ContDiffOn ℝ ⊤ (fun x ↦ ∑ r ∈ s, outputProb π r • smoothUpdateField r x)
        (smoothDomain n) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [contDiffOn_const]
    | insert r s hr ih =>
      simp only [Finset.sum_insert hr]
      exact ((contDiffOn_const (c := outputProb π r)).smul (contDiffOn_smoothUpdateField r)).add ih
  exact hsum Finset.univ

private lemma exp_neg_half_inner_mul_prod_sqrt {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openCube n) (r : Verdict n) :
    Real.exp (-(inner ℝ (verdictVec r) (logOddsVec x) / 2)) *
      (∏ i : Fin n, Real.sqrt (x i * (1 - x i))) = negBranchProb r x := by
  rw [verdictVec_inner_eq_sum, Finset.sum_div, ← Finset.sum_neg_distrib,
    show (∏ i : Fin n, Real.sqrt (x i * (1 - x i))) =
      Real.exp (∑ i : Fin n, Real.log (x i * (1 - x i)) / 2) by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ by
        obtain ⟨hi0, hi1⟩ := mem_openCube_iff.1 hx i
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos hi0 (sub_pos.2 hi1)), mul_one_div],
    ← Real.exp_add, ← Finset.sum_add_distrib, Real.exp_sum, negBranchProb_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨h0, h1⟩ := mem_openCube_iff.1 hx i; have h1' : 0 < 1 - x i := sub_pos.2 h1
  cases r i <;> [
    rw [show -(signOfBool false * logOddsVec x i / 2) + Real.log (x i * (1 - x i)) / 2 =
      Real.log (1 - x i) by simp [Real.log_div h1'.ne' h0.ne', Real.log_mul h0.ne' h1'.ne']; ring];
    rw [show -(signOfBool true * logOddsVec x i / 2) + Real.log (x i * (1 - x i)) / 2 =
      Real.log (x i) by simp [Real.log_div h1'.ne' h0.ne', Real.log_mul h0.ne' h1'.ne']; ring]] <;>
    simp [Real.exp_log h1', Real.exp_log h0]

/-- For `x ∈ openCube n` and `r : Verdict n`, `outputProb x r` equals
`cosh(⟨r, ℓ_x⟩ / 2) * ∏ i, √(x_i (1 - x_i))`. -/
theorem outputProb_eq_cosh_mul_prod_sqrt {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openCube n) (r : Verdict n) :
    outputProb x r =
      Real.cosh (inner ℝ (verdictVec r) (logOddsVec x) / 2) *
        ∏ i : Fin n, Real.sqrt (x i * (1 - x i)) := by
  have hexp_pos : Real.exp (inner ℝ (verdictVec r) (logOddsVec x) / 2) *
      (∏ i : Fin n, Real.sqrt (x i * (1 - x i))) = posBranchProb r x := by
    have h := exp_neg_half_inner_mul_prod_sqrt hx (fun i ↦ !r i)
    rwa [verdictVec_not, inner_neg_left, neg_div, neg_neg, negBranchProb_not] at h
  rw [outputProb_def, Real.cosh_eq, ← hexp_pos, ← exp_neg_half_inner_mul_prod_sqrt hx r]; ring

/-- For `x ∈ openCube n` and `r : Verdict n`, `stochasticUpdateField r x` equals
`(1 - tanh(⟨r, ℓ_x⟩ / 2) * r) / 2 - x`. -/
theorem stochasticUpdateField_eq_tanh {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openCube n) (r : Verdict n) :
    stochasticUpdateField r x =
      WithLp.toLp 2 fun i ↦
        (1 - Real.tanh (inner ℝ (verdictVec r) (logOddsVec x) / 2) *
          signOfBool (r i)) / 2 - x i := by
  set z : ℝ := inner ℝ (verdictVec r) (logOddsVec x) / 2
  have hfac : likelihoodRatioFactor r x = -Real.tanh z := by
    rw [likelihoodRatioFactor_eq_of_mem_openCube hx,
      show likelihoodRatio r x = Real.exp (-2 * z) by
        rw [likelihoodRatio_eq_exp_neg_inner hx r]; congr 1; dsimp [z]; ring,
      Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      show Real.exp (-2 * z) = Real.exp (-z) / Real.exp z by rw [← Real.exp_sub]; ring_nf]
    have hp := Real.exp_ne_zero z
    have hsum : Real.exp z + Real.exp (-z) ≠ 0 := (add_pos (Real.exp_pos z) (Real.exp_pos (-z))).ne'
    field_simp; ring
  ext i; simp only [stochasticUpdateField_apply, hfac]; ring

private lemma target_coord_bounds {n : ℕ} {r : Verdict n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extendedCube n) (i : Fin n) :
    (0 ≤ (1 + likelihoodRatioFactor r x * signOfBool (r i)) / 2 ∧
      (1 + likelihoodRatioFactor r x * signOfBool (r i)) / 2 ≤ 1) ∧
    (x ∈ openCube n → 0 < (1 + likelihoodRatioFactor r x * signOfBool (r i)) / 2 ∧
      (1 + likelihoodRatioFactor r x * signOfBool (r i)) / 2 < 1) := by
  have hden : 0 < posBranchProb r x + negBranchProb r x := by
    have := outputProb_pos_of_mem_extendedCube hx r; rw [outputProb_def] at this; linarith
  have heq : (1 + likelihoodRatioFactor r x * signOfBool (r i)) / 2 =
      (if r i then negBranchProb r x else posBranchProb r x) /
        (posBranchProb r x + negBranchProb r x) := by
    rw [likelihoodRatioFactor_eq_div_of_mem_extendedCube hx,
      show 2 * outputProb x r = posBranchProb r x + negBranchProb r x by rw [outputProb_def]; ring]
    cases r i <;> simp <;> field_simp <;> ring
  rw [heq]; refine ⟨?_, fun hx_open ↦ ?_⟩
  · have hp := posBranchProb_nonneg_of_mem_closedCube (extendedCube_subset_closedCube n hx) r
    have hq := negBranchProb_nonneg_of_mem_closedCube (extendedCube_subset_closedCube n hx) r
    cases r i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨div_nonneg (by assumption) hden.le, div_le_one_of_le₀ (by linarith) hden.le⟩
  · have hp := posBranchProb_pos_of_mem_openCube hx_open r
    have hq := negBranchProb_pos_of_mem_openCube hx_open r
    cases r i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨div_pos (by assumption) hden, (div_lt_one hden).2 (by linarith)⟩

/-- Coordinate bound `|f̃_i(r, x)| ≤ 1` for all `x ∈ extendedCube n` and `r : Verdict n`. -/
theorem abs_stochasticUpdateField_le_one {n : ℕ} {r : Verdict n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extendedCube n) (i : Fin n) :
    |stochasticUpdateField r x i| ≤ 1 := by
  obtain ⟨⟨ht0, ht1⟩, _⟩ := target_coord_bounds (r := r) hx i
  obtain ⟨hx0, hx1⟩ := mem_closedCube_iff.1 (extendedCube_subset_closedCube n hx) i
  rw [stochasticUpdateField_apply, abs_le]; constructor <;> linarith

/-- Coordinate bound `|f_i(x)| ≤ 1` for all `π ∈ closedCube n` and `x ∈ extendedCube n`. -/
theorem abs_meanField_le_one {n : ℕ} {π x : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ closedCube n) (hx : x ∈ extendedCube n) (i : Fin n) :
    |meanField π x i| ≤ 1 := by
  rw [meanField_apply]
  calc |∑ r : Verdict n, outputProb π r * stochasticUpdateField r x i|
      ≤ ∑ r : Verdict n, |outputProb π r * stochasticUpdateField r x i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Verdict n, outputProb π r * |stochasticUpdateField r x i| :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [abs_mul, abs_of_nonneg (outputProb_nonneg_of_mem_closedCube hπ r)]
    _ ≤ ∑ r : Verdict n, outputProb π r * 1 := Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left (abs_stochasticUpdateField_le_one hx i)
        (outputProb_nonneg_of_mem_closedCube hπ r)
    _ = 1 := by simp [sum_outputProb_eq_one]

/-- Convex step invariance on `openCube n`: for `x ∈ openCube n` and `0 ≤ η ≤ 1`, the step
`x + η • f̃(r, x)` stays in `openCube n`. -/
theorem add_smul_stochasticUpdateField_mem_openCube {n : ℕ} {r : Verdict n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openCube n) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    x + η • stochasticUpdateField r x ∈ openCube n := by
  rw [mem_openCube_iff]; intro i
  obtain ⟨_, hopen⟩ := target_coord_bounds (r := r) (openCube_subset_extendedCube n hx) i
  obtain ⟨ht0, ht1⟩ := hopen hx
  obtain ⟨hx0, hx1⟩ := mem_openCube_iff.1 hx i
  rw [show (x + η • stochasticUpdateField r x) i =
      (1 - η) * x i + η * ((1 + likelihoodRatioFactor r x * signOfBool (r i)) / 2) by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stochasticUpdateField_apply]; ring]
  rcases eq_or_lt_of_le hη1 with rfl | hη_lt
  · exact ⟨by simpa using ht0, by simpa using ht1⟩
  · exact convex_comb_mem_Ioo_of_left_mem_Ioo hx0 hx1 ht0.le ht1.le
      (sub_pos.2 hη_lt) hη0 (sub_add_cancel 1 η)

/-- Convex step invariance on `extendedCube n`: for `x ∈ extendedCube n` and `0 ≤ η < 1`, the
step `x + η • f̃(r, x)` stays in `extendedCube n`. -/
theorem add_smul_stochasticUpdateField_mem_extendedCube {n : ℕ} {r : Verdict n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extendedCube n) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    x + η • stochasticUpdateField r x ∈ extendedCube n := by
  rcases mem_extendedCube_iff.1 hx with hx_open | hx_bd
  · exact openCube_subset_extendedCube n
      (add_smul_stochasticUpdateField_mem_openCube hx_open hη0 hη1.le)
  · obtain ⟨i, hxi⟩ := mem_boundarySet_iff.1 hx_bd
    obtain ⟨hxi_ext, hxi_other⟩ := mem_boundarySetAt_iff.1 hxi
    refine mem_extendedCube_iff.2 (Or.inr (mem_boundarySet_iff.2
      ⟨i, mem_boundarySetAt_iff.2 ⟨?_, fun j hji ↦ ?_⟩⟩))
    · have hfi0 : stochasticUpdateField r x i = 0 := by
        rw [stochasticUpdateField_apply, likelihoodRatioFactor_eq_of_mem_boundarySetAt hxi]
        rcases hxi_ext with h | h <;> cases r i <;> simp [h]
      have hxi' : (x + η • stochasticUpdateField r x) i = x i := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hfi0, mul_zero, add_zero]
      rw [hxi']; exact hxi_ext
    · obtain ⟨⟨htj0, htj1⟩, _⟩ :=
        target_coord_bounds (r := r) (boundarySet_subset_extendedCube n hx_bd) j
      rw [show (x + η • stochasticUpdateField r x) j =
          (1 - η) * x j + η * ((1 + likelihoodRatioFactor r x * signOfBool (r j)) / 2) by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stochasticUpdateField_apply]; ring]
      exact convex_comb_mem_Ioo_of_left_mem_Ioo (hxi_other j hji).1 (hxi_other j hji).2 htj0 htj1
        (sub_pos.2 hη1) hη0 (sub_add_cancel 1 η)

private lemma add_smul_meanField_eq_sum {n : ℕ} (π x : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    x + η • meanField π x =
      ∑ r : Verdict n, outputProb π r • (x + η • stochasticUpdateField r x) := by
  ext i; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, meanField_apply, piLp_sum_apply,
    show x i = ∑ r : Verdict n, outputProb π r * x i by
      rw [← Finset.sum_mul, sum_outputProb_eq_one, one_mul],
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring

/-- Mean-field step invariance on `openCube n`: for `π ∈ closedCube n`, `x ∈ openCube n`, and
`0 ≤ η ≤ 1`, `x + η • f(x) ∈ openCube n`. -/
theorem add_smul_meanField_mem_openCube {n : ℕ} {π x : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ closedCube n) (hx : x ∈ openCube n) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    x + η • meanField π x ∈ openCube n :=
  add_smul_meanField_eq_sum π x η ▸ (convex_openCube n).sum_mem
    (fun _ _ ↦ outputProb_nonneg_of_mem_closedCube hπ _) (sum_outputProb_eq_one π)
    (fun _ _ ↦ add_smul_stochasticUpdateField_mem_openCube hx hη0 hη1)

/-- Mean-field step invariance on `extendedCube n`: for `π ∈ closedCube n`, `x ∈ extendedCube n`,
and `0 ≤ η < 1`, `x + η • f(x) ∈ extendedCube n`. -/
theorem add_smul_meanField_mem_extendedCube {n : ℕ} {π x : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ closedCube n) (hx : x ∈ extendedCube n) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    x + η • meanField π x ∈ extendedCube n :=
  add_smul_meanField_eq_sum π x η ▸ (convex_extendedCube n).sum_mem
    (fun _ _ ↦ outputProb_nonneg_of_mem_closedCube hπ _) (sum_outputProb_eq_one π)
    (fun _ _ ↦ add_smul_stochasticUpdateField_mem_extendedCube hx hη0 hη1)

/-! ### Unprojected Online Estimator Recursion -/

/-- Unprojected online estimator recursion `P(0) = P₀`,
`P(t + 1) = P(t) + η_t • f̃(R(t + 1), P(t))`. -/
noncomputable def onlineEstimator {n : ℕ} {Ω : Type*} (P₀ : EuclideanSpace ℝ (Fin n))
    (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) : ℕ → Ω → EuclideanSpace ℝ (Fin n)
  | 0, _ => P₀
  | t + 1, ω =>
    onlineEstimator P₀ η R t ω + η t • stochasticUpdateField (R (t + 1) ω)
      (onlineEstimator P₀ η R t ω)

/-- Definitional unfolding lemma for `onlineEstimator`. -/
theorem onlineEstimator_def {n : ℕ} {Ω : Type*} (P₀ : EuclideanSpace ℝ (Fin n))
    (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    onlineEstimator P₀ η R t ω =
      match t with
      | 0 => P₀
      | m + 1 => onlineEstimator P₀ η R m ω + η m •
          stochasticUpdateField (R (m + 1) ω) (onlineEstimator P₀ η R m ω) := by
  cases t <;> rfl

@[simp, grind =] theorem onlineEstimator_zero {n : ℕ} {Ω : Type*}
    (P₀ : EuclideanSpace ℝ (Fin n)) (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (ω : Ω) :
    onlineEstimator P₀ η R 0 ω = P₀ := by rfl

@[simp, grind =] theorem onlineEstimator_succ {n : ℕ} {Ω : Type*}
    (P₀ : EuclideanSpace ℝ (Fin n)) (η : ℕ → ℝ) (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    onlineEstimator P₀ η R (t + 1) ω = onlineEstimator P₀ η R t ω +
      η t • stochasticUpdateField (R (t + 1) ω) (onlineEstimator P₀ η R t ω) := by rfl

/-- When `P₀ ∈ openCube n` and `0 ≤ η t ≤ 1` for all `t`, `onlineEstimator P₀ η R t ω` remains in
`openCube n` for all `t` and `ω`. -/
theorem onlineEstimator_mem_openCube {n : ℕ} {Ω : Type*} {P₀ : EuclideanSpace ℝ (Fin n)}
    (hP₀ : P₀ ∈ openCube n) {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t ∧ η t ≤ 1)
    (R : ℕ → Ω → Verdict n) (t : ℕ) (ω : Ω) :
    onlineEstimator P₀ η R t ω ∈ openCube n := by
  induction t with
  | zero => exact hP₀
  | succ m ih => exact add_smul_stochasticUpdateField_mem_openCube ih (hη m).1 (hη m).2

/-! ### Agreement Probability and Interior / Boundary Equilibrium Sets -/

/-- Pairwise Bernoulli agreement probability `h(a, b) = a * b + (1 - a) * (1 - b)`. -/
def agreementProb (a b : ℝ) : ℝ := a * b + (1 - a) * (1 - b)

/-- Definitional unfolding lemma for `agreementProb`. -/
theorem agreementProb_def (a b : ℝ) : agreementProb a b = a * b + (1 - a) * (1 - b) := by rfl

@[simp, grind =] theorem agreementProb_zero_left (b : ℝ) : agreementProb 0 b = 1 - b := by
  simp [agreementProb]

@[simp, grind =] theorem agreementProb_one_left (b : ℝ) : agreementProb 1 b = b := by
  simp [agreementProb]

@[simp, grind =] theorem agreementProb_zero_right (a : ℝ) : agreementProb a 0 = 1 - a := by
  simp [agreementProb]

@[simp, grind =] theorem agreementProb_one_right (a : ℝ) : agreementProb a 1 = a := by
  simp [agreementProb]

/-- Symmetry `h(a, b) = h(b, a)` of `agreementProb`. -/
theorem agreementProb_comm (a b : ℝ) : agreementProb a b = agreementProb b a := by
  simp [agreementProb]; ring

/-- Complement identity `1 - h(a, b) = h(a, 1 - b)`. -/
theorem one_sub_agreementProb (a b : ℝ) : 1 - agreementProb a b = agreementProb a (1 - b) := by
  simp [agreementProb]; ring

/-- Dual complement identity `h(1 - a, 1 - b) = h(a, b)`. -/
@[simp] theorem agreementProb_one_sub_one_sub (a b : ℝ) :
    agreementProb (1 - a) (1 - b) = agreementProb a b := by
  simp [agreementProb]; ring

/-- Strict positivity `0 < h(a, b)` for `a, b ∈ (0, 1)`. -/
theorem agreementProb_pos_of_mem_Ioo {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : 0 < agreementProb a b := by
  rw [agreementProb]; positivity

/-- Strict upper bound `h(a, b) < 1` for `a, b ∈ (0, 1)`. -/
theorem agreementProb_lt_one_of_mem_Ioo {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : agreementProb a b < 1 := by
  have h : 0 < agreementProb a (1 - b) :=
    agreementProb_pos_of_mem_Ioo ha0 ha1 (sub_pos.2 hb1) (sub_lt_self 1 hb0)
  linarith [one_sub_agreementProb a b]

/-- Interior equilibrium set `E = {x ∈ openCube n | meanField π x = 0}` of the mean-field ODE. -/
def interiorEquilibriumSet {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ openCube n | meanField π x = 0}

/-- Definitional unfolding lemma for `interiorEquilibriumSet`. -/
theorem interiorEquilibriumSet_def {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) :
    interiorEquilibriumSet π = {x ∈ openCube n | meanField π x = 0} := by rfl

@[simp, grind =] theorem mem_interiorEquilibriumSet_iff {n : ℕ}
    {π x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interiorEquilibriumSet π ↔ x ∈ openCube n ∧ meanField π x = 0 := by rfl

/-- Explicit singly-extreme equilibrium point on face `i` with `x_i = 1` (`b = true`) or `x_i = 0`
(`b = false`). -/
def boundaryEquilibriumPoint {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) (i : Fin n) (b : Bool) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦
    if j = i then (if b then 1 else 0)
    else if b then agreementProb (π i) (π j) else agreementProb (π i) (1 - π j)

/-- Definitional unfolding lemma for `boundaryEquilibriumPoint`. -/
theorem boundaryEquilibriumPoint_def {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (b : Bool) :
    boundaryEquilibriumPoint π i b = WithLp.toLp 2 fun j ↦
      if j = i then (if b then 1 else 0)
      else if b then agreementProb (π i) (π j) else agreementProb (π i) (1 - π j) := by rfl

@[simp, grind =] theorem boundaryEquilibriumPoint_apply {n : ℕ} (π : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (b : Bool) (j : Fin n) :
    boundaryEquilibriumPoint π i b j =
      if j = i then (if b then 1 else 0)
      else if b then agreementProb (π i) (π j) else agreementProb (π i) (1 - π j) := by rfl

/-- Singly-extreme boundary equilibrium set on `boundarySet n`, consisting of points with a single
coordinate `x i ∈ {0, 1}` and remaining coordinates matched to pairwise agreement probabilities. -/
def boundaryEquilibriumSet {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ i : Fin n, {x ∈ boundarySet n | (x i = 0 ∨ x i = 1) ∧
    ∀ j : Fin n, j ≠ i →
      x j = (1 - x i) * agreementProb (π i) (1 - π j) + x i * agreementProb (π i) (π j)}

/-- Definitional unfolding lemma for `boundaryEquilibriumSet`. -/
theorem boundaryEquilibriumSet_def {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) :
    boundaryEquilibriumSet π = ⋃ i : Fin n, {x ∈ boundarySet n | (x i = 0 ∨ x i = 1) ∧
      ∀ j : Fin n, j ≠ i →
        x j = (1 - x i) * agreementProb (π i) (1 - π j) + x i * agreementProb (π i) (π j)} := by rfl

@[simp, grind =] theorem mem_boundaryEquilibriumSet_iff {n : ℕ}
    {π x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boundaryEquilibriumSet π ↔ ∃ i : Fin n, x ∈ boundarySet n ∧ (x i = 0 ∨ x i = 1) ∧
      ∀ j : Fin n, j ≠ i →
        x j = (1 - x i) * agreementProb (π i) (1 - π j) + x i * agreementProb (π i) (π j) := by
  rw [boundaryEquilibriumSet, Set.mem_iUnion]; rfl

/-- Full equilibrium set `Ē = E ∪ E_boundary` of the online estimator on `extendedCube n`. -/
def equilibriumSet {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  interiorEquilibriumSet π ∪ boundaryEquilibriumSet π

/-- Definitional unfolding lemma for `equilibriumSet`. -/
theorem equilibriumSet_def {n : ℕ} (π : EuclideanSpace ℝ (Fin n)) :
    equilibriumSet π = interiorEquilibriumSet π ∪ boundaryEquilibriumSet π := by rfl

@[simp, grind =] theorem mem_equilibriumSet_iff {n : ℕ} {π x : EuclideanSpace ℝ (Fin n)} :
    x ∈ equilibriumSet π ↔ x ∈ interiorEquilibriumSet π ∨ x ∈ boundaryEquilibriumSet π := by rfl

/-- For `π ∈ openCube n`, `boundaryEquilibriumPoint π i b` lies in `boundarySetAt n i`. -/
theorem boundaryEquilibriumPoint_mem_boundarySetAt {n : ℕ} {π : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ openCube n) (i : Fin n) (b : Bool) :
    boundaryEquilibriumPoint π i b ∈ boundarySetAt n i := by
  refine mem_boundarySetAt_iff.2 ⟨by cases b <;> simp, fun j hji ↦ ?_⟩
  obtain ⟨hπi0, hπi1⟩ := mem_openCube_iff.1 hπ i
  obtain ⟨hπj0, hπj1⟩ := mem_openCube_iff.1 hπ j
  simp only [boundaryEquilibriumPoint_apply, hji, ↓reduceIte]
  cases b
  · exact ⟨agreementProb_pos_of_mem_Ioo hπi0 hπi1 (sub_pos.2 hπj1) (sub_lt_self 1 hπj0),
      agreementProb_lt_one_of_mem_Ioo hπi0 hπi1 (sub_pos.2 hπj1) (sub_lt_self 1 hπj0)⟩
  · exact ⟨agreementProb_pos_of_mem_Ioo hπi0 hπi1 hπj0 hπj1,
      agreementProb_lt_one_of_mem_Ioo hπi0 hπi1 hπj0 hπj1⟩

/-- For `π ∈ openCube n`, `boundaryEquilibriumSet π` is the finite range of the `2n` points
`boundaryEquilibriumPoint π i b`. -/
theorem boundaryEquilibriumSet_eq_range {n : ℕ} {π : EuclideanSpace ℝ (Fin n)}
    (hπ : π ∈ openCube n) :
    boundaryEquilibriumSet π =
      Set.range (fun p : Fin n × Bool ↦ boundaryEquilibriumPoint π p.1 p.2) := by
  ext x; constructor
  · rintro hx
    obtain ⟨i, _, hxi, hxj⟩ := mem_boundaryEquilibriumSet_iff.1 hx
    rcases hxi with h0 | h1
    · refine ⟨(i, false), ?_⟩; ext j
      by_cases hji : j = i
      · subst hji; simp [h0]
      · simp [hji, hxj j hji, h0]
    · refine ⟨(i, true), ?_⟩; ext j
      by_cases hji : j = i
      · subst hji; simp [h1]
      · simp [hji, hxj j hji, h1]
  · rintro ⟨⟨i, b⟩, rfl⟩
    refine mem_boundaryEquilibriumSet_iff.2 ⟨i, boundarySetAt_subset_boundarySet n i
      (boundaryEquilibriumPoint_mem_boundarySetAt hπ i b), by cases b <;> simp, fun j hji ↦ ?_⟩
    cases b <;> simp [hji]

/-- Any stochastic approximation iterate sequence driven by `stochasticUpdateField` with initial
value in `openCube n` a.e. and step sizes `0 ≤ η t ≤ 1` stays in `openCube n` a.e. -/
theorem ae_mem_openCube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {R : ℕ → Ω → Verdict n} {P : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {η : ℕ → ℝ}
    (hη : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hP0 : ∀ᵐ ω ∂μ, P 0 ω ∈ openCube n) (hP : ∀ t, ∀ᵐ ω ∂μ,
      P (t + 1) ω = P t ω + η t • stochasticUpdateField (R (t + 1) ω) (P t ω)) :
    ∀ᵐ ω ∂μ, ∀ t : ℕ, P t ω ∈ openCube n := by
  filter_upwards [hP0, ae_all_iff.2 hP] with ω h0 hs
  exact Nat.rec h0 fun t ih ↦ by
    rw [hs t]; exact add_smul_stochasticUpdateField_mem_openCube ih (hη t).1 (hη t).2

/-- Any stochastic approximation iterate sequence driven by `stochasticUpdateField` with initial
value in `extendedCube n` a.e. and step sizes `0 ≤ η t < 1` stays in `extendedCube n` a.e. -/
theorem ae_mem_extendedCube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {R : ℕ → Ω → Verdict n} {P : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {η : ℕ → ℝ}
    (hη : ∀ t, 0 ≤ η t ∧ η t < 1) (hP0 : ∀ᵐ ω ∂μ, P 0 ω ∈ extendedCube n) (hP : ∀ t, ∀ᵐ ω ∂μ,
      P (t + 1) ω = P t ω + η t • stochasticUpdateField (R (t + 1) ω) (P t ω)) :
    ∀ᵐ ω ∂μ, ∀ t : ℕ, P t ω ∈ extendedCube n := by
  filter_upwards [hP0, ae_all_iff.2 hP] with ω h0 hs
  exact Nat.rec h0 fun t ih ↦ by
    rw [hs t]; exact add_smul_stochasticUpdateField_mem_extendedCube ih (hη t).1 (hη t).2

/-- Time-indexed form of `ae_mem_extendedCube`. -/
theorem ae_mem_extendedCube_at {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {R : ℕ → Ω → Verdict n} {P : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {η : ℕ → ℝ}
    (hη : ∀ t, 0 ≤ η t ∧ η t < 1) (hP0 : ∀ᵐ ω ∂μ, P 0 ω ∈ extendedCube n) (hP : ∀ t, ∀ᵐ ω ∂μ,
      P (t + 1) ω = P t ω + η t • stochasticUpdateField (R (t + 1) ω) (P t ω))
    (t : ℕ) : ∀ᵐ ω ∂μ, P t ω ∈ extendedCube n :=
  (ae_mem_extendedCube hη hP0 hP).mono fun _ hx ↦ hx t

end Papers.arxiv_2503_02116
