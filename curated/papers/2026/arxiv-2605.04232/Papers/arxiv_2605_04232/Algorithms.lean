module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Tao, Hongfei Fu, Jiawei Chen,
   Jean-Baptiste Jeannin, "Probabilistic Floating-Point Round-Off Analysis via Concentration
   Inequalities", arXiv:2605.04232 (v1), https://arxiv.org/abs/2605.04232. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04232.ConcentrationCore
public import Papers.arxiv_2605_04232.PNDecomposition
public import Papers.arxiv_2605_04232.FractionalClearance
public import Papers.arxiv_2605_04232.TaylorExpansion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold Synthesis Algorithms and Soundness Theorems

This module formalizes the probabilistic floating-point error threshold synthesis algorithms,
concentration bounds, range-partition refinement, SMT pruning, and second-order brute-force
integration from Yichen Tao, Hongfei Fu, Jiawei Chen, and Jean-Baptiste Jeannin,
"Probabilistic Floating-Point Round-Off Analysis via Concentration Inequalities"
(`arXiv:2605.04232v1`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04232

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped BigOperators Function

/-! ### 1. Tail-Bound and Confidence-Certificate Helpers -/

private theorem prob_compl_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S T : Set Ω} (hS : MeasurableSet S)
    (hsub : Sᶜ ≤ᵐ[P] T) {α : ℝ} (hprob : P.real S ≤ α) : 1 - α ≤ P.real T := by
  have hcompl : P.real Sᶜ = 1 - P.real S := by rw [measureReal_compl hS, probReal_univ]
  have hmono : P.real Sᶜ ≤ P.real T :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
  linarith

/-- If `F ≤ᵐ[P] Y` with measurable `Y` and `P.real {ω | u ≤ Y ω} ≤ α`, then
`1 - α ≤ P.real {ω | F ω < u}` without requiring measurability of `F`. -/
theorem prob_lt_ge_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F Y : Ω → ℝ} (hY_meas : Measurable Y)
    (hFY : ∀ᵐ ω ∂P, F ω ≤ Y ω) {u α : ℝ} (hprob : P.real {ω | u ≤ Y ω} ≤ α) :
    1 - α ≤ P.real {ω | F ω < u} :=
  prob_compl_mono_ae (hY_meas measurableSet_Ici)
    (by filter_upwards [hFY] with ω hω hnot; exact hω.trans_lt (not_le.mp hnot)) hprob

/-- If `F ≤ᵐ[P] Y` with measurable `Y` and `P.real {ω | u < Y ω} ≤ α`, then
`1 - α ≤ P.real {ω | F ω ≤ u}` without requiring measurability of `F`. -/
theorem prob_le_ge_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F Y : Ω → ℝ} (hY_meas : Measurable Y)
    (hFY : ∀ᵐ ω ∂P, F ω ≤ Y ω) {u α : ℝ} (hprob : P.real {ω | u < Y ω} ≤ α) :
    1 - α ≤ P.real {ω | F ω ≤ u} :=
  prob_compl_mono_ae (hY_meas measurableSet_Ioi)
    (by filter_upwards [hFY] with ω hω hnot; exact hω.trans (not_lt.mp hnot)) hprob

/-- Strict exceedance certificate for `absRoundoffErr` via measurable upper bound `Y`. -/
theorem absRoundoffErr_prob_gt_le {m : ℕ} {P : Measure (Fin m → ℝ)}
    [IsProbabilityMeasure P] (e : ArithExpr m)
    (relErr absErr : (Fin m → ℝ) → Fin e.opCount → ℝ)
    {Y : (Fin m → ℝ) → ℝ} (hY_meas : Measurable Y)
    (hF : ∀ᵐ x ∂P, e.firstOrderTerm x (relErr x) ≤ Y x) {u₁ u₂ c : ℝ}
    (hR₂ : ∀ᵐ x ∂P, |e.taylorRem₂ x (relErr x) (absErr x)| ≤ u₂)
    (hprob : P.real {x | u₁ < Y x} ≤ 1 - c) :
    P.real {x | u₁ + u₂ < e.absRoundoffErr relErr absErr x} ≤ 1 - c ∧
      c ≤ P.real {x | e.absRoundoffErr relErr absErr x ≤ u₁ + u₂} := by
  have hY_ae : ∀ᵐ x ∂P, e.absRoundoffErr relErr absErr x ≤ Y x + u₂ := by
    filter_upwards [hF, hR₂] with x hxF hxR
    exact (e.absRoundoffErr_le relErr absErr x).trans (add_le_add hxF hxR)
  have hprob' : P.real {x | u₁ + u₂ < Y x + u₂} ≤ 1 - c := by
    simpa only [add_lt_add_iff_right] using hprob
  refine ⟨(ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)).trans hprob, ?_⟩
  · filter_upwards [hF, hR₂] with x hxF hxR hlt; linarith [e.absRoundoffErr_le relErr absErr x]
  · linarith [prob_le_ge_of_ae_le (hY_meas.add_const u₂) hY_ae hprob']

/-- Non-strict exceedance certificate for `absRoundoffErr` via measurable upper bound `Y`. -/
theorem absRoundoffErr_prob_ge_le {m : ℕ} {P : Measure (Fin m → ℝ)}
    [IsProbabilityMeasure P] (e : ArithExpr m)
    (relErr absErr : (Fin m → ℝ) → Fin e.opCount → ℝ)
    {Y : (Fin m → ℝ) → ℝ} (hY_meas : Measurable Y)
    (hF : ∀ᵐ x ∂P, e.firstOrderTerm x (relErr x) ≤ Y x) {u₁ u₂ c : ℝ}
    (hR₂ : ∀ᵐ x ∂P, |e.taylorRem₂ x (relErr x) (absErr x)| ≤ u₂)
    (hprob : P.real {x | u₁ ≤ Y x} ≤ 1 - c) :
    P.real {x | u₁ + u₂ ≤ e.absRoundoffErr relErr absErr x} ≤ 1 - c ∧
      c ≤ P.real {x | e.absRoundoffErr relErr absErr x < u₁ + u₂} := by
  have hY_ae : ∀ᵐ x ∂P, e.absRoundoffErr relErr absErr x ≤ Y x + u₂ := by
    filter_upwards [hF, hR₂] with x hxF hxR
    exact (e.absRoundoffErr_le relErr absErr x).trans (add_le_add hxF hxR)
  have hprob' : P.real {x | u₁ + u₂ ≤ Y x + u₂} ≤ 1 - c := by
    simpa only [add_le_add_iff_right] using hprob
  refine ⟨(ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)).trans hprob, ?_⟩
  · filter_upwards [hF, hR₂] with x hxF hxR hle; linarith [e.absRoundoffErr_le relErr absErr x]
  · linarith [prob_lt_ge_of_ae_le (hY_meas.add_const u₂) hY_ae hprob']

private theorem symbolicExpectPoly_add {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (a b : MvPolynomial (PNVar m) ℝ) :
    symbolicExpectPoly D (a + b) = symbolicExpectPoly D a + symbolicExpectPoly D b := by
  simp only [symbolicExpectPoly_eq_integral hD, pnEval_add]
  exact integral_add (integrable_pnEval hD a) (integrable_pnEval hD b)

private theorem symbolicExpectPoly_sub {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (a b : MvPolynomial (PNVar m) ℝ) :
    symbolicExpectPoly D (a - b) = symbolicExpectPoly D a - symbolicExpectPoly D b := by
  simp only [symbolicExpectPoly_eq_integral hD, pnEval_sub]
  exact integral_sub (integrable_pnEval hD a) (integrable_pnEval hD b)

private theorem symbolicExpectPoly_C_mul {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (c : ℝ) (a : MvPolynomial (PNVar m) ℝ) :
    symbolicExpectPoly D (MvPolynomial.C c * a) = c * symbolicExpectPoly D a := by
  simp only [symbolicExpectPoly_eq_integral hD, pnEval_mul, pnEval_C]
  exact integral_const_mul c _

private theorem symbolicExpectPoly_C {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)] (c : ℝ) :
    symbolicExpectPoly D (MvPolynomial.C c) = c := by
  simp [symbolicExpectPoly_eq_integral hD]

/-! ### 2. Naive Markov (NM) Algorithm and Soundness (Section 4.2.1, Algorithm 2, Theorem 3) -/

/-- First-order threshold `U_c^{(1)} = ε * (E[p(x)^n] / (1 - c))^(1/n)` (Algorithm 2). -/
def nmFirstOrderThreshold {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (f : ArithExpr m) (ε c : ℝ) (n : ℕ) : ℝ :=
  ε * (symbolicExpectPoly D (pnDecomp sign f.partialEPoly ^ n) / (1 - c)) ^ (1 / (n : ℝ))

theorem nmFirstOrderThreshold_def {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (f : ArithExpr m) (ε c : ℝ) (n : ℕ) :
    nmFirstOrderThreshold D sign f ε c n = ε *
      (symbolicExpectPoly D (pnDecomp sign f.partialEPoly ^ n) / (1 - c)) ^ (1 / (n : ℝ)) := by
  rfl

/-- Total round-off error threshold `U_c^* = U_c^{(1)} + U^{(2)}` synthesized by Algorithm 2. -/
def nmThreshold {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (f : ArithExpr m) (ε c : ℝ) (n : ℕ) (u₂ : ℝ) : ℝ :=
  nmFirstOrderThreshold D sign f ε c n + u₂

theorem nmThreshold_def {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (f : ArithExpr m) (ε c : ℝ) (n : ℕ) (u₂ : ℝ) :
    nmThreshold D sign f ε c n u₂ = nmFirstOrderThreshold D sign f ε c n + u₂ := by rfl

private theorem symbolicExpectPoly_pow_nonneg {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (sign : Fin m → VarSign)
    (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x) (f : ArithExpr m) (n : ℕ) :
    0 ≤ symbolicExpectPoly D (pnDecomp sign f.partialEPoly ^ n) := by
  rw [symbolicExpectPoly_pow_eq_integral hD]
  exact integral_nonneg_of_ae (hSign.mono fun _ hx ↦ pow_nonneg (pnDecomp_nonneg hx _) n)

/-- `nmFirstOrderThreshold` is non-negative when `0 ≤ ε`, `c < 1`, and `SignValid sign x` a.e. -/
theorem nmFirstOrderThreshold_nonneg {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (f : ArithExpr m) {ε c : ℝ} (hε : 0 ≤ ε) (hc : c < 1) (n : ℕ)
    (hD : ∀ j, HasAllMoments (D j)) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x) :
    0 ≤ nmFirstOrderThreshold D sign f ε c n :=
  nmFirstOrderThreshold_def .. ▸ mul_nonneg hε (Real.rpow_nonneg
    (div_nonneg (symbolicExpectPoly_pow_nonneg hD sign hSign f n) (sub_pos.mpr hc).le) _)

private theorem prob_pnEval_mul_gt_zero_of_moment_zero {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (sign : Fin m → VarSign)
    (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    (f : ArithExpr m) {ε c : ℝ} (hc : c < 1) {n : ℕ} (hn_ne : n ≠ 0)
    (hmom_zero : symbolicExpectPoly D (pnDecomp sign f.partialEPoly ^ n) = 0) :
    (∀ᵐ x ∂Measure.pi D, pnEval x (pnDecomp sign f.partialEPoly) = 0) ∧
      (Measure.pi D).real {x | (0 : ℝ) < pnEval x (pnDecomp sign f.partialEPoly) * ε} ≤
        1 - c := by
  set P := Measure.pi D; set p := pnDecomp sign f.partialEPoly
  have hae0 : (fun x ↦ pnEval x p ^ n) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hSign.mono fun _ hx ↦ pow_nonneg (pnDecomp_nonneg hx _) n)
      (integrable_pnEval_pow hD p n)).mp ((symbolicExpectPoly_pow_eq_integral hD p n).symm.trans
        hmom_zero)
  have hp0 : ∀ᵐ x ∂P, pnEval x p = 0 := hae0.mono fun _ hx ↦ (pow_eq_zero_iff hn_ne).mp hx
  have hnot : ∀ᵐ x ∂P, ¬ ((0 : ℝ) < pnEval x p * ε) := by
    filter_upwards [hp0] with x hx; rw [hx, zero_mul]; exact lt_irrefl 0
  have hnull : P {x | (0 : ℝ) < pnEval x p * ε} = 0 := by simpa using ae_iff.mp hnot
  refine ⟨hp0, ?_⟩; rw [measureReal_def, hnull, ENNReal.toReal_zero]; linarith

/-- First-order NM bound (Theorem 3 first-order step): Markov's inequality on
`(pnEval x p * ε)^n` gives `P.real {x | U_c^{(1)} ≤ pnEval x p * ε} ≤ 1 - c` and
`P.real {x | U_c^{(1)} ≤ f.firstOrderTerm x (relErr x)} ≤ 1 - c`. -/
theorem nm_firstOrder_bound {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    {f : ArithExpr m} (hf : f.IsConstDivFree) {relErr : (Fin m → ℝ) → Fin f.opCount → ℝ}
    {ε c : ℝ} (hε : 0 < ε) (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hc : c ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n)
    (hmom_pos : 0 < symbolicExpectPoly D (pnDecomp sign f.partialEPoly ^ n)) :
    (Measure.pi D).real
        {x | nmFirstOrderThreshold D sign f ε c n ≤
          pnEval x (pnDecomp sign f.partialEPoly) * ε} ≤ 1 - c ∧
      (Measure.pi D).real
        {x | nmFirstOrderThreshold D sign f ε c n ≤ f.firstOrderTerm x (relErr x)} ≤ 1 - c := by
  set P := Measure.pi D; set p := pnDecomp sign f.partialEPoly
  set u₁ := nmFirstOrderThreshold D sign f ε c n
  have hn_ne : n ≠ 0 := by omega
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc.2
  have hmom_eq := symbolicExpectPoly_pow_eq_integral hD p n
  have hu₁_pos : 0 < u₁ := mul_pos hε (Real.rpow_pos_of_pos (div_pos hmom_pos h1mc_pos) _)
  have hu₁_pow : u₁ ^ n = ε ^ n * (∫ x, pnEval x p ^ n ∂P) / (1 - c) := by
    rw [show u₁ = nmFirstOrderThreshold D sign f ε c n from rfl, nmFirstOrderThreshold_def,
      mul_pow, one_div, Real.rpow_inv_natCast_pow (div_nonneg hmom_pos.le h1mc_pos.le) hn_ne,
      hmom_eq, mul_div_assoc']
  have hp_int : Integrable (fun x ↦ |pnEval x p * ε| ^ n) P :=
    ((integrable_abs_pnEval_pow hD p n).mul_const (|ε| ^ n)).congr (ae_of_all _ fun x ↦ by
      change |pnEval x p| ^ n * |ε| ^ n = |pnEval x p * ε| ^ n; rw [← mul_pow, abs_mul])
  have hint_eq : ∫ x, |pnEval x p * ε| ^ n ∂P = ε ^ n * ∫ x, pnEval x p ^ n ∂P := by
    rw [integral_congr_ae (hSign.mono fun x hx ↦ by
      rw [abs_of_nonneg (mul_nonneg (pnDecomp_nonneg hx f.partialEPoly) hε.le), mul_pow,
        mul_comm]), integral_const_mul]
  have hY_le : P.real {x | u₁ ≤ pnEval x p * ε} ≤ 1 - c := by
    refine (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hx ↦
      hx.trans (le_abs_self _))).trans ((markov_abs_pow_ineq (P := P)
        (X := fun x ↦ pnEval x p * ε) hn hu₁_pos hp_int).trans_eq ?_)
    rw [hint_eq, hu₁_pow, div_div_eq_mul_div, mul_comm (ε ^ n * _),
      mul_div_cancel_right₀ _ (mul_pos (pow_pos hε n) (hmom_eq ▸ hmom_pos)).ne']
  have hF_ae : {x | u₁ ≤ f.firstOrderTerm x (relErr x)} ≤ᵐ[P] {x | u₁ ≤ pnEval x p * ε} :=
    hSign.mp (hRel.mono fun _ hxRel hx hle ↦
      hle.trans (firstOrderTerm_le_pnDecomp_of_isConstDivFree hf sign hx hxRel))
  exact ⟨hY_le, (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hF_ae)).trans hY_le⟩

/-- **Theorem 3** (`thm:nmcorrect`, `alg:nm`): if `0 < ε`, `1 ≤ n`, `c ∈ (0, 1)`,
`0 < E[p(x)^n]`, and `|R₂| ≤ u₂` a.e., then `U_c^* = nmThreshold D sign f ε c n u₂` satisfies
`P.real {x | U_c^* ≤ err} ≤ 1 - c` and `c ≤ P.real {x | err < U_c^*}`. -/
theorem nm_correct {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    {f : ArithExpr m} (hf : f.IsConstDivFree)
    {relErr absErr : (Fin m → ℝ) → Fin f.opCount → ℝ} {ε c u₂ : ℝ} (hε : 0 < ε)
    (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hR₂ : ∀ᵐ x ∂Measure.pi D, |f.taylorRem₂ x (relErr x) (absErr x)| ≤ u₂)
    (hc : c ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n)
    (hmom_pos : 0 < symbolicExpectPoly D (pnDecomp sign f.partialEPoly ^ n)) :
    (Measure.pi D).real
        {x | nmThreshold D sign f ε c n u₂ ≤ f.absRoundoffErr relErr absErr x} ≤ 1 - c ∧
      c ≤ (Measure.pi D).real
        {x | f.absRoundoffErr relErr absErr x < nmThreshold D sign f ε c n u₂} :=
  nmThreshold_def .. ▸ absRoundoffErr_prob_ge_le f relErr absErr
    (measurable_pnEval _ |>.mul_const ε)
    (hSign.mp (hRel.mono fun _ hxRel hx ↦ firstOrderTerm_le_pnDecomp_of_isConstDivFree hf sign hx
      hxRel))
    hR₂ (nm_firstOrder_bound hD sign hSign hf hε hRel hc hn hmom_pos).1

/-- Division-free specialization of Theorem 3 (`nm_correct`). -/
theorem nm_correct_of_isDivFree {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    {f : ArithExpr m} (hf : f.IsDivFree)
    {relErr absErr : (Fin m → ℝ) → Fin f.opCount → ℝ} {ε c u₂ : ℝ} (hε : 0 < ε)
    (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hR₂ : ∀ᵐ x ∂Measure.pi D, |f.taylorRem₂ x (relErr x) (absErr x)| ≤ u₂)
    (hc : c ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n)
    (hmom_pos : 0 < symbolicExpectPoly D (pnDecomp sign f.partialEPoly ^ n)) :
    (Measure.pi D).real
        {x | nmThreshold D sign f ε c n u₂ ≤ f.absRoundoffErr relErr absErr x} ≤ 1 - c ∧
      c ≤ (Measure.pi D).real
        {x | f.absRoundoffErr relErr absErr x < nmThreshold D sign f ε c n u₂} :=
  nm_correct hD sign hSign hf.isConstDivFree hε hRel hR₂ hc hn hmom_pos

/-- Unconditional strict-exceedance version of Theorem 3 (`nm_correct_strict`) without assuming
`0 < E[p(x)^n]` or `0 < ε`. -/
theorem nm_correct_strict {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    {f : ArithExpr m} (hf : f.IsConstDivFree)
    {relErr absErr : (Fin m → ℝ) → Fin f.opCount → ℝ} {ε c u₂ : ℝ} (hε : 0 ≤ ε)
    (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hR₂ : ∀ᵐ x ∂Measure.pi D, |f.taylorRem₂ x (relErr x) (absErr x)| ≤ u₂)
    (hc : c ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi D).real
        {x | nmThreshold D sign f ε c n u₂ < f.absRoundoffErr relErr absErr x} ≤ 1 - c ∧
      c ≤ (Measure.pi D).real
        {x | f.absRoundoffErr relErr absErr x ≤ nmThreshold D sign f ε c n u₂} := by
  set P := Measure.pi D; set p := pnDecomp sign f.partialEPoly
  have hn_ne : n ≠ 0 := by omega
  have hF_le : ∀ᵐ x ∂P, f.firstOrderTerm x (relErr x) ≤ pnEval x p * ε :=
    hSign.mp (hRel.mono fun _ hxRel hx ↦ firstOrderTerm_le_pnDecomp_of_isConstDivFree hf sign hx
      hxRel)
  have hY_prob : P.real {x | nmFirstOrderThreshold D sign f ε c n < pnEval x p * ε} ≤ 1 - c := by
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · rw [show {x | nmFirstOrderThreshold D sign f 0 c n < pnEval x p * 0} = ∅ from by
        ext; simp [nmFirstOrderThreshold_def], measureReal_empty]; linarith [hc.2]
    · rcases eq_or_lt_of_le (symbolicExpectPoly_pow_nonneg hD sign hSign f n) with hm0 | hm_pos
      · rw [show nmFirstOrderThreshold D sign f ε c n = 0 by
          rw [nmFirstOrderThreshold_def, ← hm0, zero_div, Real.zero_rpow (by positivity),
            mul_zero]]
        exact (prob_pnEval_mul_gt_zero_of_moment_zero hD sign hSign f hc.2 hn_ne hm0.symm).2
      · exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
          (nm_firstOrder_bound hD sign hSign hf hε_pos hRel hc hn hm_pos).1
  exact nmThreshold_def .. ▸ absRoundoffErr_prob_gt_le f relErr absErr
    (measurable_pnEval p |>.mul_const ε) hF_le hR₂ hY_prob

/-- Counterexample to Theorem 3 when `E[p(x)^n] = 0`: for `f(x) = 0 * x₀` over `Uniform[-1, 1]`
with `u₂ = δ`, every standing assumption holds, `U_c^* = δ > 0`,
yet `P[err ≥ U_c^*] = 1 > 1 - c`. -/
theorem nm_zero_moment_counterexample :
    let f : ArithExpr 1 := .mul (.const 0) (.var 0)
    let D : Fin 1 → Measure ℝ := fun _ ↦ uniformMeasure (-1) 1
    let sign : Fin 1 → VarSign := fun _ ↦ .spanning
    let ε : ℝ := (2 : ℝ) ^ (-24 : ℤ); let δ : ℝ := (2 : ℝ) ^ (-150 : ℤ)
    let c : ℝ := (99 : ℝ) / 100
    let relErr : (Fin 1 → ℝ) → Fin f.opCount → ℝ := fun _ _ ↦ 0
    let absErr : (Fin 1 → ℝ) → Fin f.opCount → ℝ := fun _ _ ↦ δ
    f.IsDivFree ∧ 1 ≤ f.opCount ∧ 0 < ε ∧ 0 < δ ∧ c ∈ Set.Ioo 0 1 ∧
      (∀ x, ∀ i, |relErr x i| ≤ ε) ∧ (∀ x, ∀ i, |absErr x i| ≤ δ) ∧
      (∀ x rel' abs', (∀ i, |rel' i| ≤ ε) → (∀ i, |abs' i| ≤ δ) →
        |f.taylorRem₂ x rel' abs'| ≤ δ) ∧
      0 < nmThreshold D sign f ε c 2 δ ∧
      1 - c < (Measure.pi D).real
        {x | nmThreshold D sign f ε c 2 δ ≤ f.absRoundoffErr relErr absErr x} := by
  dsimp only
  set f : ArithExpr 1 := .mul (.const 0) (.var 0)
  set D : Fin 1 → Measure ℝ := fun _ ↦ uniformMeasure (-1) 1
  set sign : Fin 1 → VarSign := fun _ ↦ .spanning
  set ε : ℝ := (2 : ℝ) ^ (-24 : ℤ); set δ : ℝ := (2 : ℝ) ^ (-150 : ℤ)
  set c : ℝ := (99 : ℝ) / 100
  set relErr : (Fin 1 → ℝ) → Fin f.opCount → ℝ := fun _ _ ↦ 0
  set absErr : (Fin 1 → ℝ) → Fin f.opCount → ℝ := fun _ _ ↦ δ
  have hD_prob : ∀ j : Fin 1, IsProbabilityMeasure (D j) :=
    fun _ ↦ isProbabilityMeasure_uniformMeasure (by norm_num)
  have hε_pos : 0 < ε := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hdiv : f.IsDivFree := by simp [f]
  have hpartial0 : ∀ x : Fin 1 → ℝ, ∀ i : Fin f.opCount, f.partialE x i = 0 := fun x i ↦ by
    rw [Fin.ext ((Nat.lt_one_iff.mp i.isLt).trans (Fin.val_last (0 + 0)).symm),
      ArithExpr.partialE_mul_last]; simp
  have hfl : ∀ (x : Fin 1 → ℝ) (rel' abs' : Fin f.opCount → ℝ),
      f.flModel x rel' abs' = abs' ⟨0, by decide⟩ := fun x rel' abs' ↦ by simp [f, lastErr_def]
  have heval0 : ∀ x : Fin 1 → ℝ, f.eval x = 0 := fun x ↦ by simp [f]
  have hp_zero : pnDecomp sign f.partialEPoly = 0 := by
    have hpe0 : ∀ i : Fin f.opCount, f.partialEPoly i = 0 := fun i ↦ MvPolynomial.funext fun x ↦
      by rw [ArithExpr.eval_partialEPoly hdiv x i, hpartial0 x i]; simp
    simp [pnDecomp_def, hpe0, absBoundPoly_def, pnTransformPoly_def, posTermsPoly_def,
      negTermsPoly_def]
  have hu_eq : nmThreshold D sign f ε c 2 δ = δ := by
    rw [nmThreshold_def, nmFirstOrderThreshold_def, hp_zero, zero_pow (by decide),
      symbolicExpectPoly_zero, zero_div, Real.zero_rpow (by norm_num), mul_zero, zero_add]
  have hset : {x : Fin 1 → ℝ | nmThreshold D sign f ε c 2 δ ≤ f.absRoundoffErr relErr absErr x} =
      Set.univ := by
    ext x; change nmThreshold D sign f ε c 2 δ ≤ f.absRoundoffErr relErr absErr x ↔ x ∈ Set.univ
    rw [hu_eq, ArithExpr.absRoundoffErr_apply, hfl, heval0, sub_zero, abs_of_pos hδ_pos]; simp
  refine ⟨hdiv, by decide, hε_pos, hδ_pos, by norm_num [c],
    fun _ _ ↦ by simpa [relErr] using hε_pos.le, fun _ _ ↦ by simp [abs_of_pos hδ_pos],
    fun x rel' abs' _ habs' ↦ ?_, by simpa [hu_eq] using hδ_pos, ?_⟩
  · rw [ArithExpr.taylorRem₂_def, hfl, heval0]; simpa [hpartial0] using habs' ⟨0, by decide⟩
  · rw [hset, @probReal_univ _ _ _ (@Measure.pi.instIsProbabilityMeasure _ _ _ _ D hD_prob)]
    norm_num [c]

/-! ### 3. CMB Algorithm, Monotonicity, and Soundness (Section 4.2.2, Alg 3, Thm 4 & 5) -/

/-- Symbolic polynomial `K_u(x) = p(x) * ε - u` over `PNVar m` used in the CMB method. -/
def cmbAuxPoly {m : ℕ} (p : MvPolynomial (PNVar m) ℝ) (ε u : ℝ) : MvPolynomial (PNVar m) ℝ :=
  p * MvPolynomial.C ε - MvPolynomial.C u

theorem cmbAuxPoly_def {m : ℕ} (p : MvPolynomial (PNVar m) ℝ) (ε u : ℝ) :
    cmbAuxPoly p ε u = p * MvPolynomial.C ε - MvPolynomial.C u := by rfl

@[simp, grind =] theorem pnEval_cmbAuxPoly {m : ℕ} (x : Fin m → ℝ)
    (p : MvPolynomial (PNVar m) ℝ) (ε u : ℝ) :
    pnEval x (cmbAuxPoly p ε u) = pnEval x p * ε - u := by simp [cmbAuxPoly_def]

/-- Symbolic CMB probability flag `E[(K_u - E[K_u])^n] / (E[K_u])^n` via `symbolicExpectPoly`. -/
def cmbFlagSym {m : ℕ} (D : Fin m → Measure ℝ) (p : MvPolynomial (PNVar m) ℝ)
    (ε u : ℝ) (n : ℕ) : ℝ :=
  let μ := symbolicExpectPoly D (cmbAuxPoly p ε u)
  symbolicExpectPoly D ((cmbAuxPoly p ε u - MvPolynomial.C μ) ^ n) / μ ^ n

theorem cmbFlagSym_def {m : ℕ} (D : Fin m → Measure ℝ) (p : MvPolynomial (PNVar m) ℝ)
    (ε u : ℝ) (n : ℕ) :
    cmbFlagSym D p ε u n =
      let μ := symbolicExpectPoly D (cmbAuxPoly p ε u)
      symbolicExpectPoly D ((cmbAuxPoly p ε u - MvPolynomial.C μ) ^ n) / μ ^ n := by rfl

/-- Exact identification of `cmbFlagSym` with `cmbFlagVal` under `HasAllMoments`. -/
theorem cmbFlagSym_eq_cmbFlagVal {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (p : MvPolynomial (PNVar m) ℝ) (ε u : ℝ) (n : ℕ) :
    cmbFlagSym D p ε u n = cmbFlagVal (Measure.pi D) (fun x ↦ pnEval x p * ε - u) n := by
  rw [cmbFlagSym_def, cmbFlagVal_def]
  have hμ : symbolicExpectPoly D (cmbAuxPoly p ε u) =
      ∫ x, (pnEval x p * ε - u) ∂Measure.pi D := by
    simp [symbolicExpectPoly_eq_integral hD]
  dsimp only; rw [hμ]; congr 1
  simp [symbolicExpectPoly_eq_integral hD]

private theorem integrable_cmbAuxPoly_pow {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (p : MvPolynomial (PNVar m) ℝ) (ε u : ℝ) (n : ℕ) :
    Integrable (fun x ↦
      (pnEval x p * ε - u - ∫ x', (pnEval x' p * ε - u) ∂Measure.pi D) ^ n) (Measure.pi D) := by
  set μ := ∫ x', (pnEval x' p * ε - u) ∂Measure.pi D
  rw [show (fun x ↦ (pnEval x p * ε - u - μ) ^ n) =
      fun x ↦ pnEval x ((cmbAuxPoly p ε u - MvPolynomial.C μ) ^ n) from
    funext fun x ↦ by simp]
  exact integrable_pnEval hD _

/-- **Theorem 4** (`thm:cmb-flag`): for fixed `u`, even `n`, and `μ = E[p(x) * ε - u] < 0`,
`P.real {x | u ≤ f.firstOrderTerm x (relErr x)}` is bounded by `cmbFlagSym` and `cmbFlagVal`. -/
theorem cmb_flag_bound {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    {f : ArithExpr m} {relErr : (Fin m → ℝ) → Fin f.opCount → ℝ}
    (p : MvPolynomial (PNVar m) ℝ) {ε u : ℝ} {n : ℕ} (hn : Even n)
    (hp : ∀ᵐ x ∂Measure.pi D, f.firstOrderTerm x (relErr x) ≤ pnEval x p * ε)
    (hμ : symbolicExpectPoly D (cmbAuxPoly p ε u) < 0) :
    (Measure.pi D).real {x | u ≤ f.firstOrderTerm x (relErr x)} ≤ cmbFlagSym D p ε u n ∧
      (Measure.pi D).real {x | u ≤ f.firstOrderTerm x (relErr x)} ≤
        cmbFlagVal (Measure.pi D) (fun x ↦ pnEval x p * ε - u) n := by
  have hμ_int : ∫ x, (pnEval x p * ε - u) ∂Measure.pi D < 0 := by
    simpa [symbolicExpectPoly_eq_integral hD] using hμ
  have hval := cmbFlag_prob_le (P := Measure.pi D) hn hp ((integrable_pnEval hD p).mul_const ε)
    (integrable_cmbAuxPoly_pow hD p ε u n) hμ_int
  exact ⟨hval.trans_eq (cmbFlagSym_eq_cmbFlagVal hD p ε u n).symm, hval⟩

/-- Appendix C (`sec:flagmono`): `cmbFlagSym` is antitone on `Ioi (E[p] * ε)` for even `n`. -/
theorem antitoneOn_cmbFlagSym {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (p : MvPolynomial (PNVar m) ℝ) (ε : ℝ) {n : ℕ} (hn : Even n) :
    AntitoneOn (fun u ↦ cmbFlagSym D p ε u n) (Set.Ioi (symbolicExpectPoly D p * ε)) := by
  have hanti :=
    antitoneOn_cmbFlagVal (P := Measure.pi D) hn ((integrable_pnEval hD p).mul_const ε)
  rw [integral_mul_const, ← symbolicExpectPoly_eq_integral hD p] at hanti
  intro u hu v hv huv; dsimp only
  simpa [cmbFlagSym_eq_cmbFlagVal hD] using hanti hu hv huv

/-- Appendix C (`sec:flagmono`): `cmbFlagSym` is strictly antitone on `Ioi (E[p] * ε)` when `n`
is even, `0 < n`, and the `n`-th central moment is positive. -/
theorem strictAntiOn_cmbFlagSym {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (p : MvPolynomial (PNVar m) ℝ) (ε : ℝ) {n : ℕ} (hn : Even n) (hn_pos : 0 < n)
    (hnum_pos : 0 < symbolicExpectPoly D
      ((p * MvPolynomial.C ε - MvPolynomial.C (symbolicExpectPoly D p * ε)) ^ n)) :
    StrictAntiOn (fun u ↦ cmbFlagSym D p ε u n) (Set.Ioi (symbolicExpectPoly D p * ε)) := by
  have hmean : ∫ x, pnEval x p * ε ∂Measure.pi D = symbolicExpectPoly D p * ε := by
    rw [integral_mul_const, symbolicExpectPoly_eq_integral hD p]
  have hnum_pos' : 0 < ∫ x, (pnEval x p * ε - ∫ x', pnEval x' p * ε ∂Measure.pi D) ^ n
      ∂Measure.pi D := by
    simpa [hmean, symbolicExpectPoly_eq_integral hD] using hnum_pos
  have hstrict := strictAntiOn_cmbFlagVal (P := Measure.pi D) hn hn_pos
    ((integrable_pnEval hD p).mul_const ε) hnum_pos'
  rw [hmean] at hstrict; intro u hu v hv huv; dsimp only
  simpa [cmbFlagSym_eq_cmbFlagVal hD] using hstrict hu hv huv

/-- Lower search endpoint `ℓ = E[p(x)] * ε` in Algorithm 3 (`alg:cmb`). -/
def cmbLeftEndpoint {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (f : ArithExpr m) (ε : ℝ) : ℝ :=
  symbolicExpectPoly D (pnDecomp sign f.partialEPoly) * ε

theorem cmbLeftEndpoint_def {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (f : ArithExpr m) (ε : ℝ) :
    cmbLeftEndpoint D sign f ε = symbolicExpectPoly D (pnDecomp sign f.partialEPoly) * ε := by
  rfl

/-- Upper search endpoint `r = nmFirstOrderThreshold D sign f ε c n` in Algorithm 3. -/
def cmbRightEndpoint {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (f : ArithExpr m) (ε c : ℝ) (n : ℕ) : ℝ :=
  nmFirstOrderThreshold D sign f ε c n

theorem cmbRightEndpoint_def {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (f : ArithExpr m) (ε c : ℝ) (n : ℕ) :
    cmbRightEndpoint D sign f ε c n = nmFirstOrderThreshold D sign f ε c n := by rfl

/-- First-order threshold `U_c^{(1)}` returned by Algorithm 3 (`alg:cmb`) after `steps`. -/
def cmbFirstOrderThreshold {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (f : ArithExpr m) (ε c : ℝ) (n steps : ℕ) : ℝ :=
  let p := pnDecomp sign f.partialEPoly
  let ℓ := cmbLeftEndpoint D sign f ε
  let r := cmbRightEndpoint D sign f ε c n
  if cmbFlagSym D p ε r n < 1 - c then
    binarySearchCmb (fun u ↦ cmbFlagSym D p ε u n) (1 - c) ℓ r steps
  else r

theorem cmbFirstOrderThreshold_def {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (f : ArithExpr m) (ε c : ℝ) (n steps : ℕ) :
    cmbFirstOrderThreshold D sign f ε c n steps =
      let p := pnDecomp sign f.partialEPoly
      let ℓ := cmbLeftEndpoint D sign f ε
      let r := cmbRightEndpoint D sign f ε c n
      if cmbFlagSym D p ε r n < 1 - c then
        binarySearchCmb (fun u ↦ cmbFlagSym D p ε u n) (1 - c) ℓ r steps
      else r := by rfl

/-- Total round-off error threshold `U_c^* = U_c^{(1)} + U^{(2)}` synthesized by Algorithm 3. -/
def cmbThreshold {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (f : ArithExpr m) (ε c : ℝ) (n steps : ℕ) (u₂ : ℝ) : ℝ :=
  cmbFirstOrderThreshold D sign f ε c n steps + u₂

theorem cmbThreshold_def {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (f : ArithExpr m) (ε c : ℝ) (n steps : ℕ) (u₂ : ℝ) :
    cmbThreshold D sign f ε c n steps u₂ =
      cmbFirstOrderThreshold D sign f ε c n steps + u₂ := by rfl

/-- Strict separation `cmbLeftEndpoint < cmbRightEndpoint` when `0 < ε`, `c ∈ (0, 1)`, `2 ≤ n`,
and `0 < E[p(x)^n]`. -/
theorem cmbLeftEndpoint_lt_cmbRightEndpoint {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    (f : ArithExpr m) {ε c : ℝ} (hε : 0 < ε) (hc : c ∈ Set.Ioo 0 1) {n : ℕ} (hn : 2 ≤ n)
    (hmom_pos : 0 < symbolicExpectPoly D (pnDecomp sign f.partialEPoly ^ n)) :
    cmbLeftEndpoint D sign f ε < cmbRightEndpoint D sign f ε c n := by
  set p := pnDecomp sign f.partialEPoly
  have hsep := mean_mul_lt_rpow_moment (hSign.mono fun _ hx ↦ pnDecomp_nonneg hx f.partialEPoly)
    hε hc hn (integrable_pnEval_pow hD p n)
    ((symbolicExpectPoly_pow_eq_integral hD p n).symm ▸ hmom_pos)
  rw [← symbolicExpectPoly_eq_integral hD p, ← symbolicExpectPoly_pow_eq_integral hD p n,
    mul_comm ε] at hsep
  simpa [cmbLeftEndpoint_def, cmbRightEndpoint_def, nmFirstOrderThreshold_def, mul_comm] using
    hsep

/-- The CMB first-order threshold never exceeds the NM first-order threshold. -/
theorem cmbFirstOrderThreshold_le_nmFirstOrderThreshold {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    (f : ArithExpr m) {ε c : ℝ} (hε : 0 < ε) (hc : c ∈ Set.Ioo 0 1) {n : ℕ} (hn : 2 ≤ n)
    (hmom_pos : 0 < symbolicExpectPoly D (pnDecomp sign f.partialEPoly ^ n)) (steps : ℕ) :
    cmbFirstOrderThreshold D sign f ε c n steps ≤ nmFirstOrderThreshold D sign f ε c n := by
  rw [cmbFirstOrderThreshold_def]; dsimp only; split_ifs
  · exact (binarySearchCmb_mem_Ioc _ (1 - c) _ _ steps
      (cmbLeftEndpoint_lt_cmbRightEndpoint hD sign hSign f hε hc hn hmom_pos)).2
  · exact le_rfl

private theorem symbolicExpectPoly_cmbAuxPoly_eq {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (p : MvPolynomial (PNVar m) ℝ) (ε u : ℝ) :
    symbolicExpectPoly D (cmbAuxPoly p ε u) = symbolicExpectPoly D p * ε - u := by
  rw [cmbAuxPoly_def, symbolicExpectPoly_sub hD, mul_comm p, symbolicExpectPoly_C_mul hD,
    symbolicExpectPoly_C hD, mul_comm ε]

private theorem cmbFirstOrderThreshold_prob_ge_le {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    {f : ArithExpr m} (hf : f.IsConstDivFree)
    {relErr : (Fin m → ℝ) → Fin f.opCount → ℝ} {ε c : ℝ}
    (hε : 0 < ε) (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hc : c ∈ Set.Ioo 0 1) {n : ℕ} (hn_even : Even n) (hn_pos : 0 < n) (steps : ℕ)
    (hmom_pos : 0 < symbolicExpectPoly D (pnDecomp sign f.partialEPoly ^ n)) :
    (Measure.pi D).real
        {x | cmbFirstOrderThreshold D sign f ε c n steps ≤
          pnEval x (pnDecomp sign f.partialEPoly) * ε} ≤ 1 - c := by
  set p := pnDecomp sign f.partialEPoly
  have hn2 : 2 ≤ n := by obtain ⟨k, hk⟩ := hn_even; omega
  rw [cmbFirstOrderThreshold_def]; dsimp only; split_ifs with hcond
  · have hlt := cmbLeftEndpoint_lt_cmbRightEndpoint hD sign hSign f hε hc hn2 hmom_pos
    have hmem := binarySearchCmb_mem_Ioc (fun u ↦ cmbFlagSym D p ε u n) (1 - c)
      (cmbLeftEndpoint D sign f ε) (cmbRightEndpoint D sign f ε c n) steps hlt
    have hle := binarySearchCmb_le (fun u ↦ cmbFlagSym D p ε u n) (1 - c)
      (cmbLeftEndpoint D sign f ε) (cmbRightEndpoint D sign f ε c n) steps hcond.le
    set u₁ := binarySearchCmb (fun u ↦ cmbFlagSym D p ε u n) (1 - c)
      (cmbLeftEndpoint D sign f ε) (cmbRightEndpoint D sign f ε c n) steps
    have hμ : ∫ x, (pnEval x p * ε - u₁) ∂Measure.pi D < 0 := by
      rw [show (fun x ↦ pnEval x p * ε - u₁) = fun x ↦ pnEval x (cmbAuxPoly p ε u₁) from
        funext fun x ↦ (pnEval_cmbAuxPoly x p ε u₁).symm, ← symbolicExpectPoly_eq_integral hD,
        symbolicExpectPoly_cmbAuxPoly_eq hD p ε u₁]
      exact sub_neg.mpr hmem.1
    exact ((cmbFlag_prob_le (P := Measure.pi D) hn_even (F := fun x ↦ pnEval x p * ε)
      (Y := fun x ↦ pnEval x p * ε) (u := u₁) (ae_of_all _ fun _ ↦ le_rfl)
      ((integrable_pnEval hD p).mul_const ε) (integrable_cmbAuxPoly_pow hD p ε u₁ n)
      hμ).trans_eq (cmbFlagSym_eq_cmbFlagVal hD p ε u₁ n).symm).trans hle
  · exact (nm_firstOrder_bound hD sign hSign hf hε hRel hc hn_pos hmom_pos).1

private theorem cmbFirstOrderThreshold_zero_of_eq {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (f : ArithExpr m) {ε c : ℝ} {n : ℕ} (hn_ne : n ≠ 0)
    (hmean0 : symbolicExpectPoly D (pnDecomp sign f.partialEPoly) * ε = 0)
    (hright0 : cmbRightEndpoint D sign f ε c n = 0) (steps : ℕ) :
    cmbFirstOrderThreshold D sign f ε c n steps = 0 := by
  set p := pnDecomp sign f.partialEPoly
  have hℓ0 : cmbLeftEndpoint D sign f ε = 0 := by rw [cmbLeftEndpoint_def]; exact hmean0
  rw [cmbFirstOrderThreshold_def]; dsimp only
  change (if cmbFlagSym D p ε (cmbRightEndpoint D sign f ε c n) n < 1 - c then
    binarySearchCmb (fun u ↦ cmbFlagSym D p ε u n) (1 - c)
      (cmbLeftEndpoint D sign f ε) (cmbRightEndpoint D sign f ε c n) steps
    else cmbRightEndpoint D sign f ε c n) = 0
  rw [hright0, hℓ0, show cmbFlagSym D p ε 0 n = 0 by
    rw [cmbFlagSym_def]; dsimp only
    rw [symbolicExpectPoly_cmbAuxPoly_eq hD p ε 0, hmean0, sub_zero, zero_pow hn_ne, div_zero]]
  split_ifs
  · induction steps with
    | zero => exact binarySearchCmb_zero _ (1 - c) 0 0
    | succ _ ih =>
        rw [binarySearchCmb_succ]; dsimp only; simp only [zero_add, zero_div]
        split_ifs <;> exact ih
  · rfl

/-- **Theorem 5** (`thm:cmbcorrect`, `alg:cmb`): for `0 < ε`, even `n` with `0 < n`,
`c ∈ (0, 1)`, `0 < E[p(x)^n]`, and `|R₂| ≤ u₂` a.e., `U_c^* = cmbThreshold ...` satisfies
`P.real {x | U_c^* ≤ err} ≤ 1 - c` and `c ≤ P.real {x | err < U_c^*}`. -/
theorem cmb_correct {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    {f : ArithExpr m} (hf : f.IsConstDivFree)
    {relErr absErr : (Fin m → ℝ) → Fin f.opCount → ℝ} {ε c u₂ : ℝ} (hε : 0 < ε)
    (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hR₂ : ∀ᵐ x ∂Measure.pi D, |f.taylorRem₂ x (relErr x) (absErr x)| ≤ u₂)
    (hc : c ∈ Set.Ioo 0 1) {n : ℕ} (hn_even : Even n) (hn_pos : 0 < n) (steps : ℕ)
    (hmom_pos : 0 < symbolicExpectPoly D (pnDecomp sign f.partialEPoly ^ n)) :
    (Measure.pi D).real
        {x | cmbThreshold D sign f ε c n steps u₂ ≤ f.absRoundoffErr relErr absErr x} ≤
        1 - c ∧
      c ≤ (Measure.pi D).real
        {x | f.absRoundoffErr relErr absErr x < cmbThreshold D sign f ε c n steps u₂} :=
  cmbThreshold_def .. ▸ absRoundoffErr_prob_ge_le f relErr absErr
    (measurable_pnEval _ |>.mul_const ε)
    (hSign.mp (hRel.mono fun _ hxRel hx ↦ firstOrderTerm_le_pnDecomp_of_isConstDivFree hf sign hx
      hxRel))
    hR₂ (cmbFirstOrderThreshold_prob_ge_le hD sign hSign hf hε hRel hc hn_even hn_pos steps
      hmom_pos)

/-- Strict-exceedance variant of Theorem 5 (`cmb_correct_strict`) without assuming
`0 < E[p(x)^n]` or `0 < ε`. -/
theorem cmb_correct_strict {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    {f : ArithExpr m} (hf : f.IsConstDivFree)
    {relErr absErr : (Fin m → ℝ) → Fin f.opCount → ℝ} {ε c u₂ : ℝ} (hε : 0 ≤ ε)
    (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hR₂ : ∀ᵐ x ∂Measure.pi D, |f.taylorRem₂ x (relErr x) (absErr x)| ≤ u₂)
    (hc : c ∈ Set.Ioo 0 1) {n : ℕ} (hn_even : Even n) (hn_pos : 0 < n) (steps : ℕ) :
    (Measure.pi D).real
        {x | cmbThreshold D sign f ε c n steps u₂ < f.absRoundoffErr relErr absErr x} ≤
        1 - c ∧
      c ≤ (Measure.pi D).real
        {x | f.absRoundoffErr relErr absErr x ≤ cmbThreshold D sign f ε c n steps u₂} := by
  set P := Measure.pi D; set p := pnDecomp sign f.partialEPoly
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hF_le : ∀ᵐ x ∂P, f.firstOrderTerm x (relErr x) ≤ pnEval x p * ε :=
    hSign.mp (hRel.mono fun _ hxRel hx ↦ firstOrderTerm_le_pnDecomp_of_isConstDivFree hf sign hx
      hxRel)
  have hY_prob : P.real
      {x | cmbFirstOrderThreshold D sign f ε c n steps < pnEval x p * ε} ≤ 1 - c := by
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · rw [cmbFirstOrderThreshold_zero_of_eq hD sign f (c := c) hn_ne (mul_zero _) (by
        rw [cmbRightEndpoint_def, nmFirstOrderThreshold_def, zero_mul]) steps,
        show {x | (0 : ℝ) < pnEval x p * 0} = ∅ from by ext; simp, measureReal_empty]
      linarith [hc.2]
    · rcases eq_or_lt_of_le (symbolicExpectPoly_pow_nonneg hD sign hSign f n) with hm0 | hm_pos
      · obtain ⟨hp0, _⟩ := prob_pnEval_mul_gt_zero_of_moment_zero hD sign hSign f (ε := ε)
          hc.2 hn_ne hm0.symm
        have hmean0 : symbolicExpectPoly D p * ε = 0 := by
          rw [symbolicExpectPoly_eq_integral hD p, integral_eq_zero_of_ae hp0, zero_mul]
        have hright0 : cmbRightEndpoint D sign f ε c n = 0 := by
          rw [cmbRightEndpoint_def, nmFirstOrderThreshold_def, ← hm0, zero_div,
            Real.zero_rpow (by positivity), mul_zero]
        rwa [cmbFirstOrderThreshold_zero_of_eq hD sign f hn_ne hmean0 hright0 steps]
      · exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
          (cmbFirstOrderThreshold_prob_ge_le hD sign hSign hf hε_pos hRel hc hn_even hn_pos
            steps hm_pos)
  exact cmbThreshold_def .. ▸ absRoundoffErr_prob_gt_le f relErr absErr
    (measurable_pnEval p |>.mul_const ε) hF_le hR₂ hY_prob

/-! ### 4. Fractional & General Nested-Division CMB Algorithms (Section 4.3, Alg 4, Thm 6 & 7) -/

/-- Auxiliary polynomial `K_u(x) = p(x) * ε - q(x)^2 * u` over `PNVar m` for fractional CMB. -/
def divAuxPoly {m : ℕ} (p : MvPolynomial (PNVar m) ℝ) (q : MvPolynomial (Fin m) ℝ)
    (ε u : ℝ) : MvPolynomial (PNVar m) ℝ :=
  p * MvPolynomial.C ε - MvPolynomial.rename PNVar.orig q ^ 2 * MvPolynomial.C u

theorem divAuxPoly_def {m : ℕ} (p : MvPolynomial (PNVar m) ℝ) (q : MvPolynomial (Fin m) ℝ)
    (ε u : ℝ) :
    divAuxPoly p q ε u =
      p * MvPolynomial.C ε - MvPolynomial.rename PNVar.orig q ^ 2 * MvPolynomial.C u := by rfl

@[simp, grind =] theorem pnEval_rename_orig {m : ℕ} (x : Fin m → ℝ) (q : MvPolynomial (Fin m) ℝ) :
    pnEval x (MvPolynomial.rename PNVar.orig q) = MvPolynomial.eval x q := by
  rw [pnEval_def, MvPolynomial.eval_rename]
  exact congrArg (fun f ↦ MvPolynomial.eval f q) (funext fun j ↦ pnAssign_orig x j)

@[simp, grind =] theorem pnEval_divAuxPoly {m : ℕ} (x : Fin m → ℝ)
    (p : MvPolynomial (PNVar m) ℝ) (q : MvPolynomial (Fin m) ℝ) (ε u : ℝ) :
    pnEval x (divAuxPoly p q ε u) = pnEval x p * ε - MvPolynomial.eval x q ^ 2 * u := by
  simp [divAuxPoly_def]

/-- Symbolic fractional CMB flag `E[(K_u - E[K_u])^n] / (E[K_u])^n` via `symbolicExpectPoly`. -/
def divFlagSym {m : ℕ} (D : Fin m → Measure ℝ) (p : MvPolynomial (PNVar m) ℝ)
    (q : MvPolynomial (Fin m) ℝ) (ε u : ℝ) (n : ℕ) : ℝ :=
  let μ := symbolicExpectPoly D (divAuxPoly p q ε u)
  symbolicExpectPoly D ((divAuxPoly p q ε u - MvPolynomial.C μ) ^ n) / μ ^ n

theorem divFlagSym_def {m : ℕ} (D : Fin m → Measure ℝ) (p : MvPolynomial (PNVar m) ℝ)
    (q : MvPolynomial (Fin m) ℝ) (ε u : ℝ) (n : ℕ) :
    divFlagSym D p q ε u n =
      let μ := symbolicExpectPoly D (divAuxPoly p q ε u)
      symbolicExpectPoly D ((divAuxPoly p q ε u - MvPolynomial.C μ) ^ n) / μ ^ n := by rfl

/-- Exact identification of `divFlagSym` with `divFlagVal` under `HasAllMoments`. -/
theorem divFlagSym_eq_divFlagVal {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (p : MvPolynomial (PNVar m) ℝ)
    (q : MvPolynomial (Fin m) ℝ) (ε u : ℝ) (n : ℕ) :
    divFlagSym D p q ε u n =
      divFlagVal (Measure.pi D) (fun x ↦ pnEval x p) (fun x ↦ MvPolynomial.eval x q) ε u n := by
  rw [divFlagSym_def, divFlagVal_def, cmbFlagVal_def]
  have hμ : symbolicExpectPoly D (divAuxPoly p q ε u) =
      ∫ x, (pnEval x p * ε - MvPolynomial.eval x q ^ 2 * u) ∂Measure.pi D := by
    simp [symbolicExpectPoly_eq_integral hD]
  dsimp only; rw [hμ]; congr 1; simp [symbolicExpectPoly_eq_integral hD]

/-- Symbolic expectation `E[p(x) * ε - q(x)^2 * u]` splits as `E[p] * ε - E[q^2] * u`. -/
theorem symbolicExpectPoly_divAuxPoly_eq {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (p : MvPolynomial (PNVar m) ℝ)
    (q : MvPolynomial (Fin m) ℝ) (ε u : ℝ) :
    symbolicExpectPoly D (divAuxPoly p q ε u) =
      symbolicExpectPoly D p * ε -
        symbolicExpectPoly D (MvPolynomial.rename PNVar.orig q ^ 2) * u := by
  rw [divAuxPoly_def, symbolicExpectPoly_sub hD, mul_comm p, symbolicExpectPoly_C_mul hD,
    mul_comm _ (MvPolynomial.C u), symbolicExpectPoly_C_mul hD, mul_comm ε, mul_comm u]

private theorem divAuxPoly_integrable_and_mean {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (p : MvPolynomial (PNVar m) ℝ)
    (q : MvPolynomial (Fin m) ℝ) (ε u : ℝ) (n : ℕ)
    (hμ : symbolicExpectPoly D (divAuxPoly p q ε u) < 0) :
    Integrable (fun x ↦ pnEval x p * ε - MvPolynomial.eval x q ^ 2 * u) (Measure.pi D) ∧
      Integrable (fun x ↦ (pnEval x p * ε - MvPolynomial.eval x q ^ 2 * u -
        ∫ x', (pnEval x' p * ε - MvPolynomial.eval x' q ^ 2 * u) ∂Measure.pi D) ^ n)
        (Measure.pi D) ∧
      ∫ x, (pnEval x p * ε - MvPolynomial.eval x q ^ 2 * u) ∂Measure.pi D < 0 := by
  set μ := ∫ x', (pnEval x' p * ε - MvPolynomial.eval x' q ^ 2 * u) ∂Measure.pi D
  refine ⟨?_, ?_, ?_⟩
  · simpa [show (fun x ↦ pnEval x p * ε - MvPolynomial.eval x q ^ 2 * u) =
      fun x ↦ pnEval x (divAuxPoly p q ε u) from funext fun x ↦ (pnEval_divAuxPoly ..).symm]
      using integrable_pnEval hD (divAuxPoly p q ε u)
  · simpa [show (fun x ↦ (pnEval x p * ε - MvPolynomial.eval x q ^ 2 * u - μ) ^ n) =
      fun x ↦ pnEval x ((divAuxPoly p q ε u - MvPolynomial.C μ) ^ n) from
      funext fun x ↦ by simp]
      using integrable_pnEval hD ((divAuxPoly p q ε u - MvPolynomial.C μ) ^ n)
  · simpa [symbolicExpectPoly_eq_integral hD] using hμ

/-- General cleared-denominator fractional CMB bound covering Theorem 6 and Remark 2. -/
theorem div_flag_bound_general {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    {f : ArithExpr m} {relErr : (Fin m → ℝ) → Fin f.opCount → ℝ}
    (p : MvPolynomial (PNVar m) ℝ) (q : MvPolynomial (Fin m) ℝ)
    {ε u : ℝ} {n : ℕ} (hn : Even n)
    (hq_ne : ∀ᵐ x ∂Measure.pi D, MvPolynomial.eval x q ≠ 0)
    (hF : ∀ᵐ x ∂Measure.pi D, f.firstOrderTerm x (relErr x) * (MvPolynomial.eval x q) ^ 2 ≤
      pnEval x p * ε)
    (hμ : symbolicExpectPoly D (divAuxPoly p q ε u) < 0) :
    (Measure.pi D).real {x | u ≤ f.firstOrderTerm x (relErr x)} ≤ divFlagSym D p q ε u n ∧
      (Measure.pi D).real {x | u ≤ f.firstOrderTerm x (relErr x)} ≤
        divFlagVal (Measure.pi D) (fun x ↦ pnEval x p) (fun x ↦ MvPolynomial.eval x q)
          ε u n := by
  obtain ⟨hKu, hKun, hμ_int⟩ := divAuxPoly_integrable_and_mean hD p q ε u n hμ
  have hval := divFlag_prob_le (P := Measure.pi D) hn hq_ne hF hKu hKun hμ_int
  exact ⟨hval.trans_eq (divFlagSym_eq_divFlagVal hD p q ε u n).symm, hval⟩

/-- **Theorem 6** (`thm:div-flag`, `thm:fractionalflagu`): fractional first-order violation
probability bound for `f = .div N Q` with `Q.eval x ≠ 0` a.e. -/
theorem div_flag_bound {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    {N Q : ArithExpr m} (hN : N.IsConstDivFree) (hQ : Q.IsConstDivFree)
    {relErr : (Fin m → ℝ) → Fin (ArithExpr.div N Q).opCount → ℝ} {ε u : ℝ} {n : ℕ}
    (hn : Even n) (hq_ne : ∀ᵐ x ∂Measure.pi D, Q.eval x ≠ 0)
    (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hμ : symbolicExpectPoly D
      (divAuxPoly (pnDecomp sign (fracClearedPoly N Q)) Q.toMvPoly ε u) < 0) :
    (Measure.pi D).real {x | u ≤ (ArithExpr.div N Q).firstOrderTerm x (relErr x)} ≤
        divFlagSym D (pnDecomp sign (fracClearedPoly N Q)) Q.toMvPoly ε u n := by
  have hq_poly : ∀ᵐ x ∂Measure.pi D, MvPolynomial.eval x Q.toMvPoly ≠ 0 :=
    hq_ne.mono fun x hx ↦ by rwa [ArithExpr.eval_toMvPoly_of_isConstDivFree hQ x]
  have hF : ∀ᵐ x ∂Measure.pi D,
      (ArithExpr.div N Q).firstOrderTerm x (relErr x) * (MvPolynomial.eval x Q.toMvPoly) ^ 2 ≤
        pnEval x (pnDecomp sign (fracClearedPoly N Q)) * ε := by
    filter_upwards [hSign, hq_ne, hRel] with x hx hxQ hxRel
    rw [ArithExpr.eval_toMvPoly_of_isConstDivFree hQ x,
      firstOrderTerm_div_mul_sq_of_isConstDivFree hN hQ hxQ (relErr x)]
    exact pnDecomp_correct sign (fracClearedPoly N Q) hx hxRel
  exact (div_flag_bound_general hD _ _ hn hq_poly hF hμ).1

/-- **Section 4.3 Remark 2**: common-denominator CMB tail bound for arbitrary `f : ArithExpr m`
with nested divisions, using `pnDecomp sign (generalClearedPoly f)` and `commonDenPoly f`. -/
theorem general_div_flag_bound {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    (f : ArithExpr m) (hNonzero : ∀ᵐ x ∂Measure.pi D, f.NonzeroDenomOn x 0 0)
    {relErr : (Fin m → ℝ) → Fin f.opCount → ℝ} {ε u : ℝ} {n : ℕ} (hn : Even n)
    (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hμ : symbolicExpectPoly D
      (divAuxPoly (pnDecomp sign (generalClearedPoly f)) (commonDenPoly f) ε u) < 0) :
    (Measure.pi D).real {x | u ≤ f.firstOrderTerm x (relErr x)} ≤
      divFlagSym D (pnDecomp sign (generalClearedPoly f)) (commonDenPoly f) ε u n := by
  have hq_poly : ∀ᵐ x ∂Measure.pi D, MvPolynomial.eval x (commonDenPoly f) ≠ 0 :=
    hNonzero.mono fun _ hx ↦ eval_commonDenPoly_ne_zero hx
  have hF : ∀ᵐ x ∂Measure.pi D,
      f.firstOrderTerm x (relErr x) * (MvPolynomial.eval x (commonDenPoly f)) ^ 2 ≤
        pnEval x (pnDecomp sign (generalClearedPoly f)) * ε := by
    filter_upwards [hSign, hNonzero, hRel] with x hx hxnz hxRel
    rw [firstOrderTerm_mul_commonDenPoly_sq hxnz (relErr x)]
    exact pnDecomp_correct sign (generalClearedPoly f) hx hxRel
  exact (div_flag_bound_general hD _ _ hn hq_poly hF hμ).1

/-- Lower search endpoint `ℓ = E[p(x)] * ε / E[Q(x)^2]` in Algorithm 4 (`alg:div`). -/
def divLeftEndpoint {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (N Q : ArithExpr m) (ε : ℝ) : ℝ :=
  symbolicExpectPoly D (pnDecomp sign (fracClearedPoly N Q)) * ε /
    symbolicExpectPoly D (MvPolynomial.rename PNVar.orig Q.toMvPoly ^ 2)

theorem divLeftEndpoint_def {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (N Q : ArithExpr m) (ε : ℝ) :
    divLeftEndpoint D sign N Q ε =
      symbolicExpectPoly D (pnDecomp sign (fracClearedPoly N Q)) * ε /
        symbolicExpectPoly D (MvPolynomial.rename PNVar.orig Q.toMvPoly ^ 2) := by rfl

/-- Upper search endpoint `r = ℓ * 10^5` in Algorithm 4 (`alg:div`). -/
def divRightEndpoint {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (N Q : ArithExpr m) (ε : ℝ) : ℝ :=
  divLeftEndpoint D sign N Q ε * (10 : ℝ) ^ 5

theorem divRightEndpoint_def {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (N Q : ArithExpr m) (ε : ℝ) :
    divRightEndpoint D sign N Q ε = divLeftEndpoint D sign N Q ε * (10 : ℝ) ^ 5 := by rfl

/-- Fractional CMB search (Algorithm 4, line 6): returns `some u₁` when bisection on `(ℓ, r]`
produces `u₁ > ℓ` with `divFlagSym D p Q.toMvPoly ε u₁ n ≤ 1 - c`, else `none`. -/
def divFirstOrderSearch {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (N Q : ArithExpr m) (ε c : ℝ) (n steps : ℕ) : Option ℝ :=
  let p := pnDecomp sign (fracClearedPoly N Q)
  let ℓ := divLeftEndpoint D sign N Q ε
  let r := divRightEndpoint D sign N Q ε
  let u₁ := binarySearchCmb (fun u ↦ divFlagSym D p Q.toMvPoly ε u n) (1 - c) ℓ r steps
  if ℓ < u₁ ∧ divFlagSym D p Q.toMvPoly ε u₁ n ≤ 1 - c then some u₁ else none

theorem divFirstOrderSearch_def {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (N Q : ArithExpr m) (ε c : ℝ) (n steps : ℕ) :
    divFirstOrderSearch D sign N Q ε c n steps =
      let p := pnDecomp sign (fracClearedPoly N Q)
      let ℓ := divLeftEndpoint D sign N Q ε
      let r := divRightEndpoint D sign N Q ε
      let u₁ := binarySearchCmb (fun u ↦ divFlagSym D p Q.toMvPoly ε u n) (1 - c) ℓ r steps
      if ℓ < u₁ ∧ divFlagSym D p Q.toMvPoly ε u₁ n ≤ 1 - c then some u₁ else none := by rfl

/-- Total threshold returned by Algorithm 4 (`alg:div`): `some (u₁ + u₂)` or `none`. -/
def divThreshold {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (N Q : ArithExpr m) (ε c : ℝ) (n steps : ℕ) (u₂ : ℝ) : Option ℝ :=
  (divFirstOrderSearch D sign N Q ε c n steps).map (· + u₂)

theorem divThreshold_def {m : ℕ} (D : Fin m → Measure ℝ) (sign : Fin m → VarSign)
    (N Q : ArithExpr m) (ε c : ℝ) (n steps : ℕ) (u₂ : ℝ) :
    divThreshold D sign N Q ε c n steps u₂ =
      (divFirstOrderSearch D sign N Q ε c n steps).map (· + u₂) := by rfl

/-- Unconditional bisection variant when `divFlagSym ... r n ≤ 1 - c` and `ℓ < r` hold. -/
def divThreshold_of_rightEndpoint {m : ℕ} (D : Fin m → Measure ℝ)
    (sign : Fin m → VarSign) (N Q : ArithExpr m) (ε c : ℝ) (n steps : ℕ) (u₂ : ℝ) : ℝ :=
  let p := pnDecomp sign (fracClearedPoly N Q)
  let ℓ := divLeftEndpoint D sign N Q ε
  let r := divRightEndpoint D sign N Q ε
  binarySearchCmb (fun u ↦ divFlagSym D p Q.toMvPoly ε u n) (1 - c) ℓ r steps + u₂

theorem divThreshold_of_rightEndpoint_def {m : ℕ} (D : Fin m → Measure ℝ)
    (sign : Fin m → VarSign) (N Q : ArithExpr m) (ε c : ℝ) (n steps : ℕ) (u₂ : ℝ) :
    divThreshold_of_rightEndpoint D sign N Q ε c n steps u₂ =
      let p := pnDecomp sign (fracClearedPoly N Q)
      let ℓ := divLeftEndpoint D sign N Q ε
      let r := divRightEndpoint D sign N Q ε
      binarySearchCmb (fun u ↦ divFlagSym D p Q.toMvPoly ε u n) (1 - c) ℓ r steps + u₂ := by
  rfl

private theorem integral_eval_sq_pos {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    {Q : ArithExpr m} (hQ : Q.IsConstDivFree) (hq_ne : ∀ᵐ x ∂Measure.pi D, Q.eval x ≠ 0) :
    0 < symbolicExpectPoly D (MvPolynomial.rename PNVar.orig Q.toMvPoly ^ 2) := by
  rw [symbolicExpectPoly_eq_integral hD]
  have heq : (fun x ↦ pnEval x (MvPolynomial.rename PNVar.orig Q.toMvPoly ^ 2)) =
      fun x ↦ Q.eval x ^ 2 := by ext x; simp [ArithExpr.eval_toMvPoly_of_isConstDivFree hQ x]
  rw [heq]
  have hsq_nn : 0 ≤ᵐ[Measure.pi D] fun x ↦ Q.eval x ^ 2 := ae_of_all _ fun _ ↦ sq_nonneg _
  rcases lt_or_eq_of_le (integral_nonneg_of_ae hsq_nn) with hpos | hzero
  · exact hpos
  · exfalso
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hsq_nn (heq ▸ integrable_pnEval hD _)).mp
      hzero.symm
    have hfalse : ∀ᵐ x ∂Measure.pi D, False := by
      filter_upwards [hq_ne, hae0] with x hx hsq; exact hx (sq_eq_zero_iff.mp hsq)
    exact absurd (by simpa using ae_iff.mp hfalse : (Measure.pi D) Set.univ = 0) (by simp)

/-- **Theorem 7** (`thm:divcorrect`, `alg:div`): whenever Algorithm 4 outputs `some u_star`,
`P.real {x | u_star ≤ err} ≤ 1 - c` and `c ≤ P.real {x | err < u_star}` hold. -/
theorem div_correct {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    {N Q : ArithExpr m} (hN : N.IsConstDivFree) (hQ : Q.IsConstDivFree)
    {relErr absErr : (Fin m → ℝ) → Fin (ArithExpr.div N Q).opCount → ℝ}
    {ε c u₂ u_star : ℝ} (hq_ne : ∀ᵐ x ∂Measure.pi D, Q.eval x ≠ 0)
    (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hR₂ : ∀ᵐ x ∂Measure.pi D, |(ArithExpr.div N Q).taylorRem₂ x (relErr x) (absErr x)| ≤ u₂)
    {n : ℕ} (hn : Even n) (steps : ℕ)
    (hout : divThreshold D sign N Q ε c n steps u₂ = some u_star) :
    (Measure.pi D).real
        {x | u_star ≤ (ArithExpr.div N Q).absRoundoffErr relErr absErr x} ≤ 1 - c ∧
      c ≤ (Measure.pi D).real
        {x | (ArithExpr.div N Q).absRoundoffErr relErr absErr x < u_star} := by
  set P := Measure.pi D; set p := pnDecomp sign (fracClearedPoly N Q)
  set ℓ := divLeftEndpoint D sign N Q ε; set r := divRightEndpoint D sign N Q ε
  set u₁ := binarySearchCmb (fun u ↦ divFlagSym D p Q.toMvPoly ε u n) (1 - c) ℓ r steps
  rw [divThreshold_def, divFirstOrderSearch_def] at hout; dsimp only at hout
  split_ifs at hout with hcond
  · simp only [Option.map_some, Option.some.injEq] at hout; subst hout
    have hq2_pos := integral_eval_sq_pos hD hQ hq_ne
    have hμ : symbolicExpectPoly D (divAuxPoly p Q.toMvPoly ε u₁) < 0 := by
      rw [symbolicExpectPoly_divAuxPoly_eq hD p Q.toMvPoly ε u₁]
      have hlt := mul_lt_mul_of_pos_right hcond.1 hq2_pos
      have hℓ_mul : ℓ * symbolicExpectPoly D (MvPolynomial.rename PNVar.orig Q.toMvPoly ^ 2) =
          symbolicExpectPoly D p * ε := by
        rw [show ℓ = divLeftEndpoint D sign N Q ε from rfl, divLeftEndpoint_def,
          div_mul_cancel₀ _ hq2_pos.ne']
      linarith
    have hq_poly : ∀ᵐ x ∂P, MvPolynomial.eval x Q.toMvPoly ≠ 0 :=
      hq_ne.mono fun x hx ↦ by rwa [ArithExpr.eval_toMvPoly_of_isConstDivFree hQ x]
    have hF_le : ∀ᵐ x ∂P,
        (ArithExpr.div N Q).firstOrderTerm x (relErr x) ≤
          pnEval x p * ε / (MvPolynomial.eval x Q.toMvPoly) ^ 2 := by
      filter_upwards [hSign, hq_ne, hRel] with x hx hxQ hxRel
      rw [ArithExpr.eval_toMvPoly_of_isConstDivFree hQ x,
        firstOrderTerm_div_eq_div_sq_of_isConstDivFree hN hQ hxQ (relErr x)]
      exact div_le_div_of_nonneg_right
        (pnDecomp_correct sign (fracClearedPoly N Q) hx hxRel) (sq_nonneg _)
    have hY_meas :
        Measurable (fun x ↦ pnEval x p * ε / (MvPolynomial.eval x Q.toMvPoly) ^ 2) := by
      have hden : (fun x ↦ (MvPolynomial.eval x Q.toMvPoly) ^ 2) =
          fun x ↦ pnEval x (MvPolynomial.rename PNVar.orig Q.toMvPoly ^ 2) := by ext x; simp
      exact ((measurable_pnEval p).mul_const ε).div (hden ▸ measurable_pnEval _)
    have hY_mul : ∀ᵐ x ∂P,
        (pnEval x p * ε / (MvPolynomial.eval x Q.toMvPoly) ^ 2) *
          (MvPolynomial.eval x Q.toMvPoly) ^ 2 ≤ pnEval x p * ε :=
      hq_poly.mono fun x hx ↦ by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hx)]
    obtain ⟨hKu, hKun, hμ_int⟩ := divAuxPoly_integrable_and_mean hD p Q.toMvPoly ε u₁ n hμ
    exact absRoundoffErr_prob_ge_le (ArithExpr.div N Q) relErr absErr hY_meas hF_le hR₂
      (((divFlag_prob_le (P := P) hn hq_poly hY_mul hKu hKun hμ_int).trans_eq
        (divFlagSym_eq_divFlagVal hD p Q.toMvPoly ε u₁ n).symm).trans hcond.2)
  · simp at hout

/-- Corollary of Theorem 7 when `divLeftEndpoint > 0` and
`divFlagSym D p Q.toMvPoly ε (divRightEndpoint ...) n ≤ 1 - c`. -/
theorem div_correct_of_rightEndpoint {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    {N Q : ArithExpr m} (hN : N.IsConstDivFree) (hQ : Q.IsConstDivFree)
    {relErr absErr : (Fin m → ℝ) → Fin (ArithExpr.div N Q).opCount → ℝ} {ε c u₂ : ℝ}
    (hq_ne : ∀ᵐ x ∂Measure.pi D, Q.eval x ≠ 0)
    (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hR₂ : ∀ᵐ x ∂Measure.pi D, |(ArithExpr.div N Q).taylorRem₂ x (relErr x) (absErr x)| ≤ u₂)
    {n : ℕ} (hn : Even n) (steps : ℕ) (hℓ_pos : 0 < divLeftEndpoint D sign N Q ε)
    (hr_le : divFlagSym D (pnDecomp sign (fracClearedPoly N Q)) Q.toMvPoly ε
      (divRightEndpoint D sign N Q ε) n ≤ 1 - c) :
    (Measure.pi D).real
        {x | divThreshold_of_rightEndpoint D sign N Q ε c n steps u₂ ≤
          (ArithExpr.div N Q).absRoundoffErr relErr absErr x} ≤ 1 - c ∧
      c ≤ (Measure.pi D).real
        {x | (ArithExpr.div N Q).absRoundoffErr relErr absErr x <
          divThreshold_of_rightEndpoint D sign N Q ε c n steps u₂} := by
  have hlt : divLeftEndpoint D sign N Q ε < divRightEndpoint D sign N Q ε := by
    rw [divRightEndpoint_def]; linarith
  have hmem := binarySearchCmb_mem_Ioc
    (fun u ↦ divFlagSym D (pnDecomp sign (fracClearedPoly N Q)) Q.toMvPoly ε u n) (1 - c)
    (divLeftEndpoint D sign N Q ε) (divRightEndpoint D sign N Q ε) steps hlt
  have hle := binarySearchCmb_le
    (fun u ↦ divFlagSym D (pnDecomp sign (fracClearedPoly N Q)) Q.toMvPoly ε u n) (1 - c)
    (divLeftEndpoint D sign N Q ε) (divRightEndpoint D sign N Q ε) steps hr_le
  exact div_correct hD sign hSign hN hQ hq_ne hRel hR₂ hn steps (by
    rw [divThreshold_def, divFirstOrderSearch_def, divThreshold_of_rightEndpoint_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hmem.1, hle⟩)]; rfl)

/-- Concrete counterexample explaining why Theorem 7 conditions on line 6 producing `U_c^{(1)}`:
for `f(x) = 1 / x₀`, `x₀ ~ Uniform[1, 10]`, `ε = 2^(-24)`, `n = 2`, `c = 99/100`, we have
`divFlagSym > 1 - c` for every `u > divLeftEndpoint`, so `divFirstOrderSearch` returns `none`. -/
theorem divFlagSym_gt_on_Ioi_example :
    let N : ArithExpr 1 := .const 1; let Q : ArithExpr 1 := .var 0
    let D : Fin 1 → Measure ℝ := fun _ ↦ uniformMeasure 1 10
    let sign : Fin 1 → VarSign := fun _ ↦ .nonneg
    let ε : ℝ := (2 : ℝ) ^ (-24 : ℤ); let c : ℝ := (99 : ℝ) / 100
    (N.IsDivFree ∧ Q.IsDivFree) ∧ (∀ᵐ x ∂Measure.pi D, Q.eval x ≠ 0) ∧
      (∀ u, divLeftEndpoint D sign N Q ε < u →
        1 - c < divFlagSym D (pnDecomp sign (fracClearedPoly N Q)) Q.toMvPoly ε u 2) ∧
      (∀ steps, divFirstOrderSearch D sign N Q ε c 2 steps = none) := by
  dsimp only
  set N : ArithExpr 1 := .const 1; set Q : ArithExpr 1 := .var 0
  set D : Fin 1 → Measure ℝ := fun _ ↦ uniformMeasure 1 10
  set sign : Fin 1 → VarSign := fun _ ↦ .nonneg
  set ε : ℝ := (2 : ℝ) ^ (-24 : ℤ); set c : ℝ := (99 : ℝ) / 100
  have hD : ∀ j : Fin 1, HasAllMoments (D j) := fun _ ↦ hasAllMoments_uniformMeasure (by norm_num)
  have hD_prob : ∀ j : Fin 1, IsProbabilityMeasure (D j) :=
    fun _ ↦ isProbabilityMeasure_uniformMeasure (by norm_num)
  have hq_ne : ∀ᵐ x ∂Measure.pi D, Q.eval x ≠ 0 := by
    have hae0 : ∀ᵐ t : ℝ ∂D 0, t ≠ 0 := by
      filter_upwards [ae_mem_Ioc_uniformMeasure (a := (1 : ℝ)) (b := 10)] with t ht
      linarith [ht.1]
    exact ((Measure.quasiMeasurePreserving_eval D 0).ae hae0).mono fun x hx ↦ by
      simpa [Q] using hx
  have hmom_1 : ∀ k : ℕ, symbolicExpectPoly D (MvPolynomial.X (.orig 0) ^ k) =
      ((10 : ℝ) ^ (k + 1) - 1 ^ (k + 1)) / (((k + 1 : ℕ) : ℝ) * (10 - 1)) := fun k ↦ by
    have hprod := MeasureTheory.integral_fintype_prod_eq_prod
      (fun (_ : Fin 1) (t : ℝ) ↦ t ^ k) (μ := D)
    rw [Fin.prod_univ_one] at hprod
    rw [symbolicExpectPoly_eq_integral hD,
      show (fun x : Fin 1 → ℝ ↦ pnEval x (MvPolynomial.X (.orig 0) ^ k)) = fun x ↦ x 0 ^ k from
        funext fun x ↦ by simp,
      show ∫ x : Fin 1 → ℝ, x 0 ^ k ∂Measure.pi D = ∫ t : ℝ, t ^ k ∂D 0 by
        simpa [Fin.prod_univ_one] using hprod,
      integral_pow_uniformMeasure (by norm_num)]
    norm_cast
  have hm1 : symbolicExpectPoly D (MvPolynomial.X (.orig 0) ^ 1) = 11 / 2 :=
    (hmom_1 1).trans (by norm_num)
  have hm2 : symbolicExpectPoly D (MvPolynomial.X (.orig 0) ^ 2) = 37 :=
    (hmom_1 2).trans (by norm_num)
  have hm3 : symbolicExpectPoly D (MvPolynomial.X (.orig 0) ^ 3) = 1111 / 4 :=
    (hmom_1 3).trans (by norm_num)
  have hm4 : symbolicExpectPoly D (MvPolynomial.X (.orig 0) ^ 4) = 11111 / 5 :=
    (hmom_1 4).trans (by norm_num)
  have hp_eq : pnDecomp sign (fracClearedPoly N Q) = MvPolynomial.X (.orig 0) := by
    have hi_eq : ∀ i : Fin (ArithExpr.div N Q).opCount, i = Fin.last (0 + 0) :=
      fun i ↦ Fin.ext ((Nat.lt_one_iff.mp i.isLt).trans (Fin.val_last _).symm)
    rw [pnDecomp_def, Finset.sum_eq_single (Fin.last (N.opCount + Q.opCount))
      (fun i _ hne ↦ False.elim (hne (hi_eq i))) (fun h ↦ False.elim (h (Finset.mem_univ _))),
      fracClearedPoly_last]
    simp only [N, Q, ArithExpr.toMvPoly_const, ArithExpr.toMvPoly_var, map_one, one_mul,
      absBoundPoly_def]
    have htr : pnTransformPoly sign (MvPolynomial.X (0 : Fin 1)) = MvPolynomial.X (.orig 0) := by
      rw [pnTransformPoly_def, MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X,
        Finsupp.prod_single_index (by simp [pnFactorPoly_zero])]
      simp [pnFactorPoly_def, sign]
    rw [htr, posTermsPoly_def, negTermsPoly_def, MvPolynomial.support_X, Finset.sum_singleton,
      Finset.sum_singleton, MvPolynomial.coeff_X]
    split_ifs <;> norm_num at *; rfl
  have hq2_eq : MvPolynomial.rename PNVar.orig Q.toMvPoly ^ 2 = MvPolynomial.X (.orig 0) ^ 2 := by
    simp [Q]
  have hX1 : (MvPolynomial.X (.orig 0) : MvPolynomial (PNVar 1) ℝ) =
      MvPolynomial.X (.orig 0) ^ 1 := (pow_one _).symm
  have hℓ_eq : divLeftEndpoint D sign N Q ε = 11 / 74 * ε := by
    rw [divLeftEndpoint_def, hp_eq, hq2_eq, hm2, hX1, hm1]; ring
  have hflag_gt : ∀ u, divLeftEndpoint D sign N Q ε < u →
      1 - c < divFlagSym D (pnDecomp sign (fracClearedPoly N Q)) Q.toMvPoly ε u 2 := by
    intro u hu
    set Kpoly : MvPolynomial (PNVar 1) ℝ := divAuxPoly (MvPolynomial.X (.orig 0)) Q.toMvPoly ε u
    set μ := (11 / 2) * ε - 37 * u
    have hμ : symbolicExpectPoly D Kpoly = μ := by
      rw [symbolicExpectPoly_divAuxPoly_eq hD, hq2_eq, hm2, hX1, hm1]
    have hvar : symbolicExpectPoly D ((Kpoly - MvPolynomial.C μ) ^ 2) =
        (27 / 4) * ε ^ 2 - (297 / 2) * ε * u + (4266 / 5) * u ^ 2 := by
      have hpoly : (Kpoly - MvPolynomial.C μ) ^ 2 =
          MvPolynomial.C (u ^ 2) * MvPolynomial.X (.orig 0) ^ 4 +
            MvPolynomial.C (-2 * ε * u) * MvPolynomial.X (.orig 0) ^ 3 +
            MvPolynomial.C (ε ^ 2 + 2 * μ * u) * MvPolynomial.X (.orig 0) ^ 2 +
            MvPolynomial.C (-2 * μ * ε) * MvPolynomial.X (.orig 0) ^ 1 +
            MvPolynomial.C (μ ^ 2) := by
        simp only [Kpoly, divAuxPoly_def, Q, ArithExpr.toMvPoly_var, MvPolynomial.rename_X]
        simp only [map_pow, map_add, map_mul, map_neg, map_ofNat]
        ring
      rw [hpoly, symbolicExpectPoly_add hD, symbolicExpectPoly_add hD, symbolicExpectPoly_add hD,
        symbolicExpectPoly_add hD, symbolicExpectPoly_C_mul hD, symbolicExpectPoly_C_mul hD,
        symbolicExpectPoly_C_mul hD, symbolicExpectPoly_C_mul hD,
        @symbolicExpectPoly_C _ _ hD hD_prob, hm1, hm2, hm3, hm4]; ring
    rw [hp_eq, divFlagSym_def]; dsimp only
    rw [show divAuxPoly (MvPolynomial.X (.orig 0)) Q.toMvPoly ε u = Kpoly from rfl, hμ, hvar,
      lt_div_iff₀ (sq_pos_of_ne_zero (by rw [hℓ_eq] at hu; dsimp [μ]; linarith))]
    have hε_pos : 0 < ε := by positivity
    have hpos : 0 < (83951 / 100) * (u - (14443 : ℝ) / 167902 * ε) ^ 2 +
        (395469 : ℝ) / 1679020 * ε ^ 2 := by positivity
    linarith [show (27 / 4) * ε ^ 2 - (297 / 2) * ε * u + (4266 / 5) * u ^ 2 - (1 - c) * μ ^ 2 =
      (83951 / 100) * (u - (14443 : ℝ) / 167902 * ε) ^ 2 +
        (395469 : ℝ) / 1679020 * ε ^ 2 by norm_num [c, μ]; ring]
  refine ⟨⟨by simp [N], by simp [Q]⟩, hq_ne, hflag_gt, fun steps ↦ ?_⟩
  rw [divFirstOrderSearch_def]; dsimp only; split_ifs with hcond
  · exfalso; linarith [hflag_gt _ hcond.1, hcond.2]
  · rfl

/-! ### 5. Range-Partition Refinement and SMT Sub-Region Pruning (Section 4.4, Alg 5, Thm 8) -/

/-- Symbolic local CMB flag on `B = subRegion subRange idx` via `symbolicExpectPoly`. -/
def symbolicLocalFlag {m b : ℕ} (D : Fin m → Measure ℝ)
    (subRange : Fin m → Fin b → Set ℝ) (idx : Fin m → Fin b) (K : MvPolynomial (PNVar m) ℝ)
    (n : ℕ) : ℝ :=
  let D_loc : Fin m → Measure ℝ := fun j ↦ ProbabilityTheory.cond (D j) (subRange j (idx j))
  let μ := symbolicExpectPoly D_loc K
  if μ < 0 then min 1 (symbolicExpectPoly D_loc ((K - MvPolynomial.C μ) ^ n) / μ ^ n) else 1

theorem symbolicLocalFlag_def {m b : ℕ} (D : Fin m → Measure ℝ)
    (subRange : Fin m → Fin b → Set ℝ) (idx : Fin m → Fin b)
    (K : MvPolynomial (PNVar m) ℝ) (n : ℕ) :
    symbolicLocalFlag D subRange idx K n =
      let D_loc : Fin m → Measure ℝ := fun j ↦ ProbabilityTheory.cond (D j) (subRange j (idx j))
      let μ := symbolicExpectPoly D_loc K
      if μ < 0 then min 1 (symbolicExpectPoly D_loc ((K - MvPolynomial.C μ) ^ n) / μ ^ n)
      else 1 := by rfl

/-- Symbolic partition-refined CMB flag (`alg:partition`) across all `b^m` sub-regions. -/
def symbolicPartitionFlag {m b : ℕ} (D : Fin m → Measure ℝ)
    (subRange : Fin m → Fin b → Set ℝ) (K : MvPolynomial (PNVar m) ℝ) (n : ℕ) : ℝ :=
  ∑ idx : Fin m → Fin b,
    (∏ j : Fin m, (D j).real (subRange j (idx j))) * symbolicLocalFlag D subRange idx K n

theorem symbolicPartitionFlag_def {m b : ℕ} (D : Fin m → Measure ℝ)
    (subRange : Fin m → Fin b → Set ℝ) (K : MvPolynomial (PNVar m) ℝ) (n : ℕ) :
    symbolicPartitionFlag D subRange K n =
      ∑ idx : Fin m → Fin b, (∏ j : Fin m, (D j).real (subRange j (idx j))) *
        symbolicLocalFlag D subRange idx K n := by rfl

/-- Exact identification of `symbolicLocalFlag` with `localFlag` under `HasAllMoments`. -/
theorem symbolicLocalFlag_eq_localFlag {m b : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (subRange : Fin m → Fin b → Set ℝ)
    (idx : Fin m → Fin b) (K : MvPolynomial (PNVar m) ℝ) (n : ℕ) :
    symbolicLocalFlag D subRange idx K n =
      localFlag (ProbabilityTheory.cond (Measure.pi D) (subRegion subRange idx))
        (fun x ↦ pnEval x K) n := by
  have _ : ∀ j, IsFiniteMeasure (D j) := fun j ↦ (hD j).isFiniteMeasure
  have hD_loc : ∀ j, HasAllMoments (ProbabilityTheory.cond (D j) (subRange j (idx j))) :=
    fun j ↦ (hD j).cond (subRange j (idx j))
  rw [symbolicLocalFlag_def, localFlag_def, cond_pi_subRegion]; dsimp only
  rw [symbolicExpectPoly_eq_integral hD_loc K, symbolicExpectPoly_sub_C_pow_eq_integral hD_loc K]

/-- Exact identification of `symbolicPartitionFlag` with `partitionFlag` under `HasAllMoments`. -/
theorem symbolicPartitionFlag_eq_partitionFlag {m b : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (subRange : Fin m → Fin b → Set ℝ)
    (K : MvPolynomial (PNVar m) ℝ) (n : ℕ) :
    symbolicPartitionFlag D subRange K n =
      partitionFlag D subRange (fun x ↦ pnEval x K) n := by
  rw [symbolicPartitionFlag_def, partitionFlag_def]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [symbolicLocalFlag_eq_localFlag hD]

/-- **Theorem 8** (`thm:partitioncorrect`, `alg:partition`):
`(Measure.pi D).real {x | 0 ≤ pnEval x K} ≤ symbolicPartitionFlag D subRange K n`. -/
theorem partition_correct {m b : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (subRange : Fin m → Fin b → Set ℝ) (hMeas : ∀ j k, MeasurableSet (subRange j k))
    (hDisj : ∀ j, Pairwise (Disjoint on subRange j))
    (hCover : ∀ j, (D j) (⋃ k, subRange j k) = 1)
    (K : MvPolynomial (PNVar m) ℝ) {n : ℕ} (hn : Even n) :
    (Measure.pi D).real {x | 0 ≤ pnEval x K} ≤ symbolicPartitionFlag D subRange K n := by
  rw [symbolicPartitionFlag_eq_partitionFlag hD]
  exact partitionFlag_prob_le D subRange hMeas hDisj hCover (fun x ↦ pnEval x K)
    (measurable_pnEval K) hn (integrable_abs_pnEval_pow hD K n)

private theorem partition_err_of_firstOrder {m : ℕ} {P : Measure (Fin m → ℝ)}
    [IsFiniteMeasure P] (e : ArithExpr m) (relErr absErr : (Fin m → ℝ) → Fin e.opCount → ℝ)
    {K : MvPolynomial (PNVar m) ℝ} {u u₂ flag : ℝ}
    (hF_ae : {x | u ≤ e.firstOrderTerm x (relErr x)} ≤ᵐ[P] {x | 0 ≤ pnEval x K})
    (hR₂ : ∀ᵐ x ∂P, |e.taylorRem₂ x (relErr x) (absErr x)| ≤ u₂)
    (hpart : P.real {x | 0 ≤ pnEval x K} ≤ flag) :
    P.real {x | u ≤ e.firstOrderTerm x (relErr x)} ≤ flag ∧
      P.real {x | u + u₂ ≤ e.absRoundoffErr relErr absErr x} ≤ flag := by
  have hF_flag := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hF_ae)).trans hpart
  have herr_ae : {x | u + u₂ ≤ e.absRoundoffErr relErr absErr x} ≤ᵐ[P]
      {x | u ≤ e.firstOrderTerm x (relErr x)} := by
    filter_upwards [hR₂] with x hxR hu; linarith [e.absRoundoffErr_le relErr absErr x]
  exact ⟨hF_flag, (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae herr_ae)).trans
    hF_flag⟩

/-- Post-Theorem-8 corollary for polynomial CMB (`tex/algorithm.tex:524-528`). -/
theorem cmb_partition_correct {m b : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    (subRange : Fin m → Fin b → Set ℝ) (hMeas : ∀ j k, MeasurableSet (subRange j k))
    (hDisj : ∀ j, Pairwise (Disjoint on subRange j))
    (hCover : ∀ j, (D j) (⋃ k, subRange j k) = 1)
    {f : ArithExpr m} (hf : f.IsConstDivFree)
    {relErr absErr : (Fin m → ℝ) → Fin f.opCount → ℝ} {ε u u₂ : ℝ} {n : ℕ} (hn : Even n)
    (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hR₂ : ∀ᵐ x ∂Measure.pi D, |f.taylorRem₂ x (relErr x) (absErr x)| ≤ u₂) :
    (Measure.pi D).real {x | u ≤ f.firstOrderTerm x (relErr x)} ≤
        symbolicPartitionFlag D subRange (cmbAuxPoly (pnDecomp sign f.partialEPoly) ε u) n ∧
      (Measure.pi D).real {x | u + u₂ ≤ f.absRoundoffErr relErr absErr x} ≤
        symbolicPartitionFlag D subRange
          (cmbAuxPoly (pnDecomp sign f.partialEPoly) ε u) n :=
  partition_err_of_firstOrder f relErr absErr (by
    filter_upwards [hSign, hRel] with x hx hxRel huF
    have := firstOrderTerm_le_pnDecomp_of_isConstDivFree hf sign hx hxRel
    rw [pnEval_cmbAuxPoly]; linarith) hR₂ (partition_correct hD subRange hMeas hDisj hCover _ hn)

/-- Post-Theorem-8 corollary for fractional CMB (`tex/algorithm.tex:524-528`). -/
theorem div_partition_correct {m b : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    (subRange : Fin m → Fin b → Set ℝ) (hMeas : ∀ j k, MeasurableSet (subRange j k))
    (hDisj : ∀ j, Pairwise (Disjoint on subRange j))
    (hCover : ∀ j, (D j) (⋃ k, subRange j k) = 1)
    {N Q : ArithExpr m} (hN : N.IsConstDivFree) (hQ : Q.IsConstDivFree)
    {relErr absErr : (Fin m → ℝ) → Fin (ArithExpr.div N Q).opCount → ℝ}
    {ε u u₂ : ℝ} {n : ℕ} (hn : Even n)
    (hq_ne : ∀ᵐ x ∂Measure.pi D, Q.eval x ≠ 0)
    (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hR₂ : ∀ᵐ x ∂Measure.pi D, |(ArithExpr.div N Q).taylorRem₂ x (relErr x) (absErr x)| ≤ u₂) :
    (Measure.pi D).real {x | u ≤ (ArithExpr.div N Q).firstOrderTerm x (relErr x)} ≤
        symbolicPartitionFlag D subRange
          (divAuxPoly (pnDecomp sign (fracClearedPoly N Q)) Q.toMvPoly ε u) n ∧
      (Measure.pi D).real {x | u + u₂ ≤ (ArithExpr.div N Q).absRoundoffErr relErr absErr x} ≤
        symbolicPartitionFlag D subRange
          (divAuxPoly (pnDecomp sign (fracClearedPoly N Q)) Q.toMvPoly ε u) n :=
  partition_err_of_firstOrder (ArithExpr.div N Q) relErr absErr (by
    filter_upwards [hSign, hq_ne, hRel] with x hx hxQ hxRel huF
    have hmul := firstOrderTerm_div_mul_sq_of_isConstDivFree hN hQ hxQ (relErr x)
    have hp := pnDecomp_correct sign (fracClearedPoly N Q) hx hxRel
    rw [pnEval_divAuxPoly, ArithExpr.eval_toMvPoly_of_isConstDivFree hQ x]
    nlinarith [sq_nonneg (Q.eval x)]) hR₂ (partition_correct hD subRange hMeas hDisj hCover _ hn)

/-- **Remark 3** (`tex/algorithm.tex:533-538`): aggregating weighted local `n`-th moment Markov
bounds across a partition equals the global NM Markov bound identically. -/
theorem nm_partition_eq_global {m b : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (subRange : Fin m → Fin b → Set ℝ) (hMeas : ∀ j k, MeasurableSet (subRange j k))
    (hDisj : ∀ j, Pairwise (Disjoint on subRange j))
    (hCover : ∀ j, (D j) (⋃ k, subRange j k) = 1)
    (p : MvPolynomial (PNVar m) ℝ) (ε u : ℝ) (n : ℕ) :
    ∑ idx : Fin m → Fin b, (∏ j : Fin m, (D j).real (subRange j (idx j))) *
        (symbolicExpectPoly (fun j ↦ ProbabilityTheory.cond (D j) (subRange j (idx j)))
          (p ^ n) * ε ^ n / u ^ n) =
      symbolicExpectPoly D (p ^ n) * ε ^ n / u ^ n := by
  have _ : ∀ j, IsFiniteMeasure (D j) := fun j ↦ (hD j).isFiniteMeasure
  have hD_loc : ∀ (idx : Fin m → Fin b) (j : Fin m),
      HasAllMoments (ProbabilityTheory.cond (D j) (subRange j (idx j))) :=
    fun idx j ↦ (hD j).cond (subRange j (idx j))
  have hterm : ∀ idx : Fin m → Fin b,
      symbolicExpectPoly (fun j ↦ ProbabilityTheory.cond (D j) (subRange j (idx j))) (p ^ n) =
        ∫ x, pnEval x p ^ n ∂ProbabilityTheory.cond (Measure.pi D) (subRegion subRange idx) :=
    fun idx ↦ by rw [cond_pi_subRegion, symbolicExpectPoly_pow_eq_integral (hD_loc idx)]
  simp_rw [hterm, mul_div_assoc', ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul]
  rw [sum_weight_mul_integral_cond_eq D subRange hMeas hDisj hCover (fun x ↦ pnEval x p ^ n)
    (integrable_pnEval_pow hD p n), symbolicExpectPoly_pow_eq_integral hD p n]

/-- SMT-pruned local flag on sub-region `B = subRegion subRange idx`. -/
def smtPrunedLocalFlag {m b : ℕ} (D : Fin m → Measure ℝ)
    (subRange : Fin m → Fin b → Set ℝ) (idx : Fin m → Fin b) (K : MvPolynomial (PNVar m) ℝ)
    (n : ℕ) (prune : (Fin m → Fin b) → Prop) [DecidablePred prune] : ℝ :=
  if prune idx then 0 else symbolicLocalFlag D subRange idx K n

theorem smtPrunedLocalFlag_def {m b : ℕ} (D : Fin m → Measure ℝ)
    (subRange : Fin m → Fin b → Set ℝ) (idx : Fin m → Fin b)
    (K : MvPolynomial (PNVar m) ℝ) (n : ℕ)
    (prune : (Fin m → Fin b) → Prop) [DecidablePred prune] :
    smtPrunedLocalFlag D subRange idx K n prune =
      if prune idx then 0 else symbolicLocalFlag D subRange idx K n := by rfl

/-- SMT-pruned partition flag (`tex/appendix.tex`, Remark 5). -/
def smtPrunedPartitionFlag {m b : ℕ} (D : Fin m → Measure ℝ)
    (subRange : Fin m → Fin b → Set ℝ) (K : MvPolynomial (PNVar m) ℝ) (n : ℕ)
    (prune : (Fin m → Fin b) → Prop) [DecidablePred prune] : ℝ :=
  ∑ idx : Fin m → Fin b,
    (∏ j : Fin m, (D j).real (subRange j (idx j))) *
      smtPrunedLocalFlag D subRange idx K n prune

theorem smtPrunedPartitionFlag_def {m b : ℕ} (D : Fin m → Measure ℝ)
    (subRange : Fin m → Fin b → Set ℝ) (K : MvPolynomial (PNVar m) ℝ) (n : ℕ)
    (prune : (Fin m → Fin b) → Prop) [DecidablePred prune] :
    smtPrunedPartitionFlag D subRange K n prune =
      ∑ idx : Fin m → Fin b, (∏ j : Fin m, (D j).real (subRange j (idx j))) *
        smtPrunedLocalFlag D subRange idx K n prune := by rfl

private theorem partition_sum_le_of_local {m b : ℕ} {D : Fin m → Measure ℝ}
    [∀ j, IsProbabilityMeasure (D j)] (subRange : Fin m → Fin b → Set ℝ)
    (hMeas : ∀ j k, MeasurableSet (subRange j k))
    (hDisj : ∀ j, Pairwise (Disjoint on subRange j))
    (hCover : ∀ j, (D j) (⋃ k, subRange j k) = 1)
    {E : Set (Fin m → ℝ)} (hE_meas : MeasurableSet E) (loc : (Fin m → Fin b) → ℝ)
    (hLoc_nn : ∀ idx, 0 ≤ loc idx)
    (hLoc : ∀ idx, Measure.pi D (subRegion subRange idx) ≠ 0 →
      (ProbabilityTheory.cond (Measure.pi D) (subRegion subRange idx)).real E ≤ loc idx) :
    (Measure.pi D).real E ≤
      ∑ idx : Fin m → Fin b, (∏ j : Fin m, (D j).real (subRange j (idx j))) * loc idx := by
  set P := Measure.pi D; have hB_meas := measurableSet_subRegion hMeas
  have hU_compl : P (⋃ idx : Fin m → Fin b, subRegion subRange idx)ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.iUnion hB_meas) (measure_ne_top P _), iUnion_subRegion_eq,
      Measure.pi_pi, Finset.prod_eq_one fun j _ ↦ hCover j, measure_univ, tsub_self]
  have hPE_sum : P.real E = ∑ idx : Fin m → Fin b, P.real (subRegion subRange idx ∩ E) := by
    rw [measureReal_def, ← measure_inter_conull (s := E) hU_compl,
      show E ∩ (⋃ idx : Fin m → Fin b, subRegion subRange idx) =
        ⋃ idx ∈ (Finset.univ : Finset (Fin m → Fin b)), (subRegion subRange idx ∩ E) by
        ext x; simp [and_comm],
      measure_biUnion_finset (fun _ _ _ _ hne ↦
        (subRegion_pairwiseDisjoint hDisj hne).mono Set.inter_subset_left Set.inter_subset_left)
        (fun idx _ ↦ (hB_meas idx).inter hE_meas),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]; rfl
  rw [hPE_sum]; refine Finset.sum_le_sum fun idx _ ↦ ?_
  rw [← measureReal_subRegion D subRange idx]
  by_cases hB_zero : P (subRegion subRange idx) = 0
  · simp only [measureReal_def, measure_mono_null Set.inter_subset_left hB_zero,
      ENNReal.toReal_zero]; exact mul_nonneg ENNReal.toReal_nonneg (hLoc_nn idx)
  have hreal := congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter (hB_meas idx) E P)
  rw [ENNReal.toReal_mul] at hreal
  rw [show P.real (subRegion subRange idx ∩ E) = P.real (subRegion subRange idx) *
      (ProbabilityTheory.cond P (subRegion subRange idx)).real E by
    simpa only [measureReal_def, mul_comm] using hreal.symm]
  exact mul_le_mul_of_nonneg_left (hLoc idx hB_zero) measureReal_nonneg

private theorem symbolicLocalFlag_nonneg {m b : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) (subRange : Fin m → Fin b → Set ℝ)
    (idx : Fin m → Fin b) (K : MvPolynomial (PNVar m) ℝ) {n : ℕ} (hn : Even n) :
    0 ≤ symbolicLocalFlag D subRange idx K n := by
  have _ : ∀ j, IsFiniteMeasure (D j) := fun j ↦ (hD j).isFiniteMeasure
  have hD_loc : ∀ j, HasAllMoments (ProbabilityTheory.cond (D j) (subRange j (idx j))) :=
    fun j ↦ (hD j).cond (subRange j (idx j))
  rw [symbolicLocalFlag_def]; dsimp only; split_ifs
  · refine le_min (by norm_num) (div_nonneg ?_ (hn.pow_nonneg _))
    rw [symbolicExpectPoly_sub_C_pow_eq_integral hD_loc K]
    exact integral_nonneg fun _ ↦ hn.pow_nonneg _
  · norm_num

private theorem cond_pnEval_nonneg_le_localFlag {m b : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (subRange : Fin m → Fin b → Set ℝ) (idx : Fin m → Fin b)
    (K : MvPolynomial (PNVar m) ℝ) {n : ℕ} (hn : Even n)
    (hB_nz : Measure.pi D (subRegion subRange idx) ≠ 0) :
    (ProbabilityTheory.cond (Measure.pi D) (subRegion subRange idx)).real {x | 0 ≤ pnEval x K} ≤
      symbolicLocalFlag D subRange idx K n := by
  rw [symbolicLocalFlag_eq_localFlag hD subRange idx K n, localFlag_def]; dsimp only
  set Q := ProbabilityTheory.cond (Measure.pi D) (subRegion subRange idx)
  have _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hB_nz
  split_ifs with hμ
  · refine le_min measureReal_le_one ?_
    rcases eq_or_ne n 0 with rfl | hn_ne
    · simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, div_one]
      exact measureReal_le_one
    have _ : ∀ j, IsFiniteMeasure (D j) := fun j ↦ (hD j).isFiniteMeasure
    have hD_loc : ∀ j, HasAllMoments (ProbabilityTheory.cond (D j) (subRange j (idx j))) :=
      fun j ↦ (hD j).cond (subRange j (idx j))
    have hK_int : Integrable (fun x ↦ pnEval x K) Q := by
      change Integrable (fun x ↦ pnEval x K) (ProbabilityTheory.cond (Measure.pi D) _)
      rw [cond_pi_subRegion]; exact integrable_pnEval hD_loc K
    have hK_sub_int :
        Integrable (fun x ↦ (pnEval x K - 0 - ∫ y, (pnEval y K - 0) ∂Q) ^ n) Q := by
      set μ := ∫ y, (pnEval y K - 0) ∂Q
      change Integrable (fun x ↦ (pnEval x K - 0 - μ) ^ n)
        (ProbabilityTheory.cond (Measure.pi D) _)
      rw [show (fun x ↦ (pnEval x K - 0 - μ) ^ n) =
          fun x ↦ pnEval x ((K - MvPolynomial.C μ) ^ n) from funext fun x ↦ by simp,
        cond_pi_subRegion]; exact integrable_pnEval hD_loc _
    simpa only [sub_zero, cmbFlagVal_def] using cmbFlag_prob_le (P := Q) (F := fun x ↦ pnEval x K)
      (Y := fun x ↦ pnEval x K) (u := 0) hn (ae_of_all _ fun _ ↦ le_rfl)
      hK_int hK_sub_int (by simpa only [sub_zero] using hμ)
  · exact measureReal_le_one

/-- Soundness of SMT pruning for non-strict violations `P[0 ≤ pnEval x K]`. -/
theorem smtPrunedPartitionFlag_nonneg_prob_le {m b : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (subRange : Fin m → Fin b → Set ℝ) (hMeas : ∀ j k, MeasurableSet (subRange j k))
    (hDisj : ∀ j, Pairwise (Disjoint on subRange j))
    (hCover : ∀ j, (D j) (⋃ k, subRange j k) = 1)
    (K : MvPolynomial (PNVar m) ℝ) {n : ℕ} (hn : Even n)
    (prune : (Fin m → Fin b) → Prop) [DecidablePred prune]
    (hPrune : ∀ idx, prune idx → ∀ x ∈ subRegion subRange idx, pnEval x K < 0) :
    (Measure.pi D).real {x | 0 ≤ pnEval x K} ≤ smtPrunedPartitionFlag D subRange K n prune := by
  rw [smtPrunedPartitionFlag_def]
  refine partition_sum_le_of_local subRange hMeas hDisj hCover
    ((measurable_pnEval K) measurableSet_Ici) _ (fun idx ↦ by
      rw [smtPrunedLocalFlag_def]; split_ifs
      · exact le_rfl
      · exact symbolicLocalFlag_nonneg hD subRange idx K hn)
    fun idx hB_nz ↦ ?_
  rw [smtPrunedLocalFlag_def]; split_ifs with hpr
  · exact le_of_eq (cond_real_nonneg_eq_zero_of_lt (Measure.pi D)
      (measurableSet_subRegion hMeas idx) (hPrune idx hpr))
  · exact cond_pnEval_nonneg_le_localFlag hD subRange idx K hn hB_nz

/-- Soundness of SMT pruning for strict violations `P[0 < pnEval x K]` under
`¬ ∃ x, x ∈ subRegion subRange idx ∧ 0 < pnEval x K`. -/
theorem smtPrunedPartitionFlag_pos_prob_le {m b : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (subRange : Fin m → Fin b → Set ℝ) (hMeas : ∀ j k, MeasurableSet (subRange j k))
    (hDisj : ∀ j, Pairwise (Disjoint on subRange j))
    (hCover : ∀ j, (D j) (⋃ k, subRange j k) = 1)
    (K : MvPolynomial (PNVar m) ℝ) {n : ℕ} (hn : Even n)
    (prune : (Fin m → Fin b) → Prop) [DecidablePred prune]
    (hPrune : ∀ idx, prune idx → ¬ ∃ x, x ∈ subRegion subRange idx ∧ 0 < pnEval x K) :
    (Measure.pi D).real {x | 0 < pnEval x K} ≤ smtPrunedPartitionFlag D subRange K n prune := by
  rw [smtPrunedPartitionFlag_def]
  refine partition_sum_le_of_local subRange hMeas hDisj hCover
    ((measurable_pnEval K) measurableSet_Ioi) _ (fun idx ↦ by
      rw [smtPrunedLocalFlag_def]; split_ifs
      · exact le_rfl
      · exact symbolicLocalFlag_nonneg hD subRange idx K hn)
    fun idx hB_nz ↦ ?_
  rw [smtPrunedLocalFlag_def]; split_ifs with hpr
  · exact le_of_eq (cond_real_pos_eq_zero_of_le (Measure.pi D)
      (measurableSet_subRegion hMeas idx) fun x hxB ↦
        not_lt.mp fun hlt ↦ hPrune idx hpr ⟨x, hxB, hlt⟩)
  · have _ := ProbabilityTheory.cond_isProbabilityMeasure hB_nz
    exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
      (cond_pnEval_nonneg_le_localFlag hD subRange idx K hn hB_nz)

/-- Remark 5 implication-vs-conjunction witness on any proper sub-region `B ≠ Set.univ`. -/
theorem smt_implication_query_sat_of_proper_subRegion {α : Type*} (B : Set α)
    (hproper : B ≠ Set.univ) (K : α → ℝ) :
    (∃ x, x ∈ B → 0 < K x) ∧ ((¬ ∃ x, x ∈ B ∧ 0 < K x) ↔ ∀ x ∈ B, K x ≤ 0) :=
  ⟨let ⟨x, hx⟩ := Set.nonempty_compl.mpr hproper; ⟨x, fun hxB ↦ False.elim (hx hxB)⟩,
   ⟨fun hnot x hxB ↦ not_lt.mp fun hlt ↦ hnot ⟨x, hxB, hlt⟩,
    fun hle ⟨x, hxB, hlt⟩ ↦ (not_le_of_gt hlt) (hle x hxB)⟩⟩

/-- Remark 5 boundary witness: when `K_u = 0` on `B = [-1, 0]` under `Uniform[-1, 1]`,
`∀ x ∈ B, K_u x ≤ 0`, yet `(cond D B).real {x | 0 ≤ K_u x} = 1 > 0`. -/
theorem smt_pruning_boundary_witness :
    let D : Measure ℝ := uniformMeasure (-1) 1; let B : Set ℝ := Set.Icc (-1) 0
    let K : ℝ → ℝ := fun _ ↦ 0
    MeasurableSet B ∧ D B ≠ 0 ∧ (∀ x ∈ B, K x ≤ 0) ∧
      (ProbabilityTheory.cond D B).real {x | 0 ≤ K x} = 1 := by
  dsimp only; set D : Measure ℝ := uniformMeasure (-1) 1; set B : Set ℝ := Set.Icc (-1) 0
  have hDB_eq : D B = 1 / 2 := by
    rw [uniformMeasure_apply, show B ∩ Set.Ioc (-1) 1 = Set.Ioc (-1) 0 by
      ext x; simp only [B, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨⟨_, hx2⟩, hx3, _⟩ ↦ ⟨hx3, hx2⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨⟨hx1.le, hx2⟩, hx1, by linarith⟩⟩, Real.volume_Ioc]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hDB_ne : D B ≠ 0 := by rw [hDB_eq]; norm_num
  have _ := ProbabilityTheory.cond_isProbabilityMeasure hDB_ne
  refine ⟨measurableSet_Icc, hDB_ne, fun _ _ ↦ le_rfl, ?_⟩
  rw [show {x : ℝ | (0 : ℝ) ≤ (fun _ ↦ (0 : ℝ)) x} = Set.univ from by ext; simp, probReal_univ]

/-! ### 6. Brute-Force Second-Order Bound Integration (Appendix D) -/

/-- Appendix D (`sec:bruteforce`) bridge: `r₂Expr.bfBound` bounds `|e.taylorRem₂ x rel' abs'|`. -/
theorem rem2_le_bfBound {m k : ℕ} {e : ArithExpr m} {r₂Expr : ArithExpr (m + (k + k))}
    (hr₂ : r₂Expr.IsConstDivFree) {lo hi : Fin m → ℝ} {ε δ : ℝ}
    {x : Fin m → ℝ} (hx : ∀ j, lo j ≤ x j ∧ x j ≤ hi j)
    {rel' abs' : Fin e.opCount → ℝ} (hrel : ∀ i, |rel' i| ≤ ε) (habs : ∀ i, |abs' i| ≤ δ)
    (hk : k = e.opCount)
    (heval : r₂Expr.eval (Fin.append x (Fin.append (rel' ∘ Fin.cast hk) (abs' ∘ Fin.cast hk))) =
      e.taylorRem₂ x rel' abs') :
    |e.taylorRem₂ x rel' abs'| ≤
      r₂Expr.bfBound (Fin.append lo (Fin.append (fun _ ↦ -ε) (fun _ ↦ -δ)))
        (Fin.append hi (Fin.append (fun _ ↦ ε) (fun _ ↦ δ))) := by
  subst hk; refine (r₂Expr.abs_eval_le_bfBound hr₂ ?_).trans_eq' (congrArg abs heval)
  exact Fin.addCases (fun a ↦ by simpa using hx a)
    (Fin.addCases (fun a ↦ by simpa [Fin.addCases, Fin.append] using abs_le.mp (hrel a))
      (fun b ↦ by simpa [Fin.addCases, Fin.append] using abs_le.mp (habs b)))

/-- End-to-end NM soundness theorem with Appendix D brute-force `u₂ = r₂Expr.bfBound ...`. -/
theorem nm_correct_bfBound {m : ℕ} {D : Fin m → Measure ℝ}
    (hD : ∀ j, HasAllMoments (D j)) [∀ j, IsProbabilityMeasure (D j)]
    (sign : Fin m → VarSign) (hSign : ∀ᵐ x ∂Measure.pi D, SignValid sign x)
    {f : ArithExpr m} (hf : f.IsConstDivFree)
    {r₂Expr : ArithExpr (m + (f.opCount + f.opCount))} (hr₂ : r₂Expr.IsConstDivFree)
    {lo hi : Fin m → ℝ} (hBox : ∀ᵐ x ∂Measure.pi D, ∀ j, lo j ≤ x j ∧ x j ≤ hi j)
    {relErr absErr : (Fin m → ℝ) → Fin f.opCount → ℝ} {ε δ c : ℝ}
    (hε : 0 < ε) (hRel : ∀ᵐ x ∂Measure.pi D, ∀ i, |relErr x i| ≤ ε)
    (hAbs : ∀ᵐ x ∂Measure.pi D, ∀ i, |absErr x i| ≤ δ)
    (hr₂_eq : ∀ᵐ x ∂Measure.pi D,
      r₂Expr.eval (Fin.append x (Fin.append (relErr x) (absErr x))) =
        f.taylorRem₂ x (relErr x) (absErr x))
    (hc : c ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n)
    (hmom_pos : 0 < symbolicExpectPoly D (pnDecomp sign f.partialEPoly ^ n)) :
    let u₂ := r₂Expr.bfBound (Fin.append lo (Fin.append (fun _ ↦ -ε) (fun _ ↦ -δ)))
      (Fin.append hi (Fin.append (fun _ ↦ ε) (fun _ ↦ δ)))
    (Measure.pi D).real
        {x | nmThreshold D sign f ε c n u₂ ≤ f.absRoundoffErr relErr absErr x} ≤ 1 - c ∧
      c ≤ (Measure.pi D).real
        {x | f.absRoundoffErr relErr absErr x < nmThreshold D sign f ε c n u₂} :=
  nm_correct hD sign hSign hf hε hRel (by
    filter_upwards [hBox, hRel, hAbs, hr₂_eq] with x hx hxRel hxAbs heq
    exact rem2_le_bfBound hr₂ hx hxRel hxAbs rfl (by simpa using heq)) hc hn hmom_pos

end Papers.arxiv_2605_04232

end

end
