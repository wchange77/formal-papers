module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Al Ghattas, Jiajun Bao, Daniel
   Sanz-Alonso, "Ensemble Kalman Filters with Resampling", arXiv:2308.08751 (v1),
   https://arxiv.org/abs/2308.08751, DOI: https://doi.org/10.1137/23M1594935. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.GaussianQuadraticForm
public import PaperLib.Probability.GenericChaining.GaussianChaos
public import Papers.arxiv_2308_08751.EnsembleUpdates
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# $L^q$ Continuity of Kalman Operators and Gaussian Norm / Trace Concentration

Formalizes $L^q$ probability helpers, $L^q$ continuity of the Kalman mean- and covariance-update
operators (`\label{lem:MeanOpCtyBddLp}`, `\label{lem:CovarOpCtyBddLp}`), Gaussian Euclidean norm
concentration (`\label{thm:SubGaussianConcentration}`), Gaussian sample-mean $L^q$ bounds
(`\label{lem:GaussianTraceLqBound}`), and sample-covariance trace concentration and $L^q$ bounds
(`\label{lem:TraceConcentration2}`) for *Ensemble Kalman Filters with Resampling*
(`arXiv:2308.08751v1`), using standard Lean axioms only.

## Source correspondence

- `main.tex`: Appendix B.2 Lemmas `\label{lem:MeanOpCtyBddLp}`,
  `\label{lem:CovarOpCtyBddLp}`, Theorem `\label{thm:SubGaussianConcentration}`, Lemma
  `\label{lem:TraceConcentration2}`, and Lemma `\label{lem:GaussianTraceLqBound}`.
-/

public section

namespace Papers.arxiv_2308_08751

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace
  Topology

/-! ### 1. $L^q$ Norm Calculus and Sub-Exponential Tail Helpers -/

section LpHelpers

private lemma ofReal_ne_zero_of_pos {q : ℝ} (hq : 0 < q) : ENNReal.ofReal q ≠ 0 :=
  ENNReal.ofReal_pos.mpr hq |>.ne'

private lemma ofReal_toReal_eq {q : ℝ} (hq : 0 ≤ q) : (ENNReal.ofReal q).toReal = q :=
  ENNReal.toReal_ofReal hq

/-- Cauchy–Schwarz inequality for `eLpNorm`: `‖f * g‖_q ≤ ‖f‖_{2q} * ‖g‖_{2q}` for `1 ≤ q`. -/
theorem eLpNorm_mul_le_eLpNorm_two_mul_eLpNorm_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) :
    eLpNorm (fun ω ↦ f ω * g ω) (ENNReal.ofReal q) P ≤
      eLpNorm f (ENNReal.ofReal (2 * q)) P * eLpNorm g (ENNReal.ofReal (2 * q)) P := by
  have hq0 : 0 < q := by linarith
  have h2q0 : 0 < 2 * q := by linarith
  have hholder : Real.HolderTriple (2 * q) (2 * q) q :=
    ⟨by field_simp [hq0.ne']; ring, by positivity, by positivity⟩
  have hfg : AEStronglyMeasurable (fun ω ↦ f ω * g ω) P := hf.mul hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_ne_zero_of_pos hq0)
      ENNReal.ofReal_ne_top hfg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_ne_zero_of_pos h2q0) ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_ne_zero_of_pos h2q0) ENNReal.ofReal_ne_top hg,
    ofReal_toReal_eq hq0.le, ofReal_toReal_eq h2q0.le]
  refine (le_of_eq ?_).trans (ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hholder P
    hf.aemeasurable.eNorm hg.aemeasurable.eNorm)
  congr 1; exact lintegral_congr fun ω ↦ by simp [eNorm_mul]

/-- Squaring identity for `eLpNorm`: `‖f ^ 2‖_q = ‖f‖_{2q} ^ 2` for `0 < q`. -/
theorem eLpNorm_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun ω ↦ f ω ^ 2) (ENNReal.ofReal q) P =
      eLpNorm f (ENNReal.ofReal (2 * q)) P ^ 2 := by
  have h2q : 0 < 2 * q := by linarith
  have hf2 : AEStronglyMeasurable (fun ω ↦ f ω ^ 2) P := hf.pow 2
  rw [eLpNorm_eq_eLpNorm' (ofReal_ne_zero_of_pos hq) ENNReal.ofReal_ne_top hf2,
    eLpNorm_eq_eLpNorm' (ofReal_ne_zero_of_pos h2q) ENNReal.ofReal_ne_top hf,
    ofReal_toReal_eq hq.le, ofReal_toReal_eq h2q.le, eLpNorm', eLpNorm']
  have hmul : (∫⁻ a, ‖f a ^ 2‖ₑ ^ q ∂P) = ∫⁻ a, ‖f a‖ₑ ^ (2 * q) ∂P :=
    lintegral_congr fun a ↦ by
      rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_comm 2 q]
  rw [hmul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 2; push_cast; field_simp [hq.ne']

/-- Constant `L^q` norm on a probability space equals `ENNReal.ofReal |c|`. -/
theorem eLpNorm_const_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun _ : Ω ↦ c) (ENNReal.ofReal q) P = ENNReal.ofReal |c| := by
  rw [eLpNorm_const' c (ofReal_ne_zero_of_pos hq) ENNReal.ofReal_ne_top, measure_univ,
    ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs]

/-- Almost-everywhere real domination implies `eLpNorm` monotonicity for any target normed
group. -/
theorem eLpNorm_mono_real_ae {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {f : Ω → E} {g : Ω → ℝ} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f P) (h : ∀ᵐ ω ∂P, ‖f ω‖ ≤ g ω) :
    eLpNorm f p P ≤ eLpNorm g p P := by
  refine eLpNorm_mono_ae hf ?_
  filter_upwards [h] with ω hω
  exact hω.trans (le_abs_self (g ω))

/-- Convert an integrable `L^q` moment bound `(∫ ‖Z‖ ^ q) ^ (1 / q) ≤ B` into an `eLpNorm`
bound `eLpNorm Z (ENNReal.ofReal q) P ≤ ENNReal.ofReal B`. -/
theorem eLpNorm_le_of_integral_rpow_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {Z : Ω → E} {q B : ℝ} (hq : 0 < q)
    (hZ : AEStronglyMeasurable Z P) (hint : Integrable (fun ω ↦ ‖Z ω‖ ^ q) P)
    (hle : (∫ ω, ‖Z ω‖ ^ q ∂P) ^ (1 / q) ≤ B) :
    eLpNorm Z (ENNReal.ofReal q) P ≤ ENNReal.ofReal B := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_ne_zero_of_pos hq) ENNReal.ofReal_ne_top hZ,
    ofReal_toReal_eq hq.le]
  have hcongr : (∫⁻ ω, ‖Z ω‖ₑ ^ q ∂P) = ∫⁻ ω, ENNReal.ofReal (‖Z ω‖ ^ q) ∂P :=
    lintegral_congr fun ω ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ by positivity),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω ↦ by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

/-- Extract `MemLp Z (ENNReal.ofReal q) P` and `(∫ ‖Z‖ ^ q) ^ (1 / q) ≤ B` from an `eLpNorm`
upper bound `eLpNorm Z (ENNReal.ofReal q) P ≤ ENNReal.ofReal B`. -/
theorem memLp_and_integral_rpow_le_of_eLpNorm_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {Z : Ω → E} {q B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hZ : AEStronglyMeasurable Z P)
    (hle : eLpNorm Z (ENNReal.ofReal q) P ≤ ENNReal.ofReal B) :
    MemLp Z (ENNReal.ofReal q) P ∧ (∫ ω, ‖Z ω‖ ^ q ∂P) ^ (1 / q) ≤ B := by
  refine ⟨hle.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have heq_e := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_ne_zero_of_pos hq)
    ENNReal.ofReal_ne_top hZ
  rw [ofReal_toReal_eq hq.le] at heq_e
  have hrpow : (∫⁻ ω, ‖Z ω‖ₑ ^ q ∂P) < ∞ := by
    have hpow : eLpNorm Z (ENNReal.ofReal q) P ^ q = ∫⁻ ω, ‖Z ω‖ₑ ^ q ∂P := by
      rw [heq_e, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
    exact hpow ▸ ENNReal.rpow_lt_top_of_nonneg hq.le (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hcongr : (∫⁻ ω, ENNReal.ofReal (‖Z ω‖ ^ q) ∂P) = ∫⁻ ω, ‖Z ω‖ₑ ^ q ∂P :=
    lintegral_congr fun ω ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  have hint : Integrable (fun ω ↦ ‖Z ω‖ ^ q) P :=
    ⟨(hZ.norm.aemeasurable.pow_const q).aestronglyMeasurable, by
      refine (le_of_eq ?_).trans_lt (hcongr.symm ▸ hrpow)
      exact lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]⟩
  have heq : ENNReal.ofReal ((∫ ω, ‖Z ω‖ ^ q ∂P) ^ (1 / q)) = eLpNorm Z (ENNReal.ofReal q) P := by
    rw [heq_e, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω ↦ by positivity)
        (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ by positivity), hcongr]
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp (heq ▸ hle)

/-- Explicit dimensionless constant `1 + 2 * q * Gamma q / c ^ q` for `L^q` norms under
sub-exponential tails. -/
noncomputable def subexpLqConst (q c : ℝ) : ℝ :=
  1 + 2 * q * Real.Gamma q / c ^ q

lemma subexpLqConst_def (q c : ℝ) :
    subexpLqConst q c = 1 + 2 * q * Real.Gamma q / c ^ q := by rfl

lemma subexpLqConst_pos {q c : ℝ} (hq : 0 < q) (hc : 0 < c) : 0 < subexpLqConst q c := by
  have _ := Real.Gamma_pos_of_pos hq
  rw [subexpLqConst_def]; positivity

/-- Integrate a sub-exponential tail bound `P.real {ω | A * u < Z ω} ≤ 2 * exp (-c * u)`
for all `u ≥ 1` (`0 ≤ A`, `0 < c`, `1 ≤ q`) into an `L^q` bound
`eLpNorm Z (ENNReal.ofReal q) P ≤ ENNReal.ofReal (subexpLqConst q c * A)`. -/
theorem eLpNorm_le_of_subexponential_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {q A c : ℝ}
    (hq : 1 ≤ q) (hA : 0 ≤ A) (hc : 0 < c)
    (hZ_nn : 0 ≤ᵐ[P] Z) (hZ_meas : AEMeasurable Z P)
    (htail : ∀ u : ℝ, 1 ≤ u → P.real {ω | A * u < Z ω} ≤ 2 * Real.exp (-c * u)) :
    eLpNorm Z (ENNReal.ofReal q) P ≤ ENNReal.ofReal (subexpLqConst q c * A) := by
  have hq0 : 0 < q := by linarith
  rcases eq_or_lt_of_le hA with rfl | hApos
  · have hzero_real : P.real {ω | 0 < Z ω} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      have htend : Tendsto (fun u : ℝ ↦ 2 * Real.exp (-c * u)) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc))
      exact ge_of_tendsto htend
        ((eventually_ge_atTop 1).mono fun u hu ↦ by simpa [zero_mul] using htail u hu)
    have hzero : P {ω | 0 < Z ω} = 0 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def, hzero_real,
        ENNReal.ofReal_zero]
    have hZ0 : Z =ᵐ[P] 0 := by
      have hset : {a | ¬ Z a ≤ 0} = {ω | 0 < Z ω} := by ext; simp [not_le]
      filter_upwards [hZ_nn, ae_iff.mpr (hset ▸ hzero)] with ω hnn hle
      exact le_antisymm hle hnn
    rw [eLpNorm_congr_ae hZ0, eLpNorm_zero, mul_zero, ENNReal.ofReal_zero]
  · have hI0 : ∫⁻ t in Set.Ioc (0 : ℝ) A, P {ω | t < Z ω} * ENNReal.ofReal (t ^ (q - 1)) ≤
        ENNReal.ofReal (A ^ q / q) := by
      refine (setLIntegral_mono' measurableSet_Ioc fun t _ ↦ by
        simpa using mul_le_mul_left (prob_le_one (μ := P) (s := {ω | t < Z ω})) _).trans ?_
      have hint_pow : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1)) (Set.Ioc 0 A) :=
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := A) (by linarith)).1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pow
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _),
        ← intervalIntegral.integral_of_le hApos.le, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero, show q - 1 + 1 = q by ring]
    have hI1 : ∫⁻ t in Set.Ioi A, P {ω | t < Z ω} * ENNReal.ofReal (t ^ (q - 1)) ≤
        ENNReal.ofReal (2 * Real.Gamma q / c ^ q * A ^ q) := by
      have hsub_le : ∫⁻ t in Set.Ioi A, P {ω | t < Z ω} * ENNReal.ofReal (t ^ (q - 1)) ≤
          ∫⁻ t in Set.Ioi A, ENNReal.ofReal (2 * (t ^ (q - 1) * Real.exp (-(c / A) * t))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        have hmeas_le : P {ω | t < Z ω} ≤ ENNReal.ofReal (2 * Real.exp (-(c / A) * t)) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
          refine ENNReal.ofReal_le_ofReal ?_
          have ht' := htail (t / A) ((one_le_div hApos).mpr ht.le)
          rwa [mul_div_cancel₀ t hApos.ne', show -c * (t / A) = -(c / A) * t by ring] at ht'
        calc P {ω | t < Z ω} * ENNReal.ofReal (t ^ (q - 1))
            ≤ ENNReal.ofReal (2 * Real.exp (-(c / A) * t)) * ENNReal.ofReal (t ^ (q - 1)) :=
              mul_le_mul_left hmeas_le _
          _ = ENNReal.ofReal (2 * (t ^ (q - 1) * Real.exp (-(c / A) * t))) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two (Real.exp_nonneg _))]
              congr 1; ring
      have hb : 0 < c / A := div_pos hc hApos
      have hint_gamma : IntegrableOn
          (fun t : ℝ ↦ 2 * (t ^ (q - 1) * Real.exp (-(c / A) * t))) (Set.Ioi 0) :=
        IntegrableOn.congr_fun
          ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := q - 1) (b := c / A)
            (by linarith) one_pos hb).const_mul 2)
          (fun t _ ↦ by simp [Real.rpow_one, neg_mul]) measurableSet_Ioi
      have hval : ∫ t in Set.Ioi (0 : ℝ), 2 * (t ^ (q - 1) * Real.exp (-(c / A) * t)) =
          2 * Real.Gamma q / c ^ q * A ^ q := by
        rw [integral_const_mul]
        have hg := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := q - 1) (b := c / A)
          one_pos (by linarith) hb
        simp only [Real.rpow_one, div_one, sub_add_cancel, mul_one] at hg
        rw [hg, Real.rpow_neg hb.le, Real.div_rpow hc.le hApos.le, inv_div]; ring
      refine (hsub_le.trans (lintegral_mono_set (Set.Ioi_subset_Ioi hApos.le))).trans_eq ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hint_gamma
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))),
        hval]
    have hlint : ∫⁻ ω, ENNReal.ofReal (Z ω ^ q) ∂P ≤
        ENNReal.ofReal (subexpLqConst q c * A ^ q) := by
      rw [lintegral_rpow_eq_lintegral_meas_lt_mul P hZ_nn hZ_meas hq0,
        (Set.Ioc_union_Ioi_eq_Ioi hApos.le).symm,
        lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
      refine (mul_le_mul_right (add_le_add hI0 hI1) _).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hq0.le,
        subexpLqConst_def]
      congr 1; field_simp [hq0.ne']
    have hZ_aes : AEStronglyMeasurable Z P := hZ_meas.aestronglyMeasurable
    have hcongr_e : (∫⁻ ω, ‖Z ω‖ₑ ^ q ∂P) = ∫⁻ ω, ENNReal.ofReal (Z ω ^ q) ∂P :=
      lintegral_congr_ae (by
        filter_upwards [hZ_nn] with ω hω
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω, ENNReal.ofReal_rpow_of_nonneg hω hq0.le])
    have h1le : 1 ≤ subexpLqConst q c := by
      rw [subexpLqConst_def]
      have _ := (Real.Gamma_pos_of_pos hq0).le
      linarith [show 0 ≤ 2 * q * Real.Gamma q / c ^ q by positivity]
    have hconst_pos := subexpLqConst_pos hq0 hc
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_ne_zero_of_pos hq0) ENNReal.ofReal_ne_top
        hZ_aes, ofReal_toReal_eq hq0.le, hcongr_e]
    refine (ENNReal.rpow_le_rpow hlint (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow hconst_pos.le (by positivity), ← Real.rpow_mul hApos.le,
      mul_one_div_cancel hq0.ne', Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le h1le (div_le_one_of_le₀ hq hq0.le)) hApos.le)

end LpHelpers

/-! ### 2. $L^q$ Continuity of the Kalman Mean- and Covariance-Update Operators -/

section KalmanLpContinuity

private lemma eLpNorm_const_mul_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ c * f ω) p P = ENNReal.ofReal c * eLpNorm f p P := by
  change eLpNorm (c • f) p P = _
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc]

private lemma measurable_matrix_inv {k : Type*} [Fintype k] [DecidableEq k] :
    Measurable (Inv.inv : Matrix k k ℝ → Matrix k k ℝ) := by
  have heq : (Inv.inv : Matrix k k ℝ → Matrix k k ℝ) = fun A ↦ A.det⁻¹ • A.adjugate := by
    ext A i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private lemma measurable_kalmanGain {d k : Type*} [Fintype d] [Fintype k] [DecidableEq k]
    (H : Matrix k d ℝ) (Γ : Matrix k k ℝ) :
    Measurable (fun C : Matrix d d ℝ ↦ kalmanGain H Γ C) := by
  have heq : (fun C : Matrix d d ℝ ↦ kalmanGain H Γ C) =
      fun C ↦ (C * Hᵀ) * (H * C * Hᵀ + Γ)⁻¹ := by
    ext C i j; simp [kalmanGain_def]
  rw [heq]
  have hmul : Continuous (fun p : Matrix d k ℝ × Matrix k k ℝ ↦ p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hL : Continuous (fun C : Matrix d d ℝ ↦ C * Hᵀ) :=
    continuous_id.matrix_mul continuous_const
  have hR : Continuous (fun C : Matrix d d ℝ ↦ H * C * Hᵀ + Γ) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const
  exact hmul.measurable.comp (hL.measurable.prodMk (measurable_matrix_inv.comp hR.measurable))

/-- **$L^q$ continuity of the Kalman mean-update operator (`\label{lem:MeanOpCtyBddLp}`)**: for
$1 \le q$, deterministic $P \succeq 0$, $\Gamma \succ 0$, $H$, $y$, $m'$, and random
$(m, Q)$ with $Q \succeq 0$ almost surely, bounds the $L^q$ error of
`kalmanMeanUpdate H Γ (m ω) (Q ω) y - kalmanMeanUpdate H Γ m' P y`. -/
theorem eLpNorm_kalmanMeanUpdate_sub_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {Pₘ : Measure Ω} (H : Matrix k d ℝ) {Γ : Matrix k k ℝ}
    {P : Matrix d d ℝ} (hP : P.PosSemidef) (hΓ : Γ.PosDef) (m' : d → ℝ) (y : k → ℝ)
    {m : Ω → d → ℝ} (hm_meas : AEStronglyMeasurable m Pₘ)
    {Q : Ω → Matrix d d ℝ} (hQ_meas : AEStronglyMeasurable Q Pₘ)
    (hQ_psd : ∀ᵐ ω ∂Pₘ, (Q ω).PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ vecL2Norm (kalmanMeanUpdate H Γ (m ω) (Q ω) y -
        kalmanMeanUpdate H Γ m' P y)) (ENNReal.ofReal q) Pₘ ≤
      eLpNorm (fun ω ↦ vecL2Norm (m ω - m')) (ENNReal.ofReal q) Pₘ +
        ENNReal.ofReal (‖H‖ ^ 2 * ‖Γ⁻¹‖) *
          eLpNorm (fun ω ↦ ‖Q ω‖) (ENNReal.ofReal (2 * q)) Pₘ *
          eLpNorm (fun ω ↦ vecL2Norm (m ω - m')) (ENNReal.ofReal (2 * q)) Pₘ +
        ENNReal.ofReal (‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖) *
            vecL2Norm (y - H.mulVec m')) *
          eLpNorm (fun ω ↦ ‖Q ω - P‖) (ENNReal.ofReal q) Pₘ := by
  have hp : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hnorm_toLp : Continuous (fun v : d → ℝ ↦ ‖WithLp.toLp 2 v‖) :=
    continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have hf1_aes : AEStronglyMeasurable (fun ω ↦ vecL2Norm (m ω - m')) Pₘ := by
    simp_rw [vecL2Norm_def]
    exact (hnorm_toLp.measurable.comp_aemeasurable
      (hm_meas.sub aestronglyMeasurable_const).aemeasurable).aestronglyMeasurable
  have hQnorm_aes : AEStronglyMeasurable (fun ω ↦ ‖Q ω‖) Pₘ := hQ_meas.norm
  have hQP_aes : AEStronglyMeasurable (fun ω ↦ ‖Q ω - P‖) Pₘ :=
    (hQ_meas.sub aestronglyMeasurable_const).norm
  have hupd_meas : Measurable (fun p : (d → ℝ) × Matrix d d ℝ ↦
      vecL2Norm (kalmanMeanUpdate H Γ p.1 p.2 y - kalmanMeanUpdate H Γ m' P y)) := by
    have hcont : Continuous (fun q : (d → ℝ) × Matrix d k ℝ ↦
        q.1 + q.2.mulVec (y - H.mulVec q.1) - kalmanMeanUpdate H Γ m' P y) :=
      (continuous_fst.add (continuous_snd.matrix_mulVec
        (continuous_const.sub (continuous_const.matrix_mulVec continuous_fst)))).sub
        continuous_const
    have hcomp : (fun p : (d → ℝ) × Matrix d d ℝ ↦
          vecL2Norm (kalmanMeanUpdate H Γ p.1 p.2 y - kalmanMeanUpdate H Γ m' P y)) =
        (fun q : (d → ℝ) × Matrix d k ℝ ↦
          ‖WithLp.toLp 2 (q.1 + q.2.mulVec (y - H.mulVec q.1) -
            kalmanMeanUpdate H Γ m' P y)‖) ∘
          (fun p ↦ (p.1, kalmanGain H Γ p.2)) := by
      funext p; simp [kalmanMeanUpdate_def, vecL2Norm_def]
    rw [hcomp]
    exact (hnorm_toLp.comp hcont).measurable.comp
      (measurable_fst.prodMk ((measurable_kalmanGain H Γ).comp measurable_snd))
  have hupd_aes : AEStronglyMeasurable (fun ω ↦
      vecL2Norm (kalmanMeanUpdate H Γ (m ω) (Q ω) y -
        kalmanMeanUpdate H Γ m' P y)) Pₘ :=
    (hupd_meas.comp_aemeasurable
      (hm_meas.aemeasurable.prodMk hQ_meas.aemeasurable)).aestronglyMeasurable
  set c₁ : ℝ := ‖H‖ ^ 2 * ‖Γ⁻¹‖
  set c₂ : ℝ := ‖H‖ * ‖Γ⁻¹‖ * (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖) * vecL2Norm (y - H.mulVec m')
  have hc₁ : 0 ≤ c₁ := by positivity
  have hres_nn : 0 ≤ vecL2Norm (y - H.mulVec m') := vecL2Norm_nonneg _
  have hc₂ : 0 ≤ c₂ := by positivity
  have hmono : ∀ᵐ ω ∂Pₘ,
      ‖vecL2Norm (kalmanMeanUpdate H Γ (m ω) (Q ω) y - kalmanMeanUpdate H Γ m' P y)‖ ≤
        vecL2Norm (m ω - m') + c₁ * (‖Q ω‖ * vecL2Norm (m ω - m')) + c₂ * ‖Q ω - P‖ := by
    filter_upwards [hQ_psd] with ω hQω
    rw [Real.norm_of_nonneg (vecL2Norm_nonneg _)]
    exact (kalmanMeanUpdate_sub_vecL2Norm_le H hP hQω hΓ (m ω) m' y).trans_eq (by
      dsimp [c₁, c₂]; ring)
  have hcs := eLpNorm_mul_le_eLpNorm_two_mul_eLpNorm_two hq hQnorm_aes hf1_aes
  refine (eLpNorm_mono_real_ae hupd_aes hmono).trans ?_
  refine (eLpNorm_add_le hp).trans (add_le_add
    ((eLpNorm_add_le hp).trans (add_le_add le_rfl ?_)) ?_)
  · rw [eLpNorm_const_mul_nonneg hc₁, mul_assoc]; gcongr
  · rw [eLpNorm_const_mul_nonneg hc₂]

/-- **$L^q$ continuity of the Kalman covariance-update operator (`\label{lem:CovarOpCtyBddLp}`)**:
for $1 \le q$, deterministic $P \succeq 0$, $\Gamma \succ 0$, $H$, and random $Q \succeq 0$
almost surely, bounds `eLpNorm (fun ω ↦ ‖kalmanCovUpdate H Γ (Q ω) - kalmanCovUpdate H Γ P‖)`. -/
theorem eLpNorm_kalmanCovUpdate_sub_le {Ω d k : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]
    {Pₘ : Measure Ω} (H : Matrix k d ℝ) {Γ : Matrix k k ℝ}
    {P : Matrix d d ℝ} (hP : P.PosSemidef) (hΓ : Γ.PosDef)
    {Q : Ω → Matrix d d ℝ} (hQ_meas : AEStronglyMeasurable Q Pₘ)
    (hQ_psd : ∀ᵐ ω ∂Pₘ, (Q ω).PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ ‖kalmanCovUpdate H Γ (Q ω) - kalmanCovUpdate H Γ P‖)
        (ENNReal.ofReal q) Pₘ ≤
      ENNReal.ofReal (1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖) *
          eLpNorm (fun ω ↦ ‖Q ω - P‖) (ENNReal.ofReal q) Pₘ +
        ENNReal.ofReal (‖H‖ ^ 2 * ‖Γ⁻¹‖ + ‖H‖ ^ 4 * ‖Γ⁻¹‖ ^ 2 * ‖P‖) *
          eLpNorm (fun ω ↦ ‖Q ω‖) (ENNReal.ofReal (2 * q)) Pₘ *
          eLpNorm (fun ω ↦ ‖Q ω - P‖) (ENNReal.ofReal (2 * q)) Pₘ := by
  have hp : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hQnorm_aes : AEStronglyMeasurable (fun ω ↦ ‖Q ω‖) Pₘ := hQ_meas.norm
  have hQP_aes : AEStronglyMeasurable (fun ω ↦ ‖Q ω - P‖) Pₘ :=
    (hQ_meas.sub aestronglyMeasurable_const).norm
  have hcov_meas : Measurable (fun C : Matrix d d ℝ ↦
      ‖kalmanCovUpdate H Γ C - kalmanCovUpdate H Γ P‖) := by
    have hcont : Continuous (fun q : Matrix d k ℝ × Matrix d d ℝ ↦
        ‖(1 - q.1 * H) * q.2 - kalmanCovUpdate H Γ P‖) :=
      ((continuous_const.sub (continuous_fst.matrix_mul continuous_const)).matrix_mul
        continuous_snd |>.sub continuous_const).norm
    have hcomp : (fun C : Matrix d d ℝ ↦ ‖kalmanCovUpdate H Γ C - kalmanCovUpdate H Γ P‖) =
        (fun q : Matrix d k ℝ × Matrix d d ℝ ↦
          ‖(1 - q.1 * H) * q.2 - kalmanCovUpdate H Γ P‖) ∘
          (fun C ↦ (kalmanGain H Γ C, C)) := by
      funext C; simp [kalmanCovUpdate_def]
    rw [hcomp]
    exact hcont.measurable.comp ((measurable_kalmanGain H Γ).prodMk measurable_id)
  have hcov_aes : AEStronglyMeasurable (fun ω ↦
      ‖kalmanCovUpdate H Γ (Q ω) - kalmanCovUpdate H Γ P‖) Pₘ :=
    (hcov_meas.comp_aemeasurable hQ_meas.aemeasurable).aestronglyMeasurable
  set c₁ : ℝ := 1 + ‖H‖ ^ 2 * ‖Γ⁻¹‖ * ‖P‖
  set c₂ : ℝ := ‖H‖ ^ 2 * ‖Γ⁻¹‖ + ‖H‖ ^ 4 * ‖Γ⁻¹‖ ^ 2 * ‖P‖
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hmono : ∀ᵐ ω ∂Pₘ,
      ‖‖kalmanCovUpdate H Γ (Q ω) - kalmanCovUpdate H Γ P‖‖ ≤
        c₁ * ‖Q ω - P‖ + c₂ * (‖Q ω‖ * ‖Q ω - P‖) := by
    filter_upwards [hQ_psd] with ω hQω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (kalmanCovUpdate_sub_l2_opNorm_le H hP hQω hΓ).trans_eq (by dsimp [c₁, c₂]; ring)
  have hcs := eLpNorm_mul_le_eLpNorm_two_mul_eLpNorm_two hq hQnorm_aes hQP_aes
  refine (eLpNorm_mono_real_ae hcov_aes hmono).trans
    ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_))
  · rw [eLpNorm_const_mul_nonneg hc₁]
  · rw [eLpNorm_const_mul_nonneg hc₂, mul_assoc]; gcongr

end KalmanLpContinuity

/-! ### 3. Gaussian Euclidean Norm Concentration (`\label{thm:SubGaussianConcentration}`) -/

section GaussianNormConcentration

private lemma hasLaw_sub_mean_multivariateGaussian {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {X : Ω → d → ℝ} {μ : d → ℝ} {S : Matrix d d ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian (WithLp.toLp 2 μ) S) P)
    (hS : S.PosSemidef) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (X ω - μ)) (multivariateGaussian 0 S) P := by
  let f : EuclideanSpace ℝ d → EuclideanSpace ℝ d := fun z ↦ -WithLp.toLp 2 μ + (1 : ℝ) • z
  have hf_meas : Measurable f := by fun_prop
  have hcomp : (fun ω ↦ WithLp.toLp 2 (X ω - μ)) = f ∘ (fun ω ↦ WithLp.toLp 2 (X ω)) := by
    ext ω i; simp [f, sub_eq_add_neg, add_comm]
  refine ⟨hcomp ▸ hf_meas.comp_aemeasurable hX.aemeasurable, ?_⟩
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hX.aemeasurable,
    hX.map_eq, TauCeti.Probability.map_add_smul_multivariateGaussian (WithLp.toLp 2 μ) hS]
  simp

/-- **Gaussian Euclidean norm concentration (`\label{thm:SubGaussianConcentration}`,
trace form)**: for $X \sim \mathcal{N}(\mu, S)$ with $S \succeq 0$ and any $t \ge 0$,
$\mathbb{P}(|X - \mu|_2 > \sqrt{\mathrm{Tr}(S)} + \sqrt{2 \|S\|_{\mathrm{op}} t}) \le e^{-t}$. -/
theorem measureReal_vecL2Norm_sub_gt_sqrt_trace_le {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {X : Ω → d → ℝ} {μ : d → ℝ}
    {S : Matrix d d ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian (WithLp.toLp 2 μ) S) P)
    (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | Real.sqrt S.trace + Real.sqrt (2 * ‖S‖ * t) < vecL2Norm (X ω - μ)} ≤
      Real.exp (-t) := by
  have hY := hasLaw_sub_mean_multivariateGaussian hX hS
  set r : ℝ := Real.sqrt S.trace + Real.sqrt (2 * ‖S‖ * t)
  set M : Matrix d d ℝ := CFC.sqrt S
  have hmeas_set : MeasurableSet {x : EuclideanSpace ℝ d | r < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hmap_eq : P.real {ω | r < vecL2Norm (X ω - μ)} =
      (stdGaussian (EuclideanSpace ℝ d)).real {z | r < ‖M.toEuclideanLin z‖} := by
    have h1 : P.real {ω | r < vecL2Norm (X ω - μ)} =
        (multivariateGaussian 0 S).real {x | r < ‖x‖} := by
      simpa [vecL2Norm_def] using hY.measureReal_eq (p := fun x : EuclideanSpace ℝ d ↦ r < ‖x‖)
        hmeas_set
    rw [h1, TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
      map_measureReal_apply (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable
        hmeas_set]
    rfl
  have hM_psd : M.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hM_symm : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM_psd.isHermitian.eq
  have hMM : Mᵀ * M = S := by rw [hM_symm]; exact CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hM_norm : ‖M‖ ^ 2 = ‖S‖ := by
    rw [← hMM, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  have hr_sq :
      (Mᵀ * M).trace + 2 * Real.sqrt ((Mᵀ * M * (Mᵀ * M)).trace * t) + 2 * ‖M‖ ^ 2 * t ≤
        r ^ 2 := by
    rw [hMM, hM_norm]
    have htr_le : (S * S).trace * t ≤ S.trace * (2 * ‖S‖ * t) := by
      have h1 : (S * S).trace ≤ 2 * (‖S‖ * S.trace) :=
        hS.trace_sq_le_l2_opNorm_mul_trace.trans (by
          linarith [mul_nonneg (norm_nonneg S) hS.trace_nonneg])
      exact (mul_le_mul_of_nonneg_right h1 ht).trans_eq (by ring)
    have hrt : Real.sqrt ((S * S).trace * t) ≤ Real.sqrt (S.trace * (2 * ‖S‖ * t)) :=
      Real.sqrt_le_sqrt htr_le
    calc S.trace + 2 * Real.sqrt ((S * S).trace * t) + 2 * ‖S‖ * t
        ≤ S.trace + 2 * Real.sqrt (S.trace * (2 * ‖S‖ * t)) + 2 * ‖S‖ * t := by linarith
      _ = r ^ 2 := by
          dsimp [r]; rw [Real.sqrt_mul hS.trace_nonneg]; ring_nf
          rw [Real.sq_sqrt hS.trace_nonneg, Real.sq_sqrt (by positivity)]; ring
  have hsub : {z : EuclideanSpace ℝ d | r < ‖M.toEuclideanLin z‖} ⊆
      {z | (Mᵀ * M).trace + 2 * Real.sqrt ((Mᵀ * M * (Mᵀ * M)).trace * t) + 2 * ‖M‖ ^ 2 * t <
        ‖M.toEuclideanLin z‖ ^ 2} := fun z hz ↦
    hr_sq.trans_lt (sq_lt_sq.mpr (by
      rwa [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
        abs_of_nonneg (norm_nonneg _)]))
  rw [hmap_eq]
  exact (measureReal_mono hsub).trans ((HasLaw.id
    (μ := stdGaussian (EuclideanSpace ℝ d))).measureReal_norm_sq_toEuclideanLin_gt_stdGaussian_le
    M ht)

/-- **Gaussian Euclidean norm concentration (`\label{thm:SubGaussianConcentration}`, effective
dimension form)**: for $X \sim \mathcal{N}(\mu, S)$ with $S \succeq 0$ and any $t \ge 0$,
$\mathbb{P}(|X - \mu|_2 > (1 + \sqrt{2})\sqrt{\|S\|_{\mathrm{op}}(r_2(S) \lor t)}) \le e^{-t}$. -/
theorem measureReal_vecL2Norm_sub_gt_effectiveDim_le {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {X : Ω → d → ℝ} {μ : d → ℝ}
    {S : Matrix d d ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian (WithLp.toLp 2 μ) S) P)
    (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (1 + Real.sqrt 2) * Real.sqrt (‖S‖ * max (effectiveDim S) t) <
        vecL2Norm (X ω - μ)} ≤ Real.exp (-t) := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmaj : Real.sqrt S.trace + Real.sqrt (2 * ‖S‖ * t) ≤
      (1 + Real.sqrt 2) * Real.sqrt (‖S‖ * max (effectiveDim S) t) := by
    have h1 : Real.sqrt S.trace ≤ Real.sqrt (‖S‖ * max (effectiveDim S) t) := by
      rw [trace_eq_l2_opNorm_mul_effectiveDim hS]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg S))
    have h2 : Real.sqrt (2 * ‖S‖ * t) ≤
        Real.sqrt 2 * Real.sqrt (‖S‖ * max (effectiveDim S) t) := by
      rw [show 2 * ‖S‖ * t = 2 * (‖S‖ * t) by ring, Real.sqrt_mul zero_le_two]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg S)))
        (Real.sqrt_nonneg 2)
    linarith
  exact (measureReal_mono fun _ hω ↦ hmaj.trans_lt hω).trans
    (measureReal_vecL2Norm_sub_gt_sqrt_trace_le hX hS ht)

end GaussianNormConcentration

/-! ### 4. Product Gaussian Coupling and Sample Mean $L^q$ Bound -/

section SampleMeanLq

private lemma pi_gaussianReal_prod_map_block_linear (N : ℕ) {d : Type*} [Fintype d]
    [DecidableEq d] {S : Matrix d d ℝ} (hS : S.PosSemidef) :
    (stdGaussian (EuclideanSpace ℝ (Fin N × d))).map
        (fun (g : EuclideanSpace ℝ (Fin N × d)) (n : Fin N) ↦
          (CFC.sqrt S).toEuclideanLin (WithLp.toLp 2 (fun i ↦ g (n, i)))) =
      Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 S := by
  let ν : Measure (Fin N × d → ℝ) := Measure.pi fun _ : Fin N × d ↦ gaussianReal 0 1
  let ψ : (Fin N × d → ℝ) → (Fin N → d → ℝ) := fun ξ n i ↦ ξ (n, i)
  let ψInv : (Fin N → d → ℝ) → (Fin N × d → ℝ) := fun y p ↦ y p.1 p.2
  have hψ : Measurable ψ := by fun_prop
  have hψInv : Measurable ψInv := by fun_prop
  let ν₂ : Measure (Fin N → d → ℝ) :=
    Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : d ↦ gaussianReal 0 1
  have hmapInv : ν₂.map ψInv = ν := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply hψInv (MeasurableSet.univ_pi ht)]
    have hpre : ψInv ⁻¹' (Set.univ.pi t) =
        Set.univ.pi (fun n : Fin N ↦ Set.univ.pi (fun i : d ↦ t (n, i))) := by
      ext y; simp [ψInv, Prod.forall]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin N × d ↦ gaussianReal 0 1 (t p))).symm
  have hcurry : ν.map ψ = ν₂ := by
    have hid : ψ ∘ ψInv = id := rfl
    rw [← hmapInv, Measure.map_map hψ hψInv, hid, Measure.map_id]
  let L : Matrix d d ℝ := CFC.sqrt S
  let Φ₁ : (d → ℝ) → EuclideanSpace ℝ d := fun x ↦ L.toEuclideanLin (WithLp.toLp 2 x)
  have hΦ₁ : Measurable Φ₁ := by fun_prop
  have hsingle : (Measure.pi fun _ : d ↦ gaussianReal 0 1).map Φ₁ = multivariateGaussian 0 S := by
    have hcomp : Φ₁ = L.toEuclideanLin ∘ WithLp.toLp 2 := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
    have h1 := (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ d)).symm
    simp only [PiLp.zero_apply] at h1
    rw [h1]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ d) Matrix.PosSemidef.one L (0 : EuclideanSpace ℝ d)
    simp only [map_zero, add_zero, Matrix.mul_one] at haff
    dsimp only [L] at haff
    rw [hS.sqrt_mul_transpose_sqrt] at haff
    exact haff
  have hpi : ν.map (fun ξ : Fin N × d → ℝ ↦ fun n ↦ Φ₁ (fun i ↦ ξ (n, i))) =
      Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 S := by
    have hcomp : (fun ξ : Fin N × d → ℝ ↦ fun n ↦ Φ₁ (fun i ↦ ξ (n, i))) =
        (fun y n ↦ Φ₁ (y n)) ∘ ψ := rfl
    have hm : Measurable (fun y : Fin N → d → ℝ ↦ fun n ↦ Φ₁ (y n)) :=
      Measurable.of_eval fun n ↦ hΦ₁.comp (measurable_pi_apply n)
    rw [hcomp, ← Measure.map_map hm hψ, hcurry, Measure.pi_map_pi (fun _ ↦ hΦ₁.aemeasurable)]
    simp only [hsingle]
  rw [← map_pi_eq_stdGaussian (ι := Fin N × d), Measure.map_map (by fun_prop) (by fun_prop)]
  exact hpi

/-- **Exact law of the sample mean minus the true mean**: for i.i.d. $X_1, \dots, X_N \sim
\mathcal{N}(\mu, S)$ ($N \ge 1$, $S \succeq 0$), $\bar{X} - \mu \sim \mathcal{N}(0, N^{-1} S)$. -/
theorem hasLaw_sampleMean_sub_multivariateGaussian {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {X : Fin N → Ω → d → ℝ} {μ : d → ℝ} {S : Matrix d d ℝ}
    (hindep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (X n ω)) P)
    (hX : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (X n ω))
      (multivariateGaussian (WithLp.toLp 2 μ) S) P)
    (hS : S.PosSemidef) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (sampleMean (fun n ↦ X n ω) - μ))
      (multivariateGaussian 0 ((N : ℝ)⁻¹ • S)) P := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let Y : Fin N → Ω → EuclideanSpace ℝ d := fun n ω ↦ WithLp.toLp 2 (X n ω - μ)
  have hY_indep : iIndepFun Y P := by
    have hcomp : Y = fun n ω ↦ WithLp.toLp 2 (X n ω) - WithLp.toLp 2 μ := by
      ext n ω i; simp [Y]
    rw [hcomp]
    exact hindep.comp (fun _ z ↦ z - WithLp.toLp 2 μ) (fun _ ↦ by fun_prop)
  have hY_law : ∀ n, HasLaw (Y n) (multivariateGaussian 0 S) P :=
    fun n ↦ hasLaw_sub_mean_multivariateGaussian (hX n) hS
  have hP_map : P.map (fun ω n ↦ Y n ω) =
      Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 S := by
    rw [hY_indep.map_fun_eq_pi_map fun n ↦ (hY_law n).aemeasurable]
    simp_rw [(hY_law _).map_eq]
  let Ψ : (Fin N → EuclideanSpace ℝ d) → EuclideanSpace ℝ d :=
    fun y ↦ (N : ℝ)⁻¹ • ∑ n : Fin N, y n
  have hΨ_meas : Measurable Ψ := by fun_prop
  have hY_aem : AEMeasurable (fun ω n ↦ Y n ω) P :=
    AEMeasurable.of_eval fun n ↦ (hY_law n).aemeasurable
  have hcomp_Y : (fun ω ↦ WithLp.toLp 2 (sampleMean (fun n ↦ X n ω) - μ)) =
      Ψ ∘ (fun ω n ↦ Y n ω) := by
    ext ω i
    simp only [Ψ, Function.comp_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply, Y, Pi.sub_apply, sampleMean_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  refine ⟨hcomp_Y ▸ hΨ_meas.comp_aemeasurable hY_aem, ?_⟩
  let M : Matrix d d ℝ := CFC.sqrt S
  let Φ : EuclideanSpace ℝ (Fin N × d) → (Fin N → EuclideanSpace ℝ d) :=
    fun g n ↦ M.toEuclideanLin (WithLp.toLp 2 (fun i ↦ g (n, i)))
  have hΦ_meas : Measurable Φ := by fun_prop
  let K : Matrix d (Fin N × d) ℝ := Matrix.of fun i p ↦ (N : ℝ)⁻¹ * M i p.2
  have hΨΦ : Ψ ∘ Φ = fun g ↦ K.toEuclideanLin g + (0 : EuclideanSpace ℝ d) := by
    ext g i
    simp only [Ψ, Φ, Function.comp_apply, add_zero, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.toLp_apply, K, Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hKKT : K * (1 : Matrix (Fin N × d) (Fin N × d) ℝ) * Kᵀ = (N : ℝ)⁻¹ • S := by
    rw [Matrix.mul_one]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, K, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul]
    have hinner : ∑ k : d, ((N : ℝ)⁻¹ * M i k) * ((N : ℝ)⁻¹ * M j k) =
        (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * S i j := by
      rw [← show (M * Mᵀ) i j = S i j by rw [hS.sqrt_mul_transpose_sqrt], Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin N × d)) = multivariateGaussian 0 1 := by
    have h1 := (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin N × d))).symm
    simp only [PiLp.zero_apply] at h1
    rw [← h1, map_pi_eq_stdGaussian]
  rw [hcomp_Y, ← AEMeasurable.map_map_of_aemeasurable hΨ_meas.aemeasurable hY_aem, hP_map,
    ← pi_gaussianReal_prod_map_block_linear N hS, Measure.map_map hΨ_meas hΦ_meas, hΨΦ, hstd,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one K 0,
    map_zero, add_zero, hKKT]

/-- Explicit dimensionless constant `(3 / 2) * (1 + 2 * √q)` for the Gaussian sample-mean $L^q$
bound (`\label{lem:GaussianTraceLqBound}`). -/
noncomputable def gaussianMeanLqConst (q : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (1 + 2 * Real.sqrt q)

lemma gaussianMeanLqConst_def (q : ℝ) :
    gaussianMeanLqConst q = (3 / 2 : ℝ) * (1 + 2 * Real.sqrt q) := by rfl

lemma gaussianMeanLqConst_pos (q : ℝ) : 0 < gaussianMeanLqConst q := by
  rw [gaussianMeanLqConst_def]
  have _ := Real.sqrt_nonneg q
  positivity

/-- **Gaussian sample-mean $L^q$ bound (`\label{lem:GaussianTraceLqBound}`, trace form)**: for
i.i.d. $X_1, \dots, X_N \sim \mathcal{N}(\mu, S)$ ($N \ge 1$, $S \succeq 0$) and $q \ge 1$,
$\|\,|\bar{X} - \mu|_2\,\|_q \le \frac{3}{2}(1 + 2\sqrt{q})\sqrt{\mathrm{Tr}(S)/N}$. -/
theorem eLpNorm_sampleMean_sub_le {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {X : Fin N → Ω → d → ℝ} {μ : d → ℝ} {S : Matrix d d ℝ}
    (hindep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (X n ω)) P)
    (hX : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (X n ω))
      (multivariateGaussian (WithLp.toLp 2 μ) S) P)
    (hS : S.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ vecL2Norm (sampleMean (fun n ↦ X n ω) - μ)) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (gaussianMeanLqConst q * Real.sqrt (S.trace / N)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hlaw := hasLaw_sampleMean_sub_multivariateGaussian hN hindep hX hS
  have hZ_aes : AEStronglyMeasurable
      (fun ω ↦ vecL2Norm (sampleMean (fun n ↦ X n ω) - μ)) P := by
    simp_rw [vecL2Norm_def]
    exact (continuous_norm.measurable.comp_aemeasurable hlaw.aemeasurable).aestronglyMeasurable
  by_cases htr0 : S.trace = 0
  · have hS0 : S = 0 := norm_le_zero_iff.mp (hS.l2_opNorm_le_trace.trans_eq htr0)
    have hae : ∀ᵐ ω ∂P, WithLp.toLp 2 (sampleMean (fun n ↦ X n ω) - μ) = 0 := by
      have hmap := hlaw.map_eq
      rw [hS0, smul_zero, TauCeti.Probability.multivariateGaussian_zero_right] at hmap
      have hpre : {ω | WithLp.toLp 2 (sampleMean (fun n ↦ X n ω) - μ) ≠ 0} =
          (fun ω ↦ WithLp.toLp 2 (sampleMean (fun n ↦ X n ω) - μ)) ⁻¹'
            ({(0 : EuclideanSpace ℝ d)}ᶜ) := rfl
      exact ae_iff.mpr (by
        change P {ω | WithLp.toLp 2 (sampleMean (fun n ↦ X n ω) - μ) ≠ 0} = 0
        rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
          (measurableSet_singleton _).compl, hmap]
        simp)
    have hae_norm : ∀ᵐ ω ∂P, vecL2Norm (sampleMean (fun n ↦ X n ω) - μ) = 0 := by
      filter_upwards [hae] with ω hω
      simp [vecL2Norm_def, hω]
    have h0 : (fun _ : Ω ↦ (0 : ℝ)) = 0 := rfl
    rw [eLpNorm_congr_ae hae_norm, h0, eLpNorm_zero]
    exact bot_le
  · have htr_pos : 0 < S.trace := hS.trace_nonneg.lt_of_ne' htr0
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    set K : ℝ := (1 + 2 * Real.sqrt q) * Real.sqrt (S.trace / N)
    have hK_pos : 0 < K := by positivity
    have hSbar_psd : ((N : ℝ)⁻¹ • S).PosSemidef := hS.smul (inv_nonneg.mpr hNpos.le)
    have htail : ∀ u : ℝ, 1 ≤ u →
        P.real {ω | K * u < vecL2Norm (sampleMean (fun n ↦ X n ω) - μ)} ≤
          1 * Real.exp (-2 * q * u ^ 2) := by
      intro u hu
      have hq0 : 0 ≤ q := by linarith
      have hlaw0 : HasLaw (fun ω ↦ WithLp.toLp 2 (sampleMean (fun n ↦ X n ω) - μ))
          (multivariateGaussian (WithLp.toLp 2 (0 : d → ℝ)) ((N : ℝ)⁻¹ • S)) P := by
        simpa using hlaw
      have hconc := measureReal_vecL2Norm_sub_gt_sqrt_trace_le hlaw0 hSbar_psd
        (show 0 ≤ 2 * q * u ^ 2 by positivity)
      simp only [sub_zero] at hconc
      have htr_bar : ((N : ℝ)⁻¹ • S).trace = S.trace / N := by
        rw [Matrix.trace_smul, smul_eq_mul, inv_mul_eq_div]
      have hnorm_bar : ‖(N : ℝ)⁻¹ • S‖ ≤ S.trace / N := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hS.l2_opNorm_le_trace hNpos.le
      have hrad : Real.sqrt ((N : ℝ)⁻¹ • S).trace +
            Real.sqrt (2 * ‖(N : ℝ)⁻¹ • S‖ * (2 * q * u ^ 2)) ≤ K * u := by
        have h1 : Real.sqrt ((N : ℝ)⁻¹ • S).trace ≤ Real.sqrt (S.trace / N) * u :=
          htr_bar ▸ le_mul_of_one_le_right (Real.sqrt_nonneg _) hu
        have h2 : Real.sqrt (2 * ‖(N : ℝ)⁻¹ • S‖ * (2 * q * u ^ 2)) ≤
            2 * Real.sqrt q * Real.sqrt (S.trace / N) * u := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          calc 2 * ‖(N : ℝ)⁻¹ • S‖ * (2 * q * u ^ 2)
              ≤ 2 * (S.trace / N) * (2 * q * u ^ 2) := by gcongr
            _ = (2 * Real.sqrt q * Real.sqrt (S.trace / N) * u) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hq0,
                  Real.sq_sqrt (div_nonneg htr_pos.le hNpos.le)]; ring
        calc Real.sqrt ((N : ℝ)⁻¹ • S).trace +
              Real.sqrt (2 * ‖(N : ℝ)⁻¹ • S‖ * (2 * q * u ^ 2))
            ≤ Real.sqrt (S.trace / N) * u + 2 * Real.sqrt q * Real.sqrt (S.trace / N) * u :=
              add_le_add h1 h2
          _ = K * u := by dsimp [K]; ring
      refine (measureReal_mono fun _ hω ↦ hrad.trans_lt hω).trans (hconc.trans_eq ?_)
      rw [one_mul]; congr 1; ring
    have hint := integrable_rpow_of_subgaussian_tail hq hK_pos one_pos
      (fun ω ↦ vecL2Norm_nonneg _) hZ_aes.aemeasurable htail
    have heq_norm : (fun ω ↦ ‖vecL2Norm (sampleMean (fun n ↦ X n ω) - μ)‖ ^ q) =
        fun ω ↦ vecL2Norm (sampleMean (fun n ↦ X n ω) - μ) ^ q := by
      funext ω; rw [Real.norm_of_nonneg (vecL2Norm_nonneg _)]
    have hbd : (∫ ω, ‖vecL2Norm (sampleMean (fun n ↦ X n ω) - μ)‖ ^ q ∂P) ^ (1 / q) ≤
        gaussianMeanLqConst q * Real.sqrt (S.trace / N) := by
      rw [heq_norm]; refine hint.2.trans_eq ?_; dsimp [K, gaussianMeanLqConst]; ring
    exact eLpNorm_le_of_integral_rpow_le (by linarith) hZ_aes (heq_norm ▸ hint.1) hbd

/-- **Gaussian sample-mean $L^q$ bound (`\label{lem:GaussianTraceLqBound}`, effective-dimension
form)**. -/
theorem eLpNorm_sampleMean_sub_effectiveDim_le {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {X : Fin N → Ω → d → ℝ} {μ : d → ℝ} {S : Matrix d d ℝ}
    (hindep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (X n ω)) P)
    (hX : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (X n ω))
      (multivariateGaussian (WithLp.toLp 2 μ) S) P)
    (hS : S.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ vecL2Norm (sampleMean (fun n ↦ X n ω) - μ)) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (gaussianMeanLqConst q * Real.sqrt (‖S‖ * effectiveDim S / N)) := by
  simpa [trace_eq_l2_opNorm_mul_effectiveDim hS] using
    eLpNorm_sampleMean_sub_le hN hindep hX hS hq

end SampleMeanLq

/-! ### 5. Sample Covariance Trace Concentration (`\label{lem:TraceConcentration2}`) -/

section SampleCovTraceConcentration

private lemma sum_prod_ite_mul {N : ℕ} {d : Type*} [Fintype d] (n : Fin N) (c : ℝ)
    (f : Fin N → d → ℝ) :
    ∑ m : Fin N, ∑ j : d, (if n = m then c * f m j else 0) = c * ∑ j : d, f n j := by
  have hm (m : Fin N) :
      ∑ j : d, (if n = m then c * f m j else 0) = if n = m then c * ∑ j : d, f n j else 0 := by
    by_cases hnm : n = m <;> simp [hnm, Finset.mul_sum]
  simp [hm]

private noncomputable def blockDiagCov (N : ℕ) {d : Type*} (S : Matrix d d ℝ) :
    Matrix (Fin N × d) (Fin N × d) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then (N : ℝ)⁻¹ * S p.2 q.2 else 0

private lemma blockDiagCov_posSemidef (N : ℕ) (hN : 0 < N) {d : Type*} [Finite d]
    {S : Matrix d d ℝ} (hS : S.PosSemidef) : (blockDiagCov N S).PosSemidef := by
  let _ := Fintype.ofFinite d; classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial, blockDiagCov, Matrix.of_apply]
    by_cases hpq : p.1 = q.1
    · simp [hpq, show S q.2 p.2 = S p.2 q.2 from by simpa using hS.isHermitian.apply p.2 q.2]
    · simp [hpq, Ne.symm hpq]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, blockDiagCov, Matrix.of_apply,
      Fintype.sum_prod_type]
    have hterm (n : Fin N) :
        ∑ i : d, x (n, i) * ∑ m : Fin N, ∑ j : d,
            (if n = m then (N : ℝ)⁻¹ * S i j else 0) * x (m, j) =
          (N : ℝ)⁻¹ * ((fun i ↦ x (n, i)) ⬝ᵥ S.mulVec (fun i ↦ x (n, i))) := by
      simp_rw [ite_mul, zero_mul, mul_assoc, sum_prod_ite_mul]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    exact mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun n _ ↦ by
      simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 (fun i ↦ x (n, i)))

private lemma blockDiagCov_trace_sq_norm (N : ℕ) (hN : 0 < N) {d : Type*} [Fintype d]
    [DecidableEq d] {S : Matrix d d ℝ} (hS : S.PosSemidef) :
    (blockDiagCov N S).trace = S.trace ∧
      (blockDiagCov N S * blockDiagCov N S).trace ≤ S.trace ^ 2 / N ∧
      ‖blockDiagCov N S‖ ≤ S.trace / N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have htr : (blockDiagCov N S).trace = S.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, blockDiagCov, Matrix.of_apply, ↓reduceIte,
      Fintype.sum_prod_type, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  have hsq_tr : (blockDiagCov N S * blockDiagCov N S).trace ≤ S.trace ^ 2 / N := by
    have heq : (blockDiagCov N S * blockDiagCov N S).trace = (N : ℝ)⁻¹ * (S * S).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, blockDiagCov, Matrix.of_apply,
        Fintype.sum_prod_type]
      have hterm (n : Fin N) (i : d) :
          ∑ m : Fin N, ∑ k : d, (if n = m then (N : ℝ)⁻¹ * S i k else 0) *
              (if m = n then (N : ℝ)⁻¹ * S k i else 0) =
            (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ k : d, S i k * S k i := by
        have hm (m : Fin N) :
            ∑ k : d, (if n = m then (N : ℝ)⁻¹ * S i k else 0) *
                (if m = n then (N : ℝ)⁻¹ * S k i else 0) =
              if n = m then (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ k : d, S i k * S k i else 0 := by
          by_cases hnm : n = m
          · subst hnm; simp only [↓reduceIte, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          · simp [hnm]
        simp only [hm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
    rw [heq, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hS.trace_mul_self_le_trace_sq hNpos.le
  have hnorm : ‖blockDiagCov N S‖ ≤ S.trace / N := by
    have hS_op : ∀ v : EuclideanSpace ℝ d, ‖S.toEuclideanLin v‖ ≤ ‖S‖ * ‖v‖ := fun v ↦ by
      rw [Matrix.l2_opNorm_def]; exact S.toEuclideanLin.toContinuousLinearMap.le_opNorm v
    have hop : ‖blockDiagCov N S‖ ≤ (N : ℝ)⁻¹ * ‖S‖ := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      have hmul (n : Fin N) (i : d) : ((blockDiagCov N S).toEuclideanLin x) (n, i) =
          (N : ℝ)⁻¹ * (S.toEuclideanLin (WithLp.toLp 2 (fun j ↦ x (n, j)))) i := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          blockDiagCov, Matrix.of_apply, Fintype.sum_prod_type, PiLp.toLp_apply, ite_mul,
          zero_mul, mul_assoc, sum_prod_ite_mul, Finset.mul_sum]
      have hsq : ‖(blockDiagCov N S).toEuclideanLin x‖ ^ 2 ≤ ((N : ℝ)⁻¹ * ‖S‖ * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        have h1 : ∑ n : Fin N, ∑ i : d, ((blockDiagCov N S).toEuclideanLin x (n, i)) ^ 2 =
            ∑ n : Fin N, (N : ℝ)⁻¹ ^ 2 *
              ‖S.toEuclideanLin (WithLp.toLp 2 (fun j ↦ x (n, j)))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hmul n i, mul_pow]
        have h2 : ∑ n : Fin N, (N : ℝ)⁻¹ ^ 2 *
              ‖S.toEuclideanLin (WithLp.toLp 2 (fun j ↦ x (n, j)))‖ ^ 2 ≤
            ∑ n : Fin N, (N : ℝ)⁻¹ ^ 2 *
              (‖S‖ * ‖WithLp.toLp 2 (fun j ↦ x (n, j))‖) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hS_op _) 2) (sq_nonneg _)
        have h3 : ∑ n : Fin N, (N : ℝ)⁻¹ ^ 2 *
              (‖S‖ * ‖WithLp.toLp 2 (fun j ↦ x (n, j))‖) ^ 2 =
            ((N : ℝ)⁻¹ * ‖S‖ * ‖x‖) ^ 2 := by
          simp_rw [mul_pow, ← mul_assoc, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
          rw [← Fintype.sum_prod_type (f := fun p ↦ x.ofLp p ^ 2)]
        exact h1.trans_le (h2.trans_eq h3)
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
    exact hop.trans (by
      rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right hS.l2_opNorm_le_trace hNpos.le)
  exact ⟨htr, hsq_tr, hnorm⟩

private lemma trace_uncenteredSampleCov_sqrt_eq_inner (N : ℕ) {d : Type*} [Fintype d]
    [DecidableEq d] {S : Matrix d d ℝ} (hS : S.PosSemidef)
    (g : EuclideanSpace ℝ (Fin N × d)) :
    (uncenteredSampleCov (fun n i ↦
        ((CFC.sqrt S).toEuclideanLin (WithLp.toLp 2 (fun j ↦ g (n, j)))) i)).trace =
      ⟪g, (blockDiagCov N S).toEuclideanLin g⟫ := by
  let M : Matrix d d ℝ := CFC.sqrt S
  have hM_symm : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hMM : Mᵀ * M = S := by rw [hM_symm]; exact CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hblock (n : Fin N) :
      ∑ i : d, (M.mulVec (fun j ↦ g (n, j)) i) ^ 2 =
        (fun j ↦ g (n, j)) ⬝ᵥ S.mulVec (fun j ↦ g (n, j)) := by
    let z : d → ℝ := fun j ↦ g (n, j)
    calc ∑ i : d, (M.mulVec z i) ^ 2
        = M.mulVec z ⬝ᵥ M.mulVec z := by simp only [dotProduct, sq]
      _ = Mᵀ.mulVec (M.mulVec z) ⬝ᵥ z := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = S.mulVec z ⬝ᵥ z := by rw [Matrix.mulVec_mulVec, hMM]
      _ = z ⬝ᵥ S.mulVec z := dotProduct_comm _ _
  have h1 : (uncenteredSampleCov (fun n i ↦
        (M.toEuclideanLin (WithLp.toLp 2 (fun j ↦ g (n, j)))) i)).trace =
      (N : ℝ)⁻¹ * ∑ n : Fin N, (fun j ↦ g (n, j)) ⬝ᵥ S.mulVec (fun j ↦ g (n, j)) := by
    simp only [Matrix.trace, Matrix.diag_apply, uncenteredSampleCov_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply, ← Finset.mul_sum]
    have hsq : ∀ i : d, ∑ n : Fin N,
        M.mulVec (fun j ↦ g (n, j)) i * M.mulVec (fun j ↦ g (n, j)) i =
        ∑ n : Fin N, (M.mulVec (fun j ↦ g (n, j)) i) ^ 2 := fun i ↦
      Finset.sum_congr rfl fun n _ ↦ (sq _).symm
    simp_rw [hsq]; rw [Finset.sum_comm]
    exact congr_arg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun n _ ↦ hblock n)
  have h2 : ⟪g, (blockDiagCov N S).toEuclideanLin g⟫ =
      (N : ℝ)⁻¹ * ∑ n : Fin N, (fun j ↦ g (n, j)) ⬝ᵥ S.mulVec (fun j ↦ g (n, j)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, blockDiagCov,
      Matrix.of_apply, Finset.mul_sum]
    have hinner_eq (n : Fin N) (j : d) :
        (∑ m : Fin N, ∑ k : d, (if n = m then (N : ℝ)⁻¹ * S j k else 0) * g (m, k)) * g (n, j) =
          (N : ℝ)⁻¹ * ∑ k : d, g (n, j) * (S j k * g (n, k)) := by
      simp_rw [Finset.sum_mul, ite_mul, zero_mul, mul_assoc, sum_prod_ite_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hinner_eq, ← Finset.mul_sum]
  exact h1.trans h2.symm

/-- **Sample-covariance trace concentration (`\label{lem:TraceConcentration2}`, tail bound)**:
for i.i.d. $X_1, \dots, X_N \sim \mathcal{N}(0, S)$ ($N \ge 1$, $S \succeq 0$) and $\delta \ge 0$,
$\mathbb{P}(|\mathrm{Tr}(\widehat{\Sigma}) - \mathrm{Tr}(S)| > 4 \mathrm{Tr}(S)
\max(\sqrt{\delta/N}, \delta/N)) \le 2 e^{-\delta}$. -/
theorem measureReal_abs_trace_uncenteredSampleCov_sub_gt_le {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {X : Fin N → Ω → d → ℝ} {S : Matrix d d ℝ}
    (hindep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (X n ω)) P)
    (hX : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (X n ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | 4 * S.trace * max (Real.sqrt (δ / N)) (δ / N) <
        |(uncenteredSampleCov (fun n ↦ X n ω)).trace - S.trace|} ≤
      2 * Real.exp (-δ) := by
  set r : ℝ := 4 * S.trace * max (Real.sqrt (δ / N)) (δ / N)
  have hP_map : P.map (fun ω n ↦ WithLp.toLp 2 (X n ω)) =
      Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 S := by
    rw [hindep.map_fun_eq_pi_map fun n ↦ (hX n).aemeasurable]; simp_rw [(hX _).map_eq]
  let Q : (Fin N → EuclideanSpace ℝ d) → ℝ :=
    fun y ↦ (uncenteredSampleCov (fun n i ↦ y n i)).trace
  have hQ_cont : Continuous Q := by
    simp only [Q, Matrix.trace, Matrix.diag_apply, uncenteredSampleCov_apply]; fun_prop
  have hmeas_set : MeasurableSet {y : Fin N → EuclideanSpace ℝ d | r < |Q y - S.trace|} :=
    measurableSet_lt measurable_const (hQ_cont.sub continuous_const).abs.measurable
  let Φ : EuclideanSpace ℝ (Fin N × d) → (Fin N → EuclideanSpace ℝ d) :=
    fun g n ↦ (CFC.sqrt S).toEuclideanLin (WithLp.toLp 2 (fun i ↦ g (n, i)))
  have hΦ_meas : Measurable Φ := by fun_prop
  have hX_aem : AEMeasurable (fun ω n ↦ WithLp.toLp 2 (X n ω)) P :=
    AEMeasurable.of_eval fun n ↦ (hX n).aemeasurable
  have hmap_eq : P.real {ω | r < |(uncenteredSampleCov (fun n ↦ X n ω)).trace - S.trace|} =
      (stdGaussian (EuclideanSpace ℝ (Fin N × d))).real {g | r < |Q (Φ g) - S.trace|} := by
    have hpre1 : {ω | r < |(uncenteredSampleCov (fun n ↦ X n ω)).trace - S.trace|} =
        (fun ω n ↦ WithLp.toLp 2 (X n ω)) ⁻¹' {y | r < |Q y - S.trace|} := rfl
    rw [hpre1, ← map_measureReal_apply_of_aemeasurable hX_aem hmeas_set, hP_map,
      ← pi_gaussianReal_prod_map_block_linear N hS, map_measureReal_apply hΦ_meas hmeas_set]
    rfl
  set Sblk := blockDiagCov N S
  have hSblk_psd : Sblk.PosSemidef := blockDiagCov_posSemidef N hN hS
  obtain ⟨hSblk_tr, hSblk_sq_tr, hSblk_norm⟩ := blockDiagCov_trace_sq_norm N hN hS
  have htr_sq : Real.sqrt ((Sblk * Sblk).trace * δ) ≤ S.trace * Real.sqrt (δ / N) := by
    calc Real.sqrt ((Sblk * Sblk).trace * δ)
        ≤ Real.sqrt (S.trace ^ 2 * (δ / N)) :=
          Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hSblk_sq_tr hδ).trans_eq (by ring))
      _ = S.trace * Real.sqrt (δ / N) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hS.trace_nonneg]
  have hmax1 : S.trace * Real.sqrt (δ / N) ≤ S.trace * max (Real.sqrt (δ / N)) (δ / N) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hS.trace_nonneg
  have hmax2 : ‖Sblk‖ * δ ≤ S.trace * max (Real.sqrt (δ / N)) (δ / N) :=
    ((mul_le_mul_of_nonneg_right hSblk_norm hδ).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hS.trace_nonneg)
  have hmax_nn : 0 ≤ S.trace * max (Real.sqrt (δ / N)) (δ / N) :=
    mul_nonneg hS.trace_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_left _ _))
  have hup_thr : Sblk.trace + 2 * Real.sqrt ((Sblk * Sblk).trace * δ) + 2 * ‖Sblk‖ * δ ≤
      S.trace + r := by rw [hSblk_tr]; dsimp [r]; linarith
  have hlo_thr : S.trace - r ≤ Sblk.trace - 2 * Real.sqrt ((Sblk * Sblk).trace * δ) := by
    rw [hSblk_tr]; dsimp [r]; linarith
  set γ := stdGaussian (EuclideanSpace ℝ (Fin N × d))
  have hsub_union : {g : EuclideanSpace ℝ (Fin N × d) | r < |Q (Φ g) - S.trace|} ⊆
      {g | Sblk.trace + 2 * Real.sqrt ((Sblk * Sblk).trace * δ) + 2 * ‖Sblk‖ * δ <
          ⟪g, Sblk.toEuclideanLin g⟫} ∪
        {g | ⟪g, Sblk.toEuclideanLin g⟫ <
          Sblk.trace - 2 * Real.sqrt ((Sblk * Sblk).trace * δ)} := by
    intro g hg
    change r < |(uncenteredSampleCov fun n i ↦
      ((CFC.sqrt S).toEuclideanLin (WithLp.toLp 2 fun j ↦ g (n, j))) i).trace - S.trace| at hg
    rw [trace_uncenteredSampleCov_sqrt_eq_inner N hS g] at hg
    rcases lt_abs.mp hg with hpos | hneg
    · exact Or.inl (hup_thr.trans_lt (by linarith))
    · exact Or.inr ((by linarith : ⟪g, Sblk.toEuclideanLin g⟫ < S.trace - r).trans_le hlo_thr)
  have hupper :=
    (HasLaw.id (μ := γ)).measureReal_inner_toEuclideanLin_gt_stdGaussian_le hSblk_psd hδ
  have hlower :=
    (HasLaw.id (μ := γ)).measureReal_inner_toEuclideanLin_lt_stdGaussian_le hSblk_psd hδ
  rw [hmap_eq]
  refine (measureReal_mono hsub_union).trans ((measureReal_union_le _ _).trans ?_)
  dsimp only [id_eq] at hupper hlower; linarith

/-- Explicit dimensionless constant `4 * subexpLqConst q 1` for the Gaussian sample-covariance
trace $L^q$ bound (`\label{lem:TraceConcentration2}`). -/
noncomputable def gaussianTraceLqConst (q : ℝ) : ℝ :=
  4 * subexpLqConst q 1

lemma gaussianTraceLqConst_def (q : ℝ) :
    gaussianTraceLqConst q = 4 * subexpLqConst q 1 := by rfl

lemma gaussianTraceLqConst_pos {q : ℝ} (hq : 0 < q) : 0 < gaussianTraceLqConst q := by
  rw [gaussianTraceLqConst_def]; exact mul_pos (by norm_num) (subexpLqConst_pos hq one_pos)

/-- **Sample-covariance trace $L^q$ bound (`\label{lem:TraceConcentration2}`)**: for i.i.d.
$X_1, \dots, X_N \sim \mathcal{N}(0, S)$ ($N \ge 1$, $S \succeq 0$) and $q \ge 1$,
$\|\,|\mathrm{Tr}(\widehat{\Sigma}) - \mathrm{Tr}(S)|\,\|_q \le
C_{\mathrm{tr}}(q) \mathrm{Tr}(S) / \sqrt{N}$. -/
theorem eLpNorm_abs_trace_uncenteredSampleCov_sub_le {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {X : Fin N → Ω → d → ℝ} {S : Matrix d d ℝ}
    (hindep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (X n ω)) P)
    (hX : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (X n ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ |(uncenteredSampleCov (fun n ↦ X n ω)).trace - S.trace|)
        (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (gaussianTraceLqConst q * (S.trace / Real.sqrt N)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set A : ℝ := 4 * S.trace / Real.sqrt N
  have hA_nn : 0 ≤ A := div_nonneg (mul_nonneg (by norm_num) hS.trace_nonneg) (Real.sqrt_nonneg _)
  have hZ_meas : AEMeasurable
      (fun ω ↦ |(uncenteredSampleCov (fun n ↦ X n ω)).trace - S.trace|) P := by
    have hQ : Continuous (fun y : Fin N → EuclideanSpace ℝ d ↦
        |(uncenteredSampleCov (fun n i ↦ y n i)).trace - S.trace|) := by
      refine Continuous.abs (Continuous.sub ?_ continuous_const)
      simp only [Matrix.trace, Matrix.diag_apply, uncenteredSampleCov_apply]; fun_prop
    exact hQ.measurable.comp_aemeasurable (AEMeasurable.of_eval fun n ↦ (hX n).aemeasurable)
  have htail : ∀ u : ℝ, 1 ≤ u →
      P.real {ω | A * u < |(uncenteredSampleCov (fun n ↦ X n ω)).trace - S.trace|} ≤
        2 * Real.exp (-1 * u) := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsqrtN_le : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hmax1 : Real.sqrt (u / N) ≤ u / Real.sqrt N := by
      rw [Real.sqrt_div hu0]
      exact div_le_div_of_nonneg_right
        (Real.sqrt_le_iff.mpr ⟨hu0, by nlinarith⟩) (Real.sqrt_nonneg _)
    have hmax2 : u / N ≤ u / Real.sqrt N :=
      div_le_div_of_nonneg_left hu0 (by linarith [Real.one_le_sqrt.mpr hN1]) hsqrtN_le
    have hmaj : 4 * S.trace * max (Real.sqrt (u / N)) (u / N) ≤ A * u :=
      (mul_le_mul_of_nonneg_left (max_le hmax1 hmax2)
        (mul_nonneg (by norm_num) hS.trace_nonneg)).trans_eq (by dsimp [A]; ring)
    simpa [neg_mul, one_mul] using (measureReal_mono fun _ hω ↦ hmaj.trans_lt hω).trans
      (measureReal_abs_trace_uncenteredSampleCov_sub_gt_le hN hindep hX hS hu0)
  refine (eLpNorm_le_of_subexponential_tail hq hA_nn one_pos
    (ae_of_all _ fun _ ↦ abs_nonneg _) hZ_meas htail).trans_eq ?_
  congr 1; dsimp [gaussianTraceLqConst, A]; ring

/-- **$L^q$ bound on the trace of the Bessel-corrected sample covariance**: for i.i.d.
$X_1, \dots, X_N \sim \mathcal{N}(\mu, S)$ ($N \ge 1$, $S \succeq 0$) and $q \ge 1$,
$\|\mathrm{Tr}(\widehat{S})\|_q \le (2 C_{\mathrm{tr}}(q) + 2) \mathrm{Tr}(S)$. -/
theorem eLpNorm_trace_sampleCov_le {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {X : Fin N → Ω → d → ℝ} {μ : d → ℝ} {S : Matrix d d ℝ}
    (hindep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (X n ω)) P)
    (hX : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (X n ω))
      (multivariateGaussian (WithLp.toLp 2 μ) S) P)
    (hS : S.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ (sampleCov (fun n ↦ X n ω)).trace) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((2 * gaussianTraceLqConst q + 2) * S.trace) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases (by omega : N = 1 ∨ 2 ≤ N) with rfl | hN2
  · have hzero : (fun ω ↦ (sampleCov (fun n ↦ X n ω)).trace) = 0 := by
      funext ω; simp [Matrix.trace, Matrix.diag_apply, sampleCov_apply]
    rw [hzero, eLpNorm_zero]; exact bot_le
  · let Y : Fin N → Ω → d → ℝ := fun n ω ↦ X n ω - μ
    have hY_indep : iIndepFun (fun n ω ↦ WithLp.toLp 2 (Y n ω)) P := by
      have hcomp : (fun n ω ↦ WithLp.toLp 2 (Y n ω)) =
          fun n ω ↦ WithLp.toLp 2 (X n ω) - WithLp.toLp 2 μ := by ext n ω i; simp [Y]
      rw [hcomp]; exact hindep.comp (fun _ z ↦ z - WithLp.toLp 2 μ) (fun _ ↦ by fun_prop)
    have hY_law : ∀ n, HasLaw (fun ω ↦ WithLp.toLp 2 (Y n ω)) (multivariateGaussian 0 S) P :=
      fun n ↦ hasLaw_sub_mean_multivariateGaussian (hX n) hS
    have htr_aes : AEStronglyMeasurable (fun ω ↦ (sampleCov (fun n ↦ X n ω)).trace) P := by
      have hC : Continuous (fun y : Fin N → EuclideanSpace ℝ d ↦
          (sampleCov (fun n i ↦ y n i)).trace) := by
        simp only [Matrix.trace, Matrix.diag_apply, sampleCov_apply, sampleMean_apply]; fun_prop
      exact (hC.measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun n ↦ (hX n).aemeasurable)).aestronglyMeasurable
    have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hN_le : (N : ℝ) / ((N : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hmono : ∀ᵐ ω ∂P, ‖(sampleCov (fun n ↦ X n ω)).trace‖ ≤
        2 * (|(uncenteredSampleCov (fun n ↦ Y n ω)).trace - S.trace| + S.trace) := by
      refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_of_nonneg (sampleCov_posSemidef _).trace_nonneg,
        sampleCov_eq_uncentered_sub hN2 (fun n ↦ X n ω) μ, Matrix.trace_smul,
        Matrix.trace_sub, smul_eq_mul]
      have hvec_nn : 0 ≤ (Matrix.vecMulVec (sampleMean (fun n ↦ X n ω) - μ)
          (sampleMean (fun n ↦ X n ω) - μ)).trace :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have hun_nn : 0 ≤ (uncenteredSampleCov (fun n ↦ Y n ω)).trace :=
        (uncenteredSampleCov_posSemidef _).trace_nonneg
      calc ((N : ℝ) / ((N : ℝ) - 1)) * ((uncenteredSampleCov (fun n ↦ Y n ω)).trace -
              (Matrix.vecMulVec (sampleMean (fun n ↦ X n ω) - μ)
                (sampleMean (fun n ↦ X n ω) - μ)).trace)
          ≤ ((N : ℝ) / ((N : ℝ) - 1)) * (uncenteredSampleCov (fun n ↦ Y n ω)).trace :=
            mul_le_mul_of_nonneg_left (sub_le_self _ hvec_nn)
              (div_nonneg (by linarith) (by linarith))
        _ ≤ 2 * (uncenteredSampleCov (fun n ↦ Y n ω)).trace :=
            mul_le_mul_of_nonneg_right hN_le hun_nn
        _ ≤ 2 * (|(uncenteredSampleCov (fun n ↦ Y n ω)).trace - S.trace| + S.trace) := by
            gcongr; linarith [le_abs_self ((uncenteredSampleCov (fun n ↦ Y n ω)).trace - S.trace)]
    have hq0 : 0 < q := by linarith
    have hp : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
    have h1 := eLpNorm_abs_trace_uncenteredSampleCov_sub_le hN hY_indep hY_law hS hq
    have hdiv_le : S.trace / Real.sqrt N ≤ S.trace :=
      div_le_self hS.trace_nonneg (Real.one_le_sqrt.mpr (by exact_mod_cast hN))
    have hc_pos : 0 < gaussianTraceLqConst q := gaussianTraceLqConst_pos hq0
    refine (eLpNorm_mono_real_ae htr_aes hmono).trans ?_
    rw [eLpNorm_const_mul_nonneg zero_le_two]
    have hadd :
        eLpNorm (fun ω ↦ |(uncenteredSampleCov (fun n ↦ Y n ω)).trace - S.trace| + S.trace)
            (ENNReal.ofReal q) P ≤
          eLpNorm (fun ω ↦ |(uncenteredSampleCov (fun n ↦ Y n ω)).trace - S.trace|)
              (ENNReal.ofReal q) P +
            eLpNorm (fun _ : Ω ↦ S.trace) (ENNReal.ofReal q) P :=
      eLpNorm_add_le hp
    calc ENNReal.ofReal 2 * eLpNorm (fun ω ↦
            |(uncenteredSampleCov (fun n ↦ Y n ω)).trace - S.trace| + S.trace)
            (ENNReal.ofReal q) P
        ≤ ENNReal.ofReal 2 * (eLpNorm (fun ω ↦
            |(uncenteredSampleCov (fun n ↦ Y n ω)).trace - S.trace|) (ENNReal.ofReal q) P +
            eLpNorm (fun _ : Ω ↦ S.trace) (ENNReal.ofReal q) P) := by gcongr
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (gaussianTraceLqConst q * (S.trace / Real.sqrt N)) +
            ENNReal.ofReal S.trace) := by
          rw [eLpNorm_const_of_isProbabilityMeasure S.trace hq0, abs_of_nonneg hS.trace_nonneg]
          gcongr
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (gaussianTraceLqConst q * S.trace) +
            ENNReal.ofReal S.trace) := by gcongr
      _ = ENNReal.ofReal ((2 * gaussianTraceLqConst q + 2) * S.trace) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hc_pos.le hS.trace_nonneg) hS.trace_nonneg,
            ← ENNReal.ofReal_mul zero_le_two]
          congr 1; ring

end SampleCovTraceConcentration

end Papers.arxiv_2308_08751
