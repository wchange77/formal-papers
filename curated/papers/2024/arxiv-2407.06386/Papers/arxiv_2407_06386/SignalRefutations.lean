module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Bernt Øksendal, Frank Proske,
   Olena Tymoshenko, "A Kalman filter for linear systems driven by time-space Brownian sheet",
   arXiv:2407.06386, https://arxiv.org/abs/2407.06386. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06386.InnovationSpan
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import Papers.arxiv_2407_06386.KernelSeparability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Standing Non-Vacuity and Case-2 Refutations for Sections 3 and 7.2

This module establishes standing-hypothesis non-vacuity together with counterexamples refuting
the flawed statements in Sections 3 and 7.2 of `arXiv:2407.06386`:

1. **Constant coefficients and non-vacuity (`section NonVacuity`)**: `constCoeff` and
   `exists_nondegenerate_filteringNoiseSystem_and_coeff` exhibiting a genuine filtering noise
   system with `Var[Y₀; P] = 1` and non-degenerate noise and coefficients.
2. **Refutation of `\eqref{2.10}` and `main.tex:454-456` (`section SemigroupRefutation`)**:
   `refute_signal_semigroup_2_10` and `refute_signal_semigroup_inner_454` for `Y₀ ~ N(0, 1)`,
   `F ≡ 1, C ≡ 0, G = D = 1, U₀ = 0`.
3. **Refutation of `\eqref{2.14a}` (`section SecondMomentRefutation`)**:
   `refute_secondMoment_pde_2_14a` at `(1, 1)` for `Y₀ ~ N(0, 1)`, `F ≡ 1, C ≡ 0, G = D = 1`,
   `U₀ = 0`.
4. **Refutation of §7.2 (`section BrownianSheetSection72Refutations`)**:
   `refute_brownianSheet_riccati_7_2` (both integral form and `(0, ∞)²`-differentiable PDE form)
   and `refute_brownianSheet_sde_7_2` for `Y₀ = 0, F = 0, C = D = G = 1, U₀ = 0`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace MeasureTheory

namespace Papers.arxiv_2407_06386

/-! ### 1. Constant filtering coefficients and standing-hypothesis non-vacuity -/

section NonVacuity

/-- Constant filtering coefficient record `(F, C, G, D, U₀)` with `D ≠ 0`. -/
def constCoeff (F C G D U₀ : ℝ) (hD : D ≠ 0) : FilteringCoeff where
  F := fun _ ↦ F
  C := fun _ ↦ C
  G := fun _ ↦ G
  D := fun _ ↦ D
  U₀ := U₀
  measurable_F := measurable_const
  measurable_C := measurable_const
  measurable_G := measurable_const
  measurable_D := measurable_const
  bounded_F := ⟨|F|, fun _ ↦ le_rfl⟩
  bounded_C := ⟨|C|, fun _ ↦ le_rfl⟩
  bounded_G := ⟨|G|, fun _ ↦ le_rfl⟩
  bounded_D := ⟨|D|, fun _ ↦ le_rfl⟩
  D_bounded_below := ⟨|D|, abs_pos.mpr hD, fun _ ↦ le_rfl⟩

theorem constCoeff_F (F C G D U₀ : ℝ) (hD : D ≠ 0) :
    (constCoeff F C G D U₀ hD).F = fun _ ↦ F := by rfl

@[simp]
theorem constCoeff_F_apply (F C G D U₀ : ℝ) (hD : D ≠ 0) (z : ℝ≥0 × ℝ≥0) :
    (constCoeff F C G D U₀ hD).F z = F := by rfl

theorem constCoeff_C (F C G D U₀ : ℝ) (hD : D ≠ 0) :
    (constCoeff F C G D U₀ hD).C = fun _ ↦ C := by rfl

@[simp]
theorem constCoeff_C_apply (F C G D U₀ : ℝ) (hD : D ≠ 0) (z : ℝ≥0 × ℝ≥0) :
    (constCoeff F C G D U₀ hD).C z = C := by rfl

theorem constCoeff_G (F C G D U₀ : ℝ) (hD : D ≠ 0) :
    (constCoeff F C G D U₀ hD).G = fun _ ↦ G := by rfl

@[simp]
theorem constCoeff_G_apply (F C G D U₀ : ℝ) (hD : D ≠ 0) (z : ℝ≥0 × ℝ≥0) :
    (constCoeff F C G D U₀ hD).G z = G := by rfl

theorem constCoeff_D (F C G D U₀ : ℝ) (hD : D ≠ 0) :
    (constCoeff F C G D U₀ hD).D = fun _ ↦ D := by rfl

@[simp]
theorem constCoeff_D_apply (F C G D U₀ : ℝ) (hD : D ≠ 0) (z : ℝ≥0 × ℝ≥0) :
    (constCoeff F C G D U₀ hD).D z = D := by rfl

@[simp]
theorem constCoeff_U₀ (F C G D U₀ : ℝ) (hD : D ≠ 0) :
    (constCoeff F C G D U₀ hD).U₀ = U₀ := by rfl

private lemma integral_and_variance_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₀ : Ω → ℝ} {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hY₀ : HasLaw Y₀ (gaussianReal μ₀ v₀) P) :
    ∫ ω, Y₀ ω ∂P = μ₀ ∧ Var[Y₀; P] = (v₀ : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [← integral_id_gaussianReal (μ := μ₀) (v := v₀), ← hY₀.map_eq]
    exact (integral_map hY₀.aemeasurable aestronglyMeasurable_id).symm
  · rw [← variance_id_map hY₀.aemeasurable, hY₀.map_eq, variance_id_gaussianReal]

private lemma norm_toLp_sq_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} (hY₀ : MemLp Y₀ 2 P)
    (hmean : ∫ ω, Y₀ ω ∂P = 0) (hvar : Var[Y₀; P] = 1) :
    ‖hY₀.toLp Y₀‖ ^ 2 = 1 := by
  have h2 := variance_eq_sub hY₀
  rw [hvar, hmean, zero_pow two_ne_zero, sub_zero] at h2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun ω ↦ ⟪(hY₀.toLp Y₀) ω, (hY₀.toLp Y₀) ω⟫_ℝ) =ᵐ[P] fun ω ↦ Y₀ ω ^ 2 := by
    filter_upwards [hY₀.coeFn_toLp] with ω hω
    rw [hω, RCLike.inner_apply, conj_trivial, sq]
  rw [integral_congr_ae hae]
  exact h2.symm

/-- Standing-hypothesis non-vacuity: there exists a filtering noise system with `Y₀ ~ N(0, 1)`,
non-degenerate Brownian sheets `B₁, B₂`, and non-trivial filtering coefficients. -/
theorem exists_nondegenerate_filteringNoiseSystem_and_coeff :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ) (coeff : FilteringCoeff),
      IsFilteringNoiseSystem P Y₀ B₁ B₂ ∧
        ∫ ω, Y₀ ω ∂P = 0 ∧ Var[Y₀; P] = 1 ∧
        Var[B₁ (1, 1); P] = 1 ∧ Var[B₂ (1, 1); P] = 1 ∧
        coeff.F (1, 1) = 1 ∧ coeff.C (1, 1) = 1 ∧
        coeff.G (1, 1) = 1 ∧ coeff.D (1, 1) = 1 := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hY₀_law, _⟩ :=
    exists_continuous_filteringNoiseSystem 0 1
  obtain ⟨hm, hv⟩ := integral_and_variance_of_gaussianReal hY₀_law
  refine ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, constCoeff 1 1 1 1 0 one_ne_zero, hN, hm, hv, ?_, ?_,
    rfl, rfl, rfl, rfl⟩
  · rw [hN.sheet₁.variance_eval (1, 1)]; norm_num
  · rw [hN.sheet₂.variance_eval (1, 1)]; norm_num

end NonVacuity

/-! ### 2. Refutations of `\eqref{2.10}` and `main.tex:454-456` -/

section SemigroupRefutation

private lemma fact_le_fact_sq (n : ℕ) :
    (Nat.factorial n : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  nlinarith

private lemma summable_bessel {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun n : ℕ ↦ u ^ n / (Nat.factorial n : ℝ) ^ 2) :=
  Summable.of_nonneg_of_le (fun n ↦ div_nonneg (pow_nonneg hu n) (by positivity))
    (fun n ↦ div_le_div_of_nonneg_left (pow_nonneg hu n) (by positivity) (fact_le_fact_sq n))
    (Real.summable_pow_div_factorial u)

private lemma factorial_add_two_sq_ge (m : ℕ) :
    4 * (9 : ℝ) ^ m ≤ (Nat.factorial (m + 2) : ℝ) ^ 2 := by
  induction m with
  | zero => norm_num [Nat.factorial]
  | succ m ih =>
      have hfac : (Nat.factorial (m + 3) : ℝ) = (m + 3 : ℝ) * Nat.factorial (m + 2) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        push_cast
        ring
      have hsq : (9 : ℝ) ≤ (m + 3 : ℝ) ^ 2 := by
        have hm : (3 : ℝ) ≤ m + 3 := by linarith
        nlinarith
      rw [show m + 1 + 2 = m + 3 by omega, hfac, mul_pow, pow_succ]
      nlinarith [sq_nonneg (Nat.factorial (m + 2) : ℝ), pow_nonneg (by norm_num : (0 : ℝ) ≤ 9) m]

private lemma bessel_series_le_of_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∑' n : ℕ, u ^ n / (Nat.factorial n : ℝ) ^ 2) ≤ 1 + u + (9 / 32) * u ^ 2 := by
  have hsum_term := summable_bessel hu0
  have htail_sum : Summable (fun m : ℕ ↦ (u ^ 2 / 4) * (1 / 9 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsplit := hsum_term.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, div_one, pow_one,
    Nat.factorial_one] at hsplit
  rw [← hsplit]
  have hle_tail : (∑' k : ℕ, u ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) ^ 2) ≤
      ∑' m : ℕ, (u ^ 2 / 4) * (1 / 9 : ℝ) ^ m := by
    refine ((summable_nat_add_iff 2).mpr hsum_term).tsum_le_tsum (fun m ↦ ?_) htail_sum
    have hum : u ^ m ≤ 1 := pow_le_one₀ hu0 hu1
    have hpow : u ^ (m + 2) = u ^ 2 * u ^ m := by ring
    calc u ^ (m + 2) / (Nat.factorial (m + 2) : ℝ) ^ 2
        ≤ (u ^ 2 * 1) / (4 * (9 : ℝ) ^ m) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) (factorial_add_two_sq_ge m)
          rw [hpow]
          exact mul_le_mul_of_nonneg_left hum (sq_nonneg u)
      _ = (u ^ 2 / 4) * (1 / 9 : ℝ) ^ m := by rw [one_div, inv_pow]; ring
  have hgeom : (∑' m : ℕ, (u ^ 2 / 4) * (1 / 9 : ℝ) ^ m) = (9 / 32) * u ^ 2 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  linarith

private lemma riemannKernel_const_one_one_one_le :
    riemannKernel (fun _ ↦ 1) (0, 0) (1, 1) ≤ 73 / 32 := by
  rw [riemannKernel_eq_bessel_const_one]
  simp only [NNReal.coe_one, one_mul]
  exact (bessel_series_le_of_le_one zero_le_one le_rfl).trans (by norm_num)

private lemma riemannKernel_const_one_one_one_ge_one :
    1 ≤ riemannKernel (fun _ ↦ 1) (0, 0) (1, 1) := by
  rw [riemannKernel_eq_bessel_const_one]
  simp only [NNReal.coe_one, one_mul]
  have h0 := (summable_bessel zero_le_one).sum_le_tsum (Finset.range 1) (fun _ _ ↦ by positivity)
  simpa using h0

private lemma riemannKernel_const_one_shift_one_one :
    riemannKernel (fun _ ↦ 1) (1, 1) (2, 2) = riemannKernel (fun _ ↦ 1) (0, 0) (1, 1) := by
  rw [riemannKernel_def, riemannKernel_eq_bessel_const_one]
  refine tsum_congr fun n ↦ ?_
  rw [iteratedKernel_const_one (by norm_num) (by norm_num) n]
  norm_num

private lemma riemannKernel_const_one_two_two_ge_nine :
    9 ≤ riemannKernel (fun _ ↦ 1) (0, 0) (2, 2) := by
  rw [riemannKernel_eq_bessel_const_one]
  simp only [NNReal.coe_ofNat]
  have h3 := (summable_bessel (by norm_num : (0 : ℝ) ≤ 2 * 2)).sum_le_tsum
    (Finset.range 3) (fun _ _ ↦ by positivity)
  have hval : (∑ n ∈ Finset.range 3, ((2 : ℝ) * 2) ^ n / (Nat.factorial n : ℝ) ^ 2) = 9 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma signalL2_const_one_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (z : ℝ≥0 × ℝ≥0) :
    signalL2 hN (constCoeff 1 0 1 1 0 one_ne_zero) z =
      riemannKernel (fun _ ↦ 1) (0, 0) z • hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ := by
  let coeff := constCoeff 1 0 1 1 0 one_ne_zero
  let Y₀Lp : Lp ℝ 2 P := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  let Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P := fun w ↦ riemannKernel (fun _ ↦ 1) (0, 0) w • Y₀Lp
  have hYc : Continuous Y :=
    (continuous_riemannKernel_zero continuous_const).smul continuous_const
  refine (signalL2_unique hN coeff hYc (fun w ↦ ?_) z).symm
  have hwiener : sheetWienerInt hN.sheet₁ w (fun p ↦ coeff.C (toNNPair p)) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    have hmem : MemLp ((sheetRect w).indicator fun p ↦ coeff.C (toNNPair p))
        2 posQuadMeasure := by
      rw [show ((sheetRect w).indicator fun p ↦ coeff.C (toNNPair p)) = 0 from by
        ext p; by_cases hp : p ∈ sheetRect w <;> simp [hp, coeff]]
      exact MemLp.zero
    rw [norm_sheetWienerInt_sq hN.sheet₁ hmem,
      show (fun p : ℝ × ℝ ↦ (coeff.C (toNNPair p)) ^ 2) = fun _ ↦ 0 from
        funext fun _ ↦ by simp [coeff], integral_zero]
  have hdrift : driftIntLp coeff.F Y w =
      (∫ p in Icc (0 : ℝ) w.1 ×ˢ Icc (0 : ℝ) w.2,
        riemannKernel (fun _ ↦ 1) (0, 0) (p.1.toNNReal, p.2.toNNReal) ∂volume) • Y₀Lp := by
    rw [driftIntLp_def]
    have hcongr : ∫ p in sheetRect w, coeff.F (toNNPair p) • Y (toNNPair p) ∂posQuadMeasure =
        ∫ p in sheetRect w, riemannKernel (fun _ ↦ 1) (0, 0) (toNNPair p) • Y₀Lp
          ∂posQuadMeasure := by
      refine setIntegral_congr_fun (measurableSet_sheetRect w) fun p _ ↦ ?_
      simp [coeff, Y]
    rw [hcongr, integral_smul_const, setIntegral_sheetRect_posQuadMeasure_eq_Icc w]
    simp_rw [toNNPair_def]
  have hker := riemannKernel_integral_eq (h := fun _ ↦ (1 : ℝ)) measurable_const
    (fun _ _ ↦ by norm_num : ∀ u ≤ w, |(1 : ℝ)| ≤ 1) 1
  simp only [one_mul] at hker
  rw [hdrift, hwiener, add_zero]
  conv_lhs => rw [show Y w = (1 + ∫ p in Icc (0 : ℝ) w.1 ×ˢ Icc (0 : ℝ) w.2,
    riemannKernel (fun _ ↦ 1) (0, 0) (p.1.toNNReal, p.2.toNNReal) ∂volume) • Y₀Lp from by
    dsimp only [Y]; rw [← hker]]
  rw [add_smul, one_smul]

private lemma inner_Y₀_sheet₁_span_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) {X : Lp ℝ 2 P}
    (hX : X ∈ closedLinearSpanOfLp hN.sheet₁.toL2) :
    ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀, X⟫_ℝ = 0 := by
  let X₁ : Unit → Ω → ℝ := fun _ ↦ Y₀
  have h1 : ∀ t, MemLp (X₁ t) 2 P := fun _ ↦ hN.hasGaussianLaw_Y₀.memLp_two
  have h2 : ∀ s, MemLp (B₁ s) 2 P := fun s ↦ hN.sheet₁.memLp_two s
  have hind : ∀ t s, IndepFun (X₁ t) (B₁ s) P := fun _ s ↦
    hN.indepFun_Y₀_B₁.comp measurable_id (measurable_pi_apply s)
  have hV : hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ ∈ closedAffineSpan X₁ P :=
    toLp_mem_closedAffineSpan X₁ (t := ()) hN.hasGaussianLaw_Y₀.memLp_two
  have hfun : hN.sheet₁.toL2 = fun s ↦ (h2 s).toLp (B₁ s) :=
    funext fun s ↦ Lp.ext ((hN.sheet₁.coeFn_toL2 s).trans (h2 s).coeFn_toLp.symm)
  rw [hfun] at hX
  exact (inner_eq_zero_of_mem_closedAffineSpan_of_indep
    h1 h2 hN.sheet₁.integral_eval hind hV hX).1

/-- Counterexample to the signal semigroup transition identity for `Y₀ ~ N(0, 1)` and constant
coefficients `F ≡ 1, C ≡ 0, G = D = 1, U₀ = 0`: no `B₁`-Wiener integral term `X` makes the
semigroup decomposition hold at `z = (2, 2)` from `ζ = (1, 1)`. -/
theorem refute_signal_semigroup_2_10 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constCoeff 1 0 1 1 0 one_ne_zero ∧
      Var[Y₀; P] = 1 ∧
      ∀ X ∈ closedLinearSpanOfLp hN.sheet₁.toL2,
        signalL2 hN coeff (2, 2) ≠
          riemannKernel coeff.F (1, 1) (2, 2) • signalL2 hN coeff (1, 1) + X := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hY₀_law, _⟩ :=
    exists_continuous_filteringNoiseSystem 0 1
  obtain ⟨hm, hv⟩ := integral_and_variance_of_gaussianReal hY₀_law
  let coeff := constCoeff 1 0 1 1 0 one_ne_zero
  refine ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, rfl, hv, fun X hX heq ↦ ?_⟩
  let Y₀Lp := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  have hnorm1 : ‖Y₀Lp‖ ^ 2 = 1 := norm_toLp_sq_eq_one hN.hasGaussianLaw_Y₀.memLp_two hm hv
  have hinner := congrArg (fun V ↦ ⟪Y₀Lp, V⟫_ℝ) heq
  rw [signalL2_const_one_zero, signalL2_const_one_zero, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hnorm1,
    inner_Y₀_sheet₁_span_eq_zero hN hX, mul_one, mul_one, add_zero] at hinner
  have hR11 : riemannKernel (fun _ ↦ 1) (0, 0) (1, 1) ≤ 73 / 32 :=
    riemannKernel_const_one_one_one_le
  have hR12 : riemannKernel (fun _ ↦ 1) (1, 1) (2, 2) ≤ 73 / 32 := by
    rw [riemannKernel_const_one_shift_one_one]; exact hR11
  have hR22 : 9 ≤ riemannKernel (fun _ ↦ 1) (0, 0) (2, 2) :=
    riemannKernel_const_one_two_two_ge_nine
  have h01 : 0 ≤ riemannKernel (fun _ ↦ 1) (0, 0) (1, 1) :=
    riemannKernel_nonneg fun _ _ _ ↦ zero_le_one
  have h02 : 0 ≤ riemannKernel (fun _ ↦ 1) (1, 1) (2, 2) :=
    riemannKernel_nonneg fun _ _ _ ↦ zero_le_one
  have hprod : riemannKernel (fun _ ↦ 1) (1, 1) (2, 2) *
      riemannKernel (fun _ ↦ 1) (0, 0) (1, 1) ≤ (73 / 32) ^ 2 := by
    nlinarith
  rw [constCoeff_F] at hinner
  linarith

private lemma integrableOn_sheetRect_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : ℝ≥0 × ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : MemLp ((sheetRect z).indicator f) 2 posQuadMeasure)
    {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P} (hY : Continuous Y) :
    IntegrableOn (fun p ↦ f p • Y (toNNPair p)) (sheetRect z) posQuadMeasure := by
  have hcomp : IsCompact (Icc (0 : ℝ≥0 × ℝ≥0) z) := by
    have : Icc (0 : ℝ≥0 × ℝ≥0) z = Icc 0 z.1 ×ˢ Icc 0 z.2 := by ext u; simp [Prod.le_def]
    rw [this]; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hY.continuousOn
  have haes : AEStronglyMeasurable (fun p ↦ f p • Y (toNNPair p))
      (posQuadMeasure.restrict (sheetRect z)) := by
    have hf_aes : AEStronglyMeasurable f (posQuadMeasure.restrict (sheetRect z)) := by
      refine hf.aestronglyMeasurable.restrict.congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_sheetRect z)] with p hp
      rw [indicator_of_mem hp]
    exact hf_aes.smul ((hY.comp continuous_toNNPair).aestronglyMeasurable)
  have hfin : IsFiniteMeasure (posQuadMeasure.restrict (sheetRect z)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (posQuadMeasure_sheetRect_ne_top z).lt_top⟩
  have hf_int : Integrable f (posQuadMeasure.restrict (sheetRect z)) := by
    refine (hf.mono_measure Measure.restrict_le_self |>.integrable one_le_two).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_sheetRect z)] with p hp
    rw [indicator_of_mem hp]
  refine ⟨haes, (hf_int.norm.const_mul C).hasFiniteIntegral.mono' ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_sheetRect z)] with p hp
  have hpz := toNNPair_mem_Iic_of_mem_sheetRect hp
  rw [norm_smul, Real.norm_eq_abs, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _ ⟨⟨bot_le, bot_le⟩, hpz⟩) (abs_nonneg _)

private lemma integral_sheetRect_smul_mem_closedSubmodule {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : Submodule ℝ (Lp ℝ 2 P)} (hK : IsClosed (K : Set (Lp ℝ 2 P)))
    {z : ℝ≥0 × ℝ≥0} {f : ℝ × ℝ → ℝ} {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P}
    (hint : IntegrableOn (fun p ↦ f p • Y (toNNPair p)) (sheetRect z) posQuadMeasure)
    (hmem : ∀ u, Y u ∈ K) :
    (∫ p in sheetRect z, f p • Y (toNNPair p) ∂posQuadMeasure) ∈ K := by
  rw [← hK.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.mem_orthogonal]
  intro W hW
  let L : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ W
  have hcomp := L.integral_comp_comm hint
  have h0 : L (∫ p in sheetRect z, f p • Y (toNNPair p) ∂posQuadMeasure) = 0 := by
    rw [← hcomp]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p _ ↦ ?_
    change ⟪W, f p • Y (toNNPair p)⟫_ℝ = 0
    rw [inner_smul_right, real_inner_comm, (Submodule.mem_orthogonal _ W).mp hW _ (hmem _),
      mul_zero]
  simpa [L, real_inner_comm] using h0

/-- Counterexample to the signal-residual inner product identity for `Y₀ ~ N(0, 1)` and
constant coefficients `F ≡ 1, C ≡ 0, G = D = 1, U₀ = 0`: even though `Y(1, 1) - Ŷ(1, 1) ≠ 0`,
`E[Y(2, 2) (Y(1, 1) - Ŷ(1, 1))] ≠ R(1, 1; 2, 2) E[(Y(1, 1) - Ŷ(1, 1))²]`. -/
theorem refute_signal_semigroup_inner_454 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constCoeff 1 0 1 1 0 one_ne_zero ∧
      Var[Y₀; P] = 1 ∧
      signalL2 hN coeff (1, 1) - bestFilterL2 hN coeff (1, 1) ≠ 0 ∧
      ⟪signalL2 hN coeff (2, 2),
        signalL2 hN coeff (1, 1) - bestFilterL2 hN coeff (1, 1)⟫_ℝ ≠
        riemannKernel coeff.F (1, 1) (2, 2) *
          ‖signalL2 hN coeff (1, 1) - bestFilterL2 hN coeff (1, 1)‖ ^ 2 := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hY₀_law, _⟩ :=
    exists_continuous_filteringNoiseSystem 0 1
  obtain ⟨hm, hv⟩ := integral_and_variance_of_gaussianReal hY₀_law
  let coeff := constCoeff 1 0 1 1 0 one_ne_zero
  let Y₀Lp := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  have hnorm1 : ‖Y₀Lp‖ ^ 2 = 1 := norm_toLp_sq_eq_one hN.hasGaussianLaw_Y₀.memLp_two hm hv
  have hY01 : ⟪Y₀Lp, Lp.const 2 P (1 : ℝ)⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae : (fun ω ↦ ⟪Y₀Lp ω, (Lp.const 2 P (1 : ℝ)) ω⟫_ℝ) =ᵐ[P] Y₀ := by
      filter_upwards [hN.hasGaussianLaw_Y₀.memLp_two.coeFn_toLp,
        Lp.coeFn_const 2 P (1 : ℝ)] with ω hy h1
      rw [hy, h1]; simp
    rw [integral_congr_ae hae, hm]
  have hne : signalL2 hN coeff (1, 1) - bestFilterL2 hN coeff (1, 1) ≠ 0 := by
    intro h0
    have heq : signalL2 hN coeff (1, 1) = bestFilterL2 hN coeff (1, 1) := sub_eq_zero.mp h0
    have hmem : signalL2 hN coeff (1, 1) ∈ obsSpanSubmodule hN coeff (1, 1) :=
      heq ▸ bestFilterL2_mem_obsSpanSubmodule hN coeff (1, 1)
    obtain ⟨c₀, f, hf, hrep⟩ := (mem_obsSpanSubmodule_iff hN coeff (1, 1) _).mp hmem
    rw [obsWienerInt_eq_add_of_memLp hN coeff hf] at hrep
    let driftTerm : Lp ℝ 2 P := ∫ p in sheetRect (1, 1),
      (f p * coeff.G (toNNPair p)) • signalL2 hN coeff (toNNPair p) ∂posQuadMeasure
    let wTerm : Lp ℝ 2 P :=
      sheetWienerInt hN.sheet₂ (1, 1) (fun p ↦ f p * coeff.D (toNNPair p))
    have hdiff : signalL2 hN coeff (1, 1) - c₀ • Lp.const 2 P (1 : ℝ) - driftTerm = wTerm := by
      rw [hrep]
      dsimp only [driftTerm, wTerm]
      abel
    have hL_mem : signalL2 hN coeff (1, 1) - c₀ • Lp.const 2 P (1 : ℝ) - driftTerm ∈
        closedAffineSpan (fun k : Option (ℝ≥0 × ℝ≥0) ↦ Option.elim k Y₀ B₁) P := by
      refine Submodule.sub_mem _
        (Submodule.sub_mem _ (signalL2_mem_closedAffineSpan_signal hN coeff _)
          (Submodule.smul_mem _ _ (const_mem_closedAffineSpan _ 1))) ?_
      have hdrift_eq : driftTerm =
          ∫ p in sheetRect (1, 1), f p • signalL2 hN coeff (toNNPair p) ∂posQuadMeasure := by
        refine setIntegral_congr_fun (measurableSet_sheetRect (1, 1)) fun p _ ↦ ?_
        simp [coeff]
      rw [hdrift_eq]
      exact integral_sheetRect_smul_mem_closedSubmodule (isClosed_closedAffineSpan _ P)
        (integrableOn_sheetRect_smul hf (continuous_signalL2 hN coeff))
        (signalL2_mem_closedAffineSpan_signal hN coeff)
    have hR_mem : wTerm ∈ closedLinearSpanOfLp hN.sheet₂.toL2 :=
      sheetWienerInt_mem_closedLinearSpan hN.sheet₂ (1, 1) _
    have horth := (indepFun_sheetWiener_of_indep hN hL_mem hR_mem).1
    rw [hdiff, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at horth
    have hD1 : (fun p : ℝ × ℝ ↦ f p * coeff.D (toNNPair p)) = f := by
      ext p; simp [coeff]
    have hW0 : sheetWienerInt hN.sheet₂ (1, 1) f = 0 := by
      simpa [wTerm, hD1] using horth
    have hrect0 : sheetRectFuncLp (1, 1) f = 0 := by
      rw [← norm_eq_zero, ← norm_sheetWienerLI hN.sheet₂, ← sheetWienerInt_def, hW0, norm_zero]
    have hobs0 : obsWienerInt hN coeff (1, 1) f = 0 := by
      rw [obsWienerInt_def, hrect0, map_zero]
    have hsig_eq : signalL2 hN coeff (1, 1) = c₀ • Lp.const 2 P (1 : ℝ) := by
      rw [hrep, ← obsWienerInt_eq_add_of_memLp hN coeff hf, hobs0, add_zero]
    have hin := congrArg (fun V ↦ ⟪Y₀Lp, V⟫_ℝ) hsig_eq
    rw [signalL2_const_one_zero, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hnorm1, hY01, mul_one, mul_zero] at hin
    linarith [riemannKernel_const_one_one_one_ge_one]
  refine ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, rfl, hv, hne, ?_⟩
  let Ytilde := signalL2 hN coeff (1, 1) - bestFilterL2 hN coeff (1, 1)
  have hnorm_pos : 0 < ‖Ytilde‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hLHS : ⟪signalL2 hN coeff (2, 2), Ytilde⟫_ℝ =
      (riemannKernel (fun _ ↦ 1) (0, 0) (2, 2) /
        riemannKernel (fun _ ↦ 1) (0, 0) (1, 1)) * ‖Ytilde‖ ^ 2 := by
    have hR1_pos : 0 < riemannKernel (fun _ ↦ 1) (0, 0) (1, 1) := by
      linarith [riemannKernel_const_one_one_one_ge_one]
    have hrel : signalL2 hN coeff (2, 2) =
        (riemannKernel (fun _ ↦ 1) (0, 0) (2, 2) /
          riemannKernel (fun _ ↦ 1) (0, 0) (1, 1)) • signalL2 hN coeff (1, 1) := by
      rw [signalL2_const_one_zero, signalL2_const_one_zero, smul_smul,
        div_mul_cancel₀ _ hR1_pos.ne']
    have h1 : ⟪signalL2 hN coeff (1, 1), Ytilde⟫_ℝ = ‖Ytilde‖ ^ 2 := by
      have horth := bestFilterL2_inner_eq_zero hN coeff (1, 1)
        (bestFilterL2_mem_obsSpanSubmodule hN coeff (1, 1))
      have heq : signalL2 hN coeff (1, 1) = Ytilde + bestFilterL2 hN coeff (1, 1) := by
        dsimp only [Ytilde]; abel
      conv_lhs => rw [heq]
      rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm, horth, add_zero]
    rw [hrel, inner_smul_left, conj_trivial, h1]
  rw [hLHS, constCoeff_F]
  have hR11 := riemannKernel_const_one_one_one_le
  have hR11_ge := riemannKernel_const_one_one_one_ge_one
  have hR12 : riemannKernel (fun _ ↦ 1) (1, 1) (2, 2) ≤ 73 / 32 := by
    rw [riemannKernel_const_one_shift_one_one]; exact hR11
  have hR22 := riemannKernel_const_one_two_two_ge_nine
  have h02 : 0 ≤ riemannKernel (fun _ ↦ 1) (1, 1) (2, 2) :=
    riemannKernel_nonneg fun _ _ _ ↦ zero_le_one
  have hstrict : riemannKernel (fun _ ↦ 1) (1, 1) (2, 2) <
      riemannKernel (fun _ ↦ 1) (0, 0) (2, 2) / riemannKernel (fun _ ↦ 1) (0, 0) (1, 1) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  intro heq
  have heq' := mul_right_cancel₀ hnorm_pos.ne' heq
  linarith

end SemigroupRefutation

/-! ### 3. Refutation of `\eqref{2.14a}` (`main.tex:346-354`) -/

section SecondMomentRefutation

private lemma one_add_le_riemannKernel_one_left {s : ℝ} (hs0 : 0 ≤ s) :
    1 + s ≤ riemannKernel (fun _ ↦ 1) (0, 0) (s.toNNReal, 1) := by
  rw [riemannKernel_eq_bessel_const_one]
  have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs0
  simp only [NNReal.coe_one, mul_one, hcoe]
  have h2 := (summable_bessel hs0).sum_le_tsum (Finset.range 2) (fun _ _ ↦ by positivity)
  simpa [Finset.sum_range_succ, Nat.factorial] using h2

private lemma riemannKernel_symm_const_one (s : ℝ≥0) :
    riemannKernel (fun _ ↦ 1) (0, 0) (1, s) = riemannKernel (fun _ ↦ 1) (0, 0) (s, 1) := by
  rw [riemannKernel_eq_bessel_const_one, riemannKernel_eq_bessel_const_one]
  refine tsum_congr fun n ↦ ?_
  rw [mul_comm ((1 : ℝ≥0) : ℝ) (s : ℝ)]

private lemma riemannKernel_le_linear_on_unit {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    riemannKernel (fun _ ↦ 1) (0, 0) (s.toNNReal, a.toNNReal) ≤ 1 + (4 / 3) * (s * a) := by
  rw [riemannKernel_eq_bessel_const_one, Real.coe_toNNReal s hs0, Real.coe_toNNReal a ha0]
  have hu0 : 0 ≤ s * a := mul_nonneg hs0 ha0
  have hu1 : s * a ≤ 1 := (mul_le_of_le_one_right hs0 ha1).trans hs1
  have h1 := bessel_series_le_of_le_one hu0 hu1
  have hsq : (s * a) ^ 2 ≤ s * a := by nlinarith
  linarith

private lemma integral_quad_unit (c d : ℝ) :
    ∫ a in (0 : ℝ)..1, (1 + c * a + d * a ^ 2) = 1 + c / 2 + d / 3 := by
  have h1 : IntervalIntegrable (fun a : ℝ ↦ 1 + c * a) volume 0 1 :=
    (by fun_prop : Continuous fun a : ℝ ↦ 1 + c * a).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun a : ℝ ↦ d * a ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun a : ℝ ↦ d * a ^ 2).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun a : ℝ ↦ c * a) volume 0 1 :=
    (by fun_prop : Continuous fun a : ℝ ↦ c * a).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_add intervalIntegrable_const h3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_id, integral_pow]
  norm_num; ring

/-- Counterexample to the second-moment PDE at `(1, 1)` for `Y₀ ~ N(0, 1)` and constant
coefficients `F ≡ 1`, `C ≡ 0`, `G = D = 1`, `U₀ = 0`: the mixed derivative
`∂_t ∂_x E[Y(t, x)²]` strictly exceeds the claimed integral-differential expression at
`(1, 1)`. -/
theorem refute_secondMoment_pde_2_14a :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constCoeff 1 0 1 1 0 one_ne_zero ∧
      Var[Y₀; P] = 1 ∧
      let E2 : ℝ≥0 × ℝ≥0 → ℝ := fun z ↦ ‖signalL2 hN coeff z‖ ^ 2
      deriv (fun t : ℝ ↦ deriv (fun x : ℝ ↦ E2 (t.toNNReal, x.toNNReal)) 1) 1 ≠
        2 * coeff.F (1, 1) * E2 (1, 1) + (coeff.C (1, 1)) ^ 2 +
          ∫ s in (0 : ℝ)..1, ∫ a in (0 : ℝ)..1,
            coeff.F (s.toNNReal, 1) * coeff.F (1, a.toNNReal) * E2 (s.toNNReal, a.toNNReal) := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hY₀_law, _⟩ :=
    exists_continuous_filteringNoiseSystem 0 1
  obtain ⟨hm, hv⟩ := integral_and_variance_of_gaussianReal hY₀_law
  let coeff := constCoeff 1 0 1 1 0 one_ne_zero
  let Y₀Lp := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  have hnorm1 : ‖Y₀Lp‖ ^ 2 = 1 := norm_toLp_sq_eq_one hN.hasGaussianLaw_Y₀.memLp_two hm hv
  refine ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, rfl, hv, ?_⟩
  let y : ℝ≥0 × ℝ≥0 → ℝ := riemannKernel (fun _ ↦ 1) (0, 0)
  have hE2 : ∀ z, ‖signalL2 hN coeff z‖ ^ 2 = y z ^ 2 := fun z ↦ by
    rw [signalL2_const_one_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm1, mul_one]
  have hLHS_eq := deriv_deriv_riemannKernel_sq (F := fun _ ↦ (1 : ℝ)) continuous_const (1 : ℝ)
    zero_lt_one zero_lt_one
  simp only [Real.toNNReal_one, one_mul] at hLHS_eq
  have hcont_y : Continuous y := continuous_riemannKernel_zero continuous_const
  have hcont_s : Continuous fun s : ℝ ↦ y (s.toNNReal, 1) :=
    hcont_y.comp (continuous_real_toNNReal.prodMk continuous_const)
  have hint_s : (3 / 2 : ℝ) ≤ ∫ s in (0 : ℝ)..1, y (s.toNNReal, 1) := by
    have hval : ∫ s in (0 : ℝ)..1, (1 + s) = (3 / 2 : ℝ) := by
      have hid : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 1 :=
        (by fun_prop : Continuous fun s : ℝ ↦ s).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add intervalIntegrable_const hid,
        intervalIntegral.integral_const, integral_id]
      norm_num
    rw [← hval]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.add continuous_id).intervalIntegrable 0 1)
      (hcont_s.intervalIntegrable 0 1) fun s hs ↦ one_add_le_riemannKernel_one_left hs.1
  have hint_a : (3 / 2 : ℝ) ≤ ∫ a in (0 : ℝ)..1, y (1, a.toNNReal) := by
    have heq : (fun a : ℝ ↦ y (1, a.toNNReal)) = fun a : ℝ ↦ y (a.toNNReal, 1) :=
      funext fun a ↦ riemannKernel_symm_const_one a.toNNReal
    rw [heq]
    exact hint_s
  have hLHS_lb : 2 * y (1, 1) ^ 2 + 9 / 2 ≤
      deriv (fun t : ℝ ↦
        deriv (fun x : ℝ ↦ ‖signalL2 hN coeff (t.toNNReal, x.toNNReal)‖ ^ 2) 1) 1 := by
    have hfn :
        (fun t : ℝ ↦ deriv (fun x : ℝ ↦ ‖signalL2 hN coeff (t.toNNReal, x.toNNReal)‖ ^ 2) 1) =
        fun t : ℝ ↦ deriv (fun x : ℝ ↦ y (t.toNNReal, x.toNNReal) ^ 2) 1 := by
      ext t; congr 1; ext x; exact hE2 (t.toNNReal, x.toNNReal)
    rw [hfn, hLHS_eq]
    nlinarith
  have hcont_2d : Continuous fun p : ℝ × ℝ ↦ y (p.1.toNNReal, p.2.toNNReal) ^ 2 :=
    (hcont_y.comp (continuous_real_toNNReal.prodMap continuous_real_toNNReal)).pow 2
  have hbound_inner (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∫ a in (0 : ℝ)..1, y (s.toNNReal, a.toNNReal) ^ 2 ≤
        1 + (4 / 3) * s + (16 / 27) * s ^ 2 := by
    have hupper : ∫ a in (0 : ℝ)..1, (1 + (4 / 3 : ℝ) * (s * a)) ^ 2 =
        1 + (4 / 3) * s + (16 / 27) * s ^ 2 := by
      have hpol : (fun a : ℝ ↦ (1 + (4 / 3 : ℝ) * (s * a)) ^ 2) =
          fun a : ℝ ↦ 1 + (8 / 3 * s) * a + (16 / 9 * s ^ 2) * a ^ 2 := by
        ext a; ring
      rw [hpol, integral_quad_unit]
      ring
    rw [← hupper]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hcont_y.comp (continuous_const.prodMk continuous_real_toNNReal)).pow 2
        |>.intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun a : ℝ ↦ (1 + (4 / 3 : ℝ) * (s * a)) ^ 2).intervalIntegrable
        0 1) fun a ha ↦ ?_
    have hy0 : 0 ≤ y (s.toNNReal, a.toNNReal) := riemannKernel_nonneg fun _ _ _ ↦ zero_le_one
    exact pow_le_pow_left₀ hy0 (riemannKernel_le_linear_on_unit hs.1 hs.2 ha.1 ha.2) 2
  have hRHS_ub : (∫ s in (0 : ℝ)..1, ∫ a in (0 : ℝ)..1,
      coeff.F (s.toNNReal, 1) * coeff.F (1, a.toNNReal) *
        ‖signalL2 hN coeff (s.toNNReal, a.toNNReal)‖ ^ 2) ≤ 151 / 81 := by
    have heq_int : (fun s : ℝ ↦ ∫ a in (0 : ℝ)..1,
        coeff.F (s.toNNReal, 1) * coeff.F (1, a.toNNReal) *
          ‖signalL2 hN coeff (s.toNNReal, a.toNNReal)‖ ^ 2) =
        fun s : ℝ ↦ ∫ a in (0 : ℝ)..1, y (s.toNNReal, a.toNNReal) ^ 2 := by
      ext s
      refine intervalIntegral.integral_congr fun a _ ↦ ?_
      rw [constCoeff_F_apply, constCoeff_F_apply, one_mul, one_mul, hE2]
    rw [heq_int]
    have hcont_outer : Continuous fun s : ℝ ↦ ∫ a in (0 : ℝ)..1, y (s.toNNReal, a.toNNReal) ^ 2 :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (s a : ℝ) ↦ y (s.toNNReal, a.toNNReal) ^ 2) hcont_2d 0 1
    have hupper_s : ∫ s in (0 : ℝ)..1, (1 + (4 / 3 : ℝ) * s + (16 / 27) * s ^ 2) = 151 / 81 := by
      rw [integral_quad_unit]; norm_num
    rw [← hupper_s]
    exact intervalIntegral.integral_mono_on zero_le_one (hcont_outer.intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun s : ℝ ↦
        1 + (4 / 3 : ℝ) * s + (16 / 27) * s ^ 2).intervalIntegrable 0 1) hbound_inner
  have hRHS_eq : 2 * coeff.F (1, 1) * ‖signalL2 hN coeff (1, 1)‖ ^ 2 + (coeff.C (1, 1)) ^ 2 =
      2 * y (1, 1) ^ 2 := by
    rw [constCoeff_F_apply, constCoeff_C_apply, hE2]
    ring
  intro heq
  linarith

end SecondMomentRefutation

/-! ### 4. Refutations of Section 7.2 (`main.tex:611-619`) -/

section BrownianSheetSection72Refutations

private lemma lp_const_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] :
    Lp.const 2 P (0 : ℝ) = 0 :=
  Lp.ext ((Lp.coeFn_const 2 P (0 : ℝ)).trans (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)).symm)

private lemma sheet₁_toL2_mem_closedAffineSpan {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (u : ℝ≥0 × ℝ≥0) :
    hN.sheet₁.toL2 u ∈
      closedAffineSpan (fun k : Option (ℝ≥0 × ℝ≥0) ↦ Option.elim k Y₀ B₁) P := by
  have heq : hN.sheet₁.toL2 u = (hN.sheet₁.memLp_two u).toLp (B₁ u) :=
    Lp.ext ((hN.sheet₁.coeFn_toL2 u).trans (hN.sheet₁.memLp_two u).coeFn_toLp.symm)
  rw [heq]
  exact toLp_mem_closedAffineSpan _ (t := some u) (hN.sheet₁.memLp_two u)

private lemma sheet₂_toL2_mem_closedLinearSpan {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (u : ℝ≥0 × ℝ≥0) :
    hN.sheet₂.toL2 u ∈ closedLinearSpanOfLp hN.sheet₂.toL2 := by
  rw [← sheetWienerInt_const_one hN.sheet₂ u]
  exact sheetWienerInt_mem_closedLinearSpan hN.sheet₂ u _

private lemma inner_sheet₁_const_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (u : ℝ≥0 × ℝ≥0) :
    ⟪hN.sheet₁.toL2 u, Lp.const 2 P (1 : ℝ)⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have hae : (fun ω ↦ ⟪(hN.sheet₁.toL2 u) ω, (Lp.const 2 P (1 : ℝ)) ω⟫_ℝ) =ᵐ[P] B₁ u := by
    filter_upwards [hN.sheet₁.coeFn_toL2 u, Lp.coeFn_const 2 P (1 : ℝ)] with ω h1 h2
    rw [h1, h2]; simp
  rw [integral_congr_ae hae, hN.sheet₁.integral_eval u]

private lemma toLp_eq_zero_of_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hY₀ : HasLaw Y₀ (gaussianReal 0 0) P) :
    Y₀ =ᵐ[P] 0 ∧ hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ = 0 := by
  obtain ⟨hm, hv⟩ := integral_and_variance_of_gaussianReal hY₀
  have hae : Y₀ =ᵐ[P] 0 := by
    filter_upwards [ae_eq_integral_of_variance_eq_zero hN.hasGaussianLaw_Y₀.memLp_two hv]
      with ω hω
    exact hω.trans hm
  refine ⟨hae, Lp.ext ?_⟩
  exact hN.hasGaussianLaw_Y₀.memLp_two.coeFn_toLp.trans
    (hae.trans (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)).symm)

private lemma continuous_sheet₁_toL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hB : IsTwoParamBrownianSheet B P) :
    Continuous hB.toL2 := by
  have heq : hB.toL2 = fun w ↦ sheetWienerInt hB w (fun _ ↦ (1 : ℝ)) :=
    funext fun w ↦ (sheetWienerInt_const_one hB w).symm
  rw [heq]
  exact continuous_sheetWienerInt hB fun w ↦
    memLp_indicator_sheetRect_of_bounded w aestronglyMeasurable_const (C := 1)
      fun _ _ ↦ by norm_num

private lemma signalL2_brownianSheet_7_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hY₀ : Y₀ =ᵐ[P] 0) (z : ℝ≥0 × ℝ≥0) :
    signalL2 hN (constCoeff 0 1 1 1 0 one_ne_zero) z = hN.sheet₁.toL2 z := by
  let coeff := constCoeff 0 1 1 1 0 one_ne_zero
  have hY₀Lp : hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ = 0 :=
    Lp.ext (hN.hasGaussianLaw_Y₀.memLp_two.coeFn_toLp.trans
      (hY₀.trans (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)).symm))
  refine (signalL2_unique hN coeff (continuous_sheet₁_toL2 hN.sheet₁) (fun w ↦ ?_) z).symm
  have hdrift : driftIntLp coeff.F hN.sheet₁.toL2 w = 0 := by
    rw [driftIntLp_def,
      show (fun p : ℝ × ℝ ↦ coeff.F (toNNPair p) • hN.sheet₁.toL2 (toNNPair p)) =
        fun _ ↦ 0 from funext fun _ ↦ by simp [coeff], integral_zero]
  have hwiener : sheetWienerInt hN.sheet₁ w (fun p ↦ coeff.C (toNNPair p)) =
      hN.sheet₁.toL2 w := by
    rw [show (fun p : ℝ × ℝ ↦ coeff.C (toNNPair p)) = fun _ ↦ (1 : ℝ) from
      funext fun _ ↦ constCoeff_C_apply 0 1 1 1 0 one_ne_zero _, sheetWienerInt_const_one]
  rw [hY₀Lp, hdrift, hwiener, zero_add, zero_add]

private lemma obsL2_brownianSheet_7_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hY₀ : Y₀ =ᵐ[P] 0) (z : ℝ≥0 × ℝ≥0) :
    obsL2 hN (constCoeff 0 1 1 1 0 one_ne_zero) z =
      driftIntLp (fun _ ↦ 1) hN.sheet₁.toL2 z + hN.sheet₂.toL2 z := by
  let coeff := constCoeff 0 1 1 1 0 one_ne_zero
  rw [obsL2_def, constCoeff_U₀, lp_const_zero, zero_add]
  have h1 : driftIntLp coeff.G (signalL2 hN coeff) z =
      driftIntLp (fun _ ↦ 1) hN.sheet₁.toL2 z := by
    rw [driftIntLp_def, driftIntLp_def]
    refine setIntegral_congr_fun (measurableSet_sheetRect z) fun p _ ↦ ?_
    rw [constCoeff_G_apply, signalL2_brownianSheet_7_2 hN hY₀]
  have h2 : sheetWienerInt hN.sheet₂ z (fun p ↦ coeff.D (toNNPair p)) = hN.sheet₂.toL2 z := by
    rw [show (fun p : ℝ × ℝ ↦ coeff.D (toNNPair p)) = fun _ ↦ (1 : ℝ) from
      funext fun _ ↦ constCoeff_D_apply 0 1 1 1 0 one_ne_zero _, sheetWienerInt_const_one]
  rw [h1, h2]

private lemma inner_sheet₁_drift_one_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) :
    ⟪hN.sheet₁.toL2 (1, 1), driftIntLp (fun _ ↦ 1) hN.sheet₁.toL2 (1, 1)⟫_ℝ = 1 / 4 ∧
      ‖driftIntLp (fun _ ↦ 1) hN.sheet₁.toL2 (1, 1)‖ ^ 2 = 1 / 9 := by
  have hint := integrableOn_driftIntLp_of_continuous_bounded (f := fun _ ↦ (1 : ℝ))
    measurable_const (M := 1) (fun _ ↦ by norm_num) (continuous_sheet₁_toL2 hN.sheet₁) (1, 1)
  have hD_dot (w : ℝ≥0 × ℝ≥0) (hw : w ≤ (1, 1)) :
      ⟪driftIntLp (fun _ ↦ 1) hN.sheet₁.toL2 (1, 1), hN.sheet₁.toL2 w⟫_ℝ =
        ((w.1 : ℝ) - (w.1 : ℝ) ^ 2 / 2) * ((w.2 : ℝ) - (w.2 : ℝ) ^ 2 / 2) := by
    rw [inner_driftIntLp hint, setIntegral_sheetRect_posQuadMeasure_eq_Icc (1, 1)]
    simp only [NNReal.coe_one]
    have hcongr : ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        1 * ⟪hN.sheet₁.toL2 (toNNPair p), hN.sheet₁.toL2 w⟫_ℝ ∂volume =
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
          min p.1 (w.1 : ℝ) * min p.2 (w.2 : ℝ) ∂volume := by
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ ?_
      rw [one_mul, hN.sheet₁.inner_toL2, twoParamSheetCov_def, toNNPair_def,
        Real.coe_toNNReal p.1 hp.1.1, Real.coe_toNNReal p.2 hp.2.1]
    have h1d (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
        ∫ u in Icc (0 : ℝ) 1, min u x ∂volume = x - x ^ 2 / 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous fun u : ℝ ↦ min u x).intervalIntegrable 0 x)
          ((by fun_prop : Continuous fun u : ℝ ↦ min u x).intervalIntegrable x 1)]
      have hleft : ∫ u in (0 : ℝ)..x, min u x = x ^ 2 / 2 := by
        have hcon : EqOn (fun u : ℝ ↦ min u x) (fun u : ℝ ↦ u) (uIcc 0 x) := by
          intro u hu
          rw [uIcc_of_le hx0] at hu
          exact min_eq_left hu.2
        rw [intervalIntegral.integral_congr hcon, integral_id]
        ring
      have hright : ∫ u in x..1, min u x = x * (1 - x) := by
        have hcon : EqOn (fun u : ℝ ↦ min u x) (fun _ ↦ x) (uIcc x 1) := by
          intro u hu
          rw [uIcc_of_le hx1] at hu
          exact min_eq_right hu.1
        rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hleft, hright]
      ring
    rw [hcongr, Measure.volume_eq_prod,
      setIntegral_prod_mul (fun u : ℝ ↦ min u (w.1 : ℝ)) (fun v : ℝ ↦ min v (w.2 : ℝ)),
      h1d (w.1 : ℝ) w.1.2 (NNReal.coe_le_coe.mpr hw.1),
      h1d (w.2 : ℝ) w.2.2 (NNReal.coe_le_coe.mpr hw.2)]
  have h1 := hD_dot (1, 1) le_rfl
  rw [real_inner_comm] at h1
  simp only [NNReal.coe_one] at h1
  norm_num at h1
  refine ⟨h1, ?_⟩
  rw [← real_inner_self_eq_norm_sq, inner_driftIntLp hint,
    setIntegral_sheetRect_posQuadMeasure_eq_Icc (1, 1)]
  simp only [NNReal.coe_one]
  have hcongr2 : ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      1 * ⟪hN.sheet₁.toL2 (toNNPair p),
        driftIntLp (fun _ ↦ 1) hN.sheet₁.toL2 (1, 1)⟫_ℝ ∂volume =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        (p.1 - p.1 ^ 2 / 2) * (p.2 - p.2 ^ 2 / 2) ∂volume := by
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ ?_
    have hp_le : toNNPair p ≤ (1, 1) := by
      rw [toNNPair_def]
      exact ⟨Real.toNNReal_le_iff_le_coe.mpr hp.1.2, Real.toNNReal_le_iff_le_coe.mpr hp.2.2⟩
    rw [one_mul, real_inner_comm, hD_dot (toNNPair p) hp_le, toNNPair_def,
      Real.coe_toNNReal p.1 hp.1.1, Real.coe_toNNReal p.2 hp.2.1]
  have h1d_poly : ∫ u in Icc (0 : ℝ) 1, (u - u ^ 2 / 2) ∂volume = 1 / 3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun u : ℝ ↦ u).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun u : ℝ ↦ u ^ 2 / 2).intervalIntegrable 0 1),
      intervalIntegral.integral_div, integral_id, integral_pow]
    norm_num
  rw [hcongr2, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun u : ℝ ↦ u - u ^ 2 / 2) (fun v : ℝ ↦ v - v ^ 2 / 2), h1d_poly]
  norm_num

private lemma drift_mem_closedAffineSpan_sheet₁ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (z : ℝ≥0 × ℝ≥0) :
    driftIntLp (fun _ ↦ 1) hN.sheet₁.toL2 z ∈
      closedAffineSpan (fun k : Option (ℝ≥0 × ℝ≥0) ↦ Option.elim k Y₀ B₁) P :=
  driftIntLp_mem_closedSubmodule (isClosed_closedAffineSpan _ P)
    (integrableOn_driftIntLp_of_continuous_bounded (f := fun _ ↦ (1 : ℝ)) measurable_const
      (M := 1) (fun _ ↦ by norm_num) (continuous_sheet₁_toL2 hN.sheet₁) z)
    fun u _ ↦ sheet₁_toL2_mem_closedAffineSpan hN u

private lemma error_sq_one_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hY₀ : Y₀ =ᵐ[P] 0) :
    ‖signalL2 hN (constCoeff 0 1 1 1 0 one_ne_zero) (1, 1) -
        bestFilterL2 hN (constCoeff 0 1 1 1 0 one_ne_zero) (1, 1)‖ ^ 2 ≤ 151 / 160 := by
  let coeff := constCoeff 0 1 1 1 0 one_ne_zero
  let D := driftIntLp (fun _ ↦ 1) hN.sheet₁.toL2 (1, 1)
  let U := obsL2 hN coeff (1, 1)
  have hU_eq : U = D + hN.sheet₂.toL2 (1, 1) := obsL2_brownianSheet_7_2 hN hY₀ (1, 1)
  have hB2_mem := sheet₂_toL2_mem_closedLinearSpan hN (1, 1)
  have hB1B2 : ⟪hN.sheet₁.toL2 (1, 1), hN.sheet₂.toL2 (1, 1)⟫_ℝ = 0 :=
    (indepFun_sheetWiener_of_indep hN (sheet₁_toL2_mem_closedAffineSpan hN (1, 1)) hB2_mem).1
  have hDB2 : ⟪D, hN.sheet₂.toL2 (1, 1)⟫_ℝ = 0 :=
    (indepFun_sheetWiener_of_indep hN (drift_mem_closedAffineSpan_sheet₁ hN (1, 1)) hB2_mem).1
  obtain ⟨hB1D, hDnorm⟩ := inner_sheet₁_drift_one_one hN
  have hB1U : ⟪hN.sheet₁.toL2 (1, 1), U⟫_ℝ = 1 / 4 := by
    rw [hU_eq, inner_add_right, hB1D, hB1B2, add_zero]
  have hUnorm : ‖U‖ ^ 2 = 10 / 9 := by
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ)
      D (hN.sheet₂.toL2 (1, 1)) hDB2
    simp only [← sq] at hpyth
    rw [hU_eq, hpyth, hDnorm, hN.sheet₂.norm_toL2_sq]
    norm_num
  have hU_mem : U ∈ obsSpanSubmodule hN coeff (1, 1) := by
    rw [obsSpanSubmodule_def, closedAffineSpan_def]
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span (Or.inr ⟨⟨(1, 1), le_rfl⟩,
        Eventually.of_forall fun ω ↦ (obsProc_apply hN coeff (1, 1) ω).symm⟩))
  let c : ℝ := (1 / 4) / (10 / 9)
  have hproj_le : ‖signalL2 hN coeff (1, 1) - bestFilterL2 hN coeff (1, 1)‖ ^ 2 ≤
      ‖hN.sheet₁.toL2 (1, 1) - c • U‖ ^ 2 := by
    have horth : ⟪signalL2 hN coeff (1, 1) - bestFilterL2 hN coeff (1, 1),
        bestFilterL2 hN coeff (1, 1) - c • U⟫_ℝ = 0 :=
      bestFilterL2_inner_eq_zero hN coeff (1, 1)
        (Submodule.sub_mem _ (bestFilterL2_mem_obsSpanSubmodule hN coeff (1, 1))
          (Submodule.smul_mem _ c hU_mem))
    have hsum : hN.sheet₁.toL2 (1, 1) - c • U =
        (signalL2 hN coeff (1, 1) - bestFilterL2 hN coeff (1, 1)) +
          (bestFilterL2 hN coeff (1, 1) - c • U) := by
      rw [← signalL2_brownianSheet_7_2 hN hY₀ (1, 1)]; abel
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ)
      (signalL2 hN coeff (1, 1) - bestFilterL2 hN coeff (1, 1))
      (bestFilterL2 hN coeff (1, 1) - c • U) horth
    simp only [← sq] at hpyth
    rw [hsum, hpyth]
    linarith [sq_nonneg ‖bestFilterL2 hN coeff (1, 1) - c • U‖]
  have hcalc : ‖hN.sheet₁.toL2 (1, 1) - c • U‖ ^ 2 = 151 / 160 := by
    rw [norm_sub_sq_real, hN.sheet₁.norm_toL2_sq, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, hB1U, hUnorm]
    dsimp only [c]
    norm_num
  exact hproj_le.trans_eq hcalc

/-- Counterexample to the Riccati equation for zero initial signal and constant coefficients
`F = 0`, `C = D = G = 1`, `U₀ = 0`: both the integral form at `(1, 1)` and any `(0, ∞)²`-twice
differentiable PDE form fail for the true conditional error variance. -/
theorem refute_brownianSheet_riccati_7_2 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constCoeff 0 1 1 1 0 one_ne_zero ∧
      Y₀ =ᵐ[P] 0 ∧
      let S_true : ℝ≥0 × ℝ≥0 → ℝ := fun z ↦ ‖signalL2 hN coeff z - bestFilterL2 hN coeff z‖ ^ 2
      (S_true (1, 1) ≠
        ∫ p in sheetRect (1, 1), (1 + (S_true (toNNPair p)) ^ 2) ∂posQuadMeasure) ∧
      ¬ ((∀ t > (0 : ℝ), ∀ x > (0 : ℝ),
            DifferentiableAt ℝ (fun a ↦ S_true (t.toNNReal, a.toNNReal)) x) ∧
         (∀ t > (0 : ℝ), ∀ x > (0 : ℝ),
            DifferentiableAt ℝ (fun s ↦ deriv (fun a ↦ S_true (s.toNNReal, a.toNNReal)) x) t) ∧
         (∀ t > (0 : ℝ), ∀ x > (0 : ℝ),
            deriv (fun s ↦ deriv (fun a ↦ S_true (s.toNNReal, a.toNNReal)) x) t =
              1 + (S_true (t.toNNReal, x.toNNReal)) ^ 2)) := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hY₀_law, _⟩ :=
    exists_continuous_filteringNoiseSystem 0 0
  obtain ⟨hY₀, _⟩ := toLp_eq_zero_of_gaussianReal_zero hN hY₀_law
  let coeff := constCoeff 0 1 1 1 0 one_ne_zero
  let S_true : ℝ≥0 × ℝ≥0 → ℝ := fun z ↦ ‖signalL2 hN coeff z - bestFilterL2 hN coeff z‖ ^ 2
  have hS_le_11 : S_true (1, 1) ≤ 151 / 160 := error_sq_one_one_le hN hY₀
  have hS_cont : Continuous S_true :=
    ((continuous_signalL2 hN coeff).sub (continuous_bestFilterL2 hN coeff)).norm.pow 2
  refine ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, rfl, hY₀, ?_, ?_⟩
  · have hint : IntegrableOn (fun p ↦ 1 + (S_true (toNNPair p)) ^ 2)
        (sheetRect (1, 1)) posQuadMeasure := by
      have hcont : Continuous (fun p : ℝ × ℝ ↦ 1 + (S_true (toNNPair p)) ^ 2) :=
        continuous_const.add ((hS_cont.comp continuous_toNNPair).pow 2)
      have hicc : IntegrableOn (fun p : ℝ × ℝ ↦ 1 + (S_true (toNNPair p)) ^ 2)
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume :=
        hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [IntegrableOn, posQuadMeasure_restrict_of_subset (sheetRect_subset_posQuad (1, 1))]
      refine hicc.mono_set ?_
      rw [sheetRect_def]
      exact prod_subset_prod_iff.mpr (Or.inl ⟨Ioc_subset_Icc_self, Ioc_subset_Icc_self⟩)
    have h1_int : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (sheetRect (1, 1)) posQuadMeasure :=
      integrableOn_const (posQuadMeasure_sheetRect_ne_top (1, 1))
    have hge1 : (1 : ℝ) ≤
        ∫ p in sheetRect (1, 1), (1 + (S_true (toNNPair p)) ^ 2) ∂posQuadMeasure := by
      have hvol : ∫ _ in sheetRect (1, 1), (1 : ℝ) ∂posQuadMeasure = 1 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
          posQuadMeasure_apply_of_subset (sheetRect_subset_posQuad (1, 1)), volume_sheetRect]
        norm_num
      calc (1 : ℝ) = ∫ _ in sheetRect (1, 1), (1 : ℝ) ∂posQuadMeasure := hvol.symm
        _ ≤ ∫ p in sheetRect (1, 1), (1 + (S_true (toNNPair p)) ^ 2) ∂posQuadMeasure :=
            setIntegral_mono_on h1_int hint (measurableSet_sheetRect (1, 1)) fun p _ ↦ by
              linarith [sq_nonneg (S_true (toNNPair p))]
    linarith
  · rintro ⟨hDx, hDtx, hPDE⟩
    let ε : ℝ := 1 / 320
    have hε0 : 0 < ε := by norm_num [ε]
    have hε1 : ε < 1 := by norm_num [ε]
    let S_r : ℝ → ℝ → ℝ := fun t x ↦ S_true (t.toNNReal, x.toNNReal)
    let F : ℝ → ℝ := fun x ↦ S_r 1 x - S_r ε x
    have hF_cont : ContinuousOn F (Icc ε 1) := by
      have hSr_cont : Continuous (Function.uncurry S_r) :=
        hS_cont.comp (continuous_real_toNNReal.prodMap continuous_real_toNNReal)
      exact ((hSr_cont.comp (continuous_const.prodMk continuous_id)).sub
        (hSr_cont.comp (continuous_const.prodMk continuous_id))).continuousOn
    have hF_deriv : ∀ x ∈ Ioo ε 1,
        HasDerivAt F (deriv (fun a ↦ S_r 1 a) x - deriv (fun a ↦ S_r ε a) x) x := fun x hx ↦
      ((hDx 1 zero_lt_one x (hε0.trans hx.1)).hasDerivAt).sub
        ((hDx ε hε0 x (hε0.trans hx.1)).hasDerivAt)
    obtain ⟨x₀, hx₀, hMVT1⟩ := exists_hasDerivAt_eq_slope F _ hε1 hF_cont hF_deriv
    let H : ℝ → ℝ := fun t ↦ deriv (fun a ↦ S_r t a) x₀
    have hx₀_pos : 0 < x₀ := hε0.trans hx₀.1
    have hH_diff : ∀ t ∈ Icc ε 1, DifferentiableAt ℝ H t := fun t ht ↦
      hDtx t (hε0.trans_le ht.1) x₀ hx₀_pos
    have hH_cont : ContinuousOn H (Icc ε 1) := fun t ht ↦
      (hH_diff t ht).continuousAt.continuousWithinAt
    have hH_deriv : ∀ t ∈ Ioo ε 1, HasDerivAt H (deriv H t) t := fun t hx ↦
      (hH_diff t ⟨hx.1.le, hx.2.le⟩).hasDerivAt
    obtain ⟨t₀, ht₀, hMVT2⟩ := exists_hasDerivAt_eq_slope H _ hε1 hH_cont hH_deriv
    have h1ε_ne : (1 - ε) ≠ 0 := sub_ne_zero.mpr hε1.ne'
    have hΔ1 : F 1 - F ε = (H 1 - H ε) * (1 - ε) := by
      rw [eq_div_iff h1ε_ne] at hMVT1
      exact hMVT1.symm
    have hΔ2 : H 1 - H ε = deriv H t₀ * (1 - ε) := by
      rw [eq_div_iff h1ε_ne] at hMVT2
      exact hMVT2.symm
    have hPDE_t0 : deriv H t₀ = 1 + (S_r t₀ x₀) ^ 2 :=
      hPDE t₀ (hε0.trans ht₀.1) x₀ hx₀_pos
    have hΔ_lb : (1 - ε) ^ 2 ≤ F 1 - F ε := by
      rw [hΔ1, hΔ2, hPDE_t0]
      have h1 : 1 ≤ 1 + (S_r t₀ x₀) ^ 2 := by linarith [sq_nonneg (S_r t₀ x₀)]
      nlinarith [sq_nonneg (1 - ε)]
    have hS_bd (z : ℝ≥0 × ℝ≥0) : 0 ≤ S_true z ∧ S_true z ≤ (z.1 : ℝ) * (z.2 : ℝ) := by
      refine ⟨sq_nonneg _, ?_⟩
      dsimp only [S_true]
      rw [bestFilterL2_error_sq_eq, signalL2_brownianSheet_7_2 hN hY₀, hN.sheet₁.norm_toL2_sq]
      linarith [sq_nonneg ‖bestFilterL2 hN coeff z‖]
    have hS_ee : S_r ε ε ≤ ε ^ 2 := by
      have h := (hS_bd (ε.toNNReal, ε.toNNReal)).2
      simpa [S_r, Real.coe_toNNReal ε hε0.le, sq] using h
    have hS_e1 : 0 ≤ S_r ε 1 := (hS_bd (ε.toNNReal, (1 : ℝ).toNNReal)).1
    have hS_1e : 0 ≤ S_r 1 ε := (hS_bd ((1 : ℝ).toNNReal, ε.toNNReal)).1
    have hS_11 : S_r 1 1 ≤ 151 / 160 := by
      simpa [S_r] using hS_le_11
    have hΔ_ub : F 1 - F ε ≤ 151 / 160 + ε ^ 2 := by
      calc F 1 - F ε = S_r 1 1 - S_r ε 1 - (S_r 1 ε - S_r ε ε) := rfl
        _ ≤ 151 / 160 - 0 - (0 - ε ^ 2) := by gcongr
        _ = 151 / 160 + ε ^ 2 := by ring
    norm_num [ε] at hΔ_lb hΔ_ub
    linarith

private lemma error_sq_ge_three_halves {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hY₀ : Y₀ =ᵐ[P] 0)
    {s a : ℝ≥0} (hs : 2 ≤ (s : ℝ)) (ha : 2 ≤ (a : ℝ)) :
    3 / 2 ≤ ‖signalL2 hN (constCoeff 0 1 1 1 0 one_ne_zero) (s, a) -
      bestFilterL2 hN (constCoeff 0 1 1 1 0 one_ne_zero) (s, a)‖ ^ 2 := by
  let coeff := constCoeff 0 1 1 1 0 one_ne_zero
  let z : ℝ≥0 × ℝ≥0 := (s, a)
  rw [signalL2_brownianSheet_7_2 hN hY₀ z]
  obtain ⟨c₀, f, hf, hrep⟩ := (mem_obsSpanSubmodule_iff hN coeff z _).mp
    (bestFilterL2_mem_obsSpanSubmodule hN coeff z)
  rw [obsWienerInt_eq_add_of_memLp hN coeff hf] at hrep
  let C : Lp ℝ 2 P := c₀ • Lp.const 2 P (1 : ℝ)
  let A : Lp ℝ 2 P := ∫ p in sheetRect z,
    (f p * coeff.G (toNNPair p)) • signalL2 hN coeff (toNNPair p) ∂posQuadMeasure
  let N₂ : Lp ℝ 2 P := sheetWienerInt hN.sheet₂ z (fun p ↦ f p * coeff.D (toNNPair p))
  have hA_eq : A = ∫ p in sheetRect z, f p • hN.sheet₁.toL2 (toNNPair p) ∂posQuadMeasure := by
    refine setIntegral_congr_fun (measurableSet_sheetRect z) fun p _ ↦ ?_
    rw [constCoeff_G_apply, mul_one, signalL2_brownianSheet_7_2 hN hY₀]
  have hN₂_eq : N₂ = sheetWienerInt hN.sheet₂ z f := by
    dsimp only [N₂]; congr 1; ext p; simp [coeff]
  have hW_eq : bestFilterL2 hN coeff z = C + A + N₂ := by
    rw [hrep]; dsimp only [C, A, N₂]; abel
  have hint_A : IntegrableOn (fun p ↦ f p • hN.sheet₁.toL2 (toNNPair p))
      (sheetRect z) posQuadMeasure :=
    integrableOn_sheetRect_smul hf (continuous_sheet₁_toL2 hN.sheet₁)
  have hA_mem : A ∈ closedAffineSpan (fun k : Option (ℝ≥0 × ℝ≥0) ↦ Option.elim k Y₀ B₁) P := by
    rw [hA_eq]
    exact integral_sheetRect_smul_mem_closedSubmodule (isClosed_closedAffineSpan _ P)
      hint_A (sheet₁_toL2_mem_closedAffineSpan hN)
  have hAC_mem : hN.sheet₁.toL2 z - (C + A) ∈
      closedAffineSpan (fun k : Option (ℝ≥0 × ℝ≥0) ↦ Option.elim k Y₀ B₁) P :=
    Submodule.sub_mem _ (sheet₁_toL2_mem_closedAffineSpan hN z)
      (Submodule.add_mem _ (Submodule.smul_mem _ c₀ (const_mem_closedAffineSpan _ 1)) hA_mem)
  have hN₂_mem : N₂ ∈ closedLinearSpanOfLp hN.sheet₂.toL2 :=
    sheetWienerInt_mem_closedLinearSpan hN.sheet₂ z _
  have horth_N₂ : ⟪hN.sheet₁.toL2 z - (C + A), N₂⟫_ℝ = 0 :=
    (indepFun_sheetWiener_of_indep hN hAC_mem hN₂_mem).1
  have hA_orth_1 : ⟪A, Lp.const 2 P (1 : ℝ)⟫_ℝ = 0 := by
    let L : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ (Lp.const 2 P (1 : ℝ))
    rw [hA_eq, real_inner_comm]
    change L (∫ p in sheetRect z, f p • hN.sheet₁.toL2 (toNNPair p) ∂posQuadMeasure) = 0
    rw [← L.integral_comp_comm hint_A]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p _ ↦ ?_
    change ⟪Lp.const 2 P (1 : ℝ), f p • hN.sheet₁.toL2 (toNNPair p)⟫_ℝ = 0
    rw [inner_smul_right, real_inner_comm, inner_sheet₁_const_one hN, mul_zero]
  have horth_C : ⟪hN.sheet₁.toL2 z - A, -C⟫_ℝ = 0 := by
    dsimp only [C]
    rw [inner_neg_right, inner_smul_right, inner_sub_left, inner_sheet₁_const_one hN,
      hA_orth_1, sub_zero, mul_zero, neg_zero]
  have hpyth1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ)
    (hN.sheet₁.toL2 z - (C + A)) (-N₂) (by rw [inner_neg_right, horth_N₂, neg_zero])
  have hpyth2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ)
    (hN.sheet₁.toL2 z - A) (-C) horth_C
  simp only [← sq, norm_neg] at hpyth1 hpyth2
  have hsplit1 : hN.sheet₁.toL2 z - bestFilterL2 hN coeff z =
      (hN.sheet₁.toL2 z - (C + A)) + (-N₂) := by
    rw [hW_eq]; abel
  have hsplit2 : hN.sheet₁.toL2 z - (C + A) = (hN.sheet₁.toL2 z - A) + (-C) := by abel
  have hS_lb : ‖hN.sheet₁.toL2 z - A‖ ^ 2 + ‖N₂‖ ^ 2 ≤
      ‖hN.sheet₁.toL2 z - bestFilterL2 hN coeff z‖ ^ 2 := by
    rw [hsplit1, hpyth1, hsplit2, hpyth2]
    linarith [sq_nonneg ‖C‖]
  have ha0 : 0 < (a : ℝ) := by linarith
  have hs'_nn : 0 ≤ (s : ℝ) - 3 / (a : ℝ) := by
    have hdiv : 3 / (a : ℝ) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ ha0 zero_lt_two]; linarith
    linarith
  let s' : ℝ≥0 := ⟨(s : ℝ) - 3 / (a : ℝ), hs'_nn⟩
  have hs'_le : s' ≤ s := NNReal.coe_le_coe.mp
    (show (s' : ℝ) ≤ s from sub_le_self _ (div_nonneg (by norm_num) ha0.le))
  let X : Lp ℝ 2 P := hN.sheet₁.toL2 (s, a) - hN.sheet₁.toL2 (s', a)
  have hX_norm_sq : ‖X‖ ^ 2 = 3 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hN.sheet₁.norm_toL2_sq,
      hN.sheet₁.norm_toL2_sq, hN.sheet₁.inner_toL2, hN.sheet₁.inner_toL2,
      twoParamSheetCov_def, twoParamSheetCov_def]
    simp only [min_eq_right (NNReal.coe_le_coe.mpr hs'_le),
      min_eq_left (NNReal.coe_le_coe.mpr hs'_le), min_self]
    have hs'_coe : (s' : ℝ) = (s : ℝ) - 3 / (a : ℝ) := rfl
    rw [hs'_coe]
    field_simp [ha0.ne']
    ring
  have hX_norm : ‖X‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg X), hX_norm_sq]
  have hB1_X : ⟪hN.sheet₁.toL2 z, X⟫_ℝ = 3 := by
    rw [inner_sub_right, hN.sheet₁.inner_toL2, hN.sheet₁.inner_toL2, twoParamSheetCov_def,
      twoParamSheetCov_def]
    simp only [z, min_self, min_eq_right (NNReal.coe_le_coe.mpr hs'_le)]
    have hs'_coe : (s' : ℝ) = (s : ℝ) - 3 / (a : ℝ) := rfl
    rw [hs'_coe]
    field_simp [ha0.ne']
    ring
  let kFn : ℝ × ℝ → ℝ := fun p ↦ (p.1 - min p.1 (s' : ℝ)) * p.2
  have hk_mem : MemLp ((sheetRect z).indicator kFn) 2 posQuadMeasure :=
    memLp_indicator_sheetRect_of_bounded z
      ((by fun_prop : Continuous kFn).aestronglyMeasurable.restrict)
      (C := ((s : ℝ) + (s' : ℝ)) * (a : ℝ)) fun p hp ↦ by
        rw [mem_sheetRect] at hp
        rw [abs_mul, abs_of_pos hp.2.1]
        have hmin0 : 0 ≤ min p.1 (s' : ℝ) := le_min hp.1.1.le s'.2
        have hmin_le : min p.1 (s' : ℝ) ≤ (s' : ℝ) := min_le_right _ _
        have h1 : |p.1 - min p.1 (s' : ℝ)| ≤ (s : ℝ) + (s' : ℝ) :=
          (abs_sub _ _).trans (add_le_add
            (by rw [abs_of_pos hp.1.1]; exact hp.1.2)
            (by rw [abs_of_nonneg hmin0]; exact hmin_le))
        exact mul_le_mul h1 hp.2.2 hp.2.1.le (add_nonneg s.2 s'.2)
  let kLp : Lp ℝ 2 posQuadMeasure := sheetRectFuncLp z kFn
  have hk_norm_sq : ‖kLp‖ ^ 2 = 3 := by
    have hk_eq : kLp = hk_mem.toLp ((sheetRect z).indicator kFn) :=
      sheetRectFuncLp_of_memLp hk_mem
    rw [hk_eq, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun p ↦ ⟪(hk_mem.toLp ((sheetRect z).indicator kFn)) p,
        (hk_mem.toLp ((sheetRect z).indicator kFn)) p⟫_ℝ) =ᵐ[posQuadMeasure]
        (sheetRect z).indicator (fun p ↦ (kFn p) ^ 2) := by
      filter_upwards [hk_mem.coeFn_toLp] with p hp
      rw [hp, RCLike.inner_apply, conj_trivial]
      by_cases hmem : p ∈ sheetRect z <;> simp [hmem, sq]
    rw [integral_congr_ae hae, integral_indicator (measurableSet_sheetRect z),
      setIntegral_sheetRect_posQuadMeasure_eq_Icc z]
    have hpol : (fun p : ℝ × ℝ ↦ (kFn p) ^ 2) =
        fun p : ℝ × ℝ ↦ (p.1 - min p.1 (s' : ℝ)) ^ 2 * p.2 ^ 2 := by
      ext p; simp only [kFn]; ring
    have h1u : ∫ u in Icc (0 : ℝ) s, (u - min u (s' : ℝ)) ^ 2 ∂volume =
        ((s : ℝ) - (s' : ℝ)) ^ 3 / 3 := by
      have hint_u : Continuous fun u : ℝ ↦ (u - min u (s' : ℝ)) ^ 2 :=
        (continuous_id.sub (continuous_id.min continuous_const)).pow 2
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (s : ℝ) from s.2),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_u.intervalIntegrable 0 s') (hint_u.intervalIntegrable s' s)]
      have hleft : ∫ u in (0 : ℝ)..s', (u - min u (s' : ℝ)) ^ 2 = 0 := by
        have hcon : EqOn (fun u : ℝ ↦ (u - min u (s' : ℝ)) ^ 2) (fun _ ↦ 0) (uIcc 0 s') := by
          intro u hu
          rw [uIcc_of_le (show (0 : ℝ) ≤ (s' : ℝ) from s'.2)] at hu
          simp [min_eq_left hu.2]
        rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_zero]
      have hright : ∫ u in (s' : ℝ)..s, (u - min u (s' : ℝ)) ^ 2 =
          ((s : ℝ) - (s' : ℝ)) ^ 3 / 3 := by
        have hcon : EqOn (fun u : ℝ ↦ (u - min u (s' : ℝ)) ^ 2)
            (fun u : ℝ ↦ (u - (s' : ℝ)) ^ 2) (uIcc s' s) := by
          intro u hu
          rw [uIcc_of_le (NNReal.coe_le_coe.mpr hs'_le)] at hu
          simp [min_eq_right hu.1]
        rw [intervalIntegral.integral_congr hcon,
          intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ 2) (s' : ℝ),
          sub_self, integral_pow]
        norm_num
      rw [hleft, hright, zero_add]
    have h2v : ∫ v in Icc (0 : ℝ) a, v ^ 2 ∂volume = (a : ℝ) ^ 3 / 3 := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (a : ℝ) from a.2), integral_pow]
      norm_num
    rw [hpol, Measure.volume_eq_prod,
      setIntegral_prod_mul (fun u : ℝ ↦ (u - min u (s' : ℝ)) ^ 2) (fun v : ℝ ↦ v ^ 2),
      h1u, h2v]
    have hs'_coe : (s' : ℝ) = (s : ℝ) - 3 / (a : ℝ) := rfl
    rw [hs'_coe]
    field_simp [ha0.ne']
    ring
  have hk_norm : ‖kLp‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg kLp), hk_norm_sq]
  have hA_X : ⟪A, X⟫_ℝ = ⟪sheetRectFuncLp z f, kLp⟫_ℝ := by
    let L : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ X
    have hA_val : ⟪A, X⟫_ℝ = L A := real_inner_comm X A
    rw [hA_val, hA_eq, ← L.integral_comp_comm hint_A]
    have hcongr : ∫ p in sheetRect z, L (f p • hN.sheet₁.toL2 (toNNPair p)) ∂posQuadMeasure =
        ∫ p in sheetRect z, f p * kFn p ∂posQuadMeasure := by
      refine setIntegral_congr_fun (measurableSet_sheetRect z) fun p hp ↦ ?_
      change ⟪X, f p • hN.sheet₁.toL2 (toNNPair p)⟫_ℝ = f p * kFn p
      rw [inner_smul_right, real_inner_comm]
      congr 1
      rw [inner_sub_right, hN.sheet₁.inner_toL2, hN.sheet₁.inner_toL2,
        twoParamSheetCov_def, twoParamSheetCov_def]
      have hpz := toNNPair_mem_Iic_of_mem_sheetRect hp
      have hcoe := coe_toNNPair_of_mem_sheetRect hp
      rw [min_eq_left (NNReal.coe_le_coe.mpr hpz.1), min_eq_left (NNReal.coe_le_coe.mpr hpz.2),
        hcoe.1, hcoe.2]
      dsimp only [kFn]
      ring
    rw [hcongr, L2.inner_def, ← integral_indicator (measurableSet_sheetRect z)]
    have hfp : (sheetRectFuncLp z f : ℝ × ℝ → ℝ) =ᵐ[posQuadMeasure]
        (sheetRect z).indicator f := by
      rw [sheetRectFuncLp_of_memLp hf]; exact hf.coeFn_toLp
    have hkp : (kLp : ℝ × ℝ → ℝ) =ᵐ[posQuadMeasure] (sheetRect z).indicator kFn := by
      dsimp only [kLp]; rw [sheetRectFuncLp_of_memLp hk_mem]; exact hk_mem.coeFn_toLp
    refine integral_congr_ae ?_
    filter_upwards [hfp, hkp] with p hfp' hkp'
    rw [hfp', hkp', RCLike.inner_apply, conj_trivial]
    by_cases hmem : p ∈ sheetRect z <;> simp [hmem, mul_comm]
  have hr_eq : ‖sheetRectFuncLp z f‖ = ‖N₂‖ := by
    rw [hN₂_eq, sheetWienerInt_def, norm_sheetWienerLI]
  have hAX_le : |⟪A, X⟫_ℝ| ≤ ‖N₂‖ * Real.sqrt 3 := by
    rw [hA_X, ← hk_norm, ← hr_eq]
    exact abs_real_inner_le_norm _ _
  have hBA_le : |⟪hN.sheet₁.toL2 z - A, X⟫_ℝ| ≤ ‖hN.sheet₁.toL2 z - A‖ * Real.sqrt 3 := by
    rw [← hX_norm]
    exact abs_real_inner_le_norm _ _
  have h3_le : 3 ≤ (‖hN.sheet₁.toL2 z - A‖ + ‖N₂‖) * Real.sqrt 3 := by
    have hsplit : 3 = ⟪hN.sheet₁.toL2 z - A, X⟫_ℝ + ⟪A, X⟫_ℝ := by
      rw [inner_sub_left, sub_add_cancel, hB1_X]
    have habs : (3 : ℝ) ≤ |⟪hN.sheet₁.toL2 z - A, X⟫_ℝ| + |⟪A, X⟫_ℝ| := by
      linarith [le_abs_self ⟪hN.sheet₁.toL2 z - A, X⟫_ℝ, le_abs_self ⟪A, X⟫_ℝ]
    linarith
  have hsq_le : 9 ≤ (‖hN.sheet₁.toL2 z - A‖ + ‖N₂‖) ^ 2 * 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h3_le 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h
    linarith
  have hsum_sq : 3 ≤ (‖hN.sheet₁.toL2 z - A‖ + ‖N₂‖) ^ 2 := by linarith
  have h2sum : (‖hN.sheet₁.toL2 z - A‖ + ‖N₂‖) ^ 2 ≤
      2 * (‖hN.sheet₁.toL2 z - A‖ ^ 2 + ‖N₂‖ ^ 2) := by
    nlinarith [sq_nonneg (‖hN.sheet₁.toL2 z - A‖ - ‖N₂‖)]
  have hres : 3 / 2 ≤ ‖hN.sheet₁.toL2 z - bestFilterL2 hN coeff z‖ ^ 2 := by linarith
  exact hres

private lemma inner_residual_sheet₁_7_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hY₀ : Y₀ =ᵐ[P] 0)
    {w : ℝ≥0 × ℝ≥0} (hw : w ≤ (7, 7)) :
    ⟪hN.sheet₁.toL2 w - bestFilterL2 hN (constCoeff 0 1 1 1 0 one_ne_zero) w,
        hN.sheet₁.toL2 (7, 7)⟫_ℝ =
      ‖hN.sheet₁.toL2 w - bestFilterL2 hN (constCoeff 0 1 1 1 0 one_ne_zero) w‖ ^ 2 := by
  let coeff := constCoeff 0 1 1 1 0 one_ne_zero
  let Δ := hN.sheet₁.toL2 (7, 7) - hN.sheet₁.toL2 w
  have hΔ_orth_B1 : ∀ u ≤ w, ⟪Δ, hN.sheet₁.toL2 u⟫_ℝ = 0 := by
    intro u hu
    rw [inner_sub_left, hN.sheet₁.inner_toL2, hN.sheet₁.inner_toL2,
      twoParamSheetCov_def, twoParamSheetCov_def]
    have hu7 : u ≤ (7, 7) := hu.trans hw
    rw [min_eq_right (NNReal.coe_le_coe.mpr hu7.1), min_eq_right (NNReal.coe_le_coe.mpr hu7.2),
      min_eq_right (NNReal.coe_le_coe.mpr hu.1), min_eq_right (NNReal.coe_le_coe.mpr hu.2),
      sub_self]
  have hΔ_mem : Δ ∈ closedAffineSpan (fun k : Option (ℝ≥0 × ℝ≥0) ↦ Option.elim k Y₀ B₁) P :=
    Submodule.sub_mem _ (sheet₁_toL2_mem_closedAffineSpan hN (7, 7))
      (sheet₁_toL2_mem_closedAffineSpan hN w)
  have hΔ_orth_obs (u : ℝ≥0 × ℝ≥0) (hu : u ≤ w) : ⟪Δ, obsL2 hN coeff u⟫_ℝ = 0 := by
    rw [obsL2_brownianSheet_7_2 hN hY₀ u, inner_add_right]
    have hB2_0 : ⟪Δ, hN.sheet₂.toL2 u⟫_ℝ = 0 :=
      (indepFun_sheetWiener_of_indep hN hΔ_mem (sheet₂_toL2_mem_closedLinearSpan hN u)).1
    have hint := integrableOn_driftIntLp_of_continuous_bounded (f := fun _ ↦ (1 : ℝ))
      measurable_const (M := 1) (fun _ ↦ by norm_num) (continuous_sheet₁_toL2 hN.sheet₁) u
    have hdrift_0 : ⟪Δ, driftIntLp (fun _ ↦ 1) hN.sheet₁.toL2 u⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_driftIntLp hint]
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
      have hp_le : toNNPair p ≤ w := (toNNPair_mem_Iic_of_mem_sheetRect hp).trans hu
      rw [one_mul, real_inner_comm, hΔ_orth_B1 _ hp_le]
    rw [hdrift_0, hB2_0, add_zero]
  have hΔ_orth_1 : ⟪Δ, Lp.const 2 P (1 : ℝ)⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_sheet₁_const_one hN, inner_sheet₁_const_one hN, sub_self]
  let K : Submodule ℝ (Lp ℝ 2 P) :=
    { carrier := { V | ⟪Δ, V⟫_ℝ = 0 }
      zero_mem' := inner_zero_right Δ
      add_mem' ha hb := by change ⟪Δ, _ + _⟫_ℝ = 0; rw [inner_add_right, ha, hb, add_zero]
      smul_mem' c a ha := by change ⟪Δ, c • a⟫_ℝ = 0; rw [inner_smul_right, ha, mul_zero] }
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 P)) :=
    isClosed_eq (continuous_inner.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hsub : obsSpanSubmodule hN coeff w ≤ K := by
    rw [obsSpanSubmodule_def, closedAffineSpan_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK_closed
    rintro f (hf | ⟨⟨u, hu⟩, hfu⟩)
    · have h1 : f = Lp.const 2 P (1 : ℝ) := Lp.ext (hf.trans (Lp.coeFn_const 2 P (1 : ℝ)).symm)
      rw [h1]; exact hΔ_orth_1
    · have hobs : f = obsL2 hN coeff u :=
        Lp.ext (hfu.trans (Eventually.of_forall fun ω ↦ obsProc_apply hN coeff u ω))
      rw [hobs]; exact hΔ_orth_obs u hu
  have hΔ_hat : ⟪Δ, bestFilterL2 hN coeff w⟫_ℝ = 0 :=
    hsub (bestFilterL2_mem_obsSpanSubmodule hN coeff w)
  have hΔ_res : ⟪Δ, hN.sheet₁.toL2 w - bestFilterL2 hN coeff w⟫_ℝ = 0 := by
    rw [inner_sub_right, hΔ_orth_B1 w le_rfl, hΔ_hat, sub_self]
  have h77_eq : ⟪hN.sheet₁.toL2 w - bestFilterL2 hN coeff w, hN.sheet₁.toL2 (7, 7)⟫_ℝ =
      ⟪hN.sheet₁.toL2 w - bestFilterL2 hN coeff w, hN.sheet₁.toL2 w⟫_ℝ := by
    have heq : hN.sheet₁.toL2 (7, 7) = hN.sheet₁.toL2 w + Δ := by dsimp only [Δ]; abel
    rw [heq, inner_add_right, real_inner_comm Δ (hN.sheet₁.toL2 w - bestFilterL2 hN coeff w),
      hΔ_res, add_zero]
  have hhat_orth :
      ⟪hN.sheet₁.toL2 w - bestFilterL2 hN coeff w, bestFilterL2 hN coeff w⟫_ℝ = 0 := by
    rw [← signalL2_brownianSheet_7_2 hN hY₀ w]
    exact bestFilterL2_inner_eq_zero hN coeff w (bestFilterL2_mem_obsSpanSubmodule hN coeff w)
  have heq_B1 : hN.sheet₁.toL2 w = (hN.sheet₁.toL2 w - bestFilterL2 hN coeff w) +
      bestFilterL2 hN coeff w := by abel
  rw [h77_eq]
  conv_lhs => rhs; rw [heq_B1]
  rw [inner_add_right, real_inner_self_eq_norm_sq, hhat_orth, add_zero]

/-- Counterexample to the filtering SDE for zero initial signal and constant coefficients
`F = 0`, `C = D = G = 1`, `U₀ = 0`: the optimal filter at `(7, 7)` strictly differs from the
claimed drift-plus-innovation integral driven by the conditional error variance. -/
theorem refute_brownianSheet_sde_7_2 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constCoeff 0 1 1 1 0 one_ne_zero ∧
      Y₀ =ᵐ[P] 0 ∧
      let S_true : ℝ≥0 × ℝ≥0 → ℝ := fun z ↦ ‖signalL2 hN coeff z - bestFilterL2 hN coeff z‖ ^ 2
      bestFilterL2 hN coeff (7, 7) ≠
        -driftIntLp S_true (bestFilterL2 hN coeff) (7, 7) +
          obsWienerInt hN coeff (7, 7) (fun p ↦ S_true (toNNPair p)) := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hY₀_law, _⟩ :=
    exists_continuous_filteringNoiseSystem 0 0
  obtain ⟨hY₀, _⟩ := toLp_eq_zero_of_gaussianReal_zero hN hY₀_law
  let coeff := constCoeff 0 1 1 1 0 one_ne_zero
  let S_true : ℝ≥0 × ℝ≥0 → ℝ := fun z ↦ ‖signalL2 hN coeff z - bestFilterL2 hN coeff z‖ ^ 2
  have hS_cont : Continuous S_true :=
    ((continuous_signalL2 hN coeff).sub (continuous_bestFilterL2 hN coeff)).norm.pow 2
  refine ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, rfl, hY₀, fun heq ↦ ?_⟩
  have hcomp7 : IsCompact (Icc (0 : ℝ≥0 × ℝ≥0) (7, 7)) := by
    have : Icc (0 : ℝ≥0 × ℝ≥0) (7, 7) = Icc 0 7 ×ˢ Icc 0 7 := by ext u; simp [Prod.le_def]
    rw [this]; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_S, hM_S⟩ := hcomp7.exists_bound_of_continuousOn hS_cont.continuousOn
  have hS_bd : ∀ u ≤ (7, 7), |S_true u| ≤ M_S := fun u hu ↦ by
    simpa [Real.norm_eq_abs] using hM_S u ⟨⟨bot_le, bot_le⟩, hu⟩
  have hS_mem : MemLp ((sheetRect (7, 7)).indicator fun p ↦ S_true (toNNPair p))
      2 posQuadMeasure :=
    memLp_indicator_sheetRect_of_bounded (7, 7)
      ((hS_cont.comp continuous_toNNPair).aestronglyMeasurable.restrict)
      fun p hp ↦ hS_bd _ (toNNPair_mem_Iic_of_mem_sheetRect hp)
  have hobs_eq := obsWienerInt_eq_add_of_memLp hN coeff hS_mem
  have hobs_drift : (∫ p in sheetRect (7, 7), (S_true (toNNPair p) * coeff.G (toNNPair p)) •
      signalL2 hN coeff (toNNPair p) ∂posQuadMeasure) =
      driftIntLp S_true (signalL2 hN coeff) (7, 7) := by
    rw [driftIntLp_def]
    refine setIntegral_congr_fun (measurableSet_sheetRect (7, 7)) fun p _ ↦ ?_
    rw [constCoeff_G_apply, mul_one]
  have hint_S (Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P) (hY : Continuous Y) :
      IntegrableOn (fun p ↦ S_true (toNNPair p) • Y (toNNPair p))
        (sheetRect (7, 7)) posQuadMeasure := by
    obtain ⟨C, hC⟩ := hcomp7.exists_bound_of_continuousOn hY.continuousOn
    exact integrableOn_driftIntLp_of_continuous hS_cont.measurable hY (7, 7) hS_bd
      fun u hu ↦ by simpa using hC u ⟨⟨bot_le, bot_le⟩, hu⟩
  have hRHS_eq : -driftIntLp S_true (bestFilterL2 hN coeff) (7, 7) +
      obsWienerInt hN coeff (7, 7) (fun p ↦ S_true (toNNPair p)) =
      driftIntLp S_true (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) (7, 7) +
        sheetWienerInt hN.sheet₂ (7, 7) (fun p ↦ S_true (toNNPair p) * coeff.D (toNNPair p)) := by
    rw [hobs_eq, hobs_drift, ← driftIntLp_sub S_true (7, 7)
      (hint_S _ (continuous_signalL2 hN coeff))
      (hint_S _ (continuous_bestFilterL2 hN coeff))]
    abel
  have hB2_0 :
      ⟪sheetWienerInt hN.sheet₂ (7, 7) (fun p ↦ S_true (toNNPair p) * coeff.D (toNNPair p)),
        hN.sheet₁.toL2 (7, 7)⟫_ℝ = 0 := by
    rw [real_inner_comm, ← signalL2_brownianSheet_7_2 hN hY₀ (7, 7)]
    exact (inner_signalL2_sheetWienerInt_eq_zero hN coeff (7, 7) (7, 7) _).1
  have hint_res : IntegrableOn (fun p ↦ S_true (toNNPair p) •
      (signalL2 hN coeff (toNNPair p) - bestFilterL2 hN coeff (toNNPair p)))
      (sheetRect (7, 7)) posQuadMeasure :=
    hint_S (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w)
      ((continuous_signalL2 hN coeff).sub (continuous_bestFilterL2 hN coeff))
  have hRHS_in : ⟪-driftIntLp S_true (bestFilterL2 hN coeff) (7, 7) +
        obsWienerInt hN coeff (7, 7) (fun p ↦ S_true (toNNPair p)),
      hN.sheet₁.toL2 (7, 7)⟫_ℝ =
      ∫ p in sheetRect (7, 7), (S_true (toNNPair p)) ^ 2 ∂posQuadMeasure := by
    rw [hRHS_eq, inner_add_left, hB2_0, add_zero, inner_driftIntLp hint_res]
    refine setIntegral_congr_fun (measurableSet_sheetRect (7, 7)) fun p hp ↦ ?_
    have hp_le := toNNPair_mem_Iic_of_mem_sheetRect hp
    rw [signalL2_brownianSheet_7_2 hN hY₀ (toNNPair p), inner_residual_sheet₁_7_7 hN hY₀ hp_le,
      ← signalL2_brownianSheet_7_2 hN hY₀ (toNNPair p)]
    dsimp only [S_true]
    ring
  have hRHS_lb : 225 / 4 ≤
      ∫ p in sheetRect (7, 7), (S_true (toNNPair p)) ^ 2 ∂posQuadMeasure := by
    let box : Set (ℝ × ℝ) := Icc (2 : ℝ) 7 ×ˢ Icc (2 : ℝ) 7
    have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
    have hbox_sub : box ⊆ sheetRect (7, 7) := by
      rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      rw [mem_sheetRect]
      exact ⟨⟨by linarith, by simpa using hx2⟩, ⟨by linarith, by simpa using hy2⟩⟩
    have hint_box : IntegrableOn (fun _ : ℝ × ℝ ↦ (9 / 4 : ℝ)) box posQuadMeasure := by
      rw [IntegrableOn,
        posQuadMeasure_restrict_of_subset (hbox_sub.trans (sheetRect_subset_posQuad _))]
      exact continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hint_sq : IntegrableOn (fun p ↦ (S_true (toNNPair p)) ^ 2)
        (sheetRect (7, 7)) posQuadMeasure := by
      have hcont : Continuous fun p : ℝ × ℝ ↦ (S_true (toNNPair p)) ^ 2 :=
        (hS_cont.comp continuous_toNNPair).pow 2
      have hicc : IntegrableOn (fun p : ℝ × ℝ ↦ (S_true (toNNPair p)) ^ 2)
          (Icc (0 : ℝ) 7 ×ˢ Icc (0 : ℝ) 7) volume :=
        hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [IntegrableOn, posQuadMeasure_restrict_of_subset (sheetRect_subset_posQuad _)]
      refine hicc.mono_set ?_
      rw [sheetRect_def]
      exact prod_subset_prod_iff.mpr (Or.inl ⟨Ioc_subset_Icc_self, Ioc_subset_Icc_self⟩)
    have h1 : (225 / 4 : ℝ) = ∫ _ in box, (9 / 4 : ℝ) ∂posQuadMeasure := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def,
        posQuadMeasure_apply_of_subset (hbox_sub.trans (sheetRect_subset_posQuad _))]
      have hvol : volume box = ENNReal.ofReal 25 := by
        dsimp only [box]
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [hvol]
      norm_num
    have h2 : ∫ _ in box, (9 / 4 : ℝ) ∂posQuadMeasure ≤
        ∫ p in box, (S_true (toNNPair p)) ^ 2 ∂posQuadMeasure := by
      refine setIntegral_mono_on hint_box (hint_sq.mono_set hbox_sub) hbox_meas fun p hp ↦ ?_
      have hs2 : 2 ≤ ((toNNPair p).1 : ℝ) := by
        rw [toNNPair_def, Real.coe_toNNReal p.1 (by linarith [hp.1.1])]; exact hp.1.1
      have ha2 : 2 ≤ ((toNNPair p).2 : ℝ) := by
        rw [toNNPair_def, Real.coe_toNNReal p.2 (by linarith [hp.2.1])]; exact hp.2.1
      have hge := error_sq_ge_three_halves hN hY₀ hs2 ha2
      have hsq : (3 / 2 : ℝ) ^ 2 ≤ (S_true (toNNPair p)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hge 2
      linarith
    have h3 : ∫ p in box, (S_true (toNNPair p)) ^ 2 ∂posQuadMeasure ≤
        ∫ p in sheetRect (7, 7), (S_true (toNNPair p)) ^ 2 ∂posQuadMeasure :=
      setIntegral_mono_set hint_sq (ae_of_all _ fun p ↦ sq_nonneg _)
        (Eventually.of_forall fun p hp ↦ hbox_sub hp)
    linarith
  have hLHS_in : ⟪bestFilterL2 hN coeff (7, 7), hN.sheet₁.toL2 (7, 7)⟫_ℝ =
      ‖bestFilterL2 hN coeff (7, 7)‖ ^ 2 := by
    have horth : ⟪signalL2 hN coeff (7, 7) - bestFilterL2 hN coeff (7, 7),
        bestFilterL2 hN coeff (7, 7)⟫_ℝ = 0 :=
      bestFilterL2_inner_eq_zero hN coeff (7, 7)
        (bestFilterL2_mem_obsSpanSubmodule hN coeff (7, 7))
    rw [signalL2_brownianSheet_7_2 hN hY₀ (7, 7), inner_sub_left, sub_eq_zero] at horth
    rw [real_inner_comm, horth, real_inner_self_eq_norm_sq]
  have hLHS_ub : ‖bestFilterL2 hN coeff (7, 7)‖ ^ 2 ≤ 49 := by
    have hpyth := bestFilterL2_error_sq_eq hN coeff (7, 7)
    rw [signalL2_brownianSheet_7_2 hN hY₀ (7, 7), hN.sheet₁.norm_toL2_sq] at hpyth
    norm_num at hpyth
    linarith [sq_nonneg ‖hN.sheet₁.toL2 (7, 7) - bestFilterL2 hN coeff (7, 7)‖]
  have hin_eq := congrArg (fun V ↦ ⟪V, hN.sheet₁.toL2 (7, 7)⟫_ℝ) heq
  rw [hLHS_in, hRHS_in] at hin_eq
  linarith

end BrownianSheetSection72Refutations

end Papers.arxiv_2407_06386
