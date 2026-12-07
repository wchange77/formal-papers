module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19992.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Erratum #3 Continuous Forcing and Dirichlet–Robin Spectral Basis

Constructs the two-agent symmetric system `erratum3Params`, homogeneous Dirichlet–Robin eigenmodes
`drMode c hc n` solving $\omega\cos\omega + c\sin\omega = 0$ (used both at $c = 1$ for
$\mathcal{A}$ and at $c = 2$ for $\mathcal{A}_{\mathrm{ref}}$), spectral overlap and operator
adjoint identities, and the continuous forcing `erratum3Forcing` in $C(\overline{Q}_\infty)$ for
`Papers.arxiv_2605_19992.WellPosednessErrata`.
-/

public section
noncomputable section
open Filter MeasureTheory Set TauCeti.Semigroups
open scoped InnerProductSpace Topology
namespace Papers.arxiv_2605_19992

/-! ### Section 1: Symmetric Erratum #3 parameters and compatibility -/

/-- Symmetric two-agent parameters ($N = 2$, $\alpha = 1$, $\lambda = 1$, $l = 2$,
$k_0 = k_1 = 1$) used in the $C(\overline{Q}_\infty)$ and Section 4 counterexamples. -/
def erratum3Params : MASParams 2 :=
  { α := 1, lam := 1, l := 2, k := ![1, 1]
    α_pos := zero_lt_one, lam_pos := zero_lt_one, l_pos := by norm_num
    k_pos := fun i ↦ by fin_cases i <;> norm_num, k_lt_l := fun i ↦ by fin_cases i <;> norm_num }

@[simp] theorem erratum3Params_α : erratum3Params.α = 1 := by unfold erratum3Params; rfl
@[simp] theorem erratum3Params_lam : erratum3Params.lam = 1 := by unfold erratum3Params; rfl
@[simp] theorem erratum3Params_l : erratum3Params.l = 2 := by unfold erratum3Params; rfl
@[simp] theorem erratum3Params_k (i : Fin 2) : erratum3Params.k i = 1 := by
  unfold erratum3Params; fin_cases i <;> rfl

/-- Zero initial and boundary inputs satisfy compatibility conditions for `erratum3Params`. -/
theorem erratum3_compatibility :
    SatisfiesCompatibilityConditions erratum3Params 0 0 0 0 0 0 0 0 := by
  have h0 : ∀ j : Fin 2, trackingErrorInit (0 : Fin 2 → ℝ → ℝ) 0 j = 0 := fun j ↦ by
    ext x; simp [trackingErrorInit_def]
  exact ⟨fun _ ↦ by simp [trackingErrorInit_def], fun i ↦ by simp [h0],
    rfl, by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-! ### Section 2: Parameterized homogeneous Dirichlet–Robin eigenmodes -/

private lemma exists_drFreq (c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∃ ω ∈ Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (((n + 1 : ℕ) : ℝ) * Real.pi),
      ω * Real.cos ω + c * Real.sin ω = 0 := by
  let a := (n : ℝ) * Real.pi + Real.pi / 2
  let b := ((n + 1 : ℕ) : ℝ) * Real.pi
  let φ : ℝ → ℝ := fun ω ↦ (-1 : ℝ) ^ n * (ω * Real.cos ω + c * Real.sin ω)
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have ha : φ a = c := by
    dsimp only [φ, a]
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_nat_mul_pi,
      Real.cos_nat_mul_pi]
    rw [neg_zero, mul_zero, zero_add,
      show (-1 : ℝ) ^ n * (c * (-1) ^ n) = c * ((-1) ^ n * (-1) ^ n) by ring, hsq, mul_one]
  have hb : φ b < 0 := by
    dsimp only [φ, b]
    rw [Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, pow_succ]
    rw [show (-1 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) * Real.pi * ((-1 : ℝ) ^ n * -1) + c * 0) =
      -(((n + 1 : ℕ) : ℝ) * Real.pi) * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) by ring, hsq]
    linarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * Real.pi by positivity]
  have hmem : (0 : ℝ) ∈ φ '' Ioo a b := intermediate_value_Ioo'
    (by dsimp only [a, b]; push_cast; linarith [Real.pi_pos])
    (Continuous.continuousOn (by dsimp only [φ]; fun_prop)) ⟨hb, by linarith⟩
  obtain ⟨ω, hω, h0⟩ := hmem
  exact ⟨ω, hω, (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n (by norm_num))⟩

/-- Eigenfrequency $\omega_n \in (n\pi + \pi/2, (n+1)\pi)$ solving
$\omega_n\cos\omega_n + c\sin\omega_n = 0$. -/
def drFreq (c : ℝ) (hc : 0 < c) (n : ℕ) : ℝ := (exists_drFreq c hc n).choose

/-- Eigenvalue $\lambda_n = \omega_n^2 + 1$ of $-\partial_{xx} + 1$. -/
def drEigVal (c : ℝ) (hc : 0 < c) (n : ℕ) : ℝ := drFreq c hc n ^ 2 + 1

theorem drEigVal_def (c : ℝ) (hc : 0 < c) (n : ℕ) :
    drEigVal c hc n = drFreq c hc n ^ 2 + 1 := by unfold drEigVal; rfl

theorem drFreq_mem (c : ℝ) (hc : 0 < c) (n : ℕ) : drFreq c hc n ∈
    Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (((n + 1 : ℕ) : ℝ) * Real.pi) :=
  (exists_drFreq c hc n).choose_spec.1

theorem drFreq_eq (c : ℝ) (hc : 0 < c) (n : ℕ) :
    drFreq c hc n * Real.cos (drFreq c hc n) + c * Real.sin (drFreq c hc n) = 0 :=
  (exists_drFreq c hc n).choose_spec.2

theorem drFreq_gt_one (c : ℝ) (hc : 0 < c) (n : ℕ) : 1 < drFreq c hc n := by
  have := (drFreq_mem c hc n).1
  linarith [mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le, Real.two_le_pi]

theorem drEigVal_strictMono (c : ℝ) (hc : 0 < c) : StrictMono (drEigVal c hc) := by
  have hω : StrictMono (drFreq c hc) := strictMono_nat_of_lt_succ fun n ↦ by
    linarith [(drFreq_mem c hc n).2, (drFreq_mem c hc (n + 1)).1, Real.pi_pos]
  intro a b hab
  have ha := drFreq_gt_one c hc a
  have hab' := hω hab
  rw [drEigVal_def, drEigVal_def]
  nlinarith

private lemma sin_mul_sq_integral_bounds (c : ℝ) (hc : 0 < c) (n : ℕ) :
    1 / 4 < (∫ x in (0 : ℝ)..1, Real.sin (drFreq c hc n * x) ^ 2) ∧
      (∫ x in (0 : ℝ)..1, Real.sin (drFreq c hc n * x) ^ 2) < 3 / 4 := by
  have hω := drFreq_gt_one c hc n
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun y ↦ y / 2 - Real.sin (2 * drFreq c hc n * y) / (4 * drFreq c hc n))
      (Real.sin (drFreq c hc n * x) ^ 2) x := fun x _ ↦ by
    refine (((hasDerivAt_id' x).div_const 2).sub (((hasDerivAt_id' x).const_mul
      (2 * drFreq c hc n)).sin.div_const (4 * drFreq c hc n))).congr_deriv ?_
    rw [show 2 * drFreq c hc n * x = 2 * (drFreq c hc n * x) by ring, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (drFreq c hc n * x); field_simp [hω.ne']; linarith
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable
      0 1)
  simp only [zero_div, mul_zero, Real.sin_zero, sub_zero, mul_one] at heq
  have hbd := abs_le.mp (Real.abs_sin_le_one (2 * drFreq c hc n))
  rw [heq]; constructor <;> linarith [(div_lt_iff₀ (by linarith)).mpr (by linarith :
    Real.sin (2 * drFreq c hc n) < 1 / 4 * (4 * drFreq c hc n)),
    (lt_div_iff₀ (by linarith)).mpr (by linarith :
      -(1 / 4 : ℝ) * (4 * drFreq c hc n) < Real.sin (2 * drFreq c hc n))]

/-- $L^2(0, 1)$-normalization constant for the $n$-th Dirichlet–Robin eigenfunction. -/
def drNorm (c : ℝ) (hc : 0 < c) (n : ℕ) : ℝ :=
  1 / Real.sqrt (∫ y in (0 : ℝ)..1, Real.sin (drFreq c hc n * y) ^ 2)

/-- $L^2(0, 1)$-normalized $n$-th Dirichlet–Robin eigenfunction on $[0, 1]$. -/
def drMode (c : ℝ) (hc : 0 < c) (n : ℕ) (x : ℝ) : ℝ :=
  drNorm c hc n * Real.sin (drFreq c hc n * x)

theorem drNorm_def (c : ℝ) (hc : 0 < c) (n : ℕ) : drNorm c hc n =
    1 / Real.sqrt (∫ y in (0 : ℝ)..1, Real.sin (drFreq c hc n * y) ^ 2) := by
  unfold drNorm; rfl

theorem drMode_def (c : ℝ) (hc : 0 < c) (n : ℕ) (x : ℝ) :
    drMode c hc n x = drNorm c hc n * Real.sin (drFreq c hc n * x) := by
  unfold drMode; rfl

theorem drNorm_bounds (c : ℝ) (hc : 0 < c) (n : ℕ) :
    1 < drNorm c hc n ∧ drNorm c hc n < 2 := by
  have hb := sin_mul_sq_integral_bounds c hc n
  have hlo : 1 / 2 < Real.sqrt (∫ y in (0 : ℝ)..1, Real.sin (drFreq c hc n * y) ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) hb.1
  have hhi : Real.sqrt (∫ y in (0 : ℝ)..1, Real.sin (drFreq c hc n * y) ^ 2) < 1 :=
    (Real.sqrt_lt_sqrt (by linarith [hb.1]) (by linarith [hb.2] :
      (∫ y in (0 : ℝ)..1, Real.sin (drFreq c hc n * y) ^ 2) < 1)).trans_eq Real.sqrt_one
  rw [drNorm_def]
  exact ⟨(one_lt_div (by linarith)).mpr hhi, (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

theorem abs_drMode_le (c : ℝ) (hc : 0 < c) (n : ℕ) (x : ℝ) : |drMode c hc n x| ≤ 2 := by
  have hnb := drNorm_bounds c hc n
  rw [drMode_def, abs_mul, abs_of_pos (zero_lt_one.trans hnb.1)]
  nlinarith [Real.abs_sin_le_one (drFreq c hc n * x), hnb.2]

theorem hasDerivAt_drMode (c : ℝ) (hc : 0 < c) (n : ℕ) (x : ℝ) : HasDerivAt (drMode c hc n)
    (drNorm c hc n * drFreq c hc n * Real.cos (drFreq c hc n * x)) x := by
  rw [show drMode c hc n = fun y ↦ drNorm c hc n * Real.sin (drFreq c hc n * y) from
    funext (drMode_def c hc n)]
  exact ((((hasDerivAt_id' x).const_mul (drFreq c hc n)).sin).const_mul
    (drNorm c hc n)).congr_deriv (by ring)

theorem hasDerivAt_deriv_drMode (c : ℝ) (hc : 0 < c) (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (drMode c hc n)) (-(drFreq c hc n ^ 2) * drMode c hc n x) x := by
  rw [show deriv (drMode c hc n) = _ from funext fun y ↦ (hasDerivAt_drMode c hc n y).deriv]
  exact ((((hasDerivAt_id' x).const_mul (drFreq c hc n)).cos).const_mul
    (drNorm c hc n * drFreq c hc n)).congr_deriv (by rw [drMode_def]; ring)

theorem drMode_deriv_one (c : ℝ) (hc : 0 < c) (n : ℕ) :
    deriv (drMode c hc n) 1 = -c * drMode c hc n 1 := by
  rw [(hasDerivAt_drMode c hc n 1).deriv, drMode_def]
  rw [mul_one, mul_assoc, show drFreq c hc n * Real.cos (drFreq c hc n) =
    -c * Real.sin (drFreq c hc n) by linarith [drFreq_eq c hc n]]; ring

theorem continuous_drMode (c : ℝ) (hc : 0 < c) (n : ℕ) : Continuous (drMode c hc n) := by
  rw [show drMode c hc n = fun x ↦ drNorm c hc n * Real.sin (drFreq c hc n * x) from
    funext (drMode_def c hc n)]
  exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

private lemma integral_mul_eq_scalarL2_inner {f g : ℝ → ℝ} {u v : ScalarL2}
    (hf : f =ᵐ[volume.restrict (interval01 : Set ℝ)] u)
    (hg : g =ᵐ[volume.restrict (interval01 : Set ℝ)] v) :
    (∫ t in (0 : ℝ)..1, f t * g t) = ⟪u, v⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae <| hf.mp <| hg.mono fun _ hgt hft ↦ by
    simp [hft, hgt, RCLike.inner_apply, mul_comm]

theorem norm_toScalarL2_drMode (c : ℝ) (hc : 0 < c) (n : ℕ) :
    ‖toScalarL2 (drMode c hc n)‖ = 1 := by
  have hcont : ContinuousOn (drMode c hc n) (Icc 0 1) := (continuous_drMode c hc n).continuousOn
  have hsq : ‖toScalarL2 (drMode c hc n)‖ ^ 2 = 1 := by
    let I := ∫ y in (0 : ℝ)..1, Real.sin (drFreq c hc n * y) ^ 2
    have hI : 0 < I := by linarith [(sin_mul_sq_integral_bounds c hc n).1]
    rw [← real_inner_self_eq_norm_sq, ← integral_mul_eq_scalarL2_inner
      (toScalarL2_ae_eq hcont).symm (toScalarL2_ae_eq hcont).symm,
      show (fun t ↦ drMode c hc n t * drMode c hc n t) =
        fun t ↦ (1 / I) * Real.sin (drFreq c hc n * t) ^ 2 from funext fun t ↦ by
        rw [drMode_def, drNorm_def]
        rw [show (1 / Real.sqrt I * Real.sin (drFreq c hc n * t)) *
          (1 / Real.sqrt I * Real.sin (drFreq c hc n * t)) =
          (1 / (Real.sqrt I * Real.sqrt I)) * Real.sin (drFreq c hc n * t) ^ 2 by ring,
          Real.mul_self_sqrt hI.le],
      intervalIntegral.integral_const_mul, one_div_mul_cancel hI.ne']
  nlinarith [norm_nonneg (toScalarL2 (drMode c hc n))]

theorem inner_toScalarL2_drMode_eq_zero (c : ℝ) (hc : 0 < c) {a b : ℕ} (hab : a ≠ b) :
    ⟪toScalarL2 (drMode c hc a), toScalarL2 (drMode c hc b)⟫_ℝ = 0 := by
  let W : ℝ → ℝ := fun x ↦
    deriv (drMode c hc a) x * drMode c hc b x - drMode c hc a x * deriv (drMode c hc b) x
  have hW' : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt W
      (-(drEigVal c hc a - drEigVal c hc b) * (drMode c hc a x * drMode c hc b x)) x :=
    fun x _ ↦ ((hasDerivAt_deriv_drMode c hc a x).mul (hasDerivAt_drMode c hc b x) |>.sub
      ((hasDerivAt_drMode c hc a x).mul (hasDerivAt_deriv_drMode c hc b x))).congr_deriv (by
        rw [(hasDerivAt_drMode c hc a x).deriv, (hasDerivAt_drMode c hc b x).deriv]
        rw [drEigVal_def, drEigVal_def]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hW'
    ((continuous_const.mul ((continuous_drMode c hc a).mul
      (continuous_drMode c hc b))).intervalIntegrable 0 1)
  have hW0 : W 0 = 0 := by dsimp only [W]; rw [drMode_def, drMode_def]; simp
  have hW1 : W 1 = 0 := by
    dsimp only [W]; rw [drMode_deriv_one c hc a, drMode_deriv_one c hc b]; ring
  rw [hW1, hW0, sub_zero, intervalIntegral.integral_const_mul] at hftc
  rw [← integral_mul_eq_scalarL2_inner
    (toScalarL2_ae_eq (continuous_drMode c hc a).continuousOn).symm
    (toScalarL2_ae_eq (continuous_drMode c hc b).continuousOn).symm]
  exact (mul_eq_zero.mp (by linarith)).resolve_left
    (sub_ne_zero.mpr ((drEigVal_strictMono c hc).injective.ne hab))

/-- Exact IBP inner-product overlap between modes solving $\omega\cos\omega + c_1\sin\omega = 0$
and $\nu\cos\nu + c_2\sin\nu = 0$. -/
theorem inner_toScalarL2_drMode_diff (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (m n : ℕ)
    (hne : drFreq c₂ hc₂ n ≠ drFreq c₁ hc₁ m) :
    ⟪toScalarL2 (drMode c₁ hc₁ m), toScalarL2 (drMode c₂ hc₂ n)⟫_ℝ =
      drNorm c₁ hc₁ m * drNorm c₂ hc₂ n * (c₂ - c₁) * Real.sin (drFreq c₁ hc₁ m) *
        Real.sin (drFreq c₂ hc₂ n) / (drFreq c₂ hc₂ n ^ 2 - drFreq c₁ hc₁ m ^ 2) := by
  let ω := drFreq c₁ hc₁ m; let ν := drFreq c₂ hc₂ n
  let W : ℝ → ℝ := fun x ↦
    deriv (drMode c₁ hc₁ m) x * drMode c₂ hc₂ n x - drMode c₁ hc₁ m x * deriv (drMode c₂ hc₂ n) x
  have hW' : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt W
      ((ν ^ 2 - ω ^ 2) * (drMode c₁ hc₁ m x * drMode c₂ hc₂ n x)) x := fun x _ ↦
    ((hasDerivAt_deriv_drMode c₁ hc₁ m x).mul (hasDerivAt_drMode c₂ hc₂ n x) |>.sub
      ((hasDerivAt_drMode c₁ hc₁ m x).mul (hasDerivAt_deriv_drMode c₂ hc₂ n x))).congr_deriv
      (by rw [(hasDerivAt_drMode c₁ hc₁ m x).deriv, (hasDerivAt_drMode c₂ hc₂ n x).deriv]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hW'
    ((continuous_const.mul ((continuous_drMode c₁ hc₁ m).mul
      (continuous_drMode c₂ hc₂ n))).intervalIntegrable 0 1)
  have hW0 : W 0 = 0 := by dsimp only [W]; rw [drMode_def, drMode_def]; simp
  have hW1 : W 1 = drNorm c₁ hc₁ m * drNorm c₂ hc₂ n * (c₂ - c₁) * Real.sin ω * Real.sin ν := by
    dsimp only [W]
    rw [drMode_deriv_one c₁ hc₁ m, drMode_deriv_one c₂ hc₂ n, drMode_def, drMode_def,
      mul_one, mul_one]
    dsimp only [ω, ν]; ring
  rw [hW0, sub_zero, hW1, intervalIntegral.integral_const_mul] at hftc
  have hne_sq : ν ^ 2 - ω ^ 2 ≠ 0 := by
    have hω := drFreq_gt_one c₁ hc₁ m; have hν := drFreq_gt_one c₂ hc₂ n
    have hpos : 0 < ν + ω := by linarith
    rw [show ν ^ 2 - ω ^ 2 = (ν - ω) * (ν + ω) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hne) hpos.ne'
  rw [← integral_mul_eq_scalarL2_inner
    (toScalarL2_ae_eq (continuous_drMode c₁ hc₁ m).continuousOn).symm
    (toScalarL2_ae_eq (continuous_drMode c₂ hc₂ n).continuousOn).symm]
  exact eq_div_of_mul_eq hne_sq (by rw [mul_comm, hftc])

theorem drFreq_one_lt_drFreq_two (n : ℕ) :
    drFreq 1 zero_lt_one n < drFreq 2 two_pos n := by
  let a := (n : ℝ) * Real.pi + Real.pi / 2
  let b := ((n + 1 : ℕ) : ℝ) * Real.pi
  let ω := drFreq 1 zero_lt_one n; let ν := drFreq 2 two_pos n
  have hω := drFreq_mem 1 zero_lt_one n; have hν := drFreq_mem 2 two_pos n
  have hsign : ∀ x ∈ Ioo a b, 0 < (-1 : ℝ) ^ n * Real.sin x ∧ (-1 : ℝ) ^ n * Real.cos x < 0 := by
    intro x hx
    let θ := x - (n : ℝ) * Real.pi
    have hθ_lo : Real.pi / 2 < θ := by dsimp only [θ, a] at hx ⊢; linarith [hx.1]
    have hθ_hi : θ < Real.pi := by dsimp only [θ, b] at hx ⊢; push_cast at hx; linarith [hx.2]
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hsin : (-1 : ℝ) ^ n * Real.sin x = Real.sin θ := by
      rw [show x = θ + (n : ℝ) * Real.pi by dsimp only [θ]; ring, Real.sin_add,
        Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      rw [show (-1 : ℝ) ^ n * (Real.sin θ * (-1 : ℝ) ^ n + Real.cos θ * 0) =
        Real.sin θ * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) by ring, hsq, mul_one]
    have hcos : (-1 : ℝ) ^ n * Real.cos x = -Real.sin (θ - Real.pi / 2) := by
      rw [show x = θ + (n : ℝ) * Real.pi by dsimp only [θ]; ring, Real.cos_add,
        Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      rw [show (-1 : ℝ) ^ n * (Real.cos θ * (-1 : ℝ) ^ n - Real.sin θ * 0) =
        Real.cos θ * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) by ring, hsq, mul_one,
        (by nth_rw 1 [show θ = (θ - Real.pi / 2) + Real.pi / 2 by ring]
            exact Real.cos_add_pi_div_two _ :
          Real.cos θ = -Real.sin (θ - Real.pi / 2))]
    have hs1 := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθ_hi
    have hs2 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ_lo) (by linarith [Real.pi_pos])
    exact ⟨hsin.symm ▸ hs1, by linarith⟩
  let g : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ n * (x * Real.cos x + Real.sin x)
  have hgω : g ω = 0 := by
    have heq := drFreq_eq 1 zero_lt_one n
    dsimp only [g, ω]; rw [one_mul] at heq; rw [heq, mul_zero]
  have hgν : g ν < 0 := by
    have heq := drFreq_eq 2 two_pos n
    dsimp only [g, ν]
    rw [show drFreq 2 two_pos n * Real.cos (drFreq 2 two_pos n) + Real.sin (drFreq 2 two_pos n) =
      -Real.sin (drFreq 2 two_pos n) by linarith]
    linarith [(hsign ν hν).1]
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · change g (drFreq 1 zero_lt_one n) = 0 at hgω
    change g (drFreq 2 two_pos n) < 0 at hgν
    rw [heq, hgω] at hgν; exact lt_irrefl 0 hgν
  · have hd : ∀ x ∈ Ioo ν ω, HasDerivAt g ((-1 : ℝ) ^ n * (2 * Real.cos x - x * Real.sin x)) x :=
      fun x _ ↦ (((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)).add
        (Real.hasDerivAt_sin x)).const_mul _ |>.congr_deriv (by ring)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun x ↦ (-1 : ℝ) ^ n * (2 * Real.cos x - x * Real.sin x)) hlt
      (Continuous.continuousOn (by dsimp only [g]; fun_prop)) fun x hx ↦ hd x hx
    have hξ_ab : ξ ∈ Ioo a b := ⟨hν.1.trans hξ.1, hξ.2.trans hω.2⟩
    have hξ_pos : 0 < ξ := by
      have ha_eq : (n : ℝ) * Real.pi + Real.pi / 2 < ξ := hξ_ab.1
      linarith [mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le, Real.pi_pos]
    have hdrv_neg : (-1 : ℝ) ^ n * (2 * Real.cos ξ - ξ * Real.sin ξ) < 0 := by
      rw [show (-1 : ℝ) ^ n * (2 * Real.cos ξ - ξ * Real.sin ξ) =
        2 * ((-1 : ℝ) ^ n * Real.cos ξ) - ξ * ((-1 : ℝ) ^ n * Real.sin ξ) by ring]
      nlinarith [(hsign ξ hξ_ab).1, (hsign ξ hξ_ab).2]
    have hpos_slope : 0 < (g ω - g ν) / (ω - ν) := div_pos (by linarith) (sub_pos.mpr hlt)
    linarith

theorem sin_drFreq_one_mul_two_gt {n : ℕ} (hn : 1 ≤ n) :
    1 / 4 < Real.sin (drFreq 1 zero_lt_one n) * Real.sin (drFreq 2 two_pos n) := by
  let a := (n : ℝ) * Real.pi + Real.pi / 2
  let b := ((n + 1 : ℕ) : ℝ) * Real.pi
  let ω := drFreq 1 zero_lt_one n; let ν := drFreq 2 two_pos n
  have hω := drFreq_mem 1 zero_lt_one n; have hν := drFreq_mem 2 two_pos n
  have hsign (x : ℝ) (hx : x ∈ Ioo a b) : 0 < (-1 : ℝ) ^ n * Real.sin x := by
    let θ := x - (n : ℝ) * Real.pi
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hsin : (-1 : ℝ) ^ n * Real.sin x = Real.sin θ := by
      rw [show x = θ + (n : ℝ) * Real.pi by dsimp only [θ]; ring, Real.sin_add,
        Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      rw [show (-1 : ℝ) ^ n * (Real.sin θ * (-1 : ℝ) ^ n + Real.cos θ * 0) =
        Real.sin θ * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) by ring, hsq, mul_one]
    have hθ_lo : 0 < θ := by
      have hx1 : (n : ℝ) * Real.pi + Real.pi / 2 < x := hx.1
      dsimp only [θ]; linarith [Real.pi_pos]
    have hθ_hi : θ < Real.pi := by
      have hx2 : x < ((n + 1 : ℕ) : ℝ) * Real.pi := hx.2
      push_cast at hx2; dsimp only [θ]; linarith
    exact hsin.symm ▸ Real.sin_pos_of_pos_of_lt_pi hθ_lo hθ_hi
  have hω4 : 4 < ω := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℝ) * Real.pi + Real.pi / 2 < ω := hω.1; nlinarith [Real.pi_gt_three]
  have hν4 : 4 < ν := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℝ) * Real.pi + Real.pi / 2 < ν := hν.1; nlinarith [Real.pi_gt_three]
  have hsω_sq : 1 / 4 < Real.sin ω ^ 2 := by
    have heq : ω * Real.cos ω = -Real.sin ω := by linarith [drFreq_eq 1 zero_lt_one n]
    have h1 : (ω ^ 2 + 1) * Real.sin ω ^ 2 = ω ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq ω, show (ω * Real.cos ω) ^ 2 = (-Real.sin ω) ^ 2 from
        congrArg (· ^ 2) heq]
    nlinarith
  have hsν_sq : 1 / 4 < Real.sin ν ^ 2 := by
    have heq : ν * Real.cos ν = -2 * Real.sin ν := by linarith [drFreq_eq 2 two_pos n]
    have h1 : (ν ^ 2 + 4) * Real.sin ν ^ 2 = ν ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq ν, show (ν * Real.cos ν) ^ 2 = (-2 * Real.sin ν) ^ 2 from
        congrArg (· ^ 2) heq]
    nlinarith
  have hs1 : 1 / 2 < (-1 : ℝ) ^ n * Real.sin ω := by
    have hp := hsign ω hω
    have hsq : ((-1 : ℝ) ^ n * Real.sin ω) ^ 2 = Real.sin ω ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    nlinarith
  have hs2 : 1 / 2 < (-1 : ℝ) ^ n * Real.sin ν := by
    have hp := hsign ν hν
    have hsq : ((-1 : ℝ) ^ n * Real.sin ν) ^ 2 = Real.sin ν ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    nlinarith
  have hprod : ((-1 : ℝ) ^ n * Real.sin ω) * ((-1 : ℝ) ^ n * Real.sin ν) =
      Real.sin ω * Real.sin ν := by
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [show ((-1 : ℝ) ^ n * Real.sin ω) * ((-1 : ℝ) ^ n * Real.sin ν) =
      ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Real.sin ω * Real.sin ν) by ring, hsq, one_mul]
  rw [← hprod]; nlinarith

/-! ### Section 3: Operator inner-product identities for `opAL2` and `opRefL2` -/

theorem opAL2_inner_drMode (n : ℕ) (u : (opAL2 erratum3Params).domain) :
    ⟪opAL2 erratum3Params u 0 + opAL2 erratum3Params u 1,
        toScalarL2 (drMode 1 zero_lt_one n)⟫_ℝ =
      -drEigVal 1 zero_lt_one n * ⟪(u : StateSpaceL2 2) 0 + (u : StateSpaceL2 2) 1,
        toScalarL2 (drMode 1 zero_lt_one n)⟫_ℝ := by
  let P1 : MASParams 1 := ⟨1, 1, 1, fun _ ↦ 1 / 2, zero_lt_one, zero_lt_one, zero_lt_one,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hd2 : deriv (deriv (drMode 1 zero_lt_one n)) =
      fun x ↦ -(drFreq 1 zero_lt_one n ^ 2) * drMode 1 zero_lt_one n x :=
    funext fun x ↦ (hasDerivAt_deriv_drMode 1 zero_lt_one n x).deriv
  have hd1_eq : Set.EqOn (derivWithin (drMode 1 zero_lt_one n) (Icc 0 1))
      (deriv (drMode 1 zero_lt_one n)) (Icc 0 1) := fun x hx ↦
    ((hasDerivAt_drMode 1 zero_lt_one n x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)).trans (hasDerivAt_drMode 1 zero_lt_one n x).deriv.symm
  have hd2_eq : Set.EqOn (derivWithin (derivWithin (drMode 1 zero_lt_one n) (Icc 0 1)) (Icc 0 1))
      (deriv (deriv (drMode 1 zero_lt_one n))) (Icc 0 1) := fun x hx ↦
    (((hasDerivAt_deriv_drMode 1 zero_lt_one n x).hasDerivWithinAt.congr
      (fun _ hy ↦ hd1_eq hy) (hd1_eq hx)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)).trans
      (hasDerivAt_deriv_drMode 1 zero_lt_one n x).deriv.symm
  have hψ : InScalarDROperatorDomain P1 (drMode 1 zero_lt_one n) :=
    ⟨fun x _ ↦ (hasDerivAt_drMode 1 zero_lt_one n x).differentiableAt.differentiableWithinAt,
     (show DifferentiableOn ℝ (deriv (drMode 1 zero_lt_one n)) (Icc 0 1) from
       fun x _ ↦ (hasDerivAt_deriv_drMode 1 zero_lt_one n x).differentiableAt.differentiableWithinAt
       ).congr hd1_eq,
     ((continuous_const.mul (continuous_drMode 1 zero_lt_one n)).continuousOn.congr
       fun x hx ↦ (hd2_eq hx).trans (congrFun hd2 x)),
     by simp [drMode_def], by rw [hd1_eq ⟨zero_le_one, le_rfl⟩, drMode_deriv_one]⟩
  obtain ⟨ψDR, hψ_val, hψ_form⟩ := exists_vdr_of_mem_opRefL2_domain P1
    ⟨toScalarL2 (drMode 1 zero_lt_one n), hψ.mem_opRefL2_domain P1⟩
  have hψ_op : opRefL2 P1 ⟨toScalarL2 (drMode 1 zero_lt_one n), hψ.mem_opRefL2_domain P1⟩ =
      (-drEigVal 1 zero_lt_one n) • toScalarL2 (drMode 1 zero_lt_one n) := by
    rw [hψ.opRefL2_apply_eq P1, hd2,
      ← toScalarL2_smul _ (continuous_drMode 1 zero_lt_one n).continuousOn]
    exact congrArg toScalarL2 (funext fun x ↦ by
      dsimp only [P1]; rw [drEigVal_def]; ring)
  have hform (v : VDR) : ⟪gradDRL v, gradDRL ψDR⟫_ℝ +
      2 * ⟪valDRL v, toScalarL2 (drMode 1 zero_lt_one n)⟫_ℝ + evalOneDRL ψDR * evalOneDRL v =
      ⟪valDRL v, toScalarL2 (drMode 1 zero_lt_one n)⟫_ℝ +
        drEigVal 1 zero_lt_one n * ⟪valDRL v, toScalarL2 (drMode 1 zero_lt_one n)⟫_ℝ := by
    have h := hψ_form v
    rw [hψ_op, formRef_apply, hψ_val, inner_sub_left, inner_smul_left, conj_trivial,
      real_inner_comm (gradDRL v), real_inner_comm (valDRL v)] at h
    dsimp only [P1] at h; linarith
  obtain ⟨uV, huV, hweak⟩ := exists_stateV_DR_of_mem_opAL2_domain erratum3Params u
  have hv (i : Fin 2) : valDRL (uV i) = (u : StateSpaceL2 2) i := by rw [← stateValL_apply, huV]
  have hw := hweak (WithLp.toLp 2 (fun _ ↦ ψDR))
  rw [formA_apply, PiLp.inner_apply] at hw
  simp only [Fin.sum_univ_two, PiLp.sub_apply, stateValL_apply, hψ_val,
    show prevAgent (0 : Fin 2) = 1 by rw [prevAgent_def]; decide,
    show prevAgent (1 : Fin 2) = 0 by rw [prevAgent_def]; decide,
    show erratum3Params.α = 1 from rfl, show erratum3Params.lam = 1 from rfl,
    show erratum3Params.l = 2 from rfl, show erratum3Params.k 0 = 1 from rfl,
    show erratum3Params.k 1 = 1 from rfl, one_mul, inner_sub_left] at hw
  have h0 := hform (uV 0); have h1 := hform (uV 1); rw [hv 0] at h0 hw; rw [hv 1] at h1 hw
  have hbd : (2 * evalOneDRL (uV 0) - evalOneDRL (uV 1)) * evalOneDRL ψDR +
      (2 * evalOneDRL (uV 1) - evalOneDRL (uV 0)) * evalOneDRL ψDR =
      evalOneDRL ψDR * evalOneDRL (uV 0) + evalOneDRL ψDR * evalOneDRL (uV 1) := by ring
  rw [inner_add_left, inner_add_left, mul_add, neg_mul, neg_mul]; linarith [h0, h1, hw, hbd]

theorem opRefL2_inner_drMode (n : ℕ) (u : (opRefL2 erratum3Params).domain) :
    ⟪opRefL2 erratum3Params u, toScalarL2 (drMode 2 two_pos n)⟫_ℝ =
      -drEigVal 2 two_pos n * ⟪(u : ScalarL2), toScalarL2 (drMode 2 two_pos n)⟫_ℝ := by
  have hd2 : deriv (deriv (drMode 2 two_pos n)) =
      fun x ↦ -(drFreq 2 two_pos n ^ 2) * drMode 2 two_pos n x :=
    funext fun x ↦ (hasDerivAt_deriv_drMode 2 two_pos n x).deriv
  have hd1_eq : Set.EqOn (derivWithin (drMode 2 two_pos n) (Icc 0 1))
      (deriv (drMode 2 two_pos n)) (Icc 0 1) := fun x hx ↦
    ((hasDerivAt_drMode 2 two_pos n x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)).trans (hasDerivAt_drMode 2 two_pos n x).deriv.symm
  have hd2_eq : Set.EqOn (derivWithin (derivWithin (drMode 2 two_pos n) (Icc 0 1)) (Icc 0 1))
      (deriv (deriv (drMode 2 two_pos n))) (Icc 0 1) := fun x hx ↦
    (((hasDerivAt_deriv_drMode 2 two_pos n x).hasDerivWithinAt.congr
      (fun _ hy ↦ hd1_eq hy) (hd1_eq hx)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)).trans
      (hasDerivAt_deriv_drMode 2 two_pos n x).deriv.symm
  have hψ : InScalarDROperatorDomain erratum3Params (drMode 2 two_pos n) :=
    ⟨fun x _ ↦ (hasDerivAt_drMode 2 two_pos n x).differentiableAt.differentiableWithinAt,
     (show DifferentiableOn ℝ (deriv (drMode 2 two_pos n)) (Icc 0 1) from
       fun x _ ↦ (hasDerivAt_deriv_drMode 2 two_pos n x).differentiableAt.differentiableWithinAt
       ).congr hd1_eq,
     ((continuous_const.mul (continuous_drMode 2 two_pos n)).continuousOn.congr
       fun x hx ↦ (hd2_eq hx).trans (congrFun hd2 x)),
     by simp [drMode_def], by rw [hd1_eq ⟨zero_le_one, le_rfl⟩, drMode_deriv_one]; rfl⟩
  let φ : ScalarL2 := toScalarL2 (drMode 2 two_pos n)
  have hφ_dom : φ ∈ (opRefL2 erratum3Params).domain := hψ.mem_opRefL2_domain erratum3Params
  have hψ_op : opRefL2 erratum3Params ⟨φ, hφ_dom⟩ = (-drEigVal 2 two_pos n) • φ := by
    rw [hψ.opRefL2_apply_eq erratum3Params, hd2,
      ← toScalarL2_smul _ (continuous_drMode 2 two_pos n).continuousOn]
    exact congrArg toScalarL2 (funext fun x ↦ by
      dsimp only [erratum3Params]; rw [drEigVal_def]; ring)
  obtain ⟨uDR, huDR, hu_weak⟩ := exists_vdr_of_mem_opRefL2_domain erratum3Params u
  obtain ⟨ψDR, hψDR, hψ_weak⟩ := exists_vdr_of_mem_opRefL2_domain erratum3Params ⟨φ, hφ_dom⟩
  have huw := hu_weak ψDR; have hψw := hψ_weak uDR
  have hsym : formRef erratum3Params 1 uDR ψDR = formRef erratum3Params 1 ψDR uDR := by
    simp only [formRef_apply, real_inner_comm (gradDRL uDR),
      real_inner_comm (valDRL uDR), mul_comm (evalOneDRL uDR) (evalOneDRL ψDR)]
  rw [show valDRL ψDR = φ from hψDR] at huw
  rw [huDR, hψ_op] at hψw
  rw [hsym, hψw, inner_sub_left, inner_sub_left, inner_smul_left, conj_trivial] at huw
  dsimp only [φ] at huw
  rw [real_inner_comm (u : ScalarL2) (toScalarL2 (drMode 2 two_pos n))] at huw
  linarith

/-! ### Section 4: Sparse frequency subsequence, tent bumps, and continuous forcing -/

/-- Sparse subsequence $m_0 = 1$, $m_{k+1} = 4 m_k + 4$. -/
def erratum3Subseq : ℕ → ℕ
  | 0 => 1
  | k + 1 => 4 * erratum3Subseq k + 4

@[simp] theorem erratum3Subseq_zero : erratum3Subseq 0 = 1 := by unfold erratum3Subseq; rfl

@[simp] theorem erratum3Subseq_succ (k : ℕ) :
    erratum3Subseq (k + 1) = 4 * erratum3Subseq k + 4 := by
  conv_lhs => unfold erratum3Subseq

theorem erratum3Subseq_strictMono : StrictMono erratum3Subseq :=
  strictMono_nat_of_lt_succ fun n ↦ by dsimp only [erratum3Subseq]; omega

theorem one_le_erratum3Subseq : ∀ k : ℕ, 1 ≤ erratum3Subseq k
  | 0 => le_rfl
  | k + 1 => by have := one_le_erratum3Subseq k; dsimp only [erratum3Subseq]; omega

theorem four_pow_le_erratum3Subseq : ∀ k : ℕ, 4 ^ k ≤ erratum3Subseq k
  | 0 => le_rfl
  | k + 1 => by
    have := four_pow_le_erratum3Subseq k; dsimp only [erratum3Subseq]; rw [pow_succ']; omega

theorem four_mul_drEigVal_le_succ (k : ℕ) :
    4 * drEigVal 1 zero_lt_one (erratum3Subseq k) ≤
      drEigVal 1 zero_lt_one (erratum3Subseq (k + 1)) := by
  have hlo := (drFreq_mem 1 zero_lt_one (erratum3Subseq (k + 1))).1
  have hhi := (drFreq_mem 1 zero_lt_one (erratum3Subseq k)).2
  have h4 : 4 * drFreq 1 zero_lt_one (erratum3Subseq k) <
      drFreq 1 zero_lt_one (erratum3Subseq (k + 1)) := by
    dsimp only [erratum3Subseq] at hlo ⊢; push_cast at hlo hhi ⊢; linarith [Real.pi_pos]
  rw [drEigVal_def, drEigVal_def]; nlinarith [drFreq_gt_one 1 zero_lt_one (erratum3Subseq k)]

theorem ten_mul_four_pow_le_drEigVal :
    ∀ k : ℕ, 10 * (4 : ℝ) ^ k ≤ drEigVal 1 zero_lt_one (erratum3Subseq k)
  | 0 => by
    have hm := (drFreq_mem 1 zero_lt_one (erratum3Subseq 0)).1
    have hgt : 3 < drFreq 1 zero_lt_one 1 := by
      rw [erratum3Subseq_zero] at hm; push_cast at hm; linarith [Real.pi_gt_three]
    rw [drEigVal_def, erratum3Subseq_zero]; norm_num; nlinarith
  | k + 1 => by
    linarith [ten_mul_four_pow_le_drEigVal k, four_mul_drEigVal_le_succ k,
      show (10 : ℝ) * (4 : ℝ) ^ (k + 1) = 4 * (10 * (4 : ℝ) ^ k) by ring]

theorem four_lt_drEigVal (k : ℕ) : 4 < drEigVal 1 zero_lt_one (erratum3Subseq k) := by
  have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  linarith [ten_mul_four_pow_le_drEigVal k]

theorem two_mul_two_pow_lt_drFreq (k : ℕ) :
    2 * (2 : ℝ) ^ k < drFreq 1 zero_lt_one (erratum3Subseq k) := by
  have h2pow : ∀ m, 2 ^ m ≤ erratum3Subseq m := Nat.rec (by decide)
    (fun n ih ↦ by dsimp only [erratum3Subseq]; rw [pow_succ']; omega)
  have h2 : (2 : ℝ) ^ k ≤ erratum3Subseq k := by exact_mod_cast h2pow k
  nlinarith [(drFreq_mem 1 zero_lt_one (erratum3Subseq k)).1, Real.two_le_pi, Real.pi_pos]

/-- Piecewise-linear temporal bump supported on $(1 - 3/\mu_k, 1 - 1/\mu_k)$. -/
def tentBump (k : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - |t - (1 - 2 / drEigVal 1 zero_lt_one (erratum3Subseq k))| /
    (1 / drEigVal 1 zero_lt_one (erratum3Subseq k)))

theorem tent_bounds (k : ℕ) :
    1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq k) <
      1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq k) ∧
      1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq k) < 1 := by
  have hμ : 0 < drEigVal 1 zero_lt_one (erratum3Subseq k) := by linarith [four_lt_drEigVal k]
  exact ⟨by linarith [div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 3) hμ],
    by linarith [div_pos zero_lt_one hμ]⟩

theorem tentB_lt_tentA_of_lt {j k : ℕ} (hjk : j < k) :
    1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq j) <
      1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq k) := by
  have hsucc (m : ℕ) : 1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq m) <
      1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq (m + 1)) := by
    have h1 : 0 < drEigVal 1 zero_lt_one (erratum3Subseq m) := by linarith [four_lt_drEigVal m]
    have h2 : 0 < drEigVal 1 zero_lt_one (erratum3Subseq (m + 1)) := by
      linarith [four_lt_drEigVal (m + 1)]
    rw [sub_lt_sub_iff_left, div_lt_div_iff₀ h2 h1]; linarith [four_mul_drEigVal_le_succ m]
  induction hjk with
  | refl => exact hsucc j
  | step _ ih => exact ih.trans ((tent_bounds _).1.trans (hsucc _))

theorem tentBump_mem_Icc (k : ℕ) (t : ℝ) : 0 ≤ tentBump k t ∧ tentBump k t ≤ 1 := by
  have hμ : 0 < 1 / drEigVal 1 zero_lt_one (erratum3Subseq k) :=
    div_pos zero_lt_one (by linarith [four_lt_drEigVal k])
  rw [tentBump]
  exact ⟨le_max_left _ _, max_le zero_le_one (by
    linarith [div_nonneg (abs_nonneg (t - (1 - 2 / drEigVal 1 zero_lt_one (erratum3Subseq k))))
      hμ.le])⟩

theorem continuous_tentBump (k : ℕ) : Continuous (tentBump k) := by
  rw [show tentBump k = fun t ↦ max 0 (1 - |t -
      (1 - 2 / drEigVal 1 zero_lt_one (erratum3Subseq k))| /
      (1 / drEigVal 1 zero_lt_one (erratum3Subseq k))) from rfl]
  exact continuous_const.max
    (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const _))

theorem tentBump_eq_zero_of_not_mem {k : ℕ} {t : ℝ}
    (ht : t ∉ Ioo (1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq k))
      (1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq k))) : tentBump k t = 0 := by
  set μ := drEigVal 1 zero_lt_one (erratum3Subseq k)
  have hμ : 0 < 1 / μ := div_pos zero_lt_one (by linarith [four_lt_drEigVal k])
  have hle : 1 / μ ≤ |t - (1 - 2 / μ)| := by
    by_contra hlt; push Not at hlt; rw [abs_lt] at hlt
    rw [show (3 : ℝ) / μ = 3 * (1 / μ) by ring] at ht
    rw [show (2 : ℝ) / μ = 2 * (1 / μ) by ring] at hlt; exact ht ⟨by linarith, by linarith⟩
  rw [tentBump]; exact max_eq_left (by linarith [(one_le_div hμ).mpr hle])

theorem integral_exp_mul_tentBump_ge (k : ℕ) {r : ℝ} (_hr0 : 0 ≤ r)
    (hr : r ≤ 2 * drEigVal 1 zero_lt_one (erratum3Subseq k)) :
    let μ := drEigVal 1 zero_lt_one (erratum3Subseq k)
    Real.exp (-5) / (2 * μ) ≤ ∫ s in (0 : ℝ)..1, Real.exp (-r * (1 - s)) * tentBump k s := by
  intro μ; have hμ4 := four_lt_drEigVal k; have hμ : 0 < μ := by linarith
  let u := 1 - 5 / (2 * μ); let v := 1 - 3 / (2 * μ)
  have h0u : 0 ≤ u := by dsimp only [u]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have huv : u ≤ v := by dsimp only [u, v]; gcongr; norm_num
  have hv1 : v ≤ 1 := by dsimp only [v]; exact sub_le_self _ (by positivity)
  have hint (a b : ℝ) : IntervalIntegrable
      (fun s ↦ Real.exp (-r * (1 - s)) * tentBump k s) volume a b :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      (continuous_tentBump k)).intervalIntegrable a b
  have hsub : (∫ _ in u..v, Real.exp (-5) / 2) ≤
      ∫ s in u..v, Real.exp (-r * (1 - s)) * tentBump k s := by
    refine intervalIntegral.integral_mono_on huv intervalIntegrable_const (hint u v) fun s hs ↦ ?_
    have hexp : Real.exp (-5) ≤ Real.exp (-r * (1 - s)) := Real.exp_le_exp.mpr (by
      have h1 : 1 - s ≤ 5 / (2 * μ) := by dsimp only [u] at hs; linarith [hs.1]
      have h3 : (0 : ℝ) ≤ 3 / (2 * μ) := by positivity
      have hs1 : 0 ≤ 1 - s := by dsimp only [v] at hs; linarith [hs.2]
      have h2 : r * (1 - s) ≤ (2 * μ) * (5 / (2 * μ)) := mul_le_mul hr h1 hs1 (by positivity)
      rw [show (2 * μ) * (5 / (2 * μ)) = 5 by field_simp [hμ.ne']] at h2; linarith)
    have hbump : 1 / 2 ≤ tentBump k s := by
      have habs : |s - (1 - 2 / μ)| ≤ 1 / (2 * μ) := by
        dsimp only [u, v] at hs
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, show (5 : ℝ) / (2 * μ) =
          2 / μ + 1 / (2 * μ) by ring, show (3 : ℝ) / (2 * μ) = 2 / μ - 1 / (2 * μ) by ring]
      have hdiv : |s - (1 - 2 / μ)| / (1 / μ) ≤ 1 / 2 := by
        rw [div_div_eq_mul_div, div_one, mul_comm, ← le_div_iff₀' hμ]; exact habs.trans_eq (by ring)
      rw [tentBump]; exact le_trans (by linarith) (le_max_right _ _)
    rw [div_eq_mul_one_div]; exact mul_le_mul hexp hbump (by norm_num) (Real.exp_pos _).le
  have hfull := intervalIntegral.integral_mono_interval h0u huv hv1
    (Eventually.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (tentBump_mem_Icc k s).1)
    (hint 0 1)
  have hconst : (∫ _ in u..v, Real.exp (-5) / 2) = Real.exp (-5) / (2 * μ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, show v - u = 1 / μ by dsimp only [u, v]; ring]
    ring
  linarith

/-- Continuous bounded forcing $g(x, t) = \sum_{k=0}^{\infty} \frac{1}{\sqrt{k+1}} \chi_k(t)
\psi_{m_k}(x)$ on $\mathbb{R} \times \mathbb{R}$. -/
def erratum3Forcing (x t : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / Real.sqrt (k + 1 : ℝ)) * tentBump k t *
    drMode 1 zero_lt_one (erratum3Subseq k) x

theorem erratum3Forcing_def (x t : ℝ) : erratum3Forcing x t =
    ∑' k : ℕ, (1 / Real.sqrt (k + 1 : ℝ)) * tentBump k t *
      drMode 1 zero_lt_one (erratum3Subseq k) x := by
  unfold erratum3Forcing; rfl

theorem erratum3Forcing_eq_single {k : ℕ} {x t : ℝ}
    (ht : t ∈ Ioo (1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq k))
      (1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq k))) : erratum3Forcing x t =
      (1 / Real.sqrt (k + 1 : ℝ)) * tentBump k t * drMode 1 zero_lt_one (erratum3Subseq k) x := by
  rw [erratum3Forcing_def]
  exact tsum_eq_single k fun j hjk ↦ by
    have hnot : t ∉ Ioo (1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq j))
        (1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq j)) := fun hj ↦ by
      rcases lt_or_gt_of_ne hjk with h | h <;>
        linarith [tentB_lt_tentA_of_lt h, hj.1, hj.2, ht.1, ht.2]
    rw [tentBump_eq_zero_of_not_mem hnot, mul_zero, zero_mul]

theorem erratum3Forcing_eq_zero {x t : ℝ}
    (ht : ∀ k, t ∉ Ioo (1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq k))
      (1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq k))) : erratum3Forcing x t = 0 := by
  rw [erratum3Forcing_def]
  simp only [fun k ↦ tentBump_eq_zero_of_not_mem (ht k), mul_zero, zero_mul, tsum_zero]

/-- Joint continuity of `Function.uncurry erratum3Forcing` on all of $\mathbb{R} \times \mathbb{R}$.
-/
theorem erratum3Forcing_continuous : Continuous (Function.uncurry erratum3Forcing) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, t₀⟩
  rcases lt_trichotomy t₀ 1 with ht_lt | rfl | ht_gt
  · obtain ⟨K, hK⟩ := exists_nat_gt (3 / (1 - t₀))
    have haK : t₀ < 1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq K) := by
      have hK4 : (K : ℝ) < 10 * (4 : ℝ) ^ K := by
        have h1 : (K : ℝ) < (4 : ℝ) ^ K := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 4)
        linarith [pow_pos (by norm_num : (0 : ℝ) < 4) K]
      have hpow := (hK.trans (hK4.trans_le (ten_mul_four_pow_le_drEigVal K)))
      rw [div_lt_iff₀ (sub_pos.mpr ht_lt)] at hpow
      have hμ : 0 < drEigVal 1 zero_lt_one (erratum3Subseq K) := by linarith [four_lt_drEigVal K]
      rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hμ]; linarith
    have hev : (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range K,
          (1 / Real.sqrt (k + 1 : ℝ)) * tentBump k p.2 *
            drMode 1 zero_lt_one (erratum3Subseq k) p.1) =ᶠ[𝓝 (x₀, t₀)]
        Function.uncurry erratum3Forcing := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds haK] with p hp
      dsimp only [Function.uncurry]; rw [erratum3Forcing_def]
      refine (tsum_eq_sum fun k hk ↦ ?_).symm
      rw [Finset.mem_range, not_lt] at hk
      have hak : 1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq K) ≤
          1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq k) := by
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact le_rfl
        · exact ((tent_bounds K).1.trans (tentB_lt_tentA_of_lt hlt)).le
      rw [tentBump_eq_zero_of_not_mem fun h ↦ absurd h.1 (not_lt_of_ge (hp.le.trans hak)),
        mul_zero, zero_mul]
    exact ContinuousAt.congr (continuous_finsetSum _ fun k _ ↦
      (continuous_const.mul ((continuous_tentBump k).comp continuous_snd)).mul
        ((continuous_drMode 1 zero_lt_one _).comp continuous_fst)).continuousAt hev
  · rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 / ε) ^ 2)
    have hK_eps : 2 / Real.sqrt (K + 1 : ℝ) < ε := by
      have hpos : 0 < Real.sqrt (K + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_lt_iff₀ hpos, ← div_lt_iff₀' hε, ← Real.sqrt_sq (div_pos zero_lt_two hε).le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    obtain ⟨δ, hδ, hball⟩ := (Metric.mem_nhds_iff (x := (x₀, (1 : ℝ)))).mp
      ((isOpen_lt continuous_const continuous_snd).mem_nhds (tent_bounds K).2)
    refine ⟨δ, hδ, fun {p} hp ↦ ?_⟩
    rw [show Function.uncurry erratum3Forcing (x₀, (1 : ℝ)) = 0 from
      erratum3Forcing_eq_zero fun k h ↦ absurd h.2 (not_lt_of_ge (tent_bounds k).2.le),
      Real.dist_eq, sub_zero]
    by_cases hmem : ∃ k, p.2 ∈ Ioo (1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq k))
        (1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq k))
    · obtain ⟨k, hk⟩ := hmem
      have hbK : 1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq K) < p.2 := hball hp
      have hKk : K < k := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact absurd hbK (not_lt_of_ge hk.2.le)
        · exact absurd hbK (not_lt_of_ge (hk.2.le.trans
            ((tentB_lt_tentA_of_lt hlt).trans (tent_bounds K).1).le))
      rw [Function.uncurry_apply_pair, erratum3Forcing_eq_single hk, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)),
        abs_of_nonneg (tentBump_mem_Icc k p.2).1]
      have h1 : 1 / Real.sqrt (k + 1 : ℝ) ≤ 1 / Real.sqrt (K + 1 : ℝ) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hKk.le))
      have h4 := mul_le_mul (mul_le_mul h1 (tentBump_mem_Icc k p.2).2 (tentBump_mem_Icc k p.2).1
        (by positivity)) (abs_drMode_le 1 zero_lt_one (erratum3Subseq k) p.1) (abs_nonneg _)
        (by positivity)
      linarith [show 1 / Real.sqrt (K + 1 : ℝ) * 1 * 2 = 2 / Real.sqrt (K + 1 : ℝ) by ring]
    · push Not at hmem
      rw [Function.uncurry_apply_pair, erratum3Forcing_eq_zero hmem, abs_zero]; exact hε
  · exact continuousAt_const.congr ((eventually_nhds_iff.mpr ⟨{p : ℝ × ℝ | 1 < p.2},
      fun p hp ↦ (erratum3Forcing_eq_zero fun k h ↦
        absurd (h.2.trans (tent_bounds k).2) (not_lt_of_ge hp.le)).symm,
      isOpen_lt continuous_const continuous_snd, ht_gt⟩))

/-- The forcing `erratum3Forcing` satisfies the paper's standing continuity assumption
$f \in C(\overline{Q}_\infty)$ (`MAS_arxive_0515.tex:470`). -/
theorem erratum3Forcing_continuousOn :
    ContinuousOn (Function.uncurry erratum3Forcing) qBarInfty :=
  erratum3Forcing_continuous.continuousOn

theorem inner_erratum3Forcing_drMode1 (k : ℕ) (s : ℝ) :
    ⟪toScalarL2 (fun x ↦ erratum3Forcing x s),
        toScalarL2 (drMode 1 zero_lt_one (erratum3Subseq k))⟫_ℝ =
      1 / Real.sqrt (k + 1 : ℝ) * tentBump k s := by
  by_cases hk : s ∈ Ioo (1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq k))
      (1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq k))
  · rw [show (fun x ↦ erratum3Forcing x s) = fun x ↦
      ((1 / Real.sqrt (k + 1 : ℝ)) * tentBump k s) * drMode 1 zero_lt_one (erratum3Subseq k) x
      from funext fun _ ↦ erratum3Forcing_eq_single hk,
      toScalarL2_smul _ (continuous_drMode 1 zero_lt_one _).continuousOn, inner_smul_left,
      conj_trivial, real_inner_self_eq_norm_sq, norm_toScalarL2_drMode, one_pow, mul_one]
  · rw [tentBump_eq_zero_of_not_mem hk, mul_zero]
    by_cases hex : ∃ j, s ∈ Ioo (1 - 3 / drEigVal 1 zero_lt_one (erratum3Subseq j))
        (1 - 1 / drEigVal 1 zero_lt_one (erratum3Subseq j))
    · obtain ⟨j, hj⟩ := hex
      have hne : erratum3Subseq j ≠ erratum3Subseq k :=
        erratum3Subseq_strictMono.injective.ne fun (h : j = k) ↦ hk (h ▸ hj)
      rw [show (fun x ↦ erratum3Forcing x s) = fun x ↦
        ((1 / Real.sqrt (j + 1 : ℝ)) * tentBump j s) * drMode 1 zero_lt_one (erratum3Subseq j) x
        from funext fun _ ↦ erratum3Forcing_eq_single hj,
        toScalarL2_smul _ (continuous_drMode 1 zero_lt_one _).continuousOn, inner_smul_left,
        conj_trivial, inner_toScalarL2_drMode_eq_zero 1 zero_lt_one hne, mul_zero]
    · push Not at hex
      have hz : toScalarL2 (fun x ↦ erratum3Forcing x s) = 0 := by
        rw [show (fun x ↦ erratum3Forcing x s) = fun _ ↦ 0 from
          funext fun _ ↦ erratum3Forcing_eq_zero hex]
        exact Lp.ext ((toScalarL2_ae_eq continuousOn_const).trans (Lp.coeFn_zero _ _ _).symm)
      rw [hz, inner_zero_left]

attribute [nolint defsWithUnderscore]
  erratum3Params drFreq drEigVal drNorm drMode erratum3Subseq tentBump erratum3Forcing

end Papers.arxiv_2605_19992
end
