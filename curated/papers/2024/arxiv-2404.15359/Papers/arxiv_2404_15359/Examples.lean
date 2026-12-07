module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Kullberg, Martin A. Skoglund,
   Isaac Skog, and Gustaf Hendeby, "Dynamically Iterated Filters: A unified framework for
   improved iterated filtering via smoothing", arXiv:2404.15359 (2024-04-17),
   https://arxiv.org/abs/2404.15359v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2404_15359.DampedDIF
public import TauCeti.Analysis.InnerProductSpace.NormPow
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section V Numerical Examples: Models, Regularity, Line Search, and Errata

Formalization of the mathematical models, differentiability, covariance positive definiteness,
line-search descent, filter separation, and source erratum from Section V (`examples.tex`) of
Kullberg, Skoglund, Skog, and Hendeby, *Dynamically Iterated Filters: A unified framework for
improved iterated filtering via smoothing* (`arXiv:2404.15359`):

1. **Section V-A: One-Dimensional Nonlinear Example (`eq:artificialdynamics`,
   `eq:artificialobservations`)**:
   transition `artificialDyn x = cos(x) sin(x) x^2`, observation `artificialObs x = arctan(x)`,
   exact Fréchet derivatives, global differentiability, non-stationarity, and guaranteed Armijo /
   strong Wolfe line-search decrease (`artificial_nonstationary_descent`).
2. **Section V-B: Maneuvering Target Tracking (`eq:maneuveringmodel`)**:
   singularity-free 5D coordinated-turn transition `ctTransition` via `Real.sinc` matching the
   divided formula away from `ω = 0` (`ctMatrix_eq_of_ne_zero`) and constant-velocity motion at
   `ω = 0` (`ctMatrix_zero`), `Differentiable ℝ Real.sinc` (`hasDerivAt_sinc_zero`,
   `differentiable_sinc`), global differentiability `differentiable_ctTransition`, positive
   definiteness of `ctProcessNoiseCov`, IEKF stagnation (`ct_iekf_stagnates`), and strict
   DIEKF–IEKF separation on linear position measurements (`exists_ct_diekf_ne_iekf`).
3. **Section V-C: Acoustic Localization (`subsec:acousticlocalization`, `eq:tdoa`)**:
   repaired 4-microphone TDOA model `tdoaObsPos`, exact Fréchet derivative
   `hasFDerivAt_tdoaObsPos` away from sensor locations, derivation of the correlated noise
   covariance `tdoaCov` from `tdoaDiffMatrix`, `posDef_tdoaCov`, closed-form Woodbury inverse
   `inv_tdoaCov_eq`, and the `j = 1` indexing erratum witness `exists_tdoa_j1_degenerate`.

## Main declarations

* `Papers.arxiv_2404_15359.artificialDyn`, `Papers.arxiv_2404_15359.artificialObs`,
  `Papers.arxiv_2404_15359.differentiable_artificialDyn`,
  `Papers.arxiv_2404_15359.differentiable_artificialObs`,
  `Papers.arxiv_2404_15359.artificial_nonstationary_descent`.
* `Papers.arxiv_2404_15359.ctMatrix`, `Papers.arxiv_2404_15359.ctTransition`,
  `Papers.arxiv_2404_15359.differentiable_sinc`,
  `Papers.arxiv_2404_15359.differentiable_ctTransition`,
  `Papers.arxiv_2404_15359.ctProcessNoiseCov`,
  `Papers.arxiv_2404_15359.posDef_ctProcessNoiseCov`,
  `Papers.arxiv_2404_15359.ctObsMatrix`, `Papers.arxiv_2404_15359.ctObsFun`,
  `Papers.arxiv_2404_15359.ct_iekf_stagnates`,
  `Papers.arxiv_2404_15359.exists_ct_diekf_ne_iekf`.
* `Papers.arxiv_2404_15359.tdoaObsPos`, `Papers.arxiv_2404_15359.tdoaStateObs`,
  `Papers.arxiv_2404_15359.hasFDerivAt_tdoaObsPos`,
  `Papers.arxiv_2404_15359.tdoaDiffMatrix`, `Papers.arxiv_2404_15359.tdoaCov`,
  `Papers.arxiv_2404_15359.posDef_tdoaCov`, `Papers.arxiv_2404_15359.inv_tdoaCov_eq`,
  `Papers.arxiv_2404_15359.exists_tdoa_j1_degenerate`.

## Source correspondence

* `sections/examples.tex`: lines 11–186.

## Formalization Notes

* `examples.tex` (line 175, ): writes `e_k^j = r_k^1 - r_k^j + ν_k^j` for
  `j = 1, ..., 3`, making the `j = 1` component identically zero (`r_k^1 - r_k^1 = 0`) rather
  than `r_k^1 - r_k^{j+1}` (`exists_tdoa_j1_degenerate`).
-/

@[expose] public section

namespace Papers.arxiv_2404_15359

open Asymptotics Filter MeasureTheory Matrix Optimization ProbabilityTheory Real
open scoped MatrixOrder RealInnerProductSpace Topology

/-! ### 1. Section V-A: One-Dimensional Nonlinear Example -/

section OneDimNonlinear

/-- Transition dynamics `f(x) = cos(x) * sin(x) * x^2`. -/
noncomputable def artificialDyn (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ Real.cos (x 0) * Real.sin (x 0) * (x 0) ^ 2

/-- Coordinate evaluation of `artificialDyn`. -/
@[simp]
lemma artificialDyn_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    artificialDyn x i = Real.cos (x 0) * Real.sin (x 0) * (x 0) ^ 2 := rfl

/-- Observation model `h(x) = arctan(x)`. -/
noncomputable def artificialObs (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ Real.arctan (x 0)

/-- Coordinate evaluation of `artificialObs`. -/
@[simp]
lemma artificialObs_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    artificialObs x i = Real.arctan (x 0) := rfl

/-- Exact Fréchet derivative of `artificialDyn` at any `xbar`. -/
theorem hasFDerivAt_artificialDyn (xbar : EuclideanSpace ℝ (Fin 1)) :
    let d : ℝ := (Real.cos (xbar 0) ^ 2 - Real.sin (xbar 0) ^ 2) * (xbar 0) ^ 2 +
      2 * Real.cos (xbar 0) * Real.sin (xbar 0) * (xbar 0)
    HasFDerivAt artificialDyn
      ((Matrix.of fun _ _ : Fin 1 ↦ d).toEuclideanLin.toContinuousLinearMap) xbar := by
  dsimp only
  let d : ℝ := (Real.cos (xbar 0) ^ 2 - Real.sin (xbar 0) ^ 2) * (xbar 0) ^ 2 +
    2 * Real.cos (xbar 0) * Real.sin (xbar 0) * (xbar 0)
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) xbar :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hscalar : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (x 0) * Real.sin (x 0) * (x 0) ^ 2)
      (d • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) xbar := by
    have hprod := (h0.cos.mul h0.sin).mul (h0.pow 2)
    refine hprod.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, d, nsmul_eq_mul,
      Nat.cast_ofNat, Pi.mul_apply]
    ring
  have hvec := hscalar.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hfun : artificialDyn = fun x ↦
      (Real.cos (x 0) * Real.sin (x 0) * (x 0) ^ 2) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i; fin_cases i; simp [artificialDyn]
  rw [hfun]
  refine hvec.congr_fderiv ?_
  ext v i
  fin_cases i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, d]

/-- Global differentiability of `artificialDyn`. -/
theorem differentiable_artificialDyn : Differentiable ℝ artificialDyn := fun x ↦
  (hasFDerivAt_artificialDyn x).differentiableAt

/-- Exact Fréchet derivative of `artificialObs` at any `xbar`. -/
theorem hasFDerivAt_artificialObs (xbar : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt artificialObs
      ((Matrix.of fun _ _ : Fin 1 ↦ (1 + (xbar 0) ^ 2)⁻¹).toEuclideanLin.toContinuousLinearMap)
      xbar := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) xbar :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hscalar : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.arctan (x 0))
      ((1 + (xbar 0) ^ 2)⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) xbar := by
    have hatan := (Real.hasDerivAt_arctan (xbar 0)).comp_hasFDerivAt xbar h0
    refine hatan.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
  have hvec := hscalar.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hfun : artificialObs = fun x ↦
      Real.arctan (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i; fin_cases i; simp [artificialObs]
  rw [hfun]
  refine hvec.congr_fderiv ?_
  ext v i
  fin_cases i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Global differentiability of `artificialObs`. -/
theorem differentiable_artificialObs : Differentiable ℝ artificialObs := fun x ↦
  (hasFDerivAt_artificialObs x).differentiableAt

private lemma artificial_gnStep_ne_zero :
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-29 / 10 : ℝ)
    let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let A_f := analyticalLinearizationMatrix artificialDyn 0
    let A_h := analyticalLinearizationMatrix artificialObs 0
    gnStep P₀ Q R A_f A_h
      (whitenedResidual artificialDyn artificialObs P₀ Q R x₀ y 0) ≠ 0 := by
  dsimp only
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-29 / 10 : ℝ)
  let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let y : EuclideanSpace ℝ (Fin 1) := 0
  have hP₀ : P₀.PosDef := Matrix.PosDef.one
  have hQ : Q.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hR : R.PosDef := Matrix.PosDef.one
  have hAf0 : analyticalLinearizationMatrix artificialDyn 0 = 0 := by
    ext i j; fin_cases i; fin_cases j
    rw [analyticalLinearizationMatrix_apply, (hasFDerivAt_artificialDyn 0).fderiv]
    simp [Matrix.toLpLin_apply]
  have heq := analytical_add_gnStep_eq_difSingleStep artificialDyn artificialObs
    x₀ y 1 1 0 hP₀ hQ hR
  dsimp only at heq
  have h0eq : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).1 = 0 := rfl
  have h0eq2 : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).2 = 0 := rfl
  rw [h0eq, h0eq2, zero_add] at heq
  intro hp0
  have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v (Sum.inl 0))
    (hp0.symm.trans heq)
  change 0 = (difSingleStep (analyticalAffine artificialDyn) (analyticalAffine artificialObs)
    Q R x₀ P₀ y 0 1 0 1).1 0 at hcomp
  have hAf_aff : (analyticalAffine artificialDyn 0 1).1 = 0 := hAf0
  rw [difSingleStep_def] at hcomp
  dsimp only at hcomp
  rw [hAf_aff] at hcomp
  rw [rtsSmoothMean_apply, rtsSmoothingGain_def] at hcomp
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec,
    Pi.zero_apply, add_zero, x₀] at hcomp
  norm_num at hcomp

/-- Non-stationarity and guaranteed strong Wolfe / geometric Armijo descent for Section V-A
(`examples.tex`, lines 12–33): starting at `s = 0` with `x₀ = -2.9`, `P₀ = 1`, `Q = 0.1`,
`R = 1`, `y = 0`, the Gauss–Newton direction `p = gnStep` is nonzero and admits both a strong
Wolfe step and a finite geometric backtracking step strictly decreasing `twoStepJointLoss`. -/
theorem artificial_nonstationary_descent :
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-29 / 10 : ℝ)
    let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let A_f := analyticalLinearizationMatrix artificialDyn 0
    let A_h := analyticalLinearizationMatrix artificialObs 0
    let p := gnStep P₀ Q R A_f A_h (whitenedResidual artificialDyn artificialObs P₀ Q R x₀ y 0)
    let φ : ℝ → ℝ := fun t ↦
      twoStepJointLoss artificialDyn artificialObs P₀ Q R x₀ y (0 + t • p)
    p ≠ 0 ∧
      (∃ α > 0, Optimization.SatisfiesStrongWolfe φ (1 / 4) (1 / 2) α ∧ φ α < φ 0) ∧
      (∃ k : ℕ, Optimization.SatisfiesArmijo φ (1 / 4) ((2 : ℝ)⁻¹ ^ k) ∧
        φ ((2 : ℝ)⁻¹ ^ k) < φ 0) := by
  dsimp only
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-29 / 10 : ℝ)
  let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let y : EuclideanSpace ℝ (Fin 1) := 0
  have hP₀ : P₀.PosDef := Matrix.PosDef.one
  have hQ : Q.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hR : R.PosDef := Matrix.PosDef.one
  have hp_ne : gnStep P₀ Q R (analyticalLinearizationMatrix artificialDyn 0)
      (analyticalLinearizationMatrix artificialObs 0)
      (whitenedResidual artificialDyn artificialObs P₀ Q R x₀ y 0) ≠ 0 :=
    artificial_gnStep_ne_zero
  refine ⟨hp_ne, ?_, ?_⟩
  · exact exists_armijo_twoStepLoss differentiable_artificialDyn differentiable_artificialObs
      hP₀ hQ hR x₀ y 0 hp_ne (by norm_num) (by norm_num) (by norm_num)
  · exact exists_backtrack_pow_armijo_twoStepLoss hP₀ hQ hR x₀ y (s := 0)
      (differentiable_artificialDyn 0) (differentiable_artificialObs 0) hp_ne
      (by norm_num) (by norm_num) (by norm_num)

end OneDimNonlinear

/-! ### 2. Section V-B: Maneuvering Target Tracking -/

section ManeuveringTargetTracking

/-- Derivative of `Real.sinc` at `0` equals `0`. -/
theorem hasDerivAt_sinc_zero : HasDerivAt Real.sinc 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun t : ℝ ↦ |t| / 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ ↦ |t| / 2) (𝓝 (0 : ℝ)) (𝓝 (|0| / 2)) :=
      (continuous_abs.div_const 2).tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  have hmem : Metric.ball (0 : ℝ) (Real.pi / 2) ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (by positivity)
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hne
  have hne' : t ≠ 0 := hne
  have hball : |t| < Real.pi / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hcos : Real.cos t ≤ Real.sinc t := Real.cos_le_sinc hball
  have hsinc_le : Real.sinc t ≤ 1 := Real.sinc_le_one t
  have h1sub : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (t / 2)
    have hcs := Real.cos_sq_add_sin_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    linarith
  have hsin_le : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    have ha := Real.abs_sin_le_abs (x := t / 2)
    nlinarith [sq_abs (Real.sin (t / 2)), sq_abs (t / 2), abs_nonneg (Real.sin (t / 2)),
      abs_nonneg (t / 2)]
  have habs_diff : |Real.sinc t - 1| ≤ t ^ 2 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hnorm : ‖t⁻¹ • (Real.sinc t - Real.sinc 0)‖ = |Real.sinc t - 1| / |t| := by
    rw [Real.sinc_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, inv_mul_eq_div]
  simp only [zero_add]
  rw [hnorm]
  have ht_pos : 0 < |t| := abs_pos.mpr hne'
  rw [div_le_div_iff₀ ht_pos (by norm_num)]
  calc
    |Real.sinc t - 1| * 2 ≤ (t ^ 2 / 2) * 2 := by linarith
    _ = |t| * |t| := by rw [← sq_abs t]; ring

/-- Global differentiability of `Real.sinc` on `ℝ`. -/
theorem differentiable_sinc : Differentiable ℝ Real.sinc := fun x ↦ by
  rcases eq_or_ne x 0 with rfl | hx
  · exact hasDerivAt_sinc_zero.differentiableAt
  · exact (Real.hasDerivAt_sinc_of_ne_zero hx).differentiableAt

/-- Singularity-free 5D coordinated-turn transition matrix (`examples.tex`, lines 66–74) for
sampling period `T` and turn rate `ω`, using `Real.sinc`. -/
noncomputable def ctMatrix (T ω : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![1, T * Real.sinc (T * ω), 0, -((T ^ 2 * ω / 2) * (Real.sinc (T * ω / 2)) ^ 2), 0],
    ![0, Real.cos (T * ω), 0, -Real.sin (T * ω), 0],
    ![0, (T ^ 2 * ω / 2) * (Real.sinc (T * ω / 2)) ^ 2, 1, T * Real.sinc (T * ω), 0],
    ![0, Real.sin (T * ω), 0, Real.cos (T * ω), 0],
    ![0, 0, 0, 0, 1]]

/-- Equivalence of `ctMatrix` with the trigonometric quotient form away from `ω = 0`. -/
theorem ctMatrix_eq_of_ne_zero (T : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ctMatrix T ω =
      ![![1, Real.sin (T * ω) / ω, 0, -((1 - Real.cos (T * ω)) / ω), 0],
        ![0, Real.cos (T * ω), 0, -Real.sin (T * ω), 0],
        ![0, (1 - Real.cos (T * ω)) / ω, 1, Real.sin (T * ω) / ω, 0],
        ![0, Real.sin (T * ω), 0, Real.cos (T * ω), 0],
        ![0, 0, 0, 0, 1]] := by
  have h1 : T * Real.sinc (T * ω) = Real.sin (T * ω) / ω := by
    by_cases hT : T = 0
    · simp [hT]
    · have hTω : T * ω ≠ 0 := mul_ne_zero hT hω
      rw [Real.sinc_of_ne_zero hTω]
      field_simp
  have h2 : (T ^ 2 * ω / 2) * (Real.sinc (T * ω / 2)) ^ 2 = (1 - Real.cos (T * ω)) / ω := by
    have hcos : 1 - Real.cos (T * ω) = 2 * Real.sin (T * ω / 2) ^ 2 := by
      have hm := Real.cos_two_mul (T * ω / 2)
      have hcs := Real.cos_sq_add_sin_sq (T * ω / 2)
      rw [show 2 * (T * ω / 2) = T * ω by ring] at hm
      linarith
    by_cases hT : T = 0
    · simp [hT]
    · have hTω : T * ω / 2 ≠ 0 := div_ne_zero (mul_ne_zero hT hω) two_ne_zero
      rw [Real.sinc_of_ne_zero hTω, hcos]
      field_simp
  rw [ctMatrix, h1, h2]

/-- At zero turn rate `ω = 0`, `ctMatrix T 0` reduces cleanly to constant-velocity motion. -/
@[simp]
theorem ctMatrix_zero (T : ℝ) :
    ctMatrix T 0 =
      ![![1, T, 0, 0, 0],
        ![0, 1, 0, 0, 0],
        ![0, 0, 1, T, 0],
        ![0, 0, 0, 1, 0],
        ![0, 0, 0, 0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ctMatrix]

/-- Smooth 5D coordinated-turn transition map `f(x) = ctMatrix T (x 4) *ᵥ x`
(`eq:maneuveringmodel`). -/
noncomputable def ctTransition (T : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) :=
  (ctMatrix T (x 4)).toEuclideanLin x

/-- Global differentiability of `ctTransition T` on `ℝ⁵`, including along `ω = 0`. -/
theorem differentiable_ctTransition (T : ℝ) : Differentiable ℝ (ctTransition T) := by
  have hcoord : ∀ (i j : Fin 5), Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 5) ↦
      ctMatrix T (x 4) i j) := by
    have hx4 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 5) ↦ x 4) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).differentiable
    have hTω : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 5) ↦ T * x 4) :=
      hx4.const_mul T
    have hsin : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 5) ↦ Real.sin (T * x 4)) :=
      Real.differentiable_sin.comp hTω
    have hcos : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 5) ↦ Real.cos (T * x 4)) :=
      Real.differentiable_cos.comp hTω
    have hs1 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 5) ↦
        T * Real.sinc (T * x 4)) :=
      (differentiable_sinc.comp hTω).const_mul T
    have hs_half : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 5) ↦
        Real.sinc (T * x 4 / 2)) := by
      have h0 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 5) ↦
          Real.sinc ((T / 2) * x 4)) := differentiable_sinc.comp (hx4.const_mul (T / 2))
      have heq : (fun x : EuclideanSpace ℝ (Fin 5) ↦ Real.sinc (T * x 4 / 2)) =
          fun x ↦ Real.sinc ((T / 2) * x 4) := by
        ext x; congr 1; ring
      rwa [heq]
    have hs2 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 5) ↦
        (T ^ 2 * x 4 / 2) * (Real.sinc (T * x 4 / 2)) ^ 2) := fun x ↦ by
      have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ (T ^ 2 / 2) * y 4)
          ((T ^ 2 / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5) :
            EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).hasFDerivAt.const_mul (T ^ 2 / 2)
      have hd2 := (hs_half x).hasFDerivAt.pow 2
      have heq : (fun y : EuclideanSpace ℝ (Fin 5) ↦
            (T ^ 2 * y 4 / 2) * (Real.sinc (T * y 4 / 2)) ^ 2) =
          fun y ↦ ((T ^ 2 / 2) * y 4) * (Real.sinc (T * y 4 / 2)) ^ 2 := by
        ext y; ring
      rw [heq]
      exact (hd1.mul hd2).differentiableAt
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [ctMatrix, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    · exact differentiable_const 1
    · exact hs1
    · exact differentiable_const 0
    · exact hs2.neg
    · exact differentiable_const 0
    · exact differentiable_const 0
    · exact hcos
    · exact differentiable_const 0
    · exact hsin.neg
    · exact differentiable_const 0
    · exact differentiable_const 0
    · exact hs2
    · exact differentiable_const 1
    · exact hs1
    · exact differentiable_const 0
    · exact differentiable_const 0
    · exact hsin
    · exact differentiable_const 0
    · exact hcos
    · exact differentiable_const 0
    · exact differentiable_const 0
    · exact differentiable_const 0
    · exact differentiable_const 0
    · exact differentiable_const 0
    · exact differentiable_const 1
  have hfun : ctTransition T = fun x ↦ ∑ i : Fin 5,
      (∑ j : Fin 5, ctMatrix T (x 4) i j * x j) • EuclideanSpace.single i (1 : ℝ) := by
    ext x i
    simp [ctTransition, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Pi.single_apply]
  rw [hfun]
  refine Differentiable.fun_sum fun i _ ↦ ?_
  refine (Differentiable.fun_sum fun j _ ↦ ?_).smul_const _
  exact (hcoord i j).mul (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable

/-- Coordinated-turn process noise covariance `Q(T, q₁, q₂)` (`examples.tex`, lines 78–84). -/
noncomputable def ctProcessNoiseCov (T q₁ q₂ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![q₁ * T ^ 3 / 3, q₁ * T ^ 2 / 2, 0, 0, 0],
    ![q₁ * T ^ 2 / 2, q₁ * T, 0, 0, 0],
    ![0, 0, q₁ * T ^ 3 / 3, q₁ * T ^ 2 / 2, 0],
    ![0, 0, q₁ * T ^ 2 / 2, q₁ * T, 0],
    ![0, 0, 0, 0, q₂]]

/-- Symmetry of `ctProcessNoiseCov T q₁ q₂`. -/
theorem isSymm_ctProcessNoiseCov (T q₁ q₂ : ℝ) : (ctProcessNoiseCov T q₁ q₂).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit sum-of-squares decomposition of `v ⬝ᵥ ctProcessNoiseCov T q₁ q₂ *ᵥ v`. -/
private lemma dotProduct_ctProcessNoiseCov (T q₁ q₂ : ℝ) (v : Fin 5 → ℝ) :
    v ⬝ᵥ (ctProcessNoiseCov T q₁ q₂) *ᵥ v =
      q₁ * T * (T ^ 2 / 12 * v 0 ^ 2 + (T / 2 * v 0 + v 1) ^ 2) +
        q₁ * T * (T ^ 2 / 12 * v 2 ^ 2 + (T / 2 * v 2 + v 3) ^ 2) +
        q₂ * v 4 ^ 2 := by
  simp only [ctProcessNoiseCov, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Positive semidefiniteness of `ctProcessNoiseCov T q₁ q₂` whenever `T, q₁, q₂ ≥ 0`. -/
theorem posSemidef_ctProcessNoiseCov {T q₁ q₂ : ℝ} (hT : 0 ≤ T) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    (ctProcessNoiseCov T q₁ q₂).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_ctProcessNoiseCov T q₁ q₂)) fun v ↦ ?_
  rw [star_trivial, dotProduct_ctProcessNoiseCov]
  positivity

/-- Positive definiteness of `ctProcessNoiseCov T q₁ q₂` whenever `T, q₁, q₂ > 0`. -/
theorem posDef_ctProcessNoiseCov {T q₁ q₂ : ℝ} (hT : 0 < T) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    (ctProcessNoiseCov T q₁ q₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_ctProcessNoiseCov T q₁ q₂)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_ctProcessNoiseCov]
  have hv_exists : ∃ i : Fin 5, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hqT : 0 < q₁ * T := mul_pos hq₁ hT
  have h1 : 0 ≤ q₁ * T * (T ^ 2 / 12 * v 0 ^ 2 + (T / 2 * v 0 + v 1) ^ 2) := by positivity
  have h2 : 0 ≤ q₁ * T * (T ^ 2 / 12 * v 2 ^ 2 + (T / 2 * v 2 + v 3) ^ 2) := by positivity
  have h3 : 0 ≤ q₂ * v 4 ^ 2 := by positivity
  rcases hv_exists with ⟨i, hi⟩
  fin_cases i
  · have : 0 < q₁ * T * (T ^ 2 / 12 * v 0 ^ 2 + (T / 2 * v 0 + v 1) ^ 2) := by
      have : 0 < T ^ 2 / 12 * v 0 ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hi)
      nlinarith [sq_nonneg (T / 2 * v 0 + v 1)]
    linarith
  · have : 0 < q₁ * T * (T ^ 2 / 12 * v 0 ^ 2 + (T / 2 * v 0 + v 1) ^ 2) := by
      by_cases h0 : v 0 = 0
      · have hsq : 0 < (T / 2 * v 0 + v 1) ^ 2 := by
          rw [h0, mul_zero, zero_add]; exact sq_pos_of_ne_zero hi
        exact mul_pos hqT (add_pos_of_nonneg_of_pos (by positivity) hsq)
      · have : 0 < T ^ 2 / 12 * v 0 ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero h0)
        nlinarith [sq_nonneg (T / 2 * v 0 + v 1)]
    linarith
  · have : 0 < q₁ * T * (T ^ 2 / 12 * v 2 ^ 2 + (T / 2 * v 2 + v 3) ^ 2) := by
      have : 0 < T ^ 2 / 12 * v 2 ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hi)
      nlinarith [sq_nonneg (T / 2 * v 2 + v 3)]
    linarith
  · have : 0 < q₁ * T * (T ^ 2 / 12 * v 2 ^ 2 + (T / 2 * v 2 + v 3) ^ 2) := by
      by_cases h2z : v 2 = 0
      · have hsq : 0 < (T / 2 * v 2 + v 3) ^ 2 := by
          rw [h2z, mul_zero, zero_add]; exact sq_pos_of_ne_zero hi
        exact mul_pos hqT (add_pos_of_nonneg_of_pos (by positivity) hsq)
      · have : 0 < T ^ 2 / 12 * v 2 ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero h2z)
        nlinarith [sq_nonneg (T / 2 * v 2 + v 3)]
    linarith
  · have : 0 < q₂ * v 4 ^ 2 := mul_pos hq₂ (sq_pos_of_ne_zero hi)
    linarith

/-- Linear Cartesian-position observation matrix `[[1,0,0,0,0],[0,0,1,0,0]]`
(`examples.tex`, line 86). -/
def ctObsMatrix : Matrix (Fin 2) (Fin 5) ℝ :=
  ![![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0]]

/-- Linear Cartesian-position observation map `ctObsFun x = ctObsMatrix *ᵥ x`. -/
noncomputable def ctObsFun (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 2) :=
  ctObsMatrix.toEuclideanLin x

/-- Analytical linearization of `ctObsFun` is constant `(ctObsMatrix, 0, 0)`. -/
lemma analyticalAffine_ctObsFun (xbar : EuclideanSpace ℝ (Fin 5))
    (Pbar : Matrix (Fin 5) (Fin 5) ℝ) :
    analyticalAffine ctObsFun xbar Pbar = (ctObsMatrix, 0, 0) := by
  have hax := analyticalLinearization_eq_of_affine ctObsMatrix 0 (g := ctObsFun)
    (fun z ↦ by simp [ctObsFun]) xbar
  simp [analyticalAffine_def, hax.1, hax.2]

/-- Stagnation of standard IEKF on the linear-observation coordinated-turn model
(`examples.tex`, line 161): `standardIteratedFilter` makes zero progress after iteration `0`
because the linear observation Jacobian never changes. -/
theorem ct_iekf_stagnates (T : ℝ) (Q : Matrix (Fin 5) (Fin 5) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 5)) (P₀ : Matrix (Fin 5) (Fin 5) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    standardIteratedFilter (analyticalAffine (ctTransition T)) (analyticalAffine ctObsFun)
        Q R x₀ P₀ y n =
      standardIteratedFilter (analyticalAffine (ctTransition T)) (analyticalAffine ctObsFun)
        Q R x₀ P₀ y 0 := by
  simp only [standardIteratedFilter_def, Function.iterate_succ_apply', analyticalAffine_ctObsFun]

private noncomputable def ctEx_A₀ : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 0, 1, 1, 1 / 2],
    ![0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 1]]

private lemma analyticalAffine_ctTransition_at_e1 :
    let x₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 1, 0, 0, 0]
    analyticalAffine (ctTransition 1) x₀ 1 = (ctEx_A₀, 0, 0) := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 1, 0, 0, 0]
  have px : ∀ k : Fin 5, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ x k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) x₀ := fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hx4 : x₀ 4 = 0 := rfl
  have hx4_1 : (1 : ℝ) * x₀ 4 = 0 := by simp [hx4]
  have hx4_half : (1 / 2 : ℝ) * x₀ 4 = 0 := by simp [hx4]
  have h1x4 := (px 4).const_mul (1 : ℝ)
  have hS1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ (1 : ℝ) * Real.sinc ((1 : ℝ) * x 4))
      (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) x₀ := by
    have hs := (show HasDerivAt Real.sinc 0 ((1 : ℝ) * x₀ 4) by
      rw [hx4_1]; exact hasDerivAt_sinc_zero).comp_hasFDerivAt x₀ h1x4
    refine (hs.const_mul (1 : ℝ)).congr_fderiv ?_
    ext v; simp
  have hS2 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ (1 ^ 2 * x 4 / 2) * (Real.sinc (1 * x 4 / 2)) ^ 2)
      ((1 / 2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5) :
        EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ)) x₀ := by
    have hhalf := (px 4).const_mul (1 / 2 : ℝ)
    have hsinc_half := (show HasDerivAt Real.sinc 0 ((1 / 2 : ℝ) * x₀ 4) by
      rw [hx4_half]; exact hasDerivAt_sinc_zero).comp_hasFDerivAt x₀ hhalf
    have hprod := hhalf.mul (hsinc_half.pow 2)
    have heq : (fun x : EuclideanSpace ℝ (Fin 5) ↦
          (1 ^ 2 * x 4 / 2) * (Real.sinc (1 * x 4 / 2)) ^ 2) =
        fun x ↦ ((1 / 2 : ℝ) * x 4) * (Real.sinc ((1 / 2 : ℝ) * x 4)) ^ 2 := by
      ext x; ring_nf
    rw [heq]
    refine hprod.congr_fderiv ?_
    ext v
    simp [hx4, Real.sinc_zero, smul_eq_mul]
  have hcos : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ Real.cos ((1 : ℝ) * x 4))
      (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) x₀ := by
    have hc := (Real.hasDerivAt_cos ((1 : ℝ) * x₀ 4)).comp_hasFDerivAt x₀ h1x4
    refine hc.congr_fderiv ?_
    ext v; simp [hx4]
  have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ Real.sin (1 * x 4))
      (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)) x₀ := by
    have hs := (Real.hasDerivAt_sin ((1 : ℝ) * x₀ 4)).comp_hasFDerivAt x₀ h1x4
    refine hs.congr_fderiv ?_
    ext v; simp [hx4]
  have hr0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ ctTransition 1 x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)) x₀ := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 5) ↦ ctTransition 1 x 0) =
        fun x ↦ x 0 + (1 * Real.sinc (1 * x 4)) * x 1 -
          ((1 ^ 2 * x 4 / 2) * (Real.sinc (1 * x 4 / 2)) ^ 2) * x 3 := by
      ext x
      simp_rw [ctTransition, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      simp [ctMatrix]
      ring
    rw [heq]
    have hm1 := hS1.mul (px 1)
    have hm2 := hS2.mul (px 3)
    convert ((px 0).add hm1).sub hm2 using 1
    ext v; simp [x₀]
  have hr1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ ctTransition 1 x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)) x₀ := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 5) ↦ ctTransition 1 x 1) =
        fun x ↦ Real.cos (1 * x 4) * x 1 - Real.sin (1 * x 4) * x 3 := by
      ext x
      simp_rw [ctTransition, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      simp [ctMatrix]
      ring
    rw [heq]
    convert (hcos.mul (px 1)).sub (hsin.mul (px 3)) using 1
    ext v; simp [x₀]
  have hr2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ ctTransition 1 x 2)
      ((1 / 2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5) :
          EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) +
        EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5) +
        EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)) x₀ := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 5) ↦ ctTransition 1 x 2) =
        fun x ↦ ((1 ^ 2 * x 4 / 2) * (Real.sinc (1 * x 4 / 2)) ^ 2) * x 1 + x 2 +
          (1 * Real.sinc (1 * x 4)) * x 3 := by
      ext x
      simp_rw [ctTransition, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      simp [ctMatrix]
    rw [heq]
    convert ((hS2.mul (px 1)).add (px 2)).add (hS1.mul (px 3)) using 1
    ext v; simp [x₀]
  have hr3 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ ctTransition 1 x 3)
      (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5) + EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)) x₀ := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 5) ↦ ctTransition 1 x 3) =
        fun x ↦ Real.sin (1 * x 4) * x 1 + Real.cos (1 * x 4) * x 3 := by
      ext x
      simp_rw [ctTransition, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      simp [ctMatrix]
    rw [heq]
    convert (hsin.mul (px 1)).add (hcos.mul (px 3)) using 1
    ext v; simp [x₀]
  have hr4 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ ctTransition 1 x 4)
      (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)) x₀ := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 5) ↦ ctTransition 1 x 4) = fun x ↦ x 4 := by
      ext x
      simp_rw [ctTransition, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      simp [ctMatrix]
    rw [heq]; exact px 4
  have hfull : HasFDerivAt (ctTransition 1) ctEx_A₀.toEuclideanLin.toContinuousLinearMap x₀ := by
    have hfun : ctTransition 1 = fun x ↦
        ∑ i : Fin 5, ctTransition 1 x i • EuclideanSpace.single i (1 : ℝ) := by
      ext x i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hfun]
    have hsum := ((hr0.smul_const (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))).add
      (hr1.smul_const (EuclideanSpace.single (1 : Fin 5) (1 : ℝ)))).add
      (((hr2.smul_const (EuclideanSpace.single (2 : Fin 5) (1 : ℝ))).add
        (hr3.smul_const (EuclideanSpace.single (3 : Fin 5) (1 : ℝ)))).add
        (hr4.smul_const (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))))
    have hsum_eq : (fun x : EuclideanSpace ℝ (Fin 5) ↦
          ∑ i : Fin 5, ctTransition 1 x i • EuclideanSpace.single i (1 : ℝ)) =
        fun x ↦ (ctTransition 1 x 0 • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
          ctTransition 1 x 1 • EuclideanSpace.single (1 : Fin 5) (1 : ℝ)) +
          ((ctTransition 1 x 2 • EuclideanSpace.single (2 : Fin 5) (1 : ℝ) +
            ctTransition 1 x 3 • EuclideanSpace.single (3 : Fin 5) (1 : ℝ)) +
            ctTransition 1 x 4 • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) := by
      ext x i; simp [Fin.sum_univ_five]; abel
    rw [hsum_eq]
    refine hsum.congr_fderiv ?_
    ext v i
    fin_cases i <;>
      simp [ctEx_A₀, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_five] <;>
      ring
  have hA : analyticalLinearizationMatrix (ctTransition 1) x₀ = ctEx_A₀ := by
    ext i j
    rw [analyticalLinearizationMatrix_apply, hfull.fderiv]
    simp [Matrix.toLpLin_apply]
  have hb : analyticalLinearizationOffset (ctTransition 1) x₀ = 0 := by
    ext i
    rw [analyticalLinearizationOffset_apply, hA]
    fin_cases i <;>
      simp_rw [ctTransition, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
      simp [ctMatrix, ctEx_A₀, x₀]
  simp [analyticalAffine_def, hA, hb]

private def ctEx_Qinv : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![12, -6, 0, 0, 0], ![-6, 4, 0, 0, 0], ![0, 0, 12, -6, 0],
    ![0, 0, -6, 4, 0], ![0, 0, 0, 0, 1]]

private lemma ctEx_Qinv_eq : (ctProcessNoiseCov 1 1 1)⁻¹ = ctEx_Qinv := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [ctProcessNoiseCov, ctEx_Qinv, Matrix.of_apply, Fin.sum_univ_five, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.one_apply_eq] <;>
    norm_num

private lemma ctEx_mul_init :
    let Q := ctProcessNoiseCov 1 1 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P₀ : Matrix (Fin 5) (Fin 5) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 1, 0, 0, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 43 / 6]
    let xSmooth0 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 1, 2, 2, 1]
    let xFilt0 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 1, 31 / 6, 4, 1]
    jointTwoStepPrecision P₀ Q R ctEx_A₀ ctObsMatrix *ᵥ Sum.elim xSmooth0.ofLp xFilt0.ofLp =
      Sum.elim (P₀⁻¹ *ᵥ x₀.ofLp - ctEx_A₀ᵀ *ᵥ (Q⁻¹ *ᵥ (0 : EuclideanSpace ℝ (Fin 5)).ofLp))
        (Q⁻¹ *ᵥ (0 : EuclideanSpace ℝ (Fin 5)).ofLp +
          ctObsMatrixᵀ *ᵥ (R⁻¹ *ᵥ (y.ofLp - (0 : EuclideanSpace ℝ (Fin 2)).ofLp))) := by
  dsimp only
  have hI5 : (1 : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hI2 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [jointTwoStepPrecision_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hI5, hI2, ctEx_Qinv_eq, Matrix.add_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec, WithLp.ofLp_zero, sub_zero]
  ext (i | i)
  · simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    simp_rw [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_five]
    fin_cases i <;> simp [ctEx_A₀, ctEx_Qinv] <;> norm_num
  · simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply]
    simp_rw [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_five, Fin.sum_univ_two]
    fin_cases i <;> simp [ctObsMatrix, ctEx_A₀, ctEx_Qinv] <;> norm_num

/-- **Section V-B DIEKF vs IEKF separation (`examples.tex`, line 161)**: even when the
observation model `ctObsFun` is strictly linear, `difFilter` (`DIEKF`) strictly separates from
`standardIteratedFilter` (`IEKF`) after iteration `1` because `ctTransition` is nonlinear and
`DIEKF` re-linearizes `ctTransition` around the non-prior smoothed estimate `xSmooth⁰`. -/
theorem exists_ct_diekf_ne_iekf :
    let Q := ctProcessNoiseCov 1 1 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P₀ : Matrix (Fin 5) (Fin 5) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 1, 0, 0, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 43 / 6]
    let diekf1 := difFilter (analyticalAffine (ctTransition 1)) (analyticalAffine ctObsFun)
      Q R x₀ P₀ y 1
    let iekf1 := standardIteratedFilter (analyticalAffine (ctTransition 1))
      (analyticalAffine ctObsFun) Q R x₀ P₀ y 1
    iekf1 = standardIteratedFilter (analyticalAffine (ctTransition 1)) (analyticalAffine ctObsFun)
        Q R x₀ P₀ y 0 ∧
      diekf1.2.2.1 ≠ iekf1.1 := by
  dsimp only
  set Q := ctProcessNoiseCov 1 1 1
  set R : Matrix (Fin 2) (Fin 2) ℝ := 1
  set P₀ : Matrix (Fin 5) (Fin 5) ℝ := 1
  set x₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 1, 0, 0, 0]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 43 / 6]
  have hstag := ct_iekf_stagnates 1 Q R x₀ P₀ y 1
  refine ⟨hstag, ?_⟩
  have hP₀ : P₀.PosDef := Matrix.PosDef.one
  have hQ : Q.PosDef := posDef_ctProcessNoiseCov one_pos one_pos one_pos
  have hR : R.PosDef := Matrix.PosDef.one
  set Qinv : Matrix (Fin 5) (Fin 5) ℝ := ctEx_Qinv
  have hQinv : Q⁻¹ = Qinv := ctEx_Qinv_eq
  set A₀ : Matrix (Fin 5) (Fin 5) ℝ := ctEx_A₀
  set xSmooth0 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 1, 2, 2, 1]
  set xFilt0 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 1, 31 / 6, 4, 1]
  have hmul_init : jointTwoStepPrecision P₀ Q R A₀ ctObsMatrix *ᵥ
        Sum.elim xSmooth0.ofLp xFilt0.ofLp =
      Sum.elim (P₀⁻¹ *ᵥ x₀.ofLp - A₀ᵀ *ᵥ (Q⁻¹ *ᵥ (0 : EuclideanSpace ℝ (Fin 5)).ofLp))
        (Q⁻¹ *ᵥ (0 : EuclideanSpace ℝ (Fin 5)).ofLp +
          ctObsMatrixᵀ *ᵥ (R⁻¹ *ᵥ (y.ofLp - (0 : EuclideanSpace ℝ (Fin 2)).ofLp))) :=
    ctEx_mul_init
  have hnorm0 := inv_jointTwoStepPrecision_mulVec_eq A₀ ctObsMatrix x₀ 0 y 0 hP₀ hQ hR
  dsimp only at hnorm0
  have hJ0 : IsUnit (jointTwoStepPrecision P₀ Q R A₀ ctObsMatrix) :=
    (posDef_jointTwoStepPrecision A₀ ctObsMatrix hP₀ hQ hR).isUnit
  have hsol0 : Sum.elim xSmooth0.ofLp xFilt0.ofLp =
      (jointTwoStepPrecision P₀ Q R A₀ ctObsMatrix)⁻¹ *ᵥ
        Sum.elim (P₀⁻¹ *ᵥ x₀.ofLp - A₀ᵀ *ᵥ (Q⁻¹ *ᵥ (0 : EuclideanSpace ℝ (Fin 5)).ofLp))
          (Q⁻¹ *ᵥ (0 : EuclideanSpace ℝ (Fin 5)).ofLp +
            ctObsMatrixᵀ *ᵥ (R⁻¹ *ᵥ (y.ofLp - (0 : EuclideanSpace ℝ (Fin 2)).ofLp))) := by
    rw [← hmul_init, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ0), Matrix.one_mulVec]
  have haff0 : analyticalAffine (ctTransition 1) x₀ P₀ = (A₀, 0, 0) :=
    analyticalAffine_ctTransition_at_e1
  have hs0_sol : (difInit (analyticalAffine (ctTransition 1)) (analyticalAffine ctObsFun)
        Q R x₀ P₀ y).1 = xSmooth0 ∧
      (difInit (analyticalAffine (ctTransition 1)) (analyticalAffine ctObsFun)
        Q R x₀ P₀ y).2.2.1 = xFilt0 := by
    have heq0 := hsol0.trans hnorm0
    rw [difInit_def]
    dsimp only
    rw [difSingleStep_def]
    dsimp only
    rw [haff0, analyticalAffine_ctObsFun]
    dsimp only
    have hq0 : Q + (0 : Matrix (Fin 5) (Fin 5) ℝ) = Q := add_zero Q
    have hr0 : R + (0 : Matrix (Fin 2) (Fin 2) ℝ) = R := add_zero R
    rw [kfTimeUpdateMean_def, kfTimeUpdateCov_eq_kalmanTimeUpdateCov, kfMeasUpdateMean_def,
      hq0, hr0]
    constructor
    · ext i; exact (congr_fun heq0 (Sum.inl i)).symm
    · ext i; exact (congr_fun heq0 (Sum.inr i)).symm
  have hiekf0 : (standardIteratedFilter (analyticalAffine (ctTransition 1))
      (analyticalAffine ctObsFun) Q R x₀ P₀ y 0).1 = xFilt0 := by
    have h0 := (difFilter_zero_eq_difInit (analyticalAffine (ctTransition 1))
      (analyticalAffine ctObsFun) Q R x₀ P₀ y).2
    rw [difFilter_def, difInnerLoop_def, Function.iterate_zero_apply] at h0
    rw [← hs0_sol.2]
    exact (congrArg Prod.fst h0).symm
  rw [hstag, hiekf0]
  intro hdiekf_eq
  rw [difFilter_def, difInnerLoop_def, Function.iterate_one] at hdiekf_eq
  set init := difInit (analyticalAffine (ctTransition 1)) (analyticalAffine ctObsFun) Q R x₀ P₀ y
  change (difSingleStep (analyticalAffine (ctTransition 1)) (analyticalAffine ctObsFun)
      Q R x₀ P₀ y init.1 init.2.1 init.2.2.1 init.2.2.2).2.2.1 = xFilt0 at hdiekf_eq
  rw [hs0_sol.1] at hdiekf_eq
  set A₁ := analyticalLinearizationMatrix (ctTransition 1) xSmooth0
  set b₁ := analyticalLinearizationOffset (ctTransition 1) xSmooth0
  set xSmooth1 := (difSingleStep (analyticalAffine (ctTransition 1)) (analyticalAffine ctObsFun)
      Q R x₀ P₀ y xSmooth0 init.2.1 init.2.2.1 init.2.2.2).1
  have hnorm1 := jointTwoStepPrecision_mulVec_smooth_filt A₁ ctObsMatrix x₀ b₁ y 0 hP₀ hQ hR
  dsimp only at hnorm1
  have hωf1 : (analyticalAffine (ctTransition 1) xSmooth0 init.2.1).2.2 = 0 := rfl
  have hq0 : Q + (0 : Matrix (Fin 5) (Fin 5) ℝ) = Q := add_zero Q
  have hr0 : R + (0 : Matrix (Fin 2) (Fin 2) ℝ) = R := add_zero R
  have hxS1 : (rtsSmoothMean x₀ (A₁.toEuclideanLin x₀ + b₁)
      ((A₁.toEuclideanLin x₀ + b₁) +
        (kalmanFilterGain ctObsMatrix R (kalmanTimeUpdateCov A₁ 1 Q P₀)).toEuclideanLin
          (y - ctObsMatrix.toEuclideanLin (A₁.toEuclideanLin x₀ + b₁) - 0))
      (rtsSmoothingGain A₁ Q P₀)) = xSmooth1 := by
    dsimp only [xSmooth1]
    rw [difSingleStep_def]
    dsimp only
    rw [analyticalAffine_ctObsFun]
    dsimp only
    rw [hωf1, hq0, hr0, kfTimeUpdateMean_def, kfTimeUpdateCov_eq_kalmanTimeUpdateCov,
      kfMeasUpdateMean_def]
    rfl
  have hxF1 : ((A₁.toEuclideanLin x₀ + b₁) +
      (kalmanFilterGain ctObsMatrix R (kalmanTimeUpdateCov A₁ 1 Q P₀)).toEuclideanLin
        (y - ctObsMatrix.toEuclideanLin (A₁.toEuclideanLin x₀ + b₁) - 0)) = xFilt0 := by
    rw [← hdiekf_eq, difSingleStep_def]
    dsimp only
    rw [analyticalAffine_ctObsFun]
    dsimp only
    rw [hωf1, hq0, hr0, kfTimeUpdateMean_def, kfTimeUpdateCov_eq_kalmanTimeUpdateCov,
      kfMeasUpdateMean_def]
    rfl
  rw [hxS1, hxF1] at hnorm1
  have heq1_vec : P₀⁻¹ *ᵥ xSmooth1.ofLp + (A₁ᵀ * Q⁻¹ * A₁) *ᵥ xSmooth1.ofLp -
      (A₁ᵀ * Q⁻¹) *ᵥ xFilt0.ofLp = P₀⁻¹ *ᵥ x₀.ofLp - A₁ᵀ *ᵥ (Q⁻¹ *ᵥ b₁.ofLp) := by
    have h := congrArg (fun v : Fin 5 ⊕ Fin 5 → ℝ ↦ v ∘ Sum.inl) hnorm1
    ext i
    simpa [jointTwoStepPrecision_def, Matrix.fromBlocks_mulVec, Matrix.add_mulVec,
      Matrix.neg_mulVec, sub_eq_add_neg] using congr_fun h i
  have heq2_vec : -(Q⁻¹ * A₁) *ᵥ xSmooth1.ofLp + (Q⁻¹ + ctObsMatrixᵀ * R⁻¹ * ctObsMatrix) *ᵥ
      xFilt0.ofLp = Q⁻¹ *ᵥ b₁.ofLp + ctObsMatrixᵀ *ᵥ (R⁻¹ *ᵥ (y.ofLp - 0)) := by
    have h := congrArg (fun v : Fin 5 ⊕ Fin 5 → ℝ ↦ v ∘ Sum.inr) hnorm1
    ext i
    simpa [jointTwoStepPrecision_def, Matrix.fromBlocks_mulVec, Matrix.add_mulVec,
      Matrix.neg_mulVec] using congr_fun h i
  have hI5 : (1 : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hI2 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hQdiff : Q⁻¹ *ᵥ (A₁ *ᵥ xSmooth1.ofLp + b₁.ofLp - xFilt0.ofLp) =
      (![0, 0, -2, 0, 0] : Fin 5 → ℝ) := by
    ext i
    have hi := congr_fun heq2_vec i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Matrix.neg_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, R, hI2, Matrix.one_mulVec, Matrix.mulVec_sub,
      hQinv, Qinv, xFilt0, y, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_five, Fin.sum_univ_two] at hi ⊢
    fin_cases i <;> simp [ctObsMatrix] at hi ⊢ <;> linarith
  have hr4_all : ∀ x : EuclideanSpace ℝ (Fin 5), ctTransition 1 x 4 = x 4 := fun x ↦ by
    simp_rw [ctTransition, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    simp [ctMatrix]
  have hA1_row4 : ∀ j : Fin 5, A₁ 4 j = if j = 4 then 1 else 0 := fun j ↦ by
    have hd4 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ ctTransition 1 x 4)
        (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)) xSmooth0 := by
      rw [show (fun x : EuclideanSpace ℝ (Fin 5) ↦ ctTransition 1 x 4) = fun x ↦ x 4 from
        funext hr4_all]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).hasFDerivAt
    have hcomp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 5) ↦ ctTransition 1 x 4)
        ((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).comp
          (fderiv ℝ (ctTransition 1) xSmooth0)) xSmooth0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).hasFDerivAt.comp xSmooth0
        (differentiable_ctTransition 1 xSmooth0).hasFDerivAt
    have hproj := hd4.unique hcomp
    dsimp only [A₁]
    rw [analyticalLinearizationMatrix_apply]
    have hev := congrArg (fun L : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single j (1 : ℝ))) hproj
    simpa [PiLp.single_apply, eq_comm] using hev.symm
  have hb1_4 : b₁ 4 = 0 := by
    rw [analyticalLinearizationOffset_apply, toEuclideanLin_eval_eq_sum]
    change (ctTransition 1 xSmooth0) 4 - ∑ x, A₁ 4 x * xSmooth0 x = 0
    simp [hr4_all, hA1_row4]
  have hrow4_diff := congr_fun hQdiff 4
  have hxS1_4 : xSmooth1 4 = 1 := by
    simp only [hQinv, Qinv, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at hrow4_diff
    simp [ctEx_Qinv, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hA1_row4, hb1_4,
      xFilt0] at hrow4_diff
    linarith
  have hrow4_eq1 := congr_fun heq1_vec 4
  have hA1_24 : A₁ 2 4 = 1 / 2 := by
    have hrhs_q : (A₁ᵀ * Q⁻¹ * A₁) *ᵥ xSmooth1.ofLp - (A₁ᵀ * Q⁻¹) *ᵥ xFilt0.ofLp +
        A₁ᵀ *ᵥ (Q⁻¹ *ᵥ b₁.ofLp) =
        A₁ᵀ *ᵥ (Q⁻¹ *ᵥ (A₁ *ᵥ xSmooth1.ofLp + b₁.ofLp - xFilt0.ofLp)) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
      abel
    have h4 : (P₀⁻¹ *ᵥ xSmooth1.ofLp) 4 +
        (A₁ᵀ *ᵥ (Q⁻¹ *ᵥ (A₁ *ᵥ xSmooth1.ofLp + b₁.ofLp - xFilt0.ofLp))) 4 =
        (P₀⁻¹ *ᵥ x₀.ofLp) 4 := by
      have hsub := congr_fun hrhs_q 4
      simp only [Pi.add_apply, Pi.sub_apply] at hrow4_eq1 hsub
      linarith
    rw [hQdiff] at h4
    simp only [P₀, hI5, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_five,
      hxS1_4] at h4
    simp [x₀] at h4
    linarith
  have hA1_24_val : A₁ 2 4 = 3 * Real.cos 1 - Real.sin 1 - 1 := by
    have hcomp_deriv : HasDerivAt (fun t : ℝ ↦
        ctTransition 1 (xSmooth0 + t • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 2)
        (3 * Real.cos 1 - Real.sin 1 - 1) 0 := by
      have hcoord : ∀ t : ℝ, ctTransition 1 (xSmooth0 + t • EuclideanSpace.single (4 : Fin 5) 1) 2 =
          ((1 + t) / 2 * (Real.sinc ((1 + t) / 2)) ^ 2) * 1 + 2 + Real.sinc (1 + t) * 2 := by
        intro t
        simp_rw [ctTransition, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        simp [ctMatrix, xSmooth0, PiLp.add_apply, PiLp.smul_apply]
      simp_rw [hcoord]
      have hev : (fun t : ℝ ↦ ((1 + t) / 2 * (Real.sinc ((1 + t) / 2)) ^ 2) * 1 + 2 +
            Real.sinc (1 + t) * 2) =ᶠ[𝓝 (0 : ℝ)]
          fun t ↦ (1 - Real.cos (1 + t)) / (1 + t) + 2 + 2 * (Real.sin (1 + t) / (1 + t)) := by
        have hmem : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 one_pos
        filter_upwards [hmem] with t ht
        have h1t : 1 + t ≠ 0 := by
          have : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
          linarith [(abs_lt.mp this).1]
        have hm := congrFun (congrFun (ctMatrix_eq_of_ne_zero 1 h1t) 2) 1
        have hm' := congrFun (congrFun (ctMatrix_eq_of_ne_zero 1 h1t) 2) 3
        simp only [ctMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_pow, one_mul] at hm hm'
        rw [hm, hm']
        ring
      have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      have hcos_d : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos (1 + t)) (Real.sin 1) 0 :=
        (((Real.hasDerivAt_cos (1 + 0)).comp 0 hadd).const_sub 1).congr_deriv (by simp)
      have hsin_d : HasDerivAt (fun t : ℝ ↦ Real.sin (1 + t)) (Real.cos 1) 0 :=
        ((Real.hasDerivAt_sin (1 + 0)).comp 0 hadd).congr_deriv (by simp)
      have hdiv1 := hcos_d.div hadd (by norm_num)
      have hdiv2 := hsin_d.div hadd (by norm_num)
      have htot := ((hdiv1.add_const 2).add (hdiv2.const_mul 2))
      refine (htot.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [add_zero]
      ring
    have hline : HasDerivAt (fun t : ℝ ↦
        ctTransition 1 (xSmooth0 + t • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 2)
        (fderiv ℝ (ctTransition 1) xSmooth0 (EuclideanSpace.single (4 : Fin 5) 1) 2) 0 := by
      have hline0 :
          HasDerivAt (fun t : ℝ ↦ xSmooth0 + t • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))
            (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (4 : Fin 5)
          (1 : ℝ))).const_add xSmooth0).congr_deriv (by simp)
      have hx0 : xSmooth0 + (0 : ℝ) • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) = xSmooth0 := by
        simp
      have hfull :=
        (hx0.symm ▸ (differentiable_ctTransition 1 xSmooth0).hasFDerivAt).comp_hasDerivAt 0 hline0
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).hasFDerivAt.comp_hasDerivAt 0
        hfull).congr_deriv (by rw [hx0]; rfl)
    dsimp only [A₁]
    rw [analyticalLinearizationMatrix_apply]
    exact hline.unique hcomp_deriv
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hsqrt2_hi : Real.sqrt 2 < 142 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt2_lo : 140 / 100 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hcos1 : Real.cos 1 < 71 / 100 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
      (show Real.pi / 4 < 1 by linarith)
    rw [Real.cos_pi_div_four] at hlt
    linarith
  have hsin1 : 7 / 10 < Real.sin 1 := by
    have hsin_lt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ Real.pi / 4 by linarith) (by linarith)
      (show Real.pi / 4 < 1 by linarith)
    rw [Real.sin_pi_div_four] at hsin_lt
    linarith
  linarith

end ManeuveringTargetTracking

/-! ### 3. Section V-C: Acoustic Localization (TDOA) -/

section AcousticLocalization

/-- Extracts the 2D Cartesian position `[p^x, p^y]` from the 5D state vector. -/
noncomputable def tdoaExtractPosCLM :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.of ![![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0]] :
    Matrix (Fin 2) (Fin 5) ℝ).toEuclideanLin.toContinuousLinearMap

/-- Repaired 4-microphone distance-TDOA position observation `j ↦ ‖p - s 0‖ - ‖p - s j.succ‖`
(`examples.tex`, , corrected from `r¹ - rʲ` to `r¹ - r^{j+1}`). -/
noncomputable def tdoaObsPos (s : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ ‖p - s 0‖ - ‖p - s j.succ‖

/-- Full 5D-state TDOA observation model `h(x) = tdoaObsPos s (tdoaExtractPos x)`. -/
noncomputable def tdoaStateObs (s : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 3) :=
  tdoaObsPos s (tdoaExtractPosCLM x)

/-- Printed 1-indexed TDOA formula `j ↦ ‖p - s 0‖ - ‖p - s j‖` (`examples.tex`, line 175)
before shifting `j` to `j + 1`. -/
noncomputable def tdoaObsPosBuggy (s : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ ‖p - s 0‖ - ‖p - s ⟨j.val, by omega⟩‖

/-- Exact Fréchet derivative of `tdoaObsPos s` away from the four microphone positions
`s 0, s 1, s 2, s 3` (`examples.tex`, ). -/
theorem hasFDerivAt_tdoaObsPos (s : Fin 4 → EuclideanSpace ℝ (Fin 2))
    {p : EuclideanSpace ℝ (Fin 2)} (hp0 : p ≠ s 0) (hpj : ∀ j : Fin 3, p ≠ s j.succ) :
    let u₀ : EuclideanSpace ℝ (Fin 2) := ‖p - s 0‖⁻¹ • (p - s 0)
    let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun j ↦ ‖p - s j.succ‖⁻¹ • (p - s j.succ)
    let Jpos : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun j i ↦ (u₀ - u j) i
    HasFDerivAt (tdoaObsPos s) Jpos.toEuclideanLin.toContinuousLinearMap p := by
  dsimp only
  let u₀ : EuclideanSpace ℝ (Fin 2) := ‖p - s 0‖⁻¹ • (p - s 0)
  let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun j ↦ ‖p - s j.succ‖⁻¹ • (p - s j.succ)
  let Jpos : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun j i ↦ (u₀ - u j) i
  have hnorm : ∀ k : Fin 4, p ≠ s k →
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q - s k‖)
        (‖p - s k‖⁻¹ • innerSL ℝ (p - s k)) p := fun k hk ↦ by
    have hsub : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q - s k)
        (ContinuousLinearMap.id ℝ _) p := (ContinuousLinearMap.id ℝ _).hasFDerivAt.sub_const (s k)
    exact (TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hk)).comp p hsub
  have hcoord : ∀ j : Fin 3,
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q - s 0‖ - ‖q - s j.succ‖)
        (innerSL ℝ (u₀ - u j)) p := fun j ↦ by
    have hdiff := (hnorm 0 hp0).sub (hnorm j.succ (hpj j))
    refine hdiff.congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, u₀, u, inner_sub_left,
      inner_smul_left, starRingEnd_apply, star_trivial]
  have hfun : tdoaObsPos s = fun q ↦
      ∑ j : Fin 3, (‖q - s 0‖ - ‖q - s j.succ‖) • EuclideanSpace.single j (1 : ℝ) := by
    ext q j
    simp [tdoaObsPos, Finset.sum_apply, Pi.single_apply]
  rw [hfun]
  have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    (hcoord j).smul_const (EuclideanSpace.single j (1 : ℝ))
  refine hsum.congr_fderiv ?_
  ext v j
  dsimp only [u₀, u, Jpos]
  fin_cases j <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] <;>
    ring

/-- Microphone difference matrix `B` mapping 4 independent microphone noises
`[ν₁, ν₂, ν₃, ν₄]ᵀ` to the 3 TDOA differences `[ν₁ - ν₂, ν₁ - ν₃, ν₁ - ν₄]ᵀ`. -/
def tdoaDiffMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![1, -1, 0, 0],
    ![1, 0, -1, 0],
    ![1, 0, 0, -1]]

/-- TDOA measurement noise covariance matrix `R = σ₁² 11ᵀ + diag(σ₂², σ₃², σ₄²)`
(`examples.tex`, line 182). -/
noncomputable def tdoaCov (σ₁ σ₂ σ₃ σ₄ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  σ₁ ^ 2 • Matrix.of (fun _ _ ↦ (1 : ℝ)) + Matrix.diagonal ![σ₂ ^ 2, σ₃ ^ 2, σ₄ ^ 2]

/-- Exact factorization `B * diag(σ₁², σ₂², σ₃², σ₄²) * Bᵀ = tdoaCov σ₁ σ₂ σ₃ σ₄`. -/
theorem tdoaDiffMatrix_mul_diag_mul_transpose (σ₁ σ₂ σ₃ σ₄ : ℝ) :
    tdoaDiffMatrix * Matrix.diagonal ![σ₁ ^ 2, σ₂ ^ 2, σ₃ ^ 2, σ₄ ^ 2] * tdoaDiffMatrixᵀ =
      tdoaCov σ₁ σ₂ σ₃ σ₄ := by
  ext i j
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [tdoaDiffMatrix, tdoaCov, Matrix.diagonal_apply, Fin.sum_univ_four]

/-- Gaussian pushforward derivation of `tdoaCov`: transforming 4 independent microphone noises
`ν ~ N(0, diag(σ₁², σ₂², σ₃², σ₄²))` by `tdoaDiffMatrix` yields `N(0, tdoaCov σ₁ σ₂ σ₃ σ₄)`. -/
theorem tdoaNoise_distrib_eq (σ₁ σ₂ σ₃ σ₄ : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
        (Matrix.diagonal ![σ₁ ^ 2, σ₂ ^ 2, σ₃ ^ 2, σ₄ ^ 2])).map
        tdoaDiffMatrix.toEuclideanLin =
      multivariateGaussian 0 (tdoaCov σ₁ σ₂ σ₃ σ₄) := by
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![σ₁ ^ 2, σ₂ ^ 2, σ₃ ^ 2, σ₄ ^ 2]
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> exact sq_nonneg _
  have hfun : (tdoaDiffMatrix.toEuclideanLin :
      EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3)) =
      fun v ↦ tdoaDiffMatrix.toEuclideanLin v + 0 := by
    ext v i; simp
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian 0 hD tdoaDiffMatrix 0,
    map_zero, zero_add, tdoaDiffMatrix_mul_diag_mul_transpose]

/-- Positive definiteness of `tdoaCov σ₁ σ₂ σ₃ σ₄` whenever `σ₂, σ₃, σ₄ ≠ 0` (regardless of
whether the reference microphone noise `σ₁` vanishes). -/
theorem posDef_tdoaCov {σ₁ σ₂ σ₃ σ₄ : ℝ} (h₂ : σ₂ ≠ 0) (h₃ : σ₃ ≠ 0) (h₄ : σ₄ ≠ 0) :
    (tdoaCov σ₁ σ₂ σ₃ σ₄).PosDef := by
  have hsymm : (tdoaCov σ₁ σ₂ σ₃ σ₄).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tdoaCov]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hform : star v ⬝ᵥ (tdoaCov σ₁ σ₂ σ₃ σ₄) *ᵥ v =
      σ₁ ^ 2 * (v 0 + v 1 + v 2) ^ 2 + σ₂ ^ 2 * v 0 ^ 2 + σ₃ ^ 2 * v 1 ^ 2 + σ₄ ^ 2 * v 2 ^ 2 := by
    simp [tdoaCov, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [hform]
  have hv_ex : ∃ i : Fin 3, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  rcases hv_ex with ⟨i, hi⟩
  fin_cases i
  · have : 0 < σ₂ ^ 2 * v 0 ^ 2 := mul_pos (sq_pos_of_ne_zero h₂) (sq_pos_of_ne_zero hi)
    nlinarith [sq_nonneg (v 0 + v 1 + v 2), sq_nonneg σ₁, sq_nonneg (σ₃ * v 1),
      sq_nonneg (σ₄ * v 2), sq_nonneg (v 1), sq_nonneg (v 2)]
  · have : 0 < σ₃ ^ 2 * v 1 ^ 2 := mul_pos (sq_pos_of_ne_zero h₃) (sq_pos_of_ne_zero hi)
    nlinarith [sq_nonneg (v 0 + v 1 + v 2), sq_nonneg σ₁, sq_nonneg (σ₂ * v 0),
      sq_nonneg (σ₄ * v 2), sq_nonneg (v 0), sq_nonneg (v 2)]
  · have : 0 < σ₄ ^ 2 * v 2 ^ 2 := mul_pos (sq_pos_of_ne_zero h₄) (sq_pos_of_ne_zero hi)
    nlinarith [sq_nonneg (v 0 + v 1 + v 2), sq_nonneg σ₁, sq_nonneg (σ₂ * v 0),
      sq_nonneg (σ₃ * v 1), sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Closed-form Sherman–Morrison–Woodbury inverse of `tdoaCov σ₁ σ₂ σ₃ σ₄`. -/
theorem inv_tdoaCov_eq {σ₁ σ₂ σ₃ σ₄ : ℝ} (h₁ : σ₁ ≠ 0) (h₂ : σ₂ ≠ 0) (h₃ : σ₃ ≠ 0)
    (h₄ : σ₄ ≠ 0) :
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![σ₂ ^ 2, σ₃ ^ 2, σ₄ ^ 2]
    let L : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σ₁ ^ 2
    let A : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    (tdoaCov σ₁ σ₂ σ₃ σ₄)⁻¹ = D⁻¹ - D⁻¹ * A * (L⁻¹ + Aᵀ * D⁻¹ * A)⁻¹ * Aᵀ * D⁻¹ := by
  dsimp only
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![σ₂ ^ 2, σ₃ ^ 2, σ₄ ^ 2]
  set L : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σ₁ ^ 2
  set A : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hD : D.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i
    · exact sq_pos_of_ne_zero h₂
    · exact sq_pos_of_ne_zero h₃
    · exact sq_pos_of_ne_zero h₄
  have hL : L.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (show L.IsHermitian by ext i j; simp [L]) fun v hv ↦ ?_
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    simp only [star_trivial, L, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply]
    rw [show v 0 * (σ₁ ^ 2 * v 0) = σ₁ ^ 2 * v 0 ^ 2 by ring]
    exact mul_pos (sq_pos_of_ne_zero h₁) (sq_pos_of_ne_zero hv0)
  have hcov : tdoaCov σ₁ σ₂ σ₃ σ₄ = A * L * Aᵀ + D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tdoaCov, A, L, D, Matrix.mul_apply]
  rw [hcov]
  exact posDef_woodbury_inv_add_mul_transpose hL hD A

/-- Erratum witness (`examples.tex`, line 175): under the literal index `j = 1, ..., 3` in
`r¹ - rʲ`, the first component (`j = 0` in 0-based indexing) vanishes identically for all
positions `p` and has an identically zero Fréchet derivative row. -/
theorem exists_tdoa_j1_degenerate (s : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    tdoaObsPosBuggy s p 0 = 0 ∧
      (∀ j : Fin 2, analyticalLinearizationMatrix (tdoaObsPosBuggy s) p 0 j = 0) := by
  refine ⟨?_, fun j ↦ ?_⟩
  · simp [tdoaObsPosBuggy]
  · have hzero : (fun q : EuclideanSpace ℝ (Fin 2) ↦ tdoaObsPosBuggy s q 0) =
        fun _ ↦ (0 : ℝ) := by
      ext q
      simp [tdoaObsPosBuggy]
    have hcomp : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ tdoaObsPosBuggy s q 0)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p := by
      rw [hzero]
      exact hasFDerivAt_const (0 : ℝ) p
    by_cases hdiff : DifferentiableAt ℝ (tdoaObsPosBuggy s) p
    · have hc := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp p hdiff.hasFDerivAt
      have heq := hc.unique hcomp
      rw [analyticalLinearizationMatrix_apply]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single j (1 : ℝ))) heq
    · rw [analyticalLinearizationMatrix_apply, fderiv_zero_of_not_differentiableAt hdiff]
      simp

end AcousticLocalization

end Papers.arxiv_2404_15359
