module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yarong Luo, Jianlang Hu, Chi Guo, "Kalman
   Filter from the Mutual Information Perspective", arXiv:2101.00757 (v1),
   https://arxiv.org/abs/2101.00757. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Papers.arxiv_2101_00757.ShannonMutualInfo
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Matrix Differential Calculus and Stationarity of the Kalman Gain

This module formalizes the differential calculus derivation of the optimal Kalman gain from
mutual information maximization in Luo, Hu, and Guo, *Kalman Filter from the Mutual Information
Perspective* (`arXiv:2101.00757v1`, Section 2, equations
`(\ref{derivative_K_k})`–`(\ref{two_maximu})`), building directly on `Matrix.hasFDerivAt_det`
(`TauCeti.Analysis.Calculus.FDeriv.Det.Basic`) and `Matrix.hasFDerivAt_log_det_of_posDef`
(`PaperLib.Analysis.Matrix.LogDet`).

## Main declarations

* `traceCLM`, `mulLeftCLM`, `detFDeriv`, `hasFDerivAt_det`: Fréchet derivative of `Matrix.det` at
  a positive definite real matrix `A₀`, given by `H ↦ A₀.det * (A₀⁻¹ * H).trace` (Jacobi's
  formula).
* `hasFDerivAt_log_det`: Fréchet derivative of `X ↦ Real.log X.det` at a positive definite matrix
  `A₀`, given by `H ↦ (A₀⁻¹ * H).trace` (`\frac{\partial \ln\det X}{\partial X} = X^{-T}`).
* `josephCov_add`, `josephCovFDeriv`, `hasFDerivAt_josephCov`: exact quadratic expansion and
  Fréchet derivative of the Joseph posterior covariance `K ↦ josephCov P H R K`.
* `kalmanMutualInfoFDeriv`, `hasFDerivAt_kalmanMutualInfo`, `kalmanMutualInfoFDeriv_apply`:
  first Fréchet derivative of `K ↦ kalmanMutualInfo P H R K` (`\label{derivative_K_k}`).
* `kalmanMutualInfoFDeriv_eq_zero_iff`: stationarity equivalence proving that the Fréchet
  derivative vanishes if and only if `K = kalmanGain P H R` (`\label{Kalman_filter_gain}`).
* `kalmanMutualInfoSecondDeriv`, `hasDerivAt_kalmanMutualInfo_line`,
  `hasDerivAt_kalmanMutualInfo_line_second`, `hasDerivAt_deriv_kalmanMutualInfo_line`,
  `kalmanMutualInfoSecondDeriv_neg`: first and second directional derivatives along `K* + s • ΔK`
  and strict negative definiteness at `s = 0` for every `ΔK ≠ 0` (`\label{maximum}`,
  `\label{two_maximu}`).

## Source correspondence

* Equations `(\ref{derivative_K_k})`, `(\ref{Kalman_filter_gain})`, `(\ref{maximum})`, and
  `(\ref{two_maximu})` in `ref.tex`.

## Formalization notes

* Equation `(\ref{derivative_K_k})` (`ref.tex:178`) omits the prefactor `1 / 2` in
  `d I / d K = -(1 / 2) Σ_k^{-T} (d Σ_k / d K)`.
* Equation `(\ref{two_maximu})` (`ref.tex:192`) writes the second derivative with respect to
  `K ∈ ℝ^{n × m}` as `-Σ_k^{-T} (H_k Σ_{k|k-1} H_k^T + R_k)`, multiplying an `n × n` matrix by an
  `m × m` matrix (undefined whenever `m ≠ n`). The exact second directional derivative at `K*`
  along `ΔK` is `-((josephCov P H R K*)⁻¹ * (ΔK * innovationCov P H R * ΔKᵀ)).trace < 0`
  (`kalmanMutualInfoSecondDeriv_neg`).
-/

public section

open Matrix Filter Topology
open scoped MatrixOrder

namespace Papers.arxiv_2101_00757

section DeterminantFDeriv

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuous linear map taking the trace of a square real matrix. -/
noncomputable def traceCLM : Matrix ι ι ℝ →L[ℝ] ℝ :=
  ⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩

/-- Continuous linear map given by left multiplication `H ↦ B * H`. -/
noncomputable def mulLeftCLM (B : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) B

/-- Fréchet derivative of `Matrix.det` at an invertible matrix `A₀`:
`detFDeriv A₀ H = A₀.det * (A₀⁻¹ * H).trace` (Jacobi's formula). -/
noncomputable def detFDeriv (A₀ : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  A₀.det • (traceCLM.comp (mulLeftCLM A₀⁻¹))

/-- Jacobi's formula (`\ref{derivative_K_k}`): at any positive definite matrix `A₀`, `Matrix.det`
is Fréchet differentiable with derivative `detFDeriv A₀`. -/
theorem hasFDerivAt_det {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef) :
    HasFDerivAt (Matrix.det : Matrix ι ι ℝ → ℝ) (detFDeriv A₀) A₀ :=
  Matrix.hasFDerivAt_det ((Matrix.isUnit_iff_isUnit_det A₀).mp hA₀.isUnit)

/-- Fréchet derivative of `X ↦ Real.log X.det` at a positive definite matrix `A₀`
(`\frac{\partial \ln\det X}{\partial X} = X^{-T}`, `ref.tex:180`). -/
theorem hasFDerivAt_log_det {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef) :
    HasFDerivAt (fun X : Matrix ι ι ℝ ↦ Real.log X.det)
      (traceCLM.comp (mulLeftCLM A₀⁻¹)) A₀ :=
  Matrix.hasFDerivAt_log_det_of_posDef hA₀

end DeterminantFDeriv

section KalmanMutualInfoDerivative

open scoped Matrix.Norms.Elementwise

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Exact quadratic expansion of `josephCov P H R (K + ΔK)` around `K`:
`Σ_k(K + ΔK) = Σ_k(K) + (G ΔKᵀ + ΔK Gᵀ) + ΔK (H P Hᵀ + R) ΔKᵀ`
where `G = K * innovationCov P H R - P * Hᵀ`. -/
theorem josephCov_add {P : Matrix ι ι ℝ} (hP : P.PosDef) (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (hR : R.PosDef) (K ΔK : Matrix ι κ ℝ) :
    josephCov P H R (K + ΔK) =
      josephCov P H R K +
        ((K * innovationCov P H R - P * Hᵀ) * ΔKᵀ +
          ΔK * (K * innovationCov P H R - P * Hᵀ)ᵀ) +
        ΔK * innovationCov P H R * ΔKᵀ := by
  have hP_symm : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hR_symm : Rᵀ = R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  simp only [josephCov_def, innovationCov_def, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one,
    Matrix.transpose_transpose, hP_symm, hR_symm, Matrix.mul_assoc]
  abel

/-- Continuous linear map giving the Fréchet derivative of `K ↦ josephCov P H R K` at `K`. -/
noncomputable def josephCovFDeriv (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ)
    (K : Matrix ι κ ℝ) : Matrix ι κ ℝ →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ΔK ↦
        (K * innovationCov P H R - P * Hᵀ) * ΔKᵀ +
          ΔK * (K * innovationCov P H R - P * Hᵀ)ᵀ
      map_add' := fun Δ₁ Δ₂ ↦ by
        simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := fun c ΔK ↦ by
        simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
          RingHom.id_apply] }

/-- Fréchet differentiability of the Joseph posterior covariance `K ↦ josephCov P H R K`
(`\ref{derivative_K_k}`). -/
theorem hasFDerivAt_josephCov {P : Matrix ι ι ℝ} (hP : P.PosDef) (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    HasFDerivAt (josephCov P H R) (josephCovFDeriv P H R K) K := by
  have hquad : ∀ ΔK : Matrix ι κ ℝ,
      josephCov P H R (K + ΔK) - josephCov P H R K -
        ((K * innovationCov P H R - P * Hᵀ) * ΔKᵀ +
          ΔK * (K * innovationCov P H R - P * Hᵀ)ᵀ) =
        ΔK * innovationCov P H R * ΔKᵀ := by
    intro ΔK
    rw [josephCov_add hP H hR K ΔK]
    abel
  let C : ℝ := (Fintype.card κ : ℝ) ^ 2 * ‖innovationCov P H R‖
  have hbound : ∀ ΔK : Matrix ι κ ℝ, ‖ΔK * innovationCov P H R * ΔKᵀ‖ ≤ C * ‖ΔK‖ ^ 2 := by
    intro ΔK
    rw [Matrix.norm_le_iff (by positivity)]
    intro i j
    rw [Real.norm_eq_abs]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    calc |∑ a, (∑ b, ΔK i b * innovationCov P H R b a) * ΔK j a|
        ≤ ∑ a, |(∑ b, ΔK i b * innovationCov P H R b a) * ΔK j a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : κ, (∑ b : κ, ‖ΔK‖ * ‖innovationCov P H R‖) * ‖ΔK‖ := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul ?_ (Matrix.norm_apply_le_norm ΔK)
            (abs_nonneg _) (by positivity)
          calc |∑ b, ΔK i b * innovationCov P H R b a|
              ≤ ∑ b, |ΔK i b * innovationCov P H R b a| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ b : κ, ‖ΔK‖ * ‖innovationCov P H R‖ := by
                refine Finset.sum_le_sum fun b _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul
                  (Matrix.norm_apply_le_norm ΔK)
                  (Matrix.norm_apply_le_norm (innovationCov P H R))
                  (abs_nonneg _) (norm_nonneg _)
      _ = C * ‖ΔK‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]
          ring
  have hlo : (fun ΔK : Matrix ι κ ℝ ↦
      josephCov P H R (K + ΔK) - josephCov P H R K -
        (josephCovFDeriv P H R K) ΔK) =o[𝓝 0] fun ΔK ↦ ΔK := by
    have hdiff : ∀ ΔK : Matrix ι κ ℝ,
        josephCov P H R (K + ΔK) - josephCov P H R K - (josephCovFDeriv P H R K) ΔK =
          ΔK * innovationCov P H R * ΔKᵀ := fun ΔK ↦ hquad ΔK
    simp_rw [hdiff]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hCpos : 0 < C + 1 := by positivity
    let δ : ℝ := c / (C + 1)
    have hδ : 0 < δ := div_pos hc hCpos
    filter_upwards [Metric.ball_mem_nhds (0 : Matrix ι κ ℝ) hδ] with ΔK hΔK
    have hnorm_lt : ‖ΔK‖ < δ := by simpa [dist_zero_right] using hΔK
    have hC_le : C * ‖ΔK‖ ≤ c := by
      calc C * ‖ΔK‖ ≤ (C + 1) * ‖ΔK‖ := by gcongr; linarith
        _ ≤ (C + 1) * δ := by gcongr
        _ = c := mul_div_cancel₀ c hCpos.ne'
    calc ‖ΔK * innovationCov P H R * ΔKᵀ‖
        ≤ C * ‖ΔK‖ ^ 2 := hbound ΔK
      _ = (C * ‖ΔK‖) * ‖ΔK‖ := by ring
      _ ≤ c * ‖ΔK‖ := by gcongr
  exact hasFDerivAt_iff_isLittleO_nhds_zero.mpr hlo

/-- Continuous linear map giving the first Fréchet derivative of `K ↦ kalmanMutualInfo P H R K`
at `K` (`\label{derivative_K_k}`). -/
noncomputable def kalmanMutualInfoFDeriv (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ)
    (K : Matrix ι κ ℝ) : Matrix ι κ ℝ →L[ℝ] ℝ :=
  (-(1 / 2 : ℝ)) •
    ((traceCLM.comp (mulLeftCLM (josephCov P H R K)⁻¹)).comp (josephCovFDeriv P H R K))

/-- First Fréchet derivative of the Kalman mutual information (`\label{derivative_K_k}`):
`D_K I(X_{k|k-1}, Z_k)[ΔK] = -(1 / 2) * tr(Σ_k(K)⁻¹ * (G ΔKᵀ + ΔK Gᵀ))`. -/
theorem hasFDerivAt_kalmanMutualInfo {P : Matrix ι ι ℝ} (hP : P.PosDef) (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    HasFDerivAt (kalmanMutualInfo P H R) (kalmanMutualInfoFDeriv P H R K) K := by
  have hJ : (josephCov P H R K).PosDef := josephCov_posDef hP hR K
  have hlog : HasFDerivAt (fun M : Matrix ι κ ℝ ↦ Real.log (josephCov P H R M).det)
      ((traceCLM.comp (mulLeftCLM (josephCov P H R K)⁻¹)).comp (josephCovFDeriv P H R K)) K :=
    (hasFDerivAt_log_det hJ).comp K (hasFDerivAt_josephCov hP H hR K)
  have hfun : kalmanMutualInfo P H R =
      fun M ↦ (1 / 2 : ℝ) * Real.log P.det + (-(1 / 2 : ℝ)) * Real.log (josephCov P H R M).det := by
    ext M
    rw [kalmanMutualInfo_def, Real.log_div hP.det_pos.ne'
      (josephCov_posDef hP hR M).det_pos.ne']
    ring
  rw [hfun, kalmanMutualInfoFDeriv]
  exact (hlog.const_smul (-(1 / 2 : ℝ))).const_add ((1 / 2 : ℝ) * Real.log P.det)

/-- Simplified trace evaluation of `kalmanMutualInfoFDeriv`:
`kalmanMutualInfoFDeriv P H R K ΔK = -((josephCov P H R K)⁻¹ * G * ΔKᵀ).trace`
where `G = K * innovationCov P H R - P * Hᵀ`. -/
theorem kalmanMutualInfoFDeriv_apply {P : Matrix ι ι ℝ} (hP : P.PosDef) (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (hR : R.PosDef) (K ΔK : Matrix ι κ ℝ) :
    kalmanMutualInfoFDeriv P H R K ΔK =
      -((josephCov P H R K)⁻¹ * (K * innovationCov P H R - P * Hᵀ) * ΔKᵀ).trace := by
  set A : Matrix ι ι ℝ := (josephCov P H R K)⁻¹
  set G : Matrix ι κ ℝ := K * innovationCov P H R - P * Hᵀ
  have hJ : (josephCov P H R K).PosDef := josephCov_posDef hP hR K
  have hA_symm : Aᵀ = A := by
    have hJ_symm : (josephCov P H R K)ᵀ = josephCov P H R K := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hJ.isHermitian.eq
    rw [Matrix.transpose_nonsing_inv, hJ_symm]
  have htr : (A * (ΔK * Gᵀ)).trace = (A * G * ΔKᵀ).trace := by
    calc (A * (ΔK * Gᵀ)).trace
        = ((A * (ΔK * Gᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (G * ΔKᵀ * Aᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Aᵀ * (G * ΔKᵀ)).trace := Matrix.trace_mul_comm (G * ΔKᵀ) Aᵀ
      _ = (A * G * ΔKᵀ).trace := by rw [hA_symm, Matrix.mul_assoc]
  change -(1 / 2 : ℝ) * (A * (G * ΔKᵀ + ΔK * Gᵀ)).trace = -(A * G * ΔKᵀ).trace
  rw [Matrix.mul_add, Matrix.trace_add, htr, Matrix.mul_assoc]
  ring

/-- Stationarity theorem (`\ref{derivative_K_k}`, `\ref{Kalman_filter_gain}`):
for positive definite `P` and `R`, the first Fréchet derivative of `kalmanMutualInfo P H R` at `K`
vanishes if and only if `K = kalmanGain P H R`. -/
theorem kalmanMutualInfoFDeriv_eq_zero_iff [DecidableEq κ] {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (H : Matrix κ ι ℝ) {R : Matrix κ κ ℝ} (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    kalmanMutualInfoFDeriv P H R K = 0 ↔ K = kalmanGain P H R := by
  have hJ : (josephCov P H R K).PosDef := josephCov_posDef hP hR K
  have hS : (innovationCov P H R).PosDef := innovationCov_posDef (H := H) hP hR
  refine ⟨fun hzero ↦ ?_, fun hK ↦ ?_⟩
  · set M : Matrix ι κ ℝ := (josephCov P H R K)⁻¹ * (K * innovationCov P H R - P * Hᵀ)
    have hM0 : M = 0 := by
      ext i j
      have heval : kalmanMutualInfoFDeriv P H R K (Matrix.single i j 1) = 0 := by
        rw [hzero]
        rfl
      rw [kalmanMutualInfoFDeriv_apply hP H hR K (Matrix.single i j 1)] at heval
      have htr : (M * (Matrix.single i j (1 : ℝ))ᵀ).trace = M i j := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.single_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj
            simp [hbj.symm]
          · intro hj
            exact False.elim (hj (Finset.mem_univ j))
        · intro a _ hai
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [hai.symm]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      rw [htr, neg_eq_zero] at heval
      exact heval
    have hG0 : K * innovationCov P H R - P * Hᵀ = 0 := by
      have hmul := congrArg (josephCov P H R K * ·) hM0
      dsimp only [M] at hmul
      rw [← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ.isUnit),
        Matrix.one_mul, Matrix.mul_zero] at hmul
      exact hmul
    have hKS : K * innovationCov P H R = P * Hᵀ := sub_eq_zero.mp hG0
    calc K = K * (innovationCov P H R * (innovationCov P H R)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit),
            Matrix.mul_one]
      _ = (K * innovationCov P H R) * (innovationCov P H R)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = kalmanGain P H R := by rw [hKS, kalmanGain_def]
  · subst hK
    ext ΔK
    rw [kalmanMutualInfoFDeriv_apply hP H hR (kalmanGain P H R) ΔK,
      kalmanGain_mul_innovationCov (H := H) hP hR, sub_self, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.trace_zero, neg_zero]
    rfl

end KalmanMutualInfoDerivative

section SecondDirectionalDerivative

open scoped Matrix.Norms.Elementwise

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Exact second directional derivative of `t ↦ kalmanMutualInfo P H R (kalmanGain P H R + t • ΔK)`
at `t = 0`: `-((josephCov P H R K*)⁻¹ * (ΔK * innovationCov P H R * ΔKᵀ)).trace`. -/
noncomputable def kalmanMutualInfoSecondDeriv (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (R : Matrix κ κ ℝ) (ΔK : Matrix ι κ ℝ) : ℝ :=
  -((josephCov P H R (kalmanGain P H R))⁻¹ *
      (ΔK * innovationCov P H R * ΔKᵀ)).trace

/-- First directional derivative of `s ↦ kalmanMutualInfo P H R (kalmanGain P H R + s • ΔK)`
at any `t : ℝ` (`\label{derivative_K_k}`, `\label{maximum}`):
`d/ds I(K* + s ΔK)|_{s = t} = -t * tr(Σ_k(K* + t ΔK)⁻¹ ΔK (H P Hᵀ + R) ΔKᵀ)`. -/
theorem hasDerivAt_kalmanMutualInfo_line {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (H : Matrix κ ι ℝ) {R : Matrix κ κ ℝ} (hR : R.PosDef) (ΔK : Matrix ι κ ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ kalmanMutualInfo P H R (kalmanGain P H R + s • ΔK))
      (-t * ((josephCov P H R (kalmanGain P H R + t • ΔK))⁻¹ *
        (ΔK * innovationCov P H R * ΔKᵀ)).trace) t := by
  have hpath : HasDerivAt (fun s : ℝ ↦ kalmanGain P H R + s • ΔK) ΔK t :=
    HasDerivAt.const_add (kalmanGain P H R)
      (by simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const ΔK)
  have hcomp := (hasFDerivAt_kalmanMutualInfo hP H hR (kalmanGain P H R + t • ΔK)).comp_hasDerivAt
    t hpath
  have hval : (kalmanMutualInfoFDeriv P H R (kalmanGain P H R + t • ΔK)) ΔK =
      -t * ((josephCov P H R (kalmanGain P H R + t • ΔK))⁻¹ *
        (ΔK * innovationCov P H R * ΔKᵀ)).trace := by
    rw [kalmanMutualInfoFDeriv_apply hP H hR]
    have hG : (kalmanGain P H R + t • ΔK) * innovationCov P H R - P * Hᵀ =
        t • (ΔK * innovationCov P H R) := by
      rw [Matrix.add_mul, kalmanGain_mul_innovationCov (H := H) hP hR, Matrix.smul_mul]
      abel
    rw [hG, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    ring
  rw [← hval]
  exact hcomp

/-- Second directional derivative of `t ↦ kalmanMutualInfo P H R (K* + t • ΔK)` at `t = 0`
along any perturbation `ΔK` (`\label{maximum}`, `\ref{two_maximu}`). -/
theorem hasDerivAt_kalmanMutualInfo_line_second {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (H : Matrix κ ι ℝ) {R : Matrix κ κ ℝ} (hR : R.PosDef) (ΔK : Matrix ι κ ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        -t * ((josephCov P H R (kalmanGain P H R + t • ΔK))⁻¹ *
          (ΔK * innovationCov P H R * ΔKᵀ)).trace)
      (kalmanMutualInfoSecondDeriv P H R ΔK) 0 := by
  let g : ℝ → ℝ := fun t ↦
    ((josephCov P H R (kalmanGain P H R + t • ΔK))⁻¹ *
      (ΔK * innovationCov P H R * ΔKᵀ)).trace
  have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
  have hmul := h1.mul_const (g 0)
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_eq : slope (fun t : ℝ ↦ -t * g t) 0 =
      fun t : ℝ ↦ slope (fun s : ℝ ↦ -s * g 0) 0 t - (g t - g 0) := by
    ext t
    by_cases ht : t = 0
    · subst ht; simp [slope]
    · simp only [slope_def_field, sub_zero, neg_zero, zero_mul]
      field_simp [ht]
      ring
  rw [hslope_eq]
  have hg_cont : Continuous g := by
    have hline : Continuous (fun t : ℝ ↦ josephCov P H R (kalmanGain P H R + t • ΔK)) := by
      have haff : Continuous (fun t : ℝ ↦ kalmanGain P H R + t • ΔK) := by fun_prop
      exact (continuous_iff_continuousAt.mpr fun K ↦
        (hasFDerivAt_josephCov hP H hR K).continuousAt).comp haff
    have hinv_eq : (fun t : ℝ ↦ (josephCov P H R (kalmanGain P H R + t • ΔK))⁻¹) =
        fun t ↦ (josephCov P H R (kalmanGain P H R + t • ΔK)).det⁻¹ •
          (josephCov P H R (kalmanGain P H R + t • ΔK)).adjugate := by
      ext t
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
    have hdet_ne : ∀ t : ℝ, (josephCov P H R (kalmanGain P H R + t • ΔK)).det ≠ 0 :=
      fun t ↦ (josephCov_posDef hP hR _).det_pos.ne'
    have hinv_cont : Continuous (fun t : ℝ ↦ (josephCov P H R (kalmanGain P H R + t • ΔK))⁻¹) := by
      rw [hinv_eq]
      exact (hline.matrix_det.inv₀ hdet_ne).smul hline.matrix_adjugate
    have hmat_cont : Continuous (fun t : ℝ ↦
        (josephCov P H R (kalmanGain P H R + t • ΔK))⁻¹ * (ΔK * innovationCov P H R * ΔKᵀ)) :=
      hinv_cont.mul continuous_const
    exact hmat_cont.matrix_trace
  have hlim1 : Tendsto (slope (fun s : ℝ ↦ -s * g 0) 0) (nhdsWithin 0 {0}ᶜ) (nhds (-1 * g 0)) :=
    hasDerivAt_iff_tendsto_slope.mp hmul
  have hlim2 : Tendsto (fun t : ℝ ↦ g t - g 0) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ g t - g 0) (nhds 0) (nhds (g 0 - g 0)) :=
      (hg_cont.tendsto 0).sub tendsto_const_nhds
    rw [sub_self] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have htot := hlim1.sub hlim2
  have hval : -1 * g 0 - 0 = kalmanMutualInfoSecondDeriv P H R ΔK := by
    simp [g, kalmanMutualInfoSecondDeriv]
  rwa [hval] at htot

/-- Second directional derivative of `s ↦ kalmanMutualInfo P H R (kalmanGain P H R + s • ΔK)`
at `s = 0`, expressed via `deriv` (`\label{maximum}`, `\label{two_maximu}`). -/
theorem hasDerivAt_deriv_kalmanMutualInfo_line {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (H : Matrix κ ι ℝ) {R : Matrix κ κ ℝ} (hR : R.PosDef) (ΔK : Matrix ι κ ℝ) :
    HasDerivAt (deriv fun s : ℝ ↦ kalmanMutualInfo P H R (kalmanGain P H R + s • ΔK))
      (kalmanMutualInfoSecondDeriv P H R ΔK) 0 := by
  have hderiv : (deriv fun s : ℝ ↦ kalmanMutualInfo P H R (kalmanGain P H R + s • ΔK)) =
      fun t : ℝ ↦ -t * ((josephCov P H R (kalmanGain P H R + t • ΔK))⁻¹ *
        (ΔK * innovationCov P H R * ΔKᵀ)).trace :=
    funext fun t ↦ (hasDerivAt_kalmanMutualInfo_line hP H hR ΔK t).deriv
  rw [hderiv]
  exact hasDerivAt_kalmanMutualInfo_line_second hP H hR ΔK

/-- Strict negative definiteness of the second directional derivative at `kalmanGain P H R`
(`\ref{two_maximu}`): for every nonzero gain perturbation `ΔK ≠ 0`,
`kalmanMutualInfoSecondDeriv P H R ΔK < 0`. -/
theorem kalmanMutualInfoSecondDeriv_neg {P : Matrix ι ι ℝ} (hP : P.PosDef) (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (hR : R.PosDef) {ΔK : Matrix ι κ ℝ} (hΔK : ΔK ≠ 0) :
    kalmanMutualInfoSecondDeriv P H R ΔK < 0 := by
  set A : Matrix ι ι ℝ := (josephCov P H R (kalmanGain P H R))⁻¹
  set S : Matrix κ κ ℝ := innovationCov P H R
  set B : Matrix ι ι ℝ := ΔK * S * ΔKᵀ
  have hA : A.PosDef := (josephCov_posDef hP hR (kalmanGain P H R)).inv
  have hS : S.PosDef := innovationCov_posDef (H := H) hP hR
  have hB_psd : B.PosSemidef := by
    simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.posSemidef.mul_mul_conjTranspose_same ΔK
  have hB_ne : B ≠ 0 := by
    intro hB0
    apply hΔK
    ext i j
    have hdiag : B i i = 0 := congrFun (congrFun hB0 i) i
    have hvec : (fun r ↦ ΔK i r) ⬝ᵥ (S *ᵥ fun r ↦ ΔK i r) = 0 := by
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum] at hdiag ⊢
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring).trans hdiag
    by_contra hij
    have hrow_ne : (fun r ↦ ΔK i r) ≠ 0 := fun h0 ↦ hij (congrFun h0 j)
    have hpos := hS.dotProduct_mulVec_pos hrow_ne
    simp only [star_trivial] at hpos
    linarith
  let C : Matrix ι ι ℝ := CFC.sqrt B
  have hC_sq : C * C = B := CFC.sqrt_mul_sqrt_self B hB_psd.nonneg
  have hC_herm : C.IsHermitian := (CFC.sqrt_nonneg B).isSelfAdjoint
  have hC_symm : Cᵀ = C := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC_herm.eq
  have hC_ne : C ≠ 0 := by
    intro hC0
    apply hB_ne
    rw [← hC_sq, hC0, Matrix.zero_mul]
  have htr_pos : 0 < (A * B).trace := by
    have htr_eq : (A * B).trace = ∑ j : ι, (fun r ↦ C r j) ⬝ᵥ (A *ᵥ fun r ↦ C r j) := by
      calc (A * B).trace = (A * (C * C)).trace := by rw [← hC_sq]
        _ = ((A * C) * C).trace := by rw [Matrix.mul_assoc]
        _ = (C * (A * C)).trace := Matrix.trace_mul_comm (A * C) C
        _ = (Cᵀ * A * C).trace := by rw [hC_symm, Matrix.mul_assoc]
        _ = ∑ j : ι, (fun r ↦ C r j) ⬝ᵥ (A *ᵥ fun r ↦ C r j) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
              dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [htr_eq]
    obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀, C i₀ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hC_ne (Matrix.ext fun i j ↦ hall i j)
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · simpa using hA.posSemidef.re_dotProduct_nonneg (fun r ↦ C r j)
    · have hcol_ne : (fun r ↦ C r j₀) ≠ 0 := fun h0 ↦ hij₀ (congrFun h0 i₀)
      have hpos := hA.dotProduct_mulVec_pos hcol_ne
      simpa only [star_trivial] using hpos
  rw [kalmanMutualInfoSecondDeriv]
  linarith

end SecondDirectionalDerivative

end Papers.arxiv_2101_00757
