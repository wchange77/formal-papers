module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eviatar Bach, Ricardo Baptista, Enoch Luk,
   Andrew Stuart, "Learning Optimal Filters Using Variational Inference", arXiv:2406.18066 (v1),
   https://arxiv.org/abs/2406.18066. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.AugmentedMatrix
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2406_18066.EnsembleAndModels
public import Papers.arxiv_2406_18066.KalmanGainLearning
public import Papers.arxiv_2406_18066.Linear3DVar
public import Papers.arxiv_2406_18066.VariationalFiltering

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Extensions: Circle KS, Lorenz '96 ODE Flow, Random Linear Models, Localization, and Witnesses

This module extends the formalization of Eviatar Bach, Ricardo Baptista, Enoch Luk, and Andrew
Stuart, *"Learning Optimal Filters Using Variational Inference"* (`arXiv:2406.18066v1`), under
standard Lean axioms:

1. Kuramoto–Sivashinsky operator on `AddCircle L`, periodic mean and $L^2$ energy
   conservation laws, pseudospectral Fourier + ETDRK4 discretization, and the
   $L = 22, D = 256, \Delta t = 1/4$ benchmark assimilation step (`ex_article.tex:393-400`).
2. Explicit Lorenz '96 Jacobian matrix `lorenz96RHSJacobian`, local Lipschitz bounds,
   Picard–Lindelöf local ODE existence and uniqueness, and the chain-rule Fréchet Jacobian of
   `rk4Step` (`ex_article.tex:385-391, 476-486`).
3. Gaussian random matrix probability law `gaussianMatrixMeasure` for Section 3.2 with almost-sure
   Schur stability of `stableLinearMatrix` and strict positive definiteness of `processNoiseCov`
   (`ex_article.tex:378-384`).
4. Partial-observation row-subselection matrix `evenRowSubmatrix` (Section 3.3.2) and bidirectional
   steady-state Kalman fixed-point characterization `isSteadyStateKalman_iff_fixed_point`
   (Appendix A.2).
5. Gaussian kernel PSD theorems via series expansion for real and circle chord distances,
   Ledoit–Wolf positive definiteness for all ensemble sizes $N \ge 1$, and the regularized
   sample-based variational objective `regularizedSampleOfflineStepObj` (Section 3.5).
6. Non-degenerate 2D (`Fin 2` / `Fin 3`) joint-hypothesis witnesses for linear 3DVar and EnKF, plus
   universal refutations of the two Appendix A.1 covariance statements.
-/

public section

namespace Papers.arxiv_2406_18066

open Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology ZMod

/-! ### 1. Kuramoto–Sivashinsky Circle, Conservation Laws, and Pseudospectral ETDRK4 -/
section KuramotoSivashinskyExtensions

/-- Lift a function $u : \mathbb{S}_L \to \mathbb{R}$ on `AddCircle L` to $\mathbb{R}$. -/
@[expose] def ksCircleLift (L : ℝ) (u : AddCircle L → ℝ) (x : ℝ) : ℝ := u (x : AddCircle L)
lemma ksCircleLift_def (L : ℝ) (u : AddCircle L → ℝ) :
    ksCircleLift L u = fun x : ℝ ↦ u (x : AddCircle L) := rfl
@[simp, grind =] lemma ksCircleLift_apply (L : ℝ) (u : AddCircle L → ℝ) (x : ℝ) :
    ksCircleLift L u x = u (x : AddCircle L) := rfl

/-- The lift of any function on `AddCircle L` is $L$-periodic. -/
theorem ksCircleLift_periodic (L : ℝ) (u : AddCircle L → ℝ) :
    Function.Periodic (ksCircleLift L u) L := fun x ↦ by
  simp only [ksCircleLift_apply, AddCircle.coe_add_period]

/-- Spatial Kuramoto–Sivashinsky operator descended to `AddCircle L`. -/
@[expose] noncomputable def ksCircleSpatialOp (L : ℝ) (u : AddCircle L → ℝ) : AddCircle L → ℝ :=
  (Function.Periodic.ksSpatialOp (ksCircleLift_periodic L u)).lift

/-- Evaluating `ksCircleSpatialOp L u` at `(x : AddCircle L)` matches `ksSpatialOp`. -/
@[simp] theorem ksCircleSpatialOp_coe (L : ℝ) (u : AddCircle L → ℝ) (x : ℝ) :
    ksCircleSpatialOp L u (x : AddCircle L) = ksSpatialOp (ksCircleLift L u) x := rfl

/-- Spatially uniform profiles on `AddCircle L` are stationary under `ksCircleSpatialOp`. -/
theorem ksCircleSpatialOp_const (L c : ℝ) (x : AddCircle L) :
    ksCircleSpatialOp L (fun _ ↦ c) x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H t => rw [ksCircleSpatialOp_coe]; exact ksSpatialOp_const c t

private lemma periodic_iterate_deriv {u : ℝ → ℝ} {L : ℝ} (hu : Function.Periodic u L) :
    ∀ k : ℕ, Function.Periodic (deriv^[k] u) L
  | 0 => hu
  | k + 1 => fun x ↦ by
    rw [Function.iterate_succ_apply', ← deriv_comp_add_const (deriv^[k] u) L x]
    exact congrFun (congrArg deriv (funext (periodic_iterate_deriv hu k))) x

private lemma contDiff_iterate_deriv {u : ℝ → ℝ} {n k : ℕ} (hu : ContDiff ℝ (n + k : ℕ) u) :
    ContDiff ℝ n (deriv^[k] u) := by
  simpa [Nat.cast_add] using hu.iterate_deriv' n k

/-- **Mean conservation of the periodic KS operator**: for any $C^4$ $L$-periodic profile $u$,
$\int_a^{a+L} \mathcal{L}_{\mathrm{KS}}(u)(x)\,dx = 0$. -/
theorem intervalIntegral_ksSpatialOp_eq_zero_of_periodic {u : ℝ → ℝ} {L : ℝ}
    (hu_per : Function.Periodic u L) (hu_smooth : ContDiff ℝ (4 : ℕ) u) (a : ℝ) :
    ∫ x in a..a + L, ksSpatialOp u x = 0 := by
  have hd0 : Differentiable ℝ u := hu_smooth.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv u) :=
    (contDiff_iterate_deriv (n := 3) (k := 1) hu_smooth).differentiable (by norm_num)
  have hd3 : Differentiable ℝ (deriv^[3] u) :=
    (contDiff_iterate_deriv (n := 1) (k := 3) hu_smooth).differentiable (by norm_num)
  have hc2 : Continuous (deriv^[2] u) :=
    (contDiff_iterate_deriv (n := 2) (k := 2) hu_smooth).continuous
  have hc4 : Continuous (deriv^[4] u) :=
    (contDiff_iterate_deriv (n := 0) (k := 4) hu_smooth).continuous
  let F : ℝ → ℝ := fun y ↦ ksFlux (u y) (deriv u y) (deriv^[3] u y)
  have hderiv : ∀ x ∈ Set.uIcc a (a + L), HasDerivAt F (ksSpatialOp u x) x := fun x _ ↦ by
    have hpow : HasDerivAt (fun y ↦ (2⁻¹ : ℝ) * (u y) ^ 2) (u x * deriv u x) x := by
      convert ((hd0 x).hasDerivAt.pow 2).const_mul (2⁻¹ : ℝ) using 1; ring
    rw [ksSpatialOp_apply]
    convert ((hd3 x).hasDerivAt.add (hd1 x).hasDerivAt).add hpow using 1
    · ext y; simp only [F, ksFlux_apply, Pi.add_apply]
    · have h2 : deriv (deriv u) x = deriv^[2] u x := rfl
      have h4 : deriv (deriv^[3] u) x = deriv^[4] u x := rfl
      rw [h2, h4]
  have hint : IntervalIntegrable (ksSpatialOp u) volume a (a + L) := by
    rw [ksSpatialOp_def]
    exact ((hc4.add hc2).add (hd0.continuous.mul hd1.continuous)).intervalIntegrable a (a + L)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hp1 := periodic_iterate_deriv hu_per 1 a
  have hp3 := periodic_iterate_deriv hu_per 3 a
  simp only [Function.iterate_one] at hp1
  simp only [F, ksFlux_apply, hu_per a, hp1, hp3, sub_self]

/-- **$L^2$ energy balance of the periodic KS operator**: for any $C^4$ $L$-periodic profile $u$,
$\int_a^{a+L} u(x)\,\mathcal{L}_{\mathrm{KS}}(u)(x)\,dx =
\int_a^{a+L} \bigl((u''(x))^2 - (u'(x))^2\bigr)\,dx$. -/
theorem intervalIntegral_mul_ksSpatialOp_eq_of_periodic {u : ℝ → ℝ} {L : ℝ}
    (hu_per : Function.Periodic u L) (hu_smooth : ContDiff ℝ (4 : ℕ) u) (a : ℝ) :
    ∫ x in a..a + L, u x * ksSpatialOp u x =
      ∫ x in a..a + L, ((deriv^[2] u x) ^ 2 - (deriv u x) ^ 2) := by
  have hd0 : Differentiable ℝ u := hu_smooth.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv u) :=
    (contDiff_iterate_deriv (n := 3) (k := 1) hu_smooth).differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv^[2] u) :=
    (contDiff_iterate_deriv (n := 2) (k := 2) hu_smooth).differentiable (by norm_num)
  have hd3 : Differentiable ℝ (deriv^[3] u) :=
    (contDiff_iterate_deriv (n := 1) (k := 3) hu_smooth).differentiable (by norm_num)
  have hc4 : Continuous (deriv^[4] u) :=
    (contDiff_iterate_deriv (n := 0) (k := 4) hu_smooth).continuous
  let G : ℝ → ℝ := fun y ↦
    u y * deriv^[3] u y - deriv u y * deriv^[2] u y + u y * deriv u y + (3⁻¹ : ℝ) * (u y) ^ 3
  have hderiv : ∀ x ∈ Set.uIcc a (a + L),
      HasDerivAt G (u x * ksSpatialOp u x - ((deriv^[2] u x) ^ 2 - (deriv u x) ^ 2)) x :=
    fun x _ ↦ by
      have h1 := (hd0 x).hasDerivAt.fun_mul (hd3 x).hasDerivAt
      have h2 := (hd1 x).hasDerivAt.fun_mul (hd2 x).hasDerivAt
      have h3 := (hd0 x).hasDerivAt.fun_mul (hd1 x).hasDerivAt
      have h4 := ((hd0 x).hasDerivAt.fun_pow 3).const_mul (3⁻¹ : ℝ)
      have h2' : deriv (deriv u) x = deriv^[2] u x := rfl
      have h3' : deriv (deriv^[2] u) x = deriv^[3] u x := rfl
      have h4' : deriv (deriv^[3] u) x = deriv^[4] u x := rfl
      rw [ksSpatialOp_apply]
      convert ((h1.fun_sub h2).fun_add h3).fun_add h4 using 1
      rw [h2', h3', h4']; ring
  have hcL : Continuous fun x ↦ u x * ksSpatialOp u x := by
    simp only [ksSpatialOp_apply]
    exact hd0.continuous.mul ((hc4.add hd2.continuous).add (hd0.continuous.mul hd1.continuous))
  have hcR : Continuous fun x ↦ (deriv^[2] u x) ^ 2 - (deriv u x) ^ 2 :=
    (hd2.continuous.pow 2).sub (hd1.continuous.pow 2)
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcL.sub hcR).intervalIntegrable a (a + L))
  have hp1 := periodic_iterate_deriv hu_per 1 a
  have hp2 := periodic_iterate_deriv hu_per 2 a
  have hp3 := periodic_iterate_deriv hu_per 3 a
  simp only [Function.iterate_one] at hp1
  have hG : G (a + L) - G a = 0 := by simp only [G, hu_per a, hp1, hp2, hp3, sub_self]
  rw [hG, intervalIntegral.integral_sub (hcL.intervalIntegrable a (a + L))
    (hcR.intervalIntegrable a (a + L))] at hsub
  exact sub_eq_zero.mp hsub

/-- Centered Fourier wave number $\kappa_k = \frac{2\pi}{L} m(k)$ on `ZMod D`. -/
@[expose] noncomputable def ksWaveNumber (L : ℝ) (D : ℕ) (k : ZMod D) : ℝ :=
  (2 * Real.pi / L) * if 2 * k.val ≤ D then (k.val : ℝ) else (k.val : ℝ) - (D : ℝ)
@[simp] lemma ksWaveNumber_zero (L : ℝ) (D : ℕ) : ksWaveNumber L D 0 = 0 := by simp [ksWaveNumber]

/-- Linear Kuramoto–Sivashinsky Fourier symbol $\lambda_k = \kappa_k^2 - \kappa_k^4$. -/
@[expose] noncomputable def ksLinearSymbol (L : ℝ) (D : ℕ) (k : ZMod D) : ℝ :=
  (ksWaveNumber L D k) ^ 2 - (ksWaveNumber L D k) ^ 4
@[simp] lemma ksLinearSymbol_zero (L : ℝ) (D : ℕ) : ksLinearSymbol L D 0 = 0 := by
  simp [ksLinearSymbol]

/-- Pseudospectral linear operator matrix $M_{\mathrm{KS}}$ on `ZMod D → ℝ`. -/
noncomputable def ksSpectralLinearMatrix (L : ℝ) (D : ℕ) [NeZero D] :
    Matrix (ZMod D) (ZMod D) ℝ :=
  Matrix.of fun i j ↦
    ((ZMod.dft).symm (fun k ↦ (ksLinearSymbol L D k : ℂ) *
      ZMod.dft (Pi.single j (1 : ℂ)) k) i).re

/-- Fourier-multiplier characterization of `ksSpectralLinearMatrix L D *ᵥ u`. -/
theorem ksSpectralLinearMatrix_mulVec (L : ℝ) (D : ℕ) [NeZero D] (u : ZMod D → ℝ) (i : ZMod D) :
    (ksSpectralLinearMatrix L D *ᵥ u) i =
      ((ZMod.dft).symm (fun k ↦ (ksLinearSymbol L D k : ℂ) *
        ZMod.dft (fun j ↦ (u j : ℂ)) k) i).re := by
  let φ : (ZMod D → ℂ) →ₗ[ℝ] (ZMod D → ℝ) :=
    { toFun := fun v j ↦ ((ZMod.dft).symm (fun k ↦ (ksLinearSymbol L D k : ℂ) *
        ZMod.dft v k) j).re
      map_add' := fun v₁ v₂ ↦ by
        ext j
        have h : (fun k ↦ (ksLinearSymbol L D k : ℂ) * ZMod.dft (v₁ + v₂) k) =
            (fun k ↦ (ksLinearSymbol L D k : ℂ) * ZMod.dft v₁ k) +
              (fun k ↦ (ksLinearSymbol L D k : ℂ) * ZMod.dft v₂ k) := by
          ext k; simp [mul_add]
        simp only [h, (ZMod.dft).symm.map_add, Pi.add_apply, Complex.add_re]
      map_smul' := fun r v ↦ by
        ext j
        have h : (fun k ↦ (ksLinearSymbol L D k : ℂ) * ZMod.dft (r • v) k) =
            (r : ℂ) • (fun k ↦ (ksLinearSymbol L D k : ℂ) * ZMod.dft v k) := by
          ext k
          change (ksLinearSymbol L D k : ℂ) * ZMod.dft ((r : ℂ) • v) k =
            (r : ℂ) * ((ksLinearSymbol L D k : ℂ) * ZMod.dft v k)
          rw [ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul]; ring
        rw [h, (ZMod.dft).symm.map_smul]
        simp only [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
        rfl }
  have hu : (fun j : ZMod D ↦ (u j : ℂ)) = ∑ j : ZMod D, u j • Pi.single j (1 : ℂ) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  have hmul : (ksSpectralLinearMatrix L D *ᵥ u) i =
      ∑ j : ZMod D, u j * φ (Pi.single j (1 : ℂ)) i := by
    simp only [Matrix.mulVec, dotProduct, ksSpectralLinearMatrix, Matrix.of_apply, φ,
      LinearMap.coe_mk, AddHom.coe_mk, mul_comm]
  have hsum_eq : (∑ j : ZMod D, u j * φ (Pi.single j (1 : ℂ)) i) =
      φ (∑ j : ZMod D, u j • Pi.single j (1 : ℂ)) i := by
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul_of_tower (R := ℝ), Pi.smul_apply, smul_eq_mul]
  rw [hmul, hsum_eq, ← hu]
  rfl

private lemma dft_const_eq_zero_of_ne {D : ℕ} [NeZero D] (c : ℂ) {k : ZMod D} (hk : k ≠ 0) :
    ZMod.dft (fun _ : ZMod D ↦ c) k = 0 := by
  let ψ : AddChar (ZMod D) ℂ :=
    { toFun := fun j ↦ ZMod.stdAddChar (-(j * k))
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun j₁ j₂ ↦ by rw [add_mul, neg_add, AddChar.map_add_eq_mul] }
  have hψ : ψ ≠ 0 := by
    intro h0
    have h1 : ZMod.stdAddChar (-(1 * k)) = ZMod.stdAddChar (0 : ZMod D) := by
      have h0' := DFunLike.congr_fun h0 1
      simpa [ψ] using h0'
    exact hk (neg_eq_zero.mp (by simpa using ZMod.injective_stdAddChar h1))
  have hsum : ∑ j : ZMod D, ψ j = 0 := (AddChar.sum_eq_zero_iff_ne_zero (ψ := ψ)).mpr hψ
  rw [ZMod.dft_apply]
  calc ∑ j : ZMod D, ZMod.stdAddChar (-(j * k)) • c
      = (∑ j : ZMod D, ψ j) * c := by simp [ψ, Finset.sum_mul]
    _ = 0 := by rw [hsum, zero_mul]

/-- Uniform profiles are in the kernel of `ksSpectralLinearMatrix L D`. -/
theorem ksSpectralLinearMatrix_mulVec_const (L : ℝ) (D : ℕ) [NeZero D] (c : ℝ) :
    ksSpectralLinearMatrix L D *ᵥ (fun _ : ZMod D ↦ c) = 0 := by
  ext i; rw [ksSpectralLinearMatrix_mulVec]
  have hfreq : (fun k : ZMod D ↦ (ksLinearSymbol L D k : ℂ) *
      ZMod.dft (fun _ : ZMod D ↦ (c : ℂ)) k) = 0 := by
    ext k; by_cases hk : k = 0
    · subst hk; simp
    · simp [dft_const_eq_zero_of_ne (c : ℂ) hk]
  rw [hfreq, map_zero, Pi.zero_apply, Complex.zero_re, Pi.zero_apply]

/-- Pseudospectral Kuramoto–Sivashinsky nonlinear operator $-\frac{1}{2}\partial_x(u^2)$. -/
noncomputable def ksPseudospectralNonlinear (L : ℝ) (D : ℕ) [NeZero D]
    (u : ZMod D → ℝ) (i : ZMod D) : ℝ :=
  ((ZMod.dft).symm (fun k ↦ -(2⁻¹ : ℂ) * Complex.I * (ksWaveNumber L D k : ℂ) *
    ZMod.dft (fun j ↦ (u j : ℂ) ^ 2) k) i).re

/-- Uniform profiles annihilate `ksPseudospectralNonlinear`. -/
theorem ksPseudospectralNonlinear_const (L : ℝ) (D : ℕ) [NeZero D] (c : ℝ) :
    ksPseudospectralNonlinear L D (fun _ : ZMod D ↦ c) = 0 := by
  ext i; rw [ksPseudospectralNonlinear]
  have hfreq : (fun k : ZMod D ↦ -(2⁻¹ : ℂ) * Complex.I * (ksWaveNumber L D k : ℂ) *
      ZMod.dft (fun _ : ZMod D ↦ (c : ℂ) ^ 2) k) = 0 := by
    ext k; by_cases hk : k = 0
    · subst hk; simp
    · simp [dft_const_eq_zero_of_ne ((c : ℂ) ^ 2) hk]
  rw [hfreq, map_zero, Pi.zero_apply, Complex.zero_re, Pi.zero_apply]

/-- Global Fréchet differentiability of `ksPseudospectralNonlinear L D`. -/
theorem differentiable_ksPseudospectralNonlinear (L : ℝ) (D : ℕ) [NeZero D] :
    Differentiable ℝ (ksPseudospectralNonlinear L D) := by
  let post : (ZMod D → ℂ) →ₗ[ℝ] (ZMod D → ℝ) :=
    { toFun := fun w i ↦ ((ZMod.dft).symm (fun k ↦
        -(2⁻¹ : ℂ) * Complex.I * (ksWaveNumber L D k : ℂ) * ZMod.dft w k) i).re
      map_add' := fun w₁ w₂ ↦ by
        ext i
        have h : (fun k ↦ -(2⁻¹ : ℂ) * Complex.I * (ksWaveNumber L D k : ℂ) *
              ZMod.dft (w₁ + w₂) k) =
            (fun k ↦ -(2⁻¹ : ℂ) * Complex.I * (ksWaveNumber L D k : ℂ) * ZMod.dft w₁ k) +
              (fun k ↦ -(2⁻¹ : ℂ) * Complex.I * (ksWaveNumber L D k : ℂ) * ZMod.dft w₂ k) := by
          ext k; simp [mul_add]
        simp only [h, (ZMod.dft).symm.map_add, Pi.add_apply, Complex.add_re]
      map_smul' := fun r w ↦ by
        ext i
        have h : (fun k ↦ -(2⁻¹ : ℂ) * Complex.I * (ksWaveNumber L D k : ℂ) *
              ZMod.dft (r • w) k) =
            (r : ℂ) • (fun k ↦ -(2⁻¹ : ℂ) * Complex.I * (ksWaveNumber L D k : ℂ) * ZMod.dft w k)
              := by
          ext k
          change -(2⁻¹ : ℂ) * Complex.I * (ksWaveNumber L D k : ℂ) * ZMod.dft ((r : ℂ) • w) k =
            (r : ℂ) * (-(2⁻¹ : ℂ) * Complex.I * (ksWaveNumber L D k : ℂ) * ZMod.dft w k)
          rw [ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul]; ring
        rw [h, (ZMod.dft).symm.map_smul]
        simp only [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
        rfl }
  have hsq : Differentiable ℝ (fun (u : ZMod D → ℝ) (j : ZMod D) ↦ (u j : ℂ) ^ 2) := by
    rw [differentiable_pi]; intro j
    exact (Complex.ofRealCLM.differentiable.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod D ↦ ℝ) j).differentiable).pow 2
  exact post.toContinuousLinearMap.differentiable.comp hsq

/-- Single-step Kassam–Trefethen ETDRK4 propagator for Kuramoto–Sivashinsky on `ZMod D → ℝ`. -/
noncomputable def ksETDRK4Step (L dt : ℝ) {D : ℕ} [NeZero D] (u : ZMod D → ℝ) : ZMod D → ℝ :=
  NumericalAnalysis.etdrk4Update (ksSpectralLinearMatrix L D)
    (fun _ ↦ ksPseudospectralNonlinear L D) 0 dt u

/-- Global Fréchet differentiability of `ksETDRK4Step L dt`. -/
theorem differentiable_ksETDRK4Step (L dt : ℝ) {D : ℕ} [NeZero D] :
    Differentiable ℝ (ksETDRK4Step (D := D) L dt) := by
  let M := ksSpectralLinearMatrix L D
  let N := ksPseudospectralNonlinear L D
  have hN : Differentiable ℝ N := by convert differentiable_ksPseudospectralNonlinear L D
  have hlin : ∀ A : Matrix (ZMod D) (ZMod D) ℝ,
      Differentiable ℝ (fun v : ZMod D → ℝ ↦ A *ᵥ v) := fun A ↦ by
    convert A.mulVecLin.toContinuousLinearMap.differentiable; rfl
  have hA : Differentiable ℝ (fun u ↦ NumericalAnalysis.etdrk4StageA M (fun _ ↦ N) 0 dt u) := by
    have h := (hlin (NormedSpace.exp ((dt / 2) • M))).fun_add
      (((hlin (NumericalAnalysis.phiSeries 1 ((dt / 2) • M))).comp hN).const_smul (dt / 2))
    convert h using 2 with u
    rw [NumericalAnalysis.etdrk4StageA_apply]; rfl
  have hB : Differentiable ℝ (fun u ↦ NumericalAnalysis.etdrk4StageB M (fun _ ↦ N) 0 dt u) := by
    have h := (hlin (NormedSpace.exp ((dt / 2) • M))).fun_add
      (((hlin (NumericalAnalysis.phiSeries 1 ((dt / 2) • M))).comp
        (hN.comp hA)).const_smul (dt / 2))
    convert h using 2 with u
    rw [NumericalAnalysis.etdrk4StageB_apply]; rfl
  have hC : Differentiable ℝ (fun u ↦ NumericalAnalysis.etdrk4StageC M (fun _ ↦ N) 0 dt u) := by
    have h := ((hlin (NormedSpace.exp ((dt / 2) • M))).comp hA).fun_add
      (((hlin (NumericalAnalysis.phiSeries 1 ((dt / 2) • M))).comp
        (((hN.comp hB).const_smul (2 : ℝ)).fun_sub hN)).const_smul (dt / 2))
    convert h using 2 with u
    rw [NumericalAnalysis.etdrk4StageC_apply]; rfl
  have hU := (hlin (NormedSpace.exp (dt • M))).fun_add
    (((((hlin (NumericalAnalysis.etdrk4Alpha (dt • M))).comp hN).fun_add
      ((hlin (NumericalAnalysis.etdrk4Beta (dt • M))).comp
        ((hN.comp hA).fun_add (hN.comp hB)))).fun_add
      ((hlin (NumericalAnalysis.etdrk4Gamma (dt • M))).comp (hN.comp hC))).const_smul dt)
  convert hU using 2 with u
  rw [ksETDRK4Step, NumericalAnalysis.etdrk4Update_apply]; rfl

private lemma exp_smul_ksSpectralLinearMatrix_mulVec_const (L s : ℝ) (D : ℕ) [NeZero D]
    (c : ℝ) :
    NormedSpace.exp (s • ksSpectralLinearMatrix L D) *ᵥ (fun _ : ZMod D ↦ c) =
      fun _ : ZMod D ↦ c := by
  let M := ksSpectralLinearMatrix L D
  have hpow : ∀ k : ℕ, (s • M) ^ k *ᵥ (fun _ : ZMod D ↦ c) =
      if k = 0 then (fun _ : ZMod D ↦ c) else 0 := fun k ↦ by
    cases k with
    | zero => simp
    | succ k =>
      induction k with
      | zero => simp [M, Matrix.smul_mulVec, ksSpectralLinearMatrix_mulVec_const]
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]; simp
  have hsum := NumericalAnalysis.matrix_phiSeries_mulVec_hasSum 0 (s • M) (fun _ : ZMod D ↦ c)
  rw [NumericalAnalysis.matrix_phiSeries_zero] at hsum
  have hsingle : HasSum (fun k : ℕ ↦
      ((k + 0).factorial : ℚ)⁻¹ • (s • M) ^ k *ᵥ (fun _ : ZMod D ↦ c))
      (fun _ : ZMod D ↦ c) := by
    convert hasSum_single (f := fun k : ℕ ↦
      ((k + 0).factorial : ℚ)⁻¹ • (s • M) ^ k *ᵥ (fun _ : ZMod D ↦ c)) 0
      (fun k hk ↦ by simp only [hpow k, hk, ↓reduceIte, smul_zero])
    simp
  exact hsum.unique hsingle

/-- Uniform profiles are exact fixed points of `ksETDRK4Step`. -/
theorem ksETDRK4Step_const (L dt : ℝ) {D : ℕ} [NeZero D] (c : ℝ) :
    ksETDRK4Step L dt (fun _ : ZMod D ↦ c) = fun _ : ZMod D ↦ c := by
  have hhalf := exp_smul_ksSpectralLinearMatrix_mulVec_const L (dt / 2) D c
  have hfull := exp_smul_ksSpectralLinearMatrix_mulVec_const L dt D c
  have hN0 := ksPseudospectralNonlinear_const L D c
  have hA : NumericalAnalysis.etdrk4StageA (ksSpectralLinearMatrix L D)
      (fun _ ↦ ksPseudospectralNonlinear L D) 0 dt (fun _ ↦ c) = fun _ ↦ c := by
    rw [NumericalAnalysis.etdrk4StageA_apply, hN0, Matrix.mulVec_zero, smul_zero, add_zero, hhalf]
  have hB : NumericalAnalysis.etdrk4StageB (ksSpectralLinearMatrix L D)
      (fun _ ↦ ksPseudospectralNonlinear L D) 0 dt (fun _ ↦ c) = fun _ ↦ c := by
    rw [NumericalAnalysis.etdrk4StageB_apply, hA, hN0, Matrix.mulVec_zero, smul_zero, add_zero,
      hhalf]
  have hC : NumericalAnalysis.etdrk4StageC (ksSpectralLinearMatrix L D)
      (fun _ ↦ ksPseudospectralNonlinear L D) 0 dt (fun _ ↦ c) = fun _ ↦ c := by
    rw [NumericalAnalysis.etdrk4StageC_apply, hA, hB, hN0, smul_zero, sub_self,
      Matrix.mulVec_zero, smul_zero, add_zero, hhalf]
  simp only [ksETDRK4Step, NumericalAnalysis.etdrk4Update_apply, hA, hB, hC, hN0,
    Matrix.mulVec_zero, add_zero, smul_zero, hfull]

/-- Section 3.2 benchmark Kuramoto–Sivashinsky assimilation operator: 5 ETDRK4 steps with
$L = 22$, $D = 256$, and $\Delta t = 1/4$ (`ex_article.tex:399`). -/
noncomputable def ksBenchmarkAssimilationStep : (ZMod 256 → ℝ) → (ZMod 256 → ℝ) :=
  (ksETDRK4Step 22 (1 / 4))^[5]

/-- Global Fréchet differentiability of `ksBenchmarkAssimilationStep`. -/
theorem differentiable_ksBenchmarkAssimilationStep :
    Differentiable ℝ ksBenchmarkAssimilationStep :=
  (differentiable_ksETDRK4Step (D := 256) 22 (1 / 4)).iterate 5

/-- Uniform profiles are stationary equilibria of `ksBenchmarkAssimilationStep`. -/
theorem ksBenchmarkAssimilationStep_const (c : ℝ) :
    ksBenchmarkAssimilationStep (fun _ : ZMod 256 ↦ c) = fun _ : ZMod 256 ↦ c :=
  Function.iterate_fixed (ksETDRK4Step_const 22 (1 / 4) c) 5

end KuramotoSivashinskyExtensions

/-! ### 2. Continuous Lorenz '96 ODE Flow, Explicit Jacobian, and RK4 Chain Rule -/
section Lorenz96Extensions

/-- Explicit Jacobian matrix $J_{\mathrm{L96}}(x)$ of `lorenz96RHS F` at $x : \mathrm{ZMod}\;D \to
\mathbb{R}$. -/
@[expose] def lorenz96RHSJacobian {D : ℕ} (x : ZMod D → ℝ) : Matrix (ZMod D) (ZMod D) ℝ :=
  Matrix.of fun i j ↦
    (if j = i - 1 then -(x (i - 2) + x (i + 1)) else 0) +
    (if j = i - 2 then -x (i - 1) else 0) +
    (if j = i + 1 then -x (i - 1) else 0) +
    (if j = i then -1 else 0)

lemma lorenz96RHSJacobian_def {D : ℕ} (x : ZMod D → ℝ) :
    lorenz96RHSJacobian x = Matrix.of fun i j ↦
      (if j = i - 1 then -(x (i - 2) + x (i + 1)) else 0) +
      (if j = i - 2 then -x (i - 1) else 0) +
      (if j = i + 1 then -x (i - 1) else 0) +
      (if j = i then -1 else 0) := rfl

@[simp, grind =] lemma lorenz96RHSJacobian_apply {D : ℕ} (x : ZMod D → ℝ) (i j : ZMod D) :
    lorenz96RHSJacobian x i j =
      (if j = i - 1 then -(x (i - 2) + x (i + 1)) else 0) +
      (if j = i - 2 then -x (i - 1) else 0) +
      (if j = i + 1 then -x (i - 1) else 0) +
      (if j = i then -1 else 0) := rfl

/-- Action of `lorenz96RHSJacobian x` on a tangent perturbation $v$. -/
theorem mulVec_lorenz96RHSJacobian_apply {D : ℕ} [NeZero D] (x v : ZMod D → ℝ) (i : ZMod D) :
    (lorenz96RHSJacobian x *ᵥ v) i =
      -(x (i - 2) + x (i + 1)) * v (i - 1) - x (i - 1) * (v (i - 2) + v (i + 1)) - v i := by
  simp only [Matrix.mulVec, dotProduct, lorenz96RHSJacobian_apply, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Explicit Fréchet derivative of `lorenz96RHS F` at $x$ given by `lorenz96RHSJacobian x`. -/
theorem hasFDerivAt_lorenz96RHS {D : ℕ} [NeZero D] (F : ℝ) (x : ZMod D → ℝ) :
    HasFDerivAt (lorenz96RHS F) (lorenz96RHSJacobian x).mulVecLin.toContinuousLinearMap x := by
  rw [hasFDerivAt_pi']; intro i
  have hp : ∀ j : ZMod D, HasFDerivAt (fun y : ZMod D → ℝ ↦ y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod D ↦ ℝ) j) x :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod D ↦ ℝ) j).hasFDerivAt
  have hprod := (hp (i - 1)).fun_neg.fun_mul ((hp (i - 2)).fun_add (hp (i + 1)))
  have hfun : (fun y : ZMod D → ℝ ↦ -y (i - 1) * (y (i - 2) + y (i + 1)) - y i + F) =
      fun y ↦ lorenz96RHS F y i := by
    ext y; simp only [lorenz96RHS_apply]
  rw [← hfun]
  refine ((hprod.fun_sub (hp i)).add_const F).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    add_apply, sub_apply, neg_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, mulVec_lorenz96RHSJacobian_apply, smul_eq_mul]
  ring

/-- Explicit `fderiv ℝ (lorenz96RHS F) x`. -/
@[simp, grind =] theorem fderiv_lorenz96RHS {D : ℕ} [NeZero D] (F : ℝ) (x : ZMod D → ℝ) :
    fderiv ℝ (lorenz96RHS F) x = (lorenz96RHSJacobian x).mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_lorenz96RHS F x).fderiv

private lemma norm_lorenz96RHS_sub_le {D : ℕ} [NeZero D] (F : ℝ) {x y : ZMod D → ℝ} {R : ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖lorenz96RHS F x - lorenz96RHS F y‖ ≤ (4 * R + 1) * ‖x - y‖ := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hc : ∀ (u : ZMod D → ℝ) (j : ZMod D), |u j| ≤ ‖u‖ :=
    fun u j ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm u j
  have hcdiff : ∀ j : ZMod D, |x j - y j| ≤ ‖x - y‖ := fun j ↦ hc (x - y) j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hdec : lorenz96RHS F x i - lorenz96RHS F y i =
      -(x (i - 1) - y (i - 1)) * (x (i - 2) + x (i + 1)) -
        y (i - 1) * ((x (i - 2) - y (i - 2)) + (x (i + 1) - y (i + 1))) - (x i - y i) := by
    simp only [lorenz96RHS_apply]; ring
  rw [Pi.sub_apply, Real.norm_eq_abs, hdec]
  have h1 : |-(x (i - 1) - y (i - 1)) * (x (i - 2) + x (i + 1))| ≤ ‖x - y‖ * (2 * R) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul (hcdiff (i - 1))
      ((abs_add_le _ _).trans (by linarith [hc x (i - 2), hc x (i + 1)]))
      (abs_nonneg _) (by positivity)
  have h2 : |y (i - 1) * ((x (i - 2) - y (i - 2)) + (x (i + 1) - y (i + 1)))| ≤
      R * (2 * ‖x - y‖) := by
    rw [abs_mul]
    exact mul_le_mul ((hc y (i - 1)).trans hy)
      ((abs_add_le _ _).trans (by linarith [hcdiff (i - 2), hcdiff (i + 1)]))
      (abs_nonneg _) hR
  calc |-(x (i - 1) - y (i - 1)) * (x (i - 2) + x (i + 1)) -
        y (i - 1) * ((x (i - 2) - y (i - 2)) + (x (i + 1) - y (i + 1))) - (x i - y i)|
      ≤ |-(x (i - 1) - y (i - 1)) * (x (i - 2) + x (i + 1)) -
          y (i - 1) * ((x (i - 2) - y (i - 2)) + (x (i + 1) - y (i + 1)))| + |x i - y i| :=
        abs_sub _ _
    _ ≤ |-(x (i - 1) - y (i - 1)) * (x (i - 2) + x (i + 1))| +
          |y (i - 1) * ((x (i - 2) - y (i - 2)) + (x (i + 1) - y (i + 1)))| + |x i - y i| := by
        gcongr; exact abs_sub _ _
    _ ≤ ‖x - y‖ * (2 * R) + R * (2 * ‖x - y‖) + ‖x - y‖ := by
        gcongr; exact hcdiff i
    _ = (4 * R + 1) * ‖x - y‖ := by ring

/-- `lorenz96RHS F` is Lipschitz on every closed ball `Metric.closedBall x₀ a`. -/
theorem lipschitzOnWith_lorenz96RHS_closedBall {D : ℕ} [NeZero D] (F : ℝ) (x₀ : ZMod D → ℝ)
    (a : ℝ≥0) :
    LipschitzOnWith ⟨4 * (‖x₀‖ + a) + 1, by positivity⟩
      (lorenz96RHS F) (Metric.closedBall x₀ a) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hx' : ‖x‖ ≤ ‖x₀‖ + a := by
    have := norm_sub_le_norm_sub_add_norm_sub x x₀ 0
    simp only [sub_zero] at this
    exact (this.trans (add_le_add (Metric.mem_closedBall.mp hx) le_rfl)).trans_eq (add_comm _ _)
  have hy' : ‖y‖ ≤ ‖x₀‖ + a := by
    have := norm_sub_le_norm_sub_add_norm_sub y x₀ 0
    simp only [sub_zero] at this
    exact (this.trans (add_le_add (Metric.mem_closedBall.mp hy) le_rfl)).trans_eq (add_comm _ _)
  rw [dist_eq_norm]
  change _ ≤ (4 * (‖x₀‖ + a) + 1) * ‖x - y‖
  exact norm_lorenz96RHS_sub_le F hx' hy'

/-- Explicit `IsPicardLindelof` certificate for the Lorenz '96 ODE around `(t₀, x₀)`. -/
theorem isPicardLindelof_lorenz96RHS {D : ℕ} [NeZero D] (F t₀ : ℝ) (x₀ : ZMod D → ℝ) :
    ∃ (ε : ℝ) (hε : 0 < ε) (L K : ℝ≥0),
      IsPicardLindelof (fun _ ↦ lorenz96RHS F) (tmin := t₀ - ε) (tmax := t₀ + ε)
        ⟨t₀, by linarith, by linarith⟩ x₀ 1 0 L K := by
  let R := ‖x₀‖ + 1
  have hR : 0 ≤ R := by positivity
  let L : ℝ≥0 := ⟨2 * R ^ 2 + R + |F|, by positivity⟩
  let K : ℝ≥0 := ⟨4 * R + 1, by positivity⟩
  let ε : ℝ := 1 / ((L : ℝ) + 1)
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, L, K, IsPicardLindelof.of_time_independent (fun x hx ↦ ?_) ?_ ?_⟩
  · have hx' : ‖x‖ ≤ R := by
      have hsub := norm_le_norm_add_norm_sub' x x₀
      have hmem : ‖x - x₀‖ ≤ (1 : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      linarith
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have hc : ∀ j : ZMod D, |x j| ≤ R := fun j ↦
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j : |x j| ≤ ‖x‖).trans hx'
    rw [Real.norm_eq_abs, lorenz96RHS_apply]
    have hm : |-x (i - 1) * (x (i - 2) + x (i + 1))| ≤ 2 * R ^ 2 := by
      rw [abs_mul, abs_neg]
      calc |x (i - 1)| * |x (i - 2) + x (i + 1)|
          ≤ R * (R + R) := mul_le_mul (hc _) ((abs_add_le _ _).trans (add_le_add (hc _) (hc _)))
            (abs_nonneg _) hR
        _ = 2 * R ^ 2 := by ring
    calc |-x (i - 1) * (x (i - 2) + x (i + 1)) - x i + F|
        ≤ |-x (i - 1) * (x (i - 2) + x (i + 1)) - x i| + |F| := abs_add_le _ _
      _ ≤ |-x (i - 1) * (x (i - 2) + x (i + 1))| + |x i| + |F| := by
          linarith [abs_sub (-x (i - 1) * (x (i - 2) + x (i + 1))) (x i)]
      _ ≤ (L : ℝ) := by change _ ≤ 2 * R ^ 2 + R + |F|; linarith [hc i]
  · have hK : K = ⟨4 * (‖x₀‖ + ↑(1 : ℝ≥0)) + 1, by positivity⟩ := Subtype.ext rfl
    rw [hK]
    exact lipschitzOnWith_lorenz96RHS_closedBall F x₀ 1
  · simp only [add_sub_cancel_left, sub_sub_cancel, max_self, NNReal.coe_one, NNReal.coe_zero,
      sub_zero, ε]
    rw [mul_one_div, div_le_one (by positivity)]; linarith

/-- **Picard–Lindelöf local existence and uniqueness for the Lorenz '96 ODE**: for every initial
time `t₀` and state `x₀ : ZMod D → ℝ`, there exists `ε > 0` and a unique differentiable curve `α`
on `(t₀ - ε, t₀ + ε)` remaining in `closedBall x₀ 1` with `α t₀ = x₀` and
`α'(t) = lorenz96RHS F (α t)`. -/
theorem exists_hasDerivAt_lorenz96RHS_and_unique {D : ℕ} [NeZero D] (F t₀ : ℝ)
    (x₀ : ZMod D → ℝ) :
    ∃ (ε : ℝ) (_ : 0 < ε) (α : ℝ → ZMod D → ℝ),
      α t₀ = x₀ ∧
      (∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
        HasDerivAt α (lorenz96RHS F (α t)) t ∧ α t ∈ Metric.closedBall x₀ 1) ∧
      (∀ β : ℝ → ZMod D → ℝ, β t₀ = x₀ →
        (∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
          HasDerivAt β (lorenz96RHS F (β t)) t ∧ β t ∈ Metric.closedBall x₀ 1) →
        Set.EqOn α β (Set.Ioo (t₀ - ε) (t₀ + ε))) := by
  obtain ⟨ε, hε, L, K, hpl⟩ := isPicardLindelof_lorenz96RHS F t₀ x₀
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (Metric.mem_closedBall_self le_rfl)
  let t₀' : Set.Icc (t₀ - ε) (t₀ + ε) := ⟨t₀, by linarith, by linarith⟩
  have h0 : α.compProj t₀ = x₀ := by
    change α.compProj ↑t₀' = x₀
    rw [ODE.FunSpace.compProj_val, ← hα]
    exact ODE.FunSpace.next_apply₀ hpl (Metric.mem_closedBall_self le_rfl) α
  refine ⟨ε, hε, α.compProj, h0, fun t ht ↦ ?_, fun β hβ0 hβ ↦ ?_⟩
  · have ht_icc : t ∈ Set.Icc (t₀ - ε) (t₀ + ε) := Set.Ioo_subset_Icc_self ht
    have hd := (ODE.hasDerivWithinAt_picard_Icc (α := α.compProj) t₀'.2
      hpl.continuousOn_uncurry α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le) x₀ ht_icc).congr_of_mem
        (fun t' ht' ↦ by
          have h1 := ODE.FunSpace.next_apply hpl (Metric.mem_closedBall_self le_rfl) α
            (t := ⟨t', ht'⟩)
          have h2 := ODE.FunSpace.compProj_val (α := α) (t := ⟨t', ht'⟩)
          rw [← h1, hα, ← h2]) ht_icc
    exact ⟨hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2), α.compProj_mem_closedBall hpl.mul_max_le⟩
  · refine ODE_solution_unique_of_mem_Ioo
      (fun t ht ↦ hpl.lipschitzOnWith t (Set.Ioo_subset_Icc_self ht))
      ⟨by linarith, by linarith⟩ (fun t ht ↦ ?_) hβ (h0.trans hβ0.symm)
    have ht_icc : t ∈ Set.Icc (t₀ - ε) (t₀ + ε) := Set.Ioo_subset_Icc_self ht
    have hd := (ODE.hasDerivWithinAt_picard_Icc (α := α.compProj) t₀'.2
      hpl.continuousOn_uncurry α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le) x₀ ht_icc).congr_of_mem
        (fun t' ht' ↦ by
          have h1 := ODE.FunSpace.next_apply hpl (Metric.mem_closedBall_self le_rfl) α
            (t := ⟨t', ht'⟩)
          have h2 := ODE.FunSpace.compProj_val (α := α) (t := ⟨t', ht'⟩)
          rw [← h1, hα, ← h2]) ht_icc
    exact ⟨hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2), α.compProj_mem_closedBall hpl.mul_max_le⟩

/-- Explicit Fréchet chain-rule derivative of `rk4Step dt f`. -/
theorem hasFDerivAt_rk4Step {α : Type*} [Finite α]
    (dt : ℝ) {f : (α → ℝ) → (α → ℝ)} {df : (α → ℝ) → (α → ℝ) →L[ℝ] (α → ℝ)}
    (hf : ∀ y, HasFDerivAt f (df y) y) (x : α → ℝ) :
    let k1 := f x
    let x2 := x + (dt / 2) • k1
    let k2 := f x2
    let x3 := x + (dt / 2) • k2
    let k3 := f x3
    let x4 := x + dt • k3
    let D1 := df x
    let D2 := (df x2).comp (ContinuousLinearMap.id ℝ (α → ℝ) + (dt / 2) • D1)
    let D3 := (df x3).comp (ContinuousLinearMap.id ℝ (α → ℝ) + (dt / 2) • D2)
    let D4 := (df x4).comp (ContinuousLinearMap.id ℝ (α → ℝ) + dt • D3)
    HasFDerivAt (Papers.arxiv_2406_18066.rk4Step dt f)
      (ContinuousLinearMap.id ℝ (α → ℝ) +
        (dt / 6) • (D1 + (2 : ℝ) • D2 + (2 : ℝ) • D3 + D4)) x := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  intro k1 x2 k2 x3 k3 x4 D1 D2 D3 D4
  have h1 : HasFDerivAt f D1 x := hf x
  have h2 : HasFDerivAt (fun y ↦ f (y + (dt / 2) • f y)) D2 x :=
    (hf x2).comp x ((hasFDerivAt_id x).add (h1.const_smul (dt / 2)))
  have h3 : HasFDerivAt (fun y ↦ f (y + (dt / 2) • f (y + (dt / 2) • f y))) D3 x :=
    (hf x3).comp x ((hasFDerivAt_id x).add (h2.const_smul (dt / 2)))
  have h4 : HasFDerivAt
      (fun y ↦ f (y + dt • f (y + (dt / 2) • f (y + (dt / 2) • f y)))) D4 x :=
    (hf x4).comp x ((hasFDerivAt_id x).add (h3.const_smul dt))
  rw [Papers.arxiv_2406_18066.rk4Step_def]
  exact (hasFDerivAt_id x).add
    ((((h1.add (h2.const_smul (2 : ℝ))).add (h3.const_smul (2 : ℝ))).add h4).const_smul (dt / 6))

/-- Explicit chain-rule `jacobianMatrix` of the RK4-discretized Lorenz '96 operator. -/
theorem jacobianMatrix_rk4Step_lorenz96RHS {D : ℕ} [NeZero D] (dt F : ℝ) (x : ZMod D → ℝ) :
    let k1 := lorenz96RHS F x
    let k2 := lorenz96RHS F (x + (dt / 2) • k1)
    let k3 := lorenz96RHS F (x + (dt / 2) • k2)
    let J1 := lorenz96RHSJacobian x
    let J2 := lorenz96RHSJacobian (x + (dt / 2) • k1) * (1 + (dt / 2) • J1)
    let J3 := lorenz96RHSJacobian (x + (dt / 2) • k2) * (1 + (dt / 2) • J2)
    let J4 := lorenz96RHSJacobian (x + dt • k3) * (1 + dt • J3)
    jacobianMatrix (Papers.arxiv_2406_18066.rk4Step dt (lorenz96RHS F)) x =
      1 + (dt / 6) • (J1 + (2 : ℝ) • J2 + (2 : ℝ) • J3 + J4) := by
  have hd := hasFDerivAt_rk4Step dt (hasFDerivAt_lorenz96RHS (D := D) F) x
  rw [jacobianMatrix_eq_of_hasFDerivAt hd]
  ext i j
  have hsingle : ∀ (A : Matrix (ZMod D) (ZMod D) ℝ), A *ᵥ Pi.single j (1 : ℝ) = A.col j :=
    fun A ↦ by ext r; simp [Matrix.mulVec_single]
  have hcol : ∀ (A B : Matrix (ZMod D) (ZMod D) ℝ), A *ᵥ B.col j = (A * B).col j :=
    fun A B ↦ by ext r; rfl
  simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul, hsingle, hcol,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.col_apply]

end Lorenz96Extensions

/-! ### 3. Gaussian Random Matrix Law for Section 3.2 Linear Model -/
section GaussianMatrixLaw

/-- Product Gaussian measure $\bigotimes_{i, j \in \iota} \mathcal{N}(\mu, v)$ on `Matrix ι ι ℝ`.
-/
@[expose] noncomputable def gaussianMatrixMeasure (ι : Type*) [Fintype ι] (μ v : ℝ≥0) :
    Measure (Matrix ι ι ℝ) :=
  Measure.pi fun _ : ι ↦ Measure.pi fun _ : ι ↦ gaussianReal μ v

instance instIsProbabilityMeasureGaussianMatrixMeasure (ι : Type*) [Fintype ι] (μ v : ℝ≥0) :
    IsProbabilityMeasure (gaussianMatrixMeasure ι μ v) := by
  classical
  have : IsProbabilityMeasure
      (Measure.pi fun _ : ι ↦ Measure.pi fun _ : ι ↦ gaussianReal μ v) := inferInstance
  exact ⟨by rw [gaussianMatrixMeasure]; exact this.measure_univ⟩

/-- Every entry $W_{ij}$ under `gaussianMatrixMeasure ι μ v` has law $\mathcal{N}(\mu, v)$. -/
theorem hasLaw_entry_gaussianMatrixMeasure {ι : Type*} [Fintype ι]
    (μ v : ℝ≥0) (i j : ι) :
    HasLaw (fun W : Matrix ι ι ℝ ↦ W i j) (gaussianReal μ v) (gaussianMatrixMeasure ι μ v) := by
  classical
  have hi := (measurePreserving_eval (μ := fun _ : ι ↦ Measure.pi fun _ : ι ↦ gaussianReal μ v)
    i).hasLaw
  have hj := (measurePreserving_eval (μ := fun _ : ι ↦ gaussianReal μ v) j).hasLaw
  exact hj.comp hi

/-- Joint independence of all entries $W_{ij}$ under `gaussianMatrixMeasure ι μ v`
($W_{ij} \sim \mathcal{N}(\mu, v)$ i.i.d., `ex_article.tex:378`). -/
theorem iIndepFun_entries_gaussianMatrixMeasure {ι : Type*} [Fintype ι] (μ v : ℝ≥0) :
    iIndepFun (fun (p : ι × ι) (W : Matrix ι ι ℝ) ↦ W p.1 p.2)
      (gaussianMatrixMeasure ι μ v) := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let T : ι → ι → Set ℝ := fun i j ↦ if (i, j) ∈ S then sets (i, j) else Set.univ
  have hinter : (⋂ p ∈ S, (fun W : Matrix ι ι ℝ ↦ W p.1 p.2) ⁻¹' sets p) =
      Set.univ.pi fun i ↦ Set.univ.pi (T i) := by
    ext W; simp only [Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun h i _ j _ ↦ ?_, fun h p hp ↦ ?_⟩
    · simp only [T]; split_ifs with hij
      · exact h (i, j) hij
      · exact Set.mem_univ _
    · simpa [T, hp] using h p.1 (Set.mem_univ _) p.2 (Set.mem_univ _)
  have hLHS : gaussianMatrixMeasure ι μ v
      (⋂ p ∈ S, (fun W : Matrix ι ι ℝ ↦ W p.1 p.2) ⁻¹' sets p) =
      ∏ p ∈ S, gaussianReal μ v (sets p) := by
    rw [hinter, gaussianMatrixMeasure]
    change (Measure.pi fun _ : ι ↦ Measure.pi fun _ : ι ↦ gaussianReal μ v)
      (Set.univ.pi fun i ↦ Set.univ.pi (T i)) = _
    rw [Measure.pi_pi]
    have hrow : ∀ i : ι, (Measure.pi fun _ : ι ↦ gaussianReal μ v) (Set.univ.pi (T i)) =
        ∏ j : ι, gaussianReal μ v (T i j) :=
      fun i ↦ Measure.pi_pi (fun _ : ι ↦ gaussianReal μ v) (T i)
    simp_rw [hrow]
    rw [← Fintype.prod_prod_type (f := fun p : ι × ι ↦ gaussianReal μ v (T p.1 p.2))]
    have hite : (fun p : ι × ι ↦ gaussianReal μ v (T p.1 p.2)) =
        fun p : ι × ι ↦ if p ∈ S then gaussianReal μ v (sets p) else 1 := by
      ext p; simp only [T]; split_ifs <;> simp
    rw [hite, Finset.prod_ite_mem, Finset.univ_inter]
  rw [hLHS]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hm : Measurable (fun W : Matrix ι ι ℝ ↦ W p.1 p.2) :=
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  rw [← (hasLaw_entry_gaussianMatrixMeasure (ι := ι) μ v p.1 p.2).map_eq,
    Measure.map_apply hm (hsets p hp)]

/-- Almost-sure Schur stability of `stableLinearMatrix W (1/10)` under `gaussianMatrixMeasure`. -/
theorem ae_abs_eigenvalue_stableLinearMatrix_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ v : ℝ≥0) :
    ∀ᵐ W ∂(gaussianMatrixMeasure ι μ v),
      ∀ i : ι, |(isHermitian_stableLinearMatrix W (1 / 10 : ℝ)).eigenvalues i| < 1 :=
  .of_forall fun W i ↦ abs_eigenvalue_stableLinearMatrix_one_tenth_lt_one W i

/-- Almost-sure strict positive definiteness of `processNoiseCov Q (1/10)` under
`gaussianMatrixMeasure`. -/
theorem ae_posDef_processNoiseCov {ι : Type*} [Fintype ι] [DecidableEq ι] (μ v : ℝ≥0) :
    ∀ᵐ Q ∂(gaussianMatrixMeasure ι μ v), (processNoiseCov Q (1 / 10 : ℝ)).PosDef :=
  .of_forall fun Q ↦ posDef_processNoiseCov_one_tenth Q

end GaussianMatrixLaw

/-! ### 4. Partial Observations (Section 3.3.2) and Steady-State Kalman Characterization -/
section PartialObsAndSteadyState

/-- Row-subselection matrix $H_{\mathrm{even}} \in \mathbb{R}^{m \times 2m}$ observing every
second state coordinate $(H_{\mathrm{even}} x)_i = x_{2i}$ (`ex_article.tex:458`). -/
@[expose] def evenRowSubmatrix (m : ℕ) : Matrix (Fin m) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j ↦ if (j : ℕ) = 2 * (i : ℕ) then 1 else 0

@[simp, grind =] lemma evenRowSubmatrix_apply (m : ℕ) (i : Fin m) (j : Fin (2 * m)) :
    evenRowSubmatrix m i j = if (j : ℕ) = 2 * (i : ℕ) then 1 else 0 := rfl

/-- Orthonormality of rows: $H_{\mathrm{even}} H_{\mathrm{even}}^\top = I_m$. -/
theorem evenRowSubmatrix_mul_transpose (m : ℕ) :
    evenRowSubmatrix m * (evenRowSubmatrix m)ᵀ = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  let j₀ : Fin (2 * m) := ⟨2 * i.1, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · by_cases hik : i = k
    · subst hik; simp [j₀]
    · have hne : (2 * i.1 : ℕ) ≠ 2 * k.1 := by intro h; exact hik (Fin.ext (by omega))
      simp [j₀, hik, hne]
  · intro j _ hj
    have hne : (j : ℕ) ≠ 2 * i.1 := fun h ↦ hj (Fin.ext h)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ j₀)).elim

/-- Coordinate evaluation $(H_{\mathrm{even}} x)_i = x_{2i}$. -/
@[simp] theorem evenRowSubmatrix_mulVec (m : ℕ) (x : Fin (2 * m) → ℝ) (i : Fin m) :
    (evenRowSubmatrix m *ᵥ x) i = x ⟨2 * i.1, by omega⟩ := by
  let j₀ : Fin (2 * m) := ⟨2 * i.1, by omega⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
  · simp [j₀]
  · intro j _ hj; have hne : (j : ℕ) ≠ 2 * i.1 := fun h ↦ hj (Fin.ext h); simp [hne]
  · intro h; exact (h (Finset.mem_univ j₀)).elim

/-- **Bidirectional steady-state Kalman characterization**: `(CHat_ss, K_ss, C_ss)` satisfies
`IsSteadyStateKalman` if and only if `(filteredCov, predictedCov, seqKalmanGain)` remains constant
at `(C_ss, CHat_ss, K_ss)` for all $j \in \mathbb{N}$. -/
theorem isSteadyStateKalman_iff_fixed_point {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (Q : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ) (CHat_ss : Matrix ι ι ℝ) (K_ss : Matrix ι κ ℝ)
    (C_ss : Matrix ι ι ℝ) :
    IsSteadyStateKalman A H Q Γ CHat_ss K_ss C_ss ↔
      ∀ j : ℕ,
        ProbabilityTheory.filteredCov C_ss (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ))
            (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ Γ) j = C_ss ∧
          ProbabilityTheory.predictedCov C_ss (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ))
            (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ Γ) j = CHat_ss ∧
          ProbabilityTheory.seqKalmanGain C_ss (fun _ ↦ A) (fun _ ↦ (1 : Matrix ι ι ℝ))
            (fun _ ↦ Q) (fun _ ↦ H) (fun _ ↦ Γ) j = K_ss := by
  refine ⟨fun hSS j ↦ kalmanCov_eq_steady_of_isSteadyStateKalman hSS j, fun hfp ↦ ?_⟩
  obtain ⟨_, hP0, hK0⟩ := hfp 0
  obtain ⟨hF1, _, _⟩ := hfp 1
  rw [ProbabilityTheory.predictedCov_apply, ProbabilityTheory.filteredCov_zero,
    ← fixedGainForecastCov_eq_kalmanTimeUpdateCov, fixedGainForecastCov_def] at hP0
  change ProbabilityTheory.kalmanFilterGain H Γ _ = K_ss at hK0
  rw [ProbabilityTheory.predictedCov_apply, ProbabilityTheory.filteredCov_zero,
    ← fixedGainForecastCov_eq_kalmanTimeUpdateCov, fixedGainForecastCov_def, hP0] at hK0
  rw [ProbabilityTheory.filteredCov_succ, ProbabilityTheory.predictedCov_apply,
    ProbabilityTheory.filteredCov_zero, ← fixedGainForecastCov_eq_kalmanTimeUpdateCov,
    fixedGainForecastCov_def, hP0, ProbabilityTheory.kalmanMeasUpdateCov_def, hK0] at hF1
  rw [isSteadyStateKalman_iff]
  refine ⟨?_, hK0.symm.trans (ProbabilityTheory.kalmanFilterGain_def _ _ _), hF1.symm⟩
  calc CHat_ss = A * C_ss * Aᵀ + Q := hP0.symm
    _ = A * ((1 - K_ss * H) * CHat_ss) * Aᵀ + Q := by rw [← hF1]
    _ = A * (1 - K_ss * H) * CHat_ss * Aᵀ + Q := by simp only [Matrix.mul_assoc]

end PartialObsAndSteadyState

/-! ### 5. Gaussian Localization PSD and Regularized EnKF Variational Objective -/
section LocalizationPSDAndRegularizedObjective

/-- Geodesic periodic grid distance on `ZMod D` of length $L$. -/
@[expose] noncomputable def periodicGridDist (L : ℝ) (D : ℕ) (i k : ZMod D) : ℝ :=
  (L / D) * min ((i - k).val : ℝ) ((D : ℝ) - ((i - k).val : ℝ))

theorem periodicGridDist_self (L : ℝ) (D : ℕ) (i : ZMod D) : periodicGridDist L D i i = 0 := by
  simp [periodicGridDist]

private noncomputable def circleEmbedFun (L t : ℝ) : ℂ :=
  ((L / (2 * Real.pi)) : ℂ) * Complex.exp (↑(2 * Real.pi * t / L) * Complex.I)

private lemma circleEmbedFun_periodic (L : ℝ) : Function.Periodic (circleEmbedFun L) L :=
  fun t ↦ by
    by_cases hL : L = 0
    · subst hL; simp [circleEmbedFun]
    · simp only [circleEmbedFun]
      congr 1
      have hreal : 2 * Real.pi * (t + L) / L = 2 * Real.pi * t / L + 2 * Real.pi := by
        field_simp
      rw [hreal]
      push_cast
      rw [add_mul, Complex.exp_periodic _]

/-- Isometric planar embedding of `AddCircle L` into `ℂ` with chord radius $L / (2\pi)$. -/
noncomputable def circleEmbed (L : ℝ) : AddCircle L → ℂ :=
  (circleEmbedFun_periodic L).lift

/-- Circle chordal distance on `AddCircle L`, matching geodesic distance to $O(\Delta x^2/L^2)$.
-/
noncomputable def circleChordDist (L : ℝ) (x y : AddCircle L) : ℝ :=
  ‖circleEmbed L x - circleEmbed L y‖

theorem circleChordDist_symm (L : ℝ) (x y : AddCircle L) :
    circleChordDist L x y = circleChordDist L y x := norm_sub_rev _ _

@[simp] theorem circleChordDist_self (L : ℝ) (x : AddCircle L) :
    circleChordDist L x x = 0 := by simp [circleChordDist]

/-- **Gaussian kernel positive semidefiniteness via series expansion**: for any map
$\varphi : \iota \to H$ into a real inner product space and $\ell > 0$, the Gaussian localization
matrix $(L)_{ik} = \exp(-\|\varphi(i) - \varphi(k)\|^2 / \ell)$ is positive semidefinite. -/
theorem posSemidef_localizationMatrix_of_norm_sub {ι H : Type*} [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (φ : ι → H) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (localizationMatrix (fun i k ↦ ‖φ i - φ k‖) ℓ).PosSemidef := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  let G : Matrix ι ι ℝ := Matrix.of fun i k ↦ (2 / ℓ) * ⟪φ i, φ k⟫
  have hG_symm : G.IsSymm := by ext i k; simp [G, real_inner_comm]
  have hG_psd : G.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hG_symm, fun x ↦ ?_⟩
    have hdot : star x ⬝ᵥ (G *ᵥ x) = (2 / ℓ) * ‖∑ i : ι, x i • φ i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        star_trivial, dotProduct, Matrix.mulVec, G, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdot]; positivity
  let GPow : ℕ → Matrix ι ι ℝ := fun n ↦ Matrix.of fun i k ↦ (G i k) ^ n
  have hGPow : ∀ n : ℕ, (GPow n).PosSemidef := fun n ↦ by
    induction n with
    | zero =>
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨by ext i k; simp [GPow], fun x ↦ ?_⟩
      have hsq : star x ⬝ᵥ (GPow 0 *ᵥ x) = (∑ i : ι, x i) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, GPow, Matrix.of_apply, pow_zero,
          one_mul, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      rw [hsq]; exact sq_nonneg _
    | succ n ih =>
      have hhad : GPow (n + 1) = Matrix.hadamard G (GPow n) := by
        ext i k; simp [GPow, pow_succ']
      rw [hhad]; exact hG_psd.hadamard ih
  let K : Matrix ι ι ℝ := Matrix.of fun i k ↦ Real.exp (G i k)
  have hK_symm : K.IsSymm := by ext i k; simp [K, hG_symm.apply]
  have hK_psd : K.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hK_symm, fun x ↦ ?_⟩
    let S : ℕ → Matrix ι ι ℝ := fun M ↦ ∑ n ∈ Finset.range M, ((n.factorial : ℝ)⁻¹) • GPow n
    have hS_nonneg : ∀ M : ℕ, 0 ≤ star x ⬝ᵥ (S M *ᵥ x) := fun M ↦ by
      have hS_psd : (S M).PosSemidef := by
        refine Finset.sum_induction (p := fun A : Matrix ι ι ℝ ↦ A.PosSemidef) _
          (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun n _ ↦ ?_
        exact (hGPow n).smul (by positivity)
      exact hS_psd.dotProduct_mulVec_nonneg x
    have htend_entry : ∀ i k : ι,
        Filter.Tendsto (fun M ↦ S M i k) Filter.atTop (𝓝 (K i k)) := fun i k ↦ by
      have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (G i k) ^ n) (Real.exp (G i k)) := by
        simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, smul_eq_mul] using
          (NormedSpace.expSeries_summable' (𝕂 := ℝ) (G i k)).hasSum
      have hS_apply : ∀ M : ℕ, S M i k =
          ∑ n ∈ Finset.range M, (n.factorial : ℝ)⁻¹ * (G i k) ^ n := fun M ↦ by
        simp [S, GPow, Matrix.sum_apply, smul_eq_mul]
      simp_rw [hS_apply]
      exact hsum.tendsto_sum_nat
    have hsum_tend : ∀ (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ),
        (∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (L i))) →
        Filter.Tendsto (fun M ↦ ∑ i ∈ s, f i M) Filter.atTop (𝓝 (∑ i ∈ s, L i)) := by
      classical
      intro s f L hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have htend : Filter.Tendsto (fun M ↦ star x ⬝ᵥ (S M *ᵥ x)) Filter.atTop
        (𝓝 (star x ⬝ᵥ (K *ᵥ x))) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec]
      refine hsum_tend Finset.univ _ _ fun i _ ↦ tendsto_const_nhds.mul
        (hsum_tend Finset.univ _ _ fun k _ ↦ (htend_entry i k).mul tendsto_const_nhds)
    exact ge_of_tendsto htend (.of_forall hS_nonneg)
  let Dmat : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ Real.exp (-‖φ i‖ ^ 2 / ℓ)
  have hfac : localizationMatrix (fun i k ↦ ‖φ i - φ k‖) ℓ = Dmat * K * Dmatᵀ := by
    ext i k
    rw [localizationMatrix_apply, Matrix.diagonal_transpose, Matrix.mul_assoc,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [K, G, Matrix.of_apply, norm_sub_sq_real]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp; ring
  rw [hfac]
  exact hK_psd.mul_mul_conjTranspose_same Dmat

/-- Positive semidefiniteness of the Gaussian localization matrix for Euclidean points in
$\mathbb{R}$. -/
theorem posSemidef_localizationMatrix_real {ι : Type*} [Finite ι]
    (coord : ι → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (localizationMatrix (fun i k ↦ |coord i - coord k|) ℓ).PosSemidef := by
  simpa [Real.norm_eq_abs] using posSemidef_localizationMatrix_of_norm_sub coord hℓ

/-- Positive semidefiniteness of the Gaussian localization matrix for circle chordal distances on
`AddCircle L`. -/
theorem posSemidef_localizationMatrix_circle {ι : Type*} [Finite ι] (L : ℝ)
    (nodes : ι → AddCircle L) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (localizationMatrix (fun i k ↦ circleChordDist L (nodes i) (nodes k)) ℓ).PosSemidef :=
  posSemidef_localizationMatrix_of_norm_sub (fun i ↦ circleEmbed L (nodes i)) hℓ

/-- Strict positive definiteness of the circle-localized EnKF forecast covariance matrix for all
$N \ge 2$, $\ell > 0$, and $\Sigma \succ 0$ (discharging `hL : L.PosSemidef`). -/
theorem posDef_enkfLocalizedForecastCov_circle {N : ℕ} {ι : Type*} [Finite ι]
    (hN : 2 ≤ N) (Lcirc : ℝ) (nodes : ι → AddCircle Lcirc) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {SigmaCov : Matrix ι ι ℝ} (hSigma : SigmaCov.PosDef) (E_hat : Fin N → ι → ℝ) :
    (enkfLocalizedForecastCov
      (localizationMatrix (fun i k ↦ circleChordDist Lcirc (nodes i) (nodes k)) ℓ)
      SigmaCov E_hat).PosDef := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  exact posDef_enkfLocalizedForecastCov hN (posSemidef_localizationMatrix_circle Lcirc nodes hℓ)
    hSigma E_hat

/-- **Rank-deficiency cure via Ledoit–Wolf shrinkage**: for ALL ensemble sizes $N$ (in particular
$N \ge 1$, even when $N = 5 < 40$ or $N = 20 < 256$) and $\gamma \in (0, 1]$,
`(1 - γ) centeredEnsembleCov E + γ I` is strictly positive definite. -/
theorem posDef_ledoitWolfShrinkage_centeredEnsembleCov {N : ℕ} {ι : Type*} [Finite ι]
    [DecidableEq ι] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (E : Fin N → ι → ℝ) :
    (ledoitWolfShrinkage γ (ProbabilityTheory.centeredEnsembleCov E)).PosDef :=
  posDef_ledoitWolfShrinkage hγ0 hγ1 (ProbabilityTheory.posSemidef_centeredEnsembleCov E)

/-- **Rank deficiency of `centeredEnsembleCov`**: for any ensemble of size $N \ge 2$ with
$N \le \mathrm{card}(\iota)$ (in particular $N < d$), `centeredEnsembleCov E` fails to be
positive definite. -/
theorem not_posDef_centeredEnsembleCov_of_le_card {ι : Type*} [Fintype ι] {N : ℕ}
    (hN : 2 ≤ N) (hND : N ≤ Fintype.card ι) (E : Fin N → ι → ℝ) :
    ¬ (ProbabilityTheory.centeredEnsembleCov E).PosDef := by
  intro hPos
  have h1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hscale : (0 : ℝ) < (N : ℝ) / ((N : ℝ) - 1) := div_pos (by linarith) (sub_pos.mpr h1)
  have hPos' : (ProbabilityTheory.ensembleCovarianceMatrix E).PosDef := by
    rw [ProbabilityTheory.ensembleCovarianceMatrix_eq_div_mul_centeredEnsembleCov hN E]
    exact hPos.smul hscale
  exact not_posDef_ensembleCovarianceMatrix_of_le_card hN hND E hPos'

/-- Regularized Gaussian projection $\mathcal{D}_\gamma(E) = \mathcal{N}(\bar{E},
(1 - \gamma)\mathrm{Cov}(E) + \gamma I)$ for Section 3.5 (with $\gamma = 1/10$). -/
noncomputable def regularizedGaussianProjection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (γ : ℝ) (E : Fin N → EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (∫ x, x ∂(empiricalMeasure E))
    (ledoitWolfShrinkage γ (TauCeti.covMatrix (empiricalMeasure E)))

/-- Regularized sample-based single-step variational objective from Section 3.5 using Ledoit–Wolf
shrinkage parameter $\gamma$ ($\gamma = 1/10$ in `ex_article.tex:525, 566`). -/
noncomputable def regularizedSampleOfflineStepObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (γ : ℝ) (L : EuclideanSpace ℝ ι → ℝ)
    (E_ana E_fore : Fin N → EuclideanSpace ℝ ι) : ℝ :=
  (InformationTheory.klDiv (regularizedGaussianProjection γ E_ana)
      (regularizedGaussianProjection γ E_fore)).toReal -
    ∫ x, Real.log (L x) ∂(empiricalMeasure E_ana)

/-- Permutation invariance of `regularizedSampleOfflineStepObj` under ensemble reordering. -/
theorem regularizedSampleOfflineStepObj_comp_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (γ : ℝ) (L : EuclideanSpace ℝ ι → ℝ)
    (E_ana E_fore : Fin N → EuclideanSpace ℝ ι) (σ₁ σ₂ : Equiv.Perm (Fin N)) :
    regularizedSampleOfflineStepObj γ L (E_ana ∘ σ₁) (E_fore ∘ σ₂) =
      regularizedSampleOfflineStepObj γ L E_ana E_fore := by
  simp only [regularizedSampleOfflineStepObj, regularizedGaussianProjection,
    empiricalMeasure_comp_perm]

/-- Closed-form evaluation of `regularizedSampleOfflineStepObj` for ALL $N \ge 1$ and
$\gamma \in (0, 1]$ (including $N < d$). -/
theorem regularizedSampleOfflineStepObj_eq_gaussianKLDiv_sub_mean_log {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N : ℕ} (hN : 0 < N) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {L : EuclideanSpace ℝ ι → ℝ} (hL : Measurable L)
    (E_ana E_fore : Fin N → EuclideanSpace ℝ ι) :
    regularizedSampleOfflineStepObj γ L E_ana E_fore =
      gaussianKLDiv (∫ x, x ∂(empiricalMeasure E_ana))
          (ledoitWolfShrinkage γ (TauCeti.covMatrix (empiricalMeasure E_ana)))
          (∫ x, x ∂(empiricalMeasure E_fore))
          (ledoitWolfShrinkage γ (TauCeti.covMatrix (empiricalMeasure E_fore))) -
        (N : ℝ)⁻¹ * ∑ n : Fin N, Real.log (L (E_ana n)) := by
  have _ : IsProbabilityMeasure (empiricalMeasure E_ana) :=
    isProbabilityMeasure_empiricalMeasure hN E_ana
  have hS_ana : (ledoitWolfShrinkage γ (TauCeti.covMatrix (empiricalMeasure E_ana))).PosDef := by
    rw [covMatrix_empiricalMeasure_eq_centeredEnsembleCov]
    exact posDef_ledoitWolfShrinkage_centeredEnsembleCov hγ0 hγ1 _
  have hS_fore : (ledoitWolfShrinkage γ (TauCeti.covMatrix (empiricalMeasure E_fore))).PosDef := by
    rw [covMatrix_empiricalMeasure_eq_centeredEnsembleCov]
    exact posDef_ledoitWolfShrinkage_centeredEnsembleCov hγ0 hγ1 _
  rw [regularizedSampleOfflineStepObj, regularizedGaussianProjection, regularizedGaussianProjection,
    toReal_klDiv_multivariateGaussian_eq_gaussianKLDiv _ hS_ana _ hS_fore,
    integral_empiricalMeasure E_ana (f := fun x ↦ Real.log (L x))
      (Real.measurable_log.comp hL).stronglyMeasurable]

end LocalizationPSDAndRegularizedObjective

/-! ### 6. Non-Degenerate 2D Witnesses and Universal 3DVar Refutations -/
section WitnessesAndRefutations

/-- **Non-degenerate 2D linear 3DVar joint-hypothesis witness**: on
`((Fin 2 ⊕ Fin 4 × ℕ) → Fin 2 → ℝ)` with the infinite product standard Gaussian measure
$\bigotimes \mathcal{N}(0, 1)^{\otimes 2}$, a non-diagonal $2 \times 2$ system $(A, H, K)$ with
nonzero initial mean $m_0$ satisfies ALL hypotheses of `vecMean_linear3DVarSeq_const`,
`vecCov_linear3DVarSeq_const`, `unbiased_mean_linear3DVar`,
`vecCov_estimationErrorSeq_eq_fixedGainCovSeq`, `vecMean_perturbedErrorSeq_eq_zero`, and
`vecCov_perturbedErrorSeq_eq_two_smul_fixedGainCovSeq`. -/
theorem exists_linear3DVar_witness_fin_two :
    ∃ (P : Measure ((Fin 2 ⊕ Fin 4 × ℕ) → (Fin 2 → ℝ))) (_ : IsProbabilityMeasure P)
      (A H Q Γ K C₀ : Matrix (Fin 2) (Fin 2) ℝ) (m₀ : Fin 2 → ℝ) (y : ℕ → Fin 2 → ℝ)
      (v₀ v₀Dag : ((Fin 2 ⊕ Fin 4 × ℕ) → (Fin 2 → ℝ)) → Fin 2 → ℝ)
      (ξ ξDag η ηDag : ℕ → ((Fin 2 ⊕ Fin 4 × ℕ) → (Fin 2 → ℝ)) → Fin 2 → ℝ),
      A 0 1 ≠ 0 ∧ H 0 1 ≠ 0 ∧ K 1 0 ≠ 0 ∧ m₀ ≠ 0 ∧ Q.PosDef ∧ Γ.PosDef ∧ C₀.PosDef ∧
      (∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P) ∧ (∀ i, MemLp (fun ω ↦ v₀Dag ω i) 2 P) ∧
      (∀ k i, MemLp (fun ω ↦ ξ k ω i) 2 P) ∧ (∀ k i, MemLp (fun ω ↦ ξDag k ω i) 2 P) ∧
      (∀ k l, MemLp (fun ω ↦ η k ω l) 2 P) ∧ (∀ k l, MemLp (fun ω ↦ ηDag k ω l) 2 P) ∧
      vecMean P v₀ = m₀ ∧ vecMean P v₀Dag = m₀ ∧ (∀ k, vecMean P (ξ k) = 0) ∧
      (∀ k, vecMean P (ξDag k) = 0) ∧ (∀ k, vecMean P (η k) = 0) ∧
      (∀ k, vecMean P (ηDag k) = 0) ∧ vecCov P v₀ = C₀ ∧ vecCov P v₀Dag = C₀ ∧
      (∀ k, vecCov P (ξ k) = Q) ∧ (∀ k, vecCov P (ξDag k) = Q) ∧ (∀ k, vecCov P (η k) = Γ) ∧
      (∀ k, vecCov P (ηDag k) = Γ) ∧ IsVecUncorrelated P v₀Dag v₀ ∧
      (∀ k, IsVecUncorrelated P v₀ (ξ k)) ∧ (∀ k, IsVecUncorrelated P v₀ (ξDag k)) ∧
      (∀ k, IsVecUncorrelated P v₀ (η k)) ∧ (∀ k, IsVecUncorrelated P v₀ (ηDag k)) ∧
      (∀ k, IsVecUncorrelated P v₀Dag (ξ k)) ∧ (∀ k, IsVecUncorrelated P v₀Dag (ξDag k)) ∧
      (∀ k, IsVecUncorrelated P v₀Dag (η k)) ∧ (∀ k, IsVecUncorrelated P v₀Dag (ηDag k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (ξ j) (ξ k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (ξDag j) (ξDag k)) ∧
      (∀ j k, IsVecUncorrelated P (ξDag j) (ξ k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (η j) (η k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (ηDag j) (ηDag k)) ∧
      (∀ j k, IsVecUncorrelated P (ηDag j) (η k)) ∧
      (∀ j k, IsVecUncorrelated P (ξ j) (η k)) ∧ (∀ j k, IsVecUncorrelated P (ξ j) (ηDag k)) ∧
      (∀ j k, IsVecUncorrelated P (ξDag j) (η k)) ∧
      (∀ j k, IsVecUncorrelated P (ξDag j) (ηDag k)) ∧
      (∀ j, vecMean P (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) =
        fixedGainMeanSeq A H K m₀ y j) ∧
      (∀ j, vecCov P (linear3DVarSeq A H K v₀ (fun k _ ↦ y k) ξ η j) =
        fixedGainCovSeq A H Q Γ K C₀ j) ∧
      (∀ j, vecCov P (estimationErrorSeq A H K m₀ v₀Dag ξDag ηDag j) =
        fixedGainCovSeq A H Q Γ K C₀ j) ∧
      (∀ j, vecMean P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) = 0) ∧
      (∀ j, vecCov P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) =
        (2 : ℝ) • fixedGainCovSeq A H Q Γ K C₀ j) := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let P : Measure ((Fin 2 ⊕ Fin 4 × ℕ) → (Fin 2 → ℝ)) := Measure.infinitePi fun _ ↦ μ
  have hP : IsProbabilityMeasure P := inferInstance
  let m₀ : Fin 2 → ℝ := ![1, -1]
  let v₀Dag : ((Fin 2 ⊕ Fin 4 × ℕ) → (Fin 2 → ℝ)) → Fin 2 → ℝ := fun ω ↦ m₀ + ω (Sum.inl 0)
  let v₀ : ((Fin 2 ⊕ Fin 4 × ℕ) → (Fin 2 → ℝ)) → Fin 2 → ℝ := fun ω ↦ m₀ + ω (Sum.inl 1)
  let ξDag : ℕ → ((Fin 2 ⊕ Fin 4 × ℕ) → (Fin 2 → ℝ)) → Fin 2 → ℝ := fun k ω ↦ ω (Sum.inr (0, k))
  let ξ : ℕ → ((Fin 2 ⊕ Fin 4 × ℕ) → (Fin 2 → ℝ)) → Fin 2 → ℝ := fun k ω ↦ ω (Sum.inr (1, k))
  let ηDag : ℕ → ((Fin 2 ⊕ Fin 4 × ℕ) → (Fin 2 → ℝ)) → Fin 2 → ℝ := fun k ω ↦ ω (Sum.inr (2, k))
  let η : ℕ → ((Fin 2 ⊕ Fin 4 × ℕ) → (Fin 2 → ℝ)) → Fin 2 → ℝ := fun k ω ↦ ω (Sum.inr (3, k))
  have hBlockLaw : ∀ idx, HasLaw (fun ω ↦ ω idx) μ P := fun idx ↦
    ⟨(measurable_pi_apply idx).aemeasurable, Measure.infinitePi_map_eval (fun _ ↦ μ) idx⟩
  have hCoordLaw : ∀ idx (i : Fin 2), HasLaw (fun ω ↦ ω idx i) (gaussianReal 0 1) P :=
    fun idx i ↦ (measurePreserving_eval (μ := fun _ : Fin 2 ↦ gaussianReal 0 1) i).hasLaw.comp
      (hBlockLaw idx)
  have hMemId : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  have hMem : ∀ idx (i : Fin 2), MemLp (fun ω ↦ ω idx i) 2 P := fun idx i ↦
    (hCoordLaw idx i).memLp hMemId
  have hMean0 : ∀ idx, vecMean P (fun ω ↦ ω idx) = 0 := fun idx ↦ by
    ext i; rw [vecMean_apply, (hCoordLaw idx i).integral_eq, integral_id_gaussianReal]; rfl
  have hCoordIndep : ∀ idx, iIndepFun (fun i ω ↦ ω idx i) P := fun idx ↦ by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hpi := (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (iIndepFun_pi (μ := fun _ : Fin 2 ↦ gaussianReal 0 1)
        (X := fun (_ : Fin 2) (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id))) S hsets
    have hm : Measurable (fun ω : (Fin 2 ⊕ Fin 4 × ℕ) → Fin 2 → ℝ ↦ ω idx) :=
      measurable_pi_apply idx
    have hmap : Measure.map (fun ω ↦ ω idx) P =
        Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := (hBlockLaw idx).map_eq
    rw [← hmap] at hpi
    have hs : MeasurableSet (⋂ i ∈ S, (fun x : Fin 2 → ℝ ↦ x i) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦ measurable_pi_apply i (hsets i hi)
    have hLHS : Measure.map (fun ω ↦ ω idx) P (⋂ i ∈ S, (fun x : Fin 2 → ℝ ↦ x i) ⁻¹' sets i) =
        P (⋂ i ∈ S, (fun ω ↦ ω idx i) ⁻¹' sets i) := by
      rw [Measure.map_apply hm hs]
      simp only [Set.preimage_iInter₂, Set.preimage_preimage]
    have hRHS : (∏ i ∈ S, Measure.map (fun ω ↦ ω idx) P ((fun x : Fin 2 → ℝ ↦ x i) ⁻¹' sets i)) =
        ∏ i ∈ S, P ((fun ω ↦ ω idx i) ⁻¹' sets i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Measure.map_apply hm (measurable_pi_apply i (hsets i hi)), Set.preimage_preimage]
    exact hLHS.symm.trans (hpi.trans hRHS)
  have hCov1 : ∀ idx, vecCov P (fun ω ↦ ω idx) = 1 := fun idx ↦ by
    ext i j
    rw [vecCov_apply]
    by_cases hij : i = j
    · subst hij
      rw [covariance_self (hCoordLaw idx i).aemeasurable, (hCoordLaw idx i).variance_eq,
        variance_id_gaussianReal]
      simp
    · rw [((hCoordIndep idx).indepFun hij).covariance_eq_zero (hMem idx i) (hMem idx j)]
      simp [Matrix.one_apply_ne hij]
  have hBlockIndep : iIndepFun (fun idx ω ↦ ω idx) P :=
    iIndepFun_infinitePi (X := fun _ (x : Fin 2 → ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hUncorr : ∀ {idx₁ idx₂}, idx₁ ≠ idx₂ →
      IsVecUncorrelated P (fun ω ↦ ω idx₁) (fun ω ↦ ω idx₂) := fun hne ↦
    (hBlockIndep.indepFun hne).isVecUncorrelated (hMem _) (hMem _)
  have hv₀Mem : ∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P := fun i ↦ (memLp_const _).add (hMem _ i)
  have hv₀DagMem : ∀ i, MemLp (fun ω ↦ v₀Dag ω i) 2 P := fun i ↦ (memLp_const _).add (hMem _ i)
  have hvMean : ∀ k : Fin 2, vecMean P (fun ω ↦ m₀ + ω (Sum.inl k)) = m₀ := fun k ↦ by
    ext i; simp only [vecMean_apply, Pi.add_apply]
    rw [integral_add (integrable_const _) ((hMem (Sum.inl k) i).integrable one_le_two),
      integral_const, probReal_univ, one_smul]
    have h0 := congrFun (hMean0 (Sum.inl k)) i
    simp only [vecMean_apply, Pi.zero_apply] at h0; rw [h0, add_zero]
  have hvCov : ∀ k : Fin 2, vecCov P (fun ω ↦ m₀ + ω (Sum.inl k)) = 1 := fun k ↦ by
    have hc : (fun ω : (Fin 2 ⊕ Fin 4 × ℕ) → Fin 2 → ℝ ↦ m₀ + ω (Sum.inl k)) =
        fun ω ↦ ω (Sum.inl k) + m₀ := by ext ω i; simp [add_comm]
    rw [hc, vecCov_add_const (fun j ↦ (hMem _ j).integrable one_le_two) m₀, hCov1]
  have hv₀Mean : vecMean P v₀ = m₀ := hvMean 1
  have hv₀DagMean : vecMean P v₀Dag = m₀ := hvMean 0
  have hv₀Cov : vecCov P v₀ = 1 := hvCov 1
  have hv₀DagCov : vecCov P v₀Dag = 1 := hvCov 0
  have hv₀Uncorr : ∀ {idx}, idx ≠ Sum.inl 1 → IsVecUncorrelated P v₀ (fun ω ↦ ω idx) :=
    fun hne ↦ isVecUncorrelated_add_left (fun _ ↦ memLp_const _) (hMem _) (hMem _)
      (isVecUncorrelated_const_left m₀ _) (hUncorr hne.symm)
  have hv₀DagUncorr : ∀ {idx}, idx ≠ Sum.inl 0 → IsVecUncorrelated P v₀Dag (fun ω ↦ ω idx) :=
    fun hne ↦ isVecUncorrelated_add_left (fun _ ↦ memLp_const _) (hMem _) (hMem _)
      (isVecUncorrelated_const_left m₀ _) (hUncorr hne.symm)
  have hv₀Dag_v₀ : IsVecUncorrelated P v₀Dag v₀ :=
    isVecUncorrelated_add_right hv₀DagMem (fun _ ↦ memLp_const _) (hMem _)
      (isVecUncorrelated_const_right v₀Dag m₀) (hv₀DagUncorr (by simp))
  have hInt : ∀ idx i, Integrable (fun ω ↦ ω idx i) P :=
    fun idx i ↦ (hMem idx i).integrable one_le_two
  let hM (p : Fin 4) := fun k ↦ hMem (Sum.inr (p, k))
  let hI (p : Fin 4) := fun k ↦ hInt (Sum.inr (p, k))
  let hZ (p : Fin 4) := fun k ↦ hMean0 (Sum.inr (p, k))
  let hC (p : Fin 4) := fun k ↦ hCov1 (Sum.inr (p, k))
  let hU (p : Fin 4) (k : ℕ) := hv₀Uncorr (idx := Sum.inr (p, k)) (by simp)
  let hUD (p : Fin 4) (k : ℕ) := hv₀DagUncorr (idx := Sum.inr (p, k)) (by simp)
  let hUS (p : Fin 4) (j k : ℕ) (h : j ≠ k) :=
    hUncorr (idx₁ := Sum.inr (p, j)) (idx₂ := Sum.inr (p, k)) (by simp [h])
  let hUC (p q : Fin 4) (hpq : p ≠ q) (j k : ℕ) :=
    hUncorr (idx₁ := Sum.inr (p, j)) (idx₂ := Sum.inr (q, k)) (by simp [hpq])
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 4; 0, 1 / 2]
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 0, 1]
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 1 / 4, 1 / 2]
  let y : ℕ → Fin 2 → ℝ := fun _ ↦ 0
  refine ⟨P, hP, A, H, 1, 1, K, 1, m₀, y, v₀, v₀Dag, ξ, ξDag, η, ηDag,
    by norm_num [A], by norm_num [H], by norm_num [K], fun h ↦ by simpa [m₀] using congrFun h 0,
    Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, hv₀Mem, hv₀DagMem, hM 1, hM 0,
    hM 3, hM 2, hv₀Mean, hv₀DagMean, hZ 1, hZ 0, hZ 3, hZ 2, hv₀Cov, hv₀DagCov, hC 1, hC 0,
    hC 3, hC 2, hv₀Dag_v₀, hU 1, hU 0, hU 3, hU 2, hUD 1, hUD 0, hUD 3, hUD 2, hUS 1, hUS 0,
    hUC 0 1 (by decide), hUS 3, hUS 2, hUC 2 3 (by decide), hUC 1 3 (by decide),
    hUC 1 2 (by decide), hUC 0 3 (by decide), hUC 0 2 (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · exact vecMean_linear3DVarSeq_const A H K m₀ y (fun i ↦ (hv₀Mem i).integrable one_le_two)
      (hI 1) (hI 3) hv₀Mean (hZ 1) (hZ 3)
  · exact vecCov_linear3DVarSeq_const A H 1 1 K 1 y hv₀Mem (hM 1) (hM 3) hv₀Cov (hC 1) (hC 3)
      (hU 1) (hU 3) (hUS 1) (hUS 3) (hUC 1 3 (by decide))
  · exact vecCov_estimationErrorSeq_eq_fixedGainCovSeq A H 1 1 K m₀ 1 hv₀DagMem (hM 0) (hM 2)
      hv₀DagCov (hC 0) (hC 2) (hUD 0) (hUD 2) (hUS 0) (hUS 2) (hUC 0 2 (by decide))
  · exact vecMean_perturbedErrorSeq_eq_zero A H K (fun i ↦ (hv₀Mem i).integrable one_le_two)
      (fun i ↦ (hv₀DagMem i).integrable one_le_two) (hI 1) (hI 0) (hI 3) (hI 2)
      (hv₀Mean.trans hv₀DagMean.symm) (hZ 1) (hZ 0) (hZ 3) (hZ 2)
  · exact vecCov_perturbedErrorSeq_eq_two_smul_fixedGainCovSeq A H 1 1 K 1 hv₀Mem hv₀DagMem
      (hM 1) (hM 0) (hM 3) (hM 2) hv₀Cov hv₀DagCov (hC 1) (hC 0) (hC 3) (hC 2) hv₀Dag_v₀
      (hU 1) (hU 0) (hU 3) (hU 2) (hUD 1) (hUD 0) (hUD 3) (hUD 2) (hUS 1) (hUS 0)
      (hUC 0 1 (by decide)) (hUS 3) (hUS 2) (hUC 2 3 (by decide)) (hUC 1 3 (by decide))
      (hUC 1 2 (by decide)) (hUC 0 3 (by decide)) (hUC 0 2 (by decide))

/-- **Non-degenerate 2D EnKF joint-hypothesis witness**: a 3-member ensemble in `Fin 2 → ℝ` with
non-diagonal `PosDef` sample covariance, `PosDef` localization matrix, and $\lambda = 6/5 > 1$,
satisfying ALL hypotheses of `posDef_enkfLocalizedForecastCov` and
`ensembleCovarianceMatrix_enkfAnalysisEnsemble_eq_kalmanMeasUpdateCov`. -/
theorem exists_enkfStep_witness_fin_two :
    ∃ (E : Fin 3 → Fin 2 → ℝ) (L SigmaCov Γ : Matrix (Fin 2) (Fin 2) ℝ)
      (H : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (m_ana : Fin 2 → ℝ),
      1 < lam ∧
      (ProbabilityTheory.ensembleCovarianceMatrix E) 0 1 ≠ 0 ∧
      (ProbabilityTheory.ensembleCovarianceMatrix E).PosDef ∧
      L.PosDef ∧ SigmaCov.PosDef ∧ Γ.PosDef ∧
      (enkfLocalizedForecastCov L SigmaCov E).PosDef ∧
      ProbabilityTheory.ensembleCovarianceMatrix
          (enkfAnalysisEnsemble 1 m_ana
            (enkfSqrtFactor H Γ (ProbabilityTheory.ensembleCovarianceMatrix E)) E) =
        ProbabilityTheory.kalmanMeasUpdateCov H Γ
          (ProbabilityTheory.ensembleCovarianceMatrix E) := by
  let E : Fin 3 → Fin 2 → ℝ := ![![1, 1], ![-1, 0], ![0, -1]]
  let L : Matrix (Fin 2) (Fin 2) ℝ := localizationMatrix (fun i k : Fin 2 ↦ |(i : ℝ) - (k : ℝ)|) 1
  let SigmaCov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • 1
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hcov : ProbabilityTheory.ensembleCovarianceMatrix E = !![1, 1 / 2; 1 / 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ProbabilityTheory.ensembleCovarianceMatrix_apply,
        ProbabilityTheory.ensembleMean_apply, Fin.sum_univ_three, E] <;>
      norm_num
  have hcov_pd : (ProbabilityTheory.ensembleCovarianceMatrix E).PosDef := by
    rw [hcov]
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ (!![1, 1 / 2; 1 / 2, 1] *ᵥ x) =
        (x 0 + x 1 / 2) ^ 2 + (3 / 4) * (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      simp [hx1, sq_pos_of_ne_zero hx0]
    · have h34 : 0 < (3 / 4 : ℝ) * (x 1) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hx1)
      linarith [sq_nonneg (x 0 + x 1 / 2)]
  have hL_pd : L.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨(posSemidef_localizationMatrix_real (fun i : Fin 2 ↦ (i : ℝ)) zero_lt_one).isHermitian,
        fun x hx ↦ ?_⟩
    have he0 : L 0 0 = 1 := by simp [L]
    have he1 : L 1 1 = 1 := by simp [L]
    have he01 : L 0 1 = Real.exp (-1) := by simp [L]
    have he10 : L 1 0 = Real.exp (-1) := by simp [L]
    have hquad : star x ⬝ᵥ (L *ᵥ x) =
        (x 0 + Real.exp (-1) * x 1) ^ 2 + (1 - Real.exp (-1) ^ 2) * (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, he0, he1, he01, he10]; ring
    have hexp_lt : Real.exp (-1) ^ 2 < 1 := by
      have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith [Real.exp_pos (-1)]
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      simp [hx1, sq_pos_of_ne_zero hx0]
    · have h2 : 0 < (1 - Real.exp (-1) ^ 2) * (x 1) ^ 2 :=
        mul_pos (sub_pos.mpr hexp_lt) (sq_pos_of_ne_zero hx1)
      linarith [sq_nonneg (x 0 + Real.exp (-1) * x 1)]
  have hSigma_pd : SigmaCov.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 10)
  refine ⟨E, L, SigmaCov, Γ, 1, 6 / 5, 0, by norm_num, by rw [hcov]; norm_num, hcov_pd, hL_pd,
    hSigma_pd, Matrix.PosDef.one,
    posDef_enkfLocalizedForecastCov (by omega) hL_pd.posSemidef hSigma_pd E,
    ensembleCovarianceMatrix_enkfAnalysisEnsemble_eq_kalmanMeasUpdateCov
      (by omega) 0 1 E hcov_pd Matrix.PosDef.one⟩

/-- **Universal refutation of the Appendix A.1 observation covariance claim**
(`ex_article.tex:605`): for independent $v^\dagger, \eta^\dagger$,
$\mathrm{Cov}(y^\dagger - H\mathbb{E}[v^\dagger])$ need not equal
$\Gamma = \mathrm{Cov}(\eta^\dagger)$. -/
theorem not_forall_obs_unconditional_cov_eq_gamma :
    ¬ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ι κ : Type) [Fintype ι] [Fintype κ]
      (H : Matrix κ ι ℝ) (vDag : Ω → ι → ℝ) (ηDag : Ω → κ → ℝ),
      (∀ i, MemLp (fun ω ↦ vDag ω i) 2 P) →
      (∀ k, MemLp (fun ω ↦ ηDag ω k) 2 P) →
      IndepFun vDag ηDag P →
      (vecCov P vDag).PosDef → (vecCov P ηDag).PosDef →
      vecCov P (fun ω ↦ (H *ᵥ vDag ω + ηDag ω) - H *ᵥ vecMean P vDag) = vecCov P ηDag := by
  intro hAll
  obtain ⟨P, hP, H, vDag, ηDag, _, _, hIndep, hv, hη, _, _, _, _, _, hv_pd, hη_pd, _, _, hne⟩ :=
    exists_obs_unconditional_cov_ne_gamma
  exact hne (hAll (ℝ × ℝ) P (Fin 1) (Fin 1) H vDag ηDag hv hη hIndep hv_pd hη_pd)

/-- **Universal refutation of the Appendix A.1 perturbed-error covariance claim**
(`ex_article.tex:616`): for perturbed-observation 3DVar, $\mathrm{Cov}(v^\dagger_j - v_j)$ need
not equal $C_j$. -/
theorem not_forall_perturbedErrorSeq_cov_eq_fixedGainCovSeq :
    ¬ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι]
      (A : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (Q : Matrix ι ι ℝ) (Γ : Matrix κ κ ℝ)
      (K : Matrix ι κ ℝ) (C₀ : Matrix ι ι ℝ)
      (v₀ v₀Dag : Ω → ι → ℝ) (ξ ξDag : ℕ → Ω → ι → ℝ) (η ηDag : ℕ → Ω → κ → ℝ),
      (∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P) → (∀ i, MemLp (fun ω ↦ v₀Dag ω i) 2 P) →
      (∀ k i, MemLp (fun ω ↦ ξ k ω i) 2 P) → (∀ k i, MemLp (fun ω ↦ ξDag k ω i) 2 P) →
      (∀ k l, MemLp (fun ω ↦ η k ω l) 2 P) → (∀ k l, MemLp (fun ω ↦ ηDag k ω l) 2 P) →
      vecCov P v₀ = C₀ → vecCov P v₀Dag = C₀ →
      (∀ k, vecCov P (ξ k) = Q) → (∀ k, vecCov P (ξDag k) = Q) →
      (∀ k, vecCov P (η k) = Γ) → (∀ k, vecCov P (ηDag k) = Γ) →
      C₀.PosDef → Q.PosDef → Γ.PosDef → IsVecUncorrelated P v₀Dag v₀ →
      (∀ k, IsVecUncorrelated P v₀ (ξ k)) → (∀ k, IsVecUncorrelated P v₀ (ξDag k)) →
      (∀ k, IsVecUncorrelated P v₀ (η k)) → (∀ k, IsVecUncorrelated P v₀ (ηDag k)) →
      (∀ k, IsVecUncorrelated P v₀Dag (ξ k)) → (∀ k, IsVecUncorrelated P v₀Dag (ξDag k)) →
      (∀ k, IsVecUncorrelated P v₀Dag (η k)) → (∀ k, IsVecUncorrelated P v₀Dag (ηDag k)) →
      (∀ j k, j ≠ k → IsVecUncorrelated P (ξ j) (ξ k)) →
      (∀ j k, j ≠ k → IsVecUncorrelated P (ξDag j) (ξDag k)) →
      (∀ j k, IsVecUncorrelated P (ξDag j) (ξ k)) →
      (∀ j k, j ≠ k → IsVecUncorrelated P (η j) (η k)) →
      (∀ j k, j ≠ k → IsVecUncorrelated P (ηDag j) (ηDag k)) →
      (∀ j k, IsVecUncorrelated P (ηDag j) (η k)) →
      (∀ j k, IsVecUncorrelated P (ξ j) (η k)) →
      (∀ j k, IsVecUncorrelated P (ξ j) (ηDag k)) →
      (∀ j k, IsVecUncorrelated P (ξDag j) (η k)) →
      (∀ j k, IsVecUncorrelated P (ξDag j) (ηDag k)) →
      ∀ j : ℕ, vecCov P (perturbedErrorSeq A H K v₀ v₀Dag ξ ξDag η ηDag j) =
        fixedGainCovSeq A H Q Γ K C₀ j := by
  intro hAll
  obtain ⟨P, hP, A, H, Q, Γ, K, C₀, v₀, v₀Dag, ξ, ξDag, η, ηDag,
    _, _, _, _, _, _, hv₀, hv₀Dag, hξ, hξDag, hη, hηDag,
    _, _, _, _, _, _, hC₀, hC₀Dag, hQ, hQDag, hΓ, hΓDag,
    hC₀pd, hQpd, hΓpd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, _, _, _, _, _, hne0, _, _⟩ :=
    exists_perturbedErrorSeq_cov_ne_fixedGainCovSeq
  exact hne0 (hAll ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ) P (Fin 1) (Fin 1) A H Q Γ K C₀
    v₀ v₀Dag ξ ξDag η ηDag hv₀ hv₀Dag hξ hξDag hη hηDag hC₀ hC₀Dag hQ hQDag hΓ hΓDag
    hC₀pd hQpd hΓpd h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 0)

/-- **Trajectory-level counterexample to the Appendix A.1 observation covariance claim**
(`ex_article.tex:605`): with independent standard Gaussian initializations and noises
($A = H = Q = \Gamma = C_0 = 1$, $K = 1/2$), $\mathrm{Cov}(v^\dagger_1) = A C_0 A^\top + Q =
2 \succ 0$ and $\mathbb{E}[v_1] = \mathbb{E}[v^\dagger_1]$, yet the unconditional observation
covariance at step $0$ ($y^\dagger_1$) around $H \mathbb{E}[v_1]$ or $H \mathbb{E}[v^\dagger_1]$
equals $H (A C_0 A^\top + Q) H^\top + \Gamma = 3 \neq 1 = \Gamma$. -/
theorem exists_trueObsSeq_unconditional_cov_ne_gamma :
    ∃ (P : Measure ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ)) (_ : IsProbabilityMeasure P)
      (A H Q Γ K C₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (v₀ v₀Dag : ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ) → Fin 1 → ℝ)
      (ξ ξDag η ηDag : ℕ → ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ) → Fin 1 → ℝ),
      A = 1 ∧ H = 1 ∧ Q = 1 ∧ Γ = 1 ∧ C₀ = 1 ∧ Q.PosDef ∧ Γ.PosDef ∧ C₀.PosDef ∧
      (∀ i, MemLp (fun ω ↦ v₀ ω i) 2 P) ∧ (∀ i, MemLp (fun ω ↦ v₀Dag ω i) 2 P) ∧
      (∀ k i, MemLp (fun ω ↦ ξ k ω i) 2 P) ∧ (∀ k i, MemLp (fun ω ↦ ξDag k ω i) 2 P) ∧
      (∀ k l, MemLp (fun ω ↦ η k ω l) 2 P) ∧ (∀ k l, MemLp (fun ω ↦ ηDag k ω l) 2 P) ∧
      vecMean P v₀ = 0 ∧ vecMean P v₀Dag = 0 ∧ (∀ k, vecMean P (ξ k) = 0) ∧
      (∀ k, vecMean P (ξDag k) = 0) ∧ (∀ k, vecMean P (η k) = 0) ∧
      (∀ k, vecMean P (ηDag k) = 0) ∧ vecCov P v₀ = C₀ ∧ vecCov P v₀Dag = C₀ ∧
      (∀ k, vecCov P (ξ k) = Q) ∧ (∀ k, vecCov P (ξDag k) = Q) ∧ (∀ k, vecCov P (η k) = Γ) ∧
      (∀ k, vecCov P (ηDag k) = Γ) ∧ IsVecUncorrelated P v₀Dag v₀ ∧
      (∀ k, IsVecUncorrelated P v₀ (ξ k)) ∧ (∀ k, IsVecUncorrelated P v₀ (η k)) ∧
      (∀ k, IsVecUncorrelated P v₀Dag (ξDag k)) ∧ (∀ k, IsVecUncorrelated P v₀Dag (ηDag k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (ξ j) (ξ k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (ξDag j) (ξDag k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (η j) (η k)) ∧
      (∀ j k, j ≠ k → IsVecUncorrelated P (ηDag j) (ηDag k)) ∧
      (∀ j k, IsVecUncorrelated P (ξ j) (η k)) ∧ (∀ j k, IsVecUncorrelated P (ξDag j) (ηDag k)) ∧
      vecCov P (trueStateSeq A v₀Dag ξDag 1) = A * C₀ * Aᵀ + Q ∧
      (vecCov P (trueStateSeq A v₀Dag ξDag 1)).PosDef ∧
      vecMean P (linear3DVarSeq A H K v₀ (trueObsSeq A H v₀Dag ξDag ηDag) ξ η 1) =
        vecMean P (trueStateSeq A v₀Dag ξDag 1) ∧
      vecCov P (fun ω ↦ trueObsSeq A H v₀Dag ξDag ηDag 0 ω -
          H *ᵥ vecMean P (linear3DVarSeq A H K v₀ (trueObsSeq A H v₀Dag ξDag ηDag) ξ η 1)) =
        H * (A * C₀ * Aᵀ + Q) * Hᵀ + Γ ∧
      vecCov P (fun ω ↦ trueObsSeq A H v₀Dag ξDag ηDag 0 ω -
          H *ᵥ vecMean P (linear3DVarSeq A H K v₀ (trueObsSeq A H v₀Dag ξDag ηDag) ξ η 1)) ≠ Γ ∧
      vecCov P (fun ω ↦ trueObsSeq A H v₀Dag ξDag ηDag 0 ω -
          H *ᵥ vecMean P (linear3DVarSeq A H K v₀ (fun _ _ ↦ 0) ξ η 1)) ≠ Γ ∧
      vecCov P (fun ω ↦ trueObsSeq A H v₀Dag ξDag ηDag 0 ω -
          H *ᵥ vecMean P (trueStateSeq A v₀Dag ξDag 1)) ≠ Γ := by
  let P : Measure ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ) := Measure.infinitePi (fun _ ↦ gaussianReal 0 1)
  let mkV : (Fin 2 ⊕ Fin 4 × ℕ) → ((Fin 2 ⊕ Fin 4 × ℕ) → ℝ) → Fin 1 → ℝ := fun idx ω _ ↦ ω idx
  let v₀Dag := mkV (Sum.inl 0); let v₀ := mkV (Sum.inl 1)
  let ξDag : ℕ → _ → Fin 1 → ℝ := fun k ↦ mkV (Sum.inr (0, k))
  let ξ : ℕ → _ → Fin 1 → ℝ := fun k ↦ mkV (Sum.inr (1, k))
  let ηDag : ℕ → _ → Fin 1 → ℝ := fun k ↦ mkV (Sum.inr (2, k))
  let η : ℕ → _ → Fin 1 → ℝ := fun k ↦ mkV (Sum.inr (3, k))
  have hLaw : ∀ idx, HasLaw (fun ω ↦ mkV idx ω 0) (gaussianReal 0 1) P := fun idx ↦
    ⟨(measurable_pi_apply idx).aemeasurable, Measure.infinitePi_map_eval _ idx⟩
  have hIndep : iIndepFun (fun idx (ω : (Fin 2 ⊕ Fin 4 × ℕ) → ℝ) ↦ ω idx) P :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hMem : ∀ idx i, MemLp (fun ω ↦ mkV idx ω i) 2 P := fun idx i ↦ by
    fin_cases i; exact (hLaw idx).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hInt : ∀ idx i, Integrable (fun ω ↦ mkV idx ω i) P :=
    fun idx i ↦ (hMem idx i).integrable one_le_two
  have hMean : ∀ idx, vecMean P (mkV idx) = 0 := fun idx ↦ by
    ext i; fin_cases i; rw [vecMean_apply, (hLaw idx).integral_eq, integral_id_gaussianReal]; rfl
  have hCov : ∀ idx, vecCov P (mkV idx) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun idx ↦ by
    ext i j; fin_cases i; fin_cases j
    rw [vecCov_apply, covariance_self (measurable_pi_apply idx).aemeasurable,
      (hLaw idx).variance_eq, variance_id_gaussianReal]; simp
  have hUnc : ∀ {a b}, a ≠ b → IsVecUncorrelated P (mkV a) (mkV b) := fun hne ↦
    ((hIndep.indepFun hne).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)).isVecUncorrelated (hMem _) (hMem _)
  let hM (p : Fin 4) (k : ℕ) := hMem (Sum.inr (p, k))
  let hI (p : Fin 4) (k : ℕ) := hInt (Sum.inr (p, k))
  let hZ (p : Fin 4) (k : ℕ) := hMean (Sum.inr (p, k))
  let hC (p : Fin 4) (k : ℕ) := hCov (Sum.inr (p, k))
  let hUS (p : Fin 4) (j k : ℕ) (h : j ≠ k) :=
    hUnc (a := Sum.inr (p, j)) (b := Sum.inr (p, k)) (by simp [h])
  let hUC (p q : Fin 4) (hpq : p ≠ q) (j k : ℕ) :=
    hUnc (a := Sum.inr (p, j)) (b := Sum.inr (q, k)) (by simp [hpq])
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let H : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1; let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1; let C₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hv1_pt : trueStateSeq A v₀Dag ξDag 1 = fun ω ↦ A *ᵥ v₀Dag ω + ξDag 0 ω := by
    ext ω i; rw [trueStateSeq_succ, trueStateSeq_zero]
  have hv1_cov : vecCov P (trueStateSeq A v₀Dag ξDag 1) = A * C₀ * Aᵀ + Q := by
    rw [hv1_pt, vecCov_add_of_isVecUncorrelated (memLp_mulVec A (hMem (Sum.inl 0))) (hM 0 0)
        (isVecUncorrelated_mulVec_left (hMem (Sum.inl 0)) (hM 0 0) (hUnc (by simp)) A),
      vecCov_mulVec A (hMem (Sum.inl 0)), hCov (Sum.inl 0), hC 0 0]
  have hv1_pd : (vecCov P (trueStateSeq A v₀Dag ξDag 1)).PosDef := by
    rw [hv1_cov, show A * C₀ * Aᵀ + Q = (2 : ℝ) • 1 by simp [A, C₀, Q, two_smul]]
    exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hv1_unc : IsVecUncorrelated P (trueStateSeq A v₀Dag ξDag 1) (ηDag 0) := by
    rw [hv1_pt]; exact isVecUncorrelated_add_left (memLp_mulVec A (hMem (Sum.inl 0)))
      (hM 0 0) (hM 2 0) (isVecUncorrelated_mulVec_left (hMem (Sum.inl 0)) (hM 2 0)
      (hUnc (by simp)) A) (hUC 0 2 (by decide) 0 0)
  have hy0_int : ∀ k, Integrable (fun ω ↦ trueObsSeq A H v₀Dag ξDag ηDag 0 ω k) P :=
    integrable_trueObsSeq A H (hInt (Sum.inl 0)) (hI 0) (hI 2) 0
  have hCov_c : ∀ c : Fin 1 → ℝ, vecCov P (fun ω ↦ trueObsSeq A H v₀Dag ξDag ηDag 0 ω - c) =
      H * (A * C₀ * Aᵀ + Q) * Hᵀ + Γ := fun c ↦ by
    rw [vecCov_sub_const hy0_int c,
      ← vecCov_sub_const hy0_int (H *ᵥ vecMean P (trueStateSeq A v₀Dag ξDag 1)),
      funext (trueObsSeq_apply A H v₀Dag ξDag ηDag 0), obs_unconditional_cov_eq_add_state_cov H
      (memLp_trueStateSeq A (hMem (Sum.inl 0)) (hM 0) 1) (hM 2 0) hv1_unc, hv1_cov, hC 2 0]
  have hNe_c : ∀ c : Fin 1 → ℝ, vecCov P (fun ω ↦ trueObsSeq A H v₀Dag ξDag ηDag 0 ω - c) ≠ Γ :=
    fun c hEq ↦ by
      rw [hCov_c c] at hEq; have h00 := congr_fun (congr_fun hEq 0) 0
      simp only [A, H, Q, Γ, C₀, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
        Matrix.add_apply, Matrix.one_apply_eq] at h00; norm_num at h00
  have hUnb1 : vecMean P (linear3DVarSeq A H K v₀ (trueObsSeq A H v₀Dag ξDag ηDag) ξ η 1) =
      vecMean P (trueStateSeq A v₀Dag ξDag 1) :=
    (unbiased_mean_linear3DVar A H K (hInt (Sum.inl 1)) (hInt (Sum.inl 0)) (hI 1) (hI 0)
      (hI 3) (hI 2) ((hMean (Sum.inl 1)).trans (hMean (Sum.inl 0)).symm)
      (hZ 1) (hZ 0) (hZ 3) (hZ 2) 1).1
  exact ⟨P, inferInstance, A, H, Q, Γ, K, C₀, v₀, v₀Dag, ξ, ξDag, η, ηDag, rfl, rfl, rfl, rfl,
    rfl, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one, hMem _, hMem _, hM 1, hM 0,
    hM 3, hM 2, hMean _, hMean _, hZ 1, hZ 0, hZ 3, hZ 2, hCov _, hCov _, hC 1, hC 0, hC 3, hC 2,
    hUnc (by simp), fun _ ↦ hUnc (by simp), fun _ ↦ hUnc (by simp), fun _ ↦ hUnc (by simp),
    fun _ ↦ hUnc (by simp), hUS 1, hUS 0, hUS 3, hUS 2, hUC 1 3 (by decide),
    hUC 0 2 (by decide), hv1_cov, hv1_pd, hUnb1, hCov_c _, hNe_c _, hNe_c _, hNe_c _⟩

end WitnessesAndRefutations

end Papers.arxiv_2406_18066
