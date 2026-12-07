module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhong Mou, Yeyu Zhang, Xuewen Zhu, Qiao
   Zhuang, "PAS-Net: Physics-informed Adaptive Scale Deep Operator Network", arXiv:2511.14925
   (v1), https://arxiv.org/abs/2511.14925. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14925.NTKConvergence
public import PaperLib.Statistics.GaussianProcess.SquaredExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-Vacuity Witnesses and Spectral Counterexamples

This module provides:

1. **Joint intended-domain non-vacuity witness
   (`witnessParamPasNet`, `exists_nontrivial_pasNet_strict_ntk_improvement`)**:
   an explicit parameterized non-degenerate 1D PAS-Net family
   `witnessParamPasNet θ_x θ_xi : DeepONet 2 (1 + 1 * 1) 1 2` (`branchInDim = 2`,
   `trunkInDim = 1 + 1 * 1`, `outDim = 1`, `latentPerCoord = 2`, positive layer widths and hidden
   depth `≥ 1`) with adaptive scale parameters $x_c = 1$, $\epsilon = 1/100$, $\gamma = -1$.
   Evaluated at $(\theta_x, \theta_\xi) = (0, 1/100)$ and distinct points $x_1 = 1$, $x_2 = 0$,
   the **same** network realization produces spatially nonconstant `Real.tanh`-activated
   predictions and its genuine parameter-block Jacobians
   $G_x = \partial_{\theta_x}\mathrm{PAS\text{-}Net}$ and
   $G_\xi = \partial_{\theta_\xi}\mathrm{PAS\text{-}Net}$ (`paramJacobianMatrix`) satisfy
   $\dim \ker(G_x^\top) = 1$, $\mathrm{range}(G_\xi) \not\subseteq \mathrm{range}(G_x)$,
   $\lambda_{\min}(K) = 0 < \lambda_{\min}(K_\varepsilon)$, and strictly faster exponential NTK
   error decay.
2. **Counterexample to Proposition 3's strict-inequality sufficiency
   (`prop3_strict_inequality_counterexample`)**: explicit $3 \times 1$ Jacobians
   $G_x = (1, 0, 0)^\top$ and $G_\xi = (0, 1, 0)^\top$ satisfying $K = G_x G_x^\top \succeq 0$
   and $\mathrm{range}(G_\xi) \not\subseteq \mathrm{range}(G_x)$, yet
   $\lambda_{\min}(K_\varepsilon) = 0 = \lambda_{\min}(K)$ because
   $\ker(G_x^\top) \cap \ker(G_\xi^\top) = \mathrm{span}\{(0, 0, 1)^\top\} \neq \{0\}$.
3. **Continuous Lebesgue counterexample to Proposition 2
   (`prop2_gaussian_kernel_integral_collapse`)**:
   the Gaussian kernel $K(z, z') = \exp(-\|z - z'\|^2)$ on $\mathbb{R}^m$ is $C^\infty$ smooth,
   strictly positive definite (`Matrix.IsStrictlyPosDef` via
   `ProbabilityTheory.isStrictlyPosDef_squaredExpKernel`), and radially strictly decreasing on
   $[0, \infty)$; its baseline Lebesgue quadratic form on $[0, 1]$ satisfies
   $\int_0^1 \int_0^1 K(x, y)\,dy\,dx > 1/3$, whereas for **every** $\lambda_0 > 0$ there exists
   $\varepsilon_0 > 0$ such that for **all** $\varepsilon \in (0, \varepsilon_0)$, every row
   integral on $[0, 1]$ satisfies $\int_0^1 K_\varepsilon(x, y)\,dy \le \lambda_0$ and every
   continuous $\varphi : \mathbb{R} \to \mathbb{R}$ satisfies the Schur quadratic-form bound
   $\int_0^1 \int_0^1 K_\varepsilon(x, y)\,\varphi(x)\,\varphi(y)\,dy\,dx \le
   \lambda_0 \int_0^1 \varphi(x)^2\,dx$ (so every eigenvalue of $\mathcal{T}_{K_\varepsilon}$ on
   $L^2([0, 1])$ collapses to $0$ as $\varepsilon \to 0^+$ rather than increasing).

## Main declarations

- `Papers.arxiv_2511_14925.witnessParamPasNet`,
  `Papers.arxiv_2511_14925.exists_nontrivial_pasNet_strict_ntk_improvement`.
- `Papers.arxiv_2511_14925.prop3_strict_inequality_counterexample`.
- `Papers.arxiv_2511_14925.prop2_gaussian_kernel_integral_collapse`.

## Source correspondence

From `main.tex` (`arXiv:2511.14925v1`):

- Section 2.3.1, Proposition 2 (`main.tex:390-424`): `prop2_gaussian_kernel_integral_collapse`.
- Section 2.3.1, Proposition 3 (`main.tex:428-463`):
  `witnessParamPasNet`, `exists_nontrivial_pasNet_strict_ntk_improvement`,
  `prop3_strict_inequality_counterexample`.

## Formalization Notes

Documents and formalizes the counterexamples recorded in `README.md#formalization-notes`.
-/

public section

open DeepOperator NeuralNetwork
open scoped Matrix

namespace Papers.arxiv_2511_14925

/-! ### Helper for Diagonal Matrix Smallest Eigenvalues -/

section DiagonalEigenvalues

private lemma isHermitian_diagonal_real {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal d).IsHermitian := by
  ext i j
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma minEigenvaluePSD_congr {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : A = B) : minEigenvaluePSD A = minEigenvaluePSD B := by
  subst hAB; rfl

private lemma minEigenvaluePSD_diagonal_of_antitone {n : ℕ} [NeZero n]
    {d : Fin n → ℝ} (hd : Antitone d) :
    minEigenvaluePSD (Matrix.diagonal d) =
      d ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩ := by
  have hD : (Matrix.diagonal d).IsHermitian := isHermitian_diagonal_real d
  let i₁ : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩
  refine le_antisymm ?_ ?_
  · have he1 : (Pi.single i₁ (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
      intro h0
      have h := congrFun h0 i₁
      rw [Pi.single_eq_same] at h
      exact one_ne_zero h
    have hle := minEigenvaluePSD_le_rayleighQuotient hD he1
    have hnum : (Pi.single i₁ (1 : ℝ)) ⬝ᵥ (Matrix.diagonal d) *ᵥ (Pi.single i₁ (1 : ℝ)) = d i₁ := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · intro hmem
        exact absurd (Finset.mem_univ i₁) hmem
    have hden : (Pi.single i₁ (1 : ℝ)) ⬝ᵥ (Pi.single i₁ (1 : ℝ)) = 1 := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · intro hmem
        exact absurd (Finset.mem_univ i₁) hmem
    have hray : Matrix.rayleighQuotient (Matrix.diagonal d) (Pi.single i₁ (1 : ℝ)) = d i₁ := by
      rw [Matrix.rayleighQuotient_def, hnum, hden, div_one]
    rwa [hray] at hle
  · obtain ⟨v, hv1, hv_eig⟩ := exists_unit_eigenvector_minEigenvaluePSD hD
    have hsum : d i₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.diagonal d) *ᵥ v := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdi : d i₁ ≤ d i := hd (Nat.le_sub_one_of_lt i.2)
      have hsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
      nlinarith
    rw [hv1, mul_one, hv_eig] at hsum
    exact hsum

end DiagonalEigenvalues

/-! ### Joint Parameterized Non-Vacuity Witness for PAS-Net and NTK Acceleration -/

section NonVacuity

private def witnessBranchIn : AffineLayer 2 2 :=
  ⟨Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0, 0⟩

private def witnessBranchOut : AffineLayer 2 (1 * 2) :=
  ⟨Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0, 0⟩

private def witnessParamTrunkIn (θ_x θ_xi : Fin 1 → ℝ) : AffineLayer (1 + 1 * 1) 2 :=
  ⟨Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then θ_x 0 else θ_xi 0) else 0, 0⟩

private def witnessTrunkOut : AffineLayer 2 (1 * 2) :=
  ⟨Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0, 0⟩

/-- Explicit parameterized 1D PAS-Net `DeepONet 2 (1 + 1 * 1) 1 2` whose hidden trunk neuron
combines the spatial input channel with weight `θ_x 0` and the adaptive-scale channel
$\varepsilon^{-1}(x - x_c)$ with weight `θ_xi 0`. -/
def witnessParamPasNet (θ_x θ_xi : Fin 1 → ℝ) : DeepONet 2 (1 + 1 * 1) 1 2 :=
  ⟨⟨2, 2, ANNChain.cons witnessBranchIn (ANNChain.single witnessBranchOut)⟩,
   ⟨2, 2, ANNChain.cons (witnessParamTrunkIn θ_x θ_xi) (ANNChain.single witnessTrunkOut)⟩,
   rfl, rfl, rfl, rfl⟩

private lemma tanh_one_ne_zero : Real.tanh 1 ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_ne_zero
    (div_ne_zero (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by norm_num)).ne') two_ne_zero)
    (Real.cosh_pos 1).ne'

private lemma hasDerivAt_tanh_real (z : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh z) ^ 2)⁻¹ z := by
  have hexp_pos : HasDerivAt Real.exp (Real.exp z) z := Real.hasDerivAt_exp z
  have hexp_neg : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-z)) z := by
    simpa [mul_comm] using (hasDerivAt_id z).neg.exp
  have hsinh : HasDerivAt Real.sinh (Real.cosh z) z := by
    have hfn : Real.sinh = fun x ↦ (Real.exp x - Real.exp (-x)) / 2 := funext Real.sinh_eq
    rw [hfn]
    refine ((hexp_pos.sub hexp_neg).div_const 2).congr_deriv ?_
    rw [Real.cosh_eq]
    ring
  have hcosh : HasDerivAt Real.cosh (Real.sinh z) z := by
    have hfn : Real.cosh = fun x ↦ (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
    rw [hfn]
    refine ((hexp_pos.add hexp_neg).div_const 2).congr_deriv ?_
    rw [Real.sinh_eq]
    ring
  have htanh : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [htanh]
  refine (hsinh.div hcosh (Real.cosh_pos z).ne').congr_deriv ?_
  have hsq : Real.cosh z ^ 2 - Real.sinh z ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z
  field_simp [(Real.cosh_pos z).ne']
  linarith

private lemma witnessParamPasNet_eval_formula (θ_x θ_xi : Fin 1 → ℝ)
    (x_c : EuclideanSpace ℝ (Fin 1)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    pasNetScalarEval (witnessParamPasNet θ_x θ_xi) Real.tanh 0 x_c ε (fun _ ↦ -1) ![1, 0] x =
      Real.tanh 1 *
        Real.tanh (θ_x 0 * x.ofLp 0 + θ_xi 0 * (ε ^ (-1 : ℝ) * (x.ofLp 0 - x_c.ofLp 0))) := by
  let z := multiScaleEmbedding (Γ := 1) x_c ε (fun _ ↦ -1) x
  have hz0 : z.ofLp 0 = x.ofLp 0 := by
    have hidx : (Fin.castAdd (1 * 1) (0 : Fin 1) : Fin 2) = 0 := rfl
    rw [← hidx]
    exact multiScaleEmbedding_castAdd x_c ε (fun _ ↦ -1) x 0
  have hz1 : z.ofLp 1 = ε ^ (-1 : ℝ) * (x.ofLp 0 - x_c.ofLp 0) := by
    have hidx : (Fin.natAdd 1 (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) : Fin 2) = 1 := rfl
    rw [← hidx]
    exact multiScaleEmbedding_natAdd x_c ε (fun _ ↦ -1) x 0 0
  have hb0 : (witnessParamPasNet θ_x θ_xi).branchEval Real.tanh ![1, 0] 0 = Real.tanh 1 := by
    simp [DeepONet.branchEval_def, witnessParamPasNet, witnessBranchIn, witnessBranchOut,
      Matrix.mulVec, dotProduct]
  have hb1 : (witnessParamPasNet θ_x θ_xi).branchEval Real.tanh ![1, 0] 1 = 0 := by
    simp [DeepONet.branchEval_def, witnessParamPasNet, witnessBranchIn, witnessBranchOut,
      Matrix.mulVec, dotProduct]
  have ht0 : (witnessParamPasNet θ_x θ_xi).trunkEval Real.tanh z 0 =
      Real.tanh (θ_x 0 * z.ofLp 0 + θ_xi 0 * z.ofLp 1) := by
    simp [DeepONet.trunkEval_def, witnessParamPasNet, witnessParamTrunkIn, witnessTrunkOut,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [pasNetScalarEval_def, deepONetScalarEval_def, DeepONet.evalScalar_def, add_zero]
  change ∑ k : Fin 2, (witnessParamPasNet θ_x θ_xi).branchEval Real.tanh ![1, 0] k *
    (witnessParamPasNet θ_x θ_xi).trunkEval Real.tanh z k = _
  rw [Fin.sum_univ_two, hb0, hb1, ht0, zero_mul, add_zero, hz0, hz1]

/-- Joint non-vacuity witness: there exist parameters $(\theta_x, \theta_\xi)$, center $x_c = 1$,
sensor vector $g_{\mathrm{enc}}$, and distinct evaluation points $x_1, x_2$ (`xs = ![x₁, x₂]`)
such that on the **exact same** PAS-Net `D = witnessParamPasNet θ_x θ_xi`:
1. `D` has strictly positive layer dimensions, hidden depth `≥ 1`, $C^\infty$ spatial predictions,
   and spatially nonconstant output (`F x₁ ≠ F x₂`), and
2. its true empirical parameter-block Jacobians `G_x` and `G_xi` (`paramJacobianMatrix`) satisfy
   $\dim \ker(G_x^\top) = 1$, $\mathrm{range}(G_\xi) \not\subseteq \mathrm{range}(G_x)$,
   $\lambda_{\min}(K) = 0 < \lambda_{\min}(K_\varepsilon)$, and strictly faster exponential NTK
   error decay at $\eta = 1, t = 1$. -/
theorem exists_nontrivial_pasNet_strict_ntk_improvement :
    ∃ (θ_x θ_xi : Fin 1 → ℝ) (x_c : EuclideanSpace ℝ (Fin 1))
      (xs : Fin 2 → EuclideanSpace ℝ (Fin 1)) (g_enc : Fin 2 → ℝ),
      Function.Injective xs ∧
      let D := witnessParamPasNet θ_x θ_xi
      let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun tx txi i ↦
        pasNetScalarEval (witnessParamPasNet tx txi) Real.tanh 0 x_c (1 / 100)
          (fun _ ↦ -1) g_enc (xs i)
      let G_x := paramJacobianMatrix (fun tx ↦ F tx θ_xi) θ_x
      let G_xi := paramJacobianMatrix (fun txi ↦ F θ_x txi) θ_xi
      D.branch.HasPosDims ∧ D.trunk.HasPosDims ∧
      1 ≤ D.branch.hiddenLength ∧ 1 ≤ D.trunk.hiddenLength ∧
      ContDiff ℝ ⊤ (fun x ↦ pasNetScalarEval D Real.tanh 0 x_c (1 / 100) (fun _ ↦ -1) g_enc x) ∧
      F θ_x θ_xi 0 ≠ F θ_x θ_xi 1 ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin G_xᵀ)) = 1 ∧
      ¬ (LinearMap.range (Matrix.mulVecLin G_xi) ≤ LinearMap.range (Matrix.mulVecLin G_x)) ∧
      minEigenvaluePSD (baselineNTKMatrix G_x) = 0 ∧
      0 < minEigenvaluePSD (augmentedNTKMatrix G_x G_xi) ∧
      Real.exp (-2 * 1 * minEigenvaluePSD (augmentedNTKMatrix G_x G_xi) * 1) <
        Real.exp (-2 * 1 * minEigenvaluePSD (baselineNTKMatrix G_x) * 1) := by
  let θx : Fin 1 → ℝ := fun _ ↦ 0
  let θxi : Fin 1 → ℝ := fun _ ↦ 1 / 100
  let xc : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let xs : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![xc, x0]
  let genc : Fin 2 → ℝ := ![1, 0]
  have hxs_inj : Function.Injective xs := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hij
      simp [xs, xc, x0] at h0
    · exfalso
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hij
      simp [xs, xc, x0] at h0
    · rfl
  refine ⟨θx, θxi, xc, xs, genc, hxs_inj, ?_⟩
  dsimp only
  let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun tx txi i ↦
    pasNetScalarEval (witnessParamPasNet tx txi) Real.tanh 0 xc (1 / 100)
      (fun _ ↦ -1) genc (xs i)
  let G_x := paramJacobianMatrix (fun tx ↦ F tx θxi) θx
  let G_xi := paramJacobianMatrix (fun txi ↦ F θx txi) θxi
  have hrpow : (1 / 100 : ℝ) ^ (-1 : ℝ) = 100 := by
    rw [Real.rpow_neg_one]
    norm_num
  have hF0 : ∀ tx txi : Fin 1 → ℝ, F tx txi 0 = Real.tanh 1 * Real.tanh (tx 0) := by
    intro tx txi
    dsimp only [F]
    rw [show xs 0 = xc from rfl, witnessParamPasNet_eval_formula]
    simp [xc]
  have hF1 : ∀ tx txi : Fin 1 → ℝ, F tx txi 1 = Real.tanh 1 * Real.tanh (txi 0 * (-100)) := by
    intro tx txi
    dsimp only [F]
    rw [show xs 1 = x0 from rfl, witnessParamPasNet_eval_formula, hrpow]
    simp [xc, x0]
  have hupd_self : ∀ (θ : Fin 1 → ℝ) (s : ℝ), Function.update θ 0 s 0 = s :=
    fun θ s ↦ Function.update_self 0 s θ
  have hGx_entries : G_x 0 0 = Real.tanh 1 ∧ G_x 1 0 = 0 := by
    constructor
    · dsimp only [G_x]
      rw [paramJacobianMatrix_apply]
      have hfn : (fun s : ℝ ↦ F (Function.update θx 0 s) θxi 0) =
          fun s : ℝ ↦ Real.tanh 1 * Real.tanh s := by
        ext s; rw [hF0, hupd_self]
      rw [hfn, show θx 0 = 0 from rfl]
      have hd := (hasDerivAt_tanh_real 0).const_mul (Real.tanh 1)
      rw [Real.cosh_zero, one_pow, inv_one, mul_one] at hd
      exact hd.deriv
    · dsimp only [G_x]
      rw [paramJacobianMatrix_apply]
      have hfn : (fun s : ℝ ↦ F (Function.update θx 0 s) θxi 1) =
          fun _ : ℝ ↦ Real.tanh 1 * Real.tanh (θxi 0 * (-100)) := by
        ext s; rw [hF1]
      rw [hfn]
      exact deriv_const _ _
  let d_xi : ℝ := Real.tanh 1 * (((Real.cosh (-1)) ^ 2)⁻¹ * (-100))
  have hd_xi_ne : d_xi ≠ 0 :=
    mul_ne_zero tanh_one_ne_zero
      (mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (Real.cosh_pos (-1)).ne')) (by norm_num))
  have hGxi_entries : G_xi 0 0 = 0 ∧ G_xi 1 0 = d_xi := by
    constructor
    · dsimp only [G_xi]
      rw [paramJacobianMatrix_apply]
      have hfn : (fun s : ℝ ↦ F θx (Function.update θxi 0 s) 0) =
          fun _ : ℝ ↦ Real.tanh 1 * Real.tanh (θx 0) := by
        ext s; rw [hF0]
      rw [hfn]
      exact deriv_const _ _
    · dsimp only [G_xi]
      rw [paramJacobianMatrix_apply]
      have hfn : (fun s : ℝ ↦ F θx (Function.update θxi 0 s) 1) =
          fun s : ℝ ↦ Real.tanh 1 * Real.tanh (s * (-100)) := by
        ext s; rw [hF1, hupd_self]
      rw [hfn, show θxi 0 = 1 / 100 from rfl]
      have hlin : HasDerivAt (fun s : ℝ ↦ s * (-100)) (-100) (1 / 100) := by
        simpa using (hasDerivAt_id (1 / 100 : ℝ)).mul_const (-100 : ℝ)
      have hcomp := (hasDerivAt_tanh_real ((1 / 100 : ℝ) * (-100))).comp (1 / 100) hlin
      have harg : (1 / 100 : ℝ) * (-100) = -1 := by norm_num
      rw [harg] at hcomp
      have hmul := hcomp.const_mul (Real.tanh 1)
      exact hmul.deriv
  have hker_eq_span :
      LinearMap.ker (Matrix.mulVecLin G_xᵀ) = Submodule.span ℝ {![0, 1]} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have hv0 := congrFun hv 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        hGx_entries.1, hGx_entries.2, zero_mul, add_zero] at hv0
      have hv0_zero : v 0 = 0 := (mul_eq_zero.mp hv0).resolve_left tanh_one_ne_zero
      refine ⟨v 1, ?_⟩
      ext j
      fin_cases j <;> simp [hv0_zero]
    · rintro ⟨c, rfl⟩
      ext k
      fin_cases k
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hGx_entries.1, hGx_entries.2]
  have hker1 : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin G_xᵀ)) = 1 := by
    rw [hker_eq_span]
    refine finrank_span_singleton ?_
    intro h0
    have h1 := congrFun h0 1
    simp at h1
  have hrange : ¬ (LinearMap.range (Matrix.mulVecLin G_xi) ≤
      LinearMap.range (Matrix.mulVecLin G_x)) := by
    intro hsub
    have hmem : G_xi *ᵥ (fun _ ↦ 1) ∈ LinearMap.range (Matrix.mulVecLin G_x) :=
      hsub ⟨fun _ ↦ 1, rfl⟩
    rcases hmem with ⟨w, hw⟩
    have h1 := congrFun hw 1
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      hGx_entries.2, hGxi_entries.2, zero_mul, mul_one] at h1
    exact hd_xi_ne h1.symm
  have hbase0 : minEigenvaluePSD (baselineNTKMatrix G_x) = 0 := by
    have hdiag : baselineNTKMatrix G_x = Matrix.diagonal ![(Real.tanh 1) ^ 2, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [baselineNTKMatrix_def, Matrix.mul_apply, hGx_entries.1, hGx_entries.2, sq]
    rw [minEigenvaluePSD_congr hdiag,
      minEigenvaluePSD_diagonal_of_antitone
        (fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all [sq_nonneg])]
    rfl
  have hlt_eig : minEigenvaluePSD (baselineNTKMatrix G_x) <
      minEigenvaluePSD (augmentedNTKMatrix G_x G_xi) :=
    minEigenvalue_baselineNTKMatrix_lt_augmented_of_finrank_ker_eq_one G_x G_xi hker1 hrange
  have haug_pos : 0 < minEigenvaluePSD (augmentedNTKMatrix G_x G_xi) := by
    rwa [hbase0] at hlt_eig
  refine ⟨by simp [witnessParamPasNet], by simp [witnessParamPasNet],
    by simp [witnessParamPasNet], by simp [witnessParamPasNet],
    contDiff_pasNetScalarEval_tanh (witnessParamPasNet θx θxi) 0 xc (1 / 100) (fun _ ↦ -1) genc,
    ?_, hker1, hrange, hbase0, haug_pos, ?_⟩
  · change F θx θxi 0 ≠ F θx θxi 1
    rw [hF0, hF1]
    simp only [θx, θxi, Real.tanh_zero, mul_zero]
    have hneg1 : (1 / 100 : ℝ) * (-100) = -1 := by norm_num
    rw [hneg1, Real.tanh_neg]
    exact (mul_ne_zero tanh_one_ne_zero (neg_ne_zero.mpr tanh_one_ne_zero)).symm
  · rw [hbase0]
    exact Real.exp_lt_exp.mpr (by linarith)

end NonVacuity

/-! ### Counterexample to Proposition 3 Strict-Inequality Sufficiency -/

section PropThreeCounterexample

private def cexGx3 : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private def cexGxi3 : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

private lemma cexBaseline3_eq_diagonal :
    baselineNTKMatrix cexGx3 = Matrix.diagonal ![1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [baselineNTKMatrix_def, cexGx3, Matrix.mul_apply]

private lemma cexAugmented3_eq_diagonal :
    augmentedNTKMatrix cexGx3 cexGxi3 = Matrix.diagonal ![1, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [augmentedNTKMatrix_def, augmentedJacobian_def, cexGx3, cexGxi3,
      Matrix.mul_apply, Fintype.sum_sum_type]

/-- Counterexample to the strict-inequality claim in Proposition 3:
for $G_x = (1, 0, 0)^\top$ and $G_\xi = (0, 1, 0)^\top$ in $\mathbb{R}^{3 \times 1}$,
$K = G_x G_x^\top \succeq 0$ and $\mathrm{range}(G_\xi) \not\subseteq \mathrm{range}(G_x)$,
yet $\lambda_{\min}(K_\varepsilon) = 0 = \lambda_{\min}(K)$ because
$\ker(G_x^\top) \cap \ker(G_\xi^\top) = \mathrm{span}\{(0, 0, 1)^\top\} \neq \{0\}$. -/
theorem prop3_strict_inequality_counterexample :
    ∃ (G_x G_xi : Matrix (Fin 3) (Fin 1) ℝ),
      (baselineNTKMatrix G_x).PosSemidef ∧
      ¬ (LinearMap.range (Matrix.mulVecLin G_xi) ≤ LinearMap.range (Matrix.mulVecLin G_x)) ∧
      minEigenvaluePSD (baselineNTKMatrix G_x) = 0 ∧
      minEigenvaluePSD (augmentedNTKMatrix G_x G_xi) = 0 ∧
      ¬ (minEigenvaluePSD (baselineNTKMatrix G_x) <
          minEigenvaluePSD (augmentedNTKMatrix G_x G_xi)) := by
  refine ⟨cexGx3, cexGxi3, baselineNTKMatrix_posSemidef cexGx3, ?_, ?_, ?_, ?_⟩
  · intro hsub
    have hmem : cexGxi3 *ᵥ (fun _ ↦ 1) ∈ LinearMap.range (Matrix.mulVecLin cexGx3) :=
      hsub ⟨fun _ ↦ 1, rfl⟩
    rcases hmem with ⟨w, hw⟩
    have h1 := congrFun hw 1
    simp [cexGx3, cexGxi3, Matrix.mulVec, dotProduct] at h1
  · rw [minEigenvaluePSD_congr cexBaseline3_eq_diagonal,
      minEigenvaluePSD_diagonal_of_antitone
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)]
    rfl
  · rw [minEigenvaluePSD_congr cexAugmented3_eq_diagonal,
      minEigenvaluePSD_diagonal_of_antitone
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)]
    rfl
  · have hv0 : minEigenvaluePSD (baselineNTKMatrix cexGx3) = 0 := by
      rw [minEigenvaluePSD_congr cexBaseline3_eq_diagonal,
        minEigenvaluePSD_diagonal_of_antitone
          (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)]
      rfl
    have hv1 : minEigenvaluePSD (augmentedNTKMatrix cexGx3 cexGxi3) = 0 := by
      rw [minEigenvaluePSD_congr cexAugmented3_eq_diagonal,
        minEigenvaluePSD_diagonal_of_antitone
          (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)]
      rfl
    rw [hv0, hv1]
    exact lt_irrefl 0

end PropThreeCounterexample

/-! ### Continuous Lebesgue Counterexample to Proposition 2 as $\varepsilon \to 0^+$ -/

section PropTwoCounterexample

private lemma contDiff_euclidean_norm_sq {m : ℕ} :
    ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖ ^ 2) := by
  have hfn : (fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖ ^ 2) =
      fun v ↦ ∑ i : Fin m, ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m ↦ ℝ) v i) ^ 2 := by
    ext v
    exact EuclideanSpace.real_norm_sq_eq v
  rw [hfn]
  refine ContDiff.sum fun i _ ↦ ?_
  exact (((ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m ↦ ℝ).toContinuousLinearMap).contDiff).pow 2

/-- Continuous-measure Gaussian kernel collapse counterexample to Proposition 2:
the Gaussian kernel $K(z, z') = \exp(-\|z - z'\|^2)$ on `EuclideanSpace ℝ (Fin m)` satisfies all
hypotheses of Proposition 2 — it is $C^\infty$ smooth, strictly positive definite
(`Matrix.IsStrictlyPosDef`), and radially antitone on $[0, \infty)$ — and its baseline double
integral on $[0, 1]$ exceeds $1/3$. Yet for **every** $\lambda_0 > 0$, there exists
$\varepsilon_0 > 0$ such that for **all** $\varepsilon \in (0, \varepsilon_0)$:
1. every row integral $\int_0^1 K(\phi_\varepsilon(x), \phi_\varepsilon(y))\,dy \le \lambda_0$
   for $x \in [0, 1]$, and
2. for every continuous $\varphi : \mathbb{R} \to \mathbb{R}$, the $L^2([0, 1])$ quadratic form
   satisfies $\int_0^1 \int_0^1 K(\phi_\varepsilon(x), \phi_\varepsilon(y))\,\varphi(x)\,\varphi(y)
   \,dy\,dx \le \lambda_0 \int_0^1 \varphi(x)^2\,dx$. -/
theorem prop2_gaussian_kernel_integral_collapse (x_c : EuclideanSpace ℝ (Fin 1)) :
    let K : ∀ {m : ℕ}, EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ :=
      fun z z' ↦ Real.exp (-‖z - z'‖ ^ 2)
    (∀ m : ℕ, ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ K p.1 p.2)) ∧
    (∀ m : ℕ, Matrix.IsStrictlyPosDef
      (K : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)) ∧
    AntitoneOn (fun r : ℝ ↦ Real.exp (-r ^ 2)) (Set.Ici (0 : ℝ)) ∧
    (1 / 3 : ℝ) < (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      K (WithLp.toLp 2 ![x]) (WithLp.toLp 2 ![y])) ∧
    ∀ lam₀ : ℝ, 0 < lam₀ → ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        (∫ y in (0 : ℝ)..1,
          K (inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![x]))
            (inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![y]))) ≤ lam₀) ∧
      (∀ φ : ℝ → ℝ, Continuous φ →
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          K (inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![x]))
            (inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![y])) * φ x * φ y) ≤
          lam₀ * ∫ x in (0 : ℝ)..1, (φ x) ^ 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m
    exact Real.contDiff_exp.comp
      ((contDiff_euclidean_norm_sq.comp (contDiff_fst.sub contDiff_snd)).neg)
  · intro m
    have hbeta : (1 / Real.sqrt 2 : ℝ) ≠ 0 :=
      div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hker_eq : (fun z z' : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-‖z - z'‖ ^ 2)) =
        PaperLib.ProbabilityTheory.squaredExpKernel 1 (1 / Real.sqrt 2) := by
      ext z z'
      rw [PaperLib.ProbabilityTheory.squaredExpKernel_apply]
      have hsq : 2 * (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hsq, div_one, one_mul]
    rw [hker_eq]
    exact PaperLib.ProbabilityTheory.isStrictlyPosDef_squaredExpKernel zero_lt_one hbeta
  · intro r₁ hr₁ r₂ hr₂ hr_le
    refine Real.exp_le_exp.mpr ?_
    have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hr₁ hr_le 2
    linarith
  · have hexp1_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hlower : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-1) ≤ Real.exp (-‖(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)) -
          WithLp.toLp 2 ![y]‖ ^ 2) := by
      intro x hx y hy
      refine Real.exp_le_exp.mpr ?_
      have hnorm : ‖(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)) -
          WithLp.toLp 2 ![y]‖ ^ 2 = (x - y) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp
      rw [hnorm]
      have hxy : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hsq : (x - y) ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x - y), sq_abs (x - y)]
      linarith
    have hinner : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-1) ≤ ∫ y in (0 : ℝ)..1,
          Real.exp (-‖(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)) -
            WithLp.toLp 2 ![y]‖ ^ 2) := by
      intro x hx
      have hcont : Continuous (fun y : ℝ ↦
          Real.exp (-‖(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)) -
            WithLp.toLp 2 ![y]‖ ^ 2)) := by
        fun_prop
      have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (intervalIntegrable_const (μ := MeasureTheory.volume)) (hcont.intervalIntegrable 0 1)
        (fun y hy ↦ hlower x hx y hy)
      simpa using hle
    have houter : Real.exp (-1) ≤ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        Real.exp (-‖(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)) -
          WithLp.toLp 2 ![y]‖ ^ 2) := by
      have hcont2 : Continuous (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1,
          Real.exp (-‖(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)) -
            WithLp.toLp 2 ![y]‖ ^ 2)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (by fun_prop) 0 1
      have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hcont2.intervalIntegrable 0 1) hinner
      simpa using hle
    have hexp_neg1 : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      norm_num
      linarith
    linarith
  · intro lam₀ hlam₀
    let δ : ℝ := min (lam₀ / 4) 1
    have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
    have hδ_le_q : δ ≤ lam₀ / 4 := min_le_left _ _
    let M : ℝ := max 1 (-Real.log (lam₀ / 2))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let ε₀ : ℝ := δ / Real.sqrt M
    have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    refine ⟨ε₀, div_pos hδ_pos hsqrtM_pos, fun ε hε ↦ ?_⟩
    have hε_pos : 0 < ε := hε.1
    have hε_lt : ε < δ / Real.sqrt M := hε.2
    have hnorm_all : ∀ x y : ℝ,
        ‖inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![x]) -
          inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![y])‖ ^ 2 =
          (1 + ε⁻¹ ^ 2) * (x - y) ^ 2 := by
      intro x y
      rw [inverseScaleFeatureMap_norm_sq_sub, EuclideanSpace.real_norm_sq_eq]
      simp
    have hrow_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (∫ y in (0 : ℝ)..1,
          Real.exp (-‖inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![x]) -
            inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![y])‖ ^ 2)) ≤ lam₀ := by
      intro x _
      let f : ℝ → ℝ := fun y ↦
        Real.exp (-‖inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![x]) -
          inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![y])‖ ^ 2)
      let g : ℝ → ℝ := fun y ↦
        (lam₀ / 2) + Set.indicator (Set.Ioc (x - δ) (x + δ)) (fun _ ↦ (1 : ℝ)) y
      have hf_le_g : ∀ y : ℝ, f y ≤ g y := by
        intro y
        by_cases hy : y ∈ Set.Ioc (x - δ) (x + δ)
        · have hf1 : f y ≤ 1 := by
            dsimp only [f]
            rw [hnorm_all x y]
            exact Real.exp_le_one_iff.mpr
              (by nlinarith [sq_nonneg (x - y), sq_nonneg ε⁻¹])
          have hg1 : g y = lam₀ / 2 + 1 := by
            dsimp only [g]
            rw [Set.indicator_of_mem hy]
          linarith
        · have habs : δ ≤ |x - y| := by
            rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
            rcases hy with hle | hgt
            · rw [abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_neg (by linarith)]; linarith
          have hsqrt_lt : Real.sqrt M < δ * ε⁻¹ := by
            have h1 : ε * Real.sqrt M < δ := (lt_div_iff₀ hsqrtM_pos).mp hε_lt
            calc Real.sqrt M = (ε * Real.sqrt M) * ε⁻¹ := by field_simp [hε_pos.ne']
              _ < δ * ε⁻¹ := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hε_pos)
          have hM_lt : M < (1 + ε⁻¹ ^ 2) * (x - y) ^ 2 := by
            have hM_sq : M < (δ * ε⁻¹) ^ 2 := by
              have hsq := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg M) (by norm_num : 2 ≠ 0)
              rwa [Real.sq_sqrt hM_pos.le] at hsq
            have hd_sq : δ ^ 2 ≤ (x - y) ^ 2 := by
              have hp := pow_le_pow_left₀ hδ_pos.le habs 2
              rwa [sq_abs] at hp
            nlinarith [sq_nonneg (x - y), sq_nonneg ε⁻¹]
          have hlog_lt : -Real.log (lam₀ / 2) < (1 + ε⁻¹ ^ 2) * (x - y) ^ 2 :=
            lt_of_le_of_lt (le_max_right 1 (-Real.log (lam₀ / 2))) hM_lt
          have hf_lt : f y < lam₀ / 2 := by
            dsimp only [f]
            rw [hnorm_all x y]
            calc Real.exp (-((1 + ε⁻¹ ^ 2) * (x - y) ^ 2))
                < Real.exp (Real.log (lam₀ / 2)) := Real.exp_lt_exp.mpr (by linarith)
              _ = lam₀ / 2 := Real.exp_log (by positivity)
          have hg0 : g y = lam₀ / 2 := by
            dsimp only [g]
            rw [Set.indicator_of_notMem hy, add_zero]
          linarith
      have hf_int : IntervalIntegrable f MeasureTheory.volume 0 1 := by
        have hf_eq : f = fun y ↦ Real.exp (-((1 + ε⁻¹ ^ 2) * (x - y) ^ 2)) := by
          ext y; dsimp only [f]; rw [hnorm_all x y]
        rw [hf_eq]
        have hcont : Continuous (fun y : ℝ ↦ Real.exp (-((1 + ε⁻¹ ^ 2) * (x - y) ^ 2))) := by
          fun_prop
        exact hcont.intervalIntegrable 0 1
      have hind_int :
          IntervalIntegrable
            (Set.indicator (Set.Ioc (x - δ) (x + δ)) (fun _ ↦ (1 : ℝ)))
            MeasureTheory.volume 0 1 :=
        ⟨(MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
            (hC := by simp)).indicator measurableSet_Ioc,
         (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
            (hC := by simp)).indicator measurableSet_Ioc⟩
      have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
        intervalIntegrable_const.add hind_int
      have hint_le : (∫ y in (0 : ℝ)..1, f y) ≤ ∫ y in (0 : ℝ)..1, g y :=
        intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hf_int hg_int
          (fun y _ ↦ hf_le_g y)
      have hg_eval : (∫ y in (0 : ℝ)..1, g y) ≤ lam₀ := by
        have hsplit : (∫ y in (0 : ℝ)..1, g y) =
            (∫ _ in (0 : ℝ)..1, (lam₀ / 2)) +
              ∫ y in (0 : ℝ)..1,
                Set.indicator (Set.Ioc (x - δ) (x + δ)) (fun _ ↦ (1 : ℝ)) y :=
          intervalIntegral.integral_add intervalIntegrable_const hind_int
        rw [hsplit, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
        have hind_le : (∫ y in (0 : ℝ)..1,
            Set.indicator (Set.Ioc (x - δ) (x + δ)) (fun _ ↦ (1 : ℝ)) y) ≤
            ∫ y in (x - δ)..(x + δ), (1 : ℝ) := by
          rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
            intervalIntegral.integral_of_le (by linarith : x - δ ≤ x + δ),
            MeasureTheory.integral_indicator measurableSet_Ioc,
            MeasureTheory.Measure.restrict_restrict measurableSet_Ioc]
          refine MeasureTheory.setIntegral_mono_set
            (MeasureTheory.integrableOn_const (μ := MeasureTheory.volume)
              (hs := measure_Ioc_lt_top.ne) (hC := by simp))
            (Filter.Eventually.of_forall fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
            (Filter.Eventually.of_forall fun (y : ℝ)
              (hy_mem : y ∈ Set.Ioc (x - δ) (x + δ) ∩ Set.Ioc (0 : ℝ) 1) ↦ hy_mem.1)
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hind_le
        linarith
      exact le_trans hint_le hg_eval
    refine ⟨hrow_bound, fun φ hφ ↦ ?_⟩
    let Kε : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-((1 + ε⁻¹ ^ 2) * (x - y) ^ 2))
    have hKε_eq : ∀ x y : ℝ,
        Real.exp (-‖inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![x]) -
          inverseScaleFeatureMap x_c ε (WithLp.toLp 2 ![y])‖ ^ 2) = Kε x y := by
      intro x y; rw [hnorm_all x y]
    simp_rw [hKε_eq]
    have hKε_symm : ∀ x y : ℝ, Kε x y = Kε y x := by
      intro x y; dsimp only [Kε]; ring_nf
    have hKε_nonneg : ∀ x y : ℝ, 0 ≤ Kε x y := fun x y ↦ (Real.exp_pos _).le
    have hKε_cont : Continuous (fun p : ℝ × ℝ ↦ Kε p.1 p.2) := by
      dsimp only [Kε]; fun_prop
    have hinner_le : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (∫ y in (0 : ℝ)..1, Kε x y * φ x * φ y) ≤
          (1 / 2 : ℝ) * ((φ x) ^ 2 * ∫ y in (0 : ℝ)..1, Kε x y) +
            (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..1, Kε x y * (φ y) ^ 2 := by
      intro x _
      have hpt : ∀ y : ℝ, Kε x y * φ x * φ y ≤
          (1 / 2 : ℝ) * (Kε x y * (φ x) ^ 2) + (1 / 2 : ℝ) * (Kε x y * (φ y) ^ 2) := by
        intro y
        have hsq : 0 ≤ Kε x y * (φ x - φ y) ^ 2 :=
          mul_nonneg (hKε_nonneg x y) (sq_nonneg _)
        nlinarith
      have hc1 : Continuous (fun y : ℝ ↦ Kε x y * φ x * φ y) := by
        dsimp only [Kε]; fun_prop
      have hc2 : Continuous (fun y : ℝ ↦ Kε x y * (φ x) ^ 2) := by
        dsimp only [Kε]; fun_prop
      have hc3 : Continuous (fun y : ℝ ↦ Kε x y * (φ y) ^ 2) := by
        dsimp only [Kε]; fun_prop
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (hc1.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (((hc2.const_mul (1 / 2)).intervalIntegrable (μ := MeasureTheory.volume) 0 1).add
          ((hc3.const_mul (1 / 2)).intervalIntegrable (μ := MeasureTheory.volume) 0 1))
        (fun y _ ↦ hpt y)
      rw [intervalIntegral.integral_add
          ((hc2.const_mul (1 / 2)).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
          ((hc3.const_mul (1 / 2)).intervalIntegrable (μ := MeasureTheory.volume) 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      have hpull : (∫ y in (0 : ℝ)..1, Kε x y * (φ x) ^ 2) =
          (φ x) ^ 2 * ∫ y in (0 : ℝ)..1, Kε x y := by
        have hfn : (fun y : ℝ ↦ Kε x y * (φ x) ^ 2) = fun y ↦ (φ x) ^ 2 * Kε x y := by
          ext y; ring
        rw [hfn, intervalIntegral.integral_const_mul]
      rwa [hpull] at hmono
    have hL_cont : Continuous (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, Kε x y * φ x * φ y) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by dsimp only [Kε]; fun_prop) 0 1
    have hR1_cont : Continuous (fun x : ℝ ↦ (φ x) ^ 2 * ∫ y in (0 : ℝ)..1, Kε x y) :=
      (hφ.pow 2).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (by dsimp only [Kε]; fun_prop) 0 1)
    have hR2_cont : Continuous (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, Kε x y * (φ y) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by dsimp only [Kε]; fun_prop) 0 1
    have houter_le := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hL_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      (((hR1_cont.const_mul (1 / 2)).intervalIntegrable (μ := MeasureTheory.volume) 0 1).add
        ((hR2_cont.const_mul (1 / 2)).intervalIntegrable (μ := MeasureTheory.volume) 0 1))
      hinner_le
    rw [intervalIntegral.integral_add
        ((hR1_cont.const_mul (1 / 2)).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        ((hR2_cont.const_mul (1 / 2)).intervalIntegrable (μ := MeasureTheory.volume) 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at houter_le
    have hterm1 : (∫ x in (0 : ℝ)..1, (φ x) ^ 2 * ∫ y in (0 : ℝ)..1, Kε x y) ≤
        lam₀ * ∫ x in (0 : ℝ)..1, (φ x) ^ 2 := by
      have hpt1 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          (φ x) ^ 2 * (∫ y in (0 : ℝ)..1, Kε x y) ≤ lam₀ * (φ x) ^ 2 := by
        intro x hx
        have hr : (∫ y in (0 : ℝ)..1, Kε x y) ≤ lam₀ := by
          simpa [hKε_eq] using hrow_bound x hx
        nlinarith [sq_nonneg (φ x)]
      have hle1 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (hR1_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (((hφ.pow 2).const_mul lam₀).intervalIntegrable (μ := MeasureTheory.volume) 0 1) hpt1
      rwa [intervalIntegral.integral_const_mul] at hle1
    have hswap : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Kε x y * (φ y) ^ 2) =
        ∫ y in (0 : ℝ)..1, (φ y) ^ 2 * ∫ x in (0 : ℝ)..1, Kε y x := by
      have hcomm := MeasureTheory.intervalIntegral_intervalIntegral_swap
        (F := fun x y ↦ Kε x y * (φ y) ^ 2) (a := (0 : ℝ)) (b := 1) (c := (0 : ℝ)) (d := 1)
        (by
          have hc : Continuous (fun p : ℝ × ℝ ↦ Kε p.1 p.2 * (φ p.2) ^ 2) :=
            hKε_cont.mul ((hφ.comp continuous_snd).pow 2)
          exact (hc.continuousOn.integrableOn_compact
            ((isCompact_uIcc (a := (0 : ℝ)) (b := 1)).prod
              (isCompact_uIcc (a := (0 : ℝ)) (b := 1)))).mono_set
            (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
      rw [hcomm]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hfn : (fun x : ℝ ↦ Kε x y * (φ y) ^ 2) = fun x ↦ (φ y) ^ 2 * Kε y x := by
        ext x; rw [hKε_symm x y]; ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [hswap] at houter_le
    linarith

end PropTwoCounterexample

end Papers.arxiv_2511_14925
