module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Belabbas, A. Olshevsky,
   "Interpretable Gradient Descent for Kalman Gain", arXiv:2507.14354,
   https://arxiv.org/abs/2507.14354. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14354.Defs
public import PaperLib.Analysis.Matrix.KroneckerGradient
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.PosDef

/-!
# Smoothness and Frobenius Gradient of the Innovations Loss

On the open stabilizing gain sets $\mathcal{S}$ and $\tilde{\mathcal{S}}$, this module establishes
$C^\infty$ smoothness of the steady-state covariances $P(L), \tilde{P}(L), P^-(L)$, the
observability Gramians $W_o(L), X_o(L)$, the cross-covariance $K(L)$, and the losses
$J_{\mathrm{innov}}(L), J_{\mathrm{pred}}(L)$. It formalizes the matrix-differential calculus of
Section 3.1 to prove the gradient identity (`lem:gradlemma_main` and `thm:grad1_main`):
$$
\nabla_L J_{\mathrm{innov}}(L) = -2 W_o(L) K(L),
$$
and derives the second-order Fréchet derivative / Taylor structure of $J_{\mathrm{innov}}$ around
any stationary point with $K(L_\star) = 0$ (in particular $L_{\mathrm{KF}}$).

## Main declarations

* `isOpen_stabilizingGains`, `isOpen_predStabilizingGains`: openness of $\mathcal{S}$ and
  $\tilde{\mathcal{S}}$.
* `contDiffOn_steadyStateErrorCov`, `contDiffOn_predSteadyStateErrorCov`,
  `contDiffOn_obsGramian`, `contDiffOn_predObsGramian`, `contDiffOn_crossCov`,
  `contDiffOn_innovLoss`: $C^\infty$ smoothness on $\mathcal{S}$ and $\tilde{\mathcal{S}}$.
* `hasFDerivAt_steadyStateErrorCov`, `hasFDerivAt_innovLoss`: exact Fréchet differentials of
  $P(L)$ and $J_{\mathrm{innov}}(L)$ via the Stein-operator differential identity
  $dP - F(dP)F^\top = (dF)PF^\top + FP(dF)^\top + dQ_\eta$.
* `hasGradientAt_innovLoss_formula`,
  `hasGradientAt_innovLoss`, `gradient_innovLoss_eq`:
  $\nabla_L J_{\mathrm{innov}}(L) = -2 W_o(L) K(L)$.
* `fderiv_gradient_innovLoss_of_crossCov_eq_zero`, `isLittleO_innovLoss_sub_quad`: Hessian
  identity $\nabla^2 J_{\mathrm{innov}}(L_\star)[\Delta L] = -2 W_o(L_\star) D_K(\Delta L)$ and
  second-order Taylor remainder when $K(L_\star) = 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14354`): Section 3, Section 3.1
(`\label{lem:gradlemma_main}`,
`\eqref{eq:dJ_dp_main}`--`\eqref{eq:dJ_final_form_main}`), and Section 4 (smoothness and second
derivative at $L_{\mathrm{KF}}$ in the proof of `\label{thm:convergence_main}`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `\label{lemma:ratio_quadratic}`.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_14354

/-- Local normability instance for finite real matrices under the Frobenius norm. -/
local instance instMatrixIsNormableSpace {a b : Type*} [Finite a] [Finite b] :
    IsNormableSpace ℝ (Matrix a b ℝ) :=
  let _ : Fintype a := Fintype.ofFinite a
  let _ : Fintype b := Fintype.ofFinite b
  @instIsNormableSpace ℝ (Matrix a b ℝ) _
    Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusNormedSpace

/-- Local operator-norm `NormedAddCommGroup` on `Matrix a b ℝ →L[ℝ] Matrix c d ℝ`. -/
@[instance_reducible]
local instance (priority := 10) instMatrixCLMNormedAddCommGroup {a b c d : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype d] :
    NormedAddCommGroup (Matrix a b ℝ →L[ℝ] Matrix c d ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (Matrix a b ℝ) (Matrix c d ℝ)
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedAddCommGroup
    _ _ Matrix.frobeniusNormedSpace Matrix.frobeniusNormedSpace (RingHom.id ℝ) _

/-- Local operator-norm `NormedSpace ℝ` on `Matrix a b ℝ →L[ℝ] Matrix c d ℝ`. -/
@[instance_reducible]
local instance (priority := 10) instMatrixCLMNormedSpace {a b c d : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype d] :
    NormedSpace ℝ (Matrix a b ℝ →L[ℝ] Matrix c d ℝ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (Matrix a b ℝ) (Matrix c d ℝ)
    Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
    Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
    _ _ Matrix.frobeniusNormedSpace Matrix.frobeniusNormedSpace (RingHom.id ℝ) _
    ℝ _ _ _

/-- Local operator-norm `NormedAddCommGroup` on `Matrix a b ℝ →L[ℝ] ℝ`. -/
@[instance_reducible]
local instance (priority := 10) instMatrixDualNormedAddCommGroup {a b : Type*}
    [Fintype a] [Fintype b] :
    NormedAddCommGroup (Matrix a b ℝ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (Matrix a b ℝ) ℝ
    Matrix.frobeniusNormedAddCommGroup _
    _ _ Matrix.frobeniusNormedSpace _ (RingHom.id ℝ) _

/-- Local operator-norm `NormedSpace ℝ` on `Matrix a b ℝ →L[ℝ] ℝ`. -/
@[instance_reducible]
local instance (priority := 10) instMatrixDualNormedSpace {a b : Type*}
    [Fintype a] [Fintype b] :
    NormedSpace ℝ (Matrix a b ℝ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (Matrix a b ℝ) ℝ
    Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup _
    _ _ Matrix.frobeniusNormedSpace _ (RingHom.id ℝ) _ ℝ _ _ _

section OpennessAndSmoothness

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

omit [DecidableEq n] in
/-- Continuous real-bilinear matrix multiplication `Matrix a b ℝ →L[ℝ] Matrix b c ℝ →L[ℝ]
Matrix a c ℝ` under the Frobenius norm. -/
def matrixMulCLM (a b c : Type*) [Fintype a] [Fintype b] [Fintype c] :
    Matrix a b ℝ →L[ℝ] Matrix b c ℝ →L[ℝ] Matrix a c ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun M ↦
        { toFun := fun N ↦ M * N
          map_add' := fun N₁ N₂ ↦ Matrix.mul_add M N₁ N₂
          map_smul' := fun r N ↦ Matrix.mul_smul M r N }
      map_add' := fun M₁ M₂ ↦ by ext N i j; simp [Matrix.add_mul]
      map_smul' := fun r M ↦ by ext N i j; simp [Matrix.smul_mul] }
    1 (fun M N ↦ by simpa using Matrix.frobenius_norm_mul M N)

omit [DecidableEq n] in
@[simp]
lemma matrixMulCLM_apply {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (M : Matrix a b ℝ) (N : Matrix b c ℝ) :
    matrixMulCLM a b c M N = M * N := by
  dsimp [matrixMulCLM]
  rfl

omit [DecidableEq n] in
/-- Continuous linear map `transposeCLM` on matrices under the Frobenius norm. -/
def matrixTransposeCLM (a b : Type*) [Fintype a] [Fintype b] :
    Matrix a b ℝ →L[ℝ] Matrix b a ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun r M ↦ Matrix.transpose_smul r M }
    1 (fun M ↦ by
      rw [one_mul]
      change ‖Mᵀ‖ ≤ ‖M‖
      have hsq : ‖Mᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
        simp only [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
          Matrix.transpose_apply]
        exact Finset.sum_comm
      nlinarith [norm_nonneg Mᵀ, norm_nonneg M, sq_nonneg (‖Mᵀ‖ - ‖M‖)])

omit [DecidableEq n] in
@[simp]
lemma matrixTransposeCLM_apply {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℝ) :
    matrixTransposeCLM a b M = Mᵀ := by
  dsimp [matrixTransposeCLM]
  rfl

omit [DecidableEq n] in
/-- Continuous linear trace functional on square matrices under the Frobenius norm. -/
def matrixTraceCLM (a : Type*) [Fintype a] : Matrix a a ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r M ↦ by simp [Matrix.trace_smul] }
    (Fintype.card a : ℝ)
    (fun M ↦ by
      change |M.trace| ≤ (Fintype.card a : ℝ) * ‖M‖
      rw [Matrix.trace]
      calc |∑ i : a, M.diag i|
          ≤ ∑ i : a, |M.diag i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : a, ‖M‖ := Finset.sum_le_sum fun i _ ↦ by
            simpa [Matrix.diag_apply, Real.norm_eq_abs] using
              Matrix.norm_apply_le_frobenius_norm M i i
        _ = (Fintype.card a : ℝ) * ‖M‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

omit [DecidableEq n] in
@[simp]
lemma matrixTraceCLM_apply (a : Type*) [Fintype a] (M : Matrix a a ℝ) :
    matrixTraceCLM a M = M.trace := by
  dsimp [matrixTraceCLM]
  rfl

omit [DecidableEq n] in
/-- `ContDiffOn` rule for Frobenius-normed matrix multiplication of two `C^k` families. -/
lemma contDiffOn_matrix_mul {E a b c : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype a] [Fintype b] [Fintype c] {f : E → Matrix a b ℝ} {g : E → Matrix b c ℝ}
    {s : Set E} {k : WithTop ℕ∞}
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) :
    ContDiffOn ℝ k (fun x ↦ f x * g x) s :=
  (matrixMulCLM a b c).isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.prodMk hg)

omit [DecidableEq n] in
/-- `ContDiff` rule for Frobenius-normed matrix multiplication of two `C^k` families. -/
lemma contDiff_matrix_mul {E a b c : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype a] [Fintype b] [Fintype c] {f : E → Matrix a b ℝ} {g : E → Matrix b c ℝ}
    {k : WithTop ℕ∞} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x ↦ f x * g x) :=
  (matrixMulCLM a b c).isBoundedBilinearMap.contDiff.comp (hf.prodMk hg)

omit [DecidableEq n] in
/-- `ContDiff` rule for matrix transposition under the Frobenius norm. -/
lemma contDiff_matrix_transpose {E a b : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype a] [Fintype b] {f : E → Matrix a b ℝ} {k : WithTop ℕ∞}
    (hf : ContDiff ℝ k f) : ContDiff ℝ k (fun x ↦ (f x)ᵀ) :=
  (matrixTransposeCLM a b).contDiff.comp hf

omit [DecidableEq n] in
/-- `ContDiffOn` rule for matrix transposition under the Frobenius norm. -/
lemma contDiffOn_matrix_transpose {E a b : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype a] [Fintype b] {f : E → Matrix a b ℝ} {s : Set E} {k : WithTop ℕ∞}
    (hf : ContDiffOn ℝ k f s) : ContDiffOn ℝ k (fun x ↦ (f x)ᵀ) s :=
  (matrixTransposeCLM a b).contDiff.comp_contDiffOn hf

omit [DecidableEq n] in
/-- Product rule for `HasFDerivAt` of Frobenius-normed matrix multiplication. -/
lemma hasFDerivAt_matrix_mul {E a b c : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype a] [Fintype b] [Fintype c] {f : E → Matrix a b ℝ} {g : E → Matrix b c ℝ}
    {f' : E →L[ℝ] Matrix a b ℝ} {g' : E →L[ℝ] Matrix b c ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y)
      ((matrixMulCLM a b c).precompL E f' (g x) +
        (matrixMulCLM a b c).precompR E (f x) g') x := by
  rw [add_comm]
  exact (matrixMulCLM a b c).hasFDerivAt_of_bilinear hf hg

omit [DecidableEq n] in
/-- Continuous Stein linear operator $X \mapsto X - F X F^\top$ on Frobenius-normed matrices. -/
def dualSteinCLM (F : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  ContinuousLinearMap.id ℝ (Matrix n n ℝ) -
    ((matrixMulCLM n n n).flip Fᵀ).comp (matrixMulCLM n n n F)

omit [DecidableEq n] in
@[simp]
lemma dualSteinCLM_apply (F X : Matrix n n ℝ) :
    dualSteinCLM F X = X - F * X * Fᵀ := by
  simp [dualSteinCLM, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- Continuous Stein linear operator $X \mapsto X - F^\top X F$ on Frobenius-normed matrices. -/
def steinCLM (F : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  dualSteinCLM Fᵀ

omit [DecidableEq n] in
@[simp]
lemma steinCLM_apply (F X : Matrix n n ℝ) :
    steinCLM F X = X - Fᵀ * X * F := by
  simp [steinCLM, dualSteinCLM_apply, Matrix.transpose_transpose]

/-- When $F$ is Schur stable, `dualSteinCLM F` is invertible with `.inverse` given by
`Matrix.steinSeries Fᵀ`. -/
lemma isInvertible_dualSteinCLM {F : Matrix n n ℝ} (hF : F.IsSchurStable) :
    (dualSteinCLM F).IsInvertible := by
  let e : Matrix n n ℝ ≃ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun X ↦ dualSteinCLM F X
      invFun := Matrix.steinSeries Fᵀ
      left_inv := fun X ↦ by
        symm
        apply hF.transpose.eq_steinSeries_of_steinLinearMap_eq
        simp [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
      right_inv := fun Y ↦ by
        have hs := hF.transpose.steinLinearMap_steinSeries Y
        simpa [Matrix.steinLinearMap_apply, Matrix.transpose_transpose,
          dualSteinCLM_apply] using hs
      map_add' := fun X Y ↦ (dualSteinCLM F).map_add X Y
      map_smul' := fun r X ↦ (dualSteinCLM F).map_smul r X }
  have heL : (e.toContinuousLinearEquiv : Matrix n n ℝ →L[ℝ] Matrix n n ℝ) = dualSteinCLM F := by
    ext X i j; rfl
  rw [← heL]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Exact inverse formula `(dualSteinCLM F).inverse Y = Matrix.steinSeries Fᵀ Y` for
Schur-stable $F$. -/
lemma dualSteinCLM_inverse_apply {F : Matrix n n ℝ} (hF : F.IsSchurStable) (Y : Matrix n n ℝ) :
    (dualSteinCLM F).inverse Y = Matrix.steinSeries Fᵀ Y := by
  apply (isInvertible_dualSteinCLM hF).injective
  rw [(isInvertible_dualSteinCLM hF).self_apply_inverse]
  have hs := hF.transpose.steinLinearMap_steinSeries Y
  simpa [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, dualSteinCLM_apply] using hs.symm

/-- When $F$ is Schur stable, `steinCLM F` is invertible. -/
lemma isInvertible_steinCLM {F : Matrix n n ℝ} (hF : F.IsSchurStable) :
    (steinCLM F).IsInvertible :=
  isInvertible_dualSteinCLM hF.transpose

/-- Exact inverse formula `(steinCLM F).inverse Y = Matrix.steinSeries F Y` for Schur-stable
$F$. -/
lemma steinCLM_inverse_apply {F : Matrix n n ℝ} (hF : F.IsSchurStable) (Y : Matrix n n ℝ) :
    (steinCLM F).inverse Y = Matrix.steinSeries F Y := by
  simpa [steinCLM, Matrix.transpose_transpose] using dualSteinCLM_inverse_apply hF.transpose Y

private lemma isOpen_setOf_isSchurStable :
    IsOpen {F : Matrix n n ℝ | F.IsSchurStable} := by
  rw [isOpen_iff_mem_nhds]
  intro F₀ hF₀
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mp hF₀
  let G : Matrix n n ℝ → Matrix n n ℝ := fun F ↦ P - Fᵀ * P * F
  have hG_cont : Continuous G := by dsimp only [G]; fun_prop
  have hG₀_pos : G F₀ ∈ {M : Matrix n n ℝ | ∀ x : n → ℝ, x ≠ 0 →
      0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} := by
    have hGF₀ : G F₀ = Q := by simpa [G, Matrix.steinLinearMap_apply] using hPQ
    rw [hGF₀]
    exact fun x hx ↦ by simpa [RCLike.re_to_real] using hQ.dotProduct_mulVec_pos hx
  have hnhds : G ⁻¹' {M : Matrix n n ℝ | ∀ x : n → ℝ, x ≠ 0 →
      0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} ∈ 𝓝 F₀ :=
    hG_cont.continuousAt.preimage_mem_nhds
      ((TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := n) (𝕜 := ℝ)).mem_nhds hG₀_pos)
  filter_upwards [hnhds] with F hF_pos
  have hGF_pos : (G F).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨Matrix.isSymm_steinLinearMap F hP.1,
      fun x hx ↦ by simpa [RCLike.re_to_real] using hF_pos x hx⟩
  exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨P, G F, hP, hGF_pos, rfl⟩

/-- Smoothness of `closedLoopF A C` on $\mathbb{R}^{n \times p}$. -/
theorem contDiff_closedLoopF (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (closedLoopF A C) := by
  have heq : closedLoopF A C = fun L ↦ (1 - L * C) * A := funext (closedLoopF_def A C)
  rw [heq]
  exact contDiff_matrix_mul
    (contDiff_const.sub (contDiff_matrix_mul contDiff_id contDiff_const))
    contDiff_const

omit [DecidableEq n] in
/-- Smoothness of `predClosedLoopF A C` on $\mathbb{R}^{n \times p}$. -/
theorem contDiff_predClosedLoopF (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (predClosedLoopF A C) := by
  have heq : predClosedLoopF A C = fun L ↦ A - L * C := funext (predClosedLoopF_def A C)
  rw [heq]
  exact contDiff_const.sub (contDiff_matrix_mul contDiff_id contDiff_const)

/-- Openness of $\mathcal{S} = \{L \in \mathbb{R}^{n \times p} \mid \rho(F(L)) < 1\}$. -/
theorem isOpen_stabilizingGains [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsOpen (stabilizingGains A C) := by
  have heq : stabilizingGains A C =
      (closedLoopF A C) ⁻¹' {F : Matrix n n ℝ | F.IsSchurStable} := by
    ext L; exact mem_stabilizingGains_iff_isSchurStable
  rw [heq]
  exact isOpen_setOf_isSchurStable.preimage (contDiff_closedLoopF A C).continuous

omit [DecidableEq n] in
/-- Openness of $\tilde{\mathcal{S}} = \{L \in \mathbb{R}^{n \times p} \mid \rho(A - L C) < 1\}$. -/
theorem isOpen_predStabilizingGains [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsOpen (predStabilizingGains A C) := by
  classical
  have heq : predStabilizingGains A C =
      (predClosedLoopF A C) ⁻¹' {F : Matrix n n ℝ | F.IsSchurStable} := by
    ext L; exact mem_predStabilizingGains_iff_isSchurStable
  rw [heq]
  exact isOpen_setOf_isSchurStable.preimage (contDiff_predClosedLoopF A C).continuous

/-- Smoothness of `effectiveNoiseCov C Qw Rv` on $\mathbb{R}^{n \times p}$. -/
theorem contDiff_effectiveNoiseCov (C : Matrix p n ℝ) (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (effectiveNoiseCov C Qw Rv) := by
  have heq : effectiveNoiseCov C Qw Rv =
      fun L ↦ (1 - L * C) * Qw * (1 - L * C)ᵀ + L * Rv * Lᵀ :=
    funext (effectiveNoiseCov_def C Qw Rv)
  rw [heq]
  have hILC : ContDiff ℝ (⊤ : ℕ∞) (fun L : Matrix n p ℝ ↦ 1 - L * C) :=
    contDiff_const.sub (contDiff_matrix_mul contDiff_id contDiff_const)
  exact (contDiff_matrix_mul (contDiff_matrix_mul hILC contDiff_const)
    (contDiff_matrix_transpose hILC)).add
    (contDiff_matrix_mul (contDiff_matrix_mul contDiff_id contDiff_const)
      (contDiff_matrix_transpose contDiff_id))

omit [DecidableEq n] in
/-- Smoothness of the continuous linear map `dualSteinCLM`. -/
lemma contDiff_dualSteinCLM :
    ContDiff ℝ (⊤ : ℕ∞)
      (dualSteinCLM : Matrix n n ℝ → Matrix n n ℝ →L[ℝ] Matrix n n ℝ) := by
  let Lcomp : Matrix n n ℝ →L[ℝ] Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    matrixMulCLM n n n
  have heq : (dualSteinCLM : Matrix n n ℝ → Matrix n n ℝ →L[ℝ] Matrix n n ℝ) =
      fun F ↦ ContinuousLinearMap.id ℝ (Matrix n n ℝ) -
        ((Lcomp.flip Fᵀ).comp (Lcomp F)) := by
    ext F X i j
    simp [dualSteinCLM_apply, Lcomp, Matrix.mul_assoc]
  rw [heq]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun F : Matrix n n ℝ ↦ Lcomp.flip Fᵀ) :=
    Lcomp.flip.contDiff.comp (contDiff_matrix_transpose contDiff_id)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun F : Matrix n n ℝ ↦ Lcomp F) := Lcomp.contDiff
  exact contDiff_const.sub (h1.clm_comp h2)

/-- Smoothness ($C^\infty$) of $P(L)$ on $\mathcal{S}$. -/
theorem contDiffOn_steadyStateErrorCov [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (steadyStateErrorCov A C Qw Rv) (stabilizingGains A C) := by
  have heq : Set.EqOn (steadyStateErrorCov A C Qw Rv)
      (fun L ↦ (dualSteinCLM (closedLoopF A C L)).inverse (effectiveNoiseCov C Qw Rv L))
      (stabilizingGains A C) := fun L hL ↦ by
    dsimp only
    rw [steadyStateErrorCov_def,
      dualSteinCLM_inverse_apply (mem_stabilizingGains_iff_isSchurStable.mp hL)]
  refine ContDiffOn.congr ?_ heq
  have hclm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun L : Matrix n p ℝ ↦ (dualSteinCLM (closedLoopF A C L)).inverse)
      (stabilizingGains A C) :=
    ContDiffOn.clm_inverse (𝕜 := ℝ) (𝕜' := ℝ)
      ((contDiff_dualSteinCLM (n := n)).comp (contDiff_closedLoopF A C)).contDiffOn
      (fun L hL ↦ isInvertible_dualSteinCLM (mem_stabilizingGains_iff_isSchurStable.mp hL))
  exact hclm.clm_apply (contDiff_effectiveNoiseCov C Qw Rv).contDiffOn

/-- Smoothness ($C^\infty$) of $\tilde{P}(L)$ on $\tilde{\mathcal{S}}$. -/
theorem contDiffOn_predSteadyStateErrorCov [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (predSteadyStateErrorCov A C Qw Rv) (predStabilizingGains A C) := by
  have heq : Set.EqOn (predSteadyStateErrorCov A C Qw Rv)
      (fun L ↦ (dualSteinCLM (predClosedLoopF A C L)).inverse (Qw + L * Rv * Lᵀ))
      (predStabilizingGains A C) := fun L hL ↦ by
    dsimp only
    rw [predSteadyStateErrorCov_def,
      dualSteinCLM_inverse_apply (mem_predStabilizingGains_iff_isSchurStable.mp hL)]
  refine ContDiffOn.congr ?_ heq
  have hclm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun L : Matrix n p ℝ ↦ (dualSteinCLM (predClosedLoopF A C L)).inverse)
      (predStabilizingGains A C) :=
    ContDiffOn.clm_inverse (𝕜 := ℝ) (𝕜' := ℝ)
      ((contDiff_dualSteinCLM (n := n)).comp (contDiff_predClosedLoopF A C)).contDiffOn
      (fun L hL ↦ isInvertible_dualSteinCLM (mem_predStabilizingGains_iff_isSchurStable.mp hL))
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (fun L : Matrix n p ℝ ↦ Qw + L * Rv * Lᵀ) :=
    contDiff_const.add (contDiff_matrix_mul (contDiff_matrix_mul contDiff_id contDiff_const)
      (contDiff_matrix_transpose contDiff_id))
  exact hclm.clm_apply hQ.contDiffOn

/-- Smoothness ($C^\infty$) of $W_o(L)$ on $\mathcal{S}$. -/
theorem contDiffOn_obsGramian [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (obsGramian A C) (stabilizingGains A C) := by
  have heq : Set.EqOn (obsGramian A C)
      (fun L ↦ (steinCLM (closedLoopF A C L)).inverse ((C * A)ᵀ * (C * A)))
      (stabilizingGains A C) := fun L hL ↦ by
    dsimp only
    rw [obsGramian_def, steinCLM_inverse_apply (mem_stabilizingGains_iff_isSchurStable.mp hL)]
  refine ContDiffOn.congr ?_ heq
  have hclm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun L : Matrix n p ℝ ↦ (steinCLM (closedLoopF A C L)).inverse)
      (stabilizingGains A C) :=
    ContDiffOn.clm_inverse (𝕜 := ℝ) (𝕜' := ℝ)
      ((contDiff_dualSteinCLM (n := n)).comp
        (contDiff_matrix_transpose (contDiff_closedLoopF A C))).contDiffOn
      (fun L hL ↦ isInvertible_steinCLM (mem_stabilizingGains_iff_isSchurStable.mp hL))
  exact hclm.clm_apply contDiffOn_const

/-- Smoothness ($C^\infty$) of $X_o(L)$ on $\tilde{\mathcal{S}}$. -/
theorem contDiffOn_predObsGramian [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (predObsGramian A C) (predStabilizingGains A C) := by
  have heq : Set.EqOn (predObsGramian A C)
      (fun L ↦ (steinCLM (predClosedLoopF A C L)).inverse (Cᵀ * C))
      (predStabilizingGains A C) := fun L hL ↦ by
    dsimp only
    rw [predObsGramian_def,
      steinCLM_inverse_apply (mem_predStabilizingGains_iff_isSchurStable.mp hL)]
  refine ContDiffOn.congr ?_ heq
  have hclm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun L : Matrix n p ℝ ↦ (steinCLM (predClosedLoopF A C L)).inverse)
      (predStabilizingGains A C) :=
    ContDiffOn.clm_inverse (𝕜 := ℝ) (𝕜' := ℝ)
      ((contDiff_dualSteinCLM (n := n)).comp
        (contDiff_matrix_transpose (contDiff_predClosedLoopF A C))).contDiffOn
      (fun L hL ↦ isInvertible_steinCLM (mem_predStabilizingGains_iff_isSchurStable.mp hL))
  exact hclm.clm_apply contDiffOn_const

/-- Smoothness ($C^\infty$) of $K(L)$ on $\mathcal{S}$. -/
theorem contDiffOn_crossCov [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (crossCov A C Qw Rv) (stabilizingGains A C) := by
  have heq : crossCov A C Qw Rv = fun L ↦
      closedLoopF A C L * steadyStateErrorCov A C Qw Rv L * Aᵀ * Cᵀ +
        (1 - L * C) * Qw * Cᵀ - L * Rv := funext (crossCov_def A C Qw Rv)
  rw [heq]
  have hF := (contDiff_closedLoopF A C).contDiffOn (s := stabilizingGains A C)
  have hP := contDiffOn_steadyStateErrorCov A C Qw Rv
  have hid : ContDiffOn ℝ (⊤ : ℕ∞) (fun L : Matrix n p ℝ ↦ L) (stabilizingGains A C) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun L : Matrix n p ℝ ↦ L)).contDiffOn
  have hILC : ContDiffOn ℝ (⊤ : ℕ∞) (fun L : Matrix n p ℝ ↦ 1 - L * C) (stabilizingGains A C) :=
    (contDiff_const.sub (contDiff_matrix_mul contDiff_id contDiff_const)).contDiffOn
  exact ((contDiffOn_matrix_mul
    (contDiffOn_matrix_mul (contDiffOn_matrix_mul hF hP) contDiffOn_const)
    contDiffOn_const).add (contDiffOn_matrix_mul (contDiffOn_matrix_mul hILC contDiffOn_const)
    contDiffOn_const)).sub (contDiffOn_matrix_mul hid contDiffOn_const)

/-- Smoothness ($C^\infty$) of $J_{\mathrm{innov}}(L)$ on $\mathcal{S}$. -/
theorem contDiffOn_innovLoss [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (innovLoss A C Qw Rv) (stabilizingGains A C) := by
  have heq : innovLoss A C Qw Rv = fun L ↦
      matrixTraceCLM p ((C * A) * steadyStateErrorCov A C Qw Rv L * (C * A)ᵀ +
        C * Qw * Cᵀ + Rv) := by
    ext L
    simp only [matrixTraceCLM_apply, innovLoss_def, innovCov_def, aPrioriErrorCov_def,
      Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [heq]
  have hP := contDiffOn_steadyStateErrorCov A C Qw Rv
  exact (matrixTraceCLM p).contDiff.comp_contDiffOn
    (((contDiffOn_matrix_mul (contDiffOn_matrix_mul contDiffOn_const hP) contDiffOn_const).add
      contDiffOn_const).add contDiffOn_const)

/-- Smoothness ($C^\infty$) of $J_{\mathrm{pred}}(L)$ on $\tilde{\mathcal{S}}$. -/
theorem contDiffOn_predLoss [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (predLoss A C Qw Rv) (predStabilizingGains A C) := by
  have heq : predLoss A C Qw Rv = fun L ↦
      matrixTraceCLM p (C * predSteadyStateErrorCov A C Qw Rv L * Cᵀ + Rv) := by
    ext L
    simp only [matrixTraceCLM_apply, predLoss_def]
  rw [heq]
  exact (matrixTraceCLM p).contDiff.comp_contDiffOn
    ((contDiffOn_matrix_mul (contDiffOn_matrix_mul contDiffOn_const
      (contDiffOn_predSteadyStateErrorCov A C Qw Rv)) contDiffOn_const).add contDiffOn_const)

end OpennessAndSmoothness

section GradientDerivation

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

omit [DecidableEq n] in
private lemma trace_eq_trace_transpose {a : Type*} [Fintype a] (M : Matrix a a ℝ) :
    Mᵀ.trace = M.trace := by
  simp [Matrix.trace]

omit [DecidableEq n] in
private lemma real_inner_matrix_smul_right {a b : Type*} [Fintype a] [Fintype b]
    (c : ℝ) (G X : Matrix a b ℝ) : inner ℝ G (c • X) = c * inner ℝ G X := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring

omit [DecidableEq n] in
private lemma real_inner_matrix_smul_left {a b : Type*} [Fintype a] [Fintype b]
    (c : ℝ) (G X : Matrix a b ℝ) : inner ℝ (c • G) X = c * inner ℝ G X := by
  rw [real_inner_comm, real_inner_matrix_smul_right, real_inner_comm]

/-- Exact Fréchet differential of $F(L) = (I - L C) A$: $dF(\Delta L) = -\Delta L C A$. -/
lemma hasFDerivAt_closedLoopF (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) :
    HasFDerivAt (closedLoopF A C)
      ({ toFun := fun ΔL ↦ -ΔL * C * A
         map_add' := fun X Y ↦ by simp [Matrix.add_mul, add_comm]
         map_smul' := fun r X ↦ by
           change -(r • X) * C * A = r • (-X * C * A)
           simp [Matrix.smul_mul]
         cont := by fun_prop } : Matrix n p ℝ →L[ℝ] Matrix n n ℝ) L := by
  have heq : closedLoopF A C = fun X : Matrix n p ℝ ↦ (-X * C * A) + A := by
    ext X i j
    simp [Matrix.add_mul, add_comm, sub_eq_add_neg]
  rw [heq]
  exact (ContinuousLinearMap.hasFDerivAt
    ({ toFun := fun ΔL ↦ -ΔL * C * A
       map_add' := fun X Y ↦ by simp [Matrix.add_mul, add_comm]
       map_smul' := fun r X ↦ by
         change -(r • X) * C * A = r • (-X * C * A)
         simp [Matrix.smul_mul]
       cont := by fun_prop } : Matrix n p ℝ →L[ℝ] Matrix n n ℝ)).add_const A

/-- Exact Fréchet differential of $Q_\eta(L)$ (`\eqref{eq:Q_eta_def}`):
$dQ_\eta(\Delta L) = -(\Delta L) C Q_w (I - L C)^\top - (I - L C) Q_w C^\top (\Delta L)^\top +
(\Delta L) R_v L^\top + L R_v (\Delta L)^\top$. -/
lemma hasFDerivAt_effectiveNoiseCov (C : Matrix p n ℝ) (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ)
    (L : Matrix n p ℝ) :
    HasFDerivAt (effectiveNoiseCov C Qw Rv)
      ({ toFun := fun ΔL ↦
           (-ΔL * C) * Qw * (1 - L * C)ᵀ + (1 - L * C) * Qw * (-ΔL * C)ᵀ +
             (ΔL * Rv * Lᵀ + L * Rv * ΔLᵀ)
         map_add' := fun X Y ↦ by
           ext i j
           simp [Matrix.add_mul, Matrix.mul_add]
           ring
         map_smul' := fun r X ↦ by
           change (-(r • X) * C) * Qw * (1 - L * C)ᵀ +
               (1 - L * C) * Qw * (-(r • X) * C)ᵀ +
               ((r • X) * Rv * Lᵀ + L * Rv * (r • X)ᵀ) =
             r • ((-X * C) * Qw * (1 - L * C)ᵀ + (1 - L * C) * Qw * (-X * C)ᵀ +
               (X * Rv * Lᵀ + L * Rv * Xᵀ))
           ext i j
           simp [Matrix.smul_mul, Matrix.mul_smul]
           ring
         cont := by
           let f : Matrix n p ℝ → Matrix n n ℝ := fun ΔL ↦
             (-ΔL * C) * Qw * (1 - L * C)ᵀ + (1 - L * C) * Qw * (-ΔL * C)ᵀ +
               (ΔL * Rv * Lᵀ + L * Rv * ΔLᵀ)
           change Continuous f
           dsimp only [f]
           fun_prop } : Matrix n p ℝ →L[ℝ] Matrix n n ℝ) L := by
  have heq : effectiveNoiseCov C Qw Rv =
      fun X : Matrix n p ℝ ↦ (1 - X * C) * Qw * (1 - X * C)ᵀ + X * Rv * Xᵀ :=
    funext (effectiveNoiseCov_def C Qw Rv)
  rw [heq]
  let g₁ : Matrix n p ℝ → Matrix n n ℝ := fun X ↦ 1 - X * C
  have hg₁ : HasFDerivAt g₁
      ({ toFun := fun ΔL ↦ -ΔL * C
         map_add' := fun X Y ↦ by simp [Matrix.add_mul, add_comm]
         map_smul' := fun r X ↦ by
           change -(r • X) * C = r • (-X * C)
           simp [Matrix.smul_mul]
         cont := by fun_prop } : Matrix n p ℝ →L[ℝ] Matrix n n ℝ) L := by
    have hm : HasFDerivAt (fun X : Matrix n p ℝ ↦ X * C)
        ((matrixMulCLM n p n).flip C) L := ((matrixMulCLM n p n).flip C).hasFDerivAt
    refine ((hasFDerivAt_const (1 : Matrix n n ℝ) L).sub hm).congr_fderiv ?_
    ext ΔL i j
    change (0 - ((matrixMulCLM n p n).flip C) ΔL) i j = (-ΔL * C) i j
    simp
  have hg₁T : HasFDerivAt (fun X ↦ (g₁ X)ᵀ)
      ((matrixTransposeCLM n n).comp _) L := (matrixTransposeCLM n n).hasFDerivAt.comp L hg₁
  have hQ₁ : HasFDerivAt (fun X ↦ g₁ X * Qw)
      (((matrixMulCLM n n n).flip Qw).comp _) L :=
    ((matrixMulCLM n n n).flip Qw).hasFDerivAt.comp L hg₁
  have hpart1 := hasFDerivAt_matrix_mul hQ₁ hg₁T
  have hL₁ : HasFDerivAt (fun X : Matrix n p ℝ ↦ X * Rv)
      ((matrixMulCLM n p p).flip Rv) L := ((matrixMulCLM n p p).flip Rv).hasFDerivAt
  have hLT : HasFDerivAt (fun X ↦ Xᵀ)
      (matrixTransposeCLM n p) L := (matrixTransposeCLM n p).hasFDerivAt
  have hpart2 := hasFDerivAt_matrix_mul hL₁ hLT
  refine (hpart1.add hpart2).congr_fderiv ?_
  ext ΔL
  have hadd : ∀ (f g : Matrix n p ℝ →L[ℝ] Matrix n n ℝ) (x : Matrix n p ℝ),
      (f + g) x = f x + g x := fun _ _ _ ↦ rfl
  erw [hadd, hadd, hadd]

/-- Differential Stein equation (`\eqref{eq:diff_lyap_main}`) for $P(L)$ at $L \in \mathcal{S}$:
$dP(\Delta L) - F(L) (dP(\Delta L)) F(L)^\top =
(dF(\Delta L)) P(L) F(L)^\top + F(L) P(L) (dF(\Delta L))^\top + dQ_\eta(\Delta L)$. -/
theorem fderiv_steadyStateErrorCov_stein_eq [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} {L : Matrix n p ℝ}
    (hL : L ∈ stabilizingGains A C) (ΔL : Matrix n p ℝ) :
    let F := closedLoopF A C L
    let P := steadyStateErrorCov A C Qw Rv L
    let dP := fderiv ℝ (steadyStateErrorCov A C Qw Rv) L ΔL
    let dF := fderiv ℝ (closedLoopF A C) L ΔL
    let dQ := fderiv ℝ (effectiveNoiseCov C Qw Rv) L ΔL
    dP - F * dP * Fᵀ = dF * P * Fᵀ + F * P * dFᵀ + dQ := by
  have hopen := isOpen_stabilizingGains A C
  have hP_diff : DifferentiableAt ℝ (steadyStateErrorCov A C Qw Rv) L :=
    ((contDiffOn_steadyStateErrorCov A C Qw Rv L hL).differentiableWithinAt
      (by simp)).differentiableAt (hopen.mem_nhds hL)
  have hF_diff : DifferentiableAt ℝ (closedLoopF A C) L :=
    (contDiff_closedLoopF A C).differentiable (by simp) L
  have hQ_diff : DifferentiableAt ℝ (effectiveNoiseCov C Qw Rv) L :=
    (contDiff_effectiveNoiseCov C Qw Rv).differentiable (by simp) L
  have heq : (fun X : Matrix n p ℝ ↦
      steadyStateErrorCov A C Qw Rv X -
        closedLoopF A C X * steadyStateErrorCov A C Qw Rv X * (closedLoopF A C X)ᵀ) =ᶠ[𝓝 L]
      effectiveNoiseCov C Qw Rv := by
    filter_upwards [hopen.mem_nhds hL] with X hX
    nth_rw 1 [steadyStateErrorCov_eq Qw Rv hX]
    abel
  have hFT_diff : DifferentiableAt ℝ (fun X ↦ (closedLoopF A C X)ᵀ) L :=
    (matrixTransposeCLM n n).differentiableAt.comp L hF_diff
  have hFPFT : HasFDerivAt
      (fun X ↦ closedLoopF A C X * steadyStateErrorCov A C Qw Rv X * (closedLoopF A C X)ᵀ)
      _ L :=
    hasFDerivAt_matrix_mul
      (hasFDerivAt_matrix_mul hF_diff.hasFDerivAt hP_diff.hasFDerivAt)
      hFT_diff.hasFDerivAt
  have hLHS : HasFDerivAt
      (fun X ↦ steadyStateErrorCov A C Qw Rv X -
        closedLoopF A C X * steadyStateErrorCov A C Qw Rv X * (closedLoopF A C X)ᵀ)
      _ L := hP_diff.hasFDerivAt.sub hFPFT
  have hdiff_sub : fderiv ℝ (fun X ↦ steadyStateErrorCov A C Qw Rv X -
      closedLoopF A C X * steadyStateErrorCov A C Qw Rv X * (closedLoopF A C X)ᵀ) L ΔL =
      fderiv ℝ (steadyStateErrorCov A C Qw Rv) L ΔL -
        ((fderiv ℝ (closedLoopF A C) L ΔL * steadyStateErrorCov A C Qw Rv L +
          closedLoopF A C L * fderiv ℝ (steadyStateErrorCov A C Qw Rv) L ΔL) *
            (closedLoopF A C L)ᵀ +
          closedLoopF A C L * steadyStateErrorCov A C Qw Rv L *
            (fderiv ℝ (closedLoopF A C) L ΔL)ᵀ) := by
    have hsub : ∀ (f g : Matrix n p ℝ →L[ℝ] Matrix n n ℝ) (x : Matrix n p ℝ),
        (f - g) x = f x - g x := fun _ _ _ ↦ rfl
    have hadd : ∀ (f g : Matrix n p ℝ →L[ℝ] Matrix n n ℝ) (x : Matrix n p ℝ),
        (f + g) x = f x + g x := fun _ _ _ ↦ rfl
    have hFT_fderiv : fderiv ℝ (fun X ↦ (closedLoopF A C X)ᵀ) L =
        (matrixTransposeCLM n n).comp (fderiv ℝ (closedLoopF A C) L) :=
      ((matrixTransposeCLM n n).hasFDerivAt.comp L hF_diff.hasFDerivAt).fderiv
    have h1 := congrArg (fun T ↦ T ΔL) hLHS.fderiv
    refine h1.trans ?_
    erw [hsub, hadd, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR_apply,
      hadd, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.compL_apply,
      hF_diff.hasFDerivAt.fderiv, hP_diff.hasFDerivAt.fderiv, hFT_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, matrixMulCLM_apply, matrixMulCLM_apply,
      matrixMulCLM_apply, matrixMulCLM_apply, matrixTransposeCLM_apply]
    simp only [Matrix.mul_assoc]
    rfl
  rw [heq.fderiv_eq (𝕜 := ℝ), hQ_diff.hasFDerivAt.fderiv] at hdiff_sub
  dsimp only
  rw [hdiff_sub]
  simp only [Matrix.add_mul, sub_add_eq_sub_sub]
  abel

/-- Continuous linear map $\Delta L \mapsto dF(\Delta L) P F^\top + F P dF(\Delta L)^\top +
dQ_\eta(\Delta L)$ forming the right-hand side of the differential Stein equation. -/
def steinRHSCLM (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L : Matrix n p ℝ) : Matrix n p ℝ →L[ℝ] Matrix n n ℝ :=
  let F := closedLoopF A C L
  let P := steadyStateErrorCov A C Qw Rv L
  ((matrixMulCLM n n n).flip (P * Fᵀ)).comp (fderiv ℝ (closedLoopF A C) L) +
    (matrixMulCLM n n n (F * P)).comp
      ((matrixTransposeCLM n n).comp (fderiv ℝ (closedLoopF A C) L)) +
    fderiv ℝ (effectiveNoiseCov C Qw Rv) L

@[simp]
lemma steinRHSCLM_apply (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ)
    (Rv : Matrix p p ℝ) (L ΔL : Matrix n p ℝ) :
    steinRHSCLM A C Qw Rv L ΔL =
      fderiv ℝ (closedLoopF A C) L ΔL * steadyStateErrorCov A C Qw Rv L * (closedLoopF A C L)ᵀ +
        closedLoopF A C L * steadyStateErrorCov A C Qw Rv L *
          (fderiv ℝ (closedLoopF A C) L ΔL)ᵀ +
        fderiv ℝ (effectiveNoiseCov C Qw Rv) L ΔL := by
  unfold steinRHSCLM
  simp [ContinuousLinearMap.comp_apply, matrixMulCLM_apply, matrixTransposeCLM_apply,
    Matrix.mul_assoc]

/-- Exact Fréchet differential of $P(L)$ at $L \in \mathcal{S}$, given by the Stein series
$\sum_{k=0}^\infty F(L)^k \bigl(dF(\Delta L) P F^\top + F P dF(\Delta L)^\top +
dQ_\eta(\Delta L)\bigr) (F(L)^\top)^k$. -/
theorem hasFDerivAt_steadyStateErrorCov [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) {L : Matrix n p ℝ}
    (hL : L ∈ stabilizingGains A C) :
    HasFDerivAt (steadyStateErrorCov A C Qw Rv)
      ((dualSteinCLM (closedLoopF A C L)).inverse.comp (steinRHSCLM A C Qw Rv L)) L := by
  have hP_diff : DifferentiableAt ℝ (steadyStateErrorCov A C Qw Rv) L :=
    ((contDiffOn_steadyStateErrorCov A C Qw Rv L hL).differentiableWithinAt
      (by simp)).differentiableAt ((isOpen_stabilizingGains A C).mem_nhds hL)
  refine hP_diff.hasFDerivAt.congr_fderiv ?_
  have hF : (closedLoopF A C L).IsSchurStable := mem_stabilizingGains_iff_isSchurStable.mp hL
  ext1 ΔL
  simp only [ContinuousLinearMap.comp_apply, dualSteinCLM_inverse_apply hF,
    steinRHSCLM_apply]
  apply hF.transpose.eq_steinSeries_of_steinLinearMap_eq
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
  exact fderiv_steadyStateErrorCov_stein_eq A C hL ΔL

/-- Exact Fréchet differential of $J_{\mathrm{innov}}(L)$ (`\eqref{eq:dJ_final_form_main}`):
$dJ_{\mathrm{innov}}(L)(\Delta L) =
\mathrm{Tr}\bigl(W_o(L)(dF(\Delta L) P(L) F(L)^\top + F(L) P(L) dF(\Delta L)^\top +
dQ_\eta(\Delta L))\bigr)$. -/
theorem hasFDerivAt_innovLoss [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) {L : Matrix n p ℝ}
    (hL : L ∈ stabilizingGains A C) :
    HasFDerivAt (innovLoss A C Qw Rv)
      ((matrixTraceCLM n).comp
        ((matrixMulCLM n n n (obsGramian A C L)).comp (steinRHSCLM A C Qw Rv L))) L := by
  classical
  have hP_fderiv := hasFDerivAt_steadyStateErrorCov A C Qw Rv hL
  let L_aff : Matrix n n ℝ →L[ℝ] ℝ :=
    (matrixTraceCLM p).comp
      (((matrixMulCLM p n p).flip (C * A)ᵀ).comp (matrixMulCLM p n n (C * A)))
  have hlin : HasFDerivAt
      (fun X : Matrix n n ℝ ↦
        matrixTraceCLM p ((C * A) * X * (C * A)ᵀ + C * Qw * Cᵀ + Rv))
      L_aff (steadyStateErrorCov A C Qw Rv L) := by
    have heq_aff :
        (fun X : Matrix n n ℝ ↦
          matrixTraceCLM p ((C * A) * X * (C * A)ᵀ + C * Qw * Cᵀ + Rv)) =
        fun X ↦ L_aff X + matrixTraceCLM p (C * Qw * Cᵀ + Rv) := by
      ext X
      simp [L_aff, Matrix.mul_assoc, add_assoc]
    rw [heq_aff]
    exact L_aff.hasFDerivAt.add_const _
  have hcomp := hlin.comp L hP_fderiv
  have heq : innovLoss A C Qw Rv = fun X ↦
      matrixTraceCLM p ((C * A) * steadyStateErrorCov A C Qw Rv X * (C * A)ᵀ +
        C * Qw * Cᵀ + Rv) := by
    ext X
    simp only [matrixTraceCLM_apply, innovLoss_def, innovCov_def, aPrioriErrorCov_def,
      Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [heq]
  refine hcomp.congr_fderiv ?_
  ext ΔL
  have hF : (closedLoopF A C L).IsSchurStable := mem_stabilizingGains_iff_isSchurStable.mp hL
  set dP := fderiv ℝ (steadyStateErrorCov A C Qw Rv) L ΔL
  have hdP_eq :
      (dualSteinCLM (closedLoopF A C L)).inverse (steinRHSCLM A C Qw Rv L ΔL) = dP := by
    have h1 := congrArg (fun T ↦ T ΔL) hP_fderiv.fderiv
    simpa [dP] using h1.symm
  change ((C * A) *
      (dualSteinCLM (closedLoopF A C L)).inverse (steinRHSCLM A C Qw Rv L ΔL) *
      (C * A)ᵀ).trace =
    (obsGramian A C L * steinRHSCLM A C Qw Rv L ΔL).trace
  rw [hdP_eq, steinRHSCLM_apply]
  have htr1 : ((C * A) * dP * (C * A)ᵀ).trace = (((C * A)ᵀ * (C * A)) * dP).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hWo := obsGramian_eq hL
  have hM : (C * A)ᵀ * (C * A) =
      obsGramian A C L - (closedLoopF A C L)ᵀ * obsGramian A C L * closedLoopF A C L :=
    eq_sub_of_add_eq' hWo.symm
  have htr2 : ((closedLoopF A C L)ᵀ * obsGramian A C L * closedLoopF A C L * dP).trace =
      (obsGramian A C L * (closedLoopF A C L * dP * (closedLoopF A C L)ᵀ)).trace := by
    calc ((closedLoopF A C L)ᵀ * obsGramian A C L * closedLoopF A C L * dP).trace
        = ((closedLoopF A C L)ᵀ * (obsGramian A C L * closedLoopF A C L * dP)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((obsGramian A C L * closedLoopF A C L * dP) * (closedLoopF A C L)ᵀ).trace :=
            Matrix.trace_mul_comm _ _
      _ = (obsGramian A C L * (closedLoopF A C L * dP * (closedLoopF A C L)ᵀ)).trace := by
            simp only [Matrix.mul_assoc]
  rw [htr1, hM, Matrix.sub_mul, Matrix.trace_sub, htr2, ← Matrix.trace_sub, ← Matrix.mul_sub]
  congr 1
  exact congrArg (obsGramian A C L * ·) (fderiv_steadyStateErrorCov_stein_eq A C hL ΔL)

/-- **Frobenius gradient formula for the innovations loss**:
$\nabla_L J_{\mathrm{innov}}(L) = -2 W_o(L) \bigl(F(L) P(L) A^\top C^\top +
(I - L C) Q_w C^\top - L R_v\bigr)$. -/
theorem hasGradientAt_innovLoss_formula [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hQw : Qw.IsSymm) (hRv : Rv.IsSymm)
    {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) :
    HasGradientAt (innovLoss A C Qw Rv)
      (-2 • (obsGramian A C L *
        (closedLoopF A C L * steadyStateErrorCov A C Qw Rv L * Aᵀ * Cᵀ +
          (1 - L * C) * Qw * Cᵀ - L * Rv))) L := by
  rw [Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM]
  refine (hasFDerivAt_innovLoss A C Qw Rv hL).congr_fderiv ?_
  ext ΔL
  have hWo : (obsGramian A C L).IsSymm := isSymm_obsGramian hL
  have hP : (steadyStateErrorCov A C Qw Rv L).IsSymm := isSymm_steadyStateErrorCov hQw hRv hL
  set W := obsGramian A C L
  set F := closedLoopF A C L
  set P := steadyStateErrorCov A C Qw Rv L
  set M := 1 - L * C
  have hdF : fderiv ℝ (closedLoopF A C) L ΔL = -ΔL * C * A := by
    rw [(hasFDerivAt_closedLoopF A C L).fderiv]; rfl
  have hdQ : fderiv ℝ (effectiveNoiseCov C Qw Rv) L ΔL =
      (-ΔL * C) * Qw * Mᵀ + M * Qw * (-ΔL * C)ᵀ + (ΔL * Rv * Lᵀ + L * Rv * ΔLᵀ) := by
    rw [(hasFDerivAt_effectiveNoiseCov C Qw Rv L).fderiv]; rfl
  simp only [ContinuousLinearMap.comp_apply, matrixMulCLM_apply, matrixTraceCLM_apply,
    steinRHSCLM_apply, hdF, hdQ, Matrix.frobeniusInnerCLM_apply,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial]
  have ht1 : (W * ((-ΔL * C * A) * P * Fᵀ)).trace = -(C * A * P * Fᵀ * W * ΔL).trace := by
    calc (W * ((-ΔL * C * A) * P * Fᵀ)).trace
        = (-((W * ΔL) * (C * A * P * Fᵀ))).trace := by
            congr 1; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -((W * ΔL) * (C * A * P * Fᵀ)).trace := Matrix.trace_neg _
      _ = -(C * A * P * Fᵀ * W * ΔL).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have ht2 : (W * (F * P * (-ΔL * C * A)ᵀ)).trace = -(C * A * P * Fᵀ * W * ΔL).trace := by
    rw [← trace_eq_trace_transpose (W * (F * P * (-ΔL * C * A)ᵀ))]
    calc (W * (F * P * (-ΔL * C * A)ᵀ))ᵀ.trace
        = (-ΔL * C * A * P * Fᵀ * W).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, hWo.eq,
              Matrix.mul_assoc]
      _ = (W * ((-ΔL * C * A) * P * Fᵀ)).trace := by
            rw [Matrix.trace_mul_comm]
      _ = -(C * A * P * Fᵀ * W * ΔL).trace := ht1
  have ht3 : (W * ((-ΔL * C) * Qw * Mᵀ)).trace = -(C * Qw * Mᵀ * W * ΔL).trace := by
    calc (W * ((-ΔL * C) * Qw * Mᵀ)).trace
        = (-((W * ΔL) * (C * Qw * Mᵀ))).trace := by
            congr 1; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -((W * ΔL) * (C * Qw * Mᵀ)).trace := Matrix.trace_neg _
      _ = -(C * Qw * Mᵀ * W * ΔL).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have ht4 : (W * (M * Qw * (-ΔL * C)ᵀ)).trace = -(C * Qw * Mᵀ * W * ΔL).trace := by
    rw [← trace_eq_trace_transpose (W * (M * Qw * (-ΔL * C)ᵀ))]
    calc (W * (M * Qw * (-ΔL * C)ᵀ))ᵀ.trace
        = (-ΔL * C * Qw * Mᵀ * W).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQw.eq, hWo.eq,
              Matrix.mul_assoc]
      _ = (W * ((-ΔL * C) * Qw * Mᵀ)).trace := by
            rw [Matrix.trace_mul_comm]
      _ = -(C * Qw * Mᵀ * W * ΔL).trace := ht3
  have ht5 : (W * (ΔL * Rv * Lᵀ)).trace = (Rv * Lᵀ * W * ΔL).trace := by
    calc (W * (ΔL * Rv * Lᵀ)).trace
        = ((W * ΔL) * (Rv * Lᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (Rv * Lᵀ * W * ΔL).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have ht6 : (W * (L * Rv * ΔLᵀ)).trace = (Rv * Lᵀ * W * ΔL).trace := by
    rw [← trace_eq_trace_transpose (W * (L * Rv * ΔLᵀ))]
    calc (W * (L * Rv * ΔLᵀ))ᵀ.trace
        = (ΔL * Rv * Lᵀ * W).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hRv.eq, hWo.eq,
              Matrix.mul_assoc]
      _ = (W * (ΔL * Rv * Lᵀ)).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (Rv * Lᵀ * W * ΔL).trace := ht5
  have hLHS :
      (W * (((-ΔL * C * A) * P * Fᵀ + F * P * (-ΔL * C * A)ᵀ) +
        ((-ΔL * C) * Qw * Mᵀ + M * Qw * (-ΔL * C)ᵀ + (ΔL * Rv * Lᵀ + L * Rv * ΔLᵀ)))).trace =
      -2 * (C * A * P * Fᵀ * W * ΔL).trace - 2 * (C * Qw * Mᵀ * W * ΔL).trace +
        2 * (Rv * Lᵀ * W * ΔL).trace := by
    simp only [Matrix.mul_add, Matrix.trace_add, ht1, ht2, ht3, ht4, ht5, ht6]
    ring
  have hRHS :
      (-2 • (W * (F * P * Aᵀ * Cᵀ + M * Qw * Cᵀ - L * Rv)))ᵀ =
      -2 • (C * A * P * Fᵀ * W + C * Qw * Mᵀ * W - Rv * Lᵀ * W) := by
    simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_transpose, hWo.eq, hP.eq, hQw.eq, hRv.eq,
      Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
  rw [hLHS, hRHS]
  simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_add]
  ring

/-- **Gradient theorem for the innovations loss**:
for $L \in \mathcal{S}$, $\nabla_L J_{\mathrm{innov}}(L) = -2 W_o(L) K(L)$. -/
theorem hasGradientAt_innovLoss [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hQw : Qw.IsSymm) (hRv : Rv.IsSymm)
    {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) :
    HasGradientAt (innovLoss A C Qw Rv) (-2 • (obsGramian A C L * crossCov A C Qw Rv L)) L := by
  rw [crossCov_def]
  exact hasGradientAt_innovLoss_formula A C hQw hRv hL

/-- Explicit Frobenius gradient identity $\nabla_L J_{\mathrm{innov}}(L) = -2 W_o(L) K(L)$
for $L \in \mathcal{S}$. -/
theorem gradient_innovLoss_eq [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hQw : Qw.IsSymm) (hRv : Rv.IsSymm)
    {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) :
    gradient (innovLoss A C Qw Rv) L = -2 • (obsGramian A C L * crossCov A C Qw Rv L) :=
  (hasGradientAt_innovLoss A C hQw hRv hL).gradient

/-- Second-order gradient derivative at any stationary point $L_{\mathrm{KF}} \in \mathcal{S}$
with $K(L_{\mathrm{KF}}) = 0$ (Section 4):
$\nabla^2 J_{\mathrm{innov}}(L_{\mathrm{KF}})[\Delta L] = -2 W_o(L_{\mathrm{KF}}) D_K(\Delta L)$. -/
theorem fderiv_gradient_innovLoss_of_crossCov_eq_zero [Nonempty n] (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hQw : Qw.IsSymm) (hRv : Rv.IsSymm) {Lkf : Matrix n p ℝ}
    (hLkf : Lkf ∈ stabilizingGains A C) (hK : crossCov A C Qw Rv Lkf = 0)
    (ΔL : Matrix n p ℝ) :
    fderiv ℝ (gradient (innovLoss A C Qw Rv)) Lkf ΔL =
      -2 • (obsGramian A C Lkf * fderiv ℝ (crossCov A C Qw Rv) Lkf ΔL) := by
  have hopen := isOpen_stabilizingGains A C
  have hWo_diff : DifferentiableAt ℝ (obsGramian A C) Lkf :=
    ((contDiffOn_obsGramian A C Lkf hLkf).differentiableWithinAt (by simp)).differentiableAt
      (hopen.mem_nhds hLkf)
  have hK_diff : DifferentiableAt ℝ (crossCov A C Qw Rv) Lkf :=
    ((contDiffOn_crossCov A C Qw Rv Lkf hLkf).differentiableWithinAt (by simp)).differentiableAt
      (hopen.mem_nhds hLkf)
  have hprod := (hasFDerivAt_matrix_mul hWo_diff.hasFDerivAt hK_diff.hasFDerivAt).const_smul
    (-2 : ℝ)
  have hev : gradient (innovLoss A C Qw Rv) =ᶠ[𝓝 Lkf]
      ((-2 : ℝ) • fun L ↦ obsGramian A C L * crossCov A C Qw Rv L) := by
    filter_upwards [hopen.mem_nhds hLkf] with L hL
    rw [gradient_innovLoss_eq A C hQw hRv hL]
    simp only [Pi.smul_apply, neg_smul, neg_inj]
    rw [← Int.cast_smul_eq_zsmul ℝ 2]
    norm_num
  have hderiv := (hprod.congr_of_eventuallyEq hev).fderiv
  have h1 := congrArg (fun T ↦ T ΔL) hderiv
  refine h1.trans ?_
  have hsmul : ∀ (c : ℝ) (f : Matrix n p ℝ →L[ℝ] Matrix n p ℝ) (x : Matrix n p ℝ),
      (c • f) x = c • f x := fun _ _ _ ↦ rfl
  have hadd : ∀ (f g : Matrix n p ℝ →L[ℝ] Matrix n p ℝ) (x : Matrix n p ℝ),
      (f + g) x = f x + g x := fun _ _ _ ↦ rfl
  erw [hsmul, hadd, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR_apply,
    matrixMulCLM_apply, matrixMulCLM_apply, hK, Matrix.mul_zero, zero_add]
  simp only [neg_smul, neg_inj]
  rw [← Int.cast_smul_eq_zsmul ℝ 2]
  norm_num

/-- Second-order Taylor remainder of $J_{\mathrm{innov}}$ at any stationary point
$L_{\mathrm{KF}} \in \mathcal{S}$ with $K(L_{\mathrm{KF}}) = 0$ (Section 4):
$J_{\mathrm{innov}}(L) - J_{\mathrm{innov}}(L_{\mathrm{KF}}) -
\langle -W_o(L_{\mathrm{KF}}) D_K(L - L_{\mathrm{KF}}), L - L_{\mathrm{KF}} \rangle_F =
o(\|L - L_{\mathrm{KF}}\|_F^2)$. -/
theorem isLittleO_innovLoss_sub_quad [Nonempty n] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hQw : Qw.IsSymm) (hRv : Rv.IsSymm)
    {Lkf : Matrix n p ℝ} (hLkf : Lkf ∈ stabilizingGains A C)
    (hK : crossCov A C Qw Rv Lkf = 0) :
    Asymptotics.IsLittleO (𝓝 Lkf)
      (fun L ↦ innovLoss A C Qw Rv L - innovLoss A C Qw Rv Lkf -
        inner ℝ (-(obsGramian A C Lkf * fderiv ℝ (crossCov A C Qw Rv) Lkf (L - Lkf)))
          (L - Lkf))
      (fun L ↦ ‖L - Lkf‖ ^ 2) := by
  set J := innovLoss A C Qw Rv
  have hopen := isOpen_stabilizingGains A C
  have hJ_c2 : ContDiffAt ℝ 2 J Lkf :=
    ((contDiffOn_innovLoss A C Qw Rv).contDiffAt (hopen.mem_nhds hLkf)).of_le (by simp)
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ J) Lkf :=
    (hJ_c2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hgrad_diff : DifferentiableAt ℝ (gradient J) Lkf := by
    have hev : gradient J =ᶠ[𝓝 Lkf]
        ((-2 : ℝ) • fun L ↦ obsGramian A C L * crossCov A C Qw Rv L) := by
      filter_upwards [hopen.mem_nhds hLkf] with L hL
      rw [gradient_innovLoss_eq A C hQw hRv hL]
      simp only [Pi.smul_apply, neg_smul, neg_inj]
      rw [← Int.cast_smul_eq_zsmul ℝ 2]
      norm_num
    have hWo_diff : DifferentiableAt ℝ (obsGramian A C) Lkf :=
      ((contDiffOn_obsGramian A C Lkf hLkf).differentiableWithinAt (by simp)).differentiableAt
        (hopen.mem_nhds hLkf)
    have hK_diff : DifferentiableAt ℝ (crossCov A C Qw Rv) Lkf :=
      ((contDiffOn_crossCov A C Qw Rv Lkf hLkf).differentiableWithinAt (by simp)).differentiableAt
        (hopen.mem_nhds hLkf)
    exact (((hasFDerivAt_matrix_mul hWo_diff.hasFDerivAt hK_diff.hasFDerivAt).const_smul
      (-2 : ℝ)).congr_of_eventuallyEq hev).differentiableAt
  have hgrad_Lkf : gradient J Lkf = 0 := by
    rw [gradient_innovLoss_eq A C hQw hRv hLkf, hK, Matrix.mul_zero, smul_zero]
  let H : Matrix n p ℝ →L[ℝ] Matrix n p ℝ :=
    -((matrixMulCLM n n p (obsGramian A C Lkf)).comp (fderiv ℝ (crossCov A C Qw Rv) Lkf))
  have hH_fderiv_grad : ∀ U : Matrix n p ℝ,
      fderiv ℝ (gradient J) Lkf U = (2 : ℝ) • H U := by
    intro U
    rw [fderiv_gradient_innovLoss_of_crossCov_eq_zero A C hQw hRv hLkf hK U]
    ext i j
    simp [H]
  have h2_symm : ∀ U V : Matrix n p ℝ,
      fderiv ℝ (fderiv ℝ J) Lkf U V = fderiv ℝ (fderiv ℝ J) Lkf V U := by
    have hev : ∀ᶠ Y in 𝓝 Lkf, HasFDerivAt J (fderiv ℝ J Y) Y := by
      filter_upwards [hopen.mem_nhds hLkf] with Y hY
      exact ((contDiffOn_innovLoss A C Qw Rv Y hY).differentiableWithinAt
        (by simp)).differentiableAt (hopen.mem_nhds hY) |>.hasFDerivAt
    exact second_derivative_symmetric_of_eventually_of_real hev hf'_diff.hasFDerivAt
  have h2_inner : ∀ U V : Matrix n p ℝ,
      fderiv ℝ (fderiv ℝ J) Lkf U V = (2 : ℝ) * inner ℝ (H U) V := by
    intro U V
    have hev : (fun Y ↦ fderiv ℝ J Y V) =ᶠ[𝓝 Lkf]
        fun Y ↦ Matrix.frobeniusInnerCLM V (gradient J Y) := by
      filter_upwards [hopen.mem_nhds hLkf] with Y hY
      have hY_diff : DifferentiableAt ℝ J Y :=
        ((contDiffOn_innovLoss A C Qw Rv Y hY).differentiableWithinAt
          (by simp)).differentiableAt (hopen.mem_nhds hY)
      have hgf := Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mp
        (Matrix.hasGradientAt_of_differentiableAt hY_diff)
      rw [hgf.fderiv, Matrix.frobeniusInnerCLM_apply, Matrix.frobeniusInnerCLM_apply,
        real_inner_comm]
    have hd1 : HasFDerivAt (fun Y ↦ fderiv ℝ J Y V)
        ((ContinuousLinearMap.apply ℝ ℝ V).comp (fderiv ℝ (fderiv ℝ J) Lkf)) Lkf :=
      (ContinuousLinearMap.apply ℝ ℝ V).hasFDerivAt.comp Lkf hf'_diff.hasFDerivAt
    have hd2 : HasFDerivAt (fun Y ↦ Matrix.frobeniusInnerCLM V (gradient J Y))
        ((Matrix.frobeniusInnerCLM V).comp (fderiv ℝ (gradient J) Lkf)) Lkf :=
      (Matrix.frobeniusInnerCLM V).hasFDerivAt.comp Lkf hgrad_diff.hasFDerivAt
    have heq_fderiv := (hev.fderiv_eq (𝕜 := ℝ)).symm.trans hd1.fderiv |>.symm.trans hd2.fderiv
    have hval := congrArg (fun T ↦ T U) heq_fderiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      Matrix.frobeniusInnerCLM_apply, hH_fderiv_grad U] at hval
    rw [real_inner_comm, hval, real_inner_matrix_smul_right]
  have hH_symm : ∀ U V : Matrix n p ℝ, inner ℝ (H U) V = inner ℝ U (H V) := by
    intro U V
    have hs := h2_symm U V
    rw [h2_inner U V, h2_inner V U] at hs
    linarith [real_inner_comm (H V) U]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen Lkf hLkf
  let g : Matrix n p ℝ → ℝ := fun L ↦ J L - inner ℝ (H (L - Lkf)) (L - Lkf)
  let g' : Matrix n p ℝ → Matrix n p ℝ →L[ℝ] ℝ :=
    fun L ↦ Matrix.frobeniusInnerCLM (gradient J L - fderiv ℝ (gradient J) Lkf (L - Lkf))
  have hg_fderiv : ∀ L ∈ Metric.ball Lkf r, HasFDerivAt g (g' L) L := by
    intro L hL_ball
    have hL : L ∈ stabilizingGains A C := hball hL_ball
    have hL_diff : DifferentiableAt ℝ J L :=
      ((contDiffOn_innovLoss A C Qw Rv L hL).differentiableWithinAt
        (by simp)).differentiableAt (hopen.mem_nhds hL)
    have hJ_fderiv : HasFDerivAt J (Matrix.frobeniusInnerCLM (gradient J L)) L :=
      Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mp
        (Matrix.hasGradientAt_of_differentiableAt hL_diff)
    have hsub_fderiv : HasFDerivAt (fun Y : Matrix n p ℝ ↦ Y - Lkf)
        (ContinuousLinearMap.id ℝ (Matrix n p ℝ)) L :=
      (hasFDerivAt_id L).sub_const Lkf
    have hquad_fderiv : HasFDerivAt (fun Y : Matrix n p ℝ ↦ inner ℝ (H (Y - Lkf)) (Y - Lkf))
        (Matrix.frobeniusInnerCLM (fderiv ℝ (gradient J) Lkf (L - Lkf))) L := by
      refine ((H.hasFDerivAt.comp L hsub_fderiv).inner ℝ hsub_fderiv).congr_fderiv ?_
      ext v
      rw [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply]
      change inner ℝ (H (L - Lkf)) v + inner ℝ (H v) (L - Lkf) =
        Matrix.frobeniusInnerCLM (fderiv ℝ (gradient J) Lkf (L - Lkf)) v
      rw [Matrix.frobeniusInnerCLM_apply, hH_fderiv_grad (L - Lkf), hH_symm v (L - Lkf),
        real_inner_matrix_smul_left, real_inner_comm v (H (L - Lkf))]
      ring
    refine (hJ_fderiv.sub hquad_fderiv).congr_fderiv ?_
    ext v
    dsimp only [g']
    change (Matrix.frobeniusInnerCLM (gradient J L)) v -
        (Matrix.frobeniusInnerCLM (fderiv ℝ (gradient J) Lkf (L - Lkf))) v =
      (Matrix.frobeniusInnerCLM (gradient J L - fderiv ℝ (gradient J) Lkf (L - Lkf))) v
    simp only [Matrix.frobeniusInnerCLM_apply, inner_sub_left]
  have hg'_littleO : g' =o[𝓝[Metric.ball Lkf r] Lkf] fun L ↦ ‖L - Lkf‖ ^ 1 := by
    have hgrad_o : (fun L ↦ gradient J L - gradient J Lkf - fderiv ℝ (gradient J) Lkf (L - Lkf))
        =o[𝓝 Lkf] fun L ↦ ‖L - Lkf‖ ^ 1 := by
      simpa only [pow_one] using
        (by convert hgrad_diff.hasFDerivAt.isLittleO.norm_right; rfl :
          (fun L ↦ gradient J L - gradient J Lkf - fderiv ℝ (gradient J) Lkf (L - Lkf))
            =o[𝓝 Lkf] fun L ↦ ‖L - Lkf‖)
    have hbound : Asymptotics.IsBigO (𝓝 Lkf) g'
        (fun L ↦ gradient J L - gradient J Lkf - fderiv ℝ (gradient J) Lkf (L - Lkf)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards with L
      rw [one_mul, hgrad_Lkf, sub_zero]
      refine @ContinuousLinearMap.opNorm_le_bound ℝ ℝ (Matrix n p ℝ) ℝ
        Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup _ _ _
        Matrix.frobeniusNormedSpace _ _ (g' L) _ (norm_nonneg _) fun ΔL ↦ ?_
      dsimp only [g']
      erw [Matrix.frobeniusInnerCLM_apply]
      change |inner ℝ (gradient J L - fderiv ℝ (gradient J) Lkf (L - Lkf)) ΔL| ≤
        @Norm.norm (Matrix n p ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm
          (gradient J L - fderiv ℝ (gradient J) Lkf (L - Lkf)) *
        @Norm.norm (Matrix n p ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm ΔL
      exact @norm_inner_le_norm ℝ (Matrix n p ℝ) _ _ _ _ ΔL
    exact (hbound.trans_isLittleO hgrad_o).mono nhdsWithin_le_nhds
  have hmain := (convex_ball Lkf r).isLittleO_pow_succ (n := 1) (Metric.mem_ball_self hr)
    (fun L hL ↦ (hg_fderiv L hL).hasFDerivWithinAt) hg'_littleO
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds Lkf hr)] at hmain
  refine hmain.congr_left fun L ↦ ?_
  simp only [g, H, sub_self, map_zero, inner_zero_right, sub_zero,
    neg_apply, ContinuousLinearMap.comp_apply, matrixMulCLM_apply]
  ring

end GradientDerivation

end Papers.arxiv_2507_14354
