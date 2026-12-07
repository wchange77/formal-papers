module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix G. Jones, Gideon Simpson, "Iterate
   Averaging, the Kalman Filter, and 3DVAR for Linear Inverse Problem", arXiv:2110.03045,
   https://arxiv.org/abs/2110.03045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03045.FilterAlgebra
public import Papers.arxiv_2110_03045.HilbertScaleEquiv
public import Papers.arxiv_2110_03045.OperatorCalculus

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# General Infinite-Dimensional 3DVAR Setup, Filter Identities, and Bias Decay (`Section 4.1`)

Analysis of iterate-averaged 3DVAR in separable infinite-dimensional real Hilbert spaces under
`Assumption 1`, establishing:
* The operator gain $\mathcal{K} = \alpha^{-1} \Sigma^{1/2} r_{1,\alpha}(B^* B) B^*$ and
  exact bias-variance filter representations (`Lemma 2.7`),
* Auxiliary source existence (`\eqref{e:auxbias}`) and squared bias decay
  (`Proposition 4.1`).

Variance decay (`Proposition 4.2`) and total MSE convergence (`Theorem 1.6`) are proved in
`Papers.arxiv_2110_03045.General3DVARConvergence`.

## Main declarations

* `Papers.arxiv_2110_03045.AssumptionOne`: `Assumption 1` on the prior covariance
  $\Sigma$, forward operator $A : X \toL[\mathbb{R}] Y$, Hilbert-scale equivalence constant $C > 1$
  and exponent $\nu > 0$, and initial error $u_0 - u^\dagger \in \mathrm{Dom}(\Sigma^{-s/2})$
  for $0 \le s \le \nu + 2$.
* `Papers.arxiv_2110_03045.AssumptionOne.threeDVarGain`: the 3DVAR gain operator
  $\mathcal{K} : Y \toL[\mathbb{R}] X$ satisfying
  $(\Sigma A^* A + \alpha I)\mathcal{K} = \Sigma A^*$.
* `Papers.arxiv_2110_03045.AssumptionOne.threeDVarBiasTerm_eq`: Lemma 2.7 (`\eqref{e:bias2}`).
* `Papers.arxiv_2110_03045.AssumptionOne.threeDVarVarTerm_eq`: Lemma 2.7 (`\eqref{e:var2}`).
* `Papers.arxiv_2110_03045.AssumptionOne.exists_auxBias_sol`: existence of $z_0 \in X$ solving
  `\eqref{e:auxbias}` when $1 \le s \le \nu + 2$.
* `Papers.arxiv_2110_03045.AssumptionOne.general3DVar_bias_norm_sq_le_of_auxBias`,
  `Papers.arxiv_2110_03045.AssumptionOne.general3DVar_bias_norm_sq_le`: Proposition 4.1.

## Source correspondence

Corresponds to Assumption 1 (`\label{a1}`, lines 200--220), Lemma 2.7 (`\label{l:avgident2}`,
lines 576--607), and Proposition 4.1 (`\label{p:generalbias}`, lines 758--790) of
`main.tex` (`arXiv:2110.03045`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_03045

section General3DVAR

/-- **Assumption 1**: infinite-dimensional linear inverse problem setup for 3DVAR.
* `bX` is an orthonormal eigenbasis of the trace-class positive-definite self-adjoint prior
  covariance $\Sigma$ with eigenvalues $\sigma_i > 0$ and $\sum_i \sigma_i < \infty$.
* $A : X \toL[\mathbb{R}] Y$ is a compact forward operator satisfying the Hilbert-scale norm
  equivalence $C^{-1} \|x\|_\nu \le \|A x\| \le C \|x\|_\nu$ (`\eqref{e:Hscale}`) with $C > 1$
  and $\nu > 0$.
* The initial error $u_0 - u^\dagger$ satisfies $u_0 - u^\dagger \in \mathrm{Dom}(\Sigma^{-s/2})$
  for $0 \le s \le \nu + 2$ (`\eqref{e:datacond}`). -/
structure AssumptionOne {ιX X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (bX : HilbertBasis ιX ℝ X) (σ : ιX → ℝ) (A : X →L[ℝ] Y)
    (α γ C ν s : ℝ) (u₀ u_true : X) : Prop where
  alpha_pos : 0 < α
  gamma_nonneg : 0 ≤ γ
  C_gt_one : 1 < C
  nu_pos : 0 < ν
  s_nonneg : 0 ≤ s
  s_le : s ≤ ν + 2
  sigma_pos : ∀ i, 0 < σ i
  sigma_summable : Summable σ
  A_compact : IsCompactOperator A
  A_scale_lower : ∀ x : X, C⁻¹ * bX.hilbertScaleNorm σ (ν / 2) x ≤ ‖A x‖
  A_scale_upper : ∀ x : X, ‖A x‖ ≤ C * bX.hilbertScaleNorm σ (ν / 2) x
  init_mem_scale : bX.MemHilbertScale σ (-s / 2) (u₀ - u_true)

namespace AssumptionOne

variable {ιX X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {bX : HilbertBasis ιX ℝ X} {σ : ιX → ℝ} {A : X →L[ℝ] Y}
  {α γ C ν s : ℝ} {u₀ u_true : X}

/-- Upper bound $\Lambda_\Sigma := \sum_i \sigma_i$ on the eigenvalues of the trace-class
operator $\Sigma$. -/
noncomputable def traceSigma (_h : AssumptionOne bX σ A α γ C ν s u₀ u_true) : ℝ :=
  ∑' i, σ i

theorem sigma_le_traceSigma (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) (i : ιX) :
    σ i ≤ h.traceSigma :=
  h.sigma_summable.le_tsum i fun _ _ ↦ (h.sigma_pos _).le

theorem traceSigma_nonneg (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    0 ≤ h.traceSigma :=
  tsum_nonneg fun i ↦ (h.sigma_pos i).le

theorem bddAbove_abs_sigma (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    BddAbove (Set.range fun i ↦ |σ i|) :=
  HilbertBasis.bddAbove_abs_of_forall_le fun i ↦ by
    rw [abs_of_nonneg (h.sigma_pos i).le]
    exact h.sigma_le_traceSigma i

/-- The prior covariance operator $\Sigma = \mathrm{diag}(\sigma_i)$ in the eigenbasis `bX`. -/
noncomputable def covOp (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) : X →L[ℝ] X :=
  bX.diagonalCLM σ h.bddAbove_abs_sigma

/-- The square root $\Sigma^{1/2}$ of the prior covariance operator. -/
noncomputable def covSqrtOp (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) : X →L[ℝ] X :=
  rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (1 / 2) (by norm_num)

/-- Definitional unfolding of `covSqrtOp`. -/
theorem covSqrtOp_def (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    h.covSqrtOp =
      rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (1 / 2) (by norm_num) := rfl

/-- The whitened forward operator $B = A \Sigma^{1/2} : X \toL[\mathbb{R}] Y$ (`\eqref{e:Bdef}`). -/
noncomputable def whitenedOp (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) : X →L[ℝ] Y :=
  A.comp h.covSqrtOp

theorem covSqrtOp_isSelfAdjoint (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    IsSelfAdjoint h.covSqrtOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  rw [covSqrtOp, rpowOp_def]
  exact bX.inner_diagonalCLM_symm _ _ x y

theorem covSqrtOp_comp_covSqrtOp (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    h.covSqrtOp.comp h.covSqrtOp = h.covOp := by
  have hc := rpowOp_comp_rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)
  have hc' :
      rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (1 / 2 + 1 / 2)
        (by norm_num) =
      rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma 1 zero_le_one := by
    congr 1
    norm_num
  rw [covSqrtOp, hc, hc', rpowOp_one, covOp]

theorem whitenedOp_isCompact (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    IsCompactOperator h.whitenedOp :=
  h.A_compact.comp_clm h.covSqrtOp

theorem gramOp_isCompact (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    IsCompactOperator (h.whitenedOp.adjoint.comp h.whitenedOp) :=
  isCompactOperator_adjoint_comp h.whitenedOp h.whitenedOp_isCompact

theorem gramOp_isSelfAdjoint (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    IsSelfAdjoint (h.whitenedOp.adjoint.comp h.whitenedOp) :=
  isSelfAdjoint_adjoint_comp h.whitenedOp

theorem gramOp_pos (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) (x : X) :
    0 ≤ ⟪(h.whitenedOp.adjoint.comp h.whitenedOp) x, x⟫ :=
  inner_adjoint_comp_self_nonneg h.whitenedOp x

/-- Eigenvector index set of $B^* B = (A \Sigma^{1/2})^* (A \Sigma^{1/2})$. -/
noncomputable def gramIndexSet (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) : Set X :=
  Classical.choose (exists_hilbertBasis_diagonalCLM
    (h.whitenedOp.adjoint.comp h.whitenedOp) h.gramOp_isCompact
    h.gramOp_isSelfAdjoint h.gramOp_pos)

/-- Spectral decomposition of $B^* B = (A \Sigma^{1/2})^* (A \Sigma^{1/2})$. -/
noncomputable def gramEigenbasis (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    HilbertBasis h.gramIndexSet ℝ X :=
  (Classical.choose_spec (exists_hilbertBasis_diagonalCLM
    (h.whitenedOp.adjoint.comp h.whitenedOp) h.gramOp_isCompact
    h.gramOp_isSelfAdjoint h.gramOp_pos)).choose

/-- Eigenvalues $\mu_j \ge 0$ of $B^* B$ in `gramEigenbasis`. -/
noncomputable def gramEigval (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    h.gramIndexSet → ℝ :=
  (Classical.choose_spec (Classical.choose_spec (exists_hilbertBasis_diagonalCLM
    (h.whitenedOp.adjoint.comp h.whitenedOp) h.gramOp_isCompact
    h.gramOp_isSelfAdjoint h.gramOp_pos))).choose

theorem gramEigval_nonneg (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) (j : h.gramIndexSet) :
    0 ≤ h.gramEigval j :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_hilbertBasis_diagonalCLM (h.whitenedOp.adjoint.comp h.whitenedOp)
      h.gramOp_isCompact h.gramOp_isSelfAdjoint h.gramOp_pos)))).2.1 j

theorem gramEigval_le_opNorm (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) (j : h.gramIndexSet) :
    h.gramEigval j ≤ ‖h.whitenedOp.adjoint.comp h.whitenedOp‖ :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_hilbertBasis_diagonalCLM (h.whitenedOp.adjoint.comp h.whitenedOp)
      h.gramOp_isCompact h.gramOp_isSelfAdjoint h.gramOp_pos)))).2.2.1 j

theorem bddAbove_abs_gramEigval (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    BddAbove (Set.range fun j ↦ |h.gramEigval j|) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_hilbertBasis_diagonalCLM (h.whitenedOp.adjoint.comp h.whitenedOp)
      h.gramOp_isCompact h.gramOp_isSelfAdjoint h.gramOp_pos)))).choose

theorem gramOp_eq_diagonalCLM (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    h.whitenedOp.adjoint.comp h.whitenedOp =
      h.gramEigenbasis.diagonalCLM h.gramEigval h.bddAbove_abs_gramEigval :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_hilbertBasis_diagonalCLM (h.whitenedOp.adjoint.comp h.whitenedOp)
      h.gramOp_isCompact h.gramOp_isSelfAdjoint h.gramOp_pos)))).2.2.2

/-- The $\theta = 1$ Hilbert-scale norm equivalence between $\Sigma$ and $B^* B$ deduced from
`Assumption 1` (`\eqref{e:Hscale}`). -/
theorem gram_scale_one_equiv (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) (x : X) :
    C⁻¹ * bX.hilbertScaleNorm σ ((1 + ν) / 2) x ≤
        h.gramEigenbasis.hilbertScaleNorm h.gramEigval (1 / 2) x ∧
      h.gramEigenbasis.hilbertScaleNorm h.gramEigval (1 / 2) x ≤
        C * bX.hilbertScaleNorm σ ((1 + ν) / 2) x := by
  have hB_sq :
      (h.gramEigenbasis.hilbertScaleNorm h.gramEigval (1 / 2) x) ^ 2 = ‖h.whitenedOp x‖ ^ 2 := by
    rw [h.gramEigenbasis.hilbertScaleNorm_sq h.gramEigval_nonneg]
    have h2 : (fun j ↦ h.gramEigval j ^ (2 * ((1 : ℝ) / 2)) * (h.gramEigenbasis.repr x j) ^ 2) =
        fun j ↦ h.gramEigval j * (h.gramEigenbasis.repr x j) ^ 2 := by
      ext j; norm_num
    rw [h2,
      ← h.gramEigenbasis.inner_diagonalCLM_self_eq_tsum h.gramEigval h.bddAbove_abs_gramEigval x,
      ← h.gramOp_eq_diagonalCLM, inner_adjoint_comp_self_eq_norm_sq]
  have hB_eq : h.gramEigenbasis.hilbertScaleNorm h.gramEigval (1 / 2) x = ‖A (h.covSqrtOp x)‖ := by
    have h1 := congrArg Real.sqrt hB_sq
    rwa [Real.sqrt_sq (h.gramEigenbasis.hilbertScaleNorm_nonneg _ _ _),
      Real.sqrt_sq (norm_nonneg _)] at h1
  have hX_eq : bX.hilbertScaleNorm σ (ν / 2) (h.covSqrtOp x) =
      bX.hilbertScaleNorm σ ((1 + ν) / 2) x := by
    rw [covSqrtOp,
      hilbertScaleNorm_rpowOp_apply bX σ h.sigma_pos h.bddAbove_abs_sigma (by norm_num)]
    congr 1; ring
  rw [hB_eq, ← hX_eq]
  exact ⟨h.A_scale_lower (h.covSqrtOp x), h.A_scale_upper (h.covSqrtOp x)⟩

/-- **3DVAR gain operator** $\mathcal{K} = \alpha^{-1} \Sigma^{1/2} r_{1,\alpha}(B^* B) B^* :
Y \toL[\mathbb{R}] X$ (`\eqref{e:3DVAR}`, Lemma 2.7). -/
noncomputable def threeDVarGain (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) : Y →L[ℝ] X :=
  α⁻¹ • (h.covSqrtOp.comp
    ((rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg 1 α h.alpha_pos).comp
      h.whitenedOp.adjoint))

theorem whitenedOp_adjoint (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    h.whitenedOp.adjoint = h.covSqrtOp.comp A.adjoint := by
  ext z
  apply ext_inner_left ℝ
  intro w
  simp only [whitenedOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [← ContinuousLinearMap.adjoint_inner_right A (h.covSqrtOp w) z]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h.covSqrtOp_isSelfAdjoint w
    (A.adjoint z)

/-- Resolvent identity $(\Sigma A^* A + \alpha I)\mathcal{K} = \Sigma A^*$ confirming that
`threeDVarGain` satisfies the 3DVAR equation `\eqref{e:3DVAR}`. -/
theorem covOp_mul_adjoint_mul_add_smul_comp_threeDVarGain
    (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) :
    (h.covOp.comp (A.adjoint.comp A) + α • ContinuousLinearMap.id ℝ X).comp h.threeDVarGain =
      h.covOp.comp A.adjoint := by
  ext y
  have hB_adj : h.whitenedOp.adjoint = h.covSqrtOp.comp A.adjoint := h.whitenedOp_adjoint
  have hres := rFilterOp_one_comp_add_eq_smul h.gramEigenbasis h.gramEigval
    h.gramEigval_nonneg h.bddAbove_abs_gramEigval α h.alpha_pos
  have happ_res := congrArg (fun L : X →L[ℝ] X ↦ L (h.whitenedOp.adjoint y)) hres
  have hleft :
      (h.covOp.comp (A.adjoint.comp A) + α • ContinuousLinearMap.id ℝ X) (h.threeDVarGain y) =
        α⁻¹ • h.covSqrtOp (((α • ContinuousLinearMap.id ℝ X +
          h.gramEigenbasis.diagonalCLM h.gramEigval h.bddAbove_abs_gramEigval)
          ((rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg 1 α h.alpha_pos)
            (h.whitenedOp.adjoint y)))) := by
    rw [← h.gramOp_eq_diagonalCLM, ← h.covSqrtOp_comp_covSqrtOp, hB_adj]
    simp only [threeDVarGain, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul, whitenedOp]
    rw [add_comm (h.covSqrtOp (h.covSqrtOp _))]
    change α⁻¹ • (α • h.covSqrtOp ((rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg
      1 α h.alpha_pos) (h.whitenedOp.adjoint y)) + h.covSqrtOp (h.covSqrtOp (A.adjoint (A
        (h.covSqrtOp ((rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg 1 α
          h.alpha_pos) (h.whitenedOp.adjoint y))))))) = _
    rw [hB_adj, ContinuousLinearMap.comp_apply]
  have hcomm :
      (α • ContinuousLinearMap.id ℝ X +
        h.gramEigenbasis.diagonalCLM h.gramEigval h.bddAbove_abs_gramEigval).comp
        (rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg 1 α h.alpha_pos) =
      (rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg 1 α h.alpha_pos).comp
        (α • ContinuousLinearMap.id ℝ X +
          h.gramEigenbasis.diagonalCLM h.gramEigval h.bddAbove_abs_gramEigval) := by
    ext u
    apply h.gramEigenbasis.repr.injective
    ext j
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      rFilterOp_def, HilbertBasis.repr_diagonalCLM_apply]
    ring
  have happ_comm := congrArg (fun L : X →L[ℝ] X ↦ L (h.whitenedOp.adjoint y)) hcomm
  simp only [ContinuousLinearMap.comp_apply] at happ_comm happ_res
  rw [ContinuousLinearMap.comp_apply, hleft, happ_comm, happ_res, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul, inv_mul_cancel₀ h.alpha_pos.ne',
    one_smul, ← h.covSqrtOp_comp_covSqrtOp, ContinuousLinearMap.comp_apply, hB_adj]
  rfl

/-- Intertwining identity
$(I - \mathcal{K} A) \Sigma^{1/2} u = \Sigma^{1/2} r_{1,\alpha}(B^* B) u$. -/
theorem id_sub_threeDVarGain_comp_apply (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) (u : X) :
    (ContinuousLinearMap.id ℝ X - h.threeDVarGain.comp A) (h.covSqrtOp u) =
      h.covSqrtOp
        ((rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg 1 α h.alpha_pos) u) := by
  have hspec :
      u - α⁻¹ • (rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg 1 α h.alpha_pos)
        ((h.whitenedOp.adjoint.comp h.whitenedOp) u) =
      (rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg 1 α h.alpha_pos) u := by
    apply h.gramEigenbasis.repr.injective
    ext j
    have hpos : α + h.gramEigval j ≠ 0 := by linarith [h.gramEigval_nonneg j, h.alpha_pos]
    rw [h.gramOp_eq_diagonalCLM]
    simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, rFilterOp_def, HilbertBasis.repr_diagonalCLM_apply]
    rw [rFilter_def, pow_one]
    field_simp [hpos, h.alpha_pos.ne']
    ring
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    threeDVarGain, smul_apply]
  have hB : h.whitenedOp.adjoint (A (h.covSqrtOp u)) =
      (h.whitenedOp.adjoint.comp h.whitenedOp) u := rfl
  rw [hB, ← map_smul, ← map_sub, hspec]

theorem id_sub_threeDVarGain_pow_apply (h : AssumptionOne bX σ A α γ C ν s u₀ u_true)
    (k : ℕ) (w : X) :
    ((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ k)
      (h.covSqrtOp w) =
      h.covSqrtOp
        ((rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg k α h.alpha_pos) w) := by
  induction k with
  | zero =>
    simp [rFilterOp_zero]
  | succ m ihm =>
    rw [pow_succ']
    have hstep :
        ((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) *
          (LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ m)
          (h.covSqrtOp w) =
        (ContinuousLinearMap.id ℝ X - h.threeDVarGain.comp A)
          (((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ m)
            (h.covSqrtOp w)) := rfl
    rw [hstep, ihm, h.id_sub_threeDVarGain_comp_apply]
    have hc :
        (rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg 1 α h.alpha_pos)
          ((rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg m α h.alpha_pos) w) =
        (rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg (m + 1) α h.alpha_pos) w := by
      apply h.gramEigenbasis.repr.injective
      ext j
      simp only [rFilterOp_def, HilbertBasis.repr_diagonalCLM_apply, rFilter_succ, rFilter_zero]
      ring
    rw [hc]

private theorem covSqrtOp_bias_identity (h : AssumptionOne bX σ A α γ C ν s u₀ u_true)
    (w₀ : X) (n : ℕ) :
    threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (h.covSqrtOp w₀) n =
      (α / (n : ℝ)) • h.covSqrtOp
        ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α h.alpha_pos) w₀) := by
  by_cases hw₀_zero : w₀ = 0
  · subst hw₀_zero
    simp [threeDVarBiasTerm_def]
  · have hcov_ne : h.covSqrtOp w₀ ≠ 0 := by
      intro hzero
      apply hw₀_zero
      apply bX.repr.injective
      ext i
      have hi := congrArg (fun x : X ↦ bX.repr x i) hzero
      simp only [covSqrtOp, rpowOp_def, HilbertBasis.repr_diagonalCLM_apply, map_zero,
        lp.coeFn_zero, Pi.zero_apply, mul_eq_zero] at hi
      rcases hi with hpow | hw
      · exact absurd hpow (Real.rpow_pos_of_pos (h.sigma_pos i) _).ne'
      · simpa using hw
    let sigmaNegHalf : X →ₗ[ℝ] X :=
      (((‖h.covSqrtOp w₀‖ ^ 2)⁻¹ • (innerSL ℝ (h.covSqrtOp w₀)).toLinearMap)).smulRight w₀
    have hneg : sigmaNegHalf (h.covSqrtOp w₀) = w₀ := by
      simp only [sigmaNegHalf, LinearMap.smulRight_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
        inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hcov_ne)), one_smul]
    have hmain := threeDVarBiasTerm_eq_qFilter
      h.threeDVarGain.toLinearMap A.toLinearMap
      h.covSqrtOp.toLinearMap sigmaNegHalf
      (fun k ↦ (rFilterOp h.gramEigenbasis h.gramEigval
        h.gramEigval_nonneg k α h.alpha_pos).toLinearMap)
      (fun k ↦ (qFilterOp h.gramEigenbasis h.gramEigval
        h.gramEigval_nonneg k α h.alpha_pos).toLinearMap)
      α (h.covSqrtOp w₀) n
      (by
        rw [hneg]
        exact h.id_sub_threeDVarGain_comp_apply w₀)
      (fun k w ↦ by
        have h1 := h.id_sub_threeDVarGain_pow_apply k
          ((rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg 1 α h.alpha_pos) w)
        have hcomm :
            (rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg k α h.alpha_pos)
              ((rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg 1 α h.alpha_pos) w) =
            (rFilterOp h.gramEigenbasis h.gramEigval
              h.gramEigval_nonneg (k + 1) α h.alpha_pos) w := by
          apply h.gramEigenbasis.repr.injective
          ext j
          simp only [rFilterOp_def, HilbertBasis.repr_diagonalCLM_apply, rFilter_succ, rFilter_zero]
          ring
        simpa only [ContinuousLinearMap.coe_coe, hcomm] using h1)
      (fun w ↦ by
        have hs := sum_rFilterOp_eq_smul_qFilterOp
          h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α h.alpha_pos
        simpa only [ContinuousLinearMap.coe_coe, sum_apply, smul_apply] using
          congrArg (fun L : X →L[ℝ] X ↦ L w) hs)
    rw [hneg] at hmain
    exact hmain

/-- **Lemma 2.7 (`\label{l:avgident2}`, bias identity `\eqref{e:bias2}`)**:
when $u_0 - u^\dagger = \Sigma^{1/2} w_0$ (i.e. $w_0 = \Sigma^{-1/2}(u_0 - u^\dagger)$),
$$\bar{I}_n^{\mathrm{bias}} = \frac{\alpha}{n} \Sigma^{1/2} q_{n,\alpha}(B^* B) w_0.$$ -/
theorem threeDVarBiasTerm_eq (h : AssumptionOne bX σ A α γ C ν s u₀ u_true)
    (w₀ : X) (hw₀ : h.covSqrtOp w₀ = u₀ - u_true) (n : ℕ) :
    threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n =
      (α / (n : ℝ)) • h.covSqrtOp
        ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α h.alpha_pos) w₀) := by
  rw [← hw₀]
  exact h.covSqrtOp_bias_identity w₀ n

/-- **Lemma 2.7 (`\label{l:avgident2}`, variance identity `\eqref{e:var2}`)**:
$$\bar{I}_n^{\mathrm{var}} =
  \frac{1}{n} \sum_{j=1}^n \Sigma^{1/2} q_{n - j + 1, \alpha}(B^* B) B^* \eta_j.$$ -/
theorem threeDVarVarTerm_eq (h : AssumptionOne bX σ A α γ C ν s u₀ u_true)
    (η : ℕ → Y) (n : ℕ) :
    threeDVarVarTerm h.threeDVarGain.toLinearMap A.toLinearMap η n =
      ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n,
        h.covSqrtOp
          ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg (n - j) α h.alpha_pos)
            (h.whitenedOp.adjoint (η (j + 1)))) :=
  threeDVarVarTerm_eq_qFilter
    h.threeDVarGain.toLinearMap A.toLinearMap
    h.covSqrtOp.toLinearMap h.whitenedOp.adjoint.toLinearMap
    (fun k ↦ (rFilterOp h.gramEigenbasis h.gramEigval
      h.gramEigval_nonneg k α h.alpha_pos).toLinearMap)
    (fun k ↦ (qFilterOp h.gramEigenbasis h.gramEigval
      h.gramEigval_nonneg k α h.alpha_pos).toLinearMap)
    α h.alpha_pos.ne' η n
    (fun _ ↦ rfl)
    (fun k w ↦ by
      have h1 := h.id_sub_threeDVarGain_pow_apply k
        ((rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg 1 α h.alpha_pos) w)
      have hcomm :
          (rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg k α h.alpha_pos)
            ((rFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg 1 α h.alpha_pos) w) =
          (rFilterOp h.gramEigenbasis h.gramEigval
            h.gramEigval_nonneg (k + 1) α h.alpha_pos) w := by
        apply h.gramEigenbasis.repr.injective
        ext j
        simp only [rFilterOp_def, HilbertBasis.repr_diagonalCLM_apply, rFilter_succ, rFilter_zero]
        ring
      simpa only [ContinuousLinearMap.coe_coe, hcomm] using h1)
    (fun m w ↦ by
      have hs := sum_rFilterOp_eq_smul_qFilterOp
        h.gramEigenbasis h.gramEigval h.gramEigval_nonneg m α h.alpha_pos
      simpa only [ContinuousLinearMap.coe_coe, sum_apply, smul_apply] using
        congrArg (fun L : X →L[ℝ] X ↦ L w) hs)

/-- Strict positivity of every eigenvalue $\mu_j > 0$ of $B^* B$ under `Assumption 1`. -/
theorem gramEigval_pos (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) (j : h.gramIndexSet) :
    0 < h.gramEigval j :=
  pos_of_hilbertScale_one_equiv bX h.sigma_pos h.sigma_le_traceSigma
    h.gramEigenbasis h.gramEigval_nonneg h.C_gt_one h.nu_pos
    (fun x ↦ (h.gram_scale_one_equiv x).1) j

/-- **Proposition 2.3 under `Assumption 1`**: two-sided Hilbert-scale
equivalence between $\Sigma$ and $B^* B$ for all $\theta \in [-1, 1]$. -/
theorem hilbertScale_equiv (h : AssumptionOne bX σ A α γ C ν s u₀ u_true)
    {θ : ℝ} (hθ_lo : -1 ≤ θ) (hθ_hi : θ ≤ 1) :
    (∀ x : X, bX.MemHilbertScale σ (θ * (1 + ν) / 2) x ↔
      h.gramEigenbasis.MemHilbertScale h.gramEigval (θ / 2) x) ∧
    (∀ x : X, C⁻¹ * bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x ≤
      h.gramEigenbasis.hilbertScaleNorm h.gramEigval (θ / 2) x) ∧
    (∀ x : X, h.gramEigenbasis.hilbertScaleNorm h.gramEigval (θ / 2) x ≤
      C * bX.hilbertScaleNorm σ (θ * (1 + ν) / 2) x) :=
  hilbertScale_equiv_of_one bX h.sigma_pos h.sigma_le_traceSigma
    h.gramEigenbasis h.gramEigval_nonneg h.gramEigval_le_opNorm
    h.C_gt_one h.nu_pos
    (fun x ↦ (h.gram_scale_one_equiv x).1) (fun x ↦ (h.gram_scale_one_equiv x).2)
    hθ_lo hθ_hi

/-- Construct a vector in `H` from square-summable coordinates in a `HilbertBasis`. -/
noncomputable def ofCoords {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (f : ι → ℝ) (hf : Summable fun i ↦ (f i) ^ 2) : H :=
  b.repr.symm ⟨f, (memℓp_gen_iff (by norm_num)).mpr (hf.congr fun i ↦ by
    rw [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs])⟩

/-- Basis coordinate evaluation of `ofCoords`. -/
theorem repr_ofCoords {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (f : ι → ℝ) (hf : Summable fun i ↦ (f i) ^ 2) (i : ι) :
    b.repr (ofCoords b f hf) i = f i := by
  simp [ofCoords]

/-- Parseval squared norm of `ofCoords`. -/
theorem norm_sq_ofCoords {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (f : ι → ℝ) (hf : Summable fun i ↦ (f i) ^ 2) :
    ‖ofCoords b f hf‖ ^ 2 = ∑' i, (f i) ^ 2 := by
  have h1 := b.tsum_norm_sq_inner (ofCoords b f hf)
  have h2 : (fun i ↦ ‖⟪b i, ofCoords b f hf⟫‖ ^ 2) = fun i ↦ (f i) ^ 2 := by
    ext i
    rw [← b.repr_apply_apply, repr_ofCoords, Real.norm_eq_abs, sq_abs]
  rw [h2] at h1
  exact h1.symm

/-- Scalar multiplication homogeneity of `HilbertBasis.hilbertScaleNorm`. -/
theorem hilbertScaleNorm_smul {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (r c : ℝ) (x : H) :
    b.hilbertScaleNorm μ r (c • x) = |c| * b.hilbertScaleNorm μ r x := by
  have hsq : (b.hilbertScaleNorm μ r (c • x)) ^ 2 = (|c| * b.hilbertScaleNorm μ r x) ^ 2 := by
    rw [b.hilbertScaleNorm_sq hμ, mul_pow, b.hilbertScaleNorm_sq hμ, ← tsum_mul_left, sq_abs]
    refine tsum_congr fun i ↦ ?_
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (b.hilbertScaleNorm_nonneg _ _ _),
    Real.sqrt_sq (mul_nonneg (abs_nonneg _) (b.hilbertScaleNorm_nonneg _ _ _))] at h1

/-- Identification `b.hilbertScaleNorm μ r x = ‖rpowOp b μ hμ hbdd r hr x‖` for `r ≥ 0`. -/
theorem hilbertScaleNorm_eq_norm_rpowOp {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hbdd : BddAbove (Set.range fun i ↦ |μ i|)) {r : ℝ} (hr : 0 ≤ r) (x : H) :
    b.hilbertScaleNorm μ r x = ‖rpowOp b μ hμ hbdd r hr x‖ := by
  have hsq : (b.hilbertScaleNorm μ r x) ^ 2 = ‖rpowOp b μ hμ hbdd r hr x‖ ^ 2 := by
    rw [b.hilbertScaleNorm_sq hμ, ← b.tsum_norm_sq_inner (rpowOp b μ hμ hbdd r hr x)]
    refine tsum_congr fun i ↦ ?_
    rw [← b.repr_apply_apply, rpowOp_def, HilbertBasis.repr_diagonalCLM_apply, Real.norm_eq_abs,
      sq_abs, mul_pow, ← Real.rpow_natCast ((μ i) ^ r) 2, Nat.cast_ofNat,
      ← Real.rpow_mul (hμ i), mul_comm r 2]
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (b.hilbertScaleNorm_nonneg _ _ _), Real.sqrt_sq (norm_nonneg _)] at h1

/-- Quadratic triangle inequality `‖x + y‖_r^2 ≤ 2 ‖x‖_r^2 + 2 ‖y‖_r^2` for `r ≥ 0`. -/
theorem hilbertScaleNorm_add_sq_le_of_nonneg {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {M : ℝ} (hμM : ∀ i, μ i ≤ M) {r : ℝ} (hr : 0 ≤ r) (x y : H) :
    b.hilbertScaleNorm μ r (x + y) ^ 2 ≤
      2 * b.hilbertScaleNorm μ r x ^ 2 + 2 * b.hilbertScaleNorm μ r y ^ 2 := by
  have hM : 0 ≤ max 0 M := le_max_left 0 M
  have hsumm : ∀ z : H, Summable fun i ↦ (μ i) ^ (2 * r) * (b.repr z i) ^ 2 := fun z ↦ by
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (Real.rpow_nonneg (hμ i) _) (sq_nonneg _))
      (fun i ↦ ?_) ((b.summable_norm_sq_inner z).mul_left ((max 0 M) ^ (2 * r)))
    have hp : (μ i) ^ (2 * r) ≤ (max 0 M) ^ (2 * r) :=
      Real.rpow_le_rpow (hμ i) ((hμM i).trans (le_max_right 0 M)) (by linarith)
    have hrep : (b.repr z i) ^ 2 = ‖⟪b i, z⟫‖ ^ 2 := by
      rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hrep]
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  rw [b.hilbertScaleNorm_sq hμ, b.hilbertScaleNorm_sq hμ, b.hilbertScaleNorm_sq hμ,
    ← tsum_mul_left, ← tsum_mul_left, ← (hsumm x).mul_left 2 |>.tsum_add ((hsumm y).mul_left 2)]
  refine (hsumm (x + y)).tsum_le_tsum (fun i ↦ ?_)
    (((hsumm x).mul_left 2).add ((hsumm y).mul_left 2))
  simp only [map_add, lp.coeFn_add, Pi.add_apply]
  have hsq : (b.repr x i + b.repr y i) ^ 2 ≤ 2 * (b.repr x i) ^ 2 + 2 * (b.repr y i) ^ 2 := by
    nlinarith [sq_nonneg (b.repr x i - b.repr y i)]
  have hp0 : 0 ≤ (μ i) ^ (2 * r) := Real.rpow_nonneg (hμ i) _
  calc
    (μ i) ^ (2 * r) * (b.repr x i + b.repr y i) ^ 2
        ≤ (μ i) ^ (2 * r) * (2 * (b.repr x i) ^ 2 + 2 * (b.repr y i) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hp0
    _ = 2 * ((μ i) ^ (2 * r) * (b.repr x i) ^ 2) +
          2 * ((μ i) ^ (2 * r) * (b.repr y i) ^ 2) := by ring

/-- Existence and norm bound for the auxiliary bias source element $z_0 \in X$ solving
$\Sigma^{-1/2}(u_0 - u^\dagger) = (B^* B)^{\frac{s-1}{2(1+\nu)}} z_0$ (`\eqref{e:auxbias}`)
when $1 \le s \le \nu + 2$. -/
theorem exists_auxBias_sol (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) (hs1 : 1 ≤ s) :
    ∃ z₀ : X,
      h.covSqrtOp
          ((rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg
            h.bddAbove_abs_gramEigval ((s - 1) / (2 * (1 + ν)))
            (by have := h.nu_pos; positivity)) z₀) =
        u₀ - u_true ∧
      ‖z₀‖ ≤ C * bX.hilbertScaleNorm σ (-s / 2) (u₀ - u_true) := by
  have hC_pos : 0 < C := zero_lt_one.trans h.C_gt_one
  have hν_pos : 0 < ν := h.nu_pos
  set v₀ : X := u₀ - u_true
  let Λσ : ℝ := max 1 h.traceSigma
  have hΛσ1 : 1 ≤ Λσ := le_max_left 1 h.traceSigma
  have hσ_le : ∀ i, σ i ≤ Λσ := fun i ↦
    (h.sigma_le_traceSigma i).trans (le_max_right 1 h.traceSigma)
  have hw_summ : Summable fun i ↦ ((σ i) ^ (-1 / 2 : ℝ) * bX.repr v₀ i) ^ 2 := by
    have hinit : Summable fun i ↦ (σ i) ^ (-s) * (bX.repr v₀ i) ^ 2 := by
      have h0 := h.init_mem_scale
      rw [HilbertBasis.memHilbertScale_def] at h0
      refine h0.congr fun i ↦ ?_
      congr 2
      ring
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
      (hinit.mul_left (Λσ ^ (s - 1)))
    have hpow : (σ i) ^ (s - 1) ≤ Λσ ^ (s - 1) :=
      Real.rpow_le_rpow (h.sigma_pos i).le (hσ_le i) (by linarith)
    have hfac : ((σ i) ^ (-1 / 2 : ℝ) * bX.repr v₀ i) ^ 2 =
        (σ i) ^ (s - 1) * ((σ i) ^ (-s) * (bX.repr v₀ i) ^ 2) := by
      rw [mul_pow, ← Real.rpow_natCast ((σ i) ^ _) 2, Nat.cast_ofNat,
        ← Real.rpow_mul (h.sigma_pos i).le, ← mul_assoc, ← Real.rpow_add (h.sigma_pos i)]
      congr 2
      ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (Real.rpow_nonneg (h.sigma_pos i).le _) (sq_nonneg _))
  let w₀ : X := ofCoords bX (fun i ↦ (σ i) ^ (-1 / 2 : ℝ) * bX.repr v₀ i) hw_summ
  have hw₀_cov : h.covSqrtOp w₀ = v₀ := by
    apply bX.repr.injective
    ext i
    simp only [covSqrtOp, rpowOp_def, HilbertBasis.repr_diagonalCLM_apply]
    rw [repr_ofCoords, ← mul_assoc, ← Real.rpow_add (h.sigma_pos i)]
    norm_num
  have hw₀_scale : bX.MemHilbertScale σ (-(s - 1) / 2) w₀ ∧
      bX.hilbertScaleNorm σ (-(s - 1) / 2) w₀ = bX.hilbertScaleNorm σ (-s / 2) v₀ := by
    have hterm : (fun i ↦ (σ i) ^ (2 * (-(s - 1) / 2)) * (bX.repr w₀ i) ^ 2) =
        fun i ↦ (σ i) ^ (2 * (-s / 2)) * (bX.repr v₀ i) ^ 2 := by
      ext i
      rw [repr_ofCoords, mul_pow, ← Real.rpow_natCast ((σ i) ^ _) 2, Nat.cast_ofNat,
        ← Real.rpow_mul (h.sigma_pos i).le, ← mul_assoc, ← Real.rpow_add (h.sigma_pos i)]
      congr 2
      ring
    refine ⟨?_, ?_⟩
    · rw [HilbertBasis.memHilbertScale_def, hterm]
      exact h.init_mem_scale
    · rw [HilbertBasis.hilbertScaleNorm_def, HilbertBasis.hilbertScaleNorm_def, hterm]
  have hθ_lo : -1 ≤ -(s - 1) / (1 + ν) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [h.s_le]
  have hθ_hi : -(s - 1) / (1 + ν) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨hmem_eq, _, hnorm_hi⟩ := h.hilbertScale_equiv hθ_lo hθ_hi
  have hdiv_eq : -(s - 1) / (1 + ν) / 2 = -(s - 1) / (2 * (1 + ν)) := by
    rw [div_div, mul_comm (1 + ν) 2]
  have hdiv_eq' : -(s - 1) / (1 + ν) * (1 + ν) / 2 = -(s - 1) / 2 := by
    have h1ν : 1 + ν ≠ 0 := by linarith
    rw [div_mul_cancel₀ _ h1ν]
  have hw₀_B_mem : h.gramEigenbasis.MemHilbertScale h.gramEigval (-(s - 1) / (2 * (1 + ν))) w₀ := by
    rw [← hdiv_eq, ← hmem_eq, hdiv_eq']
    exact hw₀_scale.1
  have hz_summ : Summable fun j ↦
      ((h.gramEigval j) ^ (-(s - 1) / (2 * (1 + ν))) * h.gramEigenbasis.repr w₀ j) ^ 2 := by
    refine hw₀_B_mem.congr fun j ↦ ?_
    rw [mul_pow, ← Real.rpow_natCast ((h.gramEigval j) ^ _) 2, Nat.cast_ofNat,
      ← Real.rpow_mul (h.gramEigval_nonneg j)]
    congr 2
    ring
  let z₀ : X := ofCoords h.gramEigenbasis
    (fun j ↦ (h.gramEigval j) ^ (-(s - 1) / (2 * (1 + ν))) * h.gramEigenbasis.repr w₀ j) hz_summ
  refine ⟨z₀, ?_, ?_⟩
  · have hz₀_w₀ :
        (rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
          ((s - 1) / (2 * (1 + ν))) (by positivity)) z₀ = w₀ := by
      apply h.gramEigenbasis.repr.injective
      ext j
      simp only [rpowOp_def, HilbertBasis.repr_diagonalCLM_apply]
      rw [repr_ofCoords, ← mul_assoc, ← Real.rpow_add (h.gramEigval_pos j)]
      have hexp0 : (s - 1) / (2 * (1 + ν)) + -(s - 1) / (2 * (1 + ν)) = 0 := by ring
      rw [hexp0, Real.rpow_zero, one_mul]
    rw [hz₀_w₀, hw₀_cov]
  · have hz₀_norm : ‖z₀‖ =
        h.gramEigenbasis.hilbertScaleNorm h.gramEigval (-(s - 1) / (2 * (1 + ν))) w₀ := by
      have hsq : ‖z₀‖ ^ 2 =
          (h.gramEigenbasis.hilbertScaleNorm h.gramEigval (-(s - 1) / (2 * (1 + ν))) w₀) ^ 2 := by
        rw [norm_sq_ofCoords, h.gramEigenbasis.hilbertScaleNorm_sq h.gramEigval_nonneg]
        refine tsum_congr fun j ↦ ?_
        rw [mul_pow, ← Real.rpow_natCast ((h.gramEigval j) ^ _) 2, Nat.cast_ofNat,
          ← Real.rpow_mul (h.gramEigval_nonneg j)]
        congr 2
        ring
      have h1 := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (h.gramEigenbasis.hilbertScaleNorm_nonneg _ _ _)] at h1
    rw [hz₀_norm, ← hdiv_eq]
    have h2 := hnorm_hi w₀
    rw [hdiv_eq', hw₀_scale.2] at h2
    exact h2

/-- **Proposition 4.1 (`\label{p:generalbias}`, auxiliary-source form)**:
when $1 \le s \le \nu + 2$, $z_0 \in X$ satisfies
$\Sigma^{-1/2}(u_0 - u^\dagger) = (B^* B)^{\frac{s-1}{2(1+\nu)}} z_0$, and $t \in [0, \nu]$,
$$\|\bar{I}_n^{\mathrm{bias}}\|_t^2 \le
  C^2 \left(\frac{n}{\alpha}\right)^{-\frac{s+t}{1+\nu}} \|z_0\|^2.$$ -/
theorem general3DVar_bias_norm_sq_le_of_auxBias
    (h : AssumptionOne bX σ A α γ C ν s u₀ u_true) (hs1 : 1 ≤ s)
    {t : ℝ} (ht0 : 0 ≤ t) (htν : t ≤ ν)
    (z₀ : X)
    (hz₀ : h.covSqrtOp
      ((rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
        ((s - 1) / (2 * (1 + ν))) (by have := h.nu_pos; positivity)) z₀) =
      u₀ - u_true)
    {n : ℕ} (hn : 1 ≤ n) :
    bX.hilbertScaleNorm σ (t / 2)
        (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) ^ 2 ≤
      C ^ 2 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) * ‖z₀‖ ^ 2 := by
  have hC_pos : 0 < C := zero_lt_one.trans h.C_gt_one
  have hα_pos : 0 < α := h.alpha_pos
  have hν_pos : 0 < ν := h.nu_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let w₀ : X := rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg
    h.bddAbove_abs_gramEigval ((s - 1) / (2 * (1 + ν))) (by positivity) z₀
  rw [h.threeDVarBiasTerm_eq w₀ hz₀ n,
    hilbertScaleNorm_smul bX σ (fun i ↦ (h.sigma_pos i).le) (t / 2),
    abs_of_pos (div_pos hα_pos hn_pos),
    covSqrtOp, hilbertScaleNorm_rpowOp_apply bX σ h.sigma_pos h.bddAbove_abs_sigma (by norm_num)]
  have hθ_lo : -1 ≤ (t + 1) / (1 + ν) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hθ_hi : (t + 1) / (1 + ν) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨_, hnorm_lo, _⟩ := h.hilbertScale_equiv hθ_lo hθ_hi
  have hdiv_eq : (t + 1) / (1 + ν) * (1 + ν) / 2 = t / 2 + 1 / 2 := by
    have h1ν : 1 + ν ≠ 0 := by linarith
    calc
      (t + 1) / (1 + ν) * (1 + ν) / 2 = (t + 1) / 2 := by rw [div_mul_cancel₀ _ h1ν]
      _ = t / 2 + 1 / 2 := by ring
  have hdiv_eq' : (t + 1) / (1 + ν) / 2 = (t + 1) / (2 * (1 + ν)) := by
    rw [div_div, mul_comm (1 + ν) 2]
  have hstep1 :
      bX.hilbertScaleNorm σ (t / 2 + 1 / 2)
          ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) w₀) ≤
        C * h.gramEigenbasis.hilbertScaleNorm h.gramEigval ((t + 1) / (2 * (1 + ν)))
          ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) w₀) := by
    have h1 := hnorm_lo
      ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) w₀)
    rw [hdiv_eq, hdiv_eq', inv_mul_le_iff₀ hC_pos] at h1
    exact h1
  have hstep2 :
      h.gramEigenbasis.hilbertScaleNorm h.gramEigval ((t + 1) / (2 * (1 + ν)))
          ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) w₀) ≤
        ((n : ℝ) / α) ^ (1 - (s + t) / (2 * (1 + ν))) * ‖z₀‖ := by
    rw [hilbertScaleNorm_eq_norm_rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg
      h.bddAbove_abs_gramEigval (by positivity)]
    have hcomm := congrArg (fun L : X →L[ℝ] X ↦ L w₀)
      (rpowOp_comm_qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg
        h.bddAbove_abs_gramEigval (by positivity : 0 ≤ (t + 1) / (2 * (1 + ν))) n α hα_pos)
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [hcomm]
    dsimp only [w₀]
    have hrp := congrArg (fun L : X →L[ℝ] X ↦ L z₀)
      (rpowOp_comp_rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg
        h.bddAbove_abs_gramEigval (p := (t + 1) / (2 * (1 + ν)))
        (q := (s - 1) / (2 * (1 + ν))) (by positivity) (by positivity))
    simp only [ContinuousLinearMap.comp_apply] at hrp
    rw [hrp]
    have hexp_add : (t + 1) / (2 * (1 + ν)) + (s - 1) / (2 * (1 + ν)) =
        (s + t) / (2 * (1 + ν)) := by ring
    have hp0 : 0 ≤ (s + t) / (2 * (1 + ν)) := by positivity
    have hp1 : (s + t) / (2 * (1 + ν)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [h.s_le]
    have hcongr :
        rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
          ((t + 1) / (2 * (1 + ν)) + (s - 1) / (2 * (1 + ν))) (by positivity) =
        rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
          ((s + t) / (2 * (1 + ν))) hp0 := by
      congr 1
    rw [hcongr]
    have hcomm2 := congrArg (fun L : X →L[ℝ] X ↦ L z₀)
      (rpowOp_comm_qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg
        h.bddAbove_abs_gramEigval hp0 n α hα_pos)
    simp only [ContinuousLinearMap.comp_apply] at hcomm2
    rw [← hcomm2, ← ContinuousLinearMap.comp_apply]
    have hop := opNorm_rpowOp_comp_qFilterOp_le h.gramEigenbasis h.gramEigval h.gramEigval_nonneg
      h.bddAbove_abs_gramEigval hp0 hp1 hn hα_pos
    exact (((rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
      ((s + t) / (2 * (1 + ν))) hp0).comp
      (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos)).le_opNorm z₀).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg z₀))
  have hnorm_bound :
      (α / (n : ℝ)) * bX.hilbertScaleNorm σ (t / 2 + 1 / 2)
          ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) w₀) ≤
        C * ((n : ℝ) / α) ^ (-(s + t) / (2 * (1 + ν))) * ‖z₀‖ := by
    have h1 : (α / (n : ℝ)) * bX.hilbertScaleNorm σ (t / 2 + 1 / 2)
        ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) w₀) ≤
        (α / (n : ℝ)) * (C * (((n : ℝ) / α) ^ (1 - (s + t) / (2 * (1 + ν))) * ‖z₀‖)) :=
      mul_le_mul_of_nonneg_left (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hC_pos.le))
        (by positivity)
    have hna_pos : 0 < (n : ℝ) / α := div_pos hn_pos hα_pos
    have hpow_comb : (α / (n : ℝ)) * ((n : ℝ) / α) ^ (1 - (s + t) / (2 * (1 + ν))) =
        ((n : ℝ) / α) ^ (-(s + t) / (2 * (1 + ν))) := by
      have hinv : α / (n : ℝ) = ((n : ℝ) / α) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, inv_div]
      rw [hinv, ← Real.rpow_add hna_pos]
      congr 1
      ring
    calc
      (α / (n : ℝ)) * bX.hilbertScaleNorm σ (t / 2 + 1 / 2)
          ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) w₀)
          ≤ (α / (n : ℝ)) * (C * (((n : ℝ) / α) ^ (1 - (s + t) / (2 * (1 + ν))) * ‖z₀‖)) := h1
      _ = C * ((α / (n : ℝ)) * ((n : ℝ) / α) ^ (1 - (s + t) / (2 * (1 + ν)))) * ‖z₀‖ := by ring
      _ = C * ((n : ℝ) / α) ^ (-(s + t) / (2 * (1 + ν))) * ‖z₀‖ := by rw [hpow_comb]
  have hsq := pow_le_pow_left₀
    (mul_nonneg (by positivity) (bX.hilbertScaleNorm_nonneg _ _ _)) hnorm_bound 2
  have hna_pos : 0 < (n : ℝ) / α := div_pos hn_pos hα_pos
  have hrhs_sq : (C * ((n : ℝ) / α) ^ (-(s + t) / (2 * (1 + ν))) * ‖z₀‖) ^ 2 =
      C ^ 2 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) * ‖z₀‖ ^ 2 := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (((n : ℝ) / α) ^ _) 2, Nat.cast_ofNat,
      ← Real.rpow_mul hna_pos.le]
    congr 2
    have h1ν : 1 + ν ≠ 0 := by linarith
    field_simp [h1ν]
  rwa [hrhs_sq] at hsq

/-- **Proposition 4.1**: under `Assumption 1`, for all
$0 \le s \le \nu + 2$, $t \in [0, \nu]$, and $n \ge 1$,
$$\|\bar{I}_n^{\mathrm{bias}}\|_t^2 \le C^4 \left(\frac{n}{\alpha}\right)^{-\frac{s+t}{1+\nu}}
  \|u_0 - u^\dagger\|_s^2.$$ -/
theorem general3DVar_bias_norm_sq_le
    (h : AssumptionOne bX σ A α γ C ν s u₀ u_true)
    {t : ℝ} (ht0 : 0 ≤ t) (htν : t ≤ ν)
    {n : ℕ} (hn : 1 ≤ n) :
    bX.hilbertScaleNorm σ (t / 2)
        (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) ^ 2 ≤
      C ^ 4 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) *
        bX.hilbertScaleNorm σ (-s / 2) (u₀ - u_true) ^ 2 := by
  have hC_pos : 0 < C := zero_lt_one.trans h.C_gt_one
  by_cases hs1 : 1 ≤ s
  · obtain ⟨z₀, hz₀, hz₀_norm⟩ := h.exists_auxBias_sol hs1
    have h1 := h.general3DVar_bias_norm_sq_le_of_auxBias hs1 ht0 htν z₀ hz₀ hn
    have hz_sq : ‖z₀‖ ^ 2 ≤ C ^ 2 * bX.hilbertScaleNorm σ (-s / 2) (u₀ - u_true) ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg z₀) hz₀_norm 2
      rwa [mul_pow] at hsq
    calc
      bX.hilbertScaleNorm σ (t / 2)
          (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) ^ 2
          ≤ C ^ 2 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) * ‖z₀‖ ^ 2 := h1
      _ ≤ C ^ 2 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) *
            (C ^ 2 * bX.hilbertScaleNorm σ (-s / 2) (u₀ - u_true) ^ 2) :=
          mul_le_mul_of_nonneg_left hz_sq
            (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by have := h.alpha_pos; positivity) _))
      _ = C ^ 4 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) *
            bX.hilbertScaleNorm σ (-s / 2) (u₀ - u_true) ^ 2 := by ring
  · push Not at hs1
    classical
    set v₀ : X := u₀ - u_true
    let Bop : X →L[ℝ] X :=
      ∑ k ∈ Finset.range n,
        ((n : ℝ)⁻¹) •
          ((ContinuousLinearMap.id ℝ X - h.threeDVarGain.comp A) ^ k).comp
            (ContinuousLinearMap.id ℝ X - h.threeDVarGain.comp A)
    have hpow_apply : ∀ (k : ℕ) (x : X),
        ((ContinuousLinearMap.id ℝ X - h.threeDVarGain.comp A) ^ k) x =
          ((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ k)
            x := fun k x ↦ by
      induction k generalizing x with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', pow_succ']
        change (ContinuousLinearMap.id ℝ X - h.threeDVarGain.comp A)
          (((ContinuousLinearMap.id ℝ X - h.threeDVarGain.comp A) ^ m) x) =
          (LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap)
            (((LinearMap.id (R := ℝ) (M := X) - h.threeDVarGain.toLinearMap.comp A.toLinearMap) ^ m)
              x)
        rw [ihm]
        rfl
    have hBop_apply : ∀ v : X,
        Bop v = threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap v n := fun v ↦ by
      simp only [Bop, threeDVarBiasTerm_def, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hpow_apply]
      rfl
    have hfin_bound : ∀ F : Finset ιX,
        bX.hilbertScaleNorm σ (t / 2)
            (Bop (∑ i ∈ F, bX.repr v₀ i • bX i)) ^ 2 ≤
          C ^ 4 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) *
            bX.hilbertScaleNorm σ (-s / 2) v₀ ^ 2 := by
      intro F
      let vF : X := ∑ i ∈ F, bX.repr v₀ i • bX i
      have hvF_repr : ∀ i : ιX, bX.repr vF i = if i ∈ F then bX.repr v₀ i else 0 := by
        intro i
        simp only [vF, map_sum, map_smul, bX.repr_self, lp.coeFn_sum, lp.coeFn_smul,
          Finset.sum_apply, Pi.smul_apply, lp.single_apply, smul_eq_mul]
        simp [Pi.single_apply]
      let wF : X := ∑ i ∈ F, ((σ i) ^ (-1 / 2 : ℝ) * bX.repr v₀ i) • bX i
      have hwF_repr : ∀ i : ιX, bX.repr wF i =
          if i ∈ F then (σ i) ^ (-1 / 2 : ℝ) * bX.repr v₀ i else 0 := by
        intro i
        simp only [wF, map_sum, map_smul, bX.repr_self, lp.coeFn_sum, lp.coeFn_smul,
          Finset.sum_apply, Pi.smul_apply, lp.single_apply, smul_eq_mul]
        simp [Pi.single_apply]
      have hwF_cov : h.covSqrtOp wF = vF := by
        apply bX.repr.injective
        ext i
        simp only [covSqrtOp, rpowOp_def, HilbertBasis.repr_diagonalCLM_apply]
        rw [hwF_repr i, hvF_repr i]
        split_ifs
        · rw [← mul_assoc, ← Real.rpow_add (h.sigma_pos i)]
          norm_num
        · ring
      have hwF_scale : bX.MemHilbertScale σ (-(s - 1) / 2) wF ∧
          bX.hilbertScaleNorm σ (-(s - 1) / 2) wF = bX.hilbertScaleNorm σ (-s / 2) vF := by
        have hterm : (fun i ↦ (σ i) ^ (2 * (-(s - 1) / 2)) * (bX.repr wF i) ^ 2) =
            fun i ↦ (σ i) ^ (2 * (-s / 2)) * (bX.repr vF i) ^ 2 := by
          ext i
          rw [hwF_repr i, hvF_repr i]
          split_ifs
          · rw [mul_pow, ← Real.rpow_natCast ((σ i) ^ _) 2, Nat.cast_ofNat,
              ← Real.rpow_mul (h.sigma_pos i).le, ← mul_assoc, ← Real.rpow_add (h.sigma_pos i)]
            congr 2
            ring
          · ring
        refine ⟨?_, ?_⟩
        · rw [HilbertBasis.memHilbertScale_def, hterm]
          refine summable_of_ne_finset_zero (s := F) fun i hi ↦ ?_
          simp [hvF_repr i, hi]
        · rw [HilbertBasis.hilbertScaleNorm_def, HilbertBasis.hilbertScaleNorm_def, hterm]
      have hθ_lo : -1 ≤ -(s - 1) / (1 + ν) := by
        rw [le_div_iff₀ (by linarith [h.nu_pos])]
        linarith [h.nu_pos]
      have hθ_hi : -(s - 1) / (1 + ν) ≤ 1 := by
        rw [div_le_iff₀ (by linarith [h.nu_pos])]
        linarith [h.s_nonneg, h.nu_pos]
      obtain ⟨hmem_eq, _, hnorm_hi⟩ := h.hilbertScale_equiv hθ_lo hθ_hi
      have hdiv_eq : -(s - 1) / (1 + ν) / 2 = -(s - 1) / (2 * (1 + ν)) := by
        rw [div_div, mul_comm (1 + ν) 2]
      have hdiv_eq' : -(s - 1) / (1 + ν) * (1 + ν) / 2 = -(s - 1) / 2 := by
        have h1ν : 1 + ν ≠ 0 := by linarith [h.nu_pos]
        rw [div_mul_cancel₀ _ h1ν]
      have hwF_B_mem : h.gramEigenbasis.MemHilbertScale h.gramEigval
          (-(s - 1) / (2 * (1 + ν))) wF := by
        rw [← hdiv_eq, ← hmem_eq, hdiv_eq']
        exact hwF_scale.1
      have hzF_summ : Summable fun j ↦
          ((h.gramEigval j) ^ (-(s - 1) / (2 * (1 + ν))) * h.gramEigenbasis.repr wF j) ^ 2 := by
        refine hwF_B_mem.congr fun j ↦ ?_
        rw [mul_pow, ← Real.rpow_natCast ((h.gramEigval j) ^ _) 2, Nat.cast_ofNat,
          ← Real.rpow_mul (h.gramEigval_nonneg j)]
        congr 2
        ring
      let zF : X := ofCoords h.gramEigenbasis
        (fun j ↦ (h.gramEigval j) ^ (-(s - 1) / (2 * (1 + ν))) * h.gramEigenbasis.repr wF j)
        hzF_summ
      have hzF_norm : ‖zF‖ ≤ C * bX.hilbertScaleNorm σ (-s / 2) vF := by
        have hsq : ‖zF‖ ^ 2 =
            (h.gramEigenbasis.hilbertScaleNorm h.gramEigval (-(s - 1) / (2 * (1 + ν))) wF) ^ 2 := by
          rw [norm_sq_ofCoords, h.gramEigenbasis.hilbertScaleNorm_sq h.gramEigval_nonneg]
          refine tsum_congr fun j ↦ ?_
          rw [mul_pow, ← Real.rpow_natCast ((h.gramEigval j) ^ _) 2, Nat.cast_ofNat,
            ← Real.rpow_mul (h.gramEigval_nonneg j)]
          congr 2
          ring
        have h1 := congrArg Real.sqrt hsq
        rw [Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (h.gramEigenbasis.hilbertScaleNorm_nonneg _ _ _)] at h1
        rw [h1, ← hdiv_eq]
        have h2 := hnorm_hi wF
        rw [hdiv_eq', hwF_scale.2] at h2
        exact h2
      have hvF_norm_le : bX.hilbertScaleNorm σ (-s / 2) vF ≤ bX.hilbertScaleNorm σ (-s / 2) v₀ := by
        rw [HilbertBasis.hilbertScaleNorm_def, HilbertBasis.hilbertScaleNorm_def]
        refine Real.sqrt_le_sqrt ?_
        have hsummF : Summable fun i ↦ (σ i) ^ (2 * (-s / 2)) * (bX.repr vF i) ^ 2 := by
          refine summable_of_ne_finset_zero (s := F) fun i hi ↦ ?_
          simp [hvF_repr i, hi]
        refine hsummF.tsum_le_tsum (fun i ↦ ?_) h.init_mem_scale
        rw [hvF_repr i]
        split_ifs
        · exact le_rfl
        · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          exact mul_nonneg (Real.rpow_nonneg (h.sigma_pos i).le _) (sq_nonneg _)
      have hα_pos : 0 < α := h.alpha_pos
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hna_pos : 0 < (n : ℝ) / α := div_pos hn_pos hα_pos
      have hbiasF_eq :
          threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap vF n =
            (α / (n : ℝ)) • h.covSqrtOp
              ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) wF) := by
        rw [← hwF_cov]
        exact h.covSqrtOp_bias_identity wF n
      have hbiasF :
          bX.hilbertScaleNorm σ (t / 2) (Bop vF) ^ 2 ≤
            C ^ 2 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) * ‖zF‖ ^ 2 := by
        rw [hBop_apply, hbiasF_eq,
          hilbertScaleNorm_smul bX σ (fun i ↦ (h.sigma_pos i).le) (t / 2),
          abs_of_pos (div_pos hα_pos hn_pos),
          covSqrtOp, hilbertScaleNorm_rpowOp_apply bX σ h.sigma_pos h.bddAbove_abs_sigma
            (by norm_num)]
        have hθ2_lo : -1 ≤ (t + 1) / (1 + ν) := by
          rw [le_div_iff₀ (by linarith [h.nu_pos])]
          linarith [h.nu_pos]
        have hθ2_hi : (t + 1) / (1 + ν) ≤ 1 := by
          rw [div_le_iff₀ (by linarith [h.nu_pos])]
          linarith [h.nu_pos]
        obtain ⟨_, hnorm2_lo, _⟩ := h.hilbertScale_equiv hθ2_lo hθ2_hi
        have hdiv2 : (t + 1) / (1 + ν) * (1 + ν) / 2 = t / 2 + 1 / 2 := by
          have h1ν : 1 + ν ≠ 0 := by linarith [h.nu_pos]
          calc
            (t + 1) / (1 + ν) * (1 + ν) / 2 = (t + 1) / 2 := by rw [div_mul_cancel₀ _ h1ν]
            _ = t / 2 + 1 / 2 := by ring
        have hdiv2' : (t + 1) / (1 + ν) / 2 = (t + 1) / (2 * (1 + ν)) := by
          rw [div_div, mul_comm (1 + ν) 2]
        have hstep1 :
            bX.hilbertScaleNorm σ (t / 2 + 1 / 2)
                ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) wF) ≤
              C * h.gramEigenbasis.hilbertScaleNorm h.gramEigval ((t + 1) / (2 * (1 + ν)))
                ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) wF) := by
          have h1 := hnorm2_lo
            ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) wF)
          rw [hdiv2, hdiv2', inv_mul_le_iff₀ hC_pos] at h1
          exact h1
        have hzF_eq_rpow_wF :
            zF = (rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
              (-(s - 1) / (2 * (1 + ν))) (by
                have := h.nu_pos; exact div_nonneg (by linarith) (by linarith))) wF := by
          apply h.gramEigenbasis.repr.injective
          ext j
          simp only [rpowOp_def, HilbertBasis.repr_diagonalCLM_apply]
          rw [repr_ofCoords]
        have hp_st0 : 0 ≤ (s + t) / (2 * (1 + ν)) := by
          have := h.s_nonneg; have := h.nu_pos; positivity
        have hp_st1 : (s + t) / (2 * (1 + ν)) ≤ 1 := by
          rw [div_le_one (by linarith [h.nu_pos])]
          linarith [h.s_le]
        have hp_rem0 : 0 ≤ -(s - 1) / (2 * (1 + ν)) := by
          have := h.nu_pos; exact div_nonneg (by linarith) (by linarith)
        have hstep2 :
            h.gramEigenbasis.hilbertScaleNorm h.gramEigval ((t + 1) / (2 * (1 + ν)))
                ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) wF) ≤
              ((n : ℝ) / α) ^ (1 - (s + t) / (2 * (1 + ν))) * ‖zF‖ := by
          rw [hilbertScaleNorm_eq_norm_rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg
            h.bddAbove_abs_gramEigval (by have := h.nu_pos; positivity)]
          have hsplit_exp : (t + 1) / (2 * (1 + ν)) =
              (s + t) / (2 * (1 + ν)) + -(s - 1) / (2 * (1 + ν)) := by ring
          have hrpow_split :
              rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
                ((t + 1) / (2 * (1 + ν))) (by have := h.nu_pos; positivity) =
              (rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
                ((s + t) / (2 * (1 + ν))) hp_st0).comp
                (rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
                  (-(s - 1) / (2 * (1 + ν))) hp_rem0) := by
            rw [rpowOp_comp_rpowOp]
            congr 1
          rw [hrpow_split, ContinuousLinearMap.comp_apply]
          have hcomm := congrArg (fun L : X →L[ℝ] X ↦ L wF)
            (rpowOp_comm_qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg
              h.bddAbove_abs_gramEigval hp_rem0 n α hα_pos)
          simp only [ContinuousLinearMap.comp_apply] at hcomm
          rw [hcomm, ← hzF_eq_rpow_wF, ← ContinuousLinearMap.comp_apply]
          have hop := opNorm_rpowOp_comp_qFilterOp_le h.gramEigenbasis h.gramEigval
            h.gramEigval_nonneg h.bddAbove_abs_gramEigval hp_st0 hp_st1 hn hα_pos
          exact (((rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg
            h.bddAbove_abs_gramEigval ((s + t) / (2 * (1 + ν))) hp_st0).comp
            (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos)).le_opNorm
              zF).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg zF))
        have hnorm_bound :
            (α / (n : ℝ)) * bX.hilbertScaleNorm σ (t / 2 + 1 / 2)
                ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) wF) ≤
              C * ((n : ℝ) / α) ^ (-(s + t) / (2 * (1 + ν))) * ‖zF‖ := by
          have h1 : (α / (n : ℝ)) * bX.hilbertScaleNorm σ (t / 2 + 1 / 2)
              ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) wF) ≤
              (α / (n : ℝ)) * (C * (((n : ℝ) / α) ^ (1 - (s + t) / (2 * (1 + ν))) * ‖zF‖)) :=
            mul_le_mul_of_nonneg_left (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hC_pos.le))
              (by positivity)
          have hpow_comb : (α / (n : ℝ)) * ((n : ℝ) / α) ^ (1 - (s + t) / (2 * (1 + ν))) =
              ((n : ℝ) / α) ^ (-(s + t) / (2 * (1 + ν))) := by
            have hinv : α / (n : ℝ) = ((n : ℝ) / α) ^ (-1 : ℝ) := by
              rw [Real.rpow_neg_one, inv_div]
            rw [hinv, ← Real.rpow_add hna_pos]
            congr 1
            ring
          calc
            (α / (n : ℝ)) * bX.hilbertScaleNorm σ (t / 2 + 1 / 2)
                ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg n α hα_pos) wF)
                ≤ (α / (n : ℝ)) *
                    (C * (((n : ℝ) / α) ^ (1 - (s + t) / (2 * (1 + ν))) * ‖zF‖)) := h1
            _ = C * ((α / (n : ℝ)) * ((n : ℝ) / α) ^ (1 - (s + t) / (2 * (1 + ν)))) * ‖zF‖ := by
                ring
            _ = C * ((n : ℝ) / α) ^ (-(s + t) / (2 * (1 + ν))) * ‖zF‖ := by rw [hpow_comb]
        have hsq := pow_le_pow_left₀
          (mul_nonneg (by positivity) (bX.hilbertScaleNorm_nonneg _ _ _)) hnorm_bound 2
        have hrhs_sq : (C * ((n : ℝ) / α) ^ (-(s + t) / (2 * (1 + ν))) * ‖zF‖) ^ 2 =
            C ^ 2 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) * ‖zF‖ ^ 2 := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (((n : ℝ) / α) ^ _) 2, Nat.cast_ofNat,
            ← Real.rpow_mul hna_pos.le]
          congr 2
          have h1ν : 1 + ν ≠ 0 := by linarith [h.nu_pos]
          field_simp [h1ν]
        rwa [hrhs_sq] at hsq
      have hzF_sq : ‖zF‖ ^ 2 ≤ C ^ 2 * bX.hilbertScaleNorm σ (-s / 2) v₀ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg zF) (hzF_norm.trans
          (mul_le_mul_of_nonneg_left hvF_norm_le hC_pos.le)) 2
        rwa [mul_pow] at hsq
      calc
        bX.hilbertScaleNorm σ (t / 2) (Bop vF) ^ 2
            ≤ C ^ 2 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) * ‖zF‖ ^ 2 := hbiasF
        _ ≤ C ^ 2 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) *
              (C ^ 2 * bX.hilbertScaleNorm σ (-s / 2) v₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hzF_sq
              (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by have := h.alpha_pos; positivity) _))
        _ = C ^ 4 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) *
              bX.hilbertScaleNorm σ (-s / 2) v₀ ^ 2 := by ring
    let Φ : X → ℝ := fun v ↦
      ‖(rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (t / 2) (by linarith))
        (Bop v)‖ ^ 2
    have hΦ_eq : ∀ v : X, bX.hilbertScaleNorm σ (t / 2) (Bop v) ^ 2 = Φ v := fun v ↦ by
      dsimp only [Φ]
      rw [hilbertScaleNorm_eq_norm_rpowOp bX σ (fun i ↦ (h.sigma_pos i).le)
        h.bddAbove_abs_sigma (by linarith)]
    have hΦ_cont : Continuous Φ :=
      ((rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (t / 2)
        (by linarith)).comp Bop).continuous.norm.pow 2
    have htend_v : Tendsto (fun F : Finset ιX ↦ ∑ i ∈ F, bX.repr v₀ i • bX i) atTop (𝓝 v₀) :=
      bX.hasSum_repr v₀
    rw [← hBop_apply v₀, hΦ_eq v₀]
    exact le_of_tendsto' (hΦ_cont.continuousAt.tendsto.comp htend_v) fun F ↦ by
      dsimp only [Function.comp_apply]
      rw [← hΦ_eq]
      exact hfin_bound F

end AssumptionOne

end General3DVAR

end Papers.arxiv_2110_03045
