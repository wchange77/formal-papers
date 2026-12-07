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

public import Papers.arxiv_2507_14354.KalmanGain
public import PaperLib.Analysis.ODE.LyapunovComparison
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Topology.MetricSpace.Thickening

/-!
# Global Convergence of Gradient Flow to the Steady-State Kalman Gain

Formalizes Section 4 of `arXiv:2507.14354`: forward invariance of
$\mathcal{L}_0$, existence and uniqueness of the stabilizing gradient flow
$\dot{L} = -\nabla J_{\mathrm{innov}}(L)$, global convergence $L(t) \to L_{\mathrm{KF}}$, and the
geometric bound $J_{\mathrm{innov}}(L(t)) - J_{\mathrm{innov}}(L_{\mathrm{KF}}) \le
e^{-4(\kappa^2/c)t}(J_{\mathrm{innov}}(L(0)) - J_{\mathrm{innov}}(L_{\mathrm{KF}}))$.

Main declarations: `minEigenvalue_sq_mul_norm_sq_le_norm_mul_sq`, `sublevelSet_forward_invariant`,
`exists_gradFlow`, `eq_of_gradFlow`, `convergence_main`,
`existsUnique_gradFlow_convergence`, and `nondegenerate_kalman_gradient_witness`.

Verified under standard Lean axioms (`main.tex`, Section 4); see
`README.md#formalization-notes` for `\label{lemma:ratio_quadratic}`.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2507_14354

/-- Local operator-norm `NormedAddCommGroup` on `Matrix a b ℝ →L[ℝ] Matrix c d ℝ`. -/
@[instance_reducible]
local instance (priority := 10) instMatrixCLMNormedAddCommGroupConvergence {a b c d : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype d] :
    NormedAddCommGroup (Matrix a b ℝ →L[ℝ] Matrix c d ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (Matrix a b ℝ) (Matrix c d ℝ)
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedAddCommGroup
    _ _ Matrix.frobeniusNormedSpace Matrix.frobeniusNormedSpace (RingHom.id ℝ) _

/-- Local operator-norm `NormedSpace ℝ` on `Matrix a b ℝ →L[ℝ] Matrix c d ℝ`. -/
@[instance_reducible]
local instance (priority := 10) instMatrixCLMNormedSpaceConvergence {a b c d : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype d] :
    NormedSpace ℝ (Matrix a b ℝ →L[ℝ] Matrix c d ℝ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (Matrix a b ℝ) (Matrix c d ℝ)
    Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
    Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
    _ _ Matrix.frobeniusNormedSpace Matrix.frobeniusNormedSpace (RingHom.id ℝ) _ ℝ _ _ _

/-- Local operator-norm `NormedAddCommGroup` on `Matrix a b ℝ →L[ℝ] ℝ`. -/
@[instance_reducible]
local instance (priority := 10) instMatrixDualNormedAddCommGroupConvergence {a b : Type*}
    [Fintype a] [Fintype b] : NormedAddCommGroup (Matrix a b ℝ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (Matrix a b ℝ) ℝ
    Matrix.frobeniusNormedAddCommGroup _ _ _ Matrix.frobeniusNormedSpace _ (RingHom.id ℝ) _

/-- Local operator-norm `NormedSpace ℝ` on `Matrix a b ℝ →L[ℝ] ℝ`. -/
@[instance_reducible]
local instance (priority := 10) instMatrixDualNormedSpaceConvergence {a b : Type*}
    [Fintype a] [Fintype b] : NormedSpace ℝ (Matrix a b ℝ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (Matrix a b ℝ) ℝ
    Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup _
    _ _ Matrix.frobeniusNormedSpace _ (RingHom.id ℝ) _ ℝ _ _ _

section SpectralLowerBound

variable {n p : Type*}

private lemma orthonormal_norm_sum_smul_sq [Fintype n]
    (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (c : n → ℝ) :
    ‖∑ i : n, c i • b i‖ ^ 2 = ∑ i : n, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum c c Finset.univ]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]

private lemma frobenius_norm_sq_eq_sum_col_sq [Fintype n] [Fintype p] (M : Matrix n p ℝ) :
    ‖M‖ ^ 2 = ∑ j : p, ‖WithLp.toLp 2 (fun i ↦ M i j)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]

/-- Spectral lower bound on Frobenius norms of matrix products: if $W$ is real symmetric
with $\lambda_{\min}(W) \ge 0$, then $\lambda_{\min}(W)^2 \|K\|_F^2 \le \|W K\|_F^2$. -/
theorem minEigenvalue_sq_mul_norm_sq_le_norm_mul_sq [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] {W : Matrix n n ℝ} (hW : W.IsHermitian) (hW_nn : 0 ≤ hW.minEigenvalue)
    (K : Matrix n p ℝ) : hW.minEigenvalue ^ 2 * ‖K‖ ^ 2 ≤ ‖W * K‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_col_sq K, frobenius_norm_sq_eq_sum_col_sq (W * K), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ K i j)
  have hcol : W.toEuclideanLin u = WithLp.toLp 2 (fun i ↦ (W * K) i j) := by
    apply WithLp.ofLp_injective 2; ext i
    simp [u, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct]
  let b := hW.eigenvectorBasis; let c : n → ℝ := fun i ↦ b.repr u i
  have hWeig (i : n) : W.toEuclideanLin (b i) = hW.eigenvalues i • b i := by
    apply WithLp.ofLp_injective 2; simpa [Matrix.toLpLin_apply] using hW.mulVec_eigenvectorBasis i
  have hu_eq : u = ∑ i : n, c i • b i := (b.sum_repr u).symm
  have hWu_eq : W.toEuclideanLin u = ∑ i : n, (hW.eigenvalues i * c i) • b i := by
    conv_lhs => rw [hu_eq]
    simp_rw [map_sum, map_smul, hWeig, smul_smul, mul_comm]
  rw [← hcol, (by rw [hu_eq, orthonormal_norm_sum_smul_sq] : ‖u‖ ^ 2 = ∑ i : n, c i ^ 2),
    (by rw [hWu_eq, orthonormal_norm_sum_smul_sq]; exact Finset.sum_congr rfl fun _ _ ↦ by ring :
      ‖W.toEuclideanLin u‖ ^ 2 = ∑ i : n, hW.eigenvalues i ^ 2 * c i ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (by have := hW.minEigenvalue_le_eigenvalues i; nlinarith [hW_nn]) (sq_nonneg _)

end SpectralLowerBound

section CutoffWeight

variable {n p : Type*} [Fintype n] [Fintype p]

private def cutoffWeight (K : Set (Matrix n p ℝ)) (δ : ℝ) (L : Matrix n p ℝ) : ℝ :=
  max 0 (1 - Metric.infDist L K / (δ / 2))

private lemma cutoffWeight_eq_one {K : Set (Matrix n p ℝ)} {δ : ℝ} {L : Matrix n p ℝ}
    (hL : L ∈ K) : cutoffWeight K δ L = 1 := by
  rw [cutoffWeight, Metric.infDist_zero_of_mem hL, zero_div, sub_zero, max_eq_right zero_le_one]

private lemma mem_cthickening_iff_infDist_le {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (hs : s.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) {x : X} :
    x ∈ Metric.cthickening δ s ↔ Metric.infDist x s ≤ δ := by
  rw [Metric.mem_cthickening_iff, Metric.infDist, ← ENNReal.ofReal_le_ofReal_iff hδ,
    ENNReal.ofReal_toReal (Metric.infEDist_ne_top hs)]

private lemma cutoffWeight_eq_zero {K : Set (Matrix n p ℝ)} (hK : K.Nonempty) {δ : ℝ}
    (hδ : 0 < δ) {L : Matrix n p ℝ} (hL : L ∉ Metric.thickening (δ / 2) K) :
    cutoffWeight K δ L = 0 := by
  rw [Metric.mem_thickening_iff_infDist_lt hK, not_lt] at hL
  exact max_eq_left (by linarith [(one_le_div (half_pos hδ)).mpr hL])

end CutoffWeight

section SublevelInvarianceAndFlow

variable {n p : Type*} [Nonempty n] [Fintype n] [Fintype p] [DecidableEq n]

omit [Nonempty n] [DecidableEq n] in
private lemma real_inner_matrix_smul_right (c : ℝ) (G X : Matrix n p ℝ) :
    ⟪G, c • X⟫_ℝ = c * ⟪G, X⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum, Matrix.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Nonempty n] [DecidableEq n] in
private lemma hasDerivWithinAt_frobenius_norm_sq {f : ℝ → Matrix n p ℝ} {f' : Matrix n p ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ici t) t) :
    HasDerivWithinAt (fun u ↦ ‖f u‖ ^ 2) (2 * ⟪f t, f'⟫_ℝ) (Set.Ici t) t := by
  let proj (i : n) (j : p) : Matrix n p ℝ →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j
  have hsum := HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      let hij := (proj i j).hasFDerivAt.comp_hasDerivWithinAt t hf
      (hij.mul hij).congr_deriv (by
        change f' i j * f t i j + f t i j * f' i j = 2 * (f t i j * f' i j); ring)
  rw [show (fun u ↦ ‖f u‖ ^ 2) = fun u ↦ ∑ i : n, ∑ j : p, f u i j * f u i j from funext fun u ↦
    by rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]]
  refine hsum.congr_deriv ?_; rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]

private lemma hasDerivAt_innovLoss_comp {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} {L : ℝ → Matrix n p ℝ} {v : Matrix n p ℝ} {s : ℝ}
    (hs : L s ∈ stabilizingGains A C) (hL : HasDerivAt L v s) :
    HasDerivAt (fun r ↦ innovLoss A C Qw Rv (L r))
      ⟪gradient (innovLoss A C Qw Rv) (L s), v⟫_ℝ s := by
  have hdiff := ((contDiffOn_innovLoss A C Qw Rv (L s) hs).differentiableWithinAt
    (by simp)).differentiableAt ((isOpen_stabilizingGains A C).mem_nhds hs)
  have hf := Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mp
    (Matrix.hasGradientAt_of_differentiableAt hdiff)
  refine (hf.comp_hasDerivAt s hL).congr_deriv ?_; erw [Matrix.frobeniusInnerCLM_apply]

/-- **Forward sublevel invariance along gradient flow**: along any solution
$\dot{L}(t) = -\nabla J_{\mathrm{innov}}(L(t))$ staying in $\mathcal{S}$ for $t \ge 0$, the loss
satisfies $\frac{d}{dt} J_{\mathrm{innov}}(L(t)) = -\|\nabla J_{\mathrm{innov}}(L(t))\|_F^2 \le 0$,
is non-increasing from $t = 0$, and $L(t) \in \mathcal{L}_0$. -/
theorem sublevelSet_forward_invariant {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} {L : ℝ → Matrix n p ℝ}
    (hL_stab : ∀ t ≥ 0, L t ∈ stabilizingGains A C)
    (hL_deriv : ∀ t ≥ 0, HasDerivAt L (-gradient (innovLoss A C Qw Rv) (L t)) t) :
    ∀ t ≥ 0, HasDerivAt (fun s ↦ innovLoss A C Qw Rv (L s))
        (-‖gradient (innovLoss A C Qw Rv) (L t)‖ ^ 2) t ∧
      innovLoss A C Qw Rv (L t) ≤ innovLoss A C Qw Rv (L 0) ∧
      L t ∈ sublevelSet A C Qw Rv (L 0) := by
  have hderiv : ∀ t ≥ 0, HasDerivAt (fun s ↦ innovLoss A C Qw Rv (L s))
      (-‖gradient (innovLoss A C Qw Rv) (L t)‖ ^ 2) t := fun t ht ↦
    (hasDerivAt_innovLoss_comp (hL_stab t ht) (hL_deriv t ht)).congr_deriv
      (by rw [inner_neg_right, real_inner_self_eq_norm_sq])
  have hle : ∀ t ≥ 0, innovLoss A C Qw Rv (L t) ≤ innovLoss A C Qw Rv (L 0) := fun t ht ↦ by
    simpa only [Function.comp_apply, neg_zero, zero_mul, Real.exp_zero, mul_one] using
      ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
        (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv s hs).hasDerivWithinAt)
        (fun s _ ↦ by rw [neg_zero, zero_mul, neg_nonpos]; exact sq_nonneg _) ht
  exact fun t ht ↦ ⟨hderiv t ht, hle t ht, mem_sublevelSet_iff.mpr ⟨hL_stab t ht, hle t ht⟩⟩

private lemma gradFlowRHS_eq_neg_gradient {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hQw : Qw.IsSymm) (hRv : Rv.IsSymm)
    {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) :
    (2 : ℝ) • (obsGramian A C L * crossCov A C Qw Rv L) = -gradient (innovLoss A C Qw Rv) L := by
  rw [gradient_innovLoss_eq A C hQw hRv hL, neg_zsmul, neg_neg, ← Int.cast_smul_eq_zsmul ℝ 2]
  norm_num

private lemma contDiffOn_gradFlowRHS (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) :
    ContDiffOn ℝ 1 (fun L ↦ (2 : ℝ) • (obsGramian A C L * crossCov A C Qw Rv L))
      (stabilizingGains A C) :=
  ((contDiffOn_matrix_mul (contDiffOn_obsGramian A C) (contDiffOn_crossCov A C Qw Rv)).const_smul
    (2 : ℝ)).of_le (by simp)

private lemma contDiffOn_neg_gradient_innovLoss (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) :
    ContDiffOn ℝ 1 (fun L ↦ -gradient (innovLoss A C Qw Rv) L) (stabilizingGains A C) := by
  classical
  have hdf : ContDiffOn ℝ 1 (fderiv ℝ (innovLoss A C Qw Rv)) (stabilizingGains A C) :=
    (contDiffOn_innovLoss A C Qw Rv).fderiv_of_isOpen (isOpen_stabilizingGains A C) (by simp)
  have hsum : ContDiffOn ℝ 1 (fun L ↦ -∑ i : n, ∑ j : p,
      (fderiv ℝ (innovLoss A C Qw Rv) L (Matrix.single i j (1 : ℝ))) •
        Matrix.single i j (1 : ℝ)) (stabilizingGains A C) :=
    (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
      (hdf.clm_apply (contDiffOn_const (c := Matrix.single i j (1 : ℝ)))).smul
        (contDiffOn_const (c := Matrix.single i j (1 : ℝ)))).neg
  refine hsum.congr fun L hL ↦ ?_
  have hdiff := ((contDiffOn_innovLoss A C Qw Rv L hL).differentiableWithinAt
    (by simp)).differentiableAt ((isOpen_stabilizingGains A C).mem_nhds hL)
  rw [(Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mp
    (Matrix.hasGradientAt_of_differentiableAt hdiff)).fderiv]
  simp only [Matrix.frobeniusInnerCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul]
  ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

private lemma lipschitzOnWith_of_contDiffOn_of_isCompact {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {G : Matrix n p ℝ → Matrix n p ℝ} (hG : ContDiffOn ℝ 1 G (stabilizingGains A C))
    {K : Set (Matrix n p ℝ)} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hK_sub : K ⊆ stabilizingGains A C) :
    ∃ (δ M_G L_G : ℝ), 0 < δ ∧ 0 ≤ M_G ∧ 0 ≤ L_G ∧
      Metric.cthickening δ K ⊆ stabilizingGains A C ∧
      (∀ x ∈ Metric.cthickening δ K, ‖G x‖ ≤ M_G) ∧
      LipschitzOnWith L_G.toNNReal G (Metric.cthickening (δ / 2) K) := by
  obtain ⟨δ, hδ, hsub_δ⟩ := hK.exists_cthickening_subset_open (isOpen_stabilizingGains A C) hK_sub
  have hcomp_δ : IsCompact (Metric.cthickening δ K) := hK.cthickening
  obtain ⟨B_G, hB_G⟩ := (hcomp_δ.image_of_continuousOn
    (continuous_norm.comp_continuousOn (hG.continuousOn.mono hsub_δ))).bddAbove
  obtain ⟨B_dG, hB_dG⟩ := (hcomp_δ.image_of_continuousOn (continuous_norm.comp_continuousOn
    ((hG.continuousOn_fderiv_of_isOpen (isOpen_stabilizingGains A C) le_rfl).mono hsub_δ))).bddAbove
  let M_G := max B_G 0; let M_dG := max B_dG 0; let L_G := max M_dG (4 * M_G / δ)
  have hL_G : 0 ≤ L_G := (le_max_right _ _).trans (le_max_left _ _)
  have hG_bd : ∀ x ∈ Metric.cthickening δ K, ‖G x‖ ≤ M_G :=
    fun x hx ↦ (hB_G ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hdG_bd : ∀ x ∈ Metric.cthickening δ K, ‖fderiv ℝ G x‖ ≤ M_dG :=
    fun x hx ↦ (hB_dG ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  refine ⟨δ, M_G, L_G, hδ, le_max_right _ _, hL_G, hsub_δ, hG_bd, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal _ hL_G]; intro x hx y hy
  by_cases hdist : dist x y < δ / 2
  · have hseg : segment ℝ x y ⊆ Metric.cthickening δ K := fun z hz ↦ by
      have hzx := Metric.mem_closedBall.mp <| (convex_closedBall x (dist y x)).segment_subset
        (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr (by rw [dist_comm])) hz
      rw [dist_comm] at hdist
      exact (mem_cthickening_iff_infDist_le hK_ne hδ.le).mpr (by
        linarith [Metric.infDist_le_infDist_add_dist (x := z) (y := x) (s := K),
          (mem_cthickening_iff_infDist_le hK_ne (half_pos hδ).le).mp hx])
    have hnorm := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ ((hG.differentiableOn one_ne_zero _ (hsub_δ (hseg hz))).differentiableAt
        ((isOpen_stabilizingGains A C).mem_nhds (hsub_δ (hseg hz)))).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ hdG_bd z (hseg hz)) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    rw [dist_comm (G x) (G y), dist_comm x y, dist_eq_norm, dist_eq_norm]
    exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg (y - x)))
  · have hsub : dist (G x) (G y) ≤ (4 * M_G / δ) * (δ / 2) := by
      have hmul : 2 * M_G = (4 * M_G / δ) * (δ / 2) := by field_simp [hδ.ne']; ring
      rw [dist_eq_norm, ← hmul]
      exact (norm_sub_le _ _).trans ((add_le_add
        (hG_bd x (Metric.cthickening_mono (half_le_self hδ.le) K hx))
        (hG_bd y (Metric.cthickening_mono (half_le_self hδ.le) K hy))).trans_eq (two_mul M_G).symm)
    exact hsub.trans ((mul_le_mul_of_nonneg_left (not_lt.mp hdist) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))

private lemma exists_cutoff_lipschitz_extension {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {G : Matrix n p ℝ → Matrix n p ℝ} (hG : ContDiffOn ℝ 1 G (stabilizingGains A C))
    {K : Set (Matrix n p ℝ)} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hK_sub : K ⊆ stabilizingGains A C) :
    ∃ (δ : ℝ) (K_f : NNReal), 0 < δ ∧ Metric.cthickening δ K ⊆ stabilizingGains A C ∧
      LipschitzWith K_f (fun L ↦ cutoffWeight K δ L • G L) := by
  obtain ⟨δ, M_G, L_G, hδ, _, hL_G, hsub_δ, hG_bd, hG_lip⟩ :=
    lipschitzOnWith_of_contDiffOn_of_isCompact hG hK hK_ne hK_sub
  have hψ_lip : ∀ x y : Matrix n p ℝ,
      |cutoffWeight K δ x - cutoffWeight K δ y| ≤ (2 / δ) * dist x y := fun x y ↦ by
    have hmax : |cutoffWeight K δ x - cutoffWeight K δ y| ≤
        |Metric.infDist x K - Metric.infDist y K| / (δ / 2) := by
      dsimp only [cutoffWeight]; rw [max_comm 0 _, max_comm 0 _]
      refine (abs_max_sub_max_le_abs _ _ 0).trans_eq ?_
      rw [show (1 - Metric.infDist x K / (δ / 2)) - (1 - Metric.infDist y K / (δ / 2)) =
        -(Metric.infDist x K - Metric.infDist y K) / (δ / 2) by ring,
        abs_div, abs_neg, abs_of_pos (half_pos hδ)]
    have hinf : |Metric.infDist x K - Metric.infDist y K| ≤ dist x y := by
      simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt K).dist_le_mul x y
    exact hmax.trans ((div_le_div_of_nonneg_right hinf (half_pos hδ).le).trans_eq (by ring))
  let K_val : ℝ := (2 / δ) * M_G + L_G
  have hK_val : 0 ≤ K_val := by positivity
  refine ⟨δ, K_val.toNNReal, hδ, hsub_δ, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ hK_val]
  have hstep : ∀ a b : Matrix n p ℝ, a ∈ Metric.thickening (δ / 2) K →
      dist (cutoffWeight K δ a • G a) (cutoffWeight K δ b • G b) ≤ K_val * dist a b :=
    fun a b ha ↦ by
    have ha_cth := Metric.thickening_subset_cthickening (δ / 2) K ha
    have ha_δ := Metric.cthickening_mono (half_le_self hδ.le) K ha_cth
    by_cases hb : b ∈ Metric.cthickening (δ / 2) K
    · have hGa_Gb : ‖G a - G b‖ ≤ L_G * dist a b := by
        simpa [dist_eq_norm, Real.coe_toNNReal _ hL_G] using hG_lip.dist_le_mul a ha_cth b hb
      rw [dist_eq_norm, show cutoffWeight K δ a • G a - cutoffWeight K δ b • G b =
        (cutoffWeight K δ a - cutoffWeight K δ b) • G a + cutoffWeight K δ b • (G a - G b) by
        rw [sub_smul, smul_sub]; abel]
      have hψb : |cutoffWeight K δ b| ≤ 1 := abs_le.mpr
        ⟨by dsimp only [cutoffWeight]
            linarith [le_max_left (0 : ℝ) (1 - Metric.infDist b K / (δ / 2))],
          max_le zero_le_one
            (by linarith [div_nonneg (Metric.infDist_nonneg (x := b) (s := K)) (half_pos hδ).le])⟩
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |cutoffWeight K δ a - cutoffWeight K δ b| * ‖G a‖ + |cutoffWeight K δ b| * ‖G a - G b‖
          ≤ ((2 / δ) * dist a b) * M_G + 1 * (L_G * dist a b) := by
            gcongr; exacts [hψ_lip a b, hG_bd a ha_δ]
        _ = K_val * dist a b := by dsimp only [K_val]; ring
    · have hψb0 := cutoffWeight_eq_zero hK_ne hδ
        (fun hb' ↦ hb (Metric.thickening_subset_cthickening (δ / 2) K hb'))
      rw [hψb0, zero_smul, dist_zero_right, norm_smul, Real.norm_eq_abs,
        ← sub_zero (cutoffWeight _ _ a), ← hψb0]
      have h1 := mul_le_mul (hψ_lip a b) (hG_bd a ha_δ) (norm_nonneg _) (by positivity)
      have h2 := mul_nonneg hL_G (dist_nonneg (x := a) (y := b))
      dsimp only [K_val]; linarith
  intro x y; by_cases hx : x ∈ Metric.thickening (δ / 2) K
  · exact hstep x y hx
  · by_cases hy : y ∈ Metric.thickening (δ / 2) K
    · rw [dist_comm, dist_comm x y]; exact hstep y x hy
    · rw [cutoffWeight_eq_zero hK_ne hδ hx, cutoffWeight_eq_zero hK_ne hδ hy,
        zero_smul, zero_smul, dist_self]; exact mul_nonneg hK_val dist_nonneg

/-- **Global existence of stabilizing gradient flow**: given observability of $(A, C A)$,
$Q_w \succ 0$, $R_v \succ 0$, and $L_0 \in \mathcal{S}$, there exists a global forward trajectory
$L : \mathbb{R} \to \mathbb{R}^{n \times p}$ with $L(0) = L_0$ that remains in $\mathcal{L}_0$
and solves $\dot{L}(t) = -\nabla J_{\mathrm{innov}}(L(t))$ for all $t \ge 0$. -/
theorem exists_gradFlow {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Qw : Matrix n n ℝ}
    {Rv : Matrix p p ℝ} (hobs : Matrix.IsObservable A (C * A)) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L₀ : Matrix n p ℝ} (hL₀ : L₀ ∈ stabilizingGains A C) :
    ∃ L : ℝ → Matrix n p ℝ, L 0 = L₀ ∧
      ∀ t ≥ 0, L t ∈ sublevelSet A C Qw Rv L₀ ∧
        HasDerivAt L (-gradient (innovLoss A C Qw Rv) (L t)) t := by
  let K₀ := sublevelSet A C Qw Rv L₀
  have hL₀_mem : L₀ ∈ K₀ := mem_sublevelSet_iff.mpr ⟨hL₀, le_rfl⟩
  obtain ⟨δ, _, hδ, hsub_δ, hf_lip⟩ := exists_cutoff_lipschitz_extension
    (contDiffOn_gradFlowRHS A C Qw Rv) (isCompact_sublevelSet hobs hQw hRv L₀)
    ⟨L₀, hL₀_mem⟩ fun _ hL ↦ (mem_sublevelSet_iff.mp hL).1
  let f_ext : Matrix n p ℝ → Matrix n p ℝ :=
    fun L ↦ cutoffWeight K₀ δ L • ((2 : ℝ) • (obsGramian A C L * crossCov A C Qw Rv L))
  let L_flow := ODE.globalSolution f_ext hf_lip L₀
  have hL_zero : L_flow 0 = L₀ := ODE.globalSolution_zero f_ext hf_lip L₀
  have hL_deriv := ODE.hasDerivAt_globalSolution f_ext hf_lip L₀
  have hL_cont : Continuous L_flow := ODE.continuous_globalSolution_apply f_ext hf_lip L₀
  let U := Metric.thickening (δ / 2) K₀
  have hcth_sub : Metric.cthickening (δ / 2) K₀ ⊆ stabilizingGains A C :=
    (Metric.cthickening_mono (half_le_self hδ.le) K₀).trans hsub_δ
  have hU_sub : U ⊆ stabilizingGains A C :=
    (Metric.thickening_subset_cthickening (δ / 2) K₀).trans hcth_sub
  have hJ_le : ∀ T ≥ 0, (∀ s ∈ Set.Icc 0 T, L_flow s ∈ Metric.cthickening (δ / 2) K₀) →
      innovLoss A C Qw Rv (L_flow T) ≤ innovLoss A C Qw Rv L₀ := fun T hT hcth ↦ by
    simpa only [Function.comp_apply, neg_zero, zero_mul, Real.exp_zero, mul_one, hL_zero] using
      ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
        (V' := fun s ↦ -(cutoffWeight K₀ δ (L_flow s) *
          ‖gradient (innovLoss A C Qw Rv) (L_flow s)‖ ^ 2))
        ((contDiffOn_innovLoss A C Qw Rv).continuousOn.comp hL_cont.continuousOn fun s hs ↦
          hcth_sub (hcth s hs))
        (fun s hs ↦ by
          have hs_stab := hcth_sub (hcth s (Set.Ico_subset_Icc_self hs))
          have hds : HasDerivAt L_flow
              (cutoffWeight K₀ δ (L_flow s) • (-gradient (innovLoss A C Qw Rv) (L_flow s))) s := by
            rw [← gradFlowRHS_eq_neg_gradient hQw.isHermitian.isSymm hRv.isHermitian.isSymm hs_stab]
            exact hL_deriv s
          exact ((hasDerivAt_innovLoss_comp hs_stab hds).congr_deriv (by
            rw [real_inner_matrix_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, mul_neg]
            )).hasDerivWithinAt)
        (fun s _ ↦ by
          rw [neg_zero, zero_mul]
          exact neg_nonpos.mpr (mul_nonneg (le_max_left _ _) (sq_nonneg _)))
        ⟨hT, le_rfl⟩
  have hL_in_U : ∀ t ≥ 0, L_flow t ∈ U := fun t ht ↦ by
    by_contra hnot
    let S : Set ℝ := {s ∈ Set.Icc 0 t | L_flow s ∉ U}
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (Metric.isOpen_thickening.isClosed_compl.preimage hL_cont)
    let tstar := sInf S
    have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hnot⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have htstar_pos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h0 ↦
      hmem.2 (h0 ▸ hL_zero.symm ▸ Metric.self_subset_thickening (half_pos hδ) K₀ hL₀_mem)
    have hIco_U : ∀ s ∈ Set.Ico 0 tstar, L_flow s ∈ U := fun s hs ↦ by
      by_contra hsU; exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hsU⟩)
    have hIcc_cth : ∀ s ∈ Set.Icc 0 tstar, L_flow s ∈ Metric.cthickening (δ / 2) K₀ := fun s hs ↦ by
      rcases hs.2.eq_or_lt with hs_eq | hlt
      · rw [hs_eq]
        have hne : (𝓝[Set.Ico 0 tstar] tstar).NeBot :=
          nhdsWithin_Ico_eq_nhdsLT htstar_pos ▸ inferInstance
        exact Metric.closure_thickening_subset_cthickening (δ / 2) K₀ (mem_closure_of_tendsto
          (hL_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall hIco_U))
      · exact Metric.thickening_subset_cthickening (δ / 2) K₀ (hIco_U s ⟨hs.1, hlt⟩)
    exact hmem.2 (Metric.self_subset_thickening (half_pos hδ) K₀ (mem_sublevelSet_iff.mpr
      ⟨hcth_sub (hIcc_cth tstar ⟨htstar_pos.le, le_rfl⟩), hJ_le tstar htstar_pos.le hIcc_cth⟩))
  have hL_in_K₀ : ∀ t ≥ 0, L_flow t ∈ K₀ := fun t ht ↦ mem_sublevelSet_iff.mpr
    ⟨hU_sub (hL_in_U t ht), hJ_le t ht fun s hs ↦
      Metric.thickening_subset_cthickening (δ / 2) K₀ (hL_in_U s hs.1)⟩
  refine ⟨L_flow, hL_zero, fun t ht ↦ ⟨hL_in_K₀ t ht, ?_⟩⟩
  have hfeq : f_ext (L_flow t) = -gradient (innovLoss A C Qw Rv) (L_flow t) := by
    dsimp only [f_ext]; rw [cutoffWeight_eq_one (hL_in_K₀ t ht), one_smul]
    exact gradFlowRHS_eq_neg_gradient hQw.isHermitian.isSymm hRv.isHermitian.isSymm
      (hU_sub (hL_in_U t ht))
  have hdt := hL_deriv t; rwa [hfeq] at hdt

/-- **Forward uniqueness of stabilizing gradient flow**: any two trajectories
$L_1, L_2 : \mathbb{R} \to \mathbb{R}^{n \times p}$ remaining in $\mathcal{S}$ for $t \ge 0$
and solving $\dot{L}_i(t) = -\nabla J_{\mathrm{innov}}(L_i(t))$ with $L_1(0) = L_2(0)$ agree for
all $t \ge 0$. -/
theorem eq_of_gradFlow {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} {L₁ L₂ : ℝ → Matrix n p ℝ}
    (hL₁_stab : ∀ t ≥ 0, L₁ t ∈ stabilizingGains A C)
    (hL₂_stab : ∀ t ≥ 0, L₂ t ∈ stabilizingGains A C)
    (hL₁_deriv : ∀ t ≥ 0, HasDerivAt L₁ (-gradient (innovLoss A C Qw Rv) (L₁ t)) t)
    (hL₂_deriv : ∀ t ≥ 0, HasDerivAt L₂ (-gradient (innovLoss A C Qw Rv) (L₂ t)) t)
    (h0 : L₁ 0 = L₂ 0) : ∀ t ≥ 0, L₁ t = L₂ t := by
  intro T hT
  have hL₁_c : ContinuousOn L₁ (Set.Icc 0 T) :=
    fun s hs ↦ (hL₁_deriv s hs.1).continuousAt.continuousWithinAt
  have hL₂_c : ContinuousOn L₂ (Set.Icc 0 T) :=
    fun s hs ↦ (hL₂_deriv s hs.1).continuousAt.continuousWithinAt
  let K_T : Set (Matrix n p ℝ) := (L₁ '' Set.Icc 0 T) ∪ (L₂ '' Set.Icc 0 T)
  obtain ⟨δ, _, L_G, hδ, _, hL_G, _, _, hG_lip⟩ := lipschitzOnWith_of_contDiffOn_of_isCompact
    (contDiffOn_neg_gradient_innovLoss A C Qw Rv) ((isCompact_Icc.image_of_continuousOn
      hL₁_c).union (isCompact_Icc.image_of_continuousOn hL₂_c))
    ⟨L₁ 0, Or.inl ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩ (by
      rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩); exacts [hL₁_stab s hs.1, hL₂_stab s hs.1])
  have hle : ∀ s ∈ Set.Ico 0 T, 2 * ⟪L₁ s - L₂ s,
      (-gradient (innovLoss A C Qw Rv) (L₁ s)) - (-gradient (innovLoss A C Qw Rv) (L₂ s))⟫_ℝ ≤
      -(-(2 * L_G)) * ‖L₁ s - L₂ s‖ ^ 2 := fun s hs ↦ by
    have hK_sub := (Metric.self_subset_thickening (half_pos hδ) K_T).trans
      (Metric.thickening_subset_cthickening (δ / 2) K_T)
    have hlip : ‖(-gradient (innovLoss A C Qw Rv) (L₁ s)) -
        (-gradient (innovLoss A C Qw Rv) (L₂ s))‖ ≤ L_G * ‖L₁ s - L₂ s‖ := by
      simpa [dist_eq_norm, Real.coe_toNNReal _ hL_G] using hG_lip.dist_le_mul _
        (hK_sub (Or.inl ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩)) _
        (hK_sub (Or.inr ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩))
    have hin := (real_inner_le_norm (L₁ s - L₂ s) _).trans
      (mul_le_mul_of_nonneg_left hlip (norm_nonneg _))
    linarith [show ‖L₁ s - L₂ s‖ * (L_G * ‖L₁ s - L₂ s‖) = L_G * ‖L₁ s - L₂ s‖ ^ 2 by ring]
  have hVT := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (((hL₁_c.sub hL₂_c).norm).pow 2)
    (fun s hs ↦ hasDerivWithinAt_frobenius_norm_sq
      ((hL₁_deriv s hs.1).sub (hL₂_deriv s hs.1)).hasDerivWithinAt) hle ⟨hT, le_rfl⟩
  simp only [Pi.pow_apply, Pi.sub_apply, h0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul] at hVT
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hVT (sq_nonneg _))))

end SublevelInvarianceAndFlow

section MainConvergence

variable {n p : Type*} [Nonempty n] [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

private lemma tendsto_kalmanGain_of_gradFlow {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hobs : Matrix.IsObservable A (C * A))
    (hQw : Qw.PosDef) (hRv : Rv.PosDef) {L : ℝ → Matrix n p ℝ}
    (hL_stab : ∀ t ≥ 0, L t ∈ stabilizingGains A C)
    (hL_deriv : ∀ t ≥ 0, HasDerivAt L (-gradient (innovLoss A C Qw Rv) (L t)) t) :
    Tendsto L atTop (𝓝 (kalmanGain A C Qw Rv)) := by
  classical
  have hdet := (isObservable_of_isObservable_mul hobs).isDetectable
  have hL₀ := hL_stab 0 le_rfl; have hinv := sublevelSet_forward_invariant hL_stab hL_deriv
  let K₀ := sublevelSet A C Qw Rv (L 0)
  have hL₀_mem : L 0 ∈ K₀ := mem_sublevelSet_iff.mpr ⟨hL₀, le_rfl⟩
  have hK₀_sub : K₀ ⊆ stabilizingGains A C := fun _ hX ↦ (mem_sublevelSet_iff.mp hX).1
  let g₀ : Matrix n p ℝ → Matrix n p ℝ :=
    fun X ↦ (2 : ℝ) • (obsGramian A C X * crossCov A C Qw Rv X)
  obtain ⟨δ, _, hδ, hsub_δ, hf_lip⟩ := exists_cutoff_lipschitz_extension
    (contDiffOn_gradFlowRHS A C Qw Rv) (isCompact_sublevelSet hobs hQw hRv (L 0))
    ⟨L 0, hL₀_mem⟩ hK₀_sub
  let χ : Matrix n p ℝ → ℝ := fun X ↦ min 1 (Metric.infDist X K₀ / (δ / 2))
  let f_ext : Matrix n p ℝ → Matrix n p ℝ := fun X ↦ cutoffWeight K₀ δ X • g₀ X
  let V_ext : Matrix n p ℝ → ℝ := fun X ↦
    (1 - χ X) * (if X ∈ stabilizingGains A C then innovLoss A C Qw Rv X else 0) +
      χ X * (innovLoss A C Qw Rv (L 0) + 1 + ‖X‖)
  let W_ext : Matrix n p ℝ → ℝ := fun X ↦ cutoffWeight K₀ δ X * ‖g₀ X‖ ^ 2
  have hχ_zero : ∀ X ∈ K₀, χ X = 0 := fun X hX ↦ by
    dsimp only [χ]; rw [Metric.infDist_zero_of_mem hX, zero_div, min_eq_right zero_le_one]
  have hχ_one : ∀ X ∉ Metric.cthickening (δ / 2) K₀, χ X = 1 := fun X hX ↦ by
    rw [mem_cthickening_iff_infDist_le ⟨L 0, hL₀_mem⟩ (half_pos hδ).le, not_le] at hX
    exact min_eq_left ((one_le_div (half_pos hδ)).mpr hX.le)
  have hV_stab : ∀ {Y}, Y ∈ stabilizingGains A C → V_ext Y = (1 - χ Y) * innovLoss A C Qw Rv Y +
      χ Y * (innovLoss A C Qw Rv (L 0) + 1 + ‖Y‖) := fun hY ↦ by
    dsimp only [V_ext]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hY h]
  have hU₁ : Metric.thickening δ K₀ ⊆ stabilizingGains A C :=
    (Metric.thickening_subset_cthickening δ K₀).trans hsub_δ
  have hnhds₁ : ∀ {X}, X ∈ Metric.cthickening (δ / 2) K₀ → Metric.thickening δ K₀ ∈ 𝓝 X :=
    fun h ↦ Metric.isOpen_thickening.mem_nhds
      (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K₀ h)
  have hnhds₂ : ∀ {X}, X ∉ Metric.cthickening (δ / 2) K₀ →
      (Metric.cthickening (δ / 2) K₀)ᶜ ∈ 𝓝 X :=
    fun h ↦ (Metric.isClosed_cthickening (δ := δ / 2) (E := K₀)).isOpen_compl.mem_nhds h
  have hχ_c : Continuous χ :=
    continuous_const.min ((Metric.continuous_infDist_pt K₀).div_const _)
  have hV_cont : Continuous V_ext := continuous_iff_continuousAt.mpr fun X ↦ by
    by_cases h : X ∈ Metric.cthickening (δ / 2) K₀
    · exact (((((continuous_const.sub hχ_c).continuousOn.mul ((contDiffOn_innovLoss A C Qw
          Rv).continuousOn.mono hU₁)).add (hχ_c.continuousOn.mul
          (continuous_const.add continuous_norm).continuousOn)).continuousAt
        (hnhds₁ h))).congr (Eventually.mono (hnhds₁ h) fun Y hY ↦ (hV_stab (hU₁ hY)).symm)
    · exact (continuousAt_const.add continuous_norm.continuousAt).congr
        (Eventually.mono (hnhds₂ h) fun Y hY ↦ by
          dsimp only [V_ext]; rw [hχ_one Y hY, sub_self, zero_mul, zero_add, one_mul]; rfl)
  have hW_cont : Continuous W_ext := continuous_iff_continuousAt.mpr fun X ↦ by
    by_cases h : X ∈ Metric.cthickening (δ / 2) K₀
    · exact (((continuous_const.max (continuous_const.sub
        ((Metric.continuous_infDist_pt K₀).div_const _))).continuousOn).mul
        ((continuous_norm.comp_continuousOn ((contDiffOn_gradFlowRHS A C Qw
          Rv).continuousOn.mono hU₁)).pow 2)).continuousAt (hnhds₁ h)
    · exact (continuousAt_const (y := (0 : ℝ))).congr (Eventually.mono (hnhds₂ h) fun Y hY ↦ by
        simp only [W_ext, cutoffWeight_eq_zero ⟨L 0, hL₀_mem⟩ hδ
          fun h' ↦ hY (Metric.thickening_subset_cthickening (δ / 2) K₀ h'), zero_mul])
  have hV_sub_eq : {y : Matrix n p ℝ | V_ext y ≤ V_ext (L 0)} = K₀ := by
    have hVL₀ : V_ext (L 0) = innovLoss A C Qw Rv (L 0) := by
      rw [hV_stab hL₀, hχ_zero (L 0) hL₀_mem]; ring
    ext y; change V_ext y ≤ V_ext (L 0) ↔ y ∈ K₀; rw [hVL₀]; constructor
    · intro hy; by_cases hy_stab : y ∈ stabilizingGains A C
      · by_contra hy_not
        have hJ_lt := lt_of_not_ge fun hle ↦ hy_not (mem_sublevelSet_iff.mpr ⟨hy_stab, hle⟩)
        rw [hV_stab hy_stab] at hy
        have hχ_nn : 0 ≤ χ y :=
          le_min zero_le_one (div_nonneg Metric.infDist_nonneg (half_pos hδ).le)
        have hχ1 : χ y ≤ 1 := min_le_left _ _
        rcases hχ_nn.eq_or_lt with hχ0 | hχ_pos
        · rw [← hχ0, sub_zero, one_mul, zero_mul, add_zero] at hy; linarith
        · linarith [mul_le_mul_of_nonneg_left hJ_lt.le (sub_nonneg.mpr hχ1),
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg y] :
              innovLoss A C Qw Rv (L 0) < innovLoss A C Qw Rv (L 0) + 1 + ‖y‖) hχ_pos]
      · have hnot_cth : y ∉ Metric.cthickening (δ / 2) K₀ := fun hc ↦
          hy_stab (hsub_δ (Metric.cthickening_mono (half_le_self hδ.le) K₀ hc))
        dsimp only [V_ext] at hy; rw [hχ_one y hnot_cth] at hy; linarith [norm_nonneg y]
    · intro hy; rw [hV_stab (hK₀_sub hy), hχ_zero y hy]; linarith [(mem_sublevelSet_iff.mp hy).2]
  refine ODE.tendsto_of_lasalle (vd := fun t ↦ -‖gradient (innovLoss A C Qw Rv) (L t)‖ ^ 2)
    hf_lip.continuous (fun t ht ↦ ?_) hV_cont
    (hV_sub_eq ▸ isCompact_sublevelSet hobs hQw hRv (L 0)) hW_cont
    (fun _ ↦ mul_nonneg (le_max_left _ _) (sq_nonneg _))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun z _ hz t ht ↦ ?_)
  · have hf_eq : f_ext (L t) = -gradient (innovLoss A C Qw Rv) (L t) := by
      dsimp only [f_ext]; rw [cutoffWeight_eq_one (hinv t ht).2.2, one_smul]
      exact gradFlowRHS_eq_neg_gradient hQw.isHermitian.isSymm hRv.isHermitian.isSymm (hL_stab t ht)
    have hdt := hL_deriv t ht; rw [← hf_eq] at hdt; exact hdt
  · have h_eqOn : ∀ s ∈ Set.Ici t, (V_ext ∘ L) s = innovLoss A C Qw Rv (L s) := fun s hs ↦ by
      rw [Function.comp_apply, hV_stab (hL_stab s (ht.trans hs)),
        hχ_zero (L s) (hinv s (ht.trans hs)).2.2]; ring
    exact ((hinv t ht).1.hasDerivWithinAt).congr h_eqOn (h_eqOn t le_rfl)
  · have hgrad_eq : ‖gradient (innovLoss A C Qw Rv) (L t)‖ ^ 2 = ‖g₀ (L t)‖ ^ 2 := by
      rw [← norm_neg,
        ← gradFlowRHS_eq_neg_gradient hQw.isHermitian.isSymm hRv.isHermitian.isSymm (hL_stab t ht)]
    dsimp only [W_ext]; rw [cutoffWeight_eq_one (hinv t ht).2.2, one_mul, hgrad_eq]
  · have hztK : z t ∈ K₀ := hV_sub_eq ▸ (hz t ht).1
    have hW0 : ‖g₀ (z t)‖ ^ 2 = 0 := by
      simpa [W_ext, cutoffWeight_eq_one hztK] using (hz t ht).2
    have hg0 : obsGramian A C (z t) * crossCov A C Qw Rv (z t) = 0 :=
      (smul_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hW0))).resolve_left two_ne_zero
    have hWo := (Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_obsGramian_of_isObservable_mul hobs (hK₀_sub hztK)).isUnit
    exact eq_kalmanGain_of_crossCov_eq_zero hdet hQw hRv (hK₀_sub hztK) (by
      simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hWo] using
        congrArg ((obsGramian A C (z t))⁻¹ * ·) hg0)

private lemma exp_decay_of_gradFlow {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hobs : Matrix.IsObservable A (C * A))
    (hstab : Matrix.IsStabilizable A (CFC.sqrt Qw)) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L : ℝ → Matrix n p ℝ} (hL_stab : ∀ t ≥ 0, L t ∈ stabilizingGains A C)
    (hL_deriv : ∀ t ≥ 0, HasDerivAt L (-gradient (innovLoss A C Qw Rv) (L t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    let Lkf := kalmanGain A C Qw Rv
    let κ := minObsGramianEig A C Qw Rv (L 0)
    let c := lossCrossCovRatio A C Qw Rv (L 0) Lkf
    innovLoss A C Qw Rv (L t) - innovLoss A C Qw Rv Lkf ≤
      Real.exp (-4 * (κ ^ 2 / c) * t) * (innovLoss A C Qw Rv (L 0) - innovLoss A C Qw Rv Lkf) := by
  intro Lkf κ c
  have hdet := (isObservable_of_isObservable_mul hobs).isDetectable
  have hL₀ := hL_stab 0 le_rfl; have hinv := sublevelSet_forward_invariant hL_stab hL_deriv
  by_cases hEq : L 0 = Lkf
  · have hle1 : innovLoss A C Qw Rv (L t) ≤ innovLoss A C Qw Rv Lkf := by
      simpa only [hEq] using (mem_sublevelSet_iff.mp (hinv t ht).2.2).2
    rw [hEq, sub_self, mul_zero,
      le_antisymm hle1 (innovLoss_kalmanGain_le hdet hQw hRv (hL_stab t ht)), sub_self]
  · have hκ_pos : 0 < κ := minObsGramianEig_pos hobs hQw hRv hL₀
    have hc_pos : 0 < c := lossCrossCovRatio_pos_of_ne hobs hstab hQw hRv hL₀ hEq
    let V : ℝ → ℝ := fun s ↦ innovLoss A C Qw Rv (L s) - innovLoss A C Qw Rv Lkf
    have hle : ∀ s ∈ Set.Ici 0, -‖gradient (innovLoss A C Qw Rv) (L s)‖ ^ 2 ≤
        -(4 * (κ ^ 2 / c)) * V s := fun s hs ↦ by
      have hs_stab := hL_stab s hs; have hs_K₀ := (hinv s hs).2.2
      have hκ_le := minObsGramianEig_le hobs hQw hRv hL₀ hs_K₀
      have hgrad_norm : ‖gradient (innovLoss A C Qw Rv) (L s)‖ ^ 2 =
          4 * ‖obsGramian A C (L s) * crossCov A C Qw Rv (L s)‖ ^ 2 := by
        rw [← norm_neg,
          ← gradFlowRHS_eq_neg_gradient hQw.isHermitian.isSymm hRv.isHermitian.isSymm hs_stab,
          norm_smul, Real.norm_eq_abs, mul_pow]; norm_num
      have hspec : κ ^ 2 * ‖crossCov A C Qw Rv (L s)‖ ^ 2 ≤
          ‖obsGramian A C (L s) * crossCov A C Qw Rv (L s)‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right (by nlinarith [hκ_pos, hκ_le]) (sq_nonneg _)).trans
          ((minEigenvalue_sq_mul_norm_sq_le_norm_mul_sq
            (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmObsGramian A C (L s)))
            (hκ_pos.le.trans hκ_le) (crossCov A C Qw Rv (L s))).trans_eq
            (by rw [symmObsGramian_eq hs_stab]))
      have hPL := innovLoss_sub_le_lossCrossCovRatio_mul hobs hstab hQw hRv hs_K₀
      have hstep : (κ ^ 2 / c) * V s ≤ ‖obsGramian A C (L s) * crossCov A C Qw Rv (L s)‖ ^ 2 :=
        calc (κ ^ 2 / c) * V s ≤ (κ ^ 2 / c) * (c * ‖crossCov A C Qw Rv (L s)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hPL (by positivity)
          _ = κ ^ 2 * ‖crossCov A C Qw Rv (L s)‖ ^ 2 := by field_simp [hc_pos.ne']
          _ ≤ ‖obsGramian A C (L s) * crossCov A C Qw Rv (L s)‖ ^ 2 := hspec
      rw [hgrad_norm]; linarith
    simpa only [V, sub_zero, neg_mul, mul_comm (V 0)] using
      ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (fun s hs ↦ ((hinv s hs).1.sub_const _).continuousAt.continuousWithinAt)
        (fun s hs ↦ ((hinv s hs).1.sub_const _).hasDerivWithinAt) hle ht

/-- **Main convergence theorem for gradient descent on innovations loss**: under observability
of $(A, C A)$, stabilizability of
$(A, \sqrt{Q_w})$, and $Q_w, R_v \succ 0$, any stabilizing solution $L(t)$ to
$\dot{L}(t) = -\nabla J_{\mathrm{innov}}(L(t))$ satisfies $L(t) \to L_{\mathrm{KF}}$,
$\kappa > 0$, $0 \le c < \infty$ (with $c > 0$ when $L(0) \neq L_{\mathrm{KF}}$), and
$J_{\mathrm{innov}}(L(t)) - J_{\mathrm{innov}}(L_{\mathrm{KF}}) \le
e^{-4(\kappa^2/c)t}(J_{\mathrm{innov}}(L(0)) - J_{\mathrm{innov}}(L_{\mathrm{KF}}))$. -/
theorem convergence_main {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Qw : Matrix n n ℝ}
    {Rv : Matrix p p ℝ} (hobs : Matrix.IsObservable A (C * A))
    (hstab : Matrix.IsStabilizable A (CFC.sqrt Qw)) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L : ℝ → Matrix n p ℝ} (hL_stab : ∀ t ≥ 0, L t ∈ stabilizingGains A C)
    (hL_deriv : ∀ t ≥ 0, HasDerivAt L (-gradient (innovLoss A C Qw Rv) (L t)) t) :
    let Lkf := kalmanGain A C Qw Rv
    let κ := minObsGramianEig A C Qw Rv (L 0)
    let c := lossCrossCovRatio A C Qw Rv (L 0) Lkf
    Tendsto L atTop (𝓝 Lkf) ∧ 0 < κ ∧ 0 ≤ c ∧
    BddAbove ((fun X ↦ (innovLoss A C Qw Rv X - innovLoss A C Qw Rv Lkf) /
      ‖crossCov A C Qw Rv X‖ ^ 2) '' (sublevelSet A C Qw Rv (L 0) \ {Lkf})) ∧
    (L 0 ≠ Lkf → 0 < c) ∧
    ∀ t ≥ 0, innovLoss A C Qw Rv (L t) - innovLoss A C Qw Rv Lkf ≤
      Real.exp (-4 * (κ ^ 2 / c) * t) * (innovLoss A C Qw Rv (L 0) - innovLoss A C Qw Rv Lkf) :=
  ⟨tendsto_kalmanGain_of_gradFlow hobs hQw hRv hL_stab hL_deriv,
    minObsGramianEig_pos hobs hQw hRv (hL_stab 0 le_rfl),
    lossCrossCovRatio_nonneg (isObservable_of_isObservable_mul hobs).isDetectable hQw hRv (L 0),
    bddAbove_lossCrossCovRatio hobs hstab hQw hRv (L 0),
    fun hne ↦ lossCrossCovRatio_pos_of_ne hobs hstab hQw hRv (hL_stab 0 le_rfl) hne,
    fun _ ht ↦ exp_decay_of_gradFlow hobs hstab hQw hRv hL_stab hL_deriv ht⟩

/-- **Combined existence, uniqueness, and global geometric convergence** of the innovations-loss
gradient flow initialized at any $L_0 \in \mathcal{S}$. -/
theorem existsUnique_gradFlow_convergence {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hobs : Matrix.IsObservable A (C * A))
    (hstab : Matrix.IsStabilizable A (CFC.sqrt Qw)) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L₀ : Matrix n p ℝ} (hL₀ : L₀ ∈ stabilizingGains A C) :
    ∃ L : ℝ → Matrix n p ℝ,
      L 0 = L₀ ∧
      (∀ t ≥ 0, L t ∈ sublevelSet A C Qw Rv L₀ ∧
        HasDerivAt L (-gradient (innovLoss A C Qw Rv) (L t)) t) ∧
      (∀ L' : ℝ → Matrix n p ℝ, L' 0 = L₀ →
        (∀ t ≥ 0, L' t ∈ stabilizingGains A C ∧
          HasDerivAt L' (-gradient (innovLoss A C Qw Rv) (L' t)) t) →
        ∀ t ≥ 0, L' t = L t) ∧
      let Lkf := kalmanGain A C Qw Rv
      let κ := minObsGramianEig A C Qw Rv L₀
      let c := lossCrossCovRatio A C Qw Rv L₀ Lkf
      Tendsto L atTop (𝓝 Lkf) ∧ 0 < κ ∧ 0 ≤ c ∧
      BddAbove ((fun X ↦ (innovLoss A C Qw Rv X - innovLoss A C Qw Rv Lkf) /
        ‖crossCov A C Qw Rv X‖ ^ 2) '' (sublevelSet A C Qw Rv L₀ \ {Lkf})) ∧
      (L₀ ≠ Lkf → 0 < c) ∧
      ∀ t ≥ 0, innovLoss A C Qw Rv (L t) - innovLoss A C Qw Rv Lkf ≤
        Real.exp (-4 * (κ ^ 2 / c) * t) * (innovLoss A C Qw Rv L₀ - innovLoss A C Qw Rv Lkf) := by
  obtain ⟨L, hL0, hL_flow⟩ := exists_gradFlow hobs hQw hRv hL₀
  have hL_stab : ∀ t ≥ 0, L t ∈ stabilizingGains A C :=
    fun t ht ↦ (mem_sublevelSet_iff.mp (hL_flow t ht).1).1
  have hL_deriv : ∀ t ≥ 0, HasDerivAt L (-gradient (innovLoss A C Qw Rv) (L t)) t :=
    fun t ht ↦ (hL_flow t ht).2
  have hconv := convergence_main hobs hstab hQw hRv hL_stab hL_deriv; rw [hL0] at hconv
  exact ⟨L, hL0, hL_flow, fun L' hL'0 hL'_flow ↦ eq_of_gradFlow (fun s hs ↦ (hL'_flow s hs).1)
    hL_stab (fun s hs ↦ (hL'_flow s hs).2) hL_deriv (hL'0.trans hL0.symm), hconv⟩

end MainConvergence

section NondegenerateWitness

/-- Non-degenerate $2 \times 2$ Schur-stable state transition matrix
$A = \begin{pmatrix} 1/2 & 1 \\ 0 & 1/2 \end{pmatrix}$. -/
def witnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 / 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 / 2

/-- Non-degenerate observation matrix $C = \begin{pmatrix} 1 & 0 \end{pmatrix}$. -/
def witnessC : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => 0

/-- Identity process noise covariance $Q_w = I_2$ for the non-degenerate witness. -/
def witnessQw : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Identity measurement noise covariance $R_v = 1$ for the non-degenerate witness. -/
def witnessRv : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Initial zero gain $L_0 = 0 \in \mathcal{S}$ for the non-degenerate witness. -/
def witnessL₀ : Matrix (Fin 2) (Fin 1) ℝ := 0

private lemma witnessA_pow_succ (k : ℕ) :
    witnessA ^ (k + 1) = Matrix.of fun
      | 0, 0 => (1 / 2 : ℝ) ^ (k + 1) | 0, 1 => ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k
      | 1, 0 => 0 | 1, 1 => (1 / 2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [witnessA]
  | succ k ih =>
    rw [pow_succ, ih]; ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessA, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    ring

private lemma isSchurStable_witnessA : witnessA.IsSchurStable := by
  have hmul : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun k ↦ by
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k := by
        push_cast; linarith [one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) k]
      calc ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k
          ≤ (2 * (3 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k := by gcongr
        _ = 2 * (3 / 4 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; norm_num)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1)).const_mul 2)
  rw [Matrix.isSchurStable_iff]
  refine (tendsto_add_atTop_iff_nat 1).mp
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_)
  have ht := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  simp only [witnessA_pow_succ, Matrix.of_apply, Matrix.zero_apply]; fin_cases i <;> fin_cases j
  exacts [ht, hmul, tendsto_const_nhds, ht]

/-- **Non-degenerate intended-domain joint satisfiability witness**: the system
`witnessA`, `witnessC`, `witnessQw = I₂`, `witnessRv = 1` with initial gain `witnessL₀ = 0`
simultaneously satisfies all hypotheses of `convergence_main` and
`existsUnique_gradFlow_convergence` with $L_0 \neq L_{\mathrm{KF}}$, admitting a unique global
stabilizing gradient flow converging to $L_{\mathrm{KF}}$ at a strictly positive rate. -/
theorem nondegenerate_kalman_gradient_witness :
    Matrix.IsObservable witnessA (witnessC * witnessA) ∧
    Matrix.IsStabilizable witnessA (CFC.sqrt witnessQw) ∧
    witnessQw.PosDef ∧ witnessRv.PosDef ∧
    witnessL₀ ∈ stabilizingGains witnessA witnessC ∧
    witnessL₀ ≠ kalmanGain witnessA witnessC witnessQw witnessRv ∧
    ∃ L : ℝ → Matrix (Fin 2) (Fin 1) ℝ, L 0 = witnessL₀ ∧
      (∀ t ≥ 0, L t ∈ stabilizingGains witnessA witnessC ∧
        HasDerivAt L (-gradient (innovLoss witnessA witnessC witnessQw witnessRv) (L t)) t) ∧
      (∀ L' : ℝ → Matrix (Fin 2) (Fin 1) ℝ, L' 0 = witnessL₀ →
        (∀ t ≥ 0, L' t ∈ stabilizingGains witnessA witnessC ∧
          HasDerivAt L'
            (-gradient (innovLoss witnessA witnessC witnessQw witnessRv) (L' t)) t) →
        ∀ t ≥ 0, L' t = L t) ∧
      Tendsto L atTop (𝓝 (kalmanGain witnessA witnessC witnessQw witnessRv)) := by
  have hobs : Matrix.IsObservable witnessA (witnessC * witnessA) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx
    have h0 := congr_fun (hx 0) 0; have h1 := congr_fun (hx 1) 0
    simp only [pow_zero, pow_one, witnessA, witnessC, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue] at h0 h1
    norm_num at h0 h1
    have hx0 : x 0 = 0 := (by linarith); have hx1 : x 1 = 0 := (by linarith)
    ext i; fin_cases i <;> assumption
  have hQw : witnessQw.PosDef := Matrix.PosDef.one; have hRv : witnessRv.PosDef := Matrix.PosDef.one
  have hL₀ : witnessL₀ ∈ stabilizingGains witnessA witnessC := by
    rw [mem_stabilizingGains_iff_isSchurStable, closedLoopF_def, witnessL₀, Matrix.zero_mul,
      sub_zero, Matrix.one_mul]; exact isSchurStable_witnessA
  have hne : witnessL₀ ≠ kalmanGain witnessA witnessC witnessQw witnessRv := by
    intro heq
    have hK0 := crossCov_kalmanGain_eq_zero (isObservable_of_isObservable_mul hobs).isDetectable
      hQw hRv (A := witnessA) (C := witnessC)
    have hK_val : crossCov witnessA witnessC witnessQw witnessRv witnessL₀ =
        aPrioriErrorCov witnessA witnessC witnessQw witnessRv witnessL₀ * witnessCᵀ := by
      simp [crossCov_eq_aPriori, witnessL₀]
    have h00 :
        (aPrioriErrorCov witnessA witnessC witnessQw witnessRv witnessL₀ * witnessCᵀ) 0 0 = 0 :=
      congr_fun (congr_fun (hK_val ▸ heq ▸ hK0) 0) 0
    have hmul00 :
        (aPrioriErrorCov witnessA witnessC witnessQw witnessRv witnessL₀ * witnessCᵀ) 0 0 =
          aPrioriErrorCov witnessA witnessC witnessQw witnessRv witnessL₀ 0 0 := by
      simp [witnessC, Matrix.mul_apply, Fin.sum_univ_two]
    linarith [(posDef_aPrioriErrorCov hQw hRv hL₀).diag_pos (i := 0)]
  obtain ⟨L, hL0, hL_flow, hL_uniq, hL_tend, -⟩ :=
    existsUnique_gradFlow_convergence hobs (isStabilizable_sqrt_of_posDef witnessA hQw) hQw hRv hL₀
  exact ⟨hobs, isStabilizable_sqrt_of_posDef witnessA hQw, hQw, hRv, hL₀, hne, L, hL0,
    fun t ht ↦ ⟨(mem_sublevelSet_iff.mp (hL_flow t ht).1).1, (hL_flow t ht).2⟩,
    hL_uniq, hL_tend⟩

end NondegenerateWitness

end Papers.arxiv_2507_14354
