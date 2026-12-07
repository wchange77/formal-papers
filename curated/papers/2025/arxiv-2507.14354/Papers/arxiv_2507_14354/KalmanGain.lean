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

public import Papers.arxiv_2507_14354.Coercivity
public import Papers.arxiv_2507_14354.Gradient
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.Matrix.PosDef

/-!
# Steady-State Kalman Gain, Optimality, and Local Quadratic Bounds

Develops the steady-state Kalman filter via the dual DARE, proves global/strict optimality of
$L_{\mathrm{KF}}$, establishes `HasFDerivAt (aPrioriErrorCov ...) 0 L_KF` and nondegeneracy of
$dK(L_{\mathrm{KF}})$, and proves $\kappa > 0$ and finiteness of $c$ on $\mathcal{L}_0$.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2507.14354`): Section 2
(`L_{\mathrm{KF}}`) and Section 4. No errata in this module;
see `README.md#formalization-notes` for `\label{lemma:ratio_quadratic}`.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_14354

/-- Local normability instance for finite real matrices under the Frobenius norm. -/
local instance instMatrixIsNormableSpaceKalman {a b : Type*} [Finite a] [Finite b] :
    IsNormableSpace ℝ (Matrix a b ℝ) :=
  let _ : Fintype a := Fintype.ofFinite a; let _ : Fintype b := Fintype.ofFinite b
  @instIsNormableSpace ℝ (Matrix a b ℝ) _
    Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusNormedSpace

/-- Local operator-norm `NormedAddCommGroup` on `Matrix a b ℝ →L[ℝ] Matrix c d ℝ`. -/
@[instance_reducible]
local instance (priority := 10) instMatrixCLMNormedAddCommGroupKalman {a b c d : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype d] :
    NormedAddCommGroup (Matrix a b ℝ →L[ℝ] Matrix c d ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (Matrix a b ℝ) (Matrix c d ℝ)
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedAddCommGroup
    _ _ Matrix.frobeniusNormedSpace Matrix.frobeniusNormedSpace (RingHom.id ℝ) _

/-- Local operator-norm `NormedSpace ℝ` on `Matrix a b ℝ →L[ℝ] Matrix c d ℝ`. -/
@[instance_reducible]
local instance (priority := 10) instMatrixCLMNormedSpaceKalman {a b c d : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype d] :
    NormedSpace ℝ (Matrix a b ℝ →L[ℝ] Matrix c d ℝ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (Matrix a b ℝ) (Matrix c d ℝ)
    Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
    Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
    _ _ Matrix.frobeniusNormedSpace Matrix.frobeniusNormedSpace (RingHom.id ℝ) _ ℝ _ _ _

/-- Local operator-norm `NormedAddCommGroup` on `Matrix a b ℝ →L[ℝ] ℝ`. -/
@[instance_reducible]
local instance (priority := 10) instMatrixDualNormedAddCommGroupKalman {a b : Type*}
    [Fintype a] [Fintype b] : NormedAddCommGroup (Matrix a b ℝ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (Matrix a b ℝ) ℝ
    Matrix.frobeniusNormedAddCommGroup _ _ _ Matrix.frobeniusNormedSpace _ (RingHom.id ℝ) _

/-- Local operator-norm `NormedSpace ℝ` on `Matrix a b ℝ →L[ℝ] ℝ`. -/
@[instance_reducible]
local instance (priority := 10) instMatrixDualNormedSpaceKalman {a b : Type*}
    [Fintype a] [Fintype b] : NormedSpace ℝ (Matrix a b ℝ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (Matrix a b ℝ) ℝ
    Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup _
    _ _ Matrix.frobeniusNormedSpace _ (RingHom.id ℝ) _ ℝ _ _ _

variable {n p : Type*}

section KalmanDARE

/-- Steady-state a priori error covariance $P_\star = \lim_{k\to\infty} \mathcal{T}^k(0)$ for
the dual Riccati recursion of $(A^\top, C^\top, Q_w, R_v)$. -/
def steadyStateAPrioriCov [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) :
    Matrix n n ℝ :=
  Matrix.loewnerLim (Matrix.riccatiIter Aᵀ Cᵀ Qw Rv 0)

/-- Definitional unfolding of `steadyStateAPrioriCov`. -/
lemma steadyStateAPrioriCov_def [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) :
    steadyStateAPrioriCov A C Qw Rv = Matrix.loewnerLim (Matrix.riccatiIter Aᵀ Cᵀ Qw Rv 0) := by
  unfold steadyStateAPrioriCov; rfl

/-- Steady-state Kalman filter gain
$L_{\mathrm{KF}} = P_\star C^\top (C P_\star C^\top + R_v)^{-1}$. -/
def kalmanGain [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) :
    Matrix n p ℝ :=
  ProbabilityTheory.kalmanFilterGain C Rv (steadyStateAPrioriCov A C Qw Rv)

/-- Definitional unfolding of `kalmanGain`. -/
lemma kalmanGain_def [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ) (Rv : Matrix p p ℝ) :
    kalmanGain A C Qw Rv =
      ProbabilityTheory.kalmanFilterGain C Rv (steadyStateAPrioriCov A C Qw Rv) := by
  unfold kalmanGain; rfl

/-- Symmetry-factorization identity $(\sqrt{Q_w})^\top \sqrt{Q_w} = Q_w$ for $Q_w \succeq 0$. -/
lemma cfc_sqrt_transpose_mul_self [Fintype n] {Qw : Matrix n n ℝ} (hQw : Qw.PosSemidef) :
    let _ : DecidableEq n := Classical.decEq n
    (CFC.sqrt Qw)ᵀ * CFC.sqrt Qw = Qw := by
  let _ : DecidableEq n := Classical.decEq n
  dsimp only
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Qw)).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self Qw hQw.nonneg

/-- Any positive definite process noise covariance $Q_w \succ 0$ makes $(A, \sqrt{Q_w})$
stabilizable. -/
theorem isStabilizable_sqrt_of_posDef [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    {Qw : Matrix n n ℝ} (hQw : Qw.PosDef) : Matrix.IsStabilizable A (CFC.sqrt Qw) := by
  have hsq := CFC.sqrt_mul_sqrt_self Qw hQw.posSemidef.nonneg
  have hdet : (CFC.sqrt Qw).det ≠ 0 := fun h ↦ by
    have hp := hQw.det_pos; rw [← hsq, Matrix.det_mul, h, mul_zero] at hp; exact lt_irrefl 0 hp
  rw [Matrix.isStabilizable_iff]; refine ⟨(CFC.sqrt Qw)⁻¹ * A, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.one_mul, sub_self]
  exact Matrix.isSchurStable_zero

/-- The steady-state a priori covariance solves the dual stabilizing DARE for
$(A^\top, C^\top, Q_w, R_v)$. -/
theorem isStabilizingDARE_steadyStateAPrioriCov [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hdet : Matrix.IsDetectable A C)
    (hstab : Matrix.IsStabilizable A (CFC.sqrt Qw)) (hQw : Qw.PosDef) (hRv : Rv.PosDef) :
    Matrix.IsStabilizingDARE Aᵀ Cᵀ Qw Rv (steadyStateAPrioriCov A C Qw Rv) := by
  have hdet' : Matrix.IsDetectable Aᵀ (CFC.sqrt Qw) := by
    have h1 := Matrix.isStabilizable_iff_isDetectable_transpose.mp hstab
    have hsym : (CFC.sqrt Qw)ᵀ = CFC.sqrt Qw := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Qw)).isHermitian.eq
    rwa [hsym] at h1
  have hDARE := Matrix.isStabilizingDARE_loewnerLim_riccatiIter hRv
    (Matrix.isDetectable_iff_isStabilizable_transpose.mp hdet) hdet'
  rwa [cfc_sqrt_transpose_mul_self hQw.posSemidef] at hDARE

/-- Positive definiteness of `steadyStateAPrioriCov` under detectability and $Q_w, R_v \succ 0$. -/
theorem posDef_steadyStateAPrioriCov [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hdet : Matrix.IsDetectable A C) (hQw : Qw.PosDef) (hRv : Rv.PosDef) :
    (steadyStateAPrioriCov A C Qw Rv).PosDef := by
  obtain ⟨hP_psd, hdare⟩ := Matrix.riccatiStep_loewnerLim_riccatiIter hQw.posSemidef hRv
    (Matrix.isDetectable_iff_isStabilizable_transpose.mp hdet)
  set Pstar := Matrix.loewnerLim (Matrix.riccatiIter Aᵀ Cᵀ Qw Rv 0)
  set K := Matrix.lqrGain Aᵀ Cᵀ Rv Pstar
  have hj := Matrix.riccatiStep_eq_joseph Aᵀ Cᵀ hQw.posSemidef hRv hP_psd
  rw [hdare] at hj; rw [steadyStateAPrioriCov_def]; change Pstar.PosDef; rw [hj, add_assoc]
  exact hQw.add_posSemidef (Matrix.PosSemidef.add
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hRv.posSemidef.conjTranspose_mul_mul_same K)
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP_psd.conjTranspose_mul_mul_same (Aᵀ - Cᵀ * K)))

/-- Symmetry of `steadyStateAPrioriCov`. -/
theorem isSymm_steadyStateAPrioriCov [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hdet : Matrix.IsDetectable A C) (hQw : Qw.PosSemidef) (hRv : Rv.PosDef) :
    (steadyStateAPrioriCov A C Qw Rv).IsSymm :=
  (Matrix.riccatiStep_loewnerLim_riccatiIter hQw hRv
    (Matrix.isDetectable_iff_isStabilizable_transpose.mp hdet)).1.isHermitian.isSymm

private lemma transpose_lqrGain_eq_mul_kalmanFilterGain [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) {Rv : Matrix p p ℝ} {P : Matrix n n ℝ}
    (hRv : Rv.IsSymm) (hP : P.IsSymm) :
    (Matrix.lqrGain Aᵀ Cᵀ Rv P)ᵀ = A * ProbabilityTheory.kalmanFilterGain C Rv P := by
  have hS_symm : (Rv + C * P * Cᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hRv.eq, hP.eq, Matrix.mul_assoc]
  rw [Matrix.lqrGain_def, Matrix.lqrControlHessian_def, ProbabilityTheory.kalmanFilterGain_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hP.eq]
  rw [hS_symm.eq, add_comm Rv (C * P * Cᵀ)]; simp only [Matrix.mul_assoc]

private lemma lqrGain_steadyState_eq [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (Qw : Matrix n n ℝ) {Rv : Matrix p p ℝ}
    (hRv : Rv.IsSymm) (hP : (steadyStateAPrioriCov A C Qw Rv).IsSymm) :
    Matrix.lqrGain Aᵀ Cᵀ Rv (steadyStateAPrioriCov A C Qw Rv) = (A * kalmanGain A C Qw Rv)ᵀ := by
  rw [kalmanGain_def, ← transpose_lqrGain_eq_mul_kalmanFilterGain A C hRv hP,
    Matrix.transpose_transpose]

private lemma sub_mul_transpose_eq_transpose_predClosedLoopF [Fintype n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) :
    Aᵀ - Cᵀ * (A * L)ᵀ = (predClosedLoopF A C (A * L))ᵀ := by
  simp only [predClosedLoopF_def, Matrix.transpose_sub, Matrix.transpose_mul]

/-- The steady-state Kalman gain belongs to the stabilizing gain set $\mathcal{S}$. -/
theorem kalmanGain_mem_stabilizingGains [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hdet : Matrix.IsDetectable A C) (hQw : Qw.PosDef) (hRv : Rv.PosDef) :
    kalmanGain A C Qw Rv ∈ stabilizingGains A C := by
  obtain ⟨hP_psd, -, hstab⟩ := Matrix.isStabilizingDARE_iff.mp
    (isStabilizingDARE_steadyStateAPrioriCov hdet (isStabilizable_sqrt_of_posDef A hQw) hQw hRv)
  rw [lqrGain_steadyState_eq A C Qw hRv.isHermitian.isSymm hP_psd.isHermitian.isSymm,
    sub_mul_transpose_eq_transpose_predClosedLoopF, Matrix.isSchurStable_transpose_iff] at hstab
  exact mem_stabilizingGains_iff_mul_mem_predStabilizingGains.mpr
    (mem_predStabilizingGains_iff_isSchurStable.mpr hstab)

/-- The a priori error covariance at `kalmanGain` equals `steadyStateAPrioriCov`. -/
theorem aPrioriErrorCov_kalmanGain [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hdet : Matrix.IsDetectable A C) (hQw : Qw.PosDef) (hRv : Rv.PosDef) :
    aPrioriErrorCov A C Qw Rv (kalmanGain A C Qw Rv) = steadyStateAPrioriCov A C Qw Rv := by
  have hLkf := kalmanGain_mem_stabilizingGains hdet hQw hRv
  rw [aPrioriErrorCov_eq_predSteadyStateErrorCov Qw Rv hLkf]
  obtain ⟨hP_psd, hdare, -⟩ := Matrix.isStabilizingDARE_iff.mp
    (isStabilizingDARE_steadyStateAPrioriCov hdet (isStabilizable_sqrt_of_posDef A hQw) hQw hRv)
  have hstein := Matrix.steinLinearMap_of_dare hQw.posSemidef hRv hP_psd hdare
  rw [lqrGain_steadyState_eq A C Qw hRv.isHermitian.isSymm hP_psd.isHermitian.isSymm,
    sub_mul_transpose_eq_transpose_predClosedLoopF, Matrix.steinLinearMap_apply,
    Matrix.transpose_transpose, Matrix.transpose_transpose] at hstein
  exact (eq_predSteadyStateErrorCov_of_lyap
    (mem_stabilizingGains_iff_mul_mem_predStabilizingGains.mp hLkf)
    (sub_eq_iff_eq_add'.mp hstein)).symm

/-- The steady-state Kalman gain satisfies the orthogonality principle $K(L_{\mathrm{KF}}) = 0$. -/
theorem crossCov_kalmanGain_eq_zero [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hdet : Matrix.IsDetectable A C) (hQw : Qw.PosDef) (hRv : Rv.PosDef) :
    crossCov A C Qw Rv (kalmanGain A C Qw Rv) = 0 := by
  rw [crossCov_eq_aPriori, aPrioriErrorCov_kalmanGain hdet hQw hRv]
  set Pstar := steadyStateAPrioriCov A C Qw Rv
  have hmul := ProbabilityTheory.kalmanFilterGain_mul_kalmanInnovCov C
    (ProbabilityTheory.isUnit_kalmanInnovCov C
      (posDef_steadyStateAPrioriCov hdet hQw hRv).posSemidef hRv)
  rw [ProbabilityTheory.kalmanInnovCov_def, ← kalmanGain_def A C Qw Rv] at hmul
  calc (1 - kalmanGain A C Qw Rv * C) * Pstar * Cᵀ - kalmanGain A C Qw Rv * Rv
      = Pstar * Cᵀ - kalmanGain A C Qw Rv * (C * Pstar * Cᵀ + Rv) := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = 0 := by rw [hmul, sub_self]

/-- Uniqueness of the orthogonality-principle stationary point on $\mathcal{S}$: if
$L \in \mathcal{S}$ and $K(L) = 0$, then $L = L_{\mathrm{KF}}$. -/
theorem eq_kalmanGain_of_crossCov_eq_zero [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hdet : Matrix.IsDetectable A C)
    (hQw : Qw.PosDef) (hRv : Rv.PosDef) {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C)
    (hK : crossCov A C Qw Rv L = 0) : L = kalmanGain A C Qw Rv := by
  set P := aPrioriErrorCov A C Qw Rv L
  have hP_pos := posDef_aPrioriErrorCov hQw hRv hL
  have hL_eq_kf : L = ProbabilityTheory.kalmanFilterGain C Rv P := by
    rw [crossCov_eq_aPriori] at hK
    have hmul : L * (C * P * Cᵀ + Rv) = P * Cᵀ := (sub_eq_zero.mp (by
      simpa only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc,
        sub_sub] using hK)).symm
    rw [ProbabilityTheory.kalmanFilterGain_eq_mul_inv_kalmanInnovCov, ← hmul,
      ← ProbabilityTheory.kalmanInnovCov_def, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (ProbabilityTheory.isUnit_kalmanInnovCov C hP_pos.posSemidef hRv)), Matrix.mul_one]
  have hK_eq_lqr : Matrix.lqrGain Aᵀ Cᵀ Rv P = (A * L)ᵀ := by
    rw [hL_eq_kf, ← transpose_lqrGain_eq_mul_kalmanFilterGain A C hRv.isHermitian.isSymm
      hP_pos.isHermitian.isSymm, Matrix.transpose_transpose]
  have hF_stab : (Aᵀ - Cᵀ * Matrix.lqrGain Aᵀ Cᵀ Rv P).IsSchurStable := by
    rw [hK_eq_lqr, sub_mul_transpose_eq_transpose_predClosedLoopF,
      Matrix.isSchurStable_transpose_iff]
    exact mem_predStabilizingGains_iff_isSchurStable.mp
      (mem_stabilizingGains_iff_mul_mem_predStabilizingGains.mp hL)
  have hP_dare : Matrix.IsStabilizingDARE Aᵀ Cᵀ Qw Rv P := by
    refine Matrix.isStabilizingDARE_iff.mpr ⟨hP_pos.posSemidef, ?_, hF_stab⟩
    rw [Matrix.riccatiStep_eq_joseph Aᵀ Cᵀ hQw.posSemidef hRv hP_pos.posSemidef, hK_eq_lqr,
      sub_mul_transpose_eq_transpose_predClosedLoopF]; simp only [Matrix.transpose_transpose]
    change Qw + A * L * Rv * (A * L)ᵀ +
      predClosedLoopF A C (A * L) * P * (predClosedLoopF A C (A * L))ᵀ = P
    dsimp only [P]; rw [aPrioriErrorCov_eq_predSteadyStateErrorCov Qw Rv hL]
    conv_rhs => rw [predSteadyStateErrorCov_eq Qw Rv
      (mem_stabilizingGains_iff_mul_mem_predStabilizingGains.mp hL)]
    abel
  have hPstar_dare := isStabilizingDARE_steadyStateAPrioriCov hdet
    (isStabilizable_sqrt_of_posDef A hQw) hQw hRv
  rw [hL_eq_kf, Matrix.eq_of_isStabilizingDARE hQw.posSemidef hRv hP_dare hPstar_dare,
    kalmanGain_def]

end KalmanDARE

section JosephOptimality

/-- Exact Joseph comparison identity: for any $L \in \mathcal{S}$, $P^-(L) - P_\star$ equals the
Stein series driven by $A(L - L_{\mathrm{KF}}) \Sigma_\delta(L_{\mathrm{KF}})
(L - L_{\mathrm{KF}})^\top A^\top$. -/
theorem aPrioriErrorCov_sub_steadyStateAPrioriCov_eq_steinSeries [Nonempty n] [Fintype n]
    [Fintype p] [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hdet : Matrix.IsDetectable A C)
    (hQw : Qw.PosDef) (hRv : Rv.PosDef) {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) :
    aPrioriErrorCov A C Qw Rv L - steadyStateAPrioriCov A C Qw Rv =
      Matrix.steinSeries (predClosedLoopF A C (A * L))ᵀ
        (A * (L - kalmanGain A C Qw Rv) * innovCov A C Qw Rv (kalmanGain A C Qw Rv) *
          (L - kalmanGain A C Qw Rv)ᵀ * Aᵀ) := by
  set Pstar := steadyStateAPrioriCov A C Qw Rv
  set Lkf := kalmanGain A C Qw Rv
  set PL := aPrioriErrorCov A C Qw Rv L
  set FL := predClosedLoopF A C (A * L)
  obtain ⟨hPstar_psd, hdare, -⟩ := Matrix.isStabilizingDARE_iff.mp
    (isStabilizingDARE_steadyStateAPrioriCov hdet (isStabilizable_sqrt_of_posDef A hQw) hQw hRv)
  have hj := Matrix.lqr_matrix_joseph_completion_of_squares Aᵀ Cᵀ hQw.posSemidef hRv
    hPstar_psd (A * L)ᵀ
  rw [hdare] at hj
  have hRHS_eq : ((A * L)ᵀ - Matrix.lqrGain Aᵀ Cᵀ Rv Pstar)ᵀ *
        Matrix.lqrControlHessian Cᵀ Rv Pstar * ((A * L)ᵀ - Matrix.lqrGain Aᵀ Cᵀ Rv Pstar) =
      A * (L - Lkf) * innovCov A C Qw Rv Lkf * (L - Lkf)ᵀ * Aᵀ := by
    rw [lqrGain_steadyState_eq A C Qw hRv.isHermitian.isSymm hPstar_psd.isHermitian.isSymm,
      Matrix.lqrControlHessian_def, innovCov_def, aPrioriErrorCov_kalmanGain hdet hQw hRv,
      Matrix.transpose_transpose, add_comm, ← Matrix.transpose_sub, ← Matrix.mul_sub,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc, Pstar, Lkf]
  have hstein_eq : Matrix.steinLinearMap FLᵀ (PL - Pstar) =
      A * (L - Lkf) * innovCov A C Qw Rv Lkf * (L - Lkf)ᵀ * Aᵀ := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul]
    rw [sub_mul_transpose_eq_transpose_predClosedLoopF, Matrix.transpose_transpose,
      Matrix.transpose_transpose, hRHS_eq] at hj
    dsimp only [Pstar, Lkf, FL] at hj ⊢
    have h1 : PL - FL * PL * FLᵀ = Qw + (A * L) * Rv * (A * L)ᵀ := sub_eq_iff_eq_add'.mpr (by
      dsimp only [PL, FL]; rw [aPrioriErrorCov_eq_predSteadyStateErrorCov Qw Rv hL]
      exact predSteadyStateErrorCov_eq Qw Rv
        (mem_stabilizingGains_iff_mul_mem_predStabilizingGains.mp hL))
    have h2 : Pstar - FL * Pstar * FLᵀ = Qw + (A * L) * Rv * (A * L)ᵀ -
        A * (L - Lkf) * innovCov A C Qw Rv Lkf * (L - Lkf)ᵀ * Aᵀ :=
      eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, ← hj]; abel)
    rw [show PL - Pstar - (FL * PL * FLᵀ - FL * Pstar * FLᵀ) =
      (PL - FL * PL * FLᵀ) - (Pstar - FL * Pstar * FLᵀ) by abel, h1, h2]; abel
  have hFL_stab := mem_predStabilizingGains_iff_isSchurStable.mp
    (mem_stabilizingGains_iff_mul_mem_predStabilizingGains.mp hL)
  exact hFL_stab.transpose.eq_steinSeries_of_steinLinearMap_eq hstein_eq

/-- Positive semidefiniteness of $P^-(L) - P^-(L_{\mathrm{KF}})$ for all $L \in \mathcal{S}$. -/
theorem posSemidef_aPrioriErrorCov_sub_kalman [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hdet : Matrix.IsDetectable A C)
    (hQw : Qw.PosDef) (hRv : Rv.PosDef) {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) :
    (aPrioriErrorCov A C Qw Rv L -
      aPrioriErrorCov A C Qw Rv (kalmanGain A C Qw Rv)).PosSemidef := by
  rw [aPrioriErrorCov_kalmanGain hdet hQw hRv,
    aPrioriErrorCov_sub_steadyStateAPrioriCov_eq_steinSeries hdet hQw hRv hL]
  have hFL_stab := mem_predStabilizingGains_iff_isSchurStable.mp
    (mem_stabilizingGains_iff_mul_mem_predStabilizingGains.mp hL)
  have hS_pos := posDef_innovCov hQw hRv (kalmanGain_mem_stabilizingGains hdet hQw hRv)
  refine hFL_stab.transpose.posSemidef_steinSeries ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc] using
    hS_pos.posSemidef.mul_mul_conjTranspose_same (A * (L - kalmanGain A C Qw Rv))

/-- Global optimality of the Kalman gain: $J_{\mathrm{innov}}(L_{\mathrm{KF}}) \le
J_{\mathrm{innov}}(L)$ for every $L \in \mathcal{S}$. -/
theorem innovLoss_kalmanGain_le [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hdet : Matrix.IsDetectable A C)
    (hQw : Qw.PosDef) (hRv : Rv.PosDef) {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C) :
    innovLoss A C Qw Rv (kalmanGain A C Qw Rv) ≤ innovLoss A C Qw Rv L := by
  have hdiff : innovLoss A C Qw Rv L - innovLoss A C Qw Rv (kalmanGain A C Qw Rv) =
      (C * (aPrioriErrorCov A C Qw Rv L - aPrioriErrorCov A C Qw Rv (kalmanGain A C Qw Rv)) *
        Cᵀ).trace := by
    simp only [innovLoss_def, innovCov_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
      Matrix.trace_add]; ring
  have hpsd : (C * (aPrioriErrorCov A C Qw Rv L -
      aPrioriErrorCov A C Qw Rv (kalmanGain A C Qw Rv)) * Cᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_aPrioriErrorCov_sub_kalman hdet hQw hRv hL).mul_mul_conjTranspose_same C
  linarith [hpsd.trace_nonneg]

private lemma predClosedLoopF_pow_mul [Fintype n] [Fintype p] [DecidableEq n]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (L : Matrix n p ℝ) (k : ℕ) :
    (predClosedLoopF A C (A * L)) ^ k * A = A * (closedLoopF A C L) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : predClosedLoopF A C (A * L) * A = A * closedLoopF A C L := by
      simp [predClosedLoopF_def, closedLoopF_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [pow_succ, Matrix.mul_assoc, hstep, ← Matrix.mul_assoc, ih, pow_succ, Matrix.mul_assoc]

private lemma mul_posDef_mul_transpose_diag_eq [Fintype p] (B S : Matrix p p ℝ) (j : p) :
    (B * S * Bᵀ) j j = (fun r ↦ B j r) ⬝ᵥ S *ᵥ (fun r ↦ B j r) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Strict global optimality of the Kalman gain under observability of $(A, C A)$:
for any $L \in \mathcal{S}$ with $L \neq L_{\mathrm{KF}}$,
$J_{\mathrm{innov}}(L_{\mathrm{KF}}) < J_{\mathrm{innov}}(L)$. -/
theorem innovLoss_kalmanGain_lt [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hobs : Matrix.IsObservable A (C * A))
    (hQw : Qw.PosDef) (hRv : Rv.PosDef) {L : Matrix n p ℝ} (hL : L ∈ stabilizingGains A C)
    (hne : L ≠ kalmanGain A C Qw Rv) :
    innovLoss A C Qw Rv (kalmanGain A C Qw Rv) < innovLoss A C Qw Rv L := by
  have hdet : Matrix.IsDetectable A C := (isObservable_of_isObservable_mul hobs).isDetectable
  refine lt_of_le_of_ne (innovLoss_kalmanGain_le hdet hQw hRv hL) fun heq ↦ ?_
  set Lkf := kalmanGain A C Qw Rv; set S := innovCov A C Qw Rv Lkf
  set FL := predClosedLoopF A C (A * L); set M := A * (L - Lkf) * S * (L - Lkf)ᵀ * Aᵀ
  have hS_pos := posDef_innovCov hQw hRv (kalmanGain_mem_stabilizingGains hdet hQw hRv)
  have hFL_stab := mem_predStabilizingGains_iff_isSchurStable.mp
    (mem_stabilizingGains_iff_mul_mem_predStabilizingGains.mp hL)
  let φ : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ (C * X * Cᵀ).trace
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r X ↦ by simp [Matrix.smul_mul, Matrix.trace_smul] }
  have hmapped := (hFL_stab.transpose.hasSum_steinSeries M).map φ (by dsimp [φ]; fun_prop)
  have hterms_nonneg : ∀ k : ℕ, 0 ≤ φ ((FLᵀ)ᵀ ^ k * M * FLᵀ ^ k) := fun k ↦ by
    have hpsd : (C * FL ^ k * A * (L - Lkf) * S * (C * FL ^ k * A * (L - Lkf))ᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS_pos.posSemidef.mul_mul_conjTranspose_same (C * FL ^ k * A * (L - Lkf))
    have hEq : φ ((FLᵀ)ᵀ ^ k * M * FLᵀ ^ k) =
        (C * FL ^ k * A * (L - Lkf) * S * (C * FL ^ k * A * (L - Lkf))ᵀ).trace := by
      simp [φ, M, Matrix.transpose_pow, Matrix.transpose_mul, Matrix.mul_assoc]
    exact hEq ▸ hpsd.trace_nonneg
  have hval0 : φ (Matrix.steinSeries FLᵀ M) = 0 := by
    have hsub : aPrioriErrorCov A C Qw Rv L - aPrioriErrorCov A C Qw Rv Lkf =
        Matrix.steinSeries FLᵀ M := by
      rw [aPrioriErrorCov_kalmanGain hdet hQw hRv]
      exact aPrioriErrorCov_sub_steadyStateAPrioriCov_eq_steinSeries hdet hQw hRv hL
    have htr : innovLoss A C Qw Rv L - innovLoss A C Qw Rv Lkf =
        φ (Matrix.steinSeries FLᵀ M) := by
      rw [← hsub]; simp [φ, innovLoss_def, innovCov_def, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.trace_add, Matrix.trace_sub]
    linarith
  rw [hval0] at hmapped
  have hterm0 : ∀ k : ℕ, φ ((FLᵀ)ᵀ ^ k * M * FLᵀ ^ k) = 0 := fun k ↦
    le_antisymm (by
      have h := hmapped.summable.le_tsum k fun j _ ↦ hterms_nonneg j
      rwa [hmapped.tsum_eq] at h) (hterms_nonneg k)
  have hBk0 : ∀ k : ℕ, ((C * A) * (closedLoopF A C L) ^ k) * (L - Lkf) = 0 := fun k ↦ by
    set Bk : Matrix p p ℝ := C * FL ^ k * A * (L - Lkf)
    have htr : (Bk * S * Bkᵀ).trace = 0 := by
      simpa [φ, M, Bk, Matrix.transpose_pow, Matrix.transpose_mul, Matrix.mul_assoc] using hterm0 k
    have hBk_zero : Bk = 0 := by
      ext i j
      have hdiag0 : (Bk * S * Bkᵀ) i i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ by
          rw [Matrix.diag_apply, mul_posDef_mul_transpose_diag_eq]
          exact hS_pos.posSemidef.dotProduct_mulVec_nonneg _).mp htr i (Finset.mem_univ i)
      have hrow0 : (fun r ↦ Bk i r) = 0 := by
        by_contra hnz
        exact (hS_pos.dotProduct_mulVec_pos hnz).ne'
          (by rw [star_trivial, ← mul_posDef_mul_transpose_diag_eq]; exact hdiag0)
      exact congrFun hrow0 j
    rw [Matrix.mul_assoc C A, ← predClosedLoopF_pow_mul A C L k]
    simpa [Bk, Matrix.mul_assoc] using hBk_zero
  apply hne; rw [← sub_eq_zero]; ext i j
  have hcol0 : (fun r : n ↦ (L - Lkf) r j) = 0 :=
    Matrix.isObservable_iff_forall_eq_zero.mp
      (isObservable_closedLoopF_of_isObservable_mul hobs L) _ fun k ↦ by
        ext r
        simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using congrFun (congrFun (hBk0 k) r) j
  exact congrFun hcol0 i

end JosephOptimality

section LocalQuadraticStructure

private lemma frobenius_norm_transpose {a b : Type*} [Fintype a] [Fintype b]
    (M : Matrix a b ℝ) : ‖Mᵀ‖ = ‖M‖ := by simp

/-- Vanishing first-order Fréchet derivative of $P^-(L)$ at $L_{\mathrm{KF}}$:
`HasFDerivAt (aPrioriErrorCov A C Qw Rv) 0 (kalmanGain A C Qw Rv)`. -/
theorem hasFDerivAt_aPrioriErrorCov_kalmanGain [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hdet : Matrix.IsDetectable A C) (hQw : Qw.PosDef) (hRv : Rv.PosDef) :
    HasFDerivAt (𝕜 := ℝ) (aPrioriErrorCov A C Qw Rv) 0 (kalmanGain A C Qw Rv) := by
  classical
  set Lkf := kalmanGain A C Qw Rv
  have hLkf_mem := kalmanGain_mem_stabilizingGains hdet hQw hRv
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (isOpen_stabilizingGains A C) Lkf hLkf_mem
  set r : ℝ := r₀ / 2
  have hcball_sub := (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
  let Φ : Matrix n p ℝ → (Matrix n n ℝ →L[ℝ] Matrix n n ℝ) :=
    fun L ↦ (dualSteinCLM (predClosedLoopF A C (A * L))).inverse
  have hΦ_cont : ContinuousOn Φ (stabilizingGains A C) := by
    have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun L : Matrix n p ℝ ↦ A * L) := by
      have heq : (fun L : Matrix n p ℝ ↦ A * L) = ⇑(matrixMulCLM n n p A) := by ext L i j; simp
      exact heq ▸ (matrixMulCLM n n p A).contDiff
    exact (ContDiffOn.clm_inverse (𝕜 := ℝ) (𝕜' := ℝ)
      ((contDiff_dualSteinCLM (n := n)).comp ((contDiff_predClosedLoopF A C).comp hmul)).contDiffOn
      (fun L hL ↦ isInvertible_dualSteinCLM (mem_predStabilizingGains_iff_isSchurStable.mp
        (mem_stabilizingGains_iff_mul_mem_predStabilizingGains.mp hL)))).continuousOn
  obtain ⟨C₁, hC₁⟩ := ((isCompact_closedBall Lkf r).image_of_continuousOn
    (continuous_norm.comp_continuousOn (hΦ_cont.mono hcball_sub))).bddAbove
  set M : ℝ := max C₁ 0 * (‖A‖ * ‖innovCov A C Qw Rv Lkf‖ * ‖Aᵀ‖)
  have hquad : ∀ L ∈ Metric.closedBall Lkf r,
      ‖aPrioriErrorCov A C Qw Rv L - aPrioriErrorCov A C Qw Rv Lkf‖ ≤ M * ‖L - Lkf‖ ^ 2 := by
    intro L hL_cball
    have hL := hcball_sub hL_cball
    have hF_stab := mem_predStabilizingGains_iff_isSchurStable.mp
      (mem_stabilizingGains_iff_mul_mem_predStabilizingGains.mp hL)
    set Q := A * (L - Lkf) * innovCov A C Qw Rv Lkf * (L - Lkf)ᵀ * Aᵀ
    have hdiff : aPrioriErrorCov A C Qw Rv L - aPrioriErrorCov A C Qw Rv Lkf = Φ L Q := by
      rw [aPrioriErrorCov_kalmanGain hdet hQw hRv,
        aPrioriErrorCov_sub_steadyStateAPrioriCov_eq_steinSeries hdet hQw hRv hL]
      dsimp only [Φ]; rw [dualSteinCLM_inverse_apply hF_stab]
    have hQ_norm : ‖Q‖ ≤ (‖A‖ * ‖innovCov A C Qw Rv Lkf‖ * ‖Aᵀ‖) * ‖L - Lkf‖ ^ 2 := by
      have h1 : ‖A * (L - Lkf) * innovCov A C Qw Rv Lkf * (L - Lkf)ᵀ‖ ≤
          ‖A‖ * ‖L - Lkf‖ * ‖innovCov A C Qw Rv Lkf‖ * ‖L - Lkf‖ :=
        (Matrix.frobenius_norm_mul _ _).trans (by
          rw [frobenius_norm_transpose]
          exact mul_le_mul_of_nonneg_right ((Matrix.frobenius_norm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)))
            (norm_nonneg _))
      exact (Matrix.frobenius_norm_mul _ _).trans
        ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring))
    rw [hdiff]
    exact ((Φ L).le_opNorm Q).trans ((mul_le_mul ((hC₁ ⟨L, hL_cball, rfl⟩).trans (le_max_left _ _))
      hQ_norm (norm_nonneg Q) (le_max_right _ _)).trans_eq (by ring))
  refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  have hmax : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [Metric.ball_mem_nhds Lkf (lt_min (half_pos hr₀) (div_pos hc hmax))] with
    L hL_ball
  have hL_dist : ‖L - Lkf‖ < min r (c / max M 1) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hL_ball
  have hL_cball : L ∈ Metric.closedBall Lkf r := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hL_dist.le.trans (min_le_left _ _)
  have hM_le : M * ‖L - Lkf‖ ≤ c :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left (hL_dist.le.trans (min_le_right _ _)) hmax.le).trans_eq
        (mul_div_cancel₀ c hmax.ne'))
  change ‖aPrioriErrorCov A C Qw Rv L - aPrioriErrorCov A C Qw Rv Lkf - 0‖ ≤ c * ‖L - Lkf‖
  rw [sub_zero]
  exact (hquad L hL_cball).trans ((by ring : M * ‖L - Lkf‖ ^ 2 = (M * ‖L - Lkf‖) * ‖L - Lkf‖) ▸
    mul_le_mul_of_nonneg_right hM_le (norm_nonneg _))

/-- Fréchet derivative of the cross-covariance $K(L)$ at $L_{\mathrm{KF}}$:
$D_K(\Delta L) = -\Delta L\,\Sigma_\delta(L_{\mathrm{KF}})$. -/
theorem fderiv_crossCov_kalmanGain [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hdet : Matrix.IsDetectable A C) (hQw : Qw.PosDef) (hRv : Rv.PosDef) (ΔL : Matrix n p ℝ) :
    fderiv ℝ (crossCov A C Qw Rv) (kalmanGain A C Qw Rv) ΔL =
      -(ΔL * innovCov A C Qw Rv (kalmanGain A C Qw Rv)) := by
  set Lkf := kalmanGain A C Qw Rv
  have hm : HasFDerivAt (fun L : Matrix n p ℝ ↦ L * C) ((matrixMulCLM n p n).flip C) Lkf := by
    have heq : (fun L : Matrix n p ℝ ↦ L * C) = ⇑((matrixMulCLM n p n).flip C) := by ext L i j; simp
    exact heq ▸ ((matrixMulCLM n p n).flip C).hasFDerivAt
  have hg₁ : HasFDerivAt (fun L : Matrix n p ℝ ↦ 1 - L * C)
      (-((matrixMulCLM n p n).flip C)) Lkf :=
    ((hasFDerivAt_const (𝕜 := ℝ) (1 : Matrix n n ℝ) Lkf).sub hm).congr_fderiv
      (zero_sub ((matrixMulCLM n p n).flip C))
  have h1 := hasFDerivAt_matrix_mul hg₁
    (hasFDerivAt_aPrioriErrorCov_kalmanGain hdet hQw hRv (A := A) (C := C))
  have hcross := (((matrixMulCLM n n p).flip Cᵀ).hasFDerivAt.comp Lkf h1).sub
    ((matrixMulCLM n p p).flip Rv).hasFDerivAt
  rw [show (⇑((matrixMulCLM n n p).flip Cᵀ) ∘
        fun y ↦ (1 - y * C) * aPrioriErrorCov A C Qw Rv y) -
      ⇑((matrixMulCLM n p p).flip Rv) = crossCov A C Qw Rv by
    ext L i j; simp [crossCov_eq_aPriori]] at hcross
  have hcross' : HasFDerivAt (crossCov A C Qw Rv)
      (-((matrixMulCLM n p p).flip (innovCov A C Qw Rv Lkf))) Lkf := by
    refine hcross.congr_fderiv (ContinuousLinearMap.ext fun Δ' ↦ ?_)
    change ((matrixMulCLM n n p).flip Cᵀ)
        (matrixMulCLM n n n (-(((matrixMulCLM n p n).flip C) Δ'))
          (aPrioriErrorCov A C Qw Rv Lkf) + matrixMulCLM n n n (1 - Lkf * C) 0) -
        ((matrixMulCLM n p p).flip Rv) Δ' =
      -(((matrixMulCLM n p p).flip (innovCov A C Qw Rv Lkf)) Δ')
    simp [innovCov_def, Matrix.mul_assoc]; abel
  rw [hcross'.fderiv]; simp

/-- Nondegeneracy / lower coercivity of the Fréchet differential $D_K = dK(L_{\mathrm{KF}})$:
there exists $\mu > 0$ such that $\mu \|\Delta L\|_F \le \|D_K(\Delta L)\|_F$ for all
$\Delta L$. -/
theorem exists_pos_mul_norm_le_fderiv_crossCov [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hdet : Matrix.IsDetectable A C) (hQw : Qw.PosDef) (hRv : Rv.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ΔL : Matrix n p ℝ,
      μ * ‖ΔL‖ ≤ ‖fderiv ℝ (crossCov A C Qw Rv) (kalmanGain A C Qw Rv) ΔL‖ := by
  set S := innovCov A C Qw Rv (kalmanGain A C Qw Rv)
  have hS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S
    ((Matrix.isUnit_iff_isUnit_det S).mp
      (posDef_innovCov hQw hRv (kalmanGain_mem_stabilizingGains hdet hQw hRv)).isUnit)
  set M : ℝ := max ‖S⁻¹‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M⁻¹, inv_pos.mpr hM, fun ΔL ↦ ?_⟩
  rw [fderiv_crossCov_kalmanGain hdet hQw hRv ΔL, norm_neg]
  have h1 : ‖ΔL‖ ≤ ‖ΔL * S‖ * M := by
    have heq : ‖ΔL‖ = ‖(ΔL * S) * S⁻¹‖ := by rw [Matrix.mul_assoc, hS_inv, Matrix.mul_one]
    exact heq ▸ (Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM.le)).trans_eq (by
    rw [← mul_assoc, mul_comm M⁻¹, mul_assoc, inv_mul_cancel₀ hM.ne', mul_one])

end LocalQuadraticStructure

section KappaAndCRatioBounds

/-- Continuity of the minimum eigenvalue of `symmObsGramian A C` on $\mathcal{S}$. -/
theorem continuousOn_minEigenvalue_symmObsGramian [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    ContinuousOn
      (fun L ↦ (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmObsGramian A C L)).minEigenvalue)
      (stabilizingGains A C) := by
  have hsym_cont : ContinuousOn (symmObsGramian A C) (stabilizingGains A C) :=
    (contDiffOn_obsGramian A C).continuousOn.congr fun _ hL ↦ symmObsGramian_eq hL
  intro L₀ hL₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hall : ∀ᶠ L in 𝓝[stabilizingGains A C] L₀, ∀ i j : n,
      |symmObsGramian A C L i j - symmObsGramian A C L₀ i j| ≤ ε / (2 * Fintype.card n) :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      ((Metric.tendsto_nhds.mp
        (((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp
          (hsym_cont L₀ hL₀))) (ε / (2 * Fintype.card n)) (div_pos hε (by positivity))).mono
        fun _ h ↦ (Real.dist_eq _ _ ▸ h).le
  filter_upwards [hall] with L hL
  rw [Real.dist_eq]
  have hWeyl := Matrix.IsHermitian.abs_minEigenvalue_sub_le_of_entry_le
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmObsGramian A C L))
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmObsGramian A C L₀))
    fun i j ↦ by simpa [Real.norm_eq_abs] using hL i j
  exact hWeyl.trans_lt (by rw [show (Fintype.card n : ℝ) * (ε / (2 * Fintype.card n)) = ε / 2 by
    field_simp [hcard.ne']]; exact half_lt_self hε)

private lemma exists_isMinOn_minEigenvalue_symmObsGramian [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hobs : Matrix.IsObservable A (C * A)) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L₀ : Matrix n p ℝ} (hL₀ : L₀ ∈ stabilizingGains A C) :
    ∃ Lmin ∈ sublevelSet A C Qw Rv L₀, IsMinOn
      (fun L ↦ (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmObsGramian A C L)).minEigenvalue)
      (sublevelSet A C Qw Rv L₀) Lmin :=
  (isCompact_sublevelSet hobs hQw hRv L₀).exists_isMinOn
    ⟨L₀, mem_sublevelSet_iff.mpr ⟨hL₀, le_rfl⟩⟩
    ((continuousOn_minEigenvalue_symmObsGramian A C).mono fun _ hL ↦
      (mem_sublevelSet_iff.mp hL).1)

/-- Positivity of the minimum-eigenvalue observability constant $\kappa > 0$ on $\mathcal{L}_0$
when $(A, C A)$ is observable, $Q_w, R_v \succ 0$, and $L_0 \in \mathcal{S}$. -/
theorem minObsGramianEig_pos [Nonempty n] [Fintype n] [Fintype p] [DecidableEq n]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hobs : Matrix.IsObservable A (C * A)) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L₀ : Matrix n p ℝ} (hL₀ : L₀ ∈ stabilizingGains A C) :
    0 < minObsGramianEig A C Qw Rv L₀ := by
  obtain ⟨Lmin, hLmin_mem, hLmin_min⟩ :=
    exists_isMinOn_minEigenvalue_symmObsGramian hobs hQw hRv hL₀
  have hLmin_stab := (mem_sublevelSet_iff.mp hLmin_mem).1
  have hWo_pos := posDef_obsGramian_of_isObservable_mul hobs hLmin_stab
  have hg_pos : 0 < (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_symmObsGramian A C Lmin)).minEigenvalue := by
    rw [Matrix.IsHermitian.minEigenvalue_congr (symmObsGramian_eq hLmin_stab) _ hWo_pos.isHermitian]
    exact hWo_pos.minEigenvalue_pos
  rw [minObsGramianEig_def]
  exact hg_pos.trans_le (le_csInf ⟨_, ⟨L₀, mem_sublevelSet_iff.mpr ⟨hL₀, le_rfl⟩, rfl⟩⟩
    fun y ⟨x, hx, hy⟩ ↦ by subst hy; exact hLmin_min hx)

/-- Lower bound $\kappa \le \lambda_{\min}(W_o(L))$ for every $L \in \mathcal{L}_0$. -/
theorem minObsGramianEig_le [Nonempty n] [Fintype n] [Fintype p] [DecidableEq n]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ}
    (hobs : Matrix.IsObservable A (C * A)) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L₀ : Matrix n p ℝ} (hL₀ : L₀ ∈ stabilizingGains A C)
    {L : Matrix n p ℝ} (hL : L ∈ sublevelSet A C Qw Rv L₀) :
    minObsGramianEig A C Qw Rv L₀ ≤
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmObsGramian A C L)).minEigenvalue := by
  obtain ⟨Lmin, _, hLmin_min⟩ := exists_isMinOn_minEigenvalue_symmObsGramian hobs hQw hRv hL₀
  rw [minObsGramianEig_def]
  exact csInf_le ⟨_, fun y ⟨x, hx, hy⟩ ↦ by subst hy; exact hLmin_min hx⟩ ⟨L, hL, rfl⟩

/-- Finiteness (upper boundedness) of the local PL ratio defining `lossCrossCovRatio` on
$\mathcal{L}_0 \setminus \{L_{\mathrm{KF}}\}$. -/
theorem bddAbove_lossCrossCovRatio [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hobs : Matrix.IsObservable A (C * A))
    (hstab : Matrix.IsStabilizable A (CFC.sqrt Qw)) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    (L₀ : Matrix n p ℝ) :
    BddAbove ((fun L ↦ (innovLoss A C Qw Rv L -
        innovLoss A C Qw Rv (kalmanGain A C Qw Rv)) /
      ‖crossCov A C Qw Rv L‖ ^ 2) ''
        (sublevelSet A C Qw Rv L₀ \ {kalmanGain A C Qw Rv})) := by
  have hdet : Matrix.IsDetectable A C := (isObservable_of_isObservable_mul hobs).isDetectable
  set Lkf := kalmanGain A C Qw Rv
  have hLkf_mem : Lkf ∈ stabilizingGains A C := by
    obtain ⟨hP_psd, -, hstab'⟩ := Matrix.isStabilizingDARE_iff.mp
      (isStabilizingDARE_steadyStateAPrioriCov hdet hstab hQw hRv)
    rw [lqrGain_steadyState_eq A C Qw hRv.isHermitian.isSymm hP_psd.isHermitian.isSymm,
      sub_mul_transpose_eq_transpose_predClosedLoopF, Matrix.isSchurStable_transpose_iff] at hstab'
    exact mem_stabilizingGains_iff_mul_mem_predStabilizingGains.mpr
      (mem_predStabilizingGains_iff_isSchurStable.mpr hstab')
  have hK0 : crossCov A C Qw Rv Lkf = 0 := crossCov_kalmanGain_eq_zero hdet hQw hRv
  obtain ⟨μ, hμ_pos, hμ_le⟩ := exists_pos_mul_norm_le_fderiv_crossCov hdet hQw hRv (A := A) (C := C)
  have hK_diff : DifferentiableAt ℝ (crossCov A C Qw Rv) Lkf :=
    ((contDiffOn_crossCov A C Qw Rv Lkf hLkf_mem).differentiableWithinAt
      (by simp)).differentiableAt ((isOpen_stabilizingGains A C).mem_nhds hLkf_mem)
  have hK_o : (fun L ↦ crossCov A C Qw Rv L -
      fderiv ℝ (crossCov A C Qw Rv) Lkf (L - Lkf)) =o[𝓝 Lkf] (fun L ↦ L - Lkf) := by
    have h1 := hK_diff.hasFDerivAt.isLittleO; simp only [hK0, sub_zero] at h1; exact h1
  set W := obsGramian A C Lkf; set DK := fderiv ℝ (crossCov A C Qw Rv) Lkf
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hK_o.bound (half_pos hμ_pos)).and
      ((isLittleO_innovLoss_sub_quad A C hQw.isHermitian.isSymm hRv.isHermitian.isSymm
        hLkf_mem hK0).bound zero_lt_one))
  set B₂ : ℝ := (‖W‖ * ‖DK‖ + 1) / (μ / 2) ^ 2
  set q : Matrix n p ℝ → ℝ := fun L ↦
    (innovLoss A C Qw Rv L - innovLoss A C Qw Rv Lkf) / ‖crossCov A C Qw Rv L‖ ^ 2
  have hball_le : ∀ L ∈ (sublevelSet A C Qw Rv L₀ \ {Lkf}) ∩ Metric.ball Lkf r, q L ≤ B₂ := by
    rintro L ⟨⟨_, hL_ne⟩, hL_ball⟩
    have hnorm_pos : 0 < ‖L - Lkf‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (show L ≠ Lkf from hL_ne))
    obtain ⟨hK_bd, hJ_bd⟩ := hr L (Metric.mem_ball.mp hL_ball)
    have hK_low : (μ / 2) * ‖L - Lkf‖ ≤ ‖crossCov A C Qw Rv L‖ := by
      have htri : ‖DK (L - Lkf)‖ ≤ ‖crossCov A C Qw Rv L‖ +
          ‖crossCov A C Qw Rv L - DK (L - Lkf)‖ :=
        (congrArg norm (show DK (L - Lkf) = crossCov A C Qw Rv L -
          (crossCov A C Qw Rv L - DK (L - Lkf)) by abel)).symm ▸ norm_sub_le _ _
      linarith [hμ_le (L - Lkf), hK_bd, htri]
    have hden_le : (μ / 2) ^ 2 * ‖L - Lkf‖ ^ 2 ≤ ‖crossCov A C Qw Rv L‖ ^ 2 :=
      (mul_pow (μ / 2) ‖L - Lkf‖ 2).symm ▸ pow_le_pow_left₀
        (mul_nonneg (half_pos hμ_pos).le (norm_nonneg _)) hK_low 2
    have hWDK : ‖-(W * DK (L - Lkf))‖ ≤ ‖W‖ * ‖DK‖ * ‖L - Lkf‖ := by
      rw [norm_neg]; exact (Matrix.frobenius_norm_mul _ _).trans
        ((mul_le_mul_of_nonneg_left (DK.le_opNorm _) (norm_nonneg W)).trans_eq
          (mul_assoc _ _ _).symm)
    have hinner_le : inner ℝ (-(W * DK (L - Lkf))) (L - Lkf) ≤ ‖W‖ * ‖DK‖ * ‖L - Lkf‖ ^ 2 :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hWDK (norm_nonneg _)).trans_eq (by ring))
    have hJ_abs : |innovLoss A C Qw Rv L - innovLoss A C Qw Rv Lkf -
        inner ℝ (-(W * DK (L - Lkf))) (L - Lkf)| ≤ ‖L - Lkf‖ ^ 2 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖L - Lkf‖)] using hJ_bd
    have hnum_le : innovLoss A C Qw Rv L - innovLoss A C Qw Rv Lkf ≤
        (‖W‖ * ‖DK‖ + 1) * ‖L - Lkf‖ ^ 2 := by linarith [(abs_le.mp hJ_abs).2]
    exact (div_le_div_of_nonneg_right hnum_le (sq_nonneg _)).trans
      ((div_le_div_of_nonneg_left (by positivity)
        (mul_pos (sq_pos_of_pos (half_pos hμ_pos)) (sq_pos_of_pos hnorm_pos)) hden_le).trans_eq
        (by dsimp only [B₂]; field_simp [hnorm_pos.ne']))
  have hT_sub : sublevelSet A C Qw Rv L₀ \ Metric.ball Lkf r ⊆ stabilizingGains A C :=
    fun _ hL ↦ (mem_sublevelSet_iff.mp hL.1).1
  have hq_cont : ContinuousOn q (sublevelSet A C Qw Rv L₀ \ Metric.ball Lkf r) :=
    (((contDiffOn_innovLoss A C Qw Rv).continuousOn.mono hT_sub).sub continuousOn_const).div
      ((continuous_norm.comp_continuousOn ((contDiffOn_crossCov A C Qw Rv).continuousOn.mono
        hT_sub)).pow 2) fun L hL ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr fun hK0' ↦
          hL.2 ((eq_kalmanGain_of_crossCov_eq_zero hdet hQw hRv (hT_sub hL) hK0') ▸
            Metric.mem_ball_self hr_pos))
  obtain ⟨B₁, hB₁⟩ := (((isCompact_sublevelSet hobs hQw hRv L₀).diff
    Metric.isOpen_ball).image_of_continuousOn hq_cont).bddAbove
  refine ⟨max B₁ B₂, ?_⟩; rintro _ ⟨L, hL, rfl⟩
  by_cases hball : L ∈ Metric.ball Lkf r
  · exact (hball_le L ⟨hL, hball⟩).trans (le_max_right _ _)
  · exact (hB₁ ⟨L, ⟨hL.1, hball⟩, rfl⟩).trans (le_max_left _ _)

/-- Nonnegativity of `lossCrossCovRatio`. -/
theorem lossCrossCovRatio_nonneg [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hdet : Matrix.IsDetectable A C)
    (hQw : Qw.PosDef) (hRv : Rv.PosDef) (L₀ : Matrix n p ℝ) :
    0 ≤ lossCrossCovRatio A C Qw Rv L₀ (kalmanGain A C Qw Rv) := by
  rw [lossCrossCovRatio_def]; refine Real.sSup_nonneg ?_
  rintro _ ⟨L, hL, rfl⟩
  exact div_nonneg (sub_nonneg.mpr
    (innovLoss_kalmanGain_le hdet hQw hRv (mem_sublevelSet_iff.mp hL.1).1)) (sq_nonneg _)

/-- Strict positivity of `lossCrossCovRatio` whenever $L_0 \neq L_{\mathrm{KF}}$. -/
theorem lossCrossCovRatio_pos_of_ne [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hobs : Matrix.IsObservable A (C * A))
    (hstab : Matrix.IsStabilizable A (CFC.sqrt Qw)) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L₀ : Matrix n p ℝ} (hL₀ : L₀ ∈ stabilizingGains A C) (hne : L₀ ≠ kalmanGain A C Qw Rv) :
    0 < lossCrossCovRatio A C Qw Rv L₀ (kalmanGain A C Qw Rv) := by
  have hdet : Matrix.IsDetectable A C := (isObservable_of_isObservable_mul hobs).isDetectable
  have hK_ne : crossCov A C Qw Rv L₀ ≠ 0 :=
    fun hK0 ↦ hne (eq_kalmanGain_of_crossCov_eq_zero hdet hQw hRv hL₀ hK0)
  have hq_pos : 0 < (innovLoss A C Qw Rv L₀ - innovLoss A C Qw Rv (kalmanGain A C Qw Rv)) /
      ‖crossCov A C Qw Rv L₀‖ ^ 2 :=
    div_pos (sub_pos.mpr (innovLoss_kalmanGain_lt hobs hQw hRv hL₀ hne))
      (sq_pos_of_pos (norm_pos_iff.mpr hK_ne))
  rw [lossCrossCovRatio_def]
  exact hq_pos.trans_le (le_csSup (bddAbove_lossCrossCovRatio hobs hstab hQw hRv L₀)
    ⟨L₀, ⟨mem_sublevelSet_iff.mpr ⟨hL₀, le_rfl⟩, hne⟩, rfl⟩)

/-- Local Polyak--Łojasiewicz quadratic dominance on the sublevel set $\mathcal{L}_0$:
$J_{\mathrm{innov}}(L) - J_{\mathrm{innov}}(L_{\mathrm{KF}}) \le c \|K(L)\|_F^2$ for all
$L \in \mathcal{L}_0$. -/
theorem innovLoss_sub_le_lossCrossCovRatio_mul [Nonempty n] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {Qw : Matrix n n ℝ} {Rv : Matrix p p ℝ} (hobs : Matrix.IsObservable A (C * A))
    (hstab : Matrix.IsStabilizable A (CFC.sqrt Qw)) (hQw : Qw.PosDef) (hRv : Rv.PosDef)
    {L₀ L : Matrix n p ℝ} (hL : L ∈ sublevelSet A C Qw Rv L₀) :
    innovLoss A C Qw Rv L - innovLoss A C Qw Rv (kalmanGain A C Qw Rv) ≤
      lossCrossCovRatio A C Qw Rv L₀ (kalmanGain A C Qw Rv) * ‖crossCov A C Qw Rv L‖ ^ 2 := by
  have hdet : Matrix.IsDetectable A C := (isObservable_of_isObservable_mul hobs).isDetectable
  by_cases hEq : L = kalmanGain A C Qw Rv
  · rw [hEq, sub_self]; exact mul_nonneg (lossCrossCovRatio_nonneg hdet hQw hRv L₀) (sq_nonneg _)
  · have hK_ne : crossCov A C Qw Rv L ≠ 0 := fun hK0 ↦
      hEq (eq_kalmanGain_of_crossCov_eq_zero hdet hQw hRv (mem_sublevelSet_iff.mp hL).1 hK0)
    refine (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hK_ne))).mp ?_
    rw [lossCrossCovRatio_def]
    exact le_csSup (bddAbove_lossCrossCovRatio hobs hstab hQw hRv L₀) ⟨L, ⟨hL, hEq⟩, rfl⟩

end KappaAndCRatioBounds

end Papers.arxiv_2507_14354
