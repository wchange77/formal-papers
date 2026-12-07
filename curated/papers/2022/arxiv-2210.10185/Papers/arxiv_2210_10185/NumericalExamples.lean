module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcello Guarro and Ricardo G. Sanfelice,
   "An Adaptive Hybrid Control Algorithm for Sender-Receiver Clock Synchronization",
   arXiv:2210.10185 (v1), https://arxiv.org/abs/2210.10185. Original paper copyright (c) 2022
   Marcello Guarro and Ricardo G. Sanfelice, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_10185.MainTheorem
public import Papers.arxiv_2210_10185.MultiAgentLyapunov
public import Papers.arxiv_2210_10185.SenderReceiver

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Numerical LMI Certificates, Disproofs, and Complete Hybrid Synchronization Trajectories

Lean 4 formalization of Section 7 (, compiled lines 2612–2717 with `conf` false
and `HSLreport` true) of Marcello Guarro and Ricardo G. Sanfelice, *An Adaptive Hybrid Control
Algorithm for Sender-Receiver Clock Synchronization* (`arXiv:2210.10185v1`,
`HySendRec_ClockSync.tex`), together with complete non-degenerate
intended-domain trajectory instantiations of the two-agent and multi-agent synchronization
theorems, proved under standard Lean axioms.

## Main declarations

* Nominal two-agent setting (`c = 1/10, d = 1/5, μ = 833/1000`):
  `example71_isJumpLyapunovMatrix`, `example71_complete_trajectory`.
* Strict asymmetric-delay (`0 < c < d`, `c = 19/200, d = 1/10, μ = 100/39`) global attractivity
  and clock/rate synchronization witness: `asymDelay_isJumpLyapunovMatrix`,
  `asymDelay_rate_lt_one`, `asymDelay_globallyAttractive_and_sync`.
* Equal-delay mismatched-rate benchmark (`c = d = 1/2, μ = 1/2, a_i = 1, a_k = 4/5`) contrasting
  conventional offset-only failure with adaptive hybrid synchronization:
  `equalDelay_isJumpLyapunovMatrix`, `equalDelay_mismatchedRate_sync`.
* Communication-noise and skew-perturbation LMI check (`c = 1/5, d = 1/2, μ = 3571/10000`):
  `example72_paper_not_isJumpLyapunovMatrix`, `example72_paper_lyapFun_jump6_increase`,
  `example72_repaired_isJumpLyapunovMatrix`.
* Three-node (`N = 2` child nodes) multi-agent network (`c = 1/10, d = 1/5, μ = 833/1000`):
  `example74_paperMat_not_isJumpLyapunovMatrix`, `example74_repaired_isJumpLyapunovMatrix`,
  `example74_multiAgent_sync`.

## Source correspondence (`HySendRec_ClockSync.tex`)

* Section 7.1.1 (compiled lines 2625–2630): `example71_isJumpLyapunovMatrix`,
  `example71_complete_trajectory`.
* Section 5 intended-domain strict asymmetric-delay (`0 < c < d`) instantiation:
  `asymDelay_isJumpLyapunovMatrix`, `asymDelay_rate_lt_one`,
  `asymDelay_globallyAttractive_and_sync`.
* Sections 2.2–2.3 and Section 5 (`a_i = 1, a_k = 0.8, c = d = 0.5`):
  `equalDelay_isJumpLyapunovMatrix`, `equalDelay_mismatchedRate_sync`.
* Sections 7.1.2–7.1.3 (compiled lines 2645–2682): `example72_paper_not_isJumpLyapunovMatrix`,
  `example72_paper_lyapFun_jump6_increase`, `example72_repaired_isJumpLyapunovMatrix`.
* Section 7.2 (compiled lines 2699–2701) and Section 6:
  `example74_paperMat_not_isJumpLyapunovMatrix`, `example74_repaired_isJumpLyapunovMatrix`,
  `example74_multiAgent_sync`.

## Formalization Notes

1. In Section 7.1.2 and Section 7.1.3 (`arXiv:2210.10185v1`, compiled lines 2646–2648 and
   2678–2680), for `c = 0.2`, `d = 0.5`, and `μ = 0.3571`, the reported matrix
   `P = [[5.435, 1.041], [1.041, 16.0982]]` does not satisfy `-jumpLMI (1/5) (1/2) (3571/10000) 3 P`
   being positive definite (`example72_paper_not_isJumpLyapunovMatrix`), and `lyapFun` strictly
   increases across jump `G_6` at `a_i = 1.1, a_k = 0.75`
   (`example72_paper_lyapFun_jump6_increase`). The diagonal matrix `P = mat2 1 0 0 30` satisfies
   `IsJumpLyapunovMatrix` for `(c, d, μ, T) = (1/5, 1/2, 3571/10000, 3)`
   (`example72_repaired_isJumpLyapunovMatrix`).
2. In Section 7.2 (`arXiv:2210.10185v1`, compiled lines 2699–2701, 3-node network with `N = 2`
   child nodes and `c = 0.1, d = 0.2, μ = 0.833`), the two-agent matrix from Section 7.1.1 does
   not satisfy the `N = 2` round-robin cycle horizon `multiHorizon 2 (1/10) (1/5) = 9/5` LMI
   (`example74_paperMat_not_isJumpLyapunovMatrix`); the diagonal matrix `P = mat2 1 0 0 10`
   certifies `IsJumpLyapunovMatrix` at horizon `multiHorizon 2 (1/10) (1/5)`
   (`example74_repaired_isJumpLyapunovMatrix`) and yields complete multi-agent clock and rate
   synchronization (`example74_multiAgent_sync`).
-/

@[expose] public section

namespace Papers.arxiv_2210_10185

open scoped InnerProductSpace Matrix

/-! ### 0. Internal Eigenvalue and Initial-State Helpers -/

section InternalHelpers

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private lemma le_sigmaMax_of_forall {c d μ T : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.IsHermitian) {b : ℝ} (hb : ∀ v : EuclideanSpace ℝ (Fin 2),
      b * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ ((-jumpLMI c d μ T P) *ᵥ v.ofLp)) :
    b ≤ sigmaMax c d μ T P hP := by
  rw [sigmaMax_def]; set A := -jumpLMI c d μ T P; set hA := neg_jumpLMI_isHermitian c d μ T hP
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set eBasis := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 2))
  set u : EuclideanSpace ℝ (Fin 2) := eBasis ⟨1, by decide⟩
  have hu_norm : ‖u‖ = 1 := eBasis.orthonormal.1 ⟨1, by decide⟩
  have heig : A.toEuclideanLin u = hA.eigenvalues₀ ⟨1, by decide⟩ • u :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨1, by decide⟩
  have h1 : b * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := hb u
  have hinner : ⟪u, A.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_two, mul_comm]
  rw [← hinner, heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm] at h1
  linarith

private lemma neg_jumpLMI_diag_of_deadbeat {c d μ T p22 : ℝ} (hq : 1 - μ * gamma2 c d = 0) :
    -jumpLMI c d μ T (mat2 1 0 0 p22) = mat2 1 0 0 (p22 - gamma1 c d ^ 2) := by
  rw [jumpLMI_def, lyapMat_def, exp_smul_driftMat, jumpGainMat_def, hq, mat2_transpose,
    mat2_transpose, mat2_mul, mat2_mul, mat2_mul, mat2_mul, mat2_sub, mat2_neg]
  congr 1 <;> ring

private lemma sigma_mem_Ioc_of_deadbeat {c d μ T p22 σ : ℝ} (hq : 1 - μ * gamma2 c d = 0)
    (hP : (mat2 1 0 0 p22).IsHermitian) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hσ2 : σ ≤ p22 - gamma1 c d ^ 2) :
    σ ∈ Set.Ioc 0 (sigmaMax c d μ T (mat2 1 0 0 p22) hP) := by
  refine ⟨hσ0, le_sigmaMax_of_forall hP fun v ↦ ?_⟩
  rw [neg_jumpLMI_diag_of_deadbeat hq, norm_sq_fin2]
  have hdot : v.ofLp ⬝ᵥ (mat2 1 0 0 (p22 - gamma1 c d ^ 2) *ᵥ v.ofLp) =
      (v 0) ^ 2 + (p22 - gamma1 c d ^ 2) * (v 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, mat2_zero_zero, mat2_zero_one,
      mat2_one_zero, mat2_one_one]
    change v 0 * _ + v 1 * _ = _; ring
  rw [hdot]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma mkTwoAgentState_zero_mem_flowAndInit {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (τi τk ai ak : ℝ) :
    let x₀ := mkTwoAgentState τi τk ai ak c 0 0 0 0
    x₀ ∈ twoAgentFlowSet c d ∪ twoAgentJumpSet d ∧
      liftToErrorState x₀ ∈
        (twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) ∩ initSet c d := by
  intro x₀
  have hxS : x₀ ∈ twoAgentStateSet d := ⟨⟨hc.le, hcd⟩, by simp [x₀], by simp [x₀]⟩
  have hxC : x₀ ∈ twoAgentFlowSet c d := Or.inl ⟨hxS, by simp [x₀], hc.le, le_rfl⟩
  have hεC : liftToErrorState x₀ ∈ twoAgentErrorFlowSet c d :=
    mem_twoAgentErrorFlowSet_iff_baseState.mpr hxC
  have hεM : liftToErrorState x₀ ∈ initSet c d :=
    mem_initSet_iff.mpr ⟨0, mem_initSetPiece_zero_iff.mpr ⟨hxS, by simp [x₀], by simp [x₀]⟩⟩
  exact ⟨Or.inl hxC, Or.inl hεC, hεM⟩

end InternalHelpers

/-! ### 1. Nominal Two-Agent Certificate and Complete Trajectory (`c = 1/10, d = 1/5`) -/

section NominalTwoAgent

/-- Feasibility of `IsJumpLyapunovMatrix` at residence delay `c = 1 / 10`, propagation delay
`d = 1 / 5`, adaptation gain `μ = 833 / 1000`, and horizon `6 * (1 / 5)` for
`mat2 (62594 / 10000) (-5219 / 10000) (-5219 / 10000) (114302 / 10000)`. -/
theorem example71_isJumpLyapunovMatrix :
    IsJumpLyapunovMatrix (1 / 10) (1 / 5) (833 / 1000) (6 * (1 / 5))
      (mat2 (62594 / 10000) (-5219 / 10000) (-5219 / 10000) (114302 / 10000)) :=
  isJumpLyapunovMatrix_mat2 (by norm_num) (by norm_num)
    (by rw [gamma1_def, gamma2_def]; norm_num)

/-- Complete maximal trajectory for `twoAgentHybridSystem (1 / 10) (1 / 5) (833 / 1000)` starting
from distinct initial clocks `τ_i(0) = 2 ≠ -1 = τ_k(0)` and distinct rates `a_i(0) = 1`,
`a_k(0) = 9 / 5` inside `(C_ε ∪ D_ε) ∩ initSet`, together with the quantitative distance bound to
`syncSet (1 / 5)` along its lifted error trajectory. -/
theorem example71_complete_trajectory :
    let c : ℝ := 1 / 10; let d : ℝ := 1 / 5; let μ : ℝ := 833 / 1000
    let P := mat2 (62594 / 10000) (-5219 / 10000) (-5219 / 10000) (114302 / 10000)
    let σ := sigmaMax c d μ (6 * d) P example71_isJumpLyapunovMatrix.1.isHermitian
    let x₀ := mkTwoAgentState 2 (-1) 1 (9 / 5) c 0 0 0 0
    ∃ E_dom ψ,
      IsMaximalSolution (twoAgentHybridSystem c d μ) E_dom ψ ∧
      Dynamics.IsCompleteHybridTimeDomain E_dom ∧
      ψ (0, 0) = x₀ ∧
      tauICoord (ψ (0, 0)) ≠ tauKCoord (ψ (0, 0)) ∧
      aICoord (ψ (0, 0)) = 1 ∧ aKCoord (ψ (0, 0)) = 9 / 5 ∧
      (liftToErrorState ∘ ψ) (0, 0) ∈
        (twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) ∩ initSet c d ∧
      IsErrorConsistent ((liftToErrorState ∘ ψ) (0, 0)) ∧
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
        Metric.infDist (liftToErrorState (ψ (t, j))) (syncSet d) ≤
          Real.sqrt ((lyapMaxEig P (6 * d) / lyapMinEig P (6 * d)) *
            etaRate P d σ ^ (j / 6 : ℕ) * rhoRate P c d 1 ^ j *
            Real.exp (gammaPaper P c d 1 * c / lyapMinEig P (6 * d))) *
            Metric.infDist (liftToErrorState (ψ (0, 0))) (syncSet d) := by
  intro c d μ P σ x₀
  have hc : 0 < c := by norm_num [c]
  have hcd : c ≤ d := by norm_num [c, d]
  obtain ⟨hx₀_mem, hξ_mem⟩ := mkTwoAgentState_zero_mem_flowAndInit hc hcd 2 (-1) 1 (9 / 5)
  obtain ⟨E_dom, ψ, hmax, hψ0⟩ := exists_isMaximalSolution_twoAgent hc hcd μ hx₀_mem
  have hcomp := isComplete_of_isMaximalSolution_twoAgent hc hcd μ hmax
  have hmax_err := isMaximalSolution_liftToErrorState hmax
  have hLMI := example71_isJumpLyapunovMatrix
  have hσ : σ ∈ Set.Ioc 0 (sigmaMax c d μ (6 * d) P hLMI.1.isHermitian) :=
    ⟨sigmaMax_pos hLMI, le_rfl⟩
  have hinit_err : (liftToErrorState ∘ ψ) (0, 0) ∈
      (twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d) ∩ initSet c d := by
    simpa [Function.comp_apply, hψ0] using hξ_mem
  have hcons_err : IsErrorConsistent ((liftToErrorState ∘ ψ) (0, 0)) :=
    isErrorConsistent_liftToErrorState (ψ (0, 0))
  refine ⟨E_dom, ψ, hmax, hcomp, hψ0, by simp [hψ0]; norm_num, by simp [hψ0],
    by simp [hψ0], hinit_err, hcons_err, fun t j htj ↦ ?_⟩
  exact thm_twoAgent_bound_of_mem_initSet hc hcd hLMI.1 hLMI.2 hσ zero_lt_one hmax_err.1
    hinit_err hcons_err htj

end NominalTwoAgent

/-! ### 2. Strict Asymmetric-Delay (`0 < c < d`) Complete Synchronization Witness -/

section StrictAsymmetricDelayWitness

/-- Feasibility of `IsJumpLyapunovMatrix` for strict asymmetric delays `c = 19 / 200 < 1 / 10 = d`
with deadbeat rate-adaptation gain `μ = 100 / 39` (`1 - μ * gamma2 c d = 0`) and diagonal matrix
`P = mat2 1 0 0 2`. -/
theorem asymDelay_isJumpLyapunovMatrix :
    IsJumpLyapunovMatrix (19 / 200) (1 / 10) (100 / 39) (6 * (1 / 10)) (mat2 1 0 0 2) :=
  isJumpLyapunovMatrix_mat2 (by norm_num) (by norm_num)
    (by rw [gamma1_def, gamma2_def]; norm_num)

/-- Simultaneous verification of all strict asymmetric-delay contraction hypotheses at
`c = 19 / 200`, `d = 1 / 10`, `μ = 100 / 39`, `P = mat2 1 0 0 2`, `σ = 1`, and `epsParam = 1`,
including explicit Rayleigh sandwich bounds `1 / 2 ≤ lyapMinEig P (6 * d)` and
`lyapMaxEig P (6 * d) ≤ 3` and the strict contraction inequality
`etaRate P d 1 ^ (1 / 6 : ℝ) * rhoRate P c d 1 < 1`. -/
theorem asymDelay_rate_lt_one :
    let c : ℝ := 19 / 200; let d : ℝ := 1 / 10; let μ : ℝ := 100 / 39; let P := mat2 1 0 0 2
    0 < c ∧ c < d ∧ 0 < μ ∧
      (1 : ℝ) ∈ Set.Ioc 0 (sigmaMax c d μ (6 * d) P asymDelay_isJumpLyapunovMatrix.1.isHermitian) ∧
      (1 / 2 : ℝ) ≤ lyapMinEig P (6 * d) ∧
      lyapMaxEig P (6 * d) ≤ 3 ∧
      etaRate P d 1 ^ (1 / 6 : ℝ) * rhoRate P c d 1 < 1 := by
  dsimp only
  set P := mat2 1 0 0 2
  have hLMI : IsJumpLyapunovMatrix (19 / 200) (1 / 10) (100 / 39) (6 * (1 / 10)) P :=
    asymDelay_isJumpLyapunovMatrix
  have hσ_mem : (1 : ℝ) ∈
      Set.Ioc 0 (sigmaMax (19 / 200) (1 / 10) (100 / 39) (6 * (1 / 10)) P hLMI.1.isHermitian) :=
    sigma_mem_Ioc_of_deadbeat (by rw [gamma2_def]; norm_num) hLMI.1.isHermitian
      zero_lt_one le_rfl (by rw [gamma1_def]; norm_num)
  have hmin_ge : (1 / 2 : ℝ) ≤ lyapMinEig P (6 * (1 / 10)) :=
    le_lyapMinEig_of_forall (by norm_num) fun r hr v ↦ by
      rw [lyapQuad_eq hLMI.1.isHermitian, norm_sq_fin2]
      simp only [P, mat2_zero_zero, mat2_zero_one, mat2_one_one]
      have hrsq : r ^ 2 ≤ 9 / 25 := by nlinarith [hr.1, hr.2]
      have hsos : 1 * (v 0 + v 1 * r) ^ 2 + 2 * 0 * v 1 * (v 0 + v 1 * r) + 2 * (v 1) ^ 2 -
          (1 / 2) * ((v 0) ^ 2 + (v 1) ^ 2) =
          (1 / 2) * (v 0 + 2 * r * v 1) ^ 2 + (3 / 2 - r ^ 2) * (v 1) ^ 2 := by ring
      nlinarith [sq_nonneg (v 0 + 2 * r * v 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 3 / 2 - r ^ 2) (sq_nonneg (v 1))]
  have hmax_le : lyapMaxEig P (6 * (1 / 10)) ≤ 3 :=
    lyapMaxEig_le_of_forall (by norm_num) fun r hr v ↦ by
      rw [lyapQuad_eq hLMI.1.isHermitian, norm_sq_fin2]
      simp only [P, mat2_zero_zero, mat2_zero_one, mat2_one_one]
      have hrsq : r ^ 2 ≤ 9 / 25 := by nlinarith [hr.1, hr.2]
      have hsos : 3 * ((v 0) ^ 2 + (v 1) ^ 2) -
          (1 * (v 0 + v 1 * r) ^ 2 + 2 * 0 * v 1 * (v 0 + v 1 * r) + 2 * (v 1) ^ 2) =
          2 * (v 0 - (1 / 2) * r * v 1) ^ 2 + (1 - (3 / 2) * r ^ 2) * (v 1) ^ 2 := by ring
      nlinarith [sq_nonneg (v 0 - (1 / 2) * r * v 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (3 / 2) * r ^ 2) (sq_nonneg (v 1))]
  have hmin_pos : 0 < lyapMinEig P (6 * (1 / 10)) := by linarith
  have hmax_pos : 0 < lyapMaxEig P (6 * (1 / 10)) :=
    hmin_pos.trans_le (lyapMinEig_le_lyapMaxEig P (by norm_num))
  have heta_Ioo := one_sub_div_lyapMaxEig_mem_Ioo hLMI (by norm_num) hσ_mem
  have heta_pos : 0 < etaRate P (1 / 10) 1 := by
    rw [etaRate_def, abs_of_pos heta_Ioo.1]; exact heta_Ioo.1
  have heta_le : etaRate P (1 / 10) 1 ≤ 2 / 3 := by
    rw [etaRate_def, abs_of_pos heta_Ioo.1]
    have hdiv : (1 / 3 : ℝ) ≤ 1 / lyapMaxEig P (6 * (1 / 10)) :=
      (le_div_iff₀ hmax_pos).mpr (by linarith)
    linarith
  have hgp : gammaPaper P (19 / 200) (1 / 10) 1 * (19 / 200) = 11 / 1000 := by
    rw [gammaPaper_def]; simp only [P, mat2_zero_zero, mat2_zero_one]
    rw [abs_of_neg (by norm_num)]; norm_num
  have hexp_arg : 6 * (gammaPaper P (19 / 200) (1 / 10) 1 * (19 / 200) /
      (2 * lyapMinEig P (6 * (1 / 10)))) ≤ 33 / 500 := by
    rw [hgp, show 6 * ((11 / 1000 : ℝ) / (2 * lyapMinEig P (6 * (1 / 10)))) =
      (33 / 1000) / lyapMinEig P (6 * (1 / 10)) by ring]
    exact (div_le_iff₀ hmin_pos).mpr (by linarith)
  have hrho6_le : rhoRate P (19 / 200) (1 / 10) 1 ^ (6 : ℕ) ≤ Real.exp (33 / 500) := by
    rw [rhoRate_def, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by simpa using hexp_arg)
  have hexp_lt : (2 / 3 : ℝ) * Real.exp (33 / 500) < 1 := by
    have hlow : (467 / 500 : ℝ) ≤ Real.exp (-(33 / 500)) := by
      linarith [Real.add_one_le_exp (-(33 / 500 : ℝ))]
    calc (2 / 3 : ℝ) * Real.exp (33 / 500)
        < Real.exp (-(33 / 500)) * Real.exp (33 / 500) :=
          mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  set z := etaRate P (1 / 10) 1 ^ (1 / 6 : ℝ) * rhoRate P (19 / 200) (1 / 10) 1
  have hz_nn : 0 ≤ z :=
    mul_nonneg (Real.rpow_nonneg heta_pos.le _) (by rw [rhoRate_def]; positivity)
  have hz6_lt : z ^ (6 : ℕ) < 1 := by
    have hz6_eq : z ^ (6 : ℕ) = etaRate P (1 / 10) 1 * rhoRate P (19 / 200) (1 / 10) 1 ^ (6 : ℕ) :=
      by dsimp [z]; rw [mul_pow, ← Real.rpow_mul_natCast heta_pos.le,
        show (1 / 6 : ℝ) * (6 : ℕ) = 1 by norm_num, Real.rpow_one]
    rw [hz6_eq]
    exact (mul_le_mul heta_le hrho6_le (by rw [rhoRate_def]; positivity) (by norm_num)).trans_lt
      hexp_lt
  refine ⟨by norm_num, by norm_num, by norm_num, hσ_mem, hmin_ge, hmax_le, ?_⟩
  by_contra! hge
  linarith [show (1 : ℝ) ≤ z ^ (6 : ℕ) by simpa using pow_le_pow_left₀ zero_le_one hge 6]

/-- Concrete strict asymmetric-delay (`0 < c < d`) instantiation of both
`thm_twoAgent_globallyAttractive` and `twoAgent_clock_and_rate_sync` at `c = 19 / 200`,
`d = 1 / 10`, `μ = 100 / 39` from the uninitialized state
`x₀ = mkTwoAgentState 2 (-1) 1 (9 / 5) (1 / 10) 0 0 5 1` (`τ_i(0) = 2`, `τ_k(0) = -1`,
`a_i(0) = 1`, `a_k(0) = 9 / 5`, zero memory buffers outside `initSet`), yielding global
attractivity of `syncSet d` and a complete trajectory synchronizing both clocks and clock rates. -/
theorem asymDelay_globallyAttractive_and_sync :
    let c : ℝ := 19 / 200; let d : ℝ := 1 / 10; let μ : ℝ := 100 / 39
    let x₀ := mkTwoAgentState 2 (-1) 1 (9 / 5) d 0 0 5 1
    IsGloballyAttractiveOn (twoAgentErrorHybridSystem c d μ) (syncSet d)
        {x_ε ∈ twoAgentErrorFlowSet c d ∪ twoAgentErrorJumpSet d | IsErrorConsistent x_ε} ∧
      liftToErrorState x₀ ∉ initSet c d ∧
      ∃ E_dom ψ,
        IsMaximalSolution (twoAgentHybridSystem c d μ) E_dom ψ ∧
        ψ (0, 0) = x₀ ∧
        Dynamics.IsCompleteHybridTimeDomain E_dom ∧
        ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → T ≤ t + (j : ℝ) →
          Metric.infDist (liftToErrorState (ψ (t, j))) (syncSet d) < ε ∧
            |tauICoord (ψ (t, j)) - tauKCoord (ψ (t, j))| < ε ∧
            |aICoord (ψ (t, j)) - aKCoord (ψ (t, j))| < ε := by
  intro c d μ x₀
  have hLMI := asymDelay_isJumpLyapunovMatrix
  obtain ⟨hc, hcd_lt, _, hσ, _, _, hrate⟩ := asymDelay_rate_lt_one
  have hattr := thm_twoAgent_globallyAttractive hc hcd_lt.le hLMI.1 hLMI.2 hσ zero_lt_one hrate
  have hnot_init : liftToErrorState x₀ ∉ initSet c d := fun hM ↦ by
    have hp5 := mem_initSetPiece_five_iff.mp
      (mem_initSetPiece_of_mem_initSet hM (show pCoord (baseState (liftToErrorState x₀)) =
        ((5 : Fin 6).1 : ℝ) by simp [x₀]))
    have h0 := hp5.2.2.2.1; rw [rhoI_def] at h0; simp [x₀, d] at h0
  have hx₀_C : x₀ ∈ twoAgentFlowSet c d ∪ twoAgentJumpSet d :=
    Or.inl (Or.inr ⟨⟨⟨by simp [x₀, d], le_rfl⟩, by simp [x₀], by simp [x₀]⟩, by simp [x₀],
      by simp [x₀, d], le_rfl⟩)
  obtain ⟨E_dom, ψ, hmax, hψ0⟩ := exists_isMaximalSolution_twoAgent hc hcd_lt.le μ hx₀_C
  obtain ⟨hcomp, hsync⟩ := twoAgent_clock_and_rate_sync hc hcd_lt.le hLMI.1 hLMI.2 hσ zero_lt_one
    hrate hmax
  have hmax_err := isMaximalSolution_liftToErrorState hmax
  have hconv_err := (hattr hmax_err ⟨hmax_err.2.2.1, isErrorConsistent_liftToErrorState _⟩).2
  refine ⟨hattr, hnot_init, E_dom, ψ, hmax, hψ0, hcomp, fun ε hε ↦ ?_⟩
  obtain ⟨T₁, hT₁⟩ := hconv_err ε hε
  obtain ⟨T₂, hT₂⟩ := hsync ε hε
  exact ⟨max T₁ T₂, fun t j htj hge ↦ ⟨hT₁ htj ((le_max_left T₁ T₂).trans hge),
    (hT₂ htj ((le_max_right T₁ T₂).trans hge)).1, (hT₂ htj ((le_max_right T₁ T₂).trans hge)).2⟩⟩

end StrictAsymmetricDelayWitness

/-! ### 3. Equal-Delay Mismatched-Rate Benchmark (`c = d = 1/2, a_i = 1, a_k = 4/5`) -/

section EqualDelayMismatchedRateBenchmark

/-- Feasibility of `IsJumpLyapunovMatrix` for the equal-delay benchmark `c = d = 1 / 2` with
deadbeat gain `μ = 1 / 2` (`gamma2 = 2`, `1 - μ * gamma2 = 0`) and `P = mat2 1 0 0 4`. -/
theorem equalDelay_isJumpLyapunovMatrix :
    IsJumpLyapunovMatrix (1 / 2) (1 / 2) (1 / 2) (6 * (1 / 2)) (mat2 1 0 0 4) :=
  isJumpLyapunovMatrix_mat2 (by norm_num) (by norm_num)
    (by rw [gamma1_def, gamma2_def]; norm_num)

/-- Direct comparison on the mismatched-rate benchmark `a_i = 1`, `a_k = 4 / 5`, `c = d = 1 / 2`
for arbitrary initial clock offsets `τᵢ₀, τₖ₀`: whereas unadapted two-way offset correction leaves
a nonzero clock error after every exchange round `m : ℕ`, the adaptive hybrid system
`twoAgentHybridSystem (1 / 2) (1 / 2) (1 / 2)` admits a complete maximal trajectory from
`mkTwoAgentState τᵢ₀ τₖ₀ 1 (4 / 5) (1 / 2) 0 0 0 0` that synchronizes both clocks and clock
rates. -/
theorem equalDelay_mismatchedRate_sync (τᵢ₀ τₖ₀ : ℝ) :
    let t := exchangeTime (1 / 2 : ℝ) (1 / 2 : ℝ)
    let x₀ := mkTwoAgentState τᵢ₀ τₖ₀ 1 (4 / 5) (1 / 2) 0 0 0 0
    (∀ m : ℕ, affineClock 1 τᵢ₀ (t (2 * m + 6)) - (affineClock (4 / 5 : ℝ) τₖ₀ (t (2 * m + 6)) +
        offsetCorrection (affineClock 1 τᵢ₀ (t (2 * m + 1)))
          (affineClock (4 / 5 : ℝ) τₖ₀ (t (2 * m + 2)))
          (affineClock (4 / 5 : ℝ) τₖ₀ (t (2 * m + 3)))
          (affineClock 1 τᵢ₀ (t (2 * m + 4)))) ≠ 0) ∧
      ∃ E_dom ψ,
        IsMaximalSolution (twoAgentHybridSystem (1 / 2) (1 / 2) (1 / 2)) E_dom ψ ∧
        ψ (0, 0) = x₀ ∧
        Dynamics.IsCompleteHybridTimeDomain E_dom ∧
        ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃s : ℝ⦄ ⦃j : ℕ⦄, (s, j) ∈ E_dom → T ≤ s + (j : ℝ) →
          |tauICoord (ψ (s, j)) - tauKCoord (ψ (s, j))| < ε ∧
            |aICoord (ψ (s, j)) - aKCoord (ψ (s, j))| < ε := by
  intro t x₀
  have hLMI := equalDelay_isJumpLyapunovMatrix
  have hσ : (1 / 2 : ℝ) ∈
      Set.Ioc 0 (sigmaMax (1 / 2) (1 / 2) (1 / 2) (6 * (1 / 2)) (mat2 1 0 0 4)
        hLMI.1.isHermitian) :=
    sigma_mem_Ioc_of_deadbeat (by rw [gamma2_def]; norm_num) hLMI.1.isHermitian
      (by norm_num) (by norm_num) (by rw [gamma1_def]; norm_num)
  have heta_Ioo := one_sub_div_lyapMaxEig_mem_Ioo hLMI (by norm_num) hσ
  have heta_Ioo' : 0 < etaRate (mat2 1 0 0 4) (1 / 2) (1 / 2) ∧
      etaRate (mat2 1 0 0 4) (1 / 2) (1 / 2) < 1 := by
    rw [etaRate_def, abs_of_pos heta_Ioo.1]; exact heta_Ioo
  have hrho1 : rhoRate (mat2 1 0 0 4) (1 / 2) (1 / 2) 1 = 1 := by
    rw [rhoRate_def, gammaPaper_def]; simp
  have hrate : etaRate (mat2 1 0 0 4) (1 / 2) (1 / 2) ^ (1 / 6 : ℝ) *
      rhoRate (mat2 1 0 0 4) (1 / 2) (1 / 2) 1 < 1 := by
    rw [hrho1, mul_one]
    exact (Real.rpow_lt_rpow heta_Ioo'.1.le heta_Ioo'.2 (by norm_num)).trans_eq (Real.one_rpow _)
  have hx₀_mem := (mkTwoAgentState_zero_mem_flowAndInit (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    τᵢ₀ τₖ₀ 1 (4 / 5)).1
  obtain ⟨E_dom, ψ, hmax, hψ0⟩ :=
    exists_isMaximalSolution_twoAgent (by norm_num) le_rfl (1 / 2) hx₀_mem
  obtain ⟨hcomp, hsync⟩ := twoAgent_clock_and_rate_sync (by norm_num) le_rfl hLMI.1 hLMI.2 hσ
    zero_lt_one hrate hmax
  exact ⟨fun m ↦ (mismatchedRate_offset_exchangeTime τᵢ₀ τₖ₀ m).2, E_dom, ψ, hmax, hψ0, hcomp,
    hsync⟩

end EqualDelayMismatchedRateBenchmark

/-! ### 4. Perturbed-Channel / Perturbed-Skew LMI Disproof and Repaired Certificate -/

section PerturbedSettingCertificates

/-- Disproof of `IsJumpLyapunovMatrix` at `c = 1 / 5`, `d = 1 / 2`, `μ = 3571 / 10000`, and
horizon `6 * (1 / 2)` for the symmetric matrix
`mat2 (5435 / 1000) (1041 / 1000) (1041 / 1000) (160982 / 10000)`. -/
theorem example72_paper_not_isJumpLyapunovMatrix :
    ¬ IsJumpLyapunovMatrix (1 / 5) (1 / 2) (3571 / 10000) (6 * (1 / 2))
      (mat2 (5435 / 1000) (1041 / 1000) (1041 / 1000) (160982 / 10000)) := by
  rw [isJumpLyapunovMatrix_mat2_iff, gamma1_def, gamma2_def]
  norm_num

/-- Although `P = mat2 (5435 / 1000) (1041 / 1000) (1041 / 1000) (160982 / 10000)` is positive
definite, on an initialized, error-consistent state at `p = 5`, `q = 1`, `τ = 0` with rates
`a_i = 11 / 10` and `a_k = 3 / 4` (`c = 1 / 5`, `d = 1 / 2`, `μ = 3571 / 10000`), `lyapFun`
strictly increases across protocol completion jump `ℓ = 5`. -/
theorem example72_paper_lyapFun_jump6_increase :
    let c : ℝ := 1 / 5; let d : ℝ := 1 / 2; let μ : ℝ := 3571 / 10000
    let P := mat2 (5435 / 1000) (1041 / 1000) (1041 / 1000) (160982 / 10000)
    let mi : Fin 6 → ℝ := ![-11 / 20, -77 / 100, -9 / 10, -21 / 20, -209 / 100, 0]
    let x_ε := liftToErrorState (mkTwoAgentState 0 0 (11 / 10) (3 / 4) 0 mi 0 5 1)
    P.PosDef ∧ x_ε ∈ initSet c d ∩ twoAgentErrorJumpSetPiece d 5 ∧ IsErrorConsistent x_ε ∧
      0 < lyapFun c d P (twoAgentErrorJumpMapPiece c d μ 5 x_ε) - lyapFun c d P x_ε := by
  intro c d μ P mi x_ε
  have hP : P.PosDef := (posDef_mat2_iff _ _ _).mpr ⟨by norm_num, by norm_num⟩
  have hxS : x_ε ∈ twoAgentErrorStateSet d :=
    ⟨⟨le_rfl, by norm_num [x_ε, d]⟩, by simp [x_ε], by simp [x_ε]⟩
  have hxM : x_ε ∈ initSet c d := mem_initSet_iff.mpr ⟨5, mem_initSetPiece_five_iff.mpr
    ⟨hxS, by simp [x_ε], by simp [x_ε],
      by rw [rhoI_def]; simp [x_ε, mi, c, d]; norm_num,
      by rw [rhoI_def]; simp [x_ε, mi, c, d]; norm_num,
      by rw [rhoK_def]; simp [x_ε, mi, c, d]; norm_num,
      by rw [rhoK_def]; simp [x_ε, mi, c, d]; norm_num,
      by rw [rhoI_def]; simp [x_ε, mi, c, d]; norm_num⟩⟩
  have hxD : x_ε ∈ twoAgentErrorJumpSetPiece d 5 := ⟨hxS, by simp [x_ε], by simp [x_ε]⟩
  have hcons : IsErrorConsistent x_ε := isErrorConsistent_liftToErrorState _
  refine ⟨hP, ⟨hxM, hxD⟩, hcons, ?_⟩
  rw [lyapFun_jump6_sub_eq (by norm_num [c]) μ P ⟨hxM, hxD⟩ hcons, jumpLMI_def, lyapMat_def,
    exp_smul_driftMat, jumpGainMat_def, gamma1_def, gamma2_def]
  simp only [P, x_ε, mat2_transpose, mat2_mul, mat2_sub, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one,
    errVec_liftToErrorState_zero, errVec_liftToErrorState_one, tauICoord_mkTwoAgentState,
    tauKCoord_mkTwoAgentState, aICoord_mkTwoAgentState, aKCoord_mkTwoAgentState]
  norm_num [c, d, μ]

/-- Repaired jump Lyapunov certificate `P = mat2 1 0 0 30` satisfying `IsJumpLyapunovMatrix` at
`c = 1 / 5`, `d = 1 / 2`, `μ = 3571 / 10000`, and horizon `6 * (1 / 2)`. -/
theorem example72_repaired_isJumpLyapunovMatrix :
    IsJumpLyapunovMatrix (1 / 5) (1 / 2) (3571 / 10000) (6 * (1 / 2)) (mat2 1 0 0 30) :=
  isJumpLyapunovMatrix_mat2 (by norm_num) (by norm_num)
    (by rw [gamma1_def, gamma2_def]; norm_num)
end PerturbedSettingCertificates

/-! ### 5. Three-Node (`N = 2` Child Nodes) Multi-Agent Certificate and Synchronization -/
section MultiAgentThreeNodeNetwork
/-- At the `N = 2` child-node round-robin horizon `multiHorizon 2 (1 / 10) (1 / 5) = 9 / 5`, the
two-agent matrix `mat2 (62594 / 10000) (-5219 / 10000) (-5219 / 10000) (114302 / 10000)` does not
satisfy `IsJumpLyapunovMatrix (1 / 10) (1 / 5) (833 / 1000) (multiHorizon 2 (1 / 10) (1 / 5))`. -/
theorem example74_paperMat_not_isJumpLyapunovMatrix :
    ¬ IsJumpLyapunovMatrix (1 / 10) (1 / 5) (833 / 1000) (multiHorizon 2 (1 / 10) (1 / 5))
      (mat2 (62594 / 10000) (-5219 / 10000) (-5219 / 10000) (114302 / 10000)) := by
  have hH : multiHorizon 2 (1 / 10) (1 / 5) = (2 : ℝ) * (3 * (1 / 10) + 3 * (1 / 5)) := rfl
  rw [hH, isJumpLyapunovMatrix_mat2_iff, gamma1_def, gamma2_def]; norm_num

/-- Feasibility of the diagonal certificate `P = mat2 1 0 0 10` for `IsJumpLyapunovMatrix` on the
3-node (`N = 2` child nodes) multi-agent network at `c = 1 / 10`, `d = 1 / 5`,
`μ = 833 / 1000`, and full round-robin cycle horizon `multiHorizon 2 (1 / 10) (1 / 5)`. -/
theorem example74_repaired_isJumpLyapunovMatrix :
    IsJumpLyapunovMatrix (1 / 10) (1 / 5) (833 / 1000) (multiHorizon 2 (1 / 10) (1 / 5))
      (mat2 1 0 0 10) := by
  have hH : multiHorizon 2 (1 / 10) (1 / 5) = (2 : ℝ) * (3 * (1 / 10) + 3 * (1 / 5)) := rfl
  rw [hH]; exact isJumpLyapunovMatrix_mat2 (by norm_num) (by norm_num)
    (by rw [gamma1_def, gamma2_def]; norm_num)

/-- Concrete 3-node (`N = 2` child nodes) multi-agent network instantiation of both
`thm_multiAgent_globallyAttractive` and `multiAgent_clock_and_rate_sync` at `c = 1 / 10`,
`d = 1 / 5`, `μ = 833 / 1000` with distinct rates `a_R = 1`, `a_1 = 3 / 5`, `a_2 = 7 / 5` in
`[1 / 2, 3 / 2]`, distinct initial offsets `τ_R = 0`, `τ_{S_1} = 3`, `τ_{S_2} = -2`, and zero
initial memory buffers outside `multiInitSet`, yielding global attractivity of
`multiSyncSet 2 (1 / 10) (1 / 5)` and a complete maximal trajectory synchronizing both child
clocks and both child clock rates with Node `R`. -/
theorem example74_multiAgent_sync :
    let c : ℝ := 1 / 10; let d : ℝ := 1 / 5; let μ : ℝ := 833 / 1000
    let x₀ : MultiAgentSpace 2 :=
      mkMultiAgentState 0 ![3, -2] 1 ![3 / 5, 7 / 5] c ![3 / 5, 3 / 2] 0 0 1 2 0
    aRCoord x₀ ∈ Set.Icc (1 / 2) (3 / 2) ∧
      (∀ i : Fin 2, aSCoord x₀ i ∈ Set.Icc (1 / 2) (3 / 2)) ∧
      IsTimerSynced 2 c d x₀ ∧
      liftMultiToErrorState x₀ ∉ multiInitSet 2 c d ∧
      IsGloballyAttractiveOn (multiAgentErrorHybridSystem 2 c d μ) (multiSyncSet 2 c d)
        {x_ε | IsTimerSynced 2 c d (multiBaseState x_ε) ∧ IsMultiErrorConsistent x_ε} ∧
      ∃ E_dom ψ,
        IsMaximalSolution (multiAgentHybridSystem 2 c d μ) E_dom ψ ∧
        ψ (0, 0) = x₀ ∧
        Dynamics.IsCompleteHybridTimeDomain E_dom ∧
        ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → T ≤ t + (j : ℝ) →
          Metric.infDist (liftMultiToErrorState (ψ (t, j))) (multiSyncSet 2 c d) < ε ∧
            ∀ i : Fin 2,
              |tauRCoord (ψ (t, j)) - tauSCoord (ψ (t, j)) i| < ε ∧
                |aRCoord (ψ (t, j)) - aSCoord (ψ (t, j)) i| < ε := by
  intro c d μ x₀; have hc : 0 < c := by norm_num [c]
  have hcd : c ≤ d := by norm_num [c, d]
  have hLMI := example74_repaired_isJumpLyapunovMatrix
  have haR : aRCoord x₀ ∈ Set.Icc (1 / 2) (3 / 2) :=
    ⟨by simp [x₀]; norm_num, by simp [x₀]; norm_num⟩
  have haS : ∀ i : Fin 2, aSCoord x₀ i ∈ Set.Icc (1 / 2) (3 / 2) := fun i ↦ by
    fin_cases i <;> exact ⟨by simp [x₀]; norm_num, by simp [x₀]; norm_num⟩
  have hsync₀ : IsTimerSynced 2 c d x₀ := by
    refine ⟨0, 2, by simp [x₀], by simp [x₀], by simp [x₀], ⟨hc.le, le_rfl⟩, fun m ↦ ?_⟩
    fin_cases m
    · change agentTimerCoord x₀ 0 = (multiTimerCoord x₀ + c + 2 * d) +
        (((0 + 2 - 0) % 2 : ℕ) : ℝ) * (3 * c + 3 * d)
      simp [x₀, c, d]; norm_num
    · change agentTimerCoord x₀ 1 = (multiTimerCoord x₀ + c + 2 * d) +
        (((1 + 2 - 0) % 2 : ℕ) : ℝ) * (3 * c + 3 * d)
      simp [x₀, c, d]; norm_num
  have hnot_init : liftMultiToErrorState x₀ ∉ multiInitSet 2 c d := fun hM ↦ by
    obtain ⟨k, _, i, hℓ, hk⟩ := Set.mem_iUnion.mp hM
    obtain rfl : i = 0 := by simpa [x₀] using hℓ.symm
    fin_cases k <;> [exact absurd (by simpa [x₀] using hk.1 : (2 : ℝ) = 0) (by norm_num);
      exact absurd (by simpa [x₀] using hk.1 : (2 : ℝ) = 1) (by norm_num); skip;
      exact absurd (by simpa [x₀] using hk.1 : (2 : ℝ) = 3) (by norm_num);
      exact absurd (by simpa [x₀] using hk.1 : (2 : ℝ) = 4) (by norm_num);
      exact absurd (by simpa [x₀] using hk.1 : (2 : ℝ) = 5) (by norm_num)]
    have h0 : memSCoord x₀ 0 - (tauSCoord x₀ 0 - aSCoord x₀ 0 *
        ((1 - multiQCoord x₀) * c + multiQCoord x₀ * d - multiTimerCoord x₀) -
        aSCoord x₀ 0 * 0) = 0 := hk.2.2.1
    simp [x₀, c, d] at h0
  have hattr := thm_multiAgent_globallyAttractive (N := 2) hc hcd hLMI.1 hLMI.2
  obtain ⟨E_dom, ψ, hmax, hψ0, hcomp⟩ := exists_isMaximalSolution_multiAgent hc.le hcd μ hsync₀
  have hsync_ψ0 : IsTimerSynced 2 c d (ψ (0, 0)) := hψ0.symm ▸ hsync₀
  obtain ⟨_, hsync⟩ := multiAgent_clock_and_rate_sync hc hcd hLMI.1 hLMI.2 hmax hsync_ψ0
  have hmax_err := isMaximalSolution_liftMultiToErrorState hmax
  have hconv_err := (hattr hmax_err ⟨hsync_ψ0,
    isMultiErrorConsistent_liftMultiToErrorState (ψ (0, 0))⟩).2
  refine ⟨haR, haS, hsync₀, hnot_init, hattr, E_dom, ψ, hmax, hψ0, hcomp, fun ε hε ↦ ?_⟩
  obtain ⟨T₁, hT₁⟩ := hconv_err ε hε; obtain ⟨T₂, hT₂⟩ := hsync ε hε
  exact ⟨max T₁ T₂, fun t j htj hge ↦ ⟨hT₁ htj ((le_max_left T₁ T₂).trans hge),
    fun i ↦ hT₂ htj ((le_max_right T₁ T₂).trans hge) i⟩⟩
end MultiAgentThreeNodeNetwork
end Papers.arxiv_2210_10185
