module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Bhandari, Jakiw Pidstrigach,
   Sebastian Reich, "Affine Invariant ensemble transform methods to improve predictive uncertainty
   in neural networks", arXiv:2309.04742 (v1, 2023-09-09), https://arxiv.org/abs/2309.04742.
   Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_2309_04742.DynamicalSystems

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall

/-!
# Global Existence, Uniqueness, Flow Continuity, and Lyapunov Bounds for IPS Samplers

Local Lipschitzness on closed balls, deterministic Grönwall and $P_{\mathrm{prior}}^{-1}$-weighted
Lyapunov bounds, global forward ODE existence and uniqueness, and continuous/measurable flow maps
for the homotopy and deterministic second-order interacting particle systems (IPSs) of Diksha
Bhandari, Jakiw Pidstrigach, and Sebastian Reich (`arXiv:2309.04742v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_04742.homotopyEnsembleRHS`, `Papers.arxiv_2309_04742.aldiEnsembleRHS`,
  `Papers.arxiv_2309_04742.lipschitzOnWith_homotopyEnsembleRHS_closedBall`,
  `Papers.arxiv_2309_04742.lipschitzOnWith_aldiEnsembleRHS_closedBall`.
- `Papers.arxiv_2309_04742.trace_empCov_le_exp_mul`,
  `Papers.arxiv_2309_04742.matFrobNorm_empCov_le_exp_mul`,
  `Papers.arxiv_2309_04742.norm_empMean_sub_prior_sq_le_of_aldi`,
  `Papers.arxiv_2309_04742.aldiAprioriConst`, `Papers.arxiv_2309_04742.avg_norm_sq_le_of_aldi`.
- `Papers.arxiv_2309_04742.existsUnique_global_homotopyParticleODE`,
  `Papers.arxiv_2309_04742.existsUnique_global_aldiParticleODE`,
  `Papers.arxiv_2309_04742.aldiFlow`, `Papers.arxiv_2309_04742.isGlobalForwardODESol_aldiFlow`,
  `Papers.arxiv_2309_04742.continuous_aldiFlow`, `Papers.arxiv_2309_04742.measurable_aldiFlow`.

## Source correspondence

- `journal.tex` (`arXiv:2309.04742v1`): Section 3.2 (lines 569–572),
  Section C.1 (`\label{prop:ips_existence}` part 1, lines 1521–1554), Section C.2
  (`\label{sec:apriori_moment_bound}`, lines 651–656, 1558–1585), and Section C.3
  (`\label{prop:convergence_estimators}` Items 6–7, lines 1907–1949).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped BigOperators Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_04742

/-! ### 1. Ensemble Vector Fields and Local Lipschitzness on Closed Balls -/

section LocalLipschitz

variable {D N J : ℕ}

private lemma matOpNorm_sum_le {ι m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix m n ℝ) :
    matOpNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, matOpNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matOpNorm_add_le _ _).trans (add_le_add_right ih _)

private lemma avg_le_of_le (hJ : 0 < J) {f : Fin J → ℝ} {C : ℝ} (hf : ∀ j : Fin J, f j ≤ C) :
    (J : ℝ)⁻¹ * ∑ j : Fin J, f j ≤ C := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hf j) (by positivity)).trans ?_
  simp [Finset.sum_const, Fintype.card_fin, inv_mul_cancel_left₀ hJ0]

private lemma matOpNorm_vecMulVec_le (u v : EuclideanSpace ℝ (Fin D)) :
    matOpNorm (Matrix.vecMulVec u.ofLp v.ofLp) ≤ ‖u‖ * ‖v‖ := by
  rw [matOpNorm_eq_opNorm_toContinuousLinearMap]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hact : (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin x = ⟪x, v⟫ • u := by
    ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change ‖(Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin x‖ ≤ ‖u‖ * ‖v‖ * ‖x‖
  rw [hact, norm_smul, Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x v) (norm_nonneg u)]

private lemma norm_toEuclideanLin_sub_le' {m n : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin n) ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin n)) : ‖A₁.toEuclideanLin u₁ - A₂.toEuclideanLin u₂‖ ≤
      matOpNorm (A₁ - A₂) * ‖u₁‖ + matOpNorm A₂ * ‖u₁ - u₂‖ := by
  rw [show A₁.toEuclideanLin u₁ - A₂.toEuclideanLin u₂ =
    (A₁ - A₂).toEuclideanLin u₁ + A₂.toEuclideanLin (u₁ - u₂) by
      simp only [map_sub, LinearMap.sub_apply]; abel]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_toEuclideanLin_le _ _) (norm_toEuclideanLin_le _ _))

/-- Exact bias-variance identity `(1 / J) ∑_j ‖θ^j‖^2 = ‖empMean θ‖^2 + (empCov θ).trace`. -/
theorem avg_norm_sq_eq_norm_empMean_sq_add_trace_empCov (hJ : 0 < J)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    (1 / (J : ℝ)) * ∑ j : Fin J, ‖θ j‖ ^ 2 = ‖empMean θ‖ ^ 2 + (empCov θ).trace := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  have hexp : ∀ j : Fin J, ‖θ j‖ ^ 2 =
      ‖θ j - empMean θ‖ ^ 2 + 2 * ⟪θ j - empMean θ, empMean θ⟫ + ‖empMean θ‖ ^ 2 := fun j ↦ by
    nth_rw 1 [show θ j = (θ j - empMean θ) + empMean θ from (sub_add_cancel _ _).symm]
    exact norm_add_sq_real _ _
  have hcross : ∑ j : Fin J, 2 * ⟪θ j - empMean θ, empMean θ⟫ = 0 := by
    rw [← Finset.mul_sum, ← sum_inner, sum_sub_empMean_eq_zero hJ, inner_zero_left, mul_zero]
  rw [trace_empCov_eq]; simp_rw [hexp, Finset.sum_add_distrib, hcross, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hJ0]; ring

@[simp] theorem empMean_zero : empMean (0 : Fin J → EuclideanSpace ℝ (Fin D)) = 0 := by
  simp [empMean_eq_smul_sum]

/-- `empMean` is globally $1$-Lipschitz in the ensemble sup-norm. -/
theorem norm_empMean_sub_le (θ₁ θ₂ : Fin J → EuclideanSpace ℝ (Fin D)) :
    ‖empMean θ₁ - empMean θ₂‖ ≤ ‖θ₁ - θ₂‖ := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [empMean_eq_smul_sum]
  · rw [empMean_eq_smul_sum, empMean_eq_smul_sum, ← smul_sub, ← Finset.sum_sub_distrib,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg J))]
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
      (avg_le_of_le hJ fun j ↦ norm_le_pi_norm (θ₁ - θ₂) j)

/-- `‖empMean θ‖ ≤ ‖θ‖` for every ensemble `θ`. -/
theorem norm_empMean_le (θ : Fin J → EuclideanSpace ℝ (Fin D)) : ‖empMean θ‖ ≤ ‖θ‖ := by
  simpa using norm_empMean_sub_le θ 0

private lemma norm_sub_empMean_sub_le (θ₁ θ₂ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    ‖(θ₁ j - empMean θ₁) - (θ₂ j - empMean θ₂)‖ ≤ 2 * ‖θ₁ - θ₂‖ := by
  rw [show (θ₁ j - empMean θ₁) - (θ₂ j - empMean θ₂) =
    (θ₁ j - θ₂ j) - (empMean θ₁ - empMean θ₂) by abel]
  have hj : ‖θ₁ j - θ₂ j‖ ≤ ‖θ₁ - θ₂‖ := norm_le_pi_norm (θ₁ - θ₂) j
  linarith [norm_sub_le (θ₁ j - θ₂ j) (empMean θ₁ - empMean θ₂), hj, norm_empMean_sub_le θ₁ θ₂]

/-- Whenever `‖θ‖ ≤ R`, `matOpNorm (empCov θ) ≤ R ^ 2`. -/
theorem matOpNorm_empCov_le_sq_of_norm_le {θ : Fin J → EuclideanSpace ℝ (Fin D)} {R : ℝ}
    (hθ : ‖θ‖ ≤ R) : matOpNorm (empCov θ) ≤ R ^ 2 := by
  have htr : (empCov θ).trace ≤ R ^ 2 := by
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · rw [trace_empCov_eq]; simp [sq_nonneg R]
    · have havg := avg_norm_sq_eq_norm_empMean_sq_add_trace_empCov hJ θ
      have hsum : (1 / (J : ℝ)) * ∑ j : Fin J, ‖θ j‖ ^ 2 ≤ R ^ 2 := by
        rw [one_div]; exact avg_le_of_le hJ fun j ↦
          pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm θ j).trans hθ) 2
      linarith [sq_nonneg ‖empMean θ‖]
  exact (matOpNorm_le_matFrobNorm _).trans
    ((matFrobNorm_le_trace_of_posSemidef (posSemidef_empCov θ)).trans htr)

/-- Local Lipschitz bound `matOpNorm (empCov θ₁ - empCov θ₂) ≤ 8 * R * ‖θ₁ - θ₂‖` on balls. -/
theorem matOpNorm_empCov_sub_le_of_norm_le {θ₁ θ₂ : Fin J → EuclideanSpace ℝ (Fin D)} {R : ℝ}
    (hR : 0 ≤ R) (hθ₁ : ‖θ₁‖ ≤ R) (hθ₂ : ‖θ₂‖ ≤ R) :
    matOpNorm (empCov θ₁ - empCov θ₂) ≤ 8 * R * ‖θ₁ - θ₂‖ := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · rw [empCov_eq_smul_sum_vecMulVec, empCov_eq_smul_sum_vecMulVec]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, smul_zero, sub_self, matOpNorm_zero]
    positivity
  · rw [empCov_eq_smul_sum_vecMulVec, empCov_eq_smul_sum_vecMulVec, ← smul_sub,
      ← Finset.sum_sub_distrib, matOpNorm_smul,
      abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg J)), one_div]
    refine (mul_le_mul_of_nonneg_left (matOpNorm_sum_le _ _) (by positivity)).trans
      (avg_le_of_le hJ fun j ↦ ?_)
    set u₁ := θ₁ j - empMean θ₁; set u₂ := θ₂ j - empMean θ₂
    have hu₁ : ‖u₁‖ ≤ 2 * R := by linarith [norm_sub_le (θ₁ j) (empMean θ₁),
      (norm_le_pi_norm θ₁ j).trans hθ₁, (norm_empMean_le θ₁).trans hθ₁]
    have hu₂ : ‖u₂‖ ≤ 2 * R := by linarith [norm_sub_le (θ₂ j) (empMean θ₂),
      (norm_le_pi_norm θ₂ j).trans hθ₂, (norm_empMean_le θ₂).trans hθ₂]
    have hdu := norm_sub_empMean_sub_le θ₁ θ₂ j
    rw [show Matrix.vecMulVec u₁.ofLp u₁.ofLp - Matrix.vecMulVec u₂.ofLp u₂.ofLp =
      Matrix.vecMulVec (u₁ - u₂).ofLp u₁.ofLp + Matrix.vecMulVec u₂.ofLp (u₁ - u₂).ofLp by
        ext i k; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
          PiLp.sub_apply]; ring]
    calc matOpNorm _ ≤ (2 * ‖θ₁ - θ₂‖) * (2 * R) + (2 * R) * (2 * ‖θ₁ - θ₂‖) :=
          ((matOpNorm_add_le _ _).trans
            (add_le_add (matOpNorm_vecMulVec_le _ _) (matOpNorm_vecMulVec_le _ _))).trans
            (add_le_add (mul_le_mul hdu hu₁ (norm_nonneg _) (by positivity))
              (mul_le_mul hu₂ hdu (norm_nonneg _) (by positivity)))
      _ = 8 * R * ‖θ₁ - θ₂‖ := by ring

private lemma norm_empCov_mul_sub_le {θ₁ θ₂ : Fin J → EuclideanSpace ℝ (Fin D)} {r M L : ℝ}
    (hr : 0 ≤ r) (h1 : ‖θ₁‖ ≤ r) (h2 : ‖θ₂‖ ≤ r) {w₁ w₂ : EuclideanSpace ℝ (Fin D)}
    (hw₁ : ‖w₁‖ ≤ M) (hw : ‖w₁ - w₂‖ ≤ L * ‖θ₁ - θ₂‖) :
    ‖(empCov θ₁).toEuclideanLin w₁ - (empCov θ₂).toEuclideanLin w₂‖ ≤
      (8 * r * M + r ^ 2 * L) * ‖θ₁ - θ₂‖ := by
  calc ‖(empCov θ₁).toEuclideanLin w₁ - (empCov θ₂).toEuclideanLin w₂‖
      ≤ (8 * r * ‖θ₁ - θ₂‖) * M + r ^ 2 * (L * ‖θ₁ - θ₂‖) :=
        (norm_toEuclideanLin_sub_le' _ _ _ _).trans (add_le_add
          (mul_le_mul (matOpNorm_empCov_sub_le_of_norm_le hr h1 h2) hw₁
            (norm_nonneg _) (by positivity))
          (mul_le_mul (matOpNorm_empCov_le_sq_of_norm_le h2) hw (norm_nonneg _) (sq_nonneg r)))
    _ = (8 * r * M + r ^ 2 * L) * ‖θ₁ - θ₂‖ := by ring

private lemma norm_measureExp_logisticProb_sub_d_le (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    ‖measureExp (empMeasure θ) (logisticProb Φ) - d‖ ≤ Real.sqrt N + ‖d‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  rw [measureExp_empMeasure, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
    (avg_le_of_le hJ fun k ↦ norm_logisticProb_le Φ (θ k))

private lemma norm_measureExp_logisticProb_sub_le (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ₁ θ₂ : Fin J → EuclideanSpace ℝ (Fin D)) :
    ‖measureExp (empMeasure θ₁) (logisticProb Φ) -
      measureExp (empMeasure θ₂) (logisticProb Φ)‖ ≤ (1 / 4 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖ := by
  have hF := matFrobNorm_nonneg Φ
  rw [measureExp_empMeasure, measureExp_empMeasure, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
    (avg_le_of_le hJ fun k ↦ (norm_logisticProb_sub_le Φ (θ₁ k) (θ₂ k)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (θ₁ - θ₂) k) (by positivity)))

private lemma matOpNorm_empExp_logisticWeightMat_le (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    matOpNorm (measureExpMat (empMeasure θ) (logisticWeightMat Φ)) ≤ 1 / 4 := by
  rw [measureExpMat_empMeasure, matOpNorm_smul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (matOpNorm_sum_le _ _) (by positivity)).trans
    (avg_le_of_le hJ fun k ↦ matOpNorm_logisticWeightMat_le Φ (θ k))

private lemma matOpNorm_empExp_logisticWeightMat_sub_le (hJ : 0 < J)
    (Φ : Matrix (Fin D) (Fin N) ℝ) (θ₁ θ₂ : Fin J → EuclideanSpace ℝ (Fin D)) :
    matOpNorm (measureExpMat (empMeasure θ₁) (logisticWeightMat Φ) -
      measureExpMat (empMeasure θ₂) (logisticWeightMat Φ)) ≤
      (1 / 4 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖ := by
  have hF := matFrobNorm_nonneg Φ
  rw [measureExpMat_empMeasure, measureExpMat_empMeasure, ← smul_sub, ← Finset.sum_sub_distrib,
    matOpNorm_smul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (matOpNorm_sum_le _ _) (by positivity)).trans
    (avg_le_of_le hJ fun k ↦ (matOpNorm_logisticWeightMat_sub_le Φ (θ₁ k) (θ₂ k)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (θ₁ - θ₂) k) (by positivity)))

/-- Ensemble-level vector field for the homotopy moment-matching IPS. -/
def homotopyEnsembleRHS (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Fin J → EuclideanSpace ℝ (Fin D) :=
  fun j ↦ homotopyParticleRHS Φ d θ j

theorem homotopyEnsembleRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N)) :
    homotopyEnsembleRHS (J := J) Φ d = fun θ j ↦ homotopyParticleRHS Φ d θ j := by rfl

@[simp] theorem homotopyEnsembleRHS_apply (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    homotopyEnsembleRHS Φ d θ j = homotopyParticleRHS Φ d θ j := by rfl

/-- Ensemble-level vector field for the deterministic second-order IPS. -/
def aldiEnsembleRHS (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) : Fin J → EuclideanSpace ℝ (Fin D) :=
  fun j ↦ aldiParticleRHS Φ d m_prior P_prior θ j

theorem aldiEnsembleRHS_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ) :
    aldiEnsembleRHS (J := J) Φ d m_prior P_prior =
      fun θ j ↦ aldiParticleRHS Φ d m_prior P_prior θ j := by rfl

@[simp] theorem aldiEnsembleRHS_apply (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (θ : Fin J → EuclideanSpace ℝ (Fin D)) (j : Fin J) :
    aldiEnsembleRHS Φ d m_prior P_prior θ j = aldiParticleRHS Φ d m_prior P_prior θ j := by rfl

/-- Explicit Lipschitz constant for `homotopyEnsembleRHS Φ d` on `Metric.closedBall 0 R`. -/
def homotopyEnsembleLipConst (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (R : ℝ) : ℝ≥0 :=
  let r := max R 0
  let M_w := matOpNorm Φ * ((1 / 2 : ℝ) * matOpNorm Φ * r + 2 * (Real.sqrt N + ‖d‖))
  let L_w := matOpNorm Φ *
    ((1 / 2 : ℝ) * matOpNorm Φ * (matFrobNorm Φ * r + 1) + (1 / 2 : ℝ) * matFrobNorm Φ)
  ((1 / 2 : ℝ) * (8 * r * M_w + r ^ 2 * L_w)).toNNReal

/-- Explicit Lipschitz constant for `aldiEnsembleRHS` on `Metric.closedBall 0 R`. -/
def aldiEnsembleLipConst (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ) (R : ℝ) : ℝ≥0 :=
  let r := max R 0
  let M_p := matOpNorm P_prior⁻¹ * (2 * r + 2 * ‖m_prior‖)
  let L_p := 2 * matOpNorm P_prior⁻¹
  homotopyEnsembleLipConst Φ d R + ((1 / 2 : ℝ) * (8 * r * M_p + r ^ 2 * L_p) + 1).toNNReal

theorem homotopyEnsembleLipConst_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (R : ℝ) :
    homotopyEnsembleLipConst Φ d R =
      let r := max R 0
      let M_w := matOpNorm Φ * ((1 / 2 : ℝ) * matOpNorm Φ * r + 2 * (Real.sqrt N + ‖d‖))
      let L_w := matOpNorm Φ *
        ((1 / 2 : ℝ) * matOpNorm Φ * (matFrobNorm Φ * r + 1) + (1 / 2 : ℝ) * matFrobNorm Φ)
      ((1 / 2 : ℝ) * (8 * r * M_w + r ^ 2 * L_w)).toNNReal := (rfl)

theorem aldiEnsembleLipConst_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ) (R : ℝ) :
    aldiEnsembleLipConst Φ d m_prior P_prior R =
      let r := max R 0
      let M_p := matOpNorm P_prior⁻¹ * (2 * r + 2 * ‖m_prior‖)
      let L_p := 2 * matOpNorm P_prior⁻¹
      homotopyEnsembleLipConst Φ d R +
        ((1 / 2 : ℝ) * (8 * r * M_p + r ^ 2 * L_p) + 1).toNNReal := (rfl)

/-- `homotopyEnsembleLipConst` is monotone in the ball radius `R`. -/
theorem homotopyEnsembleLipConst_mono (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    homotopyEnsembleLipConst Φ d R₁ ≤ homotopyEnsembleLipConst Φ d R₂ := by
  have hr : max R₁ 0 ≤ max R₂ 0 := max_le_max_right 0 hR
  have hr0 : 0 ≤ max R₁ 0 := le_max_right R₁ 0
  have hΦ := matOpNorm_nonneg Φ
  have hF := matFrobNorm_nonneg Φ
  rw [homotopyEnsembleLipConst_def, homotopyEnsembleLipConst_def]
  exact Real.toNNReal_le_toNNReal (by gcongr)

/-- `aldiEnsembleLipConst` is monotone in the ball radius `R`. -/
theorem aldiEnsembleLipConst_mono (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    aldiEnsembleLipConst Φ d m_prior P_prior R₁ ≤ aldiEnsembleLipConst Φ d m_prior P_prior R₂ := by
  have hr : max R₁ 0 ≤ max R₂ 0 := max_le_max_right 0 hR
  have hr0 : 0 ≤ max R₁ 0 := le_max_right R₁ 0
  have hP := matOpNorm_nonneg P_prior⁻¹
  rw [aldiEnsembleLipConst_def, aldiEnsembleLipConst_def]
  exact add_le_add (homotopyEnsembleLipConst_mono Φ d hR)
    (Real.toNNReal_le_toNNReal (by gcongr))

/-- `homotopyEnsembleRHS Φ d` is Lipschitz on every closed ball `Metric.closedBall 0 R`. -/
theorem lipschitzOnWith_homotopyEnsembleRHS_closedBall (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (R : ℝ) :
    LipschitzOnWith (homotopyEnsembleLipConst Φ d R)
      (homotopyEnsembleRHS (J := J) Φ d) (Metric.closedBall 0 R) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro θ₁ hθ₁ θ₂ hθ₂; rw [dist_eq_norm, dist_eq_norm]
  set r := max R 0; have hr : 0 ≤ r := le_max_right R 0
  have hΦ0 := matOpNorm_nonneg Φ; have hF0 := matFrobNorm_nonneg Φ
  have h1 : ‖θ₁‖ ≤ r := (mem_closedBall_zero_iff.mp hθ₁).trans (le_max_left R 0)
  have h2 : ‖θ₂‖ ≤ r := (mem_closedBall_zero_iff.mp hθ₂).trans (le_max_left R 0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  have hJ : 0 < J := Nat.zero_lt_of_lt j.isLt
  set R₁ := measureExpMat (empMeasure θ₁) (logisticWeightMat Φ)
  set R₂ := measureExpMat (empMeasure θ₂) (logisticWeightMat Φ)
  set y₁ := measureExp (empMeasure θ₁) (logisticProb Φ)
  set y₂ := measureExp (empMeasure θ₂) (logisticProb Φ)
  set v₁ := Φᵀ.toEuclideanLin (θ₁ j - empMean θ₁); set v₂ := Φᵀ.toEuclideanLin (θ₂ j - empMean θ₂)
  set w₁ := Φ.toEuclideanLin (R₁.toEuclideanLin v₁ + (2 : ℝ) • (y₁ - d))
  set w₂ := Φ.toEuclideanLin (R₂.toEuclideanLin v₂ + (2 : ℝ) • (y₂ - d))
  have hv₁_bd : ‖v₁‖ ≤ 2 * matOpNorm Φ * r := by
    have hd1 : ‖θ₁ j - empMean θ₁‖ ≤ 2 * r := by
      linarith [norm_sub_le (θ₁ j) (empMean θ₁),
        (norm_le_pi_norm θ₁ j).trans h1, (norm_empMean_le θ₁).trans h1]
    have hle := (norm_toEuclideanLin_le Φᵀ _).trans
      (mul_le_mul_of_nonneg_left hd1 (matOpNorm_nonneg Φᵀ))
    rw [matOpNorm_transpose] at hle; linarith
  have hv_lip : ‖v₁ - v₂‖ ≤ 2 * matOpNorm Φ * ‖θ₁ - θ₂‖ := by
    have hle := (norm_toEuclideanLin_le Φᵀ ((θ₁ j - empMean θ₁) - (θ₂ j - empMean θ₂))).trans
      (mul_le_mul_of_nonneg_left (norm_sub_empMean_sub_le θ₁ θ₂ j) (matOpNorm_nonneg Φᵀ))
    rw [← map_sub] at *; rw [matOpNorm_transpose] at hle; linarith
  have hRv_bd : ‖R₁.toEuclideanLin v₁‖ ≤ (1 / 2 : ℝ) * matOpNorm Φ * r := by
    linarith [(norm_toEuclideanLin_le R₁ v₁).trans
      (mul_le_mul (matOpNorm_empExp_logisticWeightMat_le hJ Φ θ₁) hv₁_bd
        (norm_nonneg _) (by norm_num))]
  have hRv_lip : ‖R₁.toEuclideanLin v₁ - R₂.toEuclideanLin v₂‖ ≤
      ((1 / 2 : ℝ) * matOpNorm Φ * (matFrobNorm Φ * r + 1)) * ‖θ₁ - θ₂‖ := by
    calc ‖R₁.toEuclideanLin v₁ - R₂.toEuclideanLin v₂‖
        ≤ ((1 / 4 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖) * (2 * matOpNorm Φ * r) +
            (1 / 4 : ℝ) * (2 * matOpNorm Φ * ‖θ₁ - θ₂‖) :=
          (norm_toEuclideanLin_sub_le' R₁ R₂ v₁ v₂).trans (add_le_add
            (mul_le_mul (matOpNorm_empExp_logisticWeightMat_sub_le hJ Φ θ₁ θ₂) hv₁_bd
              (norm_nonneg _) (by positivity))
            (mul_le_mul (matOpNorm_empExp_logisticWeightMat_le hJ Φ θ₂) hv_lip
              (norm_nonneg _) (by norm_num)))
      _ = ((1 / 2 : ℝ) * matOpNorm Φ * (matFrobNorm Φ * r + 1)) * ‖θ₁ - θ₂‖ := by ring
  set M_w := matOpNorm Φ * ((1 / 2 : ℝ) * matOpNorm Φ * r + 2 * (Real.sqrt N + ‖d‖))
  set L_w := matOpNorm Φ *
    ((1 / 2 : ℝ) * matOpNorm Φ * (matFrobNorm Φ * r + 1) + (1 / 2 : ℝ) * matFrobNorm Φ)
  have hw₁_bd : ‖w₁‖ ≤ M_w := by
    have h2y : ‖(2 : ℝ) • (y₁ - d)‖ ≤ 2 * (Real.sqrt N + ‖d‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [norm_measureExp_logisticProb_sub_d_le hJ Φ d θ₁]
    exact (norm_toEuclideanLin_le Φ _).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hRv_bd h2y)) hΦ0)
  have hw_lip : ‖w₁ - w₂‖ ≤ L_w * ‖θ₁ - θ₂‖ := by
    have h2y : ‖(2 : ℝ) • (y₁ - y₂)‖ ≤ (1 / 2 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [norm_measureExp_logisticProb_sub_le hJ Φ θ₁ θ₂]
    rw [show w₁ - w₂ = Φ.toEuclideanLin ((R₁.toEuclideanLin v₁ - R₂.toEuclideanLin v₂) +
      (2 : ℝ) • (y₁ - y₂)) by simp only [w₁, w₂, ← map_sub, smul_sub]; congr 1; abel]
    calc ‖Φ.toEuclideanLin _‖ ≤ matOpNorm Φ *
          (((1 / 2 : ℝ) * matOpNorm Φ * (matFrobNorm Φ * r + 1)) * ‖θ₁ - θ₂‖ +
            (1 / 2 : ℝ) * matFrobNorm Φ * ‖θ₁ - θ₂‖) :=
          (norm_toEuclideanLin_le Φ _).trans
            (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hRv_lip h2y)) hΦ0)
      _ = L_w * ‖θ₁ - θ₂‖ := by dsimp only [L_w]; ring
  have hPw := norm_empCov_mul_sub_le hr h1 h2 hw₁_bd hw_lip
  rw [Pi.sub_apply, homotopyEnsembleRHS_apply, homotopyEnsembleRHS_apply,
    homotopyParticleRHS_eq hJ, homotopyParticleRHS_eq hJ, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0), neg_neg,
    show ((homotopyEnsembleLipConst Φ d R : ℝ≥0) : ℝ) = (1 / 2 : ℝ) * (8 * r * M_w + r ^ 2 * L_w)
      from Real.coe_toNNReal _ (by positivity)]
  linarith

/-- `homotopyEnsembleRHS Φ d` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_homotopyEnsembleRHS (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) :
    LocallyLipschitzOn Set.univ (homotopyEnsembleRHS (J := J) Φ d) := fun θ _ ↦
  ⟨_, Metric.closedBall 0 (‖θ‖ + 1), nhdsWithin_le_nhds (closedBall_mem_nhds_of_mem (by simp)),
    lipschitzOnWith_homotopyEnsembleRHS_closedBall Φ d (‖θ‖ + 1)⟩

/-- `aldiEnsembleRHS Φ d m_prior P_prior` is Lipschitz on every `Metric.closedBall 0 R`. -/
theorem lipschitzOnWith_aldiEnsembleRHS_closedBall (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (R : ℝ) :
    LipschitzOnWith (aldiEnsembleLipConst Φ d m_prior P_prior R)
      (aldiEnsembleRHS (J := J) Φ d m_prior P_prior) (Metric.closedBall 0 R) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro θ₁ hθ₁ θ₂ hθ₂
  have hhom : ‖homotopyEnsembleRHS Φ d θ₁ - homotopyEnsembleRHS Φ d θ₂‖ ≤
      (homotopyEnsembleLipConst Φ d R : ℝ) * ‖θ₁ - θ₂‖ := by
    simpa [dist_eq_norm] using
      (lipschitzOnWith_homotopyEnsembleRHS_closedBall Φ d R).dist_le_mul θ₁ hθ₁ θ₂ hθ₂
  rw [dist_eq_norm, dist_eq_norm]
  set r := max R 0; have hr : 0 ≤ r := le_max_right R 0
  have hP0 := matOpNorm_nonneg P_prior⁻¹
  have h1 : ‖θ₁‖ ≤ r := (mem_closedBall_zero_iff.mp hθ₁).trans (le_max_left R 0)
  have h2 : ‖θ₂‖ ≤ r := (mem_closedBall_zero_iff.mp hθ₂).trans (le_max_left R 0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  have hJ : 0 < J := Nat.zero_lt_of_lt j.isLt
  set u₁ := P_prior⁻¹.toEuclideanLin (θ₁ j + empMean θ₁ - (2 : ℝ) • m_prior)
  set u₂ := P_prior⁻¹.toEuclideanLin (θ₂ j + empMean θ₂ - (2 : ℝ) • m_prior)
  set M_p := matOpNorm P_prior⁻¹ * (2 * r + 2 * ‖m_prior‖); set L_p := 2 * matOpNorm P_prior⁻¹
  have hu₁_bd : ‖u₁‖ ≤ M_p := by
    have h2m : ‖(2 : ℝ) • m_prior‖ = 2 * ‖m_prior‖ := by simp [norm_smul]
    have hsum : ‖θ₁ j + empMean θ₁ - (2 : ℝ) • m_prior‖ ≤ 2 * r + 2 * ‖m_prior‖ := by
      linarith [norm_sub_le (θ₁ j + empMean θ₁) ((2 : ℝ) • m_prior),
        norm_add_le (θ₁ j) (empMean θ₁), (norm_le_pi_norm θ₁ j).trans h1,
        (norm_empMean_le θ₁).trans h1, h2m]
    exact (norm_toEuclideanLin_le P_prior⁻¹ _).trans (mul_le_mul_of_nonneg_left hsum hP0)
  have hu_lip : ‖u₁ - u₂‖ ≤ L_p * ‖θ₁ - θ₂‖ := by
    have hj : ‖θ₁ j - θ₂ j‖ ≤ ‖θ₁ - θ₂‖ := norm_le_pi_norm (θ₁ - θ₂) j
    have hsum : ‖(θ₁ j - θ₂ j) + (empMean θ₁ - empMean θ₂)‖ ≤ 2 * ‖θ₁ - θ₂‖ := by
      linarith [norm_add_le (θ₁ j - θ₂ j) (empMean θ₁ - empMean θ₂), hj,
        norm_empMean_sub_le θ₁ θ₂]
    rw [show u₁ - u₂ = P_prior⁻¹.toEuclideanLin ((θ₁ j - θ₂ j) + (empMean θ₁ - empMean θ₂)) by
      dsimp only [u₁, u₂]; rw [← map_sub]; congr 1; abel]
    have hle := (norm_toEuclideanLin_le P_prior⁻¹ _).trans (mul_le_mul_of_nonneg_left hsum hP0)
    dsimp only [L_p]; linarith
  have hPu := norm_empCov_mul_sub_le hr h1 h2 hu₁_bd hu_lip
  have hdev_lip : ‖(1 / 2 : ℝ) • ((θ₁ j - empMean θ₁) - (θ₂ j - empMean θ₂))‖ ≤ ‖θ₁ - θ₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_sub_empMean_sub_le θ₁ θ₂ j]
  have hsplit : (aldiEnsembleRHS Φ d m_prior P_prior θ₁ -
      aldiEnsembleRHS Φ d m_prior P_prior θ₂) j =
      (homotopyEnsembleRHS Φ d θ₁ - homotopyEnsembleRHS Φ d θ₂) j -
        (1 / 2 : ℝ) • ((empCov θ₁).toEuclideanLin u₁ - (empCov θ₂).toEuclideanLin u₂) +
        (1 / 2 : ℝ) • ((θ₁ j - empMean θ₁) - (θ₂ j - empMean θ₂)) := by
    simp only [Pi.sub_apply, aldiEnsembleRHS_apply, homotopyEnsembleRHS_apply,
      aldiParticleRHS_eq hJ, homotopyParticleRHS_eq hJ, map_add, smul_add, smul_sub, neg_smul]; abel
  have hK : ((aldiEnsembleLipConst Φ d m_prior P_prior R : ℝ≥0) : ℝ) =
      (homotopyEnsembleLipConst Φ d R : ℝ) + ((1 / 2 : ℝ) * (8 * r * M_p + r ^ 2 * L_p) + 1) := by
    simp only [aldiEnsembleLipConst, NNReal.coe_add]
    exact congrArg _ (Real.coe_toNNReal _ (by positivity))
  have hsm_n : ‖(1 / 2 : ℝ) • ((empCov θ₁).toEuclideanLin u₁ - (empCov θ₂).toEuclideanLin u₂)‖ =
      (1 / 2 : ℝ) * ‖(empCov θ₁).toEuclideanLin u₁ - (empCov θ₂).toEuclideanLin u₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hsplit, hK]
  linarith [norm_add_le ((homotopyEnsembleRHS Φ d θ₁ - homotopyEnsembleRHS Φ d θ₂) j -
      (1 / 2 : ℝ) • ((empCov θ₁).toEuclideanLin u₁ - (empCov θ₂).toEuclideanLin u₂))
    ((1 / 2 : ℝ) • ((θ₁ j - empMean θ₁) - (θ₂ j - empMean θ₂))),
    norm_sub_le ((homotopyEnsembleRHS Φ d θ₁ - homotopyEnsembleRHS Φ d θ₂) j)
      ((1 / 2 : ℝ) • ((empCov θ₁).toEuclideanLin u₁ - (empCov θ₂).toEuclideanLin u₂)),
    hsm_n, (norm_le_pi_norm _ j).trans hhom, hPu, hdev_lip]

/-- `aldiEnsembleRHS Φ d m_prior P_prior` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_aldiEnsembleRHS (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) :
    LocallyLipschitzOn Set.univ (aldiEnsembleRHS (J := J) Φ d m_prior P_prior) := fun θ _ ↦
  ⟨_, Metric.closedBall 0 (‖θ‖ + 1), nhdsWithin_le_nhds (closedBall_mem_nhds_of_mem (by simp)),
    lipschitzOnWith_aldiEnsembleRHS_closedBall Φ d m_prior P_prior (‖θ‖ + 1)⟩

end LocalLipschitz

/-! ### 2. Deterministic Grönwall and Lyapunov Bounds Along Trajectories -/

section LyapunovHelpers

variable {D N J : ℕ}

private lemma continuous_finset_sum' {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (I : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ I, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_empMean : Continuous (empMean (D := D) (J := J)) := by
  rw [funext empMean_eq_smul_sum]
  exact (continuous_const (y := (J : ℝ)⁻¹)).smul (continuous_finset_sum' Finset.univ
    (f := fun (j : Fin J) (θ : Fin J → EuclideanSpace ℝ (Fin D)) ↦ θ j)
    fun j _ ↦ continuous_apply j)

private lemma continuous_empCov_apply (i k : Fin D) :
    Continuous (fun θ : Fin J → EuclideanSpace ℝ (Fin D) ↦ empCov θ i k) := by
  rw [show (fun θ : Fin J → EuclideanSpace ℝ (Fin D) ↦ empCov θ i k) = fun θ ↦ (1 / (J : ℝ)) *
    ∑ j : Fin J, (EuclideanSpace.proj (𝕜 := ℝ) i (θ j - empMean θ)) *
      (EuclideanSpace.proj (𝕜 := ℝ) k (θ j - empMean θ)) by
        ext θ; simp [empCov_eq_smul_sum_vecMulVec, Matrix.sum_apply, Matrix.vecMulVec_apply]]
  refine continuous_const.mul (continuous_finset_sum' Finset.univ fun j _ ↦ ?_)
  have hsub := (continuous_apply j).sub (continuous_empMean (D := D) (J := J))
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hsub).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hsub)

private lemma hasDerivWithinAt_finset_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset ι) {f : ι → ℝ → E} {f' : ι → E} {S : Set ℝ} {t₀ : ℝ}
    (hf : ∀ i ∈ I, HasDerivWithinAt (f i) (f' i) S t₀) :
    HasDerivWithinAt (fun t ↦ ∑ i ∈ I, f i t) (∑ i ∈ I, f' i) S t₀ :=
  (HasDerivWithinAt.sum fun i hi ↦ hf i hi).congr
    (fun t _ ↦ (Finset.sum_apply t I f).symm) (Finset.sum_apply t₀ I f).symm

private lemma hasDerivAt_matrix_apply {m n : Type*} {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ}
    {s : ℝ} (hA : HasDerivAt A A' s) (i : m) (k : n) :
    HasDerivAt (fun t ↦ A t i k) (A' i k) s := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (A (s + t) - A s)) (nhdsWithin 0 {0}ᶜ)
      (nhds ((ContinuousLinearMap.toSpanSingleton ℝ A') 1)) :=
    (hA.hasFDerivAt.hasFDerivWithinAt (s := Set.univ)).lim
      (Filter.tendsto_id.mono_left nhdsWithin_le_nhds)
      (Filter.Eventually.of_forall fun _ ↦ trivial)
      (tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with t ht; exact (inv_mul_cancel₀ ht).symm)
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hlim
  exact hasDerivAt_iff_tendsto_slope_zero.mpr <|
    ((continuous_id.matrix_elem i k).tendsto A').comp hlim

private lemma hasDerivWithinAt_empMean_empCov_of_ode
    {θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)} {v : Fin J → EuclideanSpace ℝ (Fin D)}
    {m_rhs : EuclideanSpace ℝ (Fin D)} {P_rhs : Matrix (Fin D) (Fin D) ℝ} {S : Set ℝ} {s : ℝ}
    (hθ : ∀ j : Fin J, HasDerivWithinAt (fun t ↦ θ t j) (v j) S s)
    (hode : ∀ g : ℝ → Fin J → EuclideanSpace ℝ (Fin D), g s = θ s →
      (∀ j : Fin J, HasDerivAt (fun t ↦ g t j) (v j) s) →
      HasDerivAt (fun t ↦ empMean (g t)) m_rhs s ∧ HasDerivAt (fun t ↦ empCov (g t)) P_rhs s) :
    HasDerivWithinAt (fun t ↦ empMean (θ t)) m_rhs S s ∧
      ∀ i k : Fin D, HasDerivWithinAt (fun t ↦ empCov (θ t) i k) (P_rhs i k) S s := by
  let m' := ((J : ℝ)⁻¹) • ∑ j : Fin J, v j
  have hm_aux : ∀ {w : ℝ → Fin J → EuclideanSpace ℝ (Fin D)} {T : Set ℝ},
      (∀ j : Fin J, HasDerivWithinAt (fun t ↦ w t j) (v j) T s) →
      HasDerivWithinAt (fun t ↦ empMean (w t)) m' T s := fun {w _} hw ↦
    ((hasDerivWithinAt_finset_sum' Finset.univ fun j _ ↦ hw j).const_smul ((J : ℝ)⁻¹)).congr
      (fun t _ ↦ empMean_eq_smul_sum (w t)) (empMean_eq_smul_sum (w s))
  have hP_aux : ∀ {w : ℝ → Fin J → EuclideanSpace ℝ (Fin D)} {T : Set ℝ}, w s = θ s →
      (∀ j : Fin J, HasDerivWithinAt (fun t ↦ w t j) (v j) T s) → ∀ i k : Fin D,
      HasDerivWithinAt (fun t ↦ empCov (w t) i k) ((1 / (J : ℝ)) * ∑ j : Fin J,
        ((v j - m') i * (θ s j - empMean (θ s)) k +
          (θ s j - empMean (θ s)) i * (v j - m') k)) T s := fun {w T} hws hw i k ↦ by
    have hcoord : ∀ (j : Fin J) (r : Fin D),
        HasDerivWithinAt (fun t ↦ (w t j - empMean (w t)) r) ((v j - m') r) T s := fun j r ↦
      (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp_hasDerivWithinAt s ((hw j).sub (hm_aux hw))
    have hsum := (hasDerivWithinAt_finset_sum' Finset.univ fun j _ ↦
      (hcoord j i).mul (hcoord j k)).const_mul (1 / (J : ℝ))
    rw [hws] at hsum
    exact hsum.congr (fun t _ ↦ by
      simp [empCov_eq_smul_sum_vecMulVec, Matrix.sum_apply, Matrix.vecMulVec_apply])
      (by simp [empCov_eq_smul_sum_vecMulVec, Matrix.sum_apply, Matrix.vecMulVec_apply])
  let g : ℝ → Fin J → EuclideanSpace ℝ (Fin D) := fun t j ↦ θ s j + (t - s) • v j
  have hgs : g s = θ s := by ext j r; simp [g]
  have hg : ∀ j : Fin J, HasDerivAt (fun t ↦ g t j) (v j) s := fun j ↦ by
    simpa [g] using (((hasDerivAt_id s).sub_const s).smul_const (v j)).const_add (θ s j)
  obtain ⟨hmg, hPg⟩ := hode g hgs hg
  exact ⟨(hm_aux hθ).congr_deriv
      ((hasDerivWithinAt_univ.mp (hm_aux fun j ↦ (hg j).hasDerivWithinAt)).unique hmg),
    fun i k ↦ (hP_aux rfl hθ i k).congr_deriv
      ((hasDerivWithinAt_univ.mp (hP_aux hgs (fun j ↦ (hg j).hasDerivWithinAt) i k)).unique
        (hasDerivAt_matrix_apply hPg i k))⟩

private lemma hasDerivWithinAt_homotopy_mean_cov (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) {θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)} {S : Set ℝ} {s : ℝ}
    (hθ : ∀ j : Fin J, HasDerivWithinAt (fun t ↦ θ t j) (homotopyParticleRHS Φ d (θ s) j) S s) :
    HasDerivWithinAt (fun t ↦ empMean (θ t)) (homotopyMeanRHS Φ d (θ s)) S s ∧ ∀ i k : Fin D,
      HasDerivWithinAt (fun t ↦ empCov (θ t) i k) (homotopyCovRHS Φ (θ s) i k) S s :=
  hasDerivWithinAt_empMean_empCov_of_ode hθ fun g hgs hg ↦ by
    have hg' : ∀ j, HasDerivAt (fun t ↦ g t j) (homotopyParticleRHS Φ d (g s) j) s := hgs ▸ hg
    have hm := ((homotopyParticleODE_iff_mean_dev hJ Φ d g s).1 hg').1
    have hP := hasDerivAt_empCov_of_homotopyParticleODE hJ Φ d g s hg'
    rw [hgs] at hm hP; exact ⟨hm, hP⟩

private lemma posSemidef_fisherMat (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    (Φ * measureExpMat (empMeasure θ) (logisticWeightMat Φ) * Φᵀ).PosSemidef := by
  simpa [Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_measureExpMat_logisticWeightMat Φ (empMeasure θ)).mul_mul_conjTranspose_same Φ

private lemma posSemidef_empCov_conj (θ : Fin J → EuclideanSpace ℝ (Fin D))
    {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.PosSemidef) :
    (empCov θ * A * empCov θ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_empCov θ).eq, Matrix.mul_assoc]
    using hA.conjTranspose_mul_mul_same (empCov θ)

private lemma inner_toEuclideanLin_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪A.toEuclideanLin x, y⟫ = ⟪x, A.toEuclideanLin y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hA.apply i k]; ring

private lemma inner_toEuclideanLin_posSemidef_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪x, A.toEuclideanLin x⟫ := by
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct,
    mul_comm] using hA.dotProduct_mulVec_nonneg x.ofLp

/-- Coercivity `‖w‖^2 ≤ matOpNorm P_prior * ⟪P_prior⁻¹ w, w⟫` for positive-definite `P_prior`. -/
theorem norm_sq_le_matOpNorm_mul_inner_inv {P_prior : Matrix (Fin D) (Fin D) ℝ}
    (hPprior : P_prior.PosDef) (w : EuclideanSpace ℝ (Fin D)) :
    ‖w‖ ^ 2 ≤ matOpNorm P_prior * ⟪P_prior⁻¹.toEuclideanLin w, w⟫ := by
  let S := CFC.sqrt P_prior
  have hS_symm : S.IsSymm := by
    change Sᵀ = S; rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg P_prior)).isHermitian.eq
  have hSS : S * S = P_prior := CFC.sqrt_mul_sqrt_self P_prior hPprior.posSemidef.nonneg
  have hSunit : IsUnit S.det := isUnit_of_mul_isUnit_left (y := S.det) <| by
    rw [← Matrix.det_mul, hSS]; exact (Matrix.isUnit_iff_isUnit_det _).mp hPprior.isUnit
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSunit
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSunit
  have hSinv_symm : S⁻¹.IsSymm := by
    change (S⁻¹)ᵀ = S⁻¹; rw [Matrix.transpose_nonsing_inv, hS_symm.eq]
  have hPinv_eq : P_prior⁻¹ = S⁻¹ * S⁻¹ := Matrix.inv_eq_left_inv <| by
    rw [← hSS, Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹ S S, hSinvS, Matrix.one_mul, hSinvS]
  let x : EuclideanSpace ℝ (Fin D) := S⁻¹.toEuclideanLin w
  have hSx : S.toEuclideanLin x = w := by
    rw [← show (S * S⁻¹).toEuclideanLin w = S.toEuclideanLin x by
      ext i; simp [x, Matrix.toLpLin_apply, Matrix.mulVec_mulVec],
      hSSinv, Matrix.toLpLin_one, LinearMap.id_apply]
  have hinner_eq : ⟪P_prior⁻¹.toEuclideanLin w, w⟫ = ‖x‖ ^ 2 := by
    rw [show P_prior⁻¹.toEuclideanLin w = S⁻¹.toEuclideanLin x by
      rw [hPinv_eq]; ext i; simp [x, Matrix.toLpLin_apply, Matrix.mulVec_mulVec],
      inner_toEuclideanLin_symm hSinv_symm, real_inner_self_eq_norm_sq]
  calc ‖w‖ ^ 2 = ⟪P_prior.toEuclideanLin x, x⟫ := by
        rw [← hSx, ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_symm hS_symm,
          real_inner_comm]
        congr 1; rw [← hSS]; ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    _ ≤ (matOpNorm P_prior * ‖x‖) * ‖x‖ := (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le P_prior x) (norm_nonneg x))
    _ = matOpNorm P_prior * ⟪P_prior⁻¹.toEuclideanLin w, w⟫ := by rw [hinner_eq]; ring

/-- Along solutions of the homotopy IPS (`0 < J`), `(empCov (θ s)).trace` is nonincreasing. -/
theorem trace_empCov_le_of_homotopy (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) {θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)} {T : ℝ}
    (hcont : ContinuousOn θ (Set.Icc 0 T)) (hderiv : ∀ s ∈ Set.Ico 0 T, ∀ j : Fin J,
      HasDerivWithinAt (fun t ↦ θ t j) (homotopyParticleRHS Φ d (θ s) j) (Set.Ici s) s) :
    ∀ s ∈ Set.Icc 0 T, (empCov (θ s)).trace ≤ (empCov (θ 0)).trace := fun s hs ↦ by
  have hV_cont : ContinuousOn (fun t ↦ (empCov (θ t)).trace) (Set.Icc 0 T) :=
    (continuous_finset_sum' Finset.univ fun i _ ↦ continuous_empCov_apply i i).comp_continuousOn
      hcont
  have hV_deriv : ∀ r ∈ Set.Ico 0 T, HasDerivWithinAt (fun t ↦ (empCov (θ t)).trace)
      ((homotopyCovRHS Φ (θ r)).trace) (Set.Ici r) r := fun r hr ↦
    hasDerivWithinAt_finset_sum' Finset.univ fun i _ ↦
      (hasDerivWithinAt_homotopy_mean_cov hJ Φ d (hderiv r hr)).2 i i
  have hV_le : ∀ r ∈ Set.Ico 0 T,
      (homotopyCovRHS Φ (θ r)).trace ≤ -(0 : ℝ) * (empCov (θ r)).trace := fun r _ ↦ by
    rw [homotopyCovRHS_def, Matrix.trace_neg, neg_zero, zero_mul, neg_nonpos]
    simpa [Matrix.mul_assoc] using
      (posSemidef_empCov_conj (θ r) (posSemidef_fisherMat Φ (θ r))).trace_nonneg
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv hV_le hs

/-- Explicit $J$-independent deterministic growth constant for the ensemble second moment. -/
def aldiAprioriConst (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ) (T : ℝ) : ℝ :=
  matOpNorm P_prior * matOpNorm P_prior⁻¹ +
    Real.exp (max T 0) * (1 + (1 / 2 : ℝ) * max T 0 * matOpNorm P_prior *
      (matOpNorm Φ * (Real.sqrt N + ‖d‖) + matOpNorm P_prior⁻¹ * ‖m_prior‖) ^ 2)

theorem aldiAprioriConst_def (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ) (T : ℝ) :
    aldiAprioriConst Φ d m_prior P_prior T = matOpNorm P_prior * matOpNorm P_prior⁻¹ +
      Real.exp (max T 0) * (1 + (1 / 2 : ℝ) * max T 0 * matOpNorm P_prior *
        (matOpNorm Φ * (Real.sqrt N + ‖d‖) + matOpNorm P_prior⁻¹ * ‖m_prior‖) ^ 2) := by rfl

/-- `aldiAprioriConst` is strictly positive for all parameters and horizons `T`. -/
theorem aldiAprioriConst_pos (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ) (T : ℝ) :
    0 < aldiAprioriConst Φ d m_prior P_prior T := by
  have hP := matOpNorm_nonneg P_prior; have hPi := matOpNorm_nonneg P_prior⁻¹
  rw [aldiAprioriConst_def]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hP hPi) (mul_pos (Real.exp_pos _) (by positivity))

/-- `aldiAprioriConst` is monotone in the horizon `T`. -/
theorem aldiAprioriConst_mono (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    aldiAprioriConst Φ d m_prior P_prior T₁ ≤ aldiAprioriConst Φ d m_prior P_prior T₂ := by
  have hP := matOpNorm_nonneg P_prior; have hm : max T₁ 0 ≤ max T₂ 0 := max_le_max_right 0 hT
  have hm1 : 0 ≤ max T₁ 0 := le_max_right T₁ 0
  set S := (matOpNorm Φ * (Real.sqrt N + ‖d‖) + matOpNorm P_prior⁻¹ * ‖m_prior‖) ^ 2
  have hsub : 1 + (1 / 2 : ℝ) * max T₁ 0 * matOpNorm P_prior * S ≤
      1 + (1 / 2 : ℝ) * max T₂ 0 * matOpNorm P_prior * S := by
    gcongr
  have hmul : Real.exp (max T₁ 0) * (1 + (1 / 2 : ℝ) * max T₁ 0 * matOpNorm P_prior * S) ≤
      Real.exp (max T₂ 0) * (1 + (1 / 2 : ℝ) * max T₂ 0 * matOpNorm P_prior * S) :=
    mul_le_mul (Real.exp_le_exp.mpr hm) hsub (by positivity) (Real.exp_pos _).le
  rw [aldiAprioriConst_def, aldiAprioriConst_def]; linarith

private lemma norm_le_of_avg_norm_sq_le (hJ : 0 < J) {θ θ₀ : Fin J → EuclideanSpace ℝ (Fin D)}
    {C : ℝ} (hC : 0 ≤ C) (havg : (1 / (J : ℝ)) * ∑ j : Fin J, ‖θ j‖ ^ 2 ≤
      C * ((1 / (J : ℝ)) * ∑ j : Fin J, ‖θ₀ j‖ ^ 2)) :
    ‖θ‖ ≤ Real.sqrt ((J : ℝ) * C) * ‖θ₀‖ := by
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  have hsum0 : (1 / (J : ℝ)) * ∑ k : Fin J, ‖θ₀ k‖ ^ 2 ≤ ‖θ₀‖ ^ 2 := by
    rw [one_div]
    exact avg_le_of_le hJ fun k ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm θ₀ k) 2
  have hmulJ : ∑ k : Fin J, ‖θ k‖ ^ 2 ≤ (J : ℝ) * (C * ‖θ₀‖ ^ 2) := by
    simpa [one_div, mul_inv_cancel_left₀ hJ_pos.ne'] using
      mul_le_mul_of_nonneg_left (havg.trans (mul_le_mul_of_nonneg_left hsum0 hC)) hJ_pos.le
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hJ_pos.le hC)]
  linarith [(Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖θ k‖) (Finset.mem_univ j)).trans hmulJ]

end LyapunovHelpers

section AldiLyapunov

variable {D N J : ℕ} (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D)) {P_prior : Matrix (Fin D) (Fin D) ℝ}
  (hPprior : P_prior.PosDef)
include hJ hPprior

private lemma hasDerivWithinAt_aldi_mean_cov {θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)}
    {S : Set ℝ} {s : ℝ} (hθ : ∀ j : Fin J,
      HasDerivWithinAt (fun t ↦ θ t j) (aldiParticleRHS Φ d m_prior P_prior (θ s) j) S s) :
    HasDerivWithinAt (fun t ↦ empMean (θ t)) (aldiMeanRHS Φ d m_prior P_prior (θ s)) S s ∧
      ∀ i k : Fin D,
        HasDerivWithinAt (fun t ↦ empCov (θ t) i k) (aldiCovRHS Φ P_prior (θ s) i k) S s := by
  have hPsymm : P_prior.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPprior.isHermitian.eq
  exact hasDerivWithinAt_empMean_empCov_of_ode hθ fun g hgs hg ↦ by
    have hg' : ∀ j, HasDerivAt (fun t ↦ g t j)
        (aldiParticleRHS Φ d m_prior P_prior (g s) j) s := hgs ▸ hg
    have hm := ((aldiParticleODE_iff_mean_dev hJ Φ d m_prior P_prior g s).1 hg').1
    have hP := hasDerivAt_empCov_of_aldiParticleODE hJ Φ d m_prior hPsymm g s hg'
    rw [hgs] at hm hP; exact ⟨hm, hP⟩

/-- Empirical covariance trace Grönwall bound along the deterministic second-order IPS. -/
theorem trace_empCov_le_exp_mul {θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)} {T : ℝ}
    (hcont : ContinuousOn θ (Set.Icc 0 T)) (hderiv : ∀ s ∈ Set.Ico 0 T, ∀ j : Fin J,
      HasDerivWithinAt (fun t ↦ θ t j)
        (aldiParticleRHS Φ d m_prior P_prior (θ s) j) (Set.Ici s) s) :
    ∀ s ∈ Set.Icc 0 T, (empCov (θ s)).trace ≤ Real.exp s * (empCov (θ 0)).trace := fun s hs ↦ by
  have hV_cont : ContinuousOn (fun t ↦ (empCov (θ t)).trace) (Set.Icc 0 T) :=
    (continuous_finset_sum' Finset.univ fun i _ ↦ continuous_empCov_apply i i).comp_continuousOn
      hcont
  have hV_deriv : ∀ r ∈ Set.Ico 0 T, HasDerivWithinAt (fun t ↦ (empCov (θ t)).trace)
      ((aldiCovRHS Φ P_prior (θ r)).trace) (Set.Ici r) r := fun r hr ↦
    hasDerivWithinAt_finset_sum' Finset.univ fun i _ ↦
      (hasDerivWithinAt_aldi_mean_cov hJ Φ d m_prior hPprior (hderiv r hr)).2 i i
  have hV_le : ∀ r ∈ Set.Ico 0 T,
      (aldiCovRHS Φ P_prior (θ r)).trace ≤ -(-1 : ℝ) * (empCov (θ r)).trace := fun r _ ↦ by
    rw [aldiCovRHS_def, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg]
    have h1 : 0 ≤ (empCov (θ r) * Φ * measureExpMat (empMeasure (θ r)) (logisticWeightMat Φ) *
        Φᵀ * empCov (θ r)).trace := by
      simpa [Matrix.mul_assoc] using
        (posSemidef_empCov_conj (θ r) (posSemidef_fisherMat Φ (θ r))).trace_nonneg
    linarith [(posSemidef_empCov_conj (θ r) hPprior.inv.posSemidef).trace_nonneg]
  simpa [mul_comm] using
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv hV_le hs

/-- Empirical covariance Frobenius-norm Grönwall bound along the deterministic second-order IPS. -/
theorem matFrobNorm_empCov_le_exp_mul {θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)} {T : ℝ}
    (hcont : ContinuousOn θ (Set.Icc 0 T)) (hderiv : ∀ s ∈ Set.Ico 0 T, ∀ j : Fin J,
      HasDerivWithinAt (fun t ↦ θ t j)
        (aldiParticleRHS Φ d m_prior P_prior (θ s) j) (Set.Ici s) s) :
    ∀ s ∈ Set.Icc 0 T, matFrobNorm (empCov (θ s)) ≤ Real.exp s * matFrobNorm (empCov (θ 0)) := by
  intro s hs
  let W : ℝ → ℝ := fun t ↦ matFrobNorm (empCov (θ t)) ^ 2
  let W' : ℝ → ℝ := fun r ↦ 2 * (empCov (θ r) * aldiCovRHS Φ P_prior (θ r)).trace
  have hW_cont : ContinuousOn W (Set.Icc 0 T) := by
    rw [show W = fun t ↦ ∑ i : Fin D, ∑ k : Fin D, (empCov (θ t) i k) ^ 2 from
      funext fun t ↦ matFrobNorm_sq_eq_sum (empCov (θ t))]
    exact (continuous_finset_sum' Finset.univ fun i _ ↦
      continuous_finset_sum' Finset.univ fun k _ ↦
        (continuous_empCov_apply i k).pow 2).comp_continuousOn hcont
  have hW_deriv : ∀ r ∈ Set.Ico 0 T, HasDerivWithinAt W (W' r) (Set.Ici r) r := fun r hr ↦ by
    have hP := (hasDerivWithinAt_aldi_mean_cov hJ Φ d m_prior hPprior (hderiv r hr)).2
    have hd : HasDerivWithinAt (fun t ↦ ∑ i : Fin D, ∑ k : Fin D, (empCov (θ t) i k) ^ 2)
        (∑ i : Fin D, ∑ k : Fin D, 2 * (empCov (θ r) i k * aldiCovRHS Φ P_prior (θ r) i k))
        (Set.Ici r) r :=
      hasDerivWithinAt_finset_sum' Finset.univ fun i _ ↦
        hasDerivWithinAt_finset_sum' Finset.univ (f := fun k t ↦ (empCov (θ t) i k) ^ 2)
          fun k _ ↦ ((hP i k).pow 2).congr_deriv (by ring :
            2 * empCov (θ r) i k ^ (2 - 1) * aldiCovRHS Φ P_prior (θ r) i k =
              2 * (empCov (θ r) i k * aldiCovRHS Φ P_prior (θ r) i k))
    refine (hd.congr (fun t _ ↦ matFrobNorm_sq_eq_sum (empCov (θ t)))
      (matFrobNorm_sq_eq_sum (empCov (θ r)))).congr_deriv ?_
    simp only [W', ← Finset.mul_sum]; congr 1
    calc ∑ i : Fin D, ∑ k : Fin D, empCov (θ r) i k * aldiCovRHS Φ P_prior (θ r) i k
        = ∑ k : Fin D, ∑ i : Fin D, empCov (θ r) k i * aldiCovRHS Φ P_prior (θ r) i k := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun i _ ↦ by rw [← (isSymm_empCov (θ r)).apply i k]
      _ = ∑ k : Fin D, (empCov (θ r) * aldiCovRHS Φ P_prior (θ r)) k k :=
          Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mul_apply]
      _ = (empCov (θ r) * aldiCovRHS Φ P_prior (θ r)).trace := rfl
  have hW_le : ∀ r ∈ Set.Ico 0 T, W' r ≤ -(-2 : ℝ) * W r := fun r _ ↦ by
    let P := empCov (θ r); have hPs : Pᵀ = P := (isSymm_empCov (θ r)).eq
    have hP3 : (P * P * P).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hPs, Matrix.mul_assoc] using
        (posSemidef_empCov (θ r)).conjTranspose_mul_mul_same P
    have htrB : ∀ {B : Matrix (Fin D) (Fin D) ℝ}, B.PosSemidef → 0 ≤ (P * P * B * P).trace :=
      fun {B} hB ↦ by
        rw [Matrix.trace_mul_comm (P * P * B) P,
          show P * (P * P * B) = (P * P * P) * B by simp [Matrix.mul_assoc]]
        exact trace_mul_nonneg_of_posSemidef hP3 hB
    have htr1 := htrB (posSemidef_fisherMat Φ (θ r))
    have htr2 := htrB hPprior.inv.posSemidef
    have hexp : empCov (θ r) * aldiCovRHS Φ P_prior (θ r) =
        -(P * P * (Φ * measureExpMat (empMeasure (θ r)) (logisticWeightMat Φ) * Φᵀ) * P) -
          (P * P * P_prior⁻¹ * P) + P * P := by
      rw [aldiCovRHS_def]; dsimp only [P]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_assoc]
    have htr_sq : (P * P).trace = W r := by dsimp only [W, P]; rw [matFrobNorm_sq_eq_trace, hPs]
    dsimp only [W']; rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, htr_sq]
    linarith
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hW_deriv hW_le hs
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos s).le (matFrobNorm_nonneg _))
  calc matFrobNorm (empCov (θ s)) ^ 2
      ≤ matFrobNorm (empCov (θ 0)) ^ 2 * Real.exp (2 * s) := by simpa using hgr
    _ = (Real.exp s * matFrobNorm (empCov (θ 0))) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

private lemma norm_empMean_sub_sq_le_of_aldi_aux (c : EuclideanSpace ℝ (Fin D))
    {θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)} {T : ℝ} (hcont : ContinuousOn θ (Set.Icc 0 T))
    (hderiv : ∀ s ∈ Set.Ico 0 T, ∀ j : Fin J,
      HasDerivWithinAt (fun t ↦ θ t j)
        (aldiParticleRHS Φ d m_prior P_prior (θ s) j) (Set.Ici s) s) :
    ∀ s ∈ Set.Icc 0 T, ‖empMean (θ s) - c‖ ^ 2 ≤
      matOpNorm P_prior * matOpNorm P_prior⁻¹ * ‖empMean (θ 0) - c‖ ^ 2 +
        (1 / 2 : ℝ) * matOpNorm P_prior * T *
          (matOpNorm Φ * (Real.sqrt N + ‖d‖) + matOpNorm P_prior⁻¹ * ‖c - m_prior‖) ^ 2 *
          Real.exp T * (empCov (θ 0)).trace := by
  intro s hs
  let A : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    P_prior⁻¹.toEuclideanLin.toContinuousLinearMap
  have hPinv_symm : P_prior⁻¹.IsSymm := by
    have hPs : P_prior.IsSymm := by
      simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hPprior.isHermitian.eq
    change (P_prior⁻¹)ᵀ = P_prior⁻¹; rw [Matrix.transpose_nonsing_inv, hPs.eq]
  let M_g : ℝ := matOpNorm Φ * (Real.sqrt N + ‖d‖) + matOpNorm P_prior⁻¹ * ‖c - m_prior‖
  let C₀ : ℝ := (1 / 4 : ℝ) * M_g ^ 2 * Real.exp T * (empCov (θ 0)).trace
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (Real.exp_pos T).le) (posSemidef_empCov (θ 0)).trace_nonneg
  let V : ℝ → ℝ := fun t ↦ ODE.operatorEnergy A (empMean (θ t) - c)
  let V' : ℝ → ℝ := fun r ↦ ⟪A (empMean (θ r) - c), aldiMeanRHS Φ d m_prior P_prior (θ r)⟫
  have hV_cont : ContinuousOn (fun t ↦ V t - C₀ * t) (Set.Icc 0 T) := by
    have hw := (continuous_empMean.comp_continuousOn hcont).sub (continuousOn_const (c := c))
    exact (continuousOn_const.mul ((A.continuous.comp_continuousOn hw).inner hw)).sub
      (continuousOn_const.mul continuousOn_id)
  have hV_deriv : ∀ r ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun t ↦ V t - C₀ * t) (V' r - C₀) (Set.Ici r) r := fun r hr ↦ by
    have hm := ((hasDerivWithinAt_aldi_mean_cov hJ Φ d m_prior hPprior
      (hderiv r hr)).1).sub_const c
    have hdC : HasDerivWithinAt (fun t ↦ C₀ * t) C₀ (Set.Ici r) r := by
      simpa using ((hasDerivAt_id r).const_mul C₀).hasDerivWithinAt
    exact (ODE.hasDerivWithinAt_operatorEnergy (inner_toEuclideanLin_symm hPinv_symm) hm).sub hdC
  have hV_le : ∀ r ∈ Set.Ico 0 T, V' r - C₀ ≤ -(0 : ℝ) * (V r - C₀ * r) := fun r hr ↦ by
    let u := P_prior⁻¹.toEuclideanLin (empMean (θ r) - c)
    let g := Φ.toEuclideanLin (measureExp (empMeasure (θ r)) (logisticProb Φ) - d) +
      P_prior⁻¹.toEuclideanLin (c - m_prior)
    let P := empCov (θ r)
    have hV'eq : V' r = -⟪u, P.toEuclideanLin u⟫ - ⟪u, P.toEuclideanLin g⟫ := by
      change ⟪u, aldiMeanRHS Φ d m_prior P_prior (θ r)⟫ = _
      have hrhs : aldiMeanRHS Φ d m_prior P_prior (θ r) = -P.toEuclideanLin (g + u) := by
        rw [aldiMeanRHS_def]; congr 2; dsimp only [g, u]; rw [add_assoc, ← map_add]; congr 2; abel
      rw [hrhs, inner_neg_right, map_add, inner_add_right]; ring
    have hquad : 0 ≤ ⟪u, P.toEuclideanLin u⟫ + ⟪u, P.toEuclideanLin g⟫ +
        (1 / 4 : ℝ) * ⟪g, P.toEuclideanLin g⟫ := by
      have h0 := inner_toEuclideanLin_posSemidef_nonneg (posSemidef_empCov (θ r))
        (u + (1 / 2 : ℝ) • g)
      have hgu : ⟪g, (empCov (θ r)).toEuclideanLin u⟫ = ⟪u, (empCov (θ r)).toEuclideanLin g⟫ := by
        rw [real_inner_comm, inner_toEuclideanLin_symm (isSymm_empCov (θ r)) u g]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial] at h0; dsimp only [P]; linarith
    have hg_norm : ‖g‖ ≤ M_g := by
      have hy := mul_le_mul_of_nonneg_left (norm_measureExp_logisticProb_sub_d_le hJ Φ d (θ r))
        (matOpNorm_nonneg Φ)
      have hga := norm_add_le
        (Φ.toEuclideanLin (measureExp (empMeasure (θ r)) (logisticProb Φ) - d))
        (P_prior⁻¹.toEuclideanLin (c - m_prior))
      dsimp only [g, M_g]
      linarith [hga, norm_toEuclideanLin_le P_prior⁻¹ (c - m_prior), hy,
        norm_toEuclideanLin_le Φ (measureExp (empMeasure (θ r)) (logisticProb Φ) - d)]
    have hgPg : ⟪g, P.toEuclideanLin g⟫ ≤ M_g ^ 2 * P.trace :=
      ((real_inner_le_norm g (P.toEuclideanLin g)).trans
        (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le P g) (norm_nonneg g))).trans <| by
        rw [show ‖g‖ * (matOpNorm P * ‖g‖) = ‖g‖ ^ 2 * matOpNorm P by ring]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg g) hg_norm 2)
          ((matOpNorm_le_matFrobNorm P).trans
            (matFrobNorm_le_trace_of_posSemidef (posSemidef_empCov (θ r))))
          (matOpNorm_nonneg P) (sq_nonneg M_g)
    have htr_exp := mul_le_mul_of_nonneg_left
      ((trace_empCov_le_exp_mul hJ Φ d m_prior hPprior hcont hderiv r
        (Ico_subset_Icc_self hr)).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr.2.le)
          (posSemidef_empCov (θ 0)).trace_nonneg)) (sq_nonneg M_g)
    dsimp only [C₀, P] at *; linarith
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv hV_le hs
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_zero] at hgr
  have hVs_le : 2 * V s ≤ 2 * V 0 + 2 * C₀ * T := by
    linarith [mul_le_mul_of_nonneg_left hs.2 hC₀_nn]
  have hV0_le : 2 * V 0 ≤ matOpNorm P_prior⁻¹ * ‖empMean (θ 0) - c‖ ^ 2 := by
    change 2 * ((1 / 2 : ℝ) * ⟪P_prior⁻¹.toEuclideanLin (empMean (θ 0) - c),
      empMean (θ 0) - c⟫) ≤ _
    linarith [(real_inner_le_norm (P_prior⁻¹.toEuclideanLin (empMean (θ 0) - c))
      (empMean (θ 0) - c)).trans
      (mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le P_prior⁻¹ _) (norm_nonneg _))]
  have hcoerc := norm_sq_le_matOpNorm_mul_inner_inv hPprior (empMean (θ s) - c)
  have h2Vs : ⟪P_prior⁻¹.toEuclideanLin (empMean (θ s) - c), empMean (θ s) - c⟫ = 2 * V s := by
    change ⟪P_prior⁻¹.toEuclideanLin (empMean (θ s) - c), empMean (θ s) - c⟫ =
      2 * ((1 / 2 : ℝ) * ⟪P_prior⁻¹.toEuclideanLin (empMean (θ s) - c), empMean (θ s) - c⟫); ring
  rw [h2Vs] at hcoerc
  calc ‖empMean (θ s) - c‖ ^ 2
      ≤ matOpNorm P_prior * (matOpNorm P_prior⁻¹ * ‖empMean (θ 0) - c‖ ^ 2 + 2 * C₀ * T) :=
        hcoerc.trans (mul_le_mul_of_nonneg_left (by linarith) (matOpNorm_nonneg P_prior))
    _ = _ := by dsimp only [C₀, M_g]; ring

/-- $P_{\mathrm{prior}}^{-1}$-weighted empirical mean Lyapunov bound centered at `m_prior`. -/
theorem norm_empMean_sub_prior_sq_le_of_aldi {θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)} {T : ℝ}
    (hcont : ContinuousOn θ (Set.Icc 0 T)) (hderiv : ∀ s ∈ Set.Ico 0 T, ∀ j : Fin J,
      HasDerivWithinAt (fun t ↦ θ t j)
        (aldiParticleRHS Φ d m_prior P_prior (θ s) j) (Set.Ici s) s) :
    ∀ s ∈ Set.Icc 0 T, ‖empMean (θ s) - m_prior‖ ^ 2 ≤
      matOpNorm P_prior * matOpNorm P_prior⁻¹ * ‖empMean (θ 0) - m_prior‖ ^ 2 +
        (1 / 2 : ℝ) * matOpNorm P_prior * T * (matOpNorm Φ * (Real.sqrt N + ‖d‖)) ^ 2 *
          Real.exp T * (empCov (θ 0)).trace := fun s hs ↦ by
  simpa using norm_empMean_sub_sq_le_of_aldi_aux hJ Φ d m_prior hPprior m_prior hcont hderiv s hs

/-- $P_{\mathrm{prior}}^{-1}$-weighted empirical mean Lyapunov bound centered at `0`. -/
theorem norm_empMean_sq_le_of_aldi {θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)} {T : ℝ}
    (hcont : ContinuousOn θ (Set.Icc 0 T)) (hderiv : ∀ s ∈ Set.Ico 0 T, ∀ j : Fin J,
      HasDerivWithinAt (fun t ↦ θ t j)
        (aldiParticleRHS Φ d m_prior P_prior (θ s) j) (Set.Ici s) s) :
    ∀ s ∈ Set.Icc 0 T, ‖empMean (θ s)‖ ^ 2 ≤
      matOpNorm P_prior * matOpNorm P_prior⁻¹ * ‖empMean (θ 0)‖ ^ 2 +
        (1 / 2 : ℝ) * matOpNorm P_prior * T *
          (matOpNorm Φ * (Real.sqrt N + ‖d‖) + matOpNorm P_prior⁻¹ * ‖m_prior‖) ^ 2 *
          Real.exp T * (empCov (θ 0)).trace := fun s hs ↦ by
  simpa using norm_empMean_sub_sq_le_of_aldi_aux hJ Φ d m_prior hPprior 0 hcont hderiv s hs

/-- $J$-independent deterministic quadratic second-moment bound along the second-order IPS. -/
theorem avg_norm_sq_le_of_aldi {θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D)} {T : ℝ}
    (hcont : ContinuousOn θ (Set.Icc 0 T)) (hderiv : ∀ s ∈ Set.Ico 0 T, ∀ j : Fin J,
      HasDerivWithinAt (fun t ↦ θ t j)
        (aldiParticleRHS Φ d m_prior P_prior (θ s) j) (Set.Ici s) s) :
    ∀ s ∈ Set.Icc 0 T, (1 / (J : ℝ)) * ∑ j : Fin J, ‖θ s j‖ ^ 2 ≤
      aldiAprioriConst Φ d m_prior P_prior T * ((1 / (J : ℝ)) * ∑ j : Fin J, ‖θ 0 j‖ ^ 2) := by
  intro s hs; have hT : 0 ≤ T := hs.1.trans hs.2
  rw [avg_norm_sq_eq_norm_empMean_sq_add_trace_empCov hJ (θ s),
    avg_norm_sq_eq_norm_empMean_sq_add_trace_empCov hJ (θ 0),
    aldiAprioriConst_def, max_eq_left hT]
  have hm := norm_empMean_sq_le_of_aldi hJ Φ d m_prior hPprior hcont hderiv s hs
  have htr : (empCov (θ s)).trace ≤ Real.exp T * (empCov (θ 0)).trace :=
    (trace_empCov_le_exp_mul hJ Φ d m_prior hPprior hcont hderiv s hs).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs.2)
        (posSemidef_empCov (θ 0)).trace_nonneg)
  have hP := matOpNorm_nonneg P_prior; have hPi := matOpNorm_nonneg P_prior⁻¹
  have hA0 : 0 ≤ matOpNorm P_prior * matOpNorm P_prior⁻¹ := mul_nonneg hP hPi
  have hB0 : 0 ≤ Real.exp T * (1 + (1 / 2 : ℝ) * T * matOpNorm P_prior *
      (matOpNorm Φ * (Real.sqrt N + ‖d‖) + matOpNorm P_prior⁻¹ * ‖m_prior‖) ^ 2) := by positivity
  nlinarith [(posSemidef_empCov (θ 0)).trace_nonneg, sq_nonneg ‖empMean (θ 0)‖]

end AldiLyapunov

/-! ### 3. Global IPS Existence, Uniqueness, and Continuous Flow -/

section GlobalExistence

variable {D N J : ℕ}

/-- Global forward existence and uniqueness on `[0, ∞)` for the homotopy IPS. -/
theorem existsUnique_global_homotopyParticleODE (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) :
    ∃ θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D),
      ODE.IsGlobalForwardODESol (homotopyEnsembleRHS Φ d) Set.univ θ₀ θ ∧
        ∀ η : ℝ → Fin J → EuclideanSpace ℝ (Fin D),
          ODE.IsGlobalForwardODESol (homotopyEnsembleRHS Φ d) Set.univ θ₀ η →
            Set.EqOn η θ (Set.Ici 0) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · refine ⟨fun _ ↦ θ₀, ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩,
      fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (homotopyEnsembleRHS Φ d θ₀) 0]; exact hasDerivWithinAt_const t _ θ₀
  · rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ
      (locallyLipschitzOn_homotopyEnsembleRHS Φ d) (mem_univ θ₀) with
      hglob | ⟨T_max, _, θ, _, hθ, _, hexit⟩
    · exact hglob
    · exfalso; have hΦ0 := matOpNorm_nonneg Φ
      let C_m : ℝ := (empCov θ₀).trace * (matOpNorm Φ * (Real.sqrt N + ‖d‖))
      let B_max : ℝ := ((‖empMean θ₀‖ ^ 2 + 1) * Real.exp ((1 + C_m ^ 2) * T_max)) +
        (empCov θ₀).trace
      obtain ⟨t₀, ht₀, hout⟩ := hexit (Metric.closedBall 0 (Real.sqrt ((J : ℝ) * B_max)))
        (isCompact_closedBall _ _) (subset_univ _)
      refine hout t₀ ⟨le_rfl, ht₀.2⟩ (mem_closedBall_zero_iff.mpr ?_)
      have hloc := hθ.restrict_Icc ht₀.1 ht₀.2
      have hpart : ∀ s ∈ Set.Ico 0 t₀, ∀ j : Fin J,
          HasDerivWithinAt (fun t ↦ θ t j) (homotopyParticleRHS Φ d (θ s) j) (Set.Ici s) s :=
        fun s hs j ↦ hasDerivWithinAt_pi.mp (hloc.hasDerivWithinAt_Ici hs) j
      have htr_le : ∀ s ∈ Set.Icc 0 t₀, (empCov (θ s)).trace ≤ (empCov θ₀).trace := fun s hs ↦ by
        simpa [hloc.apply_zero] using
          trace_empCov_le_of_homotopy hJ Φ d hloc.continuousOn hpart s hs
      let U : ℝ → ℝ := fun t ↦ ‖empMean (θ t)‖ ^ 2 + 1
      let U' : ℝ → ℝ := fun s ↦ 2 * ⟪empMean (θ s), homotopyMeanRHS Φ d (θ s)⟫
      have hU_cont : ContinuousOn U (Set.Icc 0 t₀) :=
        (((continuous_empMean.comp_continuousOn hloc.continuousOn).norm).pow 2).add
          continuousOn_const
      have hU_deriv : ∀ s ∈ Set.Ico 0 t₀, HasDerivWithinAt U (U' s) (Set.Ici s) s := fun s hs ↦
        (ODE.hasDerivWithinAt_norm_sq
          (hasDerivWithinAt_homotopy_mean_cov hJ Φ d (hpart s hs)).1).add_const 1
      have hU_le : ∀ s ∈ Set.Ico 0 t₀, U' s ≤ -(-(1 + C_m ^ 2)) * U s := fun s hs ↦ by
        have hP_le : matOpNorm (empCov (θ s)) ≤ (empCov θ₀).trace :=
          (matOpNorm_le_matFrobNorm _).trans
            ((matFrobNorm_le_trace_of_posSemidef (posSemidef_empCov (θ s))).trans
              (htr_le s (Ico_subset_Icc_self hs)))
        have hy_le := (norm_toEuclideanLin_le Φ _).trans (mul_le_mul_of_nonneg_left
          (norm_measureExp_logisticProb_sub_d_le hJ Φ d (θ s)) hΦ0)
        have hrhs_bd : ‖homotopyMeanRHS Φ d (θ s)‖ ≤ C_m := by
          rw [homotopyMeanRHS_def, norm_neg]
          exact ((norm_toEuclideanLin_le _ _).trans
            (mul_le_mul_of_nonneg_left hy_le (matOpNorm_nonneg _))).trans
            (mul_le_mul_of_nonneg_right hP_le (by positivity))
        have hcs := (real_inner_le_norm (empMean (θ s)) (homotopyMeanRHS Φ d (θ s))).trans
          (mul_le_mul_of_nonneg_left hrhs_bd (norm_nonneg _))
        dsimp only [U', U]
        nlinarith [sq_nonneg (‖empMean (θ s)‖ - C_m), sq_nonneg (C_m * ‖empMean (θ s)‖)]
      have hUt₀ := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hU_cont hU_deriv hU_le
        ⟨ht₀.1, le_rfl⟩
      have hexp_le : Real.exp (-(-(1 + C_m ^ 2) * (t₀ - 0))) ≤ Real.exp ((1 + C_m ^ 2) * T_max) :=
        Real.exp_le_exp.mpr (by nlinarith [ht₀.2])
      have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
      have h1 : (1 / (J : ℝ)) * ∑ j : Fin J, ‖θ t₀ j‖ ^ 2 ≤ B_max := by
        have hbv := avg_norm_sq_eq_norm_empMean_sq_add_trace_empCov hJ (θ t₀)
        have hUm : U 0 * Real.exp (-(-(1 + C_m ^ 2) * (t₀ - 0))) ≤
            (‖empMean θ₀‖ ^ 2 + 1) * Real.exp ((1 + C_m ^ 2) * T_max) := by
          rw [show U 0 = ‖empMean θ₀‖ ^ 2 + 1 by simp [U, hloc.apply_zero]]
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        dsimp only [U, B_max] at hUt₀ ⊢; linarith [htr_le t₀ ⟨ht₀.1, le_rfl⟩]
      have havg_t₀ : ∑ j : Fin J, ‖θ t₀ j‖ ^ 2 ≤ (J : ℝ) * B_max := by
        simpa [one_div, mul_inv_cancel_left₀ hJ_pos.ne'] using
          mul_le_mul_of_nonneg_left h1 hJ_pos.le
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦
        le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (mul_nonneg hJ_pos.le
        (add_nonneg (by positivity) (posSemidef_empCov θ₀).trace_nonneg))]
      exact ((Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖θ t₀ k‖)
        (Finset.mem_univ j)).trans havg_t₀)

/-- Global forward existence and uniqueness on `[0, ∞)` for the deterministic second-order IPS. -/
theorem existsUnique_global_aldiParticleODE (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    {P_prior : Matrix (Fin D) (Fin D) ℝ} (hPprior : P_prior.PosDef)
    (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) :
    ∃ θ : ℝ → Fin J → EuclideanSpace ℝ (Fin D),
      ODE.IsGlobalForwardODESol (aldiEnsembleRHS Φ d m_prior P_prior) Set.univ θ₀ θ ∧
        ∀ η : ℝ → Fin J → EuclideanSpace ℝ (Fin D),
          ODE.IsGlobalForwardODESol (aldiEnsembleRHS Φ d m_prior P_prior) Set.univ θ₀ η →
            Set.EqOn η θ (Set.Ici 0) := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ
    (locallyLipschitzOn_aldiEnsembleRHS Φ d m_prior P_prior) (mem_univ θ₀) with
    hglob | ⟨T_max, _, θ, _, hθ, _, hexit⟩
  · exact hglob
  · exfalso
    let R_max : ℝ := Real.sqrt ((J : ℝ) * aldiAprioriConst Φ d m_prior P_prior T_max) * ‖θ₀‖
    obtain ⟨t₀, ht₀, hout⟩ := hexit (Metric.closedBall 0 R_max)
      (isCompact_closedBall 0 R_max) (subset_univ _)
    refine hout t₀ ⟨le_rfl, ht₀.2⟩ (mem_closedBall_zero_iff.mpr ?_)
    have hloc := hθ.restrict_Icc ht₀.1 ht₀.2
    have havg := avg_norm_sq_le_of_aldi hJ Φ d m_prior hPprior hloc.continuousOn
      (fun s hs j ↦ hasDerivWithinAt_pi.mp (hloc.hasDerivWithinAt_Ici hs) j) t₀ ⟨ht₀.1, le_rfl⟩
    rw [hloc.apply_zero] at havg
    exact norm_le_of_avg_norm_sq_le hJ (aldiAprioriConst_pos Φ d m_prior P_prior T_max).le <|
      havg.trans (mul_le_mul_of_nonneg_right (aldiAprioriConst_mono Φ d m_prior P_prior ht₀.2.le)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Canonical global forward flow map `(s, θ₀) ↦ θ_s` of the deterministic second-order IPS
(evaluating to `θ₀` outside the forward well-posed regime `0 < J ∧ P_prior.PosDef ∧ 0 ≤ s`). -/
def aldiFlow (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (s : ℝ) (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) : Fin J → EuclideanSpace ℝ (Fin D) := by
  classical
  exact if h : 0 < J ∧ P_prior.PosDef ∧ 0 ≤ s then
    (existsUnique_global_aldiParticleODE h.1 Φ d m_prior h.2.1 θ₀).choose s
  else θ₀

@[simp] theorem aldiFlow_zero (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
    (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) : aldiFlow Φ d m_prior P_prior 0 θ₀ = θ₀ := by
  classical
  dsimp only [aldiFlow]
  split_ifs with h
  · exact (existsUnique_global_aldiParticleODE h.1 Φ d m_prior h.2.1 θ₀).choose_spec.1.apply_zero
  · rfl

end GlobalExistence

section AldiFlowAPI

variable {D N J : ℕ} (hJ : 0 < J) (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D)) {P_prior : Matrix (Fin D) (Fin D) ℝ}
  (hPprior : P_prior.PosDef)
include hJ hPprior

/-- When `0 < J` and `P_prior.PosDef`, `s ↦ aldiFlow Φ d m_prior P_prior s θ₀` is a global forward
ODE solution of `aldiEnsembleRHS` on `[0, ∞)`. -/
theorem isGlobalForwardODESol_aldiFlow (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) :
    ODE.IsGlobalForwardODESol (aldiEnsembleRHS Φ d m_prior P_prior) Set.univ θ₀
      (fun s ↦ aldiFlow Φ d m_prior P_prior s θ₀) := by
  classical
  refine (existsUnique_global_aldiParticleODE hJ Φ d m_prior hPprior θ₀).choose_spec.1.congr
    fun s (hs : 0 ≤ s) ↦ ?_
  simp [aldiFlow, hJ, hPprior, hs]

/-- Any global forward ODE solution of `aldiEnsembleRHS` starting at `θ₀` agrees with `aldiFlow`
on `Set.Ici 0`. -/
theorem eq_aldiFlow_of_isGlobalForwardODESol {θ₀ : Fin J → EuclideanSpace ℝ (Fin D)}
    {η : ℝ → Fin J → EuclideanSpace ℝ (Fin D)}
    (hη : ODE.IsGlobalForwardODESol (aldiEnsembleRHS Φ d m_prior P_prior) Set.univ θ₀ η) :
    Set.EqOn η (fun s ↦ aldiFlow Φ d m_prior P_prior s θ₀) (Set.Ici 0) :=
  ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_aldiEnsembleRHS Φ d m_prior P_prior)
    hη (isGlobalForwardODESol_aldiFlow hJ Φ d m_prior hPprior θ₀)

/-- Forward derivative of `aldiFlow` within `Set.Ici 0` for `0 ≤ s`. -/
theorem hasDerivWithinAt_aldiFlow (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t ↦ aldiFlow Φ d m_prior P_prior t θ₀)
      (aldiEnsembleRHS Φ d m_prior P_prior (aldiFlow Φ d m_prior P_prior s θ₀)) (Set.Ici 0) s :=
  (isGlobalForwardODESol_aldiFlow hJ Φ d m_prior hPprior θ₀).hasDerivWithinAt hs

theorem hasDerivWithinAt_aldiFlow_apply (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) {s : ℝ}
    (hs : 0 ≤ s) (j : Fin J) : HasDerivWithinAt (fun t ↦ aldiFlow Φ d m_prior P_prior t θ₀ j)
      (aldiParticleRHS Φ d m_prior P_prior (aldiFlow Φ d m_prior P_prior s θ₀) j) (Set.Ici 0) s :=
  hasDerivWithinAt_pi.mp (hasDerivWithinAt_aldiFlow hJ Φ d m_prior hPprior θ₀ hs) j

/-- Two-sided derivative of `aldiFlow` at strictly positive times `0 < s`. -/
theorem hasDerivAt_aldiFlow (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t ↦ aldiFlow Φ d m_prior P_prior t θ₀)
      (aldiEnsembleRHS Φ d m_prior P_prior (aldiFlow Φ d m_prior P_prior s θ₀)) s :=
  (isGlobalForwardODESol_aldiFlow hJ Φ d m_prior hPprior θ₀).hasDerivAt hs

theorem hasDerivAt_aldiFlow_apply (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) {s : ℝ}
    (hs : 0 < s) (j : Fin J) : HasDerivAt (fun t ↦ aldiFlow Φ d m_prior P_prior t θ₀ j)
      (aldiParticleRHS Φ d m_prior P_prior (aldiFlow Φ d m_prior P_prior s θ₀) j) s :=
  hasDerivAt_pi.mp (hasDerivAt_aldiFlow hJ Φ d m_prior hPprior θ₀ hs) j

/-- Semigroup property of `aldiFlow` for `0 ≤ t` and `0 ≤ s`. -/
theorem aldiFlow_add (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    aldiFlow Φ d m_prior P_prior (t + s) θ₀ =
      aldiFlow Φ d m_prior P_prior t (aldiFlow Φ d m_prior P_prior s θ₀) :=
  eq_aldiFlow_of_isGlobalForwardODESol hJ Φ d m_prior hPprior
    ((isGlobalForwardODESol_aldiFlow hJ Φ d m_prior hPprior θ₀).shift hs) ht

/-- Empirical covariance trace bound along `aldiFlow`. -/
theorem trace_empCov_aldiFlow_le (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) {s : ℝ} (hs : 0 ≤ s) :
    (empCov (aldiFlow Φ d m_prior P_prior s θ₀)).trace ≤ Real.exp s * (empCov θ₀).trace := by
  have hloc := (isGlobalForwardODESol_aldiFlow hJ Φ d m_prior hPprior θ₀).restrict_Icc hs
  simpa [aldiFlow_zero] using trace_empCov_le_exp_mul hJ Φ d m_prior hPprior hloc.continuousOn
    (fun r hr j ↦ hasDerivWithinAt_pi.mp (hloc.hasDerivWithinAt_Ici hr) j) s ⟨hs, le_rfl⟩

/-- Empirical covariance Frobenius-norm bound along `aldiFlow`. -/
theorem matFrobNorm_empCov_aldiFlow_le (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) {s : ℝ}
    (hs : 0 ≤ s) : matFrobNorm (empCov (aldiFlow Φ d m_prior P_prior s θ₀)) ≤
      Real.exp s * matFrobNorm (empCov θ₀) := by
  have hloc := (isGlobalForwardODESol_aldiFlow hJ Φ d m_prior hPprior θ₀).restrict_Icc hs
  simpa [aldiFlow_zero] using matFrobNorm_empCov_le_exp_mul hJ Φ d m_prior hPprior
    hloc.continuousOn (fun r hr j ↦ hasDerivWithinAt_pi.mp (hloc.hasDerivWithinAt_Ici hr) j)
    s ⟨hs, le_rfl⟩

/-- $J$-independent quadratic second-moment bound along `aldiFlow` for `s ∈ Set.Icc 0 T`. -/
theorem avg_norm_sq_aldiFlow_le (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) {s T : ℝ}
    (hs : s ∈ Set.Icc 0 T) :
    (1 / (J : ℝ)) * ∑ j : Fin J, ‖aldiFlow Φ d m_prior P_prior s θ₀ j‖ ^ 2 ≤
      aldiAprioriConst Φ d m_prior P_prior T * ((1 / (J : ℝ)) * ∑ j : Fin J, ‖θ₀ j‖ ^ 2) := by
  have hloc := (isGlobalForwardODESol_aldiFlow hJ Φ d m_prior hPprior θ₀).restrict_Icc
    (hs.1.trans hs.2)
  simpa [aldiFlow_zero] using avg_norm_sq_le_of_aldi hJ Φ d m_prior hPprior hloc.continuousOn
    (fun r hr j ↦ hasDerivWithinAt_pi.mp (hloc.hasDerivWithinAt_Ici hr) j) s hs

/-- Ensemble sup-norm bound along `aldiFlow` for `s ∈ Set.Icc 0 T`. -/
theorem norm_aldiFlow_le (θ₀ : Fin J → EuclideanSpace ℝ (Fin D)) {s T : ℝ}
    (hs : s ∈ Set.Icc 0 T) : ‖aldiFlow Φ d m_prior P_prior s θ₀‖ ≤
      Real.sqrt ((J : ℝ) * aldiAprioriConst Φ d m_prior P_prior T) * ‖θ₀‖ :=
  norm_le_of_avg_norm_sq_le hJ (aldiAprioriConst_pos Φ d m_prior P_prior T).le
    (avg_norm_sq_aldiFlow_le hJ Φ d m_prior hPprior θ₀ hs)

/-- `aldiFlow Φ d m_prior P_prior s` is Lipschitz on every closed ball `Metric.closedBall 0 R`. -/
theorem lipschitzOnWith_aldiFlow_closedBall {s : ℝ} (hs : 0 ≤ s) (R : ℝ) :
    let R' := Real.sqrt ((J : ℝ) * aldiAprioriConst Φ d m_prior P_prior s) * max R 0
    let K := aldiEnsembleLipConst Φ d m_prior P_prior R'
    LipschitzOnWith (Real.exp ((K : ℝ) * s)).toNNReal
      (aldiFlow (J := J) Φ d m_prior P_prior s) (Metric.closedBall 0 R) := by
  intro R' K; rw [lipschitzOnWith_iff_dist_le_mul]; intro θ₁ hθ₁ θ₂ hθ₂
  have h1 : ‖θ₁‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp hθ₁).trans (le_max_left R 0)
  have h2 : ‖θ₂‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp hθ₂).trans (le_max_left R 0)
  have hsol₁ := (isGlobalForwardODESol_aldiFlow hJ Φ d m_prior hPprior θ₁).restrict_Icc hs
  have hsol₂ := (isGlobalForwardODESol_aldiFlow hJ Φ d m_prior hPprior θ₂).restrict_Icc hs
  have hmem₁ : ∀ t ∈ Set.Ico 0 s,
      aldiFlow Φ d m_prior P_prior t θ₁ ∈ Metric.closedBall 0 R' := fun t ht ↦
    mem_closedBall_zero_iff.mpr <|
      (norm_aldiFlow_le hJ Φ d m_prior hPprior θ₁ (Ico_subset_Icc_self ht)).trans
        (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
  have hmem₂ : ∀ t ∈ Set.Ico 0 s,
      aldiFlow Φ d m_prior P_prior t θ₂ ∈ Metric.closedBall 0 R' := fun t ht ↦
    mem_closedBall_zero_iff.mpr <|
      (norm_aldiFlow_le hJ Φ d m_prior hPprior θ₂ (Ico_subset_Icc_self ht)).trans
        (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  have hgr := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ ↦ aldiEnsembleRHS Φ d m_prior P_prior) (s := fun _ ↦ Metric.closedBall 0 R')
    (fun _ _ ↦ lipschitzOnWith_aldiEnsembleRHS_closedBall Φ d m_prior P_prior R')
    hsol₁.continuousOn (fun t ht ↦ hsol₁.hasDerivWithinAt_Ici ht) hmem₁
    hsol₂.continuousOn (fun t ht ↦ hsol₂.hasDerivWithinAt_Ici ht) hmem₂
    (by simp [aldiFlow_zero] : dist (aldiFlow Φ d m_prior P_prior 0 θ₁)
      (aldiFlow Φ d m_prior P_prior 0 θ₂) ≤ dist θ₁ θ₂) s ⟨hs, le_rfl⟩
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]; simpa using hgr

/-- Continuity of the global IPS flow `aldiFlow` (`0 < J`, `P_prior.PosDef`, `0 ≤ s`). -/
theorem continuous_aldiFlow {s : ℝ} (hs : 0 ≤ s) :
    Continuous (aldiFlow (J := J) Φ d m_prior P_prior s) :=
  continuous_iff_continuousAt.mpr fun θ₀ ↦
    ((lipschitzOnWith_aldiFlow_closedBall hJ Φ d m_prior hPprior hs
      (‖θ₀‖ + 1)).continuousOn).continuousAt (closedBall_mem_nhds_of_mem (by simp))

/-- Borel measurability of the global IPS flow `aldiFlow` (`0 < J`, `P_prior.PosDef`, `0 ≤ s`). -/
theorem measurable_aldiFlow {s : ℝ} (hs : 0 ≤ s) :
    Measurable (aldiFlow (J := J) Φ d m_prior P_prior s) :=
  (continuous_aldiFlow hJ Φ d m_prior hPprior hs).measurable

end AldiFlowAPI

end Papers.arxiv_2309_04742
