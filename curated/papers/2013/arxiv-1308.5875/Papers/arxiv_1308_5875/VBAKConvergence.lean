module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isambi S. Mbalawata, Simo Särkkä, Matti
   Vihola, Heikki Haario, "Adaptive Metropolis Algorithm Using Variational Bayesian Adaptive
   Kalman Filter", arXiv:1308.5875, https://arxiv.org/abs/1308.5875. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1308_5875.VBAKFreeEnergyGrad

import PaperLib.Optimization.VariationalAnalysis.AnalyticKL
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Instances.Matrix

/-!
# Convergence of the VB-AKF Inner Fixed-Point Iteration (`arXiv:1308.5875`, Theorem 7)

Formalizes the full-sequence convergence analysis of the inner fixed-point recursion of the
Variational Bayesian Adaptive Kalman Filter (VB-AKF, Algorithm 1 / Eq. (22), Theorem 7 `thm:vbak`)
from Mbalawata–Särkkä–Vihola–Haario (`arXiv:1308.5875`):
1. Gradient Lipschitz-type bound along iterates (`vbakf_grad_bound`), compactness of Loewner boxes
   (`loewner_box_isCompact`), and finite-length Łojasiewicz summability
   (`lojasiewicz_summable_dist`).
2. Continuity of the repaired inner operator at positive-definite limits
   (`vbakfInnerStepRepaired_fixed_of_tendsto`).
3. Full-sequence convergence (`thm_vbak_repaired` and non-vacuity witness
   `thm_vbak_repaired_nonvacuous_witness`) of `(Sigma^{(j)}, m^{(j)}, P^{(j)})` as `j → ∞` to a
   strictly positive-definite fixed point via the real-analytic Kurdyka–Łojasiewicz gradient
   inequality (`VariationalAnalysis.exists_lojasiewicz_gradient_ineq_of_analyticAt`).
-/

public section

noncomputable section

open Matrix ProbabilityTheory Filter Topology
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_1308_5875

/-! ### 1. Gradient Bound, Compactness, and Łojasiewicz Convergence Helpers -/

private lemma vbakf_grad_bound {n d : ℕ} {P_pred : Matrix (Fin n) (Fin n) ℝ}
    (hP : P_pred.PosDef) (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) {nuPred nuK : ℝ} (hnu : (d : ℝ) + 1 < nuPred) (hnuK : nuK = nuPred + 1)
    {SigmaPred : Matrix (Fin d) (Fin d) ℝ} (hSigma0 : SigmaPred.PosDef) (M_m : ℝ)
    (hst_pd : ∀ j : ℕ, (vbakfInnerIterate
      (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred)
      m_pred P_pred SigmaPred j).Sigma.PosDef)
    (hst_cov : ∀ j : ℕ, (vbakfInnerIterate
      (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred)
      m_pred P_pred SigmaPred (j + 1)).cov.PosDef)
    (hst_mean : ∀ j : ℕ, ∀ i : Fin n, |(vbakfInnerIterate
      (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred)
      m_pred P_pred SigmaPred (j + 1)).mean i| ≤ M_m) :
    let st := vbakfInnerIterate (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred)
      m_pred P_pred SigmaPred
    let x_seq : ℕ → VBAKFEucl n d := fun j ↦ vbakfPack (st j).Sigma⁻¹ (st j).mean (st j).cov
    let L_E : VBAKFEucl n d → ℝ := fun x ↦
      vbakfFreeEnergyVal P_pred m_pred H y nuPred nuK SigmaPred
        (vbakfUnpackWCLM x) (vbakfUnpackMCLM x) (vbakfUnpackPCLM x)
    ∃ C_grad > (0 : ℝ), ∀ k : ℕ,
      ‖gradient L_E (x_seq (k + 3))‖ ≤ C_grad * dist (x_seq (k + 2)) (x_seq (k + 3)) := by
  dsimp only; let step := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
  let st := vbakfInnerIterate step m_pred P_pred SigmaPred
  let W_seq : ℕ → Matrix (Fin d) (Fin d) ℝ := fun j ↦ (st j).Sigma⁻¹
  let x_seq : ℕ → VBAKFEucl n d := fun j ↦ vbakfPack (W_seq j) (st j).mean (st j).cov
  let L_E : VBAKFEucl n d → ℝ := fun x ↦
    vbakfFreeEnergyVal P_pred m_pred H y nuPred nuK SigmaPred
      (vbakfUnpackWCLM x) (vbakfUnpackMCLM x) (vbakfUnpackPCLM x)
  let M_r1 : ℝ := ∑ i : Fin d, (|y i| + (∑ l : Fin n, |H i l|) * M_m)
  let C_H : ℝ := ∑ i : Fin d, ∑ l : Fin n, |H i l|
  let C_grad : ℝ := max 1 (2 * C_H * M_r1 + C_H ^ 2)
  refine ⟨C_grad, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k ↦ ?_⟩
  obtain ⟨df, hdf, hdf_apply⟩ := hasFDerivAt_vbakfFreeEnergy_step hP m_pred H y hnu hnuK hSigma0
    (hst_pd (k + 2)).inv (st (k + 2)).mean (hst_cov (k + 1))
  have hWinv : (W_seq (k + 2))⁻¹ = (st (k + 2)).Sigma := by
    let _ := (hst_pd (k + 2)).isUnit.invertible; exact Matrix.inv_inv_of_invertible _
  have hs₁_eq : step ⟨(W_seq (k + 2))⁻¹, (st (k + 2)).mean, (st (k + 2)).cov⟩ = st (k + 3) := by
    rw [hWinv]; exact (vbakfInnerIterate_succ step m_pred P_pred SigmaPred (k + 2)).symm
  have hdf' : HasFDerivAt L_E df (x_seq (k + 3)) := by
    have heq : vbakfPack (step ⟨(W_seq (k + 2))⁻¹, (st (k + 2)).mean, (st (k + 2)).cov⟩).Sigma⁻¹
        (step ⟨(W_seq (k + 2))⁻¹, (st (k + 2)).mean, (st (k + 2)).cov⟩).mean
        (step ⟨(W_seq (k + 2))⁻¹, (st (k + 2)).mean, (st (k + 2)).cov⟩).cov =
        x_seq (k + 3) := by rw [hs₁_eq]
    rwa [heq] at hdf
  have hdf_apply' : ∀ dx : VBAKFEucl n d, df dx = -2 * (vbakfUnpackMCLM dx ⬝ᵥ
      (Hᵀ *ᵥ ((W_seq (k + 3) - W_seq (k + 2)) *ᵥ (y - H *ᵥ (st (k + 3)).mean)))) +
      ((Hᵀ * (W_seq (k + 3) - W_seq (k + 2)) * H) * vbakfUnpackPCLM dx).trace := fun dx ↦ by
    have h := hdf_apply dx
    change df dx = -2 * (vbakfUnpackMCLM dx ⬝ᵥ (Hᵀ *ᵥ
        (((step ⟨(W_seq (k + 2))⁻¹, (st (k + 2)).mean, (st (k + 2)).cov⟩).Sigma⁻¹ -
          W_seq (k + 2)) *ᵥ
          (y - H *ᵥ (step ⟨(W_seq (k + 2))⁻¹, (st (k + 2)).mean, (st (k + 2)).cov⟩).mean)))) +
      ((Hᵀ * ((step ⟨(W_seq (k + 2))⁻¹, (st (k + 2)).mean, (st (k + 2)).cov⟩).Sigma⁻¹ -
          W_seq (k + 2)) * H) * vbakfUnpackPCLM dx).trace at h
    rwa [hs₁_eq] at h
  have hgrad_norm : ‖gradient L_E (x_seq (k + 3))‖ = ‖df‖ := by
    change ‖(InnerProductSpace.toDual ℝ (VBAKFEucl n d)).symm
      (fderiv ℝ L_E (x_seq (k + 3)))‖ = ‖df‖
    rw [LinearIsometryEquiv.norm_map, hdf'.fderiv]
  rw [hgrad_norm]
  let d_k : ℝ := dist (x_seq (k + 2)) (x_seq (k + 3)); have hd_k_nn : 0 ≤ d_k := dist_nonneg
  refine ContinuousLinearMap.opNorm_le_bound df (mul_nonneg (by positivity) hd_k_nn) fun dx ↦ ?_
  rw [hdf_apply' dx, Real.norm_eq_abs]
  have hW_entry_le : ∀ a b, |(W_seq (k + 3) - W_seq (k + 2)) a b| ≤ d_k := fun a b ↦ by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hd_k_nn]; apply Real.sqrt_le_sqrt
    dsimp [d_k]; rw [dist_comm, vbakfPack_dist_sq]
    have hb : (W_seq (k + 3) a b - W_seq (k + 2) a b) ^ 2 ≤
        ∑ j : Fin d, (W_seq (k + 3) a j - W_seq (k + 2) a j) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin d ↦ (W_seq (k + 3) a j - W_seq (k + 2) a j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
    have ha : ∑ j : Fin d, (W_seq (k + 3) a j - W_seq (k + 2) a j) ^ 2 ≤
        ∑ i : Fin d, ∑ j : Fin d, (W_seq (k + 3) i j - W_seq (k + 2) i j) ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin d ↦
          ∑ j : Fin d, (W_seq (k + 3) i j - W_seq (k + 2) i j) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    have h2 : (0 : ℝ) ≤ ∑ i : Fin n, ((st (k + 3)).mean i - (st (k + 2)).mean i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : (0 : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n,
        ((st (k + 3)).cov i j - (st (k + 2)).cov i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hb.trans ha]
  have hr1_sum : ∑ b : Fin d, |(y - H *ᵥ (st (k + 3)).mean) b| ≤ M_r1 := by
    refine Finset.sum_le_sum fun b _ ↦ ?_
    calc |y b - (H *ᵥ (st (k + 3)).mean) b| ≤ |y b| + |(H *ᵥ (st (k + 3)).mean) b| := abs_sub _ _
      _ ≤ |y b| + ∑ l, |H b l| * |(st (k + 3)).mean l| := by
          gcongr; simpa [Matrix.mulVec, dotProduct, abs_mul] using
            Finset.abs_sum_le_sum_abs (fun l ↦ H b l * (st (k + 3)).mean l) Finset.univ
      _ ≤ |y b| + ∑ l, |H b l| * M_m := by gcongr with l _; exact hst_mean (k + 2) l
      _ = |y b| + (∑ l, |H b l|) * M_m := by rw [Finset.sum_mul]
  have hdm_le : ∀ l : Fin n, |vbakfUnpackMCLM dx l| ≤ ‖dx‖ := fun l ↦ by
    rw [vbakfUnpackMCLM_apply dx l]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le dx (Sum.inr (Sum.inl l))
  have hdP_le : ∀ l₁ l₂ : Fin n, |vbakfUnpackPCLM dx l₁ l₂| ≤ ‖dx‖ := fun l₁ l₂ ↦ by
    rw [vbakfUnpackPCLM_apply dx l₁ l₂]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le dx (Sum.inr (Sum.inr (l₁, l₂)))
  have hterm1 : |vbakfUnpackMCLM dx ⬝ᵥ
      (Hᵀ *ᵥ ((W_seq (k + 3) - W_seq (k + 2)) *ᵥ (y - H *ᵥ (st (k + 3)).mean)))| ≤
      C_H * M_r1 * d_k * ‖dx‖ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    calc |∑ l, vbakfUnpackMCLM dx l * ∑ i, H i l *
            ∑ b, (W_seq (k + 3) - W_seq (k + 2)) i b * (y - H *ᵥ (st (k + 3)).mean) b|
        ≤ ∑ l, |vbakfUnpackMCLM dx l| * ∑ i, |H i l| *
            ∑ b, |(W_seq (k + 3) - W_seq (k + 2)) i b| * |(y - H *ᵥ (st (k + 3)).mean) b| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) (abs_nonneg _)
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)) (abs_nonneg _)
          rw [abs_mul]
      _ ≤ ∑ l, ‖dx‖ * ∑ i, |H i l| * (d_k * M_r1) := by
          refine Finset.sum_le_sum fun l _ ↦ mul_le_mul (hdm_le l)
            (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)))
            (norm_nonneg _)
          calc ∑ b, |(W_seq (k + 3) - W_seq (k + 2)) i b| * |(y - H *ᵥ (st (k + 3)).mean) b|
              ≤ ∑ b, d_k * |(y - H *ᵥ (st (k + 3)).mean) b| := Finset.sum_le_sum fun b _ ↦
                mul_le_mul_of_nonneg_right (hW_entry_le i b) (abs_nonneg _)
            _ = d_k * ∑ b, |(y - H *ᵥ (st (k + 3)).mean) b| := (Finset.mul_sum _ _ _).symm
            _ ≤ d_k * M_r1 := mul_le_mul_of_nonneg_left hr1_sum hd_k_nn
      _ = C_H * M_r1 * d_k * ‖dx‖ := by
          dsimp [C_H]; rw [Finset.sum_comm]; simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hterm2 : |((Hᵀ * (W_seq (k + 3) - W_seq (k + 2)) * H) * vbakfUnpackPCLM dx).trace| ≤
      C_H ^ 2 * d_k * ‖dx‖ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    calc |∑ l₁ : Fin n, ∑ l₂ : Fin n,
            (∑ i : Fin d, (∑ j : Fin d, H j l₁ * (W_seq (k + 3) - W_seq (k + 2)) j i) * H i l₂) *
              vbakfUnpackPCLM dx l₂ l₁|
        ≤ ∑ l₁ : Fin n, ∑ l₂ : Fin n,
            (∑ i : Fin d, (∑ j : Fin d, |H j l₁| * |(W_seq (k + 3) - W_seq (k + 2)) j i|) *
              |H i l₂|) * |vbakfUnpackPCLM dx l₂ l₁| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l₁ _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l₂ _ ↦ ?_)
          rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]
      _ ≤ ∑ l₁ : Fin n, ∑ l₂ : Fin n,
            (∑ i : Fin d, (∑ j : Fin d, |H j l₁| * d_k) * |H i l₂|) * ‖dx‖ := by
          refine Finset.sum_le_sum fun l₁ _ ↦ Finset.sum_le_sum fun l₂ _ ↦
            mul_le_mul (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                (hW_entry_le j i) (abs_nonneg _)) (abs_nonneg _))
              (hdP_le l₂ l₁) (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
                (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) hd_k_nn) (abs_nonneg _))
      _ = C_H ^ 2 * d_k * ‖dx‖ := by
          have hCH_swap : C_H = ∑ l : Fin n, ∑ j : Fin d, |H j l| := Finset.sum_comm
          simp only [← Finset.sum_mul, ← Finset.mul_sum]; rw [← hCH_swap]; ring
  set t₁ := vbakfUnpackMCLM dx ⬝ᵥ
    (Hᵀ *ᵥ ((W_seq (k + 3) - W_seq (k + 2)) *ᵥ (y - H *ᵥ (st (k + 3)).mean)))
  set t₂ := ((Hᵀ * (W_seq (k + 3) - W_seq (k + 2)) * H) * vbakfUnpackPCLM dx).trace
  calc |-2 * t₁ + t₂| ≤ |-2 * t₁| + |t₂| := abs_add_le (-2 * t₁) t₂
    _ = 2 * |t₁| + |t₂| := by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * (C_H * M_r1 * d_k * ‖dx‖) + C_H ^ 2 * d_k * ‖dx‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hterm1 (by norm_num)) hterm2
    _ ≤ C_grad * d_k * ‖dx‖ := by
        have h1 : (2 * C_H * M_r1 + C_H ^ 2) * (d_k * ‖dx‖) ≤ C_grad * (d_k * ‖dx‖) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hd_k_nn (norm_nonneg _))
        linarith

private lemma rpow_concave_sub_ge {θ u₁ u₂ : ℝ} (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hu₂ : 0 ≤ u₂) (hu₂₁ : u₂ ≤ u₁) :
    (1 - θ) * u₁ ^ (-θ) * (u₁ - u₂) ≤ u₁ ^ (1 - θ) - u₂ ^ (1 - θ) := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
  have hp_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
  rcases eq_or_lt_of_le hu₂ with rfl | hu₂_pos
  · rcases eq_or_lt_of_le hu₂₁ with rfl | hu₁_pos
    · simp
    · rw [Real.zero_rpow hp_pos.ne', sub_zero, sub_zero, mul_assoc,
        ← Real.rpow_add_one hu₁_pos.ne', neg_add_eq_sub]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hu₁_pos.le _) (by linarith)
  · rcases eq_or_lt_of_le hu₂₁ with rfl | hu₂₁_lt
    · simp
    · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - θ)) (Set.Icc u₂ u₁) := fun x hx ↦
        (Real.continuousAt_rpow_const x (1 - θ)
          (Or.inl (hu₂_pos.trans_le hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo u₂ u₁,
          HasDerivAt (fun t : ℝ ↦ t ^ (1 - θ)) ((1 - θ) * x ^ (-θ)) x := fun x hx ↦ by
        have hd := Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl (hu₂_pos.trans hx.1).ne')
        rwa [show (1 - θ) - 1 = -θ by ring] at hd
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - θ))
        (fun t : ℝ ↦ (1 - θ) * t ^ (-θ)) hu₂₁_lt hcont hderiv
      have hrpow_le : u₁ ^ (-θ) ≤ ξ ^ (-θ) :=
        Real.rpow_le_rpow_of_nonpos (hu₂_pos.trans hξ.1) hξ.2.le (neg_nonpos.mpr hθ_pos.le)
      have hdiv : (1 - θ) * u₁ ^ (-θ) ≤ (u₁ ^ (1 - θ) - u₂ ^ (1 - θ)) / (u₁ - u₂) := by
        rw [← hslope]; exact mul_le_mul_of_nonneg_left hrpow_le hp_pos.le
      rwa [le_div_iff₀ (sub_pos.mpr hu₂₁_lt)] at hdiv

private lemma posSemidef_entry_abs_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {b : ℝ}
    (hA : A.PosSemidef) (hb : (b • (1 : Matrix (Fin m) (Fin m) ℝ) - A).PosSemidef)
    (i j : Fin m) : |A i j| ≤ b := by
  have hdiag : ∀ k, A k k ≤ b := fun k ↦ by
    have hd := hb.diag_nonneg (i := k)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, mul_one, sub_nonneg] at hd; exact hd
  have hquad_pair : ∀ s : ℝ, (Pi.single i (1 : ℝ) + s • Pi.single j 1) ⬝ᵥ
        A *ᵥ (Pi.single i (1 : ℝ) + s • Pi.single j 1) =
      A i i + 2 * s * A i j + s ^ 2 * A j j := fun s ↦ by
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, add_mul, mul_add, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hA.isHermitian.isSymm.apply j i]; ring
  have hp := hA.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + (1 : ℝ) • Pi.single j 1)
  have hm := hA.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + (-1 : ℝ) • Pi.single j 1)
  simp only [star_trivial] at hp hm; rw [hquad_pair 1] at hp; rw [hquad_pair (-1)] at hm
  exact abs_le.mpr ⟨by linarith [hdiag i, hdiag j], by linarith [hdiag i, hdiag j]⟩

private lemma loewner_box_isCompact (n d : ℕ) {w_lo w_hi p_lo p_hi B_box : ℝ}
    (hw_lo : 0 < w_lo) (hp_lo : 0 < p_lo) :
    let K_box : Set (VBAKFEucl n d) :=
      {x | (∀ i j, |(vbakfUnpackWCLM x) i j| ≤ B_box) ∧ (∀ i, |(vbakfUnpackMCLM x) i| ≤ B_box) ∧
           (∀ i j, |(vbakfUnpackPCLM x) i j| ≤ B_box) ∧
           ((vbakfUnpackWCLM x - w_lo • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) ∧
           ((w_hi • (1 : Matrix (Fin d) (Fin d) ℝ) - vbakfUnpackWCLM x).PosSemidef) ∧
           ((vbakfUnpackPCLM x - p_lo • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) ∧
           ((p_hi • (1 : Matrix (Fin n) (Fin n) ℝ) - vbakfUnpackPCLM x).PosSemidef)}
    IsCompact K_box ∧
      ∀ x ∈ K_box, (vbakfUnpackWCLM x).PosDef ∧ (vbakfUnpackPCLM x).PosDef := by
  intro K_box
  have hpsd_closed : ∀ {m : ℕ} (f : VBAKFEucl n d → Matrix (Fin m) (Fin m) ℝ),
      Continuous f → IsClosed {x | (f x).PosSemidef} := fun {m} f hf ↦ by
    have heq : {x | (f x).PosSemidef} =
        (⋂ (i : Fin m) (j : Fin m), {x | f x j i = f x i j}) ∩
        (⋂ (v : Fin m → ℝ), {x | 0 ≤ v ⬝ᵥ (f x *ᵥ v)}) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨fun i j ↦ h.isHermitian.isSymm.apply i j,
          fun v ↦ by simpa [star_trivial] using h.dotProduct_mulVec_nonneg v⟩,
        fun ⟨hs, hq⟩ ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (Matrix.ext fun i j ↦ hs i j) (fun v ↦ by simpa [star_trivial] using hq v)⟩
    rw [heq]; exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (hf.matrix_elem j i) (hf.matrix_elem i j)).inter
      (isClosed_iInter fun v ↦ isClosed_le continuous_const
        (continuous_const.dotProduct (hf.matrix_mulVec continuous_const)))
  have hK_closed : IsClosed K_box := by
    simp only [K_box, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le (vbakfUnpackWCLM.continuous.matrix_elem i j).norm continuous_const).inter ?_
    refine (isClosed_iInter fun i ↦
      isClosed_le ((continuous_apply i).comp vbakfUnpackMCLM.continuous).norm
        continuous_const).inter ?_
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le (vbakfUnpackPCLM.continuous.matrix_elem i j).norm continuous_const).inter ?_
    refine (hpsd_closed _ (vbakfUnpackWCLM.continuous.sub continuous_const)).inter ?_
    refine (hpsd_closed _ (continuous_const.sub vbakfUnpackWCLM.continuous)).inter ?_
    exact (hpsd_closed _ (vbakfUnpackPCLM.continuous.sub continuous_const)).inter
      (hpsd_closed _ (continuous_const.sub vbakfUnpackPCLM.continuous))
  have hK_bdd : Bornology.IsBounded K_box := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt ((Fintype.card (VBAKFIdx n d) : ℝ) * B_box ^ 2), fun x hx ↦ ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg x)]; apply Real.sqrt_le_sqrt; rw [EuclideanSpace.norm_sq_eq]
    calc ∑ idx : VBAKFIdx n d, ‖x idx‖ ^ 2
        ≤ ∑ _idx : VBAKFIdx n d, B_box ^ 2 := by
          refine Finset.sum_le_sum fun idx _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rcases idx with ⟨i, j⟩ | i | ⟨i, j⟩
          · rw [Real.norm_eq_abs, ← vbakfUnpackWCLM_apply x i j]; exact hx.1 i j
          · rw [Real.norm_eq_abs, ← vbakfUnpackMCLM_apply x i]; exact hx.2.1 i
          · rw [Real.norm_eq_abs, ← vbakfUnpackPCLM_apply x i j]; exact hx.2.2.1 i j
      _ = (Fintype.card (VBAKFIdx n d) : ℝ) * B_box ^ 2 := by simp
  refine ⟨Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [show vbakfUnpackWCLM x = w_lo • 1 + (vbakfUnpackWCLM x - w_lo • 1) by abel]
    exact (Matrix.PosDef.one.smul hw_lo).add_posSemidef hx.2.2.2.1
  · rw [show vbakfUnpackPCLM x = p_lo • 1 + (vbakfUnpackPCLM x - p_lo • 1) by abel]
    exact (Matrix.PosDef.one.smul hp_lo).add_posSemidef hx.2.2.2.2.2.1

private lemma lojasiewicz_summable_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x_seq : ℕ → E) (L_E : E → ℝ) (x_inf : E) (c_star : ℝ)
    (ht_anti : Antitone (fun k : ℕ ↦ L_E (x_seq (k + 2))))
    (hc_le : ∀ k : ℕ, c_star ≤ L_E (x_seq (k + 2)))
    (ht_lim : Tendsto (fun k : ℕ ↦ L_E (x_seq (k + 2))) atTop (𝓝 c_star))
    (φ : ℕ → ℕ) (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (fun m : ℕ ↦ x_seq (φ m + 2)) atTop (𝓝 x_inf))
    (κ_x : ℝ) (hκ_x : 0 < κ_x) (hdescent : ∀ k : ℕ,
      L_E (x_seq (k + 3)) + κ_x * dist (x_seq (k + 2)) (x_seq (k + 3)) ^ 2 ≤ L_E (x_seq (k + 2)))
    (C_grad : ℝ) (hC_grad : 0 < C_grad)
    (hgrad : ∀ k : ℕ,
      ‖gradient L_E (x_seq (k + 3))‖ ≤ C_grad * dist (x_seq (k + 2)) (x_seq (k + 3)))
    (r_kl : ℝ) (hr_kl : 0 < r_kl) (μ_kl : ℝ) (hμ_kl : 0 < μ_kl) (β_kl : ℝ)
    (hβ_kl : β_kl ∈ Set.Ioc (1 : ℝ) 2)
    (hkl_ineq : ∀ x ∈ Metric.ball x_inf r_kl, μ_kl * |L_E x - c_star| ≤ ‖gradient L_E x‖ ^ β_kl) :
    Summable (fun k : ℕ ↦ dist (x_seq (k + 2)) (x_seq (k + 3))) := by
  let t_seq : ℕ → ℝ := fun k ↦ L_E (x_seq (k + 2))
  let d_seq : ℕ → ℝ := fun k ↦ dist (x_seq (k + 2)) (x_seq (k + 3))
  have hd_nn : ∀ k, 0 ≤ d_seq k := fun _ ↦ dist_nonneg
  by_cases hhit : ∃ k₀ : ℕ, t_seq k₀ = c_star
  · obtain ⟨k₀, hk₀⟩ := hhit
    have hd0 : ∀ k ≥ k₀, d_seq k = 0 := fun k hk ↦ by
      have hk_eq : t_seq k = c_star := le_antisymm (hk₀ ▸ ht_anti hk) (hc_le k)
      have hk1_eq : t_seq (k + 1) = c_star :=
        le_antisymm (hk₀ ▸ ht_anti (Nat.le_succ_of_le hk)) (hc_le (k + 1))
      have hdes := hdescent k; change t_seq (k + 1) + κ_x * d_seq k ^ 2 ≤ t_seq k at hdes
      rw [hk_eq, hk1_eq] at hdes
      have hsq : d_seq k ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hκ_x
      nlinarith [sq_nonneg (d_seq k)]
    refine summable_of_sum_range_le (c := ∑ k ∈ Finset.range k₀, d_seq k) hd_nn fun N ↦ ?_
    calc ∑ k ∈ Finset.range N, d_seq k
        ≤ ∑ k ∈ Finset.range N ∪ Finset.range k₀, d_seq k :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun k _ _ ↦ hd_nn k
      _ = ∑ k ∈ Finset.range k₀, d_seq k := by
          symm; refine Finset.sum_subset Finset.subset_union_right fun k _ hk2 ↦ ?_
          rw [Finset.mem_range, not_lt] at hk2; exact hd0 k hk2
  · push Not at hhit
    let u : ℕ → ℝ := fun k ↦ t_seq k - c_star
    have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦
      sub_pos.mpr (lt_of_le_of_ne (hc_le k) (Ne.symm (hhit k)))
    have hu_anti : Antitone u := fun a b hab ↦ sub_le_sub_right (ht_anti hab) c_star
    have hu_lim : Tendsto u atTop (𝓝 0) := by simpa [u] using ht_lim.sub_const c_star
    let θ : ℝ := β_kl⁻¹; have hβ_pos : 0 < β_kl := zero_lt_one.trans hβ_kl.1
    have hθ_mem : θ ∈ Set.Ico (1 / 2 : ℝ) 1 :=
      ⟨by dsimp [θ]; rw [le_inv_comm₀ (by norm_num) hβ_pos]; norm_num; exact hβ_kl.2,
       inv_lt_one_of_one_lt₀ hβ_kl.1⟩
    have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ_mem.1
    let p : ℝ := 1 - θ; have hp_pos : 0 < p := sub_pos.mpr hθ_mem.2
    let Φ : ℕ → ℝ := fun k ↦ Real.sqrt (u k) + u k ^ p
    have hΦ_nn : ∀ k, 0 ≤ Φ k := fun k ↦
      add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (hu_pos k).le _)
    have hΦ_lim : Tendsto Φ atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ Real.sqrt (u k)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hu_lim
      have h2 : Tendsto (fun k ↦ u k ^ p) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow hp_pos.ne'] using
          (Real.continuousAt_rpow_const 0 p (Or.inr hp_pos.le)).tendsto.comp hu_lim
      simpa [Φ] using h1.add h2
    let C₁ : ℝ := C_grad / μ_kl ^ θ; have hμθ_pos : 0 < μ_kl ^ θ := Real.rpow_pos_of_pos hμ_kl θ
    have hC₁_pos : 0 < C₁ := div_pos hC_grad hμθ_pos
    let c_step : ℝ := min ((1 - Real.sqrt (1 / 2)) * Real.sqrt κ_x) (p * κ_x / (2 * C₁))
    have hsqrt_half : Real.sqrt (1 / 2 : ℝ) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hc_step : 0 < c_step := lt_min
      (mul_pos (sub_pos.mpr hsqrt_half) (Real.sqrt_pos.mpr hκ_x))
      (div_pos (mul_pos hp_pos hκ_x) (by positivity))
    have hstep_kl : ∀ k : ℕ, x_seq (k + 3) ∈ Metric.ball x_inf r_kl →
        c_step * d_seq k ≤ Φ k - Φ (k + 1) := fun k hx_ball ↦ by
      have hu_sub : κ_x * d_seq k ^ 2 ≤ u k - u (k + 1) := by
        dsimp [u, t_seq, d_seq]; linarith [hdescent k]
      have hsqrt_sub : 0 ≤ Real.sqrt (u k) - Real.sqrt (u (k + 1)) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (hu_anti (Nat.le_succ k)))
      have hrpow_sub : 0 ≤ u k ^ p - u (k + 1) ^ p :=
        sub_nonneg.mpr (Real.rpow_le_rpow (hu_pos (k + 1)).le
          (hu_anti (Nat.le_succ k)) hp_pos.le)
      by_cases hhalf : u (k + 1) ≤ (1 / 2 : ℝ) * u k
      · have hsq1 : Real.sqrt (u (k + 1)) ≤ Real.sqrt (1 / 2) * Real.sqrt (u k) := by
          rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hhalf
        have hsq2 : Real.sqrt κ_x * d_seq k ≤ Real.sqrt (u k) := by
          rw [← Real.sqrt_sq (hd_nn k), ← Real.sqrt_mul hκ_x.le]
          exact Real.sqrt_le_sqrt (by linarith [(hu_pos (k + 1)).le])
        have h1 : (1 - Real.sqrt (1 / 2)) * Real.sqrt κ_x * d_seq k ≤
            Real.sqrt (u k) - Real.sqrt (u (k + 1)) := by nlinarith [sub_pos.mpr hsqrt_half]
        have h2 := mul_le_mul_of_nonneg_right (min_le_left _ _ : c_step ≤ _) (hd_nn k)
        dsimp [Φ]; linarith
      · push Not at hhalf
        rcases eq_or_lt_of_le (hd_nn k) with hd0 | hd_pos
        · rw [← hd0, mul_zero]; dsimp [Φ]; linarith
        · have hkl := hkl_ineq (x_seq (k + 3)) hx_ball; rw [abs_of_pos (hu_pos (k + 1))] at hkl
          have hpow_theta : (μ_kl * u (k + 1)) ^ θ ≤ ((C_grad * d_seq k) ^ β_kl) ^ θ :=
            Real.rpow_le_rpow (mul_nonneg hμ_kl.le (hu_pos (k + 1)).le)
              (hkl.trans (Real.rpow_le_rpow (norm_nonneg _) (hgrad k) hβ_pos.le)) hθ_pos.le
          have hbeta_theta : ((C_grad * d_seq k) ^ β_kl) ^ θ = C_grad * d_seq k := by
            rw [← Real.rpow_mul (mul_nonneg hC_grad.le (hd_nn k))]
            simp [θ, mul_inv_cancel₀ hβ_pos.ne']
          rw [hbeta_theta, Real.mul_rpow hμ_kl.le (hu_pos (k + 1)).le] at hpow_theta
          have hu1_theta : u (k + 1) ^ θ ≤ C₁ * d_seq k := by
            dsimp [C₁]; rw [div_mul_eq_mul_div, le_div_iff₀ hμθ_pos, mul_comm]; exact hpow_theta
          have hu0_theta : u k ^ θ ≤ 2 * C₁ * d_seq k := by
            have h1 : u k ^ θ ≤ (2 * u (k + 1)) ^ θ :=
              Real.rpow_le_rpow (hu_pos k).le (by linarith) hθ_pos.le
            rw [Real.mul_rpow (by norm_num) (hu_pos (k + 1)).le] at h1
            have h2_le : (2 : ℝ) ^ θ ≤ 2 := by
              simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hθ_mem.2.le
            linarith [mul_le_mul h2_le hu1_theta (Real.rpow_nonneg (hu_pos (k + 1)).le _)
              (by norm_num)]
          have hconc := rpow_concave_sub_ge hθ_mem (hu_pos (k + 1)).le (hu_anti (Nat.le_succ k))
          change p * u k ^ (-θ) * (u k - u (k + 1)) ≤ u k ^ p - u (k + 1) ^ p at hconc
          have hinv_le : (2 * C₁ * d_seq k)⁻¹ ≤ u k ^ (-θ) := by
            rw [Real.rpow_neg (hu_pos k).le]
            exact inv_anti₀ (Real.rpow_pos_of_pos (hu_pos k) θ) hu0_theta
          have hprod : p * (2 * C₁ * d_seq k)⁻¹ * (κ_x * d_seq k ^ 2) ≤
              u k ^ p - u (k + 1) ^ p :=
            le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hinv_le hp_pos.le) hu_sub
              (mul_nonneg hκ_x.le (sq_nonneg _))
              (mul_nonneg hp_pos.le (Real.rpow_nonneg (hu_pos k).le _))) hconc
          have h1 : (p * κ_x / (2 * C₁)) * d_seq k ≤ u k ^ p - u (k + 1) ^ p := by
            calc (p * κ_x / (2 * C₁)) * d_seq k
                = p * (2 * C₁ * d_seq k)⁻¹ * (κ_x * d_seq k ^ 2) := by
                  field_simp [hC₁_pos.ne', hd_pos.ne']
              _ ≤ u k ^ p - u (k + 1) ^ p := hprod
          have h2 := mul_le_mul_of_nonneg_right (min_le_right _ _ : c_step ≤ _) (hd_nn k)
          dsimp [Φ]; linarith
    have hd_lim : Tendsto d_seq atTop (𝓝 0) := by
      have hle : ∀ k, ‖d_seq k‖ ≤ Real.sqrt (u k / κ_x) := fun k ↦ by
        rw [Real.norm_of_nonneg (hd_nn k), ← Real.sqrt_sq (hd_nn k)]
        apply Real.sqrt_le_sqrt; rw [le_div_iff₀' hκ_x]; linarith [hdescent k, (hu_pos (k + 1)).le]
      have hlim_rhs : Tendsto (fun k ↦ Real.sqrt (u k / κ_x)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_div, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp (hu_lim.div_const κ_x)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) hle hlim_rhs)
    obtain ⟨m₀, hm₀⟩ := ((((Metric.tendsto_nhds.mp hφ_lim) (r_kl / 4) (by linarith)).and
      ((Metric.tendsto_nhds.mp hd_lim) (r_kl / 4) (by linarith))).and
      ((Metric.tendsto_nhds.mp hΦ_lim) (c_step * (r_kl / 4))
        (mul_pos hc_step (by linarith)))).exists_forall_of_atTop
    let k₀ : ℕ := φ m₀; have hm₀_le : m₀ ≤ k₀ := hφ_mono.id_le m₀
    have hx_k₀ : dist (x_seq (k₀ + 2)) x_inf < r_kl / 4 := (hm₀ m₀ le_rfl).1.1
    have hd_all : ∀ s : ℕ, d_seq (k₀ + s) < r_kl / 4 := fun s ↦ by
      have h := (hm₀ (k₀ + s) (hm₀_le.trans (Nat.le_add_right k₀ s))).1.2
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn (k₀ + s))] at h
    have hΦ_k₀ : Φ k₀ < c_step * (r_kl / 4) := by
      have h := (hm₀ k₀ hm₀_le).2; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hΦ_nn k₀)] at h
    have htrap : ∀ s : ℕ,
        dist (x_seq (k₀ + 2 + s)) x_inf < r_kl / 4 + (Φ k₀ - Φ (k₀ + s)) / c_step := by
      intro s; induction s with
      | zero => simpa only [add_zero, sub_self, zero_div] using hx_k₀
      | succ s ih =>
        have hrem : (Φ k₀ - Φ (k₀ + s)) / c_step < r_kl / 4 :=
          (div_lt_iff₀' hc_step).mpr (lt_of_le_of_lt (sub_le_self _ (hΦ_nn _)) hΦ_k₀)
        have hs_ball : x_seq ((k₀ + s) + 3) ∈ Metric.ball x_inf r_kl := by
          rw [Metric.mem_ball, show (k₀ + s) + 3 = (k₀ + 2 + s) + 1 by omega]
          calc dist (x_seq ((k₀ + 2 + s) + 1)) x_inf
              ≤ dist (x_seq ((k₀ + 2 + s) + 1)) (x_seq (k₀ + 2 + s)) +
                  dist (x_seq (k₀ + 2 + s)) x_inf := dist_triangle _ _ _
            _ = d_seq (k₀ + s) + dist (x_seq (k₀ + 2 + s)) x_inf := by
                rw [dist_comm, show (k₀ + 2 + s) + 1 = (k₀ + s) + 3 by omega,
                  show k₀ + 2 + s = (k₀ + s) + 2 by omega]
            _ < r_kl := by linarith [hd_all s]
        have hd_s : d_seq (k₀ + s) ≤ (Φ (k₀ + s) - Φ (k₀ + s + 1)) / c_step :=
          (le_div_iff₀' hc_step).mpr (hstep_kl (k₀ + s) hs_ball)
        calc dist (x_seq (k₀ + 2 + (s + 1))) x_inf
            ≤ dist (x_seq (k₀ + 2 + (s + 1))) (x_seq (k₀ + 2 + s)) +
                dist (x_seq (k₀ + 2 + s)) x_inf := dist_triangle _ _ _
          _ = d_seq (k₀ + s) + dist (x_seq (k₀ + 2 + s)) x_inf := by
              rw [dist_comm, show k₀ + 2 + (s + 1) = (k₀ + s) + 3 by omega,
                show k₀ + 2 + s = (k₀ + s) + 2 by omega]
          _ < (Φ (k₀ + s) - Φ (k₀ + s + 1)) / c_step +
                (r_kl / 4 + (Φ k₀ - Φ (k₀ + s)) / c_step) := add_lt_add_of_le_of_lt hd_s ih
          _ = r_kl / 4 + (Φ k₀ - Φ (k₀ + (s + 1))) / c_step := by rw [Nat.add_assoc k₀ s 1]; ring
    have hball_all : ∀ s : ℕ, x_seq ((k₀ + s) + 3) ∈ Metric.ball x_inf r_kl := fun s ↦ by
      rw [Metric.mem_ball, show (k₀ + s) + 3 = k₀ + 2 + (s + 1) by omega]
      have hrem : (Φ k₀ - Φ (k₀ + (s + 1))) / c_step < r_kl / 4 :=
        (div_lt_iff₀' hc_step).mpr (lt_of_le_of_lt (sub_le_self _ (hΦ_nn _)) hΦ_k₀)
      linarith [htrap (s + 1)]
    have hsum_tail : Summable (fun s : ℕ ↦ d_seq (s + k₀)) := by
      refine summable_of_sum_range_le (c := Φ k₀ / c_step) (fun s ↦ hd_nn (s + k₀)) fun N ↦ ?_
      have hmul : c_step * ∑ s ∈ Finset.range N, d_seq (s + k₀) ≤ Φ k₀ := by
        rw [Finset.mul_sum]
        calc ∑ s ∈ Finset.range N, c_step * d_seq (s + k₀)
            ≤ ∑ s ∈ Finset.range N, (Φ (k₀ + s) - Φ (k₀ + (s + 1))) := Finset.sum_le_sum fun s _ ↦
              by rw [add_comm s k₀]; exact hstep_kl (k₀ + s) (hball_all s)
          _ = Φ k₀ - Φ (k₀ + N) := by simpa using Finset.sum_range_sub' (fun s ↦ Φ (k₀ + s)) N
          _ ≤ Φ k₀ := sub_le_self _ (hΦ_nn (k₀ + N))
      exact (le_div_iff₀' hc_step).mpr hmul
    exact (summable_nat_add_iff k₀).mp hsum_tail

private lemma vbakfInnerStepRepaired_fixed_of_tendsto {n d : ℕ}
    {P_pred : Matrix (Fin n) (Fin n) ℝ} (hP : P_pred.PosDef) (m_pred : Fin n → ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ) (nuPred nuK : ℝ)
    (SigmaPred : Matrix (Fin d) (Fin d) ℝ)
    {Sigma_star : Matrix (Fin d) (Fin d) ℝ} (hSigma_star_pd : Sigma_star.PosDef)
    (m_star : Fin n → ℝ) (P_star : Matrix (Fin n) (Fin n) ℝ)
    (hSigma_lim : Tendsto (fun j : ℕ ↦ (vbakfInnerIterate
      (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred)
      m_pred P_pred SigmaPred j).Sigma) atTop (𝓝 Sigma_star))
    (hm_lim : Tendsto (fun j : ℕ ↦ (vbakfInnerIterate
      (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred)
      m_pred P_pred SigmaPred j).mean) atTop (𝓝 m_star))
    (hP_lim : Tendsto (fun j : ℕ ↦ (vbakfInnerIterate
      (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred)
      m_pred P_pred SigmaPred j).cov) atTop (𝓝 P_star)) :
    vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
      ⟨Sigma_star, m_star, P_star⟩ = ⟨Sigma_star, m_star, P_star⟩ := by
  let S_fn : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun Sig ↦ H * P_pred * Hᵀ + Sig
  let G_K : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → Matrix (Fin n) (Fin d) ℝ :=
    fun p ↦ P_pred * Hᵀ * p.2
  let G_m : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → (Fin n → ℝ) :=
    fun p ↦ m_pred + G_K p *ᵥ (y - H *ᵥ m_pred)
  let G_P : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun p ↦ P_pred - G_K p * S_fn p.1 * (G_K p)ᵀ
  let G_Sig : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun p ↦ ((nuPred - d - 1) / (nuK - d - 1)) • SigmaPred +
      (1 / (nuK - d - 1)) • (H * G_P p * Hᵀ) +
      (1 / (nuK - d - 1)) • Matrix.vecMulVec (y - H *ᵥ G_m p) (y - H *ᵥ G_m p)
  have hS_star_pd : (S_fn Sigma_star).PosDef := by
    rw [show S_fn Sigma_star = Sigma_star + H * P_pred * Hᵀ by dsimp [S_fn]; rw [add_comm]]
    exact hSigma_star_pd.add_posSemidef (hP.posSemidef.mul_mul_conjTranspose_same H)
  have hSinv_cont : ContinuousAt (fun Sig ↦ (S_fn Sig)⁻¹) Sigma_star :=
    (continuousAt_matrix_inv (S_fn Sigma_star)
      (by simpa [Ring.inverse_eq_inv] using continuousAt_inv₀ hS_star_pd.det_pos.ne')).comp
      (by fun_prop : Continuous S_fn).continuousAt
  have hpair : ContinuousAt (fun Sig ↦ (Sig, (S_fn Sig)⁻¹)) Sigma_star :=
    continuousAt_id.prodMk hSinv_cont
  have hSig_eq : G_Sig (Sigma_star, (S_fn Sigma_star)⁻¹) = Sigma_star :=
    tendsto_nhds_unique (((by fun_prop : Continuous G_Sig).continuousAt.comp hpair).tendsto.comp
      hSigma_lim) (((tendsto_add_atTop_iff_nat 1).mpr hSigma_lim).congr fun j ↦ by
        rw [vbakfInnerIterate_succ, vbakfInnerStepRepaired_def]; rfl)
  have hm_eq : G_m (Sigma_star, (S_fn Sigma_star)⁻¹) = m_star :=
    tendsto_nhds_unique (((by fun_prop : Continuous G_m).continuousAt.comp hpair).tendsto.comp
      hSigma_lim) (((tendsto_add_atTop_iff_nat 1).mpr hm_lim).congr fun j ↦ by
        rw [vbakfInnerIterate_succ, vbakfInnerStepRepaired_def]; rfl)
  have hP_eq : G_P (Sigma_star, (S_fn Sigma_star)⁻¹) = P_star :=
    tendsto_nhds_unique (((by fun_prop : Continuous G_P).continuousAt.comp hpair).tendsto.comp
      hSigma_lim) (((tendsto_add_atTop_iff_nat 1).mpr hP_lim).congr fun j ↦ by
        rw [vbakfInnerIterate_succ, vbakfInnerStepRepaired_def]; rfl)
  rw [vbakfInnerStepRepaired_def]; dsimp only
  simp only [G_Sig, G_P, G_m, G_K, S_fn] at hSig_eq hm_eq hP_eq; rw [hSig_eq, hm_eq, hP_eq]

/-! ### 3. Main Theorem (Theorem 7, `thm:vbak`, Repaired) and Non-Vacuity Witness -/

/-- **Theorem 7 (`thm:vbak`, `Revised_VBAM_corrected.tex:892-896`, repaired)**:
under `P_pred.PosDef`, `SigmaPred.PosDef`, `d + 1 < nuPred`, and `nuK = nuPred + 1`, the VB-AKF
inner fixed-point sequence `(Sigma^{(j)}, m^{(j)}, P^{(j)})` converges as `j → ∞` to a strictly
positive-definite fixed point `(Sigma_*, m_*, P_*)` satisfying uniform upper and lower Loewner
bounds. -/
theorem thm_vbak_repaired {n d : ℕ} {P_pred : Matrix (Fin n) (Fin n) ℝ}
    (hP : P_pred.PosDef) (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) {nuPred nuK : ℝ} (hnu : (d : ℝ) + 1 < nuPred) (hnuK : nuK = nuPred + 1)
    {SigmaPred : Matrix (Fin d) (Fin d) ℝ} (hSigma0 : SigmaPred.PosDef) :
    let step := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
    let st := vbakfInnerIterate step m_pred P_pred SigmaPred
    ∃ (Sigma_star : Matrix (Fin d) (Fin d) ℝ) (m_star : Fin n → ℝ)
      (P_star : Matrix (Fin n) (Fin n) ℝ) (sigma_lo sigma_hi p_lo p_hi : ℝ),
      0 < sigma_lo ∧ sigma_lo ≤ sigma_hi ∧ 0 < p_lo ∧ p_lo ≤ p_hi ∧
      Sigma_star.PosDef ∧
      (Sigma_star - sigma_lo • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      (sigma_hi • (1 : Matrix (Fin d) (Fin d) ℝ) - Sigma_star).PosSemidef ∧
      P_star.PosDef ∧
      (P_star - p_lo • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      (p_hi • (1 : Matrix (Fin n) (Fin n) ℝ) - P_star).PosSemidef ∧
      Tendsto (fun j : ℕ ↦ (st j).Sigma) atTop (𝓝 Sigma_star) ∧
      Tendsto (fun j : ℕ ↦ (st j).mean) atTop (𝓝 m_star) ∧
      Tendsto (fun j : ℕ ↦ (st j).cov) atTop (𝓝 P_star) ∧
      step ⟨Sigma_star, m_star, P_star⟩ = ⟨Sigma_star, m_star, P_star⟩ := by
  dsimp only
  let step := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
  let st := vbakfInnerIterate step m_pred P_pred SigmaPred
  obtain ⟨sigma_lo, sigma_hi, p_lo, p_hi, M_m, hsigma_lo, hsigma_le, hp_lo, hp_le, _,
    hst_pd, hst_sigma_lb, hst_sigma_ub, hst_cov, hst_mean⟩ :=
    vbakfInnerIterate_posDef_and_bounds hP m_pred H y hnu hnuK hSigma0
  have hsigma_hi : 0 < sigma_hi := hsigma_lo.trans_le hsigma_le
  let w_lo : ℝ := sigma_hi⁻¹; let w_hi : ℝ := sigma_lo⁻¹
  have hw_lo : 0 < w_lo := inv_pos.mpr hsigma_hi
  have hw_le : w_lo ≤ w_hi := inv_anti₀ hsigma_lo hsigma_le
  have hw_hi : 0 < w_hi := inv_pos.mpr hsigma_lo
  let W_seq : ℕ → Matrix (Fin d) (Fin d) ℝ := fun j ↦ (st j).Sigma⁻¹
  have hW_bounds : ∀ k : ℕ, (W_seq (k + 2)).PosDef ∧
      (W_seq (k + 2) - w_lo • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      (w_hi • (1 : Matrix (Fin d) (Fin d) ℝ) - W_seq (k + 2)).PosSemidef := fun k ↦ by
    refine ⟨(hst_pd (k + 2)).inv, ?_, ?_⟩
    · have hinv := posDef_inv_sub_inv (hst_pd (k + 2)) (hst_sigma_ub k)
      rwa [inv_smul_one hsigma_hi.ne'] at hinv
    · have hinv := posDef_inv_sub_inv (Matrix.PosDef.one.smul hsigma_lo) (hst_sigma_lb (k + 1))
      rwa [inv_smul_one hsigma_lo.ne'] at hinv
  let x_seq : ℕ → VBAKFEucl n d := fun j ↦ vbakfPack (W_seq j) (st j).mean (st j).cov
  let B_box : ℝ := max w_hi (max M_m p_hi)
  obtain ⟨hK_compact, hK_pd⟩ := loewner_box_isCompact n d hw_lo hp_lo
    (w_hi := w_hi) (p_hi := p_hi) (B_box := B_box)
  set K_box : Set (VBAKFEucl n d) :=
    {x | (∀ i j, |(vbakfUnpackWCLM x) i j| ≤ B_box) ∧ (∀ i, |(vbakfUnpackMCLM x) i| ≤ B_box) ∧
         (∀ i j, |(vbakfUnpackPCLM x) i j| ≤ B_box) ∧
         ((vbakfUnpackWCLM x - w_lo • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) ∧
         ((w_hi • (1 : Matrix (Fin d) (Fin d) ℝ) - vbakfUnpackWCLM x).PosSemidef) ∧
         ((vbakfUnpackPCLM x - p_lo • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) ∧
         ((p_hi • (1 : Matrix (Fin n) (Fin n) ℝ) - vbakfUnpackPCLM x).PosSemidef)}
  have hx_mem_K : ∀ k : ℕ, x_seq (k + 2) ∈ K_box := fun k ↦ by
    simp only [K_box, Set.mem_ofPred_eq, x_seq,
      vbakfUnpackWCLM_pack, vbakfUnpackMCLM_pack, vbakfUnpackPCLM_pack]
    exact ⟨fun i j ↦ (posSemidef_entry_abs_le (hW_bounds k).1.posSemidef
        (hW_bounds k).2.2 i j).trans (le_max_left _ _),
      fun i ↦ (hst_mean (k + 1) i).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun i j ↦ (posSemidef_entry_abs_le (hst_cov (k + 1)).1.posSemidef
        (hst_cov (k + 1)).2.2 i j).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (hW_bounds k).2.1, (hW_bounds k).2.2, (hst_cov (k + 1)).2.1, (hst_cov (k + 1)).2.2⟩
  let L_E : VBAKFEucl n d → ℝ := fun x ↦
    vbakfFreeEnergyVal P_pred m_pred H y nuPred nuK SigmaPred
      (vbakfUnpackWCLM x) (vbakfUnpackMCLM x) (vbakfUnpackPCLM x)
  have hL_an : ∀ x ∈ K_box, AnalyticAt ℝ L_E x := fun x hx ↦
    analyticAt_vbakfFreeEnergy P_pred m_pred H y nuPred nuK SigmaPred
      (hK_pd x hx).1 (hK_pd x hx).2
  let t_seq : ℕ → ℝ := fun k ↦ L_E (x_seq (k + 2))
  obtain ⟨κ_x, hκ_x, hdescent⟩ := vbakf_full_descent hP m_pred H y hnu hnuK hSigma0
    hw_lo hw_le hp_lo hp_le hW_bounds hst_cov
  have ht_anti : Antitone t_seq := antitone_nat_of_succ_le fun k ↦ by
    have hd := hdescent k; nlinarith [sq_nonneg (dist (x_seq (k + 2)) (x_seq (k + 3))), hκ_x]
  have ht_bdd : BddBelow (Set.range t_seq) := by
    obtain ⟨B_L, hBL⟩ := hK_compact.bddBelow_image fun x hx ↦
      (hL_an x hx).continuousAt.continuousWithinAt
    exact ⟨B_L, by rintro _ ⟨k, rfl⟩; exact hBL ⟨x_seq (k + 2), hx_mem_K k, rfl⟩⟩
  let c_star : ℝ := ⨅ k : ℕ, t_seq k
  have hc_le : ∀ k : ℕ, c_star ≤ t_seq k := fun k ↦ ciInf_le ht_bdd k
  have ht_lim : Tendsto t_seq atTop (𝓝 c_star) := tendsto_atTop_ciInf ht_anti ht_bdd
  obtain ⟨x_inf, hx_inf_K, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq fun k ↦ hx_mem_K k
  have hL_xinf : L_E x_inf = c_star := tendsto_nhds_unique
    ((hL_an x_inf hx_inf_K).continuousAt.tendsto.comp hφ_lim) (ht_lim.comp hφ_mono.tendsto_atTop)
  obtain ⟨U_kl, hU_kl, μ_kl, hμ_kl, β_kl, hβ_kl, hkl_ineq⟩ :=
    VariationalAnalysis.exists_lojasiewicz_gradient_ineq_of_analyticAt (hL_an x_inf hx_inf_K)
  rw [hL_xinf] at hkl_ineq
  obtain ⟨r_kl, hr_kl, hball_U⟩ := Metric.mem_nhds_iff.mp hU_kl
  obtain ⟨C_grad, hC_grad, hgrad⟩ := vbakf_grad_bound hP m_pred H y hnu hnuK hSigma0 M_m
    hst_pd (fun j ↦ (hst_cov j).1) hst_mean
  have hsumm_dist : Summable (fun k : ℕ ↦ dist (x_seq (k + 2)) (x_seq (k + 3))) :=
    lojasiewicz_summable_dist x_seq L_E x_inf c_star ht_anti hc_le ht_lim φ hφ_mono hφ_lim
      κ_x hκ_x hdescent C_grad hC_grad hgrad r_kl hr_kl μ_kl hμ_kl β_kl hβ_kl
      (fun x hx ↦ hkl_ineq x (hball_U hx))
  have hx_lim : Tendsto x_seq atTop (𝓝 x_inf) :=
    (tendsto_add_atTop_iff_nat 2).mp (tendsto_nhds_of_cauchySeq_of_subseq
      (cauchySeq_of_summable_dist hsumm_dist) hφ_mono.tendsto_atTop hφ_lim)
  let W_star : Matrix (Fin d) (Fin d) ℝ := vbakfUnpackWCLM x_inf
  let m_star : Fin n → ℝ := vbakfUnpackMCLM x_inf
  let P_star : Matrix (Fin n) (Fin n) ℝ := vbakfUnpackPCLM x_inf
  have hW_star_pd : W_star.PosDef := (hK_pd x_inf hx_inf_K).1
  have hP_star_pd : P_star.PosDef := (hK_pd x_inf hx_inf_K).2
  let Sigma_star : Matrix (Fin d) (Fin d) ℝ := W_star⁻¹
  have hSigma_star_pd : Sigma_star.PosDef := hW_star_pd.inv
  have hSigma_star_lb : (Sigma_star - sigma_lo • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    have hinv := posDef_inv_sub_inv hW_star_pd hx_inf_K.2.2.2.2.1
    simpa [Sigma_star, w_hi, inv_smul_one hw_hi.ne'] using hinv
  have hSigma_star_ub : (sigma_hi • (1 : Matrix (Fin d) (Fin d) ℝ) - Sigma_star).PosSemidef := by
    have hinv := posDef_inv_sub_inv (Matrix.PosDef.one.smul hw_lo) hx_inf_K.2.2.2.1
    simpa [Sigma_star, w_lo, inv_smul_one hw_lo.ne'] using hinv
  have hm_lim : Tendsto (fun j : ℕ ↦ (st j).mean) atTop (𝓝 m_star) :=
    (vbakfUnpackMCLM.continuous.continuousAt.tendsto.comp hx_lim).congr
      fun j ↦ vbakfUnpackMCLM_pack _ _ _
  have hP_lim : Tendsto (fun j : ℕ ↦ (st j).cov) atTop (𝓝 P_star) :=
    (vbakfUnpackPCLM.continuous.continuousAt.tendsto.comp hx_lim).congr
      fun j ↦ vbakfUnpackPCLM_pack _ _ _
  have hSigma_lim : Tendsto (fun j : ℕ ↦ (st j).Sigma) atTop (𝓝 Sigma_star) := by
    have hinv_cont : ContinuousAt Inv.inv W_star :=
      continuousAt_matrix_inv W_star
        (by simpa [Ring.inverse_eq_inv] using continuousAt_inv₀ hW_star_pd.det_pos.ne')
    have hW_inv_lim : Tendsto (fun j : ℕ ↦ (W_seq j)⁻¹) atTop (𝓝 Sigma_star) :=
      hinv_cont.tendsto.comp ((vbakfUnpackWCLM.continuous.continuousAt.tendsto.comp hx_lim).congr
        fun j ↦ vbakfUnpackWCLM_pack _ _ _)
    have hW_eq : (fun j : ℕ ↦ (W_seq j)⁻¹) = (fun j : ℕ ↦ (st j).Sigma) := by
      funext j; let _ := (hst_pd j).isUnit.invertible
      exact Matrix.inv_inv_of_invertible (st j).Sigma
    rwa [hW_eq] at hW_inv_lim
  have hfixed : step ⟨Sigma_star, m_star, P_star⟩ = ⟨Sigma_star, m_star, P_star⟩ :=
    vbakfInnerStepRepaired_fixed_of_tendsto hP m_pred H y nuPred nuK SigmaPred
      hSigma_star_pd m_star P_star hSigma_lim hm_lim hP_lim
  exact ⟨Sigma_star, m_star, P_star, sigma_lo, sigma_hi, p_lo, p_hi,
    hsigma_lo, hsigma_le, hp_lo, hp_le, hSigma_star_pd, hSigma_star_lb, hSigma_star_ub,
    hP_star_pd, hx_inf_K.2.2.2.2.2.1, hx_inf_K.2.2.2.2.2.2, hSigma_lim, hm_lim, hP_lim, hfixed⟩

/-- Non-vacuity witness on `ℝ^2` for `thm_vbak_repaired` with non-scalar prior covariance
`P_pred = diag(1, 2)`, observation matrix `H = 1`, `SigmaPred = 1`, `nuPred = 4`, `nuK = 5`,
`m_pred = 0`, and `y = (1, 0)`. -/
theorem thm_vbak_repaired_nonvacuous_witness :
    let P_pred : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let m_pred : Fin 2 → ℝ := 0
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : Fin 2 → ℝ := ![1, 0]
    let nuPred : ℝ := 4
    let nuK : ℝ := 5
    let SigmaPred : Matrix (Fin 2) (Fin 2) ℝ := 1
    let step := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
    let st := vbakfInnerIterate step m_pred P_pred SigmaPred
    P_pred.PosDef ∧ ((2 : ℕ) : ℝ) + 1 < nuPred ∧ nuK = nuPred + 1 ∧
      SigmaPred.PosDef ∧ P_pred 0 0 ≠ P_pred 1 1 ∧
      ∃ (Sigma_star : Matrix (Fin 2) (Fin 2) ℝ) (m_star : Fin 2 → ℝ)
        (P_star : Matrix (Fin 2) (Fin 2) ℝ) (sigma_lo sigma_hi p_lo p_hi : ℝ),
        0 < sigma_lo ∧ sigma_lo ≤ sigma_hi ∧ 0 < p_lo ∧ p_lo ≤ p_hi ∧
        Sigma_star.PosDef ∧
        (Sigma_star - sigma_lo • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
        (sigma_hi • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Sigma_star).PosSemidef ∧
        P_star.PosDef ∧
        (P_star - p_lo • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
        (p_hi • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P_star).PosSemidef ∧
        Tendsto (fun j : ℕ ↦ (st j).Sigma) atTop (𝓝 Sigma_star) ∧
        Tendsto (fun j : ℕ ↦ (st j).mean) atTop (𝓝 m_star) ∧
        Tendsto (fun j : ℕ ↦ (st j).cov) atTop (𝓝 P_star) ∧
        step ⟨Sigma_star, m_star, P_star⟩ = ⟨Sigma_star, m_star, P_star⟩ := by
  dsimp only
  let P_pred : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hP : P_pred.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hnu : ((2 : ℕ) : ℝ) + 1 < (4 : ℝ) := by norm_num
  have hnuK : (5 : ℝ) = 4 + 1 := by norm_num
  have hSigma0 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hnonscalar : P_pred 0 0 ≠ P_pred 1 1 := by norm_num [P_pred]
  exact ⟨hP, hnu, hnuK, hSigma0, hnonscalar, thm_vbak_repaired hP 0 1 ![1, 0] hnu hnuK hSigma0⟩

end Papers.arxiv_1308_5875
