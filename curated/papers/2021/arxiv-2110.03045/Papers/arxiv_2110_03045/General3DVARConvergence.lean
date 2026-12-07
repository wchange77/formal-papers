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

public import Papers.arxiv_2110_03045.General3DVAR

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# General Infinite-Dimensional 3DVAR Variance and MSE Bounds (`Proposition 4.2`, `Theorem 1.6`)

Continuation of `Papers.arxiv_2110_03045.General3DVAR` establishing the expected squared
variance decay (`Proposition 4.2`) and unconditional mean-square
error convergence (`Theorem 1.6`) for iterate-averaged 3DVAR under
`Assumption 1`.

## Main declarations

* `Papers.arxiv_2110_03045.AssumptionOne.threeDVarVarTermCyl`: cylindrical white-noise
  variance term $\bar{I}_n^{\mathrm{var}}$ from Lemma 2.7 (`\eqref{e:var2}`).
* `Papers.arxiv_2110_03045.AssumptionOne.iterateAvgThreeDVarErrorCyl`: cylindrical white-noise
  iterate-averaged 3DVAR estimation error $\bar{v}_n = \bar{I}_n^{\mathrm{var}} +
  \bar{I}_n^{\mathrm{bias}}$ from Corollary 2.6.
* `Papers.arxiv_2110_03045.AssumptionOne.general3DVar_var_mse_le`: Proposition 4.2, bounding
  $\mathbb{E}[\|\bar{I}_n^{\mathrm{var}}\|_t^2] \le 4 C^2 (\gamma^2/\alpha)
  \mathrm{Tr}(\Sigma^{t + 1 - \tau_{\mathrm{v}}(1 + \nu)}) (n/\alpha)^{-\tau_{\mathrm{v}}}$.
* `AssumptionOne.general3DVar_mse_le`: Theorem 1.6, combining Proposition 4.1 and Proposition
  4.2 via Corollary 2.6
  (`iterateAvg_threeDVarErrorSeq_eq`) to bound $\mathbb{E}[\|\bar{u}_n - u^\dagger\|_t^2]$.

## Source correspondence

Corresponds to Proposition 4.2 (`\label{p:generalvariance}`, lines 794--832) and Theorem 1.6
(`\label{t:msegeneral1}`, lines 323--337 and 835--837) of `main.tex`
(`arXiv:2110.03045`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_03045

section General3DVARConvergence

namespace AssumptionOne

variable {ιX X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {bX : HilbertBasis ιX ℝ X} {σ : ιX → ℝ} {A : X →L[ℝ] Y}
  {α γ C ν s : ℝ} {u₀ u_true : X}

/-- Cylindrical white-noise variance term $\bar{I}_n^{\mathrm{var}}$ from Lemma 2.7
(`\eqref{e:var2}`):
$$\bar{I}_n^{\mathrm{var}}(\omega) =
  \frac{1}{n} \sum_{j=0}^{n-1}
  \left(\Sigma^{1/2} q_{n - j, \alpha}(B^* B) B^* \xi_{j+1}\right)(\omega).$$ -/
noncomputable def threeDVarVarTermCyl (h : AssumptionOne bX σ A α γ C ν s u₀ u_true)
    {ιY Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (bY : HilbertBasis ιY ℝ Y)
    (ξ : ℕ → ιY → Ω → ℝ) (n : ℕ) (ω : Ω) : X :=
  ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n,
    whiteNoiseApply P bY
      (h.covSqrtOp.comp
        ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg (n - j) α h.alpha_pos).comp
          h.whitenedOp.adjoint))
      ξ (j + 1) ω

/-- Cylindrical white-noise iterate-averaged 3DVAR estimation error
$\bar{v}_n(\omega) = \bar{I}_n^{\mathrm{var}}(\omega) + \bar{I}_n^{\mathrm{bias}}$
from Corollary 2.6. -/
noncomputable def iterateAvgThreeDVarErrorCyl (h : AssumptionOne bX σ A α γ C ν s u₀ u_true)
    {ιY Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (bY : HilbertBasis ιY ℝ Y)
    (ξ : ℕ → ιY → Ω → ℝ) (n : ℕ) (ω : Ω) : X :=
  h.threeDVarVarTermCyl P bY ξ n ω +
    threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n

/-- Finite-dimensional specialization: when `ιY` is finite, `threeDVarVarTermCyl` agrees almost
surely with `threeDVarVarTerm` applied to the $Y$-valued white-noise process
$\eta_k(\omega) = \sum_m \xi_{k,m}(\omega) b_{Y,m}$. -/
theorem threeDVarVarTermCyl_eq_of_fintype (h : AssumptionOne bX σ A α γ C ν s u₀ u_true)
    {ιY Ω : Type*} [Fintype ιY] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bY : HilbertBasis ιY ℝ Y) {ξ : ℕ → ιY → Ω → ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    (n : ℕ) :
    h.threeDVarVarTermCyl P bY ξ n =ᵐ[P]
      fun ω ↦ threeDVarVarTerm h.threeDVarGain.toLinearMap A.toLinearMap
        (fun k ↦ ∑ m : ιY, ξ k m ω • bY m) n := by
  have hall :
      ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n,
        whiteNoiseApply P bY
            (h.covSqrtOp.comp
              ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg (n - j) α
                h.alpha_pos).comp h.whitenedOp.adjoint))
            ξ (j + 1) ω =
          (h.covSqrtOp.comp
            ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg (n - j) α
              h.alpha_pos).comp h.whitenedOp.adjoint))
            (∑ m : ιY, ξ (j + 1) m ω • bY m) :=
    (eventually_all_finset (Finset.range n)).mpr fun j _ ↦
      whiteNoiseApply_eq_apply_of_fintype hξ bY _ (j + 1)
  filter_upwards [hall] with ω hω
  rw [h.threeDVarVarTerm_eq (fun k ↦ ∑ m : ιY, ξ k m ω • bY m) n, threeDVarVarTermCyl]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simpa only [ContinuousLinearMap.comp_apply] using hω j hj

/-- Finite-dimensional specialization: when `ιY` is finite and `1 ≤ n`,
`iterateAvgThreeDVarErrorCyl` agrees almost surely with
`iterateAvg (threeDVarSeq ...) n - u_true`. -/
theorem iterateAvgThreeDVarErrorCyl_eq_of_fintype (h : AssumptionOne bX σ A α γ C ν s u₀ u_true)
    {ιY Ω : Type*} [Fintype ιY] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bY : HilbertBasis ιY ℝ Y) {ξ : ℕ → ιY → Ω → ℝ} (hξ : IsCylindricalWhiteNoise ξ γ P)
    {n : ℕ} (hn : 1 ≤ n) :
    h.iterateAvgThreeDVarErrorCyl P bY ξ n =ᵐ[P]
      fun ω ↦ iterateAvg
        (threeDVarSeq h.threeDVarGain.toLinearMap A.toLinearMap u₀
          (fun k ↦ A u_true + ∑ m : ιY, ξ k m ω • bY m)) n - u_true := by
  filter_upwards [h.threeDVarVarTermCyl_eq_of_fintype bY hξ n] with ω hω
  rw [iterateAvgThreeDVarErrorCyl, hω]
  have h1 := iterateAvg_threeDVarErrorSeq_eq h.threeDVarGain.toLinearMap A.toLinearMap
    u₀ u_true (fun k ↦ ∑ m : ιY, ξ k m ω • bY m) n
  have hsub :
      iterateAvg
          (fun k ↦ threeDVarSeq h.threeDVarGain.toLinearMap A.toLinearMap u₀
            (fun j ↦ A.toLinearMap u_true + ∑ m : ιY, ξ j m ω • bY m) k - u_true) n =
        iterateAvg
          (threeDVarSeq h.threeDVarGain.toLinearMap A.toLinearMap u₀
            (fun j ↦ A u_true + ∑ m : ιY, ξ j m ω • bY m)) n - u_true := by
    simp only [iterateAvg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      smul_sub]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Nat.cast_smul_eq_nsmul ℝ n u_true, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
    rfl
  rw [← hsub, h1, add_comm]

private lemma summable_gram_whiteNoise_sq
    (h : AssumptionOne bX σ A α γ C ν s u₀ u_true)
    {ιY : Type*} (bY : HilbertBasis ιY ℝ Y)
    {r_exp : ℝ} (hr0 : 0 ≤ r_exp) (j : ℕ) :
    Summable fun m : ιY ↦
      ‖((rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma ((r_exp + 1) / 2)
          (by linarith)).comp
        ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α h.alpha_pos).comp
          h.whitenedOp.adjoint)) (bY m)‖ ^ 2 := by
  have hα_pos : 0 < α := h.alpha_pos
  let sigmaR : X →L[ℝ] X :=
    rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma ((r_exp + 1) / 2) (by linarith)
  let M_j : X →L[ℝ] X :=
    sigmaR.comp (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos)
  have hM_adj : M_j.adjoint =
      (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos).comp sigmaR := by
    have hSigma_sa : IsSelfAdjoint sigmaR := by
      dsimp only [sigmaR, rpowOp_def]
      exact bX.isSelfAdjoint_diagonalCLM _ _
    have hq_sa : IsSelfAdjoint
        (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos) := by
      dsimp only [qFilterOp_def]
      exact h.gramEigenbasis.isSelfAdjoint_diagonalCLM _ _
    ext u
    apply ext_inner_left ℝ
    intro w
    simp only [M_j, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [← ContinuousLinearMap.adjoint_inner_right sigmaR, hSigma_sa.adjoint_eq,
      ← ContinuousLinearMap.adjoint_inner_right
        (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos),
      hq_sa.adjoint_eq]
  have hterm : ∀ (m : ιY) (i : ιX),
      ‖⟪bX i, M_j (h.whitenedOp.adjoint (bY m))⟫‖ ^ 2 =
        ‖⟪bY m, h.whitenedOp (M_j.adjoint (bX i))⟫‖ ^ 2 := fun m i ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left M_j,
      ← ContinuousLinearMap.adjoint_inner_left h.whitenedOp,
      real_inner_comm (h.whitenedOp.adjoint (bY m))]
  have henn :
      (∑' m : ιY, ENNReal.ofReal (‖M_j (h.whitenedOp.adjoint (bY m))‖ ^ 2)) =
        ∑' i : ιX, ENNReal.ofReal (‖h.whitenedOp (M_j.adjoint (bX i))‖ ^ 2) := by
    calc
      (∑' m : ιY, ENNReal.ofReal (‖M_j (h.whitenedOp.adjoint (bY m))‖ ^ 2))
          = ∑' m : ιY, ∑' i : ιX,
              ENNReal.ofReal (‖⟪bX i, M_j (h.whitenedOp.adjoint (bY m))⟫‖ ^ 2) := by
            refine tsum_congr fun m ↦ ?_
            rw [← bX.tsum_norm_sq_inner (M_j (h.whitenedOp.adjoint (bY m))),
              ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
                (bX.summable_norm_sq_inner _)]
      _ = ∑' i : ιX, ∑' m : ιY,
            ENNReal.ofReal (‖⟪bY m, h.whitenedOp (M_j.adjoint (bX i))⟫‖ ^ 2) := by
          rw [tsum_comm]
          refine tsum_congr fun i ↦ tsum_congr fun m ↦ ?_
          rw [hterm m i]
      _ = ∑' i : ιX, ENNReal.ofReal (‖h.whitenedOp (M_j.adjoint (bX i))‖ ^ 2) := by
          refine tsum_congr fun i ↦ ?_
          rw [← bY.tsum_norm_sq_inner (h.whitenedOp (M_j.adjoint (bX i))),
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
              (bY.summable_norm_sq_inner _)]
  have hrhs_summ : Summable fun i : ιX ↦ ‖h.whitenedOp (M_j.adjoint (bX i))‖ ^ 2 := by
    have hterm_i : ∀ i : ιX,
        ‖h.whitenedOp (M_j.adjoint (bX i))‖ ^ 2 =
          (σ i) ^ (r_exp + 1) *
            ‖h.whitenedOp
              ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos)
                (bX i))‖ ^ 2 := fun i ↦ by
      rw [hM_adj, ContinuousLinearMap.comp_apply]
      have hSigma_bi : sigmaR (bX i) = ((σ i) ^ ((r_exp + 1) / 2)) • bX i := by
        dsimp only [sigmaR, rpowOp_def]
        rw [bX.diagonalCLM_basis]
      rw [hSigma_bi, map_smul, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (h.sigma_pos i).le _), mul_pow,
        ← Real.rpow_natCast ((σ i) ^ _) 2, Nat.cast_ofNat, ← Real.rpow_mul (h.sigma_pos i).le]
      congr 2
      ring
    simp_rw [hterm_i]
    have hsig_r1 : Summable fun i : ιX ↦ (σ i) ^ (r_exp + 1) := by
      let Λσ : ℝ := max 1 h.traceSigma
      have hΛ1 : 1 ≤ Λσ := le_max_left 1 h.traceSigma
      have hσ_le : ∀ i, σ i ≤ Λσ := fun i ↦
        (h.sigma_le_traceSigma i).trans (le_max_right 1 h.traceSigma)
      refine Summable.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (h.sigma_pos i).le _)
        (fun i ↦ ?_) (h.sigma_summable.mul_left (Λσ ^ r_exp))
      have hsplit : (σ i) ^ (r_exp + 1) = (σ i) ^ r_exp * σ i := by
        rw [Real.rpow_add (h.sigma_pos i), Real.rpow_one]
      rw [hsplit, mul_comm (σ i ^ r_exp), mul_comm (Λσ ^ r_exp)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (h.sigma_pos i).le (hσ_le i) hr0) (h.sigma_pos i).le
    exact summable_mul_norm_sq_of_summable bX (fun i ↦ Real.rpow_nonneg (h.sigma_pos i).le _)
      hsig_r1 (h.whitenedOp.comp
        (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos))
  refine summable_of_sum_le
    (c := ∑' i : ιX, ‖h.whitenedOp (M_j.adjoint (bX i))‖ ^ 2)
    (fun _ ↦ sq_nonneg _) fun s ↦ ?_
  have hs_le :
      ENNReal.ofReal (∑ m ∈ s, ‖M_j (h.whitenedOp.adjoint (bY m))‖ ^ 2) ≤
        ENNReal.ofReal (∑' i : ιX, ‖h.whitenedOp (M_j.adjoint (bX i))‖ ^ 2) := by
    calc
      ENNReal.ofReal (∑ m ∈ s, ‖M_j (h.whitenedOp.adjoint (bY m))‖ ^ 2)
          = ∑ m ∈ s, ENNReal.ofReal (‖M_j (h.whitenedOp.adjoint (bY m))‖ ^ 2) :=
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)
      _ ≤ ∑' m : ιY, ENNReal.ofReal (‖M_j (h.whitenedOp.adjoint (bY m))‖ ^ 2) :=
            sum_le_tsum s
      _ = ∑' i : ιX, ENNReal.ofReal (‖h.whitenedOp (M_j.adjoint (bX i))‖ ^ 2) := henn
      _ = ENNReal.ofReal (∑' i : ιX, ‖h.whitenedOp (M_j.adjoint (bX i))‖ ^ 2) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hrhs_summ).symm
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _)).mp hs_le

/-- **Proposition 4.2**: under `Assumption 1`, for $t \ge 0$,
$\tau_{\mathrm{v}} \in [0, 1]$, and $\Sigma^{t + 1 - \tau_{\mathrm{v}}(1 + \nu)}$ trace class,
$$\mathbb{E}\left[\|\bar{I}_n^{\mathrm{var}}\|_t^2\right] \le
  4 C^2 \frac{\gamma^2}{\alpha} \mathrm{Tr}\left(\Sigma^{t + 1 - \tau_{\mathrm{v}}(1 + \nu)}\right)
  \left(\frac{n}{\alpha}\right)^{-\tau_{\mathrm{v}}}.$$ -/
theorem general3DVar_var_mse_le
    (h : AssumptionOne bX σ A α γ C ν s u₀ u_true)
    {t : ℝ} (ht0 : 0 ≤ t)
    {τv : ℝ} (hτv0 : 0 ≤ τv) (hτv1 : τv ≤ 1)
    (htrace : Summable fun i ↦ (σ i) ^ (t + 1 - τv * (1 + ν)))
    {ιY Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bY : HilbertBasis ιY ℝ Y) {ξ : ℕ → ιY → Ω → ℝ}
    (hξ : IsCylindricalWhiteNoise ξ γ P)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, bX.hilbertScaleNorm σ (t / 2) (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2 ∂P ≤
      4 * C ^ 2 * (γ ^ 2 / α) * (∑' i, (σ i) ^ (t + 1 - τv * (1 + ν))) *
        ((n : ℝ) / α) ^ (-τv) := by
  have hC_pos : 0 < C := zero_lt_one.trans h.C_gt_one
  have hα_pos : 0 < α := h.alpha_pos
  have hν_pos : 0 < ν := h.nu_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let sigmaHalfT : X →L[ℝ] X :=
    rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (t / 2) (by linarith)
  let sigmaHalfT1 : X →L[ℝ] X :=
    rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma ((t + 1) / 2) (by linarith)
  have hSigma_comp : sigmaHalfT.comp h.covSqrtOp = sigmaHalfT1 := by
    dsimp only [sigmaHalfT, sigmaHalfT1, covSqrtOp_def]
    have hc := rpowOp_comp_rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma
      (p := t / 2) (q := 1 / 2) (by linarith) (by norm_num)
    rw [hc]
    congr 1
    ring
  let K_raw : ℕ → (Y →L[ℝ] X) := fun m ↦
    h.covSqrtOp.comp
      ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg m α hα_pos).comp
        h.whitenedOp.adjoint)
  let L : ℕ → (Y →L[ℝ] X) := fun k ↦
    ((n : ℝ)⁻¹) • (sigmaHalfT1.comp
      ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg (n - k + 1) α hα_pos).comp
        h.whitenedOp.adjoint))
  have hK_raw_summ : ∀ m : ℕ, Summable fun r : ιY ↦ ‖K_raw m (bY r)‖ ^ 2 := by
    intro m
    have h0 := h.summable_gram_whiteNoise_sq bY (r_exp := 0) le_rfl m
    have hcov_eq :
        rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (((0 : ℝ) + 1) / 2)
          (by linarith) = h.covSqrtOp := by
      dsimp only [covSqrtOp_def]
      congr 1
      norm_num
    simpa only [K_raw, hcov_eq] using h0
  have hL_summ : ∀ k ∈ Finset.Icc 1 n, Summable fun r : ιY ↦ ‖L k (bY r)‖ ^ 2 := by
    intro k _
    have ht_summ := h.summable_gram_whiteNoise_sq bY ht0 (n - k + 1)
    refine (ht_summ.mul_left (((n : ℝ)⁻¹) ^ 2)).congr fun r ↦ ?_
    simp only [L, sigmaHalfT1, smul_apply, ContinuousLinearMap.comp_apply,
      norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
  have hae_var :
      (fun ω ↦ bX.hilbertScaleNorm σ (t / 2) (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2) =ᵐ[P]
        fun ω ↦ ‖∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω‖ ^ 2 := by
    have hall :
        ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n,
          (((n : ℝ)⁻¹) • sigmaHalfT) (whiteNoiseApply P bY (K_raw (n - j)) ξ (j + 1) ω) =
            whiteNoiseApply P bY ((((n : ℝ)⁻¹) • sigmaHalfT).comp (K_raw (n - j))) ξ (j + 1) ω :=
      (eventually_all_finset (Finset.range n)).mpr fun j _ ↦
        whiteNoiseApply_comp_ae hξ bY (hK_raw_summ (n - j)) (((n : ℝ)⁻¹) • sigmaHalfT) (j + 1)
    filter_upwards [hall] with ω hω
    rw [hilbertScaleNorm_eq_norm_rpowOp bX σ (fun i ↦ (h.sigma_pos i).le)
      h.bddAbove_abs_sigma (by linarith)]
    congr 2
    have hcomp_eq : ∀ j ∈ Finset.range n,
        (((n : ℝ)⁻¹) • sigmaHalfT).comp (K_raw (n - j)) = L (j + 1) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hsub : n - (j + 1) + 1 = n - j := by omega
      ext y
      simp only [K_raw, L, smul_apply, ContinuousLinearMap.comp_apply, hsub]
      rw [← ContinuousLinearMap.comp_apply sigmaHalfT, hSigma_comp]
    calc
      sigmaHalfT (h.threeDVarVarTermCyl P bY ξ n ω)
          = ∑ j ∈ Finset.range n,
              (((n : ℝ)⁻¹) • sigmaHalfT)
                (whiteNoiseApply P bY (K_raw (n - j)) ξ (j + 1) ω) := by
            simp only [threeDVarVarTermCyl, K_raw, map_smul, map_sum, Finset.smul_sum, smul_apply]
      _ = ∑ j ∈ Finset.range n, whiteNoiseApply P bY (L (j + 1)) ξ (j + 1) ω := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [hω j hj, hcomp_eq j hj]
      _ = ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω := by
            refine Finset.sum_nbij (fun j ↦ j + 1) ?_ ?_ ?_ ?_
            · intro j hj
              have hj' := Finset.mem_range.mp hj
              simp only [Finset.mem_Icc]
              omega
            · intro j₁ _ j₂ _ heq
              dsimp only at heq
              omega
            · intro k hk
              rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
              refine ⟨k - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
            · intro _ _
              rfl
  rw [integral_congr_ae hae_var, integral_norm_sq_sum_whiteNoiseApply hξ bY L n hL_summ]
  let M_op : ℕ → (X →L[ℝ] X) := fun j ↦
    sigmaHalfT1.comp (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos)
  have hM_adj : ∀ j : ℕ, (M_op j).adjoint =
      (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos).comp
        sigmaHalfT1 := by
    intro j
    have hSigma_sa : IsSelfAdjoint sigmaHalfT1 := by
      dsimp only [sigmaHalfT1, rpowOp_def]
      exact bX.isSelfAdjoint_diagonalCLM _ _
    have hq_sa : IsSelfAdjoint
        (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos) := by
      dsimp only [qFilterOp_def]
      exact h.gramEigenbasis.isSelfAdjoint_diagonalCLM _ _
    ext u
    apply ext_inner_left ℝ
    intro w
    simp only [M_op, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [← ContinuousLinearMap.adjoint_inner_right sigmaHalfT1, hSigma_sa.adjoint_eq,
      ← ContinuousLinearMap.adjoint_inner_right
        (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos),
      hq_sa.adjoint_eq]
  have hHS_swap : ∀ j : ℕ,
      (∑' m : ιY, ‖M_op j (h.whitenedOp.adjoint (bY m))‖ ^ 2) =
        ∑' i : ιX, ‖h.whitenedOp ((M_op j).adjoint (bX i))‖ ^ 2 := by
    intro j
    have hterm : ∀ (m : ιY) (i : ιX),
        ‖⟪bX i, M_op j (h.whitenedOp.adjoint (bY m))⟫‖ ^ 2 =
          ‖⟪bY m, h.whitenedOp ((M_op j).adjoint (bX i))⟫‖ ^ 2 := fun m i ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left (M_op j),
        ← ContinuousLinearMap.adjoint_inner_left h.whitenedOp,
        real_inner_comm (h.whitenedOp.adjoint (bY m))]
    have henn :
        (∑' m : ιY, ENNReal.ofReal (‖M_op j (h.whitenedOp.adjoint (bY m))‖ ^ 2)) =
          ∑' i : ιX, ENNReal.ofReal (‖h.whitenedOp ((M_op j).adjoint (bX i))‖ ^ 2) := by
      calc
        (∑' m : ιY, ENNReal.ofReal (‖M_op j (h.whitenedOp.adjoint (bY m))‖ ^ 2))
            = ∑' m : ιY, ∑' i : ιX,
                ENNReal.ofReal (‖⟪bX i, M_op j (h.whitenedOp.adjoint (bY m))⟫‖ ^ 2) := by
              refine tsum_congr fun m ↦ ?_
              rw [← bX.tsum_norm_sq_inner (M_op j (h.whitenedOp.adjoint (bY m))),
                ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
                  (bX.summable_norm_sq_inner _)]
        _ = ∑' i : ιX, ∑' m : ιY,
              ENNReal.ofReal (‖⟪bY m, h.whitenedOp ((M_op j).adjoint (bX i))⟫‖ ^ 2) := by
            rw [tsum_comm]
            refine tsum_congr fun i ↦ tsum_congr fun m ↦ ?_
            rw [hterm m i]
        _ = ∑' i : ιX, ENNReal.ofReal (‖h.whitenedOp ((M_op j).adjoint (bX i))‖ ^ 2) := by
            refine tsum_congr fun i ↦ ?_
            rw [← bY.tsum_norm_sq_inner (h.whitenedOp ((M_op j).adjoint (bX i))),
              ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
                (bY.summable_norm_sq_inner _)]
    have hrhs_summ : Summable fun i : ιX ↦ ‖h.whitenedOp ((M_op j).adjoint (bX i))‖ ^ 2 := by
      have hterm_i : ∀ i : ιX,
          ‖h.whitenedOp ((M_op j).adjoint (bX i))‖ ^ 2 =
            (σ i) ^ (t + 1) *
              ‖h.whitenedOp
                ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos)
                  (bX i))‖ ^ 2 := fun i ↦ by
        rw [hM_adj j, ContinuousLinearMap.comp_apply]
        have hSigma_bi : sigmaHalfT1 (bX i) = ((σ i) ^ ((t + 1) / 2)) • bX i := by
          dsimp only [sigmaHalfT1, rpowOp_def]
          rw [bX.diagonalCLM_basis]
        rw [hSigma_bi, map_smul, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (h.sigma_pos i).le _), mul_pow,
          ← Real.rpow_natCast ((σ i) ^ _) 2, Nat.cast_ofNat, ← Real.rpow_mul (h.sigma_pos i).le]
        congr 2
        ring
      simp_rw [hterm_i]
      have hsig_t1 : Summable fun i : ιX ↦ (σ i) ^ (t + 1) := by
        let Λσ : ℝ := max 1 h.traceSigma
        have hΛ1 : 1 ≤ Λσ := le_max_left 1 h.traceSigma
        have hσ_le : ∀ i, σ i ≤ Λσ := fun i ↦
          (h.sigma_le_traceSigma i).trans (le_max_right 1 h.traceSigma)
        refine Summable.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (h.sigma_pos i).le _)
          (fun i ↦ ?_) (h.sigma_summable.mul_left (Λσ ^ t))
        have hsplit : (σ i) ^ (t + 1) = (σ i) ^ t * σ i := by
          rw [Real.rpow_add (h.sigma_pos i), Real.rpow_one]
        rw [hsplit, mul_comm (σ i ^ t), mul_comm (Λσ ^ t)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (h.sigma_pos i).le (hσ_le i) ht0) (h.sigma_pos i).le
      exact summable_mul_norm_sq_of_summable bX (fun i ↦ Real.rpow_nonneg (h.sigma_pos i).le _)
        hsig_t1 (h.whitenedOp.comp
          (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos))
    have hlhs_summ : Summable fun m : ιY ↦ ‖M_op j (h.whitenedOp.adjoint (bY m))‖ ^ 2 := by
      simpa only [M_op, sigmaHalfT1, ContinuousLinearMap.comp_apply] using
        h.summable_gram_whiteNoise_sq bY ht0 j
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hlhs_summ,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hrhs_summ]
    exact henn
  have htrace_step : ∀ {j : ℕ}, 1 ≤ j →
      (∑' i : ιX, ‖h.whitenedOp ((M_op j).adjoint (bX i))‖ ^ 2) ≤
        C ^ 2 * ((j : ℝ) / α) ^ (1 - τv) * (∑' i, (σ i) ^ (t + 1 - τv * (1 + ν))) := by
    intro j hj
    let sigmaTau : X →L[ℝ] X :=
      rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma
        (τv * (1 + ν) / 2) (by positivity)
    let T_j : X →L[ℝ] Y :=
      h.whitenedOp.comp
        ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos).comp sigmaTau)
    have hterm_eq : ∀ i : ιX,
        ‖h.whitenedOp ((M_op j).adjoint (bX i))‖ ^ 2 =
          (σ i) ^ (t + 1 - τv * (1 + ν)) * ‖T_j (bX i)‖ ^ 2 := fun i ↦ by
      rw [hM_adj j, ContinuousLinearMap.comp_apply]
      have hSigma1 : sigmaHalfT1 (bX i) = ((σ i) ^ ((t + 1) / 2)) • bX i := by
        dsimp only [sigmaHalfT1, rpowOp_def]; rw [bX.diagonalCLM_basis]
      have hSigma2 : sigmaTau (bX i) = ((σ i) ^ (τv * (1 + ν) / 2)) • bX i := by
        dsimp only [sigmaTau, rpowOp_def]; rw [bX.diagonalCLM_basis]
      simp only [T_j, ContinuousLinearMap.comp_apply, hSigma1, hSigma2, map_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (h.sigma_pos i).le _), mul_pow,
        ← mul_assoc]
      congr 2
      rw [← Real.rpow_natCast ((σ i) ^ _) 2, ← Real.rpow_natCast ((σ i) ^ _) 2,
        Nat.cast_ofNat, ← Real.rpow_mul (h.sigma_pos i).le,
        ← Real.rpow_mul (h.sigma_pos i).le, ← Real.rpow_add (h.sigma_pos i)]
      congr 1
      ring
    simp_rw [hterm_eq]
    have hT_norm : ‖T_j‖ ≤ C * ((j : ℝ) / α) ^ ((1 - τv) / 2) := by
      refine ContinuousLinearMap.opNorm_le_bound T_j (by positivity) fun x ↦ ?_
      let z : X := sigmaTau x
      have hz_scale : bX.MemHilbertScale σ (-τv * (1 + ν) / 2) z ∧
          bX.hilbertScaleNorm σ (-τv * (1 + ν) / 2) z = ‖x‖ := by
        have hterm : (fun i ↦ (σ i) ^ (2 * (-τv * (1 + ν) / 2)) * (bX.repr z i) ^ 2) =
            fun i ↦ ‖⟪bX i, x⟫‖ ^ 2 := by
          ext i
          dsimp only [z, sigmaTau, rpowOp_def]
          rw [HilbertBasis.repr_diagonalCLM_apply, ← bX.repr_apply_apply, Real.norm_eq_abs,
            sq_abs, mul_pow, ← Real.rpow_natCast ((σ i) ^ _) 2, Nat.cast_ofNat,
            ← Real.rpow_mul (h.sigma_pos i).le, ← mul_assoc, ← Real.rpow_add (h.sigma_pos i)]
          have hexp0 : 2 * (-τv * (1 + ν) / 2) + τv * (1 + ν) / 2 * 2 = 0 := by ring
          rw [hexp0, Real.rpow_zero, one_mul]
        refine ⟨?_, ?_⟩
        · rw [HilbertBasis.memHilbertScale_def, hterm]
          exact bX.summable_norm_sq_inner x
        · rw [HilbertBasis.hilbertScaleNorm_def, hterm, bX.tsum_norm_sq_inner x,
            Real.sqrt_sq (norm_nonneg x)]
      obtain ⟨hmem_eq, _, hnorm_hi⟩ := h.hilbertScale_equiv (θ := -τv) (by linarith) (by linarith)
      have hdiv_eq : -τv * (1 + ν) / 2 = (-τv) * (1 + ν) / 2 := by ring
      have hz_B_mem : h.gramEigenbasis.MemHilbertScale h.gramEigval ((-τv) / 2) z := by
        rw [← hmem_eq, ← hdiv_eq]
        exact hz_scale.1
      have hw_summ : Summable fun m ↦
          ((h.gramEigval m) ^ ((-τv) / 2) * h.gramEigenbasis.repr z m) ^ 2 := by
        refine hz_B_mem.congr fun m ↦ ?_
        rw [mul_pow, ← Real.rpow_natCast ((h.gramEigval m) ^ _) 2, Nat.cast_ofNat,
          ← Real.rpow_mul (h.gramEigval_nonneg m), mul_comm _ (2 : ℝ)]
      let w : X := ofCoords h.gramEigenbasis
        (fun m ↦ (h.gramEigval m) ^ ((-τv) / 2) * h.gramEigenbasis.repr z m) hw_summ
      have hw_norm : ‖w‖ ≤ C * ‖x‖ := by
        have hsq : ‖w‖ ^ 2 =
            (h.gramEigenbasis.hilbertScaleNorm h.gramEigval ((-τv) / 2) z) ^ 2 := by
          rw [norm_sq_ofCoords, h.gramEigenbasis.hilbertScaleNorm_sq h.gramEigval_nonneg]
          refine tsum_congr fun m ↦ ?_
          rw [mul_pow, ← Real.rpow_natCast ((h.gramEigval m) ^ _) 2, Nat.cast_ofNat,
            ← Real.rpow_mul (h.gramEigval_nonneg m), mul_comm _ (2 : ℝ)]
        have h1 := congrArg Real.sqrt hsq
        rw [Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (h.gramEigenbasis.hilbertScaleNorm_nonneg _ _ _)] at h1
        rw [h1]
        have h2 := hnorm_hi z
        rw [← hdiv_eq, hz_scale.2] at h2
        exact h2
      have hz_eq_rpow_w :
          z = (rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
            (τv / 2) (by positivity)) w := by
        apply h.gramEigenbasis.repr.injective
        ext m
        simp only [rpowOp_def, HilbertBasis.repr_diagonalCLM_apply]
        rw [repr_ofCoords, ← mul_assoc, ← Real.rpow_add (h.gramEigval_pos m)]
        have hexp0 : τv / 2 + (-τv) / 2 = 0 := by ring
        rw [hexp0, Real.rpow_zero, one_mul]
      have hB_norm : ∀ u : X,
          ‖h.whitenedOp u‖ =
            ‖(rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
              (1 / 2) (by norm_num)) u‖ := fun u ↦ by
        rw [← hilbertScaleNorm_eq_norm_rpowOp]
        have hsq : (h.gramEigenbasis.hilbertScaleNorm h.gramEigval (1 / 2) u) ^ 2 =
            ‖h.whitenedOp u‖ ^ 2 := by
          rw [h.gramEigenbasis.hilbertScaleNorm_sq h.gramEigval_nonneg]
          have h2 : (fun m ↦ (h.gramEigval m) ^ (2 * ((1 : ℝ) / 2)) *
              (h.gramEigenbasis.repr u m) ^ 2) =
              fun m ↦ h.gramEigval m * (h.gramEigenbasis.repr u m) ^ 2 := by
            ext m; norm_num
          rw [h2, ← h.gramEigenbasis.inner_diagonalCLM_self_eq_tsum h.gramEigval
            h.bddAbove_abs_gramEigval u, ← h.gramOp_eq_diagonalCLM,
            inner_adjoint_comp_self_eq_norm_sq]
        have h1 := congrArg Real.sqrt hsq
        rw [Real.sqrt_sq (h.gramEigenbasis.hilbertScaleNorm_nonneg _ _ _),
          Real.sqrt_sq (norm_nonneg _)] at h1
        exact h1.symm
      change ‖h.whitenedOp
        ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos) z)‖ ≤ _
      rw [hB_norm, hz_eq_rpow_w]
      have hcomm := congrArg (fun L : X →L[ℝ] X ↦ L w)
        (rpowOp_comm_qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg
          h.bddAbove_abs_gramEigval (by positivity : 0 ≤ τv / 2) j α hα_pos)
      simp only [ContinuousLinearMap.comp_apply] at hcomm
      rw [← hcomm, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        rpowOp_comp_rpowOp]
      have hp0 : 0 ≤ (1 + τv) / 2 := by positivity
      have hp1 : (1 + τv) / 2 ≤ 1 := by linarith
      have hcongr :
          rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
            (1 / 2 + τv / 2) (by positivity) =
          rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
            ((1 + τv) / 2) hp0 := by
        congr 1; ring
      rw [hcongr]
      have hop := opNorm_rpowOp_comp_qFilterOp_le h.gramEigenbasis h.gramEigval h.gramEigval_nonneg
        h.bddAbove_abs_gramEigval hp0 hp1 hj hα_pos
      have hexp1 : 1 - (1 + τv) / 2 = (1 - τv) / 2 := by ring
      rw [hexp1] at hop
      calc
        ‖((rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
              ((1 + τv) / 2) hp0).comp
            (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos)) w‖
            ≤ ((j : ℝ) / α) ^ ((1 - τv) / 2) * ‖w‖ :=
              (((rpowOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg h.bddAbove_abs_gramEigval
                ((1 + τv) / 2) hp0).comp
                (qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg j α hα_pos)).le_opNorm
                  w).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg w))
        _ ≤ ((j : ℝ) / α) ^ ((1 - τv) / 2) * (C * ‖x‖) :=
            mul_le_mul_of_nonneg_left hw_norm (by positivity)
        _ = C * ((j : ℝ) / α) ^ ((1 - τv) / 2) * ‖x‖ := by ring
    have hT_sq : ‖T_j‖ ^ 2 ≤ C ^ 2 * ((j : ℝ) / α) ^ (1 - τv) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg T_j) hT_norm 2
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have hja_pos : 0 < (j : ℝ) / α := div_pos hj_pos hα_pos
      have hrhs : (C * ((j : ℝ) / α) ^ ((1 - τv) / 2)) ^ 2 =
          C ^ 2 * ((j : ℝ) / α) ^ (1 - τv) := by
        rw [mul_pow, ← Real.rpow_natCast (((j : ℝ) / α) ^ _) 2, Nat.cast_ofNat,
          ← Real.rpow_mul hja_pos.le]
        congr 2
        ring
      rwa [hrhs] at hsq
    calc
      ∑' i : ιX, (σ i) ^ (t + 1 - τv * (1 + ν)) * ‖T_j (bX i)‖ ^ 2
          ≤ ‖T_j‖ ^ 2 * ∑' i, (σ i) ^ (t + 1 - τv * (1 + ν)) :=
            tsum_mul_norm_sq_le_opNorm_sq_mul_tsum bX
              (fun i ↦ Real.rpow_nonneg (h.sigma_pos i).le _) htrace T_j
      _ ≤ (C ^ 2 * ((j : ℝ) / α) ^ (1 - τv)) * ∑' i, (σ i) ^ (t + 1 - τv * (1 + ν)) :=
          mul_le_mul_of_nonneg_right hT_sq
            (tsum_nonneg fun i ↦ Real.rpow_nonneg (h.sigma_pos i).le _)
  have hsum_k :
      (∑ k ∈ Finset.Icc 1 n, ∑' m : ιY, ‖L k (bY m)‖ ^ 2) ≤
        ((n : ℝ)⁻¹) ^ 2 * C ^ 2 * (∑' i, (σ i) ^ (t + 1 - τv * (1 + ν))) *
          (∑ j ∈ Finset.range n, (((j + 1 : ℝ)) / α) ^ (1 - τv)) := by
    have hterm_k : ∀ k ∈ Finset.Icc 1 n,
        (∑' m : ιY, ‖L k (bY m)‖ ^ 2) ≤
          ((n : ℝ)⁻¹) ^ 2 *
            (C ^ 2 * (((n - k + 1 : ℕ) : ℝ) / α) ^ (1 - τv) *
              (∑' i, (σ i) ^ (t + 1 - τv * (1 + ν)))) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hLk : ∀ m : ιY,
          ‖L k (bY m)‖ ^ 2 = ((n : ℝ)⁻¹) ^ 2 *
            ‖M_op (n - k + 1) (h.whitenedOp.adjoint (bY m))‖ ^ 2 := fun m ↦ by
        simp only [L, M_op, smul_apply, ContinuousLinearMap.comp_apply,
          norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
      simp_rw [hLk, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left
        ((hHS_swap (n - k + 1)).le.trans (htrace_step (by omega))) (sq_nonneg _)
    calc
      (∑ k ∈ Finset.Icc 1 n, ∑' m : ιY, ‖L k (bY m)‖ ^ 2)
          ≤ ∑ k ∈ Finset.Icc 1 n,
              ((n : ℝ)⁻¹) ^ 2 *
                (C ^ 2 * (((n - k + 1 : ℕ) : ℝ) / α) ^ (1 - τv) *
                  (∑' i, (σ i) ^ (t + 1 - τv * (1 + ν)))) :=
            Finset.sum_le_sum hterm_k
      _ = ((n : ℝ)⁻¹) ^ 2 * C ^ 2 * (∑' i, (σ i) ^ (t + 1 - τv * (1 + ν))) *
            (∑ k ∈ Finset.Icc 1 n, (((n - k + 1 : ℕ) : ℝ) / α) ^ (1 - τv)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = ((n : ℝ)⁻¹) ^ 2 * C ^ 2 * (∑' i, (σ i) ^ (t + 1 - τv * (1 + ν))) *
            (∑ j ∈ Finset.range n, (((j + 1 : ℝ)) / α) ^ (1 - τv)) := by
          congr 1
          refine Finset.sum_nbij (fun k ↦ n - k) ?_ ?_ ?_ ?_
          · intro k hk
            rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
            exact Finset.mem_range.mpr (by omega)
          · intro k₁ hk₁ k₂ hk₂ heq
            dsimp only at heq
            rcases Finset.mem_Icc.mp hk₁ with ⟨h1a, h1b⟩
            rcases Finset.mem_Icc.mp hk₂ with ⟨h2a, h2b⟩
            omega
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
          · intro k hk
            rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
            have hcast : ((n - k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by
              rw [Nat.cast_add, Nat.cast_one]
            rw [hcast]
  have hseries :
      (∑ j ∈ Finset.range n, (((j + 1 : ℝ)) / α) ^ (1 - τv)) ≤
        4 * ((n : ℝ) ^ 2 / α) * ((n : ℝ) / α) ^ (-τv) := by
    have hsplit_term : ∀ j : ℕ,
        (((j + 1 : ℝ)) / α) ^ (1 - τv) = α ^ (-(1 - τv)) * ((j + 1 : ℝ)) ^ (1 - τv) := fun j ↦ by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hα_pos.le),
        Real.inv_rpow hα_pos.le, ← Real.rpow_neg hα_pos.le, mul_comm]
    simp_rw [hsplit_term, ← Finset.mul_sum]
    have hsum_rpow := sum_natCast_rpow_le n (r := 1 - τv) (by linarith)
    have hden_ge : (1 : ℝ) ≤ 1 - τv + 1 := by linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hpow_n1 : ((n : ℝ) + 1) ^ (1 - τv + 1) ≤ (2 * (n : ℝ)) ^ (1 - τv + 1) :=
      Real.rpow_le_rpow (by positivity) hn1_le (by linarith)
    have hpow_2 : (2 : ℝ) ^ (1 - τv + 1) ≤ 4 := by
      have h1 : (2 : ℝ) ^ (1 - τv + 1) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      norm_num at h1
      exact h1
    have hna_pos : 0 < (n : ℝ) / α := div_pos hn_pos hα_pos
    calc
      α ^ (-(1 - τv)) * ∑ j ∈ Finset.range n, ((j + 1 : ℝ)) ^ (1 - τv)
          ≤ α ^ (-(1 - τv)) * (((n : ℝ) + 1) ^ (1 - τv + 1) / (1 - τv + 1)) :=
            mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
      _ ≤ α ^ (-(1 - τv)) * (((2 * (n : ℝ)) ^ (1 - τv + 1)) / 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div₀ (by positivity) hpow_n1 zero_lt_one hden_ge
      _ = (2 : ℝ) ^ (1 - τv + 1) * (α ^ (-(1 - τv)) * (n : ℝ) ^ (1 - τv + 1)) := by
            rw [div_one, Real.mul_rpow zero_le_two hn_pos.le]
            ring
      _ ≤ 4 * (α ^ (-(1 - τv)) * (n : ℝ) ^ (1 - τv + 1)) :=
            mul_le_mul_of_nonneg_right hpow_2 (by positivity)
      _ = 4 * ((n : ℝ) ^ 2 / α) * ((n : ℝ) / α) ^ (-τv) := by
            have hn_eq : (n : ℝ) ^ (1 - τv + 1) = (n : ℝ) ^ ((2 : ℝ) + -τv) := by congr 1; ring
            have hα_eq : α ^ (-(1 - τv)) = α ^ ((-1 : ℝ) + -(-τv)) := by congr 1; ring
            have hα_inv : α ^ (-(-τv)) = (α⁻¹) ^ (-τv) := by
              rw [Real.rpow_neg hα_pos.le, ← Real.inv_rpow hα_pos.le]
            have hcombine : α⁻¹ * (α⁻¹) ^ (-τv) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-τv)) =
                ((n : ℝ) ^ 2 / α) * ((n : ℝ) / α) ^ (-τv) := by
              calc
                α⁻¹ * (α⁻¹) ^ (-τv) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-τv))
                    = ((n : ℝ) ^ 2 * α⁻¹) * ((n : ℝ) ^ (-τv) * (α⁻¹) ^ (-τv)) := by ring
                _ = ((n : ℝ) ^ 2 / α) * ((n : ℝ) / α) ^ (-τv) := by
                    rw [← Real.mul_rpow hn_pos.le (inv_nonneg.mpr hα_pos.le),
                      ← div_eq_mul_inv (n : ℝ) α, ← div_eq_mul_inv ((n : ℝ) ^ 2) α]
            rw [hn_eq, hα_eq, Real.rpow_add hn_pos, Real.rpow_add hα_pos, Real.rpow_two,
              Real.rpow_neg_one, hα_inv, mul_assoc 4, hcombine]
  have htr_nonneg : 0 ≤ ∑' i, (σ i) ^ (t + 1 - τv * (1 + ν)) :=
    tsum_nonneg fun i ↦ Real.rpow_nonneg (h.sigma_pos i).le _
  calc
    γ ^ 2 * ∑ k ∈ Finset.Icc 1 n, ∑' m : ιY, ‖L k (bY m)‖ ^ 2
        ≤ γ ^ 2 * (((n : ℝ)⁻¹) ^ 2 * C ^ 2 * (∑' i, (σ i) ^ (t + 1 - τv * (1 + ν))) *
            (4 * ((n : ℝ) ^ 2 / α) * ((n : ℝ) / α) ^ (-τv))) :=
          mul_le_mul_of_nonneg_left
            (hsum_k.trans (mul_le_mul_of_nonneg_left hseries (by positivity))) (sq_nonneg γ)
    _ = 4 * C ^ 2 * (γ ^ 2 / α) * (∑' i, (σ i) ^ (t + 1 - τv * (1 + ν))) *
          ((n : ℝ) / α) ^ (-τv) := by
        field_simp [hn_pos.ne', hα_pos.ne']

/-- **Theorem 1.6**: under `Assumption 1`, for $t \in [0, \nu]$,
$\tau_{\mathrm{v}} \in [0, 1]$, and $\Sigma^{t + 1 - \tau_{\mathrm{v}}(1 + \nu)}$ trace class,
the iterate-averaged 3DVAR estimator satisfies
$$\mathbb{E}\left[\|\bar{u}_n - u^\dagger\|_t^2\right] \le
  2 C^4 \left(\frac{n}{\alpha}\right)^{-\frac{s+t}{1+\nu}} \|u_0 - u^\dagger\|_s^2 +
  8 C^2 \frac{\gamma^2}{\alpha} \mathrm{Tr}\left(\Sigma^{t + 1 - \tau_{\mathrm{v}}(1 + \nu)}\right)
  \left(\frac{n}{\alpha}\right)^{-\tau_{\mathrm{v}}}.$$ -/
theorem general3DVar_mse_le
    (h : AssumptionOne bX σ A α γ C ν s u₀ u_true)
    {t : ℝ} (ht0 : 0 ≤ t) (htν : t ≤ ν)
    {τv : ℝ} (hτv0 : 0 ≤ τv) (hτv1 : τv ≤ 1)
    (htrace : Summable fun i ↦ (σ i) ^ (t + 1 - τv * (1 + ν)))
    {ιY Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bY : HilbertBasis ιY ℝ Y) {ξ : ℕ → ιY → Ω → ℝ}
    (hξ : IsCylindricalWhiteNoise ξ γ P)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, bX.hilbertScaleNorm σ (t / 2) (h.iterateAvgThreeDVarErrorCyl P bY ξ n ω) ^ 2 ∂P ≤
      2 * C ^ 4 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) *
          bX.hilbertScaleNorm σ (-s / 2) (u₀ - u_true) ^ 2 +
        8 * C ^ 2 * (γ ^ 2 / α) * (∑' i, (σ i) ^ (t + 1 - τv * (1 + ν))) *
          ((n : ℝ) / α) ^ (-τv) := by
  let sigmaHalfT : X →L[ℝ] X :=
    rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (t / 2) (by linarith)
  let K_raw : ℕ → (Y →L[ℝ] X) := fun m ↦
    h.covSqrtOp.comp
      ((qFilterOp h.gramEigenbasis h.gramEigval h.gramEigval_nonneg m α h.alpha_pos).comp
        h.whitenedOp.adjoint)
  let L : ℕ → (Y →L[ℝ] X) := fun k ↦
    ((n : ℝ)⁻¹) • (sigmaHalfT.comp (K_raw (n - k + 1)))
  have hK_raw_summ : ∀ m : ℕ, Summable fun r : ιY ↦ ‖K_raw m (bY r)‖ ^ 2 := by
    intro m
    have h0 := h.summable_gram_whiteNoise_sq bY (r_exp := 0) le_rfl m
    have hcov_eq :
        rpowOp bX σ (fun i ↦ (h.sigma_pos i).le) h.bddAbove_abs_sigma (((0 : ℝ) + 1) / 2)
          (by linarith) = h.covSqrtOp := by
      dsimp only [covSqrtOp_def]
      congr 1
      norm_num
    simpa only [K_raw, hcov_eq] using h0
  have hae_sum :
      (fun ω ↦ sigmaHalfT (h.threeDVarVarTermCyl P bY ξ n ω)) =ᵐ[P]
        fun ω ↦ ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω := by
    have hall :
        ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n,
          (((n : ℝ)⁻¹) • sigmaHalfT) (whiteNoiseApply P bY (K_raw (n - j)) ξ (j + 1) ω) =
            whiteNoiseApply P bY ((((n : ℝ)⁻¹) • sigmaHalfT).comp (K_raw (n - j))) ξ (j + 1) ω :=
      (eventually_all_finset (Finset.range n)).mpr fun j _ ↦
        whiteNoiseApply_comp_ae hξ bY (hK_raw_summ (n - j)) (((n : ℝ)⁻¹) • sigmaHalfT) (j + 1)
    filter_upwards [hall] with ω hω
    have hcomp_eq : ∀ j ∈ Finset.range n,
        (((n : ℝ)⁻¹) • sigmaHalfT).comp (K_raw (n - j)) = L (j + 1) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hsub : n - (j + 1) + 1 = n - j := by omega
      ext y
      simp only [L, ContinuousLinearMap.smul_comp, hsub]
    calc
      sigmaHalfT (h.threeDVarVarTermCyl P bY ξ n ω)
          = ∑ j ∈ Finset.range n,
              (((n : ℝ)⁻¹) • sigmaHalfT)
                (whiteNoiseApply P bY (K_raw (n - j)) ξ (j + 1) ω) := by
            simp only [threeDVarVarTermCyl, K_raw, map_smul, map_sum, Finset.smul_sum, smul_apply]
      _ = ∑ j ∈ Finset.range n, whiteNoiseApply P bY (L (j + 1)) ξ (j + 1) ω := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [hω j hj, hcomp_eq j hj]
      _ = ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω := by
            refine Finset.sum_nbij (fun j ↦ j + 1) ?_ ?_ ?_ ?_
            · intro j hj
              have hj' := Finset.mem_range.mp hj
              simp only [Finset.mem_Icc]
              omega
            · intro j₁ _ j₂ _ heq
              dsimp only at heq
              omega
            · intro k hk
              rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
              refine ⟨k - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
            · intro _ _
              rfl
  have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hmem_var_sum :
      MemLp (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω) 2 P := by
    suffices h_ind : ∀ s : Finset ℕ,
        MemLp (fun ω ↦ ∑ k ∈ s, whiteNoiseApply P bY (L k) ξ k ω) 2 P from h_ind (Finset.Icc 1 n)
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simpa only [Finset.sum_empty] using (memLp_const (0 : X) : MemLp (fun _ : Ω ↦ (0 : X)) 2 P)
    · intro a s' ha ih
      have heq : (fun ω ↦ ∑ k ∈ insert a s', whiteNoiseApply P bY (L k) ξ k ω) =
          fun ω ↦ whiteNoiseApply P bY (L a) ξ a ω +
            ∑ k ∈ s', whiteNoiseApply P bY (L k) ξ k ω :=
        funext fun ω ↦ Finset.sum_insert ha
      rw [heq]
      exact (memLp_whiteNoiseApply P bY (L a) ξ a).add ih
  have hvar_int :
      Integrable (fun ω ↦ bX.hilbertScaleNorm σ (t / 2)
        (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2) P := by
    have h1 : Integrable (fun ω ↦
        ‖∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω‖ ^ 2) P := by
      have h := hmem_var_sum.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa only [h2r, Real.rpow_two] using h
    refine h1.congr ?_
    filter_upwards [hae_sum] with ω hω
    rw [hilbertScaleNorm_eq_norm_rpowOp bX σ (fun i ↦ (h.sigma_pos i).le)
      h.bddAbove_abs_sigma (by linarith), hω]
  have hint_lhs :
      Integrable (fun ω ↦ bX.hilbertScaleNorm σ (t / 2)
        (h.iterateAvgThreeDVarErrorCyl P bY ξ n ω) ^ 2) P := by
    let bias_vec : X :=
      sigmaHalfT (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n)
    have hmem_err :
        MemLp (fun ω ↦ bias_vec + ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω) 2 P :=
      (memLp_const bias_vec).add hmem_var_sum
    have h1 : Integrable (fun ω ↦
        ‖bias_vec + ∑ k ∈ Finset.Icc 1 n, whiteNoiseApply P bY (L k) ξ k ω‖ ^ 2) P := by
      have h := hmem_err.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa only [h2r, Real.rpow_two] using h
    refine h1.congr ?_
    filter_upwards [hae_sum] with ω hω
    rw [hilbertScaleNorm_eq_norm_rpowOp bX σ (fun i ↦ (h.sigma_pos i).le)
      h.bddAbove_abs_sigma (by linarith), iterateAvgThreeDVarErrorCyl, map_add, add_comm, hω]
  have hint_rhs :
      Integrable (fun ω ↦
        2 * bX.hilbertScaleNorm σ (t / 2)
            (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) ^ 2 +
          2 * bX.hilbertScaleNorm σ (t / 2)
            (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2) P :=
    (integrable_const _).add (hvar_int.const_mul 2)
  have hpointwise : ∀ ω : Ω,
      bX.hilbertScaleNorm σ (t / 2) (h.iterateAvgThreeDVarErrorCyl P bY ξ n ω) ^ 2 ≤
        2 * bX.hilbertScaleNorm σ (t / 2)
            (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) ^ 2 +
          2 * bX.hilbertScaleNorm σ (t / 2)
            (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2 := fun ω ↦ by
    rw [iterateAvgThreeDVarErrorCyl, add_comm]
    exact hilbertScaleNorm_add_sq_le_of_nonneg bX σ (fun i ↦ (h.sigma_pos i).le)
      h.sigma_le_traceSigma (by linarith) _ _
  have hbias := h.general3DVar_bias_norm_sq_le ht0 htν hn
  have hvar := h.general3DVar_var_mse_le ht0 hτv0 hτv1 htrace bY hξ hn
  calc
    ∫ ω, bX.hilbertScaleNorm σ (t / 2) (h.iterateAvgThreeDVarErrorCyl P bY ξ n ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * bX.hilbertScaleNorm σ (t / 2)
              (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) ^ 2 +
            2 * bX.hilbertScaleNorm σ (t / 2)
              (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2) ∂P :=
          integral_mono hint_lhs hint_rhs hpointwise
    _ = 2 * bX.hilbertScaleNorm σ (t / 2)
            (threeDVarBiasTerm h.threeDVarGain.toLinearMap A.toLinearMap (u₀ - u_true) n) ^ 2 +
          2 * ∫ ω, bX.hilbertScaleNorm σ (t / 2)
            (h.threeDVarVarTermCyl P bY ξ n ω) ^ 2 ∂P := by
        rw [integral_add (integrable_const _) (hvar_int.const_mul 2), integral_const,
          probReal_univ, one_smul, integral_const_mul]
    _ ≤ 2 * (C ^ 4 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) *
            bX.hilbertScaleNorm σ (-s / 2) (u₀ - u_true) ^ 2) +
          2 * (4 * C ^ 2 * (γ ^ 2 / α) * (∑' i, (σ i) ^ (t + 1 - τv * (1 + ν))) *
            ((n : ℝ) / α) ^ (-τv)) := by
        linarith
    _ = 2 * C ^ 4 * ((n : ℝ) / α) ^ (-(s + t) / (1 + ν)) *
          bX.hilbertScaleNorm σ (-s / 2) (u₀ - u_true) ^ 2 +
        8 * C ^ 2 * (γ ^ 2 / α) * (∑' i, (σ i) ^ (t + 1 - τv * (1 + ν))) *
          ((n : ℝ) / α) ^ (-τv) := by ring

end AssumptionOne

end General3DVARConvergence

end Papers.arxiv_2110_03045
