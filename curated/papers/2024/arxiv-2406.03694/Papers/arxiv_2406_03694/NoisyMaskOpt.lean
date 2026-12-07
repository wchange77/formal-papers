module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyu Zhao, Xi Chen, Xin Yuan, Shirin
   Jalali, "Untrained Neural Nets for Snapshot Compressive Imaging: Theory and Algorithms",
   arXiv:2406.03694 (v1), https://arxiv.org/abs/2406.03694. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2406_03694.Basic
public import Papers.arxiv_2406_03694.NoisyBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.LocalExtr
import Papers.arxiv_2406_03694.Estimates
import Papers.arxiv_2406_03694.NoisyCore

/-!
# Noisy Mask Density Optimization and Multi-Scale Bagged-DVP Projection

Optimal Bernoulli mask density analysis for noisy DIP-SCI recovery (Corollary 3.6) together
with the multi-scale non-overlapping 3D video patch decomposition and measurement-regularized DVP
projection module of SCI-BDVP (Section 4, Figure 3).

## Main declarations

* `hasDerivAt_noisyUpperBound`, `noisyUpperBound_minimized_lt_half`: differentiability of
  `noisyUpperBound` on $(0, 1)$ and existence of a global minimizer $p^* \in (0, 1/2)$ whenever
  $\delta > 0$ and $\sigma_z > 0 \lor \rho > 0$.
* `noisyFrameAvgUpperBound_antitoneOn`, `noisyFrameAvgUpperBound_strictAntiOn`,
  `noisyFrameAvgUpperBound_minimized_at_one`, `noisyFrameAvgUpperBound_gt_at_one`: nonincreasing
  and strictly decreasing monotonicity of `noisyFrameAvgUpperBound` on $(0, 1]$ and unique
  minimization at $p^* = 1$.
* `extractPatchCube`, `extractPatchMeas`, `extractPatchMask`, `sciForward_extractPatch`,
  `dvpPatchLoss`, `IsDvpPatchMinimizer`, `exists_dvpPatchMinimizer`, `reassembleScalePatches`,
  `extractPatchCube_reassembleScalePatches`, `IsBaggedDvpProjection`,
  `exists_baggedDvpProjection`: multi-scale 3D video patch extraction, local SCI commutation,
  measurement-regularized DVP loss minimization, spatial reassembly, and multi-scale bagged-DVP
  projection wired to `baggedDvpAverage`, `sciBdvpStep`, and `sciBdvpRun`.

## Source correspondence

Corresponds to `main.tex`:

* Section 3.2.2 (Corollary 3.6): `hasDerivAt_noisyUpperBound`,
  `noisyUpperBound_minimized_lt_half`, `noisyFrameAvgUpperBound_antitoneOn`,
  `noisyFrameAvgUpperBound_strictAntiOn`, `noisyFrameAvgUpperBound_minimized_at_one`,
  `noisyFrameAvgUpperBound_gt_at_one`.
* Section 4 (Figure 3, Algorithm 1):
  `extractPatchCube`, `extractPatchMeas`, `extractPatchMask`, `sciForward_extractPatch`,
  `dvpPatchLoss`, `IsDvpPatchMinimizer`, `exists_dvpPatchMinimizer`, `reassembleScalePatches`,
  `extractPatchCube_reassembleScalePatches`, `IsBaggedDvpProjection`,
  `exists_baggedDvpProjection`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2406_03694

/-! ### 1. Optimal Mask Density for Full-Signal Noisy Recovery -/

section NoisyMaskUpperBound

/-- Derivative of `noisyUpperBound` on $p \in (0, 1)$. -/
theorem hasDerivAt_noisyUpperBound {B n k : ℕ} (δ ρ σ_z L : ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (noisyUpperBound B n k δ ρ σ_z L)
      ((1 / 2) * (1 + (B : ℝ) * p / (1 - p)) ^ (-(1 / 2 : ℝ)) *
          ((B : ℝ) * δ / (1 - p) ^ 2) -
        noisyNoiseLead σ_z B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n *
          (1 - 2 * p) / (p * (1 - p)) ^ 2 -
        (1 / 2) * (1 - 2 * p) * (p * (1 - p)) ^ (-(3 / 2 : ℝ)) *
          (noisyCrossCoeff B k n * √(δ * σ_z) + noisyEpsSqrtSeq ρ σ_z L B k n)) p := by
  obtain ⟨hp0, hp1⟩ := hp
  have hp_sub : 0 < 1 - p := sub_pos.mpr hp1
  have hp_prod : 0 < p * (1 - p) := mul_pos hp0 hp_sub
  have hq1_pos : 0 < 1 + (B : ℝ) * p / (1 - p) :=
    add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
  let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
  let A : ℝ := noisyNoiseLead σ_z B q k n
  let C : ℝ := noisyCrossCoeff B k n * √(δ * σ_z) + noisyEpsSqrtSeq ρ σ_z L B k n
  let G : ℝ := noisyGammaSeq L B k n
  have hfun_eq : ∀ᶠ x in 𝓝 p, noisyUpperBound B n k δ ρ σ_z L x =
      δ * √(1 + (B : ℝ) * x / (1 - x)) + A / (x * (1 - x)) + C / √(x * (1 - x)) + G := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with x ⟨hx0, hx1⟩
    have hx_prod : 0 ≤ x * (1 - x) := mul_nonneg hx0.le (sub_nonneg.mpr hx1.le)
    rw [noisyUpperBound_def]
    dsimp only [q, A, C, G]
    rw [Real.sqrt_div' (δ * σ_z) hx_prod]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hfun_eq
  have hd_num : HasDerivAt (fun x : ℝ ↦ (B : ℝ) * x) (B : ℝ) p :=
    ((hasDerivAt_id p).const_mul (B : ℝ)).congr_deriv (mul_one _)
  have hd_den : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p :=
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).congr_deriv (by ring)
  have hd_rat : HasDerivAt (fun x : ℝ ↦ 1 + (B : ℝ) * x / (1 - x))
      ((B : ℝ) / (1 - p) ^ 2) p := by
    refine ((hasDerivAt_const p (1 : ℝ)).add (hd_num.div hd_den hp_sub.ne')).congr_deriv ?_
    field_simp [hp_sub.ne']; ring
  have hd_term1 : HasDerivAt (fun x : ℝ ↦ δ * √(1 + (B : ℝ) * x / (1 - x)))
      ((1 / 2) * (1 + (B : ℝ) * p / (1 - p)) ^ (-(1 / 2 : ℝ)) *
        ((B : ℝ) * δ / (1 - p) ^ 2)) p := by
    refine ((hd_rat.sqrt hq1_pos.ne').const_mul δ).congr_deriv ?_
    rw [Real.rpow_neg hq1_pos.le, ← Real.sqrt_eq_rpow]
    field_simp [hq1_pos.ne', (Real.sqrt_pos.mpr hq1_pos).ne']
  have hd_quad : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * p) p := by
    refine ((hasDerivAt_id p).mul hd_den).congr_deriv ?_
    dsimp only [id]; ring
  have hd_term2 : HasDerivAt (fun x : ℝ ↦ A / (x * (1 - x)))
      (-A * (1 - 2 * p) / (p * (1 - p)) ^ 2) p := by
    refine ((hasDerivAt_const p A).div hd_quad hp_prod.ne').congr_deriv ?_
    ring
  have hd_term3 : HasDerivAt (fun x : ℝ ↦ C / √(x * (1 - x)))
      (-(1 / 2) * (1 - 2 * p) * (p * (1 - p)) ^ (-(3 / 2 : ℝ)) * C) p := by
    have hdiv := (hasDerivAt_const p C).div (hd_quad.sqrt hp_prod.ne')
      (Real.sqrt_pos.mpr hp_prod).ne'
    refine hdiv.congr_deriv ?_
    have hrpow : (p * (1 - p)) ^ (-(3 / 2 : ℝ)) = ((p * (1 - p)) * √(p * (1 - p)))⁻¹ := by
      rw [Real.rpow_neg hp_prod.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hp_prod, Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hrpow, Real.sq_sqrt hp_prod.le]
    field_simp [hp_prod.ne', (Real.sqrt_pos.mpr hp_prod).ne']
    ring
  refine (((hd_term1.add hd_term2).add hd_term3).add (hasDerivAt_const p G)).congr_deriv ?_
  dsimp [A, C]; ring

/-- In the noisy regime with positive representation distortion $\delta > 0$ and nontrivial noise
or signal bound ($\sigma_z > 0 \lor \rho > 0$), `noisyUpperBound` attains its global minimum over
$p \in (0, 1)$ at a mask density $p^* \in (0, 1/2)$. -/
theorem noisyUpperBound_minimized_lt_half {B n k : ℕ}
    (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    {δ ρ σ_z L : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z) (hL : 0 ≤ L)
    (hσρ : 0 < σ_z ∨ 0 < ρ) :
    ∃ p_star ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        noisyUpperBound B n k δ ρ σ_z L p_star ≤ noisyUpperBound B n k δ ρ σ_z L p := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have ⟨_, hloglog_pos⟩ := logb_two_logb_two_pos hn
  let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.ceil_pos.mpr hloglog_pos
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f := noisyUpperBound B n k δ ρ σ_z L
  let A : ℝ := noisyNoiseLead σ_z B q k n
  let C : ℝ := noisyCrossCoeff B k n * √(δ * σ_z) + noisyEpsSqrtSeq ρ σ_z L B k n
  let G : ℝ := noisyGammaSeq L B k n
  have hf_eq : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      f p = δ * √(1 + (B : ℝ) * p / (1 - p)) + A / (p * (1 - p)) + C / √(p * (1 - p)) + G := by
    intro p ⟨hp0, hp1⟩
    have hp_prod : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)
    dsimp [f]; rw [noisyUpperBound_def]; dsimp only [q, A, C, G]
    rw [Real.sqrt_div' (δ * σ_z) hp_prod]; ring
  have hA_nn : 0 ≤ A := by
    dsimp [A]; rw [noisyNoiseLead_def]
    have := noisyEpsZ2_nonneg B q k n; positivity
  have hC_pos : 0 < C := by
    have hcc_pos : 0 < noisyCrossCoeff B k n := by
      rw [noisyCrossCoeff_def]
      have hez1_pos : 0 < noisyEpsZ1 B q k n := by
        rw [noisyEpsZ1_def]; positivity
      exact Real.rpow_pos_of_pos (by positivity) _
    have hes_nn : 0 ≤ noisyEpsSqrtSeq ρ σ_z L B k n := by
      rw [noisyEpsSqrtSeq_def]; exact Real.sqrt_nonneg _
    rcases hσρ with hσ_pos | hρ_pos
    · have h1 : 0 < noisyCrossCoeff B k n * √(δ * σ_z) := by positivity
      dsimp [C]; linarith
    · have he1_pos : 0 < noisyEps1 B q k n := by rw [noisyEps1_def]; positivity
      have heo_pos : 0 < noisyEpsO B q k n ρ σ_z := by
        rw [noisyEpsO_def]
        have := noisyEps2_nonneg B q k n
        have := noisyEpsZ1_nonneg B q k n
        have := noisyEpsZ2_nonneg B q k n
        have h1 : 0 < ρ ^ 2 * (noisyEps1 B q k n + noisyEps2 B q k n) := by positivity
        have h2 : 0 ≤ 2 * √2 * ρ * σ_z *
            (noisyEpsZ1 B q k n * √(noisyEps1 B q k n) +
              noisyEpsZ2 B q k n * √(noisyEps2 B q k n)) := by positivity
        linarith
      have hes_pos : 0 < noisyEpsSqrtSeq ρ σ_z L B k n := by
        rw [noisyEpsSqrtSeq_def]
        have hqr_nn := noisyQuantRem_nonneg B q k n hρ hσ hL
        exact Real.sqrt_pos.mpr (by linarith)
      have h1 : 0 ≤ noisyCrossCoeff B k n * √(δ * σ_z) := by positivity
      dsimp [C]; linarith
  have hG_nn : 0 ≤ G := by dsimp [G]; rw [noisyGammaSeq_def]; positivity
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h_ge_half : ∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, f (1 / 2) ≤ f p := by
    intro p ⟨hp_half, hp1⟩
    have hp0 : 0 < p := by linarith
    have hp_sub : 0 < 1 - p := sub_pos.mpr hp1
    have hp_prod : 0 < p * (1 - p) := mul_pos hp0 hp_sub
    have hrat : 1 + (B : ℝ) * (1 / 2) / (1 - 1 / 2) ≤ 1 + (B : ℝ) * p / (1 - p) := by
      have h1 : (1 : ℝ) ≤ p / (1 - p) := (le_div_iff₀ hp_sub).mpr (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hB_pos.le
      norm_num
      linarith [show (B : ℝ) * (p / (1 - p)) = (B : ℝ) * p / (1 - p) by ring]
    have hterm1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrat) hδ.le
    have hprod_le : p * (1 - p) ≤ (1 / 2 : ℝ) * (1 - 1 / 2) := by
      linarith [sq_nonneg (p - 1 / 2)]
    have hterm2 := div_le_div_of_nonneg_left hA_nn hp_prod hprod_le
    have hterm3 := div_le_div_of_nonneg_left hC_pos.le
      (Real.sqrt_pos.mpr hp_prod) (Real.sqrt_le_sqrt hprod_le)
    rw [hf_eq (1 / 2) hhalf_mem, hf_eq p ⟨hp0, hp1⟩]; linarith
  have hf_half_nn : 0 ≤ f (1 / 2) := by rw [hf_eq (1 / 2) hhalf_mem]; positivity
  let a : ℝ := min (1 / 4) ((C / (f (1 / 2) + 1)) ^ 2)
  have ha_pos : 0 < a := lt_min (by norm_num) (sq_pos_of_pos (div_pos hC_pos (by positivity)))
  have ha_le_quarter : a ≤ 1 / 4 := min_le_left _ _
  have h_near_zero : ∀ p ∈ Set.Ioo (0 : ℝ) a, f (1 / 2) < f p := by
    intro p ⟨hp0, hpa⟩
    have hp1 : p < 1 := by linarith
    have hp_sub : 0 < 1 - p := by linarith
    have hp_prod : 0 < p * (1 - p) := mul_pos hp0 hp_sub
    have hprod_lt : p * (1 - p) < (C / (f (1 / 2) + 1)) ^ 2 := by
      calc p * (1 - p) < p * 1 := mul_lt_mul_of_pos_left (by linarith) hp0
        _ < a := by simpa using hpa
        _ ≤ (C / (f (1 / 2) + 1)) ^ 2 := min_le_right _ _
    have hsqrt_lt : √(p * (1 - p)) < C / (f (1 / 2) + 1) :=
      (Real.sqrt_lt_sqrt hp_prod.le hprod_lt).trans_eq
        (Real.sqrt_sq (div_nonneg hC_pos.le (by positivity)))
    have hdiv_gt : f (1 / 2) + 1 < C / √(p * (1 - p)) :=
      (lt_div_iff₀' (Real.sqrt_pos.mpr hp_prod)).mpr
        ((lt_div_iff₀ (by positivity : 0 < f (1 / 2) + 1)).mp hsqrt_lt)
    rw [hf_eq p ⟨hp0, hp1⟩]
    have hnn1 : 0 ≤ δ * √(1 + (B : ℝ) * p / (1 - p)) := by positivity
    have hnn2 : 0 ≤ A / (p * (1 - p)) := div_nonneg hA_nn hp_prod.le
    linarith
  have hsub_Ioo : Set.Icc a (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 := fun _ ⟨hpa, hp_half⟩ ↦
    ⟨lt_of_lt_of_le ha_pos hpa, by linarith⟩
  have hcont_Ioo : ContinuousOn f (Set.Ioo (0 : ℝ) 1) := fun _ hp ↦
    (hasDerivAt_noisyUpperBound δ ρ σ_z L hp).continuousAt.continuousWithinAt
  obtain ⟨p_star, hp_star_Icc, hmin_Icc⟩ := isCompact_Icc.exists_isMinOn
    ⟨1 / 2, ⟨ha_le_quarter.trans (by norm_num), le_rfl⟩⟩ (hcont_Ioo.mono hsub_Ioo)
  have hp_star_le_half : f p_star ≤ f (1 / 2) :=
    isMinOn_iff.mp hmin_Icc (1 / 2) ⟨ha_le_quarter.trans (by norm_num), le_rfl⟩
  have hmin_Ioo : IsMinOn f (Set.Ioo (0 : ℝ) 1) p_star := by
    rw [isMinOn_iff]
    intro p ⟨hp0, hp1⟩
    by_cases hpa : p < a
    · exact hp_star_le_half.trans (h_near_zero p ⟨hp0, hpa⟩).le
    · by_cases hphalf : p ≤ 1 / 2
      · exact isMinOn_iff.mp hmin_Icc p ⟨not_lt.mp hpa, hphalf⟩
      · exact hp_star_le_half.trans (h_ge_half p ⟨(not_le.mp hphalf).le, hp1⟩)
  have hp_star_ne_half : p_star ≠ 1 / 2 := by
    intro heq
    rw [heq] at hmin_Ioo
    have hloc : IsLocalMin f (1 / 2) :=
      hmin_Ioo.isLocalMin (Ioo_mem_nhds (by norm_num) (by norm_num))
    have hderiv_half := hasDerivAt_noisyUpperBound (B := B) (n := n) (k := k) δ ρ σ_z L hhalf_mem
    have hzero := hloc.hasDerivAt_eq_zero hderiv_half
    have hpos : 0 < (1 / 2) * (1 + (B : ℝ) * (1 / 2) / (1 - 1 / 2)) ^ (-(1 / 2 : ℝ)) *
          ((B : ℝ) * δ / (1 - 1 / 2) ^ 2) -
        noisyNoiseLead σ_z B (Nat.ceil (Real.logb 2 (Real.logb 2 n))) k n *
          (1 - 2 * (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ 2 -
        (1 / 2) * (1 - 2 * (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ (-(3 / 2 : ℝ)) *
          (noisyCrossCoeff B k n * √(δ * σ_z) + noisyEpsSqrtSeq ρ σ_z L B k n) := by
      rw [show (1 : ℝ) - 2 * (1 / 2 : ℝ) = 0 by norm_num]
      simp only [mul_zero, zero_div, zero_mul, sub_zero]
      have hbase_pos : 0 < 1 + (B : ℝ) * (1 / 2) / (1 - 1 / 2) := by positivity
      positivity
    linarith
  exact ⟨p_star, ⟨lt_of_lt_of_le ha_pos hp_star_Icc.1,
    lt_of_le_of_ne hp_star_Icc.2 hp_star_ne_half⟩, isMinOn_iff.mp hmin_Ioo⟩

end NoisyMaskUpperBound

/-! ### 2. Monotonicity and Minimization at One for Frame-Average Noisy Recovery -/

section NoisyMaskFrameAvgBound

private lemma inv_mul_fourth_root_maskPoly_eq {B : ℕ} (hB : 1 ≤ B) {p : ℝ} (hp : 0 < p) :
    (1 / p) * (maskPoly B p) ^ ((1 : ℝ) / 4) =
      (1 / p ^ 3 + ((B : ℝ) - 1) / p ^ 2) ^ ((1 : ℝ) / 4) := by
  have hB1 : (0 : ℝ) ≤ (B : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hB)
  have hmp_nn : 0 ≤ maskPoly B p := maskPoly_nonneg hB hp.le
  have h1p : 1 / p = (1 / p ^ 4) ^ ((1 : ℝ) / 4) := by
    have h4 : 1 / p ^ 4 = (1 / p) ^ (4 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h1p, ← Real.mul_rpow (by positivity) hmp_nn]
  congr 1
  rw [maskPoly_def]
  field_simp [hp.ne']

private lemma inv_mul_fourth_root_maskPoly_strictAntiOn {B : ℕ} (hB : 1 ≤ B) :
    StrictAntiOn (fun p : ℝ ↦ (1 / p) * (maskPoly B p) ^ ((1 : ℝ) / 4)) (Set.Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  simp only [mem_Ioi] at hp₁ hp₂
  dsimp only
  have hB1 : (0 : ℝ) ≤ (B : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hB)
  rw [inv_mul_fourth_root_maskPoly_eq hB hp₁, inv_mul_fourth_root_maskPoly_eq hB hp₂]
  have hp3 : 1 / p₂ ^ 3 < 1 / p₁ ^ 3 :=
    div_lt_div_of_pos_left one_pos (pow_pos hp₁ 3) (pow_lt_pow_left₀ hlt hp₁.le (by norm_num))
  have hp2 : ((B : ℝ) - 1) / p₂ ^ 2 ≤ ((B : ℝ) - 1) / p₁ ^ 2 :=
    div_le_div_of_nonneg_left hB1 (pow_pos hp₁ 2) (pow_le_pow_left₀ hp₁.le hlt.le 2)
  exact Real.rpow_lt_rpow (by positivity) (add_lt_add_of_lt_of_le hp3 hp2) (by norm_num)

private lemma three_sub_sqrt_two_pos' : 0 < 3 - √(2 : ℝ) := by
  have hsqrt2_lt : √(2 : ℝ) < 2 := by
    have : (2 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_lt_sqrt (by norm_num) this).trans_eq (Real.sqrt_sq (by norm_num))
  linarith

/-- `noisyFrameAvgUpperBound` is nonincreasing (`AntitoneOn`) on $p \in (0, 1]$ whenever
$1 \le B$, $3 \le n$, and $\delta \ge 0$. -/
theorem noisyFrameAvgUpperBound_antitoneOn {B n k : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n)
    {δ : ℝ} (hδ : 0 ≤ δ) (ρ σ_z L : ℝ) :
    AntitoneOn (noisyFrameAvgUpperBound B n k δ ρ σ_z L) (Set.Ioc (0 : ℝ) 1) := by
  intro p₁ ⟨hp₁0, _⟩ p₂ ⟨hp₂0, _⟩ hle
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ⟨hlog1, hloglog_pos⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  rw [noisyFrameAvgUpperBound_def, noisyFrameAvgUpperBound_def]
  have ht1 : δ * √(1 + 1 / (p₂ * B)) ≤ δ * √(1 + 1 / (p₁ * B)) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_right ?_ 1)) hδ
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos hp₁0 hB_pos)
      (mul_le_mul_of_nonneg_right hle hB_pos.le)
  let K : ℝ := √(2 * ρ * σ_z / B) * ((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hrew : ∀ p : ℝ, 0 < p →
      (1 / p) * √(2 * ρ * σ_z / B) *
          (((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) * maskPoly B p) ^ ((1 : ℝ) / 4) =
        K * ((1 / p) * (maskPoly B p) ^ ((1 : ℝ) / 4)) := fun p hp ↦ by
    rw [Real.mul_rpow (by positivity) (maskPoly_nonneg hB hp.le)]
    dsimp [K]; ring
  have ht2 : (1 / p₂) * √(2 * ρ * σ_z / B) *
        (((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) * maskPoly B p₂) ^ ((1 : ℝ) / 4) ≤
      (1 / p₁) * √(2 * ρ * σ_z / B) *
        (((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) * maskPoly B p₁) ^ ((1 : ℝ) / 4) := by
    rw [hrew p₂ hp₂0, hrew p₁ hp₁0]
    exact mul_le_mul_of_nonneg_left
      ((inv_mul_fourth_root_maskPoly_strictAntiOn hB).antitoneOn hp₁0 hp₂0 hle) hK_nn
  have hups_nn : 0 ≤ noisyUpsilonSeq ρ σ_z L B k n := by
    rw [noisyUpsilonSeq_def]
    exact add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg three_sub_sqrt_two_pos'.le (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hlog_pos.le _))
  have ht3 : (1 / (p₂ * √(B : ℝ))) * noisyUpsilonSeq ρ σ_z L B k n ≤
      (1 / (p₁ * √(B : ℝ))) * noisyUpsilonSeq ρ σ_z L B k n := by
    refine mul_le_mul_of_nonneg_right ?_ hups_nn
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos hp₁0 (Real.sqrt_pos.mpr hB_pos))
      (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
  linarith

/-- `noisyFrameAvgUpperBound` is strictly decreasing (`StrictAntiOn`) on $p \in (0, 1]$ whenever
at least one $p$-dependent term is strictly positive ($\delta > 0$, $\rho > 0$, or
$\sigma_z > 0 \land L > 0$). -/
theorem noisyFrameAvgUpperBound_strictAntiOn {B n k : ℕ}
    (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    {δ ρ σ_z L : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z) (hL : 0 ≤ L)
    (hpos : 0 < δ ∨ 0 < ρ ∨ (0 < σ_z ∧ 0 < L)) :
    StrictAntiOn (noisyFrameAvgUpperBound B n k δ ρ σ_z L) (Set.Ioc (0 : ℝ) 1) := by
  intro p₁ ⟨hp₁0, hp₁1⟩ p₂ ⟨hp₂0, hp₂1⟩ hlt
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have ⟨hlog1, hloglog_pos⟩ := logb_two_logb_two_pos hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  let q := Nat.ceil (Real.logb 2 (Real.logb 2 n))
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.ceil_pos.mpr hloglog_pos
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [noisyFrameAvgUpperBound_def, noisyFrameAvgUpperBound_def]
  have ht1_le : δ * √(1 + 1 / (p₂ * B)) ≤ δ * √(1 + 1 / (p₁ * B)) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_right ?_ 1)) hδ
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos hp₁0 hB_pos)
      (mul_le_mul_of_nonneg_right hlt.le hB_pos.le)
  let K : ℝ := √(2 * ρ * σ_z / B) * ((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) ^ ((1 : ℝ) / 4)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hrew : ∀ p : ℝ, 0 < p →
      (1 / p) * √(2 * ρ * σ_z / B) *
          (((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) * maskPoly B p) ^ ((1 : ℝ) / 4) =
        K * ((1 / p) * (maskPoly B p) ^ ((1 : ℝ) / 4)) := fun p hp ↦ by
    rw [Real.mul_rpow (by positivity) (maskPoly_nonneg hB hp.le)]
    dsimp [K]; ring
  have ht2_le : (1 / p₂) * √(2 * ρ * σ_z / B) *
        (((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) * maskPoly B p₂) ^ ((1 : ℝ) / 4) ≤
      (1 / p₁) * √(2 * ρ * σ_z / B) *
        (((k : ℝ) * Real.logb 2 (Real.logb 2 n) / n) * maskPoly B p₁) ^ ((1 : ℝ) / 4) := by
    rw [hrew p₂ hp₂0, hrew p₁ hp₁0]
    exact mul_le_mul_of_nonneg_left
      ((inv_mul_fourth_root_maskPoly_strictAntiOn hB hp₁0 hp₂0 hlt).le) hK_nn
  have hextra_nn : 0 ≤ (3 - √2) * √(ρ * σ_z) * (Real.logb 2 n) ^ (-(1 : ℝ) / 4) :=
    mul_nonneg (mul_nonneg three_sub_sqrt_two_pos'.le (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hlog_pos.le _)
  have hups_nn : 0 ≤ noisyUpsilonSeq ρ σ_z L B k n := by
    rw [noisyUpsilonSeq_def]; exact add_nonneg (Real.sqrt_nonneg _) hextra_nn
  have hinv_lt : 1 / (p₂ * √(B : ℝ)) < 1 / (p₁ * √(B : ℝ)) :=
    div_lt_div_of_pos_left one_pos (mul_pos hp₁0 (Real.sqrt_pos.mpr hB_pos))
      (mul_lt_mul_of_pos_right hlt (Real.sqrt_pos.mpr hB_pos))
  have ht3_le : (1 / (p₂ * √(B : ℝ))) * noisyUpsilonSeq ρ σ_z L B k n ≤
      (1 / (p₁ * √(B : ℝ))) * noisyUpsilonSeq ρ σ_z L B k n :=
    mul_le_mul_of_nonneg_right hinv_lt.le hups_nn
  rcases hpos with hδ_pos | hρ_pos | ⟨hσ_pos, hL_pos⟩
  · have ht1_lt : δ * √(1 + 1 / (p₂ * B)) < δ * √(1 + 1 / (p₁ * B)) := by
      refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) (add_lt_add_right ?_ 1))
        hδ_pos
      exact div_lt_div_of_pos_left one_pos (mul_pos hp₁0 hB_pos)
        (mul_lt_mul_of_pos_right hlt hB_pos)
    linarith
  · have hups_pos : 0 < noisyUpsilonSeq ρ σ_z L B k n := by
      rw [noisyUpsilonSeq_def]
      have he1_pos : 0 < noisyEps1 B q k n := by rw [noisyEps1_def]; positivity
      have heo_pos : 0 < noisyEpsO B q k n ρ σ_z := by
        rw [noisyEpsO_def]
        have := noisyEps2_nonneg B q k n
        have := noisyEpsZ1_nonneg B q k n
        have := noisyEpsZ2_nonneg B q k n
        have h1 : 0 < ρ ^ 2 * (noisyEps1 B q k n + noisyEps2 B q k n) := by positivity
        have h2 : 0 ≤ 2 * √2 * ρ * σ_z *
            (noisyEpsZ1 B q k n * √(noisyEps1 B q k n) +
              noisyEpsZ2 B q k n * √(noisyEps2 B q k n)) := by positivity
        linarith
      have hqr_nn := noisyQuantRem_nonneg B q k n hρ hσ hL
      exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) hextra_nn
    have ht3_lt : (1 / (p₂ * √(B : ℝ))) * noisyUpsilonSeq ρ σ_z L B k n <
        (1 / (p₁ * √(B : ℝ))) * noisyUpsilonSeq ρ σ_z L B k n :=
      mul_lt_mul_of_pos_right hinv_lt hups_pos
    linarith
  · have hups_pos : 0 < noisyUpsilonSeq ρ σ_z L B k n := by
      rw [noisyUpsilonSeq_def]
      have heo_nn := noisyEpsO_nonneg B q k n hρ hσ
      have hqr_pos : 0 < noisyQuantRem B q k n ρ σ_z L := by
        rw [noisyQuantRem_def]
        have := noisyEps2_nonneg B q k n
        have h1 : 0 < 2 * √3 * σ_z := by positivity
        have h2 : 0 ≤ 2 * √(B : ℝ) * ρ * (√(B : ℝ) + √(noisyEps2 B q k n)) := by positivity
        exact mul_pos (mul_pos (mul_pos (by linarith) hL_pos) (by positivity)) (by positivity)
      exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) hextra_nn
    have ht3_lt : (1 / (p₂ * √(B : ℝ))) * noisyUpsilonSeq ρ σ_z L B k n <
        (1 / (p₁ * √(B : ℝ))) * noisyUpsilonSeq ρ σ_z L B k n :=
      mul_lt_mul_of_pos_right hinv_lt hups_pos
    linarith

/-- `noisyFrameAvgUpperBound` attains its global minimum over $p \in (0, 1]$ at $p^* = 1$. -/
theorem noisyFrameAvgUpperBound_minimized_at_one {B n k : ℕ} (hB : 1 ≤ B) (hn : 3 ≤ n)
    {δ : ℝ} (hδ : 0 ≤ δ) (ρ σ_z L : ℝ) :
    ∀ p ∈ Set.Ioc (0 : ℝ) 1,
      noisyFrameAvgUpperBound B n k δ ρ σ_z L 1 ≤
        noisyFrameAvgUpperBound B n k δ ρ σ_z L p :=
  fun _ hp ↦ noisyFrameAvgUpperBound_antitoneOn hB hn hδ ρ σ_z L hp ⟨zero_lt_one, le_rfl⟩ hp.2

/-- Under $\delta > 0 \lor \rho > 0 \lor (\sigma_z > 0 \land L > 0)$, $p^* = 1$ is the strict
unique minimizer of `noisyFrameAvgUpperBound` on $(0, 1]$. -/
theorem noisyFrameAvgUpperBound_gt_at_one {B n k : ℕ}
    (hB : 1 ≤ B) (hn : 3 ≤ n) (hk : 1 ≤ k)
    {δ ρ σ_z L : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ_z) (hL : 0 ≤ L)
    (hpos : 0 < δ ∨ 0 < ρ ∨ (0 < σ_z ∧ 0 < L)) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    noisyFrameAvgUpperBound B n k δ ρ σ_z L 1 <
      noisyFrameAvgUpperBound B n k δ ρ σ_z L p :=
  noisyFrameAvgUpperBound_strictAntiOn hB hn hk hδ hρ hσ hL hpos
    ⟨hp.1, hp.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hp.2

end NoisyMaskFrameAvgBound

/-! ### 3. Multi-Scale 3D Patch Decomposition and Regularized Bagged-DVP Projection -/

section MultiScaleBaggedDvp

/-- Extract the 3D video sub-cube of depth `B` over a spatial patch `patchIdx : Fin m → Fin n`
from a full video vector `x : EuclideanSpace ℝ (Fin B × Fin n)`. -/
def extractPatchCube {B n m : ℕ} (patchIdx : Fin m → Fin n)
    (x : EuclideanSpace ℝ (Fin B × Fin n)) : EuclideanSpace ℝ (Fin B × Fin m) :=
  WithLp.toLp 2 fun p ↦ x (p.1, patchIdx p.2)

lemma extractPatchCube_def {B n m : ℕ} (patchIdx : Fin m → Fin n)
    (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    extractPatchCube patchIdx x = WithLp.toLp 2 fun p ↦ x (p.1, patchIdx p.2) := by
  rfl

@[simp]
lemma extractPatchCube_apply {B n m : ℕ} (patchIdx : Fin m → Fin n)
    (x : EuclideanSpace ℝ (Fin B × Fin n)) (b : Fin B) (r : Fin m) :
    extractPatchCube patchIdx x (b, r) = x (b, patchIdx r) := by
  rfl

/-- Extract the 2D compressed measurement sub-vector `y_i` corresponding to a spatial patch
`patchIdx : Fin m → Fin n`. -/
def extractPatchMeas {n m : ℕ} (patchIdx : Fin m → Fin n)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun r ↦ y (patchIdx r)

lemma extractPatchMeas_def {n m : ℕ} (patchIdx : Fin m → Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    extractPatchMeas patchIdx y = WithLp.toLp 2 fun r ↦ y (patchIdx r) := by
  rfl

@[simp]
lemma extractPatchMeas_apply {n m : ℕ} (patchIdx : Fin m → Fin n)
    (y : EuclideanSpace ℝ (Fin n)) (r : Fin m) :
    extractPatchMeas patchIdx y r = y (patchIdx r) := by
  rfl

/-- Extract the local binary mask `D_i` on a spatial patch `patchIdx : Fin m → Fin n`. -/
def extractPatchMask {B n m : ℕ} (patchIdx : Fin m → Fin n)
    (D : Fin B → Fin n → ℝ) : Fin B → Fin m → ℝ :=
  fun b r ↦ D b (patchIdx r)

lemma extractPatchMask_def {B n m : ℕ} (patchIdx : Fin m → Fin n)
    (D : Fin B → Fin n → ℝ) :
    extractPatchMask patchIdx D = fun b r ↦ D b (patchIdx r) := by
  rfl

@[simp]
lemma extractPatchMask_apply {B n m : ℕ} (patchIdx : Fin m → Fin n)
    (D : Fin B → Fin n → ℝ) (b : Fin B) (r : Fin m) :
    extractPatchMask patchIdx D b r = D b (patchIdx r) := by
  rfl

/-- Because the SCI sensing matrix `H = [D₁, ..., D_B]` acts pixelwise across spatial coordinates,
applying the local patch operator `H_i` to an extracted 3D patch equals extracting the 2D patch
from the global measurement `H x`. -/
theorem sciForward_extractPatch {B n m : ℕ} (patchIdx : Fin m → Fin n)
    (D : Fin B → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    sciForward (extractPatchMask patchIdx D) (extractPatchCube patchIdx x) =
      extractPatchMeas patchIdx (sciForward D x) := by
  ext r
  simp

/-- Measurement-regularized local DVP loss on a 3D video patch:
`‖x^G_i - g^{k,i}_θ(u_{k,i})‖₂² + ω ‖y_i - H_i g^{k,i}_θ(u_{k,i})‖₂²`. -/
def dvpPatchLoss {B m k : ℕ} (ω_reg : ℝ)
    (xG_patch : EuclideanSpace ℝ (Fin B × Fin m))
    (y_patch : EuclideanSpace ℝ (Fin m))
    (D_patch : Fin B → Fin m → ℝ)
    (g_patch : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin m))
    (θ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖xG_patch - g_patch θ‖ ^ 2 + ω_reg * ‖y_patch - sciForward D_patch (g_patch θ)‖ ^ 2

lemma dvpPatchLoss_def {B m k : ℕ} (ω_reg : ℝ)
    (xG_patch : EuclideanSpace ℝ (Fin B × Fin m))
    (y_patch : EuclideanSpace ℝ (Fin m))
    (D_patch : Fin B → Fin m → ℝ)
    (g_patch : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin m))
    (θ : EuclideanSpace ℝ (Fin k)) :
    dvpPatchLoss ω_reg xG_patch y_patch D_patch g_patch θ =
      ‖xG_patch - g_patch θ‖ ^ 2 + ω_reg * ‖y_patch - sciForward D_patch (g_patch θ)‖ ^ 2 := by
  rfl

/-- Predicate asserting that `xP_patch` minimizes `dvpPatchLoss` over
`θ ∈ EuclideanSpace.unitCube k`. -/
def IsDvpPatchMinimizer {B m k : ℕ} (ω_reg : ℝ)
    (xG_patch : EuclideanSpace ℝ (Fin B × Fin m))
    (y_patch : EuclideanSpace ℝ (Fin m))
    (D_patch : Fin B → Fin m → ℝ)
    (g_patch : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin m))
    (xP_patch : EuclideanSpace ℝ (Fin B × Fin m)) : Prop :=
  ∃ θhat ∈ EuclideanSpace.unitCube k, xP_patch = g_patch θhat ∧
    ∀ θ ∈ EuclideanSpace.unitCube k,
      dvpPatchLoss ω_reg xG_patch y_patch D_patch g_patch θhat ≤
        dvpPatchLoss ω_reg xG_patch y_patch D_patch g_patch θ

@[simp]
lemma isDvpPatchMinimizer_iff {B m k : ℕ} (ω_reg : ℝ)
    (xG_patch : EuclideanSpace ℝ (Fin B × Fin m))
    (y_patch : EuclideanSpace ℝ (Fin m))
    (D_patch : Fin B → Fin m → ℝ)
    (g_patch : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin m))
    (xP_patch : EuclideanSpace ℝ (Fin B × Fin m)) :
    IsDvpPatchMinimizer ω_reg xG_patch y_patch D_patch g_patch xP_patch ↔
      ∃ θhat ∈ EuclideanSpace.unitCube k, xP_patch = g_patch θhat ∧
        ∀ θ ∈ EuclideanSpace.unitCube k,
          dvpPatchLoss ω_reg xG_patch y_patch D_patch g_patch θhat ≤
            dvpPatchLoss ω_reg xG_patch y_patch D_patch g_patch θ := by
  rfl

/-- Existence of a local regularized DVP patch minimizer whenever `g_patch` is continuous on
`EuclideanSpace.unitCube k`. -/
theorem exists_dvpPatchMinimizer {B m k : ℕ} (ω_reg : ℝ)
    (xG_patch : EuclideanSpace ℝ (Fin B × Fin m))
    (y_patch : EuclideanSpace ℝ (Fin m))
    (D_patch : Fin B → Fin m → ℝ)
    (g_patch : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin B × Fin m))
    (hg : ContinuousOn g_patch (EuclideanSpace.unitCube k)) :
    ∃ xP_patch : EuclideanSpace ℝ (Fin B × Fin m),
      IsDvpPatchMinimizer ω_reg xG_patch y_patch D_patch g_patch xP_patch := by
  have hlin : Continuous (fun c : EuclideanSpace ℝ (Fin B × Fin m) ↦ sciForward D_patch c) := by
    have hcont : Continuous (fun c : EuclideanSpace ℝ (Fin B × Fin m) ↦
        fun r : Fin m ↦ sciForward D_patch c r) := by
      refine continuous_pi fun r ↦ ?_
      simp_rw [sciForward_apply]
      fun_prop
    exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp hcont
  let outer : EuclideanSpace ℝ (Fin B × Fin m) → ℝ :=
    fun c ↦ ‖xG_patch - c‖ ^ 2 + ω_reg * ‖y_patch - sciForward D_patch c‖ ^ 2
  have houter : Continuous outer := by
    dsimp [outer]
    exact ((continuous_const.sub continuous_id).norm.pow 2).add
      (continuous_const.mul (((continuous_const.sub hlin).norm).pow 2))
  have hobj : ContinuousOn (dvpPatchLoss ω_reg xG_patch y_patch D_patch g_patch)
      (EuclideanSpace.unitCube k) :=
    houter.comp_continuousOn hg
  obtain ⟨θhat, hθmem, hmin⟩ :=
    (EuclideanSpace.isCompact_unitCube k).exists_isMinOn
      ⟨0, EuclideanSpace.zero_mem_unitCube k⟩ hobj
  exact ⟨g_patch θhat, θhat, hθmem, rfl, fun θ hθ ↦ isMinOn_iff.mp hmin θ hθ⟩

/-- Concatenate `N` non-overlapping projected 3D patches indexed by a spatial partition
`partEquiv : Fin N × Fin m ≃ Fin n` into a full-resolution video estimate `x^P_{t+1,k}`. -/
def reassembleScalePatches {B N m n : ℕ} (partEquiv : Fin N × Fin m ≃ Fin n)
    (patches : Fin N → EuclideanSpace ℝ (Fin B × Fin m)) :
    EuclideanSpace ℝ (Fin B × Fin n) :=
  WithLp.toLp 2 fun p ↦
    let idx := partEquiv.symm p.2
    patches idx.1 (p.1, idx.2)

lemma reassembleScalePatches_def {B N m n : ℕ} (partEquiv : Fin N × Fin m ≃ Fin n)
    (patches : Fin N → EuclideanSpace ℝ (Fin B × Fin m)) :
    reassembleScalePatches partEquiv patches =
      WithLp.toLp 2 fun p ↦
        let idx := partEquiv.symm p.2
        patches idx.1 (p.1, idx.2) := by
  rfl

/-- Extracting the `i`-th patch from `reassembleScalePatches partEquiv patches` recovers
`patches i` exactly, and reassembling extracted patches of `x` recovers `x`. -/
@[simp]
theorem extractPatchCube_reassembleScalePatches {B N m n : ℕ}
    (partEquiv : Fin N × Fin m ≃ Fin n)
    (patches : Fin N → EuclideanSpace ℝ (Fin B × Fin m)) (i : Fin N) :
    extractPatchCube (fun r ↦ partEquiv (i, r)) (reassembleScalePatches partEquiv patches) =
      patches i := by
  ext ⟨b, r⟩
  simp [extractPatchCube_def, reassembleScalePatches_def]

@[simp]
theorem reassembleScalePatches_extractPatchCube {B N m n : ℕ}
    (partEquiv : Fin N × Fin m ≃ Fin n)
    (x : EuclideanSpace ℝ (Fin B × Fin n)) :
    reassembleScalePatches partEquiv (fun i ↦ extractPatchCube (fun r ↦ partEquiv (i, r)) x) =
      x := by
  ext ⟨b, j⟩
  simp [reassembleScalePatches_def, extractPatchCube_def]

/-- Multi-scale bagged-DVP projection relation (Section 4, Figure 3, Algorithm 1):
at each scale `s : Fin K`, `xG` is partitioned into `N s` non-overlapping 3D patches of spatial
size `m s` via `partEquiv s`, each patch `i` is projected via `IsDvpPatchMinimizer` using local
measurements `extractPatchMeas` and local masks `extractPatchMask`, the projected patches are
concatenated via `reassembleScalePatches`, and the `K` scale estimates are averaged via
`baggedDvpAverage` to form `xP`. -/
def IsBaggedDvpProjection {B n K : ℕ}
    {N m k_dim : Fin K → ℕ}
    (ω_reg : ℝ)
    (y : EuclideanSpace ℝ (Fin n))
    (D : Fin B → Fin n → ℝ)
    (partEquiv : ∀ s : Fin K, Fin (N s) × Fin (m s) ≃ Fin n)
    (g_patch : ∀ s : Fin K, Fin (N s) →
      EuclideanSpace ℝ (Fin (k_dim s)) → EuclideanSpace ℝ (Fin B × Fin (m s)))
    (xG xP : EuclideanSpace ℝ (Fin B × Fin n)) : Prop :=
  ∃ patches : ∀ s : Fin K, Fin (N s) → EuclideanSpace ℝ (Fin B × Fin (m s)),
    (∀ s : Fin K, ∀ i : Fin (N s),
      let patchIdx : Fin (m s) → Fin n := fun r ↦ partEquiv s (i, r)
      IsDvpPatchMinimizer ω_reg
        (extractPatchCube patchIdx xG)
        (extractPatchMeas patchIdx y)
        (extractPatchMask patchIdx D)
        (g_patch s i)
        (patches s i)) ∧
    xP = baggedDvpAverage (fun s : Fin K ↦ reassembleScalePatches (partEquiv s) (patches s))

@[simp]
lemma isBaggedDvpProjection_iff {B n K : ℕ}
    {N m k_dim : Fin K → ℕ}
    (ω_reg : ℝ)
    (y : EuclideanSpace ℝ (Fin n))
    (D : Fin B → Fin n → ℝ)
    (partEquiv : ∀ s : Fin K, Fin (N s) × Fin (m s) ≃ Fin n)
    (g_patch : ∀ s : Fin K, Fin (N s) →
      EuclideanSpace ℝ (Fin (k_dim s)) → EuclideanSpace ℝ (Fin B × Fin (m s)))
    (xG xP : EuclideanSpace ℝ (Fin B × Fin n)) :
    IsBaggedDvpProjection ω_reg y D partEquiv g_patch xG xP ↔
      ∃ patches : ∀ s : Fin K, Fin (N s) → EuclideanSpace ℝ (Fin B × Fin (m s)),
        (∀ s : Fin K, ∀ i : Fin (N s),
          let patchIdx : Fin (m s) → Fin n := fun r ↦ partEquiv s (i, r)
          IsDvpPatchMinimizer ω_reg
            (extractPatchCube patchIdx xG)
            (extractPatchMeas patchIdx y)
            (extractPatchMask patchIdx D)
            (g_patch s i)
            (patches s i)) ∧
        xP = baggedDvpAverage
          (fun s : Fin K ↦ reassembleScalePatches (partEquiv s) (patches s)) := by
  rfl

/-- Existence of a concrete multi-scale bagged-DVP projection operator
`proj : EuclideanSpace ℝ (Fin B × Fin n) → EuclideanSpace ℝ (Fin B × Fin n)` suitable for direct
use in `sciBdvpStep descent proj α` and `sciBdvpRun D y descent proj α T` whenever every local DVP
generator `g_patch s i` is continuous on `EuclideanSpace.unitCube (k_dim s)`. -/
theorem exists_baggedDvpProjection {B n K : ℕ}
    {N m k_dim : Fin K → ℕ}
    (ω_reg : ℝ)
    (y : EuclideanSpace ℝ (Fin n))
    (D : Fin B → Fin n → ℝ)
    (partEquiv : ∀ s : Fin K, Fin (N s) × Fin (m s) ≃ Fin n)
    (g_patch : ∀ s : Fin K, Fin (N s) →
      EuclideanSpace ℝ (Fin (k_dim s)) → EuclideanSpace ℝ (Fin B × Fin (m s)))
    (hg : ∀ s : Fin K, ∀ i : Fin (N s),
      ContinuousOn (g_patch s i) (EuclideanSpace.unitCube (k_dim s))) :
    ∃ proj : EuclideanSpace ℝ (Fin B × Fin n) → EuclideanSpace ℝ (Fin B × Fin n),
      ∀ xG : EuclideanSpace ℝ (Fin B × Fin n),
        IsBaggedDvpProjection ω_reg y D partEquiv g_patch xG (proj xG) := by
  have hex : ∀ (xG : EuclideanSpace ℝ (Fin B × Fin n)) (s : Fin K) (i : Fin (N s)),
      ∃ p : EuclideanSpace ℝ (Fin B × Fin (m s)),
        let patchIdx : Fin (m s) → Fin n := fun r ↦ partEquiv s (i, r)
        IsDvpPatchMinimizer ω_reg
          (extractPatchCube patchIdx xG)
          (extractPatchMeas patchIdx y)
          (extractPatchMask patchIdx D)
          (g_patch s i) p :=
    fun xG s i ↦ exists_dvpPatchMinimizer ω_reg
      (extractPatchCube (fun r ↦ partEquiv s (i, r)) xG)
      (extractPatchMeas (fun r ↦ partEquiv s (i, r)) y)
      (extractPatchMask (fun r ↦ partEquiv s (i, r)) D)
      (g_patch s i) (hg s i)
  choose patches hpatches using fun xG s i ↦ hex xG s i
  refine ⟨fun xG ↦ baggedDvpAverage
    (fun s : Fin K ↦ reassembleScalePatches (partEquiv s) (patches xG s)), fun xG ↦ ?_⟩
  exact ⟨patches xG, fun s i ↦ hpatches xG s i, rfl⟩

end MultiScaleBaggedDvp

end Papers.arxiv_2406_03694
