module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13257.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Minimum-Norm M-Estimators, Loss Scaling, Whitening Invariance, and System Regularity

Formalizes four foundational bridges for unregularized robust M-estimation:
1. Global unregularized M-estimator existence (`exists_isMinOn_mEstimatorObj`), monotone ridge
   convergence (`norm_sub_ridgeMEstimator_sq_le_of_le`), and measurable `minNormMEstimator`.
2. Invariance of `AsLoss`, `psiSupNorm`, and `AsTuning` under `scaledLoss` (`main.tex:700-741`).
3. Covariance whitening (`whitenDesign`) and `(β*, Σ)` invariance for `Sigma.PosDef`
   (`main.tex:994-1013`).
4. System regularity (`\label{rm:system_condition_satisfied}`, `main.tex:636-642`) and solution
   accessors `systemSol`, `systemAlpha`, `systemKappa`.

## Main declarations

- `Papers.arxiv_2312_13257.exists_isMinOn_mEstimatorObj`, `norm_sub_ridgeMEstimator_sq_le_of_le`,
  `minNormMEstimator`, `tendsto_ridgeMEstimator_minNormMEstimator`, `isMinOn_minNormMEstimator`,
  `norm_minNormMEstimator_le`, `measurable_minNormMEstimator`, `psiSupNorm_scaledLoss`,
  `AsLoss.scaledLoss`, `AsTuning.scaledLoss`, `whitenDesign`, `measurePreserving_whitenDesign`,
  `measurePreserving_whitenPair`, `unwhitenMEstimator`, `measurable_unwhitenMEstimator`,
  `isMinOn_unwhitenMEstimator`, `ae_isMinOn_unwhitenMEstimator`, `outOfSampleRisk_eq_norm_unwhiten`,
  `mEstimatorResidScore_eq_vecMap_unwhiten`, `mEstimatorVTrace_eq_jacobianTrace_unwhiten`,
  `th_system`, `system_conditions_of_asLoss_asNoise`,
  `rm_system_condition_satisfied`, `systemSol`, `systemAlpha`, `systemKappa`.

## Source correspondence & formalization notes

`main.tex` (`arXiv:2312.13257`): lines 636–642, 700–741, 994–1013.
`Sigma.PosDef` is required for whitening (`main.tex:994` uses `Σ^{-1/2}`); see `ErrataWitness.lean`
and `README.md`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2312_13257

/-! ### 1. Existence & Measurable Minimum-Norm Unregularized M-Estimator -/

section MinNormEstimator

private lemma convex_tangent_le {f : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (a x : ℝ) : f a + deriv f a * (x - a) ≤ f x := by
  rcases lt_trichotomy a x with hlt | rfl | hgt
  · have hsl := hconv.deriv_le_slope (mem_univ a) (mem_univ x) hlt (hdiff a)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at hsl; linarith
  · simp
  · have hsl := hconv.slope_le_deriv (mem_univ x) (mem_univ a) hgt (hdiff a)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at hsl; linarith

private lemma linear_lower_bound_of_strictMinZero {ρ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x) :
    ∃ m > (0 : ℝ), ∃ c : ℝ, ∀ x : ℝ, m * |x| + c ≤ ρ x := by
  have hd_pos : 0 < deriv ρ 1 := by
    have hsl := hconv.slope_le_deriv (mem_univ 0) (mem_univ 1) zero_lt_one (hdiff 1)
    rw [slope_def_field, sub_zero, div_one] at hsl
    exact (sub_pos.2 (hmin 1 one_ne_zero)).trans_le hsl
  have hd_neg : deriv ρ (-1) < 0 := by
    have hsl := hconv.deriv_le_slope (mem_univ (-1)) (mem_univ 0) (by norm_num) (hdiff (-1))
    rw [slope_def_field, show (0 : ℝ) - (-1) = 1 by ring, div_one] at hsl
    linarith [hmin (-1) (by norm_num)]
  refine ⟨min (deriv ρ 1) (-deriv ρ (-1)), lt_min hd_pos (neg_pos.2 hd_neg),
    min (ρ 1 - deriv ρ 1) (ρ (-1) + deriv ρ (-1)), fun x ↦ ?_⟩
  rcases le_total 0 x with hx | hx
  · have := convex_tangent_le hconv hdiff 1 x
    have := mul_le_mul_of_nonneg_right (min_le_left (deriv ρ 1) (-deriv ρ (-1))) hx
    rw [abs_of_nonneg hx]; linarith [min_le_left (ρ 1 - deriv ρ 1) (ρ (-1) + deriv ρ (-1))]
  · have := convex_tangent_le hconv hdiff (-1) x
    have := mul_le_mul_of_nonneg_right (min_le_right (deriv ρ 1) (-deriv ρ (-1))) (neg_nonneg.2 hx)
    rw [abs_of_nonpos hx]; linarith [min_le_right (ρ 1 - deriv ρ 1) (ρ (-1) + deriv ρ (-1))]

private lemma norm_le_sum_abs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ i : Fin n, |v i| := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, sq]
  calc ∑ i : Fin n, ‖v i‖ ^ 2 = ∑ i : Fin n, |v i| * |v i| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq]
    _ ≤ ∑ i : Fin n, |v i| * ∑ j : Fin n, |v j| := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)) (abs_nonneg _)
    _ = (∑ i : Fin n, |v i|) * ∑ j : Fin n, |v j| := (Finset.sum_mul _ _ _).symm

private lemma continuous_mEstimatorObj {n p : ℕ} {ρ : ℝ → ℝ} (hcont : Continuous ρ)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    Continuous (mEstimatorObj ρ G ε) := by
  rw [show mEstimatorObj ρ G ε =
      fun h ↦ (1 / (n : ℝ)) * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h) i) from
    funext (mEstimatorObj_def ρ G ε)]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ hcont.comp ?_)
  exact continuous_const.sub
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp G.toEuclideanLin.toContinuousLinearMap).continuous

/-- Existence of a global minimizer of `mEstimatorObj ρ G ε` for convex differentiable `ρ`
uniquely minimized at `0`. -/
theorem exists_isMinOn_mEstimatorObj {n p : ℕ} {ρ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    ∃ h₀ : EuclideanSpace ℝ (Fin p), IsMinOn (mEstimatorObj ρ G ε) Set.univ h₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun h _ ↦ by simp [mEstimatorObj_def]⟩
  obtain ⟨m, hm_pos, c, hlin_bd⟩ := linear_lower_bound_of_strictMinZero hconv hdiff hmin
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := LinearMap.ker G.toEuclideanLin
  let L_sub : Kᗮ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := G.toEuclideanLin.comp Kᗮ.subtype
  have hker_bot : LinearMap.ker L_sub = ⊥ := by
    rw [LinearMap.ker_eq_bot]; intro x y hxy
    have hsub : (x - y : EuclideanSpace ℝ (Fin p)) ∈ K ⊓ Kᗮ := ⟨by
      change G.toEuclideanLin ((x : EuclideanSpace ℝ (Fin p)) - y) = 0
      rw [map_sub, sub_eq_zero]; exact hxy, Kᗮ.sub_mem x.2 y.2⟩
    rw [K.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hsub; exact Subtype.ext hsub
  obtain ⟨C_inv, hC_pos, hanti⟩ := L_sub.exists_antilipschitzWith hker_bot
  let J_sub : Kᗮ → ℝ := fun x ↦ mEstimatorObj ρ G ε (x : EuclideanSpace ℝ (Fin p))
  let slope_c : ℝ := m / ((n : ℝ) * (C_inv : ℝ))
  let offset_c : ℝ := c - (m / (n : ℝ)) * ∑ i : Fin n, |ε i|
  have hslope_pos : 0 < slope_c :=
    div_pos hm_pos (mul_pos (Nat.cast_pos.mpr hn) (NNReal.coe_pos.mpr hC_pos))
  have hcoerc_low : ∀ x : Kᗮ, slope_c * ‖x‖ + offset_c ≤ J_sub x := fun x ↦ by
    let u : EuclideanSpace ℝ (Fin p) := x
    have hx_le : ‖x‖ ≤ (C_inv : ℝ) * ‖G.toEuclideanLin u‖ := by
      simpa [L_sub, u] using hanti.le_mul_dist x 0
    have htri : ∑ i : Fin n, |(G.toEuclideanLin u) i| ≤
        (∑ i : Fin n, |ε i|) + ∑ i : Fin n, |ε i - (G.toEuclideanLin u) i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa [sub_sub_cancel] using abs_sub (ε i) (ε i - (G.toEuclideanLin u) i)
    have hρ_sum : m * ∑ i : Fin n, |ε i - (G.toEuclideanLin u) i| + (n : ℝ) * c ≤
        ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin u) i) := by
      rw [Finset.mul_sum, show (n : ℝ) * c = ∑ _ : Fin n, c by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ hlin_bd _
    have h1 : m * ‖G.toEuclideanLin u‖ ≤ (∑ i : Fin n, ρ (ε i - (G.toEuclideanLin u) i)) +
        m * ∑ i : Fin n, |ε i| - (n : ℝ) * c := by
      linarith [mul_le_mul_of_nonneg_left ((norm_le_sum_abs _).trans htri) hm_pos.le]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiv := div_le_div_of_nonneg_right h1 hn_pos.le
    have h3 : slope_c * ‖x‖ ≤ (m * ‖G.toEuclideanLin u‖) / (n : ℝ) := by
      calc slope_c * ‖x‖ ≤ slope_c * ((C_inv : ℝ) * ‖G.toEuclideanLin u‖) :=
            mul_le_mul_of_nonneg_left hx_le hslope_pos.le
        _ = (m * ‖G.toEuclideanLin u‖) / (n : ℝ) := by
            dsimp [slope_c]; field_simp [(NNReal.coe_pos.mpr hC_pos).ne', hn_pos.ne']
    change slope_c * ‖x‖ + (c - (m / (n : ℝ)) * ∑ i : Fin n, |ε i|) ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin u) i)
    rw [show (1 / (n : ℝ)) * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin u) i) =
        ((∑ i : Fin n, ρ (ε i - (G.toEuclideanLin u) i)) +
          m * ∑ i : Fin n, |ε i| - (n : ℝ) * c) / (n : ℝ) -
          (m / (n : ℝ)) * ∑ i : Fin n, |ε i| + c by field_simp [hn_pos.ne']; ring]
    linarith
  have hcoerc : Tendsto J_sub (cocompact Kᗮ) atTop := by
    rw [Filter.tendsto_atTop]; intro B
    filter_upwards [(isCompact_closedBall (0 : Kᗮ)
      (max 0 ((B - offset_c) / slope_c))).compl_mem_cocompact] with x hx
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
    linarith [hcoerc_low x, (div_lt_iff₀' hslope_pos).mp ((le_max_right _ _).trans_lt hx)]
  obtain ⟨K_c, hK_comp, hK_sub⟩ := mem_cocompact.mp (hcoerc (Ici_mem_atTop (J_sub 0 + 1)))
  have h0K : (0 : Kᗮ) ∈ closure K_c := by
    by_contra hnot; have hle := hK_sub (fun h0 ↦ hnot (subset_closure h0))
    simp only [mem_preimage, mem_Ici] at hle; linarith
  obtain ⟨x₀, _, hx₀_min⟩ := hK_comp.closure.exists_isMinOn ⟨0, h0K⟩
    ((continuous_mEstimatorObj hdiff.continuous G ε).comp continuous_subtype_val).continuousOn
  refine ⟨(x₀ : EuclideanSpace ℝ (Fin p)), fun h _ ↦ ?_⟩
  let v : Kᗮ := ⟨h - K.starProjection h, K.sub_starProjection_mem_orthogonal h⟩
  have hv_min : J_sub x₀ ≤ J_sub v := by
    by_cases hv : v ∈ closure K_c
    · exact hx₀_min hv
    · have hgt := hK_sub (fun hk ↦ hv (subset_closure hk))
      have h0 : J_sub x₀ ≤ J_sub 0 := hx₀_min h0K
      simp only [mem_preimage, mem_Ici] at hgt; linarith
  have hGv : G.toEuclideanLin (v : EuclideanSpace ℝ (Fin p)) = G.toEuclideanLin h := by
    change G.toEuclideanLin (h - K.starProjection h) = G.toEuclideanLin h
    rw [map_sub, LinearMap.mem_ker.mp (K.starProjection_apply_mem h), sub_zero]
  have hobj_eq : J_sub v = mEstimatorObj ρ G ε h := by simp only [J_sub, mEstimatorObj_def, hGv]
  exact hv_min.trans_eq hobj_eq

/-- Monotonicity and Bregman bound along the ridge path (`0 < μ₁ ≤ μ₂`):
`‖h₂‖² ≤ ‖h₁‖²`, `mEstimatorObj ρ G ε h₁ ≤ mEstimatorObj ρ G ε h₂`, and
`‖h₁ - h₂‖² ≤ ‖h₁‖² - ‖h₂‖²`. -/
theorem norm_sub_ridgeMEstimator_sq_le_of_le {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ}
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    ‖ridgeMEstimator ρ μ₂ G ε‖ ^ 2 ≤ ‖ridgeMEstimator ρ μ₁ G ε‖ ^ 2 ∧
      mEstimatorObj ρ G ε (ridgeMEstimator ρ μ₁ G ε) ≤
        mEstimatorObj ρ G ε (ridgeMEstimator ρ μ₂ G ε) ∧
      ‖ridgeMEstimator ρ μ₁ G ε - ridgeMEstimator ρ μ₂ G ε‖ ^ 2 ≤
        ‖ridgeMEstimator ρ μ₁ G ε‖ ^ 2 - ‖ridgeMEstimator ρ μ₂ G ε‖ ^ 2 := by
  have hμ₂ : 0 < μ₂ := lt_of_lt_of_le hμ₁ hμ₁₂
  set h₁ := ridgeMEstimator ρ μ₁ G ε; set h₂ := ridgeMEstimator ρ μ₂ G ε
  have hmin₁ := isMinOn_ridgeMEstimator hμ₁ hconv hdiff G ε
  have hmin₂ := isMinOn_ridgeMEstimator hμ₂ hconv hdiff G ε
  have h12 : mEstimatorObj ρ G ε h₁ + (μ₁ / 2) * ‖h₁‖ ^ 2 ≤ mEstimatorObj ρ G ε h₂ +
      (μ₁ / 2) * ‖h₂‖ ^ 2 := by simpa [ridgeMEstimatorObj_def] using hmin₁ (mem_univ h₂)
  have h21 : mEstimatorObj ρ G ε h₂ + (μ₂ / 2) * ‖h₂‖ ^ 2 ≤ mEstimatorObj ρ G ε h₁ +
      (μ₂ / 2) * ‖h₁‖ ^ 2 := by simpa [ridgeMEstimatorObj_def] using hmin₂ (mem_univ h₁)
  have hnorm : ‖h₂‖ ^ 2 ≤ ‖h₁‖ ^ 2 := by
    rcases eq_or_lt_of_le hμ₁₂ with rfl | hlt
    · exact le_rfl
    · exact le_of_mul_le_mul_left (by linarith) (show 0 < (μ₂ - μ₁) / 2 by linarith)
  have hobj : mEstimatorObj ρ G ε h₁ ≤ mEstimatorObj ρ G ε h₂ := by
    linarith [mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ μ₁ / 2)]
  have hmono : ∑ i : Fin n, deriv ρ (ε i - (G.toEuclideanLin h₂) i) *
      ((G.toEuclideanLin h₂) i - (G.toEuclideanLin h₁) i) ≤ 0 := by
    have hsum_le := le_of_mul_le_mul_left (by simpa only [mEstimatorObj_def] using hobj)
      (by positivity : (0 : ℝ) < 1 / (n : ℝ))
    have hsum_aff := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ by
      simpa only [sub_sub_sub_cancel_left] using convex_tangent_le hconv hdiff
        (ε i - (G.toEuclideanLin h₂) i) (ε i - (G.toEuclideanLin h₁) i)
    rw [Finset.sum_add_distrib] at hsum_aff; linarith
  have hinner : ⟪Gᵀ.toEuclideanLin (vecMap (deriv ρ) (ε - G.toEuclideanLin h₂)), h₂ - h₁⟫_ℝ =
      ∑ i : Fin n, deriv ρ (ε i - (G.toEuclideanLin h₂) i) *
        ((G.toEuclideanLin h₂) i - (G.toEuclideanLin h₁) i) := by
    rw [show Gᵀ = Gᴴ from by ext i j; simp [Matrix.conjTranspose_apply],
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      map_sub, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [kkt_ridgeMEstimatorObj hn hdiff hmin₂, real_inner_smul_left] at hinner
  have hle0 : ⟪h₂, h₂ - h₁⟫_ℝ ≤ 0 := by
    by_contra hpos; push Not at hpos; linarith [mul_pos (mul_pos (Nat.cast_pos.mpr hn) hμ₂) hpos]
  have hid : ‖h₁‖ ^ 2 - ‖h₂‖ ^ 2 - ‖h₁ - h₂‖ ^ 2 = -2 * ⟪h₂, h₂ - h₁⟫_ℝ := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm h₁ h₂]; ring
  exact ⟨hnorm, hobj, by linarith⟩

/-- Minimum-norm unregularized M-estimator `lim_{k → ∞} ridgeMEstimator ρ (1/(k+1)) G ε`. -/
def minNormMEstimator {n p : ℕ} (ρ : ℝ → ℝ) (G : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  Filter.limUnder atTop (fun k : ℕ ↦ ridgeMEstimator ρ (1 / ((k : ℝ) + 1)) G ε)

theorem minNormMEstimator_def {n p : ℕ} (ρ : ℝ → ℝ) (G : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) :
    minNormMEstimator ρ G ε =
      Filter.limUnder atTop (fun k : ℕ ↦ ridgeMEstimator ρ (1 / ((k : ℝ) + 1)) G ε) := by rfl

/-- Pointwise convergence of `ridgeMEstimator ρ (1 / (k + 1)) G ε` to `minNormMEstimator ρ G ε`. -/
theorem tendsto_ridgeMEstimator_minNormMEstimator {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ ridgeMEstimator ρ (1 / ((k : ℝ) + 1)) G ε) atTop
      (𝓝 (minNormMEstimator ρ G ε)) := by
  let h : ℕ → EuclideanSpace ℝ (Fin p) := fun k ↦ ridgeMEstimator ρ (1 / ((k : ℝ) + 1)) G ε
  obtain ⟨h₀, hh₀⟩ := exists_isMinOn_mEstimatorObj hconv hdiff hmin G ε
  have hmono_sq : Monotone (fun k : ℕ ↦ ‖h k‖ ^ 2) := monotone_nat_of_le_succ fun k ↦
    (norm_sub_ridgeMEstimator_sq_le_of_le hn (by positivity)
      (by gcongr; omega) hconv hdiff G ε).1
  have hbdd_sq : ∀ k : ℕ, ‖h k‖ ^ 2 ≤ ‖h₀‖ ^ 2 := fun k ↦ by
    have hμ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hbd := norm_sub_ridgeMEstimator_sq_le hn hμ hconv hdiff hh₀
      (isMinOn_ridgeMEstimator hμ hconv hdiff G ε)
    linarith [sq_nonneg ‖h₀ - h k‖]
  have hcauchy_sq := (tendsto_atTop_ciSup hmono_sq
    ⟨‖h₀‖ ^ 2, by rintro _ ⟨k, rfl⟩; exact hbdd_sq k⟩).cauchySeq
  have hcauchy : CauchySeq h := by
    rw [Metric.cauchySeq_iff]; intro δ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_sq (δ ^ 2) (sq_pos_of_pos hδ)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [dist_eq_norm]; refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
    rcases le_total m k with hmk | hkm
    · have hle := (norm_sub_ridgeMEstimator_sq_le_of_le hn (by positivity)
        (by gcongr : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1)) hconv hdiff G ε).2.2
      rw [norm_sub_rev]
      exact hle.trans_lt ((le_abs_self _).trans_lt (Real.dist_eq _ _ ▸ hN k hk m hm))
    · have hle := (norm_sub_ridgeMEstimator_sq_le_of_le hn (by positivity)
        (by gcongr : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1)) hconv hdiff G ε).2.2
      exact hle.trans_lt ((le_abs_self _).trans_lt (Real.dist_eq _ _ ▸ hN m hm k hk))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rw [minNormMEstimator_def]; exact hL.limUnder_eq.symm ▸ hL

/-- `minNormMEstimator ρ G ε` is a global minimizer of `mEstimatorObj ρ G ε`. -/
theorem isMinOn_minNormMEstimator {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (mEstimatorObj ρ G ε) Set.univ (minNormMEstimator ρ G ε) := by
  intro h _
  have hlhs : Tendsto (fun k : ℕ ↦
      mEstimatorObj ρ G ε (ridgeMEstimator ρ (1 / ((k : ℝ) + 1)) G ε)) atTop
      (𝓝 (mEstimatorObj ρ G ε (minNormMEstimator ρ G ε))) :=
    ((continuous_mEstimatorObj hdiff.continuous G ε).tendsto _).comp
      (tendsto_ridgeMEstimator_minNormMEstimator hn hconv hdiff hmin G ε)
  have hrhs : Tendsto (fun k : ℕ ↦ mEstimatorObj ρ G ε h +
      ((1 / ((k : ℝ) + 1)) / 2) * ‖h‖ ^ 2) atTop (𝓝 (mEstimatorObj ρ G ε h)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2).mul_const (‖h‖ ^ 2))
  refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ ?_)
  have hopt : mEstimatorObj ρ G ε (ridgeMEstimator ρ (1 / ((k : ℝ) + 1)) G ε) +
      (1 / ((k : ℝ) + 1) / 2) * ‖ridgeMEstimator ρ (1 / ((k : ℝ) + 1)) G ε‖ ^ 2 ≤
      mEstimatorObj ρ G ε h + (1 / ((k : ℝ) + 1) / 2) * ‖h‖ ^ 2 := by
    simpa [ridgeMEstimatorObj_def] using
      isMinOn_ridgeMEstimator (μ := 1 / ((k : ℝ) + 1)) (by positivity) hconv hdiff G ε (mem_univ h)
  linarith [show 0 ≤ (1 / ((k : ℝ) + 1) / 2) *
    ‖ridgeMEstimator ρ (1 / ((k : ℝ) + 1)) G ε‖ ^ 2 by positivity]

/-- `minNormMEstimator ρ G ε` has norm at most that of any global minimizer of
`mEstimatorObj ρ G ε`. -/
theorem norm_minNormMEstimator_le {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    {h₀ : EuclideanSpace ℝ (Fin p)} (hh₀ : IsMinOn (mEstimatorObj ρ G ε) Set.univ h₀) :
    ‖minNormMEstimator ρ G ε‖ ≤ ‖h₀‖ := by
  refine le_of_tendsto (tendsto_ridgeMEstimator_minNormMEstimator hn hconv hdiff hmin G ε).norm
    (Eventually.of_forall fun k ↦ ?_)
  have hμ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hsq := norm_sub_ridgeMEstimator_sq_le hn hμ hconv hdiff hh₀
    (isMinOn_ridgeMEstimator hμ hconv hdiff G ε)
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by linarith [sq_nonneg ‖h₀ - ridgeMEstimator ρ (1 / ((k : ℝ) + 1)) G ε‖])

/-- Joint Borel measurability of `(G, ε) ↦ minNormMEstimator ρ G ε`. -/
theorem measurable_minNormMEstimator {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {M : ℝ}
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (hlip : LipschitzWith 1 (deriv ρ)) (hbdd : ∀ x : ℝ, |deriv ρ x| ≤ M) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      minNormMEstimator ρ q.1 q.2) := by
  have hcont : ∀ k : ℕ, Continuous
      (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
        ridgeMEstimator ρ (1 / ((k : ℝ) + 1)) q.1 q.2) := fun k ↦ by
    open scoped Matrix.Norms.Frobenius in
    exact (locallyLipschitz_ridgeMEstimator hn (by positivity)
      hconv hdiff hlip hbdd).continuous.comp continuous_swap
  exact measurable_of_tendsto_metrizable (fun k ↦ (hcont k).measurable)
    (tendsto_pi_nhds.mpr fun q ↦
      tendsto_ridgeMEstimator_minNormMEstimator hn hconv hdiff hmin q.1 q.2)

end MinNormEstimator

/-! ### 2. Scaling Invariance of `AsLoss` and `AsTuning` (`main.tex:700-741`) -/

section ScaledLossInvariance

private lemma deriv_scaledLoss_eq {ρ : ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    deriv (ProbabilityTheory.scaledLoss ρ lam) x = lam * deriv ρ (x / lam) := by
  rw [show ProbabilityTheory.scaledLoss ρ lam = fun u ↦ lam ^ 2 * ρ (u / lam) from
    funext (scaledLoss_def ρ lam)]
  by_cases hd : DifferentiableAt ℝ ρ (x / lam)
  · have h2 := (hd.hasDerivAt.comp x (by simpa using (hasDerivAt_id x).div_const lam)).const_mul
      (lam ^ 2)
    simp only [Function.comp_def] at h2; rw [h2.deriv]; field_simp [hlam]
  · have hnd : ¬ DifferentiableAt ℝ (fun u : ℝ ↦ lam ^ 2 * ρ (u / lam)) x := by
      intro hd'
      have hd_at : DifferentiableAt ℝ (fun u : ℝ ↦ lam ^ 2 * ρ (u / lam)) (lam * (x / lam)) := by
        simpa [mul_div_cancel₀ _ hlam] using hd'
      have hcomp := (hd_at.comp (x / lam)
        ((differentiableAt_id (𝕜 := ℝ) (x := x / lam)).const_mul lam)).const_mul (lam ^ 2)⁻¹
      have heq : (fun y : ℝ ↦ (lam ^ 2)⁻¹ * (lam ^ 2 * ρ ((lam * y) / lam))) = ρ := by
        ext y; rw [mul_div_cancel_left₀ _ hlam, inv_mul_cancel_left₀ (pow_ne_zero 2 hlam)]
      exact hd (heq ▸ hcomp)
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, mul_zero]

/-- `psiSupNorm (scaledLoss ρ lam) = lam * psiSupNorm ρ` for `0 < lam` and bounded `deriv ρ`. -/
theorem psiSupNorm_scaledLoss {ρ : ℝ → ℝ} (hbdd : BddAbove (Set.range fun x : ℝ ↦ |deriv ρ x|))
    {lam : ℝ} (hlam : 0 < lam) :
    psiSupNorm (scaledLoss ρ lam) = lam * psiSupNorm ρ := by
  have hderiv : ∀ x : ℝ, deriv (scaledLoss ρ lam) x = lam * deriv ρ (x / lam) :=
    deriv_scaledLoss_eq hlam.ne'
  have hbdd_lam : BddAbove (Set.range fun x : ℝ ↦ |deriv (scaledLoss ρ lam) x|) :=
    ⟨lam * psiSupNorm ρ, by
      rintro _ ⟨x, rfl⟩; dsimp only; rw [hderiv x, abs_mul, abs_of_pos hlam]
      exact mul_le_mul_of_nonneg_left (abs_deriv_le_psiSupNorm hbdd (x / lam)) hlam.le⟩
  rw [psiSupNorm_def]
  refine le_antisymm (ciSup_le fun x ↦ by
      rw [hderiv x, abs_mul, abs_of_pos hlam]
      exact mul_le_mul_of_nonneg_left (abs_deriv_le_psiSupNorm hbdd (x / lam)) hlam.le) ?_
  have hsup_div : psiSupNorm ρ ≤ (⨆ x : ℝ, |deriv (scaledLoss ρ lam) x|) / lam := by
    rw [psiSupNorm_def]; refine ciSup_le fun u ↦ ?_
    have hu : |deriv ρ u| = |deriv (scaledLoss ρ lam) (lam * u)| / lam := by
      rw [hderiv (lam * u), mul_div_cancel_left₀ u hlam.ne', abs_mul, abs_of_pos hlam]
      field_simp [hlam.ne']
    exact hu ▸ div_le_div_of_nonneg_right (le_ciSup hbdd_lam (lam * u)) hlam.le
  simpa [mul_comm] using (le_div_iff₀ hlam).mp hsup_div

/-- Rescaling a loss satisfying `AsLoss` by `lam > 0` preserves `AsLoss`. -/
theorem AsLoss.scaledLoss {ρ : ℝ → ℝ} (hρ : AsLoss ρ) {lam : ℝ} (hlam : 0 < lam) :
    AsLoss (ProbabilityTheory.scaledLoss ρ lam) := by
  have hM_pos : 0 < psiSupNorm ρ := hρ.psiSupNorm_pos
  have hLip : LipschitzWith ⟨psiSupNorm ρ, hM_pos.le⟩ ρ :=
    lipschitzWith_of_nnNorm_deriv_le hρ.differentiable fun x ↦ hρ.abs_deriv_le x
  obtain ⟨_, _, _, _, _, hscale⟩ :=
    scaledLoss_regularity_and_coercivity hM_pos hρ.convex hρ.differentiable hρ.strictMinZero hLip
  obtain ⟨hconv_l, hdiff_l, hderiv_l, hmin_l, _, _⟩ := hscale hlam
  have hbdd_l : BddAbove (Set.range fun x : ℝ ↦
      |deriv (ProbabilityTheory.scaledLoss ρ lam) x|) :=
    ⟨lam * psiSupNorm ρ, by
      rintro _ ⟨x, rfl⟩; dsimp only; rw [hderiv_l x, abs_mul, abs_of_pos hlam]
      exact mul_le_mul_of_nonneg_left (hρ.abs_deriv_le (x / lam)) hlam.le⟩
  have hlip_l : LipschitzWith 1 (deriv (ProbabilityTheory.scaledLoss ρ lam)) := by
    rw [lipschitzWith_iff_norm_sub_le]; intro x y
    simp only [NNReal.coe_one, one_mul, Real.norm_eq_abs, hderiv_l, ← mul_sub, abs_mul,
      abs_of_pos hlam]
    have hxy := (lipschitzWith_iff_norm_sub_le.mp hρ.lipschitzOne) (x / lam) (y / lam)
    simp only [NNReal.coe_one, one_mul, Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_pos hlam] at hxy
    exact (mul_le_mul_of_nonneg_left hxy hlam.le).trans_eq (mul_div_cancel₀ _ hlam.ne')
  have hminLip_l : ∀ K : ℝ≥0,
      LipschitzWith K (deriv (ProbabilityTheory.scaledLoss ρ lam)) → 1 ≤ K := fun K hK ↦ by
    refine hρ.minLipOne K (lipschitzWith_iff_norm_sub_le.mpr fun u v ↦ ?_)
    have huv := (lipschitzWith_iff_norm_sub_le.mp hK) (lam * u) (lam * v)
    simp only [Real.norm_eq_abs, hderiv_l, mul_div_cancel_left₀ _ hlam.ne', ← mul_sub, abs_mul,
      abs_of_pos hlam] at huv
    exact le_of_mul_le_mul_left (by simpa [mul_left_comm] using huv) hlam
  have hcurv_l : ∃ η : ℝ, 0 < η ∧ ∀ᵐ x : ℝ ∂volume, η ≤
      (deriv (ProbabilityTheory.scaledLoss ρ lam) x) ^ 2 /
        (psiSupNorm (ProbabilityTheory.scaledLoss ρ lam)) ^ 2 +
        deriv (deriv (ProbabilityTheory.scaledLoss ρ lam)) x := by
    obtain ⟨η, hη, hae⟩ := hρ.curvatureLowerBound
    have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ x / lam) volume volume :=
      ⟨(measurable_id.div_const lam).aemeasurable, by
        rw [show (fun x : ℝ ↦ x / lam) = (· * lam⁻¹) from funext fun _ ↦ div_eq_mul_inv _ _,
          Real.map_volume_mul_right (inv_ne_zero hlam.ne'), inv_inv]
        exact Measure.AbsolutelyContinuous.smul_left (Measure.AbsolutelyContinuous.refl _) _⟩
    refine ⟨η, hη, ?_⟩
    filter_upwards [hqmp.ae (hρ.lipschitzOne.ae_differentiableAt.and hae)] with x ⟨hd, hcurv⟩
    have hhd : HasDerivAt (deriv (ProbabilityTheory.scaledLoss ρ lam))
        (deriv (deriv ρ) (x / lam)) x := by
      rw [show deriv (ProbabilityTheory.scaledLoss ρ lam) = fun t ↦ lam * deriv ρ (t / lam)
        from funext hderiv_l]
      have h2 := (hd.hasDerivAt.comp x (by simpa using (hasDerivAt_id x).div_const lam)).const_mul
        lam
      simp only [Function.comp_def] at h2
      exact (show lam * (deriv (deriv ρ) (x / lam) * lam⁻¹) = deriv (deriv ρ) (x / lam) by
        field_simp [hlam.ne']) ▸ h2
    rw [hderiv_l x, psiSupNorm_scaledLoss hρ.bddDeriv hlam, hhd.deriv]
    exact (show (lam * deriv ρ (x / lam)) ^ 2 / (lam * psiSupNorm ρ) ^ 2 =
      (deriv ρ (x / lam)) ^ 2 / (psiSupNorm ρ) ^ 2 by field_simp [hlam.ne']) ▸ hcurv
  exact ⟨hconv_l, hdiff_l, hmin_l, hbdd_l, hlip_l, hminLip_l, hcurv_l⟩

/-- Rescaling a loss satisfying `AsTuning` by `lam > 0` preserves `AsTuning`. -/
theorem AsTuning.scaledLoss {ρ : ℝ → ℝ} (hρ : AsTuning ρ) {lam : ℝ} (hlam : 0 < lam) :
    AsTuning (ProbabilityTheory.scaledLoss ρ lam) := by
  rw [asTuning_iff] at hρ ⊢; obtain ⟨C, hC0, hC⟩ := hρ
  refine ⟨lam * C, mul_nonneg hlam.le hC0, fun μ₁ μ₂ hμ₁ hμ₂ x ↦ ?_⟩
  rw [deriv_scaledLoss_eq hlam.ne', deriv_scaledLoss_eq hlam.ne']
  simp only [div_div, ← mul_assoc]
  calc |μ₁ * lam * deriv ρ (x / (μ₁ * lam)) - μ₂ * lam * deriv ρ (x / (μ₂ * lam))|
      ≤ C * |μ₁ * lam - μ₂ * lam| :=
        hC (μ₁ * lam) (μ₂ * lam) (mul_pos hμ₁ hlam) (mul_pos hμ₂ hlam) x
    _ = lam * C * |μ₁ - μ₂| := by rw [← sub_mul, abs_mul, abs_of_pos hlam]; ring

end ScaledLossInvariance

/-! ### 3. Covariance Whitening and `(β*, Σ)` Invariance (`main.tex:994-1013`) -/

section WhiteningInvariance

private lemma toEuclideanLin_mul {m k r : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Whitening transformation `G = X Σ^{-1/2}` (`main.tex:994`). -/
def whitenDesign {n p : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  X * Matrix.posDefInvSqrt Sigma

theorem whitenDesign_def {n p : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    whitenDesign Sigma X = X * Matrix.posDefInvSqrt Sigma := by rfl

/-- Right-multiplying `whitenDesign Sigma X` by `Matrix.covSqrt Sigma` recovers `X`. -/
theorem whitenDesign_mul_covSqrt {n p : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosDef) (X : Matrix (Fin n) (Fin p) ℝ) :
    whitenDesign Sigma X * Matrix.covSqrt Sigma = X := by
  rw [whitenDesign_def, Matrix.mul_assoc, hSigma.posDefInvSqrt_mul_covSqrt, Matrix.mul_one]

/-- Whitening `G * Matrix.covSqrt Sigma` recovers `G`. -/
theorem whitenDesign_comp_covSqrt {n p : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosDef) (G : Matrix (Fin n) (Fin p) ℝ) :
    whitenDesign Sigma (G * Matrix.covSqrt Sigma) = G := by
  rw [whitenDesign_def, Matrix.mul_assoc, hSigma.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]

/-- When `Sigma.PosDef`, `whitenDesign Sigma` maps `matrixNormalMeasure 0 1 Sigma` to
`stdGaussianMatrix n p`. -/
theorem measurePreserving_whitenDesign {n p : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosDef) :
    MeasurePreserving (whitenDesign (n := n) Sigma)
      (TauCeti.Probability.matrixNormalMeasure 0 1 Sigma)
      (TauCeti.Probability.stdGaussianMatrix n p) := by
  refine ⟨by rw [show whitenDesign (n := n) Sigma = (· * Matrix.posDefInvSqrt Sigma) from
    funext (whitenDesign_def Sigma)]; exact (continuous_id.matrix_mul continuous_const).measurable,
    ?_⟩
  rw [show whitenDesign (n := n) Sigma = fun X : Matrix (Fin n) (Fin p) ℝ ↦
      (1 : Matrix (Fin n) (Fin n) ℝ) * X * Matrix.posDefInvSqrt Sigma + 0 by
    ext X i j; simp [whitenDesign_def],
    TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one
      hSigma.posSemidef (1 : Matrix (Fin n) (Fin n) ℝ) (Matrix.posDefInvSqrt Sigma) 0]
  have hcov : (Matrix.posDefInvSqrt Sigma)ᵀ * Sigma * Matrix.posDefInvSqrt Sigma = 1 := by
    rw [hSigma.isSymm_posDefInvSqrt.eq]
    nth_rw 2 [← hSigma.posSemidef.covSqrt_mul_self]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (Matrix.covSqrt Sigma) (Matrix.posDefInvSqrt Sigma),
      hSigma.covSqrt_mul_posDefInvSqrt, Matrix.mul_one, hSigma.posDefInvSqrt_mul_covSqrt]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.transpose_one, hcov]
  exact (TauCeti.Probability.stdGaussianMatrix_def n p).symm

/-- Whitening the design matrix preserves the joint product law of `(X, ε)`. -/
theorem measurePreserving_whitenPair {n p : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosDef) (F_eps : Measure ℝ) [IsProbabilityMeasure F_eps] :
    MeasurePreserving
      (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦ (whitenDesign Sigma q.1, q.2))
      (linearModelDataLaw Sigma F_eps n)
      ((TauCeti.Probability.stdGaussianMatrix n p).prod (iidNoiseMeasure F_eps n)) := by
  rw [linearModelDataLaw_def]
  exact (measurePreserving_whitenDesign hSigma).prod (MeasurePreserving.id _)

/-- Unwhitening `(G, ε) ↦ (G * Σ^{1/2}, ε)` maps the standard-Gaussian product law back to
`linearModelDataLaw Sigma F_eps n`. -/
theorem measurePreserving_unwhitenPair {n p : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosDef) (F_eps : Measure ℝ) [IsProbabilityMeasure F_eps] :
    MeasurePreserving
      (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
        (q.1 * Matrix.covSqrt Sigma, q.2))
      ((TauCeti.Probability.stdGaussianMatrix n p).prod (iidNoiseMeasure F_eps n))
      (linearModelDataLaw Sigma F_eps n) :=
  (measurePreserving_whitenPair hSigma F_eps).symm
    { toFun := fun q ↦ (whitenDesign Sigma q.1, q.2)
      invFun := fun q ↦ (q.1 * Matrix.covSqrt Sigma, q.2)
      left_inv := fun ⟨X, _⟩ ↦ Prod.ext (whitenDesign_mul_covSqrt hSigma X) rfl
      right_inv := fun ⟨G, _⟩ ↦ Prod.ext (whitenDesign_comp_covSqrt hSigma G) rfl
      measurable_toFun :=
        ((continuous_fst.matrix_mul continuous_const).measurable).prodMk measurable_snd
      measurable_invFun :=
        ((continuous_fst.matrix_mul continuous_const).measurable).prodMk measurable_snd }

/-- Induced whitened M-estimator `ĥ(G, ε) = Σ^{1/2} (β̂(G Σ^{1/2}, ε + G Σ^{1/2} β*) - β*)`
(`main.tex:995-1000`). -/
def unwhitenMEstimator {n p : ℕ} (βStar : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  (Matrix.covSqrt Sigma).toEuclideanLin
    (βHat (q.1 * Matrix.covSqrt Sigma,
      q.2 + (q.1 * Matrix.covSqrt Sigma).toEuclideanLin βStar) - βStar)

theorem unwhitenMEstimator_def {n p : ℕ} (βStar : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) :
    unwhitenMEstimator βStar Sigma βHat q =
      (Matrix.covSqrt Sigma).toEuclideanLin
        (βHat (q.1 * Matrix.covSqrt Sigma,
          q.2 + (q.1 * Matrix.covSqrt Sigma).toEuclideanLin βStar) - βStar) := by rfl

/-- Evaluating `unwhitenMEstimator` at `(whitenDesign Sigma X, ε)` equals
`Σ^{1/2} (β̂(X, y) - β*)` where `y = X β* + ε`. -/
theorem unwhitenMEstimator_whitenDesign {n p : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosDef) (βStar : EuclideanSpace ℝ (Fin p))
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    unwhitenMEstimator βStar Sigma βHat (whitenDesign Sigma X, ε) =
      (Matrix.covSqrt Sigma).toEuclideanLin (βHat (X, linearModelY X βStar ε) - βStar) := by
  rw [unwhitenMEstimator_def, whitenDesign_mul_covSqrt hSigma, linearModelY_def, add_comm]

/-- `unwhitenMEstimator βStar Sigma βHat` is Borel measurable whenever `βHat` is. -/
theorem measurable_unwhitenMEstimator {n p : ℕ} (βStar : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ)
    {βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hβ : Measurable βHat) :
    Measurable (unwhitenMEstimator βStar Sigma βHat) := by
  rw [show unwhitenMEstimator βStar Sigma βHat = fun q ↦ (Matrix.covSqrt Sigma).toEuclideanLin
      (βHat (q.1 * Matrix.covSqrt Sigma,
        q.2 + (q.1 * Matrix.covSqrt Sigma).toEuclideanLin βStar) - βStar) from
    funext (unwhitenMEstimator_def βStar Sigma βHat)]
  have hlin : Continuous (fun A : Matrix (Fin n) (Fin p) ℝ ↦ A.toEuclideanLin βStar) := by
    rw [show (fun A : Matrix (Fin n) (Fin p) ℝ ↦ A.toEuclideanLin βStar) =
        fun A ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin p, A i j * βStar j) by
      ext A i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦
      continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const)
  have harg : Continuous (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      (q.1 * Matrix.covSqrt Sigma, q.2 + (q.1 * Matrix.covSqrt Sigma).toEuclideanLin βStar)) :=
    (continuous_fst.matrix_mul continuous_const).prodMk
      (continuous_snd.add (hlin.comp (continuous_fst.matrix_mul continuous_const)))
  exact ((Matrix.covSqrt Sigma).toEuclideanLin.toContinuousLinearMap.continuous.comp
    (continuous_id.sub continuous_const)).measurable.comp (hβ.comp harg.measurable)

/-- Pointwise optimality transport (`main.tex:999-1000`): if `βHat` minimizes the unwhitened
objective at `(G Σ^{1/2}, ε + G Σ^{1/2} β*)`, then `unwhitenMEstimator` minimizes the whitened
objective at `(G, ε)`. -/
theorem isMinOn_unwhitenMEstimator_at {n p : ℕ} {ρ : ℝ → ℝ}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (βStar : EuclideanSpace ℝ (Fin p))
    {βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (mEstimatorObj ρ (G * Matrix.covSqrt Sigma)
        (ε + (G * Matrix.covSqrt Sigma).toEuclideanLin βStar)) Set.univ
      (βHat (G * Matrix.covSqrt Sigma,
        ε + (G * Matrix.covSqrt Sigma).toEuclideanLin βStar))) :
    IsMinOn (mEstimatorObj ρ G ε) Set.univ (unwhitenMEstimator βStar Sigma βHat (G, ε)) := by
  intro h _
  let X := G * Matrix.covSqrt Sigma
  let y := ε + X.toEuclideanLin βStar
  let β := (Matrix.posDefInvSqrt Sigma).toEuclideanLin h + βStar
  have h1 : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin h = h := by ext i; simp
  have hres_β : y - X.toEuclideanLin β = ε - G.toEuclideanLin h := by
    have hXβ : X.toEuclideanLin β = G.toEuclideanLin h + X.toEuclideanLin βStar := by
      dsimp [X, β]
      rw [map_add, toEuclideanLin_mul, ← toEuclideanLin_mul (Matrix.covSqrt Sigma),
        hSigma.covSqrt_mul_posDefInvSqrt, h1, toEuclideanLin_mul]
    dsimp [y]; rw [hXβ]; abel
  have hres_hat : ε - G.toEuclideanLin (unwhitenMEstimator βStar Sigma βHat (G, ε)) =
      y - X.toEuclideanLin (βHat (X, y)) := by
    rw [unwhitenMEstimator_def]; dsimp [X, y]
    rw [← toEuclideanLin_mul, map_sub]; abel
  have hle : mEstimatorObj ρ X y (βHat (X, y)) ≤ mEstimatorObj ρ X y β := hmin (mem_univ β)
  have hc₁ : ∀ i : Fin n, y i - (X.toEuclideanLin β) i = ε i - (G.toEuclideanLin h) i :=
    fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hres_β
  have hc₂ : ∀ i : Fin n, ε i - (G.toEuclideanLin (unwhitenMEstimator βStar Sigma βHat (G, ε))) i =
      y i - (X.toEuclideanLin (βHat (X, y))) i :=
    fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hres_hat
  change mEstimatorObj ρ G ε (unwhitenMEstimator βStar Sigma βHat (G, ε)) ≤ mEstimatorObj ρ G ε h
  rw [mEstimatorObj_def, mEstimatorObj_def] at hle ⊢; simp_rw [hc₂, ← hc₁]; exact hle

/-- Global optimality transport: if `βHat (X, y)` minimizes `mEstimatorObj ρ X y` everywhere,
then `unwhitenMEstimator βStar Sigma βHat (G, ε)` minimizes `mEstimatorObj ρ G ε` everywhere. -/
theorem isMinOn_unwhitenMEstimator {n p : ℕ} {ρ : ℝ → ℝ}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (βStar : EuclideanSpace ℝ (Fin p))
    {βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ X y, IsMinOn (mEstimatorObj ρ X y) Set.univ (βHat (X, y))) :
    ∀ G ε, IsMinOn (mEstimatorObj ρ G ε) Set.univ (unwhitenMEstimator βStar Sigma βHat (G, ε)) :=
  fun G ε ↦ isMinOn_unwhitenMEstimator_at hSigma βStar (hmin (G * Matrix.covSqrt Sigma)
    (ε + (G * Matrix.covSqrt Sigma).toEuclideanLin βStar))

/-- Almost-everywhere optimality transport from `linearModelDataLaw Sigma F_eps n` to
`(stdGaussianMatrix n p).prod (iidNoiseMeasure F_eps n)`. -/
theorem ae_isMinOn_unwhitenMEstimator {n p : ℕ} {ρ : ℝ → ℝ}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (F_eps : Measure ℝ) [IsProbabilityMeasure F_eps] (βStar : EuclideanSpace ℝ (Fin p))
    {βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hae : ∀ᵐ q ∂(linearModelDataLaw Sigma F_eps n),
      IsMinOn (mEstimatorObj ρ q.1 (linearModelY q.1 βStar q.2)) Set.univ
        (βHat (q.1, linearModelY q.1 βStar q.2))) :
    ∀ᵐ q ∂((TauCeti.Probability.stdGaussianMatrix n p).prod (iidNoiseMeasure F_eps n)),
      IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (unwhitenMEstimator βStar Sigma βHat q) := by
  filter_upwards [(measurePreserving_unwhitenPair (n := n) hSigma F_eps).quasiMeasurePreserving.ae
    hae] with q hq
  rw [linearModelY_def, add_comm] at hq; exact isMinOn_unwhitenMEstimator_at hSigma βStar hq

/-- Out-of-sample risk invariance (`main.tex:1006`). -/
theorem outOfSampleRisk_eq_norm_unwhiten {n p : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosDef) (βStar : EuclideanSpace ℝ (Fin p))
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    outOfSampleRisk Sigma βStar (βHat (X, linearModelY X βStar ε)) =
      ‖unwhitenMEstimator βStar Sigma βHat (whitenDesign Sigma X, ε)‖ ^ 2 := by
  rw [outOfSampleRisk_def, unwhitenMEstimator_whitenDesign hSigma]

/-- Residual score invariance (`main.tex:1007`). -/
theorem mEstimatorResidScore_eq_vecMap_unwhiten {n p : ℕ} (ρ : ℝ → ℝ)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (βStar : EuclideanSpace ℝ (Fin p))
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    mEstimatorResidScore ρ βHat X (linearModelY X βStar ε) =
      vecMap (deriv ρ) (ε - (whitenDesign Sigma X).toEuclideanLin
        (unwhitenMEstimator βStar Sigma βHat (whitenDesign Sigma X, ε))) := by
  rw [mEstimatorResidScore_def, unwhitenMEstimator_whitenDesign hSigma, ← toEuclideanLin_mul,
    whitenDesign_mul_covSqrt hSigma, map_sub, linearModelY_def]; congr 1; abel

/-- Jacobian trace invariance (`main.tex:1008`). -/
theorem mEstimatorVTrace_eq_jacobianTrace_unwhiten {n p : ℕ} (ρ : ℝ → ℝ)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (βStar : EuclideanSpace ℝ (Fin p))
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    mEstimatorVTrace ρ βHat X (linearModelY X βStar ε) =
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ) (ε' - (whitenDesign Sigma X).toEuclideanLin
        (unwhitenMEstimator βStar Sigma βHat (whitenDesign Sigma X, ε')))) ε := by
  rw [mEstimatorVTrace_def, jacobianTrace_def, jacobianTrace_def]
  have hfun : (fun ε' ↦ vecMap (deriv ρ) (ε' - (whitenDesign Sigma X).toEuclideanLin
      (unwhitenMEstimator βStar Sigma βHat (whitenDesign Sigma X, ε')))) =
      fun ε' ↦ mEstimatorResidScore ρ βHat X (X.toEuclideanLin βStar + ε') := by
    ext ε' i
    rw [← mEstimatorResidScore_eq_vecMap_unwhiten ρ hSigma βStar βHat X ε', linearModelY_def]
  rw [hfun, fderiv_comp_add_left (X.toEuclideanLin βStar), linearModelY_def]

/-- Observable risk estimator `estOutOfSampleRisk` expressed in whitened coordinates `(G, ε)`. -/
theorem estOutOfSampleRisk_eq_unwhiten {n p : ℕ} (ρ : ℝ → ℝ)
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (βStar : EuclideanSpace ℝ (Fin p))
    (βHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    estOutOfSampleRisk ρ βHat X (linearModelY X βStar ε) =
      (p : ℝ) * ‖vecMap (deriv ρ) (ε - (whitenDesign Sigma X).toEuclideanLin
        (unwhitenMEstimator βStar Sigma βHat (whitenDesign Sigma X, ε)))‖ ^ 2 /
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ) (ε' - (whitenDesign Sigma X).toEuclideanLin
          (unwhitenMEstimator βStar Sigma βHat (whitenDesign Sigma X, ε')))) ε) ^ 2 := by
  rw [estOutOfSampleRisk_def, mEstimatorResidScore_eq_vecMap_unwhiten ρ hSigma,
    mEstimatorVTrace_eq_jacobianTrace_unwhiten ρ hSigma]

end WhiteningInvariance

/-! ### 4. System Regularity Conditions (`main.tex:636-642`) -/

section SystemRemark

/-- `AsLoss` and `AsNoise` imply every condition of
`system_conditions_of_differentiable_bounded_deriv`. -/
theorem system_conditions_of_asLoss_asNoise {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ}
    (hnoise : AsNoise F_eps F F_tilde φ) {γ : ℝ} (hγ0 : 0 < γ) :
    0 < psiSupNorm ρ ∧
      LipschitzWith ⟨psiSupNorm ρ, (abs_nonneg (deriv ρ 0)).trans (hρ.abs_deriv_le 0)⟩ ρ ∧
      0 < (F_eps {w : ℝ | w ≠ 0}).toReal ∧
      (∀ lam : ℝ, 1 ≤ ∫ p : ℝ × ℝ, subdiffDistSq ρ p.1 p.2 lam
        ∂((gaussianReal 0 1).prod F_eps)) ∧
      (∃ δ > (0 : ℝ), ∀ lam > (0 : ℝ),
        1 - γ + δ ≤ ∫ p : ℝ × ℝ, subdiffDistSq ρ p.1 p.2 lam
          ∂((gaussianReal 0 1).prod F_eps)) := by
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  exact system_conditions_of_differentiable_bounded_deriv hρ.convex hρ.differentiable
    hρ.strictMinZero hρ.abs_deriv_le hγ0 F_eps hnoise.toReal_singleton_zero

/-- **Remark (`\label{rm:system_condition_satisfied}`, `main.tex:636-642`)**: under `AsLoss ρ`,
`AsNoise F_eps F F_tilde φ`, and `0 < γ < 1`, the nonlinear system `IsMEstimatorSystemSol ρ F_eps γ`
admits a unique solution `(α, κ)`. -/
theorem rm_system_condition_satisfied
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ) :
    ∃! sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F_eps γ sol.1 sol.2 := by
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  obtain ⟨hM, hLip, hW, -, hdom⟩ := system_conditions_of_asLoss_asNoise hρ hnoise hγ0
  obtain ⟨c, -, -, hsys_apply⟩ := mEstimatorSystem_existsUnique_and_bound hγ0 hγ1
  exact (hsys_apply ρ F_eps (psiSupNorm ρ) hM hLip hρ.convex hρ.strictMinZero hW hdom).1

/-- **Theorem (`\label{th:system}`, `main.tex:1232-1255`)**: unconditional existence,
uniqueness, and explicit quantile-coercivity localization bound for the M-estimator nonlinear
system (1-to-1 recall of `ProbabilityTheory.mEstimatorSystem_existsUnique_and_bound`). -/
theorem th_system {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ c > (0 : ℝ), c < 1 ∧
      ∀ (ρ : ℝ → ℝ) (F : Measure ℝ) [IsProbabilityMeasure F]
        (L : ℝ) (hL : 0 < L) (_hLip : LipschitzWith ⟨L, hL.le⟩ ρ)
        (_hconv : ConvexOn ℝ univ ρ)
        (_hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
        (_hW : 0 < (F {w : ℝ | w ≠ 0}).toReal)
        (_hdom : ∃ δ > (0 : ℝ), ∀ lam > (0 : ℝ),
          1 - γ + δ ≤ ∫ p : ℝ × ℝ, subdiffDistSq ρ p.1 p.2 lam
            ∂((gaussianReal 0 1).prod F)),
      (∃! sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2) ∧
        ∀ sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2 →
          ∀ (r b : ℝ), 0 < r → r ≤ 1 → 0 ≤ b →
            (∀ x : ℝ, r * (|x| - b) ≤ (ρ x - ρ 0) / L) →
            sol.1 ≤ absQuantile F (r ^ 2 * c) / (r * c) + b / c :=
  mEstimatorSystem_existsUnique_and_bound hγ0 hγ1

/-- Chosen solution pair `(α, κ)` of `IsMEstimatorSystemSol ρ F γ` when one exists. -/
def systemSol (ρ : ℝ → ℝ) (F : Measure ℝ) (γ : ℝ) : ℝ × ℝ :=
  @dite _ (∃ sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ (0, 0))

theorem systemSol_def (ρ : ℝ → ℝ) (F : Measure ℝ) (γ : ℝ) :
    systemSol ρ F γ = @dite _ (∃ sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ (0, 0)) := by rfl

/-- First component `α` of `systemSol ρ F γ`. -/
def systemAlpha (ρ : ℝ → ℝ) (F : Measure ℝ) (γ : ℝ) : ℝ := (systemSol ρ F γ).1

theorem systemAlpha_def (ρ : ℝ → ℝ) (F : Measure ℝ) (γ : ℝ) :
    systemAlpha ρ F γ = (systemSol ρ F γ).1 := by rfl

/-- Second component `κ` of `systemSol ρ F γ`. -/
def systemKappa (ρ : ℝ → ℝ) (F : Measure ℝ) (γ : ℝ) : ℝ := (systemSol ρ F γ).2

theorem systemKappa_def (ρ : ℝ → ℝ) (F : Measure ℝ) (γ : ℝ) :
    systemKappa ρ F γ = (systemSol ρ F γ).2 := by rfl

/-- When `IsMEstimatorSystemSol ρ F γ` has a solution, `(systemAlpha, systemKappa)` solves it. -/
theorem isMEstimatorSystemSol_systemSol {ρ : ℝ → ℝ} {F : Measure ℝ} {γ : ℝ}
    (hex : ∃ sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2) :
    IsMEstimatorSystemSol ρ F γ (systemAlpha ρ F γ) (systemKappa ρ F γ) := by
  rw [systemAlpha_def, systemKappa_def, systemSol_def]; split_ifs; exact Classical.choose_spec hex

/-- Under uniqueness, any solution `(α, κ)` equals `systemSol ρ F γ`. -/
theorem eq_systemSol_of_isMEstimatorSystemSol {ρ : ℝ → ℝ} {F : Measure ℝ} {γ α κ : ℝ}
    (huniq : ∃! sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2)
    (hsol : IsMEstimatorSystemSol ρ F γ α κ) : (α, κ) = systemSol ρ F γ := by
  obtain ⟨sol₀, h₀, h_all⟩ := huniq
  exact (h_all (α, κ) hsol).trans (h_all _ (isMEstimatorSystemSol_systemSol ⟨sol₀, h₀⟩)).symm

/-- Under uniqueness, any `α` part of a solution equals `systemAlpha ρ F γ`. -/
theorem eq_systemAlpha_of_isMEstimatorSystemSol {ρ : ℝ → ℝ} {F : Measure ℝ} {γ α κ : ℝ}
    (huniq : ∃! sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2)
    (hsol : IsMEstimatorSystemSol ρ F γ α κ) : α = systemAlpha ρ F γ :=
  congrArg Prod.fst (eq_systemSol_of_isMEstimatorSystemSol huniq hsol)

/-- Under uniqueness, any `κ` part of a solution equals `systemKappa ρ F γ`. -/
theorem eq_systemKappa_of_isMEstimatorSystemSol {ρ : ℝ → ℝ} {F : Measure ℝ} {γ α κ : ℝ}
    (huniq : ∃! sol : ℝ × ℝ, IsMEstimatorSystemSol ρ F γ sol.1 sol.2)
    (hsol : IsMEstimatorSystemSol ρ F γ α κ) : κ = systemKappa ρ F γ :=
  congrArg Prod.snd (eq_systemSol_of_isMEstimatorSystemSol huniq hsol)

end SystemRemark

end Papers.arxiv_2312_13257

end
