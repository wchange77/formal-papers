module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leszek Szczecinski, Raphaëlle Tihon,
   "Simplified Kalman filter for online rating: one-fits-all approach", arXiv:2104.14012 (v1),
   https://arxiv.org/abs/2104.14012. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14012.OutcomeModels

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2104_14012.SimplifiedFilters
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Comparisons with TrueSkill, Glicko, and Elo Rating Algorithms

Formalizes Sections IV-A, IV-B, IV-C, and V-A of Szczecinski and Tihon (`arXiv:2104.14012v1`)
under standard Lean axioms, comparing `vSKF` and Stochastic Gradient (`SG`) rating algorithms with
TrueSkill, Glicko, and Elo, and specializing scale non-identifiability to logistic–Gaussian
moment matching: TrueSkill latent Gaussian discretization, recurrences, variance positivity,
fixed-curvature / equal-skill (`z = 0`) `vSKF` dominance, and a `Fin 2` counterexample; Glicko
scale factors, variance positivity, recurrences, `r(v) → 1`, recovery from `vSKF`, step-size
inequality, and a `Fin 2` upset counterexample; Bradley–Terry `SG` = logistic Elo, `thurstoneXi`
factorization and divergence `ξ(z) → +∞`, and non-equivalence of Thurstone `SG` with any
constant-gain Gaussian Elo update; and exact `Prop:SKF.scale` logistic–Gaussian rescaling (`1 / a`)
versus the `1 / √a` rescaling of Section V-A.

## Main declarations

* `Papers.arxiv_2104_14012.trueSkill_latent_win_prob`, `Papers.arxiv_2104_14012.trueSkillScale`,
  `Papers.arxiv_2104_14012.trueSkillMeanUpdate`, `Papers.arxiv_2104_14012.trueSkillVarUpdate`,
  `Papers.arxiv_2104_14012.trueSkillVarUpdate_pos`,
  `Papers.arxiv_2104_14012.vskf_denom_var_lt_trueSkill`,
  `Papers.arxiv_2104_14012.vskfVarUpdate_lt_trueSkillVarUpdate_of_skillDiff_zero`,
  `Papers.arxiv_2104_14012.trueSkillVarUpdate_lt_vskfVarUpdate_counterexample`,
  `Papers.arxiv_2104_14012.glickoScaleFactor`, `Papers.arxiv_2104_14012.glickoEffScale`,
  `Papers.arxiv_2104_14012.glickoMeanUpdate`, `Papers.arxiv_2104_14012.glickoVarUpdate`,
  `Papers.arxiv_2104_14012.glickoVarUpdate_pos`,
  `Papers.arxiv_2104_14012.tendsto_glickoScaleFactor_zero`,
  `Papers.arxiv_2104_14012.glickoMeanUpdate_eq_vskfMeanUpdate`,
  `Papers.arxiv_2104_14012.glickoVarUpdate_eq_vskfVarUpdate`,
  `Papers.arxiv_2104_14012.glicko_stepSize_gt_vskf_stepSize`,
  `Papers.arxiv_2104_14012.glickoMeanUpdate_step_lt_vskf_counterexample`,
  `Papers.arxiv_2104_14012.eloLogisticStep`, `Papers.arxiv_2104_14012.thurstoneXi`,
  `Papers.arxiv_2104_14012.sgStepGain_bradleyTerry_eq_eloLogisticStep`,
  `Papers.arxiv_2104_14012.eloGaussianStep`, `Papers.arxiv_2104_14012.sgStepGain_thurstone_eq`,
  `Papers.arxiv_2104_14012.tendsto_thurstoneXi_atTop`,
  `Papers.arxiv_2104_14012.not_exists_eloGaussianStep_eq_sgStepGain_thurstone`,
  `Papers.arxiv_2104_14012.prop_skf_scale_logisticGaussian_kfMean`,
  `Papers.arxiv_2104_14012.prop_skf_scale_logisticGaussian_kfCov`,
  `Papers.arxiv_2104_14012.kfCov_sqrt_logisticGaussian_ne`,
  `Papers.arxiv_2104_14012.kfMean_sqrt_logisticGaussian_ne`.

## Source correspondence

* ``, ``, ``,
  ``, ``, ``,
  ``, ``, ``, ``,
  ``, ``, ``, ``,
  `` in `main.arxiv.tex`
  (`arXiv:2104.14012v1`).

## Formalization notes

* Section IV-A (`main.arxiv.tex:649`) concludes from `ω_t h_t ≤ ω_t` that posterior variance
  `v_{t,m}` decreases faster in `vSKF` than in TrueSkill. This holds at any shared curvature
  `h ∈ (0, 1)` (`vskf_denom_var_lt_trueSkill`, including equal skills `x_tᵀ μ_{t-1} = 0` in
  `vskfVarUpdate_lt_trueSkillVarUpdate_of_skillDiff_zero`), whereas TrueSkill evaluates `h̃_t` at
  `σ̃_t = √(σ² + ω_t)` and `vSKF` evaluates `h_t` at `σ`. On `Fin 2` with `σ = 1`, `v̄ = 35/2`,
  `μ = (6, 0)`, and `y = 1`, `trueSkillVarUpdate_lt_vskfVarUpdate_counterexample` shows TrueSkill's
  posterior variance is strictly smaller than `vSKF`'s.
* Section IV-B (`main.arxiv.tex:682`) remarks that because `v̄_{t,m} < ω_t`, the update step size
  is larger in Glicko than in `vSKF`. This denominator dominance holds in the post-convergence
  regime where `σ̃_{t,m} ≈ σ` (`glicko_stepSize_gt_vskf_stepSize`); however, retaining the
  effective scale `σ̃_{t,m} = σ √(1 + (ω_t - v̄_{t,m}) a / σ²) > σ` on an upset (`y = 0`,
  favored home player) can make Glicko's mean step magnitude strictly smaller than `vSKF`'s
  (`glickoMeanUpdate_step_lt_vskf_counterexample`).
* Section V-A (`main.arxiv.tex:843`) states that by `Prop:SKF.scale`, keeping `s_L = 1` after
  logistic–Gaussian variance matching (`s_L = √a`) multiplies `v₀` and `ε` by `1 / √a`. By
  `Prop:SKF.scale`, scaling `s_L = √a` down to `1` divides `(v₀, ε)` by `s_L² = a`
  (`prop_skf_scale_logisticGaussian_kfMean`, `prop_skf_scale_logisticGaussian_kfCov`), whereas
  `1 / a < 1 / √a` gives strictly distinct covariances and mean trajectories under `1 / √a`
  (`kfCov_sqrt_logisticGaussian_ne`, `kfMean_sqrt_logisticGaussian_ne`).
  See README.md.
-/
public section
namespace Papers.arxiv_2104_14012
open MeasureTheory ProbabilityTheory Filter Set Real BigOperators
open scoped Topology NNReal InnerProductSpace
variable {ι : Type*}
/-! ### Comparison with TrueSkill -/
/-- Binary outcome `y_t = 1_{z_t + u_t ≥ 0}` from threshold discretization of `d_t = z_t + u_t`. -/
noncomputable def trueSkillLatentOutcome (z_t u_t : ℝ) : ℕ := if 0 ≤ z_t + u_t then 1 else 0
lemma trueSkillLatentOutcome_def (z_t u_t : ℝ) :
    trueSkillLatentOutcome z_t u_t = if 0 ≤ z_t + u_t then 1 else 0 := by rfl
/-- For Gaussian noise `u_t ~ N(0, σ²)` (`0 < σ`), `{u | 0 ≤ z_t + u}` and `{u | z_t + u < 0}` have
probabilities `thurstoneL (z_t / σ) 1` and `thurstoneL (z_t / σ) 0`. -/
theorem trueSkill_latent_win_prob {σ : ℝ} (hσ : 0 < σ) (z_t : ℝ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {u : ℝ | 0 ≤ z_t + u} = thurstoneL (z_t / σ) 1 ∧
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {u : ℝ | z_t + u < 0} = thurstoneL (z_t / σ) 0 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hσ).ne' (congr_arg NNReal.toReal h0)
  have hsing : (gaussianReal 0 v).real {-z_t} = 0 := by
    simpa using TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv
      (l := -z_t) (r := -z_t) (s := {-z_t}) le_rfl (by simp) (by simp)
  have hset1 : {u : ℝ | 0 ≤ z_t + u} = Set.Ici (-z_t) := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ici]; constructor <;> (intro; linarith)
  have hset0 : {u : ℝ | z_t + u < 0} = (Set.Ici (-z_t))ᶜ := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ici, not_le]
    constructor <;> (intro; linarith)
  have hunion : Set.Ici (-z_t) = {-z_t} ∪ Set.Ioi (-z_t) := by
    ext u; simp [le_iff_eq_or_lt, eq_comm]
  have hIci : (gaussianReal 0 v).real (Set.Ici (-z_t)) = thurstoneL (z_t / σ) 1 := by
    rw [hunion, measureReal_union (Set.disjoint_singleton_left.mpr (lt_irrefl _)) measurableSet_Ioi,
      hsing, zero_add, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv (-z_t),
      show (v : ℝ) = σ ^ 2 from rfl, Real.sqrt_sq hσ.le, sub_neg_eq_add, zero_add,
      ← stdNormalCDF_def, thurstoneL_one]
  have hsum : (gaussianReal 0 v).real (Set.Ici (-z_t)) +
      (gaussianReal 0 v).real (Set.Ici (-z_t))ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right measurableSet_Ici.compl,
      Set.union_compl_self, probReal_univ]
  refine ⟨hset1 ▸ hIci, ?_⟩
  rw [hset0, show (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) = gaussianReal 0 v from rfl]
  linarith [hIci, thurstoneL_one (z_t / σ), thurstoneL_zero (z_t / σ),
    stdNormalCDF_add_neg (z_t / σ)]
/-- Discretized latent Gaussian law `P(trueSkillLatentOutcome z_t u_t = y) = thurstoneL (z_t / σ) y`
for `y ∈ {0, 1}` and `0 < σ`. -/
theorem trueSkill_latent_outcome_prob {σ : ℝ} (hσ : 0 < σ) (z_t : ℝ) {y : ℕ} (hy : y = 0 ∨ y = 1) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {u : ℝ | trueSkillLatentOutcome z_t u = y} =
      thurstoneL (z_t / σ) y := by
  obtain ⟨h1, h0⟩ := trueSkill_latent_win_prob hσ z_t
  rcases hy with rfl | rfl
  · convert h0 using 2; ext u; simp [trueSkillLatentOutcome_def]
  · convert h1 using 2; ext u; simp [trueSkillLatentOutcome_def]
/-- Effective TrueSkill scale `σ̃_t = σ √(1 + ω_t / σ²)`. -/
noncomputable def trueSkillScale (σ ω_t : ℝ) : ℝ := σ * Real.sqrt (1 + ω_t / σ ^ 2)
lemma trueSkillScale_def (σ ω_t : ℝ) :
    trueSkillScale σ ω_t = σ * Real.sqrt (1 + ω_t / σ ^ 2) := by rfl
/-- When `0 < σ`, `trueSkillScale σ ω_t = √(σ² + ω_t)`. -/
theorem trueSkillScale_eq_sqrt {σ : ℝ} (hσ : 0 < σ) (ω_t : ℝ) :
    trueSkillScale σ ω_t = Real.sqrt (σ ^ 2 + ω_t) := by
  conv_lhs => rw [trueSkillScale_def]; arg 1; rw [← Real.sqrt_sq hσ.le]
  rw [← Real.sqrt_mul (sq_nonneg σ)]; congr 1; field_simp [hσ.ne']
theorem trueSkillScale_pos {σ ω_t : ℝ} (hσ : 0 < σ) (hω : 0 ≤ ω_t) :
    0 < trueSkillScale σ ω_t := trueSkillScale_eq_sqrt hσ ω_t ▸ Real.sqrt_pos.mpr (by positivity)
theorem sq_trueSkillScale {σ ω_t : ℝ} (hσ : 0 < σ) (hω : 0 ≤ ω_t) :
    trueSkillScale σ ω_t ^ 2 = σ ^ 2 + ω_t := by
  rw [trueSkillScale_eq_sqrt hσ, Real.sq_sqrt (by positivity)]
/-- Two-player TrueSkill posterior mean update for game `{i_t}` vs `{j_t}`. -/
noncomputable def trueSkillMeanUpdate [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (i_t j_t : ι) (y : ℕ) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let x := scheduleVec {i_t} {j_t}; let ω_t := vbar i_t + vbar j_t
  WithLp.toLp 2 fun m ↦ μ.ofLp m + x.ofLp m * vbar m *
    (thurstoneG (skillDiff x μ / trueSkillScale σ ω_t) y * σ /
      (σ ^ 2 * Real.sqrt (1 + ω_t / σ ^ 2)))
lemma trueSkillMeanUpdate_def [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (i_t j_t : ι) (y : ℕ) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) :
    trueSkillMeanUpdate σ i_t j_t y vbar μ =
      let x := scheduleVec {i_t} {j_t}; let ω_t := vbar i_t + vbar j_t
      WithLp.toLp 2 fun m ↦ μ.ofLp m + x.ofLp m * vbar m *
        (thurstoneG (skillDiff x μ / trueSkillScale σ ω_t) y * σ /
          (σ ^ 2 * Real.sqrt (1 + ω_t / σ ^ 2))) := by rfl
@[simp] lemma trueSkillMeanUpdate_apply [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (i_t j_t : ι) (y : ℕ) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) (m : ι) :
    (trueSkillMeanUpdate σ i_t j_t y vbar μ).ofLp m =
      let x := scheduleVec {i_t} {j_t}; let ω_t := vbar i_t + vbar j_t
      μ.ofLp m + x.ofLp m * vbar m *
        (thurstoneG (skillDiff x μ / trueSkillScale σ ω_t) y * σ /
          (σ ^ 2 * Real.sqrt (1 + ω_t / σ ^ 2))) := by rfl
/-- For `0 < σ`, the TrueSkill mean gain simplifies to `g̃_t / σ̃_t`. -/
theorem trueSkillMeanUpdate_apply_eq_div_scale [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ : 0 < σ) (i_t j_t : ι) (y : ℕ) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) (m : ι) :
    (trueSkillMeanUpdate σ i_t j_t y vbar μ).ofLp m =
      let x := scheduleVec {i_t} {j_t}; let σ_tilde := trueSkillScale σ (vbar i_t + vbar j_t)
      μ.ofLp m + x.ofLp m * vbar m * (thurstoneG (skillDiff x μ / σ_tilde) y / σ_tilde) := by
  rw [trueSkillMeanUpdate_apply]; dsimp only; congr 2; rw [trueSkillScale_def]
  set r := Real.sqrt (1 + (vbar i_t + vbar j_t) / σ ^ 2)
  set g := thurstoneG (skillDiff (scheduleVec {i_t} {j_t}) μ / (σ * r)) y
  rw [show g * σ / (σ ^ 2 * r) = (g / (σ * r)) * (σ / σ) by ring, div_self hσ.ne', mul_one]
/-- Two-player TrueSkill posterior variance update, unified via `|x_{t,m}|`. -/
noncomputable def trueSkillVarUpdate [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (i_t j_t : ι) (y : ℕ) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) : ι → ℝ :=
  let x := scheduleVec {i_t} {j_t}; let ω_t := vbar i_t + vbar j_t
  fun m ↦ vbar m *
    (1 - vbar m * |x.ofLp m| * thurstoneH (skillDiff x μ / trueSkillScale σ ω_t) y / (σ ^ 2 + ω_t))
lemma trueSkillVarUpdate_def [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (i_t j_t : ι) (y : ℕ) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) :
    trueSkillVarUpdate σ i_t j_t y vbar μ =
      let x := scheduleVec {i_t} {j_t}; let ω_t := vbar i_t + vbar j_t
      fun m ↦ vbar m * (1 - vbar m * |x.ofLp m| *
        thurstoneH (skillDiff x μ / trueSkillScale σ ω_t) y / (σ ^ 2 + ω_t)) := by rfl
@[simp] lemma trueSkillVarUpdate_apply [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (i_t j_t : ι) (y : ℕ) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) (m : ι) :
    trueSkillVarUpdate σ i_t j_t y vbar μ m =
      let x := scheduleVec {i_t} {j_t}; let ω_t := vbar i_t + vbar j_t
      vbar m * (1 - vbar m * |x.ofLp m| *
        thurstoneH (skillDiff x μ / trueSkillScale σ ω_t) y / (σ ^ 2 + ω_t)) := by rfl
/-- One-step two-player TrueSkill transition with additive drift `v̄_t = v_{t-1} + ε 1`. -/
noncomputable def trueSkillStep [Fintype ι] [DecidableEq ι] (σ ε : ℝ) (i_t j_t : ι) (y : ℕ)
    (state : EuclideanSpace ℝ ι × (ι → ℝ)) : EuclideanSpace ℝ ι × (ι → ℝ) :=
  let vbar := fun m ↦ state.2 m + ε
  (trueSkillMeanUpdate σ i_t j_t y vbar state.1, trueSkillVarUpdate σ i_t j_t y vbar state.1)
lemma trueSkillStep_def [Fintype ι] [DecidableEq ι] (σ ε : ℝ) (i_t j_t : ι) (y : ℕ)
    (state : EuclideanSpace ℝ ι × (ι → ℝ)) :
    trueSkillStep σ ε i_t j_t y state =
      let vbar := fun m ↦ state.2 m + ε
      (trueSkillMeanUpdate σ i_t j_t y vbar state.1,
       trueSkillVarUpdate σ i_t j_t y vbar state.1) := by rfl
/-- On active players `m ∈ {i_t, j_t}` (`i_t ≠ j_t`), `trueSkillVarUpdate` equals
`v̄_{t,m} (1 - v̄_{t,m} h̃_t / (σ² + ω_t))`. -/
theorem trueSkillVarUpdate_of_mem [Fintype ι] [DecidableEq ι]
    {i_t j_t m : ι} (hij : i_t ≠ j_t) (hm : m ∈ ({i_t, j_t} : Finset ι))
    (σ : ℝ) (y : ℕ) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) :
    trueSkillVarUpdate σ i_t j_t y vbar μ m =
      let x := scheduleVec {i_t} {j_t}; let ω_t := vbar i_t + vbar j_t
      vbar m *
        (1 - vbar m * thurstoneH (skillDiff x μ / trueSkillScale σ ω_t) y / (σ ^ 2 + ω_t)) := by
  have hunion : m ∈ ({i_t} : Finset ι) ∪ {j_t} := by simpa using hm
  rw [trueSkillVarUpdate_apply]; dsimp only
  rw [abs_scheduleVec_apply_of_disjoint (Finset.disjoint_singleton.mpr hij)]
  simp only [hunion, ↓reduceIte, mul_one]
/-- Inactive players `m ∉ {i_t, j_t}` retain `v̄_{t,m}` in `trueSkillVarUpdate`. -/
theorem trueSkillVarUpdate_of_notMem [Fintype ι] [DecidableEq ι]
    {i_t j_t m : ι} (hm : m ∉ ({i_t, j_t} : Finset ι))
    (σ : ℝ) (y : ℕ) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) :
    trueSkillVarUpdate σ i_t j_t y vbar μ m = vbar m := by
  have hunion : m ∉ ({i_t} : Finset ι) ∪ {j_t} := by simpa using hm
  rw [trueSkillVarUpdate_apply]; dsimp only
  rw [scheduleVec_apply_of_notMem hunion, abs_zero, mul_zero, zero_mul, zero_div, sub_zero, mul_one]
/-- Strict positivity of TrueSkill posterior variance when `i_t ≠ j_t`, `0 < σ`, `y ∈ {0, 1}`, and
`∀ m, 0 < v̄_{t,m}`. -/
theorem trueSkillVarUpdate_pos [Fintype ι] [DecidableEq ι]
    {i_t j_t : ι} (hij : i_t ≠ j_t) {σ : ℝ} (hσ : 0 < σ) {y : ℕ} (hy : y = 0 ∨ y = 1)
    {vbar : ι → ℝ} (hvbar : ∀ m, 0 < vbar m) (μ : EuclideanSpace ℝ ι) (m : ι) :
    0 < trueSkillVarUpdate σ i_t j_t y vbar μ m := by
  by_cases hm : m ∈ ({i_t, j_t} : Finset ι)
  · rw [trueSkillVarUpdate_of_mem hij hm]; dsimp only
    set z := skillDiff (scheduleVec {i_t} {j_t}) μ / trueSkillScale σ (vbar i_t + vbar j_t)
    obtain ⟨hh0, hh1⟩ := thurstoneH_pos_and_lt_one hy z
    have hvi := hvbar i_t; have hvj := hvbar j_t
    have hvm_le : vbar m ≤ vbar i_t + vbar j_t := by
      rcases Finset.mem_insert.mp hm with rfl | hmj
      · linarith
      · rw [Finset.mem_singleton.mp hmj]; linarith
    have hlt : vbar m * thurstoneH z y / (σ ^ 2 + (vbar i_t + vbar j_t)) < 1 :=
      (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos hσ])
    exact mul_pos (hvbar m) (sub_pos.mpr hlt)
  · rw [trueSkillVarUpdate_of_notMem hm]; exact hvbar m
private lemma vskfActiveVarSum_singleton_pair [DecidableEq ι] {i_t j_t : ι} (hij : i_t ≠ j_t)
    (vbar : ι → ℝ) : vskfActiveVarSum ({i_t} : Finset ι) {j_t} vbar = vbar i_t + vbar j_t := by
  rw [vskfActiveVarSum_def, Finset.singleton_union,
    Finset.sum_insert (Finset.notMem_singleton.mpr hij), Finset.sum_singleton]
/-- Fixed-curvature denominator comparison: at any shared Thurstone curvature `h = thurstoneH z y`
(`y ∈ {0, 1}`), for `m ∈ {i_t, j_t}` (`i_t ≠ j_t`), `0 < σ`, `0 < v̄_{i_t}`, and `0 < v̄_{j_t}`,
`ω_t h < ω_t` and `vskfVarUpdate` is strictly smaller than `v̄_m (1 - v̄_m h / (σ² + ω_t))`. -/
theorem vskf_denom_var_lt_trueSkill [DecidableEq ι]
    {i_t j_t m : ι} (hij : i_t ≠ j_t) (hm : m ∈ ({i_t, j_t} : Finset ι)) {σ : ℝ} (hσ : 0 < σ)
    {vbar : ι → ℝ} (hvi : 0 < vbar i_t) (hvj : 0 < vbar j_t) (z : ℝ) {y : ℕ} (hy : y = 0 ∨ y = 1) :
    let ω_t := vskfActiveVarSum ({i_t} : Finset ι) {j_t} vbar; let h := thurstoneH z y
    ω_t * h < ω_t ∧ vskfVarUpdate σ h ω_t vbar (scheduleVec {i_t} {j_t}) m <
      vbar m * (1 - vbar m * h / (σ ^ 2 + ω_t)) := by
  intro ω_t h; have hunion : m ∈ ({i_t} : Finset ι) ∪ {j_t} := by simpa using hm
  have hω_pos : 0 < ω_t := by dsimp [ω_t]; rw [vskfActiveVarSum_singleton_pair hij]; positivity
  have hvm : 0 < vbar m := by
    rcases Finset.mem_insert.mp hm with rfl | hmj; exacts [hvi, Finset.mem_singleton.mp hmj ▸ hvj]
  obtain ⟨hh₀, hh₁⟩ : 0 < h ∧ h < 1 := thurstoneH_pos_and_lt_one hy z
  have hωh : ω_t * h < ω_t := mul_lt_of_lt_one_right hω_pos hh₁
  rw [vskfVarUpdate_apply, abs_scheduleVec_apply_of_disjoint (Finset.disjoint_singleton.mpr hij)]
  simp only [hunion, ↓reduceIte, mul_one, ← mul_div_assoc]
  have hfrac : vbar m * h / (σ ^ 2 + ω_t) < vbar m * h / (σ ^ 2 + h * ω_t) :=
    div_lt_div_of_pos_left (mul_pos hvm hh₀) (by positivity) (by linarith [mul_comm h ω_t])
  exact ⟨hωh, mul_lt_mul_of_pos_left (by linarith) hvm⟩
/-- At equal predicted skill (`x_tᵀ μ = 0`), `vSKF` and TrueSkill share curvature `thurstoneH 0 y`,
so `vSKF` yields a strictly smaller posterior variance than TrueSkill on `{i_t, j_t}`. -/
theorem vskfVarUpdate_lt_trueSkillVarUpdate_of_skillDiff_zero [Fintype ι] [DecidableEq ι]
    {i_t j_t m : ι} (hij : i_t ≠ j_t) (hm : m ∈ ({i_t, j_t} : Finset ι)) {σ : ℝ} (hσ : 0 < σ)
    {y : ℕ} (hy : y = 0 ∨ y = 1) {vbar : ι → ℝ} (hvi : 0 < vbar i_t) (hvj : 0 < vbar j_t)
    {μ : EuclideanSpace ℝ ι} (hz : skillDiff (scheduleVec {i_t} {j_t}) μ = 0) :
    let x := scheduleVec {i_t} {j_t}; let ω_t := vskfActiveVarSum ({i_t} : Finset ι) {j_t} vbar
    vskfVarUpdate σ (thurstoneH (skillDiff x μ / σ) y) ω_t vbar x m <
      trueSkillVarUpdate σ i_t j_t y vbar μ m := by
  intro x ω_t; rw [trueSkillVarUpdate_of_mem hij hm]; dsimp only [x, ω_t]
  rw [← vskfActiveVarSum_singleton_pair hij vbar, hz, zero_div, zero_div]
  exact (vskf_denom_var_lt_trueSkill hij hm hσ hvi hvj 0 hy).2
private lemma thurstoneW_one_div_36_gt : (1 / 200 : ℝ) < thurstoneW 1 / 36 := by
  have h2pi : 2 * Real.pi < 3 ^ 2 := by linarith [Real.pi_lt_four]
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 :=
    (Real.sqrt_lt_sqrt (by positivity) h2pi).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3))
  have hinv_gt : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ :=
    one_div (3 : ℝ) ▸ inv_strictAnti₀ (by positivity) hsqrt_lt
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(1 ^ 2 / 2)) := by
    have h := Real.add_one_le_exp (-1 / 2); norm_num at h ⊢; exact h
  have hpdf : (1 / 6 : ℝ) < stdNormalPDF 1 := by
    rw [stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one]
    nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))]
  have hV : (1 / 6 : ℝ) < thurstoneV 1 := thurstoneV_def 1 ▸ (lt_div_iff₀ (stdNormalCDF_pos 1)).mpr
    (by nlinarith [stdNormalCDF_lt_one 1, stdNormalPDF_pos 1])
  linarith [show (7 / 36 : ℝ) < thurstoneW 1 by rw [thurstoneW_def]; nlinarith]
private lemma thurstoneW_six_lt : thurstoneW 6 < 1 / 200 := by
  have h2pi : (2 : ℝ) ^ 2 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hsqrt_gt : (2 : ℝ) < Real.sqrt (2 * Real.pi) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_lt (Real.sqrt_lt_sqrt (by norm_num) h2pi)
  have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 :=
    one_div (2 : ℝ) ▸ inv_strictAnti₀ two_pos hsqrt_gt
  have hexp18 : (4096 : ℝ) ≤ Real.exp 18 :=
    calc (4096 : ℝ) = 4 ^ 6 := by norm_num
      _ ≤ (Real.exp 3) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 3]) 6
      _ = Real.exp ((6 : ℕ) * 3) := (Real.exp_nat_mul 3 6).symm
      _ = Real.exp 18 := by norm_num
  have hexp_neg18 : Real.exp (-18) ≤ 1 / 4096 :=
    Real.exp_neg 18 ▸ one_div (4096 : ℝ) ▸ inv_anti₀ (by norm_num) hexp18
  have hpdf6 : stdNormalPDF 6 < 1 / 8192 := by
    rw [stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one,
      show -((6 : ℝ) ^ 2 / 2) = -18 by norm_num]
    nlinarith [Real.exp_pos (-18), inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))]
  have h0 : stdNormalCDF 0 = 1 / 2 := by
    rw [stdNormalCDF_eq_gaussianQ_neg, neg_zero, gaussianQ_zero]
  have hcdf6 : (1 / 2 : ℝ) < stdNormalCDF 6 := h0 ▸ stdNormalCDF_def 0 ▸ stdNormalCDF_def 6 ▸
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  have hV6 : thurstoneV 6 < 1 / 4096 :=
    thurstoneV_def 6 ▸ (div_lt_iff₀ (stdNormalCDF_pos 6)).mpr (by nlinarith [stdNormalPDF_pos 6])
  rw [thurstoneW_def]; nlinarith [thurstoneV_pos 6]
/-- Counterexample on `Fin 2` (`i_t = 0`, `j_t = 1`, `σ = 1`, `v_prev = 17`, `ε = 1 / 2`,
`μ = (6, 0)`, `y = 1`, `β_t = 1`): TrueSkill's posterior variance is strictly below `vSKF`'s. -/
theorem trueSkillVarUpdate_lt_vskfVarUpdate_counterexample :
    let v_prev : Fin 2 → ℝ := fun _ ↦ 17; let ε : ℝ := 1 / 2
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 0]
    (trueSkillStep 1 ε 0 1 1 (μ, v_prev)).2 0 <
      (vskfStep thurstoneG thurstoneH 1 1 ε {0} {1} 1 (μ, v_prev)).2 0 := by
  intro v_prev ε μ; let x := scheduleVec ({(0 : Fin 2)} : Finset (Fin 2)) {1}
  have hdiff : skillDiff x μ = 6 := by rw [skillDiff_scheduleVec_eq_sum_sub_sum]; simp [μ]
  have hvbar_eq : vskfPredVarVec 1 ε v_prev = fun _ : Fin 2 ↦ (35 / 2 : ℝ) := by
    ext m; rw [vskfPredVarVec_apply]; dsimp only [v_prev, ε]; norm_num
  have hts_vbar : (fun m : Fin 2 ↦ v_prev m + ε) = fun _ : Fin 2 ↦ (35 / 2 : ℝ) := by
    ext m; dsimp only [v_prev, ε]; norm_num
  have hω : vskfActiveVarSum ({(0 : Fin 2)} : Finset (Fin 2)) {1} (fun _ ↦ (35 / 2 : ℝ)) = 35 := by
    rw [vskfActiveVarSum_singleton_pair (by decide)]; norm_num
  have hscale : trueSkillScale 1 ((35 / 2 : ℝ) + 35 / 2) = 6 := by
    rw [trueSkillScale_eq_sqrt one_pos, show (1 : ℝ) ^ 2 + (35 / 2 + 35 / 2) = (6 : ℝ) ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
  have hx0 : |x.ofLp 0| = 1 := by
    rw [abs_scheduleVec_apply_of_disjoint (Finset.disjoint_singleton.mpr (by decide))]; simp
  rw [trueSkillStep_def, vskfStep_def]; dsimp only
  rw [hts_vbar, hvbar_eq, trueSkillVarUpdate_of_mem (by decide) (by simp), vskfVarUpdate_apply]
  dsimp only [x] at hdiff hx0; dsimp only
  rw [hdiff, hscale, hω, hx0, div_self (by norm_num : (6 : ℝ) ≠ 0), one_mul, div_one, mul_one,
    thurstoneH_one, thurstoneH_one]
  have hcmp : thurstoneW 6 / (1 ^ 2 + thurstoneW 6 * 35) <
      thurstoneW 1 / (1 ^ 2 + (35 / 2 + 35 / 2)) :=
    (div_lt_self (thurstoneW_pos 6) (by linarith [thurstoneW_pos 6])).trans
      (thurstoneW_six_lt.trans (thurstoneW_one_div_36_gt.trans_eq (by norm_num)))
  nlinarith
/-! ### Comparison with Glicko -/
/-- Glicko scale multiplier `r(v) = √(1 + v a / σ²)` with `a = 3 (log 10)² / π²`. -/
noncomputable def glickoScaleFactor (σ v : ℝ) : ℝ :=
  Real.sqrt (1 + v * logisticGaussianFactor / σ ^ 2)
lemma glickoScaleFactor_def (σ v : ℝ) :
    glickoScaleFactor σ v = Real.sqrt (1 + v * logisticGaussianFactor / σ ^ 2) := by rfl
/-- Player-specific Glicko effective scale `σ̃_{t,m} = σ r(ω_t - v̄_{t,m})`. -/
noncomputable def glickoEffScale (σ ω_t vbar_m : ℝ) : ℝ := σ * glickoScaleFactor σ (ω_t - vbar_m)
lemma glickoEffScale_def (σ ω_t vbar_m : ℝ) :
    glickoEffScale σ ω_t vbar_m = σ * glickoScaleFactor σ (ω_t - vbar_m) := by rfl
/-- Two-player Glicko posterior mean update for game `{i_t}` vs `{j_t}` under Bradley–Terry. -/
noncomputable def glickoMeanUpdate [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (i_t j_t : ι) (y : ℕ) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let x := scheduleVec {i_t} {j_t}
  WithLp.toLp 2 fun m ↦ let σ_tilde := glickoEffScale σ (vbar i_t + vbar j_t) (vbar m)
    μ.ofLp m + vbar m * x.ofLp m * (σ_tilde * bradleyTerryG (skillDiff x μ / σ_tilde) y /
      (σ_tilde ^ 2 + vbar m * bradleyTerryH (skillDiff x μ / σ_tilde)))
lemma glickoMeanUpdate_def [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (i_t j_t : ι) (y : ℕ) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) :
    glickoMeanUpdate σ i_t j_t y vbar μ = let x := scheduleVec {i_t} {j_t}
      WithLp.toLp 2 fun m ↦ let σ_tilde := glickoEffScale σ (vbar i_t + vbar j_t) (vbar m)
        μ.ofLp m + vbar m * x.ofLp m * (σ_tilde * bradleyTerryG (skillDiff x μ / σ_tilde) y /
          (σ_tilde ^ 2 + vbar m * bradleyTerryH (skillDiff x μ / σ_tilde))) := by rfl
@[simp] lemma glickoMeanUpdate_apply [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (i_t j_t : ι) (y : ℕ) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) (m : ι) :
    (glickoMeanUpdate σ i_t j_t y vbar μ).ofLp m = let x := scheduleVec {i_t} {j_t}
      let σ_tilde := glickoEffScale σ (vbar i_t + vbar j_t) (vbar m)
      μ.ofLp m + vbar m * x.ofLp m * (σ_tilde * bradleyTerryG (skillDiff x μ / σ_tilde) y /
        (σ_tilde ^ 2 + vbar m * bradleyTerryH (skillDiff x μ / σ_tilde))) := by rfl
/-- Two-player Glicko posterior variance update on `{i_t, j_t}` (retaining `v̄_{t,m}` elsewhere). -/
noncomputable def glickoVarUpdate [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (i_t j_t : ι) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) : ι → ℝ :=
  let x := scheduleVec {i_t} {j_t}
  fun m ↦ if m ∈ ({i_t, j_t} : Finset ι) then
    let σ_tilde := glickoEffScale σ (vbar i_t + vbar j_t) (vbar m)
    vbar m * (σ_tilde ^ 2 / (σ_tilde ^ 2 + vbar m * bradleyTerryH (skillDiff x μ / σ_tilde)))
  else vbar m
lemma glickoVarUpdate_def [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (i_t j_t : ι) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) :
    glickoVarUpdate σ i_t j_t vbar μ = let x := scheduleVec {i_t} {j_t}
      fun m ↦ if m ∈ ({i_t, j_t} : Finset ι) then
        let σ_tilde := glickoEffScale σ (vbar i_t + vbar j_t) (vbar m)
        vbar m * (σ_tilde ^ 2 / (σ_tilde ^ 2 + vbar m * bradleyTerryH (skillDiff x μ / σ_tilde)))
      else vbar m := by rfl
/-- One-step two-player Glicko transition from `(μ_{t-1}, v_{t-1})` with drift `ε_t`. -/
noncomputable def glickoStep [Fintype ι] [DecidableEq ι] (σ ε_t : ℝ) (i_t j_t : ι) (y : ℕ)
    (state : EuclideanSpace ℝ ι × (ι → ℝ)) : EuclideanSpace ℝ ι × (ι → ℝ) :=
  let vbar := fun m ↦ state.2 m + ε_t
  (glickoMeanUpdate σ i_t j_t y vbar state.1, glickoVarUpdate σ i_t j_t vbar state.1)
lemma glickoStep_def [Fintype ι] [DecidableEq ι] (σ ε_t : ℝ) (i_t j_t : ι) (y : ℕ)
    (state : EuclideanSpace ℝ ι × (ι → ℝ)) :
    glickoStep σ ε_t i_t j_t y state = let vbar := fun m ↦ state.2 m + ε_t
      (glickoMeanUpdate σ i_t j_t y vbar state.1, glickoVarUpdate σ i_t j_t vbar state.1) := by rfl
/-- Opponent-variance identities: for `ω_t = v̄_{i_t} + v̄_{j_t}`, `ω_t - v̄_{i_t} = v̄_{j_t}` and
`ω_t - v̄_{j_t} = v̄_{i_t}`, expressing effective scales via opponent variances. -/
theorem glickoEffScale_opponent_var (σ : ℝ) (vbar : ι → ℝ) (i_t j_t : ι) :
    let ω_t := vbar i_t + vbar j_t
    (ω_t - vbar i_t = vbar j_t ∧ glickoEffScale σ ω_t (vbar i_t) =
      σ * glickoScaleFactor σ (vbar j_t)) ∧
    (ω_t - vbar j_t = vbar i_t ∧ glickoEffScale σ ω_t (vbar j_t) =
      σ * glickoScaleFactor σ (vbar i_t)) := by
  intro ω_t
  have h1 : ω_t - vbar i_t = vbar j_t := by dsimp only [ω_t]; ring
  have h2 : ω_t - vbar j_t = vbar i_t := by dsimp only [ω_t]; ring
  exact ⟨⟨h1, by rw [glickoEffScale_def, h1]⟩, ⟨h2, by rw [glickoEffScale_def, h2]⟩⟩
@[simp] theorem glickoScaleFactor_zero (σ : ℝ) : glickoScaleFactor σ 0 = 1 := by
  rw [glickoScaleFactor_def, zero_mul, zero_div, add_zero, Real.sqrt_one]
/-- As opponent variance `v` tends to `0`, the Glicko scale multiplier `r(v)` tends to `1`. -/
theorem tendsto_glickoScaleFactor_zero (σ : ℝ) :
    Tendsto (glickoScaleFactor σ) (nhds 0) (nhds 1) := by
  have hc : Continuous (glickoScaleFactor σ) := by rw [funext (glickoScaleFactor_def σ)]; fun_prop
  simpa using hc.tendsto 0
/-- As opponent variance `v → 0` for `0 < σ`, the rescaled Bradley–Terry gradient and curvature
converge to their unrescaled `vSKF` values `bradleyTerryG (z / σ) y` and `bradleyTerryH (z / σ)`. -/
theorem tendsto_glicko_derivatives_of_opp_var_zero {σ : ℝ} (hσ : 0 < σ) (z : ℝ) (y : ℕ) :
    Tendsto (fun v ↦ bradleyTerryG (z / (σ * glickoScaleFactor σ v)) y) (nhds 0)
      (nhds (bradleyTerryG (z / σ) y)) ∧
    Tendsto (fun v ↦ bradleyTerryH (z / (σ * glickoScaleFactor σ v))) (nhds 0)
      (nhds (bradleyTerryH (z / σ))) := by
  have hscale : Tendsto (fun v ↦ σ * glickoScaleFactor σ v) (nhds 0) (nhds σ) := by
    simpa using (tendsto_glickoScaleFactor_zero σ).const_mul σ
  have hz := (tendsto_const_nhds (x := z)).div hscale hσ.ne'
  have hcG := Differentiable.continuous fun w ↦ (hasDerivAt_bradleyTerryG y w).differentiableAt
  have hcL := Differentiable.continuous fun w ↦ (hasDerivAt_logistic10 w).differentiableAt
  have hcH : Continuous bradleyTerryH := by
    rw [funext bradleyTerryH_def]; exact (continuous_const.mul hcL).mul (hcL.comp continuous_neg)
  exact ⟨(hcG.tendsto (z / σ)).comp hz, (hcH.tendsto (z / σ)).comp hz⟩
theorem glickoEffScale_pos {σ ω_t vbar_m : ℝ} (hσ : 0 < σ) (hdiff : 0 ≤ ω_t - vbar_m) :
    0 < glickoEffScale σ ω_t vbar_m := by
  rw [glickoEffScale_def, glickoScaleFactor_def]
  have ha := logisticGaussianFactor_pos; exact mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
/-- Replacing `ω_t` by `v̄_{t,m}` and `s` by `σ̃_{t,m}` in `vskfMeanUpdate` (with `β_t = 1`)
recovers `glickoMeanUpdate` at every coordinate `m`. -/
theorem glickoMeanUpdate_eq_vskfMeanUpdate [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (i_t j_t : ι) (y : ℕ) (vbar : ι → ℝ) (μ : EuclideanSpace ℝ ι) (m : ι) :
    let x := scheduleVec {i_t} {j_t}; let σ_tilde := glickoEffScale σ (vbar i_t + vbar j_t) (vbar m)
    (glickoMeanUpdate σ i_t j_t y vbar μ).ofLp m =
      (vskfMeanUpdate σ_tilde 1 (bradleyTerryG (skillDiff x μ / σ_tilde) y)
        (bradleyTerryH (skillDiff x μ / σ_tilde)) (vbar m) vbar x μ).ofLp m := by
  intro x σ_tilde; rw [glickoMeanUpdate_apply, vskfMeanUpdate_apply]; dsimp only [x, σ_tilde]
  rw [one_mul, mul_comm (bradleyTerryH _) (vbar m)]
/-- Replacing `ω_t` by `v̄_{t,m}` and `s` by `σ̃_{t,m}` in `vskfVarUpdate` recovers
`glickoVarUpdate` on `m ∈ {i_t, j_t}` (`i_t ≠ j_t`, `0 < σ`, `0 ≤ v̄_{i_t}`, `0 ≤ v̄_{j_t}`). -/
theorem glickoVarUpdate_eq_vskfVarUpdate [Fintype ι] [DecidableEq ι]
    {i_t j_t m : ι} (hij : i_t ≠ j_t) (hm : m ∈ ({i_t, j_t} : Finset ι))
    {σ : ℝ} (hσ : 0 < σ) {vbar : ι → ℝ} (hvi : 0 ≤ vbar i_t) (hvj : 0 ≤ vbar j_t)
    (μ : EuclideanSpace ℝ ι) :
    let x := scheduleVec {i_t} {j_t}; let σ_tilde := glickoEffScale σ (vbar i_t + vbar j_t) (vbar m)
    glickoVarUpdate σ i_t j_t vbar μ m =
      vskfVarUpdate σ_tilde (bradleyTerryH (skillDiff x μ / σ_tilde)) (vbar m) vbar x m := by
  intro x σ_tilde; set h_tilde := bradleyTerryH (skillDiff x μ / σ_tilde)
  have hunion : m ∈ ({i_t} : Finset ι) ∪ {j_t} := by simpa using hm
  have hvm : 0 ≤ vbar m ∧ 0 ≤ vbar i_t + vbar j_t - vbar m := by
    rcases Finset.mem_insert.mp hm with rfl | hmj
    · exact ⟨hvi, by linarith⟩
    · rw [Finset.mem_singleton.mp hmj]; exact ⟨hvj, by linarith⟩
  have hden : σ_tilde ^ 2 + vbar m * h_tilde ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (glickoEffScale_pos hσ hvm.2))
      (mul_nonneg hvm.1 (bradleyTerryH_pos _).le)).ne'
  rw [glickoVarUpdate_def, vskfVarUpdate_apply]; simp only [hm, ↓reduceIte]
  change vbar m * (σ_tilde ^ 2 / (σ_tilde ^ 2 + vbar m * h_tilde)) =
    vbar m * (1 - vbar m * |x.ofLp m| * (h_tilde / (σ_tilde ^ 2 + h_tilde * vbar m)))
  have hx1 : |x.ofLp m| = 1 := by
    dsimp only [x]; rw [abs_scheduleVec_apply_of_disjoint (Finset.disjoint_singleton.mpr hij)]
    simp only [hunion, ↓reduceIte]
  rw [hx1, mul_one, mul_comm h_tilde (vbar m)]; congr 1; field_simp [hden]; ring
/-- Step-size denominator inequality between Glicko and `vSKF`: for `m ∈ {i_t, j_t}` (`i_t ≠ j_t`),
`0 < σ`, `0 < v̄_{i_t}`, and `0 < v̄_{j_t}`, `v̄_m < ω_t` and Glicko's denominator `σ² + v̄_m h` is
strictly smaller than `vSKF`'s denominator `σ² + ω_t h` (`h = bradleyTerryH z`). -/
theorem glicko_stepSize_gt_vskf_stepSize [DecidableEq ι]
    {i_t j_t m : ι} (hij : i_t ≠ j_t) (hm : m ∈ ({i_t, j_t} : Finset ι)) {σ : ℝ} (hσ : 0 < σ)
    {vbar : ι → ℝ} (hvi : 0 < vbar i_t) (hvj : 0 < vbar j_t) (z : ℝ) :
    let ω_t := vskfActiveVarSum ({i_t} : Finset ι) {j_t} vbar; let h := bradleyTerryH z
    vbar m < ω_t ∧ σ ^ 2 + vbar m * h < σ ^ 2 + ω_t * h ∧
      1 / (σ ^ 2 + ω_t * h) < 1 / (σ ^ 2 + vbar m * h) := by
  intro ω_t h
  have hvm : 0 < vbar m ∧ vbar m < ω_t := by
    dsimp [ω_t]; rw [vskfActiveVarSum_singleton_pair hij]
    rcases Finset.mem_insert.mp hm with rfl | hmj
    · exact ⟨hvi, by linarith⟩
    · rw [Finset.mem_singleton.mp hmj]; exact ⟨hvj, by linarith⟩
  have hh : 0 < h := bradleyTerryH_pos z
  have hlt : σ ^ 2 + vbar m * h < σ ^ 2 + ω_t * h := by nlinarith [hvm.2]
  exact ⟨hvm.2, hlt, one_div_lt_one_div_of_lt (by have := hvm.1; positivity) hlt⟩
/-- Strict positivity of Glicko posterior variance when `i_t ≠ j_t`, `0 < σ`, and
`∀ m, 0 < v̄_{t,m}`. -/
theorem glickoVarUpdate_pos [Fintype ι] [DecidableEq ι]
    {i_t j_t : ι} (hij : i_t ≠ j_t) {σ : ℝ} (hσ : 0 < σ)
    {vbar : ι → ℝ} (hvbar : ∀ m, 0 < vbar m) (μ : EuclideanSpace ℝ ι) (m : ι) :
    0 < glickoVarUpdate σ i_t j_t vbar μ m := by
  by_cases hm : m ∈ ({i_t, j_t} : Finset ι)
  · rw [glickoVarUpdate_eq_vskfVarUpdate hij hm hσ (hvbar i_t).le (hvbar j_t).le μ]
    set σ_tilde := glickoEffScale σ (vbar i_t + vbar j_t) (vbar m)
    set h_tilde := bradleyTerryH (skillDiff (scheduleVec {i_t} {j_t}) μ / σ_tilde)
    have hdiff : 0 ≤ vbar i_t + vbar j_t - vbar m := by
      rcases Finset.mem_insert.mp hm with rfl | hmj
      · linarith [hvbar j_t]
      · rw [Finset.mem_singleton.mp hmj]; linarith [hvbar i_t]
    have hσ_pos : 0 < σ_tilde := glickoEffScale_pos hσ hdiff
    have hvm : 0 < vbar m := hvbar m
    have hh : 0 < h_tilde := bradleyTerryH_pos _
    have hunion : m ∈ ({i_t} : Finset ι) ∪ {j_t} := by simpa using hm
    rw [vskfVarUpdate_apply,
      abs_scheduleVec_apply_of_disjoint (Finset.disjoint_singleton.mpr hij)]
    simp only [hunion, ↓reduceIte, mul_one]
    have hlt : vbar m * (h_tilde / (σ_tilde ^ 2 + h_tilde * vbar m)) < 1 := by
      rw [mul_div_assoc', div_lt_one (by positivity)]
      linarith [sq_pos_of_pos hσ_pos]
    exact mul_pos hvm (sub_pos.mpr hlt)
  · rw [glickoVarUpdate_def]
    simp only [hm, ↓reduceIte]
    exact hvbar m
/-- Counterexample on `Fin 2` (`i_t = 0`, `j_t = 1`, `σ = 1`, `v_prev = (1/200, 199/200)`,
`ε = 1/200`, `μ = (5, 0)`, `y = 0`, `β_t = 1`): Glicko's mean update magnitude on player `0` is
strictly smaller than `vSKF`'s despite `v̄_0 < ω_0`. -/
theorem glickoMeanUpdate_step_lt_vskf_counterexample :
    let v_prev : Fin 2 → ℝ := ![1 / 200, 199 / 200]
    let ε : ℝ := 1 / 200
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 0]
    |((glickoStep 1 ε 0 1 0 (μ, v_prev)).1).ofLp 0 - μ.ofLp 0| <
      |((vskfStep bradleyTerryG bradleyTerryCurv 1 1 ε {0} {1} 0 (μ, v_prev)).1).ofLp 0 -
        μ.ofLp 0| := by
  intro v_prev ε μ
  let x := scheduleVec ({(0 : Fin 2)} : Finset (Fin 2)) {1}
  let vbar : Fin 2 → ℝ := fun m ↦ v_prev m + ε
  have hvbar0 : vbar 0 = 1 / 100 := by dsimp [vbar, v_prev, ε]; norm_num
  have hvbar1 : vbar 1 = 1 := by dsimp [vbar, v_prev, ε]; norm_num
  have hvbarV : vskfPredVarVec 1 ε v_prev = vbar := by
    ext m; rw [vskfPredVarVec_apply]; dsimp [vbar]; ring
  have hx0 : x.ofLp 0 = 1 :=
    scheduleVec_apply_of_mem_left (Finset.disjoint_singleton.mpr (by decide))
      (Finset.mem_singleton_self 0)
  have hdiff : skillDiff x μ = 5 := by
    rw [skillDiff_scheduleVec_eq_sum_sub_sum]; simp [μ]
  have hω : vskfActiveVarSum ({(0 : Fin 2)} : Finset (Fin 2)) {1} vbar = 101 / 100 := by
    rw [vskfActiveVarSum_singleton_pair (by decide), hvbar0, hvbar1]; norm_num
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog10_lt : Real.log 10 < 4 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp4 : (10 : ℝ) < Real.exp 4 :=
      calc (10 : ℝ) < (2 : ℝ) ^ 4 := by norm_num
        _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ hexp1 (by positivity) (by norm_num)
        _ = Real.exp ((4 : ℕ) * 1) := (Real.exp_nat_mul 1 4).symm
        _ = Real.exp 4 := by norm_num
    rw [← Real.log_exp 4]
    exact Real.log_lt_log (by norm_num) hexp4
  have hG0_abs : ∀ z : ℝ, |bradleyTerryG z 0| = Real.log 10 * logistic10 z := fun z ↦ by
    rw [bradleyTerryG_def, Nat.cast_zero, zero_sub, mul_neg, abs_neg,
      abs_of_pos (mul_pos hlog10_pos (logistic10_pos z))]
  let σ_tilde := glickoEffScale 1 (vbar 0 + vbar 1) (vbar 0)
  have hσ_eq : σ_tilde = Real.sqrt (1 + logisticGaussianFactor) := by
    dsimp [σ_tilde]
    rw [glickoEffScale_def, one_mul, show vbar 0 + vbar 1 - vbar 0 = vbar 1 by ring, hvbar1,
      glickoScaleFactor_def, one_mul, one_pow, div_one]
  have hσ_gt : Real.sqrt 2 < σ_tilde := by
    rw [hσ_eq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [one_lt_logisticGaussianFactor])
  have hσ_pos : 0 < σ_tilde :=
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).trans hσ_gt
  have hG_bound :
      |((glickoStep 1 ε 0 1 0 (μ, v_prev)).1).ofLp 0 - μ.ofLp 0| <
        (1 / 100 : ℝ) * (Real.log 10 / Real.sqrt 2) := by
    rw [glickoStep_def]; dsimp only
    rw [glickoMeanUpdate_apply]; dsimp only
    change |μ.ofLp 0 + vbar 0 * x.ofLp 0 * (σ_tilde * bradleyTerryG (skillDiff x μ / σ_tilde) 0 /
        (σ_tilde ^ 2 + vbar 0 * bradleyTerryH (skillDiff x μ / σ_tilde))) - μ.ofLp 0| < _
    rw [add_sub_cancel_left, hvbar0, hx0, hdiff, mul_one]
    have hh_pos : 0 < bradleyTerryH (5 / σ_tilde) := bradleyTerryH_pos _
    have hden_pos : 0 < σ_tilde ^ 2 + (1 / 100 : ℝ) * bradleyTerryH (5 / σ_tilde) := by positivity
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100), abs_div,
      abs_of_pos hden_pos, abs_mul, abs_of_pos hσ_pos, hG0_abs]
    have hfrac1 :
        σ_tilde * (Real.log 10 * logistic10 (5 / σ_tilde)) /
          (σ_tilde ^ 2 + (1 / 100 : ℝ) * bradleyTerryH (5 / σ_tilde)) <
          σ_tilde * Real.log 10 / σ_tilde ^ 2 :=
      div_lt_div₀
        (mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right hlog10_pos (logistic10_lt_one _)) hσ_pos)
        (by linarith) (by positivity) (by positivity)
    have hfrac2 : σ_tilde * Real.log 10 / σ_tilde ^ 2 < Real.log 10 / Real.sqrt 2 := by
      rw [sq, mul_div_mul_left _ _ hσ_pos.ne']
      exact div_lt_div_of_pos_left hlog10_pos (Real.sqrt_pos.mpr (by norm_num)) hσ_gt
    exact mul_lt_mul_of_pos_left (hfrac1.trans hfrac2) (by norm_num)
  have h10_neg5 : (10 : ℝ) ^ (-5 : ℝ) = 1 / 100000 := by
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hl5 : logistic10 5 = 100000 / 100001 := by
    rw [logistic10_def, h10_neg5]; norm_num
  have hln5 : logistic10 (-5) = 1 / 100001 := by
    rw [logistic10_neg, hl5]; norm_num
  have hH5 : bradleyTerryH 5 < 16 / 100000 := by
    have hlog_sq : (Real.log 10) ^ 2 < 16 := by nlinarith
    rw [bradleyTerryH_def, hl5, hln5]
    nlinarith
  have hV_bound :
      (1 / 100 : ℝ) * (Real.log 10 * ((9 / 10 : ℝ) / (1001 / 1000))) <
        |((vskfStep bradleyTerryG bradleyTerryCurv 1 1 ε {0} {1} 0 (μ, v_prev)).1).ofLp 0 -
          μ.ofLp 0| := by
    rw [vskfStep_def]; dsimp only
    rw [vskfMeanUpdate_apply]; dsimp only
    rw [hvbarV, hω, hvbar0, hx0, hdiff]
    simp only [one_mul, div_one, one_pow, bradleyTerryCurv_apply, add_sub_cancel_left]
    have hh5_pos : 0 < bradleyTerryH 5 := bradleyTerryH_pos 5
    have hden_pos : 0 < 1 + bradleyTerryH 5 * (101 / 100 : ℝ) := by positivity
    rw [mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100), abs_div,
      abs_of_pos hden_pos, hG0_abs, mul_div_assoc]
    have hden_lt : 1 + bradleyTerryH 5 * (101 / 100 : ℝ) < 1001 / 1000 := by linarith
    have hl5_gt : (9 / 10 : ℝ) < logistic10 5 := by rw [hl5]; norm_num
    have hfrac_gt :
        (9 / 10 : ℝ) / (1001 / 1000) < logistic10 5 / (1 + bradleyTerryH 5 * (101 / 100 : ℝ)) :=
      (div_lt_div_of_pos_right hl5_gt (by norm_num : (0 : ℝ) < 1001 / 1000)).trans
        (div_lt_div_of_pos_left (logistic10_pos 5) hden_pos hden_lt)
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hfrac_gt hlog10_pos) (by norm_num)
  have hcmp_sqrt : 1 / Real.sqrt 2 < (9 / 10 : ℝ) / (1001 / 1000) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hbridge :
      (1 / 100 : ℝ) * (Real.log 10 / Real.sqrt 2) <
        (1 / 100 : ℝ) * (Real.log 10 * ((9 / 10 : ℝ) / (1001 / 1000))) := by
    rw [div_eq_mul_one_div (Real.log 10) (Real.sqrt 2)]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hcmp_sqrt hlog10_pos) (by norm_num)
  exact hG_bound.trans (hbridge.trans hV_bound)
/-! ### Comparison with Elo -/
/-- Base-10 logistic Elo update `μ_t = μ_{t-1} + K̃ s (y_t - F_L(x_tᵀ μ_{t-1} / s)) x_t`. -/
noncomputable def eloLogisticStep [Fintype ι] (s K_tilde : ℝ)
    (x : EuclideanSpace ℝ ι) (y : ℕ) (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  μ + (K_tilde * s * ((y : ℝ) - logistic10 (skillDiff x μ / s))) • x
lemma eloLogisticStep_def [Fintype ι] (s K_tilde : ℝ)
    (x : EuclideanSpace ℝ ι) (y : ℕ) (μ : EuclideanSpace ℝ ι) : eloLogisticStep s K_tilde x y μ =
      μ + (K_tilde * s * ((y : ℝ) - logistic10 (skillDiff x μ / s))) • x := by rfl
@[simp] lemma eloLogisticStep_apply [Fintype ι] (s K_tilde : ℝ)
    (x : EuclideanSpace ℝ ι) (y : ℕ) (μ : EuclideanSpace ℝ ι) (m : ι) :
    (eloLogisticStep s K_tilde x y μ).ofLp m =
      μ.ofLp m + K_tilde * s * ((y : ℝ) - logistic10 (skillDiff x μ / s)) * x.ofLp m := by rfl
/-- With `β_t = 1`, Bradley–Terry `sgStepGain` equals `eloLogisticStep` with `K̃ = K log 10`. -/
theorem sgStepGain_bradleyTerry_eq_eloLogisticStep [Fintype ι]
    (s K : ℝ) (x : EuclideanSpace ℝ ι) (y : ℕ) (μ : EuclideanSpace ℝ ι) :
    sgStepGain bradleyTerryG s 1 K x y μ = eloLogisticStep s (K * Real.log 10) x y μ := by
  rw [sgStepGain_def, eloLogisticStep_def, one_mul, bradleyTerryG_def]; congr 1; congr 1; ring
/-- With `β_t = 1`, `s ≠ 0`, and `v̄ = K s²`, `sgStep bradleyTerryG` equals
`eloLogisticStep s (K * Real.log 10)`. -/
theorem sgStep_bradleyTerry_eq_eloLogisticStep [Fintype ι]
    {s : ℝ} (hs : s ≠ 0) (K : ℝ) (x : EuclideanSpace ℝ ι) (y : ℕ) (μ : EuclideanSpace ℝ ι) :
    sgStep bradleyTerryG s 1 (K * s ^ 2) x y μ = eloLogisticStep s (K * Real.log 10) x y μ := by
  rw [← sgStepGain_bradleyTerry_eq_eloLogisticStep, sgStep_def, sgStepGain_def]
  congr 1; congr 1; field_simp [hs]
/-- Multiplicative Thurstone gradient weight `ξ(z) = N̄(z) / (Φ(z) Φ(-z))`. -/
noncomputable def thurstoneXi (z : ℝ) : ℝ := stdNormalPDF z / (stdNormalCDF z * stdNormalCDF (-z))
lemma thurstoneXi_def (z : ℝ) :
    thurstoneXi z = stdNormalPDF z / (stdNormalCDF z * stdNormalCDF (-z)) := by rfl
theorem thurstoneXi_pos (z : ℝ) : 0 < thurstoneXi z :=
  thurstoneXi_def z ▸ div_pos (stdNormalPDF_pos z)
    (mul_pos (stdNormalCDF_pos z) (stdNormalCDF_pos (-z)))
theorem thurstoneXi_neg (z : ℝ) : thurstoneXi (-z) = thurstoneXi z := by
  rw [thurstoneXi_def, thurstoneXi_def, stdNormalPDF_neg, neg_neg, mul_comm]
/-- Original Gaussian Elo update `μ_t = μ_{t-1} + K s (y_t - Φ(x_tᵀ μ_{t-1} / s)) x_t`. -/
noncomputable def eloGaussianStep [Fintype ι] (s K : ℝ)
    (x : EuclideanSpace ℝ ι) (y : ℕ) (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  μ + (K * s * ((y : ℝ) - stdNormalCDF (skillDiff x μ / s))) • x
lemma eloGaussianStep_def [Fintype ι] (s K : ℝ)
    (x : EuclideanSpace ℝ ι) (y : ℕ) (μ : EuclideanSpace ℝ ι) : eloGaussianStep s K x y μ =
      μ + (K * s * ((y : ℝ) - stdNormalCDF (skillDiff x μ / s))) • x := by rfl
@[simp] lemma eloGaussianStep_apply [Fintype ι] (s K : ℝ)
    (x : EuclideanSpace ℝ ι) (y : ℕ) (μ : EuclideanSpace ℝ ι) (m : ι) :
    (eloGaussianStep s K x y μ).ofLp m =
      μ.ofLp m + K * s * ((y : ℝ) - stdNormalCDF (skillDiff x μ / s)) * x.ofLp m := by rfl
/-- Factorization `g(z; y) = (y - Φ(z)) ξ(z)` of the Thurstone gradient for `y ∈ {0, 1}`. -/
theorem thurstoneG_eq_sub_cdf_mul_xi {y : ℕ} (hy : y = 0 ∨ y = 1) (z : ℝ) :
    thurstoneG z y = ((y : ℝ) - stdNormalCDF z) * thurstoneXi z := by
  have hpos : stdNormalCDF z ≠ 0 := (stdNormalCDF_pos z).ne'
  have hneg : stdNormalCDF (-z) ≠ 0 := (stdNormalCDF_pos (-z)).ne'
  rcases hy with rfl | rfl
  · rw [thurstoneG_zero, thurstoneV_def, stdNormalPDF_neg, thurstoneXi_def, Nat.cast_zero, zero_sub]
    field_simp [hpos, hneg]
  · have h1 : 1 - stdNormalCDF z = stdNormalCDF (-z) := by linarith [stdNormalCDF_add_neg z]
    rw [thurstoneG_one, thurstoneV_def, thurstoneXi_def, Nat.cast_one, h1]; field_simp [hpos, hneg]
/-- With `β_t = 1` and `y ∈ {0, 1}`, Thurstone `SG` takes the `ξ`-weighted residual form. -/
theorem sgStepGain_thurstone_eq [Fintype ι] {y : ℕ} (hy : y = 0 ∨ y = 1)
    (s K : ℝ) (x μ : EuclideanSpace ℝ ι) : sgStepGain thurstoneG s 1 K x y μ =
      μ + (K * s * ((y : ℝ) - stdNormalCDF (skillDiff x μ / s)) *
        thurstoneXi (skillDiff x μ / s)) • x := by
  rw [sgStepGain_def, one_mul, thurstoneG_eq_sub_cdf_mul_xi hy]; congr 1; congr 1; ring
/-- Exact value `ξ(0) = 2 √(2 / π)` at equal skill. -/
theorem thurstoneXi_zero : thurstoneXi 0 = 2 * Real.sqrt (2 / Real.pi) := by
  rw [thurstoneXi_def, neg_zero, stdNormalPDF_def, stdNormalCDF_eq_gaussianQ_neg, neg_zero,
    ← div_div, gaussianPDFReal_zero_div_gaussianQ_zero, gaussianQ_zero]; ring
/-- For every `0 < z`, Gordon's Mills-ratio inequality implies `z < ξ(z)`. -/
theorem lt_thurstoneXi_of_pos {z : ℝ} (hz : 0 < z) : z < thurstoneXi z := by
  have hz_lt_inv : z < (millsRatio z)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (millsRatio_pos z), mul_comm]
    exact (lt_div_iff₀ hz).mp (one_div z ▸ millsRatio_lt_inv hz)
  have hinv_eq : (millsRatio z)⁻¹ = stdNormalPDF z / stdNormalCDF (-z) := by
    rw [millsRatio_def, inv_div, stdNormalCDF_eq_gaussianQ_neg (-z), neg_neg, stdNormalPDF_def]
  have hpdf_pos : 0 < stdNormalPDF z / stdNormalCDF (-z) :=
    div_pos (stdNormalPDF_pos z) (stdNormalCDF_pos (-z))
  rw [thurstoneXi_def, show stdNormalPDF z / (stdNormalCDF z * stdNormalCDF (-z)) =
    (stdNormalPDF z / stdNormalCDF (-z)) / stdNormalCDF z by ring]
  exact (hz_lt_inv.trans_eq hinv_eq).trans
    ((lt_div_iff₀ (stdNormalCDF_pos z)).mpr (by nlinarith [stdNormalCDF_lt_one z]))
/-- Strict non-constancy witness `ξ(0) < 3 < ξ(3)` (hence `ξ(0) ≠ ξ(3)`). -/
theorem thurstoneXi_zero_lt_three_and_three_lt_three : thurstoneXi 0 < 3 ∧ 3 < thurstoneXi 3 := by
  refine ⟨?_, lt_thurstoneXi_of_pos (by norm_num)⟩; rw [thurstoneXi_zero]
  have hlt1 : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  linarith [(Real.sqrt_lt_sqrt (by positivity) hlt1).trans_eq Real.sqrt_one]
theorem thurstoneXi_zero_ne_three : thurstoneXi 0 ≠ thurstoneXi 3 :=
  ne_of_lt (thurstoneXi_zero_lt_three_and_three_lt_three.1.trans
    thurstoneXi_zero_lt_three_and_three_lt_three.2)
/-- `thurstoneXi` diverges to `+∞` as `z → +∞`. -/
theorem tendsto_thurstoneXi_atTop : Tendsto thurstoneXi atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz using (lt_thurstoneXi_of_pos hz).le
/-- For any `0 < K`, `0 < s`, `y ∈ {0, 1}`, and `x ≠ 0`, no constant gain `K_elo : ℝ` makes
`eloGaussianStep s K_elo x y` agree with `sgStepGain thurstoneG s 1 K x y` across all `μ`. -/
theorem not_exists_eloGaussianStep_eq_sgStepGain_thurstone [Fintype ι] {s K : ℝ} (hs : 0 < s)
    (hK : 0 < K) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) {y : ℕ} (hy : y = 0 ∨ y = 1) :
    ¬∃ K_elo : ℝ, ∀ μ : EuclideanSpace ℝ ι,
      sgStepGain thurstoneG s 1 K x y μ = eloGaussianStep s K_elo x y μ := by
  rintro ⟨K_elo, hEq⟩
  have hres_ne : ∀ z : ℝ, (y : ℝ) - stdNormalCDF z ≠ 0 := fun z ↦ by
    rcases hy with rfl | rfl <;>
      simp [sub_ne_zero, (stdNormalCDF_pos z).ne', (stdNormalCDF_lt_one z).ne']
  have hscalar : ∀ μ : EuclideanSpace ℝ ι, K * thurstoneXi (skillDiff x μ / s) = K_elo := fun μ ↦ by
    have hμ := hEq μ; rw [sgStepGain_thurstone_eq hy, eloGaussianStep_def, add_right_inj] at hμ
    exact mul_right_cancel₀ (mul_ne_zero hs.ne' (hres_ne _))
      (by linear_combination smul_left_injective ℝ hx hμ)
  have h0 : K * thurstoneXi 0 = K_elo := by simpa [skillDiff_zero_right, zero_div] using hscalar 0
  let μ₃ : EuclideanSpace ℝ ι := ((3 * s) / ⟪x, x⟫_ℝ) • x
  have hz3 : skillDiff x μ₃ / s = 3 := by
    rw [skillDiff_smul_right, skillDiff_def, div_mul_cancel₀ _ (inner_self_ne_zero.mpr hx),
      mul_div_cancel_right₀ _ hs.ne']
  have h3 := hscalar μ₃; rw [hz3] at h3
  exact thurstoneXi_zero_ne_three (mul_left_cancel₀ hK.ne' (h0.trans h3.symm))
/-- Specialization of `not_exists_eloGaussianStep_eq_sgStepGain_thurstone` to disjoint rosters
`I, J` with `I` non-empty and home-win outcome `y = 1`. -/
theorem not_exists_eloGaussianStep_eq_sgStepGain_thurstone_scheduleVec [Fintype ι] [DecidableEq ι]
    {I J : Finset ι} (hIJ : Disjoint I J) (hI : I.Nonempty) {s K : ℝ} (hs : 0 < s) (hK : 0 < K) :
    ¬∃ K_elo : ℝ, ∀ μ : EuclideanSpace ℝ ι, sgStepGain thurstoneG s 1 K (scheduleVec I J) 1 μ =
      eloGaussianStep s K_elo (scheduleVec I J) 1 μ := by
  refine not_exists_eloGaussianStep_eq_sgStepGain_thurstone hs hK ?_ (Or.inr rfl)
  obtain ⟨i, hi⟩ := hI; intro hzero
  have h1 := scheduleVec_apply_of_mem_left hIJ hi; rw [hzero] at h1; simp at h1
/-! ### Logistic–Gaussian Rescaling under `Prop:SKF.scale` -/
/-- Under `Prop:SKF.scale`, scaling the logistic scale from `s_L = √a` (`a = 3 (log 10)² / π²`)
to `1` rescales the Kalman Filter mean sequence by dividing `(v₀, ε)` by `s_L² = a`. -/
theorem prop_skf_scale_logisticGaussian_kfMean [Fintype ι] [DecidableEq ι]
    {Y : Type*} (g h : ℝ → Y → ℝ) (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ)
    (v₀ ε : ℝ) (t : ℕ) :
    let s := Real.sqrt logisticGaussianFactor
    kfMean g h x y β τ s v₀ ε t =
      s • kfMean g h x y β τ 1 (v₀ / logisticGaussianFactor) (ε / logisticGaussianFactor) t := by
  intro s
  have ha : 0 < logisticGaussianFactor := logisticGaussianFactor_pos
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsq : s ^ 2 = logisticGaussianFactor := Real.sq_sqrt ha.le
  have hsc := prop_skf_scale_kfMean g h x y β τ hs
    (v₀ / logisticGaussianFactor) (ε / logisticGaussianFactor) t
  rwa [hsq, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ ha.ne'] at hsc
/-- Under `Prop:SKF.scale`, scaling the logistic scale from `s_L = √a` (`a = 3 (log 10)² / π²`)
to `1` rescales the Kalman Filter covariance sequence by dividing `(v₀, ε)` by `s_L² = a`. -/
theorem prop_skf_scale_logisticGaussian_kfCov [Fintype ι] [DecidableEq ι]
    {Y : Type*} (g h : ℝ → Y → ℝ) (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ)
    (v₀ ε : ℝ) (t : ℕ) :
    let s := Real.sqrt logisticGaussianFactor
    kfCov g h x y β τ s v₀ ε t =
      logisticGaussianFactor •
        kfCov g h x y β τ 1 (v₀ / logisticGaussianFactor) (ε / logisticGaussianFactor) t := by
  intro s
  have ha : 0 < logisticGaussianFactor := logisticGaussianFactor_pos
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsq : s ^ 2 = logisticGaussianFactor := Real.sq_sqrt ha.le
  have hsc := prop_skf_scale_kfCov g h x y β τ hs
    (v₀ / logisticGaussianFactor) (ε / logisticGaussianFactor) t
  rwa [hsq, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ ha.ne'] at hsc
/-- Rescaling `(v₀, ε)` by `1 / √a` rather than `1 / a` does not agree with `a⁻¹ • V_0(√a, v₀, ε)`
even at `t = 0` for any nonempty `ι` and `0 < v₀`. -/
theorem kfCov_sqrt_logisticGaussian_ne [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Y : Type*} (g h : ℝ → Y → ℝ) (x : ℕ → EuclideanSpace ℝ ι) (y : ℕ → Y) (β τ : ℕ → ℝ)
    {v₀ : ℝ} (hv₀ : 0 < v₀) (ε : ℝ) :
    let s := Real.sqrt logisticGaussianFactor
    kfCov g h x y β τ 1 (v₀ / s) (ε / s) 0 ≠
      (logisticGaussianFactor)⁻¹ • kfCov g h x y β τ s v₀ ε 0 := by
  intro s heq
  let m : ι := Classical.arbitrary ι
  have hdiag := congr_arg (fun M : Matrix ι ι ℝ ↦ M m m) heq
  simp only [kfCov_def, kfSeqFrom_zero, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hdiag
  have hinv : logisticGaussianFactor⁻¹ = s⁻¹ := by
    refine mul_left_cancel₀ hv₀.ne' ?_
    calc v₀ * logisticGaussianFactor⁻¹ = logisticGaussianFactor⁻¹ * v₀ := mul_comm _ _
      _ = v₀ / s := hdiag.symm
      _ = v₀ * s⁻¹ := div_eq_mul_inv v₀ s
  exact logisticGaussianFactor_inv_ne_inv_sqrt hinv
/-- On `Fin 2` with Bradley–Terry model, `v₀ = 1`, `ε = 0`, `β = 1`, and a single game `{0}` vs
`{1}`, dividing `v₀` by `√a` rather than `a` produces a strictly different mean at step `t = 1`
than `s⁻¹ • kfMean ... (√a) 1 0 1`. -/
theorem kfMean_sqrt_logisticGaussian_ne :
    let s := Real.sqrt logisticGaussianFactor
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ scheduleVec {0} {1}
    let y : ℕ → ℕ := fun _ ↦ 1
    let β : ℕ → ℝ := fun _ ↦ 1
    let τ : ℕ → ℝ := fun t ↦ (t : ℝ)
    kfMean bradleyTerryG bradleyTerryCurv x y β τ 1 (1 / s) 0 1 ≠
      s⁻¹ • kfMean bradleyTerryG bradleyTerryCurv x y β τ s 1 0 1 := by
  intro s x y β τ heq
  have ha_pos : 0 < logisticGaussianFactor := logisticGaussianFactor_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ha_pos
  have hscale :
      s⁻¹ • kfMean bradleyTerryG bradleyTerryCurv x y β τ s 1 0 1 =
        kfMean bradleyTerryG bradleyTerryCurv x y β τ 1 (1 / logisticGaussianFactor) 0 1 := by
    rw [prop_skf_scale_logisticGaussian_kfMean, zero_div, smul_smul,
      show s⁻¹ * Real.sqrt logisticGaussianFactor = 1 from inv_mul_cancel₀ hs_pos.ne', one_smul]
  rw [hscale] at heq
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hl0 : logistic10 0 = 1 / 2 := by
    rw [logistic10_def, neg_zero, Real.rpow_zero]; norm_num
  have hg0 : bradleyTerryG 0 1 = Real.log 10 / 2 := by
    rw [bradleyTerryG_def, Nat.cast_one, hl0]; ring
  have hh0 : bradleyTerryCurv 0 1 = (Real.log 10) ^ 2 / 4 := by
    rw [bradleyTerryCurv_apply, bradleyTerryH_def, neg_zero, hl0]; ring
  have hstep : ∀ v : ℝ,
      (kfMean bradleyTerryG bradleyTerryCurv x y β τ 1 v 0 1).ofLp 0 =
        v * (Real.log 10 / 2) / (1 + (Real.log 10) ^ 2 / 4 * (2 * v)) := fun v ↦ by
    rw [kfMean_def, kfSeqFrom_succ, kfSeqFrom_zero, kfStep_def]
    dsimp only
    rw [driftVarStep_apply, mul_zero, kfPredCov_def]
    simp only [β, y, one_pow, one_smul, zero_smul, add_zero, skillDiff_zero_right, mul_zero,
      zero_div, hg0, hh0, kfMeanUpdate_apply, PiLp.zero_apply, zero_add]
    have hpred : kfPredVar (v • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (x 0) = 2 * v := by
      rw [kfPredVar_scale, kfPredVar_def, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
      simp [x]; ring
    have hmul0 : Matrix.mulVec (v • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (x 0).ofLp 0 = v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      simp [x]
    rw [hpred, hmul0]; ring
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
  rw [hstep (1 / s), hstep (1 / logisticGaussianFactor)] at hcoord
  simp only [one_div] at hcoord
  set g₀ := Real.log 10 / 2
  set h₀ := (Real.log 10) ^ 2 / 4
  have hg₀_pos : 0 < g₀ := div_pos hlog10_pos two_pos
  have hh₀_pos : 0 < h₀ := div_pos (sq_pos_of_pos hlog10_pos) (by norm_num)
  have ha_inv_pos : 0 < logisticGaussianFactor⁻¹ := inv_pos.mpr ha_pos
  have hs_inv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
  have hlt :
      logisticGaussianFactor⁻¹ * g₀ / (1 + h₀ * (2 * logisticGaussianFactor⁻¹)) <
        s⁻¹ * g₀ / (1 + h₀ * (2 * s⁻¹)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff_eq :
        s⁻¹ * g₀ * (1 + h₀ * (2 * logisticGaussianFactor⁻¹)) -
          logisticGaussianFactor⁻¹ * g₀ * (1 + h₀ * (2 * s⁻¹)) =
          (s⁻¹ - logisticGaussianFactor⁻¹) * g₀ := by ring
    linarith [mul_pos (sub_pos.mpr logisticGaussianFactor_inv_lt_inv_sqrt) hg₀_pos]
  exact hlt.ne' hcoord
end Papers.arxiv_2104_14012
