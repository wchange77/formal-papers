module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Krikidis, Constantinos Psomas,
   "Estimation-Energy Tradeoff for Scalar Gauss-Markov Signals with Kalman Filtering",
   arXiv:2110.13458 (v1), https://arxiv.org/abs/2110.13458. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2110_13458.StaticEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Gauss-Markov Estimation and Energy Harvesting over a Rayleigh Fading Channel

Formalizes Section II-B ("Gauss-Markov over a Rayleigh fading channel") and Appendix A ("Proof of
Theorem 1") of Ioannis Krikidis and Constantinos Psomas, *"Estimation-Energy Tradeoff for Scalar
Gauss-Markov Signals with Kalman Filtering"* (`arXiv:2110.13458v1`), under standard Lean axioms.

## Main declarations

* Conditional MMSE step, parametric CDF (``, eqs. (17), (34)–(35), lines 270–278),
  and `expMeasure` law: `fadingMmseStep`, `fadingCdfBound`, `measureReal_ge_of_hasLaw_expMeasure`,
  `measureReal_fadingMmseStep_le_eq_fadingCdfBound`.
* Sequential fading Kalman MMSE process (`fadingMmseSeq`, `fadingPredMmseSeq`):
  `fadingPredMmseSeq_le_stateVar`, `fadingMmseSeq_mem_Icc_ae`, `fadingMmseSeq_cdf_bounds`,
  `fadingMmseSeq_mean_bounds`, and sequential counterexample
  `measureReal_fadingPredMmseSeq_one_lt_one_add_sq_pos`.
* Repaired CDF bounds, counterexamples (``, eq. (16), line 130, line 141, line 279),
  and mean MMSE closed form $\Theta(c)$ with Bochner expectation bounds (eqs. (18)–(19), lines
  145–150): `mul_one_add_sq_lt_div_one_sub_sq`, `fadingCdfBound_one_add_sq_gt_div_one_sub_sq`,
  `fadingCdfBound_fig4a_counterexample`, `predMmse_lt_one_add_sq_of_updMmse_lt`,
  `fadingMmse_cdf_bounds_of_pred_bounds`, `fadingMmse_cdf_bounds_unconditional`,
  `fadingMmse_cdf_bounds_two_step`, `fadingMeanBoundIntegral_eq_fadingMeanBoundTheta`,
  `integral_eq_intervalIntegral_one_sub_measureReal_le`, `fadingMmse_mean_bounds_of_pred_bounds`,
  `fadingMmse_mean_bounds_unconditional`, `fadingMmse_mean_bounds_two_step`.
* Rayleigh-fading harvested energy (eq. (20), lines 154–156): `fadingHarvestedEnergy`,
  `fadingAsympHarvestedEnergy`, `fadingHarvestedEnergy_eq_mul_mean_channel_gain`,
  `integral_fadingHarvestSignal_eq_mul_integral_normSq`,
  `integral_fadingHarvestSignal_stateSeq_eq_fadingHarvestedEnergy`,
  `tendsto_fadingHarvestedEnergy_atTop`.

## Formalization notes

* Theorem 1 (eq. (16), line 130, `arXiv:2110.13458v1`) prints $F(\sigma_u^2(1+a^2), x) \le
  F_{M_n}(x) \le F(\sigma_u^2/(1-a^2), x)$, reversing the antitone order of $c \mapsto F(c, x)$
  (`fadingCdfBound_one_add_sq_gt_div_one_sub_sq`, `fadingCdfBound_fig4a_counterexample`).
* Appendix A (line 279) substitutes $c_b = \sigma_u^2$ into $c = a^2 c_b + \sigma_u^2$, whereas
  $M(n-1|n-1) \ge 0$ yields $M(n|n-1) \ge \sigma_u^2$ unconditionally (`fadingMmseSeq_cdf_bounds`,
  `measureReal_fadingPredMmseSeq_one_lt_one_add_sq_pos`) and $M(n|n-1) \ge \sigma_u^2(1+a^2)$ when
  $M(n-1|n-1) \ge \sigma_u^2$ (`fadingMmse_cdf_bounds_two_step`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_13458

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Interval

/-! ### Section 1: Conditional Fading MMSE Step and Parametric CDF Function -/

/-- Updated Kalman MMSE step $\sigma_e^2 / (\sigma_e^2 / c + \rho |h(n)|^2)$ given prediction
variance $c = M(n|n-1)$ and instantaneous channel power gain `hNormSq` $= |h(n)|^2$. -/
def fadingMmseStep (σeSq ρ c hNormSq : ℝ) : ℝ := σeSq / (σeSq / c + ρ * hNormSq)
/-- Unfolding lemma for `fadingMmseStep`. -/
theorem fadingMmseStep_def (σeSq ρ c hNormSq : ℝ) :
    fadingMmseStep σeSq ρ c hNormSq = σeSq / (σeSq / c + ρ * hNormSq) := by rfl

/-- Rational form `(σeSq * c) / (σeSq + ρ * hNormSq * c)` of `fadingMmseStep` for `c ≠ 0`. -/
theorem fadingMmseStep_eq_mul_div (σeSq ρ : ℝ) {c : ℝ} (hNormSq : ℝ) (hc : c ≠ 0) :
    fadingMmseStep σeSq ρ c hNormSq = (σeSq * c) / (σeSq + ρ * hNormSq * c) := by
  rw [fadingMmseStep_def, div_add' _ _ _ hc, div_div_eq_mul_div]

/-- Positivity of `fadingMmseStep` for `σeSq > 0`, `ρ ≥ 0`, `c > 0`, and `hNormSq ≥ 0`. -/
theorem fadingMmseStep_pos {σeSq ρ c hNormSq : ℝ}
    (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hc : 0 < c) (hh : 0 ≤ hNormSq) :
    0 < fadingMmseStep σeSq ρ c hNormSq :=
  div_pos hσe (add_pos_of_pos_of_nonneg (div_pos hσe hc) (mul_nonneg hρ hh))

/-- Nonnegativity of `fadingMmseStep` for `σeSq ≥ 0`, `ρ ≥ 0`, `c ≥ 0`, and `hNormSq ≥ 0`. -/
theorem fadingMmseStep_nonneg {σeSq ρ c hNormSq : ℝ}
    (hσe : 0 ≤ σeSq) (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (hh : 0 ≤ hNormSq) :
    0 ≤ fadingMmseStep σeSq ρ c hNormSq :=
  div_nonneg hσe (add_nonneg (div_nonneg hσe hc) (mul_nonneg hρ hh))

/-- The updated MMSE never exceeds the prediction variance `c`. -/
theorem fadingMmseStep_le_left {σeSq ρ c hNormSq : ℝ}
    (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hc : 0 < c) (hh : 0 ≤ hNormSq) :
    fadingMmseStep σeSq ρ c hNormSq ≤ c := by
  rw [fadingMmseStep_eq_mul_div σeSq ρ hNormSq hc.ne',
    div_le_iff₀ (add_pos_of_pos_of_nonneg hσe (mul_nonneg (mul_nonneg hρ hh) hc.le))]
  nlinarith [mul_nonneg (mul_nonneg hρ hh) (sq_nonneg c)]

/-- Strict monotonicity of `fadingMmseStep` in the prediction variance `c > 0`. -/
theorem fadingMmseStep_strictMonoOn_c {σeSq ρ hNormSq : ℝ}
    (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) :
    StrictMonoOn (fun c ↦ fadingMmseStep σeSq ρ c hNormSq) (Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hdiv : σeSq / c₂ < σeSq / c₁ := div_lt_div_of_pos_left hσe hc₁ hlt
  have hden₂ : 0 < σeSq / c₂ + ρ * hNormSq :=
    add_pos_of_pos_of_nonneg (div_pos hσe hc₂) (mul_nonneg hρ hh)
  exact div_lt_div_of_pos_left hσe hden₂ (by linarith)

/-- Monotonicity of `fadingMmseStep` in `c > 0`. -/
theorem fadingMmseStep_le_of_le_c {σeSq ρ c₁ c₂ hNormSq : ℝ}
    (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) (hh : 0 ≤ hNormSq) :
    fadingMmseStep σeSq ρ c₁ hNormSq ≤ fadingMmseStep σeSq ρ c₂ hNormSq :=
  (fadingMmseStep_strictMonoOn_c hσe hρ hh).monotoneOn hc₁ (hc₁.trans_le hle) hle

/-- Antitonicity of `fadingMmseStep` in the channel power gain `hNormSq ≥ 0`. -/
theorem fadingMmseStep_antitoneOn_hNormSq {σeSq ρ c : ℝ}
    (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hc : 0 < c) :
    AntitoneOn (fadingMmseStep σeSq ρ c) (Ici 0) := by
  intro h₁ hh₁ h₂ _ hle
  have hden₁ : 0 < σeSq / c + ρ * h₁ :=
    add_pos_of_pos_of_nonneg (div_pos hσe hc) (mul_nonneg hρ hh₁)
  exact div_le_div_of_nonneg_left hσe.le hden₁ (by linarith [mul_le_mul_of_nonneg_left hle hρ])

/-- Exact threshold inversion for `fadingMmseStep`:
`fadingMmseStep σeSq ρ c hNormSq ≤ x ↔ (σeSq / ρ) * (1 / x - 1 / c) ≤ hNormSq`. -/
theorem fadingMmseStep_le_iff {σeSq ρ c hNormSq x : ℝ}
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hc : 0 < c) (hh : 0 ≤ hNormSq) (hx : 0 < x) :
    fadingMmseStep σeSq ρ c hNormSq ≤ x ↔ (σeSq / ρ) * (1 / x - 1 / c) ≤ hNormSq := by
  have hden : 0 < σeSq / c + ρ * hNormSq :=
    add_pos_of_pos_of_nonneg (div_pos hσe hc) (mul_nonneg hρ.le hh)
  rw [fadingMmseStep_def, div_le_iff₀ hden, ← div_le_iff₀' hx, div_mul_eq_mul_div, div_le_iff₀' hρ]
  constructor <;> intro h <;> linarith [show σeSq * (1 / x - 1 / c) = σeSq / x - σeSq / c by ring]

/-- Strict threshold inversion for `fadingMmseStep`:
`fadingMmseStep σeSq ρ c hNormSq < x ↔ (σeSq / ρ) * (1 / x - 1 / c) < hNormSq`. -/
theorem fadingMmseStep_lt_iff {σeSq ρ c hNormSq x : ℝ}
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hc : 0 < c) (hh : 0 ≤ hNormSq) (hx : 0 < x) :
    fadingMmseStep σeSq ρ c hNormSq < x ↔ (σeSq / ρ) * (1 / x - 1 / c) < hNormSq := by
  have hden : 0 < σeSq / c + ρ * hNormSq :=
    add_pos_of_pos_of_nonneg (div_pos hσe hc) (mul_nonneg hρ.le hh)
  rw [fadingMmseStep_def, div_lt_iff₀ hden, ← div_lt_iff₀' hx, div_mul_eq_mul_div, div_lt_iff₀' hρ]
  constructor <;> intro h <;> linarith [show σeSq * (1 / x - 1 / c) = σeSq / x - σeSq / c by ring]

/-- Parametric CDF $F(c, x)$ of the conditional Rayleigh-fading Kalman MMSE step. -/
def fadingCdfBound (lam σeSq ρ c x : ℝ) : ℝ :=
  if x < c then Real.exp (-(lam * σeSq / ρ) * (1 / x - 1 / c)) else 1
/-- Unfolding lemma for `fadingCdfBound`. -/
theorem fadingCdfBound_def (lam σeSq ρ c x : ℝ) :
    fadingCdfBound lam σeSq ρ c x =
      if x < c then Real.exp (-(lam * σeSq / ρ) * (1 / x - 1 / c)) else 1 := by rfl
/-- Evaluation of `fadingCdfBound` for `x < c`. -/
@[simp, grind =]
theorem fadingCdfBound_of_lt (lam σeSq ρ : ℝ) {c x : ℝ} (h : x < c) :
    fadingCdfBound lam σeSq ρ c x = Real.exp (-(lam * σeSq / ρ) * (1 / x - 1 / c)) := by
  rw [fadingCdfBound_def]; exact ite_eq_left_iff.mpr fun h' ↦ (h' h).elim
/-- Evaluation of `fadingCdfBound` for `c ≤ x`. -/
@[simp, grind =]
theorem fadingCdfBound_of_ge (lam σeSq ρ : ℝ) {c x : ℝ} (h : c ≤ x) :
    fadingCdfBound lam σeSq ρ c x = 1 := by
  rw [fadingCdfBound_def]; exact ite_eq_right_iff.mpr fun h' ↦ (not_lt.2 h h').elim

/-- Unified exponential representation of `fadingCdfBound` on `c > 0`, `x > 0`. -/
theorem fadingCdfBound_eq_exp_max (lam σeSq ρ : ℝ) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    fadingCdfBound lam σeSq ρ c x =
      Real.exp (-(lam * σeSq / ρ) * max (1 / x - 1 / c) 0) := by
  by_cases hxc : x < c
  · rw [fadingCdfBound_of_lt _ _ _ hxc,
      max_eq_left (sub_pos.2 (one_div_lt_one_div_of_lt hx hxc)).le]
  · have hcx : c ≤ x := not_lt.1 hxc
    rw [fadingCdfBound_of_ge _ _ _ hcx,
      max_eq_right (sub_nonpos.2 (one_div_le_one_div_of_le hc hcx)), mul_zero, Real.exp_zero]

/-- Positivity of `fadingCdfBound`. -/
theorem fadingCdfBound_pos (lam σeSq ρ c x : ℝ) : 0 < fadingCdfBound lam σeSq ρ c x := by
  rw [fadingCdfBound_def]; split_ifs; exacts [Real.exp_pos _, zero_lt_one]

/-- Upper bound `fadingCdfBound lam σeSq ρ c x ≤ 1` for nonnegative parameters and `c, x > 0`. -/
theorem fadingCdfBound_le_one {lam σeSq ρ c x : ℝ}
    (hlam : 0 ≤ lam) (hσe : 0 ≤ σeSq) (hρ : 0 ≤ ρ) (hc : 0 < c) (hx : 0 < x) :
    fadingCdfBound lam σeSq ρ c x ≤ 1 := by
  rw [fadingCdfBound_eq_exp_max lam σeSq ρ hc hx, Real.exp_le_one_iff]
  nlinarith [div_nonneg (mul_nonneg hlam hσe) hρ, le_max_right (1 / x - 1 / c) 0]

/-- Strict upper bound `fadingCdfBound lam σeSq ρ c x < 1` for `0 < x < c`. -/
theorem fadingCdfBound_lt_one_of_lt {lam σeSq ρ c x : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hx : 0 < x) (hxc : x < c) :
    fadingCdfBound lam σeSq ρ c x < 1 := by
  rw [fadingCdfBound_of_lt _ _ _ hxc, Real.exp_lt_one_iff]
  nlinarith [div_pos (mul_pos hlam hσe) hρ, sub_pos.2 (one_div_lt_one_div_of_lt hx hxc)]

/-- `fadingCdfBound lam σeSq ρ c` is monotone in `x` on `(0, ∞)`. -/
theorem fadingCdfBound_mono_x {lam σeSq ρ c : ℝ}
    (hlam : 0 ≤ lam) (hσe : 0 ≤ σeSq) (hρ : 0 ≤ ρ) (hc : 0 < c) :
    MonotoneOn (fadingCdfBound lam σeSq ρ c) (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hle
  rw [fadingCdfBound_eq_exp_max _ _ _ hc hx₁, fadingCdfBound_eq_exp_max _ _ _ hc hx₂]
  apply Real.exp_le_exp.2
  have hmax : max (1 / x₂ - 1 / c) 0 ≤ max (1 / x₁ - 1 / c) 0 :=
    max_le_max_right 0 (sub_le_sub_right (one_div_le_one_div_of_le hx₁ hle) _)
  nlinarith [div_nonneg (mul_nonneg hlam hσe) hρ]

/-- `c ↦ fadingCdfBound lam σeSq ρ c x` is antitone on `(0, ∞)` for `x > 0`. -/
theorem fadingCdfBound_antitoneOn_c {lam σeSq ρ x : ℝ}
    (hlam : 0 ≤ lam) (hσe : 0 ≤ σeSq) (hρ : 0 ≤ ρ) (hx : 0 < x) :
    AntitoneOn (fun c ↦ fadingCdfBound lam σeSq ρ c x) (Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hle
  dsimp only; rw [fadingCdfBound_eq_exp_max _ _ _ hc₁ hx, fadingCdfBound_eq_exp_max _ _ _ hc₂ hx]
  apply Real.exp_le_exp.2
  have hmax : max (1 / x - 1 / c₁) 0 ≤ max (1 / x - 1 / c₂) 0 :=
    max_le_max_right 0 (sub_le_sub_left (one_div_le_one_div_of_le hc₁ hle) _)
  nlinarith [div_nonneg (mul_nonneg hlam hσe) hρ]

/-- Strict antitonicity comparison `F(c₂, x) < F(c₁, x)` for `0 < c₁ < c₂` and `x ∈ (0, c₂)`. -/
theorem fadingCdfBound_gt_of_lt {lam σeSq ρ c₁ c₂ x : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ)
    (hx : 0 < x) (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hxc₂ : x < c₂) :
    fadingCdfBound lam σeSq ρ c₂ x < fadingCdfBound lam σeSq ρ c₁ x := by
  by_cases hxc₁ : x < c₁
  · rw [fadingCdfBound_of_lt _ _ _ hxc₂, fadingCdfBound_of_lt _ _ _ hxc₁, Real.exp_lt_exp]
    nlinarith [div_pos (mul_pos hlam hσe) hρ, one_div_lt_one_div_of_lt hc₁ hc]
  · rw [fadingCdfBound_of_ge _ _ _ (not_lt.1 hxc₁)]
    exact fadingCdfBound_lt_one_of_lt hlam hσe hρ hx hxc₂

/-- `c ↦ fadingCdfBound lam σeSq ρ c x` is strictly antitone on `(x, ∞)` for `x > 0`. -/
theorem fadingCdfBound_strictAntiOn_c {lam σeSq ρ x : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hx : 0 < x) :
    StrictAntiOn (fun c ↦ fadingCdfBound lam σeSq ρ c x) (Ioi x) :=
  fun _ hc₁ _ hc₂ hlt ↦ fadingCdfBound_gt_of_lt hlam hσe hρ hx (hx.trans hc₁) hlt hc₂

/-- Continuity of `c ↦ fadingCdfBound lam σeSq ρ c x` on `(0, ∞)` for `x > 0`. -/
theorem continuousOn_fadingCdfBound_c (lam σeSq ρ : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun c ↦ fadingCdfBound lam σeSq ρ c x) (Ioi 0) := by
  refine ContinuousOn.congr ?_ fun c hc ↦ fadingCdfBound_eq_exp_max lam σeSq ρ hc hx
  refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
  exact ContinuousOn.sup (continuousOn_const.sub
    (continuousOn_const.div continuousOn_id fun c hc ↦ ne_of_gt hc)) continuousOn_const

/-! ### Section 2: Exponential Channel Gain Law and Conditional CDF Derivation -/

/-- Tail probability of an exponentially distributed channel power gain `H ~ Exp(lam)`:
`μ.real {ω | t ≤ H ω} = Real.exp (-lam * t)` for all `t ≥ 0`. -/
theorem measureReal_ge_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H : Ω → ℝ} {lam t : ℝ}
    (hH : HasLaw H (expMeasure lam) μ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ H ω} = Real.exp (-lam * t) := by
  have hlam : 0 < lam := TauCeti.Probability.pos_of_hasLaw_expMeasure hH
  have hpre : {ω | t ≤ H ω} = H ⁻¹' Ici t := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hH.aemeasurable measurableSet_Ici, hH.map_eq]
  have hae : (Ici t : Set ℝ) =ᵐ[expMeasure lam] Ioi t := by
    change ∀ᵐ x ∂expMeasure lam, (x ∈ Ici t) ↔ (x ∈ Ioi t)
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (μ := expMeasure lam) t)
    simp only [mem_ofPred_eq, mem_Ici, mem_Ioi] at hx
    simp only [mem_singleton_iff]
    by_contra hne
    exact hx ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hne), le_of_lt⟩
  rw [measureReal_congr hae, TauCeti.Probability.measureReal_Ioi_expMeasure hlam t,
    ite_eq_left_iff.mpr fun h ↦ (h ht).elim, neg_mul]

/-- Pointwise threshold set equality for the conditional fading MMSE step. -/
theorem setOf_fadingMmseStep_le_eq {Ω : Type*} {H : Ω → ℝ} {σeSq ρ c x : ℝ}
    (hH : ∀ ω, 0 ≤ H ω) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hc : 0 < c) (hx : 0 < x) :
    {ω | fadingMmseStep σeSq ρ c (H ω) ≤ x} = {ω | (σeSq / ρ) * (1 / x - 1 / c) ≤ H ω} :=
  Set.ext fun ω ↦ fadingMmseStep_le_iff hσe hρ hc (hH ω) hx

/-- Almost-everywhere threshold set equality under `HasLaw H (expMeasure lam) μ`. -/
theorem setOf_fadingMmseStep_le_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → ℝ} {lam σeSq ρ c x : ℝ}
    (hH : HasLaw H (expMeasure lam) μ)
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hc : 0 < c) (hx : 0 < x) :
    ({ω | fadingMmseStep σeSq ρ c (H ω) ≤ x} : Set Ω) =ᵐ[μ]
      {ω | (σeSq / ρ) * (1 / x - 1 / c) ≤ H ω} := by
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hH] with ω hω
  exact fadingMmseStep_le_iff hσe hρ hc hω.le hx

/-- Exact CDF of the conditional Rayleigh-fading MMSE step under `HasLaw H (expMeasure lam) μ`. -/
theorem measureReal_fadingMmseStep_le_eq_fadingCdfBound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H : Ω → ℝ} {lam σeSq ρ c x : ℝ}
    (hH : HasLaw H (expMeasure lam) μ)
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hc : 0 < c) (hx : 0 < x) :
    μ.real {ω | fadingMmseStep σeSq ρ c (H ω) ≤ x} = fadingCdfBound lam σeSq ρ c x := by
  rw [measureReal_congr (setOf_fadingMmseStep_le_ae_eq hH hσe hρ hc hx)]
  by_cases hxc : x < c
  · rw [fadingCdfBound_of_lt _ _ _ hxc]
    have ht : 0 ≤ (σeSq / ρ) * (1 / x - 1 / c) :=
      mul_nonneg (div_nonneg hσe.le hρ.le) (sub_nonneg.2 (one_div_le_one_div_of_le hx hxc.le))
    rw [measureReal_ge_of_hasLaw_expMeasure hH ht]; congr 1; ring
  · have hcx : c ≤ x := not_lt.1 hxc
    rw [fadingCdfBound_of_ge _ _ _ hcx]
    have ht : (σeSq / ρ) * (1 / x - 1 / c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hσe.le hρ.le)
        (sub_nonpos.2 (one_div_le_one_div_of_le hc hcx))
    have hae : ({ω | (σeSq / ρ) * (1 / x - 1 / c) ≤ H ω} : Set Ω) =ᵐ[μ] univ := by
      filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hH] with ω hω
      exact iff_true_intro (ht.trans hω.le)
    rw [measureReal_congr hae, probReal_univ]

/-! ### Section 3: Sequential Fading Kalman MMSE Process -/

/-- Sequential updated Kalman MMSE process $M(n|n)$ driven by channel gains `H : ℕ → Ω → ℝ`. -/
def fadingMmseSeq {Ω : Type*} (a σ0Sq σuSq σeSq ρ : ℝ) (H : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun ω ↦ fadingMmseStep σeSq ρ (a ^ 2 * σ0Sq + σuSq) (H 0 ω)
  | n + 1 => fun ω ↦
      fadingMmseStep σeSq ρ
        (a ^ 2 * fadingMmseSeq a σ0Sq σuSq σeSq ρ H n ω + σuSq) (H (n + 1) ω)
/-- Initial step `n = 0` of `fadingMmseSeq`. -/
@[simp, grind =]
theorem fadingMmseSeq_zero {Ω : Type*} (a σ0Sq σuSq σeSq ρ : ℝ) (H : ℕ → Ω → ℝ) (ω : Ω) :
    fadingMmseSeq a σ0Sq σuSq σeSq ρ H 0 ω =
      fadingMmseStep σeSq ρ (a ^ 2 * σ0Sq + σuSq) (H 0 ω) := by rfl
/-- Recursive step `n + 1` of `fadingMmseSeq`. -/
@[simp, grind =]
theorem fadingMmseSeq_succ {Ω : Type*} (a σ0Sq σuSq σeSq ρ : ℝ) (H : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    fadingMmseSeq a σ0Sq σuSq σeSq ρ H (n + 1) ω =
      fadingMmseStep σeSq ρ
        (a ^ 2 * fadingMmseSeq a σ0Sq σuSq σeSq ρ H n ω + σuSq) (H (n + 1) ω) := by rfl

/-- Sequential prediction Kalman MMSE process $M(n|n-1)$ driven by channel gains `H`. -/
def fadingPredMmseSeq {Ω : Type*} (a σ0Sq σuSq σeSq ρ : ℝ) (H : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ a ^ 2 * σ0Sq + σuSq
  | n + 1 => fun ω ↦ a ^ 2 * fadingMmseSeq a σ0Sq σuSq σeSq ρ H n ω + σuSq
/-- Initial step `n = 0` of `fadingPredMmseSeq`. -/
@[simp, grind =]
theorem fadingPredMmseSeq_zero {Ω : Type*} (a σ0Sq σuSq σeSq ρ : ℝ) (H : ℕ → Ω → ℝ) (ω : Ω) :
    fadingPredMmseSeq a σ0Sq σuSq σeSq ρ H 0 ω = a ^ 2 * σ0Sq + σuSq := by rfl
/-- Recursive step `n + 1` of `fadingPredMmseSeq`. -/
@[simp, grind =]
theorem fadingPredMmseSeq_succ {Ω : Type*} (a σ0Sq σuSq σeSq ρ : ℝ) (H : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    fadingPredMmseSeq a σ0Sq σuSq σeSq ρ H (n + 1) ω =
      a ^ 2 * fadingMmseSeq a σ0Sq σuSq σeSq ρ H n ω + σuSq := by rfl

/-- One-step relation `M(n|n) = fadingMmseStep σeSq ρ M(n|n-1) (H n)`. -/
theorem fadingMmseSeq_eq_step {Ω : Type*} (a σ0Sq σuSq σeSq ρ : ℝ) (H : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    fadingMmseSeq a σ0Sq σuSq σeSq ρ H n ω =
      fadingMmseStep σeSq ρ (fadingPredMmseSeq a σ0Sq σuSq σeSq ρ H n ω) (H n ω) := by
  cases n <;> rfl

/-- If `mPrev ∈ [0, σuSq / (1 - a ^ 2)]` with `|a| < 1`, then `a ^ 2 * mPrev + σuSq` lies in
`[σuSq, σuSq / (1 - a ^ 2)]`. -/
theorem predMmse_bounds_of_nonneg_le {a σuSq mPrev : ℝ}
    (ha1 : |a| < 1) (h0 : 0 ≤ mPrev) (h1 : mPrev ≤ σuSq / (1 - a ^ 2)) :
    σuSq ≤ a ^ 2 * mPrev + σuSq ∧ a ^ 2 * mPrev + σuSq ≤ σuSq / (1 - a ^ 2) := by
  have hden : 0 < 1 - a ^ 2 := sub_pos.2 (by rw [← sq_abs]; nlinarith [abs_nonneg a])
  refine ⟨by nlinarith [sq_nonneg a], ?_⟩
  have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
  have hident : a ^ 2 * (σuSq / (1 - a ^ 2)) + σuSq = σuSq / (1 - a ^ 2) := by
    field_simp [hden.ne']; ring
  linarith

/-- Invariance of `[0, σuSq / (1 - a ^ 2)]` under one prediction-and-update cycle. -/
theorem fadingMmseStep_pred_mem_Icc {σeSq ρ a σuSq mPrev hNormSq : ℝ}
    (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hσu : 0 < σuSq) (ha1 : |a| < 1)
    (hh : 0 ≤ hNormSq) (h0 : 0 ≤ mPrev) (h1 : mPrev ≤ σuSq / (1 - a ^ 2)) :
    0 ≤ fadingMmseStep σeSq ρ (a ^ 2 * mPrev + σuSq) hNormSq ∧
      fadingMmseStep σeSq ρ (a ^ 2 * mPrev + σuSq) hNormSq ≤ σuSq / (1 - a ^ 2) := by
  have hpred := predMmse_bounds_of_nonneg_le ha1 h0 h1
  have hc : 0 < a ^ 2 * mPrev + σuSq := hσu.trans_le hpred.1
  exact ⟨(fadingMmseStep_pos hσe hρ hc hh).le,
    (fadingMmseStep_le_left hσe hρ hc hh).trans hpred.2⟩

/-- Pointwise state-variance upper bound (Appendix A, $M(n|n-1) \le \mathrm{Var}(x(n))$):
for `0 ≤ σ0Sq`, `0 < σuSq`, `0 < σeSq`, `0 ≤ ρ`, `|a| < 1`, and `∀ k, 0 ≤ H k ω`,
`fadingPredMmseSeq ... n ω ≤ a^(2n+2) * σ0Sq + (σuSq / (1 - a^2)) * (1 - a^(2n+2))`. -/
theorem fadingPredMmseSeq_le_stateVar {Ω : Type*} {a σ0Sq σuSq σeSq ρ : ℝ}
    {H : ℕ → Ω → ℝ} {ω : Ω}
    (hσ0 : 0 ≤ σ0Sq) (hσu : 0 < σuSq) (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (ha1 : |a| < 1)
    (hH : ∀ k, 0 ≤ H k ω) (n : ℕ) :
    fadingPredMmseSeq a σ0Sq σuSq σeSq ρ H n ω ≤
      a ^ (2 * n + 2) * σ0Sq + (σuSq / (1 - a ^ 2)) * (1 - a ^ (2 * n + 2)) := by
  have hden : 1 - a ^ 2 ≠ 0 := (sub_pos.2 (by rw [← sq_abs]; nlinarith [abs_nonneg a])).ne'
  have hpos : ∀ m, 0 < fadingPredMmseSeq a σ0Sq σuSq σeSq ρ H m ω := by
    intro m; induction m with
    | zero => rw [fadingPredMmseSeq_zero]; nlinarith [sq_nonneg a]
    | succ m ih =>
      rw [fadingPredMmseSeq_succ, fadingMmseSeq_eq_step]
      nlinarith [sq_nonneg a, (fadingMmseStep_pos hσe hρ ih (hH m)).le]
  have hmain : ∀ m, fadingPredMmseSeq a σ0Sq σuSq σeSq ρ H m ω ≤
      stateSecondMoment a 0 σ0Sq σuSq m := by
    intro m; induction m with
    | zero => rw [fadingPredMmseSeq_zero, stateSecondMoment_zero 0 σ0Sq σuSq hden]; norm_num
    | succ m ih =>
      rw [fadingPredMmseSeq_succ, fadingMmseSeq_eq_step,
        stateSecondMoment_succ 0 σ0Sq σuSq m hden]
      nlinarith [sq_nonneg a, (fadingMmseStep_le_left hσe hρ (hpos m) (hH m)).trans ih]
  simpa only [stateSecondMoment_def, stationaryStateVar_def, zero_pow two_ne_zero, zero_add] using
    hmain n

/-- Almost-sure invariance of `fadingMmseSeq` in `[0, σuSq / (1 - a ^ 2)]` and of
`fadingPredMmseSeq` in `[σuSq, σuSq / (1 - a ^ 2)]` when `0 ≤ σ0Sq ≤ σuSq / (1 - a ^ 2)`. -/
theorem fadingMmseSeq_mem_Icc_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a σ0Sq σuSq σeSq ρ : ℝ} {H : ℕ → Ω → ℝ}
    (hσ0 : 0 ≤ σ0Sq) (hσ0_le : σ0Sq ≤ σuSq / (1 - a ^ 2))
    (hσu : 0 < σuSq) (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (ha1 : |a| < 1)
    (hH : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ H k ω) (n : ℕ) :
    (∀ᵐ ω ∂μ, 0 ≤ fadingMmseSeq a σ0Sq σuSq σeSq ρ H n ω ∧
        fadingMmseSeq a σ0Sq σuSq σeSq ρ H n ω ≤ σuSq / (1 - a ^ 2)) ∧
      (∀ᵐ ω ∂μ, σuSq ≤ fadingPredMmseSeq a σ0Sq σuSq σeSq ρ H n ω ∧
        fadingPredMmseSeq a σ0Sq σuSq σeSq ρ H n ω ≤ σuSq / (1 - a ^ 2)) := by
  induction n with
  | zero =>
    refine ⟨?_, ae_of_all μ fun _ ↦ predMmse_bounds_of_nonneg_le ha1 hσ0 hσ0_le⟩
    filter_upwards [hH 0] with ω hω
    exact fadingMmseStep_pred_mem_Icc hσe hρ hσu ha1 hω hσ0 hσ0_le
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [ih.1, hH (n + 1)] with ω hω hH'
      exact fadingMmseStep_pred_mem_Icc hσe hρ hσu ha1 hH' hω.1 hω.2
    · filter_upwards [ih.1] with ω hω
      exact predMmse_bounds_of_nonneg_le ha1 hω.1 hω.2

private lemma aemeasurable_fadingMmseStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (σeSq ρ : ℝ) {Mpred H : Ω → ℝ} (hM : AEMeasurable Mpred μ) (hH : AEMeasurable H μ) :
    AEMeasurable (fun ω ↦ fadingMmseStep σeSq ρ (Mpred ω) (H ω)) μ := by
  simp_rw [fadingMmseStep_def]
  exact aemeasurable_const.div ((aemeasurable_const.div hM).add (aemeasurable_const.mul hH))

/-- `fadingMmseSeq` and `fadingPredMmseSeq` are `AEMeasurable` whenever every `H k` is. -/
theorem aemeasurable_fadingMmseSeq_and_pred {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a σ0Sq σuSq σeSq ρ : ℝ) {H : ℕ → Ω → ℝ} (hH : ∀ k, AEMeasurable (H k) μ) (n : ℕ) :
    AEMeasurable (fadingMmseSeq a σ0Sq σuSq σeSq ρ H n) μ ∧
      AEMeasurable (fadingPredMmseSeq a σ0Sq σuSq σeSq ρ H n) μ := by
  induction n with
  | zero =>
    exact ⟨aemeasurable_fadingMmseStep σeSq ρ aemeasurable_const (hH 0), aemeasurable_const⟩
  | succ n ih =>
    have hpred : AEMeasurable (fadingPredMmseSeq a σ0Sq σuSq σeSq ρ H (n + 1)) μ :=
      (aemeasurable_const.mul ih.1).add aemeasurable_const
    exact ⟨aemeasurable_fadingMmseStep σeSq ρ hpred (hH (n + 1)), hpred⟩

/-! ### Section 4: CDF Bound Ordering Counterexamples, Repaired Bounds, and Small-`a` Limit -/

private lemma le_div_one_sub_sq {σuSq a : ℝ} (hσu : 0 < σuSq) (ha1 : |a| < 1) :
    σuSq ≤ σuSq / (1 - a ^ 2) :=
  (le_div_iff₀ (sub_pos.2 (by rw [← sq_abs]; nlinarith [abs_nonneg a]))).2
    (by nlinarith [sq_nonneg a])

private lemma mul_one_add_sq_le_div_one_sub_sq {σuSq a : ℝ} (hσu : 0 < σuSq) (ha1 : |a| < 1) :
    σuSq * (1 + a ^ 2) ≤ σuSq / (1 - a ^ 2) :=
  (le_div_iff₀ (sub_pos.2 (by rw [← sq_abs]; nlinarith [abs_nonneg a]))).2
    (by nlinarith [sq_nonneg (a ^ 2)])

/-- For every non-zero `a` with `|a| < 1`, `1 + a ^ 2 < 1 / (1 - a ^ 2)`. -/
theorem one_add_sq_lt_inv_one_sub_sq {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| < 1) :
    1 + a ^ 2 < 1 / (1 - a ^ 2) := by
  rw [lt_div_iff₀ (sub_pos.2 (by rw [← sq_abs]; nlinarith [abs_nonneg a]))]
  nlinarith [sq_pos_of_pos (sq_pos_of_ne_zero ha0)]

/-- For `σuSq > 0`, `a ≠ 0`, and `|a| < 1`, `σuSq * (1 + a ^ 2) < σuSq / (1 - a ^ 2)`. -/
theorem mul_one_add_sq_lt_div_one_sub_sq {σuSq a : ℝ}
    (hσu : 0 < σuSq) (ha0 : a ≠ 0) (ha1 : |a| < 1) :
    σuSq * (1 + a ^ 2) < σuSq / (1 - a ^ 2) := by
  simpa only [mul_one_div] using mul_lt_mul_of_pos_left (one_add_sq_lt_inv_one_sub_sq ha0 ha1) hσu

/-- Strict reversal of the printed Theorem 1 CDF endpoints: for `a ∈ (-1, 1) \ {0}` and
`x ∈ (0, σuSq / (1 - a ^ 2))`, `F(σuSq / (1 - a ^ 2), x) < F(σuSq * (1 + a ^ 2), x)`. -/
theorem fadingCdfBound_one_add_sq_gt_div_one_sub_sq {lam σeSq ρ σuSq a x : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hσu : 0 < σuSq)
    (ha0 : a ≠ 0) (ha1 : |a| < 1) (hx0 : 0 < x) (hx : x < σuSq / (1 - a ^ 2)) :
    fadingCdfBound lam σeSq ρ (σuSq / (1 - a ^ 2)) x <
      fadingCdfBound lam σeSq ρ (σuSq * (1 + a ^ 2)) x :=
  fadingCdfBound_gt_of_lt hlam hσe hρ hx0 (by positivity)
    (mul_one_add_sq_lt_div_one_sub_sq hσu ha0 ha1) hx

/-- Concrete counterexample at the fading CDF plot parameters (`ρ = 0.9`, `σuSq = 0.002`,
`σeSq = 1.4`, `lam = 1`, `a = 0.9`, `x = 0.00362`). -/
theorem fadingCdfBound_fig4a_counterexample :
    fadingCdfBound 1 1.4 0.9 (0.002 / (1 - 0.9 ^ 2)) 0.00362 <
      fadingCdfBound 1 1.4 0.9 (0.002 * (1 + 0.9 ^ 2)) 0.00362 := by
  refine fadingCdfBound_one_add_sq_gt_div_one_sub_sq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [abs_of_pos (by norm_num)]; norm_num

/-- Whenever `mPrev < σuSq` and `a ≠ 0`, `a ^ 2 * mPrev + σuSq < σuSq * (1 + a ^ 2)`. -/
theorem predMmse_lt_one_add_sq_of_updMmse_lt {a σuSq mPrev : ℝ}
    (ha0 : a ≠ 0) (hm : mPrev < σuSq) : a ^ 2 * mPrev + σuSq < σuSq * (1 + a ^ 2) := by
  nlinarith [sq_pos_of_ne_zero ha0]

/-- Whenever `hNormSq > (σeSq / ρ) * (1 / σuSq - 1 / c)` with `a ≠ 0`, the next prediction variance
is strictly below `σuSq * (1 + a ^ 2)`. -/
theorem predMmse_lt_one_add_sq_of_channel_gain_gt {σeSq ρ c hNormSq σuSq a : ℝ}
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hc : 0 < c) (hh : 0 ≤ hNormSq) (hσu : 0 < σuSq)
    (ha0 : a ≠ 0) (hgt : (σeSq / ρ) * (1 / σuSq - 1 / c) < hNormSq) :
    a ^ 2 * fadingMmseStep σeSq ρ c hNormSq + σuSq < σuSq * (1 + a ^ 2) :=
  predMmse_lt_one_add_sq_of_updMmse_lt ha0 ((fadingMmseStep_lt_iff hσe hρ hc hh hσu).2 hgt)

/-- Sequential-process counterexample to the unconditional `c = σuSq * (1 + a ^ 2)` lower bound:
when `H 0 ω` exceeds the threshold, `fadingPredMmseSeq ... 1 ω < σuSq * (1 + a ^ 2)`. -/
theorem fadingPredMmseSeq_one_lt_one_add_sq_of_channel_gain_gt {Ω : Type*}
    {a σ0Sq σuSq σeSq ρ : ℝ} {H : ℕ → Ω → ℝ} {ω : Ω}
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hσ0 : 0 ≤ σ0Sq) (hσu : 0 < σuSq) (ha0 : a ≠ 0)
    (hH0 : 0 ≤ H 0 ω)
    (hgt : (σeSq / ρ) * (1 / σuSq - 1 / (a ^ 2 * σ0Sq + σuSq)) < H 0 ω) :
    fadingPredMmseSeq a σ0Sq σuSq σeSq ρ H 1 ω < σuSq * (1 + a ^ 2) := by
  rw [fadingPredMmseSeq_succ, fadingMmseSeq_zero]
  exact predMmse_lt_one_add_sq_of_channel_gain_gt hσe hρ (by nlinarith [sq_nonneg a])
    hH0 hσu ha0 hgt

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B : Set Ω}
    (h : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B) : μ.real A ≤ μ.real B := by
  have hsub : A ⊆ B ∪ {ω | ¬(ω ∈ A → ω ∈ B)} := fun ω hωA ↦ by
    by_cases hωB : ω ∈ B; exacts [Or.inl hωB, Or.inr fun himp ↦ hωB (himp hωA)]
  exact ENNReal.toReal_mono (measure_ne_top μ B)
    ((measure_mono hsub).trans ((measure_union_le B _).trans (by rw [ae_iff.1 h, add_zero])))

/-- Under `H 0 ~ Exp(lam)`, the event `fadingPredMmseSeq ... 1 ω < σuSq * (1 + a ^ 2)` has
strictly positive probability. -/
theorem measureReal_fadingPredMmseSeq_one_lt_one_add_sq_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a σ0Sq σuSq σeSq ρ lam : ℝ} {H : ℕ → Ω → ℝ}
    (hH0 : HasLaw (H 0) (expMeasure lam) μ)
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hσ0 : 0 ≤ σ0Sq) (hσu : 0 < σuSq) (ha0 : a ≠ 0) :
    0 < μ.real {ω | fadingPredMmseSeq a σ0Sq σuSq σeSq ρ H 1 ω < σuSq * (1 + a ^ 2)} := by
  let t : ℝ := (σeSq / ρ) * (1 / σuSq - 1 / (a ^ 2 * σ0Sq + σuSq)) + 1
  have ht0 : 0 ≤ t := by
    have h1 : 0 ≤ (σeSq / ρ) * (1 / σuSq - 1 / (a ^ 2 * σ0Sq + σuSq)) :=
      mul_nonneg (div_nonneg hσe.le hρ.le)
        (sub_nonneg.2 (one_div_le_one_div_of_le hσu (by nlinarith [sq_nonneg a])))
    linarith
  have hpos : 0 < μ.real {ω | t ≤ H 0 ω} := by
    rw [measureReal_ge_of_hasLaw_expMeasure hH0 ht0]; exact Real.exp_pos _
  refine hpos.trans_le (measureReal_mono_ae ?_)
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hH0] with ω hω hge
  exact fadingPredMmseSeq_one_lt_one_add_sq_of_channel_gain_gt hσe hρ hσ0 hσu ha0 hω.le
    (lt_of_lt_of_le (by dsimp [t]; linarith) hge)

/-- General repaired CDF bounds from almost-sure prediction variance bounds `cmin ≤ Mpred ≤ cmax`
under `HasLaw H (expMeasure lam) μ`. -/
theorem fadingMmse_cdf_bounds_of_pred_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H Mpred : Ω → ℝ}
    {lam σeSq ρ cmin cmax x : ℝ}
    (hH : HasLaw H (expMeasure lam) μ)
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hcmin : 0 < cmin) (hcc : cmin ≤ cmax)
    (hMpred : ∀ᵐ ω ∂μ, cmin ≤ Mpred ω ∧ Mpred ω ≤ cmax) (hx : 0 < x) :
    fadingCdfBound lam σeSq ρ cmax x ≤
      μ.real {ω | fadingMmseStep σeSq ρ (Mpred ω) (H ω) ≤ x} ∧
    μ.real {ω | fadingMmseStep σeSq ρ (Mpred ω) (H ω) ≤ x} ≤
      fadingCdfBound lam σeSq ρ cmin x := by
  have hcmax : 0 < cmax := hcmin.trans_le hcc
  rw [← measureReal_fadingMmseStep_le_eq_fadingCdfBound hH hσe hρ hcmax hx,
    ← measureReal_fadingMmseStep_le_eq_fadingCdfBound hH hσe hρ hcmin hx]
  constructor
  · apply measureReal_mono_ae
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hH, hMpred] with ω hω hM hle
    exact (fadingMmseStep_le_of_le_c hσe hρ.le (hcmin.trans_le hM.1) hM.2 hω.le).trans hle
  · apply measureReal_mono_ae
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hH, hMpred] with ω hω hM hle
    exact (fadingMmseStep_le_of_le_c hσe hρ.le hcmin hM.1 hω.le).trans hle

/-- Unconditional repaired CDF bounds when `Mprev ∈ [0, σuSq / (1 - a ^ 2)]` almost surely. -/
theorem fadingMmse_cdf_bounds_unconditional {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H Mprev : Ω → ℝ}
    {lam σeSq ρ a σuSq x : ℝ}
    (hH : HasLaw H (expMeasure lam) μ)
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hσu : 0 < σuSq) (ha1 : |a| < 1)
    (hMprev : ∀ᵐ ω ∂μ, 0 ≤ Mprev ω ∧ Mprev ω ≤ σuSq / (1 - a ^ 2)) (hx : 0 < x) :
    fadingCdfBound lam σeSq ρ (σuSq / (1 - a ^ 2)) x ≤
      μ.real {ω | fadingMmseStep σeSq ρ (a ^ 2 * Mprev ω + σuSq) (H ω) ≤ x} ∧
    μ.real {ω | fadingMmseStep σeSq ρ (a ^ 2 * Mprev ω + σuSq) (H ω) ≤ x} ≤
      fadingCdfBound lam σeSq ρ σuSq x :=
  fadingMmse_cdf_bounds_of_pred_bounds hH hσe hρ hσu (le_div_one_sub_sq hσu ha1)
    (hMprev.mono fun _ hω ↦ predMmse_bounds_of_nonneg_le ha1 hω.1 hω.2) hx

/-- Repaired two-step CDF bounds when `Mprev ∈ [σuSq, σuSq / (1 - a ^ 2)]` almost surely. -/
theorem fadingMmse_cdf_bounds_two_step {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H Mprev : Ω → ℝ}
    {lam σeSq ρ a σuSq x : ℝ}
    (hH : HasLaw H (expMeasure lam) μ)
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hσu : 0 < σuSq) (ha1 : |a| < 1)
    (hMprev : ∀ᵐ ω ∂μ, σuSq ≤ Mprev ω ∧ Mprev ω ≤ σuSq / (1 - a ^ 2)) (hx : 0 < x) :
    fadingCdfBound lam σeSq ρ (σuSq / (1 - a ^ 2)) x ≤
      μ.real {ω | fadingMmseStep σeSq ρ (a ^ 2 * Mprev ω + σuSq) (H ω) ≤ x} ∧
    μ.real {ω | fadingMmseStep σeSq ρ (a ^ 2 * Mprev ω + σuSq) (H ω) ≤ x} ≤
      fadingCdfBound lam σeSq ρ (σuSq * (1 + a ^ 2)) x :=
  fadingMmse_cdf_bounds_of_pred_bounds hH hσe hρ (by positivity)
    (mul_one_add_sq_le_div_one_sub_sq hσu ha1)
    (hMprev.mono fun _ hω ↦ ⟨by nlinarith [hω.1, sq_nonneg a],
      (predMmse_bounds_of_nonneg_le ha1 (hσu.le.trans hω.1) hω.2).2⟩) hx

/-- Repaired CDF bounds directly on the sequential fading MMSE process `fadingMmseSeq`. -/
theorem fadingMmseSeq_cdf_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H : ℕ → Ω → ℝ}
    {lam σeSq ρ a σ0Sq σuSq x : ℝ}
    (hH : ∀ k, HasLaw (H k) (expMeasure lam) μ)
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hσu : 0 < σuSq) (ha1 : |a| < 1)
    (hσ0 : 0 ≤ σ0Sq) (hσ0_le : σ0Sq ≤ σuSq / (1 - a ^ 2)) (n : ℕ) (hx : 0 < x) :
    fadingCdfBound lam σeSq ρ (σuSq / (1 - a ^ 2)) x ≤
      μ.real {ω | fadingMmseSeq a σ0Sq σuSq σeSq ρ H n ω ≤ x} ∧
    μ.real {ω | fadingMmseSeq a σ0Sq σuSq σeSq ρ H n ω ≤ x} ≤
      fadingCdfBound lam σeSq ρ σuSq x := by
  have hH_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ H k ω := fun k ↦
    (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hH k)).mono fun _ h ↦ h.le
  have hpred := (fadingMmseSeq_mem_Icc_ae hσ0 hσ0_le hσu hσe hρ.le ha1 hH_nn n).2
  simpa only [fadingMmseSeq_eq_step] using
    fadingMmse_cdf_bounds_of_pred_bounds (hH n) hσe hρ hσu (le_div_one_sub_sq hσu ha1) hpred hx

/-- Small-`a` limit: `F(σuSq * (1 + a ^ 2), x) → F(σuSq, x)` as `a → 0`. -/
theorem tendsto_fadingCdfBound_one_add_sq_zero (lam σeSq ρ : ℝ) {σuSq x : ℝ}
    (hσu : 0 < σuSq) (hx : 0 < x) :
    Tendsto (fun a : ℝ ↦ fadingCdfBound lam σeSq ρ (σuSq * (1 + a ^ 2)) x)
      (𝓝 0) (𝓝 (fadingCdfBound lam σeSq ρ σuSq x)) :=
  ((continuousOn_fadingCdfBound_c lam σeSq ρ hx).continuousAt (Ioi_mem_nhds hσu)).tendsto.comp
    (by simpa using (show ContinuousAt (fun a : ℝ ↦ σuSq * (1 + a ^ 2)) 0 by fun_prop).tendsto)

/-- Small-`a` limit: `F(σuSq / (1 - a ^ 2), x) → F(σuSq, x)` as `a → 0`. -/
theorem tendsto_fadingCdfBound_div_one_sub_sq_zero (lam σeSq ρ : ℝ) {σuSq x : ℝ}
    (hσu : 0 < σuSq) (hx : 0 < x) :
    Tendsto (fun a : ℝ ↦ fadingCdfBound lam σeSq ρ (σuSq / (1 - a ^ 2)) x)
      (𝓝 0) (𝓝 (fadingCdfBound lam σeSq ρ σuSq x)) := by
  have hcontA : ContinuousAt (fun a : ℝ ↦ σuSq / (1 - a ^ 2)) 0 :=
    continuousAt_const.div (by fun_prop) (by norm_num)
  exact ((continuousOn_fadingCdfBound_c lam σeSq ρ hx).continuousAt
    (Ioi_mem_nhds hσu)).tendsto.comp (by simpa using hcontA.tendsto)

/-! ### Section 5: Mean MMSE Closed Form via Upper Incomplete Gamma and Expectation Bounds -/

/-- Integral definition of the mean MMSE bound `Θ(c) = ∫ x in 0..c, (1 - F(c, x))`. -/
def fadingMeanBoundIntegral (lam σeSq ρ c : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..c, (1 - fadingCdfBound lam σeSq ρ c x)
/-- Unfolding lemma for `fadingMeanBoundIntegral`. -/
theorem fadingMeanBoundIntegral_def (lam σeSq ρ c : ℝ) :
    fadingMeanBoundIntegral lam σeSq ρ c =
      ∫ x in (0 : ℝ)..c, (1 - fadingCdfBound lam σeSq ρ c x) := by rfl

/-- Closed-form mean MMSE bound
$\Theta(c) = \frac{\lambda \sigma_e^2}{\rho} \exp(\frac{\lambda \sigma_e^2}{\rho c})
\Gamma(0, \frac{\lambda \sigma_e^2}{\rho c})$. -/
def fadingMeanBoundTheta (lam σeSq ρ c : ℝ) : ℝ :=
  (lam * σeSq / ρ) * Real.exp (lam * σeSq / (ρ * c)) *
    Real.upperIncompleteGamma 0 (lam * σeSq / (ρ * c))
/-- Unfolding lemma for `fadingMeanBoundTheta`. -/
theorem fadingMeanBoundTheta_def (lam σeSq ρ c : ℝ) :
    fadingMeanBoundTheta lam σeSq ρ c =
      (lam * σeSq / ρ) * Real.exp (lam * σeSq / (ρ * c)) *
        Real.upperIncompleteGamma 0 (lam * σeSq / (ρ * c)) := by rfl

private def fadingMeanAntideriv (k c x : ℝ) : ℝ :=
  x - Real.exp (k / c) * (x * Real.exp (-(k / x)) - k * Real.upperIncompleteGamma 0 (k / x))

private lemma hasDerivAt_fadingMeanAntideriv {k : ℝ} (hk : 0 < k) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fadingMeanAntideriv k c) (1 - Real.exp (k / c) * Real.exp (-(k / x))) x := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ k / u) (-(k / x ^ 2)) x := by
    convert (hasDerivAt_inv hx.ne').const_mul k using 1
    · ext u; exact div_eq_mul_inv k u
    · ring
  have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.exp (-(k / u)))
      (1 * Real.exp (-(k / x)) + x * (Real.exp (-(k / x)) * -(-(k / x ^ 2)))) x :=
    (hasDerivAt_id x).mul hdiv.neg.exp
  have hgam : HasDerivAt (fun u : ℝ ↦ Real.upperIncompleteGamma 0 (k / u))
      (-((k / x) ^ ((0 : ℝ) - 1) * Real.exp (-(k / x))) * -(k / x ^ 2)) x :=
    (Real.hasDerivAt_upperIncompleteGamma 0 (div_pos hk hx)).comp x hdiv
  refine ((hasDerivAt_id x).sub ((hmul.sub (hgam.const_mul k)).const_mul
    (Real.exp (k / c)))).congr_deriv ?_
  have hrpow : (k / x) ^ ((0 : ℝ) - 1) = x / k := by rw [zero_sub, Real.rpow_neg_one, inv_div]
  rw [hrpow]; field_simp [hx.ne', hk.ne']; ring

private lemma continuousOn_fadingMeanAntideriv {k : ℝ} (hk : 0 < k) (c : ℝ) :
    ContinuousOn (fadingMeanAntideriv k c) (Ici 0) := by
  intro x hx; change 0 ≤ x at hx
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    have h0 : fadingMeanAntideriv k c 0 = 0 := by
      simp [fadingMeanAntideriv, Real.upperIncompleteGamma_eq_zero_of_nonpos le_rfl le_rfl]
    change Tendsto (fadingMeanAntideriv k c) (𝓝[>] 0) (𝓝 (fadingMeanAntideriv k c 0))
    rw [h0]
    have hdiv_top : Tendsto (fun x : ℝ ↦ k / x) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using Tendsto.const_mul_atTop hk tendsto_inv_nhdsGT_zero
    have hx_zero : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hinner : Tendsto
        (fun x : ℝ ↦ x * Real.exp (-(k / x)) - k * Real.upperIncompleteGamma 0 (k / x))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (hx_zero.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv_top)).sub
        (((Real.tendsto_upperIncompleteGamma_atTop 0).comp hdiv_top).const_mul k)
    unfold fadingMeanAntideriv
    simpa using hx_zero.sub (hinner.const_mul (Real.exp (k / c)))
  · exact (hasDerivAt_fadingMeanAntideriv hk c hpos).continuousAt.continuousWithinAt

private lemma intervalIntegrable_one_sub_fadingCdfBound {lam σeSq ρ c : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hc : 0 < c) :
    IntervalIntegrable (fun x ↦ 1 - fadingCdfBound lam σeSq ρ c x) volume 0 c := by
  let ψ : ℝ → ℝ := fun x ↦ if 0 < x then 1 - fadingCdfBound lam σeSq ρ c x else 1
  have hanti_ψ : Antitone ψ := by
    intro x₁ x₂ hle; dsimp [ψ]; split_ifs with h2 h1 h1
    · exact sub_le_sub_left (fadingCdfBound_mono_x hlam.le hσe.le hρ.le hc h1 h2 hle) 1
    · linarith [fadingCdfBound_pos lam σeSq ρ c x₂]
    · exfalso; linarith
    · exact le_rfl
  have hint_ψ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).1
    (hanti_ψ.intervalIntegrable (μ := volume))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le]
  exact hint_ψ.congr_fun
    (fun x hx ↦ by dsimp [ψ]; exact ite_eq_left_iff.mpr fun h ↦ (h hx.1).elim) measurableSet_Ioc

/-- Exact identity between `fadingMeanBoundIntegral` and `fadingMeanBoundTheta`. -/
theorem fadingMeanBoundIntegral_eq_fadingMeanBoundTheta {lam σeSq ρ c : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hc : 0 < c) :
    fadingMeanBoundIntegral lam σeSq ρ c = fadingMeanBoundTheta lam σeSq ρ c := by
  let k : ℝ := lam * σeSq / ρ
  have hk : 0 < k := div_pos (mul_pos hlam hσe) hρ
  rw [fadingMeanBoundIntegral_def, fadingMeanBoundTheta_def]
  have hderiv : ∀ x ∈ Ioo 0 c, HasDerivAt (fadingMeanAntideriv k c)
      (1 - fadingCdfBound lam σeSq ρ c x) x := fun x ⟨hx0, hxc⟩ ↦ by
    refine (hasDerivAt_fadingMeanAntideriv hk c hx0).congr_deriv ?_
    rw [fadingCdfBound_of_lt _ _ _ hxc, ← Real.exp_add]; congr 2; dsimp [k]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.le
    ((continuousOn_fadingMeanAntideriv hk c).mono Icc_subset_Ici_self)
    hderiv (intervalIntegrable_one_sub_fadingCdfBound hlam hσe hρ hc)
  have h0 : fadingMeanAntideriv k c 0 = 0 := by
    simp [fadingMeanAntideriv, Real.upperIncompleteGamma_eq_zero_of_nonpos le_rfl le_rfl]
  have hc_val : fadingMeanAntideriv k c c =
      k * Real.exp (k / c) * Real.upperIncompleteGamma 0 (k / c) := by
    dsimp [fadingMeanAntideriv]
    have hexp : Real.exp (k / c) * (c * Real.exp (-(k / c))) = c := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hdiv : k / c = lam * σeSq / (ρ * c) := by dsimp [k]; rw [div_div]
  rw [hftc, hc_val, h0, sub_zero, hdiv]

/-- Positivity of `fadingMeanBoundTheta lam σeSq ρ c` for `lam, σeSq, ρ, c > 0`. -/
theorem fadingMeanBoundTheta_pos {lam σeSq ρ c : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hc : 0 < c) :
    0 < fadingMeanBoundTheta lam σeSq ρ c :=
  mul_pos (mul_pos (div_pos (mul_pos hlam hσe) hρ) (Real.exp_pos _))
    (Real.upperIncompleteGamma_pos_of_pos_right (div_pos (mul_pos hlam hσe) (mul_pos hρ hc)))

private lemma intervalIntegrable_one_sub_fadingCdfBound_tail {lam σeSq ρ c₁ c₂ : ℝ}
    (hle : c₁ ≤ c₂) :
    IntervalIntegrable (fun x ↦ 1 - fadingCdfBound lam σeSq ρ c₁ x) volume c₁ c₂ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  exact (integrableOn_zero (s := Ioc c₁ c₂)).congr_fun
    (fun x hx ↦ by rw [fadingCdfBound_of_ge _ _ _ hx.1.le, sub_self]) measurableSet_Ioc

private lemma integral_one_sub_fadingCdfBound_extend {lam σeSq ρ c₁ c₂ : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) :
    ∫ x in (0 : ℝ)..c₂, (1 - fadingCdfBound lam σeSq ρ c₁ x) =
      fadingMeanBoundIntegral lam σeSq ρ c₁ := by
  rw [fadingMeanBoundIntegral_def]
  have htail : ∫ x in c₁..c₂, (1 - fadingCdfBound lam σeSq ρ c₁ x) = 0 := by
    rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [fadingCdfBound_of_ge _ _ _ hx.1.le, sub_self]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_one_sub_fadingCdfBound hlam hσe hρ hc₁)
    (intervalIntegrable_one_sub_fadingCdfBound_tail hle)]

/-- Monotonicity of `fadingMeanBoundIntegral lam σeSq ρ c` in `c > 0`. -/
theorem fadingMeanBoundIntegral_mono {lam σeSq ρ c₁ c₂ : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) :
    fadingMeanBoundIntegral lam σeSq ρ c₁ ≤ fadingMeanBoundIntegral lam σeSq ρ c₂ := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hle
  rw [← integral_one_sub_fadingCdfBound_extend hlam hσe hρ hc₁ hle, fadingMeanBoundIntegral_def,
    intervalIntegral.integral_of_le hc₂.le, intervalIntegral.integral_of_le hc₂.le]
  refine setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc₂.le).1
      ((intervalIntegrable_one_sub_fadingCdfBound hlam hσe hρ hc₁).trans
        (intervalIntegrable_one_sub_fadingCdfBound_tail hle)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc₂.le).1
      (intervalIntegrable_one_sub_fadingCdfBound hlam hσe hρ hc₂))
    measurableSet_Ioc fun x hx ↦
      sub_le_sub_left (fadingCdfBound_antitoneOn_c hlam.le hσe.le hρ.le hx.1 hc₁ hc₂ hle) 1

/-- Monotonicity of `fadingMeanBoundTheta lam σeSq ρ c` in `c > 0`. -/
theorem fadingMeanBoundTheta_mono {lam σeSq ρ c₁ c₂ : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) :
    fadingMeanBoundTheta lam σeSq ρ c₁ ≤ fadingMeanBoundTheta lam σeSq ρ c₂ := by
  rw [← fadingMeanBoundIntegral_eq_fadingMeanBoundTheta hlam hσe hρ hc₁,
    ← fadingMeanBoundIntegral_eq_fadingMeanBoundTheta hlam hσe hρ (hc₁.trans_le hle)]
  exact fadingMeanBoundIntegral_mono hlam hσe hρ hc₁ hle

/-- Ordering `Θ(σuSq * (1 + a ^ 2)) ≤ Θ(σuSq / (1 - a ^ 2))` for `|a| < 1`. -/
theorem fadingMeanBoundTheta_one_add_sq_le_div_one_sub_sq {lam σeSq ρ σuSq a : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hσu : 0 < σuSq) (ha1 : |a| < 1) :
    fadingMeanBoundTheta lam σeSq ρ (σuSq * (1 + a ^ 2)) ≤
      fadingMeanBoundTheta lam σeSq ρ (σuSq / (1 - a ^ 2)) :=
  fadingMeanBoundTheta_mono hlam hσe hρ (by positivity) (mul_one_add_sq_le_div_one_sub_sq hσu ha1)

/-- Layer-cake identity for a nonnegative a.e.-bounded random variable on a probability space:
`∫ ω, f ω ∂μ = ∫ x in 0..cmax, (1 - μ.real {ω | f ω ≤ x})`. -/
theorem integral_eq_intervalIntegral_one_sub_measureReal_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {cmax : ℝ} (hcmax : 0 < cmax)
    (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf_le : ∀ᵐ ω ∂μ, f ω ≤ cmax) :
    ∫ ω, f ω ∂μ = ∫ x in (0 : ℝ)..cmax, (1 - μ.real {ω | f ω ≤ x}) := by
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable cmax ?_
    filter_upwards [hf_nn, hf_le] with ω h0 h1
    rw [Real.norm_of_nonneg h0]; exact h1
  rw [hf_int.integral_eq_integral_meas_lt hf_nn, intervalIntegral.integral_of_le hcmax.le]
  have htrunc : ∫ x in Ioi (0 : ℝ), μ.real {ω | x < f ω} =
      ∫ x in Ioc (0 : ℝ) cmax, μ.real {ω | x < f ω} := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi
      Ioc_subset_Ioi_self (Eventually.of_forall fun x hx ↦ ?_)
    have hxc : cmax < x := by
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at hx; exact hx.2 hx.1
    have hnull : μ {ω | cmax < f ω} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hf_le] with ω hω using not_lt.2 hω
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
    exact Or.inl (measure_mono_null (fun ω hω ↦ hxc.trans hω) hnull)
  rw [htrunc]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  have hcompl : {ω | x < f ω} = {ω | f ω ≤ x}ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  have hnullMeas : NullMeasurableSet {ω | f ω ≤ x} μ := hf_meas.nullMeasurable measurableSet_Iic
  rw [hcompl, measureReal_compl₀ hnullMeas, probReal_univ]

/-- Bochner expectation bounds `Θ(cmin) ≤ ∫ ω, M_n ω ∂μ ≤ Θ(cmax)` from almost-sure prediction
variance bounds `cmin ≤ Mpred ≤ cmax` under `HasLaw H (expMeasure lam) μ`. -/
theorem fadingMmse_mean_bounds_of_pred_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H Mpred : Ω → ℝ}
    {lam σeSq ρ cmin cmax : ℝ}
    (hH : HasLaw H (expMeasure lam) μ)
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hcmin : 0 < cmin) (hcc : cmin ≤ cmax)
    (hMpred_meas : AEMeasurable Mpred μ)
    (hMpred : ∀ᵐ ω ∂μ, cmin ≤ Mpred ω ∧ Mpred ω ≤ cmax) :
    fadingMeanBoundTheta lam σeSq ρ cmin ≤
      ∫ ω, fadingMmseStep σeSq ρ (Mpred ω) (H ω) ∂μ ∧
    ∫ ω, fadingMmseStep σeSq ρ (Mpred ω) (H ω) ∂μ ≤
      fadingMeanBoundTheta lam σeSq ρ cmax := by
  have hlam : 0 < lam := TauCeti.Probability.pos_of_hasLaw_expMeasure hH
  have hcmax : 0 < cmax := hcmin.trans_le hcc
  have hf_meas := aemeasurable_fadingMmseStep σeSq ρ hMpred_meas hH.aemeasurable
  have hf_nn : 0 ≤ᵐ[μ] fun ω ↦ fadingMmseStep σeSq ρ (Mpred ω) (H ω) := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hH, hMpred] with ω hω hM
    exact (fadingMmseStep_pos hσe hρ.le (hcmin.trans_le hM.1) hω.le).le
  have hf_le : ∀ᵐ ω ∂μ, fadingMmseStep σeSq ρ (Mpred ω) (H ω) ≤ cmax := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hH, hMpred] with ω hω hM
    exact (fadingMmseStep_le_left hσe hρ.le (hcmin.trans_le hM.1) hω.le).trans hM.2
  rw [integral_eq_intervalIntegral_one_sub_measureReal_le hcmax hf_meas hf_nn hf_le]
  have hanti_tail : Antitone
      (fun x : ℝ ↦ 1 - μ.real {ω | fadingMmseStep σeSq ρ (Mpred ω) (H ω) ≤ x}) :=
    fun _ _ hle ↦ sub_le_sub_left (measureReal_mono fun _ hω ↦ le_trans hω hle) 1
  have hint_tail := (intervalIntegrable_iff_integrableOn_Ioc_of_le hcmax.le).1
    (hanti_tail.intervalIntegrable (μ := volume))
  have hint_cmin := (intervalIntegrable_iff_integrableOn_Ioc_of_le hcmax.le).1
    ((intervalIntegrable_one_sub_fadingCdfBound hlam hσe hρ hcmin).trans
      (intervalIntegrable_one_sub_fadingCdfBound_tail hcc))
  have hint_cmax := (intervalIntegrable_iff_integrableOn_Ioc_of_le hcmax.le).1
    (intervalIntegrable_one_sub_fadingCdfBound hlam hσe hρ hcmax)
  rw [← fadingMeanBoundIntegral_eq_fadingMeanBoundTheta hlam hσe hρ hcmin,
    ← fadingMeanBoundIntegral_eq_fadingMeanBoundTheta hlam hσe hρ hcmax,
    ← integral_one_sub_fadingCdfBound_extend hlam hσe hρ hcmin hcc, fadingMeanBoundIntegral_def,
    intervalIntegral.integral_of_le hcmax.le, intervalIntegral.integral_of_le hcmax.le,
    intervalIntegral.integral_of_le hcmax.le]
  exact ⟨setIntegral_mono_on hint_cmin hint_tail measurableSet_Ioc fun x hx ↦
      sub_le_sub_left (fadingMmse_cdf_bounds_of_pred_bounds hH hσe hρ hcmin hcc hMpred hx.1).2 1,
    setIntegral_mono_on hint_tail hint_cmax measurableSet_Ioc fun x hx ↦
      sub_le_sub_left (fadingMmse_cdf_bounds_of_pred_bounds hH hσe hρ hcmin hcc hMpred hx.1).1 1⟩

/-- Unconditional Bochner expectation bounds
`Θ(σuSq) ≤ ∫ ω, M_n ω ∂μ ≤ Θ(σuSq / (1 - a ^ 2))`. -/
theorem fadingMmse_mean_bounds_unconditional {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H Mprev : Ω → ℝ}
    {lam σeSq ρ a σuSq : ℝ}
    (hH : HasLaw H (expMeasure lam) μ)
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hσu : 0 < σuSq) (ha1 : |a| < 1)
    (hMprev_meas : AEMeasurable Mprev μ)
    (hMprev : ∀ᵐ ω ∂μ, 0 ≤ Mprev ω ∧ Mprev ω ≤ σuSq / (1 - a ^ 2)) :
    fadingMeanBoundTheta lam σeSq ρ σuSq ≤
      ∫ ω, fadingMmseStep σeSq ρ (a ^ 2 * Mprev ω + σuSq) (H ω) ∂μ ∧
    ∫ ω, fadingMmseStep σeSq ρ (a ^ 2 * Mprev ω + σuSq) (H ω) ∂μ ≤
      fadingMeanBoundTheta lam σeSq ρ (σuSq / (1 - a ^ 2)) :=
  fadingMmse_mean_bounds_of_pred_bounds hH hσe hρ hσu (le_div_one_sub_sq hσu ha1)
    ((aemeasurable_const.mul hMprev_meas).add aemeasurable_const)
    (hMprev.mono fun _ hω ↦ predMmse_bounds_of_nonneg_le ha1 hω.1 hω.2)

/-- Two-step Bochner expectation bounds
`Θ(σuSq * (1 + a ^ 2)) ≤ ∫ ω, M_n ω ∂μ ≤ Θ(σuSq / (1 - a ^ 2))` when `Mprev ≥ σuSq` a.e. -/
theorem fadingMmse_mean_bounds_two_step {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H Mprev : Ω → ℝ}
    {lam σeSq ρ a σuSq : ℝ}
    (hH : HasLaw H (expMeasure lam) μ)
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hσu : 0 < σuSq) (ha1 : |a| < 1)
    (hMprev_meas : AEMeasurable Mprev μ)
    (hMprev : ∀ᵐ ω ∂μ, σuSq ≤ Mprev ω ∧ Mprev ω ≤ σuSq / (1 - a ^ 2)) :
    fadingMeanBoundTheta lam σeSq ρ (σuSq * (1 + a ^ 2)) ≤
      ∫ ω, fadingMmseStep σeSq ρ (a ^ 2 * Mprev ω + σuSq) (H ω) ∂μ ∧
    ∫ ω, fadingMmseStep σeSq ρ (a ^ 2 * Mprev ω + σuSq) (H ω) ∂μ ≤
      fadingMeanBoundTheta lam σeSq ρ (σuSq / (1 - a ^ 2)) :=
  fadingMmse_mean_bounds_of_pred_bounds hH hσe hρ (by positivity)
    (mul_one_add_sq_le_div_one_sub_sq hσu ha1)
    ((aemeasurable_const.mul hMprev_meas).add aemeasurable_const)
    (hMprev.mono fun _ hω ↦ ⟨by nlinarith [hω.1, sq_nonneg a],
      (predMmse_bounds_of_nonneg_le ha1 (hσu.le.trans hω.1) hω.2).2⟩)

/-- Bochner expectation bounds directly on the sequential fading MMSE process `fadingMmseSeq`. -/
theorem fadingMmseSeq_mean_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H : ℕ → Ω → ℝ}
    {lam σeSq ρ a σ0Sq σuSq : ℝ}
    (hH : ∀ k, HasLaw (H k) (expMeasure lam) μ)
    (hσe : 0 < σeSq) (hρ : 0 < ρ) (hσu : 0 < σuSq) (ha1 : |a| < 1)
    (hσ0 : 0 ≤ σ0Sq) (hσ0_le : σ0Sq ≤ σuSq / (1 - a ^ 2)) (n : ℕ) :
    fadingMeanBoundTheta lam σeSq ρ σuSq ≤
      ∫ ω, fadingMmseSeq a σ0Sq σuSq σeSq ρ H n ω ∂μ ∧
    ∫ ω, fadingMmseSeq a σ0Sq σuSq σeSq ρ H n ω ∂μ ≤
      fadingMeanBoundTheta lam σeSq ρ (σuSq / (1 - a ^ 2)) := by
  have hH_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ H k ω := fun k ↦
    (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hH k)).mono fun _ h ↦ h.le
  have hpred := (fadingMmseSeq_mem_Icc_ae hσ0 hσ0_le hσu hσe hρ.le ha1 hH_nn n).2
  have hpred_meas :=
    (aemeasurable_fadingMmseSeq_and_pred a σ0Sq σuSq σeSq ρ (fun k ↦ (hH k).aemeasurable) n).2
  simpa only [fadingMmseSeq_eq_step] using
    fadingMmse_mean_bounds_of_pred_bounds (hH n) hσe hρ hσu (le_div_one_sub_sq hσu ha1)
      hpred_meas hpred

/-- Continuity of `c ↦ fadingMeanBoundTheta lam σeSq ρ c` on `(0, ∞)`. -/
theorem continuousOn_fadingMeanBoundTheta_c {lam σeSq ρ : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ) :
    ContinuousOn (fadingMeanBoundTheta lam σeSq ρ) (Ioi 0) := by
  intro c hc; change 0 < c at hc
  have harg : ContinuousAt (fun u : ℝ ↦ lam * σeSq / (ρ * u)) c :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_pos hρ hc).ne'
  have hpos : 0 < lam * σeSq / (ρ * c) := div_pos (mul_pos hlam hσe) (mul_pos hρ hc)
  have hgam := ContinuousAt.comp (g := Real.upperIncompleteGamma 0)
    (f := fun u : ℝ ↦ lam * σeSq / (ρ * u))
    ((Real.continuousOn_upperIncompleteGamma_Ioi 0).continuousAt (Ioi_mem_nhds hpos)) harg
  have hexp := ContinuousAt.comp (g := Real.exp) (f := fun u : ℝ ↦ lam * σeSq / (ρ * u))
    Real.continuous_exp.continuousAt harg
  exact ((continuousAt_const.mul hexp).mul hgam).continuousWithinAt

/-- Small-`a` limit: `Θ(σuSq * (1 + a ^ 2)) → Θ(σuSq)` as `a → 0`. -/
theorem tendsto_fadingMeanBoundTheta_one_add_sq_zero {lam σeSq ρ σuSq : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hσu : 0 < σuSq) :
    Tendsto (fun a : ℝ ↦ fadingMeanBoundTheta lam σeSq ρ (σuSq * (1 + a ^ 2)))
      (𝓝 0) (𝓝 (fadingMeanBoundTheta lam σeSq ρ σuSq)) :=
  ((continuousOn_fadingMeanBoundTheta_c hlam hσe hρ).continuousAt (Ioi_mem_nhds hσu)).tendsto.comp
    (by simpa using (show ContinuousAt (fun a : ℝ ↦ σuSq * (1 + a ^ 2)) 0 by fun_prop).tendsto)

/-- Small-`a` limit: `Θ(σuSq / (1 - a ^ 2)) → Θ(σuSq)` as `a → 0`. -/
theorem tendsto_fadingMeanBoundTheta_div_one_sub_sq_zero {lam σeSq ρ σuSq : ℝ}
    (hlam : 0 < lam) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hσu : 0 < σuSq) :
    Tendsto (fun a : ℝ ↦ fadingMeanBoundTheta lam σeSq ρ (σuSq / (1 - a ^ 2)))
      (𝓝 0) (𝓝 (fadingMeanBoundTheta lam σeSq ρ σuSq)) := by
  have hcontA : ContinuousAt (fun a : ℝ ↦ σuSq / (1 - a ^ 2)) 0 :=
    continuousAt_const.div (by fun_prop) (by norm_num)
  exact ((continuousOn_fadingMeanBoundTheta_c hlam hσe hρ).continuousAt
    (Ioi_mem_nhds hσu)).tendsto.comp (by simpa using hcontA.tendsto)

/-! ### Section 6: Rayleigh Fading Average Harvested Energy -/

/-- Mean harvested energy $\mathcal{E}(n)$ at symbol time `n` under Rayleigh block fading. -/
def fadingHarvestedEnergy (ζ ρ lam a μ0 σ0Sq σuSq : ℝ) (n : ℕ) : ℝ :=
  (ζ * (1 - ρ) / lam) *
    (a ^ (2 * n + 2) * (μ0 ^ 2 + σ0Sq) + (σuSq / (1 - a ^ 2)) * (1 - a ^ (2 * n + 2)))
/-- Unfolding lemma for `fadingHarvestedEnergy`. -/
theorem fadingHarvestedEnergy_def (ζ ρ lam a μ0 σ0Sq σuSq : ℝ) (n : ℕ) :
    fadingHarvestedEnergy ζ ρ lam a μ0 σ0Sq σuSq n =
      (ζ * (1 - ρ) / lam) *
        (a ^ (2 * n + 2) * (μ0 ^ 2 + σ0Sq) + (σuSq / (1 - a ^ 2)) * (1 - a ^ (2 * n + 2))) := by
  rfl

/-- Asymptotic mean harvested energy $\mathcal{E}(\infty)$ as `n → ∞` under Rayleigh fading. -/
def fadingAsympHarvestedEnergy (ζ ρ lam a σuSq : ℝ) : ℝ :=
  (ζ * (1 - ρ) / lam) * (σuSq / (1 - a ^ 2))
/-- Unfolding lemma for `fadingAsympHarvestedEnergy`. -/
theorem fadingAsympHarvestedEnergy_def (ζ ρ lam a σuSq : ℝ) :
    fadingAsympHarvestedEnergy ζ ρ lam a σuSq =
      (ζ * (1 - ρ) / lam) * (σuSq / (1 - a ^ 2)) := by rfl

/-- Product expectation decomposition of `fadingHarvestedEnergy` using `expMeasure lam`. -/
theorem fadingHarvestedEnergy_eq_mul_mean_channel_gain (ζ ρ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (a μ0 σ0Sq σuSq : ℝ) (n : ℕ) :
    ζ * (1 - ρ) * (∫ t, t ∂(expMeasure lam)) *
        (a ^ (2 * n + 2) * (μ0 ^ 2 + σ0Sq) + (σuSq / (1 - a ^ 2)) * (1 - a ^ (2 * n + 2))) =
      fadingHarvestedEnergy ζ ρ lam a μ0 σ0Sq σuSq n := by
  rw [TauCeti.Probability.integral_id_expMeasure hlam, fadingHarvestedEnergy_def, div_eq_mul_inv]
  ring

/-- Measure-theoretic Rayleigh-fading harvested energy factorization (eq. (20), lines 154–156):
for a complex channel `h` with `|h|^2 ~ Exp(lam)`, state `x` with integrable `|x|^2` independent of
`|h|^2`, and `ρ ≤ 1`,
`ζ * ∫ ω, ‖√(1 - ρ) * h ω * x ω‖^2 ∂μ = (ζ * (1 - ρ) / lam) * ∫ ω, ‖x ω‖^2 ∂μ`. -/
theorem integral_fadingHarvestSignal_eq_mul_integral_normSq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h x : Ω → ℂ} {ζ ρ lam : ℝ}
    (hh : HasLaw (fun ω ↦ Complex.normSq (h ω)) (expMeasure lam) μ)
    (hx : Integrable (fun ω ↦ Complex.normSq (x ω)) μ)
    (hindep : IndepFun (fun ω ↦ Complex.normSq (h ω)) (fun ω ↦ Complex.normSq (x ω)) μ)
    (hρ : ρ ≤ 1) :
    ζ * ∫ ω, Complex.normSq ((Real.sqrt (1 - ρ) : ℂ) * h ω * x ω) ∂μ =
      (ζ * (1 - ρ) / lam) * ∫ ω, Complex.normSq (x ω) ∂μ := by
  have hlam : 0 < lam := TauCeti.Probability.pos_of_hasLaw_expMeasure hh
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
  have hcongr : (fun ω ↦ Complex.normSq ((Real.sqrt (1 - ρ) : ℂ) * h ω * x ω)) =
      fun ω ↦ (1 - ρ) * (Complex.normSq (h ω) * Complex.normSq (x ω)) := by
    ext ω; simp only [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt h1ρ, mul_assoc]
  rw [hcongr, integral_const_mul,
    hindep.integral_fun_mul_eq_mul_integral hh.aemeasurable.aestronglyMeasurable
      hx.aestronglyMeasurable,
    hh.integral_eq, TauCeti.Probability.integral_id_expMeasure hlam, div_eq_mul_inv]
  ring

private lemma integrable_normSq_stateSeq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {XInit : Ω → ℂ} {U : ℕ → Ω → ℂ} (a : ℝ)
    (hX_int : Integrable (fun ω ↦ Complex.normSq (XInit ω)) μ)
    (hU_int : ∀ k, Integrable (fun ω ↦ Complex.normSq (U k ω)) μ)
    (hXU_int : ∀ k, Integrable (fun ω ↦ (XInit ω * star (U k ω)).re) μ)
    (hUU_int : ∀ j k, Integrable (fun ω ↦ (U j ω * star (U k ω)).re) μ) (n : ℕ) :
    Integrable (fun ω ↦ Complex.normSq (stateSeq a (XInit ω) (fun k ↦ U k ω) n)) μ := by
  have hre : ∀ z u w : ℂ, (((a : ℂ) * z + u) * star w).re =
      a * (z * star w).re + (u * star w).re := fun z u w ↦ by
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hnsq : ∀ z u : ℂ, Complex.normSq ((a : ℂ) * z + u) =
      a ^ 2 * Complex.normSq z + Complex.normSq u + 2 * a * (z * star u).re := fun z u ↦ by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hcross : ∀ m k,
      Integrable (fun ω ↦ (stateSeq a (XInit ω) (fun j ↦ U j ω) m * star (U k ω)).re) μ := by
    intro m; induction m with
    | zero =>
      intro k
      have h : (fun ω ↦ (stateSeq a (XInit ω) (fun j ↦ U j ω) 0 * star (U k ω)).re) =
          fun ω ↦ a * (XInit ω * star (U k ω)).re + (U 0 ω * star (U k ω)).re := by
        ext ω; rw [stateSeq_zero, hre]
      rw [h]; exact ((hXU_int k).const_mul a).add (hUU_int 0 k)
    | succ m ih =>
      intro k
      have h : (fun ω ↦ (stateSeq a (XInit ω) (fun j ↦ U j ω) (m + 1) * star (U k ω)).re) =
          fun ω ↦ a * (stateSeq a (XInit ω) (fun j ↦ U j ω) m * star (U k ω)).re +
            (U (m + 1) ω * star (U k ω)).re := by
        ext ω; rw [stateSeq_succ, hre]
      rw [h]; exact ((ih k).const_mul a).add (hUU_int (m + 1) k)
  induction n with
  | zero =>
    have h : (fun ω ↦ Complex.normSq (stateSeq a (XInit ω) (fun k ↦ U k ω) 0)) =
        fun ω ↦ a ^ 2 * Complex.normSq (XInit ω) + Complex.normSq (U 0 ω) +
          2 * a * (XInit ω * star (U 0 ω)).re := by ext ω; rw [stateSeq_zero, hnsq]
    rw [h]; exact ((hX_int.const_mul (a ^ 2)).add (hU_int 0)).add ((hXU_int 0).const_mul (2 * a))
  | succ m ih =>
    have h : (fun ω ↦ Complex.normSq (stateSeq a (XInit ω) (fun k ↦ U k ω) (m + 1))) =
        fun ω ↦ a ^ 2 * Complex.normSq (stateSeq a (XInit ω) (fun k ↦ U k ω) m) +
          Complex.normSq (U (m + 1) ω) +
          2 * a * (stateSeq a (XInit ω) (fun k ↦ U k ω) m * star (U (m + 1) ω)).re := by
      ext ω; rw [stateSeq_succ, hnsq]
    rw [h]
    exact ((ih.const_mul (a ^ 2)).add (hU_int (m + 1))).add
      ((hcross m (m + 1)).const_mul (2 * a))

/-- End-to-end measure-theoretic Rayleigh-fading harvested energy identity for `stateSeq`:
`ζ * ∫ ω, ‖√(1 - ρ) * h ω * x_n(ω)‖^2 ∂μ = fadingHarvestedEnergy ζ ρ lam a μ0 σ0Sq σuSq n`. -/
theorem integral_fadingHarvestSignal_stateSeq_eq_fadingHarvestedEnergy
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h XInit : Ω → ℂ} {U : ℕ → Ω → ℂ} {ζ ρ lam a μ0 σ0Sq σuSq : ℝ}
    (hh : HasLaw (fun ω ↦ Complex.normSq (h ω)) (expMeasure lam) μ)
    (hρ : ρ ≤ 1) (ha : 1 - a ^ 2 ≠ 0)
    (hX_int : Integrable (fun ω ↦ Complex.normSq (XInit ω)) μ)
    (hU_int : ∀ k, Integrable (fun ω ↦ Complex.normSq (U k ω)) μ)
    (hXU_int : ∀ k, Integrable (fun ω ↦ (XInit ω * star (U k ω)).re) μ)
    (hUU_int : ∀ j k, Integrable (fun ω ↦ (U j ω * star (U k ω)).re) μ)
    (hX : ∫ ω, Complex.normSq (XInit ω) ∂μ = μ0 ^ 2 + σ0Sq)
    (hU : ∀ k, ∫ ω, Complex.normSq (U k ω) ∂μ = σuSq)
    (hXU_orth : ∀ k, ∫ ω, (XInit ω * star (U k ω)).re ∂μ = 0)
    (hUU_orth : ∀ j k, j ≠ k → ∫ ω, (U j ω * star (U k ω)).re ∂μ = 0)
    (n : ℕ)
    (hindep : IndepFun (fun ω ↦ Complex.normSq (h ω))
      (fun ω ↦ Complex.normSq (stateSeq a (XInit ω) (fun k ↦ U k ω) n)) μ) :
    ζ * ∫ ω, Complex.normSq
          ((Real.sqrt (1 - ρ) : ℂ) * h ω * stateSeq a (XInit ω) (fun k ↦ U k ω) n) ∂μ =
      fadingHarvestedEnergy ζ ρ lam a μ0 σ0Sq σuSq n := by
  have hx_int := integrable_normSq_stateSeq μ a hX_int hU_int hXU_int hUU_int n
  rw [integral_fadingHarvestSignal_eq_mul_integral_normSq hh hx_int hindep hρ,
    integral_normSq_stateSeq_eq_stateSecondMoment μ ha hX_int hU_int hXU_int hUU_int
      hX hU hXU_orth hUU_orth n,
    stateSecondMoment_def, stationaryStateVar_def, fadingHarvestedEnergy_def]

/-- Convergence `fadingHarvestedEnergy ... n → fadingAsympHarvestedEnergy ...` as `n → ∞`. -/
theorem tendsto_fadingHarvestedEnergy_atTop (ζ ρ lam : ℝ) {a : ℝ} (ha1 : |a| < 1)
    (μ0 σ0Sq σuSq : ℝ) :
    Tendsto (fadingHarvestedEnergy ζ ρ lam a μ0 σ0Sq σuSq)
      atTop (𝓝 (fadingAsympHarvestedEnergy ζ ρ lam a σuSq)) := by
  have hfun : fadingHarvestedEnergy ζ ρ lam a μ0 σ0Sq σuSq =
      fun n ↦ (ζ * (1 - ρ) / lam) * stateSecondMoment a μ0 σ0Sq σuSq n := by
    ext n; rw [fadingHarvestedEnergy_def, stateSecondMoment_def, stationaryStateVar_def]
  rw [hfun, fadingAsympHarvestedEnergy_def, ← stationaryStateVar_def]
  exact (tendsto_stateSecondMoment_atTop μ0 σ0Sq σuSq ha1).const_mul (ζ * (1 - ρ) / lam)

end Papers.arxiv_2110_13458
