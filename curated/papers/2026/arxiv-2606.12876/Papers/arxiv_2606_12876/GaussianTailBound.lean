module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Empirical Second-Moment Tail Integral Convergence

Proves `tendsto_lintegral_gaussian_sq_avg_tail` for operational `K`-stage Gaussian successive
refinement in *Multi-Bitwidth Quantization for LLMs Using Additive Codebooks*
(`arXiv:2606.12876v2`) under standard Lean axioms.

## Main results

- `Papers.arxiv_2606_12876.tendsto_lintegral_gaussian_sq_avg_tail`
-/

public section

namespace Papers.arxiv_2606_12876

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private lemma memLp_sq_gaussianReal (v : ℝ≥0) :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 v) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  have h4 := memLp_id_gaussianReal' (μ := 0) (v := v) 4 ENNReal.ofNat_ne_top
  refine (h4.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top).congr (.of_forall fun x ↦ ?_)
  simp only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofNat]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]

/-- For i.i.d. centered Gaussian coordinates `w t ~ N(0, v)` and any `δ > 0`, the Lebesgue
integral of the empirical second moment `n⁻¹ ∑ t, (w t)²` over the upper tail event
`{n * (v + δ) < ∑ t, (w t)²}` tends to `0` as `n → ∞`. -/
theorem tendsto_lintegral_gaussian_sq_avg_tail (v : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∫⁻ w : Fin n → ℝ,
          Set.indicator {w : Fin n → ℝ | (n : ℝ) * ((v : ℝ) + δ) < ∑ t : Fin n, (w t) ^ 2}
            (fun w ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, (w t) ^ 2)) w
          ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 v))
      Filter.atTop (nhds 0) := by
  let K : ℝ := (v : ℝ) / δ ^ 2 + 1 / δ
  let Cv : ℝ := variance (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v)
  have hmem : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 v) := memLp_sq_gaussianReal v
  have hbound :
      ∀ᶠ n : ℕ in Filter.atTop,
        (∫⁻ w : Fin n → ℝ,
          Set.indicator {w : Fin n → ℝ | (n : ℝ) * ((v : ℝ) + δ) < ∑ t : Fin n, (w t) ^ 2}
            (fun w ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, (w t) ^ 2)) w
          ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 v)) ≤
        ENNReal.ofReal (K * Cv / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v)
    let S : (Fin n → ℝ) → ℝ := fun w ↦ ∑ t : Fin n, (w t) ^ 2
    have hS_eq : S = ∑ t : Fin n, fun w : Fin n → ℝ ↦ (w t) ^ 2 := by ext w; simp [S]
    have hS_mem : MemLp S 2 P := memLp_finsetSum Finset.univ fun t _ ↦
      hmem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 v) t)
    have hS_mean : ∫ w, S w ∂P = (n : ℝ) * (v : ℝ) := by
      calc ∫ w, S w ∂P = ∑ t : Fin n, ∫ w, (w t) ^ 2 ∂P :=
            integral_finsetSum Finset.univ fun t _ ↦ (hmem.comp_measurePreserving
              (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 v) t)).integrable one_le_two
        _ = ∑ _t : Fin n, ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) :=
            Finset.sum_congr rfl fun t _ ↦ by
              have him := integral_map (μ := P) (φ := Function.eval t)
                (measurable_pi_apply t).aemeasurable
                (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)
              rw [(measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 v) t).map_eq] at him
              exact him.symm
        _ = (n : ℝ) * (v : ℝ) := by simp [TauCeti.Probability.integral_sq_gaussianReal]
    have hS_var : ∫ w, (S w - (n : ℝ) * (v : ℝ)) ^ 2 ∂P = (n : ℝ) * Cv := by
      have hv := variance_sum_pi (μ := fun _ : Fin n ↦ gaussianReal 0 v)
        (X := fun _ x ↦ x ^ 2) (fun _ ↦ hmem)
      rw [← hS_eq, variance_eq_integral hS_mem.aestronglyMeasurable.aemeasurable, hS_mean] at hv
      simpa [Cv] using hv
    have hpt : ∀ w : Fin n → ℝ,
        Set.indicator {w : Fin n → ℝ | (n : ℝ) * ((v : ℝ) + δ) < ∑ t : Fin n, (w t) ^ 2}
          (fun w ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, (w t) ^ 2)) w ≤
        ENNReal.ofReal (K * ((n : ℝ)⁻¹ * S w - (v : ℝ)) ^ 2) := fun w ↦ by
      by_cases hw : (n : ℝ) * ((v : ℝ) + δ) < ∑ t : Fin n, (w t) ^ 2
      · rw [Set.indicator_of_mem hw]; apply ENNReal.ofReal_le_ofReal
        set u : ℝ := (n : ℝ)⁻¹ * S w - (v : ℝ)
        have hu : δ < u := by
          have h1 := mul_lt_mul_of_pos_left hw (inv_pos.mpr hn_pos)
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at h1; linarith
        rw [show (n : ℝ)⁻¹ * ∑ t : Fin n, (w t) ^ 2 = (v : ℝ) + u by simp [u, S]]
        have hv_le : (v : ℝ) ≤ ((v : ℝ) / δ ^ 2) * u ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left
            ((one_le_div (pow_pos hδ 2)).mpr (pow_le_pow_left₀ hδ.le hu.le 2)) v.coe_nonneg
          linarith [show (v : ℝ) * (u ^ 2 / δ ^ 2) = ((v : ℝ) / δ ^ 2) * u ^ 2 by ring]
        have hu_le : u ≤ (1 / δ) * u ^ 2 := by
          have h1 : δ * u ≤ u * u := mul_le_mul_of_nonneg_right hu.le (lt_trans hδ hu).le
          linarith [(le_div_iff₀ hδ).mpr (by linarith : u * δ ≤ u ^ 2),
            show u ^ 2 / δ = (1 / δ) * u ^ 2 by ring]
        simpa [K] using (by linarith : (v : ℝ) + u ≤ ((v : ℝ) / δ ^ 2 + 1 / δ) * u ^ 2)
      · rw [Set.indicator_of_notMem hw]; exact zero_le
    have hint_sq : Integrable (fun w ↦ K * ((n : ℝ)⁻¹ * S w - (v : ℝ)) ^ 2) P :=
      ((hS_mem.const_mul (n : ℝ)⁻¹).sub (memLp_const (v : ℝ))).integrable_sq.const_mul K
    have hint_val : ∫ w, K * ((n : ℝ)⁻¹ * S w - (v : ℝ)) ^ 2 ∂P = K * Cv / (n : ℝ) := by
      rw [show (fun w ↦ K * ((n : ℝ)⁻¹ * S w - (v : ℝ)) ^ 2) =
            fun w ↦ (K * ((n : ℝ)⁻¹) ^ 2) * (S w - (n : ℝ) * (v : ℝ)) ^ 2 by
          ext w
          rw [show (n : ℝ)⁻¹ * S w - (v : ℝ) = (n : ℝ)⁻¹ * (S w - (n : ℝ) * (v : ℝ)) by
            field_simp [hn_pos.ne'], mul_pow]; ring,
        integral_const_mul, hS_var]
      field_simp [hn_pos.ne']
    exact (lintegral_mono hpt).trans_eq <| by
      rw [← hint_val, ← ofReal_integral_eq_lintegral_ofReal hint_sq
        (.of_forall fun w ↦ mul_nonneg (by positivity : 0 ≤ K) (sq_nonneg _))]
  have htend_rhs :
      Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (K * Cv / (n : ℝ))) Filter.atTop (nhds 0) := by
    have hr : Filter.Tendsto (fun n : ℕ ↦ K * Cv / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (.of_forall fun _ ↦ zero_le) hbound

end Papers.arxiv_2606_12876
