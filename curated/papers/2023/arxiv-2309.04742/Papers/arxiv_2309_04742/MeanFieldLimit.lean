module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Bhandari, Jakiw Pidstrigach,
   Sebastian Reich, "Affine Invariant Ensemble Transform Methods to Improve Predictive
   Uncertainty in Neural Networks", arXiv:2309.04742 (v1), https://arxiv.org/abs/2309.04742.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04742.MeanFieldErrorEstimate
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Mean-Field Limit for Deterministic ALDI (Theorem 3.1)

Mean-field convergence rate $\mathbb{E}[\mathcal{W}_2(\mu_{\theta_s}, \mu_{\eta_s})] \le C_T
J^{-1/2}$ for the deterministic second-order affine invariant interacting particle system
(`thm:mfl_deterministic_aldi`) of Diksha Bhandari, Jakiw Pidstrigach, and Sebastian Reich, *Affine
Invariant ensemble transform methods to improve predictive uncertainty in neural networks*
(`arXiv:2309.04742v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_04742.meanFieldLimit_rms_rate`: uniform `O(J^(-1/2))` expected RMS error.
- `Papers.arxiv_2309_04742.integrable_wassersteinEDist_aldiFlow_meanField`: $L^1(\Omega)$
  integrability of the 2-Wasserstein distance between the IPS and mean-field empirical measures.
- `Papers.arxiv_2309_04742.theorem_mfl_deterministic_aldi`: Theorem 3.1
  (`thm:mfl_deterministic_aldi`), $\mathbb{E}[\mathcal{W}_2(\mu_{\theta_s}, \mu_{\eta_s})] \le
  C_T J^{-1/2}$ uniformly for $J \ge 1$ and $s \in [0, T]$.
- `Papers.arxiv_2309_04742.theorem_mfl_deterministic_aldi_nonvacuous`: joint non-vacuity witness
  for `thm:mfl_deterministic_aldi` and the continuity PDE `isContinuityEquation_meanFieldMeasure`.

## Source correspondence

- `journal.tex` (`arXiv:2309.04742v1`):
  - Section 3.2 (`thm:mfl_deterministic_aldi`, lines 574–647): coupling reduction
    (`equ:w2_upper_bound_coupling`), three-step Hölder bootstrap (`eq:eps_hoeldering`), and main
    $O(J^{-1/2})$ Wasserstein convergence rate.
  - Appendix C.3 (`sec:mfl_deterministic_aldi_proof`, lines 1639–1800): square-root integral
    inequality, Tonelli swap, and Grönwall bootstrap.

## Formalization notes

See `Papers/arxiv_2309_04742/Errata.lean` and `Papers/arxiv_2309_04742/README.md` for the `D = 5`
quantization lower bound ruling out a `J^(-1/2)` rate to the unquantized continuous limit `μ_s`
in Theorem 3.1's literal display (`line 576`) vs. the empirical coupling proof (`line 589`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_04742

private abbrev Vec (D : ℕ) := EuclideanSpace ℝ (Fin D)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev piGauss {D : ℕ} (m₀ : Vec D) (P₀ : Mat D) (J : ℕ) :=
  Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀

/-! ### 1. Analytic, Integral Grönwall, and Hölder Bootstrap Lemmas -/

section AnalyticHelpers

private lemma continuousOn_finset_sum_aux {X ι : Type*} [TopologicalSpace X] {s : Set X}
    (u : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ u, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma sqrt_le_integral_of_deriv_le {Q Q' g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hQ0 : Q 0 = 0) (hQ_nn : ∀ s ∈ Set.Icc 0 t, 0 ≤ Q s) (hQ_cont : ContinuousOn Q (Set.Icc 0 t))
    (hQ_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt Q (Q' s) s)
    (hg_cont : ContinuousOn g (Set.Icc 0 t)) (hg_nn : ∀ s ∈ Set.Icc 0 t, 0 ≤ g s)
    (hle : ∀ s ∈ Set.Ioo 0 t, Q' s ≤ 2 * Real.sqrt (Q s) * g s) :
    Real.sqrt (Q t) ≤ ∫ s in (0 : ℝ)..t, g s := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let u : ℝ → ℝ := fun s ↦ Real.sqrt (ε ^ 2 + Q s)
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  let F : ℝ → ℝ := fun s ↦ u s - G s
  have hu_cont : ContinuousOn u (Set.Icc 0 t) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add hQ_cont)
  have hG_cont : ContinuousOn G (Set.Icc 0 t) := by
    have hint : IntegrableOn g (Set.uIcc 0 t) volume := by
      rw [Set.uIcc_of_le ht]
      exact hg_cont.integrableOn_Icc
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t) hint
    rwa [Set.uIcc_of_le ht] at h1
  have hF_cont : ContinuousOn F (Set.Icc 0 t) := hu_cont.sub hG_cont
  have hF_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt F (Q' s / (2 * u s) - g s) s := fun s hs ↦ by
    have hpos : 0 < ε ^ 2 + Q s := by linarith [sq_pos_of_pos hε, hQ_nn s (Ioo_subset_Icc_self hs)]
    have hu_d : HasDerivAt u (Q' s / (2 * u s)) s :=
      HasDerivAt.sqrt ((hQ_deriv s hs).const_add (ε ^ 2)) hpos.ne'
    have hG_d : HasDerivAt G (g s) s := by
      have hmem : Set.Icc 0 t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have hmeas : StronglyMeasurableAtFilter g (𝓝 s) volume :=
        (hg_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
      exact intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.mono (Set.Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        hmeas (hg_cont.continuousAt hmem)
    exact hu_d.sub hG_d
  have hanti : AntitoneOn F (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hF_cont (fun s hs ↦
        (hF_deriv s (by rwa [interior_Icc] at hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hF_deriv s hs).deriv, sub_nonpos]
    have hu_pos : 0 < u s := Real.sqrt_pos.mpr (by
      linarith [sq_pos_of_pos hε, hQ_nn s (Ioo_subset_Icc_self hs)])
    rw [div_le_iff₀ (by positivity : 0 < 2 * u s)]
    have hsq : Real.sqrt (Q s) ≤ u s := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    calc
      Q' s ≤ 2 * Real.sqrt (Q s) * g s := hle s hs
      _ ≤ 2 * u s * g s := by nlinarith [hg_nn s (Ioo_subset_Icc_self hs)]
      _ = g s * (2 * u s) := by ring
  have hFt := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hF0 : F 0 = ε := by
    simp [F, u, G, hQ0, Real.sqrt_sq hε.le]
  have hsqt : Real.sqrt (Q t) ≤ u t := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  dsimp only [F, G] at hFt
  linarith only [hFt, hF0, hsqt]

private lemma integral_gronwall_le {φ : ℝ → ℝ} {T C₀ B M : ℝ}
    (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hφ_le : ∀ t ∈ Set.Icc 0 T, φ t ≤ M)
    (hφ_int : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable φ volume 0 t)
    (hineq : ∀ t ∈ Set.Icc 0 T, φ t ≤ C₀ * (∫ s in (0 : ℝ)..t, φ s) + B * t) :
    ∀ t ∈ Set.Icc 0 T, φ t ≤ B * T * Real.exp (C₀ * T) := by
  have hpicard : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      φ t ≤ B * (∑ k ∈ Finset.range n, C₀ ^ k * t ^ (k + 1) / ((k + 1).factorial : ℝ)) +
        M * (C₀ * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht; simp [hφ_le t ht]
    | succ n ih =>
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      let poly : ℝ → ℝ := fun s ↦
        B * (∑ k ∈ Finset.range n, C₀ ^ k * s ^ (k + 1) / ((k + 1).factorial : ℝ)) +
          M * (C₀ * s) ^ n / (n.factorial : ℝ)
      have hpoly_cont : Continuous poly := by
        dsimp only [poly]
        refine (continuous_const.mul (continuous_finset_sum_aux _ fun k _ ↦ ?_)).add ?_
        · exact (continuous_const.mul (continuous_pow (k + 1))).div_const _
        · exact (continuous_const.mul ((continuous_const.mul continuous_id).pow n)).div_const _
      have hint_mono : ∫ s in (0 : ℝ)..t, φ s ≤ ∫ s in (0 : ℝ)..t, poly s :=
        intervalIntegral.integral_mono_on ht.1 (hφ_int t ht)
          (hpoly_cont.intervalIntegrable 0 t) fun s hs ↦ ih s ⟨hs.1, hs.2.trans ht.2⟩
      have hint_poly : ∫ s in (0 : ℝ)..t, poly s =
          B * (∑ k ∈ Finset.range n, C₀ ^ k * t ^ (k + 2) / ((k + 2).factorial : ℝ)) +
            M * C₀ ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        dsimp only [poly]
        have h1 : IntervalIntegrable (fun s ↦
            B * ∑ k ∈ Finset.range n, C₀ ^ k * s ^ (k + 1) / ((k + 1).factorial : ℝ))
            volume 0 t :=
          (continuous_const.mul (continuous_finset_sum_aux _ fun k _ ↦
            (continuous_const.mul (continuous_pow (k + 1))).div_const _)).intervalIntegrable 0 t
        have h2 : IntervalIntegrable (fun s ↦ M * (C₀ * s) ^ n / (n.factorial : ℝ)) volume 0 t :=
          ((continuous_const.mul ((continuous_const.mul continuous_id).pow n)).div_const
            _).intervalIntegrable 0 t
        have hk_int : ∀ k ∈ Finset.range n,
            IntervalIntegrable (fun s : ℝ ↦ C₀ ^ k * s ^ (k + 1) / ((k + 1).factorial : ℝ))
              volume 0 t := fun k _ ↦
          ((continuous_const.mul (continuous_pow (k + 1))).div_const _).intervalIntegrable 0 t
        rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
          intervalIntegral_finset_sum (Finset.range n) hk_int]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow,
            zero_pow (Nat.succ_ne_zero _), sub_zero]
          have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hfac]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
        · have heq : (fun s : ℝ ↦ M * (C₀ * s) ^ n / (n.factorial : ℝ)) =
              fun s ↦ (M * C₀ ^ n / (n.factorial : ℝ)) * s ^ n := funext fun s ↦ by
            rw [mul_pow]; ring
          rw [heq, intervalIntegral.integral_const_mul, integral_pow,
            zero_pow (Nat.succ_ne_zero _), sub_zero]
          have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hfac]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
      have hstep := (hineq t ht).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hint_mono.trans_eq hint_poly) hC₀) le_rfl)
      refine hstep.trans_eq ?_
      rw [Finset.sum_range_succ']
      simp only [zero_add, pow_zero, one_mul, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      have hlhs : C₀ * (B * ∑ k ∈ Finset.range n,
              C₀ ^ k * t ^ (k + 2) / ((k + 2).factorial : ℝ)) =
          B * ∑ k ∈ Finset.range n,
            C₀ ^ (k + 1) * t ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      rw [mul_add, mul_add, hlhs, mul_pow]
      ring
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have hbound : ∀ n : ℕ,
      φ t ≤ B * T * Real.exp (C₀ * T) + M * (C₀ * T) ^ n / (n.factorial : ℝ) := fun n ↦ by
    have hp := hpicard n t ht
    have hsum_le : ∑ k ∈ Finset.range n, C₀ ^ k * t ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
        T * Real.exp (C₀ * T) := by
      calc
        ∑ k ∈ Finset.range n, C₀ ^ k * t ^ (k + 1) / ((k + 1).factorial : ℝ)
            ≤ ∑ k ∈ Finset.range n, T * ((C₀ * T) ^ k / (k.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hfac_le : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.le_succ k)
          have hpow_le : C₀ ^ k * t ^ (k + 1) ≤ T * (C₀ * T) ^ k := by
            calc
              C₀ ^ k * t ^ (k + 1) = t * (C₀ * t) ^ k := by rw [pow_succ, mul_pow]; ring
              _ ≤ T * (C₀ * T) ^ k :=
                mul_le_mul ht.2 (pow_le_pow_left₀ (mul_nonneg hC₀ ht0)
                  (mul_le_mul_of_nonneg_left ht.2 hC₀) k) (by positivity) hT
          calc
            C₀ ^ k * t ^ (k + 1) / ((k + 1).factorial : ℝ)
                ≤ C₀ ^ k * t ^ (k + 1) / (k.factorial : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k))
                hfac_le
            _ ≤ T * (C₀ * T) ^ k / (k.factorial : ℝ) :=
              div_le_div_of_nonneg_right hpow_le (by positivity)
            _ = T * ((C₀ * T) ^ k / (k.factorial : ℝ)) := by ring
        _ = T * ∑ k ∈ Finset.range n, (C₀ * T) ^ k / (k.factorial : ℝ) := by
          rw [← Finset.mul_sum]
        _ ≤ T * Real.exp (C₀ * T) :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg hC₀ hT) n) hT
    have hrem : M * (C₀ * t) ^ n / (n.factorial : ℝ) ≤ M * (C₀ * T) ^ n / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hC₀ ht.1) (mul_le_mul_of_nonneg_left ht.2 hC₀) n) hM)
        (by positivity)
    calc
      φ t ≤ B * (∑ k ∈ Finset.range n, C₀ ^ k * t ^ (k + 1) / ((k + 1).factorial : ℝ)) +
            M * (C₀ * t) ^ n / (n.factorial : ℝ) := hp
      _ ≤ B * (T * Real.exp (C₀ * T)) + M * (C₀ * T) ^ n / (n.factorial : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum_le hB) hrem
      _ = B * T * Real.exp (C₀ * T) + M * (C₀ * T) ^ n / (n.factorial : ℝ) := by ring
  have htend : Tendsto (fun n : ℕ ↦
      B * T * Real.exp (C₀ * T) + M * (C₀ * T) ^ n / (n.factorial : ℝ))
      atTop (𝓝 (B * T * Real.exp (C₀ * T))) := by
    have h0 : Tendsto (fun n : ℕ ↦ M * ((C₀ * T) ^ n / (n.factorial : ℝ))) atTop (𝓝 (M * 0)) :=
      (Real.summable_pow_div_factorial (C₀ * T)).tendsto_atTop_zero.const_mul M
    rw [mul_zero] at h0
    simpa only [add_zero, mul_div_assoc] using tendsto_const_nhds.add h0
  exact ge_of_tendsto htend (Eventually.of_forall hbound)

private lemma memLp_rpow_of_memLp_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf : MemLp f (ENNReal.ofReal (r * q)) P) :
    MemLp (fun ω ↦ f ω ^ r) (ENNReal.ofReal q) P := by
  have h1 : (fun ω ↦ f ω ^ r) = fun ω ↦ ‖f ω‖ ^ r := funext fun ω ↦ by
    rw [Real.norm_of_nonneg (hf_nn ω)]
  rw [h1, memLp_iff, eLpNorm_norm_rpow f hf.aestronglyMeasurable hr,
    ← ENNReal.ofReal_mul hq.le, mul_comm q r]
  exact ENNReal.rpow_lt_top_of_nonneg hr.le hf.eLpNorm_ne_top

private lemma integral_mul_le_hoelder_bootstrap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Δ H : Ω → ℝ}
    (hΔ_nn : ∀ ω, 0 ≤ Δ ω) (hH_nn : ∀ ω, 0 ≤ H ω)
    (hΔ : MemLp Δ (ENNReal.ofReal 2) P) (hH : MemLp H (ENNReal.ofReal (2 / ε)) P) :
    ∫ ω, Δ ω * H ω ∂P ≤
      (∫ ω, Δ ω ∂P) ^ (1 - ε) * (rvLpNorm P 2 Δ) ^ ε * rvLpNorm P (2 / ε) H := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have hpq1 : Real.HolderConjugate (1 / (1 - ε)) (1 / ε) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div h1m).mpr (by linarith only [hε0]),
      by simp only [one_div, inv_inv]; ring⟩
  have hΔ1 : MemLp Δ (ENNReal.ofReal 1) P :=
    hΔ.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num))
  have hΔ_pow : MemLp (fun ω ↦ Δ ω ^ (1 - ε)) (ENNReal.ofReal (1 / (1 - ε))) P := by
    have hmul : (1 - ε) * (1 / (1 - ε)) = 1 := by field_simp [h1m.ne']
    have hΔ1' : MemLp Δ (ENNReal.ofReal ((1 - ε) * (1 / (1 - ε)))) P := by rwa [hmul]
    exact memLp_rpow_of_memLp_mul h1m (div_pos one_pos h1m) hΔ_nn hΔ1'
  have hH_pow : MemLp (fun ω ↦ H ω ^ (1 / ε)) (ENNReal.ofReal 2) P := by
    have hmul : (1 / ε) * 2 = 2 / ε := by ring
    have hH' : MemLp H (ENNReal.ofReal ((1 / ε) * 2)) P := by rwa [hmul]
    exact memLp_rpow_of_memLp_mul (div_pos one_pos hε0) zero_lt_two hH_nn hH'
  have hprod1 : MemLp (fun ω ↦ Δ ω * H ω ^ (1 / ε)) (ENNReal.ofReal 1) P := by
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    have hΔ2 : MemLp Δ 2 P := by simpa only [ENNReal.ofReal_ofNat] using hΔ
    have hH2 : MemLp (fun ω ↦ H ω ^ (1 / ε)) 2 P := by
      simpa only [ENNReal.ofReal_ofNat] using hH_pow
    exact hΔ2.integrable_mul hH2
  have hDH_pow : MemLp (fun ω ↦ Δ ω ^ ε * H ω) (ENNReal.ofReal (1 / ε)) P := by
    have hmul : ε * (1 / ε) = 1 := by field_simp [hε0.ne']
    have hprod1' : MemLp (fun ω ↦ Δ ω * H ω ^ (1 / ε)) (ENNReal.ofReal (ε * (1 / ε))) P := by
      rwa [hmul]
    have h := memLp_rpow_of_memLp_mul hε0 (div_pos one_pos hε0)
      (fun ω ↦ mul_nonneg (hΔ_nn ω) (Real.rpow_nonneg (hH_nn ω) _)) hprod1'
    refine h.ae_eq (.of_forall fun ω ↦ ?_)
    rw [Real.mul_rpow (hΔ_nn ω) (Real.rpow_nonneg (hH_nn ω) _),
      ← Real.rpow_mul (hH_nn ω), one_div_mul_cancel hε0.ne', Real.rpow_one]
  have hsplit : (fun ω ↦ Δ ω * H ω) = fun ω ↦ Δ ω ^ (1 - ε) * (Δ ω ^ ε * H ω) :=
    funext fun ω ↦ by
      rw [← mul_assoc, ← Real.rpow_add' (hΔ_nn ω) (by linarith only : (1 - ε) + ε ≠ 0),
        sub_add_cancel, Real.rpow_one]
  rw [hsplit]
  have hstep1 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq1
    (.of_forall fun ω ↦ Real.rpow_nonneg (hΔ_nn ω) _)
    (.of_forall fun ω ↦ mul_nonneg (Real.rpow_nonneg (hΔ_nn ω) _) (hH_nn ω))
    hΔ_pow hDH_pow
  have hI1 : (∫ ω, (Δ ω ^ (1 - ε)) ^ (1 / (1 - ε)) ∂P) ^ (1 / (1 / (1 - ε))) =
      (∫ ω, Δ ω ∂P) ^ (1 - ε) := by
    rw [one_div_one_div]
    congr 1; exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only
      rw [← Real.rpow_mul (hΔ_nn ω), mul_one_div_cancel h1m.ne', Real.rpow_one])
  have hI2 : (∫ ω, (Δ ω ^ ε * H ω) ^ (1 / ε) ∂P) ^ (1 / (1 / ε)) =
      (∫ ω, Δ ω * H ω ^ (1 / ε) ∂P) ^ ε := by
    rw [one_div_one_div]
    congr 1; exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only
      rw [Real.mul_rpow (Real.rpow_nonneg (hΔ_nn ω) _) (hH_nn ω),
        ← Real.rpow_mul (hΔ_nn ω), mul_one_div_cancel hε0.ne', Real.rpow_one])
  rw [hI1, hI2] at hstep1
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hΔ_nn) (.of_forall fun ω ↦ Real.rpow_nonneg (hH_nn ω) _) hΔ hH_pow
  have hcs_eq : (∫ ω, Δ ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        (∫ ω, (H ω ^ (1 / ε)) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) =
      rvLpNorm P 2 Δ * (∫ ω, |H ω| ^ (2 / ε) ∂P) ^ (1 / 2 : ℝ) := by
    congr 1
    · rw [rvLpNorm_def]; congr 1
      exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (hΔ_nn ω)])
    · congr 1
      exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only
        rw [abs_of_nonneg (hH_nn ω), ← Real.rpow_mul (hH_nn ω), one_div_mul_eq_div])
  rw [hcs_eq] at hcs
  have hpow2 : (∫ ω, Δ ω * H ω ^ (1 / ε) ∂P) ^ ε ≤
      (rvLpNorm P 2 Δ) ^ ε * rvLpNorm P (2 / ε) H := by
    have hnn : 0 ≤ ∫ ω, Δ ω * H ω ^ (1 / ε) ∂P :=
      integral_nonneg fun ω ↦ mul_nonneg (hΔ_nn ω) (Real.rpow_nonneg (hH_nn ω) _)
    calc
      (∫ ω, Δ ω * H ω ^ (1 / ε) ∂P) ^ ε
          ≤ (rvLpNorm P 2 Δ * (∫ ω, |H ω| ^ (2 / ε) ∂P) ^ (1 / 2 : ℝ)) ^ ε :=
        Real.rpow_le_rpow hnn hcs hε0.le
      _ = (rvLpNorm P 2 Δ) ^ ε * ((∫ ω, |H ω| ^ (2 / ε) ∂P) ^ (1 / 2 : ℝ)) ^ ε :=
        Real.mul_rpow (rvLpNorm_nonneg _ _ _) (Real.rpow_nonneg (integral_nonneg fun _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) _)
      _ = (rvLpNorm P 2 Δ) ^ ε * rvLpNorm P (2 / ε) H := by
        congr 1; rw [rvLpNorm_def, ← Real.rpow_mul (integral_nonneg fun _ ↦
          Real.rpow_nonneg (abs_nonneg _) _), show (1 / 2 : ℝ) * ε = 1 / (2 / ε) by
          field_simp [hε0.ne']]
  calc
    ∫ ω, Δ ω ^ (1 - ε) * (Δ ω ^ ε * H ω) ∂P
        ≤ (∫ ω, Δ ω ∂P) ^ (1 - ε) * (∫ ω, Δ ω * H ω ^ (1 / ε) ∂P) ^ ε := hstep1
    _ ≤ (∫ ω, Δ ω ∂P) ^ (1 - ε) * ((rvLpNorm P 2 Δ) ^ ε * rvLpNorm P (2 / ε) H) :=
      mul_le_mul_of_nonneg_left hpow2 (Real.rpow_nonneg (integral_nonneg hΔ_nn) _)
    _ = (∫ ω, Δ ω ∂P) ^ (1 - ε) * (rvLpNorm P 2 Δ) ^ ε * rvLpNorm P (2 / ε) H := by ring

end AnalyticHelpers

/-! ### 2. Integral Inequality, Tonelli, and Three-Step Hölder Bootstrap -/

section BootstrapProof

variable {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D)) {P_prior : Matrix (Fin D) (Fin D) ℝ}
  (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ}
  (hP₀ : P₀.PosSemidef)

include hPprior hP₀ in
private lemma expected_rms_integral_ineq {J : ℕ} (hJ : 0 < J) {T : ℝ} (hT : 0 ≤ T) :
    let ℙJ := piGauss m₀ P₀ J
    let Δ : ℝ → (Fin J → Vec D) → ℝ := fun s ω ↦
      Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J,
        ‖aldiFlow Φ d m_prior P_prior s ω j -
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)
    let c := mflDiffConsts Φ d m_prior P_prior m₀ P₀ T
    let H₁ : ℝ → (Fin J → Vec D) → ℝ := fun s ω ↦
      c.2.1 * (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω +
        errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2)
    let H₂ : ℝ → (Fin J → Vec D) → ℝ := fun s ω ↦
      c.2.2 * errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω *
        (1 + errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω +
          errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2)
    (∀ t ∈ Set.Icc 0 T, IntervalIntegrable (fun s ↦ ∫ ω, Δ s ω ∂ℙJ) volume 0 t) ∧
    (∀ t ∈ Set.Icc 0 T, IntervalIntegrable
      (fun s ↦ c.1 * (∫ ω, Δ s ω ∂ℙJ) + (∫ ω, Δ s ω * H₁ s ω ∂ℙJ) + ∫ ω, H₂ s ω ∂ℙJ)
      volume 0 t) ∧
    ∀ t ∈ Set.Icc 0 T,
      ∫ ω, Δ t ω ∂ℙJ ≤ ∫ s in (0 : ℝ)..t,
        (c.1 * (∫ ω, Δ s ω ∂ℙJ) + (∫ ω, Δ s ω * H₁ s ω ∂ℙJ) + ∫ ω, H₂ s ω ∂ℙJ) := by
  intro ℙJ Δ c H₁ H₂
  obtain ⟨hc0, hc1, hc2⟩ := mflDiffConsts_nonneg Φ d m_prior hPprior m₀ hP₀ T
  let g : ℝ → (Fin J → Vec D) → ℝ := fun s ω ↦ c.1 * Δ s ω + Δ s ω * H₁ s ω + H₂ s ω
  have hΔ_nn : ∀ s ω, 0 ≤ Δ s ω := fun _ _ ↦ Real.sqrt_nonneg _
  have hH₁_nn : ∀ s ω, 0 ≤ H₁ s ω := fun s ω ↦
    mul_nonneg hc1 (add_nonneg (errFieldQuarter_nonneg _ _ _ _ _ _ _ _) (sq_nonneg _))
  have hH₂_nn : ∀ s ω, 0 ≤ H₂ s ω := fun s ω ↦
    mul_nonneg (mul_nonneg hc2 (errFieldHalf_nonneg _ _ _ _ _ _ _ _))
      (add_nonneg (add_nonneg zero_le_one (errFieldQuarter_nonneg _ _ _ _ _ _ _ _)) (sq_nonneg _))
  have hg_nn : ∀ s ω, 0 ≤ g s ω := fun s ω ↦
    add_nonneg (add_nonneg (mul_nonneg hc0 (hΔ_nn s ω)) (mul_nonneg (hΔ_nn s ω) (hH₁_nn s ω)))
      (hH₂_nn s ω)
  -- Joint continuity of Δ and g on Ici 0 ×ˢ univ
  have hΔ_cont : ContinuousOn (Function.uncurry Δ) (Set.Ici 0 ×ˢ Set.univ) := by
    have hθ := continuousOn_uncurry_aldiFlow (J := J) Φ d m_prior hPprior hJ
    have hη : ContinuousOn (fun p : ℝ × (Fin J → Vec D) ↦ fun j ↦
        aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ p.1 (p.2 j)) (Set.Ici 0 ×ˢ Set.univ) :=
      (continuous_uncurry_eta (J := J) Φ d m_prior P_prior m₀ P₀).continuousOn
    refine Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul
      (continuousOn_finset_sum_aux Finset.univ fun j _ ↦ ?_))
    have h1 := ((continuous_apply j).comp_continuousOn hθ).sub
      ((continuous_apply j).comp_continuousOn hη)
    exact h1.norm.pow 2
  have hg_cont : ContinuousOn (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ) := by
    have hZ₁ : ContinuousOn
        (Function.uncurry (errFieldQuarter Φ d m_prior P_prior m₀ P₀))
        (Set.Ici 0 ×ˢ Set.univ) :=
      (continuous_uncurry_errFieldQuarter (J := J) Φ d m_prior P_prior m₀ P₀).continuousOn
    have hZ₂ := continuousOn_uncurry_errFieldHalf (J := J) Φ d m_prior P_prior m₀ hP₀
    have hH₁_c : ContinuousOn (Function.uncurry H₁) (Set.Ici 0 ×ˢ Set.univ) :=
      continuousOn_const.mul (hZ₁.add (hZ₁.pow 2))
    have hH₂_c : ContinuousOn (Function.uncurry H₂) (Set.Ici 0 ×ˢ Set.univ) :=
      (continuousOn_const.mul hZ₂).mul ((continuousOn_const.add hZ₁).add (hZ₁.pow 2))
    exact ((continuousOn_const.mul hΔ_cont).add (hΔ_cont.mul hH₁_c)).add hH₂_c
  -- Pointwise integral inequality via regularized sqrt
  have hpt_int : ∀ t ∈ Set.Icc 0 T, ∀ ω : Fin J → Vec D,
      Δ t ω ≤ ∫ s in (0 : ℝ)..t, g s ω := fun t ht ω ↦ by
    let Q : ℝ → ℝ := fun s ↦ (1 / (J : ℝ)) * ∑ j : Fin J,
      ‖aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j) -
        aldiFlow Φ d m_prior P_prior s ω j‖ ^ 2
    let Q' : ℝ → ℝ := fun s ↦ (1 / (J : ℝ)) * ∑ j : Fin J,
      2 * ⟪aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j) -
            aldiFlow Φ d m_prior P_prior s ω j,
          aldiMeanFieldParticleRHS Φ d m_prior P_prior
            (meanFieldMean Φ d m_prior P_prior m₀ P₀ s)
            (meanFieldCov Φ d m_prior P_prior m₀ P₀ s)
            (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
          aldiParticleRHS Φ d m_prior P_prior (aldiFlow Φ d m_prior P_prior s ω) j⟫
    have hΔ_eq : ∀ s, Δ s ω = Real.sqrt (Q s) := fun s ↦ by
      dsimp only [Δ, Q]; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]
    rw [hΔ_eq t]
    refine sqrt_le_integral_of_deriv_le (Q' := Q') ht.1
      (by simp [Q, aldiMeanFieldFlow_zero, aldiFlow_zero])
      (fun s _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) ?_ ?_ ?_
      (fun s _ ↦ hg_nn s ω) ?_
    · have hθ : ContinuousOn (fun s ↦ aldiFlow Φ d m_prior P_prior s ω) (Set.Icc 0 t) :=
        (isGlobalForwardODESol_aldiFlow hJ Φ d m_prior hPprior ω).continuousOn.mono
          Set.Icc_subset_Ici_self
      refine continuousOn_const.mul (continuousOn_finset_sum_aux Finset.univ fun j _ ↦ ?_)
      have hη_j : Continuous (fun s ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) :=
        (continuous_uncurry_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀).comp
          (continuous_id.prodMk continuous_const)
      exact (hη_j.continuousOn.sub ((continuous_apply j).comp_continuousOn hθ)).norm.pow 2
    · intro s hs
      refine (HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul (1 / (J : ℝ))
      have hd1 := hasDerivAt_aldiMeanFieldFlow Φ d m_prior hPprior m₀ hP₀ (ω j) hs.1
      have hd2 := hasDerivAt_aldiFlow_apply hJ Φ d m_prior hPprior ω hs.1 j
      exact (hd1.fun_sub hd2).norm_sq
    · exact hg_cont.comp (f := fun s : ℝ ↦ (s, ω))
        (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs.1, trivial⟩
    · intro s hs
      have hode := pointwise_ode_diff_bound Φ d m_prior hPprior m₀ hP₀ hJ hT ω
        ⟨hs.1, hs.2.trans_le ht.2⟩
      dsimp only at hode
      have hΔ_rev : Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J,
          ‖aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j) -
            aldiFlow Φ d m_prior P_prior s ω j‖ ^ 2) = Δ s ω := by
        dsimp only [Δ]; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]
      rw [hΔ_rev] at hode
      change Q' s ≤ 2 * Real.sqrt (Q s) * (c.1 * Δ s ω + Δ s ω * H₁ s ω + H₂ s ω)
      have hrhs : 2 * Real.sqrt (Q s) * (c.1 * Δ s ω + Δ s ω * H₁ s ω + H₂ s ω) =
          2 * Δ s ω * (c.1 * Δ s ω + c.2.1 * (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω +
            errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2) * Δ s ω +
            c.2.2 * errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω *
              (1 + errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω +
                errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2)) := by
        rw [hΔ_eq s]; dsimp only [H₁, H₂]; ring
      rw [hrhs]
      exact hode
  -- Uniform L^2 / L^1 bounds on Δ, H₁, H₂ for integrability & boundedness of s ↦ ∫ g s ω ∂ℙJ
  obtain ⟨M₂, hM₂, hΔ_bd2⟩ := apriori_rms_diff_moment_bound Φ d m_prior hPprior m₀ hP₀ 2
    (by norm_num) T
  obtain ⟨CZ1_4, hCZ1_4, hZ1_4⟩ := errFieldQuarter_moment_bound Φ d m_prior hPprior m₀ hP₀ 4
    (by norm_num) T
  obtain ⟨CZ2_2, hCZ2_2, hZ2_2⟩ := errFieldHalf_moment_bound Φ d m_prior hPprior m₀ hP₀ 2
    (by norm_num) T
  have hH₁_lp2 : ∀ s ∈ Set.Icc 0 T, MemLp (H₁ s) (ENNReal.ofReal 2) ℙJ ∧
      rvLpNorm ℙJ 2 (H₁ s) ≤ c.2.1 * (CZ1_4 + CZ1_4 ^ 2) := fun s hs ↦ by
    obtain ⟨h4_lp, h4_bd⟩ := hZ1_4 J hJ s hs
    have h2_lp : MemLp (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s) (ENNReal.ofReal 2) ℙJ :=
      h4_lp.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num))
    have hsq_lp : MemLp (fun ω ↦ errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2)
        (ENNReal.ofReal 2) ℙJ :=
      memLp_sq_of_memLp_two_mul zero_lt_two (by rwa [show (2 : ℝ) * 2 = 4 by norm_num])
    have hJ1 : (J : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hJ) (by norm_num)
    have h4_le : rvLpNorm ℙJ 4 (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s) ≤ CZ1_4 :=
      h4_bd.trans (mul_le_of_le_one_right hCZ1_4 hJ1)
    have h2_le : rvLpNorm ℙJ 2 (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s) ≤ CZ1_4 :=
      (rvLpNorm_le_of_le zero_lt_two (by norm_num : (2 : ℝ) ≤ 4) h4_lp).trans h4_le
    have hsq_le : rvLpNorm ℙJ 2 (fun ω ↦ errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2) ≤
        CZ1_4 ^ 2 := by
      rw [rvLpNorm_sq_eq zero_lt_two, show (2 : ℝ) * 2 = 4 by norm_num]
      exact pow_le_pow_left₀ (rvLpNorm_nonneg _ _ _) h4_le 2
    refine ⟨(h2_lp.add hsq_lp).const_mul c.2.1, ?_⟩
    dsimp only [H₁]
    rw [rvLpNorm_const_mul ℙJ zero_lt_two, abs_of_nonneg hc1]
    exact mul_le_mul_of_nonneg_left ((rvLpNorm_add_le (by norm_num) h2_lp hsq_lp).trans
      (add_le_add h2_le hsq_le)) hc1
  have hH₂_int : ∀ s ∈ Set.Icc 0 T, Integrable (H₂ s) ℙJ ∧
      ∫ ω, H₂ s ω ∂ℙJ ≤ c.2.2 * CZ2_2 * (1 + CZ1_4 + CZ1_4 ^ 2) := fun s hs ↦ by
    obtain ⟨hZ2_lp, hZ2_bd⟩ := hZ2_2 J hJ s hs
    obtain ⟨h4_lp, h4_bd⟩ := hZ1_4 J hJ s hs
    have h2_lp : MemLp (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s) (ENNReal.ofReal 2) ℙJ :=
      h4_lp.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num))
    have hsq_lp : MemLp (fun ω ↦ errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2)
        (ENNReal.ofReal 2) ℙJ :=
      memLp_sq_of_memLp_two_mul zero_lt_two (by rwa [show (2 : ℝ) * 2 = 4 by norm_num])
    let W : (Fin J → Vec D) → ℝ := fun ω ↦
      1 + errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω +
        errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2
    have hW_lp : MemLp W (ENNReal.ofReal 2) ℙJ := ((memLp_const 1).add h2_lp).add hsq_lp
    have hprod_int : Integrable (fun ω ↦ errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω * W ω) ℙJ := by
      have h1 : MemLp (errFieldHalf Φ d m_prior P_prior m₀ P₀ s) 2 ℙJ := by
        simpa only [ENNReal.ofReal_ofNat] using hZ2_lp
      have h2 : MemLp W 2 ℙJ := by simpa only [ENNReal.ofReal_ofNat] using hW_lp
      exact h1.integrable_mul h2
    have hJ1 : (J : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hJ) (by norm_num)
    have hJ2 : (J : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hJ) (by norm_num)
    have h4_le : rvLpNorm ℙJ 4 (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s) ≤ CZ1_4 :=
      h4_bd.trans (mul_le_of_le_one_right hCZ1_4 hJ1)
    have h2_le : rvLpNorm ℙJ 2 (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s) ≤ CZ1_4 :=
      (rvLpNorm_le_of_le zero_lt_two (by norm_num : (2 : ℝ) ≤ 4) h4_lp).trans h4_le
    have hW_bd : rvLpNorm ℙJ 2 W ≤ 1 + CZ1_4 + CZ1_4 ^ 2 := by
      have h1 := (rvLpNorm_add_le (by norm_num) ((memLp_const 1).add h2_lp) hsq_lp).trans
        (add_le_add (rvLpNorm_add_le (by norm_num) (memLp_const 1) h2_lp) le_rfl)
      rw [rvLpNorm_const_nonneg ℙJ zero_lt_two zero_le_one, rvLpNorm_sq_eq zero_lt_two,
        show (2 : ℝ) * 2 = 4 by norm_num] at h1
      have hsq_le : rvLpNorm ℙJ 4 (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s) ^ 2 ≤ CZ1_4 ^ 2 :=
        pow_le_pow_left₀ (rvLpNorm_nonneg _ _ _) h4_le 2
      exact h1.trans (add_le_add (add_le_add le_rfl h2_le) hsq_le)
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall fun ω ↦ errFieldHalf_nonneg Φ d m_prior P_prior m₀ P₀ s ω)
      (.of_forall fun ω ↦ add_nonneg (add_nonneg zero_le_one
        (errFieldQuarter_nonneg Φ d m_prior P_prior m₀ P₀ s ω)) (sq_nonneg _))
      hZ2_lp hW_lp
    have hcs_rw : (∫ ω, errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω ^ (2 : ℝ) ∂ℙJ) ^ (1 / 2 : ℝ) *
          (∫ ω, W ω ^ (2 : ℝ) ∂ℙJ) ^ (1 / 2 : ℝ) =
        rvLpNorm ℙJ 2 (errFieldHalf Φ d m_prior P_prior m₀ P₀ s) * rvLpNorm ℙJ 2 W := by
      rw [rvLpNorm_def, rvLpNorm_def]; congr 2
      · exact integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only; rw [abs_of_nonneg (errFieldHalf_nonneg _ _ _ _ _ _ _ _)])
      · exact integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only; rw [abs_of_nonneg (add_nonneg (add_nonneg zero_le_one
            (errFieldQuarter_nonneg _ _ _ _ _ _ _ _)) (sq_nonneg _))])
    rw [hcs_rw] at hcs
    have hZ2_le : rvLpNorm ℙJ 2 (errFieldHalf Φ d m_prior P_prior m₀ P₀ s) ≤ CZ2_2 :=
      hZ2_bd.trans (mul_le_of_le_one_right hCZ2_2 hJ2)
    have hint : Integrable (H₂ s) ℙJ := by
      have heq : H₂ s = fun ω ↦ c.2.2 * (errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω * W ω) :=
        funext fun ω ↦ by dsimp only [H₂, W]; ring
      rw [heq]; exact hprod_int.const_mul c.2.2
    refine ⟨hint, ?_⟩
    have heq : H₂ s = fun ω ↦ c.2.2 * (errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω * W ω) :=
      funext fun ω ↦ by dsimp only [H₂, W]; ring
    rw [heq, integral_const_mul]
    calc
      c.2.2 * ∫ ω, errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω * W ω ∂ℙJ
          ≤ c.2.2 * (rvLpNorm ℙJ 2 (errFieldHalf Φ d m_prior P_prior m₀ P₀ s) * rvLpNorm ℙJ 2 W) :=
        mul_le_mul_of_nonneg_left hcs hc2
      _ ≤ c.2.2 * (CZ2_2 * (1 + CZ1_4 + CZ1_4 ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hZ2_le hW_bd (rvLpNorm_nonneg _ _ _) hCZ2_2) hc2
      _ = c.2.2 * CZ2_2 * (1 + CZ1_4 + CZ1_4 ^ 2) := by ring
  have hΔ_int : ∀ s ∈ Set.Icc 0 T, Integrable (Δ s) ℙJ ∧ ∫ ω, Δ s ω ∂ℙJ ≤ M₂ := fun s hs ↦ by
    obtain ⟨h2_lp, h2_bd⟩ := hΔ_bd2 J hJ s hs
    have h1_lp : MemLp (Δ s) 1 ℙJ := by
      simpa only [ENNReal.ofReal_one] using
        h2_lp.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 2))
    refine ⟨memLp_one_iff_integrable.mp h1_lp, ?_⟩
    have h1_le := (rvLpNorm_le_of_le zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) h2_lp).trans h2_bd
    have h1_eq : rvLpNorm ℙJ 1 (Δ s) = ∫ ω, Δ s ω ∂ℙJ := by
      rw [rvLpNorm_def, one_div_one, Real.rpow_one]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (hΔ_nn s ω), Real.rpow_one])
    rwa [h1_eq] at h1_le
  have hΔH₁_int : ∀ s ∈ Set.Icc 0 T, Integrable (fun ω ↦ Δ s ω * H₁ s ω) ℙJ ∧
      ∫ ω, Δ s ω * H₁ s ω ∂ℙJ ≤ M₂ * (c.2.1 * (CZ1_4 + CZ1_4 ^ 2)) := fun s hs ↦ by
    obtain ⟨hΔ2_lp, hΔ2_bd⟩ := hΔ_bd2 J hJ s hs
    obtain ⟨hH2_lp, hH2_bd⟩ := hH₁_lp2 s hs
    have hint : Integrable (fun ω ↦ Δ s ω * H₁ s ω) ℙJ := by
      have h1 : MemLp (Δ s) 2 ℙJ := by simpa only [ENNReal.ofReal_ofNat] using hΔ2_lp
      have h2 : MemLp (H₁ s) 2 ℙJ := by simpa only [ENNReal.ofReal_ofNat] using hH2_lp
      exact h1.integrable_mul h2
    refine ⟨hint, ?_⟩
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall (hΔ_nn s)) (.of_forall (hH₁_nn s)) hΔ2_lp hH2_lp
    have hcs_rw : (∫ ω, Δ s ω ^ (2 : ℝ) ∂ℙJ) ^ (1 / 2 : ℝ) *
          (∫ ω, H₁ s ω ^ (2 : ℝ) ∂ℙJ) ^ (1 / 2 : ℝ) =
        rvLpNorm ℙJ 2 (Δ s) * rvLpNorm ℙJ 2 (H₁ s) := by
      rw [rvLpNorm_def, rvLpNorm_def]; congr 2
      · exact integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only; rw [abs_of_nonneg (hΔ_nn s ω)])
      · exact integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only; rw [abs_of_nonneg (hH₁_nn s ω)])
    rw [hcs_rw] at hcs
    exact hcs.trans (mul_le_mul hΔ2_bd hH2_bd (rvLpNorm_nonneg _ _ _) hM₂)
  have hg_int_eq : ∀ s ∈ Set.Icc 0 T,
      Integrable (g s) ℙJ ∧
      ∫ ω, g s ω ∂ℙJ = c.1 * (∫ ω, Δ s ω ∂ℙJ) + (∫ ω, Δ s ω * H₁ s ω ∂ℙJ) + ∫ ω, H₂ s ω ∂ℙJ :=
    fun s hs ↦ by
    have h1 : Integrable (fun ω ↦ c.1 * Δ s ω) ℙJ := (hΔ_int s hs).1.const_mul c.1
    have h2 : Integrable (fun ω ↦ Δ s ω * H₁ s ω) ℙJ := (hΔH₁_int s hs).1
    have h3 : Integrable (H₂ s) ℙJ := (hH₂_int s hs).1
    have h12 : Integrable (fun ω ↦ c.1 * Δ s ω + Δ s ω * H₁ s ω) ℙJ := h1.add h2
    refine ⟨h12.add h3, ?_⟩
    dsimp only [g]
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul]
  -- AEMeasurability and IntervalIntegrability of s ↦ ∫ Δ s ω ∂ℙJ and s ↦ ∫ g s ω ∂ℙJ
  have hmeas_int_of_cont : ∀ (F : ℝ → (Fin J → Vec D) → ℝ),
      ContinuousOn (Function.uncurry F) (Set.Ici 0 ×ˢ Set.univ) →
      (∀ s ω, 0 ≤ F s ω) → (∀ s ∈ Set.Icc 0 T, Integrable (F s) ℙJ) →
      ∀ t ∈ Set.Icc 0 T,
        AEMeasurable (fun s ↦ ∫ ω, F s ω ∂ℙJ) (volume.restrict (Set.Ioc 0 t)) := by
    intro F hFc hFnn hFint t ht
    let F' : ℝ × (Fin J → Vec D) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (F (max p.1 0) p.2)
    have hF'_meas : Measurable F' :=
      ((ENNReal.continuous_ofReal.comp_continuousOn hFc).comp_continuous
        ((continuous_fst.max (continuous_const (y := (0 : ℝ)))).prodMk continuous_snd)
        (fun p ↦ ⟨le_max_right p.1 0, trivial⟩)).measurable
    have hlint_meas : Measurable (fun s ↦ ∫⁻ ω, F' (s, ω) ∂ℙJ) :=
      hF'_meas.lintegral_prod_right'
    refine hlint_meas.ennreal_toReal.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have h1 : (fun ω ↦ F' (s, ω)) = fun ω ↦ ENNReal.ofReal (F s ω) := funext fun ω ↦ by
      simp [F', max_eq_left hs.1.le]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hFint s hsT) (.of_forall (hFnn s)),
      ENNReal.toReal_ofReal (integral_nonneg (hFnn s))]
  have hφ_int : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable (fun s ↦ ∫ ω, Δ s ω ∂ℙJ) volume 0 t :=
    fun t ht ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    refine Integrable.of_bound (hmeas_int_of_cont Δ hΔ_cont hΔ_nn
      (fun s hs ↦ (hΔ_int s hs).1) t ht).aestronglyMeasurable M₂ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg (hΔ_nn s))]
    exact (hΔ_int s ⟨hs.1.le, hs.2.trans ht.2⟩).2
  let Mg : ℝ := c.1 * M₂ + M₂ * (c.2.1 * (CZ1_4 + CZ1_4 ^ 2)) +
    c.2.2 * CZ2_2 * (1 + CZ1_4 + CZ1_4 ^ 2)
  have hg_Iint : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable (fun s ↦ ∫ ω, g s ω ∂ℙJ) volume 0 t :=
    fun t ht ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    refine Integrable.of_bound (hmeas_int_of_cont g hg_cont hg_nn
      (fun s hs ↦ (hg_int_eq s hs).1) t ht).aestronglyMeasurable Mg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [Real.norm_of_nonneg (integral_nonneg (hg_nn s)), (hg_int_eq s hsT).2]
    have h1 := (hΔ_int s hsT).2
    have h2 := (hΔH₁_int s hsT).2
    have h3 := (hH₂_int s hsT).2
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 hc0) h2) h3
  have hg_Iint' : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable
      (fun s ↦ c.1 * (∫ ω, Δ s ω ∂ℙJ) + (∫ ω, Δ s ω * H₁ s ω ∂ℙJ) + ∫ ω, H₂ s ω ∂ℙJ)
      volume 0 t := fun t ht ↦
    (hg_Iint t ht).congr fun s hs ↦ by
      rw [Set.uIoc_of_le ht.1] at hs
      exact (hg_int_eq s ⟨hs.1.le, hs.2.trans ht.2⟩).2
  refine ⟨hφ_int, hg_Iint', fun t ht ↦ ?_⟩
  -- Tonelli swap on ENNReal.ofReal (g (max s 0) ω)
  let G' : ℝ × (Fin J → Vec D) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (g (max p.1 0) p.2)
  have hG'_meas : Measurable G' :=
    ((ENNReal.continuous_ofReal.comp_continuousOn hg_cont).comp_continuous
      ((continuous_fst.max (continuous_const (y := (0 : ℝ)))).prodMk continuous_snd)
      (fun p ↦ ⟨le_max_right p.1 0, trivial⟩)).measurable
  have hstep1 : ENNReal.ofReal (∫ ω, Δ t ω ∂ℙJ) ≤
      ∫⁻ ω, (∫⁻ s in Set.Ioc 0 t, G' (s, ω)) ∂ℙJ := by
    rw [ofReal_integral_eq_lintegral_ofReal (hΔ_int t ht).1 (.of_forall (hΔ_nn t))]
    refine lintegral_mono fun ω ↦ ?_
    have hgω_cont : ContinuousOn (fun s ↦ g s ω) (Set.Icc 0 t) :=
      hg_cont.comp (f := fun s : ℝ ↦ (s, ω))
        (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs.1, trivial⟩
    have hgω_int : IntegrableOn (fun s ↦ g s ω) (Set.Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
        (hgω_cont.intervalIntegrable_of_Icc ht.1)
    have hpt := ENNReal.ofReal_le_ofReal (hpt_int t ht ω)
    rw [intervalIntegral.integral_of_le ht.1,
      ofReal_integral_eq_lintegral_ofReal hgω_int (.of_forall fun s ↦ hg_nn s ω)] at hpt
    refine hpt.trans_eq (setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
    simp [G', max_eq_left hs.1.le]
  have hswap : ∫⁻ ω, (∫⁻ s in Set.Ioc 0 t, G' (s, ω)) ∂ℙJ =
      ∫⁻ s in Set.Ioc 0 t, (∫⁻ ω, G' (s, ω) ∂ℙJ) :=
    lintegral_lintegral_swap (hG'_meas.comp measurable_swap).aemeasurable
  have hrhs_eq : ∫⁻ s in Set.Ioc 0 t, (∫⁻ ω, G' (s, ω) ∂ℙJ) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t,
        (c.1 * (∫ ω, Δ s ω ∂ℙJ) + (∫ ω, Δ s ω * H₁ s ω ∂ℙJ) + ∫ ω, H₂ s ω ∂ℙJ)) := by
    rw [intervalIntegral.integral_of_le ht.1,
      ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hg_Iint' t ht))
        (.of_forall fun s ↦ add_nonneg
          (add_nonneg (mul_nonneg hc0 (integral_nonneg fun ω ↦ hΔ_nn s ω))
            (integral_nonneg fun ω ↦ mul_nonneg (hΔ_nn s ω) (hH₁_nn s ω)))
          (integral_nonneg fun ω ↦ hH₂_nn s ω))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have h1 : (fun ω ↦ G' (s, ω)) = fun ω ↦ ENNReal.ofReal (g s ω) := funext fun ω ↦ by
      simp [G', max_eq_left hs.1.le]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hg_int_eq s hsT).1 (.of_forall (hg_nn s)),
      (hg_int_eq s hsT).2]
  have hle_enn := hstep1.trans_eq (hswap.trans hrhs_eq)
  have hrhs_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
      (c.1 * (∫ ω, Δ s ω ∂ℙJ) + (∫ ω, Δ s ω * H₁ s ω ∂ℙJ) + ∫ ω, H₂ s ω ∂ℙJ) :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ add_nonneg
      (add_nonneg (mul_nonneg hc0 (integral_nonneg fun ω ↦ hΔ_nn s ω))
        (integral_nonneg fun ω ↦ mul_nonneg (hΔ_nn s ω) (hH₁_nn s ω)))
      (integral_nonneg fun ω ↦ hH₂_nn s ω)
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle_enn

include hPprior hP₀ in
private lemma bootstrap_rate_step {T α ε : ℝ} (hT : 0 ≤ T) (_hα : 0 ≤ α)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hprev : ∃ A : ℝ, 0 ≤ A ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      ∫ ω : Fin J → Vec D,
        Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J,
          ‖aldiFlow Φ d m_prior P_prior s ω j -
            aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)
        ∂(piGauss m₀ P₀ J) ≤ A * (J : ℝ) ^ (-α)) :
    ∃ A' : ℝ, 0 ≤ A' ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      ∫ ω : Fin J → Vec D,
        Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J,
          ‖aldiFlow Φ d m_prior P_prior s ω j -
            aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)
        ∂(piGauss m₀ P₀ J) ≤ A' * (J : ℝ) ^ (-min (1 / 2 : ℝ) (1 / 4 + α * (1 - ε))) := by
  obtain ⟨A, hA, hA_bd⟩ := hprev
  let c := mflDiffConsts Φ d m_prior P_prior m₀ P₀ T
  obtain ⟨hc0, hc1, hc2⟩ := mflDiffConsts_nonneg Φ d m_prior hPprior m₀ hP₀ T
  let q : ℝ := 2 / ε
  have hq1 : 1 ≤ q := by
    have : 2 ≤ q := (le_div_iff₀ hε0).mpr (by linarith only [hε0, hε1])
    linarith only [this]
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨M₂, hM₂, hΔ2_bd⟩ := apriori_rms_diff_moment_bound Φ d m_prior hPprior m₀ hP₀ 2
    (by norm_num) T
  obtain ⟨CZ1_2q, hCZ1_2q, hZ1_2q⟩ := errFieldQuarter_moment_bound Φ d m_prior hPprior m₀ hP₀
    (2 * q) (by linarith only [hq1]) T
  obtain ⟨CZ1_4, hCZ1_4, hZ1_4⟩ := errFieldQuarter_moment_bound Φ d m_prior hPprior m₀ hP₀
    4 (by norm_num) T
  obtain ⟨CZ2_2, hCZ2_2, hZ2_2⟩ := errFieldHalf_moment_bound Φ d m_prior hPprior m₀ hP₀
    2 (by norm_num) T
  let CH1 : ℝ := c.2.1 * (CZ1_2q + CZ1_2q ^ 2)
  let CH2 : ℝ := c.2.2 * CZ2_2 * (1 + CZ1_4 + CZ1_4 ^ 2)
  let Bconst : ℝ := A ^ (1 - ε) * M₂ ^ ε * CH1 + CH2
  let β : ℝ := min (1 / 2 : ℝ) (1 / 4 + α * (1 - ε))
  have hBconst : 0 ≤ Bconst := by
    dsimp only [Bconst, CH1, CH2]; positivity
  refine ⟨Bconst * T * Real.exp (c.1 * T), by positivity, fun J hJ ↦ ?_⟩
  let ℙJ := piGauss m₀ P₀ J
  let Δ : ℝ → (Fin J → Vec D) → ℝ := fun s ω ↦
    Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J,
      ‖aldiFlow Φ d m_prior P_prior s ω j -
        aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)
  let H₁ : ℝ → (Fin J → Vec D) → ℝ := fun s ω ↦
    c.2.1 * (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω +
      errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2)
  let H₂ : ℝ → (Fin J → Vec D) → ℝ := fun s ω ↦
    c.2.2 * errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω *
      (1 + errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω +
        errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2)
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, Δ s ω ∂ℙJ
  obtain ⟨hφ_int, hg_int, hmain_ineq⟩ :=
    expected_rms_integral_ineq Φ d m_prior hPprior m₀ hP₀ hJ hT
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hH₁_q : ∀ s ∈ Set.Icc 0 T, MemLp (H₁ s) (ENNReal.ofReal q) ℙJ ∧
      rvLpNorm ℙJ q (H₁ s) ≤ CH1 * (J : ℝ) ^ (-1 / 4 : ℝ) := fun s hs ↦ by
    obtain ⟨h2q_lp, h2q_bd⟩ := hZ1_2q J hJ s hs
    have hq_lp : MemLp (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s) (ENNReal.ofReal q) ℙJ :=
      h2q_lp.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith only [hq0]))
    have hsq_lp : MemLp (fun ω ↦ errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2)
        (ENNReal.ofReal q) ℙJ := memLp_sq_of_memLp_two_mul hq0 h2q_lp
    have hq_le : rvLpNorm ℙJ q (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s) ≤
        CZ1_2q * (J : ℝ) ^ (-1 / 4 : ℝ) :=
      (rvLpNorm_le_of_le hq0 (by linarith only [hq0] : q ≤ 2 * q) h2q_lp).trans h2q_bd
    have hsq_le : rvLpNorm ℙJ q (fun ω ↦ errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2) ≤
        CZ1_2q ^ 2 * (J : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [rvLpNorm_sq_eq hq0]
      have h1 := pow_le_pow_left₀ (rvLpNorm_nonneg _ _ _) h2q_bd 2
      rw [mul_pow, ← Real.rpow_natCast ((J : ℝ) ^ (-1 / 4 : ℝ)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg J)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)) (sq_nonneg CZ1_2q))
    refine ⟨(hq_lp.add hsq_lp).const_mul c.2.1, ?_⟩
    dsimp only [H₁, CH1]
    rw [rvLpNorm_const_mul ℙJ hq0, abs_of_nonneg hc1]
    have hadd := (rvLpNorm_add_le hq1 hq_lp hsq_lp).trans (add_le_add hq_le hsq_le)
    calc
      c.2.1 * rvLpNorm ℙJ q (fun ω ↦ errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω +
          errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2)
          ≤ c.2.1 * (CZ1_2q * (J : ℝ) ^ (-1 / 4 : ℝ) + CZ1_2q ^ 2 * (J : ℝ) ^ (-1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hadd hc1
      _ = c.2.1 * (CZ1_2q + CZ1_2q ^ 2) * (J : ℝ) ^ (-1 / 4 : ℝ) := by ring
  have hH₂_bd : ∀ s ∈ Set.Icc 0 T, ∫ ω, H₂ s ω ∂ℙJ ≤ CH2 * (J : ℝ) ^ (-1 / 2 : ℝ) :=
    fun s hs ↦ by
    obtain ⟨hZ2_lp, hZ2_le⟩ := hZ2_2 J hJ s hs
    obtain ⟨h4_lp, h4_bd⟩ := hZ1_4 J hJ s hs
    have h2_lp : MemLp (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s) (ENNReal.ofReal 2) ℙJ :=
      h4_lp.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num))
    have hsq_lp : MemLp (fun ω ↦ errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2)
        (ENNReal.ofReal 2) ℙJ :=
      memLp_sq_of_memLp_two_mul zero_lt_two (by rwa [show (2 : ℝ) * 2 = 4 by norm_num])
    let W : (Fin J → Vec D) → ℝ := fun ω ↦
      1 + errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω +
        errFieldQuarter Φ d m_prior P_prior m₀ P₀ s ω ^ 2
    have hW_lp : MemLp W (ENNReal.ofReal 2) ℙJ := ((memLp_const 1).add h2_lp).add hsq_lp
    have hJ4 : (J : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
    have h4_le : rvLpNorm ℙJ 4 (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s) ≤ CZ1_4 :=
      h4_bd.trans (mul_le_of_le_one_right hCZ1_4 hJ4)
    have h2_le : rvLpNorm ℙJ 2 (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s) ≤ CZ1_4 :=
      (rvLpNorm_le_of_le zero_lt_two (by norm_num : (2 : ℝ) ≤ 4) h4_lp).trans h4_le
    have hW_bd : rvLpNorm ℙJ 2 W ≤ 1 + CZ1_4 + CZ1_4 ^ 2 := by
      have h1 := (rvLpNorm_add_le (by norm_num) ((memLp_const 1).add h2_lp) hsq_lp).trans
        (add_le_add (rvLpNorm_add_le (by norm_num) (memLp_const 1) h2_lp) le_rfl)
      rw [rvLpNorm_const_nonneg ℙJ zero_lt_two zero_le_one, rvLpNorm_sq_eq zero_lt_two,
        show (2 : ℝ) * 2 = 4 by norm_num] at h1
      have hsq_le : rvLpNorm ℙJ 4 (errFieldQuarter Φ d m_prior P_prior m₀ P₀ s) ^ 2 ≤ CZ1_4 ^ 2 :=
        pow_le_pow_left₀ (rvLpNorm_nonneg _ _ _) h4_le 2
      exact h1.trans (add_le_add (add_le_add le_rfl h2_le) hsq_le)
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall fun ω ↦ errFieldHalf_nonneg Φ d m_prior P_prior m₀ P₀ s ω)
      (.of_forall fun ω ↦ add_nonneg (add_nonneg zero_le_one
        (errFieldQuarter_nonneg Φ d m_prior P_prior m₀ P₀ s ω)) (sq_nonneg _))
      hZ2_lp hW_lp
    have hcs_rw : (∫ ω, errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω ^ (2 : ℝ) ∂ℙJ) ^ (1 / 2 : ℝ) *
          (∫ ω, W ω ^ (2 : ℝ) ∂ℙJ) ^ (1 / 2 : ℝ) =
        rvLpNorm ℙJ 2 (errFieldHalf Φ d m_prior P_prior m₀ P₀ s) * rvLpNorm ℙJ 2 W := by
      rw [rvLpNorm_def, rvLpNorm_def]; congr 2
      · exact integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only; rw [abs_of_nonneg (errFieldHalf_nonneg _ _ _ _ _ _ _ _)])
      · exact integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only; rw [abs_of_nonneg (add_nonneg (add_nonneg zero_le_one
            (errFieldQuarter_nonneg _ _ _ _ _ _ _ _)) (sq_nonneg _))])
    rw [hcs_rw] at hcs
    have heq : H₂ s = fun ω ↦ c.2.2 * (errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω * W ω) :=
      funext fun ω ↦ by dsimp only [H₂, W]; ring
    rw [heq, integral_const_mul]
    calc
      c.2.2 * ∫ ω, errFieldHalf Φ d m_prior P_prior m₀ P₀ s ω * W ω ∂ℙJ
          ≤ c.2.2 * (rvLpNorm ℙJ 2 (errFieldHalf Φ d m_prior P_prior m₀ P₀ s) * rvLpNorm ℙJ 2 W) :=
        mul_le_mul_of_nonneg_left hcs hc2
      _ ≤ c.2.2 * ((CZ2_2 * (J : ℝ) ^ (-1 / 2 : ℝ)) * (1 + CZ1_4 + CZ1_4 ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hZ2_le hW_bd (rvLpNorm_nonneg _ _ _) (by positivity))
          hc2
      _ = CH2 * (J : ℝ) ^ (-1 / 2 : ℝ) := by dsimp only [CH2]; ring
  have hterm_bd : ∀ s ∈ Set.Icc 0 T,
      c.1 * φ s + (∫ ω, Δ s ω * H₁ s ω ∂ℙJ) + (∫ ω, H₂ s ω ∂ℙJ) ≤
        c.1 * φ s + Bconst * (J : ℝ) ^ (-β) := fun s hs ↦ by
    obtain ⟨hΔ2_lp, hΔ2_le⟩ := hΔ2_bd J hJ s hs
    obtain ⟨hH1_lp, hH1_le⟩ := hH₁_q s hs
    have hhoeld := integral_mul_le_hoelder_bootstrap hε0 hε1
      (fun _ ↦ Real.sqrt_nonneg _)
      (fun ω ↦ mul_nonneg hc1 (add_nonneg (errFieldQuarter_nonneg _ _ _ _ _ _ _ _) (sq_nonneg _)))
      hΔ2_lp hH1_lp
    have hφ_pow : (φ s) ^ (1 - ε) ≤ A ^ (1 - ε) * (J : ℝ) ^ (-α * (1 - ε)) := by
      calc
        (φ s) ^ (1 - ε) ≤ (A * (J : ℝ) ^ (-α)) ^ (1 - ε) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.sqrt_nonneg _) (hA_bd J hJ s hs)
            (sub_pos.mpr hε1).le
        _ = A ^ (1 - ε) * ((J : ℝ) ^ (-α)) ^ (1 - ε) :=
          Real.mul_rpow hA (Real.rpow_nonneg (Nat.cast_nonneg J) _)
        _ = A ^ (1 - ε) * (J : ℝ) ^ (-α * (1 - ε)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg J)]
    have hΔ2_pow : (rvLpNorm ℙJ 2 (Δ s)) ^ ε ≤ M₂ ^ ε :=
      Real.rpow_le_rpow (rvLpNorm_nonneg _ _ _) hΔ2_le hε0.le
    have h1_bd : ∫ ω, Δ s ω * H₁ s ω ∂ℙJ ≤
        (A ^ (1 - ε) * M₂ ^ ε * CH1) * (J : ℝ) ^ (-(1 / 4 + α * (1 - ε))) := by
      calc
        ∫ ω, Δ s ω * H₁ s ω ∂ℙJ
            ≤ (φ s) ^ (1 - ε) * (rvLpNorm ℙJ 2 (Δ s)) ^ ε * rvLpNorm ℙJ q (H₁ s) := hhoeld
        _ ≤ (A ^ (1 - ε) * (J : ℝ) ^ (-α * (1 - ε))) * M₂ ^ ε *
              (CH1 * (J : ℝ) ^ (-1 / 4 : ℝ)) := by
          refine mul_le_mul (mul_le_mul hφ_pow hΔ2_pow (Real.rpow_nonneg (rvLpNorm_nonneg _ _ _) _)
            (by positivity)) hH1_le (rvLpNorm_nonneg _ _ _) (by positivity)
        _ = (A ^ (1 - ε) * M₂ ^ ε * CH1) *
              ((J : ℝ) ^ (-α * (1 - ε)) * (J : ℝ) ^ (-1 / 4 : ℝ)) := by ring
        _ = (A ^ (1 - ε) * M₂ ^ ε * CH1) * (J : ℝ) ^ (-(1 / 4 + α * (1 - ε))) := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr hJ)]
          congr 2; ring
    have hpow1 : (J : ℝ) ^ (-(1 / 4 + α * (1 - ε))) ≤ (J : ℝ) ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_le hJ1 (neg_le_neg (min_le_right _ _))
    have hpow2 : (J : ℝ) ^ (-1 / 2 : ℝ) ≤ (J : ℝ) ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_le hJ1 (by
        dsimp only [β]
        linarith only [min_le_left (1 / 2 : ℝ) (1 / 4 + α * (1 - ε))])
    have hCH1 : 0 ≤ A ^ (1 - ε) * M₂ ^ ε * CH1 := by dsimp only [CH1]; positivity
    have hCH2 : 0 ≤ CH2 := by dsimp only [CH2]; positivity
    have h1' := h1_bd.trans (mul_le_mul_of_nonneg_left hpow1 hCH1)
    have h2' := (hH₂_bd s hs).trans (mul_le_mul_of_nonneg_left hpow2 hCH2)
    calc
      c.1 * φ s + (∫ ω, Δ s ω * H₁ s ω ∂ℙJ) + ∫ ω, H₂ s ω ∂ℙJ
          ≤ c.1 * φ s + A ^ (1 - ε) * M₂ ^ ε * CH1 * (J : ℝ) ^ (-β) + CH2 * (J : ℝ) ^ (-β) :=
        add_le_add (add_le_add le_rfl h1') h2'
      _ = c.1 * φ s + Bconst * (J : ℝ) ^ (-β) := by dsimp only [Bconst]; ring
  have hgron_hyp : ∀ t ∈ Set.Icc 0 T,
      φ t ≤ c.1 * (∫ s in (0 : ℝ)..t, φ s) + (Bconst * (J : ℝ) ^ (-β)) * t := fun t ht ↦ by
    have h1 := hmain_ineq t ht
    have h2 : ∫ s in (0 : ℝ)..t, (c.1 * φ s + (∫ ω, Δ s ω * H₁ s ω ∂ℙJ) + ∫ ω, H₂ s ω ∂ℙJ) ≤
        ∫ s in (0 : ℝ)..t, (c.1 * φ s + Bconst * (J : ℝ) ^ (-β)) :=
      intervalIntegral.integral_mono_on ht.1 (hg_int t ht)
        (((hφ_int t ht).const_mul c.1).add intervalIntegrable_const)
        fun s hs ↦ hterm_bd s ⟨hs.1, hs.2.trans ht.2⟩
    have h3 : ∫ s in (0 : ℝ)..t, (c.1 * φ s + Bconst * (J : ℝ) ^ (-β)) =
        c.1 * (∫ s in (0 : ℝ)..t, φ s) + (Bconst * (J : ℝ) ^ (-β)) * t := by
      rw [intervalIntegral.integral_add ((hφ_int t ht).const_mul c.1) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        mul_comm t]
    exact h1.trans (h2.trans_eq h3)
  have hφ_le_M : ∀ t ∈ Set.Icc 0 T, φ t ≤ M₂ := fun t ht ↦ by
    obtain ⟨h2_lp, h2_le⟩ := hΔ2_bd J hJ t ht
    have h1_le := (rvLpNorm_le_of_le zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) h2_lp).trans h2_le
    have h1_eq : rvLpNorm ℙJ 1 (Δ t) = φ t := by
      rw [rvLpNorm_def, one_div_one, Real.rpow_one]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only [Δ]; rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_one])
    rwa [h1_eq] at h1_le
  intro t ht
  have hgr := integral_gronwall_le hT hc0
    (mul_nonneg hBconst (Real.rpow_nonneg (Nat.cast_nonneg J) _)) hM₂
    hφ_le_M hφ_int hgron_hyp t ht
  exact hgr.trans_eq (by ring)

end BootstrapProof

/-! ### 3. Main Mean-Field Limit Theorems (`thm:mfl_deterministic_aldi`) and Non-Vacuity -/

section MainTheorems

variable {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D)) {P_prior : Matrix (Fin D) (Fin D) ℝ}
  (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ}
  (hP₀ : P₀.PosSemidef)

include hPprior hP₀ in
/-- **Mean-field limit RMS particle convergence rate** (`thm:mfl_deterministic_aldi`,
`sec:mfl_deterministic_aldi_proof`):
`𝔼[√((1/J) ∑_j ‖θ_s^j - η_s^j‖^2)] ≤ C_T J^(-1/2)` uniformly for `J ≥ 1` and `s ∈ [0, T]`. -/
theorem meanFieldLimit_rms_rate (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      ∫ ω : Fin J → EuclideanSpace ℝ (Fin D),
          Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J,
            ‖aldiFlow Φ d m_prior P_prior s ω j -
              aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)
        ∂(Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) ≤
        C * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨0, le_rfl, fun _ _ s hs ↦ False.elim (by linarith only [hT, hs.1, hs.2])⟩
  -- Base rate α = 0 from Proposition `prop:apriori_moment_bound`
  have h0 : ∃ A : ℝ, 0 ≤ A ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      ∫ ω : Fin J → Vec D,
        Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J,
          ‖aldiFlow Φ d m_prior P_prior s ω j -
            aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)
        ∂(piGauss m₀ P₀ J) ≤ A * (J : ℝ) ^ (-(0 : ℝ)) := by
    obtain ⟨M₁, hM₁, hbd⟩ := apriori_rms_diff_moment_bound Φ d m_prior hPprior m₀ hP₀ 1 le_rfl T
    refine ⟨M₁, hM₁, fun J hJ s hs ↦ ?_⟩
    have h1 := (hbd J hJ s hs).2
    have heq : rvLpNorm (piGauss m₀ P₀ J) 1 (fun ω : Fin J → Vec D ↦
        Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J,
          ‖aldiFlow Φ d m_prior P_prior s ω j -
            aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)) =
        ∫ ω : Fin J → Vec D, Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J,
          ‖aldiFlow Φ d m_prior P_prior s ω j -
            aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)
          ∂(piGauss m₀ P₀ J) := by
      rw [rvLpNorm_def, one_div_one, Real.rpow_one]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_one])
    simpa only [neg_zero, Real.rpow_zero, mul_one] using heq ▸ h1
  -- Step 1 (α = 0, ε = 1/2): rate 1/4
  have h1 := bootstrap_rate_step Φ d m_prior hPprior m₀ hP₀ (α := 0) (ε := 1 / 2)
    hT le_rfl (by norm_num) (by norm_num) h0
  rw [show min (1 / 2 : ℝ) (1 / 4 + 0 * (1 - 1 / 2)) = 1 / 4 by norm_num] at h1
  -- Step 2 (α = 1/4, ε = 1/3): rate 5/12
  have h2 := bootstrap_rate_step Φ d m_prior hPprior m₀ hP₀ (α := 1 / 4) (ε := 1 / 3)
    hT (by norm_num) (by norm_num) (by norm_num) h1
  rw [show min (1 / 2 : ℝ) (1 / 4 + 1 / 4 * (1 - 1 / 3)) = 5 / 12 by norm_num] at h2
  -- Step 3 (α = 5/12, ε = 1/3): rate 1/2
  have h3 := bootstrap_rate_step Φ d m_prior hPprior m₀ hP₀ (α := 5 / 12) (ε := 1 / 3)
    hT (by norm_num) (by norm_num) (by norm_num) h2
  rw [show min (1 / 2 : ℝ) (1 / 4 + 5 / 12 * (1 - 1 / 3)) = 1 / 2 by norm_num,
    show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by ring] at h3
  exact h3

include hPprior hP₀ in
/-- Integrability of the $2$-Wasserstein distance between the interacting-particle empirical measure
and the mean-field empirical measure under the product Gaussian initial law. -/
theorem integrable_wassersteinEDist_aldiFlow_meanField {J : ℕ} (hJ : 0 < J) {s : ℝ} (hs : 0 ≤ s) :
    Integrable
      (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
        (TauCeti.wassersteinEDist 2
          (empMeasure (aldiFlow Φ d m_prior P_prior s ω))
          (empMeasure (fun j ↦
            aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))).toReal)
      (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) := by
  let _ : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
  have hdom : Integrable (fun ω : Fin J → Vec D ↦
      Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J,
        ‖aldiFlow Φ d m_prior P_prior s ω j -
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)) (piGauss m₀ P₀ J) := by
    rw [← memLp_one_iff_integrable]
    simpa only [ENNReal.ofReal_one] using
      memLp_rms_aldiFlow_sub_meanField (J := J) Φ d m_prior hPprior m₀ hP₀ hJ 1 hs
  have hmeas_θ : Measurable (fun ω : Fin J → Vec D ↦
      TauCeti.Probability.empiricalMeasureOfFintype (aldiFlow Φ d m_prior P_prior s ω)) :=
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
      (measurable_aldiFlow hJ Φ d m_prior hPprior hs)
  have hmeas_η : Measurable (fun ω : Fin J → Vec D ↦
      TauCeti.Probability.empiricalMeasureOfFintype
        (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))) :=
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
      (measurable_pi_iff.mpr fun j ↦
        (measurable_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s).comp (measurable_pi_apply j))
  have hmeas_w : Measurable (fun ω : Fin J → Vec D ↦
      (TauCeti.wassersteinEDist 2
        (empMeasure (aldiFlow Φ d m_prior P_prior s ω))
        (empMeasure (fun j ↦
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))).toReal) := by
    have heq : ∀ θ : Fin J → Vec D,
        empMeasure θ = (TauCeti.Probability.empiricalMeasureOfFintype θ : Measure (Vec D)) :=
      fun θ ↦ by
      rw [empMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
        TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
    simp_rw [heq]
    exact ((TauCeti.measurable_wassersteinEDist 2).comp (hmeas_θ.prodMk hmeas_η)).ennreal_toReal
  refine hdom.mono' hmeas_w.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact toReal_wassersteinEDist_empMeasure_le hJ _ _

include hPprior hP₀ in
/-- **Theorem 3.1** (`thm:mfl_deterministic_aldi`): Mean-field limit for the deterministic
second-order affine invariant interacting particle system (`equ:aldiode`), with uniform
$O(J^{-1/2})$ expected $2$-Wasserstein rate between the interacting-particle and mean-field
empirical measures on `[0, T]`. -/
theorem theorem_mfl_deterministic_aldi (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      Integrable
        (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
          (TauCeti.wassersteinEDist 2
            (empMeasure (aldiFlow Φ d m_prior P_prior s ω))
            (empMeasure (fun j ↦
              aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))).toReal)
        (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) ∧
      (∫ ω : Fin J → EuclideanSpace ℝ (Fin D),
          (TauCeti.wassersteinEDist 2
            (empMeasure (aldiFlow Φ d m_prior P_prior s ω))
            (empMeasure (fun j ↦
              aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))).toReal
        ∂(Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀)) ≤
        C * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, hrate⟩ := meanFieldLimit_rms_rate Φ d m_prior hPprior m₀ hP₀ T
  refine ⟨C, hC, fun J hJ s hs ↦ ?_⟩
  have hint_w := integrable_wassersteinEDist_aldiFlow_meanField Φ d m_prior hPprior m₀ hP₀ hJ hs.1
  have hint_Δ : Integrable (fun ω : Fin J → Vec D ↦
      Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J,
        ‖aldiFlow Φ d m_prior P_prior s ω j -
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)) (piGauss m₀ P₀ J) := by
    rw [← memLp_one_iff_integrable]
    simpa only [ENNReal.ofReal_one] using
      memLp_rms_aldiFlow_sub_meanField (J := J) Φ d m_prior hPprior m₀ hP₀ hJ 1 hs.1
  refine ⟨hint_w, (integral_mono hint_w hint_Δ fun ω ↦
    toReal_wassersteinEDist_empMeasure_le hJ _ _).trans (hrate J hJ s hs)⟩

/-- Joint non-vacuity witness for **Theorem 3.1** (`thm:mfl_deterministic_aldi`) and the weak
continuity equation (`isContinuityEquation_meanFieldMeasure`) on a non-degenerate `2 × 2` model
with `Φ = 1`, nonzero target vector `d`, `P_prior = 1`, `P₀ = 1`, and `T = 1`. -/
theorem theorem_mfl_deterministic_aldi_nonvacuous :
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let m_prior : EuclideanSpace ℝ (Fin 2) := 0
    let P_prior : Matrix (Fin 2) (Fin 2) ℝ := 1
    let m₀ : EuclideanSpace ℝ (Fin 2) := 0
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    d ≠ 0 ∧ P_prior.PosDef ∧ P₀.PosSemidef ∧
    TauCeti.IsContinuityEquation (meanFieldMeasure Φ d m_prior P_prior m₀ P₀)
      (fun s x ↦ aldiDrift Φ d m_prior P_prior
        (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) x) 0 1 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Integrable
        (fun ω : Fin J → EuclideanSpace ℝ (Fin 2) ↦
          (TauCeti.wassersteinEDist 2
            (empMeasure (aldiFlow Φ d m_prior P_prior s ω))
            (empMeasure (fun j ↦
              aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))).toReal)
        (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) ∧
      (∫ ω : Fin J → EuclideanSpace ℝ (Fin 2),
          (TauCeti.wassersteinEDist 2
            (empMeasure (aldiFlow Φ d m_prior P_prior s ω))
            (empMeasure (fun j ↦
              aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))).toReal
        ∂(Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀)) ≤
        C * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let m_prior : EuclideanSpace ℝ (Fin 2) := 0
  let P_prior : Matrix (Fin 2) (Fin 2) ℝ := 1
  let m₀ : EuclideanSpace ℝ (Fin 2) := 0
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hd : d ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [d] at h0
  have hPp : P_prior.PosDef := Matrix.PosDef.one
  have hP0 : P₀.PosSemidef := Matrix.PosSemidef.one
  exact ⟨hd, hPp, hP0,
    isContinuityEquation_meanFieldMeasure Φ d m_prior hPp m₀ hP0 0 1 le_rfl zero_le_one,
    theorem_mfl_deterministic_aldi Φ d m_prior hPp m₀ hP0 1⟩

end MainTheorems

end Papers.arxiv_2309_04742
