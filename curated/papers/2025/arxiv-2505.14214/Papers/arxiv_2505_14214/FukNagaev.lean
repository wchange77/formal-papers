module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Nicole Mücke, Dimitri
   Meunier, Arthur Gretton, "Regularized least squares learning with heavy-tailed noise is
   minimax optimal", arXiv:2505.14214 (v1), https://arxiv.org/abs/2505.14214. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.HilbertPinelis
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2505_14214.MiscInequalities

/-!
# Hilbert-Space Fuk–Nagaev Concentration Inequality

This module formalizes Section 5 (`\label{sec:fuk-nagaev}`, `content.tex:1029–1165`) and
Appendix C.3 (`\label{sec:exponential_moment_bound}`, `\label{sec:fn_core_proof}`,
`\label{sec:chernoff_optimization}`, `appendix.tex:1108–1926`) of Mattes Mollenhauer, Nicole
Mücke, Dimitri Meunier, and Arthur Gretton, *"Regularized least squares learning with heavy-tailed
noise is minimax optimal"*, `arXiv:2505.14214v1`.

## Main Declarations

- `expMomentC2`, `expMomentCq`, `expMomentC2_pos`, `expMomentCq_pos`,
  `hilbert_exp_moment_cosh_le`: exponential-moment `cosh` bound for independent bounded zero-mean
  sums in a separable real Hilbert space.
- `fukNagaevC1`, `fukNagaevC2`, `one_le_fukNagaevC1`, `fukNagaevC1_pos`, `fukNagaevC2_pos`,
  `chernoff_opt_bound`, `hilbert_fukNagaev_sum_tail`: Chernoff-bound optimization and Hilbert-space
  Fuk–Nagaev tail inequality for sums of independent random vectors.
- `hilbert_fukNagaev_tail_ge`, `hilbert_fukNagaev_tail`: empirical-average Fuk–Nagaev tail
  inequalities (non-strict and strict threshold forms).
- `hilbert_fukNagaev_confidence`, `hilbert_fukNagaev_confidence_of_nonneg`: high-probability
  confidence bounds in the polynomial and subgaussian regimes.

## Source Correspondence (`arXiv:2505.14214v1`)

- `\label{lem:exponential_moments}` (`appendix.tex:1123–1341`): `expMomentC2`, `expMomentCq`,
  `hilbert_exp_moment_cosh_le`.
- `\label{sec:fn_core_proof}` and `\label{eq:fn_modified_proof}` (`appendix.tex:1346–1570`),
  `\label{sec:chernoff_optimization}` and `\label{eq:final_bound}` (`appendix.tex:1576–1925`):
  `fukNagaevC1`, `fukNagaevC2`, `chernoff_opt_bound`, `hilbert_fukNagaev_sum_tail`.
- `\label{prop:fn_modified}` and `\label{eq:fn_modified}` (`content.tex:1045–1071`), together with
  the normalization `1 ≤ c₁` (`content.tex:1073–1076`): `one_le_fukNagaevC1`,
  `hilbert_fukNagaev_tail_ge`, `hilbert_fukNagaev_tail`.
- `\label{cor:confidence_bound}` and `\label{eq:fn_confidence}` (`content.tex:1126–1140`):
  `hilbert_fukNagaev_confidence`, `hilbert_fukNagaev_confidence_of_nonneg`.

Source discrepancies: None. All declarations are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_14214

open MeasureTheory ProbabilityTheory Finset Filter Set
open TopologicalSpace (SeparableSpace)
open scoped RealInnerProductSpace Topology ENNReal

/-! ### 1. Exponential Moment Bound in Separable Real Hilbert Spaces -/

section ExponentialMoment

/-- Explicit quadratic constant `c̃₂(q)` in the Hilbert-space exponential-moment bound. -/
noncomputable def expMomentC2 (q : ℕ) : ℝ :=
  1 / 2 + ∑ j ∈ Finset.Ico 3 q, (((q : ℝ) - (j : ℝ)) / ((q : ℝ) - 2)) / (j.factorial : ℝ)

/-- Explicit `q`-th-order constant `c̃_q(q)` in the Hilbert-space exponential-moment bound. -/
noncomputable def expMomentCq (q : ℕ) : ℝ :=
  (1 : ℝ) / (q.factorial : ℝ) +
    ∑ j ∈ Finset.Ico 3 q, (((j : ℝ) - 2) / ((q : ℝ) - 2)) / (j.factorial : ℝ)

theorem expMomentC2_def (q : ℕ) :
    expMomentC2 q =
      1 / 2 + ∑ j ∈ Finset.Ico 3 q,
        (((q : ℝ) - (j : ℝ)) / ((q : ℝ) - 2)) / (j.factorial : ℝ) := by
  rfl

theorem expMomentCq_def (q : ℕ) :
    expMomentCq q =
      (1 : ℝ) / (q.factorial : ℝ) +
        ∑ j ∈ Finset.Ico 3 q, (((j : ℝ) - 2) / ((q : ℝ) - 2)) / (j.factorial : ℝ) := by
  rfl

/-- Strict positivity of `expMomentC2 q` for every `q : ℕ`. -/
theorem expMomentC2_pos (q : ℕ) : 0 < expMomentC2 q := by
  rw [expMomentC2_def]
  have hsum : 0 ≤ ∑ j ∈ Finset.Ico 3 q,
      (((q : ℝ) - (j : ℝ)) / ((q : ℝ) - 2)) / (j.factorial : ℝ) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by
      have : (3 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_le_of_lt hj.1 hj.2)
      linarith
    have hqj : (0 : ℝ) ≤ (q : ℝ) - (j : ℝ) := by
      have : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast hj.2.le
      linarith
    have hfac : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (div_nonneg hqj hq2.le) hfac
  linarith

/-- Strict positivity of `expMomentCq q` for every `q : ℕ`. -/
theorem expMomentCq_pos (q : ℕ) : 0 < expMomentCq q := by
  rw [expMomentCq_def]
  have h1 : (0 : ℝ) < (1 : ℝ) / (q.factorial : ℝ) :=
    div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.factorial_pos q))
  have hsum : 0 ≤ ∑ j ∈ Finset.Ico 3 q,
      (((j : ℝ) - 2) / ((q : ℝ) - 2)) / (j.factorial : ℝ) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hj2 : (0 : ℝ) ≤ (j : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      linarith
    have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by
      have : (3 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_le_of_lt hj.1 hj.2)
      linarith
    have hfac : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (div_nonneg hj2 hq2.le) hfac
  linarith

/-- Elementary factorial supermultiplicativity `q! * k! ≤ (q + k)!`. -/
private lemma factorial_mul_factorial_le_add (q k : ℕ) :
    q.factorial * k.factorial ≤ (q + k).factorial := by
  have hch : 1 ≤ (q + k).choose q :=
    Nat.choose_pos (Nat.le_add_right q k)
  have heq : (q + k).choose q * (q.factorial * k.factorial) = (q + k).factorial := by
    simpa [Nat.add_sub_cancel_left, mul_assoc] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right q k)
  calc
    q.factorial * k.factorial = 1 * (q.factorial * k.factorial) := (one_mul _).symm
    _ ≤ (q + k).choose q * (q.factorial * k.factorial) := Nat.mul_le_mul_right _ hch
    _ = (q + k).factorial := heq

/-- Pointwise Taylor-series upper bound for `exp x - 1 - x` on `[0, M]` splitting at order `q ≥ 3`
via Rio's moment interpolation for `3 ≤ j < q` and factorial comparison for `j ≥ q`. -/
private lemma exp_sub_one_sub_le_expMoment {q : ℕ} (hq : 3 ≤ q) {x M : ℝ}
    (hx0 : 0 ≤ x) (hM0 : 0 ≤ M) (hxM : x ≤ M) :
    Real.exp x - 1 - x ≤ expMomentC2 q * x ^ 2 + expMomentCq q * x ^ q * Real.exp M := by
  have hexpM_ge1 : (1 : ℝ) ≤ Real.exp M := Real.one_le_exp hM0
  have hexp_sum : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have htail_hasSum :
      HasSum (fun k : ℕ ↦ x ^ (k + q) / ((k + q).factorial : ℝ))
        (Real.exp x - ∑ j ∈ Finset.range q, x ^ j / (j.factorial : ℝ)) :=
    (hasSum_nat_add_iff' q).2 hexp_sum
  have hsplit_range :
      ∑ j ∈ Finset.range q, x ^ j / (j.factorial : ℝ) =
        1 + x + x ^ 2 / 2 + ∑ j ∈ Finset.Ico 3 q, x ^ j / (j.factorial : ℝ) := by
    have hIco : ∑ j ∈ Finset.range 3, x ^ j / (j.factorial : ℝ) +
        ∑ j ∈ Finset.Ico 3 q, x ^ j / (j.factorial : ℝ) =
        ∑ j ∈ Finset.range q, x ^ j / (j.factorial : ℝ) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact Finset.sum_Ico_consecutive (f := fun j : ℕ ↦ x ^ j / (j.factorial : ℝ))
        (Nat.zero_le 3) hq
    rw [← hIco]
    simp [Finset.sum_range_succ, Nat.factorial]
  have hdecomp : Real.exp x - 1 - x =
      x ^ 2 / 2 + (∑ j ∈ Finset.Ico 3 q, x ^ j / (j.factorial : ℝ)) +
        ∑' k : ℕ, x ^ (k + q) / ((k + q).factorial : ℝ) := by
    have htsum := htail_hasSum.tsum_eq
    linarith [hsplit_range]
  have hmid : ∑ j ∈ Finset.Ico 3 q, x ^ j / (j.factorial : ℝ) ≤
      (∑ j ∈ Finset.Ico 3 q, (((q : ℝ) - (j : ℝ)) / ((q : ℝ) - 2)) / (j.factorial : ℝ)) * x ^ 2 +
      (∑ j ∈ Finset.Ico 3 q, (((j : ℝ) - 2) / ((q : ℝ) - 2)) / (j.factorial : ℝ)) *
        x ^ q * Real.exp M := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hq2 : (2 : ℝ) < (q : ℝ) := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := sub_pos.mpr hq2
    have hj_mem : (j : ℝ) ∈ Set.Icc (2 : ℝ) (q : ℝ) := by
      refine ⟨?_, ?_⟩
      · have : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
        linarith
      · exact_mod_cast hj.2.le
    have hinterp := moment_interp_le_nonneg hq2 hj_mem zero_lt_one hx0
    rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one,
      Real.rpow_natCast, Real.rpow_natCast] at hinterp
    have hxj : x ^ j ≤ (((j : ℝ) - 2) / ((q : ℝ) - 2)) * x ^ q +
        (((q : ℝ) - (j : ℝ)) / ((q : ℝ) - 2)) * x ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right hinterp hq2_pos.le
      rw [mul_div_cancel_left₀ _ hq2_pos.ne'] at hdiv
      exact hdiv.trans_eq (by ring)
    have hj2_nonneg : (0 : ℝ) ≤ (j : ℝ) - 2 := by linarith [hj_mem.1]
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hxq_le : (((j : ℝ) - 2) / ((q : ℝ) - 2)) * x ^ q ≤
        (((j : ℝ) - 2) / ((q : ℝ) - 2)) * x ^ q * Real.exp M :=
      le_mul_of_one_le_right (mul_nonneg (div_nonneg hj2_nonneg hq2_pos.le) (pow_nonneg hx0 q))
        hexpM_ge1
    have hdiv2 := div_le_div_of_nonneg_right (hxj.trans (add_le_add_left hxq_le _)) hfac_pos.le
    exact hdiv2.trans_eq (by ring)
  have htail : ∑' k : ℕ, x ^ (k + q) / ((k + q).factorial : ℝ) ≤
      ((1 : ℝ) / (q.factorial : ℝ)) * x ^ q * Real.exp M := by
    have hM_sum : HasSum (fun k : ℕ ↦ M ^ k / (k.factorial : ℝ)) (Real.exp M) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp M
    have hM_scaled : HasSum (fun k : ℕ ↦ (x ^ q / (q.factorial : ℝ)) * (M ^ k / (k.factorial : ℝ)))
        ((x ^ q / (q.factorial : ℝ)) * Real.exp M) := hM_sum.mul_left _
    have hterm : ∀ k : ℕ, x ^ (k + q) / ((k + q).factorial : ℝ) ≤
        (x ^ q / (q.factorial : ℝ)) * (M ^ k / (k.factorial : ℝ)) := by
      intro k
      have hfac_le : ((q.factorial : ℝ) * (k.factorial : ℝ)) ≤ ((k + q).factorial : ℝ) := by
        rw [add_comm k q]
        exact_mod_cast factorial_mul_factorial_le_add q k
      have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) * (k.factorial : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos q)) (Nat.cast_pos.mpr (Nat.factorial_pos k))
      have hpow_le : x ^ (k + q) ≤ x ^ q * M ^ k := by
        rw [add_comm k q, pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxM k) (pow_nonneg hx0 q)
      calc
        x ^ (k + q) / ((k + q).factorial : ℝ)
            ≤ (x ^ q * M ^ k) / ((k + q).factorial : ℝ) :=
              div_le_div_of_nonneg_right hpow_le (Nat.cast_nonneg _)
        _ ≤ (x ^ q * M ^ k) / ((q.factorial : ℝ) * (k.factorial : ℝ)) :=
              div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hx0 q) (pow_nonneg hM0 k))
                hfac_pos hfac_le
        _ = (x ^ q / (q.factorial : ℝ)) * (M ^ k / (k.factorial : ℝ)) := by ring
    have hle := htail_hasSum.summable.tsum_le_tsum hterm hM_scaled.summable
    rw [hM_scaled.tsum_eq] at hle
    exact hle.trans_eq (by ring)
  rw [hdecomp, expMomentC2_def, expMomentCq_def]
  linarith

/-- **Hilbert-space exponential-moment bound** for sums of independent zero-mean bounded random
vectors: if `ξ : Fin n → Ω → H` are mutually independent a.e.-measurable centered random vectors
in a separable real Hilbert space with `‖ξ i‖ ≤ L` a.s. (`0 < L`), `∑ i, ∫ ‖ξ i‖ ^ 2 ∂P ≤ B ^ 2`,
and `∑ i, ∫ ‖ξ i‖ ^ q ∂P ≤ A` for `3 ≤ q`, then for every `0 < h`,
`∫ ω, cosh (h * ‖∑ i, ξ i ω‖) ∂P ≤ exp (expMomentC2 q * h ^ 2 * B ^ 2 +`
`  expMomentCq q * A * h ^ q * exp (h * L))`. -/
theorem hilbert_exp_moment_cosh_le {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {n q : ℕ} (hq : 3 ≤ q) {ξ : Fin n → Ω → H} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, AEMeasurable (ξ i) P) (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    {L B A h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ L)
    (h_sq : ∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ B ^ 2)
    (h_q : ∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ q ∂P ≤ A) :
    ∫ ω, Real.cosh (h * ‖∑ i : Fin n, ξ i ω‖) ∂P ≤
      Real.exp (expMomentC2 q * h ^ 2 * B ^ 2 +
        expMomentCq q * A * h ^ q * Real.exp (h * L)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  refine (h_indep.integral_cosh_mul_norm_sum_le_exp_sum h_meas (s := Finset.univ)
    (fun i _ ↦ h_mean i) (fun i _ ↦ h_bound i) hh.le).trans ?_
  rw [Real.exp_le_exp]
  have hterm : ∀ i : Fin n,
      ∫ ω, (Real.exp (h * ‖ξ i ω‖) - 1 - h * ‖ξ i ω‖) ∂P ≤
        (expMomentC2 q * h ^ 2) * (∫ ω, ‖ξ i ω‖ ^ 2 ∂P) +
        (expMomentCq q * h ^ q * Real.exp (h * L)) * (∫ ω, ‖ξ i ω‖ ^ q ∂P) := by
    intro i
    have hξ_asm : AEStronglyMeasurable (ξ i) P := (h_meas i).aestronglyMeasurable
    have h_int_lhs : Integrable (fun ω ↦ Real.exp (h * ‖ξ i ω‖) - 1 - h * ‖ξ i ω‖) P := by
      have hcont : Continuous (fun z : H ↦ Real.exp (h * ‖z‖) - 1 - h * ‖z‖) := by fun_prop
      refine Integrable.of_bound (hcont.comp_aestronglyMeasurable hξ_asm)
        (Real.exp (h * L) + 1 + h * L) ?_
      filter_upwards [h_bound i] with ω hω
      have h1 : Real.exp (h * ‖ξ i ω‖) ≤ Real.exp (h * L) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hh.le)
      have h2 : 0 ≤ h * ‖ξ i ω‖ := mul_nonneg hh.le (norm_nonneg _)
      have h3 : h * ‖ξ i ω‖ ≤ h * L := mul_le_mul_of_nonneg_left hω hh.le
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [Real.exp_pos (h * ‖ξ i ω‖)]
      · linarith
    have h_int_pow : ∀ k : ℕ, Integrable (fun ω ↦ ‖ξ i ω‖ ^ k) P := fun k ↦ by
      refine Integrable.of_bound (hξ_asm.norm.pow k) (L ^ k) ?_
      filter_upwards [h_bound i] with ω hω
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
      exact pow_le_pow_left₀ (norm_nonneg _) hω k
    have h_int_rhs : Integrable (fun ω ↦
        (expMomentC2 q * h ^ 2) * ‖ξ i ω‖ ^ 2 +
        (expMomentCq q * h ^ q * Real.exp (h * L)) * ‖ξ i ω‖ ^ q) P :=
      ((h_int_pow 2).const_mul _).add ((h_int_pow q).const_mul _)
    calc
      ∫ ω, (Real.exp (h * ‖ξ i ω‖) - 1 - h * ‖ξ i ω‖) ∂P
          ≤ ∫ ω, ((expMomentC2 q * h ^ 2) * ‖ξ i ω‖ ^ 2 +
              (expMomentCq q * h ^ q * Real.exp (h * L)) * ‖ξ i ω‖ ^ q) ∂P := by
            refine integral_mono_ae h_int_lhs h_int_rhs ?_
            filter_upwards [h_bound i] with ω hω
            have hpt := exp_sub_one_sub_le_expMoment hq
              (mul_nonneg hh.le (norm_nonneg (ξ i ω)))
              (mul_nonneg hh.le hL.le)
              (mul_le_mul_of_nonneg_left hω hh.le)
            rw [mul_pow, mul_pow] at hpt
            exact hpt.trans_eq (by ring)
      _ = (expMomentC2 q * h ^ 2) * (∫ ω, ‖ξ i ω‖ ^ 2 ∂P) +
          (expMomentCq q * h ^ q * Real.exp (h * L)) * (∫ ω, ‖ξ i ω‖ ^ q ∂P) := by
            rw [integral_add ((h_int_pow 2).const_mul _) ((h_int_pow q).const_mul _),
              integral_const_mul, integral_const_mul]
  calc
    ∑ i : Fin n, ∫ ω, (Real.exp (h * ‖ξ i ω‖) - 1 - h * ‖ξ i ω‖) ∂P
        ≤ ∑ i : Fin n, ((expMomentC2 q * h ^ 2) * (∫ ω, ‖ξ i ω‖ ^ 2 ∂P) +
            (expMomentCq q * h ^ q * Real.exp (h * L)) * (∫ ω, ‖ξ i ω‖ ^ q ∂P)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (expMomentC2 q * h ^ 2) * (∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P) +
        (expMomentCq q * h ^ q * Real.exp (h * L)) * (∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ q ∂P) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (expMomentC2 q * h ^ 2) * B ^ 2 +
        (expMomentCq q * h ^ q * Real.exp (h * L)) * A := by
          have hc2 : 0 ≤ expMomentC2 q * h ^ 2 := mul_nonneg (expMomentC2_pos q).le (sq_nonneg h)
          have hcq : 0 ≤ expMomentCq q * h ^ q * Real.exp (h * L) :=
            mul_nonneg (mul_nonneg (expMomentCq_pos q).le (pow_nonneg hh.le q))
              (Real.exp_pos _).le
          exact add_le_add (mul_le_mul_of_nonneg_left h_sq hc2)
            (mul_le_mul_of_nonneg_left h_q hcq)
    _ = expMomentC2 q * h ^ 2 * B ^ 2 +
        expMomentCq q * A * h ^ q * Real.exp (h * L) := by ring

end ExponentialMoment

/-! ### 2. Chernoff Optimization and Core Hilbert-Space Fuk–Nagaev Inequality -/

section CoreFukNagaev

/-- Explicit `q`-dependent prefactor `c₁` in the Hilbert-space Fuk–Nagaev inequality. -/
noncomputable def fukNagaevC1 (q : ℕ) : ℝ :=
  (2 : ℝ) ^ (q + 1) *
    ((12 : ℝ) ^ q + Real.exp (expMomentCq q * Real.exp (-(q : ℝ)) * (6 * (q : ℝ)) ^ q))

/-- Explicit `q`-dependent subgaussian rate constant `c₂` in the Hilbert-space Fuk–Nagaev
inequality. -/
noncomputable def fukNagaevC2 (q : ℕ) : ℝ :=
  1 / (96 * expMomentC2 q)

theorem fukNagaevC1_def (q : ℕ) :
    fukNagaevC1 q =
      (2 : ℝ) ^ (q + 1) *
        ((12 : ℝ) ^ q + Real.exp (expMomentCq q * Real.exp (-(q : ℝ)) * (6 * (q : ℝ)) ^ q)) := by
  rfl

theorem fukNagaevC2_def (q : ℕ) :
    fukNagaevC2 q = 1 / (96 * expMomentC2 q) := by
  rfl

/-- Normalization lower bound `1 ≤ fukNagaevC1 q`. -/
theorem one_le_fukNagaevC1 (q : ℕ) : 1 ≤ fukNagaevC1 q := by
  rw [fukNagaevC1_def]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q + 1) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (12 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) < Real.exp (expMomentCq q * Real.exp (-(q : ℝ)) * (6 * (q : ℝ)) ^ q) :=
    Real.exp_pos _
  nlinarith

/-- Strict positivity of `fukNagaevC1 q`. -/
theorem fukNagaevC1_pos (q : ℕ) : 0 < fukNagaevC1 q :=
  lt_of_lt_of_le zero_lt_one (one_le_fukNagaevC1 q)

/-- Strict positivity of `fukNagaevC2 q`. -/
theorem fukNagaevC2_pos (q : ℕ) : 0 < fukNagaevC2 q := by
  rw [fukNagaevC2_def]
  exact div_pos zero_lt_one (mul_pos (by norm_num) (expMomentC2_pos q))

/-- Shared `q`-th-order exponent bound using `polylog_rpow_le` for `0 ≤ u ≤ 3 * log (1 / Δ)`. -/
private lemma chernoff_third_term_le {q : ℕ} (hq : 3 ≤ q) {Δ u : ℝ}
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hu0 : 0 ≤ u) (hu : u ≤ 3 * Real.log (1 / Δ)) :
    expMomentCq q * Δ * u ^ q * Real.exp (2 * ((1 : ℝ) / 12) * u) ≤
      expMomentCq q * Real.exp (-(q : ℝ)) * (6 * (q : ℝ)) ^ q := by
  have hlog_pos : 0 < Real.log (1 / Δ) := Real.log_pos (one_lt_one_div hΔ.1 hΔ.2)
  have h2Λu : 2 * ((1 : ℝ) / 12) * u ≤ (1 / 2 : ℝ) * Real.log (1 / Δ) := by linarith
  have hexp_le : Real.exp (2 * ((1 : ℝ) / 12) * u) ≤ Δ ^ (-(1 / 2 : ℝ)) := by
    refine (Real.exp_le_exp.mpr h2Λu).trans_eq ?_
    rw [one_div Δ, Real.log_inv, Real.rpow_def_of_pos hΔ.1]
    congr 1; ring
  have hΔ_mul : Δ * Real.exp (2 * ((1 : ℝ) / 12) * u) ≤ Δ ^ (1 / 2 : ℝ) := by
    calc
      Δ * Real.exp (2 * ((1 : ℝ) / 12) * u) ≤ Δ * Δ ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_le hΔ.1.le
      _ = Δ ^ (1 : ℝ) * Δ ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = Δ ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hΔ.1 _ _).symm
      _ = Δ ^ (1 / 2 : ℝ) := by norm_num
  have huq : u ^ q ≤ (3 : ℝ) ^ q * Real.log (1 / Δ) ^ (q : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ hu0 hu q
  have hpoly := polylog_rpow_le (s := (1 / 2 : ℝ)) (q := (q : ℝ)) (by norm_num)
    (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hq)) hΔ
  have hq_eq : ((q : ℝ) / (1 / 2 : ℝ)) ^ (q : ℝ) = (2 * (q : ℝ)) ^ q := by
    rw [Real.rpow_natCast]; congr 1; ring
  rw [hq_eq] at hpoly
  have hcq : 0 ≤ expMomentCq q := (expMomentCq_pos q).le
  calc
    expMomentCq q * Δ * u ^ q * Real.exp (2 * ((1 : ℝ) / 12) * u)
        = expMomentCq q * u ^ q * (Δ * Real.exp (2 * ((1 : ℝ) / 12) * u)) := by ring
    _ ≤ expMomentCq q * ((3 : ℝ) ^ q * Real.log (1 / Δ) ^ (q : ℝ)) * Δ ^ (1 / 2 : ℝ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left huq hcq) hΔ_mul
            (mul_nonneg hΔ.1.le (Real.exp_pos _).le)
            (mul_nonneg hcq (mul_nonneg (pow_nonneg (by norm_num) q)
              (Real.rpow_nonneg hlog_pos.le _)))
    _ = expMomentCq q * (3 : ℝ) ^ q * (Real.log (1 / Δ) ^ (q : ℝ) * Δ ^ (1 / 2 : ℝ)) := by ring
    _ ≤ expMomentCq q * (3 : ℝ) ^ q * (Real.exp (-(q : ℝ)) * (2 * (q : ℝ)) ^ q) :=
          mul_le_mul_of_nonneg_left hpoly (mul_nonneg hcq (pow_nonneg (by norm_num) q))
    _ = expMomentCq q * Real.exp (-(q : ℝ)) * (6 * (q : ℝ)) ^ q := by
          have h6 : (3 : ℝ) ^ q * (2 * (q : ℝ)) ^ q = (6 * (q : ℝ)) ^ q := by
            rw [← mul_pow]; congr 1; ring
          calc
            expMomentCq q * (3 : ℝ) ^ q * (Real.exp (-(q : ℝ)) * (2 * (q : ℝ)) ^ q)
                = expMomentCq q * Real.exp (-(q : ℝ)) * ((3 : ℝ) ^ q * (2 * (q : ℝ)) ^ q) := by
                  ring
            _ = expMomentCq q * Real.exp (-(q : ℝ)) * (6 * (q : ℝ)) ^ q := by rw [h6]

/-- Core Chernoff optimization bound with factor `2 * h * L` in the exponential remainder and
prefactor `12 ^ q + exp (K_q)`. -/
private lemma chernoff_opt_bound_core {q : ℕ} (hq : 3 ≤ q) {A B t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : 0 < t) :
    ∃ L > 0, ∃ h > 0,
      A / L ^ q +
        Real.exp (-h * t * B + h * A / L ^ (q - 1) +
          expMomentC2 q * h ^ 2 * B ^ 2 +
          expMomentCq q * A * h ^ q * Real.exp (2 * h * L)) ≤
        ((12 : ℝ) ^ q + Real.exp (expMomentCq q * Real.exp (-(q : ℝ)) * (6 * (q : ℝ)) ^ q)) *
          (A / (B ^ q * t ^ q) + Real.exp (-fukNagaevC2 q * t ^ 2)) := by
  let c₂ : ℝ := expMomentC2 q
  let c_q : ℝ := expMomentCq q
  let K : ℝ := c_q * Real.exp (-(q : ℝ)) * (6 * (q : ℝ)) ^ q
  let C : ℝ := (12 : ℝ) ^ q + Real.exp K
  let Λ : ℝ := 1 / 12
  let Δ : ℝ := A / (B ^ q * t ^ q)
  have hc₂ : 0 < c₂ := expMomentC2_pos q
  have hΛ : 0 < Λ := by norm_num [Λ]
  have hΔ_pos : 0 < Δ := by positivity
  have hq1 : 1 ≤ q := le_trans (by decide) hq
  have hq_succ : q - 1 + 1 = q := Nat.sub_add_cancel hq1
  by_cases hlarge : Λ ^ (q - 1) / 2 ≤ Δ
  · let L : ℝ := t * B
    have hL : 0 < L := mul_pos ht hB
    let g : ℝ → ℝ := fun h ↦
      -h * t * B + h * A / L ^ (q - 1) + c₂ * h ^ 2 * B ^ 2 +
        c_q * A * h ^ q * Real.exp (2 * h * L)
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hg0 : g 0 = 0 := by
      have hq_ne : q ≠ 0 := by omega
      simp [g, zero_pow hq_ne]
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hev : ∀ᶠ h in 𝓝 (0 : ℝ), g h < Real.log 2 :=
      hg_cont.continuousAt.eventually (Iio_mem_nhds (hg0.symm ▸ hlog2))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    refine ⟨L, hL, ε / 2, half_pos hε, ?_⟩
    have hg_lt : g (ε / 2) < Real.log 2 := by
      apply hball
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hexp_le2 : Real.exp (g (ε / 2)) ≤ 2 := by
      calc
        Real.exp (g (ε / 2)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hg_lt.le
        _ = 2 := Real.exp_log zero_lt_two
    have hALq : A / L ^ q = Δ := by
      dsimp [L, Δ]; rw [mul_pow, mul_comm (t ^ q)]
    have h2_le : (2 : ℝ) ≤ 4 * (12 : ℝ) ^ (q - 1) * Δ := by
      have hΛ_eq : Λ ^ (q - 1) = ((12 : ℝ) ^ (q - 1))⁻¹ := by
        dsimp [Λ]; rw [one_div, inv_pow]
      rw [hΛ_eq, div_eq_mul_inv] at hlarge
      have h12 : (0 : ℝ) < (12 : ℝ) ^ (q - 1) := by positivity
      have h1 : (1 : ℝ) ≤ 2 * (12 : ℝ) ^ (q - 1) * Δ := by
        have hmul := mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ 2 * (12 : ℝ) ^ (q - 1))
        have hsimp : 2 * (12 : ℝ) ^ (q - 1) * (((12 : ℝ) ^ (q - 1))⁻¹ * (2 : ℝ)⁻¹) = 1 := by
          field_simp [h12.ne']
        linarith
      linarith
    have hcoef_le : 1 + 4 * (12 : ℝ) ^ (q - 1) ≤ (12 : ℝ) ^ q := by
      have h12_ge1 : (1 : ℝ) ≤ (12 : ℝ) ^ (q - 1) := one_le_pow₀ (by norm_num)
      have h12_q : (12 : ℝ) ^ q = 12 * (12 : ℝ) ^ (q - 1) := by
        conv_lhs => rw [← hq_succ, pow_succ, mul_comm]
      linarith
    have hC_pos : 0 ≤ C := by positivity
    calc
      A / L ^ q + Real.exp (g (ε / 2)) ≤ Δ + 2 := add_le_add hALq.le hexp_le2
      _ ≤ (1 + 4 * (12 : ℝ) ^ (q - 1)) * Δ := by linarith
      _ ≤ (12 : ℝ) ^ q * Δ := mul_le_mul_of_nonneg_right hcoef_le hΔ_pos.le
      _ ≤ C * Δ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [Real.exp_pos K]) hΔ_pos.le
      _ ≤ C * (Δ + Real.exp (-fukNagaevC2 q * t ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-fukNagaevC2 q * t ^ 2)]) hC_pos
  · push Not at hlarge
    have hΛ_le1 : Λ ^ (q - 1) ≤ 1 := pow_le_one₀ hΛ.le (by norm_num [Λ])
    have hΔ_lt1 : Δ < 1 := by linarith
    have hΔ_mem : Δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hΔ_pos, hΔ_lt1⟩
    have hlog_pos : 0 < Real.log (1 / Δ) := Real.log_pos (one_lt_one_div hΔ_pos hΔ_lt1)
    have hneg_half : -1 + Δ / Λ ^ (q - 1) ≤ -(1 / 2 : ℝ) := by
      have hdiv : Δ / Λ ^ (q - 1) < 1 / 2 := (div_lt_iff₀ (pow_pos hΛ _)).mpr (by linarith)
      linarith
    let L : ℝ := Λ * t * B
    have hL : 0 < L := by positivity
    have hALq : A / L ^ q = (12 : ℝ) ^ q * Δ := by
      dsimp [L, Λ, Δ]
      rw [mul_pow, mul_pow, div_pow, one_pow]
      field_simp [hB.ne', ht.ne']
    have hrewrite : ∀ h : ℝ,
        -h * t * B + h * A / L ^ (q - 1) + c₂ * h ^ 2 * B ^ 2 +
          c_q * A * h ^ q * Real.exp (2 * h * L) =
        (h * t * B) * (-1 + Δ / Λ ^ (q - 1)) + c₂ * h ^ 2 * B ^ 2 +
          c_q * Δ * (h * t * B) ^ q * Real.exp (2 * Λ * (h * t * B)) := by
      intro h
      have h1 : h * A / L ^ (q - 1) = (h * t * B) * (Δ / Λ ^ (q - 1)) := by
        have hLq : (t * B) * L ^ (q - 1) = Λ ^ (q - 1) * (B ^ q * t ^ q) := by
          calc
            (t * B) * L ^ (q - 1) = (t * B) * (Λ * (t * B)) ^ (q - 1) := by dsimp [L]; ring_nf
            _ = Λ ^ (q - 1) * ((t * B) ^ (q - 1) * (t * B)) := by rw [mul_pow]; ring
            _ = Λ ^ (q - 1) * (t * B) ^ q := by rw [← pow_succ, hq_succ]
            _ = Λ ^ (q - 1) * (B ^ q * t ^ q) := by rw [mul_pow, mul_comm (t ^ q)]
        dsimp [Δ]
        have hLne : L ^ (q - 1) ≠ 0 := (pow_pos hL _).ne'
        have hBne : B ^ q ≠ 0 := (pow_pos hB q).ne'
        have htne : t ^ q ≠ 0 := (pow_pos ht q).ne'
        have hΛne : Λ ^ (q - 1) ≠ 0 := (pow_pos hΛ _).ne'
        rw [eq_comm, div_div, mul_div_assoc',
          div_eq_div_iff (mul_ne_zero (mul_ne_zero hBne htne) hΛne) hLne]
        calc
          h * t * B * A * L ^ (q - 1) = h * A * ((t * B) * L ^ (q - 1)) := by ring
          _ = h * A * (Λ ^ (q - 1) * (B ^ q * t ^ q)) := by rw [hLq]
          _ = h * A * (B ^ q * t ^ q * Λ ^ (q - 1)) := by ring
      have h2 : A * h ^ q = Δ * (h * t * B) ^ q := by
        dsimp [Δ]; rw [mul_pow, mul_pow]
        field_simp [hB.ne', ht.ne']
      have h3 : 2 * h * L = 2 * Λ * (h * t * B) := by dsimp [L]; ring
      rw [h1, h3]
      calc
        -h * t * B + h * t * B * (Δ / Λ ^ (q - 1)) + c₂ * h ^ 2 * B ^ 2 +
            c_q * A * h ^ q * Real.exp (2 * Λ * (h * t * B))
            = (h * t * B) * (-1 + Δ / Λ ^ (q - 1)) + c₂ * h ^ 2 * B ^ 2 +
              c_q * (A * h ^ q) * Real.exp (2 * Λ * (h * t * B)) := by ring
        _ = (h * t * B) * (-1 + Δ / Λ ^ (q - 1)) + c₂ * h ^ 2 * B ^ 2 +
              c_q * Δ * (h * t * B) ^ q * Real.exp (2 * Λ * (h * t * B)) := by rw [h2]; ring
    by_cases hcase : t ^ 2 ≤ 72 * c₂ * Real.log (1 / Δ)
    · let z : ℝ := 1 / (24 * c₂)
      let h : ℝ := z * t / B
      have hz : 0 < z := by positivity
      have hh : 0 < h := by positivity
      refine ⟨L, hL, h, hh, ?_⟩
      have hu_eq : h * t * B = z * t ^ 2 := by dsimp [h]; field_simp [hB.ne']
      have hu_pos : 0 < h * t * B := by positivity
      have hu_le : h * t * B ≤ 3 * Real.log (1 / Δ) := by
        rw [hu_eq]
        have hmul := mul_le_mul_of_nonneg_left hcase hz.le
        have hrhs : z * (72 * c₂ * Real.log (1 / Δ)) = 3 * Real.log (1 / Δ) := by
          dsimp [z]; field_simp [hc₂.ne']; ring
        linarith
      have h3 := chernoff_third_term_le hq hΔ_mem hu_pos.le hu_le
      have h12 : (h * t * B) * (-1 + Δ / Λ ^ (q - 1)) + c₂ * h ^ 2 * B ^ 2 ≤
          -fukNagaevC2 q * t ^ 2 := by
        have h1 : (h * t * B) * (-1 + Δ / Λ ^ (q - 1)) ≤ -(1 / 2 : ℝ) * (z * t ^ 2) := by
          rw [hu_eq]
          nlinarith [mul_le_mul_of_nonneg_left hneg_half (mul_pos hz (sq_pos_of_pos ht)).le]
        have h2 : c₂ * h ^ 2 * B ^ 2 = (1 / 24 : ℝ) * (z * t ^ 2) := by
          dsimp [h, z]; field_simp [hB.ne', hc₂.ne']
        have hrate : -fukNagaevC2 q * t ^ 2 = -(1 / 4 : ℝ) * (z * t ^ 2) := by
          rw [fukNagaevC2_def]; dsimp [z, c₂]; field_simp [hc₂.ne']; ring
        have hzt : 0 ≤ z * t ^ 2 := by positivity
        linarith
      have hexp_le : Real.exp (-h * t * B + h * A / L ^ (q - 1) + c₂ * h ^ 2 * B ^ 2 +
          c_q * A * h ^ q * Real.exp (2 * h * L)) ≤
          Real.exp K * Real.exp (-fukNagaevC2 q * t ^ 2) := by
        rw [hrewrite h, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by dsimp [K, Λ]; linarith)
      rw [hALq]
      have h12_nonneg : 0 ≤ (12 : ℝ) ^ q := by positivity
      have hexpK_pos : 0 < Real.exp K := Real.exp_pos K
      have hexpRate_pos : 0 < Real.exp (-fukNagaevC2 q * t ^ 2) := Real.exp_pos _
      nlinarith
    · push Not at hcase
      let h : ℝ := 3 * Real.log (1 / Δ) / (t * B)
      have hh : 0 < h := by positivity
      refine ⟨L, hL, h, hh, ?_⟩
      have hu_eq : h * t * B = 3 * Real.log (1 / Δ) := by
        dsimp [h]; field_simp [ht.ne', hB.ne']
      have hu_pos : 0 < h * t * B := by rw [hu_eq]; positivity
      have h3 := chernoff_third_term_le hq hΔ_mem hu_pos.le hu_eq.le
      have h12 : (h * t * B) * (-1 + Δ / Λ ^ (q - 1)) + c₂ * h ^ 2 * B ^ 2 ≤ Real.log Δ := by
        have h1 : (h * t * B) * (-1 + Δ / Λ ^ (q - 1)) ≤ -(3 / 2 : ℝ) * Real.log (1 / Δ) := by
          rw [hu_eq]
          have := mul_le_mul_of_nonneg_left hneg_half (by positivity : 0 ≤ 3 * Real.log (1 / Δ))
          linarith
        have h2 : c₂ * h ^ 2 * B ^ 2 ≤ (1 / 8 : ℝ) * Real.log (1 / Δ) := by
          have heq : c₂ * h ^ 2 * B ^ 2 = 9 * c₂ * Real.log (1 / Δ) ^ 2 / t ^ 2 := by
            dsimp [h]; field_simp [ht.ne', hB.ne']; ring
          rw [heq, div_le_iff₀ (sq_pos_of_pos ht)]
          nlinarith
        have hlog_eq : -Real.log (1 / Δ) = Real.log Δ := by rw [one_div, Real.log_inv, neg_neg]
        linarith
      have hexp_le : Real.exp (-h * t * B + h * A / L ^ (q - 1) + c₂ * h ^ 2 * B ^ 2 +
          c_q * A * h ^ q * Real.exp (2 * h * L)) ≤
          Real.exp K * Δ := by
        rw [hrewrite h]
        calc
          Real.exp ((h * t * B) * (-1 + Δ / Λ ^ (q - 1)) + c₂ * h ^ 2 * B ^ 2 +
              c_q * Δ * (h * t * B) ^ q * Real.exp (2 * Λ * (h * t * B)))
              ≤ Real.exp (Real.log Δ + K) := Real.exp_le_exp.mpr (by dsimp [K, Λ]; linarith)
          _ = Real.exp (Real.log Δ) * Real.exp K := Real.exp_add _ _
          _ = Real.exp K * Δ := by rw [Real.exp_log hΔ_pos, mul_comm]
      rw [hALq]
      have hC_pos : 0 ≤ C := by positivity
      have hexpRate_pos : 0 < Real.exp (-fukNagaevC2 q * t ^ 2) := Real.exp_pos _
      calc
        (12 : ℝ) ^ q * Δ + Real.exp (-h * t * B + h * A / L ^ (q - 1) + c₂ * h ^ 2 * B ^ 2 +
            c_q * A * h ^ q * Real.exp (2 * h * L))
            ≤ (12 : ℝ) ^ q * Δ + Real.exp K * Δ := add_le_add_right hexp_le _
        _ = C * Δ := by dsimp [C]; ring
        _ ≤ C * (Δ + Real.exp (-fukNagaevC2 q * t ^ 2)) :=
              mul_le_mul_of_nonneg_left (by linarith) hC_pos

/-- **Chernoff optimization inequality** for the Hilbert-space Fuk–Nagaev tail bound: for `3 ≤ q`
and `A, B, t > 0`, there exist `L > 0` and `h > 0` such that the truncated exponential-moment
Chernoff upper bound is dominated by `fukNagaevC1 q * (A / (B ^ q * t ^ q) + exp (-fukNagaevC2 q *
t ^ 2))`. -/
theorem chernoff_opt_bound {q : ℕ} (hq : 3 ≤ q) {A B t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : 0 < t) :
    ∃ L > 0, ∃ h > 0,
      A / L ^ q +
        Real.exp (-h * t * B + h * A / L ^ (q - 1) +
          expMomentC2 q * h ^ 2 * B ^ 2 +
          expMomentCq q * A * h ^ q * Real.exp (h * L)) ≤
        fukNagaevC1 q * (A / (B ^ q * t ^ q) + Real.exp (-fukNagaevC2 q * t ^ 2)) := by
  obtain ⟨L, hL, h, hh, hbound⟩ := chernoff_opt_bound_core hq hA hB ht
  refine ⟨L, hL, h, hh, ?_⟩
  have hexp_mono : Real.exp (h * L) ≤ Real.exp (2 * h * L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hterm_le : expMomentCq q * A * h ^ q * Real.exp (h * L) ≤
      expMomentCq q * A * h ^ q * Real.exp (2 * h * L) :=
    mul_le_mul_of_nonneg_left hexp_mono
      (mul_nonneg (mul_nonneg (expMomentCq_pos q).le hA.le) (pow_nonneg hh.le q))
  have h1 : A / L ^ q + Real.exp (-h * t * B + h * A / L ^ (q - 1) +
        expMomentC2 q * h ^ 2 * B ^ 2 + expMomentCq q * A * h ^ q * Real.exp (h * L)) ≤
      A / L ^ q + Real.exp (-h * t * B + h * A / L ^ (q - 1) +
        expMomentC2 q * h ^ 2 * B ^ 2 + expMomentCq q * A * h ^ q * Real.exp (2 * h * L)) :=
    add_le_add_right (Real.exp_le_exp.mpr (add_le_add_right hterm_le _)) _
  have hC_le : ((12 : ℝ) ^ q +
        Real.exp (expMomentCq q * Real.exp (-(q : ℝ)) * (6 * (q : ℝ)) ^ q)) ≤ fukNagaevC1 q := by
    rw [fukNagaevC1_def]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  exact h1.trans (hbound.trans (mul_le_mul_of_nonneg_right hC_le (by positivity)))

/-- Ball-truncation map `x ↦ x` if `‖x‖ ≤ L` and `0` otherwise. -/
private noncomputable def truncVec {H : Type*} [NormedAddCommGroup H] (L : ℝ) (x : H) : H :=
  if ‖x‖ ≤ L then x else 0

private lemma measurable_truncVec {H : Type*} [NormedAddCommGroup H]
    [MeasurableSpace H] [BorelSpace H] (L : ℝ) :
    Measurable (truncVec L : H → H) := by
  have heq : (truncVec L : H → H) = Set.indicator {x : H | ‖x‖ ≤ L} id := by
    ext x; simp [truncVec, Set.indicator]
  rw [heq]
  exact measurable_id.indicator (isClosed_le continuous_norm continuous_const).measurableSet

private lemma norm_truncVec_le_bound {H : Type*} [NormedAddCommGroup H] {L : ℝ} (hL : 0 ≤ L)
    (x : H) : ‖truncVec L x‖ ≤ L := by
  unfold truncVec
  split_ifs with h
  · exact h
  · simpa using hL

private lemma norm_truncVec_le_norm {H : Type*} [NormedAddCommGroup H] (L : ℝ) (x : H) :
    ‖truncVec L x‖ ≤ ‖x‖ := by
  unfold truncVec
  split_ifs
  · exact le_rfl
  · simp

private lemma norm_truncVec_sub_le {H : Type*} [NormedAddCommGroup H] {q : ℕ} (hq : 1 ≤ q)
    {L : ℝ} (hL : 0 < L) (x : H) :
    ‖truncVec L x - x‖ ≤ ‖x‖ ^ q / L ^ (q - 1) := by
  unfold truncVec
  split_ifs with h
  · rw [sub_self, norm_zero]
    exact div_nonneg (pow_nonneg (norm_nonneg x) q) (pow_nonneg hL.le _)
  · push Not at h
    rw [zero_sub, norm_neg, le_div_iff₀ (pow_pos hL _)]
    have hpow : L ^ (q - 1) ≤ ‖x‖ ^ (q - 1) := pow_le_pow_left₀ hL.le h.le (q - 1)
    calc
      ‖x‖ * L ^ (q - 1) ≤ ‖x‖ * ‖x‖ ^ (q - 1) := mul_le_mul_of_nonneg_left hpow (norm_nonneg x)
      _ = ‖x‖ ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq]

/-- Second-moment contraction `∫ ‖X - E[X]‖² ≤ ∫ ‖X‖²` in a real Hilbert space. -/
private lemma integral_norm_sub_mean_sq_le {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Ω → H} (hX : AEStronglyMeasurable X P) {L : ℝ}
    (hbound : ∀ ω, ‖X ω‖ ≤ L) :
    ∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  let m : H := ∫ ω', X ω' ∂P
  have hX_int : Integrable X P := Integrable.of_bound hX L (Eventually.of_forall hbound)
  have hsq_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
    Integrable.of_bound (hX.norm.pow 2) (L ^ 2) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound ω) 2)
  have hin_int : Integrable (fun ω ↦ 2 * ⟪m, X ω⟫) P :=
    ((innerSL ℝ m).integrable_comp hX_int).const_mul 2
  have h_expand (ω : Ω) : ‖X ω - m‖ ^ 2 = (‖X ω‖ ^ 2 - 2 * ⟪m, X ω⟫) + ‖m‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have h_in_eq : ∫ ω, 2 * ⟪m, X ω⟫ ∂P = 2 * ‖m‖ ^ 2 := by
    calc
      ∫ ω, 2 * ⟪m, X ω⟫ ∂P = 2 * ∫ ω, innerSL ℝ m (X ω) ∂P := integral_const_mul 2 _
      _ = 2 * innerSL ℝ m (∫ ω, X ω ∂P) := by rw [(innerSL ℝ m).integral_comp_comm hX_int]
      _ = 2 * ‖m‖ ^ 2 := by simp [m]
  have h_eq : ∫ ω, ‖X ω - m‖ ^ 2 ∂P = (∫ ω, ‖X ω‖ ^ 2 ∂P) - ‖m‖ ^ 2 := by
    simp_rw [h_expand]
    have hsub_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2 - 2 * ⟪m, X ω⟫) P := hsq_int.sub hin_int
    rw [integral_add hsub_int (integrable_const _),
      integral_sub hsq_int hin_int, h_in_eq, integral_const, smul_eq_mul, probReal_univ, one_mul]
    ring
  linarith [sq_nonneg ‖m‖]

/-- Centered `q`-th moment bound `∫ ‖X - E[X]‖^q ≤ 2^q * ∫ ‖X‖^q` for bounded random vectors. -/
private lemma integral_norm_sub_mean_pow_le {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {q : ℕ} (hq : 1 ≤ q) {X : Ω → H} (hX : AEStronglyMeasurable X P) {L : ℝ}
    (hbound : ∀ ω, ‖X ω‖ ≤ L) :
    ∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ q ∂P ≤ (2 : ℝ) ^ q * ∫ ω, ‖X ω‖ ^ q ∂P := by
  let m : H := ∫ ω', X ω' ∂P
  have hX_int : Integrable X P := Integrable.of_bound hX L (Eventually.of_forall hbound)
  have hm_le : ‖m‖ ≤ ∫ ω, ‖X ω‖ ∂P := norm_integral_le_integral_norm X
  have hm_le_L : ‖m‖ ≤ L := by
    calc
      ‖m‖ ≤ ∫ ω, ‖X ω‖ ∂P := hm_le
      _ ≤ ∫ _ω, L ∂P :=
            integral_mono_ae hX_int.norm (integrable_const L) (Eventually.of_forall hbound)
      _ = L := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hpow_int : Integrable (fun ω ↦ ‖X ω‖ ^ q) P :=
    Integrable.of_bound (hX.norm.pow q) (L ^ q) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) q)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound ω) q)
  have hsub_int : Integrable (fun ω ↦ ‖X ω - m‖ ^ q) P :=
    Integrable.of_bound ((hX.sub aestronglyMeasurable_const).norm.pow q) ((2 * L) ^ q)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) q)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le (X ω) m).trans (by linarith [hbound ω])) q)
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ q) := convexOn_pow q
  have hjensen : (∫ ω, ‖X ω‖ ∂P) ^ q ≤ ∫ ω, ‖X ω‖ ^ q ∂P :=
    hconv.map_integral_le (continuousOn_pow q) isClosed_Ici
      (Eventually.of_forall fun ω ↦ norm_nonneg (X ω)) hX_int.norm hpow_int
  have hm_pow : ‖m‖ ^ q ≤ ∫ ω, ‖X ω‖ ^ q ∂P :=
    (pow_le_pow_left₀ (norm_nonneg m) hm_le q).trans hjensen
  have hpt : ∀ ω, ‖X ω - m‖ ^ q ≤ (2 : ℝ) ^ (q - 1) * (‖X ω‖ ^ q + ‖m‖ ^ q) := by
    intro ω
    have htri : ‖X ω - m‖ ^ q ≤ (‖X ω‖ + ‖m‖) ^ q :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (X ω) m) q
    have hmid := hconv.2 (norm_nonneg (X ω)) (norm_nonneg m)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hmul : ((‖X ω‖ + ‖m‖) / 2) ^ q ≤ (‖X ω‖ ^ q + ‖m‖ ^ q) / 2 := by
      convert hmid using 1 <;> ring
    rw [div_pow, div_le_div_iff₀ (pow_pos zero_lt_two q) zero_lt_two] at hmul
    have h2q : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
    have hle : (‖X ω‖ + ‖m‖) ^ q ≤ (2 : ℝ) ^ (q - 1) * (‖X ω‖ ^ q + ‖m‖ ^ q) := by
      rw [h2q] at hmul; linarith
    exact htri.trans hle
  calc
    ∫ ω, ‖X ω - m‖ ^ q ∂P
        ≤ ∫ ω, (2 : ℝ) ^ (q - 1) * (‖X ω‖ ^ q + ‖m‖ ^ q) ∂P :=
          integral_mono hsub_int ((hpow_int.add (integrable_const _)).const_mul _) hpt
    _ = (2 : ℝ) ^ (q - 1) * ((∫ ω, ‖X ω‖ ^ q ∂P) + ‖m‖ ^ q) := by
          rw [integral_const_mul, integral_add hpow_int (integrable_const _),
            integral_const, smul_eq_mul, probReal_univ, one_mul]
    _ ≤ (2 : ℝ) ^ (q - 1) * ((∫ ω, ‖X ω‖ ^ q ∂P) + ∫ ω, ‖X ω‖ ^ q ∂P) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hm_pow _) (by positivity)
    _ = (2 : ℝ) ^ q * ∫ ω, ‖X ω‖ ^ q ∂P := by
          have h2q : (2 : ℝ) ^ q = (2 : ℝ) ^ (q - 1) * 2 := by
            conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ]
          rw [h2q]; ring

/-- Chernoff tail inequality via `cosh` for bounded independent sums in a separable real Hilbert
space. -/
private lemma measureReal_norm_sum_ge_le_two_mul_exp_cosh {Ω H : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup H] [MeasurableSpace H]
    [BorelSpace H] [SeparableSpace H] {n : ℕ} {Y : Fin n → Ω → H}
    (h_meas : ∀ i, AEMeasurable (Y i) P) {L : ℝ}
    (h_bound : ∀ i ω, ‖Y i ω‖ ≤ L) (ε : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    P.real {ω | ε ≤ ‖∑ i : Fin n, Y i ω‖} ≤
      2 * Real.exp (-h * ε) * ∫ ω, Real.cosh (h * ‖∑ i : Fin n, Y i ω‖) ∂P := by
  let S : Ω → H := fun ω ↦ ∑ i : Fin n, Y i ω
  have hS_meas : AEStronglyMeasurable S P :=
    (Finset.univ.aemeasurable_sum fun i _ ↦ h_meas i).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ Y)
  have hS_bound : ∀ ω, ‖S ω‖ ≤ (n : ℝ) * L := fun ω ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h_bound i ω).trans_eq (by simp))
  have h_cosh_int : Integrable (fun ω ↦ Real.cosh (h * ‖S ω‖)) P := by
    have hcont : Continuous (fun z : H ↦ Real.cosh (h * ‖z‖)) := by fun_prop
    refine Integrable.of_bound (hcont.comp_aestronglyMeasurable hS_meas)
      (Real.exp (h * ((n : ℝ) * L))) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_eq]
    have h1 : Real.exp (h * ‖S ω‖) ≤ Real.exp (h * ((n : ℝ) * L)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hS_bound ω) hh)
    have h2 : Real.exp (-(h * ‖S ω‖)) ≤ Real.exp (h * ((n : ℝ) * L)) :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg (S ω), hS_bound ω])
    linarith
  have h_exp_le : ∀ ω, Real.exp (h * ‖S ω‖) ≤ 2 * Real.cosh (h * ‖S ω‖) := fun ω ↦ by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(h * ‖S ω‖))]
  have h_exp_int : Integrable (fun ω ↦ Real.exp (h * ‖S ω‖)) P :=
    (h_cosh_int.const_mul 2).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
        hS_meas)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact h_exp_le ω)
  have h_mgf : mgf (fun ω ↦ ‖S ω‖) P h ≤ 2 * ∫ ω, Real.cosh (h * ‖S ω‖) ∂P := by
    rw [mgf, ← integral_const_mul]
    exact integral_mono h_exp_int (h_cosh_int.const_mul 2) h_exp_le
  calc
    P.real {ω | ε ≤ ‖S ω‖} ≤ Real.exp (-h * ε) * mgf (fun ω ↦ ‖S ω‖) P h :=
      measure_ge_le_exp_mul_mgf ε hh h_exp_int
    _ ≤ Real.exp (-h * ε) * (2 * ∫ ω, Real.cosh (h * ‖S ω‖) ∂P) :=
      mul_le_mul_of_nonneg_left h_mgf (Real.exp_pos _).le
    _ = 2 * Real.exp (-h * ε) * ∫ ω, Real.cosh (h * ‖S ω‖) ∂P := by ring

/-- **Hilbert-space Fuk–Nagaev inequality for sums**: for mutually independent centered random
vectors `ξ : Fin n → Ω → H` in a separable real Hilbert space with `MemLp (ξ i) q P` (`3 ≤ q`),
`∑ i, ∫ ‖ξ i‖ ^ 2 ∂P ≤ B ^ 2` (`0 < B`), and `∑ i, ∫ ‖ξ i‖ ^ q ∂P ≤ A` (`0 < A`), for every
`0 < t`,
`P.real {ω | t * B ≤ ‖∑ i, ξ i ω‖} ≤ fukNagaevC1 q * (A / (B ^ q * t ^ q) +`
`  exp (-fukNagaevC2 q * t ^ 2))`. -/
theorem hilbert_fukNagaev_sum_tail {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {n q : ℕ} (hq : 3 ≤ q) {ξ : Fin n → Ω → H} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, AEMeasurable (ξ i) P) (h_memLp : ∀ i, MemLp (ξ i) q P)
    (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    {B A t : ℝ} (hB : 0 < B) (hA : 0 < A) (ht : 0 < t)
    (h_sq : ∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ B ^ 2)
    (h_q : ∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ q ∂P ≤ A) :
    P.real {ω | t * B ≤ ‖∑ i : Fin n, ξ i ω‖} ≤
      fukNagaevC1 q * (A / (B ^ q * t ^ q) + Real.exp (-fukNagaevC2 q * t ^ 2)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hq1 : 1 ≤ q := le_trans (by decide) hq
  let Atilde : ℝ := (2 : ℝ) ^ q * A
  have hAtilde : 0 < Atilde := by positivity
  obtain ⟨L, hL, h, hh, hopt⟩ := chernoff_opt_bound_core hq hAtilde hB ht
  let ξt : Fin n → Ω → H := fun i ω ↦ truncVec L (ξ i ω)
  let m : Fin n → H := fun i ↦ ∫ ω, ξt i ω ∂P
  let Y : Fin n → Ω → H := fun i ω ↦ ξt i ω - m i
  have hξt_indep : iIndepFun ξt P :=
    h_indep.comp (fun _ ↦ truncVec L) (fun _ ↦ measurable_truncVec L)
  have hξt_meas : ∀ i, AEMeasurable (ξt i) P := fun i ↦
    (measurable_truncVec L).comp_aemeasurable (h_meas i)
  have hY_indep : iIndepFun Y P :=
    hξt_indep.comp (fun i x ↦ x - m i) (fun _ ↦ measurable_id.sub measurable_const)
  have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦
    (measurable_id.sub measurable_const).comp_aemeasurable (hξt_meas i)
  have hξt_bound : ∀ i ω, ‖ξt i ω‖ ≤ L := fun i ω ↦ norm_truncVec_le_bound hL.le (ξ i ω)
  have hξ_int : ∀ i, Integrable (ξ i) P := fun i ↦
    memLp_one_iff_integrable.mp ((h_memLp i).mono_exponent (by exact_mod_cast hq1))
  have hξ_int_sq : ∀ i, Integrable (fun ω ↦ ‖ξ i ω‖ ^ 2) P := fun i ↦
    ((h_memLp i).mono_exponent
      (by exact_mod_cast (le_trans (by decide : 2 ≤ 3) hq))).integrable_norm_pow (by norm_num)
  have hξ_int_q : ∀ i, Integrable (fun ω ↦ ‖ξ i ω‖ ^ q) P := fun i ↦
    (h_memLp i).integrable_norm_pow (by omega)
  have hξt_int : ∀ i, Integrable (ξt i) P := fun i ↦
    Integrable.of_bound (hξt_meas i).aestronglyMeasurable L (Eventually.of_forall (hξt_bound i))
  have hm_norm_le_L : ∀ i, ‖m i‖ ≤ L := fun i ↦ by
    calc
      ‖m i‖ ≤ ∫ ω, ‖ξt i ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, L ∂P := integral_mono_ae (hξt_int i).norm (integrable_const L)
            (Eventually.of_forall (hξt_bound i))
      _ = L := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hY_bound : ∀ i ω, ‖Y i ω‖ ≤ 2 * L := fun i ω ↦ by
    dsimp [Y]; linarith [norm_sub_le (ξt i ω) (m i), hξt_bound i ω, hm_norm_le_L i]
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    dsimp [Y]
    rw [integral_sub (hξt_int i) (integrable_const (m i)), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hY_sq : ∑ i : Fin n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P ≤ B ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans h_sq
    refine (integral_norm_sub_mean_sq_le (hξt_meas i).aestronglyMeasurable
      (hξt_bound i)).trans ?_
    refine integral_mono ?_ (hξ_int_sq i) fun ω ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_truncVec_le_norm L (ξ i ω)) 2
    exact Integrable.of_bound ((hξt_meas i).aestronglyMeasurable.norm.pow 2) (L ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hξt_bound i ω) 2)
  have hY_q : ∑ i : Fin n, ∫ ω, ‖Y i ω‖ ^ q ∂P ≤ Atilde := by
    calc
      ∑ i : Fin n, ∫ ω, ‖Y i ω‖ ^ q ∂P
          ≤ ∑ i : Fin n, (2 : ℝ) ^ q * ∫ ω, ‖ξt i ω‖ ^ q ∂P :=
            Finset.sum_le_sum fun i _ ↦
              integral_norm_sub_mean_pow_le hq1 (hξt_meas i).aestronglyMeasurable
                (hξt_bound i)
      _ = (2 : ℝ) ^ q * ∑ i : Fin n, ∫ ω, ‖ξt i ω‖ ^ q ∂P := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ q * ∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ q ∂P := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            refine integral_mono ?_ (hξ_int_q i) fun ω ↦
              pow_le_pow_left₀ (norm_nonneg _) (norm_truncVec_le_norm L (ξ i ω)) q
            exact Integrable.of_bound ((hξt_meas i).aestronglyMeasurable.norm.pow q) (L ^ q)
              (Eventually.of_forall fun ω ↦ by
                rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) q)]
                exact pow_le_pow_left₀ (norm_nonneg _) (hξt_bound i ω) q)
      _ ≤ Atilde := mul_le_mul_of_nonneg_left h_q (by positivity)
  have hM_norm : ‖∑ i : Fin n, m i‖ ≤ A / L ^ (q - 1) := by
    have hm_i : ∀ i, ‖m i‖ ≤ (∫ ω, ‖ξ i ω‖ ^ q ∂P) / L ^ (q - 1) := fun i ↦ by
      have hm_eq : m i = ∫ ω, (ξt i ω - ξ i ω) ∂P := by
        rw [integral_sub (hξt_int i) (hξ_int i), h_mean i, sub_zero]
      rw [hm_eq]
      calc
        ‖∫ ω, (ξt i ω - ξ i ω) ∂P‖ ≤ ∫ ω, ‖ξt i ω - ξ i ω‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, ‖ξ i ω‖ ^ q / L ^ (q - 1) ∂P :=
              integral_mono ((hξt_int i).sub (hξ_int i)).norm ((hξ_int_q i).div_const _)
                fun ω ↦ norm_truncVec_sub_le hq1 hL (ξ i ω)
        _ = (∫ ω, ‖ξ i ω‖ ^ q ∂P) / L ^ (q - 1) := integral_div _ _
    calc
      ‖∑ i : Fin n, m i‖ ≤ ∑ i : Fin n, ‖m i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, (∫ ω, ‖ξ i ω‖ ^ q ∂P) / L ^ (q - 1) := Finset.sum_le_sum fun i _ ↦ hm_i i
      _ = (∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ q ∂P) / L ^ (q - 1) := (Finset.sum_div _ _ _).symm
      _ ≤ A / L ^ (q - 1) := div_le_div_of_nonneg_right h_q (pow_nonneg hL.le _)
  let E_trunc : Set Ω := ⋃ i : Fin n, {ω | L < ‖ξ i ω‖}
  have hE_trunc_prob : P.real E_trunc ≤ A / L ^ q := by
    have hterm_prob : ∀ i : Fin n, P.real {ω | L < ‖ξ i ω‖} ≤ (∫ ω, ‖ξ i ω‖ ^ q ∂P) / L ^ q := by
      intro i
      have hsub : {ω | L < ‖ξ i ω‖} ⊆ {ω | L ^ q ≤ ‖ξ i ω‖ ^ q} := fun ω hω ↦
        pow_le_pow_left₀ hL.le (le_of_lt hω) q
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω ↦ pow_nonneg (norm_nonneg (ξ i ω)) q) (hξ_int_q i) (L ^ q)
      have hprob : P.real {ω | L ^ q ≤ ‖ξ i ω‖ ^ q} ≤ (∫ ω, ‖ξ i ω‖ ^ q ∂P) / L ^ q :=
        (le_div_iff₀' (pow_pos hL q)).mpr hmarkov
      exact (measureReal_mono hsub).trans hprob
    calc
      P.real E_trunc ≤ ∑ i : Fin n, P.real {ω | L < ‖ξ i ω‖} :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : Fin n, (∫ ω, ‖ξ i ω‖ ^ q ∂P) / L ^ q := Finset.sum_le_sum fun i _ ↦ hterm_prob i
      _ = (∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ q ∂P) / L ^ q := (Finset.sum_div _ _ _).symm
      _ ≤ A / L ^ q := div_le_div_of_nonneg_right h_q (pow_nonneg hL.le q)
  have hsub_union : {ω | t * B ≤ ‖∑ i : Fin n, ξ i ω‖} ⊆
      E_trunc ∪ {ω | t * B - A / L ^ (q - 1) ≤ ‖∑ i : Fin n, Y i ω‖} := by
    intro ω hω
    by_cases hE : ω ∈ E_trunc
    · exact Or.inl hE
    · right
      have hall : ∀ i : Fin n, ‖ξ i ω‖ ≤ L := fun i ↦ by
        by_contra hlt; push Not at hlt
        exact hE (Set.mem_iUnion.mpr ⟨i, hlt⟩)
      have hsum_eq : ∑ i : Fin n, ξ i ω = ∑ i : Fin n, ξt i ω :=
        Finset.sum_congr rfl fun i _ ↦ by simp [ξt, truncVec, hall i]
      have hY_sum : ∑ i : Fin n, Y i ω = (∑ i : Fin n, ξt i ω) - ∑ i : Fin n, m i := by
        simp [Y, Finset.sum_sub_distrib]
      have htri : ‖∑ i : Fin n, ξt i ω‖ ≤ ‖∑ i : Fin n, Y i ω‖ + ‖∑ i : Fin n, m i‖ := by
        rw [hY_sum]
        simpa using norm_add_le ((∑ i : Fin n, ξt i ω) - ∑ i : Fin n, m i) (∑ i : Fin n, m i)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hsum_eq] at hω
      linarith
  have hcosh_bound := hilbert_exp_moment_cosh_le hq hY_indep hY_meas hY_mean
    (L := 2 * L) (B := B) (A := Atilde) (h := h) (by positivity) hh
    (fun i ↦ Eventually.of_forall (hY_bound i)) hY_sq hY_q
  have hA_le_Atilde : A ≤ Atilde :=
    le_mul_of_one_le_left hA.le (one_le_pow₀ (by norm_num))
  have hprob_le : P.real {ω | t * B ≤ ‖∑ i : Fin n, ξ i ω‖} ≤
      2 * (Atilde / L ^ q +
        Real.exp (-h * t * B + h * Atilde / L ^ (q - 1) +
          expMomentC2 q * h ^ 2 * B ^ 2 +
          expMomentCq q * Atilde * h ^ q * Real.exp (2 * h * L))) := by
    have hcher := measureReal_norm_sum_ge_le_two_mul_exp_cosh hY_meas
      hY_bound (t * B - A / L ^ (q - 1)) hh.le
    have hterm2 : P.real {ω | t * B - A / L ^ (q - 1) ≤ ‖∑ i : Fin n, Y i ω‖} ≤
        2 * Real.exp (-h * t * B + h * Atilde / L ^ (q - 1) +
          expMomentC2 q * h ^ 2 * B ^ 2 +
          expMomentCq q * Atilde * h ^ q * Real.exp (2 * h * L)) := by
      calc
        P.real {ω | t * B - A / L ^ (q - 1) ≤ ‖∑ i : Fin n, Y i ω‖}
            ≤ 2 * Real.exp (-h * (t * B - A / L ^ (q - 1))) *
                ∫ ω, Real.cosh (h * ‖∑ i : Fin n, Y i ω‖) ∂P := hcher
        _ ≤ 2 * Real.exp (-h * (t * B - A / L ^ (q - 1))) *
              Real.exp (expMomentC2 q * h ^ 2 * B ^ 2 +
                expMomentCq q * Atilde * h ^ q * Real.exp (h * (2 * L))) :=
              mul_le_mul_of_nonneg_left hcosh_bound (by positivity)
        _ = 2 * Real.exp (-h * t * B + h * A / L ^ (q - 1) +
              expMomentC2 q * h ^ 2 * B ^ 2 +
              expMomentCq q * Atilde * h ^ q * Real.exp (2 * h * L)) := by
              rw [mul_assoc, ← Real.exp_add, show h * (2 * L) = 2 * h * L by ring]; congr 2; ring
        _ ≤ 2 * Real.exp (-h * t * B + h * Atilde / L ^ (q - 1) +
              expMomentC2 q * h ^ 2 * B ^ 2 +
              expMomentCq q * Atilde * h ^ q * Real.exp (2 * h * L)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
              have hshift : h * A / L ^ (q - 1) ≤ h * Atilde / L ^ (q - 1) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le_Atilde hh.le)
                  (pow_nonneg hL.le _)
              linarith
    have hterm1 : A / L ^ q ≤ 2 * (Atilde / L ^ q) := by
      have : A / L ^ q ≤ Atilde / L ^ q :=
        div_le_div_of_nonneg_right hA_le_Atilde (pow_nonneg hL.le q)
      linarith [div_nonneg hAtilde.le (pow_nonneg hL.le q)]
    calc
      P.real {ω | t * B ≤ ‖∑ i : Fin n, ξ i ω‖}
          ≤ P.real (E_trunc ∪ {ω | t * B - A / L ^ (q - 1) ≤ ‖∑ i : Fin n, Y i ω‖}) :=
            measureReal_mono hsub_union
      _ ≤ P.real E_trunc + P.real {ω | t * B - A / L ^ (q - 1) ≤ ‖∑ i : Fin n, Y i ω‖} :=
            measureReal_union_le _ _
      _ ≤ A / L ^ q + 2 * Real.exp (-h * t * B + h * Atilde / L ^ (q - 1) +
            expMomentC2 q * h ^ 2 * B ^ 2 +
            expMomentCq q * Atilde * h ^ q * Real.exp (2 * h * L)) :=
            add_le_add hE_trunc_prob hterm2
      _ ≤ 2 * (Atilde / L ^ q +
            Real.exp (-h * t * B + h * Atilde / L ^ (q - 1) +
              expMomentC2 q * h ^ 2 * B ^ 2 +
              expMomentCq q * Atilde * h ^ q * Real.exp (2 * h * L))) := by linarith
  have hC_pos : 0 ≤ ((12 : ℝ) ^ q +
      Real.exp (expMomentCq q * Real.exp (-(q : ℝ)) * (6 * (q : ℝ)) ^ q)) := by positivity
  calc
    P.real {ω | t * B ≤ ‖∑ i : Fin n, ξ i ω‖}
        ≤ 2 * (((12 : ℝ) ^ q +
            Real.exp (expMomentCq q * Real.exp (-(q : ℝ)) * (6 * (q : ℝ)) ^ q)) *
            (Atilde / (B ^ q * t ^ q) + Real.exp (-fukNagaevC2 q * t ^ 2))) :=
          hprob_le.trans (mul_le_mul_of_nonneg_left hopt zero_le_two)
    _ ≤ 2 * (((12 : ℝ) ^ q +
          Real.exp (expMomentCq q * Real.exp (-(q : ℝ)) * (6 * (q : ℝ)) ^ q)) *
          ((2 : ℝ) ^ q * (A / (B ^ q * t ^ q) + Real.exp (-fukNagaevC2 q * t ^ 2)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC_pos) zero_le_two
          have h1 : Atilde / (B ^ q * t ^ q) = (2 : ℝ) ^ q * (A / (B ^ q * t ^ q)) := by
            dsimp [Atilde]; ring
          have h2 : Real.exp (-fukNagaevC2 q * t ^ 2) ≤
              (2 : ℝ) ^ q * Real.exp (-fukNagaevC2 q * t ^ 2) :=
            le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by norm_num))
          linarith
    _ = fukNagaevC1 q * (A / (B ^ q * t ^ q) + Real.exp (-fukNagaevC2 q * t ^ 2)) := by
          rw [fukNagaevC1_def, pow_succ]; ring

end CoreFukNagaev

/-! ### 3. Empirical-Average Tail and Confidence Bounds -/

section AverageTailAndConfidence

/-- **Hilbert-space Fuk–Nagaev inequality for empirical averages (non-strict threshold)**: for
`0 < n`, `0 < σ`, `0 < Q`, `3 ≤ q`, mutually independent centered random vectors
`ξ : Fin n → Ω → H` in a separable real Hilbert space with `MemLp (ξ i) q P`,
`∫ ‖ξ i‖ ^ 2 ∂P ≤ σ ^ 2`, and `∫ ‖ξ i‖ ^ q ∂P ≤ Q`, for every `0 < t`,
`P.real {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i, ξ i ω‖} ≤`
`  fukNagaevC1 q * (Q / (t ^ q * n ^ (q - 1)) + exp (-fukNagaevC2 q * (t ^ 2 * n / σ ^ 2)))`. -/
theorem hilbert_fukNagaev_tail_ge {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {n q : ℕ} (hn : 0 < n) (hq : 3 ≤ q) {ξ : Fin n → Ω → H} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, AEMeasurable (ξ i) P) (h_memLp : ∀ i, MemLp (ξ i) q P)
    (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    {σ Q t : ℝ} (hσ : 0 < σ) (hQ : 0 < Q) (ht : 0 < t)
    (h_sq : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (h_q : ∀ i, ∫ ω, ‖ξ i ω‖ ^ q ∂P ≤ Q) :
    P.real {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω‖} ≤
      fukNagaevC1 q *
        (Q / (t ^ q * (n : ℝ) ^ (q - 1)) +
          Real.exp (-fukNagaevC2 q * (t ^ 2 * (n : ℝ) / σ ^ 2))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let B : ℝ := √(n : ℝ) * σ
  let A : ℝ := (n : ℝ) * Q
  let t' : ℝ := t * √(n : ℝ) / σ
  have hB : 0 < B := mul_pos hsqn hσ
  have hA : 0 < A := mul_pos hn_pos hQ
  have ht' : 0 < t' := div_pos (mul_pos ht hsqn) hσ
  have hB_sq : B ^ 2 = (n : ℝ) * σ ^ 2 := by
    dsimp [B]; rw [mul_pow, Real.sq_sqrt hn_pos.le]
  have h_sum_sq : ∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ B ^ 2 := by
    calc
      ∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ ∑ _i : Fin n, σ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ h_sq i
      _ = (n : ℝ) * σ ^ 2 := by simp
      _ = B ^ 2 := hB_sq.symm
  have h_sum_q : ∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ q ∂P ≤ A := by
    calc
      ∑ i : Fin n, ∫ ω, ‖ξ i ω‖ ^ q ∂P ≤ ∑ _i : Fin n, Q :=
        Finset.sum_le_sum fun i _ ↦ h_q i
      _ = A := by simp [A]
  have htB : t' * B = (n : ℝ) * t := by
    dsimp [t', B]
    have hmul : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc
      t * √(n : ℝ) / σ * (√(n : ℝ) * σ) = t * (√(n : ℝ) * √(n : ℝ)) * (σ / σ) := by ring
      _ = (n : ℝ) * t := by rw [hmul, div_self hσ.ne']; ring
  have hevent : {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω‖} =
      {ω | t' * B ≤ ‖∑ i : Fin n, ξ i ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
      inv_mul_eq_div, le_div_iff₀ hn_pos, htB, mul_comm t (n : ℝ)]
  have hpoly_eq : A / (B ^ q * t' ^ q) = Q / (t ^ q * (n : ℝ) ^ (q - 1)) := by
    have hq_succ : q - 1 + 1 = q := Nat.sub_add_cancel (le_trans (by decide) hq)
    have hden : B ^ q * t' ^ q = (n : ℝ) * (t ^ q * (n : ℝ) ^ (q - 1)) := by
      calc
        B ^ q * t' ^ q = (t' * B) ^ q := by rw [← mul_pow, mul_comm]
        _ = ((n : ℝ) * t) ^ q := by rw [htB]
        _ = (n : ℝ) ^ q * t ^ q := mul_pow _ _ _
        _ = ((n : ℝ) * (n : ℝ) ^ (q - 1)) * t ^ q := by
              conv_lhs => arg 1; rw [← hq_succ, pow_succ']
        _ = (n : ℝ) * (t ^ q * (n : ℝ) ^ (q - 1)) := by ring
    rw [hden]
    dsimp [A]
    exact mul_div_mul_left Q (t ^ q * (n : ℝ) ^ (q - 1)) hn_pos.ne'
  have hexp_eq : t' ^ 2 = t ^ 2 * (n : ℝ) / σ ^ 2 := by
    dsimp [t']
    rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
  rw [hevent]
  exact (hilbert_fukNagaev_sum_tail hq h_indep h_meas h_memLp h_mean hB hA ht'
    h_sum_sq h_sum_q).trans_eq (by rw [hpoly_eq, hexp_eq])

/-- **Hilbert-space Fuk–Nagaev inequality for empirical averages (strict threshold)**: for
`0 < n`, `0 < σ`, `0 < Q`, `3 ≤ q`, mutually independent centered random vectors
`ξ : Fin n → Ω → H` in a separable real Hilbert space with `MemLp (ξ i) q P`,
`∫ ‖ξ i‖ ^ 2 ∂P ≤ σ ^ 2`, and `∫ ‖ξ i‖ ^ q ∂P ≤ Q`, for every `0 < t`,
`P.real {ω | t < ‖(n : ℝ)⁻¹ • ∑ i, ξ i ω‖} ≤`
`  fukNagaevC1 q * (Q / (t ^ q * n ^ (q - 1)) + exp (-fukNagaevC2 q * (t ^ 2 * n / σ ^ 2)))`. -/
theorem hilbert_fukNagaev_tail {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {n q : ℕ} (hn : 0 < n) (hq : 3 ≤ q) {ξ : Fin n → Ω → H} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, AEMeasurable (ξ i) P) (h_memLp : ∀ i, MemLp (ξ i) q P)
    (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    {σ Q t : ℝ} (hσ : 0 < σ) (hQ : 0 < Q) (ht : 0 < t)
    (h_sq : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (h_q : ∀ i, ∫ ω, ‖ξ i ω‖ ^ q ∂P ≤ Q) :
    P.real {ω | t < ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω‖} ≤
      fukNagaevC1 q *
        (Q / (t ^ q * (n : ℝ) ^ (q - 1)) +
          Real.exp (-fukNagaevC2 q * (t ^ 2 * (n : ℝ) / σ ^ 2))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  refine (measureReal_mono ?_).trans
    (hilbert_fukNagaev_tail_ge hn hq h_indep h_meas h_memLp h_mean hσ hQ ht h_sq h_q)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact le_of_lt hω

/-- **Confidence bound from the Hilbert-space Fuk–Nagaev inequality**: under the moment hypotheses
of `hilbert_fukNagaev_tail` with `0 < σ` and `0 < Q`, for every `δ ∈ (0, 1)`,
`1 - δ ≤ P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i, ξ i ω‖ ≤`
`  max ((2 * fukNagaevC1 q * Q / (δ * n ^ (q - 1))) ^ (1 / q))`
`      (σ * √(log (2 * fukNagaevC1 q / δ) / (fukNagaevC2 q * n)))}`. -/
theorem hilbert_fukNagaev_confidence {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {n q : ℕ} (hn : 0 < n) (hq : 3 ≤ q) {ξ : Fin n → Ω → H} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, AEMeasurable (ξ i) P) (h_memLp : ∀ i, MemLp (ξ i) q P)
    (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    {σ Q δ : ℝ} (hσ : 0 < σ) (hQ : 0 < Q) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (h_sq : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (h_q : ∀ i, ∫ ω, ‖ξ i ω‖ ^ q ∂P ≤ Q) :
    1 - δ ≤ P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω‖ ≤
      max ((2 * fukNagaevC1 q * Q / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / q))
        (σ * √(Real.log (2 * fukNagaevC1 q / δ) / (fukNagaevC2 q * (n : ℝ))))} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc1_ge1 : (1 : ℝ) ≤ fukNagaevC1 q := one_le_fukNagaevC1 q
  have hc1_pos : 0 < fukNagaevC1 q := fukNagaevC1_pos q
  have hc2_pos : 0 < fukNagaevC2 q := fukNagaevC2_pos q
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hq)
  let t₁ : ℝ := (2 * fukNagaevC1 q * Q / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / q)
  let t₂ : ℝ := σ * √(Real.log (2 * fukNagaevC1 q / δ) / (fukNagaevC2 q * (n : ℝ)))
  let t : ℝ := max t₁ t₂
  have ht₁_pos : 0 < t₁ :=
    Real.rpow_pos_of_pos (div_pos (by positivity) (mul_pos hδ.1 (pow_pos hn_pos _))) _
  have hlog_arg : (1 : ℝ) < 2 * fukNagaevC1 q / δ := by
    rw [one_lt_div hδ.1]; linarith [hδ.2]
  have hlog_pos : 0 < Real.log (2 * fukNagaevC1 q / δ) := Real.log_pos hlog_arg
  have ht₂_pos : 0 < t₂ :=
    mul_pos hσ (Real.sqrt_pos.mpr (div_pos hlog_pos (mul_pos hc2_pos hn_pos)))
  have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos (le_max_left t₁ t₂)
  have hpoly_le : fukNagaevC1 q * (Q / (t ^ q * (n : ℝ) ^ (q - 1))) ≤ δ / 2 := by
    have ht₁_pow : t₁ ^ q = 2 * fukNagaevC1 q * Q / (δ * (n : ℝ) ^ (q - 1)) := by
      have hbase_nonneg : 0 ≤ 2 * fukNagaevC1 q * Q / (δ * (n : ℝ) ^ (q - 1)) := by
        exact div_nonneg (by positivity) (mul_pos hδ.1 (pow_pos hn_pos _)).le
      dsimp [t₁]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg, one_div_mul_cancel hq_pos.ne',
        Real.rpow_one]
    have hpow_le : t₁ ^ q ≤ t ^ q := pow_le_pow_left₀ ht₁_pos.le (le_max_left t₁ t₂) q
    have hdiv_le : Q / (t ^ q * (n : ℝ) ^ (q - 1)) ≤ Q / (t₁ ^ q * (n : ℝ) ^ (q - 1)) :=
      div_le_div_of_nonneg_left hQ.le (mul_pos (pow_pos ht₁_pos q) (pow_pos hn_pos _))
        (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hn_pos.le _))
    refine (mul_le_mul_of_nonneg_left hdiv_le hc1_pos.le).trans_eq ?_
    rw [ht₁_pow]
    field_simp [hc1_pos.ne', hQ.ne', hδ.1.ne', (pow_pos hn_pos (q - 1)).ne']
  have hexp_le : fukNagaevC1 q * Real.exp (-fukNagaevC2 q * (t ^ 2 * (n : ℝ) / σ ^ 2)) ≤ δ / 2 := by
    have ht₂_sq :
        t₂ ^ 2 = σ ^ 2 * (Real.log (2 * fukNagaevC1 q / δ) / (fukNagaevC2 q * (n : ℝ))) := by
      dsimp [t₂]
      rw [mul_pow, Real.sq_sqrt (div_pos hlog_pos (mul_pos hc2_pos hn_pos)).le]
    have hsq_le : t₂ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ht₂_pos.le (le_max_right t₁ t₂) 2
    have hrate_ge : Real.log (2 * fukNagaevC1 q / δ) ≤
        fukNagaevC2 q * (t ^ 2 * (n : ℝ) / σ ^ 2) := by
      have heq : fukNagaevC2 q * (t₂ ^ 2 * (n : ℝ) / σ ^ 2) = Real.log (2 * fukNagaevC1 q / δ) := by
        rw [ht₂_sq]; field_simp [hc2_pos.ne', hn_pos.ne', hσ.ne']
      rw [← heq]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq_le hn_pos.le) (sq_nonneg σ))
        hc2_pos.le
    have hneg_le : -fukNagaevC2 q * (t ^ 2 * (n : ℝ) / σ ^ 2) ≤
        -Real.log (2 * fukNagaevC1 q / δ) := by linarith
    calc
      fukNagaevC1 q * Real.exp (-fukNagaevC2 q * (t ^ 2 * (n : ℝ) / σ ^ 2))
          ≤ fukNagaevC1 q * Real.exp (-Real.log (2 * fukNagaevC1 q / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg_le) hc1_pos.le
      _ = fukNagaevC1 q * (δ / (2 * fukNagaevC1 q)) := by
            rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ.1), inv_div]
      _ = δ / 2 := by field_simp [hc1_pos.ne']
  have htail : P.real {ω | t < ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω‖} ≤ δ := by
    refine (hilbert_fukNagaev_tail hn hq h_indep h_meas h_memLp h_mean hσ hQ ht_pos
      h_sq h_q).trans ?_
    rw [mul_add]; linarith
  let f : Ω → ℝ := fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω‖
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i : Fin n, ξ i ω) P :=
    (Finset.univ.aemeasurable_sum fun i _ ↦ h_meas i).congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ ξ)
  have hf_meas : AEMeasurable f P :=
    (by fun_prop : Continuous fun x : H ↦ ‖(n : ℝ)⁻¹ • x‖).measurable.comp_aemeasurable hS_meas
  have hA_null : NullMeasurableSet {ω | f ω ≤ t} P := hf_meas.nullMeasurable measurableSet_Iic
  have hcompl : ({ω | f ω ≤ t} : Set Ω)ᶜ = {ω | t < f ω} := by ext ω; simp
  have h_eq : P.real {ω | t < f ω} = 1 - P.real {ω | f ω ≤ t} := by
    rw [← hcompl, probReal_compl_eq_one_sub₀ hA_null]
  linarith

/-- Nonnegative-moment convenience variant of `hilbert_fukNagaev_confidence` allowing `σ = 0` or
`Q = 0` (in which case all summands vanish almost surely). -/
theorem hilbert_fukNagaev_confidence_of_nonneg {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {n q : ℕ} (hn : 0 < n) (hq : 3 ≤ q) {ξ : Fin n → Ω → H} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, AEMeasurable (ξ i) P) (h_memLp : ∀ i, MemLp (ξ i) q P)
    (h_mean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    {σ Q δ : ℝ} (hσ : 0 ≤ σ) (hQ : 0 ≤ Q) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (h_sq : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (h_q : ∀ i, ∫ ω, ‖ξ i ω‖ ^ q ∂P ≤ Q) :
    1 - δ ≤ P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω‖ ≤
      max ((2 * fukNagaevC1 q * Q / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / q))
        (σ * √(Real.log (2 * fukNagaevC1 q / δ) / (fukNagaevC2 q * (n : ℝ))))} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  by_cases hdeg : σ = 0 ∨ Q = 0
  · have hzero : ∀ i : Fin n, ∀ᵐ ω ∂P, ξ i ω = 0 := by
      intro i
      rcases hdeg with rfl | rfl
      · have hint : Integrable (fun ω ↦ ‖ξ i ω‖ ^ 2) P :=
          ((h_memLp i).mono_exponent
            (by exact_mod_cast (le_trans (by decide : 2 ≤ 3) hq))).integrable_norm_pow (by norm_num)
        have h0_le : 0 ≤ ∫ ω, ‖ξ i ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
        have h_le0 : ∫ ω, ‖ξ i ω‖ ^ 2 ∂P ≤ 0 := by simpa using h_sq i
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp (le_antisymm h_le0 h0_le)
        filter_upwards [hae] with ω hω using norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
      · have hint : Integrable (fun ω ↦ ‖ξ i ω‖ ^ q) P :=
          (h_memLp i).integrable_norm_pow (by omega)
        have h0_le : 0 ≤ ∫ ω, ‖ξ i ω‖ ^ q ∂P :=
          integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) q
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) q) hint).mp
          (le_antisymm (h_q i) h0_le)
        filter_upwards [hae] with ω hω
        exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hω)
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, ξ i ω = 0 := eventually_all.mpr hzero
    have htau_nn : 0 ≤ max ((2 * fukNagaevC1 q * Q / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / q))
        (σ * √(Real.log (2 * fukNagaevC1 q / δ) / (fukNagaevC2 q * (n : ℝ)))) :=
      le_trans (mul_nonneg hσ (Real.sqrt_nonneg _)) (le_max_right _ _)
    have hmem : ∀ᵐ ω ∂P, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω‖ ≤
        max ((2 * fukNagaevC1 q * Q / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / q))
          (σ * √(Real.log (2 * fukNagaevC1 q / δ) / (fukNagaevC2 q * (n : ℝ)))) := by
      filter_upwards [hall] with ω hω
      simpa [hω] using htau_nn
    have hS_meas : AEMeasurable (fun ω ↦ ∑ i : Fin n, ξ i ω) P :=
      (Finset.univ.aemeasurable_sum fun i _ ↦ h_meas i).congr
        (Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ ξ)
    have hf_meas : AEMeasurable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω‖) P :=
      (by fun_prop : Continuous fun x : H ↦ ‖(n : ℝ)⁻¹ • x‖).measurable.comp_aemeasurable
        hS_meas
    have hnull : NullMeasurableSet {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω‖ ≤
        max ((2 * fukNagaevC1 q * Q / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / q))
          (σ * √(Real.log (2 * fukNagaevC1 q / δ) / (fukNagaevC2 q * (n : ℝ))))} P :=
      hf_meas.nullMeasurable measurableSet_Iic
    have hmeas_one : P.real {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω‖ ≤
        max ((2 * fukNagaevC1 q * Q / (δ * (n : ℝ) ^ (q - 1))) ^ ((1 : ℝ) / q))
          (σ * √(Real.log (2 * fukNagaevC1 q / δ) / (fukNagaevC2 q * (n : ℝ))))} = 1 := by
      rw [Measure.real, (mem_ae_iff_prob_eq_one₀ hnull).mp hmem, ENNReal.toReal_one]
    linarith [hδ.1]
  · push Not at hdeg
    exact hilbert_fukNagaev_confidence hn hq h_indep h_meas h_memLp h_mean
      (lt_of_le_of_ne hσ hdeg.1.symm) (lt_of_le_of_ne hQ hdeg.2.symm) hδ h_sq h_q

end AverageTailAndConfidence

end Papers.arxiv_2505_14214
