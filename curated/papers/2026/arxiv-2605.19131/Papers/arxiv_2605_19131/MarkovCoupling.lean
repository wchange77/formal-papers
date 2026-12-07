module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Becker, Konstantinos Panagiotou,
   "Limit Laws for Consensus Protocols on the Complete Graph", arXiv:2605.19131 (v2),
   https://arxiv.org/abs/2605.19131v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19131.MarkovChainAPI
public import Papers.arxiv_2605_19131.Protocols

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Consensus Symmetry, Absorbing Runtime API, and Runtime Stochastic Monotonicity

This module formalizes opinion-reversal symmetry (`Y_t = n - X_t`), the post-`t₁` leading-opinion
process (`leadProcess`), absorbing consensus states and almost-sure finite runtime (`R_n < ∞`),
folded-binomial stochastic monotonicity, the repaired runtime dominance theorem
`R_n(x' n) ≲ R_n(x n)` for `1/2 ≤ x ≤ x' ≤ 1`, and
a genuine-carrier counterexample to the unrepaired direction from Julian Becker and Konstantinos
Panagiotou, *Limit Laws for Consensus Protocols on the Complete Graph* (`arXiv:2605.19131v2`),
verified under standard Lean axioms.

## Main declarations

* `consensusLaw_sub_of_symm`, `IsConsensusProcess.minorityCount`, `leadProcess`:
  reversal symmetry.
* `IsConsensusProcess.consensusTimeENat_lt_top_ae`,
  `IsConsensusProcess.measureReal_consensusTime_le`,
  `IsConsensusProcess.measureReal_le_consensusTime_int`,
  `IsConsensusProcess.dominatingOpinion_eq_some_ae`: almost-sure consensus, runtime
  identities/decomposition, and dominating-opinion dichotomy.
* `foldMax`, `measureReal_le_foldMax_binomial_mono`, `IsConsensusProcess.stochLe_majorityCount`,
  `stochLe_consensusTime_of_le`, `not_stochLe_consensusTime_unrepaired_witness`: folded-binomial
  monotonicity, `M_t ≲ M'_t`, repaired Lemma 1.12 (`R_n(x' n) ≲ R_n(x n)`), and counterexample.

## Source correspondence & formalization notes

* Section 1.1 (`\label{ssec:model}`, `main.tex:143–151, 178`): `minorityCount`, `absorbing_ae`,
  `consensusTimeENat_lt_top_ae`, `dominatingOpinion_eq_some_ae`.
* Section 1.2 (`\label{sec: proof overview}`, `main.tex:406–411, 511–515`) and Section 2.5
  (`\label{subsec: proof of lower and upper bound runtime}`, `main.tex:986–1014`): `leadProcess`,
  `stochLe_majorityCount`, `stochLe_consensusTime_of_le`.
* **Formalization note**: `\label{lem: lower and upper bound runtime}` writes
  `R_n(x n) ≲ R_n(x' n)` for `1/2 ≤ x ≤ x' ≤ 1`. Increasing `x'` increases `M_t`, decreasing `R_n`
  (`R_n(x' n) ≲ R_n(x n)`). `not_stochLe_consensusTime_unrepaired_witness` refutes
  `R_n(x n) ≲ R_n(x' n)` on `kMajUpdate 3` (`n = 2`, `x = 1/2`, `x' = 1`); see
  `Papers/arxiv_2605_19131/README.md`.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology unitInterval

/-- Discrete measurable space structure on `Opinion`. -/
instance instMeasurableSpaceOpinion : MeasurableSpace Opinion := ⊤

/-- Every subset of `Opinion` is measurable. -/
instance instDiscreteMeasurableSpaceOpinion : DiscreteMeasurableSpace Opinion :=
  ⟨fun _ ↦ trivial⟩

/-- Discrete measurable space structure on `Option Opinion`. -/
instance instMeasurableSpaceOptionOpinion : MeasurableSpace (Option Opinion) := ⊤

/-- Every subset of `Option Opinion` is measurable. -/
instance instDiscreteMeasurableSpaceOptionOpinion : DiscreteMeasurableSpace (Option Opinion) :=
  ⟨fun _ ↦ trivial⟩

/-! ### Internal Majority-Type Update Helpers -/

private lemma IsMajorityTypeWith.map_half {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) : f (1 / 2) = 1 / 2 := by
  linarith [hf.symm (1 / 2) ⟨by norm_num, by norm_num⟩]

private lemma IsMajorityTypeWith.map_zero {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) : f 0 = 0 := by
  obtain ⟨c, hc⟩ := hf.isBigO_zero.bound
  have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h0 : ‖f 0 - β * (0 : ℝ) ^ m‖ ≤ c * ‖(0 : ℝ) ^ (m + 1)‖ := mem_of_mem_nhdsWithin hmem hc
  have hm0 : m ≠ 0 := by have := hf.two_le_m; omega
  simpa [hm0] using h0

private lemma IsMajorityTypeWith.map_one {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) : f 1 = 1 := by
  have h := hf.symm 0 ⟨le_rfl, zero_le_one⟩
  rw [sub_zero, hf.map_zero] at h; linarith

private lemma IsMajorityTypeWith.monotoneOn_Icc_half {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) : MonotoneOn f (Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.1 with rfl | hypos
  · rw [le_antisymm hxy hx.1]
  · have ht0 : 0 ≤ x / y := div_nonneg hx.1 hypos.le
    have ht1 : x / y ≤ 1 := (div_le_one hypos).2 hxy
    have hcomb : (1 - x / y) • (0 : ℝ) + (x / y) • y = x := by
      simp [smul_eq_mul, div_mul_cancel₀ _ hypos.ne']
    have hconv := hf.convexOn.2 ⟨le_rfl, by norm_num⟩ hy (sub_nonneg.2 ht1) ht0 (by ring)
    rw [hcomb, hf.map_zero] at hconv
    simp only [smul_eq_mul, mul_zero, zero_add] at hconv
    exact hconv.trans (mul_le_of_le_one_left (hf.mapsTo ⟨hy.1, hy.2.trans (by norm_num)⟩).1 ht1)

private lemma IsMajorityTypeWith.monotoneOn_Icc {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) : MonotoneOn f (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  by_cases hy2 : y ≤ 1 / 2
  · exact hf.monotoneOn_Icc_half ⟨hx.1, hxy.trans hy2⟩ ⟨hy.1, hy2⟩ hxy
  · push Not at hy2
    by_cases hx2 : 1 / 2 ≤ x
    · have hle := hf.monotoneOn_Icc_half (a := 1 - y) (b := 1 - x)
        ⟨by linarith [hy.2], by linarith⟩ ⟨by linarith [hx.2], by linarith⟩ (by linarith)
      linarith [hf.symm x hx, hf.symm y hy]
    · push Not at hx2
      have hl := hf.monotoneOn_Icc_half (a := x) (b := 1 / 2)
        ⟨hx.1, hx2.le⟩ ⟨by norm_num, le_rfl⟩ hx2.le
      have hr := hf.monotoneOn_Icc_half (a := 1 - y) (b := 1 / 2)
        ⟨by linarith [hy.2], by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
      rw [hf.map_half] at hl hr; linarith [hf.symm y hy]

/-! ### Opinion-Reversal Symmetry (`minorityCount`) and Leading-Opinion Process (`leadProcess`) -/

private def natClampFin (n k : ℕ) : Fin (n + 1) :=
  ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private noncomputable def finBinomial (n : ℕ) (p : unitInterval) : Measure (Fin (n + 1)) :=
  (binomial n p).map (natClampFin n)

private instance instIsProbabilityMeasureFinBinomial (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (finBinomial n p) :=
  ⟨by rw [finBinomial, Measure.map_apply Measurable.of_discrete MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

private lemma finBinomial_map_val (n : ℕ) (p : unitInterval) :
    (finBinomial n p).map Fin.val = binomial n p := by
  rw [finBinomial, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hae : (Fin.val ∘ natClampFin n) =ᵐ[binomial n p] id := by
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial n p))] with k hk
    exact Nat.min_eq_left hk
  rw [Measure.map_congr hae, Measure.map_id]

private lemma finBinomial_singleton (n : ℕ) (p : unitInterval) (i : Fin (n + 1)) :
    finBinomial n p {i} = binomial n p {i.1} := by
  rw [← finBinomial_map_val n p,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  congr 1; ext j; simp [Fin.ext_iff]

private lemma finBinomial_map_rev (n : ℕ) (p : unitInterval) :
    (finBinomial n p).map Fin.rev = finBinomial n (unitInterval.symm p) := by
  refine Measure.ext_of_singleton fun i ↦ ?_
  have hpre : Fin.rev ⁻¹' ({i} : Set (Fin (n + 1))) = {Fin.rev i} := by
    ext j; simp [Fin.rev_eq_iff]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton i), hpre,
    finBinomial_singleton, finBinomial_singleton, binomial_singleton, binomial_singleton]
  have hi : i.1 ≤ n := Nat.le_of_lt_succ i.2
  rw [Fin.val_rev, Nat.succ_sub_succ, Nat.choose_symm hi, Nat.sub_sub_self hi,
    unitInterval.coe_symm_eq, sub_sub_cancel]
  congr 1; ring

private lemma clampedUpdateProb_sub_of_symm {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, 1 - f (1 - x) = f x) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (n : ℝ)) :
    clampedUpdateProb f n ((n : ℝ) - x) = unitInterval.symm (clampedUpdateProb f n x) := by
  apply Subtype.ext
  have hnx : (n : ℝ) - x ∈ Icc (0 : ℝ) (n : ℝ) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiv : x / (n : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 hpos.le, (div_le_one hpos).2 hx.2⟩
  rw [coe_clampedUpdateProb_of_mem_Icc hf hn hnx, unitInterval.coe_symm_eq,
    coe_clampedUpdateProb_of_mem_Icc hf hn hx,
    show ((n : ℝ) - x) / (n : ℝ) = 1 - x / (n : ℝ) by field_simp [hpos.ne']]
  linarith [hsym (x / (n : ℝ)) hdiv]

private noncomputable def finConsensusKernel (f : ℝ → ℝ) (n : ℕ) :
    Kernel (Fin (n + 1)) (Fin (n + 1)) where
  toFun i := finBinomial n (clampedUpdateProb f n (i.1 : ℝ))
  measurable' := Measurable.of_discrete

private instance instIsMarkovKernelFinConsensusKernel (f : ℝ → ℝ) (n : ℕ) :
    IsMarkovKernel (finConsensusKernel f n) :=
  ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (finBinomial n _))⟩

/-- Opinion-reversal symmetry of `consensusLaw`: under a symmetric `[0, 1]`-preserving update
function `f`, reflecting `w t ↦ n - w t` sends `consensusLaw f n x₀` to
`consensusLaw f n (n - x₀)` for `1 ≤ n` and `x₀ ∈ [0, n]`. -/
theorem consensusLaw_sub_of_symm {f : ℝ → ℝ} (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, 1 - f (1 - x) = f x) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) (n : ℝ)) :
    (consensusLaw f n x₀).map (fun w t ↦ (n : ℝ) - w t) = consensusLaw f n ((n : ℝ) - x₀) := by
  have hval_law (p : unitInterval) :
      (markovChainLaw (finBinomial n p) (finConsensusKernel f n)).map (fun w t ↦ (w t).1) =
        markovChainLaw (binomial n p) (natConsensusKernel f n) := by
    rw [Measure.markovChainLaw_map_comp _ _ (natConsensusKernel f n) Measurable.of_discrete,
      finBinomial_map_val]
    intro i; simp [finConsensusKernel, finBinomial_map_val]
  have hrev_law :
      (markovChainLaw (finBinomial n (clampedUpdateProb f n x₀))
        (finConsensusKernel f n)).map (fun w t ↦ Fin.rev (w t)) =
        markovChainLaw (finBinomial n (clampedUpdateProb f n ((n : ℝ) - x₀)))
          (finConsensusKernel f n) := by
    rw [Measure.markovChainLaw_map_comp _ _ (finConsensusKernel f n) Measurable.of_discrete]
    · rw [finBinomial_map_rev, clampedUpdateProb_sub_of_symm hf hsym hn hx₀]
    · intro i
      have hi : (i.1 : ℝ) ∈ Icc 0 (n : ℝ) :=
        ⟨Nat.cast_nonneg _, Nat.cast_le.2 (Nat.le_of_lt_succ i.2)⟩
      change (finBinomial n (clampedUpdateProb f n (i.1 : ℝ))).map Fin.rev =
        finBinomial n (clampedUpdateProb f n ((Fin.rev i).1 : ℝ))
      rw [finBinomial_map_rev, Fin.val_rev, Nat.succ_sub_succ,
        Nat.cast_sub (Nat.le_of_lt_succ i.2), clampedUpdateProb_sub_of_symm hf hsym hn hi]
  have hm_sub : Measurable (fun (w : ℕ → ℝ) t ↦ (n : ℝ) - w t) :=
    measurable_pi_iff.2 fun t ↦ measurable_const.sub (measurable_pi_apply t)
  have hm_val : Measurable (fun (w : ℕ → Fin (n + 1)) t ↦ (w t).1) :=
    measurable_pi_iff.2 fun t ↦ Measurable.of_discrete.comp (measurable_pi_apply t)
  have hm_rev : Measurable (fun (w : ℕ → Fin (n + 1)) t ↦ Fin.rev (w t)) :=
    measurable_pi_iff.2 fun t ↦
      (Measurable.of_discrete (f := Fin.rev)).comp (measurable_pi_apply t)
  rw [consensusLaw_def, ← hval_law, consensusLaw_def, ← hval_law, ← hrev_law,
    Measure.map_map hm_sub (measurable_prependInit x₀),
    Measure.map_map (hm_sub.comp (measurable_prependInit x₀)) hm_val,
    Measure.map_map (measurable_prependInit ((n : ℝ) - x₀)) hm_val,
    Measure.map_map ((measurable_prependInit ((n : ℝ) - x₀)).comp hm_val) hm_rev]
  congr 1; funext w t
  cases t <;> simp [Fin.val_rev, Nat.succ_sub_succ, Nat.cast_sub (Nat.le_of_lt_succ (w _).2)]

/-- Opinion-reversal symmetry for `minorityCount`: if `X` is a consensus process starting from
`x₀ ∈ [0, n]` under symmetric `f`, then `Y_t = n - X_t` is a consensus process starting from
`n - x₀`. -/
theorem IsConsensusProcess.minorityCount {f : ℝ → ℝ} (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, 1 - f (1 - x) = f x) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) (n : ℝ)) {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P) :
    IsConsensusProcess f n ((n : ℝ) - x₀) (Papers.arxiv_2605_19131.minorityCount n X) P := by
  rw [isConsensusProcess_iff]
  have hm_sub : Measurable (fun (w : ℕ → ℝ) t ↦ (n : ℝ) - w t) :=
    measurable_pi_iff.2 fun t ↦ measurable_const.sub (measurable_pi_apply t)
  have hcomp : (fun ω t ↦ Papers.arxiv_2605_19131.minorityCount n X t ω) =
      (fun (w : ℕ → ℝ) t ↦ (n : ℝ) - w t) ∘ fun ω t ↦ X t ω := by funext ω t; simp
  rw [hcomp, ← consensusLaw_sub_of_symm hf hsym hn hx₀]
  exact (hasLaw_map hm_sub.aemeasurable).comp hX.hasLaw

/-- Post-`t₁` trajectory of whichever opinion leads at round `t₁` (choosing `X` when
`X_{t₁} ≥ n / 2` and `Y` when `X_{t₁} < n / 2`), formalizing the symmetry reduction at
Section 1.2, line 407. -/
noncomputable def leadProcess {Ω : Type*} (n t₁ : ℕ) (X : ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) : ℝ :=
  if (n : ℝ) / 2 ≤ X t₁ ω then X (t₁ + s) ω else minorityCount n X (t₁ + s) ω

/-- Definitional unfolding of `leadProcess`. -/
theorem leadProcess_def {Ω : Type*} (n t₁ : ℕ) (X : ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) :
    leadProcess n t₁ X s ω =
      if (n : ℝ) / 2 ≤ X t₁ ω then X (t₁ + s) ω else minorityCount n X (t₁ + s) ω := by rfl

@[simp]
theorem leadProcess_zero {Ω : Type*} (n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    leadProcess n t₁ X 0 ω = majorityCount n X t₁ ω := by
  simp only [leadProcess, Nat.add_zero, majorityCount_apply, minorityCount_apply]
  split_ifs with h <;> [rw [max_eq_left (by linarith)]; rw [max_eq_right (by linarith)]]

/-- For every state, `majorityCount n X t ω ≥ n / 2`. -/
theorem half_le_majorityCount {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    (n : ℝ) / 2 ≤ majorityCount n X t ω := by
  rw [majorityCount_apply]
  exact le_max_iff.2 ((le_total ((n : ℝ) / 2) (X t ω)).imp id fun h ↦ by linarith)

/-- Extended-natural runtime of `leadProcess n t₁ X` equals that of the shifted trajectory
`s ↦ X (t₁ + s)`. -/
@[simp]
theorem consensusTimeENat_leadProcess {Ω : Type*} (n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    consensusTimeENat n (leadProcess n t₁ X) ω =
      consensusTimeENat n (fun s ω' ↦ X (t₁ + s) ω') ω := by
  rw [consensusTimeENat_def, consensusTimeENat_def]; congr 1; ext s
  simp only [leadProcess, minorityCount_apply, mem_ofPred_eq]
  split_ifs <;> [rfl; rw [sub_sub_cancel, or_comm]]

/-- Natural runtime of `leadProcess n t₁ X` equals that of the shifted trajectory
`s ↦ X (t₁ + s)`. -/
@[simp]
theorem consensusTime_leadProcess {Ω : Type*} (n t₁ : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    consensusTime n (leadProcess n t₁ X) ω = consensusTime n (fun s ω' ↦ X (t₁ + s) ω') ω := by
  rw [consensusTime_def, consensusTime_def, consensusTimeENat_leadProcess]

/-- Conditional path law of `leadProcess n t₁ X` given `{majorityCount n X t₁ = m₀}` (`t₁ ≥ 1`,
`m₀ ≤ n`, `n / 2 ≤ m₀`): under symmetric `f`, the post-`t₁` leading-opinion trajectory follows
`consensusLaw f n m₀`. -/
theorem IsConsensusProcess.measure_majorityCount_eq_inter_leadProcess {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, 1 - f (1 - x) = f x) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₁ : ℕ} (ht₁ : 1 ≤ t₁) {m₀ : ℕ} (hm₀_le : m₀ ≤ n)
    (hm₀_ge : (n : ℝ) / 2 ≤ (m₀ : ℝ)) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P ({ω | majorityCount n X t₁ ω = (m₀ : ℝ)} ∩
        {ω | (fun s ↦ leadProcess n t₁ X s ω) ∈ B}) =
      P {ω | majorityCount n X t₁ ω = (m₀ : ℝ)} * consensusLaw f n (m₀ : ℝ) B := by
  rcases eq_or_lt_of_le hm₀_ge with hm₀_eq | hm₀_gt
  · have hMaj : ({ω : Ω | majorityCount n X t₁ ω = (m₀ : ℝ)} : Set Ω) =
        {ω | X t₁ ω = (m₀ : ℝ)} := by
      ext ω; simp only [majorityCount_apply, mem_ofPred_eq, ← hm₀_eq]
      exact ⟨fun h ↦ by rcases max_choice (X t₁ ω) ((n : ℝ) - X t₁ ω) with hm | hm <;> linarith,
        fun h ↦ by rw [h]; exact max_eq_left (by linarith)⟩
    have hInter : ({ω : Ω | X t₁ ω = (m₀ : ℝ)} ∩ {ω | (fun s ↦ leadProcess n t₁ X s ω) ∈ B}) =
        ({ω | X t₁ ω = (m₀ : ℝ)} ∩ {ω | (fun s ↦ X (t₁ + s) ω) ∈ B}) := by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, leadProcess]
      exact and_congr_right fun hEq ↦ by simp [show (n : ℝ) / 2 ≤ X t₁ ω by linarith]
    rw [hMaj, hInter]; exact hX.measure_eval_eq_inter_shift ht₁ m₀ hB
  · set E₁ : Set Ω := {ω | X t₁ ω = (m₀ : ℝ)}
    set E₂ : Set Ω := {ω | X t₁ ω = ((n - m₀ : ℕ) : ℝ)}
    have hcast_sub : ((n - m₀ : ℕ) : ℝ) = (n : ℝ) - (m₀ : ℝ) := Nat.cast_sub hm₀_le
    have hMaj : ({ω : Ω | majorityCount n X t₁ ω = (m₀ : ℝ)} : Set Ω) = E₁ ∪ E₂ := by
      ext ω; simp only [E₁, E₂, majorityCount_apply, hcast_sub, mem_ofPred_eq, mem_union]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hx ↦ by rw [hx]; exact max_eq_left (by linarith))
        (fun hx ↦ by rw [hx, sub_sub_cancel]; exact max_eq_right (by linarith))⟩
      rcases le_total ((n : ℝ) - X t₁ ω) (X t₁ ω) with hle | hle
      · exact Or.inl (by rwa [max_eq_left hle] at h)
      · exact Or.inr (by rw [max_eq_right hle] at h; linarith)
    have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.2 fun ω h1 h2 ↦
      by change X t₁ ω = _ at h1 h2; linarith
    have hL₁ : E₁ ∩ {ω | (fun s ↦ leadProcess n t₁ X s ω) ∈ B} =
        E₁ ∩ {ω | (fun s ↦ X (t₁ + s) ω) ∈ B} := by
      ext ω; simp only [E₁, mem_inter_iff, mem_ofPred_eq, leadProcess]
      exact and_congr_right fun hEq ↦ by simp [show (n : ℝ) / 2 ≤ X t₁ ω by linarith]
    have hL₂ : E₂ ∩ {ω | (fun s ↦ leadProcess n t₁ X s ω) ∈ B} =
        E₂ ∩ {ω | (fun s ↦ X (t₁ + s) ω) ∈ (fun (w : ℕ → ℝ) s ↦ (n : ℝ) - w s) ⁻¹' B} := by
      ext ω; simp only [E₂, mem_inter_iff, mem_ofPred_eq, mem_preimage, leadProcess,
        minorityCount_apply]
      exact and_congr_right fun hEq ↦ by simp [show ¬ (n : ℝ) / 2 ≤ X t₁ ω by linarith]
    have hm_sub : Measurable (fun (w : ℕ → ℝ) s ↦ (n : ℝ) - w s) :=
      measurable_pi_iff.2 fun s ↦ measurable_const.sub (measurable_pi_apply s)
    have hB_sub : consensusLaw f n ((n - m₀ : ℕ) : ℝ)
        ((fun (w : ℕ → ℝ) s ↦ (n : ℝ) - w s) ⁻¹' B) = consensusLaw f n (m₀ : ℝ) B := by
      have hsym_law := consensusLaw_sub_of_symm hf hsym hn
        ⟨Nat.cast_nonneg _, Nat.cast_le.2 (Nat.sub_le n m₀)⟩
      rw [show (n : ℝ) - ((n - m₀ : ℕ) : ℝ) = (m₀ : ℝ) by rw [hcast_sub]; ring] at hsym_law
      rw [← hsym_law, Measure.map_apply hm_sub hB]
    have hE₂_null : NullMeasurableSet E₂ P := hX.aemeasurable_path.nullMeasurable
      ((measurableSet_singleton _).preimage (measurable_pi_apply t₁))
    have hpre_sub : ({ω : Ω | (fun s ↦ X (t₁ + s) ω) ∈
          (fun (w : ℕ → ℝ) s ↦ (n : ℝ) - w s) ⁻¹' B} : Set Ω) =
        (fun ω t ↦ X t ω) ⁻¹' (shiftPath t₁ ⁻¹'
          ((fun (w : ℕ → ℝ) s ↦ (n : ℝ) - w s) ⁻¹' B)) := by ext ω; simp [shiftPath_apply]
    have hE₂B_null : NullMeasurableSet (E₂ ∩ {ω | (fun s ↦ X (t₁ + s) ω) ∈
        (fun (w : ℕ → ℝ) s ↦ (n : ℝ) - w s) ⁻¹' B}) P :=
      hE₂_null.inter (hpre_sub ▸ hX.aemeasurable_path.nullMeasurable
        ((hB.preimage hm_sub).preimage (measurable_shiftPath t₁)))
    rw [hMaj, union_inter_distrib_right, hL₁, hL₂,
      measure_union₀ hE₂B_null (hdisj.mono inter_subset_left inter_subset_left).aedisjoint,
      measure_union₀ hE₂_null hdisj.aedisjoint, hX.measure_eval_eq_inter_shift ht₁ m₀ hB,
      hX.measure_eval_eq_inter_shift ht₁ (n - m₀) (hB.preimage hm_sub), hB_sub, add_mul]

/-- Real-valued version of `measure_majorityCount_eq_inter_leadProcess`. -/
theorem IsConsensusProcess.measureReal_majorityCount_eq_inter_leadProcess {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, 1 - f (1 - x) = f x) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₁ : ℕ} (ht₁ : 1 ≤ t₁) {m₀ : ℕ} (hm₀_le : m₀ ≤ n)
    (hm₀_ge : (n : ℝ) / 2 ≤ (m₀ : ℝ)) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P.real ({ω | majorityCount n X t₁ ω = (m₀ : ℝ)} ∩
        {ω | (fun s ↦ leadProcess n t₁ X s ω) ∈ B}) =
      P.real {ω | majorityCount n X t₁ ω = (m₀ : ℝ)} *
        (consensusLaw f n (m₀ : ℝ)).real B := by
  let _ := hX.isProbabilityMeasure
  simp only [measureReal_def,
    hX.measure_majorityCount_eq_inter_leadProcess hf hsym hn ht₁ hm₀_le hm₀_ge hB,
    ENNReal.toReal_mul]

/-! ### Absorbing States, Almost-Sure Termination, and `dominatingOpinion` API -/

private lemma consensusLaw_eval_one (f : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    consensusLaw f n x₀ {w | w 1 ∈ S} = Bin(ℝ, n, clampedUpdateProb f n x₀) S := by
  have h := (isConsensusProcess_coordProcess f n x₀).hasLaw_eval_one.map_eq
  rw [← h, Measure.map_apply (measurable_coordProcess 1) hS]
  congr 1; ext w; simp

private lemma consensusTimeENat_le_natCast_iff {Ω : Type*} {n t : ℕ} {X : ℕ → Ω → ℝ} {ω : Ω} :
    consensusTimeENat n X ω ≤ (t : ℕ∞) ↔
      ∃ s ≤ t, X s ω = (n : ℝ) ∨ minorityCount n X s ω = (n : ℝ) := by
  rw [consensusTimeENat_def]
  refine ⟨fun h ↦ ?_, fun ⟨s, hst, hs⟩ ↦ (biInf_le _ hs).trans (Nat.cast_le.2 hst)⟩
  by_contra! hno
  have hge : ((t + 1 : ℕ) : ℕ∞) ≤
      ⨅ s ∈ {s : ℕ | X s ω = (n : ℝ) ∨ minorityCount n X s ω = (n : ℝ)}, (s : ℕ∞) :=
    le_iInf₂ fun s hs ↦ Nat.cast_le.2 (not_lt.1 fun hlt ↦
      hs.elim (hno s (Nat.lt_succ_iff.1 hlt)).1 (hno s (Nat.lt_succ_iff.1 hlt)).2)
  exact absurd (Nat.cast_le.1 (hge.trans h)) (by omega)

private lemma consensusTimeENat_eq_top_iff {Ω : Type*} {n : ℕ} {X : ℕ → Ω → ℝ} {ω : Ω} :
    consensusTimeENat n X ω = ⊤ ↔
      ∀ s : ℕ, X s ω ≠ (n : ℝ) ∧ minorityCount n X s ω ≠ (n : ℝ) := by
  rw [consensusTimeENat_def, iInf_eq_top]
  simp only [iInf_eq_top, ENat.natCast_ne_top, imp_false, mem_ofPred_eq, not_or]

private lemma consensusTimeENat_eq_natCast_iff {Ω : Type*} {n t : ℕ} {X : ℕ → Ω → ℝ} {ω : Ω} :
    consensusTimeENat n X ω = (t : ℕ∞) ↔
      (X t ω = (n : ℝ) ∨ minorityCount n X t ω = (n : ℝ)) ∧
        ∀ s < t, X s ω ≠ (n : ℝ) ∧ minorityCount n X s ω ≠ (n : ℝ) := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, hprev⟩ ↦ le_antisymm
      (consensusTimeENat_le_natCast_iff.2 ⟨t, le_rfl, ht⟩) ?_⟩
  · have habs {s : ℕ} (hs : s < t) (h1 : X s ω = n ∨ minorityCount n X s ω = n) : False :=
      absurd (Nat.cast_le.1 <| h ▸ consensusTimeENat_le_natCast_iff.2 ⟨s, le_rfl, h1⟩) (by omega)
    obtain ⟨s, hst, hs⟩ := consensusTimeENat_le_natCast_iff.1 h.le
    exact ⟨(eq_or_lt_of_le hst).elim (· ▸ hs) fun hlt ↦ (habs hlt hs).elim,
      fun s hs ↦ ⟨fun h1 ↦ habs hs (Or.inl h1), fun h2 ↦ habs hs (Or.inr h2)⟩⟩
  · rw [consensusTimeENat_def]
    exact le_iInf₂ fun s hs ↦ Nat.cast_le.2
      (not_lt.1 fun hlt ↦ hs.elim (hprev s hlt).1 (hprev s hlt).2)

private lemma max_sub_eq_self_iff {n : ℕ} {x : ℝ} :
    max x ((n : ℝ) - x) = (n : ℝ) ↔ x = (n : ℝ) ∨ (n : ℝ) - x = (n : ℝ) :=
  ⟨fun h ↦ (max_choice x ((n : ℝ) - x)).imp (fun hx ↦ hx.symm.trans h) (fun hx ↦ hx.symm.trans h),
    fun h ↦ h.elim (fun h ↦ h ▸ max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (fun h ↦ by rw [show x = 0 by linarith, sub_zero]; exact max_eq_right (Nat.cast_nonneg _))⟩

/-- Consensus is reached in finite time almost surely for every `f`, `n`, and `x₀`. -/
theorem IsConsensusProcess.consensusTimeENat_lt_top_ae {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) :
    ∀ᵐ ω ∂P, consensusTimeENat n X ω < ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · filter_upwards [hX.exists_nat_le_eval_succ_ae 0] with ω ⟨k, hk, hEq⟩
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    exact lt_of_le_of_lt
      (consensusTimeENat_le_natCast_iff.2 ⟨1, le_rfl, Or.inl (by simpa using hEq)⟩)
      (ENat.natCast_lt_top 1)
  · have hbin_surv (p : unitInterval) :
        Bin(ℝ, n, p).real {(0 : ℝ), (n : ℝ)}ᶜ ≤ 1 - (1 / 2 : ℝ) ^ n := by
      rw [probReal_compl_eq_one_sub ((measurableSet_singleton (n : ℝ)).insert 0)]
      suffices (1 / 2 : ℝ) ^ n ≤ Bin(ℝ, n, p).real {(0 : ℝ), (n : ℝ)} by linarith
      rcases le_total (p : ℝ) (1 / 2) with hp | hp
      · exact (pow_le_pow_left₀ (by norm_num) (by linarith) n).trans <|
          (map_cast_binomial_real_zero n p).symm.trans_le (measureReal_mono fun _ hz ↦ Or.inl hz)
      · exact (pow_le_pow_left₀ (by norm_num) hp n).trans <|
          (map_cast_binomial_real_self n p).symm.trans_le (measureReal_mono fun _ hz ↦ Or.inr hz)
    have hcoord := isConsensusProcess_coordProcess f n x₀
    let S_bad : Set ℝ := {(0 : ℝ), (n : ℝ)}ᶜ
    have hS_bad : MeasurableSet S_bad := ((measurableSet_singleton (n : ℝ)).insert 0).compl
    let surv (m : ℕ) : Set (ℕ → ℝ) := ⋂ s ∈ Finset.Icc 1 m, (fun w ↦ w s) ⁻¹' S_bad
    have hsurv_meas (m : ℕ) : MeasurableSet (surv m) :=
      Finset.measurableSet_biInter _ fun s _ ↦ hS_bad.preimage (measurable_pi_apply s)
    have hsurv_bound (m : ℕ) :
        (consensusLaw f n x₀).real (surv m) ≤ (1 - (1 / 2 : ℝ) ^ n) ^ m := by
      induction m with
      | zero =>
        rw [show surv 0 = Set.univ from Set.eq_univ_of_forall fun _ ↦ by
            simp only [surv, mem_iInter, Finset.mem_Icc]; exact fun _ h ↦ absurd h.1 (by omega),
          probReal_univ, pow_zero]
      | succ m ih =>
        cases m with
        | zero =>
          rw [show surv 1 = {w : ℕ → ℝ | w 1 ∈ S_bad} by
              ext w; simp only [surv, mem_iInter, Finset.mem_Icc, mem_preimage, mem_ofPred_eq]
              exact ⟨fun h ↦ h 1 ⟨le_rfl, le_rfl⟩, fun h s hs ↦ (by omega : s = 1) ▸ h⟩,
            pow_one, measureReal_def, consensusLaw_eval_one f n x₀ hS_bad, ← measureReal_def]
          exact hbin_surv _
        | succ r =>
          set t₀ : ℕ := r + 1
          have ht₀ : 1 ≤ t₀ := by omega
          let A : Set (Fin (t₀ + 1) → ℝ) := ⋂ i ∈
            (Finset.univ : Finset (Fin (t₀ + 1))).filter (1 ≤ ·.1), (fun v ↦ v i) ⁻¹' S_bad
          let pref : (ℕ → ℝ) → (Fin (t₀ + 1) → ℝ) := fun w i ↦ coordProcess i.1 w
          let A_k (k : ℕ) : Set (Fin (t₀ + 1) → ℝ) := A ∩ {v | v (Fin.last t₀) = (k : ℝ)}
          have hA_k_meas (k : ℕ) : MeasurableSet (A_k k) :=
            (Finset.measurableSet_biInter _
              fun i _ ↦ hS_bad.preimage (measurable_pi_apply i)).inter
              ((measurableSet_singleton _).preimage (measurable_pi_apply _))
          have hpre_eq (k : ℕ) : pref ⁻¹' A_k k = surv t₀ ∩ {w | w t₀ = (k : ℝ)} := by
            ext w; simp only [A_k, A, pref, surv, coordProcess_apply, mem_preimage, mem_inter_iff,
              mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
              mem_ofPred_eq, Fin.val_last]
            exact and_congr_left' ⟨fun h s hs ↦ h ⟨s, by omega⟩ hs.1,
              fun h ⟨s, _⟩ hs ↦ h s ⟨hs, by omega⟩⟩
          have hae_prev : surv t₀ =ᵐ[consensusLaw f n x₀] ⋃ k ∈ Finset.Iic n, pref ⁻¹' A_k k := by
            filter_upwards [hcoord.exists_nat_eq_ae ht₀] with w ⟨k, hk, hEq⟩
            simp only [coordProcess_apply, hpre_eq, mem_iUnion, Finset.mem_Iic,
              mem_inter_iff, mem_ofPred_eq] at hEq ⊢
            exact ⟨fun hw ↦ ⟨k, hk, hw, hEq⟩, fun ⟨_, _, hw, _⟩ ↦ hw⟩
          have hae_next : surv (r + 2) =ᵐ[consensusLaw f n x₀]
              ⋃ k ∈ Finset.Iic n, pref ⁻¹' A_k k ∩ coordProcess (t₀ + 1) ⁻¹' S_bad := by
            filter_upwards [hcoord.exists_nat_eq_ae ht₀] with w ⟨k, hk, hEq⟩
            simp only [hpre_eq, mem_inter_iff, mem_preimage, mem_iUnion,
              Finset.mem_Iic, mem_ofPred_eq, coordProcess_apply, surv, mem_iInter,
              Finset.mem_Icc] at hEq ⊢
            exact ⟨fun h ↦ ⟨k, hk, ⟨fun s hs ↦ h s ⟨hs.1, by omega⟩, hEq⟩,
              h (t₀ + 1) ⟨by omega, le_rfl⟩⟩, fun ⟨_, _, ⟨hw, _⟩, hw1⟩ s hs ↦
              (eq_or_lt_of_le hs.2).elim (· ▸ hw1) fun h ↦ hw s ⟨hs.1, by omega⟩⟩
          have hdisj1 : Pairwise fun i j : ℕ ↦ Disjoint (pref ⁻¹' A_k i) (pref ⁻¹' A_k j) :=
            fun i j hij ↦ Set.disjoint_left.2 fun w h₁ h₂ ↦ hij (Nat.cast_injective
              ((by simpa [A_k, pref] using h₁.2 : w t₀ = (i : ℝ)).symm.trans
                (by simpa [A_k, pref] using h₂.2 : w t₀ = (j : ℝ))))
          have hm1 (k : ℕ) : MeasurableSet (pref ⁻¹' A_k k) := (hpre_eq k).symm ▸
            (hsurv_meas t₀).inter ((measurableSet_singleton _).preimage (measurable_pi_apply t₀))
          calc (consensusLaw f n x₀).real (surv (r + 2))
              = ∑ k ∈ Finset.Iic n, (consensusLaw f n x₀).real
                  (pref ⁻¹' A_k k ∩ coordProcess (t₀ + 1) ⁻¹' S_bad) := by
                  rw [measureReal_congr hae_next, measureReal_biUnion_finset
                    (fun _ _ _ _ hij ↦ (hdisj1 hij).mono inter_subset_left inter_subset_left)
                    fun k _ ↦ (hm1 k).inter (hS_bad.preimage (measurable_coordProcess (t₀ + 1)))]
            _ = ∑ k ∈ Finset.Iic n, (consensusLaw f n x₀).real (pref ⁻¹' A_k k) *
                  Bin(ℝ, n, clampedUpdateProb f n (k : ℝ)).real S_bad :=
                  Finset.sum_congr rfl fun k _ ↦ hcoord.measureReal_prefix_inter_eval_succ
                    ht₀ k (hA_k_meas k) (fun _ h ↦ h.2) hS_bad
            _ ≤ ∑ k ∈ Finset.Iic n, (consensusLaw f n x₀).real (pref ⁻¹' A_k k) *
                  (1 - (1 / 2 : ℝ) ^ n) := Finset.sum_le_sum fun k _ ↦
                  mul_le_mul_of_nonneg_left (hbin_surv _) measureReal_nonneg
            _ = (consensusLaw f n x₀).real (surv t₀) * (1 - (1 / 2 : ℝ) ^ n) := by
                  rw [← Finset.sum_mul, ← measureReal_biUnion_finset
                    (fun _ _ _ _ hij ↦ hdisj1 hij) (fun k _ ↦ hm1 k), measureReal_congr hae_prev]
            _ ≤ (1 - (1 / 2 : ℝ) ^ n) ^ t₀ * (1 - (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_right
                  ih (sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num)))
            _ = (1 - (1 / 2 : ℝ) ^ n) ^ (r + 2) := by dsimp only [t₀]; rw [← pow_succ]
    let E_top : Set (ℕ → ℝ) := {w | consensusTimeENat n coordProcess w = ⊤}
    have hE_eq : E_top = ⋂ s : ℕ, (fun w : ℕ → ℝ ↦ w s) ⁻¹' S_bad := by
      ext w; simp only [E_top, S_bad, consensusTimeENat_eq_top_iff, coordProcess_apply,
        minorityCount_apply, mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff,
        mem_insert_iff, mem_singleton_iff, not_or, ne_eq, sub_eq_self]
      exact forall_congr' fun _ ↦ and_comm
    have hE_real : (consensusLaw f n x₀).real E_top = 0 := le_antisymm (ge_of_tendsto
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 (pow_le_one₀ (by norm_num)
        (by norm_num))) (sub_lt_self _ (pow_pos (by norm_num) n)))
      (Eventually.of_forall fun m ↦ (measureReal_mono fun w hw ↦ by
        simp only [surv, mem_iInter]; intro s _; rw [hE_eq, mem_iInter] at hw; exact hw s
      ).trans (hsurv_bound m))) measureReal_nonneg
    have hE_zero : consensusLaw f n x₀ E_top = 0 := by
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff,
        or_iff_left (measure_ne_top _ _)] at hE_real
    rw [ae_iff, show ({ω | ¬ consensusTimeENat n X ω < ⊤} : Set Ω) =
          (fun ω t ↦ X t ω) ⁻¹' E_top by
        ext ω; simp [E_top, lt_top_iff_ne_top, consensusTimeENat_eq_top_iff, coordProcess_apply,
          minorityCount_apply],
      hX.measure_path_preimage (hE_eq ▸ MeasurableSet.iInter fun s ↦
        hS_bad.preimage (measurable_pi_apply s)), hE_zero]

/-- Product-space measurability of `canonicalRuntime n` on path space `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_canonicalRuntime (n : ℕ) : Measurable (canonicalRuntime n) := by
  refine measurable_to_countable' fun t ↦ ?_
  let hit (s : ℕ) : Set (ℕ → ℝ) := (fun w ↦ w s) ⁻¹' {(0 : ℝ), (n : ℝ)}
  have hhit (s : ℕ) : MeasurableSet (hit s) :=
    ((measurableSet_singleton (n : ℝ)).insert 0).preimage (measurable_pi_apply s)
  have h_nat (k : ℕ) : MeasurableSet {w | consensusTimeENat n coordProcess w = (k : ℕ∞)} :=
    (show {w | consensusTimeENat n coordProcess w = (k : ℕ∞)} =
        hit k ∩ ⋂ s ∈ Finset.range k, (hit s)ᶜ by
      ext w; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_range,
        mem_compl_iff, consensusTimeENat_eq_natCast_iff, coordProcess_apply, minorityCount_apply,
        ne_eq, sub_eq_self, hit, mem_preimage, mem_insert_iff, mem_singleton_iff, not_or]
      exact and_congr or_comm (forall₂_congr fun _ _ ↦ and_comm)) ▸
      (hhit k).inter (Finset.measurableSet_biInter _ fun s _ ↦ (hhit s).compl)
  have h_top : MeasurableSet {w | consensusTimeENat n coordProcess w = ⊤} :=
    (show {w | consensusTimeENat n coordProcess w = ⊤} = ⋂ s : ℕ, (hit s)ᶜ by
      ext w; simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, consensusTimeENat_eq_top_iff,
        coordProcess_apply, minorityCount_apply, ne_eq, hit, mem_preimage, mem_insert_iff,
        mem_singleton_iff, not_or, sub_eq_self]
      exact forall_congr' fun _ ↦ and_comm) ▸ MeasurableSet.iInter fun s ↦ (hhit s).compl
  rcases eq_or_ne t 0 with rfl | ht
  · rw [show canonicalRuntime n ⁻¹' {0} = {w | consensusTimeENat n coordProcess w = (0 : ℕ∞)} ∪
        {w | consensusTimeENat n coordProcess w = ⊤} by
      ext w; change consensusTime n coordProcess w = 0 ↔ _
      simp [consensusTime_def, ENat.toNat_eq_zero]]
    exact (h_nat 0).union h_top
  · rw [show canonicalRuntime n ⁻¹' {t} = {w | consensusTimeENat n coordProcess w = (t : ℕ∞)} by
      ext w; change consensusTime n coordProcess w = t ↔ _
      simp [consensusTime_def, ENat.toNat_eq_iff ht]]
    exact h_nat t

/-- Almost-everywhere measurability of `consensusTime n X` for any consensus process. -/
theorem IsConsensusProcess.aemeasurable_consensusTime {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) : AEMeasurable (consensusTime n X) P := by
  have hcomp : consensusTime n X = canonicalRuntime n ∘ fun ω t ↦ X t ω := by
    funext ω; change consensusTime n X ω = consensusTime n coordProcess (fun t ↦ X t ω)
    simp only [consensusTime_def, consensusTimeENat_def, coordProcess_apply, minorityCount_apply]
  rw [hcomp]; exact (measurable_canonicalRuntime n).comp_aemeasurable hX.aemeasurable_path

/-- Product-space measurability of `dominatingOpinion n coordProcess` on path space `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_dominatingOpinion_coordProcess (n : ℕ) :
    Measurable (dominatingOpinion n coordProcess) := by
  refine measurable_to_countable' fun d ↦ ?_
  have hreach (c : ℝ) : MeasurableSet {w : ℕ → ℝ | ∃ t : ℕ, w t = c} :=
    (show {w : ℕ → ℝ | ∃ t, w t = c} = ⋃ t, (fun w ↦ w t) ⁻¹' {c} by ext w; simp) ▸
      MeasurableSet.iUnion fun t ↦ (measurableSet_singleton _).preimage (measurable_pi_apply t)
  have hX : MeasurableSet (dominatingOpinion n coordProcess ⁻¹' {some Opinion.X}) :=
    (show dominatingOpinion n coordProcess ⁻¹' {some Opinion.X} =
        {w | ∃ t, w t = (n : ℝ)} ∩ {w | ∃ t, w t = 0}ᶜ by
      ext w; simp [dominatingOpinion_eq_some_X_iff, sub_eq_self]) ▸
      (hreach n).inter (hreach 0).compl
  have hY : MeasurableSet (dominatingOpinion n coordProcess ⁻¹' {some Opinion.Y}) :=
    (show dominatingOpinion n coordProcess ⁻¹' {some Opinion.Y} =
        {w | ∃ t, w t = 0} ∩ {w | ∃ t, w t = (n : ℝ)}ᶜ by
      ext w; simp [dominatingOpinion_eq_some_Y_iff, sub_eq_self]) ▸
      (hreach 0).inter (hreach n).compl
  rcases d with _ | (_ | _)
  · rw [show dominatingOpinion n coordProcess ⁻¹' {none} =
        (dominatingOpinion n coordProcess ⁻¹' {some Opinion.X} ∪
          dominatingOpinion n coordProcess ⁻¹' {some Opinion.Y})ᶜ by
      ext w; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_union]
      generalize dominatingOpinion n coordProcess w = d; rcases d with _ | (_ | _) <;> simp]
    exact (hX.union hY).compl
  · exact hX
  · exact hY

/-- Almost-everywhere measurability of `dominatingOpinion n X` for any consensus process. -/
theorem IsConsensusProcess.aemeasurable_dominatingOpinion {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) : AEMeasurable (dominatingOpinion n X) P := by
  have hcomp : dominatingOpinion n X = dominatingOpinion n coordProcess ∘ fun ω t ↦ X t ω := by
    funext ω
    have hX_iff : dominatingOpinion n X ω = some Opinion.X ↔
        dominatingOpinion n coordProcess (fun t ↦ X t ω) = some Opinion.X := by
      simp only [dominatingOpinion_eq_some_X_iff, coordProcess_apply, minorityCount_apply]
    have hY_iff : dominatingOpinion n X ω = some Opinion.Y ↔
        dominatingOpinion n coordProcess (fun t ↦ X t ω) = some Opinion.Y := by
      simp only [dominatingOpinion_eq_some_Y_iff, coordProcess_apply, minorityCount_apply]
    dsimp only [Function.comp_apply]
    cases h1 : dominatingOpinion n X ω with
    | none => cases h2 : dominatingOpinion n coordProcess (fun t ↦ X t ω) with
      | none => rfl | some b => cases b <;> simp [h1, h2] at hX_iff hY_iff
    | some a => cases h2 : dominatingOpinion n coordProcess (fun t ↦ X t ω) with
      | none => cases a <;> simp [h1, h2] at hX_iff hY_iff
      | some b => cases a <;> cases b <;> simp [h1, h2] at hX_iff hY_iff ⊢
  rw [hcomp]
  exact (measurable_dominatingOpinion_coordProcess n).comp_aemeasurable hX.aemeasurable_path

private lemma ae_forall_ge_of_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ} {c : ℝ}
    (hstep0 : P.real (Y 0 ⁻¹' {c} ∩ Y 1 ⁻¹' {c}ᶜ) = 0)
    (hsteps : ∀ s : ℕ, P.real (Y (s + 1) ⁻¹' {c} ∩ Y (s + 2) ⁻¹' {c}ᶜ) = 0) :
    ∀ᵐ ω ∂P, ∀ t u : ℕ, t ≤ u → Y t ω = c → Y u ω = c := by
  have hstep (t : ℕ) : ∀ᵐ ω ∂P, Y t ω = c → Y (t + 1) ω = c := by
    have hprob0 : P.real (Y t ⁻¹' {c} ∩ Y (t + 1) ⁻¹' {c}ᶜ) = 0 := by
      cases t with | zero => exact hstep0 | succ s => exact hsteps s
    have hmeas0 : P (Y t ⁻¹' {c} ∩ Y (t + 1) ⁻¹' {c}ᶜ) = 0 := by
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff,
        or_iff_left (measure_ne_top _ _)] at hprob0
    rw [ae_iff]; convert hmeas0 using 2; ext ω; simp
  filter_upwards [ae_all_iff.2 hstep] with ω hω t u htu ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htu
  induction k with
  | zero => simpa using ht | succ k ih => exact hω (t + k) (ih (Nat.le_add_right t k))

private lemma absorbing_const_ae {f : ℝ → ℝ} {n c : ℕ}
    (hbin : Bin(ℝ, n, clampedUpdateProb f n (c : ℝ)).real {(c : ℝ)} = 1)
    {x₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) :
    ∀ᵐ ω ∂P, ∀ t u : ℕ, t ≤ u → X t ω = (c : ℝ) → X u ω = (c : ℝ) := by
  let _ := hX.isProbabilityMeasure
  let _ : IsProbabilityMeasure Bin(ℝ, n, clampedUpdateProb f n (c : ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
  have hcompl : Bin(ℝ, n, clampedUpdateProb f n (c : ℝ)).real {(c : ℝ)}ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _), hbin, sub_self]
  refine ae_forall_ge_of_step ?_ fun s ↦ ?_
  · rcases eq_or_ne x₀ (c : ℝ) with rfl | hne
    · rw [hX.measureReal_eval_zero_inter_one (measurableSet_singleton (c : ℝ)).compl, hcompl]
    · have hae : (X 0 ⁻¹' {(c : ℝ)} ∩ X 1 ⁻¹' {(c : ℝ)}ᶜ : Set Ω) =ᵐ[P] ∅ := by
        filter_upwards [hX.eval_zero_ae] with ω h0
        simp only [preimage_compl, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_compl_iff,
          mem_empty_iff_false, iff_false, not_and, Decidable.not_not, h0]
        exact fun h ↦ absurd h hne
      rw [measureReal_congr hae, measureReal_empty]
  · rw [hX.measureReal_eval_eq_inter_succ (Nat.succ_pos s) c
      (measurableSet_singleton (c : ℝ)).compl, hcompl, mul_zero]

/-- Once `X` reaches `n`, it remains at `n` almost surely (`f(1) = 1`). -/
theorem IsConsensusProcess.absorbing_X_ae {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf1 : f 1 = 1) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) :
    ∀ᵐ ω ∂P, ∀ t u : ℕ, t ≤ u → X t ω = (n : ℝ) → X u ω = (n : ℝ) :=
  absorbing_const_ae (c := n) (by
    rw [map_cast_binomial_real_self, coe_clampedUpdateProb_of_mem_Icc hf hn
      ⟨Nat.cast_nonneg n, le_rfl⟩, div_self (Nat.cast_pos.2 hn).ne', hf1, one_pow]) hX

/-- Once `X` reaches `0`, it remains at `0` almost surely (`f(0) = 0`). -/
theorem IsConsensusProcess.absorbing_zero_ae {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) :
    ∀ᵐ ω ∂P, ∀ t u : ℕ, t ≤ u → X t ω = 0 → X u ω = 0 := by
  simpa using absorbing_const_ae (c := 0) (by
    rw [Nat.cast_zero, map_cast_binomial_real_zero, coe_clampedUpdateProb_of_mem_Icc hf hn
      ⟨le_rfl, Nat.cast_nonneg n⟩, zero_div, hf0, sub_zero, one_pow]) hX

/-- Once `minorityCount n X` reaches `n`, it remains at `n` almost surely (`f(0) = 0`). -/
theorem IsConsensusProcess.absorbing_minorityCount_ae {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) :
    ∀ᵐ ω ∂P, ∀ t u : ℕ, t ≤ u → Papers.arxiv_2605_19131.minorityCount n X t ω = (n : ℝ) →
      Papers.arxiv_2605_19131.minorityCount n X u ω = (n : ℝ) := by
  filter_upwards [hX.absorbing_zero_ae hf hf0 hn] with ω hω t u htu ht
  simp only [minorityCount_apply] at ht ⊢; rw [hω t u htu (by linarith), sub_zero]

/-- Once `majorityCount n X` reaches `n`, it remains at `n` almost surely (`f(0) = 0`,
`f(1) = 1`). -/
theorem IsConsensusProcess.absorbing_ae {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P) :
    ∀ᵐ ω ∂P, ∀ t u : ℕ, t ≤ u → majorityCount n X t ω = (n : ℝ) →
      majorityCount n X u ω = (n : ℝ) := by
  filter_upwards [hX.absorbing_X_ae hf hf1 hn, hX.absorbing_zero_ae hf hf0 hn]
    with ω h1 h0 t u htu ht
  simp only [majorityCount_apply] at ht ⊢
  rcases max_sub_eq_self_iff.1 ht with hx | hy
  · rw [h1 t u htu hx]; exact max_sub_eq_self_iff.2 (Or.inl rfl)
  · rw [h0 t u htu (by linarith)]; exact max_sub_eq_self_iff.2 (Or.inr (by ring))

/-- Convenience version of `absorbing_ae` for `IsMajorityTypeWith` update functions. -/
theorem IsConsensusProcess.absorbing_ae_of_isMajorityType {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) :
    ∀ᵐ ω ∂P, ∀ t u : ℕ, t ≤ u → majorityCount n X t ω = (n : ℝ) →
      majorityCount n X u ω = (n : ℝ) :=
  hX.absorbing_ae hf.mapsTo hf.map_zero hf.map_one hn

/-- Almost surely, `(consensusTime n X ω : ℕ∞) = consensusTimeENat n X ω` and consensus is
attained at round `consensusTime n X ω`. -/
theorem IsConsensusProcess.consensusTime_natCast_ae {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) :
    ∀ᵐ ω ∂P, (consensusTime n X ω : ℕ∞) = consensusTimeENat n X ω ∧
      (X (consensusTime n X ω) ω = (n : ℝ) ∨
        Papers.arxiv_2605_19131.minorityCount n X (consensusTime n X ω) ω = (n : ℝ)) := by
  filter_upwards [hX.consensusTimeENat_lt_top_ae] with ω hlt
  have hcoe : (consensusTime n X ω : ℕ∞) = consensusTimeENat n X ω := by
    rw [consensusTime_def, ENat.natCast_toNat hlt.ne]
  exact ⟨hcoe, (consensusTimeENat_eq_natCast_iff.1 hcoe.symm).1⟩

/-- Almost-sure equivalence `consensusTime n X ω ≤ t ↔ majorityCount n X t ω = n`. -/
theorem IsConsensusProcess.consensusTime_le_iff_majorityCount_ae {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P) (t : ℕ) :
    ∀ᵐ ω ∂P, consensusTime n X ω ≤ t ↔ majorityCount n X t ω = (n : ℝ) := by
  filter_upwards [hX.consensusTime_natCast_ae, hX.absorbing_ae hf hf0 hf1 hn] with ω
    ⟨hcoe, hhit⟩ habs
  refine ⟨fun hle ↦ habs (consensusTime n X ω) t hle (by
      rw [majorityCount_apply]
      exact max_sub_eq_self_iff.2 (by simpa [minorityCount_apply] using hhit)), fun hm ↦ ?_⟩
  rw [majorityCount_apply] at hm
  have hle := consensusTimeENat_le_natCast_iff.2
    ⟨t, le_rfl, by simpa only [minorityCount_apply] using max_sub_eq_self_iff.1 hm⟩
  rwa [← hcoe, Nat.cast_le] at hle

/-- Almost-sure equivalence `t < consensusTime n X ω ↔ majorityCount n X t ω < n` when
`x₀ ∈ [0, n]`. -/
theorem IsConsensusProcess.lt_consensusTime_iff_majorityCount_ae {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) (n : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) (t : ℕ) :
    ∀ᵐ ω ∂P, t < consensusTime n X ω ↔ majorityCount n X t ω < (n : ℝ) := by
  filter_upwards [hX.consensusTime_le_iff_majorityCount_ae hf hf0 hf1 hn t,
    hX.eval_mem_Icc_ae hx₀ t] with ω hle hmem
  have hmaj_le : majorityCount n X t ω ≤ (n : ℝ) := by
    rw [majorityCount_apply]; exact max_le hmem.2 (by linarith [hmem.1])
  rw [← not_le, hle]; exact ⟨fun hne ↦ lt_of_le_of_ne hmaj_le hne, ne_of_lt⟩

/-- Exact identity `P(R_n ≤ t) = P(M_t = n)`. -/
theorem IsConsensusProcess.measureReal_consensusTime_le {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P) (t : ℕ) :
    P.real {ω | consensusTime n X ω ≤ t} = P.real {ω | majorityCount n X t ω = (n : ℝ)} :=
  measureReal_congr (by
    filter_upwards [hX.consensusTime_le_iff_majorityCount_ae hf hf0 hf1 hn t] with ω hω
    simpa only [eq_iff_iff, mem_ofPred_eq] using hω)

/-- Exact identity for `P(k ≤ R_n)` (`k : ℕ`). -/
theorem IsConsensusProcess.measureReal_le_consensusTime_nat {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) (n : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) (k : ℕ) :
    P.real {ω | k ≤ consensusTime n X ω} =
      if k = 0 then 1 else P.real {ω | majorityCount n X (k - 1) ω < (n : ℝ)} := by
  let _ := hX.isProbabilityMeasure
  cases k with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), show ({ω : Ω | 0 ≤ consensusTime n X ω} :
        Set Ω) = Set.univ by ext ω; exact iff_true_intro (Nat.zero_le _), probReal_univ]
  | succ t =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact measureReal_congr (by
      filter_upwards [hX.lt_consensusTime_iff_majorityCount_ae hf hf0 hf1 hn hx₀ t] with ω hω
      simpa only [eq_iff_iff, mem_ofPred_eq, Nat.succ_le_iff] using hω)

/-- Exact identity for `P(s ≤ R_n)` (`s : ℤ`). -/
theorem IsConsensusProcess.measureReal_le_consensusTime_int {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) (n : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) (s : ℤ) :
    P.real {ω | (s : ℝ) ≤ (consensusTime n X ω : ℝ)} =
      if s ≤ 0 then 1 else P.real {ω | majorityCount n X (s.toNat - 1) ω < (n : ℝ)} := by
  let _ := hX.isProbabilityMeasure
  by_cases hs : s ≤ 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
      show ({ω : Ω | (s : ℝ) ≤ (consensusTime n X ω : ℝ)} : Set Ω) = Set.univ by
        ext ω; simpa using (Int.cast_nonpos.2 hs).trans (Nat.cast_nonneg (consensusTime n X ω)),
      probReal_univ]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs),
      show ({ω : Ω | (s : ℝ) ≤ (consensusTime n X ω : ℝ)} : Set Ω) =
        {ω | s.toNat ≤ consensusTime n X ω} by
        ext ω; simp only [mem_ofPred_eq]
        rw [show (s : ℝ) = (s.toNat : ℝ) from
            by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm, Nat.cast_le],
      hX.measureReal_le_consensusTime_nat hf hf0 hf1 hn hx₀ s.toNat,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Post-`t₁` runtime decomposition: on `{majorityCount n X t₁ < n}`, almost surely
`consensusTime n X ω = t₁ + consensusTime n (leadProcess n t₁ X) ω`. -/
theorem IsConsensusProcess.consensusTime_eq_add_leadProcess_ae {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) (n : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) (t₁ : ℕ) :
    ∀ᵐ ω ∂P, majorityCount n X t₁ ω < (n : ℝ) →
      consensusTime n X ω = t₁ + consensusTime n (leadProcess n t₁ X) ω := by
  filter_upwards [hX.consensusTime_natCast_ae,
    hX.lt_consensusTime_iff_majorityCount_ae hf hf0 hf1 hn hx₀ t₁] with ω ⟨hcoe, hhit⟩ hlt hm
  have ht₁R : t₁ < consensusTime n X ω := hlt.2 hm
  set R : ℕ := consensusTime n X ω
  have hshift_eq : consensusTimeENat n (fun s ω' ↦ X (t₁ + s) ω') ω = ((R - t₁ : ℕ) : ℕ∞) :=
    le_antisymm (consensusTimeENat_le_natCast_iff.2
      ⟨R - t₁, le_rfl, by simpa only [minorityCount_apply, Nat.add_sub_of_le ht₁R.le] using hhit⟩)
      (by rw [consensusTimeENat_def]; refine le_iInf₂ fun s hs ↦ Nat.cast_le.2 ?_
          have hleR := consensusTimeENat_le_natCast_iff.2
            ⟨t₁ + s, le_rfl, by simpa [minorityCount_apply] using hs⟩
          rw [← hcoe, Nat.cast_le] at hleR; omega)
  rw [consensusTime_leadProcess, consensusTime_def, hshift_eq, ENat.toNat_natCast]; omega

/-- Markov runtime decomposition at round `t₁ ≥ 1` on `{majorityCount n X t₁ = m₀}` (`m₀ < n`,
`n / 2 ≤ m₀`) for all `s : ℤ`. -/
theorem IsConsensusProcess.measureReal_majorityCount_eq_inter_consensusTime_ge {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, 1 - f (1 - x) = f x) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) (n : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₁ : ℕ} (ht₁ : 1 ≤ t₁) {m₀ : ℕ} (hm₀_lt : m₀ < n)
    (hm₀_ge : (n : ℝ) / 2 ≤ (m₀ : ℝ)) (s : ℤ) :
    P.real ({ω | majorityCount n X t₁ ω = (m₀ : ℝ)} ∩
        {ω | (t₁ : ℝ) + (s : ℝ) ≤ (consensusTime n X ω : ℝ)}) =
      P.real {ω | majorityCount n X t₁ ω = (m₀ : ℝ)} *
        (consensusLaw f n (m₀ : ℝ)).real {w | (s : ℝ) ≤ (canonicalRuntime n w : ℝ)} := by
  let B : Set (ℕ → ℝ) := {w : ℕ → ℝ | (s : ℝ) ≤ (canonicalRuntime n w : ℝ)}
  have hB : MeasurableSet B := measurableSet_Ici.preimage
    ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_canonicalRuntime n))
  rw [measureReal_congr (t := {ω | majorityCount n X t₁ ω = (m₀ : ℝ)} ∩
      {ω | (fun u ↦ leadProcess n t₁ X u ω) ∈ B}) (by
    filter_upwards [hX.consensusTime_eq_add_leadProcess_ae hf hf0 hf1 hn hx₀ t₁] with ω hω
    simp only [B, mem_inter_iff, mem_ofPred_eq]
    refine and_congr_right fun hEq ↦ ?_
    have hR := hω (hEq.symm ▸ (by exact_mod_cast hm₀_lt : (m₀ : ℝ) < (n : ℝ)))
    have hcan : canonicalRuntime n (fun u ↦ leadProcess n t₁ X u ω) =
        consensusTime n (leadProcess n t₁ X) ω := by
      change consensusTime n coordProcess (fun u ↦ leadProcess n t₁ X u ω) = _
      simp only [consensusTime_def, consensusTimeENat_def, coordProcess_apply,
        minorityCount_apply]
    rw [hR, Nat.cast_add, hcan]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)]
  exact hX.measureReal_majorityCount_eq_inter_leadProcess hf hsym hn ht₁ hm₀_lt.le hm₀_ge hB

/-- Almost-sure dichotomy for `dominatingOpinion n X`: under `f(0) = 0, f(1) = 1` and `1 ≤ n`,
almost surely `dominatingOpinion n X ω` is either `some Opinion.X` (iff `X` reaches `n`) or
`some Opinion.Y` (iff `Y` reaches `n`). -/
theorem IsConsensusProcess.dominatingOpinion_eq_some_ae {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P) :
    ∀ᵐ ω ∂P,
      (dominatingOpinion n X ω = some Opinion.X ∨ dominatingOpinion n X ω = some Opinion.Y) ∧
      (dominatingOpinion n X ω = some Opinion.X ↔ ∃ t : ℕ, X t ω = (n : ℝ)) ∧
      (dominatingOpinion n X ω = some Opinion.Y ↔
        ∃ t : ℕ, Papers.arxiv_2605_19131.minorityCount n X t ω = (n : ℝ)) := by
  filter_upwards [hX.consensusTime_natCast_ae, hX.absorbing_X_ae hf hf1 hn,
    hX.absorbing_minorityCount_ae hf hf0 hn] with ω ⟨_, hhit⟩ habsX habsY
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hdisj : ¬ ((∃ t : ℕ, X t ω = (n : ℝ)) ∧
      (∃ t : ℕ, Papers.arxiv_2605_19131.minorityCount n X t ω = (n : ℝ))) := by
    rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    have hX_max := habsX t₁ (max t₁ t₂) (le_max_left _ _) ht₁
    have hY_max := habsY t₂ (max t₁ t₂) (le_max_right _ _) ht₂
    simp only [minorityCount_apply] at hY_max; linarith
  have hX_iff : dominatingOpinion n X ω = some Opinion.X ↔ ∃ t : ℕ, X t ω = (n : ℝ) := by
    rw [dominatingOpinion_eq_some_X_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hy ↦ hdisj ⟨h, hy⟩⟩⟩
  have hY_iff : dominatingOpinion n X ω = some Opinion.Y ↔
      ∃ t : ℕ, Papers.arxiv_2605_19131.minorityCount n X t ω = (n : ℝ) := by
    rw [dominatingOpinion_eq_some_Y_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hx ↦ hdisj ⟨hx, h⟩⟩⟩
  exact ⟨hhit.elim (fun h ↦ Or.inl (hX_iff.2 ⟨_, h⟩)) (fun h ↦ Or.inr (hY_iff.2 ⟨_, h⟩)),
    hX_iff, hY_iff⟩

/-- If `X t = n`, then `dominatingOpinion n X = some Opinion.X` almost surely. -/
theorem IsConsensusProcess.dominatingOpinion_eq_some_X_of_eval_ae {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P) (t : ℕ) :
    ∀ᵐ ω ∂P, X t ω = (n : ℝ) → dominatingOpinion n X ω = some Opinion.X :=
  (hX.dominatingOpinion_eq_some_ae hf hf0 hf1 hn).mono fun _ ⟨_, h, _⟩ ht ↦ h.2 ⟨t, ht⟩

/-- If `Y t = n`, then `dominatingOpinion n X = some Opinion.Y` almost surely. -/
theorem IsConsensusProcess.dominatingOpinion_eq_some_Y_of_eval_ae {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P) (t : ℕ) :
    ∀ᵐ ω ∂P, Papers.arxiv_2605_19131.minorityCount n X t ω = (n : ℝ) →
      dominatingOpinion n X ω = some Opinion.Y :=
  (hX.dominatingOpinion_eq_some_ae hf hf0 hf1 hn).mono fun _ ⟨_, _, h⟩ ht ↦ h.2 ⟨t, ht⟩

/-- Lower bound `P(X t = n) ≤ P(D_n = X)`. -/
theorem IsConsensusProcess.measureReal_dominatingOpinion_eq_X {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P) (t : ℕ) :
    P.real {ω | X t ω = (n : ℝ)} ≤ P.real {ω | dominatingOpinion n X ω = some Opinion.X} := by
  let _ := hX.isProbabilityMeasure; rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae <|
    (hX.dominatingOpinion_eq_some_X_of_eval_ae hf hf0 hf1 hn t).mono fun _ h ↦ h)

/-- Lower bound `P(Y t = n) ≤ P(D_n = Y)`. -/
theorem IsConsensusProcess.measureReal_dominatingOpinion_eq_Y {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P) (t : ℕ) :
    P.real {ω | Papers.arxiv_2605_19131.minorityCount n X t ω = (n : ℝ)} ≤
      P.real {ω | dominatingOpinion n X ω = some Opinion.Y} := by
  let _ := hX.isProbabilityMeasure; rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae <|
    (hX.dominatingOpinion_eq_some_Y_of_eval_ae hf hf0 hf1 hn t).mono fun _ h ↦ h)

/-- Sum identity `P(D_n = X) + P(D_n = Y) = 1`. -/
theorem IsConsensusProcess.measureReal_dominatingOpinion_add_eq_one {f : ℝ → ℝ}
    (hf : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P) :
    P.real {ω | dominatingOpinion n X ω = some Opinion.X} +
      P.real {ω | dominatingOpinion n X ω = some Opinion.Y} = 1 := by
  let _ := hX.isProbabilityMeasure
  have hmY : NullMeasurableSet {ω | dominatingOpinion n X ω = some Opinion.Y} P :=
    hX.aemeasurable_dominatingOpinion.nullMeasurable (measurableSet_singleton _)
  have hdisj : Disjoint {ω | dominatingOpinion n X ω = some Opinion.X}
      {ω | dominatingOpinion n X ω = some Opinion.Y} :=
    Set.disjoint_left.2 fun _ (h1 : _ = _) (h2 : _ = _) ↦ absurd (h1.symm.trans h2) (by decide)
  rw [← measureReal_union₀ hmY hdisj.aedisjoint, measureReal_congr (t := Set.univ) (by
    filter_upwards [hX.dominatingOpinion_eq_some_ae hf hf0 hf1 hn] with ω ⟨hor, _, _⟩
    simpa [eq_iff_iff, mem_union, mem_univ] using hor), probReal_univ]

/-! ### Folded-Binomial Monotonicity, Majority-Count Dominance, and Lemma 1.12 -/

/-- Folded majority count `max x (n - x)` mapping an opinion count `x` to the majority count. -/
def foldMax (n : ℕ) (x : ℝ) : ℝ := max x ((n : ℝ) - x)

/-- Definitional unfolding of `foldMax`. -/
theorem foldMax_def (n : ℕ) (x : ℝ) : foldMax n x = max x ((n : ℝ) - x) := by rfl

@[simp]
theorem foldMax_apply (n : ℕ) (x : ℝ) : foldMax n x = max x ((n : ℝ) - x) := by rfl

/-- For every `x : ℝ`, `n / 2 ≤ foldMax n x`. -/
theorem half_le_foldMax (n : ℕ) (x : ℝ) : (n : ℝ) / 2 ≤ foldMax n x := by
  rw [foldMax_apply]; exact le_max_iff.2 ((le_total ((n : ℝ) / 2) x).imp id fun h ↦ by linarith)

/-- For `x ∈ [0, n]`, `foldMax n x ≤ n`. -/
theorem foldMax_le_of_mem_Icc {n : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (n : ℝ)) :
    foldMax n x ≤ (n : ℝ) := by
  rw [foldMax_apply]; exact max_le hx.2 (by linarith [hx.1])

/-- Measurability of `foldMax n`. -/
@[fun_prop]
theorem measurable_foldMax (n : ℕ) : Measurable (foldMax n) :=
  measurable_id.max (measurable_const.sub measurable_id)

private lemma ae_nat_le_map_cast_binomial (n : ℕ) (r : unitInterval) :
    ∀ᵐ y ∂Bin(ℝ, n, r), ∃ j ≤ n, y = (j : ℝ) := by
  have hmeas : MeasurableSet {y : ℝ | ∃ j ≤ n, y = (j : ℝ)} :=
    (show {y : ℝ | ∃ j ≤ n, y = (j : ℝ)} = ⋃ j ∈ Finset.Iic n, {(j : ℝ)} by ext y; simp) ▸
      Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_singleton _
  rw [ae_map_iff Measurable.of_discrete.aemeasurable hmeas]
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, r)))] with j hj
  exact ⟨j, hj, rfl⟩

private lemma isProbabilityMeasure_map_cast_binomial (n : ℕ) (r : unitInterval) :
    IsProbabilityMeasure Bin(ℝ, n, r) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance

private lemma map_cast_binomial_foldMax_symm (n : ℕ) (p : unitInterval) (z : ℝ) :
    Bin(ℝ, n, unitInterval.symm p).real {y | z ≤ foldMax n y} =
      Bin(ℝ, n, p).real {y | z ≤ foldMax n y} := by
  have hm : MeasurableSet {y : ℝ | z ≤ foldMax n y} :=
    measurableSet_Ici.preimage (measurable_foldMax n)
  have hlaw (q : unitInterval) :
      Bin(ℝ, n, q) = (finBinomial n q).map (fun i : Fin (n + 1) ↦ (i.1 : ℝ)) := by
    rw [← finBinomial_map_val n q, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [hlaw (unitInterval.symm p), ← finBinomial_map_rev n p,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete, hlaw p,
    map_measureReal_apply Measurable.of_discrete hm,
    map_measureReal_apply Measurable.of_discrete hm]
  congr 1; ext i
  simp [Fin.val_rev, Nat.succ_sub_succ, Nat.cast_sub (Nat.le_of_lt_succ i.2), or_comm]

private lemma map_cast_binomial_real_foldMax_eq (n k : ℕ) (hk : k ≤ n) (hk2 : n < 2 * k)
    (r : unitInterval) :
    Bin(ℝ, n, r).real {y | (k : ℝ) ≤ foldMax n y} =
      binomUpperTail n k (r : ℝ) + binomUpperTail n k (1 - (r : ℝ)) := by
  have hdisj : Disjoint (Finset.Icc k n) (Finset.Iic (n - k)) :=
    Finset.disjoint_left.2 fun j h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Iic] at h1 h2; omega
  have hae : ({y : ℝ | (k : ℝ) ≤ foldMax n y} : Set ℝ) =ᵐ[Bin(ℝ, n, r)]
      ⋃ j ∈ Finset.Icc k n ∪ Finset.Iic (n - k), {(j : ℝ)} := by
    filter_upwards [ae_nat_le_map_cast_binomial n r] with y ⟨j, hjn, hy⟩
    subst hy; simp only [mem_iUnion, Finset.mem_union, Finset.mem_Icc, Finset.mem_Iic,
      mem_singleton_iff, exists_prop, Nat.cast_inj, foldMax_apply, ← Nat.cast_sub hjn,
      ← Nat.cast_max, Nat.cast_le, le_max_iff]
    exact ⟨fun h ↦ ⟨j, h.imp (fun hkj ↦ ⟨hkj, hjn⟩) (fun hkj ↦ by omega), rfl⟩,
      fun ⟨i, hi, hij⟩ ↦ hij ▸ hi.imp And.left (fun hik ↦ by omega)⟩
  rw [measureReal_congr hae, measureReal_biUnion_finset
    (fun _ _ _ _ hij ↦ Set.disjoint_singleton.2 (by exact_mod_cast hij))
    (fun _ _ ↦ measurableSet_singleton _), Finset.sum_union hdisj, binomUpperTail_def,
    binomUpperTail_def]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ map_cast_binomial_real_singleton n j r)
    (Finset.sum_bij (fun j _ ↦ n - j)
      (fun j hj ↦ by simp only [Finset.mem_Iic, Finset.mem_Icc] at hj ⊢; omega)
      (fun i₁ h₁ i₂ h₂ _ ↦ by simp only [Finset.mem_Iic] at h₁ h₂; omega)
      (fun j hj ↦ ⟨n - j, by simp only [Finset.mem_Icc, Finset.mem_Iic] at hj ⊢; omega,
        by simp only [Finset.mem_Icc] at hj; omega⟩)
      fun j hj ↦ by
        have hjn : j ≤ n := (Finset.mem_Iic.1 hj).trans (Nat.sub_le n k)
        rw [map_cast_binomial_real_singleton, Nat.choose_symm hjn, Nat.sub_sub_self hjn,
          sub_sub_cancel]; ring)

/-- Folded-binomial tail monotonicity: if `1 / 2 ≤ p ≤ q ≤ 1`, then for every threshold `z : ℝ`,
`Bin(ℝ, n, p).real {y | z ≤ foldMax n y} ≤ Bin(ℝ, n, q).real {y | z ≤ foldMax n y}`. -/
theorem measureReal_le_foldMax_binomial_mono (n : ℕ) {p q : unitInterval}
    (hp : 1 / 2 ≤ (p : ℝ)) (hpq : (p : ℝ) ≤ (q : ℝ)) (z : ℝ) :
    Bin(ℝ, n, p).real {y | z ≤ foldMax n y} ≤ Bin(ℝ, n, q).real {y | z ≤ foldMax n y} := by
  let _ := isProbabilityMeasure_map_cast_binomial n p
  let _ := isProbabilityMeasure_map_cast_binomial n q
  rcases le_or_gt z ((n : ℝ) / 2) with hz_le | hz_gt
  · rw [show ({y : ℝ | z ≤ foldMax n y} : Set ℝ) = Set.univ from
      Set.eq_univ_of_forall fun y ↦ hz_le.trans (half_le_foldMax n y), probReal_univ,
      probReal_univ]
  · rcases lt_or_ge (n : ℝ) z with hnz | hzn
    · have hzero (r : unitInterval) : Bin(ℝ, n, r).real {y | z ≤ foldMax n y} = 0 := by
        rw [measureReal_congr (t := (∅ : Set ℝ)) (by
          filter_upwards [ae_nat_le_map_cast_binomial n r] with y ⟨j, hjn, hy⟩; subst hy
          simpa using not_le.2 <|
            (foldMax_le_of_mem_Icc ⟨Nat.cast_nonneg j, Nat.cast_le.2 hjn⟩).trans_lt hnz),
          measureReal_empty]
      rw [hzero p, hzero q]
    · set k : ℕ := ⌈z⌉₊
      have hk_pos : 1 ≤ k := Nat.ceil_pos.2 (lt_of_le_of_lt (by positivity) hz_gt)
      have hk_le : k ≤ n := Nat.ceil_le.2 hzn
      have hk2 : n < 2 * k := by
        have h1 : (n : ℝ) / 2 < (k : ℝ) := hz_gt.trans_le (Nat.le_ceil z)
        exact_mod_cast (show (n : ℝ) < ((2 * k : ℕ) : ℝ) by push_cast; linarith)
      have hceil_eq (r : unitInterval) : Bin(ℝ, n, r).real {y | z ≤ foldMax n y} =
          Bin(ℝ, n, r).real {y | (k : ℝ) ≤ foldMax n y} := by
        refine measureReal_congr ?_
        filter_upwards [ae_nat_le_map_cast_binomial n r] with y ⟨j, hjn, hy⟩
        subst hy; simp only [foldMax_apply, ← Nat.cast_sub hjn]
        rw [← Nat.cast_max, ← Nat.ceil_le, Nat.cast_le]
      rw [hceil_eq p, hceil_eq q, map_cast_binomial_real_foldMax_eq n k hk_le hk2 p,
        map_cast_binomial_real_foldMax_eq n k hk_le hk2 q]
      let g : ℝ → ℝ := fun x ↦ binomUpperTail n k x + binomUpperTail n k (1 - x)
      have hF := contDiff_binomUpperTail n k (n := 1)
      have hFc := hF.continuous; have hFd := hF.differentiable (by decide)
      have hg_cont : ContinuousOn g (Icc (1 / 2 : ℝ) 1) :=
        (hFc.add (hFc.comp (continuous_const.sub continuous_id))).continuousOn
      have hg_diff : DifferentiableOn ℝ g (interior (Icc (1 / 2 : ℝ) 1)) :=
        (hFd.add (hFd.comp ((differentiable_const 1).sub differentiable_id))).differentiableOn
      have hg_deriv : ∀ x ∈ interior (Icc (1 / 2 : ℝ) 1), 0 ≤ deriv g x := by
        intro x hx; rw [interior_Icc] at hx
        have hd : HasDerivAt g ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
            (x ^ (k - 1) * (1 - x) ^ (n - k) - (1 - x) ^ (k - 1) * x ^ (n - k))) x := by
          refine (((hasDerivAt_binomUpperTail hk_pos hk_le x).add
            ((hasDerivAt_binomUpperTail hk_pos hk_le (1 - x)).comp x
              ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)))).congr_of_eventuallyEq
                (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
          rw [sub_sub_cancel]; ring
        have hsplit (a b : ℝ) :
            a ^ (k - 1) * b ^ (n - k) = (a * b) ^ (n - k) * a ^ ((k - 1) - (n - k)) := by
          rw [mul_pow, mul_right_comm _ (b ^ (n - k)), ← pow_add]; congr 2; omega
        rw [hd.deriv]; refine mul_nonneg (by positivity) ?_
        rw [hsplit x (1 - x), hsplit (1 - x) x, mul_comm (1 - x) x, ← mul_sub]
        exact mul_nonneg (pow_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) _)
          (sub_nonneg.2 (pow_le_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1]) _))
      exact monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) 1) hg_cont hg_diff hg_deriv
        ⟨hp, p.2.2⟩ ⟨hp.trans hpq, q.2.2⟩ hpq

private lemma isStochasticallyDominated_of_forall_Ici (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hIci : ∀ z : ℝ, μ.real (Ici z) ≤ ν.real (Ici z)) : IsStochasticallyDominated μ ν := by
  rw [isStochasticallyDominated_iff_cdf_le]; intro x; rw [cdf_eq_real, cdf_eq_real]
  have hcompl (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : ρ.real (Iic x) = 1 - ρ.real (Ioi x) := by
    rw [← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]
  rw [hcompl μ, hcompl ν]; suffices μ.real (Ioi x) ≤ ν.real (Ioi x) by linarith
  have hIoi : Ioi x = ⋃ m : ℕ, Ici (x + 1 / ((m : ℝ) + 1)) := by
    ext y; simp only [mem_Ioi, mem_iUnion, mem_Ici]
    exact ⟨fun hxy ↦ (exists_nat_one_div_lt (sub_pos.2 hxy)).imp fun m hm ↦ by linarith,
      fun ⟨m, hm⟩ ↦ (lt_add_of_pos_right x (by positivity)).trans_le hm⟩
  have hmono : Monotone (fun m : ℕ ↦ Ici (x + 1 / ((m : ℝ) + 1))) := fun a b hab _ hz ↦
    hz.trans' (add_le_add le_rfl (one_div_le_one_div_of_le (Nat.cast_add_one_pos a)
      (add_le_add (Nat.cast_le.2 hab) le_rfl)))
  rw [measureReal_def, measureReal_def, hIoi]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [hmono.measure_iUnion, hmono.measure_iUnion]
  exact iSup_mono fun m ↦ by
    have hm := hIci (x + 1 / ((m : ℝ) + 1))
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)] at hm

/-- First-order stochastic dominance of folded binomials
`foldMax n Bin(n, p) ≼_st foldMax n Bin(n, q)` for `1 / 2 ≤ p ≤ q ≤ 1`. -/
theorem isStochasticallyDominated_map_foldMax_binomial (n : ℕ) {p q : unitInterval}
    (hp : 1 / 2 ≤ (p : ℝ)) (hpq : (p : ℝ) ≤ (q : ℝ)) :
    IsStochasticallyDominated (Bin(ℝ, n, p).map (foldMax n)) (Bin(ℝ, n, q).map (foldMax n)) := by
  let _ := isProbabilityMeasure_map_cast_binomial n p
  let _ := isProbabilityMeasure_map_cast_binomial n q
  let _ : IsProbabilityMeasure (Bin(ℝ, n, p).map (foldMax n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_foldMax n).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (Bin(ℝ, n, q).map (foldMax n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_foldMax n).aemeasurable).2 inferInstance
  refine isStochasticallyDominated_of_forall_Ici _ _ fun z ↦ ?_
  rw [map_measureReal_apply (measurable_foldMax n) measurableSet_Ici,
    map_measureReal_apply (measurable_foldMax n) measurableSet_Ici]
  exact measureReal_le_foldMax_binomial_mono n hp hpq z

private lemma measureReal_majorityCount_ge_eq {f : ℝ → ℝ} {n : ℕ} {y₀ : ℝ} {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {Y : ℕ → Ω₀ → ℝ} {Q : Measure Ω₀}
    (hY : IsConsensusProcess f n y₀ Y Q) (s : ℕ) (z : ℝ) :
    Q.real {ω | z ≤ majorityCount n Y s ω} =
      (consensusLaw f n y₀).real {w | z ≤ majorityCount n coordProcess s w} := by
  have hm : MeasurableSet {w : ℕ → ℝ | z ≤ majorityCount n coordProcess s w} := by
    simp only [majorityCount_apply]
    exact measurableSet_Ici.preimage ((measurable_foldMax n).comp (measurable_coordProcess s))
  rw [← hY.measureReal_path_preimage hm]
  congr 1; ext ω; simp only [mem_preimage, mem_ofPred_eq, majorityCount_apply, coordProcess_apply]

private lemma clampedUpdateProb_mono_half {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : (n : ℝ) / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ (n : ℝ)) :
    1 / 2 ≤ (clampedUpdateProb f n a : ℝ) ∧
      (clampedUpdateProb f n a : ℝ) ≤ (clampedUpdateProb f n b : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have ha_mem : a ∈ Icc (0 : ℝ) (n : ℝ) :=
    ⟨(by positivity : (0 : ℝ) ≤ (n : ℝ) / 2).trans ha, hab.trans hb⟩
  have hb_mem : b ∈ Icc (0 : ℝ) (n : ℝ) := ⟨ha_mem.1.trans hab, hb⟩
  have ha_div : a / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha_mem.1 hpos.le, (div_le_one hpos).2 ha_mem.2⟩
  have hb_div : b / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hb_mem.1 hpos.le, (div_le_one hpos).2 hb_mem.2⟩
  rw [coe_clampedUpdateProb_of_mem_Icc hf.mapsTo hn ha_mem,
    coe_clampedUpdateProb_of_mem_Icc hf.mapsTo hn hb_mem]
  refine ⟨?_, hf.monotoneOn_Icc ha_div hb_div (div_le_div_of_nonneg_right hab hpos.le)⟩
  rw [← hf.map_half]
  exact hf.monotoneOn_Icc ⟨by norm_num, by norm_num⟩ ha_div (by rw [le_div_iff₀ hpos]; linarith)

private lemma sum_range_sub_mul (T g : ℕ → ℝ) : ∀ m : ℕ,
    ∑ i ∈ Finset.range (m + 1), (T i - T (i + 1)) * g i =
      T 0 * g 0 - T (m + 1) * g m + ∑ i ∈ Finset.range m, T (i + 1) * (g (i + 1) - g i)
  | 0 => by simp; ring
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_sub_mul T g m, Finset.sum_range_succ]; ring

private lemma sum_Iic_sub_mul_le {n : ℕ} {T₀ T₁ g : ℕ → ℝ}
    (h0 : T₀ 0 = T₁ 0) (htop₀ : T₀ (n + 1) = 0) (htop₁ : T₁ (n + 1) = 0)
    (hT : ∀ i, T₀ (i + 1) ≤ T₁ (i + 1)) (hg : ∀ i < n, g i ≤ g (i + 1)) :
    ∑ i ∈ Finset.Iic n, (T₀ i - T₀ (i + 1)) * g i ≤
      ∑ i ∈ Finset.Iic n, (T₁ i - T₁ (i + 1)) * g i := by
  rw [← Nat.range_succ_eq_Iic, sum_range_sub_mul T₀ g n, sum_range_sub_mul T₁ g n,
    htop₀, htop₁, h0]
  simp only [zero_mul, sub_zero, add_le_add_iff_left]
  exact Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_right (hT i) (sub_nonneg.2 (hg i (Finset.mem_range.1 hi)))

/-- Majority-count stochastic monotonicity (`M_t(x₀) ≲ M_t(x₀')`) for
`(n : ℝ) / 2 ≤ x₀ ≤ x₀' ≤ n`. -/
theorem IsConsensusProcess.stochLe_majorityCount_of_le {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {n : ℕ} (hn : 1 ≤ n) {x₀ x₀' : ℝ}
    (hx₀_half : (n : ℝ) / 2 ≤ x₀) (hxx' : x₀ ≤ x₀') (hx₀'_le : x₀' ≤ (n : ℝ))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P)
    {X' : ℕ → Ω' → ℝ} {P' : Measure Ω'} (hX' : IsConsensusProcess f n x₀' X' P') (t : ℕ) :
    StochLe (majorityCount n X t) P (majorityCount n X' t) P' := by
  suffices hcoord : ∀ t : ℕ, StochLe (majorityCount n coordProcess t) (consensusLaw f n x₀)
      (majorityCount n coordProcess t) (consensusLaw f n x₀') by
    rw [stochLe_iff]; intro z
    rw [measureReal_majorityCount_ge_eq hX t z, measureReal_majorityCount_ge_eq hX' t z]
    exact (stochLe_iff.1 (hcoord t)) z
  intro t; induction t with
  | zero =>
    rw [stochLe_iff]; intro z
    have h0 (y₀ : ℝ) (hy₀ : (n : ℝ) / 2 ≤ y₀) :
        (consensusLaw f n y₀).real {w | z ≤ majorityCount n coordProcess 0 w} =
          if z ≤ y₀ then 1 else 0 := by
      have hae : ∀ᵐ w ∂consensusLaw f n y₀, z ≤ majorityCount n coordProcess 0 w ↔ z ≤ y₀ := by
        filter_upwards [(isConsensusProcess_coordProcess f n y₀).eval_zero_ae] with w hw
        rw [majorityCount_apply, hw, max_eq_left (by linarith)]
      split_ifs with hz
      · rw [measureReal_congr (t := Set.univ) (by
          filter_upwards [hae] with w hw; simpa using hw.2 hz), probReal_univ]
      · rw [measureReal_congr (t := (∅ : Set (ℕ → ℝ))) (by
          filter_upwards [hae] with w hw; simpa using mt hw.1 hz), measureReal_empty]
    rw [h0 x₀ hx₀_half, h0 x₀' (hx₀_half.trans hxx')]; split_ifs <;> linarith
  | succ s ih =>
    cases s with
    | zero =>
      rw [stochLe_iff]; intro z
      have hm : MeasurableSet {y : ℝ | z ≤ foldMax n y} :=
        measurableSet_Ici.preimage (measurable_foldMax n)
      have h1 (y₀ : ℝ) : (consensusLaw f n y₀).real {w | z ≤ majorityCount n coordProcess 1 w} =
          Bin(ℝ, n, clampedUpdateProb f n y₀).real {y | z ≤ foldMax n y} := by
        have hlaw := (isConsensusProcess_coordProcess f n y₀).hasLaw_eval_one
        rw [show {w : ℕ → ℝ | z ≤ majorityCount n coordProcess 1 w} =
            (coordProcess 1) ⁻¹' {y | z ≤ foldMax n y} by
              ext w; simp [majorityCount_apply, foldMax_apply, coordProcess_apply],
          measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm,
          hlaw.map_eq, ← measureReal_def]
      rw [h1 x₀, h1 x₀']
      obtain ⟨hp, hpq⟩ := clampedUpdateProb_mono_half hf hn hx₀_half hxx' hx₀'_le
      exact measureReal_le_foldMax_binomial_mono n hp hpq z
    | succ r =>
      set t₀ : ℕ := r + 1
      have ht₀ : 1 ≤ t₀ := by omega
      rw [stochLe_iff]; intro z
      have hm_set : MeasurableSet {v : ℝ | z ≤ foldMax n v} :=
        measurableSet_Ici.preimage (measurable_foldMax n)
      let h (y : ℝ) : ℝ := Bin(ℝ, n, clampedUpdateProb f n y).real {v | z ≤ foldMax n v}
      let B : Set (ℕ → ℝ) := {w | z ≤ foldMax n (w 1)}
      have hB : MeasurableSet B := hm_set.preimage (measurable_pi_apply 1)
      have hstep_sum (y₀ : ℝ) :
          (consensusLaw f n y₀).real {w | z ≤ majorityCount n coordProcess (t₀ + 1) w} =
            ∑ k ∈ Finset.Iic n,
              (consensusLaw f n y₀).real {w | coordProcess t₀ w = (k : ℝ)} * h (k : ℝ) := by
        rw [show {w : ℕ → ℝ | z ≤ majorityCount n coordProcess (t₀ + 1) w} =
            {w | (fun s ↦ coordProcess (t₀ + s) w) ∈ B} by
              ext w; simp [B, majorityCount_apply, foldMax_apply, coordProcess_apply],
          (isConsensusProcess_coordProcess f n y₀).measureReal_shift_eq_sum ht₀ hB]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
        rw [measureReal_def, show B = {w | w 1 ∈ {v | z ≤ foldMax n v}} from rfl,
          consensusLaw_eval_one f n (k : ℝ) hm_set, ← measureReal_def]
      let mNat (k : ℕ) : ℕ := max k (n - k)
      let g (i : ℕ) : ℝ := h (max (i : ℝ) ((n : ℝ) / 2))
      have hmaj_cast {w : ℕ → ℝ} {k : ℕ} (hk : k ≤ n) (hEq : coordProcess t₀ w = (k : ℝ)) :
          majorityCount n coordProcess t₀ w = (mNat k : ℝ) := by
        rw [majorityCount_apply, hEq, ← Nat.cast_sub hk, Nat.cast_max]
      have hg_mNat (k : ℕ) (hk : k ≤ n) : g (mNat k) = h (k : ℝ) := by
        have hhalf : (n : ℝ) / 2 ≤ (mNat k : ℝ) := by
          simpa [mNat, ← Nat.cast_sub hk, Nat.cast_max, foldMax_apply] using half_le_foldMax n k
        simp only [g, max_eq_left hhalf]
        rcases le_or_gt (n - k) k with hle | hlt
        · rw [show mNat k = k from max_eq_left hle]
        · rw [show mNat k = n - k from max_eq_right hlt.le, Nat.cast_sub hk]
          simp only [h, clampedUpdateProb_sub_of_symm hf.mapsTo hf.symm hn
            ⟨Nat.cast_nonneg k, Nat.cast_le.2 hk⟩, map_cast_binomial_foldMax_symm]
      let T (y₀ : ℝ) (i : ℕ) : ℝ :=
        (consensusLaw f n y₀).real {w | (i : ℝ) ≤ majorityCount n coordProcess t₀ w}
      have hmaj_eq (y₀ : ℝ) (i : ℕ) :
          (consensusLaw f n y₀).real {w | majorityCount n coordProcess t₀ w = (i : ℝ)} =
            T y₀ i - T y₀ (i + 1) := by
        have hm2 : MeasurableSet
            {w : ℕ → ℝ | ((i + 1 : ℕ) : ℝ) ≤ majorityCount n coordProcess t₀ w} := by
          simp only [majorityCount_apply]
          exact measurableSet_Ici.preimage
            ((measurable_foldMax n).comp (measurable_coordProcess t₀))
        have hae : ({w : ℕ → ℝ | (i : ℝ) ≤ majorityCount n coordProcess t₀ w} : Set (ℕ → ℝ)) =ᵐ[
            consensusLaw f n y₀] {w | majorityCount n coordProcess t₀ w = (i : ℝ)} ∪
              {w | ((i + 1 : ℕ) : ℝ) ≤ majorityCount n coordProcess t₀ w} := by
          filter_upwards [(isConsensusProcess_coordProcess f n y₀).exists_nat_eq_ae ht₀] with w
            ⟨k, hk, hEq⟩
          simp only [mem_union, mem_ofPred_eq, hmaj_cast hk hEq, Nat.cast_le,
            Nat.cast_inj]; omega
        have hdisj : Disjoint {w : ℕ → ℝ | majorityCount n coordProcess t₀ w = (i : ℝ)}
            {w | ((i + 1 : ℕ) : ℝ) ≤ majorityCount n coordProcess t₀ w} := Set.disjoint_left.2
          fun _ (h1 : _ = _) (h2 : _ ≤ _) ↦ by push_cast at h2; linarith
        dsimp only [T]; rw [measureReal_congr hae, measureReal_union hdisj hm2]; ring
      have hgroup (y₀ : ℝ) :
          ∑ k ∈ Finset.Iic n,
              (consensusLaw f n y₀).real {w | coordProcess t₀ w = (k : ℝ)} * h (k : ℝ) =
            ∑ i ∈ Finset.Iic n, (T y₀ i - T y₀ (i + 1)) * g i := by
        have hterm (i : ℕ) : (consensusLaw f n y₀).real
              {w | majorityCount n coordProcess t₀ w = (i : ℝ)} =
            ∑ k ∈ (Finset.Iic n).filter (fun k ↦ mNat k = i),
              (consensusLaw f n y₀).real {w | coordProcess t₀ w = (k : ℝ)} := by
          rw [measureReal_congr (t := ⋃ k ∈ (Finset.Iic n).filter (fun k ↦ mNat k = i),
              {w | coordProcess t₀ w = (k : ℝ)}) (by
            filter_upwards [(isConsensusProcess_coordProcess f n y₀).exists_nat_eq_ae ht₀] with w
              ⟨k, hk, hEq⟩
            simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_Iic,
              hmaj_cast hk hEq, Nat.cast_inj]
            exact ⟨fun h ↦ ⟨k, ⟨hk, h⟩, hEq⟩,
              fun ⟨_, ⟨_, h⟩, hE⟩ ↦ (Nat.cast_injective (hE.symm.trans hEq)) ▸ h⟩)]
          exact measureReal_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_left.2 fun _ h1 h2 ↦
            hab (Nat.cast_injective (h1.symm.trans h2)))
            (fun _ _ ↦ (measurableSet_singleton _).preimage (measurable_coordProcess t₀))
        rw [Finset.sum_congr rfl fun (k : ℕ) hk ↦ (by
          have hm_le : mNat k ∈ Finset.Iic n :=
            Finset.mem_Iic.2 (max_le (Finset.mem_Iic.1 hk) (Nat.sub_le n k))
          simp only [Finset.sum_ite_eq, hm_le, ↓reduceIte, hg_mNat k (Finset.mem_Iic.1 hk)] :
          (consensusLaw f n y₀).real {w | coordProcess t₀ w = (k : ℝ)} * h (k : ℝ) =
            ∑ i ∈ Finset.Iic n, if mNat k = i then
              (consensusLaw f n y₀).real {w | coordProcess t₀ w = (k : ℝ)} * g i else 0),
          Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_filter, ← Finset.sum_mul, ← hterm i, hmaj_eq]
      have hT0 (y₀ : ℝ) : T y₀ 0 = 1 := by
        dsimp only [T]
        rw [show ({w : ℕ → ℝ | ((0 : ℕ) : ℝ) ≤ majorityCount n coordProcess t₀ w} : Set _) =
            Set.univ from Set.eq_univ_of_forall fun w ↦ by
              simpa using (div_nonneg (Nat.cast_nonneg n) (by norm_num)).trans
                (half_le_majorityCount n coordProcess t₀ w), probReal_univ]
      have hTtop (y₀ : ℝ) : T y₀ (n + 1) = 0 := by
        dsimp only [T]
        rw [measureReal_congr (t := (∅ : Set (ℕ → ℝ))) (by
          filter_upwards [(isConsensusProcess_coordProcess f n y₀).eval_succ_mem_Icc_ae r] with w
            hw
          simp only [majorityCount_apply, mem_empty_iff_false, iff_false, not_le]
          push_cast; exact max_lt (by linarith [hw.2]) (by linarith [hw.1])), measureReal_empty]
      have hg_mono (i : ℕ) (hi : i < n) : g i ≤ g (i + 1) := by
        obtain ⟨hp, hpq⟩ := clampedUpdateProb_mono_half hf hn (le_max_right (i : ℝ) ((n : ℝ) / 2))
          (max_le_max_right ((n : ℝ) / 2)
            (by exact_mod_cast Nat.le_succ i : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ)))
          (max_le (by exact_mod_cast hi : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ))
            (by linarith [(by positivity : (0 : ℝ) ≤ (n : ℝ))]))
        exact measureReal_le_foldMax_binomial_mono n hp hpq z
      rw [hstep_sum x₀, hstep_sum x₀', hgroup x₀, hgroup x₀']
      exact sum_Iic_sub_mul_le ((hT0 x₀).trans (hT0 x₀').symm) (hTtop x₀) (hTtop x₀')
        (fun i ↦ (stochLe_iff.1 ih) ((i + 1 : ℕ) : ℝ)) hg_mono

/-- Majority-count stochastic monotonicity (`M_t(x n) ≲ M_t(x' n)`) for `1/2 ≤ x ≤ x' ≤ 1`. -/
theorem IsConsensusProcess.stochLe_majorityCount {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {n : ℕ} (hn : 1 ≤ n) {x x' : ℝ}
    (hx_half : 1 / 2 ≤ x) (hxx' : x ≤ x') (hx'_le : x' ≤ 1)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsConsensusProcess f n (x * (n : ℝ)) X P)
    {X' : ℕ → Ω' → ℝ} {P' : Measure Ω'} (hX' : IsConsensusProcess f n (x' * (n : ℝ)) X' P')
    (t : ℕ) : StochLe (majorityCount n X t) P (majorityCount n X' t) P' :=
  hX.stochLe_majorityCount_of_le hf hn (by nlinarith [(by positivity : (0 : ℝ) ≤ (n : ℝ))])
    (mul_le_mul_of_nonneg_right hxx' (Nat.cast_nonneg n))
    (by nlinarith [(by positivity : (0 : ℝ) ≤ (n : ℝ))]) hX' t

private lemma measureReal_consensusTime_ge_eq {f : ℝ → ℝ} {n : ℕ} {y₀ : ℝ} {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {Y : ℕ → Ω₀ → ℝ} {Q : Measure Ω₀}
    (hY : IsConsensusProcess f n y₀ Y Q) (z : ℝ) :
    Q.real {ω | z ≤ (consensusTime n Y ω : ℝ)} =
      (consensusLaw f n y₀).real {w | z ≤ (canonicalRuntime n w : ℝ)} := by
  have hm : MeasurableSet {w : ℕ → ℝ | z ≤ (canonicalRuntime n w : ℝ)} :=
    measurableSet_Ici.preimage ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_canonicalRuntime n))
  rw [← hY.measureReal_path_preimage hm]
  congr 1; ext ω
  change z ≤ (consensusTime n Y ω : ℝ) ↔
    z ≤ (consensusTime n coordProcess (fun t ↦ Y t ω) : ℝ)
  simp only [consensusTime_def, consensusTimeENat_def, coordProcess_apply, minorityCount_apply]

/-- Repaired Lemma 1.12, general initial-count
form: if `n / 2 ≤ x₀ ≤ x₀' ≤ n`, then `R_n(x₀') ≲ R_n(x₀)`. -/
theorem IsConsensusProcess.stochLe_consensusTime_of_le_mem_Icc {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {n : ℕ} (hn : 1 ≤ n) {x₀ x₀' : ℝ}
    (hx₀_half : (n : ℝ) / 2 ≤ x₀) (hxx' : x₀ ≤ x₀') (hx₀'_le : x₀' ≤ (n : ℝ))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P)
    {X' : ℕ → Ω' → ℝ} {P' : Measure Ω'} (hX' : IsConsensusProcess f n x₀' X' P') :
    StochLe (fun ω ↦ (consensusTime n X' ω : ℝ)) P' (fun ω ↦ (consensusTime n X ω : ℝ)) P := by
  have hx₀_mem : x₀ ∈ Icc (0 : ℝ) (n : ℝ) :=
    ⟨(by positivity : (0 : ℝ) ≤ (n : ℝ) / 2).trans hx₀_half, hxx'.trans hx₀'_le⟩
  have hx₀'_mem : x₀' ∈ Icc (0 : ℝ) (n : ℝ) := ⟨hx₀_mem.1.trans hxx', hx₀'_le⟩
  rw [stochLe_iff]; intro z
  rw [measureReal_consensusTime_ge_eq hX' z, measureReal_consensusTime_ge_eq hX z]
  set s : ℤ := ⌈z⌉
  have hs_eq (y₀ : ℝ) : (consensusLaw f n y₀).real {w | z ≤ (canonicalRuntime n w : ℝ)} =
      (consensusLaw f n y₀).real {w | (s : ℝ) ≤ (canonicalRuntime n w : ℝ)} := by
    congr 1; ext w; simp only [mem_ofPred_eq, s]
    rw [show ((consensusTime n coordProcess w : ℕ) : ℝ) =
        ((consensusTime n coordProcess w : ℤ) : ℝ) by norm_cast, ← Int.ceil_le, Int.cast_le]
  have hc₀ := isConsensusProcess_coordProcess f n x₀
  have hc₀' := isConsensusProcess_coordProcess f n x₀'
  rw [hs_eq x₀', hs_eq x₀,
    hc₀'.measureReal_le_consensusTime_int hf.mapsTo hf.map_zero hf.map_one hn hx₀'_mem s,
    hc₀.measureReal_le_consensusTime_int hf.mapsTo hf.map_zero hf.map_one hn hx₀_mem s]
  split_ifs with hs0
  · exact le_rfl
  · set t : ℕ := s.toNat - 1
    have hcomp (y₀ : ℝ) :
        (consensusLaw f n y₀).real {w | majorityCount n coordProcess t w < (n : ℝ)} =
          1 - (consensusLaw f n y₀).real {w | (n : ℝ) ≤ majorityCount n coordProcess t w} := by
      rw [show {w : ℕ → ℝ | majorityCount n coordProcess t w < (n : ℝ)} =
          {w | (n : ℝ) ≤ majorityCount n coordProcess t w}ᶜ by ext w; simp,
        probReal_compl_eq_one_sub (by
          simp only [majorityCount_apply]
          exact measurableSet_Ici.preimage
            ((measurable_foldMax n).comp (measurable_coordProcess t)))]
    rw [hcomp x₀', hcomp x₀]
    linarith [stochLe_iff.1
      (hc₀.stochLe_majorityCount_of_le hf hn hx₀_half hxx' hx₀'_le hc₀' t) (n : ℝ)]

/-- Repaired Lemma 1.12: for a majority-type
update function `f`, `1 ≤ n`, and `1/2 ≤ x ≤ x' ≤ 1`, `R_n(x' n) ≲ R_n(x n)`. -/
theorem IsConsensusProcess.stochLe_consensusTime_of_le {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {n : ℕ} (hn : 1 ≤ n) {x x' : ℝ}
    (hx_half : 1 / 2 ≤ x) (hxx' : x ≤ x') (hx'_le : x' ≤ 1)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsConsensusProcess f n (x * (n : ℝ)) X P)
    {X' : ℕ → Ω' → ℝ} {P' : Measure Ω'} (hX' : IsConsensusProcess f n (x' * (n : ℝ)) X' P') :
    StochLe (fun ω ↦ (consensusTime n X' ω : ℝ)) P' (fun ω ↦ (consensusTime n X ω : ℝ)) P :=
  hX.stochLe_consensusTime_of_le_mem_Icc hf hn
    (by nlinarith [(by positivity : (0 : ℝ) ≤ (n : ℝ))])
    (mul_le_mul_of_nonneg_right hxx' (Nat.cast_nonneg n))
    (by nlinarith [(by positivity : (0 : ℝ) ≤ (n : ℝ))]) hX'

/-- Repaired Lemma 1.12: `R_n(x' n) ≲ R_n(x n)`
for `1/2 ≤ x ≤ x' ≤ 1`. -/
theorem stochLe_consensusTime_of_le {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {n : ℕ} (hn : 1 ≤ n) {x x' : ℝ}
    (hx_half : 1 / 2 ≤ x) (hxx' : x ≤ x') (hx'_le : x' ≤ 1)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsConsensusProcess f n (x * (n : ℝ)) X P)
    {X' : ℕ → Ω' → ℝ} {P' : Measure Ω'} (hX' : IsConsensusProcess f n (x' * (n : ℝ)) X' P') :
    StochLe (fun ω ↦ (consensusTime n X' ω : ℝ)) P' (fun ω ↦ (consensusTime n X ω : ℝ)) P :=
  hX.stochLe_consensusTime_of_le hf hn hx_half hxx' hx'_le hX'

/-- Canonical `consensusLaw` specialization of repaired Lemma 1.12 (`R_n(x' n) ≲ R_n(x n)`). -/
theorem stochLe_canonicalRuntime_of_le {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {n : ℕ} (hn : 1 ≤ n) {x x' : ℝ}
    (hx_half : 1 / 2 ≤ x) (hxx' : x ≤ x') (hx'_le : x' ≤ 1) :
    StochLe (fun w ↦ (canonicalRuntime n w : ℝ)) (consensusLaw f n (x' * (n : ℝ)))
      (fun w ↦ (canonicalRuntime n w : ℝ)) (consensusLaw f n (x * (n : ℝ))) :=
  stochLe_consensusTime_of_le hf hn hx_half hxx' hx'_le
    (isConsensusProcess_coordProcess f n _) (isConsensusProcess_coordProcess f n _)

/-- Counterexample to the unrepaired direction `R_n(x n) ≲ R_n(x' n)` in Lemma 1.12: for every
majority-type update function `f`,
`R_2(1) ≲ R_2(2)` fails (`n = 2`, `x = 1/2`, `x' = 1`, `P(R_2(1) ≥ 1) = 1 > 0 = P(R_2(2) ≥ 1)`).
-/
theorem not_stochLe_consensusTime_unrepaired {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsConsensusProcess f 2 ((1 / 2 : ℝ) * (2 : ℝ)) X P)
    {X' : ℕ → Ω' → ℝ} {P' : Measure Ω'}
    (hX' : IsConsensusProcess f 2 ((1 : ℝ) * (2 : ℝ)) X' P') :
    ¬ StochLe (fun ω ↦ (consensusTime 2 X ω : ℝ)) P
        (fun ω ↦ (consensusTime 2 X' ω : ℝ)) P' := by
  intro hle
  let _ := hX.isProbabilityMeasure; let _ := hX'.isProbabilityMeasure
  have h1 := (stochLe_iff.1 hle) 1
  have haeX : ({ω | (1 : ℝ) ≤ (consensusTime 2 X ω : ℝ)} : Set Ω) =ᵐ[P] Set.univ := by
    filter_upwards [hX.eval_zero_ae, hX.lt_consensusTime_iff_majorityCount_ae hf.mapsTo
      hf.map_zero hf.map_one (by decide : 1 ≤ 2) ⟨by norm_num, by norm_num⟩ 0] with ω h0 hlt
    have hpos : 0 < consensusTime 2 X ω := hlt.2 (by rw [majorityCount_apply, h0]; norm_num)
    simpa using (by exact_mod_cast hpos : (1 : ℝ) ≤ (consensusTime 2 X ω : ℝ))
  have haeX' : ({ω | (1 : ℝ) ≤ (consensusTime 2 X' ω : ℝ)} : Set Ω') =ᵐ[P'] (∅ : Set Ω') := by
    filter_upwards [hX'.eval_zero_ae, hX'.consensusTime_le_iff_majorityCount_ae hf.mapsTo
      hf.map_zero hf.map_one (by decide : 1 ≤ 2) 0] with ω h0 hle0
    have hzero : consensusTime 2 X' ω ≤ 0 := hle0.2 (by rw [majorityCount_apply, h0]; norm_num)
    simpa using not_le.2 (show (consensusTime 2 X' ω : ℝ) < 1 by
      exact_mod_cast Nat.lt_one_iff.2 (Nat.le_zero.1 hzero))
  rw [measureReal_congr haeX, probReal_univ, measureReal_congr haeX', measureReal_empty] at h1
  linarith

/-- Explicit `3`-majority (`kMajUpdate 3`) counterexample at `n = 2`, `x = 1/2`, `x' = 1`
refuting the unrepaired direction `R_n(x n) ≲ R_n(x' n)` of Lemma 1.12. -/
theorem not_stochLe_consensusTime_unrepaired_kMajThree :
    ¬ StochLe (fun w ↦ (canonicalRuntime 2 w : ℝ))
        (consensusLaw (kMajUpdate 3) 2 ((1 / 2 : ℝ) * (2 : ℝ)))
        (fun w ↦ (canonicalRuntime 2 w : ℝ))
        (consensusLaw (kMajUpdate 3) 2 ((1 : ℝ) * (2 : ℝ))) :=
  not_stochLe_consensusTime_unrepaired isMajorityTypeWith_kMajUpdate_three
    (isConsensusProcess_coordProcess _ _ _) (isConsensusProcess_coordProcess _ _ _)

/-- Witness theorem refuting the universal unrepaired direction `R_n(x n) ≲ R_n(x' n)` in
Lemma 1.12 using `3`-majority (`kMajUpdate 3`) at
`n = 2`, `x = 1/2`, `x' = 1`. -/
theorem not_stochLe_consensusTime_unrepaired_witness :
    ∃ (f : ℝ → ℝ) (m : ℕ) (β γ : ℝ) (n : ℕ) (x x' : ℝ),
      IsMajorityTypeWith f m β γ ∧ 1 ≤ n ∧ 1 / 2 ≤ x ∧ x ≤ x' ∧ x' ≤ 1 ∧
        ¬ StochLe (fun w ↦ (canonicalRuntime n w : ℝ)) (consensusLaw f n (x * (n : ℝ)))
            (fun w ↦ (canonicalRuntime n w : ℝ)) (consensusLaw f n (x' * (n : ℝ))) :=
  ⟨kMajUpdate 3, 2, 3, 3 / 2, 2, 1 / 2, 1, isMajorityTypeWith_kMajUpdate_three, by decide,
    by norm_num, by norm_num, le_rfl, not_stochLe_consensusTime_unrepaired_kMajThree⟩

end Papers.arxiv_2605_19131
