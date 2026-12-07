module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Mavrothalassitis, Stratis Skoulakis, Leello Tadesse Dadi, and Volkan Cevher,
"Efficient Continual Finite-Sum Minimization", arXiv:2406.04731 (v1),
https://arxiv.org/abs/2406.04731v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2406_04731.Defs
public import Papers.arxiv_2406_04731.Schedule

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Single-Stage Projected SGD and Sparse Continual SGD (`arXiv:2406.04731v1`)

Formalizes single-stage projected Stochastic Gradient Descent (both linearly weighted and
uniformly averaged schedules) and the multi-stage sparse baseline `SGD-sparse` for continual
finite-sum minimization in a real Hilbert space `H`:

1. **Domain diameter bound**: `IsContinualComponent.diam_le` shows that any compact
   constraint set `D` supporting `IsContinualComponent D μ L G g` has `Metric.diam D ≤ 4 * G / μ`.
2. **Finite uniform sample spaces and probability measures**: `sgdMeasure` on
   `Fin T → Fin i` for single-stage `T`-round SGD at stage `i`, and
   `SparseSgdSampleSpace` / `sparseSgdMeasure` for multi-stage
   `SGD-sparse` over `n` stages.
3. **Single-stage projected SGD**: `sgdStep`, `sgdTraj`, linearly
   weighted output `weightedSgdOutput` achieving the exact log-free expected
   suboptimality bound `2 * G ^ 2 / (μ * (T + 1))`
   (`weightedSgdOutput_expected_suboptimality_le`), and uniformly averaged output
   `unifSgdOutput` achieving `G ^ 2 * (1 + Real.log T) / (2 * μ * T)` for `1 ≤ T`
   (`unifSgdOutput_expected_suboptimality_le`).
4. **Multi-stage `SGD-sparse`**: `sparseSgdOutput`, parameter schedules
   `sparseSgdAlpha` and `sparseSgdSteps`, cumulative oracle count
   `sparseSgdTotalFOs`, continual expected `ε`-optimality across all stages
   (`sparseSgd_isExpectedEpsOptimalContinualSeq`), non-asymptotic first-order oracle
   complexity bound `48 * (G ^ 3 * Metric.diam D * Real.log n / (μ * ε ^ 2))` for `2 ≤ n` and
   `0 < ε` (`sparseSgd_fo_complexity_le`), and a ridge-regression specialization on
   `unitHypercube` (`sparseSgd_unitHypercube_ridgeLoss`).

## Main declarations

* `IsContinualComponent.diam_le`: compact-domain diameter bound
  `Metric.diam D ≤ 4 * G / μ`.
* `sgdMeasure`, `isProbabilityMeasure_sgdMeasure`,
  `SparseSgdSampleSpace`, `sparseSgdMeasure`,
  `instIsProbabilityMeasureSparseSgdMeasure`: finite uniform probability spaces.
* `sgdStep`, `sgdTraj`, `weightedSgdOutput`,
  `unifSgdOutput`, `weightedSgdOutput_expected_suboptimality_le`,
  `unifSgdOutput_expected_suboptimality_le`: single-stage projected SGD and its
  expected suboptimality bounds.
* `sparseSgdOutput`, `sparseSgdOutput_of_trigger_true`,
  `sparseSgdOutput_of_trigger_false`, `sparseSgdOutput_eq_activePrev`,
  `sparseSgdAlpha`, `sparseSgdSteps`, `sparseSgdTotalFOs`,
  `sum_sparseSgdStageFOs_eq`: multi-stage `SGD-sparse` recursion, parameters, and FO
  accounting.
* `prefixObj_sub_prefixMinimizer_le_of_le`,
  `sparseSgd_isExpectedEpsOptimalContinualSeq`,
  `sparseSgd_fo_complexity_le`, `sparseSgd_continual_guarantees`,
  `sparseSgd_unitHypercube_ridgeLoss`: accuracy, FO complexity, and ridge-regression
  benchmark guarantees for `SGD-sparse`.

## Source correspondence

Read against compiled files in `arXiv:2406.04731v1`:

* `sections_updated/prelims.tex` (`\label{t:side}`, lines 29–35):
  `sparseSgd_isExpectedEpsOptimalContinualSeq`,
  `sparseSgd_fo_complexity_le`, `sparseSgd_continual_guarantees`.
* `appendix_updated/LowAccuracyRegime.tex` (`\label{alg:SGD}`, lines 5–20 and
  48–50): `sgdStep`, `sgdTraj`, `weightedSgdOutput`,
  `unifSgdOutput`, `weightedSgdOutput_expected_suboptimality_le`,
  `unifSgdOutput_expected_suboptimality_le`.
* `appendix_updated/LowAccuracyRegime.tex` (`\label{alg:sparseSGD}`, unlabelled theorem and proof,
  lines 24–78): `SparseSgdSampleSpace`, `sparseSgdMeasure`,
  `sparseSgdOutput`, `sparseSgdAlpha`, `sparseSgdSteps`,
  `sparseSgdTotalFOs`, `sparseSgd_isExpectedEpsOptimalContinualSeq`,
  `sparseSgd_fo_complexity_le`.

## Formalization Notes

In `arXiv:2406.04731v1`:

1. `appendix_updated/LowAccuracyRegime.tex` (`\label{alg:SGD}`, line 12) writes
   `Sample j_t ~ Unif({1, ..., i - 1})`, which is empty at `i = 1` and omits `f_i` from the
   stage-`i` prefix objective `g_i = i⁻¹ ∑_{j=1}^i f_j`. Sampling uniformly from `{1, ..., i}`
   (`Fin i` in `0`-based indexing) makes stage `1` nonempty and ensures unbiasedness for `∇g_i`.
2. `appendix_updated/LowAccuracyRegime.tex` (unlabelled theorem, line 53) writes the sparsity
   parameter as `α = 1 / (2 |D| G)`, whereas the proof (`appendix_updated/LowAccuracyRegime.tex`,
   lines 71 and 76) uses `α = ε / (2 |D| G)` so that `|D| G α = ε / 2` and the number of active
   SGD stages scales as `O(|D| G log n / ε)` (`sparseSgdAlpha`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2406_04731

open Optimization

/-! ### Domain diameter bound under continual component regularity -/

section DiameterBound
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Any compact constraint set `D` supporting `IsContinualComponent D μ L G g` has metric diameter
at most `4 * G / μ`. -/
theorem IsContinualComponent.diam_le {D : Set H} {μ L G : ℝ} {g : H → ℝ}
    (hD_comp : IsCompact D) (hg : IsContinualComponent D μ L G g) :
    Metric.diam D ≤ 4 * G / μ := by
  have hμ := hg.mu_pos
  have hG := hg.lip_nonneg
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  set xStar := constrainedMinimizer D g
  have hx_le := norm_sub_constrainedMinimizer_le hD_comp hg hx
  have hy_le := norm_sub_constrainedMinimizer_le hD_comp hg hy
  calc dist x y = ‖x - y‖ := dist_eq_norm x y
    _ = ‖(x - xStar) - (y - xStar)‖ := by congr 1; abel
    _ ≤ ‖x - xStar‖ + ‖y - xStar‖ := norm_sub_le _ _
    _ ≤ 2 * G / μ + 2 * G / μ := add_le_add hx_le hy_le
    _ = 4 * G / μ := by ring

end DiameterBound

/-! ### Finite uniform sample spaces and probability measures -/

section ProbabilitySpaces

/-- Uniform probability measure on the `T`-step stage-`i` index-tape space `Fin T → Fin i`. -/
noncomputable def sgdMeasure (T i : ℕ) : Measure (Fin T → Fin i) :=
  ((Fintype.card (Fin T → Fin i) : ℝ≥0∞))⁻¹ • Measure.count

/-- Definitional unfolding of `sgdMeasure`. -/
theorem sgdMeasure_def (T i : ℕ) :
    sgdMeasure T i = ((Fintype.card (Fin T → Fin i) : ℝ≥0∞))⁻¹ • Measure.count := rfl

@[simp, grind =]
theorem sgdMeasure_singleton (T i : ℕ) (ω : Fin T → Fin i) :
    sgdMeasure T i {ω} = ((Fintype.card (Fin T → Fin i) : ℝ≥0∞))⁻¹ := by
  rw [sgdMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_singleton,
    mul_one]

/-- Whenever `1 ≤ i`, `sgdMeasure T i` is a probability measure for every horizon `T : ℕ`. -/
theorem isProbabilityMeasure_sgdMeasure (T : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    IsProbabilityMeasure (sgdMeasure T i) := by
  have hcard_pos : 0 < Fintype.card (Fin T → Fin i) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact pow_pos (by omega) T
  refine ⟨?_⟩
  rw [sgdMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard_pos.ne') (ENNReal.natCast_ne_top _)

/-- Typeclass instance for `IsProbabilityMeasure (sgdMeasure T i)` under `[NeZero i]`. -/
instance instIsProbabilityMeasureSgdMeasure (T i : ℕ) [NeZero i] :
    IsProbabilityMeasure (sgdMeasure T i) :=
  isProbabilityMeasure_sgdMeasure T (Nat.one_le_iff_ne_zero.mpr (NeZero.ne i))

/-- Bochner integral against `sgdMeasure T i` equals the uniform finite average over
`Fin T → Fin i`. -/
theorem integral_sgdMeasure_eq_avg (T i : ℕ) (φ : (Fin T → Fin i) → ℝ) :
    ∫ ω, φ ω ∂sgdMeasure T i =
      ((Fintype.card (Fin T → Fin i) : ℝ))⁻¹ * ∑ ω : Fin T → Fin i, φ ω := by
  rw [sgdMeasure_def, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Sample space of multi-stage `SGD-sparse` over `n` stages with stage iteration schedule
`T : ℕ → ℕ`: at each stage `m.1 + 1 ∈ {1, …, n}`, supplies `T (m.1 + 1)` uniform component draws in
`Fin (m.1 + 1)`. -/
abbrev SparseSgdSampleSpace (n : ℕ) (T : ℕ → ℕ) : Type :=
  ∀ m : Fin n, Fin (T (m.1 + 1)) → Fin (m.1 + 1)

/-- Uniform product probability measure on `SparseSgdSampleSpace n T`. -/
noncomputable def sparseSgdMeasure (n : ℕ) (T : ℕ → ℕ) : Measure (SparseSgdSampleSpace n T) :=
  ((Fintype.card (SparseSgdSampleSpace n T) : ℝ≥0∞))⁻¹ • Measure.count

/-- Definitional unfolding of `sparseSgdMeasure`. -/
theorem sparseSgdMeasure_def (n : ℕ) (T : ℕ → ℕ) :
    sparseSgdMeasure n T =
      ((Fintype.card (SparseSgdSampleSpace n T) : ℝ≥0∞))⁻¹ • Measure.count := rfl

@[simp, grind =]
theorem sparseSgdMeasure_singleton (n : ℕ) (T : ℕ → ℕ) (ω : SparseSgdSampleSpace n T) :
    sparseSgdMeasure n T {ω} = ((Fintype.card (SparseSgdSampleSpace n T) : ℝ≥0∞))⁻¹ := by
  rw [sparseSgdMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_singleton,
    mul_one]

/-- `sparseSgdMeasure n T` is unconditionally a probability measure for every `n : ℕ` and
`T : ℕ → ℕ`, since every factor `Fin (m.1 + 1)` is nonempty. -/
instance instIsProbabilityMeasureSparseSgdMeasure (n : ℕ) (T : ℕ → ℕ) :
    IsProbabilityMeasure (sparseSgdMeasure n T) := by
  have : Nonempty (SparseSgdSampleSpace n T) := ⟨fun m _ ↦ ⟨0, Nat.succ_pos m.1⟩⟩
  have hcard_pos : 0 < Fintype.card (SparseSgdSampleSpace n T) := Fintype.card_pos
  refine ⟨?_⟩
  rw [sparseSgdMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard_pos.ne') (ENNReal.natCast_ne_top _)

/-- Bochner integral against `sparseSgdMeasure n T` equals the uniform finite average over
`SparseSgdSampleSpace n T`. -/
theorem integral_sparseSgdMeasure_eq_avg (n : ℕ) (T : ℕ → ℕ)
    (φ : SparseSgdSampleSpace n T → ℝ) :
    ∫ ω, φ ω ∂sparseSgdMeasure n T =
      ((Fintype.card (SparseSgdSampleSpace n T) : ℝ))⁻¹ *
        ∑ ω : SparseSgdSampleSpace n T, φ ω := by
  rw [sparseSgdMeasure_def, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

private lemma sum_pi_coord_indep {α γ : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ a, Fintype (β a)] (a₀ : α) [Nonempty (β a₀)] {X : (∀ a, β a) → γ}
    (hX : ∀ ω₁ ω₂ : ∀ a, β a, (∀ a ≠ a₀, ω₁ a = ω₂ a) → X ω₁ = X ω₂)
    (Ψ : γ → β a₀ → ℝ) :
    ∑ ω : ∀ a, β a, Ψ (X ω) (ω a₀) =
      ∑ ω : ∀ a, β a, ((Fintype.card (β a₀) : ℝ))⁻¹ * ∑ u : β a₀, Ψ (X ω) u := by
  let u₀ : β a₀ := Classical.arbitrary (β a₀)
  let e := Equiv.piSplitAt a₀ β
  have he_eval : ∀ (u : β a₀) (r : ∀ j : {j // j ≠ a₀}, β j), (e.symm (u, r)) a₀ = u := by
    intro u r
    exact congrArg Prod.fst (e.apply_symm_apply (u, r))
  have he_indep : ∀ (u : β a₀) (r : ∀ j : {j // j ≠ a₀}, β j),
      X (e.symm (u, r)) = X (e.symm (u₀, r)) := by
    intro u r
    refine hX _ _ fun a ha ↦ ?_
    have h₁ : (e (e.symm (u, r))).2 ⟨a, ha⟩ = r ⟨a, ha⟩ := by
      rw [e.apply_symm_apply]
    have h₂ : (e (e.symm (u₀, r))).2 ⟨a, ha⟩ = r ⟨a, ha⟩ := by
      rw [e.apply_symm_apply]
    exact h₁.trans h₂.symm
  have hcard_ne : (Fintype.card (β a₀) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlhs : ∑ ω : ∀ a, β a, Ψ (X ω) (ω a₀) =
      ∑ u : β a₀, ∑ r : (∀ j : {j // j ≠ a₀}, β j), Ψ (X (e.symm (u₀, r))) u := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [he_indep u r, he_eval u r]
  have hrhs : ∑ ω : ∀ a, β a, ((Fintype.card (β a₀) : ℝ))⁻¹ * ∑ v : β a₀, Ψ (X ω) v =
      ∑ u : β a₀, ∑ r : (∀ j : {j // j ≠ a₀}, β j), Ψ (X (e.symm (u₀, r))) u := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hconst :
        ∑ u : β a₀, ∑ r : (∀ j : {j // j ≠ a₀}, β j),
            ((Fintype.card (β a₀) : ℝ))⁻¹ * ∑ v : β a₀, Ψ (X (e.symm (u, r))) v =
          ∑ _u : β a₀, ∑ r : (∀ j : {j // j ≠ a₀}, β j),
            ((Fintype.card (β a₀) : ℝ))⁻¹ * ∑ v : β a₀, Ψ (X (e.symm (u₀, r))) v :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦ by rw [he_indep u r]
    rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    have hcancel :
        ∑ r : (∀ j : {j // j ≠ a₀}, β j),
            (Fintype.card (β a₀) : ℝ) *
              (((Fintype.card (β a₀) : ℝ))⁻¹ * ∑ v : β a₀, Ψ (X (e.symm (u₀, r))) v) =
          ∑ r : (∀ j : {j // j ≠ a₀}, β j), ∑ v : β a₀, Ψ (X (e.symm (u₀, r))) v :=
      Finset.sum_congr rfl fun r _ ↦ mul_inv_cancel_left₀ hcard_ne _
    rw [hcancel, Finset.sum_comm]
  exact hlhs.trans hrhs.symm

end ProbabilitySpaces

/-! ### Single-stage projected Stochastic Gradient Descent -/

section SingleStageSgd
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single projected stochastic gradient step at stage `i`: when `j < i` and `i ≤ n`, updates `x`
to `metricProj D (x - η • g ⟨j, _⟩ x)`, and leaves `x` unchanged out of range. -/
noncomputable def sgdStep (D : Set H) {n : ℕ} (g : Fin n → H → H) (η : ℝ) (i j : ℕ) (x : H) :
    H :=
  if h : j < i ∧ i ≤ n then
    metricProj D (x - η • g ⟨j, h.1.trans_le h.2⟩ x)
  else
    x

/-- Definitional unfolding of `sgdStep`. -/
theorem sgdStep_def (D : Set H) {n : ℕ} (g : Fin n → H → H) (η : ℝ) (i j : ℕ) (x : H) :
    sgdStep D g η i j x =
      if h : j < i ∧ i ≤ n then
        metricProj D (x - η • g ⟨j, h.1.trans_le h.2⟩ x)
      else
        x := rfl

@[simp, grind =]
theorem sgdStep_of_lt (D : Set H) {n : ℕ} (g : Fin n → H → H) (η : ℝ) {i j : ℕ}
    (hj : j < i) (hin : i ≤ n) (x : H) :
    sgdStep D g η i j x = metricProj D (x - η • g ⟨j, hj.trans_le hin⟩ x) := by
  rw [sgdStep_def, dite_eq_left ⟨hj, hin⟩]

/-- Feasibility of `sgdStep` on a closed convex constraint set `D`. -/
theorem sgdStep_mem {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {n : ℕ}
    (g : Fin n → H → H) (η : ℝ) (i j : ℕ) {x : H} (hx : x ∈ D) :
    sgdStep D g η i j x ∈ D := by
  rw [sgdStep_def]
  split_ifs with h
  · exact metricProj_mem ⟨x, hx⟩ hD_closed hD_conv _
  · exact hx

/-- Stage-`i` projected stochastic gradient trajectory `t ↦ x_t` driven by step-size schedule
`η : ℕ → ℝ` and index sequence `jSeq : ℕ → ℕ` starting from `xInit : H`. -/
noncomputable def sgdTraj (D : Set H) {n : ℕ} (g : Fin n → H → H) (η : ℕ → ℝ) (i : ℕ)
    (xInit : H) (jSeq : ℕ → ℕ) : ℕ → H
  | 0 => xInit
  | t + 1 => sgdStep D g (η t) i (jSeq t) (sgdTraj D g η i xInit jSeq t)

@[simp, grind =]
theorem sgdTraj_zero (D : Set H) {n : ℕ} (g : Fin n → H → H) (η : ℕ → ℝ) (i : ℕ)
    (xInit : H) (jSeq : ℕ → ℕ) :
    sgdTraj D g η i xInit jSeq 0 = xInit := rfl

@[simp, grind =]
theorem sgdTraj_succ (D : Set H) {n : ℕ} (g : Fin n → H → H) (η : ℕ → ℝ) (i : ℕ)
    (xInit : H) (jSeq : ℕ → ℕ) (t : ℕ) :
    sgdTraj D g η i xInit jSeq (t + 1) =
      sgdStep D g (η t) i (jSeq t) (sgdTraj D g η i xInit jSeq t) := rfl

/-- Feasibility of every iterate `sgdTraj D g η i xInit jSeq t ∈ D` when `xInit ∈ D` on a closed
convex set `D`. -/
theorem sgdTraj_mem {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {n : ℕ}
    (g : Fin n → H → H) (η : ℕ → ℝ) (i : ℕ) {xInit : H} (hxInit : xInit ∈ D)
    (jSeq : ℕ → ℕ) (t : ℕ) :
    sgdTraj D g η i xInit jSeq t ∈ D := by
  induction t with
  | zero => exact hxInit
  | succ k ih =>
    rw [sgdTraj_succ]
    exact sgdStep_mem hD_closed hD_conv g (η k) i (jSeq k) ih

/-- Prefix causality of `sgdTraj`: the `t`-th iterate depends only on index draws `s < t`. -/
theorem sgdTraj_congr (D : Set H) {n : ℕ} (g : Fin n → H → H) (η : ℕ → ℝ) (i : ℕ)
    (xInit : H) {jSeq₁ jSeq₂ : ℕ → ℕ} {t : ℕ} (h : ∀ s < t, jSeq₁ s = jSeq₂ s) :
    sgdTraj D g η i xInit jSeq₁ t = sgdTraj D g η i xInit jSeq₂ t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [sgdTraj_succ, sgdTraj_succ, h k (Nat.lt_succ_self k),
      ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs))]

/-- Linearly weighted projected SGD output after `T` steps at stage `i` with step sizes
`η_t = 2 / (μ * (t + 2))` (`t = 0, …, T - 1`), returning `xInit` when `T = 0` and
`(2 / (T * (T + 1))) • ∑_{t < T} (t + 1) • x_t` for `1 ≤ T`. -/
noncomputable def weightedSgdOutput (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ : ℝ)
    (i T : ℕ) (xInit : H) (jSeq : ℕ → ℕ) : H :=
  if T = 0 then
    xInit
  else
    (2 / ((T : ℝ) * ((T : ℝ) + 1))) •
      ∑ t ∈ Finset.range T, ((t : ℝ) + 1) •
        sgdTraj D g (fun t ↦ 2 / (μ * ((t : ℝ) + 2))) i xInit jSeq t

/-- Definitional unfolding of `weightedSgdOutput`. -/
theorem weightedSgdOutput_def (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ : ℝ)
    (i T : ℕ) (xInit : H) (jSeq : ℕ → ℕ) :
    weightedSgdOutput D g μ i T xInit jSeq =
      if T = 0 then
        xInit
      else
        (2 / ((T : ℝ) * ((T : ℝ) + 1))) •
          ∑ t ∈ Finset.range T, ((t : ℝ) + 1) •
            sgdTraj D g (fun t ↦ 2 / (μ * ((t : ℝ) + 2))) i xInit jSeq t := rfl

@[simp, grind =]
theorem weightedSgdOutput_zero (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ : ℝ) (i : ℕ)
    (xInit : H) (jSeq : ℕ → ℕ) :
    weightedSgdOutput D g μ i 0 xInit jSeq = xInit := rfl

/-- Evaluation of `weightedSgdOutput` for positive horizon `1 ≤ T`. -/
theorem weightedSgdOutput_of_pos (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ : ℝ) (i : ℕ)
    {T : ℕ} (hT : 1 ≤ T) (xInit : H) (jSeq : ℕ → ℕ) :
    weightedSgdOutput D g μ i T xInit jSeq =
      (2 / ((T : ℝ) * ((T : ℝ) + 1))) •
        ∑ t ∈ Finset.range T, ((t : ℝ) + 1) •
          sgdTraj D g (fun t ↦ 2 / (μ * ((t : ℝ) + 2))) i xInit jSeq t := by
  rw [weightedSgdOutput_def, ite_eq_right (by omega)]

/-- Uniformly averaged projected SGD output after `T` steps at stage `i` with step sizes
`η_t = 1 / (μ * (t + 1))` (`t = 0, …, T - 1`), returning `xInit` when `T = 0` and
`T⁻¹ • ∑_{t < T} x_t` for `1 ≤ T`. -/
noncomputable def unifSgdOutput (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ : ℝ)
    (i T : ℕ) (xInit : H) (jSeq : ℕ → ℕ) : H :=
  if T = 0 then
    xInit
  else
    (T : ℝ)⁻¹ •
      ∑ t ∈ Finset.range T,
        sgdTraj D g (fun t ↦ 1 / (μ * ((t : ℝ) + 1))) i xInit jSeq t

/-- Definitional unfolding of `unifSgdOutput`. -/
theorem unifSgdOutput_def (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ : ℝ)
    (i T : ℕ) (xInit : H) (jSeq : ℕ → ℕ) :
    unifSgdOutput D g μ i T xInit jSeq =
      if T = 0 then
        xInit
      else
        (T : ℝ)⁻¹ •
          ∑ t ∈ Finset.range T,
            sgdTraj D g (fun t ↦ 1 / (μ * ((t : ℝ) + 1))) i xInit jSeq t := rfl

@[simp, grind =]
theorem unifSgdOutput_zero (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ : ℝ) (i : ℕ)
    (xInit : H) (jSeq : ℕ → ℕ) :
    unifSgdOutput D g μ i 0 xInit jSeq = xInit := rfl

/-- Evaluation of `unifSgdOutput` for positive horizon `1 ≤ T`. -/
theorem unifSgdOutput_of_pos (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ : ℝ) (i : ℕ)
    {T : ℕ} (hT : 1 ≤ T) (xInit : H) (jSeq : ℕ → ℕ) :
    unifSgdOutput D g μ i T xInit jSeq =
      (T : ℝ)⁻¹ •
        ∑ t ∈ Finset.range T,
          sgdTraj D g (fun t ↦ 1 / (μ * ((t : ℝ) + 1))) i xInit jSeq t := by
  rw [unifSgdOutput_def, ite_eq_right (by omega)]

private lemma sum_range_add_one_real (T : ℕ) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) = (T : ℝ) * ((T : ℝ) + 1) / 2 := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_weighted_weights_eq_one {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, (2 / ((T : ℝ) * ((T : ℝ) + 1)) * ((t : ℝ) + 1)) = 1 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  rw [← Finset.mul_sum, sum_range_add_one_real]
  field_simp [hT_pos.ne', hT1_pos.ne']

/-- Feasibility `weightedSgdOutput D g μ i T xInit jSeq ∈ D` on a closed convex set `D` whenever
`xInit ∈ D`. -/
theorem weightedSgdOutput_mem {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {n : ℕ}
    (g : Fin n → H → H) (μ : ℝ) (i T : ℕ) {xInit : H} (hxInit : xInit ∈ D) (jSeq : ℕ → ℕ) :
    weightedSgdOutput D g μ i T xInit jSeq ∈ D := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact hxInit
  · rw [weightedSgdOutput_of_pos D g μ i hT xInit jSeq, Finset.smul_sum]
    have hrew :
        ∑ t ∈ Finset.range T,
            (2 / ((T : ℝ) * ((T : ℝ) + 1))) •
              (((t : ℝ) + 1) • sgdTraj D g (fun t ↦ 2 / (μ * ((t : ℝ) + 2))) i xInit jSeq t) =
          ∑ t ∈ Finset.range T,
            (2 / ((T : ℝ) * ((T : ℝ) + 1)) * ((t : ℝ) + 1)) •
              sgdTraj D g (fun t ↦ 2 / (μ * ((t : ℝ) + 2))) i xInit jSeq t :=
      Finset.sum_congr rfl fun t _ ↦
        (mul_smul (2 / ((T : ℝ) * ((T : ℝ) + 1))) ((t : ℝ) + 1) _).symm
    rw [hrew]
    exact hD_conv.sum_mem (fun t _ ↦ by positivity) (sum_weighted_weights_eq_one hT)
      (fun t _ ↦ sgdTraj_mem hD_closed hD_conv g _ i hxInit jSeq t)

/-- Feasibility `unifSgdOutput D g μ i T xInit jSeq ∈ D` on a closed convex set `D` whenever
`xInit ∈ D`. -/
theorem unifSgdOutput_mem {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {n : ℕ}
    (g : Fin n → H → H) (μ : ℝ) (i T : ℕ) {xInit : H} (hxInit : xInit ∈ D) (jSeq : ℕ → ℕ) :
    unifSgdOutput D g μ i T xInit jSeq ∈ D := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact hxInit
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    rw [unifSgdOutput_of_pos D g μ i hT xInit jSeq, Finset.smul_sum]
    refine hD_conv.sum_mem (fun _ _ ↦ by positivity) ?_
      (fun t _ ↦ sgdTraj_mem hD_closed hD_conv g _ i hxInit jSeq t)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']

private lemma avg_fin_gradient_eq_gradient_prefixObj {n : ℕ} {f : Fin n → H → ℝ}
    (hf : ∀ k : Fin n, Differentiable ℝ (f k)) {i : ℕ} (hin : i ≤ n) (x : H) :
    (i : ℝ)⁻¹ • ∑ u : Fin i, gradient (f ⟨u.1, u.2.trans_le hin⟩) x =
      gradient (prefixObj f i) x := by
  rw [gradient_prefixObj hf i x, prefixGrad_def]
  congr 1
  exact Finset.sum_bij (fun (u : Fin i) _ ↦ (⟨u.1, u.2.trans_le hin⟩ : Fin n))
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun m hm ↦ ⟨⟨m.1, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sgdStep_norm_sub_sq_le {D : Set H} {G : ℝ} {n : ℕ} {f : Fin n → H → ℝ}
    (hf_grad : ∀ k : Fin n, ∀ y ∈ D, ‖gradient (f k) y‖ ≤ G)
    {η : ℝ} (hη : 0 ≤ η) {i j : ℕ} (hj : j < i) (hin : i ≤ n) {x xStar : H}
    (hx : x ∈ D) (hxStar : xStar ∈ D) :
    2 * η * ⟪gradient (f ⟨j, hj.trans_le hin⟩) x, x - xStar⟫_ℝ ≤
      ‖x - xStar‖ ^ 2 - ‖sgdStep D (fun k ↦ gradient (f k)) η i j x - xStar‖ ^ 2 +
        η ^ 2 * G ^ 2 := by
  set v := gradient (f ⟨j, hj.trans_le hin⟩) x
  have hstep : sgdStep D (fun k ↦ gradient (f k)) η i j x = metricProj D (x - η • v) :=
    sgdStep_of_lt D (fun k ↦ gradient (f k)) η hj hin x
  have hproj : ‖metricProj D (x - η • v) - xStar‖ ≤ ‖(x - η • v) - xStar‖ := by
    have hlip := (lipschitzWith_one_metricProj D).dist_le_mul (x - η • v) xStar
    simpa [metricProj_eq_self hxStar, dist_eq_norm] using hlip
  have hproj_sq : ‖sgdStep D (fun k ↦ gradient (f k)) η i j x - xStar‖ ^ 2 ≤
      ‖(x - xStar) - η • v‖ ^ 2 := by
    rw [hstep, show (x - xStar) - η • v = (x - η • v) - xStar by abel]
    exact pow_le_pow_left₀ (norm_nonneg _) hproj 2
  have hexpand : ‖(x - xStar) - η • v‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * η * ⟪v, x - xStar⟫_ℝ + η ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - xStar) v,
      norm_smul, Real.norm_of_nonneg hη, mul_pow]
    ring
  have hv_sq : ‖v‖ ^ 2 ≤ G ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hf_grad _ x hx) 2
  have hη_v : η ^ 2 * ‖v‖ ^ 2 ≤ η ^ 2 * G ^ 2 :=
    mul_le_mul_of_nonneg_left hv_sq (sq_nonneg η)
  linarith

private lemma sgdTraj_expected_step_suboptimality_le {n : ℕ} {D : Set H} {μ L G : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D)
    (hf : ∀ k : Fin n, IsContinualComponent D μ L G (f k))
    {i T t : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (ht : t < T)
    {η : ℕ → ℝ} (hη : 0 < η t) {xInit : H} (hxInit : xInit ∈ D) :
    let X := fun (k : ℕ) (ω : Fin T → Fin i) ↦
      sgdTraj D (fun m ↦ gradient (f m)) η i xInit
        (fun s ↦ if hs : s < T then (ω ⟨s, hs⟩).1 else 0) k
    let xStar := prefixMinimizer D f i
    ∫ ω, (prefixObj f i (X t ω) - prefixObj f i xStar) ∂sgdMeasure T i ≤
      (1 / (2 * η t) - μ / 2) * (∫ ω, ‖X t ω - xStar‖ ^ 2 ∂sgdMeasure T i) -
        (1 / (2 * η t)) * (∫ ω, ‖X (t + 1) ω - xStar‖ ^ 2 ∂sgdMeasure T i) +
        η t / 2 * G ^ 2 := by
  intro X xStar
  have : IsProbabilityMeasure (sgdMeasure T i) := isProbabilityMeasure_sgdMeasure T hi
  have : Nonempty (Fin i) := ⟨⟨0, by omega⟩⟩
  have hpref := IsContinualComponent.prefixObj hf hi hin
  have hxStar : xStar ∈ D := prefixMinimizer_mem ⟨xInit, hxInit⟩ hD_comp hf hi hin
  have hXt_mem : ∀ ω, X t ω ∈ D := fun ω ↦
    sgdTraj_mem hD_comp.isClosed hpref.convex_domain _ η i hxInit _ t
  let tFin : Fin T := ⟨t, ht⟩
  have hpt : ∀ ω : Fin T → Fin i,
      2 * η t * ⟪gradient (f ⟨(ω tFin).1, (ω tFin).2.trans_le hin⟩) (X t ω), X t ω - xStar⟫_ℝ ≤
        ‖X t ω - xStar‖ ^ 2 - ‖X (t + 1) ω - xStar‖ ^ 2 + (η t) ^ 2 * G ^ 2 := by
    intro ω
    have hsucc : X (t + 1) ω =
        sgdStep D (fun m ↦ gradient (f m)) (η t) i (ω tFin).1 (X t ω) := by
      dsimp only [X]
      rw [sgdTraj_succ, dite_eq_left ht]
    rw [hsucc]
    exact sgdStep_norm_sub_sq_le (fun k y hy ↦ (hf k).norm_gradient_le hy) hη.le
      (ω tFin).2 hin (hXt_mem ω) hxStar
  have hint_step :=
    integral_mono (μ := sgdMeasure T i) Integrable.of_finite Integrable.of_finite hpt
  have hlhs_eq :
      ∫ ω, 2 * η t *
          ⟪gradient (f ⟨(ω tFin).1, (ω tFin).2.trans_le hin⟩) (X t ω), X t ω - xStar⟫_ℝ
          ∂sgdMeasure T i =
        2 * η t * ∫ ω, ⟪gradient (prefixObj f i) (X t ω), X t ω - xStar⟫_ℝ ∂sgdMeasure T i := by
    rw [integral_const_mul, integral_sgdMeasure_eq_avg, integral_sgdMeasure_eq_avg]
    congr 2
    have hindep : ∀ ω₁ ω₂ : Fin T → Fin i, (∀ a ≠ tFin, ω₁ a = ω₂ a) → X t ω₁ = X t ω₂ := by
      intro ω₁ ω₂ hne
      refine sgdTraj_congr D _ η i xInit fun s hs ↦ ?_
      have hsT : s < T := hs.trans ht
      rw [dite_eq_left hsT, dite_eq_left hsT]
      exact congrArg Fin.val (hne ⟨s, hsT⟩ (fun heq ↦ by
        have hv := congrArg Fin.val heq
        dsimp [tFin] at hv
        omega))
    have hsum := sum_pi_coord_indep tFin hindep
      (fun (x : H) (u : Fin i) ↦ ⟪gradient (f ⟨u.1, u.2.trans_le hin⟩) x, x - xStar⟫_ℝ)
    rw [hsum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Fintype.card_fin, ← sum_inner, ← real_inner_smul_left,
      avg_fin_gradient_eq_gradient_prefixObj (fun k ↦ (hf k).differentiable) hin (X t ω)]
  have hrhs_eq :
      ∫ ω, (‖X t ω - xStar‖ ^ 2 - ‖X (t + 1) ω - xStar‖ ^ 2 + (η t) ^ 2 * G ^ 2)
          ∂sgdMeasure T i =
        (∫ ω, ‖X t ω - xStar‖ ^ 2 ∂sgdMeasure T i) -
          (∫ ω, ‖X (t + 1) ω - xStar‖ ^ 2 ∂sgdMeasure T i) + (η t) ^ 2 * G ^ 2 := by
    rw [integral_add Integrable.of_finite (integrable_const _),
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const, probReal_univ, one_smul]
  rw [hlhs_eq, hrhs_eq] at hint_step
  have hinner_le :
      ∫ ω, ⟪gradient (prefixObj f i) (X t ω), X t ω - xStar⟫_ℝ ∂sgdMeasure T i ≤
        (1 / (2 * η t)) * (∫ ω, ‖X t ω - xStar‖ ^ 2 ∂sgdMeasure T i) -
          (1 / (2 * η t)) * (∫ ω, ‖X (t + 1) ω - xStar‖ ^ 2 ∂sgdMeasure T i) +
          η t / 2 * G ^ 2 := by
    have h2η_pos : 0 < 2 * η t := by positivity
    have hdiv := (le_div_iff₀' h2η_pos).mpr hint_step
    refine hdiv.trans_eq ?_
    field_simp [hη.ne']
  have hsc_pt : ∀ ω : Fin T → Fin i,
      prefixObj f i (X t ω) - prefixObj f i xStar ≤
        ⟪gradient (prefixObj f i) (X t ω), X t ω - xStar⟫_ℝ - μ / 2 * ‖X t ω - xStar‖ ^ 2 := by
    intro ω
    have hsc := hpref.add_inner_add_half_le hxStar (hXt_mem ω)
    rw [show xStar - X t ω = -(X t ω - xStar) by abel, inner_neg_right, norm_neg] at hsc
    linarith
  have hsc_int :
      ∫ ω, (prefixObj f i (X t ω) - prefixObj f i xStar) ∂sgdMeasure T i ≤
        (∫ ω, ⟪gradient (prefixObj f i) (X t ω), X t ω - xStar⟫_ℝ ∂sgdMeasure T i) -
          μ / 2 * ∫ ω, ‖X t ω - xStar‖ ^ 2 ∂sgdMeasure T i := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite hsc_pt).trans_eq ?_
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul]
  linarith

private lemma sum_range_sub_succ (A : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (A t - A (t + 1)) = A 0 - A T := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_range_inv_add_one_eq_Icc (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 / ((t : ℝ) + 1)) = ∑ k ∈ Finset.Icc 1 T, (1 / (k : ℝ)) := by
  induction T with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert hnotmem, Nat.cast_add, Nat.cast_one]
    ring

/-- Expected suboptimality guarantee for linearly weighted projected SGD at stage `i` (`1 ≤ i ≤ n`):
for any compact `D`, continual components `f`, `xInit ∈ D`, and horizon `T : ℕ`,
`E[prefixObj f i xHat - prefixObj f i x★_i] ≤ 2 * G ^ 2 / (μ * (T + 1))`. -/
theorem weightedSgdOutput_expected_suboptimality_le {n : ℕ} {D : Set H} {μ L G : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D)
    (hf : ∀ k : Fin n, IsContinualComponent D μ L G (f k))
    {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (T : ℕ) {xInit : H} (hxInit : xInit ∈ D) :
    ∫ ω,
        (prefixObj f i
            (weightedSgdOutput D (fun k ↦ gradient (f k)) μ i T xInit
              (fun t ↦ if ht : t < T then (ω ⟨t, ht⟩).1 else 0)) -
          prefixObj f i (prefixMinimizer D f i)) ∂sgdMeasure T i ≤
      2 * G ^ 2 / (μ * ((T : ℝ) + 1)) := by
  have : IsProbabilityMeasure (sgdMeasure T i) := isProbabilityMeasure_sgdMeasure T hi
  have hpref := IsContinualComponent.prefixObj hf hi hin
  have hμ : 0 < μ := hpref.mu_pos
  have hG : 0 ≤ G := hpref.lip_nonneg
  set xStar := prefixMinimizer D f i
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [weightedSgdOutput_zero, Nat.cast_zero, zero_add, mul_one, integral_const,
      probReal_univ, one_smul]
    exact prefixObj_sub_prefixMinimizer_le hD_comp hf hi hin hxInit
  · let η : ℕ → ℝ := fun t ↦ 2 / (μ * ((t : ℝ) + 2))
    let X : ℕ → (Fin T → Fin i) → H := fun k ω ↦
      sgdTraj D (fun m ↦ gradient (f m)) η i xInit
        (fun t ↦ if ht : t < T then (ω ⟨t, ht⟩).1 else 0) k
    let Dsq : ℕ → ℝ := fun k ↦ ∫ ω, ‖X k ω - xStar‖ ^ 2 ∂sgdMeasure T i
    let A : ℕ → ℝ := fun k ↦ μ * (k : ℝ) * ((k : ℝ) + 1) / 4 * Dsq k
    have hstep_weighted : ∀ t ∈ Finset.range T,
        ((t : ℝ) + 1) *
            ∫ ω, (prefixObj f i (X t ω) - prefixObj f i xStar) ∂sgdMeasure T i ≤
          (A t - A (t + 1)) + G ^ 2 / μ := by
      intro t ht_mem
      have ht : t < T := Finset.mem_range.mp ht_mem
      have hη_pos : 0 < η t := by dsimp only [η]; positivity
      have hbase := sgdTraj_expected_step_suboptimality_le hD_comp hf hi hin ht hη_pos hxInit
      have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hbase ht1_pos.le
      have hrew :
          ((t : ℝ) + 1) *
              ((1 / (2 * η t) - μ / 2) * Dsq t - 1 / (2 * η t) * Dsq (t + 1) +
                η t / 2 * G ^ 2) =
            (A t - A (t + 1)) + ((t : ℝ) + 1) / ((t : ℝ) + 2) * (G ^ 2 / μ) := by
        dsimp only [η, A]
        rw [Nat.cast_add, Nat.cast_one]
        field_simp [hμ.ne', ht2_pos.ne']
        ring
      have hnoise : ((t : ℝ) + 1) / ((t : ℝ) + 2) * (G ^ 2 / μ) ≤ G ^ 2 / μ := by
        have hdiv_le : ((t : ℝ) + 1) / ((t : ℝ) + 2) ≤ 1 :=
          (div_le_one ht2_pos).mpr (by linarith)
        exact (mul_le_mul_of_nonneg_right hdiv_le (by positivity)).trans_eq (one_mul _)
      linarith
    have hsum_le :
        ∑ t ∈ Finset.range T,
            ((t : ℝ) + 1) *
              ∫ ω, (prefixObj f i (X t ω) - prefixObj f i xStar) ∂sgdMeasure T i ≤
          (T : ℝ) * (G ^ 2 / μ) := by
      have hs := Finset.sum_le_sum hstep_weighted
      rw [Finset.sum_add_distrib, sum_range_sub_succ, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hs
      have hA0 : A 0 = 0 := by simp [A]
      have hAT_nn : 0 ≤ A T := by
        dsimp only [A, Dsq]
        exact mul_nonneg (by positivity) (integral_nonneg fun ω ↦ sq_nonneg _)
      linarith
    set c := 2 / ((T : ℝ) * ((T : ℝ) + 1))
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hjensen_pt : ∀ ω : Fin T → Fin i,
        prefixObj f i
            (weightedSgdOutput D (fun k ↦ gradient (f k)) μ i T xInit
              (fun t ↦ if ht : t < T then (ω ⟨t, ht⟩).1 else 0)) -
          prefixObj f i xStar ≤
        c * ∑ t ∈ Finset.range T,
          ((t : ℝ) + 1) * (prefixObj f i (X t ω) - prefixObj f i xStar) := by
      intro ω
      rw [weightedSgdOutput_of_pos D _ μ i hT xInit _, Finset.smul_sum]
      have hrew_pt :
          ∑ t ∈ Finset.range T, c • (((t : ℝ) + 1) • X t ω) =
            ∑ t ∈ Finset.range T, (c * ((t : ℝ) + 1)) • X t ω :=
        Finset.sum_congr rfl fun t _ ↦ (mul_smul c ((t : ℝ) + 1) (X t ω)).symm
      rw [hrew_pt]
      have hw_sum : ∑ t ∈ Finset.range T, c * ((t : ℝ) + 1) = 1 :=
        sum_weighted_weights_eq_one hT
      have hX_mem : ∀ t ∈ Finset.range T, X t ω ∈ D := fun t _ ↦
        sgdTraj_mem hD_comp.isClosed hpref.convex_domain (fun m ↦ gradient (f m)) η i hxInit
          (fun s ↦ if hs : s < T then (ω ⟨s, hs⟩).1 else 0) t
      have hmap := hpref.convexOn.map_sum_le
        (fun t _ ↦ mul_nonneg hc_pos.le (by positivity)) hw_sum hX_mem
      simp only [smul_eq_mul] at hmap
      have hsub_sum :
          c * ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (prefixObj f i (X t ω) - prefixObj f i xStar) =
            (∑ t ∈ Finset.range T, (c * ((t : ℝ) + 1)) * prefixObj f i (X t ω)) -
              prefixObj f i xStar := by
        calc c * ∑ t ∈ Finset.range T,
                ((t : ℝ) + 1) * (prefixObj f i (X t ω) - prefixObj f i xStar)
            = ∑ t ∈ Finset.range T,
                ((c * ((t : ℝ) + 1)) * prefixObj f i (X t ω) -
                  (c * ((t : ℝ) + 1)) * prefixObj f i xStar) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ ↦ by ring
          _ = (∑ t ∈ Finset.range T, (c * ((t : ℝ) + 1)) * prefixObj f i (X t ω)) -
                (∑ t ∈ Finset.range T, (c * ((t : ℝ) + 1))) * prefixObj f i xStar := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          _ = (∑ t ∈ Finset.range T, (c * ((t : ℝ) + 1)) * prefixObj f i (X t ω)) -
                prefixObj f i xStar := by
              rw [hw_sum, one_mul]
      rw [hsub_sum]
      linarith
    have hint_jensen :=
      integral_mono (μ := sgdMeasure T i) Integrable.of_finite Integrable.of_finite hjensen_pt
    have hint_sum :
        ∫ ω, (c * ∑ t ∈ Finset.range T,
            ((t : ℝ) + 1) * (prefixObj f i (X t ω) - prefixObj f i xStar)) ∂sgdMeasure T i =
          c * ∑ t ∈ Finset.range T,
            ((t : ℝ) + 1) * ∫ ω, (prefixObj f i (X t ω) - prefixObj f i xStar) ∂sgdMeasure T i := by
      simp only [integral_sgdMeasure_eq_avg]
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card (Fin T → Fin i) : ℝ))⁻¹ c,
        mul_assoc]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card (Fin T → Fin i) : ℝ))⁻¹, mul_assoc]
    rw [hint_sum] at hint_jensen
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    calc ∫ ω,
            (prefixObj f i
                (weightedSgdOutput D (fun k ↦ gradient (f k)) μ i T xInit
                  (fun t ↦ if ht : t < T then (ω ⟨t, ht⟩).1 else 0)) -
              prefixObj f i xStar) ∂sgdMeasure T i
        ≤ c * ((T : ℝ) * (G ^ 2 / μ)) :=
          hint_jensen.trans (mul_le_mul_of_nonneg_left hsum_le hc_pos.le)
      _ = 2 * G ^ 2 / (μ * ((T : ℝ) + 1)) := by
          dsimp only [c]
          field_simp [hμ.ne', hT_pos.ne', hT1_pos.ne']

/-- Expected suboptimality guarantee for uniformly averaged projected SGD at stage `i`
(`1 ≤ i ≤ n`) with `1 ≤ T`:
`E[prefixObj f i xHat - prefixObj f i x★_i] ≤ G ^ 2 * (1 + Real.log T) / (2 * μ * T)`. -/
theorem unifSgdOutput_expected_suboptimality_le {n : ℕ} {D : Set H} {μ L G : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D)
    (hf : ∀ k : Fin n, IsContinualComponent D μ L G (f k))
    {i T : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hT : 1 ≤ T) {xInit : H} (hxInit : xInit ∈ D) :
    ∫ ω,
        (prefixObj f i
            (unifSgdOutput D (fun k ↦ gradient (f k)) μ i T xInit
              (fun t ↦ if ht : t < T then (ω ⟨t, ht⟩).1 else 0)) -
          prefixObj f i (prefixMinimizer D f i)) ∂sgdMeasure T i ≤
      G ^ 2 * (1 + Real.log (T : ℝ)) / (2 * μ * (T : ℝ)) := by
  have : IsProbabilityMeasure (sgdMeasure T i) := isProbabilityMeasure_sgdMeasure T hi
  have hpref := IsContinualComponent.prefixObj hf hi hin
  have hμ : 0 < μ := hpref.mu_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set xStar := prefixMinimizer D f i
  let η : ℕ → ℝ := fun t ↦ 1 / (μ * ((t : ℝ) + 1))
  let X : ℕ → (Fin T → Fin i) → H := fun k ω ↦
    sgdTraj D (fun m ↦ gradient (f m)) η i xInit
      (fun t ↦ if ht : t < T then (ω ⟨t, ht⟩).1 else 0) k
  let Dsq : ℕ → ℝ := fun k ↦ ∫ ω, ‖X k ω - xStar‖ ^ 2 ∂sgdMeasure T i
  let B : ℕ → ℝ := fun k ↦ μ * (k : ℝ) / 2 * Dsq k
  have hstep_unif : ∀ t ∈ Finset.range T,
      ∫ ω, (prefixObj f i (X t ω) - prefixObj f i xStar) ∂sgdMeasure T i ≤
        (B t - B (t + 1)) + G ^ 2 / (2 * μ) * (1 / ((t : ℝ) + 1)) := by
    intro t ht_mem
    have ht : t < T := Finset.mem_range.mp ht_mem
    have hη_pos : 0 < η t := by dsimp only [η]; positivity
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    refine (sgdTraj_expected_step_suboptimality_le hD_comp hf hi hin ht hη_pos hxInit).trans_eq ?_
    dsimp only [η, B]
    rw [Nat.cast_add, Nat.cast_one]
    field_simp [hμ.ne', ht1_pos.ne']
    ring
  have hsum_le :
      ∑ t ∈ Finset.range T,
          ∫ ω, (prefixObj f i (X t ω) - prefixObj f i xStar) ∂sgdMeasure T i ≤
        G ^ 2 / (2 * μ) * (1 + Real.log (T : ℝ)) := by
    have hs := Finset.sum_le_sum hstep_unif
    rw [Finset.sum_add_distrib, sum_range_sub_succ, ← Finset.mul_sum,
      sum_range_inv_add_one_eq_Icc] at hs
    have hB0 : B 0 = 0 := by simp [B]
    have hBT_nn : 0 ≤ B T := by
      dsimp only [B, Dsq]
      exact mul_nonneg (by positivity) (integral_nonneg fun ω ↦ sq_nonneg _)
    have hharm := mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hT)
      (by positivity : 0 ≤ G ^ 2 / (2 * μ))
    linarith
  have hjensen_pt : ∀ ω : Fin T → Fin i,
      prefixObj f i
          (unifSgdOutput D (fun k ↦ gradient (f k)) μ i T xInit
            (fun t ↦ if ht : t < T then (ω ⟨t, ht⟩).1 else 0)) -
        prefixObj f i xStar ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (prefixObj f i (X t ω) - prefixObj f i xStar) := by
    intro ω
    rw [unifSgdOutput_of_pos D _ μ i hT xInit _, Finset.smul_sum]
    have hw_sum : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']
    have hX_mem : ∀ t ∈ Finset.range T, X t ω ∈ D := fun t _ ↦
      sgdTraj_mem hD_comp.isClosed hpref.convex_domain (fun m ↦ gradient (f m)) η i hxInit
        (fun s ↦ if hs : s < T then (ω ⟨s, hs⟩).1 else 0) t
    have hmap := hpref.convexOn.map_sum_le (fun _ _ ↦ by positivity) hw_sum hX_mem
    simp only [smul_eq_mul] at hmap
    have hsub_sum :
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (prefixObj f i (X t ω) - prefixObj f i xStar) =
          (∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * prefixObj f i (X t ω)) - prefixObj f i xStar := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hT_pos.ne', Finset.mul_sum]
    rw [hsub_sum]
    change prefixObj f i (∑ t ∈ Finset.range T, (T : ℝ)⁻¹ • X t ω) - prefixObj f i xStar ≤ _
    linarith
  have hint_jensen :=
    integral_mono (μ := sgdMeasure T i) Integrable.of_finite Integrable.of_finite hjensen_pt
  have hint_sum :
      ∫ ω, ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (prefixObj f i (X t ω) - prefixObj f i xStar))
          ∂sgdMeasure T i =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, (prefixObj f i (X t ω) - prefixObj f i xStar) ∂sgdMeasure T i := by
    simp only [integral_sgdMeasure_eq_avg]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card (Fin T → Fin i) : ℝ))⁻¹ (T : ℝ)⁻¹,
      mul_assoc, Finset.sum_comm, Finset.mul_sum]
  rw [hint_sum] at hint_jensen
  calc ∫ ω,
          (prefixObj f i
              (unifSgdOutput D (fun k ↦ gradient (f k)) μ i T xInit
                (fun t ↦ if ht : t < T then (ω ⟨t, ht⟩).1 else 0)) -
            prefixObj f i xStar) ∂sgdMeasure T i
      ≤ (T : ℝ)⁻¹ * (G ^ 2 / (2 * μ) * (1 + Real.log (T : ℝ))) :=
        hint_jensen.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = G ^ 2 * (1 + Real.log (T : ℝ)) / (2 * μ * (T : ℝ)) := by
        field_simp [hμ.ne', hT_pos.ne']

end SingleStageSgd

/-! ### Multi-stage `SGD-sparse` parameter schedules and FO accounting -/

section SparseSgdParams
variable {H : Type*} [NormedAddCommGroup H]

/-- Sparsity parameter `α = ε / (2 * Metric.diam D * G)` of `SGD-sparse` (guarded to `0` when
`Metric.diam D * G ≤ 0`). -/
noncomputable def sparseSgdAlpha (D : Set H) (G ε : ℝ) : ℝ :=
  if Metric.diam D * G ≤ 0 then 0 else ε / (2 * Metric.diam D * G)

/-- Definitional unfolding of `sparseSgdAlpha`. -/
theorem sparseSgdAlpha_def (D : Set H) (G ε : ℝ) :
    sparseSgdAlpha D G ε =
      if Metric.diam D * G ≤ 0 then 0 else ε / (2 * Metric.diam D * G) := rfl

/-- Nonnegativity `0 ≤ sparseSgdAlpha D G ε` whenever `0 ≤ ε`. -/
theorem sparseSgdAlpha_nonneg (D : Set H) (G : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ sparseSgdAlpha D G ε := by
  rw [sparseSgdAlpha_def]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    exact div_nonneg hε (by linarith)

/-- Positive-diameter evaluation of `sparseSgdAlpha D G ε` when `0 < Metric.diam D * G`. -/
theorem sparseSgdAlpha_of_pos {D : Set H} {G : ℝ} (h : 0 < Metric.diam D * G) (ε : ℝ) :
    sparseSgdAlpha D G ε = ε / (2 * Metric.diam D * G) := by
  rw [sparseSgdAlpha_def, ite_eq_right (not_le.mpr h)]

/-- Per-trigger-stage iteration budget of `SGD-sparse` for target accuracy `ε > 0`: `0` when
`Metric.diam D * G ≤ ε`, and `⌈4 * G ^ 2 / (μ * ε)⌉₊` otherwise. -/
noncomputable def sparseSgdSteps (D : Set H) (μ G ε : ℝ) : ℕ :=
  if Metric.diam D * G ≤ ε then 0 else Nat.ceil (4 * G ^ 2 / (μ * ε))

/-- Definitional unfolding of `sparseSgdSteps`. -/
theorem sparseSgdSteps_def (D : Set H) (μ G ε : ℝ) :
    sparseSgdSteps D μ G ε =
      if Metric.diam D * G ≤ ε then 0 else Nat.ceil (4 * G ^ 2 / (μ * ε)) := rfl

/-- When `Metric.diam D * G ≤ ε`, `sparseSgdSteps D μ G ε = 0`. -/
theorem sparseSgdSteps_of_le {D : Set H} (μ : ℝ) {G ε : ℝ} (h : Metric.diam D * G ≤ ε) :
    sparseSgdSteps D μ G ε = 0 := by
  rw [sparseSgdSteps_def, ite_eq_left h]

/-- When `ε < Metric.diam D * G`, `sparseSgdSteps D μ G ε = ⌈4 * G ^ 2 / (μ * ε)⌉₊`. -/
theorem sparseSgdSteps_of_lt {D : Set H} (μ : ℝ) {G ε : ℝ} (h : ε < Metric.diam D * G) :
    sparseSgdSteps D μ G ε = Nat.ceil (4 * G ^ 2 / (μ * ε)) := by
  rw [sparseSgdSteps_def, ite_eq_right (not_le.mpr h)]

/-- Total number of first-order component-gradient evaluations executed by `SGD-sparse` across
stages `1, …, n`. -/
noncomputable def sparseSgdTotalFOs (D : Set H) (μ G ε : ℝ) (n : ℕ) : ℕ :=
  (sparseSgdUpdateStages (sparseSgdAlpha D G ε) n).card * sparseSgdSteps D μ G ε

/-- Definitional unfolding of `sparseSgdTotalFOs`. -/
theorem sparseSgdTotalFOs_def (D : Set H) (μ G ε : ℝ) (n : ℕ) :
    sparseSgdTotalFOs D μ G ε n =
      (sparseSgdUpdateStages (sparseSgdAlpha D G ε) n).card * sparseSgdSteps D μ G ε := rfl

/-- Stagewise sum identity confirming that `sparseSgdTotalFOs D μ G ε n` equals the sum over
`i ∈ [1, n]` of `sparseSgdSteps D μ G ε` on trigger stages and `0` on non-trigger stages. -/
theorem sum_sparseSgdStageFOs_eq (D : Set H) (μ G ε : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n,
        if sparseSgdTrigger (sparseSgdAlpha D G ε)
            (sparseSgdPrevBefore (sparseSgdAlpha D G ε) i) i then
          sparseSgdSteps D μ G ε
        else
          0) =
      sparseSgdTotalFOs D μ G ε n := by
  rw [sparseSgdTotalFOs_def, sparseSgdUpdateStages_def, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul]

end SparseSgdParams

/-! ### Multi-stage `SGD-sparse` algorithm, accuracy, and FO complexity -/

section SparseSgd
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Multi-stage `SGD-sparse` output sequence `i ↦ xHat_i(ω)` starting from `x₀ : H`: at each stage
`1 ≤ i ≤ n`, runs `weightedSgdOutput` for `T i` rounds from `xHat_{i-1}` when
`sparseSgdTrigger α (sparseSgdPrevBefore α i) i` fires, and reuses the cached active-stage iterate
otherwise. -/
noncomputable def sparseSgdOutput (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (ω : SparseSgdSampleSpace n T) : ℕ → H
  | 0 => x₀
  | k + 1 =>
      let xPrev := sparseSgdOutput D g μ α T x₀ ω k
      if hk : k < n then
        if sparseSgdTrigger α (sparseSgdPrevBefore α (k + 1)) (k + 1) then
          weightedSgdOutput D g μ (k + 1) (T (k + 1)) xPrev
            (fun t ↦ if ht : t < T (k + 1) then (ω ⟨k, hk⟩ ⟨t, ht⟩).1 else 0)
        else
          xPrev
      else
        xPrev

@[simp, grind =]
theorem sparseSgdOutput_zero (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (ω : SparseSgdSampleSpace n T) :
    sparseSgdOutput D g μ α T x₀ ω 0 = x₀ := rfl

/-- Step evaluation of `sparseSgdOutput` at stage `k + 1 ≤ n` (`hk : k < n`). -/
theorem sparseSgdOutput_succ_of_lt (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (ω : SparseSgdSampleSpace n T) {k : ℕ} (hk : k < n) :
    sparseSgdOutput D g μ α T x₀ ω (k + 1) =
      if sparseSgdTrigger α (sparseSgdPrevBefore α (k + 1)) (k + 1) then
        weightedSgdOutput D g μ (k + 1) (T (k + 1)) (sparseSgdOutput D g μ α T x₀ ω k)
          (fun t ↦ if ht : t < T (k + 1) then (ω ⟨k, hk⟩ ⟨t, ht⟩).1 else 0)
      else
        sparseSgdOutput D g μ α T x₀ ω k := by
  simp [sparseSgdOutput, hk]

/-- Feasibility `sparseSgdOutput D g μ α T x₀ ω i ∈ D` across all `i : ℕ` when `x₀ ∈ D` on a
closed convex set `D`. -/
theorem sparseSgdOutput_mem {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {n : ℕ}
    (g : Fin n → H → H) (μ α : ℝ) (T : ℕ → ℕ) {x₀ : H} (hx₀ : x₀ ∈ D)
    (ω : SparseSgdSampleSpace n T) (i : ℕ) :
    sparseSgdOutput D g μ α T x₀ ω i ∈ D := by
  induction i with
  | zero => exact hx₀
  | succ k ih =>
    simp only [sparseSgdOutput]
    split_ifs with hk htrig
    · exact weightedSgdOutput_mem hD_closed hD_conv g μ (k + 1) (T (k + 1)) ih _
    · exact ih
    · exact ih

/-- Stage causality of `sparseSgdOutput`: stage `i` depends only on random tapes `ω m` from stages
`m.1 + 1 ≤ i` (`m.1 < i`). -/
theorem sparseSgdOutput_congr_of_lt (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) {ω₁ ω₂ : SparseSgdSampleSpace n T} {i : ℕ}
    (h : ∀ m : Fin n, m.1 < i → ω₁ m = ω₂ m) :
    sparseSgdOutput D g μ α T x₀ ω₁ i = sparseSgdOutput D g μ α T x₀ ω₂ i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun m hm ↦ h m (Nat.lt_succ_of_lt hm))
    by_cases hk : k < n
    · rw [sparseSgdOutput_succ_of_lt D g μ α T x₀ ω₁ hk,
        sparseSgdOutput_succ_of_lt D g μ α T x₀ ω₂ hk, ih',
        h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · simp [sparseSgdOutput, hk, ih']

/-- At an active trigger stage `1 ≤ i ≤ n`, `sparseSgdOutput` runs `weightedSgdOutput` for `T i`
steps starting from `sparseSgdOutput ... (i - 1)`. -/
theorem sparseSgdOutput_of_trigger_true (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (ω : SparseSgdSampleSpace n T) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (htrig : sparseSgdTrigger α (sparseSgdPrevBefore α i) i = true) :
    sparseSgdOutput D g μ α T x₀ ω i =
      weightedSgdOutput D g μ i (T i) (sparseSgdOutput D g μ α T x₀ ω (i - 1))
        (fun t ↦ if ht : t < T i then
          (ω ⟨i - 1, by omega⟩ ⟨t, by simpa [Nat.sub_add_cancel hi] using ht⟩).1
        else 0) := by
  rcases i with _ | k
  · omega
  · have hk_lt : k < n := by omega
    rw [sparseSgdOutput_succ_of_lt D g μ α T x₀ ω hk_lt, ite_eq_left htrig]
    rfl

/-- At a non-trigger stage `1 ≤ i ≤ n`, `sparseSgdOutput` reuses the previous stage iterate
`sparseSgdOutput ... (i - 1)`. -/
theorem sparseSgdOutput_of_trigger_false (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (ω : SparseSgdSampleSpace n T) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (htrig : sparseSgdTrigger α (sparseSgdPrevBefore α i) i = false) :
    sparseSgdOutput D g μ α T x₀ ω i = sparseSgdOutput D g μ α T x₀ ω (i - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 1 k] at hin htrig ⊢
  have hk_lt : k < n := by omega
  rw [sparseSgdOutput_succ_of_lt D g μ α T x₀ ω hk_lt, htrig]
  simp

/-- At every stage `1 ≤ i ≤ n`, `sparseSgdOutput` equals the iterate produced at the most recent
active trigger stage `sparseSgdActivePrev α i`. -/
theorem sparseSgdOutput_eq_activePrev (D : Set H) {n : ℕ} (g : Fin n → H → H) (μ α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (ω : SparseSgdSampleSpace n T) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    sparseSgdOutput D g μ α T x₀ ω i =
      sparseSgdOutput D g μ α T x₀ ω (sparseSgdActivePrev α i) := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [sparseSgdActivePrev_one]
  | succ k hk ih =>
    have hk_lt : k < n := by omega
    cases htrig : sparseSgdTrigger α (sparseSgdPrevBefore α (k + 1)) (k + 1)
    · rw [sparseSgdOutput_succ_of_lt D g μ α T x₀ ω hk_lt, htrig]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sparseSgdActivePrev_of_trigger_false htrig, sparseSgdPrevBefore_add_one α hk]
      exact ih (by omega)
    · rw [sparseSgdActivePrev_of_trigger_true htrig]

private lemma sparseSgdTrigger_activePrev (α : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    sparseSgdTrigger α (sparseSgdPrevBefore α (sparseSgdActivePrev α i))
      (sparseSgdActivePrev α i) = true := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [sparseSgdActivePrev_one, sparseSgdPrevBefore_one, sparseSgdTrigger_zero_one]
  | succ k hk ih =>
    cases htrig : sparseSgdTrigger α (sparseSgdPrevBefore α (k + 1)) (k + 1)
    · rw [sparseSgdActivePrev_of_trigger_false htrig, sparseSgdPrevBefore_add_one α hk]
      exact ih
    · rwa [sparseSgdActivePrev_of_trigger_true htrig]

private lemma sparseSgdOutput_active_expected_suboptimality_le {n : ℕ} {D : Set H} {μ L G : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) (α : ℝ) (T : ℕ → ℕ)
    {x₀ : H} (hx₀ : x₀ ∈ D) {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    (htrig : sparseSgdTrigger α (sparseSgdPrevBefore α p) p = true) :
    (∫ ω,
        prefixObj f p
          (sparseSgdOutput D (fun j ↦ gradient (f j)) μ α T x₀ ω p)
        ∂sparseSgdMeasure n T) -
      prefixObj f p (prefixMinimizer D f p) ≤
      2 * G ^ 2 / (μ * ((T p : ℝ) + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm 1 k] at hpn htrig ⊢
  have hk_lt : k < n := by omega
  let m₀ : Fin n := ⟨k, hk_lt⟩
  let g := fun j : Fin n ↦ gradient (f j)
  let P := sparseSgdMeasure n T
  set xStar := prefixMinimizer D f (k + 1)
  have hconv : Convex ℝ D := (hf ⟨0, by omega⟩).convex_domain
  have hsub_int :
      (∫ ω, prefixObj f (k + 1) (sparseSgdOutput D g μ α T x₀ ω (k + 1)) ∂P) -
          prefixObj f (k + 1) xStar =
        ∫ ω, (prefixObj f (k + 1) (sparseSgdOutput D g μ α T x₀ ω (k + 1)) -
          prefixObj f (k + 1) xStar) ∂P := by
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      one_smul]
  rw [hsub_int, integral_sparseSgdMeasure_eq_avg]
  let X : SparseSgdSampleSpace n T → H := fun ω ↦ sparseSgdOutput D g μ α T x₀ ω k
  let Ψ : H → (Fin (T (k + 1)) → Fin (k + 1)) → ℝ := fun x σ ↦
    prefixObj f (k + 1)
      (weightedSgdOutput D g μ (k + 1) (T (k + 1)) x
        (fun t ↦ if ht : t < T (k + 1) then (σ ⟨t, ht⟩).1 else 0)) -
      prefixObj f (k + 1) xStar
  have heval : ∀ ω : SparseSgdSampleSpace n T,
      prefixObj f (k + 1) (sparseSgdOutput D g μ α T x₀ ω (k + 1)) -
          prefixObj f (k + 1) xStar =
        Ψ (X ω) (ω m₀) := by
    intro ω
    rw [sparseSgdOutput_succ_of_lt D g μ α T x₀ ω hk_lt, ite_eq_left htrig]
  have hsum_congr :
      ∑ ω : SparseSgdSampleSpace n T,
          (prefixObj f (k + 1) (sparseSgdOutput D g μ α T x₀ ω (k + 1)) -
            prefixObj f (k + 1) xStar) =
        ∑ ω : SparseSgdSampleSpace n T, Ψ (X ω) (ω m₀) :=
    Finset.sum_congr rfl fun ω _ ↦ heval ω
  have : Nonempty (Fin (T (m₀.1 + 1)) → Fin (m₀.1 + 1)) := ⟨fun _ ↦ ⟨0, Nat.succ_pos m₀.1⟩⟩
  have hindep : ∀ ω₁ ω₂ : SparseSgdSampleSpace n T,
      (∀ m ≠ m₀, ω₁ m = ω₂ m) → X ω₁ = X ω₂ := by
    intro ω₁ ω₂ hne
    refine sparseSgdOutput_congr_of_lt D g μ α T x₀ fun m hm ↦ ?_
    exact hne m (fun heq ↦ by
      have hv := congrArg Fin.val heq
      dsimp [m₀] at hv
      omega)
  rw [hsum_congr, sum_pi_coord_indep m₀ hindep Ψ]
  have hcond_le : ∀ ω : SparseSgdSampleSpace n T,
      ((Fintype.card (Fin (T (m₀.1 + 1)) → Fin (m₀.1 + 1)) : ℝ))⁻¹ *
          ∑ σ : Fin (T (m₀.1 + 1)) → Fin (m₀.1 + 1), Ψ (X ω) σ ≤
        2 * G ^ 2 / (μ * ((T (k + 1) : ℝ) + 1)) := by
    intro ω
    change ((Fintype.card (Fin (T (k + 1)) → Fin (k + 1)) : ℝ))⁻¹ *
        ∑ σ : Fin (T (k + 1)) → Fin (k + 1), Ψ (X ω) σ ≤ _
    rw [← integral_sgdMeasure_eq_avg]
    exact weightedSgdOutput_expected_suboptimality_le hD_comp hf (by omega : 1 ≤ k + 1) hpn
      (T (k + 1)) (sparseSgdOutput_mem hD_comp.isClosed hconv g μ α T hx₀ ω k)
  have hcard_pos : (0 : ℝ) < Fintype.card (SparseSgdSampleSpace n T) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le :
      ∑ ω : SparseSgdSampleSpace n T,
          (((Fintype.card (Fin (T (m₀.1 + 1)) → Fin (m₀.1 + 1)) : ℝ))⁻¹ *
            ∑ σ : Fin (T (m₀.1 + 1)) → Fin (m₀.1 + 1), Ψ (X ω) σ) ≤
        (Fintype.card (SparseSgdSampleSpace n T) : ℝ) *
          (2 * G ^ 2 / (μ * ((T (k + 1) : ℝ) + 1))) := by
    refine (Finset.sum_le_sum fun ω _ ↦ hcond_le ω).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hcard_pos.ne' _)

/-- Deterministic suboptimality transfer between stages `1 ≤ p ≤ i ≤ n` on a compact constraint set
`D`: for every `y ∈ D`,
`prefixObj f i y - prefixObj f i (prefixMinimizer D f i) ≤
  (p / i) * (prefixObj f p y - prefixObj f p (prefixMinimizer D f p)) +
    ((i - p) / i) * (Metric.diam D * G)`. -/
theorem prefixObj_sub_prefixMinimizer_le_of_le {n : ℕ} {D : Set H} {μ L G : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    {p i : ℕ} (hp : 1 ≤ p) (hpi : p ≤ i) (hin : i ≤ n) {y : H} (hy : y ∈ D) :
    prefixObj f i y - prefixObj f i (prefixMinimizer D f i) ≤
      (p : ℝ) / (i : ℝ) * (prefixObj f p y - prefixObj f p (prefixMinimizer D f p)) +
        ((i : ℝ) - (p : ℝ)) / (i : ℝ) * (Metric.diam D * G) := by
  have hi : 1 ≤ i := hp.trans hpi
  have hpn : p ≤ n := hpi.trans hin
  have hG : 0 ≤ G := (hf ⟨0, by omega⟩).lip_nonneg
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  set xStar_i := prefixMinimizer D f i
  have hxStar_i : xStar_i ∈ D := prefixMinimizer_mem ⟨y, hy⟩ hD_comp hf hi hin
  have hmin_p : prefixObj f p (prefixMinimizer D f p) ≤ prefixObj f p xStar_i :=
    isMinOn_prefixMinimizer ⟨y, hy⟩ hD_comp hf hp hpn hxStar_i
  set j := i - p
  have hpj : p + j = i := Nat.add_sub_of_le hpi
  have hpj_le_n : p + j ≤ n := hpj.symm ▸ hin
  have hcast : (p : ℝ) + (j : ℝ) = (i : ℝ) := by exact_mod_cast hpj
  have hsplit :
      prefixObj f i y - prefixObj f i xStar_i =
        (p : ℝ) / (i : ℝ) * (prefixObj f p y - prefixObj f p xStar_i) +
          (i : ℝ)⁻¹ * ∑ k : Fin j,
            (f ⟨p + k.1, by omega⟩ y - f ⟨p + k.1, by omega⟩ xStar_i) := by
    calc prefixObj f i y - prefixObj f i xStar_i
        = prefixObj f (p + j) y - prefixObj f (p + j) xStar_i := by rw [hpj]
      _ = (p : ℝ) / ((p : ℝ) + (j : ℝ)) * prefixObj f p y +
            ((p : ℝ) + (j : ℝ))⁻¹ * ∑ k : Fin j, f ⟨p + k.1, by omega⟩ y -
          ((p : ℝ) / ((p : ℝ) + (j : ℝ)) * prefixObj f p xStar_i +
            ((p : ℝ) + (j : ℝ))⁻¹ * ∑ k : Fin j, f ⟨p + k.1, by omega⟩ xStar_i) := by
          rw [prefixObj_split f hp hpj_le_n y, prefixObj_split f hp hpj_le_n xStar_i]
      _ = (p : ℝ) / (i : ℝ) * (prefixObj f p y - prefixObj f p xStar_i) +
            (i : ℝ)⁻¹ * ∑ k : Fin j,
              (f ⟨p + k.1, by omega⟩ y - f ⟨p + k.1, by omega⟩ xStar_i) := by
          rw [hcast, Finset.sum_sub_distrib]
          ring
  have hfirst :
      (p : ℝ) / (i : ℝ) * (prefixObj f p y - prefixObj f p xStar_i) ≤
        (p : ℝ) / (i : ℝ) * (prefixObj f p y - prefixObj f p (prefixMinimizer D f p)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have htail_sum :
      ∑ k : Fin j, (f ⟨p + k.1, by omega⟩ y - f ⟨p + k.1, by omega⟩ xStar_i) ≤
        (j : ℝ) * (Metric.diam D * G) := by
    calc ∑ k : Fin j, (f ⟨p + k.1, by omega⟩ y - f ⟨p + k.1, by omega⟩ xStar_i)
        ≤ ∑ _k : Fin j, (Metric.diam D * G) := Finset.sum_le_sum fun k _ ↦ by
          have hlip := (le_abs_self _).trans ((hf ⟨p + k.1, by omega⟩).abs_sub_le hy hxStar_i)
          have hdist : ‖y - xStar_i‖ ≤ Metric.diam D := by
            rw [← dist_eq_norm]
            exact Metric.dist_le_diam_of_mem hD_comp.isBounded hy hxStar_i
          calc f ⟨p + k.1, by omega⟩ y - f ⟨p + k.1, by omega⟩ xStar_i
              ≤ G * ‖y - xStar_i‖ := hlip
            _ ≤ G * Metric.diam D := mul_le_mul_of_nonneg_left hdist hG
            _ = Metric.diam D * G := mul_comm _ _
      _ = (j : ℝ) * (Metric.diam D * G) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsecond :
      (i : ℝ)⁻¹ * ∑ k : Fin j, (f ⟨p + k.1, by omega⟩ y - f ⟨p + k.1, by omega⟩ xStar_i) ≤
        ((i : ℝ) - (p : ℝ)) / (i : ℝ) * (Metric.diam D * G) := by
    calc (i : ℝ)⁻¹ * ∑ k : Fin j, (f ⟨p + k.1, by omega⟩ y - f ⟨p + k.1, by omega⟩ xStar_i)
        ≤ (i : ℝ)⁻¹ * ((j : ℝ) * (Metric.diam D * G)) :=
          mul_le_mul_of_nonneg_left htail_sum (inv_nonneg.mpr hi_pos.le)
      _ = ((i : ℝ) - (p : ℝ)) / (i : ℝ) * (Metric.diam D * G) := by
          rw [Nat.cast_sub hpi]
          ring
  linarith

/-- Continual expected `ε`-optimality guarantee of `SGD-sparse`: for any compact `D`, continual
components `f : Fin n → H → ℝ`, `0 < ε`, and `x₀ ∈ D`, `sparseSgdOutput` with sparsity parameter
`sparseSgdAlpha D G ε` and constant active-stage budget `sparseSgdSteps D μ G ε` satisfies
`IsExpectedEpsOptimalContinualSeq` under `sparseSgdMeasure`. -/
theorem sparseSgd_isExpectedEpsOptimalContinualSeq {n : ℕ} {D : Set H} {μ L G ε : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) (hε : 0 < ε) {x₀ : H} (hx₀ : x₀ ∈ D) :
    IsExpectedEpsOptimalContinualSeq
      (sparseSgdMeasure n (fun _ ↦ sparseSgdSteps D μ G ε)) D f ε
      (fun i ω ↦ sparseSgdOutput D (fun j ↦ gradient (f j)) μ
        (sparseSgdAlpha D G ε) (fun _ ↦ sparseSgdSteps D μ G ε) x₀ ω i) := by
  rw [isExpectedEpsOptimalContinualSeq_iff]
  intro i hi hin
  have hpref_i := IsContinualComponent.prefixObj hf hi hin
  have hμ : 0 < μ := hpref_i.mu_pos
  have hG : 0 ≤ G := hpref_i.lip_nonneg
  set α := sparseSgdAlpha D G ε
  set K := sparseSgdSteps D μ G ε
  set P := sparseSgdMeasure n (fun _ ↦ K)
  let xHat : ℕ → SparseSgdSampleSpace n (fun _ ↦ K) → H := fun m ω ↦
    sparseSgdOutput D (fun j ↦ gradient (f j)) μ α (fun _ ↦ K) x₀ ω m
  have hxHat_mem : ∀ m ω, xHat m ω ∈ D := fun m ω ↦
    sparseSgdOutput_mem hD_comp.isClosed hpref_i.convex_domain _ μ α _ hx₀ ω m
  refine ⟨hxHat_mem i, Integrable.of_finite, ?_⟩
  set xStar_i := prefixMinimizer D f i
  have hxStar_i : xStar_i ∈ D := prefixMinimizer_mem ⟨x₀, hx₀⟩ hD_comp hf hi hin
  by_cases hdiam : Metric.diam D * G ≤ ε
  · have hpt : ∀ ω, prefixObj f i (xHat i ω) - prefixObj f i xStar_i ≤ ε := by
      intro ω
      have hlip := (le_abs_self _).trans (hpref_i.abs_sub_le (hxHat_mem i ω) hxStar_i)
      have hdist : ‖xHat i ω - xStar_i‖ ≤ Metric.diam D := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hD_comp.isBounded (hxHat_mem i ω) hxStar_i
      calc prefixObj f i (xHat i ω) - prefixObj f i xStar_i
          ≤ G * ‖xHat i ω - xStar_i‖ := hlip
        _ ≤ G * Metric.diam D := mul_le_mul_of_nonneg_left hdist hG
        _ = Metric.diam D * G := mul_comm _ _
        _ ≤ ε := hdiam
    have hint := integral_mono (μ := P) Integrable.of_finite (integrable_const ε) hpt
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, integral_const]
      at hint
    simp only [probReal_univ, one_smul] at hint
    exact hint
  · push Not at hdiam
    have hdiamG_pos : 0 < Metric.diam D * G := hε.trans hdiam
    have hG_pos : 0 < G := by
      by_contra hG0
      have : G = 0 := le_antisymm (not_lt.mp hG0) hG
      simp [this] at hdiamG_pos
    have hdiam_pos : 0 < Metric.diam D := by
      by_contra hd0
      have : Metric.diam D = 0 := le_antisymm (not_lt.mp hd0) Metric.diam_nonneg
      simp [this] at hdiamG_pos
    have hα_eq : α = ε / (2 * Metric.diam D * G) := sparseSgdAlpha_of_pos hdiamG_pos ε
    have hα_nn : 0 ≤ α := sparseSgdAlpha_nonneg D G hε.le
    have hα_prod : Metric.diam D * G * α = ε / 2 := by
      rw [hα_eq]
      field_simp [hdiam_pos.ne', hG_pos.ne']
    have hK_ge : 4 * G ^ 2 / (μ * ε) ≤ (K : ℝ) := by
      dsimp only [K]
      rw [sparseSgdSteps_of_lt μ hdiam]
      exact Nat.le_ceil _
    have hactive_budget : 2 * G ^ 2 / (μ * ((K : ℝ) + 1)) ≤ ε / 2 := by
      have h4_pos : 0 < 4 * G ^ 2 / (μ * ε) := by positivity
      calc 2 * G ^ 2 / (μ * ((K : ℝ) + 1))
          ≤ 2 * G ^ 2 / (μ * (4 * G ^ 2 / (μ * ε))) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hμ h4_pos)
              (mul_le_mul_of_nonneg_left (by linarith) hμ.le)
        _ = ε / 2 := by
            field_simp [hμ.ne', hG_pos.ne', hε.ne']
            ring
    set p := sparseSgdActivePrev α i
    obtain ⟨hp1, hpi⟩ := sparseSgdActivePrev_bounds α hi
    have hpn : p ≤ n := hpi.trans hin
    have hp_acc :
        (∫ ω, prefixObj f p (xHat p ω) ∂P) - prefixObj f p (prefixMinimizer D f p) ≤ ε / 2 :=
      (sparseSgdOutput_active_expected_suboptimality_le hD_comp hf α (fun _ ↦ K)
        hx₀ hp1 hpn (sparseSgdTrigger_activePrev α hi)).trans hactive_budget
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
    have hpi_real : (p : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hpi
    have hlag_le_α : ((i : ℝ) - (p : ℝ)) / (i : ℝ) ≤ α :=
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hpi_real) hp_pos hpi_real).trans
        (sub_sparseSgdActivePrev_div_le hα_nn hi)
    have hpt_transfer : ∀ ω,
        prefixObj f i (xHat i ω) - prefixObj f i xStar_i ≤
          (p : ℝ) / (i : ℝ) * (prefixObj f p (xHat p ω) - prefixObj f p (prefixMinimizer D f p)) +
            ε / 2 := by
      intro ω
      rw [show xHat i ω = xHat p ω from sparseSgdOutput_eq_activePrev D _ μ α _ x₀ ω hi hin]
      have htr := prefixObj_sub_prefixMinimizer_le_of_le hD_comp hf hp1 hpi hin (hxHat_mem p ω)
      have htail : ((i : ℝ) - (p : ℝ)) / (i : ℝ) * (Metric.diam D * G) ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_right hlag_le_α hdiamG_pos.le).trans_eq
          ((mul_comm _ _).trans hα_prod)
      linarith
    have hint := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hpt_transfer
    rw [integral_sub Integrable.of_finite (integrable_const _),
      integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
      integral_sub Integrable.of_finite (integrable_const _),
      integral_const, integral_const, integral_const] at hint
    simp only [probReal_univ, one_smul] at hint
    have hpi_div_le : (p : ℝ) / (i : ℝ) ≤ 1 := (div_le_one hi_pos).mpr hpi_real
    have hmul_p :
        (p : ℝ) / (i : ℝ) *
            ((∫ ω, prefixObj f p (xHat p ω) ∂P) - prefixObj f p (prefixMinimizer D f p)) ≤
          ε / 2 :=
      (mul_le_mul_of_nonneg_left hp_acc (by positivity)).trans
        ((mul_le_mul_of_nonneg_right hpi_div_le (by positivity)).trans_eq (one_mul _))
    have hgoal : (∫ ω, prefixObj f i (xHat i ω) ∂P) - prefixObj f i xStar_i ≤ ε := by linarith
    exact hgoal

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

/-- Non-asymptotic first-order oracle complexity bound for `SGD-sparse` across `2 ≤ n` stages for
every accuracy `0 < ε`:
`(sparseSgdTotalFOs D μ G ε n : ℝ) ≤ 48 * (G ^ 3 * Metric.diam D * Real.log n / (μ * ε ^ 2))`. -/
theorem sparseSgd_fo_complexity_le {n : ℕ} {D : Set H} {μ L G ε : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) (hn : 2 ≤ n) (hε : 0 < ε) :
    (sparseSgdTotalFOs D μ G ε n : ℝ) ≤
      48 * (G ^ 3 * Metric.diam D * Real.log (n : ℝ) / (μ * ε ^ 2)) := by
  have hn_pos : 0 < n := by omega
  have hf₀ := hf ⟨0, hn_pos⟩
  have hμ : 0 < μ := hf₀.mu_pos
  have hG : 0 ≤ G := hf₀.lip_nonneg
  have hdiam_nn : 0 ≤ Metric.diam D := Metric.diam_nonneg
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  by_cases hdeg : Metric.diam D * G ≤ ε
  · have hK0 : sparseSgdSteps D μ G ε = 0 := by rw [sparseSgdSteps_def, ite_eq_left hdeg]
    rw [sparseSgdTotalFOs_def, hK0, mul_zero, Nat.cast_zero]
    positivity
  · push Not at hdeg
    have hdiamG_pos : 0 < Metric.diam D * G := hε.trans hdeg
    have hG_pos : 0 < G := by
      by_contra hG0
      have : G = 0 := le_antisymm (not_lt.mp hG0) hG
      simp [this] at hdiamG_pos
    have hdiam_pos : 0 < Metric.diam D := by
      by_contra hd0
      have : Metric.diam D = 0 := le_antisymm (not_lt.mp hd0) hdiam_nn
      simp [this] at hdiamG_pos
    set α := sparseSgdAlpha D G ε
    have hα_eq : α = ε / (2 * Metric.diam D * G) := by
      dsimp only [α]
      rw [sparseSgdAlpha_def, ite_eq_right (not_le.mpr hdiamG_pos)]
    have hα_pos : 0 < α := by rw [hα_eq]; positivity
    have hα_le_one : α ≤ 1 := by
      rw [hα_eq]
      have hlt : ε / (2 * Metric.diam D * G) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hcard_base := card_sparseSgdUpdateStages_le_of_le_one (by omega : 1 ≤ n) hα_pos hα_le_one
    set M := Metric.diam D * G * Real.log (n : ℝ) / ε
    have h2log_div : 2 * Real.log (n : ℝ) / α = 4 * M := by
      dsimp only [M]
      rw [hα_eq]
      field_simp [hdiam_pos.ne', hG_pos.ne', hε.ne']
      ring
    have hone_le_two_M : 1 ≤ 2 * M := by
      have h1_lt_ratio : 1 < Metric.diam D * G / ε := (one_lt_div hε).mpr hdeg
      calc (1 : ℝ) = 2 * 1 * (1 / 2) := by norm_num
        _ ≤ 2 * (Metric.diam D * G / ε) * Real.log (n : ℝ) :=
            mul_le_mul (by linarith) hlog_ge_half (by norm_num) (by positivity)
        _ = 2 * M := by dsimp only [M]; ring
    have hcard_le : ((sparseSgdUpdateStages α n).card : ℝ) ≤ 6 * M := by
      rw [h2log_div] at hcard_base
      linarith
    have hdiam_le : Metric.diam D ≤ 4 * G / μ := hf₀.diam_le hD_comp
    have hε_lt_4G2 : ε < 4 * G ^ 2 / μ := by
      calc ε < Metric.diam D * G := hdeg
        _ ≤ (4 * G / μ) * G := mul_le_mul_of_nonneg_right hdiam_le hG
        _ = 4 * G ^ 2 / μ := by ring
    set Q := G ^ 2 / (μ * ε)
    have hone_lt_budget : 1 < 4 * Q := by
      have heq : 4 * Q = 4 * G ^ 2 / (μ * ε) := by dsimp only [Q]; ring
      rw [heq, one_lt_div (mul_pos hμ hε)]
      have h := (lt_div_iff₀ hμ).mp hε_lt_4G2
      linarith
    have hK_eq : sparseSgdSteps D μ G ε = Nat.ceil (4 * G ^ 2 / (μ * ε)) := by
      rw [sparseSgdSteps_def, ite_eq_right (not_le.mpr hdeg)]
    have hsteps_le : (sparseSgdSteps D μ G ε : ℝ) ≤ 8 * Q := by
      have hceil : (sparseSgdSteps D μ G ε : ℝ) ≤ 4 * Q + 1 := by
        rw [hK_eq, show 4 * G ^ 2 / (μ * ε) = 4 * Q by dsimp only [Q]; ring]
        exact (Nat.ceil_lt_add_one (by dsimp only [Q]; positivity)).le
      linarith
    rw [sparseSgdTotalFOs_def, Nat.cast_mul]
    calc ((sparseSgdUpdateStages α n).card : ℝ) * (sparseSgdSteps D μ G ε : ℝ)
        ≤ (6 * M) * (8 * Q) :=
          mul_le_mul hcard_le hsteps_le (Nat.cast_nonneg _) (by dsimp only [M]; positivity)
      _ = 48 * (G ^ 3 * Metric.diam D * Real.log (n : ℝ) / (μ * ε ^ 2)) := by
          dsimp only [M, Q]
          ring

/-- Combined continual accuracy and first-order oracle complexity guarantee for `SGD-sparse` over
`2 ≤ n` stages with `0 < ε` and `x₀ ∈ D`. -/
theorem sparseSgd_continual_guarantees {n : ℕ} {D : Set H} {μ L G ε : ℝ}
    {f : Fin n → H → ℝ} (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) (hn : 2 ≤ n) (hε : 0 < ε)
    {x₀ : H} (hx₀ : x₀ ∈ D) :
    IsExpectedEpsOptimalContinualSeq
        (sparseSgdMeasure n (fun _ ↦ sparseSgdSteps D μ G ε)) D f ε
        (fun i ω ↦ sparseSgdOutput D (fun j ↦ gradient (f j)) μ
          (sparseSgdAlpha D G ε) (fun _ ↦ sparseSgdSteps D μ G ε) x₀ ω i) ∧
      (sparseSgdTotalFOs D μ G ε n : ℝ) ≤
        48 * (G ^ 3 * Metric.diam D * Real.log (n : ℝ) / (μ * ε ^ 2)) :=
  ⟨sparseSgd_isExpectedEpsOptimalContinualSeq hD_comp hf hε hx₀,
    sparseSgd_fo_complexity_le hD_comp hf hn hε⟩

end SparseSgd

/-! ### Intended-domain ridge-regression specialization on `[-1, 1]^d` -/

section RidgeBenchmark

/-- Concrete intended-domain specialization of `SGD-sparse` on the symmetric hypercube
`unitHypercube d` (`[-1, 1]^d ⊆ EuclideanSpace ℝ (Fin d)`) for a bounded continual ridge-regression
dataset `f j x = (⟪a j, x⟫_ℝ - b j) ^ 2 + lam * ‖x‖ ^ 2` (`2 ≤ n`, `0 < lam`, `0 < ε`). -/
theorem sparseSgd_unitHypercube_ridgeLoss {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) {A B lam ε : ℝ}
    (hA : ∀ j, ‖a j‖ ≤ A) (hB : ∀ j, |b j| ≤ B) (hB_nn : 0 ≤ B)
    (hn : 2 ≤ n) (hlam : 0 < lam) (hε : 0 < ε) :
    let G := 2 * (A * Real.sqrt d + B) * A + 2 * lam * Real.sqrt d
    let K := sparseSgdSteps (unitHypercube d) (2 * lam) G ε
    let α := sparseSgdAlpha (unitHypercube d) G ε
    let f := fun j : Fin n ↦ ridgeLoss (a j) (b j) lam
    IsExpectedEpsOptimalContinualSeq (sparseSgdMeasure n (fun _ ↦ K)) (unitHypercube d) f ε
        (fun i ω ↦ sparseSgdOutput (unitHypercube d) (fun j ↦ gradient (f j)) (2 * lam) α
          (fun _ ↦ K) 0 ω i) ∧
      (sparseSgdTotalFOs (unitHypercube d) (2 * lam) G ε n : ℝ) ≤
        48 * (G ^ 3 * Metric.diam (unitHypercube d) * Real.log (n : ℝ) / ((2 * lam) * ε ^ 2)) := by
  intro G K α f
  have hf_all : ∀ j : Fin n,
      IsContinualComponent (unitHypercube d) (2 * lam) (2 * A ^ 2 + 2 * lam) G (f j) := by
    intro j
    have hcomp := isContinualComponent_unitHypercube_ridgeLoss d (a j) (b j) hlam
    have hA_nn : 0 ≤ A := (norm_nonneg (a j)).trans (hA j)
    have hL_le : 2 * ‖a j‖ ^ 2 + 2 * lam ≤ 2 * A ^ 2 + 2 * lam := by gcongr; exact hA j
    have hG_le : 2 * (‖a j‖ * Real.sqrt d + |b j|) * ‖a j‖ + 2 * lam * Real.sqrt d ≤ G := by
      dsimp only [G]
      have hinner : ‖a j‖ * Real.sqrt d + |b j| ≤ A * Real.sqrt d + B :=
        add_le_add (mul_le_mul_of_nonneg_right (hA j) (Real.sqrt_nonneg d)) (hB j)
      have hprod : (‖a j‖ * Real.sqrt d + |b j|) * ‖a j‖ ≤ (A * Real.sqrt d + B) * A :=
        mul_le_mul hinner (hA j) (norm_nonneg _) (by positivity)
      linarith
    exact ⟨hcomp.mu_pos, by positivity, by positivity, hcomp.differentiable, hcomp.strongConvexOn,
      fun x hx y hy ↦ (hcomp.norm_gradient_sub_le hx hy).trans
        (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)),
      fun x hx ↦ (hcomp.norm_gradient_le hx).trans hG_le⟩
  exact sparseSgd_continual_guarantees (isCompact_unitHypercube d) hf_all hn hε
    (zero_mem_unitHypercube d)

end RidgeBenchmark

end Papers.arxiv_2406_04731
