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
# Continual Stochastic Variance-Reduced Gradient Estimator and Variance Bounds

Formalizes the Frequent Update Method (`FUM`) and Continual Stochastic Variance-Reduced Gradient
(`CSVRG`) algorithms over a complete real inner product space `H`, the finite uniform probability
space over multi-stage inner-loop component draws, the snapshot control-variate invariant,
estimator unbiasedness, inner-product orthogonality, and stagewise variance bounds from
`arXiv:2406.04731v1`.

At each stage `2 ≤ i ≤ n`, `CSVRG` maintains a snapshot stage index `prev = csvrgFumPrev α i` in
`[1, i - 1]` and a cached control variate `csvrgTildeGradBefore` equal to the exact stage-`(i - 1)`
prefix gradient `prefixGrad f (i - 1)` evaluated at the snapshot iterate `xHat_{prev}`. Within
`FUM`, round `t < T i` draws `u_t` uniformly from `{0, …, i - 2}` and forms the 3-oracle variance-
reduced estimator `csvrgRoundEst`, using the iterate-averaging normalizer
`Z = T_i * (T_i - 1) / 2 + T_i * (β - 1) = ∑_{s < T_i} (s + β - 1)` (`β = 72 * L ^ 2 / μ ^ 2`).

## Main declarations

* **Frequent Update Method (`FUM`)**:
  `fumEstimator`, `fumEstimator_of_lt`, `fumTraj`,
  `fumTraj_mem`, `fumTraj_congr_uSeq`, `fumOutput`,
  `sum_range_fumWeight`, `fumOutput_mem`,
  `fumOutput_mem_of_le`, `ConvexOn.apply_fumOutput_le`.
* **Sample space, uniform probability measure & coordinate independence**:
  `CsvrgSampleSpace`, `csvrgMeasure`,
  `isProbabilityMeasure_csvrgMeasure`, `integral_csvrgMeasure_eq_avg`,
  `integral_csvrgMeasure_indep_coord_smul`,
  `integral_csvrgMeasure_indep_coord`.
* **Multi-stage `CSVRG` recursion, locality & feasibility**:
  `csvrgRoundSample`, `csvrgStageRun`, `csvrgOutput`,
  `csvrgTildeGrad`, `csvrgTildeGradBefore`,
  `csvrgRoundIter`, `csvrgRoundEst`,
  `csvrgOutput_congr_oracle`, `csvrgOutput_mem`,
  `csvrgRoundIter_mem`, `integral_csvrgRoundEst_condAvg_smul`.
* **Snapshot invariant, unbiasedness & variance bounds**:
  `csvrgTildeGradBefore_eq_prefixGrad`,
  `fumEstimator_avg_eq_prefixGrad`,
  `integral_csvrgRoundEst_eq_prefixGrad`,
  `integral_inner_prefixGrad_sub_csvrgRoundEst_eq_zero`,
  `fumEstimator_variance_le`,
  `integral_csvrgRoundEst_variance_le`,
  `integral_csvrgRoundEst_bounded_variance_repaired`,
  `integral_csvrgRoundEst_bounded_variance_of_one_le_mul`.

## Source correspondence

Read against compiled files in `arXiv:2406.04731v1`:

* `sections_updated/Algorithm.tex`:
  `fumEstimator`, `fumTraj`, `fumOutput`,
  `csvrgStageRun`, `csvrgOutput`, `csvrgTildeGrad`,
  `csvrgTildeGradBefore`, `csvrgRoundIter`, `csvrgRoundEst`,
  `integral_csvrgRoundEst_eq_prefixGrad`,
  `integral_csvrgRoundEst_bounded_variance_repaired`,
  `integral_csvrgRoundEst_bounded_variance_of_one_le_mul`.
* `sections_updated/MainSketch.tex`:
  `csvrgTildeGradBefore_eq_prefixGrad`,
  `fumEstimator_variance_le`, `integral_csvrgRoundEst_variance_le`.
* `appendix_updated/BiasVariance.tex` (proofs of `\label{lemm:induction_var}` and
  `\label{l:unbias}`):
  `csvrgTildeGradBefore_eq_prefixGrad`,
  `fumEstimator_avg_eq_prefixGrad`,
  `integral_csvrgRoundEst_eq_prefixGrad`,
  `integral_inner_prefixGrad_sub_csvrgRoundEst_eq_zero`.
* `appendix_updated/Variance.tex` (proofs of `\label{lemm:variance}` and
  `\label{l:bounded_variance}`):
  `fumEstimator_variance_le`, `integral_csvrgRoundEst_variance_le`,
  `integral_csvrgRoundEst_bounded_variance_repaired`,
  `integral_csvrgRoundEst_bounded_variance_of_one_le_mul`.

## Formalization Notes

In `arXiv:2406.04731v1`:

1. `sections_updated/Algorithm.tex` and
   `appendix_updated/Variance.tex` (line 28) bound the snapshot lag at `FUM` via
   `i - prev ≤ α * i`, which holds once `1 ≤ α * i`
   (`integral_csvrgRoundEst_bounded_variance_of_one_le_mul`), whereas on early stages
   with `α * i < 1` the reset `prev = i - 1` yields `i - prev = 1` and relative lag
   `1 / (2 * i - 1)`. The sharp all-stage variance bound replaces `α ^ 2` by
   `max (α ^ 2) (1 / (2 * i - 1) ^ 2)`
   (`integral_csvrgRoundEst_bounded_variance_repaired`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2406_04731

open Optimization

/-! ### Frequent Update Method (`FUM`) estimator, trajectory, and output -/

section FumEstimator
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Variance-reduced gradient estimator at stage `i` (`2 ≤ i ≤ n`) of the Frequent Update Method:
for index `u : ℕ`, evaluates
`(1 - 1 / i) • (g (u % (i - 1)) x - g (u % (i - 1)) xPrev + tildeGradPrev) + (1 / i) • g (i - 1) x`,
totalized to `0` outside `2 ≤ i ≤ n`. -/
noncomputable def fumEstimator {n : ℕ} (g : Fin n → H → H) (i : ℕ)
    (xPrev tildeGradPrev x : H) (u : ℕ) : H :=
  if h : 2 ≤ i ∧ i ≤ n then
    (1 - 1 / (i : ℝ)) •
        (g ⟨u % (i - 1), by have := Nat.mod_lt u (by omega : 0 < i - 1); omega⟩ x -
          g ⟨u % (i - 1), by have := Nat.mod_lt u (by omega : 0 < i - 1); omega⟩ xPrev +
          tildeGradPrev) +
      (1 / (i : ℝ)) • g ⟨i - 1, by omega⟩ x
  else 0

/-- Definitional unfolding of `fumEstimator`. -/
theorem fumEstimator_def {n : ℕ} (g : Fin n → H → H) (i : ℕ)
    (xPrev tildeGradPrev x : H) (u : ℕ) :
    fumEstimator g i xPrev tildeGradPrev x u =
      if h : 2 ≤ i ∧ i ≤ n then
        (1 - 1 / (i : ℝ)) •
            (g ⟨u % (i - 1), by have := Nat.mod_lt u (by omega : 0 < i - 1); omega⟩ x -
              g ⟨u % (i - 1), by have := Nat.mod_lt u (by omega : 0 < i - 1); omega⟩ xPrev +
              tildeGradPrev) +
          (1 / (i : ℝ)) • g ⟨i - 1, by omega⟩ x
      else 0 := rfl

/-- When `2 ≤ i ≤ n` and `u < i - 1`, `fumEstimator` evaluates `g` directly at `⟨u, _⟩` and
`⟨i - 1, _⟩` without modular reduction. -/
theorem fumEstimator_of_lt {n : ℕ} (g : Fin n → H → H) {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (xPrev tildeGradPrev x : H) {u : ℕ} (hu : u < i - 1) :
    fumEstimator g i xPrev tildeGradPrev x u =
      (1 - 1 / (i : ℝ)) •
          (g ⟨u, by omega⟩ x - g ⟨u, by omega⟩ xPrev + tildeGradPrev) +
        (1 / (i : ℝ)) • g ⟨i - 1, by omega⟩ x := by
  rw [fumEstimator_def, dite_eq_left ⟨hi, hin⟩]
  have hfin : (⟨u % (i - 1), by have := Nat.mod_lt u (by omega : 0 < i - 1); omega⟩ : Fin n) =
      ⟨u, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt hu)
  rw [hfin]

/-- Prefix oracle locality of `fumEstimator`: stage `i` queries `g j` only for `j.1 < i`. -/
theorem fumEstimator_congr {n : ℕ} {g₁ g₂ : Fin n → H → H} {i : ℕ}
    {xPrev tildeGradPrev x : H} {u : ℕ}
    (hg : ∀ j : Fin n, j.1 < i → g₁ j x = g₂ j x ∧ g₁ j xPrev = g₂ j xPrev) :
    fumEstimator g₁ i xPrev tildeGradPrev x u = fumEstimator g₂ i xPrev tildeGradPrev x u := by
  rw [fumEstimator_def, fumEstimator_def]
  split_ifs with h
  · obtain ⟨hi, _⟩ := h
    have hu_lt : u % (i - 1) < i := by have := Nat.mod_lt u (by omega : 0 < i - 1); omega
    have hi_lt : i - 1 < i := by omega
    rw [(hg ⟨u % (i - 1), _⟩ hu_lt).1, (hg ⟨u % (i - 1), _⟩ hu_lt).2, (hg ⟨i - 1, _⟩ hi_lt).1]
  · rfl

end FumEstimator

section FumAlgorithm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Projected stochastic gradient trajectory `t ↦ x_i^t` of the Frequent Update Method at stage `i`
starting from `xInit`, with snapshot iterate `xPrev`, control variate `tildeGradPrev`, and sampled
index sequence `uSeq : ℕ → ℕ`. -/
noncomputable def fumTraj {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L : ℝ) (i : ℕ)
    (xInit xPrev tildeGradPrev : H) (uSeq : ℕ → ℕ) : ℕ → H
  | 0 => xInit
  | t + 1 =>
      let xt := fumTraj D g μ L i xInit xPrev tildeGradPrev uSeq t
      metricProj D (xt - (4 / (μ * ((t : ℝ) + 72 * L ^ 2 / μ ^ 2))) •
        fumEstimator g i xPrev tildeGradPrev xt (uSeq t))

@[simp, grind =]
theorem fumTraj_zero {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L : ℝ) (i : ℕ)
    (xInit xPrev tildeGradPrev : H) (uSeq : ℕ → ℕ) :
    fumTraj D g μ L i xInit xPrev tildeGradPrev uSeq 0 = xInit := rfl

/-- Step-`(t + 1)` recurrence for `fumTraj`. -/
theorem fumTraj_succ {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L : ℝ) (i : ℕ)
    (xInit xPrev tildeGradPrev : H) (uSeq : ℕ → ℕ) (t : ℕ) :
    fumTraj D g μ L i xInit xPrev tildeGradPrev uSeq (t + 1) =
      metricProj D (fumTraj D g μ L i xInit xPrev tildeGradPrev uSeq t -
        (4 / (μ * ((t : ℝ) + 72 * L ^ 2 / μ ^ 2))) •
          fumEstimator g i xPrev tildeGradPrev
            (fumTraj D g μ L i xInit xPrev tildeGradPrev uSeq t) (uSeq t)) := rfl

/-- Feasibility of all `fumTraj` iterates on a closed convex set `D` from `xInit ∈ D`. -/
theorem fumTraj_mem {n : ℕ} {D : Set H} {g : Fin n → H → H} {μ L : ℝ} {i : ℕ}
    {xInit xPrev tildeGradPrev : H} {uSeq : ℕ → ℕ}
    (hxInit : xInit ∈ D) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (t : ℕ) :
    fumTraj D g μ L i xInit xPrev tildeGradPrev uSeq t ∈ D := by
  cases t with
  | zero => exact hxInit
  | succ _ => rw [fumTraj_succ]; exact metricProj_mem ⟨xInit, hxInit⟩ hD_closed hD_conv _

/-- Causal locality of `fumTraj` in both the prefix gradient oracle `g j` (`j.1 < i`) and the
sampled index prefix `uSeq s` (`s < t`). -/
theorem fumTraj_congr {n : ℕ} {D : Set H} {g₁ g₂ : Fin n → H → H} {μ L : ℝ} {i : ℕ}
    {xInit xPrev tildeGradPrev : H} {uSeq₁ uSeq₂ : ℕ → ℕ} {t : ℕ}
    (hg : ∀ j : Fin n, j.1 < i → g₁ j = g₂ j)
    (hu : ∀ s < t, uSeq₁ s = uSeq₂ s) :
    fumTraj D g₁ μ L i xInit xPrev tildeGradPrev uSeq₁ t =
      fumTraj D g₂ μ L i xInit xPrev tildeGradPrev uSeq₂ t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    rw [fumTraj_succ, fumTraj_succ, ih (fun r hr ↦ hu r (Nat.lt_succ_of_lt hr)),
      hu s (Nat.lt_succ_self s),
      fumEstimator_congr fun j hj ↦ ⟨congrFun (hg j hj) _, congrFun (hg j hj) _⟩]

/-- Round-prefix locality of `fumTraj`: `fumTraj ... t` depends on `uSeq` only at rounds `s < t`. -/
theorem fumTraj_congr_uSeq {n : ℕ} {D : Set H} {g : Fin n → H → H} {μ L : ℝ} {i : ℕ}
    {xInit xPrev tildeGradPrev : H} {uSeq₁ uSeq₂ : ℕ → ℕ} {t : ℕ}
    (hu : ∀ s < t, uSeq₁ s = uSeq₂ s) :
    fumTraj D g μ L i xInit xPrev tildeGradPrev uSeq₁ t =
      fumTraj D g μ L i xInit xPrev tildeGradPrev uSeq₂ t :=
  fumTraj_congr (fun _ _ ↦ rfl) hu

/-- Weighted iterate average returned by the Frequent Update Method after `T_i` inner steps:
with `β = 72 * L ^ 2 / μ ^ 2` and `Z = T_i * (T_i - 1) / 2 + T_i * (β - 1)`, outputs
`Z⁻¹ • ∑ s ∈ Finset.range T_i, (s + β - 1) • fumTraj ... (s + 1)` when `0 < T_i` and `0 < Z`,
and defaults to `xInit` otherwise. -/
noncomputable def fumOutput {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L : ℝ) (i T_i : ℕ)
    (xInit xPrev tildeGradPrev : H) (uSeq : ℕ → ℕ) : H :=
  let β := 72 * L ^ 2 / μ ^ 2
  let Z := (T_i : ℝ) * ((T_i : ℝ) - 1) / 2 + (T_i : ℝ) * (β - 1)
  if T_i = 0 ∨ Z ≤ 0 then xInit
  else Z⁻¹ • ∑ s ∈ Finset.range T_i,
    ((s : ℝ) + β - 1) • fumTraj D g μ L i xInit xPrev tildeGradPrev uSeq (s + 1)

/-- Definitional unfolding of `fumOutput`. -/
theorem fumOutput_def {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L : ℝ) (i T_i : ℕ)
    (xInit xPrev tildeGradPrev : H) (uSeq : ℕ → ℕ) :
    fumOutput D g μ L i T_i xInit xPrev tildeGradPrev uSeq =
      let β := 72 * L ^ 2 / μ ^ 2
      let Z := (T_i : ℝ) * ((T_i : ℝ) - 1) / 2 + (T_i : ℝ) * (β - 1)
      if T_i = 0 ∨ Z ≤ 0 then xInit
      else Z⁻¹ • ∑ s ∈ Finset.range T_i,
        ((s : ℝ) + β - 1) • fumTraj D g μ L i xInit xPrev tildeGradPrev uSeq (s + 1) := rfl

/-- Exact normalizing-constant identity `∑_{s < T_i} (s + β - 1) = T_i (T_i - 1) / 2 + T_i (β - 1)`
for all `T_i : ℕ` and `β : ℝ`. -/
theorem sum_range_fumWeight (T_i : ℕ) (β : ℝ) :
    ∑ s ∈ Finset.range T_i, ((s : ℝ) + β - 1) =
      (T_i : ℝ) * ((T_i : ℝ) - 1) / 2 + (T_i : ℝ) * (β - 1) := by
  have hid : ∑ s ∈ Finset.range T_i, (s : ℝ) = (T_i : ℝ) * ((T_i : ℝ) - 1) / 2 := by
    induction T_i with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring
  calc ∑ s ∈ Finset.range T_i, ((s : ℝ) + β - 1)
      = ∑ s ∈ Finset.range T_i, ((s : ℝ) + (β - 1)) := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ s ∈ Finset.range T_i, (s : ℝ)) + ∑ _s ∈ Finset.range T_i, (β - 1) :=
          Finset.sum_add_distrib
    _ = (T_i : ℝ) * ((T_i : ℝ) - 1) / 2 + (T_i : ℝ) * (β - 1) := by
          rw [hid, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Causal locality of `fumOutput` in both `g j` (`j.1 < i`) and `uSeq s` (`s < T_i`). -/
theorem fumOutput_congr {n : ℕ} {D : Set H} {g₁ g₂ : Fin n → H → H} {μ L : ℝ} {i T_i : ℕ}
    {xInit xPrev tildeGradPrev : H} {uSeq₁ uSeq₂ : ℕ → ℕ}
    (hg : ∀ j : Fin n, j.1 < i → g₁ j = g₂ j) (hu : ∀ s < T_i, uSeq₁ s = uSeq₂ s) :
    fumOutput D g₁ μ L i T_i xInit xPrev tildeGradPrev uSeq₁ =
      fumOutput D g₂ μ L i T_i xInit xPrev tildeGradPrev uSeq₂ := by
  rw [fumOutput_def, fumOutput_def]; dsimp only
  split_ifs with h
  · rfl
  · congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s < T_i := Finset.mem_range.mp hs
    rw [fumTraj_congr hg fun r hr ↦ hu r (by omega)]

/-- Round-prefix locality of `fumOutput`: `fumOutput` depends on `uSeq` only at `s < T_i`. -/
theorem fumOutput_congr_uSeq {n : ℕ} {D : Set H} {g : Fin n → H → H} {μ L : ℝ} {i T_i : ℕ}
    {xInit xPrev tildeGradPrev : H} {uSeq₁ uSeq₂ : ℕ → ℕ}
    (hu : ∀ s < T_i, uSeq₁ s = uSeq₂ s) :
    fumOutput D g μ L i T_i xInit xPrev tildeGradPrev uSeq₁ =
      fumOutput D g μ L i T_i xInit xPrev tildeGradPrev uSeq₂ :=
  fumOutput_congr (fun _ _ ↦ rfl) hu

/-- Feasibility of `fumOutput` on a closed convex set `D` from `xInit ∈ D` whenever the averaging
weights `(s : ℝ) + 72 * L ^ 2 / μ ^ 2 - 1` are nonnegative for all `s < T_i`. -/
theorem fumOutput_mem {n : ℕ} {D : Set H} {g : Fin n → H → H} {μ L : ℝ} {i T_i : ℕ}
    {xInit xPrev tildeGradPrev : H} {uSeq : ℕ → ℕ}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hxInit : xInit ∈ D)
    (hw : ∀ s < T_i, 0 ≤ (s : ℝ) + 72 * L ^ 2 / μ ^ 2 - 1) :
    fumOutput D g μ L i T_i xInit xPrev tildeGradPrev uSeq ∈ D := by
  rw [fumOutput_def]
  set β := 72 * L ^ 2 / μ ^ 2
  set Z := (T_i : ℝ) * ((T_i : ℝ) - 1) / 2 + (T_i : ℝ) * (β - 1)
  dsimp only
  split_ifs with hdeg
  · exact hxInit
  · push Not at hdeg
    obtain ⟨_, hZ_pos⟩ := hdeg
    rw [Finset.smul_sum, Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _]
    refine hD_conv.sum_mem (fun s hs ↦
        mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hw s (Finset.mem_range.mp hs))) ?_
      (fun s _ ↦ fumTraj_mem hxInit hD_closed hD_conv (s + 1))
    rw [← Finset.mul_sum, sum_range_fumWeight]
    exact inv_mul_cancel₀ hZ_pos.ne'

/-- Unconditional feasibility of `fumOutput` on a closed convex set `D` from `xInit ∈ D` whenever
`0 < μ` and `μ ≤ L`. -/
theorem fumOutput_mem_of_le {n : ℕ} {D : Set H} {g : Fin n → H → H} {μ L : ℝ} {i T_i : ℕ}
    {xInit xPrev tildeGradPrev : H} {uSeq : ℕ → ℕ}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hxInit : xInit ∈ D)
    (hμ : 0 < μ) (hμL : μ ≤ L) :
    fumOutput D g μ L i T_i xInit xPrev tildeGradPrev uSeq ∈ D := by
  refine fumOutput_mem hD_closed hD_conv hxInit fun s _ ↦ ?_
  have hκ2 : 1 ≤ L ^ 2 / μ ^ 2 := by rw [← div_pow]; exact one_le_pow₀ ((one_le_div hμ).mpr hμL)
  have h72 : (72 : ℝ) ≤ 72 * L ^ 2 / μ ^ 2 := by
    rw [show 72 * L ^ 2 / μ ^ 2 = 72 * (L ^ 2 / μ ^ 2) by ring]; linarith
  have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  linarith

private lemma fumOutput_mem_of_subsingleton_domain {n : ℕ} {D : Set H} {g : Fin n → H → H}
    {μ L : ℝ} {i T_i : ℕ} {xInit xPrev tildeGradPrev : H} {uSeq : ℕ → ℕ}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hxInit : xInit ∈ D)
    (hsub : ∀ y ∈ D, y = xInit) :
    fumOutput D g μ L i T_i xInit xPrev tildeGradPrev uSeq ∈ D := by
  rw [fumOutput_def]
  set β := 72 * L ^ 2 / μ ^ 2
  set Z := (T_i : ℝ) * ((T_i : ℝ) - 1) / 2 + (T_i : ℝ) * (β - 1)
  dsimp only
  split_ifs with hdeg
  · exact hxInit
  · push Not at hdeg
    obtain ⟨_, hZ_pos⟩ := hdeg
    have hconst : ∑ s ∈ Finset.range T_i,
          ((s : ℝ) + β - 1) • fumTraj D g μ L i xInit xPrev tildeGradPrev uSeq (s + 1) =
        ∑ s ∈ Finset.range T_i, ((s : ℝ) + β - 1) • xInit :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hsub _ (fumTraj_mem hxInit hD_closed hD_conv (s + 1))]
    rw [hconst, ← Finset.sum_smul, sum_range_fumWeight, smul_smul, inv_mul_cancel₀ hZ_pos.ne',
      one_smul]
    exact hxInit

/-- Jensen upper bound for any convex objective `φ` on `D` evaluated at `fumOutput` when `0 < T_i`,
`0 < Z`, and the averaging weights are nonnegative. -/
theorem ConvexOn.apply_fumOutput_le {n : ℕ} {D : Set H} {φ : H → ℝ}
    (hφ : ConvexOn ℝ D φ) (hD_closed : IsClosed D)
    {g : Fin n → H → H} {μ L : ℝ} {i T_i : ℕ}
    {xInit xPrev tildeGradPrev : H} {uSeq : ℕ → ℕ} (hxInit : xInit ∈ D) (hT : 0 < T_i)
    (hw : ∀ s < T_i, 0 ≤ (s : ℝ) + 72 * L ^ 2 / μ ^ 2 - 1)
    (hZ : 0 < (T_i : ℝ) * ((T_i : ℝ) - 1) / 2 + (T_i : ℝ) * (72 * L ^ 2 / μ ^ 2 - 1)) :
    let β := 72 * L ^ 2 / μ ^ 2
    let Z := (T_i : ℝ) * ((T_i : ℝ) - 1) / 2 + (T_i : ℝ) * (β - 1)
    φ (fumOutput D g μ L i T_i xInit xPrev tildeGradPrev uSeq) ≤
      Z⁻¹ * ∑ s ∈ Finset.range T_i,
        ((s : ℝ) + β - 1) * φ (fumTraj D g μ L i xInit xPrev tildeGradPrev uSeq (s + 1)) := by
  intro β Z
  have hnot_deg : ¬ (T_i = 0 ∨ Z ≤ 0) := by push Not; exact ⟨hT.ne', hZ⟩
  rw [fumOutput_def]
  change φ (if T_i = 0 ∨ Z ≤ 0 then xInit else
    Z⁻¹ • ∑ s ∈ Finset.range T_i,
      ((s : ℝ) + β - 1) • fumTraj D g μ L i xInit xPrev tildeGradPrev uSeq (s + 1)) ≤ _
  rw [ite_eq_right hnot_deg, Finset.smul_sum, Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _]
  refine (hφ.map_sum_le
      (fun s hs ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (hw s (Finset.mem_range.mp hs))) ?_
      (fun s _ ↦ fumTraj_mem hxInit hD_closed hφ.1 (s + 1))).trans_eq ?_
  · rw [← Finset.mul_sum, sum_range_fumWeight]; exact inv_mul_cancel₀ hZ.ne'
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [β, Z]; simp only [smul_eq_mul, mul_assoc]

end FumAlgorithm

/-! ### Multi-stage `CSVRG` sample space and uniform product measure -/

section SampleSpace

/-- Finite sample space of random component draws across all stages `m : Fin n` (corresponding to
stage `m.1 + 1`) and inner rounds `r : Fin (T (m.1 + 1))` of CSVRG, with values in
`Fin (max 1 m.1)`. -/
abbrev CsvrgSampleSpace (n : ℕ) (T : ℕ → ℕ) : Type :=
  ∀ m : Fin n, Fin (T (m.1 + 1)) → Fin (max 1 m.1)

/-- `CsvrgSampleSpace n T` has positive cardinality for every `n : ℕ` and schedule `T : ℕ → ℕ`. -/
theorem card_csvrgSampleSpace_pos (n : ℕ) (T : ℕ → ℕ) :
    0 < Fintype.card (CsvrgSampleSpace n T) := by
  have : Nonempty (CsvrgSampleSpace n T) := ⟨fun _ _ ↦ ⟨0, by positivity⟩⟩
  exact Fintype.card_pos

/-- Uniform probability measure on `CsvrgSampleSpace n T`. -/
noncomputable def csvrgMeasure (n : ℕ) (T : ℕ → ℕ) : Measure (CsvrgSampleSpace n T) :=
  ((Fintype.card (CsvrgSampleSpace n T) : ℝ≥0∞))⁻¹ • Measure.count

/-- Definitional unfolding of `csvrgMeasure`. -/
theorem csvrgMeasure_def (n : ℕ) (T : ℕ → ℕ) :
    csvrgMeasure n T =
      ((Fintype.card (CsvrgSampleSpace n T) : ℝ≥0∞))⁻¹ • Measure.count := rfl

@[simp, grind =]
theorem csvrgMeasure_singleton (n : ℕ) (T : ℕ → ℕ) (ω : CsvrgSampleSpace n T) :
    csvrgMeasure n T {ω} = ((Fintype.card (CsvrgSampleSpace n T) : ℝ≥0∞))⁻¹ := by
  rw [csvrgMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one]

/-- `csvrgMeasure n T` is unconditionally a probability measure for all `n` and `T`. -/
instance isProbabilityMeasure_csvrgMeasure (n : ℕ) (T : ℕ → ℕ) :
    IsProbabilityMeasure (csvrgMeasure n T) := by
  have hpos := card_csvrgSampleSpace_pos n T
  refine ⟨?_⟩
  rw [csvrgMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- Bochner integral over `csvrgMeasure n T` equals the finite uniform average over
`CsvrgSampleSpace n T`. -/
theorem integral_csvrgMeasure_eq_avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) (T : ℕ → ℕ) (φ : CsvrgSampleSpace n T → E) :
    ∫ ω, φ ω ∂(csvrgMeasure n T) =
      (Fintype.card (CsvrgSampleSpace n T) : ℝ)⁻¹ • ∑ ω : CsvrgSampleSpace n T, φ ω := by
  rw [integral_fintype .of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [measureReal_def, csvrgMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private def csvrgUpdateCoord {n : ℕ} {T : ℕ → ℕ} (ω : CsvrgSampleSpace n T) (m : Fin n)
    (r : Fin (T (m.1 + 1))) (u : Fin (max 1 m.1)) : CsvrgSampleSpace n T :=
  Function.update ω m (Function.update (ω m) r u)

private lemma csvrgUpdateCoord_self {n : ℕ} {T : ℕ → ℕ} (ω : CsvrgSampleSpace n T) (m : Fin n)
    (r : Fin (T (m.1 + 1))) (u : Fin (max 1 m.1)) :
    csvrgUpdateCoord ω m r u m r = u := by simp [csvrgUpdateCoord]

private lemma csvrgUpdateCoord_idem {n : ℕ} {T : ℕ → ℕ} (ω : CsvrgSampleSpace n T) (m : Fin n)
    (r : Fin (T (m.1 + 1))) (u v : Fin (max 1 m.1)) :
    csvrgUpdateCoord (csvrgUpdateCoord ω m r u) m r v = csvrgUpdateCoord ω m r v := by
  ext m' r'
  by_cases hm : m' = m
  · subst hm
    by_cases hr : r' = r
    · subst hr; simp [csvrgUpdateCoord]
    · simp [csvrgUpdateCoord, hr]
  · simp [csvrgUpdateCoord, hm]

private lemma csvrgUpdateCoord_apply_self {n : ℕ} {T : ℕ → ℕ} (ω : CsvrgSampleSpace n T)
    (m : Fin n) (r : Fin (T (m.1 + 1))) :
    csvrgUpdateCoord ω m r (ω m r) = ω := by
  ext m' r'
  by_cases hm : m' = m
  · subst hm
    by_cases hr : r' = r
    · subst hr; simp [csvrgUpdateCoord]
    · simp [csvrgUpdateCoord]
  · simp [csvrgUpdateCoord, hm]

/-- Vector-valued stage/round independence identity under `csvrgMeasure`: if `ψ` is invariant under
updating coordinate `(m, r)`, integrating `Φ (ψ ω) (ω m r)` replaces `ω m r` by its uniform
average over `Fin (max 1 m.1)`. -/
theorem integral_csvrgMeasure_indep_coord_smul {E F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {n : ℕ} {T : ℕ → ℕ}
    (m : Fin n) (r : Fin (T (m.1 + 1))) (ψ : CsvrgSampleSpace n T → E)
    (hψ : ∀ ω u, ψ (Function.update ω m (Function.update (ω m) r u)) = ψ ω)
    (Φ : E → Fin (max 1 m.1) → F) :
    ∫ ω, Φ (ψ ω) (ω m r) ∂(csvrgMeasure n T) =
      ∫ ω, ((max 1 m.1 : ℝ)⁻¹ • ∑ u : Fin (max 1 m.1), Φ (ψ ω) u) ∂(csvrgMeasure n T) := by
  rw [integral_csvrgMeasure_eq_avg, integral_csvrgMeasure_eq_avg]
  congr 1
  let u₀ : Fin (max 1 m.1) := ⟨0, by positivity⟩
  let B := {ω : CsvrgSampleSpace n T // ω m r = u₀}
  let e : B × Fin (max 1 m.1) ≃ CsvrgSampleSpace n T :=
    { toFun := fun p ↦ csvrgUpdateCoord p.1.1 m r p.2
      invFun := fun ω ↦ (⟨csvrgUpdateCoord ω m r u₀, csvrgUpdateCoord_self ω m r u₀⟩, ω m r)
      left_inv := fun ⟨⟨ω, hω⟩, u⟩ ↦ by
        ext1
        · ext1; dsimp only; rw [csvrgUpdateCoord_idem, ← hω, csvrgUpdateCoord_apply_self]
        · exact csvrgUpdateCoord_self ω m r u
      right_inv := fun ω ↦ by dsimp only; rw [csvrgUpdateCoord_idem, csvrgUpdateCoord_apply_self] }
  rw [← Fintype.sum_equiv e (fun p ↦ Φ (ψ (e p)) (e p m r)) (fun ω ↦ Φ (ψ ω) (ω m r))
      (fun _ ↦ rfl),
    ← Fintype.sum_equiv e
      (fun p ↦ (max 1 m.1 : ℝ)⁻¹ • ∑ u : Fin (max 1 m.1), Φ (ψ (e p)) u)
      (fun ω ↦ (max 1 m.1 : ℝ)⁻¹ • ∑ u : Fin (max 1 m.1), Φ (ψ ω) u) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have he_apply : ∀ u : Fin (max 1 m.1), e (b, u) = csvrgUpdateCoord b.1 m r u := fun _ ↦ rfl
  have h1 : ∑ u : Fin (max 1 m.1), Φ (ψ (e (b, u))) (e (b, u) m r) =
      ∑ u : Fin (max 1 m.1), Φ (ψ b.1) u :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [he_apply u, csvrgUpdateCoord_self, show csvrgUpdateCoord b.1 m r u =
        Function.update b.1 m (Function.update (b.1 m) r u) from rfl, hψ]
  have h2 : ∑ u : Fin (max 1 m.1),
        ((max 1 m.1 : ℝ)⁻¹ • ∑ v : Fin (max 1 m.1), Φ (ψ (e (b, u))) v) =
      ∑ v : Fin (max 1 m.1), Φ (ψ b.1) v := by
    have hconst : ∑ u : Fin (max 1 m.1),
          ((max 1 m.1 : ℝ)⁻¹ • ∑ v : Fin (max 1 m.1), Φ (ψ (e (b, u))) v) =
        ∑ _u : Fin (max 1 m.1),
          ((max 1 m.1 : ℝ)⁻¹ • ∑ v : Fin (max 1 m.1), Φ (ψ b.1) v) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [he_apply u, show csvrgUpdateCoord b.1 m r u =
          Function.update b.1 m (Function.update (b.1 m) r u) from rfl, hψ]
    have hmul : ((max 1 m.1 : ℕ) : ℝ) * (max (1 : ℝ) (m.1 : ℝ))⁻¹ = 1 := by
      rw [Nat.cast_max, Nat.cast_one]; exact mul_inv_cancel₀ (by positivity)
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hmul, one_smul]
  rw [h1, h2]

/-- Real-valued stage/round independence identity under `csvrgMeasure`: if `ψ` does not depend on
coordinate `(m, r)`, then `∫ ω, Φ (ψ ω) (ω m r) ∂(csvrgMeasure n T)` equals
`∫ ω, ((max 1 m.1 : ℝ)⁻¹ * ∑ u : Fin (max 1 m.1), Φ (ψ ω) u) ∂(csvrgMeasure n T)`. -/
theorem integral_csvrgMeasure_indep_coord {E : Type*} {n : ℕ} {T : ℕ → ℕ}
    (m : Fin n) (r : Fin (T (m.1 + 1))) (ψ : CsvrgSampleSpace n T → E)
    (hψ : ∀ ω u, ψ (Function.update ω m (Function.update (ω m) r u)) = ψ ω)
    (Φ : E → Fin (max 1 m.1) → ℝ) :
    ∫ ω, Φ (ψ ω) (ω m r) ∂(csvrgMeasure n T) =
      ∫ ω, ((max 1 m.1 : ℝ)⁻¹ * ∑ u : Fin (max 1 m.1), Φ (ψ ω) u) ∂(csvrgMeasure n T) := by
  simpa only [smul_eq_mul, Nat.cast_max, Nat.cast_one] using
    integral_csvrgMeasure_indep_coord_smul m r ψ hψ Φ

/-- Sampled component index `u_t` at stage `i` (`1 ≤ i ≤ n`) and inner round `t < T i` extracted
from `ω : CsvrgSampleSpace n T`, defaulting to `0` outside range. -/
def csvrgRoundSample {n : ℕ} {T : ℕ → ℕ} (ω : CsvrgSampleSpace n T) (i t : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ n ∧ t < T i then
    (ω ⟨i - 1, by omega⟩ ⟨t, by dsimp; rw [Nat.sub_add_cancel h.1]; exact h.2.2⟩).1
  else 0

/-- Definitional unfolding of `csvrgRoundSample`. -/
theorem csvrgRoundSample_def {n : ℕ} {T : ℕ → ℕ} (ω : CsvrgSampleSpace n T) (i t : ℕ) :
    csvrgRoundSample ω i t =
      if h : 1 ≤ i ∧ i ≤ n ∧ t < T i then
        (ω ⟨i - 1, by omega⟩ ⟨t, by dsimp; rw [Nat.sub_add_cancel h.1]; exact h.2.2⟩).1
      else 0 := rfl

/-- In-bounds evaluation of `csvrgRoundSample` at stage `1 ≤ i ≤ n` and round `t < T i`. -/
theorem csvrgRoundSample_of_lt {n : ℕ} {T : ℕ → ℕ} (ω : CsvrgSampleSpace n T)
    {i t : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (ht : t < T i) :
    csvrgRoundSample ω i t =
      (ω ⟨i - 1, by omega⟩ ⟨t, by dsimp; rw [Nat.sub_add_cancel hi]; exact ht⟩).1 := by
  rw [csvrgRoundSample_def, dite_eq_left ⟨hi, hin, ht⟩]

/-- For `2 ≤ i ≤ n` and `t < T i`, `csvrgRoundSample ω i t < i - 1`. -/
theorem csvrgRoundSample_lt_sub_one {n : ℕ} {T : ℕ → ℕ} (ω : CsvrgSampleSpace n T)
    {i t : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (ht : t < T i) :
    csvrgRoundSample ω i t < i - 1 := by
  have hi1 : 1 ≤ i := by omega
  rw [csvrgRoundSample_of_lt ω hi1 hin ht]
  have hlt := (ω ⟨i - 1, by omega⟩ ⟨t, by dsimp; rw [Nat.sub_add_cancel hi1]; exact ht⟩).2
  dsimp at hlt; omega

end SampleSpace

/-! ### Multi-stage `CSVRG` state recursion, causal locality, and feasibility -/

section CsvrgAlgorithm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Multi-stage `CSVRG` state `(xHist, tildeGrad)` after completing stage `i` from initial point
`x₀ : H` under component gradient oracle `g : Fin n → H → H` and random draws
`ω : CsvrgSampleSpace n T`. -/
noncomputable def csvrgStageRun {n : ℕ} (D : Set H) (g : Fin n → H → H)
    (μ L G ε α : ℝ) (T : ℕ → ℕ) (x₀ : H) : ℕ → CsvrgSampleSpace n T → (ℕ → H) × H
  | 0, _ => (fun _ ↦ x₀, 0)
  | 1, _ =>
      if h1 : 0 < n then
        let x1 := ((fun x ↦ metricProj D (x - (1 / L) • g ⟨0, h1⟩ x))^[stageOneGdSteps μ L G ε]) x₀
        (Function.update (fun _ ↦ x₀) 1 x1, g ⟨0, h1⟩ x1)
      else (fun _ ↦ x₀, 0)
  | m + 2, ω =>
      let prevRun := csvrgStageRun D g μ L G ε α T x₀ (m + 1) ω
      let i := m + 2
      if hin : i ≤ n then
        let prevFum := csvrgFumPrev α i
        let tgBefore :=
          if csvrgTrigger α (csvrgPrevBefore α i) i then
            ((i : ℝ) - 1)⁻¹ • ∑ k : Fin (i - 1), g ⟨k.1, by omega⟩ (prevRun.1 (i - 1))
          else prevRun.2
        let xi := fumOutput D g μ L i (T i) (prevRun.1 (i - 1)) (prevRun.1 prevFum)
          tgBefore (csvrgRoundSample ω i)
        let tgAfter :=
          if csvrgTrigger α (csvrgPrevBefore α i) i then
            (i : ℝ)⁻¹ • ∑ k : Fin i, g ⟨k.1, by omega⟩ xi
          else
            (1 - 1 / (i : ℝ)) • tgBefore +
              (1 / (i : ℝ)) • g ⟨i - 1, by omega⟩ (prevRun.1 prevFum)
        (Function.update prevRun.1 i xi, tgAfter)
      else prevRun

@[simp, grind =]
theorem csvrgStageRun_zero {n : ℕ} (D : Set H) (g : Fin n → H → H)
    (μ L G ε α : ℝ) (T : ℕ → ℕ) (x₀ : H) (ω : CsvrgSampleSpace n T) :
    csvrgStageRun D g μ L G ε α T x₀ 0 ω = (fun _ ↦ x₀, 0) := rfl

private lemma csvrgStageRun_fst_of_le {n : ℕ} (D : Set H) (g : Fin n → H → H)
    (μ L G ε α : ℝ) (T : ℕ → ℕ) (x₀ : H) (ω : CsvrgSampleSpace n T)
    {j k : ℕ} (hjk : j ≤ k) :
    (csvrgStageRun D g μ L G ε α T x₀ k ω).1 j =
      (csvrgStageRun D g μ L G ε α T x₀ j ω).1 j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    cases k with
    | zero =>
      have hj0 : j = 0 := by omega
      subst hj0
      dsimp only [csvrgStageRun]
      by_cases h1 : 0 < n
      · rw [dite_eq_left h1]; simp
      · rw [dite_eq_right h1]
    | succ m =>
      have hjne : j ≠ m + 2 := by omega
      dsimp only [csvrgStageRun]
      by_cases hin : m + 2 ≤ n
      · rw [dite_eq_left hin]; dsimp only; rw [Function.update_of_ne hjne, ih]
      · rw [dite_eq_right hin]; exact ih

/-- Stage-`i` output iterate `xHat_i(ω)` produced by `CSVRG`. -/
noncomputable def csvrgOutput {n : ℕ} (D : Set H) (g : Fin n → H → H)
    (μ L G ε α : ℝ) (T : ℕ → ℕ) (x₀ : H) (i : ℕ) (ω : CsvrgSampleSpace n T) : H :=
  (csvrgStageRun D g μ L G ε α T x₀ i ω).1 i

/-- Definitional unfolding of `csvrgOutput`. -/
theorem csvrgOutput_def {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (i : ℕ) (ω : CsvrgSampleSpace n T) :
    csvrgOutput D g μ L G ε α T x₀ i ω = (csvrgStageRun D g μ L G ε α T x₀ i ω).1 i := rfl

/-- End-of-stage cached control variate `tildeGrad_i(ω)` maintained by `CSVRG` after stage `i`. -/
noncomputable def csvrgTildeGrad {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (i : ℕ) (ω : CsvrgSampleSpace n T) : H :=
  (csvrgStageRun D g μ L G ε α T x₀ i ω).2

/-- Definitional unfolding of `csvrgTildeGrad`. -/
theorem csvrgTildeGrad_def {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (i : ℕ) (ω : CsvrgSampleSpace n T) :
    csvrgTildeGrad D g μ L G ε α T x₀ i ω = (csvrgStageRun D g μ L G ε α T x₀ i ω).2 := rfl

/-- Control variate `tildeGrad_{i-1}` passed into `FUM` at stage `i` (`2 ≤ i ≤ n`): recomputed as
`(i - 1)⁻¹ • ∑_{k < i - 1} g k xHat_{i-1}` when `csvrgTrigger α (csvrgPrevBefore α i) i` fires,
and inherited from `csvrgTildeGrad ... (i - 1)` otherwise (totalized to `0` outside `2 ≤ i ≤ n`). -/
noncomputable def csvrgTildeGradBefore {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (i : ℕ) (ω : CsvrgSampleSpace n T) : H :=
  if h : 2 ≤ i ∧ i ≤ n then
    if csvrgTrigger α (csvrgPrevBefore α i) i then
      ((i : ℝ) - 1)⁻¹ • ∑ k : Fin (i - 1),
        g ⟨k.1, by omega⟩ (csvrgOutput D g μ L G ε α T x₀ (i - 1) ω)
    else csvrgTildeGrad D g μ L G ε α T x₀ (i - 1) ω
  else 0

/-- Definitional unfolding of `csvrgTildeGradBefore`. -/
theorem csvrgTildeGradBefore_def {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (i : ℕ) (ω : CsvrgSampleSpace n T) :
    csvrgTildeGradBefore D g μ L G ε α T x₀ i ω =
      if h : 2 ≤ i ∧ i ≤ n then
        if csvrgTrigger α (csvrgPrevBefore α i) i then
          ((i : ℝ) - 1)⁻¹ • ∑ k : Fin (i - 1),
            g ⟨k.1, by omega⟩ (csvrgOutput D g μ L G ε α T x₀ (i - 1) ω)
        else csvrgTildeGrad D g μ L G ε α T x₀ (i - 1) ω
      else 0 := rfl

/-- Inner-loop iterate `x_i^t(ω)` at stage `i` and round `t` of `CSVRG`. -/
noncomputable def csvrgRoundIter {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (i t : ℕ) (ω : CsvrgSampleSpace n T) : H :=
  fumTraj D g μ L i (csvrgOutput D g μ L G ε α T x₀ (i - 1) ω)
    (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω)
    (csvrgTildeGradBefore D g μ L G ε α T x₀ i ω) (csvrgRoundSample ω i) t

/-- Definitional unfolding of `csvrgRoundIter`. -/
theorem csvrgRoundIter_def {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (i t : ℕ) (ω : CsvrgSampleSpace n T) :
    csvrgRoundIter D g μ L G ε α T x₀ i t ω =
      fumTraj D g μ L i (csvrgOutput D g μ L G ε α T x₀ (i - 1) ω)
        (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω)
        (csvrgTildeGradBefore D g μ L G ε α T x₀ i ω) (csvrgRoundSample ω i) t := rfl

/-- Inner-loop variance-reduced gradient estimator `∇_i^t(ω)` at stage `i` and round `t` of
`CSVRG`. -/
noncomputable def csvrgRoundEst {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (i t : ℕ) (ω : CsvrgSampleSpace n T) : H :=
  fumEstimator g i (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω)
    (csvrgTildeGradBefore D g μ L G ε α T x₀ i ω)
    (csvrgRoundIter D g μ L G ε α T x₀ i t ω) (csvrgRoundSample ω i t)

/-- Definitional unfolding of `csvrgRoundEst`. -/
theorem csvrgRoundEst_def {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (i t : ℕ) (ω : CsvrgSampleSpace n T) :
    csvrgRoundEst D g μ L G ε α T x₀ i t ω =
      fumEstimator g i (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω)
        (csvrgTildeGradBefore D g μ L G ε α T x₀ i ω)
        (csvrgRoundIter D g μ L G ε α T x₀ i t ω) (csvrgRoundSample ω i t) := rfl

@[simp, grind =]
theorem csvrgOutput_zero {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (ω : CsvrgSampleSpace n T) :
    csvrgOutput D g μ L G ε α T x₀ 0 ω = x₀ := rfl

/-- Stage-`1` output of `CSVRG` for `0 < n`: `stageOneGdSteps μ L G ε` steps of projected gradient
descent on `g ⟨0, hn⟩` at step size `1 / L` from `x₀`. -/
theorem csvrgOutput_one {n : ℕ} (hn : 0 < n) (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (ω : CsvrgSampleSpace n T) :
    csvrgOutput D g μ L G ε α T x₀ 1 ω =
      ((fun x ↦ metricProj D (x - (1 / L) • g ⟨0, hn⟩ x))^[stageOneGdSteps μ L G ε]) x₀ := by
  rw [csvrgOutput_def]; dsimp only [csvrgStageRun]
  rw [dite_eq_left hn]; dsimp only; exact Function.update_self 1 _ _

/-- When specialized to exact component gradients `g j = gradient (f j)` with `0 < n`, stage `1`
of `CSVRG` equals `projGdIter D (f ⟨0, hn⟩) (1 / L) (stageOneGdSteps μ L G ε) x₀`. -/
theorem csvrgOutput_one_gradient {n : ℕ} (hn : 0 < n) (D : Set H) (f : Fin n → H → ℝ)
    (μ L G ε α : ℝ) (T : ℕ → ℕ) (x₀ : H) (ω : CsvrgSampleSpace n T) :
    csvrgOutput D (fun j ↦ gradient (f j)) μ L G ε α T x₀ 1 ω =
      projGdIter D (f ⟨0, hn⟩) (1 / L) (stageOneGdSteps μ L G ε) x₀ := by
  rw [csvrgOutput_one hn, projGdIter_def]; rfl

/-- Stage-`1` end-of-stage cached gradient `tildeGrad_1 = g ⟨0, hn⟩ (xHat_1)` for `0 < n`. -/
theorem csvrgTildeGrad_one {n : ℕ} (hn : 0 < n) (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (ω : CsvrgSampleSpace n T) :
    csvrgTildeGrad D g μ L G ε α T x₀ 1 ω = g ⟨0, hn⟩ (csvrgOutput D g μ L G ε α T x₀ 1 ω) := by
  rw [csvrgTildeGrad_def, csvrgOutput_one hn]; dsimp only [csvrgStageRun]; rw [dite_eq_left hn]

/-- In-bounds evaluation of `csvrgTildeGradBefore` for `2 ≤ i ≤ n`. -/
theorem csvrgTildeGradBefore_of_two_le {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (ω : CsvrgSampleSpace n T) :
    csvrgTildeGradBefore D g μ L G ε α T x₀ i ω =
      if csvrgTrigger α (csvrgPrevBefore α i) i then
        ((i : ℝ) - 1)⁻¹ • ∑ k : Fin (i - 1),
          g ⟨k.1, by omega⟩ (csvrgOutput D g μ L G ε α T x₀ (i - 1) ω)
      else csvrgTildeGrad D g μ L G ε α T x₀ (i - 1) ω := by
  rw [csvrgTildeGradBefore_def, dite_eq_left ⟨hi, hin⟩]

/-- Stage-`i` output characterization (`2 ≤ i ≤ n`) as `fumOutput` called on `xHat_{i-1}`,
`xHat_{prev}`, and `csvrgTildeGradBefore`. -/
theorem csvrgOutput_of_two_le {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (ω : CsvrgSampleSpace n T) :
    csvrgOutput D g μ L G ε α T x₀ i ω =
      fumOutput D g μ L i (T i) (csvrgOutput D g μ L G ε α T x₀ (i - 1) ω)
        (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω)
        (csvrgTildeGradBefore D g μ L G ε α T x₀ i ω) (csvrgRoundSample ω i) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  have hp_le : csvrgFumPrev α (m + 2) ≤ m + 1 := csvrgFumPrev_le_sub_one α (by omega)
  have hprev : (csvrgStageRun D g μ L G ε α T x₀ (m + 1) ω).1 (csvrgFumPrev α (m + 2)) =
      csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α (m + 2)) ω :=
    csvrgStageRun_fst_of_le D g μ L G ε α T x₀ ω hp_le
  rw [csvrgOutput_def]; dsimp only [csvrgStageRun]
  rw [dite_eq_left hin]; dsimp only
  rw [Function.update_self, hprev,
    csvrgTildeGradBefore_of_two_le D g μ L G ε α T x₀ (by omega) hin ω]; rfl

/-- Stage-`i` end-of-stage control-variate recurrence (`2 ≤ i ≤ n`). -/
theorem csvrgTildeGrad_of_two_le {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (ω : CsvrgSampleSpace n T) :
    csvrgTildeGrad D g μ L G ε α T x₀ i ω =
      if csvrgTrigger α (csvrgPrevBefore α i) i then
        (i : ℝ)⁻¹ • ∑ k : Fin i, g ⟨k.1, by omega⟩ (csvrgOutput D g μ L G ε α T x₀ i ω)
      else
        (1 - 1 / (i : ℝ)) • csvrgTildeGradBefore D g μ L G ε α T x₀ i ω +
          (1 / (i : ℝ)) • g ⟨i - 1, by omega⟩
            (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  have hout := csvrgOutput_of_two_le D g μ L G ε α T x₀ (by omega) hin ω
  have hp_le : csvrgFumPrev α (m + 2) ≤ m + 1 := csvrgFumPrev_le_sub_one α (by omega)
  have hprev : (csvrgStageRun D g μ L G ε α T x₀ (m + 1) ω).1 (csvrgFumPrev α (m + 2)) =
      csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α (m + 2)) ω :=
    csvrgStageRun_fst_of_le D g μ L G ε α T x₀ ω hp_le
  rw [csvrgTildeGrad_def]; dsimp only [csvrgStageRun]
  rw [dite_eq_left hin]; dsimp only
  rw [hprev, hout, csvrgTildeGradBefore_of_two_le D g μ L G ε α T x₀ (by omega) hin ω]; rfl

@[simp, grind =]
theorem csvrgRoundIter_zero {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (i : ℕ) (ω : CsvrgSampleSpace n T) :
    csvrgRoundIter D g μ L G ε α T x₀ i 0 ω = csvrgOutput D g μ L G ε α T x₀ (i - 1) ω := rfl

/-- Step-`(t + 1)` inner-loop projected gradient recurrence for `csvrgRoundIter` driven by
`csvrgRoundEst`. -/
theorem csvrgRoundIter_succ {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ)
    (T : ℕ → ℕ) (x₀ : H) (i t : ℕ) (ω : CsvrgSampleSpace n T) :
    csvrgRoundIter D g μ L G ε α T x₀ i (t + 1) ω =
      metricProj D (csvrgRoundIter D g μ L G ε α T x₀ i t ω -
        (4 / (μ * ((t : ℝ) + 72 * L ^ 2 / μ ^ 2))) • csvrgRoundEst D g μ L G ε α T x₀ i t ω) := rfl

/-- Joint prefix oracle and sample locality of `csvrgStageRun`: stage `i` depends only on `g j`
with `j.1 < i` and random draws `ω m` with `m.1 + 1 ≤ i`. -/
theorem csvrgStageRun_congr {n : ℕ} {D : Set H} {g₁ g₂ : Fin n → H → H}
    {μ L G ε α : ℝ} {T : ℕ → ℕ} {x₀ : H} {i : ℕ} {ω₁ ω₂ : CsvrgSampleSpace n T}
    (hg : ∀ j : Fin n, j.1 < i → g₁ j = g₂ j)
    (hω : ∀ m : Fin n, m.1 + 1 ≤ i → ω₁ m = ω₂ m) :
    csvrgStageRun D g₁ μ L G ε α T x₀ i ω₁ = csvrgStageRun D g₂ μ L G ε α T x₀ i ω₂ := by
  induction i with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      dsimp only [csvrgStageRun]
      split_ifs with h1
      · rw [hg ⟨0, h1⟩ Nat.zero_lt_one]
      · rfl
    | succ m =>
      have hprev := ih (fun j hj ↦ hg j (by omega)) (fun m' hm' ↦ hω m' (by omega))
      dsimp only [csvrgStageRun]
      rw [hprev]
      by_cases hin : m + 2 ≤ n
      · rw [dite_eq_left hin, dite_eq_left hin]
        have htg :
            (if csvrgTrigger α (csvrgPrevBefore α (m + 2)) (m + 2) then
              (((m + 2 : ℕ) : ℝ) - 1)⁻¹ • ∑ k : Fin (m + 2 - 1),
                g₁ ⟨k.1, by omega⟩ ((csvrgStageRun D g₂ μ L G ε α T x₀ (m + 1) ω₂).1 (m + 2 - 1))
            else (csvrgStageRun D g₂ μ L G ε α T x₀ (m + 1) ω₂).2) =
            (if csvrgTrigger α (csvrgPrevBefore α (m + 2)) (m + 2) then
              (((m + 2 : ℕ) : ℝ) - 1)⁻¹ • ∑ k : Fin (m + 2 - 1),
                g₂ ⟨k.1, by omega⟩ ((csvrgStageRun D g₂ μ L G ε α T x₀ (m + 1) ω₂).1 (m + 2 - 1))
            else (csvrgStageRun D g₂ μ L G ε α T x₀ (m + 1) ω₂).2) := by
          split_ifs
          · congr 1
            exact Finset.sum_congr rfl fun k _ ↦ by rw [hg ⟨k.1, by omega⟩ (by dsimp; omega)]
          · rfl
        have hsample : ∀ s < T (m + 2),
            csvrgRoundSample ω₁ (m + 2) s = csvrgRoundSample ω₂ (m + 2) s := fun s hs ↦ by
          rw [csvrgRoundSample_of_lt ω₁ (by omega) hin hs,
            csvrgRoundSample_of_lt ω₂ (by omega) hin hs]
          exact congrArg Fin.val (congrFun (hω ⟨m + 1, by omega⟩ (by dsimp; omega)) _)
        rw [htg, fumOutput_congr hg hsample]
        congr 1
        split_ifs
        · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hg ⟨k.1, by omega⟩ k.2]
        · rw [hg ⟨m + 2 - 1, by omega⟩ (by dsimp; omega)]
      · rw [dite_eq_right hin, dite_eq_right hin]

/-- Prefix oracle locality of `csvrgOutput`: stage `i` queries `g j` only for `j.1 < i`. -/
theorem csvrgOutput_congr_oracle {n : ℕ} {D : Set H} {g₁ g₂ : Fin n → H → H}
    {μ L G ε α : ℝ} {T : ℕ → ℕ} {x₀ : H} {i : ℕ} (ω : CsvrgSampleSpace n T)
    (hg : ∀ j : Fin n, j.1 < i → g₁ j = g₂ j) :
    csvrgOutput D g₁ μ L G ε α T x₀ i ω = csvrgOutput D g₂ μ L G ε α T x₀ i ω := by
  rw [csvrgOutput_def, csvrgOutput_def, csvrgStageRun_congr hg (fun _ _ ↦ rfl)]

/-- Stage-prefix sample locality of `csvrgOutput`: `csvrgOutput ... j ω` depends on `ω m` only for
stages `m.1 + 1 ≤ j`. -/
theorem csvrgOutput_congr_sample {n : ℕ} {D : Set H} {g : Fin n → H → H}
    {μ L G ε α : ℝ} {T : ℕ → ℕ} {x₀ : H} {j : ℕ} {ω₁ ω₂ : CsvrgSampleSpace n T}
    (hω : ∀ m : Fin n, m.1 + 1 ≤ j → ω₁ m = ω₂ m) :
    csvrgOutput D g μ L G ε α T x₀ j ω₁ = csvrgOutput D g μ L G ε α T x₀ j ω₂ := by
  rw [csvrgOutput_def, csvrgOutput_def, csvrgStageRun_congr (fun _ _ ↦ rfl) hω]

/-- Stage-prefix sample locality of `csvrgTildeGradBefore`: stage `i` depends on `ω m` only for
strictly earlier stages `m.1 + 1 < i`. -/
theorem csvrgTildeGradBefore_congr_sample {n : ℕ} {D : Set H} {g : Fin n → H → H}
    {μ L G ε α : ℝ} {T : ℕ → ℕ} {x₀ : H} {i : ℕ} {ω₁ ω₂ : CsvrgSampleSpace n T}
    (hω : ∀ m : Fin n, m.1 + 1 < i → ω₁ m = ω₂ m) :
    csvrgTildeGradBefore D g μ L G ε α T x₀ i ω₁ =
      csvrgTildeGradBefore D g μ L G ε α T x₀ i ω₂ := by
  rw [csvrgTildeGradBefore_def, csvrgTildeGradBefore_def]
  split_ifs
  · rw [csvrgOutput_congr_sample fun m hm ↦ hω m (by omega)]
  · rw [csvrgTildeGrad_def, csvrgTildeGrad_def,
      csvrgStageRun_congr (fun _ _ ↦ rfl) fun m hm ↦ hω m (by omega)]
  · rfl

/-- Causal sample locality of `csvrgRoundIter`: `x_i^t(ω)` depends only on earlier stages
`m.1 + 1 < i` and earlier rounds `r.1 < t` within stage `m.1 + 1 = i`. -/
theorem csvrgRoundIter_congr_sample {n : ℕ} {D : Set H} {g : Fin n → H → H}
    {μ L G ε α : ℝ} {T : ℕ → ℕ} {x₀ : H} {i t : ℕ} {ω₁ ω₂ : CsvrgSampleSpace n T}
    (hstage : ∀ m : Fin n, m.1 + 1 < i → ω₁ m = ω₂ m)
    (hround : ∀ m : Fin n, m.1 + 1 = i → ∀ r : Fin (T (m.1 + 1)), r.1 < t → ω₁ m r = ω₂ m r) :
    csvrgRoundIter D g μ L G ε α T x₀ i t ω₁ =
      csvrgRoundIter D g μ L G ε α T x₀ i t ω₂ := by
  rcases lt_or_ge i 2 with hi2 | hi2
  · rw [csvrgRoundIter_def, csvrgRoundIter_def, show i - 1 = 0 by omega,
      csvrgOutput_zero, csvrgOutput_zero]
    have htg1 : csvrgTildeGradBefore D g μ L G ε α T x₀ i ω₁ = 0 := by
      rw [csvrgTildeGradBefore_def, dite_eq_right (by omega)]
    have htg2 : csvrgTildeGradBefore D g μ L G ε α T x₀ i ω₂ = 0 := by
      rw [csvrgTildeGradBefore_def, dite_eq_right (by omega)]
    have hp : csvrgFumPrev α i ≤ 1 := by
      rw [csvrgFumPrev_eq_csvrgPrevAtFum, csvrgPrevBefore_of_le_two α (by omega),
        csvrgPrevAtFum_def]; split_ifs <;> omega
    have hout_p : csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω₁ =
        csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω₂ := by
      rcases Nat.eq_zero_or_pos (csvrgFumPrev α i) with hp0 | hp1
      · rw [hp0, csvrgOutput_zero, csvrgOutput_zero]
      · rw [show csvrgFumPrev α i = 1 by omega, csvrgOutput_def, csvrgOutput_def]
        dsimp only [csvrgStageRun]
    rw [htg1, htg2, hout_p]; clear hstage hround
    induction t with
    | zero => rfl
    | succ _ ih =>
      rw [fumTraj_succ, fumTraj_succ, ih, fumEstimator_def, fumEstimator_def,
        dite_eq_right (by omega), dite_eq_right (by omega)]
  · have hp_lt : csvrgFumPrev α i < i := csvrgFumPrev_lt α hi2
    rw [csvrgRoundIter_def, csvrgRoundIter_def,
      csvrgOutput_congr_sample fun m hm ↦ hstage m (by omega),
      csvrgOutput_congr_sample fun m hm ↦ hstage m (by omega),
      csvrgTildeGradBefore_congr_sample hstage]
    refine fumTraj_congr_uSeq fun s hs ↦ ?_
    rw [csvrgRoundSample_def, csvrgRoundSample_def]
    split_ifs with h
    · exact congrArg Fin.val (hround ⟨i - 1, by omega⟩ (by dsimp; omega)
        ⟨s, by dsimp; rw [Nat.sub_add_cancel h.1]; exact h.2.2⟩ hs)
    · rfl

/-- `csvrgOutput ... j ω` is invariant under modifying `ω` at any stage `m` with `j < m.1 + 1`. -/
theorem csvrgOutput_update_of_lt {n : ℕ} (D : Set H) (g : Fin n → H → H)
    (μ L G ε α : ℝ) (T : ℕ → ℕ) (x₀ : H) {j : ℕ} (ω : CsvrgSampleSpace n T)
    (m : Fin n) (hm : j < m.1 + 1) (v : Fin (T (m.1 + 1)) → Fin (max 1 m.1)) :
    csvrgOutput D g μ L G ε α T x₀ j (Function.update ω m v) =
      csvrgOutput D g μ L G ε α T x₀ j ω :=
  csvrgOutput_congr_sample fun _ hm' ↦
    Function.update_of_ne (fun heq ↦ by subst heq; omega) v ω

/-- `csvrgTildeGradBefore ... i ω` is invariant under modifying `ω` at any stage `m` with
`i ≤ m.1 + 1`. -/
theorem csvrgTildeGradBefore_update_of_le {n : ℕ} (D : Set H) (g : Fin n → H → H)
    (μ L G ε α : ℝ) (T : ℕ → ℕ) (x₀ : H) {i : ℕ} (ω : CsvrgSampleSpace n T)
    (m : Fin n) (hm : i ≤ m.1 + 1) (v : Fin (T (m.1 + 1)) → Fin (max 1 m.1)) :
    csvrgTildeGradBefore D g μ L G ε α T x₀ i (Function.update ω m v) =
      csvrgTildeGradBefore D g μ L G ε α T x₀ i ω :=
  csvrgTildeGradBefore_congr_sample fun _ hm' ↦
    Function.update_of_ne (fun heq ↦ by subst heq; omega) v ω

/-- `csvrgRoundIter ... i t ω` is invariant under modifying `ω` at any later stage `m`
(`i < m.1 + 1`) or at any round `r` with `t ≤ r.1` in stage `m.1 + 1 = i`. -/
theorem csvrgRoundIter_update_of_le {n : ℕ} (D : Set H) (g : Fin n → H → H)
    (μ L G ε α : ℝ) (T : ℕ → ℕ) (x₀ : H) {i t : ℕ} (ω : CsvrgSampleSpace n T)
    (m : Fin n) (r : Fin (T (m.1 + 1))) (u : Fin (max 1 m.1))
    (hmr : i < m.1 + 1 ∨ (m.1 + 1 = i ∧ t ≤ r.1)) :
    csvrgRoundIter D g μ L G ε α T x₀ i t
        (Function.update ω m (Function.update (ω m) r u)) =
      csvrgRoundIter D g μ L G ε α T x₀ i t ω := by
  refine csvrgRoundIter_congr_sample (fun m' hm' ↦ ?_) (fun m' hm' r' hr' ↦ ?_)
  · refine Function.update_of_ne (fun heq ↦ ?_) _ ω
    subst heq; rcases hmr with hlt | ⟨heq', _⟩ <;> omega
  · by_cases heq : m' = m
    · subst heq; rw [Function.update_self]
      rcases hmr with hlt | ⟨_, hle⟩
      · omega
      · exact Function.update_of_ne (fun hreq : r' = r ↦ by subst hreq; omega) u (ω m')
    · rw [Function.update_of_ne heq]

/-- Conditional expectation reduction for `csvrgRoundEst` at stage `2 ≤ i ≤ n` and round `t < T i`:
integrating any `Φ (csvrgRoundEst ... i t ω) (csvrgRoundIter ... i t ω)
(csvrgOutput ... (csvrgFumPrev α i) ω)` replaces the random draw at `(i, t)` by its uniform average
over `Fin (i - 1)`. -/
theorem integral_csvrgRoundEst_condAvg_smul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {n : ℕ} (D : Set H) (g : Fin n → H → H) (μ L G ε α : ℝ) (T : ℕ → ℕ) (x₀ : H)
    {i t : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (ht : t < T i) (Φ : H → H → H → F) :
    ∫ ω, Φ (csvrgRoundEst D g μ L G ε α T x₀ i t ω)
        (csvrgRoundIter D g μ L G ε α T x₀ i t ω)
        (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω) ∂(csvrgMeasure n T) =
      ∫ ω, (((i : ℝ) - 1)⁻¹ • ∑ u : Fin (i - 1),
        Φ (fumEstimator g i (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω)
            (csvrgTildeGradBefore D g μ L G ε α T x₀ i ω)
            (csvrgRoundIter D g μ L G ε α T x₀ i t ω) u.1)
          (csvrgRoundIter D g μ L G ε α T x₀ i t ω)
          (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω)) ∂(csvrgMeasure n T) := by
  have hi1 : 1 ≤ i := by omega
  let m₀ : Fin n := ⟨i - 1, by omega⟩
  let r₀ : Fin (T (m₀.1 + 1)) := ⟨t, by dsimp [m₀]; rw [Nat.sub_add_cancel hi1]; exact ht⟩
  let ψ : CsvrgSampleSpace n T → H × H × H := fun ω ↦
    (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω,
      csvrgTildeGradBefore D g μ L G ε α T x₀ i ω, csvrgRoundIter D g μ L G ε α T x₀ i t ω)
  have hψ : ∀ ω v, ψ (Function.update ω m₀ (Function.update (ω m₀) r₀ v)) = ψ ω := fun ω v ↦ by
    have hp_lt : csvrgFumPrev α i < m₀.1 + 1 := by have := csvrgFumPrev_lt α hi; dsimp [m₀]; omega
    ext1
    · exact csvrgOutput_update_of_lt D g μ L G ε α T x₀ ω m₀ hp_lt _
    · ext1
      · exact csvrgTildeGradBefore_update_of_le D g μ L G ε α T x₀ ω m₀ (by dsimp [m₀]; omega) _
      · exact csvrgRoundIter_update_of_le D g μ L G ε α T x₀ ω m₀ r₀ v
          (Or.inr ⟨by dsimp [m₀]; omega, le_rfl⟩)
  have hrew : ∀ ω : CsvrgSampleSpace n T,
      Φ (csvrgRoundEst D g μ L G ε α T x₀ i t ω) (csvrgRoundIter D g μ L G ε α T x₀ i t ω)
          (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω) =
        Φ (fumEstimator g i (ψ ω).1 (ψ ω).2.1 (ψ ω).2.2 (ω m₀ r₀).1) (ψ ω).2.2 (ψ ω).1 := fun ω ↦ by
    rw [csvrgRoundEst_def, csvrgRoundSample_of_lt ω hi1 hin ht]
  simp_rw [hrew]
  rw [integral_csvrgMeasure_indep_coord_smul m₀ r₀ ψ hψ
    (fun p v ↦ Φ (fumEstimator g i p.1 p.2.1 p.2.2 v.1) p.2.2 p.1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hmax : max 1 m₀.1 = i - 1 := by dsimp [m₀]; omega
  have hmaxR : max (1 : ℝ) (m₀.1 : ℝ) = (i : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_max, hmax, Nat.cast_sub hi1, Nat.cast_one]
  rw [hmaxR, Fintype.sum_equiv (finCongr hmax)
    (fun v ↦ Φ (fumEstimator g i (ψ ω).1 (ψ ω).2.1 (ψ ω).2.2 v.1) (ψ ω).2.2 (ψ ω).1)
    (fun w ↦ Φ (fumEstimator g i (ψ ω).1 (ψ ω).2.1 (ψ ω).2.2 w.1) (ψ ω).2.2 (ψ ω).1)
    (fun _ ↦ rfl)]

private lemma csvrgStageRun_fst_eq_of_eq_zero {g : Fin 0 → H → H} {D : Set H}
    {μ L G ε α : ℝ} {T : ℕ → ℕ} {x₀ : H} (ω : CsvrgSampleSpace 0 T) (k j : ℕ) :
    (csvrgStageRun D g μ L G ε α T x₀ k ω).1 j = x₀ := by
  induction k with
  | zero => rfl
  | succ r ihr =>
    cases r with
    | zero => dsimp [csvrgStageRun]
    | succ _ => dsimp only [csvrgStageRun]; rw [dite_eq_right (by omega)]; exact ihr

private lemma csvrgStageRun_fst_mem_of_fum_mem {n : ℕ} {D : Set H} {g : Fin n → H → H}
    {μ L G ε α : ℝ} {T : ℕ → ℕ} {x₀ : H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hx₀ : x₀ ∈ D) (hfum : ∀ i T_i xInit xPrev tg uSeq, xInit ∈ D →
      fumOutput D g μ L i T_i xInit xPrev tg uSeq ∈ D)
    (ω : CsvrgSampleSpace n T) (k j : ℕ) :
    (csvrgStageRun D g μ L G ε α T x₀ k ω).1 j ∈ D := by
  induction k generalizing j with
  | zero => exact hx₀
  | succ r ihr =>
    cases r with
    | zero =>
      dsimp only [csvrgStageRun]
      by_cases h1 : 0 < n
      · rw [dite_eq_left h1]; dsimp only
        by_cases hj : j = 1
        · subst hj; rw [Function.update_self]
          set step := fun x ↦ metricProj D (x - (1 / L) • g ⟨0, h1⟩ x)
          suffices ∀ s, step^[s] x₀ ∈ D from this (stageOneGdSteps μ L G ε)
          intro s; induction s with
          | zero => exact hx₀
          | succ _ _ =>
            rw [Function.iterate_succ_apply']; exact metricProj_mem ⟨x₀, hx₀⟩ hD_closed hD_conv _
        · rw [Function.update_of_ne hj]; exact hx₀
      · rw [dite_eq_right h1]; exact hx₀
    | succ q =>
      dsimp only [csvrgStageRun]
      by_cases hq : q + 2 ≤ n
      · rw [dite_eq_left hq]; dsimp only
        by_cases hj : j = q + 2
        · subst hj; rw [Function.update_self]; exact hfum _ _ _ _ _ _ (ihr (q + 1))
        · rw [Function.update_of_ne hj]; exact ihr j
      · rw [dite_eq_right hq]; exact ihr j

/-- Feasibility of all `csvrgOutput` iterates on a closed convex set `D` from `x₀ ∈ D` when
`0 < μ` and `μ ≤ L`. -/
theorem csvrgOutput_mem_of_le {n : ℕ} {D : Set H} {g : Fin n → H → H} {μ L G ε α : ℝ}
    {T : ℕ → ℕ} {x₀ : H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hx₀ : x₀ ∈ D)
    (hμ : 0 < μ) (hμL : μ ≤ L) (i : ℕ) (ω : CsvrgSampleSpace n T) :
    csvrgOutput D g μ L G ε α T x₀ i ω ∈ D :=
  csvrgStageRun_fst_mem_of_fum_mem hD_closed hD_conv hx₀
    (fun _ _ _ _ _ _ hx ↦ fumOutput_mem_of_le hD_closed hD_conv hx hμ hμL) ω i i

/-- Unconditional feasibility of all `csvrgOutput` iterates on a compact set `D` from `x₀ ∈ D`
under component regularity `∀ j, IsContinualComponent D μ L G (f j)`. -/
theorem csvrgOutput_mem {n : ℕ} {D : Set H} {μ L G ε α : ℝ} {f : Fin n → H → ℝ}
    {T : ℕ → ℕ} {x₀ : H} (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) (hx₀ : x₀ ∈ D)
    (i : ℕ) (ω : CsvrgSampleSpace n T) :
    csvrgOutput D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i ω ∈ D := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [csvrgOutput_def, csvrgStageRun_fst_eq_of_eq_zero]; exact hx₀
  · have hD_closed : IsClosed D := hD_comp.isClosed
    have hD_conv : Convex ℝ D := (hf ⟨0, hn⟩).convex_domain
    by_cases hnt : D.Nontrivial
    · exact csvrgOutput_mem_of_le hD_closed hD_conv hx₀ (hf ⟨0, hn⟩).mu_pos
        ((hf ⟨0, hn⟩).le_smooth_of_nontrivial hnt) i ω
    · have hsub : ∀ y ∈ D, y = x₀ := fun y hy ↦ by by_contra hne; exact hnt ⟨y, hy, x₀, hx₀, hne⟩
      exact csvrgStageRun_fst_mem_of_fum_mem hD_closed hD_conv hx₀
        (fun _ _ _ _ _ _ hx ↦ fumOutput_mem_of_subsingleton_domain hD_closed hD_conv hx
          fun y hy ↦ (hsub y hy).trans (hsub _ hx).symm) ω i i

/-- Feasibility of all inner-loop iterates `csvrgRoundIter` on a closed convex set `D` from
`x₀ ∈ D` when `0 < μ` and `μ ≤ L`. -/
theorem csvrgRoundIter_mem_of_le {n : ℕ} {D : Set H} {g : Fin n → H → H} {μ L G ε α : ℝ}
    {T : ℕ → ℕ} {x₀ : H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hx₀ : x₀ ∈ D)
    (hμ : 0 < μ) (hμL : μ ≤ L) (i t : ℕ) (ω : CsvrgSampleSpace n T) :
    csvrgRoundIter D g μ L G ε α T x₀ i t ω ∈ D :=
  fumTraj_mem (csvrgOutput_mem_of_le hD_closed hD_conv hx₀ hμ hμL (i - 1) ω) hD_closed hD_conv t

/-- Unconditional feasibility of all inner-loop iterates `csvrgRoundIter` on a compact set `D`
from `x₀ ∈ D` under component regularity `∀ j, IsContinualComponent D μ L G (f j)`. -/
theorem csvrgRoundIter_mem {n : ℕ} {D : Set H} {μ L G ε α : ℝ} {f : Fin n → H → ℝ}
    {T : ℕ → ℕ} {x₀ : H} (hD_comp : IsCompact D)
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j)) (hx₀ : x₀ ∈ D)
    (i t : ℕ) (ω : CsvrgSampleSpace n T) :
    csvrgRoundIter D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω ∈ D := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [csvrgRoundIter_def, csvrgOutput_def, csvrgStageRun_fst_eq_of_eq_zero]
    induction t with
    | zero => exact hx₀
    | succ _ ih =>
      rw [fumTraj_succ, fumEstimator_def, dite_eq_right (by omega), smul_zero, sub_zero,
        metricProj_eq_self ih]; exact ih
  · exact fumTraj_mem (csvrgOutput_mem hD_comp hf hx₀ (i - 1) ω)
      hD_comp.isClosed (hf ⟨0, hn⟩).convex_domain t

end CsvrgAlgorithm

/-! ### Snapshot control-variate invariant, unbiasedness, and variance bounds -/

section NormBound
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sub_sq_le_two_mul_add (a b : H) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_sub_sq_real a b
  linarith [sq_nonneg ‖a + b‖]

end NormBound

section EstimatorAnalysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma prefixGrad_eq_inv_smul_sum_fin {n : ℕ} (f : Fin n → H → ℝ) {m : ℕ}
    (hmn : m ≤ n) (x : H) :
    prefixGrad f m x = (m : ℝ)⁻¹ • ∑ k : Fin m, gradient (f ⟨k.1, by omega⟩) x := by
  rw [prefixGrad_def]
  congr 1; symm
  exact Finset.sum_bij (fun (k : Fin m) _ ↦ (⟨k.1, by omega⟩ : Fin n))
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
    (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
    (fun _ _ ↦ rfl)

private lemma prefixGrad_eq_sub_one_add {n : ℕ} (f : Fin n → H → ℝ) {i : ℕ}
    (hi : 2 ≤ i) (hin : i ≤ n) (x : H) :
    prefixGrad f i x =
      (1 - 1 / (i : ℝ)) • prefixGrad f (i - 1) x +
        (1 / (i : ℝ)) • gradient (f ⟨i - 1, by omega⟩) x := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  have hsucc := prefixGrad_succ f (by omega : 1 ≤ m + 1) hin x
  have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 2)
  have hc1 : ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) = 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
    have : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; push_cast; field_simp [hpos.ne']; ring
  have hc2 : (((m + 1 : ℕ) : ℝ) + 1)⁻¹ = 1 / ((m + 2 : ℕ) : ℝ) := by
    have : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [this, one_div]
  have hres : prefixGrad f (m + 1 + 1) x =
      (1 - 1 / ((m + 2 : ℕ) : ℝ)) • prefixGrad f (m + 1) x +
        (1 / ((m + 2 : ℕ) : ℝ)) • gradient (f ⟨m + 1, hin⟩) x := by
    simpa only [hc1, hc2] using hsucc
  exact hres

/-- Snapshot control-variate invariant: at every stage `2 ≤ i ≤ n`, the vector
`csvrgTildeGradBefore` entering `FUM` equals the exact stage-`(i - 1)` prefix gradient
`prefixGrad f (i - 1)` evaluated at the active snapshot iterate
`csvrgOutput ... (csvrgFumPrev α i) ω`. -/
theorem csvrgTildeGradBefore_eq_prefixGrad {n : ℕ} (D : Set H) (f : Fin n → H → ℝ)
    (μ L G ε α : ℝ) (T : ℕ → ℕ) (x₀ : H) {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (ω : CsvrgSampleSpace n T) :
    csvrgTildeGradBefore D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i ω =
      prefixGrad f (i - 1)
        (csvrgOutput D (fun j ↦ gradient (f j)) μ L G ε α T x₀ (csvrgFumPrev α i) ω) := by
  set g : Fin n → H → H := fun j ↦ gradient (f j)
  induction i, hi using Nat.le_induction with
  | base =>
    have hn : 0 < n := by omega
    rw [csvrgTildeGradBefore_of_two_le D g μ L G ε α T x₀ (by omega) hin ω]
    cases htrig : csvrgTrigger α (csvrgPrevBefore α 2) 2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [csvrgFumPrev_of_trigger_false htrig, csvrgPrevBefore_two, csvrgTildeGrad_one hn,
        prefixGrad_one f hn]
    · simp only [↓reduceIte]
      rw [csvrgFumPrev_of_trigger_true htrig]; norm_num
      rw [Fin.sum_univ_one, prefixGrad_one f hn]
  | succ m hm ih =>
    have hm_in : m ≤ n := by omega
    have ih_m := ih hm_in
    have hi3 : 3 ≤ m + 1 := by omega
    rw [csvrgTildeGradBefore_of_two_le D g μ L G ε α T x₀ (by omega) hin ω]
    rcases csvrgFumPrev_trichotomy α hi3 with
      ⟨hcur, hfum⟩ | ⟨hcur, hprev, _, hfum⟩ | ⟨hcur, hprev, _, hfum⟩
    · simp only [Nat.add_sub_cancel] at hfum
      rw [hcur]; simp only [↓reduceIte]
      have hfin : (((m + 1 : ℕ) : ℝ) - 1)⁻¹ •
            ∑ k : Fin m, g ⟨k.1, by omega⟩ (csvrgOutput D g μ L G ε α T x₀ m ω) =
          prefixGrad f m (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α (m + 1)) ω) := by
        rw [hfum, prefixGrad_eq_inv_smul_sum_fin f hm_in]
        congr 1; rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      exact hfin
    · simp only [Nat.add_sub_cancel] at hprev hfum
      rw [hcur]; simp only [Bool.false_eq_true, ↓reduceIte]
      change csvrgTildeGrad D g μ L G ε α T x₀ m ω =
        prefixGrad f m (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α (m + 1)) ω)
      rw [hfum, csvrgTildeGrad_of_two_le D g μ L G ε α T x₀ hm hm_in ω, hprev]
      simp only [↓reduceIte]; rw [prefixGrad_eq_inv_smul_sum_fin f hm_in]
    · simp only [Nat.add_sub_cancel] at hprev hfum
      rw [hcur]; simp only [Bool.false_eq_true, ↓reduceIte]
      change csvrgTildeGrad D g μ L G ε α T x₀ m ω =
        prefixGrad f m (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α (m + 1)) ω)
      rw [hfum, csvrgTildeGrad_of_two_le D g μ L G ε α T x₀ hm hm_in ω, hprev]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih_m, ← prefixGrad_eq_sub_one_add f hm hm_in]

/-- Conditional unbiasedness of `fumEstimator`: when `2 ≤ i ≤ n` and
`tildeGradPrev = prefixGrad f (i - 1) xPrev`, the uniform average of `fumEstimator` over
`u : Fin (i - 1)` equals `prefixGrad f i x`. -/
theorem fumEstimator_avg_eq_prefixGrad {n : ℕ} (f : Fin n → H → ℝ) {i : ℕ}
    (hi : 2 ≤ i) (hin : i ≤ n) (xPrev tildeGradPrev x : H)
    (htg : tildeGradPrev = prefixGrad f (i - 1) xPrev) :
    ((i : ℝ) - 1)⁻¹ •
        ∑ u : Fin (i - 1),
          fumEstimator (fun j ↦ gradient (f j)) i xPrev tildeGradPrev x u.1 =
      prefixGrad f i x := by
  subst htg
  have hi1_pos : (0 : ℝ) < (i : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  have hsum : ∑ u : Fin (i - 1),
        fumEstimator (fun j ↦ gradient (f j)) i xPrev (prefixGrad f (i - 1) xPrev) x u.1 =
      ∑ u : Fin (i - 1),
        ((1 - 1 / (i : ℝ)) •
            (gradient (f ⟨u.1, by omega⟩) x - gradient (f ⟨u.1, by omega⟩) xPrev +
              prefixGrad f (i - 1) xPrev) +
          (1 / (i : ℝ)) • gradient (f ⟨i - 1, by omega⟩) x) :=
    Finset.sum_congr rfl fun u _ ↦ fumEstimator_of_lt _ hi hin _ _ _ u.2
  rw [hsum, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_add, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, hcast]
  have hpx : ((i : ℝ) - 1)⁻¹ • ∑ u : Fin (i - 1), gradient (f ⟨u.1, by omega⟩) x =
      prefixGrad f (i - 1) x := by
    rw [prefixGrad_eq_inv_smul_sum_fin f (by omega) x, hcast]
  have hpPrev : ((i : ℝ) - 1)⁻¹ • ∑ u : Fin (i - 1), gradient (f ⟨u.1, by omega⟩) xPrev =
      prefixGrad f (i - 1) xPrev := by
    rw [prefixGrad_eq_inv_smul_sum_fin f (by omega) xPrev, hcast]
  rw [mul_comm (((i : ℝ) - 1)⁻¹) (1 - 1 / (i : ℝ)), ← smul_smul, smul_add, smul_sub,
    hpx, hpPrev, smul_smul (((i : ℝ) - 1)⁻¹) ((i : ℝ) - 1),
    smul_smul (((i : ℝ) - 1)⁻¹) ((i : ℝ) - 1),
    inv_mul_cancel₀ hi1_pos.ne', one_smul, one_smul, sub_add_cancel,
    ← prefixGrad_eq_sub_one_add f hi hin x]

/-- Unbiasedness of `csvrgRoundEst` in expectation over `csvrgMeasure n T` (`2 ≤ i ≤ n`,
`t < T i`): `∫ ω, csvrgRoundEst ... i t ω = ∫ ω, prefixGrad f i (csvrgRoundIter ... i t ω)`. -/
theorem integral_csvrgRoundEst_eq_prefixGrad {n : ℕ} (D : Set H) (f : Fin n → H → ℝ)
    (μ L G ε α : ℝ) (T : ℕ → ℕ) (x₀ : H) {i t : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (ht : t < T i) :
    ∫ ω, csvrgRoundEst D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω ∂(csvrgMeasure n T) =
      ∫ ω, prefixGrad f i
        (csvrgRoundIter D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω) ∂(csvrgMeasure n T) := by
  rw [integral_csvrgRoundEst_condAvg_smul D (fun j ↦ gradient (f j)) μ L G ε α T x₀ hi hin ht
    (fun est _ _ ↦ est)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact fumEstimator_avg_eq_prefixGrad f hi hin _ _ _
    (csvrgTildeGradBefore_eq_prefixGrad D f μ L G ε α T x₀ hi hin ω)

/-- Inner-product orthogonality of the estimator noise `gradient (prefixObj f i) x_i^t - ∇_i^t`
against `x_i^t - u` for any fixed point `u : H` (`2 ≤ i ≤ n`, `t < T i`) when all components `f j`
are differentiable. -/
theorem integral_inner_prefixGrad_sub_csvrgRoundEst_eq_zero {n : ℕ} {D : Set H}
    {f : Fin n → H → ℝ} (hf : ∀ j : Fin n, Differentiable ℝ (f j))
    {μ L G ε α : ℝ} {T : ℕ → ℕ} {x₀ : H} {i t : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (ht : t < T i)
    (u : H) :
    ∫ ω, ⟪gradient (prefixObj f i)
          (csvrgRoundIter D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω) -
        csvrgRoundEst D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω,
      csvrgRoundIter D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω - u⟫_ℝ
      ∂(csvrgMeasure n T) = 0 := by
  set g : Fin n → H → H := fun j ↦ gradient (f j)
  have hrew : ∀ ω : CsvrgSampleSpace n T,
      ⟪gradient (prefixObj f i) (csvrgRoundIter D g μ L G ε α T x₀ i t ω) -
        csvrgRoundEst D g μ L G ε α T x₀ i t ω, csvrgRoundIter D g μ L G ε α T x₀ i t ω - u⟫_ℝ =
      ⟪prefixGrad f i (csvrgRoundIter D g μ L G ε α T x₀ i t ω) -
        csvrgRoundEst D g μ L G ε α T x₀ i t ω,
        csvrgRoundIter D g μ L G ε α T x₀ i t ω - u⟫_ℝ := fun ω ↦ by rw [gradient_prefixObj hf i]
  simp_rw [hrew]
  rw [integral_csvrgRoundEst_condAvg_smul D g μ L G ε α T x₀ hi hin ht
    (fun est xt _ ↦ ⟪prefixGrad f i xt - est, xt - u⟫_ℝ)]
  have hi1_pos : (0 : ℝ) < (i : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  have hzero : ∀ ω : CsvrgSampleSpace n T,
      ((i : ℝ) - 1)⁻¹ • ∑ v : Fin (i - 1),
        ⟪prefixGrad f i (csvrgRoundIter D g μ L G ε α T x₀ i t ω) -
          fumEstimator g i (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω)
            (csvrgTildeGradBefore D g μ L G ε α T x₀ i ω)
            (csvrgRoundIter D g μ L G ε α T x₀ i t ω) v.1,
        csvrgRoundIter D g μ L G ε α T x₀ i t ω - u⟫_ℝ = 0 := fun ω ↦ by
    rw [smul_eq_mul, ← sum_inner, ← real_inner_smul_left, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one, inv_mul_cancel₀ hi1_pos.ne',
      one_smul, fumEstimator_avg_eq_prefixGrad f hi hin _ _ _
        (csvrgTildeGradBefore_eq_prefixGrad D f μ L G ε α T x₀ hi hin ω),
      sub_self, inner_zero_left]
  simp_rw [hzero]; exact integral_zero _ _

private lemma norm_fumEstimator_sub_prefixGrad_sq_le {n : ℕ} {D : Set H} {μ L G : ℝ}
    {f : Fin n → H → ℝ} (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) {xPrev x : H} (hxPrev : xPrev ∈ D) (hx : x ∈ D)
    (xStar : H) (u : ℕ) :
    ‖fumEstimator (fun j ↦ gradient (f j)) i xPrev (prefixGrad f (i - 1) xPrev) x u -
        prefixGrad f i x‖ ^ 2 ≤
      8 * L ^ 2 * ‖x - xStar‖ ^ 2 + 8 * L ^ 2 * ‖xStar - xPrev‖ ^ 2 := by
  let k : Fin n := ⟨u % (i - 1), by have := Nat.mod_lt u (by omega : 0 < i - 1); omega⟩
  have hdiff : fumEstimator (fun j ↦ gradient (f j)) i xPrev (prefixGrad f (i - 1) xPrev) x u -
      prefixGrad f i x =
      (1 - 1 / (i : ℝ)) • ((gradient (f k) x - gradient (f k) xPrev) -
        (prefixGrad f (i - 1) x - prefixGrad f (i - 1) xPrev)) := by
    rw [fumEstimator_def, dite_eq_left ⟨hi, hin⟩, prefixGrad_eq_sub_one_add f hi hin x]
    dsimp only [k]; module
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
  have h1i_nn : 0 ≤ 1 - 1 / (i : ℝ) := by
    have : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
    linarith [div_le_one_of_le₀ this hi_pos.le]
  have h1i_le : (1 - 1 / (i : ℝ)) ^ 2 ≤ 1 := by
    have hle1 : 1 - 1 / (i : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (i : ℝ) := by positivity
      linarith
    nlinarith
  have hlip_k : ‖gradient (f k) x - gradient (f k) xPrev‖ ^ 2 ≤ L ^ 2 * ‖x - xPrev‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((hf k).norm_gradient_sub_le hx hxPrev) 2).trans_eq
      (mul_pow L _ 2)
  have hpref := IsContinualComponent.prefixObj hf (by omega : 1 ≤ i - 1) (by omega : i - 1 ≤ n)
  have hdiff_all : ∀ j : Fin n, Differentiable ℝ (f j) := fun j ↦ (hf j).differentiable
  have hlip_pref : ‖prefixGrad f (i - 1) x - prefixGrad f (i - 1) xPrev‖ ^ 2 ≤
      L ^ 2 * ‖x - xPrev‖ ^ 2 := by
    rw [← gradient_prefixObj hdiff_all (i - 1) x, ← gradient_prefixObj hdiff_all (i - 1) xPrev]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hpref.norm_gradient_sub_le hx hxPrev) 2).trans_eq
      (mul_pow L _ 2)
  have htri : ‖x - xPrev‖ ^ 2 ≤ 2 * ‖x - xStar‖ ^ 2 + 2 * ‖xStar - xPrev‖ ^ 2 := by
    have h := norm_sub_sq_le_two_mul_add (x - xStar) (xPrev - xStar)
    rwa [sub_sub_sub_cancel_right, norm_sub_rev xPrev xStar] at h
  rw [hdiff, norm_smul, Real.norm_of_nonneg h1i_nn, mul_pow]
  have hinner_le :
      ‖(gradient (f k) x - gradient (f k) xPrev) -
          (prefixGrad f (i - 1) x - prefixGrad f (i - 1) xPrev)‖ ^ 2 ≤
        4 * L ^ 2 * ‖x - xPrev‖ ^ 2 := by
    linarith [norm_sub_sq_le_two_mul_add (gradient (f k) x - gradient (f k) xPrev)
      (prefixGrad f (i - 1) x - prefixGrad f (i - 1) xPrev)]
  calc (1 - 1 / (i : ℝ)) ^ 2 *
          ‖(gradient (f k) x - gradient (f k) xPrev) -
            (prefixGrad f (i - 1) x - prefixGrad f (i - 1) xPrev)‖ ^ 2
      ≤ 1 * (4 * L ^ 2 * ‖x - xPrev‖ ^ 2) :=
        mul_le_mul h1i_le hinner_le (sq_nonneg _) zero_le_one
    _ ≤ 4 * L ^ 2 * (2 * ‖x - xStar‖ ^ 2 + 2 * ‖xStar - xPrev‖ ^ 2) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left htri (by positivity)
    _ = 8 * L ^ 2 * ‖x - xStar‖ ^ 2 + 8 * L ^ 2 * ‖xStar - xPrev‖ ^ 2 := by ring

/-- Conditional second-moment variance bound for `fumEstimator` (`2 ≤ i ≤ n`): for `x, xPrev ∈ D`,
`tildeGradPrev = prefixGrad f (i - 1) xPrev`, and any reference point `xStar : H`,
`(i - 1)⁻¹ * ∑_{u < i - 1} ‖fumEstimator ... u - prefixGrad f i x‖ ^ 2 ≤
8 * L ^ 2 * ‖x - xStar‖ ^ 2 + 8 * L ^ 2 * ‖xStar - xPrev‖ ^ 2`. -/
theorem fumEstimator_variance_le {n : ℕ} {D : Set H} {μ L G : ℝ} {f : Fin n → H → ℝ}
    (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) {xPrev tildeGradPrev x : H}
    (hxPrev : xPrev ∈ D) (hx : x ∈ D) (htg : tildeGradPrev = prefixGrad f (i - 1) xPrev)
    (xStar : H) :
    ((i : ℝ) - 1)⁻¹ *
        ∑ u : Fin (i - 1),
          ‖fumEstimator (fun j ↦ gradient (f j)) i xPrev tildeGradPrev x u.1 -
            prefixGrad f i x‖ ^ 2 ≤
      8 * L ^ 2 * ‖x - xStar‖ ^ 2 + 8 * L ^ 2 * ‖xStar - xPrev‖ ^ 2 := by
  subst htg
  have hi1_pos : (0 : ℝ) < (i : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  have hsum : ∑ u : Fin (i - 1),
        ‖fumEstimator (fun j ↦ gradient (f j)) i xPrev (prefixGrad f (i - 1) xPrev) x u.1 -
          prefixGrad f i x‖ ^ 2 ≤
      ((i : ℝ) - 1) * (8 * L ^ 2 * ‖x - xStar‖ ^ 2 + 8 * L ^ 2 * ‖xStar - xPrev‖ ^ 2) := by
    refine (Finset.sum_le_sum fun u _ ↦
      norm_fumEstimator_sub_prefixGrad_sq_le hf hi hin hxPrev hx xStar u.1).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hi1_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hi1_pos.ne' _)

/-- Variance decomposition for `csvrgRoundEst` at stage `2 ≤ i ≤ n` and round `t < T i`:
`∫ ω, ‖∇_i^t - ∇ g_i(x_i^t)‖ ^ 2 ≤ 8 * L ^ 2 * ∫ ω, ‖x_i^t - x_i^⋆‖ ^ 2 +
8 * L ^ 2 * ∫ ω, ‖x_i^⋆ - xHat_{prev}‖ ^ 2`. -/
theorem integral_csvrgRoundEst_variance_le {n : ℕ} {D : Set H} {μ L G ε α : ℝ}
    {f : Fin n → H → ℝ} {T : ℕ → ℕ} {x₀ : H}
    (hD_comp : IsCompact D) (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    (hx₀ : x₀ ∈ D) {i t : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (ht : t < T i) :
    ∫ ω, ‖csvrgRoundEst D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω -
          gradient (prefixObj f i)
            (csvrgRoundIter D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω)‖ ^ 2
        ∂(csvrgMeasure n T) ≤
      8 * L ^ 2 *
          (∫ ω, ‖csvrgRoundIter D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω -
              prefixMinimizer D f i‖ ^ 2 ∂(csvrgMeasure n T)) +
        8 * L ^ 2 *
          (∫ ω, ‖prefixMinimizer D f i -
              csvrgOutput D (fun j ↦ gradient (f j)) μ L G ε α T x₀ (csvrgFumPrev α i) ω‖ ^ 2
            ∂(csvrgMeasure n T)) := by
  set g : Fin n → H → H := fun j ↦ gradient (f j)
  have hdiff_all : ∀ j : Fin n, Differentiable ℝ (f j) := fun j ↦ (hf j).differentiable
  have hrew : ∀ ω : CsvrgSampleSpace n T,
      ‖csvrgRoundEst D g μ L G ε α T x₀ i t ω -
          gradient (prefixObj f i) (csvrgRoundIter D g μ L G ε α T x₀ i t ω)‖ ^ 2 =
      ‖csvrgRoundEst D g μ L G ε α T x₀ i t ω -
          prefixGrad f i (csvrgRoundIter D g μ L G ε α T x₀ i t ω)‖ ^ 2 := fun ω ↦ by
    rw [gradient_prefixObj hdiff_all i]
  simp_rw [hrew]
  rw [integral_csvrgRoundEst_condAvg_smul D g μ L G ε α T x₀ hi hin ht
    (fun est xt _ ↦ ‖est - prefixGrad f i xt‖ ^ 2)]
  have hpt : ∀ ω : CsvrgSampleSpace n T,
      ((i : ℝ) - 1)⁻¹ • ∑ v : Fin (i - 1),
          ‖fumEstimator g i (csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω)
              (csvrgTildeGradBefore D g μ L G ε α T x₀ i ω)
              (csvrgRoundIter D g μ L G ε α T x₀ i t ω) v.1 -
            prefixGrad f i (csvrgRoundIter D g μ L G ε α T x₀ i t ω)‖ ^ 2 ≤
      8 * L ^ 2 * ‖csvrgRoundIter D g μ L G ε α T x₀ i t ω - prefixMinimizer D f i‖ ^ 2 +
        8 * L ^ 2 *
          ‖prefixMinimizer D f i - csvrgOutput D g μ L G ε α T x₀ (csvrgFumPrev α i) ω‖ ^ 2 :=
    fun ω ↦ by
      rw [smul_eq_mul]
      exact fumEstimator_variance_le hf hi hin
        (csvrgOutput_mem hD_comp hf hx₀ (csvrgFumPrev α i) ω)
        (csvrgRoundIter_mem hD_comp hf hx₀ i t ω)
        (csvrgTildeGradBefore_eq_prefixGrad D f μ L G ε α T x₀ hi hin ω) (prefixMinimizer D f i)
  refine (integral_mono .of_finite .of_finite hpt).trans_eq ?_
  rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul]

/-- Sharp all-stage variance bound for `csvrgRoundEst` (`2 ≤ i ≤ n`, `t < T i`):
`∫ ω, ‖∇_i^t - ∇ g_i(x_i^t)‖ ^ 2 ≤ 8 * L ^ 2 * ∫ ω, ‖x_i^t - x_i^⋆‖ ^ 2 +
64 * (L ^ 2 * G ^ 2 / μ ^ 2) * max (α ^ 2) (1 / (2 * i - 1) ^ 2) +
16 * L ^ 2 * ∫ ω, ‖x_{prev}^⋆ - xHat_{prev}‖ ^ 2`. -/
theorem integral_csvrgRoundEst_bounded_variance_repaired {n : ℕ} {D : Set H} {μ L G ε α : ℝ}
    {f : Fin n → H → ℝ} {T : ℕ → ℕ} {x₀ : H}
    (hD_comp : IsCompact D) (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    (hx₀ : x₀ ∈ D) {i t : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (ht : t < T i) :
    ∫ ω, ‖csvrgRoundEst D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω -
          gradient (prefixObj f i)
            (csvrgRoundIter D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω)‖ ^ 2
        ∂(csvrgMeasure n T) ≤
      8 * L ^ 2 *
          (∫ ω, ‖csvrgRoundIter D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω -
              prefixMinimizer D f i‖ ^ 2 ∂(csvrgMeasure n T)) +
        64 * (L ^ 2 * G ^ 2 / μ ^ 2) * max (α ^ 2) (1 / (2 * (i : ℝ) - 1) ^ 2) +
        16 * L ^ 2 *
          (∫ ω, ‖prefixMinimizer D f (csvrgFumPrev α i) -
              csvrgOutput D (fun j ↦ gradient (f j)) μ L G ε α T x₀ (csvrgFumPrev α i) ω‖ ^ 2
            ∂(csvrgMeasure n T)) := by
  have hvar := integral_csvrgRoundEst_variance_le (ε := ε) (α := α) (T := T)
    hD_comp hf hx₀ hi hin ht
  set g : Fin n → H → H := fun j ↦ gradient (f j)
  set p := csvrgFumPrev α i
  have hp1 : 1 ≤ p := one_le_csvrgFumPrev α hi
  have hp_lt : p < i := csvrgFumPrev_lt α hi
  have hlag := csvrgFumPrev_lag_ratio_sq_le_max α hi
  have hpt : ∀ ω : CsvrgSampleSpace n T,
      ‖prefixMinimizer D f i - csvrgOutput D g μ L G ε α T x₀ p ω‖ ^ 2 ≤
        8 * G ^ 2 / μ ^ 2 * max (α ^ 2) (1 / (2 * (i : ℝ) - 1) ^ 2) +
          2 * ‖prefixMinimizer D f p - csvrgOutput D g μ L G ε α T x₀ p ω‖ ^ 2 := fun ω ↦ by
    have hdr := norm_sub_prefixMinimizer_sq_le ⟨x₀, hx₀⟩ hD_comp hf hp1 hp_lt hin
      (csvrgOutput D g μ L G ε α T x₀ p ω)
    rw [norm_sub_rev, norm_sub_rev (csvrgOutput D g μ L G ε α T x₀ p ω)] at hdr
    have hrew : 8 / μ ^ 2 * (G * ((i : ℝ) - (p : ℝ)) / ((i : ℝ) + (p : ℝ))) ^ 2 =
        8 * G ^ 2 / μ ^ 2 * (((i : ℝ) - (p : ℝ)) / ((i : ℝ) + (p : ℝ))) ^ 2 := by ring
    rw [hrew] at hdr
    linarith [mul_le_mul_of_nonneg_left hlag (by positivity : 0 ≤ 8 * G ^ 2 / μ ^ 2)]
  have hint : ∫ ω, ‖prefixMinimizer D f i - csvrgOutput D g μ L G ε α T x₀ p ω‖ ^ 2
        ∂(csvrgMeasure n T) ≤
      8 * G ^ 2 / μ ^ 2 * max (α ^ 2) (1 / (2 * (i : ℝ) - 1) ^ 2) +
        2 * ∫ ω, ‖prefixMinimizer D f p - csvrgOutput D g μ L G ε α T x₀ p ω‖ ^ 2
          ∂(csvrgMeasure n T) := by
    refine (integral_mono .of_finite .of_finite hpt).trans_eq ?_
    rw [integral_add .of_finite .of_finite, integral_const, integral_const_mul, probReal_univ,
      one_smul]
  have hmul : 8 * L ^ 2 * (∫ ω, ‖prefixMinimizer D f i - csvrgOutput D g μ L G ε α T x₀ p ω‖ ^ 2
        ∂(csvrgMeasure n T)) ≤
      64 * (L ^ 2 * G ^ 2 / μ ^ 2) * max (α ^ 2) (1 / (2 * (i : ℝ) - 1) ^ 2) +
        16 * L ^ 2 * ∫ ω, ‖prefixMinimizer D f p - csvrgOutput D g μ L G ε α T x₀ p ω‖ ^ 2
          ∂(csvrgMeasure n T) :=
    (mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ 8 * L ^ 2)).trans_eq (by ring)
  linarith

/-- Bounded-variance guarantee for `csvrgRoundEst` matching the unguarded `α ^ 2` form whenever
`1 ≤ α * (i : ℝ)` (`2 ≤ i ≤ n`, `t < T i`). -/
theorem integral_csvrgRoundEst_bounded_variance_of_one_le_mul {n : ℕ} {D : Set H} {μ L G ε α : ℝ}
    {f : Fin n → H → ℝ} {T : ℕ → ℕ} {x₀ : H}
    (hD_comp : IsCompact D) (hf : ∀ j : Fin n, IsContinualComponent D μ L G (f j))
    (hx₀ : x₀ ∈ D) {i t : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (ht : t < T i)
    (hαi : 1 ≤ α * (i : ℝ)) :
    ∫ ω, ‖csvrgRoundEst D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω -
          gradient (prefixObj f i)
            (csvrgRoundIter D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω)‖ ^ 2
        ∂(csvrgMeasure n T) ≤
      8 * L ^ 2 *
          (∫ ω, ‖csvrgRoundIter D (fun j ↦ gradient (f j)) μ L G ε α T x₀ i t ω -
              prefixMinimizer D f i‖ ^ 2 ∂(csvrgMeasure n T)) +
        64 * (L ^ 2 * G ^ 2 / μ ^ 2) * α ^ 2 +
        16 * L ^ 2 *
          (∫ ω, ‖prefixMinimizer D f (csvrgFumPrev α i) -
              csvrgOutput D (fun j ↦ gradient (f j)) μ L G ε α T x₀ (csvrgFumPrev α i) ω‖ ^ 2
            ∂(csvrgMeasure n T)) := by
  have hrep := integral_csvrgRoundEst_bounded_variance_repaired (ε := ε) (α := α) (T := T)
    hD_comp hf hx₀ hi hin ht
  have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have h2i_pos : 0 < 2 * (i : ℝ) - 1 := by linarith
  have hα_nn : 0 ≤ α := by nlinarith
  have hinv_le : 1 / (2 * (i : ℝ) - 1) ≤ α := by rw [div_le_iff₀ h2i_pos]; nlinarith
  have hinv_nn : 0 ≤ 1 / (2 * (i : ℝ) - 1) := by positivity
  have hmax : max (α ^ 2) (1 / (2 * (i : ℝ) - 1) ^ 2) ≤ α ^ 2 := by
    refine max_le le_rfl ?_
    calc 1 / (2 * (i : ℝ) - 1) ^ 2 = (1 / (2 * (i : ℝ) - 1)) ^ 2 := by rw [div_pow, one_pow]
      _ ≤ α ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 64 * (L ^ 2 * G ^ 2 / μ ^ 2))
  linarith

end EstimatorAnalysis

end Papers.arxiv_2406_04731
