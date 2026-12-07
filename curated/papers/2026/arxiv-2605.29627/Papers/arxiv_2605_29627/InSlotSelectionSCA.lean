module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyu Li, Xin Sun, Tianwei Hou, Anna Li,
   Yuanwei Liu, Arumugam Nallanathan, "Rate Maximization for Multi-Waveguide PASS: A
   Hierarchical User Scheduling and Joint Optimization Framework", arXiv:2605.29627 (v1),
   https://arxiv.org/abs/2605.29627v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29627.BipartiteRounding
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# In-Slot User Selection via Successive Convex Approximation

This module formalizes the in-slot user selection objective and its successive convex
approximation (SCA) surrogate theory from Section III-B of Li, Sun, Hou, Li, Liu, and Nallanathan
(*Rate Maximization for Multi-Waveguide PASS: A Hierarchical User Scheduling and Joint Optimization
Framework*, `arXiv:2605.29627v1`).

## Main declarations

- `slotInterference`, `slotInterference_pos`: inter-waveguide interference experienced by a user in
  a time slot under continuous slot selection weights, and strict positivity under positive
  distances, noise variance, and nonnegative weights.
- `slotRateTerm`, `slotRateTerm_eq_log2_sub`, `slotTerm`, `slotSumObj`, `slotAssignedObj`,
  `slotWeightedObj`: SINR-inspired per-user, per-slot rate term and its logarithmic difference
  decomposition, together with summed, assigned-slot, and weighted objectives.
- `slotNegLogSurrogate`, `slotNegLogSurrogate_eq_linear`, `slotNegLogSurrogate_le`,
  `slotNegLogSurrogate_eq_iff`: first-order Taylor expansion of the negated interference logarithm,
  its global lower-bound property, and exact equality characterization.
- `slotSurrogateTerm`, `slotSumSurrogateObj`, `slotAssignedSurrogateObj`: convex-program
  lower-bound surrogate objectives for each SCA iteration.
- `convexOn_slotNegLog`, `concaveOn_slotSurrogateTerm`, `concaveOn_slotSumSurrogateObj`,
  `concaveOn_slotAssignedSurrogateObj`: convexity of the negated interference logarithm and
  concavity of the SCA surrogates on the nonnegative orthant and on `IsRelaxedSlotAssign`.
- `hasFDerivAt_slotNegLog_eq`, `hasFDerivAt_slotSumSurrogateObj_eq`,
  `hasFDerivAt_slotAssignedSurrogateObj_eq`: local value and Fréchet derivative tightness of the
  first-order Taylor surrogate at the expansion point.
- `slotSumObj_mono_of_surrogate_ge`, `slotAssignedObj_mono_of_surrogate_ge`: monotonic ascent of
  the true objective across feasible SCA iterations.
- `isClosed_isRelaxedSlotAssign`, `isCompact_isRelaxedSlotAssign`,
  `slotSumObj_sca_stationary_limit`, `slotAssignedObj_sca_stationary_limit`: compactness of the
  relaxed slot-assignment polytope and stationary-point convergence of Algorithm 2's SCA sequence.
-/

@[expose] public section

namespace Papers.arxiv_2605_29627

open scoped Topology

/-! ### In-Slot Interference and SINR-Inspired Rate Objective -/

/-- Inter-waveguide interference experienced by user `k` in time slot `t` under slot selection
matrix `δ'`, given waveguide distances `dWg`, inter-user distances `dUser`, and noise `σSq`. -/
noncomputable def slotInterference {K T : ℕ} (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) : ℝ :=
  (dWg k) ^ 2 * (σSq + ∑ i ∈ Finset.univ.erase k, δ' i t / (dUser i k) ^ 2)

/-- Definitional simplification for `slotInterference`. -/
@[simp, grind =]
theorem slotInterference_def {K T : ℕ} (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) :
    slotInterference dWg dUser σSq δ' k t =
      (dWg k) ^ 2 * (σSq + ∑ i ∈ Finset.univ.erase k, δ' i t / (dUser i k) ^ 2) := rfl

private lemma relaxedSlot_nonneg {K M T : ℕ} {δ' : Fin K → Fin T → ℝ}
    (hδ : IsRelaxedSlotAssign K M T δ') (k : Fin K) (t : Fin T) : 0 ≤ δ' k t :=
  (((isRelaxedBipartiteAssign_def K T M δ').mp
    ((isRelaxedSlotAssign_iff_bipartite K M T δ').mp hδ)).1 k t).1

/-- Every binary in-slot selection satisfies the continuous relaxed slot constraints. -/
theorem isRelaxedSlotAssign_of_binary {K M T : ℕ} {δ : Fin K → Fin T → ℝ}
    (hδ : IsBinarySlotAssign K M T δ) : IsRelaxedSlotAssign K M T δ :=
  (isRelaxedSlotAssign_iff_bipartite K M T δ).mpr
    (isRelaxedBipartiteAssign_of_binary ((isBinarySlotAssign_iff_bipartite K M T δ).mp hδ))

/-- In-slot interference is strictly positive when `0 < dWg k`, `0 < σSq`, `0 < dUser i k` for
`i ≠ k`, and `0 ≤ δ' i t` for `i ≠ k`. -/
theorem slotInterference_pos {K T : ℕ} {dWg : Fin K → ℝ} {dUser : Fin K → Fin K → ℝ}
    {σSq : ℝ} {δ' : Fin K → Fin T → ℝ} {k : Fin K} {t : Fin T}
    (hdWg : 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i ≠ k, 0 < dUser i k)
    (hδ : ∀ i ≠ k, 0 ≤ δ' i t) :
    0 < slotInterference dWg dUser σSq δ' k t := by
  rw [slotInterference_def]
  refine mul_pos (sq_pos_of_pos hdWg) (add_pos_of_pos_of_nonneg hσ ?_)
  exact Finset.sum_nonneg fun i hi =>
    div_nonneg (hδ i (Finset.ne_of_mem_erase hi))
      (sq_pos_of_pos (hdUser i (Finset.ne_of_mem_erase hi))).le

/-- Under `IsRelaxedSlotAssign K M T δ'`, all in-slot interference terms are strictly positive
whenever `0 < dWg k`, `0 < σSq`, and `∀ i ≠ k, 0 < dUser i k`. -/
theorem slotInterference_pos_of_relaxed {K M T : ℕ} {dWg : Fin K → ℝ}
    {dUser : Fin K → Fin K → ℝ} {σSq : ℝ} {δ' : Fin K → Fin T → ℝ}
    (hδ : IsRelaxedSlotAssign K M T δ') (k : Fin K) (t : Fin T)
    (hdWg : 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i ≠ k, 0 < dUser i k) :
    0 < slotInterference dWg dUser σSq δ' k t :=
  slotInterference_pos hdWg hσ hdUser (fun i _ => relaxedSlot_nonneg hδ i t)

/-- Difference of `slotInterference` between two slot assignment matrices `δ'` and `δ₀`. -/
theorem slotInterference_sub {K T : ℕ} (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' δ₀ : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) :
    slotInterference dWg dUser σSq δ' k t - slotInterference dWg dUser σSq δ₀ k t =
      (dWg k) ^ 2 * ∑ i ∈ Finset.univ.erase k, (δ' i t - δ₀ i t) / (dUser i k) ^ 2 := by
  simp only [slotInterference_def, ← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    sub_div]

/-- Affine combination identity for `slotInterference` when `a + b = 1`. -/
theorem slotInterference_affine {K T : ℕ} (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ₁ δ₂ : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) {a b : ℝ}
    (hab : a + b = 1) :
    slotInterference dWg dUser σSq (a • δ₁ + b • δ₂) k t =
      a * slotInterference dWg dUser σSq δ₁ k t + b * slotInterference dWg dUser σSq δ₂ k t := by
  simp only [slotInterference_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div,
    Finset.sum_add_distrib, mul_div_assoc, ← Finset.mul_sum]
  have hσ : σSq = (a + b) * σSq := by rw [hab, one_mul]
  conv_lhs => rw [hσ]
  ring

/-- SINR-inspired per-user, per-slot rate contribution `(1 / T) * log₂(1 + 1 / I_kt)`. -/
noncomputable def slotRateTerm (T : ℕ) (I_kt : ℝ) : ℝ :=
  (1 / (T : ℝ)) * Real.logb 2 (1 + 1 / I_kt)

/-- Definitional simplification for `slotRateTerm`. -/
@[simp, grind =]
theorem slotRateTerm_def (T : ℕ) (I_kt : ℝ) :
    slotRateTerm T I_kt = (1 / (T : ℝ)) * Real.logb 2 (1 + 1 / I_kt) := rfl

/-- Logarithmic difference identity for `slotRateTerm`: whenever `0 < I_kt`,
`(1 / T) * log₂(1 + 1 / I_kt) = (1 / T) * (log₂(I_kt + 1) - log₂(I_kt))`. -/
theorem slotRateTerm_eq_log2_sub (T : ℕ) {I_kt : ℝ} (hI : 0 < I_kt) :
    slotRateTerm T I_kt = (1 / (T : ℝ)) * (Real.logb 2 (I_kt + 1) - Real.logb 2 I_kt) := by
  have h1 : 1 + 1 / I_kt = (I_kt + 1) / I_kt := by field_simp
  rw [slotRateTerm_def, h1, Real.logb_div (by positivity) hI.ne']

/-- Per-user, per-slot rate objective term evaluated at slot selection matrix `δ'`. -/
noncomputable def slotTerm {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) : ℝ :=
  slotRateTerm T (slotInterference dWg dUser σSq δ' k t)

/-- Definitional simplification for `slotTerm`. -/
@[simp, grind =]
theorem slotTerm_def {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) :
    slotTerm T dWg dUser σSq δ' k t =
      slotRateTerm T (slotInterference dWg dUser σSq δ' k t) := rfl

/-- Logarithmic difference decomposition of `slotTerm` under positive interference. -/
theorem slotTerm_eq_log2_sub {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T)
    (hI : 0 < slotInterference dWg dUser σSq δ' k t) :
    slotTerm T dWg dUser σSq δ' k t =
      (1 / (T : ℝ)) *
        (Real.logb 2 (slotInterference dWg dUser σSq δ' k t + 1) -
          Real.logb 2 (slotInterference dWg dUser σSq δ' k t)) :=
  slotRateTerm_eq_log2_sub T hI

/-- Total in-slot rate objective summed over all users `k` and time slots `t`. -/
noncomputable def slotSumObj {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' : Fin K → Fin T → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ t : Fin T, slotRateTerm T (slotInterference dWg dUser σSq δ' k t)

/-- Definitional simplification for `slotSumObj`. -/
@[simp, grind =]
theorem slotSumObj_def {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' : Fin K → Fin T → ℝ) :
    slotSumObj T dWg dUser σSq δ' =
      ∑ k : Fin K, ∑ t : Fin T, slotRateTerm T (slotInterference dWg dUser σSq δ' k t) := rfl

/-- In-slot rate objective summed over each user `k`'s assigned time slot `slotOf k`. -/
noncomputable def slotAssignedObj {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (slotOf : Fin K → Fin T) (δ' : Fin K → Fin T → ℝ) : ℝ :=
  ∑ k : Fin K, slotRateTerm T (slotInterference dWg dUser σSq δ' k (slotOf k))

/-- Definitional simplification for `slotAssignedObj`. -/
@[simp, grind =]
theorem slotAssignedObj_def {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (slotOf : Fin K → Fin T) (δ' : Fin K → Fin T → ℝ) :
    slotAssignedObj T dWg dUser σSq slotOf δ' =
      ∑ k : Fin K, slotRateTerm T (slotInterference dWg dUser σSq δ' k (slotOf k)) := rfl

/-- Selection-weighted in-slot rate objective summed over all users `k` and slots `t`. -/
noncomputable def slotWeightedObj {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' : Fin K → Fin T → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ t : Fin T, δ' k t * slotRateTerm T (slotInterference dWg dUser σSq δ' k t)

/-- Definitional simplification for `slotWeightedObj`. -/
@[simp, grind =]
theorem slotWeightedObj_def {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' : Fin K → Fin T → ℝ) :
    slotWeightedObj T dWg dUser σSq δ' =
      ∑ k : Fin K, ∑ t : Fin T,
        δ' k t * slotRateTerm T (slotInterference dWg dUser σSq δ' k t) :=
  rfl

/-- On any binary slot assignment `δ` where `δ k (slotOf k) = 1` and `∑ t, δ k t = 1`,
`slotWeightedObj` coincides with `slotAssignedObj`. -/
theorem slotWeightedObj_eq_assignedObj {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T) (δ : Fin K → Fin T → ℝ)
    (hnonneg : ∀ k t, 0 ≤ δ k t) (hrow : ∀ k, ∑ t : Fin T, δ k t = 1)
    (hslot : ∀ k, δ k (slotOf k) = 1) :
    slotWeightedObj T dWg dUser σSq δ = slotAssignedObj T dWg dUser σSq slotOf δ := by
  classical
  simp only [slotWeightedObj_def, slotAssignedObj_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (slotOf k)]
  · rw [hslot k, one_mul]
  · intro t _ ht
    have hle : δ k (slotOf k) + δ k t ≤ ∑ s : Fin T, δ k s := by
      rw [← Finset.sum_pair ht.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => hnonneg k s)
    have h0 : δ k t = 0 := by linarith [hrow k, hslot k, hnonneg k t]
    rw [h0, zero_mul]
  · exact fun h => False.elim (h (Finset.mem_univ _))

/-! ### First-Order Taylor Surrogate and Global Lower Bound -/

/-- First-order Taylor expansion of `-log₂(I_{k,t})` around the current iterate `δ₀`. -/
noncomputable def slotNegLogSurrogate {K T : ℕ} (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' δ₀ : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) : ℝ :=
  -Real.logb 2 (slotInterference dWg dUser σSq δ₀ k t) -
    ∑ i ∈ Finset.univ.erase k,
      ((dWg k) ^ 2 / (Real.log 2 * slotInterference dWg dUser σSq δ₀ k t * (dUser i k) ^ 2)) *
        (δ' i t - δ₀ i t)

/-- Definitional simplification for `slotNegLogSurrogate`. -/
@[simp, grind =]
theorem slotNegLogSurrogate_def {K T : ℕ} (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' δ₀ : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) :
    slotNegLogSurrogate dWg dUser σSq δ' δ₀ k t =
      -Real.logb 2 (slotInterference dWg dUser σSq δ₀ k t) -
        ∑ i ∈ Finset.univ.erase k,
          ((dWg k) ^ 2 / (Real.log 2 * slotInterference dWg dUser σSq δ₀ k t * (dUser i k) ^ 2)) *
            (δ' i t - δ₀ i t) := rfl

/-- Linearization identity expressing `slotNegLogSurrogate` directly in terms of `I' - I₀`. -/
theorem slotNegLogSurrogate_eq_linear {K T : ℕ} (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ' δ₀ : Fin K → Fin T → ℝ)
    (k : Fin K) (t : Fin T) :
    slotNegLogSurrogate dWg dUser σSq δ' δ₀ k t =
      -Real.logb 2 (slotInterference dWg dUser σSq δ₀ k t) -
        (slotInterference dWg dUser σSq δ' k t - slotInterference dWg dUser σSq δ₀ k t) /
          (Real.log 2 * slotInterference dWg dUser σSq δ₀ k t) := by
  rw [slotNegLogSurrogate_def, slotInterference_sub]
  congr 1
  set I₀ := slotInterference dWg dUser σSq δ₀ k t
  have hterm : ∀ i : Fin K,
      ((dWg k) ^ 2 / (Real.log 2 * I₀ * (dUser i k) ^ 2)) * (δ' i t - δ₀ i t) =
        (1 / (Real.log 2 * I₀)) * ((dWg k) ^ 2 * ((δ' i t - δ₀ i t) / (dUser i k) ^ 2)) := by
    intro i; simp only [div_eq_mul_inv, mul_inv]; ring
  simp_rw [hterm, ← Finset.mul_sum, div_eq_mul_inv]
  ring

/-- At the expansion point `δ' = δ₀`, `slotNegLogSurrogate` equals `-log₂(I_{k,t}(δ₀))`. -/
theorem slotNegLogSurrogate_self {K T : ℕ} (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) :
    slotNegLogSurrogate dWg dUser σSq δ₀ δ₀ k t =
      -Real.logb 2 (slotInterference dWg dUser σSq δ₀ k t) := by
  rw [slotNegLogSurrogate_eq_linear]; simp

/-- Affine combination identity for `slotNegLogSurrogate` when `a + b = 1`. -/
theorem slotNegLogSurrogate_affine {K T : ℕ} (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ₁ δ₂ δ₀ : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) {a b : ℝ}
    (hab : a + b = 1) :
    slotNegLogSurrogate dWg dUser σSq (a • δ₁ + b • δ₂) δ₀ k t =
      a * slotNegLogSurrogate dWg dUser σSq δ₁ δ₀ k t +
        b * slotNegLogSurrogate dWg dUser σSq δ₂ δ₀ k t := by
  simp only [slotNegLogSurrogate_eq_linear,
    slotInterference_affine dWg dUser σSq δ₁ δ₂ k t hab]
  set I₀ := slotInterference dWg dUser σSq δ₀ k t
  set I₁ := slotInterference dWg dUser σSq δ₁ k t
  set I₂ := slotInterference dWg dUser σSq δ₂ k t
  have h1 : a * I₁ + b * I₂ - I₀ = a * (I₁ - I₀) + b * (I₂ - I₀) := by
    conv_lhs => rw [← mul_one I₀, ← hab]
    ring
  have h2 : -Real.logb 2 I₀ = a * (-Real.logb 2 I₀) + b * (-Real.logb 2 I₀) := by
    conv_lhs => rw [← mul_one (Real.logb 2 I₀), ← hab]
    ring
  conv_lhs => rw [h1, h2]
  ring

private lemma negLogb2_sub_surrogate_eq {I₀ I' : ℝ} (hI₀ : 0 < I₀) (hI' : 0 < I') :
    -Real.logb 2 I' - (-Real.logb 2 I₀ - (I' - I₀) / (Real.log 2 * I₀)) =
      ((I' / I₀ - 1) - Real.log (I' / I₀)) / Real.log 2 := by
  have hlog : Real.log (I' / I₀) = Real.log I' - Real.log I₀ := Real.log_div hI'.ne' hI₀.ne'
  simp only [Real.logb]
  rw [hlog]
  field_simp
  ring

/-- Global lower bound: for positive interference values `I₀` and `I'`,
`slotNegLogSurrogate` minorizes `-log₂(I')`. -/
theorem slotNegLogSurrogate_le {K T : ℕ} (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' δ₀ : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T)
    (hI₀ : 0 < slotInterference dWg dUser σSq δ₀ k t)
    (hI' : 0 < slotInterference dWg dUser σSq δ' k t) :
    slotNegLogSurrogate dWg dUser σSq δ' δ₀ k t ≤
      -Real.logb 2 (slotInterference dWg dUser σSq δ' k t) := by
  rw [slotNegLogSurrogate_eq_linear]
  set I₀ := slotInterference dWg dUser σSq δ₀ k t
  set I' := slotInterference dWg dUser σSq δ' k t
  have hgap := negLogb2_sub_surrogate_eq hI₀ hI'
  have hle := Real.log_le_sub_one_of_pos (div_pos hI' hI₀)
  have hnonneg : 0 ≤ ((I' / I₀ - 1) - Real.log (I' / I₀)) / Real.log 2 :=
    div_nonneg (sub_nonneg.mpr hle) (Real.log_pos one_lt_two).le
  linarith

/-- Equality characterization: for positive interference values `I₀` and `I'`,
`slotNegLogSurrogate` equals `-log₂(I')` if and only if `I' = I₀`. -/
theorem slotNegLogSurrogate_eq_iff {K T : ℕ} (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' δ₀ : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T)
    (hI₀ : 0 < slotInterference dWg dUser σSq δ₀ k t)
    (hI' : 0 < slotInterference dWg dUser σSq δ' k t) :
    slotNegLogSurrogate dWg dUser σSq δ' δ₀ k t =
      -Real.logb 2 (slotInterference dWg dUser σSq δ' k t) ↔
      slotInterference dWg dUser σSq δ' k t = slotInterference dWg dUser σSq δ₀ k t := by
  refine ⟨fun heq => by_contra fun hne => ?_,
    fun heq => by rw [slotNegLogSurrogate_eq_linear, heq, sub_self, zero_div, sub_zero]⟩
  set I₀ := slotInterference dWg dUser σSq δ₀ k t
  set I' := slotInterference dWg dUser σSq δ' k t
  have hq : I' / I₀ ≠ 1 := by rw [ne_eq, div_eq_one_iff_eq hI₀.ne']; exact hne
  rw [slotNegLogSurrogate_eq_linear] at heq
  have hgap := negLogb2_sub_surrogate_eq hI₀ hI'
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hI' hI₀) hq
  have hpos : 0 < ((I' / I₀ - 1) - Real.log (I' / I₀)) / Real.log 2 :=
    div_pos (sub_pos.mpr hlt) (Real.log_pos one_lt_two)
  linarith

/-- Per-user, per-slot concave SCA surrogate term at expansion point `δ₀`. -/
noncomputable def slotSurrogateTerm {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ' δ₀ : Fin K → Fin T → ℝ)
    (k : Fin K) (t : Fin T) : ℝ :=
  (1 / (T : ℝ)) *
    (Real.logb 2 (slotInterference dWg dUser σSq δ' k t + 1) +
      slotNegLogSurrogate dWg dUser σSq δ' δ₀ k t)

/-- Definitional simplification for `slotSurrogateTerm`. -/
@[simp, grind =]
theorem slotSurrogateTerm_def {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' δ₀ : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) :
    slotSurrogateTerm T dWg dUser σSq δ' δ₀ k t =
      (1 / (T : ℝ)) *
        (Real.logb 2 (slotInterference dWg dUser σSq δ' k t + 1) +
          slotNegLogSurrogate dWg dUser σSq δ' δ₀ k t) := rfl

/-- Local value tightness: at `δ' = δ₀`, `slotSurrogateTerm` equals `slotTerm` whenever
`0 < slotInterference dWg dUser σSq δ₀ k t`. -/
theorem slotSurrogateTerm_self {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T)
    (hI₀ : 0 < slotInterference dWg dUser σSq δ₀ k t) :
    slotSurrogateTerm T dWg dUser σSq δ₀ δ₀ k t = slotTerm T dWg dUser σSq δ₀ k t := by
  rw [slotSurrogateTerm_def, slotNegLogSurrogate_self, ← sub_eq_add_neg,
    ← slotTerm_eq_log2_sub T dWg dUser σSq δ₀ k t hI₀]

/-- Global lower bound: for positive interference at `δ₀` and `δ'`, `slotSurrogateTerm`
minorizes `slotTerm`. -/
theorem slotSurrogateTerm_le {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' δ₀ : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T)
    (hI₀ : 0 < slotInterference dWg dUser σSq δ₀ k t)
    (hI' : 0 < slotInterference dWg dUser σSq δ' k t) :
    slotSurrogateTerm T dWg dUser σSq δ' δ₀ k t ≤ slotTerm T dWg dUser σSq δ' k t := by
  rw [slotSurrogateTerm_def, slotTerm_eq_log2_sub T dWg dUser σSq δ' k t hI', sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (slotNegLogSurrogate_le dWg dUser σSq δ' δ₀ k t hI₀ hI') _)
    (by positivity)

/-- Summed SCA surrogate objective across all users `k` and time slots `t`. -/
noncomputable def slotSumSurrogateObj {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ' δ₀ : Fin K → Fin T → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ t : Fin T, slotSurrogateTerm T dWg dUser σSq δ' δ₀ k t

/-- Definitional simplification for `slotSumSurrogateObj`. -/
@[simp, grind =]
theorem slotSumSurrogateObj_def {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' δ₀ : Fin K → Fin T → ℝ) :
    slotSumSurrogateObj T dWg dUser σSq δ' δ₀ =
      ∑ k : Fin K, ∑ t : Fin T, slotSurrogateTerm T dWg dUser σSq δ' δ₀ k t := rfl

/-- Local value tightness of `slotSumSurrogateObj` at `δ' = δ₀`. -/
theorem slotSumSurrogateObj_self {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (hI₀ : ∀ k t, 0 < slotInterference dWg dUser σSq δ₀ k t) :
    slotSumSurrogateObj T dWg dUser σSq δ₀ δ₀ = slotSumObj T dWg dUser σSq δ₀ := by
  simp only [slotSumSurrogateObj_def, slotSumObj_def]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ =>
    slotSurrogateTerm_self T dWg dUser σSq δ₀ k t (hI₀ k t)

/-- Global lower bound: `slotSumSurrogateObj` minorizes `slotSumObj` under positive
interference. -/
theorem slotSumSurrogateObj_le {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (δ' δ₀ : Fin K → Fin T → ℝ)
    (hI₀ : ∀ k t, 0 < slotInterference dWg dUser σSq δ₀ k t)
    (hI' : ∀ k t, 0 < slotInterference dWg dUser σSq δ' k t) :
    slotSumSurrogateObj T dWg dUser σSq δ' δ₀ ≤ slotSumObj T dWg dUser σSq δ' := by
  simp only [slotSumSurrogateObj_def, slotSumObj_def]
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun t _ =>
    slotSurrogateTerm_le T dWg dUser σSq δ' δ₀ k t (hI₀ k t) (hI' k t)

/-- Assigned-slot SCA surrogate objective across each user `k`'s assigned slot `slotOf k`. -/
noncomputable def slotAssignedSurrogateObj {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T)
    (δ' δ₀ : Fin K → Fin T → ℝ) : ℝ :=
  ∑ k : Fin K, slotSurrogateTerm T dWg dUser σSq δ' δ₀ k (slotOf k)

/-- Definitional simplification for `slotAssignedSurrogateObj`. -/
@[simp, grind =]
theorem slotAssignedSurrogateObj_def {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T)
    (δ' δ₀ : Fin K → Fin T → ℝ) :
    slotAssignedSurrogateObj T dWg dUser σSq slotOf δ' δ₀ =
      ∑ k : Fin K, slotSurrogateTerm T dWg dUser σSq δ' δ₀ k (slotOf k) := rfl

/-- Local value tightness of `slotAssignedSurrogateObj` at `δ' = δ₀`. -/
theorem slotAssignedSurrogateObj_self {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T) (δ₀ : Fin K → Fin T → ℝ)
    (hI₀ : ∀ k, 0 < slotInterference dWg dUser σSq δ₀ k (slotOf k)) :
    slotAssignedSurrogateObj T dWg dUser σSq slotOf δ₀ δ₀ =
      slotAssignedObj T dWg dUser σSq slotOf δ₀ := by
  simp only [slotAssignedSurrogateObj_def, slotAssignedObj_def]
  exact Finset.sum_congr rfl fun k _ =>
    slotSurrogateTerm_self T dWg dUser σSq δ₀ k (slotOf k) (hI₀ k)

/-- Global lower bound: `slotAssignedSurrogateObj` minorizes `slotAssignedObj` under positive
interference. -/
theorem slotAssignedSurrogateObj_le {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T)
    (δ' δ₀ : Fin K → Fin T → ℝ)
    (hI₀ : ∀ k, 0 < slotInterference dWg dUser σSq δ₀ k (slotOf k))
    (hI' : ∀ k, 0 < slotInterference dWg dUser σSq δ' k (slotOf k)) :
    slotAssignedSurrogateObj T dWg dUser σSq slotOf δ' δ₀ ≤
      slotAssignedObj T dWg dUser σSq slotOf δ' := by
  simp only [slotAssignedSurrogateObj_def, slotAssignedObj_def]
  exact Finset.sum_le_sum fun k _ =>
    slotSurrogateTerm_le T dWg dUser σSq δ' δ₀ k (slotOf k) (hI₀ k) (hI' k)

/-! ### Convexity and Concavity Properties -/

private lemma convex_nonnegOrthant (K T : ℕ) :
    Convex ℝ {δ' : Fin K → Fin T → ℝ | ∀ k t, 0 ≤ δ' k t} :=
  fun _ hx _ hy _ _ ha hb _ k t => add_nonneg (mul_nonneg ha (hx k t)) (mul_nonneg hb (hy k t))

/-- The set of continuous relaxed slot assignments `IsRelaxedSlotAssign K M T` is convex. -/
theorem convex_isRelaxedSlotAssign (K M T : ℕ) :
    Convex ℝ {δ' : Fin K → Fin T → ℝ | IsRelaxedSlotAssign K M T δ'} := by
  intro x hx y hy a b ha hb hab
  have hx' := (isRelaxedBipartiteAssign_def K T M x).mp
    ((isRelaxedSlotAssign_iff_bipartite K M T x).mp hx)
  have hy' := (isRelaxedBipartiteAssign_def K T M y).mp
    ((isRelaxedSlotAssign_iff_bipartite K M T y).mp hy)
  refine (isRelaxedSlotAssign_iff_bipartite K M T _).mpr
    ((isRelaxedBipartiteAssign_def K T M _).mpr ⟨fun k t => ?_, fun k => ?_, fun t => ?_⟩)
  · refine ⟨add_nonneg (mul_nonneg ha (hx'.1 k t).1) (mul_nonneg hb (hy'.1 k t).1), ?_⟩
    have hle : a * x k t + b * y k t ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (hx'.1 k t).2 ha)
        (mul_le_mul_of_nonneg_left (hy'.1 k t).2 hb)
    change a * x k t + b * y k t ≤ 1
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx'.2.1 k, hy'.2.1 k, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx'.2.2 t, hy'.2.2 t]
    calc a * (M : ℝ) + b * (M : ℝ) = (a + b) * (M : ℝ) := by ring
      _ = (M : ℝ) := by rw [hab, one_mul]

private lemma concaveOn_logb2_Ioi : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Real.logb 2) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have hinv : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  simp only [Real.logb, smul_eq_mul, div_eq_mul_inv] at h ⊢
  nlinarith

/-- On `{δ' | ∀ k t, 0 ≤ δ' k t}`, `δ' ↦ -log₂(I_{k,t}(δ'))` is convex whenever `0 < dWg k`,
`0 < σSq`, and `∀ i ≠ k, 0 < dUser i k`. -/
theorem convexOn_slotNegLog {K T : ℕ} (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (k : Fin K) (t : Fin T)
    (hdWg : 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i ≠ k, 0 < dUser i k) :
    ConvexOn ℝ {δ' : Fin K → Fin T → ℝ | ∀ k t, 0 ≤ δ' k t}
      (fun δ' => -Real.logb 2 (slotInterference dWg dUser σSq δ' k t)) := by
  refine ⟨convex_nonnegOrthant K T, fun x hx y hy a b ha hb hab => ?_⟩
  have hxI : slotInterference dWg dUser σSq x k t ∈ Set.Ioi 0 :=
    slotInterference_pos hdWg hσ hdUser (fun i _ => hx i t)
  have hyI : slotInterference dWg dUser σSq y k t ∈ Set.Ioi 0 :=
    slotInterference_pos hdWg hσ hdUser (fun i _ => hy i t)
  dsimp only
  rw [slotInterference_affine dWg dUser σSq x y k t hab]
  have h := concaveOn_logb2_Ioi.2 hxI hyI ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith

private lemma concaveOn_slotLogOneAdd {K T : ℕ} (dWg : Fin K → ℝ) (dUser : Fin K → Fin K → ℝ)
    (σSq : ℝ) (k : Fin K) (t : Fin T)
    (hdWg : 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i ≠ k, 0 < dUser i k) :
    ConcaveOn ℝ {δ' : Fin K → Fin T → ℝ | ∀ k t, 0 ≤ δ' k t}
      (fun δ' => Real.logb 2 (slotInterference dWg dUser σSq δ' k t + 1)) := by
  refine ⟨convex_nonnegOrthant K T, fun x hx y hy a b ha hb hab => ?_⟩
  have hxI : slotInterference dWg dUser σSq x k t + 1 ∈ Set.Ioi 0 :=
    add_pos (slotInterference_pos hdWg hσ hdUser (fun i _ => hx i t)) zero_lt_one
  have hyI : slotInterference dWg dUser σSq y k t + 1 ∈ Set.Ioi 0 :=
    add_pos (slotInterference_pos hdWg hσ hdUser (fun i _ => hy i t)) zero_lt_one
  have hcomb :
      a * (slotInterference dWg dUser σSq x k t + 1) +
          b * (slotInterference dWg dUser σSq y k t + 1) =
        slotInterference dWg dUser σSq (a • x + b • y) k t + 1 := by
    rw [slotInterference_affine dWg dUser σSq x y k t hab]
    conv_rhs => rw [← hab]
    ring
  dsimp only
  rw [← hcomb]
  exact concaveOn_logb2_Ioi.2 hxI hyI ha hb hab

/-- On `{δ' | ∀ k t, 0 ≤ δ' k t}`, `slotSurrogateTerm T dWg dUser σSq δ' δ₀ k t` is concave
in `δ'`. -/
theorem concaveOn_slotSurrogateTerm {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T)
    (hdWg : 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i ≠ k, 0 < dUser i k) :
    ConcaveOn ℝ {δ' : Fin K → Fin T → ℝ | ∀ k t, 0 ≤ δ' k t}
      (fun δ' => slotSurrogateTerm T dWg dUser σSq δ' δ₀ k t) := by
  refine ⟨convex_nonnegOrthant K T, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := (concaveOn_slotLogOneAdd dWg dUser σSq k t hdWg hσ hdUser).2 hx hy ha hb hab
  have h2 := slotNegLogSurrogate_affine dWg dUser σSq x y δ₀ k t hab
  simp only [slotSurrogateTerm_def, smul_eq_mul] at h1 ⊢
  have hle := mul_le_mul_of_nonneg_left (add_le_add h1 h2.symm.le)
    (show (0 : ℝ) ≤ 1 / T by positivity)
  linarith

/-- On `{δ' | ∀ k t, 0 ≤ δ' k t}`, `slotSumSurrogateObj T dWg dUser σSq δ' δ₀` is concave. -/
theorem concaveOn_slotSumSurrogateObj {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k) :
    ConcaveOn ℝ {δ' : Fin K → Fin T → ℝ | ∀ k t, 0 ≤ δ' k t}
      (fun δ' => slotSumSurrogateObj T dWg dUser σSq δ' δ₀) := by
  refine ⟨convex_nonnegOrthant K T, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [slotSumSurrogateObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun t _ =>
    (concaveOn_slotSurrogateTerm T dWg dUser σSq δ₀ k t
      (hdWg k) hσ (fun i hik => hdUser i k hik)).2 hx hy ha hb hab

/-- On `{δ' | ∀ k t, 0 ≤ δ' k t}`, `slotAssignedSurrogateObj` is concave in `δ'`. -/
theorem concaveOn_slotAssignedSurrogateObj {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T) (δ₀ : Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k) :
    ConcaveOn ℝ {δ' : Fin K → Fin T → ℝ | ∀ k t, 0 ≤ δ' k t}
      (fun δ' => slotAssignedSurrogateObj T dWg dUser σSq slotOf δ' δ₀) := by
  refine ⟨convex_nonnegOrthant K T, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [slotAssignedSurrogateObj_def, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ =>
    (concaveOn_slotSurrogateTerm T dWg dUser σSq δ₀ k (slotOf k)
      (hdWg k) hσ (fun i hik => hdUser i k hik)).2 hx hy ha hb hab

/-- Concavity of `slotSumSurrogateObj` restricted to `IsRelaxedSlotAssign K M T`. -/
theorem concaveOn_slotSumSurrogateObj_relaxed {K M : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k) :
    ConcaveOn ℝ {δ' : Fin K → Fin T → ℝ | IsRelaxedSlotAssign K M T δ'}
      (fun δ' => slotSumSurrogateObj T dWg dUser σSq δ' δ₀) :=
  (concaveOn_slotSumSurrogateObj T dWg dUser σSq δ₀ hdWg hσ hdUser).subset
    (fun _ hδ k t => relaxedSlot_nonneg hδ k t) (convex_isRelaxedSlotAssign K M T)

/-- Concavity of `slotAssignedSurrogateObj` restricted to `IsRelaxedSlotAssign K M T`. -/
theorem concaveOn_slotAssignedSurrogateObj_relaxed {K M : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T) (δ₀ : Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k) :
    ConcaveOn ℝ {δ' : Fin K → Fin T → ℝ | IsRelaxedSlotAssign K M T δ'}
      (fun δ' => slotAssignedSurrogateObj T dWg dUser σSq slotOf δ' δ₀) :=
  (concaveOn_slotAssignedSurrogateObj T dWg dUser σSq slotOf δ₀ hdWg hσ hdUser).subset
    (fun _ hδ k t => relaxedSlot_nonneg hδ k t) (convex_isRelaxedSlotAssign K M T)

/-! ### Local Fréchet Derivative Tightness -/

private noncomputable def slotInterferenceCLM {K T : ℕ} (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (k : Fin K) (t : Fin T) : (Fin K → Fin T → ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ Finset.univ.erase k, ((dWg k) ^ 2 / (dUser i k) ^ 2) •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) t).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => Fin T → ℝ) i))

private lemma slotInterference_eq_const_add_clm {K T : ℕ} (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ' : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) :
    slotInterference dWg dUser σSq δ' k t =
      (dWg k) ^ 2 * σSq + slotInterferenceCLM dWg dUser k t δ' := by
  simp only [slotInterference_def, slotInterferenceCLM, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mul_add, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

private lemma hasFDerivAt_slotInterference {K T : ℕ} (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ) (k : Fin K) (t : Fin T) :
    HasFDerivAt (fun δ' => slotInterference dWg dUser σSq δ' k t)
      (slotInterferenceCLM dWg dUser k t) δ₀ := by
  have hfun : (fun δ' => slotInterference dWg dUser σSq δ' k t) =
      fun δ' => (dWg k) ^ 2 * σSq + slotInterferenceCLM dWg dUser k t δ' :=
    funext fun δ' => slotInterference_eq_const_add_clm dWg dUser σSq δ' k t
  exact hfun ▸ (slotInterferenceCLM dWg dUser k t).hasFDerivAt.const_add ((dWg k) ^ 2 * σSq)

private lemma hasDerivAt_logb2_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.logb 2) (1 / (Real.log 2 * x)) x := by
  have hfun : Real.logb 2 = fun y => (Real.log 2)⁻¹ * Real.log y :=
    funext fun y => by simp [Real.logb, div_eq_inv_mul]
  rw [hfun]
  convert (Real.hasDerivAt_log hx.ne').const_mul (Real.log 2)⁻¹ using 1
  ring

private lemma hasFDerivAt_slotNegLog {K T : ℕ} (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (k : Fin K) (t : Fin T) (hI₀ : 0 < slotInterference dWg dUser σSq δ₀ k t) :
    HasFDerivAt (fun δ' => -Real.logb 2 (slotInterference dWg dUser σSq δ' k t))
      ((-(1 / (Real.log 2 * slotInterference dWg dUser σSq δ₀ k t))) •
        slotInterferenceCLM dWg dUser k t) δ₀ := by
  rw [neg_smul]
  exact ((hasDerivAt_logb2_of_pos hI₀).comp_hasFDerivAt δ₀
    (hasFDerivAt_slotInterference dWg dUser σSq δ₀ k t)).fun_neg

private lemma hasFDerivAt_slotNegLogSurrogate {K T : ℕ} (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (k : Fin K) (t : Fin T) :
    HasFDerivAt (fun δ' => slotNegLogSurrogate dWg dUser σSq δ' δ₀ k t)
      ((-(1 / (Real.log 2 * slotInterference dWg dUser σSq δ₀ k t))) •
        slotInterferenceCLM dWg dUser k t) δ₀ := by
  set I₀ := slotInterference dWg dUser σSq δ₀ k t
  set L := slotInterferenceCLM dWg dUser k t
  set c : ℝ := -(1 / (Real.log 2 * I₀))
  have hfun : (fun δ' => slotNegLogSurrogate dWg dUser σSq δ' δ₀ k t) =
      fun δ' => (-Real.logb 2 I₀ + (1 / (Real.log 2 * I₀)) * L δ₀) + (c • L) δ' := by
    ext δ'
    rw [slotNegLogSurrogate_eq_linear]
    have hdiff : slotInterference dWg dUser σSq δ' k t - I₀ = L δ' - L δ₀ := by
      dsimp only [I₀]
      rw [slotInterference_eq_const_add_clm, slotInterference_eq_const_add_clm]
      ring
    change -Real.logb 2 I₀ - (slotInterference dWg dUser σSq δ' k t - I₀) / (Real.log 2 * I₀) = _
    rw [hdiff]
    simp only [smul_apply, smul_eq_mul, c, I₀]
    ring
  rw [hfun]
  exact (c • L).hasFDerivAt.const_add _

/-- At any `δ₀` with positive interference `I₀`, `-log₂(I_{k,t}(δ'))` and
`slotNegLogSurrogate` share the same Fréchet derivative at `δ₀`. -/
theorem hasFDerivAt_slotNegLog_eq {K T : ℕ} (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (k : Fin K) (t : Fin T) (hI₀ : 0 < slotInterference dWg dUser σSq δ₀ k t) :
    ∃ f' : (Fin K → Fin T → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun δ' => -Real.logb 2 (slotInterference dWg dUser σSq δ' k t)) f' δ₀ ∧
      HasFDerivAt (fun δ' => slotNegLogSurrogate dWg dUser σSq δ' δ₀ k t) f' δ₀ :=
  ⟨_, hasFDerivAt_slotNegLog dWg dUser σSq δ₀ k t hI₀,
    hasFDerivAt_slotNegLogSurrogate dWg dUser σSq δ₀ k t⟩

/-- Equality of `fderiv` at `δ₀` between `-log₂(I_{k,t}(δ'))` and `slotNegLogSurrogate`. -/
theorem fderiv_slotNegLog_eq {K T : ℕ} (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (k : Fin K) (t : Fin T) (hI₀ : 0 < slotInterference dWg dUser σSq δ₀ k t) :
    fderiv ℝ (fun δ' => -Real.logb 2 (slotInterference dWg dUser σSq δ' k t)) δ₀ =
      fderiv ℝ (fun δ' => slotNegLogSurrogate dWg dUser σSq δ' δ₀ k t) δ₀ := by
  obtain ⟨f', h1, h2⟩ := hasFDerivAt_slotNegLog_eq dWg dUser σSq δ₀ k t hI₀
  rw [h1.fderiv, h2.fderiv]

private noncomputable def slotTermDerivCLM {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (k : Fin K) (t : Fin T) : (Fin K → Fin T → ℝ) →L[ℝ] ℝ :=
  (1 / (T : ℝ)) •
    ((1 / (Real.log 2 * (slotInterference dWg dUser σSq δ₀ k t + 1))) •
        slotInterferenceCLM dWg dUser k t +
      (-(1 / (Real.log 2 * slotInterference dWg dUser σSq δ₀ k t))) •
        slotInterferenceCLM dWg dUser k t)

private lemma hasFDerivAt_slotTerm {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (k : Fin K) (t : Fin T) (hI₀ : 0 < slotInterference dWg dUser σSq δ₀ k t) :
    HasFDerivAt (fun δ' => slotTerm T dWg dUser σSq δ' k t)
      (slotTermDerivCLM T dWg dUser σSq δ₀ k t) δ₀ := by
  have hlog1 := (hasDerivAt_logb2_of_pos (by linarith)).comp_hasFDerivAt δ₀
    ((hasFDerivAt_slotInterference dWg dUser σSq δ₀ k t).add_const 1)
  have hsum := (hlog1.fun_add (hasFDerivAt_slotNegLog dWg dUser σSq δ₀ k t hI₀)).fun_const_smul
    (1 / (T : ℝ))
  have hnhds : ∀ᶠ δ' in 𝓝 δ₀, 0 < slotInterference dWg dUser σSq δ' k t :=
    (hasFDerivAt_slotInterference dWg dUser σSq δ₀ k t).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hI₀)
  refine hsum.congr_of_eventuallyEq (hnhds.mono fun δ' hI' => ?_)
  simp only [slotTerm_eq_log2_sub T dWg dUser σSq δ' k t hI', smul_eq_mul, sub_eq_add_neg,
    Function.comp_def]

private lemma hasFDerivAt_slotSurrogateTerm {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (k : Fin K) (t : Fin T) (hI₀ : 0 < slotInterference dWg dUser σSq δ₀ k t) :
    HasFDerivAt (fun δ' => slotSurrogateTerm T dWg dUser σSq δ' δ₀ k t)
      (slotTermDerivCLM T dWg dUser σSq δ₀ k t) δ₀ := by
  have hlog1 := (hasDerivAt_logb2_of_pos (by linarith)).comp_hasFDerivAt δ₀
    ((hasFDerivAt_slotInterference dWg dUser σSq δ₀ k t).add_const 1)
  exact (hlog1.fun_add (hasFDerivAt_slotNegLogSurrogate dWg dUser σSq δ₀ k t)).fun_const_smul
    (1 / (T : ℝ))

/-- At any `δ₀` with positive interference `I₀`, `slotTerm` and `slotSurrogateTerm` share the
same Fréchet derivative at `δ₀`. -/
theorem hasFDerivAt_slotSurrogateTerm_eq {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (k : Fin K) (t : Fin T) (hI₀ : 0 < slotInterference dWg dUser σSq δ₀ k t) :
    ∃ f' : (Fin K → Fin T → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun δ' => slotTerm T dWg dUser σSq δ' k t) f' δ₀ ∧
      HasFDerivAt (fun δ' => slotSurrogateTerm T dWg dUser σSq δ' δ₀ k t) f' δ₀ :=
  ⟨slotTermDerivCLM T dWg dUser σSq δ₀ k t,
    hasFDerivAt_slotTerm T dWg dUser σSq δ₀ k t hI₀,
    hasFDerivAt_slotSurrogateTerm T dWg dUser σSq δ₀ k t hI₀⟩

/-- Equality of `fderiv` at `δ₀` between `slotTerm` and `slotSurrogateTerm`. -/
theorem fderiv_slotSurrogateTerm_eq {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (k : Fin K) (t : Fin T) (hI₀ : 0 < slotInterference dWg dUser σSq δ₀ k t) :
    fderiv ℝ (fun δ' => slotTerm T dWg dUser σSq δ' k t) δ₀ =
      fderiv ℝ (fun δ' => slotSurrogateTerm T dWg dUser σSq δ' δ₀ k t) δ₀ := by
  obtain ⟨f', h1, h2⟩ := hasFDerivAt_slotSurrogateTerm_eq T dWg dUser σSq δ₀ k t hI₀
  rw [h1.fderiv, h2.fderiv]

/-- At any `δ₀` with positive interference, `slotSumObj` and `slotSumSurrogateObj` share the
same Fréchet derivative at `δ₀`. -/
theorem hasFDerivAt_slotSumSurrogateObj_eq {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (hI₀ : ∀ k t, 0 < slotInterference dWg dUser σSq δ₀ k t) :
    ∃ f' : (Fin K → Fin T → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun δ' => slotSumObj T dWg dUser σSq δ') f' δ₀ ∧
      HasFDerivAt (fun δ' => slotSumSurrogateObj T dWg dUser σSq δ' δ₀) f' δ₀ :=
  ⟨∑ k : Fin K, ∑ t : Fin T, slotTermDerivCLM T dWg dUser σSq δ₀ k t,
    by simpa only [slotSumObj_def, ← slotTerm_def] using HasFDerivAt.fun_sum fun k _ =>
      HasFDerivAt.fun_sum fun t _ => hasFDerivAt_slotTerm T dWg dUser σSq δ₀ k t (hI₀ k t),
    by simpa only [slotSumSurrogateObj_def] using HasFDerivAt.fun_sum fun k _ =>
      HasFDerivAt.fun_sum fun t _ =>
        hasFDerivAt_slotSurrogateTerm T dWg dUser σSq δ₀ k t (hI₀ k t)⟩

/-- Equality of `fderiv` at `δ₀` between `slotSumObj` and `slotSumSurrogateObj`. -/
theorem fderiv_slotSumSurrogateObj_eq {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ : Fin K → Fin T → ℝ)
    (hI₀ : ∀ k t, 0 < slotInterference dWg dUser σSq δ₀ k t) :
    fderiv ℝ (fun δ' => slotSumObj T dWg dUser σSq δ') δ₀ =
      fderiv ℝ (fun δ' => slotSumSurrogateObj T dWg dUser σSq δ' δ₀) δ₀ := by
  obtain ⟨f', h1, h2⟩ := hasFDerivAt_slotSumSurrogateObj_eq T dWg dUser σSq δ₀ hI₀
  rw [h1.fderiv, h2.fderiv]

/-- At any `δ₀` with positive assigned-slot interference, `slotAssignedObj` and
`slotAssignedSurrogateObj` share the same Fréchet derivative at `δ₀`. -/
theorem hasFDerivAt_slotAssignedSurrogateObj_eq {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T) (δ₀ : Fin K → Fin T → ℝ)
    (hI₀ : ∀ k, 0 < slotInterference dWg dUser σSq δ₀ k (slotOf k)) :
    ∃ f' : (Fin K → Fin T → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun δ' => slotAssignedObj T dWg dUser σSq slotOf δ') f' δ₀ ∧
      HasFDerivAt (fun δ' => slotAssignedSurrogateObj T dWg dUser σSq slotOf δ' δ₀) f' δ₀ :=
  ⟨∑ k : Fin K, slotTermDerivCLM T dWg dUser σSq δ₀ k (slotOf k),
    by simpa only [slotAssignedObj_def, ← slotTerm_def] using HasFDerivAt.fun_sum fun k _ =>
      hasFDerivAt_slotTerm T dWg dUser σSq δ₀ k (slotOf k) (hI₀ k),
    by simpa only [slotAssignedSurrogateObj_def] using HasFDerivAt.fun_sum fun k _ =>
      hasFDerivAt_slotSurrogateTerm T dWg dUser σSq δ₀ k (slotOf k) (hI₀ k)⟩

/-- Equality of `fderiv` at `δ₀` between `slotAssignedObj` and `slotAssignedSurrogateObj`. -/
theorem fderiv_slotAssignedSurrogateObj_eq {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T) (δ₀ : Fin K → Fin T → ℝ)
    (hI₀ : ∀ k, 0 < slotInterference dWg dUser σSq δ₀ k (slotOf k)) :
    fderiv ℝ (fun δ' => slotAssignedObj T dWg dUser σSq slotOf δ') δ₀ =
      fderiv ℝ (fun δ' => slotAssignedSurrogateObj T dWg dUser σSq slotOf δ' δ₀) δ₀ := by
  obtain ⟨f', h1, h2⟩ := hasFDerivAt_slotAssignedSurrogateObj_eq T dWg dUser σSq slotOf δ₀ hI₀
  rw [h1.fderiv, h2.fderiv]

/-! ### Monotonic Ascent of In-Slot Selection SCA -/

/-- Monotonic ascent of `slotSumObj` over `IsRelaxedSlotAssign K M T` when `δ₁` achieves a
surrogate objective at least as large as `δ₀`. -/
theorem slotSumObj_mono_of_surrogate_ge {K M : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ δ₁ : Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k)
    (hδ₀ : IsRelaxedSlotAssign K M T δ₀) (hδ₁ : IsRelaxedSlotAssign K M T δ₁)
    (hstep : slotSumSurrogateObj T dWg dUser σSq δ₀ δ₀ ≤
      slotSumSurrogateObj T dWg dUser σSq δ₁ δ₀) :
    slotSumObj T dWg dUser σSq δ₀ ≤ slotSumObj T dWg dUser σSq δ₁ := by
  have hI₀ : ∀ k t, 0 < slotInterference dWg dUser σSq δ₀ k t := fun k t =>
    slotInterference_pos_of_relaxed hδ₀ k t (hdWg k) hσ (fun i hik => hdUser i k hik)
  have hI₁ : ∀ k t, 0 < slotInterference dWg dUser σSq δ₁ k t := fun k t =>
    slotInterference_pos_of_relaxed hδ₁ k t (hdWg k) hσ (fun i hik => hdUser i k hik)
  exact (slotSumSurrogateObj_self T dWg dUser σSq δ₀ hI₀).symm.trans_le
    (hstep.trans (slotSumSurrogateObj_le T dWg dUser σSq δ₁ δ₀ hI₀ hI₁))

/-- Monotonic ascent of `slotSumObj` when `δ₁` maximizes the concave summed surrogate subproblem
over `IsRelaxedSlotAssign K M T` around feasible `δ₀`. -/
theorem slotSumObj_mono_of_surrogate_max {K M : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δ₀ δ₁ : Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k)
    (hδ₀ : IsRelaxedSlotAssign K M T δ₀) (hδ₁ : IsRelaxedSlotAssign K M T δ₁)
    (hmax : ∀ η, IsRelaxedSlotAssign K M T η →
      slotSumSurrogateObj T dWg dUser σSq η δ₀ ≤ slotSumSurrogateObj T dWg dUser σSq δ₁ δ₀) :
    slotSumObj T dWg dUser σSq δ₀ ≤ slotSumObj T dWg dUser σSq δ₁ :=
  slotSumObj_mono_of_surrogate_ge T dWg dUser σSq δ₀ δ₁ hdWg hσ hdUser hδ₀ hδ₁ (hmax δ₀ hδ₀)

/-- Monotonic ascent of `slotAssignedObj` over `IsRelaxedSlotAssign K M T` when `δ₁` achieves a
surrogate objective at least as large as `δ₀`. -/
theorem slotAssignedObj_mono_of_surrogate_ge {K M : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T)
    (δ₀ δ₁ : Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k)
    (hδ₀ : IsRelaxedSlotAssign K M T δ₀) (hδ₁ : IsRelaxedSlotAssign K M T δ₁)
    (hstep : slotAssignedSurrogateObj T dWg dUser σSq slotOf δ₀ δ₀ ≤
      slotAssignedSurrogateObj T dWg dUser σSq slotOf δ₁ δ₀) :
    slotAssignedObj T dWg dUser σSq slotOf δ₀ ≤
      slotAssignedObj T dWg dUser σSq slotOf δ₁ := by
  have hI₀ : ∀ k, 0 < slotInterference dWg dUser σSq δ₀ k (slotOf k) := fun k =>
    slotInterference_pos_of_relaxed hδ₀ k (slotOf k) (hdWg k) hσ (fun i hik => hdUser i k hik)
  have hI₁ : ∀ k, 0 < slotInterference dWg dUser σSq δ₁ k (slotOf k) := fun k =>
    slotInterference_pos_of_relaxed hδ₁ k (slotOf k) (hdWg k) hσ (fun i hik => hdUser i k hik)
  exact (slotAssignedSurrogateObj_self T dWg dUser σSq slotOf δ₀ hI₀).symm.trans_le
    (hstep.trans (slotAssignedSurrogateObj_le T dWg dUser σSq slotOf δ₁ δ₀ hI₀ hI₁))

/-- Monotonic ascent of `slotAssignedObj` when `δ₁` maximizes the concave assigned-slot surrogate
subproblem over `IsRelaxedSlotAssign K M T` around feasible `δ₀`. -/
theorem slotAssignedObj_mono_of_surrogate_max {K M : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T)
    (δ₀ δ₁ : Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k)
    (hδ₀ : IsRelaxedSlotAssign K M T δ₀) (hδ₁ : IsRelaxedSlotAssign K M T δ₁)
    (hmax : ∀ η, IsRelaxedSlotAssign K M T η →
      slotAssignedSurrogateObj T dWg dUser σSq slotOf η δ₀ ≤
        slotAssignedSurrogateObj T dWg dUser σSq slotOf δ₁ δ₀) :
    slotAssignedObj T dWg dUser σSq slotOf δ₀ ≤
      slotAssignedObj T dWg dUser σSq slotOf δ₁ :=
  slotAssignedObj_mono_of_surrogate_ge T dWg dUser σSq slotOf δ₀ δ₁ hdWg hσ hdUser hδ₀ hδ₁
    (hmax δ₀ hδ₀)

/-- Along any sequence of feasible SCA iterates improving the summed surrogate, `slotSumObj` is
monotonically non-decreasing. -/
theorem slotSumObj_sca_monotone {K M : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δSeq : ℕ → Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k)
    (hfeas : ∀ n, IsRelaxedSlotAssign K M T (δSeq n))
    (hstep : ∀ n, slotSumSurrogateObj T dWg dUser σSq (δSeq n) (δSeq n) ≤
      slotSumSurrogateObj T dWg dUser σSq (δSeq (n + 1)) (δSeq n)) :
    Monotone (fun n => slotSumObj T dWg dUser σSq (δSeq n)) :=
  monotone_nat_of_le_succ fun n =>
    slotSumObj_mono_of_surrogate_ge T dWg dUser σSq (δSeq n) (δSeq (n + 1))
      hdWg hσ hdUser (hfeas n) (hfeas (n + 1)) (hstep n)

/-- Along any sequence of feasible SCA iterates improving the assigned-slot surrogate,
`slotAssignedObj` is monotonically non-decreasing. -/
theorem slotAssignedObj_sca_monotone {K M : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T)
    (δSeq : ℕ → Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k)
    (hfeas : ∀ n, IsRelaxedSlotAssign K M T (δSeq n))
    (hstep : ∀ n, slotAssignedSurrogateObj T dWg dUser σSq slotOf (δSeq n) (δSeq n) ≤
      slotAssignedSurrogateObj T dWg dUser σSq slotOf (δSeq (n + 1)) (δSeq n)) :
    Monotone (fun n => slotAssignedObj T dWg dUser σSq slotOf (δSeq n)) :=
  monotone_nat_of_le_succ fun n =>
    slotAssignedObj_mono_of_surrogate_ge T dWg dUser σSq slotOf (δSeq n) (δSeq (n + 1))
      hdWg hσ hdUser (hfeas n) (hfeas (n + 1)) (hstep n)

/-- Whenever `K = T * M` with `0 < T`, rounding any SCA iterate `δSeq n` via
`inSlotSelectionAlg K M T` yields a feasible binary slot assignment. -/
theorem isBinarySlotAssign_inSlotSelectionAlg_of_sca {K M T : ℕ} (hK : K = T * M)
    (hT : 0 < T) (δSeq : ℕ → Fin K → Fin T → ℝ) (n : ℕ) :
    IsBinarySlotAssign K M T (inSlotSelectionAlg K M T (δSeq n)) :=
  isBinarySlotAssign_inSlotSelectionAlg hK hT (δSeq n)

/-- Uniform upper bound on `slotSumObj` over nonnegative slot-selection matrices. -/
theorem slotSumObj_bddAbove {K M : ℕ} (T : ℕ) (hT : 0 < T) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq)
    (hdUser : ∀ i k, i ≠ k → 0 < dUser i k) :
    ∃ B : ℝ, ∀ δ' : Fin K → Fin T → ℝ, IsRelaxedSlotAssign K M T δ' →
      slotSumObj T dWg dUser σSq δ' ≤ B := by
  refine ⟨∑ k : Fin K, ∑ _t : Fin T, (1 / (T : ℝ)) * Real.logb 2 (1 + 1 / ((dWg k) ^ 2 * σSq)),
    fun δ' hδ' => ?_⟩
  rw [slotSumObj_def]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun t _ => ?_
  rw [slotRateTerm_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hI_min : (dWg k) ^ 2 * σSq ≤ slotInterference dWg dUser σSq δ' k t := by
    rw [slotInterference_def]
    have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase k, δ' i t / (dUser i k) ^ 2 :=
      Finset.sum_nonneg fun i hi => div_nonneg (relaxedSlot_nonneg hδ' i t) (sq_nonneg _)
    nlinarith [sq_pos_of_pos (hdWg k)]
  have hmin_pos : 0 < (dWg k) ^ 2 * σSq := mul_pos (sq_pos_of_pos (hdWg k)) hσ
  have hI_pos := slotInterference_pos_of_relaxed hδ' k t (hdWg k) hσ (fun i hik => hdUser i k hik)
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  linarith [one_div_le_one_div_of_le hmin_pos hI_min]

/-- Uniform upper bound on `slotAssignedObj` over relaxed slot-selection matrices. -/
theorem slotAssignedObj_bddAbove {K M : ℕ} (T : ℕ) (hT : 0 < T) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k) :
    ∃ B : ℝ, ∀ δ' : Fin K → Fin T → ℝ, IsRelaxedSlotAssign K M T δ' →
      slotAssignedObj T dWg dUser σSq slotOf δ' ≤ B := by
  refine ⟨∑ k : Fin K, (1 / (T : ℝ)) * Real.logb 2 (1 + 1 / ((dWg k) ^ 2 * σSq)),
    fun δ' hδ' => ?_⟩
  rw [slotAssignedObj_def]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [slotRateTerm_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hI_min : (dWg k) ^ 2 * σSq ≤ slotInterference dWg dUser σSq δ' k (slotOf k) := by
    rw [slotInterference_def]
    have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase k, δ' i (slotOf k) / (dUser i k) ^ 2 :=
      Finset.sum_nonneg fun i hi => div_nonneg (relaxedSlot_nonneg hδ' i (slotOf k)) (sq_nonneg _)
    nlinarith [sq_pos_of_pos (hdWg k)]
  have hmin_pos : 0 < (dWg k) ^ 2 * σSq := mul_pos (sq_pos_of_pos (hdWg k)) hσ
  have hI_pos := slotInterference_pos_of_relaxed hδ' k (slotOf k) (hdWg k) hσ
    (fun i hik => hdUser i k hik)
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  linarith [one_div_le_one_div_of_le hmin_pos hI_min]

/-- Convergence of the in-slot selection SCA sequence for `slotSumObj` to a finite limit. -/
theorem slotSumObj_sca_converges {K M : ℕ} (T : ℕ) (hT : 0 < T) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δSeq : ℕ → Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k)
    (hfeas : ∀ n, IsRelaxedSlotAssign K M T (δSeq n))
    (hstep : ∀ n, slotSumSurrogateObj T dWg dUser σSq (δSeq n) (δSeq n) ≤
      slotSumSurrogateObj T dWg dUser σSq (δSeq (n + 1)) (δSeq n)) :
    ∃ L : ℝ, Filter.Tendsto (fun n => slotSumObj T dWg dUser σSq (δSeq n))
      Filter.atTop (nhds L) := by
  have hmono := slotSumObj_sca_monotone T dWg dUser σSq δSeq hdWg hσ hdUser hfeas hstep
  obtain ⟨B, hB⟩ := slotSumObj_bddAbove (M := M) T hT dWg dUser σSq hdWg hσ hdUser
  exact ⟨_, tendsto_atTop_ciSup hmono ⟨B, by rintro _ ⟨n, rfl⟩; exact hB (δSeq n) (hfeas n)⟩⟩

/-- Convergence of the in-slot selection SCA sequence for `slotAssignedObj` to a finite limit. -/
theorem slotAssignedObj_sca_converges {K M : ℕ} (T : ℕ) (hT : 0 < T) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T)
    (δSeq : ℕ → Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k)
    (hfeas : ∀ n, IsRelaxedSlotAssign K M T (δSeq n))
    (hstep : ∀ n, slotAssignedSurrogateObj T dWg dUser σSq slotOf (δSeq n) (δSeq n) ≤
      slotAssignedSurrogateObj T dWg dUser σSq slotOf (δSeq (n + 1)) (δSeq n)) :
    ∃ L : ℝ, Filter.Tendsto (fun n => slotAssignedObj T dWg dUser σSq slotOf (δSeq n))
      Filter.atTop (nhds L) := by
  have hmono := slotAssignedObj_sca_monotone T dWg dUser σSq slotOf δSeq hdWg hσ hdUser hfeas hstep
  obtain ⟨B, hB⟩ := slotAssignedObj_bddAbove (M := M) T hT dWg dUser σSq slotOf hdWg hσ hdUser
  exact ⟨_, tendsto_atTop_ciSup hmono ⟨B, by rintro _ ⟨n, rfl⟩; exact hB (δSeq n) (hfeas n)⟩⟩

/-! ### Compactness and Stationary-Point Convergence of In-Slot Selection SCA -/

/-- Closedness of the continuous relaxed slot-assignment polytope `IsRelaxedSlotAssign K M T`. -/
theorem isClosed_isRelaxedSlotAssign (K M T : ℕ) :
    IsClosed {δ' : Fin K → Fin T → ℝ | IsRelaxedSlotAssign K M T δ'} := by
  have hEq : {δ' : Fin K → Fin T → ℝ | IsRelaxedSlotAssign K M T δ'} =
      (⋂ (k : Fin K) (t : Fin T), {δ' | 0 ≤ δ' k t} ∩ {δ' | δ' k t ≤ 1}) ∩
      (⋂ k : Fin K, {δ' | ∑ t : Fin T, δ' k t = 1}) ∩
      (⋂ t : Fin T, {δ' | ∑ k : Fin K, δ' k t = (M : ℝ)}) := by
    ext δ'
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      isRelaxedSlotAssign_iff_bipartite, isRelaxedBipartiteAssign_def]
    tauto
  have hcoord : ∀ (k : Fin K) (t : Fin T),
      Continuous (fun δ' : Fin K → Fin T → ℝ => δ' k t) := fun k t =>
    Continuous.comp (g := fun f : Fin T → ℝ => f t)
      (f := fun δ' : Fin K → Fin T → ℝ => δ' k) (continuous_apply t) (continuous_apply k)
  rw [hEq]
  refine ((isClosed_iInter fun k => isClosed_iInter fun t => ?_).inter
      (isClosed_iInter fun k => ?_)).inter (isClosed_iInter fun t => ?_)
  · exact (isClosed_le continuous_const (hcoord k t)).inter
      (isClosed_le (hcoord k t) continuous_const)
  · exact isClosed_eq (continuous_finsetSum _ fun t _ => hcoord k t) continuous_const
  · exact isClosed_eq (continuous_finsetSum _ fun k _ => hcoord k t) continuous_const

/-- Compactness of the continuous relaxed slot-assignment polytope `IsRelaxedSlotAssign K M T`. -/
theorem isCompact_isRelaxedSlotAssign (K M T : ℕ) :
    IsCompact {δ' : Fin K → Fin T → ℝ | IsRelaxedSlotAssign K M T δ'} := by
  have hbox : IsCompact
      (Set.univ.pi fun _ : Fin K => Set.univ.pi fun _ : Fin T => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_isRelaxedSlotAssign K M T) fun δ' hδ' k _ t _ => ?_
  exact ((isRelaxedBipartiteAssign_def K T M δ').mp
    ((isRelaxedSlotAssign_iff_bipartite K M T δ').mp hδ')).1 k t

private lemma continuousAt_finsetSum {α β : Type*} [TopologicalSpace α]
    (s : Finset β) {f : β → α → ℝ} {a : α} (hf : ∀ b ∈ s, ContinuousAt (f b) a) :
    ContinuousAt (fun x => ∑ b ∈ s, f b x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert b s hb ih =>
    have hfun : (fun x => ∑ c ∈ insert b s, f c x) =
        fun x => f b x + ∑ c ∈ s, f c x := by
      ext x; exact Finset.sum_insert hb
    rw [hfun]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc => hf c (Finset.mem_insert_of_mem hc))

private lemma fderiv_nonpos_of_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hconv : Convex ℝ C) {f : E → ℝ} {f' : E →L[ℝ] ℝ}
    {x₀ : E} (hx₀ : x₀ ∈ C) (hf_deriv : HasFDerivAt f f' x₀)
    (hmax : ∀ y ∈ C, f y ≤ f x₀) {y : E} (hy : y ∈ C) :
    f' (y - x₀) ≤ 0 := by
  have hline : HasDerivAt (fun s : ℝ => f (x₀ + s • (y - x₀))) (f' (y - x₀)) 0 := by
    have haff : HasDerivAt (fun s : ℝ => x₀ + s • (y - x₀)) (y - x₀) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x₀)).const_add x₀
    have hf₀ : HasFDerivAt f f' (x₀ + (0 : ℝ) • (y - x₀)) := by
      simpa using hf_deriv
    exact hf₀.comp_hasDerivAt (0 : ℝ) haff
  have hle_zero : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      s⁻¹ * (f (x₀ + s • (y - x₀)) - f x₀) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hmem : x₀ + s • (y - x₀) ∈ C := by
      have heq : x₀ + s • (y - x₀) = (1 - s) • x₀ + s • y := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [heq]
      exact hconv hx₀ hy (by linarith [hs.2]) hs.1.le (by ring)
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.1.le) (sub_nonpos.mpr (hmax _ hmem))
  have htend : Filter.Tendsto (fun s : ℝ => s⁻¹ * (f (x₀ + s • (y - x₀)) - f x₀))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f' (y - x₀))) := by
    have hslope := hline.tendsto_slope_zero_right
    simpa [slope_def_module, smul_eq_mul] using hslope
  exact le_of_tendsto htend hle_zero

private lemma continuous_slotInterference {K T : ℕ} (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (k : Fin K) (t : Fin T) :
    Continuous (fun δ' : Fin K → Fin T → ℝ => slotInterference dWg dUser σSq δ' k t) := by
  simp only [slotInterference_def]
  refine continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun i _ => ?_))
  exact (Continuous.comp (g := fun f : Fin T → ℝ => f t)
    (f := fun δ' : Fin K → Fin T → ℝ => δ' i) (continuous_apply t) (continuous_apply i)).div_const _

private lemma continuousAt_slotSurrogateTerm_pair {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (k : Fin K) (t : Fin T)
    {p₀ : (Fin K → Fin T → ℝ) × (Fin K → Fin T → ℝ)}
    (hI₁ : 0 < slotInterference dWg dUser σSq p₀.1 k t)
    (hI₂ : 0 < slotInterference dWg dUser σSq p₀.2 k t) :
    ContinuousAt
      (fun p : (Fin K → Fin T → ℝ) × (Fin K → Fin T → ℝ) =>
        slotSurrogateTerm T dWg dUser σSq p.1 p.2 k t) p₀ := by
  have hcontI1 : Continuous
      (fun p : (Fin K → Fin T → ℝ) × (Fin K → Fin T → ℝ) =>
        slotInterference dWg dUser σSq p.1 k t) :=
    (continuous_slotInterference dWg dUser σSq k t).comp continuous_fst
  have hcontI2 : Continuous
      (fun p : (Fin K → Fin T → ℝ) × (Fin K → Fin T → ℝ) =>
        slotInterference dWg dUser σSq p.2 k t) :=
    (continuous_slotInterference dWg dUser σSq k t).comp continuous_snd
  have hlog1 : ContinuousAt
      (fun p : (Fin K → Fin T → ℝ) × (Fin K → Fin T → ℝ) =>
        Real.logb 2 (slotInterference dWg dUser σSq p.1 k t + 1)) p₀ := by
    have hpos1 : slotInterference dWg dUser σSq p₀.1 k t + 1 ≠ 0 := by linarith
    have harg : Filter.Tendsto
        (fun p : (Fin K → Fin T → ℝ) × (Fin K → Fin T → ℝ) =>
          slotInterference dWg dUser σSq p.1 k t + 1)
        (nhds p₀) (nhds (slotInterference dWg dUser σSq p₀.1 k t + 1)) :=
      (hcontI1.add continuous_const).continuousAt.tendsto
    have hlog := (Real.continuousAt_log hpos1).tendsto.comp harg
    exact (hlog.div_const (Real.log 2))
  have hlog2 : ContinuousAt
      (fun p : (Fin K → Fin T → ℝ) × (Fin K → Fin T → ℝ) =>
        -Real.logb 2 (slotInterference dWg dUser σSq p.2 k t)) p₀ := by
    have hlog := (Real.continuousAt_log hI₂.ne').tendsto.comp hcontI2.continuousAt.tendsto
    exact (hlog.div_const (Real.log 2)).neg
  have hlin : ContinuousAt
      (fun p : (Fin K → Fin T → ℝ) × (Fin K → Fin T → ℝ) =>
        ∑ i ∈ Finset.univ.erase k,
          (dWg k) ^ 2 / (Real.log 2 * slotInterference dWg dUser σSq p.2 k t * (dUser i k) ^ 2) *
            (p.1 i t - p.2 i t)) p₀ := by
    refine continuousAt_finsetSum _ fun i _ => ?_
    have hden_cont : Continuous
        (fun p : (Fin K → Fin T → ℝ) × (Fin K → Fin T → ℝ) =>
          Real.log 2 * slotInterference dWg dUser σSq p.2 k t * (dUser i k) ^ 2) :=
      (continuous_const.mul hcontI2).mul continuous_const
    have hcoord_i : Continuous (fun δ' : Fin K → Fin T → ℝ => δ' i t) :=
      Continuous.comp (g := fun f : Fin T → ℝ => f t)
        (f := fun δ' : Fin K → Fin T → ℝ => δ' i) (continuous_apply t) (continuous_apply i)
    have hdiff_cont : Continuous
        (fun p : (Fin K → Fin T → ℝ) × (Fin K → Fin T → ℝ) => p.1 i t - p.2 i t) :=
      (hcoord_i.comp continuous_fst).sub (hcoord_i.comp continuous_snd)
    by_cases hd0 : dUser i k = 0
    · have hzero : (fun p : (Fin K → Fin T → ℝ) × (Fin K → Fin T → ℝ) =>
          (dWg k) ^ 2 / (Real.log 2 * slotInterference dWg dUser σSq p.2 k t * (dUser i k) ^ 2) *
            (p.1 i t - p.2 i t)) = fun _ => 0 := by
        ext p; simp [hd0]
      rw [hzero]
      exact continuousAt_const
    · have hden_ne : Real.log 2 * slotInterference dWg dUser σSq p₀.2 k t * (dUser i k) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Real.log_pos one_lt_two).ne' hI₂.ne') (pow_ne_zero 2 hd0)
      exact (continuousAt_const.div hden_cont.continuousAt hden_ne).mul hdiff_cont.continuousAt
  have hsurr : (fun p : (Fin K → Fin T → ℝ) × (Fin K → Fin T → ℝ) =>
        slotSurrogateTerm T dWg dUser σSq p.1 p.2 k t) =
      fun p => (1 / (T : ℝ)) *
        (Real.logb 2 (slotInterference dWg dUser σSq p.1 k t + 1) +
          (-Real.logb 2 (slotInterference dWg dUser σSq p.2 k t) -
            ∑ i ∈ Finset.univ.erase k,
              (dWg k) ^ 2 /
                (Real.log 2 * slotInterference dWg dUser σSq p.2 k t * (dUser i k) ^ 2) *
                (p.1 i t - p.2 i t))) := by
    ext p
    rw [slotSurrogateTerm_def, slotNegLogSurrogate_def]
  rw [hsurr]
  exact continuousAt_const.mul (hlog1.add (hlog2.sub hlin))

private lemma continuousAt_slotRateTerm_comp {K : ℕ} (T : ℕ) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (k : Fin K) (t : Fin T)
    {δ₀ : Fin K → Fin T → ℝ} (hI₀ : 0 < slotInterference dWg dUser σSq δ₀ k t) :
    ContinuousAt
      (fun δ' : Fin K → Fin T → ℝ =>
        slotRateTerm T (slotInterference dWg dUser σSq δ' k t)) δ₀ := by
  have hcontI := continuous_slotInterference dWg dUser σSq k t
  have hpos : 1 + 1 / slotInterference dWg dUser σSq δ₀ k t ≠ 0 := by positivity
  have harg : ContinuousAt
      (fun δ' : Fin K → Fin T → ℝ => 1 + 1 / slotInterference dWg dUser σSq δ' k t) δ₀ :=
    continuousAt_const.add (continuousAt_const.div hcontI.continuousAt hI₀.ne')
  have hlog : ContinuousAt
      (fun δ' : Fin K → Fin T → ℝ =>
        Real.logb 2 (1 + 1 / slotInterference dWg dUser σSq δ' k t)) δ₀ :=
    ((Real.continuousAt_log hpos).tendsto.comp harg.tendsto).div_const (Real.log 2)
  have hfun : (fun δ' : Fin K → Fin T → ℝ =>
        slotRateTerm T (slotInterference dWg dUser σSq δ' k t)) =
      fun δ' => (1 / (T : ℝ)) * Real.logb 2 (1 + 1 / slotInterference dWg dUser σSq δ' k t) := by
    ext δ'; rw [slotRateTerm_def]
  rw [hfun]
  exact continuousAt_const.mul hlog

/-- Stationary-point convergence of Algorithm 2 (`slotSumObj` SCA): when each iterate `δSeq (n+1)`
maximizes `slotSumSurrogateObj · (δSeq n)` over the compact relaxed polytope
`IsRelaxedSlotAssign K M T`, `(1)` `slotSumObj` ascends monotonically to a finite limit `L`,
`(2)` `δSeq` admits at least one convergent subsequence with limit point `δ*` in the polytope, and
`(3)` every cluster/limit point `δ*` of `δSeq` maximizes `slotSumSurrogateObj · δ*` on the polytope
and satisfies the first-order stationarity inequality
`∀ η, IsRelaxedSlotAssign K M T η → fderiv ℝ (slotSumObj ...) δ* (η - δ*) ≤ 0`. -/
theorem slotSumObj_sca_stationary_limit {K M : ℕ} (T : ℕ) (hT : 0 < T) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (δSeq : ℕ → Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k)
    (hfeas : ∀ n, IsRelaxedSlotAssign K M T (δSeq n))
    (hmax : ∀ n η, IsRelaxedSlotAssign K M T η →
      slotSumSurrogateObj T dWg dUser σSq η (δSeq n) ≤
        slotSumSurrogateObj T dWg dUser σSq (δSeq (n + 1)) (δSeq n)) :
    Monotone (fun n => slotSumObj T dWg dUser σSq (δSeq n)) ∧
    (∃ L : ℝ, Filter.Tendsto (fun n => slotSumObj T dWg dUser σSq (δSeq n))
      Filter.atTop (nhds L) ∧
      (∃ δStar : Fin K → Fin T → ℝ, IsRelaxedSlotAssign K M T δStar ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Filter.Tendsto (δSeq ∘ φ) Filter.atTop (nhds δStar)) ∧
      ∀ δStar : Fin K → Fin T → ℝ, MapClusterPt δStar Filter.atTop δSeq →
        IsRelaxedSlotAssign K M T δStar ∧
        slotSumObj T dWg dUser σSq δStar = L ∧
        (∀ η, IsRelaxedSlotAssign K M T η →
          slotSumSurrogateObj T dWg dUser σSq η δStar ≤
            slotSumSurrogateObj T dWg dUser σSq δStar δStar) ∧
        (∀ η, IsRelaxedSlotAssign K M T η →
          fderiv ℝ (fun δ' => slotSumObj T dWg dUser σSq δ') δStar (η - δStar) ≤ 0)) := by
  have hstep : ∀ n, slotSumSurrogateObj T dWg dUser σSq (δSeq n) (δSeq n) ≤
      slotSumSurrogateObj T dWg dUser σSq (δSeq (n + 1)) (δSeq n) :=
    fun n => hmax n (δSeq n) (hfeas n)
  have hmono := slotSumObj_sca_monotone T dWg dUser σSq δSeq hdWg hσ hdUser hfeas hstep
  obtain ⟨L, hL⟩ := slotSumObj_sca_converges T hT dWg dUser σSq δSeq hdWg hσ hdUser hfeas hstep
  have hcomp := isCompact_isRelaxedSlotAssign K M T
  have hsubseq : ∃ δStar ∈ {δ' | IsRelaxedSlotAssign K M T δ'},
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (δSeq ∘ φ) Filter.atTop (nhds δStar) :=
    hcomp.tendsto_subseq hfeas
  refine ⟨hmono, L, hL, ?_, ?_⟩
  · obtain ⟨δStar, hδStar, φ, hφ, htend⟩ := hsubseq
    exact ⟨δStar, hδStar, φ, hφ, htend⟩
  · intro δStar hcl
    have hδStar : IsRelaxedSlotAssign K M T δStar :=
      (isClosed_isRelaxedSlotAssign K M T).mem_of_mapClusterPt hcl
        (Filter.Eventually.of_forall hfeas)
    obtain ⟨φ, hφ_mono, hφ_tend⟩ :
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (δSeq ∘ φ) Filter.atTop (nhds δStar) :=
      hcl.tendsto_subseq
    have hIStar : ∀ k t, 0 < slotInterference dWg dUser σSq δStar k t := fun k t =>
      slotInterference_pos_of_relaxed hδStar k t (hdWg k) hσ (fun i hik => hdUser i k hik)
    have hcont_obj : ContinuousAt (fun δ' => slotSumObj T dWg dUser σSq δ') δStar := by
      simp only [slotSumObj_def]
      exact continuousAt_finsetSum _ fun k _ => continuousAt_finsetSum _ fun t _ =>
        continuousAt_slotRateTerm_comp T dWg dUser σSq k t (hIStar k t)
    have hobj_subseq :
        Filter.Tendsto (fun m => slotSumObj T dWg dUser σSq (δSeq (φ m)))
          Filter.atTop (nhds (slotSumObj T dWg dUser σSq δStar)) :=
      hcont_obj.tendsto.comp hφ_tend
    have hobj_L :
        Filter.Tendsto (fun m => slotSumObj T dWg dUser σSq (δSeq (φ m)))
          Filter.atTop (nhds L) :=
      hL.comp hφ_mono.tendsto_atTop
    have hval_eq : slotSumObj T dWg dUser σSq δStar = L :=
      tendsto_nhds_unique hobj_subseq hobj_L
    have hsurr_max : ∀ η, IsRelaxedSlotAssign K M T η →
        slotSumSurrogateObj T dWg dUser σSq η δStar ≤
          slotSumSurrogateObj T dWg dUser σSq δStar δStar := by
      intro η hη
      have hIη : ∀ k t, 0 < slotInterference dWg dUser σSq η k t := fun k t =>
        slotInterference_pos_of_relaxed hη k t (hdWg k) hσ (fun i hik => hdUser i k hik)
      have hcont_η : ContinuousAt
          (fun δ' => slotSumSurrogateObj T dWg dUser σSq η δ') δStar := by
        simp only [slotSumSurrogateObj_def]
        refine continuousAt_finsetSum _ fun k _ => continuousAt_finsetSum _ fun t _ => ?_
        have hc := continuousAt_slotSurrogateTerm_pair (p₀ := (η, δStar)) T dWg dUser σSq k t
          (hIη k t) (hIStar k t)
        exact hc.comp (continuousAt_const.prodMk continuousAt_id)
      have htend_lhs :
          Filter.Tendsto (fun m => slotSumSurrogateObj T dWg dUser σSq η (δSeq (φ m)))
            Filter.atTop (nhds (slotSumSurrogateObj T dWg dUser σSq η δStar)) :=
        hcont_η.tendsto.comp hφ_tend
      have htend_rhs :
          Filter.Tendsto (fun m => slotSumObj T dWg dUser σSq (δSeq (φ m + 1)))
            Filter.atTop (nhds L) :=
        hL.comp ((Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      have hle_m : ∀ m, slotSumSurrogateObj T dWg dUser σSq η (δSeq (φ m)) ≤
          slotSumObj T dWg dUser σSq (δSeq (φ m + 1)) := fun m => by
        have hIm : ∀ k t, 0 < slotInterference dWg dUser σSq (δSeq (φ m)) k t := fun k t =>
          slotInterference_pos_of_relaxed (hfeas (φ m)) k t (hdWg k) hσ
            (fun i hik => hdUser i k hik)
        have hIm1 : ∀ k t, 0 < slotInterference dWg dUser σSq (δSeq (φ m + 1)) k t := fun k t =>
          slotInterference_pos_of_relaxed (hfeas (φ m + 1)) k t (hdWg k) hσ
            (fun i hik => hdUser i k hik)
        exact (hmax (φ m) η hη).trans
          (slotSumSurrogateObj_le T dWg dUser σSq (δSeq (φ m + 1)) (δSeq (φ m)) hIm hIm1)
      have hlim_le : slotSumSurrogateObj T dWg dUser σSq η δStar ≤ L :=
        le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hle_m)
      rwa [← hval_eq, ← slotSumSurrogateObj_self T dWg dUser σSq δStar hIStar] at hlim_le
    refine ⟨hδStar, hval_eq, hsurr_max, fun η hη => ?_⟩
    obtain ⟨f', hf_obj, hf_surr⟩ := hasFDerivAt_slotSumSurrogateObj_eq T dWg dUser σSq δStar hIStar
    rw [hf_obj.fderiv]
    exact fderiv_nonpos_of_max (convex_isRelaxedSlotAssign K M T) hδStar
      hf_surr (fun y hy => hsurr_max y hy) hη

/-- Stationary-point convergence of `slotAssignedObj` SCA: when each iterate `δSeq (n+1)` maximizes
`slotAssignedSurrogateObj · (δSeq n)` over `IsRelaxedSlotAssign K M T`, `slotAssignedObj` ascends
monotonically to a finite limit `L`, `δSeq` admits a convergent subsequence, and every cluster/limit
point `δ*` satisfies
`∀ η, IsRelaxedSlotAssign K M T η → fderiv ℝ (slotAssignedObj ...) δ* (η - δ*) ≤ 0`. -/
theorem slotAssignedObj_sca_stationary_limit {K M : ℕ} (T : ℕ) (hT : 0 < T) (dWg : Fin K → ℝ)
    (dUser : Fin K → Fin K → ℝ) (σSq : ℝ) (slotOf : Fin K → Fin T)
    (δSeq : ℕ → Fin K → Fin T → ℝ)
    (hdWg : ∀ k, 0 < dWg k) (hσ : 0 < σSq) (hdUser : ∀ i k, i ≠ k → 0 < dUser i k)
    (hfeas : ∀ n, IsRelaxedSlotAssign K M T (δSeq n))
    (hmax : ∀ n η, IsRelaxedSlotAssign K M T η →
      slotAssignedSurrogateObj T dWg dUser σSq slotOf η (δSeq n) ≤
        slotAssignedSurrogateObj T dWg dUser σSq slotOf (δSeq (n + 1)) (δSeq n)) :
    Monotone (fun n => slotAssignedObj T dWg dUser σSq slotOf (δSeq n)) ∧
    (∃ L : ℝ, Filter.Tendsto (fun n => slotAssignedObj T dWg dUser σSq slotOf (δSeq n))
      Filter.atTop (nhds L) ∧
      (∃ δStar : Fin K → Fin T → ℝ, IsRelaxedSlotAssign K M T δStar ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Filter.Tendsto (δSeq ∘ φ) Filter.atTop (nhds δStar)) ∧
      ∀ δStar : Fin K → Fin T → ℝ, MapClusterPt δStar Filter.atTop δSeq →
        IsRelaxedSlotAssign K M T δStar ∧
        slotAssignedObj T dWg dUser σSq slotOf δStar = L ∧
        (∀ η, IsRelaxedSlotAssign K M T η →
          slotAssignedSurrogateObj T dWg dUser σSq slotOf η δStar ≤
            slotAssignedSurrogateObj T dWg dUser σSq slotOf δStar δStar) ∧
        (∀ η, IsRelaxedSlotAssign K M T η →
          fderiv ℝ (fun δ' => slotAssignedObj T dWg dUser σSq slotOf δ') δStar
            (η - δStar) ≤ 0)) := by
  have hstep : ∀ n, slotAssignedSurrogateObj T dWg dUser σSq slotOf (δSeq n) (δSeq n) ≤
      slotAssignedSurrogateObj T dWg dUser σSq slotOf (δSeq (n + 1)) (δSeq n) :=
    fun n => hmax n (δSeq n) (hfeas n)
  have hmono := slotAssignedObj_sca_monotone T dWg dUser σSq slotOf δSeq hdWg hσ hdUser hfeas hstep
  obtain ⟨L, hL⟩ :=
    slotAssignedObj_sca_converges T hT dWg dUser σSq slotOf δSeq hdWg hσ hdUser hfeas hstep
  have hcomp := isCompact_isRelaxedSlotAssign K M T
  obtain ⟨δ₀, hδ₀, φ₀, hφ₀, htend₀⟩ := hcomp.tendsto_subseq hfeas
  refine ⟨hmono, L, hL, ⟨δ₀, hδ₀, φ₀, hφ₀, htend₀⟩, fun δStar hcl => ?_⟩
  have hδStar : IsRelaxedSlotAssign K M T δStar :=
    (isClosed_isRelaxedSlotAssign K M T).mem_of_mapClusterPt hcl
      (Filter.Eventually.of_forall hfeas)
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := hcl.tendsto_subseq
  have hIStar : ∀ k, 0 < slotInterference dWg dUser σSq δStar k (slotOf k) := fun k =>
    slotInterference_pos_of_relaxed hδStar k (slotOf k) (hdWg k) hσ (fun i hik => hdUser i k hik)
  have hcont_obj :
      ContinuousAt (fun δ' => slotAssignedObj T dWg dUser σSq slotOf δ') δStar := by
    simp only [slotAssignedObj_def]
    exact continuousAt_finsetSum _ fun k _ =>
      continuousAt_slotRateTerm_comp T dWg dUser σSq k (slotOf k) (hIStar k)
  have hval_eq : slotAssignedObj T dWg dUser σSq slotOf δStar = L :=
    tendsto_nhds_unique (hcont_obj.tendsto.comp hφ_tend) (hL.comp hφ_mono.tendsto_atTop)
  have hsurr_max : ∀ η, IsRelaxedSlotAssign K M T η →
      slotAssignedSurrogateObj T dWg dUser σSq slotOf η δStar ≤
        slotAssignedSurrogateObj T dWg dUser σSq slotOf δStar δStar := by
    intro η hη
    have hIη : ∀ k, 0 < slotInterference dWg dUser σSq η k (slotOf k) := fun k =>
      slotInterference_pos_of_relaxed hη k (slotOf k) (hdWg k) hσ (fun i hik => hdUser i k hik)
    have hcont_η : ContinuousAt
        (fun δ' => slotAssignedSurrogateObj T dWg dUser σSq slotOf η δ') δStar := by
      simp only [slotAssignedSurrogateObj_def]
      refine continuousAt_finsetSum _ fun k _ => ?_
      have hc := continuousAt_slotSurrogateTerm_pair (p₀ := (η, δStar))
        T dWg dUser σSq k (slotOf k) (hIη k) (hIStar k)
      exact hc.comp (continuousAt_const.prodMk continuousAt_id)
    have htend_lhs := hcont_η.tendsto.comp hφ_tend
    have htend_rhs := hL.comp ((Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
    have hle_m : ∀ m, slotAssignedSurrogateObj T dWg dUser σSq slotOf η (δSeq (φ m)) ≤
        slotAssignedObj T dWg dUser σSq slotOf (δSeq (φ m + 1)) := fun m => by
      have hIm : ∀ k, 0 < slotInterference dWg dUser σSq (δSeq (φ m)) k (slotOf k) := fun k =>
        slotInterference_pos_of_relaxed (hfeas (φ m)) k (slotOf k) (hdWg k) hσ
          (fun i hik => hdUser i k hik)
      have hIm1 : ∀ k, 0 < slotInterference dWg dUser σSq (δSeq (φ m + 1)) k (slotOf k) := fun k =>
        slotInterference_pos_of_relaxed (hfeas (φ m + 1)) k (slotOf k) (hdWg k) hσ
          (fun i hik => hdUser i k hik)
      exact (hmax (φ m) η hη).trans
        (slotAssignedSurrogateObj_le T dWg dUser σSq slotOf (δSeq (φ m + 1)) (δSeq (φ m)) hIm hIm1)
    have hlim_le :=
      le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hle_m)
    rwa [← hval_eq, ← slotAssignedSurrogateObj_self T dWg dUser σSq slotOf δStar hIStar] at hlim_le
  refine ⟨hδStar, hval_eq, hsurr_max, fun η hη => ?_⟩
  obtain ⟨f', hf_obj, hf_surr⟩ :=
    hasFDerivAt_slotAssignedSurrogateObj_eq T dWg dUser σSq slotOf δStar hIStar
  rw [hf_obj.fderiv]
  exact fderiv_nonpos_of_max (convex_isRelaxedSlotAssign K M T) hδStar
    hf_surr (fun y hy => hsurr_max y hy) hη

/-! ### Non-Vacuity Benchmark Verification -/

/-- Concrete two-user, two-slot benchmark verifying joint satisfiability of positivity, relaxed
feasibility, and the global surrogate lower bound. -/
theorem inSlotSelectionSCA_benchmark_nonvacuous :
    let dWg : Fin 2 → ℝ := ![1, 2]
    let dUser : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 3
    let σSq : ℝ := 1 / 2
    let δ₀ : Fin 2 → Fin 2 → ℝ := inSlotSelectionAlg 2 1 2 (fun _ _ => 1)
    let δ₁ : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2
    IsBinarySlotAssign 2 1 2 δ₀ ∧ IsRelaxedSlotAssign 2 1 2 δ₀ ∧
      IsRelaxedSlotAssign 2 1 2 δ₁ ∧
      (∀ k t, 0 < slotInterference dWg dUser σSq δ₀ k t) ∧
      (∀ k t, 0 < slotInterference dWg dUser σSq δ₁ k t) ∧
      slotSumSurrogateObj 2 dWg dUser σSq δ₁ δ₀ ≤ slotSumObj 2 dWg dUser σSq δ₁ := by
  intro dWg dUser σSq δ₀ δ₁
  have hbin₀ : IsBinarySlotAssign 2 1 2 δ₀ :=
    isBinarySlotAssign_inSlotSelectionAlg (K := 2) (M := 1) (T := 2) rfl (by norm_num) _
  have hrel₀ : IsRelaxedSlotAssign 2 1 2 δ₀ := isRelaxedSlotAssign_of_binary hbin₀
  have hrel₁ : IsRelaxedSlotAssign 2 1 2 δ₁ :=
    (isRelaxedSlotAssign_iff_bipartite 2 1 2 δ₁).mpr
      ((isRelaxedBipartiteAssign_def 2 2 1 δ₁).mpr ⟨fun _ _ => by norm_num [δ₁],
        fun _ => by norm_num [δ₁], fun _ => by norm_num [δ₁]⟩)
  have hI : ∀ δ', IsRelaxedSlotAssign 2 1 2 δ' →
      ∀ k t, 0 < slotInterference dWg dUser σSq δ' k t := fun δ' hδ k t =>
    slotInterference_pos_of_relaxed hδ k t (by fin_cases k <;> norm_num [dWg])
      (by norm_num [σSq]) (fun i hik => by simp [dUser, hik])
  exact ⟨hbin₀, hrel₀, hrel₁, hI δ₀ hrel₀, hI δ₁ hrel₁,
    slotSumSurrogateObj_le 2 dWg dUser σSq δ₁ δ₀ (hI δ₀ hrel₀) (hI δ₁ hrel₁)⟩

end Papers.arxiv_2605_29627
