module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Real-time Tracking of Markov Remote Sources",
   arXiv:2102.03245 (v1), https://arxiv.org/abs/2102.03245. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2102_03245.Defs
public import TauCeti.Probability.Kernel.Invariance

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Stationary Distribution and Average Active Time under Threshold Policies

Stationary analysis of the discrete-time Markov chain induced by an increasing threshold policy
`thresholdPolicy n` for Saad Kriouile and Mohamad Assaad, *Minimizing the Age of Incorrect
Information for Real-time Tracking of Markov Remote Sources* (`arXiv:2102.03245v1`), Section IV-C
and Appendix D:

* Closed-form geometric series identities `tsum_geom_zero` and `tsum_nat_mul_geom`.
* Normalization denominator `thresholdStationaryDenom` and stationary weights
  `thresholdStationaryWeight` with summability and splitting formulas for stationary expectations.
* Stationary probability mass function `thresholdStationaryPMF`, existence of invariance
  (`invariant_thresholdStationaryPMF`), and uniqueness (`unique_invariant_thresholdStationaryPMF`)
  for `thresholdKernel`.
* Average active time `thresholdActiveAvg`, evaluation of the stationary expected active
  indicator (`tsum_thresholdStationaryWeight_boolInd`), and strict antitonicity in the threshold
  (`strictAnti_thresholdActiveAvg`).

## Source correspondence

* `age_belief.tex` (`arXiv:2102.03245v1`):
  * Sec. IV-C (`\label{prop:stationary_distribution}`, Proposition 2) and App. D
    (`\label{app:prop:stationary_distribution}`): `thresholdStationaryDenom`,
    `thresholdStationaryWeight`, `thresholdStationaryPMF`, `invariant_thresholdStationaryPMF`,
    `unique_invariant_thresholdStationaryPMF`.
  * Sec. IV-C (Proposition 4): `thresholdActiveAvg`, `tsum_thresholdStationaryWeight_boolInd`,
    `strictAnti_thresholdActiveAvg`.
-/

@[expose] public section

open Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2102_03245

/-! ### 1. Geometric Series and Positive-Integer Summation Helpers -/

section GeometricAndPNatHelpers

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun j := (j : ℕ) - 1
  left_inv k := Nat.add_sub_cancel k 1
  right_inv j := Subtype.ext (by change (j : ℕ) - 1 + 1 = (j : ℕ); have := j.pos; omega)

private lemma natEquivPNat_add_sub_one (n : ℕ+) (k : ℕ) :
    natEquivPNat (k + ((n : ℕ) - 1)) = ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩ :=
  Subtype.ext (by change k + ((n : ℕ) - 1) + 1 = (n : ℕ) + k; have := n.pos; omega)

private lemma pnat_eq_one_or_exists_succ (y : ℕ+) : y = 1 ∨ ∃ j : ℕ+, y = j + 1 := by
  by_cases hy : (y : ℕ) = 1
  · exact Or.inl (Subtype.ext hy)
  · exact Or.inr ⟨⟨(y : ℕ) - 1, by have := y.pos; omega⟩,
      Subtype.ext (by change (y : ℕ) = (y : ℕ) - 1 + 1; have := y.pos; omega)⟩

private lemma one_ne_pnat_add_one (j : ℕ+) : (1 : ℕ+) ≠ j + 1 := by
  intro h
  have hval : (1 : ℕ) = (j : ℕ) + 1 := by simpa using congr_arg PNat.val h
  have := j.pos
  omega

private lemma hasSum_ofReal_of_nonneg {α : Type*} {f : α → ℝ} {a : ℝ} (hf : ∀ x, 0 ≤ f x)
    (ha : HasSum f a) : HasSum (fun x ↦ ENNReal.ofReal (f x)) (ENNReal.ofReal a) := by
  have ha₀ : 0 ≤ a := ha.nonneg hf
  have hcoe : HasSum (fun x ↦ ((Real.toNNReal (f x) : ℝ≥0) : ℝ))
      ((Real.toNNReal a : ℝ≥0) : ℝ) := by
    simpa [Real.coe_toNNReal _ (hf _), Real.coe_toNNReal _ ha₀] using ha
  exact ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp hcoe)

/-- Summability of the geometric series $\sum_{k=0}^\infty (1 - \rho)^k$ for $0 < \rho \le 1$. -/
theorem summable_geom_one_sub {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    Summable fun k : ℕ ↦ (1 - ρ) ^ k :=
  summable_geometric_of_lt_one (sub_nonneg.mpr hρ₁) (by linarith)

/-- Exact geometric sum $\sum_{k=0}^\infty (1 - \rho)^k = 1 / \rho$ for $0 < \rho \le 1$. -/
theorem tsum_geom_zero {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∑' k : ℕ, (1 - ρ) ^ k = 1 / ρ := by
  rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hρ₁) (by linarith), sub_sub_cancel, one_div]

private lemma norm_one_sub_lt_one {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) : ‖1 - ρ‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hρ₁)]
  linarith

/-- Summability of $\sum_{k=0}^\infty k (1 - \rho)^k$ for $0 < \rho \le 1$. -/
theorem summable_nat_mul_geom {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    Summable fun k : ℕ ↦ (k : ℝ) * (1 - ρ) ^ k :=
  (hasSum_coe_mul_geometric_of_norm_lt_one (norm_one_sub_lt_one hρ₀ hρ₁)).summable

/-- Exact arithmetico-geometric sum $\sum_{k=0}^\infty k (1 - \rho)^k = (1 - \rho) / \rho^2$
for $0 < \rho \le 1$. -/
theorem tsum_nat_mul_geom {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∑' k : ℕ, (k : ℝ) * (1 - ρ) ^ k = (1 - ρ) / ρ ^ 2 := by
  rw [(hasSum_coe_mul_geometric_of_norm_lt_one (norm_one_sub_lt_one hρ₀ hρ₁)).tsum_eq,
    sub_sub_cancel]

private lemma summable_pnat_iff_shift (h : ℕ+ → ℝ) (n : ℕ+) :
    Summable h ↔ Summable fun k : ℕ ↦ h ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩ := by
  rw [← natEquivPNat.summable_iff, ← summable_nat_add_iff ((n : ℕ) - 1)]
  have hfun : (fun k : ℕ ↦ (h ∘ natEquivPNat) (k + ((n : ℕ) - 1))) =
      fun k : ℕ ↦ h (⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩ : ℕ+) :=
    funext fun k ↦ by simp only [Function.comp_apply, natEquivPNat_add_sub_one]
  rw [hfun]

private lemma tsum_pnat_split {h : ℕ+ → ℝ} (hh : Summable h) (n : ℕ+) :
    ∑' j : ℕ+, h j =
      (∑ k ∈ Finset.range ((n : ℕ) - 1), h ⟨k + 1, Nat.succ_pos k⟩) +
        ∑' k : ℕ, h ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩ := by
  have hh' : Summable (fun k : ℕ ↦ h (natEquivPNat k)) := natEquivPNat.summable_iff.mpr hh
  rw [← natEquivPNat.tsum_eq h, ← hh'.sum_add_tsum_nat_add ((n : ℕ) - 1)]
  congr 1
  exact tsum_congr fun k ↦ congrArg h (natEquivPNat_add_sub_one n k)

end GeometricAndPNatHelpers

/-! ### 2. Normalization Denominator and Stationary Weights -/

section StationaryWeights

/-- Normalization denominator $n \rho + 1 - \rho$ of the threshold-policy stationary
distribution. -/
def thresholdStationaryDenom (ρ : ℝ) (n : ℕ+) : ℝ := (n : ℝ) * ρ + 1 - ρ

/-- Definitional unfolding of `thresholdStationaryDenom`. -/
lemma thresholdStationaryDenom_def (ρ : ℝ) (n : ℕ+) :
    thresholdStationaryDenom ρ n = (n : ℝ) * ρ + 1 - ρ := rfl

/-- Evaluation formula for `thresholdStationaryDenom`. -/
lemma thresholdStationaryDenom_apply (ρ : ℝ) (n : ℕ+) :
    thresholdStationaryDenom ρ n = (n : ℝ) * ρ + 1 - ρ := rfl

/-- At threshold $n = 1$, the normalization denominator equals $1$. -/
@[simp]
lemma thresholdStationaryDenom_one (ρ : ℝ) : thresholdStationaryDenom ρ 1 = 1 := by
  rw [thresholdStationaryDenom_def]
  simp

/-- Lower bound $1 \le n \rho + 1 - \rho$ for all $\rho \ge 0$ and $n \in \mathbb{N}^*$. -/
lemma one_le_thresholdStationaryDenom {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (n : ℕ+) :
    1 ≤ thresholdStationaryDenom ρ n := by
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  rw [thresholdStationaryDenom_def]
  nlinarith

/-- Strict positivity $0 < n \rho + 1 - \rho$ for all $\rho \ge 0$ and $n \in \mathbb{N}^*$. -/
lemma thresholdStationaryDenom_pos {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (n : ℕ+) :
    0 < thresholdStationaryDenom ρ n :=
  lt_of_lt_of_le zero_lt_one (one_le_thresholdStationaryDenom hρ₀ n)

/-- Step identity $(n + 1) \rho + 1 - \rho = (n \rho + 1 - \rho) + \rho$. -/
lemma thresholdStationaryDenom_succ (ρ : ℝ) (n : ℕ+) :
    thresholdStationaryDenom ρ (n + 1) = thresholdStationaryDenom ρ n + ρ := by
  rw [thresholdStationaryDenom_def, thresholdStationaryDenom_def, PNat.add_coe, PNat.val_ofNat,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Strict monotonicity of `thresholdStationaryDenom ρ` in the threshold when $\rho > 0$. -/
lemma strictMono_thresholdStationaryDenom {ρ : ℝ} (hρ₀ : 0 < ρ) :
    StrictMono (thresholdStationaryDenom ρ) := fun a b hab ↦ by
  have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  rw [thresholdStationaryDenom_def, thresholdStationaryDenom_def]
  nlinarith

/-- Stationary weight $u^n(j)$ at state $j \in \mathbb{N}^*$ under threshold policy $n$: constant
$\rho / (n \rho + 1 - \rho)$ for $1 \le j \le n$ and geometrically decaying with ratio $1 - \rho$
for $j \ge n$. -/
noncomputable def thresholdStationaryWeight (ρ : ℝ) (n j : ℕ+) : ℝ :=
  if j ≤ n then ρ / thresholdStationaryDenom ρ n
  else (1 - ρ) ^ ((j : ℕ) - (n : ℕ)) * (ρ / thresholdStationaryDenom ρ n)

/-- Definitional unfolding of `thresholdStationaryWeight`. -/
lemma thresholdStationaryWeight_def (ρ : ℝ) (n j : ℕ+) :
    thresholdStationaryWeight ρ n j =
      if j ≤ n then ρ / thresholdStationaryDenom ρ n
      else (1 - ρ) ^ ((j : ℕ) - (n : ℕ)) * (ρ / thresholdStationaryDenom ρ n) := rfl

/-- Constant plateau formula for `thresholdStationaryWeight` when $j \le n$. -/
lemma thresholdStationaryWeight_of_le {ρ : ℝ} {n j : ℕ+} (hj : j ≤ n) :
    thresholdStationaryWeight ρ n j = ρ / thresholdStationaryDenom ρ n := by
  rw [thresholdStationaryWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h]

/-- Geometric tail formula for `thresholdStationaryWeight` when $n \le j$. -/
lemma thresholdStationaryWeight_of_ge {ρ : ℝ} {n j : ℕ+} (hj : n ≤ j) :
    thresholdStationaryWeight ρ n j =
      (1 - ρ) ^ ((j : ℕ) - (n : ℕ)) * (ρ / thresholdStationaryDenom ρ n) := by
  by_cases hjn : j ≤ n
  · cases le_antisymm hjn hj
    rw [thresholdStationaryWeight_of_le le_rfl, Nat.sub_self, pow_zero, one_mul]
  · rw [thresholdStationaryWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hjn]

/-- Nonnegativity of `thresholdStationaryWeight` for $0 \le \rho \le 1$. -/
lemma thresholdStationaryWeight_nonneg {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (n j : ℕ+) :
    0 ≤ thresholdStationaryWeight ρ n j := by
  have hc : 0 ≤ ρ / thresholdStationaryDenom ρ n :=
    div_nonneg hρ₀ (thresholdStationaryDenom_pos hρ₀ n).le
  by_cases hjn : j ≤ n
  · rw [thresholdStationaryWeight_of_le hjn]; exact hc
  · rw [thresholdStationaryWeight_of_ge (le_of_not_ge hjn)]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hρ₁) _) hc

/-- Recurrence on the passive region: $u^n(j + 1) = u^n(j)$ whenever $j < n$. -/
lemma thresholdStationaryWeight_succ_of_lt {ρ : ℝ} {n j : ℕ+} (hj : j < n) :
    thresholdStationaryWeight ρ n (j + 1) = thresholdStationaryWeight ρ n j := by
  have hj1 : j + 1 ≤ n := by
    change (j : ℕ) + 1 ≤ (n : ℕ); have : (j : ℕ) < (n : ℕ) := hj; omega
  rw [thresholdStationaryWeight_of_le hj1, thresholdStationaryWeight_of_le hj.le]

/-- Recurrence on the active region: $u^n(j + 1) = (1 - \rho) u^n(j)$ whenever $n \le j$. -/
lemma thresholdStationaryWeight_succ_of_ge {ρ : ℝ} {n j : ℕ+} (hj : n ≤ j) :
    thresholdStationaryWeight ρ n (j + 1) = (1 - ρ) * thresholdStationaryWeight ρ n j := by
  have hj1 : n ≤ j + 1 := le_trans hj (by change (j : ℕ) ≤ (j : ℕ) + 1; omega)
  have hexp : ((j + 1 : ℕ+) : ℕ) - (n : ℕ) = ((j : ℕ) - (n : ℕ)) + 1 := by
    rw [PNat.add_coe, PNat.val_ofNat]; have : (n : ℕ) ≤ (j : ℕ) := hj; omega
  rw [thresholdStationaryWeight_of_ge hj1, thresholdStationaryWeight_of_ge hj, hexp, pow_succ']
  ring

/-- Summability of `j ↦ thresholdStationaryWeight ρ n j * f j` for any linearly bounded function
`f : ℕ+ → ℝ`. -/
theorem summable_thresholdStationaryWeight_mul {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ+)
    {f : ℕ+ → ℝ} {A B : ℝ} (hf : ∀ j : ℕ+, |f j| ≤ A * (j : ℝ) + B) :
    Summable fun j : ℕ+ ↦ thresholdStationaryWeight ρ n j * f j := by
  rw [summable_pnat_iff_shift _ n]
  set c : ℝ := ρ / thresholdStationaryDenom ρ n
  have hbound : Summable fun k : ℕ ↦
      (c * A) * ((k : ℝ) * (1 - ρ) ^ k) + (c * (A * (n : ℝ) + B)) * (1 - ρ) ^ k :=
    ((summable_nat_mul_geom hρ₀ hρ₁).mul_left (c * A)).add
      ((summable_geom_one_sub hρ₀ hρ₁).mul_left (c * (A * (n : ℝ) + B)))
  refine Summable.of_norm_bounded hbound fun k ↦ ?_
  set jk : ℕ+ := ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩
  have hnj : n ≤ jk := by change (n : ℕ) ≤ (n : ℕ) + k; omega
  have hw₀ : 0 ≤ thresholdStationaryWeight ρ n jk :=
    thresholdStationaryWeight_nonneg hρ₀.le hρ₁ n jk
  have hw : thresholdStationaryWeight ρ n jk = (1 - ρ) ^ k * c := by
    have hsub : (jk : ℕ) - (n : ℕ) = k := Nat.add_sub_cancel_left (n : ℕ) k
    rw [thresholdStationaryWeight_of_ge hnj, hsub]
  have hcast : (jk : ℝ) = (n : ℝ) + (k : ℝ) := Nat.cast_add (n : ℕ) k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw₀]
  calc
    thresholdStationaryWeight ρ n jk * |f jk|
        ≤ thresholdStationaryWeight ρ n jk * (A * (jk : ℝ) + B) :=
      mul_le_mul_of_nonneg_left (hf jk) hw₀
    _ = (1 - ρ) ^ k * c * (A * ((n : ℝ) + (k : ℝ)) + B) := by rw [hw, hcast]
    _ = (c * A) * ((k : ℝ) * (1 - ρ) ^ k) + (c * (A * (n : ℝ) + B)) * (1 - ρ) ^ k := by ring

/-- Splitting a stationary expectation against `thresholdStationaryWeight ρ n` into its finite
passive plateau (`1 ≤ j < n`) and geometric active tail (`j = n + k`). -/
theorem tsum_thresholdStationaryWeight_split {ρ : ℝ} (n : ℕ+) {f : ℕ+ → ℝ}
    (hf : Summable fun j : ℕ+ ↦ thresholdStationaryWeight ρ n j * f j) :
    ∑' j : ℕ+, thresholdStationaryWeight ρ n j * f j =
      (ρ / thresholdStationaryDenom ρ n) *
        ((∑ k ∈ Finset.range ((n : ℕ) - 1), f ⟨k + 1, Nat.succ_pos k⟩) +
          ∑' k : ℕ, (1 - ρ) ^ k * f ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩) := by
  rw [tsum_pnat_split hf n]
  have hfin : ∑ k ∈ Finset.range ((n : ℕ) - 1),
        thresholdStationaryWeight ρ n ⟨k + 1, Nat.succ_pos k⟩ * f ⟨k + 1, Nat.succ_pos k⟩ =
      (ρ / thresholdStationaryDenom ρ n) *
        ∑ k ∈ Finset.range ((n : ℕ) - 1), f ⟨k + 1, Nat.succ_pos k⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hle : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ≤ n := by
      change k + 1 ≤ (n : ℕ); have := n.pos; omega
    rw [thresholdStationaryWeight_of_le hle]
  have htail : ∑' k : ℕ,
        thresholdStationaryWeight ρ n ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩ *
          f ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩ =
      (ρ / thresholdStationaryDenom ρ n) *
        ∑' k : ℕ, (1 - ρ) ^ k * f ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩ := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    set jk : ℕ+ := ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩
    have hge : n ≤ jk := by change (n : ℕ) ≤ (n : ℕ) + k; omega
    have hsub : (jk : ℕ) - (n : ℕ) = k := Nat.add_sub_cancel_left (n : ℕ) k
    rw [thresholdStationaryWeight_of_ge hge, hsub]
    ring
  rw [hfin, htail, ← mul_add]

/-- Splitting a stationary expectation for a function `g : ℕ → ℝ` evaluated at `(j : ℕ)` into a
`Finset.Ico 1 n` finite plateau sum and a geometric tail series. -/
theorem tsum_thresholdStationaryWeight_split_Ico {ρ : ℝ} (n : ℕ+) {g : ℕ → ℝ}
    (hg : Summable fun j : ℕ+ ↦ thresholdStationaryWeight ρ n j * g (j : ℕ)) :
    ∑' j : ℕ+, thresholdStationaryWeight ρ n j * g (j : ℕ) =
      (ρ / thresholdStationaryDenom ρ n) *
        ((∑ m ∈ Finset.Ico 1 (n : ℕ), g m) +
          ∑' k : ℕ, (1 - ρ) ^ k * g ((n : ℕ) + k)) := by
  rw [tsum_thresholdStationaryWeight_split n hg]
  congr 1; congr 1
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change g (k + 1) = g (1 + k)
  rw [add_comm]

/-- Summability of the stationary weights `thresholdStationaryWeight ρ n`. -/
theorem summable_thresholdStationaryWeight {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ+) :
    Summable (thresholdStationaryWeight ρ n) := by
  simpa using summable_thresholdStationaryWeight_mul hρ₀ hρ₁ n (f := fun _ ↦ (1 : ℝ)) (A := 0)
    (B := 1) (fun _ ↦ by norm_num)

/-- Total mass identity $\sum_{j \in \mathbb{N}^*} u^n(j) = 1$ for $0 < \rho \le 1$. -/
theorem tsum_thresholdStationaryWeight {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ+) :
    ∑' j : ℕ+, thresholdStationaryWeight ρ n j = 1 := by
  have hmul : Summable fun j : ℕ+ ↦ thresholdStationaryWeight ρ n j * (1 : ℝ) := by
    simpa using summable_thresholdStationaryWeight hρ₀ hρ₁ n
  have hsplit := tsum_thresholdStationaryWeight_split n hmul
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsplit
  rw [hsplit, tsum_geom_zero hρ₀ hρ₁, Nat.cast_sub n.pos, Nat.cast_one]
  have hden_ne : thresholdStationaryDenom ρ n ≠ 0 := (thresholdStationaryDenom_pos hρ₀.le n).ne'
  field_simp [hρ₀.ne', hden_ne]
  rw [thresholdStationaryDenom_def]
  ring

end StationaryWeights

/-! ### 3. Stationary Probability Mass Function and Average Active Time -/

section StationaryPMFAndActiveAvg

/-- Stationary probability mass function on `ℕ+` under increasing threshold policy `n`. -/
noncomputable def thresholdStationaryPMF (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ+) :
    PMF ℕ+ :=
  ⟨fun j ↦ ENNReal.ofReal (thresholdStationaryWeight ρ n j), by
    have hsum : HasSum (thresholdStationaryWeight ρ n) 1 := by
      rw [← tsum_thresholdStationaryWeight hρ₀ hρ₁ n]
      exact (summable_thresholdStationaryWeight hρ₀ hρ₁ n).hasSum
    simpa using hasSum_ofReal_of_nonneg (thresholdStationaryWeight_nonneg hρ₀.le hρ₁ n) hsum⟩

/-- Pointwise mass of `thresholdStationaryPMF`. -/
@[simp, grind =]
lemma thresholdStationaryPMF_apply (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n j : ℕ+) :
    thresholdStationaryPMF ρ hρ₀ hρ₁ n j = ENNReal.ofReal (thresholdStationaryWeight ρ n j) := rfl

/-- Real-valued mass of `thresholdStationaryPMF`. -/
lemma thresholdStationaryPMF_toReal (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n j : ℕ+) :
    (thresholdStationaryPMF ρ hρ₀ hρ₁ n j).toReal = thresholdStationaryWeight ρ n j := by
  rw [thresholdStationaryPMF_apply,
    ENNReal.toReal_ofReal (thresholdStationaryWeight_nonneg hρ₀.le hρ₁ n j)]

/-- Average active time $\overline{d^n} = 1 / (n \rho + 1 - \rho)$ under threshold policy $n$. -/
noncomputable def thresholdActiveAvg (ρ : ℝ) (n : ℕ+) : ℝ := 1 / thresholdStationaryDenom ρ n

/-- Definitional unfolding of `thresholdActiveAvg`. -/
lemma thresholdActiveAvg_def (ρ : ℝ) (n : ℕ+) :
    thresholdActiveAvg ρ n = 1 / thresholdStationaryDenom ρ n := rfl

/-- Evaluation formula for `thresholdActiveAvg`. -/
lemma thresholdActiveAvg_apply (ρ : ℝ) (n : ℕ+) :
    thresholdActiveAvg ρ n = 1 / thresholdStationaryDenom ρ n := rfl

/-- Strict positivity of `thresholdActiveAvg` for $\rho \ge 0$. -/
lemma thresholdActiveAvg_pos {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (n : ℕ+) : 0 < thresholdActiveAvg ρ n :=
  one_div_pos.mpr (thresholdStationaryDenom_pos hρ₀ n)

/-- Upper bound `thresholdActiveAvg ρ n ≤ 1` for $\rho \ge 0$. -/
lemma thresholdActiveAvg_le_one {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (n : ℕ+) : thresholdActiveAvg ρ n ≤ 1 := by
  rw [thresholdActiveAvg_def, div_le_one (thresholdStationaryDenom_pos hρ₀ n)]
  exact one_le_thresholdStationaryDenom hρ₀ n

/-- Exact step decrease $\overline{d^n} - \overline{d^{n+1}}$ between consecutive thresholds. -/
lemma thresholdActiveAvg_sub_succ {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (n : ℕ+) :
    thresholdActiveAvg ρ n - thresholdActiveAvg ρ (n + 1) =
      ρ / (thresholdStationaryDenom ρ n * thresholdStationaryDenom ρ (n + 1)) := by
  have hd₀ : thresholdStationaryDenom ρ n ≠ 0 := (thresholdStationaryDenom_pos hρ₀ n).ne'
  have hd₁ : thresholdStationaryDenom ρ (n + 1) ≠ 0 :=
    (thresholdStationaryDenom_pos hρ₀ (n + 1)).ne'
  rw [thresholdActiveAvg_def, thresholdActiveAvg_def]
  field_simp [hd₀, hd₁]
  rw [thresholdStationaryDenom_succ]
  ring

/-- Expected active indicator under the stationary distribution equals `thresholdActiveAvg`. -/
theorem tsum_thresholdStationaryWeight_boolInd {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ+) :
    ∑' j : ℕ+, thresholdStationaryWeight ρ n j * boolInd (thresholdPolicy n j) =
      thresholdActiveAvg ρ n := by
  have hsum : Summable fun j : ℕ+ ↦
      thresholdStationaryWeight ρ n j * boolInd (thresholdPolicy n j) := by
    refine summable_thresholdStationaryWeight_mul hρ₀ hρ₁ n (A := 0) (B := 1) fun j ↦ ?_
    rw [zero_mul, zero_add, abs_of_nonneg (boolInd_nonneg _)]
    exact boolInd_le_one _
  rw [tsum_thresholdStationaryWeight_split n hsum]
  have hfin : ∑ k ∈ Finset.range ((n : ℕ) - 1),
      boolInd (thresholdPolicy n ⟨k + 1, Nat.succ_pos k⟩) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hlt : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) < n := by
      change k + 1 < (n : ℕ); have := n.pos; omega
    rw [thresholdPolicy_of_lt hlt, boolInd_false]
  have htail : ∑' k : ℕ,
      (1 - ρ) ^ k * boolInd (thresholdPolicy n ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩) =
        1 / ρ := by
    have hcongr : ∀ k : ℕ,
        (1 - ρ) ^ k * boolInd (thresholdPolicy n ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩) =
          (1 - ρ) ^ k := fun k ↦ by
      have hge : n ≤ (⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩ : ℕ+) := by
        change (n : ℕ) ≤ (n : ℕ) + k; omega
      rw [thresholdPolicy_of_le hge, boolInd_true, mul_one]
    simp_rw [hcongr]
    exact tsum_geom_zero hρ₀ hρ₁
  rw [hfin, htail, zero_add, thresholdActiveAvg_def]
  have hden_ne : thresholdStationaryDenom ρ n ≠ 0 := (thresholdStationaryDenom_pos hρ₀.le n).ne'
  field_simp [hρ₀.ne', hden_ne]

/-- Average active time `thresholdActiveAvg ρ` is strictly decreasing in the threshold when
$\rho > 0$. -/
theorem strictAnti_thresholdActiveAvg {ρ : ℝ} (hρ₀ : 0 < ρ) : StrictAnti (thresholdActiveAvg ρ) :=
  fun a _ hab ↦ by
    rw [thresholdActiveAvg_def, thresholdActiveAvg_def]
    exact one_div_lt_one_div_of_lt (thresholdStationaryDenom_pos hρ₀.le a)
      (strictMono_thresholdStationaryDenom hρ₀ hab)

end StationaryPMFAndActiveAvg

/-! ### 4. Invariance and Uniqueness of the Stationary Distribution -/

section InvarianceAndUniqueness

private lemma thresholdKernel_eq_ofPMF (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (n : ℕ+) :
    thresholdKernel ρ hρ₀ hρ₁ n =
      Kernel.ofPMF fun j ↦ slotPMF ρ hρ₀ hρ₁ j (thresholdPolicy n j) := rfl

private lemma slotPMF_threshold_one {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (n x : ℕ+) :
    slotPMF ρ hρ₀ hρ₁ x (thresholdPolicy n x) 1 =
      if n ≤ x then ENNReal.ofReal ρ else 0 := by
  by_cases hnx : n ≤ x
  · rw [thresholdPolicy_of_le hnx, slotPMF_true_one hρ₀ hρ₁,
      ite_eq_left_iff.mpr fun h ↦ absurd hnx h]
  · rw [thresholdPolicy_of_lt (lt_of_not_ge hnx), slotPMF_false, PMF.pure_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnx]
    simp [one_ne_pnat_add_one x]

private lemma slotPMF_threshold_succ_self {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (n j : ℕ+) :
    slotPMF ρ hρ₀ hρ₁ j (thresholdPolicy n j) (j + 1) =
      if j < n then 1 else ENNReal.ofReal (1 - ρ) := by
  by_cases hjn : j < n
  · rw [thresholdPolicy_of_lt hjn, slotPMF_false, PMF.pure_apply_self,
      ite_eq_left_iff.mpr fun h ↦ absurd hjn h]
  · rw [thresholdPolicy_of_le (le_of_not_gt hjn), slotPMF_true_succ hρ₀ hρ₁,
      ite_eq_right_iff.mpr fun h ↦ absurd h hjn]

private lemma slotPMF_threshold_succ_of_ne {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (n : ℕ+)
    {x j : ℕ+} (hxj : x ≠ j) :
    slotPMF ρ hρ₀ hρ₁ x (thresholdPolicy n x) (j + 1) = 0 := by
  refine slotPMF_apply_of_ne ρ hρ₀ hρ₁ _ (one_ne_pnat_add_one j).symm fun heq ↦ hxj ?_
  have hval : (j : ℕ) + 1 = (x : ℕ) + 1 := by simpa using congr_arg PNat.val heq
  exact PNat.eq (by omega)

private lemma thresholdStationaryPMF_succ {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n j : ℕ+) :
    thresholdStationaryPMF ρ hρ₀ hρ₁ n (j + 1) =
      thresholdStationaryPMF ρ hρ₀ hρ₁ n j *
        if j < n then 1 else ENNReal.ofReal (1 - ρ) := by
  rw [thresholdStationaryPMF_apply, thresholdStationaryPMF_apply]
  by_cases hjn : j < n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjn h, mul_one,
      thresholdStationaryWeight_succ_of_lt hjn]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjn,
      ← ENNReal.ofReal_mul (thresholdStationaryWeight_nonneg hρ₀.le hρ₁ n j),
      thresholdStationaryWeight_succ_of_ge (le_of_not_gt hjn), mul_comm]

/-- The stationary PMF `thresholdStationaryPMF` is an invariant probability measure of
`thresholdKernel`. -/
theorem invariant_thresholdStationaryPMF {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ+) :
    (thresholdKernel ρ hρ₀.le hρ₁ n).Invariant
      (thresholdStationaryPMF ρ hρ₀ hρ₁ n).toMeasure := by
  rw [thresholdKernel_eq_ofPMF, Kernel.invariant_ofPMF_toMeasure_iff]
  intro y
  rcases pnat_eq_one_or_exists_succ y with rfl | ⟨j, rfl⟩
  · have hterm : ∀ x : ℕ+,
        thresholdStationaryPMF ρ hρ₀ hρ₁ n x *
            slotPMF ρ hρ₀.le hρ₁ x (thresholdPolicy n x) 1 =
          ENNReal.ofReal
            (thresholdStationaryWeight ρ n x * boolInd (thresholdPolicy n x) * ρ) := fun x ↦ by
      rw [thresholdStationaryPMF_apply, slotPMF_threshold_one hρ₀.le hρ₁ n x]
      by_cases hnx : n ≤ x
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnx h, thresholdPolicy_of_le hnx, boolInd_true,
          mul_one, ← ENNReal.ofReal_mul (thresholdStationaryWeight_nonneg hρ₀.le hρ₁ n x)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnx, thresholdPolicy_of_lt (lt_of_not_ge hnx),
          boolInd_false]
        simp
    simp_rw [hterm]
    have hsum_ind : HasSum
        (fun x : ℕ+ ↦ thresholdStationaryWeight ρ n x * boolInd (thresholdPolicy n x))
        (thresholdActiveAvg ρ n) := by
      rw [← tsum_thresholdStationaryWeight_boolInd hρ₀ hρ₁ n]
      refine (summable_thresholdStationaryWeight_mul hρ₀ hρ₁ n (A := 0) (B := 1) fun j ↦ ?_).hasSum
      rw [zero_mul, zero_add, abs_of_nonneg (boolInd_nonneg _)]
      exact boolInd_le_one _
    have hnonneg : ∀ x : ℕ+,
        0 ≤ thresholdStationaryWeight ρ n x * boolInd (thresholdPolicy n x) * ρ := fun x ↦
      mul_nonneg (mul_nonneg (thresholdStationaryWeight_nonneg hρ₀.le hρ₁ n x) (boolInd_nonneg _))
        hρ₀.le
    rw [(hasSum_ofReal_of_nonneg hnonneg (hsum_ind.mul_right ρ)).tsum_eq,
      thresholdStationaryPMF_apply,
      thresholdStationaryWeight_of_le (show (1 : ℕ+) ≤ n from n.pos), thresholdActiveAvg_def,
      one_div_mul_eq_div]
  · rw [tsum_eq_single j fun x hxj ↦ by
      rw [slotPMF_threshold_succ_of_ne hρ₀.le hρ₁ n hxj, mul_zero]]
    rw [slotPMF_threshold_succ_self hρ₀.le hρ₁ n j, thresholdStationaryPMF_succ hρ₀ hρ₁ n j]

/-- `thresholdStationaryPMF` is the unique invariant probability mass function of
`thresholdKernel` when $0 < \rho \le 1$. -/
theorem unique_invariant_thresholdStationaryPMF {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ+)
    (π : PMF ℕ+) (hπ : (thresholdKernel ρ hρ₀.le hρ₁ n).Invariant π.toMeasure) :
    π = thresholdStationaryPMF ρ hρ₀ hρ₁ n := by
  rw [thresholdKernel_eq_ofPMF, Kernel.invariant_ofPMF_toMeasure_iff] at hπ
  have hstep : ∀ j : ℕ+,
      π (j + 1) = π j * if j < n then 1 else ENNReal.ofReal (1 - ρ) := fun j ↦ by
    have hb := hπ (j + 1)
    rw [tsum_eq_single j fun x hxj ↦ by
      rw [slotPMF_threshold_succ_of_ne hρ₀.le hρ₁ n hxj, mul_zero],
      slotPMF_threshold_succ_self hρ₀.le hρ₁ n j] at hb
    exact hb.symm
  set α : ℝ≥0∞ := ENNReal.ofReal (thresholdStationaryDenom ρ n / ρ) * π 1
  have hnat : ∀ k : ℕ,
      π (natEquivPNat k) = thresholdStationaryPMF ρ hρ₀ hρ₁ n (natEquivPNat k) * α := fun k ↦ by
    induction k with
    | zero =>
      change π 1 = thresholdStationaryPMF ρ hρ₀ hρ₁ n 1 * α
      have hden_ne : thresholdStationaryDenom ρ n ≠ 0 :=
        (thresholdStationaryDenom_pos hρ₀.le n).ne'
      rw [thresholdStationaryPMF_apply,
        thresholdStationaryWeight_of_le (show (1 : ℕ+) ≤ n from n.pos)]
      dsimp [α]
      rw [← mul_assoc,
        ← ENNReal.ofReal_mul (div_nonneg hρ₀.le (thresholdStationaryDenom_pos hρ₀.le n).le)]
      have hone : (ρ / thresholdStationaryDenom ρ n) * (thresholdStationaryDenom ρ n / ρ) = 1 := by
        field_simp [hρ₀.ne', hden_ne]
      rw [hone, ENNReal.ofReal_one, one_mul]
    | succ k ih =>
      have hsucc : natEquivPNat (k + 1) = natEquivPNat k + 1 := PNat.eq rfl
      rw [hsucc, hstep, ih, thresholdStationaryPMF_succ hρ₀ hρ₁ n (natEquivPNat k), mul_right_comm]
  have hscale : ∀ j : ℕ+, π j = thresholdStationaryPMF ρ hρ₀ hρ₁ n j * α := fun j ↦ by
    simpa [natEquivPNat.apply_symm_apply j] using hnat (natEquivPNat.symm j)
  have hα : α = 1 := by
    have hsum1 : ∑' j : ℕ+, π j = 1 := π.tsum_coe
    rw [tsum_congr hscale, ENNReal.tsum_mul_right,
      (thresholdStationaryPMF ρ hρ₀ hρ₁ n).tsum_coe, one_mul] at hsum1
    exact hsum1
  ext j
  rw [hscale j, hα, mul_one]

end InvarianceAndUniqueness

end Papers.arxiv_2102_03245
