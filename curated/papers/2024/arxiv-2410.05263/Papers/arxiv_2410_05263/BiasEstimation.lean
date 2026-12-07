module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Y. Cheung, Tucker J. Netherton,
   Laurence E. Court, Ashok Veeraraghavan, Guha Balakrishnan, "Bias-Aware Conformal Prediction
   for Metric-Based Imaging Pipelines", arXiv:2410.05263 (v2), https://arxiv.org/abs/2410.05263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05263.BiasLengths
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Empirical Bias Estimation and Subgradient Descent Convergence

This module formalizes the empirical bias definitions from Section 1 (Introduction) of
`arXiv:2410.05263v2` (`notemplate.tex`), together with a supplementary formalization of the
minimax debiasing objective, its reduction to a shifted absolute-value objective, and constant-step
subgradient descent convergence analysis (in `notemplate.tex`, the debiasing subsection in
Section 3 is commented out and the appendix is omitted).

## Main declarations

- `Papers.arxiv_2410_05263.empiricalBias`, `Papers.arxiv_2410_05263.expectedEmpiricalBias`:
  empirical and expected prediction bias `n⁻¹ ∑_{i=1}^n (\hat{Y}_i - Y_i)` (Section 1,
  Introduction).
- `Papers.arxiv_2410_05263.biasObjective`: minimax debiasing objective
  `c ↦ max_{1 ≤ i ≤ n} L_{sym}(\hat{Y}_i^b - c)`.
- `Papers.arxiv_2410_05263.biasObjective_eq_abs`: exact reduction of `biasObjective` in the
  large-bias regime to `C_0 + 2 |b - c|`.
- `Papers.arxiv_2410_05263.isMinOn_shiftedAbsObjective`,
  `Papers.arxiv_2410_05263.mem_subgradient_shiftedAbsObjective`: global optimality at `c = b`
  and convex subgradient verification (`-2` for `c < b`, `2` for `c > b`, `0` at `c = b`).
- `Papers.arxiv_2410_05263.subgradientIterate`,
  `Papers.arxiv_2410_05263.subgradientIterate_dist_eq_sub`,
  `Papers.arxiv_2410_05263.subgradientIterate_dist_le_max`,
  `Papers.arxiv_2410_05263.subgradientIterate_convergence_rate`: constant-step-size subgradient
  descent iterates, exact step contraction for `2γ ≤ |b_{eff, k} - b|` (with boundary witness at
  `b_{eff, 0} = b + γ` in `Papers/arxiv_2410_05263/Errata.lean`), and global `O(1/k)` convergence
  to the `2γ`-neighborhood of `b`.

## Source correspondence

From `notemplate.tex` (`arXiv:2410.05263v2`):

- Section 1 (Introduction, bias definition `b = n⁻¹ ∑_{i=1}^n (𝔼[Ŷ_i] - Y_i)`):
  `empiricalBias`, `expectedEmpiricalBias`, `empiricalBias_add_const`.
- Supplementary minimax debiasing and subgradient descent convergence analysis (the debiasing
  subsection in Section 3 is commented out and the appendix is omitted in `notemplate.tex`):
  `biasObjective`, `biasObjective_eq_abs`, `isMinOn_shiftedAbsObjective`, `biasSubgradient`,
  `mem_subgradient_shiftedAbsObjective`, `subgradientIterate`, `subgradientIterate_dist_eq_sub`,
  `subgradientIterate_dist_le_max`, `subgradientIterate_convergence_rate`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_05263

open Finset MeasureTheory

/-! ### Empirical bias definitions (Section 1, Introduction) -/

/-- Sample empirical bias `n⁻¹ ∑_{i=1}^n (\hat{Y}_i - Y_i)` (Section 1, Introduction). -/
def empiricalBias {n : ℕ} (Y Yhat : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (Yhat i - Y i)

/-- Unfolding lemma for `empiricalBias`. -/
theorem empiricalBias_def {n : ℕ} (Y Yhat : Fin n → ℝ) :
    empiricalBias Y Yhat = (n : ℝ)⁻¹ * ∑ i : Fin n, (Yhat i - Y i) :=
  rfl

/-- Expected empirical bias `n⁻¹ ∑_{i=1}^n (\mathbb{E}[\hat{Y}_i] - Y_i)`
(Section 1, Introduction). -/
def expectedEmpiricalBias {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (Yhat : Fin n → Ω → ℝ) (Y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ((∫ ω, Yhat i ω ∂μ) - Y i)

/-- Unfolding lemma for `expectedEmpiricalBias`. -/
theorem expectedEmpiricalBias_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (Yhat : Fin n → Ω → ℝ) (Y : Fin n → ℝ) :
    expectedEmpiricalBias μ Yhat Y = (n : ℝ)⁻¹ * ∑ i : Fin n, ((∫ ω, Yhat i ω ∂μ) - Y i) :=
  rfl

/-- Adding a constant bias `b` to every prediction shifts `empiricalBias` by `+b` when `0 < n`. -/
@[simp]
theorem empiricalBias_add_const {n : ℕ} (hn : 0 < n) (Y Yhat : Fin n → ℝ) (b : ℝ) :
    empiricalBias Y (fun i ↦ Yhat i + b) = empiricalBias Y Yhat + b := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [empiricalBias_def, empiricalBias_def]
  have hsum : ∑ i : Fin n, (Yhat i + b - Y i) = (∑ i : Fin n, (Yhat i - Y i)) + (n : ℝ) * b := by
    simp only [add_sub_right_comm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
  rw [hsum, mul_add, inv_mul_cancel_left₀ hn0]

/-! ### Debiasing objective and reduction to translated absolute value -/

/-- Minimax debiasing objective `c ↦ max_{1 ≤ i ≤ n} L_{sym}(\hat{Y}_i^b - c)`. -/
def biasObjective {P : Type*} {n : ℕ} (hn : 0 < n) (shift : ℝ → P → P)
    (f_lo f_hi : P → ℝ) (Yhat_b : Fin n → P) (Y : Fin n → ℝ) (α c : ℝ) : ℝ :=
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    symLengthOfCal hn f_lo f_hi (fun j ↦ shift (-c) (Yhat_b j)) Y α (shift (-c) (Yhat_b i))

/-- Unfolding lemma for `biasObjective`. -/
theorem biasObjective_def {P : Type*} {n : ℕ} (hn : 0 < n) (shift : ℝ → P → P)
    (f_lo f_hi : P → ℝ) (Yhat_b : Fin n → P) (Y : Fin n → ℝ) (α c : ℝ) :
    biasObjective hn shift f_lo f_hi Yhat_b Y α c =
      @Finset.sup' _ _ _ Finset.univ
        (@Finset.univ_nonempty _ _ (Fin.pos_iff_nonempty.mp hn))
        (fun i ↦
          symLengthOfCal hn f_lo f_hi (fun j ↦ shift (-c) (Yhat_b j)) Y α
            (shift (-c) (Yhat_b i))) :=
  rfl

/-- **Objective reduction**: when `Yhat_b i = shift b (Yhat_0 i)` and the
symmetric quantile adjustment satisfies the large-bias expansion
`q^{b - c} = q^0 + |b - c|`, the debiasing objective reduces to
`max_{1 ≤ i ≤ n} L_{sym}(\hat{Y}_i^0) + 2 |b - c|`. -/
theorem biasObjective_eq_abs {P : Type*} {n : ℕ} (hn : 0 < n)
    {shift : ℝ → P → P} (hshift : ∀ (a b : ℝ) (y : P), shift a (shift b y) = shift (a + b) y)
    {f_lo f_hi : P → ℝ}
    (hlo : IsTranslationEquivariant shift f_lo) (hhi : IsTranslationEquivariant shift f_hi)
    (Yhat_0 : Fin n → P) (Y : Fin n → ℝ) (α b c : ℝ)
    (hlarge : symAdjustment hn f_lo f_hi (fun j ↦ shift (b - c) (Yhat_0 j)) Y α =
      symAdjustment hn f_lo f_hi Yhat_0 Y α + |b - c|) :
    biasObjective hn shift f_lo f_hi (fun j ↦ shift b (Yhat_0 j)) Y α c =
      (@Finset.sup' _ _ _ Finset.univ
        (@Finset.univ_nonempty _ _ (Fin.pos_iff_nonempty.mp hn))
        (fun i ↦ symLengthOfCal hn f_lo f_hi Yhat_0 Y α (Yhat_0 i))) + 2 * |b - c| := by
  have hcomp : (fun j : Fin n ↦ shift (-c) (shift b (Yhat_0 j))) =
      fun j ↦ shift (b - c) (Yhat_0 j) := by
    ext j
    rw [hshift, add_comm (-c) b, ← sub_eq_add_neg]
  have hterm : ∀ i : Fin n,
      symLengthOfCal hn f_lo f_hi (fun j ↦ shift (-c) (shift b (Yhat_0 j))) Y α
          (shift (-c) (shift b (Yhat_0 i))) =
        symLengthOfCal hn f_lo f_hi Yhat_0 Y α (Yhat_0 i) + 2 * |b - c| := by
    intro i
    have hcomp_i : shift (-c) (shift b (Yhat_0 i)) = shift (b - c) (Yhat_0 i) := by
      rw [hshift, add_comm (-c) b, ← sub_eq_add_neg]
    rw [hcomp, hcomp_i, symLengthOfCal_def, symLengthOfCal_def, symLength_def, symLength_def,
      hlo (Yhat_0 i) (b - c), hhi (Yhat_0 i) (b - c), hlarge]
    ring
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    @Finset.univ_nonempty _ _ (Fin.pos_iff_nonempty.mp hn)
  rw [biasObjective_def]
  simp_rw [hterm]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    exact add_le_add_left
      (Finset.le_sup' (fun k ↦ symLengthOfCal hn f_lo f_hi Yhat_0 Y α (Yhat_0 k))
        (Finset.mem_univ i)) _
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne
      (fun k ↦ symLengthOfCal hn f_lo f_hi Yhat_0 Y α (Yhat_0 k))
    rw [hi₀]
    exact Finset.le_sup'
      (fun k ↦ symLengthOfCal hn f_lo f_hi Yhat_0 Y α (Yhat_0 k) + 2 * |b - c|)
      (Finset.mem_univ i₀)

/-! ### Convexity, subgradients, and subgradient descent convergence -/

/-- Shifted absolute-value objective `c ↦ C_0 + 2 |b - c|`. -/
def shiftedAbsObjective (C₀ b c : ℝ) : ℝ :=
  C₀ + 2 * |b - c|

/-- Unfolding lemma for `shiftedAbsObjective`. -/
theorem shiftedAbsObjective_def (C₀ b c : ℝ) :
    shiftedAbsObjective C₀ b c = C₀ + 2 * |b - c| :=
  rfl

/-- `b` is the unique global minimizer of `shiftedAbsObjective C₀ b` over `ℝ`. -/
theorem isMinOn_shiftedAbsObjective (C₀ b : ℝ) :
    IsMinOn (shiftedAbsObjective C₀ b) Set.univ b := by
  intro c _
  simp only [Set.mem_ofPred_eq, shiftedAbsObjective_def, sub_self, abs_zero]
  have habs : 0 ≤ |b - c| := abs_nonneg _
  linarith

/-- Uniqueness of the global minimizer `c = b`. -/
theorem shiftedAbsObjective_eq_min_iff (C₀ b c : ℝ) :
    shiftedAbsObjective C₀ b c = shiftedAbsObjective C₀ b b ↔ c = b := by
  rw [shiftedAbsObjective_def, shiftedAbsObjective_def, sub_self, abs_zero]
  constructor
  · intro h
    have habs : |b - c| = 0 := by linarith
    exact (sub_eq_zero.mp (abs_eq_zero.mp habs)).symm
  · rintro rfl
    simp only [sub_self, abs_zero]

/-- Subgradient of `c ↦ C_0 + 2 |b - c|`: `2` for `c > b`, `-2` for `c < b`,
and `0` at `c = b`. -/
def biasSubgradient (b c : ℝ) : ℝ :=
  if b < c then 2 else if c < b then -2 else 0

/-- Unfolding lemma for `biasSubgradient`. -/
theorem biasSubgradient_def (b c : ℝ) :
    biasSubgradient b c = if b < c then 2 else if c < b then -2 else 0 :=
  rfl

/-- Subgradient inequality for `shiftedAbsObjective C₀ b`: at every `c ∈ ℝ`, `biasSubgradient b c`
is a valid convex subgradient (`f(c) + g (x - c) ≤ f(x)` for all `x ∈ ℝ`). -/
theorem mem_subgradient_shiftedAbsObjective (C₀ b c x : ℝ) :
    shiftedAbsObjective C₀ b c + biasSubgradient b c * (x - c) ≤ shiftedAbsObjective C₀ b x := by
  rw [shiftedAbsObjective_def, shiftedAbsObjective_def, biasSubgradient_def]
  split_ifs with h1 h2
  · rw [abs_of_neg (sub_neg.mpr h1)]
    have hle : x - b ≤ |b - x| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  · rw [abs_of_pos (sub_pos.mpr h2)]
    have hle : b - x ≤ |b - x| := le_abs_self _
    linarith
  · have hcb : c = b := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    subst hcb
    simp only [sub_self, abs_zero, zero_mul, add_zero]
    have habs : 0 ≤ |c - x| := abs_nonneg _
    linarith

/-- Single constant-step subgradient descent update `c ↦ c - γ * g(c)`. -/
def subgradientStep (b γ c : ℝ) : ℝ :=
  c - γ * biasSubgradient b c

/-- Unfolding lemma for `subgradientStep`. -/
theorem subgradientStep_def (b γ c : ℝ) :
    subgradientStep b γ c = c - γ * biasSubgradient b c :=
  rfl

/-- `k`-th iterate `b_{eff, k}` of subgradient descent starting from `c₀` with step size `γ`. -/
def subgradientIterate (b γ c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | k + 1 => subgradientStep b γ (subgradientIterate b γ c₀ k)

/-- Exact single-step distance contraction when `2 * γ ≤ |b_{eff, k} - b|` and `0 ≤ γ`. -/
theorem subgradientIterate_dist_eq_sub {b γ : ℝ} (hγ : 0 ≤ γ) (c₀ : ℝ) (k : ℕ)
    (hfar : 2 * γ ≤ |subgradientIterate b γ c₀ k - b|) :
    |subgradientIterate b γ c₀ (k + 1) - b| = |subgradientIterate b γ c₀ k - b| - 2 * γ := by
  set x := subgradientIterate b γ c₀ k
  have hstep : subgradientIterate b γ c₀ (k + 1) = x - γ * biasSubgradient b x := rfl
  rw [hstep, biasSubgradient_def]
  split_ifs with h1 h2
  · have hpos : 0 < x - b := sub_pos.mpr h1
    rw [abs_of_pos hpos] at hfar ⊢
    rw [abs_of_nonneg (by linarith)]
    ring
  · have hneg : x - b < 0 := sub_neg.mpr h2
    rw [abs_of_neg hneg] at hfar ⊢
    rw [abs_of_nonpos (by linarith)]
    ring
  · have hxb : x = b := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    rw [hxb, sub_self, abs_zero] at hfar
    have hγ0 : γ = 0 := by linarith
    subst hγ0
    rw [hxb]
    simp only [zero_mul, sub_zero, sub_self, abs_zero]
    ring

/-- Global non-expansiveness into the `2γ`-neighborhood: if `|x - b| ≤ 2γ` and `0 < γ`, then
`|subgradientStep b γ x - b| ≤ 2γ`. -/
theorem subgradientStep_dist_le_two_mul {b γ x : ℝ} (hγ : 0 < γ) (hnear : |x - b| ≤ 2 * γ) :
    |subgradientStep b γ x - b| ≤ 2 * γ := by
  rw [subgradientStep, biasSubgradient_def]
  split_ifs with h1 h2
  · rw [abs_of_pos (sub_pos.mpr h1)] at hnear
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_of_neg (sub_neg.mpr h2)] at hnear
    rw [abs_le]
    constructor <;> linarith
  · have hxb : x = b := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    subst hxb
    simp only [mul_zero]
    rw [sub_zero, sub_self, abs_zero]
    linarith

/-- Global iterate bound for all `k : ℕ`:
`|b_{eff, k} - b| ≤ max (|b_{eff, 0} - b| - 2 γ k) (2 γ)`. -/
theorem subgradientIterate_dist_le_max {b γ c₀ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    |subgradientIterate b γ c₀ k - b| ≤ max (|c₀ - b| - 2 * γ * k) (2 * γ) := by
  induction k with
  | zero =>
    simp only [subgradientIterate, Nat.cast_zero, mul_zero, sub_zero]
    exact le_max_left _ _
  | succ k ih =>
    by_cases hfar : 2 * γ ≤ |subgradientIterate b γ c₀ k - b|
    · rw [subgradientIterate_dist_eq_sub hγ.le c₀ k hfar]
      rcases le_max_iff.mp ih with h1 | h2
      · refine le_trans ?_ (le_max_left _ _)
        push_cast
        linarith
      · have heq : |subgradientIterate b γ c₀ k - b| = 2 * γ := le_antisymm h2 hfar
        rw [heq, sub_self]
        exact le_trans (by positivity) (le_max_right _ _)
    · push Not at hfar
      have hstep_le := subgradientStep_dist_le_two_mul hγ hfar.le
      exact hstep_le.trans (le_max_right _ _)

/-- **Subgradient descent convergence rate**: for any step size `γ > 0` and
target tolerance `ε ≥ 2γ`, after `k ≥ (|b_{eff, 0} - b| - ε) / (2γ)` iterations the iterate
satisfies `|b_{eff, k} - b| ≤ ε` (`O(1/k)` convergence). -/
theorem subgradientIterate_convergence_rate {b γ c₀ ε : ℝ}
    (hγ : 0 < γ) (hε : 2 * γ ≤ ε) {k : ℕ}
    (hk : (|c₀ - b| - ε) / (2 * γ) ≤ k) :
    |subgradientIterate b γ c₀ k - b| ≤ ε := by
  have h2γ : 0 < 2 * γ := by positivity
  have hmul : |c₀ - b| - ε ≤ (k : ℝ) * (2 * γ) := (div_le_iff₀ h2γ).mp hk
  have hbound := subgradientIterate_dist_le_max (b := b) (c₀ := c₀) hγ k
  refine hbound.trans (max_le ?_ hε)
  linarith

end Papers.arxiv_2410_05263
