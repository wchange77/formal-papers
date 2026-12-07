module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Służalec, Marcin Łoś, Askold Vilkha,
   Maciej Paszyński, "Python library supporting Discrete Variational Formulations and training
   solutions with Collocation-based Robust Variational Physics Informed Neural Networks
   (DVF-CRVPINN)", arXiv:2604.15398 (v1), https://arxiv.org/abs/2604.15398v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Discrete 1D Hardy Inequalities and Frequency-Adaptive Layer Profile

This module establishes the one-sided and two-sided discrete 1D Hardy inequalities (`hardy1D_le`,
`coneDist`, `twoSidedHardy1D_le`) together with the frequency-adaptive vertical decay depth
`layerDepth`, zero-sum step profile `layerStep`, and cumulative profile `layerProf` used to
construct the spectral boundary-layer streamfunction in `DiscreteBoundaryLayerX`.

## Main declarations

* `Papers.arxiv_2604_15398.hardy1D_le`, `Papers.arxiv_2604_15398.coneDist`,
  `Papers.arxiv_2604_15398.twoSidedHardy1D_le`: one-sided and two-sided discrete 1D Hardy
  inequalities.
* `Papers.arxiv_2604_15398.layerDepth`: frequency-adaptive boundary-layer vertical depth
  $L_{k'} = \max(1, \min(\lfloor (m - 1)/2 \rfloor, \lfloor m / (4 k') \rfloor))$.
* `Papers.arxiv_2604_15398.layerStep`, `Papers.arxiv_2604_15398.layerProf`: zero-mean
  vertical step and cumulative boundary-layer profile.

## Source correspondence

Supports Section 3 (`lem:babuska-aziz`, `lem:div-bound`, `paper.tex`,
`arXiv:2604.15398v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2604_15398

/-! ### 1. Discrete 1D Hardy Inequalities and Corner Distance -/

/-- One-sided discrete 1D Hardy inequality: for any sequence $f : \mathbb{N} \to \mathbb{R}$ with
$f(0) = 0$, $\sum_{i=1}^n (f(i)/i)^2 \le 4 \sum_{i=0}^{n-1} (f(i+1) - f(i))^2$. -/
theorem hardy1D_le (f : ℕ → ℝ) (hf0 : f 0 = 0) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i + 1) / ((i + 1 : ℕ) : ℝ)) ^ 2 ≤
      4 * ∑ i ∈ Finset.range n, (f (i + 1) - f i) ^ 2 := by
  let b : ℕ → ℝ := fun i ↦ if i = 0 then 0 else f i / (i : ℝ)
  have hfb : ∀ i : ℕ, f i = (i : ℝ) * b i := by
    intro i
    rcases i with _ | k
    · simp [hf0, b]
    · have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [b]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (mul_div_cancel₀ _ hk).symm
  have hstep : ∀ i : ℕ,
      b (i + 1) ^ 2 + (((i + 1 : ℕ) : ℝ) * b (i + 1) ^ 2 - (i : ℝ) * b i ^ 2) ≤
        2 * b (i + 1) * (f (i + 1) - f i) := by
    intro i
    rw [hfb (i + 1), hfb i]
    have hsq : 0 ≤ (i : ℝ) * (b (i + 1) - b i) ^ 2 := mul_nonneg (Nat.cast_nonneg i) (sq_nonneg _)
    push_cast
    linarith
  have hsum_step := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) ↦ hstep i
  rw [Finset.sum_add_distrib,
    Finset.sum_range_sub (fun i : ℕ ↦ (i : ℝ) * b i ^ 2) n] at hsum_step
  simp only [Nat.cast_zero, zero_mul, sub_zero] at hsum_step
  have hn_nonneg : 0 ≤ (n : ℝ) * b n ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  have hsum_b : ∑ i ∈ Finset.range n, b (i + 1) ^ 2 ≤
      ∑ i ∈ Finset.range n, 2 * b (i + 1) * (f (i + 1) - f i) := by
    linarith
  have hquad : ∑ i ∈ Finset.range n, 2 * b (i + 1) * (f (i + 1) - f i) ≤
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, b (i + 1) ^ 2 +
        2 * ∑ i ∈ Finset.range n, (f (i + 1) - f i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [sq_nonneg (b (i + 1) - 2 * (f (i + 1) - f i))]
  have hfin : ∑ i ∈ Finset.range n, b (i + 1) ^ 2 ≤
      4 * ∑ i ∈ Finset.range n, (f (i + 1) - f i) ^ 2 := by
    linarith
  refine le_trans (le_of_eq ?_) hfin
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [b]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

/-- Distance to the nearest endpoint $0$ or $m$ clamped below at $1$:
`coneDist m i = max 1 (min i (m - i))`. -/
def coneDist (m i : ℕ) : ℕ :=
  max 1 (min i (m - i))

lemma coneDist_pos (m i : ℕ) : 0 < coneDist m i := by
  dsimp only [coneDist]
  omega

lemma coneDist_le_left {m i : ℕ} (hi : 1 ≤ i) : coneDist m i ≤ i := by
  dsimp only [coneDist]
  omega

lemma coneDist_le_right {m i : ℕ} (hi : i < m) : coneDist m i ≤ m - i := by
  dsimp only [coneDist]
  omega

lemma coneDist_one (m : ℕ) : coneDist m 1 = 1 := by
  dsimp only [coneDist]
  omega

lemma coneDist_sub_one (m : ℕ) : coneDist m (m - 1) = 1 := by
  dsimp only [coneDist]
  omega

lemma coneDist_self (m : ℕ) : coneDist m m = 1 := by
  dsimp only [coneDist]
  omega

lemma coneDist_sub_abs_le (m i : ℕ) :
    ((coneDist m (i + 1) : ℝ) - (coneDist m i : ℝ)) ^ 2 ≤ 1 := by
  have h1 : coneDist m (i + 1) ≤ coneDist m i + 1 := by dsimp only [coneDist]; omega
  have h2 : coneDist m i ≤ coneDist m (i + 1) + 1 := by dsimp only [coneDist]; omega
  have h1' : (coneDist m (i + 1) : ℝ) ≤ (coneDist m i : ℝ) + 1 := by exact_mod_cast h1
  have h2' : (coneDist m i : ℝ) ≤ (coneDist m (i + 1) : ℝ) + 1 := by exact_mod_cast h2
  nlinarith

lemma two_mul_coneDist_ge_succ (m i : ℕ) : coneDist m (i + 1) ≤ 2 * coneDist m i := by
  dsimp only [coneDist]
  omega

lemma two_mul_coneDist_succ_ge (m i : ℕ) : coneDist m i ≤ 2 * coneDist m (i + 1) := by
  dsimp only [coneDist]
  omega

/-- Two-sided discrete 1D Hardy inequality on $[0, m]$ with weight `coneDist m i`: for any
sequence $f : \mathbb{N} \to \mathbb{R}$ vanishing at $0$ and $m$,
$\sum_{i=0}^m (f(i) / \mathrm{coneDist}\, m\, i)^2 \le 8 \sum_{i=0}^{m-1} (f(i+1) - f(i))^2$. -/
theorem twoSidedHardy1D_le {m : ℕ} (f : ℕ → ℝ) (hf0 : f 0 = 0) (hfm : f m = 0) :
    ∑ i ∈ Finset.range (m + 1), (f i / (coneDist m i : ℝ)) ^ 2 ≤
      8 * ∑ i ∈ Finset.range m, (f (i + 1) - f i) ^ 2 := by
  have hleft : ∑ i ∈ Finset.range m, (f (i + 1) / ((i + 1 : ℕ) : ℝ)) ^ 2 ≤
      4 * ∑ i ∈ Finset.range m, (f (i + 1) - f i) ^ 2 :=
    hardy1D_le f hf0 m
  let g : ℕ → ℝ := fun t ↦ f (m - t)
  have hg0 : g 0 = 0 := by simp [g, hfm]
  have hright_raw := hardy1D_le g hg0 m
  have hright_diff : ∑ t ∈ Finset.range m, (g (t + 1) - g t) ^ 2 =
      ∑ i ∈ Finset.range m, (f (i + 1) - f i) ^ 2 := by
    refine Finset.sum_bij (fun t _ ↦ m - 1 - t)
      (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
      (fun t₁ ht₁ t₂ ht₂ h ↦ by
        have h1 := Finset.mem_range.mp ht₁
        have h2 := Finset.mem_range.mp ht₂
        omega)
      (fun i hi ↦ ⟨m - 1 - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by have := Finset.mem_range.mp hi; omega⟩)
      (fun t ht ↦ ?_)
    have ht' := Finset.mem_range.mp ht
    have h1 : m - (t + 1) = m - 1 - t := by omega
    have h2 : m - t = (m - 1 - t) + 1 := by omega
    dsimp only [g]
    rw [h1, h2]
    ring
  rw [hright_diff] at hright_raw
  have hright : ∑ i ∈ Finset.Ico 1 m, (f i / ((m - i : ℕ) : ℝ)) ^ 2 ≤
      4 * ∑ i ∈ Finset.range m, (f (i + 1) - f i) ^ 2 := by
    have hle : ∑ i ∈ Finset.Ico 1 m, (f i / ((m - i : ℕ) : ℝ)) ^ 2 ≤
        ∑ t ∈ Finset.range m, (g (t + 1) / ((t + 1 : ℕ) : ℝ)) ^ 2 := by
      have hsub : ∑ t ∈ Finset.range m, (g (t + 1) / ((t + 1 : ℕ) : ℝ)) ^ 2 =
          ∑ t ∈ Finset.range (m - 1), (g (t + 1) / ((t + 1 : ℕ) : ℝ)) ^ 2 +
            (if 0 < m then (g m / (m : ℝ)) ^ 2 else 0) := by
        rcases m with _ | m'
        · simp
        · rw [Finset.sum_range_succ]
          simp only [Nat.add_sub_cancel, ↓reduceIte, Nat.zero_lt_succ]
      rw [hsub]
      have heq_Ico : ∑ i ∈ Finset.Ico 1 m, (f i / ((m - i : ℕ) : ℝ)) ^ 2 =
          ∑ t ∈ Finset.range (m - 1), (g (t + 1) / ((t + 1 : ℕ) : ℝ)) ^ 2 := by
        refine Finset.sum_bij (fun i _ ↦ m - 1 - i)
          (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega))
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            have h1 := Finset.mem_Ico.mp hi₁
            have h2 := Finset.mem_Ico.mp hi₂
            omega)
          (fun t ht ↦ ⟨m - 1 - t, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp ht; omega),
            by have := Finset.mem_range.mp ht; omega⟩)
          (fun i hi ↦ ?_)
        have hi' := Finset.mem_Ico.mp hi
        dsimp only [g]
        rw [show m - 1 - i + 1 = m - i by omega, show m - (m - i) = i by omega]
      rw [heq_Ico]
      refine le_add_of_nonneg_right ?_
      split_ifs <;> positivity
    exact hle.trans hright_raw
  have hleft_Ico : ∑ i ∈ Finset.Ico 1 m, (f i / (i : ℝ)) ^ 2 ≤
      4 * ∑ i ∈ Finset.range m, (f (i + 1) - f i) ^ 2 := by
    have hle : ∑ i ∈ Finset.Ico 1 m, (f i / (i : ℝ)) ^ 2 ≤
        ∑ i ∈ Finset.range m, (f (i + 1) / ((i + 1 : ℕ) : ℝ)) ^ 2 := by
      rcases m with _ | m'
      · simp
      · have hIco : Finset.Ico 1 (m' + 1) =
            Finset.image (fun j ↦ j + 1) (Finset.range m') := by
          ext i
          simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hi; exact ⟨i - 1, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hIco, Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.sum_range_succ]
        exact le_add_of_nonneg_right (sq_nonneg _)
    exact hle.trans hleft
  have hsum_Ico : ∑ i ∈ Finset.range (m + 1), (f i / (coneDist m i : ℝ)) ^ 2 =
      ∑ i ∈ Finset.Ico 1 m, (f i / (coneDist m i : ℝ)) ^ 2 := by
    rcases m with _ | m'
    · simp [hf0]
    · rw [Finset.sum_range_succ, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m' + 1)]
      simp only [hf0, hfm, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, add_zero]
  rw [hsum_Ico]
  calc ∑ i ∈ Finset.Ico 1 m, (f i / (coneDist m i : ℝ)) ^ 2
      ≤ ∑ i ∈ Finset.Ico 1 m, ((f i / (i : ℝ)) ^ 2 + (f i / ((m - i : ℕ) : ℝ)) ^ 2) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' := Finset.mem_Ico.mp hi
        by_cases hle : i ≤ m - i
        · have hd : coneDist m i = i := by dsimp only [coneDist]; omega
          rw [hd]
          exact le_add_of_nonneg_right (sq_nonneg _)
        · have hd : coneDist m i = m - i := by dsimp only [coneDist]; omega
          rw [hd]
          exact le_add_of_nonneg_left (sq_nonneg _)
    _ = ∑ i ∈ Finset.Ico 1 m, (f i / (i : ℝ)) ^ 2 +
          ∑ i ∈ Finset.Ico 1 m, (f i / ((m - i : ℕ) : ℝ)) ^ 2 := Finset.sum_add_distrib
    _ ≤ 8 * ∑ i ∈ Finset.range m, (f (i + 1) - f i) ^ 2 := by linarith

/-! ### 2. Frequency-Adaptive Vertical Profile `layerStep` and `layerProf` -/

/-- Frequency-adaptive vertical decay depth $L_{k'} = \max(1, \min(\lfloor (m - 1)/2 \rfloor,
\lfloor m / (4 k') \rfloor))$. -/
def layerDepth (m k' : ℕ) : ℕ :=
  max 1 (min ((m - 1) / 2) (m / (4 * k')))

lemma layerDepth_pos (m k' : ℕ) : 1 ≤ layerDepth m k' :=
  le_max_left 1 _

lemma two_mul_layerDepth_le {m : ℕ} (hm : 3 ≤ m) (k' : ℕ) :
    2 * layerDepth m k' ≤ m - 1 := by
  dsimp only [layerDepth]
  have h1 : 1 ≤ (m - 1) / 2 := by omega
  have h2 : min ((m - 1) / 2) (m / (4 * k')) ≤ (m - 1) / 2 := min_le_left _ _
  have h3 : max 1 (min ((m - 1) / 2) (m / (4 * k'))) ≤ (m - 1) / 2 := max_le h1 h2
  omega

lemma layerDepth_le_div {m k' : ℕ} (hk : 1 ≤ k') (hkm : k' < m) :
    (layerDepth m k' : ℝ) ≤ (m : ℝ) / (k' : ℝ) := by
  dsimp only [layerDepth]
  have hk_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk
  by_cases hm4 : m < 4 * k'
  · have hdiv0 : m / (4 * k') = 0 := Nat.div_eq_of_lt hm4
    have hmax : max 1 (min ((m - 1) / 2) (m / (4 * k'))) = 1 := by
      rw [hdiv0]; omega
    rw [hmax, Nat.cast_one, le_div_iff₀ hk_pos, one_mul]
    exact Nat.cast_le.mpr hkm.le
  · have hm4' : 4 * k' ≤ m := Nat.le_of_not_lt hm4
    have h1 : 1 ≤ m / (4 * k') := Nat.div_pos hm4' (by omega)
    have hmin : min ((m - 1) / 2) (m / (4 * k')) ≤ m / (4 * k') := min_le_right _ _
    have hle : max 1 (min ((m - 1) / 2) (m / (4 * k'))) ≤ m / (4 * k') := max_le h1 hmin
    have hnat : max 1 (min ((m - 1) / 2) (m / (4 * k'))) * k' ≤ m := by
      calc max 1 (min ((m - 1) / 2) (m / (4 * k'))) * k'
          ≤ (m / (4 * k')) * k' := Nat.mul_le_mul_right k' hle
        _ ≤ (m / (4 * k')) * (4 * k') := Nat.mul_le_mul_left _ (by omega)
        _ ≤ m := Nat.div_mul_le_self m (4 * k')
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hnat

lemma inv_layerDepth_le {m k' : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k') :
    (1 : ℝ) / (layerDepth m k' : ℝ) ≤ 8 * (k' : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (layerDepth m k' : ℝ) := Nat.cast_pos.mpr (layerDepth_pos m k')
  rw [div_le_div_iff₀ hL_pos hm_pos, one_mul]
  have hnat : m ≤ 8 * k' * layerDepth m k' := by
    dsimp only [layerDepth]
    have hhalf : m ≤ 4 * ((m - 1) / 2) := by omega
    have hk_half : m ≤ 4 * k' * ((m - 1) / 2) := by
      calc m ≤ 4 * ((m - 1) / 2) := hhalf
        _ ≤ 4 * ((m - 1) / 2) * k' := Nat.le_mul_of_pos_right _ hk
        _ = 4 * k' * ((m - 1) / 2) := by ring
    have hdiv : m ≤ 8 * k' * max 1 (m / (4 * k')) := by
      by_cases hm4 : m < 4 * k'
      · have hle1 : 1 ≤ max 1 (m / (4 * k')) := le_max_left 1 _
        calc m ≤ 4 * k' := hm4.le
          _ ≤ 8 * k' * 1 := by omega
          _ ≤ 8 * k' * max 1 (m / (4 * k')) := Nat.mul_le_mul_left _ hle1
      · have hm4' : 4 * k' ≤ m := Nat.le_of_not_lt hm4
        have hlt : m < (m / (4 * k') + 1) * (4 * k') := by
          have hdm := Nat.div_add_mod m (4 * k')
          have hmod := Nat.mod_lt m (by omega : 0 < 4 * k')
          linarith [show (m / (4 * k') + 1) * (4 * k') =
            4 * k' * (m / (4 * k')) + 4 * k' by ring]
        have h2 : m / (4 * k') + 1 ≤ 2 * (m / (4 * k')) := by
          have : 1 ≤ m / (4 * k') := Nat.div_pos hm4' (by omega)
          omega
        calc m ≤ (m / (4 * k') + 1) * (4 * k') := hlt.le
          _ ≤ (2 * (m / (4 * k'))) * (4 * k') := Nat.mul_le_mul_right _ h2
          _ = 8 * k' * (m / (4 * k')) := by ring
          _ ≤ 8 * k' * max 1 (m / (4 * k')) := Nat.mul_le_mul_left _ (le_max_right 1 _)
    by_cases hbranch : (m - 1) / 2 ≤ m / (4 * k')
    · have hmin : min ((m - 1) / 2) (m / (4 * k')) = (m - 1) / 2 := min_eq_left hbranch
      rw [hmin]
      have hmax : (m - 1) / 2 ≤ max 1 ((m - 1) / 2) := le_max_right 1 _
      calc m ≤ 4 * k' * ((m - 1) / 2) := hk_half
        _ ≤ 8 * k' * ((m - 1) / 2) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 8 * k' * max 1 ((m - 1) / 2) := Nat.mul_le_mul_left _ hmax
    · have hmin : min ((m - 1) / 2) (m / (4 * k')) = m / (4 * k') :=
        min_eq_right (Nat.le_of_not_ge hbranch)
      rw [hmin]
      exact hdiv
  calc (m : ℝ) ≤ ((8 * k' * layerDepth m k' : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    _ = 8 * (k' : ℝ) * (layerDepth m k' : ℝ) := by push_cast; ring

private def decayB1 (L r : ℕ) : ℝ :=
  if 1 ≤ r ∧ r ≤ L then ((L + 1 - r : ℕ) : ℝ) / (L : ℝ) else 0

private def decayB2 (L r : ℕ) : ℝ :=
  if 1 ≤ r ∧ r ≤ L + 1 then ((r - 1 : ℕ) : ℝ) / (L : ℝ)
  else if L + 1 < r ∧ r ≤ 2 * L then ((2 * L + 1 - r : ℕ) : ℝ) / (L : ℝ)
  else 0

/-- Vertical step profile for mode depth $L$. Satisfies `layerStep L 0 = 0`, `layerStep L 1 = 1`,
zero net sum over $[1, 2L]$, `|layerStep L r| ≤ 1`, and $O(1/L)$ finite differences. -/
def layerStep (L r : ℕ) : ℝ :=
  decayB1 L r - (((L : ℝ) + 1) / (2 * (L : ℝ))) * decayB2 L r

@[simp]
lemma layerStep_zero (L : ℕ) : layerStep L 0 = 0 := by
  simp [layerStep, decayB1, decayB2]

lemma layerStep_one {L : ℕ} (hL : 1 ≤ L) : layerStep L 1 = 1 := by
  have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  simp [layerStep, decayB1, decayB2, hL, hL_ne]

lemma layerStep_of_gt {L r : ℕ} (hL : 1 ≤ L) (hr : 2 * L < r) : layerStep L r = 0 := by
  have h1 : ¬(1 ≤ r ∧ r ≤ L) := by omega
  have h2 : ¬(1 ≤ r ∧ r ≤ L + 1) := by omega
  have h3 : ¬(L + 1 < r ∧ r ≤ 2 * L) := by omega
  dsimp only [layerStep, decayB1, decayB2]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
    ite_eq_right_iff.mpr fun h ↦ absurd h h3, mul_zero, sub_zero]

private lemma decayB1_nonneg (L r : ℕ) : 0 ≤ decayB1 L r := by
  dsimp only [decayB1]
  split_ifs <;> positivity

private lemma decayB1_le_one {L : ℕ} (hL : 1 ≤ L) (r : ℕ) : decayB1 L r ≤ 1 := by
  dsimp only [decayB1]
  split_ifs with hr
  · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    rw [div_le_one hL_pos]
    exact_mod_cast (by omega : L + 1 - r ≤ L)
  · norm_num

private lemma decayB2_nonneg (L r : ℕ) : 0 ≤ decayB2 L r := by
  dsimp only [decayB2]
  split_ifs <;> positivity

private lemma decayB2_le_one {L : ℕ} (hL : 1 ≤ L) (r : ℕ) : decayB2 L r ≤ 1 := by
  dsimp only [decayB2]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  split_ifs with hr1 hr2
  · rw [div_le_one hL_pos]
    exact_mod_cast (by omega : r - 1 ≤ L)
  · rw [div_le_one hL_pos]
    exact_mod_cast (by omega : 2 * L + 1 - r ≤ L)
  · norm_num

lemma abs_layerStep_le {L : ℕ} (hL : 1 ≤ L) (r : ℕ) : |layerStep L r| ≤ 1 := by
  dsimp only [layerStep]
  have h10 := decayB1_nonneg L r
  have h11 := decayB1_le_one hL r
  have h20 := decayB2_nonneg L r
  have h21 := decayB2_le_one hL r
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hc0 : 0 ≤ (((L : ℝ) + 1) / (2 * (L : ℝ))) := by positivity
  have hc1 : (((L : ℝ) + 1) / (2 * (L : ℝ))) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hL' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hlo : -1 ≤ decayB1 L r - (((L : ℝ) + 1) / (2 * (L : ℝ))) * decayB2 L r := by
    nlinarith
  have hhi : decayB1 L r - (((L : ℝ) + 1) / (2 * (L : ℝ))) * decayB2 L r ≤ 1 := by
    nlinarith
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma abs_decayB1_succ_sub_le {L r : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r) :
    |decayB1 L (r + 1) - decayB1 L r| ≤ 1 / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  dsimp only [decayB1]
  by_cases hrL : r < L
  · have hc1 : 1 ≤ r + 1 ∧ r + 1 ≤ L := by omega
    have hc0 : 1 ≤ r ∧ r ≤ L := by omega
    simp only [hc1, hc0, and_self, ↓reduceIte]
    have hdiff : ((L + 1 - (r + 1) : ℕ) : ℝ) - ((L + 1 - r : ℕ) : ℝ) = -1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [← sub_div, hdiff, abs_div, abs_neg, abs_one, abs_of_pos hL_pos]
  · by_cases heq : r = L
    · subst heq
      have hc1 : ¬(1 ≤ r + 1 ∧ r + 1 ≤ r) := by omega
      have hc0 : 1 ≤ r ∧ r ≤ r := by omega
      simp only [hc1, hc0, and_self, ↓reduceIte, zero_sub, abs_neg, Nat.add_sub_cancel_left,
        Nat.cast_one, abs_div, abs_one, abs_of_pos hL_pos, le_refl]
    · have hc1 : ¬(1 ≤ r + 1 ∧ r + 1 ≤ L) := by omega
      have hc0 : ¬(1 ≤ r ∧ r ≤ L) := by omega
      simp only [hc1, hc0, ↓reduceIte, sub_self, abs_zero]
      positivity

private lemma abs_decayB2_succ_sub_le {L r : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r) :
    |decayB2 L (r + 1) - decayB2 L r| ≤ 1 / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  dsimp only [decayB2]
  by_cases hrL : r ≤ L
  · have hc1 : 1 ≤ r + 1 ∧ r + 1 ≤ L + 1 := by omega
    have hc0 : 1 ≤ r ∧ r ≤ L + 1 := by omega
    simp only [hc1, hc0, and_self, ↓reduceIte]
    have hdiff : ((r + 1 - 1 : ℕ) : ℝ) - ((r - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.add_sub_cancel, Nat.cast_sub hr]
      push_cast; ring
    rw [← sub_div, hdiff, abs_div, abs_one, abs_of_pos hL_pos]
  · by_cases heq : r = L + 1
    · subst heq
      by_cases hL1 : L = 1
      · subst hL1
        norm_num
      · have hL2 : 2 ≤ L := by omega
        have hc1a : ¬(1 ≤ L + 1 + 1 ∧ L + 1 + 1 ≤ L + 1) := by omega
        have hc1b : L + 1 < L + 1 + 1 ∧ L + 1 + 1 ≤ 2 * L := by omega
        have hc0 : 1 ≤ L + 1 ∧ L + 1 ≤ L + 1 := by omega
        simp only [hc1a, hc1b, hc0, and_self, ↓reduceIte]
        have hdiff : ((2 * L + 1 - (L + 1 + 1) : ℕ) : ℝ) - ((L + 1 - 1 : ℕ) : ℝ) = -1 := by
          rw [Nat.cast_sub (by omega), Nat.add_sub_cancel]
          push_cast; ring
        rw [← sub_div, hdiff, abs_div, abs_neg, abs_one, abs_of_pos hL_pos]
    · by_cases hr2L : r < 2 * L
      · have hc1a : ¬(1 ≤ r + 1 ∧ r + 1 ≤ L + 1) := by omega
        have hc1b : L + 1 < r + 1 ∧ r + 1 ≤ 2 * L := by omega
        have hc0a : ¬(1 ≤ r ∧ r ≤ L + 1) := by omega
        have hc0b : L + 1 < r ∧ r ≤ 2 * L := by omega
        simp only [hc1a, hc1b, hc0a, hc0b, and_self, ↓reduceIte]
        have hdiff : ((2 * L + 1 - (r + 1) : ℕ) : ℝ) - ((2 * L + 1 - r : ℕ) : ℝ) = -1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        rw [← sub_div, hdiff, abs_div, abs_neg, abs_one, abs_of_pos hL_pos]
      · by_cases heq2 : r = 2 * L
        · rw [heq2]
          have hL2 : 2 ≤ L := by omega
          have hc1a : ¬(1 ≤ 2 * L + 1 ∧ 2 * L + 1 ≤ L + 1) := by omega
          have hc1b : ¬(L + 1 < 2 * L + 1 ∧ 2 * L + 1 ≤ 2 * L) := by omega
          have hc0a : ¬(1 ≤ 2 * L ∧ 2 * L ≤ L + 1) := by omega
          have hc0b : L + 1 < 2 * L ∧ 2 * L ≤ 2 * L := by omega
          simp only [hc1a, hc1b, hc0a, hc0b, and_self, ↓reduceIte, zero_sub, abs_neg,
            Nat.add_sub_cancel_left, Nat.cast_one, abs_div, abs_one, abs_of_pos hL_pos, le_refl]
        · have hc1a : ¬(1 ≤ r + 1 ∧ r + 1 ≤ L + 1) := by omega
          have hc1b : ¬(L + 1 < r + 1 ∧ r + 1 ≤ 2 * L) := by omega
          have hc0a : ¬(1 ≤ r ∧ r ≤ L + 1) := by omega
          have hc0b : ¬(L + 1 < r ∧ r ≤ 2 * L) := by omega
          simp only [hc1a, hc1b, hc0a, hc0b, ↓reduceIte, sub_self, abs_zero]
          positivity

lemma abs_layerStep_succ_sub_le {L r : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r) :
    |layerStep L (r + 1) - layerStep L r| ≤ 2 / (L : ℝ) := by
  have h1 := abs_decayB1_succ_sub_le hL hr
  have h2 := abs_decayB2_succ_sub_le hL hr
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hc0 : 0 ≤ (((L : ℝ) + 1) / (2 * (L : ℝ))) := by positivity
  have hc1 : (((L : ℝ) + 1) / (2 * (L : ℝ))) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hL' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have heq : layerStep L (r + 1) - layerStep L r =
      (decayB1 L (r + 1) - decayB1 L r) -
        (((L : ℝ) + 1) / (2 * (L : ℝ))) * (decayB2 L (r + 1) - decayB2 L r) := by
    dsimp only [layerStep]; ring
  rw [heq]
  calc |(decayB1 L (r + 1) - decayB1 L r) -
          (((L : ℝ) + 1) / (2 * (L : ℝ))) * (decayB2 L (r + 1) - decayB2 L r)|
      ≤ |decayB1 L (r + 1) - decayB1 L r| +
          |(((L : ℝ) + 1) / (2 * (L : ℝ))) * (decayB2 L (r + 1) - decayB2 L r)| :=
        abs_sub _ _
    _ = |decayB1 L (r + 1) - decayB1 L r| +
          (((L : ℝ) + 1) / (2 * (L : ℝ))) * |decayB2 L (r + 1) - decayB2 L r| := by
        rw [abs_mul, abs_of_nonneg hc0]
    _ ≤ 1 / (L : ℝ) + 1 * (1 / (L : ℝ)) :=
        add_le_add h1 (mul_le_mul hc1 h2 (abs_nonneg _) zero_le_one)
    _ = 2 / (L : ℝ) := by ring

private lemma sum_range_cast_nat (n : ℕ) :
    ∑ t ∈ Finset.range n, (t : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_layerStep_eq_zero {L : ℕ} (hL : 1 ≤ L) :
    ∑ r ∈ Finset.Ico 1 (2 * L + 1), layerStep L r = 0 := by
  have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  have hb1 : ∑ r ∈ Finset.Ico 1 (2 * L + 1), decayB1 L r = ((L : ℝ) + 1) / 2 := by
    have hsplit : Finset.Ico 1 (2 * L + 1) =
        Finset.Ico 1 (L + 1) ∪ Finset.Ico (L + 1) (2 * L + 1) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico 1 (L + 1)) (Finset.Ico (L + 1) (2 * L + 1)) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ r ∈ Finset.Ico (L + 1) (2 * L + 1), decayB1 L r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr' := Finset.mem_Ico.mp hr
      dsimp only [decayB1]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    rw [htail, add_zero]
    have hhead : ∑ r ∈ Finset.Ico 1 (L + 1), decayB1 L r =
        (∑ t ∈ Finset.range L, ((t + 1 : ℕ) : ℝ)) / (L : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_bij (fun r _ ↦ L - r)
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          have h1 := Finset.mem_Ico.mp hr₁
          have h2 := Finset.mem_Ico.mp hr₂
          omega)
        (fun t ht ↦ ⟨L - t, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp ht; omega),
          by have := Finset.mem_range.mp ht; omega⟩)
        (fun r hr ↦ ?_)
      have hr' := Finset.mem_Ico.mp hr
      simp only [decayB1, hr'.1, (by omega : r ≤ L), and_self, ↓reduceIte]
      congr 2
      omega
    rw [hhead]
    have hsum_t : ∑ t ∈ Finset.range L, ((t + 1 : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
      have hcongr : ∑ t ∈ Finset.range L, ((t + 1 : ℕ) : ℝ) =
          ∑ t ∈ Finset.range L, ((t : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun t _ ↦ by push_cast; ring
      rw [hcongr, Finset.sum_add_distrib, sum_range_cast_nat]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    rw [hsum_t]
    field_simp [hL_ne]
  have hb2 : ∑ r ∈ Finset.Ico 1 (2 * L + 1), decayB2 L r = (L : ℝ) := by
    have hsplit : Finset.Ico 1 (2 * L + 1) =
        Finset.Ico 1 (L + 2) ∪ Finset.Ico (L + 2) (2 * L + 1) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico 1 (L + 2)) (Finset.Ico (L + 2) (2 * L + 1)) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead : ∑ r ∈ Finset.Ico 1 (L + 2), decayB2 L r =
        (∑ t ∈ Finset.range (L + 1), (t : ℝ)) / (L : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_bij (fun r _ ↦ r - 1)
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          have h1 := Finset.mem_Ico.mp hr₁
          have h2 := Finset.mem_Ico.mp hr₂
          omega)
        (fun t ht ↦ ⟨t + 1, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp ht; omega),
          Nat.add_sub_cancel t 1⟩)
        (fun r hr ↦ ?_)
      have hr' := Finset.mem_Ico.mp hr
      simp only [decayB2, hr'.1, (by omega : r ≤ L + 1), and_self, ↓reduceIte]
    have htail : ∑ r ∈ Finset.Ico (L + 2) (2 * L + 1), decayB2 L r =
        (∑ t ∈ Finset.range (L - 1), ((t + 1 : ℕ) : ℝ)) / (L : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_bij (fun r _ ↦ 2 * L - r)
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          have h1 := Finset.mem_Ico.mp hr₁
          have h2 := Finset.mem_Ico.mp hr₂
          omega)
        (fun t ht ↦ ⟨2 * L - t, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp ht; omega),
          by have := Finset.mem_range.mp ht; omega⟩)
        (fun r hr ↦ ?_)
      have hr' := Finset.mem_Ico.mp hr
      have hc1 : ¬(1 ≤ r ∧ r ≤ L + 1) := by omega
      have hc2 : L + 1 < r ∧ r ≤ 2 * L := by omega
      simp only [decayB2, hc1, hc2, and_self, ↓reduceIte]
      congr 2
      omega
    rw [hhead, htail, sum_range_cast_nat]
    have hsum_t : ∑ t ∈ Finset.range (L - 1), ((t + 1 : ℕ) : ℝ) =
        ((L : ℝ) - 1) * (L : ℝ) / 2 := by
      have hcongr : ∑ t ∈ Finset.range (L - 1), ((t + 1 : ℕ) : ℝ) =
          ∑ t ∈ Finset.range (L - 1), ((t : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun t _ ↦ by push_cast; ring
      rw [hcongr, Finset.sum_add_distrib, sum_range_cast_nat]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hL, Nat.cast_one]
      ring
    rw [hsum_t]
    push_cast
    field_simp [hL_ne]
    ring
  simp only [layerStep, Finset.sum_sub_distrib, ← Finset.mul_sum, hb1, hb2]
  field_simp [hL_ne]
  ring

/-- Cumulative vertical boundary-layer profile
`layerProf L j = ∑ r ∈ Ico 1 (j + 1), layerStep L r`. -/
def layerProf (L j : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 (j + 1), layerStep L r

@[simp]
lemma layerProf_zero (L : ℕ) : layerProf L 0 = 0 := by
  simp [layerProf]

lemma layerProf_one {L : ℕ} (hL : 1 ≤ L) : layerProf L 1 = 1 := by
  have heq : Finset.Ico 1 (1 + 1) = {1} := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [layerProf, heq, Finset.sum_singleton, layerStep_one hL]

lemma layerProf_succ (L j : ℕ) :
    layerProf L (j + 1) - layerProf L j = layerStep L (j + 1) := by
  dsimp only [layerProf]
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1), add_sub_cancel_left]

lemma layerProf_of_ge {L j : ℕ} (hL : 1 ≤ L) (hj : 2 * L ≤ j) : layerProf L j = 0 := by
  dsimp only [layerProf]
  have hsplit : Finset.Ico 1 (j + 1) =
      Finset.Ico 1 (2 * L + 1) ∪ Finset.Ico (2 * L + 1) (j + 1) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 1 (2 * L + 1)) (Finset.Ico (2 * L + 1) (j + 1)) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, sum_layerStep_eq_zero hL, zero_add]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  exact layerStep_of_gt hL (Finset.mem_Ico.mp hr).1

lemma abs_layerProf_le {L : ℕ} (hL : 1 ≤ L) (j : ℕ) : |layerProf L j| ≤ 2 * (L : ℝ) := by
  by_cases hj : 2 * L ≤ j
  · rw [layerProf_of_ge hL hj, abs_zero]
    positivity
  · dsimp only [layerProf]
    calc |∑ r ∈ Finset.Ico 1 (j + 1), layerStep L r|
        ≤ ∑ r ∈ Finset.Ico 1 (j + 1), |layerStep L r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.Ico 1 (j + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ abs_layerStep_le hL r
      _ = (j : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      _ ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * L)

end Papers.arxiv_2604_15398
