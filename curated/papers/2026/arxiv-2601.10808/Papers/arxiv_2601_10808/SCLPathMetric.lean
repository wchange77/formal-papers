module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Chernikov, Peter Trifonov,
   "Efficient LLR-Domain Decoding of ABS+ Polar Codes", arXiv:2601.10808 (v2),
   https://arxiv.org/abs/2601.10808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import Papers.arxiv_2601_10808.Subchannels

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LLR-Domain SCL Path Metric, Decoder, and ML Optimality (Proposition 1)

This module formalizes the LLR-domain successive cancellation list (SCL) path metric
(`\label{eq:path-metrics}`, Section 2.3), the telescoping exact log-likelihood identity linking
accumulated path metrics to block transition probabilities, the LLR-domain SCL decoding algorithm
(Section 3.5), and Proposition 1 (`\label{subsect:llr-scl}`, `arXiv:2601.10808v2`): with list size
$L \ge 2^{2^m - |\mathcal{F}|}$ (for a $k$-dimensional ABS+ polar code with
$k = 2^m - |\mathcal{F}|$ non-frozen bits), the LLR-domain SCL decoder performs maximum-likelihood
(ML) decoding on `InformationTheory.IsMLDecoder` over `InformationTheory.dmcExtend`.

## Main declarations

* `Papers.arxiv_2601_10808.pathMetricUpdate`,
  `Papers.arxiv_2601_10808.pathMetricUpdate_zero`,
  `Papers.arxiv_2601_10808.pathMetricUpdate_one`
* `Papers.arxiv_2601_10808.prefixMaxBlockProb`,
  `Papers.arxiv_2601_10808.pathMetricPrefix`, `Papers.arxiv_2601_10808.pathMetric`
* `Papers.arxiv_2601_10808.pathMetricPrefix_eq_log_sub_log`,
  `Papers.arxiv_2601_10808.pathMetric_eq_log_max_sub_log`,
  `Papers.arxiv_2601_10808.pathMetric_le_iff_absBlockProb_le`
* `Papers.arxiv_2601_10808.sclStep`, `Papers.arxiv_2601_10808.sclRunList`,
  `Papers.arxiv_2601_10808.sclDecodeMsg`, `Papers.arxiv_2601_10808.sclDecodeCodeword`,
  `Papers.arxiv_2601_10808.absSCLDecodeMsg`, `Papers.arxiv_2601_10808.absSCLDecodeCodeword`,
  `Papers.arxiv_2601_10808.card_validMessage_eq`,
  `Papers.arxiv_2601_10808.absSCLDecoder`
* `Papers.arxiv_2601_10808.absSCLDecode_isMLDecoder`,
  `Papers.arxiv_2601_10808.sclDecode_isMLDecoder`,
  `Papers.arxiv_2601_10808.exists_fig2CodeSpec_bsc_sclDecode_isMLDecoder`

## Source correspondence

* Section 2.3: `pathMetricUpdate`, `pathMetricPrefix`, `pathMetric`.
* Section 3.5 (`\label{subsect:llr-scl}`, Proposition 1): `sclStep`, `sclRunList`,
  `sclDecodeMsg`, `sclDecodeCodeword`, `card_validMessage_eq`, `absSCLDecode_isMLDecoder`,
  `sclDecode_isMLDecoder`.
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset
open scoped BigOperators

private theorem zmod_two_cases {P : ZMod 2 → Prop} (h0 : P 0) (h1 : P 1) :
    ∀ x : ZMod 2, P x := by
  intro x
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl
  · exact h0
  · exact h1

/-! ### Path metric update -/

/-- LLR-domain SCL path metric update:
$$PM_i^{(l')} = \begin{cases}
  PM_{i-1}^{(l)}, & \hat u_i = \frac{1}{2}(1 - \mathrm{sgn}(\alpha)), \\
  PM_{i-1}^{(l)} + |\alpha|, & \text{otherwise}.
\end{cases}$$ -/
noncomputable def pathMetricUpdate (pm alpha : ℝ) (u : ZMod 2) : ℝ :=
  if ((if u = 0 then (0 : ℝ) else 1) = (1 - Real.sign alpha) / 2) then pm else pm + |alpha|

/-- Definitional unfolding of `pathMetricUpdate`. -/
theorem pathMetricUpdate_def (pm alpha : ℝ) (u : ZMod 2) :
    pathMetricUpdate pm alpha u =
      if ((if u = 0 then (0 : ℝ) else 1) = (1 - Real.sign alpha) / 2) then pm else pm + |alpha| :=
  by rfl

/-- Path metric update when deciding `u = 0`: `pm + max 0 (-alpha)`. -/
@[simp]
theorem pathMetricUpdate_zero (pm alpha : ℝ) :
    pathMetricUpdate pm alpha 0 = pm + max 0 (-alpha) := by
  rw [pathMetricUpdate_def]
  simp only [↓reduceIte]
  rcases lt_trichotomy alpha 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
    have hne : (0 : ℝ) ≠ (1 - (-1 : ℝ)) / 2 := by norm_num
    rw [ite_eq_right hne, max_eq_right (by linarith)]
  · rw [Real.sign_zero, abs_zero]
    have hne : (0 : ℝ) ≠ (1 - (0 : ℝ)) / 2 := by norm_num
    rw [ite_eq_right hne, add_zero, neg_zero, max_self, add_zero]
  · rw [Real.sign_of_pos hpos]
    have heq : (0 : ℝ) = (1 - (1 : ℝ)) / 2 := by norm_num
    rw [ite_eq_left heq, max_eq_left (by linarith), add_zero]

/-- Path metric update when deciding `u = 1`: `pm + max 0 alpha`. -/
@[simp]
theorem pathMetricUpdate_one (pm alpha : ℝ) :
    pathMetricUpdate pm alpha 1 = pm + max 0 alpha := by
  rw [pathMetricUpdate_def]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte]
  rcases lt_trichotomy alpha 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg]
    have heq : (1 : ℝ) = (1 - (-1 : ℝ)) / 2 := by norm_num
    rw [ite_eq_left heq, max_eq_left hneg.le, add_zero]
  · rw [Real.sign_zero, abs_zero]
    have hne : (1 : ℝ) ≠ (1 - (0 : ℝ)) / 2 := by norm_num
    rw [ite_eq_right hne, add_zero, max_self, add_zero]
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
    have hne : (1 : ℝ) ≠ (1 - (1 : ℝ)) / 2 := by norm_num
    rw [ite_eq_right hne, max_eq_right hpos.le]

/-- Every path metric update is monotone nondecreasing in the accumulated metric. -/
theorem le_pathMetricUpdate (pm alpha : ℝ) (u : ZMod 2) :
    pm ≤ pathMetricUpdate pm alpha u := by
  induction u using zmod_two_cases
  · simp
  · simp

/-! ### Prefix max block probabilities and telescoping formula -/

/-- Maximum of `absBlockProb layers m W y` over all suffix completions after fixing the first `k`
bits of `u` (for `k ≤ 2 ^ m`). -/
noncomputable def prefixMaxBlockProb {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    (k : ℕ) : ℝ :=
  if hk : k ≤ 2 ^ m then
    Finset.univ.sup' Finset.univ_nonempty fun t : Fin (2 ^ m - k) → ZMod 2 ↦
      absBlockProb layers m W y
        (fun j ↦ if h : j.val < k then u ⟨j.val, by omega⟩ else t ⟨j.val - k, by omega⟩)
  else 0

/-- Definitional unfolding of `prefixMaxBlockProb`. -/
theorem prefixMaxBlockProb_def {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    (k : ℕ) :
    prefixMaxBlockProb layers m W y u k =
      if hk : k ≤ 2 ^ m then
        Finset.univ.sup' Finset.univ_nonempty fun t : Fin (2 ^ m - k) → ZMod 2 ↦
          absBlockProb layers m W y
            (fun j ↦ if h : j.val < k then u ⟨j.val, by omega⟩ else t ⟨j.val - k, by omega⟩)
      else 0 := by
  rfl

/-- Strict channel positivity implies strict positivity of `prefixMaxBlockProb` for `k ≤ 2 ^ m`. -/
theorem prefixMaxBlockProb_pos {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a) (y : Fin (2 ^ m) → Y)
    (u : Fin (2 ^ m) → ZMod 2) {k : ℕ} (hk : k ≤ 2 ^ m) :
    0 < prefixMaxBlockProb layers m W y u k := by
  rw [prefixMaxBlockProb_def, dite_eq_left hk]
  exact lt_of_lt_of_le (absBlockProb_pos layers m hW y _)
    (Finset.le_sup' (fun t : Fin (2 ^ m - k) → ZMod 2 ↦
      absBlockProb layers m W y
        (fun j ↦ if h : j.val < k then u ⟨j.val, by omega⟩ else t ⟨j.val - k, by omega⟩))
      (Finset.mem_univ default))

/-- At `k = 0`, `prefixMaxBlockProb` equals the global maximum of `absBlockProb layers m W y`
over all `2 ^ m`-bit message vectors. -/
theorem prefixMaxBlockProb_zero {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) :
    prefixMaxBlockProb layers m W y u 0 =
      Finset.univ.sup' Finset.univ_nonempty (absBlockProb layers m W y) := by
  rw [prefixMaxBlockProb_def, dite_eq_left (Nat.zero_le _)]
  let e : (Fin (2 ^ m - 0) → ZMod 2) ≃ (Fin (2 ^ m) → ZMod 2) :=
    Equiv.piCongrLeft (fun _ ↦ ZMod 2) (finCongr (Nat.sub_zero (2 ^ m)))
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun t _ ↦ ?_
    have heq : (fun j : Fin (2 ^ m) ↦
        if h : j.val < 0 then u ⟨j.val, by omega⟩ else t ⟨j.val - 0, by omega⟩) = e t := by
      ext j
      simp [e]
    rw [heq]
    exact Finset.le_sup' (absBlockProb layers m W y) (Finset.mem_univ (e t))
  · refine Finset.sup'_le _ _ fun v _ ↦ ?_
    have heq : (fun j : Fin (2 ^ m) ↦
        if h : j.val < 0 then u ⟨j.val, by omega⟩ else (e.symm v) ⟨j.val - 0, by omega⟩) = v := by
      ext j
      change (e (e.symm v)) j = v j
      rw [e.apply_symm_apply]
    have hle := Finset.le_sup' (fun t : Fin (2 ^ m - 0) → ZMod 2 ↦
      absBlockProb layers m W y
        (fun j ↦ if h : j.val < 0 then u ⟨j.val, by omega⟩ else t ⟨j.val - 0, by omega⟩))
      (Finset.mem_univ (e.symm v))
    rwa [heq] at hle

/-- At `k = 2 ^ m`, `prefixMaxBlockProb` reduces to `absBlockProb layers m W y u`. -/
theorem prefixMaxBlockProb_two_pow {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) :
    prefixMaxBlockProb layers m W y u (2 ^ m) = absBlockProb layers m W y u := by
  rw [prefixMaxBlockProb_def, dite_eq_left le_rfl]
  have hconst : ∀ t : Fin (2 ^ m - 2 ^ m) → ZMod 2,
      (fun j : Fin (2 ^ m) ↦
        if h : j.val < 2 ^ m then u ⟨j.val, by omega⟩ else t ⟨j.val - 2 ^ m, by omega⟩) = u := by
    intro t
    ext j
    simp [j.isLt]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun t _ ↦ ?_
    rw [hconst t]
  · have hle := Finset.le_sup' (fun t : Fin (2 ^ m - 2 ^ m) → ZMod 2 ↦
      absBlockProb layers m W y
        (fun j ↦ if h : j.val < 2 ^ m then u ⟨j.val, by omega⟩ else
          t ⟨j.val - 2 ^ m, by omega⟩)) (Finset.mem_univ default)
    rwa [hconst default] at hle

private def headTailEquiv (k : ℕ) : (Fin (k + 1) → ZMod 2) ≃ ZMod 2 × (Fin k → ZMod 2) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p j := Fin.cases p.1 p.2 j
  left_inv f := by
    ext j
    induction j using Fin.cases with
    | zero => rfl
    | succ j' => rfl
  right_inv p := by
    rcases p with ⟨a, f⟩
    ext <;> rfl

/-- At step `i - 1` (`1 ≤ i ≤ 2 ^ m`), `prefixMaxBlockProb` is the maximum of the two approximate
single-bit subchannel transition probabilities `approxBitSubchannel` for `0` and `1`. -/
theorem prefixMaxBlockProb_pred_eq_max {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ m) :
    prefixMaxBlockProb layers m W y u (i - 1) =
      max (approxBitSubchannel layers m W i hi1 hi2 0 (y, prefixOf i (by omega) u))
          (approxBitSubchannel layers m W i hi1 hi2 1 (y, prefixOf i (by omega) u)) := by
  rw [prefixMaxBlockProb_def, dite_eq_left (by omega),
    approxBitSubchannel_def, approxBitSubchannel_def]
  dsimp only
  have hsub : 2 ^ m - (i - 1) = (2 ^ m - i) + 1 := by omega
  let e : (Fin (2 ^ m - (i - 1)) → ZMod 2) ≃ ZMod 2 × (Fin (2 ^ m - i) → ZMod 2) :=
    (Equiv.piCongrLeft (fun _ ↦ ZMod 2) (finCongr hsub)).trans (headTailEquiv (2 ^ m - i))
  have he_eq : ∀ t : Fin (2 ^ m - (i - 1)) → ZMod 2,
      (fun j : Fin (2 ^ m) ↦
        if h : j.val < i - 1 then u ⟨j.val, by omega⟩ else t ⟨j.val - (i - 1), by omega⟩) =
        spliceOne hi1 hi2 (prefixOf i (by omega) u) (e t).1 (e t).2 := by
    intro t
    ext j
    by_cases hj1 : j.val < i - 1
    · simp [hj1, spliceOne_lt]
    · by_cases hj2 : j.val = i - 1
      · have hjeq : j = ⟨i - 1, by omega⟩ := Fin.ext hj2
        rw [hjeq, spliceOne_eq]
        rw [dite_eq_right (by omega)]
        change t ⟨(i - 1) - (i - 1), by omega⟩ = (headTailEquiv (2 ^ m - i) _).1
        simp only [headTailEquiv, Equiv.coe_fn_mk, Equiv.piCongrLeft_apply]
        congr 1
        ext
        simp
      · have hj3 : i ≤ j.val := by omega
        rw [spliceOne_gt hi1 hi2 _ _ _ j hj3]
        rw [dite_eq_right hj1]
        change t ⟨j.val - (i - 1), by omega⟩ = (headTailEquiv (2 ^ m - i) _).2 ⟨j.val - i, _⟩
        simp only [headTailEquiv, Equiv.coe_fn_mk, Equiv.piCongrLeft_apply]
        congr 1
        ext
        simp
        omega
  let F : ZMod 2 → (Fin (2 ^ m - i) → ZMod 2) → ℝ :=
    fun b t ↦ absBlockProb layers m W y (spliceOne hi1 hi2 (prefixOf i (by omega) u) b t)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun t _ ↦ ?_
    rw [he_eq t]
    induction hb : (e t).1 using zmod_two_cases
    · exact le_max_of_le_left (Finset.le_sup' (F 0) (Finset.mem_univ (e t).2))
    · exact le_max_of_le_right (Finset.le_sup' (F 1) (Finset.mem_univ (e t).2))
  · have hsup : ∀ b : ZMod 2,
        (Finset.univ.sup' Finset.univ_nonempty fun t : Fin (2 ^ m - i) → ZMod 2 ↦
          absBlockProb layers m W y (spliceOne hi1 hi2 (prefixOf i (by omega) u) b t)) ≤
        Finset.univ.sup' Finset.univ_nonempty fun t : Fin (2 ^ m - (i - 1)) → ZMod 2 ↦
          absBlockProb layers m W y (fun j ↦
            if h : j.val < i - 1 then u ⟨j.val, by omega⟩ else t ⟨j.val - (i - 1), by omega⟩) := by
      intro b
      refine Finset.sup'_le _ _ fun t' _ ↦ ?_
      have ht := he_eq (e.symm (b, t'))
      rw [e.apply_symm_apply] at ht
      have hle := Finset.le_sup' (fun t : Fin (2 ^ m - (i - 1)) → ZMod 2 ↦
        absBlockProb layers m W y (fun j ↦
          if h : j.val < i - 1 then u ⟨j.val, by omega⟩ else t ⟨j.val - (i - 1), by omega⟩))
        (Finset.mem_univ (e.symm (b, t')))
      rwa [ht] at hle
    exact max_le (hsup 0) (hsup 1)

/-- At step `i` (`1 ≤ i ≤ 2 ^ m`), `prefixMaxBlockProb` equals `approxBitSubchannel` evaluated at
bit `u ⟨i - 1, _⟩`. -/
theorem prefixMaxBlockProb_eq_approxBitSubchannel {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ m) :
    prefixMaxBlockProb layers m W y u i =
      approxBitSubchannel layers m W i hi1 hi2 (u ⟨i - 1, by omega⟩)
        (y, prefixOf i (by omega) u) := by
  rw [prefixMaxBlockProb_def, dite_eq_left hi2, approxBitSubchannel_def]
  dsimp only
  have hvec : ∀ t : Fin (2 ^ m - i) → ZMod 2,
      (fun j : Fin (2 ^ m) ↦
        if h : j.val < i then u ⟨j.val, by omega⟩ else t ⟨j.val - i, by omega⟩) =
        spliceOne hi1 hi2 (prefixOf i (by omega) u) (u ⟨i - 1, by omega⟩) t := by
    intro t
    ext j
    by_cases hj1 : j.val < i - 1
    · have hji : j.val < i := by omega
      rw [spliceOne_lt hi1 hi2 _ _ _ j hj1, prefixOf_apply, dite_eq_left hji]
    · by_cases hj2 : j.val = i - 1
      · have hjeq : j = ⟨i - 1, by omega⟩ := Fin.ext hj2
        rw [hjeq, spliceOne_eq]
        have hji : (⟨i - 1, by omega⟩ : Fin (2 ^ m)).val < i := by simp; omega
        rw [dite_eq_left hji]
      · have hj3 : i ≤ j.val := by omega
        rw [spliceOne_gt hi1 hi2 _ _ _ j hj3, dite_eq_right (by omega)]
  simp_rw [hvec]

/-- Generic accumulated path metric after `k` steps with respect to an LLR provider `llrFn`. -/
noncomputable def pathMetricPrefixWith {m : ℕ}
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    (u : Fin (2 ^ m) → ZMod 2) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      if hk : k + 1 ≤ 2 ^ m then
        pathMetricUpdate (pathMetricPrefixWith llrFn u k)
          (llrFn (k + 1) (Nat.succ_pos k) hk (prefixOf (k + 1) (by omega) u)) (u ⟨k, hk⟩)
      else pathMetricPrefixWith llrFn u k

@[simp]
theorem pathMetricPrefixWith_zero {m : ℕ}
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    (u : Fin (2 ^ m) → ZMod 2) :
    pathMetricPrefixWith llrFn u 0 = 0 := by
  rfl

theorem pathMetricPrefixWith_succ_of_le {m : ℕ}
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    (u : Fin (2 ^ m) → ZMod 2) {k : ℕ} (hk : k + 1 ≤ 2 ^ m) :
    pathMetricPrefixWith llrFn u (k + 1) =
      pathMetricUpdate (pathMetricPrefixWith llrFn u k)
        (llrFn (k + 1) (Nat.succ_pos k) hk (prefixOf (k + 1) (by omega) u)) (u ⟨k, hk⟩) :=
  dite_eq_left hk

private theorem pathMetricPrefixWith_congr_prefix {m : ℕ}
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    (u₁ u₂ : Fin (2 ^ m) → ZMod 2) :
    ∀ k : ℕ, k ≤ 2 ^ m → (∀ j : Fin (2 ^ m), j.val < k → u₁ j = u₂ j) →
      pathMetricPrefixWith llrFn u₁ k = pathMetricPrefixWith llrFn u₂ k
  | 0, _, _ => by simp
  | k + 1, hk, hpref => by
      rw [pathMetricPrefixWith_succ_of_le llrFn u₁ hk,
        pathMetricPrefixWith_succ_of_le llrFn u₂ hk]
      have hprev := pathMetricPrefixWith_congr_prefix llrFn u₁ u₂ k (by omega)
        fun j hj ↦ hpref j (by omega)
      have hp : prefixOf (k + 1) (by omega) u₁ = prefixOf (k + 1) (by omega) u₂ := by
        ext r
        rw [prefixOf_apply, prefixOf_apply]
        exact hpref ⟨r.val, by omega⟩ (by simp)
      have hbit : u₁ ⟨k, hk⟩ = u₂ ⟨k, hk⟩ := hpref ⟨k, hk⟩ (Nat.lt_succ_self k)
      rw [hprev, hp, hbit]

/-- Accumulated LLR-domain SCL path metric after `k` bit decisions using `approxBitLLR`. -/
noncomputable def pathMetricPrefix {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    (k : ℕ) : ℝ :=
  pathMetricPrefixWith (fun i hi1 hi2 p ↦ approxBitLLR layers m W i hi1 hi2 (y, p)) u k

/-- Definitional unfolding of `pathMetricPrefix`. -/
theorem pathMetricPrefix_def {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    (k : ℕ) :
    pathMetricPrefix layers m W y u k =
      pathMetricPrefixWith (fun i hi1 hi2 p ↦ approxBitLLR layers m W i hi1 hi2 (y, p)) u k := by
  rfl

@[simp]
theorem pathMetricPrefix_zero {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) :
    pathMetricPrefix layers m W y u 0 = 0 := by
  rfl

theorem pathMetricPrefix_succ_of_le {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2)
    {k : ℕ} (hk : k + 1 ≤ 2 ^ m) :
    pathMetricPrefix layers m W y u (k + 1) =
      pathMetricUpdate (pathMetricPrefix layers m W y u k)
        (approxBitLLR layers m W (k + 1) (Nat.succ_pos k) hk (y, prefixOf (k + 1) (by omega) u))
        (u ⟨k, hk⟩) := by
  rw [pathMetricPrefix_def, pathMetricPrefix_def, pathMetricPrefixWith_succ_of_le _ u hk]

/-- Full-block LLR-domain SCL path metric `PM_{2^m}(y, u)`. -/
noncomputable def pathMetric {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) : ℝ :=
  pathMetricPrefix layers m W y u (2 ^ m)

/-- Definitional unfolding of `pathMetric`. -/
theorem pathMetric_def {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) :
    pathMetric layers m W y u = pathMetricPrefix layers m W y u (2 ^ m) := by
  rfl

private theorem log_max_sub_log_zero {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    max 0 (-(Real.log (a₀ / a₁))) = Real.log (max a₀ a₁) - Real.log a₀ := by
  rw [Real.log_div ha₀.ne' ha₁.ne']
  rcases le_total a₀ a₁ with hle | hle
  · have hlog := Real.log_le_log ha₀ hle
    rw [max_eq_right hle, max_eq_right (by linarith)]
    ring
  · have hlog := Real.log_le_log ha₁ hle
    rw [max_eq_left hle, max_eq_left (by linarith), sub_self]

private theorem log_max_sub_log_one {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    max 0 (Real.log (a₀ / a₁)) = Real.log (max a₀ a₁) - Real.log a₁ := by
  rw [Real.log_div ha₀.ne' ha₁.ne']
  rcases le_total a₀ a₁ with hle | hle
  · have hlog := Real.log_le_log ha₀ hle
    rw [max_eq_right hle, max_eq_left (by linarith), sub_self]
  · have hlog := Real.log_le_log ha₁ hle
    rw [max_eq_left hle, max_eq_right (by linarith)]

/-- Telescoping identity for prefix path metrics: under strict channel positivity,
$\mathrm{PM}_k(y, u) = \ln \mathrm{prefixMaxBlockProb}(0) - \ln \mathrm{prefixMaxBlockProb}(k)$. -/
theorem pathMetricPrefix_eq_log_sub_log {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a) (y : Fin (2 ^ m) → Y)
    (u : Fin (2 ^ m) → ZMod 2) :
    ∀ {k : ℕ}, k ≤ 2 ^ m →
      pathMetricPrefix layers m W y u k =
        Real.log (prefixMaxBlockProb layers m W y u 0) -
          Real.log (prefixMaxBlockProb layers m W y u k)
  | 0, _ => by simp
  | k + 1, hk => by
      have ih := pathMetricPrefix_eq_log_sub_log layers m hW y u (Nat.le_of_succ_le hk)
      rw [pathMetricPrefix_succ_of_le layers m W y u hk, ih, approxBitLLR_def]
      set a₀ := approxBitSubchannel layers m W (k + 1) (Nat.succ_pos k) hk 0
        (y, prefixOf (k + 1) (by omega) u)
      set a₁ := approxBitSubchannel layers m W (k + 1) (Nat.succ_pos k) hk 1
        (y, prefixOf (k + 1) (by omega) u)
      have ha₀ : 0 < a₀ := approxBitSubchannel_pos layers m hW _ _ _ _ _
      have ha₁ : 0 < a₁ := approxBitSubchannel_pos layers m hW _ _ _ _ _
      have hpred : prefixMaxBlockProb layers m W y u k = max a₀ a₁ := by
        simpa [Nat.add_sub_cancel] using
          prefixMaxBlockProb_pred_eq_max layers m W y u (Nat.succ_pos k) hk
      have hcur : prefixMaxBlockProb layers m W y u (k + 1) =
          approxBitSubchannel layers m W (k + 1) (Nat.succ_pos k) hk (u ⟨k, hk⟩)
            (y, prefixOf (k + 1) (by omega) u) := by
        simpa [Nat.add_sub_cancel] using
          prefixMaxBlockProb_eq_approxBitSubchannel layers m W y u (Nat.succ_pos k) hk
      induction hbit : u ⟨k, hk⟩ using zmod_two_cases
      · rw [pathMetricUpdate_zero, log_max_sub_log_zero ha₀ ha₁, ← hpred, hcur, hbit]
        change Real.log (prefixMaxBlockProb layers m W y u 0) -
            Real.log (prefixMaxBlockProb layers m W y u k) +
            (Real.log (prefixMaxBlockProb layers m W y u k) - Real.log a₀) =
          Real.log (prefixMaxBlockProb layers m W y u 0) - Real.log a₀
        ring
      · rw [pathMetricUpdate_one, log_max_sub_log_one ha₀ ha₁, ← hpred, hcur, hbit]
        change Real.log (prefixMaxBlockProb layers m W y u 0) -
            Real.log (prefixMaxBlockProb layers m W y u k) +
            (Real.log (prefixMaxBlockProb layers m W y u k) - Real.log a₁) =
          Real.log (prefixMaxBlockProb layers m W y u 0) - Real.log a₁
        ring

/-- Full-block telescoping identity: under strict channel positivity,
$$\mathrm{PM}(y, u) = \ln \max_{u' \in \mathbb{F}_2^{2^m}} W^{(m),\mathrm{ABS}+}(y \mid u') -
  \ln W^{(m),\mathrm{ABS}+}(y \mid u).$$ -/
theorem pathMetric_eq_log_max_sub_log {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a) (y : Fin (2 ^ m) → Y)
    (u : Fin (2 ^ m) → ZMod 2) :
    pathMetric layers m W y u =
      Real.log (Finset.univ.sup' Finset.univ_nonempty (absBlockProb layers m W y)) -
        Real.log (absBlockProb layers m W y u) := by
  rw [pathMetric_def, pathMetricPrefix_eq_log_sub_log layers m hW y u le_rfl,
    prefixMaxBlockProb_zero, prefixMaxBlockProb_two_pow]

/-- Exact likelihood ordering equivalence: smaller path metric corresponds to larger block
transition probability `absBlockProb`. -/
theorem pathMetric_le_iff_absBlockProb_le {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a) (y : Fin (2 ^ m) → Y)
    (u₁ u₂ : Fin (2 ^ m) → ZMod 2) :
    pathMetric layers m W y u₁ ≤ pathMetric layers m W y u₂ ↔
      absBlockProb layers m W y u₂ ≤ absBlockProb layers m W y u₁ := by
  rw [pathMetric_eq_log_max_sub_log layers m hW y u₁,
    pathMetric_eq_log_max_sub_log layers m hW y u₂, sub_le_sub_iff_left,
    Real.log_le_log_iff
      (absBlockProb_pos layers m hW y u₂) (absBlockProb_pos layers m hW y u₁)]

/-! ### LLR-domain SCL decoder and Proposition 1 -/

/-- Single-bit path expansion in SCL decoding: frozen coordinates extend only with `0`, whereas
non-frozen coordinates branch into both `0` and `1` with updated path metrics. -/
noncomputable def sclExpandBit {m : ℕ} (spec : ABSCodeSpec m) (idx : Fin (2 ^ m))
    (alpha : ℝ) (p : (Fin (2 ^ m) → ZMod 2) × ℝ) :
    List ((Fin (2 ^ m) → ZMod 2) × ℝ) :=
  if idx ∈ spec.frozen then
    [(Function.update p.1 idx 0, pathMetricUpdate p.2 alpha 0)]
  else
    [(Function.update p.1 idx 0, pathMetricUpdate p.2 alpha 0),
     (Function.update p.1 idx 1, pathMetricUpdate p.2 alpha 1)]

/-- Definitional unfolding of `sclExpandBit`. -/
theorem sclExpandBit_def {m : ℕ} (spec : ABSCodeSpec m) (idx : Fin (2 ^ m))
    (alpha : ℝ) (p : (Fin (2 ^ m) → ZMod 2) × ℝ) :
    sclExpandBit spec idx alpha p =
      if idx ∈ spec.frozen then
        [(Function.update p.1 idx 0, pathMetricUpdate p.2 alpha 0)]
      else
        [(Function.update p.1 idx 0, pathMetricUpdate p.2 alpha 0),
         (Function.update p.1 idx 1, pathMetricUpdate p.2 alpha 1)] := by
  rfl

/-- One SCL decoding step at coordinate `k < 2 ^ m`: expand every active path, sort by ascending
path metric, and keep at most `L` paths. -/
noncomputable def sclStep {m : ℕ} (spec : ABSCodeSpec m) (k : ℕ) (hk : k < 2 ^ m)
    (alphaFn : (Fin k → ZMod 2) → ℝ) (L : ℕ)
    (paths : List ((Fin (2 ^ m) → ZMod 2) × ℝ)) :
    List ((Fin (2 ^ m) → ZMod 2) × ℝ) :=
  let expanded := paths.flatMap fun p ↦
    sclExpandBit spec ⟨k, hk⟩ (alphaFn (prefixOf (k + 1) (by omega) p.1)) p
  (expanded.mergeSort (fun p q ↦ @decide (p.2 ≤ q.2) (Classical.propDecidable _))).take L

/-- Definitional unfolding of `sclStep`. -/
theorem sclStep_def {m : ℕ} (spec : ABSCodeSpec m) (k : ℕ) (hk : k < 2 ^ m)
    (alphaFn : (Fin k → ZMod 2) → ℝ) (L : ℕ)
    (paths : List ((Fin (2 ^ m) → ZMod 2) × ℝ)) :
    sclStep spec k hk alphaFn L paths =
      let expanded := paths.flatMap fun p ↦
        sclExpandBit spec ⟨k, hk⟩ (alphaFn (prefixOf (k + 1) (by omega) p.1)) p
      (expanded.mergeSort (fun p q ↦ @decide (p.2 ≤ q.2) (Classical.propDecidable _))).take L := by
  rfl

/-- Recursive execution of `k` SCL decoding steps (`0 ≤ k ≤ 2 ^ m`) starting from `[(0, 0)]`. -/
noncomputable def sclLoop {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    (L : ℕ) : (k : ℕ) → k ≤ 2 ^ m → List ((Fin (2 ^ m) → ZMod 2) × ℝ)
  | 0, _ => [(0, 0)]
  | k + 1, hk =>
      sclStep spec k hk (llrFn (k + 1) (Nat.succ_pos k) hk) L
        (sclLoop spec llrFn L k (Nat.le_of_succ_le hk))

@[simp]
theorem sclLoop_zero {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ) (L : ℕ) :
    sclLoop spec llrFn L 0 (Nat.zero_le _) = [(0, 0)] := by
  rfl

theorem sclLoop_succ {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    (L k : ℕ) (hk : k + 1 ≤ 2 ^ m) :
    sclLoop spec llrFn L (k + 1) hk =
      sclStep spec k hk (llrFn (k + 1) (Nat.succ_pos k) hk) L
        (sclLoop spec llrFn L k (Nat.le_of_succ_le hk)) := by
  rfl

/-- Full SCL candidate path list after decoding all `2 ^ m` message bits with list size `L`. -/
noncomputable def sclRunList {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    (L : ℕ) : List ((Fin (2 ^ m) → ZMod 2) × ℝ) :=
  sclLoop spec llrFn L (2 ^ m) le_rfl

/-- Definitional unfolding of `sclRunList`. -/
theorem sclRunList_def {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ) (L : ℕ) :
    sclRunList spec llrFn L = sclLoop spec llrFn L (2 ^ m) le_rfl := by
  rfl

/-- Message vector selected by the LLR-domain SCL decoder (minimum-metric surviving path, or `0`
if `L = 0`). -/
noncomputable def sclDecodeMsg {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    (L : ℕ) : Fin (2 ^ m) → ZMod 2 :=
  match sclRunList spec llrFn L with
  | [] => 0
  | p :: _ => p.1

/-- Definitional unfolding of `sclDecodeMsg`. -/
theorem sclDecodeMsg_def {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ) (L : ℕ) :
    sclDecodeMsg spec llrFn L = match sclRunList spec llrFn L with
      | [] => 0
      | p :: _ => p.1 := by
  rfl

/-- Codeword returned by the LLR-domain SCL decoder: `sclDecodeMsg ᵥ* absGeneratorMatrix spec`. -/
noncomputable def sclDecodeCodeword {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    (L : ℕ) : Fin (2 ^ m) → ZMod 2 :=
  sclDecodeMsg spec llrFn L ᵥ* absGeneratorMatrix spec

/-- Definitional unfolding of `sclDecodeCodeword`. -/
theorem sclDecodeCodeword_def {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ) (L : ℕ) :
    sclDecodeCodeword spec llrFn L = sclDecodeMsg spec llrFn L ᵥ* absGeneratorMatrix spec := by
  rfl

private def IsPrefixValid {m : ℕ} (spec : ABSCodeSpec m) (k : ℕ)
    (u : Fin (2 ^ m) → ZMod 2) : Prop :=
  (∀ i ∈ spec.frozen, i.val < k → u i = 0) ∧ (∀ j : Fin (2 ^ m), k ≤ j.val → u j = 0)

private theorem isPrefixValid_two_pow_iff {m : ℕ} (spec : ABSCodeSpec m)
    (u : Fin (2 ^ m) → ZMod 2) :
    IsPrefixValid spec (2 ^ m) u ↔ IsValidMessage spec u := by
  constructor
  · rintro ⟨hf, _⟩
    exact (isValidMessage_iff spec u).mpr fun i hi ↦ hf i hi i.isLt
  · intro hu
    refine ⟨fun i hi _ ↦ (isValidMessage_iff spec u).mp hu i hi, fun j hj ↦ ?_⟩
    omega

private def nonFrozenPrefixCard {m : ℕ} (spec : ABSCodeSpec m) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (2 ^ m))).filter fun i ↦ i.val < k ∧ i ∉ spec.frozen).card

private theorem nonFrozenPrefixCard_zero {m : ℕ} (spec : ABSCodeSpec m) :
    nonFrozenPrefixCard spec 0 = 0 := by
  simp [nonFrozenPrefixCard]

private theorem nonFrozenPrefixCard_succ_of_mem {m : ℕ} (spec : ABSCodeSpec m)
    {k : ℕ} (hk : k < 2 ^ m) (hf : (⟨k, hk⟩ : Fin (2 ^ m)) ∈ spec.frozen) :
    nonFrozenPrefixCard spec (k + 1) = nonFrozenPrefixCard spec k := by
  unfold nonFrozenPrefixCard
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlt, hnf⟩
    refine ⟨?_, hnf⟩
    by_cases heq : i.val = k
    · have hi : i = ⟨k, hk⟩ := Fin.ext heq
      exact False.elim (hnf (hi ▸ hf))
    · omega
  · rintro ⟨hlt, hnf⟩
    exact ⟨Nat.lt_succ_of_lt hlt, hnf⟩

private theorem nonFrozenPrefixCard_succ_of_not_mem {m : ℕ} (spec : ABSCodeSpec m)
    {k : ℕ} (hk : k < 2 ^ m) (hnf : (⟨k, hk⟩ : Fin (2 ^ m)) ∉ spec.frozen) :
    nonFrozenPrefixCard spec (k + 1) = nonFrozenPrefixCard spec k + 1 := by
  unfold nonFrozenPrefixCard
  have hset :
      ((Finset.univ : Finset (Fin (2 ^ m))).filter fun i ↦ i.val < k + 1 ∧ i ∉ spec.frozen) =
      insert ⟨k, hk⟩
        ((Finset.univ : Finset (Fin (2 ^ m))).filter fun i ↦ i.val < k ∧ i ∉ spec.frozen) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, hi⟩
      by_cases heq : i.val = k
      · left; exact Fin.ext heq
      · right; exact ⟨by omega, hi⟩
    · rintro (rfl | ⟨hlt, hi⟩)
      · exact ⟨Nat.lt_succ_self k, hnf⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, hi⟩
  have hnotmem :
      (⟨k, hk⟩ : Fin (2 ^ m)) ∉
        ((Finset.univ : Finset (Fin (2 ^ m))).filter fun i ↦ i.val < k ∧ i ∉ spec.frozen) := by
    simp
  rw [hset, Finset.card_insert_of_notMem hnotmem]

private theorem nonFrozenPrefixCard_two_pow {m : ℕ} (spec : ABSCodeSpec m) :
    nonFrozenPrefixCard spec (2 ^ m) = 2 ^ m - spec.frozen.card := by
  unfold nonFrozenPrefixCard
  have hset :
      ((Finset.univ : Finset (Fin (2 ^ m))).filter fun i ↦ i.val < 2 ^ m ∧ i ∉ spec.frozen) =
      (Finset.univ : Finset (Fin (2 ^ m))) \ spec.frozen := by
    ext i
    simp
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ spec.frozen), Finset.card_univ,
    Fintype.card_fin]

private theorem nonFrozenPrefixCard_le {m : ℕ} (spec : ABSCodeSpec m) {k : ℕ} :
    nonFrozenPrefixCard spec k ≤ 2 ^ m - spec.frozen.card := by
  rw [← nonFrozenPrefixCard_two_pow spec]
  unfold nonFrozenPrefixCard
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨i.isLt, hi.2⟩

private theorem sclExpandBit_length_of_mem {m : ℕ} (spec : ABSCodeSpec m) {idx : Fin (2 ^ m)}
    (hf : idx ∈ spec.frozen) (alpha : ℝ) (p : (Fin (2 ^ m) → ZMod 2) × ℝ) :
    (sclExpandBit spec idx alpha p).length = 1 := by
  rw [sclExpandBit_def]
  simp [hf]

private theorem sclExpandBit_length_le {m : ℕ} (spec : ABSCodeSpec m) (idx : Fin (2 ^ m))
    (alpha : ℝ) (p : (Fin (2 ^ m) → ZMod 2) × ℝ) :
    (sclExpandBit spec idx alpha p).length ≤ 2 := by
  rw [sclExpandBit_def]
  split_ifs <;> simp

private theorem sclExpandBit_nonempty {m : ℕ} (spec : ABSCodeSpec m) (idx : Fin (2 ^ m))
    (alpha : ℝ) (p : (Fin (2 ^ m) → ZMod 2) × ℝ) :
    sclExpandBit spec idx alpha p ≠ [] := by
  rw [sclExpandBit_def]
  split_ifs <;> simp

private theorem flatMap_sclExpandBit_length_of_mem {m : ℕ} (spec : ABSCodeSpec m)
    {idx : Fin (2 ^ m)} (hf : idx ∈ spec.frozen) (alphaFn : (Fin (2 ^ m) → ZMod 2) → ℝ)
    (l : List ((Fin (2 ^ m) → ZMod 2) × ℝ)) :
    (l.flatMap fun p ↦ sclExpandBit spec idx (alphaFn p.1) p).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        sclExpandBit_length_of_mem spec hf, ih]
      omega

private theorem flatMap_sclExpandBit_length_le {m : ℕ} (spec : ABSCodeSpec m)
    (idx : Fin (2 ^ m)) (alphaFn : (Fin (2 ^ m) → ZMod 2) → ℝ)
    (l : List ((Fin (2 ^ m) → ZMod 2) × ℝ)) :
    (l.flatMap fun p ↦ sclExpandBit spec idx (alphaFn p.1) p).length ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha := sclExpandBit_length_le spec idx (alphaFn a.1) a
      omega

private theorem sclStep_pairwise {m : ℕ} (spec : ABSCodeSpec m) (k : ℕ) (hk : k < 2 ^ m)
    (alphaFn : (Fin k → ZMod 2) → ℝ) (L : ℕ)
    (paths : List ((Fin (2 ^ m) → ZMod 2) × ℝ)) :
    List.Pairwise (fun p q ↦ p.2 ≤ q.2) (sclStep spec k hk alphaFn L paths) := by
  rw [sclStep_def]
  dsimp only
  let leFn : ((Fin (2 ^ m) → ZMod 2) × ℝ) → ((Fin (2 ^ m) → ZMod 2) × ℝ) → Bool :=
    fun p q ↦ @decide (p.2 ≤ q.2) (Classical.propDecidable _)
  have htrans : ∀ a b c, leFn a b = true → leFn b c = true → leFn a c = true := by
    intro a b c hab hbc
    simp only [leFn, decide_eq_true_eq] at hab hbc ⊢
    exact hab.trans hbc
  have htot : ∀ a b, (leFn a b || leFn b a) = true := by
    intro a b
    simp only [leFn, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total a.2 b.2
  have hsort : List.Pairwise (fun a b ↦ leFn a b = true)
      ((paths.flatMap fun p ↦
        sclExpandBit spec ⟨k, hk⟩ (alphaFn (prefixOf (k + 1) (by omega) p.1)) p).mergeSort leFn) :=
    List.pairwise_mergeSort htrans htot _
  have htake : List.Pairwise (fun a b ↦ leFn a b = true)
      (List.take L ((paths.flatMap fun p ↦
        sclExpandBit spec ⟨k, hk⟩ (alphaFn (prefixOf (k + 1) (by omega) p.1)) p).mergeSort leFn)) :=
    hsort.take
  exact htake.imp fun {a b} hab ↦ by simpa [leFn, decide_eq_true_eq] using hab

private theorem sclLoop_pairwise {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ) (L : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ m), 1 ≤ k →
      List.Pairwise (fun p q ↦ p.2 ≤ q.2) (sclLoop spec llrFn L k hk)
  | 0, _, hk1 => by omega
  | k + 1, hk, _ => by
      rw [sclLoop_succ]
      exact sclStep_pairwise spec k hk _ L _

private theorem sclLoop_length_le_and_nonempty {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    (L : ℕ) (hL : 1 ≤ L) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ m),
      (sclLoop spec llrFn L k hk).length ≤ 2 ^ nonFrozenPrefixCard spec k ∧
        sclLoop spec llrFn L k hk ≠ []
  | 0, _ => by simp [nonFrozenPrefixCard_zero]
  | k + 1, hk => by
      obtain ⟨ihLen, ihNe⟩ := sclLoop_length_le_and_nonempty spec llrFn L hL k (by omega)
      rw [sclLoop_succ, sclStep_def]
      dsimp only
      let leFn : ((Fin (2 ^ m) → ZMod 2) × ℝ) → ((Fin (2 ^ m) → ZMod 2) × ℝ) → Bool :=
        fun p q ↦ @decide (p.2 ≤ q.2) (Classical.propDecidable _)
      set prev := sclLoop spec llrFn L k (Nat.le_of_succ_le hk)
      set expanded := prev.flatMap fun p ↦
        sclExpandBit spec ⟨k, hk⟩
          (llrFn (k + 1) (Nat.succ_pos k) hk (prefixOf (k + 1) (by omega) p.1)) p
      have hlen_exp : expanded.length ≤ 2 ^ nonFrozenPrefixCard spec (k + 1) := by
        by_cases hf : (⟨k, hk⟩ : Fin (2 ^ m)) ∈ spec.frozen
        · rw [nonFrozenPrefixCard_succ_of_mem spec hk hf]
          have h1 := flatMap_sclExpandBit_length_of_mem spec hf
            (fun u ↦ llrFn (k + 1) (Nat.succ_pos k) hk (prefixOf (k + 1) (by omega) u)) prev
          exact h1.le.trans ihLen
        · rw [nonFrozenPrefixCard_succ_of_not_mem spec hk hf, Nat.pow_succ']
          have h2 := flatMap_sclExpandBit_length_le spec ⟨k, hk⟩
            (fun u ↦ llrFn (k + 1) (Nat.succ_pos k) hk (prefixOf (k + 1) (by omega) u)) prev
          exact h2.trans (Nat.mul_le_mul_left 2 ihLen)
      have hne_exp : expanded ≠ [] := by
        cases hprev : prev with
        | nil => exact False.elim (ihNe hprev)
        | cons hd tl =>
            simp only [expanded, hprev, List.flatMap_cons]
            intro hnil
            have hhd : sclExpandBit spec ⟨k, hk⟩ _ hd = [] :=
              (List.append_eq_nil_iff.mp hnil).1
            exact sclExpandBit_nonempty spec _ _ _ hhd
      have hlen_sort : (expanded.mergeSort leFn).length = expanded.length :=
        List.length_mergeSort expanded
      change (List.take L (expanded.mergeSort leFn)).length ≤ 2 ^ nonFrozenPrefixCard spec (k + 1) ∧
        List.take L (expanded.mergeSort leFn) ≠ []
      constructor
      · rw [List.length_take, hlen_sort]
        exact (Nat.min_le_right _ _).trans hlen_exp
      · intro hnil
        have hlen0 : (List.take L (expanded.mergeSort leFn)).length = 0 := by
          rw [hnil, List.length_nil]
        rw [List.length_take, hlen_sort] at hlen0
        have hexp0 : expanded.length = 0 := by omega
        exact hne_exp (List.eq_nil_of_length_eq_zero hexp0)

private theorem pathMetricPrefixWith_update {m : ℕ}
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    (u : Fin (2 ^ m) → ZMod 2) {k : ℕ} (hk : k + 1 ≤ 2 ^ m) (b : ZMod 2) :
    pathMetricPrefixWith llrFn (Function.update u ⟨k, hk⟩ b) (k + 1) =
      pathMetricUpdate (pathMetricPrefixWith llrFn u k)
        (llrFn (k + 1) (Nat.succ_pos k) hk (prefixOf (k + 1) (by omega) u)) b := by
  have hagree : ∀ j : Fin (2 ^ m), j.val < k → Function.update u ⟨k, hk⟩ b j = u j := by
    intro j hj
    have hne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
      have hv : j.val = k := congrArg Fin.val heq
      omega
    exact Function.update_of_ne hne b u
  rw [pathMetricPrefixWith_succ_of_le llrFn _ hk,
    pathMetricPrefixWith_congr_prefix llrFn _ _ k (by omega) hagree, Function.update_self]
  congr 2
  ext r
  rw [prefixOf_apply, prefixOf_apply]
  exact hagree ⟨r.val, by omega⟩ (by simp)

private theorem sclLoop_sound {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    (L : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ m) (p : (Fin (2 ^ m) → ZMod 2) × ℝ),
      p ∈ sclLoop spec llrFn L k hk →
        IsPrefixValid spec k p.1 ∧ p.2 = pathMetricPrefixWith llrFn p.1 k
  | 0, _, p, hp => by
      simp only [sclLoop_zero, List.mem_singleton] at hp
      subst hp
      exact ⟨⟨fun _ _ hi ↦ False.elim (Nat.not_lt_zero _ hi), fun _ _ ↦ rfl⟩, rfl⟩
  | k + 1, hk, p', hp' => by
      rw [sclLoop_succ, sclStep_def] at hp'
      dsimp only at hp'
      have hmem_exp := (List.mergeSort_perm _ _).mem_iff.mp (List.take_subset L _ hp')
      obtain ⟨p, hp_prev, hp'_exp⟩ := List.mem_flatMap.mp hmem_exp
      obtain ⟨hp_valid, hp_pm⟩ :=
        sclLoop_sound spec llrFn L k (Nat.le_of_succ_le hk) p hp_prev
      have hexp_case : ∃ b : ZMod 2, (⟨k, hk⟩ ∈ spec.frozen → b = 0) ∧
          p' = (Function.update p.1 ⟨k, hk⟩ b,
            pathMetricUpdate p.2
              (llrFn (k + 1) (Nat.succ_pos k) hk (prefixOf (k + 1) (by omega) p.1)) b) := by
        rw [sclExpandBit_def] at hp'_exp
        by_cases hf : (⟨k, hk⟩ : Fin (2 ^ m)) ∈ spec.frozen
        · simp only [hf, ↓reduceIte, List.mem_singleton] at hp'_exp
          exact ⟨0, fun _ ↦ rfl, hp'_exp⟩
        · simp only [hf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp'_exp
          rcases hp'_exp with h0 | h1
          · exact ⟨0, fun h ↦ False.elim (hf h), h0⟩
          · exact ⟨1, fun h ↦ False.elim (hf h), h1⟩
      obtain ⟨b, hb_froz, rfl⟩ := hexp_case
      dsimp only
      refine ⟨⟨fun i hi hlt ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩
      · by_cases hik : i = ⟨k, hk⟩
        · subst hik; rw [Function.update_self, hb_froz hi]
        · rw [Function.update_of_ne hik]
          exact hp_valid.1 i hi (by have : i.val ≠ k := fun h ↦ hik (Fin.ext h); omega)
      · have hne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
          have hv : j.val = k := congrArg Fin.val heq
          omega
        rw [Function.update_of_ne hne]
        exact hp_valid.2 j (by omega)
      · rw [hp_pm, pathMetricPrefixWith_update]

private theorem sclLoop_complete {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    {L : ℕ} (hL : 2 ^ (2 ^ m - spec.frozen.card) ≤ L) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ m) (u : Fin (2 ^ m) → ZMod 2),
      IsPrefixValid spec k u → (u, pathMetricPrefixWith llrFn u k) ∈ sclLoop spec llrFn L k hk
  | 0, _, u, hu => by
      have hu0 : u = 0 := by ext j; exact hu.2 j (Nat.zero_le _)
      subst hu0; simp
  | k + 1, hk, u', hu' => by
      have hL1 : 1 ≤ L := le_trans Nat.one_le_two_pow hL
      have hprev_len := (sclLoop_length_le_and_nonempty spec llrFn L hL1 k (by omega)).1
      let u : Fin (2 ^ m) → ZMod 2 := Function.update u' ⟨k, hk⟩ 0
      have hu_valid : IsPrefixValid spec k u := by
        refine ⟨fun i hi hlt ↦ ?_, fun j hj ↦ ?_⟩
        · have hne : i ≠ ⟨k, hk⟩ := fun heq ↦ by
            have hv : i.val = k := congrArg Fin.val heq
            omega
          rw [show u i = u' i from Function.update_of_ne hne 0 u']
          exact hu'.1 i hi (by omega)
        · by_cases hjk : j = ⟨k, hk⟩
          · subst hjk; exact Function.update_self _ _ _
          · rw [show u j = u' j from Function.update_of_ne hjk 0 u']
            have : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
            exact hu'.2 j (by omega)
      have hu_mem := sclLoop_complete spec llrFn hL k (by omega) u hu_valid
      rw [sclLoop_succ, sclStep_def]
      dsimp only
      let leFn : ((Fin (2 ^ m) → ZMod 2) × ℝ) → ((Fin (2 ^ m) → ZMod 2) × ℝ) → Bool :=
        fun p q ↦ @decide (p.2 ≤ q.2) (Classical.propDecidable _)
      set prev := sclLoop spec llrFn L k (Nat.le_of_succ_le hk)
      set expanded := prev.flatMap fun p ↦
        sclExpandBit spec ⟨k, hk⟩
          (llrFn (k + 1) (Nat.succ_pos k) hk (prefixOf (k + 1) (by omega) p.1)) p
      have hlen_exp : expanded.length ≤ L := by
        have hstep : expanded.length ≤ 2 ^ nonFrozenPrefixCard spec (k + 1) := by
          by_cases hf : (⟨k, hk⟩ : Fin (2 ^ m)) ∈ spec.frozen
          · rw [nonFrozenPrefixCard_succ_of_mem spec hk hf]
            have h1 := flatMap_sclExpandBit_length_of_mem spec hf
              (fun v ↦ llrFn (k + 1) (Nat.succ_pos k) hk (prefixOf (k + 1) (by omega) v)) prev
            exact h1.le.trans hprev_len
          · rw [nonFrozenPrefixCard_succ_of_not_mem spec hk hf, Nat.pow_succ']
            have h2 := flatMap_sclExpandBit_length_le spec ⟨k, hk⟩
              (fun v ↦ llrFn (k + 1) (Nat.succ_pos k) hk (prefixOf (k + 1) (by omega) v)) prev
            exact h2.trans (Nat.mul_le_mul_left 2 hprev_len)
        have hpow : 2 ^ nonFrozenPrefixCard spec (k + 1) ≤ 2 ^ (2 ^ m - spec.frozen.card) :=
          Nat.pow_le_pow_right (by norm_num) (nonFrozenPrefixCard_le spec)
        exact hstep.trans (hpow.trans hL)
      have hlen_sort : (expanded.mergeSort leFn).length ≤ L := by rwa [List.length_mergeSort]
      change (u', pathMetricPrefixWith llrFn u' (k + 1)) ∈ List.take L (expanded.mergeSort leFn)
      rw [List.take_of_length_le hlen_sort, (List.mergeSort_perm _ _).mem_iff]
      refine List.mem_flatMap.mpr ⟨(u, pathMetricPrefixWith llrFn u k), hu_mem, ?_⟩
      have hupd : Function.update u ⟨k, hk⟩ (u' ⟨k, hk⟩) = u' := by
        ext j; by_cases hjk : j = ⟨k, hk⟩ <;> simp [u, hjk]
      rw [← hupd, pathMetricPrefixWith_update, hupd, sclExpandBit_def]
      by_cases hf : (⟨k, hk⟩ : Fin (2 ^ m)) ∈ spec.frozen
      · have hb0 : u' ⟨k, hk⟩ = 0 := hu'.1 ⟨k, hk⟩ hf (Nat.lt_succ_self k)
        simp only [hf, ↓reduceIte, List.mem_singleton]
        rw [← hb0, hupd]
      · simp only [hf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        induction hb : u' ⟨k, hk⟩ using zmod_two_cases
        · left; rw [← hb, hupd]
        · right; rw [← hb, hupd]

/-- For every list size `L : ℕ`, the message vector returned by `sclDecodeMsg` satisfies the
frozen-bit constraint `IsValidMessage spec`. -/
theorem isValidMessage_sclDecodeMsg {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ) (L : ℕ) :
    IsValidMessage spec (sclDecodeMsg spec llrFn L) := by
  rw [sclDecodeMsg_def]
  cases hlist : sclRunList spec llrFn L with
  | nil =>
      exact (isValidMessage_iff spec 0).mpr fun _ _ ↦ rfl
  | cons p tl =>
      have hp : p ∈ sclRunList spec llrFn L := by rw [hlist]; simp
      exact (isPrefixValid_two_pow_iff spec p.1).mp
        (sclLoop_sound spec llrFn L (2 ^ m) le_rfl p hp).1

/-- For every `1 ≤ L`, the head path returned by `sclDecodeMsg` belongs to `sclRunList` with its
exact path metric and minimizes the path metric over all surviving paths in `sclRunList`. -/
theorem sclDecodeMsg_min_of_mem {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    {L : ℕ} (hL : 1 ≤ L) :
    ∀ p ∈ sclRunList spec llrFn L,
      pathMetricPrefixWith llrFn (sclDecodeMsg spec llrFn L) (2 ^ m) ≤ p.2 := by
  have hne : sclRunList spec llrFn L ≠ [] :=
    (sclLoop_length_le_and_nonempty spec llrFn L hL (2 ^ m) le_rfl).2
  have hsorted : List.Pairwise (fun p q ↦ p.2 ≤ q.2) (sclRunList spec llrFn L) := by
    rw [sclRunList_def]
    exact sclLoop_pairwise spec llrFn L (2 ^ m) le_rfl Nat.one_le_two_pow
  rw [sclDecodeMsg_def]
  cases hlist : sclRunList spec llrFn L with
  | nil => exact False.elim (hne hlist)
  | cons hd tl =>
      have hhd_mem : hd ∈ sclRunList spec llrFn L := by rw [hlist]; simp
      have hhd_pm : hd.2 = pathMetricPrefixWith llrFn hd.1 (2 ^ m) :=
        (sclLoop_sound spec llrFn L (2 ^ m) le_rfl hd hhd_mem).2
      rw [hlist] at hsorted
      intro p hp
      rw [← hhd_pm]
      rcases List.mem_cons.mp hp with heq | hptl
      · rw [heq]
      · exact (List.pairwise_cons.mp hsorted).1 p hptl

/-- When `2 ^ (2 ^ m - spec.frozen.card) ≤ L` (i.e. $L \ge 2^{2^m - |\mathcal{F}|}$), every valid
message `u` survives in `sclRunList` with its exact `pathMetricPrefixWith` value. -/
theorem mem_sclRunList_of_isValidMessage {m : ℕ} (spec : ABSCodeSpec m)
    (llrFn : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m → (Fin (i - 1) → ZMod 2) → ℝ)
    {L : ℕ} (hL : 2 ^ (2 ^ m - spec.frozen.card) ≤ L) {u : Fin (2 ^ m) → ZMod 2}
    (hu : IsValidMessage spec u) :
    (u, pathMetricPrefixWith llrFn u (2 ^ m)) ∈ sclRunList spec llrFn L :=
  sclLoop_complete spec llrFn hL (2 ^ m) le_rfl u
    ((isPrefixValid_two_pow_iff spec u).mpr hu)

/-- Message vector selected by the LLR-domain SCL decoder instantiated on channel `W` and received
vector `y` using `approxBitLLR`. -/
noncomputable def absSCLDecodeMsg {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (L : ℕ) (y : Fin (2 ^ m) → Y) : Fin (2 ^ m) → ZMod 2 :=
  sclDecodeMsg spec (fun i hi1 hi2 p ↦ approxBitLLR spec.layer m W i hi1 hi2 (y, p)) L

/-- Definitional unfolding of `absSCLDecodeMsg`. -/
theorem absSCLDecodeMsg_def {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (L : ℕ) (y : Fin (2 ^ m) → Y) :
    absSCLDecodeMsg spec W L y =
      sclDecodeMsg spec (fun i hi1 hi2 p ↦ approxBitLLR spec.layer m W i hi1 hi2 (y, p)) L := by
  rfl

/-- Codeword returned by the LLR-domain SCL decoder on channel `W` and received vector `y`. -/
noncomputable def absSCLDecodeCodeword {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (L : ℕ) (y : Fin (2 ^ m) → Y) : Fin (2 ^ m) → ZMod 2 :=
  absSCLDecodeMsg spec W L y ᵥ* absGeneratorMatrix spec

/-- Definitional unfolding of `absSCLDecodeCodeword`. -/
theorem absSCLDecodeCodeword_def {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (L : ℕ) (y : Fin (2 ^ m) → Y) :
    absSCLDecodeCodeword spec W L y = absSCLDecodeMsg spec W L y ᵥ* absGeneratorMatrix spec := by
  rfl

/-- `absSCLDecodeMsg` always produces a valid message vector satisfying `IsValidMessage spec`. -/
theorem isValidMessage_absSCLDecodeMsg {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (L : ℕ) (y : Fin (2 ^ m) → Y) :
    IsValidMessage spec (absSCLDecodeMsg spec W L y) :=
  isValidMessage_sclDecodeMsg spec _ L

/-- The number of valid message vectors for an ABS+ polar code equals
`2 ^ (2 ^ m - spec.frozen.card)` (i.e. $2^k$ for the $k$-dimensional code with
$k = 2^m - |\mathcal{F}|$ non-frozen bits). -/
theorem card_validMessage_eq {m : ℕ} (spec : ABSCodeSpec m) :
    Fintype.card {u : Fin (2 ^ m) → ZMod 2 // IsValidMessage spec u} =
      2 ^ (2 ^ m - spec.frozen.card) := by
  let e : {u : Fin (2 ^ m) → ZMod 2 // IsValidMessage spec u} ≃
      ({i : Fin (2 ^ m) // i ∉ spec.frozen} → ZMod 2) :=
    { toFun := fun u i ↦ u.1 i.1
      invFun := fun v ↦
        ⟨fun i ↦ if h : i ∉ spec.frozen then v ⟨i, h⟩ else 0,
          (isValidMessage_iff spec _).mpr fun i hi ↦ by simp [hi]⟩
      left_inv := fun u ↦ by
        ext i
        by_cases hi : i ∈ spec.frozen
        · simp [hi, (isValidMessage_iff spec u.1).mp u.2 i hi]
        · simp [hi]
      right_inv := fun v ↦ by
        ext i
        simp [i.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card]
  congr 1
  have hcard : Fintype.card {i : Fin (2 ^ m) // i ∉ spec.frozen} =
      ((Finset.univ : Finset (Fin (2 ^ m))) \ spec.frozen).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp
  rw [hcard, Finset.card_sdiff_of_subset (Finset.subset_univ spec.frozen), Finset.card_univ,
    Fintype.card_fin]

/-- Enumeration of all valid message vectors `{u // IsValidMessage spec u}` via
`Fintype.equivFin`. -/
noncomputable def validMessageEnum {m : ℕ} (spec : ABSCodeSpec m) :
    Fin (Fintype.card {u : Fin (2 ^ m) → ZMod 2 // IsValidMessage spec u}) →
      Fin (2 ^ m) → ZMod 2 :=
  fun k ↦ ((Fintype.equivFin _).symm k).1

/-- Definitional unfolding of `validMessageEnum`. -/
theorem validMessageEnum_def {m : ℕ} (spec : ABSCodeSpec m) :
    validMessageEnum spec = fun k ↦ ((Fintype.equivFin _).symm k).1 := by
  rfl

@[simp]
theorem validMessageEnum_apply {m : ℕ} (spec : ABSCodeSpec m)
    (k : Fin (Fintype.card {u : Fin (2 ^ m) → ZMod 2 // IsValidMessage spec u})) :
    validMessageEnum spec k = ((Fintype.equivFin _).symm k).1 := by
  rfl

/-- Index-valued LLR-domain SCL decoder mapping channel outputs `y : Fin (2 ^ m) → Y` to message
indices in `Fin (Fintype.card {u // IsValidMessage spec u})`. -/
noncomputable def absSCLDecoder {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : InformationTheory.DiscreteChannel (ZMod 2) Y) (L : ℕ) :
    (Fin (2 ^ m) → Y) →
      Fin (Fintype.card {u : Fin (2 ^ m) → ZMod 2 // IsValidMessage spec u}) :=
  fun y ↦ Fintype.equivFin _
    ⟨absSCLDecodeMsg spec (fun x a ↦ (W x a).toReal) L y,
      isValidMessage_absSCLDecodeMsg spec _ L y⟩

/-- Definitional unfolding of `absSCLDecoder`. -/
theorem absSCLDecoder_def {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : InformationTheory.DiscreteChannel (ZMod 2) Y) (L : ℕ) :
    absSCLDecoder spec W L = fun y ↦ Fintype.equivFin _
      ⟨absSCLDecodeMsg spec (fun x a ↦ (W x a).toReal) L y,
        isValidMessage_absSCLDecodeMsg spec _ L y⟩ := by
  rfl

@[simp]
theorem absSCLDecoder_apply {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : InformationTheory.DiscreteChannel (ZMod 2) Y) (L : ℕ) (y : Fin (2 ^ m) → Y) :
    absSCLDecoder spec W L y = Fintype.equivFin _
      ⟨absSCLDecodeMsg spec (fun x a ↦ (W x a).toReal) L y,
        isValidMessage_absSCLDecodeMsg spec _ L y⟩ := by
  rfl

/-- **Proposition 1 (`\label{subsect:llr-scl}`, codebook form)**: when the list size satisfies
$L \ge 2^{2^m - |\mathcal{F}|}$ and $W(a \mid x) > 0$ everywhere, the LLR-domain SCL decoder
returns a codeword in `absLinearCode spec` that maximizes the block likelihood
`InformationTheory.dmcExtend (2 ^ m) W` over all codewords `c ∈ absLinearCode spec`. -/
theorem absSCLDecode_isMLDecoder {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : InformationTheory.DiscreteChannel (ZMod 2) Y)
    (hW : ∀ x a, 0 < (W x a).toReal) {L : ℕ} (hL : 2 ^ (2 ^ m - spec.frozen.card) ≤ L)
    (y : Fin (2 ^ m) → Y) :
    absSCLDecodeCodeword spec (fun x a ↦ (W x a).toReal) L y ∈ absLinearCode spec ∧
      ∀ c ∈ absLinearCode spec,
        InformationTheory.dmcExtend (2 ^ m) W c y ≤
          InformationTheory.dmcExtend (2 ^ m) W
            (absSCLDecodeCodeword spec (fun x a ↦ (W x a).toReal) L y) y := by
  let Wreal : ZMod 2 → Y → ℝ := fun x a ↦ (W x a).toReal
  have hL1 : 1 ≤ L := le_trans Nat.one_le_two_pow hL
  set uHat := absSCLDecodeMsg spec Wreal L y
  have huHat_valid : IsValidMessage spec uHat := isValidMessage_absSCLDecodeMsg spec Wreal L y
  refine ⟨(mem_absLinearCode_iff spec _).mpr ⟨uHat, huHat_valid, rfl⟩, ?_⟩
  intro c hc
  obtain ⟨u, hu_valid, rfl⟩ := (mem_absLinearCode_iff spec c).mp hc
  have hmem_u := mem_sclRunList_of_isValidMessage spec
    (fun i hi1 hi2 p ↦ approxBitLLR spec.layer m Wreal i hi1 hi2 (y, p)) hL hu_valid
  have hpm_le : pathMetric spec.layer m Wreal y uHat ≤ pathMetric spec.layer m Wreal y u :=
    sclDecodeMsg_min_of_mem spec _ hL1 _ hmem_u
  have hprob_le : absBlockProb spec.layer m Wreal y u ≤ absBlockProb spec.layer m Wreal y uHat :=
    (pathMetric_le_iff_absBlockProb_le spec.layer m hW y uHat u).mp hpm_le
  rw [absBlockProb_eq_toReal_dmcExtend, absBlockProb_eq_toReal_dmcExtend,
    ← absGeneratorMatrix_def spec] at hprob_le
  rw [absSCLDecodeCodeword_def]
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hprob_le

/-- **Proposition 1 (`\label{subsect:llr-scl}`, `InformationTheory.IsMLDecoder` form)**:
under strict channel positivity and list size $L \ge 2^{2^m - |\mathcal{F}|}$, the LLR-domain SCL
decoder `absSCLDecoder spec W L` satisfies `InformationTheory.IsMLDecoder` for the ABS+ codebook
over `InformationTheory.dmcExtend (2 ^ m) W`. -/
theorem sclDecode_isMLDecoder {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : InformationTheory.DiscreteChannel (ZMod 2) Y)
    (hW : ∀ x a, 0 < (W x a).toReal) {L : ℕ} (hL : 2 ^ (2 ^ m - spec.frozen.card) ≤ L) :
    InformationTheory.IsMLDecoder (InformationTheory.dmcExtend (2 ^ m) W)
      (fun k ↦ validMessageEnum spec k ᵥ* absGeneratorMatrix spec)
      (absSCLDecoder spec W L) := by
  rw [InformationTheory.isMLDecoder_iff]
  intro y k
  have hml := absSCLDecode_isMLDecoder spec W hW hL y
  have hmem_k : validMessageEnum spec k ᵥ* absGeneratorMatrix spec ∈ absLinearCode spec := by
    rw [mem_absLinearCode_iff]
    exact ⟨validMessageEnum spec k, ((Fintype.equivFin _).symm k).2, rfl⟩
  have hcw : validMessageEnum spec (absSCLDecoder spec W L y) ᵥ* absGeneratorMatrix spec =
      absSCLDecodeCodeword spec (fun x a ↦ (W x a).toReal) L y := by
    simp [absSCLDecodeCodeword_def]
  rw [hcw]
  exact hml.2 _ hmem_k

/-- Non-vacuity witness: on the $(8, 4)$ ABS+ polar code `fig2CodeSpec` and the binary symmetric
channel `InformationTheory.binarySymmetricChannel (1 / 5)` (transported from `Bool` to `ZMod 2`),
there exist at least two distinct valid codewords, `0 < (W x a).toReal` holds everywhere, the
telescoping path metric identity holds, and the LLR-domain SCL decoder with exact list size
`L = 16` ($2^4$) achieves `InformationTheory.IsMLDecoder`. -/
theorem exists_fig2CodeSpec_bsc_sclDecode_isMLDecoder :
    ∃ (W : InformationTheory.DiscreteChannel (ZMod 2) Bool)
      (u₀ u₁ : Fin (2 ^ 3) → ZMod 2),
      IsValidMessage fig2CodeSpec u₀ ∧
      IsValidMessage fig2CodeSpec u₁ ∧
      u₀ ᵥ* absGeneratorMatrix fig2CodeSpec ≠ u₁ ᵥ* absGeneratorMatrix fig2CodeSpec ∧
      (∀ x a, 0 < (W x a).toReal) ∧
      (∀ y u, pathMetric fig2CodeSpec.layer 3 (fun x a ↦ (W x a).toReal) y u =
        Real.log (Finset.univ.sup' Finset.univ_nonempty
          (absBlockProb fig2CodeSpec.layer 3 (fun x a ↦ (W x a).toReal) y)) -
        Real.log (absBlockProb fig2CodeSpec.layer 3 (fun x a ↦ (W x a).toReal) y u)) ∧
      InformationTheory.IsMLDecoder (InformationTheory.dmcExtend (2 ^ 3) W)
        (fun k ↦ validMessageEnum fig2CodeSpec k ᵥ* absGeneratorMatrix fig2CodeSpec)
        (absSCLDecoder fig2CodeSpec W 16) := by
  let bsc := InformationTheory.binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num)
  let W : InformationTheory.DiscreteChannel (ZMod 2) Bool := fun x ↦ bsc (decide (x = 1))
  let u₀ : Fin (2 ^ 3) → ZMod 2 := 0
  let u₁ : Fin (2 ^ 3) → ZMod 2 := fun i ↦ if i.val < 4 then 0 else 1
  have hu₀ : IsValidMessage fig2CodeSpec u₀ :=
    (isValidMessage_iff fig2CodeSpec u₀).mpr fun _ _ ↦ rfl
  have hu₁ : IsValidMessage fig2CodeSpec u₁ := by
    rw [isValidMessage_iff]
    intro i hi
    simp only [fig2CodeSpec_frozen, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp [u₁]
  have hne_u : u₀ ≠ u₁ := by
    intro h
    have h4 := congrFun h ⟨4, by decide⟩
    simp [u₀, u₁] at h4
  have hne_c : u₀ ᵥ* absGeneratorMatrix fig2CodeSpec ≠ u₁ ᵥ* absGeneratorMatrix fig2CodeSpec :=
    fun h ↦ hne_u ((vecMul_absGeneratorMatrix_injective fig2CodeSpec) h)
  have hW : ∀ x a, 0 < (W x a).toReal := by
    intro x a
    change 0 < (bsc (decide (x = 1)) a).toReal
    rw [InformationTheory.toReal_binarySymmetricChannel_apply]
    split_ifs <;> norm_num
  refine ⟨W, u₀, u₁, hu₀, hu₁, hne_c, hW, ?_, ?_⟩
  · intro y u
    exact pathMetric_eq_log_max_sub_log fig2CodeSpec.layer 3 hW y u
  · exact sclDecode_isMLDecoder fig2CodeSpec W hW (by rw [fig2CodeSpec_frozen]; decide)

end Papers.arxiv_2601_10808
