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

public import Papers.arxiv_2601_10808.BlockChannel
public import Papers.arxiv_2601_10808.LLRIdentities

import Mathlib.Tactic.Ring

/-!
# Exact and Max-Product Virtual Subchannels and Boundary LLRs

This module formalizes vector prefix slicing/splicing, the classical polar channel combinators
$W^-$ and $W^+$, exact and max-product approximate single-bit and double-bit-input (DBI) virtual
subchannels, and their boundary LLR equations from Sections 2.2, 2.5, and 3.1 of Mikhail
Chernikov and Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+ Polar Codes"*
(`arXiv:2601.10808v2`).

## Main declarations

* `Papers.arxiv_2601_10808.prefixOf`, `Papers.arxiv_2601_10808.spliceOne`,
  `Papers.arxiv_2601_10808.spliceTwo`
* `Papers.arxiv_2601_10808.polarMinus`, `Papers.arxiv_2601_10808.polarPlus`
* `Papers.arxiv_2601_10808.absSubchannelProb`, `Papers.arxiv_2601_10808.exactDBISubchannel`
* `Papers.arxiv_2601_10808.approxBitSubchannel`,
  `Papers.arxiv_2601_10808.approxDBISubchannel`, `Papers.arxiv_2601_10808.approxBitLLR`
* `Papers.arxiv_2601_10808.approxBitSubchannel_eq_max_approxDBISubchannel`,
  `Papers.arxiv_2601_10808.approxBitLLR_succ_eq_dbiRightLLR`

## Source correspondence

* Section 2.2 (`\label{eq:1bit-subchannels}`,
  `\label{eq:arikan-llr}`--`\label{eq:arikan-approx-probs}`):
  `polarMinus`, `polarPlus`, `absSubchannelProb`, `approxBitSubchannel`, `approxBitLLR`.
* Section 2.5:
  `absSubchannelProb`, `exactDBISubchannel`, `absSubchannelProb_eq_sum_exactDBISubchannel`,
  `absSubchannelProb_succ_eq_exactDBISubchannel`, `exactDBISubchannel_one`.
* Section 3.1 (`\label{eq:2bit-approx-subchannels}`--`\label{eq:prev-approx-llr}`):
  `approxBitSubchannel`, `approxDBISubchannel`, `approxBitLLR`,
  `approxBitSubchannel_eq_max_approxDBISubchannel`, `approxBitLLR_eq_dbiLeftLLR`,
  `approxBitLLR_succ_eq_dbiRightLLR`.
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset
open scoped BigOperators

/-! ### Prefix slicing, splicing, and classical polar channel combinators -/

/-- Extract the 1-based prefix $u_1^{i-1}$ (`Fin (i - 1) → ZMod 2`) from `u : Fin n → ZMod 2`
when `i ≤ n + 1`. -/
def prefixOf {n : ℕ} (i : ℕ) (hi : i ≤ n + 1) (u : Fin n → ZMod 2) : Fin (i - 1) → ZMod 2 :=
  fun r ↦ u ⟨r.val, by omega⟩

@[simp]
theorem prefixOf_apply {n : ℕ} (i : ℕ) (hi : i ≤ n + 1) (u : Fin n → ZMod 2)
    (r : Fin (i - 1)) :
    prefixOf i hi u r = u ⟨r.val, by omega⟩ := by
  rfl

/-- Assemble a vector in `Fin n → ZMod 2` from prefix $u_1^{i-1}$, bit $u_i$, and suffix
$u_{i+1}^n$ (for 1-based index $1 \le i \le n$). -/
def spliceOne {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n) (uPref : Fin (i - 1) → ZMod 2)
    (u_i : ZMod 2) (uTail : Fin (n - i) → ZMod 2) : Fin n → ZMod 2 :=
  fun j ↦
    if h1 : j.val < i - 1 then uPref ⟨j.val, h1⟩
    else if h2 : j.val = i - 1 then u_i
    else uTail ⟨j.val - i, by omega⟩

/-- Assemble a vector in `Fin n → ZMod 2` from prefix $u_1^{i-1}$, bit pair $(u_i, u_{i+1})$,
and suffix $u_{i+2}^n$ (for 1-based index $1 \le i < n$). -/
def spliceTwo {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) (uPref : Fin (i - 1) → ZMod 2)
    (u_i u_i1 : ZMod 2) (uTail : Fin (n - (i + 1)) → ZMod 2) : Fin n → ZMod 2 :=
  fun j ↦
    if h1 : j.val < i - 1 then uPref ⟨j.val, h1⟩
    else if h2 : j.val = i - 1 then u_i
    else if h3 : j.val = i then u_i1
    else uTail ⟨j.val - (i + 1), by omega⟩

@[simp]
theorem spliceOne_lt {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n) (uPref : Fin (i - 1) → ZMod 2)
    (u_i : ZMod 2) (uTail : Fin (n - i) → ZMod 2) (j : Fin n) (hj : j.val < i - 1) :
    spliceOne hi1 hi2 uPref u_i uTail j = uPref ⟨j.val, hj⟩ := by
  simp [spliceOne, hj]

@[simp]
theorem spliceOne_eq {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n) (uPref : Fin (i - 1) → ZMod 2)
    (u_i : ZMod 2) (uTail : Fin (n - i) → ZMod 2) :
    spliceOne hi1 hi2 uPref u_i uTail ⟨i - 1, by omega⟩ = u_i := by
  simp [spliceOne]

@[simp]
theorem spliceOne_gt {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n) (uPref : Fin (i - 1) → ZMod 2)
    (u_i : ZMod 2) (uTail : Fin (n - i) → ZMod 2) (j : Fin n) (hj : i ≤ j.val) :
    spliceOne hi1 hi2 uPref u_i uTail j = uTail ⟨j.val - i, by omega⟩ := by
  have h1 : ¬ j.val < i - 1 := by omega
  have h2 : j.val ≠ i - 1 := by omega
  simp [spliceOne, h1, h2]

@[simp]
theorem spliceTwo_lt {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) (uPref : Fin (i - 1) → ZMod 2)
    (u_i u_i1 : ZMod 2) (uTail : Fin (n - (i + 1)) → ZMod 2) (j : Fin n)
    (hj : j.val < i - 1) :
    spliceTwo hi1 hi2 uPref u_i u_i1 uTail j = uPref ⟨j.val, hj⟩ := by
  simp [spliceTwo, hj]

@[simp]
theorem spliceTwo_fst {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) (uPref : Fin (i - 1) → ZMod 2)
    (u_i u_i1 : ZMod 2) (uTail : Fin (n - (i + 1)) → ZMod 2) :
    spliceTwo hi1 hi2 uPref u_i u_i1 uTail ⟨i - 1, by omega⟩ = u_i := by
  simp [spliceTwo]

@[simp]
theorem spliceTwo_snd {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) (uPref : Fin (i - 1) → ZMod 2)
    (u_i u_i1 : ZMod 2) (uTail : Fin (n - (i + 1)) → ZMod 2) :
    spliceTwo hi1 hi2 uPref u_i u_i1 uTail ⟨i, hi2⟩ = u_i1 := by
  have h1 : ¬ i < i - 1 := by omega
  have h2 : i ≠ i - 1 := by omega
  simp [spliceTwo, h1, h2]

@[simp]
theorem spliceTwo_gt {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n) (uPref : Fin (i - 1) → ZMod 2)
    (u_i u_i1 : ZMod 2) (uTail : Fin (n - (i + 1)) → ZMod 2) (j : Fin n)
    (hj : i + 1 ≤ j.val) :
    spliceTwo hi1 hi2 uPref u_i u_i1 uTail j = uTail ⟨j.val - (i + 1), by omega⟩ := by
  have h1 : ¬ j.val < i - 1 := by omega
  have h2 : j.val ≠ i - 1 := by omega
  have h3 : j.val ≠ i := by omega
  simp [spliceTwo, h1, h2, h3]

theorem spliceTwo_eq_spliceOne_prefix {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n)
    (u : Fin n → ZMod 2) (u_i1 : ZMod 2) (uTail : Fin (n - (i + 1)) → ZMod 2) :
    spliceTwo hi1 hi2 (prefixOf i (by omega) u) (u ⟨i - 1, by omega⟩) u_i1 uTail =
      spliceOne (by omega : 1 ≤ i + 1) hi2 (prefixOf (i + 1) (by omega) u) u_i1 uTail := by
  ext j
  by_cases hj1 : j.val < i - 1
  · have hj1' : j.val < (i + 1) - 1 := by omega
    rw [spliceTwo_lt _ _ _ _ _ _ j hj1,
      spliceOne_lt (by omega : 1 ≤ i + 1) hi2 _ _ _ j hj1',
      prefixOf_apply, prefixOf_apply]
  · by_cases hj2 : j.val = i - 1
    · have hj1' : j.val < (i + 1) - 1 := by omega
      have hjeq : j = ⟨i - 1, by omega⟩ := Fin.ext hj2
      rw [hjeq, spliceTwo_fst, ← hjeq,
        spliceOne_lt (by omega : 1 ≤ i + 1) hi2 _ _ _ j hj1', prefixOf_apply]
    · by_cases hj3 : j.val = i
      · have hjeq : j = ⟨i, hi2⟩ := Fin.ext hj3
        have hj_sub : (⟨i, hi2⟩ : Fin n) = ⟨(i + 1) - 1, by omega⟩ := Fin.ext rfl
        rw [hjeq, spliceTwo_snd, hj_sub, spliceOne_eq]
      · have hj_gt : i + 1 ≤ j.val := by omega
        rw [spliceTwo_gt hi1 hi2 _ _ _ _ j hj_gt,
          spliceOne_gt (by omega) hi2 _ _ _ j hj_gt]

/-- Classical single-bit minus channel transform $W^- : \mathbb{F}_2 \to \mathcal{Y}^2$:
$$W^-(y_1, y_2 \mid u_1) = \frac{1}{2} \sum_{u_2 \in \{0, 1\}} W(y_1 \mid u_1 + u_2)
W(y_2 \mid u_2).$$ -/
noncomputable def polarMinus {Y : Type*} (W : ZMod 2 → Y → ℝ) : ZMod 2 → (Y × Y) → ℝ
  | u₁, (y₁, y₂) => (2 : ℝ)⁻¹ * ∑ u₂ : ZMod 2, W (u₁ + u₂) y₁ * W u₂ y₂

/-- Classical single-bit plus channel transform
$W^+ : \mathbb{F}_2 \to \mathcal{Y}^2 \times \mathbb{F}_2$:
$$W^+(y_1, y_2, u_1 \mid u_2) = \frac{1}{2} W(y_1 \mid u_1 + u_2) W(y_2 \mid u_2).$$ -/
noncomputable def polarPlus {Y : Type*} (W : ZMod 2 → Y → ℝ) : ZMod 2 → (Y × Y × ZMod 2) → ℝ
  | u₂, (y₁, y₂, u₁) => (2 : ℝ)⁻¹ * (W (u₁ + u₂) y₁ * W u₂ y₂)

@[simp]
theorem polarMinus_apply {Y : Type*} (W : ZMod 2 → Y → ℝ) (u₁ : ZMod 2) (y₁ y₂ : Y) :
    polarMinus W u₁ (y₁, y₂) =
      (2 : ℝ)⁻¹ * (W u₁ y₁ * W 0 y₂ + W (u₁ + 1) y₁ * W 1 y₂) := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [polarMinus, huniv, Finset.sum_pair (by decide)]
  simp

@[simp]
theorem polarPlus_apply {Y : Type*} (W : ZMod 2 → Y → ℝ) (u₁ u₂ : ZMod 2) (y₁ y₂ : Y) :
    polarPlus W u₂ (y₁, y₂, u₁) = (2 : ℝ)⁻¹ * (W (u₁ + u₂) y₁ * W u₂ y₂) := by
  rfl

/-! ### Exact single-bit and DBI virtual subchannels -/

/-- Exact $i$-th virtual bit subchannel transition probability:
$$W_i^{(m),\mathrm{ABS}+}(y_1^n, u_1^{i-1} \mid u_i) =
  \frac{1}{2^{n-1}} \sum_{u_{i+1}^n \in \mathbb{F}_2^{n-i}}
    W^{(m),\mathrm{ABS}+}(y_1^n \mid u_1^n).$$ -/
noncomputable def absSubchannelProb {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (W : ZMod 2 → Y → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ m)
    (u_i : ZMod 2) (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) : ℝ :=
  ((2 : ℝ) ^ (2 ^ m - 1))⁻¹ *
    ∑ uTail : Fin (2 ^ m - i) → ZMod 2,
      absBlockProb layers m W out.1 (spliceOne hi1 hi2 out.2 u_i uTail)

/-- Exact $i$-th double-bit-input (DBI) virtual subchannel transition probability
($1 \le i < 2^m$, Section 2.5):
$$V_i^{(m),\mathrm{ABS}+}(y_1^n, u_1^{i-1} \mid u_i, u_{i+1}) =
  \frac{1}{2^{n-2}} \sum_{u_{i+2}^n \in \mathbb{F}_2^{n-i-1}}
    W^{(m),\mathrm{ABS}+}(y_1^n \mid u_1^n).$$ -/
noncomputable def exactDBISubchannel {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 ^ m)
    (ab : ZMod 2 × ZMod 2) (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) : ℝ :=
  ((2 : ℝ) ^ (2 ^ m - 2))⁻¹ *
    ∑ uTail : Fin (2 ^ m - (i + 1)) → ZMod 2,
      absBlockProb layers m W out.1 (spliceTwo hi1 hi2 out.2 ab.1 ab.2 uTail)

/-- Definitional unfolding of `absSubchannelProb`. -/
theorem absSubchannelProb_def {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    (W : ZMod 2 → Y → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ m)
    (u_i : ZMod 2) (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) :
    absSubchannelProb layers m W i hi1 hi2 u_i out =
      ((2 : ℝ) ^ (2 ^ m - 1))⁻¹ *
        ∑ uTail : Fin (2 ^ m - i) → ZMod 2,
          absBlockProb layers m W out.1 (spliceOne hi1 hi2 out.2 u_i uTail) := by
  rfl

/-- Definitional unfolding of `exactDBISubchannel`. -/
theorem exactDBISubchannel_def {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 ^ m)
    (ab : ZMod 2 × ZMod 2) (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) :
    exactDBISubchannel layers m W i hi1 hi2 ab out =
      ((2 : ℝ) ^ (2 ^ m - 2))⁻¹ *
        ∑ uTail : Fin (2 ^ m - (i + 1)) → ZMod 2,
          absBlockProb layers m W out.1 (spliceTwo hi1 hi2 out.2 ab.1 ab.2 uTail) := by
  rfl

theorem absSubchannelProb_pos {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x y, 0 < W x y) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ m)
    (u_i : ZMod 2) (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) :
    0 < absSubchannelProb layers m W i hi1 hi2 u_i out := by
  rw [absSubchannelProb_def]
  refine mul_pos (inv_pos.mpr (by positivity)) ?_
  exact Finset.sum_pos (fun uTail _ ↦ absBlockProb_pos layers m hW out.1 _)
    Finset.univ_nonempty

@[simp]
theorem absSubchannelProb_zero {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (W : ZMod 2 → Y → ℝ) (u₁ : ZMod 2) (y : Fin (2 ^ 0) → Y)
    (uPref : Fin (1 - 1) → ZMod 2) :
    absSubchannelProb layers 0 W 1 le_rfl (by decide) u₁ (y, uPref) = W u₁ (y 0) := by
  rw [absSubchannelProb_def]
  have huniv : (Finset.univ : Finset (Fin (2 ^ 0 - 1) → ZMod 2)) = {default} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i
    have hi := i.isLt
    simp at hi
  rw [huniv, Finset.sum_singleton, absBlockProb_zero]
  have h0 : (0 : Fin (2 ^ 0)) = ⟨1 - 1, by decide⟩ := rfl
  rw [h0, spliceOne_eq]
  simp

private def headConsTailEquiv (k : ℕ) :
    (Fin (k + 1) → ZMod 2) ≃ ZMod 2 × (Fin k → ZMod 2) where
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

/-- Exact marginal relation (Section 2.5):
$$W_i^{(m),\mathrm{ABS}+}(y_1^n, u_1^{i-1} \mid u_i) =
  \frac{1}{2} \sum_{u_{i+1} \in \{0, 1\}}
    V_i^{(m),\mathrm{ABS}+}(y_1^n, u_1^{i-1} \mid u_i, u_{i+1}).$$ -/
theorem absSubchannelProb_eq_sum_exactDBISubchannel {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (W : ZMod 2 → Y → ℝ)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 ^ m) (u_i : ZMod 2)
    (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) :
    absSubchannelProb layers m W i hi1 hi2.le u_i out =
      (2 : ℝ)⁻¹ * ∑ u_i1 : ZMod 2,
        exactDBISubchannel layers m W i hi1 hi2 (u_i, u_i1) out := by
  rcases out with ⟨y, uPref⟩
  have hsub : 2 ^ m - i = (2 ^ m - (i + 1)) + 1 := by omega
  have hpow : 2 ^ m - 1 = (2 ^ m - 2) + 1 := by omega
  let e : (Fin (2 ^ m - i) → ZMod 2) ≃ ZMod 2 × (Fin (2 ^ m - (i + 1)) → ZMod 2) :=
    (Equiv.piCongrLeft (fun _ ↦ ZMod 2) (finCongr hsub)).trans
      (headConsTailEquiv (2 ^ m - (i + 1)))
  have he_eq : ∀ uTail : Fin (2 ^ m - i) → ZMod 2,
      spliceOne hi1 hi2.le uPref u_i uTail =
        spliceTwo hi1 hi2 uPref u_i (e uTail).1 (e uTail).2 := by
    intro uTail
    ext j
    by_cases hj1 : j.val < i - 1
    · simp [hj1]
    · by_cases hj2 : j.val = i - 1
      · have hjeq : j = ⟨i - 1, by omega⟩ := Fin.ext hj2
        rw [hjeq, spliceOne_eq, spliceTwo_fst]
      · by_cases hj3 : j.val = i
        · have hjeq : j = ⟨i, hi2⟩ := Fin.ext hj3
          rw [hjeq, spliceTwo_snd, spliceOne_gt hi1 hi2.le uPref u_i uTail _ le_rfl]
          congr 1
          ext
          simp
        · have hj_gt : i + 1 ≤ j.val := by omega
          rw [spliceTwo_gt hi1 hi2 uPref u_i _ _ j hj_gt,
            spliceOne_gt hi1 hi2.le uPref u_i uTail j (by omega)]
          congr 1
          ext
          simp
          omega
  rw [absSubchannelProb_def]
  simp_rw [exactDBISubchannel_def, ← Finset.mul_sum]
  rw [Fintype.sum_equiv e _ (fun p ↦ absBlockProb layers m W y
      (spliceTwo hi1 hi2 uPref u_i p.1 p.2)) (fun uTail ↦ by rw [he_eq uTail])]
  rw [Fintype.sum_prod_type, hpow, pow_succ', mul_inv]
  ring

/-- Exact successor relation:
$$W_{i+1}^{(m),\mathrm{ABS}+}(y_1^n, u_1^i \mid u_{i+1}) =
  \frac{1}{2} V_i^{(m),\mathrm{ABS}+}(y_1^n, u_1^{i-1} \mid u_i, u_{i+1}).$$ -/
theorem absSubchannelProb_succ_eq_exactDBISubchannel {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (W : ZMod 2 → Y → ℝ)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 ^ m) (u : Fin (2 ^ m) → ZMod 2)
    (u_i1 : ZMod 2) (y : Fin (2 ^ m) → Y) :
    absSubchannelProb layers m W (i + 1) (by omega) hi2 u_i1
        (y, prefixOf (i + 1) (by omega) u) =
      (2 : ℝ)⁻¹ * exactDBISubchannel layers m W i hi1 hi2
        (u ⟨i - 1, by omega⟩, u_i1) (y, prefixOf i (by omega) u) := by
  have hpow : 2 ^ m - 1 = (2 ^ m - 2) + 1 := by omega
  rw [absSubchannelProb_def, exactDBISubchannel_def]
  simp_rw [← spliceTwo_eq_spliceOne_prefix hi1 hi2 u u_i1]
  rw [hpow, pow_succ', mul_inv]
  ring

/-- Base case for the exact DBI subchannel at layer $\lambda = 1$ (Section 2.5):
$V_1^{(1),\mathrm{ABS}+}(y_1, y_2 \mid a, b) = W(y_1 \mid a + b) W(y_2 \mid b)$. -/
@[simp]
theorem exactDBISubchannel_one {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (W : ZMod 2 → Y → ℝ) (a b : ZMod 2) (y : Fin (2 ^ 1) → Y)
    (uPref : Fin (1 - 1) → ZMod 2) :
    exactDBISubchannel layers 1 W 1 le_rfl (by decide) (a, b) (y, uPref) =
      W (a + b) (y 0) * W b (y 1) := by
  rw [exactDBISubchannel_def]
  have hprod_eq : ∀ uTail : Fin (2 ^ 1 - (1 + 1)) → ZMod 2,
      absBlockProb layers 1 W y (spliceTwo le_rfl (by decide) uPref a b uTail) =
        W (a + b) (y 0) * W b (y 1) := by
    intro uTail
    have h0 : (0 : Fin (2 ^ 1)) = ⟨1 - 1, by decide⟩ := rfl
    have h1 : (1 : Fin (2 ^ 1)) = ⟨1, by decide⟩ := rfl
    rw [absBlockProb_one, h0, h1, spliceTwo_fst le_rfl (by decide) uPref a b uTail,
      spliceTwo_snd le_rfl (by decide) uPref a b uTail]
  have huniv : (Finset.univ : Finset (Fin (2 ^ 1 - (1 + 1)) → ZMod 2)) = {default} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i
    have hi := i.isLt
    simp at hi
  rw [huniv, Finset.sum_singleton, hprod_eq]
  simp

/-! ### Max-product approximate virtual subchannels and single-bit LLRs -/

/-- Max-product approximation $\tilde{W}_i^{(m),\mathrm{ABS}+}$ of the $i$-th single-bit
virtual subchannel ($1 \le i \le 2^m$):
$$\tilde{W}_i^{(m),\mathrm{ABS}+}(y_1^n, u_1^{i-1} \mid u_i) =
  \max_{u_{i+1}^n \in \mathbb{F}_2^{n-i}} W^{(m),\mathrm{ABS}+}(y_1^n \mid u_1^n).$$ -/
noncomputable def approxBitSubchannel {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ m)
    (u_i : ZMod 2) (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun uTail : Fin (2 ^ m - i) → ZMod 2 ↦
    absBlockProb layers m W out.1 (spliceOne hi1 hi2 out.2 u_i uTail)

/-- Max-product approximation $\tilde{V}_i^{(m),\mathrm{ABS}+}$ of the $i$-th double-bit-input
(DBI) virtual subchannel ($1 \le i < 2^m$):
$$\tilde{V}_i^{(m),\mathrm{ABS}+}(y_1^n, u_1^{i-1} \mid u_i, u_{i+1}) =
  \max_{u_{i+2}^n \in \mathbb{F}_2^{n-i-1}} W^{(m),\mathrm{ABS}+}(y_1^n \mid u_1^n).$$ -/
noncomputable def approxDBISubchannel {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 ^ m)
    (ab : ZMod 2 × ZMod 2) (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun uTail : Fin (2 ^ m - (i + 1)) → ZMod 2 ↦
    absBlockProb layers m W out.1 (spliceTwo hi1 hi2 out.2 ab.1 ab.2 uTail)

/-- Definitional unfolding of `approxBitSubchannel`. -/
theorem approxBitSubchannel_def {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ m)
    (u_i : ZMod 2) (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) :
    approxBitSubchannel layers m W i hi1 hi2 u_i out =
      Finset.univ.sup' Finset.univ_nonempty fun uTail : Fin (2 ^ m - i) → ZMod 2 ↦
        absBlockProb layers m W out.1 (spliceOne hi1 hi2 out.2 u_i uTail) := by
  rfl

/-- Definitional unfolding of `approxDBISubchannel`. -/
theorem approxDBISubchannel_def {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 ^ m)
    (ab : ZMod 2 × ZMod 2) (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) :
    approxDBISubchannel layers m W i hi1 hi2 ab out =
      Finset.univ.sup' Finset.univ_nonempty fun uTail : Fin (2 ^ m - (i + 1)) → ZMod 2 ↦
        absBlockProb layers m W out.1 (spliceTwo hi1 hi2 out.2 ab.1 ab.2 uTail) := by
  rfl

theorem approxBitSubchannel_pos {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) {W : ZMod 2 → Y → ℝ} (hW : ∀ x y, 0 < W x y) (i : ℕ) (hi1 : 1 ≤ i)
    (hi2 : i ≤ 2 ^ m) (u_i : ZMod 2)
    (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) :
    0 < approxBitSubchannel layers m W i hi1 hi2 u_i out := by
  rw [approxBitSubchannel_def]
  exact lt_of_lt_of_le (absBlockProb_pos layers m hW out.1 _)
    (Finset.le_sup'
      (fun uTail ↦ absBlockProb layers m W out.1 (spliceOne hi1 hi2 out.2 u_i uTail))
      (Finset.mem_univ default))

theorem approxDBISubchannel_pos {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) {W : ZMod 2 → Y → ℝ} (hW : ∀ x y, 0 < W x y) (i : ℕ) (hi1 : 1 ≤ i)
    (hi2 : i < 2 ^ m) (ab : ZMod 2 × ZMod 2)
    (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) :
    0 < approxDBISubchannel layers m W i hi1 hi2 ab out := by
  rw [approxDBISubchannel_def]
  exact lt_of_lt_of_le (absBlockProb_pos layers m hW out.1 _)
    (Finset.le_sup'
      (fun uTail ↦ absBlockProb layers m W out.1 (spliceTwo hi1 hi2 out.2 ab.1 ab.2 uTail))
      (Finset.mem_univ default))

@[simp]
theorem approxBitSubchannel_zero {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (W : ZMod 2 → Y → ℝ) (u₁ : ZMod 2) (y : Fin (2 ^ 0) → Y)
    (uPref : Fin (1 - 1) → ZMod 2) :
    approxBitSubchannel layers 0 W 1 le_rfl (by decide) u₁ (y, uPref) = W u₁ (y 0) := by
  rw [approxBitSubchannel_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun uTail _ ↦ ?_
    rw [absBlockProb_zero]
    have h0 : (0 : Fin (2 ^ 0)) = ⟨1 - 1, by decide⟩ := rfl
    rw [h0, spliceOne_eq]
  · refine le_trans ?_
      (Finset.le_sup'
        (fun uTail ↦ absBlockProb layers 0 W y (spliceOne le_rfl (by decide) uPref u₁ uTail))
        (Finset.mem_univ default))
    rw [absBlockProb_zero]
    have h0 : (0 : Fin (2 ^ 0)) = ⟨1 - 1, by decide⟩ := rfl
    rw [h0, spliceOne_eq]

@[simp]
theorem approxDBISubchannel_one {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (W : ZMod 2 → Y → ℝ) (a b : ZMod 2) (y : Fin (2 ^ 1) → Y)
    (uPref : Fin (1 - 1) → ZMod 2) :
    approxDBISubchannel layers 1 W 1 le_rfl (by decide) (a, b) (y, uPref) =
      W (a + b) (y 0) * W b (y 1) := by
  rw [approxDBISubchannel_def]
  have hprod_eq : ∀ uTail : Fin (2 ^ 1 - (1 + 1)) → ZMod 2,
      absBlockProb layers 1 W y (spliceTwo le_rfl (by decide) uPref a b uTail) =
        W (a + b) (y 0) * W b (y 1) := by
    intro uTail
    have h0 : (0 : Fin (2 ^ 1)) = ⟨1 - 1, by decide⟩ := rfl
    have h1 : (1 : Fin (2 ^ 1)) = ⟨1, by decide⟩ := rfl
    rw [absBlockProb_one, h0, h1, spliceTwo_fst le_rfl (by decide) uPref a b uTail,
      spliceTwo_snd le_rfl (by decide) uPref a b uTail]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun uTail _ ↦ le_of_eq (hprod_eq uTail)
  · exact le_trans (le_of_eq (hprod_eq default).symm)
      (Finset.le_sup'
        (fun uTail ↦ absBlockProb layers 1 W y
          (spliceTwo le_rfl (by decide) uPref a b uTail))
        (Finset.mem_univ default))

/-- Single-bit approximate LLR
$$\mathbf{S}_i^{(m)}(y_1^n, u_1^{i-1}) =
  \ln \frac{\tilde{W}_i^{(m),\mathrm{ABS}+}(y_1^n, u_1^{i-1} \mid 0)}
           {\tilde{W}_i^{(m),\mathrm{ABS}+}(y_1^n, u_1^{i-1} \mid 1)}$$
for $1 \le i \le 2^m$. -/
noncomputable def approxBitLLR {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ m)
    (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) : ℝ :=
  Real.log (approxBitSubchannel layers m W i hi1 hi2 0 out /
    approxBitSubchannel layers m W i hi1 hi2 1 out)

/-- Definitional unfolding of `approxBitLLR`. -/
theorem approxBitLLR_def {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (m : ℕ) (W : ZMod 2 → Y → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ m)
    (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) :
    approxBitLLR layers m W i hi1 hi2 out =
      Real.log (approxBitSubchannel layers m W i hi1 hi2 0 out /
        approxBitSubchannel layers m W i hi1 hi2 1 out) := by
  rfl

@[simp]
theorem approxBitLLR_zero {Y : Type*} (layers : (lam : ℕ) → ABSLayerSpec lam)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ 0) → Y) (uPref : Fin (1 - 1) → ZMod 2) :
    approxBitLLR layers 0 W 1 le_rfl (by decide) (y, uPref) =
      Real.log (W 0 (y 0) / W 1 (y 0)) := by
  rw [approxBitLLR_def, approxBitSubchannel_zero, approxBitSubchannel_zero]

/-! ### Boundary relations between single-bit and DBI subchannels -/

/-- Boundary relation `\eqref{eq:boundary-approx-channel-1}`:
$$\tilde{W}_i^{(m),\mathrm{ABS}+}(y_1^n, u_1^{i-1} \mid u_i) =
  \max_{u_{i+1} \in \{0, 1\}}
    \tilde{V}_i^{(m),\mathrm{ABS}+}(y_1^n, u_1^{i-1} \mid u_i, u_{i+1}).$$ -/
theorem approxBitSubchannel_eq_max_approxDBISubchannel {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (W : ZMod 2 → Y → ℝ)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 ^ m) (u_i : ZMod 2)
    (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) :
    approxBitSubchannel layers m W i hi1 hi2.le u_i out =
      max (approxDBISubchannel layers m W i hi1 hi2 (u_i, 0) out)
          (approxDBISubchannel layers m W i hi1 hi2 (u_i, 1) out) := by
  rcases out with ⟨y, uPref⟩
  rw [approxBitSubchannel_def, approxDBISubchannel_def, approxDBISubchannel_def]
  have hsub : 2 ^ m - i = (2 ^ m - (i + 1)) + 1 := by omega
  let e : (Fin (2 ^ m - i) → ZMod 2) ≃ ZMod 2 × (Fin (2 ^ m - (i + 1)) → ZMod 2) :=
    (Equiv.piCongrLeft (fun _ ↦ ZMod 2) (finCongr hsub)).trans
      (headConsTailEquiv (2 ^ m - (i + 1)))
  have he_eq : ∀ uTail : Fin (2 ^ m - i) → ZMod 2,
      spliceOne hi1 hi2.le uPref u_i uTail =
        spliceTwo hi1 hi2 uPref u_i (e uTail).1 (e uTail).2 := by
    intro uTail
    ext j
    by_cases hj1 : j.val < i - 1
    · simp [hj1]
    · by_cases hj2 : j.val = i - 1
      · have hjeq : j = ⟨i - 1, by omega⟩ := Fin.ext hj2
        rw [hjeq, spliceOne_eq, spliceTwo_fst]
      · by_cases hj3 : j.val = i
        · have hjeq : j = ⟨i, hi2⟩ := Fin.ext hj3
          rw [hjeq, spliceTwo_snd, spliceOne_gt hi1 hi2.le uPref u_i uTail _ le_rfl]
          congr 1
          ext
          simp
        · have hj_gt : i + 1 ≤ j.val := by omega
          rw [spliceTwo_gt hi1 hi2 uPref u_i _ _ j hj_gt,
            spliceOne_gt hi1 hi2.le uPref u_i uTail j (by omega)]
          congr 1
          ext
          simp
          omega
  let F : ZMod 2 → (Fin (2 ^ m - (i + 1)) → ZMod 2) → ℝ :=
    fun b t ↦ absBlockProb layers m W y (spliceTwo hi1 hi2 uPref u_i b t)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun uTail _ ↦ ?_
    rw [he_eq uTail]
    rcases Fin.exists_fin_two.mp ⟨(e uTail).1, rfl⟩ with hb | hb
    · rw [hb]
      exact le_max_of_le_left (Finset.le_sup' (F 0) (Finset.mem_univ (e uTail).2))
    · rw [hb]
      exact le_max_of_le_right (Finset.le_sup' (F 1) (Finset.mem_univ (e uTail).2))
  · refine max_le ?_ ?_
    · refine Finset.sup'_le _ _ fun t _ ↦ ?_
      have ht := he_eq (e.symm (0, t))
      rw [e.apply_symm_apply] at ht
      rw [← ht]
      exact Finset.le_sup'
        (fun uTail ↦ absBlockProb layers m W y (spliceOne hi1 hi2.le uPref u_i uTail))
        (Finset.mem_univ (e.symm (0, t)))
    · refine Finset.sup'_le _ _ fun t _ ↦ ?_
      have ht := he_eq (e.symm (1, t))
      rw [e.apply_symm_apply] at ht
      rw [← ht]
      exact Finset.le_sup'
        (fun uTail ↦ absBlockProb layers m W y (spliceOne hi1 hi2.le uPref u_i uTail))
        (Finset.mem_univ (e.symm (1, t)))

/-- Boundary relation `\eqref{eq:boundary-approx-channel-2}`:
$$\tilde{W}_{i+1}^{(m),\mathrm{ABS}+}(y_1^n, u_1^i \mid u_{i+1}) =
  \tilde{V}_i^{(m),\mathrm{ABS}+}(y_1^n, u_1^{i-1} \mid u_i, u_{i+1}).$$ -/
theorem approxBitSubchannel_succ_eq_approxDBISubchannel {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (W : ZMod 2 → Y → ℝ)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 ^ m) (u : Fin (2 ^ m) → ZMod 2)
    (u_i1 : ZMod 2) (y : Fin (2 ^ m) → Y) :
    approxBitSubchannel layers m W (i + 1) (by omega) hi2 u_i1
        (y, prefixOf (i + 1) (by omega) u) =
      approxDBISubchannel layers m W i hi1 hi2 (u ⟨i - 1, by omega⟩, u_i1)
        (y, prefixOf i (by omega) u) := by
  simp only [approxBitSubchannel_def, approxDBISubchannel_def,
    ← spliceTwo_eq_spliceOne_prefix hi1 hi2 u u_i1]

/-- First half of `\eqref{eq:prev-approx-llr}`: for $1 \le i < 2^m$, the single-bit approximate
LLR $\mathbf{S}_i^{(m)}$ coincides with the left DBI LLR $\mathbf{L}_i^{(m)}$. -/
theorem approxBitLLR_eq_dbiLeftLLR {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (W : ZMod 2 → Y → ℝ)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 ^ m)
    (out : (Fin (2 ^ m) → Y) × (Fin (i - 1) → ZMod 2)) :
    approxBitLLR layers m W i hi1 hi2.le out =
      dbiLeftLLR (approxDBISubchannel layers m W i hi1 hi2) out := by
  rw [approxBitLLR_def, dbiLeftLLR_def,
    approxBitSubchannel_eq_max_approxDBISubchannel layers m W i hi1 hi2 0 out,
    approxBitSubchannel_eq_max_approxDBISubchannel layers m W i hi1 hi2 1 out]

/-- Second half of `\eqref{eq:prev-approx-llr}`: for $1 \le i < 2^m$, the single-bit approximate
LLR $\mathbf{S}_{i+1}^{(m)}(y_1^n, u_1^i)$ coincides with the right DBI LLR
$\mathbf{R}_i^{(m)}(y_1^n, u_1^{i-1}; u_i)$. -/
theorem approxBitLLR_succ_eq_dbiRightLLR {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (W : ZMod 2 → Y → ℝ)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 ^ m) (y : Fin (2 ^ m) → Y)
    (u : Fin (2 ^ m) → ZMod 2) :
    approxBitLLR layers m W (i + 1) (by omega) hi2 (y, prefixOf (i + 1) (by omega) u) =
      dbiRightLLR (approxDBISubchannel layers m W i hi1 hi2)
        (y, prefixOf i (by omega) u) (u ⟨i - 1, by omega⟩) := by
  rw [approxBitLLR_def, dbiRightLLR_def,
    approxBitSubchannel_succ_eq_approxDBISubchannel layers m W i hi1 hi2 u 0 y,
    approxBitSubchannel_succ_eq_approxDBISubchannel layers m W i hi1 hi2 u 1 y]

/-! ### Prefix congruence lemmas -/

theorem absSubchannelProb_congr_prefix {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (W : ZMod 2 → Y → ℝ)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ m) (u₁ u₂ : Fin (2 ^ m) → ZMod 2)
    (hpref : ∀ q : Fin (2 ^ m), q.val < i - 1 → u₁ q = u₂ q)
    (u_i : ZMod 2) (y : Fin (2 ^ m) → Y) :
    absSubchannelProb layers m W i hi1 hi2 u_i (y, prefixOf i (by omega) u₁) =
      absSubchannelProb layers m W i hi1 hi2 u_i (y, prefixOf i (by omega) u₂) := by
  have hp : prefixOf i (by omega) u₁ = prefixOf i (by omega) u₂ := by
    ext r
    exact hpref ⟨r.val, by omega⟩ r.isLt
  rw [hp]

theorem approxBitSubchannel_congr_prefix {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (W : ZMod 2 → Y → ℝ)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ m) (u₁ u₂ : Fin (2 ^ m) → ZMod 2)
    (hpref : ∀ q : Fin (2 ^ m), q.val < i - 1 → u₁ q = u₂ q)
    (u_i : ZMod 2) (y : Fin (2 ^ m) → Y) :
    approxBitSubchannel layers m W i hi1 hi2 u_i (y, prefixOf i (by omega) u₁) =
      approxBitSubchannel layers m W i hi1 hi2 u_i (y, prefixOf i (by omega) u₂) := by
  have hp : prefixOf i (by omega) u₁ = prefixOf i (by omega) u₂ := by
    ext r
    exact hpref ⟨r.val, by omega⟩ r.isLt
  rw [hp]

theorem approxDBISubchannel_congr_prefix {Y : Type*}
    (layers : (lam : ℕ) → ABSLayerSpec lam) (m : ℕ) (W : ZMod 2 → Y → ℝ)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < 2 ^ m) (u₁ u₂ : Fin (2 ^ m) → ZMod 2)
    (hpref : ∀ q : Fin (2 ^ m), q.val < i - 1 → u₁ q = u₂ q)
    (ab : ZMod 2 × ZMod 2) (y : Fin (2 ^ m) → Y) :
    approxDBISubchannel layers m W i hi1 hi2 ab (y, prefixOf i (by omega) u₁) =
      approxDBISubchannel layers m W i hi1 hi2 ab (y, prefixOf i (by omega) u₂) := by
  have hp : prefixOf i (by omega) u₁ = prefixOf i (by omega) u₂ := by
    ext r
    exact hpref ⟨r.val, by omega⟩ r.isLt
  rw [hp]

end Papers.arxiv_2601_10808
