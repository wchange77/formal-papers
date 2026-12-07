module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Simplified Tight Bounds
   for Monotone Minimal Perfect Hashing", arXiv:2403.07760, https://arxiv.org/abs/2403.07760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2403_07760.Defs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1: Hierarchical Block Structure and Random Process

This module formalizes Section 5.1 (`\label{sec:large-universes}`, lines 171–210) of Dmitry
Kosolobov's *Simplified Tight Bounds for Monotone Minimal Perfect Hashing* (`arXiv:2403.07760`):

* **Block hierarchy parameters**: branching factor $m = n^n$ (`hierBranch`), number of levels
  $L = (n^n)^{n-1} = n^{n^2 - n}$ (`hierLevels`), exact power-of-$m$ subuniverse
  $u_{\mathrm{sub}} = (n^n)^L \le 2^{2^{n^3}}$ (`uSub`, `uSub_le_tower`), and exact level-$\ell$
  blocks (`blockLen`, `numBlocks`, `blockElems`).
* **The two-stage random process**: independent uniform level choices `LevelChoices n` producing
  strictly increasing levels $0 = \ell_0 < \ell_1 < \dots < \ell_{n-1} < L$, and uniform element
  sampling `StepSpace n k` inducing nested blocks $B_0 \supset B_1 \supset \dots \supset B_{n-1}$
  and strictly increasing sequences `sampleSeq : IncSeq (uSub n) n` (`hierarchicalPMF`).
-/

public section

namespace Papers.arxiv_2403_07760

/-! ### Block Hierarchy Parameters and Exact Blocks -/

/-- Branching factor $m = n^n$ at every level of the block hierarchy (Section 5.1). -/
def hierBranch (n : ℕ) : ℕ := n ^ n

/-- Total number of levels $L = (n^n)^{n - 1} = n^{n^2 - n}$ (Section 5.1). -/
def hierLevels (n : ℕ) : ℕ := (hierBranch n) ^ (n - 1)

/-- Exact power-of-$m$ subuniverse $u_{\mathrm{sub}} = (n^n)^L \le 2^{2^{n^3}}$ so every level
divides the universe evenly with zero rounding remainder (Section 5.1, line 181). -/
def uSub (n : ℕ) : ℕ := (hierBranch n) ^ (hierLevels n)

/-- For `n ≥ 2`, `4 ≤ hierBranch n`. -/
theorem four_le_hierBranch {n : ℕ} (hn : 2 ≤ n) : 4 ≤ hierBranch n := by
  unfold hierBranch
  calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    _ ≤ n ^ n := Nat.pow_le_pow_right (by omega) hn

/-- For `n ≥ 2`, `2 ^ n ≤ hierBranch n`. -/
theorem two_pow_le_hierBranch {n : ℕ} (hn : 2 ≤ n) : 2 ^ n ≤ hierBranch n :=
  Nat.pow_le_pow_left hn n

/-- Real cast of `hierBranch n`: `(hierBranch n : ℝ) = (n : ℝ) ^ n`. -/
theorem cast_hierBranch (n : ℕ) : (hierBranch n : ℝ) = (n : ℝ) ^ n := by
  unfold hierBranch
  push_cast
  rfl

/-- For `n ≥ 2`, `n ≤ hierBranch n`. -/
theorem le_hierBranch {n : ℕ} (hn : 2 ≤ n) : n ≤ hierBranch n :=
  Nat.le_self_pow (by omega) n

/-- For `n ≥ 2`, `n * n` divides `hierBranch n = n ^ n`. -/
theorem sq_dvd_hierBranch {n : ℕ} (hn : 2 ≤ n) : n * n ∣ hierBranch n := by
  unfold hierBranch
  refine ⟨n ^ (n - 2), ?_⟩
  have h1 : n * n = n ^ 2 := by ring
  rw [h1, ← pow_add, Nat.add_sub_of_le hn]

/-- For `n ≥ 2`, `0 < hierBranch n`. -/
theorem hierBranch_pos {n : ℕ} (hn : 2 ≤ n) : 0 < hierBranch n :=
  lt_of_lt_of_le (by norm_num) (four_le_hierBranch hn)

/-- For `n ≥ 2`, `0 < hierLevels n`. -/
theorem hierLevels_pos {n : ℕ} (hn : 2 ≤ n) : 0 < hierLevels n :=
  Nat.pow_pos (hierBranch_pos hn)

/-- For `n ≥ 2`, `0 < uSub n`. -/
theorem uSub_pos {n : ℕ} (hn : 2 ≤ n) : 0 < uSub n :=
  Nat.pow_pos (hierBranch_pos hn)

/-- Elementary bound `n ≤ 2 ^ (n - 1)` for all `n ≥ 1`. -/
private lemma le_two_pow_pred {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k' =>
      have hk := ih (by omega)
      simp only [Nat.add_sub_cancel] at hk ⊢
      rw [pow_succ]
      omega

/-- Exact verification of Section 5.1 (line 181): $(n^n)^L \le 2^{2^{n^3}}$ for every `n ≥ 2`. -/
theorem uSub_le_tower {n : ℕ} (hn : 2 ≤ n) : uSub n ≤ 2 ^ (2 ^ (n ^ 3)) := by
  unfold uSub hierLevels hierBranch
  have hbase : n ≤ 2 ^ (n - 1) := le_two_pow_pred (by omega)
  have h1 : (n ^ n) ^ ((n ^ n) ^ (n - 1)) = n ^ (n * (n ^ n) ^ (n - 1)) := by
    rw [← pow_mul]
  rw [h1]
  have h2 : n ^ (n * (n ^ n) ^ (n - 1)) ≤ 2 ^ ((n - 1) * (n * (n ^ n) ^ (n - 1))) := by
    calc
      n ^ (n * (n ^ n) ^ (n - 1))
        ≤ (2 ^ (n - 1)) ^ (n * (n ^ n) ^ (n - 1)) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((n - 1) * (n * (n ^ n) ^ (n - 1))) := by rw [← pow_mul]
  refine le_trans h2 (Nat.pow_le_pow_right (by norm_num : 0 < 2) ?_)
  have h3 : (n - 1) * (n * (n ^ n) ^ (n - 1)) ≤ n ^ (n * (n - 1) + 2) := by
    have hpow : (n ^ n) ^ (n - 1) = n ^ (n * (n - 1)) := by rw [← pow_mul]
    rw [hpow, pow_add, pow_two]
    have hle : (n - 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.sub_le n 1)
    calc
      (n - 1) * (n * n ^ (n * (n - 1))) = ((n - 1) * n) * n ^ (n * (n - 1)) := by ring
      _ ≤ (n * n) * n ^ (n * (n - 1)) := Nat.mul_le_mul_right _ hle
      _ = n ^ (n * (n - 1)) * (n * n) := by ring
  have h4 : n ^ (n * (n - 1) + 2) ≤ 2 ^ ((n - 1) * (n * (n - 1) + 2)) := by
    calc
      n ^ (n * (n - 1) + 2)
        ≤ (2 ^ (n - 1)) ^ (n * (n - 1) + 2) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((n - 1) * (n * (n - 1) + 2)) := by rw [← pow_mul]
  refine le_trans h3 (le_trans h4 (Nat.pow_le_pow_right (by norm_num : 0 < 2) ?_))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub : 2 + k - 1 = 1 + k := by omega
  rw [hsub]
  nlinarith

/-- Length of each block at level `ℓ` inside `[0..uSub n)`. -/
def blockLen (n ℓ : ℕ) : ℕ := (hierBranch n) ^ (hierLevels n - ℓ)

/-- Every block length is positive for `n ≥ 2`. -/
theorem blockLen_pos {n : ℕ} (hn : 2 ≤ n) (ℓ : ℕ) : 0 < blockLen n ℓ :=
  Nat.pow_pos (hierBranch_pos hn)

/-- Relation between block lengths at levels `ℓ ≤ ℓ' ≤ L`:
`blockLen n ℓ = (hierBranch n) ^ (ℓ' - ℓ) * blockLen n ℓ'`. -/
theorem blockLen_eq_mul {n ℓ ℓ' : ℕ} (h1 : ℓ ≤ ℓ') (h2 : ℓ' ≤ hierLevels n) :
    blockLen n ℓ = (hierBranch n) ^ (ℓ' - ℓ) * blockLen n ℓ' := by
  unfold blockLen
  rw [← pow_add]
  congr 1
  omega

/-- Every block at level `ℓ < hierLevels n` has length divisible by `hierBranch n`. -/
theorem hierBranch_dvd_blockLen {n ℓ : ℕ} (hℓ : ℓ < hierLevels n) :
    hierBranch n ∣ blockLen n ℓ := by
  unfold blockLen
  exact dvd_pow_self _ (by omega)

/-- Number of level-`ℓ` blocks in `[0..uSub n)`: `(hierBranch n) ^ ℓ`. -/
def numBlocks (n ℓ : ℕ) : ℕ := (hierBranch n) ^ ℓ

/-- Total universe size factors as `numBlocks n ℓ * blockLen n ℓ = uSub n` for `ℓ ≤ L`. -/
theorem numBlocks_mul_blockLen {n ℓ : ℕ} (hℓ : ℓ ≤ hierLevels n) :
    numBlocks n ℓ * blockLen n ℓ = uSub n := by
  unfold numBlocks blockLen uSub
  rw [← pow_add, Nat.add_sub_of_le hℓ]

/-- Relation between block counts at levels `ℓ ≤ ℓ'`:
`numBlocks n ℓ' = numBlocks n ℓ * (hierBranch n) ^ (ℓ' - ℓ)`. -/
theorem numBlocks_eq_mul {n ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    numBlocks n ℓ' = numBlocks n ℓ * (hierBranch n) ^ (ℓ' - ℓ) := by
  unfold numBlocks
  rw [← pow_add, Nat.add_sub_of_le h]

/-- The elements of the `a`-th block at level `ℓ` inside `Fin (uSub n)`. -/
def blockElems (n ℓ a : ℕ) : Finset (Fin (uSub n)) :=
  Finset.univ.filter fun x : Fin (uSub n) => x.val / blockLen n ℓ = a

/-- Membership characterization for `blockElems`. -/
theorem mem_blockElems_iff {n ℓ a : ℕ} {x : Fin (uSub n)} :
    x ∈ blockElems n ℓ a ↔ x.val / blockLen n ℓ = a := by
  simp [blockElems]

/-- Interval characterization of `blockElems`: `x ∈ blockElems n ℓ a` iff
`a * blockLen n ℓ ≤ x.val < (a + 1) * blockLen n ℓ`. -/
theorem mem_blockElems_iff_bounds {n ℓ a : ℕ} (hn : 2 ≤ n) {x : Fin (uSub n)} :
    x ∈ blockElems n ℓ a ↔ a * blockLen n ℓ ≤ x.val ∧ x.val < (a + 1) * blockLen n ℓ := by
  have hb : 0 < blockLen n ℓ := blockLen_pos hn ℓ
  rw [mem_blockElems_iff]
  constructor
  · intro h
    have hdm := Nat.div_add_mod x.val (blockLen n ℓ)
    have hlt := Nat.mod_lt x.val hb
    rw [h, mul_comm] at hdm
    have hmul : (a + 1) * blockLen n ℓ = a * blockLen n ℓ + blockLen n ℓ := by ring
    omega
  · rintro ⟨hlo, hhi⟩
    have h1 : a ≤ x.val / blockLen n ℓ := (Nat.le_div_iff_mul_le hb).mpr hlo
    have h2 : x.val / blockLen n ℓ < a + 1 := (Nat.div_lt_iff_lt_mul hb).mpr hhi
    omega

/-- Exact cardinality of every valid level-`ℓ` block is `blockLen n ℓ`. -/
theorem card_blockElems {n ℓ a : ℕ} (hn : 2 ≤ n) (hℓ : ℓ ≤ hierLevels n)
    (ha : a < numBlocks n ℓ) :
    (blockElems n ℓ a).card = blockLen n ℓ := by
  have hb := blockLen_pos hn ℓ
  have hprod := numBlocks_mul_blockLen hℓ
  have hupper : (a + 1) * blockLen n ℓ ≤ uSub n := by
    rw [← hprod]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ha)
  let emb : Fin (blockLen n ℓ) → Fin (uSub n) := fun o =>
    ⟨a * blockLen n ℓ + o.val, by
      have ho : o.val < blockLen n ℓ := o.isLt
      have hmul : (a + 1) * blockLen n ℓ = a * blockLen n ℓ + blockLen n ℓ := by ring
      omega⟩
  have heq : blockElems n ℓ a = Finset.univ.image emb := by
    ext x
    simp only [mem_blockElems_iff_bounds hn, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hmul : (a + 1) * blockLen n ℓ = a * blockLen n ℓ + blockLen n ℓ := by ring
      refine ⟨⟨x.val - a * blockLen n ℓ, by omega⟩, Fin.ext ?_⟩
      simp only [emb]
      omega
    · rintro ⟨o, rfl⟩
      have ho : o.val < blockLen n ℓ := o.isLt
      have hmul : (a + 1) * blockLen n ℓ = a * blockLen n ℓ + blockLen n ℓ := by ring
      simp only [emb]
      omega
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro o₁ o₂ h
    have hv := congrArg Fin.val h
    simp only [emb] at hv
    exact Fin.ext (by omega)

/-- Distinct blocks at the same level are disjoint. -/
theorem disjoint_blockElems {n ℓ a₁ a₂ : ℕ} (h : a₁ ≠ a₂) :
    Disjoint (blockElems n ℓ a₁) (blockElems n ℓ a₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_blockElems_iff] at hx1 hx2
  exact h (hx1.symm.trans hx2)

/-- Nested subblock relation: for `ℓ ≤ ℓ' ≤ L`, `blockElems n ℓ' a' ⊆ blockElems n ℓ a`
whenever `a' / (hierBranch n) ^ (ℓ' - ℓ) = a`. -/
theorem blockElems_subset_of_div_eq {n ℓ ℓ' a a' : ℕ} (h1 : ℓ ≤ ℓ') (h2 : ℓ' ≤ hierLevels n)
    (hdiv : a' / (hierBranch n) ^ (ℓ' - ℓ) = a) :
    blockElems n ℓ' a' ⊆ blockElems n ℓ a := by
  intro x hx
  rw [mem_blockElems_iff] at hx ⊢
  rw [blockLen_eq_mul h1 h2, mul_comm, ← Nat.div_div_eq_div_mul, hx, hdiv]

/-- A level-`ℓ` block `a` is the disjoint union of its `(hierBranch n) ^ (ℓ' - ℓ)` level-`ℓ'`
subblocks. -/
theorem blockElems_eq_biUnion {n ℓ ℓ' a : ℕ} (hn : 2 ≤ n) (h1 : ℓ ≤ ℓ') (h2 : ℓ' ≤ hierLevels n) :
    blockElems n ℓ a =
      (Finset.range ((hierBranch n) ^ (ℓ' - ℓ))).biUnion fun r =>
        blockElems n ℓ' (a * (hierBranch n) ^ (ℓ' - ℓ) + r) := by
  have hm : 0 < (hierBranch n) ^ (ℓ' - ℓ) := Nat.pow_pos (hierBranch_pos hn)
  ext x
  simp only [mem_blockElems_iff, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · intro hx
    refine ⟨(x.val / blockLen n ℓ') % (hierBranch n) ^ (ℓ' - ℓ), Nat.mod_lt _ hm, ?_⟩
    have hdiv : (x.val / blockLen n ℓ') / (hierBranch n) ^ (ℓ' - ℓ) = a := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← blockLen_eq_mul h1 h2, hx]
    have hdm := Nat.div_add_mod (x.val / blockLen n ℓ') ((hierBranch n) ^ (ℓ' - ℓ))
    rw [hdiv, mul_comm] at hdm
    exact hdm.symm
  · rintro ⟨r, hr, hrx⟩
    rw [blockLen_eq_mul h1 h2, mul_comm, ← Nat.div_div_eq_div_mul, hrx,
      Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, zero_add]

/-! ### The Two-Stage Random Process (`LevelChoices`, `StepSpace`, `hierarchicalPMF`) -/

/-- The random level choices `k : Fin (n - 1) → Fin (m - 1)` choosing the non-first sub-interval
at each of the `n - 1` stages (Section 5.1, item 1). -/
abbrev LevelChoices (n : ℕ) : Type := Fin (n - 1) → Fin (hierBranch n - 1)

/-- Length of the level interval $[\ell_s .. \ell'_s)$ at stage `s` ($0 \le s \le n - 1$). -/
def levelIntervalLen (n s : ℕ) : ℕ := (hierBranch n) ^ (n - 1 - s)

/-- Every stage interval length is positive for `n ≥ 2`. -/
theorem levelIntervalLen_pos {n : ℕ} (hn : 2 ≤ n) (s : ℕ) : 0 < levelIntervalLen n s :=
  Nat.pow_pos (hierBranch_pos hn)

/-- Adjacent stage interval lengths satisfy `levelIntervalLen n s =
hierBranch n * levelIntervalLen n (s + 1)` for `s < n - 1`. -/
theorem levelIntervalLen_eq_mul {n s : ℕ} (hs : s < n - 1) :
    levelIntervalLen n s = hierBranch n * levelIntervalLen n (s + 1) := by
  unfold levelIntervalLen
  rw [← pow_succ']
  congr 1
  omega

/-- The level $\ell_s$ reached at stage `s` ($0 \le s \le n - 1$, 0-indexed) determined by
`k : LevelChoices n`. -/
def levelOf {n : ℕ} (k : LevelChoices n) (s : ℕ) : ℕ :=
  ∑ i : Fin (n - 1),
    if i.val < s then ((k i).val + 1) * (hierBranch n) ^ (n - 2 - i.val) else 0

/-- At stage 0, $\ell_0 = 0$. -/
theorem levelOf_zero {n : ℕ} (k : LevelChoices n) : levelOf k 0 = 0 := by
  simp [levelOf]

/-- `levelOf k s` depends only on `k` at indices `< s`. -/
theorem levelOf_congr {n : ℕ} {k₁ k₂ : LevelChoices n} {s : ℕ}
    (h : ∀ i : Fin (n - 1), i.val < s → k₁ i = k₂ i) :
    levelOf k₁ s = levelOf k₂ s := by
  unfold levelOf
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [h i hi]
  · rfl

/-- Step recurrence for `levelOf`: for `s < n - 1`,
`levelOf k (s + 1) = levelOf k s + ((k ⟨s, hs⟩).val + 1) * levelIntervalLen n (s + 1)`. -/
theorem levelOf_succ {n : ℕ} (k : LevelChoices n) {s : ℕ} (hs : s < n - 1) :
    levelOf k (s + 1) =
      levelOf k s + ((k ⟨s, hs⟩).val + 1) * levelIntervalLen n (s + 1) := by
  unfold levelOf levelIntervalLen
  have hsplit : ∀ i : Fin (n - 1),
      (if i.val < s + 1 then ((k i).val + 1) * (hierBranch n) ^ (n - 2 - i.val) else 0) =
      (if i.val < s then ((k i).val + 1) * (hierBranch n) ^ (n - 2 - i.val) else 0) +
      (if i = ⟨s, hs⟩ then ((k i).val + 1) * (hierBranch n) ^ (n - 2 - i.val) else 0) := by
    intro i
    by_cases hlt : i.val < s
    · have h1 : i.val < s + 1 := by omega
      have h2 : i ≠ ⟨s, hs⟩ := fun h => by
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      simp [hlt, h1, h2]
    · by_cases heq : i.val = s
      · have h2 : i = ⟨s, hs⟩ := Fin.ext heq
        simp [h2]
      · have h1 : ¬ i.val < s + 1 := by omega
        have h2 : i ≠ ⟨s, hs⟩ := fun h => by
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact heq hv
        simp [hlt, h1, h2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hexp : n - 2 - s = n - 1 - (s + 1) := by omega
  rw [hexp]

/-- Strictly increasing levels: for `s < n - 1` and `n ≥ 2`, `levelOf k s < levelOf k (s + 1)`. -/
theorem levelOf_lt_succ {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) {s : ℕ} (hs : s < n - 1) :
    levelOf k s < levelOf k (s + 1) := by
  rw [levelOf_succ k hs]
  have hstep : 0 < levelIntervalLen n (s + 1) := Nat.pow_pos (hierBranch_pos hn)
  have hpos : 0 < ((k ⟨s, hs⟩).val + 1) * levelIntervalLen n (s + 1) :=
    Nat.mul_pos (Nat.succ_pos _) hstep
  omega

/-- Monotonicity of `levelOf`: for `s₁ ≤ s₂`, `levelOf k s₁ ≤ levelOf k s₂`. -/
theorem levelOf_mono {n : ℕ} (k : LevelChoices n) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    levelOf k s₁ ≤ levelOf k s₂ := by
  unfold levelOf
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

/-- Nested interval containment: `levelOf k (s + 1) + levelIntervalLen n (s + 1) ≤
levelOf k s + levelIntervalLen n s`. -/
theorem levelOf_interval_nested {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) {s : ℕ}
    (hs : s < n - 1) :
    levelOf k (s + 1) + levelIntervalLen n (s + 1) ≤
      levelOf k s + levelIntervalLen n s := by
  rw [levelOf_succ k hs]
  have hlen : levelIntervalLen n s = hierBranch n * levelIntervalLen n (s + 1) := by
    unfold levelIntervalLen
    rw [← pow_succ']
    congr 1
    omega
  rw [hlen]
  have hk : (k ⟨s, hs⟩).val + 2 ≤ hierBranch n := by
    have hlt := (k ⟨s, hs⟩).isLt
    have hm := four_le_hierBranch hn
    omega
  have hmul : ((k ⟨s, hs⟩).val + 2) * levelIntervalLen n (s + 1) ≤
      hierBranch n * levelIntervalLen n (s + 1) := Nat.mul_le_mul_right _ hk
  have hdist : ((k ⟨s, hs⟩).val + 1) * levelIntervalLen n (s + 1) +
      levelIntervalLen n (s + 1) =
      ((k ⟨s, hs⟩).val + 2) * levelIntervalLen n (s + 1) := by ring
  omega

/-- Every interval `[levelOf k s .. levelOf k s + levelIntervalLen n s)` lies inside
`[0 .. hierLevels n)`. -/
theorem levelOf_add_len_le {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) {s : ℕ} (hs : s ≤ n - 1) :
    levelOf k s + levelIntervalLen n s ≤ hierLevels n := by
  induction s with
  | zero =>
    rw [levelOf_zero, zero_add]
    simp [levelIntervalLen, hierLevels]
  | succ t ih =>
    have ht : t < n - 1 := by omega
    exact le_trans (levelOf_interval_nested hn k ht) (ih (by omega))

/-- For all `s ≤ n - 1`, `levelOf k s < hierLevels n`. -/
theorem levelOf_lt_hierLevels {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) {s : ℕ}
    (hs : s ≤ n - 1) :
    levelOf k s < hierLevels n := by
  have h1 := levelOf_add_len_le hn k hs
  have h2 : 0 < levelIntervalLen n s := Nat.pow_pos (hierBranch_pos hn)
  omega

/-- Every subsequent level `levelOf k s'` (`s ≤ s' ≤ n - 1`) stays strictly below the right
endpoint of the stage-`s` interval `[levelOf k s .. levelOf k s + levelIntervalLen n s)`. -/
theorem levelOf_lt_interval_right {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) {s s' : ℕ}
    (h1 : s ≤ s') (h2 : s' ≤ n - 1) :
    levelOf k s' < levelOf k s + levelIntervalLen n s := by
  have hbound : levelOf k s' + levelIntervalLen n s' ≤ levelOf k s + levelIntervalLen n s := by
    induction h1 with
    | refl => exact le_rfl
    | @step t _ ih =>
      have ht' : t < n - 1 := by omega
      exact le_trans (levelOf_interval_nested hn k ht') (ih (by omega))
  have hlen_pos : 0 < levelIntervalLen n s' := Nat.pow_pos (hierBranch_pos hn)
  omega

/-- Number of level-`ℓ_{i+1}` subblocks inside a level-`ℓ_i` block for stage `i : Fin (n - 1)`. -/
def stageSubblocks {n : ℕ} (k : LevelChoices n) (i : Fin (n - 1)) : ℕ :=
  (hierBranch n) ^ (levelOf k (i.val + 1) - levelOf k i.val)

/-- Power formula for `stageSubblocks k i`. -/
theorem stageSubblocks_eq_pow {n : ℕ} (k : LevelChoices n) (i : Fin (n - 1)) :
    stageSubblocks k i = (hierBranch n) ^ (levelOf k (i.val + 1) - levelOf k i.val) := by
  unfold stageSubblocks
  rfl

/-- Every stage has at least `hierBranch n ≥ 4` subblocks per parent block. -/
theorem hierBranch_le_stageSubblocks {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n)
    (i : Fin (n - 1)) :
    hierBranch n ≤ stageSubblocks k i := by
  unfold stageSubblocks
  have hlt := levelOf_lt_succ hn k i.isLt
  calc
    hierBranch n = (hierBranch n) ^ 1 := (pow_one _).symm
    _ ≤ (hierBranch n) ^ (levelOf k (i.val + 1) - levelOf k i.val) :=
      Nat.pow_le_pow_right (hierBranch_pos hn) (by omega)

/-- Product of `stageSubblocks k j` over `j ∈ [s .. n - 1)` equals the total number of
level-`ℓ_{n-1}` subblocks inside a level-`ℓ_s` block. -/
theorem prod_stageSubblocks_eq_pow {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) {s : ℕ}
    (hs : s ≤ n - 1) :
    ∏ j ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun j => s ≤ j.val), stageSubblocks k j =
      (hierBranch n) ^ (levelOf k (n - 1) - levelOf k s) := by
  have hgen : ∀ t : ℕ, s ≤ t → t ≤ n - 1 →
      ∏ j ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun j => s ≤ j.val ∧ j.val < t),
        stageSubblocks k j =
      (hierBranch n) ^ (levelOf k t - levelOf k s) := by
    intro t hst ht
    induction t with
    | zero =>
      have hs0 : s = 0 := by omega
      subst hs0
      simp
    | succ t ih =>
      by_cases hst' : s ≤ t
      · have ht_lt : t < n - 1 := by omega
        let idx : Fin (n - 1) := ⟨t, ht_lt⟩
        have hflt :
            (Finset.univ : Finset (Fin (n - 1))).filter (fun j => s ≤ j.val ∧ j.val < t + 1) =
              insert idx ((Finset.univ : Finset (Fin (n - 1))).filter
                (fun j => s ≤ j.val ∧ j.val < t)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, idx]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hj : j.val = t
            · exact Or.inl (Fin.ext hj)
            · exact Or.inr ⟨h1, by omega⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hst', Nat.lt_succ_self t⟩
            · exact ⟨h1, by omega⟩
        have hnotmem : idx ∉ (Finset.univ : Finset (Fin (n - 1))).filter
            (fun j => s ≤ j.val ∧ j.val < t) := by
          simp [idx]
        rw [hflt, Finset.prod_insert hnotmem, ih hst' (by omega)]
        unfold stageSubblocks
        dsimp only [idx]
        rw [← pow_add]
        congr 1
        have h1 := levelOf_mono k hst'
        have h2 := le_of_lt (levelOf_lt_succ hn k ht_lt)
        omega
      · have hs_eq : s = t + 1 := by omega
        subst hs_eq
        have hemp :
            (Finset.univ : Finset (Fin (n - 1))).filter
              (fun j => t + 1 ≤ j.val ∧ j.val < t + 1) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.prod_empty, Nat.sub_self, pow_zero]
  have hfilt_eq :
      (Finset.univ : Finset (Fin (n - 1))).filter (fun j => s ≤ j.val) =
        (Finset.univ : Finset (Fin (n - 1))).filter (fun j => s ≤ j.val ∧ j.val < n - 1) := by
    ext j
    simp
  rw [hfilt_eq]
  exact hgen (n - 1) hs le_rfl

/-- Flat uniform sample space for Stage 2 of the random process given fixed `k : LevelChoices n`:
* `subIdx i : Fin (stageSubblocks k i - 1)` picks which of the first `M_i - 1` subblocks contains
  $x_i$ (and shifts the next block to `subIdx i + 1`);
* `offset i : Fin (blockLen n (levelOf k (i.val + 1)))` picks $x_i$ uniformly inside that subblock;
* `lastOffset : Fin (blockLen n (levelOf k (n - 1)))` picks $x_{n-1}$ uniformly inside $B_{n-1}$. -/
@[ext]
structure StepSpace (n : ℕ) (k : LevelChoices n) where
  /-- Choice of subblock index `r_i ∈ [0 .. M_i - 1)` at each stage `i < n - 1`. -/
  subIdx : (i : Fin (n - 1)) → Fin (stageSubblocks k i - 1)
  /-- Uniform element offset inside the chosen level-`ℓ_{i+1}` subblock for `x_i`. -/
  offset : (i : Fin (n - 1)) → Fin (blockLen n (levelOf k (i.val + 1)))
  /-- Uniform element offset inside the final level-`ℓ_{n-1}` block for `x_{n-1}`. -/
  lastOffset : Fin (blockLen n (levelOf k (n - 1)))

/-- Equivalence displaying `StepSpace n k` as a finite product type. -/
def stepSpaceEquiv (n : ℕ) (k : LevelChoices n) :
    StepSpace n k ≃
      (((i : Fin (n - 1)) → Fin (stageSubblocks k i - 1)) ×
        ((i : Fin (n - 1)) → Fin (blockLen n (levelOf k (i.val + 1)))) ×
        Fin (blockLen n (levelOf k (n - 1)))) where
  toFun s := (s.subIdx, s.offset, s.lastOffset)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `StepSpace n k` is a finite type. -/
instance instFintypeStepSpace (n : ℕ) (k : LevelChoices n) : Fintype (StepSpace n k) :=
  Fintype.ofEquiv _ (stepSpaceEquiv n k).symm

/-- `LevelChoices n` is nonempty for `n ≥ 2`. -/
theorem levelChoices_nonempty {n : ℕ} (hn : 2 ≤ n) : Nonempty (LevelChoices n) :=
  ⟨fun _ => ⟨0, by have := four_le_hierBranch hn; omega⟩⟩

/-- `StepSpace n k` is nonempty for `n ≥ 2`. -/
theorem stepSpace_nonempty {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) :
    Nonempty (StepSpace n k) :=
  ⟨⟨fun i => ⟨0, by
        have h1 := four_le_hierBranch hn
        have h2 := hierBranch_le_stageSubblocks hn k i
        omega⟩,
    fun _ => ⟨0, blockLen_pos hn _⟩,
    ⟨0, blockLen_pos hn _⟩⟩⟩

/-- Recursive block index $a_s$ at stage `s` ($0 \le s \le n - 1$) determined by `k` and
`subIdx`. -/
def blockIdxOf {n : ℕ} (k : LevelChoices n)
    (subIdx : (i : Fin (n - 1)) → Fin (stageSubblocks k i - 1)) : ℕ → ℕ
  | 0 => 0
  | s + 1 =>
    if hs : s < n - 1 then
      blockIdxOf k subIdx s * stageSubblocks k ⟨s, hs⟩ + ((subIdx ⟨s, hs⟩).val + 1)
    else
      blockIdxOf k subIdx s

/-- At stage 0, `blockIdxOf k subIdx 0 = 0`. -/
theorem blockIdxOf_zero {n : ℕ} (k : LevelChoices n)
    (subIdx : (i : Fin (n - 1)) → Fin (stageSubblocks k i - 1)) :
    blockIdxOf k subIdx 0 = 0 := by
  unfold blockIdxOf
  rfl

/-- Step recurrence for `blockIdxOf` at valid stages `s < n - 1`. -/
theorem blockIdxOf_succ {n : ℕ} (k : LevelChoices n)
    (subIdx : (i : Fin (n - 1)) → Fin (stageSubblocks k i - 1)) {s : ℕ} (hs : s < n - 1) :
    blockIdxOf k subIdx (s + 1) =
      blockIdxOf k subIdx s * stageSubblocks k ⟨s, hs⟩ + ((subIdx ⟨s, hs⟩).val + 1) := by
  simp [blockIdxOf, hs]

/-- Valid block index bound: `blockIdxOf k subIdx s < numBlocks n (levelOf k s)`. -/
theorem blockIdxOf_lt {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n)
    (subIdx : (i : Fin (n - 1)) → Fin (stageSubblocks k i - 1)) {s : ℕ} (hs : s ≤ n - 1) :
    blockIdxOf k subIdx s < numBlocks n (levelOf k s) := by
  induction s with
  | zero =>
    simp [blockIdxOf, numBlocks, levelOf_zero]
  | succ t ih =>
    have ht : t < n - 1 := by omega
    simp only [blockIdxOf, ht, ↓reduceDIte]
    have iht := ih (by omega)
    have hlt := (subIdx ⟨t, ht⟩).isLt
    have hM := hierBranch_le_stageSubblocks hn k ⟨t, ht⟩
    have hm := four_le_hierBranch hn
    have hpow : numBlocks n (levelOf k (t + 1)) =
        numBlocks n (levelOf k t) * stageSubblocks k ⟨t, ht⟩ := by
      unfold numBlocks stageSubblocks
      dsimp only
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt (levelOf_lt_succ hn k ht))]
    rw [hpow]
    have h1 : (blockIdxOf k subIdx t + 1) * stageSubblocks k ⟨t, ht⟩ ≤
        numBlocks n (levelOf k t) * stageSubblocks k ⟨t, ht⟩ :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt iht)
    have h2 : blockIdxOf k subIdx t * stageSubblocks k ⟨t, ht⟩ + stageSubblocks k ⟨t, ht⟩ =
        (blockIdxOf k subIdx t + 1) * stageSubblocks k ⟨t, ht⟩ := by ring
    omega

/-- `blockIdxOf k subIdx s` depends only on `subIdx` at indices `< s`. -/
theorem blockIdxOf_congr {n : ℕ} (k : LevelChoices n)
    {r₁ r₂ : (i : Fin (n - 1)) → Fin (stageSubblocks k i - 1)} {s : ℕ}
    (h : ∀ i : Fin (n - 1), i.val < s → r₁ i = r₂ i) :
    blockIdxOf k r₁ s = blockIdxOf k r₂ s := by
  induction s with
  | zero => rfl
  | succ t ih =>
    simp only [blockIdxOf]
    split_ifs with ht
    · rw [ih (fun i hi => h i (by omega)), h ⟨t, ht⟩ (by dsimp only; omega)]
    · exact ih (fun i hi => h i (by omega))

/-- Nestedness of the generated block sequence: for `s₁ ≤ s₂ ≤ n - 1`,
`blockIdxOf k r s₂ / (hierBranch n) ^ (levelOf k s₂ - levelOf k s₁) = blockIdxOf k r s₁`. -/
theorem blockIdxOf_div_eq {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n)
    (r : (i : Fin (n - 1)) → Fin (stageSubblocks k i - 1)) {s₁ s₂ : ℕ}
    (h1 : s₁ ≤ s₂) (h2 : s₂ ≤ n - 1) :
    blockIdxOf k r s₂ / (hierBranch n) ^ (levelOf k s₂ - levelOf k s₁) = blockIdxOf k r s₁ := by
  induction h1 with
  | refl => simp
  | @step t ht ih =>
    have ht_lt : t < n - 1 := by omega
    simp only [blockIdxOf, ht_lt, ↓reduceDIte]
    have hle1 : levelOf k s₁ ≤ levelOf k t := levelOf_mono k ht
    have hle2 : levelOf k t ≤ levelOf k (t + 1) := le_of_lt (levelOf_lt_succ hn k ht_lt)
    have hpow : (hierBranch n) ^ (levelOf k (t + 1) - levelOf k s₁) =
        stageSubblocks k ⟨t, ht_lt⟩ * (hierBranch n) ^ (levelOf k t - levelOf k s₁) := by
      unfold stageSubblocks
      dsimp only
      rw [← pow_add]
      congr 1
      omega
    have hM_pos : 0 < stageSubblocks k ⟨t, ht_lt⟩ :=
      lt_of_lt_of_le (hierBranch_pos hn) (hierBranch_le_stageSubblocks hn k ⟨t, ht_lt⟩)
    have hr_lt : (r ⟨t, ht_lt⟩).val + 1 < stageSubblocks k ⟨t, ht_lt⟩ := by
      have hlt := (r ⟨t, ht_lt⟩).isLt
      have hM := hierBranch_le_stageSubblocks hn k ⟨t, ht_lt⟩
      have hm := four_le_hierBranch hn
      omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ hM_pos,
      Nat.div_eq_of_lt hr_lt, zero_add]
    exact ih (by omega)

/-- The `i`-th sampled universe point $x_i \in [0..u_{\mathrm{sub}})$ from `s : StepSpace n k`. -/
def samplePoint {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) (s : StepSpace n k) (i : Fin n) :
    Fin (uSub n) :=
  if hi : i.val < n - 1 then
    ⟨(blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
        (s.subIdx ⟨i.val, hi⟩).val) * blockLen n (levelOf k (i.val + 1)) +
        (s.offset ⟨i.val, hi⟩).val,
      by
        have hlt_a := blockIdxOf_lt hn k s.subIdx (by omega : i.val ≤ n - 1)
        have hlt_r := (s.subIdx ⟨i.val, hi⟩).isLt
        have hlt_o : (s.offset ⟨i.val, hi⟩).val < blockLen n (levelOf k (i.val + 1)) :=
          (s.offset ⟨i.val, hi⟩).isLt
        have hM := hierBranch_le_stageSubblocks hn k ⟨i.val, hi⟩
        have hm := four_le_hierBranch hn
        have hsub_lt : blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
            (s.subIdx ⟨i.val, hi⟩).val < numBlocks n (levelOf k (i.val + 1)) := by
          have hpow : numBlocks n (levelOf k (i.val + 1)) =
              numBlocks n (levelOf k i.val) * stageSubblocks k ⟨i.val, hi⟩ := by
            unfold numBlocks stageSubblocks
            dsimp only
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt (levelOf_lt_succ hn k hi))]
          rw [hpow]
          have h1 : (blockIdxOf k s.subIdx i.val + 1) * stageSubblocks k ⟨i.val, hi⟩ ≤
              numBlocks n (levelOf k i.val) * stageSubblocks k ⟨i.val, hi⟩ :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt_a)
          have h2 : blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
              stageSubblocks k ⟨i.val, hi⟩ =
              (blockIdxOf k s.subIdx i.val + 1) * stageSubblocks k ⟨i.val, hi⟩ := by ring
          omega
        have hprod := numBlocks_mul_blockLen (le_of_lt (levelOf_lt_hierLevels hn k
          (by omega : i.val + 1 ≤ n - 1)))
        have hmul1 : (blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
            (s.subIdx ⟨i.val, hi⟩).val + 1) * blockLen n (levelOf k (i.val + 1)) ≤ uSub n := by
          rw [← hprod]
          exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hsub_lt)
        have hmul2 : (blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
            (s.subIdx ⟨i.val, hi⟩).val) * blockLen n (levelOf k (i.val + 1)) +
            blockLen n (levelOf k (i.val + 1)) =
            (blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
            (s.subIdx ⟨i.val, hi⟩).val + 1) * blockLen n (levelOf k (i.val + 1)) := by ring
        omega⟩
  else
    ⟨blockIdxOf k s.subIdx (n - 1) * blockLen n (levelOf k (n - 1)) + s.lastOffset.val,
      by
        have hlt_a := blockIdxOf_lt hn k s.subIdx (le_rfl : n - 1 ≤ n - 1)
        have hlt_o := s.lastOffset.isLt
        have hprod := numBlocks_mul_blockLen (le_of_lt (levelOf_lt_hierLevels hn k le_rfl))
        have hmul1 : (blockIdxOf k s.subIdx (n - 1) + 1) * blockLen n (levelOf k (n - 1)) ≤
            uSub n := by
          rw [← hprod]
          exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt_a)
        have hmul2 : blockIdxOf k s.subIdx (n - 1) * blockLen n (levelOf k (n - 1)) +
            blockLen n (levelOf k (n - 1)) =
            (blockIdxOf k s.subIdx (n - 1) + 1) * blockLen n (levelOf k (n - 1)) := by ring
        omega⟩

/-- Every sampled point $x_i$ lies inside the block $B_i$ (Section 5.1). -/
theorem samplePoint_mem_blockElems {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n)
    (s : StepSpace n k) (i : Fin n) :
    samplePoint hn k s i ∈ blockElems n (levelOf k i.val) (blockIdxOf k s.subIdx i.val) := by
  by_cases hi : i.val < n - 1
  · have hmem_sub : samplePoint hn k s i ∈
        blockElems n (levelOf k (i.val + 1))
          (blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
            (s.subIdx ⟨i.val, hi⟩).val) := by
      rw [mem_blockElems_iff_bounds hn]
      simp only [samplePoint, hi, ↓reduceDIte]
      have ho : (s.offset ⟨i.val, hi⟩).val < blockLen n (levelOf k (i.val + 1)) :=
        (s.offset ⟨i.val, hi⟩).isLt
      have hmul : (blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
          (s.subIdx ⟨i.val, hi⟩).val + 1) * blockLen n (levelOf k (i.val + 1)) =
          (blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
          (s.subIdx ⟨i.val, hi⟩).val) * blockLen n (levelOf k (i.val + 1)) +
          blockLen n (levelOf k (i.val + 1)) := by ring
      omega
    have hM_pos : 0 < stageSubblocks k ⟨i.val, hi⟩ :=
      lt_of_lt_of_le (hierBranch_pos hn) (hierBranch_le_stageSubblocks hn k ⟨i.val, hi⟩)
    have hr_lt : (s.subIdx ⟨i.val, hi⟩).val < stageSubblocks k ⟨i.val, hi⟩ := by
      have hlt := (s.subIdx ⟨i.val, hi⟩).isLt
      have hM := hierBranch_le_stageSubblocks hn k ⟨i.val, hi⟩
      have hm := four_le_hierBranch hn
      omega
    refine blockElems_subset_of_div_eq (le_of_lt (levelOf_lt_succ hn k hi))
      (le_of_lt (levelOf_lt_hierLevels hn k (by omega))) ?_ hmem_sub
    change (blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
        (s.subIdx ⟨i.val, hi⟩).val) / stageSubblocks k ⟨i.val, hi⟩ = blockIdxOf k s.subIdx i.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hr_lt, zero_add]
  · have heq : i.val = n - 1 := by omega
    rw [heq, mem_blockElems_iff_bounds hn]
    simp only [samplePoint, hi, ↓reduceDIte]
    have ho := s.lastOffset.isLt
    have hmul : (blockIdxOf k s.subIdx (n - 1) + 1) * blockLen n (levelOf k (n - 1)) =
        blockIdxOf k s.subIdx (n - 1) * blockLen n (levelOf k (n - 1)) +
        blockLen n (levelOf k (n - 1)) := by ring
    omega

/-- The sampled points $x_0 < x_1 < \dots < x_{n-1}$ are strictly increasing (Section 5.1). -/
theorem samplePoint_strictMono {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) (s : StepSpace n k) :
    StrictMono (samplePoint hn k s) := by
  intro i j hij
  have hi : i.val < n - 1 := by omega
  have hxi_lt : (samplePoint hn k s i).val <
      blockIdxOf k s.subIdx (i.val + 1) * blockLen n (levelOf k (i.val + 1)) := by
    simp only [samplePoint, hi, ↓reduceDIte, blockIdxOf]
    have ho : (s.offset ⟨i.val, hi⟩).val < blockLen n (levelOf k (i.val + 1)) :=
      (s.offset ⟨i.val, hi⟩).isLt
    have hmul : (blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
        ((s.subIdx ⟨i.val, hi⟩).val + 1)) * blockLen n (levelOf k (i.val + 1)) =
        (blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
        (s.subIdx ⟨i.val, hi⟩).val) * blockLen n (levelOf k (i.val + 1)) +
        blockLen n (levelOf k (i.val + 1)) := by ring
    omega
  have hxj_mem : samplePoint hn k s j ∈
      blockElems n (levelOf k (i.val + 1)) (blockIdxOf k s.subIdx (i.val + 1)) := by
    have hmem_j := samplePoint_mem_blockElems hn k s j
    have hj_le : j.val ≤ n - 1 := by omega
    refine blockElems_subset_of_div_eq (levelOf_mono k (by omega : i.val + 1 ≤ j.val))
      (le_of_lt (levelOf_lt_hierLevels hn k hj_le)) ?_ hmem_j
    exact blockIdxOf_div_eq hn k s.subIdx (by omega) hj_le
  have hxj_ge := ((mem_blockElems_iff_bounds hn).mp hxj_mem).1
  change (samplePoint hn k s i).val < (samplePoint hn k s j).val
  exact lt_of_lt_of_le hxi_lt hxj_ge

/-- Explicit value of `samplePoint` at stages `i < n - 1`. -/
theorem samplePoint_val_lt {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) (s : StepSpace n k)
    (i : Fin (n - 1)) :
    (samplePoint hn k s ⟨i.val, by omega⟩).val =
      (blockIdxOf k s.subIdx i.val * stageSubblocks k i + (s.subIdx i).val) *
        blockLen n (levelOf k (i.val + 1)) + (s.offset i).val := by
  simp only [samplePoint, i.isLt, ↓reduceDIte]

/-- Explicit level-`ℓ_{i+1}` block index of `samplePoint` at stage `i < n - 1`. -/
theorem samplePoint_div_nextLevel {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) (s : StepSpace n k)
    (i : Fin (n - 1)) :
    (samplePoint hn k s ⟨i.val, by omega⟩).val / blockLen n (levelOf k (i.val + 1)) =
      blockIdxOf k s.subIdx i.val * stageSubblocks k i + (s.subIdx i).val := by
  rw [samplePoint_val_lt hn k s i]
  have hbl := blockLen_pos hn (levelOf k (i.val + 1))
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbl, Nat.div_eq_of_lt (s.offset i).isLt, zero_add]

/-- Explicit value of `samplePoint` at the final coordinate `n - 1`. -/
theorem samplePoint_last_val {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) (s : StepSpace n k) :
    (samplePoint hn k s ⟨n - 1, by omega⟩).val =
      blockIdxOf k s.subIdx (n - 1) * blockLen n (levelOf k (n - 1)) + s.lastOffset.val := by
  simp [samplePoint]

/-- The strictly increasing size-$n$ sequence in `[0..uSub n)` produced by `(k, s)`. -/
def sampleSeq {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) (s : StepSpace n k) : IncSeq (uSub n) n :=
  OrderEmbedding.ofStrictMono (samplePoint hn k s) (samplePoint_strictMono hn k s)

/-- Coordinate evaluation of `sampleSeq` equals `samplePoint`. -/
@[simp]
theorem sampleSeq_apply {n : ℕ} (hn : 2 ≤ n) (k : LevelChoices n) (s : StepSpace n k)
    (i : Fin n) :
    sampleSeq hn k s i = samplePoint hn k s i := by
  unfold sampleSeq
  rfl

/-- The Section 5 hierarchical random process distribution on `IncSeq (uSub n) n`. -/
noncomputable def hierarchicalPMF {n : ℕ} (hn : 2 ≤ n) : PMF (IncSeq (uSub n) n) :=
  have : Nonempty (LevelChoices n) := levelChoices_nonempty hn
  (Cslib.Probability.PMF.uniformOfFintype (LevelChoices n)).bind fun k =>
    have : Nonempty (StepSpace n k) := stepSpace_nonempty hn k
    (Cslib.Probability.PMF.uniformOfFintype (StepSpace n k)).map (sampleSeq hn k)

/-- Exact average-of-averages evaluation of `hierarchicalPMF` on any event `P`. -/
theorem hierarchicalPMF_toOuterMeasure_toReal {n : ℕ} (hn : 2 ≤ n) (P : IncSeq (uSub n) n → Prop)
    [DecidablePred P] :
    ((hierarchicalPMF hn).toOuterMeasure {x | P x}).toReal =
      (∑ k : LevelChoices n,
        ((Finset.univ.filter (fun s : StepSpace n k => P (sampleSeq hn k s))).card : ℝ) /
          (Fintype.card (StepSpace n k) : ℝ)) /
        (Fintype.card (LevelChoices n) : ℝ) := by
  classical
  have : Nonempty (LevelChoices n) := levelChoices_nonempty hn
  unfold hierarchicalPMF
  rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  trans (∑ k : LevelChoices n,
      (1 / (Fintype.card (LevelChoices n) : ℝ)) *
        (((Finset.univ.filter (fun s : StepSpace n k => P (sampleSeq hn k s))).card : ℝ) /
          (Fintype.card (StepSpace n k) : ℝ)))
  · refine Finset.sum_congr rfl fun k _ => ?_
    have : Nonempty (StepSpace n k) := stepSpace_nonempty hn k
    congr 1
    · simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, one_div]
    · rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hinner :
          ∑ s : StepSpace n k,
            (if s ∈ sampleSeq hn k ⁻¹' {x | P x} then
              ((Cslib.Probability.PMF.uniformOfFintype (StepSpace n k)) s).toReal
            else 0) =
          ∑ s : StepSpace n k,
            (if P (sampleSeq hn k s) then (1 : ℝ) / (Fintype.card (StepSpace n k) : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hP : P (sampleSeq hn k s)
        · simp only [Set.mem_preimage, Set.mem_ofPred_eq, hP, ↓reduceIte,
            Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, one_div]
        · simp [hP]
      rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one_div]
  · rw [← Finset.mul_sum, one_div_mul_eq_div]

end Papers.arxiv_2403_07760
