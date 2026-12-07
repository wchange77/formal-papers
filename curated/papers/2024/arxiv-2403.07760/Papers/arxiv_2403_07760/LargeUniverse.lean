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

public import Papers.arxiv_2403_07760.AbnormalProb
public import Papers.arxiv_2403_07760.Reduction

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Part 3): Sparse-Stage Coloring Bound and Headline Lower Bounds

This module completes Section 5.2 (lines 273–284) and derives the headline lower bounds of Dmitry
Kosolobov's *Simplified Tight Bounds for Monotone Minimal Perfect Hashing* (`arXiv:2403.07760`):

* `sparseStages`, `card_sparseStages_ge`, and `odd_n_sparse_stages_counterexample`: sharp
  $\lfloor n / 2 \rfloor$ pigeonhole lower bound on the number of stages $i \in [0..n-1)$ with
  $x_i \in \bar{S}^i$ when $B_{n-1}$ is normal and $f(x_{n-1}) = n - 1$, together with a compiling
  witness at odd $n = 113$ showing that the literal $\ge n / 2$ bound of line 274 fails by $1/2$
  for odd $n$.
* `prob_sparseHits_le`: chain-rule bound $\le (3 / n)^{|M|}$ for hitting $\bar{S}^i$ with color
  $i$ at every stage $i \in M$ (line 283).
* `largeUniverse_hierarchical_prob_le` and `exists_largeUniverse_distribution`: full Section 5
  theorem producing a distribution on `IncSeq (2 ^ (2 ^ (n ^ 3))) n` where every coloring succeeds
  with probability at most $n^{-n/24}$ for all $n \ge 2$.
* `deterministic_mmphf_lower_bound` and `randomized_mmphf_lower_bound`: the paper's headline
  $\Omega(n \min\{\log\log\log(u / n), \log n\})$ space lower bounds for deterministic and
  randomized MMPHFs whenever $u \ge (1 + \varepsilon) n$.
-/

public section

namespace Papers.arxiv_2403_07760

/-! ### Sparse-Stage Pigeonhole Bound and Odd-`n` Witness (Section 5.2, line 274) -/

/-- The set of stages `i : Fin (n - 1)` at which `x_i ∈ Sbar^i`. -/
noncomputable def sparseStages {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n)
    (k : LevelChoices n) (s : StepSpace n k) : Finset (Fin (n - 1)) := by
  classical
  exact Finset.univ.filter fun i : Fin (n - 1) =>
    samplePoint hn k s ⟨i.val, by omega⟩ ∈
      Sbar f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
        (levelIntervalLen n (i.val + 1)) (k i)

/-- Membership characterization of `sparseStages`. -/
theorem mem_sparseStages_iff {n : ℕ} {hn : 2 ≤ n} {f : Coloring (uSub n) n}
    {k : LevelChoices n} {s : StepSpace n k} {i : Fin (n - 1)} :
    i ∈ sparseStages hn f k s ↔
      samplePoint hn k s ⟨i.val, by omega⟩ ∈
        Sbar f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
          (levelIntervalLen n (i.val + 1)) (k i) := by
  classical
  unfold sparseStages
  simp

/-- Sharp pigeonhole bound (Section 5.2, line 274): if $B_{n-1}$ is normal and $f(x_{n-1}) = n - 1$,
then at least $\lfloor n / 2 \rfloor$ stages `i : Fin (n - 1)` satisfy $x_i \in \bar{S}^i$. -/
theorem card_sparseStages_ge {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n)
    (k : LevelChoices n) (s : StepSpace n k)
    (hNormal : ¬ IsAbnormalFinal f k s.subIdx)
    (hLast : f (samplePoint hn k s ⟨n - 1, by omega⟩) = ⟨n - 1, by omega⟩) :
    n / 2 ≤ (sparseStages hn f k s).card := by
  classical
  let Dstages := Finset.univ.filter fun i : Fin (n - 1) =>
    samplePoint hn k s ⟨i.val, by omega⟩ ∈
      Dbar f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
        (levelIntervalLen n (i.val + 1)) (k i)
  have hpart : Dstages.card + (sparseStages hn f k s).card = n - 1 := by
    have hcompl : sparseStages hn f k s = Finset.univ \ Dstages := by
      ext i
      rw [mem_sparseStages_iff, mem_Sbar_iff]
      simp only [Dstages, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
      have hmem := samplePoint_mem_blockElems hn k s ⟨i.val, by omega⟩
      simp [hmem]
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    have hle : Dstages.card ≤ n - 1 := by
      calc
        Dstages.card ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_filter_le _ _
        _ = n - 1 := by simp
    omega
  let Bfinal := blockElems n (levelOf k (n - 1)) (blockIdxOf k s.subIdx (n - 1))
  have hBpos : 0 < Bfinal.card := by
    rw [card_blockElems hn (le_of_lt (levelOf_lt_hierLevels hn k le_rfl))
      (blockIdxOf_lt hn k s.subIdx le_rfl)]
    exact blockLen_pos hn _
  have hdense_sum : 2 * Dstages.card * Bfinal.card ≤
      n * ∑ i ∈ Dstages, colorCount f ⟨i.val, by omega⟩ Bfinal := by
    calc
      2 * Dstages.card * Bfinal.card
        = ∑ _i ∈ Dstages, (2 * Bfinal.card) := by simp; ring
      _ ≤ ∑ i ∈ Dstages, (n * colorCount f ⟨i.val, by omega⟩ Bfinal) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hD := (Finset.mem_filter.mp hi).2
          have hd := dense_of_normal_of_mem_Dbar hn f k s i hNormal hD
          exact (isDense_iff.mp (isDenseBlock_iff.mp hd)).2
      _ = n * ∑ i ∈ Dstages, colorCount f ⟨i.val, by omega⟩ Bfinal := (Finset.mul_sum _ _ _).symm
  have hcc_last : 1 ≤ colorCount f ⟨n - 1, by omega⟩ Bfinal := by
    rw [colorCount_eq_card_filter]
    exact Finset.card_pos.mpr ⟨samplePoint hn k s ⟨n - 1, by omega⟩,
      Finset.mem_filter.mpr ⟨samplePoint_mem_blockElems hn k s ⟨n - 1, by omega⟩, hLast⟩⟩
  have hcc_sum_lt : (∑ i ∈ Dstages, colorCount f ⟨i.val, by omega⟩ Bfinal) < Bfinal.card := by
    let colors : Finset (Fin n) := Dstages.image fun i => ⟨i.val, by omega⟩
    have hnotmem : (⟨n - 1, by omega⟩ : Fin n) ∉ colors := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have hv := congrArg Fin.val hi; dsimp only at hv; omega
    have hsum_colors :
        ∑ i ∈ Dstages, colorCount f ⟨i.val, by omega⟩ Bfinal =
          ∑ c ∈ colors, colorCount f c Bfinal := by
      symm
      refine Finset.sum_image fun a _ b _ h => ?_
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext hv
    have hsum_all : ∑ c : Fin n, colorCount f c Bfinal = Bfinal.card := sum_colorCount f Bfinal
    have hsub : insert (⟨n - 1, by omega⟩ : Fin n) colors ⊆ Finset.univ := Finset.subset_univ _
    have hle : ∑ c ∈ insert (⟨n - 1, by omega⟩ : Fin n) colors, colorCount f c Bfinal ≤
        Bfinal.card := by
      rw [← hsum_all]
      exact Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_insert hnotmem, ← hsum_colors] at hle
    omega
  have hstrict : 2 * Dstages.card * Bfinal.card < n * Bfinal.card :=
    lt_of_le_of_lt hdense_sum (Nat.mul_lt_mul_of_pos_left hcc_sum_lt (by omega))
  have h2D_lt : 2 * Dstages.card < n := lt_of_mul_lt_mul_right hstrict (Nat.zero_le _)
  omega

/-- Helper parameterized by an abstract `n` with `hn_eq : n = 113` so Lean does not unfold
`uSub 113` during linear-arithmetic tactics. -/
private lemma odd_n_sparse_stages_counterexample_of_eq (n : ℕ) (hn_eq : n = 113) :
    ∃ (hn : 2 ≤ n) (f : Coloring (uSub n) n) (k : LevelChoices n) (s : StepSpace n k),
      Odd n ∧
      Encodes f (sampleSeq hn k s) ∧
      ¬ IsAbnormalFinal f k s.subIdx ∧
      ((sparseStages hn f k s).card : ℝ) < (n : ℝ) / 2 := by
  classical
  have hn : 2 ≤ n := by omega
  let P : ℕ := n * n
  have hP_eq : P = 12769 := by dsimp only [P]; rw [hn_eq]
  have hP_pos : 0 < P := by omega
  let f : Coloring (uSub n) n := fun x =>
    if hr : x.val % P < 56 * 227 then ⟨(x.val % P) / 227, by omega⟩
    else ⟨56 + (x.val % P - 56 * 227), by
      have hlt : x.val % P < P := Nat.mod_lt _ hP_pos
      omega⟩
  have hP_dvd_bl : ∀ ℓ < hierLevels n, P ∣ blockLen n ℓ := fun ℓ hℓ =>
    dvd_trans (sq_dvd_hierBranch hn) (hierBranch_dvd_blockLen hℓ)
  have hres_count : ∀ (ℓ a : ℕ), ℓ < hierLevels n → a < numBlocks n ℓ →
      ∀ r₀ < P,
        ((blockElems n ℓ a).filter fun x : Fin (uSub n) => x.val % P = r₀).card =
          blockLen n ℓ / P := by
    intro ℓ a hℓ ha r₀ hr₀
    obtain ⟨q, hq⟩ := hP_dvd_bl ℓ hℓ
    have hq' : blockLen n ℓ = q * P := by rw [hq, mul_comm]
    have hq_div : blockLen n ℓ / P = q := by
      rw [hq, Nat.mul_div_cancel_left _ hP_pos]
    rw [hq_div]
    have hprod := numBlocks_mul_blockLen (le_of_lt hℓ)
    have ha_le : (a + 1) * blockLen n ℓ ≤ uSub n := by
      rw [← hprod]; exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ha)
    let emb : Fin q → Fin (uSub n) := fun j =>
      ⟨a * blockLen n ℓ + (j.val * P + r₀), by
        have h1 : (j.val + 1) * P ≤ q * P := Nat.mul_le_mul_right P (Nat.succ_le_of_lt j.isLt)
        have h2 : a * blockLen n ℓ + blockLen n ℓ = (a + 1) * blockLen n ℓ := by ring
        have h3 : j.val * P + P = (j.val + 1) * P := by ring
        omega⟩
    have hcard : ((blockElems n ℓ a).filter fun x : Fin (uSub n) => x.val % P = r₀).card =
        (Finset.univ : Finset (Fin q)).card := by
      symm
      refine Finset.card_bij (fun j _ => emb j) ?_ ?_ ?_
      · intro j _
        refine Finset.mem_filter.mpr ⟨(mem_blockElems_iff_bounds hn).mpr ⟨?_, ?_⟩, ?_⟩
        · dsimp only [emb]; omega
        · dsimp only [emb]
          have h1 : (j.val + 1) * P ≤ q * P := Nat.mul_le_mul_right P (Nat.succ_le_of_lt j.isLt)
          have h2 : a * blockLen n ℓ + blockLen n ℓ = (a + 1) * blockLen n ℓ := by ring
          have h3 : j.val * P + P = (j.val + 1) * P := by ring
          omega
        · dsimp only [emb]
          have hmul : a * blockLen n ℓ + (j.val * P + r₀) = (a * q + j.val) * P + r₀ := by
            rw [hq]; ring
          rw [hmul, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀]
      · intro j₁ _ j₂ _ h
        have hv := congrArg Fin.val h
        dsimp only [emb] at hv
        have hmul : j₁.val * P = j₂.val * P := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hP_pos hmul)
      · intro x hx
        obtain ⟨hxB, hxmod⟩ := Finset.mem_filter.mp hx
        obtain ⟨hlo, hhi⟩ := (mem_blockElems_iff_bounds hn).mp hxB
        let d := x.val - a * blockLen n ℓ
        have hd_lt : d < q * P := by
          have h2 : a * blockLen n ℓ + blockLen n ℓ = (a + 1) * blockLen n ℓ := by ring
          omega
        have hd_mod : d % P = r₀ := by
          have hx_eq : x.val = d + (a * q) * P := by
            have : a * blockLen n ℓ = (a * q) * P := by rw [hq]; ring
            omega
          rw [hx_eq, Nat.add_mul_mod_self_right] at hxmod
          exact hxmod
        have hj_lt : d / P < q := (Nat.div_lt_iff_lt_mul hP_pos).mpr hd_lt
        refine ⟨⟨d / P, hj_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp only [emb]
        have hdm := Nat.div_add_mod d P
        rw [hd_mod, mul_comm] at hdm
        omega
    simpa using hcard
  have hcc_lo : ∀ (ℓ a : ℕ), ℓ < hierLevels n → a < numBlocks n ℓ →
      ∀ c : Fin n, c.val < 56 →
        colorCount f c (blockElems n ℓ a) = 227 * (blockLen n ℓ / P) := by
    intro ℓ a hℓ ha c hc
    rw [colorCount_eq_card_filter]
    let Rset : Finset ℕ := Finset.Ico (c.val * 227) ((c.val + 1) * 227)
    have hflt_eq : (blockElems n ℓ a).filter (fun x => f x = c) =
        Rset.biUnion fun r₀ => (blockElems n ℓ a).filter (fun x => x.val % P = r₀) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, Rset, Finset.mem_Ico]
      constructor
      · intro ⟨hxB, hfx⟩
        refine ⟨x.val % P, ?_, hxB, rfl⟩
        by_cases hr : x.val % P < 56 * 227
        · simp only [f, hr, ↓reduceDIte] at hfx
          have hv : (x.val % P) / 227 = c.val := congrArg Fin.val hfx
          have hdm := Nat.div_add_mod (x.val % P) 227
          have hlt := Nat.mod_lt (x.val % P) (by decide : 0 < 227)
          rw [hv] at hdm
          omega
        · simp only [f, hr, ↓reduceDIte] at hfx
          have hv := congrArg Fin.val hfx; dsimp only at hv; omega
      · rintro ⟨r₀, ⟨hlo, hhi⟩, hxB, hmod⟩
        refine ⟨hxB, ?_⟩
        have hr : x.val % P < 56 * 227 := by omega
        simp only [f, hr, ↓reduceDIte]
        apply Fin.ext
        dsimp only
        rw [hmod]
        have h1 : c.val ≤ r₀ / 227 := (Nat.le_div_iff_mul_le (by decide)).mpr hlo
        have h2 : r₀ / 227 < c.val + 1 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hhi
        omega
    have hpw : Set.PairwiseDisjoint (Rset : Set ℕ)
        (fun r₀ => (blockElems n ℓ a).filter (fun x => x.val % P = r₀)) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    rw [hflt_eq, Finset.card_biUnion hpw]
    trans (∑ _r₀ ∈ Rset, (blockLen n ℓ / P))
    · refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
      have hhi := (Finset.mem_Ico.mp hr₀).2
      exact hres_count ℓ a hℓ ha r₀ (by omega)
    · have hcardR : Rset.card = 227 := by
        dsimp only [Rset]; rw [Nat.card_Ico]; omega
      simp [hcardR]
  have hcc_hi : ∀ (ℓ a : ℕ), ℓ < hierLevels n → a < numBlocks n ℓ →
      ∀ c : Fin n, 56 ≤ c.val →
        colorCount f c (blockElems n ℓ a) = blockLen n ℓ / P := by
    intro ℓ a hℓ ha c hc
    rw [colorCount_eq_card_filter]
    let r₀ : ℕ := 56 * 227 + (c.val - 56)
    have hr₀ : r₀ < P := by have := c.isLt; omega
    have hflt_eq : (blockElems n ℓ a).filter (fun x => f x = c) =
        (blockElems n ℓ a).filter (fun x => x.val % P = r₀) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hxB, hfx⟩
        refine ⟨hxB, ?_⟩
        by_cases hr : x.val % P < 56 * 227
        · simp only [f, hr, ↓reduceDIte] at hfx
          have hv := congrArg Fin.val hfx; dsimp only at hv; omega
        · dsimp only [f] at hfx
          rw [dite_eq_right hr] at hfx
          have hv := congrArg Fin.val hfx
          dsimp only at hv
          have hsub : x.val % P - 56 * 227 = c.val - 56 := by
            have := congrArg (· - 56) hv
            simpa only [Nat.add_sub_cancel_left] using this
          dsimp only [r₀]
          rw [← hsub, Nat.add_sub_of_le (Nat.not_lt.mp hr)]
      · intro ⟨hxB, hmod⟩
        refine ⟨hxB, ?_⟩
        have hr : ¬ (x.val % P < 56 * 227) := by
          dsimp only [r₀] at hmod; rw [hmod]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
        simp only [f, hr, ↓reduceDIte]
        apply Fin.ext
        dsimp only
        rw [hmod]
        dsimp only [r₀]
        rw [Nat.add_sub_cancel_left, Nat.add_sub_of_le hc]
    rw [hflt_eq]
    exact hres_count ℓ a hℓ ha r₀ hr₀
  have h2pow_gt : (2 : ℝ) ^ (-(n : ℝ) / 8) < (1 : ℝ) / 16384 := by
    have h14 : (14 : ℝ) < (n : ℝ) / 8 := by rw [hn_eq]; norm_num
    calc
      (2 : ℝ) ^ (-(n : ℝ) / 8) < (2 : ℝ) ^ (-(14 : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = (1 : ℝ) / 16384 := by norm_num
  have hfrac_lo : ((2 : ℝ) / (n : ℝ) + (2 : ℝ) ^ (-(n : ℝ) / 8)) * (P : ℝ) < 227 := by
    have hP_val : (P : ℝ) = 12769 := by rw [hP_eq]; norm_num
    have hn_val : (n : ℝ) = 113 := by rw [hn_eq]; norm_num
    rw [hP_val, hn_val]
    rw [hn_val] at h2pow_gt
    nlinarith
  have hnotAS_lo : ∀ (ℓ a : ℕ), ℓ < hierLevels n → a < numBlocks n ℓ →
      ∀ c : Fin n, c.val < 56 → ¬ IsAlmostSparse f c (blockElems n ℓ a) := by
    intro ℓ a hℓ ha c hc hAS
    rw [isAlmostSparse_iff, hcc_lo ℓ a hℓ ha c hc, card_blockElems hn (le_of_lt hℓ) ha] at hAS
    obtain ⟨q, hq⟩ := hP_dvd_bl ℓ hℓ
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      have hbl := blockLen_pos hn ℓ
      have : 0 < q := by nlinarith
      exact_mod_cast this
    have hq_div : blockLen n ℓ / P = q := by
      rw [hq, Nat.mul_div_cancel_left _ hP_pos]
    rw [hq_div, hq] at hAS
    push_cast at hAS
    nlinarith
  have hAS_hi : ∀ (ℓ a : ℕ), ℓ < hierLevels n → a < numBlocks n ℓ →
      ∀ c : Fin n, 56 ≤ c.val → IsAlmostSparse f c (blockElems n ℓ a) := by
    intro ℓ a hℓ ha c hc
    rw [isAlmostSparse_iff, hcc_hi ℓ a hℓ ha c hc, card_blockElems hn (le_of_lt hℓ) ha]
    obtain ⟨q, hq⟩ := hP_dvd_bl ℓ hℓ
    have hq_div : blockLen n ℓ / P = q := by
      rw [hq, Nat.mul_div_cancel_left _ hP_pos]
    rw [hq_div, hq]
    push_cast
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 8) := by positivity
    have hP_val : (P : ℝ) = 12769 := by rw [hP_eq]; norm_num
    have hn_val : (n : ℝ) = 113 := by rw [hn_eq]; norm_num
    rw [hP_val, hn_val]
    rw [hn_val] at h2_nn
    nlinarith
  have hdense_lo : ∀ (ℓ a : ℕ), ℓ < hierLevels n → a < numBlocks n ℓ →
      ∀ c : Fin n, c.val < 56 → IsDenseBlock f c ℓ a := by
    intro ℓ a hℓ ha c hc
    rw [isDenseBlock_iff, isDense_iff]
    refine ⟨?_, ?_⟩
    · rw [← Finset.card_pos, card_blockElems hn (le_of_lt hℓ) ha]
      exact blockLen_pos hn ℓ
    · rw [card_blockElems hn (le_of_lt hℓ) ha, hcc_lo ℓ a hℓ ha c hc]
      obtain ⟨q, hq⟩ := hP_dvd_bl ℓ hℓ
      have hq_div : blockLen n ℓ / P = q := by
        rw [hq, Nat.mul_div_cancel_left _ hP_pos]
      rw [hq_div, hq, hP_eq, hn_eq]
      omega
  let k : LevelChoices n := fun _ => ⟨0, by have := four_le_hierBranch hn; omega⟩
  let r0 : (i : Fin (n - 1)) → Fin (stageSubblocks k i - 1) := fun i => ⟨0, by
    have := four_le_hierBranch hn
    have := hierBranch_le_stageSubblocks hn k i
    omega⟩
  let colRes (c : Fin n) : ℕ := if c.val < 56 then c.val * 227 else 56 * 227 + (c.val - 56)
  have hcolRes_lt : ∀ c : Fin n, colRes c < P := by
    intro c
    have := c.isLt
    dsimp only [colRes]
    split_ifs <;> omega
  have hf_res : ∀ (x : Fin (uSub n)) (c : Fin n), x.val % P = colRes c → f x = c := by
    intro x c hmod
    by_cases hc : c.val < 56
    · have h1 : colRes c = c.val * 227 := by simp [colRes, hc]
      rw [h1] at hmod
      have hr : x.val % P < 56 * 227 := by omega
      simp only [f, hr, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      rw [hmod, Nat.mul_div_cancel _ (by decide : 0 < 227)]
    · have h1 : colRes c = 56 * 227 + (c.val - 56) := by simp [colRes, hc]
      rw [h1] at hmod
      have hr : ¬ (x.val % P < 56 * 227) := by
        rw [hmod]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp only [f, hr, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      rw [hmod, Nat.add_sub_cancel_left, Nat.add_sub_of_le (Nat.not_lt.mp hc)]
  have hP_le_bl : ∀ ℓ < hierLevels n, P ≤ blockLen n ℓ := fun ℓ hℓ =>
    Nat.le_of_dvd (blockLen_pos hn ℓ) (hP_dvd_bl ℓ hℓ)
  let s : StepSpace n k :=
    { subIdx := r0
      offset := fun i => ⟨colRes ⟨i.val, by omega⟩,
        lt_of_lt_of_le (hcolRes_lt _) (hP_le_bl _ (levelOf_lt_hierLevels hn k (by omega)))⟩
      lastOffset := ⟨colRes ⟨n - 1, by omega⟩,
        lt_of_lt_of_le (hcolRes_lt _) (hP_le_bl _ (levelOf_lt_hierLevels hn k le_rfl))⟩ }
  refine ⟨hn, f, k, s, ⟨56, by omega⟩, ?_, ?_, ?_⟩
  · rw [encodes_iff]
    intro i
    simp only [sampleSeq_apply]
    apply hf_res
    by_cases hi : i.val < n - 1
    · have hi_eq : i = ⟨(⟨i.val, hi⟩ : Fin (n - 1)).val, by omega⟩ := Fin.ext rfl
      rw [hi_eq, samplePoint_val_lt hn k s ⟨i.val, hi⟩]
      obtain ⟨q, hq⟩ := hP_dvd_bl (levelOf k (i.val + 1)) (levelOf_lt_hierLevels hn k (by omega))
      have hmul : (blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
          (s.subIdx ⟨i.val, hi⟩).val) * blockLen n (levelOf k (i.val + 1)) +
          (s.offset ⟨i.val, hi⟩).val =
          colRes ⟨i.val, by omega⟩ +
            ((blockIdxOf k s.subIdx i.val * stageSubblocks k ⟨i.val, hi⟩ +
              (s.subIdx ⟨i.val, hi⟩).val) * q) * P := by
        dsimp only [s]; rw [hq]; ring
      rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hcolRes_lt _)]
    · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq, samplePoint_last_val hn k s]
      obtain ⟨q, hq⟩ := hP_dvd_bl (levelOf k (n - 1)) (levelOf_lt_hierLevels hn k le_rfl)
      have hmul : blockIdxOf k s.subIdx (n - 1) * blockLen n (levelOf k (n - 1)) +
          s.lastOffset.val =
          colRes ⟨n - 1, by omega⟩ + (blockIdxOf k s.subIdx (n - 1) * q) * P := by
        dsimp only [s]; rw [hq]; ring
      rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hcolRes_lt _)]
  · intro hF
    obtain ⟨i, hAbn⟩ := isAbnormalFinal_iff.mp hF
    rw [isAbnormalAtStage_iff] at hAbn
    by_cases hi56 : i.val < 56
    · have hall : ∀ ℓ < hierLevels n, ∀ a < numBlocks n ℓ,
          IsDenseBlock f ⟨i.val, by omega⟩ ℓ a := fun ℓ hℓ a ha =>
        hdense_lo ℓ a hℓ ha ⟨i.val, by omega⟩ hi56
      rcases hAbn with ⟨_, hAbnL | ⟨_, hSp⟩⟩
      · have hℓ_le : levelOf k i.val + hierBranch n * levelIntervalLen n (i.val + 1) ≤
            hierLevels n := by
          rw [← levelIntervalLen_eq_mul i.isLt]
          exact levelOf_add_len_le hn k (by omega)
        exact not_isAbnormalLevel_of_all_dense hn f ⟨i.val, by omega⟩ hall hℓ_le
          (blockIdxOf_lt hn k s.subIdx (by omega)) (k i) hAbnL
      · exact hSp (hall (levelOf k (n - 1)) (levelOf_lt_hierLevels hn k le_rfl)
          (blockIdxOf k s.subIdx (n - 1)) (blockIdxOf_lt hn k s.subIdx le_rfl))
    · exact hAbn.1 (hAS_hi (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
        (levelOf_lt_hierLevels hn k (by omega)) (blockIdxOf_lt hn k s.subIdx (by omega))
        ⟨i.val, by omega⟩ (by dsimp only; omega))
  · have hsub : sparseStages hn f k s ⊆ Finset.univ.filter (fun i : Fin (n - 1) => 56 ≤ i.val) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt
      push Not at hlt
      have hmemS := mem_sparseStages_iff.mp hi
      have hNotAS := hnotAS_lo (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
        (levelOf_lt_hierLevels hn k (by omega)) (blockIdxOf_lt hn k s.subIdx (by omega))
        ⟨i.val, by omega⟩ hlt
      have hall : ∀ ℓ < hierLevels n, ∀ a < numBlocks n ℓ,
          IsDenseBlock f ⟨i.val, by omega⟩ ℓ a := fun ℓ hℓ a ha =>
        hdense_lo ℓ a hℓ ha ⟨i.val, by omega⟩ hlt
      have hℓ_le : levelOf k i.val + ((k i).val + 1) * levelIntervalLen n (i.val + 1) ≤
          hierLevels n := by
        rw [← levelOf_succ k i.isLt]
        exact le_of_lt (levelOf_lt_hierLevels hn k (by omega))
      have hD_eq := denseRem_eq_block_of_all_dense hn f ⟨i.val, by omega⟩ hall hℓ_le
        (aStart := blockIdxOf k s.subIdx i.val)
      have hDbar_eq : Dbar f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
          (levelIntervalLen n (i.val + 1)) (k i) =
          blockElems n (levelOf k i.val) (blockIdxOf k s.subIdx i.val) := by
        by_cases hAbnL : IsAbnormalLevel f ⟨i.val, by omega⟩ (levelOf k i.val)
            (blockIdxOf k s.subIdx i.val) (levelIntervalLen n (i.val + 1)) (k i)
        · exact Dbar_of_isAbnormalLevel _ _ _ _ _ _ hNotAS hAbnL
        · exact Dbar_of_denseRem_eq _ _ _ _ _ _ hNotAS hAbnL hD_eq
      have hnotD := (mem_Sbar_iff.mp hmemS).2
      rw [hDbar_eq] at hnotD
      exact hnotD (samplePoint_mem_blockElems hn k s ⟨i.val, by omega⟩)
    have hcard_le : (sparseStages hn f k s).card ≤ 56 := by
      have h56 : (Finset.univ.filter (fun i : Fin (n - 1) => 56 ≤ i.val)).card = 56 := by
        have hbij : (Finset.univ.filter (fun i : Fin (n - 1) => 56 ≤ i.val)).card =
            (Finset.univ : Finset (Fin 56)).card := by
          refine Finset.card_bij (fun i hi => ⟨i.val - 56, by
            have := i.isLt; have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb h
            have hv := congrArg Fin.val h; dsimp only at hv
            have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega)
          · intro j _
            exact ⟨⟨56 + j.val, by have := j.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              Fin.ext (by dsimp only; omega)⟩
        simpa using hbij
      exact le_trans (Finset.card_le_card hsub) (le_of_eq h56)
    have hR : ((sparseStages hn f k s).card : ℝ) ≤ 56 := by exact_mod_cast hcard_le
    have hnR : (n : ℝ) = 113 := by rw [hn_eq]; norm_num
    linarith

/-- Witness for Section 5.2 (line 274): at odd `n = 113` (well inside the asymptotic regime),
there exist a coloring `f`, level choices `k`, and step sample `s` such that `f` encodes the
sampled sequence (`Encodes f (sampleSeq _ k s)`) and $B_{n-1}$ is normal
(`¬ IsAbnormalFinal f k s.subIdx`), yet strictly fewer than `n / 2` (in `ℝ`, `56 < 113 / 2`)
stages satisfy $x_i \in \bar{S}^i$. The sharp universal bound is `⌊n / 2⌋`
(`card_sparseStages_ge`). -/
theorem odd_n_sparse_stages_counterexample :
    ∃ (n : ℕ) (hn : 2 ≤ n) (f : Coloring (uSub n) n) (k : LevelChoices n) (s : StepSpace n k),
      Odd n ∧
      Encodes f (sampleSeq hn k s) ∧
      ¬ IsAbnormalFinal f k s.subIdx ∧
      ((sparseStages hn f k s).card : ℝ) < (n : ℝ) / 2 :=
  let ⟨hn, f, k, s, h⟩ := odd_n_sparse_stages_counterexample_of_eq 113 rfl
  ⟨113, hn, f, k, s, h⟩

/-! ### Sparse-Stage Coloring Bound and Full Section 5 Theorem (lines 274–284) -/

/-- Auxiliary arithmetic: for `n ≥ 64` and `hierBranch n ≤ M`,
`(2 / n + 2 ^ (-n / 8)) * (M / (M - 1)) ≤ 3 / n`. -/
private lemma sparse_hit_single_rate_le {n M : ℕ} (hn : 64 ≤ n) (hM : hierBranch n ≤ M) :
    ((2 : ℝ) / (n : ℝ) + (2 : ℝ) ^ (-(n : ℝ) / 8)) * ((M : ℝ) / ((M - 1 : ℕ) : ℝ)) ≤
      3 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2pow_ge : (2 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 8) := by
    have hnat : ∀ t : ℕ, 8 ≤ t → 16 * (t + 1) ≤ 2 ^ t := by
      intro t ht
      induction t with
      | zero => omega
      | succ k ih =>
        by_cases hk : 8 ≤ k
        · have h1 := ih hk
          rw [pow_succ]
          omega
        · have hk7 : k = 7 := by omega
          subst hk7
          norm_num
    have hdiv : 8 ≤ n / 8 := by omega
    have h1 := hnat (n / 8) hdiv
    have h2 : 2 * n ≤ 16 * (n / 8 + 1) := by omega
    have hnat_le : 2 * n ≤ 2 ^ (n / 8) := le_trans h2 h1
    have hR : (2 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ ((n / 8 : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hnat_le
      simpa [Real.rpow_natCast] using this
    refine le_trans hR (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hle : ((n / 8 : ℕ) : ℝ) * 8 ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n 8
    linarith
  have h2neg : (2 : ℝ) ^ (-(n : ℝ) / 8) ≤ 1 / (2 * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left h2pow_ge
      (show (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 8) by positivity)
    have hcancel : (2 : ℝ) ^ (-(n : ℝ) / 8) * (2 : ℝ) ^ ((n : ℝ) / 8) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(n : ℝ) / 8 + (n : ℝ) / 8 = 0 by ring, Real.rpow_zero]
    linarith
  have hsum : (2 : ℝ) / (n : ℝ) + (2 : ℝ) ^ (-(n : ℝ) / 8) ≤ 5 / (2 * (n : ℝ)) := by
    have : (2 : ℝ) / (n : ℝ) + 1 / (2 * (n : ℝ)) = 5 / (2 * (n : ℝ)) := by ring
    linarith
  have hM_ge6 : 6 ≤ M := by
    have hle := le_hierBranch (show 2 ≤ n by omega)
    omega
  have hM_ratio : (M : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ 6 / 5 := by
    have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M)]; simp
    rw [hsub, div_le_iff₀ (by
      have : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge6
      linarith)]
    have : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge6
    linarith
  calc
    ((2 : ℝ) / (n : ℝ) + (2 : ℝ) ^ (-(n : ℝ) / 8)) * ((M : ℝ) / ((M - 1 : ℕ) : ℝ))
      ≤ (5 / (2 * (n : ℝ))) * (6 / 5) :=
        mul_le_mul hsum hM_ratio (by positivity) (by positivity)
    _ = 3 / (n : ℝ) := by ring

/-- Fixed-`M` sparse-hits probability bound (Section 5.2, line 283): for `n ≥ 64`, any fixed
coloring `f`, and any subset `M ⊆ Fin (n - 1)`, the probability that `x_i ∈ Sbar^i` and
`f x_i = i` for every `i ∈ M` is at most `(3 / n) ^ M.card`. -/
theorem prob_sparseHits_le {n : ℕ} (hn64 : 64 ≤ n) (f : Coloring (uSub n) n)
    (M : Finset (Fin (n - 1))) :
    let hn : 2 ≤ n := by omega
    hierProb (fun k s =>
      ∀ i ∈ M,
        samplePoint hn k s ⟨i.val, by omega⟩ ∈
          Sbar f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
            (levelIntervalLen n (i.val + 1)) (k i) ∧
        f (samplePoint hn k s ⟨i.val, by omega⟩) = ⟨i.val, by omega⟩) ≤
      ((3 : ℝ) / (n : ℝ)) ^ M.card := by
  classical
  intro hn
  have hfixedK : ∀ k : LevelChoices n,
      ((Finset.univ.filter fun s : StepSpace n k =>
        ∀ i ∈ M,
          samplePoint hn k s ⟨i.val, by omega⟩ ∈
            Sbar f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
              (levelIntervalLen n (i.val + 1)) (k i) ∧
          f (samplePoint hn k s ⟨i.val, by omega⟩) = ⟨i.val, by omega⟩).card : ℝ) /
        (Fintype.card (StepSpace n k) : ℝ) ≤
      ((3 : ℝ) / (n : ℝ)) ^ M.card := by
    intro k
    let α : Fin (n - 1) → Type := fun i =>
      Fin (stageSubblocks k i - 1) × Fin (blockLen n (levelOf k (i.val + 1)))
    have : ∀ i, Nonempty (α i) := fun i =>
      ⟨(⟨0, by
          have := four_le_hierBranch hn
          have := hierBranch_le_stageSubblocks hn k i
          omega⟩,
        ⟨0, blockLen_pos hn _⟩)⟩
    let lastT := Fin (blockLen n (levelOf k (n - 1)))
    let eStep : StepSpace n k ≃ ((i : Fin (n - 1)) → α i) × lastT :=
      { toFun := fun s => (fun i => (s.subIdx i, s.offset i), s.lastOffset)
        invFun := fun p => ⟨fun i => (p.1 i).1, fun i => (p.1 i).2, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let ptOf (p : (i : Fin (n - 1)) → α i) (i : Fin (n - 1)) : Fin (uSub n) :=
      samplePoint hn k (eStep.symm (p, ⟨0, blockLen_pos hn _⟩)) ⟨i.val, by omega⟩
    let Pstage (i : Fin (n - 1)) (p : (j : Fin (n - 1)) → α j) : Prop :=
      i ∈ M →
        ptOf p i ∈ Sbar f ⟨i.val, by omega⟩ (levelOf k i.val)
          (blockIdxOf k (fun j => (p j).1) i.val) (levelIntervalLen n (i.val + 1)) (k i) ∧
        f (ptOf p i) = ⟨i.val, by omega⟩
    have hpt_dep : ∀ i p₁ p₂, (∀ j : Fin (n - 1), j ≤ i → p₁ j = p₂ j) →
        ptOf p₁ i = ptOf p₂ i := by
      intro i p₁ p₂ h
      apply Fin.ext
      dsimp only [ptOf]
      rw [samplePoint_val_lt hn k _ i, samplePoint_val_lt hn k _ i]
      have hidx : blockIdxOf k (fun j => (p₁ j).1) i.val =
          blockIdxOf k (fun j => (p₂ j).1) i.val := by
        refine blockIdxOf_congr k fun j hj => ?_
        exact congrArg Prod.fst (h j (le_of_lt hj))
      have hi_eq : p₁ i = p₂ i := h i le_rfl
      dsimp only [eStep, Equiv.coe_fn_symm_mk]
      rw [hidx, hi_eq]
    have hdep : ∀ i p₁ p₂, (∀ j : Fin (n - 1), j ≤ i → p₁ j = p₂ j) →
        (Pstage i p₁ ↔ Pstage i p₂) := by
      intro i p₁ p₂ h
      have hidx : blockIdxOf k (fun j => (p₁ j).1) i.val =
          blockIdxOf k (fun j => (p₂ j).1) i.val := by
        refine blockIdxOf_congr k fun j hj => ?_
        exact congrArg Prod.fst (h j (le_of_lt hj))
      simp only [Pstage, hpt_dep i p₁ p₂ h, hidx]
    have hlast_cancel :
        ((Finset.univ.filter fun s : StepSpace n k =>
          ∀ i ∈ M,
            samplePoint hn k s ⟨i.val, by omega⟩ ∈
              Sbar f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
                (levelIntervalLen n (i.val + 1)) (k i) ∧
            f (samplePoint hn k s ⟨i.val, by omega⟩) = ⟨i.val, by omega⟩).card : ℝ) /
          (Fintype.card (StepSpace n k) : ℝ) =
        ((Finset.univ.filter fun p : (i : Fin (n - 1)) → α i => ∀ i, Pstage i p).card : ℝ) /
          (Fintype.card ((i : Fin (n - 1)) → α i) : ℝ) := by
      have hcard_tot : Fintype.card (StepSpace n k) =
          Fintype.card ((i : Fin (n - 1)) → α i) * Fintype.card lastT := by
        rw [Fintype.card_congr eStep, Fintype.card_prod]
      have hpt_s : ∀ s : StepSpace n k, ∀ i : Fin (n - 1),
          samplePoint hn k s ⟨i.val, by omega⟩ = ptOf (eStep s).1 i := by
        intro s i
        apply Fin.ext
        dsimp only [ptOf]
        rw [samplePoint_val_lt hn k _ i, samplePoint_val_lt hn k _ i]
        rfl
      have hcard_flt :
          (Finset.univ.filter fun s : StepSpace n k =>
            ∀ i ∈ M,
              samplePoint hn k s ⟨i.val, by omega⟩ ∈
                Sbar f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
                  (levelIntervalLen n (i.val + 1)) (k i) ∧
              f (samplePoint hn k s ⟨i.val, by omega⟩) = ⟨i.val, by omega⟩).card =
          (Finset.univ.filter fun p : (i : Fin (n - 1)) → α i => ∀ i, Pstage i p).card *
            Fintype.card lastT := by
        have hbij :
            (Finset.univ.filter fun s : StepSpace n k =>
              ∀ i ∈ M,
                samplePoint hn k s ⟨i.val, by omega⟩ ∈
                  Sbar f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
                    (levelIntervalLen n (i.val + 1)) (k i) ∧
                f (samplePoint hn k s ⟨i.val, by omega⟩) = ⟨i.val, by omega⟩).card =
            ((Finset.univ.filter fun p : (i : Fin (n - 1)) → α i => ∀ i, Pstage i p) ×ˢ
              (Finset.univ : Finset lastT)).card := by
          refine Finset.card_bij (fun s _ => eStep s) ?_ ?_ ?_
          · intro s hs
            refine Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, Finset.mem_univ _⟩
            have hmem := (Finset.mem_filter.mp hs).2 i hi
            rw [hpt_s s i] at hmem
            exact hmem
          · intro s₁ _ s₂ _ h; exact eStep.injective h
          · intro q hq
            obtain ⟨hq1, _⟩ := Finset.mem_product.mp hq
            refine ⟨eStep.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩,
              eStep.apply_symm_apply q⟩
            have hP := (Finset.mem_filter.mp hq1).2 i hi
            rw [hpt_s (eStep.symm q) i, eStep.apply_symm_apply]
            exact hP
        rw [hbij, Finset.card_product, Finset.card_univ]
      have hlast_ne : (Fintype.card lastT : ℝ) ≠ 0 := by
        rw [Fintype.card_fin]
        exact ne_of_gt (Nat.cast_pos.mpr (blockLen_pos hn _))
      rw [hcard_tot, hcard_flt]
      push_cast
      exact mul_div_mul_right _ _ hlast_ne
    rw [hlast_cancel]
    let c : Fin (n - 1) → ℝ := fun i => if i ∈ M then (3 : ℝ) / (n : ℝ) else 1
    have hprod_c : ∏ i : Fin (n - 1), c i = ((3 : ℝ) / (n : ℝ)) ^ M.card := by
      simp [c, div_pow]
    have hbound : ∀ i p,
        ((Finset.univ.filter fun v : α i => Pstage i (Function.update p i v)).card : ℝ) ≤
          c i * (Fintype.card (α i) : ℝ) := by
      intro i p
      by_cases hiM : i ∈ M
      · simp only [c, hiM, ↓reduceIte]
        let col : Fin n := ⟨i.val, by omega⟩
        let ℓStart := levelOf k i.val
        let aStart := blockIdxOf k (fun j => (p j).1) i.val
        let step := levelIntervalLen n (i.val + 1)
        let Sset := Sbar f col ℓStart aStart step (k i)
        have hidx_upd : ∀ v : α i,
            blockIdxOf k (fun j => (Function.update p i v j).1) i.val = aStart := by
          intro v
          refine blockIdxOf_congr k fun j hj => ?_
          have hne : j ≠ i := fun h => by subst h; omega
          simp [Function.update, hne]
        have hcard_le_cc :
            (Finset.univ.filter fun v : α i => Pstage i (Function.update p i v)).card ≤
              colorCount f col Sset := by
          rw [colorCount_eq_card_filter]
          refine Finset.card_le_card_of_injOn (fun v => ptOf (Function.update p i v) i) ?_ ?_
          · intro v hv
            have hP := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2 hiM
            rw [hidx_upd v] at hP
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr hP)
          · intro v₁ _ v₂ _ hpt
            have hval := congrArg Fin.val hpt
            dsimp only [ptOf] at hval
            rw [samplePoint_val_lt hn k _ i, samplePoint_val_lt hn k _ i] at hval
            dsimp only [eStep, Equiv.coe_fn_symm_mk] at hval
            rw [hidx_upd v₁, hidx_upd v₂] at hval
            simp only [Function.update_self] at hval
            have hbl := blockLen_pos hn (levelOf k (i.val + 1))
            have ho1 := v₁.2.isLt
            have ho2 := v₂.2.isLt
            have hdiv := congrArg (· / blockLen n (levelOf k (i.val + 1))) hval
            rw [Nat.add_comm _ v₁.2.val, Nat.add_mul_div_right _ _ hbl, Nat.div_eq_of_lt ho1,
              zero_add, Nat.add_comm _ v₂.2.val, Nat.add_mul_div_right _ _ hbl,
              Nat.div_eq_of_lt ho2, zero_add] at hdiv
            have hr_eq : v₁.1.val = v₂.1.val := by omega
            have ho_eq : v₁.2.val = v₂.2.val := by rw [hr_eq] at hval; omega
            exact Prod.ext (Fin.ext hr_eq) (Fin.ext ho_eq)
        have hAS := isAlmostSparse_iff.mp (Sbar_isAlmostSparse hn f col
          (levelIntervalLen_pos hn (i.val + 1))
          (by rw [← levelIntervalLen_eq_mul i.isLt]; exact levelOf_add_len_le hn k (by omega))
          (blockIdxOf_lt hn k (fun j => (p j).1) (by omega)) (k i))
        have hSset_le_B : (Sset.card : ℝ) ≤
            (stageSubblocks k i : ℝ) * (blockLen n (levelOf k (i.val + 1)) : ℝ) := by
          have h1 : Sset.card ≤ (blockElems n ℓStart aStart).card :=
            Finset.card_le_card (Sbar_subset_block _ _ _ _ _ _)
          have h2 : (blockElems n ℓStart aStart).card =
              stageSubblocks k i * blockLen n (levelOf k (i.val + 1)) := by
            rw [card_blockElems hn (le_of_lt (levelOf_lt_hierLevels hn k (by omega)))
              (blockIdxOf_lt hn k (fun j => (p j).1) (by omega)),
              blockLen_eq_mul (le_of_lt (levelOf_lt_succ hn k i.isLt))
                (le_of_lt (levelOf_lt_hierLevels hn k (by omega))),
              stageSubblocks_eq_pow k i]
          rw [h2] at h1
          exact_mod_cast h1
        have hcard_α : (Fintype.card (α i) : ℝ) =
            ((stageSubblocks k i - 1 : ℕ) : ℝ) * (blockLen n (levelOf k (i.val + 1)) : ℝ) := by
          simp [α]
        have hrate := sparse_hit_single_rate_le hn64 (hierBranch_le_stageSubblocks hn k i)
        have hMsub_pos : (0 : ℝ) < ((stageSubblocks k i - 1 : ℕ) : ℝ) := by
          have := four_le_hierBranch hn
          have := hierBranch_le_stageSubblocks hn k i
          have : 0 < stageSubblocks k i - 1 := by omega
          exact_mod_cast this
        calc
          ((Finset.univ.filter fun v : α i => Pstage i (Function.update p i v)).card : ℝ)
            ≤ (colorCount f col Sset : ℝ) := Nat.cast_le.mpr hcard_le_cc
          _ ≤ ((2 : ℝ) / (n : ℝ) + (2 : ℝ) ^ (-(n : ℝ) / 8)) * (Sset.card : ℝ) := hAS
          _ ≤ ((2 : ℝ) / (n : ℝ) + (2 : ℝ) ^ (-(n : ℝ) / 8)) *
                ((stageSubblocks k i : ℝ) * (blockLen n (levelOf k (i.val + 1)) : ℝ)) :=
              mul_le_mul_of_nonneg_left hSset_le_B (by positivity)
          _ = (((2 : ℝ) / (n : ℝ) + (2 : ℝ) ^ (-(n : ℝ) / 8)) *
                ((stageSubblocks k i : ℝ) / ((stageSubblocks k i - 1 : ℕ) : ℝ))) *
                (((stageSubblocks k i - 1 : ℕ) : ℝ) *
                  (blockLen n (levelOf k (i.val + 1)) : ℝ)) := by
              field_simp [ne_of_gt hMsub_pos]
          _ ≤ ((3 : ℝ) / (n : ℝ)) * (Fintype.card (α i) : ℝ) := by
              rw [hcard_α]
              exact mul_le_mul_of_nonneg_right hrate (by positivity)
      · simp only [c, hiM, ↓reduceIte, one_mul]
        exact_mod_cast Finset.card_filter_le _ _
    have hpi := card_pi_filter_le_prod Pstage hdep c (fun i => by dsimp only [c]; split_ifs <;>
      positivity) hbound
    rw [hprod_c] at hpi
    have hcard_pos : (0 : ℝ) < (Fintype.card ((i : Fin (n - 1)) → α i) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    exact (div_le_iff₀ hcard_pos).mpr hpi
  rw [hierProb_eq]
  have hK_pos : (0 : ℝ) < (Fintype.card (LevelChoices n) : ℝ) := by
    have : Nonempty (LevelChoices n) := levelChoices_nonempty hn
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hK_pos]
  calc
    ∑ k : LevelChoices n,
        ((Finset.univ.filter fun s : StepSpace n k =>
          ∀ i ∈ M,
            samplePoint hn k s ⟨i.val, by omega⟩ ∈
              Sbar f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
                (levelIntervalLen n (i.val + 1)) (k i) ∧
            f (samplePoint hn k s ⟨i.val, by omega⟩) = ⟨i.val, by omega⟩).card : ℝ) /
          (Fintype.card (StepSpace n k) : ℝ)
      ≤ ∑ _k : LevelChoices n, (((3 : ℝ) / (n : ℝ)) ^ M.card) :=
        Finset.sum_le_sum fun k _ => hfixedK k
    _ = ((3 : ℝ) / (n : ℝ)) ^ M.card * (Fintype.card (LevelChoices n) : ℝ) := by
        simp [mul_comm]

/-- Main Section 5 probability bound for `n ≥ 64`: under `hierarchicalPMF`, every coloring `f`
of `Fin (uSub n)` encodes the random sequence with probability at most `n ^ (-n / 16)`. -/
theorem largeUniverse_hierarchical_prob_le {n : ℕ} (hn64 : 64 ≤ n) (f : Coloring (uSub n) n) :
    ((hierarchicalPMF (show 2 ≤ n by omega)).toOuterMeasure {x | Encodes f x}).toReal ≤
      (n : ℝ) ^ (-(n : ℝ) / 16) := by
  classical
  have hn : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [hierarchicalPMF_toOuterMeasure_toReal hn (fun x => Encodes f x), ← hierProb_eq]
  let bigMs : Finset (Finset (Fin (n - 1))) := Finset.univ.filter fun M => n / 2 ≤ M.card
  let HitM (M : Finset (Fin (n - 1))) (k : LevelChoices n) (s : StepSpace n k) : Prop :=
    ∀ i ∈ M,
      samplePoint hn k s ⟨i.val, by omega⟩ ∈
        Sbar f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
          (levelIntervalLen n (i.val + 1)) (k i) ∧
      f (samplePoint hn k s ⟨i.val, by omega⟩) = ⟨i.val, by omega⟩
  have hcover : hierProb (fun k s => Encodes f (sampleSeq hn k s)) ≤
      hierProb (fun k s => IsAbnormalFinal f k s.subIdx ∨ ∃ M ∈ bigMs, HitM M k s) := by
    refine hierProb_mono fun k s hEnc => ?_
    by_cases hAbn : IsAbnormalFinal f k s.subIdx
    · exact Or.inl hAbn
    · refine Or.inr ⟨sparseStages hn f k s, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact card_sparseStages_ge hn f k s hAbn
          (by simpa only [sampleSeq_apply] using encodes_iff.mp hEnc ⟨n - 1, by omega⟩)
      · intro i hi
        refine ⟨mem_sparseStages_iff.mp hi, ?_⟩
        simpa only [sampleSeq_apply] using encodes_iff.mp hEnc ⟨i.val, by omega⟩
  have hPartA : hierProb (fun k s => IsAbnormalFinal f k s.subIdx) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 16) := by
    refine le_trans (prob_abnormalFinal_le hn f) ?_
    have h8n : 8 * ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 * (n : ℝ) / 16) := by
      have hsq : 8 * ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
        have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have h64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
        rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
        nlinarith
      refine le_trans hsq (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
      have h64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
      linarith
    have hmul := mul_le_mul_of_nonneg_right h8n (show (0 : ℝ) ≤ (n : ℝ) ^ (-(n : ℝ) / 4) by
      positivity)
    have hexp : (n : ℝ) ^ (3 * (n : ℝ) / 16) * (n : ℝ) ^ (-(n : ℝ) / 4) =
        (n : ℝ) ^ (-(n : ℝ) / 16) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    linarith
  have hPartB : hierProb (fun k s => ∃ M ∈ bigMs, HitM M k s) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 16) := by
    refine le_trans (hierProb_exists_le bigMs HitM) ?_
    have h3n_le1 : (3 : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
      linarith
    have hsum_le : ∑ M ∈ bigMs, hierProb (HitM M) ≤
        ((2 ^ (n - 1) : ℕ) : ℝ) * ((3 : ℝ) / (n : ℝ)) ^ (n / 2) := by
      calc
        ∑ M ∈ bigMs, hierProb (HitM M)
          ≤ ∑ M ∈ bigMs, ((3 : ℝ) / (n : ℝ)) ^ M.card :=
            Finset.sum_le_sum fun M _ => prob_sparseHits_le hn64 f M
        _ ≤ ∑ _M ∈ bigMs, ((3 : ℝ) / (n : ℝ)) ^ (n / 2) :=
            Finset.sum_le_sum fun M hM =>
              pow_le_pow_of_le_one (by positivity) h3n_le1 (Finset.mem_filter.mp hM).2
        _ = (bigMs.card : ℝ) * ((3 : ℝ) / (n : ℝ)) ^ (n / 2) := by simp
        _ ≤ ((2 ^ (n - 1) : ℕ) : ℝ) * ((3 : ℝ) / (n : ℝ)) ^ (n / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : bigMs.card ≤ 2 ^ (n - 1) := by
              calc
                bigMs.card ≤ (Finset.univ : Finset (Finset (Fin (n - 1)))).card :=
                  Finset.card_filter_le _ _
                _ = 2 ^ (n - 1) := by simp
            exact_mod_cast hle
    refine le_trans hsum_le ?_
    have h2_le_n16 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
      have h64 : (2 : ℝ) ^ (6 : ℝ) ≤ (n : ℝ) := by
        have : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
        linarith [show (2 : ℝ) ^ (6 : ℝ) = 64 by norm_num]
      calc
        (2 : ℝ) = ((2 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) h64 (by norm_num)
    have h3_le_n13 : (3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h27 : (3 : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) := by
        have : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
        linarith [show (3 : ℝ) ^ (3 : ℝ) = 27 by norm_num]
      calc
        (3 : ℝ) = ((3 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h27 (by norm_num)
    have h3div_le : (3 : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [div_le_iff₀ hn_pos]
      have hexp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add_one (ne_of_gt hn_pos)]
        congr 1; ring
      rw [hexp]
      exact h3_le_n13
    have hpow2 : (2 : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 6) := by
      have heq : (2 : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ) = (2 : ℝ) ^ n := by
        push_cast
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [heq, ← Real.rpow_natCast]
      calc
        (2 : ℝ) ^ (n : ℝ) ≤ ((n : ℝ) ^ (1 / 6 : ℝ)) ^ (n : ℝ) :=
          Real.rpow_le_rpow (by norm_num) h2_le_n16 (by positivity)
        _ = (n : ℝ) ^ ((n : ℝ) / 6) := by
          rw [← Real.rpow_mul (le_of_lt hn_pos)]
          congr 1; ring
    have hpow3 : ((3 : ℝ) / (n : ℝ)) ^ (n / 2) ≤ (n : ℝ) ^ (-(n : ℝ) / 3 + 1 / 3) := by
      rw [← Real.rpow_natCast]
      calc
        ((3 : ℝ) / (n : ℝ)) ^ ((n / 2 : ℕ) : ℝ)
          ≤ ((n : ℝ) ^ (-(2 / 3 : ℝ))) ^ ((n / 2 : ℕ) : ℝ) :=
            Real.rpow_le_rpow (by positivity) h3div_le (by positivity)
        _ = (n : ℝ) ^ (-(2 / 3 : ℝ) * ((n / 2 : ℕ) : ℝ)) :=
            (Real.rpow_mul (le_of_lt hn_pos) _ _).symm
        _ ≤ (n : ℝ) ^ (-(n : ℝ) / 3 + 1 / 3) := by
            refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
            have hfl : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
            linarith
    have hprod : (2 : ℝ) * (((2 ^ (n - 1) : ℕ) : ℝ) * ((3 : ℝ) / (n : ℝ)) ^ (n / 2)) ≤
        (n : ℝ) ^ (-(n : ℝ) / 16) := by
      calc
        (2 : ℝ) * (((2 ^ (n - 1) : ℕ) : ℝ) * ((3 : ℝ) / (n : ℝ)) ^ (n / 2))
          = ((2 : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ)) * ((3 : ℝ) / (n : ℝ)) ^ (n / 2) := by ring
        _ ≤ (n : ℝ) ^ ((n : ℝ) / 6) * (n : ℝ) ^ (-(n : ℝ) / 3 + 1 / 3) :=
            mul_le_mul hpow2 hpow3 (by positivity) (by positivity)
        _ = (n : ℝ) ^ ((n : ℝ) / 6 + (-(n : ℝ) / 3 + 1 / 3)) :=
            (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ (-(n : ℝ) / 16) := by
            refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
            have h64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
            linarith
    linarith
  calc
    hierProb (fun k s => Encodes f (sampleSeq hn k s))
      ≤ hierProb (fun k s => IsAbnormalFinal f k s.subIdx) +
          hierProb (fun k s => ∃ M ∈ bigMs, HitM M k s) :=
        le_trans hcover (hierProb_or_le _ _)
    _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 16) + (1 / 2 : ℝ) * (n : ℝ) ^ (-(n : ℝ) / 16) :=
        add_le_add hPartA hPartB
    _ = (n : ℝ) ^ (-(n : ℝ) / 16) := by ring

/-- **Complete Section 5 Theorem**: for EVERY `n ≥ 2`, there exists a probability distribution `P`
on `IncSeq (2 ^ (2 ^ (n ^ 3))) n` such that every coloring `f` succeeds with probability at most
`n ^ (-(1 / 24) * n)`. (Combines `largeUniverse_hierarchical_prob_le` for `n ≥ 64` with
`uniform_largeUniverse_small_n_prob_le` for `2 ≤ n < 64`.) -/
theorem exists_largeUniverse_distribution (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : PMF (IncSeq (2 ^ (2 ^ (n ^ 3))) n), ∀ f : Coloring (2 ^ (2 ^ (n ^ 3))) n,
      (P.toOuterMeasure {x | Encodes f x}).toReal ≤ (n : ℝ) ^ (-((1 / 24 : ℝ) * (n : ℝ))) := by
  by_cases hn64 : 64 ≤ n
  · have hle := uSub_le_tower hn
    let emb : IncSeq (uSub n) n → IncSeq (2 ^ (2 ^ (n ^ 3))) n :=
      fun x => x.trans (Fin.castLEOrderEmb hle)
    refine ⟨(hierarchicalPMF hn).map emb, ?_⟩
    intro f
    let fRestr : Coloring (uSub n) n := fun a => f (Fin.castLE hle a)
    have hset : emb ⁻¹' {x | Encodes f x} = {x | Encodes fRestr x} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, encodes_iff]
      rfl
    rw [PMF.toOuterMeasure_map_apply, hset]
    refine le_trans (largeUniverse_hierarchical_prob_le hn64 fRestr) ?_
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) ?_
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  · push Not at hn64
    obtain ⟨P, hP⟩ := uniform_largeUniverse_small_n_prob_le hn hn64
    refine ⟨P, fun f => ?_⟩
    have h := hP f
    have hexp : -(n : ℝ) / 24 = -((1 / 24 : ℝ) * (n : ℝ)) := by ring
    rwa [← hexp]

/-! ### Headline Lower Bounds (Sections 1, 3, 4, 5 & Remark 1) -/

/-- **Main Deterministic MMPHF Lower Bound (Kosolobov, `arXiv:2403.07760`, Sections 1–5)**:
for every constant `ε > 0`, there exist `c > 0` and `N₀` such that for all `n ≥ N₀` and all
`u ≥ (1 + ε) * n`, every deterministic `S`-bit MMPHF on `[0..u)` for size-`n` sequences satisfies
`c * n * min (iterLog3 (u / n)) (log₂ n) ≤ S`. -/
theorem deterministic_mmphf_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ {u n S : ℕ}, N₀ ≤ n → (1 + ε) * (n : ℝ) ≤ (u : ℝ) →
        DeterministicMMPHF u n S →
        c * (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) ≤ (S : ℝ) := by
  obtain ⟨c', N₀, hc'_pos, hRed⟩ :=
    reduction_to_large_universe (show (0 : ℝ) < 1 / 24 by norm_num)
      exists_largeUniverse_distribution hε
  refine ⟨c', N₀, hc'_pos, ?_⟩
  intro u n S hn hu M
  obtain ⟨P, hP⟩ := hRed hn hu
  let E : ℝ := c' * (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ))
  let C : ℝ := (2 : ℝ) ^ E
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by norm_num) E
  have hP' : ∀ f : Coloring u n, (P.toOuterMeasure {x | Encodes f x}).toReal ≤ 1 / C := by
    intro f
    have h := hP f
    rwa [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hlb := deterministic_space_ge_logb_of_encoding_prob_le P hC_pos hP' M
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlb

/-- **Main Randomized MMPHF Lower Bound (Kosolobov, `arXiv:2403.07760`, Remark 1 & Sections 4–5)**:
for every constant `ε > 0`, there exist `c > 0` and `N₀` such that for all `n ≥ N₀`, all
`u ≥ (1 + ε) * n`, any random-tape type `R : Type*`, any tape distribution `μ : PMF R`, and any
randomized MMPHF `M` with worst-case expected space at most `d ≥ 0`, we have
`c * n * min (iterLog3 (u / n)) (log₂ n) ≤ d`. -/
theorem randomized_mmphf_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ {u n : ℕ} {R : Type*} (μ : PMF R) (M : RandomizedMMPHF u n R) {d : ℝ},
        N₀ ≤ n → (1 + ε) * (n : ℝ) ≤ (u : ℝ) → 0 ≤ d →
        maxExpectedSpace M μ ≤ ENNReal.ofReal d →
        c * (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) ≤ d := by
  obtain ⟨c', N₀, hc'_pos, hRed⟩ :=
    reduction_to_large_universe (show (0 : ℝ) < 1 / 24 by norm_num)
      exists_largeUniverse_distribution hε
  let N₁ : ℕ := max (max N₀ 2) (Nat.ceil (4 / c') + 1)
  refine ⟨c' / 4, N₁, by positivity, ?_⟩
  intro u n R μ M d hn hu hd hSpace
  have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  obtain ⟨P, hP⟩ := hRed hn0 hu
  let E : ℝ := c' * (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ))
  let C : ℝ := (2 : ℝ) ^ E
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by norm_num) E
  have hP' : ∀ f : Coloring u n, (P.toOuterMeasure {x | Encodes f x}).toReal ≤ 1 / C := by
    intro f
    have h := hP f
    rwa [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hlb := randomized_space_lower_bound_of_encoding_prob_le P hC_pos hP' μ M hd hSpace
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlb
  have hmin_ge1 : (1 : ℝ) ≤ min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) := by
    refine le_min (one_le_iterLog3 _) ?_
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2n
  have hn_big : 4 / c' ≤ (n : ℝ) := by
    have hceil : Nat.ceil (4 / c') ≤ n := by
      have := le_trans (le_max_right _ _) hn
      omega
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hceil)
  have hE_ge4 : 4 ≤ E := by
    have hc'n : 4 ≤ c' * (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hn_big (le_of_lt hc'_pos)
      field_simp [ne_of_gt hc'_pos] at h
      linarith
    have hprod : c' * (n : ℝ) * 1 ≤ E :=
      mul_le_mul_of_nonneg_left hmin_ge1 (by positivity)
    linarith
  have hquarter : (c' / 4) * (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) =
      E / 4 := by
    simp only [E]
    ring
  rw [hquarter]
  linarith

end Papers.arxiv_2403_07760
