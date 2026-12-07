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

public import Papers.arxiv_2403_07760.HierarchicalProcess

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Part 1): Dense/Sparse Partition, Abnormal Levels, and Remark 2

This module formalizes the combinatorial partition of Section 5.2 (lines 211–269) of Dmitry
Kosolobov's *Simplified Tight Bounds for Monotone Minimal Perfect Hashing* (`arXiv:2403.07760`):

* `colorCount`, `IsDense`, `IsDenseBlock`, `IsAlmostSparse` (lines 213, 230).
* `sparseUnion` ($S_\ell$) and `denseRem` ($D_{\ell_{\mathrm{start}} + \delta - 1}$) with exact
  sparsity (`sparseUnion_colorCount_le`) and space-fraction lower bound
  (`denseRem_card_gt_of_not_almostSparse`).
* `qRatio` ($q_{\lambda_j}$), `IsAbnormalLevel`, and the abnormal-level count bound
  `card_abnormalLevels_lt` ($< n^{n/2}$ abnormal choices out of $n^n - 1$, line 233).
* `Dbar` ($\bar{D}_j$) and `Sbar` ($\bar{S}_j$) with almost-sparsity (`Sbar_isAlmostSparse`) and
  right-neighbor inheritance (`nextBlock_subset_denseRem_of_mem_Dbar`, line 236).
* `IsAbnormalAtStage`, `IsAbnormalFinal`, **Remark 2 (`\label{rem:normal}`,
  `dense_of_normal_of_mem_Dbar`)**, and the per-level abnormal subblock fraction bound
  (`card_abnormalSubblocks_le`, line 269).
-/

public section

namespace Papers.arxiv_2403_07760

/-! ### Dense, Sparse, and Almost-Sparse Sets -/

/-- Number of elements of a finset `A ⊆ Fin (uSub n)` receiving color `i`. -/
def colorCount {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n) (A : Finset (Fin (uSub n))) : ℕ :=
  (A.filter fun x => f x = i).card

/-- Filter-cardinality characterization of `colorCount`. -/
theorem colorCount_eq_card_filter {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (A : Finset (Fin (uSub n))) :
    colorCount f i A = (A.filter fun x => f x = i).card := by
  unfold colorCount
  rfl

/-- Color counts across all `n` colors partition any finset `A`. -/
theorem sum_colorCount {n : ℕ} (f : Coloring (uSub n) n) (A : Finset (Fin (uSub n))) :
    ∑ c : Fin n, colorCount f c A = A.card := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := A) (t := (Finset.univ : Finset (Fin n))) (f := f)
    (fun _ _ => Finset.mem_univ _)
  simpa [colorCount] using h.symm

/-- A subset `A` is *dense* for color `i` if it is nonempty and at least a `2 / n` fraction of its
elements have color `i` (Section 5.2, line 213). -/
def IsDense {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n) (A : Finset (Fin (uSub n))) : Prop :=
  A.Nonempty ∧ 2 * A.card ≤ n * colorCount f i A

/-- Semantic characterization of `IsDense`. -/
theorem isDense_iff {n : ℕ} {f : Coloring (uSub n) n} {i : Fin n} {A : Finset (Fin (uSub n))} :
    IsDense f i A ↔ A.Nonempty ∧ 2 * A.card ≤ n * colorCount f i A :=
  Iff.rfl

/-- Decidability of `IsDense`. -/
instance instDecidableIsDense {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (A : Finset (Fin (uSub n))) : Decidable (IsDense f i A) :=
  decidable_of_iff (A.Nonempty ∧ 2 * A.card ≤ n * colorCount f i A) isDense_iff.symm

/-- A block `(ℓ, a)` is *dense* for color `i` if `blockElems n ℓ a` is dense for color `i`. -/
def IsDenseBlock {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n) (ℓ a : ℕ) : Prop :=
  IsDense f i (blockElems n ℓ a)

/-- Semantic characterization of `IsDenseBlock`. -/
theorem isDenseBlock_iff {n : ℕ} {f : Coloring (uSub n) n} {i : Fin n} {ℓ a : ℕ} :
    IsDenseBlock f i ℓ a ↔ IsDense f i (blockElems n ℓ a) :=
  Iff.rfl

/-- Decidability of `IsDenseBlock`. -/
instance instDecidableIsDenseBlock {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n) (ℓ a : ℕ) :
    Decidable (IsDenseBlock f i ℓ a) :=
  decidable_of_iff (IsDense f i (blockElems n ℓ a)) isDenseBlock_iff.symm

/-- A subset `A` is *almost sparse* for color `i` if at most a `2 / n + 2 ^ (-n / 8)` fraction
of its elements have color `i` (Section 5.2, line 230). -/
def IsAlmostSparse {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (A : Finset (Fin (uSub n))) : Prop :=
  (colorCount f i A : ℝ) ≤ ((2 : ℝ) / (n : ℝ) + (2 : ℝ) ^ (-(n : ℝ) / 8)) * (A.card : ℝ)

/-- Semantic characterization of `IsAlmostSparse`. -/
theorem isAlmostSparse_iff {n : ℕ} {f : Coloring (uSub n) n} {i : Fin n}
    {A : Finset (Fin (uSub n))} :
    IsAlmostSparse f i A ↔
      (colorCount f i A : ℝ) ≤ ((2 : ℝ) / (n : ℝ) + (2 : ℝ) ^ (-(n : ℝ) / 8)) * (A.card : ℝ) :=
  Iff.rfl

/-- Every sparse block has strictly less than `2 / n` fraction of color `i`. -/
theorem colorCount_lt_of_not_isDenseBlock {n ℓ a : ℕ} (hn : 2 ≤ n) (hℓ : ℓ ≤ hierLevels n)
    (ha : a < numBlocks n ℓ) (f : Coloring (uSub n) n) (i : Fin n)
    (hsp : ¬ IsDenseBlock f i ℓ a) :
    n * colorCount f i (blockElems n ℓ a) < 2 * (blockElems n ℓ a).card := by
  have hne : (blockElems n ℓ a).Nonempty := by
    rw [← Finset.card_pos, card_blockElems hn hℓ ha]
    exact blockLen_pos hn ℓ
  rw [isDenseBlock_iff, isDense_iff] at hsp
  have hnot : ¬ (2 * (blockElems n ℓ a).card ≤ n * colorCount f i (blockElems n ℓ a)) :=
    fun h => hsp ⟨hne, h⟩
  omega

/-! ### Sparse Unions $S_\ell$, Remaining Dense Sets $D_\ell$, and Ratios $q_{\lambda_j}$ -/

/-- The sparse-union set $S_\ell$ inside a stage block `(ℓStart, aStart)` up to level `ℓ`:
all elements of `blockElems n ℓStart aStart` belonging to some sparse block at some level
`ℓ' ∈ [ℓStart .. ℓ]` (Section 5.2, line 228). -/
def sparseUnion {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n) (ℓStart aStart ℓ : ℕ) :
    Finset (Fin (uSub n)) :=
  (blockElems n ℓStart aStart).filter fun x =>
    ∃ ℓ' ∈ Finset.Icc ℓStart ℓ, ¬ IsDenseBlock f i ℓ' (x.val / blockLen n ℓ')

/-- The remaining dense set $D_{\ell_{\mathrm{start}} + \delta - 1}$: `δ = 0` gives the full
block $B$ ($D_{\ell_{\mathrm{start}} - 1} = B$, line 232), and `δ = d + 1` gives
$B \setminus S_{\ell_{\mathrm{start}} + d}$. -/
def denseRem {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n) (ℓStart aStart : ℕ) :
    ℕ → Finset (Fin (uSub n))
  | 0 => blockElems n ℓStart aStart
  | d + 1 => blockElems n ℓStart aStart \ sparseUnion f i ℓStart aStart (ℓStart + d)

/-- `denseRem` at `0` equals the full block $B$. -/
@[simp]
theorem denseRem_zero {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n) (ℓStart aStart : ℕ) :
    denseRem f i ℓStart aStart 0 = blockElems n ℓStart aStart := by
  unfold denseRem
  rfl

/-- `denseRem` at `d + 1` equals `B \ S_{ℓStart + d}`. -/
theorem denseRem_succ {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n) (ℓStart aStart d : ℕ) :
    denseRem f i ℓStart aStart (d + 1) =
      blockElems n ℓStart aStart \ sparseUnion f i ℓStart aStart (ℓStart + d) := by
  unfold denseRem
  rfl

/-- `denseRem` is always a subset of the parent block $B$. -/
theorem denseRem_subset_block {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart δ : ℕ) :
    denseRem f i ℓStart aStart δ ⊆ blockElems n ℓStart aStart := by
  cases δ with
  | zero => rw [denseRem_zero]
  | succ d => rw [denseRem_succ]; exact Finset.sdiff_subset

/-- Monotonicity (nestedness): `denseRem` shrinks as `δ` increases ($D_{\ell + 1} \subseteq D_\ell$,
line 232). -/
theorem denseRem_antitone {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n) (ℓStart aStart : ℕ)
    {δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) :
    denseRem f i ℓStart aStart δ₂ ⊆ denseRem f i ℓStart aStart δ₁ := by
  cases δ₁ with
  | zero => rw [denseRem_zero]; exact denseRem_subset_block f i ℓStart aStart δ₂
  | succ d₁ =>
    cases δ₂ with
    | zero => omega
    | succ d₂ =>
      intro x hx
      rw [denseRem_succ] at hx ⊢
      simp only [Finset.mem_sdiff, sparseUnion, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rintro ⟨_, ℓ', ⟨hlo, hhi⟩, hsp⟩
      exact hx.2 ⟨hx.1, ℓ', ⟨hlo, by omega⟩, hsp⟩

/-- Sparsity of $S_\ell$: `n * colorCount f i (sparseUnion f i ℓStart aStart ℓ) ≤
2 * (sparseUnion f i ℓStart aStart ℓ).card` (line 228). -/
theorem sparseUnion_colorCount_le {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n) (i : Fin n)
    {ℓStart aStart ℓ : ℕ} (hℓ : ℓ ≤ hierLevels n) (ha : aStart < numBlocks n ℓStart) :
    n * colorCount f i (sparseUnion f i ℓStart aStart ℓ) ≤
      2 * (sparseUnion f i ℓStart aStart ℓ).card := by
  by_cases hord : ℓ < ℓStart
  · have hemp : sparseUnion f i ℓStart aStart ℓ = ∅ := by
      ext x
      simp only [sparseUnion, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨_, ℓ', ⟨h1, h2⟩, _⟩
      omega
    simp [hemp, colorCount]
  · push Not at hord
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hord
    induction d with
    | zero =>
      rw [add_zero]
      by_cases hdense : IsDenseBlock f i ℓStart aStart
      · have hemp : sparseUnion f i ℓStart aStart ℓStart = ∅ := by
          ext x
          simp only [sparseUnion, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
            iff_false]
          rintro ⟨hx, ℓ', ⟨h1, h2⟩, hsp⟩
          have hℓeq : ℓ' = ℓStart := by omega
          subst hℓeq
          rw [mem_blockElems_iff] at hx
          rw [hx] at hsp
          exact hsp hdense
        simp [hemp, colorCount]
      · have hfull : sparseUnion f i ℓStart aStart ℓStart = blockElems n ℓStart aStart := by
          ext x
          simp only [sparseUnion, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · exact fun h => h.1
          · intro hx
            refine ⟨hx, ℓStart, ⟨le_rfl, le_rfl⟩, ?_⟩
            rw [mem_blockElems_iff] at hx
            rw [hx]
            exact hdense
        rw [hfull]
        exact le_of_lt (colorCount_lt_of_not_isDenseBlock hn hℓ ha f i hdense)
    | succ d ih =>
      have hℓd : ℓStart + d ≤ hierLevels n := by omega
      have hih := ih hℓd
      let lvl := ℓStart + (d + 1)
      let prev := sparseUnion f i ℓStart aStart (ℓStart + d)
      let curr := sparseUnion f i ℓStart aStart lvl
      let diff := curr \ prev
      have hsub : prev ⊆ curr := by
        intro x hx
        simp only [prev, curr, lvl, sparseUnion, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
        rcases hx with ⟨hxB, ℓ', ⟨h1, h2⟩, hsp⟩
        exact ⟨hxB, ℓ', ⟨h1, by omega⟩, hsp⟩
      have hdisj : Disjoint prev diff := disjoint_sdiff_self_right
      have hunion : prev ∪ diff = curr := Finset.union_sdiff_of_subset hsub
      let badBlocks : Finset ℕ := diff.image fun x => x.val / blockLen n lvl
      have hdiff_eq : diff = badBlocks.biUnion (fun b => blockElems n lvl b) := by
        ext x
        simp only [Finset.mem_biUnion, badBlocks, Finset.mem_image, mem_blockElems_iff]
        constructor
        · intro hx
          exact ⟨x.val / blockLen n lvl, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨b, ⟨y, hy, rfl⟩, hxb⟩
          have hy_curr : y ∈ curr := (Finset.mem_sdiff.mp hy).1
          have hy_not_prev : y ∉ prev := (Finset.mem_sdiff.mp hy).2
          have hyB : y ∈ blockElems n ℓStart aStart := (Finset.mem_filter.mp hy_curr).1
          have hsame_anc : ∀ ℓ' ≤ lvl, x.val / blockLen n ℓ' = y.val / blockLen n ℓ' := by
            intro ℓ' hℓ'
            rw [blockLen_eq_mul hℓ' hℓ, mul_comm, ← Nat.div_div_eq_div_mul,
              ← Nat.div_div_eq_div_mul, hxb]
          have hxB : x ∈ blockElems n ℓStart aStart := by
            rw [mem_blockElems_iff, hsame_anc ℓStart (by omega)]
            exact mem_blockElems_iff.mp hyB
          have hy_sp_lvl : ¬ IsDenseBlock f i lvl (y.val / blockLen n lvl) := by
            obtain ⟨_, ℓ', hIcc, hsp⟩ := Finset.mem_filter.mp hy_curr
            simp only [Finset.mem_Icc] at hIcc
            by_cases heq : ℓ' = lvl
            · rwa [← heq]
            · exfalso
              exact hy_not_prev (Finset.mem_filter.mpr ⟨hyB, ℓ',
                Finset.mem_Icc.mpr ⟨hIcc.1, by omega⟩, hsp⟩)
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_filter.mpr ⟨hxB, lvl, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
            by rwa [hxb]⟩, ?_⟩
          intro hx_prev
          obtain ⟨_, ℓ', hIcc, hsp⟩ := Finset.mem_filter.mp hx_prev
          simp only [Finset.mem_Icc] at hIcc
          have hanc := hsame_anc ℓ' (by omega)
          rw [hanc] at hsp
          exact hy_not_prev (Finset.mem_filter.mpr ⟨hyB, ℓ', Finset.mem_Icc.mpr hIcc, hsp⟩)
      have hpw : Set.PairwiseDisjoint (badBlocks : Set ℕ) (fun b => blockElems n lvl b) :=
        fun _ _ _ _ hne => disjoint_blockElems hne
      have hdiff_bound : n * colorCount f i diff ≤ 2 * diff.card := by
        rw [hdiff_eq, Finset.card_biUnion hpw]
        have hcc : colorCount f i (badBlocks.biUnion fun b => blockElems n lvl b) =
            ∑ b ∈ badBlocks, colorCount f i (blockElems n lvl b) := by
          unfold colorCount
          rw [Finset.filter_biUnion, Finset.card_biUnion]
          intro _ _ _ _ hne
          exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (disjoint_blockElems hne)
        rw [hcc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun b hb => ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        have hy_curr := (Finset.mem_sdiff.mp hy).1
        have hy_not_prev := (Finset.mem_sdiff.mp hy).2
        have hyB : y ∈ blockElems n ℓStart aStart := (Finset.mem_filter.mp hy_curr).1
        have hb_lt : y.val / blockLen n lvl < numBlocks n lvl := by
          have hbl := blockLen_pos hn lvl
          have hprod : numBlocks n lvl * blockLen n lvl = uSub n :=
            numBlocks_mul_blockLen hℓ
          rw [Nat.div_lt_iff_lt_mul hbl, hprod]
          exact y.isLt
        have hsp : ¬ IsDenseBlock f i lvl (y.val / blockLen n lvl) := by
          obtain ⟨_, ℓ', hIcc, hsp'⟩ := Finset.mem_filter.mp hy_curr
          simp only [Finset.mem_Icc] at hIcc
          by_cases heq : ℓ' = lvl
          · rwa [← heq]
          · exfalso
            exact hy_not_prev (Finset.mem_filter.mpr ⟨hyB, ℓ',
              Finset.mem_Icc.mpr ⟨hIcc.1, by omega⟩, hsp'⟩)
        exact le_of_lt (colorCount_lt_of_not_isDenseBlock hn hℓ hb_lt f i hsp)
      have hcard_union : curr.card = prev.card + diff.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hcc_union : colorCount f i curr = colorCount f i prev + colorCount f i diff := by
        unfold colorCount
        rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint]
        exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
      change n * colorCount f i curr ≤ 2 * curr.card
      have hih' : n * colorCount f i prev ≤ 2 * prev.card := hih (Nat.le_add_right _ _)
      rw [hcard_union, hcc_union, Nat.mul_add]
      omega

/-- Key lower bound on $|D_{\ell'_i - 1}| / |B|$ (line 233): if $B$ is NOT almost sparse for
color $i$, then $|D_{\ell'_i - 1}| > 2^{-n / 8} |B|$. -/
theorem denseRem_card_gt_of_not_almostSparse {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n)
    (i : Fin n) {ℓStart aStart hLen : ℕ} (hh : 0 < hLen) (hℓ : ℓStart + hLen ≤ hierLevels n)
    (ha : aStart < numBlocks n ℓStart)
    (hNotAS : ¬ IsAlmostSparse f i (blockElems n ℓStart aStart)) :
    (2 : ℝ) ^ (-(n : ℝ) / 8) * ((blockElems n ℓStart aStart).card : ℝ) <
      ((denseRem f i ℓStart aStart hLen).card : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hh)
  let B := blockElems n ℓStart aStart
  let S := sparseUnion f i ℓStart aStart (ℓStart + d)
  let D := denseRem f i ℓStart aStart (d + 1)
  have hSsub : S ⊆ B := Finset.filter_subset _ _
  have hD_eq : D = B \ S := denseRem_succ f i ℓStart aStart d
  have hcc_le : colorCount f i B ≤ colorCount f i S + D.card := by
    have hunion : S ∪ D = B := by rw [hD_eq]; exact Finset.union_sdiff_of_subset hSsub
    have hdisj : Disjoint S D := by rw [hD_eq]; exact disjoint_sdiff_self_right
    have hcc_add : colorCount f i B = colorCount f i S + colorCount f i D := by
      unfold colorCount
      rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint]
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
    have hD_le : colorCount f i D ≤ D.card := Finset.card_filter_le _ _
    omega
  have hS_sparse : (colorCount f i S : ℝ) ≤ ((2 : ℝ) / (n : ℝ)) * (B.card : ℝ) := by
    have hnat := sparseUnion_colorCount_le hn f i (by omega : ℓStart + d ≤ hierLevels n) ha
    have hR : (n : ℝ) * (colorCount f i S : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hnat
    have hSB : (S.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hSsub)
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
    nlinarith
  have hNotAS' : ((2 : ℝ) / (n : ℝ) + (2 : ℝ) ^ (-(n : ℝ) / 8)) * (B.card : ℝ) <
      (colorCount f i B : ℝ) := by
    unfold IsAlmostSparse at hNotAS
    push Not at hNotAS
    exact hNotAS
  have hcc_le_R : (colorCount f i B : ℝ) ≤ (colorCount f i S : ℝ) + (D.card : ℝ) := by
    exact_mod_cast hcc_le
  linarith

/-- For a stage block `(ℓStart, aStart)` with step `step`, the space ratio
$q_{\lambda_j} = |D_{\lambda_{j+1} - 1}| / |D_{\lambda_j - 1}|$ for `j ∈ Fin m` (line 232). -/
noncomputable def qRatio {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart step j : ℕ) : ℝ :=
  ((denseRem f i ℓStart aStart ((j + 1) * step)).card : ℝ) /
    ((denseRem f i ℓStart aStart (j * step)).card : ℝ)

/-- Every `qRatio` lies in `[0, 1]`. -/
theorem qRatio_le_one {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart step j : ℕ) :
    qRatio f i ℓStart aStart step j ≤ 1 := by
  unfold qRatio
  have hsub := denseRem_antitone f i ℓStart aStart (Nat.mul_le_mul_right step (Nat.le_succ j))
  have hle : ((denseRem f i ℓStart aStart ((j + 1) * step)).card : ℝ) ≤
      ((denseRem f i ℓStart aStart (j * step)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  by_cases h0 : (denseRem f i ℓStart aStart (j * step)).card = 0
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))).mpr hle

/-- Every `qRatio` is nonnegative. -/
theorem qRatio_nonneg {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart step j : ℕ) :
    0 ≤ qRatio f i ℓStart aStart step j := by
  unfold qRatio
  positivity

/-- Telescoping product of `qRatio` over `j ∈ Fin m` equals `|D_{m * step - 1}| / |B|` whenever
`D_{m * step - 1}` is nonempty (line 233). -/
theorem prod_qRatio_eq {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart step m : ℕ)
    (hne : 0 < (denseRem f i ℓStart aStart (m * step)).card) :
    ∏ j ∈ Finset.range m, qRatio f i ℓStart aStart step j =
      ((denseRem f i ℓStart aStart (m * step)).card : ℝ) /
        ((blockElems n ℓStart aStart).card : ℝ) := by
  induction m with
  | zero =>
    have hpos : (0 : ℝ) < ((blockElems n ℓStart aStart).card : ℝ) := by
      simpa [denseRem_zero] using hne
    simp [div_self (ne_of_gt hpos)]
  | succ k ih =>
    have hkne : 0 < (denseRem f i ℓStart aStart (k * step)).card := by
      have hsub := denseRem_antitone f i ℓStart aStart (Nat.mul_le_mul_right step (Nat.le_succ k))
      exact lt_of_lt_of_le hne (Finset.card_le_card hsub)
    rw [Finset.prod_range_succ, ih hkne]
    unfold qRatio
    have hpos : ((denseRem f i ℓStart aStart (k * step)).card : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr hkne)
    field_simp [hpos]

/-- A level choice `k ∈ [1 .. m)` (encoded as `j : Fin (hierBranch n - 1)` representing `j.val + 1`)
is *abnormal* for `(ℓStart, aStart, step)` if `qRatio < 1 - n ^ (-n / 4)` (line 233). -/
def IsAbnormalLevel {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart step : ℕ) (j : Fin (hierBranch n - 1)) : Prop :=
  qRatio f i ℓStart aStart step (j.val + 1) < 1 - (n : ℝ) ^ (-(n : ℝ) / 4)

/-- Key bound of Section 5.2 (line 233): when block `B` is not almost sparse, strictly fewer than
$n^{n/2}$ of the $n^n - 1$ level choices `j : Fin (m - 1)` are abnormal. -/
theorem card_abnormalLevels_lt {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n) (i : Fin n)
    {ℓStart aStart step : ℕ} (hstep : 0 < step)
    (hℓ : ℓStart + hierBranch n * step ≤ hierLevels n)
    (ha : aStart < numBlocks n ℓStart)
    (hNotAS : ¬ IsAlmostSparse f i (blockElems n ℓStart aStart))
    [DecidablePred (IsAbnormalLevel f i ℓStart aStart step)] :
    ((Finset.univ.filter (IsAbnormalLevel f i ℓStart aStart step)).card : ℝ) <
      (n : ℝ) ^ ((n : ℝ) / 2) := by
  let bad := Finset.univ.filter (IsAbnormalLevel f i ℓStart aStart step)
  have hBpos : (0 : ℝ) < ((blockElems n ℓStart aStart).card : ℝ) := by
    rw [card_blockElems hn (by omega) ha]
    exact Nat.cast_pos.mpr (blockLen_pos hn ℓStart)
  have hDgt := denseRem_card_gt_of_not_almostSparse hn f i
    (Nat.mul_pos (hierBranch_pos hn) hstep) hℓ ha hNotAS
  have hDpos : 0 < (denseRem f i ℓStart aStart (hierBranch n * step)).card := by
    have : (0 : ℝ) < ((denseRem f i ℓStart aStart (hierBranch n * step)).card : ℝ) :=
      lt_trans (by positivity) hDgt
    exact_mod_cast this
  have hprod_gt : (2 : ℝ) ^ (-(n : ℝ) / 8) <
      ∏ j ∈ Finset.range (hierBranch n), qRatio f i ℓStart aStart step j := by
    rw [prod_qRatio_eq f i ℓStart aStart step (hierBranch n) hDpos, lt_div_iff₀ hBpos]
    exact hDgt
  let badIdx : Finset ℕ := bad.image fun j => j.val + 1
  have hbadIdx_sub : badIdx ⊆ Finset.range (hierBranch n) := by
    intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_range]
    have := j.isLt
    have := four_le_hierBranch hn
    omega
  have hbadIdx_card : badIdx.card = bad.card := by
    apply Finset.card_image_of_injective
    intro a b h
    dsimp only at h
    exact Fin.ext (by omega)
  have hprod_le : ∏ j ∈ Finset.range (hierBranch n), qRatio f i ℓStart aStart step j ≤
      (1 - (n : ℝ) ^ (-(n : ℝ) / 4)) ^ bad.card := by
    have hsplit :
        ∏ j ∈ Finset.range (hierBranch n), qRatio f i ℓStart aStart step j =
          (∏ j ∈ badIdx, qRatio f i ℓStart aStart step j) *
            (∏ j ∈ Finset.range (hierBranch n) \ badIdx, qRatio f i ℓStart aStart step j) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hbadIdx_sub]
    rw [hsplit]
    have hrest_le :
        ∏ j ∈ Finset.range (hierBranch n) \ badIdx, qRatio f i ℓStart aStart step j ≤ 1 := by
      calc
        ∏ j ∈ Finset.range (hierBranch n) \ badIdx, qRatio f i ℓStart aStart step j
          ≤ ∏ _j ∈ Finset.range (hierBranch n) \ badIdx, (1 : ℝ) := by
            gcongr with r _
            · exact fun j _ => qRatio_nonneg f i ℓStart aStart step j
            · exact qRatio_le_one f i ℓStart aStart step r
        _ = 1 := by simp
    have hbad_le : ∏ j ∈ badIdx, qRatio f i ℓStart aStart step j ≤
        (1 - (n : ℝ) ^ (-(n : ℝ) / 4)) ^ bad.card := by
      calc
        ∏ j ∈ badIdx, qRatio f i ℓStart aStart step j
          ≤ ∏ _j ∈ badIdx, (1 - (n : ℝ) ^ (-(n : ℝ) / 4)) := by
            gcongr with r hr
            · exact fun j _ => qRatio_nonneg f i ℓStart aStart step j
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
              exact le_of_lt (Finset.mem_filter.mp hj).2
        _ = (1 - (n : ℝ) ^ (-(n : ℝ) / 4)) ^ badIdx.card := by simp
        _ = (1 - (n : ℝ) ^ (-(n : ℝ) / 4)) ^ bad.card := by rw [hbadIdx_card]
    have hbad_nn : 0 ≤ ∏ j ∈ badIdx, qRatio f i ℓStart aStart step j :=
      Finset.prod_nonneg fun j _ => qRatio_nonneg f i ℓStart aStart step j
    calc
      (∏ j ∈ badIdx, qRatio f i ℓStart aStart step j) *
          (∏ j ∈ Finset.range (hierBranch n) \ badIdx, qRatio f i ℓStart aStart step j)
        ≤ (∏ j ∈ badIdx, qRatio f i ℓStart aStart step j) * 1 :=
          mul_le_mul_of_nonneg_left hrest_le hbad_nn
      _ = ∏ j ∈ badIdx, qRatio f i ℓStart aStart step j := mul_one _
      _ ≤ (1 - (n : ℝ) ^ (-(n : ℝ) / 4)) ^ bad.card := hbad_le
  by_contra hge
  push Not at hge
  have hp1 : (n : ℝ) ^ (-(n : ℝ) / 4) ≤ 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [show (0 : ℝ) ≤ n by positivity])
  have hprod_exp : (1 - (n : ℝ) ^ (-(n : ℝ) / 4)) ^ bad.card ≤
      Real.exp (-((n : ℝ) ^ ((n : ℝ) / 4))) := by
    refine Real.one_sub_pow_le_exp hp1 ?_
    have hmul : (n : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-(n : ℝ) / 4) = (n : ℝ) ^ ((n : ℝ) / 4) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
      congr 1
      ring
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hge (by positivity)
  have hexp_le : Real.exp (-((n : ℝ) ^ ((n : ℝ) / 4))) ≤ (2 : ℝ) ^ (-(n : ℝ) / 8) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hpow_ge : (n : ℝ) / 8 ≤ (n : ℝ) ^ ((n : ℝ) / 4) := by
      by_cases hn4 : 4 ≤ n
      · have h1 : (1 : ℝ) ≤ (n : ℝ) / 4 := by
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          linarith
        have hge_n : (n : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 4) := by
          calc
            (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (n : ℝ) ^ ((n : ℝ) / 4) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) h1
        linarith
      · have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
        have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 4) :=
          Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
        linarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hn8_nn : (0 : ℝ) ≤ (n : ℝ) / 8 := by positivity
    have hprod_le2 : Real.log 2 * ((n : ℝ) / 8) ≤ (n : ℝ) / 8 := by nlinarith
    nlinarith
  linarith

/-! ### Inherently Dense $\bar{D}_j$ and Almost-Sparse $\bar{S}_j$ (Section 5.2, line 236) -/

/-- `denseRem` is block-aligned at level `ℓStart + δ - 1`. -/
theorem denseRem_blockAligned {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    {ℓStart aStart δ : ℕ} (hδ : 0 < δ) (hℓ : ℓStart + δ ≤ hierLevels n)
    {x y : Fin (uSub n)}
    (hsame : x.val / blockLen n (ℓStart + δ - 1) = y.val / blockLen n (ℓStart + δ - 1)) :
    x ∈ denseRem f i ℓStart aStart δ ↔ y ∈ denseRem f i ℓStart aStart δ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hδ)
  have hanc : ∀ ℓ' ≤ ℓStart + d, x.val / blockLen n ℓ' = y.val / blockLen n ℓ' := by
    intro ℓ' hℓ'
    have h1 : ℓStart + (d + 1) - 1 = ℓStart + d := by omega
    rw [h1] at hsame
    rw [blockLen_eq_mul hℓ' (by omega : ℓStart + d ≤ hierLevels n), mul_comm,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsame]
  rw [denseRem_succ]
  simp only [Finset.mem_sdiff, sparseUnion, Finset.mem_filter, Finset.mem_Icc, mem_blockElems_iff]
  have hB : x.val / blockLen n ℓStart = y.val / blockLen n ℓStart := hanc ℓStart (by omega)
  constructor <;> rintro ⟨hxB, hnot⟩
  · refine ⟨hB ▸ hxB, ?_⟩
    rintro ⟨_, ℓ', ⟨hlo, hhi⟩, hsp⟩
    exact hnot ⟨hxB, ℓ', ⟨hlo, hhi⟩, by rwa [hanc ℓ' hhi]⟩
  · refine ⟨hB.symm ▸ hxB, ?_⟩
    rintro ⟨_, ℓ', ⟨hlo, hhi⟩, hsp⟩
    exact hnot ⟨hxB, ℓ', ⟨hlo, hhi⟩, by rwa [← hanc ℓ' hhi]⟩

/-- The filtered interior of $D_{\lambda_j - 1}$ obtained by deleting the rightmost
level-$\lambda_j$ subblock of every maximal contiguous interval of $D_{\lambda_j - 1}$
(line 236). -/
noncomputable def denseRemTrim {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart δ : ℕ) : Finset (Fin (uSub n)) := by
  classical
  let Dprev := denseRem f i ℓStart aStart δ
  let lvl := ℓStart + δ
  exact Dprev.filter fun x =>
    (x.val / blockLen n lvl) % hierBranch n + 1 < hierBranch n ∨
      ((x.val / blockLen n (lvl - 1)) % (hierBranch n) ^ (δ - 1) + 1 <
          (hierBranch n) ^ (δ - 1) ∧
        ∃ y ∈ Dprev, y.val / blockLen n (lvl - 1) = x.val / blockLen n (lvl - 1) + 1)

/-- Membership characterization of `denseRemTrim`. -/
theorem mem_denseRemTrim_iff {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart δ : ℕ) {x : Fin (uSub n)} :
    x ∈ denseRemTrim f i ℓStart aStart δ ↔
      x ∈ denseRem f i ℓStart aStart δ ∧
        ((x.val / blockLen n (ℓStart + δ)) % hierBranch n + 1 < hierBranch n ∨
          ((x.val / blockLen n (ℓStart + δ - 1)) % (hierBranch n) ^ (δ - 1) + 1 <
              (hierBranch n) ^ (δ - 1) ∧
            ∃ y ∈ denseRem f i ℓStart aStart δ,
              y.val / blockLen n (ℓStart + δ - 1) =
                x.val / blockLen n (ℓStart + δ - 1) + 1)) := by
  classical
  unfold denseRemTrim
  simp only [Finset.mem_filter]

/-- `denseRemTrim` is a subset of `denseRem`. -/
theorem denseRemTrim_subset {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart δ : ℕ) :
    denseRemTrim f i ℓStart aStart δ ⊆ denseRem f i ℓStart aStart δ :=
  fun _ hx => ((mem_denseRemTrim_iff f i ℓStart aStart δ).mp hx).1

/-- The inherently dense set $\bar{D}_j \subseteq B$ for stage block `(ℓStart, aStart)`,
step `step`, and level choice `j : Fin (hierBranch n - 1)` (Section 5.2, lines 230 & 236). -/
noncomputable def Dbar {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart step : ℕ) (j : Fin (hierBranch n - 1)) : Finset (Fin (uSub n)) := by
  classical
  exact
    if IsAlmostSparse f i (blockElems n ℓStart aStart) then ∅
    else if IsAbnormalLevel f i ℓStart aStart step j then blockElems n ℓStart aStart
    else if denseRem f i ℓStart aStart ((j.val + 1) * step) = blockElems n ℓStart aStart then
      blockElems n ℓStart aStart
    else
      denseRemTrim f i ℓStart aStart ((j.val + 1) * step)

/-- Equation lemmas for `Dbar` in each of its four branches. -/
theorem Dbar_of_isAlmostSparse {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart step : ℕ) (j : Fin (hierBranch n - 1))
    (h : IsAlmostSparse f i (blockElems n ℓStart aStart)) :
    Dbar f i ℓStart aStart step j = ∅ := by
  classical
  unfold Dbar
  simp [h]

/-- `Dbar` equals `B` on abnormal level choices (when `B` is not almost sparse). -/
theorem Dbar_of_isAbnormalLevel {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart step : ℕ) (j : Fin (hierBranch n - 1))
    (hNotAS : ¬ IsAlmostSparse f i (blockElems n ℓStart aStart))
    (hAbn : IsAbnormalLevel f i ℓStart aStart step j) :
    Dbar f i ℓStart aStart step j = blockElems n ℓStart aStart := by
  classical
  unfold Dbar
  simp [hNotAS, hAbn]

/-- `Dbar` equals `B` when `D_{λ_j - 1} = B`. -/
theorem Dbar_of_denseRem_eq {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart step : ℕ) (j : Fin (hierBranch n - 1))
    (hNotAS : ¬ IsAlmostSparse f i (blockElems n ℓStart aStart))
    (hNorm : ¬ IsAbnormalLevel f i ℓStart aStart step j)
    (hEq : denseRem f i ℓStart aStart ((j.val + 1) * step) = blockElems n ℓStart aStart) :
    Dbar f i ℓStart aStart step j = blockElems n ℓStart aStart := by
  classical
  unfold Dbar
  simp [hNotAS, hNorm, hEq]

/-- `Dbar` equals `denseRemTrim` in the generic normal case `D_{λ_j - 1} ≠ B`. -/
theorem Dbar_of_normal_ne {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart step : ℕ) (j : Fin (hierBranch n - 1))
    (hNotAS : ¬ IsAlmostSparse f i (blockElems n ℓStart aStart))
    (hNorm : ¬ IsAbnormalLevel f i ℓStart aStart step j)
    (hNe : denseRem f i ℓStart aStart ((j.val + 1) * step) ≠ blockElems n ℓStart aStart) :
    Dbar f i ℓStart aStart step j = denseRemTrim f i ℓStart aStart ((j.val + 1) * step) := by
  classical
  unfold Dbar
  simp [hNotAS, hNorm, hNe]

/-- The almost-sparse complement $\bar{S}_j = B \setminus \bar{D}_j$ (Section 5.2, line 236). -/
noncomputable def Sbar {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart step : ℕ) (j : Fin (hierBranch n - 1)) : Finset (Fin (uSub n)) :=
  blockElems n ℓStart aStart \ Dbar f i ℓStart aStart step j

/-- Membership characterization of `Sbar`. -/
theorem mem_Sbar_iff {n : ℕ} {f : Coloring (uSub n) n} {i : Fin n}
    {ℓStart aStart step : ℕ} {j : Fin (hierBranch n - 1)} {x : Fin (uSub n)} :
    x ∈ Sbar f i ℓStart aStart step j ↔
      x ∈ blockElems n ℓStart aStart ∧ x ∉ Dbar f i ℓStart aStart step j := by
  unfold Sbar
  exact Finset.mem_sdiff

/-- When every block at every level `< hierLevels n` is dense for color `i`, `denseRem` at any
step `< hierLevels n - ℓStart` equals the full block $B$. -/
theorem denseRem_eq_block_of_all_dense {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n) (i : Fin n)
    (hall : ∀ ℓ < hierLevels n, ∀ a < numBlocks n ℓ, IsDenseBlock f i ℓ a)
    {ℓStart aStart δ : ℕ} (hℓ : ℓStart + δ ≤ hierLevels n) :
    denseRem f i ℓStart aStart δ = blockElems n ℓStart aStart := by
  cases δ with
  | zero => exact denseRem_zero f i ℓStart aStart
  | succ d =>
    rw [denseRem_succ]
    have hemp : sparseUnion f i ℓStart aStart (ℓStart + d) = ∅ := by
      ext x
      simp only [sparseUnion, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨_, ℓ', ⟨_, hhi⟩, hsp⟩
      have hℓ'_lt : ℓ' < hierLevels n := by omega
      have ha_lt : x.val / blockLen n ℓ' < numBlocks n ℓ' := by
        rw [Nat.div_lt_iff_lt_mul (blockLen_pos hn ℓ'), numBlocks_mul_blockLen (le_of_lt hℓ'_lt)]
        exact x.isLt
      exact hsp (hall ℓ' hℓ'_lt _ ha_lt)
    rw [hemp, Finset.sdiff_empty]

/-- When every block at every level `< hierLevels n` is dense for color `i`, no level choice `j`
is abnormal (since `qRatio = 1`). -/
theorem not_isAbnormalLevel_of_all_dense {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n) (i : Fin n)
    (hall : ∀ ℓ < hierLevels n, ∀ a < numBlocks n ℓ, IsDenseBlock f i ℓ a)
    {ℓStart aStart step : ℕ} (hℓ : ℓStart + hierBranch n * step ≤ hierLevels n)
    (ha : aStart < numBlocks n ℓStart) (j : Fin (hierBranch n - 1)) :
    ¬ IsAbnormalLevel f i ℓStart aStart step j := by
  intro hAbn
  unfold IsAbnormalLevel qRatio at hAbn
  have hj2 : j.val + 1 + 1 ≤ hierBranch n := by
    have := j.isLt; have := four_le_hierBranch hn; omega
  have hle2 : ℓStart + (j.val + 1 + 1) * step ≤ hierLevels n := by
    have := Nat.mul_le_mul_right step hj2; omega
  have hle1 : ℓStart + (j.val + 1) * step ≤ hierLevels n := by
    have := Nat.mul_le_mul_right step (show j.val + 1 ≤ hierBranch n by omega); omega
  rw [denseRem_eq_block_of_all_dense hn f i hall hle1,
    denseRem_eq_block_of_all_dense hn f i hall hle2] at hAbn
  have hpos : (0 : ℝ) < ((blockElems n ℓStart aStart).card : ℝ) := by
    rw [card_blockElems hn (by omega) ha]
    exact Nat.cast_pos.mpr (blockLen_pos hn ℓStart)
  rw [div_self (ne_of_gt hpos)] at hAbn
  have : (0 : ℝ) < (n : ℝ) ^ (-(n : ℝ) / 4) := by positivity
  linarith

/-- `Dbar` is always a subset of the parent block $B$. -/
theorem Dbar_subset_block {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart step : ℕ) (j : Fin (hierBranch n - 1)) :
    Dbar f i ℓStart aStart step j ⊆ blockElems n ℓStart aStart := by
  by_cases h1 : IsAlmostSparse f i (blockElems n ℓStart aStart)
  · rw [Dbar_of_isAlmostSparse _ _ _ _ _ _ h1]; exact Finset.empty_subset _
  · by_cases h2 : IsAbnormalLevel f i ℓStart aStart step j
    · rw [Dbar_of_isAbnormalLevel _ _ _ _ _ _ h1 h2]
    · by_cases h3 : denseRem f i ℓStart aStart ((j.val + 1) * step) = blockElems n ℓStart aStart
      · rw [Dbar_of_denseRem_eq _ _ _ _ _ _ h1 h2 h3]
      · rw [Dbar_of_normal_ne _ _ _ _ _ _ h1 h2 h3]
        exact Finset.Subset.trans (denseRemTrim_subset _ _ _ _ _)
          (denseRem_subset_block _ _ _ _ _)

/-- `Sbar` is always a subset of the parent block $B$. -/
theorem Sbar_subset_block {n : ℕ} (f : Coloring (uSub n) n) (i : Fin n)
    (ℓStart aStart step : ℕ) (j : Fin (hierBranch n - 1)) :
    Sbar f i ℓStart aStart step j ⊆ blockElems n ℓStart aStart :=
  Finset.sdiff_subset

/-- Key property of $\bar{S}_j$ (Section 5.2, line 236): $\bar{S}_j$ is ALWAYS almost sparse for
color $i$ (having color-$i$ fraction at most $\frac{2}{n} + \frac{2}{n^n}
\le \frac{2}{n} + 2^{-n/8}$). -/
theorem Sbar_isAlmostSparse {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n) (i : Fin n)
    {ℓStart aStart step : ℕ} (hstep : 0 < step)
    (hℓ : ℓStart + hierBranch n * step ≤ hierLevels n)
    (ha : aStart < numBlocks n ℓStart) (j : Fin (hierBranch n - 1)) :
    IsAlmostSparse f i (Sbar f i ℓStart aStart step j) := by
  classical
  let B := blockElems n ℓStart aStart
  let δ := (j.val + 1) * step
  have hδ_pos : 0 < δ := Nat.mul_pos (Nat.succ_pos _) hstep
  have hδ_le : ℓStart + δ ≤ hierLevels n := by
    have hj : j.val + 1 ≤ hierBranch n := by
      have := j.isLt; have := four_le_hierBranch hn; omega
    have hmul : (j.val + 1) * step ≤ hierBranch n * step := Nat.mul_le_mul_right step hj
    omega
  let Dprev := denseRem f i ℓStart aStart δ
  let lvl := ℓStart + δ
  unfold Sbar
  by_cases hAS : IsAlmostSparse f i B
  · rw [Dbar_of_isAlmostSparse _ _ _ _ _ _ hAS, Finset.sdiff_empty]
    exact hAS
  · by_cases hAbn : IsAbnormalLevel f i ℓStart aStart step j
    · rw [Dbar_of_isAbnormalLevel _ _ _ _ _ _ hAS hAbn, sdiff_self]
      unfold IsAlmostSparse colorCount
      simp
    · by_cases hEq : Dprev = B
      · rw [Dbar_of_denseRem_eq _ _ _ _ _ _ hAS hAbn hEq, sdiff_self]
        unfold IsAlmostSparse colorCount
        simp
      · rw [Dbar_of_normal_ne _ _ _ _ _ _ hAS hAbn hEq]
        let Sprev := B \ Dprev
        let DbarSet := denseRemTrim f i ℓStart aStart δ
        let added := Dprev \ DbarSet
        have hDsub : Dprev ⊆ B := denseRem_subset_block f i ℓStart aStart δ
        have hDbarSub : DbarSet ⊆ Dprev := denseRemTrim_subset f i ℓStart aStart δ
        have hSbar_eq : B \ DbarSet = Sprev ∪ added := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Sprev, added]
          by_cases hxD : x ∈ Dprev
          · simp [hxD, hDsub hxD]
          · have hxDbar : x ∉ DbarSet := fun h => hxD (hDbarSub h)
            simp [hxD, hxDbar]
        have hdisj : Disjoint Sprev added := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
        let R := (hierBranch n) ^ (δ - 1)
        have hR_pos : 0 < R := Nat.pow_pos (hierBranch_pos hn)
        have hm_pos : 0 < hierBranch n := hierBranch_pos hn
        let basePrev := aStart * R
        have hbase_lt : ∀ r < R, basePrev + r < numBlocks n (lvl - 1) := by
          intro r hr
          have hpow : numBlocks n (lvl - 1) = numBlocks n ℓStart * R := by
            have h1 := numBlocks_eq_mul (n := n) (ℓ := ℓStart) (ℓ' := lvl - 1) (by omega)
            have h2 : lvl - 1 - ℓStart = δ - 1 := by omega
            simpa [R, h2] using h1
          rw [hpow]
          have h1 : (aStart + 1) * R ≤ numBlocks n ℓStart * R :=
            Nat.mul_le_mul_right R (Nat.succ_le_of_lt ha)
          have h2 : aStart * R + R = (aStart + 1) * R := by ring
          omega
        let A_S : Finset ℕ := (Finset.range R).filter fun r =>
          ∃ x ∈ Sprev, x.val / blockLen n (lvl - 1) = basePrev + r
        let E : Finset ℕ := (Finset.range R).filter fun r =>
          (∃ x ∈ Dprev, x.val / blockLen n (lvl - 1) = basePrev + r) ∧
            (r + 1 = R ∨ r + 1 ∈ A_S)
        -- Step 1: Every `r ∈ A_S` contributes a full level-`(lvl - 1)` block to `Sprev`.
        have hSprev_card : A_S.card * blockLen n (lvl - 1) ≤ Sprev.card := by
          have hsub_bi : A_S.biUnion (fun r => blockElems n (lvl - 1) (basePrev + r)) ⊆ Sprev := by
            intro x hx
            obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hx
            obtain ⟨hrR, y, hyS, hy_div⟩ := Finset.mem_filter.mp hr
            have hsame : x.val / blockLen n (lvl - 1) = y.val / blockLen n (lvl - 1) :=
              (mem_blockElems_iff.mp hxr).trans hy_div.symm
            have hiff := denseRem_blockAligned f i (aStart := aStart) hδ_pos hδ_le hsame
            have hxB : x ∈ B := by
              refine blockElems_subset_of_div_eq (by omega : ℓStart ≤ lvl - 1)
                (by omega : lvl - 1 ≤ hierLevels n) ?_ hxr
              have hlvl_eq : lvl - 1 - ℓStart = δ - 1 := by omega
              rw [hlvl_eq]
              change (aStart * R + r) / R = aStart
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR_pos,
                Nat.div_eq_of_lt (Finset.mem_range.mp hrR), zero_add]
            exact Finset.mem_sdiff.mpr ⟨hxB, fun hxD =>
              (Finset.mem_sdiff.mp hyS).2 (hiff.mp hxD)⟩
          have hpw : Set.PairwiseDisjoint (A_S : Set ℕ)
              (fun r => blockElems n (lvl - 1) (basePrev + r)) :=
            fun _ _ _ _ hne => disjoint_blockElems (by omega)
          calc
            A_S.card * blockLen n (lvl - 1)
              = ∑ _r ∈ A_S, blockLen n (lvl - 1) := by simp
            _ = ∑ r ∈ A_S, (blockElems n (lvl - 1) (basePrev + r)).card := by
                refine Finset.sum_congr rfl fun r hr => ?_
                exact (card_blockElems hn (by omega)
                  (hbase_lt r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1))).symm
            _ = (A_S.biUnion fun r => blockElems n (lvl - 1) (basePrev + r)).card :=
                (Finset.card_biUnion hpw).symm
            _ ≤ Sprev.card := Finset.card_le_card hsub_bi
        -- Step 2: `A_S` is nonempty (because `Dprev ≠ B`).
        have hAS_pos : 1 ≤ A_S.card := by
          have hS_ne : Sprev.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hBeq : B ⊆ Dprev := Finset.sdiff_eq_empty_iff_subset.mp hemp
            exact hEq (Finset.Subset.antisymm hDsub hBeq)
          obtain ⟨x, hxS⟩ := hS_ne
          have hxB : x ∈ B := (Finset.mem_sdiff.mp hxS).1
          have hx_div : (x.val / blockLen n (lvl - 1)) / R = aStart := by
            have hlvl_eq : lvl - 1 - ℓStart = δ - 1 := by omega
            rw [Nat.div_div_eq_div_mul, mul_comm]
            have hbl := blockLen_eq_mul (n := n) (ℓ := ℓStart) (ℓ' := lvl - 1)
              (by omega) (by omega)
            rw [hlvl_eq] at hbl
            rw [← hbl]
            exact mem_blockElems_iff.mp hxB
          let r := (x.val / blockLen n (lvl - 1)) % R
          have hr_mem : r ∈ A_S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hR_pos), x, hxS, ?_⟩
            have hdm := Nat.div_add_mod (x.val / blockLen n (lvl - 1)) R
            rw [hx_div, mul_comm] at hdm
            exact hdm.symm
          exact Finset.card_pos.mpr ⟨r, hr_mem⟩
        -- Step 3: `E.card ≤ A_S.card + 1 ≤ 2 * A_S.card`.
        have hE_le : E.card ≤ 2 * A_S.card := by
          let E1 := E.filter fun r => r + 1 ∈ A_S
          let E2 := E.filter fun r => r + 1 = R
          have hE_sub : E ⊆ E1 ∪ E2 := by
            intro r hr
            have hcond := (Finset.mem_filter.mp hr).2.2
            rcases hcond with hR | hAS'
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, hR⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hAS'⟩)
          have hE1_le : E1.card ≤ A_S.card := by
            refine Finset.card_le_card_of_injOn (fun r => r + 1) ?_ ?_
            · intro r hr
              exact (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
            · intro _ _ _ _ h; dsimp only at h; omega
          have hE2_le : E2.card ≤ 1 := by
            have hsub2 : E2 ⊆ {R - 1} := by
              intro r hr
              have hrR := (Finset.mem_filter.mp hr).2
              simp only [Finset.mem_singleton]
              omega
            exact le_trans (Finset.card_le_card hsub2) (by simp)
          have hcard := le_trans (Finset.card_le_card hE_sub) (Finset.card_union_le E1 E2)
          omega
        -- Step 4: Every `x ∈ added` lies in the rightmost level-`lvl` subblock of some `r ∈ E`.
        have hadded_card : added.card ≤ E.card * blockLen n lvl := by
          have hsub_bi : added ⊆ E.biUnion fun r =>
              blockElems n lvl ((basePrev + r) * hierBranch n + (hierBranch n - 1)) := by
            intro x hx
            obtain ⟨hxD, hxNot⟩ := Finset.mem_sdiff.mp hx
            have hxB : x ∈ B := hDsub hxD
            have hx_div_anc : (x.val / blockLen n (lvl - 1)) / R = aStart := by
              have hlvl_eq : lvl - 1 - ℓStart = δ - 1 := by omega
              rw [Nat.div_div_eq_div_mul, mul_comm]
              have hbl := blockLen_eq_mul (n := n) (ℓ := ℓStart) (ℓ' := lvl - 1)
                (by omega) (by omega)
              rw [hlvl_eq] at hbl
              rw [← hbl]
              exact mem_blockElems_iff.mp hxB
            let r := (x.val / blockLen n (lvl - 1)) % R
            have hrR : r < R := Nat.mod_lt _ hR_pos
            have hdiv_prev : x.val / blockLen n (lvl - 1) = basePrev + r := by
              have hdm := Nat.div_add_mod (x.val / blockLen n (lvl - 1)) R
              rw [hx_div_anc, mul_comm] at hdm
              exact hdm.symm
            have hnot_pred :
                ¬ ((x.val / blockLen n lvl) % hierBranch n + 1 < hierBranch n ∨
                  (r + 1 < R ∧ ∃ y ∈ Dprev,
                    y.val / blockLen n (lvl - 1) = x.val / blockLen n (lvl - 1) + 1)) := by
              intro hpred
              exact hxNot ((mem_denseRemTrim_iff f i ℓStart aStart δ).mpr ⟨hxD, hpred⟩)
            push Not at hnot_pred
            have hrcurr : (x.val / blockLen n lvl) % hierBranch n = hierBranch n - 1 := by
              have hlt := Nat.mod_lt (x.val / blockLen n lvl) hm_pos
              omega
            have hr_in_E : r ∈ E := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrR, ⟨x, hxD, hdiv_prev⟩, ?_⟩
              by_cases hr_last : r + 1 = R
              · exact Or.inl hr_last
              · refine Or.inr ?_
                have hr1_lt : r + 1 < R := by omega
                have hnoD := hnot_pred.2 hr1_lt
                have hbl_ne : (blockElems n (lvl - 1) (basePrev + (r + 1))).Nonempty := by
                  rw [← Finset.card_pos, card_blockElems hn (by omega) (hbase_lt (r + 1) hr1_lt)]
                  exact blockLen_pos hn (lvl - 1)
                obtain ⟨y, hy⟩ := hbl_ne
                have hy_div : y.val / blockLen n (lvl - 1) = basePrev + (r + 1) :=
                  mem_blockElems_iff.mp hy
                have hyB : y ∈ B := by
                  refine blockElems_subset_of_div_eq (by omega : ℓStart ≤ lvl - 1)
                    (by omega : lvl - 1 ≤ hierLevels n) ?_ hy
                  have hlvl_eq : lvl - 1 - ℓStart = δ - 1 := by omega
                  rw [hlvl_eq]
                  change (aStart * R + (r + 1)) / R = aStart
                  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR_pos,
                    Nat.div_eq_of_lt hr1_lt, zero_add]
                have hyNotD : y ∉ Dprev := fun hyD =>
                  hnoD y hyD (by rw [hy_div, hdiv_prev]; omega)
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1_lt, y,
                  Finset.mem_sdiff.mpr ⟨hyB, hyNotD⟩, hy_div⟩
            refine Finset.mem_biUnion.mpr ⟨r, hr_in_E, ?_⟩
            rw [mem_blockElems_iff]
            have hdiv_step : (x.val / blockLen n lvl) / hierBranch n = basePrev + r := by
              rw [Nat.div_div_eq_div_mul, mul_comm]
              have hbl := blockLen_eq_mul (n := n) (ℓ := lvl - 1) (ℓ' := lvl)
                (by omega) hδ_le
              have hsub1 : lvl - (lvl - 1) = 1 := by omega
              rw [hsub1, pow_one] at hbl
              rw [← hbl, hdiv_prev]
            have hdm := Nat.div_add_mod (x.val / blockLen n lvl) (hierBranch n)
            rw [hdiv_step, hrcurr, mul_comm] at hdm
            exact hdm.symm
          have hpw : Set.PairwiseDisjoint (E : Set ℕ)
              (fun r => blockElems n lvl ((basePrev + r) * hierBranch n + (hierBranch n - 1))) := by
            intro r₁ _ r₂ _ hne
            refine disjoint_blockElems ?_
            intro heq
            have hmul_eq : (basePrev + r₁) * hierBranch n = (basePrev + r₂) * hierBranch n := by
              omega
            have hadd_eq := Nat.eq_of_mul_eq_mul_right hm_pos hmul_eq
            omega
          calc
            added.card
              ≤ (E.biUnion fun r =>
                  blockElems n lvl ((basePrev + r) * hierBranch n + (hierBranch n - 1))).card :=
                Finset.card_le_card hsub_bi
            _ = ∑ r ∈ E,
                  (blockElems n lvl ((basePrev + r) * hierBranch n + (hierBranch n - 1))).card :=
                Finset.card_biUnion hpw
            _ = ∑ _r ∈ E, blockLen n lvl := by
                refine Finset.sum_congr rfl fun r hr => ?_
                have hrR := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
                have hlt_prev := hbase_lt r hrR
                have hlt_curr : (basePrev + r) * hierBranch n + (hierBranch n - 1) <
                    numBlocks n lvl := by
                  have hpow : numBlocks n lvl = numBlocks n (lvl - 1) * hierBranch n := by
                    have h1 := numBlocks_eq_mul (n := n) (ℓ := lvl - 1) (ℓ' := lvl) (by omega)
                    have h2 : lvl - (lvl - 1) = 1 := by omega
                    simpa [h2] using h1
                  rw [hpow]
                  have h1 : (basePrev + r + 1) * hierBranch n ≤
                      numBlocks n (lvl - 1) * hierBranch n :=
                    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt_prev)
                  have h2 : (basePrev + r) * hierBranch n + hierBranch n =
                      (basePrev + r + 1) * hierBranch n := by ring
                  omega
                exact card_blockElems hn hδ_le hlt_curr
            _ = E.card * blockLen n lvl := by simp
        -- Step 5: Combine `added.card ≤ (2 / n^n) * Sprev.card` with sparsity of `Sprev`.
        have hbl_rel : blockLen n (lvl - 1) = hierBranch n * blockLen n lvl := by
          have h := blockLen_eq_mul (n := n) (ℓ := lvl - 1) (ℓ' := lvl) (by omega) hδ_le
          have h1 : lvl - (lvl - 1) = 1 := by omega
          simpa [h1] using h
        have hadded_vs_Sprev : added.card * hierBranch n ≤ 2 * Sprev.card := by
          calc
            added.card * hierBranch n
              ≤ (E.card * blockLen n lvl) * hierBranch n :=
                Nat.mul_le_mul_right _ hadded_card
            _ = E.card * (hierBranch n * blockLen n lvl) := by ring
            _ = E.card * blockLen n (lvl - 1) := by rw [← hbl_rel]
            _ ≤ (2 * A_S.card) * blockLen n (lvl - 1) := Nat.mul_le_mul_right _ hE_le
            _ = 2 * (A_S.card * blockLen n (lvl - 1)) := by ring
            _ ≤ 2 * Sprev.card := Nat.mul_le_mul_left 2 hSprev_card
        have hSprev_eq : Sprev = sparseUnion f i ℓStart aStart (ℓStart + (δ - 1)) := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hδ_pos)
          have hsub_s : sparseUnion f i ℓStart aStart (ℓStart + d) ⊆ B := Finset.filter_subset _ _
          have hd' : δ - 1 = d := by omega
          rw [hd']
          have hDprev_eq : Dprev = B \ sparseUnion f i ℓStart aStart (ℓStart + d) := by
            simp only [Dprev, hd]
            exact denseRem_succ f i ℓStart aStart d
          change B \ Dprev = _
          rw [hDprev_eq]
          exact Finset.sdiff_sdiff_eq_self hsub_s
        have hSprev_sparse : n * colorCount f i Sprev ≤ 2 * Sprev.card := by
          rw [hSprev_eq]
          exact sparseUnion_colorCount_le hn f i (by omega) ha
        change IsAlmostSparse f i (B \ DbarSet)
        rw [hSbar_eq]
        unfold IsAlmostSparse
        have hcc_union : colorCount f i (Sprev ∪ added) ≤ colorCount f i Sprev + added.card := by
          unfold colorCount
          rw [Finset.filter_union, Finset.card_union_of_disjoint
            (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
          exact Nat.add_le_add_left (Finset.card_filter_le _ _) _
        have hcard_Sprev_le : (Sprev.card : ℝ) ≤ ((Sprev ∪ added).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)
        have h1 : (colorCount f i Sprev : ℝ) ≤ ((2 : ℝ) / (n : ℝ)) * (Sprev.card : ℝ) := by
          have hR : (n : ℝ) * (colorCount f i Sprev : ℝ) ≤ 2 * (Sprev.card : ℝ) := by
            exact_mod_cast hSprev_sparse
          have hn_pos : (0 : ℝ) < n := by positivity
          rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
          linarith
        have h2 : (added.card : ℝ) ≤ ((2 : ℝ) / (hierBranch n : ℝ)) * (Sprev.card : ℝ) := by
          have hR : (added.card : ℝ) * (hierBranch n : ℝ) ≤ 2 * (Sprev.card : ℝ) := by
            exact_mod_cast hadded_vs_Sprev
          have hmR : (0 : ℝ) < (hierBranch n : ℝ) := Nat.cast_pos.mpr hm_pos
          rw [div_mul_eq_mul_div, le_div_iff₀ hmR]
          linarith
        have h2_le_exp : (2 : ℝ) / (hierBranch n : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 8) := by
          have hpow_ge : (2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 8) ≤ (hierBranch n : ℝ) := by
            have hnn : (2 : ℝ) ^ (n : ℝ) ≤ (hierBranch n : ℝ) := by
              have hnat : 2 ^ n ≤ hierBranch n := two_pow_le_hierBranch hn
              have hR : ((2 ^ n : ℕ) : ℝ) ≤ (hierBranch n : ℝ) := Nat.cast_le.mpr hnat
              simpa [Real.rpow_natCast] using hR
            have hexp : (2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 8) = (2 : ℝ) ^ (1 + (n : ℝ) / 8) := by
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
            rw [hexp]
            refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hnn
            have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have hmR : (0 : ℝ) < (hierBranch n : ℝ) := Nat.cast_pos.mpr hm_pos
          rw [div_le_iff₀ hmR]
          have hcancel : (2 : ℝ) ^ (-(n : ℝ) / 8) * ((2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 8)) = 2 := by
            have h1' : (2 : ℝ) ^ (-(n : ℝ) / 8) * (2 : ℝ) ^ ((n : ℝ) / 8) = 1 := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                show -(n : ℝ) / 8 + (n : ℝ) / 8 = 0 by ring, Real.rpow_zero]
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left hpow_ge (show 0 ≤ (2 : ℝ) ^ (-(n : ℝ) / 8) by
            positivity)
          linarith
        have hccR : (colorCount f i (Sprev ∪ added) : ℝ) ≤
            (colorCount f i Sprev : ℝ) + (added.card : ℝ) := by exact_mod_cast hcc_union
        have h3 : ((2 : ℝ) / (n : ℝ) + (2 : ℝ) / (hierBranch n : ℝ)) * (Sprev.card : ℝ) ≤
            ((2 : ℝ) / (n : ℝ) + (2 : ℝ) ^ (-(n : ℝ) / 8)) * ((Sprev ∪ added).card : ℝ) :=
          mul_le_mul (by linarith) hcard_Sprev_le (by positivity) (by positivity)
        linarith

/-- Inheritance property (Section 5.2, line 236 & Remark 2): if `B` is NOT almost sparse, `k i`
is a normal level choice, and `x_i ∈ Dbar` (at stage `i < n - 1`), then the NEXT block $B_{i+1}$
(immediately to the right of $x_i$ at level $\ell_{i+1}$) is contained in $D_{\ell_{i+1} - 1}$. -/
theorem nextBlock_subset_denseRem_of_mem_Dbar {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n)
    (k : LevelChoices n) (s : StepSpace n k) (i : Fin (n - 1))
    (hNotAS : ¬ IsAlmostSparse f ⟨i.val, by omega⟩
      (blockElems n (levelOf k i.val) (blockIdxOf k s.subIdx i.val)))
    (hNorm : ¬ IsAbnormalLevel f ⟨i.val, by omega⟩
      (levelOf k i.val) (blockIdxOf k s.subIdx i.val) (levelIntervalLen n (i.val + 1)) (k i))
    (hDbar : samplePoint hn k s ⟨i.val, by omega⟩ ∈
      Dbar f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
        (levelIntervalLen n (i.val + 1)) (k i)) :
    blockElems n (levelOf k (i.val + 1)) (blockIdxOf k s.subIdx (i.val + 1)) ⊆
      denseRem f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
        (((k i).val + 1) * levelIntervalLen n (i.val + 1)) := by
  let col : Fin n := ⟨i.val, by omega⟩
  let ℓStart := levelOf k i.val
  let aStart := blockIdxOf k s.subIdx i.val
  let step := levelIntervalLen n (i.val + 1)
  let δ := ((k i).val + 1) * step
  let lvl := ℓStart + δ
  have hlvl_eq : lvl = levelOf k (i.val + 1) := (levelOf_succ k i.isLt).symm
  have hstep_pos : 0 < step := levelIntervalLen_pos hn (i.val + 1)
  have hδ_pos : 0 < δ := Nat.mul_pos (Nat.succ_pos _) hstep_pos
  have hδ_le : ℓStart + δ ≤ hierLevels n := by
    change lvl ≤ hierLevels n
    rw [hlvl_eq]
    exact le_of_lt (levelOf_lt_hierLevels hn k (by omega))
  let B := blockElems n ℓStart aStart
  let Dprev := denseRem f col ℓStart aStart δ
  by_cases hEq : Dprev = B
  · change blockElems n (levelOf k (i.val + 1)) (blockIdxOf k s.subIdx (i.val + 1)) ⊆ Dprev
    rw [hEq]
    refine blockElems_subset_of_div_eq (le_of_lt (levelOf_lt_succ hn k i.isLt))
      (le_of_lt (levelOf_lt_hierLevels hn k (by omega))) ?_
    exact blockIdxOf_div_eq hn k s.subIdx (Nat.le_succ _) (by omega)
  · rw [Dbar_of_normal_ne f col ℓStart aStart step (k i) hNotAS hNorm hEq] at hDbar
    obtain ⟨hxD, hcond⟩ := (mem_denseRemTrim_iff f col ℓStart aStart δ).mp hDbar
    let x := samplePoint hn k s ⟨i.val, by omega⟩
    let aNext := blockIdxOf k s.subIdx (i.val + 1)
    have hx_div_lvl : x.val / blockLen n lvl =
        aStart * stageSubblocks k i + (s.subIdx i).val := by
      rw [hlvl_eq]
      exact samplePoint_div_nextLevel hn k s i
    have haNext_eq : aNext = x.val / blockLen n lvl + 1 := by
      change blockIdxOf k s.subIdx (i.val + 1) = _
      rw [blockIdxOf_succ k s.subIdx i.isLt, hx_div_lvl]
      have hfin : (⟨i.val, i.isLt⟩ : Fin (n - 1)) = i := Fin.eta i _
      rw [hfin]
      dsimp only [aStart]
      omega
    intro z hz
    rw [← hlvl_eq] at hz
    have hz_div_lvl : z.val / blockLen n lvl = x.val / blockLen n lvl + 1 :=
      (mem_blockElems_iff.mp hz).trans haNext_eq
    have hm_pos : 0 < hierBranch n := hierBranch_pos hn
    have hbl_rel : blockLen n (lvl - 1) = hierBranch n * blockLen n lvl := by
      have h := blockLen_eq_mul (n := n) (ℓ := lvl - 1) (ℓ' := lvl) (by omega) hδ_le
      have h1 : lvl - (lvl - 1) = 1 := by omega
      simpa [h1] using h
    have hdiv_step : ∀ w : Fin (uSub n),
        w.val / blockLen n (lvl - 1) = (w.val / blockLen n lvl) / hierBranch n := by
      intro w
      rw [hbl_rel, mul_comm, ← Nat.div_div_eq_div_mul]
    rcases hcond with hnot_rightmost | ⟨_, y, hyD, hy_div⟩
    · have hsame : z.val / blockLen n (lvl - 1) = x.val / blockLen n (lvl - 1) := by
        rw [hdiv_step z, hdiv_step x, hz_div_lvl]
        have hdm := Nat.div_add_mod (x.val / blockLen n lvl) (hierBranch n)
        have h1 : x.val / blockLen n lvl + 1 =
            ((x.val / blockLen n lvl) / hierBranch n) * hierBranch n +
              ((x.val / blockLen n lvl) % hierBranch n + 1) := by linarith
        rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
          Nat.div_eq_of_lt hnot_rightmost, zero_add]
      exact (denseRem_blockAligned f col hδ_pos hδ_le hsame).mpr hxD
    · by_cases hrem : (x.val / blockLen n lvl) % hierBranch n + 1 < hierBranch n
      · have hsame : z.val / blockLen n (lvl - 1) = x.val / blockLen n (lvl - 1) := by
          rw [hdiv_step z, hdiv_step x, hz_div_lvl]
          have hdm := Nat.div_add_mod (x.val / blockLen n lvl) (hierBranch n)
          have h1 : x.val / blockLen n lvl + 1 =
              ((x.val / blockLen n lvl) / hierBranch n) * hierBranch n +
                ((x.val / blockLen n lvl) % hierBranch n + 1) := by linarith
          rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
            Nat.div_eq_of_lt hrem, zero_add]
        exact (denseRem_blockAligned f col hδ_pos hδ_le hsame).mpr hxD
      · have hrem_eq : (x.val / blockLen n lvl) % hierBranch n + 1 = hierBranch n := by
          have := Nat.mod_lt (x.val / blockLen n lvl) hm_pos
          omega
        have hsame : z.val / blockLen n (lvl - 1) = y.val / blockLen n (lvl - 1) := by
          rw [hy_div, hdiv_step z, hdiv_step x, hz_div_lvl]
          have hdm := Nat.div_add_mod (x.val / blockLen n lvl) (hierBranch n)
          have h1 : x.val / blockLen n lvl + 1 =
              ((x.val / blockLen n lvl) / hierBranch n + 1) * hierBranch n := by
            nlinarith
          rw [h1, Nat.mul_div_cancel _ hm_pos]
        exact (denseRem_blockAligned f col hδ_pos hδ_le hsame).mpr hyD

/-! ### Abnormal Blocks, Remark 2, and Per-Level Abnormal Subblock Count -/

/-- The final block $B_{n-1}$ reached by `(k, r)` is *abnormal at stage `i`* (Section 5.2,
line 244) if its stage-`i` ancestor block $B_i$ is NOT almost sparse for color `i` AND either:
* `k i` is an abnormal level choice for $B_i$, OR
* $B_{n-1} \subseteq D_{\ell_{i+1} - 1}$ and $B_{n-1}$ is sparse for color `i`. -/
def IsAbnormalAtStage {n : ℕ} (f : Coloring (uSub n) n) (k : LevelChoices n)
    (r : (i : Fin (n - 1)) → Fin (stageSubblocks k i - 1)) (i : Fin (n - 1)) : Prop :=
  let col : Fin n := ⟨i.val, by omega⟩
  let ℓStart := levelOf k i.val
  let aStart := blockIdxOf k r i.val
  let step := levelIntervalLen n (i.val + 1)
  let δ := ((k i).val + 1) * step
  let B := blockElems n ℓStart aStart
  let Bfinal := blockElems n (levelOf k (n - 1)) (blockIdxOf k r (n - 1))
  ¬ IsAlmostSparse f col B ∧
    (IsAbnormalLevel f col ℓStart aStart step (k i) ∨
      (Bfinal ⊆ denseRem f col ℓStart aStart δ ∧
        ¬ IsDenseBlock f col (levelOf k (n - 1)) (blockIdxOf k r (n - 1))))

/-- Semantic characterization of `IsAbnormalAtStage`. -/
theorem isAbnormalAtStage_iff {n : ℕ} {f : Coloring (uSub n) n} {k : LevelChoices n}
    {r : (i : Fin (n - 1)) → Fin (stageSubblocks k i - 1)} {i : Fin (n - 1)} :
    IsAbnormalAtStage f k r i ↔
      ¬ IsAlmostSparse f ⟨i.val, by omega⟩
          (blockElems n (levelOf k i.val) (blockIdxOf k r i.val)) ∧
        (IsAbnormalLevel f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k r i.val)
            (levelIntervalLen n (i.val + 1)) (k i) ∨
          (blockElems n (levelOf k (n - 1)) (blockIdxOf k r (n - 1)) ⊆
              denseRem f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k r i.val)
                (((k i).val + 1) * levelIntervalLen n (i.val + 1)) ∧
            ¬ IsDenseBlock f ⟨i.val, by omega⟩ (levelOf k (n - 1)) (blockIdxOf k r (n - 1)))) :=
  Iff.rfl

/-- The final block $B_{n-1}$ is *abnormal* if it is abnormal at some stage `i : Fin (n - 1)`
(Section 5.2, line 246). -/
def IsAbnormalFinal {n : ℕ} (f : Coloring (uSub n) n) (k : LevelChoices n)
    (r : (i : Fin (n - 1)) → Fin (stageSubblocks k i - 1)) : Prop :=
  ∃ i : Fin (n - 1), IsAbnormalAtStage f k r i

/-- Semantic characterization of `IsAbnormalFinal`. -/
theorem isAbnormalFinal_iff {n : ℕ} {f : Coloring (uSub n) n} {k : LevelChoices n}
    {r : (i : Fin (n - 1)) → Fin (stageSubblocks k i - 1)} :
    IsAbnormalFinal f k r ↔ ∃ i : Fin (n - 1), IsAbnormalAtStage f k r i :=
  Iff.rfl

/-- **Remark 2 (`\label{rem:normal}`, lines 248–250)**: if the final block $B_{n-1}$ is normal
(not abnormal) and $x_i \in \bar{D}^i$ at stage `i < n - 1`, then $B_{n-1}$ is dense for
color `i`. -/
theorem dense_of_normal_of_mem_Dbar {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n)
    (k : LevelChoices n) (s : StepSpace n k) (i : Fin (n - 1))
    (hNormal : ¬ IsAbnormalFinal f k s.subIdx)
    (hDbar : samplePoint hn k s ⟨i.val, by omega⟩ ∈
      Dbar f ⟨i.val, by omega⟩ (levelOf k i.val) (blockIdxOf k s.subIdx i.val)
        (levelIntervalLen n (i.val + 1)) (k i)) :
    IsDenseBlock f ⟨i.val, by omega⟩ (levelOf k (n - 1)) (blockIdxOf k s.subIdx (n - 1)) := by
  let col : Fin n := ⟨i.val, by omega⟩
  let ℓStart := levelOf k i.val
  let aStart := blockIdxOf k s.subIdx i.val
  let step := levelIntervalLen n (i.val + 1)
  let B := blockElems n ℓStart aStart
  have hNotAS : ¬ IsAlmostSparse f col B := by
    intro hAS
    rw [Dbar_of_isAlmostSparse _ _ _ _ _ _ hAS] at hDbar
    exact (Finset.notMem_empty _ hDbar).elim
  have hNotAbnStage : ¬ IsAbnormalAtStage f k s.subIdx i := fun h => hNormal ⟨i, h⟩
  have hNormLevel : ¬ IsAbnormalLevel f col ℓStart aStart step (k i) :=
    fun hAbn => hNotAbnStage ⟨hNotAS, Or.inl hAbn⟩
  have hNextSub := nextBlock_subset_denseRem_of_mem_Dbar hn f k s i hNotAS hNormLevel hDbar
  have hFinalSubNext :
      blockElems n (levelOf k (n - 1)) (blockIdxOf k s.subIdx (n - 1)) ⊆
        blockElems n (levelOf k (i.val + 1)) (blockIdxOf k s.subIdx (i.val + 1)) := by
    refine blockElems_subset_of_div_eq (levelOf_mono k (by omega : i.val + 1 ≤ n - 1))
      (le_of_lt (levelOf_lt_hierLevels hn k le_rfl)) ?_
    exact blockIdxOf_div_eq hn k s.subIdx (by omega) le_rfl
  have hFinalSubD :
      blockElems n (levelOf k (n - 1)) (blockIdxOf k s.subIdx (n - 1)) ⊆
        denseRem f col ℓStart aStart (((k i).val + 1) * step) :=
    Finset.Subset.trans hFinalSubNext hNextSub
  by_contra hSp
  exact hNotAbnStage ⟨hNotAS, Or.inr ⟨hFinalSubD, hSp⟩⟩

/-- Per-level abnormal subblock fraction bound (Section 5.2, line 269):
for a fixed block `(ℓStart, aStart)`, normal level choice `j`, and any target level
`ℓ ∈ [λ_j .. λ_{j+1})`, the number of sparse level-`ℓ` subblocks of `(ℓStart, aStart)` contained
in $D_{\lambda_j - 1}$ is at most `n ^ (-n / 4)` times the total number of level-`ℓ` subblocks
`(hierBranch n) ^ (ℓ - ℓStart)`. -/
theorem card_abnormalSubblocks_le {n : ℕ} (hn : 2 ≤ n) (f : Coloring (uSub n) n) (i : Fin n)
    {ℓStart aStart step ℓ : ℕ} (hstep : 0 < step)
    (hℓ_bound : ℓStart + hierBranch n * step ≤ hierLevels n)
    (ha : aStart < numBlocks n ℓStart) (j : Fin (hierBranch n - 1))
    (hNorm : ¬ IsAbnormalLevel f i ℓStart aStart step j)
    (hℓ_lo : ℓStart + (j.val + 1) * step ≤ ℓ)
    (hℓ_hi : ℓ < ℓStart + (j.val + 2) * step) :
    let δ := (j.val + 1) * step
    let total := (hierBranch n) ^ (ℓ - ℓStart)
    let badSubs := (Finset.range total).filter fun r =>
      blockElems n ℓ (aStart * total + r) ⊆ denseRem f i ℓStart aStart δ ∧
        ¬ IsDenseBlock f i ℓ (aStart * total + r)
    (badSubs.card : ℝ) ≤ (n : ℝ) ^ (-(n : ℝ) / 4) * (total : ℝ) := by
  intro δ total badSubs
  have hj_le : j.val + 2 ≤ hierBranch n := by
    have := j.isLt; have := four_le_hierBranch hn; omega
  have hℓ_le_L : ℓ ≤ hierLevels n := by
    have hmul : (j.val + 2) * step ≤ hierBranch n * step := Nat.mul_le_mul_right step hj_le
    omega
  let D1 := denseRem f i ℓStart aStart δ
  let D2 := denseRem f i ℓStart aStart ((j.val + 2) * step)
  have hsub_sdiff : badSubs.biUnion (fun r => blockElems n ℓ (aStart * total + r)) ⊆ D1 \ D2 := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨_, hsubD1, hsp⟩ := Finset.mem_filter.mp hr
    have hxD1 : x ∈ D1 := hsubD1 hxr
    have hxB : x ∈ blockElems n ℓStart aStart := denseRem_subset_block f i ℓStart aStart δ hxD1
    refine Finset.mem_sdiff.mpr ⟨hxD1, ?_⟩
    obtain ⟨d2, hd2⟩ := Nat.exists_eq_succ_of_ne_zero (show (j.val + 2) * step ≠ 0 by
      exact ne_of_gt (Nat.mul_pos (Nat.succ_pos _) hstep))
    have hxNotD2 : x ∉ denseRem f i ℓStart aStart (d2 + 1) := by
      rw [denseRem_succ, Finset.mem_sdiff]
      intro hxmem
      apply hxmem.2
      refine Finset.mem_filter.mpr ⟨hxB, ℓ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [mem_blockElems_iff.mp hxr]
      exact hsp
    simpa [D2, hd2] using hxNotD2
  have hpw : Set.PairwiseDisjoint (badSubs : Set ℕ)
      (fun r => blockElems n ℓ (aStart * total + r)) :=
    fun _ _ _ _ hne => disjoint_blockElems (by omega)
  have hcard_bi : (badSubs.biUnion fun r => blockElems n ℓ (aStart * total + r)).card =
      badSubs.card * blockLen n ℓ := by
    rw [Finset.card_biUnion hpw]
    trans (∑ _r ∈ badSubs, blockLen n ℓ)
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr_lt : r < total := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hidx_lt : aStart * total + r < numBlocks n ℓ := by
        have hpow : numBlocks n ℓ = numBlocks n ℓStart * total :=
          numBlocks_eq_mul (by omega : ℓStart ≤ ℓ)
        rw [hpow]
        have h1 : (aStart + 1) * total ≤ numBlocks n ℓStart * total :=
          Nat.mul_le_mul_right total (Nat.succ_le_of_lt ha)
        have h2 : aStart * total + total = (aStart + 1) * total := by ring
        omega
      exact card_blockElems hn hℓ_le_L hidx_lt
    · simp
  have hD2_sub_D1 : D2 ⊆ D1 :=
    denseRem_antitone f i ℓStart aStart (Nat.mul_le_mul_right step (Nat.le_succ _))
  have hsdiff_card : (D1 \ D2).card = D1.card - D2.card := Finset.card_sdiff_of_subset hD2_sub_D1
  have hcard_le : badSubs.card * blockLen n ℓ ≤ D1.card - D2.card := by
    rw [← hcard_bi, ← hsdiff_card]
    exact Finset.card_le_card hsub_sdiff
  have hB_card : (blockElems n ℓStart aStart).card = total * blockLen n ℓ := by
    rw [card_blockElems hn (by omega) ha, blockLen_eq_mul (by omega : ℓStart ≤ ℓ) hℓ_le_L]
  have hD1_le_B : (D1.card : ℝ) ≤ (total : ℝ) * (blockLen n ℓ : ℝ) := by
    have h1 : D1.card ≤ (blockElems n ℓStart aStart).card :=
      Finset.card_le_card (denseRem_subset_block f i ℓStart aStart δ)
    rw [hB_card] at h1
    exact_mod_cast h1
  have hq : 1 - (n : ℝ) ^ (-(n : ℝ) / 4) ≤ qRatio f i ℓStart aStart step (j.val + 1) := by
    unfold IsAbnormalLevel at hNorm
    push Not at hNorm
    exact hNorm
  have hdiff_R : ((D1.card - D2.card : ℕ) : ℝ) ≤ (n : ℝ) ^ (-(n : ℝ) / 4) * (D1.card : ℝ) := by
    have hD2_le : D2.card ≤ D1.card := Finset.card_le_card hD2_sub_D1
    rw [Nat.cast_sub hD2_le]
    by_cases hD10 : D1.card = 0
    · have hD20 : D2.card = 0 := by omega
      simp [hD10, hD20]
    · have hD1_pos : (0 : ℝ) < (D1.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD10)
      unfold qRatio at hq
      have hmul := mul_le_mul_of_nonneg_right hq (le_of_lt hD1_pos)
      have hD2_eq : denseRem f i ℓStart aStart ((j.val + 1 + 1) * step) = D2 := rfl
      have hD1_eq : denseRem f i ℓStart aStart ((j.val + 1) * step) = D1 := rfl
      rw [hD2_eq, hD1_eq, div_mul_cancel₀ _ (ne_of_gt hD1_pos)] at hmul
      linarith
  have hbl_pos : (0 : ℝ) < (blockLen n ℓ : ℝ) := Nat.cast_pos.mpr (blockLen_pos hn ℓ)
  have hcard_R : (badSubs.card : ℝ) * (blockLen n ℓ : ℝ) ≤ ((D1.card - D2.card : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  have hfinal : (badSubs.card : ℝ) * (blockLen n ℓ : ℝ) ≤
      (n : ℝ) ^ (-(n : ℝ) / 4) * ((total : ℝ) * (blockLen n ℓ : ℝ)) := by
    calc
      (badSubs.card : ℝ) * (blockLen n ℓ : ℝ)
        ≤ ((D1.card - D2.card : ℕ) : ℝ) := hcard_R
      _ ≤ (n : ℝ) ^ (-(n : ℝ) / 4) * (D1.card : ℝ) := hdiff_R
      _ ≤ (n : ℝ) ^ (-(n : ℝ) / 4) * ((total : ℝ) * (blockLen n ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left hD1_le_B (by positivity)
  nlinarith

end Papers.arxiv_2403_07760
