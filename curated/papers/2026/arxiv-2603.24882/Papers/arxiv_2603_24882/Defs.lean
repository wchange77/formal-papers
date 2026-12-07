module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Torres Ramos, Vihan Lakshman, Chen
   Luo, Todd Treangen, Benjamin Coleman, "AutoCSF: Provably Space-Efficient Indexing of Skewed
   Key-Value Workloads via Filter-Augmented Compressed Static Functions", arXiv:2603.24882,
   https://arxiv.org/abs/2603.24882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# AutoCSF: Core Cost Model and Algorithm Definitions

Core definitions for the formalization of *AutoCSF: Provably Space-Efficient Indexing of Skewed
Key-Value Workloads via Filter-Augmented Compressed Static Functions* (`arXiv:2603.24882`),
built directly on `Cslib.Algorithms.Lean.Huffman` (van Leeuwen's two-queue canonical Huffman
construction) and Mathlib's `Real.logb` and `Nat.clog`.

## Main definitions

* `Papers.arxiv_2603_24882.codeTreeLen`: codeword length of a symbol in a `CodeTree`.
* `Papers.arxiv_2603_24882.huffmanWeightedLen`, `Papers.arxiv_2603_24882.huffmanMaxDepth`:
  weighted path length and maximum depth of the two-queue Huffman tree `huffman f syms`.
* `Papers.arxiv_2603_24882.codebookCost`: canonical Huffman codebook size
  `D_e = n * ⌈log₂ l_max⌉`.
* `Papers.arxiv_2603_24882.csfCost`, `Papers.arxiv_2603_24882.fsfCost`: memory costs `C_CSF`
  and `C_FSF` of standard and filter-augmented compressed static functions (`main.tex:273, 284`).
* `Papers.arxiv_2603_24882.autocsfLowerBound`, `Papers.arxiv_2603_24882.autocsfUpperBound`,
  `Papers.arxiv_2603_24882.autocsfDecision`: AutoCSF lower/upper savings bounds and Algorithm 1
  decision predicate (`main.tex:224-244, 263, 446-447`).
* `Papers.arxiv_2603_24882.autocsfLiteralUpperBound`: literal unnormalized right-hand side of
  Theorem 4.4 (`main.tex:362-363`), used for the formalization-note counterexample.
* `Papers.arxiv_2603_24882.bcsfTotalSpace`, `Papers.arxiv_2603_24882.bcsfReducedObjective`,
  `Papers.arxiv_2603_24882.bcsfOptFpr`, `Papers.arxiv_2603_24882.bcsfAlphaThreshold`:
  Section 3 BCSF warmup quantities (`main.tex:193-201`).
* `Papers.arxiv_2603_24882.fsfQuery`, `Papers.arxiv_2603_24882.falsePositiveCount`:
  exact query semantics and random false-positive count for a filter-augmented CSF.
-/

public section

namespace Papers.arxiv_2603_24882

open Cslib.Algorithms.Lean.Huffman

section HuffmanCost

variable {α : Type}

/-- Codeword length of symbol `v` in a binary `CodeTree α`, or `0` if `v` is not a leaf. -/
def codeTreeLen [DecidableEq α] (T : CodeTree α) (v : α) : ℕ :=
  match T.encodeSym v with
  | some c => c.length
  | none => 0

/-- Weighted external path length `∑ f_i l_i` of the two-queue Huffman tree for `f` on `syms`,
returning `0` when `syms = []`. -/
def huffmanWeightedLen (f : α → ℕ) (syms : List α) : ℕ :=
  match huffman f syms with
  | some T => T.weightedPathLength f
  | none => 0

/-- Maximum codeword length `l_max` of the two-queue Huffman tree for `f` on `syms`,
returning `0` when `syms = []`. -/
def huffmanMaxDepth (f : α → ℕ) (syms : List α) : ℕ :=
  match huffman f syms with
  | some T => T.maxDepth
  | none => 0

/-- Canonical Huffman codebook storage cost `D_e = n * ⌈log₂ l_max⌉` (`main.tex:275, 316`). -/
noncomputable def codebookCost (n lmax : ℕ) : ℝ :=
  (n : ℝ) * (⌈Real.logb 2 (lmax : ℝ)⌉₊ : ℝ)

/-- Memory cost `C_CSF = δ * ∑ f_i l_i + D_V + D_e` of a standard compressed static function
(`main.tex:273`). -/
noncomputable def csfCost (δ D_V : ℝ) (f : α → ℕ) (syms : List α) : ℝ :=
  δ * (huffmanWeightedLen f syms : ℝ) + D_V + codebookCost syms.length (huffmanMaxDepth f syms)

/-- Memory cost `C_FSF = δ * (f'_0 l'_0 + ∑_{i ≥ 1} f_i l'_i) + D_V + D_{e'} + b(ε) (N - f_0)`
of a filter-augmented compressed static function when `f'₀` majority keys pass the filter
(`main.tex:284`). -/
noncomputable def fsfCost [DecidableEq α] (δ D_V bε : ℝ) (f : α → ℕ) (syms : List α)
    (v₀ : α) (f'₀ : ℕ) : ℝ :=
  let f' := Function.update f v₀ f'₀
  δ * (huffmanWeightedLen f' syms : ℝ) + D_V +
    codebookCost syms.length (huffmanMaxDepth f' syms) +
    bε * (((syms.map f).sum : ℝ) - (f v₀ : ℝ))

/-- AutoCSF lower bound on expected bits-per-key space savings (`main.tex:236, 263`):
`α * δ * (1 - ε) - (1 - α) * b - n / N`. -/
noncomputable def autocsfLowerBound (α δ ε b : ℝ) (n N : ℕ) : ℝ :=
  α * δ * (1 - ε) - (1 - α) * b - (n : ℝ) / (N : ℝ)

/-- Normalized AutoCSF upper bound on expected bits-per-key space savings (`main.tex:446-447`):
`2 * δ - (1 / 2) * α * δ * ε + n / N - b * (1 - α)`. -/
noncomputable def autocsfUpperBound (α δ ε b : ℝ) (n N : ℕ) : ℝ :=
  2 * δ - (1 / 2 : ℝ) * α * δ * ε + (n : ℝ) / (N : ℝ) - b * (1 - α)

/-- Literal unnormalized right-hand side written in Theorem 4.4 (`main.tex:362-363`):
`2 * δ - (1 / 2) * α * δ * ε + n / N - b * (N - f_0)`, which omits dividing the filter term
by `N`. -/
noncomputable def autocsfLiteralUpperBound (α δ ε b : ℝ) (n N f₀ : ℕ) : ℝ :=
  2 * δ - (1 / 2 : ℝ) * α * δ * ε + (n : ℝ) / (N : ℝ) - b * ((N : ℝ) - (f₀ : ℝ))

/-- AutoCSF Algorithm 1 decision criterion (`main.tex:236`): recommend filter augmentation iff the
lower bound on expected bits-per-key savings is strictly positive. -/
def autocsfDecision (α δ ε b : ℝ) (n N : ℕ) : Prop :=
  0 < autocsfLowerBound α δ ε b n N

lemma autocsfDecision_iff (α δ ε b : ℝ) (n N : ℕ) :
    autocsfDecision α δ ε b n N ↔ 0 < autocsfLowerBound α δ ε b n N :=
  Iff.rfl

/-- Characterization of `huffmanWeightedLen` when `huffman f syms = some T`. -/
theorem huffmanWeightedLen_eq_of_huffman {f : α → ℕ} {syms : List α} {T : CodeTree α}
    (hT : huffman f syms = some T) :
    huffmanWeightedLen f syms = T.weightedPathLength f := by
  simp [huffmanWeightedLen, hT]

/-- Characterization of `huffmanMaxDepth` when `huffman f syms = some T`. -/
theorem huffmanMaxDepth_eq_of_huffman {f : α → ℕ} {syms : List α} {T : CodeTree α}
    (hT : huffman f syms = some T) :
    huffmanMaxDepth f syms = T.maxDepth := by
  simp [huffmanMaxDepth, hT]

/-- On a `CodeTree` with duplicate-free leaves, `codeTreeLen T v` equals the length of the unique
codeword paired with `v` in `T.codewords`. -/
theorem codeTreeLen_eq_of_mem_codewords [DecidableEq α] {T : CodeTree α}
    (hnodup : T.leaves.Nodup) {v : α} {c : List Bool} (hmem : (v, c) ∈ T.codewords) :
    codeTreeLen T v = c.length := by
  have henc : T.encodeSym v = some c :=
    (CodeTree.encodeSym_eq_some_iff_mem_codewords hnodup).mpr hmem
  simp [codeTreeLen, henc]

/-- For a `CodeTree` with duplicate-free leaves `T.leaves.Perm syms`, `T.weightedPathLength f`
equals `(syms.map fun v ↦ f v * codeTreeLen T v).sum`. -/
theorem weightedPathLength_eq_sum_codeTreeLen [DecidableEq α] {T : CodeTree α} {syms : List α}
    (hnodup : syms.Nodup) (hperm : T.leaves.Perm syms) (f : α → ℕ) :
    T.weightedPathLength f = (syms.map fun v ↦ f v * codeTreeLen T v).sum := by
  have hTnodup : T.leaves.Nodup := hperm.nodup_iff.mpr hnodup
  rw [CodeTree.weightedPathLength_eq_sum_codewords]
  have hmap : (T.codewords.map fun p ↦ p.2.length • f p.1) =
      (T.codewords.map Prod.fst).map fun v ↦ f v * codeTreeLen T v := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, codeTreeLen_eq_of_mem_codewords hTnodup hp,
      mul_comm]
  rw [hmap, CodeTree.map_fst_codewords]
  exact (hperm.map fun v ↦ f v * codeTreeLen T v).sum_eq

/-- Every leaf in a `CodeTree` with at least two leaves has codeword length at least `1`. -/
theorem one_le_codeTreeLen_of_two_le_leaves [DecidableEq α] {T : CodeTree α}
    (h2 : 2 ≤ T.leaves.length) {v : α} (hv : v ∈ T.leaves) :
    1 ≤ codeTreeLen T v := by
  cases T with
  | leaf a => simp at h2
  | branch l r =>
    rcases CodeTree.exists_encodeSym_of_mem_leaves hv with ⟨c, hc⟩
    have hmem : (v, c) ∈ (CodeTree.branch l r).codewords :=
      CodeTree.mem_codewords_of_encodeSym hc
    have hne : c ≠ [] := by
      intro hnil
      subst hnil
      simp [CodeTree.codewords] at hmem
    have hpos : 0 < c.length := List.length_pos_iff.mpr hne
    simpa [codeTreeLen, hc] using Nat.succ_le_of_lt hpos

/-- Every `CodeTree` with at least two leaves has `maxDepth ≥ 1`. -/
theorem one_le_maxDepth_of_two_le_leaves {T : CodeTree α} (h2 : 2 ≤ T.leaves.length) :
    1 ≤ T.maxDepth := by
  cases T with
  | leaf a => simp at h2
  | branch l r =>
    simp only [CodeTree.maxDepth]
    omega

/-- Expressing `codebookCost` via `Nat.clog 2`. -/
theorem codebookCost_eq_clog (n lmax : ℕ) :
    codebookCost n lmax = (n : ℝ) * (Nat.clog 2 lmax : ℝ) := by
  have h : ⌈Real.logb 2 (lmax : ℝ)⌉₊ = Nat.clog 2 lmax := by
    simpa using Real.natCeil_logb_natCast 2 lmax
  simp [codebookCost, h]

/-- For `a ≤ 2 * b`, `Nat.clog 2 a ≤ Nat.clog 2 b + 1`. -/
theorem clog_two_le_succ_of_le_two_mul {a b : ℕ} (hab : a ≤ 2 * b) :
    Nat.clog 2 a ≤ Nat.clog 2 b + 1 := by
  rw [Nat.clog_le_iff_le_pow (by norm_num), pow_succ']
  have hb_le : b ≤ 2 ^ Nat.clog 2 b := Nat.le_pow_clog (by norm_num) b
  exact le_trans hab (Nat.mul_le_mul_left 2 hb_le)

/-- If `l₁ ≤ 2 * l₂`, then `codebookCost n l₁ - codebookCost n l₂ ≤ n`. -/
theorem codebookCost_sub_le_of_le_two_mul (n : ℕ) {l₁ l₂ : ℕ}
    (hle : l₁ ≤ 2 * l₂) :
    codebookCost n l₁ - codebookCost n l₂ ≤ (n : ℝ) := by
  rw [codebookCost_eq_clog n l₁, codebookCost_eq_clog n l₂]
  have hclog : (Nat.clog 2 l₁ : ℝ) ≤ (Nat.clog 2 l₂ : ℝ) + 1 := by
    exact_mod_cast clog_two_le_succ_of_le_two_mul hle
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- Decomposition of `csfCost - fsfCost` into Huffman weighted-length difference, codebook
difference, and filter overhead (`main.tex:295-299`). -/
theorem csfCost_sub_fsfCost [DecidableEq α] (δ D_V bε : ℝ) (f : α → ℕ) (syms : List α)
    (v₀ : α) (f'₀ : ℕ) :
    csfCost δ D_V f syms - fsfCost δ D_V bε f syms v₀ f'₀ =
      δ * ((huffmanWeightedLen f syms : ℝ) -
        (huffmanWeightedLen (Function.update f v₀ f'₀) syms : ℝ)) +
      (codebookCost syms.length (huffmanMaxDepth f syms) -
        codebookCost syms.length (huffmanMaxDepth (Function.update f v₀ f'₀) syms)) -
      bε * (((syms.map f).sum : ℝ) - (f v₀ : ℝ)) := by
  simp only [csfCost, fsfCost]
  ring

/-- Expressing `csfCost` in terms of `huffmanWeightedLen` and `Nat.clog 2` of `huffmanMaxDepth`. -/
theorem csfCost_eq_clog (δ D_V : ℝ) (f : α → ℕ) (syms : List α) :
    csfCost δ D_V f syms =
      δ * (huffmanWeightedLen f syms : ℝ) + D_V +
        (syms.length : ℝ) * (Nat.clog 2 (huffmanMaxDepth f syms) : ℝ) := by
  simp only [csfCost, codebookCost_eq_clog]

/-- Expressing `fsfCost` in terms of `huffmanWeightedLen` and `Nat.clog 2` of `huffmanMaxDepth`. -/
theorem fsfCost_eq_clog [DecidableEq α] (δ D_V bε : ℝ) (f : α → ℕ) (syms : List α)
    (v₀ : α) (f'₀ : ℕ) :
    let f' := Function.update f v₀ f'₀
    fsfCost δ D_V bε f syms v₀ f'₀ =
      δ * (huffmanWeightedLen f' syms : ℝ) + D_V +
        (syms.length : ℝ) * (Nat.clog 2 (huffmanMaxDepth f' syms) : ℝ) +
        bε * (((syms.map f).sum : ℝ) - (f v₀ : ℝ)) := by
  simp only [fsfCost, codebookCost_eq_clog]

/-- Normalized form of `autocsfLowerBound` from raw counts `(f₀, n, N)` with `N ≠ 0`. -/
theorem autocsfLowerBound_eq_div {δ ε b : ℝ} {f₀ n N : ℕ} (hN : (N : ℝ) ≠ 0) :
    (δ * ((f₀ : ℝ) - ε * (f₀ : ℝ)) - (n : ℝ) - b * ((N : ℝ) - (f₀ : ℝ))) / (N : ℝ) =
      autocsfLowerBound ((f₀ : ℝ) / (N : ℝ)) δ ε b n N := by
  unfold autocsfLowerBound
  field_simp [hN]
  ring

/-- `autocsfDecision` holds iff the expected Huffman savings exceed the filter and codebook
overheads. -/
theorem autocsfDecision_pos_iff (α δ ε b : ℝ) (n N : ℕ) :
    autocsfDecision α δ ε b n N ↔ (1 - α) * b + (n : ℝ) / (N : ℝ) < α * δ * (1 - ε) := by
  unfold autocsfDecision autocsfLowerBound
  constructor <;> intro h <;> linarith

/-- Monotonicity of `autocsfLowerBound` with respect to the Algorithm 1 objective
`α * δ * (1 - ε) - (1 - α) * b`. -/
theorem autocsfLowerBound_mono_obj {α δ ε₁ ε₂ b₁ b₂ : ℝ} {n N : ℕ}
    (h : α * δ * (1 - ε₁) - (1 - α) * b₁ ≤ α * δ * (1 - ε₂) - (1 - α) * b₂) :
    autocsfLowerBound α δ ε₁ b₁ n N ≤ autocsfLowerBound α δ ε₂ b₂ n N := by
  unfold autocsfLowerBound
  linarith

/-- Relaxation from the sharper upper bound `2δ - αδε + n/N - b(1 - α)` to
`autocsfUpperBound`. -/
theorem autocsfUpperBound_ge_of_strong {α δ ε b : ℝ} {n N : ℕ}
    (hεα : 0 ≤ α * ε) (hδ : 0 ≤ δ) :
    2 * δ - α * δ * ε + (n : ℝ) / (N : ℝ) - b * (1 - α) ≤
      autocsfUpperBound α δ ε b n N := by
  unfold autocsfUpperBound
  have : 0 ≤ (1 / 2 : ℝ) * (α * ε) * δ := by positivity
  linarith

/-- Exact difference between the upper and lower AutoCSF bounds (`main.tex:458-460`). -/
theorem autocsfUpperBound_sub_autocsfLowerBound (α δ ε b : ℝ) (n N : ℕ) :
    autocsfUpperBound α δ ε b n N - autocsfLowerBound α δ ε b n N =
      (2 * δ + (1 / 2 : ℝ) * α * δ * ε - α * δ) + 2 * ((n : ℝ) / (N : ℝ)) := by
  unfold autocsfUpperBound autocsfLowerBound
  ring

/-- Filter-term cancellation identity for `autocsfLiteralUpperBound` (`main.tex:362-363`). -/
theorem autocsfLiteralUpperBound_add_filter (α δ ε b : ℝ) (n N f₀ : ℕ) :
    autocsfLiteralUpperBound α δ ε b n N f₀ + b * ((N : ℝ) - (f₀ : ℝ)) =
      2 * δ - (1 / 2 : ℝ) * α * δ * ε + (n : ℝ) / (N : ℝ) := by
  unfold autocsfLiteralUpperBound
  ring

end HuffmanCost

section BCSFWarmup

/-- Total memory usage of a Bloom-enhanced CSF in the Section 3 BCSF model (`main.tex:193`):
`C_BF * (1 - α) * K * log₂(1 / ε) + C_CSF * K * ((1 - α) + ε * α)`. -/
noncomputable def bcsfTotalSpace (C_BF C_CSF α K ε : ℝ) : ℝ :=
  C_BF * (1 - α) * K * Real.logb 2 (1 / ε) + C_CSF * K * ((1 - α) + ε * α)

/-- Normalized BCSF objective `((C_BF / C_CSF) * ((1 - α) / α)) * log₂(1 / ε) + ε`
(`main.tex:197`). -/
noncomputable def bcsfReducedObjective (C_BF C_CSF α ε : ℝ) : ℝ :=
  (C_BF / C_CSF) * ((1 - α) / α) * Real.logb 2 (1 / ε) + ε

/-- Optimal BCSF false-positive rate `ε* = (C_BF / C_CSF) * ((1 - α) / α) * log₂(e)`
(`main.tex:199`). -/
noncomputable def bcsfOptFpr (C_BF C_CSF α : ℝ) : ℝ :=
  (C_BF / C_CSF) * ((1 - α) / α) * Real.logb 2 (Real.exp 1)

/-- BCSF majority-fraction threshold `(C_BF * log₂ e) / (C_CSF + C_BF * log₂ e)`
(`main.tex:201`). -/
noncomputable def bcsfAlphaThreshold (C_BF C_CSF : ℝ) : ℝ :=
  (C_BF * Real.logb 2 (Real.exp 1)) / (C_CSF + C_BF * Real.logb 2 (Real.exp 1))

/-- Factorized difference `bcsfTotalSpace - C_CSF * K` in terms of `bcsfReducedObjective`. -/
theorem bcsfTotalSpace_sub_csf {C_BF C_CSF α K ε : ℝ} (hCSF : C_CSF ≠ 0) (hK : K ≠ 0)
    (hα : α ≠ 0) :
    bcsfTotalSpace C_BF C_CSF α K ε - C_CSF * K =
      (C_CSF * K * α) * (bcsfReducedObjective C_BF C_CSF α ε - 1) := by
  unfold bcsfTotalSpace bcsfReducedObjective
  field_simp [hCSF, hK, hα]
  ring

/-- Natural-logarithm expression for `bcsfOptFpr`. -/
theorem bcsfOptFpr_eq_div_log_two (C_BF C_CSF α : ℝ) :
    bcsfOptFpr C_BF C_CSF α = (C_BF / C_CSF) * ((1 - α) / α) / Real.log 2 := by
  unfold bcsfOptFpr
  rw [Real.logb, Real.log_exp]
  ring

/-- Natural-logarithm expression for `bcsfReducedObjective` via `bcsfOptFpr`. -/
theorem bcsfReducedObjective_eq_optFpr (C_BF C_CSF α ε : ℝ) :
    bcsfReducedObjective C_BF C_CSF α ε =
      bcsfOptFpr C_BF C_CSF α * (-Real.log ε) + ε := by
  rw [bcsfOptFpr_eq_div_log_two]
  unfold bcsfReducedObjective
  rw [Real.logb, one_div, Real.log_inv]
  ring

/-- Equivalence between `ε* < 1` and the BCSF majority threshold `α > bcsfAlphaThreshold`
(`main.tex:201`). -/
theorem bcsf_optFpr_lt_one_iff {C_BF C_CSF α : ℝ} (hBF : 0 < C_BF) (hCSF : 0 < C_CSF)
    (hα0 : 0 < α) :
    bcsfOptFpr C_BF C_CSF α < 1 ↔ bcsfAlphaThreshold C_BF C_CSF < α := by
  unfold bcsfOptFpr bcsfAlphaThreshold
  set L := Real.logb 2 (Real.exp 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < L := by
    change 0 < Real.log (Real.exp 1) / Real.log 2
    rw [Real.log_exp]
    positivity
  have hden : 0 < C_CSF + C_BF * L := by positivity
  rw [div_lt_iff₀ hden]
  have h1 : (C_BF / C_CSF) * ((1 - α) / α) * L < 1 ↔ C_BF * L * (1 - α) < C_CSF * α := by
    have hca : 0 < C_CSF * α := by positivity
    have heq : (C_BF / C_CSF) * ((1 - α) / α) * L = (C_BF * L * (1 - α)) / (C_CSF * α) := by
      field_simp [ne_of_gt hCSF, ne_of_gt hα0]
    rw [heq, div_lt_one hca]
  rw [h1]
  constructor <;> intro h <;> linarith

end BCSFWarmup

section FilterSemantics

/-- Query operation of a filter-augmented CSF (`main.tex:150`): if the pre-filter returns `false`,
output the dominant value `v₀`; if it returns `true`, delegate to the backing CSF `csfLookup`. -/
def fsfQuery {K V : Type*} (inFilter : K → Bool) (csfLookup : K → V) (v₀ : V) (k : K) : V :=
  if inFilter k then csfLookup k else v₀

/-- Exactness of a filter-augmented CSF query (`main.tex:150`): if the pre-filter has zero false
negatives on minority keys and the backing CSF returns `kv k` on all filter-positive keys, then
`fsfQuery` recovers `kv k` for every key `k`. -/
theorem fsfQuery_eq {K V : Type*} {kv csfLookup : K → V} {inFilter : K → Bool} {v₀ : V}
    (hNoFN : ∀ k, kv k ≠ v₀ → inFilter k = true)
    (hCSF : ∀ k, inFilter k = true → csfLookup k = kv k) (k : K) :
    fsfQuery inFilter csfLookup v₀ k = kv k := by
  unfold fsfQuery
  cases h : inFilter k
  · by_contra hne
    have ht := hNoFN k (Ne.symm hne)
    rw [h] at ht
    cases ht
  · exact hCSF k h

/-- Number `f'₀(ω)` of majority keys (`kv k = v₀`) that erroneously trigger a positive response
from a randomized pre-filter `inFilter ω` (`main.tex:286, 329`). -/
def falsePositiveCount {K V Ω : Type*} [Fintype K] [DecidableEq V]
    (kv : K → V) (v₀ : V) (inFilter : Ω → K → Bool) (ω : Ω) : ℕ :=
  (Finset.univ.filter fun k ↦ kv k = v₀ ∧ inFilter ω k = true).card

/-- The number of majority false positives never exceeds the total majority frequency `f₀`. -/
theorem falsePositiveCount_le {K V Ω : Type*} [Fintype K] [DecidableEq V]
    (kv : K → V) (v₀ : V) (inFilter : Ω → K → Bool) (ω : Ω) :
    falsePositiveCount kv v₀ inFilter ω ≤ (Finset.univ.filter fun k ↦ kv k = v₀).card := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.1

/-- Indicator-sum representation of `falsePositiveCount` over majority keys. -/
theorem falsePositiveCount_eq_sum_indicator {K V Ω : Type*} [Fintype K] [DecidableEq V]
    (kv : K → V) (v₀ : V) (inFilter : Ω → K → Bool) (ω : Ω) :
    falsePositiveCount kv v₀ inFilter ω =
      ∑ k ∈ Finset.univ.filter (fun k ↦ kv k = v₀),
        ({ω' | inFilter ω' k = true}).indicator (fun _ ↦ (1 : ℕ)) ω := by
  unfold falsePositiveCount
  have hfilt : (Finset.univ.filter fun k ↦ kv k = v₀ ∧ inFilter ω k = true) =
      (Finset.univ.filter fun k ↦ kv k = v₀).filter fun k ↦ inFilter ω k = true := by
    ext k; simp
  rw [hfilt, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : inFilter ω k = true <;> simp [h]

/-- Real-valued indicator-sum representation of `falsePositiveCount` over majority keys. -/
theorem falsePositiveCount_cast_eq_sum_indicator {K V Ω : Type*} [Fintype K] [DecidableEq V]
    (kv : K → V) (v₀ : V) (inFilter : Ω → K → Bool) (ω : Ω) :
    (falsePositiveCount kv v₀ inFilter ω : ℝ) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ kv k = v₀),
        ({ω' | inFilter ω' k = true}).indicator (fun _ ↦ (1 : ℝ)) ω := by
  rw [falsePositiveCount_eq_sum_indicator, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : inFilter ω k = true <;> simp [h]

end FilterSemantics

end Papers.arxiv_2603_24882
