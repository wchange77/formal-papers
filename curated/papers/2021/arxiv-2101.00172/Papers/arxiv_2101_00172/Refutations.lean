module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Szelogowski, "Chunk List: Concurrent
   Data Structures", arXiv:2101.00172, https://arxiv.org/abs/2101.00172. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Sort.LowerBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2101_00172.Complexity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

/-!
# Chunk List: Formal Refutations and Lower Bounds

Provides `0`-`sorry`, standard-Lean-axioms disproofs of every mathematically false algorithmic,
concurrency, and asymptotic complexity claim in `arXiv:2101.00172` (Sections 1.2, 2.1, 2.3.1,
2.4.1–2.4.4, 3.1–3.2, and Appendix).

## Main results

* `refute_getRec_logical_index`, `refute_getRec_total_below_size`: counterexamples to the
  recursive `get(index + 1)` fallback of Section 2.3.1 (lines 187–210), showing duplicate
  returns, unreachable trailing elements, and out-of-range failure at `index = 0 < size`.
* `refute_add_worstCase_isBigO_log`: disproves worst-case `O(log C)` for `add` (Section 2.4.1,
  line 263; Table 3.1, line 399; contradicts Appendix, line 455).
* `refute_binarySearch_unsorted_chunk`: disproves correctness of `BinarySearch`-based `remove`
  on unsorted chunks (Section 1.2, line 88 vs. Section 2.4.2, line 306).
* `refute_concurrentRemove_single_deletion`: witnesses multi-deletion under unsynchronized
  `Parallel.ForEach` + `state.Break()` in `remove` (Section 2.4.2, lines 294, 301–313).
* `chunkProbe_lowerBound`, `refute_remove_parallel_isBigO_logC_logN`,
  `refute_remove_seq_isBigO_logC_logN`: `Cslib.FreeM` adversary lower bound `≥ C` chunk probes
  and asymptotic refutations of `O((log C * log N) / P)` and `O(log C * log N)` for `remove`
  (Section 2.4.2, line 296; Table 3.1, line 400; Appendix, line 456).
* `refute_removeAll_parallel_isBigO_logC_N`, `refute_removeAll_seq_isBigO_logC_N`: disproves
  `O((log C * N) / P)` and `O(log C * N)` for `removeAll` (Table 3.1, line 401; Appendix,
  line 457).
* `singleTarget_contains_avg_sum`, `refute_contains_avg_isBigO_logC_logN`: exact uniform
  average-case linear-search cost `(C * N + 1) / 2` and disproof of `O((log C * log N) / P)`
  for `contains` (Section 2.4.3, line 337; Table 3.2, line 415; Appendix, line 464).
* `refute_sortM_isBigO_CN_logN`, `refute_sortM_isBigO_CN2`,
  `refute_anyComparisonSort_isBigO_CN_logN`: disproves both `O(C * N * log N)` and `O(C * N^2)`
  for `sort` via the quadratic reflow loop AND disproves `O(C * N * log N)` for ANY comparison
  sort via `Cslib.Query.IsSort.lowerBound_infinite` (Section 2.4.4; Table 3.2, line 418;
  Appendix, line 467).
* `refute_sqrt_chunking_isBigO_log`, `refute_sqrt_chunking_sum_isBigO_log`: disproves the
  claim that square-root chunking yields `O(log n)` complexity (Section 2.1, line 110).
-/

public section

namespace Papers.arxiv_2101_00172

open Asymptotics Filter
open Cslib (FreeM)
open Cslib.Algorithms.Lean (TimeM)
open Cslib.Query (IsSort LEQuery UpperBound LowerBound)

/-! ### Elementary Asymptotic Separation Lemmas -/

/-- Elementary bound `Real.log x ≤ 2 * Real.sqrt x` for all `x ≥ 1`. -/
theorem real_log_le_two_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    norm_num
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs_pos
  linarith

/-- Elementary bound `Real.log x ≤ 4 * Real.sqrt (Real.sqrt x)` for all `x ≥ 1`. -/
theorem real_log_le_four_mul_fourth_root {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hs_ge : 1 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    norm_num
  have h2 := real_log_le_two_mul_sqrt hs_ge
  linarith

/-- Linear growth is not `O(log n)`. -/
theorem not_id_isBigO_log :
    ¬ ((fun n : ℕ ↦ (n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) := by
  intro hbig
  rw [isBigO_iff] at hbig
  rcases hbig with ⟨c, hfc⟩
  rw [eventually_atTop] at hfc
  rcases hfc with ⟨N₀, hN₀⟩
  set K : ℕ := Nat.ceil (max 0 (2 * c)) + 1
  set n : ℕ := max (max 1 N₀) (K ^ 2)
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) (le_max_left _ _)
  have hnN0 : N₀ ≤ n := le_trans (le_max_right 1 N₀) (le_max_left _ _)
  have hnK : K ^ 2 ≤ n := le_max_right _ _
  have hbound := hN₀ n hnN0
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_real
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n), Real.norm_eq_abs,
    abs_of_nonneg hlog_nn] at hbound
  have hlog_le := real_log_le_two_mul_sqrt hn_real
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg K) (Nat.cast_nonneg n)]
    exact_mod_cast hnK
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hK_gt : 2 * c < (K : ℝ) := by
    have h1 : max 0 (2 * c) ≤ (Nat.ceil (max 0 (2 * c)) : ℝ) := Nat.le_ceil _
    have h2 : 2 * c ≤ max 0 (2 * c) := le_max_right _ _
    have hK_eq : (K : ℝ) = (Nat.ceil (max 0 (2 * c)) : ℝ) + 1 := by simp [K]
    linarith
  have hsq_eq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hle_c : (n : ℝ) ≤ (max 0 (2 * c)) * Real.sqrt (n : ℝ) := by
    by_cases hc : 0 ≤ c
    · have : c * Real.log (n : ℝ) ≤ c * (2 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le hc
      have hmax : 2 * c ≤ max 0 (2 * c) := le_max_right _ _
      nlinarith
    · have hc' : c * Real.log (n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) hlog_nn
      have : (0 : ℝ) ≤ max 0 (2 * c) * Real.sqrt (n : ℝ) :=
        mul_nonneg (le_max_left _ _) (le_of_lt hsqrt_pos)
      linarith
  have hlt : max 0 (2 * c) < (K : ℝ) := by
    have h1 : max 0 (2 * c) ≤ (Nat.ceil (max 0 (2 * c)) : ℝ) := Nat.le_ceil _
    have hK_eq : (K : ℝ) = (Nat.ceil (max 0 (2 * c)) : ℝ) + 1 := by simp [K]
    linarith
  nlinarith

/-- Square-root growth `√n` is not `O(log n)` (used to refute Section 2.1, line 110). -/
theorem not_sqrt_isBigO_log :
    ¬ ((fun n : ℕ ↦ Real.sqrt (n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) := by
  intro hbig
  rw [isBigO_iff] at hbig
  rcases hbig with ⟨c, hfc⟩
  rw [eventually_atTop] at hfc
  rcases hfc with ⟨N₀, hN₀⟩
  set K : ℕ := Nat.ceil (max 0 (4 * c)) + 1
  set n : ℕ := max (max 1 N₀) (K ^ 4)
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) (le_max_left _ _)
  have hnN0 : N₀ ≤ n := le_trans (le_max_right 1 N₀) (le_max_left _ _)
  have hnK : K ^ 4 ≤ n := le_max_right _ _
  have hbound := hN₀ n hnN0
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_real
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg hlog_nn] at hbound
  have hlog_le := real_log_le_four_mul_fourth_root hn_real
  set r : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hrr : r * r = Real.sqrt (n : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hK2_le : ((K ^ 2 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have h4 : (K ^ 2) ^ 2 = K ^ 4 := by ring
    have : ((K ^ 2 : ℕ) : ℝ) ^ 2 = ((K ^ 4 : ℕ) : ℝ) := by
      rw [← Nat.cast_pow, h4]
    rw [this]
    exact_mod_cast hnK
  have hK_le_r : (K : ℝ) ≤ r := by
    rw [Real.le_sqrt (Nat.cast_nonneg K) (Real.sqrt_nonneg _)]
    simpa [Nat.cast_pow] using hK2_le
  have hlt : max 0 (4 * c) < (K : ℝ) := by
    have h1 : max 0 (4 * c) ≤ (Nat.ceil (max 0 (4 * c)) : ℝ) := Nat.le_ceil _
    have hK_eq : (K : ℝ) = (Nat.ceil (max 0 (4 * c)) : ℝ) + 1 := by simp [K]
    linarith
  have hle_max : Real.sqrt (n : ℝ) ≤ max 0 (4 * c) * r := by
    by_cases hc : 0 ≤ c
    · have : c * Real.log (n : ℝ) ≤ c * (4 * r) := mul_le_mul_of_nonneg_left hlog_le hc
      have hmax : 4 * c ≤ max 0 (4 * c) := le_max_right _ _
      nlinarith
    · have hc' : c * Real.log (n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) hlog_nn
      have : (0 : ℝ) ≤ max 0 (4 * c) * r := mul_nonneg (le_max_left _ _) (le_of_lt hr_pos)
      linarith
  nlinarith

private theorem not_linear_isBigO_const_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ¬ ((fun n : ℕ ↦ a * (n : ℝ)) =O[atTop] (fun n : ℕ ↦ b * Real.log (n : ℝ))) := by
  intro hbig
  apply not_id_isBigO_log
  rw [isBigO_iff] at hbig ⊢
  rcases hbig with ⟨c, hfc⟩
  refine ⟨(|c| * b) / a, ?_⟩
  filter_upwards [hfc, eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with n hbn hn1
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_real
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hbn
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n), Real.norm_eq_abs,
    abs_of_nonneg hlog_nn]
  have hc_le : c * (b * Real.log (n : ℝ)) ≤ |c| * b * Real.log (n : ℝ) := by
    have : c ≤ |c| := le_abs_self c
    have hbr : 0 ≤ b * Real.log (n : ℝ) := mul_nonneg hb hlog_nn
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

private theorem not_isBigO_of_lower_linear {f : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hlow : ∀ᶠ n : ℕ in atTop, a * (n : ℝ) ≤ f n) :
    ¬ (f =O[atTop] (fun n : ℕ ↦ b * Real.log (n : ℝ))) := by
  intro hbig
  apply not_linear_isBigO_const_mul_log ha hb
  rw [isBigO_iff] at hbig ⊢
  rcases hbig with ⟨c, hfc⟩
  refine ⟨c, ?_⟩
  filter_upwards [hfc, hlow] with n hbn hln
  have hann : 0 ≤ a * (n : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hann]
  rw [Real.norm_eq_abs, abs_of_nonneg (hann.trans hln)] at hbn
  exact hln.trans hbn

/-! ### Refutation 1: Recursive `get(index + 1)` Bug (Section 2.3.1, lines 187–210) -/

/-- Counterexample to Section 2.3.1 (lines 187–210): after removing an element from chunk 0,
the recursive `get(index + 1)` algorithm duplicates element `30` across indices `2` and `3`,
disagrees with `getList[3]? = some 40`, and makes trailing element `50 ∈ getList` completely
unreachable — whereas repaired `getLogical` matches `getList[i]?` everywhere. -/
theorem refute_getRec_logical_index :
    ∃ cl : ChunkList ℕ,
      cl.WellFormed ∧
        cl.size = 5 ∧
        cl.getList = [10, 20, 30, 40, 50] ∧
        cl.getRec 2 = some 30 ∧
        cl.getRec 3 = some 30 ∧
        cl.getRec 3 ≠ cl.getList[3]? ∧
        (∀ i : ℕ, cl.getRec i ≠ some 50) ∧
        (∀ i : ℕ, cl.getLogical i = cl.getList[i]?) := by
  let cl : ChunkList ℕ := ⟨[[10, 20], [30, 40, 50]], 3⟩
  have hw : cl.WellFormed := by
    rw [ChunkList.wellFormed_iff]
    refine ⟨show 0 < 3 by omega, fun c hc ↦ ?_⟩
    simp only [cl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [cl]
  have hlist : cl.getList = [10, 20, 30, 40, 50] := by
    rw [ChunkList.getList_eq_flatten]
    rfl
  have hsize : cl.size = 5 := by
    rw [ChunkList.size_eq_length_getList, hlist]
    rfl
  have hd0 : cl.getDirect 0 = some 10 := by rw [ChunkList.getDirect_eq]; decide
  have hd1 : cl.getDirect 1 = some 20 := by rw [ChunkList.getDirect_eq]; decide
  have hd2 : cl.getDirect 2 = none := by rw [ChunkList.getDirect_eq]; decide
  have hd3 : cl.getDirect 3 = some 30 := by rw [ChunkList.getDirect_eq]; decide
  have hd4 : cl.getDirect 4 = some 40 := by rw [ChunkList.getDirect_eq]; decide
  have hr0 : cl.getRec 0 = some 10 := by
    rw [ChunkList.getRec_eq_ret, ChunkList.getRecM_of_some cl (by omega) hd0]; simp
  have hr1 : cl.getRec 1 = some 20 := by
    rw [ChunkList.getRec_eq_ret, ChunkList.getRecM_of_some cl (by omega) hd1]; simp
  have hr3 : cl.getRec 3 = some 30 := by
    rw [ChunkList.getRec_eq_ret, ChunkList.getRecM_of_some cl (by omega) hd3]; simp
  have hr2 : cl.getRec 2 = some 30 := by
    rw [ChunkList.getRec_eq_ret, ChunkList.getRecM_of_none cl (by omega) hd2]
    simpa [← ChunkList.getRec_eq_ret] using hr3
  have hr4 : cl.getRec 4 = some 40 := by
    rw [ChunkList.getRec_eq_ret, ChunkList.getRecM_of_some cl (by omega) hd4]; simp
  refine ⟨cl, hw, hsize, hlist, hr2, hr3, ?_, ?_, ChunkList.getLogical_eq_getList cl⟩
  · rw [hr3, hlist]
    decide
  · intro i
    match i with
    | 0 => rw [hr0]; decide
    | 1 => rw [hr1]; decide
    | 2 => rw [hr2]; decide
    | 3 => rw [hr3]; decide
    | 4 => rw [hr4]; decide
    | n + 5 =>
      rw [ChunkList.getRec_eq_ret, ChunkList.getRecM_of_le cl (by omega)]
      simp

/-- Counterexample to totality of Section 2.3.1's recursive `get(index)` on `0 ≤ index < size`:
when chunk 0 is emptied by removals (`chunks = [[], [30, 40]]`, `chunkSize = 3`), `0 < cl.size`
holds yet `cl.getRec 0 = none` (throws `ArgumentOutOfRangeException`), whereas
`cl.getLogical 0 = some 30`. -/
theorem refute_getRec_total_below_size :
    ∃ cl : ChunkList ℕ,
      cl.WellFormed ∧
        cl.size = 2 ∧
        0 < cl.size ∧
        cl.getRec 0 = none ∧
        cl.getLogical 0 = some 30 := by
  let cl : ChunkList ℕ := ⟨[[], [30, 40]], 3⟩
  have hw : cl.WellFormed := by
    rw [ChunkList.wellFormed_iff]
    refine ⟨show 0 < 3 by omega, fun c hc ↦ ?_⟩
    simp only [cl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [cl]
  have hsize : cl.size = 2 := by
    rw [ChunkList.size_eq_length_getList, ChunkList.getList_eq_flatten]
    rfl
  have hd0 : cl.getDirect 0 = none := by rw [ChunkList.getDirect_eq]; decide
  have hd1 : cl.getDirect 1 = none := by rw [ChunkList.getDirect_eq]; decide
  have hr2 : cl.getRec 2 = none := by
    rw [ChunkList.getRec_eq_ret, ChunkList.getRecM_of_le cl (by omega)]; simp
  have hr1 : cl.getRec 1 = none := by
    rw [ChunkList.getRec_eq_ret, ChunkList.getRecM_of_none cl (by omega) hd1]
    simpa [← ChunkList.getRec_eq_ret] using hr2
  have hr0 : cl.getRec 0 = none := by
    rw [ChunkList.getRec_eq_ret, ChunkList.getRecM_of_none cl (by omega) hd0]
    simpa [← ChunkList.getRec_eq_ret] using hr1
  refine ⟨cl, hw, hsize, by omega, hr0, ?_⟩
  rw [ChunkList.getLogical_eq_getList, ChunkList.getList_eq_flatten]
  rfl

/-! ### Refutation 2: `Add` Worst-Case `O(log C)` (Section 2.4.1, line 263; Table 3.1, line 399) -/

/-- Disproof of worst-case `O(log C)` for `add` (Section 2.4.1, line 263; Table 3.1, line 399;
resolving the paper's internal contradiction with Appendix, line 455 `O(C)`): on `C` full chunks
of size `N > 0`, `addM` performs `C + 1` steps, which is not `O(log C)`. -/
theorem refute_add_worstCase_isBigO_log {N : ℕ} (hN : 0 < N) :
    ¬ ((fun C : ℕ ↦ (((ChunkList.replicateFull N C (0 : ℕ)).addM 0).time : ℝ)) =O[atTop]
      (fun C : ℕ ↦ Real.log (C : ℝ))) := by
  have h := not_isBigO_of_lower_linear
    (f := fun C : ℕ ↦ (((ChunkList.replicateFull N C (0 : ℕ)).addM 0).time : ℝ))
    (a := 1) (b := 1) (by norm_num) (by norm_num) (Eventually.of_forall fun C ↦ by
      have ht := ChunkList.time_addM_of_uniformFull
        (ChunkList.uniformFull_replicateFull hN C (0 : ℕ)) 0
      simp only [ChunkList.numChunks_replicateFull] at ht
      rw [ht]
      push_cast
      linarith)
  simpa using h

/-! ### Refutation 3: `BinarySearch`-Based `remove` Fails on Unsorted Chunks (Sections 1.2 & 2.4.2)
-/

/-- Counterexample to Section 1.2 (line 88: "Benefits shine especially when a list is unsorted:
Fast removal") combined with Section 2.4.2 (line 306: `currentList.BinarySearch(t)`): on a
well-formed, packed, uniform-full unsorted Chunk List containing `1`, `chunkBinarySearch` fails
to locate `1` and `removeSeq 1` leaves the Chunk List unchanged. -/
theorem refute_binarySearch_unsorted_chunk :
    ∃ cl : ChunkList ℕ,
      cl.WellFormed ∧ cl.Packed ∧ cl.UniformFull ∧
        1 ∈ cl.getList ∧
        ChunkList.chunkBinarySearch [2, 1, 3] 1 = none ∧
        cl.removeSeq 1 = cl := by
  let cl : ChunkList ℕ := ⟨[[2, 1, 3], [5, 4, 6]], 3⟩
  have hu : cl.UniformFull := by
    rw [ChunkList.uniformFull_iff]
    refine ⟨show 0 < 3 by omega, fun c hc ↦ ?_⟩
    simp only [cl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [cl]
  have hbs1 : ChunkList.chunkBinarySearch [2, 1, 3] 1 = none := by
    rw [ChunkList.chunkBinarySearch_eq]
    have hlt1 : ChunkList.chunkLtTarget [2, 1, 3] 1 1 = false := by
      rw [ChunkList.chunkLtTarget_of_lt _ _ (by decide)]; decide
    have hlt0 : ChunkList.chunkLtTarget [2, 1, 3] 1 0 = false := by
      rw [ChunkList.chunkLtTarget_of_lt _ _ (by decide)]; decide
    have hlb : Cslib.Algorithms.Lean.lowerBound (ChunkList.chunkLtTarget [2, 1, 3] 1) 0 3 = 0 := by
      rw [Cslib.Algorithms.Lean.lowerBound, dite_eq_left (by omega)]
      simp only [show (0 + 3) / 2 = 1 by rfl, hlt1, Bool.false_eq_true, ite_false]
      rw [Cslib.Algorithms.Lean.lowerBound, dite_eq_left (by omega)]
      simp only [show (0 + 1) / 2 = 0 by rfl, hlt0, Bool.false_eq_true, ite_false]
      rw [Cslib.Algorithms.Lean.lowerBound, dite_eq_right (by omega)]
    dsimp only
    rw [show ([2, 1, 3] : List ℕ).length = 3 by rfl, hlb]
    decide
  have hbs2 : ChunkList.chunkBinarySearch [5, 4, 6] 1 = none := by
    rw [ChunkList.chunkBinarySearch_eq]
    have hlt1 : ChunkList.chunkLtTarget [5, 4, 6] 1 1 = false := by
      rw [ChunkList.chunkLtTarget_of_lt _ _ (by decide)]; decide
    have hlt0 : ChunkList.chunkLtTarget [5, 4, 6] 1 0 = false := by
      rw [ChunkList.chunkLtTarget_of_lt _ _ (by decide)]; decide
    have hlb : Cslib.Algorithms.Lean.lowerBound (ChunkList.chunkLtTarget [5, 4, 6] 1) 0 3 = 0 := by
      rw [Cslib.Algorithms.Lean.lowerBound, dite_eq_left (by omega)]
      simp only [show (0 + 3) / 2 = 1 by rfl, hlt1, Bool.false_eq_true, ite_false]
      rw [Cslib.Algorithms.Lean.lowerBound, dite_eq_left (by omega)]
      simp only [show (0 + 1) / 2 = 0 by rfl, hlt0, Bool.false_eq_true, ite_false]
      rw [Cslib.Algorithms.Lean.lowerBound, dite_eq_right (by omega)]
    dsimp only
    rw [show ([5, 4, 6] : List ℕ).length = 3 by rfl, hlb]
    decide
  refine ⟨cl, hu.wellFormed, hu.packed, hu, ?_, hbs1, ?_⟩
  · rw [ChunkList.getList_eq_flatten]
    decide
  · ext1
    · rw [ChunkList.chunks_removeSeq]
      change ChunkList.removeSeqChunks 1 [[2, 1, 3], [5, 4, 6]] = [[2, 1, 3], [5, 4, 6]]
      rw [ChunkList.removeSeqChunks_cons, hbs1, ChunkList.removeSeqChunks_cons, hbs2,
        ChunkList.removeSeqChunks_nil]
    · simp

/-! ### Refutation 4: Unsynchronized `Parallel.ForEach` + `state.Break()` Race (Section 2.4.2) -/

/-- Counterexample to single-occurrence removal in Section 2.4.2 (lines 294, 301–313): on a
`UniformFull` and `ChunkSorted` Chunk List where `2` appears in two distinct chunks, concurrent
execution without cross-thread mutual exclusion admits a valid `ConcurrentRemoveOutcome` that
removes TWO occurrences (`cl'.size + 2 = cl.size`). -/
theorem refute_concurrentRemove_single_deletion :
    ∃ cl cl' : ChunkList ℕ,
      cl.WellFormed ∧ cl.UniformFull ∧ cl.ChunkSorted ∧
        ChunkList.ConcurrentRemoveOutcome cl 2 cl' ∧
        cl'.size + 2 = cl.size := by
  let cl : ChunkList ℕ := ⟨[[1, 2, 3], [2, 4, 5]], 3⟩
  let cl' : ChunkList ℕ := ⟨[[1, 3], [4, 5]], 3⟩
  have hu : cl.UniformFull := by
    rw [ChunkList.uniformFull_iff]
    refine ⟨show 0 < 3 by omega, fun c hc ↦ ?_⟩
    simp only [cl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [cl]
  have hs : cl.ChunkSorted := by
    rw [ChunkList.chunkSorted_iff]
    intro c hc
    simp only [cl, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  have hbs0 : ChunkList.chunkBinarySearch [1, 2, 3] 2 = some 1 := by
    rw [ChunkList.chunkBinarySearch_eq]
    have hlt1 : ChunkList.chunkLtTarget [1, 2, 3] 2 1 = false := by
      rw [ChunkList.chunkLtTarget_of_lt _ _ (by decide)]; decide
    have hlt0 : ChunkList.chunkLtTarget [1, 2, 3] 2 0 = true := by
      rw [ChunkList.chunkLtTarget_of_lt _ _ (by decide)]; decide
    have hlb : Cslib.Algorithms.Lean.lowerBound (ChunkList.chunkLtTarget [1, 2, 3] 2) 0 3 = 1 := by
      rw [Cslib.Algorithms.Lean.lowerBound, dite_eq_left (by omega)]
      simp only [show (0 + 3) / 2 = 1 by rfl, hlt1, Bool.false_eq_true, ite_false]
      rw [Cslib.Algorithms.Lean.lowerBound, dite_eq_left (by omega)]
      simp only [show (0 + 1) / 2 = 0 by rfl, hlt0, ite_true]
      rw [Cslib.Algorithms.Lean.lowerBound, dite_eq_right (by omega)]
    dsimp only
    rw [show ([1, 2, 3] : List ℕ).length = 3 by rfl, hlb]
    decide
  have hbs1 : ChunkList.chunkBinarySearch [2, 4, 5] 2 = some 0 := by
    rw [ChunkList.chunkBinarySearch_eq]
    have hlt1 : ChunkList.chunkLtTarget [2, 4, 5] 2 1 = false := by
      rw [ChunkList.chunkLtTarget_of_lt _ _ (by decide)]; decide
    have hlt0 : ChunkList.chunkLtTarget [2, 4, 5] 2 0 = false := by
      rw [ChunkList.chunkLtTarget_of_lt _ _ (by decide)]; decide
    have hlb : Cslib.Algorithms.Lean.lowerBound (ChunkList.chunkLtTarget [2, 4, 5] 2) 0 3 = 0 := by
      rw [Cslib.Algorithms.Lean.lowerBound, dite_eq_left (by omega)]
      simp only [show (0 + 3) / 2 = 1 by rfl, hlt1, Bool.false_eq_true, ite_false]
      rw [Cslib.Algorithms.Lean.lowerBound, dite_eq_left (by omega)]
      simp only [show (0 + 1) / 2 = 0 by rfl, hlt0, Bool.false_eq_true, ite_false]
      rw [Cslib.Algorithms.Lean.lowerBound, dite_eq_right (by omega)]
    dsimp only
    rw [show ([2, 4, 5] : List ℕ).length = 3 by rfl, hlb]
    decide
  refine ⟨cl, cl', hu.wellFormed, hu, hs, ?_, ?_⟩
  · rw [ChunkList.concurrentRemoveOutcome_iff]
    refine ⟨rfl, rfl, [true, true], rfl, fun i hi ↦ ?_, fun _ ↦ by simp⟩
    match i with
    | 0 =>
      refine ⟨fun _ ↦ ⟨1, hbs0, rfl⟩, fun h ↦ by simp at h⟩
    | 1 =>
      refine ⟨fun _ ↦ ⟨0, hbs1, rfl⟩, fun h ↦ by simp at h⟩
    | n + 2 => simp [cl] at hi
  · rw [ChunkList.size_eq_length_getList, ChunkList.size_eq_length_getList,
      ChunkList.getList_eq_flatten, ChunkList.getList_eq_flatten]
    rfl

/-! ### Refutation 5: `Remove` Query Lower Bound and `O(log C * log N)` Disproof (Section 2.4.2,
Table 3.1, Appendix) -/

private def queriedChunks {β : Type} (oracle : {ι : Type} → ChunkProbeQuery ι → ι) :
    FreeM ChunkProbeQuery β → Finset ℕ
  | .pure _ => ∅
  | .liftBind (.probeChunk j) cont =>
    insert j (queriedChunks oracle (cont (oracle (.probeChunk j))))

private theorem card_queriedChunks_le {β : Type}
    (oracle : {ι : Type} → ChunkProbeQuery ι → ι) :
    ∀ p : FreeM ChunkProbeQuery β,
      (queriedChunks oracle p).card ≤ p.countQueries oracle
  | .pure _ => by simp [queriedChunks]
  | .liftBind (.probeChunk j) cont => by
    simp only [queriedChunks]
    have hstep : (FreeM.liftBind (ChunkProbeQuery.probeChunk j) cont).countQueries oracle =
        1 + (cont (oracle (.probeChunk j))).countQueries oracle := by
      change (FreeM.lift (ChunkProbeQuery.probeChunk j) >>= cont).countQueries oracle = _
      simp
    rw [hstep]
    have h1 := Finset.card_insert_le j (queriedChunks oracle (cont (oracle (.probeChunk j))))
    have h2 := card_queriedChunks_le oracle (cont (oracle (.probeChunk j)))
    omega

private theorem eval_eq_of_agree_on_queriedChunks {β : Type}
    (o₁ o₂ : {ι : Type} → ChunkProbeQuery ι → ι) :
    ∀ p : FreeM ChunkProbeQuery β,
      (∀ j ∈ queriedChunks o₁ p, o₁ (.probeChunk j) = o₂ (.probeChunk j)) →
      p.eval o₁ = p.eval o₂
  | .pure a, _ => by simp
  | .liftBind (.probeChunk j) cont, hagree => by
    have hj : o₁ (.probeChunk j) = o₂ (.probeChunk j) :=
      hagree j (Finset.mem_insert_self j _)
    have h1 : (FreeM.liftBind (ChunkProbeQuery.probeChunk j) cont).eval o₁ =
        (cont (o₁ (.probeChunk j))).eval o₁ := by
      change (FreeM.lift (ChunkProbeQuery.probeChunk j) >>= cont).eval o₁ = _
      simp
    have h2 : (FreeM.liftBind (ChunkProbeQuery.probeChunk j) cont).eval o₂ =
        (cont (o₂ (.probeChunk j))).eval o₂ := by
      change (FreeM.lift (ChunkProbeQuery.probeChunk j) >>= cont).eval o₂ = _
      simp
    rw [h1, h2, ← hj]
    exact eval_eq_of_agree_on_queriedChunks o₁ o₂ (cont (o₁ (.probeChunk j)))
      fun k hk ↦ hagree k (Finset.mem_insert_of_mem hk)

/-- Universal adversary lower bound (`Cslib.FreeM`): any deterministic algorithm deciding
membership across `C` independently sorted chunks MUST probe at least `C` chunks on the
all-absent instance. -/
theorem chunkProbe_lowerBound (C : ℕ) {alg : FreeM ChunkProbeQuery Bool}
    (hdec : DecidesChunkMembership C alg) :
    C ≤ alg.countQueries (ChunkProbeQuery.oracleOf (fun _ ↦ false)) := by
  rw [decidesChunkMembership_iff] at hdec
  by_contra hlt
  have hlt' : alg.countQueries (ChunkProbeQuery.oracleOf (fun _ ↦ false)) < C :=
    Nat.lt_of_not_ge hlt
  let o0 : {ι : Type} → ChunkProbeQuery ι → ι := ChunkProbeQuery.oracleOf (fun _ ↦ false)
  have hcard : (queriedChunks o0 alg).card < (Finset.range C).card := by
    rw [Finset.card_range]
    exact Nat.lt_of_le_of_lt (card_queriedChunks_le o0 alg) hlt'
  have hnot_sub : ¬ Finset.range C ⊆ queriedChunks o0 alg := fun hsub ↦
    not_lt_of_ge (Finset.card_le_card hsub) hcard
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨j₀, hj₀_range, hj₀_not⟩
  rw [Finset.mem_range] at hj₀_range
  let f1 : ℕ → Bool := fun j ↦ decide (j = j₀)
  have hagree : ∀ j ∈ queriedChunks o0 alg,
      o0 (.probeChunk j) = ChunkProbeQuery.oracleOf f1 (.probeChunk j) := by
    intro j hj
    have hne : j ≠ j₀ := fun h ↦ hj₀_not (h ▸ hj)
    simp [o0, f1, hne]
  have heval_eq : alg.eval o0 = alg.eval (ChunkProbeQuery.oracleOf f1) :=
    eval_eq_of_agree_on_queriedChunks o0 (ChunkProbeQuery.oracleOf f1) alg hagree
  have htrue : alg.eval (ChunkProbeQuery.oracleOf f1) = true :=
    (hdec f1).mpr ⟨j₀, hj₀_range, by simp [f1]⟩
  have hfalse : alg.eval o0 ≠ true := by
    intro ht
    obtain ⟨j, _, hf⟩ := (hdec (fun _ ↦ false)).mp ht
    cases hf
  exact hfalse (heval_eq.trans htrue)

/-- Disproof of parallel `O((log C * log N) / P)` for `remove` (Section 2.4.2, line 296;
Table 3.1, line 400; Appendix, line 456): even at unit cost per chunk, probing `C` chunks across
`P ≥ 1` processors takes `⌈C / P⌉ = Ω(C / P)` rounds, which is not `O((log C * log N) / P)`. -/
theorem refute_remove_parallel_isBigO_logC_logN {N P : ℕ} (hN : 1 ≤ N) (hP : 0 < P) :
    ¬ ((fun C : ℕ ↦ (chunkParallelMakespan P C (Nat.log 2 N + 1) : ℝ)) =O[atTop]
      (fun C : ℕ ↦ (Real.log (C : ℝ) * Real.log (N : ℝ)) / (P : ℝ))) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hrewrite : (fun C : ℕ ↦ (Real.log (C : ℝ) * Real.log (N : ℝ)) / (P : ℝ)) =
      (fun C : ℕ ↦ (Real.log (N : ℝ) / (P : ℝ)) * Real.log (C : ℝ)) := by
    ext C; ring
  rw [hrewrite]
  exact not_isBigO_of_lower_linear (a := 1 / (P : ℝ)) (b := Real.log (N : ℝ) / (P : ℝ))
    (by positivity) (by positivity) (Eventually.of_forall fun C ↦ by
      rw [chunkParallelMakespan_eq, Nat.cast_mul]
      have h1 : (C : ℝ) / (P : ℝ) ≤ (parallelMakespan P C : ℝ) :=
        div_le_parallelMakespan_real hP
      have h1' : 1 / (P : ℝ) * (C : ℝ) = (C : ℝ) / (P : ℝ) := by ring
      have h2 : (1 : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      have h3 : 0 ≤ (parallelMakespan P C : ℝ) := Nat.cast_nonneg _
      nlinarith)

/-- Disproof of sequential worst-case `O(log C * log N)` for `remove` (Section 2.4.2, line 296;
Table 3.1, line 400; Appendix, line 456). -/
theorem refute_remove_seq_isBigO_logC_logN {N : ℕ} (hN : 1 ≤ N) :
    ¬ ((fun C : ℕ ↦ ((C * (Nat.log 2 N + 1) : ℕ) : ℝ)) =O[atTop]
      (fun C : ℕ ↦ Real.log (C : ℝ) * Real.log (N : ℝ))) := by
  have h := refute_remove_parallel_isBigO_logC_logN hN (P := 1) (by omega)
  simpa [chunkParallelMakespan_eq] using h

/-! ### Refutation 6: `RemoveAll` `O((log C * N) / P)` and `O(log C * N)` Disproofs (Table 3.1,
line 401; Appendix, line 457) -/

/-- Disproof of parallel `O((log C * N) / P)` for `removeAll` (Table 3.1, line 401; Appendix,
line 457): inspecting all `C` chunks of size `N` across `P` processors takes `⌈C / P⌉ * N` steps,
which is `Ω(C * N / P)` and not `O((log C * N) / P)`. -/
theorem refute_removeAll_parallel_isBigO_logC_N {N P : ℕ} (hN : 0 < N) (hP : 0 < P) :
    ¬ ((fun C : ℕ ↦ (chunkParallelMakespan P C N : ℝ)) =O[atTop]
      (fun C : ℕ ↦ (Real.log (C : ℝ) * (N : ℝ)) / (P : ℝ))) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrewrite : (fun C : ℕ ↦ (Real.log (C : ℝ) * (N : ℝ)) / (P : ℝ)) =
      (fun C : ℕ ↦ ((N : ℝ) / (P : ℝ)) * Real.log (C : ℝ)) := by
    ext C; ring
  rw [hrewrite]
  exact not_isBigO_of_lower_linear (a := (N : ℝ) / (P : ℝ)) (b := (N : ℝ) / (P : ℝ))
    (by positivity) (by positivity) (Eventually.of_forall fun C ↦ by
      rw [chunkParallelMakespan_eq, Nat.cast_mul]
      have h1 : (C : ℝ) / (P : ℝ) ≤ (parallelMakespan P C : ℝ) :=
        div_le_parallelMakespan_real hP
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hN_pos)
      have h2 : (N : ℝ) / (P : ℝ) * (C : ℝ) = (C : ℝ) / (P : ℝ) * (N : ℝ) := by ring
      linarith)

/-- Disproof of sequential worst-case `O(log C * N)` for `removeAll` (Table 3.1, line 401;
Appendix, line 457) directly on `(replicateFull N C 0).removeAllM 0`. -/
theorem refute_removeAll_seq_isBigO_logC_N {N : ℕ} (hN : 0 < N) :
    ¬ ((fun C : ℕ ↦ (((ChunkList.replicateFull N C (0 : ℕ)).removeAllM 0).time : ℝ)) =O[atTop]
      (fun C : ℕ ↦ Real.log (C : ℝ) * (N : ℝ))) := by
  have h := refute_removeAll_parallel_isBigO_logC_N hN (P := 1) (by omega)
  have heq : (fun C : ℕ ↦ (((ChunkList.replicateFull N C (0 : ℕ)).removeAllM 0).time : ℝ)) =
      (fun C : ℕ ↦ (chunkParallelMakespan 1 C N : ℝ)) := by
    ext C
    rw [ChunkList.time_removeAllM_eq_size, ChunkList.size_replicateFull, chunkParallelMakespan_eq,
      parallelMakespan_one]
  rw [heq]
  simpa using h

/-! ### Refutation 7: `Contains` Average-Case `O((log C * log N) / P)` (Section 2.4.3, Table 3.2,
Appendix) -/

/-- A `UniformFull` Chunk List of `C` chunks of size `N` with a unique target `1` placed at
logical position `pos` and `0` everywhere else (for exact uniform average-case analysis of
`contains`). -/
def singleTargetChunkList (N C pos : ℕ) : ChunkList ℕ :=
  ChunkList.reflow N ((List.replicate (C * N) 0).set pos 1)

private theorem time_containsChunkM_of_not_mem {α : Type*} [DecidableEq α] {t : α} :
    ∀ c : List α, t ∉ c → (ChunkList.containsChunkM t c).time = c.length
  | [], _ => by simp
  | x :: xs, hnot => by
    rw [ChunkList.containsChunkM_cons]
    have hne : x ≠ t := fun h ↦ hnot (by simp [h])
    have hnot' : t ∉ xs := fun h ↦ hnot (List.mem_cons_of_mem x h)
    simp only [TimeM.time_bind, TimeM.time_tick, hne, ite_false, List.length_cons]
    rw [time_containsChunkM_of_not_mem xs hnot']
    omega

private theorem time_containsChunkM_single_one :
    ∀ (k n : ℕ), k < n →
      (ChunkList.containsChunkM 1 ((List.replicate n 0).set k 1)).time = k + 1
  | 0, 0, hk => nomatch hk
  | 0, n + 1, _ => by
    simp only [List.replicate_succ, List.set_cons_zero]
    rw [ChunkList.containsChunkM_cons]
    simp
  | k + 1, 0, hk => nomatch hk
  | k + 1, n + 1, hk => by
    simp only [List.replicate_succ, List.set_cons_succ]
    rw [ChunkList.containsChunkM_cons]
    simp only [TimeM.time_bind, TimeM.time_tick, show (0 : ℕ) ≠ 1 by decide, ite_false]
    rw [time_containsChunkM_single_one k n (by omega)]
    omega

private theorem time_containsChunksM_eq_pos_add_one :
    ∀ (cs : List (List ℕ)) (pos : ℕ),
      pos < cs.flatten.length →
      cs.flatten = (List.replicate cs.flatten.length 0).set pos 1 →
      (ChunkList.containsChunksM 1 cs).time = pos + 1
  | [], pos, hlt, _ => by simp at hlt
  | c :: cs, pos, hlt, hfl => by
    rw [ChunkList.containsChunksM_cons]
    simp only [List.flatten_cons, List.length_append] at hlt hfl
    by_cases hpc : pos < c.length
    · have hfl' : c ++ cs.flatten =
          (List.replicate c.length 0).set pos 1 ++ List.replicate cs.flatten.length 0 := by
        rw [hfl, List.replicate_add, List.set_append]
        simp [hpc]
      have hpair := List.append_inj hfl' (by simp)
      have hc : c = (List.replicate c.length 0).set pos 1 := hpair.1
      have hfound : (ChunkList.containsChunkM 1 c).ret = true := by
        have hmem : (1 : ℕ) ∈ c := by
          rw [hc]
          exact List.mem_iff_getElem.mpr ⟨pos, by simp [hpc], by simp⟩
        have hcl : (⟨[c], c.length + 1⟩ : ChunkList ℕ).contains 1 = true :=
          (ChunkList.contains_eq_true_iff_mem_getList _ _).mpr (by
            rw [ChunkList.getList_eq_flatten]; simpa using hmem)
        rw [ChunkList.contains_eq_ret, ChunkList.containsM_eq, ChunkList.containsChunksM_cons]
          at hcl
        cases hb : (ChunkList.containsChunkM 1 c).ret <;> simp [hb] at hcl ⊢
      simp only [TimeM.time_bind, hfound, ite_true, TimeM.time_pure, Nat.add_zero]
      rw [hc]
      exact time_containsChunkM_single_one pos c.length hpc
    · have hge : c.length ≤ pos := Nat.le_of_not_lt hpc
      have hfl' : c ++ cs.flatten =
          List.replicate c.length 0 ++ (List.replicate cs.flatten.length 0).set (pos - c.length) 1
          := by
        rw [hfl, List.replicate_add, List.set_append]
        simp [hpc]
      have hpair := List.append_inj hfl' (by simp)
      have hc : c = List.replicate c.length 0 := hpair.1
      have hnot : (1 : ℕ) ∉ c := by
        rw [hc]
        simp
      have hfound : (ChunkList.containsChunkM 1 c).ret = false := by
        by_contra hne
        have ht : (ChunkList.containsChunkM 1 c).ret = true := Bool.eq_true_of_not_eq_false hne
        have hcl : (⟨[c], c.length + 1⟩ : ChunkList ℕ).contains 1 = true := by
          rw [ChunkList.contains_eq_ret, ChunkList.containsM_eq, ChunkList.containsChunksM_cons]
          simp [ht]
        have hmem := (ChunkList.contains_eq_true_iff_mem_getList _ _).mp hcl
        rw [ChunkList.getList_eq_flatten] at hmem
        exact hnot (by simpa using hmem)
      simp only [TimeM.time_bind, hfound, Bool.false_eq_true, ite_false]
      rw [time_containsChunkM_of_not_mem c hnot,
        time_containsChunksM_eq_pos_add_one cs (pos - c.length) (by omega) hpair.2]
      omega

/-- Exact comparison count of `containsM` when the unique target sits at logical index
`pos < C * N`: exact `pos + 1` comparisons. -/
theorem time_containsM_singleTarget {N : ℕ} (hN : 0 < N) (C pos : ℕ) (hpos : pos < C * N) :
    ((singleTargetChunkList N C pos).containsM 1).time = pos + 1 := by
  rw [singleTargetChunkList, ChunkList.containsM_eq]
  have hfl : (ChunkList.reflow N ((List.replicate (C * N) 0).set pos 1)).chunks.flatten =
      (List.replicate (C * N) 0).set pos 1 := by
    rw [← ChunkList.getList_eq_flatten]
    exact ChunkList.getList_reflow hN _
  have hlen : (ChunkList.reflow N ((List.replicate (C * N) 0).set pos 1)).chunks.flatten.length =
      C * N := by
    rw [hfl, List.length_set, List.length_replicate]
  exact time_containsChunksM_eq_pos_add_one _ pos (by omega) (by rw [hlen]; exact hfl)

private theorem two_mul_sum_range_succ (M : ℕ) :
    2 * ∑ i ∈ Finset.range M, (i + 1) = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

/-- Exact uniform average-case sum of `containsM` across all `C * N` positions of a unique target:
`2 * ∑_{pos < C * N} time = (C * N) * (C * N + 1)`, so average work is exact `(C * N + 1) / 2`.
-/
theorem singleTarget_contains_avg_sum {N : ℕ} (hN : 0 < N) (C : ℕ) :
    2 * ∑ pos ∈ Finset.range (C * N), ((singleTargetChunkList N C pos).containsM 1).time =
      (C * N) * (C * N + 1) := by
  have hcongr : ∑ pos ∈ Finset.range (C * N), ((singleTargetChunkList N C pos).containsM 1).time =
      ∑ pos ∈ Finset.range (C * N), (pos + 1) := by
    apply Finset.sum_congr rfl
    intro pos hpos
    exact time_containsM_singleTarget hN C pos (Finset.mem_range.mp hpos)
  rw [hcongr]
  exact two_mul_sum_range_succ (C * N)

/-- Disproof of average-case `O((log C * log N) / P)` for `contains` (Section 2.4.3, line 337;
Table 3.2, line 415; Appendix, line 464): under uniform placement of a unique target across
`C * N` slots, average work is `(C * N + 1) / 2` and `P`-processor average parallel time is at
least `(C * N + 1) / (2 * P)`, which is not `O((log C * log N) / P)`. -/
theorem refute_contains_avg_isBigO_logC_logN {N P : ℕ} (hN : 0 < N) (hP : 0 < P) :
    ¬ ((fun C : ℕ ↦ ((((C * N : ℕ) : ℝ) + 1) / (2 * (P : ℝ)))) =O[atTop]
      (fun C : ℕ ↦ (Real.log (C : ℝ) * Real.log (N : ℝ)) / (P : ℝ))) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hrewrite : (fun C : ℕ ↦ (Real.log (C : ℝ) * Real.log (N : ℝ)) / (P : ℝ)) =
      (fun C : ℕ ↦ (Real.log (N : ℝ) / (P : ℝ)) * Real.log (C : ℝ)) := by
    ext C; ring
  rw [hrewrite]
  exact not_isBigO_of_lower_linear (a := (N : ℝ) / (2 * (P : ℝ)))
    (b := Real.log (N : ℝ) / (P : ℝ)) (by positivity) (by positivity) (Eventually.of_forall fun C ↦
    by
      push_cast
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      linarith)

/-! ### Refutation 8: `Sort` `O(C * N * log N)` and `O(C * N^2)` Disproofs (Section 2.4.4,
Table 3.2, Appendix) -/

private theorem not_quad_isBigO_const_mul_id {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ¬ ((fun C : ℕ ↦ a * (C : ℝ) ^ 2) =O[atTop] (fun C : ℕ ↦ b * (C : ℝ))) := by
  intro hbig
  rw [isBigO_iff] at hbig
  rcases hbig with ⟨c, hfc⟩
  rw [eventually_atTop] at hfc
  rcases hfc with ⟨C₀, hC₀⟩
  set C : ℕ := max (max 1 C₀) (Nat.ceil (max 0 (|c| * b / a)) + 1)
  have hC1 : 1 ≤ C := le_trans (le_max_left 1 C₀) (le_max_left _ _)
  have hC0 : C₀ ≤ C := le_trans (le_max_right 1 C₀) (le_max_left _ _)
  have hCK : Nat.ceil (max 0 (|c| * b / a)) + 1 ≤ C := le_max_right _ _
  have hbound := hC₀ C hC0
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hbound
  have hc_le : c * (b * (C : ℝ)) ≤ |c| * b * (C : ℝ) := by
    have : c ≤ |c| := le_abs_self c
    nlinarith [mul_nonneg hb (le_of_lt hC_pos)]
  have hdiv : |c| * b / a < (C : ℝ) := by
    have h1 : max 0 (|c| * b / a) ≤ (Nat.ceil (max 0 (|c| * b / a)) : ℝ) := Nat.le_ceil _
    have h2 : |c| * b / a ≤ max 0 (|c| * b / a) := le_max_right _ _
    have h3 : (Nat.ceil (max 0 (|c| * b / a)) : ℝ) + 1 ≤ (C : ℝ) := by exact_mod_cast hCK
    linarith
  have hlt : |c| * b < a * (C : ℝ) := by
    have := (div_lt_iff₀ ha).mp hdiv
    linarith
  nlinarith

/-- Disproof of worst-case `O(C * N^2)` for `sort()` (Table 3.2, line 418; Appendix, line 467):
because Section 2.4.4's `sort()` reflows all `C * N` items via `add()`, its cost is at least
`N * C * (C + 1) / 2 = Ω(C^2 * N)`, which for any fixed `N > 0` is NOT `O(C * N^2)` as `C → ∞`.
-/
theorem refute_sortM_isBigO_CN2 {N : ℕ} (hN : 0 < N) :
    ¬ ((fun C : ℕ ↦ ((ChunkList.replicateFull N C (0 : ℕ)).sortM.time : ℝ)) =O[atTop]
      (fun C : ℕ ↦ (C : ℝ) * (N : ℝ) ^ 2)) := by
  intro hbig
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  apply not_quad_isBigO_const_mul_id (a := (N : ℝ) / 2) (b := (N : ℝ) ^ 2)
    (by positivity) (by positivity)
  rw [isBigO_iff] at hbig ⊢
  rcases hbig with ⟨c, hfc⟩
  refine ⟨c, ?_⟩
  filter_upwards [hfc] with C hC
  have href := ChunkList.time_sortM_ge_reflow (ChunkList.uniformFull_replicateFull hN C (0 : ℕ))
  simp only [ChunkList.chunkSize_replicateFull, ChunkList.numChunks_replicateFull] at href
  have hdiv : (N : ℝ) / 2 * (C : ℝ) ^ 2 ≤ ((N * C * (C + 1) / 2 : ℕ) : ℝ) := by
    have heven : 2 ∣ N * C * (C + 1) := by
      have h2 : 2 ∣ C * (C + 1) := Nat.even_mul_succ_self C |>.two_dvd
      rcases h2 with ⟨k, hk⟩
      exact ⟨N * k, by rw [Nat.mul_assoc, hk]; ring⟩
    have hmul : (2 : ℝ) * ((N * C * (C + 1) / 2 : ℕ) : ℝ) = ((N * C * (C + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' heven
    push_cast at hmul
    nlinarith [Nat.cast_nonneg (α := ℝ) C]
  have href_real : ((N * C * (C + 1) / 2 : ℕ) : ℝ) ≤
      ((ChunkList.replicateFull N C (0 : ℕ)).sortM.time : ℝ) := Nat.cast_le.mpr href
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hC ⊢
  have heq_rhs : (N : ℝ) ^ 2 * (C : ℝ) = (C : ℝ) * (N : ℝ) ^ 2 := by ring
  rw [heq_rhs]
  linarith

/-- Disproof of average-case `O(C * N * log N)` for `sort()` (Table 3.2, line 418; Appendix,
line 467) from its reflow cost alone (`Ω(C^2 * N)`). -/
theorem refute_sortM_isBigO_CN_logN {N : ℕ} (hN : 0 < N) :
    ¬ ((fun C : ℕ ↦ ((ChunkList.replicateFull N C (0 : ℕ)).sortM.time : ℝ)) =O[atTop]
      (fun C : ℕ ↦ (C : ℝ) * (N : ℝ) * Real.log (N : ℝ))) := by
  intro hbig
  apply refute_sortM_isBigO_CN2 hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hN_pos
    linarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  rw [isBigO_iff] at hbig ⊢
  rcases hbig with ⟨c, hfc⟩
  refine ⟨|c|, ?_⟩
  filter_upwards [hfc] with C hC
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (C : ℝ) * (N : ℝ) * Real.log (N : ℝ) by positivity)] at hC
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (show 0 ≤ (C : ℝ) * (N : ℝ) ^ 2 by positivity)]
  have hc1 : c * ((C : ℝ) * (N : ℝ) * Real.log (N : ℝ)) ≤
      |c| * ((C : ℝ) * (N : ℝ) * Real.log (N : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
  have hc2 : (C : ℝ) * (N : ℝ) * Real.log (N : ℝ) ≤ (C : ℝ) * (N : ℝ) ^ 2 := by
    have hCN : 0 ≤ (C : ℝ) * (N : ℝ) := by positivity
    nlinarith
  exact hC.trans (hc1.trans (mul_le_mul_of_nonneg_left hc2 (abs_nonneg c)))

private theorem pow_le_factorial_add (a : ℕ) : ∀ k : ℕ, a ^ k ≤ (a + k).factorial
  | 0 => Nat.factorial_pos a
  | k + 1 => by
    rw [pow_succ, show a + (k + 1) = (a + k) + 1 by omega, Nat.factorial_succ]
    have ih := pow_le_factorial_add a k
    have hle : a ≤ a + k + 1 := by omega
    calc
      a ^ k * a ≤ (a + k).factorial * (a + k + 1) := Nat.mul_le_mul ih hle
      _ = (a + k + 1) * (a + k).factorial := Nat.mul_comm _ _

/-- Elementary Stirling-type lower bound on `Nat.clog 2 (m!)`:
`(m / 2) * Nat.log 2 (m / 2) ≤ Nat.clog 2 m.factorial`. -/
theorem half_mul_log_le_clog_factorial (m : ℕ) :
    (m / 2) * Nat.log 2 (m / 2) ≤ Nat.clog 2 m.factorial := by
  by_cases h : m / 2 = 0
  · simp [h]
  · have hpow_le : 2 ^ ((m / 2) * Nat.log 2 (m / 2)) ≤ m.factorial := by
      rw [Nat.mul_comm, pow_mul]
      have h1 : 2 ^ Nat.log 2 (m / 2) ≤ m / 2 := Nat.pow_log_le_self 2 h
      have h2 : (2 ^ Nat.log 2 (m / 2)) ^ (m / 2) ≤ (m / 2) ^ (m / 2) :=
        Nat.pow_le_pow_left h1 (m / 2)
      have h3 : (m / 2) ^ (m / 2) ≤ (m / 2 + m / 2).factorial :=
        pow_le_factorial_add (m / 2) (m / 2)
      have h4 : (m / 2 + m / 2).factorial ≤ m.factorial :=
        Nat.factorial_le (by omega)
      exact h2.trans (h3.trans h4)
    have hclog := Nat.le_pow_clog (show 1 < 2 by omega) m.factorial
    exact (Nat.pow_le_pow_iff_right (show 1 < 2 by omega)).mp (hpow_le.trans hclog)

/-- Universal comparison-sorting disproof of `O(C * N * log N)` (Table 3.2, line 418; Appendix,
line 467) built directly on `Cslib.Query.IsSort.lowerBound_infinite`: even WITHOUT reflow
overhead, NO comparison-based sorting algorithm `alg` (`IsSort alg`) can sort `C * N` elements in
`O(C * N * log N)` comparisons as `C → ∞` for any fixed `N > 0`. -/
theorem refute_anyComparisonSort_isBigO_CN_logN {N : ℕ} (hN : 0 < N)
    {alg : List ℕ → FreeM (LEQuery ℕ) (List ℕ)} (hs : IsSort alg)
    {u : ℕ → ℕ} (hu : UpperBound alg List.length u) :
    ¬ ((fun C : ℕ ↦ (u (C * N) : ℝ)) =O[atTop]
      (fun C : ℕ ↦ (C : ℝ) * (N : ℝ) * Real.log (N : ℝ))) := by
  intro hbig
  have hlb := hs.lowerBound_infinite
  have hge : ∀ C : ℕ, (C * N / 2) * Nat.log 2 (C * N / 2) ≤ u (C * N) := fun C ↦
    (half_mul_log_le_clog_factorial (C * N)).trans (hlb.le_upperBound hu (C * N))
  rw [isBigO_iff] at hbig
  rcases hbig with ⟨c, hfc⟩
  rw [eventually_atTop] at hfc
  rcases hfc with ⟨C₀, hC₀⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  set K : ℕ := max (max 2 C₀) (Nat.ceil (max 0 (4 * |c| * Real.log (N : ℝ))) + 2)
  set C : ℕ := 2 ^ K
  have hC_ge_K : K ≤ C := Nat.le_of_lt (Nat.lt_two_pow_self (n := K))
  have hC0 : C₀ ≤ C := le_trans (le_trans (le_max_right 2 C₀) (le_max_left _ _)) hC_ge_K
  have hK2 : 2 ≤ K := le_trans (le_max_left 2 C₀) (le_max_left _ _)
  have hbound := hC₀ C hC0
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hbound
  have hCN_half : 2 ^ (K - 1) * N = C * N / 2 := by
    have hpow : C = 2 * 2 ^ (K - 1) := by
      have : K = (K - 1) + 1 := by omega
      conv_lhs => rw [show C = 2 ^ K by rfl, this, pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc, Nat.mul_div_right _ (by omega)]
  have hlog_ge : K - 1 ≤ Nat.log 2 (C * N / 2) := by
    rw [← hCN_half]
    have hle : 2 ^ (K - 1) ≤ 2 ^ (K - 1) * N := Nat.le_mul_of_pos_right _ hN
    calc
      K - 1 = Nat.log 2 (2 ^ (K - 1)) := (Nat.log_pow (show 1 < 2 by omega) (K - 1)).symm
      _ ≤ Nat.log 2 (2 ^ (K - 1) * N) := Nat.log_mono_right hle
  have hhalf_ge : C * N ≤ 2 * (C * N / 2) := by
    rw [← hCN_half]
    have hpow : C = 2 * 2 ^ (K - 1) := by
      have : K = (K - 1) + 1 := by omega
      conv_lhs => rw [show C = 2 ^ K by rfl, this, pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc]
  have hu_ge_nat : (C * N / 2) * (K - 1) ≤ u (C * N) :=
    (Nat.mul_le_mul_left _ hlog_ge).trans (hge C)
  have hu_ge : ((C : ℝ) * (N : ℝ) / 2) * ((K - 1 : ℕ) : ℝ) ≤ (u (C * N) : ℝ) := by
    have h1 : (C : ℝ) * (N : ℝ) ≤ 2 * ((C * N / 2 : ℕ) : ℝ) := by exact_mod_cast hhalf_ge
    have h2 : ((C * N / 2 : ℕ) : ℝ) * ((K - 1 : ℕ) : ℝ) ≤ (u (C * N) : ℝ) := by
      exact_mod_cast hu_ge_nat
    have h3 : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hK_gt : 4 * |c| * Real.log (N : ℝ) < ((K - 1 : ℕ) : ℝ) := by
    have h1 : max 0 (4 * |c| * Real.log (N : ℝ)) ≤
        (Nat.ceil (max 0 (4 * |c| * Real.log (N : ℝ))) : ℝ) := Nat.le_ceil _
    have h2 : 4 * |c| * Real.log (N : ℝ) ≤ max 0 (4 * |c| * Real.log (N : ℝ)) := le_max_right _ _
    have h3 : Nat.ceil (max 0 (4 * |c| * Real.log (N : ℝ))) + 1 ≤ K - 1 := by
      have hK_ge : Nat.ceil (max 0 (4 * |c| * Real.log (N : ℝ))) + 2 ≤ K := le_max_right _ _
      omega
    have h3' : (Nat.ceil (max 0 (4 * |c| * Real.log (N : ℝ))) : ℝ) + 1 ≤ ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast h3
    linarith
  have hCN_pos : (0 : ℝ) < (C : ℝ) * (N : ℝ) := by
    have hC_pos : (0 : ℝ) < (C : ℝ) := by
      have : 0 < C := Nat.pos_of_ne_zero (by positivity)
      exact_mod_cast this
    positivity
  have hcb : c * ((C : ℝ) * (N : ℝ) * Real.log (N : ℝ)) ≤
      |c| * ((C : ℝ) * (N : ℝ) * Real.log (N : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
  nlinarith

/-! ### Refutation 9: Square-Root Chunking Does Not Achieve `O(log n)` (Section 2.1, line 110) -/

/-- Disproof of Section 2.1 (line 110: "set the chunk size to the square root ... our aim is to
obtain Big-O (log n)"): for ANY positive chunk sizing `B(M) > 0`, the chunk-count + chunk-size
tradeoff `⌈M / B(M)⌉ + B(M) ≥ 2 √M` is `Ω(√M)` and NOT `O(log M)`. -/
theorem refute_sqrt_chunking_isBigO_log (B : ℕ → ℕ) (hB : ∀ M, 0 < B M) :
    ¬ ((fun M : ℕ ↦ ((((M + B M - 1) / B M : ℕ) : ℝ) + (B M : ℝ))) =O[atTop]
      (fun M : ℕ ↦ Real.log (M : ℝ))) := by
  intro hbig
  apply not_sqrt_isBigO_log
  rw [isBigO_iff] at hbig ⊢
  rcases hbig with ⟨c, hfc⟩
  refine ⟨c / 2, ?_⟩
  filter_upwards [hfc] with M hM
  have ham := sqrt_chunking_am_gm M (B M) (hB M)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hM
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  linarith

end Papers.arxiv_2101_00172
