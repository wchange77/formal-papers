module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabuzima Nayak, Ripon Patgiri, "countBF: A
   General-purpose High Accuracy and Space Efficient Counting Bloom Filter", arXiv:2106.04364,
   https://arxiv.org/abs/2106.04364. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04364.Correctness
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# countBF: Formalization Notes, Sharpness Counterexamples, and Non-Vacuity Witnesses

This module provides compiling, standard-Lean-axioms counterexample theorems substantiating each
item in `Papers/arxiv_2106_04364/README.md` (`## Formalization Notes`), together with
unconditional non-degenerate joint-hypothesis non-vacuity witnesses for the main theorems of
`Papers.arxiv_2106_04364`.

## Main results

* `Papers.arxiv_2106_04364.counterexample_algo6_literalInt`:
  shows that literal mathematical-integer Algorithm 6 (`main.tex:173-174`: `C_l = C_l - 1;
  if C_l < 1 then return`) fails to delete a singly-inserted item (leaving `lookup = true`),
  whereas the repaired Algorithm 6 (`CountBF.delete`) restores the empty filter (`lookup = false`).
* `Papers.arxiv_2106_04364.counterexample_algo6_literalUnsigned_wrap`:
  shows that on unsigned 64-bit words with 8-bit counters, literal Algorithm 6 (`main.tex:173-180`)
  wraps `0 - 1` to `2^64 - 1 ≥ 1`, bypassing `< 1` and corrupting adjacent counter slot `1` from
  `0` to `255`.
* `Papers.arxiv_2106_04364.counterexample_prose_shift_7bit`:
  shows that the prose shift expression `C_l >> (η * l)` (`main.tex:68`) disagrees with
  Algorithms 2, 4, and 6 (`C_l >> (α * l)`) on the paper's 64-bit / 7-bit counter example
  (`η = 9`, `l = 2`), dropping the lower 4 bits of counter value `15`.
* `Papers.arxiv_2106_04364.counterexample_overflow_delete_false_negative`:
  sharpness counterexample showing that when counter overflow occurs (`main.tex:101-104, 186`),
  subsequent deletions of colliding keys can induce a false negative on a remaining active key.
* `Papers.arxiv_2106_04364.counterexample_noncoprime_dim_eta_unreachable`:
  sharpness counterexample showing that when `dimX ∣ eta` (`x = 3`, `y = 5`, `α = 7`, `β = 64`,
  `η = 9`), 3D counter addressing `addr3D` is not surjective (`(0, 0, 1)` is unreachable).
* `Papers.arxiv_2106_04364.nonvacuity_countBF_spec`,
  `Papers.arxiv_2106_04364.nonvacuity_bloomFPP_and_cms`:
  unconditional non-degenerate intended-domain joint-hypothesis witnesses for the main theorems.
-/

public section

namespace Papers.arxiv_2106_04364

open scoped ENNReal

/-- Concrete 64-bit cell, 8-bit counter (`η = 8`, `counterCap = 255`) layout with distinct prime
dimensions `x = 11`, `y = 13` (both coprime to `η = 8`). -/
def layout64x8 : CountBFLayout where
  cellBits := 64
  counterBits := 8
  dimX := 11
  dimY := 13
  counterBits_pos := by omega
  counterBits_le_cellBits := by omega
  prime_dimX := by norm_num
  prime_dimY := by norm_num
  dimX_ne_dimY := by omega

/-- Concrete 64-bit cell, 2-bit counter (`η = 32`, `counterCap = 3`) layout with distinct prime
dimensions `x = 5`, `y = 7`. -/
def layout64x2 : CountBFLayout where
  cellBits := 64
  counterBits := 2
  dimX := 5
  dimY := 7
  counterBits_pos := by omega
  counterBits_le_cellBits := by omega
  prime_dimX := by norm_num
  prime_dimY := by norm_num
  dimX_ne_dimY := by omega

/-- Concrete 64-bit cell, 7-bit counter (`η = 9`) layout with distinct prime dimensions
`x = 3`, `y = 5` illustrating `3 ∣ 9`. -/
def layout64x7NonCoprime : CountBFLayout where
  cellBits := 64
  counterBits := 7
  dimX := 3
  dimY := 5
  counterBits_pos := by omega
  counterBits_le_cellBits := by omega
  prime_dimX := by norm_num
  prime_dimY := by norm_num
  dimX_ne_dimY := by omega

/-! ### Formalization Note 1: Literal Algorithm 6 on mathematical integers (`main.tex:173-177`) -/

/-- General failure of literal mathematical-integer Algorithm 6 (`main.tex:173-177`):
after inserting `key` once into an empty filter with pairwise distinct counter addresses for
its `k` hashes, `deleteLiteralInt` leaves the filter unchanged and `lookup` still returns
`true`, whereas repaired `delete` restores `CountBF.empty L`. -/
theorem deleteLiteralInt_after_single_insert {L : CountBFLayout} {K : Type*} {k : ℕ}
    (hashes : Fin k → K → ℕ) (key : K)
    (hdist : ∀ r : Fin k, CountBF.hashHits L hashes key (L.addr (hashes r key)) = 1) :
    let B₁ := (CountBF.empty L).insert hashes key
    B₁.deleteLiteralInt hashes key = B₁ ∧
    (B₁.deleteLiteralInt hashes key).lookup hashes key = true ∧
    B₁.delete hashes key = CountBF.empty L := by
  dsimp only
  have hle : ∀ r : Fin k,
      ((CountBF.empty L).insert hashes key).readCounter (L.addr (hashes r key)) ≤ 1 := by
    intro r
    rw [CountBF.readCounter_insert, CountBF.readCounter_empty, Nat.zero_add, hdist r]
    exact min_le_left 1 L.counterCap
  have hno_del :
      ((CountBF.empty L).insert hashes key).deleteLiteralInt hashes key =
        (CountBF.empty L).insert hashes key :=
    CountBF.deleteLiteralInt_eq_self_of_le_one hashes _ key hle
  have hno_ovf : ∀ a : L.Addr,
      (CountBF.empty L).readCounter a + CountBF.hashHits L hashes key a ≤ L.counterCap := by
    intro a
    rw [CountBF.readCounter_empty, Nat.zero_add]
    by_cases hpos : 0 < CountBF.hashHits L hashes key a
    · rcases (CountBF.hashHits_pos_iff hashes key a).mp hpos with ⟨r, rfl⟩
      rw [hdist r]
      exact L.one_le_counterCap
    · omega
  refine ⟨hno_del, ?_, CountBF.delete_insert_cancel hashes (CountBF.empty L) key hno_ovf⟩
  rw [hno_del]
  exact lookup_insert_self hashes (CountBF.empty L) key

/-- Concrete 64-bit / 8-bit counterexample (`layout64x8`, `k = 3`, `key = 42`):
literal Algorithm 6 leaves `lookup = true` after deleting the sole inserted key, while
repaired `CountBF.delete` restores the empty filter and yields `lookup = false`. -/
theorem counterexample_algo6_literalInt :
    let hashes : Fin 3 → ℕ → ℕ := fun r x ↦ x + r.val
    let B₁ := (CountBF.empty layout64x8).insert hashes 42
    (B₁.deleteLiteralInt hashes 42).lookup hashes 42 = true ∧
    (B₁.delete hashes 42).lookup hashes 42 = false := by
  dsimp only
  let hashes : Fin 3 → ℕ → ℕ := fun r x ↦ x + r.val
  have hdist : ∀ r : Fin 3,
      CountBF.hashHits layout64x8 hashes 42 (layout64x8.addr (hashes r 42)) = 1 := by
    intro r
    refine CountBF.hashHits_eq_one_of_unique hashes 42 _ r rfl fun r' hr' ↦ ?_
    have hv := congrArg (fun p ↦ p.1.val) hr'
    simp only [CountBFLayout.addr_eq, CountBFLayout.rowIndex_val, hashes, layout64x8] at hv
    omega
  have hgen := deleteLiteralInt_after_single_insert (L := layout64x8) hashes 42 hdist
  refine ⟨hgen.2.1, ?_⟩
  rw [hgen.2.2, Bool.eq_false_iff]
  intro htrue
  have h0 := (CountBF.lookup_eq_true_iff hashes (CountBF.empty layout64x8) 42).mp htrue 0
  simp at h0

/-! ### Formalization Note 2: Unsigned underflow wrap-around in Algorithm 6 (`main.tex:173-180`) -/

/-- On unsigned 64-bit words with 8-bit counters, literal Algorithm 6 applied to an empty
counter (`l = 0`) wraps `0 - 1` to `2^64 - 1`, bypasses `< 1`, and corrupts adjacent counter
slot `l' = 1` from `0` to `255`, whereas repaired `decrementCell` preserves both slots at `0`. -/
theorem counterexample_algo6_literalUnsigned_wrap :
    getCounter 64 8 (decrementCellLiteralUnsigned 64 8 0 0) 1 = 255 ∧
    getCounter 64 8 (decrementCell 64 8 0 0) 0 = 0 ∧
    getCounter 64 8 (decrementCell 64 8 0 0) 1 = 0 := by
  refine ⟨CountBF.getCounter_decrementCellLiteralUnsigned_64_8_zero, ?_, ?_⟩
  · rw [getCounter_decrementCell_same 0 (by omega)]
    exact congrArg (· - 1) (getCounter_zero 64 8 0)
  · rw [getCounter_decrementCell_ne 0 (by omega) (by omega) (by omega)]
    exact getCounter_zero 64 8 1

/-! ### Formalization Note 3: Prose shift `C_l >> (η * l)` vs Algorithm shift `C_l >> (α * l)` -/

/-- On the paper's 64-bit / 7-bit counter example (`main.tex:68`, `α = 7`, `η = 9`, slot `l = 2`),
extracting counter value `15` via `C_l >> (α * l)` (Algorithms 2, 4, and 6) recovers `15`,
whereas the prose formula `C_l >> (η * l)` (`main.tex:68`) drops the lower 4 bits and returns
`0`. -/
theorem counterexample_prose_shift_7bit :
    getCounter 64 7 (writeCounter 64 7 0 2 15) 2 = 15 ∧
    getCounterProseShift 64 7 (writeCounter 64 7 0 2 15) 2 = 0 :=
  CountBF.getCounterProseShift_64_7_2_val15

/-! ### Formalization Note 4: Sharpness of the no-overflow condition for deletes (`main.tex:186`) -/

/-- Sharpness counterexample for false-negative freedom under deletion (`main.tex:186`):
in a 2-bit counter layout (`layout64x2`, `counterCap = 3`) with `k = 1` colliding hash,
inserting `4` distinct keys saturates the counter at `3`, and deleting `3` of them drops the
counter to `0`, producing a false negative (`lookup = false`) for the remaining active key `3`. -/
theorem counterexample_overflow_delete_false_negative :
    let hashes : Fin 1 → Fin 4 → ℕ := fun _ _ ↦ 0
    let ops : List (Cslib.DataStructure.ApproximateMembership.Op 4) :=
      [.insert 0, .insert 1, .insert 2, .insert 3,
       .delete 0, .delete 1, .delete 2, .query 3]
    Cslib.DataStructure.ApproximateMembership.ValidOpSeq 4 ops ∧
    (3 : Fin 4) ∈ Cslib.DataStructure.ApproximateMembership.activeSetBefore ops 7 ∧
    (runFilter layout64x2 hashes (ops.take 7)).lookup hashes 3 = false := by
  dsimp only
  let hashes : Fin 1 → Fin 4 → ℕ := fun _ _ ↦ 0
  let ops : List (Cslib.DataStructure.ApproximateMembership.Op 4) :=
    [.insert 0, .insert 1, .insert 2, .insert 3,
     .delete 0, .delete 1, .delete 2, .query 3]
  refine ⟨?_, ?_, ?_⟩
  · unfold Cslib.DataStructure.ApproximateMembership.ValidOpSeq
    simp [Cslib.DataStructure.ApproximateMembership.ValidOp,
      Cslib.DataStructure.ApproximateMembership.stepSet]
  · unfold Cslib.DataStructure.ApproximateMembership.activeSetBefore
      Cslib.DataStructure.ApproximateMembership.activeSet
      Cslib.DataStructure.ApproximateMembership.activeSetFrom
    simp [Cslib.DataStructure.ApproximateMembership.stepSet]
  · have hhit : ∀ x : Fin 4,
        CountBF.hashHits layout64x2 hashes x (layout64x2.addr 0) = 1 := by
      intro x
      exact CountBF.hashHits_eq_one_of_unique hashes x _ 0 rfl fun r _ ↦ Fin.ext (by omega)
    have hcap : layout64x2.counterCap = 3 := rfl
    have hcnt : (runFilter layout64x2 hashes (ops.take 7)).readCounter (layout64x2.addr 0) = 0 := by
      rw [runFilter_eq_runFilterFrom]
      simp only [ops, List.take_succ_cons, List.take_zero, runFilterFrom_cons, runFilterFrom_nil,
        stepFilter_insert, stepFilter_delete, CountBF.readCounter_delete,
        CountBF.readCounter_insert, CountBF.readCounter_empty, hhit, hcap]
      rfl
    rw [Bool.eq_false_iff]
    intro htrue
    have h1 := (CountBF.lookup_eq_true_iff hashes _ 3).mp htrue 0
    simp only [hashes] at h1
    dsimp only [hashes, ops] at hcnt
    omega

/-! ### Formalization Note 5: Non-coprime `(x, η)` counter unreachability (`main.tex:65, 1005`) -/

/-- When a prime array dimension divides `η` (`layout64x7NonCoprime`: `x = 3`, `y = 5`,
`α = 7`, `β = 64`, `η = 9`), `addr3D` is not bijective, and the concrete counter address
`(0, 0, 1)` is unreachable by any hash value `h : ℕ`. -/
theorem counterexample_noncoprime_dim_eta_unreachable :
    ¬ Function.Bijective (addr3D layout64x7NonCoprime) ∧
    ∀ h : ℕ, layout64x7NonCoprime.addr h ≠
      (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩) := by
  constructor
  · rw [addr3D_bijective_iff]
    intro h
    have hcop : Nat.Coprime 3 9 := h.1
    norm_num at hcop
  · intro h heq
    have hrow : h % 3 = 0 := by
      simpa [layout64x7NonCoprime] using congrArg (fun p ↦ p.1.val) heq
    have heta : layout64x7NonCoprime.eta = 9 := by
      rw [CountBFLayout.eta_eq]
      rfl
    have hslot : h % 9 = 1 := by
      have hval := congrArg (fun p ↦ p.2.2.val) heq
      simpa [heta] using hval
    omega

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Unconditional non-degenerate intended-domain witness inhabiting every hypothesis of
`addr3D_bijective_iff` and `randomCountBF_satisfies_spec` simultaneously:
64-bit cells, 8-bit counters (`η = 8`, `counterCap = 255`), prime dimensions `x = 11`, `y = 13`
(`1144` total counters), `k = 3` hashes, capacity `n = 10`, universe `U = 100`, and a nontrivial
insert/delete/query workload. -/
theorem nonvacuity_countBF_spec :
    ∃ (L : CountBFLayout) (ops : List (Cslib.DataStructure.ApproximateMembership.Op 100)),
      L.cellBits = 64 ∧ L.counterBits = 8 ∧ L.totalCounters = 1144 ∧
      Function.Bijective (addr3D L) ∧
      Cslib.DataStructure.ApproximateMembership.ValidOpSeq 10 ops ∧
      10 * 3 ≤ L.counterCap ∧
      (Cslib.DataStructure.ApproximateMembership.spec 100 10
        (((3 * 10 : ℝ≥0∞) / (L.totalCounters : ℝ≥0∞)) ^ 3)).Contract ops
        (randomCountBF L 100 3 ops) := by
  let ops : List (Cslib.DataStructure.ApproximateMembership.Op 100) :=
    [.insert 5, .insert 17, .insert 42, .delete 17, .query 5, .query 17, .query 42, .query 99]
  have hcop : Nat.Coprime layout64x8.dimX layout64x8.eta ∧
      Nat.Coprime layout64x8.dimY layout64x8.eta := by
    constructor <;> decide
  have hv : Cslib.DataStructure.ApproximateMembership.ValidOpSeq 10 ops := by
    unfold Cslib.DataStructure.ApproximateMembership.ValidOpSeq
    simp [ops, Cslib.DataStructure.ApproximateMembership.ValidOp,
      Cslib.DataStructure.ApproximateMembership.stepSet]
  have hcap : 10 * 3 ≤ layout64x8.counterCap := by decide
  refine ⟨layout64x8, ops, rfl, rfl, rfl, (addr3D_bijective_iff layout64x8).mpr hcop, hv, hcap,
    randomCountBF_satisfies_spec layout64x8 hcop hcap hv⟩

/-- Unconditional non-degenerate intended-domain witness inhabiting `bloomFPP_optimal_le`,
`bloomFPP_optimal_eq_iff`, `countMin_frequency_le_frequencyCount`, and
`frequencyCount_eq_countMin_frequency_of_isolated` simultaneously. -/
theorem nonvacuity_bloomFPP_and_cms :
    let hashes : Fin 3 → ℕ → ℕ := fun r x ↦ x * 17 + r.val
    let s : List ℕ := [1, 2, 1, 3, 1, 2]
    bloomFPP 10000 1000 (optimalHashCount 10000 1000) ≤ bloomFPP 10000 1000 5 ∧
    (insertAll hashes (CountBF.empty layout64x8) s).frequencyCount hashes 1 = 3 := by
  dsimp only
  let hashes : Fin 3 → ℕ → ℕ := fun r x ↦ x * 17 + r.val
  let s : List ℕ := [1, 2, 1, 3, 1, 2]
  refine ⟨bloomFPP_optimal_le (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hno : ∀ a : layout64x8.Addr, streamLoad layout64x8 hashes s a ≤ layout64x8.counterCap := by
    intro a
    calc
      streamLoad layout64x8 hashes s a ≤ s.length * 3 := streamLoad_le_length_mul _ _ _ _
      _ ≤ layout64x8.counterCap := by decide
  have hself : CountBF.hashHits layout64x8 hashes 1 (layout64x8.addr (hashes 0 1)) = 1 := by
    refine CountBF.hashHits_eq_one_of_unique hashes 1 _ 0 rfl fun r hr ↦ ?_
    have hv := congrArg (fun p ↦ p.1.val) hr
    simp only [CountBFLayout.addr_eq, CountBFLayout.rowIndex_val, hashes, layout64x8] at hv
    omega
  have hother : ∀ x ∈ s, x ≠ 1 →
      CountBF.hashHits layout64x8 hashes x (layout64x8.addr (hashes 0 1)) = 0 := by
    intro x hx hne
    have hcases : x = 2 ∨ x = 3 := by
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    refine CountBF.hashHits_eq_zero_of_forall_ne hashes x _ fun r hr ↦ ?_
    have hv := congrArg (fun p ↦ p.1.val) hr
    simp only [CountBFLayout.addr_eq, CountBFLayout.rowIndex_val, hashes, layout64x8] at hv
    rcases hcases with rfl | rfl <;> omega
  have heq := frequencyCount_eq_countMin_frequency_of_isolated (L := layout64x8) hashes s 1
    hno 0 hself hother
  rw [heq, countMin_frequency_unit_eq_count]
  decide

end Papers.arxiv_2106_04364
