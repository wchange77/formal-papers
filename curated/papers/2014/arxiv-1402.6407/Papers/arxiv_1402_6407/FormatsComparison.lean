module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Chambi, Daniel Lemire, Owen Kaser,
   Robert Godin, "Better bitmap performance with Roaring bitmaps", arXiv:1402.6407,
   https://arxiv.org/abs/1402.6407, DOI: https://doi.org/10.1002/spe.2325. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1402_6407.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# WAH, Concise, and Roaring Analytical Space Comparisons (`arXiv:1402.6407`, Section 1)

This module formalizes the word-aligned RLE bitmap formats WAH and Concise described in Section 1
of Chambi, Lemire, Kaser, and Godin (`arXiv:1402.6407`, `main.tex:145-165`), proves bit-exact
round-trip word packing into `BitVec w`, and establishes matching upper and lower storage bounds
on the benchmark sparse progression `{0, 2(w - 1), 4(w - 1), ..., 2(k - 1)(w - 1)}`.

At `w = 32` (`{0, 62, 124, ..., 62(k - 1)}`), every valid WAH encoding uses at least `64k - 32`
bits (`2k - 1` words, achieved tightly), every valid Concise encoding uses at least `32k` bits
(`k` words, achieved tightly), and Roaring stores the set in a well-formed array container using
`16k` payload bits (`16` bits/integer, half of Concise).

## Main definitions

* `Papers.arxiv_1402_6407.WAHWord`, `WAHBitmap`: `w`-bit WAH words (`literal` and `fill`),
  `BitVec w` wire packing, block decoding, and bit storage (`main.tex:145-146`).
* `Papers.arxiv_1402_6407.ConciseWord`, `ConciseBitmap`: `w`-bit Concise words with `⌈log₂ w⌉`
  position bits (`p ∈ [0, w)`) and `w - 2 - ⌈log₂ w⌉` run-length bits (`main.tex:149-154`).
* `Papers.arxiv_1402_6407.sparseProgression`: `{0, 2(w - 1), ..., 2(k - 1)(w - 1)}`.
* `Papers.arxiv_1402_6407.roaringSparse62`: Roaring representation of `{0, 62, ..., 62(k - 1)}`.

## Main results

* `Papers.arxiv_1402_6407.WAHWord.ofBitVec_toBitVec` and `ConciseWord.ofBitVec_toBitVec`:
  faithful `w`-bit word encodings.
* `Papers.arxiv_1402_6407.WAHBitmap.lowerBound_sparseProgression` and
  `WAHBitmap.sparseEncoding_storageBits`: exact `(2k - 1) * w`-bit tight bound for WAH.
* `Papers.arxiv_1402_6407.ConciseBitmap.lowerBound_sparseProgression` and
  `ConciseBitmap.sparseEncoding_storageBits`: exact `k * w`-bit tight bound for Concise.
* `Papers.arxiv_1402_6407.wah_concise_roaring_comparison_32`: side-by-side space comparison
  at `w = 32` (`64k - 32` vs `32k` vs `16k` bits) (`main.tex:153-154,164`).
-/

public section

namespace Papers.arxiv_1402_6407

/-! ### Block-Level Decoding Utilities -/

/-- A `(w - 1)`-bit block is homogeneous iff it consists of all zeros or all ones
(`main.tex:145`). -/
def isHomogeneous {m : ℕ} (b : BitVec m) : Prop :=
  b = 0#m ∨ b = BitVec.allOnes m

instance {m : ℕ} (b : BitVec m) : Decidable (isHomogeneous b) :=
  decidable_of_iff (b = 0#m ∨ b = BitVec.allOnes m) (by simp [isHomogeneous])

/-- Test bit `i` in a sequence of `(w - 1)`-bit blocks (`main.tex:145`). -/
def blocksGetBit {w : ℕ} (blocks : List (BitVec (w - 1))) (i : ℕ) : Bool :=
  match blocks[i / (w - 1)]? with
  | none => false
  | some blk => blk.getLsbD (i % (w - 1))

/-- The finite set of set-bit indices decoded from a list of `(w - 1)`-bit blocks. -/
def blocksToSet {w : ℕ} (blocks : List (BitVec (w - 1))) : Finset ℕ :=
  (Finset.range (blocks.length * (w - 1))).filter (fun i ↦ blocksGetBit blocks i = true)

/-- The paper's sparse arithmetic progression `{0, 2(w - 1), 4(w - 1), ..., 2(k - 1)(w - 1)}`
(`main.tex:149,154`). -/
def sparseProgression (w k : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun j ↦ 2 * j * (w - 1))

theorem mem_blocksToSet_iff {w : ℕ} (blocks : List (BitVec (w - 1))) (i : ℕ) :
    i ∈ blocksToSet blocks ↔
      i < blocks.length * (w - 1) ∧ blocksGetBit blocks i = true := by
  simp [blocksToSet]

theorem mem_sparseProgression_iff {w k i : ℕ} :
    i ∈ sparseProgression w k ↔ ∃ j < k, i = 2 * j * (w - 1) := by
  simp [sparseProgression, eq_comm]

theorem card_sparseProgression {w k : ℕ} (hw : 2 ≤ w) :
    (sparseProgression w k).card = k := by
  unfold sparseProgression
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  dsimp only at hab
  have hw1 : 0 < w - 1 := by omega
  have h1 : 2 * a = 2 * b := Nat.eq_of_mul_eq_mul_right hw1 hab
  omega

private theorem blocksGetBit_block_offset {w : ℕ} (blocks : List (BitVec (w - 1)))
    (m b : ℕ) (hb : b < w - 1) :
    blocksGetBit blocks (m * (w - 1) + b) =
      match blocks[m]? with
      | none => false
      | some blk => blk.getLsbD b := by
  have hw1 : 0 < w - 1 := by omega
  unfold blocksGetBit
  have hdiv : (m * (w - 1) + b) / (w - 1) = m := by
    rw [Nat.mul_comm m (w - 1), Nat.mul_add_div hw1, Nat.div_eq_of_lt hb, add_zero]
  have hmod : (m * (w - 1) + b) % (w - 1) = b := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  rw [hdiv, hmod]

private theorem blocks_of_decode_sparse {w k : ℕ} (hw : 4 ≤ w) (hk : 1 ≤ k)
    {blocks : List (BitVec (w - 1))} (hdec : blocksToSet blocks = sparseProgression w k) :
    2 * k - 1 ≤ blocks.length ∧
      (∀ j < k, ¬ isHomogeneous (blocks[2 * j]?.getD (0#(w - 1)))) ∧
      (∀ j, 2 * j + 1 < 2 * k - 1 → isHomogeneous (blocks[2 * j + 1]?.getD (0#(w - 1)))) := by
  have hw1 : 0 < w - 1 := by omega
  have hlast_mem : 2 * (k - 1) * (w - 1) ∈ blocksToSet blocks := by
    rw [hdec, mem_sparseProgression_iff]
    exact ⟨k - 1, by omega, rfl⟩
  have hlast_lt : 2 * (k - 1) * (w - 1) < blocks.length * (w - 1) :=
    (mem_blocksToSet_iff blocks _).mp hlast_mem |>.1
  have hlen : 2 * k - 1 ≤ blocks.length := by
    have hlt : 2 * (k - 1) < blocks.length := Nat.lt_of_mul_lt_mul_right hlast_lt
    omega
  refine ⟨hlen, ?_, ?_⟩
  · intro j hj
    have h2j_lt : 2 * j < blocks.length := by omega
    have hsome : blocks[2 * j]? = some blocks[2 * j] := List.getElem?_eq_getElem h2j_lt
    rw [hsome, Option.getD_some]
    have hbit0 : blocks[2 * j].getLsbD 0 = true := by
      have hm : 2 * j * (w - 1) ∈ blocksToSet blocks := by
        rw [hdec, mem_sparseProgression_iff]
        exact ⟨j, hj, rfl⟩
      have hgb := (mem_blocksToSet_iff blocks _).mp hm |>.2
      have h0 := blocksGetBit_block_offset blocks (2 * j) 0 (by omega)
      simp only [add_zero, hsome] at h0
      rw [← h0]
      exact hgb
    have hbit1 : blocks[2 * j].getLsbD 1 = false := by
      have hnot : 2 * j * (w - 1) + 1 ∉ blocksToSet blocks := by
        rw [hdec, mem_sparseProgression_iff]
        rintro ⟨j', _, heq⟩
        have hmod : (2 * j * (w - 1) + 1) % (w - 1) = (2 * j' * (w - 1)) % (w - 1) :=
          congrArg (· % (w - 1)) heq
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega),
          Nat.mul_mod_left] at hmod
        omega
      have hlt1 : 2 * j * (w - 1) + 1 < blocks.length * (w - 1) := by
        have hmul : (2 * j + 1) * (w - 1) ≤ blocks.length * (w - 1) :=
          Nat.mul_le_mul_right (w - 1) (by omega)
        have hexp : (2 * j + 1) * (w - 1) = 2 * j * (w - 1) + (w - 1) := by ring
        omega
      have hgb : blocksGetBit blocks (2 * j * (w - 1) + 1) = false := by
        cases hc : blocksGetBit blocks (2 * j * (w - 1) + 1)
        · rfl
        · exact absurd ((mem_blocksToSet_iff blocks _).mpr ⟨hlt1, hc⟩) hnot
      have h1 := blocksGetBit_block_offset blocks (2 * j) 1 (by omega)
      simp only [hsome] at h1
      rw [← h1]
      exact hgb
    rintro (hzero | hones)
    · rw [hzero, BitVec.getLsbD_zero] at hbit0
      exact Bool.noConfusion hbit0
    · rw [hones, BitVec.getLsbD_allOnes, decide_eq_true (by omega)] at hbit1
      exact Bool.noConfusion hbit1
  · intro j hj
    have hodd_lt : 2 * j + 1 < blocks.length := by omega
    have hsome : blocks[2 * j + 1]? = some blocks[2 * j + 1] := List.getElem?_eq_getElem hodd_lt
    rw [hsome, Option.getD_some]
    left
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [BitVec.getLsbD_zero]
    have hnot : (2 * j + 1) * (w - 1) + b ∉ blocksToSet blocks := by
      rw [hdec, mem_sparseProgression_iff]
      rintro ⟨j', _, heq⟩
      have hdiv : ((2 * j + 1) * (w - 1) + b) / (w - 1) = (2 * j' * (w - 1)) / (w - 1) :=
        congrArg (· / (w - 1)) heq
      rw [Nat.mul_comm (2 * j + 1) (w - 1), Nat.mul_add_div hw1, Nat.div_eq_of_lt hb, add_zero,
        Nat.mul_div_cancel _ hw1] at hdiv
      omega
    have hltb : (2 * j + 1) * (w - 1) + b < blocks.length * (w - 1) := by
      have hmul : (2 * j + 2) * (w - 1) ≤ blocks.length * (w - 1) :=
        Nat.mul_le_mul_right (w - 1) (by omega)
      have hexp : (2 * j + 2) * (w - 1) = (2 * j + 1) * (w - 1) + (w - 1) := by ring
      omega
    have hgb : blocksGetBit blocks ((2 * j + 1) * (w - 1) + b) = false := by
      cases hc : blocksGetBit blocks ((2 * j + 1) * (w - 1) + b)
      · rfl
      · exact absurd ((mem_blocksToSet_iff blocks _).mpr ⟨hltb, hc⟩) hnot
    have h1 := blocksGetBit_block_offset blocks (2 * j + 1) b hb
    simp only [hsome] at h1
    rw [← h1]
    exact hgb

/-! ### WAH (Word-Aligned Hybrid) Bitmap Format (`main.tex:145-149`) -/

/-- A single `w`-bit WAH word (`main.tex:145-146`):
- `literal bits`: MSB = `0`, low `w - 1` bits hold a literal block;
- `fill bit runLen`: MSB = `1`, second MSB = `bit`, low `w - 2` bits hold run length `runLen`. -/
inductive WAHWord (w : ℕ) where
  /-- Literal word carrying `w - 1` payload bits (MSB = 0). -/
  | literal (bits : BitVec (w - 1))
  /-- Fill word representing `runLen` homogeneous `(w - 1)`-bit blocks of `bit` (MSB = 1). -/
  | fill (bit : Bool) (runLen : Fin (2 ^ (w - 2)))
  deriving DecidableEq

namespace WAHWord

/-- Pack a `WAHWord w` into its exact `w`-bit wire representation (`main.tex:146`). -/
def toBitVec {w : ℕ} : WAHWord w → BitVec w
  | .literal bits => BitVec.ofNat w bits.toNat
  | .fill bit runLen =>
    BitVec.ofNat w (2 ^ (w - 1) + (if bit then 2 ^ (w - 2) else 0) + runLen.val)

/-- Decode a `w`-bit machine word into its `WAHWord w` representation (`main.tex:146`). -/
def ofBitVec {w : ℕ} (x : BitVec w) : WAHWord w :=
  if x.getLsbD (w - 1) then
    .fill (x.getLsbD (w - 2)) ⟨x.toNat % 2 ^ (w - 2), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  else
    .literal (BitVec.ofNat (w - 1) x.toNat)

/-- Exact round-trip decoding of `WAHWord.toBitVec`: every `WAHWord w` is faithfully encoded in
`w` bits (`main.tex:146`). -/
theorem ofBitVec_toBitVec {w : ℕ} (hw : 2 ≤ w) (wd : WAHWord w) :
    ofBitVec (toBitVec wd) = wd := by
  cases wd with
  | literal bits =>
    have hlt1 : bits.toNat < 2 ^ (w - 1) := bits.isLt
    have hlt2 : bits.toNat < 2 ^ w :=
      lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) (by omega))
    have htoNat : (BitVec.ofNat w bits.toNat).toNat = bits.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
    have hmsb : (BitVec.ofNat w bits.toNat).getLsbD (w - 1) = false := by
      rw [← BitVec.testBit_toNat, htoNat, Nat.testBit_lt_two_pow hlt1]
    unfold ofBitVec toBitVec
    simp only [hmsb, Bool.false_eq_true, ↓reduceIte, htoNat, literal.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
  | fill bit runLen =>
    dsimp only [toBitVec]
    let A := 2 ^ (w - 2)
    have h2 : 2 ^ (w - 1) = 2 * A := by
      have : w - 1 = (w - 2) + 1 := by omega
      rw [this, pow_succ]; ring
    have h4 : 2 ^ w = 4 * A := by
      have : w = (w - 2) + 2 := by omega
      rw [this, pow_add]; ring
    have hA : 0 < A := Nat.two_pow_pos _
    have h2A : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
    have hr : runLen.val < A := runLen.isLt
    let N := 2 ^ (w - 1) + (if bit then A else 0) + runLen.val
    have hN_lt : N < 2 ^ w := by cases bit <;> dsimp [N] <;> omega
    have htoNat : (BitVec.ofNat w N).toNat = N := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN_lt]
    have hmsb : (BitVec.ofNat w N).getLsbD (w - 1) = true := by
      rw [← BitVec.testBit_toNat, htoNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : N / 2 ^ (w - 1) = 1 := by
        have hrem : (if bit then A else 0) + runLen.val < 2 ^ (w - 1) := by
          cases bit <;> omega
        have hEq : N = 2 ^ (w - 1) * 1 + ((if bit then A else 0) + runLen.val) := by
          dsimp [N]; ring
        rw [hEq, Nat.mul_add_div h2A, Nat.div_eq_of_lt hrem, add_zero]
      rw [hdiv]; rfl
    have hbit2 : (BitVec.ofNat w N).getLsbD (w - 2) = bit := by
      rw [← BitVec.testBit_toNat, htoNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases bit
      · have hEq : N = A * 2 + runLen.val := by dsimp [N]; omega
        have hdiv : N / A = 2 := by
          rw [hEq, Nat.mul_add_div hA, Nat.div_eq_of_lt hr, add_zero]
        rw [show 2 ^ (w - 2) = A from rfl, hdiv]; rfl
      · have hEq : N = A * 3 + runLen.val := by dsimp [N]; omega
        have hdiv : N / A = 3 := by
          rw [hEq, Nat.mul_add_div hA, Nat.div_eq_of_lt hr, add_zero]
        rw [show 2 ^ (w - 2) = A from rfl, hdiv]; rfl
    have hmod : N % A = runLen.val := by
      cases bit
      · have hEq : N = 2 * A + runLen.val := by dsimp [N]; omega
        rw [hEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      · have hEq : N = 3 * A + runLen.val := by dsimp [N]; omega
        rw [hEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
    change ofBitVec (BitVec.ofNat w N) = .fill bit runLen
    unfold ofBitVec
    simp only [hmsb, ↓reduceIte, hbit2, htoNat]
    congr 1
    exact Fin.ext hmod

/-- Decode a single WAH word into its sequence of `(w - 1)`-bit blocks (`main.tex:145-146`). -/
def decodeBlocks {w : ℕ} : WAHWord w → List (BitVec (w - 1))
  | .literal bits => [bits]
  | .fill bit runLen =>
    List.replicate runLen.val (if bit then BitVec.allOnes (w - 1) else 0#(w - 1))

end WAHWord

/-- A WAH-compressed bitmap of `w`-bit words (`main.tex:145-146`). -/
abbrev WAHBitmap (w : ℕ) := List (WAHWord w)

namespace WAHBitmap

/-- Decode a WAH bitmap into its sequence of `(w - 1)`-bit blocks. -/
def decodeBlocks {w : ℕ} (B : WAHBitmap w) : List (BitVec (w - 1)) :=
  B.flatMap WAHWord.decodeBlocks

/-- The finite set of set-bit positions represented by a WAH bitmap. -/
def decodeSet {w : ℕ} (B : WAHBitmap w) : Finset ℕ :=
  blocksToSet (decodeBlocks B)

/-- Total bit storage used by a WAH bitmap (`w` bits per word, `main.tex:146`). -/
def storageBits {w : ℕ} (B : WAHBitmap w) : ℕ :=
  B.length * w

/-- Count of heterogeneous blocks plus transitions from heterogeneous to homogeneous blocks. -/
private def wahRunBound {m : ℕ} : Bool → List (BitVec m) → ℕ
  | _, [] => 0
  | prevHet, b :: rest =>
    if ¬ isHomogeneous b then
      1 + wahRunBound true rest
    else if prevHet then
      1 + wahRunBound false rest
    else
      wahRunBound false rest

private theorem wahRunBound_false_le_true {m : ℕ} (L : List (BitVec m)) :
    wahRunBound false L ≤ wahRunBound true L := by
  cases L with
  | nil => simp [wahRunBound]
  | cons b rest =>
    simp only [wahRunBound]
    split_ifs <;> omega

private theorem wahRunBound_replicate_hom {m : ℕ} {b : BitVec m} (hb : isHomogeneous b) :
    ∀ (r : ℕ) (L : List (BitVec m)),
      wahRunBound false (List.replicate r b ++ L) = wahRunBound false L := by
  intro r L
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, wahRunBound]
    simp only [not_not.mpr hb, ↓reduceIte, Bool.false_eq_true]
    exact ih

private theorem wahRunBound_word_le {w : ℕ} (wd : WAHWord w) (L : List (BitVec (w - 1))) :
    wahRunBound true (wd.decodeBlocks ++ L) ≤ 1 + wahRunBound true L := by
  cases wd with
  | literal bits =>
    simp only [WAHWord.decodeBlocks, List.cons_append, List.nil_append, wahRunBound]
    have := wahRunBound_false_le_true L
    split_ifs <;> omega
  | fill bit runLen =>
    simp only [WAHWord.decodeBlocks]
    set fb : BitVec (w - 1) := if bit then BitVec.allOnes (w - 1) else 0#(w - 1)
    have hfb : isHomogeneous fb := by
      cases bit <;> simp [fb, isHomogeneous]
    cases hr : runLen.val with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      omega
    | succ r =>
      rw [List.replicate_succ, List.cons_append, wahRunBound]
      simp only [not_not.mpr hfb, ↓reduceIte]
      rw [wahRunBound_replicate_hom hfb r L]
      have := wahRunBound_false_le_true L
      omega

private theorem wahRunBound_le_length {w : ℕ} (B : WAHBitmap w) :
    wahRunBound true (decodeBlocks B) ≤ B.length := by
  induction B with
  | nil => simp [decodeBlocks, wahRunBound]
  | cons wd rest ih =>
    simp only [decodeBlocks, List.flatMap_cons, List.length_cons]
    have h1 := wahRunBound_word_le wd (decodeBlocks rest)
    have h2 : rest.flatMap WAHWord.decodeBlocks = decodeBlocks rest := rfl
    rw [h2]
    omega

private theorem wahRunBound_alternating {m : ℕ} :
    ∀ (k : ℕ) (L : List (BitVec m)),
      2 * k - 1 ≤ L.length →
      (∀ j < k, ¬ isHomogeneous (L[2 * j]?.getD (0#m))) →
      (∀ j, 2 * j + 1 < 2 * k - 1 → isHomogeneous (L[2 * j + 1]?.getD (0#m))) →
      2 * k - 1 ≤ wahRunBound false L := by
  intro k
  induction k with
  | zero => intro _ _ _ _; omega
  | succ k ih =>
    intro L hlen hhet hhom
    cases k with
    | zero =>
      cases L with
      | nil => simp at hlen
      | cons b₀ rest =>
        have hb₀ : ¬ isHomogeneous b₀ := by simpa using hhet 0 (by omega)
        simp only [wahRunBound, hb₀, not_false_eq_true, ↓reduceIte]
        omega
    | succ k' =>
      cases L with
      | nil => simp at hlen; omega
      | cons b₀ rest₁ =>
        cases rest₁ with
        | nil => simp at hlen
        | cons b₁ rest₂ =>
          have hb₀ : ¬ isHomogeneous b₀ := by simpa using hhet 0 (by omega)
          have hb₁ : isHomogeneous b₁ := by simpa using hhom 0 (by omega)
          have hrec := ih rest₂ (by simp at hlen; omega)
            (fun j hj ↦ by
              have h := hhet (j + 1) (by omega)
              have hidx : 2 * (j + 1) = 2 * j + 2 := by omega
              rw [hidx] at h
              simpa using h)
            (fun j hj ↦ by
              have h := hhom (j + 1) (by omega)
              have hidx : 2 * (j + 1) + 1 = 2 * j + 1 + 2 := by omega
              rw [hidx] at h
              simpa using h)
          simp only [wahRunBound, hb₀, not_false_eq_true, ↓reduceIte, not_not.mpr hb₁]
          omega

/-- Section 1 WAH Lower Bound (`main.tex:149,154`): ANY WAH bitmap of word width `w ≥ 4`
representing the sparse set `{0, 2(w - 1), ..., 2(k - 1)(w - 1)}` (`k ≥ 1`) requires at least
`2k - 1` words, i.e., at least `(2k - 1) * w` bits (`2w` bits per additional integer). -/
theorem lowerBound_sparseProgression {w k : ℕ} (hw : 4 ≤ w) (hk : 1 ≤ k)
    (B : WAHBitmap w) (hdec : decodeSet B = sparseProgression w k) :
    2 * k - 1 ≤ B.length ∧ (2 * k - 1) * w ≤ storageBits B := by
  obtain ⟨hlen, hhet, hhom⟩ := blocks_of_decode_sparse hw hk hdec
  have h1 : 2 * k - 1 ≤ wahRunBound false (decodeBlocks B) :=
    wahRunBound_alternating k (decodeBlocks B) hlen hhet hhom
  have h2 := wahRunBound_false_le_true (decodeBlocks B)
  have h3 := wahRunBound_le_length B
  have hlenB : 2 * k - 1 ≤ B.length := by omega
  exact ⟨hlenB, Nat.mul_le_mul_right w hlenB⟩

/-- Explicit WAH encoding of `{0, 2(w - 1), ..., 2(k - 1)(w - 1)}` (`main.tex:149`):
alternates a literal word `1#(w - 1)` and a 1-word zero fill word. -/
def sparseEncoding (w : ℕ) (hw : 4 ≤ w) : ℕ → WAHBitmap w
  | 0 => []
  | 1 => [.literal (1#(w - 1))]
  | k + 2 =>
    .literal (1#(w - 1)) ::
      .fill false ⟨1, lt_of_lt_of_le (by omega : 1 < 2 ^ 2)
        (Nat.pow_le_pow_right (by omega) (by omega))⟩ ::
      sparseEncoding w hw (k + 1)

private theorem sparseEncoding_decodeBlocks {w : ℕ} (hw : 4 ≤ w) (k : ℕ) (hk : 1 ≤ k) :
    (decodeBlocks (sparseEncoding w hw k)).length = 2 * k - 1 ∧
      ∀ m < 2 * k - 1,
        (decodeBlocks (sparseEncoding w hw k))[m]? =
          some (if m % 2 = 0 then 1#(w - 1) else 0#(w - 1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨by simp [sparseEncoding, decodeBlocks, WAHWord.decodeBlocks], ?_⟩
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simp [sparseEncoding, decodeBlocks, WAHWord.decodeBlocks]
    | succ k' =>
      have hrec := ih (by omega)
      have hdec : decodeBlocks (sparseEncoding w hw (k' + 2)) =
          1#(w - 1) :: 0#(w - 1) :: decodeBlocks (sparseEncoding w hw (k' + 1)) := by
        simp [sparseEncoding, decodeBlocks, WAHWord.decodeBlocks]
      rw [hdec]
      refine ⟨by simp [hrec.1]; omega, ?_⟩
      intro m hm
      cases m with
      | zero => simp
      | succ m₁ =>
        cases m₁ with
        | zero => simp
        | succ m₂ =>
          have hmod : (m₂ + 2) % 2 = m₂ % 2 := by omega
          simpa [hmod] using hrec.2 m₂ (by omega)

/-- Exact length and bit storage of `WAHBitmap.sparseEncoding`: `2k - 1` words (`(2k - 1) * w`
bits), matching `lowerBound_sparseProgression` tightly (`main.tex:149,154`). -/
theorem sparseEncoding_storageBits {w k : ℕ} (hw : 4 ≤ w) (hk : 1 ≤ k) :
    (sparseEncoding w hw k).length = 2 * k - 1 ∧
      storageBits (sparseEncoding w hw k) = (2 * k - 1) * w := by
  have hlen : (sparseEncoding w hw k).length = 2 * k - 1 := by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [sparseEncoding, List.length_cons]
        have := ih (by omega)
        omega
  exact ⟨hlen, by unfold storageBits; rw [hlen]⟩

/-- Correctness of `WAHBitmap.sparseEncoding`: decodes to the exact set
`{0, 2(w - 1), ..., 2(k - 1)(w - 1)}`. -/
theorem sparseEncoding_decodeSet {w k : ℕ} (hw : 4 ≤ w) (hk : 1 ≤ k) :
    decodeSet (sparseEncoding w hw k) = sparseProgression w k := by
  obtain ⟨hlen, hblk⟩ := sparseEncoding_decodeBlocks hw k hk
  have hw1 : 0 < w - 1 := by omega
  ext i
  rw [decodeSet, mem_blocksToSet_iff, hlen, mem_sparseProgression_iff]
  constructor
  · rintro ⟨hilt, hgb⟩
    have hdiv_lt : i / (w - 1) < 2 * k - 1 := (Nat.div_lt_iff_lt_mul hw1).mpr hilt
    have hi_eq : i = (i / (w - 1)) * (w - 1) + i % (w - 1) := by
      have := (Nat.div_add_mod i (w - 1)).symm
      linarith [Nat.mul_comm (w - 1) (i / (w - 1))]
    rw [hi_eq, blocksGetBit_block_offset _ _ _ (Nat.mod_lt i hw1),
      hblk _ hdiv_lt] at hgb
    dsimp only at hgb
    split_ifs at hgb with hev
    · rw [BitVec.getLsbD_one] at hgb
      have hmod0 : i % (w - 1) = 0 := by simpa [hw1] using hgb
      have hdiv_ev : 2 * ((i / (w - 1)) / 2) = i / (w - 1) := by omega
      refine ⟨(i / (w - 1)) / 2, by omega, ?_⟩
      rw [hdiv_ev]
      omega
    · rw [BitVec.getLsbD_zero] at hgb
      exact Bool.noConfusion hgb
  · rintro ⟨j, hj, rfl⟩
    have hlt : 2 * j * (w - 1) < (2 * k - 1) * (w - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hw1
    refine ⟨hlt, ?_⟩
    have h0 := blocksGetBit_block_offset (decodeBlocks (sparseEncoding w hw k))
      (2 * j) 0 hw1
    simp only [add_zero] at h0
    rw [h0, hblk (2 * j) (by omega)]
    simp [hw1]

end WAHBitmap

/-! ### Concise Bitmap Format (`main.tex:149-154`) -/

/-- A single `w`-bit Concise word (`main.tex:149-152`):
- `literal bits`: MSB = `0`, low `w - 1` bits hold a literal block;
- `fill bit pos runLen`: MSB = `1`, second MSB = `bit`, `⌈log₂ w⌉` position bits `pos ∈ [0, w)`,
  and `w - 2 - ⌈log₂ w⌉` run-length bits `runLen`. -/
inductive ConciseWord (w : ℕ) where
  /-- Literal word carrying `w - 1` payload bits (MSB = 0). -/
  | literal (bits : BitVec (w - 1))
  /-- Coded fill word with fill bit, position `p ∈ [0, w)`, and run length `r`
  (`main.tex:150-152`). -/
  | fill (bit : Bool) (pos : Fin w) (runLen : Fin (2 ^ (w - 2 - Nat.clog 2 w)))
  deriving DecidableEq

namespace ConciseWord

/-- Pack a `ConciseWord w` into its exact `w`-bit wire representation (`main.tex:150-152`). -/
def toBitVec {w : ℕ} : ConciseWord w → BitVec w
  | .literal bits => BitVec.ofNat w bits.toNat
  | .fill bit pos runLen =>
    BitVec.ofNat w (2 ^ (w - 1) + (if bit then 2 ^ (w - 2) else 0) +
      pos.val * 2 ^ (w - 2 - Nat.clog 2 w) + runLen.val)

/-- Decode a `w`-bit machine word into `Option (ConciseWord w)` (returns `none` only when the
position field falls in `[w, 2^⌈log₂ w⌉)`, which is empty when `w` is a power of 2 such as `32`). -/
def ofBitVec {w : ℕ} (x : BitVec w) : Option (ConciseWord w) :=
  if x.getLsbD (w - 1) then
    let rBits := w - 2 - Nat.clog 2 w
    let pVal := (x.toNat / 2 ^ rBits) % 2 ^ (Nat.clog 2 w)
    if hp : pVal < w then
      some (.fill (x.getLsbD (w - 2)) ⟨pVal, hp⟩
        ⟨x.toNat % 2 ^ rBits, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
    else
      none
  else
    some (.literal (BitVec.ofNat (w - 1) x.toNat))

/-- Exact round-trip decoding of `ConciseWord.toBitVec`: every `ConciseWord w` embeds faithfully
into `w` bits (`main.tex:150-152`). -/
theorem ofBitVec_toBitVec {w : ℕ} (hw : 2 + Nat.clog 2 w ≤ w) (wd : ConciseWord w) :
    ofBitVec (toBitVec wd) = some wd := by
  cases wd with
  | literal bits =>
    have hlt1 : bits.toNat < 2 ^ (w - 1) := bits.isLt
    have hlt2 : bits.toNat < 2 ^ w :=
      lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) (by omega))
    have htoNat : (BitVec.ofNat w bits.toNat).toNat = bits.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
    have hmsb : (BitVec.ofNat w bits.toNat).getLsbD (w - 1) = false := by
      rw [← BitVec.testBit_toNat, htoNat, Nat.testBit_lt_two_pow hlt1]
    unfold ofBitVec toBitVec
    simp only [hmsb, Bool.false_eq_true, ↓reduceIte, htoNat, Option.some.injEq, literal.injEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
  | fill bit pos runLen =>
    dsimp only [toBitVec]
    let pBits := Nat.clog 2 w
    let rBits := w - 2 - pBits
    let R := 2 ^ rBits
    let P := 2 ^ pBits
    let A := 2 ^ (w - 2)
    have hR : 0 < R := Nat.two_pow_pos _
    have hA : 0 < A := Nat.two_pow_pos _
    have h2A : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
    have hP : w ≤ P := Nat.le_pow_clog (by omega) w
    have hA_eq : A = P * R := by
      have hexp : w - 2 = pBits + rBits := by omega
      rw [show A = 2 ^ (w - 2) from rfl, hexp, pow_add]
    have h2 : 2 ^ (w - 1) = 2 * A := by
      have : w - 1 = (w - 2) + 1 := by omega
      rw [this, pow_succ]; ring
    have h4 : 2 ^ w = 4 * A := by
      have : w = (w - 2) + 2 := by omega
      rw [this, pow_add]; ring
    have hp_lt : pos.val < P := lt_of_lt_of_le pos.isLt hP
    have hr_lt : runLen.val < R := runLen.isLt
    have hlow_lt : pos.val * R + runLen.val < A := by
      rw [hA_eq]
      have h1 : (pos.val + 1) * R ≤ P * R := Nat.mul_le_mul_right R (by omega)
      have h2' : (pos.val + 1) * R = pos.val * R + R := by ring
      omega
    let N := 2 ^ (w - 1) + (if bit then A else 0) + pos.val * R + runLen.val
    have hN_lt : N < 2 ^ w := by cases bit <;> dsimp [N] <;> omega
    have htoNat : (BitVec.ofNat w N).toNat = N := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN_lt]
    have hmsb : (BitVec.ofNat w N).getLsbD (w - 1) = true := by
      rw [← BitVec.testBit_toNat, htoNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hrem : (if bit then A else 0) + (pos.val * R + runLen.val) < 2 ^ (w - 1) := by
        cases bit <;> omega
      have hEq : N = 2 ^ (w - 1) * 1 + ((if bit then A else 0) + (pos.val * R + runLen.val)) := by
        dsimp [N]; ring
      have hdiv : N / 2 ^ (w - 1) = 1 := by
        rw [hEq, Nat.mul_add_div h2A, Nat.div_eq_of_lt hrem, add_zero]
      rw [hdiv]; rfl
    have hbit2 : (BitVec.ofNat w N).getLsbD (w - 2) = bit := by
      rw [← BitVec.testBit_toNat, htoNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases bit
      · have hEq : N = A * 2 + (pos.val * R + runLen.val) := by dsimp [N]; omega
        have hdiv : N / A = 2 := by
          rw [hEq, Nat.mul_add_div hA, Nat.div_eq_of_lt hlow_lt, add_zero]
        rw [show 2 ^ (w - 2) = A from rfl, hdiv]; rfl
      · have hEq : N = A * 3 + (pos.val * R + runLen.val) := by dsimp [N]; omega
        have hdiv : N / A = 3 := by
          rw [hEq, Nat.mul_add_div hA, Nat.div_eq_of_lt hlow_lt, add_zero]
        rw [show 2 ^ (w - 2) = A from rfl, hdiv]; rfl
    have hN_decomp : N = R * ((if bit then 3 else 2) * P + pos.val) + runLen.val := by
      cases bit <;> dsimp [N] <;> rw [h2, hA_eq] <;> ring
    have hdivR : N / R = (if bit then 3 else 2) * P + pos.val := by
      rw [hN_decomp, Nat.mul_add_div hR, Nat.div_eq_of_lt hr_lt, add_zero]
    have hmodP : (N / R) % P = pos.val := by
      rw [hdivR, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp_lt]
    have hmodR : N % R = runLen.val := by
      rw [hN_decomp, Nat.mul_comm R _, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    change ofBitVec (BitVec.ofNat w N) = some (.fill bit pos runLen)
    unfold ofBitVec
    simp only [hmsb, ↓reduceIte, hbit2, htoNat]
    have hlt_w : (N / R) % P < w := by rw [hmodP]; exact pos.isLt
    change (if hp : (N / R) % P < w then
      some (fill bit ⟨(N / R) % P, hp⟩ ⟨N % R, _⟩) else none) = some (fill bit pos runLen)
    simp only [hlt_w, ↓reduceDIte, Option.some.injEq, fill.injEq, true_and]
    exact ⟨Fin.ext hmodP, Fin.ext hmodR⟩

/-- Decode a single Concise word into its sequence of `(w - 1)`-bit blocks (`main.tex:152`):
- `pos = 0`: `runLen + 1` homogeneous fill words;
- `pos = p + 1`: one fill word with bit `p` flipped, followed by `runLen` homogeneous fill words. -/
def decodeBlocks {w : ℕ} : ConciseWord w → List (BitVec (w - 1))
  | .literal bits => [bits]
  | .fill bit pos runLen =>
    let fillBlock : BitVec (w - 1) := if bit then BitVec.allOnes (w - 1) else 0#(w - 1)
    if pos.val = 0 then
      List.replicate (runLen.val + 1) fillBlock
    else
      (fillBlock ^^^ (1#(w - 1) <<< (pos.val - 1))) :: List.replicate runLen.val fillBlock

end ConciseWord

/-- A Concise-compressed bitmap of `w`-bit words (`main.tex:149-154`). -/
abbrev ConciseBitmap (w : ℕ) := List (ConciseWord w)

namespace ConciseBitmap

/-- Decode a Concise bitmap into its sequence of `(w - 1)`-bit blocks. -/
def decodeBlocks {w : ℕ} (B : ConciseBitmap w) : List (BitVec (w - 1)) :=
  B.flatMap ConciseWord.decodeBlocks

/-- The finite set of set-bit positions represented by a Concise bitmap. -/
def decodeSet {w : ℕ} (B : ConciseBitmap w) : Finset ℕ :=
  blocksToSet (decodeBlocks B)

/-- Total bit storage used by a Concise bitmap (`w` bits per word, `main.tex:150-154`). -/
def storageBits {w : ℕ} (B : ConciseBitmap w) : ℕ :=
  B.length * w

/-- Number of heterogeneous blocks in a block list. -/
private def hetCount {m : ℕ} (L : List (BitVec m)) : ℕ :=
  (L.filter fun b ↦ decide (¬ isHomogeneous b)).length

private theorem hetCount_replicate_hom {m : ℕ} {b : BitVec m} (hb : isHomogeneous b) (r : ℕ) :
    hetCount (List.replicate r b) = 0 := by
  induction r with
  | zero => simp [hetCount]
  | succ r ih =>
    unfold hetCount at ih ⊢
    rw [List.replicate_succ, List.filter_cons]
    simp only [not_not.mpr hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ih

private theorem hetCount_word_le_one {w : ℕ} (wd : ConciseWord w) :
    hetCount wd.decodeBlocks ≤ 1 := by
  cases wd with
  | literal bits =>
    unfold hetCount ConciseWord.decodeBlocks
    dsimp only
    rw [List.filter_cons, List.filter_nil]
    split_ifs <;> simp
  | fill bit pos runLen =>
    unfold ConciseWord.decodeBlocks
    dsimp only
    set fb : BitVec (w - 1) := if bit then BitVec.allOnes (w - 1) else 0#(w - 1)
    have hfb : isHomogeneous fb := by cases bit <;> simp [fb, isHomogeneous]
    split_ifs
    · rw [hetCount_replicate_hom hfb]; omega
    · unfold hetCount
      rw [List.filter_cons]
      have htl := hetCount_replicate_hom hfb runLen.val
      unfold hetCount at htl
      split_ifs
      · simp only [List.length_cons, htl]; omega
      · simp only [htl]; omega

private theorem hetCount_le_length {w : ℕ} (B : ConciseBitmap w) :
    hetCount (decodeBlocks B) ≤ B.length := by
  induction B with
  | nil => simp [decodeBlocks, hetCount]
  | cons wd rest ih =>
    have hcat : hetCount (wd.decodeBlocks ++ decodeBlocks rest) =
        hetCount wd.decodeBlocks + hetCount (decodeBlocks rest) := by
      simp [hetCount, List.filter_append, List.length_append]
    simp only [decodeBlocks, List.flatMap_cons, List.length_cons]
    have h2 : rest.flatMap ConciseWord.decodeBlocks = decodeBlocks rest := rfl
    rw [h2, hcat]
    have h1 := hetCount_word_le_one wd
    omega

private theorem hetCount_eq_card_filter {m : ℕ} (L : List (BitVec m)) :
    hetCount L = (Finset.univ.filter (fun i : Fin L.length ↦ ¬ isHomogeneous L[i.val])).card := by
  induction L with
  | nil => simp [hetCount]
  | cons b tl ih =>
    rw [Finset.card_filter]
    change hetCount (b :: tl) =
      ∑ i : Fin (tl.length + 1), if ¬ isHomogeneous (b :: tl)[i.val] then 1 else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      ← Finset.card_filter, ← ih]
    unfold hetCount
    rw [List.filter_cons]
    by_cases hb : isHomogeneous b
    · simp only [hb, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
    · simp only [hb, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
      omega

private theorem hetCount_ge_of_even_het {m : ℕ} (k : ℕ) (L : List (BitVec m))
    (hlen : 2 * k - 1 ≤ L.length)
    (hhet : ∀ j < k, ¬ isHomogeneous (L[2 * j]?.getD (0#m))) :
    k ≤ hetCount L := by
  rw [hetCount_eq_card_filter]
  let f : Fin k → Fin L.length := fun j ↦ ⟨2 * j.val, by omega⟩
  have hsub : (Finset.univ.image f) ⊆
      Finset.univ.filter (fun i : Fin L.length ↦ ¬ isHomogeneous L[i.val]) := by
    intro i hi
    rw [Finset.mem_image] at hi
    rcases hi with ⟨j, _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    have h := hhet j.val j.isLt
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
    exact h
  have hinj : Function.Injective f := by
    intro a b hab
    have hval : 2 * a.val = 2 * b.val := congrArg Fin.val hab
    exact Fin.ext (by omega)
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Section 1 Concise Lower Bound (`main.tex:149-154`): ANY Concise bitmap of word width `w ≥ 4`
representing `{0, 2(w - 1), ..., 2(k - 1)(w - 1)}` (`k ≥ 1`) requires at least `k` words, i.e.,
at least `k * w` bits (`32` bits/integer when `w = 32`). -/
theorem lowerBound_sparseProgression {w k : ℕ} (hw : 4 ≤ w) (hk : 1 ≤ k)
    (B : ConciseBitmap w) (hdec : decodeSet B = sparseProgression w k) :
    k ≤ B.length ∧ k * w ≤ storageBits B := by
  obtain ⟨hlen, hhet, _⟩ := blocks_of_decode_sparse hw hk hdec
  have h1 := hetCount_ge_of_even_het k (decodeBlocks B) hlen hhet
  have h2 := hetCount_le_length B
  have hlenB : k ≤ B.length := by omega
  exact ⟨hlenB, Nat.mul_le_mul_right w hlenB⟩

/-- Explicit Concise encoding of `{0, 2(w - 1), ..., 2(k - 1)(w - 1)}` (`main.tex:152-154`):
`k` identical fill words `(bit = false, p = 1, r = 1)`, each decoding to
`[1#(w - 1), 0#(w - 1)]`. -/
def sparseEncoding (w : ℕ) (hw : 3 + Nat.clog 2 w ≤ w) (k : ℕ) : ConciseBitmap w :=
  List.replicate k (.fill false ⟨1, by omega⟩
    ⟨1, lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))⟩)

private theorem sparseEncoding_decodeBlocks {w : ℕ} (hw : 3 + Nat.clog 2 w ≤ w) (k : ℕ) :
    (decodeBlocks (sparseEncoding w hw k)).length = 2 * k ∧
      ∀ m < 2 * k,
        (decodeBlocks (sparseEncoding w hw k))[m]? =
          some (if m % 2 = 0 then 1#(w - 1) else 0#(w - 1)) := by
  induction k with
  | zero =>
    exact ⟨by simp [sparseEncoding, decodeBlocks], fun m hm ↦ by omega⟩
  | succ k ih =>
    have hword : (ConciseWord.fill false ⟨1, by omega⟩
        ⟨1, lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by omega) (by omega))⟩ : ConciseWord w).decodeBlocks =
        [1#(w - 1), 0#(w - 1)] := by
      simp [ConciseWord.decodeBlocks]
    have hdec : decodeBlocks (sparseEncoding w hw (k + 1)) =
        1#(w - 1) :: 0#(w - 1) :: decodeBlocks (sparseEncoding w hw k) := by
      simp [sparseEncoding, decodeBlocks, List.replicate_succ, hword]
    rw [hdec]
    refine ⟨by simp [ih.1]; omega, ?_⟩
    intro m hm
    cases m with
    | zero => simp
    | succ m₁ =>
      cases m₁ with
      | zero => simp
      | succ m₂ =>
        have hmod : (m₂ + 2) % 2 = m₂ % 2 := by omega
        simpa [hmod] using ih.2 m₂ (by omega)

/-- Exact length and bit storage of `ConciseBitmap.sparseEncoding`: `k` words (`k * w` bits),
matching `lowerBound_sparseProgression` tightly (`main.tex:154`). -/
theorem sparseEncoding_storageBits {w : ℕ} (hw : 3 + Nat.clog 2 w ≤ w) (k : ℕ) :
    (sparseEncoding w hw k).length = k ∧
      storageBits (sparseEncoding w hw k) = k * w := by
  simp [sparseEncoding, storageBits]

/-- Correctness of `ConciseBitmap.sparseEncoding`: decodes to the exact set
`{0, 2(w - 1), ..., 2(k - 1)(w - 1)}` (`main.tex:154`). -/
theorem sparseEncoding_decodeSet {w : ℕ} (hw : 3 + Nat.clog 2 w ≤ w) (hw4 : 4 ≤ w) (k : ℕ) :
    decodeSet (sparseEncoding w hw k) = sparseProgression w k := by
  obtain ⟨hlen, hblk⟩ := sparseEncoding_decodeBlocks hw k
  have hw1 : 0 < w - 1 := by omega
  ext i
  rw [decodeSet, mem_blocksToSet_iff, hlen, mem_sparseProgression_iff]
  constructor
  · rintro ⟨hilt, hgb⟩
    have hdiv_lt : i / (w - 1) < 2 * k := (Nat.div_lt_iff_lt_mul hw1).mpr hilt
    have hi_eq : i = (i / (w - 1)) * (w - 1) + i % (w - 1) := by
      have := (Nat.div_add_mod i (w - 1)).symm
      linarith [Nat.mul_comm (w - 1) (i / (w - 1))]
    rw [hi_eq, blocksGetBit_block_offset _ _ _ (Nat.mod_lt i hw1),
      hblk _ hdiv_lt] at hgb
    dsimp only at hgb
    split_ifs at hgb with hev
    · rw [BitVec.getLsbD_one] at hgb
      have hmod0 : i % (w - 1) = 0 := by simpa [hw1] using hgb
      have hdiv_ev : 2 * ((i / (w - 1)) / 2) = i / (w - 1) := by omega
      refine ⟨(i / (w - 1)) / 2, by omega, ?_⟩
      rw [hdiv_ev]
      omega
    · rw [BitVec.getLsbD_zero] at hgb
      exact Bool.noConfusion hgb
  · rintro ⟨j, hj, rfl⟩
    have hlt : 2 * j * (w - 1) < 2 * k * (w - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hw1
    refine ⟨hlt, ?_⟩
    have h0 := blocksGetBit_block_offset (decodeBlocks (sparseEncoding w hw k))
      (2 * j) 0 hw1
    simp only [add_zero] at h0
    rw [h0, hblk (2 * j) (by omega)]
    simp [hw1]

end ConciseBitmap

/-! ### Side-by-Side Comparison of WAH, Concise, and Roaring at `w = 32` -/

/-- Helper lemma: `Array.ofFn f` is strictly sorted whenever `f` is strictly monotone. -/
theorem arrayOfFn_pairwise_lt {n : ℕ} (f : Fin n → Fin (2 ^ 16)) (hf : StrictMono f) :
    (Array.ofFn f).toList.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < n := by simpa using hi
  have hj' : j < n := by simpa using hj
  simpa [Array.getElem_ofFn] using hf (show (⟨i, hi'⟩ : Fin n) < ⟨j, hj'⟩ by exact hij)

/-- Roaring bitmap storing `{0, 62, 124, ..., 62 * (k - 1)}` for `1 ≤ k ≤ 1057` inside a single
array container (`main.tex:164,199-201`). -/
def roaringSparse62 (k : ℕ) (hk : k ≤ 1057) : RoaringBitmap :=
  if k = 0 then
    RoaringBitmap.empty
  else
    ⟨#[⟨⟨0, by omega⟩, .array ⟨Array.ofFn (fun i : Fin k ↦ ⟨62 * i.val, by omega⟩)⟩⟩]⟩

theorem roaringSparse62_wellFormed {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 1057) :
    (roaringSparse62 k hk2).WellFormed := by
  have hk0 : k ≠ 0 := by omega
  unfold roaringSparse62
  simp only [hk0, ↓reduceIte]
  rw [RoaringBitmap.wellFormed_iff]
  refine ⟨by simp, ?_⟩
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  rw [Container.wellFormed_array_iff, ArrayContainer.wellFormed_iff, ArrayContainer.sorted_iff]
  refine ⟨arrayOfFn_pairwise_lt _ (fun a b hab ↦ by
    change 62 * a.val < 62 * b.val; exact Nat.mul_lt_mul_of_pos_left hab (by omega)), ?_, ?_⟩
  · simp; omega
  · simp [roaringThreshold_eq]; omega

theorem roaringSparse62_toFinset_val {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 1057) :
    (roaringSparse62 k hk2).toFinset.image Fin.val = sparseProgression 32 k := by
  have hk0 : k ≠ 0 := by omega
  ext n
  simp only [Finset.mem_image, RoaringBitmap.mem_toFinset_iff, mem_sparseProgression_iff]
  unfold roaringSparse62
  simp only [hk0, ↓reduceIte, List.mem_singleton, exists_eq_left,
    Container.toFinset_array, ArrayContainer.mem_toFinset_iff]
  constructor
  · rintro ⟨x, ⟨hhi, hlo⟩, rfl⟩
    rw [Array.mem_toList_iff, Array.mem_ofFn] at hlo
    rcases hlo with ⟨j, hj⟩
    have hhi0 : x.val / 2 ^ 16 = 0 := by
      have := congrArg Fin.val hhi; rwa [val_high16] at this
    have hlo0 : x.val % 2 ^ 16 = 62 * j.val := by
      have := congrArg Fin.val hj.symm; rwa [val_low16] at this
    refine ⟨j.val, j.isLt, ?_⟩
    omega
  · rintro ⟨j, hj, rfl⟩
    have hlt : 2 * j * (32 - 1) < 2 ^ 32 := by omega
    refine ⟨⟨2 * j * (32 - 1), hlt⟩, ⟨?_, ?_⟩, rfl⟩
    · ext; simp only [val_high16]; omega
    · rw [Array.mem_toList_iff, Array.mem_ofFn]
      refine ⟨⟨j, hj⟩, ?_⟩
      ext; simp only [val_low16]; omega

theorem roaringSparse62_payloadBits {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 1057) :
    (roaringSparse62 k hk2).payloadBits = 16 * k ∧ (roaringSparse62 k hk2).card = k := by
  have hk0 : k ≠ 0 := by omega
  unfold roaringSparse62
  simp only [hk0, ↓reduceIte, RoaringBitmap.payloadBits_eq_sum, RoaringBitmap.card_eq_sum,
    List.map_singleton, List.sum_singleton, Container.payloadBits_array,
    Container.card_array, ArrayContainer.payloadBits_eq, ArrayContainer.card_eq_size,
    Array.size_ofFn, and_self]

/-- Section 1 Analytical Space Comparison at `w = 32` (`main.tex:153-154,164`):
on the sparse set `S_k = {0, 62, 124, ..., 62 * (k - 1)}` (`1 ≤ k ≤ 1057`),
1. WAH encodes `S_k` in `(2k - 1) * 32 = 64k - 32` bits, and NO WAH encoding uses fewer bits;
2. Concise encodes `S_k` in `32k` bits (half of WAH asymptotically), and NO Concise encoding uses
   fewer bits;
3. Roaring encodes `S_k` in a well-formed array container using `16k` payload bits (exactly half
   of Concise's optimal bit usage). -/
theorem wah_concise_roaring_comparison_32 {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 1057) :
    let hw32 : 3 + Nat.clog 2 32 ≤ 32 := by decide
    let W := WAHBitmap.sparseEncoding 32 (by omega) k
    let C := ConciseBitmap.sparseEncoding 32 hw32 k
    let R := roaringSparse62 k hk2
    W.decodeSet = sparseProgression 32 k ∧
      W.storageBits = 64 * k - 32 ∧
      (∀ B : WAHBitmap 32, B.decodeSet = sparseProgression 32 k → 64 * k - 32 ≤ B.storageBits) ∧
      C.decodeSet = sparseProgression 32 k ∧
      C.storageBits = 32 * k ∧
      (∀ B : ConciseBitmap 32, B.decodeSet = sparseProgression 32 k → 32 * k ≤ B.storageBits) ∧
      R.WellFormed ∧
      R.toFinset.image Fin.val = sparseProgression 32 k ∧
      R.payloadBits = 16 * k ∧
      2 * R.payloadBits = C.storageBits := by
  have hw32 : 3 + Nat.clog 2 32 ≤ 32 := by decide
  have hW_dec := WAHBitmap.sparseEncoding_decodeSet (w := 32) (by omega) hk1
  have hW_bits := (WAHBitmap.sparseEncoding_storageBits (w := 32) (by omega) hk1).2
  have hC_dec := ConciseBitmap.sparseEncoding_decodeSet (w := 32) hw32 (by omega) k
  have hC_bits := (ConciseBitmap.sparseEncoding_storageBits (w := 32) hw32 k).2
  have hR_wf := roaringSparse62_wellFormed hk1 hk2
  have hR_set := roaringSparse62_toFinset_val hk1 hk2
  have hR_bits := (roaringSparse62_payloadBits hk1 hk2).1
  refine ⟨hW_dec, by omega, ?_, hC_dec, by omega, ?_, hR_wf, hR_set, hR_bits, by omega⟩
  · intro B hB
    have h := (WAHBitmap.lowerBound_sparseProgression (w := 32) (by omega) hk1 B hB).2
    omega
  · intro B hB
    have h := (ConciseBitmap.lowerBound_sparseProgression (w := 32) (by omega) hk1 B hB).2
    omega

end Papers.arxiv_1402_6407
