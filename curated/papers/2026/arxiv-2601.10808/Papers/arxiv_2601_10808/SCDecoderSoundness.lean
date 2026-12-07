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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Papers.arxiv_2601_10808.SCDecoderCorrectness

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_10808.LayerVectors

/-!
# Top-Level Soundness of the LLR-Domain SC Decoder (Algorithm 1)

This module proves top-level soundness for Algorithm 1 (`scDecodeCodeword`)
from Section 3.4 of Mikhail Chernikov and Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+
Polar Codes"* (`arXiv:2601.10808v2`):

1. **Channel LLR initialization**: `initSCState_leftLLR_spec` and `initSCState_nodePreInv` verify
   that `initSCState m W y` establishes the root precondition `NodePreInv spec W y u 0 1`.
2. **Decoder equivalence and codebook membership**: `isValidMessage_seqSCDecodeMsg`,
   `scDecodeCodeword_eq_seqSCDecodeCodeword`, and `scDecodeCodeword_mem_absLinearCode` show that
   for any `ABSCodeSpec m` and strictly positive channel `W`, `scDecodeCodeword spec W y` equals
   `seqSCDecodeCodeword spec W y` and belongs to `absLinearCode spec`.
3. **Non-vacuity witness**: `exists_fig2CodeSpec_bsc_scDecode_sound` instantiates top-level SC
   soundness on the $(8, 4)$ ABS+ polar code `fig2CodeSpec` over
   `InformationTheory.binarySymmetricChannel (1 / 5)` with a non-zero decoded codeword.

## Main declarations

* `Papers.arxiv_2601_10808.initSCState_leftLLR_spec`,
  `Papers.arxiv_2601_10808.initSCState_nodePreInv`
* `Papers.arxiv_2601_10808.isValidMessage_seqSCDecodeMsg`
* `Papers.arxiv_2601_10808.scDecodeCodeword_eq_seqSCDecodeCodeword`,
  `Papers.arxiv_2601_10808.scDecodeCodeword_mem_absLinearCode`
* `Papers.arxiv_2601_10808.exists_fig2CodeSpec_bsc_scDecode_sound`

## Source correspondence

* Section 3.4, Algorithm 1: `initSCState_leftLLR_spec`,
  `scDecodeCodeword_eq_seqSCDecodeCodeword`, `scDecodeCodeword_mem_absLinearCode` (using the
  repaired Algorithms 3 and 4 at lines 633–635 and 668; see `SCDecoder.lean` and
  `Papers/arxiv_2601_10808/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2601_10808

open Matrix Finset
open scoped BigOperators

/-! ### Channel initialization and root precondition (`initSCState`) -/

/-- Channel LLR initialization invariant for `initSCState` (Algorithm 1):
for every $1 \le \beta \le 2^m$, `(initSCState m W y).leftLLR 0 beta` equals
$\ln(W(y_\beta \mid 0) / W(y_\beta \mid 1))$. -/
theorem initSCState_leftLLR_spec {Y : Type*} (m : ℕ) (W : ZMod 2 → Y → ℝ)
    (y : Fin (2 ^ m) → Y) (beta : ℕ) (hb1 : 1 ≤ beta) (hb2 : beta ≤ 2 ^ (m - 0)) :
    (initSCState m W y).leftLLR 0 beta =
      Real.log (W 0 (y ⟨beta - 1, by simp only [Nat.sub_zero] at hb2; omega⟩) /
        W 1 (y ⟨beta - 1, by simp only [Nat.sub_zero] at hb2; omega⟩)) := by
  simp only [Nat.sub_zero] at hb2
  let step : SCState → ℕ → SCState := fun st b ↦
    if h : b - 1 < 2 ^ m then
      let idx : Fin (2 ^ m) := ⟨b - 1, h⟩
      { st with leftLLR := set2D st.leftLLR 0 b (Real.log (W 0 (y idx) / W 1 (y idx))) }
    else
      st
  let P : ℕ → SCState → Prop := fun a s ↦
    ∀ (ha1 : 1 ≤ a) (ha2 : a ≤ 2 ^ m),
      s.leftLLR 0 a =
        Real.log (W 0 (y ⟨a - 1, by omega⟩) / W 1 (y ⟨a - 1, by omega⟩))
  have hfold := foldl_range'_spec (step := step) (fun _ ↦ True) (fun _ _ _ ↦ trivial) P
    (fun s b _ ha1 ha2 ↦ by
      have hlt : b - 1 < 2 ^ m := by omega
      dsimp only [step]
      simp only [hlt, ↓reduceDIte, set2D_apply, and_self, ↓reduceIte])
    (fun s b a hab _ ha ha1 ha2 ↦ by
      dsimp only [step]
      split_ifs with hlt
      · simp only [set2D_apply]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hab h.2))]
        exact ha ha1 ha2
      · exact ha ha1 ha2)
    1 (2 ^ m) default trivial
  have hinit : initSCState m W y = (List.range' 1 (2 ^ m)).foldl step default := by
    rw [initSCState_def]
  rw [hinit]
  exact hfold.2 beta hb1 (by omega) hb1 hb2

/-- Root precondition at node `(0, 1)`: `initSCState m W y` satisfies `NodePreInv spec W y u 0 1`
for every message vector `u`. -/
theorem initSCState_nodePreInv {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) (u : Fin (2 ^ m) → ZMod 2) :
    NodePreInv spec W y u 0 1 (initSCState m W y) := by
  rw [NodePreInv_def]
  refine ⟨fun _ _ beta hb1 hb2 ↦ ⟨?_, ?_⟩, leftBoundaryInv_one 0 _⟩
  · have hlt : beta - 1 < 2 ^ m := by simp only [Nat.sub_zero] at hb2; omega
    rw [initSCState_leftLLR_spec m W y beta hb1 hb2, approxBitLLR_zero, nodeObsY_zero]
    simp only [hlt, ↓reduceDIte]
  · intro _ hil
    have hnot : ¬ (1 < (2 ^ 0 : ℕ)) := by simp
    exact False.elim (hnot hil)

/-! ### Top-level LLR-domain SC soundness and codebook membership -/

/-- The sequential LLR-domain SC message vector `seqSCDecodeMsg spec W y` vanishes at every frozen
coordinate in `spec.frozen`. -/
theorem isValidMessage_seqSCDecodeMsg {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    (W : ZMod 2 → Y → ℝ) (y : Fin (2 ^ m) → Y) :
    IsValidMessage spec (seqSCDecodeMsg spec W y) := by
  rw [isValidMessage_iff]
  intro j hj
  rw [seqSCDecodeMsg_apply]
  simp [hj]

/-- Main LLR-domain SC decoder soundness theorem (Section 3.4, Algorithms 1–5): under strict
channel positivity $W(y \mid x) > 0$, the fast recursive LLR-domain SC decoder `scDecodeCodeword`
produces the exact same codeword $\hat u_1^n G_m^{\mathrm{ABS}+}$ as bit-by-bit sequential
LLR-domain SC decoding `seqSCDecodeCodeword`. -/
theorem scDecodeCodeword_eq_seqSCDecodeCodeword {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a) (y : Fin (2 ^ m) → Y) :
    scDecodeCodeword spec W y = seqSCDecodeCodeword spec W y := by
  have hspec := decodeNodeAt_spec spec hW y m le_rfl 1 le_rfl Nat.one_le_two_pow
    (initSCState m W y) (by rw [Nat.sub_self]; exact initSCState_nodePreInv spec W y _)
  rw [NodePostInv_def, Nat.sub_self] at hspec
  ext j
  rw [scDecodeCodeword_def, decodeNode_def, Nat.sub_zero]
  have hj1 : 1 ≤ j.val + 1 := Nat.succ_pos j.val
  have hj2 : j.val + 1 ≤ 2 ^ (m - 0) := by simp only [Nat.sub_zero]; exact j.isLt
  have hres := hspec.1 le_rfl (by simp) (j.val + 1) hj1 hj2
  dsimp only
  have hzero_vec : layerVec spec.layer m (m - 0) 1 (seqSCDecodeMsg spec W y)
      ⟨j.val + 1 - 1, by simp only [Nat.sub_zero]; exact j.isLt⟩ =
      (seqSCDecodeMsg spec W y ᵥ* absGeneratorMatrix spec) j := by
    have hcongr : ∀ {d : ℕ} (hd : d = m) (idx : Fin (2 ^ d)),
        idx.val = j.val →
        layerVec spec.layer m d 1 (seqSCDecodeMsg spec W y) idx =
          layerVec spec.layer m m 1 (seqSCDecodeMsg spec W y) j := by
      intro d hd
      subst hd
      intro idx hidx
      rw [Fin.ext hidx]
    exact (hcongr (Nat.sub_zero m) ⟨j.val + 1 - 1, by simp only [Nat.sub_zero]; exact j.isLt⟩
      (Nat.add_sub_cancel j.val 1)).trans
      (congrFun (layerVec_zero_eq_vecMul spec (seqSCDecodeMsg spec W y)) j)
  rw [hres, hzero_vec, seqSCDecodeCodeword_def]

/-- Every codeword output by `scDecodeCodeword spec W y` under strict channel positivity lies in
the ABS+ linear code `absLinearCode spec`. -/
theorem scDecodeCodeword_mem_absLinearCode {Y : Type*} {m : ℕ} (spec : ABSCodeSpec m)
    {W : ZMod 2 → Y → ℝ} (hW : ∀ x a, 0 < W x a) (y : Fin (2 ^ m) → Y) :
    scDecodeCodeword spec W y ∈ absLinearCode spec := by
  rw [scDecodeCodeword_eq_seqSCDecodeCodeword spec hW y, seqSCDecodeCodeword_def,
    mem_absLinearCode_iff]
  exact ⟨seqSCDecodeMsg spec W y, isValidMessage_seqSCDecodeMsg spec W y, rfl⟩

/-! ### Concrete non-vacuity witness on Figure 2 and `binarySymmetricChannel` -/

private theorem fig2_last_row_vecMul :
    ((fun r : Fin (2 ^ 3) ↦ if r = ⟨7, by decide⟩ then (1 : ZMod 2) else 0) ᵥ*
      absGeneratorMatrix fig2CodeSpec) = fun _ ↦ 1 := by
  have hk1 : ∀ (j : Fin (2 ^ 1)),
      absGeneratorMatrixAt fig2CodeSpec.layer 1 ⟨1, by decide⟩ j = 1 := by
    intro j
    rw [absGeneratorMatrixAt_one]
    have hj_lt : (0 : Fin 1).val * 2 + j.val < 2 ^ 1 := by have := j.isLt; omega
    have h1_lt : (0 : Fin 1).val * 2 + (1 : Fin 2).val < 2 ^ 1 := by decide
    have h1eq : (⟨1, by decide⟩ : Fin (2 ^ 1)) =
        ⟨(0 : Fin 1).val * 2 + (1 : Fin 2).val, h1_lt⟩ := rfl
    have hjeq : j = ⟨(0 : Fin 1).val * 2 + j.val, hj_lt⟩ := by ext; simp
    rw [h1eq, hjeq, kroneckerRight_apply]
    simp [arikanKernel_apply]
  let x2 : Fin (2 ^ 2) → ZMod 2 := fun r ↦ if r = (3 : Fin (2 ^ 2)) then 1 else 0
  have hx2_pre : x2 ᵥ* absPreTransform fig2Layer2 = x2 := by
    ext j
    rw [vecMul_absPreTransform fig2Layer2 x2 j]
    fin_cases j <;> simp [x2]
  have hk2 : ∀ (j : Fin (2 ^ 2)),
      absGeneratorMatrixAt fig2CodeSpec.layer 2 (3 : Fin (2 ^ 2)) j = 1 := by
    intro j
    have hrow : absGeneratorMatrixAt fig2CodeSpec.layer 2 (3 : Fin (2 ^ 2)) j =
        (x2 ᵥ* absGeneratorMatrixAt fig2CodeSpec.layer 2) j := by
      simp only [Matrix.vecMul, dotProduct]
      symm
      rw [Finset.sum_eq_single (3 : Fin (2 ^ 2))]
      · simp [x2]
      · intro b _ hb; simp only [x2, hb, ↓reduceIte, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hrow, absGeneratorMatrixAt_succ, fig2CodeSpec_layer_two, ← Matrix.vecMul_vecMul, hx2_pre]
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single (3 : Fin (2 ^ 2))]
    · simp only [x2, ↓reduceIte, one_mul]
      let q : Fin (2 ^ 1) := ⟨j.val / 2, by have := j.isLt; omega⟩
      let r : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
      have h3_lt : (1 : Fin (2 ^ 1)).val * 2 + (1 : Fin 2).val < 2 ^ 2 := by decide
      have hj_lt : q.val * 2 + r.val < 2 ^ 2 := by dsimp only [q, r]; have := j.isLt; omega
      have h3eq : (3 : Fin (2 ^ 2)) =
          ⟨(1 : Fin (2 ^ 1)).val * 2 + (1 : Fin 2).val, h3_lt⟩ := rfl
      have hjeq : j = ⟨q.val * 2 + r.val, hj_lt⟩ := by ext; dsimp only [q, r]; omega
      rw [h3eq, hjeq, kroneckerRight_apply]
      rw [show (1 : Fin (2 ^ 1)) = ⟨1, by decide⟩ from rfl, hk1 q]
      simp [arikanKernel_apply]
    · intro b _ hb; simp only [x2, hb, ↓reduceIte, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  let x3 : Fin (2 ^ 3) → ZMod 2 := fun r ↦ if r = (7 : Fin (2 ^ 3)) then 1 else 0
  have hx3_pre : x3 ᵥ* absPreTransform fig2Layer3 = x3 := by
    ext j
    rw [vecMul_absPreTransform fig2Layer3 x3 j]
    fin_cases j <;> simp [x3]
  ext j
  have hx3_eq : (fun r : Fin (2 ^ 3) ↦ if r = ⟨7, by decide⟩ then (1 : ZMod 2) else 0) = x3 :=
    rfl
  rw [hx3_eq, absGeneratorMatrix_def, absGeneratorMatrixAt_succ, fig2CodeSpec_layer_three,
    ← Matrix.vecMul_vecMul, hx3_pre]
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single (7 : Fin (2 ^ 3))]
  · simp only [x3, ↓reduceIte, one_mul]
    let q : Fin (2 ^ 2) := ⟨j.val / 2, by have := j.isLt; omega⟩
    let r : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
    have h7_lt : (3 : Fin (2 ^ 2)).val * 2 + (1 : Fin 2).val < 2 ^ 3 := by decide
    have hj_lt : q.val * 2 + r.val < 2 ^ 3 := by dsimp only [q, r]; have := j.isLt; omega
    have h7eq : (7 : Fin (2 ^ 3)) =
        ⟨(3 : Fin (2 ^ 2)).val * 2 + (1 : Fin 2).val, h7_lt⟩ := rfl
    have hjeq : j = ⟨q.val * 2 + r.val, hj_lt⟩ := by ext; dsimp only [q, r]; omega
    rw [h7eq, hjeq, kroneckerRight_apply]
    rw [hk2 q]
    simp [arikanKernel_apply]
  · intro b _ hb; simp only [x3, hb, ↓reduceIte, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Non-vacuity witness for top-level LLR-domain SC decoding: on the $(8, 4)$ ABS+ polar code
`fig2CodeSpec` over `InformationTheory.binarySymmetricChannel (1 / 5)` with all-`true` channel
output `y`, `0 < (W x a).toReal` holds everywhere, `scDecodeCodeword` equals `seqSCDecodeCodeword`,
belongs to `absLinearCode fig2CodeSpec`, and is non-zero. -/
theorem exists_fig2CodeSpec_bsc_scDecode_sound :
    ∃ (W : InformationTheory.DiscreteChannel (ZMod 2) Bool) (y : Fin (2 ^ 3) → Bool),
      (∀ x a, 0 < (W x a).toReal) ∧
      scDecodeCodeword fig2CodeSpec (fun x a ↦ (W x a).toReal) y =
        seqSCDecodeCodeword fig2CodeSpec (fun x a ↦ (W x a).toReal) y ∧
      scDecodeCodeword fig2CodeSpec (fun x a ↦ (W x a).toReal) y ∈
        absLinearCode fig2CodeSpec ∧
      scDecodeCodeword fig2CodeSpec (fun x a ↦ (W x a).toReal) y ≠ 0 := by
  let bsc := InformationTheory.binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num)
  let W : InformationTheory.DiscreteChannel (ZMod 2) Bool := fun x ↦ bsc (decide (x = 1))
  let Wreal : ZMod 2 → Bool → ℝ := fun x a ↦ (W x a).toReal
  let y : Fin (2 ^ 3) → Bool := fun _ ↦ true
  have hW : ∀ x a, 0 < Wreal x a := by
    intro x a
    change 0 < (bsc (decide (x = 1)) a).toReal
    rw [InformationTheory.toReal_binarySymmetricChannel_apply]
    split_ifs <;> norm_num
  have hW0 : Wreal 0 true = (1 / 5 : ℝ) := by
    change (bsc false true).toReal = (1 / 5 : ℝ)
    rw [InformationTheory.toReal_binarySymmetricChannel_apply]
    simp
  have hW1 : Wreal 1 true = (4 / 5 : ℝ) := by
    change (bsc true true).toReal = (4 / 5 : ℝ)
    rw [InformationTheory.toReal_binarySymmetricChannel_apply]
    simp
    norm_num
  have heq := scDecodeCodeword_eq_seqSCDecodeCodeword fig2CodeSpec hW y
  have hmem := scDecodeCodeword_mem_absLinearCode fig2CodeSpec hW y
  refine ⟨W, y, hW, heq, hmem, ?_⟩
  intro hzero
  rw [heq, seqSCDecodeCodeword_def] at hzero
  have hu_zero : seqSCDecodeMsg fig2CodeSpec Wreal y = 0 := by
    apply vecMul_absGeneratorMatrix_injective fig2CodeSpec
    simpa using hzero
  let idx7 : Fin (2 ^ 3) := ⟨7, by decide⟩
  have h7_zero : seqSCDecodeMsg fig2CodeSpec Wreal y idx7 = 0 := by
    rw [hu_zero]
    rfl
  have hnot_froz : idx7 ∉ fig2CodeSpec.frozen := by
    simp only [fig2CodeSpec_frozen, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, idx7]
    norm_num
  have hpref0 : prefixOf (idx7.val + 1) (by decide) (seqSCDecodeMsg fig2CodeSpec Wreal y) = 0 := by
    ext r
    simp [prefixOf_apply, hu_zero]
  have hbit_eval : ∀ (b : ZMod 2) (uTail : Fin (2 ^ 3 - (idx7.val + 1)) → ZMod 2),
      spliceOne (by omega : 1 ≤ idx7.val + 1) (by decide : idx7.val + 1 ≤ 2 ^ 3)
        (0 : Fin ((idx7.val + 1) - 1) → ZMod 2) b uTail =
      fun r : Fin (2 ^ 3) ↦ if r = idx7 then b else 0 := by
    intro b uTail
    ext r
    by_cases hr_lt : r.val < 7
    · rw [spliceOne_lt (by omega) (by decide) _ _ _ r (by simpa [idx7] using hr_lt)]
      have hne : r ≠ idx7 := fun h ↦ by
        have := congrArg Fin.val h
        simp [idx7] at this
        omega
      simp [hne]
    · have hr7 : r.val = 7 := by have := r.isLt; omega
      have h_mk : r = ⟨(idx7.val + 1) - 1, by decide⟩ := Fin.ext (by simp [idx7, hr7])
      have hreq : r = idx7 := Fin.ext hr7
      conv_lhs => rw [h_mk]
      rw [spliceOne_eq]
      simp only [hreq, ↓reduceIte]
  have hsub_val : ∀ b : ZMod 2,
      approxBitSubchannel fig2CodeSpec.layer 3 Wreal (idx7.val + 1) (by omega) idx7.isLt b
        (y, prefixOf (idx7.val + 1) (by decide) (seqSCDecodeMsg fig2CodeSpec Wreal y)) =
      (Wreal b true) ^ 8 := by
    intro b
    rw [hpref0, approxBitSubchannel_def]
    have hconst : ∀ uTail : Fin (2 ^ 3 - (idx7.val + 1)) → ZMod 2,
        absBlockProb fig2CodeSpec.layer 3 Wreal y
          (spliceOne (by omega) (by decide) 0 b uTail) = (Wreal b true) ^ 8 := by
      intro uTail
      rw [hbit_eval b uTail, absBlockProb_def]
      have hb_cases : b = (0 : ZMod 2) ∨ b = (1 : ZMod 2) := by revert b; decide
      rcases hb_cases with rfl | rfl
      · have hvec0 : (fun r : Fin (2 ^ 3) ↦ if r = idx7 then (0 : ZMod 2) else 0) = 0 := by
          ext r; simp
        rw [hvec0, Matrix.zero_vecMul]
        simp [y]
      · have hvec1 : ((fun r : Fin (2 ^ 3) ↦ if r = idx7 then (1 : ZMod 2) else 0) ᵥ*
            absGeneratorMatrixAt fig2CodeSpec.layer 3) = fun _ ↦ 1 := by
          rw [← absGeneratorMatrix_def]
          exact fig2_last_row_vecMul
        rw [hvec1]
        simp [y]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun uTail _ ↦ le_of_eq (hconst uTail)
    · exact le_trans (le_of_eq (hconst default).symm)
        (Finset.le_sup' (fun uTail ↦ absBlockProb fig2CodeSpec.layer 3 Wreal y
          (spliceOne (by omega) (by decide) 0 b uTail)) (Finset.mem_univ default))
  have hllr_neg :
      approxBitLLR fig2CodeSpec.layer 3 Wreal (idx7.val + 1) (by omega) idx7.isLt
        (y, prefixOf (idx7.val + 1) (by decide) (seqSCDecodeMsg fig2CodeSpec Wreal y)) < 0 := by
    rw [approxBitLLR_def, hsub_val 0, hsub_val 1, hW0, hW1]
    refine Real.log_neg (by positivity) ?_
    norm_num
  have h7_one : seqSCDecodeMsg fig2CodeSpec Wreal y idx7 = 1 := by
    rw [seqSCDecodeMsg_apply]
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hnot_froz, hllr_neg⟩)
  have h01 : (0 : ZMod 2) = 1 := h7_zero.symm.trans h7_one
  exact absurd h01 (by decide)

end Papers.arxiv_2601_10808
