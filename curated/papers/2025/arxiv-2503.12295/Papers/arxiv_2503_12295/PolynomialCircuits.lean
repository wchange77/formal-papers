module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2503_12295.CircuitEquivalence

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Arithmetic Circuit Equivalence and Strictly Causal `BaseConv` Unrolling

Formalizes arithmetic circuit simulation by cyclic `BaseConv` (`thm:AC-BC-equiv-zoology`) and
strictly causal unrolling of cyclic `BaseConv` networks into acyclic `BaseConvNetwork` layers for
`arXiv:2503.12295v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.12295».circuit_to_cyclicBaseConv`: simulates any `(N * D, s, Δ, w)`-circuit
  with `1 ≤ D` via `O((Δ + 1) * (log(w + N * D) + 1))` cyclic `BaseConv` layers of inner length
  `O(w + N * D)` and `(BB^*)^1_2` weights (`thm:AC-BC-equiv-zoology`).
* `Papers.«arxiv-2503.12295».cyclicBaseConv_to_baseConv`: unrolls any `ℓ`-layer cyclic network
  into `3 * ℓ` strictly causal `BaseConv` layers of inner length `(2 * ℓ + 1) * N'`, preserving
  `(BB^*)^1_2` weights.
* `Papers.«arxiv-2503.12295».circuit_to_baseConv`: combined strictly causal `BaseConv` simulation
  of any layered arithmetic circuit with `(BB^*)^1_2` weights.

## Source correspondence

* `appendix/theorems/definitions.tex`: `thm:AC-BC-equiv-zoology`.
-/

public section

namespace Papers.arxiv_2503_12295

open scoped Matrix

/-! ### 1. Full Arithmetic-Circuit Simulation and Strictly Causal Unrolling -/

private theorem state32_eq_blockPut {P D : ℕ} (x sA sB : Matrix (Fin P) (Fin D) ℝ) :
    state32 x sA sB = blockPut 0 x + blockPut 15 sA + blockPut 23 sB := by
  ext r j; simp only [Matrix.add_apply, state32_apply, blockPut_apply]
  by_cases hr0 : r.1 < P
  · simp [hr0, show ¬ (15 * P ≤ r.1 ∧ r.1 < 16 * P) by omega,
      show ¬ (23 * P ≤ r.1 ∧ r.1 < 24 * P) by omega]
  · by_cases hr15 : 15 * P ≤ r.1 ∧ r.1 < 16 * P
    · simp [hr0, hr15, show ¬ (23 * P ≤ r.1 ∧ r.1 < 24 * P) by omega]
    · by_cases hr23 : 23 * P ≤ r.1 ∧ r.1 < 24 * P <;> simp [hr0, hr15, hr23]

private theorem hadamard_add_left {M N : ℕ} (A B C : Matrix (Fin M) (Fin N) ℝ) :
    Matrix.hadamard (A + B) C = Matrix.hadamard A C + Matrix.hadamard B C := by
  ext i j; simp [add_mul]

private theorem hadamard_zero_right {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    Matrix.hadamard A 0 = 0 := by ext i j; simp

private theorem blockPut_add {P D : ℕ} (b : ℕ) (X Y : Matrix (Fin P) (Fin D) ℝ) :
    blockPut b X + blockPut b Y = blockPut b (X + Y) := by
  ext r j; simp only [Matrix.add_apply, blockPut_apply]; split_ifs <;> simp

private theorem blockPut_zero {P D : ℕ} (b : ℕ) :
    (blockPut b (0 : Matrix (Fin P) (Fin D) ℝ) : Matrix (Fin (32 * P)) (Fin D) ℝ) = 0 := by
  ext r j; simp [blockPut_apply]

private theorem blockPut_mul_right {P D : ℕ} (b : ℕ) (X : Matrix (Fin P) (Fin D) ℝ)
    (W : Matrix (Fin D) (Fin D) ℝ) : blockPut b X * W = blockPut b (X * W) := by
  ext r j; simp only [Matrix.mul_apply, blockPut_apply]; split_ifs <;> simp

private def extractBlock {P D : ℕ} (b : ℕ) (M : Matrix (Fin (32 * P)) (Fin D) ℝ) :
    Matrix (Fin P) (Fin D) ℝ :=
  Matrix.of fun i j ↦ if h : b * P + i.1 < 32 * P then M ⟨b * P + i.1, h⟩ j else 0

private theorem hadamard_blockPut_left_eq {P D : ℕ} (b : ℕ) (X : Matrix (Fin P) (Fin D) ℝ)
    (M : Matrix (Fin (32 * P)) (Fin D) ℝ) :
    Matrix.hadamard (blockPut b X) M = blockPut b (Matrix.hadamard X (extractBlock b M)) := by
  ext r j; simp only [Matrix.hadamard_apply, blockPut_apply, extractBlock, Matrix.of_apply]
  by_cases hr : b * P ≤ r.1 ∧ r.1 < (b + 1) * P
  · have hlt : b * P + (r.1 - b * P) < 32 * P := by have := r.isLt; omega
    simp only [hr, ↓reduceDIte, hlt]; congr 2; ext; dsimp; omega
  · simp [hr]

private theorem extractBlock_add {P D : ℕ} (b : ℕ) (A B : Matrix (Fin (32 * P)) (Fin D) ℝ) :
    extractBlock b (A + B) = extractBlock b A + extractBlock b B := by
  ext i j; simp only [extractBlock, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp

private theorem extractBlock_blockPut {P D : ℕ} {a b : ℕ} (hb : b < 32)
    (X : Matrix (Fin P) (Fin D) ℝ) :
    extractBlock b (blockPut a X) = if a = b then X else 0 := by
  ext i j
  have hlt : b * P + i.1 < 32 * P := by
    have := Nat.mul_le_mul_right P hb; rw [Nat.add_one_mul] at this; have := i.isLt; omega
  simp only [extractBlock, blockPut_apply, Matrix.of_apply, hlt, ↓reduceDIte]
  by_cases hab : a = b
  · subst hab
    have hbd : a * P ≤ a * P + i.1 ∧ a * P + i.1 < (a + 1) * P := by
      have := i.isLt; rw [Nat.add_one_mul]; omega
    rw [dite_eq_left hbd]; simp only [↓reduceIte]
    exact congrArg (fun idx ↦ X idx j) (Fin.ext (by dsimp; omega))
  · have hnot : ¬ (a * P ≤ b * P + i.1 ∧ b * P + i.1 < (a + 1) * P) := by
      have hi := i.isLt; rcases lt_or_gt_of_ne hab with h | h
      · have := Nat.mul_le_mul_right P h; rw [Nat.succ_eq_add_one] at this; omega
      · have := Nat.mul_le_mul_right P h; rw [Nat.succ_eq_add_one, Nat.add_one_mul] at this; omega
    simp [hab, hnot]

private theorem cyclicConv_rowDelta_mul_blockPut {P D : ℕ} (hP : 1 ≤ P) {k a : ℕ}
    (hk : k < 32) (ha : a < 32) (X : Matrix (Fin P) (Fin D) ℝ) :
    cyclicConv (rowDelta (k * P)) (blockPut a X) = blockPut ((a + k) % 32) X := by
  have hkP : k * P < 32 * P := Nat.mul_lt_mul_of_pos_right hk hP
  ext r j; rw [cyclicConv_rowDelta hkP]; simp only [blockPut_apply]
  set q := (r.1 + 32 * P - k * P) % (32 * P)
  have hr_div : r.1 / P < 32 := Nat.div_lt_of_lt_mul (by linarith [r.isLt])
  have hr_eq : r.1 = (r.1 / P) * P + r.1 % P := by have := Nat.div_add_mod r.1 P; linarith
  have hk_sub : r.1 + 32 * P - k * P = (r.1 / P + (32 - k)) * P + r.1 % P := by
    have h1 : (r.1 / P + (32 - k)) * P = (r.1 / P) * P + (32 - k) * P := Nat.add_mul ..
    have h2 : (32 - k) * P = 32 * P - k * P := Nat.sub_mul 32 k P
    have h3 : k * P ≤ 32 * P := Nat.mul_le_mul_right P hk.le; omega
  set m := r.1 / P + (32 - k)
  have hm_eq : m * P + r.1 % P = (32 * P) * (m / 32) + ((m % 32) * P + r.1 % P) := by
    have hm := Nat.div_add_mod m 32
    have h1 : m * P = (32 * (m / 32) + m % 32) * P := by rw [hm]
    rw [h1, Nat.add_mul, Nat.mul_assoc]; ring
  have hrem_lt : (m % 32) * P + r.1 % P < 32 * P := by
    have h1 : m % 32 ≤ 31 := Nat.lt_succ_iff.mp (Nat.mod_lt m (by decide))
    have h2 : r.1 % P < P := Nat.mod_lt r.1 hP; nlinarith
  have hq_eq : q = (m % 32) * P + r.1 % P := by
    dsimp [q]; rw [hk_sub, hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hq_div : q / P = m % 32 := by
    rw [hq_eq, Nat.mul_comm (m % 32) P, Nat.mul_add_div hP,
      Nat.div_eq_of_lt (Nat.mod_lt r.1 hP), add_zero]
  have hiff : ∀ b s : ℕ, (b * P ≤ s ∧ s < (b + 1) * P) ↔ s / P = b := fun b s ↦ by
    rw [← Nat.le_div_iff_mul_le hP, ← Nat.div_lt_iff_lt_mul hP]; omega
  have hm_k : m + k = r.1 / P + 32 := by dsimp [m]; omega
  have hmod_iff : m % 32 = a ↔ r.1 / P = (a + k) % 32 := by
    constructor
    · intro h; rw [← Nat.mod_eq_of_lt hr_div, ← Nat.add_mod_right (r.1 / P) 32, ← hm_k,
        ← Nat.mod_add_mod, h]
    · intro h
      have h1 : (m + k) % 32 = (a + k) % 32 := by
        rw [hm_k, Nat.add_mod_right, Nat.mod_eq_of_lt hr_div, h]
      simpa [Nat.mod_add_mod, add_assoc, show k + (32 - k) = 32 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ha] using congrArg (fun x ↦ (x + (32 - k)) % 32) h1
  by_cases hb : r.1 / P = (a + k) % 32
  · have hq_mem : a * P ≤ q ∧ q < (a + 1) * P := (hiff a q).mpr (hq_div ▸ hmod_iff.mpr hb)
    have hr_mem : (a + k) % 32 * P ≤ r.1 ∧ r.1 < ((a + k) % 32 + 1) * P := (hiff _ _).mpr hb
    have hm_a : m % 32 = a := hmod_iff.mpr hb
    have hq_sub : q - a * P = r.1 - (a + k) % 32 * P := by
      have h1 : q - a * P = r.1 % P := by rw [hq_eq, hm_a, Nat.add_sub_cancel_left]
      have h2 : r.1 - (a + k) % 32 * P = r.1 % P := by
        have hle : (a + k) % 32 * P ≤ r.1 := by rw [← hb]; exact Nat.div_mul_le_self r.1 P
        rw [Nat.sub_eq_iff_eq_add hle, add_comm, ← hb]; exact hr_eq
      exact h1.trans h2.symm
    rw [dite_eq_left hq_mem, dite_eq_left hr_mem]
    exact congrArg (fun idx ↦ X idx j) (Fin.ext hq_sub)
  · have hq_nmem : ¬ (a * P ≤ q ∧ q < (a + 1) * P) :=
      fun h ↦ hb (hmod_iff.mp (hq_div ▸ (hiff a q).mp h))
    have hr_nmem : ¬ ((a + k) % 32 * P ≤ r.1 ∧ r.1 < ((a + k) % 32 + 1) * P) :=
      fun h ↦ hb ((hiff _ _).mp h)
    rw [dite_eq_right hq_nmem, dite_eq_right hr_nmem]

private theorem cyclicConv_rowDelta_state32 {P D : ℕ} (hP : 1 ≤ P) {k : ℕ} (hk : k < 32)
    (x sA sB : Matrix (Fin P) (Fin D) ℝ) :
    cyclicConv (rowDelta (k * P)) (state32 x sA sB) =
      blockPut (k % 32) x + blockPut ((15 + k) % 32) sA + blockPut ((23 + k) % 32) sB := by
  rw [state32_eq_blockPut, cyclicConv_add_right, cyclicConv_add_right,
    cyclicConv_rowDelta_mul_blockPut hP hk (by decide : 0 < 32),
    cyclicConv_rowDelta_mul_blockPut hP hk (by decide : 15 < 32),
    cyclicConv_rowDelta_mul_blockPut hP hk (by decide : 23 < 32), zero_add]

private theorem hadamard_ones_left {P D : ℕ} (X : Matrix (Fin P) (Fin D) ℝ) :
    Matrix.hadamard (Matrix.of fun _ _ ↦ (1 : ℝ)) X = X := by ext i j; simp

private theorem hadamard_ones_right {P D : ℕ} (X : Matrix (Fin P) (Fin D) ℝ) :
    Matrix.hadamard X (Matrix.of fun _ _ ↦ (1 : ℝ)) = X := by ext i j; simp

private def save0To23Layers {P D : ℕ} : List (CyclicBaseConvLayer (32 * P) D) :=
  [ { W := 1, B₁ := 0, H := 0, B₂ := blockOnes 0 + blockOnes 15 },
    { W := 0, B₁ := blockOnes 0 + blockOnes 15 + blockOnes 23,
      H := rowDelta (0 * P) + rowDelta (23 * P), B₂ := 0 } ]

private theorem save0To23Layers_inKaleidoscope {P D : ℕ}
    (L : CyclicBaseConvLayer (32 * P) D) (hL : L ∈ save0To23Layers) : InKaleidoscope 1 2 L.W := by
  simp only [save0To23Layers, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · exact one_inKaleidoscope D
  · exact zero_inKaleidoscope D

private theorem evalCyclicLayerList_save0To23Layers {P D : ℕ} (hP : 1 ≤ P)
    (x sA sB : Matrix (Fin P) (Fin D) ℝ) :
    evalCyclicLayerList save0To23Layers (state32 x sA sB) = state32 x sA x := by
  let L1 : CyclicBaseConvLayer (32 * P) D :=
    { W := 1, B₁ := 0, H := 0, B₂ := blockOnes 0 + blockOnes 15 }
  let L2 : CyclicBaseConvLayer (32 * P) D :=
    { W := 0, B₁ := blockOnes 0 + blockOnes 15 + blockOnes 23,
      H := rowDelta (0 * P) + rowDelta (23 * P), B₂ := 0 }
  have h1 : L1.eval (state32 x sA sB) = state32 x sA 0 := by
    simp only [L1, CyclicBaseConvLayer.eval_def, state32_eq_blockPut, blockOnes_def,
      blockRowMask_def, Matrix.mul_one, add_zero, cyclicConv_zero_left, zero_add,
      hadamard_add_left, hadamard_blockPut_left_eq, extractBlock_add,
      extractBlock_blockPut (by decide : 0 < 32), extractBlock_blockPut (by decide : 15 < 32),
      extractBlock_blockPut (by decide : 23 < 32), Nat.reduceEqDiff, ↓reduceIte,
      hadamard_ones_right, hadamard_zero_right, blockPut_zero]
  have h2 : L2.eval (state32 x sA 0) = state32 x sA x := by
    simp only [L2, CyclicBaseConvLayer.eval_def, blockOnes_def, blockRowMask_def,
      Matrix.mul_zero, zero_add, add_zero, cyclicConv_add_left,
      cyclicConv_rowDelta_state32 hP (by decide : 0 < 32),
      cyclicConv_rowDelta_state32 hP (by decide : 23 < 32)]
    simp only [hadamard_add_left, hadamard_blockPut_left_eq, extractBlock_add,
      extractBlock_blockPut (by decide : 0 < 32), extractBlock_blockPut (by decide : 15 < 32),
      extractBlock_blockPut (by decide : 23 < 32), Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff,
      ↓reduceIte, hadamard_ones_left, blockPut_zero, add_zero, zero_add, state32_eq_blockPut]
  rw [save0To23Layers, evalCyclicLayerList_cons, evalCyclicLayerList_cons,
    evalCyclicLayerList_nil]; change L2.eval (L1.eval (state32 x sA sB)) = _; rw [h1, h2]

private def swap0To15And23To0Layer {P D : ℕ} : CyclicBaseConvLayer (32 * P) D where
  W := 0
  B₁ := blockOnes 0 + blockOnes 15
  H := rowDelta (15 * P) + rowDelta (9 * P)
  B₂ := 0

private theorem swap0To15And23To0Layer_eval {P D : ℕ} (hP : 1 ≤ P)
    (x₁ x : Matrix (Fin P) (Fin D) ℝ) :
    (swap0To15And23To0Layer : CyclicBaseConvLayer (32 * P) D).eval (state32 x₁ 0 x) =
      state32 x x₁ 0 := by
  simp only [swap0To15And23To0Layer, CyclicBaseConvLayer.eval_def, blockOnes_def,
    blockRowMask_def, Matrix.mul_zero, zero_add, add_zero, cyclicConv_add_left,
    cyclicConv_rowDelta_state32 hP (by decide : 15 < 32),
    cyclicConv_rowDelta_state32 hP (by decide : 9 < 32)]
  simp only [hadamard_add_left, hadamard_blockPut_left_eq, extractBlock_add,
    extractBlock_blockPut (by decide : 0 < 32), extractBlock_blockPut (by decide : 15 < 32),
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, hadamard_ones_left,
    blockPut_zero, add_zero, zero_add, state32_eq_blockPut]

private def gateMulMask {P : ℕ} (g : Fin P → StepGate P) (i : Fin P) : ℝ :=
  match g i with | .mul _ _ => 1 | _ => 0

private def gateAddMask {P : ℕ} (g : Fin P → StepGate P) (i : Fin P) : ℝ :=
  match g i with | .add _ _ => 1 | _ => 0

private def gateCopyMask {P : ℕ} (g : Fin P → StepGate P) (i : Fin P) : ℝ :=
  match g i with | .copy _ => 1 | _ => 0

private def gateConstVec {P : ℕ} (g : Fin P → StepGate P) (i : Fin P) : ℝ :=
  match g i with | .const c => c | _ => 0

private def gateArg1 {P : ℕ} (g : Fin P → StepGate P) (i : Fin P) : Fin P :=
  match g i with | .const _ => i | .copy u => u | .add u _ => u | .mul u _ => u

private def gateArg2 {P : ℕ} (g : Fin P → StepGate P) (i : Fin P) : Fin P :=
  match g i with | .const _ => i | .copy _ => i | .add _ v => v | .mul _ v => v

private def gateCombineLayers {P D : ℕ} (g : Fin P → StepGate P) :
    List (CyclicBaseConvLayer (32 * P) D) :=
  [ { W := 0, B₁ := blockOnes 0 + blockOnes 15 + blockOnes 23,
      H := rowDelta (0 * P) + rowDelta (23 * P), B₂ := 0 },
    { W := 1, B₁ := 0, H := rowDelta (17 * P), B₂ := blockOnes 15 + blockOnes 23 },
    { W := 0,
      B₁ := blockRowMask 1 (gateMulMask g) + blockRowMask 2 (gateAddMask g) +
        blockRowMask 3 (gateAddMask g) + blockRowMask 4 (gateCopyMask g) + blockOnes 5,
      H := rowDelta (1 * P) + rowDelta (19 * P) + rowDelta (12 * P) + rowDelta (21 * P),
      B₂ := blockRowMask 5 (gateConstVec g) },
    { W := 0, B₁ := blockOnes 0,
      H := rowDelta (31 * P) + rowDelta (30 * P) + rowDelta (29 * P) +
        rowDelta (28 * P) + rowDelta (27 * P), B₂ := 0 } ]

private theorem gateCombineLayers_inKaleidoscope {P D : ℕ} (g : Fin P → StepGate P)
    (L : CyclicBaseConvLayer (32 * P) D) (hL : L ∈ gateCombineLayers g) :
    InKaleidoscope 1 2 L.W := by
  simp only [gateCombineLayers, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · exact zero_inKaleidoscope D
  · exact one_inKaleidoscope D
  · exact zero_inKaleidoscope D
  · exact zero_inKaleidoscope D

private theorem block0_gather_term {P D : ℕ} (hP : 1 ≤ P) {k a : ℕ} (hk : k < 32) (ha : a < 32)
    (X : Matrix (Fin P) (Fin D) ℝ) :
    extractBlock 0 (cyclicConv (rowDelta (k * P)) (blockPut a X)) =
      if (a + k) % 32 = 0 then X else 0 := by
  rw [cyclicConv_rowDelta_mul_blockPut hP hk ha, extractBlock_blockPut (by decide : 0 < 32),
    eq_comm]

private theorem block0_gather5_term {P D : ℕ} (hP : 1 ≤ P) {a : ℕ} (ha1 : 1 ≤ a) (ha5 : a ≤ 5)
    (X : Matrix (Fin P) (Fin D) ℝ) :
    extractBlock 0 (cyclicConv (rowDelta (31 * P) + rowDelta (30 * P) + rowDelta (29 * P) +
      rowDelta (28 * P) + rowDelta (27 * P)) (blockPut a X)) = X := by
  simp only [cyclicConv_add_left, extractBlock_add,
    block0_gather_term hP (by decide : 31 < 32) (by omega : a < 32),
    block0_gather_term hP (by decide : 30 < 32) (by omega : a < 32),
    block0_gather_term hP (by decide : 29 < 32) (by omega : a < 32),
    block0_gather_term hP (by decide : 28 < 32) (by omega : a < 32),
    block0_gather_term hP (by decide : 27 < 32) (by omega : a < 32)]
  interval_cases a <;> simp

private theorem eval_block0_gather5 {P D : ℕ} (hP : 1 ≤ P)
    (X₁ X₂ X₃ X₄ X₅ : Matrix (Fin P) (Fin D) ℝ) :
    ({ W := 0, B₁ := blockOnes 0,
       H := rowDelta (31 * P) + rowDelta (30 * P) + rowDelta (29 * P) +
         rowDelta (28 * P) + rowDelta (27 * P), B₂ := 0 } :
       CyclicBaseConvLayer (32 * P) D).eval
         (blockPut 1 X₁ + blockPut 2 X₂ + blockPut 3 X₃ + blockPut 4 X₄ + blockPut 5 X₅) =
      state32 (X₁ + X₂ + X₃ + X₄ + X₅) 0 0 := by
  simp only [CyclicBaseConvLayer.eval_def, blockOnes_def, blockRowMask_def, Matrix.mul_zero,
    zero_add, add_zero, hadamard_blockPut_left_eq, hadamard_ones_left, extractBlock_add,
    cyclicConv_add_right,
    block0_gather5_term hP (a := 1) (by decide) (by decide) X₁,
    block0_gather5_term hP (a := 2) (by decide) (by decide) X₂,
    block0_gather5_term hP (a := 3) (by decide) (by decide) X₃,
    block0_gather5_term hP (a := 4) (by decide) (by decide) X₄,
    block0_gather5_term hP (a := 5) (by decide) (by decide) X₅,
    state32_eq_blockPut, blockPut_zero]

private theorem evalCyclicLayerList_gateCombineLayers {P D : ℕ} (hP : 1 ≤ P)
    (g : Fin P → StepGate P) (x x₁ x₂ : Matrix (Fin P) (Fin D) ℝ)
    (hx₁ : ∀ i c, x₁ i c = x (gateArg1 g i) c) (hx₂ : ∀ i c, x₂ i c = x (gateArg2 g i) c) :
    evalCyclicLayerList (gateCombineLayers g) (state32 x₂ x₁ 0) =
      state32 (Matrix.of fun i c ↦ (g i).eval (fun k ↦ x k c)) 0 0 := by
  let L1 : CyclicBaseConvLayer (32 * P) D :=
    { W := 0, B₁ := blockOnes 0 + blockOnes 15 + blockOnes 23,
      H := rowDelta (0 * P) + rowDelta (23 * P), B₂ := 0 }
  let L2 : CyclicBaseConvLayer (32 * P) D :=
    { W := 1, B₁ := 0, H := rowDelta (17 * P), B₂ := blockOnes 15 + blockOnes 23 }
  let L3 : CyclicBaseConvLayer (32 * P) D :=
    { W := 0,
      B₁ := blockRowMask 1 (gateMulMask g) + blockRowMask 2 (gateAddMask g) +
        blockRowMask 3 (gateAddMask g) + blockRowMask 4 (gateCopyMask g) + blockOnes 5,
      H := rowDelta (1 * P) + rowDelta (19 * P) + rowDelta (12 * P) + rowDelta (21 * P),
      B₂ := blockRowMask 5 (gateConstVec g) }
  let L4 : CyclicBaseConvLayer (32 * P) D :=
    { W := 0, B₁ := blockOnes 0,
      H := rowDelta (31 * P) + rowDelta (30 * P) + rowDelta (29 * P) +
        rowDelta (28 * P) + rowDelta (27 * P), B₂ := 0 }
  have h1 : L1.eval (state32 x₂ x₁ 0) = state32 x₂ x₁ x₂ := by
    simp only [L1, CyclicBaseConvLayer.eval_def, blockOnes_def, blockRowMask_def,
      Matrix.mul_zero, zero_add, add_zero, cyclicConv_add_left,
      cyclicConv_rowDelta_state32 hP (by decide : 0 < 32),
      cyclicConv_rowDelta_state32 hP (by decide : 23 < 32)]
    simp only [hadamard_add_left, hadamard_blockPut_left_eq, extractBlock_add,
      extractBlock_blockPut (by decide : 0 < 32), extractBlock_blockPut (by decide : 15 < 32),
      extractBlock_blockPut (by decide : 23 < 32), Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff,
      ↓reduceIte, hadamard_ones_left, blockPut_zero, add_zero, zero_add, state32_eq_blockPut]
  have h2 : L2.eval (state32 x₂ x₁ x₂) = state32 (Matrix.hadamard x₁ x₂) x₁ x₂ := by
    simp only [L2, CyclicBaseConvLayer.eval_def, blockOnes_def, blockRowMask_def, Matrix.mul_one,
      add_zero, cyclicConv_rowDelta_state32 hP (by decide : 17 < 32)]
    simp only [hadamard_add_left, hadamard_blockPut_left_eq, extractBlock_add,
      extractBlock_blockPut (by decide : 0 < 32), extractBlock_blockPut (by decide : 15 < 32),
      extractBlock_blockPut (by decide : 23 < 32), Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff,
      ↓reduceIte, hadamard_ones_right, add_zero, zero_add, state32_eq_blockPut]
    congr 1; ext a b; simp [mul_comm]
  let M3 : Matrix (Fin (32 * P)) (Fin D) ℝ :=
    blockPut 1 (Matrix.hadamard (Matrix.of fun i _ ↦ gateMulMask g i) (Matrix.hadamard x₁ x₂)) +
    blockPut 2 (Matrix.hadamard (Matrix.of fun i _ ↦ gateAddMask g i) x₁) +
    blockPut 3 (Matrix.hadamard (Matrix.of fun i _ ↦ gateAddMask g i) x₂) +
    blockPut 4 (Matrix.hadamard (Matrix.of fun i _ ↦ gateCopyMask g i) x₁) +
    blockPut 5 (Matrix.of fun i _ ↦ gateConstVec g i)
  have h3 : L3.eval (state32 (Matrix.hadamard x₁ x₂) x₁ x₂) = M3 := by
    simp only [L3, CyclicBaseConvLayer.eval_def, blockOnes_def, blockRowMask_def,
      Matrix.mul_zero, zero_add, cyclicConv_add_left,
      cyclicConv_rowDelta_state32 hP (by decide : 1 < 32),
      cyclicConv_rowDelta_state32 hP (by decide : 19 < 32),
      cyclicConv_rowDelta_state32 hP (by decide : 12 < 32),
      cyclicConv_rowDelta_state32 hP (by decide : 21 < 32)]
    simp only [hadamard_add_left, hadamard_blockPut_left_eq, extractBlock_add,
      extractBlock_blockPut (by decide : 1 < 32), extractBlock_blockPut (by decide : 2 < 32),
      extractBlock_blockPut (by decide : 3 < 32), extractBlock_blockPut (by decide : 4 < 32),
      extractBlock_blockPut (by decide : 5 < 32), Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff,
      ↓reduceIte, hadamard_ones_left, add_zero, zero_add, M3]
  have h4 : L4.eval M3 = state32 (Matrix.of fun i c ↦ (g i).eval (fun k ↦ x k c)) 0 0 := by
    rw [show L4.eval M3 = _ from eval_block0_gather5 hP _ _ _ _ _]
    congr 1; ext i c
    simp only [Matrix.add_apply, Matrix.hadamard_apply, Matrix.of_apply, hx₁, hx₂,
      gateMulMask, gateAddMask, gateCopyMask, gateConstVec, gateArg1, gateArg2]
    cases g i <;> simp
  rw [gateCombineLayers, evalCyclicLayerList_cons, evalCyclicLayerList_cons,
    evalCyclicLayerList_cons, evalCyclicLayerList_cons, evalCyclicLayerList_nil]
  change L4.eval (L3.eval (L2.eval (L1.eval (state32 x₂ x₁ 0)))) = _
  rw [h1, h2, h3, h4]

private theorem exists_layers_for_stepGates {r D : ℕ} (g : Fin (2 ^ r) → StepGate (2 ^ r)) :
    ∃ ls : List (CyclicBaseConvLayer (32 * 2 ^ r) D),
      ls.length = 20 * r + 7 ∧ (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ x : Matrix (Fin (2 ^ r)) (Fin D) ℝ,
        evalCyclicLayerList ls (state32 x 0 0) =
          state32 (Matrix.of fun i c ↦ (g i).eval (fun k ↦ x k c)) 0 0 := by
  have hP : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  obtain ⟨ls1, hlen1, hK1, hEval1⟩ := exists_layers_for_funRouting (D := D) (gateArg1 g)
  obtain ⟨ls2, hlen2, hK2, hEval2⟩ := exists_layers_for_funRouting (D := D) (gateArg2 g)
  refine ⟨save0To23Layers ++ ls1 ++ [swap0To15And23To0Layer] ++ ls2 ++ gateCombineLayers g,
    by simp [save0To23Layers, gateCombineLayers, hlen1, hlen2]; ring, fun L hL ↦ ?_, fun x ↦ ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with (((h | h) | rfl) | h) | h
    · exact save0To23Layers_inKaleidoscope L h
    · exact hK1 L h
    · exact zero_inKaleidoscope D
    · exact hK2 L h
    · exact gateCombineLayers_inKaleidoscope g L h
  · rw [evalCyclicLayerList_append, evalCyclicLayerList_append, evalCyclicLayerList_append,
      evalCyclicLayerList_append, evalCyclicLayerList_save0To23Layers hP, hEval1,
      evalCyclicLayerList_cons, evalCyclicLayerList_nil, swap0To15And23To0Layer_eval hP, hEval2]
    exact evalCyclicLayerList_gateCombineLayers hP g x _ _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def colSwapFun {D : ℕ} (s : ℕ) (c : Fin D) : Fin D :=
  if (c.1 / s) % 2 = 0 then
    if h : c.1 + s < D then ⟨c.1 + s, h⟩ else c
  else
    ⟨c.1 - s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.isLt⟩

private theorem colSwapFun_invol {D : ℕ} {s : ℕ} (hs : 1 ≤ s) (c : Fin D) :
    colSwapFun s (colSwapFun s c) = c := by
  by_cases hc : (c.1 / s) % 2 = 0
  · by_cases hlt : c.1 + s < D
    · have hdiv : (c.1 + s) / s = c.1 / s + 1 := Nat.add_div_right c.1 hs
      have hc2 : ((c.1 + s) / s) % 2 ≠ 0 := by omega
      simp [colSwapFun, hc, hlt, hc2]
    · simp [colSwapFun, hc, hlt]
  · have hge : s ≤ c.1 := by
      by_contra hlt; have := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt); omega
    have hc2 : ((c.1 - s) / s) % 2 = 0 := by
      have hdiv : c.1 / s = (c.1 - s) / s + 1 := by
        simpa [Nat.sub_add_cancel hge] using Nat.add_div_right (c.1 - s) hs
      omega
    have hlt2 : c.1 - s + s < D := by have := c.isLt; omega
    simp only [colSwapFun, hc, hc2, hlt2, ↓reduceIte, ↓reduceDIte]
    exact Fin.ext (Nat.sub_add_cancel hge)

private def colSwapPerm {D : ℕ} (s : ℕ) (hs : 1 ≤ s) : Equiv.Perm (Fin D) where
  toFun := colSwapFun s
  invFun := colSwapFun s
  left_inv := colSwapFun_invol hs
  right_inv := colSwapFun_invol hs

private theorem nat_sub_mod_of_le_mod {r s D : ℕ} (hD : 0 < D) (hs : s ≤ r % D) :
    (r - s) % D = r % D - s ∧ (r - s) / D = r / D := by
  have h1 : r - s = D * (r / D) + (r % D - s) := by have := Nat.div_add_mod r D; omega
  have h2 : r % D - s < D := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt r hD)
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2, Nat.mul_add_div hD, Nat.div_eq_of_lt h2, add_zero]
  exact ⟨rfl, rfl⟩

private theorem nat_sub_mod_of_mod_lt {r s D : ℕ} (hsr : s ≤ r) (hsD : s < D) (hrm : r % D < s) :
    (r - s) % D = D + r % D - s := by
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le s) hsD
  have hDr : D ≤ r := by
    by_contra hlt; rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge hlt)] at hrm; omega
  have hq : 1 ≤ r / D := Nat.div_pos hDr hD
  have h1 : r - s = D * (r / D - 1) + (D + r % D - s) := by
    have hdiv : D * (r / D) + r % D = r := Nat.div_add_mod r D
    have hmul : D * (r / D) = D * (r / D - 1) + D := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hq]
    omega
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem nat_add_mod_of_lt {r s D : ℕ} (hD : 0 < D) (h : r % D + s < D) :
    (r + s) % D = r % D + s ∧ (r + s) / D = r / D := by
  have h1 : r + s = D * (r / D) + (r % D + s) := by have := Nat.div_add_mod r D; omega
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_div hD, Nat.div_eq_of_lt h, add_zero]
  exact ⟨rfl, rfl⟩

private theorem nat_add_mod_of_ge {r s D : ℕ} (hsD : s < D) (hrm : r % D < s)
    (hge : D ≤ r % D + s) : (r + s) % D = r % D + s - D := by
  have h1 : r + s = D * (r / D + 1) + (r % D + s - D) := by
    have := Nat.div_add_mod r D; rw [Nat.mul_add, mul_one]; omega
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem mod_two_mul_eq_zero_iff {c s : ℕ} (hs : 0 < s) :
    c % (2 * s) = 0 ↔ c % s = 0 ∧ (c / s) % 2 = 0 := by
  have h1 : c = 2 * s * (c / s / 2) + s * ((c / s) % 2) + c % s := by
    have hc := Nat.div_add_mod c s; have hq := Nat.div_add_mod (c / s) 2; nlinarith
  constructor
  · intro h0
    have hs_dvd : c % s = 0 := Nat.mod_eq_zero_of_dvd
      (dvd_trans ⟨2, by ring⟩ (Nat.dvd_of_mod_eq_zero h0))
    refine ⟨hs_dvd, ?_⟩
    have hc2 : c % (2 * s) = s * ((c / s) % 2) + c % s := by
      have h1' : c = 2 * s * (c / s / 2) + (s * ((c / s) % 2) + c % s) := by linarith
      have hlt : s * ((c / s) % 2) + c % s < 2 * s := by
        have := Nat.mod_lt (c / s) (by decide : 0 < 2); have := Nat.mod_lt c hs; nlinarith
      conv_lhs => rw [h1']
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hc2, hs_dvd, add_zero] at h0
    rcases mul_eq_zero.mp h0 with hsz | hmod
    · omega
    · exact hmod
  · rintro ⟨hs0, h20⟩
    rw [h1, h20, hs0, mul_zero, add_zero, add_zero, Nat.mul_mod_right]

private abbrev unpackCond (N D k r c : ℕ) : Prop :=
  r < N * D ∧ r % D < 2 ^ k ∧ c % 2 ^ k = 0 ∧ c + r % D < D

private def unpackState (N D P k : ℕ) (u : Matrix (Fin N) (Fin D) ℝ) :
    Matrix (Fin P) (Fin D) ℝ :=
  Matrix.of fun r c ↦
    if h : unpackCond N D k r.1 c.1 then
      u ⟨r.1 / D, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h.1)⟩ ⟨c.1 + r.1 % D, h.2.2.2⟩
    else 0

private theorem unpackState_apply (N D P k : ℕ) (u : Matrix (Fin N) (Fin D) ℝ)
    (r : Fin P) (c : Fin D) :
    unpackState N D P k u r c =
      if h : unpackCond N D k r.1 c.1 then
        u ⟨r.1 / D, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h.1)⟩
          ⟨c.1 + r.1 % D, h.2.2.2⟩
      else 0 := by rfl

private theorem unpackState_eq_zero_of_not {N D P k : ℕ} (u : Matrix (Fin N) (Fin D) ℝ)
    {r : Fin P} {j : Fin D} (h : ¬ unpackCond N D k r.1 j.1) :
    unpackState N D P k u r j = 0 := by rw [unpackState_apply, dite_eq_right h]

private theorem unpackState_succ_eq_of_lt {N D P k : ℕ} (u : Matrix (Fin N) (Fin D) ℝ)
    {r : Fin P} {j : Fin D} (hrm : r.1 % D < 2 ^ k)
    (hj : ¬ (j.1 % 2 ^ k = 0 ∧ (j.1 / 2 ^ k) % 2 ≠ 0)) :
    unpackState N D P (k + 1) u r j = unpackState N D P k u r j := by
  have hs1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have hmod2 : j.1 % 2 ^ (k + 1) = 0 ↔ j.1 % 2 ^ k = 0 ∧ (j.1 / 2 ^ k) % 2 = 0 := by
    rw [hpow2]; exact mod_two_mul_eq_zero_iff hs1
  have hlt2 : r.1 % D < 2 ^ (k + 1) := by rw [hpow2]; omega
  rw [unpackState_apply, unpackState_apply]
  by_cases hcs : j.1 % 2 ^ k = 0
  · have hc2 : j.1 % 2 ^ (k + 1) = 0 := hmod2.mpr ⟨hcs, not_not.mp fun h ↦ hj ⟨hcs, h⟩⟩
    by_cases hcond : r.1 < N * D ∧ j.1 + r.1 % D < D
    · rw [dite_eq_left ⟨hcond.1, hlt2, hc2, hcond.2⟩, dite_eq_left ⟨hcond.1, hrm, hcs, hcond.2⟩]
    · rw [dite_eq_right (fun h ↦ hcond ⟨h.1, h.2.2.2⟩),
        dite_eq_right (fun h ↦ hcond ⟨h.1, h.2.2.2⟩)]
  · have hc2 : j.1 % 2 ^ (k + 1) ≠ 0 := fun h ↦ hcs (hmod2.mp h).1
    rw [dite_eq_right (fun h ↦ hc2 h.2.2.1), dite_eq_right (fun h ↦ hcs h.2.2.1)]

private theorem unpackState_stay_eq {N D P k : ℕ} (u : Matrix (Fin N) (Fin D) ℝ)
    {r : Fin P} {j : Fin D} (hrm : r.1 % D < 2 ^ k) :
    (if (j.1 / 2 ^ k) % 2 = 0 then (1 : ℝ) else 0) * unpackState N D P k u r j =
      unpackState N D P (k + 1) u r j := by
  by_cases hc : (j.1 / 2 ^ k) % 2 = 0
  · simp only [hc, ↓reduceIte, one_mul]
    exact (unpackState_succ_eq_of_lt u hrm (fun h ↦ h.2 hc)).symm
  · have hc2 : j.1 % 2 ^ (k + 1) ≠ 0 := by
      rw [ne_eq, pow_succ, mul_comm, mod_two_mul_eq_zero_iff (by positivity : 0 < 2 ^ k)]
      exact fun h ↦ hc h.2
    rw [unpackState_eq_zero_of_not u (fun h ↦ hc2 h.2.2.1)]; simp [hc]

private def colUnpackStepLayers {P D : ℕ} (s : ℕ) (hs : 1 ≤ s) :
    List (CyclicBaseConvLayer (32 * P) D) :=
  let destMask : Matrix (Fin P) (Fin D) ℝ :=
    Matrix.of fun _ c ↦ if (c.1 / s) % 2 = 0 ∧ c.1 + s < D then 1 else 0
  let stayMask : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun _ c ↦ if (c.1 / s) % 2 = 0 then 1 else 0
  [ { W := permMatrix (colSwapPerm s hs), B₁ := blockOnes 15, H := rowDelta (15 * P),
      B₂ := blockPut 0 destMask },
    { W := 1, B₁ := 0, H := 0, B₂ := blockOnes 0 + blockPut 15 stayMask },
    { W := 0, B₁ := blockOnes 0, H := rowDelta s + rowDelta (17 * P), B₂ := 0 } ]

private theorem colUnpackStepLayers_inKaleidoscope {P D : ℕ} (s : ℕ) (hs : 1 ≤ s)
    (L : CyclicBaseConvLayer (32 * P) D) (hL : L ∈ colUnpackStepLayers s hs) :
    InKaleidoscope 1 2 L.W := by
  simp only [colUnpackStepLayers, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · exact permMatrix_inKaleidoscope _
  · exact one_inKaleidoscope D
  · exact zero_inKaleidoscope D

private theorem evalCyclicLayerList_colUnpackStep {N D P k : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hND : N * D ≤ P) (hk : 2 ^ k < D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalCyclicLayerList (colUnpackStepLayers (2 ^ k) (Nat.one_le_pow k 2 (by decide)))
        (state32 (unpackState N D P k u) 0 0) =
      state32 (unpackState N D P (k + 1) u) 0 0 := by
  set s := 2 ^ k; have hs1 : 1 ≤ s := Nat.one_le_pow k 2 (by decide)
  have hP : 1 ≤ P := le_trans (Nat.mul_pos hN hD) hND
  have hsP : s < P := lt_of_lt_of_le hk (le_trans (Nat.le_mul_of_pos_left D hN) hND)
  have hk0 : s < 32 * P := by omega
  have hk17 : 17 * P < 32 * P := by omega
  let destMask : Matrix (Fin P) (Fin D) ℝ :=
    Matrix.of fun _ c ↦ if (c.1 / s) % 2 = 0 ∧ c.1 + s < D then 1 else 0
  let stayMask : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun _ c ↦ if (c.1 / s) % 2 = 0 then 1 else 0
  let y := unpackState N D P k u
  let ySwap : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun r c ↦ destMask r c * y r (colSwapFun s c)
  let yStay : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun r c ↦ stayMask r c * y r c
  let L1 : CyclicBaseConvLayer (32 * P) D :=
    ⟨permMatrix (colSwapPerm s hs1), blockOnes 15, rowDelta (15 * P), blockPut 0 destMask⟩
  let L2 : CyclicBaseConvLayer (32 * P) D := ⟨1, 0, 0, blockOnes 0 + blockPut 15 stayMask⟩
  let L3 : CyclicBaseConvLayer (32 * P) D := ⟨0, blockOnes 0, rowDelta s + rowDelta (17 * P), 0⟩
  have h1 : L1.eval (state32 y 0 0) = state32 ySwap y 0 := by
    simp only [L1, CyclicBaseConvLayer.eval_def, state32_eq_blockPut, blockOnes_def,
      blockRowMask_def, blockPut_zero, add_zero, blockPut_mul_right,
      cyclicConv_rowDelta_mul_blockPut hP (by decide : 15 < 32) (by decide : 0 < 32),
      zero_add, Nat.reduceMod, hadamard_add_left, hadamard_blockPut_left_eq, extractBlock_add,
      extractBlock_blockPut (by decide : 0 < 32), extractBlock_blockPut (by decide : 15 < 32),
      Nat.reduceEqDiff, ↓reduceIte, hadamard_ones_left]
    congr 2; ext a c; simp [ySwap, mul_comm, show (colSwapPerm s hs1)⁻¹ c = colSwapFun s c from rfl]
  have h2 : L2.eval (state32 ySwap y 0) = state32 ySwap yStay 0 := by
    simp only [L2, CyclicBaseConvLayer.eval_def, state32_eq_blockPut, blockPut_zero, add_zero,
      Matrix.mul_one, cyclicConv_zero_left, zero_add, blockOnes_def, blockRowMask_def,
      hadamard_add_left, hadamard_blockPut_left_eq, extractBlock_add,
      extractBlock_blockPut (by decide : 0 < 32), extractBlock_blockPut (by decide : 15 < 32),
      Nat.reduceEqDiff, ↓reduceIte, hadamard_ones_right]
    congr 1; ext a c; simp [yStay, mul_comm]
  have hySwap : ∀ a b, ySwap a b =
      (if (b.1 / s) % 2 = 0 ∧ b.1 + s < D then 1 else 0) * y a (colSwapFun s b) := fun _ _ ↦ rfl
  have hyStay : ∀ a b, yStay a b = (if (b.1 / s) % 2 = 0 then 1 else 0) * y a b := fun _ _ ↦ rfl
  rw [colUnpackStepLayers, evalCyclicLayerList_cons, evalCyclicLayerList_cons,
    evalCyclicLayerList_cons, evalCyclicLayerList_nil]
  change L3.eval (L2.eval (L1.eval (state32 y 0 0))) = _
  rw [h1, h2]; ext r j; have hr := r.isLt; rw [CyclicBaseConvLayer.eval_apply]
  simp only [L3, Matrix.mul_zero, Matrix.zero_apply, zero_add, add_zero, Matrix.add_apply,
    cyclicConv_add_left]
  by_cases hr0 : r.1 < P
  · have hb0 : (blockOnes 0 : Matrix (Fin (32 * P)) (Fin D) ℝ) r j = 1 := by
      simp [blockOnes_apply, hr0]
    rw [hb0, one_mul, state32_block0 hr hr0,
      cyclicConv_rowDelta_of_lt (17 * P) hk17 _ (by omega),
      state32_block15 (by omega) (by omega) (by omega)]
    have hpow2 : 2 ^ (k + 1) = 2 * s := by simp [s, pow_succ, mul_comm]
    have hmod2 : j.1 % (2 ^ (k + 1)) = 0 ↔ j.1 % s = 0 ∧ (j.1 / s) % 2 = 0 := by
      rw [hpow2]; exact mod_two_mul_eq_zero_iff hs1
    have hr17 : (⟨r.1 + 32 * P - 17 * P - 15 * P, by omega⟩ : Fin P) = ⟨r.1, hr0⟩ :=
      Fin.ext (by dsimp; omega)
    by_cases hrs : s ≤ r.1
    · rw [cyclicConv_rowDelta_of_le s hk0 _ hrs, state32_block0 (by omega) (by omega), hr17]
      by_cases hrm : r.1 % D < s
      · have hmod_sub := nat_sub_mod_of_mod_lt hrs hk hrm
        have hswap0 : ySwap ⟨r.1 - s, by omega⟩ j = 0 := by
          rw [hySwap]
          by_cases hc : (j.1 / s) % 2 = 0 ∧ j.1 + s < D
          · have hcf : colSwapFun s j = ⟨j.1 + s, hc.2⟩ := by simp [colSwapFun, hc.1, hc.2]
            simp only [hc, and_self, ↓reduceIte, one_mul, hcf]
            exact unpackState_eq_zero_of_not u
              (fun h ↦ by dsimp only [unpackCond] at h; rw [hmod_sub] at h; omega)
          · simp [hc]
        rw [hswap0, zero_add, hyStay]; exact unpackState_stay_eq u (r := ⟨r.1, hr0⟩) hrm
      · have hsub := nat_sub_mod_of_le_mod hD (Nat.le_of_not_lt hrm)
        rw [hyStay]; dsimp only [y]
        rw [unpackState_eq_zero_of_not (r := ⟨r.1, hr0⟩) u (fun h ↦ hrm h.2.1), mul_zero,
          add_zero, hySwap]
        by_cases hc2 : (j.1 / s) % 2 = 0 ∧ j.1 + s < D
        · have hsub_lt : r.1 - s < N * D ↔ r.1 < N * D := by
            refine ⟨fun hbd ↦ ?_, fun hbd ↦ by omega⟩
            rw [Nat.mul_comm N D] at hbd; have := Nat.div_lt_of_lt_mul hbd
            rw [hsub.2] at this; have := Nat.mod_lt r.1 hD; have := Nat.div_add_mod r.1 D; nlinarith
          have hc2_iff : j.1 % 2 ^ (k + 1) = 0 ↔ j.1 % s = 0 := by
            rw [hmod2]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hc2.1⟩⟩
          have hcf : colSwapFun s j = ⟨j.1 + s, hc2.2⟩ := by simp [colSwapFun, hc2.1, hc2.2]
          simp only [hc2.1, hc2.2, and_self, ↓reduceIte, one_mul, hcf]
          dsimp only [y]; rw [unpackState_apply, unpackState_apply]
          have hC : unpackCond N D k (r.1 - s) (j.1 + s) ↔ unpackCond N D (k + 1) r.1 j.1 := by
            refine ⟨fun h ↦ ⟨hsub_lt.mp h.1, ?_, hc2_iff.mpr ?_, ?_⟩,
              fun h ↦ ⟨hsub_lt.mpr h.1, ?_, ?_, ?_⟩⟩
            · have := h.2.1; rw [hsub.1] at this; rw [hpow2]; omega
            · have h0 := h.2.2.1; rw [show s = 2 ^ k from rfl, Nat.add_mod_right] at h0; exact h0
            · have := h.2.2.2; rw [hsub.1] at this; omega
            · rw [hsub.1]; have := h.2.1; rw [hpow2] at this; omega
            · rw [show s = 2 ^ k from rfl, Nat.add_mod_right]; exact hc2_iff.mp h.2.2.1
            · rw [hsub.1]; have := h.2.2.2; omega
          by_cases hL : unpackCond N D k (r.1 - s) (j.1 + s)
          · have hR : unpackCond N D (k + 1) r.1 j.1 := hC.mp hL
            rw [dite_eq_left hL, dite_eq_left hR]
            refine congrArg₂ u (Fin.ext ?_) (Fin.ext ?_)
            · dsimp; exact hsub.2
            · dsimp; rw [hsub.1]; omega
          · rw [dite_eq_right hL, dite_eq_right (mt hC.mpr hL)]
        · rw [unpackState_eq_zero_of_not u
            (fun h ↦ hc2 ⟨(hmod2.mp h.2.2.1).2, by have := h.2.2.2; dsimp at this; omega⟩)]
          simp [hc2]
    · have hrs' : r.1 < s := Nat.lt_of_not_ge hrs
      rw [cyclicConv_rowDelta_of_lt s hk0 _ hrs',
        state32_of_disj (by omega) (by omega) (by omega) (by omega), zero_add, hr17, hyStay]
      exact unpackState_stay_eq u (r := ⟨r.1, hr0⟩)
        (by rw [Nat.mod_eq_of_lt (lt_trans hrs' hk)]; exact hrs')
  · simp [blockOnes_apply, hr0]

private def colPackStepLayers {P D : ℕ} (s : ℕ) (hs : 1 ≤ s) :
    List (CyclicBaseConvLayer (32 * P) D) :=
  let moveRowMask : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun r _ ↦ if s ≤ r.1 % D then 1 else 0
  let stayRowMask : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun r _ ↦ if r.1 % D < s then 1 else 0
  [ { W := 0, B₁ := blockOnes 0 + blockOnes 15, H := rowDelta (0 * P) + rowDelta (15 * P),
      B₂ := 0 },
    { W := 1, B₁ := 0, H := 0, B₂ := blockPut 0 moveRowMask + blockPut 15 stayRowMask },
    { W := permMatrix (colSwapPerm s hs), B₁ := blockOnes 23, H := rowDelta (8 * P),
      B₂ := blockOnes 0 },
    { W := 0, B₁ := blockOnes 0, H := rowDelta (32 * P - s) + rowDelta (9 * P), B₂ := 0 } ]

private theorem colPackStepLayers_inKaleidoscope {P D : ℕ} (s : ℕ) (hs : 1 ≤ s)
    (L : CyclicBaseConvLayer (32 * P) D) (hL : L ∈ colPackStepLayers s hs) :
    InKaleidoscope 1 2 L.W := by
  simp only [colPackStepLayers, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · exact zero_inKaleidoscope D
  · exact one_inKaleidoscope D
  · exact permMatrix_inKaleidoscope _
  · exact zero_inKaleidoscope D

private theorem pack_move_vanish {N D P k : ℕ} (hD : 1 ≤ D) (hk : 2 ^ k < D)
    (u : Matrix (Fin N) (Fin D) ℝ) {r r' : Fin P} (hr' : r'.1 = r.1 + 2 ^ k) {j : Fin D}
    (hnot : ¬ (r.1 % D < 2 ^ k ∧ j.1 % 2 ^ k = 0 ∧ (j.1 / 2 ^ k) % 2 ≠ 0)) :
    (if 2 ^ k ≤ r'.1 % D then (1 : ℝ) else 0) *
      unpackState N D P (k + 1) u r' (colSwapFun (2 ^ k) j) = 0 := by
  set s := 2 ^ k; have hs1 : 1 ≤ s := Nat.one_le_pow k 2 (by decide)
  have hpow2 : 2 ^ (k + 1) = 2 * s := by rw [pow_succ, mul_comm]
  by_cases hwrap : r.1 % D + s < D
  · have hr'_mod : r'.1 % D = r.1 % D + s := by rw [hr']; exact (nat_add_mod_of_lt hD hwrap).1
    by_cases hrm : r.1 % D < s
    · have hj : ¬ (j.1 % s = 0 ∧ (j.1 / s) % 2 ≠ 0) := fun h ↦ hnot ⟨hrm, h⟩
      rw [unpackState_eq_zero_of_not u ?_, mul_zero]
      intro h; dsimp only [unpackCond] at h; rw [hr'_mod] at h
      have hcm := (mod_two_mul_eq_zero_iff hs1).mp (hpow2 ▸ h.2.2.1)
      by_cases h2 : (j.1 / s) % 2 = 0
      · simp only [colSwapFun, h2, ↓reduceIte] at h hcm
        split_ifs at h hcm with hjd
        · rw [Nat.add_div_right j.1 hs1] at hcm; omega
        · omega
      · have hsge : s ≤ j.1 := by
          by_contra hlt; have := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt); omega
        simp only [colSwapFun, h2, ↓reduceIte] at hcm
        exact hj ⟨Nat.mod_eq_zero_of_dvd (by
          simpa [Nat.sub_add_cancel hsge] using dvd_add (Nat.dvd_of_mod_eq_zero hcm.1) dvd_rfl),
          h2⟩
    · rw [unpackState_eq_zero_of_not u ?_, mul_zero]
      intro h; dsimp only [unpackCond] at h; rw [hr'_mod, hpow2] at h; omega
  · have h1 : r.1 + s = D * (r.1 / D + 1) + (r.1 % D + s - D) := by
      have := Nat.div_add_mod r.1 D; rw [Nat.mul_add, mul_one]; omega
    have hrmD := Nat.mod_lt r.1 hD
    have hr'_mod : r'.1 % D = r.1 % D + s - D := by
      rw [hr', h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right (show ¬ 2 ^ k ≤ r'.1 % D by rw [hr'_mod]; omega), zero_mul]

private theorem evalCyclicLayerList_colPackStep {N D P k : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hND : N * D ≤ P) (hk : 2 ^ k < D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalCyclicLayerList (colPackStepLayers (2 ^ k) (Nat.one_le_pow k 2 (by decide)))
        (state32 (unpackState N D P (k + 1) u) 0 0) =
      state32 (unpackState N D P k u) 0 0 := by
  set s := 2 ^ k; have hs1 : 1 ≤ s := Nat.one_le_pow k 2 (by decide)
  have hP : 1 ≤ P := le_trans (Nat.mul_pos hN hD) hND
  have hsP : s < P := lt_of_lt_of_le hk (le_trans (Nat.le_mul_of_pos_left D hN) hND)
  have hk9 : 9 * P < 32 * P := by omega
  have hkUp : 32 * P - s < 32 * P := by omega
  let moveRowMask : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun r _ ↦ if s ≤ r.1 % D then 1 else 0
  let stayRowMask : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun r _ ↦ if r.1 % D < s then 1 else 0
  let y := unpackState N D P (k + 1) u
  let yMove : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun r c ↦ moveRowMask r c * y r c
  let yStay : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun r c ↦ stayRowMask r c * y r c
  let yMoveSwapped : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun r c ↦ yMove r (colSwapFun s c)
  let L1 : CyclicBaseConvLayer (32 * P) D :=
    ⟨0, blockOnes 0 + blockOnes 15, rowDelta (0 * P) + rowDelta (15 * P), 0⟩
  let L2 : CyclicBaseConvLayer (32 * P) D :=
    ⟨1, 0, 0, blockPut 0 moveRowMask + blockPut 15 stayRowMask⟩
  let L3 : CyclicBaseConvLayer (32 * P) D :=
    ⟨permMatrix (colSwapPerm s hs1), blockOnes 23, rowDelta (8 * P), blockOnes 0⟩
  let L4 : CyclicBaseConvLayer (32 * P) D :=
    ⟨0, blockOnes 0, rowDelta (32 * P - s) + rowDelta (9 * P), 0⟩
  have h1 : L1.eval (state32 y 0 0) = state32 y y 0 := by
    simp only [L1, CyclicBaseConvLayer.eval_def, blockOnes_def, blockRowMask_def, Matrix.mul_zero,
      zero_add, add_zero, state32_eq_blockPut, blockPut_zero, cyclicConv_add_left,
      cyclicConv_rowDelta_mul_blockPut hP (by decide : 0 < 32) (by decide : 0 < 32),
      cyclicConv_rowDelta_mul_blockPut hP (by decide : 15 < 32) (by decide : 0 < 32),
      Nat.reduceMod, hadamard_add_left, hadamard_blockPut_left_eq, extractBlock_add,
      extractBlock_blockPut (by decide : 0 < 32), extractBlock_blockPut (by decide : 15 < 32),
      Nat.reduceEqDiff, ↓reduceIte, hadamard_ones_left]
  have h2 : L2.eval (state32 y y 0) = state32 yMove yStay 0 := by
    simp only [L2, CyclicBaseConvLayer.eval_def, state32_eq_blockPut, blockPut_zero, add_zero,
      Matrix.mul_one, cyclicConv_zero_left, zero_add, hadamard_add_left, hadamard_blockPut_left_eq,
      extractBlock_add, extractBlock_blockPut (by decide : 0 < 32),
      extractBlock_blockPut (by decide : 15 < 32), Nat.reduceEqDiff, ↓reduceIte]
    congr 1 <;> [congr 1; congr 1] <;> ext a c <;> simp [yMove, yStay, mul_comm]
  have h3 : L3.eval (state32 yMove yStay 0) = state32 yMoveSwapped 0 yStay := by
    simp only [L3, CyclicBaseConvLayer.eval_def, state32_eq_blockPut, blockOnes_def,
      blockRowMask_def, blockPut_zero, add_zero, Matrix.add_mul, blockPut_mul_right,
      cyclicConv_add_right,
      cyclicConv_rowDelta_mul_blockPut hP (by decide : 8 < 32) (by decide : 0 < 32),
      cyclicConv_rowDelta_mul_blockPut hP (by decide : 8 < 32) (by decide : 15 < 32),
      Nat.reduceAdd, Nat.reduceMod, hadamard_add_left, hadamard_blockPut_left_eq, extractBlock_add,
      extractBlock_blockPut (by decide : 0 < 32), extractBlock_blockPut (by decide : 15 < 32),
      extractBlock_blockPut (by decide : 23 < 32), Nat.reduceEqDiff, ↓reduceIte,
      hadamard_ones_left, hadamard_zero_right, zero_add]
    congr 2; ext a c
    simp [yMoveSwapped, show (colSwapPerm s hs1)⁻¹ c = colSwapFun s c from rfl]
  have hyStay : ∀ a b, yStay a b = (if a.1 % D < s then 1 else 0) * y a b := fun _ _ ↦ rfl
  have hyMove : ∀ a b, yMoveSwapped a b =
      (if s ≤ a.1 % D then 1 else 0) * y a (colSwapFun s b) := fun _ _ ↦ rfl
  rw [colPackStepLayers, evalCyclicLayerList_cons, evalCyclicLayerList_cons,
    evalCyclicLayerList_cons, evalCyclicLayerList_cons, evalCyclicLayerList_nil]
  change L4.eval (L3.eval (L2.eval (L1.eval (state32 y 0 0)))) = _
  rw [h1, h2, h3]; ext r j; have hr := r.isLt; rw [CyclicBaseConvLayer.eval_apply]
  simp only [L4, Matrix.mul_zero, Matrix.zero_apply, zero_add, add_zero, Matrix.add_apply,
    cyclicConv_add_left]
  by_cases hr0 : r.1 < P
  · have hb0 : (blockOnes 0 : Matrix (Fin (32 * P)) (Fin D) ℝ) r j = 1 := by
      simp [blockOnes_apply, hr0]
    rw [hb0, one_mul, state32_block0 hr hr0,
      cyclicConv_rowDelta_of_lt (9 * P) hk9 _ (by omega),
      state32_block23 (by omega) (by omega) (by omega),
      cyclicConv_rowDelta_of_lt (32 * P - s) hkUp _ (by omega)]
    have hpow2 : 2 ^ (k + 1) = 2 * s := by simp [s, pow_succ, mul_comm]
    have hmod2 : ∀ c : ℕ, c % (2 ^ (k + 1)) = 0 ↔ c % s = 0 ∧ (c / s) % 2 = 0 := fun c ↦ by
      rw [hpow2]; exact mod_two_mul_eq_zero_iff hs1
    have hr9 : (⟨r.1 + 32 * P - 9 * P - 23 * P, by omega⟩ : Fin P) = ⟨r.1, hr0⟩ :=
      Fin.ext (by dsimp; omega)
    by_cases hup : r.1 + s < P
    · have hrUp : (⟨r.1 + 32 * P - (32 * P - s), by omega⟩ : Fin P) = ⟨r.1 + s, hup⟩ :=
        Fin.ext (by dsimp; omega)
      rw [state32_block0 (by omega) (by omega), hrUp, hr9]
      by_cases hmv : r.1 % D < s ∧ j.1 % s = 0 ∧ (j.1 / s) % 2 ≠ 0
      · rcases hmv with ⟨hrm, hj⟩
        have hj2 : j.1 % 2 ^ (k + 1) ≠ 0 := fun h ↦ hj.2 ((hmod2 j.1).mp h).2
        have hsge : s ≤ j.1 := by
          by_contra hlt; have := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt); omega
        rw [hyStay]; dsimp only [y]
        rw [unpackState_eq_zero_of_not (r := ⟨r.1, hr0⟩) u (fun h ↦ hj2 h.2.2.1), mul_zero,
          add_zero]
        by_cases hwrap : r.1 % D + s < D
        · have hcf : colSwapFun s j = ⟨j.1 - s, by omega⟩ := by simp [colSwapFun, hj.2]
          have hc' : (j.1 - s) % 2 ^ (k + 1) = 0 := by
            rw [hmod2]; have hdiv : j.1 / s = (j.1 - s) / s + 1 := by
              simpa [Nat.sub_add_cancel hsge] using Nat.add_div_right (j.1 - s) hs1
            exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hj.1) dvd_rfl),
              by omega⟩
          have hadd := nat_add_mod_of_lt hD hwrap
          have hlt_nd : r.1 + s < N * D ↔ r.1 < N * D := by
            refine ⟨fun hbd ↦ by omega, fun hbd ↦ ?_⟩
            rw [Nat.mul_comm N D] at hbd; have := Nat.div_lt_of_lt_mul hbd
            have := Nat.div_add_mod r.1 D; nlinarith
          have hrp : (⟨r.1 + s, hup⟩ : Fin P).1 % D = r.1 % D + s := hadd.1
          have hrq : (⟨r.1 + s, hup⟩ : Fin P).1 / D = r.1 / D := hadd.2
          rw [hyMove]; simp only [show s ≤ (r.1 + s) % D by rw [hadd.1]; omega, ↓reduceIte,
            one_mul, hcf]
          dsimp only [y]; rw [unpackState_apply, unpackState_apply]
          have hC : unpackCond N D (k + 1) (r.1 + s) (j.1 - s) ↔
              unpackCond N D k r.1 j.1 := by
            refine ⟨fun h ↦ ⟨hlt_nd.mp h.1, hrm, hj.1, ?_⟩,
              fun h ↦ ⟨hlt_nd.mpr h.1, ?_, hc', ?_⟩⟩
            · have := h.2.2.2; rw [hadd.1] at this; omega
            · rw [hadd.1, hpow2]; change r.1 % D < s at hrm; omega
            · rw [hadd.1]; have := h.2.2.2; omega
          by_cases hL : unpackCond N D (k + 1) (r.1 + s) (j.1 - s)
          · have hR : unpackCond N D k r.1 j.1 := hC.mp hL
            rw [dite_eq_left hL, dite_eq_left hR]
            refine congrArg₂ u (Fin.ext ?_) (Fin.ext ?_)
            · dsimp; exact hadd.2
            · dsimp; rw [hadd.1]; omega
          · rw [dite_eq_right hL, dite_eq_right (mt hC.mpr hL)]
        · have hadd := nat_add_mod_of_ge hk hrm (Nat.le_of_not_lt hwrap)
          rw [hyMove, ite_eq_right (show ¬ s ≤ (r.1 + s) % D by rw [hadd]; omega), zero_mul,
            unpackState_eq_zero_of_not u (fun h ↦ by have := h.2.2.2; dsimp at this; omega)]
      · have hmv0 : yMoveSwapped ⟨r.1 + s, hup⟩ j = 0 := by
          rw [hyMove]; exact pack_move_vanish hD hk u (r := ⟨r.1, hr0⟩) rfl hmv
        rw [hmv0, zero_add, hyStay]
        by_cases hrm : r.1 % D < s
        · rw [ite_eq_left hrm, one_mul]
          exact unpackState_succ_eq_of_lt u (r := ⟨r.1, hr0⟩) hrm (fun hj ↦ hmv ⟨hrm, hj⟩)
        · rw [ite_eq_right hrm, zero_mul]
          exact (unpackState_eq_zero_of_not (r := ⟨r.1, hr0⟩) u (fun h ↦ hrm h.2.1)).symm
    · rw [state32_of_disj (by omega) (by omega) (by omega) (by omega), zero_add, hr9, hyStay]
      by_cases hrm : r.1 % D < s
      · rw [ite_eq_left hrm, one_mul]
        by_cases hj : j.1 % s = 0 ∧ (j.1 / s) % 2 ≠ 0
        · have hj2 : j.1 % 2 ^ (k + 1) ≠ 0 := fun h ↦ hj.2 ((hmod2 j.1).mp h).2
          have hnot : ¬ (r.1 < N * D ∧ j.1 + r.1 % D < D) := by
            rintro ⟨hbd, hjd⟩; rw [Nat.mul_comm N D] at hbd
            have hq := Nat.div_lt_of_lt_mul hbd; have hdiv := Nat.div_add_mod r.1 D
            have : D * (r.1 / D) + D ≤ N * D := by nlinarith
            have hsge : s ≤ j.1 := by
              by_contra hlt; have := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt); omega
            omega
          dsimp only [y]
          rw [unpackState_eq_zero_of_not (r := ⟨r.1, hr0⟩) u (fun h ↦ hj2 h.2.2.1),
            unpackState_eq_zero_of_not (r := ⟨r.1, hr0⟩) u (fun h ↦ hnot ⟨h.1, h.2.2.2⟩)]
        · exact unpackState_succ_eq_of_lt u (r := ⟨r.1, hr0⟩) hrm hj
      · rw [ite_eq_right hrm, zero_mul]
        exact (unpackState_eq_zero_of_not (r := ⟨r.1, hr0⟩) u (fun h ↦ hrm h.2.1)).symm
  · simp [blockOnes_apply, hr0]

private noncomputable def mulStridePerm {N D P : ℕ} (hND : N * D ≤ P) (hD : 1 ≤ D) :
    Equiv.Perm (Fin P) :=
  let S : Finset (Fin P) := Finset.univ.filter fun i ↦ i.1 < N
  let T : Finset (Fin P) := Finset.univ.filter fun j ↦ j.1 % D = 0 ∧ j.1 / D < N
  let eST : {i : Fin P // i ∈ S} ≃ {j : Fin P // j ∈ T} :=
    { toFun := fun ⟨i, hi⟩ ↦ by
        have hiN : i.1 < N := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.1 * D, lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hiN hD) hND⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mul_mod_left _ _, by
            simpa [Nat.mul_div_left _ hD] using hiN⟩⟩
      invFun := fun ⟨j, hj⟩ ↦ by
        have hj' := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.1 / D, lt_of_lt_of_le hj'.2 (le_trans (Nat.le_mul_of_pos_right N hD) hND)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.2⟩⟩
      left_inv := fun ⟨i, _⟩ ↦ by ext; dsimp; exact Nat.mul_div_cancel i.1 hD
      right_inv := fun ⟨j, hj⟩ ↦ by
        have hj' := (Finset.mem_filter.mp hj).2
        ext; dsimp; have := Nat.div_add_mod j.1 D; rw [hj'.1, add_zero] at this; linarith }
  have hcard : Fintype.card {i : Fin P // i ∉ S} = Fintype.card {j : Fin P // j ∉ T} := by
    simp only [Fintype.card_subtype_compl]
    exact congrArg (Fintype.card (Fin P) - ·) (Fintype.card_congr eST)
  (Equiv.sumCompl (· ∈ S)).symm.trans
    ((eST.sumCongr (Fintype.equivOfCardEq hcard)).trans (Equiv.sumCompl (· ∈ T)))

private theorem mulStridePerm_apply {N D P : ℕ} (hND : N * D ≤ P) (hD : 1 ≤ D) (i : Fin N) :
    mulStridePerm hND hD ⟨i.1, lt_of_lt_of_le i.isLt
      (le_trans (Nat.le_mul_of_pos_right N hD) hND)⟩ =
      ⟨i.1 * D, lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right i.isLt hD) hND⟩ := by
  let S : Finset (Fin P) := Finset.univ.filter fun x ↦ x.1 < N
  have hiS : (⟨i.1, lt_of_lt_of_le i.isLt (le_trans (Nat.le_mul_of_pos_right N hD) hND)⟩ :
      Fin P) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  simp [mulStridePerm, S, Equiv.sumCompl_symm_apply_of_pos hiS]

private theorem mulStridePerm_inv_of_T {N D P : ℕ} (hND : N * D ≤ P) (hD : 1 ≤ D)
    {j : Fin P} (hm : j.1 % D = 0) (hd : j.1 / D < N) :
    (mulStridePerm hND hD)⁻¹ j =
      ⟨j.1 / D, lt_of_lt_of_le hd (le_trans (Nat.le_mul_of_pos_right N hD) hND)⟩ := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  have h1 := mulStridePerm_apply hND hD ⟨j.1 / D, hd⟩
  have hj_eq : (⟨(j.1 / D) * D, lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd hD) hND⟩ :
      Fin P) = j := by
    ext; dsimp; have := Nat.div_add_mod j.1 D; rw [hm, add_zero] at this; linarith
  simpa [hj_eq] using h1.symm

private theorem mulStridePerm_inv_not_lt {N D P : ℕ} (hND : N * D ≤ P) (hD : 1 ≤ D)
    {j : Fin P} (hj : ¬ (j.1 % D = 0 ∧ j.1 / D < N)) : ¬ ((mulStridePerm hND hD)⁻¹ j).1 < N := by
  intro hlt
  have heq := mulStridePerm_apply hND hD ⟨((mulStridePerm hND hD)⁻¹ j).1, hlt⟩
  change (mulStridePerm hND hD) ((mulStridePerm hND hD).symm j) = _ at heq
  rw [Equiv.apply_symm_apply] at heq; apply hj; rw [heq]
  exact ⟨Nat.mul_mod_left _ _, by simpa [Nat.mul_div_left _ hD] using hlt⟩

private def colBitWidth (D : ℕ) : ℕ := if D ≤ 1 then 0 else Nat.log 2 (D - 1) + 1

private theorem colBitWidth_le {D P : ℕ} (hD : D ≤ 2 ^ P) : colBitWidth D ≤ P := by
  by_cases hD1 : D ≤ 1
  · simp [colBitWidth, hD1]
  · have hlt : Nat.log 2 (D - 1) < P := by
      by_contra hge
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_not_lt hge)
      have := Nat.pow_log_le_self 2 (by omega : D - 1 ≠ 0); omega
    simp only [colBitWidth, hD1, ↓reduceIte]; omega

private theorem le_pow_colBitWidth (D : ℕ) : D ≤ 2 ^ colBitWidth D := by
  by_cases hD1 : D ≤ 1
  · simp [colBitWidth, hD1]
  · simp only [colBitWidth, hD1, ↓reduceIte]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (D - 1); omega

private theorem pow_lt_of_lt_colBitWidth {D m : ℕ} (hm : m < colBitWidth D) : 2 ^ m < D := by
  have hD1 : ¬ D ≤ 1 := by by_contra h1; simp [colBitWidth, h1] at hm
  simp only [colBitWidth, hD1, ↓reduceIte] at hm
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : m ≤ Nat.log 2 (D - 1))
  have := Nat.pow_log_le_self 2 (by omega : D - 1 ≠ 0); omega

private theorem unpackState_colBitWidth {N D P : ℕ} (hD : 1 ≤ D) (u : Matrix (Fin N) (Fin D) ℝ) :
    unpackState N D P (colBitWidth D) u = Matrix.of fun k c ↦
      if hk : k.1 < N * D ∧ c.1 = 0 then flattenMat u ⟨k.1, hk.1⟩ else 0 := by
  have hpow := le_pow_colBitWidth D; ext r c; rw [unpackState_apply]; simp only [Matrix.of_apply]
  have hc0 : c.1 % 2 ^ colBitWidth D = 0 ↔ c.1 = 0 :=
    ⟨fun h ↦ by have := Nat.mod_eq_of_lt (lt_of_lt_of_le c.isLt hpow); omega,
      fun h ↦ by simp [h]⟩
  have hrmq : r.1 % D < 2 ^ colBitWidth D := lt_of_lt_of_le (Nat.mod_lt r.1 hD) hpow
  by_cases hcond : r.1 < N * D ∧ c.1 = 0
  · have hcc : c.1 + r.1 % D < D := by rw [hcond.2, zero_add]; exact Nat.mod_lt r.1 hD
    have hsat : unpackCond N D (colBitWidth D) r.1 c.1 := ⟨hcond.1, hrmq, hc0.mpr hcond.2, hcc⟩
    rw [dite_eq_left hsat, dite_eq_left hcond, flattenMat_apply]
    have hpair : (⟨r.1 / D, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcond.1)⟩,
        ⟨c.1 + r.1 % D, hcc⟩) = finProdFinEquiv.symm ⟨r.1, hcond.1⟩ :=
      (Equiv.eq_symm_apply finProdFinEquiv).mpr (Fin.ext (by
        simp only [finProdFinEquiv_apply_val, hcond.2, zero_add]
        linarith [Nat.div_add_mod r.1 D]))
    exact congrArg (fun p ↦ u p.1 p.2) hpair
  · have hnsat : ¬ unpackCond N D (colBitWidth D) r.1 c.1 := fun h ↦ hcond ⟨h.1, hc0.mp h.2.2.1⟩
    rw [dite_eq_right hnsat, dite_eq_right hcond]

private theorem exists_layers_for_unpack {N D r : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hND : N * D ≤ 2 ^ r) :
    ∃ ls : List (CyclicBaseConvLayer (32 * 2 ^ r) D),
      ls.length ≤ 7 * r ∧ (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ,
        evalCyclicLayerList ls (state32 (zeroPadMat u) 0 0) =
          state32 (Matrix.of fun k c ↦ if hk : k.1 < N * D ∧ c.1 = 0 then
            flattenMat u ⟨k.1, hk.1⟩ else 0) 0 0 := by
  let P := 2 ^ r; let πPerm := mulStridePerm hND hD; let q := colBitWidth D
  obtain ⟨ls0, hlen0, hK0, hEval0⟩ := exists_layers_for_permMatrix (D := D) πPerm⁻¹
  have hq_le : q ≤ r := colBitWidth_le (le_trans (Nat.le_mul_of_pos_left D hN) hND)
  have hsteps : ∀ m ≤ q, ∃ ls : List (CyclicBaseConvLayer (32 * P) D),
      ls.length = 3 * m ∧ (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ,
        evalCyclicLayerList ls (state32 (unpackState N D P 0 u) 0 0) =
          state32 (unpackState N D P m u) 0 0 := by
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ ↦ evalCyclicLayerList_nil _⟩
    | succ m ih =>
        intro hm; obtain ⟨lsA, hlenA, hKA, hEA⟩ := ih (Nat.le_of_succ_le hm)
        refine ⟨lsA ++ colUnpackStepLayers (2 ^ m) (Nat.one_le_pow m 2 (by decide)),
          by simp [colUnpackStepLayers, hlenA]; ring,
          fun L hL ↦ (List.mem_append.mp hL).elim (hKA L)
            (colUnpackStepLayers_inKaleidoscope _ _ L), fun u ↦ ?_⟩
        rw [evalCyclicLayerList_append, hEA,
          evalCyclicLayerList_colUnpackStep hN hD hND (pow_lt_of_lt_colBitWidth hm)]
  obtain ⟨lsS, hlenS, hKS, hES⟩ := hsteps q le_rfl
  refine ⟨ls0 ++ lsS, by simp [hlen0, hlenS]; omega,
    fun L hL ↦ (List.mem_append.mp hL).elim (hK0 L) (hKS L), fun u ↦ ?_⟩
  rw [evalCyclicLayerList_append]
  have hp0 : (Matrix.of fun r c ↦ (zeroPadMat u : Matrix (Fin P) (Fin D) ℝ) (πPerm⁻¹ r) c) =
      unpackState N D P 0 u := by
    ext r c; rw [unpackState_apply]; simp only [Matrix.of_apply, zeroPadMat_apply, c.isLt,
      ↓reduceDIte, unpackCond, pow_zero, Nat.mod_one, Nat.lt_one_iff]
    by_cases hcond : r.1 % D = 0 ∧ r.1 / D < N
    · have hnd : r.1 < N * D := by
        have := Nat.div_add_mod r.1 D
        have : r.1 = (r.1 / D) * D := by rw [hcond.1, add_zero] at this; linarith
        rw [this]; exact Nat.mul_lt_mul_of_pos_right hcond.2 hD
      rw [mulStridePerm_inv_of_T hND hD hcond.1 hcond.2]; simp [hcond, hnd, c.isLt]
    · have hnot : ¬ (πPerm⁻¹ r).1 < N := mulStridePerm_inv_not_lt hND hD hcond
      have hnot' : ¬ (r.1 < N * D ∧ r.1 % D = 0 ∧ True ∧ c.1 + r.1 % D < D) :=
        fun h ↦ hcond ⟨h.2.1, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h.1)⟩
      rw [dite_eq_right hnot, dite_eq_right hnot']
  rw [hEval0, hp0, hES, unpackState_colBitWidth hD]

private theorem exists_layers_for_pack {N D r : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hND : N * D ≤ 2 ^ r) :
    ∃ ls : List (CyclicBaseConvLayer (32 * 2 ^ r) D),
      ls.length ≤ 8 * r ∧ (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ v : Fin (N * D) → ℝ,
        evalCyclicLayerList ls (state32 (Matrix.of fun k c ↦
            if hk : k.1 < N * D ∧ c.1 = 0 then v ⟨k.1, hk.1⟩ else 0) 0 0) =
          state32 (zeroPadMat (unflattenVec v)) 0 0 := by
  let P := 2 ^ r; let πPerm := mulStridePerm hND hD; let q := colBitWidth D
  have hq_le : q ≤ r := colBitWidth_le (le_trans (Nat.le_mul_of_pos_left D hN) hND)
  have hsteps : ∀ m ≤ q, ∃ ls : List (CyclicBaseConvLayer (32 * P) D),
      ls.length = 4 * m ∧ (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ,
        evalCyclicLayerList ls (state32 (unpackState N D P q u) 0 0) =
          state32 (unpackState N D P (q - m) u) 0 0 := by
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ ↦ evalCyclicLayerList_nil _⟩
    | succ m ih =>
        intro hm; obtain ⟨lsA, hlenA, hKA, hEA⟩ := ih (Nat.le_of_succ_le hm)
        refine ⟨lsA ++ colPackStepLayers (2 ^ (q - (m + 1))) (Nat.one_le_pow _ 2 (by decide)),
          by simp [colPackStepLayers, hlenA]; ring,
          fun L hL ↦ (List.mem_append.mp hL).elim (hKA L)
            (colPackStepLayers_inKaleidoscope _ _ L), fun u ↦ ?_⟩
        rw [evalCyclicLayerList_append, hEA, show q - m = q - (m + 1) + 1 by omega]
        exact evalCyclicLayerList_colPackStep hN hD hND (pow_lt_of_lt_colBitWidth (by omega)) u
  obtain ⟨lsS, hlenS, hKS, hES⟩ := hsteps q le_rfl
  obtain ⟨ls1, hlen1, hK1, hEval1⟩ := exists_layers_for_permMatrix (D := D) πPerm
  refine ⟨lsS ++ ls1, by simp [hlenS, hlen1]; omega,
    fun L hL ↦ (List.mem_append.mp hL).elim (hKS L) (hK1 L), fun v ↦ ?_⟩
  rw [evalCyclicLayerList_append]
  have hinit : (Matrix.of fun k c ↦ if hk : k.1 < N * D ∧ c.1 = 0 then v ⟨k.1, hk.1⟩ else 0) =
      unpackState N D P q (unflattenVec v) := by
    rw [unpackState_colBitWidth hD]; ext k c; simp only [Matrix.of_apply]
    by_cases hk : k.1 < N * D ∧ c.1 = 0
    · simp only [hk, and_self, ↓reduceDIte, flattenMat_apply, unflattenVec_apply, Prod.mk.eta,
        Equiv.apply_symm_apply]
    · simp only [hk, ↓reduceDIte]
  rw [hinit, hES, Nat.sub_self, hEval1]; congr 1; ext i c
  simp only [Matrix.of_apply]; rw [unpackState_apply]; simp only [unpackCond, pow_zero, Nat.mod_one,
    Nat.lt_one_iff, zeroPadMat_apply, c.isLt, ↓reduceDIte]
  by_cases hi : i.1 < N
  · rw [show i = ⟨(⟨i.1, hi⟩ : Fin N).1, lt_of_lt_of_le hi
      (le_trans (Nat.le_mul_of_pos_right N hD) hND)⟩ from rfl, mulStridePerm_apply]
    have hnd : i.1 * D < N * D := Nat.mul_lt_mul_of_pos_right hi hD
    simp [hi, hnd, Nat.mul_mod_left, Nat.mul_div_left _ hD, c.isLt]
  · have hnot : ¬ ((πPerm i).1 < N * D ∧ (πPerm i).1 % D = 0) := by
      rintro ⟨h1, h2⟩
      have hd : (πPerm i).1 / D < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have heq := mulStridePerm_inv_of_T hND hD h2 hd
      change (mulStridePerm hND hD).symm (mulStridePerm hND hD i) = _ at heq
      rw [Equiv.symm_apply_apply] at heq; exact hi (by rw [heq]; exact hd)
    have hnot' : ¬ ((πPerm i).1 < N * D ∧ (πPerm i).1 % D = 0 ∧ True ∧
        c.1 + (πPerm i).1 % D < D) := fun h ↦ hnot ⟨h.1, h.2.1⟩
    rw [dite_eq_right hnot', dite_eq_right hi]

private theorem eval_block0_mask {P D : ℕ} (X M : Matrix (Fin P) (Fin D) ℝ) :
    ({ W := 1, B₁ := 0, H := 0, B₂ := blockPut 0 M } :
      CyclicBaseConvLayer (32 * P) D).eval (state32 X 0 0) =
      state32 (Matrix.hadamard X M) 0 0 := by
  simp only [CyclicBaseConvLayer.eval_def, state32_eq_blockPut, blockPut_zero, add_zero,
    Matrix.mul_one, cyclicConv_zero_left, zero_add, hadamard_blockPut_left_eq,
    extractBlock_blockPut (by decide : 0 < 32), ↓reduceIte]

private theorem eval_block0_addConst {P D : ℕ} (X C : Matrix (Fin P) (Fin D) ℝ) :
    ({ W := 1, B₁ := blockPut 0 C, H := 0, B₂ := blockOnes 0 } :
      CyclicBaseConvLayer (32 * P) D).eval (state32 X 0 0) = state32 (X + C) 0 0 := by
  simp only [CyclicBaseConvLayer.eval_def, state32_eq_blockPut, blockOnes_def, blockRowMask_def,
    blockPut_zero, add_zero, Matrix.mul_one, cyclicConv_zero_left, zero_add, blockPut_add,
    hadamard_blockPut_left_eq, extractBlock_blockPut (by decide : 0 < 32), ↓reduceIte,
    hadamard_ones_right]

/-- Simulates any layered `(N * D, s, Δ, w)`-arithmetic circuit (`1 ≤ D`) by a cyclic `BaseConv`
network with `Δ' = O((Δ + 1) * (log(w + N * D) + 1))`, `N' = O(w + N * D)`, and `(BB^*)^1_2`
weights (`thm:AC-BC-equiv-zoology`). -/
theorem circuit_to_cyclicBaseConv {N D s Δ w : ℕ} (hD : 1 ≤ D)
    (C : LayeredCircuit (N * D) (N * D)) (hC : IsCircuitOfType (N * D) s Δ w C) :
    ∃ (Δ' N' : ℕ) (M : CyclicBaseConvNetwork N Δ' D N' D),
      Δ' ≤ 50 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) ∧
      N' ≤ 64 * (w + N * D) ∧
      (∀ t, InKaleidoscope 1 2 (M.layers t).W) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ, M.eval u = unflattenVec (C.eval (flattenMat u)) := by
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨0, 0, ⟨le_rfl, le_rfl, 0, 0, le_rfl, (Nat.zero_add D).le, finZeroElim⟩,
      Nat.zero_le _, Nat.zero_le _, fun t ↦ Fin.elim0 t, fun u ↦ ?_⟩
    ext i; exact Fin.elim0 i
  have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0; rw [isCircuitOfType_iff] at hC
  have hCw : C.width ≤ w := hC.2.2; have hCd : C.depth ≤ Δ := hC.2.1
  let B := max 1 (max w (N * D)); let r := Nat.log 2 B + 1; let P := 2 ^ r
  have hr1 : 1 ≤ r := Nat.le_add_left 1 _
  have hB_lt : B < P := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
  have hw_le : C.width ≤ P :=
    le_trans hCw (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_lt.le)
  have hND_le : N * D ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB_lt.le
  have hN_le_P : N ≤ P := le_trans (Nat.le_mul_of_pos_right N hD) hND_le
  have hP_bd : P ≤ 2 * B := by
    have := Nat.pow_log_le_self 2 (by omega : B ≠ 0)
    simp only [P, r, pow_succ, mul_comm]; omega
  have hB_le : B ≤ w + N * D :=
    max_le (Nat.le_add_left_of_le (Nat.mul_pos hN hD)) (max_le (Nat.le_add_right _ _)
      (Nat.le_add_left _ _))
  have hr_bd : r ≤ Nat.log 2 (max 2 (w + N * D)) + 1 := by
    have hlog : Nat.log 2 B ≤ Nat.log 2 (max 2 (w + N * D)) := Nat.log_mono_right (by omega); omega
  obtain ⟨lsUnpack, hlenUnpack, hKUnpack, hEvalUnpack⟩ := exists_layers_for_unpack hN hD hND_le
  let fInit : Fin P → Fin P := fun j ↦
    if hj : j.1 < C.width then match C.init ⟨j.1, hj⟩ with
      | .inl _ => 0 | .inr idx => ⟨idx.1, lt_of_lt_of_le idx.isLt hND_le⟩ else 0
  obtain ⟨lsInitRoute, hlenInitRoute, hKInitRoute, hEvalInitRoute⟩ :=
    exists_layers_for_funRouting (D := D) fInit
  let initKeepMask : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun j c ↦
    if c.1 = 0 then (if hj : j.1 < C.width then
      match C.init ⟨j.1, hj⟩ with | .inr _ => 1 | .inl _ => 0 else 0) else 0
  let initConstMat : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun j c ↦
    if c.1 = 0 then (if hj : j.1 < C.width then
      match C.init ⟨j.1, hj⟩ with | .inl a => a | .inr _ => 0 else 0) else 0
  let initKeepLayer : CyclicBaseConvLayer (32 * P) D := ⟨1, 0, 0, blockPut 0 initKeepMask⟩
  let initAddLayer : CyclicBaseConvLayer (32 * P) D :=
    ⟨1, blockPut 0 initConstMat, 0, blockOnes 0⟩
  let liftStep : Fin C.depth → Fin P → StepGate P := fun t j ↦
    if hj : j.1 < C.width then match C.steps t ⟨j.1, hj⟩ with
      | .const c => .const c | .copy a => .copy ⟨a.1, lt_of_lt_of_le a.isLt hw_le⟩
      | .add a b => .add ⟨a.1, lt_of_lt_of_le a.isLt hw_le⟩ ⟨b.1, lt_of_lt_of_le b.isLt hw_le⟩
      | .mul a b => .mul ⟨a.1, lt_of_lt_of_le a.isLt hw_le⟩ ⟨b.1, lt_of_lt_of_le b.isLt hw_le⟩
    else .const 0
  have hStepExist : ∀ m ≤ C.depth, ∃ ls : List (CyclicBaseConvLayer (32 * P) D),
      ls.length = m * (20 * r + 7) ∧ (∀ L ∈ ls, InKaleidoscope 1 2 L.W) ∧
      ∀ (u : Matrix (Fin N) (Fin D) ℝ) (x0 : Matrix (Fin P) (Fin D) ℝ),
        (∀ j : Fin C.width, x0 ⟨j.1, lt_of_lt_of_le j.isLt hw_le⟩ ⟨0, hD⟩ =
          C.initVals (flattenMat u) j) →
        ∃ xm : Matrix (Fin P) (Fin D) ℝ,
          evalCyclicLayerList ls (state32 x0 0 0) = state32 xm 0 0 ∧
          ∀ j : Fin C.width, xm ⟨j.1, lt_of_lt_of_le j.isLt hw_le⟩ ⟨0, hD⟩ =
            C.layerVals (flattenMat u) m j := by
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨[], by simp, fun _ h ↦ False.elim (List.not_mem_nil h),
        fun u x0 hx0 ↦ ⟨x0, evalCyclicLayerList_nil _,
          fun j ↦ by rw [LayeredCircuit.layerVals_zero]; exact hx0 j⟩⟩
    | succ m ih =>
        intro hm; obtain ⟨lsA, hlenA, hKA, hEA⟩ := ih (Nat.le_of_succ_le hm)
        obtain ⟨lsS, hlenS, hKS, hES⟩ := exists_layers_for_stepGates (D := D) (liftStep ⟨m, hm⟩)
        refine ⟨lsA ++ lsS, by simp [hlenA, hlenS]; ring,
          fun L hL ↦ (List.mem_append.mp hL).elim (hKA L) (hKS L), fun u x0 hx0 ↦ ?_⟩
        obtain ⟨xm, hxmEval, hxmSpec⟩ := hEA u x0 hx0
        refine ⟨Matrix.of fun i c ↦ (liftStep ⟨m, hm⟩ i).eval (fun k ↦ xm k c), ?_, fun j ↦ ?_⟩
        · rw [evalCyclicLayerList_append, hxmEval, hES]
        · simp only [Matrix.of_apply, liftStep, j.isLt, ↓reduceDIte,
            LayeredCircuit.layerVals_succ_of_lt C _ hm j]
          have hj_eq : (⟨j.1, j.isLt⟩ : Fin C.width) = j := Fin.ext rfl
          rw [hj_eq]; cases hgate : C.steps ⟨m, hm⟩ j <;> simp [hxmSpec]
  obtain ⟨lsSteps, hlenSteps, hKSteps, hEvalSteps⟩ := hStepExist C.depth le_rfl
  let fOut : Fin P → Fin P := fun k ↦
    if hk : k.1 < N * D then ⟨(C.outputs ⟨k.1, hk⟩).1, lt_of_lt_of_le (C.outputs _).isLt hw_le⟩
    else 0
  obtain ⟨lsOutRoute, hlenOutRoute, hKOutRoute, hEvalOutRoute⟩ :=
    exists_layers_for_funRouting (D := D) fOut
  let outKeepMask : Matrix (Fin P) (Fin D) ℝ :=
    Matrix.of fun k c ↦ if k.1 < N * D ∧ c.1 = 0 then 1 else 0
  let outMaskLayer : CyclicBaseConvLayer (32 * P) D := ⟨1, 0, 0, blockPut 0 outKeepMask⟩
  obtain ⟨lsPack, hlenPack, hKPack, hEvalPack⟩ := exists_layers_for_pack hN hD hND_le
  let lsAll : List (CyclicBaseConvLayer (32 * P) D) :=
    lsUnpack ++ lsInitRoute ++ [initKeepLayer, initAddLayer] ++ lsSteps ++ lsOutRoute ++
      [outMaskLayer] ++ lsPack
  have hLen : lsAll.length ≤ 50 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) := by
    have hsum : lsAll.length = lsUnpack.length + lsInitRoute.length + 2 + lsSteps.length +
        lsOutRoute.length + 1 + lsPack.length := by simp [lsAll]; omega
    have h1 : lsAll.length ≤ 35 * r + 3 + C.depth * (20 * r + 7) := by
      rw [hsum, hlenInitRoute, hlenSteps, hlenOutRoute]; omega
    have h2 : 35 * r + 3 + C.depth * (20 * r + 7) ≤ 50 * (Δ + 1) * r := by nlinarith [hr1, hCd]
    exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_left _ hr_bd))
  have hKAll : ∀ L ∈ lsAll, InKaleidoscope 1 2 L.W := fun L hL ↦ by
    simp only [lsAll, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with ((((((h | h) | rfl | rfl) | h) | h) | rfl) | h)
    · exact hKUnpack _ h
    · exact hKInitRoute _ h
    · exact one_inKaleidoscope D
    · exact one_inKaleidoscope D
    · exact hKSteps _ h
    · exact hKOutRoute _ h
    · exact one_inKaleidoscope D
    · exact hKPack _ h
  have hN_le_32P : N ≤ 32 * P := le_trans hN_le_P (by omega)
  refine ⟨lsAll.length, 32 * P,
    ⟨hN_le_32P, le_rfl, 0, 0, by rw [Nat.zero_add]; exact hN_le_32P, (Nat.zero_add D).le,
      fun t ↦ lsAll[t]⟩, hLen, by nlinarith [hP_bd, hB_le],
    fun t ↦ hKAll lsAll[t] (List.getElem_mem t.isLt), fun u ↦ ?_⟩
  · rw [CyclicBaseConvNetwork.eval_def]; dsimp only; rw [evalCyclicLayerSeq_of_list]
    have hZero : (zeroPadMat u : Matrix (Fin (32 * P)) (Fin D) ℝ) =
        state32 (zeroPadMat u : Matrix (Fin P) (Fin D) ℝ) 0 0 := by
      ext r c; by_cases hr : r.1 < P <;> simp [zeroPadMat_apply, state32_apply, hr]; omega
    let xUnpacked : Matrix (Fin P) (Fin D) ℝ := Matrix.of fun k c ↦
      if hk : k.1 < N * D ∧ c.1 = 0 then flattenMat u ⟨k.1, hk.1⟩ else 0
    let xInit := Matrix.hadamard (Matrix.of fun j c ↦ xUnpacked (fInit j) c) initKeepMask +
      initConstMat
    have hxInit : ∀ j : Fin C.width, xInit ⟨j.1, lt_of_lt_of_le j.isLt hw_le⟩ ⟨0, hD⟩ =
        C.initVals (flattenMat u) j := fun j ↦ by
      dsimp only [xInit, Matrix.add_apply, Matrix.hadamard_apply, Matrix.of_apply,
        initKeepMask, initConstMat, fInit]
      simp only [LayeredCircuit.initVals_apply, j.isLt, ↓reduceDIte, ↓reduceIte]
      rcases C.init j with a | idx
      · simp [xUnpacked]
      · simp [xUnpacked, idx.isLt]
    obtain ⟨xFinal, hxFinalEval, hxFinalSpec⟩ := hEvalSteps u xInit hxInit
    have hOutMask : outMaskLayer.eval (state32 (Matrix.of fun k c ↦ xFinal (fOut k) c) 0 0) =
        state32 (Matrix.of fun k c ↦ if hk : k.1 < N * D ∧ c.1 = 0 then
          C.eval (flattenMat u) ⟨k.1, hk.1⟩ else 0) 0 0 := by
      rw [show outMaskLayer.eval _ = _ from eval_block0_mask _ _]; congr 2; ext k c
      by_cases hkc : k.1 < N * D ∧ c.1 = 0
      · have hc0 : c = ⟨0, hD⟩ := Fin.ext hkc.2
        subst hc0
        simp only [Matrix.hadamard_apply, Matrix.of_apply, outKeepMask, fOut, hkc.1,
          and_self, ↓reduceDIte, ↓reduceIte, mul_one, hxFinalSpec, LayeredCircuit.eval_apply]
      · simp [Matrix.hadamard_apply, outKeepMask, hkc]
    simp only [lsAll, evalCyclicLayerList_append, evalCyclicLayerList_cons,
      evalCyclicLayerList_nil]
    rw [hZero, hEvalUnpack, hEvalInitRoute, eval_block0_mask, eval_block0_addConst, hxFinalEval,
      hEvalOutRoute, hOutMask, hEvalPack]
    have hi2r_fn : ∀ i : Fin N, i.1 < 2 ^ r := fun i ↦ by dsimp only [P] at hN_le_P; omega
    ext i j; simp only [sliceMat_apply, state32_apply, zeroPadMat_apply, Nat.zero_add,
      hi2r_fn i, i.isLt, j.isLt, ↓reduceDIte]

private theorem acyclicConv_rowDelta_of_le {M D k : ℕ} (_hk : k < M)
    (Y : Matrix (Fin M) (Fin D) ℝ) {r : Fin M} (hr : k ≤ r.1) (j : Fin D) :
    acyclicConv (rowDelta k) Y r j = Y ⟨r.1 - k, by omega⟩ j := by
  rw [acyclicConv_apply, acyclicVecConv_apply,
    Finset.sum_eq_single ⟨k, by omega⟩ (fun m _ hm ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · simp [rowDelta_apply]
  · simp [rowDelta_apply, show m.1 ≠ k from fun h ↦ hm (Fin.ext h)]

private theorem acyclicConv_rowDelta_of_lt {M D k : ℕ}
    (Y : Matrix (Fin M) (Fin D) ℝ) {r : Fin M} (_hr : r.1 < k) (j : Fin D) :
    acyclicConv (rowDelta k) Y r j = 0 := by
  rw [acyclicConv_apply, acyclicVecConv_apply]
  exact Finset.sum_eq_zero fun m _ ↦ by
    simp [rowDelta_apply, show m.1 ≠ k by have := m.isLt; omega]

private def blockPutN {M N D : ℕ} (b : ℕ) (X : Matrix (Fin N) (Fin D) ℝ) :
    Matrix (Fin M) (Fin D) ℝ :=
  Matrix.of fun r j ↦
    if hr : b * N ≤ r.1 ∧ r.1 < (b + 1) * N then
      X ⟨r.1 - b * N, Nat.sub_lt_left_of_lt_add hr.1 (lt_of_lt_of_eq hr.2 (Nat.add_one_mul b N))⟩ j
    else 0

private theorem blockPutN_apply {M N D : ℕ} (b : ℕ) (X : Matrix (Fin N) (Fin D) ℝ)
    (r : Fin M) (j : Fin D) :
    blockPutN b X r j = if hr : b * N ≤ r.1 ∧ r.1 < (b + 1) * N then
      X ⟨r.1 - b * N, Nat.sub_lt_left_of_lt_add hr.1 (lt_of_lt_of_eq hr.2 (Nat.add_one_mul b N))⟩ j
    else 0 := by rfl

private theorem blockPutN_hit {M N D b : ℕ} {X : Matrix (Fin N) (Fin D) ℝ} {r : Fin M}
    (hr : b * N ≤ r.1 ∧ r.1 < (b + 1) * N) {i : Fin N} (hi : r.1 - b * N = i.1) (j : Fin D) :
    blockPutN b X r j = X i j := by
  rw [blockPutN_apply, dite_eq_left hr]
  exact congrArg (fun idx ↦ X idx j) (Fin.ext hi)

private theorem blockPutN_miss {M N D b : ℕ} {X : Matrix (Fin N) (Fin D) ℝ} {r : Fin M}
    (hr : ¬ (b * N ≤ r.1 ∧ r.1 < (b + 1) * N)) (j : Fin D) :
    blockPutN b X r j = 0 := by rw [blockPutN_apply, dite_eq_right hr]

private def onesBlockN (M D N b : ℕ) : Matrix (Fin M) (Fin D) ℝ :=
  blockPutN b (Matrix.of fun (_ : Fin N) _ ↦ (1 : ℝ))

private theorem onesBlockN_apply {M D N b : ℕ} (r : Fin M) (j : Fin D) :
    onesBlockN M D N b r j = if b * N ≤ r.1 ∧ r.1 < (b + 1) * N then 1 else 0 := by
  simp [onesBlockN, blockPutN_apply]

private theorem evalLayerSeq_mul3_succ {N D : ℕ} (ls : ℕ → BaseConvLayer N D) (m : ℕ)
    (u : Matrix (Fin N) (Fin D) ℝ) :
    evalLayerSeq (fun k : Fin (3 * (m + 1)) ↦ ls k.1) u =
      (ls (3 * m + 2)).eval ((ls (3 * m + 1)).eval ((ls (3 * m)).eval
        (evalLayerSeq (fun k : Fin (3 * m) ↦ ls k.1) u))) := by
  change evalLayerSeq (fun k : Fin (3 * m + 3) ↦ ls k.1) u = _
  rw [evalLayerSeq_succ_last, evalLayerSeq_succ_last, evalLayerSeq_succ_last]; rfl

private theorem evalCyclicLayerSeq_succ_cast {N D n : ℕ}
    (ls : Fin (n + 1) → CyclicBaseConvLayer N D) (u : Matrix (Fin N) (Fin D) ℝ) :
    evalCyclicLayerSeq ls u =
      (ls ⟨n, by omega⟩).eval (evalCyclicLayerSeq (fun i : Fin n ↦ ls ⟨i.1, by omega⟩) u) := by
  rw [evalCyclicLayerSeq_succ_last]; rfl

private def unrollL0 (N'' N' D' t : ℕ) : BaseConvLayer N'' D' :=
  ⟨0, onesBlockN N'' D' N' (2 * t) + onesBlockN N'' D' N' (2 * t + 1), rowDelta 0 + rowDelta N', 0⟩

private def unrollL1 {N' D' : ℕ} (N'' t : ℕ) (L : CyclicBaseConvLayer N' D') :
    BaseConvLayer N'' D' :=
  ⟨L.W, blockPutN (2 * t + 1) L.B₁, blockPutN 0 L.H, blockPutN (2 * t + 1) L.B₂⟩

private def unrollL2 (N'' N' D' t : ℕ) : BaseConvLayer N'' D' :=
  ⟨0, onesBlockN N'' D' N' (2 * t + 2), rowDelta N', 0⟩

/-- Unrolls any `ℓ`-layer cyclic `BaseConv` network into a strictly causal `3 * ℓ`-layer
`BaseConvNetwork` of inner length `(2 * ℓ + 1) * N'` while preserving `(BB^*)^1_2` weights. -/
theorem cyclicBaseConv_to_baseConv {N ℓ D N' D' : ℕ}
    (M : CyclicBaseConvNetwork N ℓ D N' D') :
    ∃ M' : BaseConvNetwork N (3 * ℓ) D ((2 * ℓ + 1) * N') D',
      M'.rowOff = 2 * ℓ * N' + M.rowOff ∧ M'.colOff = M.colOff ∧
      ((∀ t, InKaleidoscope 1 2 (M.layers t).W) → ∀ t, InKaleidoscope 1 2 (M'.layers t).W) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ, M'.eval u = M.eval u := by
  let N'' := (2 * ℓ + 1) * N'
  let mkLayer : ℕ → BaseConvLayer N'' D' := fun k ↦
    if h : k / 3 < ℓ then
      if k % 3 = 0 then unrollL0 N'' N' D' (k / 3)
      else if k % 3 = 1 then unrollL1 N'' (k / 3) (M.layers ⟨k / 3, h⟩)
      else unrollL2 N'' N' D' (k / 3)
    else unrollL0 N'' N' D' 0
  have hRow' : 2 * ℓ * N' + M.rowOff + N ≤ N'' := by
    dsimp [N'']; rw [Nat.add_one_mul (2 * ℓ) N', add_assoc]; exact Nat.add_le_add_left M.hRow _
  refine ⟨⟨le_trans M.hN (Nat.le_mul_of_pos_left N' (Nat.succ_pos _)), M.hD,
    2 * ℓ * N' + M.rowOff, M.colOff, hRow', M.hCol, fun k ↦ mkLayer k.1⟩, rfl, rfl,
    fun hK k ↦ ?_, fun u ↦ ?_⟩
  · have hk : k.1 / 3 < ℓ := Nat.div_lt_of_lt_mul (by linarith [k.isLt])
    dsimp [mkLayer]; rw [dite_eq_left hk]; split_ifs
    · exact zero_inKaleidoscope D'
    · exact hK _
    · exact zero_inKaleidoscope D'
  · by_cases hN'0 : N' = 0
    · have hN0 : N = 0 := Nat.eq_zero_of_le_zero (hN'0 ▸ M.hN); subst hN0; ext i; exact Fin.elim0 i
    have hN' : 1 ≤ N' := Nat.pos_of_ne_zero hN'0
    have hStep : ∀ (t : ℕ) (ht : t < ℓ) (y : Matrix (Fin N') (Fin D') ℝ),
        (unrollL2 N'' N' D' t).eval ((unrollL1 N'' t (M.layers ⟨t, ht⟩)).eval
          ((unrollL0 N'' N' D' t).eval (blockPutN (M := N'') (2 * t) y))) =
          blockPutN (M := N'') (2 * t + 2) ((M.layers ⟨t, ht⟩).eval y) := by
      intro t ht y; set L := M.layers ⟨t, ht⟩
      have hN'_lt : N' < N'' := by dsimp [N'']; nlinarith [hN', ht]
      have hmul1 : (2 * t + 1) * N' = 2 * t * N' + N' := Nat.add_one_mul _ _
      have hmul2 : (2 * t + 2) * N' = (2 * t + 1) * N' + N' := Nat.add_one_mul _ _
      have hmul3 : (2 * t + 3) * N' = (2 * t + 2) * N' + N' := Nat.add_one_mul _ _
      let S : Matrix (Fin N'') (Fin D') ℝ := blockPutN (2 * t) y + blockPutN (2 * t + 1) y
      have hL0 : (unrollL0 N'' N' D' t).eval (blockPutN (M := N'') (2 * t) y) = S := by
        ext r j
        simp only [unrollL0, S, BaseConvLayer.eval_apply, Matrix.mul_zero, Matrix.zero_apply,
          zero_add, add_zero, Matrix.add_apply, onesBlockN_apply, acyclicConv_add_left,
          acyclicConv_rowDelta_of_le (by omega : 0 < N'') _ (Nat.zero_le r.1),
          Nat.sub_zero, Fin.eta]
        by_cases hrA : 2 * t * N' ≤ r.1 ∧ r.1 < (2 * t + 1) * N'
        · have hrB : ¬ ((2 * t + 1) * N' ≤ r.1 ∧ r.1 < (2 * t + 2) * N') := by omega
          rw [blockPutN_hit hrA (i := ⟨r.1 - 2 * t * N', by omega⟩) rfl, blockPutN_miss hrB,
            add_zero]
          by_cases hle : N' ≤ r.1
          · rw [acyclicConv_rowDelta_of_le hN'_lt _ hle,
              blockPutN_miss (b := 2 * t) (r := ⟨r.1 - N', by omega⟩) (by dsimp; omega)]
            simp [hrA, hrB]
          · rw [acyclicConv_rowDelta_of_lt _ (Nat.lt_of_not_ge hle)]; simp [hrA, hrB]
        · by_cases hrB : (2 * t + 1) * N' ≤ r.1 ∧ r.1 < (2 * t + 2) * N'
          · have hle : N' ≤ r.1 := by omega
            have hrSub : 2 * t * N' ≤ r.1 - N' ∧ r.1 - N' < (2 * t + 1) * N' := by omega
            rw [blockPutN_miss hrA,
              blockPutN_hit hrB (i := ⟨r.1 - (2 * t + 1) * N', by omega⟩) rfl, zero_add,
              acyclicConv_rowDelta_of_le hN'_lt _ hle,
              blockPutN_hit hrSub (r := ⟨r.1 - N', by omega⟩)
                (i := ⟨r.1 - (2 * t + 1) * N', by omega⟩)
                (by change r.1 - N' - 2 * t * N' = r.1 - (2 * t + 1) * N'; rw [hmul1]; omega)]
            simp [hrA, hrB]
          · simp [hrA, hrB, blockPutN_miss hrA, blockPutN_miss hrB]
      rw [hL0]; ext r j
      simp only [unrollL2, BaseConvLayer.eval_apply, Matrix.mul_zero, Matrix.zero_apply, zero_add,
        add_zero, onesBlockN_apply]
      by_cases hrC : (2 * t + 2) * N' ≤ r.1 ∧ r.1 < (2 * t + 3) * N'
      · have hle : N' ≤ r.1 := by omega
        rw [acyclicConv_rowDelta_of_le hN'_lt _ hle,
          ite_eq_left (show (2 * t + 2) * N' ≤ r.1 ∧ r.1 < (2 * t + 2 + 1) * N' from hrC),
          one_mul]
        set r' : Fin N'' := ⟨r.1 - N', by omega⟩
        set i : Fin N' := ⟨r.1 - (2 * t + 2) * N', by omega⟩
        have hr'B : (2 * t + 1) * N' ≤ r'.1 ∧ r'.1 < (2 * t + 2) * N' := by dsimp [r']; omega
        have hr'A : ¬ (2 * t * N' ≤ r'.1 ∧ r'.1 < (2 * t + 1) * N') := by omega
        have hr'_sub : r'.1 - (2 * t + 1) * N' = i.1 := by dsimp [r', i]; omega
        have hmul : (S * L.W) r' j = (y * L.W) i j := by
          simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [S, Matrix.add_apply, blockPutN_miss hr'A, zero_add,
            blockPutN_hit hr'B hr'_sub]
        have hconv : acyclicConv (blockPutN (M := N'') 0 L.H) S r' j = cyclicConv L.H y i j := by
          simp only [acyclicConv_apply, acyclicVecConv_apply, cyclicConv_apply, cyclicVecConv_apply]
          have hsub_le : N' ≤ r'.1 + 1 := by omega
          let f : ℕ → ℝ := fun k ↦ if hk : k < N' then
            L.H ⟨k, hk⟩ j * S ⟨r'.1 - k, by omega⟩ j else 0
          have hsum1 : (∑ k : Fin (r'.1 + 1), blockPutN (M := N'') 0 L.H ⟨k.1, by omega⟩ j *
              S ⟨r'.1 - k.1, by omega⟩ j) = ∑ k ∈ Finset.range (r'.1 + 1), f k := by
            rw [← Fin.sum_univ_eq_sum_range f (r'.1 + 1)]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [f, blockPutN_apply, zero_mul, Nat.sub_zero, zero_add, one_mul, Nat.zero_le,
              true_and]
            split_ifs
            · rfl
            · exact zero_mul _
          have hsum2 : ∑ k ∈ Finset.range (r'.1 + 1), f k = ∑ k ∈ Finset.range N', f k := by
            rw [← Finset.sum_subset (Finset.range_mono hsub_le)]
            intro k _ hk2; simp only [Finset.mem_range, not_lt] at hk2
            simp [f, show ¬ k < N' by omega]
          rw [hsum1, hsum2, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [f, k.isLt, ↓reduceDIte]; congr 1
          simp only [S, Matrix.add_apply]
          by_cases hk_le : k.1 ≤ i.1
          · have hkB : (2 * t + 1) * N' ≤ r'.1 - k.1 ∧ r'.1 - k.1 < (2 * t + 2) * N' := by
              have := i.isLt; omega
            have hkA : ¬ (2 * t * N' ≤ r'.1 - k.1 ∧ r'.1 - k.1 < (2 * t + 1) * N') := by omega
            have hmod : (i.1 + N' - k.1) % N' = r'.1 - k.1 - (2 * t + 1) * N' := by
              rw [show i.1 + N' - k.1 = (i.1 - k.1) + N' by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]; omega
            rw [blockPutN_miss hkA, zero_add,
              blockPutN_hit (r := ⟨r'.1 - k.1, by omega⟩) hkB
                (i := ⟨(i.1 + N' - k.1) % N', Nat.mod_lt _ hN'⟩) (by dsimp; exact hmod.symm)]
          · have hkA : 2 * t * N' ≤ r'.1 - k.1 ∧ r'.1 - k.1 < (2 * t + 1) * N' := by
              have := k.isLt; omega
            have hkB : ¬ ((2 * t + 1) * N' ≤ r'.1 - k.1 ∧ r'.1 - k.1 < (2 * t + 2) * N') := by
              omega
            have hmod : (i.1 + N' - k.1) % N' = r'.1 - k.1 - 2 * t * N' := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [blockPutN_miss (b := 2 * t + 1) hkB, add_zero,
              blockPutN_hit (r := ⟨r'.1 - k.1, by omega⟩) hkA
                (i := ⟨(i.1 + N' - k.1) % N', Nat.mod_lt _ hN'⟩) (by dsimp; exact hmod.symm)]
        rw [BaseConvLayer.eval_apply]; dsimp only [unrollL1]
        rw [blockPutN_hit hr'B hr'_sub, blockPutN_hit hr'B hr'_sub, hmul, hconv,
          blockPutN_hit hrC (i := i) rfl, L.eval_apply]
      · rw [ite_eq_right hrC, zero_mul, blockPutN_miss hrC]
    have hInv : ∀ (m : ℕ) (hm : m ≤ ℓ),
        evalLayerSeq (fun k : Fin (3 * m) ↦ mkLayer k.1) (zeroPadMat u) =
          blockPutN (M := N'') (2 * m)
            (evalCyclicLayerSeq (fun t : Fin m ↦ M.layers ⟨t.1, by omega⟩) (zeroPadMat u)) := by
      intro m; induction m with
      | zero =>
          intro _; rw [evalLayerSeq_zero, evalCyclicLayerSeq_zero, Nat.mul_zero]
          ext r j; simp only [zeroPadMat_apply, blockPutN_apply, zero_mul, Nat.zero_le,
            true_and, Nat.sub_zero]
          by_cases hrN' : r.1 < N'
          · simp [hrN']
          · simp [hrN', show ¬ r.1 < N from fun h ↦ hrN' (lt_of_lt_of_le h M.hN)]
      | succ m ih =>
          intro hm
          rw [evalLayerSeq_mul3_succ, evalCyclicLayerSeq_succ_cast, ih (Nat.le_of_succ_le hm)]
          have h0 : mkLayer (3 * m) = unrollL0 N'' N' D' m := by
            dsimp [mkLayer]
            rw [dite_eq_left (by omega : (3 * m) / 3 < ℓ),
              ite_eq_left (by omega : (3 * m) % 3 = 0), show (3 * m) / 3 = m by omega]
          have h1 : mkLayer (3 * m + 1) = unrollL1 N'' m (M.layers ⟨m, hm⟩) := by
            dsimp [mkLayer]
            have hk_eq : (3 * m + 1) / 3 = m := by omega
            rw [dite_eq_left (by omega : (3 * m + 1) / 3 < ℓ),
              ite_eq_right (by omega : (3 * m + 1) % 3 ≠ 0),
              ite_eq_left (by omega : (3 * m + 1) % 3 = 1)]
            simp only [hk_eq]
          have h2 : mkLayer (3 * m + 2) = unrollL2 N'' N' D' m := by
            dsimp [mkLayer]
            rw [dite_eq_left (by omega : (3 * m + 2) / 3 < ℓ),
              ite_eq_right (by omega : (3 * m + 2) % 3 ≠ 0),
              ite_eq_right (by omega : (3 * m + 2) % 3 ≠ 1),
              show (3 * m + 2) / 3 = m by omega]
          rw [h0, h1, h2]; exact hStep m hm _
    have hFinal := hInv ℓ le_rfl
    have hmul_end : (2 * ℓ + 1) * N' = 2 * ℓ * N' + N' := Nat.add_one_mul _ _
    ext i j
    simp only [BaseConvNetwork.eval_apply, CyclicBaseConvNetwork.eval_apply, sliceMat_apply]
    rw [hFinal]
    have hbd : 2 * ℓ * N' ≤ 2 * ℓ * N' + M.rowOff + i.1 ∧
        2 * ℓ * N' + M.rowOff + i.1 < (2 * ℓ + 1) * N' := by
      have hi := i.isLt; have hr := M.hRow; omega
    rw [blockPutN_apply, dite_eq_left (by dsimp; exact hbd)]
    congr 1; exact Fin.ext (by dsimp; omega)

/-- Simulates any layered `(N * D, s, Δ, w)`-arithmetic circuit (`1 ≤ D`) by a strictly causal
`BaseConv` network with `(BB^*)^1_2` weights (`thm:AC-BC-equiv-zoology`). -/
theorem circuit_to_baseConv {N D s Δ w : ℕ} (hD : 1 ≤ D)
    (C : LayeredCircuit (N * D) (N * D)) (hC : IsCircuitOfType (N * D) s Δ w C) :
    ∃ (Δ' N' : ℕ) (M : BaseConvNetwork N Δ' D N' D),
      Δ' ≤ 150 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) ∧
      N' ≤ 64 * (100 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) + 1) * (w + N * D) ∧
      (∀ t, InKaleidoscope 1 2 (M.layers t).W) ∧
      ∀ u : Matrix (Fin N) (Fin D) ℝ, M.eval u = unflattenVec (C.eval (flattenMat u)) := by
  obtain ⟨ℓ, N₁, Mcyc, hℓ, hN₁, hK, hEval⟩ := circuit_to_cyclicBaseConv hD C hC
  obtain ⟨M, _, _, hK', hEval'⟩ := cyclicBaseConv_to_baseConv Mcyc
  have hℓ3 : 3 * ℓ ≤ 150 * (Δ + 1) * (Nat.log 2 (max 2 (w + N * D)) + 1) :=
    (Nat.mul_le_mul_left 3 hℓ).trans_eq (by ring)
  refine ⟨3 * ℓ, (2 * ℓ + 1) * N₁, M, hℓ3, ?_, hK' hK, fun u ↦ (hEval' u).trans (hEval u)⟩
  nlinarith [hℓ, hN₁]

end Papers.arxiv_2503_12295
