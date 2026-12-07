module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Writer
public import CslibFrontier.Computability.Machines.ReadMachine.Tidy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Doubled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Data.List.GetD

/-!
# Indexed Log-Space Read-Machine Writers

This module provides `IndexedWriterSpec`, a mild generalization of
`Cslib.Complexity.CircuitValue.WriterSpec` in which phase 2 (`copyBit n i b`) may inspect both the
input length `n` and the current bit index `i` in addition to the read bit `b`. It is shared by the
log-space `P`-hardness reductions in `HornSAT.lean` and `FixpointTree.lean`.

## Main definitions

* `IndexedWriterSpec`: specification of a 3-phase read-machine writer on framed inputs `frame w`.

## Main results

* `IndexedWriterSpec.run_machine`: exact output characterization of the writer machine.
* `IndexedWriterSpec.computableInLogSpace`: log-space certificate when chunk count, chunks,
  trailer, and indexed input-copy chunks fit within the state space budget.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Complexity Turing MultiTapeTM ComputableInSpace

/-- A log-space writer on framed inputs `frame w`, extending `CircuitValue.WriterSpec` so that
phase 2 (`copyBit n i b`) may depend on both the input length `n` and bit position `i`. -/
structure IndexedWriterSpec where
  /-- Word emitted for each bit of the input while counting in phase 0. -/
  countUnit : List Bool
  /-- Word emitted at the end of phase 0. -/
  countEnd : List Bool
  /-- Number of chunks in phase 1, as a function of `n = w.length`. -/
  numChunks : ℕ → ℕ
  /-- Chunk `j` emitted in phase 1, for input length `n`. -/
  chunk : ℕ → ℕ → List Bool
  /-- Word emitted after all chunks of phase 1. -/
  trailer : ℕ → List Bool
  /-- Word emitted in phase 2 for input bit `i` having Boolean value `b`. -/
  copyBit : ℕ → ℕ → Bool → List Bool

namespace IndexedWriterSpec

/-- State budget matching `CircuitValue.wBudget`. -/
@[expose]
def budget (s : ℕ × ℕ × ℕ) : ℕ :=
  (encNat3 s).length + 1

/-- Explicit formula for `IndexedWriterSpec.budget`. -/
theorem budget_eq (s : ℕ × ℕ × ℕ) : budget s = (encNat3 s).length + 1 := rfl

/-- Step input encoding `(state, readBit)`. -/
public abbrev encStepIn : (ℕ × ℕ × ℕ) × Bool ↪ List Bool :=
  encPair encNat3 encBool

variable (S : IndexedWriterSpec)

/-- Transition step of the indexed writer. -/
@[expose]
def step (s : ℕ × ℕ × ℕ) (b : Bool) : (ℕ × ℕ × ℕ) × List Bool :=
  if s.1 = 0 then
    if b then ((0, 0, s.2.2 + 1), S.countUnit) else ((1, s.2.2, 0), S.countEnd)
  else if s.1 = 1 then
    if s.2.2 < S.numChunks s.2.1 then ((1, s.2.1, s.2.2 + 1), S.chunk s.2.1 s.2.2)
    else ((2, s.2.1, 0), S.trailer s.2.1)
  else if s.1 = 2 then
    if s.2.2 < s.2.1 then ((2, s.2.1, s.2.2 + 1), S.copyBit s.2.1 s.2.2 b)
    else ((3, s.2.1, 0), [])
  else (s, [])

/-- The `ReadMachine` realizing an `IndexedWriterSpec`. -/
@[expose]
def machine : ReadMachine (ℕ × ℕ × ℕ) where
  init := (0, 0, 0)
  halt s := decide (s.1 = 3)
  addr := CircuitValue.writerAddr
  step := S.step

/-- The word written by `S` on input `w`. -/
@[expose]
def output (w : List Bool) : List Bool :=
  (List.replicate w.length S.countUnit).flatten ++ S.countEnd ++
    ((List.range (S.numChunks w.length)).map (S.chunk w.length)).flatten ++
    S.trailer w.length ++
    ((List.range w.length).map fun i ↦ S.copyBit w.length i (w.getD i false)).flatten

/-- Explicit formula for `IndexedWriterSpec.output`. -/
theorem output_eq (w : List Bool) :
    S.output w =
      (List.replicate w.length S.countUnit).flatten ++ S.countEnd ++
        ((List.range (S.numChunks w.length)).map (S.chunk w.length)).flatten ++
        S.trailer w.length ++
        ((List.range w.length).map fun i ↦ S.copyBit w.length i (w.getD i false)).flatten := rfl

/-- Number of read-machine rounds on an input of length `n`. -/
@[expose]
def rounds (n : ℕ) : ℕ :=
  (n + 1) + (S.numChunks n + 1) + (n + 1)

private def Inv (n N : ℕ) (s : ℕ × ℕ × ℕ) : Prop :=
  (s.1 = 0 ∧ s.2.1 = 0 ∧ s.2.2 ≤ n) ∨ (s.1 = 1 ∧ s.2.1 = n ∧ s.2.2 ≤ N) ∨
    (s.1 = 2 ∧ s.2.1 = n ∧ s.2.2 ≤ n) ∨ (s.1 = 3 ∧ s.2.1 = n ∧ s.2.2 = 0)

private theorem le_of_inv {n N : ℕ} {s : ℕ × ℕ × ℕ} (h : Inv n N s) :
    s.1 ≤ 3 ∧ s.2.1 ≤ n ∧ s.2.2 ≤ n + N := by
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;> omega

private theorem readBit_count (w : List Bool) (i : ℕ) :
    S.machine.readBit (frame w) (0, 0, i) = decide (i < w.length) := by
  simp only [ReadMachine.readBit, machine, CircuitValue.writerAddr, ↓reduceIte]
  exact getD_frame_two_mul w i

private theorem readBit_copy (w : List Bool) (n i : ℕ) :
    S.machine.readBit (frame w) (2, n, i) = w.getD i false := by
  simp only [ReadMachine.readBit, machine, CircuitValue.writerAddr, OfNat.ofNat_ne_zero, ↓reduceIte]
  exact getD_frame_two_mul_add_one w i

/-- The indexed writer halts with `S.output w` after `S.rounds w.length` steps. -/
theorem run_machine (w : List Bool) :
    S.machine.run (frame w) (S.rounds w.length) = ⟨(3, w.length, 0), S.output w⟩ := by
  have hstep (s : ℕ × ℕ × ℕ) (out : List Bool) (h : S.machine.halt s = false) :
      S.machine.next (frame w) ⟨s, out⟩ =
        ⟨(S.step s (S.machine.readBit (frame w) s)).1,
          out ++ (S.step s (S.machine.readBit (frame w) s)).2⟩ :=
    ReadMachine.next_of_not_halt _ _ h
  have h₀ := S.machine.runFrom_loop (frame w) (fun i ↦ (0, 0, i)) (fun _ ↦ S.countUnit)
    (M := w.length) (fun i hi ↦ ⟨rfl, by
      rw [readBit_count, decide_eq_true hi]
      simp only [machine, step, ↓reduceIte]⟩) [] le_rfl
  have h₀' (out : List Bool) : S.machine.next (frame w) ⟨(0, 0, w.length), out⟩ =
      ⟨(1, w.length, 0), out ++ S.countEnd⟩ := by
    rw [hstep _ _ rfl, readBit_count]
    simp [step]
  have h₁ (out : List Bool) := S.machine.runFrom_loop (frame w) (fun j ↦ (1, w.length, j))
    (S.chunk w.length) (M := S.numChunks w.length) (fun j hj ↦ ⟨rfl, by
      change S.step (1, w.length, j) (S.machine.readBit (frame w) (1, w.length, j)) = _
      simp only [step, ↓reduceIte, hj, one_ne_zero]⟩) out le_rfl
  have h₁' (out : List Bool) : S.machine.next (frame w)
      ⟨(1, w.length, S.numChunks w.length), out⟩ =
      ⟨(2, w.length, 0), out ++ S.trailer w.length⟩ := by
    rw [hstep _ _ rfl]
    simp [step]
  have h₂ (out : List Bool) := S.machine.runFrom_loop (frame w) (fun i ↦ (2, w.length, i))
    (fun i ↦ S.copyBit w.length i (w.getD i false)) (M := w.length) (fun i hi ↦ ⟨rfl, by
      rw [readBit_copy]
      change S.step (2, w.length, i) (w.getD i false) = _
      simp only [step, OfNat.ofNat_ne_zero, ↓reduceIte, hi, OfNat.ofNat_ne_one]⟩) out le_rfl
  have h₂' (out : List Bool) : S.machine.next (frame w) ⟨(2, w.length, w.length), out⟩ =
      ⟨(3, w.length, 0), out⟩ := by
    rw [hstep _ _ rfl]
    simp [step]
  set out₁ := [] ++ ((List.range w.length).map fun _ ↦ S.countUnit).flatten ++ S.countEnd
  set out₂ := out₁ ++ ((List.range (S.numChunks w.length)).map (S.chunk w.length)).flatten ++
    S.trailer w.length
  have hA : S.machine.runFrom (frame w) ⟨(0, 0, 0), []⟩ (w.length + 1) =
      ⟨(1, w.length, 0), out₁⟩ := by
    rw [ReadMachine.runFrom_add, h₀, ReadMachine.runFrom_one, h₀']
  have hB : S.machine.runFrom (frame w) ⟨(1, w.length, 0), out₁⟩
      (S.numChunks w.length + 1) = ⟨(2, w.length, 0), out₂⟩ := by
    rw [ReadMachine.runFrom_add, h₁, ReadMachine.runFrom_one, h₁']
  have hC : S.machine.runFrom (frame w) ⟨(2, w.length, 0), out₂⟩ (w.length + 1) =
      ⟨(3, w.length, 0),
        out₂ ++
          ((List.range w.length).map fun i ↦ S.copyBit w.length i (w.getD i false)).flatten⟩ := by
    rw [ReadMachine.runFrom_add, h₂, ReadMachine.runFrom_one, h₂']
  rw [ReadMachine.run, rounds, show S.machine.init = (0, 0, 0) from rfl,
    S.machine.runFrom_add (frame w) _ (w.length + 1 + (S.numChunks w.length + 1)) (w.length + 1),
    S.machine.runFrom_add (frame w) _ (w.length + 1) (S.numChunks w.length + 1), hA, hB, hC]
  simp [out₂, out₁, output, List.map_const']

private theorem inv_run (w : List Bool) (j : ℕ) :
    Inv w.length (S.numChunks w.length) (S.machine.run (frame w) j).state := by
  induction j with
  | zero => exact Or.inl ⟨rfl, rfl, Nat.zero_le _⟩
  | succ j ih =>
    rw [ReadMachine.run, ReadMachine.runFrom, Function.iterate_succ_apply', ← ReadMachine.runFrom,
      ← ReadMachine.run]
    generalize S.machine.run (frame w) j = cfg at ih ⊢
    obtain ⟨⟨ph, nn, i⟩, out⟩ := cfg
    simp only [Inv] at ih
    rcases ih with ⟨rfl, rfl, hi⟩ | ⟨rfl, rfl, hi⟩ | ⟨rfl, rfl, hi⟩ | ⟨rfl, rfl, rfl⟩
    · rw [ReadMachine.next_of_not_halt _ _ rfl, readBit_count]
      change Inv _ _ (S.step (0, 0, i) (decide (i < w.length))).1
      rcases Nat.lt_or_ge i w.length with h | h
      · simp only [decide_eq_true h, step, ↓reduceIte]
        exact Or.inl ⟨rfl, rfl, h⟩
      · simp only [decide_eq_false (Nat.not_lt.2 h), step, ↓reduceIte, Bool.false_eq_true]
        exact Or.inr (Or.inl ⟨rfl, by simp only; omega, Nat.zero_le _⟩)
    · rw [ReadMachine.next_of_not_halt _ _ rfl]
      change Inv _ _ (S.step (1, w.length, i) (S.machine.readBit (frame w) (1, w.length, i))).1
      rcases Nat.lt_or_ge i (S.numChunks w.length) with h | h
      · simp only [step, one_ne_zero, ↓reduceIte, h]
        exact Or.inr (Or.inl ⟨rfl, rfl, h⟩)
      · simp only [step, one_ne_zero, ↓reduceIte, Nat.not_lt.2 h]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Nat.zero_le _⟩))
    · rw [ReadMachine.next_of_not_halt _ _ rfl]
      change Inv _ _ (S.step (2, w.length, i) (S.machine.readBit (frame w) (2, w.length, i))).1
      rcases Nat.lt_or_ge i w.length with h | h
      · simp only [step, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, h]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩))
      · simp only [step, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.not_lt.2 h]
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    · rw [show S.machine.next (frame w) ⟨(3, w.length, 0), out⟩ =
        ⟨(3, w.length, 0), out⟩ by simp [ReadMachine.next, machine]]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

private theorem halt_inSpace :
    ComputableInSpace S.machine.halt encNat3 encBool budget := by
  have hin : (fun s ↦ (encNat3 s).length) ≼ budget := .of_le fun _ ↦ by
    simp only [budget]; omega
  have hph := (ComputableInSpace.fst encNat (encPair encNat encNat)).weaken hin
  exact budget_natEq hph (budget_const (encB := encNat) 3)

private theorem addr_inSpace :
    ComputableInSpace CircuitValue.writerAddr encNat3 (encOption encNat) budget := by
  have hin : (fun s ↦ (encNat3 s).length) ≼ budget := .of_le fun _ ↦ by
    simp only [budget]; omega
  space [CircuitValue.writerAddr]

private theorem stateS_le (w : List Bool) {q : (ℕ × ℕ × ℕ) × ℕ}
    (hq : Inv w.length (S.numChunks w.length) q.1) (hpos : q.2 ≤ (frame w).length + 1) :
    ReadMachine.stateS encNat3 budget q ≤
      30 * ((encNat (S.numChunks w.length + 3 * w.length + 5)).length + 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := le_of_inv hq
  rw [length_frame] at hpos
  have hm (a : ℕ) (ha : a ≤ S.numChunks w.length + 3 * w.length + 5) :
      (encNat a).length ≤ (encNat (S.numChunks w.length + 3 * w.length + 5)).length :=
    length_encNat_mono ha
  have e₁ := hm q.1.1 (by omega)
  have e₂ := hm q.1.2.1 (by omega)
  have e₃ := hm q.1.2.2 (by omega)
  have e₄ := hm q.2 (by omega)
  enc_len [ReadMachine.stateS, budget]

/-- An indexed writer runs in logarithmic space when it has polynomially many chunks and its
chunk count, chunks, trailer, and indexed input-copy chunks stay within `budget`. -/
theorem computableInLogSpace {S : IndexedWriterSpec} {β : Type} {encOut : β ↪ List Bool}
    {g : List Bool → β}
    (hg : ∀ w, encOut (g w) = S.output w)
    (hN : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool ↦ S.numChunks p.1.2.1) encStepIn
      encNat fun p ↦ budget p.1)
    (hC : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool ↦ S.chunk p.1.2.1 p.1.2.2)
      encStepIn encBits fun p ↦ budget p.1)
    (hT : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool ↦ S.trailer p.1.2.1)
      encStepIn encBits fun p ↦ budget p.1)
    (hCopy : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool ↦ S.copyBit p.1.2.1 p.1.2.2 p.2)
      encStepIn encBits fun p ↦ budget p.1)
    (hpoly : PolynomiallyBounded S.numChunks) :
    ComputableInLogSpace g (encFramed encBits) encOut := by
  have hstep_sp : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool ↦ S.step p.1 p.2) encStepIn
      (encPair encNat3 encBits) fun p ↦ budget p.1 := by
    have hin : (fun p ↦ (encStepIn p).length) ≼ fun p ↦ budget p.1 :=
      .of_le_linear 2 0 fun p ↦ by
        simp only [length_encPair, encBool_apply, budget]
        enc_len [encNat_apply, zero_add, add_zero, Order.add_one_le_iff]
    space [step]
  obtain ⟨T, hT'⟩ := ReadMachine.exists_toStepMachine_resourceCertificate S.halt_inSpace
    addr_inSpace hstep_sp
  have hc (w : List Bool) : S.machine.toStepMachine.Computes (encFramed encBits w)
      (encOut (g w)) := by
    have hrun := S.run_machine w
    have := ReadMachine.computes_toStepMachine (m := S.machine) (x := frame w)
      (n := S.rounds w.length) (by rw [hrun]; rfl)
    rwa [hrun, ← hg] at this
  choose rounds hr ho using hc
  have hpoly' : PolynomiallyBounded fun n ↦ S.numChunks n + 3 * n + 5 := by fun_prop
  obtain ⟨A, D, hAD⟩ := polynomiallyBounded_iff_le.1 hpoly'
  let tS := ReadMachine.stateT encNat3 T budget
  let tMax (w : List Bool) : ℕ := ∑ i ∈ Finset.range (rounds w + 1),
    tS (S.machine.toStepMachine.run (encFramed encBits w) i).state
  have hbig := hT'.computableInBigO g rounds hr (fun w ↦ (ho w).symm)
    (tMax := tMax)
    (sMax := fun w ↦ 30 * ((encNat (S.numChunks w.length + 3 * w.length + 5)).length + 1))
    fun w i hi ↦ ⟨Finset.single_le_sum (f := fun i ↦ tS (S.machine.toStepMachine.run
      (encFramed encBits w) i).state) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (by omega)),
      by
        obtain ⟨j, hq, hpos⟩ := ReadMachine.exists_state_run (m := S.machine)
          (encFramed encBits w) i
        rw [hq]
        exact S.stateS_le w (S.inv_run w j) (by simpa using hpos)⟩
  obtain ⟨c, hc⟩ := hbig
  refine ⟨_, c * (31 * (Nat.size A + 2 * D + 2)), hc.mono (fun _ ↦ le_rfl) fun w ↦ ?_⟩
  have hM : S.numChunks w.length + 3 * w.length + 5 ≤
      A * ((encFramed encBits w).length + 1) ^ D :=
    (hAD w.length).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      simp only [encFramed_apply, encBits_apply, length_frame]; omega) D))
  have hl := length_encNat_le_of_le_mul_pow hM
  have hX : 1 ≤ Nat.log2 (encFramed encBits w).length + 1 := by omega
  beta_reduce
  generalize Nat.log2 (encFramed encBits w).length + 1 = X at hl hX ⊢
  generalize (encNat (S.numChunks w.length + 3 * w.length + 5)).length = L at hl ⊢
  generalize Nat.size A + 2 * D = B at hl ⊢
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left c ?_
  nlinarith

/-- Concatenate two bit-string computations within a shared space budget. -/
theorem budget_bitsAppend {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {f g : α → List Bool} (hf : ComputableInSpace f encIn encBits Bs)
    (hg : ComputableInSpace g encIn encBits Bs) :
    ComputableInSpace (fun x ↦ f x ++ g x) encIn encBits Bs :=
  (hf.append hg (g := fun x ↦ f x ++ g x) (encD := encBits) fun _ ↦ rfl).weaken
    (.add (.refl _) (.refl _))

end IndexedWriterSpec

end Papers.arxiv_2601_12361
