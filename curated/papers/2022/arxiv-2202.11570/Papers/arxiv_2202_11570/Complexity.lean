module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Aceto, Antonios Achilleos, Elli
   Anastasiadi, Adrian Francalanza, "Monitoring hyperproperties with circuits",
   arXiv:2202.11570, https://arxiv.org/abs/2202.11570. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import Papers.arxiv_2202_11570.CircuitMonitor

import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Computability.Circuit.Boolean.ConstDepth
import CslibFrontier.Computability.Circuit.Pi

/-!
# Circuit Depth and AC⁰ Complexity of Synthesized Monitors

Formalizes Section 3.1 ("Runtime costs", `main.tex:602-609`) of Aceto, Achilleos, Anastasiadi,
and Francalanza, "Monitoring hyperproperties with circuits" (`arXiv:2202.11570`):

For any circuit monitor `M ∈ Cmon` (in particular `Syn(φ)` for `φ ∈ Hyper¹-sHML`), instantiating
`M` at `k` traces yields an unbounded-fan-in Boolean circuit over
`Cslib.Circuits.Boolean.Unbounded.signature` whose:
- gate count equals `M.gateCount` (`= φ.size`, constant in `k`);
- circuit depth is at most `M.depth` (`= φ.depth ≤ φ.size`, constant in `k`); and
- induced Boolean verdict language belongs to the canonical complexity class
  `Cslib.Circuits.Boolean.AC0`.

## Main definitions

- `Papers.arxiv_2202_11570.CircuitMonitor.toBooleanCircuit`: Translates a `k`-ary circuit
  monitor `M_k` into a `Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature` on
  `M.leafCount * k` Boolean leaf-verdict inputs.
- `Papers.arxiv_2202_11570.CircuitMonitor.evalBool`: Boolean verdict function computed by `M_k`.
- `Papers.arxiv_2202_11570.CircuitMonitor.booleanLanguage`: The language of accepted
  leaf-verdict bitstrings across all trace counts `k : ℕ`.

## Main results

- `Papers.arxiv_2202_11570.CircuitMonitor.toBooleanCircuit_computes`: Exact evaluation
  correctness of `toBooleanCircuit`.
- `Papers.arxiv_2202_11570.CircuitMonitor.size_toBooleanCircuit`:
  `(M.toBooleanCircuit k).size = M.gateCount`.
- `Papers.arxiv_2202_11570.CircuitMonitor.depth_toBooleanCircuit_le`:
  `(M.toBooleanCircuit k).depth ≤ M.depth`.
- `Papers.arxiv_2202_11570.syn_toBooleanCircuit_depth_le_size`:
  `((syn φ).toBooleanCircuit k).depth ≤ φ.size` (`main.tex:608`).
- `Papers.arxiv_2202_11570.CircuitMonitor.booleanLanguage_mem_AC0` and
  `Papers.arxiv_2202_11570.syn_booleanLanguage_mem_AC0`: Membership in
  `Cslib.Circuits.Boolean.AC0` (`main.tex:608`).
-/

public section

namespace Papers.arxiv_2202_11570

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

universe u v w

namespace CircuitMonitor

variable {Act : Type u} {Var : Type v}

private def leftSlice {r₁ n : ℕ} (h : r₁ ≤ n) (p : Fin r₁) : Fin n :=
  ⟨p.val, lt_of_lt_of_le p.isLt h⟩

private def rightSlice {r₁ r₂ n : ℕ} (h : r₁ + r₂ ≤ n) (p : Fin r₂) : Fin n :=
  ⟨r₁ + p.val, by have hp := p.isLt; omega⟩

/-- Boolean verdict function computed by the circuit gates of `M_k` on `M.leafCount * k` Boolean
leaf-verdict inputs (`true` = satisfied, `false` = violated). -/
def evalBool : (M : CircuitMonitor Act Var) → (k : ℕ) → BitString (M.leafCount * k) → Bool
  | .bigOr _, k, x => decide (∃ i : Fin k, x ⟨i.val, by simp⟩ = true)
  | .bigAnd _, k, x => decide (∀ i : Fin k, x ⟨i.val, by simp⟩ = true)
  | .or M₁ M₂, k, x =>
      evalBool M₁ k (x ∘ leftSlice (n := (M₁.or M₂).leafCount * k)
        (by rw [leafCount_or, Nat.add_mul]; exact Nat.le_add_right _ _)) ||
      evalBool M₂ k (x ∘ rightSlice (r₁ := M₁.leafCount * k) (n := (M₁.or M₂).leafCount * k)
        (by rw [leafCount_or, Nat.add_mul]))
  | .and M₁ M₂, k, x =>
      evalBool M₁ k (x ∘ leftSlice (n := (M₁.and M₂).leafCount * k)
        (by rw [leafCount_and, Nat.add_mul]; exact Nat.le_add_right _ _)) &&
      evalBool M₂ k (x ∘ rightSlice (r₁ := M₁.leafCount * k) (n := (M₁.and M₂).leafCount * k)
        (by rw [leafCount_and, Nat.add_mul]))

/-- Translation of a `k`-ary circuit monitor `M_k` into a canonical unbounded-fan-in Boolean
circuit `Cslib.Circuits.Circuit Unbounded.signature (M.leafCount * k) 1` (`main.tex:608`). -/
def toBooleanCircuit :
    (M : CircuitMonitor Act Var) → (k : ℕ) → Circuit Unbounded.signature (M.leafCount * k) 1
  | .bigOr _, k =>
      Circuit.oneGate (σ := Unbounded.signature) (.or k) (fun i : Fin k ↦ ⟨i.val, by simp⟩)
  | .bigAnd _, k =>
      Circuit.oneGate (σ := Unbounded.signature) (.and k) (fun i : Fin k ↦ ⟨i.val, by simp⟩)
  | .or M₁ M₂, k =>
      Unbounded.binCircuit (Signature.Hom.id _) (.or 2) rfl
        ((toBooleanCircuit M₁ k).mapInputs
          (leftSlice (n := (M₁.or M₂).leafCount * k)
            (by rw [leafCount_or, Nat.add_mul]; exact Nat.le_add_right _ _)))
        ((toBooleanCircuit M₂ k).mapInputs
          (rightSlice (r₁ := M₁.leafCount * k) (n := (M₁.or M₂).leafCount * k)
            (by rw [leafCount_or, Nat.add_mul])))
  | .and M₁ M₂, k =>
      Unbounded.binCircuit (Signature.Hom.id _) (.and 2) rfl
        ((toBooleanCircuit M₁ k).mapInputs
          (leftSlice (n := (M₁.and M₂).leafCount * k)
            (by rw [leafCount_and, Nat.add_mul]; exact Nat.le_add_right _ _)))
        ((toBooleanCircuit M₂ k).mapInputs
          (rightSlice (r₁ := M₁.leafCount * k) (n := (M₁.and M₂).leafCount * k)
            (by rw [leafCount_and, Nat.add_mul])))

/-- `toBooleanCircuit M k` evaluates to `evalBool M k` on every Boolean input string. -/
theorem eval_toBooleanCircuit (M : CircuitMonitor Act Var) (k : ℕ)
    (x : BitString (M.leafCount * k)) (j : Fin 1) :
    (M.toBooleanCircuit k).eval Unbounded.interpretation x j = M.evalBool k x := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  induction M with
  | bigOr _ =>
    simp only [toBooleanCircuit, evalBool, Circuit.eval_oneGate, Unbounded.interpretation_or]
  | bigAnd _ =>
    simp only [toBooleanCircuit, evalBool, Circuit.eval_oneGate, Unbounded.interpretation_and]
  | or M₁ M₂ ih₁ ih₂ =>
    simp only [toBooleanCircuit, evalBool, Unbounded.eval_binCircuit_or, Circuit.eval_mapInputs]
    rw [ih₁, ih₂]
  | and M₁ M₂ ih₁ ih₂ =>
    simp only [toBooleanCircuit, evalBool, Unbounded.eval_binCircuit_and, Circuit.eval_mapInputs]
    rw [ih₁, ih₂]

/-- `toBooleanCircuit M k` computes `single (M.evalBool k)`. -/
theorem toBooleanCircuit_computes (M : CircuitMonitor Act Var) (k : ℕ) :
    (M.toBooleanCircuit k).Computes Unbounded.interpretation (single (M.evalBool k)) := by
  intro x
  funext j
  exact eval_toBooleanCircuit M k x j

/-- The gate size of `M.toBooleanCircuit k` equals `M.gateCount` (independent of `k`). -/
theorem size_toBooleanCircuit (M : CircuitMonitor Act Var) (k : ℕ) :
    (M.toBooleanCircuit k).size = M.gateCount := by
  induction M with
  | bigOr _ =>
    simp [toBooleanCircuit, Circuit.size_oneGate]
  | bigAnd _ =>
    simp [toBooleanCircuit, Circuit.size_oneGate]
  | or M₁ M₂ ih₁ ih₂ =>
    simp only [toBooleanCircuit, Unbounded.size_binCircuit, gateCount_or]
    change (M₁.toBooleanCircuit k).size + (M₂.toBooleanCircuit k).size + 1 = _
    rw [ih₁, ih₂]
  | and M₁ M₂ ih₁ ih₂ =>
    simp only [toBooleanCircuit, Unbounded.size_binCircuit, gateCount_and]
    change (M₁.toBooleanCircuit k).size + (M₂.toBooleanCircuit k).size + 1 = _
    rw [ih₁, ih₂]

private theorem depth_mapInputs_le {σ : Signature} {n n' m : ℕ}
    (c : Circuit σ n m) (f : Fin n → Fin n') :
    (c.mapInputs f).depth ≤ c.depth := by
  rw [Circuit.depth_le_iff]
  intro j
  have hwire : ∀ (g : ℕ) (p : Program σ n g) (w : Wire n g),
      (p.mapInputs f).wireDepths (w.mapInputs f) = p.wireDepths w := by
    intro g p
    induction p with
    | empty =>
      intro w
      cases w with
      | input i => simp [Program.wireDepths_input]
      | gate i => exact Fin.elim0 i
    | @gate g p line ih =>
      intro w
      cases w with
      | input i => simp [Program.wireDepths_input]
      | gate idx =>
        refine Fin.lastCases ?_ (fun prev ↦ ?_) idx
        · simp only [Wire.mapInputs, Program.mapInputs_gate, Program.wireDepths_gateWire,
            Program.depths_gate_last]
          simp only [Line.depth, Line.mapInputs]
          congr 1
          apply congrArg (fun fn ↦ Fin.foldl (σ.Arity line.op) fn 0)
          funext acc a
          exact congrArg (max acc) (ih (line.wires a))
        · simp only [Wire.mapInputs, Program.mapInputs_gate, Program.wireDepths_gateWire,
            Program.depths_gate_castSucc]
          exact ih (.gate prev)
  have hout : (c.mapInputs f).outputDepths j = c.outputDepths j :=
    hwire c.size c.program (c.outputs j)
  rw [hout]
  exact c.outputDepths_le_depth j

/-- The depth of `M.toBooleanCircuit k` is bounded by `M.depth` (independent of `k`,
`main.tex:608`). -/
theorem depth_toBooleanCircuit_le (M : CircuitMonitor Act Var) (k : ℕ) :
    (M.toBooleanCircuit k).depth ≤ M.depth := by
  induction M with
  | bigOr _ =>
    simp [toBooleanCircuit, Circuit.depth_oneGate]
  | bigAnd _ =>
    simp [toBooleanCircuit, Circuit.depth_oneGate]
  | or M₁ M₂ ih₁ ih₂ =>
    simp only [toBooleanCircuit, depth_or]
    refine (Unbounded.depth_binCircuit_le (φ := Signature.Hom.id _) (.or 2) rfl _ _).trans ?_
    have h₁ := (depth_mapInputs_le (toBooleanCircuit M₁ k)
      (leftSlice (n := (M₁.or M₂).leafCount * k)
        (by rw [leafCount_or, Nat.add_mul]; exact Nat.le_add_right _ _))).trans ih₁
    have h₂ := (depth_mapInputs_le (toBooleanCircuit M₂ k)
      (rightSlice (r₁ := M₁.leafCount * k) (n := (M₁.or M₂).leafCount * k)
        (by rw [leafCount_or, Nat.add_mul]))).trans ih₂
    omega
  | and M₁ M₂ ih₁ ih₂ =>
    simp only [toBooleanCircuit, depth_and]
    refine (Unbounded.depth_binCircuit_le (φ := Signature.Hom.id _) (.and 2) rfl _ _).trans ?_
    have h₁ := (depth_mapInputs_le (toBooleanCircuit M₁ k)
      (leftSlice (n := (M₁.and M₂).leafCount * k)
        (by rw [leafCount_and, Nat.add_mul]; exact Nat.le_add_right _ _))).trans ih₁
    have h₂ := (depth_mapInputs_le (toBooleanCircuit M₂ k)
      (rightSlice (r₁ := M₁.leafCount * k) (n := (M₁.and M₂).leafCount * k)
        (by rw [leafCount_and, Nat.add_mul]))).trans ih₂
    omega

/-- Slice function defining the Boolean language of circuit monitor `M` across all input lengths:
inputs of length `M.leafCount * k` are evaluated by `M.evalBool k`; other lengths are rejected. -/
def booleanSlice (M : CircuitMonitor Act Var) (n : ℕ) (x : BitString n) : Bool :=
  if h : M.leafCount ∣ n then
    let k := n / M.leafCount
    have hmul : M.leafCount * k = n := Nat.mul_div_cancel' h
    M.evalBool k (fun i ↦ x (Fin.cast hmul i))
  else
    false

/-- The Boolean verdict language `L_M : Language Bool` decided by the circuit family `M ∈ Cmon`
(`main.tex:608`). -/
def booleanLanguage (M : CircuitMonitor Act Var) : Language Bool :=
  Language.ofSlices M.booleanSlice

/-- Every circuit monitor `M ∈ Cmon` defines a Boolean verdict language in `AC⁰`
(`Cslib.Circuits.Boolean.AC0`, `main.tex:608`). -/
theorem booleanLanguage_mem_AC0 (M : CircuitMonitor Act Var) :
    M.booleanLanguage ∈ AC0 := by
  rw [AC0, ConstDepth.mem_iff]
  refine ⟨max 1 M.depth, fun _ ↦ M.gateCount + 1, ?_, ?_⟩
  · rw [polynomiallyBounded_iff_le]
    exact ⟨M.gateCount + 1, 0, fun _ ↦ by simp⟩
  · intro n
    by_cases hdiv : M.leafCount ∣ n
    · set k := n / M.leafCount
      have hmul : M.leafCount * k = n := Nat.mul_div_cancel' hdiv
      let C : Circuit Unbounded.signature n 1 :=
        (M.toBooleanCircuit k).mapInputs (Fin.cast hmul)
      refine ⟨C, ?_, ?_, ?_⟩
      · intro x
        funext j
        simp only [C, Circuit.eval_mapInputs, eval_toBooleanCircuit, single_apply,
          booleanLanguage, Language.slice_ofSlices, booleanSlice, hdiv, ↓reduceDIte]
        rfl
      · exact (depth_mapInputs_le (M.toBooleanCircuit k) _).trans
          ((depth_toBooleanCircuit_le M k).trans (le_max_right 1 M.depth))
      · change (M.toBooleanCircuit k).size ≤ M.gateCount + 1
        rw [size_toBooleanCircuit]
        exact Nat.le_succ _
    · refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, ?_, ?_, ?_⟩
      · intro x
        funext j
        simp [Unbounded.eval_constCircuit, booleanLanguage, Language.slice_ofSlices,
          booleanSlice, hdiv]
      · exact (Unbounded.depth_constCircuit_le (φ := Signature.Hom.id _) false).trans
          (le_max_left 1 M.depth)
      · rw [Unbounded.size_constCircuit]
        exact Nat.le_add_left 1 M.gateCount

end CircuitMonitor

/-- The leaf satisfaction bitstring induced by a `Hyper¹-sHML` formula `φ` on an indexed tuple of
`k` traces `T : Fin k → ωSequence Act`. -/
noncomputable def leafSatBits {Act : Type u} {Var : Type v} {TraceVar : Type w}
    {k : ℕ} (T : Fin k → ωSequence Act) :
    (φ : Hyper1SHML Act Var TraceVar) → BitString ((syn φ).leafCount * k)
  | .existsTrace _ ψ =>
      fun i ↦ by
        classical
        exact decide (ψ.Satisfies (T ⟨i.val, by simpa using i.isLt⟩))
  | .forallTrace _ ψ =>
      fun i ↦ by
        classical
        exact decide (ψ.Satisfies (T ⟨i.val, by simpa using i.isLt⟩))
  | .sup φ₁ φ₂ =>
      fun p ↦
        if h : p.val < (syn φ₁).leafCount * k then
          leafSatBits T φ₁ ⟨p.val, h⟩
        else
          leafSatBits T φ₂ ⟨p.val - (syn φ₁).leafCount * k, by
            have hp : p.val < ((syn φ₁).leafCount + (syn φ₂).leafCount) * k := p.isLt
            rw [Nat.add_mul] at hp
            omega⟩
  | .inf φ₁ φ₂ =>
      fun p ↦
        if h : p.val < (syn φ₁).leafCount * k then
          leafSatBits T φ₁ ⟨p.val, h⟩
        else
          leafSatBits T φ₂ ⟨p.val - (syn φ₁).leafCount * k, by
            have hp : p.val < ((syn φ₁).leafCount + (syn φ₂).leafCount) * k := p.isLt
            rw [Nat.add_mul] at hp
            omega⟩

/-- On the leaf-satisfaction bitstring `leafSatBits T φ`, the synthesized Boolean circuit
`(syn φ).toBooleanCircuit k` evaluates to `true` iff `T ⊨ φ`. -/
theorem syn_toBooleanCircuit_eval_iff_satisfiesTuple
    {Act : Type u} {Var : Type v} {TraceVar : Type w}
    (φ : Hyper1SHML Act Var TraceVar) {k : ℕ} (T : Fin k → ωSequence Act) :
    ((syn φ).toBooleanCircuit k).eval Unbounded.interpretation (leafSatBits T φ) 0 = true ↔
      φ.SatisfiesTuple T := by
  rw [CircuitMonitor.eval_toBooleanCircuit]
  induction φ with
  | existsTrace π ψ =>
    classical
    change (CircuitMonitor.bigOr (regSyn ψ)).evalBool k
        (leafSatBits T (.existsTrace π ψ)) = true ↔ _
    simp [CircuitMonitor.evalBool, leafSatBits, Hyper1SHML.satisfiesTuple_existsTrace_iff]
  | forallTrace π ψ =>
    classical
    change (CircuitMonitor.bigAnd (regSyn ψ)).evalBool k
        (leafSatBits T (.forallTrace π ψ)) = true ↔ _
    simp [CircuitMonitor.evalBool, leafSatBits, Hyper1SHML.satisfiesTuple_forallTrace_iff]
  | sup φ₁ φ₂ ih₁ ih₂ =>
    rw [Hyper1SHML.satisfiesTuple_sup_iff]
    change ((syn φ₁).evalBool k
        (leafSatBits T (.sup φ₁ φ₂) ∘
          CircuitMonitor.leftSlice (n := ((syn φ₁).or (syn φ₂)).leafCount * k)
            (by rw [CircuitMonitor.leafCount_or, Nat.add_mul]; exact Nat.le_add_right _ _)) ||
      (syn φ₂).evalBool k
        (leafSatBits T (.sup φ₁ φ₂) ∘
          CircuitMonitor.rightSlice (r₁ := (syn φ₁).leafCount * k)
            (n := ((syn φ₁).or (syn φ₂)).leafCount * k)
            (by rw [CircuitMonitor.leafCount_or, Nat.add_mul]))) = true ↔ _
    rw [Bool.or_eq_true]
    refine or_congr ?_ ?_
    · rw [← ih₁]
      refine iff_of_eq (congrArg (fun b ↦ (syn φ₁).evalBool k b = true) ?_)
      funext p
      change (if h : p.val < (syn φ₁).leafCount * k then leafSatBits T φ₁ ⟨p.val, h⟩
        else _) = leafSatBits T φ₁ p
      simp only [p.isLt, ↓reduceDIte]
    · rw [← ih₂]
      refine iff_of_eq (congrArg (fun b ↦ (syn φ₂).evalBool k b = true) ?_)
      funext p
      have hge : ¬ (syn φ₁).leafCount * k + p.val < (syn φ₁).leafCount * k := by omega
      change (if h : (syn φ₁).leafCount * k + p.val < (syn φ₁).leafCount * k then
        leafSatBits T φ₁ ⟨(syn φ₁).leafCount * k + p.val, h⟩
        else leafSatBits T φ₂ ⟨(syn φ₁).leafCount * k + p.val - (syn φ₁).leafCount * k, _⟩) =
        leafSatBits T φ₂ p
      simp only [hge, ↓reduceDIte]
      exact congrArg (leafSatBits T φ₂) (Fin.ext (Nat.add_sub_cancel_left _ _))
  | inf φ₁ φ₂ ih₁ ih₂ =>
    rw [Hyper1SHML.satisfiesTuple_inf_iff]
    change ((syn φ₁).evalBool k
        (leafSatBits T (.inf φ₁ φ₂) ∘
          CircuitMonitor.leftSlice (n := ((syn φ₁).and (syn φ₂)).leafCount * k)
            (by rw [CircuitMonitor.leafCount_and, Nat.add_mul]; exact Nat.le_add_right _ _)) &&
      (syn φ₂).evalBool k
        (leafSatBits T (.inf φ₁ φ₂) ∘
          CircuitMonitor.rightSlice (r₁ := (syn φ₁).leafCount * k)
            (n := ((syn φ₁).and (syn φ₂)).leafCount * k)
            (by rw [CircuitMonitor.leafCount_and, Nat.add_mul]))) = true ↔ _
    rw [Bool.and_eq_true]
    refine and_congr ?_ ?_
    · rw [← ih₁]
      refine iff_of_eq (congrArg (fun b ↦ (syn φ₁).evalBool k b = true) ?_)
      funext p
      change (if h : p.val < (syn φ₁).leafCount * k then leafSatBits T φ₁ ⟨p.val, h⟩
        else _) = leafSatBits T φ₁ p
      simp only [p.isLt, ↓reduceDIte]
    · rw [← ih₂]
      refine iff_of_eq (congrArg (fun b ↦ (syn φ₂).evalBool k b = true) ?_)
      funext p
      have hge : ¬ (syn φ₁).leafCount * k + p.val < (syn φ₁).leafCount * k := by omega
      change (if h : (syn φ₁).leafCount * k + p.val < (syn φ₁).leafCount * k then
        leafSatBits T φ₁ ⟨(syn φ₁).leafCount * k + p.val, h⟩
        else leafSatBits T φ₂ ⟨(syn φ₁).leafCount * k + p.val - (syn φ₁).leafCount * k, _⟩) =
        leafSatBits T φ₂ p
      simp only [hge, ↓reduceDIte]
      exact congrArg (leafSatBits T φ₂) (Fin.ext (Nat.add_sub_cancel_left _ _))

/-- Depth bound for synthesized circuit monitors (`main.tex:608`): the depth of
`(syn φ).toBooleanCircuit k` is bounded by `φ.size` (independent of `k`). -/
theorem syn_toBooleanCircuit_depth_le_size {Act : Type u} {Var : Type v} {TraceVar : Type w}
    (φ : Hyper1SHML Act Var TraceVar) (k : ℕ) :
    ((syn φ).toBooleanCircuit k).depth ≤ φ.size := by
  calc
    ((syn φ).toBooleanCircuit k).depth ≤ (syn φ).depth :=
      CircuitMonitor.depth_toBooleanCircuit_le (syn φ) k
    _ = φ.depth := depth_syn φ
    _ ≤ φ.size := φ.depth_le_size

/-- Gate count of `(syn φ).toBooleanCircuit k` equals `φ.size` (independent of `k`). -/
theorem syn_toBooleanCircuit_size {Act : Type u} {Var : Type v} {TraceVar : Type w}
    (φ : Hyper1SHML Act Var TraceVar) (k : ℕ) :
    ((syn φ).toBooleanCircuit k).size = φ.size := by
  rw [CircuitMonitor.size_toBooleanCircuit, gateCount_syn]

/-- The synthesized circuit monitor family `Syn(φ)` belongs to `AC⁰` (`main.tex:608`). -/
theorem syn_booleanLanguage_mem_AC0 {Act : Type u} {Var : Type v} {TraceVar : Type w}
    (φ : Hyper1SHML Act Var TraceVar) :
    (syn φ).booleanLanguage ∈ AC0 :=
  CircuitMonitor.booleanLanguage_mem_AC0 (syn φ)

end Papers.arxiv_2202_11570
