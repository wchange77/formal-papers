module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, Max von Hippel, Cristina
   Nita-Rotaru, "Automated Channel Fault Analysis with Tofu", arXiv:2605.01721,
   https://arxiv.org/abs/2605.01721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01721.TokenLasso
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Logic.Relation

/-!
# Variable-Arity Parallel Composition Breakpoint Automaton and Lasso Characterization

This module defines variable-arity asynchronous parallel composition LTL model-checking
instances `CompMCInstance`, the languages `CompMCViolation` and `CompMCValid`, polynomial-length
composite breakpoint configurations `CompProdCfg`, the left-fold transition relation
`checkCompProdStep`, the exact lasso equivalence `mem_compMCViolation_iff_lasso`, and linear
bit-length bounds `length_encCompProdCfg_le_of_reachable`.

## Main definitions

* `Papers.arxiv_2605_01721.CompMCInstance`, `Papers.arxiv_2605_01721.encCompMC`
* `Papers.arxiv_2605_01721.CompMCInstance.WellFormed`,
  `Papers.arxiv_2605_01721.CompMCInstance.checkWellFormed`,
  `Papers.arxiv_2605_01721.CompMCInstance.system`
* `Papers.arxiv_2605_01721.CompMCViolation`, `Papers.arxiv_2605_01721.CompMCValid`
* `Papers.arxiv_2605_01721.CompProdCfg`, `Papers.arxiv_2605_01721.encCompProdCfg`,
  `Papers.arxiv_2605_01721.checkCompProdStep`, `Papers.arxiv_2605_01721.compIsAcceptCfg`

## Main results

* `Papers.arxiv_2605_01721.mem_compMCViolation_iff_lasso`: exact lasso characterization of
  `CompMCViolation`.
* `Papers.arxiv_2605_01721.length_encCompProdCfg_le_of_reachable`: linear bit-length bound for
  reachable composite configurations.
-/

public section

namespace Papers.arxiv_2605_01721

open Cslib Turing.MultiTapeTM

/-! ### Variable-Arity Composition Model-Checking Instances -/

/-- Explicit variable-arity parallel composition model-checking instance `(P, [Q₀, …, Q_{n-1}], φ)`
asking whether `P ∥ Q₀ ∥ ⋯ ∥ Q_{n-1} ⊨ φ` (`def:composition`). -/
@[ext]
structure CompMCInstance where
  /-- Base protocol process `P`. -/
  proto : FinProcess
  /-- List of parallel component processes `Q₀, …, Q_{n-1}`. -/
  comps : List FinProcess
  /-- LTL specification `φ`. -/
  formula : LTLFormula ℕ
  deriving DecidableEq, Repr

/-- Standard bit-string encoding of a `CompMCInstance`. -/
enc_structure encCompMC : CompMCInstance where
  proto : encFinProcess,
  comps : (encList encFinProcess),
  formula : encLTL

/-- Structural well-formedness of a `CompMCInstance` (`def:composition`): `P` and every `Qᵢ` are
well-formed, outputs are pairwise disjoint across `P` and `Q₀, …, Q_{n-1}`, and atomic
proposition sets are pairwise disjoint across `P` and `Q₀, …, Q_{n-1}`. -/
@[expose] def CompMCInstance.WellFormed (inst : CompMCInstance) : Prop :=
  inst.proto.WellFormed ∧
    (∀ Q ∈ inst.comps, Q.WellFormed) ∧
    (∀ Q ∈ inst.comps, ∀ a ∈ inst.proto.outputs, a ∉ Q.outputs) ∧
    (∀ (i j : ℕ) (hi : i < inst.comps.length) (hj : j < inst.comps.length), i ≠ j →
      ∀ a ∈ inst.comps[i].outputs, a ∉ inst.comps[j].outputs) ∧
    (∀ Q ∈ inst.comps, ∀ L₁ ∈ inst.proto.labels, ∀ L₂ ∈ Q.labels, ∀ p ∈ L₁, p ∉ L₂) ∧
    (∀ (i j : ℕ) (hi : i < inst.comps.length) (hj : j < inst.comps.length), i ≠ j →
      ∀ L₁ ∈ inst.comps[i].labels, ∀ L₂ ∈ inst.comps[j].labels, ∀ p ∈ L₁, p ∉ L₂)

/-- Computable Boolean checker for `CompMCInstance.WellFormed`. -/
@[expose] def CompMCInstance.checkWellFormed (inst : CompMCInstance) : Bool :=
  inst.proto.checkWellFormed &&
    (inst.comps.all FinProcess.checkWellFormed) &&
    (inst.comps.all fun Q => inst.proto.outputs.all fun a => !Q.outputs.contains a) &&
    (inst.comps.zipIdx.all fun (Qi, i) =>
      inst.comps.zipIdx.all fun (Qj, j) =>
        decide (i = j) || Qi.outputs.all fun a => !Qj.outputs.contains a) &&
    (inst.comps.all fun Q =>
      inst.proto.labels.all fun L₁ =>
        Q.labels.all fun L₂ => L₁.all fun p => !L₂.contains p) &&
    (inst.comps.zipIdx.all fun (Qi, i) =>
      inst.comps.zipIdx.all fun (Qj, j) =>
        decide (i = j) ||
          Qi.labels.all fun L₁ =>
            Qj.labels.all fun L₂ => L₁.all fun p => !L₂.contains p)

/-- Exact correctness of `CompMCInstance.checkWellFormed`. -/
theorem CompMCInstance.checkWellFormed_eq_true_iff (inst : CompMCInstance) :
    inst.checkWellFormed = true ↔ inst.WellFormed := by
  simp only [CompMCInstance.checkWellFormed, CompMCInstance.WellFormed, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    Bool.or_eq_true, decide_eq_true_eq, FinProcess.checkWellFormed_eq_true_iff, and_assoc]
  constructor
  · rintro ⟨hP, hQ, hPO, hQQO, hPAP, hQQAP⟩
    refine ⟨hP, hQ, hPO, ?_, hPAP, ?_⟩
    · intro i j hi hj hij a ha
      have hmem_i : (inst.comps[i], i) ∈ inst.comps.zipIdx := by
        simp [List.mem_zipIdx_iff_getElem?, hi]
      have hmem_j : (inst.comps[j], j) ∈ inst.comps.zipIdx := by
        simp [List.mem_zipIdx_iff_getElem?, hj]
      rcases hQQO _ hmem_i _ hmem_j with heq | hdisj
      · exact absurd heq hij
      · exact hdisj a ha
    · intro i j hi hj hij L₁ hL₁ L₂ hL₂ p hp
      have hmem_i : (inst.comps[i], i) ∈ inst.comps.zipIdx := by
        simp [List.mem_zipIdx_iff_getElem?, hi]
      have hmem_j : (inst.comps[j], j) ∈ inst.comps.zipIdx := by
        simp [List.mem_zipIdx_iff_getElem?, hj]
      rcases hQQAP _ hmem_i _ hmem_j with heq | hdisj
      · exact absurd heq hij
      · exact hdisj L₁ hL₁ L₂ hL₂ p hp
  · rintro ⟨hP, hQ, hPO, hQQO, hPAP, hQQAP⟩
    refine ⟨hP, hQ, hPO, ?_, hPAP, ?_⟩
    · rintro ⟨Qi, i⟩ hi ⟨Qj, j⟩ hj
      have hi_get : inst.comps[i]? = some Qi := by
        simpa [List.mem_zipIdx_iff_getElem?] using hi
      have hj_get : inst.comps[j]? = some Qj := by
        simpa [List.mem_zipIdx_iff_getElem?] using hj
      obtain ⟨hi_lt, hQi⟩ := List.getElem?_eq_some_iff.mp hi_get
      obtain ⟨hj_lt, hQj⟩ := List.getElem?_eq_some_iff.mp hj_get
      subst hQi; subst hQj
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr (hQQO i j hi_lt hj_lt hij)
    · rintro ⟨Qi, i⟩ hi ⟨Qj, j⟩ hj
      have hi_get : inst.comps[i]? = some Qi := by
        simpa [List.mem_zipIdx_iff_getElem?] using hi
      have hj_get : inst.comps[j]? = some Qj := by
        simpa [List.mem_zipIdx_iff_getElem?] using hj
      obtain ⟨hi_lt, hQi⟩ := List.getElem?_eq_some_iff.mp hi_get
      obtain ⟨hj_lt, hQj⟩ := List.getElem?_eq_some_iff.mp hj_get
      subst hQi; subst hQj
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr (hQQAP i j hi_lt hj_lt hij)

/-- Protocol well-formedness extracted from `CompMCInstance.WellFormed`. -/
theorem CompMCInstance.WellFormed.proto_wf {inst : CompMCInstance} (h : inst.WellFormed) :
    inst.proto.WellFormed :=
  h.1

/-- Component well-formedness extracted from `CompMCInstance.WellFormed`. -/
theorem CompMCInstance.WellFormed.comp_wf {inst : CompMCInstance} (h : inst.WellFormed)
    (i : Fin inst.comps.length) : inst.comps[i.val].WellFormed :=
  h.2.1 _ (List.getElem_mem i.isLt)

/-- Output disjointness between protocol and each component in a `CompMCInstance`. -/
theorem CompMCInstance.disjoint_proto_comp {inst : CompMCInstance} (h : inst.WellFormed)
    (i : Fin inst.comps.length) :
    Disjoint (inst.proto.toProcess h.proto_wf).outputs
      (inst.comps[i.val].toProcess (h.comp_wf i)).outputs := by
  rw [Set.disjoint_left]; intro a ha hb; rw [FinProcess.toProcess_outputs] at ha hb
  exact h.2.2.1 _ (List.getElem_mem i.isLt) a ha hb

/-- Pairwise output disjointness across components in a `CompMCInstance`. -/
theorem CompMCInstance.pairwise_disjoint_comp {inst : CompMCInstance}
    (h : inst.WellFormed) :
    Pairwise fun i j : Fin inst.comps.length =>
      Disjoint (inst.comps[i.val].toProcess (h.comp_wf i)).outputs
        (inst.comps[j.val].toProcess (h.comp_wf j)).outputs := by
  intro i j hij; rw [Set.disjoint_left]; intro a ha hb; rw [FinProcess.toProcess_outputs] at ha hb
  exact h.2.2.2.1 i.val j.val i.isLt j.isLt (Fin.val_ne_of_ne hij) a ha hb

/-- Atomic proposition disjointness between protocol and each component in a `CompMCInstance`. -/
theorem CompMCInstance.disjoint_proto_comp_ap {inst : CompMCInstance} (h : inst.WellFormed)
    (i : Fin inst.comps.length) :
    Disjoint (inst.proto.toProcess h.proto_wf).ap
      (inst.comps[i.val].toProcess (h.comp_wf i)).ap := by
  rw [Set.disjoint_left]; intro p ha hb; rw [FinProcess.toProcess_ap] at ha hb
  rcases ha with ⟨L₁, hL₁, hp₁⟩; rcases hb with ⟨L₂, hL₂, hp₂⟩
  exact h.2.2.2.2.1 _ (List.getElem_mem i.isLt) L₁ hL₁ L₂ hL₂ p hp₁ hp₂

/-- Pairwise atomic proposition disjointness across components in a `CompMCInstance`. -/
theorem CompMCInstance.pairwise_disjoint_comp_ap {inst : CompMCInstance}
    (h : inst.WellFormed) :
    Pairwise fun i j : Fin inst.comps.length =>
      Disjoint (inst.comps[i.val].toProcess (h.comp_wf i)).ap
        (inst.comps[j.val].toProcess (h.comp_wf j)).ap := by
  intro i j hij; rw [Set.disjoint_left]; intro p ha hb; rw [FinProcess.toProcess_ap] at ha hb
  rcases ha with ⟨L₁, hL₁, hp₁⟩; rcases hb with ⟨L₂, hL₂, hp₂⟩
  exact h.2.2.2.2.2 i.val j.val i.isLt j.isLt (Fin.val_ne_of_ne hij) L₁ hL₁ L₂ hL₂ p hp₁ hp₂

/-- The composite system `P ∥ Q₀ ∥ ⋯ ∥ Q_{n-1}` of a well-formed `CompMCInstance`. -/
@[expose] def CompMCInstance.system (inst : CompMCInstance) (h : inst.WellFormed) :
    Process ℕ ℕ (ComposeState (Fin inst.proto.labels.length)
      (fun i : Fin inst.comps.length => Fin inst.comps[i.val].labels.length)) :=
  composeFin (inst.proto.toProcess h.proto_wf)
    (fun i => inst.comps[i.val].toProcess (h.comp_wf i))
    (disjoint_proto_comp h) (pairwise_disjoint_comp h)
    (disjoint_proto_comp_ap h) (pairwise_disjoint_comp_ap h)

/-- Unfolding equation for `CompMCInstance.system`. -/
theorem CompMCInstance.system_eq (inst : CompMCInstance) (h : inst.WellFormed) :
    inst.system h =
      composeFin (inst.proto.toProcess h.proto_wf)
        (fun i => inst.comps[i.val].toProcess (h.comp_wf i))
        (disjoint_proto_comp h) (pairwise_disjoint_comp h)
        (disjoint_proto_comp_ap h) (pairwise_disjoint_comp_ap h) :=
  rfl

/-- The variable-arity parallel composition LTL model-checking violation problem:
`{ (P, [Q₀, …, Q_{n-1}], φ) | WellFormed ∧ (P ∥ Q₀ ∥ ⋯ ∥ Q_{n-1}) ⊭ φ }`. -/
@[expose] def CompMCViolation : Set CompMCInstance :=
  { inst | ∃ h : inst.WellFormed, ¬ (inst.system h).Models inst.formula }

/-- The variable-arity parallel composition LTL model-checking validity problem:
`{ (P, [Q₀, …, Q_{n-1}], φ) | WellFormed ∧ (P ∥ Q₀ ∥ ⋯ ∥ Q_{n-1}) ⊨ φ }`. -/
@[expose] def CompMCValid : Set CompMCInstance :=
  { inst | ∃ h : inst.WellFormed, (inst.system h).Models inst.formula }

theorem mem_compMCViolation_iff (inst : CompMCInstance) :
    inst ∈ CompMCViolation ↔
      ∃ h : inst.WellFormed, ¬ (inst.system h).Models inst.formula := by rfl

theorem mem_compMCValid_iff (inst : CompMCInstance) :
    inst ∈ CompMCValid ↔ inst.WellFormed ∧ inst ∉ CompMCViolation := by
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨h, fun ⟨_, hnot⟩ => hnot hm⟩
  · rintro ⟨h, hnot⟩
    exact ⟨h, Classical.byContradiction fun hnm => hnot ⟨h, hnm⟩⟩

/-! ### Polynomial-Length Composite Configurations and One-Step Checker -/

/-- Product breakpoint configuration for variable-arity parallel composition: `stateIdxs` stores
`[s_P, s_{Q₀}, …, s_{Q_{n-1}}]` in unary. -/
@[ext]
structure CompProdCfg where
  /-- `true` only for the unique pre-initial configuration `compInitCfg`. -/
  isInit : Bool
  /-- List of component state indices `[s_P, s_{Q₀}, …, s_{Q_{n-1}}]`. -/
  stateIdxs : List ℕ
  /-- Guessed truth values for `X`-tokens (in `φ.tokens.reverse` indexing). -/
  xBits : List Bool
  /-- Guessed truth values for `U`-tokens (in `φ.tokens.reverse` indexing). -/
  uBits : List Bool
  /-- Active Miyano–Hayashi breakpoint debts for `U`-tokens. -/
  dBits : List Bool
  deriving DecidableEq, Repr

/-- Bit-string encoding of `CompProdCfg` with `stateIdxs` encoded as `encList encUnary`. -/
enc_structure encCompProdCfg : CompProdCfg where
  isInit : encBool,
  stateIdxs : (encList encUnary),
  xBits : encBits,
  uBits : encBits,
  dBits : encBits

/-- Unique canonical pre-initial configuration for variable-arity composition. -/
@[expose] def compInitCfg : CompProdCfg := ⟨true, [], [], [], []⟩

/-- Check whether `s : List ℕ` encodes a valid state tuple for `(P, Qs)`. -/
@[expose] def compStateValid (P : FinProcess) (Qs : List FinProcess) (s : List ℕ) : Bool :=
  decide (s.length = Qs.length + 1) &&
    decide (s.headD 0 < P.labels.length) &&
    ((Qs.zip s.tail).all fun p => decide (p.2 < p.1.labels.length))

/-- Initial state tuple `[P.init, Q₀.init, …, Q_{n-1}.init]`. -/
@[expose] def compInitState (P : FinProcess) (Qs : List FinProcess) : List ℕ :=
  P.init :: Qs.map FinProcess.init

/-- Combined atomic proposition labels at composite state tuple `s`. -/
@[expose] def compLabelsAt (P : FinProcess) (Qs : List FinProcess) (s : List ℕ) : List ℕ :=
  P.labels.getD (s.headD 0) [] ++
    ((Qs.zip s.tail).flatMap fun p => p.1.labels.getD p.2 [])

/-- Check whether `R` has a silent `τ`-transition `s —τ→ s'`. -/
@[expose] def hasNoneTr (R : FinProcess) (s s' : ℕ) : Bool :=
  R.transitions.any fun t => decide (t.1 = s) && t.2.1.isNone && decide (t.2.2 = s')

/-- Check whether `R` has a visible transition `s —a→ s'`. -/
@[expose] def hasSomeTr (R : FinProcess) (s a s' : ℕ) : Bool :=
  R.transitions.any fun t => decide (t.1 = s) && decide (t.2.1 = some a) && decide (t.2.2 = s')

/-- Fold step for silent `τ`-transitions across `(Q_k, sq_k, sq'_k)`. -/
@[expose] def compTauFoldStep (acc : Bool × Bool) (item : FinProcess × ℕ × ℕ) : Bool × Bool :=
  let qEq := decide (item.2.2 = item.2.1)
  let qTau := hasNoneTr item.1 item.2.1 item.2.2
  ((acc.1 && qEq) || (acc.2 && qTau), acc.2 && qEq)

/-- Check whether `(P, Qs)` has a silent `τ`-transition `s —τ→ s'`. -/
@[expose] def compHasTauStep (P : FinProcess) (Qs : List FinProcess) (s s' : List ℕ) : Bool :=
  ((Qs.zip (s.tail.zip s'.tail)).foldl compTauFoldStep
    (hasNoneTr P (s.headD 0) (s'.headD 0), decide (s'.headD 0 = s.headD 0))).1

/-- Fold step for visible transitions on action `a` across `(Q_k, sq_k, sq'_k)`. -/
@[expose] def compVisFoldStep (a : ℕ) (acc : (Bool × Bool) × (Bool × Bool))
    (item : FinProcess × ℕ × ℕ) : (Bool × Bool) × (Bool × Bool) :=
  let trAcc := acc.1.1
  let eqAcc := acc.1.2
  let inAcc := acc.2.1
  let outAcc := acc.2.2
  let Q := item.1
  let sq := item.2.1
  let sq' := item.2.2
  let qTr := hasSomeTr Q sq a sq'
  let qEq := decide (sq' = sq)
  let qIn := Q.inputs.contains a
  let qOut := Q.outputs.contains a
  ( ((trAcc && qEq && !(qIn || qOut)) ||
      (qTr && eqAcc && !(inAcc || outAcc)) ||
      (trAcc && qTr && ((outAcc && qIn) || (qOut && inAcc))),
     eqAcc && qEq),
    ((inAcc || qIn) && !(outAcc || qOut), outAcc || qOut) )

/-- Check whether `(P, Qs)` has a visible transition `s —a→ s'` via left-fold composition. -/
@[expose] def compHasVisStepAt (P : FinProcess) (Qs : List FinProcess)
    (s s' : List ℕ) (a : ℕ) : Bool :=
  ((Qs.zip (s.tail.zip s'.tail)).foldl (compVisFoldStep a)
    ((hasSomeTr P (s.headD 0) a (s'.headD 0), decide (s'.headD 0 = s.headD 0)),
      (P.inputs.contains a, P.outputs.contains a))).1.1

/-- List of all visible action labels occurring in transitions of `P :: Qs`. -/
@[expose] def compAllActions (P : FinProcess) (Qs : List FinProcess) : List ℕ :=
  (P :: Qs).flatMap fun R => R.transitions.flatMap fun t => t.2.1.toList

/-- Check whether `(P, Qs)` has any unlabelled transition `∃ α, Tr s α s'`. -/
@[expose] def compHasUnlabelledStep (P : FinProcess) (Qs : List FinProcess)
    (s s' : List ℕ) : Bool :=
  compHasTauStep P Qs s s' || (compAllActions P Qs).any fun a => compHasVisStepAt P Qs s s' a

/-- Accepting condition for `CompProdCfg`. -/
@[expose] def compIsAcceptCfg (I : CompMCInstance) (c : CompProdCfg) : Bool :=
  !c.isInit &&
    compStateValid I.proto I.comps c.stateIdxs &&
    decide (c.xBits.length = I.formula.tokens.length) &&
    decide (c.uBits.length = I.formula.tokens.length) &&
    decide (c.dBits.length = I.formula.tokens.length) &&
    c.dBits.all fun b => !b

/-- Full one-step transition checker on `CompProdCfg` for `I.system h` and `¬I.formula`. -/
@[expose] def checkCompProdStep (I : CompMCInstance) (c c' : CompProdCfg) : Bool :=
  let P := I.proto
  let Qs := I.comps
  let φ := I.formula
  let N := φ.tokens.length
  if c.isInit then
    decide (c = compInitCfg) &&
      !c'.isInit &&
      decide (c'.stateIdxs = compInitState P Qs) &&
      compStateValid P Qs c'.stateIdxs &&
      decide (c'.xBits.length = N) &&
      decide (c'.uBits.length = N) &&
      decide (c'.dBits.length = N) &&
      (c'.dBits.all fun b => !b) &&
      let res :=
        (φ.tokens.reverse.zipIdx).foldl
          (initScanStep (compLabelsAt P Qs c'.stateIdxs) c'.xBits c'.uBits)
          ([], true)
      res.2 && !(res.1.headD false)
  else
    !c'.isInit &&
      compStateValid P Qs c.stateIdxs &&
      compStateValid P Qs c'.stateIdxs &&
      compHasUnlabelledStep P Qs c.stateIdxs c'.stateIdxs &&
      decide (c.xBits.length = N) &&
      decide (c.uBits.length = N) &&
      decide (c.dBits.length = N) &&
      decide (c'.xBits.length = N) &&
      decide (c'.uBits.length = N) &&
      decide (c'.dBits.length = N) &&
      let dEmpty := c.dBits.all fun b => !b
      let res :=
        (φ.tokens.reverse.zipIdx).foldl
          (scanStep
            (compLabelsAt P Qs c.stateIdxs) (compLabelsAt P Qs c'.stateIdxs)
            c.xBits c.uBits c.dBits c'.xBits c'.uBits c'.dBits dEmpty)
          ([], [], true)
      res.2.2

theorem compIsAcceptCfg_eq_true_iff (I : CompMCInstance) (c : CompProdCfg) :
    compIsAcceptCfg I c = true ↔
      c.isInit = false ∧
        compStateValid I.proto I.comps c.stateIdxs = true ∧
        c.xBits.length = I.formula.tokens.length ∧
        c.uBits.length = I.formula.tokens.length ∧
        c.dBits.length = I.formula.tokens.length ∧
        (c.dBits.all fun b => !b) = true := by
  have hdef : compIsAcceptCfg I c =
      (!c.isInit && compStateValid I.proto I.comps c.stateIdxs &&
        decide (c.xBits.length = I.formula.tokens.length) &&
        decide (c.uBits.length = I.formula.tokens.length) &&
        decide (c.dBits.length = I.formula.tokens.length) &&
        c.dBits.all fun b => !b) := rfl
  rw [hdef]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc]

theorem checkCompProdStep_init_iff (I : CompMCInstance) (c c' : CompProdCfg)
    (hinit : c.isInit = true) :
    checkCompProdStep I c c' = true ↔
      c = compInitCfg ∧ c'.isInit = false ∧ c'.stateIdxs = compInitState I.proto I.comps ∧
        compStateValid I.proto I.comps c'.stateIdxs = true ∧
        c'.xBits.length = I.formula.tokens.length ∧
        c'.uBits.length = I.formula.tokens.length ∧
        c'.dBits.length = I.formula.tokens.length ∧
        (c'.dBits.all fun b => !b) = true ∧
        tokCanonOk c'.xBits c'.uBits I.formula 0 = true ∧
        tokEval (compLabelsAt I.proto I.comps c'.stateIdxs) c'.xBits c'.uBits I.formula 0 =
          false := by
  simp only [checkCompProdStep, hinit, ↓reduceIte,
    foldl_initScanStep (compLabelsAt I.proto I.comps c'.stateIdxs) c'.xBits c'.uBits I.formula,
    List.headD_cons, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.true_and,
    and_assoc]

theorem checkCompProdStep_nonInit_iff (I : CompMCInstance) (c c' : CompProdCfg)
    (hinit : c.isInit = false) :
    checkCompProdStep I c c' = true ↔
      c'.isInit = false ∧
        compStateValid I.proto I.comps c.stateIdxs = true ∧
        compStateValid I.proto I.comps c'.stateIdxs = true ∧
        compHasUnlabelledStep I.proto I.comps c.stateIdxs c'.stateIdxs = true ∧
        c.xBits.length = I.formula.tokens.length ∧
        c.uBits.length = I.formula.tokens.length ∧
        c.dBits.length = I.formula.tokens.length ∧
        c'.xBits.length = I.formula.tokens.length ∧
        c'.uBits.length = I.formula.tokens.length ∧
        c'.dBits.length = I.formula.tokens.length ∧
        tokStepOk
          (compLabelsAt I.proto I.comps c.stateIdxs) (compLabelsAt I.proto I.comps c'.stateIdxs)
          c.xBits c.uBits c.dBits c'.xBits c'.uBits c'.dBits
          (c.dBits.all fun b => !b) I.formula 0 = true := by
  simp only [checkCompProdStep, hinit, Bool.false_eq_true, ↓reduceIte,
    foldl_scanStep (compLabelsAt I.proto I.comps c.stateIdxs)
      (compLabelsAt I.proto I.comps c'.stateIdxs)
      c.xBits c.uBits c.dBits c'.xBits c'.uBits c'.dBits (c.dBits.all fun b => !b) I.formula,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.true_and, and_assoc]

theorem checkCompProdStep_target_isInit_false {I : CompMCInstance} {c c' : CompProdCfg}
    (h : checkCompProdStep I c c' = true) : c'.isInit = false := by
  cases hc : c.isInit
  · exact ((checkCompProdStep_nonInit_iff I c c' hc).mp h).1
  · exact ((checkCompProdStep_init_iff I c c' hc).mp h).2.1

/-! ### Exact Correspondence Between `List ℕ` State Tuples and `composeFin` -/

private lemma compStateValid_iff {P : FinProcess} {Qs : List FinProcess} {s : List ℕ} :
    compStateValid P Qs s = true ↔
      s.length = Qs.length + 1 ∧
        (∃ h0 : 0 < s.length, s[0] < P.labels.length) ∧
        ∀ (i : ℕ) (_hi : i < Qs.length) (hi' : i + 1 < s.length),
          s[i + 1] < Qs[i].labels.length := by
  simp only [compStateValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hlen, h0⟩, hrest⟩
    refine ⟨hlen, ⟨by omega, ?_⟩, fun i hi hi' => ?_⟩
    · cases s with
      | nil => simp at hlen
      | cons x xs => simpa using h0
    · have hmem : (Qs[i], s.tail[i]'(by simp [hlen]; omega)) ∈ Qs.zip s.tail := by
        rw [List.mem_iff_getElem]
        refine ⟨i, by simp [hlen]; omega, ?_⟩
        simp [List.getElem_zip]
      have hz := hrest _ hmem
      simp only at hz
      have htail : s.tail[i]'(by simp [hlen]; omega) = s[i + 1] := by
        cases s with
        | nil => simp at hlen
        | cons x xs => rfl
      rwa [htail] at hz
  · rintro ⟨hlen, ⟨hpos, h0⟩, hrest⟩
    refine ⟨⟨hlen, ?_⟩, ?_⟩
    · cases s with
      | nil => simp at hlen
      | cons x xs => simpa using h0
    · intro ⟨Q, sq⟩ hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨i, hi, heq⟩ := hmem
      have hiQ : i < Qs.length := by
        simp only [List.length_zip, hlen, List.length_tail] at hi
        omega
      rw [List.getElem_zip] at heq
      have hQ : Q = Qs[i] := (Prod.ext_iff.mp heq).1.symm
      have hsq : sq = s.tail[i]'(by simp [hlen]; omega) := (Prod.ext_iff.mp heq).2.symm
      subst hQ hsq
      have htail : s.tail[i]'(by simp [hlen]; omega) = s[i + 1]'(by omega) := by
        cases s with
        | nil => simp at hlen
        | cons x xs => rfl
      rw [htail]
      exact hrest i hiQ (by omega)

private lemma composeFin_outputs_and_ap_subset {PropVar Act : Type*} {S_P : Type}
    (P : Process PropVar Act S_P) :
    ∀ {n : ℕ} {S_Q : Fin n → Type} (Q : ∀ i : Fin n, Process PropVar Act (S_Q i))
      (hPO : ∀ i, Disjoint P.outputs (Q i).outputs)
      (hQQO : Pairwise fun i j ↦ Disjoint (Q i).outputs (Q j).outputs)
      (hPAP : ∀ i, Disjoint P.ap (Q i).ap)
      (hQQAP : Pairwise fun i j ↦ Disjoint (Q i).ap (Q j).ap),
      (composeFin P Q hPO hQQO hPAP hQQAP).outputs ⊆
        P.outputs ∪ ⋃ i : Fin n, (Q i).outputs ∧
      (composeFin P Q hPO hQQO hPAP hQQAP).ap ⊆
        P.ap ∪ ⋃ i : Fin n, (Q i).ap
  | 0, _, _, _, _, _, _ => by
    rw [composeFin_zero]
    exact ⟨Set.subset_union_left, Set.subset_union_left⟩
  | n + 1, _, Q, hPO, hQQO, hPAP, hQQAP => by
    let Qp : ∀ i : Fin n, Process PropVar Act _ := fun i => Q i.castSucc
    let hPOp : ∀ i : Fin n, Disjoint P.outputs (Qp i).outputs := fun i => hPO i.castSucc
    let hQQOp : Pairwise fun i j : Fin n => Disjoint (Qp i).outputs (Qp j).outputs :=
      fun _ _ hij => hQQO ((Fin.castSucc_injective n).ne hij)
    let hPAPp : ∀ i : Fin n, Disjoint P.ap (Qp i).ap := fun i => hPAP i.castSucc
    let hQQAPp : Pairwise fun i j : Fin n => Disjoint (Qp i).ap (Qp j).ap :=
      fun _ _ hij => hQQAP ((Fin.castSucc_injective n).ne hij)
    obtain ⟨ihO, ihAP⟩ := composeFin_outputs_and_ap_subset P Qp hPOp hQQOp hPAPp hQQAPp
    have hO_last : Disjoint (composeFin P Qp hPOp hQQOp hPAPp hQQAPp).outputs
        (Q (Fin.last n)).outputs := by
      rw [Set.disjoint_left]
      intro a ha hlast
      rcases ihO ha with hP | hU
      · exact Set.disjoint_left.mp (hPO (Fin.last n)) hP hlast
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
        exact Set.disjoint_left.mp (hQQO (Fin.castSucc_ne_last i)) hi hlast
    have hAP_last : Disjoint (composeFin P Qp hPOp hQQOp hPAPp hQQAPp).ap
        (Q (Fin.last n)).ap := by
      rw [Set.disjoint_left]
      intro p hp hlast
      rcases ihAP hp with hP | hU
      · exact Set.disjoint_left.mp (hPAP (Fin.last n)) hP hlast
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
        exact Set.disjoint_left.mp (hQQAP (Fin.castSucc_ne_last i)) hi hlast
    have hsucc := composeFin_succ P Q hPO hQQO hPAP hQQAP hO_last hAP_last
    rw [hsucc, Process.compose_outputs, Process.compose_ap]
    constructor
    · intro a ha
      rcases ha with hprev | hlast
      · rcases ihO hprev with hP | hU
        · exact Or.inl hP
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
          exact Or.inr (Set.mem_iUnion.mpr ⟨i.castSucc, hi⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨Fin.last n, hlast⟩)
    · intro p hp
      rcases hp with hprev | hlast
      · rcases ihAP hprev with hP | hU
        · exact Or.inl hP
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
          exact Or.inr (Set.mem_iUnion.mpr ⟨i.castSucc, hi⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨Fin.last n, hlast⟩)

private def prefixProc (inst : CompMCInstance) (h : inst.WellFormed) (k : ℕ)
    (hk : k ≤ inst.comps.length) :
    Process ℕ ℕ (ComposeState (Fin inst.proto.labels.length)
      (fun i : Fin k => Fin (inst.comps[i.val]'(by omega)).labels.length)) :=
  composeFin (inst.proto.toProcess h.proto_wf)
    (fun i : Fin k => (inst.comps[i.val]'(by omega)).toProcess (h.comp_wf ⟨i.val, by omega⟩))
    (fun i => CompMCInstance.disjoint_proto_comp h ⟨i.val, by omega⟩)
    (fun i j hij => @CompMCInstance.pairwise_disjoint_comp inst h ⟨i.val, by omega⟩
      ⟨j.val, by omega⟩ (fun heq => hij (Fin.ext (Fin.mk.inj heq))))
    (fun i => CompMCInstance.disjoint_proto_comp_ap h ⟨i.val, by omega⟩)
    (fun i j hij => @CompMCInstance.pairwise_disjoint_comp_ap inst h ⟨i.val, by omega⟩
      ⟨j.val, by omega⟩ (fun heq => hij (Fin.ext (Fin.mk.inj heq))))

private lemma prefixProc_length_eq (inst : CompMCInstance) (h : inst.WellFormed) :
    prefixProc inst h inst.comps.length le_rfl = inst.system h := by
  dsimp only [prefixProc, CompMCInstance.system]

private lemma prefixProc_zero (inst : CompMCInstance) (h : inst.WellFormed) :
    prefixProc inst h 0 (Nat.zero_le _) = inst.proto.toProcess h.proto_wf := by
  dsimp only [prefixProc]
  exact composeFin_zero _ _ _ _ _ _

private lemma prefixProc_succ (inst : CompMCInstance) (h : inst.WellFormed) (k : ℕ)
    (hk : k + 1 ≤ inst.comps.length) :
    ∃ (hO : Disjoint (prefixProc inst h k (Nat.le_of_succ_le hk)).outputs
          ((inst.comps[k]'(by omega)).toProcess (h.comp_wf ⟨k, by omega⟩)).outputs)
      (hAP : Disjoint (prefixProc inst h k (Nat.le_of_succ_le hk)).ap
          ((inst.comps[k]'(by omega)).toProcess (h.comp_wf ⟨k, by omega⟩)).ap),
      prefixProc inst h (k + 1) hk =
        (prefixProc inst h k (Nat.le_of_succ_le hk)).compose
          ((inst.comps[k]'(by omega)).toProcess (h.comp_wf ⟨k, by omega⟩)) hO hAP := by
  let Q : ∀ i : Fin (k + 1),
      Process ℕ ℕ (Fin (inst.comps[i.val]'(by omega)).labels.length) :=
    fun i => (inst.comps[i.val]'(by omega)).toProcess (h.comp_wf ⟨i.val, by omega⟩)
  let hPO : ∀ i, Disjoint (inst.proto.toProcess h.proto_wf).outputs (Q i).outputs :=
    fun i => CompMCInstance.disjoint_proto_comp h ⟨i.val, by omega⟩
  let hQQO : Pairwise fun i j => Disjoint (Q i).outputs (Q j).outputs :=
    fun i j hij => @CompMCInstance.pairwise_disjoint_comp inst h ⟨i.val, by omega⟩
      ⟨j.val, by omega⟩ fun heq => hij (Fin.ext (Fin.mk.inj heq))
  let hPAP : ∀ i, Disjoint (inst.proto.toProcess h.proto_wf).ap (Q i).ap :=
    fun i => CompMCInstance.disjoint_proto_comp_ap h ⟨i.val, by omega⟩
  let hQQAP : Pairwise fun i j => Disjoint (Q i).ap (Q j).ap :=
    fun i j hij => @CompMCInstance.pairwise_disjoint_comp_ap inst h ⟨i.val, by omega⟩
      ⟨j.val, by omega⟩ fun heq => hij (Fin.ext (Fin.mk.inj heq))
  obtain ⟨ihO, ihAP⟩ := composeFin_outputs_and_ap_subset (inst.proto.toProcess h.proto_wf)
    (fun i : Fin k => Q i.castSucc)
    (fun i => hPO i.castSucc)
    (fun _ _ hij => hQQO ((Fin.castSucc_injective k).ne hij))
    (fun i => hPAP i.castSucc)
    (fun _ _ hij => hQQAP ((Fin.castSucc_injective k).ne hij))
  have hO_last : Disjoint (prefixProc inst h k (Nat.le_of_succ_le hk)).outputs
      (Q (Fin.last k)).outputs := by
    rw [Set.disjoint_left]
    intro a ha hlast
    rcases ihO ha with hP | hU
    · exact Set.disjoint_left.mp (hPO (Fin.last k)) hP hlast
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
      exact Set.disjoint_left.mp (hQQO (Fin.castSucc_ne_last i)) hi hlast
  have hAP_last : Disjoint (prefixProc inst h k (Nat.le_of_succ_le hk)).ap
      (Q (Fin.last k)).ap := by
    rw [Set.disjoint_left]
    intro p hp hlast
    rcases ihAP hp with hP | hU
    · exact Set.disjoint_left.mp (hPAP (Fin.last k)) hP hlast
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
      exact Set.disjoint_left.mp (hQQAP (Fin.castSucc_ne_last i)) hi hlast
  exact ⟨hO_last, hAP_last,
    composeFin_succ (inst.proto.toProcess h.proto_wf) Q hPO hQQO hPAP hQQAP hO_last hAP_last⟩

private def prefixStateToList (P : FinProcess) (Qs : List FinProcess) :
    ∀ (k : ℕ) (_hk : k ≤ Qs.length),
      ComposeState (Fin P.labels.length)
        (fun i : Fin k => Fin (Qs[i.val]'(by omega)).labels.length) → List ℕ
  | 0, _, s => [s.val]
  | k + 1, hk, (u, v) => prefixStateToList P Qs k (by omega) u ++ [v.val]

private lemma prefixStateToList_length (P : FinProcess) (Qs : List FinProcess) :
    ∀ (k : ℕ) (hk : k ≤ Qs.length)
      (u : ComposeState (Fin P.labels.length)
        (fun i : Fin k => Fin (Qs[i.val]'(by omega)).labels.length)),
      (prefixStateToList P Qs k hk u).length = k + 1
  | 0, _, _ => rfl
  | k + 1, hk, (u, _) => by
    simp [prefixStateToList, prefixStateToList_length P Qs k (by omega) u]

private lemma prefixStateToList_init (inst : CompMCInstance) (h : inst.WellFormed) :
    ∀ (k : ℕ) (hk : k ≤ inst.comps.length),
      prefixStateToList inst.proto inst.comps k hk (prefixProc inst h k hk).init =
        compInitState inst.proto (inst.comps.take k)
  | 0, _ => by
    rw [prefixProc_zero, FinProcess.toProcess_init]
    rfl
  | k + 1, hk => by
    obtain ⟨hO, hAP, heq⟩ := prefixProc_succ inst h k hk
    have hinit : (prefixProc inst h (k + 1) hk).init =
        ((prefixProc inst h k (Nat.le_of_succ_le hk)).init,
          ((inst.comps[k]'(by omega)).toProcess (h.comp_wf ⟨k, by omega⟩)).init) := by
      rw [heq, Process.compose_init]
    rw [hinit, prefixStateToList, prefixStateToList_init inst h k (Nat.le_of_succ_le hk)]
    rw [FinProcess.toProcess_init, compInitState, compInitState, List.take_add_one,
      List.getElem?_eq_getElem (by omega), Option.toList_some, List.map_append, List.map_singleton,
      List.cons_append]

private lemma prefixStateToList_valid (P : FinProcess) (Qs : List FinProcess) :
    ∀ (k : ℕ) (hk : k ≤ Qs.length)
      (u : ComposeState (Fin P.labels.length)
        (fun i : Fin k => Fin (Qs[i.val]'(by omega)).labels.length)),
      compStateValid P (Qs.take k) (prefixStateToList P Qs k hk u) = true
  | 0, _, u => by
    simp [compStateValid, prefixStateToList, u.isLt]
  | k + 1, hk, (u, v) => by
    have ih := compStateValid_iff.mp (prefixStateToList_valid P Qs k (by omega) u)
    rw [compStateValid_iff]
    let s := prefixStateToList P Qs k (by omega) u
    have hslen : s.length = k + 1 := prefixStateToList_length P Qs k (by omega) u
    have hslen' : (prefixStateToList P Qs k (by omega) u).length = k + 1 := hslen
    have htake : (Qs.take (k + 1)).length = k + 1 := List.length_take_of_le hk
    refine ⟨?_, ⟨?_, ?_⟩, fun i hi hi' => ?_⟩
    · simp only [prefixStateToList, List.length_append, List.length_singleton, htake]
      exact congrArg (· + 1) hslen
    · simp [prefixStateToList]
    · simp only [prefixStateToList]
      rw [List.getElem_append_left (by omega)]
      exact ih.2.1.2
    · rw [List.length_take_of_le hk] at hi
      rw [List.getElem_take]
      by_cases hik : i < k
      · simp only [prefixStateToList]
        rw [List.getElem_append_left (by omega)]
        have hi' : i < (Qs.take k).length := by rw [List.length_take_of_le (by omega)]; exact hik
        simpa [List.getElem_take] using ih.2.2 i hi' (by omega)
      · have hieq : i = k := by omega
        subst hieq
        simp only [prefixStateToList]
        rw [List.getElem_append_right (by omega)]
        simp [hslen']

private def listToPrefixState (P : FinProcess) (Qs : List FinProcess) :
    ∀ (k : ℕ) (hk : k ≤ Qs.length) (s : List ℕ),
      compStateValid P (Qs.take k) s = true →
      ComposeState (Fin P.labels.length)
        (fun i : Fin k => Fin (Qs[i.val]'(by omega)).labels.length)
  | 0, _, s, hs =>
    ⟨s[0]'(by have := (compStateValid_iff.mp hs).1; omega), (compStateValid_iff.mp hs).2.1.2⟩
  | k + 1, hk, s, hs =>
    have hs_iff := compStateValid_iff.mp hs
    have htake : (Qs.take (k + 1)).length = k + 1 := List.length_take_of_le hk
    have hslen : s.length = k + 2 := by omega
    have hs_prev : compStateValid P (Qs.take k) s.dropLast = true := by
      rw [compStateValid_iff]
      have hdl : s.dropLast.length = k + 1 := by simp [hslen]
      have htk : (Qs.take k).length = k := List.length_take_of_le (by omega)
      refine ⟨by omega, ⟨by omega, ?_⟩, fun i hi hi' => ?_⟩
      · rw [List.getElem_dropLast]
        exact hs_iff.2.1.2
      · rw [List.getElem_dropLast, List.getElem_take]
        have hi'' : i < (Qs.take (k + 1)).length := by omega
        simpa [List.getElem_take] using hs_iff.2.2 i hi'' (by omega)
    have hlast : s[k + 1]'(by omega) < (Qs[k]'(by omega)).labels.length := by
      have hk' : k < (Qs.take (k + 1)).length := by omega
      simpa [List.getElem_take] using hs_iff.2.2 k hk' (by omega)
    (listToPrefixState P Qs k (by omega) s.dropLast hs_prev, ⟨s[k + 1]'(by omega), hlast⟩)

private lemma prefixStateToList_listToPrefixState (P : FinProcess) (Qs : List FinProcess) :
    ∀ (k : ℕ) (hk : k ≤ Qs.length) (s : List ℕ) (hs : compStateValid P (Qs.take k) s = true),
      prefixStateToList P Qs k hk (listToPrefixState P Qs k hk s hs) = s
  | 0, _, s, hs => by
    have hslen : s.length = 1 := (compStateValid_iff.mp hs).1
    cases s with
    | nil => simp at hslen
    | cons a l =>
      simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hslen
      subst hslen
      rfl
  | k + 1, hk, s, hs => by
    have hs_iff := compStateValid_iff.mp hs
    have htake : (Qs.take (k + 1)).length = k + 1 := List.length_take_of_le hk
    have hslen : s.length = k + 2 := by omega
    simp only [listToPrefixState, prefixStateToList]
    rw [prefixStateToList_listToPrefixState]
    have hne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : s[k + 1]'(by omega) = s.getLast hne := by
      rw [List.getLast_eq_getElem hne]
      congr 1; omega
    rw [hlast]
    exact List.dropLast_append_getLast hne

private lemma listToPrefixState_prefixStateToList (P : FinProcess) (Qs : List FinProcess) :
    ∀ (k : ℕ) (hk : k ≤ Qs.length)
      (u : ComposeState (Fin P.labels.length)
        (fun i : Fin k => Fin (Qs[i.val]'(by omega)).labels.length))
      (hs : compStateValid P (Qs.take k) (prefixStateToList P Qs k hk u) = true),
      listToPrefixState P Qs k hk (prefixStateToList P Qs k hk u) hs = u
  | 0, _, u, _ => Fin.ext rfl
  | k + 1, hk, (u, v), hs => by
    simp only [listToPrefixState, prefixStateToList]
    have hslen : (prefixStateToList P Qs k (by omega) u).length = k + 1 :=
      prefixStateToList_length P Qs k (by omega) u
    apply Prod.ext
    · have hdl : (prefixStateToList P Qs k (by omega) u ++ [v.val]).dropLast =
          prefixStateToList P Qs k (by omega) u := by simp
      have ih := listToPrefixState_prefixStateToList P Qs k (by omega) u
        (prefixStateToList_valid P Qs k (by omega) u)
      simpa only [hdl] using ih
    · apply Fin.ext
      have hlt : k + 1 < (prefixStateToList P Qs k (by omega) u ++ [v.val]).length := by
        simp [hslen]
      change (prefixStateToList P Qs k (by omega) u ++ [v.val])[k + 1]'hlt = v.val
      rw [List.getElem_append_right (by omega)]
      simp [hslen]

private lemma mem_compLabelsAt_iff (inst : CompMCInstance) (h : inst.WellFormed) :
    ∀ (k : ℕ) (hk : k ≤ inst.comps.length)
      (u : ComposeState (Fin inst.proto.labels.length)
        (fun i : Fin k => Fin (inst.comps[i.val]'(by omega)).labels.length))
      (p : ℕ),
      p ∈ compLabelsAt inst.proto (inst.comps.take k)
          (prefixStateToList inst.proto inst.comps k hk u) ↔
        p ∈ (prefixProc inst h k hk).label u
  | 0, _, u, p => by
    simp only [compLabelsAt, prefixStateToList, List.take_zero, List.headD_cons, List.tail_cons,
      List.zip_nil_left, List.flatMap_nil, List.append_nil, prefixProc_zero]
    let u₀ : Fin inst.proto.labels.length := u
    change p ∈ inst.proto.labels.getD u₀.val [] ↔
      p ∈ (inst.proto.toProcess h.proto_wf).label u₀
    rw [FinProcess.toProcess_label, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ u₀.isLt]
    rfl
  | k + 1, hk, (u, v), p => by
    obtain ⟨hO, hAP, heq⟩ := prefixProc_succ inst h k hk
    rw [heq, Process.compose_label, Set.mem_union,
      ← mem_compLabelsAt_iff inst h k (Nat.le_of_succ_le hk) u p]
    let s := prefixStateToList inst.proto inst.comps k (Nat.le_of_succ_le hk) u
    have hslen : s.length = k + 1 :=
      prefixStateToList_length inst.proto inst.comps k (Nat.le_of_succ_le hk) u
    obtain ⟨_, _, hs_eq⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < s.length))
    have hhead : (s ++ [v.val]).headD 0 = s.headD 0 := by rw [hs_eq]; rfl
    have htail : (s ++ [v.val]).tail = s.tail ++ [v.val] := by rw [hs_eq]; rfl
    have htake : inst.comps.take (k + 1) = inst.comps.take k ++ [inst.comps[k]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    have hlen_zip : (inst.comps.take k).length = s.tail.length := by
      rw [List.length_take_of_le (by omega), List.length_tail, hslen, Nat.add_sub_cancel]
    have hzip : (inst.comps.take (k + 1)).zip (s ++ [v.val]).tail =
        (inst.comps.take k).zip s.tail ++ [(inst.comps[k]'(by omega), v.val)] := by
      rw [htake, htail, List.zip_append hlen_zip, List.zip_cons_cons, List.zip_nil_right]
    simp only [prefixStateToList, compLabelsAt]
    change p ∈ inst.proto.labels.getD ((s ++ [v.val]).headD 0) [] ++
        (((inst.comps.take (k + 1)).zip (s ++ [v.val]).tail).flatMap
          fun q => q.1.labels.getD q.2 []) ↔
      p ∈ compLabelsAt inst.proto (inst.comps.take k) s ∨
        p ∈ ((inst.comps[k]'(by omega)).toProcess (h.comp_wf ⟨k, by omega⟩)).label v
    have hget : (inst.comps[k]'(by omega), v.val).1.labels.getD
        (inst.comps[k]'(by omega), v.val).2 [] =
        (inst.comps[k]'(by omega)).labels[v.val]'v.isLt :=
      List.getD_eq_getElem _ _ v.isLt
    rw [hhead, hzip, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
      List.mem_append, FinProcess.toProcess_label, Set.mem_ofPred_eq, hget]
    rfl

private lemma hasNoneTr_iff (R : FinProcess) (s s' : ℕ) :
    hasNoneTr R s s' = true ↔ (s, none, s') ∈ R.transitions := by
  simp only [hasNoneTr, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨⟨a, α, b⟩, hmem, ⟨ha, hα⟩, hb⟩
    subst ha hα hb
    exact hmem
  · intro hmem
    exact ⟨(s, none, s'), hmem, ⟨rfl, rfl⟩, rfl⟩

private lemma hasSomeTr_iff (R : FinProcess) (s a s' : ℕ) :
    hasSomeTr R s a s' = true ↔ (s, some a, s') ∈ R.transitions := by
  simp only [hasSomeTr, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, α, y⟩, hmem, ⟨hx, hα⟩, hy⟩
    subst hx hα hy
    exact hmem
  · intro hmem
    exact ⟨(s, some a, s'), hmem, ⟨rfl, rfl⟩, rfl⟩

private lemma tauFold_spec (inst : CompMCInstance) (h : inst.WellFormed) :
    ∀ (k : ℕ) (hk : k ≤ inst.comps.length)
      (u u' : ComposeState (Fin inst.proto.labels.length)
        (fun i : Fin k => Fin (inst.comps[i.val]'(by omega)).labels.length)),
      let s := prefixStateToList inst.proto inst.comps k hk u
      let s' := prefixStateToList inst.proto inst.comps k hk u'
      let res := ((inst.comps.take k).zip (s.tail.zip s'.tail)).foldl compTauFoldStep
        (hasNoneTr inst.proto (s.headD 0) (s'.headD 0), decide (s'.headD 0 = s.headD 0))
      (res.1 = true ↔ (prefixProc inst h k hk).Tr u none u') ∧
        (res.2 = true ↔ u' = u)
  | 0, _, u, u' => by
    simp only [prefixStateToList, List.take_zero, List.headD_cons, List.tail_cons,
      List.zip_nil_right, List.foldl_nil, prefixProc_zero, hasNoneTr_iff]
    let u₀ : Fin inst.proto.labels.length := u
    let u₀' : Fin inst.proto.labels.length := u'
    change ((u₀.val, none, u₀'.val) ∈ inst.proto.transitions ↔
        (inst.proto.toProcess h.proto_wf).Tr u₀ none u₀') ∧
      (decide (u₀'.val = u₀.val) = true ↔ u₀' = u₀)
    rw [FinProcess.toProcess_tr_iff, decide_eq_true_eq]
    exact ⟨Iff.rfl, Fin.ext_iff.symm⟩
  | k + 1, hk, (u₁, v₁), (u₂, v₂) => by
    obtain ⟨hO, hAP, heq⟩ := prefixProc_succ inst h k hk
    have ih := tauFold_spec inst h k (Nat.le_of_succ_le hk) u₁ u₂
    dsimp only at ih
    let s := prefixStateToList inst.proto inst.comps k (Nat.le_of_succ_le hk) u₁
    let s' := prefixStateToList inst.proto inst.comps k (Nat.le_of_succ_le hk) u₂
    have hslen : s.length = k + 1 :=
      prefixStateToList_length inst.proto inst.comps k (Nat.le_of_succ_le hk) u₁
    have hs'len : s'.length = k + 1 :=
      prefixStateToList_length inst.proto inst.comps k (Nat.le_of_succ_le hk) u₂
    obtain ⟨_, _, hs_eq⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < s.length))
    obtain ⟨_, _, hs'_eq⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < s'.length))
    have hhead : (s ++ [v₁.val]).headD 0 = s.headD 0 := by rw [hs_eq]; rfl
    have hhead' : (s' ++ [v₂.val]).headD 0 = s'.headD 0 := by rw [hs'_eq]; rfl
    have htail : (s ++ [v₁.val]).tail = s.tail ++ [v₁.val] := by rw [hs_eq]; rfl
    have htail' : (s' ++ [v₂.val]).tail = s'.tail ++ [v₂.val] := by rw [hs'_eq]; rfl
    have hlen_tails : s.tail.length = s'.tail.length := by simp [hslen, hs'len]
    have hlen_zip : (inst.comps.take k).length = (s.tail.zip s'.tail).length := by
      rw [List.length_take_of_le (by omega), List.length_zip, List.length_tail, List.length_tail,
        hslen, hs'len]
      omega
    have htake : inst.comps.take (k + 1) =
        inst.comps.take k ++ [inst.comps[k]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    have hzip : (inst.comps.take (k + 1)).zip ((s ++ [v₁.val]).tail.zip (s' ++ [v₂.val]).tail) =
        (inst.comps.take k).zip (s.tail.zip s'.tail) ++
          [(inst.comps[k]'(by omega), (v₁.val, v₂.val))] := by
      rw [htake, htail, htail', List.zip_append hlen_tails, List.zip_cons_cons, List.zip_nil_right,
        List.zip_append hlen_zip, List.zip_cons_cons, List.zip_nil_right]
    dsimp only [prefixStateToList]
    rw [hhead, hhead', hzip, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [compTauFoldStep]
    rw [heq, Process.compose_tr_iff, Process.composeTr_iff]
    have hq_tau : hasNoneTr (inst.comps[k]'(by omega)) v₁.val v₂.val = true ↔
        ((inst.comps[k]'(by omega)).toProcess (h.comp_wf ⟨k, by omega⟩)).Tr v₁ none v₂ := by
      rw [hasNoneTr_iff, FinProcess.toProcess_tr_iff]
    constructor
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [ih.1, ih.2, hq_tau]
      constructor
      · rintro (⟨hp, hv⟩ | ⟨hu, hq⟩)
        · exact Or.inl ⟨hp, Fin.ext hv, fun _ hc => by cases hc⟩
        · exact Or.inr (Or.inl ⟨hq, hu, fun _ hc => by cases hc⟩)
      · rintro (⟨hp, hv, _⟩ | ⟨hq, hu, _⟩ | ⟨a, ha, _⟩)
        · exact Or.inl ⟨hp, congrArg Fin.val hv⟩
        · exact Or.inr ⟨hu, hq⟩
        · cases ha
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [ih.2]
      exact ⟨fun ⟨hu, hv⟩ => Prod.ext hu (Fin.ext hv), fun hp => by
        rcases Prod.ext_iff.mp hp with ⟨hu, hv⟩
        exact ⟨hu, congrArg Fin.val hv⟩⟩

private lemma visFold_spec (inst : CompMCInstance) (h : inst.WellFormed) (a : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ inst.comps.length)
      (u u' : ComposeState (Fin inst.proto.labels.length)
        (fun i : Fin k => Fin (inst.comps[i.val]'(by omega)).labels.length)),
      let s := prefixStateToList inst.proto inst.comps k hk u
      let s' := prefixStateToList inst.proto inst.comps k hk u'
      let res := ((inst.comps.take k).zip (s.tail.zip s'.tail)).foldl (compVisFoldStep a)
        ((hasSomeTr inst.proto (s.headD 0) a (s'.headD 0), decide (s'.headD 0 = s.headD 0)),
          (inst.proto.inputs.contains a, inst.proto.outputs.contains a))
      (res.1.1 = true ↔ (prefixProc inst h k hk).Tr u (some a) u') ∧
        (res.1.2 = true ↔ u' = u) ∧
        (res.2.1 = true ↔ a ∈ (prefixProc inst h k hk).inputs) ∧
        (res.2.2 = true ↔ a ∈ (prefixProc inst h k hk).outputs)
  | 0, _, u, u' => by
    simp only [prefixStateToList, List.take_zero, List.headD_cons, List.tail_cons,
      List.zip_nil_right, List.foldl_nil, prefixProc_zero, hasSomeTr_iff,
      List.contains_iff_mem]
    let u₀ : Fin inst.proto.labels.length := u
    let u₀' : Fin inst.proto.labels.length := u'
    change ((u₀.val, some a, u₀'.val) ∈ inst.proto.transitions ↔
        (inst.proto.toProcess h.proto_wf).Tr u₀ (some a) u₀') ∧
      (decide (u₀'.val = u₀.val) = true ↔ u₀' = u₀) ∧
      (a ∈ inst.proto.inputs ↔ a ∈ (inst.proto.toProcess h.proto_wf).inputs) ∧
      (a ∈ inst.proto.outputs ↔ a ∈ (inst.proto.toProcess h.proto_wf).outputs)
    rw [FinProcess.toProcess_tr_iff, FinProcess.toProcess_inputs, FinProcess.toProcess_outputs,
      decide_eq_true_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact ⟨Iff.rfl, Fin.ext_iff.symm, Iff.rfl, Iff.rfl⟩
  | k + 1, hk, (u₁, v₁), (u₂, v₂) => by
    obtain ⟨hO, hAP, heq⟩ := prefixProc_succ inst h k hk
    have ih := visFold_spec inst h a k (Nat.le_of_succ_le hk) u₁ u₂
    dsimp only at ih
    let s := prefixStateToList inst.proto inst.comps k (Nat.le_of_succ_le hk) u₁
    let s' := prefixStateToList inst.proto inst.comps k (Nat.le_of_succ_le hk) u₂
    have hslen : s.length = k + 1 :=
      prefixStateToList_length inst.proto inst.comps k (Nat.le_of_succ_le hk) u₁
    have hs'len : s'.length = k + 1 :=
      prefixStateToList_length inst.proto inst.comps k (Nat.le_of_succ_le hk) u₂
    obtain ⟨_, _, hs_eq⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < s.length))
    obtain ⟨_, _, hs'_eq⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < s'.length))
    have hhead : (s ++ [v₁.val]).headD 0 = s.headD 0 := by rw [hs_eq]; rfl
    have hhead' : (s' ++ [v₂.val]).headD 0 = s'.headD 0 := by rw [hs'_eq]; rfl
    have htail : (s ++ [v₁.val]).tail = s.tail ++ [v₁.val] := by rw [hs_eq]; rfl
    have htail' : (s' ++ [v₂.val]).tail = s'.tail ++ [v₂.val] := by rw [hs'_eq]; rfl
    have hlen_tails : s.tail.length = s'.tail.length := by simp [hslen, hs'len]
    have hlen_zip : (inst.comps.take k).length = (s.tail.zip s'.tail).length := by
      rw [List.length_take_of_le (by omega), List.length_zip, List.length_tail, List.length_tail,
        hslen, hs'len]
      omega
    have htake : inst.comps.take (k + 1) =
        inst.comps.take k ++ [inst.comps[k]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    have hzip : (inst.comps.take (k + 1)).zip ((s ++ [v₁.val]).tail.zip (s' ++ [v₂.val]).tail) =
        (inst.comps.take k).zip (s.tail.zip s'.tail) ++
          [(inst.comps[k]'(by omega), (v₁.val, v₂.val))] := by
      rw [htake, htail, htail', List.zip_append hlen_tails, List.zip_cons_cons, List.zip_nil_right,
        List.zip_append hlen_zip, List.zip_cons_cons, List.zip_nil_right]
    dsimp only [prefixStateToList]
    rw [hhead, hhead', hzip, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [compVisFoldStep]
    rw [heq]
    have hq_tr : hasSomeTr (inst.comps[k]'(by omega)) v₁.val a v₂.val = true ↔
        ((inst.comps[k]'(by omega)).toProcess (h.comp_wf ⟨k, by omega⟩)).Tr v₁ (some a) v₂ := by
      rw [hasSomeTr_iff, FinProcess.toProcess_tr_iff]
    have hq_in : (inst.comps[k]'(by omega)).inputs.contains a = true ↔
        a ∈ ((inst.comps[k]'(by omega)).toProcess (h.comp_wf ⟨k, by omega⟩)).inputs := by
      rw [List.contains_iff_mem, FinProcess.toProcess_inputs, Set.mem_ofPred_eq]
    have hq_out : (inst.comps[k]'(by omega)).outputs.contains a = true ↔
        a ∈ ((inst.comps[k]'(by omega)).toProcess (h.comp_wf ⟨k, by omega⟩)).outputs := by
      rw [List.contains_iff_mem, FinProcess.toProcess_outputs, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Process.compose_tr_iff, Process.composeTr_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
        decide_eq_true_eq]
      rw [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2, hq_tr, hq_in, hq_out]
      constructor
      · rintro ((⟨⟨hp, hv⟩, hnot⟩ | ⟨⟨hq, hu⟩, hnot⟩) | ⟨⟨hp, hq⟩, hsync⟩)
        · refine Or.inl ⟨hp, Fin.ext hv, fun a' ha' => ?_⟩
          cases ha'
          simp only [ne_eq, Bool.or_eq_true, hq_in, hq_out] at hnot
          exact hnot
        · refine Or.inr (Or.inl ⟨hq, hu, fun a' ha' => ?_⟩)
          cases ha'
          simp only [s, s', ne_eq, Bool.or_eq_true, ih.2.2.1, ih.2.2.2] at hnot
          exact hnot
        · exact Or.inr (Or.inr ⟨a, rfl, hsync, hp, hq⟩)
      · rintro (⟨hp, hv, hnot⟩ | ⟨hq, hu, hnot⟩ | ⟨a', ha', hsync, hp, hq⟩)
        · left; left
          refine ⟨⟨hp, congrArg Fin.val hv⟩, ?_⟩
          simp only [ne_eq, Bool.or_eq_true, hq_in, hq_out]
          exact fun hor => hnot a rfl hor
        · left; right
          refine ⟨⟨hq, hu⟩, ?_⟩
          simp only [s, s', ne_eq, Bool.or_eq_true, ih.2.2.1, ih.2.2.2]
          exact fun hor => hnot a rfl hor
        · cases ha'
          exact Or.inr ⟨⟨hp, hq⟩, hsync⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [ih.2.1]
      exact ⟨fun ⟨hu, hv⟩ => Prod.ext hu (Fin.ext hv), fun hp => by
        rcases Prod.ext_iff.mp hp with ⟨hu, hv⟩
        exact ⟨hu, congrArg Fin.val hv⟩⟩
    · rw [Process.compose_inputs, Set.mem_sdiff, Set.mem_union, Set.mem_union]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.or_eq_true]
      rw [ih.2.2.1, ih.2.2.2, hq_in, hq_out]
    · rw [Process.compose_outputs, Set.mem_union]
      simp only [Bool.or_eq_true]
      rw [ih.2.2.2, hq_out]

private lemma prefixProc_vis_action_mem_compAllActions (inst : CompMCInstance)
    (h : inst.WellFormed) :
    ∀ (k : ℕ) (hk : k ≤ inst.comps.length)
      {u u' : ComposeState (Fin inst.proto.labels.length)
        (fun i : Fin k => Fin (inst.comps[i.val]'(by omega)).labels.length)} {a : ℕ},
      (prefixProc inst h k hk).Tr u (some a) u' →
      a ∈ compAllActions inst.proto inst.comps
  | 0, _, u, u', a, htr => by
    rw [prefixProc_zero] at htr
    let u₀ : Fin inst.proto.labels.length := u
    let u₀' : Fin inst.proto.labels.length := u'
    change (inst.proto.toProcess h.proto_wf).Tr u₀ (some a) u₀' at htr
    rw [FinProcess.toProcess_tr_iff] at htr
    simp only [compAllActions, List.flatMap_cons, List.mem_append, List.mem_flatMap,
      Option.mem_toList]
    exact Or.inl ⟨(u₀.val, some a, u₀'.val), htr, rfl⟩
  | k + 1, hk, (u₁, v₁), (u₂, v₂), a, htr => by
    obtain ⟨hO, hAP, heq⟩ := prefixProc_succ inst h k hk
    rw [heq, Process.compose_tr_iff, Process.composeTr_iff] at htr
    rcases htr with ⟨hp, _, _⟩ | ⟨hq, _, _⟩ | ⟨a', ha', _, hp, _⟩
    · exact prefixProc_vis_action_mem_compAllActions inst h k (Nat.le_of_succ_le hk) hp
    · rw [FinProcess.toProcess_tr_iff] at hq
      simp only [compAllActions, List.flatMap_cons, List.mem_append, List.mem_flatMap,
        Option.mem_toList]
      exact Or.inr ⟨inst.comps[k]'(by omega), List.getElem_mem (by omega),
        (v₁.val, some a, v₂.val), hq, rfl⟩
    · cases ha'
      exact prefixProc_vis_action_mem_compAllActions inst h k (Nat.le_of_succ_le hk) hp

private lemma compHasUnlabelledStep_iff (inst : CompMCInstance) (h : inst.WellFormed)
    (u u' : ComposeState (Fin inst.proto.labels.length)
      (fun i : Fin inst.comps.length => Fin inst.comps[i.val].labels.length)) :
    compHasUnlabelledStep inst.proto inst.comps
        (prefixStateToList inst.proto inst.comps inst.comps.length le_rfl u)
        (prefixStateToList inst.proto inst.comps inst.comps.length le_rfl u') = true ↔
      ∃ α, (inst.system h).Tr u α u' := by
  rw [← prefixProc_length_eq inst h]
  have htau := (tauFold_spec inst h inst.comps.length le_rfl u u').1
  have hvis : ∀ a, compHasVisStepAt inst.proto inst.comps
      (prefixStateToList inst.proto inst.comps inst.comps.length le_rfl u)
      (prefixStateToList inst.proto inst.comps inst.comps.length le_rfl u') a = true ↔
      (prefixProc inst h inst.comps.length le_rfl).Tr u (some a) u' := fun a => by
    simpa [compHasVisStepAt] using (visFold_spec inst h a inst.comps.length le_rfl u u').1
  simp only [compHasUnlabelledStep, compHasTauStep, Bool.or_eq_true, List.any_eq_true,
    List.take_length] at htau ⊢
  constructor
  · rintro (ht | ⟨a, _, ha⟩)
    · exact ⟨none, htau.mp ht⟩
    · exact ⟨some a, (hvis a).mp ha⟩
  · rintro ⟨α, htr⟩
    cases α with
    | none => exact Or.inl (htau.mpr htr)
    | some a =>
      exact Or.inr ⟨a, prefixProc_vis_action_mem_compAllActions inst h _ le_rfl htr,
        (hvis a).mpr htr⟩

/-! ### Lasso Characterization for `CompMCViolation` -/

/-- **Lasso Characterization of Variable-Arity Composition LTL Model-Checking Violation**:
`I ∈ CompMCViolation` iff `I` is well-formed and `checkCompProdStep I` admits an accepting lasso
from `compInitCfg`. -/
theorem mem_compMCViolation_iff_lasso (I : CompMCInstance) :
    I ∈ CompMCViolation ↔
      I.WellFormed ∧
        ∃ c : CompProdCfg,
          compIsAcceptCfg I c = true ∧
          Relation.ReflTransGen (fun a b => checkCompProdStep I a b = true) compInitCfg c ∧
          Relation.TransGen (fun a b => checkCompProdStep I a b = true) c c := by
  classical
  constructor
  · rintro ⟨hWF, hnot⟩
    refine ⟨hWF, ?_⟩
    rw [Process.models_iff] at hnot
    push Not at hnot
    obtain ⟨ss, αs, hrun, hnotMod⟩ := hnot
    have hsys : prefixProc I hWF I.comps.length le_rfl = I.system hWF :=
      prefixProc_length_eq I hWF
    let w : ωSequence (Set ℕ) := (I.system hWF).labelTrace ss
    let sList : ℕ → List ℕ := fun i =>
      prefixStateToList I.proto I.comps I.comps.length le_rfl (ss i)
    have hL : ∀ i p, (compLabelsAt I.proto I.comps (sList i)).contains p = true ↔ p ∈ w i := by
      intro i p
      rw [Process.labelTrace_apply, ← hsys, List.contains_iff_mem]
      simpa only [List.take_length] using
        mem_compLabelsAt_iff I hWF I.comps.length le_rfl (ss i) p
    let cfg : ℕ → CompProdCfg := fun i =>
      ⟨false, sList i, mkXBits w i I.formula, mkUBits w i I.formula, mkDBitsSeq w I.formula i⟩
    have hsVal : ∀ i, compStateValid I.proto I.comps (sList i) = true := fun i => by
      simpa only [List.take_length] using
        prefixStateToList_valid I.proto I.comps I.comps.length le_rfl (ss i)
    have h0 : checkCompProdStep I compInitCfg (cfg 0) = true := by
      rw [checkCompProdStep_init_iff I compInitCfg (cfg 0) rfl]
      have hss0 : sList 0 = compInitState I.proto I.comps := by
        dsimp only [sList]
        rw [hrun.init_eq, ← hsys]
        simpa only [List.take_length] using
          prefixStateToList_init I hWF I.comps.length le_rfl
      refine ⟨rfl, rfl, hss0, hsVal 0, length_mkXBits w 0 I.formula, length_mkUBits w 0 I.formula,
        length_mkDBitsSeq w I.formula 0, ?_, ?_, ?_⟩
      · change ((List.replicate I.formula.tokens.length false).all fun b => !b) = true
        simp
      · simpa [cfg] using tokCanonOk_mkBits w 0 I.formula [] [] [] [] rfl
      · have hev := tokEval_mkBits w (compLabelsAt I.proto I.comps (sList 0)) 0 (hL 0)
          I.formula [] [] [] [] rfl
        simp only [cfg, List.nil_append, List.append_nil, List.length_nil] at hev ⊢
        rw [hev]
        rw [LTLFormula.modelsWord_iff] at hnotMod
        exact decide_eq_false hnotMod
    have hstep : ∀ i, checkCompProdStep I (cfg i) (cfg (i + 1)) = true := by
      intro i
      rw [checkCompProdStep_nonInit_iff I (cfg i) (cfg (i + 1)) rfl]
      refine ⟨rfl, hsVal i, hsVal (i + 1), ?_,
        length_mkXBits w i I.formula, length_mkUBits w i I.formula,
        length_mkDBitsSeq w I.formula i,
        length_mkXBits w (i + 1) I.formula, length_mkUBits w (i + 1) I.formula,
        length_mkDBitsSeq w I.formula (i + 1), ?_⟩
      · rw [compHasUnlabelledStep_iff I hWF (ss i) (ss (i + 1))]
        exact ⟨αs i, hrun.tr i⟩
      · have htk := tokStepOk_mkBits w
          (compLabelsAt I.proto I.comps (sList i))
          (compLabelsAt I.proto I.comps (sList (i + 1))) i
          (hL i) (hL (i + 1)) (mkDBitsSeq w I.formula i)
          ((mkDBitsSeq w I.formula i).all fun b => !b)
          I.formula [] [] [] [] [] [] [] [] [] [] rfl rfl rfl rfl
          (debtValid_mkDBitsSeq w I.formula i)
        simp only [cfg, List.nil_append, List.append_nil, List.length_nil] at htk ⊢
        exact htk
    let S := { c : CompProdCfg |
      c.isInit = false ∧ compStateValid I.proto I.comps c.stateIdxs = true ∧
        c.xBits.length = I.formula.tokens.length ∧
        c.uBits.length = I.formula.tokens.length ∧
        c.dBits.length = I.formula.tokens.length }
    have hS_fin : S.Finite := by
      let f : ComposeState (Fin I.proto.labels.length)
            (fun i : Fin I.comps.length => Fin I.comps[i.val].labels.length) ×
          (Fin I.formula.tokens.length → Bool) × (Fin I.formula.tokens.length → Bool) ×
          (Fin I.formula.tokens.length → Bool) → CompProdCfg :=
        fun ⟨u, x, u', d⟩ =>
          ⟨false, prefixStateToList I.proto I.comps I.comps.length le_rfl u,
            List.ofFn x, List.ofFn u', List.ofFn d⟩
      refine (Set.finite_range f).subset fun c hc => ?_
      rcases hc with ⟨hi, hs, hx, hu, hd⟩
      let hs' : compStateValid I.proto (I.comps.take I.comps.length) c.stateIdxs = true := by
        simpa only [List.take_length] using hs
      refine ⟨⟨listToPrefixState I.proto I.comps I.comps.length le_rfl c.stateIdxs hs',
        fun j => c.xBits[j.val]'(by omega),
        fun j => c.uBits[j.val]'(by omega),
        fun j => c.dBits[j.val]'(by omega)⟩, ?_⟩
      cases c
      simp only [f, CompProdCfg.mk.injEq]
      refine ⟨hi.symm,
        prefixStateToList_listToPrefixState I.proto I.comps I.comps.length le_rfl _ hs',
        ?_, ?_, ?_⟩ <;>
        exact List.ext_getElem (by simp [*]) (fun _ _ _ => by simp)
    have hacc_inf : ∀ n, ∃ k ≥ n, compIsAcceptCfg I (cfg k) = true := by
      intro n
      obtain ⟨k, hk, hemp⟩ := mkDBitsSeq_inf_empty w I.formula n
      refine ⟨k, hk, (compIsAcceptCfg_eq_true_iff I (cfg k)).mpr ?_⟩
      exact ⟨rfl, hsVal k, length_mkXBits w k I.formula, length_mkUBits w k I.formula,
        length_mkDBitsSeq w I.formula k, hemp⟩
    let accSet : Set ℕ := { k | compIsAcceptCfg I (cfg k) = true }
    have hacc_infinite : accSet.Infinite := Set.infinite_of_forall_exists_gt fun n => by
      obtain ⟨k, hk, hka⟩ := hacc_inf (n + 1)
      exact ⟨k, hka, by omega⟩
    have hmaps : Set.MapsTo cfg accSet S := fun k _ =>
      ⟨rfl, hsVal k, length_mkXBits w k I.formula, length_mkUBits w k I.formula,
        length_mkDBitsSeq w I.formula k⟩
    have hnotInj : ¬ Set.InjOn cfg accSet := fun hinj =>
      hacc_infinite
        (Set.Finite.of_finite_image (hS_fin.subset (Set.image_subset_iff.mpr hmaps)) hinj)
    rw [Set.InjOn] at hnotInj
    push Not at hnotInj
    obtain ⟨i, hi, j, hj, heq, hne⟩ := hnotInj
    have hab : ∃ a b, a < b ∧ cfg a = cfg b ∧ compIsAcceptCfg I (cfg a) = true := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨i, j, hlt, heq, hi⟩
      · exact ⟨j, i, hgt, heq.symm, hj⟩
    obtain ⟨a, b, hlt, heq, ha_acc⟩ := hab
    have hreach : ∀ m,
        Relation.ReflTransGen (fun u v => checkCompProdStep I u v = true) compInitCfg (cfg m) := by
      intro m
      induction m with
      | zero => exact Relation.ReflTransGen.single h0
      | succ m ihm => exact ihm.tail (hstep m)
    have htrans : ∀ m t, t ≥ 1 →
        Relation.TransGen (fun u v => checkCompProdStep I u v = true) (cfg m) (cfg (m + t)) := by
      intro m t ht
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
      clear ht
      induction t' with
      | zero => exact Relation.TransGen.single (hstep m)
      | succ t' iht =>
        rw [show m + (1 + (t' + 1)) = m + (1 + t') + 1 by omega]
        exact iht.tail (hstep (m + (1 + t')))
    refine ⟨cfg a, ha_acc, hreach a, ?_⟩
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hlt
    have htg := htrans a (t + 1) (by omega)
    rw [show a + (t + 1) = b by omega, ← heq] at htg
    exact htg
  · rintro ⟨hWF, c, hacc, hreach, hcyc⟩
    refine ⟨hWF, ?_⟩
    have hc_nonInit : c.isInit = false :=
      ((compIsAcceptCfg_eq_true_iff I c).mp hacc).1
    rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨c₀, hinit_c₀, hc₀_c⟩
    · have : compInitCfg.isInit = c.isInit := congrArg CompProdCfg.isInit heq
      rw [hc_nonInit] at this
      exact absurd this (by decide)
    · obtain ⟨stem, hstem_len, hstem_head, hstem_last, hstem_step⟩ := list_of_reflTransGen hc₀_c
      obtain ⟨cyc, hcyc_len, hcyc_head, hcyc_step⟩ := cycle_of_transGen hcyc
      let pref := stem.dropLast
      let seq : ℕ → CompProdCfg := fun i =>
        if hi : i < pref.length then pref[i]
        else cyc[(i - pref.length) % cyc.length]'(Nat.mod_lt _ (by omega))
      have hstem0 : stem[0]'(by omega) = c₀ := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hstem_head
        exact Option.some.inj hstem_head
      have hstemLast : stem[stem.length - 1]'(by omega) = c := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hstem_last
        exact Option.some.inj hstem_last
      have hcyc0 : cyc[0]'(by omega) = c := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hcyc_head
        exact Option.some.inj hcyc_head
      have hpref_len : pref.length = stem.length - 1 := by
        simp [pref, List.length_dropLast]
      have hseq0 : seq 0 = c₀ := by
        dsimp only [seq]
        by_cases h0 : 0 < pref.length
        · simp only [h0, dite_true, pref, List.getElem_dropLast, hstem0]
        · have hlen1 : stem.length = 1 := by omega
          simp only [h0, dite_false, Nat.zero_sub, Nat.zero_mod, hcyc0]
          have h1 := hstemLast
          simp only [hlen1, Nat.sub_self] at h1
          exact h1.symm.trans hstem0
      have hseq_step : ∀ i, checkCompProdStep I (seq i) (seq (i + 1)) = true := by
        intro i
        dsimp only [seq]
        by_cases h1 : i + 1 < pref.length
        · have h0 : i < pref.length := by omega
          simp only [h0, h1, dite_true, pref, List.getElem_dropLast]
          exact hstem_step i (by omega)
        · by_cases h0 : i < pref.length
          · have heq : i + 1 = pref.length := by omega
            have hseq_i : (if hi : i < pref.length then pref[i]
                else cyc[(i - pref.length) % cyc.length]'(Nat.mod_lt _ (by omega))) =
                stem[i]'(by omega) := by
              simp only [h0, dite_true, pref, List.getElem_dropLast]
            have hseq_i1 : (if hi : i + 1 < pref.length then pref[i + 1]
                else cyc[(i + 1 - pref.length) % cyc.length]'(Nat.mod_lt _ (by omega))) =
                stem[stem.length - 1]'(by omega) := by
              rw [dite_eq_right (fun h => absurd h h1)]
              simp only [heq, Nat.sub_self, Nat.zero_mod, hcyc0, ← hstemLast]
            rw [hseq_i, hseq_i1]
            have hst := hstem_step i (by omega)
            have hidx : i + 1 = stem.length - 1 := by omega
            simpa [hidx] using hst
          · simp only [h0, h1, dite_false]
            have hmod : (i + 1 - pref.length) % cyc.length =
                ((i - pref.length) % cyc.length + 1) % cyc.length := by
              rw [show i + 1 - pref.length = (i - pref.length) + 1 by omega]
              simp [Nat.add_mod]
            simpa only [hmod] using
              hcyc_step ((i - pref.length) % cyc.length) (Nat.mod_lt _ (by omega))
      have hseq_nonInit : ∀ i, (seq i).isInit = false := by
        intro i
        cases i with
        | zero =>
          rw [hseq0]
          exact checkCompProdStep_target_isInit_false hinit_c₀
        | succ i =>
          exact checkCompProdStep_target_isInit_false (hseq_step i)
      have hseq_step_info : ∀ i,
          compStateValid I.proto I.comps (seq i).stateIdxs = true ∧
            compStateValid I.proto I.comps (seq (i + 1)).stateIdxs = true ∧
            compHasUnlabelledStep I.proto I.comps (seq i).stateIdxs (seq (i + 1)).stateIdxs = true ∧
            tokStepOk
              (compLabelsAt I.proto I.comps (seq i).stateIdxs)
              (compLabelsAt I.proto I.comps (seq (i + 1)).stateIdxs)
              (seq i).xBits (seq i).uBits (seq i).dBits
              (seq (i + 1)).xBits (seq (i + 1)).uBits (seq (i + 1)).dBits
              ((seq i).dBits.all fun b => !b) I.formula 0 = true := by
        intro i
        have h := (checkCompProdStep_nonInit_iff I (seq i) (seq (i + 1)) (hseq_nonInit i)).mp
          (hseq_step i)
        exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
      have hinf_empty : ∀ n, ∃ k ≥ n, ((seq k).dBits.all fun b => !b) = true := by
        intro n
        have hc_empty : (c.dBits.all fun b => !b) = true :=
          ((compIsAcceptCfg_eq_true_iff I c).mp hacc).2.2.2.2.2
        let q := (n + cyc.length) / cyc.length + 1
        let k := pref.length + q * cyc.length
        refine ⟨k, ?_, ?_⟩
        · have : n < q * cyc.length := by
            have hdiv := Nat.lt_mul_div_succ (n + cyc.length) (by omega : 0 < cyc.length)
            have h1 : q * cyc.length = ((n + cyc.length) / cyc.length + 1) * cyc.length := rfl
            rw [h1, Nat.mul_comm]
            omega
          omega
        · have hk : ¬ k < pref.length := by omega
          have hmod : (k - pref.length) % cyc.length = 0 := by
            rw [Nat.add_sub_cancel_left, Nat.mul_mod_left]
          have hseqk : seq k = c := by
            dsimp only [seq]
            simp only [hk, dite_false, hmod, hcyc0]
          rw [hseqk]
          exact hc_empty
      have hsys : prefixProc I hWF I.comps.length le_rfl = I.system hWF :=
        prefixProc_length_eq I hWF
      let ss : ωSequence (ComposeState (Fin I.proto.labels.length)
          (fun i : Fin I.comps.length => Fin I.comps[i.val].labels.length)) :=
        ⟨fun i => listToPrefixState I.proto I.comps I.comps.length le_rfl (seq i).stateIdxs
          (by simpa only [List.take_length] using (hseq_step_info i).1)⟩
      have hss_list : ∀ i,
          prefixStateToList I.proto I.comps I.comps.length le_rfl (ss i) = (seq i).stateIdxs :=
        fun i => prefixStateToList_listToPrefixState I.proto I.comps I.comps.length le_rfl _ _
      have htr_ex : ∀ i, ∃ α, (I.system hWF).Tr (ss i) α (ss (i + 1)) := fun i => by
        rw [← compHasUnlabelledStep_iff I hWF (ss i) (ss (i + 1)), hss_list i, hss_list (i + 1)]
        exact (hseq_step_info i).2.2.1
      let αs : ωSequence (Option ℕ) := ⟨fun i => (htr_ex i).choose⟩
      have hrun : (I.system hWF).Run ss αs := by
        refine Process.Run.mk ?_ fun i => (htr_ex i).choose_spec
        have hinit0 : (seq 0).stateIdxs = compInitState I.proto I.comps := by
          rw [hseq0]
          exact ((checkCompProdStep_init_iff I compInitCfg c₀ rfl).mp hinit_c₀).2.2.1
        have hlist_eq : prefixStateToList I.proto I.comps I.comps.length le_rfl (ss 0) =
            prefixStateToList I.proto I.comps I.comps.length le_rfl (I.system hWF).init := by
          rw [hss_list 0, hinit0, ← hsys]
          exact (by simpa only [List.take_length] using
            (prefixStateToList_init I hWF I.comps.length le_rfl).symm)
        have h1 := listToPrefixState_prefixStateToList I.proto I.comps I.comps.length le_rfl (ss 0)
          (prefixStateToList_valid I.proto I.comps I.comps.length le_rfl (ss 0))
        have h2 := listToPrefixState_prefixStateToList I.proto I.comps I.comps.length le_rfl
          (I.system hWF).init
          (prefixStateToList_valid I.proto I.comps I.comps.length le_rfl (I.system hWF).init)
        calc ss 0
            = listToPrefixState I.proto I.comps I.comps.length le_rfl _ _ := h1.symm
          _ = listToPrefixState I.proto I.comps I.comps.length le_rfl _ _ := by
                congr 1
          _ = (I.system hWF).init := h2
      rw [Process.models_iff]
      intro hmod
      have hsat0 := (LTLFormula.modelsWord_iff _ _).mp (hmod ss αs hrun)
      have htrace_eq : (I.system hWF).labelTrace ss =
          ⟨fun k => { p | p ∈ compLabelsAt I.proto I.comps (seq k).stateIdxs }⟩ := by
        ext k p
        rw [Process.labelTrace_apply, ← hsys]
        have hmem := mem_compLabelsAt_iff I hWF I.comps.length le_rfl (ss k) p
        rw [List.take_length, hss_list k] at hmem
        exact hmem.symm
      rw [htrace_eq] at hsat0
      have hev_iff := tokEval_eq_true_iff_sat
        (fun k => compLabelsAt I.proto I.comps (seq k).stateIdxs)
        (fun k => (seq k).xBits) (fun k => (seq k).uBits) (fun k => (seq k).dBits)
        hinf_empty I.formula 0 (fun i => (hseq_step_info i).2.2.2) 0
      have hev0_true := hev_iff.mpr hsat0
      have hev0_false :=
        ((checkCompProdStep_init_iff I compInitCfg c₀ rfl).mp hinit_c₀).2.2.2.2.2.2.2.2.2
      rw [hseq0, hev0_false] at hev0_true
      exact absurd hev0_true (by decide)

/-! ### Linear Bit-Length Bounds on `CompProdCfg` -/

/-- Bit-length budget for `encCompProdCfg` as a linear function of `(encCompMC I).length`. -/
@[expose] def compCfgBudget (I : CompMCInstance) : ℕ :=
  7 * (encCompMC I).length + 7

private lemma length_labels_le_encFinProcess (R : FinProcess) :
    R.labels.length ≤ (encFinProcess R).length := by
  have h1 : R.labels.length ≤ (encList (encList encNat) R.labels).length :=
    length_le_length_encList (encList encNat) R.labels
  exact h1.trans (encFinProcess_labels_length_le R)

private lemma length_encCompMC_parts (I : CompMCInstance) :
    (encFinProcess I.proto).length + (encList encFinProcess I.comps).length +
        I.formula.tokens.length ≤
      (encCompMC I).length := by
  have htok := length_tokens_le_encLTL I.formula
  rw [encCompMC_apply]
  simp only [encCompMCFields, length_encPair]
  omega

private lemma length_encList_encUnary_stateValid {P : FinProcess} {Qs : List FinProcess}
    {s : List ℕ} (hs : compStateValid P Qs s = true) :
    (encList encUnary s).length ≤
      2 * (encFinProcess P).length + 1 + (encList encFinProcess Qs).length := by
  rw [compStateValid_iff] at hs; rcases hs with ⟨hlen, ⟨_, h0⟩, hrest⟩
  cases s with
  | nil => simp at hlen
  | cons s0 sr =>
    have hP : s0 < P.labels.length := by simpa only [List.getElem_cons_zero] using h0
    have hP_le := length_labels_le_encFinProcess P
    have hsr_len : sr.length = Qs.length := by simpa using hlen
    have hrest' : ∀ (i : ℕ) (_hi : i < Qs.length),
        sr[i]'(by omega) < Qs[i].labels.length := fun i hi => hrest i hi (by simp; omega)
    have hsum : ∀ (L1 : List FinProcess) (L2 : List ℕ) (_h : L2.length = L1.length),
        (∀ (i : ℕ) (_hi : i < L1.length), L2[i]'(by omega) < L1[i].labels.length) →
        (encList encUnary L2).length ≤ (encList encFinProcess L1).length := by
      intro L1
      induction L1 with
      | nil => intro L2 hlen2 _; cases L2 with | nil => simp | cons _ _ => simp at hlen2
      | cons Q Qt ih =>
        intro L2 hlen2 hb2
        cases L2 with
        | nil => simp at hlen2
        | cons x xs =>
          have hx : x < Q.labels.length := by
            have hb0 := hb2 0 (by simp); simp only [List.getElem_cons_zero] at hb0; exact hb0
          have hx_le := length_labels_le_encFinProcess Q
          have hxs_le := ih xs (by simpa using hlen2) fun i hi => by
            simpa only [List.getElem_cons_succ] using hb2 (i + 1) (Nat.succ_lt_succ hi)
          simp only [length_encList, List.map_cons, List.sum_cons, encUnary_apply,
            List.length_replicate] at hxs_le ⊢
          omega
    have hsr_le := hsum Qs sr hsr_len hrest'
    simp only [length_encList, List.map_cons, List.sum_cons, encUnary_apply,
      List.length_replicate] at hP hsr_le ⊢
    omega

/-- The canonical initial configuration fits within `compCfgBudget I`. -/
theorem length_encCompProdCfg_initCfg_le (I : CompMCInstance) :
    (encCompProdCfg compInitCfg).length ≤ compCfgBudget I := by
  have hdef : compCfgBudget I = 7 * (encCompMC I).length + 7 := rfl
  rw [hdef]
  simp only [encCompProdCfg_apply, encCompProdCfgFields, compInitCfg, length_encPair,
    encBool_apply, encList_nil, encBits_apply, List.length_singleton, List.length_nil]
  omega

/-- Any configuration with valid `stateIdxs` and token-length bit vectors fits within
`compCfgBudget I`. -/
theorem length_encCompProdCfg_le_of_bounds {I : CompMCInstance} {c : CompProdCfg}
    (hs : compStateValid I.proto I.comps c.stateIdxs = true)
    (hx : c.xBits.length = I.formula.tokens.length)
    (hu : c.uBits.length = I.formula.tokens.length)
    (hd : c.dBits.length = I.formula.tokens.length) :
    (encCompProdCfg c).length ≤ compCfgBudget I := by
  have hs_le := length_encList_encUnary_stateValid hs
  have hparts := length_encCompMC_parts I
  have hst_le : (encList encUnary c.stateIdxs).length ≤ (encCompMC I).length := by
    rw [encCompMC_apply]
    simp only [encCompMCFields, length_encPair] at hs_le ⊢
    omega
  rw [compCfgBudget, encCompProdCfg_apply]
  simp only [encCompProdCfgFields, length_encPair, encBool_apply, encBits_apply,
    List.length_singleton, hx, hu, hd] at hparts ⊢
  omega

/-- Any configuration appearing as source or target of `checkCompProdStep` fits within
`compCfgBudget I`. -/
theorem length_encCompProdCfg_le_of_step {I : CompMCInstance} {c c' : CompProdCfg}
    (h : checkCompProdStep I c c' = true) :
    (encCompProdCfg c).length ≤ compCfgBudget I ∧
      (encCompProdCfg c').length ≤ compCfgBudget I := by
  cases hc : c.isInit
  · obtain ⟨_, hs, hs', _, hx, hu, hd, hx', hu', hd', _⟩ :=
      (checkCompProdStep_nonInit_iff I c c' hc).mp h
    exact ⟨length_encCompProdCfg_le_of_bounds hs hx hu hd,
      length_encCompProdCfg_le_of_bounds hs' hx' hu' hd'⟩
  · obtain ⟨rfl, _, _, hs', hx', hu', hd', _, _, _⟩ :=
      (checkCompProdStep_init_iff I c c' hc).mp h
    exact ⟨length_encCompProdCfg_initCfg_le I,
      length_encCompProdCfg_le_of_bounds hs' hx' hu' hd'⟩

/-- Every configuration reachable from `compInitCfg` fits within `compCfgBudget I`. -/
theorem length_encCompProdCfg_le_of_reachable {I : CompMCInstance} {c : CompProdCfg}
    (hr : Relation.ReflTransGen (fun a b => checkCompProdStep I a b = true) compInitCfg c) :
    (encCompProdCfg c).length ≤ compCfgBudget I := by
  induction hr with
  | refl => exact length_encCompProdCfg_initCfg_le I
  | @tail _ _ _ hstep _ => exact (length_encCompProdCfg_le_of_step hstep).2


end Papers.arxiv_2605_01721
