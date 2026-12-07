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

public import Papers.arxiv_2605_01721.CompModelCheckPSPACE
public import CslibFrontier.Computability.Complexity.Reduction
import Papers.arxiv_2605_01721.LTLModelCheckHardness
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# PSPACE Membership of Tofu Model Checking (`main.tex:469-474, 496-502`)

This module proves genuine Turing-machine `Cslib.Complexity.PSPACE` membership for variable-arity
multi-gadget Tofu model checking `P ∥ G₀ ∥ ⋯ ∥ G_j ⊨ φ` (`TofuModelCheckValid`,
`main.tex:469-474, 496-502`), via polynomial-time reduction to `CompMCValid`
(`CompModelCheckPSPACE`) and `LTLModelCheckValid` (`LTLModelCheckHardness`), as well as for the
binary `(P, G, φ)` specialization (`TofuBinaryModelCheckValid`, `main.tex:473`) via the explicit
quadratic-size parallel composition `composeFinProcess` and reduction to `LTLModelCheckValid`
(`ModelCheckPSPACE`).

## Main definitions

* `Papers.arxiv_2605_01721.TofuMCInstance`, `Papers.arxiv_2605_01721.encTofuMC`:
  variable-arity Tofu model-checking instance `(P, [G₀, …, G_j], φ)` and its bit-string encoding.
* `Papers.arxiv_2605_01721.TofuModelCheckValid`: variable-arity Tofu model-checking language
  `{ (P, [G₀, …, G_j], φ) | WellFormed ∧ (P ∥ G₀ ∥ ⋯ ∥ G_j) ⊨ φ }`.
* `Papers.arxiv_2605_01721.TofuBinaryMCInstance`,
  `Papers.arxiv_2605_01721.composeFinProcess`,
  `Papers.arxiv_2605_01721.TofuBinaryModelCheckValid`: binary `(P, G, φ)` specialization.

## Main results

* `Papers.arxiv_2605_01721.tofuModelCheck_polyTimeReducible_compMC`: polynomial-time
  reduction from `TofuModelCheckValid` to `CompMCValid`.
* `Papers.arxiv_2605_01721.tofuModelCheck_mem_PSPACE`:
  `TofuModelCheckValid ∈ PSPACE encTofuMC` (Remark, `main.tex:469-474, 496-502`).
* `Papers.arxiv_2605_01721.tofuModelCheck_polyTimeReducible_ltlModelCheck`: polynomial-time
  reduction from `TofuModelCheckValid` to `LTLModelCheckValid`.
* `Papers.arxiv_2605_01721.tofuBinaryModelCheck_mem_PSPACE` and
  `Papers.arxiv_2605_01721.tofuModelCheck_singleton_iff_binary`: binary specialization and
  singleton equivalence.
-/

public section

namespace Papers.arxiv_2605_01721

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: Variable-Arity Multi-Gadget Tofu Model Checking (`main.tex:469-474, 496-502`) -/

/-- Explicit variable-arity Tofu model-checking instance `(P, [G₀, …, G_j], φ)` asking whether
`P ∥ G₀ ∥ ⋯ ∥ G_j ⊨ φ`, where `[G₀, …, G_j]` is a list of synthesized fault gadgets
(`main.tex:469-474, 496-502`). -/
@[ext]
structure TofuMCInstance where
  /-- Protocol process `P`. -/
  proto : FinProcess
  /-- Synthesized fault gadgets `[G₀, …, G_j]`. -/
  gadgets : List FinProcess
  /-- LTL correctness specification `φ`. -/
  formula : LTLFormula ℕ
  deriving DecidableEq, Repr

/-- Standard bit-string encoding of a variable-arity `TofuMCInstance`. -/
enc_structure encTofuMC : TofuMCInstance where
  proto : encFinProcess,
  gadgets : (encList encFinProcess),
  formula : encLTL

/-- View a `TofuMCInstance` directly as a `CompMCInstance`. -/
@[expose] def TofuMCInstance.toCompMC (inst : TofuMCInstance) : CompMCInstance :=
  ⟨inst.proto, inst.gadgets, inst.formula⟩

/-- Structural well-formedness of a variable-arity `TofuMCInstance`: `P` and each `Gᵢ` are
well-formed, and outputs and atomic propositions are pairwise disjoint across `P` and
`G₀, …, G_j` (`def:composition`). -/
@[expose] def TofuMCInstance.WellFormed (inst : TofuMCInstance) : Prop :=
  inst.toCompMC.WellFormed

/-- Computable Boolean checker for `TofuMCInstance.WellFormed`. -/
@[expose] def TofuMCInstance.checkWellFormed (inst : TofuMCInstance) : Bool :=
  inst.toCompMC.checkWellFormed

/-- Exact correctness of `TofuMCInstance.checkWellFormed`. -/
theorem TofuMCInstance.checkWellFormed_eq_true_iff (inst : TofuMCInstance) :
    inst.checkWellFormed = true ↔ inst.WellFormed :=
  CompMCInstance.checkWellFormed_eq_true_iff inst.toCompMC

/-- Protocol well-formedness extracted from `TofuMCInstance.WellFormed`. -/
theorem TofuMCInstance.WellFormed.proto_wf {inst : TofuMCInstance} (h : inst.WellFormed) :
    inst.proto.WellFormed :=
  CompMCInstance.WellFormed.proto_wf h

/-- Gadget well-formedness extracted from `TofuMCInstance.WellFormed`. -/
theorem TofuMCInstance.WellFormed.gadget_wf {inst : TofuMCInstance} (h : inst.WellFormed)
    (i : Fin inst.gadgets.length) : inst.gadgets[i.val].WellFormed :=
  CompMCInstance.WellFormed.comp_wf h i

/-- Output disjointness between protocol and each gadget in a well-formed `TofuMCInstance`. -/
theorem TofuMCInstance.disjoint_outputs {inst : TofuMCInstance} (h : inst.WellFormed)
    (i : Fin inst.gadgets.length) :
    Disjoint (inst.proto.toProcess h.proto_wf).outputs
      (inst.gadgets[i.val].toProcess (h.gadget_wf i)).outputs :=
  CompMCInstance.disjoint_proto_comp h i

/-- Atomic proposition disjointness between protocol and each gadget in a well-formed
`TofuMCInstance`. -/
theorem TofuMCInstance.disjoint_ap {inst : TofuMCInstance} (h : inst.WellFormed)
    (i : Fin inst.gadgets.length) :
    Disjoint (inst.proto.toProcess h.proto_wf).ap
      (inst.gadgets[i.val].toProcess (h.gadget_wf i)).ap :=
  CompMCInstance.disjoint_proto_comp_ap h i

/-- Composite system `P ∥ G₀ ∥ ⋯ ∥ G_j` of a well-formed `TofuMCInstance`. -/
def TofuMCInstance.system (inst : TofuMCInstance) (h : inst.WellFormed) :
    Process ℕ ℕ (ComposeState (Fin inst.proto.labels.length)
      (fun i : Fin inst.gadgets.length => Fin inst.gadgets[i.val].labels.length)) :=
  inst.toCompMC.system h

/-- Unfolding equation for `TofuMCInstance.system`. -/
theorem TofuMCInstance.system_eq (inst : TofuMCInstance) (h : inst.WellFormed) :
    inst.system h = inst.toCompMC.system h := by rfl

/-- The variable-arity Tofu model-checking problem (`main.tex:469-474, 496-502`):
given `(P, [G₀, …, G_j], φ)`, does `P ∥ G₀ ∥ ⋯ ∥ G_j ⊨ φ`? -/
@[expose] def TofuModelCheckValid : Set TofuMCInstance :=
  { inst | ∃ h : inst.WellFormed, (inst.system h).Models inst.formula }

/-- Membership characterization of `TofuModelCheckValid`. -/
theorem mem_tofuModelCheckValid_iff (inst : TofuMCInstance) :
    inst ∈ TofuModelCheckValid ↔
      ∃ h : inst.WellFormed, (inst.system h).Models inst.formula := by rfl

/-- **Polynomial-Time Reduction of Variable-Arity Tofu Model Checking to `CompMCValid`**. -/
theorem tofuModelCheck_polyTimeReducible_compMC :
    PolyTimeReducible encTofuMC encCompMC TofuModelCheckValid CompMCValid := by
  refine ⟨TofuMCInstance.toCompMC, ?_, fun _ => Iff.rfl⟩
  exact encCompMC_mk_polyTime
    (encTofuMC_proto_polyTime ComputableInPolyTime.id')
    (encTofuMC_gadgets_polyTime ComputableInPolyTime.id')
    (encTofuMC_formula_polyTime ComputableInPolyTime.id')

/-- **Remark (`main.tex:469-474, 496-502`, Tofu Model Checking Complexity)**: checking
`P ∥ Gadget(Q₀) ∥ ⋯ ∥ Gadget(Q_j) ⊨ φ` for any finite-state protocol `P` and variable-arity
list of fault gadgets `[G₀, …, G_j]` reduces in polynomial time to `CompMCValid` and therefore
belongs to `PSPACE` (`Cslib.Complexity.PSPACE encTofuMC`). -/
theorem tofuModelCheck_mem_PSPACE :
    TofuModelCheckValid ∈ PSPACE encTofuMC :=
  PolyTimeReducible.mem_PSPACE tofuModelCheck_polyTimeReducible_compMC compMCValid_mem_PSPACE

/-- **Polynomial-Time Reduction of Variable-Arity Tofu Model Checking to `LTLModelCheckValid`**:
since `TofuModelCheckValid ∈ PSPACE` (`tofuModelCheck_mem_PSPACE`) and `LTLModelCheckValid` is
`PSPACE`-hard (`ltlModelCheckValid_pspaceHard`), `TofuModelCheckValid` reduces in polynomial time
to `LTLModelCheckValid`. -/
theorem tofuModelCheck_polyTimeReducible_ltlModelCheck :
    PolyTimeReducible encTofuMC encMCInstance TofuModelCheckValid LTLModelCheckValid :=
  ltlModelCheckValid_pspaceHard encTofuMC TofuModelCheckValid tofuModelCheck_mem_PSPACE

/-! ### Part 2: Binary `(P, G, φ)` Specialization (`main.tex:473`) -/

/-- Explicit binary Tofu model-checking instance `(P, G, φ)` asking whether `P ∥ G ⊨ φ`
(`main.tex:473, 496-502`). -/
@[ext]
structure TofuBinaryMCInstance where
  /-- Protocol process `P`. -/
  proto : FinProcess
  /-- Single fault gadget process `G` (e.g., `D_ℓ(c)`, `R_ℓ(c)`, or `O_ℓ(c)`). -/
  gadget : FinProcess
  /-- LTL correctness specification `φ`. -/
  formula : LTLFormula ℕ
  deriving DecidableEq, Repr

/-- Standard bit-string encoding of a binary Tofu model-checking instance `(P, G, φ)`. -/
enc_structure encTofuBinaryMC : TofuBinaryMCInstance where
  proto : encFinProcess,
  gadget : encFinProcess,
  formula : encLTL

/-- Well-formedness of a binary Tofu model-checking instance: both `P` and `G` are well-formed,
their output sets are disjoint, and their atomic proposition sets are disjoint
(`def:composition`). -/
@[expose] def TofuBinaryMCInstance.WellFormed (inst : TofuBinaryMCInstance) : Prop :=
  inst.proto.WellFormed ∧
    inst.gadget.WellFormed ∧
    (∀ a ∈ inst.proto.outputs, a ∉ inst.gadget.outputs) ∧
    (∀ L₁ ∈ inst.proto.labels, ∀ L₂ ∈ inst.gadget.labels, ∀ p ∈ L₁, p ∉ L₂)

/-- Computable Boolean checker for `TofuBinaryMCInstance.WellFormed`. -/
@[expose] def TofuBinaryMCInstance.checkWellFormed (inst : TofuBinaryMCInstance) : Bool :=
  inst.proto.checkWellFormed &&
    inst.gadget.checkWellFormed &&
    (inst.proto.outputs.all fun a => !inst.gadget.outputs.contains a) &&
    (inst.proto.labels.all fun L₁ =>
      inst.gadget.labels.all fun L₂ =>
        L₁.all fun p => !L₂.contains p)

/-- Exact correctness of `TofuBinaryMCInstance.checkWellFormed`. -/
theorem TofuBinaryMCInstance.checkWellFormed_eq_true_iff (inst : TofuBinaryMCInstance) :
    inst.checkWellFormed = true ↔ inst.WellFormed := by
  simp only [checkWellFormed, WellFormed, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    List.all_eq_true, FinProcess.checkWellFormed_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨hP, hG⟩, hO⟩, hAP⟩
    exact ⟨hP, hG,
      fun a ha hm => hO a ha (List.contains_iff_mem.mpr hm),
      fun L₁ h₁ L₂ h₂ p hp hm => hAP L₁ h₁ L₂ h₂ p hp (List.contains_iff_mem.mpr hm)⟩
  · rintro ⟨hP, hG, hO, hAP⟩
    exact ⟨⟨⟨hP, hG⟩,
      fun a ha hm => hO a ha (List.contains_iff_mem.mp hm)⟩,
      fun L₁ h₁ L₂ h₂ p hp hm => hAP L₁ h₁ L₂ h₂ p hp (List.contains_iff_mem.mp hm)⟩

/-- Protocol well-formedness extracted from `TofuBinaryMCInstance.WellFormed`. -/
theorem TofuBinaryMCInstance.WellFormed.proto_wf {inst : TofuBinaryMCInstance}
    (h : inst.WellFormed) : inst.proto.WellFormed :=
  h.1

/-- Gadget well-formedness extracted from `TofuBinaryMCInstance.WellFormed`. -/
theorem TofuBinaryMCInstance.WellFormed.gadget_wf {inst : TofuBinaryMCInstance}
    (h : inst.WellFormed) : inst.gadget.WellFormed :=
  h.2.1

/-- Output disjointness of the semantic processes of a well-formed `TofuBinaryMCInstance`. -/
theorem TofuBinaryMCInstance.disjoint_outputs {inst : TofuBinaryMCInstance}
    (h : inst.WellFormed) :
    Disjoint (inst.proto.toProcess h.proto_wf).outputs
      (inst.gadget.toProcess h.gadget_wf).outputs := by
  rw [Set.disjoint_left]
  intro a ha hmem
  rw [FinProcess.toProcess_outputs] at ha hmem
  exact h.2.2.1 a ha hmem

/-- Atomic proposition disjointness of the semantic processes of a well-formed
`TofuBinaryMCInstance`. -/
theorem TofuBinaryMCInstance.disjoint_ap {inst : TofuBinaryMCInstance} (h : inst.WellFormed) :
    Disjoint (inst.proto.toProcess h.proto_wf).ap (inst.gadget.toProcess h.gadget_wf).ap := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [FinProcess.toProcess_ap] at hp₁ hp₂
  rcases hp₁ with ⟨L₁, h₁, hmem₁⟩
  rcases hp₂ with ⟨L₂, h₂, hmem₂⟩
  exact h.2.2.2 L₁ h₁ L₂ h₂ p hmem₁ hmem₂

private def composeFinLeftTr (P G : FinProcess) : List (ℕ × Option ℕ × ℕ) :=
  (P.transitions.filter fun t =>
    t.2.1.elim true fun a => !(G.inputs.contains a || G.outputs.contains a)).flatMap fun t =>
    (List.range G.labels.length).map fun sg =>
      (t.1 * G.labels.length + sg, t.2.1, t.2.2 * G.labels.length + sg)

private def composeFinRightTr (P G : FinProcess) : List (ℕ × Option ℕ × ℕ) :=
  (G.transitions.filter fun t =>
    t.2.1.elim true fun a => !(P.inputs.contains a || P.outputs.contains a)).flatMap fun t =>
    (List.range P.labels.length).map fun sp =>
      (sp * G.labels.length + t.1, t.2.1, sp * G.labels.length + t.2.2)

private def syncTrPair (P G : FinProcess) (tp tg : ℕ × Option ℕ × ℕ) (a b : ℕ) :
    List (ℕ × Option ℕ × ℕ) :=
  if decide (a = b) &&
      ((P.outputs.contains a && G.inputs.contains a) ||
       (G.outputs.contains a && P.inputs.contains a)) then
    [(tp.1 * G.labels.length + tg.1, some a, tp.2.2 * G.labels.length + tg.2.2)]
  else []

private def syncTrMatch (P G : FinProcess) (tp tg : ℕ × Option ℕ × ℕ) :
    List (ℕ × Option ℕ × ℕ) :=
  tp.2.1.elim [] fun a => tg.2.1.elim [] fun b => syncTrPair P G tp tg a b

private def composeFinSyncTr (P G : FinProcess) : List (ℕ × Option ℕ × ℕ) :=
  P.transitions.flatMap fun tp => G.transitions.flatMap fun tg => syncTrMatch P G tp tg

/-- Explicit quadratic-size parallel composition `composeFinProcess P G` faithfully implementing
asynchronous parallel composition `P ∥ G` (`def:composition`) on states
`sp * G.labels.length + sg`. -/
def composeFinProcess (P G : FinProcess) : FinProcess where
  init := P.init * G.labels.length + G.init
  inputs := (P.inputs ++ G.inputs).filter fun a => !(P.outputs.contains a || G.outputs.contains a)
  outputs := P.outputs ++ G.outputs
  labels := P.labels.flatMap fun lp => G.labels.map fun lg => lp ++ lg
  transitions := composeFinLeftTr P G ++ composeFinRightTr P G ++ composeFinSyncTr P G

/-- The binary Tofu model-checking problem: given `(P, G, φ)`, does `P ∥ G ⊨ φ`? -/
@[expose] def TofuBinaryModelCheckValid : Set TofuBinaryMCInstance :=
  { inst | ∃ h : inst.WellFormed,
      ((inst.proto.toProcess h.proto_wf).compose (inst.gadget.toProcess h.gadget_wf)
        (TofuBinaryMCInstance.disjoint_outputs h)
        (TofuBinaryMCInstance.disjoint_ap h)).Models inst.formula }

/-- Membership characterization of `TofuBinaryModelCheckValid`. -/
theorem mem_tofuBinaryModelCheckValid_iff (inst : TofuBinaryMCInstance) :
    inst ∈ TofuBinaryModelCheckValid ↔
      ∃ h : inst.WellFormed,
        ((inst.proto.toProcess h.proto_wf).compose (inst.gadget.toProcess h.gadget_wf)
          (TofuBinaryMCInstance.disjoint_outputs h)
          (TofuBinaryMCInstance.disjoint_ap h)).Models inst.formula := by rfl

private lemma mul_add_lt {a b m k : ℕ} (ha : a < m) (hb : b < k) : a * k + b < m * k := by
  calc a * k + b < a * k + k := Nat.add_lt_add_left hb _
    _ = (a + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ m * k := Nat.mul_le_mul_right k ha

private lemma length_labels_composeFinProcess (P G : FinProcess) :
    (composeFinProcess P G).labels.length = P.labels.length * G.labels.length := by
  simp only [composeFinProcess, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate, smul_eq_mul]

private lemma getElem_labels_composeFinProcess (P G : FinProcess)
    (sp : Fin P.labels.length) (sg : Fin G.labels.length) :
    (composeFinProcess P G).labels[sp.val * G.labels.length + sg.val]'(by
      rw [length_labels_composeFinProcess]
      exact mul_add_lt sp.isLt sg.isLt) =
      P.labels[sp] ++ G.labels[sg] := by
  have hgen : ∀ (L₁ : List (List ℕ)) (i : ℕ) (hi : i < L₁.length),
      (L₁.flatMap fun lp => G.labels.map fun lg => lp ++ lg)[i * G.labels.length + sg.val]'(by
        simp only [List.length_flatMap, List.length_map, List.map_const',
          List.sum_replicate, smul_eq_mul]
        exact mul_add_lt hi sg.isLt) =
      L₁[i] ++ G.labels[sg] := by
    intro L₁
    induction L₁ with
    | nil => intro _ hi; cases hi
    | cons a rest ih =>
      intro i hi
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        rw [List.getElem_append_left (by simp [sg.isLt]), List.getElem_map]
        rfl
      | succ i =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hlen : (G.labels.map fun lg => a ++ lg).length = G.labels.length := by simp
        rw [List.getElem_append_right (by rw [hlen, Nat.succ_mul]; omega)]
        have hsub :
            (i + 1) * G.labels.length + sg.val - (G.labels.map fun lg => a ++ lg).length =
              i * G.labels.length + sg.val := by
          rw [hlen, Nat.succ_mul]; omega
        simp only [hsub]
        exact ih i (Nat.lt_of_succ_lt_succ hi)
  exact hgen P.labels sp.val sp.isLt

private theorem composeFinProcess_wellFormed {P G : FinProcess} (hP : P.WellFormed)
    (hG : G.WellFormed) : (composeFinProcess P G).WellFormed := by
  have hlen := length_labels_composeFinProcess P G
  have hlt : ∀ a b, a < P.labels.length → b < G.labels.length →
      a * G.labels.length + b < (composeFinProcess P G).labels.length := fun a b ha hb => by
    rw [hlen]
    exact mul_add_lt ha hb
  refine ⟨hlt _ _ hP.1 hG.1, ?_, ?_⟩
  · intro a ha
    simp only [composeFinProcess, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff,
      List.mem_append] at ha ⊢
    intro hor
    apply ha.2
    rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem]
    exact hor
  · intro t ht
    simp only [composeFinProcess, composeFinLeftTr, composeFinRightTr, composeFinSyncTr,
      syncTrMatch, syncTrPair, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map,
      List.mem_range] at ht
    rcases ht with (⟨tp, ⟨htp, _⟩, sg, hsg, rfl⟩ | ⟨tg, ⟨htg, _⟩, sp, hsp, rfl⟩) |
      ⟨tp, htp, tg, htg, hmem⟩
    · obtain ⟨h1, h2, ha⟩ := hP.2.2 tp htp
      refine ⟨hlt _ _ h1 hsg, hlt _ _ h2 hsg, fun a hsome => ?_⟩
      simp only [composeFinProcess, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff,
        List.mem_append]
      by_cases hOut : a ∈ P.outputs ∨ a ∈ G.outputs
      · exact Or.inr hOut
      · refine Or.inl ⟨Or.inl ((ha a hsome).resolve_right (fun h => hOut (Or.inl h))), ?_⟩
        intro hor
        apply hOut
        simpa only [Bool.or_eq_true, List.contains_iff_mem] using hor
    · obtain ⟨h1, h2, ha⟩ := hG.2.2 tg htg
      refine ⟨hlt _ _ hsp h1, hlt _ _ hsp h2, fun a hsome => ?_⟩
      simp only [composeFinProcess, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff,
        List.mem_append]
      by_cases hOut : a ∈ P.outputs ∨ a ∈ G.outputs
      · exact Or.inr hOut
      · refine Or.inl ⟨Or.inr ((ha a hsome).resolve_right (fun h => hOut (Or.inr h))), ?_⟩
        intro hor
        apply hOut
        simpa only [Bool.or_eq_true, List.contains_iff_mem] using hor
    · cases htp_a : tp.2.1 with
      | none => simp [htp_a] at hmem
      | some a =>
        cases htg_b : tg.2.1 with
        | none => simp [htp_a, htg_b] at hmem
        | some b =>
          simp only [htp_a, htg_b, Option.elim_some] at hmem
          split_ifs at hmem with hcond
          · simp only [List.mem_singleton] at hmem
            subst hmem
            obtain ⟨h1p, h2p, _⟩ := hP.2.2 tp htp
            obtain ⟨h1g, h2g, _⟩ := hG.2.2 tg htg
            refine ⟨hlt _ _ h1p h1g, hlt _ _ h2p h2g, fun a' ha' => ?_⟩
            cases ha'
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
              List.contains_iff_mem] at hcond
            simp only [composeFinProcess, List.mem_append]
            rcases hcond.2 with ⟨hpo, _⟩ | ⟨hgo, _⟩
            · exact Or.inr (Or.inl hpo)
            · exact Or.inr (Or.inr hgo)
          · cases hmem

private theorem models_composeFinProcess_iff (inst : TofuBinaryMCInstance) (h : inst.WellFormed) :
    ((composeFinProcess inst.proto inst.gadget).toProcess
        (composeFinProcess_wellFormed h.proto_wf h.gadget_wf)).Models inst.formula ↔
      ((inst.proto.toProcess h.proto_wf).compose (inst.gadget.toProcess h.gadget_wf)
        (TofuBinaryMCInstance.disjoint_outputs h)
        (TofuBinaryMCInstance.disjoint_ap h)).Models inst.formula := by
  let P := inst.proto
  let G := inst.gadget
  let hWFc := composeFinProcess_wellFormed h.proto_wf h.gadget_wf
  let e : Fin P.labels.length × Fin G.labels.length ≃ Fin (composeFinProcess P G).labels.length :=
    finProdFinEquiv.trans (finCongr (length_labels_composeFinProcess P G).symm)
  have he_val : ∀ p : Fin P.labels.length × Fin G.labels.length,
      (e p).val = p.1.val * G.labels.length + p.2.val := fun p => by
    simp [e, Nat.add_comm, Nat.mul_comm]
  have he_init : e ((P.toProcess h.proto_wf).init, (G.toProcess h.gadget_wf).init) =
      ((composeFinProcess P G).toProcess hWFc).init := by
    apply Fin.ext
    rw [he_val, FinProcess.toProcess_init, FinProcess.toProcess_init, FinProcess.toProcess_init]
    rfl
  have he_label : ∀ p : Fin P.labels.length × Fin G.labels.length,
      ((composeFinProcess P G).toProcess hWFc).label (e p) =
        (P.toProcess h.proto_wf).label p.1 ∪ (G.toProcess h.gadget_wf).label p.2 := by
    intro ⟨sp, sg⟩
    ext x
    rw [FinProcess.toProcess_label, Set.mem_union, FinProcess.toProcess_label,
      FinProcess.toProcess_label]
    change x ∈ (composeFinProcess P G).labels[(e (sp, sg)).val]'(e (sp, sg)).isLt ↔
      x ∈ P.labels[sp] ∨ x ∈ G.labels[sg]
    simp only [he_val]
    rw [getElem_labels_composeFinProcess P G sp sg, List.mem_append]
  have he_tr : ∀ (p q : Fin P.labels.length × Fin G.labels.length) (α : Option ℕ),
      ((composeFinProcess P G).toProcess hWFc).Tr (e p) α (e q) ↔
        Process.composeTr (P.toProcess h.proto_wf) (G.toProcess h.gadget_wf) p α q := by
    intro ⟨sp, sg⟩ ⟨sp', sg'⟩ α
    rw [FinProcess.toProcess_tr_iff, Process.composeTr_iff]
    rw [he_val (sp, sg), he_val (sp', sg')]
    simp only [composeFinProcess, composeFinLeftTr, composeFinRightTr, composeFinSyncTr,
      syncTrMatch, syncTrPair, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map,
      List.mem_range, FinProcess.toProcess_tr_iff, FinProcess.toProcess_inputs,
      FinProcess.toProcess_outputs, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Prod.mk.injEq]
    have hmul_inj : ∀ a b c d : ℕ, b < G.labels.length → d < G.labels.length →
        a * G.labels.length + b = c * G.labels.length + d → a = c ∧ b = d := by
      intro a b c d hb hd heq
      have hmod := congrArg (· % G.labels.length) heq
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at hmod
      subst hmod
      have hpos : 0 < G.labels.length := Nat.pos_of_ne_zero (by omega)
      have hdiv := congrArg (· / G.labels.length) heq
      rw [Nat.mul_comm a G.labels.length, Nat.mul_comm c G.labels.length,
        Nat.mul_add_div hpos, Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hb, Nat.add_zero, Nat.add_zero] at hdiv
      exact ⟨hdiv, rfl⟩
    constructor
    · rintro ((⟨tp, ⟨htp, hfilt⟩, r, hr, h1, hα, h2⟩ | ⟨tg, ⟨htg, hfilt⟩, r, hr, h1, hα, h2⟩) |
        ⟨tp, htp, tg, htg, hmem⟩)
      · obtain ⟨htp1, htp2, _⟩ := h.proto_wf.2.2 tp htp
        obtain ⟨hs1, hr1⟩ := hmul_inj tp.1 r sp.val sg.val hr sg.isLt h1
        obtain ⟨hs2, hr2⟩ := hmul_inj tp.2.2 r sp'.val sg'.val hr sg'.isLt h2
        left
        refine ⟨by rcases tp with ⟨a, b, c⟩; subst hs1; subst hs2; subst hα; exact htp,
          Fin.ext (hr2.symm.trans hr1), fun a ha => ?_⟩
        rw [hα, ha] at hfilt
        simpa [Bool.not_eq_true', Bool.eq_false_iff, Bool.or_eq_true, List.contains_iff_mem]
          using hfilt
      · obtain ⟨htg1, htg2, _⟩ := h.gadget_wf.2.2 tg htg
        obtain ⟨hr1, hs1⟩ := hmul_inj r tg.1 sp.val sg.val htg1 sg.isLt h1
        obtain ⟨hr2, hs2⟩ := hmul_inj r tg.2.2 sp'.val sg'.val htg2 sg'.isLt h2
        right; left
        refine ⟨by rcases tg with ⟨a, b, c⟩; subst hs1; subst hs2; subst hα; exact htg,
          Fin.ext (hr2.symm.trans hr1), fun a ha => ?_⟩
        rw [hα, ha] at hfilt
        simpa [Bool.not_eq_true', Bool.eq_false_iff, Bool.or_eq_true, List.contains_iff_mem]
          using hfilt
      · cases htp_a : tp.2.1 with
        | none => simp [htp_a] at hmem
        | some a =>
          cases htg_b : tg.2.1 with
          | none => simp [htp_a, htg_b] at hmem
          | some b =>
            simp only [htp_a, htg_b, Option.elim_some] at hmem
            split_ifs at hmem with hcond
            · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
              rcases hmem with ⟨h1, hα, h2⟩
              obtain ⟨htg1, htg2, _⟩ := h.gadget_wf.2.2 tg htg
              obtain ⟨hsp1, hsg1⟩ := hmul_inj tp.1 tg.1 sp.val sg.val htg1 sg.isLt h1.symm
              obtain ⟨hsp2, hsg2⟩ := hmul_inj tp.2.2 tg.2.2 sp'.val sg'.val htg2 sg'.isLt h2.symm
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                List.contains_iff_mem] at hcond
              rcases hcond with ⟨rfl, hsync⟩
              right; right
              refine ⟨a, hα, hsync, ?_, ?_⟩
              · rcases tp with ⟨x, y, z⟩
                dsimp only at htp_a hsp1 hsp2
                subst htp_a; subst hsp1; subst hsp2; exact htp
              · rcases tg with ⟨x, y, z⟩
                dsimp only at htg_b hsg1 hsg2
                subst htg_b; subst hsg1; subst hsg2; exact htg
            · cases hmem
    · rintro (⟨htp, hsg_eq, hnotG⟩ | ⟨htg, hsp_eq, hnotP⟩ | ⟨a, rfl, hsync, htp, htg⟩)
      · left; left
        refine ⟨(sp.val, α, sp'.val), ⟨htp, ?_⟩, sg.val, sg.isLt, rfl, rfl,
          by rw [congrArg Fin.val hsg_eq]⟩
        cases hα : α with
        | none => rfl
        | some a =>
          simpa [Bool.not_eq_true', Bool.eq_false_iff, Bool.or_eq_true, List.contains_iff_mem]
            using hnotG a hα
      · left; right
        refine ⟨(sg.val, α, sg'.val), ⟨htg, ?_⟩, sp.val, sp.isLt, rfl, rfl,
          by rw [congrArg Fin.val hsp_eq]⟩
        cases hα : α with
        | none => rfl
        | some a =>
          simpa [Bool.not_eq_true', Bool.eq_false_iff, Bool.or_eq_true, List.contains_iff_mem]
            using hnotP a hα
      · right
        refine ⟨(sp.val, some a, sp'.val), htp, (sg.val, some a, sg'.val), htg, ?_⟩
        dsimp only
        rw [Option.elim_some, Option.elim_some]
        split_ifs with hcond
        · exact List.mem_singleton.mpr rfl
        · exfalso
          apply hcond
          simp only [decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
            List.contains_iff_mem]
          exact hsync
  rw [Process.models_iff, Process.models_iff]
  constructor
  · intro hcf ss αs hrun
    let ss' : ωSequence (Fin (composeFinProcess P G).labels.length) := ⟨fun k => e (ss k)⟩
    have hrun' : ((composeFinProcess P G).toProcess hWFc).Run ss' αs := by
      refine Process.Run.mk ?_ fun k => (he_tr (ss k) (ss (k + 1)) (αs k)).mpr ?_
      · change e (ss 0) = _
        rw [hrun.init_eq, Process.compose_init, he_init]
      · exact (Process.compose_tr_iff _ _ _ _).mp (hrun.tr k)
    have hmod := hcf ss' αs hrun'
    have htr_eq :
        ((P.toProcess h.proto_wf).compose (G.toProcess h.gadget_wf)
          (TofuBinaryMCInstance.disjoint_outputs h)
          (TofuBinaryMCInstance.disjoint_ap h)).labelTrace ss =
        ((composeFinProcess P G).toProcess hWFc).labelTrace ss' := by
      ext k x
      rw [Process.labelTrace_apply, Process.labelTrace_apply, Process.compose_label]
      change x ∈ (P.toProcess h.proto_wf).label (ss k).1 ∪
          (G.toProcess h.gadget_wf).label (ss k).2 ↔
        x ∈ ((composeFinProcess P G).toProcess hWFc).label (e (ss k))
      rw [he_label (ss k)]
    rwa [htr_eq]
  · intro hcomp ss αs hrun
    let ss' : ωSequence (Fin P.labels.length × Fin G.labels.length) := ⟨fun k => e.symm (ss k)⟩
    have hrun' :
        ((P.toProcess h.proto_wf).compose (G.toProcess h.gadget_wf)
          (TofuBinaryMCInstance.disjoint_outputs h)
          (TofuBinaryMCInstance.disjoint_ap h)).Run ss' αs := by
      refine Process.Run.mk ?_ fun k => ?_
      · change e.symm (ss 0) = _
        rw [hrun.init_eq, Process.compose_init, ← he_init, Equiv.symm_apply_apply]
      · rw [Process.compose_tr_iff, ← he_tr]
        have hk1 : e (ss' k) = ss k := Equiv.apply_symm_apply e (ss k)
        have hk2 : e (ss' (k + 1)) = ss (k + 1) := Equiv.apply_symm_apply e (ss (k + 1))
        rw [hk1, hk2]
        exact hrun.tr k
    have hmod := hcomp ss' αs hrun'
    have htr_eq : ((composeFinProcess P G).toProcess hWFc).labelTrace ss =
        ((P.toProcess h.proto_wf).compose (G.toProcess h.gadget_wf)
          (TofuBinaryMCInstance.disjoint_outputs h)
          (TofuBinaryMCInstance.disjoint_ap h)).labelTrace ss' := by
      ext k x
      rw [Process.labelTrace_apply, Process.labelTrace_apply, Process.compose_label]
      have hss_eq : ss k = e (ss' k) := (Equiv.apply_symm_apply e (ss k)).symm
      rw [hss_eq, he_label (ss' k)]
    rwa [htr_eq]

private def trivialNoValidMC : MCInstance :=
  ({ init := 0, inputs := [], outputs := [], labels := [], transitions := [] }, .top)

private theorem trivialNoValidMC_notMem : trivialNoValidMC ∉ LTLModelCheckValid := by
  rintro ⟨hWF, _⟩
  exact Nat.not_lt_zero 0 hWF.1

/-- Polynomial-time reduction map from `TofuBinaryModelCheckValid` to `LTLModelCheckValid`. -/
def reduceTofuBinaryMC (inst : TofuBinaryMCInstance) : MCInstance :=
  if inst.checkWellFormed then (composeFinProcess inst.proto inst.gadget, inst.formula)
  else trivialNoValidMC

private theorem checkTofuBinaryWF_polyTime :
    ComputableInPolyTime TofuBinaryMCInstance.checkWellFormed encTofuBinaryMC encBool := by
  have hP := encTofuBinaryMC_proto_polyTime ComputableInPolyTime.id'
  have hG := encTofuBinaryMC_gadget_polyTime ComputableInPolyTime.id'
  have h1 := computableInPolyTime_checkWellFormed.comp hP
  have h2 := computableInPolyTime_checkWellFormed.comp hG
  have h3 : ComputableInPolyTime
      (fun inst : TofuBinaryMCInstance =>
        inst.proto.outputs.all fun a => !inst.gadget.outputs.contains a)
      encTofuBinaryMC encBool := by
    refine ComputableInPolyTime.allWith (encA := encNat) (encP := encTofuBinaryMC)
      (test := fun p : TofuBinaryMCInstance × ℕ => !p.1.gadget.outputs.contains p.2)
      ?_ ComputableInPolyTime.id' (encFinProcess_outputs_polyTime hP)
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains
        (encFinProcess_outputs_polyTime (hG.comp (ComputableInPolyTime.fst encTofuBinaryMC encNat)))
        (ComputableInPolyTime.snd encTofuBinaryMC encNat))
  have h4 : ComputableInPolyTime
      (fun inst : TofuBinaryMCInstance =>
        inst.proto.labels.all fun L₁ =>
          inst.gadget.labels.all fun L₂ => L₁.all fun p => !L₂.contains p)
      encTofuBinaryMC encBool := by
    let encP1 := encPair encTofuBinaryMC (encList encNat)
    let encP2 := encPair encP1 (encList encNat)
    refine ComputableInPolyTime.allWith (encA := encList encNat) (encP := encTofuBinaryMC)
      (test := fun p : TofuBinaryMCInstance × List ℕ =>
        p.1.gadget.labels.all fun L₂ => p.2.all fun x => !L₂.contains x)
      ?_ ComputableInPolyTime.id' (encFinProcess_labels_polyTime hP)
    refine ComputableInPolyTime.allWith (encA := encList encNat) (encP := encP1)
      (test := fun q : (TofuBinaryMCInstance × List ℕ) × List ℕ =>
        q.1.2.all fun x => !q.2.contains x)
      ?_ ComputableInPolyTime.id'
      (encFinProcess_labels_polyTime
        (hG.comp (ComputableInPolyTime.fst encTofuBinaryMC (encList encNat))))
    refine ComputableInPolyTime.allWith (encA := encNat) (encP := encP2)
      (test := fun r : ((TofuBinaryMCInstance × List ℕ) × List ℕ) × ℕ => !r.1.2.contains r.2)
      ?_ ComputableInPolyTime.id'
      ((ComputableInPolyTime.snd encTofuBinaryMC (encList encNat)).comp
        (ComputableInPolyTime.fst encP1 (encList encNat)))
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains
        ((ComputableInPolyTime.snd encP1 (encList encNat)).comp
          (ComputableInPolyTime.fst encP2 encNat))
        (ComputableInPolyTime.snd encP2 encNat))
  unfold TofuBinaryMCInstance.checkWellFormed
  exact ((h1.bool_and' h2).bool_and' h3).bool_and' h4

private abbrev TrEnc : (ℕ × Option ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair (encOption encNat) encNat)

private theorem composeFinLeftTr_polyTime :
    ComputableInPolyTime
      (fun inst : TofuBinaryMCInstance => composeFinLeftTr inst.proto inst.gadget)
      encTofuBinaryMC (encList TrEnc) := by
  have hP := encTofuBinaryMC_proto_polyTime ComputableInPolyTime.id'
  have hG := encTofuBinaryMC_gadget_polyTime ComputableInPolyTime.id'
  have hGin := encFinProcess_inputs_polyTime hG
  have hGout := encFinProcess_outputs_polyTime hG
  have hGlbl := encFinProcess_labels_polyTime hG
  have hPtr := encFinProcess_transitions_polyTime hP
  have hk_un := (ComputableInPolyTime.length_list (encList encNat)).comp hGlbl
  have hk_bin := ComputableInPolyTime.unary_to_binary.comp hk_un
  let encPT := encPair encTofuBinaryMC TrEnc
  have hpf : ComputableInPolyTime
      (fun inst : TofuBinaryMCInstance =>
        inst.proto.transitions.filter fun t =>
          t.2.1.elim true fun a =>
            !(inst.gadget.inputs.contains a || inst.gadget.outputs.contains a))
      encTofuBinaryMC (encList TrEnc) := by
    refine ComputableInPolyTime.filterWith (encA := TrEnc) (encP := encTofuBinaryMC)
      (test := fun p : TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ) =>
        p.2.2.1.elim true fun a =>
          !(p.1.gadget.inputs.contains a || p.1.gadget.outputs.contains a))
      ?_ ComputableInPolyTime.id' hPtr
    have hp1 := ComputableInPolyTime.fst encTofuBinaryMC TrEnc
    have hp2 := ComputableInPolyTime.snd encTofuBinaryMC TrEnc
    have hopt := (ComputableInPolyTime.fst (encOption encNat) encNat).comp
      ((ComputableInPolyTime.snd encNat _).comp hp2)
    refine ComputableInPolyTime.optionElimWithInput
      (value := fun p : TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ) => p.2.2.1)
      (fallback := fun _ => true)
      (body := fun p a => !(p.1.gadget.inputs.contains a || p.1.gadget.outputs.contains a))
      hopt (ComputableInPolyTime.const true) ?_
    have hr1 := hp1.comp (ComputableInPolyTime.fst encPT encNat)
    have hr2 := ComputableInPolyTime.snd encPT encNat
    exact ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.contains (hGin.comp hr1) hr2).bool_or'
        (ComputableInPolyTime.contains (hGout.comp hr1) hr2))
  unfold composeFinLeftTr
  refine ComputableInPolyTime.flatMapWith (encA := TrEnc) (encB := TrEnc)
    (encP := encTofuBinaryMC)
    (f := fun p : TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ) =>
      (List.range p.1.gadget.labels.length).map fun sg =>
        (p.2.1 * p.1.gadget.labels.length + sg, p.2.2.1,
          p.2.2.2 * p.1.gadget.labels.length + sg))
    ?_ ComputableInPolyTime.id' hpf
  have hr : ComputableInPolyTime
      (fun p : TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ) => List.range p.1.gadget.labels.length)
      encPT (encList encUnary) :=
    ComputableInPolyTime.range.comp (hk_un.comp (ComputableInPolyTime.fst encTofuBinaryMC TrEnc))
  refine ComputableInPolyTime.mapWith (encA := encUnary) (encB := TrEnc) (encP := encPT)
    (f := fun q : (TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ)) × ℕ =>
      (q.1.2.1 * q.1.1.gadget.labels.length + q.2, q.1.2.2.1,
        q.1.2.2.2 * q.1.1.gadget.labels.length + q.2))
    ?_ ComputableInPolyTime.id' hr
  have hq1 := ComputableInPolyTime.fst encPT encUnary
  have hq2 := ComputableInPolyTime.snd encPT encUnary
  have hinst := (ComputableInPolyTime.fst encTofuBinaryMC TrEnc).comp hq1
  have htr := (ComputableInPolyTime.snd encTofuBinaryMC TrEnc).comp hq1
  have ht1 := (ComputableInPolyTime.fst encNat _).comp htr
  have ht2 := (ComputableInPolyTime.snd encNat _).comp htr
  have hta := (ComputableInPolyTime.fst (encOption encNat) encNat).comp ht2
  have hts2 := (ComputableInPolyTime.snd (encOption encNat) encNat).comp ht2
  have hk' := hk_bin.comp hinst
  have hsg' := ComputableInPolyTime.unary_to_binary.comp hq2
  have hc1 := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' ht1 hk') hsg'
  have hc2 := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hts2 hk') hsg'
  exact hc1.prod (hta.prod hc2)

private theorem composeFinRightTr_polyTime :
    ComputableInPolyTime
      (fun inst : TofuBinaryMCInstance => composeFinRightTr inst.proto inst.gadget)
      encTofuBinaryMC (encList TrEnc) := by
  have hP := encTofuBinaryMC_proto_polyTime ComputableInPolyTime.id'
  have hG := encTofuBinaryMC_gadget_polyTime ComputableInPolyTime.id'
  have hPin := encFinProcess_inputs_polyTime hP
  have hPout := encFinProcess_outputs_polyTime hP
  have hPlbl := encFinProcess_labels_polyTime hP
  have hGlbl := encFinProcess_labels_polyTime hG
  have hGtr := encFinProcess_transitions_polyTime hG
  have hp_un := (ComputableInPolyTime.length_list (encList encNat)).comp hPlbl
  have hk_bin := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list (encList encNat)).comp hGlbl)
  let encPT := encPair encTofuBinaryMC TrEnc
  have hgf : ComputableInPolyTime
      (fun inst : TofuBinaryMCInstance =>
        inst.gadget.transitions.filter fun t =>
          t.2.1.elim true fun a =>
            !(inst.proto.inputs.contains a || inst.proto.outputs.contains a))
      encTofuBinaryMC (encList TrEnc) := by
    refine ComputableInPolyTime.filterWith (encA := TrEnc) (encP := encTofuBinaryMC)
      (test := fun p : TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ) =>
        p.2.2.1.elim true fun a =>
          !(p.1.proto.inputs.contains a || p.1.proto.outputs.contains a))
      ?_ ComputableInPolyTime.id' hGtr
    have hp1 := ComputableInPolyTime.fst encTofuBinaryMC TrEnc
    have hp2 := ComputableInPolyTime.snd encTofuBinaryMC TrEnc
    have hopt := (ComputableInPolyTime.fst (encOption encNat) encNat).comp
      ((ComputableInPolyTime.snd encNat _).comp hp2)
    refine ComputableInPolyTime.optionElimWithInput
      (value := fun p : TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ) => p.2.2.1)
      (fallback := fun _ => true)
      (body := fun p a => !(p.1.proto.inputs.contains a || p.1.proto.outputs.contains a))
      hopt (ComputableInPolyTime.const true) ?_
    have hr1 := hp1.comp (ComputableInPolyTime.fst encPT encNat)
    have hr2 := ComputableInPolyTime.snd encPT encNat
    exact ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.contains (hPin.comp hr1) hr2).bool_or'
        (ComputableInPolyTime.contains (hPout.comp hr1) hr2))
  unfold composeFinRightTr
  refine ComputableInPolyTime.flatMapWith (encA := TrEnc) (encB := TrEnc)
    (encP := encTofuBinaryMC)
    (f := fun p : TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ) =>
      (List.range p.1.proto.labels.length).map fun sp =>
        (sp * p.1.gadget.labels.length + p.2.1, p.2.2.1,
          sp * p.1.gadget.labels.length + p.2.2.2))
    ?_ ComputableInPolyTime.id' hgf
  have hr : ComputableInPolyTime
      (fun p : TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ) => List.range p.1.proto.labels.length)
      encPT (encList encUnary) :=
    ComputableInPolyTime.range.comp (hp_un.comp (ComputableInPolyTime.fst encTofuBinaryMC TrEnc))
  refine ComputableInPolyTime.mapWith (encA := encUnary) (encB := TrEnc) (encP := encPT)
    (f := fun q : (TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ)) × ℕ =>
      (q.2 * q.1.1.gadget.labels.length + q.1.2.1, q.1.2.2.1,
        q.2 * q.1.1.gadget.labels.length + q.1.2.2.2))
    ?_ ComputableInPolyTime.id' hr
  have hq1 := ComputableInPolyTime.fst encPT encUnary
  have hq2 := ComputableInPolyTime.snd encPT encUnary
  have hinst := (ComputableInPolyTime.fst encTofuBinaryMC TrEnc).comp hq1
  have htr := (ComputableInPolyTime.snd encTofuBinaryMC TrEnc).comp hq1
  have ht1 := (ComputableInPolyTime.fst encNat _).comp htr
  have ht2 := (ComputableInPolyTime.snd encNat _).comp htr
  have hta := (ComputableInPolyTime.fst (encOption encNat) encNat).comp ht2
  have hts2 := (ComputableInPolyTime.snd (encOption encNat) encNat).comp ht2
  have hk' := hk_bin.comp hinst
  have hsp' := ComputableInPolyTime.unary_to_binary.comp hq2
  have hc1 := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hsp' hk') ht1
  have hc2 := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hsp' hk') hts2
  exact hc1.prod (hta.prod hc2)

private theorem syncTrPair_polyTime :
    ComputableInPolyTime
      (fun z :
          (((TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ)) × (ℕ × Option ℕ × ℕ)) × ℕ) × ℕ =>
        syncTrPair z.1.1.1.1.proto z.1.1.1.1.gadget z.1.1.1.2 z.1.1.2 z.1.2 z.2)
      (encPair (encPair (encPair (encPair encTofuBinaryMC TrEnc) TrEnc) encNat) encNat)
      (encList TrEnc) := by
  let encPT := encPair encTofuBinaryMC TrEnc
  let encQ := encPair encPT TrEnc
  let encR := encPair encQ encNat
  let encZ := encPair encR encNat
  have hz1 := ComputableInPolyTime.fst encR encNat
  have hb := ComputableInPolyTime.snd encR encNat
  have ha := (ComputableInPolyTime.snd encQ encNat).comp hz1
  have hq := (ComputableInPolyTime.fst encQ encNat).comp hz1
  have hpt := (ComputableInPolyTime.fst encPT TrEnc).comp hq
  have htg := (ComputableInPolyTime.snd encPT TrEnc).comp hq
  have hinst := (ComputableInPolyTime.fst encTofuBinaryMC TrEnc).comp hpt
  have htp := (ComputableInPolyTime.snd encTofuBinaryMC TrEnc).comp hpt
  have hP := encTofuBinaryMC_proto_polyTime hinst
  have hG := encTofuBinaryMC_gadget_polyTime hinst
  have hPin := encFinProcess_inputs_polyTime hP
  have hGin := encFinProcess_inputs_polyTime hG
  have hPout := encFinProcess_outputs_polyTime hP
  have hGout := encFinProcess_outputs_polyTime hG
  have hkZ := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list (encList encNat)).comp (encFinProcess_labels_polyTime hG))
  have htp1 := (ComputableInPolyTime.fst encNat _).comp htp
  have htp2 := (ComputableInPolyTime.snd (encOption encNat) encNat).comp
    ((ComputableInPolyTime.snd encNat _).comp htp)
  have htg1 := (ComputableInPolyTime.fst encNat _).comp htg
  have htg2 := (ComputableInPolyTime.snd (encOption encNat) encNat).comp
    ((ComputableInPolyTime.snd encNat _).comp htg)
  have hcond :=
    (ComputableInPolyTime.decide_eq' ha hb).bool_and'
      (((ComputableInPolyTime.contains hPout ha).bool_and'
        (ComputableInPolyTime.contains hGin ha)).bool_or'
      ((ComputableInPolyTime.contains hGout ha).bool_and'
        (ComputableInPolyTime.contains hPin ha)))
  have htrElem : ComputableInPolyTime
      (fun z :
          (((TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ)) × (ℕ × Option ℕ × ℕ)) × ℕ) × ℕ =>
        (z.1.1.1.2.1 * z.1.1.1.1.gadget.labels.length + z.1.1.2.1, some z.1.2,
          z.1.1.1.2.2.2 * z.1.1.1.1.gadget.labels.length + z.1.1.2.2.2))
      encZ TrEnc :=
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' htp1 hkZ) htg1).prod
      (((ComputableInPolyTime.optionSome encNat).comp ha).prod
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' htp2 hkZ) htg2))
  have hsing :=
    (ComputableInPolyTime.cons TrEnc).comp (htrElem.prod (ComputableInPolyTime.const []))
  unfold syncTrPair
  exact ComputableInPolyTime.ite hcond hsing (ComputableInPolyTime.const [])

private theorem syncTrMatch_polyTime :
    ComputableInPolyTime
      (fun q : (TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ)) × (ℕ × Option ℕ × ℕ) =>
        syncTrMatch q.1.1.proto q.1.1.gadget q.1.2 q.2)
      (encPair (encPair encTofuBinaryMC TrEnc) TrEnc) (encList TrEnc) := by
  let encPT := encPair encTofuBinaryMC TrEnc
  let encQ := encPair encPT TrEnc
  have hq1 := ComputableInPolyTime.fst encPT TrEnc
  have hq2 := ComputableInPolyTime.snd encPT TrEnc
  have htp_opt := (ComputableInPolyTime.fst (encOption encNat) encNat).comp
    ((ComputableInPolyTime.snd encNat _).comp
      ((ComputableInPolyTime.snd encTofuBinaryMC TrEnc).comp hq1))
  unfold syncTrMatch
  refine ComputableInPolyTime.optionElimWithInput
    (value := fun q :
        (TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ)) × (ℕ × Option ℕ × ℕ) => q.1.2.2.1)
    (fallback := fun _ => [])
    (body := fun q a =>
      q.2.2.1.elim [] fun b => syncTrPair q.1.1.proto q.1.1.gadget q.1.2 q.2 a b)
    htp_opt (ComputableInPolyTime.const []) ?_
  have hr1 := ComputableInPolyTime.fst encQ encNat
  have htg_opt := (ComputableInPolyTime.fst (encOption encNat) encNat).comp
    ((ComputableInPolyTime.snd encNat _).comp (hq2.comp hr1))
  exact ComputableInPolyTime.optionElimWithInput
    (value := fun r :
        ((TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ)) × (ℕ × Option ℕ × ℕ)) × ℕ => r.1.2.2.1)
    (fallback := fun _ => [])
    (body := fun r b => syncTrPair r.1.1.1.proto r.1.1.1.gadget r.1.1.2 r.1.2 r.2 b)
    htg_opt (ComputableInPolyTime.const []) syncTrPair_polyTime

private theorem composeFinSyncTr_polyTime :
    ComputableInPolyTime
      (fun inst : TofuBinaryMCInstance => composeFinSyncTr inst.proto inst.gadget)
      encTofuBinaryMC (encList TrEnc) := by
  have hP := encTofuBinaryMC_proto_polyTime ComputableInPolyTime.id'
  have hG := encTofuBinaryMC_gadget_polyTime ComputableInPolyTime.id'
  have hPtr := encFinProcess_transitions_polyTime hP
  have hGtr := encFinProcess_transitions_polyTime hG
  let encPT := encPair encTofuBinaryMC TrEnc
  unfold composeFinSyncTr
  refine ComputableInPolyTime.flatMapWith (encA := TrEnc) (encB := TrEnc)
    (encP := encTofuBinaryMC)
    (f := fun p : TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ) =>
      p.1.gadget.transitions.flatMap fun tg => syncTrMatch p.1.proto p.1.gadget p.2 tg)
    ?_ ComputableInPolyTime.id' hPtr
  exact ComputableInPolyTime.flatMapWith (encA := TrEnc) (encB := TrEnc) (encP := encPT)
    (f := fun q : (TofuBinaryMCInstance × (ℕ × Option ℕ × ℕ)) × (ℕ × Option ℕ × ℕ) =>
      syncTrMatch q.1.1.proto q.1.1.gadget q.1.2 q.2)
    syncTrMatch_polyTime ComputableInPolyTime.id'
    (hGtr.comp (ComputableInPolyTime.fst encTofuBinaryMC TrEnc))

private theorem composeFinProcess_polyTime :
    ComputableInPolyTime
      (fun inst : TofuBinaryMCInstance => composeFinProcess inst.proto inst.gadget)
      encTofuBinaryMC encFinProcess := by
  have hP := encTofuBinaryMC_proto_polyTime ComputableInPolyTime.id'
  have hG := encTofuBinaryMC_gadget_polyTime ComputableInPolyTime.id'
  have hPinit := encFinProcess_init_polyTime hP
  have hGinit := encFinProcess_init_polyTime hG
  have hPin := encFinProcess_inputs_polyTime hP
  have hGin := encFinProcess_inputs_polyTime hG
  have hPout := encFinProcess_outputs_polyTime hP
  have hGout := encFinProcess_outputs_polyTime hG
  have hPlbl := encFinProcess_labels_polyTime hP
  have hGlbl := encFinProcess_labels_polyTime hG
  have hk_bin := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list (encList encNat)).comp hGlbl)
  have hinit : ComputableInPolyTime
      (fun inst : TofuBinaryMCInstance =>
        inst.proto.init * inst.gadget.labels.length + inst.gadget.init)
      encTofuBinaryMC encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hPinit hk_bin) hGinit
  have hin : ComputableInPolyTime
      (fun inst : TofuBinaryMCInstance =>
        (inst.proto.inputs ++ inst.gadget.inputs).filter fun a =>
          !(inst.proto.outputs.contains a || inst.gadget.outputs.contains a))
      encTofuBinaryMC (encList encNat) := by
    refine ComputableInPolyTime.filterWith (encA := encNat) (encP := encTofuBinaryMC)
      (test := fun p : TofuBinaryMCInstance × ℕ =>
        !(p.1.proto.outputs.contains p.2 || p.1.gadget.outputs.contains p.2))
      ?_ ComputableInPolyTime.id'
      ((ComputableInPolyTime.listAppend encNat).comp (hPin.prod hGin))
    have hp1 := ComputableInPolyTime.fst encTofuBinaryMC encNat
    have hp2 := ComputableInPolyTime.snd encTofuBinaryMC encNat
    exact ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.contains (hPout.comp hp1) hp2).bool_or'
        (ComputableInPolyTime.contains (hGout.comp hp1) hp2))
  have hout : ComputableInPolyTime
      (fun inst : TofuBinaryMCInstance => inst.proto.outputs ++ inst.gadget.outputs)
      encTofuBinaryMC (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp (hPout.prod hGout)
  have hlbl : ComputableInPolyTime
      (fun inst : TofuBinaryMCInstance =>
        inst.proto.labels.flatMap fun lp => inst.gadget.labels.map fun lg => lp ++ lg)
      encTofuBinaryMC (encList (encList encNat)) := by
    let encP1 := encPair encTofuBinaryMC (encList encNat)
    refine ComputableInPolyTime.flatMapWithInput hPlbl ?_
    refine ComputableInPolyTime.mapWithInput
      (hGlbl.comp (ComputableInPolyTime.fst encTofuBinaryMC (encList encNat))) ?_
    exact (ComputableInPolyTime.listAppend encNat).comp
      (((ComputableInPolyTime.snd encTofuBinaryMC (encList encNat)).comp
        (ComputableInPolyTime.fst encP1 (encList encNat))).prod
        (ComputableInPolyTime.snd encP1 (encList encNat)))
  have htrans : ComputableInPolyTime
      (fun inst : TofuBinaryMCInstance =>
        composeFinLeftTr inst.proto inst.gadget ++
          composeFinRightTr inst.proto inst.gadget ++
          composeFinSyncTr inst.proto inst.gadget)
      encTofuBinaryMC (encList TrEnc) :=
    (ComputableInPolyTime.listAppend TrEnc).comp
      (((ComputableInPolyTime.listAppend TrEnc).comp
        (composeFinLeftTr_polyTime.prod composeFinRightTr_polyTime)).prod
        composeFinSyncTr_polyTime)
  have hmk := encFinProcess_mk_polyTime hinit hin hout hlbl htrans
  exact hmk.of_enc_eq fun _ => rfl

/-- **Polynomial-Time Reduction of Binary Tofu Model Checking to LTL Model Checking**. -/
theorem tofuBinaryModelCheck_polyTimeReducible_ltlModelCheck :
    PolyTimeReducible encTofuBinaryMC encMCInstance TofuBinaryModelCheckValid
      LTLModelCheckValid := by
  refine ⟨reduceTofuBinaryMC, ?_, fun inst => ?_⟩
  · unfold reduceTofuBinaryMC
    exact ComputableInPolyTime.ite checkTofuBinaryWF_polyTime
      (composeFinProcess_polyTime.prod
        (encTofuBinaryMC_formula_polyTime ComputableInPolyTime.id'))
      (ComputableInPolyTime.const trivialNoValidMC)
  · unfold reduceTofuBinaryMC
    cases hwf : inst.checkWellFormed
    · simp only [Bool.false_eq_true, ite_false]
      have hnotWF : ¬ inst.WellFormed := fun h => by
        rw [(TofuBinaryMCInstance.checkWellFormed_eq_true_iff inst).mpr h] at hwf
        exact absurd hwf (by decide)
      exact ⟨fun ⟨h, _⟩ => (hnotWF h).elim, fun h => (trivialNoValidMC_notMem h).elim⟩
    · simp only [ite_true]
      have hWF : inst.WellFormed :=
        (TofuBinaryMCInstance.checkWellFormed_eq_true_iff inst).mp hwf
      rw [mem_tofuBinaryModelCheckValid_iff, mem_ltlModelCheckValid_iff]
      constructor
      · rintro ⟨_, hmod⟩
        refine ⟨composeFinProcess_wellFormed hWF.proto_wf hWF.gadget_wf, ?_⟩
        rintro ⟨_, hnot⟩
        exact hnot ((models_composeFinProcess_iff inst hWF).mpr hmod)
      · rintro ⟨_, hnotviol⟩
        refine ⟨hWF, (models_composeFinProcess_iff inst hWF).mp ?_⟩
        by_contra hnot
        exact hnotviol ⟨composeFinProcess_wellFormed hWF.proto_wf hWF.gadget_wf, hnot⟩

/-- Binary specialization (`main.tex:473`): checking `P ∥ Gadget(Q_j) ⊨ φ` belongs to `PSPACE`. -/
theorem tofuBinaryModelCheck_mem_PSPACE :
    TofuBinaryModelCheckValid ∈ PSPACE encTofuBinaryMC :=
  PolyTimeReducible.mem_PSPACE tofuBinaryModelCheck_polyTimeReducible_ltlModelCheck
    ltlModelCheckValid_mem_PSPACE

private theorem composeFin_singleton_eq {PropVar Act : Type*} {S_P : Type}
    {S_Q : Fin 1 → Type} (P : Process PropVar Act S_P)
    (Q : ∀ i : Fin 1, Process PropVar Act (S_Q i))
    (hPO : ∀ i : Fin 1, Disjoint P.outputs (Q i).outputs)
    (hQQO : Pairwise fun i j : Fin 1 => Disjoint (Q i).outputs (Q j).outputs)
    (hPAP : ∀ i : Fin 1, Disjoint P.ap (Q i).ap)
    (hQQAP : Pairwise fun i j : Fin 1 => Disjoint (Q i).ap (Q j).ap) :
    composeFin P Q hPO hQQO hPAP hQQAP = P.compose (Q 0) (hPO 0) (hPAP 0) := by
  have hzero := composeFin_zero P (fun i : Fin 0 => Q i.castSucc)
    (fun i => hPO i.castSucc)
    (fun _ _ hij => hQQO ((Fin.castSucc_injective 0).ne hij))
    (fun i => hPAP i.castSucc)
    (fun _ _ hij => hQQAP ((Fin.castSucc_injective 0).ne hij))
  have hO0 : Disjoint
      (composeFin P (fun i : Fin 0 => Q i.castSucc)
        (fun i => hPO i.castSucc)
        (fun _ _ hij => hQQO ((Fin.castSucc_injective 0).ne hij))
        (fun i => hPAP i.castSucc)
        (fun _ _ hij => hQQAP ((Fin.castSucc_injective 0).ne hij))).outputs
      (Q 0).outputs := by
    rw [hzero]; exact hPO 0
  have hAP0 : Disjoint
      (composeFin P (fun i : Fin 0 => Q i.castSucc)
        (fun i => hPO i.castSucc)
        (fun _ _ hij => hQQO ((Fin.castSucc_injective 0).ne hij))
        (fun i => hPAP i.castSucc)
        (fun _ _ hij => hQQAP ((Fin.castSucc_injective 0).ne hij))).ap
      (Q 0).ap := by
    rw [hzero]; exact hPAP 0
  rw [composeFin_succ P Q hPO hQQO hPAP hQQAP hO0 hAP0]
  congr 1

private theorem composeFin_singleton_models_aux {PropVar Act S_P : Type}
    (P : Process PropVar Act S_P) (n : ℕ) (hn : n = 1)
    (S_Q : Fin n → Type) (Q : ∀ i : Fin n, Process PropVar Act (S_Q i))
    (hPO : ∀ i, Disjoint P.outputs (Q i).outputs)
    (hQQO : Pairwise fun i j ↦ Disjoint (Q i).outputs (Q j).outputs)
    (hPAP : ∀ i, Disjoint P.ap (Q i).ap)
    (hQQAP : Pairwise fun i j ↦ Disjoint (Q i).ap (Q j).ap)
    (φ : LTLFormula PropVar) :
    (composeFin P Q hPO hQQO hPAP hQQAP).Models φ ↔
      (P.compose (Q (Fin.cast hn.symm 0)) (hPO _) (hPAP _)).Models φ := by
  subst hn
  rw [composeFin_singleton_eq]
  rfl

private theorem compMC_singleton_models_iff (P G : FinProcess) (φ : LTLFormula ℕ)
    (hc : (⟨P, [G], φ⟩ : CompMCInstance).WellFormed)
    (hP : P.WellFormed) (hG : G.WellFormed)
    (hPO : Disjoint (P.toProcess hP).outputs (G.toProcess hG).outputs)
    (hPAP : Disjoint (P.toProcess hP).ap (G.toProcess hG).ap) :
    ((⟨P, [G], φ⟩ : CompMCInstance).system hc).Models φ ↔
      ((P.toProcess hP).compose (G.toProcess hG) hPO hPAP).Models φ := by
  rw [CompMCInstance.system_eq]
  exact composeFin_singleton_models_aux (P.toProcess hc.proto_wf) ([G] : List FinProcess).length
    rfl _ _ _ _ _ _ φ

/-- Exact equivalence between singleton variable-arity instances `(P, [G], φ)` in
`TofuModelCheckValid` and binary instances `(P, G, φ)` in `TofuBinaryModelCheckValid`. -/
theorem tofuModelCheck_singleton_iff_binary (b : TofuBinaryMCInstance) :
    (⟨b.proto, [b.gadget], b.formula⟩ : TofuMCInstance) ∈ TofuModelCheckValid ↔
      b ∈ TofuBinaryModelCheckValid := by
  let inst : TofuMCInstance := ⟨b.proto, [b.gadget], b.formula⟩
  have hwf_iff : inst.WellFormed ↔ b.WellFormed := by
    change CompMCInstance.WellFormed ⟨b.proto, [b.gadget], b.formula⟩ ↔ b.WellFormed
    constructor
    · rintro ⟨hP, hG, hPO, _, hPAP, _⟩
      exact ⟨hP, hG _ (by simp), fun a ha => hPO _ (by simp) a ha,
        fun L₁ hL₁ L₂ hL₂ p hp => hPAP _ (by simp) L₁ hL₁ L₂ hL₂ p hp⟩
    · rintro ⟨hP, hG, hPO, hPAP⟩
      refine ⟨hP, fun Q hQ => by simp only [List.mem_singleton] at hQ; subst hQ; exact hG,
        fun Q hQ => by simp only [List.mem_singleton] at hQ; subst hQ; exact hPO, ?_,
        fun Q hQ => by simp only [List.mem_singleton] at hQ; subst hQ; exact hPAP, ?_⟩ <;>
        intro i j hi hj hij <;> simp only [List.length_singleton] at hi hj <;> omega
  rw [mem_tofuModelCheckValid_iff, mem_tofuBinaryModelCheckValid_iff]
  constructor
  · rintro ⟨hW, hmod⟩
    have hB : b.WellFormed := hwf_iff.mp hW
    refine ⟨hB, ?_⟩
    exact (compMC_singleton_models_iff b.proto b.gadget b.formula hW hB.proto_wf hB.gadget_wf
      (TofuBinaryMCInstance.disjoint_outputs hB) (TofuBinaryMCInstance.disjoint_ap hB)).mp hmod
  · rintro ⟨hB, hmod⟩
    have hW : inst.WellFormed := hwf_iff.mpr hB
    refine ⟨hW, ?_⟩
    exact (compMC_singleton_models_iff b.proto b.gadget b.formula hW hB.proto_wf hB.gadget_wf
      (TofuBinaryMCInstance.disjoint_outputs hB) (TofuBinaryMCInstance.disjoint_ap hB)).mpr hmod

end Papers.arxiv_2605_01721
