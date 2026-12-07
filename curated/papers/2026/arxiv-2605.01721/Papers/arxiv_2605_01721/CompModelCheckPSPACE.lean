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

public import Papers.arxiv_2605_01721.CompModelCheck
public import Papers.arxiv_2605_01721.ModelCheckPSPACE
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
import CslibFrontier.Foundations.Data.BitString.ShortWords
import Mathlib.Data.List.GetD
import Mathlib.Logic.Relation

/-!
# PSPACE Membership of Variable-Arity Parallel Composition LTL Model Checking

This module proves genuine Turing-machine `Cslib.Complexity.PSPACE` membership for variable-arity
asynchronous parallel composition LTL model checking `P ∥ Q₀ ∥ ⋯ ∥ Q_{n-1} ⊨ φ`
(`CompMCViolation` and `CompMCValid`), without materializing the exponential product state space.
States of `composeFin P Q` are represented as polynomial-length `List ℕ` state tuples, one-step
transitions are checked in polynomial time via a 4-Boolean left-fold matching `composeFin`, and
accepting lassos are decided in `PSPACE` via Savitch's algorithm.

## Main results

* `Papers.arxiv_2605_01721.checkCompMCWF_polyTime`: checking `CompMCInstance.WellFormed` is in `P`.
* `Papers.arxiv_2605_01721.compMCViolation_mem_PSPACE`: `CompMCViolation ∈ PSPACE encCompMC`.
* `Papers.arxiv_2605_01721.compMCValid_mem_PSPACE`: `CompMCValid ∈ PSPACE encCompMC`.
-/

public section

namespace Papers.arxiv_2605_01721

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: Polynomial-Time Certificates for the Composite Breakpoint Checker -/

section PolyTimeCompChecker

/-- Checking `CompMCInstance.WellFormed` is polynomial-time. -/
theorem checkCompMCWF_polyTime :
    ComputableInPolyTime CompMCInstance.checkWellFormed encCompMC encBool := by
  have hproto := encCompMC_proto_polyTime ComputableInPolyTime.id'
  have hcomps := encCompMC_comps_polyTime ComputableInPolyTime.id'
  have h1 : ComputableInPolyTime (fun inst : CompMCInstance => inst.proto.checkWellFormed)
      encCompMC encBool :=
    computableInPolyTime_checkWellFormed.comp hproto
  have h2 : ComputableInPolyTime
      (fun inst : CompMCInstance => inst.comps.all FinProcess.checkWellFormed)
      encCompMC encBool := by
    refine ComputableInPolyTime.allWith (encA := encFinProcess) (encP := encCompMC)
      (test := fun p : CompMCInstance × FinProcess => p.2.checkWellFormed)
      ?_ ComputableInPolyTime.id' hcomps
    exact computableInPolyTime_checkWellFormed.comp
      (ComputableInPolyTime.snd encCompMC encFinProcess)
  have h3 : ComputableInPolyTime
      (fun inst : CompMCInstance =>
        inst.comps.all fun Q => inst.proto.outputs.all fun a => !Q.outputs.contains a)
      encCompMC encBool := by
    refine ComputableInPolyTime.allWith (encA := encFinProcess) (encP := encCompMC)
      (test := fun p : CompMCInstance × FinProcess =>
        p.1.proto.outputs.all fun a => !p.2.outputs.contains a)
      ?_ ComputableInPolyTime.id' hcomps
    have hp1 := ComputableInPolyTime.fst encCompMC encFinProcess
    refine ComputableInPolyTime.allWith (encA := encNat)
      (encP := encPair encCompMC encFinProcess)
      (test := fun q : (CompMCInstance × FinProcess) × ℕ => !q.1.2.outputs.contains q.2)
      ?_ ComputableInPolyTime.id' (encFinProcess_outputs_polyTime (hproto.comp hp1))
    have hq1 := ComputableInPolyTime.fst (encPair encCompMC encFinProcess) encNat
    have hq2 := ComputableInPolyTime.snd (encPair encCompMC encFinProcess) encNat
    have hQ := (ComputableInPolyTime.snd encCompMC encFinProcess).comp hq1
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains (encFinProcess_outputs_polyTime hQ) hq2)
  let encE : (FinProcess × ℕ) ↪ List Bool := encPair encFinProcess encUnary
  have hzip : ComputableInPolyTime (fun inst : CompMCInstance => inst.comps.zipIdx)
      encCompMC (encList encE) :=
    (ComputableInPolyTime.zipIdx encFinProcess).comp hcomps
  have h4 : ComputableInPolyTime
      (fun inst : CompMCInstance =>
        inst.comps.zipIdx.all fun (Qi, i) =>
          inst.comps.zipIdx.all fun (Qj, j) =>
            decide (i = j) || Qi.outputs.all fun a => !Qj.outputs.contains a)
      encCompMC encBool := by
    refine ComputableInPolyTime.allWith (encA := encE) (encP := encCompMC)
      (test := fun p : CompMCInstance × (FinProcess × ℕ) =>
        p.1.comps.zipIdx.all fun (Qj, j) =>
          decide (p.2.2 = j) || p.2.1.outputs.all fun a => !Qj.outputs.contains a)
      ?_ ComputableInPolyTime.id' hzip
    have hzip2 : ComputableInPolyTime
        (fun p : CompMCInstance × (FinProcess × ℕ) => p.1.comps.zipIdx)
        (encPair encCompMC encE) (encList encE) :=
      hzip.comp (ComputableInPolyTime.fst encCompMC encE)
    refine ComputableInPolyTime.allWith (encA := encE) (encP := encPair encCompMC encE)
      (test := fun q : (CompMCInstance × (FinProcess × ℕ)) × (FinProcess × ℕ) =>
        decide (q.1.2.2 = q.2.2) || q.1.2.1.outputs.all fun a => !q.2.1.outputs.contains a)
      ?_ ComputableInPolyTime.id' hzip2
    let encQ := encPair (encPair encCompMC encE) encE
    have hq1 := ComputableInPolyTime.fst (encPair encCompMC encE) encE
    have hq2 := ComputableInPolyTime.snd (encPair encCompMC encE) encE
    have hQi_pair := (ComputableInPolyTime.snd encCompMC encE).comp hq1
    have hQi := (ComputableInPolyTime.fst encFinProcess encUnary).comp hQi_pair
    have hi := (ComputableInPolyTime.snd encFinProcess encUnary).comp hQi_pair
    have hj := (ComputableInPolyTime.snd encFinProcess encUnary).comp hq2
    have heq := ComputableInPolyTime.decide_eq' hi hj
    have hdisj : ComputableInPolyTime
        (fun q : (CompMCInstance × (FinProcess × ℕ)) × (FinProcess × ℕ) =>
          q.1.2.1.outputs.all fun a => !q.2.1.outputs.contains a)
        encQ encBool := by
      refine ComputableInPolyTime.allWith (encA := encNat) (encP := encQ)
        (test := fun r : ((CompMCInstance × (FinProcess × ℕ)) × (FinProcess × ℕ)) × ℕ =>
          !r.1.2.1.outputs.contains r.2)
        ?_ ComputableInPolyTime.id' (encFinProcess_outputs_polyTime hQi)
      have hr1 := ComputableInPolyTime.fst encQ encNat
      have hr2 := ComputableInPolyTime.snd encQ encNat
      have hQj := (ComputableInPolyTime.fst encFinProcess encUnary).comp (hq2.comp hr1)
      exact ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.contains (encFinProcess_outputs_polyTime hQj) hr2)
    exact heq.bool_or' hdisj
  have h5 : ComputableInPolyTime
      (fun inst : CompMCInstance =>
        inst.comps.all fun Q =>
          inst.proto.labels.all fun L₁ =>
            Q.labels.all fun L₂ => L₁.all fun p => !L₂.contains p)
      encCompMC encBool := by
    let encP1 := encPair encCompMC encFinProcess
    let encP2 := encPair encP1 (encList encNat)
    let encP3 := encPair encP2 (encList encNat)
    refine ComputableInPolyTime.allWith (encA := encFinProcess) (encP := encCompMC)
      (test := fun p : CompMCInstance × FinProcess =>
        p.1.proto.labels.all fun L₁ =>
          p.2.labels.all fun L₂ => L₁.all fun x => !L₂.contains x)
      ?_ ComputableInPolyTime.id' hcomps
    refine ComputableInPolyTime.allWith (encA := encList encNat) (encP := encP1)
      (test := fun q : (CompMCInstance × FinProcess) × List ℕ =>
        q.1.2.labels.all fun L₂ => q.2.all fun x => !L₂.contains x)
      ?_ ComputableInPolyTime.id'
      (encFinProcess_labels_polyTime
        (hproto.comp (ComputableInPolyTime.fst encCompMC encFinProcess)))
    refine ComputableInPolyTime.allWith (encA := encList encNat) (encP := encP2)
      (test := fun r : ((CompMCInstance × FinProcess) × List ℕ) × List ℕ =>
        r.1.2.all fun x => !r.2.contains x)
      ?_ ComputableInPolyTime.id'
      (encFinProcess_labels_polyTime
        ((ComputableInPolyTime.snd encCompMC encFinProcess).comp
          (ComputableInPolyTime.fst encP1 (encList encNat))))
    refine ComputableInPolyTime.allWith (encA := encNat) (encP := encP3)
      (test := fun z : (((CompMCInstance × FinProcess) × List ℕ) × List ℕ) × ℕ =>
        !z.1.2.contains z.2)
      ?_ ComputableInPolyTime.id'
      ((ComputableInPolyTime.snd encP1 (encList encNat)).comp
        (ComputableInPolyTime.fst encP2 (encList encNat)))
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains
        ((ComputableInPolyTime.snd encP2 (encList encNat)).comp
          (ComputableInPolyTime.fst encP3 encNat))
        (ComputableInPolyTime.snd encP3 encNat))
  have h6 : ComputableInPolyTime
      (fun inst : CompMCInstance =>
        inst.comps.zipIdx.all fun (Qi, i) =>
          inst.comps.zipIdx.all fun (Qj, j) =>
            decide (i = j) ||
              Qi.labels.all fun L₁ =>
                Qj.labels.all fun L₂ => L₁.all fun p => !L₂.contains p)
      encCompMC encBool := by
    refine ComputableInPolyTime.allWith (encA := encE) (encP := encCompMC)
      (test := fun p : CompMCInstance × (FinProcess × ℕ) =>
        p.1.comps.zipIdx.all fun (Qj, j) =>
          decide (p.2.2 = j) ||
            p.2.1.labels.all fun L₁ =>
              Qj.labels.all fun L₂ => L₁.all fun x => !L₂.contains x)
      ?_ ComputableInPolyTime.id' hzip
    have hzip2 : ComputableInPolyTime
        (fun p : CompMCInstance × (FinProcess × ℕ) => p.1.comps.zipIdx)
        (encPair encCompMC encE) (encList encE) :=
      hzip.comp (ComputableInPolyTime.fst encCompMC encE)
    refine ComputableInPolyTime.allWith (encA := encE) (encP := encPair encCompMC encE)
      (test := fun q : (CompMCInstance × (FinProcess × ℕ)) × (FinProcess × ℕ) =>
        decide (q.1.2.2 = q.2.2) ||
          q.1.2.1.labels.all fun L₁ =>
            q.2.1.labels.all fun L₂ => L₁.all fun x => !L₂.contains x)
      ?_ ComputableInPolyTime.id' hzip2
    let encQ := encPair (encPair encCompMC encE) encE
    let encQ1 := encPair encQ (encList encNat)
    let encQ2 := encPair encQ1 (encList encNat)
    have hq1 := ComputableInPolyTime.fst (encPair encCompMC encE) encE
    have hq2 := ComputableInPolyTime.snd (encPair encCompMC encE) encE
    have hQi_pair := (ComputableInPolyTime.snd encCompMC encE).comp hq1
    have hQi := (ComputableInPolyTime.fst encFinProcess encUnary).comp hQi_pair
    have hi := (ComputableInPolyTime.snd encFinProcess encUnary).comp hQi_pair
    have hj := (ComputableInPolyTime.snd encFinProcess encUnary).comp hq2
    have heq := ComputableInPolyTime.decide_eq' hi hj
    have hdisj : ComputableInPolyTime
        (fun q : (CompMCInstance × (FinProcess × ℕ)) × (FinProcess × ℕ) =>
          q.1.2.1.labels.all fun L₁ =>
            q.2.1.labels.all fun L₂ => L₁.all fun x => !L₂.contains x)
        encQ encBool := by
      refine ComputableInPolyTime.allWith (encA := encList encNat) (encP := encQ)
        (test := fun r :
            ((CompMCInstance × (FinProcess × ℕ)) × (FinProcess × ℕ)) × List ℕ =>
          r.1.2.1.labels.all fun L₂ => r.2.all fun x => !L₂.contains x)
        ?_ ComputableInPolyTime.id' (encFinProcess_labels_polyTime hQi)
      refine ComputableInPolyTime.allWith (encA := encList encNat) (encP := encQ1)
        (test := fun z :
            (((CompMCInstance × (FinProcess × ℕ)) × (FinProcess × ℕ)) × List ℕ) ×
              List ℕ =>
          z.1.2.all fun x => !z.2.contains x)
        ?_ ComputableInPolyTime.id'
        (encFinProcess_labels_polyTime
          ((ComputableInPolyTime.fst encFinProcess encUnary).comp
            (hq2.comp (ComputableInPolyTime.fst encQ (encList encNat)))))
      refine ComputableInPolyTime.allWith (encA := encNat) (encP := encQ2)
        (test := fun w :
            ((((CompMCInstance × (FinProcess × ℕ)) × (FinProcess × ℕ)) × List ℕ) ×
              List ℕ) × ℕ =>
          !w.1.2.contains w.2)
        ?_ ComputableInPolyTime.id'
        ((ComputableInPolyTime.snd encQ (encList encNat)).comp
          (ComputableInPolyTime.fst encQ1 (encList encNat)))
      exact ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.contains
          ((ComputableInPolyTime.snd encQ1 (encList encNat)).comp
            (ComputableInPolyTime.fst encQ2 encNat))
          (ComputableInPolyTime.snd encQ2 encNat))
    exact heq.bool_or' hdisj
  exact (((((h1.bool_and' h2).bool_and' h3).bool_and' h4).bool_and' h5).bool_and' h6).of_enc_eq
    fun _ => rfl

private theorem compStateValid_polyTime :
    ComputableInPolyTime
      (fun q : (FinProcess × List FinProcess) × List ℕ => compStateValid q.1.1 q.1.2 q.2)
      (encPair (encPair encFinProcess (encList encFinProcess)) (encList encUnary)) encBool := by
  let encP := encPair encFinProcess (encList encFinProcess)
  let encIn := encPair encP (encList encUnary)
  have hp := ComputableInPolyTime.fst encP (encList encUnary)
  have hs := ComputableInPolyTime.snd encP (encList encUnary)
  have hP := (ComputableInPolyTime.fst encFinProcess (encList encFinProcess)).comp hp
  have hQs := (ComputableInPolyTime.snd encFinProcess (encList encFinProcess)).comp hp
  have hslen := (ComputableInPolyTime.length_list encUnary).comp hs
  have hQlen := ((ComputableInPolyTime.length_list encFinProcess).comp hQs).unary_add'
    (ComputableInPolyTime.const 1)
  have h1 := ComputableInPolyTime.decide_eq' hslen hQlen
  have hshead := ComputableInPolyTime.listHeadDWithInput hs (ComputableInPolyTime.const 0)
  have hPlblLen := (ComputableInPolyTime.length_list (encList encNat)).comp
    (encFinProcess_labels_polyTime hP)
  have h2 := ComputableInPolyTime.unary_lt' hshead hPlblLen
  have hzip : ComputableInPolyTime
      (fun q : (FinProcess × List FinProcess) × List ℕ => q.1.2.zip q.2.tail)
      encIn (encList (encPair encFinProcess encUnary)) :=
    (ComputableInPolyTime.zip encFinProcess encUnary).comp
      (hQs.prod ((ComputableInPolyTime.listTail encUnary).comp hs))
  have h3 : ComputableInPolyTime
      (fun q : (FinProcess × List FinProcess) × List ℕ =>
        (q.1.2.zip q.2.tail).all fun p => decide (p.2 < p.1.labels.length))
      encIn encBool := by
    refine ComputableInPolyTime.allWith (encA := encPair encFinProcess encUnary) (encP := encIn)
      (test := fun r : ((FinProcess × List FinProcess) × List ℕ) × (FinProcess × ℕ) =>
        decide (r.2.2 < r.2.1.labels.length))
      ?_ ComputableInPolyTime.id' hzip
    have hr2 := ComputableInPolyTime.snd encIn (encPair encFinProcess encUnary)
    have hQ := (ComputableInPolyTime.fst encFinProcess encUnary).comp hr2
    have hsq := (ComputableInPolyTime.snd encFinProcess encUnary).comp hr2
    exact ComputableInPolyTime.unary_lt' hsq
      ((ComputableInPolyTime.length_list (encList encNat)).comp (encFinProcess_labels_polyTime hQ))
  exact ((h1.bool_and' h2).bool_and' h3).of_enc_eq fun _ => rfl

private theorem compInitState_polyTime :
    ComputableInPolyTime
      (fun p : FinProcess × List FinProcess => compInitState p.1 p.2)
      (encPair encFinProcess (encList encFinProcess)) (encList encNat) := by
  have hP := ComputableInPolyTime.fst encFinProcess (encList encFinProcess)
  have hQs := ComputableInPolyTime.snd encFinProcess (encList encFinProcess)
  have hinitP := encFinProcess_init_polyTime hP
  have hmap : ComputableInPolyTime
      (fun p : FinProcess × List FinProcess => p.2.map FinProcess.init)
      (encPair encFinProcess (encList encFinProcess)) (encList encNat) := by
    refine ComputableInPolyTime.mapWith (encA := encFinProcess) (encB := encNat)
      (encP := encPair encFinProcess (encList encFinProcess))
      (f := fun q : (FinProcess × List FinProcess) × FinProcess => q.2.init)
      ?_ ComputableInPolyTime.id' hQs
    exact encFinProcess_init_polyTime
      (ComputableInPolyTime.snd (encPair encFinProcess (encList encFinProcess)) encFinProcess)
  exact ((ComputableInPolyTime.cons encNat).comp (hinitP.prod hmap)).of_enc_eq fun _ => rfl

private theorem compLabelsAt_polyTime :
    ComputableInPolyTime
      (fun q : (FinProcess × List FinProcess) × List ℕ => compLabelsAt q.1.1 q.1.2 q.2)
      (encPair (encPair encFinProcess (encList encFinProcess)) (encList encUnary))
      (encList encNat) := by
  let encP := encPair encFinProcess (encList encFinProcess)
  let encIn := encPair encP (encList encUnary)
  have hp := ComputableInPolyTime.fst encP (encList encUnary)
  have hs := ComputableInPolyTime.snd encP (encList encUnary)
  have hP := (ComputableInPolyTime.fst encFinProcess (encList encFinProcess)).comp hp
  have hQs := (ComputableInPolyTime.snd encFinProcess (encList encFinProcess)).comp hp
  have hL0 := ComputableInPolyTime.listGetDWithInput
    (encFinProcess_labels_polyTime hP)
    (ComputableInPolyTime.listHeadDWithInput hs (ComputableInPolyTime.const 0)) []
  have hzip : ComputableInPolyTime
      (fun q : (FinProcess × List FinProcess) × List ℕ => q.1.2.zip q.2.tail)
      encIn (encList (encPair encFinProcess encUnary)) :=
    (ComputableInPolyTime.zip encFinProcess encUnary).comp
      (hQs.prod ((ComputableInPolyTime.listTail encUnary).comp hs))
  have hrest : ComputableInPolyTime
      (fun q : (FinProcess × List FinProcess) × List ℕ =>
        (q.1.2.zip q.2.tail).flatMap fun p => p.1.labels.getD p.2 [])
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWith (encA := encPair encFinProcess encUnary)
      (encB := encNat) (encP := encIn)
      (f := fun r : ((FinProcess × List FinProcess) × List ℕ) × (FinProcess × ℕ) =>
        r.2.1.labels.getD r.2.2 [])
      ?_ ComputableInPolyTime.id' hzip
    have hr2 := ComputableInPolyTime.snd encIn (encPair encFinProcess encUnary)
    exact ComputableInPolyTime.listGetDWithInput
      (encFinProcess_labels_polyTime ((ComputableInPolyTime.fst encFinProcess encUnary).comp hr2))
      ((ComputableInPolyTime.snd encFinProcess encUnary).comp hr2) []
  exact ((ComputableInPolyTime.listAppend encNat).comp (hL0.prod hrest)).of_enc_eq
    fun _ => rfl

private abbrev encTr : (ℕ × Option ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair (encOption encNat) encNat)

private theorem hasNoneTr_polyTime :
    ComputableInPolyTime
      (fun q : FinProcess × ℕ × ℕ => hasNoneTr q.1 q.2.1 q.2.2)
      (encPair encFinProcess (encPair encUnary encUnary)) encBool := by
  let encIn := encPair encFinProcess (encPair encUnary encUnary)
  have hR := ComputableInPolyTime.fst encFinProcess (encPair encUnary encUnary)
  refine ComputableInPolyTime.anyWith (encA := encTr) (encP := encIn)
    (test := fun p : (FinProcess × ℕ × ℕ) × (ℕ × Option ℕ × ℕ) =>
      decide (p.2.1 = p.1.2.1) && p.2.2.1.isNone && decide (p.2.2.2 = p.1.2.2))
    ?_ ComputableInPolyTime.id' (encFinProcess_transitions_polyTime hR)
  have hp1 := ComputableInPolyTime.fst encIn encTr
  have hp2 := ComputableInPolyTime.snd encIn encTr
  have hss := ComputableInPolyTime.snd encFinProcess (encPair encUnary encUnary)
  have hs := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.fst encUnary encUnary).comp (hss.comp hp1))
  have hs' := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.snd encUnary encUnary).comp (hss.comp hp1))
  have ht1 := (ComputableInPolyTime.fst encNat _).comp hp2
  have ht2 := (ComputableInPolyTime.snd encNat _).comp hp2
  have hta := (ComputableInPolyTime.fst (encOption encNat) encNat).comp ht2
  have hts2 := (ComputableInPolyTime.snd (encOption encNat) encNat).comp ht2
  exact (((ComputableInPolyTime.decide_eq' ht1 hs).bool_and'
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome hta))).bool_and'
    (ComputableInPolyTime.decide_eq' hts2 hs')).of_enc_eq fun p => by
      cases h : p.2.2.1 <;> simp [h]

private theorem hasSomeTr_polyTime :
    ComputableInPolyTime
      (fun q : (FinProcess × ℕ × ℕ) × ℕ => hasSomeTr q.1.1 q.1.2.1 q.2 q.1.2.2)
      (encPair (encPair encFinProcess (encPair encUnary encUnary)) encNat) encBool := by
  let encR := encPair encFinProcess (encPair encUnary encUnary)
  let encIn := encPair encR encNat
  have hr := ComputableInPolyTime.fst encR encNat
  have hR := (ComputableInPolyTime.fst encFinProcess (encPair encUnary encUnary)).comp hr
  refine ComputableInPolyTime.anyWith (encA := encTr) (encP := encIn)
    (test := fun p : ((FinProcess × ℕ × ℕ) × ℕ) × (ℕ × Option ℕ × ℕ) =>
      decide (p.2.1 = p.1.1.2.1) && decide (p.2.2.1 = some p.1.2) &&
        decide (p.2.2.2 = p.1.1.2.2))
    ?_ ComputableInPolyTime.id' (encFinProcess_transitions_polyTime hR)
  have hp1 := ComputableInPolyTime.fst encIn encTr
  have hp2 := ComputableInPolyTime.snd encIn encTr
  have hr' := hr.comp hp1
  have ha := (ComputableInPolyTime.snd encR encNat).comp hp1
  have hss := (ComputableInPolyTime.snd encFinProcess (encPair encUnary encUnary)).comp hr'
  have hs := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.fst encUnary encUnary).comp hss)
  have hs' := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.snd encUnary encUnary).comp hss)
  have ht1 := (ComputableInPolyTime.fst encNat _).comp hp2
  have ht2 := (ComputableInPolyTime.snd encNat _).comp hp2
  have hta := (ComputableInPolyTime.fst (encOption encNat) encNat).comp ht2
  have hts2 := (ComputableInPolyTime.snd (encOption encNat) encNat).comp ht2
  exact ((ComputableInPolyTime.decide_eq' ht1 hs).bool_and'
    (ComputableInPolyTime.decide_eq' hta
      ((ComputableInPolyTime.optionSome encNat).comp ha))).bool_and'
    (ComputableInPolyTime.decide_eq' hts2 hs')

private theorem compTauFoldStep_polyTime :
    ComputableInPolyTime
      (fun q : (Bool × Bool) × (FinProcess × ℕ × ℕ) => compTauFoldStep q.1 q.2)
      (encPair (encPair encBool encBool) (encPair encFinProcess (encPair encUnary encUnary)))
      (encPair encBool encBool) := by
  let encAcc := encPair encBool encBool
  let encItem := encPair encFinProcess (encPair encUnary encUnary)
  have hacc := ComputableInPolyTime.fst encAcc encItem
  have hitem := ComputableInPolyTime.snd encAcc encItem
  have ha1 := (ComputableInPolyTime.fst encBool encBool).comp hacc
  have ha2 := (ComputableInPolyTime.snd encBool encBool).comp hacc
  have hss := (ComputableInPolyTime.snd encFinProcess (encPair encUnary encUnary)).comp hitem
  have hs := (ComputableInPolyTime.fst encUnary encUnary).comp hss
  have hs' := (ComputableInPolyTime.snd encUnary encUnary).comp hss
  have hqEq := ComputableInPolyTime.decide_eq' hs' hs
  have hqTau := hasNoneTr_polyTime.comp hitem
  exact (((ha1.bool_and' hqEq).bool_or' (ha2.bool_and' hqTau))).prod (ha2.bool_and' hqEq)

private theorem compHasTauStep_polyTime :
    ComputableInPolyTime
      (fun q : (FinProcess × List FinProcess) × (List ℕ × List ℕ) =>
        compHasTauStep q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encFinProcess (encList encFinProcess))
        (encPair (encList encUnary) (encList encUnary))) encBool := by
  let encP := encPair encFinProcess (encList encFinProcess)
  let encSS := encPair (encList encUnary) (encList encUnary)
  let encIn := encPair encP encSS
  let encItem := encPair encFinProcess (encPair encUnary encUnary)
  let encAcc := encPair encBool encBool
  have hp := ComputableInPolyTime.fst encP encSS
  have hss := ComputableInPolyTime.snd encP encSS
  have hP := (ComputableInPolyTime.fst encFinProcess (encList encFinProcess)).comp hp
  have hQs := (ComputableInPolyTime.snd encFinProcess (encList encFinProcess)).comp hp
  have hs := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hss
  have hs' := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hss
  have hs0 := ComputableInPolyTime.listHeadDWithInput hs (ComputableInPolyTime.const 0)
  have hs'0 := ComputableInPolyTime.listHeadDWithInput hs' (ComputableInPolyTime.const 0)
  have hinit : ComputableInPolyTime
      (fun q : (FinProcess × List FinProcess) × (List ℕ × List ℕ) =>
        (hasNoneTr q.1.1 (q.2.1.headD 0) (q.2.2.headD 0),
          decide (q.2.2.headD 0 = q.2.1.headD 0)))
      encIn encAcc :=
    (hasNoneTr_polyTime.comp (hP.prod (hs0.prod hs'0))).prod
      (ComputableInPolyTime.decide_eq' hs'0 hs0)
  have hlist : ComputableInPolyTime
      (fun q : (FinProcess × List FinProcess) × (List ℕ × List ℕ) =>
        q.1.2.zip (q.2.1.tail.zip q.2.2.tail))
      encIn (encList encItem) :=
    (ComputableInPolyTime.zip encFinProcess (encPair encUnary encUnary)).comp
      (hQs.prod ((ComputableInPolyTime.zip encUnary encUnary).comp
        (((ComputableInPolyTime.listTail encUnary).comp hs).prod
          ((ComputableInPolyTime.listTail encUnary).comp hs'))))
  have hfold : ComputableInPolyTime
      (fun q : (FinProcess × List FinProcess) × (List ℕ × List ℕ) =>
        (q.1.2.zip (q.2.1.tail.zip q.2.2.tail)).foldl compTauFoldStep
          (hasNoneTr q.1.1 (q.2.1.headD 0) (q.2.2.headD 0),
            decide (q.2.2.headD 0 = q.2.1.headD 0)))
      encIn encAcc :=
    ComputableInPolyTime.foldl' hlist hinit compTauFoldStep_polyTime
      (B := fun _ => 4) (PolyBounded.const 4) fun x i _ => by
        simp only [encAcc, length_encPair, encBool_apply, List.length_singleton]
        omega
  exact (ComputableInPolyTime.fst encBool encBool).comp hfold

private theorem compVisFoldStep_polyTime :
    ComputableInPolyTime
      (fun q : (ℕ × ((Bool × Bool) × (Bool × Bool))) × (FinProcess × ℕ × ℕ) =>
        compVisFoldStep q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encPair (encPair encBool encBool) (encPair encBool encBool)))
        (encPair encFinProcess (encPair encUnary encUnary)))
      (encPair (encPair encBool encBool) (encPair encBool encBool)) := by
  let encBB := encPair encBool encBool
  let encAcc := encPair encBB encBB
  let encItem := encPair encFinProcess (encPair encUnary encUnary)
  let encParAcc := encPair encNat encAcc
  have hpa := ComputableInPolyTime.fst encParAcc encItem
  have hitem := ComputableInPolyTime.snd encParAcc encItem
  have ha := (ComputableInPolyTime.fst encNat encAcc).comp hpa
  have hacc := (ComputableInPolyTime.snd encNat encAcc).comp hpa
  have h1 := (ComputableInPolyTime.fst encBB encBB).comp hacc
  have h2 := (ComputableInPolyTime.snd encBB encBB).comp hacc
  have htrAcc := (ComputableInPolyTime.fst encBool encBool).comp h1
  have heqAcc := (ComputableInPolyTime.snd encBool encBool).comp h1
  have hinAcc := (ComputableInPolyTime.fst encBool encBool).comp h2
  have houtAcc := (ComputableInPolyTime.snd encBool encBool).comp h2
  have hQ := (ComputableInPolyTime.fst encFinProcess (encPair encUnary encUnary)).comp hitem
  have hss := (ComputableInPolyTime.snd encFinProcess (encPair encUnary encUnary)).comp hitem
  have hsq := (ComputableInPolyTime.fst encUnary encUnary).comp hss
  have hsq' := (ComputableInPolyTime.snd encUnary encUnary).comp hss
  have hqTr := hasSomeTr_polyTime.comp (hitem.prod ha)
  have hqEq := ComputableInPolyTime.decide_eq' hsq' hsq
  have hqIn := ComputableInPolyTime.contains (encFinProcess_inputs_polyTime hQ) ha
  have hqOut := ComputableInPolyTime.contains (encFinProcess_outputs_polyTime hQ) ha
  have hc1 := ((htrAcc.bool_and' hqEq).bool_and'
    (ComputableInPolyTime.bool_not.comp (hqIn.bool_or' hqOut))).bool_or'
    ((hqTr.bool_and' heqAcc).bool_and'
      (ComputableInPolyTime.bool_not.comp (hinAcc.bool_or' houtAcc)))
  have hc2 := (htrAcc.bool_and' hqTr).bool_and'
    ((houtAcc.bool_and' hqIn).bool_or' (hqOut.bool_and' hinAcc))
  have hNewTr := hc1.bool_or' hc2
  have hNewEq := heqAcc.bool_and' hqEq
  have hNewIn := (hinAcc.bool_or' hqIn).bool_and'
    (ComputableInPolyTime.bool_not.comp (houtAcc.bool_or' hqOut))
  have hNewOut := houtAcc.bool_or' hqOut
  exact ((hNewTr.prod hNewEq).prod (hNewIn.prod hNewOut)).of_enc_eq fun _ => rfl

private theorem compHasVisStepAt_polyTime :
    ComputableInPolyTime
      (fun q : ((FinProcess × List FinProcess) × (List ℕ × List ℕ)) × ℕ =>
        compHasVisStepAt q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair (encPair encFinProcess (encList encFinProcess))
        (encPair (encList encUnary) (encList encUnary))) encNat) encBool := by
  let encP := encPair encFinProcess (encList encFinProcess)
  let encSS := encPair (encList encUnary) (encList encUnary)
  let encBase := encPair encP encSS
  let encIn := encPair encBase encNat
  let encBB := encPair encBool encBool
  let encAcc := encPair encBB encBB
  let encItem := encPair encFinProcess (encPair encUnary encUnary)
  have hbase := ComputableInPolyTime.fst encBase encNat
  have ha := ComputableInPolyTime.snd encBase encNat
  have hp := (ComputableInPolyTime.fst encP encSS).comp hbase
  have hss := (ComputableInPolyTime.snd encP encSS).comp hbase
  have hP := (ComputableInPolyTime.fst encFinProcess (encList encFinProcess)).comp hp
  have hQs := (ComputableInPolyTime.snd encFinProcess (encList encFinProcess)).comp hp
  have hs := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hss
  have hs' := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hss
  have hs0 := ComputableInPolyTime.listHeadDWithInput hs (ComputableInPolyTime.const 0)
  have hs'0 := ComputableInPolyTime.listHeadDWithInput hs' (ComputableInPolyTime.const 0)
  have hinit : ComputableInPolyTime
      (fun q : ((FinProcess × List FinProcess) × (List ℕ × List ℕ)) × ℕ =>
        ((hasSomeTr q.1.1.1 (q.1.2.1.headD 0) q.2 (q.1.2.2.headD 0),
          decide (q.1.2.2.headD 0 = q.1.2.1.headD 0)),
          (q.1.1.1.inputs.contains q.2, q.1.1.1.outputs.contains q.2)))
      encIn encAcc :=
    ((hasSomeTr_polyTime.comp ((hP.prod (hs0.prod hs'0)).prod ha)).prod
      (ComputableInPolyTime.decide_eq' hs'0 hs0)).prod
      ((ComputableInPolyTime.contains (encFinProcess_inputs_polyTime hP) ha).prod
        (ComputableInPolyTime.contains (encFinProcess_outputs_polyTime hP) ha))
  have hlist : ComputableInPolyTime
      (fun q : ((FinProcess × List FinProcess) × (List ℕ × List ℕ)) × ℕ =>
        q.1.1.2.zip (q.1.2.1.tail.zip q.1.2.2.tail))
      encIn (encList encItem) :=
    (ComputableInPolyTime.zip encFinProcess (encPair encUnary encUnary)).comp
      (hQs.prod ((ComputableInPolyTime.zip encUnary encUnary).comp
        (((ComputableInPolyTime.listTail encUnary).comp hs).prod
          ((ComputableInPolyTime.listTail encUnary).comp hs'))))
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encItem) (encL := encList encItem) (encP := encNat) (encB := encAcc)
    (step := fun a acc item => compVisFoldStep a acc item)
    ha hlist hinit compVisFoldStep_polyTime (growth := fun _ => 0) (PolyBounded.const 0)
    fun _ acc _ _ => by
      simp only [encAcc, encBB, length_encPair, encBool_apply, List.length_singleton]
      omega
  have hres := (ComputableInPolyTime.fst encBool encBool).comp
    ((ComputableInPolyTime.fst encBB encBB).comp hfold)
  exact hres.of_enc_eq fun _ => rfl

private theorem compAllActions_polyTime :
    ComputableInPolyTime
      (fun p : FinProcess × List FinProcess => compAllActions p.1 p.2)
      (encPair encFinProcess (encList encFinProcess)) (encList encNat) := by
  let encP := encPair encFinProcess (encList encFinProcess)
  let encQ := encPair encP encFinProcess
  have hP := ComputableInPolyTime.fst encFinProcess (encList encFinProcess)
  have hQs := ComputableInPolyTime.snd encFinProcess (encList encFinProcess)
  have hlist := (ComputableInPolyTime.cons encFinProcess).comp (hP.prod hQs)
  have htr : ComputableInPolyTime
      (fun q : (FinProcess × List FinProcess) × FinProcess =>
        q.2.transitions.flatMap fun t => t.2.1.toList)
      encQ (encList encNat) := by
    refine ComputableInPolyTime.flatMapWith (encA := encTr) (encB := encNat) (encP := encQ)
      (f := fun p :
          ((FinProcess × List FinProcess) × FinProcess) × (ℕ × Option ℕ × ℕ) =>
        p.2.2.1.toList)
      ?_ ComputableInPolyTime.id'
      (encFinProcess_transitions_polyTime (ComputableInPolyTime.snd encP encFinProcess))
    have ht := ComputableInPolyTime.snd encQ encTr
    have hopt := (ComputableInPolyTime.fst (encOption encNat) encNat).comp
      ((ComputableInPolyTime.snd encNat _).comp ht)
    have hbody : ComputableInPolyTime
        (fun z :
            (((FinProcess × List FinProcess) × FinProcess) × (ℕ × Option ℕ × ℕ)) × ℕ =>
          [z.2])
        (encPair (encPair encQ encTr) encNat) (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.snd (encPair encQ encTr) encNat).prod
          (ComputableInPolyTime.const []))
    have helim := ComputableInPolyTime.optionElimWithInput
      (value := fun p :
          ((FinProcess × List FinProcess) × FinProcess) × (ℕ × Option ℕ × ℕ) => p.2.2.1)
      (fallback := fun _ => ([] : List ℕ))
      (body := fun _ a => [a])
      hopt (ComputableInPolyTime.const []) hbody
    exact helim.of_enc_eq fun p => by cases p.2.2.1 <;> rfl
  exact (ComputableInPolyTime.flatMapWith htr ComputableInPolyTime.id' hlist).of_enc_eq
    fun _ => rfl

private theorem compHasUnlabelledStep_polyTime :
    ComputableInPolyTime
      (fun q : (FinProcess × List FinProcess) × (List ℕ × List ℕ) =>
        compHasUnlabelledStep q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encFinProcess (encList encFinProcess))
        (encPair (encList encUnary) (encList encUnary))) encBool := by
  let encP := encPair encFinProcess (encList encFinProcess)
  let encSS := encPair (encList encUnary) (encList encUnary)
  let encIn := encPair encP encSS
  have hp := ComputableInPolyTime.fst encP encSS
  have htau := compHasTauStep_polyTime
  have hacts := compAllActions_polyTime.comp hp
  have hvis : ComputableInPolyTime
      (fun q : (FinProcess × List FinProcess) × (List ℕ × List ℕ) =>
        (compAllActions q.1.1 q.1.2).any fun a =>
          compHasVisStepAt q.1.1 q.1.2 q.2.1 q.2.2 a)
      encIn encBool :=
    ComputableInPolyTime.anyWith (encA := encNat) (encP := encIn)
      (test := fun p : ((FinProcess × List FinProcess) × (List ℕ × List ℕ)) × ℕ =>
        compHasVisStepAt p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      compHasVisStepAt_polyTime ComputableInPolyTime.id' hacts
  exact (htau.bool_or' hvis).of_enc_eq fun _ => rfl

private abbrev CompStepArgs : Type := CompMCInstance × CompProdCfg × CompProdCfg
private abbrev encCompStepArgs : CompStepArgs ↪ List Bool :=
  encPair encCompMC (encPair encCompProdCfg encCompProdCfg)

private def compCfgToProdCfg (c : CompProdCfg) : ProdCfg :=
  ⟨c.isInit, 0, c.xBits, c.uBits, c.dBits⟩

private theorem compCfgToProdCfg_polyTime :
    ComputableInPolyTime compCfgToProdCfg encCompProdCfg encProdCfg :=
  encProdCfg_mk_polyTime
    (encCompProdCfg_isInit_polyTime ComputableInPolyTime.id')
    (ComputableInPolyTime.const 0)
    (encCompProdCfg_xBits_polyTime ComputableInPolyTime.id')
    (encCompProdCfg_uBits_polyTime ComputableInPolyTime.id')
    (encCompProdCfg_dBits_polyTime ComputableInPolyTime.id')

private theorem compInitScanFold_polyTime :
    ComputableInPolyTime
      (fun q : CompMCInstance × CompProdCfg =>
        (q.1.formula.tokens.reverse.zipIdx).foldl
          (initScanStep (compLabelsAt q.1.proto q.1.comps q.2.stateIdxs) q.2.xBits q.2.uBits)
          ([], true))
      (encPair encCompMC encCompProdCfg) encInitAcc := by
  let encQ := encPair encCompMC encCompProdCfg
  have hI := ComputableInPolyTime.fst encCompMC encCompProdCfg
  have hc := ComputableInPolyTime.snd encCompMC encCompProdCfg
  have hP := encCompMC_proto_polyTime hI
  have hQs := encCompMC_comps_polyTime hI
  have hφ := encCompMC_formula_polyTime hI
  have hL := compLabelsAt_polyTime.comp ((hP.prod hQs).prod (encCompProdCfg_stateIdxs_polyTime hc))
  have hpar : ComputableInPolyTime
      (fun q : CompMCInstance × CompProdCfg =>
        (compLabelsAt q.1.proto q.1.comps q.2.stateIdxs, q.2.xBits, q.2.uBits))
      encQ encInitPar :=
    hL.prod ((encCompProdCfg_xBits_polyTime hc).prod (encCompProdCfg_uBits_polyTime hc))
  have hlist : ComputableInPolyTime
      (fun q : CompMCInstance × CompProdCfg => q.1.formula.tokens.reverse.zipIdx)
      encQ (encList encTokIdx) :=
    (ComputableInPolyTime.zipIdx encLTLToken).comp
      ((ComputableInPolyTime.listReverse encLTLToken).comp (tokens_polyTime.comp hφ))
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encTokIdx) (encL := encList encTokIdx) (encP := encInitPar) (encB := encInitAcc)
    (step := fun p acc item => initScanStep p.1 p.2.1 p.2.2 acc item)
    hpar hlist (ComputableInPolyTime.const ([], true)) initScanStep_polyTime
    (growth := fun _ => 6) (PolyBounded.const 6)
    fun _ acc item _ => length_initScanStep_le _ _ _ acc item
  exact hfold.of_enc_eq fun _ => rfl

private theorem compScanFold_polyTime :
    ComputableInPolyTime
      (fun q : CompStepArgs =>
        (q.1.formula.tokens.reverse.zipIdx).foldl
          (scanStep
            (compLabelsAt q.1.proto q.1.comps q.2.1.stateIdxs)
            (compLabelsAt q.1.proto q.1.comps q.2.2.stateIdxs)
            q.2.1.xBits q.2.1.uBits q.2.1.dBits
            q.2.2.xBits q.2.2.uBits q.2.2.dBits (q.2.1.dBits.all fun b => !b))
          ([], [], true))
      encCompStepArgs encScanAcc := by
  have hI := ComputableInPolyTime.fst encCompMC (encPair encCompProdCfg encCompProdCfg)
  have hcc := ComputableInPolyTime.snd encCompMC (encPair encCompProdCfg encCompProdCfg)
  have hP := encCompMC_proto_polyTime hI
  have hQs := encCompMC_comps_polyTime hI
  have hφ := encCompMC_formula_polyTime hI
  have hc := (ComputableInPolyTime.fst encCompProdCfg encCompProdCfg).comp hcc
  have hc' := (ComputableInPolyTime.snd encCompProdCfg encCompProdCfg).comp hcc
  have hPQs := hP.prod hQs
  have hL := compLabelsAt_polyTime.comp (hPQs.prod (encCompProdCfg_stateIdxs_polyTime hc))
  have hL' := compLabelsAt_polyTime.comp (hPQs.prod (encCompProdCfg_stateIdxs_polyTime hc'))
  have hdE := bitsAllNot_polyTime (encCompProdCfg_dBits_polyTime hc)
  have hpc := compCfgToProdCfg_polyTime.comp hc
  have hpc' := compCfgToProdCfg_polyTime.comp hc'
  have hpar : ComputableInPolyTime
      (fun q : CompStepArgs =>
        ((compLabelsAt q.1.proto q.1.comps q.2.1.stateIdxs,
          compLabelsAt q.1.proto q.1.comps q.2.2.stateIdxs),
          (compCfgToProdCfg q.2.1, compCfgToProdCfg q.2.2), q.2.1.dBits.all fun b => !b))
      encCompStepArgs encScanPar :=
    (hL.prod hL').prod ((hpc.prod hpc').prod hdE)
  have hlist : ComputableInPolyTime
      (fun q : CompStepArgs => q.1.formula.tokens.reverse.zipIdx)
      encCompStepArgs (encList encTokIdx) :=
    (ComputableInPolyTime.zipIdx encLTLToken).comp
      ((ComputableInPolyTime.listReverse encLTLToken).comp (tokens_polyTime.comp hφ))
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encTokIdx) (encL := encList encTokIdx) (encP := encScanPar) (encB := encScanAcc)
    (step := fun p acc item =>
      scanStep p.1.1 p.1.2 p.2.1.1.xBits p.2.1.1.uBits p.2.1.1.dBits
        p.2.1.2.xBits p.2.1.2.uBits p.2.1.2.dBits p.2.2 acc item)
    hpar hlist (ComputableInPolyTime.const ([], [], true)) scanStep_polyTime
    (growth := fun _ => 12) (PolyBounded.const 12)
    fun _ acc item _ => length_scanStep_le _ _ _ _ _ _ _ _ _ acc item
  exact hfold.of_enc_eq fun _ => rfl

private theorem compIsAcceptCfg_polyTime :
    ComputableInPolyTime (fun q : CompMCInstance × CompProdCfg => compIsAcceptCfg q.1 q.2)
      (encPair encCompMC encCompProdCfg) encBool := by
  have hI := ComputableInPolyTime.fst encCompMC encCompProdCfg
  have hc := ComputableInPolyTime.snd encCompMC encCompProdCfg
  have hP := encCompMC_proto_polyTime hI
  have hQs := encCompMC_comps_polyTime hI
  have hφ := encCompMC_formula_polyTime hI
  have hN := (ComputableInPolyTime.length_list encLTLToken).comp (tokens_polyTime.comp hφ)
  have h1 := ComputableInPolyTime.bool_not.comp (encCompProdCfg_isInit_polyTime hc)
  have h2 := compStateValid_polyTime.comp
    ((hP.prod hQs).prod (encCompProdCfg_stateIdxs_polyTime hc))
  have h3 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encCompProdCfg_xBits_polyTime hc)) hN
  have h4 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encCompProdCfg_uBits_polyTime hc)) hN
  have h5 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encCompProdCfg_dBits_polyTime hc)) hN
  have h6 := bitsAllNot_polyTime (encCompProdCfg_dBits_polyTime hc)
  exact (((((h1.bool_and' h2).bool_and' h3).bool_and' h4).bool_and' h5).bool_and' h6).of_enc_eq
    fun _ => rfl

private theorem checkCompProdStep_polyTime :
    ComputableInPolyTime (fun q : CompStepArgs => checkCompProdStep q.1 q.2.1 q.2.2)
      encCompStepArgs encBool := by
  have hI := ComputableInPolyTime.fst encCompMC (encPair encCompProdCfg encCompProdCfg)
  have hcc := ComputableInPolyTime.snd encCompMC (encPair encCompProdCfg encCompProdCfg)
  have hP := encCompMC_proto_polyTime hI
  have hQs := encCompMC_comps_polyTime hI
  have hφ := encCompMC_formula_polyTime hI
  have hc := (ComputableInPolyTime.fst encCompProdCfg encCompProdCfg).comp hcc
  have hc' := (ComputableInPolyTime.snd encCompProdCfg encCompProdCfg).comp hcc
  have hPQs := hP.prod hQs
  have hs := encCompProdCfg_stateIdxs_polyTime hc
  have hs' := encCompProdCfg_stateIdxs_polyTime hc'
  have hN := (ComputableInPolyTime.length_list encLTLToken).comp (tokens_polyTime.comp hφ)
  have hNotInit' := ComputableInPolyTime.bool_not.comp (encCompProdCfg_isInit_polyTime hc')
  have hValid' := compStateValid_polyTime.comp (hPQs.prod hs')
  have hxLen := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encCompProdCfg_xBits_polyTime hc)) hN
  have huLen := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encCompProdCfg_uBits_polyTime hc)) hN
  have hdLen := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encCompProdCfg_dBits_polyTime hc)) hN
  have hxLen' := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encCompProdCfg_xBits_polyTime hc')) hN
  have huLen' := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encCompProdCfg_uBits_polyTime hc')) hN
  have hdLen' := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encCompProdCfg_dBits_polyTime hc')) hN
  -- Branch 1: `c.isInit = true`
  have hEq0 := ComputableInPolyTime.decide_eq' hc (ComputableInPolyTime.const compInitCfg)
  have hs'Bin : ComputableInPolyTime (fun q : CompStepArgs => q.2.2.stateIdxs)
      encCompStepArgs (encList encNat) := by
    have hm := ComputableInPolyTime.mapWith (encA := encUnary) (encB := encNat)
      (encP := encBool) (f := fun p : Bool × ℕ => p.2)
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encBool encUnary))
      (ComputableInPolyTime.const true) hs'
    exact hm.of_enc_eq fun q => by simp
  have hInitStEq := ComputableInPolyTime.decide_eq' hs'Bin (compInitState_polyTime.comp hPQs)
  have hdE' := bitsAllNot_polyTime (encCompProdCfg_dBits_polyTime hc')
  have hInitFold := compInitScanFold_polyTime.comp (hI.prod hc')
  have hInitOk := ((ComputableInPolyTime.snd (encList encBool) encBool).comp hInitFold).bool_and'
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.listHeadDWithInput
        ((ComputableInPolyTime.fst (encList encBool) encBool).comp hInitFold)
        (ComputableInPolyTime.const false)))
  have hBranch1 :=
    (((((((hEq0.bool_and' hNotInit').bool_and' hInitStEq).bool_and' hValid').bool_and'
      hxLen').bool_and' huLen').bool_and' hdLen').bool_and' hdE').bool_and' hInitOk
  -- Branch 2: `c.isInit = false`
  have hValid := compStateValid_polyTime.comp (hPQs.prod hs)
  have hStep := compHasUnlabelledStep_polyTime.comp (hPQs.prod (hs.prod hs'))
  have hScanOk : ComputableInPolyTime
      (fun q : CompStepArgs =>
        ((q.1.formula.tokens.reverse.zipIdx).foldl
          (scanStep
            (compLabelsAt q.1.proto q.1.comps q.2.1.stateIdxs)
            (compLabelsAt q.1.proto q.1.comps q.2.2.stateIdxs)
            q.2.1.xBits q.2.1.uBits q.2.1.dBits
            q.2.2.xBits q.2.2.uBits q.2.2.dBits (q.2.1.dBits.all fun b => !b))
          ([], [], true)).2.2)
      encCompStepArgs encBool :=
    (ComputableInPolyTime.snd (encList encBool) encBool).comp
      ((ComputableInPolyTime.snd (encList encBool) (encPair (encList encBool) encBool)).comp
        compScanFold_polyTime)
  have hBranch2 :=
    (((((((((hNotInit'.bool_and' hValid).bool_and' hValid').bool_and' hStep).bool_and'
      hxLen).bool_and' huLen).bool_and' hdLen).bool_and' hxLen').bool_and' huLen').bool_and'
      hdLen').bool_and' hScanOk
  exact (ComputableInPolyTime.ite (encCompProdCfg_isInit_polyTime hc) hBranch1 hBranch2).of_enc_eq
    fun _ => rfl

end PolyTimeCompChecker

/-! ### Part 2: `PSPACE` Membership of `CompMCViolation` and `CompMCValid` via Savitch -/

section CompModelCheckPSPACE

private def compProdCfgDecoder : Decoder encCompProdCfg :=
  (Decoder.pair Decoder.bool
    (Decoder.pair (Decoder.list Decoder.unary)
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)))).map
    (fun t => CompProdCfg.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    (fun c => (c.isInit, c.stateIdxs, c.xBits, c.uBits, c.dBits))
    (fun c => by cases c; rfl)
    (fun _ => rfl)

private def compDecodeCfg (w : List Bool) : CompProdCfg :=
  compProdCfgDecoder.decode (unframe w)

private def compCfgWidth (I : CompMCInstance) : ℕ :=
  2 * compCfgBudget I + 1

private def compCfgWord (I : CompMCInstance) (c : CompProdCfg) : List Bool :=
  Cslib.BitString.padWord (compCfgBudget I) (encCompProdCfg c)

private theorem decodeCfg_compCfgWord (I : CompMCInstance) (c : CompProdCfg) :
    compDecodeCfg (compCfgWord I c) = c := by
  simp only [compDecodeCfg, compCfgWord, Cslib.BitString.padWord, unframe_frame_append,
    compProdCfgDecoder.decode_enc]

private theorem length_compCfgWord {I : CompMCInstance} {c : CompProdCfg}
    (hb : (encCompProdCfg c).length ≤ compCfgBudget I) :
    (compCfgWord I c).length = compCfgWidth I := by
  simp only [compCfgWord, compCfgWidth, Cslib.BitString.length_padWord hb]

private def compWordEdge (I : CompMCInstance) (a b : List Bool) : Bool :=
  decide (a = compCfgWord I (compDecodeCfg a)) &&
    decide (b = compCfgWord I (compDecodeCfg b)) &&
    checkCompProdStep I (compDecodeCfg a) (compDecodeCfg b)

private def compCycleEdge (I : CompMCInstance) (a b : List Bool) : Bool :=
  !a.isEmpty && b.headD false && compWordEdge I a.tail b.tail

private def CompWordStep (I : CompMCInstance) (a b : List Bool) : Prop :=
  a.length = compCfgWidth I ∧ b.length = compCfgWidth I ∧ compWordEdge I a b = true

private def CompCycleStep (I : CompMCInstance) (a b : List Bool) : Prop :=
  a.length = compCfgWidth I + 1 ∧ b.length = compCfgWidth I + 1 ∧ compCycleEdge I a b = true

private theorem compWordEdge_compCfgWord_iff (I : CompMCInstance) (c : CompProdCfg)
    (b : List Bool) :
    compWordEdge I (compCfgWord I c) b = true ↔
      ∃ c', b = compCfgWord I c' ∧ checkCompProdStep I c c' = true := by
  simp only [compWordEdge, decodeCfg_compCfgWord, decide_true, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hb, hstep⟩
    exact ⟨compDecodeCfg b, hb, hstep⟩
  · rintro ⟨c', rfl, hstep⟩
    rw [decodeCfg_compCfgWord]
    exact ⟨rfl, hstep⟩

private theorem compWordStep_compCfgWord_iff (I : CompMCInstance) {c : CompProdCfg}
    (hc : (encCompProdCfg c).length ≤ compCfgBudget I) (b : List Bool) :
    CompWordStep I (compCfgWord I c) b ↔
      ∃ c', b = compCfgWord I c' ∧ checkCompProdStep I c c' = true := by
  constructor
  · intro h
    exact (compWordEdge_compCfgWord_iff I c b).mp h.2.2
  · rintro ⟨c', rfl, hstep⟩
    exact ⟨length_compCfgWord hc, length_compCfgWord (length_encCompProdCfg_le_of_step hstep).2,
      (compWordEdge_compCfgWord_iff I c _).mpr ⟨c', rfl, hstep⟩⟩

private theorem reflTransGen_compWordStep_iff (I : CompMCInstance) {c : CompProdCfg}
    (hc : (encCompProdCfg c).length ≤ compCfgBudget I) (w : List Bool) :
    Relation.ReflTransGen (CompWordStep I) (compCfgWord I c) w ↔
      ∃ c', w = compCfgWord I c' ∧
        Relation.ReflTransGen (fun a b => checkCompProdStep I a b = true) c c' := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨c, rfl, .refl⟩
    | @tail _ v _ hstep ih =>
      rcases ih with ⟨c₁, rfl, hr₁⟩
      have hc₁ : (encCompProdCfg c₁).length ≤ compCfgBudget I := by
        cases hr₁ with
        | refl => exact hc
        | tail _ hs => exact (length_encCompProdCfg_le_of_step hs).2
      obtain ⟨c₂, rfl, hs₂⟩ := (compWordStep_compCfgWord_iff I hc₁ v).mp hstep
      exact ⟨c₂, rfl, hr₁.tail hs₂⟩
  · rintro ⟨c', rfl, hr⟩
    induction hr with
    | refl => exact .refl
    | @tail c₁ c₂ hr₁ hs ih =>
      have hc₁ : (encCompProdCfg c₁).length ≤ compCfgBudget I := by
        cases hr₁ with
        | refl => exact hc
        | tail _ hs' => exact (length_encCompProdCfg_le_of_step hs').2
      exact ih.tail ((compWordStep_compCfgWord_iff I hc₁ _).mpr ⟨c₂, rfl, hs⟩)

private theorem transGen_compWordStep_iff (I : CompMCInstance) {c : CompProdCfg}
    (hc : (encCompProdCfg c).length ≤ compCfgBudget I) :
    Relation.TransGen (CompWordStep I) (compCfgWord I c) (compCfgWord I c) ↔
      Relation.TransGen (fun a b => checkCompProdStep I a b = true) c c := by
  constructor
  · intro ht
    cases ht with
    | single h1 =>
      obtain ⟨c', heq, hstep⟩ := (compWordStep_compCfgWord_iff I hc _).mp h1
      have : c' = c := by
        have h := congrArg compDecodeCfg heq
        simpa only [decodeCfg_compCfgWord] using h.symm
      subst this
      exact .single hstep
    | @tail b _ hcb hbc =>
      obtain ⟨c₁, rfl, hrc₁⟩ :=
        (reflTransGen_compWordStep_iff I hc b).mp (Relation.TransGen.to_reflTransGen hcb)
      have hc₁ : (encCompProdCfg c₁).length ≤ compCfgBudget I := by
        cases hrc₁ with
        | refl => exact hc
        | tail _ hs => exact (length_encCompProdCfg_le_of_step hs).2
      obtain ⟨c₂, heq, hstep⟩ := (compWordStep_compCfgWord_iff I hc₁ _).mp hbc
      have : c₂ = c := by
        have h := congrArg compDecodeCfg heq
        simpa only [decodeCfg_compCfgWord] using h.symm
      subst this
      exact Relation.TransGen.tail' hrc₁ hstep
  · intro ht
    cases ht with
    | single hstep =>
      exact .single ((compWordStep_compCfgWord_iff I hc _).mpr ⟨c, rfl, hstep⟩)
    | @tail c₁ _ hpre hstep =>
      have hrt := (reflTransGen_compWordStep_iff I hc (compCfgWord I c₁)).mpr
        ⟨c₁, rfl, hpre.to_reflTransGen⟩
      have hc₁ : (encCompProdCfg c₁).length ≤ compCfgBudget I := by
        cases hpre with
        | single hs => exact (length_encCompProdCfg_le_of_step hs).2
        | tail _ hs => exact (length_encCompProdCfg_le_of_step hs).2
      exact Relation.TransGen.tail' hrt ((compWordStep_compCfgWord_iff I hc₁ _).mpr ⟨c, rfl, hstep⟩)

private theorem compCycleStep_iff (I : CompMCInstance) (u v : List Bool) :
    CompCycleStep I u v ↔
      ∃ (f : Bool) (a b : List Bool),
        u = f :: a ∧ v = true :: b ∧ CompWordStep I a b := by
  constructor
  · rintro ⟨hu, hv, hedge⟩
    cases u with
    | nil => simp [compCycleEdge] at hedge
    | cons f a =>
      cases v with
      | nil => simp [compCycleEdge] at hedge
      | cons g b =>
        simp only [compCycleEdge, List.isEmpty_cons, Bool.not_false, List.headD_cons,
          Bool.true_and, List.tail_cons, Bool.and_eq_true] at hedge
        rcases hedge with ⟨rfl, hw⟩
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
        exact ⟨f, a, b, rfl, rfl, hu, hv, hw⟩
  · rintro ⟨f, a, b, rfl, rfl, ha, hb, hw⟩
    refine ⟨by simp [ha], by simp [hb], ?_⟩
    simp [compCycleEdge, hw]

private theorem reflTransGen_compCycleStep_iff (I : CompMCInstance) (w : List Bool) :
    Relation.ReflTransGen (CompCycleStep I) (false :: w) (true :: w) ↔
      Relation.TransGen (CompWordStep I) w w := by
  have hlift : ∀ a b, Relation.ReflTransGen (CompWordStep I) a b →
      Relation.ReflTransGen (CompCycleStep I) (true :: a) (true :: b) := by
    intro a b hr
    induction hr with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      exact ih.tail ((compCycleStep_iff I _ _).mpr ⟨true, x, y, rfl, rfl, hxy⟩)
  have hproj : ∀ u v, Relation.ReflTransGen (CompCycleStep I) (true :: u) v →
      ∃ b, v = true :: b ∧ Relation.ReflTransGen (CompWordStep I) u b := by
    intro u v hr
    induction hr with
    | refl => exact ⟨u, rfl, .refl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨b₁, rfl, hrb₁⟩ := ih
      obtain ⟨f, a, b₂, hx, rfl, hab⟩ := (compCycleStep_iff I _ _).mp hxy
      cases hx
      exact ⟨b₂, rfl, hrb₁.tail hab⟩
  constructor
  · intro hr
    rcases Relation.ReflTransGen.cases_head hr with heq | ⟨y, hstep, hrest⟩
    · cases heq
    · obtain ⟨f, a, b₁, hu, rfl, hwb₁⟩ := (compCycleStep_iff I _ _).mp hstep
      cases hu
      obtain ⟨b₂, heq, hrb⟩ := hproj b₁ (true :: w) hrest
      cases heq
      exact Relation.TransGen.head' hwb₁ hrb
  · intro ht
    have hhead : ∃ b₁, CompWordStep I w b₁ ∧ Relation.ReflTransGen (CompWordStep I) b₁ w := by
      exact Relation.TransGen.head'_iff.mp ht
    obtain ⟨b₁, hwb₁, hb₁w⟩ := hhead
    exact Relation.ReflTransGen.head
      ((compCycleStep_iff I _ _).mpr ⟨false, w, b₁, rfl, rfl, hwb₁⟩)
      (hlift b₁ w hb₁w)

private theorem savitch_compWordEdge_iff (I : CompMCInstance) {u v : List Bool}
    (hu : u.length = compCfgWidth I) (hv : v.length = compCfgWidth I) :
    Cslib.Reachability.savitch (compWordEdge I) (compCfgWidth I) (compCfgWidth I) u v = true ↔
      Relation.ReflTransGen (CompWordStep I) u v := by
  have hcard :
      {word | Relation.ReflTransGen (CompWordStep I) u word}.encard ≤ 2 ^ compCfgWidth I + 1 :=
    (Set.encard_le_encard fun word hword => by
      induction hword with | refl => exact hu | tail _ hs _ => exact hs.2.1).trans
      ((Cslib.BitString.encard_setOf_length_eq _).le.trans le_self_add)
  rw [Cslib.Reachability.savitch_iff hu hv]
  exact (Relation.reflTransGen_iff_relatesWithinSteps_of_encard_le hcard).symm

private theorem savitch_compCycleEdge_iff (I : CompMCInstance) {u v : List Bool}
    (hu : u.length = compCfgWidth I + 1) (hv : v.length = compCfgWidth I + 1) :
    Cslib.Reachability.savitch (compCycleEdge I)
        (compCfgWidth I + 1) (compCfgWidth I + 1) u v = true ↔
      Relation.ReflTransGen (CompCycleStep I) u v := by
  have hcard : {word | Relation.ReflTransGen (CompCycleStep I) u word}.encard ≤
      2 ^ (compCfgWidth I + 1) + 1 :=
    (Set.encard_le_encard fun word hword => by
      induction hword with | refl => exact hu | tail _ hs _ => exact hs.2.1).trans
      ((Cslib.BitString.encard_setOf_length_eq _).le.trans le_self_add)
  rw [Cslib.Reachability.savitch_iff hu hv]
  exact (Relation.reflTransGen_iff_relatesWithinSteps_of_encard_le hcard).symm

private theorem compDecodeCfg_polyTime :
    ComputableInPolyTime compDecodeCfg encBits encCompProdCfg := by
  unfold compDecodeCfg
  fun_prop

private theorem compCfgBudget_polyTime : ComputableInPolyTime compCfgBudget encCompMC encUnary :=
  .unary_add' (.unary_mul' (.const 7)
    (ComputableInPolyTime.length_bits.comp (.of_eq fun _ => rfl))) (.const 7)

private theorem compCfgWidth_polyTime : ComputableInPolyTime compCfgWidth encCompMC encUnary :=
  .unary_add' (.unary_mul' (.const 2) compCfgBudget_polyTime) (.const 1)

private theorem compCfgWord_polyTime :
    ComputableInPolyTime (fun p : CompMCInstance × CompProdCfg => compCfgWord p.1 p.2)
      (encPair encCompMC encCompProdCfg) encBits :=
  ComputableInPolyTime.bitsPadWord
    (compCfgBudget_polyTime.comp (ComputableInPolyTime.fst _ _))
    ((ComputableInPolyTime.of_eq (f := encCompProdCfg) fun _ => rfl).comp
      (ComputableInPolyTime.snd _ _))

private theorem compWordEdge_polyTime :
    ComputableInPolyTime
      (fun q : CompMCInstance × List Bool × List Bool => compWordEdge q.1 q.2.1 q.2.2)
      (Cslib.Reachability.encEdgeArgs encCompMC) encBool := by
  have hi := ComputableInPolyTime.fst encCompMC (encPair encBits encBits)
  have hab := ComputableInPolyTime.snd encCompMC (encPair encBits encBits)
  have ha := (ComputableInPolyTime.fst encBits encBits).comp hab
  have hb := (ComputableInPolyTime.snd encBits encBits).comp hab
  have hca := compDecodeCfg_polyTime.comp ha
  have hcb := compDecodeCfg_polyTime.comp hb
  exact ((ha.decide_eq' (compCfgWord_polyTime.comp (hi.prod hca))).bool_and'
    (hb.decide_eq' (compCfgWord_polyTime.comp (hi.prod hcb)))).bool_and'
    (checkCompProdStep_polyTime.comp (hi.prod (hca.prod hcb)))

private theorem compCycleEdge_polyTime :
    ComputableInPolyTime
      (fun q : CompMCInstance × List Bool × List Bool => compCycleEdge q.1 q.2.1 q.2.2)
      (Cslib.Reachability.encEdgeArgs encCompMC) encBool := by
  have hi := ComputableInPolyTime.fst encCompMC (encPair encBits encBits)
  have hab := ComputableInPolyTime.snd encCompMC (encPair encBits encBits)
  have ha := (ComputableInPolyTime.fst encBits encBits).comp hab
  have hb := (ComputableInPolyTime.snd encBits encBits).comp hab
  have htailA := (ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp ha
  have htailB := (ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp hb
  have hwe := compWordEdge_polyTime.comp (hi.prod (htailA.prod htailB))
  have h1 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bitsIsEmpty.comp ha)
  have h2 := ComputableInPolyTime.bitsHeadDWithInput hb (ComputableInPolyTime.const false)
  exact (h1.bool_and' h2).bool_and' hwe

private def compAcceptWordCheck (p : CompMCInstance × List Bool) : Bool :=
  p.1.checkWellFormed &&
    decide (p.2 = compCfgWord p.1 (compDecodeCfg p.2)) &&
    compIsAcceptCfg p.1 (compDecodeCfg p.2)

private theorem compAcceptWordCheck_polyTime :
    ComputableInPolyTime compAcceptWordCheck (encPair encCompMC encBits) encBool := by
  have hI := ComputableInPolyTime.fst encCompMC encBits
  have hw := ComputableInPolyTime.snd encCompMC encBits
  have h1 := checkCompMCWF_polyTime.comp hI
  have hdec := compDecodeCfg_polyTime.comp hw
  have h2 := ComputableInPolyTime.decide_eq' hw (compCfgWord_polyTime.comp (hI.prod hdec))
  have h3 := compIsAcceptCfg_polyTime.comp (hI.prod hdec)
  exact (h1.bool_and' h2).bool_and' h3

/-- **Composite LTL Model-Checking Violation is in `PSPACE`**: deciding whether a variable-arity
parallel composition `P ∥ Q₀ ∥ ⋯ ∥ Q_{n-1}` violates an LTL formula `φ` belongs to
`Cslib.Complexity.PSPACE encCompMC`. -/
theorem compMCViolation_mem_PSPACE :
    CompMCViolation ∈ PSPACE encCompMC := by
  let encPairIn : CompMCInstance × List Bool ↪ List Bool := encPair encCompMC encBits
  have hI := ComputableInPolyTime.fst encCompMC encBits
  have hwIn := ComputableInPolyTime.snd encCompMC encBits
  -- 1. Acceptance and well-formedness check (`∈ P ⊆ PSPACE`).
  let A₁ : Set (CompMCInstance × List Bool) := { p | compAcceptWordCheck p = true }
  have hA₁ : A₁ ∈ PSPACE encPairIn :=
    P_subset_PSPACE ⟨compAcceptWordCheck, compAcceptWordCheck_polyTime, fun _ => Iff.rfl⟩
  -- 2. Reachability from `compInitCfg` to `w` via Savitch (`∈ PSPACE`).
  have hw := compCfgWidth_polyTime.comp hI
  have hfit := fitWidth_polyTime.comp (hw.prod hwIn)
  have hinit := compCfgWord_polyTime.comp (hI.prod (ComputableInPolyTime.const compInitCfg))
  have hReachArgs : ComputableInPolyTime
      (fun p : CompMCInstance × List Bool =>
        (p.1, compCfgWidth p.1, compCfgWidth p.1,
          compCfgWord p.1 compInitCfg, fitWidth (compCfgWidth p.1) p.2))
      encPairIn (Cslib.Reachability.encArgs encCompMC) :=
    hI.prod (hw.prod (hw.prod (hinit.prod hfit)))
  obtain ⟨_, _, hSpaceR, hCompR⟩ := Cslib.Reachability.exists_polyBounded_space_savitch
    compWordEdge_polyTime hReachArgs
    (fun p => length_compCfgWord (length_encCompProdCfg_initCfg_le p.1))
    (fun p => length_fitWidth (compCfgWidth p.1) p.2)
  let A₂ : Set (CompMCInstance × List Bool) :=
    { p | Cslib.Reachability.savitch (compWordEdge p.1) (compCfgWidth p.1) (compCfgWidth p.1)
      (compCfgWord p.1 compInitCfg) (fitWidth (compCfgWidth p.1) p.2) = true }
  have hA₂ : A₂ ∈ PSPACE encPairIn :=
    mem_PSPACE_of_computableInTimeAndSpace hSpaceR hCompR fun _ => Iff.rfl
  -- 3. Non-empty cycle from `w` back to `w` via Savitch on `compCycleEdge` (`∈ PSPACE`).
  have hw1 := hw.unary_add' (ComputableInPolyTime.const 1)
  have hsrc := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) hfit
  have hdst := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) hfit
  have hCycArgs : ComputableInPolyTime
      (fun p : CompMCInstance × List Bool =>
        (p.1, compCfgWidth p.1 + 1, compCfgWidth p.1 + 1,
          false :: fitWidth (compCfgWidth p.1) p.2, true :: fitWidth (compCfgWidth p.1) p.2))
      encPairIn (Cslib.Reachability.encArgs encCompMC) :=
    hI.prod (hw1.prod (hw1.prod (hsrc.prod hdst)))
  obtain ⟨_, _, hSpaceC, hCompC⟩ := Cslib.Reachability.exists_polyBounded_space_savitch
    compCycleEdge_polyTime hCycArgs
    (fun p => by simp [length_fitWidth])
    (fun p => by simp [length_fitWidth])
  let A₃ : Set (CompMCInstance × List Bool) :=
    { p | Cslib.Reachability.savitch (compCycleEdge p.1)
      (compCfgWidth p.1 + 1) (compCfgWidth p.1 + 1)
      (false :: fitWidth (compCfgWidth p.1) p.2)
      (true :: fitWidth (compCfgWidth p.1) p.2) = true }
  have hA₃ : A₃ ∈ PSPACE encPairIn :=
    mem_PSPACE_of_computableInTimeAndSpace hSpaceC hCompC fun _ => Iff.rfl
  -- 4. Combine via `inter_mem_PSPACE` and `setOf_exists_mem_PSPACE`.
  have hB : A₁ ∩ (A₂ ∩ A₃) ∈ PSPACE encPairIn :=
    inter_mem_PSPACE hA₁ (inter_mem_PSPACE hA₂ hA₃)
  have hEx := setOf_exists_mem_PSPACE hB compCfgWidth_polyTime
  convert hEx using 1
  ext I
  rw [mem_compMCViolation_iff_lasso]
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A₁, A₂, A₃, compAcceptWordCheck,
    Bool.and_eq_true, decide_eq_true_eq, CompMCInstance.checkWellFormed_eq_true_iff]
  constructor
  · rintro ⟨hWF, c, hacc, hreach, hcyc⟩
    have hc_le : (encCompProdCfg c).length ≤ compCfgBudget I :=
      length_encCompProdCfg_le_of_reachable hreach
    have hw_len : (compCfgWord I c).length = compCfgWidth I := length_compCfgWord hc_le
    refine ⟨compCfgWord I c, hw_len, ⟨⟨hWF, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [decodeCfg_compCfgWord]
    · rwa [decodeCfg_compCfgWord]
    · rw [fitWidth_of_length_eq hw_len,
        savitch_compWordEdge_iff I
          (length_compCfgWord (length_encCompProdCfg_initCfg_le I)) hw_len]
      exact (reflTransGen_compWordStep_iff I (length_encCompProdCfg_initCfg_le I) _).mpr
        ⟨c, rfl, hreach⟩
    · rw [fitWidth_of_length_eq hw_len,
        savitch_compCycleEdge_iff I (by simp [hw_len]) (by simp [hw_len]),
        reflTransGen_compCycleStep_iff]
      exact (transGen_compWordStep_iff I hc_le).mpr hcyc
  · rintro ⟨w, hw_len, ⟨⟨hWF, _⟩, hacc⟩, hreach, hcyc⟩
    let c := compDecodeCfg w
    have hwf_len : fitWidth (compCfgWidth I) w = w := fitWidth_of_length_eq hw_len
    rw [hwf_len] at hreach hcyc
    rw [savitch_compWordEdge_iff I
      (length_compCfgWord (length_encCompProdCfg_initCfg_le I)) hw_len] at hreach
    rw [savitch_compCycleEdge_iff I (by simp [hw_len]) (by simp [hw_len]),
      reflTransGen_compCycleStep_iff] at hcyc
    obtain ⟨c', hw_c', hreach'⟩ :=
      (reflTransGen_compWordStep_iff I (length_encCompProdCfg_initCfg_le I) w).mp hreach
    have hc_eq : c = c' := by
      simp only [c, hw_c', decodeCfg_compCfgWord]
    subst hc_eq
    have hc_le : (encCompProdCfg c).length ≤ compCfgBudget I :=
      length_encCompProdCfg_le_of_reachable hreach'
    rw [hw_c'] at hcyc
    exact ⟨hWF, c, hacc, hreach', (transGen_compWordStep_iff I hc_le).mp hcyc⟩

/-- **Composite LTL Model-Checking Validity is in `PSPACE`**: deciding whether a variable-arity
parallel composition `P ∥ Q₀ ∥ ⋯ ∥ Q_{n-1}` satisfies an LTL formula `φ` belongs to
`Cslib.Complexity.PSPACE encCompMC`. -/
theorem compMCValid_mem_PSPACE :
    CompMCValid ∈ PSPACE encCompMC := by
  have hWF : { I : CompMCInstance | I.WellFormed } ∈ PSPACE encCompMC :=
    P_subset_PSPACE ⟨CompMCInstance.checkWellFormed, checkCompMCWF_polyTime,
      fun I => (CompMCInstance.checkWellFormed_eq_true_iff I).symm⟩
  have hInter := inter_mem_PSPACE hWF (compl_mem_PSPACE compMCViolation_mem_PSPACE)
  convert hInter using 1
  ext I
  exact mem_compMCValid_iff I

end CompModelCheckPSPACE

end Papers.arxiv_2605_01721
