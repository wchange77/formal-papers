module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Scheduling to Maximize Weighted Throughput with an Active-Time Budget", arXiv:2608.29418,
   https://arxiv.org/abs/2608.29418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29418.IntervalOrderedChains
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Papers.arxiv_2608_29418.UnboundedBuckets

/-!
# Appendix A: Polynomial-Time Reduction and NP-Hardness of `P | ioc, p_j = 1 | C_max`

Proves polynomial-time multi-tape Turing-machine computability of the Appendix A reduction
`balancedSATToIOC` and concludes NP-hardness of makespan minimization for unit-time jobs with
interval-ordered chain precedence constraints (`arXiv:2608.29418`, Appendix A, `main.tex:759–1005`).

## Main results

* `computableInPolyTime_balancedSATToIOC`: `balancedSATToIOC` is computable in polynomial time from
  `encBalancedSAT` to full binary `encIOCInstance`.
* `ioc_npHard`: `Cslib.Complexity.NPHard encIOCInstance IOCDecision`.
-/

public section

namespace Papers.arxiv_2608_29418

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Polynomial-time subroutines for `balancedSATToIOC` -/

private theorem computableInPolyTime_unary_sum :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hfold := ComputableInPolyTime.foldl_spec
    (encIn := encList encUnary) (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    (list := id) (init := fun _ ↦ (0 : ℕ)) (step := fun s a ↦ s + a)
    ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encOut := encUnary) 0)
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encUnary)
      (ComputableInPolyTime.snd encUnary encUnary))
    (invariant := fun l consumed s ↦ s ≤ consumed.length * (encList encUnary l).length)
    (hbase := fun _ ↦ Nat.zero_le _)
    (hpreserve := fun l consumed s a hpref hs ↦ by
      have ha_le : a ≤ (encList encUnary l).length := by
        simpa [encUnary_apply] using SizedListEncoding.length_elem_le (encA := encUnary)
          (encL := encList encUnary) l a (hpref.subset (by simp))
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      omega)
    (size := fun l ↦ l.length * (encList encUnary l).length)
    (hsize := ((ComputableInPolyTime.length_list encUnary).polyBounded).mul
      (PolyBounded.self (size := fun l ↦ (encList encUnary l).length)))
    (hbound := fun l consumed s hpref hs ↦ by
      simpa [encUnary_apply] using hs.trans (Nat.mul_le_mul_right _ hpref.length_le))
  exact hfold.1.of_enc_eq fun l ↦ congrArg encUnary <| by
    have hsum : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (· + ·) acc = acc + xs.sum := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons x rest ih => intro acc; simp only [List.foldl_cons, ih, List.sum_cons]; omega
    simpa using (hsum l 0).symm

private theorem computableInPolyTime_unary_div2 :
    ComputableInPolyTime (fun n : ℕ ↦ n / 2) encUnary encUnary :=
  (ComputableInPolyTime.binary_min_unary' ComputableInPolyTime.id'
    (ComputableInPolyTime.binary_shiftRight' ComputableInPolyTime.unary_to_binary
      (ComputableInPolyTime.const (encOut := encNat) 1))).of_enc_eq fun n ↦
    congrArg encUnary <| by
      rw [Nat.shiftRight_eq_div_pow, pow_one, min_eq_right (Nat.div_le_self n 2)]

private theorem computableInPolyTime_twoMulInt :
    ComputableInPolyTime (fun n : ℕ ↦ (2 : ℤ) * (n : ℤ)) encUnary encIntBin :=
  ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (encOut := encIntBin) 2)
    ComputableInPolyTime.intBin_natCast_unary

private theorem computableInPolyTime_twoMulIntPlus1 :
    ComputableInPolyTime (fun n : ℕ ↦ (2 : ℤ) * (n : ℤ) + 1) encUnary encIntBin :=
  ComputableInPolyTime.intBin_add' computableInPolyTime_twoMulInt
    (ComputableInPolyTime.const (encOut := encIntBin) 1)

private theorem computableInPolyTime_iocMachines :
    ComputableInPolyTime iocMachines encBalancedSAT encUnary :=
  (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 2)
      computableInPolyTime_balancedSAT_numVars)
    (ComputableInPolyTime.const (encOut := encUnary) 2)).of_enc_eq fun F ↦
    congrArg encUnary (iocMachines_eq F)

private theorem computableInPolyTime_iocTau :
    ComputableInPolyTime iocTau encBalancedSAT encUnary := by
  let encL := encPair encUnary encBool
  let encC := encClause encUnary
  have hcl := computableInPolyTime_balancedSAT_clauses
  have hk : ComputableInPolyTime (fun F : BalancedSATInstance ↦ F.clauses.length)
      encBalancedSAT encUnary :=
    (ComputableInPolyTime.length_list encC).comp' hcl
  have hmap : ComputableInPolyTime (fun F : BalancedSATInstance ↦ F.clauses.map List.length)
      encBalancedSAT (encList encUnary) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.length_list encL).comp' (ComputableInPolyTime.snd encBool encC))
      (ComputableInPolyTime.const (encOut := encBool) false) hcl
  have hsum : ComputableInPolyTime (fun F : BalancedSATInstance ↦ (F.clauses.map List.length).sum)
      encBalancedSAT encUnary :=
    computableInPolyTime_unary_sum.comp' hmap
  exact (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const (encOut := encUnary) 2))
    hsum).of_enc_eq fun F ↦ congrArg encUnary (iocTau_eq F)

private theorem computableInPolyTime_clauseBase :
    ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ clauseBase p.1 p.2)
      (encPair encBalancedSAT encUnary) encUnary := by
  let encL := encPair encUnary encBool
  let encC := encClause encUnary
  have hcl : ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ p.1.clauses)
      (encPair encBalancedSAT encUnary) (encList encC) :=
    computableInPolyTime_balancedSAT_clauses.comp'
      (ComputableInPolyTime.fst encBalancedSAT encUnary)
  have htake : ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ p.1.clauses.take p.2)
      (encPair encBalancedSAT encUnary) (encList encC) :=
    ComputableInPolyTime.listTakeWithInput hcl (ComputableInPolyTime.snd encBalancedSAT encUnary)
  have hmap : ComputableInPolyTime
      (fun p : BalancedSATInstance × ℕ ↦ (p.1.clauses.take p.2).map fun cl ↦ cl.length + 1)
      (encPair encBalancedSAT encUnary) (encList encUnary) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.length_list encL).comp' (ComputableInPolyTime.snd encBool encC))
        (ComputableInPolyTime.const (encOut := encUnary) 1))
      (ComputableInPolyTime.const (encOut := encBool) false) htake
  exact (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (encOut := encUnary) 1)
    (computableInPolyTime_unary_sum.comp' hmap)).of_enc_eq fun p ↦
    congrArg encUnary (clauseBase_eq p.1 p.2)

private theorem computableInPolyTime_clauseSlot :
    ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ clauseSlot p.1 p.2)
      (encPair encBalancedSAT encUnary) encUnary := by
  let encL := encPair encUnary encBool
  let encC := encClause encUnary
  have hcl : ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ p.1.clauses)
      (encPair encBalancedSAT encUnary) (encList encC) :=
    computableInPolyTime_balancedSAT_clauses.comp'
      (ComputableInPolyTime.fst encBalancedSAT encUnary)
  have hget : ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ p.1.clauses.getD p.2 [])
      (encPair encBalancedSAT encUnary) encC :=
    ComputableInPolyTime.listGetDWithInput hcl
      (ComputableInPolyTime.snd encBalancedSAT encUnary) []
  have hneg : ComputableInPolyTime
      (fun p : BalancedSATInstance × ℕ ↦ (p.1.clauses.getD p.2 []).filter fun l ↦ !l.2)
      (encPair encBalancedSAT encUnary) encC :=
    (ComputableInPolyTime.filter
      (ComputableInPolyTime.bool_not.comp' (ComputableInPolyTime.snd encUnary encBool))).comp' hget
  exact (ComputableInPolyTime.unary_add' computableInPolyTime_clauseBase
    ((ComputableInPolyTime.length_list encL).comp' hneg)).of_enc_eq fun p ↦
    congrArg encUnary (clauseSlot_eq p.1 p.2)

private abbrev encOcc : (ℕ × ℕ × Bool × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encBool encUnary))

private theorem computableInPolyTime_orderedOccs :
    ComputableInPolyTime orderedOccs encBalancedSAT (encList encOcc) := by
  let encL := encPair encUnary encBool
  let encC := encClause encUnary
  let encFc := encPair encBalancedSAT encUnary
  have hrange : ComputableInPolyTime (fun F : BalancedSATInstance ↦ List.range F.clauses.length)
      encBalancedSAT (encList encUnary) :=
    computableInPolyTime_listRange.comp'
      ((ComputableInPolyTime.length_list encC).comp' computableInPolyTime_balancedSAT_clauses)
  have hcl : ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ p.1.clauses.getD p.2 [])
      encFc encC :=
    ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_balancedSAT_clauses.comp'
        (ComputableInPolyTime.fst encBalancedSAT encUnary))
      (ComputableInPolyTime.snd encBalancedSAT encUnary) []
  have hnegs : ComputableInPolyTime
      (fun p : BalancedSATInstance × ℕ ↦ (p.1.clauses.getD p.2 []).filter fun l ↦ !l.2)
      encFc encC :=
    (ComputableInPolyTime.filter
      (ComputableInPolyTime.bool_not.comp' (ComputableInPolyTime.snd encUnary encBool))).comp' hcl
  have hposs : ComputableInPolyTime
      (fun p : BalancedSATInstance × ℕ ↦ (p.1.clauses.getD p.2 []).filter fun l ↦ l.2)
      encFc encC :=
    (ComputableInPolyTime.filter (ComputableInPolyTime.snd encUnary encBool)).comp' hcl
  have hb := computableInPolyTime_clauseBase
  have hac : ComputableInPolyTime
      (fun p : BalancedSATInstance × ℕ ↦
        clauseBase p.1 p.2 + ((p.1.clauses.getD p.2 []).filter fun l ↦ !l.2).length)
      encFc encUnary :=
    ComputableInPolyTime.unary_add' hb ((ComputableInPolyTime.length_list encL).comp' hnegs)
  have hnegPart : ComputableInPolyTime
      (fun p : BalancedSATInstance × ℕ ↦
        let cl := p.1.clauses.getD p.2 []
        let b := clauseBase p.1 p.2
        let negs := cl.filter fun l ↦ !l.2
        let ac := b + negs.length
        negs.zipIdx.map fun q ↦ (b + q.2, q.1.1, false, ac))
      encFc (encList encOcc) := by
    let encP := encPair encUnary encUnary
    let encQ := encPair encL encUnary
    have hbody : ComputableInPolyTime
        (fun x : (ℕ × ℕ) × (Literal ℕ × ℕ) ↦ (x.1.1 + x.2.2, x.2.1.1, false, x.1.2))
        (encPair encP encQ) encOcc := by
      have hp := ComputableInPolyTime.fst encP encQ
      have hq := ComputableInPolyTime.snd encP encQ
      have hb' := (ComputableInPolyTime.fst encUnary encUnary).comp' hp
      have hac' := (ComputableInPolyTime.snd encUnary encUnary).comp' hp
      have hl' := (ComputableInPolyTime.fst encL encUnary).comp' hq
      have hidx' := (ComputableInPolyTime.snd encL encUnary).comp' hq
      have hv' := (ComputableInPolyTime.fst encUnary encBool).comp' hl'
      exact (ComputableInPolyTime.unary_add' hb' hidx').prod
        (hv'.prod ((ComputableInPolyTime.const (encOut := encBool) false).prod hac'))
    exact (ComputableInPolyTime.mapWith hbody (hb.prod hac)
      ((ComputableInPolyTime.zipIdx encL).comp' hnegs)).of_enc_eq fun _ ↦
        congrArg (encList encOcc) rfl
  have hposPart : ComputableInPolyTime
      (fun p : BalancedSATInstance × ℕ ↦
        let cl := p.1.clauses.getD p.2 []
        let b := clauseBase p.1 p.2
        let negs := cl.filter fun l ↦ !l.2
        let poss := cl.filter fun l ↦ l.2
        let ac := b + negs.length
        poss.zipIdx.map fun q ↦ (ac + 1 + q.2, q.1.1, true, ac))
      encFc (encList encOcc) := by
    let encQ := encPair encL encUnary
    have hbody : ComputableInPolyTime
        (fun x : ℕ × (Literal ℕ × ℕ) ↦ (x.1 + 1 + x.2.2, x.2.1.1, true, x.1))
        (encPair encUnary encQ) encOcc := by
      have hac' := ComputableInPolyTime.fst encUnary encQ
      have hq := ComputableInPolyTime.snd encUnary encQ
      have hl' := (ComputableInPolyTime.fst encL encUnary).comp' hq
      have hidx' := (ComputableInPolyTime.snd encL encUnary).comp' hq
      have hv' := (ComputableInPolyTime.fst encUnary encBool).comp' hl'
      exact (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hac' (ComputableInPolyTime.const (encOut := encUnary) 1))
        hidx').prod
        (hv'.prod ((ComputableInPolyTime.const (encOut := encBool) true).prod hac'))
    exact (ComputableInPolyTime.mapWith hbody hac
      ((ComputableInPolyTime.zipIdx encL).comp' hposs)).of_enc_eq fun _ ↦
        congrArg (encList encOcc) rfl
  let fStep : BalancedSATInstance → ℕ → List (ℕ × ℕ × Bool × ℕ) := fun F c ↦
    let cl := F.clauses.getD c []
    let b := clauseBase F c
    let negs := cl.filter fun l ↦ !l.2
    let poss := cl.filter fun l ↦ l.2
    let ac := b + negs.length
    (negs.zipIdx.map fun p ↦ (b + p.2, p.1.1, false, ac)) ++
      (poss.zipIdx.map fun p ↦ (ac + 1 + p.2, p.1.1, true, ac))
  have hstep : ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ fStep p.1 p.2)
      encFc (encList encOcc) :=
    ((ComputableInPolyTime.listAppend encOcc).comp' (hnegPart.prod hposPart)).of_enc_eq
      fun _ ↦ congrArg (encList encOcc) rfl
  exact (ComputableInPolyTime.flatMapWithInput hrange hstep).of_enc_eq fun F ↦
    congrArg (encList encOcc) (orderedOccs_eq F)

private theorem computableInPolyTime_varOccPositions :
    ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ varOccPositions p.1 p.2)
      (encPair encBalancedSAT encUnary) (encList encUnary) := by
  let encFr := encPair encBalancedSAT encUnary
  have hoccs : ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ orderedOccs p.1)
      encFr (encList encOcc) :=
    computableInPolyTime_orderedOccs.comp' (ComputableInPolyTime.fst encBalancedSAT encUnary)
  let pVar : (BalancedSATInstance × ℕ) → (ℕ × ℕ × Bool × ℕ) → Bool := fun x occ ↦
    decide (occ.2.1 = x.2)
  have hpred : ComputableInPolyTime
      (fun x : (BalancedSATInstance × ℕ) × (ℕ × ℕ × Bool × ℕ) ↦ pVar x.1 x.2)
      (encPair encFr encOcc) encBool := by
    have hr : ComputableInPolyTime (fun x : (BalancedSATInstance × ℕ) × (ℕ × ℕ × Bool × ℕ) ↦ x.1.2)
        (encPair encFr encOcc) encUnary :=
      (ComputableInPolyTime.snd encBalancedSAT encUnary).comp'
        (ComputableInPolyTime.fst encFr encOcc)
    have hv : ComputableInPolyTime
        (fun x : (BalancedSATInstance × ℕ) × (ℕ × ℕ × Bool × ℕ) ↦ x.2.2.1)
        (encPair encFr encOcc) encUnary :=
      (ComputableInPolyTime.fst encUnary (encPair encBool encUnary)).comp'
        ((ComputableInPolyTime.snd encUnary (encPair encUnary (encPair encBool encUnary))).comp'
          (ComputableInPolyTime.snd encFr encOcc))
    exact (ComputableInPolyTime.unary_beq hv hr).of_enc_eq fun x ↦ congrArg encBool <| by
      by_cases h : x.2.2.1 = x.1.2 <;> simp [pVar, h]
  have hfilt := ComputableInPolyTime.filterWithInput hoccs hpred
  have hmap := ComputableInPolyTime.mapWith
    ((ComputableInPolyTime.fst encUnary (encPair encUnary (encPair encBool encUnary))).comp'
      (ComputableInPolyTime.snd encBool encOcc))
    (ComputableInPolyTime.const (encOut := encBool) false) hfilt
  exact hmap.of_enc_eq fun p ↦ congrArg (encList encUnary) (varOccPositions_eq p.1 p.2)

private theorem computableInPolyTime_bLChains :
    ComputableInPolyTime bLChains encBalancedSAT (encList encIOCChain) := by
  have hcnt : ComputableInPolyTime (fun F : BalancedSATInstance ↦ iocMachines F - F.numVars / 2)
      encBalancedSAT encUnary :=
    ComputableInPolyTime.unary_sub' computableInPolyTime_iocMachines
      (computableInPolyTime_unary_div2.comp' computableInPolyTime_balancedSAT_numVars)
  have hmap := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.const (encIn := encPair encBool encUnary) (encOut := encIOCChain)
      ⟨1, 0, 0⟩)
    (ComputableInPolyTime.const (encOut := encBool) false)
    (computableInPolyTime_listRange.comp' hcnt)
  exact hmap.of_enc_eq fun F ↦ congrArg (encList encIOCChain) (bLChains_eq F)

private theorem computableInPolyTime_bRChains :
    ComputableInPolyTime bRChains encBalancedSAT (encList encIOCChain) := by
  have hcnt : ComputableInPolyTime (fun F : BalancedSATInstance ↦ iocMachines F - F.numVars / 2)
      encBalancedSAT encUnary :=
    ComputableInPolyTime.unary_sub' computableInPolyTime_iocMachines
      (computableInPolyTime_unary_div2.comp' computableInPolyTime_balancedSAT_numVars)
  have htauM1 : ComputableInPolyTime (fun F : BalancedSATInstance ↦ iocTau F - 1)
      encBalancedSAT encUnary :=
    ComputableInPolyTime.unary_sub' computableInPolyTime_iocTau
      (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hbody : ComputableInPolyTime
      (fun x : ℕ × ℕ ↦ (⟨1, 2 * (x.1 : ℤ), 2 * (x.1 : ℤ)⟩ : IOCChain))
      (encPair encUnary encUnary) encIOCChain := by
    have hz := computableInPolyTime_twoMulInt.comp' (ComputableInPolyTime.fst encUnary encUnary)
    exact computableInPolyTime_iocChain_ofTuple.comp'
      ((ComputableInPolyTime.const (encOut := encNat) 1).prod (hz.prod hz))
  exact (ComputableInPolyTime.mapWith hbody htauM1
    (computableInPolyTime_listRange.comp' hcnt)).of_enc_eq fun F ↦
    congrArg (encList encIOCChain) (bRChains_eq F)

private theorem computableInPolyTime_bCChains :
    ComputableInPolyTime bCChains encBalancedSAT (encList encIOCChain) := by
  let encL := encPair encUnary encBool
  let encC := encClause encUnary
  let encFc := encPair encBalancedSAT encUnary
  have hrange : ComputableInPolyTime (fun F : BalancedSATInstance ↦ List.range F.clauses.length)
      encBalancedSAT (encList encUnary) :=
    computableInPolyTime_listRange.comp'
      ((ComputableInPolyTime.length_list encC).comp' computableInPolyTime_balancedSAT_clauses)
  have hcl : ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ p.1.clauses.getD p.2 [])
      encFc encC :=
    ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_balancedSAT_clauses.comp'
        (ComputableInPolyTime.fst encBalancedSAT encUnary))
      (ComputableInPolyTime.snd encBalancedSAT encUnary) []
  have hcnt : ComputableInPolyTime
      (fun p : BalancedSATInstance × ℕ ↦
        iocMachines p.1 - p.1.numVars - (p.1.clauses.getD p.2 []).length + 1)
      encFc encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_sub'
          (computableInPolyTime_iocMachines.comp'
            (ComputableInPolyTime.fst encBalancedSAT encUnary))
          (computableInPolyTime_balancedSAT_numVars.comp'
            (ComputableInPolyTime.fst encBalancedSAT encUnary)))
        ((ComputableInPolyTime.length_list encL).comp' hcl))
      (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hbody : ComputableInPolyTime
      (fun x : ℕ × ℕ ↦ (⟨1, 2 * (x.1 : ℤ), 2 * (x.1 : ℤ)⟩ : IOCChain))
      (encPair encUnary encUnary) encIOCChain := by
    have hz := computableInPolyTime_twoMulInt.comp' (ComputableInPolyTime.fst encUnary encUnary)
    exact computableInPolyTime_iocChain_ofTuple.comp'
      ((ComputableInPolyTime.const (encOut := encNat) 1).prod (hz.prod hz))
  let fBC : BalancedSATInstance → ℕ → List IOCChain := fun F c ↦
    let ac := clauseSlot F c
    let cnt := iocMachines F - F.numVars - (F.clauses.getD c []).length + 1
    (List.range cnt).map fun _ ↦ ⟨1, 2 * (ac : ℤ), 2 * (ac : ℤ)⟩
  have hstep : ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ fBC p.1 p.2)
      encFc (encList encIOCChain) :=
    (ComputableInPolyTime.mapWith hbody computableInPolyTime_clauseSlot
      (computableInPolyTime_listRange.comp' hcnt)).of_enc_eq fun _ ↦
      congrArg (encList encIOCChain) rfl
  exact (ComputableInPolyTime.flatMapWithInput hrange hstep).of_enc_eq fun F ↦
    congrArg (encList encIOCChain) (bCChains_eq F)

private theorem computableInPolyTime_xChains :
    ComputableInPolyTime xChains encBalancedSAT (encList encIOCChain) := by
  have hbody : ComputableInPolyTime
      (fun x : Bool × (ℕ × ℕ × Bool × ℕ) ↦
        (⟨1, 2 * (x.2.1 : ℤ), 2 * (x.2.1 : ℤ) + 1⟩ : IOCChain))
      (encPair encBool encOcc) encIOCChain := by
    have ha : ComputableInPolyTime (fun x : Bool × (ℕ × ℕ × Bool × ℕ) ↦ x.2.1)
        (encPair encBool encOcc) encUnary :=
      (ComputableInPolyTime.fst encUnary (encPair encUnary (encPair encBool encUnary))).comp'
        (ComputableInPolyTime.snd encBool encOcc)
    exact computableInPolyTime_iocChain_ofTuple.comp'
      ((ComputableInPolyTime.const (encOut := encNat) 1).prod
        ((computableInPolyTime_twoMulInt.comp' ha).prod
          (computableInPolyTime_twoMulIntPlus1.comp' ha)))
  exact (ComputableInPolyTime.mapWith hbody (ComputableInPolyTime.const (encOut := encBool) false)
    computableInPolyTime_orderedOccs).of_enc_eq fun F ↦
    congrArg (encList encIOCChain) (xChains_eq F)

private theorem computableInPolyTime_yChains :
    ComputableInPolyTime yChains encBalancedSAT (encList encIOCChain) := by
  have hbody : ComputableInPolyTime
      (fun x : Bool × (ℕ × ℕ × Bool × ℕ) ↦
        let occ := x.2
        if occ.2.2.1 then (⟨occ.1 - occ.2.2.2, 2 * (occ.2.2.2 : ℤ), 2 * (occ.1 : ℤ)⟩ : IOCChain)
        else ⟨occ.2.2.2 - occ.1, 2 * (occ.1 : ℤ) + 1, 2 * (occ.2.2.2 : ℤ)⟩)
      (encPair encBool encOcc) encIOCChain := by
    have hocc := ComputableInPolyTime.snd encBool encOcc
    have ha := (ComputableInPolyTime.fst encUnary
      (encPair encUnary (encPair encBool encUnary))).comp' hocc
    have hrest := (ComputableInPolyTime.snd encUnary
      (encPair encUnary (encPair encBool encUnary))).comp' hocc
    have hpa := (ComputableInPolyTime.snd encUnary (encPair encBool encUnary)).comp' hrest
    have hpol := (ComputableInPolyTime.fst encBool encUnary).comp' hpa
    have hac := (ComputableInPolyTime.snd encBool encUnary).comp' hpa
    have hpos : ComputableInPolyTime
        (fun x : Bool × (ℕ × ℕ × Bool × ℕ) ↦
          (⟨x.2.1 - x.2.2.2.2, 2 * (x.2.2.2.2 : ℤ), 2 * (x.2.1 : ℤ)⟩ : IOCChain))
        (encPair encBool encOcc) encIOCChain :=
      computableInPolyTime_iocChain_ofTuple.comp'
        ((ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.unary_sub' ha hac)).prod
          ((computableInPolyTime_twoMulInt.comp' hac).prod
            (computableInPolyTime_twoMulInt.comp' ha)))
    have hneg : ComputableInPolyTime
        (fun x : Bool × (ℕ × ℕ × Bool × ℕ) ↦
          (⟨x.2.2.2.2 - x.2.1, 2 * (x.2.1 : ℤ) + 1, 2 * (x.2.2.2.2 : ℤ)⟩ : IOCChain))
        (encPair encBool encOcc) encIOCChain :=
      computableInPolyTime_iocChain_ofTuple.comp'
        ((ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.unary_sub' hac ha)).prod
          ((computableInPolyTime_twoMulIntPlus1.comp' ha).prod
            (computableInPolyTime_twoMulInt.comp' hac)))
    exact (hpol.ite hpos hneg).of_enc_eq fun _ ↦ congrArg encIOCChain rfl
  exact (ComputableInPolyTime.mapWith hbody (ComputableInPolyTime.const (encOut := encBool) false)
    computableInPolyTime_orderedOccs).of_enc_eq fun F ↦
    congrArg (encList encIOCChain) (yChains_eq F)

private theorem computableInPolyTime_zChains :
    ComputableInPolyTime zChains encBalancedSAT (encList encIOCChain) := by
  let encFr := encPair encBalancedSAT encUnary
  let encPairU := encPair encUnary encUnary
  let encSeg := encPair encPairU encUnary
  have hrange : ComputableInPolyTime (fun F : BalancedSATInstance ↦ List.range F.numVars)
      encBalancedSAT (encList encUnary) :=
    computableInPolyTime_listRange.comp' computableInPolyTime_balancedSAT_numVars
  have hoccPos := computableInPolyTime_varOccPositions
  have hstarts : ComputableInPolyTime
      (fun p : BalancedSATInstance × ℕ ↦ (0 : ℕ) :: varOccPositions p.1 p.2)
      encFr (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp'
      ((ComputableInPolyTime.const (encOut := encUnary) 0).prod hoccPos)
  have htauM1 : ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ iocTau p.1 - 1)
      encFr encUnary :=
    ComputableInPolyTime.unary_sub'
      (computableInPolyTime_iocTau.comp' (ComputableInPolyTime.fst encBalancedSAT encUnary))
      (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hsing : ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ [iocTau p.1 - 1])
      encFr (encList encUnary) :=
    ((ComputableInPolyTime.cons encUnary).comp'
      (htauM1.prod (ComputableInPolyTime.const (encOut := encList encUnary) []))).of_enc_eq
      fun _ ↦ congrArg (encList encUnary) rfl
  have hends : ComputableInPolyTime
      (fun p : BalancedSATInstance × ℕ ↦ varOccPositions p.1 p.2 ++ [iocTau p.1 - 1])
      encFr (encList encUnary) :=
    (ComputableInPolyTime.listAppend encUnary).comp' (hoccPos.prod hsing)
  have hsegs : ComputableInPolyTime
      (fun p : BalancedSATInstance × ℕ ↦
        ((0 :: varOccPositions p.1 p.2).zip (varOccPositions p.1 p.2 ++ [iocTau p.1 - 1])).zipIdx)
      encFr (encList encSeg) :=
    (ComputableInPolyTime.zipIdx encPairU).comp'
      ((ComputableInPolyTime.zip encUnary encUnary).comp' (hstarts.prod hends))
  have hbody : ComputableInPolyTime
      (fun x : Bool × ((ℕ × ℕ) × ℕ) ↦
        let p := x.2
        (⟨p.1.2 - p.1.1, if p.2 = 0 then 0 else 2 * (p.1.1 : ℤ) + 1, 2 * (p.1.2 : ℤ)⟩ : IOCChain))
      (encPair encBool encSeg) encIOCChain := by
    have hp := ComputableInPolyTime.snd encBool encSeg
    have hp1 := (ComputableInPolyTime.fst encPairU encUnary).comp' hp
    have hp2 := (ComputableInPolyTime.snd encPairU encUnary).comp' hp
    have hlo := (ComputableInPolyTime.fst encUnary encUnary).comp' hp1
    have hhi := (ComputableInPolyTime.snd encUnary encUnary).comp' hp1
    have hlen := ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.unary_sub' hhi hlo)
    have his0 : ComputableInPolyTime
        (fun x : Bool × ((ℕ × ℕ) × ℕ) ↦ decide (x.2.2 = 0))
        (encPair encBool encSeg) encBool :=
      (ComputableInPolyTime.unary_beq hp2
        (ComputableInPolyTime.const (encOut := encUnary) 0)).of_enc_eq fun x ↦
        congrArg encBool <| by by_cases h : x.2.2 = 0 <;> simp [h]
    have hleft : ComputableInPolyTime
        (fun x : Bool × ((ℕ × ℕ) × ℕ) ↦
          if x.2.2 = 0 then (0 : ℤ) else 2 * (x.2.1.1 : ℤ) + 1)
        (encPair encBool encSeg) encIntBin :=
      (his0.ite (ComputableInPolyTime.const (encOut := encIntBin) 0)
        (computableInPolyTime_twoMulIntPlus1.comp' hlo)).of_enc_eq fun x ↦
        congrArg encIntBin <| by by_cases h : x.2.2 = 0 <;> simp [h]
    have hright := computableInPolyTime_twoMulInt.comp' hhi
    exact (computableInPolyTime_iocChain_ofTuple.comp'
      (hlen.prod (hleft.prod hright))).of_enc_eq fun _ ↦ congrArg encIOCChain rfl
  let fZ : BalancedSATInstance → ℕ → List IOCChain := fun F r ↦
    zChainsForVar (iocTau F) (varOccPositions F r)
  have hstep : ComputableInPolyTime (fun p : BalancedSATInstance × ℕ ↦ fZ p.1 p.2)
      encFr (encList encIOCChain) :=
    (ComputableInPolyTime.mapWith hbody (ComputableInPolyTime.const (encOut := encBool) false)
      hsegs).of_enc_eq fun p ↦ congrArg (encList encIOCChain) (zChainsForVar_eq ..)
  exact (ComputableInPolyTime.flatMapWithInput hrange hstep).of_enc_eq fun F ↦
    congrArg (encList encIOCChain) (zChains_eq F)

/-- **Polynomial-time computability of `balancedSATToIOC`**: the Appendix A reduction from
`BalancedSATInstance` to full binary `IOCInstance` is computable in polynomial time. -/
theorem computableInPolyTime_balancedSATToIOC :
    ComputableInPolyTime balancedSATToIOC encBalancedSAT encIOCInstance := by
  have happ := ComputableInPolyTime.listAppend encIOCChain
  have h12 := happ.comp' (computableInPolyTime_bLChains.prod computableInPolyTime_bRChains)
  have h123 := happ.comp' (h12.prod computableInPolyTime_bCChains)
  have h1234 := happ.comp' (h123.prod computableInPolyTime_xChains)
  have h12345 := happ.comp' (h1234.prod computableInPolyTime_yChains)
  have hall := happ.comp' (h12345.prod computableInPolyTime_zChains)
  have hm := ComputableInPolyTime.unary_to_binary.comp' computableInPolyTime_iocMachines
  have hτ := ComputableInPolyTime.unary_to_binary.comp' computableInPolyTime_iocTau
  exact (computableInPolyTime_iocInstance_ofTuple.comp' (hall.prod (hm.prod hτ))).of_enc_eq
    fun F ↦ congrArg encIOCInstance (balancedSATToIOC_eq F)

/-! ### Main Appendix A NP-hardness theorem -/

/-- **NP-hardness of `P | ioc, p_j = 1 | C_max`** (`arXiv:2608.29418`, Appendix A,
`main.tex:759–1005`): makespan minimization for unit-time jobs with interval-ordered chain
precedence constraints is NP-hard under full binary encoding. -/
theorem ioc_npHard : Cslib.Complexity.NPHard encIOCInstance IOCDecision :=
  ThreeSAT_npHard.trans
    ⟨fun φ ↦ balancedSATToIOC (threeSATToBalancedSAT φ),
     computableInPolyTime_balancedSATToIOC.comp computableInPolyTime_threeSATToBalancedSAT,
     fun φ ↦ by
       have hwf := threeSATToBalancedSAT_wellFormed φ
       rw [← mem_balancedSAT_threeSATToBalancedSAT_iff φ]
       exact (balancedSATToIOC_mem_iff hwf.1 hwf.2.1 hwf.2.2).symm⟩

end Papers.arxiv_2608_29418
