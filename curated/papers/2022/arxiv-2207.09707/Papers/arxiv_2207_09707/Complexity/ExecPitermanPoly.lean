module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.Complexity.ExecPiterman
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
# Polynomial-Time Certificate for Plain-Table Piterman DPA Construction

Proves `computableInPolyTime_buildPitermanDPATable`: building the Piterman deterministic parity
automaton table `buildPitermanDPATable T pad` is computable in polynomial time in `(T, pad)` with
`pad` encoded in unary.

## Main results

* `Papers.arxiv_2207_09707.computableInPolyTime_buildPitermanDPATable`: unconditional
  polynomial-time certificate for `buildPitermanDPATable`.

## References

* N. Piterman, *From Nondeterministic Büchi and Streett Automata to Deterministic Parity
  Automata*, LMCS 3(3:5):1–21, 2007.
* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

open Turing.MultiTapeTM

private theorem poly_congr {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut := by
  rwa [show g = f from funext fun x => (h x).symm]

private theorem computableInPolyTime_bitsAppend :
    ComputableInPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2)
      (encPair encBits encBits) encBits := by
  have hlist : ComputableInPolyTime (fun p : List Bool × List Bool => [p.1, p.2])
      (encPair encBits encBits) (encList encBits) :=
    (ComputableInPolyTime.cons encBits).comp
      ((ComputableInPolyTime.fst encBits encBits).prod
        ((ComputableInPolyTime.cons encBits).comp
          ((ComputableInPolyTime.snd encBits encBits).prod (ComputableInPolyTime.const []))))
  have hflat := ComputableInPolyTime.bitsFlatten hlist
  convert hflat using 1
  funext ⟨u, v⟩
  simp

private theorem computableInPolyTime_memBoolSet :
    ComputableInPolyTime (fun p : List Bool × ℕ => memBoolSet p.1 p.2)
      (encPair encBits encUnary) encBool := by
  have h := ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.bitsGetElem? (ComputableInPolyTime.fst encBits encUnary)
      (ComputableInPolyTime.snd encBits encUnary))
    (ComputableInPolyTime.const false)
  convert h using 1
  funext ⟨bs, s⟩
  exact List.getD_eq_getElem?_getD.symm

private theorem computableInPolyTime_nonEmptyBoolSet :
    ComputableInPolyTime nonEmptyBoolSet encBits encBool :=
  ComputableInPolyTime.bitsAnyWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.snd encBits encBool)

private theorem computableInPolyTime_pitNodeGetD :
    ComputableInPolyTime
      (fun p : (ℕ × PitTree) × ℕ => p.1.2.getD p.2 (emptyBoolSet p.1.1, none))
      (encPair (encPair encUnary encPitTree) encUnary) encPitNode := by
  let encIn := encPair (encPair encUnary encPitTree) encUnary
  have hq : ComputableInPolyTime (fun p : (ℕ × PitTree) × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have htr : ComputableInPolyTime (fun p : (ℕ × PitTree) × ℕ => p.1.2) encIn encPitTree :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun p : (ℕ × PitTree) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hopt := ComputableInPolyTime.getElem? (encA := encPitNode) (encL := encPitTree) htr hi
  have hdef : ComputableInPolyTime (fun p : (ℕ × PitTree) × ℕ => (emptyBoolSet p.1.1, none))
      encIn encPitNode :=
    ((ComputableInPolyTime.bitsReplicate false).comp hq).prod (ComputableInPolyTime.const none)
  have h := ComputableInPolyTime.optionGetDWithInput hopt hdef
  convert h using 1
  funext ⟨⟨q, tr⟩, i⟩
  exact List.getD_eq_getElem?_getD.symm

private theorem computableInPolyTime_pitInitTable :
    ComputableInPolyTime pitInitTable encTableNBA encPitTree := by
  have hinit : ComputableInPolyTime (fun T : TableNBA => T.2.1) encTableNBA encBits :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hnode : ComputableInPolyTime (fun T : TableNBA => (T.2.1, (none : Option ℕ)))
      encTableNBA encPitNode :=
    hinit.prod (ComputableInPolyTime.const none)
  exact (computableInPolyTime_nonEmptyBoolSet.comp hinit).ite'
    ((ComputableInPolyTime.cons encPitNode).comp (hnode.prod (ComputableInPolyTime.const [])))
    (ComputableInPolyTime.const [])

private theorem computableInPolyTime_nbaImgTable :
    ComputableInPolyTime (fun p : (TableNBA × List Bool) × ℕ => nbaImgTable p.1.1 p.1.2 p.2)
      (encPair (encPair encTableNBA encBits) encUnary) encBits := by
  let encIn := encPair (encPair encTableNBA encBits) encUnary
  have hT : ComputableInPolyTime (fun p : (TableNBA × List Bool) × ℕ => p.1.1) encIn encTableNBA :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hbs : ComputableInPolyTime (fun p : (TableNBA × List Bool) × ℕ => p.1.2) encIn encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have ha : ComputableInPolyTime (fun p : (TableNBA × List Bool) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hq : ComputableInPolyTime (fun p : (TableNBA × List Bool) × ℕ => p.1.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hT
  have htrans : ComputableInPolyTime
      (fun p : (TableNBA × List Bool) × ℕ => p.1.1.2.2.2) encIn (encList (encList encBits)) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hT))
  have hrowA : ComputableInPolyTime
      (fun p : (TableNBA × List Bool) × ℕ => p.1.1.2.2.2.getD p.2 []) encIn (encList encBits) :=
    ComputableInPolyTime.listGetDWithInput htrans ha []
  simp_rw [nbaImgTable_eq]
  refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hq) ?_
  let enc1 := encPair encIn encUnary
  have hq1 := hq.comp (ComputableInPolyTime.fst encIn encUnary)
  refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hq1) ?_
  have hbase := (ComputableInPolyTime.fst encIn encUnary).comp
    (ComputableInPolyTime.fst enc1 encUnary)
  have hbs2 := hbs.comp hbase
  have hrowA2 := hrowA.comp hbase
  have hs'2 := (ComputableInPolyTime.snd encIn encUnary).comp
    (ComputableInPolyTime.fst enc1 encUnary)
  have hs2 := ComputableInPolyTime.snd enc1 encUnary
  have hrowS := ComputableInPolyTime.listGetDWithInput hrowA2 hs2 []
  have hbit := computableInPolyTime_memBoolSet.comp (hrowS.prod hs'2)
  exact ComputableInPolyTime.bool_and'
    (computableInPolyTime_memBoolSet.comp (hbs2.prod hs2)) hbit

private theorem computableInPolyTime_pitMerge :
    ComputableInPolyTime (fun p : ℕ × PitTree => pitMerge p.1 p.2)
      (encPair encUnary encPitTree) encPitTree := by
  let encIn := encPair encUnary encPitTree
  have hinner : ComputableInPolyTime
      (fun p : (ℕ × PitTree) × (List Bool × Option ℕ) =>
        let acc := p.1.2
        let node := p.2
        let lbl1 :=
          match node.2 with
          | none => node.1
          | some pr => interBoolSet node.1 (acc.getD pr (emptyBoolSet p.1.1, none)).1
        acc.foldl (fun cur prev =>
          if prev.2 == node.2 then diffBoolSet cur prev.1 else cur) lbl1)
      (encPair (encPair encUnary encPitTree) encPitNode) encBits := by
    let encS := encPair (encPair encUnary encPitTree) encPitNode
    have hacc : ComputableInPolyTime (fun p : (ℕ × PitTree) × (List Bool × Option ℕ) => p.1.2)
        encS encPitTree :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hnd : ComputableInPolyTime (fun p : (ℕ × PitTree) × (List Bool × Option ℕ) => p.2)
        encS encPitNode := ComputableInPolyTime.snd _ _
    have hlbl : ComputableInPolyTime (fun p : (ℕ × PitTree) × (List Bool × Option ℕ) => p.2.1)
        encS encBits := (ComputableInPolyTime.fst _ _).comp hnd
    have hpar : ComputableInPolyTime (fun p : (ℕ × PitTree) × (List Bool × Option ℕ) => p.2.2)
        encS (encOption encUnary) := (ComputableInPolyTime.snd _ _).comp hnd
    have hlbl1 : ComputableInPolyTime
        (fun p : (ℕ × PitTree) × (List Bool × Option ℕ) =>
          p.2.2.elim p.2.1 fun pr =>
            interBoolSet p.2.1 (p.1.2.getD pr (emptyBoolSet p.1.1, none)).1)
        encS encBits :=
      ComputableInPolyTime.optionElimWithInput hpar hlbl
        ((ComputableInPolyTime.bitsZipWith (· && ·)).comp
          ((hlbl.comp (ComputableInPolyTime.fst encS encUnary)).prod
            ((ComputableInPolyTime.fst encBits (encOption encUnary)).comp
              (computableInPolyTime_pitNodeGetD.comp
                (((ComputableInPolyTime.fst (encPair encUnary encPitTree) encPitNode).comp
                  (ComputableInPolyTime.fst encS encUnary)).prod
                  (ComputableInPolyTime.snd encS encUnary))))))
    have hstepD : ComputableInPolyTime
        (fun q : (Option ℕ × List Bool) × (List Bool × Option ℕ) =>
          if q.2.2 == q.1.1 then diffBoolSet q.1.2 q.2.1 else q.1.2)
        (encPair (encPair (encOption encUnary) encBits) encPitNode) encBits := by
      let encD := encPair (encPair (encOption encUnary) encBits) encPitNode
      have hnp : ComputableInPolyTime
          (fun q : (Option ℕ × List Bool) × (List Bool × Option ℕ) => q.1.1)
          encD (encOption encUnary) :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hcur : ComputableInPolyTime
          (fun q : (Option ℕ × List Bool) × (List Bool × Option ℕ) => q.1.2) encD encBits :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hpp : ComputableInPolyTime
          (fun q : (Option ℕ × List Bool) × (List Bool × Option ℕ) => q.2.2)
          encD (encOption encUnary) :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hpl : ComputableInPolyTime
          (fun q : (Option ℕ × List Bool) × (List Bool × Option ℕ) => q.2.1) encD encBits :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      exact (ComputableInPolyTime.beq hpp hnp).ite'
        ((ComputableInPolyTime.bitsZipWith (fun x y => x && !y)).comp (hcur.prod hpl)) hcur
    have hfold := ComputableInPolyTime.foldlWith (encP := encOption encUnary)
      (encA := encPitNode) (encB := encBits) (encL := encPitTree)
      (par := fun p : (ℕ × PitTree) × (List Bool × Option ℕ) => p.2.2)
      (list := fun p => p.1.2)
      (init := fun p => p.2.2.elim p.2.1 fun pr =>
        interBoolSet p.2.1 (p.1.2.getD pr (emptyBoolSet p.1.1, none)).1)
      (step := fun np cur prev => if prev.2 == np then diffBoolSet cur prev.1 else cur)
      hpar hacc hlbl1 hstepD
      (B := fun p => (encS p).length)
      (PolyBounded.of_forall_le 1 1 fun p => by
        dsimp only [encS]; simp only [one_mul, pow_one]; omega)
      (fun p i _ => by
        have hlen_step : ∀ (l : PitTree) (cur : List Bool),
            (l.foldl (fun c prev => if prev.2 == p.2.2 then diffBoolSet c prev.1 else c)
              cur).length ≤ cur.length := by
          intro l
          induction l with
          | nil => intro cur; exact le_rfl
          | cons pr l ih =>
            intro cur
            simp only [List.foldl_cons]
            refine le_trans (ih _) ?_
            split_ifs
            · exact diffBoolSet_length_le _ _
            · exact le_rfl
        have hlen_init : (p.2.2.elim p.2.1 fun pr =>
            interBoolSet p.2.1 (p.1.2.getD pr (emptyBoolSet p.1.1, none)).1).length ≤
            p.2.1.length := by
          cases p.2.2
          · exact le_rfl
          · simp only [Option.elim_some]; exact interBoolSet_length_le _ _
        have hp21 : p.2.1.length ≤ (encS p).length := by
          dsimp only [encS]; rw [encPitNode_eq]
          simp only [length_encPair, encBits_apply]
          omega
        simp only [encBits_apply]
        exact le_trans (hlen_step _ _) (le_trans hlen_init hp21))
    convert hfold using 1
    funext ⟨⟨q, acc⟩, ⟨lbl, par⟩⟩
    cases par <;> rfl
  have houter_step : ComputableInPolyTime
      (fun p : (ℕ × PitTree) × (List Bool × Option ℕ) =>
        let acc := p.1.2
        let node := p.2
        let lbl1 :=
          match node.2 with
          | none => node.1
          | some pr => interBoolSet node.1 (acc.getD pr (emptyBoolSet p.1.1, none)).1
        let lbl2 := acc.foldl (fun cur prev =>
          if prev.2 == node.2 then diffBoolSet cur prev.1 else cur) lbl1
        acc ++ [(lbl2, node.2)])
      (encPair (encPair encUnary encPitTree) encPitNode) encPitTree := by
    let encS := encPair (encPair encUnary encPitTree) encPitNode
    have hacc : ComputableInPolyTime (fun p : (ℕ × PitTree) × (List Bool × Option ℕ) => p.1.2)
        encS encPitTree :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hpar : ComputableInPolyTime (fun p : (ℕ × PitTree) × (List Bool × Option ℕ) => p.2.2)
        encS (encOption encUnary) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    exact (ComputableInPolyTime.listAppend encPitNode).comp
      (hacc.prod ((ComputableInPolyTime.cons encPitNode).comp
        ((hinner.prod hpar).prod (ComputableInPolyTime.const []))))
  refine ComputableInPolyTime.foldlWith (encP := encUnary) (encA := encPitNode)
    (encB := encPitTree) (encL := encPitTree)
    (par := Prod.fst) (list := Prod.snd) (init := fun _ => [])
    (step := fun q acc node =>
      let lbl1 :=
        match node.2 with
        | none => node.1
        | some pr => interBoolSet node.1 (acc.getD pr (emptyBoolSet q, none)).1
      let lbl2 := acc.foldl (fun cur prev =>
        if prev.2 == node.2 then diffBoolSet cur prev.1 else cur) lbl1
      acc ++ [(lbl2, node.2)])
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    (ComputableInPolyTime.const []) houter_step
    (B := fun p => 3 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 3 2 fun _ => by dsimp only [encIn]; exact le_rfl)
    (fun p i _ => ?_)
  have hinv : ∀ (l acc : PitTree),
      (∀ nd ∈ l, (encPitNode nd).length ≤ (encIn p).length) →
      (∀ nd ∈ acc, (encPitNode nd).length ≤ (encIn p).length) →
      let res := l.foldl (fun acc node =>
        let lbl1 :=
          match node.2 with
          | none => node.1
          | some pr => interBoolSet node.1 (acc.getD pr (emptyBoolSet p.1, none)).1
        let lbl2 := acc.foldl (fun cur prev =>
          if prev.2 == node.2 then diffBoolSet cur prev.1 else cur) lbl1
        acc ++ [(lbl2, node.2)]) acc
      res.length = acc.length + l.length ∧
      ∀ nd ∈ res, (encPitNode nd).length ≤ (encIn p).length := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact ⟨by simp, hacc⟩
    | cons node l ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      have hnd := hl node (List.mem_cons_self ..)
      have hlen_lbl2 : ∀ (cur : List Bool), cur.length ≤ node.1.length →
          (acc.foldl (fun c prev => if prev.2 == node.2 then diffBoolSet c prev.1 else c)
            cur).length ≤ node.1.length := by
        intro cur hcur
        have hstepL : ∀ (ps : PitTree) (c : List Bool),
            (ps.foldl (fun c prev => if prev.2 == node.2 then diffBoolSet c prev.1 else c)
              c).length ≤ c.length := by
          intro ps
          induction ps with
          | nil => intro c; exact le_rfl
          | cons pr ps ihp =>
            intro c; simp only [List.foldl_cons]
            refine le_trans (ihp _) ?_
            split_ifs
            · exact diffBoolSet_length_le _ _
            · exact le_rfl
        exact le_trans (hstepL acc cur) hcur
      have hlbl1_le : (match node.2 with
          | none => node.1
          | some pr => interBoolSet node.1 (acc.getD pr (emptyBoolSet p.1, none)).1).length ≤
          node.1.length := by
        cases node.2
        · exact le_rfl
        · exact interBoolSet_length_le _ _
      have hnew_le : (encPitNode ((acc.foldl (fun c prev =>
          if prev.2 == node.2 then diffBoolSet c prev.1 else c)
            (match node.2 with
            | none => node.1
            | some pr => interBoolSet node.1 (acc.getD pr (emptyBoolSet p.1, none)).1)),
          node.2)).length ≤ (encIn p).length := by
        have h2 := hlen_lbl2 _ hlbl1_le
        rw [encPitNode_eq] at hnd ⊢
        rw [length_encPair] at hnd ⊢
        simp only [encBits_apply] at hnd ⊢
        omega
      obtain ⟨h1, h2⟩ := ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hacc x hx
        · rw [List.mem_singleton.mp hx]; exact hnew_le
      exact ⟨by simp at h1 ⊢; omega, h2⟩
  have htr_elem : ∀ nd ∈ p.2.take i, (encPitNode nd).length ≤ (encIn p).length := by
    intro nd hnd
    have hmem : nd ∈ p.2 := List.mem_of_mem_take hnd
    have h1 := (inferInstance : SizedListEncoding encPitNode encPitTree).length_elem_le p.2 nd hmem
    have h2 : (encPitTree p.2).length ≤ (encIn p).length := by
      dsimp only [encIn]; rw [length_encPair]; omega
    omega
  obtain ⟨hlen_res, helem_res⟩ := hinv (p.2.take i) [] htr_elem (fun _ h => by simp at h)
  have hlen_p2 : p.2.length ≤ (encIn p).length := by
    have h1 := (inferInstance : SizedListEncoding encPitNode encPitTree).length_le p.2
    have h2 : (encPitTree p.2).length ≤ (encIn p).length := by
      dsimp only [encIn]; rw [length_encPair]; omega
    omega
  set res := (p.2.take i).foldl (fun acc node =>
    let lbl1 :=
      match node.2 with
      | none => node.1
      | some pr => interBoolSet node.1 (acc.getD pr (emptyBoolSet p.1, none)).1
    let lbl2 := acc.foldl (fun cur prev =>
      if prev.2 == node.2 then diffBoolSet cur prev.1 else cur) lbl1
    acc ++ [(lbl2, node.2)]) []
  have hres_le : res.length ≤ (encIn p).length := by
    change res.length = [].length + (p.2.take i).length at hlen_res
    rw [hlen_res]; simp; omega
  have hlist_le : (encPitTree res).length ≤ res.length * (2 * (encIn p).length + 1) :=
    length_encList_le encPitNode res helem_res
  have hmul_le : res.length * (2 * (encIn p).length + 1) ≤ 3 * ((encIn p).length + 1) ^ 2 := by
    have h1 : 2 * (encIn p).length + 1 ≤ 3 * ((encIn p).length + 1) := by omega
    calc res.length * (2 * (encIn p).length + 1)
        ≤ ((encIn p).length + 1) * (3 * ((encIn p).length + 1)) := Nat.mul_le_mul (by omega) h1
      _ = 3 * ((encIn p).length + 1) ^ 2 := by rw [sq, Nat.mul_left_comm]
  exact le_trans hlist_le hmul_le

private theorem computableInPolyTime_pitIsGreen :
    ComputableInPolyTime (fun p : (ℕ × PitTree) × ℕ => pitIsGreen p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encPitTree) encUnary) encBool := by
  let encIn := encPair (encPair encUnary encPitTree) encUnary
  have hq : ComputableInPolyTime (fun p : (ℕ × PitTree) × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hmer : ComputableInPolyTime (fun p : (ℕ × PitTree) × ℕ => p.1.2) encIn encPitTree :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun p : (ℕ × PitTree) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hlbl : ComputableInPolyTime
      (fun p : (ℕ × PitTree) × ℕ => (p.1.2.getD p.2 (emptyBoolSet p.1.1, none)).1)
      encIn encBits :=
    (ComputableInPolyTime.fst encBits (encOption encUnary)).comp computableInPolyTime_pitNodeGetD
  simp_rw [pitIsGreen_eq]
  refine ComputableInPolyTime.bool_and' (computableInPolyTime_nonEmptyBoolSet.comp hlbl) ?_
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hq) ?_
  let enc1 := encPair encIn encUnary
  have hlbl1 := hlbl.comp (ComputableInPolyTime.fst encIn encUnary)
  have hs1 := ComputableInPolyTime.snd encIn encUnary
  have hmer1 := hmer.comp (ComputableInPolyTime.fst encIn encUnary)
  refine ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_not.comp (computableInPolyTime_memBoolSet.comp (hlbl1.prod hs1))) ?_
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encPitNode).comp hmer1)) ?_
  have hbase := (ComputableInPolyTime.fst encIn encUnary).comp
    (ComputableInPolyTime.fst enc1 encUnary)
  have hq2 := hq.comp hbase
  have hmer2 := hmer.comp hbase
  have hj2 := hj.comp hbase
  have hs2 := hs1.comp (ComputableInPolyTime.fst enc1 encUnary)
  have hc2 := ComputableInPolyTime.snd enc1 encUnary
  have hndC := computableInPolyTime_pitNodeGetD.comp ((hq2.prod hmer2).prod hc2)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.beq ((ComputableInPolyTime.snd _ _).comp hndC)
      ((ComputableInPolyTime.optionSome encUnary).comp hj2))
    (computableInPolyTime_memBoolSet.comp (((ComputableInPolyTime.fst _ _).comp hndC).prod hs2))

private theorem computableInPolyTime_pitGreenAncs :
    ComputableInPolyTime (fun p : ℕ × PitTree => pitGreenAncs p.1 p.2)
      (encPair encUnary encPitTree) encBits := by
  let encIn := encPair encUnary encPitTree
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × PitTree) × List Bool) × ℕ =>
        let g :=
          match (q.1.1.2.getD q.2 (emptyBoolSet q.1.1.1, none)).2 with
          | none => false
          | some p => pitIsGreen q.1.1.1 q.1.1.2 p || q.1.2.getD p false
        q.1.2 ++ [g])
      (encPair (encPair encIn encBits) encUnary) encBits := by
    let encS := encPair (encPair encIn encBits) encUnary
    have hpar : ComputableInPolyTime (fun q : ((ℕ × PitTree) × List Bool) × ℕ => q.1.1)
        encS encIn := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hacc : ComputableInPolyTime (fun q : ((ℕ × PitTree) × List Bool) × ℕ => q.1.2)
        encS encBits := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hj : ComputableInPolyTime (fun q : ((ℕ × PitTree) × List Bool) × ℕ => q.2)
        encS encUnary := ComputableInPolyTime.snd _ _
    have hnd := computableInPolyTime_pitNodeGetD.comp (hpar.prod hj)
    have hg : ComputableInPolyTime
        (fun q : ((ℕ × PitTree) × List Bool) × ℕ =>
          (q.1.1.2.getD q.2 (emptyBoolSet q.1.1.1, none)).2.elim false fun p =>
            pitIsGreen q.1.1.1 q.1.1.2 p || q.1.2.getD p false) encS encBool :=
      ComputableInPolyTime.optionElimWithInput ((ComputableInPolyTime.snd _ _).comp hnd)
        (ComputableInPolyTime.const false)
        (ComputableInPolyTime.bool_or'
          (computableInPolyTime_pitIsGreen.comp
            ((hpar.comp (ComputableInPolyTime.fst encS encUnary)).prod
              (ComputableInPolyTime.snd encS encUnary)))
          (computableInPolyTime_memBoolSet.comp
            ((hacc.comp (ComputableInPolyTime.fst encS encUnary)).prod
              (ComputableInPolyTime.snd encS encUnary))))
    have hg_bits : ComputableInPolyTime
        (fun q : ((ℕ × PitTree) × List Bool) × ℕ =>
          [(q.1.1.2.getD q.2 (emptyBoolSet q.1.1.1, none)).2.elim false fun p =>
            pitIsGreen q.1.1.1 q.1.1.2 p || q.1.2.getD p false]) encS encBits :=
      hg.of_enc_eq fun _ => rfl
    have h := computableInPolyTime_bitsAppend.comp (hacc.prod hg_bits)
    convert h using 1
    funext ⟨⟨⟨q, mer⟩, acc⟩, j⟩
    dsimp only [Function.comp_apply]
    cases (mer.getD j (emptyBoolSet q, none)).2 <;> rfl
  refine ComputableInPolyTime.foldlWith (encP := encIn) (encA := encUnary) (encB := encBits)
    (encL := encList encUnary) (par := id)
    (list := fun p : ℕ × PitTree => List.range p.2.length) (init := fun _ => [])
    (step := fun pa acc j =>
      let g :=
        match (pa.2.getD j (emptyBoolSet pa.1, none)).2 with
        | none => false
        | some pr => pitIsGreen pa.1 pa.2 pr || acc.getD pr false
      acc ++ [g])
    ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encPitNode).comp (ComputableInPolyTime.snd _ _)))
    (ComputableInPolyTime.const []) hstep
    (B := fun p => (encIn p).length)
    (PolyBounded.of_forall_le 1 1 fun p => by
      dsimp only [encIn]; simp only [one_mul, pow_one]; omega)
    (fun p i hi => ?_)
  have hlen : ∀ (l : List ℕ) (acc : List Bool),
      (l.foldl (fun a j =>
        let g :=
          match (p.2.getD j (emptyBoolSet p.1, none)).2 with
          | none => false
          | some pr => pitIsGreen p.1 p.2 pr || a.getD pr false
        a ++ [g]) acc).length = acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih => intro acc; simp only [List.foldl_cons]; rw [ih]; simp; omega
  have hp2 : p.2.length ≤ (encIn p).length := by
    have h1 := (inferInstance : SizedListEncoding encPitNode encPitTree).length_le p.2
    have h2 : (encPitTree p.2).length ≤ (encIn p).length := by
      dsimp only [encIn]; rw [length_encPair]; omega
    omega
  dsimp only [id, encBits_apply]
  rw [hlen]
  simp at hi ⊢
  omega

private theorem computableInPolyTime_findMinNat {α : Type} {encIn : α ↪ List Bool}
    {bound defaultVal : α → ℕ} {pred : α → ℕ → Bool}
    (hb : ComputableInPolyTime bound encIn encUnary)
    (hd : ComputableInPolyTime defaultVal encIn encUnary)
    (hp : ComputableInPolyTime (fun p : α × ℕ => pred p.1 p.2) (encPair encIn encUnary) encBool)
    (B : α → ℕ) (hB : PolyBounded (fun x => (encIn x).length) B)
    (hbd : ∀ x, bound x + defaultVal x ≤ B x) :
    ComputableInPolyTime (fun x => findMinNat (bound x) (defaultVal x) (pred x))
      encIn encUnary := by
  have hstep : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => if q.1.2 == defaultVal q.1.1 && pred q.1.1 q.2 then q.2 else q.1.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary := by
    let encS := encPair (encPair encIn encUnary) encUnary
    have hx : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.1) encS encIn :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hacc : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.2) encS encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hj : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.2) encS encUnary :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hacc (hd.comp hx)) (hp.comp (hx.prod hj))).ite' hj hacc
  refine ComputableInPolyTime.foldlWith (encP := encIn) (encA := encUnary) (encB := encUnary)
    (encL := encList encUnary)
    (par := id) (list := fun x => List.range (bound x)) (init := defaultVal)
    (step := fun x acc j => if acc == defaultVal x && pred x j then j else acc)
    ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hb) hd hstep
    (B := B) hB (fun x i _ => ?_)
  have hle : ∀ (l : List ℕ) (acc : ℕ), acc ≤ B x → (∀ j ∈ l, j < bound x) →
      l.foldl (fun a j => if a == defaultVal x && pred x j then j else a) acc ≤ B x := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons j l ih =>
      intro acc hacc hl
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      split_ifs
      · have := hl j (List.mem_cons_self ..); have := hbd x; omega
      · exact hacc
  dsimp only [id, encUnary_apply]
  rw [List.length_replicate]
  exact hle _ (defaultVal x) (by have := hbd x; omega) fun j hj =>
    List.mem_range.mp (List.mem_of_mem_take hj)

private theorem computableInPolyTime_pitMergedTable :
    ComputableInPolyTime (fun p : (TableNBA × PitTree) × ℕ => pitMergedTable p.1.1 p.1.2 p.2)
      (encPair (encPair encTableNBA encPitTree) encUnary) encPitTree := by
  let encIn := encPair (encPair encTableNBA encPitTree) encUnary
  have hT : ComputableInPolyTime (fun p : (TableNBA × PitTree) × ℕ => p.1.1) encIn encTableNBA :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have htr : ComputableInPolyTime (fun p : (TableNBA × PitTree) × ℕ => p.1.2) encIn encPitTree :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have ha : ComputableInPolyTime (fun p : (TableNBA × PitTree) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hq : ComputableInPolyTime (fun p : (TableNBA × PitTree) × ℕ => p.1.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hT
  have hacc : ComputableInPolyTime
      (fun p : (TableNBA × PitTree) × ℕ => p.1.1.2.2.1) encIn encBits :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hT))
  have holdLen : ComputableInPolyTime
      (fun p : (TableNBA × PitTree) × ℕ => p.1.2.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encPitNode).comp htr
  have hexp : ComputableInPolyTime
      (fun p : (TableNBA × PitTree) × ℕ =>
        p.1.2.map fun node => (nbaImgTable p.1.1 node.1 p.2, node.2)) encIn encPitTree :=
    ComputableInPolyTime.mapWithInput htr
      ((computableInPolyTime_nbaImgTable.comp
        (((hT.comp (ComputableInPolyTime.fst encIn encPitNode)).prod
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd encIn encPitNode))).prod
          (ha.comp (ComputableInPolyTime.fst encIn encPitNode)))).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd encIn encPitNode)))
  have hsp : ComputableInPolyTime
      (fun p : (TableNBA × PitTree) × ℕ =>
        (List.range p.1.2.length).map fun i =>
          (interBoolSet ((p.1.2.map fun node => (nbaImgTable p.1.1 node.1 p.2, node.2)).getD i
            (emptyBoolSet p.1.1.1, none)).1 p.1.1.2.2.1, some i)) encIn encPitTree :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp holdLen)
      (((ComputableInPolyTime.bitsZipWith (· && ·)).comp
        (((ComputableInPolyTime.fst encBits (encOption encUnary)).comp
          (computableInPolyTime_pitNodeGetD.comp
            (((hq.comp (ComputableInPolyTime.fst encIn encUnary)).prod
              (hexp.comp (ComputableInPolyTime.fst encIn encUnary))).prod
              (ComputableInPolyTime.snd encIn encUnary)))).prod
          (hacc.comp (ComputableInPolyTime.fst encIn encUnary)))).prod
        ((ComputableInPolyTime.optionSome encUnary).comp (ComputableInPolyTime.snd encIn encUnary)))
  exact computableInPolyTime_pitMerge.comp
    (hq.prod ((ComputableInPolyTime.listAppend encPitNode).comp (hexp.prod hsp)))

private def pitStepFromMerged (q oldLen : ℕ) (merged : PitTree) : PitTree × ℕ :=
  let greenAncs := pitGreenAncs q merged
  let surv := pitSurvives q merged greenAncs
  let minRem := findMinNat oldLen q fun j =>
    !nonEmptyBoolSet (merged.getD j (emptyBoolSet q, none)).1
  let minGrn := findMinNat oldLen q fun j =>
    surv j && pitIsGreen q merged j
  let prio := min (2 * minRem + 1) (2 * minGrn + 2)
  let survIndices := (List.range merged.length).filter surv
  let nextTree := survIndices.map fun j =>
    let node := merged.getD j (emptyBoolSet q, none)
    (node.1, node.2.map (pitNewIdx surv))
  (nextTree, prio)

private theorem computableInPolyTime_pitStepFromMerged :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × PitTree => pitStepFromMerged p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encPitTree) (encPair encPitTree encUnary) := by
  let encIn := encPair (encPair encUnary encUnary) encPitTree
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × PitTree => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have holdLen : ComputableInPolyTime (fun p : (ℕ × ℕ) × PitTree => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hmer : ComputableInPolyTime (fun p : (ℕ × ℕ) × PitTree => p.2) encIn encPitTree :=
    ComputableInPolyTime.snd _ _
  have hga : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × PitTree => pitGreenAncs p.1.1 p.2) encIn encBits :=
    computableInPolyTime_pitGreenAncs.comp (hq.prod hmer)
  have hsurv : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × PitTree) × ℕ =>
        pitSurvives q.1.1.1 q.1.2 (pitGreenAncs q.1.1.1 q.1.2) q.2)
      (encPair encIn encUnary) encBool :=
    poly_congr
      (ComputableInPolyTime.bool_and'
        (computableInPolyTime_nonEmptyBoolSet.comp
          ((ComputableInPolyTime.fst encBits (encOption encUnary)).comp
            (computableInPolyTime_pitNodeGetD.comp
              (((hq.comp (ComputableInPolyTime.fst encIn encUnary)).prod
                (hmer.comp (ComputableInPolyTime.fst encIn encUnary))).prod
                (ComputableInPolyTime.snd encIn encUnary)))))
        (ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_memBoolSet.comp
            ((hga.comp (ComputableInPolyTime.fst encIn encUnary)).prod
              (ComputableInPolyTime.snd encIn encUnary)))))
      fun _ => by simp only [pitSurvives_eq, memBoolSet_eq, Function.comp_apply]
  have hbd_fn : ∀ p : (ℕ × ℕ) × PitTree, p.1.2 + p.1.1 ≤ (encIn p).length := by
    intro p
    dsimp only [encIn]
    rw [length_encPair, length_encPair]
    simp only [encUnary_apply, List.length_replicate]
    omega
  have hpb_len : PolyBounded (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    PolyBounded.of_forall_le 1 1 fun p => by dsimp only [encIn]; simp only [one_mul, pow_one]; omega
  have hminRem : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × PitTree =>
        findMinNat p.1.2 p.1.1 fun j =>
          !nonEmptyBoolSet (p.2.getD j (emptyBoolSet p.1.1, none)).1)
      encIn encUnary := by
    have hp1 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × PitTree) × ℕ =>
          !nonEmptyBoolSet (q.1.2.getD q.2 (emptyBoolSet q.1.1.1, none)).1)
        (encPair encIn encUnary) encBool :=
      poly_congr
        (ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_nonEmptyBoolSet.comp
            ((ComputableInPolyTime.fst encBits (encOption encUnary)).comp
              (computableInPolyTime_pitNodeGetD.comp
                (((hq.comp (ComputableInPolyTime.fst encIn encUnary)).prod
                  (hmer.comp (ComputableInPolyTime.fst encIn encUnary))).prod
                  (ComputableInPolyTime.snd encIn encUnary))))))
        fun _ => rfl
    exact computableInPolyTime_findMinNat holdLen hq hp1 (fun p => (encIn p).length) hpb_len hbd_fn
  have hminGrn : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × PitTree =>
        findMinNat p.1.2 p.1.1 fun j =>
          pitSurvives p.1.1 p.2 (pitGreenAncs p.1.1 p.2) j && pitIsGreen p.1.1 p.2 j)
      encIn encUnary := by
    have hp2 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × PitTree) × ℕ =>
          pitSurvives q.1.1.1 q.1.2 (pitGreenAncs q.1.1.1 q.1.2) q.2 &&
          pitIsGreen q.1.1.1 q.1.2 q.2)
        (encPair encIn encUnary) encBool :=
      poly_congr
        (ComputableInPolyTime.bool_and' hsurv
          (computableInPolyTime_pitIsGreen.comp
            (((hq.comp (ComputableInPolyTime.fst encIn encUnary)).prod
              (hmer.comp (ComputableInPolyTime.fst encIn encUnary))).prod
              (ComputableInPolyTime.snd encIn encUnary))))
        fun _ => rfl
    exact computableInPolyTime_findMinNat holdLen hq hp2 (fun p => (encIn p).length) hpb_len hbd_fn
  have hprio : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × PitTree => (pitStepFromMerged p.1.1 p.1.2 p.2).2)
      encIn encUnary :=
    poly_congr
      (ComputableInPolyTime.unary_min.comp
        ((ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hminRem))
            (ComputableInPolyTime.const 1)).prod
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hminGrn))
            (ComputableInPolyTime.const 2))))
      fun ⟨⟨q, ol⟩, m⟩ => by dsimp only [pitStepFromMerged, Function.comp_apply]
  have hsurvIdx : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × PitTree =>
        (List.range p.2.length).filter (pitSurvives p.1.1 p.2 (pitGreenAncs p.1.1 p.2)))
      encIn (encList encUnary) :=
    poly_congr
      (ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encPitNode).comp hmer))
        hsurv)
      fun _ => rfl
  have hnewIdx : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × PitTree) × ℕ =>
        pitNewIdx (pitSurvives q.1.1.1 q.1.2 (pitGreenAncs q.1.1.1 q.1.2)) q.2)
      (encPair encIn encUnary) encUnary :=
    poly_congr
      ((ComputableInPolyTime.length_list encUnary).comp
        (ComputableInPolyTime.filterWithInput
          (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encIn encUnary))
          (hsurv.comp (((ComputableInPolyTime.fst encIn encUnary).comp
            (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)).prod
            (ComputableInPolyTime.snd (encPair encIn encUnary) encUnary)))))
      fun _ => by rw [pitNewIdx_eq]; dsimp only [Function.comp_apply]
  have hnextTree : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × PitTree => (pitStepFromMerged p.1.1 p.1.2 p.2).1)
      encIn encPitTree := by
    have hnd : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × PitTree) × ℕ => q.1.2.getD q.2 (emptyBoolSet q.1.1.1, none))
        (encPair encIn encUnary) encPitNode :=
      poly_congr
        (computableInPolyTime_pitNodeGetD.comp
          (((hq.comp (ComputableInPolyTime.fst encIn encUnary)).prod
            (hmer.comp (ComputableInPolyTime.fst encIn encUnary))).prod
            (ComputableInPolyTime.snd encIn encUnary)))
        fun _ => rfl
    have hmapStep : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × PitTree) × ℕ =>
          let node := q.1.2.getD q.2 (emptyBoolSet q.1.1.1, none)
          (node.1, node.2.map (pitNewIdx (pitSurvives q.1.1.1 q.1.2 (pitGreenAncs q.1.1.1 q.1.2)))))
        (encPair encIn encUnary) encPitNode :=
      poly_congr
        (((ComputableInPolyTime.fst encBits (encOption encUnary)).comp hnd).prod
          (ComputableInPolyTime.optionMapWithInput
            ((ComputableInPolyTime.snd encBits (encOption encUnary)).comp hnd)
            (hnewIdx.comp (((ComputableInPolyTime.fst encIn encUnary).comp
              (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)).prod
              (ComputableInPolyTime.snd (encPair encIn encUnary) encUnary)))))
        fun _ => rfl
    exact poly_congr
      (ComputableInPolyTime.mapWithInput
        (f := fun (p : (ℕ × ℕ) × PitTree) (j : ℕ) =>
          let node := p.2.getD j (emptyBoolSet p.1.1, none)
          (node.1, node.2.map (pitNewIdx (pitSurvives p.1.1 p.2 (pitGreenAncs p.1.1 p.2)))))
        hsurvIdx hmapStep)
      fun ⟨⟨q, ol⟩, m⟩ => by dsimp only [pitStepFromMerged, Function.comp_apply]
  exact poly_congr (hnextTree.prod hprio) fun _ => Prod.mk.eta

private theorem computableInPolyTime_pitStepTable :
    ComputableInPolyTime (fun p : (TableNBA × PitTree) × ℕ => pitStepTable p.1.1 p.1.2 p.2)
      (encPair (encPair encTableNBA encPitTree) encUnary) (encPair encPitTree encUnary) := by
  let encIn := encPair (encPair encTableNBA encPitTree) encUnary
  have hT : ComputableInPolyTime (fun p : (TableNBA × PitTree) × ℕ => p.1.1) encIn encTableNBA :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have htr : ComputableInPolyTime (fun p : (TableNBA × PitTree) × ℕ => p.1.2) encIn encPitTree :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hq : ComputableInPolyTime (fun p : (TableNBA × PitTree) × ℕ => p.1.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hT
  have holdLen : ComputableInPolyTime
      (fun p : (TableNBA × PitTree) × ℕ => p.1.2.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encPitNode).comp htr
  exact poly_congr
    (computableInPolyTime_pitStepFromMerged.comp
      ((hq.prod holdLen).prod computableInPolyTime_pitMergedTable))
    fun ⟨⟨T, tr⟩, a⟩ => by
      rw [pitStepTable_apply]; dsimp only [pitStepFromMerged, Function.comp_apply]

private theorem computableInPolyTime_pitTreeBoundedBool :
    ComputableInPolyTime (fun p : ℕ × PitTree => pitTreeBoundedBool p.1 p.2)
      (encPair encUnary encPitTree) encBool := by
  let encIn := encPair encUnary encPitTree
  have hq : ComputableInPolyTime (fun p : ℕ × PitTree => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have htr : ComputableInPolyTime (fun p : ℕ × PitTree => p.2) encIn encPitTree :=
    ComputableInPolyTime.snd _ _
  simp_rw [pitTreeBoundedBool_eq]
  refine ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_le.comp
      (((ComputableInPolyTime.length_list encPitNode).comp htr).prod hq)) ?_
  refine ComputableInPolyTime.allWithInput htr ?_
  have hq1 := hq.comp (ComputableInPolyTime.fst encIn encPitNode)
  have hnd := ComputableInPolyTime.snd encIn encPitNode
  have hlblLen := (ComputableInPolyTime.length_bits).comp ((ComputableInPolyTime.fst _ _).comp hnd)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.decide_eq' hlblLen hq1)
    (ComputableInPolyTime.optionElimWithInput ((ComputableInPolyTime.snd _ _).comp hnd)
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.unary_lt.comp
        ((ComputableInPolyTime.snd _ _).prod (hq1.comp (ComputableInPolyTime.fst _ _)))))

private theorem length_encPitTree_of_bounded {q : ℕ} {tr : PitTree}
    (h : pitTreeBoundedBool q tr = true) :
    (encPitTree tr).length ≤ 10 * (q + 1) ^ 2 := by
  rw [pitTreeBoundedBool_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have helem : ∀ nd ∈ tr, (encPitNode nd).length ≤ 3 * q + 2 := by
    intro nd hnd
    have hnd' := h.2 nd hnd
    rw [Bool.and_eq_true, decide_eq_true_eq] at hnd'
    have hpar_len : (encOption encUnary nd.2).length ≤ q + 1 := by
      cases hp : nd.2 with
      | none => simp [encOption]
      | some p =>
        rw [hp] at hnd'
        simp only [Option.elim, decide_eq_true_eq] at hnd'
        simp only [encOption, Function.Embedding.coeFn_mk, Option.elim_some, List.length_cons,
          encUnary_apply, List.length_replicate]
        omega
    rw [encPitNode_eq, length_encPair]
    simp only [encBits_apply]
    omega
  have hlist := length_encList_le encPitNode tr helem
  have h1 : 2 * (3 * q + 2) + 1 ≤ 10 * (q + 1) := by omega
  calc (encPitTree tr).length
      ≤ tr.length * (2 * (3 * q + 2) + 1) := hlist
    _ ≤ (q + 1) * (10 * (q + 1)) := Nat.mul_le_mul (by omega) h1
    _ = 10 * (q + 1) ^ 2 := by rw [sq, Nat.mul_left_comm]

private def pitBFSAdd (T : TableNBA) (pad : ℕ) (tr : PitTree) (acc2 : List PitTree) (a : ℕ) :
    List PitTree :=
  let nxt := (pitStepTable T tr a).1
  if acc2.length < pad && !(acc2.contains nxt) && pitTreeBoundedBool T.1 nxt then
    acc2 ++ [nxt]
  else acc2

private theorem computableInPolyTime_pitBFSAdd :
    ComputableInPolyTime
      (fun q : (((TableNBA × ℕ) × PitTree) × List PitTree) × ℕ =>
        pitBFSAdd q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encTableNBA encUnary) encPitTree) (encList encPitTree))
        encUnary) (encList encPitTree) := by
  let encPar := encPair (encPair encTableNBA encUnary) encPitTree
  let encS := encPair (encPair encPar (encList encPitTree)) encUnary
  have hT : ComputableInPolyTime
      (fun q : (((TableNBA × ℕ) × PitTree) × List PitTree) × ℕ => q.1.1.1.1) encS encTableNBA :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hpad : ComputableInPolyTime
      (fun q : (((TableNBA × ℕ) × PitTree) × List PitTree) × ℕ => q.1.1.1.2) encS encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have htr : ComputableInPolyTime
      (fun q : (((TableNBA × ℕ) × PitTree) × List PitTree) × ℕ => q.1.1.2) encS encPitTree :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hacc : ComputableInPolyTime
      (fun q : (((TableNBA × ℕ) × PitTree) × List PitTree) × ℕ => q.1.2)
      encS (encList encPitTree) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have ha : ComputableInPolyTime
      (fun q : (((TableNBA × ℕ) × PitTree) × List PitTree) × ℕ => q.2) encS encUnary :=
    ComputableInPolyTime.snd _ _
  have hnxt := (ComputableInPolyTime.fst encPitTree encUnary).comp
    (computableInPolyTime_pitStepTable.comp ((hT.prod htr).prod ha))
  have hlt := ComputableInPolyTime.unary_lt.comp
    (((ComputableInPolyTime.length_list encPitTree).comp hacc).prod hpad)
  have hcont : ComputableInPolyTime
      (fun q : (((TableNBA × ℕ) × PitTree) × List PitTree) × ℕ =>
        q.1.2.contains (pitStepTable q.1.1.1.1 q.1.1.2 q.2).1) encS encBool := by
    have h := ComputableInPolyTime.anyWithInput
      (test := fun (q : (((TableNBA × ℕ) × PitTree) × List PitTree) × ℕ) (x : PitTree) =>
        (pitStepTable q.1.1.1.1 q.1.1.2 q.2).1 == x)
      hacc
      (ComputableInPolyTime.beq (hnxt.comp (ComputableInPolyTime.fst encS encPitTree))
        (ComputableInPolyTime.snd encS encPitTree))
    exact poly_congr h fun q => List.contains_eq_any_beq.symm
  have hbd := computableInPolyTime_pitTreeBoundedBool.comp
    (((ComputableInPolyTime.fst _ _).comp hT).prod hnxt)
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' hlt (ComputableInPolyTime.bool_not.comp hcont)) hbd
  have hraw := hcond.ite'
    ((ComputableInPolyTime.listAppend encPitTree).comp
      (hacc.prod ((ComputableInPolyTime.cons encPitTree).comp
        (hnxt.prod (ComputableInPolyTime.const [])))))
    hacc
  exact poly_congr hraw fun q => by
    simp only [pitBFSAdd, Function.comp_apply]

private theorem pitBFSAdd_fold_bound (T : TableNBA) (pad : ℕ) (tr : PitTree) (as : List ℕ)
    (acc : List PitTree) :
    let res := as.foldl (pitBFSAdd T pad tr) acc
    res.length ≤ max acc.length pad ∧
    ∀ x ∈ res, x ∈ acc ∨ pitTreeBoundedBool T.1 x = true := by
  induction as generalizing acc with
  | nil => exact ⟨le_max_left _ _, fun _ hx => Or.inl hx⟩
  | cons a as ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (pitBFSAdd T pad tr acc a)
    have hlen1 : (pitBFSAdd T pad tr acc a).length ≤ max acc.length pad := by
      dsimp only [pitBFSAdd]; split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; simp; omega
      · exact le_max_left _ _
    refine ⟨le_trans h1 (max_le hlen1 (le_max_right _ _)), fun x hx => ?_⟩
    rcases h2 x hx with hx1 | hbd
    · dsimp only [pitBFSAdd] at hx1
      split_ifs at hx1 with hc
      · simp only [Bool.and_eq_true] at hc
        rcases List.mem_append.mp hx1 with hmem | hmem
        · exact Or.inl hmem
        · rw [List.mem_singleton.mp hmem]; exact Or.inr hc.2
      · exact Or.inl hx1
    · exact Or.inr hbd

private theorem computableInPolyTime_pitBFSStep :
    ComputableInPolyTime (fun p : (TableNBA × ℕ) × List PitTree => pitBFSStep p.1.1 p.1.2 p.2)
      (encPair (encPair encTableNBA encUnary) (encList encPitTree)) (encList encPitTree) := by
  let encIn := encPair (encPair encTableNBA encUnary) (encList encPitTree)
  have houter_step : ComputableInPolyTime
      (fun p : ((TableNBA × ℕ) × List PitTree) × PitTree =>
        (List.range p.1.1.1.2.2.2.length).foldl (pitBFSAdd p.1.1.1 p.1.1.2 p.2) p.1.2)
      (encPair encIn encPitTree) (encList encPitTree) := by
    let encO := encPair encIn encPitTree
    have hT : ComputableInPolyTime (fun p : ((TableNBA × ℕ) × List PitTree) × PitTree => p.1.1.1)
        encO encTableNBA :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hpad : ComputableInPolyTime (fun p : ((TableNBA × ℕ) × List PitTree) × PitTree => p.1.1.2)
        encO encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hacc : ComputableInPolyTime (fun p : ((TableNBA × ℕ) × List PitTree) × PitTree => p.1.2)
        encO (encList encPitTree) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have htr : ComputableInPolyTime (fun p : ((TableNBA × ℕ) × List PitTree) × PitTree => p.2)
        encO encPitTree := ComputableInPolyTime.snd _ _
    have hnumLbl : ComputableInPolyTime
        (fun p : ((TableNBA × ℕ) × List PitTree) × PitTree => p.1.1.1.2.2.2.length)
        encO encUnary :=
      (ComputableInPolyTime.length_list (encList encBits)).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hT)))
    have hpar_o : ComputableInPolyTime
        (fun p : ((TableNBA × ℕ) × List PitTree) × PitTree => ((p.1.1.1, p.1.1.2), p.2))
        encO (encPair (encPair encTableNBA encUnary) encPitTree) :=
      (hT.prod hpad).prod htr
    have hlist_o : ComputableInPolyTime
        (fun p : ((TableNBA × ℕ) × List PitTree) × PitTree => List.range p.1.1.1.2.2.2.length)
        encO (encList encUnary) :=
      ComputableInPolyTime.range.comp hnumLbl
    have hfold_o := ComputableInPolyTime.foldlWith (encIn := encO)
      (encP := encPair (encPair encTableNBA encUnary) encPitTree)
      (encA := encUnary) (encB := encList encPitTree) (encL := encList encUnary)
      (par := fun p : ((TableNBA × ℕ) × List PitTree) × PitTree => ((p.1.1.1, p.1.1.2), p.2))
      (list := fun p : ((TableNBA × ℕ) × List PitTree) × PitTree =>
        List.range p.1.1.1.2.2.2.length)
      (init := fun p : ((TableNBA × ℕ) × List PitTree) × PitTree => p.1.2)
      (step := fun pa acc2 a => pitBFSAdd pa.1.1 pa.1.2 pa.2 acc2 a)
      hpar_o hlist_o hacc computableInPolyTime_pitBFSAdd
      (B := fun p => 25 * ((encO p).length + 1) ^ 3)
      (PolyBounded.of_forall_le 25 3 fun _ => by dsimp only [encO]; exact le_rfl)
      (fun p i _ => ?_)
    · exact hfold_o
    obtain ⟨hlen, hmem⟩ := pitBFSAdd_fold_bound p.1.1.1 p.1.1.2 p.2 ((List.range _).take i) p.1.2
    have hq_le : p.1.1.1.1 ≤ (encO p).length := by
      dsimp only [encO, encIn]; rw [encTableNBA_eq]
      rw [length_encPair, length_encPair, length_encPair, length_encPair]
      simp only [encUnary_apply, List.length_replicate]; omega
    have hpad_le : p.1.1.2 ≤ (encO p).length := by
      dsimp only [encO, encIn]
      rw [length_encPair, length_encPair, length_encPair]
      simp only [encUnary_apply, List.length_replicate]; omega
    have hacc_enc_le : (encList encPitTree p.1.2).length ≤ (encO p).length := by
      dsimp only [encO, encIn]; rw [length_encPair, length_encPair]; omega
    have hacc_len_le : p.1.2.length ≤ (encO p).length :=
      le_trans ((inferInstance : SizedListEncoding encPitTree (encList encPitTree)).length_le p.1.2)
        hacc_enc_le
    have helem : ∀ x ∈ ((List.range p.1.1.1.2.2.2.length).take i).foldl
        (pitBFSAdd p.1.1.1 p.1.1.2 p.2) p.1.2,
        (encPitTree x).length ≤ 11 * ((encO p).length + 1) ^ 2 := by
      intro x hx
      rcases hmem x hx with hx0 | hbd
      · have h1 := (inferInstance : SizedListEncoding encPitTree
          (encList encPitTree)).length_elem_le p.1.2 x hx0
        have hsq : (encO p).length ≤ ((encO p).length + 1) ^ 2 := by
          calc (encO p).length ≤ (encO p).length + 1 := Nat.le_succ _
            _ ≤ ((encO p).length + 1) * ((encO p).length + 1) := Nat.le_mul_self _
            _ = ((encO p).length + 1) ^ 2 := (sq _).symm
        omega
      · have h1 := length_encPitTree_of_bounded hbd
        have h2 : (p.1.1.1.1 + 1) ^ 2 ≤ ((encO p).length + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        omega
    have hlist := length_encList_le encPitTree _ helem
    have hlen_le : (((List.range p.1.1.1.2.2.2.length).take i).foldl
        (pitBFSAdd p.1.1.1 p.1.1.2 p.2) p.1.2).length ≤ (encO p).length + 1 := by omega
    have h2 : 2 * (11 * ((encO p).length + 1) ^ 2) + 1 ≤ 25 * ((encO p).length + 1) ^ 2 := by
      have : 1 ≤ ((encO p).length + 1) ^ 2 := Nat.pow_pos (by omega)
      omega
    calc (encList encPitTree _).length
        ≤ (((List.range p.1.1.1.2.2.2.length).take i).foldl
            (pitBFSAdd p.1.1.1 p.1.1.2 p.2) p.1.2).length *
            (2 * (11 * ((encO p).length + 1) ^ 2) + 1) := hlist
      _ ≤ ((encO p).length + 1) * (25 * ((encO p).length + 1) ^ 2) := Nat.mul_le_mul hlen_le h2
      _ = 25 * ((encO p).length + 1) ^ 3 := by rw [Nat.mul_left_comm, ← pow_succ']
  have hfold := ComputableInPolyTime.foldlWith (encP := encPair encTableNBA encUnary)
    (encA := encPitTree) (encB := encList encPitTree) (encL := encList encPitTree)
    (par := Prod.fst) (list := Prod.snd) (init := Prod.snd)
    (step := fun pa acc tr => (List.range pa.1.2.2.2.length).foldl (pitBFSAdd pa.1 pa.2 tr) acc)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    (ComputableInPolyTime.snd _ _) houter_step
    (B := fun p => 25 * ((encIn p).length + 1) ^ 3)
    (PolyBounded.of_forall_le 25 3 fun _ => by dsimp only [encIn]; exact le_rfl)
    (fun p i _ => ?_)
  · exact poly_congr hfold fun ⟨⟨T, pad⟩, trees⟩ => by
      rw [pitBFSStep_eq]; congr 1
  have houter_inv : ∀ (l acc : List PitTree),
      let res := l.foldl (fun acc tr =>
        (List.range p.1.1.2.2.2.length).foldl (pitBFSAdd p.1.1 p.1.2 tr) acc) acc
      res.length ≤ max acc.length p.1.2 ∧
      ∀ x ∈ res, x ∈ acc ∨ pitTreeBoundedBool p.1.1.1 x = true := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_max_left _ _, fun _ hx => Or.inl hx⟩
    | cons tr l ih =>
      intro acc
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := pitBFSAdd_fold_bound p.1.1 p.1.2 tr (List.range p.1.1.2.2.2.length) acc
      obtain ⟨h3, h4⟩ := ih _
      refine ⟨le_trans h3 (max_le h1 (le_max_right _ _)), fun x hx => ?_⟩
      rcases h4 x hx with hx1 | hbd
      · exact h2 x hx1
      · exact Or.inr hbd
  obtain ⟨hlen, hmem⟩ := houter_inv (p.2.take i) p.2
  have hq_le : p.1.1.1 ≤ (encIn p).length := by
    dsimp only [encIn]; rw [encTableNBA_eq]
    rw [length_encPair, length_encPair, length_encPair]
    simp only [encUnary_apply, List.length_replicate]; omega
  have hpad_le : p.1.2 ≤ (encIn p).length := by
    dsimp only [encIn]; rw [length_encPair, length_encPair]
    simp only [encUnary_apply, List.length_replicate]; omega
  have htr_enc_le : (encList encPitTree p.2).length ≤ (encIn p).length := by
    dsimp only [encIn]; rw [length_encPair]; omega
  have htr_len_le : p.2.length ≤ (encIn p).length :=
    le_trans ((inferInstance : SizedListEncoding encPitTree (encList encPitTree)).length_le p.2)
      htr_enc_le
  have helem : ∀ x ∈ (p.2.take i).foldl (fun acc tr =>
      (List.range p.1.1.2.2.2.length).foldl (pitBFSAdd p.1.1 p.1.2 tr) acc) p.2,
      (encPitTree x).length ≤ 11 * ((encIn p).length + 1) ^ 2 := by
    intro x hx
    rcases hmem x hx with hx0 | hbd
    · have h1 := (inferInstance : SizedListEncoding encPitTree
        (encList encPitTree)).length_elem_le p.2 x hx0
      have hsq : (encIn p).length ≤ ((encIn p).length + 1) ^ 2 := by
        calc (encIn p).length ≤ (encIn p).length + 1 := Nat.le_succ _
          _ ≤ ((encIn p).length + 1) * ((encIn p).length + 1) := Nat.le_mul_self _
          _ = ((encIn p).length + 1) ^ 2 := (sq _).symm
      omega
    · have h1 := length_encPitTree_of_bounded hbd
      have h2 : (p.1.1.1 + 1) ^ 2 ≤ ((encIn p).length + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      omega
  have hlist := length_encList_le encPitTree _ helem
  have hlen_le : ((p.2.take i).foldl (fun acc tr =>
      (List.range p.1.1.2.2.2.length).foldl (pitBFSAdd p.1.1 p.1.2 tr) acc) p.2).length ≤
      (encIn p).length + 1 := by omega
  have h2 : 2 * (11 * ((encIn p).length + 1) ^ 2) + 1 ≤ 25 * ((encIn p).length + 1) ^ 2 := by
    have : 1 ≤ ((encIn p).length + 1) ^ 2 := Nat.pow_pos (by omega)
    omega
  calc (encList encPitTree _).length
      ≤ ((p.2.take i).foldl (fun acc tr =>
          (List.range p.1.1.2.2.2.length).foldl (pitBFSAdd p.1.1 p.1.2 tr) acc) p.2).length *
          (2 * (11 * ((encIn p).length + 1) ^ 2) + 1) := hlist
    _ ≤ ((encIn p).length + 1) * (25 * ((encIn p).length + 1) ^ 2) := Nat.mul_le_mul hlen_le h2
    _ = 25 * ((encIn p).length + 1) ^ 3 := by rw [Nat.mul_left_comm, ← pow_succ']

private theorem pitBFSStep_size_inv (T : TableNBA) (pad : ℕ) (trees : List PitTree) :
    (pitBFSStep T pad trees).length ≤ max trees.length pad ∧
    ∀ x ∈ pitBFSStep T pad trees, x ∈ trees ∨ pitTreeBoundedBool T.1 x = true := by
  have houter : ∀ (l acc : List PitTree),
      let res := l.foldl (fun acc tr =>
        (List.range T.2.2.2.length).foldl (pitBFSAdd T pad tr) acc) acc
      res.length ≤ max acc.length pad ∧
      ∀ x ∈ res, x ∈ acc ∨ pitTreeBoundedBool T.1 x = true := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_max_left _ _, fun _ hx => Or.inl hx⟩
    | cons tr l ih =>
      intro acc
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := pitBFSAdd_fold_bound T pad tr (List.range T.2.2.2.length) acc
      obtain ⟨h3, h4⟩ := ih _
      refine ⟨le_trans h3 (max_le h1 (le_max_right _ _)), fun x hx => ?_⟩
      rcases h4 x hx with hx1 | hbd
      · exact h2 x hx1
      · exact Or.inr hbd
  exact houter trees trees

private theorem computableInPolyTime_pitDiscover :
    ComputableInPolyTime (fun p : TableNBA × ℕ => pitDiscover p.1 p.2)
      (encPair encTableNBA encUnary) (encList encPitTree) := by
  let encIn := encPair encTableNBA encUnary
  have hinit : ComputableInPolyTime (fun p : TableNBA × ℕ => [pitInitTable p.1])
      encIn (encList encPitTree) :=
    (ComputableInPolyTime.cons encPitTree).comp
      ((computableInPolyTime_pitInitTable.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.const []))
  refine ComputableInPolyTime.iterateWith (par := id) (count := Prod.snd)
    (init := fun p => [pitInitTable p.1]) (step := fun pa trees => pitBFSStep pa.1 pa.2 trees)
    ComputableInPolyTime.id' (ComputableInPolyTime.snd _ _) hinit
    computableInPolyTime_pitBFSStep
    (bound := fun p => 35 * ((encIn p).length + 1) ^ 3)
    (PolyBounded.of_forall_le 35 3 fun _ => by dsimp only [encIn]; exact le_rfl)
    (fun p i _ => ?_)
  have hiter : ∀ k,
      ((pitBFSStep p.1 p.2)^[k] [pitInitTable p.1]).length ≤ max 1 p.2 ∧
      ∀ x ∈ (pitBFSStep p.1 p.2)^[k] [pitInitTable p.1],
        x = pitInitTable p.1 ∨ pitTreeBoundedBool p.1.1 x = true := by
    intro k
    induction k with
    | zero => exact ⟨by simp, fun x hx => Or.inl (List.mem_singleton.mp hx)⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨h3, h4⟩ := pitBFSStep_size_inv p.1 p.2 ((pitBFSStep p.1 p.2)^[k] [pitInitTable p.1])
      refine ⟨le_trans h3 (max_le h1 (le_max_right _ _)), fun x hx => ?_⟩
      rcases h4 x hx with hx0 | hbd
      · exact h2 x hx0
      · exact Or.inr hbd
  obtain ⟨hlen, hmem⟩ := hiter i
  have hq_le : p.1.1 ≤ (encIn p).length := by
    dsimp only [encIn]; rw [encTableNBA_eq]
    rw [length_encPair, length_encPair]
    simp only [encUnary_apply, List.length_replicate]; omega
  have hpad_le : p.2 ≤ (encIn p).length := by
    dsimp only [encIn]; rw [length_encPair]
    simp only [encUnary_apply, List.length_replicate]; omega
  have hinit_le : (encPitTree (pitInitTable p.1)).length ≤ 15 * ((encIn p).length + 1) ^ 2 := by
    have hbits_le : p.1.2.1.length ≤ (encIn p).length := by
      dsimp only [encIn]; rw [encTableNBA_eq]
      rw [length_encPair, length_encPair, length_encPair]
      simp only [encBits_apply]; omega
    have hsq : (encIn p).length ≤ ((encIn p).length + 1) ^ 2 := by
      calc (encIn p).length ≤ (encIn p).length + 1 := Nat.le_succ _
        _ ≤ ((encIn p).length + 1) * ((encIn p).length + 1) := Nat.le_mul_self _
        _ = ((encIn p).length + 1) ^ 2 := (sq _).symm
    have hsq1 : 1 ≤ ((encIn p).length + 1) ^ 2 := Nat.pow_pos (by omega)
    rw [pitInitTable_def_eq]
    split_ifs
    · have hnd : (encPitNode (p.1.2.1, none)).length ≤ 2 * (encIn p).length + 2 := by
        rw [encPitNode_eq, length_encPair]
        simp only [encBits_apply, encOption, Function.Embedding.coeFn_mk, Option.elim_none,
          List.length_nil]
        omega
      have hl := length_encList_le encPitNode [(p.1.2.1, none)] (b := 2 * (encIn p).length + 2)
        fun nd h => by rw [List.mem_singleton.mp h]; exact hnd
      change (encList encPitNode [(p.1.2.1, none)]).length ≤ 15 * ((encIn p).length + 1) ^ 2
      simp only [List.length_singleton, one_mul] at hl
      omega
    · rw [encPitTree_eq]; simp
  have helem : ∀ x ∈ (pitBFSStep p.1 p.2)^[i] [pitInitTable p.1],
      (encPitTree x).length ≤ 15 * ((encIn p).length + 1) ^ 2 := by
    intro x hx
    rcases hmem x hx with rfl | hbd
    · exact hinit_le
    · have h1 := length_encPitTree_of_bounded hbd
      have h2 : (p.1.1 + 1) ^ 2 ≤ ((encIn p).length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
  have hlist := length_encList_le encPitTree _ helem
  have hlen_le : ((pitBFSStep p.1 p.2)^[i] [pitInitTable p.1]).length ≤ (encIn p).length + 1 := by
    omega
  have h2 : 2 * (15 * ((encIn p).length + 1) ^ 2) + 1 ≤ 35 * ((encIn p).length + 1) ^ 2 := by
    have : 1 ≤ ((encIn p).length + 1) ^ 2 := Nat.pow_pos (by omega)
    omega
  calc (encList encPitTree _).length
      ≤ ((pitBFSStep p.1 p.2)^[i] [pitInitTable p.1]).length *
          (2 * (15 * ((encIn p).length + 1) ^ 2) + 1) := hlist
    _ ≤ ((encIn p).length + 1) * (35 * ((encIn p).length + 1) ^ 2) := Nat.mul_le_mul hlen_le h2
    _ = 35 * ((encIn p).length + 1) ^ 3 := by rw [Nat.mul_left_comm, ← pow_succ']

private theorem idxOf_decEq_eq_idxOf (l : List PitTree) (x : PitTree) :
    @List.idxOf PitTree instBEqOfDecidableEq x l = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.idxOf_cons, beq_iff_eq]
    split_ifs <;> simp [ih]

/-- `buildPitermanDPATable` is computable in polynomial time (with `pad` in unary). -/
theorem computableInPolyTime_buildPitermanDPATable :
    ComputableInPolyTime (fun p : TableNBA × ℕ => buildPitermanDPATable p.1 p.2)
      (encPair encTableNBA encUnary) encTableDPA := by
  let encIn := encPair encTableNBA encUnary
  have hT : ComputableInPolyTime (fun p : TableNBA × ℕ => p.1) encIn encTableNBA :=
    ComputableInPolyTime.fst _ _
  have hq : ComputableInPolyTime (fun p : TableNBA × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hT
  have htrees := computableInPolyTime_pitDiscover
  have hnumLbl : ComputableInPolyTime (fun p : TableNBA × ℕ => p.1.2.2.2.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encList encBits)).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hT)))
  have hstepState : ComputableInPolyTime
      (fun p : TableNBA × ℕ =>
        (pitDiscover p.1 p.2).map fun tr =>
          (List.range p.1.2.2.2.length).map fun a =>
            (pitDiscover p.1 p.2).idxOf (pitStepTable p.1 tr a).1)
      encIn (encList (encList encUnary)) := by
    refine ComputableInPolyTime.mapWithInput htrees ?_
    let enc1 := encPair encIn encPitTree
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hnumLbl.comp (ComputableInPolyTime.fst encIn encPitTree)))
      ?_
    have hbase := (ComputableInPolyTime.fst encIn encPitTree).comp
      (ComputableInPolyTime.fst enc1 encUnary)
    have hT2 := hT.comp hbase
    have htr2 := (ComputableInPolyTime.snd encIn encPitTree).comp
      (ComputableInPolyTime.fst enc1 encUnary)
    have ha2 := ComputableInPolyTime.snd enc1 encUnary
    have hraw := ComputableInPolyTime.idxOfWithInput (htrees.comp hbase)
      ((ComputableInPolyTime.fst encPitTree encUnary).comp
        (computableInPolyTime_pitStepTable.comp ((hT2.prod htr2).prod ha2)))
    exact poly_congr hraw fun ⟨⟨⟨T, pad⟩, tr⟩, a⟩ =>
      idxOf_decEq_eq_idxOf (pitDiscover T pad) (pitStepTable T tr a).1
  have hstepPrio : ComputableInPolyTime
      (fun p : TableNBA × ℕ =>
        (pitDiscover p.1 p.2).map fun tr =>
          (List.range p.1.2.2.2.length).map fun a => (pitStepTable p.1 tr a).2)
      encIn (encList (encList encUnary)) := by
    refine ComputableInPolyTime.mapWithInput htrees ?_
    let enc1 := encPair encIn encPitTree
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hnumLbl.comp (ComputableInPolyTime.fst encIn encPitTree)))
      ?_
    have hbase := (ComputableInPolyTime.fst encIn encPitTree).comp
      (ComputableInPolyTime.fst enc1 encUnary)
    have hT2 := hT.comp hbase
    have htr2 := (ComputableInPolyTime.snd encIn encPitTree).comp
      (ComputableInPolyTime.fst enc1 encUnary)
    have ha2 := ComputableInPolyTime.snd enc1 encUnary
    exact poly_congr
      ((ComputableInPolyTime.snd encPitTree encUnary).comp
        (computableInPolyTime_pitStepTable.comp ((hT2.prod htr2).prod ha2)))
      fun _ => rfl
  have hbd : ComputableInPolyTime (fun p : TableNBA × ℕ => 2 * p.1.1 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hq))
      (ComputableInPolyTime.const 1)
  have hraw := ((ComputableInPolyTime.length_list encPitTree).comp htrees).prod
    (hstepState.prod (hstepPrio.prod hbd))
  exact poly_congr hraw fun ⟨T, pad⟩ => by
    rw [buildPitermanDPATable_eq]; dsimp only [Function.comp_apply]

end Papers.arxiv_2207_09707
