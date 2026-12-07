module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Zheng Han, Umang Mathur, "Fixed
   Parameter Tractable Linearizability Monitoring", arXiv:2509.05586,
   https://arxiv.org/abs/2509.05586, DOI: https://doi.org/10.1145/3808315. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05586.Stack

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Full Stack Linearizability Reductions (Section 5.2 Propositions 5.5 & 5.6)

Formalization of the linear-time reductions from arbitrary `Stack` histories to non-empty,
fail-free, well-matched `reducedStackSpec` histories (`arXiv:2509.05586`, `stack.tex:263-310`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Empty History Base Case**: `isOrderLinearizable_stackSpec_empty` and
   `isPointLinearizable_stackSpec_empty` (`stack.tex:266`).
2. **Failed-Operation Elimination (`H_⊥`, Proposition 5.5)**: `fBotAbs`, `fBotOp`, `dummyBotOp`,
   `buildHBot`, `buildHBot_no_fail`, `buildHBot_properties`, and `prop_5_5_fail_elimination`.
3. **Well-Matched Mirror Reduction (`H_match`, Proposition 5.6)**: `dualStackAlpha`, `revStackOp`,
   `buildHMatch`, boundary witness `not_linearizable_literalRev_push` (`stack.tex:298`),
   `buildHMatch_properties`, and `prop_5_6_well_matched_reduction`.
-/

public section

namespace Papers.arxiv_2509_05586

open PaperLib
open PaperLib.IntervalOrder
open PaperLib.FormalLanguage

section FullStackReductions

variable {Id P V : Type*}

/-- Figure 1 stack alphabet membership predicate (`prelim.tex:167-174`). -/
def IsStackAlpha (op : StackAlpha V) : Prop :=
  match op.method, op.arg, op.ret with
  | .push, some _, .ok => True
  | .pop, none, .val _ => True
  | .peek, none, .val _ => True
  | .pop, none, .fail => True
  | .peek, none, .fail => True
  | _, _, _ => False

/-- Characterization of `IsStackAlpha`. -/
theorem isStackAlpha_iff {op : StackAlpha V} :
    IsStackAlpha op ↔
      match op.method, op.arg, op.ret with
      | .push, some _, .ok => True
      | .pop, none, .val _ => True
      | .peek, none, .val _ => True
      | .pop, none, .fail => True
      | .peek, none, .fail => True
      | _, _, _ => False :=
  Iff.rfl

/-- A history `H` is a Figure 1 stack history if every operation's abstract symbol belongs to
`Σ_stack` (`prelim.tex:167-174`). -/
@[expose]
def IsStackHistory (H : History Id P StackMethod (Option V) (StackRet V)) : Prop :=
  ∀ o ∈ H, IsStackAlpha o.abs

/-- Characterization of `IsStackHistory`. -/
theorem isStackHistory_iff {H : History Id P StackMethod (Option V) (StackRet V)} :
    IsStackHistory H ↔ ∀ o ∈ H, IsStackAlpha o.abs :=
  Iff.rfl

/-- Every empty stack history is unconditionally order- and point-linearizable against
`(stackSpec V).seqSpec` (`stack.tex:266`). -/
theorem isOrderLinearizable_stackSpec_empty :
    IsOrderLinearizable (stackSpec V).seqSpec
      (∅ : History Id P StackMethod (Option V) (StackRet V)) :=
  ⟨{ ops := []
     nodup := by simp
     mem_iff := by simp
     pairwise_not_hb := by simp }, [], .refl⟩

theorem isPointLinearizable_stackSpec_empty :
    IsPointLinearizable (stackSpec V).seqSpec
      (∅ : History Id P StackMethod (Option V) (StackRet V)) :=
  (isPointLinearizable_iff_isOrderLinearizable (History.noEndpointTie_iff.mpr (by simp))).mpr
    isOrderLinearizable_stackSpec_empty

/-- Minimum invocation timestamp `t_min` of `H` (`0` when `H = ∅`) (`stack.tex:282`). -/
noncomputable def historyMinInv {M Arg Ret : Type*} (H : History Id P M Arg Ret) : ℚ :=
  if hne : H.Nonempty then (H.image Operation.inv).min' (hne.image Operation.inv) else 0

theorem historyMinInv_le {M Arg Ret : Type*} {H : History Id P M Arg Ret}
    {o : Operation Id P M Arg Ret} (ho : o ∈ H) :
    historyMinInv H ≤ o.inv := by
  have hne : H.Nonempty := ⟨o, ho⟩
  simp only [historyMinInv, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem Operation.inv ho)

/-- Homomorphism `ℱ_⊥` on abstract stack operations (`stack.tex:273-279`), representing the fresh
bottom value `⊥` as `none : Option V` and original values `v : V` as `some v`. -/
@[expose]
def fBotAbs (op : StackAlpha V) : StackAlpha (Option V) :=
  match op.ret with
  | .fail => ⟨.peek, op.arg.map some, .val none⟩
  | .ok => ⟨op.method, op.arg.map some, .ok⟩
  | .val v => ⟨op.method, op.arg.map some, .val (some v)⟩

/-- Concrete operation homomorphism `ℱ_⊥(o)` (`stack.tex:273-279`), tagging operation IDs with
`some (o.id, o.method)` so `fBotOp` is globally injective while `none` is reserved for the fresh
initial `push(⊥)_ok` operation. -/
@[expose]
def fBotOp (o : Operation Id P StackMethod (Option V) (StackRet V)) :
    Operation (Option (Id × StackMethod)) P StackMethod (Option (Option V))
      (StackRet (Option V)) :=
  { id := some (o.id, o.method)
    proc := o.proc
    method := (fBotAbs o.abs).method
    arg := (fBotAbs o.abs).arg
    ret := (fBotAbs o.abs).ret
    inv := o.inv
    res := o.res
    inv_lt_res := o.inv_lt_res }

@[simp]
theorem fBotOp_abs (o : Operation Id P StackMethod (Option V) (StackRet V)) :
    (fBotOp o).abs = fBotAbs o.abs :=
  rfl

theorem happensBefore_fBotOp_iff {o₁ o₂ : Operation Id P StackMethod (Option V) (StackRet V)} :
    happensBefore (fBotOp o₁) (fBotOp o₂) ↔ happensBefore o₁ o₂ := by
  rw [happensBefore_iff, happensBefore_iff]
  rfl

theorem fBotOp_injective :
    Function.Injective (fBotOp : Operation Id P StackMethod (Option V) (StackRet V) → _) := by
  intro o₁ o₂ heq
  have hid := congrArg (fun x ↦ x.id) heq
  have hproc := congrArg (fun x ↦ x.proc) heq
  have harg := congrArg (fun x ↦ x.arg) heq
  have hret := congrArg (fun x ↦ x.ret) heq
  have hinv := congrArg (fun x ↦ x.inv) heq
  have hres := congrArg (fun x ↦ x.res) heq
  simp only [fBotOp, Option.some.injEq, Prod.mk.injEq] at hid hproc hinv hres
  have harg_eq : o₁.arg = o₂.arg := by
    dsimp only [fBotOp, fBotAbs] at harg
    simp only [Operation.abs_arg, Operation.abs_ret] at harg
    cases hr₁ : o₁.ret <;> cases hr₂ : o₂.ret <;> rw [hr₁, hr₂] at harg <;>
      exact Option.map_injective (fun _ _ h ↦ Option.some.inj h) harg
  have hret_eq : o₁.ret = o₂.ret := by
    dsimp only [fBotOp, fBotAbs] at hret
    simp only [Operation.abs_ret] at hret
    cases hr₁ : o₁.ret <;> cases hr₂ : o₂.ret <;> rw [hr₁, hr₂] at hret <;> simp_all
  exact Operation.ext hid.1 hproc hid.2 harg_eq hret_eq hinv hres

/-- Initial dummy `push(⊥)_ok` operation over `[t_min - 2, t_min - 1]` (`stack.tex:282`). -/
@[expose]
noncomputable def dummyBotOp (p₀ : P)
    (H : History Id P StackMethod (Option V) (StackRet V)) :
    Operation (Option (Id × StackMethod)) P StackMethod (Option (Option V))
      (StackRet (Option V)) :=
  { id := none
    proc := p₀
    method := .push
    arg := some none
    ret := .ok
    inv := historyMinInv H - 2
    res := historyMinInv H - 1
    inv_lt_res := by linarith }

/-- Transformed fail-free history `H_⊥ = ℱ_⊥(H) ∪ {dummyBotOp p₀ H}` (`stack.tex:282`). -/
noncomputable def buildHBot [DecidableEq Id] [DecidableEq P] [DecidableEq V] (p₀ : P)
    (H : History Id P StackMethod (Option V) (StackRet V)) :
    History (Option (Id × StackMethod)) P StackMethod (Option (Option V))
      (StackRet (Option V)) :=
  insert (dummyBotOp p₀ H) (H.image fBotOp)

/-- `buildHBot p₀ H` contains no failed operations (`stack.tex:283`). -/
theorem buildHBot_no_fail [DecidableEq Id] [DecidableEq P] [DecidableEq V] (p₀ : P)
    (H : History Id P StackMethod (Option V) (StackRet V)) :
    ∀ o ∈ buildHBot p₀ H, o.ret ≠ .fail := by
  intro o ho
  rcases Finset.mem_insert.mp ho with rfl | hmem
  · simp [dummyBotOp]
  · obtain ⟨o₀, _, rfl⟩ := Finset.mem_image.mp hmem
    dsimp only [fBotOp, fBotAbs]
    simp only [Operation.abs_ret]
    cases o₀.ret <;> simp

/-- `buildHBot p₀ H` preserves `IsStackHistory`, `WellFormed`, `NoEndpointTie`, cardinality
`H.card + 1`, and process count (when `p₀ ∈ H.procs`). -/
theorem buildHBot_properties [DecidableEq Id] [DecidableEq P] [DecidableEq V] (p₀ : P)
    (H : History Id P StackMethod (Option V) (StackRet V)) :
    (IsStackHistory H → IsStackHistory (buildHBot p₀ H)) ∧
    (H.WellFormed → (buildHBot p₀ H).WellFormed) ∧
    (H.NoEndpointTie → (buildHBot p₀ H).NoEndpointTie) ∧
    (buildHBot p₀ H).card = H.card + 1 ∧
    (p₀ ∈ H.procs → (buildHBot p₀ H).procs = H.procs) := by
  have hnotMem : dummyBotOp p₀ H ∉ H.image fBotOp := by
    intro hmem
    obtain ⟨o, _, heq⟩ := Finset.mem_image.mp hmem
    have := congrArg (fun x ↦ x.id) heq
    simp [fBotOp, dummyBotOp] at this
  have hhb_bot : ∀ o ∈ H, happensBefore (dummyBotOp p₀ H) (fBotOp o) := by
    intro o ho
    rw [happensBefore_iff]
    dsimp only [dummyBotOp, fBotOp]
    have := historyMinInv_le ho
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hst o ho
    rcases Finset.mem_insert.mp ho with rfl | hmem
    · simp [dummyBotOp, IsStackAlpha]
    · obtain ⟨o₀, ho₀H, rfl⟩ := Finset.mem_image.mp hmem
      have h₀ := hst o₀ ho₀H
      dsimp only [IsStackAlpha] at h₀ ⊢
      simp only [Operation.abs_method, Operation.abs_arg, Operation.abs_ret] at h₀ ⊢
      cases hm : o₀.method <;> cases ha : o₀.arg <;> cases hr : o₀.ret <;>
        rw [hm, ha, hr] at h₀ <;> try exact False.elim h₀
      all_goals simp [fBotOp, fBotAbs, hm, ha, hr]
  · intro hwf
    refine ⟨fun a ha b hb hid ↦ ?_, fun a ha b hb hne hproc ↦ ?_⟩
    · rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hb'; simp [dummyBotOp, fBotOp] at hid
      · obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp ha'; simp [dummyBotOp, fBotOp] at hid
      · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp ha'
        obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp hb'
        simp only [fBotOp, Option.some.injEq, Prod.mk.injEq] at hid
        exact congrArg fBotOp (hwf.id_inj o₁ ho₁ o₂ ho₂ hid.1)
    · rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact False.elim (hne rfl)
      · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hb'
        exact Or.inl (hhb_bot o ho)
      · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp ha'
        exact Or.inr (hhb_bot o ho)
      · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp ha'
        obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp hb'
        have hne₀ : o₁ ≠ o₂ := fun h ↦ hne (congrArg fBotOp h)
        rcases hwf.proc_disjoint o₁ ho₁ o₂ ho₂ hne₀ hproc with h12 | h21
        · exact Or.inl (happensBefore_fBotOp_iff.mpr h12)
        · exact Or.inr (happensBefore_fBotOp_iff.mpr h21)
  · intro hnotie a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · dsimp only [dummyBotOp]; linarith
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hb'
      have := historyMinInv_le ho; dsimp only [dummyBotOp, fBotOp]; linarith
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp ha'
      have := historyMinInv_le ho; have := o.inv_lt_res
      dsimp only [dummyBotOp, fBotOp]; linarith
    · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp hb'
      exact hnotie o₁ ho₁ o₂ ho₂
  · rw [buildHBot, Finset.card_insert_of_notMem hnotMem,
      Finset.card_image_of_injective H fBotOp_injective]
  · intro hp₀
    ext p
    rw [History.mem_procs_iff] at hp₀
    rw [History.mem_procs_iff, History.mem_procs_iff]
    simp only [buildHBot, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨o', rfl | ⟨o, hoH, rfl⟩, rfl⟩
      · exact hp₀
      · exact ⟨o, hoH, rfl⟩
    · rintro ⟨o, hoH, rfl⟩
      exact ⟨fBotOp o, Or.inr ⟨o, hoH, rfl⟩, rfl⟩

/-- **Proposition 5.5 (Eliminating Failed Stack Operations via `H_⊥`)** (`stack.tex:286-288`): for
any Figure 1 stack history `H` and process `p₀ : P`, `H` is linearizable against `(stackSpec V)` iff
`buildHBot p₀ H` is linearizable against `(stackSpec (Option V))`. -/
theorem prop_5_5_fail_elimination [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    (p₀ : P) {H : History Id P StackMethod (Option V) (StackRet V)}
    (hStack : IsStackHistory H) :
    (IsOrderLinearizable (stackSpec V).seqSpec H ↔
      IsOrderLinearizable (stackSpec (Option V)).seqSpec (buildHBot p₀ H)) ∧
    (H.NoEndpointTie →
      (IsPointLinearizable (stackSpec V).seqSpec H ↔
        IsPointLinearizable (stackSpec (Option V)).seqSpec (buildHBot p₀ H))) := by
  have hmtr_fwd : ∀ {s₁ s₂ : List V} {w : List (StackAlpha V)},
      (stackSpec V).lts.MTr s₁ w s₂ →
      (stackSpec (Option V)).lts.MTr (none :: s₁.map some) (w.map fBotAbs)
        (none :: s₂.map some) := by
    intro s₁ s₂ w hm
    induction hm with
    | refl => exact .refl
    | @stepL u op v rest s_end htr _ ih =>
      simp only [List.map_cons]
      refine .stepL ?_ ih
      rw [stackSpec_tr_iff] at htr ⊢
      rcases op with ⟨mth, arg, ret⟩
      cases mth <;> cases arg <;> cases ret <;> try exact False.elim htr
      · rename_i x
        rw [htr]
        dsimp only [fBotAbs]
        simp [List.map_append]
      · rcases htr with ⟨rfl, rfl⟩
        exact ⟨rfl, [], rfl⟩
      · rename_i x
        rw [htr]
        dsimp only [fBotAbs]
        simp [List.map_append]
      · rcases htr with ⟨rfl, rfl⟩
        exact ⟨rfl, [], rfl⟩
      · rename_i x
        rcases htr with ⟨rfl, s'', hs''⟩
        dsimp only [fBotAbs]
        refine ⟨rfl, none :: s''.map some, ?_⟩
        rw [hs'']
        simp [List.map_append]
  have hmtr_bwd : ∀ {w : List (StackAlpha V)} {s₁ : List V} {st_end : List (Option V)},
      (∀ op ∈ w, IsStackAlpha op) →
      (stackSpec (Option V)).lts.MTr (none :: s₁.map some) (w.map fBotAbs) st_end →
      ∃ s₂ : List V, st_end = none :: s₂.map some ∧ (stackSpec V).lts.MTr s₁ w s₂ := by
    intro w
    induction w with
    | nil =>
      intro s₁ st_end _ hm
      have heq := Cslib.LTS.MTr.nil_eq (stackSpec (Option V)).lts hm
      exact ⟨s₁, heq.symm, .refl⟩
    | cons op rest ih =>
      intro s₁ st_end hst_w hm
      simp only [List.map_cons] at hm
      cases hm with
      | @stepL _ _ st_mid _ _ htr hm_rest =>
        have hop_st : IsStackAlpha op := hst_w op List.mem_cons_self
        have hrest_st : ∀ b ∈ rest, IsStackAlpha b :=
          fun b hb ↦ hst_w b (List.mem_cons_of_mem _ hb)
        have hstep : ∃ u₂ : List V, st_mid = none :: u₂.map some ∧
            (stackSpec V).lts.Tr s₁ op u₂ := by
          rcases op with ⟨mth, arg, ret⟩
          dsimp only [IsStackAlpha] at hop_st
          rw [stackSpec_tr_iff] at htr
          cases mth <;> cases arg <;> cases ret <;> try exact False.elim hop_st
          · rename_i x
            dsimp only [fBotAbs] at htr
            exact ⟨s₁ ++ [x], by rw [htr]; simp [List.map_append], stackSpec_tr_iff.mpr rfl⟩
          · dsimp only [fBotAbs] at htr
            rcases htr with ⟨rfl, s'', hs''⟩
            have hs₁_nil : s₁ = [] := by
              rcases s₁.eq_nil_or_concat with hnil | ⟨init_s, last_s, hconcat⟩
              · exact hnil
              · exfalso
                rw [List.concat_eq_append] at hconcat
                have heq : (none :: init_s.map some) ++ [some last_s] = s'' ++ [none] := by
                  simpa [hconcat, List.map_append] using hs''
                have hlast := List.singleton_injective (List.append_inj_right' heq rfl)
                simp at hlast
            subst hs₁_nil
            exact ⟨[], rfl, stackSpec_tr_iff.mpr ⟨rfl, rfl⟩⟩
          · rename_i x
            dsimp only [fBotAbs] at htr
            rcases s₁.eq_nil_or_concat with hnil | ⟨init_s, last_s, hconcat⟩
            · exfalso
              subst hnil
              have heq : [none] = st_mid ++ [some x] := htr
              have hlen := congrArg List.length heq
              simp only [List.length_singleton, List.length_append] at hlen
              have hmid_len0 : st_mid.length = 0 := by omega
              have hmid_nil := List.eq_nil_of_length_eq_zero hmid_len0
              subst hmid_nil
              simp at heq
            · rw [List.concat_eq_append] at hconcat
              have heq : (none :: init_s.map some) ++ [some last_s] = st_mid ++ [some x] := by
                simpa [hconcat, List.map_append] using htr
              have hlast : last_s = x :=
                Option.some.inj (List.singleton_injective (List.append_inj_right' heq rfl))
              have hmid : none :: init_s.map some = st_mid := List.append_inj_left' heq rfl
              subst hlast
              exact ⟨init_s, hmid.symm, stackSpec_tr_iff.mpr hconcat⟩
          · dsimp only [fBotAbs] at htr
            rcases htr with ⟨rfl, s'', hs''⟩
            have hs₁_nil : s₁ = [] := by
              rcases s₁.eq_nil_or_concat with hnil | ⟨init_s, last_s, hconcat⟩
              · exact hnil
              · exfalso
                rw [List.concat_eq_append] at hconcat
                have heq : (none :: init_s.map some) ++ [some last_s] = s'' ++ [none] := by
                  simpa [hconcat, List.map_append] using hs''
                have hlast := List.singleton_injective (List.append_inj_right' heq rfl)
                simp at hlast
            subst hs₁_nil
            exact ⟨[], rfl, stackSpec_tr_iff.mpr ⟨rfl, rfl⟩⟩
          · rename_i x
            dsimp only [fBotAbs] at htr
            rcases htr with ⟨rfl, s'', hs''⟩
            rcases s₁.eq_nil_or_concat with hnil | ⟨init_s, last_s, hconcat⟩
            · exfalso
              subst hnil
              have hlen := congrArg List.length hs''
              simp only [List.map_nil, List.length_singleton, List.length_append] at hlen
              have hs''_len0 : s''.length = 0 := by omega
              have hs''_nil := List.eq_nil_of_length_eq_zero hs''_len0
              subst hs''_nil
              simp at hs''
            · rw [List.concat_eq_append] at hconcat
              have heq : (none :: init_s.map some) ++ [some last_s] = s'' ++ [some x] := by
                simpa [hconcat, List.map_append] using hs''
              have hlast : last_s = x :=
                Option.some.inj (List.singleton_injective (List.append_inj_right' heq rfl))
              subst hlast
              exact ⟨s₁, rfl, stackSpec_tr_iff.mpr ⟨rfl, init_s, hconcat⟩⟩
        obtain ⟨u₂, rfl, htr_u₂⟩ := hstep
        obtain ⟨s₂, hst_end, hm_s₂⟩ := ih hrest_st hm_rest
        exact ⟨s₂, hst_end, .stepL htr_u₂ hm_s₂⟩
  have horder : IsOrderLinearizable (stackSpec V).seqSpec H ↔
      IsOrderLinearizable (stackSpec (Option V)).seqSpec (buildHBot p₀ H) := by
    constructor
    · rintro ⟨L, s_end, hm⟩
      let bot := dummyBotOp p₀ H
      have hbot_not : bot ∉ L.ops.map fBotOp := by
        intro hmem
        obtain ⟨o, _, heq⟩ := List.mem_map.mp hmem
        have := congrArg (fun x ↦ x.id) heq
        simp [bot, dummyBotOp, fBotOp] at this
      let L_bot : OrderLinearization (buildHBot p₀ H) :=
        { ops := bot :: L.ops.map fBotOp
          nodup := List.nodup_cons.mpr ⟨hbot_not, L.nodup.map fBotOp_injective⟩
          mem_iff := fun x ↦ by
            simp only [List.mem_cons, List.mem_map, buildHBot, Finset.mem_insert,
              Finset.mem_image, L.mem_iff]
            exact or_congr Iff.rfl ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
          pairwise_not_hb := List.pairwise_cons.mpr ⟨fun y hy hhb ↦ by
            obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
            rw [happensBefore_iff] at hhb
            have := historyMinInv_le ((L.mem_iff o).mp ho)
            have := o.inv_lt_res
            dsimp only [bot, dummyBotOp, fBotOp] at hhb
            linarith,
            List.pairwise_map.mpr (L.pairwise_not_hb.imp fun h ↦ by
              rwa [happensBefore_fBotOp_iff])⟩ }
      refine ⟨L_bot, none :: s_end.map some, ?_⟩
      change (stackSpec (Option V)).lts.MTr []
        (bot.abs :: (L.ops.map fBotOp).map Operation.abs) (none :: s_end.map some)
      have hmap : (L.ops.map fBotOp).map Operation.abs = L.trace.map fBotAbs := by
        rw [OrderLinearization.trace_eq]
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact .stepL rfl (hmtr_fwd hm)
    · rintro ⟨L_bot, st_end, hm_bot⟩
      by_cases hH_empty : H = ∅
      · subst hH_empty
        exact isOrderLinearizable_stackSpec_empty
      · let bot := dummyBotOp p₀ H
        have hbot_mem : bot ∈ L_bot.ops :=
          (L_bot.mem_iff bot).mpr (Finset.mem_insert_self _ _)
        rcases hL_ops : L_bot.ops with _ | ⟨hd, tl⟩
        · rw [hL_ops] at hbot_mem; simp at hbot_mem
        · have hhd_eq : hd = bot := by
            rcases List.mem_cons.mp (hL_ops ▸ hbot_mem) with h | htl
            · exact h.symm
            · exfalso
              have hhd_in : hd ∈ buildHBot p₀ H :=
                (L_bot.mem_iff hd).mp (by simp [hL_ops])
              rcases Finset.mem_insert.mp hhd_in with h | himg
              · exact absurd h (fun h' ↦ by
                  have hnd := L_bot.nodup; rw [hL_ops, h'] at hnd
                  exact (List.nodup_cons.mp hnd).1 htl)
              · obtain ⟨o, hoH, rfl⟩ := Finset.mem_image.mp himg
                have hpair := L_bot.pairwise_not_hb
                rw [hL_ops, List.pairwise_cons] at hpair
                refine hpair.1 bot htl ?_
                rw [happensBefore_iff]
                have := historyMinInv_le hoH
                dsimp only [bot, dummyBotOp, fBotOp]
                linarith
          subst hhd_eq
          have hnd_tl : tl.Nodup := (List.nodup_cons.mp (hL_ops ▸ L_bot.nodup)).2
          have hbot_not_tl : bot ∉ tl := (List.nodup_cons.mp (hL_ops ▸ L_bot.nodup)).1
          have htl_sub : ∀ x ∈ tl, ∃ o ∈ H, fBotOp o = x := by
            intro x hx
            have hx_in : x ∈ buildHBot p₀ H :=
              (L_bot.mem_iff x).mp (by rw [hL_ops]; exact List.mem_cons_of_mem _ hx)
            rcases Finset.mem_insert.mp hx_in with rfl | himg
            · exact False.elim (hbot_not_tl hx)
            · exact Finset.mem_image.mp himg
          let invOp (x : Operation (Option (Id × StackMethod)) P StackMethod
              (Option (Option V)) (StackRet (Option V))) :
              Option (Operation Id P StackMethod (Option V) (StackRet V)) :=
            if hx : ∃ o ∈ H, fBotOp o = x then some (Classical.choose hx) else none
          let ops_H : List (Operation Id P StackMethod (Option V) (StackRet V)) :=
            tl.filterMap invOp
          have hops_map : ops_H.map fBotOp = tl := by
            dsimp only [ops_H]
            have hfm : ∀ l : List _, (∀ x ∈ l, ∃ o ∈ H, fBotOp o = x) →
                (l.filterMap invOp).map fBotOp = l := by
              intro l hl
              induction l with
              | nil => rfl
              | cons a as ihl =>
                have ha := hl a List.mem_cons_self
                have hinv : invOp a = some (Classical.choose ha) := by simp [invOp, ha]
                simp only [List.filterMap_cons, hinv, List.map_cons,
                  (Classical.choose_spec ha).2]
                exact congrArg (a :: ·)
                  (ihl fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
            exact hfm tl htl_sub
          let L : OrderLinearization H :=
            { ops := ops_H
              nodup := List.Nodup.of_map fBotOp (hops_map.symm ▸ hnd_tl)
              mem_iff := fun o ↦ by
                rw [← List.mem_map_of_injective fBotOp_injective, hops_map]
                constructor
                · intro hmem
                  obtain ⟨o', ho'H, heq⟩ := htl_sub (fBotOp o) hmem
                  rwa [← fBotOp_injective heq]
                · intro hoH
                  have hmem_bot : fBotOp o ∈ L_bot.ops :=
                    (L_bot.mem_iff _).mpr (Finset.mem_insert_of_mem
                      (Finset.mem_image_of_mem fBotOp hoH))
                  rw [hL_ops] at hmem_bot
                  rcases List.mem_cons.mp hmem_bot with heq | htl_mem
                  · have := congrArg (fun x ↦ x.id) heq
                    simp [bot, dummyBotOp, fBotOp] at this
                  · exact htl_mem
              pairwise_not_hb := by
                have hp_tl := (List.pairwise_cons.mp (hL_ops ▸ L_bot.pairwise_not_hb)).2
                rw [← hops_map, List.pairwise_map] at hp_tl
                exact hp_tl.imp fun h ↦ by rwa [← happensBefore_fBotOp_iff] }
          have htr_bot : L_bot.trace = bot.abs :: L.trace.map fBotAbs := by
            rw [OrderLinearization.trace_eq, OrderLinearization.trace_eq]
            simp only [hL_ops, List.map_cons, ← hops_map,
              List.map_map, Function.comp_def, fBotOp_abs]
            rfl
          rw [htr_bot] at hm_bot
          cases hm_bot with
          | @stepL _ _ st₁ _ _ htr₀ hm_rest =>
            have hst₁ : st₁ = none :: ([] : List V).map some := htr₀
            rw [hst₁] at hm_rest
            have hst_trace : ∀ op ∈ L.trace, IsStackAlpha op := by
              intro op hop
              obtain ⟨o, ho_ops, rfl⟩ := List.mem_map.mp hop
              exact hStack o ((L.mem_iff o).mp ho_ops)
            obtain ⟨s₂, _, hm_H⟩ := hmtr_bwd (s₁ := []) hst_trace hm_rest
            exact ⟨L, s₂, hm_H⟩
  refine ⟨horder, fun hnotie ↦ ?_⟩
  have hnotie_bot := (buildHBot_properties p₀ H).2.2.1 hnotie
  rw [isPointLinearizable_iff_isOrderLinearizable hnotie,
    isPointLinearizable_iff_isOrderLinearizable hnotie_bot]
  exact horder

/-- Maximum response timestamp `μ_H = max {res(o) | o ∈ H}` (`0` when `H = ∅`) (`stack.tex:303`). -/
noncomputable def historyMaxRes {M Arg Ret : Type*} (H : History Id P M Arg Ret) : ℚ :=
  if hne : H.Nonempty then (H.image Operation.res).max' (hne.image Operation.res) else 0

theorem le_historyMaxRes {M Arg Ret : Type*} {H : History Id P M Arg Ret}
    {o : Operation Id P M Arg Ret} (ho : o ∈ H) :
    o.res ≤ historyMaxRes H := by
  have hne : H.Nonempty := ⟨o, ho⟩
  simp only [historyMaxRes, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem Operation.res ho)

/-- Dual stack abstract operation swapping `push(v)_ok ↔ pop()_v` and fixing `peek()_v`
(`stack.tex:298-300`). -/
@[expose]
def dualStackAlpha (op : StackAlpha V) : StackAlpha V :=
  match op.method, op.arg, op.ret with
  | .push, some v, .ok => mkPop v
  | .pop, none, .val v => mkPush v
  | .peek, none, .val v => mkPeek v
  | _, _, _ => op

theorem dualStackAlpha_involutive (op : StackAlpha V) :
    dualStackAlpha (dualStackAlpha op) = op := by
  rcases op with ⟨mth, arg, ret⟩
  cases mth <;> cases arg <;> cases ret <;> rfl

/-- Original-half tagged operation in `H_match = H ∪ H^rev` (`stack.tex:305`). -/
@[expose]
def tagOrigStackOp (o : Operation Id P StackMethod (Option V) (StackRet V)) :
    Operation (Bool × Id) P StackMethod (Option V) (StackRet V) :=
  { id := (false, o.id)
    proc := o.proc
    method := o.method
    arg := o.arg
    ret := o.ret
    inv := o.inv
    res := o.res
    inv_lt_res := o.inv_lt_res }

/-- Mirrored dual operation `rev(o)` over `[2μ_H + 1 - res(o), 2μ_H + 1 - inv(o)]`
(`stack.tex:298-303`). -/
@[expose]
def revStackOp (μ : ℚ) (o : Operation Id P StackMethod (Option V) (StackRet V)) :
    Operation (Bool × Id) P StackMethod (Option V) (StackRet V) :=
  { id := (true, o.id)
    proc := o.proc
    method := (dualStackAlpha o.abs).method
    arg := (dualStackAlpha o.abs).arg
    ret := (dualStackAlpha o.abs).ret
    inv := 2 * μ + 1 - o.res
    res := 2 * μ + 1 - o.inv
    inv_lt_res := by have := o.inv_lt_res; linarith }

@[simp]
theorem tagOrigStackOp_abs (o : Operation Id P StackMethod (Option V) (StackRet V)) :
    (tagOrigStackOp o).abs = o.abs :=
  rfl

@[simp]
theorem revStackOp_abs (μ : ℚ) (o : Operation Id P StackMethod (Option V) (StackRet V)) :
    (revStackOp μ o).abs = dualStackAlpha o.abs :=
  rfl

theorem happensBefore_tagOrigStackOp_iff
    {o₁ o₂ : Operation Id P StackMethod (Option V) (StackRet V)} :
    happensBefore (tagOrigStackOp o₁) (tagOrigStackOp o₂) ↔ happensBefore o₁ o₂ := by
  rw [happensBefore_iff, happensBefore_iff]
  rfl

theorem tagOrigStackOp_injective :
    Function.Injective (tagOrigStackOp : Operation Id P StackMethod (Option V) (StackRet V) → _) :=
  fun _ _ h ↦
    Operation.ext
      (Prod.mk.inj (congrArg (fun x ↦ x.id) h)).2
      (congrArg (fun x ↦ x.proc) h)
      (congrArg (fun x ↦ x.method) h)
      (congrArg (fun x ↦ x.arg) h)
      (congrArg (fun x ↦ x.ret) h)
      (congrArg (fun x ↦ x.inv) h)
      (congrArg (fun x ↦ x.res) h)

theorem revStackOp_injective (μ : ℚ) :
    Function.Injective (revStackOp μ : Operation Id P StackMethod (Option V) (StackRet V) → _) :=
  fun o₁ o₂ h ↦ by
    have habs : dualStackAlpha o₁.abs = dualStackAlpha o₂.abs := congrArg Operation.abs h
    have habs_eq : o₁.abs = o₂.abs := by
      have := congrArg dualStackAlpha habs
      rwa [dualStackAlpha_involutive, dualStackAlpha_involutive] at this
    have hinv := congrArg (fun x ↦ x.inv) h
    have hres := congrArg (fun x ↦ x.res) h
    dsimp only [revStackOp] at hinv hres
    exact Operation.ext
      (Prod.mk.inj (congrArg (fun x ↦ x.id) h)).2
      (congrArg (fun x ↦ x.proc) h)
      (congrArg AbstractOp.method habs_eq)
      (congrArg AbstractOp.arg habs_eq)
      (congrArg AbstractOp.ret habs_eq)
      (by linarith)
      (by linarith)

/-- Well-matched mirrored stack history `H_match = H ∪ H^rev` (`stack.tex:304-305`). -/
noncomputable def buildHMatch [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) :
    History (Bool × Id) P StackMethod (Option V) (StackRet V) :=
  H.image tagOrigStackOp ∪ H.image (revStackOp (historyMaxRes H))

/-- Public witness for the tuple-signature detail in `rev(o)` (`stack.tex:298`): keeping
`arg(o) = some 0` and `ret(o) = .ok` unchanged when flipping `push ↦ pop` yields `pop(0)_ok`, which
has no transition in Figure 1's `stackSpec ℕ`, whereas `dualStackAlpha` (`push(v)_ok ↔ pop()_v`)
preserves stack linearizability. -/
theorem not_linearizable_literalRev_push :
    let o : Operation ℕ (Fin 1) StackMethod (Option ℕ) (StackRet ℕ) :=
      ⟨0, 0, .push, some 0, .ok, 1, 2, by norm_num⟩
    let o_lit : Operation (Bool × ℕ) (Fin 1) StackMethod (Option ℕ) (StackRet ℕ) :=
      ⟨(true, 0), 0, .pop, some 0, .ok, 3, 4, by norm_num⟩
    let H : History ℕ (Fin 1) StackMethod (Option ℕ) (StackRet ℕ) := {o}
    let H_lit : History (Bool × ℕ) (Fin 1) StackMethod (Option ℕ) (StackRet ℕ) :=
      {tagOrigStackOp o, o_lit}
    IsPointLinearizable (stackSpec ℕ).seqSpec H ∧
      ¬ IsOrderLinearizable (stackSpec ℕ).seqSpec H_lit := by
  intro o o_lit H H_lit
  refine ⟨?_, ?_⟩
  · have hnotie : H.NoEndpointTie := by
      intro a ha b hb
      simp only [H, Finset.mem_singleton] at ha hb
      subst ha hb
      norm_num [o]
    rw [isPointLinearizable_iff_isOrderLinearizable hnotie]
    exact ⟨{ ops := [o]
             nodup := by simp
             mem_iff := by simp [H]
             pairwise_not_hb := by simp }, [0], .stepL rfl .refl⟩
  · rintro ⟨L, s_end, hm⟩
    have hmem_lit : o_lit ∈ L.ops := (L.mem_iff o_lit).mpr (by simp [H_lit])
    have htr_mem : ∀ {s₁ s₂ : List ℕ} {u : List (StackAlpha ℕ)},
        (stackSpec ℕ).lts.MTr s₁ u s₂ → ∀ op ∈ u, ∃ a b, (stackSpec ℕ).lts.Tr a op b := by
      intro s₁ s₂ u hm'
      induction hm' with
      | refl => intro op hop; simp at hop
      | @stepL a b c _ _ htr _ ih =>
        intro op hop
        rcases List.mem_cons.mp hop with rfl | hrest
        · exact ⟨a, c, htr⟩
        · exact ih op hrest
    obtain ⟨a, b, htr⟩ := htr_mem hm o_lit.abs (List.mem_map_of_mem hmem_lit)
    rw [stackSpec_tr_iff] at htr
    simp [o_lit] at htr

/-- Structural properties of `buildHMatch H`: preserves `WellFormed`, `NoEndpointTie`,
fail-freeness, process set `H.procs`, and doubles cardinality `2 * H.card`. -/
theorem buildHMatch_properties [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    (H : History Id P StackMethod (Option V) (StackRet V)) :
    (H.WellFormed → (buildHMatch H).WellFormed) ∧
    (H.NoEndpointTie → (buildHMatch H).NoEndpointTie) ∧
    ((∀ o ∈ H, o.ret ≠ .fail) → ∀ o ∈ buildHMatch H, o.ret ≠ .fail) ∧
    (buildHMatch H).card = 2 * H.card ∧
    (buildHMatch H).procs = H.procs := by
  let μ := historyMaxRes H
  have hdisj : Disjoint (H.image tagOrigStackOp) (H.image (revStackOp μ)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨o₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨o₂, _, heq⟩ := Finset.mem_image.mp hx₂
    have := congrArg (fun x ↦ x.id) heq
    simp [tagOrigStackOp, revStackOp] at this
  have hhb_cross : ∀ o₁ ∈ H, ∀ o₂ ∈ H, happensBefore (tagOrigStackOp o₁) (revStackOp μ o₂) := by
    intro o₁ ho₁ o₂ ho₂
    rw [happensBefore_iff]
    have h₁ : o₁.res ≤ μ := le_historyMaxRes ho₁
    have h₂ : o₂.res ≤ μ := le_historyMaxRes ho₂
    dsimp only [tagOrigStackOp, revStackOp]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hwf
    refine ⟨fun a ha b hb hid ↦ ?_, fun a ha b hb hne hproc ↦ ?_⟩
    · rcases Finset.mem_union.mp ha with ha₁ | ha₂ <;>
        rcases Finset.mem_union.mp hb with hb₁ | hb₂
      · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp ha₁
        obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp hb₁
        simp only [tagOrigStackOp, Prod.mk.injEq, true_and] at hid
        exact congrArg tagOrigStackOp (hwf.id_inj o₁ ho₁ o₂ ho₂ hid)
      · obtain ⟨o₁, _, rfl⟩ := Finset.mem_image.mp ha₁
        obtain ⟨o₂, _, rfl⟩ := Finset.mem_image.mp hb₂
        simp [tagOrigStackOp, revStackOp] at hid
      · obtain ⟨o₁, _, rfl⟩ := Finset.mem_image.mp ha₂
        obtain ⟨o₂, _, rfl⟩ := Finset.mem_image.mp hb₁
        simp [tagOrigStackOp, revStackOp] at hid
      · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp ha₂
        obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp hb₂
        simp only [revStackOp, Prod.mk.injEq, true_and] at hid
        exact congrArg (revStackOp μ) (hwf.id_inj o₁ ho₁ o₂ ho₂ hid)
    · rcases Finset.mem_union.mp ha with ha₁ | ha₂ <;>
        rcases Finset.mem_union.mp hb with hb₁ | hb₂
      · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp ha₁
        obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp hb₁
        have hne₀ : o₁ ≠ o₂ := fun h ↦ hne (congrArg tagOrigStackOp h)
        rcases hwf.proc_disjoint o₁ ho₁ o₂ ho₂ hne₀ hproc with h12 | h21
        · exact Or.inl (happensBefore_tagOrigStackOp_iff.mpr h12)
        · exact Or.inr (happensBefore_tagOrigStackOp_iff.mpr h21)
      · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp ha₁
        obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp hb₂
        exact Or.inl (hhb_cross o₁ ho₁ o₂ ho₂)
      · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp ha₂
        obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp hb₁
        exact Or.inr (hhb_cross o₂ ho₂ o₁ ho₁)
      · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp ha₂
        obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp hb₂
        have hne₀ : o₁ ≠ o₂ := fun h ↦ hne (congrArg (revStackOp μ) h)
        rcases hwf.proc_disjoint o₁ ho₁ o₂ ho₂ hne₀ hproc with h12 | h21
        · right
          rw [happensBefore_iff] at h12 ⊢
          dsimp only [revStackOp]; linarith
        · left
          rw [happensBefore_iff] at h21 ⊢
          dsimp only [revStackOp]; linarith
  · intro hnotie a ha b hb
    rcases Finset.mem_union.mp ha with ha₁ | ha₂ <;>
      rcases Finset.mem_union.mp hb with hb₁ | hb₂
    · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp hb₁
      exact hnotie o₁ ho₁ o₂ ho₂
    · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp hb₂
      have := le_historyMaxRes ho₁; have := le_historyMaxRes ho₂
      dsimp only [tagOrigStackOp, revStackOp]; linarith
    · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp ha₂
      obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp hb₁
      have := le_historyMaxRes ho₁; have := le_historyMaxRes ho₂
      have := o₁.inv_lt_res; have := o₂.inv_lt_res
      dsimp only [tagOrigStackOp, revStackOp]; linarith
    · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp ha₂
      obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp hb₂
      have hne := hnotie o₂ ho₂ o₁ ho₁
      dsimp only [revStackOp]
      intro heq
      exact hne (by linarith)
  · intro hnofail o ho
    rcases Finset.mem_union.mp ho with h₁ | h₂
    · obtain ⟨o₀, ho₀, rfl⟩ := Finset.mem_image.mp h₁
      exact hnofail o₀ ho₀
    · obtain ⟨o₀, ho₀, rfl⟩ := Finset.mem_image.mp h₂
      have hnf := hnofail o₀ ho₀
      rcases ho_abs : o₀.abs with ⟨mth, arg, ret⟩
      have hret_eq : o₀.ret = ret := congrArg AbstractOp.ret ho_abs
      rw [hret_eq] at hnf
      dsimp only [revStackOp]
      rw [ho_abs]
      cases mth <;> cases arg <;> cases ret <;> simp_all [dualStackAlpha]
  · rw [buildHMatch, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective H tagOrigStackOp_injective,
      Finset.card_image_of_injective H (revStackOp_injective μ)]
    omega
  · ext p
    rw [History.mem_procs_iff, History.mem_procs_iff]
    simp only [buildHMatch, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨o, ho, rfl⟩ | ⟨o, ho, rfl⟩, rfl⟩
      · exact ⟨o, ho, rfl⟩
      · exact ⟨o, ho, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      exact ⟨tagOrigStackOp o, Or.inl ⟨o, ho, rfl⟩, rfl⟩

/-- **Proposition 5.6 (Reduction to Non-Empty Well-Matched Stack Histories via `H_match`)**
(`stack.tex:308-310`): for any non-empty fail-free history `H`, `H` is linearizable against
`(stackSpec V).seqSpec` iff `buildHMatch H` is linearizable against `reducedStackSpec V` (and
equivalently against `(stackSpec V).seqSpec`). -/
theorem prop_5_6_well_matched_reduction [DecidableEq Id] [DecidableEq P] [DecidableEq V]
    {H : History Id P StackMethod (Option V) (StackRet V)}
    (hne : H.Nonempty) (hnofail : ∀ o ∈ H, o.ret ≠ .fail) :
    (IsOrderLinearizable (stackSpec V).seqSpec H ↔
      IsOrderLinearizable (reducedStackSpec V) (buildHMatch H)) ∧
    (IsOrderLinearizable (stackSpec V).seqSpec H ↔
      IsOrderLinearizable (stackSpec V).seqSpec (buildHMatch H)) ∧
    (H.NoEndpointTie →
      (IsPointLinearizable (stackSpec V).seqSpec H ↔
        IsPointLinearizable (reducedStackSpec V) (buildHMatch H)) ∧
      (IsPointLinearizable (stackSpec V).seqSpec H ↔
        IsPointLinearizable (stackSpec V).seqSpec (buildHMatch H))) := by
  let μ := historyMaxRes H
  have hhb_cross : ∀ o₁ ∈ H, ∀ o₂ ∈ H, happensBefore (tagOrigStackOp o₁) (revStackOp μ o₂) := by
    intro o₁ ho₁ o₂ ho₂
    rw [happensBefore_iff]
    have := le_historyMaxRes ho₁; have := le_historyMaxRes ho₂
    dsimp only [tagOrigStackOp, revStackOp]; linarith
  have hmtr_dual : ∀ {s₁ s₂ : List V} {w : List (StackAlpha V)},
      (∀ op ∈ w, op.ret ≠ .fail) →
      (stackSpec V).lts.MTr s₁ w s₂ →
      (stackSpec V).lts.MTr s₂ (w.reverse.map dualStackAlpha) s₁ := by
    intro s₁ s₂ w hnf hm
    induction hm with
    | refl => exact .refl
    | @stepL u op v rest s_end htr _ ih =>
      simp only [List.reverse_cons, List.map_append, List.map_singleton]
      have h1 := ih fun b hb ↦ hnf b (List.mem_cons_of_mem _ hb)
      have hop_nf := hnf op List.mem_cons_self
      have hstep : (stackSpec V).lts.Tr v (dualStackAlpha op) u := by
        rw [stackSpec_tr_iff] at htr ⊢
        rcases op with ⟨mth, arg, ret⟩
        cases mth <;> cases arg <;> cases ret <;> try exact False.elim htr
        · exact htr
        · exact False.elim (hop_nf rfl)
        · exact htr
        · exact False.elim (hop_nf rfl)
        · rcases htr with ⟨rfl, s'', hs''⟩
          exact ⟨rfl, s'', hs''⟩
      exact h1.comp (stackSpec V).lts (.stepL hstep .refl)
  have hfwd_red : IsOrderLinearizable (stackSpec V).seqSpec H →
      IsOrderLinearizable (reducedStackSpec V) (buildHMatch H) := by
    rintro ⟨L, s_end, hm⟩
    let ops₁ := L.ops.map tagOrigStackOp
    let ops₂ := L.ops.reverse.map (revStackOp μ)
    have hdisj_lists : ∀ x ∈ ops₁, x ∉ ops₂ := by
      intro x hx₁ hx₂
      obtain ⟨o₁, _, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨o₂, _, heq⟩ := List.mem_map.mp hx₂
      have := congrArg (fun x ↦ x.id) heq
      simp [tagOrigStackOp, revStackOp] at this
    have hp₁ : List.Pairwise (fun a b ↦ ¬ happensBefore b a) ops₁ :=
      List.pairwise_map.mpr (L.pairwise_not_hb.imp fun h ↦ by
        rwa [happensBefore_tagOrigStackOp_iff])
    have hp₂ : List.Pairwise (fun a b ↦ ¬ happensBefore b a) ops₂ := by
      dsimp only [ops₂]
      rw [List.pairwise_map, List.pairwise_reverse]
      refine L.pairwise_not_hb.imp fun {a b} hnot hhb ↦ hnot ?_
      rw [happensBefore_iff] at hhb ⊢
      dsimp only [revStackOp] at hhb
      linarith
    let L_m : OrderLinearization (buildHMatch H) :=
      { ops := ops₁ ++ ops₂
        nodup := List.Nodup.append (L.nodup.map tagOrigStackOp_injective)
          ((List.nodup_reverse.mpr L.nodup).map (revStackOp_injective μ)) hdisj_lists
        mem_iff := fun x ↦ by
          simp only [ops₁, ops₂, List.mem_append, List.mem_map, List.mem_reverse,
            buildHMatch, Finset.mem_union, Finset.mem_image, L.mem_iff]
          rfl
        pairwise_not_hb := List.pairwise_append.mpr
          ⟨hp₁, hp₂, fun a ha b hb hhb ↦ by
            obtain ⟨o₁, ho₁, rfl⟩ := List.mem_map.mp ha
            obtain ⟨o₂, ho₂, rfl⟩ := List.mem_map.mp hb
            rw [List.mem_reverse] at ho₂
            exact happensBefore_asymm
              (hhb_cross o₁ ((L.mem_iff o₁).mp ho₁) o₂ ((L.mem_iff o₂).mp ho₂)) hhb⟩ }
    refine ⟨L_m, ?_⟩
    have htr_m : L_m.trace = L.trace ++ L.trace.reverse.map dualStackAlpha := by
      rw [OrderLinearization.trace_eq, OrderLinearization.trace_eq]
      simp [L_m, ops₁, ops₂, List.map_append, List.map_map,
        List.map_reverse, Function.comp_def]
    rw [htr_m, mem_reducedStackSpec]
    have hL_ne : L.trace ≠ [] := by
      obtain ⟨o₀, ho₀⟩ := hne
      intro hnil
      have : o₀.abs ∈ L.trace := List.mem_map_of_mem ((L.mem_iff o₀).mpr ho₀)
      rw [hnil] at this; simp at this
    have hL_nf : ∀ op ∈ L.trace, op.ret ≠ .fail := by
      intro op hop
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hop
      exact hnofail o ((L.mem_iff o).mp ho)
    refine ⟨by simp [hL_ne], hm.comp (stackSpec V).lts (hmtr_dual hL_nf hm), ?_⟩
    intro op hop
    rcases List.mem_append.mp hop with h₁ | h₂
    · exact hL_nf op h₁
    · obtain ⟨op₀, hop₀, rfl⟩ := List.mem_map.mp h₂
      rw [List.mem_reverse] at hop₀
      have hnf₀ := hL_nf op₀ hop₀
      rcases op₀ with ⟨mth, arg, ret⟩
      cases mth <;> cases arg <;> cases ret <;> simp_all [dualStackAlpha]
  have hbwd_seq : IsOrderLinearizable (stackSpec V).seqSpec (buildHMatch H) →
      IsOrderLinearizable (stackSpec V).seqSpec H := by
    rintro ⟨L_m, hm_seq⟩
    let isOrig (x : Operation (Bool × Id) P StackMethod (Option V) (StackRet V)) : Bool :=
      !x.id.1
    have hsplit_prefix : ∀ l : List (Operation (Bool × Id) P StackMethod (Option V) (StackRet V)),
        (∀ x ∈ l, x ∈ buildHMatch H) →
        List.Pairwise (fun a b ↦ ¬ happensBefore b a) l →
        l = l.filter isOrig ++ l.filter (fun x ↦ !isOrig x) := by
      intro l hl hp
      induction l with
      | nil => rfl
      | cons a rest ih =>
        obtain ⟨hhead, hrest_p⟩ := List.pairwise_cons.mp hp
        have hih := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) hrest_p
        by_cases ha : isOrig a = true
        · have hna : (!isOrig a) = false := by simp [ha]
          rw [List.filter_cons_of_pos ha, List.filter_cons_of_neg (by simp [hna]),
            List.cons_append]
          exact congrArg (a :: ·) hih
        · have ha_false : isOrig a = false := Bool.eq_false_iff.mpr ha
          have hno_orig_rest : rest.filter isOrig = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy hy_orig
            have ha_in := hl a List.mem_cons_self
            have hy_in := hl y (List.mem_cons_of_mem _ hy)
            rcases Finset.mem_union.mp ha_in with ha₁ | ha₂
            · obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp ha₁
              simp [isOrig, tagOrigStackOp] at ha_false
            · obtain ⟨o₂, ho₂, rfl⟩ := Finset.mem_image.mp ha₂
              rcases Finset.mem_union.mp hy_in with hy₁ | hy₂
              · obtain ⟨o₁, ho₁, rfl⟩ := Finset.mem_image.mp hy₁
                exact hhead _ hy (hhb_cross o₁ ho₁ o₂ ho₂)
              · obtain ⟨o₁, _, rfl⟩ := Finset.mem_image.mp hy₂
                simp [isOrig, revStackOp] at hy_orig
          have hrest_all_rev : rest.filter (fun x ↦ !isOrig x) = rest := by
            conv_rhs => rw [hih, hno_orig_rest, List.nil_append]
          simp [ha_false, hno_orig_rest, hrest_all_rev]
    have hL_split := hsplit_prefix L_m.ops (fun x hx ↦ (L_m.mem_iff x).mp hx) L_m.pairwise_not_hb
    let origList := L_m.ops.filter isOrig
    let unTag (x : Operation (Bool × Id) P StackMethod (Option V) (StackRet V)) :
        Operation Id P StackMethod (Option V) (StackRet V) :=
      { id := x.id.2
        proc := x.proc
        method := x.method
        arg := x.arg
        ret := x.ret
        inv := x.inv
        res := x.res
        inv_lt_res := x.inv_lt_res }
    have htag_unTag : ∀ x ∈ origList, tagOrigStackOp (unTag x) = x := by
      intro x hx
      obtain ⟨hx_ops, hx_orig⟩ := List.mem_filter.mp hx
      rcases Finset.mem_union.mp ((L_m.mem_iff x).mp hx_ops) with h₁ | h₂
      · obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp h₁; rfl
      · obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp h₂
        simp [isOrig, revStackOp] at hx_orig
    have hmap_unTag : (origList.map unTag).map tagOrigStackOp = origList := by
      rw [List.map_map]
      have hid : origList.map (fun x ↦ x) = origList := by simp
      exact (List.map_congr_left htag_unTag).trans hid
    let L_H : OrderLinearization H :=
      { ops := origList.map unTag
        nodup := List.Nodup.of_map tagOrigStackOp (hmap_unTag.symm ▸ L_m.nodup.filter isOrig)
        mem_iff := fun o ↦ by
          rw [← List.mem_map_of_injective tagOrigStackOp_injective, hmap_unTag]
          simp only [origList, List.mem_filter, L_m.mem_iff, buildHMatch, Finset.mem_union,
            Finset.mem_image]
          constructor
          · rintro ⟨h₁ | ⟨o₂, _, heq⟩, _⟩
            · obtain ⟨o₁, ho₁, heq₁⟩ := h₁
              rwa [← tagOrigStackOp_injective heq₁]
            · have := congrArg (fun x ↦ x.id) heq; simp [tagOrigStackOp, revStackOp] at this
          · intro ho
            exact ⟨Or.inl ⟨o, ho, rfl⟩, by simp [isOrig, tagOrigStackOp]⟩
        pairwise_not_hb := by
          have hp_orig : List.Pairwise (fun a b ↦ ¬ happensBefore b a) origList :=
            L_m.pairwise_not_hb.filter isOrig
          rw [← hmap_unTag, List.pairwise_map] at hp_orig
          exact hp_orig.imp fun h ↦ by rwa [← happensBefore_tagOrigStackOp_iff] }
    refine ⟨L_H, ?_⟩
    have htr_split : L_m.trace =
        L_H.trace ++ (L_m.ops.filter (fun x ↦ !isOrig x)).map Operation.abs := by
      have h1 : origList.map Operation.abs = L_H.trace := by
        rw [OrderLinearization.trace_eq]
        conv_lhs => rw [← hmap_unTag]
        simp [L_H, List.map_map, Function.comp_def]
      calc
        L_m.trace = (origList ++ L_m.ops.filter (fun x ↦ !isOrig x)).map Operation.abs :=
          congrArg (List.map Operation.abs) hL_split
        _ = L_H.trace ++ (L_m.ops.filter (fun x ↦ !isOrig x)).map Operation.abs := by
          rw [List.map_append, h1]
    rw [htr_split] at hm_seq
    exact (isPrefixClosed_iff.mp (stackSpec V).isPrefixClosed_seqSpec).2 hm_seq
  have hred_le : IsOrderLinearizable (reducedStackSpec V) (buildHMatch H) →
      IsOrderLinearizable (stackSpec V).seqSpec (buildHMatch H) :=
    fun ⟨L, hL⟩ ↦ ⟨L, reducedStackSpec_le_seqSpec V hL⟩
  have h1 : IsOrderLinearizable (stackSpec V).seqSpec H ↔
      IsOrderLinearizable (reducedStackSpec V) (buildHMatch H) :=
    ⟨hfwd_red, fun h ↦ hbwd_seq (hred_le h)⟩
  have h2 : IsOrderLinearizable (stackSpec V).seqSpec H ↔
      IsOrderLinearizable (stackSpec V).seqSpec (buildHMatch H) :=
    ⟨fun h ↦ hred_le (hfwd_red h), hbwd_seq⟩
  refine ⟨h1, h2, fun hnotie ↦ ?_⟩
  have hnotie_m := (buildHMatch_properties H).2.1 hnotie
  rw [isPointLinearizable_iff_isOrderLinearizable hnotie,
    isPointLinearizable_iff_isOrderLinearizable hnotie_m,
    isPointLinearizable_iff_isOrderLinearizable hnotie_m]
  exact ⟨h1, h2⟩

end FullStackReductions

end Papers.arxiv_2509_05586
