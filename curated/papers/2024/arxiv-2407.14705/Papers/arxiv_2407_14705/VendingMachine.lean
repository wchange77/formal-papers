module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Tinoco, Alexandre Madeira, Manuel A.
   Martins, José Proença, "Reactive graphs in action (extended version)", arXiv:2407.14705,
   https://arxiv.org/abs/2407.14705, DOI: https://doi.org/10.1007/978-3-031-71261-6_6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Papers.arxiv_2407_14705.Defs
public import Papers.arxiv_2407_14705.Products
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Common
import Mathlib.Tactic.IntervalCases

/-!
# Vending Machine, Intrusive User-VM Product, and Exponential LTS Blowup

This module formalizes the concrete reactive-graph examples and structural claims from Sections 1–2
of *Reactive graphs in action (extended version)* (`arXiv:2407.14705`,
`main.tex`):

- The reactive vending machine `VM` (`fig:vd1`, `main.tex:483-555, 641-650, 691-694, 710`) and its
  7-state, 6-transition induced LTS (`fig:vd2`, `main.tex:556-599`).
- The asynchronous intrusive product `Usr //_{∅, Γ^⊖} VM` (`fig:VM_U`, `main.tex:768-835`).
- The exponential state-space blowup between reactive graphs and their induced LTSs
  (`main.tex:553`, citing Gabbay Prop. 8.8).

## Main definitions

- `VMState`, `VMAction`, `VMEdge`, `vmGraph`: formal encoding of `VM` (`fig:vd1`).
- `VMExpectedState`, `vmExpectedLTS`, `vmStateToConfig`: the explicit 7-state LTS of `fig:vd2`
  and its embedding into configurations of `vmGraph`.
- `UsrState`, `UsrAction`, `UsrEdge`, `usrGraph`, `vmGraphInProd`, `usrVmIntrusive`: the user
  reactive graph and intrusive product `Usr //_{∅, Γ^⊖} VM` (`fig:VM_U`).
- `expBlowupGraph`: a family of 1-state, `2n`-edge reactive graphs with `2^n` reachable LTS
  states.

## Main results

- `vmGraph_off_buyChoco_univ`: verifies `off(e₁, E) = {e₁, e₂}` (`main.tex:691-694`).
- `vmGraph_bisimilar_expected`: `vmGraph.toLTS` from `vmGraph.initConfig` is strongly bisimilar
  to `vmExpectedLTS` (`fig:vd2`, `main.tex:710`).
- `vmGraph_reachable_card` and `vmGraph_reachable_transitions_card`: the reachable LTS of `vmGraph`
  has exactly 7 states and 6 transitions (`main.tex:554`).
- `vmGraph_hasDeadlock`, `vmGraph_all_states_reachable`, `vmGraph_all_edges_reachable`,
  `vmGraph_no_contradictory_effects`: exact behavioural and structural analysis of `VM`.
- `usrGraph_no_deadlock` and `usrVm_has_deadlock`: `Usr` alone is deadlock-free, while the
  intrusive product `Usr //_{∅, Γ^⊖} VM` reaches a deadlock after `0.5€` deactivates `Get product`.
- `expBlowupGraph_reachable_card`: `expBlowupGraph n` has `1` state, `2n` edges, and exactly
  `2 ^ n` reachable LTS configurations (`main.tex:553`).
-/

public section

namespace Papers.arxiv_2407_14705

/-! ### Vending machine reactive graph `VM` (`fig:vd1`, `main.tex:483-555`) -/

/-- States of the vending machine `VM` (`fig:vd1`, `main.tex:494-496`). -/
inductive VMState : Type where
  /-- Initial coin-insertion state `Insert`. -/
  | insert
  /-- Dispensing state `Coffee`. -/
  | coffee
  /-- Dispensing state `Chocolate`. -/
  | chocolate
  deriving DecidableEq

/-- Actions of the vending machine `VM` (`fig:vd1`, `main.tex:499-503`). -/
inductive VMAction : Type where
  /-- Inserting `1€`. -/
  | oneEuro
  /-- Collecting chocolate (`Get chocolate`). -/
  | getChocolate
  /-- Inserting `0.5€`. -/
  | halfEuro
  /-- Collecting coffee (`Get coffee`). -/
  | getCoffee
  deriving DecidableEq

/-- Edge identifiers of `VM`: 4 ground edges and 5 hyperedges (`fig:vd1`, `main.tex:498-519`). -/
inductive VMEdge : Type where
  /-- Ground edge `e₁ = ⟨Insert, 1€, Chocolate⟩`. -/
  | buyChoco
  /-- Ground edge `⟨Chocolate, Get chocolate, Insert⟩`. -/
  | getChoco
  /-- Ground edge `e₂ = ⟨Insert, 0.5€, Coffee⟩`. -/
  | buyCoffee
  /-- Ground edge `⟨Coffee, Get coffee, Insert⟩`. -/
  | getCoffee
  /-- Active deactivating hyperedge `(e₁, e₁)`. -/
  | offChocoSelf
  /-- Active deactivating hyperedge `(e₁, e₂)`. -/
  | offChocoCoffee
  /-- Active deactivating hyperedge `(e₂, e₁)`. -/
  | offCoffeeChoco
  /-- Initially inactive (dotted) deactivating hyperedge `(e₂, e₂)`. -/
  | offCoffeeSelf
  /-- Active activating hyperedge `(e₂, offCoffeeSelf)`. -/
  | onCoffeeCounter
  deriving DecidableEq

/-- Detail map `overline(·)` for the vending machine `VM`. -/
def vmDetail : VMEdge → (VMState × VMAction × VMState) ⊕ (VMEdge × VMEdge)
  | .buyChoco => Sum.inl (.insert, .oneEuro, .chocolate)
  | .getChoco => Sum.inl (.chocolate, .getChocolate, .insert)
  | .buyCoffee => Sum.inl (.insert, .halfEuro, .coffee)
  | .getCoffee => Sum.inl (.coffee, .getCoffee, .insert)
  | .offChocoSelf => Sum.inr (.buyChoco, .buyChoco)
  | .offChocoCoffee => Sum.inr (.buyChoco, .buyCoffee)
  | .offCoffeeChoco => Sum.inr (.buyCoffee, .buyChoco)
  | .offCoffeeSelf => Sum.inr (.buyCoffee, .buyCoffee)
  | .onCoffeeCounter => Sum.inr (.buyCoffee, .offCoffeeSelf)

/-- The reactive graph `VM` of Figure 1 (`fig:vd1`, `main.tex:483-539, 641-650`). -/
def vmGraph : ReactiveGraph VMState VMAction VMEdge where
  groundEdges :=
    { (.insert, .oneEuro, .chocolate), (.chocolate, .getChocolate, .insert),
      (.insert, .halfEuro, .coffee), (.coffee, .getCoffee, .insert) }
  onEdges := { (.buyCoffee, .offCoffeeSelf) }
  offEdges :=
    { (.buyChoco, .buyChoco), (.buyChoco, .buyCoffee),
      (.buyCoffee, .buyChoco), (.buyCoffee, .buyCoffee) }
  detail := vmDetail
  detail_injective := by
    intro e₁ e₂ h
    cases e₁ <;> cases e₂ <;> simp_all [vmDetail]
  detail_mem := by
    intro e
    cases e <;> simp [vmDetail]
  initState := .insert
  initActive := Set.univ \ {.offCoffeeSelf}

private lemma vmGraph_fromEdges_eq (e : VMEdge) :
    vmGraph.fromEdges e =
      match e with
      | .buyChoco => {.offChocoSelf, .offChocoCoffee}
      | .buyCoffee => {.offCoffeeChoco, .offCoffeeSelf, .onCoffeeCounter}
      | _ => ∅ := by
  ext x
  cases e <;> cases x <;> simp [ReactiveGraph.mem_fromEdges_iff, vmGraph, vmDetail]

private lemma vmGraph_fromStar_eq (e : VMEdge) (α : Set VMEdge) :
    vmGraph.fromStar e α = vmGraph.fromEdges e ∩ α := by
  apply ReactiveGraph.fromStar_eq_fromEdges_inter_of_no_chain
  intro r hr
  cases e <;> cases r <;> simp [vmGraph_fromEdges_eq] at hr ⊢

private lemma vmGraph_on_eq (e : VMEdge) (α : Set VMEdge) :
    vmGraph.on e α =
      { t | t = .offCoffeeSelf ∧ e = .buyCoffee ∧ VMEdge.onCoffeeCounter ∈ α } := by
  ext t
  simp only [ReactiveGraph.mem_on_iff, vmGraph_fromStar_eq, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, ⟨hrfrom, hract⟩, eₛ, hdet, hon⟩
    rw [vmGraph_fromEdges_eq] at hrfrom
    cases e <;> cases r <;> simp_all [vmGraph, vmDetail]
  · rintro ⟨rfl, rfl, hact⟩
    exact ⟨.onCoffeeCounter, ⟨by simp [vmGraph_fromEdges_eq], hact⟩, .buyCoffee, rfl,
      by simp [vmGraph]⟩

private lemma vmGraph_off_buyChoco (α : Set VMEdge) :
    vmGraph.off .buyChoco α =
      { e | (e = .buyChoco ∧ VMEdge.offChocoSelf ∈ α) ∨
            (e = .buyCoffee ∧ VMEdge.offChocoCoffee ∈ α) } := by
  ext t
  simp only [ReactiveGraph.mem_off_iff, vmGraph_fromStar_eq, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, ⟨hrfrom, hract⟩, eₛ, hdet, hoff⟩
    rw [vmGraph_fromEdges_eq] at hrfrom
    cases r <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      vmGraph, vmDetail, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, or_self, or_false,
      false_or] at hrfrom hdet hoff
    · rcases hdet with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, hract⟩
    · rcases hdet with ⟨rfl, rfl⟩
      exact Or.inr ⟨rfl, hract⟩
  · rintro (⟨rfl, hact⟩ | ⟨rfl, hact⟩)
    · exact ⟨.offChocoSelf, ⟨by simp [vmGraph_fromEdges_eq], hact⟩, .buyChoco, rfl,
        by simp [vmGraph]⟩
    · exact ⟨.offChocoCoffee, ⟨by simp [vmGraph_fromEdges_eq], hact⟩, .buyChoco, rfl,
        by simp [vmGraph]⟩

private lemma vmGraph_off_buyCoffee (α : Set VMEdge) :
    vmGraph.off .buyCoffee α =
      { e | (e = .buyChoco ∧ VMEdge.offCoffeeChoco ∈ α) ∨
            (e = .buyCoffee ∧ VMEdge.offCoffeeSelf ∈ α) } := by
  ext t
  simp only [ReactiveGraph.mem_off_iff, vmGraph_fromStar_eq, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, ⟨hrfrom, hract⟩, eₛ, hdet, hoff⟩
    rw [vmGraph_fromEdges_eq] at hrfrom
    cases r <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      vmGraph, vmDetail, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, or_self, or_false,
      false_or] at hrfrom hdet hoff
    · rcases hdet with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, hract⟩
    · rcases hdet with ⟨rfl, rfl⟩
      exact Or.inr ⟨rfl, hract⟩
    · rcases hdet with ⟨rfl, rfl⟩
      simp at hoff
  · rintro (⟨rfl, hact⟩ | ⟨rfl, hact⟩)
    · exact ⟨.offCoffeeChoco, ⟨by simp [vmGraph_fromEdges_eq], hact⟩, .buyCoffee, rfl,
        by simp [vmGraph]⟩
    · exact ⟨.offCoffeeSelf, ⟨by simp [vmGraph_fromEdges_eq], hact⟩, .buyCoffee, rfl,
        by simp [vmGraph]⟩

private lemma vmGraph_off_other {e : VMEdge} (h1 : e ≠ .buyChoco) (h2 : e ≠ .buyCoffee)
    (α : Set VMEdge) : vmGraph.off e α = ∅ := by
  ext t
  simp only [ReactiveGraph.mem_off_iff, vmGraph_fromStar_eq, Set.mem_inter_iff,
    Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro r hr
  rw [vmGraph_fromEdges_eq] at hr
  cases e <;> simp_all

/-- Explicit verification of the example computation `off(e₁, E) = {e₁, e₂}` in `main.tex:691-694`.
-/
theorem vmGraph_off_buyChoco_univ :
    vmGraph.off .buyChoco Set.univ = {.buyChoco, .buyCoffee} := by
  ext e
  simp [vmGraph_off_buyChoco]

/-! ### Exact 7-state induced LTS of `VM` (`fig:vd2`, `main.tex:556-599, 710`) -/

/-- The 7 states of the encoded LTS of `VM` depicted in Figure 2 (`fig:vd2`, `main.tex:565-572`).
-/
inductive VMExpectedState : Type where
  /-- Initial `Insert` state. -/
  | insertInit
  /-- `Chocolate` state reached after `1€`. -/
  | choco
  /-- Terminal `Insert` state after `1€` and `Get chocolate`. -/
  | insertAfterChoco
  /-- First `Coffee` state reached after the first `0.5€`. -/
  | coffee1
  /-- Intermediate `Insert` state after one coffee (`0.5€`, `Get coffee`). -/
  | insertAfterCoffee1
  /-- Second `Coffee` state reached after the second `0.5€`. -/
  | coffee2
  /-- Terminal `Insert` state after two coffees. -/
  | insertAfterCoffee2
  deriving DecidableEq

/-- Transition relation of the 7-state LTS depicted in Figure 2 (`fig:vd2`, `main.tex:575-581`). -/
inductive VMExpectedTr : VMExpectedState → VMAction → VMExpectedState → Prop where
  /-- `Insert --1€--> Chocolate`. -/
  | oneEuro : VMExpectedTr .insertInit .oneEuro .choco
  /-- `Chocolate --Get chocolate--> Insert` (terminal). -/
  | getChoco : VMExpectedTr .choco .getChocolate .insertAfterChoco
  /-- `Insert --0.5€--> Coffee` (first cup). -/
  | halfEuro1 : VMExpectedTr .insertInit .halfEuro .coffee1
  /-- `Coffee --Get coffee--> Insert` (after first cup). -/
  | getCoffee1 : VMExpectedTr .coffee1 .getCoffee .insertAfterCoffee1
  /-- `Insert --0.5€--> Coffee` (second cup). -/
  | halfEuro2 : VMExpectedTr .insertAfterCoffee1 .halfEuro .coffee2
  /-- `Coffee --Get coffee--> Insert` (terminal after second cup). -/
  | getCoffee2 : VMExpectedTr .coffee2 .getCoffee .insertAfterCoffee2

/-- The 7-state `Cslib.LTS` of Figure 2 (`fig:vd2`, `main.tex:556-599`). -/
def vmExpectedLTS : Cslib.LTS VMExpectedState VMAction where
  Tr := VMExpectedTr

/-- Exact configuration of `vmGraph` corresponding to each of the 7 states of Figure 2. -/
def vmStateToConfig : VMExpectedState → Config VMState VMEdge
  | .insertInit => ⟨.insert, Set.univ \ {.offCoffeeSelf}⟩
  | .choco => ⟨.chocolate, Set.univ \ {.offCoffeeSelf, .buyChoco, .buyCoffee}⟩
  | .insertAfterChoco => ⟨.insert, Set.univ \ {.offCoffeeSelf, .buyChoco, .buyCoffee}⟩
  | .coffee1 => ⟨.coffee, Set.univ \ {.buyChoco}⟩
  | .insertAfterCoffee1 => ⟨.insert, Set.univ \ {.buyChoco}⟩
  | .coffee2 => ⟨.coffee, Set.univ \ {.buyChoco, .buyCoffee}⟩
  | .insertAfterCoffee2 => ⟨.insert, Set.univ \ {.buyChoco, .buyCoffee}⟩

/-- `vmStateToConfig` is injective: all 7 states of Figure 2 are distinct configurations of `VM`.
-/
theorem vmStateToConfig_injective : Function.Injective vmStateToConfig := by
  classical
  let inv : Config VMState VMEdge → VMExpectedState := fun c =>
    match c.state with
    | .chocolate => .choco
    | .coffee => if VMEdge.buyCoffee ∈ c.active then .coffee1 else .coffee2
    | .insert =>
      if VMEdge.buyChoco ∈ c.active then .insertInit
      else if VMEdge.buyCoffee ∈ c.active then .insertAfterCoffee1
      else if VMEdge.offCoffeeSelf ∈ c.active then .insertAfterCoffee2
      else .insertAfterChoco
  exact Function.LeftInverse.injective (g := inv) (fun s => by
    cases s <;> simp [inv, vmStateToConfig])

private lemma vmGraph_updateActive_cases :
    vmGraph.updateActive .buyChoco (Set.univ \ {.offCoffeeSelf}) =
      Set.univ \ {.offCoffeeSelf, .buyChoco, .buyCoffee} ∧
    vmGraph.updateActive .getChoco (Set.univ \ {.offCoffeeSelf, .buyChoco, .buyCoffee}) =
      Set.univ \ {.offCoffeeSelf, .buyChoco, .buyCoffee} ∧
    vmGraph.updateActive .buyCoffee (Set.univ \ {.offCoffeeSelf}) =
      Set.univ \ {.buyChoco} ∧
    vmGraph.updateActive .getCoffee (Set.univ \ {.buyChoco}) =
      Set.univ \ {.buyChoco} ∧
    vmGraph.updateActive .buyCoffee (Set.univ \ {.buyChoco}) =
      Set.univ \ {.buyChoco, .buyCoffee} ∧
    vmGraph.updateActive .getCoffee (Set.univ \ {.buyChoco, .buyCoffee}) =
      Set.univ \ {.buyChoco, .buyCoffee} := by
  have hoff_gc : ∀ α, vmGraph.off .getChoco α = ∅ :=
    vmGraph_off_other (e := .getChoco) (by decide) (by decide)
  have hoff_gf : ∀ α, vmGraph.off .getCoffee α = ∅ :=
    vmGraph_off_other (e := .getCoffee) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext e
    cases e <;> simp [ReactiveGraph.mem_updateActive_iff, vmGraph_on_eq, vmGraph_off_buyChoco]
  · ext e; cases e <;> simp [ReactiveGraph.mem_updateActive_iff, vmGraph_on_eq, hoff_gc]
  · ext e
    cases e <;> simp [ReactiveGraph.mem_updateActive_iff, vmGraph_on_eq, vmGraph_off_buyCoffee]
  · ext e; cases e <;> simp [ReactiveGraph.mem_updateActive_iff, vmGraph_on_eq, hoff_gf]
  · ext e
    cases e <;> simp [ReactiveGraph.mem_updateActive_iff, vmGraph_on_eq, vmGraph_off_buyCoffee]
  · ext e; cases e <;> simp [ReactiveGraph.mem_updateActive_iff, vmGraph_on_eq, hoff_gf]

/-- Exact transition correspondence between `vmGraph.toLTS` and `vmExpectedLTS` on every state of
Figure 2 (`fig:vd2`). -/
theorem vmGraph_tr_from_expected_iff (s : VMExpectedState) (a : VMAction)
    (c' : Config VMState VMEdge) :
    vmGraph.toLTS.Tr (vmStateToConfig s) a c' ↔
      ∃ s', vmExpectedLTS.Tr s a s' ∧ c' = vmStateToConfig s' := by
  obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩ := vmGraph_updateActive_cases
  simp only [ReactiveGraph.toLTS_tr_iff, ReactiveGraph.step_iff]
  constructor
  · rintro ⟨e, hact, hdet, hupd⟩
    cases s <;> cases e <;>
      try (exfalso; simp [vmStateToConfig, vmGraph, vmDetail] at hact hdet; done)
    · simp only [vmStateToConfig, vmGraph, vmDetail, Sum.inl.injEq, Prod.mk.injEq,
        true_and] at hdet
      rcases hdet with ⟨rfl, hw⟩
      refine ⟨.choco, VMExpectedTr.oneEuro, Config.ext hw.symm ?_⟩
      simpa [vmStateToConfig, hu1] using hupd
    · simp only [vmStateToConfig, vmGraph, vmDetail, Sum.inl.injEq, Prod.mk.injEq,
        true_and] at hdet
      rcases hdet with ⟨rfl, hw⟩
      refine ⟨.coffee1, VMExpectedTr.halfEuro1, Config.ext hw.symm ?_⟩
      simpa [vmStateToConfig, hu3] using hupd
    · simp only [vmStateToConfig, vmGraph, vmDetail, Sum.inl.injEq, Prod.mk.injEq,
        true_and] at hdet
      rcases hdet with ⟨rfl, hw⟩
      refine ⟨.insertAfterChoco, VMExpectedTr.getChoco, Config.ext hw.symm ?_⟩
      simpa [vmStateToConfig, hu2] using hupd
    · simp only [vmStateToConfig, vmGraph, vmDetail, Sum.inl.injEq, Prod.mk.injEq,
        true_and] at hdet
      rcases hdet with ⟨rfl, hw⟩
      refine ⟨.insertAfterCoffee1, VMExpectedTr.getCoffee1, Config.ext hw.symm ?_⟩
      simpa [vmStateToConfig, hu4] using hupd
    · simp only [vmStateToConfig, vmGraph, vmDetail, Sum.inl.injEq, Prod.mk.injEq,
        true_and] at hdet
      rcases hdet with ⟨rfl, hw⟩
      refine ⟨.coffee2, VMExpectedTr.halfEuro2, Config.ext hw.symm ?_⟩
      simpa [vmStateToConfig, hu5] using hupd
    · simp only [vmStateToConfig, vmGraph, vmDetail, Sum.inl.injEq, Prod.mk.injEq,
        true_and] at hdet
      rcases hdet with ⟨rfl, hw⟩
      refine ⟨.insertAfterCoffee2, VMExpectedTr.getCoffee2, Config.ext hw.symm ?_⟩
      simpa [vmStateToConfig, hu6] using hupd
  · rintro ⟨s', htr, rfl⟩
    cases htr with
    | oneEuro =>
      exact ⟨.buyChoco, by simp [vmStateToConfig], rfl, by simpa [vmStateToConfig] using hu1.symm⟩
    | getChoco =>
      exact ⟨.getChoco, by simp [vmStateToConfig], rfl, by simpa [vmStateToConfig] using hu2.symm⟩
    | halfEuro1 =>
      exact ⟨.buyCoffee, by simp [vmStateToConfig], rfl, by simpa [vmStateToConfig] using hu3.symm⟩
    | getCoffee1 =>
      exact ⟨.getCoffee, by simp [vmStateToConfig], rfl, by simpa [vmStateToConfig] using hu4.symm⟩
    | halfEuro2 =>
      exact ⟨.buyCoffee, by simp [vmStateToConfig], rfl, by simpa [vmStateToConfig] using hu5.symm⟩
    | getCoffee2 =>
      exact ⟨.getCoffee, by simp [vmStateToConfig], rfl, by simpa [vmStateToConfig] using hu6.symm⟩

/-- Exact characterization of the configurations reachable from `vmGraph.initConfig`: they are
precisely the 7 configurations `vmStateToConfig s`. -/
theorem vmGraph_canReach_iff (c : Config VMState VMEdge) :
    vmGraph.toLTS.CanReach vmGraph.initConfig c ↔ ∃ s, c = vmStateToConfig s := by
  have hinit : vmGraph.initConfig = vmStateToConfig .insertInit :=
    Config.ext (ReactiveGraph.initConfig_state _) (ReactiveGraph.initConfig_active _)
  constructor
  · rintro ⟨μs, hmtr⟩
    rw [hinit] at hmtr
    have hgo : ∀ (l : List VMAction) (s : VMExpectedState) (c' : Config VMState VMEdge),
        vmGraph.toLTS.MTr (vmStateToConfig s) l c' → ∃ s', c' = vmStateToConfig s' := by
      intro l
      induction l with
      | nil =>
        intro s c' h
        exact ⟨s, (Cslib.LTS.MTr.nil_eq vmGraph.toLTS h).symm⟩
      | cons a as ih =>
        intro s c' h
        rw [Cslib.LTS.MTr.cons_iff] at h
        obtain ⟨cmid, htr, hrest⟩ := h
        rw [vmGraph_tr_from_expected_iff] at htr
        obtain ⟨smid, _, rfl⟩ := htr
        exact ih smid c' hrest
    exact hgo μs .insertInit c hmtr
  · rintro ⟨s, rfl⟩
    rw [hinit]
    have hstep : ∀ {s₁ s₂ a}, vmExpectedLTS.Tr s₁ a s₂ →
        vmGraph.toLTS.Tr (vmStateToConfig s₁) a (vmStateToConfig s₂) := by
      intro s₁ s₂ a htr
      exact (vmGraph_tr_from_expected_iff s₁ a (vmStateToConfig s₂)).mpr ⟨s₂, htr, rfl⟩
    cases s with
    | insertInit => exact Cslib.LTS.CanReach.refl _ _
    | choco => exact ⟨[.oneEuro], Cslib.LTS.MTr.single _ (hstep VMExpectedTr.oneEuro)⟩
    | insertAfterChoco =>
      exact ⟨[.oneEuro, .getChocolate],
        Cslib.LTS.MTr.stepL (hstep VMExpectedTr.oneEuro)
          (Cslib.LTS.MTr.single _ (hstep VMExpectedTr.getChoco))⟩
    | coffee1 => exact ⟨[.halfEuro], Cslib.LTS.MTr.single _ (hstep VMExpectedTr.halfEuro1)⟩
    | insertAfterCoffee1 =>
      exact ⟨[.halfEuro, .getCoffee],
        Cslib.LTS.MTr.stepL (hstep VMExpectedTr.halfEuro1)
          (Cslib.LTS.MTr.single _ (hstep VMExpectedTr.getCoffee1))⟩
    | coffee2 =>
      exact ⟨[.halfEuro, .getCoffee, .halfEuro],
        Cslib.LTS.MTr.stepL (hstep VMExpectedTr.halfEuro1)
          (Cslib.LTS.MTr.stepL (hstep VMExpectedTr.getCoffee1)
            (Cslib.LTS.MTr.single _ (hstep VMExpectedTr.halfEuro2)))⟩
    | insertAfterCoffee2 =>
      exact ⟨[.halfEuro, .getCoffee, .halfEuro, .getCoffee],
        Cslib.LTS.MTr.stepL (hstep VMExpectedTr.halfEuro1)
          (Cslib.LTS.MTr.stepL (hstep VMExpectedTr.getCoffee1)
            (Cslib.LTS.MTr.stepL (hstep VMExpectedTr.halfEuro2)
              (Cslib.LTS.MTr.single _ (hstep VMExpectedTr.getCoffee2))))⟩

/-- The induced LTS of `VM` (`fig:vd1`) is strongly bisimilar to the 7-state LTS of Figure 2
(`fig:vd2`, `main.tex:710`). -/
theorem vmGraph_bisimilar_expected :
    Cslib.LTS.Bisimilarity vmGraph.toLTS vmExpectedLTS vmGraph.initConfig .insertInit := by
  have hinit : vmGraph.initConfig = vmStateToConfig .insertInit :=
    Config.ext (ReactiveGraph.initConfig_state _) (ReactiveGraph.initConfig_active _)
  refine ⟨fun c s => c = vmStateToConfig s, hinit, ?_⟩
  intro c s hc a
  subst hc
  constructor
  · intro c' htr
    rw [vmGraph_tr_from_expected_iff] at htr
    obtain ⟨s', htr', rfl⟩ := htr
    exact ⟨s', htr', rfl⟩
  · intro s' htr
    exact ⟨vmStateToConfig s', (vmGraph_tr_from_expected_iff s a (vmStateToConfig s')).mpr
      ⟨s', htr, rfl⟩, rfl⟩

/-- Explicit equivalence between the reachable configurations of `VM` and the 7 states of Figure 2.
-/
noncomputable def vmReachableEquiv :
    { c // vmGraph.toLTS.CanReach vmGraph.initConfig c } ≃ VMExpectedState :=
  (Equiv.ofBijective
    (fun s : VMExpectedState =>
      (⟨vmStateToConfig s, (vmGraph_canReach_iff _).mpr ⟨s, rfl⟩⟩ :
        { c // vmGraph.toLTS.CanReach vmGraph.initConfig c }))
    ⟨fun _ _ h => vmStateToConfig_injective (congrArg Subtype.val h),
      fun ⟨c, hc⟩ => by
        obtain ⟨s, rfl⟩ := (vmGraph_canReach_iff c).mp hc
        exact ⟨s, rfl⟩⟩).symm

/-- The reachable LTS of `VM` has exactly 7 states (`main.tex:554`, `fig:vd2`). -/
theorem vmGraph_reachable_card :
    Nat.card { c // vmGraph.toLTS.CanReach vmGraph.initConfig c } = 7 := by
  rw [Nat.card_congr vmReachableEquiv]
  let e : VMExpectedState ≃ Fin 7 :=
    { toFun := fun s => match s with
        | .insertInit => 0
        | .choco => 1
        | .insertAfterChoco => 2
        | .coffee1 => 3
        | .insertAfterCoffee1 => 4
        | .coffee2 => 5
        | .insertAfterCoffee2 => 6
      invFun := fun i => match i.1 with
        | 0 => .insertInit
        | 1 => .choco
        | 2 => .insertAfterChoco
        | 3 => .coffee1
        | 4 => .insertAfterCoffee1
        | 5 => .coffee2
        | _ => .insertAfterCoffee2
      left_inv := by intro s; cases s <;> rfl
      right_inv := by
        intro ⟨i, hi⟩
        interval_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-- The reachable LTS of `VM` has exactly 6 transitions (`fig:vd2`, `main.tex:556-599`). -/
theorem vmGraph_reachable_transitions_card :
    Nat.card { t : Config VMState VMEdge × VMAction × Config VMState VMEdge //
      vmGraph.toLTS.CanReach vmGraph.initConfig t.1 ∧ vmGraph.toLTS.Tr t.1 t.2.1 t.2.2 } = 6 := by
  let enc : Fin 6 →
      { t : Config VMState VMEdge × VMAction × Config VMState VMEdge //
        vmGraph.toLTS.CanReach vmGraph.initConfig t.1 ∧ vmGraph.toLTS.Tr t.1 t.2.1 t.2.2 }
    | ⟨0, _⟩ => ⟨(vmStateToConfig .insertInit, .oneEuro, vmStateToConfig .choco),
        (vmGraph_canReach_iff _).mpr ⟨.insertInit, rfl⟩,
        (vmGraph_tr_from_expected_iff _ _ _).mpr ⟨.choco, VMExpectedTr.oneEuro, rfl⟩⟩
    | ⟨1, _⟩ => ⟨(vmStateToConfig .choco, .getChocolate, vmStateToConfig .insertAfterChoco),
        (vmGraph_canReach_iff _).mpr ⟨.choco, rfl⟩,
        (vmGraph_tr_from_expected_iff _ _ _).mpr ⟨.insertAfterChoco, VMExpectedTr.getChoco, rfl⟩⟩
    | ⟨2, _⟩ => ⟨(vmStateToConfig .insertInit, .halfEuro, vmStateToConfig .coffee1),
        (vmGraph_canReach_iff _).mpr ⟨.insertInit, rfl⟩,
        (vmGraph_tr_from_expected_iff _ _ _).mpr ⟨.coffee1, VMExpectedTr.halfEuro1, rfl⟩⟩
    | ⟨3, _⟩ => ⟨(vmStateToConfig .coffee1, .getCoffee, vmStateToConfig .insertAfterCoffee1),
        (vmGraph_canReach_iff _).mpr ⟨.coffee1, rfl⟩,
        (vmGraph_tr_from_expected_iff _ _ _).mpr
          ⟨.insertAfterCoffee1, VMExpectedTr.getCoffee1, rfl⟩⟩
    | ⟨4, _⟩ => ⟨(vmStateToConfig .insertAfterCoffee1, .halfEuro, vmStateToConfig .coffee2),
        (vmGraph_canReach_iff _).mpr ⟨.insertAfterCoffee1, rfl⟩,
        (vmGraph_tr_from_expected_iff _ _ _).mpr ⟨.coffee2, VMExpectedTr.halfEuro2, rfl⟩⟩
    | ⟨5, _⟩ => ⟨(vmStateToConfig .coffee2, .getCoffee, vmStateToConfig .insertAfterCoffee2),
        (vmGraph_canReach_iff _).mpr ⟨.coffee2, rfl⟩,
        (vmGraph_tr_from_expected_iff _ _ _).mpr
          ⟨.insertAfterCoffee2, VMExpectedTr.getCoffee2, rfl⟩⟩
  have hbij : Function.Bijective enc := by
    constructor
    · intro ⟨i, hi⟩ ⟨j, hj⟩ h
      have hv := congrArg Subtype.val h
      interval_cases i <;> interval_cases j <;> try rfl
      all_goals
        dsimp only [enc] at hv
        first
        | exact absurd (congrArg (fun x => x.2.1) hv) (by decide)
        | (have hfst := congrArg Prod.fst hv
           dsimp only at hfst
           exact absurd (vmStateToConfig_injective hfst) (by decide))
    · rintro ⟨⟨c, a, c'⟩, hreach, htr⟩
      obtain ⟨s, rfl⟩ := (vmGraph_canReach_iff c).mp hreach
      obtain ⟨s', hexp, rfl⟩ := (vmGraph_tr_from_expected_iff s a c').mp htr
      cases hexp with
      | oneEuro => exact ⟨⟨0, by decide⟩, rfl⟩
      | getChoco => exact ⟨⟨1, by decide⟩, rfl⟩
      | halfEuro1 => exact ⟨⟨2, by decide⟩, rfl⟩
      | getCoffee1 => exact ⟨⟨3, by decide⟩, rfl⟩
      | halfEuro2 => exact ⟨⟨4, by decide⟩, rfl⟩
      | getCoffee2 => exact ⟨⟨5, by decide⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective enc hbij), Nat.card_fin]

/-- `VM` has reachable deadlocks (specifically `insertAfterChoco` and `insertAfterCoffee2`). -/
theorem vmGraph_hasDeadlock : vmGraph.HasDeadlock := by
  rw [ReactiveGraph.hasDeadlock_iff]
  refine ⟨vmStateToConfig .insertAfterChoco,
    (vmGraph_canReach_iff _).mpr ⟨.insertAfterChoco, rfl⟩, ?_⟩
  rw [ReactiveGraph.isDeadlock_iff]
  intro a c' htr
  rw [vmGraph_tr_from_expected_iff] at htr
  obtain ⟨s', hexp, _⟩ := htr
  cases hexp

/-- The two distinct deadlock configurations of `VM` (`insertAfterChoco` and `insertAfterCoffee2`)
are behaviourally equivalent (strongly bisimilar). -/
theorem vmGraph_deadlocks_behaviourallyEquiv :
    vmGraph.BehaviourallyEquiv
      (vmStateToConfig .insertAfterChoco) (vmStateToConfig .insertAfterCoffee2) := by
  rw [ReactiveGraph.behaviourallyEquiv_iff]
  refine ⟨fun c₁ c₂ =>
      c₁ = vmStateToConfig .insertAfterChoco ∧ c₂ = vmStateToConfig .insertAfterCoffee2,
    ⟨rfl, rfl⟩, ?_⟩
  rintro c₁ c₂ ⟨rfl, rfl⟩ a
  constructor
  · intro c₁' htr
    rw [vmGraph_tr_from_expected_iff] at htr
    obtain ⟨_, hexp, _⟩ := htr
    cases hexp
  · intro c₂' htr
    rw [vmGraph_tr_from_expected_iff] at htr
    obtain ⟨_, hexp, _⟩ := htr
    cases hexp

/-- All three states of `VM` (`Insert`, `Coffee`, `Chocolate`) are reachable. -/
theorem vmGraph_all_states_reachable (w : VMState) : vmGraph.IsReachableState w := by
  cases w with
  | insert => exact vmGraph.initState_isReachable
  | coffee =>
    rw [ReactiveGraph.isReachableState_iff]
    exact ⟨(vmStateToConfig .coffee1).active, (vmGraph_canReach_iff _).mpr ⟨.coffee1, rfl⟩⟩
  | chocolate =>
    rw [ReactiveGraph.isReachableState_iff]
    exact ⟨(vmStateToConfig .choco).active, (vmGraph_canReach_iff _).mpr ⟨.choco, rfl⟩⟩

/-- All nine edges (4 ground edges and 5 hyperedges) of `VM` are reachable (firable). -/
theorem vmGraph_all_edges_reachable (e : VMEdge) : vmGraph.IsReachableEdge e := by
  rw [ReactiveGraph.isReachableEdge_iff]
  cases e with
  | buyChoco =>
    exact ⟨vmStateToConfig .insertInit, .buyChoco, .oneEuro, .chocolate,
      (vmGraph_canReach_iff _).mpr ⟨.insertInit, rfl⟩, by simp [vmStateToConfig], rfl, Or.inl rfl⟩
  | getChoco =>
    exact ⟨vmStateToConfig .choco, .getChoco, .getChocolate, .insert,
      (vmGraph_canReach_iff _).mpr ⟨.choco, rfl⟩, by simp [vmStateToConfig], rfl, Or.inl rfl⟩
  | buyCoffee =>
    exact ⟨vmStateToConfig .insertInit, .buyCoffee, .halfEuro, .coffee,
      (vmGraph_canReach_iff _).mpr ⟨.insertInit, rfl⟩, by simp [vmStateToConfig], rfl, Or.inl rfl⟩
  | getCoffee =>
    exact ⟨vmStateToConfig .coffee1, .getCoffee, .getCoffee, .insert,
      (vmGraph_canReach_iff _).mpr ⟨.coffee1, rfl⟩, by simp [vmStateToConfig], rfl, Or.inl rfl⟩
  | offChocoSelf =>
    exact ⟨vmStateToConfig .insertInit, .buyChoco, .oneEuro, .chocolate,
      (vmGraph_canReach_iff _).mpr ⟨.insertInit, rfl⟩, by simp [vmStateToConfig], rfl,
      Or.inr (by simp [vmGraph_fromStar_eq, vmGraph_fromEdges_eq, vmStateToConfig])⟩
  | offChocoCoffee =>
    exact ⟨vmStateToConfig .insertInit, .buyChoco, .oneEuro, .chocolate,
      (vmGraph_canReach_iff _).mpr ⟨.insertInit, rfl⟩, by simp [vmStateToConfig], rfl,
      Or.inr (by simp [vmGraph_fromStar_eq, vmGraph_fromEdges_eq, vmStateToConfig])⟩
  | offCoffeeChoco =>
    exact ⟨vmStateToConfig .insertInit, .buyCoffee, .halfEuro, .coffee,
      (vmGraph_canReach_iff _).mpr ⟨.insertInit, rfl⟩, by simp [vmStateToConfig], rfl,
      Or.inr (by simp [vmGraph_fromStar_eq, vmGraph_fromEdges_eq, vmStateToConfig])⟩
  | offCoffeeSelf =>
    exact ⟨vmStateToConfig .insertAfterCoffee1, .buyCoffee, .halfEuro, .coffee,
      (vmGraph_canReach_iff _).mpr ⟨.insertAfterCoffee1, rfl⟩, by simp [vmStateToConfig], rfl,
      Or.inr (by simp [vmGraph_fromStar_eq, vmGraph_fromEdges_eq, vmStateToConfig])⟩
  | onCoffeeCounter =>
    exact ⟨vmStateToConfig .insertInit, .buyCoffee, .halfEuro, .coffee,
      (vmGraph_canReach_iff _).mpr ⟨.insertInit, rfl⟩, by simp [vmStateToConfig], rfl,
      Or.inr (by simp [vmGraph_fromStar_eq, vmGraph_fromEdges_eq, vmStateToConfig])⟩

/-- `VM` has no contradictory effects at any edge or active edge set. -/
theorem vmGraph_no_contradictory_effects : ¬ vmGraph.HasReachableContradictoryEffect := by
  rw [ReactiveGraph.hasReachableContradictoryEffect_iff]
  rintro ⟨_, e, _, _, _, _, _, hcon⟩
  rw [ReactiveGraph.hasContradictoryEffectAt_iff] at hcon
  rcases hcon with ⟨x, hxon, hxoff⟩
  rw [vmGraph_on_eq] at hxon
  rcases hxon with ⟨rfl, rfl, _⟩
  simp [vmGraph_off_buyCoffee] at hxoff

/-! ### Intrusive product example `Usr //_{∅, Γ^⊖} VM` (`fig:VM_U`, `main.tex:768-835`) -/

/-- States of the user reactive graph `Usr` (`fig:VM_U`, `main.tex:819-820`). -/
inductive UsrState : Type where
  /-- Initial state `User`. -/
  | user
  /-- Selection state `Select`. -/
  | select
  deriving DecidableEq

/-- Actions of the user reactive graph `Usr` (`fig:VM_U`, `main.tex:824-825`). -/
inductive UsrAction : Type where
  /-- Inserting a coin (`Coin`). -/
  | coin
  /-- Retrieving the product (`Get product`). -/
  | getProduct
  deriving DecidableEq

/-- Ground edges of `Usr` (`fig:VM_U`, `main.tex:824-825`). -/
inductive UsrEdge : Type where
  /-- `⟨User, Coin, Select⟩`. -/
  | coin
  /-- `⟨Select, Get product, User⟩` (arrow orientation in `fig:VM_U`, `main.tex:825`). -/
  | getProduct
  deriving DecidableEq

/-- Detail map for `Usr` embedded in the joint action alphabet `UsrAction ⊕ VMAction`. -/
def usrDetail : UsrEdge → (UsrState × (UsrAction ⊕ VMAction) × UsrState) ⊕ (UsrEdge × UsrEdge)
  | .coin => Sum.inl (.user, Sum.inl .coin, .select)
  | .getProduct => Sum.inl (.select, Sum.inl .getProduct, .user)

/-- The user reactive graph `Usr` (`fig:VM_U`, `main.tex:819-826`). -/
def usrGraph : ReactiveGraph UsrState (UsrAction ⊕ VMAction) UsrEdge where
  groundEdges :=
    { (.user, Sum.inl .coin, .select), (.select, Sum.inl .getProduct, .user) }
  onEdges := ∅
  offEdges := ∅
  detail := usrDetail
  detail_injective := by
    intro e₁ e₂ h
    cases e₁ <;> cases e₂ <;> simp_all [usrDetail]
  detail_mem := by
    intro e
    cases e <;> simp [usrDetail]
  initState := .user
  initActive := Set.univ

/-- Detail map for `VM` embedded in the joint action alphabet `UsrAction ⊕ VMAction`. -/
def vmDetailInProd :
    VMEdge → (VMState × (UsrAction ⊕ VMAction) × VMState) ⊕ (VMEdge × VMEdge)
  | .buyChoco => Sum.inl (.insert, Sum.inr .oneEuro, .chocolate)
  | .getChoco => Sum.inl (.chocolate, Sum.inr .getChocolate, .insert)
  | .buyCoffee => Sum.inl (.insert, Sum.inr .halfEuro, .coffee)
  | .getCoffee => Sum.inl (.coffee, Sum.inr .getCoffee, .insert)
  | .offChocoSelf => Sum.inr (.buyChoco, .buyChoco)
  | .offChocoCoffee => Sum.inr (.buyChoco, .buyCoffee)
  | .offCoffeeChoco => Sum.inr (.buyCoffee, .buyChoco)
  | .offCoffeeSelf => Sum.inr (.buyCoffee, .buyCoffee)
  | .onCoffeeCounter => Sum.inr (.buyCoffee, .offCoffeeSelf)

/-- The vending machine `VM` embedded into the joint action alphabet `UsrAction ⊕ VMAction`. -/
def vmGraphInProd : ReactiveGraph VMState (UsrAction ⊕ VMAction) VMEdge where
  groundEdges :=
    { (.insert, Sum.inr .oneEuro, .chocolate), (.chocolate, Sum.inr .getChocolate, .insert),
      (.insert, Sum.inr .halfEuro, .coffee), (.coffee, Sum.inr .getCoffee, .insert) }
  onEdges := vmGraph.onEdges
  offEdges := vmGraph.offEdges
  detail := vmDetailInProd
  detail_injective := by
    intro e₁ e₂ h
    cases e₁ <;> cases e₂ <;> simp_all [vmDetailInProd]
  detail_mem := by
    intro e
    cases e <;> simp [vmDetailInProd, vmGraph]
  initState := .insert
  initActive := Set.univ \ {.offCoffeeSelf}

/-- Intrusive edge specification for `Usr //_{∅, Γ^⊖} VM` (`fig:VM_U`, `main.tex:769-772, 827`):
firing `0.5€` in `VM` deactivates `Get product` in `Usr`. -/
def usrVmIntrusive : IntrusiveEdges UsrEdge VMEdge where
  onEdges := ∅
  offEdges := { Sum.inr (.buyCoffee, .getProduct) }

/-- In isolation, `Usr` has no deadlocks (both ground edges stay permanently active). -/
theorem usrGraph_no_deadlock : ¬ usrGraph.HasDeadlock := by
  rw [ReactiveGraph.hasDeadlock_iff]
  have hact_inv : usrGraph.toLTS.TrInv (fun c => c.active = Set.univ) := by
    intro c a c' htr hact
    rw [ReactiveGraph.toLTS_tr_iff, ReactiveGraph.step_iff] at htr
    obtain ⟨e, _, _, hupd⟩ := htr
    rw [hupd, hact]
    ext x
    simp [ReactiveGraph.mem_updateActive_iff, ReactiveGraph.mem_off_iff, usrGraph]
  rintro ⟨c, ⟨μs, hmtr⟩, hd⟩
  have hcact : c.active = Set.univ :=
    Cslib.LTS.mtrInv_of_trInv hact_inv usrGraph.initConfig μs c hmtr
      (by simp [ReactiveGraph.initConfig_active, usrGraph])
  rw [ReactiveGraph.isDeadlock_iff_no_active_ground] at hd
  cases hc : c.state with
  | user =>
    exact hd .coin (by simp [hcact]) (Sum.inl .coin) .select (by simp [usrGraph, usrDetail, hc])
  | select =>
    exact hd .getProduct (by simp [hcact]) (Sum.inl .getProduct) .user
      (by simp [usrGraph, usrDetail, hc])

private lemma vmGraphInProd_updateActive_eq (e : VMEdge) (α : Set VMEdge) :
    vmGraphInProd.updateActive e α = vmGraph.updateActive e α := by
  have hhyper : ∀ r h, vmGraphInProd.detail r = Sum.inr h ↔ vmGraph.detail r = Sum.inr h := by
    intro r h
    cases r <;> simp [vmGraphInProd, vmGraph, vmDetailInProd, vmDetail]
  have hfrom : ∀ x, vmGraphInProd.fromEdges x = vmGraph.fromEdges x := by
    intro x
    ext y
    simp only [ReactiveGraph.mem_fromEdges_iff, hhyper]
  have hstar : ∀ x β, vmGraphInProd.fromStar x β = vmGraph.fromStar x β := by
    intro x β
    ext y
    simp only [ReactiveGraph.mem_fromStar_iff]
    constructor
    · intro hy
      induction hy with
      | base hf hm => exact ReactiveGraph.TriggeredFrom.base (by simpa [hfrom] using hf) hm
      | step hf hm _ ih =>
        exact ReactiveGraph.TriggeredFrom.step (by simpa [hfrom] using hf) hm ih
    · intro hy
      induction hy with
      | base hf hm => exact ReactiveGraph.TriggeredFrom.base (by simpa [hfrom] using hf) hm
      | step hf hm _ ih =>
        exact ReactiveGraph.TriggeredFrom.step (by simpa [hfrom] using hf) hm ih
  have hon : vmGraphInProd.on e α = vmGraph.on e α := by
    ext t
    simp only [ReactiveGraph.mem_on_iff, hstar, hhyper]
    rfl
  have hoff : vmGraphInProd.off e α = vmGraph.off e α := by
    ext t
    simp only [ReactiveGraph.mem_off_iff, hstar, hhyper]
    rfl
  ext x
  simp [ReactiveGraph.mem_updateActive_iff, hon, hoff]

/-- The asynchronous intrusive product `Usr //_{∅, Γ^⊖} VM` (`fig:VM_U`, `main.tex:768-835`)
reaches a deadlock configuration (even though `Usr` alone is deadlock-free): executing `0.5€` in
`VM` deactivates `Get product` in `Usr`, so after two coffees and `Coin`, neither component can
move. -/
theorem usrVm_has_deadlock :
    ∃ p,
      (asyncProductLTS usrGraph vmGraphInProd usrVmIntrusive).CanReach
        (initProdConfig usrGraph vmGraphInProd) p ∧
      (asyncProductLTS usrGraph vmGraphInProd usrVmIntrusive).IsTerminal p := by
  obtain ⟨_, _, hu3, hu4, hu5, hu6⟩ := vmGraph_updateActive_cases
  have hcross_coffee : crossUpdate₁ usrVmIntrusive .buyCoffee Set.univ = {.coin} := by
    ext e; cases e <;> simp [mem_crossUpdate₁_iff, usrVmIntrusive, IntrusiveEdges.mem_onFrom₂_iff,
      IntrusiveEdges.mem_offFrom₂_iff]
  have hcross_getCoffee : crossUpdate₁ usrVmIntrusive .getCoffee {.coin} = {.coin} := by
    ext e; cases e <;> simp [mem_crossUpdate₁_iff, usrVmIntrusive, IntrusiveEdges.mem_onFrom₂_iff,
      IntrusiveEdges.mem_offFrom₂_iff]
  have hcross_coffee2 : crossUpdate₁ usrVmIntrusive .buyCoffee {.coin} = {.coin} := by
    ext e; cases e <;> simp [mem_crossUpdate₁_iff, usrVmIntrusive, IntrusiveEdges.mem_onFrom₂_iff,
      IntrusiveEdges.mem_offFrom₂_iff]
  have hcross_coin :
      crossUpdate₂ usrVmIntrusive .coin (Set.univ \ {.buyChoco, .buyCoffee}) =
        Set.univ \ {.buyChoco, .buyCoffee} := by
    ext e; simp [mem_crossUpdate₂_iff, usrVmIntrusive, IntrusiveEdges.mem_onFrom₁_iff,
      IntrusiveEdges.mem_offFrom₁_iff]
  have hupd_coin : usrGraph.updateActive .coin {.coin} = {.coin} := by
    ext e; simp [ReactiveGraph.mem_updateActive_iff, ReactiveGraph.mem_on_iff,
      ReactiveGraph.mem_off_iff, usrGraph]
  let lts := asyncProductLTS usrGraph vmGraphInProd usrVmIntrusive
  have hs1 : lts.Tr (initProdConfig usrGraph vmGraphInProd) (Sum.inr .halfEuro)
      ⟨⟨.user, {.coin}⟩, ⟨.coffee, Set.univ \ {.buyChoco}⟩⟩ := by
    have hinit : initProdConfig usrGraph vmGraphInProd =
        ⟨⟨.user, Set.univ⟩, ⟨.insert, Set.univ \ {.offCoffeeSelf}⟩⟩ := by
      apply ProdConfig.ext
      · rw [initProdConfig_fst]
        exact Config.ext (ReactiveGraph.initConfig_state _) (ReactiveGraph.initConfig_active _)
      · rw [initProdConfig_snd]
        exact Config.ext (ReactiveGraph.initConfig_state _) (ReactiveGraph.initConfig_active _)
    rw [hinit]
    have h := AsyncStep.right (M₁ := usrGraph) (M₂ := vmGraphInProd) (Γ := usrVmIntrusive)
      (c₁ := ⟨.user, Set.univ⟩) (c₂ := ⟨.insert, Set.univ \ {.offCoffeeSelf}⟩) (e₂ := .buyCoffee)
      (a := Sum.inr .halfEuro) (w₂' := .coffee) (by simp) rfl
    simpa [lts, hcross_coffee, vmGraphInProd_updateActive_eq, hu3] using h
  have hs2 : lts.Tr ⟨⟨.user, {.coin}⟩, ⟨.coffee, Set.univ \ {.buyChoco}⟩⟩ (Sum.inr .getCoffee)
      ⟨⟨.user, {.coin}⟩, ⟨.insert, Set.univ \ {.buyChoco}⟩⟩ := by
    have h := AsyncStep.right (M₁ := usrGraph) (M₂ := vmGraphInProd) (Γ := usrVmIntrusive)
      (c₁ := ⟨.user, {.coin}⟩) (c₂ := ⟨.coffee, Set.univ \ {.buyChoco}⟩) (e₂ := .getCoffee)
      (a := Sum.inr .getCoffee) (w₂' := .insert) (by simp) rfl
    simpa [lts, hcross_getCoffee, vmGraphInProd_updateActive_eq, hu4] using h
  have hs3 : lts.Tr ⟨⟨.user, {.coin}⟩, ⟨.insert, Set.univ \ {.buyChoco}⟩⟩ (Sum.inr .halfEuro)
      ⟨⟨.user, {.coin}⟩, ⟨.coffee, Set.univ \ {.buyChoco, .buyCoffee}⟩⟩ := by
    have h := AsyncStep.right (M₁ := usrGraph) (M₂ := vmGraphInProd) (Γ := usrVmIntrusive)
      (c₁ := ⟨.user, {.coin}⟩) (c₂ := ⟨.insert, Set.univ \ {.buyChoco}⟩) (e₂ := .buyCoffee)
      (a := Sum.inr .halfEuro) (w₂' := .coffee) (by simp) rfl
    simpa [lts, hcross_coffee2, vmGraphInProd_updateActive_eq, hu5] using h
  have hs4 : lts.Tr ⟨⟨.user, {.coin}⟩, ⟨.coffee, Set.univ \ {.buyChoco, .buyCoffee}⟩⟩
      (Sum.inr .getCoffee)
      ⟨⟨.user, {.coin}⟩, ⟨.insert, Set.univ \ {.buyChoco, .buyCoffee}⟩⟩ := by
    have h := AsyncStep.right (M₁ := usrGraph) (M₂ := vmGraphInProd) (Γ := usrVmIntrusive)
      (c₁ := ⟨.user, {.coin}⟩) (c₂ := ⟨.coffee, Set.univ \ {.buyChoco, .buyCoffee}⟩)
      (e₂ := .getCoffee) (a := Sum.inr .getCoffee) (w₂' := .insert) (by simp) rfl
    simpa [lts, hcross_getCoffee, vmGraphInProd_updateActive_eq, hu6] using h
  have hs5 : lts.Tr ⟨⟨.user, {.coin}⟩, ⟨.insert, Set.univ \ {.buyChoco, .buyCoffee}⟩⟩
      (Sum.inl .coin)
      ⟨⟨.select, {.coin}⟩, ⟨.insert, Set.univ \ {.buyChoco, .buyCoffee}⟩⟩ := by
    have h := AsyncStep.left (M₁ := usrGraph) (M₂ := vmGraphInProd) (Γ := usrVmIntrusive)
      (c₁ := ⟨.user, {.coin}⟩) (c₂ := ⟨.insert, Set.univ \ {.buyChoco, .buyCoffee}⟩)
      (e₁ := .coin) (a := Sum.inl .coin) (w₁' := .select) (by simp) rfl
    simpa [lts, hupd_coin, hcross_coin] using h
  refine ⟨⟨⟨.select, {.coin}⟩, ⟨.insert, Set.univ \ {.buyChoco, .buyCoffee}⟩⟩, ?_, ?_⟩
  · exact ⟨[Sum.inr .halfEuro, Sum.inr .getCoffee, Sum.inr .halfEuro, Sum.inr .getCoffee,
        Sum.inl .coin],
      Cslib.LTS.MTr.stepL hs1 (Cslib.LTS.MTr.stepL hs2 (Cslib.LTS.MTr.stepL hs3
        (Cslib.LTS.MTr.stepL hs4 (Cslib.LTS.MTr.single lts hs5))))⟩
  · intro a p' htr
    rw [asyncProductLTS_tr_iff] at htr
    cases htr with
    | @left _ _ _ _ e₁ hact hdet =>
      cases e₁ <;> simp [usrGraph, usrDetail] at hact hdet
    | @right _ _ _ _ e₂ hact hdet =>
      cases e₂ <;> simp [vmGraphInProd, vmDetailInProd] at hact hdet

/-! ### Exponential LTS state-space blowup (`main.tex:553`, Gabbay Prop. 8.8) -/

/-- A 1-state reactive graph with `n` actions and `2n` edges (`n` ground self-loops and `n`
self-deactivating hyperedges, all initially active) whose induced LTS has `2 ^ n` reachable
configurations (`main.tex:553`). -/
def expBlowupGraph (n : ℕ) : ReactiveGraph Unit (Fin n) (Fin n ⊕ Fin n) where
  groundEdges := Set.range (fun i : Fin n => ((), i, ()))
  onEdges := ∅
  offEdges := Set.range (fun i : Fin n => (Sum.inl i, Sum.inl i))
  detail := fun e => match e with
    | Sum.inl i => Sum.inl ((), i, ())
    | Sum.inr i => Sum.inr (Sum.inl i, Sum.inl i)
  detail_injective := by
    intro e₁ e₂ h
    cases e₁ <;> cases e₂ <;> simp_all
  detail_mem := by
    intro e
    cases e with
    | inl i => exact ⟨i, rfl⟩
    | inr i => exact Or.inr ⟨i, rfl⟩
  initState := ()
  initActive := Set.univ

private lemma expBlowupGraph_fromEdges (n : ℕ) (e : Fin n ⊕ Fin n) :
    (expBlowupGraph n).fromEdges e =
      match e with
      | Sum.inl i => {Sum.inr i}
      | Sum.inr _ => ∅ := by
  ext x
  cases e <;> cases x <;>
    simp [ReactiveGraph.mem_fromEdges_iff, expBlowupGraph]

private lemma expBlowupGraph_updateActive (n : ℕ) (i : Fin n) (α : Set (Fin n ⊕ Fin n))
    (hhyper : ∀ j : Fin n, Sum.inr j ∈ α) :
    (expBlowupGraph n).updateActive (Sum.inl i) α = α \ {Sum.inl i} := by
  have hstar : (expBlowupGraph n).fromStar (Sum.inl i) α = {Sum.inr i} := by
    rw [ReactiveGraph.fromStar_eq_fromEdges_inter_of_no_chain]
    · ext x
      simp [expBlowupGraph_fromEdges, hhyper i]
    · intro r hr
      rw [expBlowupGraph_fromEdges] at hr
      rw [Set.mem_singleton_iff] at hr
      subst hr
      exact expBlowupGraph_fromEdges n (Sum.inr i)
  have hon : (expBlowupGraph n).on (Sum.inl i) α = ∅ := by
    ext x
    simp [ReactiveGraph.mem_on_iff, expBlowupGraph]
  have hoff : (expBlowupGraph n).off (Sum.inl i) α = {Sum.inl i} := by
    ext x
    simp only [ReactiveGraph.mem_off_iff, hstar, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, rfl, eₛ, hdet, _⟩
      simp only [expBlowupGraph, Sum.inr.injEq, Prod.mk.injEq] at hdet
      exact hdet.2.symm
    · rintro rfl
      exact ⟨Sum.inr i, rfl, Sum.inl i, rfl, ⟨i, rfl⟩⟩
  ext x
  simp [ReactiveGraph.mem_updateActive_iff, hon, hoff]

/-- The reachable configurations of `expBlowupGraph n` are precisely those keeping all `n`
deactivating hyperedges active and any arbitrary subset of the `n` ground edges active. -/
theorem expBlowupGraph_canReach_iff (n : ℕ) (c : Config Unit (Fin n ⊕ Fin n)) :
    (expBlowupGraph n).toLTS.CanReach (expBlowupGraph n).initConfig c ↔
      ∀ j : Fin n, Sum.inr j ∈ c.active := by
  constructor
  · rintro ⟨μs, hmtr⟩
    have hinv :
        (expBlowupGraph n).toLTS.TrInv (fun cfg => ∀ j : Fin n, Sum.inr j ∈ cfg.active) := by
      intro cfg a cfg' htr hhyper
      rw [ReactiveGraph.toLTS_tr_iff, ReactiveGraph.step_iff] at htr
      obtain ⟨e, _, hdet, hupd⟩ := htr
      cases e with
      | inl i =>
        rw [hupd, expBlowupGraph_updateActive n i cfg.active hhyper]
        intro j
        exact ⟨hhyper j, by simp⟩
      | inr i => simp [expBlowupGraph] at hdet
    exact Cslib.LTS.mtrInv_of_trInv hinv (expBlowupGraph n).initConfig μs c hmtr
      (fun _ => by simp [ReactiveGraph.initConfig_active, expBlowupGraph])
  · intro hhyper
    classical
    let offSet : Finset (Fin n) := Finset.univ.filter (fun i => Sum.inl i ∉ c.active)
    suffices ∀ (s : Finset (Fin n)),
        (expBlowupGraph n).toLTS.CanReach (expBlowupGraph n).initConfig
          ⟨(), Set.univ \ (Sum.inl '' (s : Set (Fin n)))⟩ by
      have heq : c = ⟨(), Set.univ \ (Sum.inl '' (offSet : Set (Fin n)))⟩ := by
        apply Config.ext
        · rfl
        · ext x
          cases x with
          | inl i => simp [offSet]
          | inr j => simp [hhyper j]
      rw [heq]
      exact this offSet
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (⟨(), Set.univ \ (Sum.inl '' ((∅ : Finset (Fin n)) : Set (Fin n)))⟩ :
          Config Unit (Fin n ⊕ Fin n)) = (expBlowupGraph n).initConfig := by
        apply Config.ext
        · rfl
        · rw [ReactiveGraph.initConfig_active]
          ext x
          simp [expBlowupGraph]
      rw [this]
      exact Cslib.LTS.CanReach.refl _ _
    | @insert i s hi ih =>
      obtain ⟨μs, hmtr⟩ := ih
      have hhyper_s : ∀ j : Fin n,
          Sum.inr j ∈ Set.univ \ (Sum.inl '' (s : Set (Fin n))) := by
        intro j
        simp
      have hstep : (expBlowupGraph n).toLTS.Tr
          ⟨(), Set.univ \ (Sum.inl '' (s : Set (Fin n)))⟩ i
          ⟨(), Set.univ \ (Sum.inl '' ((insert i s : Finset (Fin n)) : Set (Fin n)))⟩ := by
        rw [ReactiveGraph.toLTS_tr_iff, ReactiveGraph.step_iff]
        refine ⟨Sum.inl i, by simp [hi], rfl, ?_⟩
        rw [expBlowupGraph_updateActive n i _ hhyper_s]
        ext x
        cases x with
        | inl k => simp [and_comm]
        | inr j => simp
      exact ⟨μs ++ [i], hmtr.stepR _ hstep⟩

/-- For every `n : ℕ`, the 1-state, `2n`-edge reactive graph `expBlowupGraph n` has exactly `2 ^ n`
reachable configurations in its induced LTS (`main.tex:553`, Gabbay Prop. 8.8). -/
theorem expBlowupGraph_reachable_card (n : ℕ) :
    Nat.card { c // (expBlowupGraph n).toLTS.CanReach (expBlowupGraph n).initConfig c } =
      2 ^ n := by
  classical
  let e : { c // (expBlowupGraph n).toLTS.CanReach (expBlowupGraph n).initConfig c } ≃
      (Fin n → Bool) :=
    { toFun := fun c i => decide (Sum.inl i ∈ c.1.active)
      invFun := fun f =>
        ⟨⟨(), { x | match x with | Sum.inl i => f i = true | Sum.inr _ => True }⟩,
          (expBlowupGraph_canReach_iff n _).mpr (fun _ => trivial)⟩
      left_inv := by
        rintro ⟨c, hc⟩
        apply Subtype.ext
        have hhyper := (expBlowupGraph_canReach_iff n c).mp hc
        apply Config.ext
        · rfl
        · ext x
          cases x with
          | inl i => simp
          | inr j => simp [hhyper j]
      right_inv := by
        intro f
        funext i
        cases h : f i <;> simp [h] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

end Papers.arxiv_2407_14705
