module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Cadilhac, Guillermo A. Pérez,
   "Acacia-Bonsai: A Modern Implementation of Downset-Based LTL Realizability",
   arXiv:2204.06079, https://arxiv.org/abs/2204.06079. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06079.Defs
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Set.Pairwise.Basic

/-!
# Actions, Terminal/Valid/Sufficient IOs and Inputs, and Algorithm 2

Formalizes Sections 3.2, 3.3, 4.4, and 4.5 of Cadilhac and Pérez,
*"Acacia-Bonsai: A Modern Implementation of Downset-Based LTL Realizability"* (`arXiv:2204.06079`):

- The Proposition at `main.tex:399-402` (repaired with explicit purity for inputs and
  satisfiability `≠ ⊥` for terminal-implies-valid), together with concrete counterexamples
  to the unguarded literal wording (`exists_input_not_isTerminalInput`,
  `bot_isTerminalInput_and_not_isValidInput`, `exists_bot_isTerminalIO_and_not_isValidIO`).
- Equivalence of `cpreDown` computed over `iact` (all compatible IOs, `main.tex:244`) versus
  `iactPure` (pure compatible IOs, `main.tex:146`), invariance of `bwdDown` and `cpreDown` on
  terminal IOs/inputs, and invariance of `cpreAll` under sufficient sets of inputs.
- Verification of the concrete running example from Section 3.3 (`main.tex:256-262`).
- Algorithm 2 (`alg:sufficient`, `main.tex:453-474`) for computing a sufficient set of terminal
  IOs, its double application (`main.tex:478`) for computing a sufficient set of terminal inputs,
  and the intertwined on-the-fly action precomputation variant (`main.tex:484-494`).

All proofs in this module use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_06079

/-! ## Proposition (`main.tex:399-402`): Pure ⇒ Terminal, Satisfiable Terminal ⇒ Valid -/

/-- Every pure IO is terminal (`main.tex:399-402`, first part). -/
theorem SymbolicBuchi.isPureIO_isTerminalIO {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {x : IOExpr I O} (hx : IsPureIO x) : A.IsTerminalIO x := by
  rcases isPureIO_iff.mp hx with ⟨w, rfl⟩
  rw [A.isTerminalIO_iff]
  intro y hxy
  have hwy : w ∈ y := compatible_singleton_left.mp hxy
  exact A.ioact_mono (Set.singleton_subset_iff.mpr hwy)

/-- Every pure input is terminal with respect to `iact` (`main.tex:399-402`, repaired with the
purity hypothesis on inputs). -/
theorem SymbolicBuchi.isPureInput_isTerminalInput {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {i : InputExpr I} (hi : IsPureInput i) : A.IsTerminalInput i := by
  rcases isPureInput_iff.mp hi with ⟨α, rfl⟩
  rw [A.isTerminalInput_iff]
  intro j hij a ha
  rcases A.mem_iact_iff.mp ha with ⟨x, hix, rfl⟩
  have hαj : α ∈ j := compatible_singleton_left.mp hij
  refine A.mem_iact_iff.mpr ⟨x, ?_, rfl⟩
  rcases inputCompatibleIO_iff.mp hix with ⟨w, hwx, hwα⟩
  have hw1 : w.1 = α := Set.mem_singleton_iff.mp hwα
  exact inputCompatibleIO_iff.mpr ⟨w, hwx, hw1 ▸ hαj⟩

/-- Every pure input is terminal with respect to `iactPure`. -/
theorem SymbolicBuchi.isPureInput_isTerminalInputPure {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {i : InputExpr I} (hi : IsPureInput i) : A.IsTerminalInputPure i := by
  rcases isPureInput_iff.mp hi with ⟨α, rfl⟩
  rw [A.isTerminalInputPure_iff]
  intro j hij a ha
  rcases A.mem_iactPure_iff.mp ha with ⟨x, hxp, hix, rfl⟩
  have hαj : α ∈ j := compatible_singleton_left.mp hij
  refine A.mem_iactPure_iff.mpr ⟨x, hxp, ?_, rfl⟩
  rcases inputCompatibleIO_iff.mp hix with ⟨w, hwx, hwα⟩
  have hw1 : w.1 = α := Set.mem_singleton_iff.mp hwα
  exact inputCompatibleIO_iff.mpr ⟨w, hwx, hw1 ▸ hαj⟩

/-- Every satisfiable (`x.Nonempty`, i.e., `x ≠ ⊥`) terminal IO is valid
(`main.tex:399-402`, second part). -/
theorem SymbolicBuchi.isTerminalIO_isValidIO {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {x : IOExpr I O} (hne : x.Nonempty) (hterm : A.IsTerminalIO x) :
    A.IsValidIO x := by
  rcases hne with ⟨w, hwx⟩
  rw [A.isValidIO_iff]
  refine ⟨{w}, isPureIO_iff.mpr ⟨w, rfl⟩, ?_⟩
  have hcomp : Compatible x ({w} : IOExpr I O) :=
    compatible_iff.mpr ⟨w, hwx, Set.mem_singleton w⟩
  have hsub₁ : A.ioact x ⊆ A.ioact ({w} : IOExpr I O) := (A.isTerminalIO_iff.mp hterm) {w} hcomp
  have hsub₂ : A.ioact ({w} : IOExpr I O) ⊆ A.ioact x :=
    (A.isTerminalIO_iff.mp (A.isPureIO_isTerminalIO (isPureIO_iff.mpr ⟨w, rfl⟩))) x hcomp.symm
  exact Set.Subset.antisymm hsub₁ hsub₂

/-- Every satisfiable (`i.Nonempty`, i.e., `i ≠ ⊥`) terminal input is valid with respect to `iact`
(`main.tex:399-402`, second part). -/
theorem SymbolicBuchi.isTerminalInput_isValidInput {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {i : InputExpr I} (hne : i.Nonempty) (hterm : A.IsTerminalInput i) :
    A.IsValidInput i := by
  rcases hne with ⟨α, hαi⟩
  rw [A.isValidInput_iff]
  refine ⟨{α}, isPureInput_iff.mpr ⟨α, rfl⟩, ?_⟩
  have hcomp : Compatible i ({α} : InputExpr I) :=
    compatible_iff.mpr ⟨α, hαi, Set.mem_singleton α⟩
  have hsub₁ : A.iact i ⊆ A.iact ({α} : InputExpr I) :=
    (A.isTerminalInput_iff.mp hterm) {α} hcomp
  have hsub₂ : A.iact ({α} : InputExpr I) ⊆ A.iact i :=
    (A.isTerminalInput_iff.mp (A.isPureInput_isTerminalInput (isPureInput_iff.mpr ⟨α, rfl⟩)))
      i hcomp.symm
  exact Set.Subset.antisymm hsub₁ hsub₂

/-- Every satisfiable (`i.Nonempty`, i.e., `i ≠ ⊥`) pure-terminal input is pure-valid. -/
theorem SymbolicBuchi.isTerminalInputPure_isValidInputPure {I O Q : Type*}
    (A : SymbolicBuchi I O Q) {i : InputExpr I} (hne : i.Nonempty)
    (hterm : A.IsTerminalInputPure i) :
    A.IsValidInputPure i := by
  rcases hne with ⟨α, hαi⟩
  rw [A.isValidInputPure_iff]
  refine ⟨{α}, isPureInput_iff.mpr ⟨α, rfl⟩, ?_⟩
  have hcomp : Compatible i ({α} : InputExpr I) :=
    compatible_iff.mpr ⟨α, hαi, Set.mem_singleton α⟩
  have hsub₁ : A.iactPure i ⊆ A.iactPure ({α} : InputExpr I) :=
    (A.isTerminalInputPure_iff.mp hterm) {α} hcomp
  have hsub₂ : A.iactPure ({α} : InputExpr I) ⊆ A.iactPure i :=
    (A.isTerminalInputPure_iff.mp
      (A.isPureInput_isTerminalInputPure (isPureInput_iff.mpr ⟨α, rfl⟩))) i hcomp.symm
  exact Set.Subset.antisymm hsub₁ hsub₂

/-! ## Counterexamples to the Unguarded Literal Wording of Proposition (`main.tex:399-402`) -/

/-- Counterexample showing that a non-pure input (`⊤`) need not be terminal (for either `iact`
or `iactPure`), demonstrating that `"any input"` in `main.tex:400` requires purity. -/
theorem exists_input_not_isTerminalInput :
    ∃ (A : SymbolicBuchi Unit Empty Bool) (i : InputExpr Unit),
      ¬ A.IsTerminalInput i ∧ ¬ A.IsTerminalInputPure i := by
  let lblT : IOExpr Unit Empty := {w | w.1 () = true}
  let lblF : IOExpr Unit Empty := {w | w.1 () = false}
  let A : SymbolicBuchi Unit Empty Bool :=
    { init := false
      transitions := {(false, lblT, true), (true, lblF, false)}
      buchi := {true} }
  let j : InputExpr Unit := {fun _ ↦ false}
  let wT : IOVal Unit Empty := (fun _ ↦ true, Empty.elim)
  have hcomp : Compatible (Set.univ : InputExpr Unit) j :=
    compatible_iff.mpr ⟨fun _ ↦ false, Set.mem_univ _, Set.mem_singleton _⟩
  have hnot_in : (true, false) ∉ A.ioact ({wT} : IOExpr Unit Empty) := by
    intro hmem
    rcases A.mem_ioact_iff.mp hmem with ⟨y, hy, hc⟩
    rcases compatible_iff.mp hc with ⟨w, hwx, hwy⟩
    have hw : w = wT := Set.mem_singleton_iff.mp hwx
    subst hw
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hy
    rcases hy with ⟨h1, _, _⟩ | ⟨_, hy, _⟩
    · exact Bool.false_ne_true h1.symm
    · subst hy
      exact Bool.false_ne_true hwy.symm
  have hall_in : ∀ x : IOExpr Unit Empty, InputCompatibleIO j x → (true, false) ∈ A.ioact x := by
    intro x hjx
    rcases inputCompatibleIO_iff.mp hjx with ⟨w, hwx, hwj⟩
    have hw1 : w.1 = fun _ ↦ false := Set.mem_singleton_iff.mp hwj
    refine A.mem_ioact_iff.mpr
      ⟨lblF, Set.mem_insert_of_mem _ (Set.mem_singleton _), compatible_iff.mpr ⟨w, hwx, ?_⟩⟩
    exact congrFun hw1 ()
  refine ⟨A, Set.univ, ?_, ?_⟩
  · intro hterm
    have hmem : A.ioact ({wT} : IOExpr Unit Empty) ∈ A.iact (Set.univ : InputExpr Unit) :=
      A.mem_iact_iff.mpr ⟨{wT}, inputCompatibleIO_singleton.mpr (Set.mem_univ _), rfl⟩
    have hmemj := (A.isTerminalInput_iff.mp hterm) j hcomp hmem
    rcases A.mem_iact_iff.mp hmemj with ⟨x, hjx, heq⟩
    have htf : (true, false) ∈ A.ioact x := hall_in x hjx
    rw [← heq] at htf
    exact hnot_in htf
  · intro hterm
    have hmem : A.ioact ({wT} : IOExpr Unit Empty) ∈ A.iactPure (Set.univ : InputExpr Unit) :=
      A.mem_iactPure_iff.mpr
        ⟨{wT}, isPureIO_iff.mpr ⟨wT, rfl⟩, inputCompatibleIO_singleton.mpr (Set.mem_univ _), rfl⟩
    have hmemj := (A.isTerminalInputPure_iff.mp hterm) j hcomp hmem
    rcases A.mem_iactPure_iff.mp hmemj with ⟨x, _, hjx, heq⟩
    have htf : (true, false) ∈ A.ioact x := hall_in x hjx
    rw [← heq] at htf
    exact hnot_in htf

/-- For every automaton `A`, the unsatisfiable input `⊥` (`∅`, explicitly listed as an input in
`main.tex:112`) is vacuously terminal yet never valid (for both `iact` and `iactPure`). -/
theorem SymbolicBuchi.bot_isTerminalInput_and_not_isValidInput {I O Q : Type*}
    (A : SymbolicBuchi I O Q) :
    A.IsTerminalInput ⊥ ∧ A.IsTerminalInputPure ⊥ ∧
      ¬ A.IsValidInput ⊥ ∧ ¬ A.IsValidInputPure ⊥ := by
  have hbot_term : A.IsTerminalInput ⊥ := by
    rw [A.isTerminalInput_iff]
    intro j hc
    rcases compatible_iff.mp hc with ⟨α, hα, _⟩
    exact hα.elim
  have hbot_termP : A.IsTerminalInputPure ⊥ := by
    rw [A.isTerminalInputPure_iff]
    intro j hc
    rcases compatible_iff.mp hc with ⟨α, hα, _⟩
    exact hα.elim
  have hiact_bot : A.iact ⊥ = ∅ := by
    ext a
    simp only [A.mem_iact_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hix, _⟩
    rcases inputCompatibleIO_iff.mp hix with ⟨_, _, hα⟩
    exact hα
  have hiactP_bot : A.iactPure ⊥ = ∅ := by
    ext a
    simp only [A.mem_iactPure_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, _, hix, _⟩
    rcases inputCompatibleIO_iff.mp hix with ⟨_, _, hα⟩
    exact hα
  refine ⟨hbot_term, hbot_termP, ?_, ?_⟩
  · intro hval
    rcases A.isValidInput_iff.mp hval with ⟨j, hj, heq⟩
    rcases isPureInput_iff.mp hj with ⟨α, rfl⟩
    let w : IOVal I O := (α, fun _ ↦ false)
    have hmem : A.ioact ({w} : IOExpr I O) ∈ A.iact ({α} : InputExpr I) :=
      A.mem_iact_iff.mpr ⟨{w}, inputCompatibleIO_singleton.mpr (Set.mem_singleton α), rfl⟩
    rw [← heq, hiact_bot] at hmem
    exact hmem
  · intro hval
    rcases A.isValidInputPure_iff.mp hval with ⟨j, hj, heq⟩
    rcases isPureInput_iff.mp hj with ⟨α, rfl⟩
    let w : IOVal I O := (α, fun _ ↦ false)
    have hmem : A.ioact ({w} : IOExpr I O) ∈ A.iactPure ({α} : InputExpr I) :=
      A.mem_iactPure_iff.mpr
        ⟨{w}, isPureIO_iff.mpr ⟨w, rfl⟩, inputCompatibleIO_singleton.mpr (Set.mem_singleton α), rfl⟩
    rw [← heq, hiactP_bot] at hmem
    exact hmem

/-- Counterexample showing that the unsatisfiable IO `⊥` is vacuously terminal yet need not be
valid (`main.tex:400-401`). -/
theorem exists_bot_isTerminalIO_and_not_isValidIO :
    ∃ (A : SymbolicBuchi Unit Unit Unit),
      A.IsTerminalIO ⊥ ∧ ¬ A.IsValidIO ⊥ := by
  let A : SymbolicBuchi Unit Unit Unit :=
    { init := ()
      transitions := {((), Set.univ, ())}
      buchi := {()} }
  refine ⟨A, ?_, ?_⟩
  · rw [A.isTerminalIO_iff]
    intro y hc
    rcases compatible_iff.mp hc with ⟨w, hw, _⟩
    exact hw.elim
  · intro hval
    rcases A.isValidIO_iff.mp hval with ⟨y, hy, heq⟩
    rcases isPureIO_iff.mp hy with ⟨w, rfl⟩
    have hmem : ((), ()) ∈ A.ioact ({w} : IOExpr Unit Unit) :=
      A.mem_ioact_iff.mpr
        ⟨Set.univ, Set.mem_singleton _, compatible_singleton_left.mpr (Set.mem_univ w)⟩
    rw [← heq] at hmem
    rcases A.mem_ioact_iff.mp hmem with ⟨_, _, hc⟩
    rcases compatible_iff.mp hc with ⟨_, hbot, _⟩
    exact hbot

/-! ## Action Invariance and Equivalence of `iact` and `iactPure` on Downsets -/

/-- On downsets, computing `cpre` over all compatible IOs (`iact`, `main.tex:244`) yields the
exact same downset as computing `cpre` over pure compatible IOs (`iactPure`, `main.tex:146`). -/
theorem SymbolicBuchi.cpreDown_eq_cpreDownAction_iact {I O Q : Type*}
    (A : SymbolicBuchi I O Q) {k : ℕ} (i : InputExpr I) (S : LowerSet (Vec Q k)) :
    A.cpreDown i S = A.cpreDownAction (A.iact i) S := by
  apply le_antisymm
  · intro u hu
    rcases A.mem_cpreDown_iff.mp hu with ⟨huS, x, _, hix, v, hvS, huv⟩
    rw [A.bwdVec_eq_bwdAction] at huv
    exact A.mem_cpreDownAction_iff.mpr
      ⟨huS, A.ioact x, A.mem_iact_iff.mpr ⟨x, hix, rfl⟩, v, hvS, huv⟩
  · intro u hu
    rcases A.mem_cpreDownAction_iff.mp hu with ⟨huS, a, ha, v, hvS, huv⟩
    rcases A.mem_iact_iff.mp ha with ⟨x, hix, rfl⟩
    rcases inputCompatibleIO_iff.mp hix with ⟨w, hwx, hwi⟩
    have hsub : A.ioact ({w} : IOExpr I O) ⊆ A.ioact x :=
      A.ioact_mono (Set.singleton_subset_iff.mpr hwx)
    refine A.mem_cpreDown_iff.mpr ⟨huS, {w}, isPureIO_iff.mpr ⟨w, rfl⟩,
      inputCompatibleIO_singleton.mpr hwi, v, hvS, ?_⟩
    rw [A.bwdVec_eq_bwdAction]
    exact le_trans huv (A.bwdAction_anti_action v hsub)

/-- `cpreDown i S` depends only on `A.iact i` (`main.tex:246-247, 313-317`). -/
theorem SymbolicBuchi.cpreDown_eq_of_iact_eq {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {i j : InputExpr I} (h : A.iact i = A.iact j) (S : LowerSet (Vec Q k)) :
    A.cpreDown i S = A.cpreDown j S := by
  rw [A.cpreDown_eq_cpreDownAction_iact i S, A.cpreDown_eq_cpreDownAction_iact j S, h]

/-- `cpreDown i S` depends only on `A.iactPure i`. -/
theorem SymbolicBuchi.cpreDown_eq_of_iactPure_eq {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {i j : InputExpr I} (h : A.iactPure i = A.iactPure j) (S : LowerSet (Vec Q k)) :
    A.cpreDown i S = A.cpreDown j S := by
  rw [A.cpreDown_eq_cpreDownAction_iactPure, A.cpreDown_eq_cpreDownAction_iactPure, h]

/-- A terminal IO has the exact same IO-action as every compatible pure IO. -/
theorem SymbolicBuchi.ioact_eq_of_isTerminalIO {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {x y : IOExpr I O} (hx : A.IsTerminalIO x) (hy : IsPureIO y) (hxy : Compatible x y) :
    A.ioact x = A.ioact y :=
  Set.Subset.antisymm ((A.isTerminalIO_iff.mp hx) y hxy)
    ((A.isTerminalIO_iff.mp (A.isPureIO_isTerminalIO hy)) x hxy.symm)

/-- A terminal IO yields the exact same `bwdDown` image as every compatible pure IO. -/
theorem SymbolicBuchi.bwdDown_eq_of_isTerminalIO {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {x y : IOExpr I O} (hx : A.IsTerminalIO x) (hy : IsPureIO y)
    (hxy : Compatible x y) (S : LowerSet (Vec Q k)) :
    A.bwdDown S x = A.bwdDown S y := by
  rw [A.bwdDown_eq_bwdDownAction, A.bwdDown_eq_bwdDownAction,
    A.ioact_eq_of_isTerminalIO hx hy hxy]

/-- A terminal input yields the exact same `cpreDown` operator as every compatible pure input. -/
theorem SymbolicBuchi.cpreDown_eq_of_isTerminalInput {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k : ℕ} {i j : InputExpr I} (hi : A.IsTerminalInput i) (hj : IsPureInput j)
    (hij : Compatible i j) (S : LowerSet (Vec Q k)) :
    A.cpreDown i S = A.cpreDown j S :=
  A.cpreDown_eq_of_iact_eq
    (Set.Subset.antisymm ((A.isTerminalInput_iff.mp hi) j hij)
      ((A.isTerminalInput_iff.mp (A.isPureInput_isTerminalInput hj)) i hij.symm)) S

/-- A pure-terminal input yields the exact same `cpreDown` operator as every compatible pure
input. -/
theorem SymbolicBuchi.cpreDown_eq_of_isTerminalInputPure {I O Q : Type*}
    (A : SymbolicBuchi I O Q) {k : ℕ} {i j : InputExpr I} (hi : A.IsTerminalInputPure i)
    (hj : IsPureInput j) (hij : Compatible i j) (S : LowerSet (Vec Q k)) :
    A.cpreDown i S = A.cpreDown j S :=
  A.cpreDown_eq_of_iactPure_eq
    (Set.Subset.antisymm ((A.isTerminalInputPure_iff.mp hi) j hij)
      ((A.isTerminalInputPure_iff.mp (A.isPureInput_isTerminalInputPure hj)) i hij.symm)) S

/-- Any sufficient set of valid inputs induces the exact same simultaneous controllable
predecessor `cpreAll` as the set of all pure inputs (`main.tex:266-270, 296-303`). -/
theorem SymbolicBuchi.cpreAll_eq_iInf_of_isSufficientInputs {I O Q : Type*}
    (A : SymbolicBuchi I O Q) {k : ℕ} {E : Set (InputExpr I)}
    (hE : A.IsSufficientInputs E) (S : LowerSet (Vec Q k)) :
    A.cpreAll k S = ⨅ i ∈ E, A.cpreDown i S := by
  rcases A.isSufficientInputs_iff.mp hE with ⟨hvalid, hsurj⟩
  rw [A.cpreAll_apply]
  apply le_antisymm
  · refine le_iInf₂ fun i hiE ↦ ?_
    rcases A.isValidInput_iff.mp (hvalid i hiE) with ⟨j, hjp, heq⟩
    rw [A.cpreDown_eq_of_iact_eq heq S]
    exact iInf₂_le j hjp
  · refine le_iInf₂ fun j hjp ↦ ?_
    have hmem : A.iact j ∈ A.iact '' E := by
      rw [hsurj]
      exact ⟨j, hjp, rfl⟩
    rcases hmem with ⟨i, hiE, heq⟩
    rw [← A.cpreDown_eq_of_iact_eq heq S]
    exact iInf₂_le i hiE

/-- Pure-IO variant: any pure-sufficient set of inputs induces the exact same `cpreAll`. -/
theorem SymbolicBuchi.cpreAll_eq_iInf_of_isSufficientInputsPure {I O Q : Type*}
    (A : SymbolicBuchi I O Q) {k : ℕ} {E : Set (InputExpr I)}
    (hE : A.IsSufficientInputsPure E) (S : LowerSet (Vec Q k)) :
    A.cpreAll k S = ⨅ i ∈ E, A.cpreDown i S := by
  rcases A.isSufficientInputsPure_iff.mp hE with ⟨hvalid, hsurj⟩
  rw [A.cpreAll_apply]
  apply le_antisymm
  · refine le_iInf₂ fun i hiE ↦ ?_
    rcases A.isValidInputPure_iff.mp (hvalid i hiE) with ⟨j, hjp, heq⟩
    rw [A.cpreDown_eq_of_iactPure_eq heq S]
    exact iInf₂_le j hjp
  · refine le_iInf₂ fun j hjp ↦ ?_
    have hmem : A.iactPure j ∈ A.iactPure '' E := by
      rw [hsurj]
      exact ⟨j, hjp, rfl⟩
    rcases hmem with ⟨i, hiE, heq⟩
    rw [← A.cpreDown_eq_of_iactPure_eq heq S]
    exact iInf₂_le i hiE

/-! ## Concrete Running Example from Section 3.3 (`main.tex:256-262`) -/

/-- Verification of the Section 3.3 running example (`main.tex:256-262`): with `I = {i}` and
`O = {o₁, o₂}` and transitions labeled `i ∧ o₁` and `i ∧ ¬o₁`, the pure IOs `i ∧ o₁ ∧ o₂` and
`i ∧ o₁ ∧ ¬o₂` have equal IO-actions, `i ∧ o₁` is terminal and valid, while `i ∧ o₂` is
not valid. -/
theorem section3_3_running_example :
    ∃ (A : SymbolicBuchi Unit Bool (Fin 3)),
      let io_i_o1 : IOExpr Unit Bool := {w | w.1 () = true ∧ w.2 false = true}
      let io_i_o2 : IOExpr Unit Bool := {w | w.1 () = true ∧ w.2 true = true}
      let pure1 : IOExpr Unit Bool :=
        {(fun _ ↦ true, fun b ↦ if b then true else true)}
      let pure2 : IOExpr Unit Bool :=
        {(fun _ ↦ true, fun b ↦ if b then false else true)}
      A.ioact pure1 = A.ioact pure2 ∧
        A.IsTerminalIO io_i_o1 ∧ A.IsValidIO io_i_o1 ∧ ¬ A.IsValidIO io_i_o2 := by
  let lbl1 : IOExpr Unit Bool := {w | w.1 () = true ∧ w.2 false = true}
  let lbl2 : IOExpr Unit Bool := {w | w.1 () = true ∧ w.2 false = false}
  let A : SymbolicBuchi Unit Bool (Fin 3) :=
    { init := 0
      transitions := {(0, lbl1, 1), (0, lbl2, 2)}
      buchi := {1} }
  have hterm1 : A.IsTerminalIO lbl1 := by
    rw [A.isTerminalIO_iff]
    intro y hc ⟨p, q⟩ hpq
    rcases compatible_iff.mp hc with ⟨w, ⟨hw1, hw2⟩, hwy⟩
    rcases A.mem_ioact_iff.mp hpq with ⟨z, hz, hcomp⟩
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hz
    rcases hz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact A.mem_ioact_iff.mpr ⟨lbl1, Or.inl rfl,
        compatible_iff.mpr ⟨w, hwy, hw1, hw2⟩⟩
    · rcases compatible_iff.mp hcomp with ⟨w', ⟨_, hw'2⟩, ⟨_, hw'2f⟩⟩
      rw [hw'2] at hw'2f
      exact (Bool.false_ne_true hw'2f.symm).elim
  refine ⟨A, ?_, hterm1, A.isTerminalIO_isValidIO ⟨(fun _ ↦ true, fun _ ↦ true), ⟨rfl, rfl⟩⟩ hterm1,
    ?_⟩
  · ext ⟨p, q⟩
    simp only [A.mem_ioact_iff, A, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, compatible_singleton_left, lbl1, lbl2]
    constructor <;> rintro ⟨y, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩, h⟩
    · exact ⟨lbl1, Or.inl ⟨rfl, rfl, rfl⟩, h⟩
    · simp at h
    · exact ⟨lbl1, Or.inl ⟨rfl, rfl, rfl⟩, h⟩
    · simp at h
  · intro hval
    rcases A.isValidIO_iff.mp hval with ⟨y, hy, heq⟩
    rcases isPureIO_iff.mp hy with ⟨w, rfl⟩
    have h01 : (0, 1) ∈ A.ioact ({w | w.1 () = true ∧ w.2 true = true} : IOExpr Unit Bool) :=
      A.mem_ioact_iff.mpr ⟨lbl1, Or.inl rfl,
        compatible_iff.mpr ⟨(fun _ ↦ true, fun _ ↦ true), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    have h02 : (0, 2) ∈ A.ioact ({w | w.1 () = true ∧ w.2 true = true} : IOExpr Unit Bool) :=
      A.mem_ioact_iff.mpr ⟨lbl2, Or.inr rfl,
        compatible_iff.mpr ⟨(fun _ ↦ true, fun b ↦ b), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    rw [heq] at h01 h02
    rcases A.mem_ioact_iff.mp h01 with ⟨z₁, hz₁, hc₁⟩
    rcases A.mem_ioact_iff.mp h02 with ⟨z₂, hz₂, hc₂⟩
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hz₁ hz₂
    have hwT : w.2 false = true := by
      rcases hz₁ with ⟨_, rfl, _⟩ | ⟨_, _, h12⟩
      · exact (compatible_singleton_left.mp hc₁).2
      · exact ((by decide : (1 : Fin 3) ≠ 2) h12).elim
    have hwF : w.2 false = false := by
      rcases hz₂ with ⟨_, _, h21⟩ | ⟨_, rfl, _⟩
      · exact ((by decide : (2 : Fin 3) ≠ 1) h21).elim
      · exact (compatible_singleton_left.mp hc₂).2
    exact Bool.false_ne_true (hwF.symm.trans hwT)

/-! ## Algorithm 2 (`alg:sufficient`, `main.tex:453-474`) & Double Application (`main.tex:478`) -/

/-- One refinement step of Algorithm 2 (`main.tex:461-468`): for each cell `y ∈ P`, if `x ∧ y ≠ ⊥`,
replace `y` by `x ∧ y` and (if `¬x ∧ y ≠ ⊥`) also `¬x ∧ y`; otherwise keep `y`. -/
noncomputable def refinePartitionStep {α : Type*} (x : Set α) (P : List (Set α)) :
    List (Set α) := by
  classical
  exact P.flatMap fun y ↦
    if (x ∩ y).Nonempty then
      if (xᶜ ∩ y).Nonempty then [x ∩ y, xᶜ ∩ y] else [x ∩ y]
    else [y]

/-- Algorithm 2 (`alg:sufficient`, `main.tex:453-474`): iteratively refines `{⊤}` over a list of
labels `labels`. -/
noncomputable def refinePartition {α : Type*} (labels : List (Set α)) : List (Set α) :=
  labels.foldl (fun P x ↦ refinePartitionStep x P) [Set.univ]

private theorem mem_refinePartitionStep {α : Type*} {x : Set α} {P : List (Set α)} {z : Set α} :
    z ∈ refinePartitionStep x P ↔
      ∃ y ∈ P,
        ((x ∩ y).Nonempty ∧ (z = x ∩ y ∨ ((xᶜ ∩ y).Nonempty ∧ z = xᶜ ∩ y))) ∨
        (¬ (x ∩ y).Nonempty ∧ z = y) := by
  classical
  simp only [refinePartitionStep, List.mem_flatMap]
  constructor
  · rintro ⟨y, hyP, hz⟩
    refine ⟨y, hyP, ?_⟩
    by_cases h1 : (x ∩ y).Nonempty
    · simp only [h1, ↓reduceIte] at hz
      by_cases h2 : (xᶜ ∩ y).Nonempty
      · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inl ⟨h1, Or.inl rfl⟩
        · exact Or.inl ⟨h1, Or.inr ⟨h2, rfl⟩⟩
      · simp only [h2, ↓reduceIte, List.mem_singleton] at hz
        exact Or.inl ⟨h1, Or.inl hz⟩
    · simp only [h1, ↓reduceIte, List.mem_singleton] at hz
      exact Or.inr ⟨h1, hz⟩
  · rintro ⟨y, hyP, (⟨h1, rfl | ⟨h2, rfl⟩⟩ | ⟨h1, rfl⟩)⟩
    · refine ⟨y, hyP, ?_⟩
      by_cases h2 : (xᶜ ∩ y).Nonempty <;> simp [h1, h2]
    · exact ⟨y, hyP, by simp [h1, h2]⟩
    · exact ⟨z, hyP, by simp [h1]⟩

private structure PartitionInv {α : Type*}
    (processed : List (Set α)) (P : List (Set α)) : Prop where
  nonempty : ∀ y ∈ P, y.Nonempty
  covers : ∀ w : α, ∃ y ∈ P, w ∈ y
  disjoint : P.Pairwise Disjoint
  homogeneous : ∀ y ∈ P, ∀ x ∈ processed, y ⊆ x ∨ Disjoint y x

private theorem partitionInv_init {α : Type*} [Nonempty α] :
    PartitionInv ([] : List (Set α)) [Set.univ] where
  nonempty := by
    intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact Set.univ_nonempty
  covers w := ⟨Set.univ, List.mem_singleton_self _, Set.mem_univ w⟩
  disjoint := List.pairwise_singleton _ _
  homogeneous _ _ _ hx := (List.not_mem_nil hx).elim

private theorem refinePartitionStep_subset {α : Type*} {x : Set α} {P : List (Set α)} {z : Set α}
    (hz : z ∈ refinePartitionStep x P) :
    ∃ y ∈ P, z ⊆ y := by
  rcases mem_refinePartitionStep.mp hz with ⟨y, hyP, (⟨_, rfl | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩)⟩
  · exact ⟨y, hyP, Set.inter_subset_right⟩
  · exact ⟨y, hyP, Set.inter_subset_right⟩
  · exact ⟨z, hyP, Set.Subset.rfl⟩

private theorem partitionInv_step {α : Type*} {processed : List (Set α)} {P : List (Set α)}
    (x : Set α) (hinv : PartitionInv processed P) :
    PartitionInv (x :: processed) (refinePartitionStep x P) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases mem_refinePartitionStep.mp hz with ⟨y, hyP, (⟨h1, rfl | ⟨h2, rfl⟩⟩ | ⟨_, rfl⟩)⟩
    · exact h1
    · exact h2
    · exact hinv.nonempty z hyP
  · intro w
    rcases hinv.covers w with ⟨y, hyP, hwy⟩
    by_cases h1 : (x ∩ y).Nonempty
    · by_cases hwx : w ∈ x
      · exact ⟨x ∩ y, mem_refinePartitionStep.mpr ⟨y, hyP, Or.inl ⟨h1, Or.inl rfl⟩⟩, hwx, hwy⟩
      · have h2 : (xᶜ ∩ y).Nonempty := ⟨w, hwx, hwy⟩
        exact ⟨xᶜ ∩ y, mem_refinePartitionStep.mpr ⟨y, hyP, Or.inl ⟨h1, Or.inr ⟨h2, rfl⟩⟩⟩,
          hwx, hwy⟩
    · exact ⟨y, mem_refinePartitionStep.mpr ⟨y, hyP, Or.inr ⟨h1, rfl⟩⟩, hwy⟩
  · have hstep_pw : ∀ y : Set α,
        (if (x ∩ y).Nonempty then
          if (xᶜ ∩ y).Nonempty then [x ∩ y, xᶜ ∩ y] else [x ∩ y]
        else [y]).Pairwise Disjoint := by
      intro y
      by_cases h1 : (x ∩ y).Nonempty
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (xᶜ ∩ y).Nonempty
        · simp only [h2, ↓reduceIte, List.pairwise_cons, List.mem_singleton, forall_eq]
          refine ⟨Set.disjoint_left.mpr fun w hw1 hw2 ↦ hw2.1 hw1.1,
            fun _ h ↦ (List.not_mem_nil h).elim, List.Pairwise.nil⟩
        · simp only [h2, ↓reduceIte]
          exact List.pairwise_singleton _ _
      · simp only [h1, ↓reduceIte]
        exact List.pairwise_singleton _ _
    have hstep_sub : ∀ y z : Set α,
        z ∈ (if (x ∩ y).Nonempty then
          if (xᶜ ∩ y).Nonempty then [x ∩ y, xᶜ ∩ y] else [x ∩ y]
        else [y]) → z ⊆ y := by
      intro y z hz
      by_cases h1 : (x ∩ y).Nonempty
      · simp only [h1, ↓reduceIte] at hz
        by_cases h2 : (xᶜ ∩ y).Nonempty
        · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> exact Set.inter_subset_right
        · simp only [h2, ↓reduceIte, List.mem_singleton] at hz
          subst hz
          exact Set.inter_subset_right
      · simp only [h1, ↓reduceIte, List.mem_singleton] at hz
        subst hz
        exact Set.Subset.rfl
    change (P.flatMap _).Pairwise Disjoint
    rw [List.pairwise_flatMap]
    refine ⟨fun y _ ↦ hstep_pw y, ?_⟩
    exact hinv.disjoint.imp fun hdisj z₁ hz₁ z₂ hz₂ ↦
      hdisj.mono (hstep_sub _ _ hz₁) (hstep_sub _ _ hz₂)
  · intro z hz x' hx'
    simp only [List.mem_cons] at hx'
    rcases hx' with rfl | hx'
    · rcases mem_refinePartitionStep.mp hz with ⟨y, _, (⟨_, rfl | ⟨_, rfl⟩⟩ | ⟨h1, rfl⟩)⟩
      · exact Or.inl Set.inter_subset_left
      · exact Or.inr (Set.disjoint_left.mpr fun w hw1 hw2 ↦ hw1.1 hw2)
      · exact Or.inr (Set.disjoint_left.mpr fun w hwy hwx ↦ h1 ⟨w, hwx, hwy⟩)
    · rcases refinePartitionStep_subset hz with ⟨y, hyP, hzy⟩
      rcases hinv.homogeneous y hyP x' hx' with hsub | hdisj
      · exact Or.inl (hzy.trans hsub)
      · exact Or.inr (hdisj.mono_left hzy)

private theorem partitionInv_foldl {α : Type*} (processed labels : List (Set α)) (P : List (Set α))
    (hinv : PartitionInv processed P) :
    PartitionInv (labels.reverse ++ processed)
      (labels.foldl (fun Q x ↦ refinePartitionStep x Q) P) := by
  induction labels generalizing processed P with
  | nil => simpa using hinv
  | cons x t ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (x :: processed) (refinePartitionStep x P) (partitionInv_step x hinv)

/-- Every cell returned by Algorithm 2 (`refinePartition`) is nonempty (`≠ ⊥`). -/
theorem refinePartition_nonempty {α : Type*} [Nonempty α] (labels : List (Set α)) :
    ∀ y ∈ refinePartition labels, y.Nonempty :=
  (partitionInv_foldl [] labels [Set.univ] partitionInv_init).nonempty

/-- The cells returned by Algorithm 2 cover the entire assignment space `⊤`. -/
theorem refinePartition_covers {α : Type*} [Nonempty α] (labels : List (Set α)) :
    ∀ w : α, ∃ y ∈ refinePartition labels, w ∈ y :=
  (partitionInv_foldl [] labels [Set.univ] partitionInv_init).covers

/-- The cells returned by Algorithm 2 are pairwise disjoint. -/
theorem refinePartition_pairwise_disjoint {α : Type*} [Nonempty α] (labels : List (Set α)) :
    (refinePartition labels).Pairwise Disjoint :=
  (partitionInv_foldl [] labels [Set.univ] partitionInv_init).disjoint

/-- Every cell `y` returned by Algorithm 2 is homogeneous with respect to every label
`x ∈ labels`: either `y ⊆ x` or `y` and `x` are disjoint. -/
theorem refinePartition_homogeneous {α : Type*} [Nonempty α] (labels : List (Set α)) :
    ∀ y ∈ refinePartition labels, ∀ x ∈ labels, y ⊆ x ∨ Disjoint y x := by
  have h := partitionInv_foldl [] labels [Set.univ] partitionInv_init
  intro y hy x hx
  exact h.homogeneous y hy x (by simp [hx])

/-- **Correctness of Algorithm 2 (`alg:sufficient`, `main.tex:453-474`)**: given a list `labels`
covering all transition labels of `A`, `refinePartition labels` outputs a sufficient set of
satisfiable terminal (hence valid) IOs. -/
theorem SymbolicBuchi.alg2_sufficientTerminalIOs_correct {I O Q : Type*}
    (A : SymbolicBuchi I O Q) (labels : List (IOExpr I O))
    (hlabels : ∀ p x q, (p, x, q) ∈ A.transitions → x ∈ labels) :
    let P := refinePartition labels
    (∀ y ∈ P, y.Nonempty ∧ A.IsTerminalIO y ∧ A.IsValidIO y) ∧
      A.IsSufficientIOs {y | y ∈ P} := by
  have _ : Nonempty (IOVal I O) := ⟨(fun _ ↦ false, fun _ ↦ false)⟩
  dsimp only
  have hterm : ∀ y ∈ refinePartition labels, A.IsTerminalIO y := by
    intro y hy
    rw [A.isTerminalIO_iff]
    intro z hyz ⟨p, q⟩ hpq
    rcases A.mem_ioact_iff.mp hpq with ⟨x, htr, hcomp⟩
    rcases refinePartition_homogeneous labels y hy x (hlabels p x q htr) with hsub | hdisj
    · exact A.mem_ioact_iff.mpr ⟨x, htr, hyz.symm.mono Set.Subset.rfl hsub⟩
    · rcases compatible_iff.mp hcomp with ⟨w, hwy, hwx⟩
      exact (Set.disjoint_left.mp hdisj hwy hwx).elim
  have hall : ∀ y ∈ refinePartition labels, y.Nonempty ∧ A.IsTerminalIO y ∧ A.IsValidIO y := by
    intro y hy
    have hne := refinePartition_nonempty labels y hy
    have ht := hterm y hy
    exact ⟨hne, ht, A.isTerminalIO_isValidIO hne ht⟩
  refine ⟨hall, A.isSufficientIOs_iff.mpr ⟨fun y hy ↦ (hall y hy).2.2, ?_⟩⟩
  ext a
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases A.isValidIO_iff.mp (hall y hy).2.2 with ⟨z, hzp, heq⟩
    exact ⟨z, hzp, heq.symm⟩
  · rintro ⟨z, hzp, rfl⟩
    rcases isPureIO_iff.mp hzp with ⟨w, rfl⟩
    rcases refinePartition_covers labels w with ⟨y, hyP, hwy⟩
    have hcomp : Compatible y ({w} : IOExpr I O) :=
      compatible_iff.mpr ⟨w, hwy, Set.mem_singleton w⟩
    refine ⟨y, hyP, A.ioact_eq_of_isTerminalIO (hterm y hyP) (isPureIO_iff.mpr ⟨w, rfl⟩) hcomp⟩

/-- **Correctness of double application of Algorithm 2 (`main.tex:478`)**: running Algorithm 2 on
the transition labels to obtain `P`, then running Algorithm 2 a second time on the projected input
expressions `P.map existsOutput`, produces a sufficient set `E` of satisfiable terminal (hence
valid) inputs — simultaneously for both `iact` (`main.tex:244`) and `iactPure` (`main.tex:146`). -/
theorem SymbolicBuchi.alg2_double_sufficientTerminalInputs_correct {I O Q : Type*}
    (A : SymbolicBuchi I O Q) (labels : List (IOExpr I O))
    (hlabels : ∀ p x q, (p, x, q) ∈ A.transitions → x ∈ labels) :
    let P := refinePartition labels
    let E := refinePartition (P.map existsOutput)
    (∀ e ∈ E, e.Nonempty ∧ A.IsTerminalInput e ∧ A.IsTerminalInputPure e ∧
      A.IsValidInput e ∧ A.IsValidInputPure e) ∧
      A.IsSufficientInputs {e | e ∈ E} ∧ A.IsSufficientInputsPure {e | e ∈ E} := by
  have _ : Nonempty (IOVal I O) := ⟨(fun _ ↦ false, fun _ ↦ false)⟩
  have _ : Nonempty (InputVal I) := ⟨fun _ ↦ false⟩
  dsimp only
  set P := refinePartition labels
  set E := refinePartition (P.map existsOutput)
  have hP := A.alg2_sufficientTerminalIOs_correct labels hlabels
  have htermP : ∀ e ∈ E, A.IsTerminalInputPure e := by
    intro e heE
    rw [A.isTerminalInputPure_iff]
    intro j hej a ha
    rcases A.mem_iactPure_iff.mp ha with ⟨x, hxp, hex, rfl⟩
    rcases isPureIO_iff.mp hxp with ⟨⟨α, β⟩, rfl⟩
    have hαe : α ∈ e := inputCompatibleIO_singleton.mp hex
    rcases refinePartition_covers labels (α, β) with ⟨y, hyP, hαβy⟩
    have hαproj : α ∈ existsOutput y := mem_existsOutput.mpr ⟨β, hαβy⟩
    have hesub : e ⊆ existsOutput y := by
      have hmem : existsOutput y ∈ P.map existsOutput := List.mem_map_of_mem hyP
      rcases refinePartition_homogeneous (P.map existsOutput) e heE (existsOutput y) hmem with
        hsub | hdisj
      · exact hsub
      · exact (Set.disjoint_left.mp hdisj hαe hαproj).elim
    rcases compatible_iff.mp hej with ⟨α', hα'e, hα'j⟩
    rcases mem_existsOutput.mp (hesub hα'e) with ⟨β', hα'β'y⟩
    have hterm_y : A.IsTerminalIO y := (hP.1 y hyP).2.1
    have heq₁ : A.ioact y = A.ioact ({(α, β)} : IOExpr I O) :=
      A.ioact_eq_of_isTerminalIO hterm_y (isPureIO_iff.mpr ⟨(α, β), rfl⟩)
        (compatible_iff.mpr ⟨(α, β), hαβy, Set.mem_singleton _⟩)
    have heq₂ : A.ioact y = A.ioact ({(α', β')} : IOExpr I O) :=
      A.ioact_eq_of_isTerminalIO hterm_y (isPureIO_iff.mpr ⟨(α', β'), rfl⟩)
        (compatible_iff.mpr ⟨(α', β'), hα'β'y, Set.mem_singleton _⟩)
    refine A.mem_iactPure_iff.mpr ⟨{(α', β')}, isPureIO_iff.mpr ⟨(α', β'), rfl⟩,
      inputCompatibleIO_singleton.mpr hα'j, ?_⟩
    rw [← heq₁, heq₂]
  have htermA : ∀ e ∈ E, A.IsTerminalInput e := by
    intro e heE
    rw [A.isTerminalInput_iff]
    intro j hej a ha
    rcases A.mem_iact_iff.mp ha with ⟨x, hex, rfl⟩
    rcases inputCompatibleIO_iff.mp hex with ⟨⟨α, β⟩, hαβx, hαe⟩
    rcases refinePartition_covers labels (α, β) with ⟨y, hyP, hαβy⟩
    have hαproj : α ∈ existsOutput y := mem_existsOutput.mpr ⟨β, hαβy⟩
    have hesub : e ⊆ existsOutput y := by
      have hmem : existsOutput y ∈ P.map existsOutput := List.mem_map_of_mem hyP
      rcases refinePartition_homogeneous (P.map existsOutput) e heE (existsOutput y) hmem with
        hsub | hdisj
      · exact hsub
      · exact (Set.disjoint_left.mp hdisj hαe hαproj).elim
    rcases compatible_iff.mp hej with ⟨α', hα'e, hα'j⟩
    rcases mem_existsOutput.mp (hesub hα'e) with ⟨β', hα'β'y⟩
    have hterm_y : A.IsTerminalIO y := (hP.1 y hyP).2.1
    have hsub_yx : A.ioact y ⊆ A.ioact x :=
      (A.isTerminalIO_iff.mp hterm_y) x (compatible_iff.mpr ⟨(α, β), hαβy, hαβx⟩)
    have heq_y : A.ioact y = A.ioact ({(α', β')} : IOExpr I O) :=
      A.ioact_eq_of_isTerminalIO hterm_y (isPureIO_iff.mpr ⟨(α', β'), rfl⟩)
        (compatible_iff.mpr ⟨(α', β'), hα'β'y, Set.mem_singleton _⟩)
    let x' : IOExpr I O := x ∪ {(α', β')}
    have hioact_x' : A.ioact x' = A.ioact x := by
      apply Set.Subset.antisymm
      · rintro ⟨p, q⟩ hpq
        rcases A.mem_ioact_iff.mp hpq with ⟨z, htr, hc⟩
        rcases compatible_iff.mp hc with ⟨w, hwx', hwz⟩
        rcases hwx' with hwx | hw_eq
        · exact A.mem_ioact_iff.mpr ⟨z, htr, compatible_iff.mpr ⟨w, hwx, hwz⟩⟩
        · have hmem : (p, q) ∈ A.ioact ({(α', β')} : IOExpr I O) :=
            A.mem_ioact_iff.mpr ⟨z, htr, compatible_iff.mpr ⟨w, hw_eq, hwz⟩⟩
          rw [← heq_y] at hmem
          exact hsub_yx hmem
      · exact A.ioact_mono Set.subset_union_left
    refine A.mem_iact_iff.mpr ⟨x', inputCompatibleIO_iff.mpr
      ⟨(α', β'), Set.mem_union_right _ (Set.mem_singleton _), hα'j⟩, hioact_x'.symm⟩
  have hall : ∀ e ∈ E, e.Nonempty ∧ A.IsTerminalInput e ∧ A.IsTerminalInputPure e ∧
      A.IsValidInput e ∧ A.IsValidInputPure e := by
    intro e heE
    have hne := refinePartition_nonempty (P.map existsOutput) e heE
    have htA := htermA e heE
    have htP := htermP e heE
    exact ⟨hne, htA, htP, A.isTerminalInput_isValidInput hne htA,
      A.isTerminalInputPure_isValidInputPure hne htP⟩
  refine ⟨hall, A.isSufficientInputs_iff.mpr ⟨fun e heE ↦ (hall e heE).2.2.2.1, ?_⟩,
    A.isSufficientInputsPure_iff.mpr ⟨fun e heE ↦ (hall e heE).2.2.2.2, ?_⟩⟩
  · ext a
    constructor
    · rintro ⟨e, heE, rfl⟩
      rcases A.isValidInput_iff.mp (hall e heE).2.2.2.1 with ⟨j, hjp, heq⟩
      exact ⟨j, hjp, heq.symm⟩
    · rintro ⟨j, hjp, rfl⟩
      rcases isPureInput_iff.mp hjp with ⟨α, rfl⟩
      rcases refinePartition_covers (P.map existsOutput) α with ⟨e, heE, hαe⟩
      have hcomp : Compatible e ({α} : InputExpr I) :=
        compatible_iff.mpr ⟨α, hαe, Set.mem_singleton α⟩
      refine ⟨e, heE, Set.Subset.antisymm ((A.isTerminalInput_iff.mp (hall e heE).2.1) {α} hcomp)
        ((A.isTerminalInput_iff.mp (A.isPureInput_isTerminalInput (isPureInput_iff.mpr ⟨α, rfl⟩)))
          e hcomp.symm)⟩
  · ext a
    constructor
    · rintro ⟨e, heE, rfl⟩
      rcases A.isValidInputPure_iff.mp (hall e heE).2.2.2.2 with ⟨j, hjp, heq⟩
      exact ⟨j, hjp, heq.symm⟩
    · rintro ⟨j, hjp, rfl⟩
      rcases isPureInput_iff.mp hjp with ⟨α, rfl⟩
      rcases refinePartition_covers (P.map existsOutput) α with ⟨e, heE, hαe⟩
      have hcomp : Compatible e ({α} : InputExpr I) :=
        compatible_iff.mpr ⟨α, hαe, Set.mem_singleton α⟩
      refine ⟨e, heE, Set.Subset.antisymm
        ((A.isTerminalInputPure_iff.mp (hall e heE).2.2.1) {α} hcomp)
        ((A.isTerminalInputPure_iff.mp
          (A.isPureInput_isTerminalInputPure (isPureInput_iff.mpr ⟨α, rfl⟩))) e hcomp.symm)⟩

/-! ## Section 4.5: Intertwined On-the-Fly Action Precomputation (`main.tex:484-494`) -/

/-- One refinement step of Algorithm 2 tracking compatible `(p, q)` pairs on the fly
(`main.tex:490-493`). -/
noncomputable def refineWithTransStep {I O Q : Type*} (t : Q × IOExpr I O × Q)
    (P : List (IOExpr I O × List (Q × Q))) : List (IOExpr I O × List (Q × Q)) := by
  classical
  exact P.flatMap fun ⟨y, acc⟩ ↦
    if (t.2.1 ∩ y).Nonempty then
      if (t.2.1ᶜ ∩ y).Nonempty then
        [(t.2.1 ∩ y, (t.1, t.2.2) :: acc), (t.2.1ᶜ ∩ y, acc)]
      else [(t.2.1 ∩ y, (t.1, t.2.2) :: acc)]
    else [(y, acc)]

/-- Intertwined Algorithm 2 computing terminal IOs together with their precomputed IO-actions
(`main.tex:484-494`). -/
noncomputable def refineWithTransitions {I O Q : Type*} (tr : List (Q × IOExpr I O × Q)) :
    List (IOExpr I O × List (Q × Q)) :=
  tr.foldl (fun P t ↦ refineWithTransStep t P) [(Set.univ, [])]

private theorem map_fst_refineWithTransStep {I O Q : Type*} (t : Q × IOExpr I O × Q)
    (P : List (IOExpr I O × List (Q × Q))) :
    (refineWithTransStep t P).map Prod.fst = refinePartitionStep t.2.1 (P.map Prod.fst) := by
  classical
  induction P with
  | nil => simp [refineWithTransStep, refinePartitionStep]
  | cons hd tl ih =>
    rcases hd with ⟨y, acc⟩
    have hhead :
        (if (t.2.1 ∩ y).Nonempty then
          if (t.2.1ᶜ ∩ y).Nonempty then [(t.2.1 ∩ y, (t.1, t.2.2) :: acc), (t.2.1ᶜ ∩ y, acc)]
          else [(t.2.1 ∩ y, (t.1, t.2.2) :: acc)]
        else [(y, acc)]).map Prod.fst =
        (if (t.2.1 ∩ y).Nonempty then
          if (t.2.1ᶜ ∩ y).Nonempty then [t.2.1 ∩ y, t.2.1ᶜ ∩ y] else [t.2.1 ∩ y]
        else [y]) := by
      by_cases h1 : (t.2.1 ∩ y).Nonempty
      · by_cases h2 : (t.2.1ᶜ ∩ y).Nonempty <;> simp [h1, h2]
      · simp [h1]
    simp only [refineWithTransStep, refinePartitionStep, List.flatMap_cons, List.map_cons,
      List.map_append] at ih ⊢
    rw [hhead, ih]

private theorem map_fst_refineWithTransitions {I O Q : Type*} (tr : List (Q × IOExpr I O × Q)) :
    (refineWithTransitions tr).map Prod.fst = refinePartition (tr.map (fun t ↦ t.2.1)) := by
  suffices ∀ (P : List (IOExpr I O × List (Q × Q))),
      (tr.foldl (fun Q t ↦ refineWithTransStep t Q) P).map Prod.fst =
        (tr.map (fun t ↦ t.2.1)).foldl (fun Q x ↦ refinePartitionStep x Q) (P.map Prod.fst) by
    exact this [(Set.univ, [])]
  induction tr with
  | nil => intro P; simp
  | cons t tl ih =>
    intro P
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, map_fst_refineWithTransStep]

private theorem refineWithTransStep_acc {I O Q : Type*} (processed : List (Q × IOExpr I O × Q))
    (t : Q × IOExpr I O × Q) (P : List (IOExpr I O × List (Q × Q)))
    (hinv : ∀ y acc, (y, acc) ∈ P →
      y.Nonempty ∧
      (∀ t' ∈ processed, y ⊆ t'.2.1 ∨ Disjoint y t'.2.1) ∧
      (∀ pq, pq ∈ acc ↔ ∃ x, (pq.1, x, pq.2) ∈ processed ∧ Compatible y x)) :
    ∀ z acc', (z, acc') ∈ refineWithTransStep t P →
      z.Nonempty ∧
      (∀ t' ∈ t :: processed, z ⊆ t'.2.1 ∨ Disjoint z t'.2.1) ∧
      (∀ pq, pq ∈ acc' ↔ ∃ x, (pq.1, x, pq.2) ∈ t :: processed ∧ Compatible z x) := by
  classical
  intro z acc' hz
  simp only [refineWithTransStep, List.mem_flatMap] at hz
  rcases hz with ⟨⟨y, acc⟩, hyP, hmem⟩
  rcases hinv y acc hyP with ⟨hyne, hhom, hacc⟩
  have hcompat_sub : ∀ z' : IOExpr I O, z'.Nonempty → z' ⊆ y →
      ∀ pq, (pq ∈ acc ↔ ∃ x, (pq.1, x, pq.2) ∈ processed ∧ Compatible z' x) := by
    intro z' hz'ne hz'y pq
    rw [hacc pq]
    constructor
    · rintro ⟨x, htr, hcy⟩
      refine ⟨x, htr, ?_⟩
      rcases hhom (pq.1, x, pq.2) htr with hsub | hdisj
      · rcases hz'ne with ⟨w, hwz'⟩
        exact compatible_iff.mpr ⟨w, hwz', hsub (hz'y hwz')⟩
      · rcases compatible_iff.mp hcy with ⟨w, hwy, hwx⟩
        exact (Set.disjoint_left.mp hdisj hwy hwx).elim
    · rintro ⟨x, htr, hcz'⟩
      exact ⟨x, htr, hcz'.mono hz'y Set.Subset.rfl⟩
  by_cases h1 : (t.2.1 ∩ y).Nonempty
  · simp only [h1, ↓reduceIte] at hmem
    by_cases h2 : (t.2.1ᶜ ∩ y).Nonempty
    · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨h1, ?_, ?_⟩
        · intro t' ht'
          rcases List.mem_cons.mp ht' with rfl | ht'
          · exact Or.inl Set.inter_subset_left
          · rcases hhom t' ht' with hsub | hdisj
            · exact Or.inl (Set.inter_subset_right.trans hsub)
            · exact Or.inr (hdisj.mono_left Set.inter_subset_right)
        · intro pq
          rw [List.mem_cons, hcompat_sub (t.2.1 ∩ y) h1 Set.inter_subset_right pq]
          constructor
          · rintro (rfl | ⟨x, htr, hc⟩)
            · exact ⟨t.2.1, List.mem_cons_self,
                let ⟨w, hwx, hwy⟩ := h1; compatible_iff.mpr ⟨w, ⟨hwx, hwy⟩, hwx⟩⟩
            · exact ⟨x, List.mem_cons_of_mem _ htr, hc⟩
          · rintro ⟨x, htr, hc⟩
            rcases List.mem_cons.mp htr with heq | htr
            · left
              rcases t with ⟨tp, tx, tq⟩
              rcases pq with ⟨p, q⟩
              simp only [Prod.mk.injEq] at heq
              exact Prod.ext heq.1 heq.2.2
            · exact Or.inr ⟨x, htr, hc⟩
      · refine ⟨h2, ?_, ?_⟩
        · intro t' ht'
          rcases List.mem_cons.mp ht' with rfl | ht'
          · exact Or.inr (Set.disjoint_left.mpr fun w hw1 hw2 ↦ hw1.1 hw2)
          · rcases hhom t' ht' with hsub | hdisj
            · exact Or.inl (Set.inter_subset_right.trans hsub)
            · exact Or.inr (hdisj.mono_left Set.inter_subset_right)
        · intro pq
          rw [hcompat_sub (t.2.1ᶜ ∩ y) h2 Set.inter_subset_right pq]
          constructor
          · rintro ⟨x, htr, hc⟩
            exact ⟨x, List.mem_cons_of_mem _ htr, hc⟩
          · rintro ⟨x, htr, hc⟩
            rcases List.mem_cons.mp htr with heq | htr
            · rcases t with ⟨tp, tx, tq⟩
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨_, rfl, _⟩
              rcases compatible_iff.mp hc with ⟨w, ⟨hwc, _⟩, hwx⟩
              exact (hwc hwx).elim
            · exact ⟨x, htr, hc⟩
    · simp only [h2, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      refine ⟨h1, ?_, ?_⟩
      · intro t' ht'
        rcases List.mem_cons.mp ht' with rfl | ht'
        · exact Or.inl Set.inter_subset_left
        · rcases hhom t' ht' with hsub | hdisj
          · exact Or.inl (Set.inter_subset_right.trans hsub)
          · exact Or.inr (hdisj.mono_left Set.inter_subset_right)
      · intro pq
        rw [List.mem_cons, hcompat_sub (t.2.1 ∩ y) h1 Set.inter_subset_right pq]
        constructor
        · rintro (rfl | ⟨x, htr, hc⟩)
          · exact ⟨t.2.1, List.mem_cons_self,
              let ⟨w, hwx, hwy⟩ := h1; compatible_iff.mpr ⟨w, ⟨hwx, hwy⟩, hwx⟩⟩
          · exact ⟨x, List.mem_cons_of_mem _ htr, hc⟩
        · rintro ⟨x, htr, hc⟩
          rcases List.mem_cons.mp htr with heq | htr
          · left
            rcases t with ⟨tp, tx, tq⟩
            rcases pq with ⟨p, q⟩
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext heq.1 heq.2.2
          · exact Or.inr ⟨x, htr, hc⟩
  · simp only [h1, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    refine ⟨hyne, ?_, ?_⟩
    · intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact Or.inr (Set.disjoint_left.mpr fun w hwy hwx ↦ h1 ⟨w, hwx, hwy⟩)
      · exact hhom t' ht'
    · intro pq
      rw [hacc pq]
      constructor
      · rintro ⟨x, htr, hc⟩
        exact ⟨x, List.mem_cons_of_mem _ htr, hc⟩
      · rintro ⟨x, htr, hc⟩
        rcases List.mem_cons.mp htr with heq | htr
        · rcases t with ⟨tp, tx, tq⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨_, rfl, _⟩
          rcases compatible_iff.mp hc with ⟨w, hwy, hwx⟩
          exact (h1 ⟨w, hwx, hwy⟩).elim
        · exact ⟨x, htr, hc⟩

/-- **Correctness of on-the-fly action precomputation (`main.tex:484-494`)**: if `tr` lists the
transitions of `A`, then `refineWithTransitions tr` computes a sufficient set of terminal IOs
together with their exact IO-actions `A.ioact y`. -/
theorem SymbolicBuchi.alg2_withActions_correct {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (tr : List (Q × IOExpr I O × Q))
    (htr : ∀ t, t ∈ A.transitions ↔ t ∈ tr) :
    (∀ y acc, (y, acc) ∈ refineWithTransitions tr →
      y.Nonempty ∧ A.IsTerminalIO y ∧ A.IsValidIO y ∧ {pq | pq ∈ acc} = A.ioact y) ∧
    A.IsSufficientIOs {y | ∃ acc, (y, acc) ∈ refineWithTransitions tr} := by
  have hfold : ∀ (processed rest : List (Q × IOExpr I O × Q))
      (P : List (IOExpr I O × List (Q × Q))),
      (∀ y acc, (y, acc) ∈ P →
        y.Nonempty ∧
        (∀ t' ∈ processed, y ⊆ t'.2.1 ∨ Disjoint y t'.2.1) ∧
        (∀ pq, pq ∈ acc ↔ ∃ x, (pq.1, x, pq.2) ∈ processed ∧ Compatible y x)) →
      ∀ y acc, (y, acc) ∈ rest.foldl (fun Q t ↦ refineWithTransStep t Q) P →
        y.Nonempty ∧
        (∀ t' ∈ rest.reverse ++ processed, y ⊆ t'.2.1 ∨ Disjoint y t'.2.1) ∧
        (∀ pq, pq ∈ acc ↔ ∃ x, (pq.1, x, pq.2) ∈ rest.reverse ++ processed ∧ Compatible y x) := by
    intro processed rest
    induction rest generalizing processed with
    | nil =>
      intro P hinv
      simpa using hinv
    | cons t tl ih =>
      intro P hinv
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (t :: processed) (refineWithTransStep t P)
        (refineWithTransStep_acc processed t P hinv)
  have hinit : ∀ y acc, (y, acc) ∈ ([(Set.univ, [])] : List (IOExpr I O × List (Q × Q))) →
      y.Nonempty ∧
      (∀ t' ∈ ([] : List (Q × IOExpr I O × Q)), y ⊆ t'.2.1 ∨ Disjoint y t'.2.1) ∧
      (∀ pq, pq ∈ acc ↔
        ∃ x, (pq.1, x, pq.2) ∈ ([] : List (Q × IOExpr I O × Q)) ∧ Compatible y x) := by
    intro y acc hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨⟨(fun _ ↦ false, fun _ ↦ false), Set.mem_univ _⟩,
      fun _ h ↦ (List.not_mem_nil h).elim, by simp⟩
  have hres := hfold [] tr [(Set.univ, [])] hinit
  have hlabels : ∀ p x q, (p, x, q) ∈ A.transitions → x ∈ tr.map (fun t ↦ t.2.1) := by
    intro p x q h
    exact List.mem_map.mpr ⟨(p, x, q), (htr _).mp h, rfl⟩
  have hbase := A.alg2_sufficientTerminalIOs_correct (tr.map (fun t ↦ t.2.1)) hlabels
  have hset : {y | ∃ acc, (y, acc) ∈ refineWithTransitions tr} =
      {y | y ∈ refinePartition (tr.map (fun t ↦ t.2.1))} := by
    ext y
    rw [← map_fst_refineWithTransitions tr]
    simp only [Set.mem_ofPred_eq, List.mem_map, Prod.exists]
    constructor
    · rintro ⟨acc, hmem⟩
      exact ⟨y, acc, hmem, rfl⟩
    · rintro ⟨_, acc, hmem, rfl⟩
      exact ⟨acc, hmem⟩
  refine ⟨?_, by rw [hset]; exact hbase.2⟩
  intro y acc hmem
  have hyP : y ∈ refinePartition (tr.map (fun t ↦ t.2.1)) := by
    rw [← map_fst_refineWithTransitions tr]
    exact List.mem_map.mpr ⟨(y, acc), hmem, rfl⟩
  rcases hbase.1 y hyP with ⟨hne, hterm, hval⟩
  rcases hres y acc hmem with ⟨_, _, hacc⟩
  refine ⟨hne, hterm, hval, ?_⟩
  ext ⟨p, q⟩
  simp only [Set.mem_ofPred_eq, A.mem_ioact_iff]
  rw [hacc (p, q)]
  simp only [List.append_nil, List.mem_reverse, htr]

attribute [nolint defsWithUnderscore]
  refinePartition refinePartitionStep refineWithTransStep refineWithTransitions

end Papers.arxiv_2204_06079
