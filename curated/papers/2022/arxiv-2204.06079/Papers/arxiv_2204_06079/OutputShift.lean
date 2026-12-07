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

public import Papers.arxiv_2204_06079.Games
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Algorithm 3 (Forward Output Shifting), Nonrealizability Duality, and Joint Witness

Formalizes Section 5 (`main.tex:508-570`) and Algorithm 3 (`alg:caddys-madness`,
`main.tex:543-569`) of Cadilhac and Pérez,
*"Acacia-Bonsai: A Modern Implementation of Downset-Based LTL Realizability"* (`arXiv:2204.06079`):

- Concrete counterexamples to the three literal discrepancies in Algorithm 3's printed pseudocode
  (`alg3_literal_bug_unexplored_target`, `alg3_literal_bug_exists_overapprox`,
  `alg3_literal_bug_neg_i_underapprox`, `main.tex:558-562`).
- Repaired Algorithm 3 via exact maximal-rectangle decomposition (`decomposeLabel`,
  `decomposeLabel_correct`, `shiftOutputs`, `shiftOutputs.restrictReachable`), proving exact
  output-shifted Büchi language equivalence (`shiftOutputs_language_iff`,
  `shiftOutputs_reachable_language_iff`), exact Gale–Stewart game duality
  (`inputWins_iff_outputWins_swapped_shiftOutputs`), and soundness of nonrealizability
  certification (`nonrealizability_cert_sound`).
- Public unconditional joint non-vacuity witness (`joint_nonvacuity_witness`) on a concrete
  non-degenerate 3-state automaton over nontrivial alphabets `I = Bool` and `O = Bool`.

All proofs in this module use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_06079

open Cslib Cslib.Automata

private theorem omega_take_succ {γ : Type*} (s : ωSequence γ) (k : ℕ) :
    s.take (k + 1) = s.take k ++ [s k] := by
  simp [ωSequence.take]

/-! ## Section 5: Output Shifting and Alphabet Swapping -/

/-- Unshifting outputs backward by one step: `(unshiftOutput w)_t = (w_t.1, w_{t+1}.2)`
(`main.tex:526-539`). A shifted automaton `B` faithfully pushes outputs one step forward iff
`w ∈ L(B) ↔ unshiftOutput w ∈ L(A)`. -/
def unshiftOutput {I O : Type*} (w : ωSequence (IOVal I O)) : ωSequence (IOVal I O) :=
  ⟨fun n ↦ ((w n).1, (w (n + 1)).2)⟩

/-- Swap input and output components of a concrete IO valuation. -/
def swapIOVal {I O : Type*} (w : IOVal I O) : IOVal O I := (w.2, w.1)

/-- Swap input and output alphabets of a `SymbolicBuchi` automaton (`main.tex:523`). -/
def SymbolicBuchi.swapIO {I O Q : Type*} (A : SymbolicBuchi I O Q) : SymbolicBuchi O I Q where
  init := A.init
  transitions := {t | (t.1, swapIOVal '' t.2.1, t.2.2) ∈ A.transitions}
  buchi := A.buchi

/-- Language of `A.swapIO` is the swapped language of `A`. -/
theorem SymbolicBuchi.mem_language_swapIO_iff {I O Q : Type*} (A : SymbolicBuchi I O Q)
    (w : ωSequence (IOVal O I)) :
    w ∈ (ωAcceptor.language A.swapIO.toBuchi).toSet ↔
      w.map swapIOVal ∈ (ωAcceptor.language A.toBuchi).toSet := by
  change (∃ ss, A.swapIO.toBuchi.Run w ss ∧
      ∃ᶠ k in Filter.atTop, ss k ∈ A.swapIO.toBuchi.accept) ↔
    (∃ ss, A.toBuchi.Run (w.map swapIOVal) ss ∧ ∃ᶠ k in Filter.atTop, ss k ∈ A.toBuchi.accept)
  simp only [SymbolicBuchi.toBuchi_accept]
  have htr_iff : ∀ p q n,
      A.swapIO.toBuchi.Tr p (w n) q ↔ A.toBuchi.Tr p (swapIOVal (w n)) q := by
    intro p q n
    rw [A.swapIO.toBuchi_tr_iff, A.toBuchi_tr_iff]
    constructor
    · rintro ⟨y, hty, hwy⟩
      exact ⟨swapIOVal '' y, hty, ⟨w n, hwy, rfl⟩⟩
    · rintro ⟨y, hty, hwy⟩
      refine ⟨swapIOVal '' y, ?_, ⟨swapIOVal (w n), hwy, by rcases w n with ⟨a, b⟩; rfl⟩⟩
      have hinv : swapIOVal '' (swapIOVal '' y) = y := by
        ext ⟨a, b⟩
        simp only [Set.mem_image, swapIOVal]
        constructor
        · rintro ⟨_, ⟨⟨a', b'⟩, hmem, rfl⟩, heq⟩
          cases heq
          exact hmem
        · intro hmem
          exact ⟨(b, a), ⟨(a, b), hmem, rfl⟩, rfl⟩
      simpa [SymbolicBuchi.swapIO, hinv] using hty
  constructor <;> rintro ⟨ss, hrun, hinf⟩
  · refine ⟨ss, ⟨?_, fun n ↦ (htr_iff _ _ n).mp (hrun.trans n)⟩, hinf⟩
    simpa [SymbolicBuchi.toBuchi_start, SymbolicBuchi.swapIO] using hrun.start
  · refine ⟨ss, ⟨?_, fun n ↦ (htr_iff _ _ n).mpr (hrun.trans n)⟩, hinf⟩
    simpa [SymbolicBuchi.toBuchi_start, SymbolicBuchi.swapIO] using hrun.start

/-! ## Counterexamples to the Three Discrepancies in Printed Algorithm 3 (`main.tex:558-562`) -/

/-- Counterexample to Algorithm 3 line 561 (`If (q, o') is not in S, add it to S and V` instead
of `(q, o'')`): on a 2-state automaton with `⊤` labels, picking `o' = {true}` yields `o'' = ⊤`,
leaving the transition target `(1, ⊤)` unexplored with zero outgoing transitions so the literal
output automaton accepts `∅` while `A` accepts all `ω`-words. -/
theorem alg3_literal_bug_unexplored_target :
    ∃ (A : SymbolicBuchi Unit Unit Bool) (B_lit : SymbolicBuchi Unit Unit (Bool × OutputExpr Unit)),
      let o' : OutputExpr Unit := {fun _ ↦ true}
      let i : InputExpr Unit := Set.univ
      let o'' : OutputExpr Unit := existsInput (liftInput i ∩ (Set.univ : IOExpr Unit Unit))
      o'' = Set.univ ∧ o'' ≠ o' ∧
      B_lit.init = (false, Set.univ) ∧
      B_lit.transitions =
        {((false, Set.univ), liftOutput Set.univ ∩ liftInput i, (true, o'')),
         ((true, o'), liftOutput o' ∩ liftInput i, (true, o''))} ∧
      (∀ w, w ∈ (ωAcceptor.language A.toBuchi).toSet) ∧
      (∀ w, w ∉ (ωAcceptor.language B_lit.toBuchi).toSet) := by
  let o' : OutputExpr Unit := {fun _ ↦ true}
  let i : InputExpr Unit := Set.univ
  let o'' : OutputExpr Unit := existsInput (liftInput i ∩ (Set.univ : IOExpr Unit Unit))
  have ho'' : o'' = Set.univ := by
    ext β
    simp [o'', i]
  have hne : o'' ≠ o' := by
    intro h
    have hmem : (fun _ : Unit ↦ false) ∈ o' := by
      rw [← h, ho'']
      exact Set.mem_univ _
    have htf : (fun _ : Unit ↦ false) () = true := congrFun (Set.mem_singleton_iff.mp hmem) ()
    exact Bool.false_ne_true htf
  let A : SymbolicBuchi Unit Unit Bool :=
    { init := false
      transitions := {(false, Set.univ, true), (true, Set.univ, true)}
      buchi := {true} }
  let B_lit : SymbolicBuchi Unit Unit (Bool × OutputExpr Unit) :=
    { init := (false, Set.univ)
      transitions :=
        {((false, Set.univ), liftOutput Set.univ ∩ liftInput i, (true, o'')),
         ((true, o'), liftOutput o' ∩ liftInput i, (true, o''))}
      buchi := {s | s.1 = true} }
  refine ⟨A, B_lit, ho'', hne, rfl, rfl, ?_, ?_⟩
  · intro w
    let ss : ωSequence Bool := ⟨fun n ↦ match n with | 0 => false | _ + 1 => true⟩
    refine ⟨ss, ⟨by simp [SymbolicBuchi.toBuchi_start, A, ss], fun n ↦ ?_⟩, ?_⟩
    · cases n with
      | zero => exact A.toBuchi_tr_iff.mpr ⟨Set.univ, Or.inl rfl, Set.mem_univ _⟩
      | succ k => exact A.toBuchi_tr_iff.mpr ⟨Set.univ, Or.inr rfl, Set.mem_univ _⟩
    · rw [SymbolicBuchi.toBuchi_accept, Filter.frequently_atTop]
      intro N
      exact ⟨N + 1, by omega, rfl⟩
  · intro w ⟨ss, hrun, _⟩
    have h0 : ss 0 = (false, Set.univ) := by
      have hs := hrun.start
      rw [SymbolicBuchi.toBuchi_start] at hs
      exact Set.mem_singleton_iff.mp hs
    have h1 : ss 1 = (true, o'') := by
      rcases B_lit.toBuchi_tr_iff.mp (hrun.trans 0) with ⟨y, hty, _⟩
      rw [h0] at hty
      simp only [B_lit, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hty
      rcases hty with ⟨_, _, hss1⟩ | ⟨⟨hft, _⟩, _, _⟩
      · exact hss1
      · exact (Bool.false_ne_true hft).elim
    rcases B_lit.toBuchi_tr_iff.mp (hrun.trans 1) with ⟨y, hty, _⟩
    rw [h1] at hty
    simp only [B_lit, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hty
    rcases hty with ⟨⟨htf, _⟩, _, _⟩ | ⟨⟨_, heq⟩, _, _⟩
    · exact Bool.false_ne_true htf.symm
    · exact hne heq

/-- Counterexample to Algorithm 3 line 558 (`o'' ← ∃ I. (i ∧ y)`): on `y = b ∨ ¬a`, with
`o' = {b}` and `i = ⊤` (satisfying `i ∧ o' ≡ y ∧ o'`), existential projection yields `o'' = ⊤`,
so the generated rectangle `i ∧ o'' = ⊤` strictly over-approximates `y` by admitting
`(a, ¬b) ∉ y`. -/
theorem alg3_literal_bug_exists_overapprox :
    let y : IOExpr Unit Unit := {w | w.2 () = true ∨ w.1 () = false}
    let o' : OutputExpr Unit := {fun _ ↦ true}
    let i : InputExpr Unit := Set.univ
    let o'' : OutputExpr Unit := existsInput (liftInput i ∩ y)
    liftInput i ∩ liftOutput o' = y ∩ liftOutput o' ∧
    (fun _ ↦ true, fun _ ↦ false) ∈ liftInput i ∩ liftOutput o'' ∧
    (fun _ ↦ true, fun _ ↦ false) ∉ y := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨α, β⟩
    simp only [Set.mem_inter_iff, mem_liftInput, Set.mem_univ, true_and, mem_liftOutput,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro hβ
      exact ⟨Or.inl (congrFun hβ ()), hβ⟩
    · exact And.right
  · refine ⟨mem_liftInput.mpr (Set.mem_univ _), mem_liftOutput.mpr ?_⟩
    exact mem_existsInput.mpr ⟨fun _ ↦ false, mem_liftInput.mpr (Set.mem_univ _), Or.inr rfl⟩
  · simp

/-- Counterexample to Algorithm 3 line 562 (`y ← y ∧ ¬i`): on `y = b ∨ ¬a` with `o' = {b}`,
`i = ⊤`, and repaired `o'' = ∀ I. (i → y) = {b}`, updating `y' := y ∧ ¬i` discards `(¬a, ¬b) ∈ y`
which is neither covered by `i ∧ o''` nor retained in `y'`. -/
theorem alg3_literal_bug_neg_i_underapprox :
    let y : IOExpr Unit Unit := {w | w.2 () = true ∨ w.1 () = false}
    let i : InputExpr Unit := Set.univ
    let o'' : OutputExpr Unit := forallInput i y
    let y_next : IOExpr Unit Unit := y ∩ (liftInput i)ᶜ
    (fun _ ↦ false, fun _ ↦ false) ∈ y ∧
    (fun _ ↦ false, fun _ ↦ false) ∉ (liftInput i ∩ liftOutput o'') ∪ y_next := by
  dsimp only
  refine ⟨Or.inr rfl, ?_⟩
  rintro (⟨_, hβ⟩ | ⟨_, hnot⟩)
  · have h := (mem_forallInput.mp (mem_liftOutput.mp hβ)) (fun _ ↦ true) (Set.mem_univ _)
    simp at h
  · exact hnot (mem_liftInput.mpr (Set.mem_univ _))

/-! ## Repaired Algorithm 3: Exact Maximal-Rectangle Decomposition & Shifted Automaton -/

/-- Repaired inner loop of Algorithm 3 (`main.tex:555-563`): decomposes an IO label `y` into
pairwise disjoint nonempty maximal rectangles `(i, o'')` with `o'' = ∀ I. (i → y_rem)` and
`y_rem ← y_rem \ (i ∧ o'')`. -/
noncomputable def decomposeLabelFuel {I O : Type*} :
    ℕ → IOExpr I O → List (InputExpr I × OutputExpr O)
  | 0, _ => []
  | fuel + 1, y => by
    classical
    exact if hne : y.Nonempty then
      let w := Classical.choose hne
      let i := inputSlice y w.2
      let o'' := forallInput i y
      (i, o'') :: decomposeLabelFuel fuel (y \ (liftInput i ∩ liftOutput o''))
    else []

/-- Exact maximal-rectangle decomposition of an IO expression `y` over finite `O`. -/
noncomputable def decomposeLabel {I O : Type*} [Fintype O] (y : IOExpr I O) :
    List (InputExpr I × OutputExpr O) := by
  classical
  exact decomposeLabelFuel (Fintype.card (OutputVal O)) y

private noncomputable def outputSupportCard {I O : Type*} [Fintype O] (y : IOExpr I O) : ℕ := by
  classical
  exact (Finset.univ.filter fun β : OutputVal O ↦ β ∈ existsInput y).card

private theorem decomposeLabelFuel_spec {I O : Type*} [Fintype O] :
    ∀ (fuel : ℕ) (y : IOExpr I O), outputSupportCard y ≤ fuel →
      (∀ r ∈ decomposeLabelFuel fuel y,
        r.1.Nonempty ∧ r.2.Nonempty ∧ liftInput r.1 ∩ liftOutput r.2 ⊆ y) ∧
      (∀ w : IOVal I O, w ∈ y ↔ ∃ r ∈ decomposeLabelFuel fuel y, w.1 ∈ r.1 ∧ w.2 ∈ r.2) ∧
      (decomposeLabelFuel fuel y).Pairwise
        (fun r₁ r₂ ↦ Disjoint (liftInput r₁.1 ∩ liftOutput r₁.2)
          (liftInput r₂.1 ∩ liftOutput r₂.2)) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro y hcard
    have hempty : y = ∅ := by
      ext ⟨α, β⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hmem
      have hpos : 0 < outputSupportCard y :=
        Finset.card_pos.mpr ⟨β, Finset.mem_filter.mpr
          ⟨Finset.mem_univ β, mem_existsInput.mpr ⟨α, hmem⟩⟩⟩
      omega
    subst hempty
    simp [decomposeLabelFuel]
  | succ m ih =>
    intro y hcard
    by_cases hne : y.Nonempty
    · simp only [decomposeLabelFuel, hne, ↓reduceDIte]
      set w₀ := Classical.choose hne
      have hw₀ : w₀ ∈ y := Classical.choose_spec hne
      set i := inputSlice y w₀.2
      set o'' := forallInput i y
      set rect : IOExpr I O := liftInput i ∩ liftOutput o''
      set y' : IOExpr I O := y \ rect
      have hi_ne : i.Nonempty := ⟨w₀.1, mem_inputSlice.mpr hw₀⟩
      have ho_ne : o''.Nonempty := ⟨w₀.2, mem_forallInput.mpr fun α hα ↦ mem_inputSlice.mp hα⟩
      have hrect_sub : rect ⊆ y := fun ⟨α, β⟩ ⟨hα, hβ⟩ ↦
        (mem_forallInput.mp (mem_liftOutput.mp hβ)) α (mem_liftInput.mp hα)
      have hw₀_not_sup : w₀.2 ∉ existsInput y' := by
        intro hmem
        rcases mem_existsInput.mp hmem with ⟨α, hαy, hnotr⟩
        exact hnotr ⟨mem_liftInput.mpr (mem_inputSlice.mpr hαy),
          mem_liftOutput.mpr (mem_forallInput.mpr fun α' hα' ↦ mem_inputSlice.mp hα')⟩
      have hcard' : outputSupportCard y' ≤ m := by
        have hlt : outputSupportCard y' < outputSupportCard y := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨w₀.2, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, mem_existsInput.mpr ⟨w₀.1, hw₀⟩⟩, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hw₀_not_sup
          · intro β hβ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_existsInput] at hβ ⊢
            rcases hβ with ⟨α, hαy, _⟩
            exact ⟨α, hαy⟩
        omega
      rcases ih y' hcard' with ⟨hsub', hcov', hpw'⟩
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨hi_ne, ho_ne, hrect_sub⟩
        · rcases hsub' r hr with ⟨h1, h2, h3⟩
          exact ⟨h1, h2, h3.trans Set.sdiff_subset⟩
      · intro w
        simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · intro hwy
          by_cases hwr : w ∈ rect
          · exact Or.inl ⟨mem_liftInput.mp hwr.1, mem_liftOutput.mp hwr.2⟩
          · exact Or.inr ((hcov' w).mp ⟨hwy, hwr⟩)
        · rintro (⟨h1, h2⟩ | hrest)
          · exact hrect_sub ⟨mem_liftInput.mpr h1, mem_liftOutput.mpr h2⟩
          · exact ((hcov' w).mpr hrest).1
      · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, hpw'⟩
        refine Set.disjoint_left.mpr fun w hwr hwr' ↦ ?_
        have hwy' : w ∈ y' := (hsub' r hr).2.2 hwr'
        exact hwy'.2 hwr
    · simp only [decomposeLabelFuel, hne, ↓reduceDIte]
      have hempty : y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst hempty
      simp

/-- **Correctness of Repaired Algorithm 3 Label Decomposition**: `decomposeLabel y` partitions `y`
into pairwise disjoint nonempty rectangles `(i, o'')`. -/
theorem decomposeLabel_correct {I O : Type*} [Fintype O] (y : IOExpr I O) :
    (∀ r ∈ decomposeLabel y, r.1.Nonempty ∧ r.2.Nonempty ∧ liftInput r.1 ∩ liftOutput r.2 ⊆ y) ∧
    (∀ w : IOVal I O, w ∈ y ↔ ∃ r ∈ decomposeLabel y, w.1 ∈ r.1 ∧ w.2 ∈ r.2) ∧
    (decomposeLabel y).Pairwise
      (fun r₁ r₂ ↦ Disjoint (liftInput r₁.1 ∩ liftOutput r₁.2)
        (liftInput r₂.1 ∩ liftOutput r₂.2)) := by
  classical
  have hcard : outputSupportCard y ≤ Fintype.card (OutputVal O) := by
    simpa [outputSupportCard] using Finset.card_filter_le (Finset.univ : Finset (OutputVal O)) _
  exact decomposeLabelFuel_spec (Fintype.card (OutputVal O)) y hcard

/-- Repaired Algorithm 3 (`alg:caddys-madness`, `main.tex:543-569`): constructs the output-shifted
Büchi automaton `B` on state space `Q × OutputExpr O` with initial state `(q₀, ⊤)` and transitions
`((p, o), o ∧ i, (q, o''))` for each `(p, x, q) ∈ δ` and maximal rectangle `(i, o'')` of `x`. -/
noncomputable def SymbolicBuchi.shiftOutputs {I O Q : Type*} [Fintype O]
    (A : SymbolicBuchi I O Q) : SymbolicBuchi I O (Q × OutputExpr O) where
  init := (A.init, Set.univ)
  transitions :=
    {t | ∃ (x : IOExpr I O) (r : InputExpr I × OutputExpr O),
      (t.1.1, x, t.2.2.1) ∈ A.transitions ∧ r ∈ decomposeLabel x ∧
      t.2.1 = liftOutput t.1.2 ∩ liftInput r.1 ∧ t.2.2.2 = r.2}
  buchi := {s | s.1 ∈ A.buchi}

/-- **Exact Language Preservation of Repaired Algorithm 3 (`main.tex:526-539, 543-569`)**:
`A.shiftOutputs` accepts `w` if and only if `A` accepts `unshiftOutput w`. -/
theorem SymbolicBuchi.shiftOutputs_language_iff {I O Q : Type*} [Fintype O]
    (A : SymbolicBuchi I O Q) (w : ωSequence (IOVal I O)) :
    w ∈ (ωAcceptor.language A.shiftOutputs.toBuchi).toSet ↔
      unshiftOutput w ∈ (ωAcceptor.language A.toBuchi).toSet := by
  change (∃ ss, A.shiftOutputs.toBuchi.Run w ss ∧
      ∃ᶠ k in Filter.atTop, ss k ∈ A.shiftOutputs.toBuchi.accept) ↔
    (∃ ss, A.toBuchi.Run (unshiftOutput w) ss ∧ ∃ᶠ k in Filter.atTop, ss k ∈ A.toBuchi.accept)
  simp only [SymbolicBuchi.toBuchi_accept]
  constructor
  · rintro ⟨ss, hrun, hinf⟩
    refine ⟨ss.map Prod.fst, ⟨?_, ?_⟩, hinf⟩
    · have h0 := hrun.start
      rw [SymbolicBuchi.toBuchi_start, Set.mem_singleton_iff] at h0 ⊢
      exact congrArg Prod.fst h0
    · intro n
      rcases A.shiftOutputs.toBuchi_tr_iff.mp (hrun.trans n) with
        ⟨y₁, ⟨x, r, htx, hr, hy1, hss1_snd⟩, hwn⟩
      rcases A.shiftOutputs.toBuchi_tr_iff.mp (hrun.trans (n + 1)) with
        ⟨y₂, ⟨_, _, _, _, hy2, _⟩, hwn1⟩
      dsimp only at hy1 hy2 hss1_snd htx
      rw [hy1] at hwn
      rw [hy2] at hwn1
      have hα : (w n).1 ∈ r.1 := mem_liftInput.mp hwn.2
      have hβ : (w (n + 1)).2 ∈ r.2 := by
        have hmem := mem_liftOutput.mp hwn1.1
        rwa [hss1_snd] at hmem
      have hmem : ((w n).1, (w (n + 1)).2) ∈ x :=
        ((decomposeLabel_correct x).2.1 ((w n).1, (w (n + 1)).2)).mpr ⟨r, hr, hα, hβ⟩
      exact A.toBuchi_tr_iff.mpr ⟨x, htx, hmem⟩
  · rintro ⟨ss, hrun, hinf⟩
    have hstep : ∀ n : ℕ, ∃ (x : IOExpr I O) (r : InputExpr I × OutputExpr O),
        (ss n, x, ss (n + 1)) ∈ A.transitions ∧ r ∈ decomposeLabel x ∧
        (w n).1 ∈ r.1 ∧ (w (n + 1)).2 ∈ r.2 := by
      intro n
      rcases A.toBuchi_tr_iff.mp (hrun.trans n) with ⟨x, htx, hmem⟩
      rcases ((decomposeLabel_correct x).2.1 ((w n).1, (w (n + 1)).2)).mp hmem with
        ⟨r, hr, hα, hβ⟩
      exact ⟨x, r, htx, hr, hα, hβ⟩
    let chosenX (n : ℕ) : IOExpr I O := Classical.choose (hstep n)
    let chosenR (n : ℕ) : InputExpr I × OutputExpr O :=
      Classical.choose (Classical.choose_spec (hstep n))
    have hchosen (n : ℕ) :
        (ss n, chosenX n, ss (n + 1)) ∈ A.transitions ∧
        chosenR n ∈ decomposeLabel (chosenX n) ∧
        (w n).1 ∈ (chosenR n).1 ∧ (w (n + 1)).2 ∈ (chosenR n).2 :=
      Classical.choose_spec (Classical.choose_spec (hstep n))
    let ss' : ωSequence (Q × OutputExpr O) :=
      ⟨fun n ↦ match n with | 0 => (ss 0, Set.univ) | m + 1 => (ss (m + 1), (chosenR m).2)⟩
    refine ⟨ss', ⟨?_, ?_⟩, ?_⟩
    · have h0 : ss 0 = A.init := by
        have hs := hrun.start
        rw [SymbolicBuchi.toBuchi_start] at hs
        exact Set.mem_singleton_iff.mp hs
      rw [SymbolicBuchi.toBuchi_start, Set.mem_singleton_iff]
      exact Prod.ext h0 rfl
    · intro n
      rcases hchosen n with ⟨htx, hr, hα, _⟩
      refine A.shiftOutputs.toBuchi_tr_iff.mpr
        ⟨liftOutput (ss' n).2 ∩ liftInput (chosenR n).1,
          ⟨chosenX n, chosenR n, ?_, hr, rfl, rfl⟩, ?_, mem_liftInput.mpr hα⟩
      · cases n <;> exact htx
      · cases n with
        | zero => exact mem_liftOutput.mpr (Set.mem_univ _)
        | succ m => exact mem_liftOutput.mpr (hchosen m).2.2.2
    · refine Filter.Frequently.mono hinf fun n hn ↦ ?_
      cases n <;> exact hn

/-- Corollary: the reachable worklist automaton `A.shiftOutputs.restrictReachable` computed by
Algorithm 3's BFS (`main.tex:550-566`, queuing `(q, o'')`) preserves the exact shifted language. -/
theorem SymbolicBuchi.shiftOutputs_reachable_language_iff {I O Q : Type*} [Fintype O]
    (A : SymbolicBuchi I O Q) (w : ωSequence (IOVal I O)) :
    w ∈ (ωAcceptor.language A.shiftOutputs.restrictReachable.toBuchi).toSet ↔
      unshiftOutput w ∈ (ωAcceptor.language A.toBuchi).toSet := by
  have heq := A.shiftOutputs.restrictReachable_language
  rw [show (ωAcceptor.language A.shiftOutputs.restrictReachable.toBuchi).toSet =
      (ωAcceptor.language A.shiftOutputs.toBuchi).toSet from congrArg _ heq]
  exact A.shiftOutputs_language_iff w

/-- **Exact Game Duality for Nonrealizability (`main.tex:520-539`)**: the input player wins the
original Gale–Stewart game with payoff `L(A)ᶜ` (Moore strategy) if and only if the output player
wins the swapped Gale–Stewart game with payoff `L(swapIO (shiftOutputs A))ᶜ` (Mealy strategy). -/
theorem SymbolicBuchi.inputWins_iff_outputWins_swapped_shiftOutputs {I O Q : Type*} [Fintype O]
    (A : SymbolicBuchi I O Q) :
    InputWinsGame (ωAcceptor.language A.toBuchi).toSetᶜ ↔
      OutputWinsGame (ωAcceptor.language A.shiftOutputs.swapIO.toBuchi).toSetᶜ := by
  rw [inputWinsGame_iff, outputWinsGame_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    let σ : OutputStrategy O I := fun h β ↦
      match h with
      | [] => τ []
      | _ :: rest => τ (rest ++ [β])
    refine ⟨σ, fun βs hacc ↦ ?_⟩
    rw [A.shiftOutputs.mem_language_swapIO_iff, A.shiftOutputs_language_iff] at hacc
    let βs' : ωSequence (OutputVal O) := βs.tail
    have hplay_eq : unshiftOutput ((playOfOutputStrategy σ βs).map swapIOVal) =
        playOfInputStrategy τ βs' := by
      refine DFunLike.ext _ _ fun n ↦ ?_
      change ((playOfOutputStrategy σ βs n).2, (playOfOutputStrategy σ βs (n + 1)).1) =
        playOfInputStrategy τ βs' n
      rw [playOfOutputStrategy_apply, playOfOutputStrategy_apply, playOfInputStrategy_apply]
      cases n with
      | zero =>
        simp [σ, ωSequence.take, βs', ωSequence.tail]
      | succ m =>
        have htake_tail : (βs.take (m + 1)).tail ++ [βs (m + 1)] = βs'.take (m + 1) := by
          have h1 : (βs.take (m + 1)).tail = βs'.take m := by
            simp [ωSequence.take, βs']
          rw [h1]
          exact (omega_take_succ βs' m).symm
        have hcons : βs.take (m + 1) = βs 0 :: (βs.take (m + 1)).tail := by
          simp [ωSequence.take]
        rw [hcons]
        simp only [σ, htake_tail]
        rfl
    rw [hplay_eq] at hacc
    exact hτ βs' hacc
  · rintro ⟨σ, hσ⟩
    let β₀ : OutputVal O := fun _ ↦ false
    let τ : InputStrategy I O := fun h ↦
      match h with
      | [] => σ [] β₀
      | b :: bs => σ ((β₀ :: b :: bs).dropLast) ((b :: bs).getLast (List.cons_ne_nil b bs))
    refine ⟨τ, fun βs hacc ↦ ?_⟩
    let βs' : ωSequence (OutputVal O) := ωSequence.cons β₀ βs
    have hplay_eq : unshiftOutput ((playOfOutputStrategy σ βs').map swapIOVal) =
        playOfInputStrategy τ βs := by
      refine DFunLike.ext _ _ fun n ↦ ?_
      change ((playOfOutputStrategy σ βs' n).2, (playOfOutputStrategy σ βs' (n + 1)).1) =
        playOfInputStrategy τ βs n
      rw [playOfOutputStrategy_apply, playOfOutputStrategy_apply, playOfInputStrategy_apply]
      cases n with
      | zero =>
        simp [τ, ωSequence.take, βs', ωSequence.cons]
      | succ m =>
        have htake_eq : βs'.take (m + 1) = β₀ :: βs.take m := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            cases i with
            | zero => simp [ωSequence.take, βs', ωSequence.cons]
            | succ j => simp [ωSequence.take, βs', ωSequence.cons]
        have hlast_eq : (βs.take (m + 1)) = βs.take m ++ [βs m] := omega_take_succ βs m
        have hne_take : βs.take (m + 1) ≠ [] := by simp [ωSequence.take]
        have hτ_eq : τ (βs.take (m + 1)) = σ (βs'.take (m + 1)) (βs' (m + 1)) := by
          cases htk : βs.take (m + 1) with
          | nil => exact (hne_take htk).elim
          | cons b bs =>
            simp only [τ]
            have hdrop : (β₀ :: b :: bs).dropLast = βs'.take (m + 1) := by
              rw [← htk, hlast_eq, ← List.cons_append, List.dropLast_concat, ← htake_eq]
            have hgetlast : (b :: bs).getLast (List.cons_ne_nil b bs) = βs' (m + 1) := by
              have h1 : (b :: bs).getLast (List.cons_ne_nil b bs) =
                  (βs.take (m + 1)).getLast hne_take := by simp [htk]
              rw [h1]
              simp only [hlast_eq, List.getLast_append_singleton]
              rfl
            rw [hdrop, hgetlast]
        rw [hτ_eq]
        rfl
    apply hσ βs'
    rw [A.shiftOutputs.mem_language_swapIO_iff, A.shiftOutputs_language_iff, hplay_eq]
    exact hacc

/-- **Soundness of Nonrealizability Certification (`main.tex:520-539`)**: if `A_neg` recognizes the
complement of the language of `A` and `BackwardRealizability` succeeds on
`A_neg.shiftOutputs.swapIO` for some `k`, then the original specification `A` is unrealizable
(the output player has no winning strategy for `L(A)ᶜ`). -/
theorem nonrealizability_cert_sound {I O Q₁ Q₂ : Type*} [Fintype O]
    (A : SymbolicBuchi I O Q₁) (A_neg : SymbolicBuchi I O Q₂) {k : ℕ}
    (hcompl : (ωAcceptor.language A_neg.toBuchi).toSet = (ωAcceptor.language A.toBuchi).toSetᶜ)
    (hbr : A_neg.shiftOutputs.swapIO.BackwardRealizability k) :
    ¬ OutputWinsGame (ωAcceptor.language A.toBuchi).toSetᶜ := by
  have hout_swapped :
      OutputWinsGame (ωAcceptor.language A_neg.shiftOutputs.swapIO.toBuchi).toSetᶜ :=
    A_neg.shiftOutputs.swapIO.backwardRealizability_implies_outputWinsGame hbr
  have hin_neg : InputWinsGame (ωAcceptor.language A_neg.toBuchi).toSetᶜ :=
    (A_neg.inputWins_iff_outputWins_swapped_shiftOutputs).mpr hout_swapped
  have hin : InputWinsGame (ωAcceptor.language A.toBuchi).toSetᶜᶜ := by
    rw [← hcompl]
    exact hin_neg
  exact not_both_win hin

/-! ## Unconditional Joint Non-Vacuity Witness -/

/-- Public unconditional non-degenerate joint non-vacuity witness instantiating the full pipeline
simultaneously on a concrete 3-state Büchi automaton over nontrivial alphabets `I = Bool` and
`O = Bool`: Algorithm 2 (IOs and inputs), Algorithm 1 (round-robin), boolean-state splitting,
`k`-co-Büchi / Gale–Stewart realizability, and Algorithm 3 output-shifting duality. -/
theorem joint_nonvacuity_witness :
    ∃ (A : SymbolicBuchi Bool Bool (Fin 3)) (tr : List (Fin 3 × IOExpr Bool Bool × Fin 3))
      (U : Set (Fin 3)),
      (∀ t, t ∈ A.transitions ↔ t ∈ tr) ∧
      U.Nonempty ∧ (∃ q, q ∉ U) ∧ A.IsBooleanStateSet U ∧
      let P := refinePartition (tr.map fun t ↦ t.2.1)
      let E := refinePartition (P.map existsOutput)
      A.IsSufficientIOs {y | y ∈ P} ∧
      A.IsSufficientInputs {e | e ∈ E} ∧
      A.IsSufficientInputsPure {e | e ∈ E} ∧
      A.roundRobinFixpoint E ((1 + 2) ^ Fintype.card (Fin 3)) (safeSet (Fin 3) 1) =
        A.cpreStar (safeSet (Fin 3) 1) ∧
      A.BackwardRealizability 1 ∧
      A.SplitBackwardRealizability U 1 ∧
      A.OutputWinsKCoBuchi 1 ∧
      OutputWinsGame (ωAcceptor.language A.toBuchi).toSetᶜ ∧
      (∀ w, w ∈ (ωAcceptor.language A.shiftOutputs.toBuchi).toSet ↔
        unshiftOutput w ∈ (ωAcceptor.language A.toBuchi).toSet) := by
  let lblMatch : IOExpr Bool Bool := {w | w.2 true = w.1 true}
  let lblMismatch : IOExpr Bool Bool := {w | w.2 true ≠ w.1 true}
  let tr : List (Fin 3 × IOExpr Bool Bool × Fin 3) :=
    [(0, lblMatch, 1), (0, lblMismatch, 2), (1, Set.univ, 1), (2, Set.univ, 2)]
  let A : SymbolicBuchi Bool Bool (Fin 3) :=
    { init := 0
      transitions := {t | t ∈ tr}
      buchi := {2} }
  let U : Set (Fin 3) := {0, 1}
  have hU_bool : A.IsBooleanStateSet U := by
    rw [A.isBooleanStateSet_iff]
    refine ⟨?_, ?_⟩
    · intro q hq hB
      have hq2 : q = 2 := Set.mem_singleton_iff.mp hB
      subst hq2
      simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with h | h
      · exact (by decide : (2 : Fin 3) ≠ 0) h
      · exact (by decide : (2 : Fin 3) ≠ 1) h
    · intro p q hedge hqU
      rcases A.graphEdge_iff.mp hedge with ⟨y, hty, _⟩
      simp only [A, tr, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hty
      rcases hty with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hqU
        rcases hqU with h | h
        · exact ((by decide : (2 : Fin 3) ≠ 0) h).elim
        · exact ((by decide : (2 : Fin 3) ≠ 1) h).elim
  have hlabels : ∀ p x q, (p, x, q) ∈ A.transitions → x ∈ tr.map (fun t ↦ t.2.1) :=
    fun p x q h ↦ List.mem_map.mpr ⟨(p, x, q), h, rfl⟩
  have hP := A.alg2_sufficientTerminalIOs_correct (tr.map fun t ↦ t.2.1) hlabels
  have hE := A.alg2_double_sufficientTerminalInputs_correct (tr.map fun t ↦ t.2.1) hlabels
  have hwin1 : A.OutputWinsKCoBuchi 1 := by
    rw [A.outputWinsKCoBuchi_iff]
    refine ⟨fun _ α ↦ α, fun αs n q c hrun ↦ ?_⟩
    have hzero : ∀ (ws : List (IOVal Bool Bool)) (p q : Fin 3) (d : ℕ),
        (∀ w ∈ ws, w.2 true = w.1 true) → p ∈ U → A.HasRunVisits p ws q d → q ∈ U ∧ d = 0 := by
      intro ws p q d hmatch hp hr
      induction hr with
      | nil p => exact ⟨hp, rfl⟩
      | @cons p q' r' w ws' d' h1 h2 ih =>
        have hw : w.2 true = w.1 true := hmatch w List.mem_cons_self
        rcases A.toBuchi_tr_iff.mp h1 with ⟨y, hty, hwy⟩
        simp only [A, tr, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hty
        have hq'U : q' ∈ U := by
          rcases hty with ⟨_, _, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩ | ⟨rfl, _, _⟩
          · exact Or.inr rfl
          · exact (hwy hw).elim
          · exact Or.inr rfl
          · simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
            rcases hp with h | h
            · exact ((by decide : (2 : Fin 3) ≠ 0) h).elim
            · exact ((by decide : (2 : Fin 3) ≠ 1) h).elim
        rcases ih (fun u hu ↦ hmatch u (List.mem_cons_of_mem w hu)) hq'U with ⟨hrU, hd0⟩
        have hq'notB : q' ∉ A.buchi := (A.isBooleanStateSet_iff.mp hU_bool).1 q' hq'U
        exact ⟨hrU, by simp [hq'notB, hd0]⟩
    have hmatch_take : ∀ m, ∀ w ∈ (playOfOutputStrategy (fun _ α ↦ α) αs).take m,
        w.2 true = w.1 true := by
      intro m
      induction m with
      | zero => simp [ωSequence.take]
      | succ r ih =>
        intro w hw
        rw [omega_take_succ, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact ih w hw
        · rw [playOfOutputStrategy_apply]
    have h0 := (hzero _ 0 q c (hmatch_take n) (Or.inl rfl) hrun).2
    omega
  have hbr1 : A.BackwardRealizability 1 :=
    (A.backwardRealizability_iff_outputWinsKCoBuchi Nat.zero_lt_one).mpr hwin1
  have hrr := A.roundRobinAlgo_correct Nat.zero_lt_one
    (refinePartition ((refinePartition (tr.map fun t ↦ t.2.1)).map existsOutput)) hE.2.2
  refine ⟨A, tr, U, fun _ ↦ Iff.rfl, ⟨0, Or.inl rfl⟩, ⟨2, by simp [U]⟩, hU_bool,
    hP.2, hE.2.1, hE.2.2, hrr.1, hbr1, (A.backwardRealizability_iff_split hU_bool 1).mp hbr1,
    hwin1, A.backwardRealizability_implies_outputWinsGame hbr1, A.shiftOutputs_language_iff⟩

attribute [nolint defsWithUnderscore]
  SymbolicBuchi.shiftOutputs SymbolicBuchi.swapIO decomposeLabel decomposeLabelFuel swapIOVal
  unshiftOutput

end Papers.arxiv_2204_06079
