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

public import Papers.arxiv_2204_06079.DownsetsAndAlgo
import Papers.arxiv_2204_06079.SafraDeterminization
import PaperLib.Computability.Automata.ParityGame.Product
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Find

/-!
# Gale–Stewart Realizability Games and Exact `k`-co-Büchi Equivalence

Formalizes the game-theoretic semantics of Section 2 (`main.tex:172-175`) and the small-`k`
incompleteness / determinacy discussion of Section 5 (`main.tex:510-518`) of Cadilhac and Pérez,
*"Acacia-Bonsai: A Modern Implementation of Downset-Based LTL Realizability"* (`arXiv:2204.06079`):

- Mealy strategies (`OutputStrategy`), Moore strategies (`InputStrategy`), Gale–Stewart winning
  conditions (`OutputWinsGame`, `InputWinsGame`), and mutual exclusion (`not_both_win`).
- Exact equivalence between `BackwardRealizability A k` and the `k`-co-Büchi safety game
  (`backwardRealizability_iff_outputWinsKCoBuchi`).
- Soundness of `BackwardRealizability` for Gale–Stewart realizability
  (`backwardRealizability_implies_outputWinsGame`), completeness for finite-memory strategies
  (`finiteMemory_outputWinsGame_implies_backwardRealizability`), full unconditional
  Büchi–Landweber completeness and equivalence for finite-state automata
  (`outputWinsGame_implies_exists_finiteMemoryStrategy`,
  `outputWinsGame_implies_exists_backwardRealizability`,
  `exists_backwardRealizability_iff_outputWinsGame`,
  `exists_forall_backwardRealizability_iff_outputWinsGame`), small-`k` incompleteness
  (`exists_outputWinsGame_and_not_backwardRealizability_one`), and safety-game determinacy of
  `k`-co-Büchi games (`not_outputWinsKCoBuchi_implies_inputWinsKCoBuchi`).

All proofs in this module use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_06079

open Cslib Cslib.Automata

/-- A reactive (Mealy) strategy for the output player: given the history of past input valuations
and the current input valuation, choose an output valuation (`main.tex:174-175, 524-526`). -/
abbrev OutputStrategy (I O : Type*) := List (InputVal I) → InputVal I → OutputVal O

/-- A (Moore) strategy for the input player: given the history of past output valuations, choose
the next input valuation (`main.tex:524-526`). -/
abbrev InputStrategy (I O : Type*) := List (OutputVal O) → InputVal I

/-- Infinite IO play produced by an output strategy `σ` against an input stream `αs`. -/
def playOfOutputStrategy {I O : Type*} (σ : OutputStrategy I O)
    (αs : ωSequence (InputVal I)) : ωSequence (IOVal I O) :=
  ⟨fun n ↦ (αs n, σ (αs.take n) (αs n))⟩

/-- Pointwise evaluation of `playOfOutputStrategy`. -/
theorem playOfOutputStrategy_apply {I O : Type*} (σ : OutputStrategy I O)
    (αs : ωSequence (InputVal I)) (n : ℕ) :
    playOfOutputStrategy σ αs n = (αs n, σ (αs.take n) (αs n)) := by rfl

/-- Infinite IO play produced by an input strategy `τ` against an output stream `βs`. -/
def playOfInputStrategy {I O : Type*} (τ : InputStrategy I O)
    (βs : ωSequence (OutputVal O)) : ωSequence (IOVal I O) :=
  ⟨fun n ↦ (τ (βs.take n), βs n)⟩

/-- Pointwise evaluation of `playOfInputStrategy`. -/
theorem playOfInputStrategy_apply {I O : Type*} (τ : InputStrategy I O)
    (βs : ωSequence (OutputVal O)) (n : ℕ) :
    playOfInputStrategy τ βs n = (τ (βs.take n), βs n) := by rfl

/-- The output player wins the Gale–Stewart game with payoff set `L` (`main.tex:174-175`). -/
def OutputWinsGame {I O : Type*} (L : Set (ωSequence (IOVal I O))) : Prop :=
  ∃ σ : OutputStrategy I O, ∀ αs : ωSequence (InputVal I), playOfOutputStrategy σ αs ∈ L

/-- Characterization of `OutputWinsGame`. -/
theorem outputWinsGame_iff {I O : Type*} {L : Set (ωSequence (IOVal I O))} :
    OutputWinsGame L ↔
      ∃ σ : OutputStrategy I O, ∀ αs : ωSequence (InputVal I), playOfOutputStrategy σ αs ∈ L :=
  Iff.rfl

/-- The input player wins the Gale–Stewart game with payoff set `L` (`main.tex:517-518`). -/
def InputWinsGame {I O : Type*} (L : Set (ωSequence (IOVal I O))) : Prop :=
  ∃ τ : InputStrategy I O, ∀ βs : ωSequence (OutputVal O), playOfInputStrategy τ βs ∈ L

/-- Characterization of `InputWinsGame`. -/
theorem inputWinsGame_iff {I O : Type*} {L : Set (ωSequence (IOVal I O))} :
    InputWinsGame L ↔
      ∃ τ : InputStrategy I O, ∀ βs : ωSequence (OutputVal O), playOfInputStrategy τ βs ∈ L :=
  Iff.rfl

private theorem omega_take_succ {γ : Type*} (s : ωSequence γ) (k : ℕ) :
    s.take (k + 1) = s.take k ++ [s k] := by
  simp [ωSequence.take]

private theorem omega_take_map {α β : Type*} (f : α → β) (s : ωSequence α) (n : ℕ) :
    (s.map f).take n = (s.take n).map f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [omega_take_succ (s.map f) m, omega_take_succ s m, List.map_append, List.map_singleton, ih]
    rfl

private def mutualPrefix {I O : Type*} (σ : OutputStrategy I O) (τ : InputStrategy I O) :
    ℕ → List (IOVal I O)
  | 0 => []
  | n + 1 =>
    let h := mutualPrefix σ τ n
    let α := τ (h.map Prod.snd)
    let β := σ (h.map Prod.fst) α
    h ++ [(α, β)]

private def mutualStep {I O : Type*} (σ : OutputStrategy I O) (τ : InputStrategy I O)
    (n : ℕ) : IOVal I O :=
  let h := mutualPrefix σ τ n
  let α := τ (h.map Prod.snd)
  (α, σ (h.map Prod.fst) α)

private theorem take_mutualStep {I O : Type*} (σ : OutputStrategy I O)
    (τ : InputStrategy I O) (n : ℕ) :
    (⟨mutualStep σ τ⟩ : ωSequence (IOVal I O)).take n = mutualPrefix σ τ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [omega_take_succ, ih]
    rfl

/-- Both players cannot simultaneously have winning strategies for complementary payoff sets. -/
theorem not_both_win {I O : Type*} {L : Set (ωSequence (IOVal I O))}
    (hin : InputWinsGame Lᶜ) : ¬ OutputWinsGame L := by
  rintro ⟨σ, hσ⟩
  rcases hin with ⟨τ, hτ⟩
  let w : ωSequence (IOVal I O) := ⟨mutualStep σ τ⟩
  let αs : ωSequence (InputVal I) := w.map Prod.fst
  let βs : ωSequence (OutputVal O) := w.map Prod.snd
  have htake_fst : ∀ n, αs.take n = (mutualPrefix σ τ n).map Prod.fst := by
    intro n
    rw [omega_take_map Prod.fst w n, take_mutualStep σ τ n]
  have htake_snd : ∀ n, βs.take n = (mutualPrefix σ τ n).map Prod.snd := by
    intro n
    rw [omega_take_map Prod.snd w n, take_mutualStep σ τ n]
  have hw_out : playOfOutputStrategy σ αs = w := by
    refine DFunLike.ext _ _ fun n ↦ ?_
    rw [playOfOutputStrategy_apply, htake_fst n]
    rfl
  have hw_in : playOfInputStrategy τ βs = w := by
    refine DFunLike.ext _ _ fun n ↦ ?_
    rw [playOfInputStrategy_apply, htake_snd n]
    rfl
  have h1 : w ∈ L := hw_out ▸ hσ αs
  have h2 : w ∉ L := hw_in ▸ hτ βs
  exact h2 h1

/-- Inductive relation `A.HasRunVisits p ws q c`: there is a finite run of `A.toBuchi` starting at
`p`, reading `ws`, ending at `q`, and visiting `A.buchi` exactly `c` times at steps `≥ 1`. -/
inductive SymbolicBuchi.HasRunVisits {I O Q : Type*} (A : SymbolicBuchi I O Q) :
    Q → List (IOVal I O) → Q → ℕ → Prop
  | nil (p : Q) : A.HasRunVisits p [] p 0
  | cons {p q r : Q} {w : IOVal I O} {ws : List (IOVal I O)} {c : ℕ} :
      A.toBuchi.Tr p w q →
      A.HasRunVisits q ws r c →
      A.HasRunVisits p (w :: ws) r (c + by classical exact if q ∈ A.buchi then 1 else 0)

/-- Appending one transition to a finite run adds `χ_B(r)` to the Büchi visit count. -/
theorem SymbolicBuchi.HasRunVisits.snoc {I O Q : Type*} {A : SymbolicBuchi I O Q}
    {p q r : Q} {ws : List (IOVal I O)} {w : IOVal I O} {c : ℕ}
    (hrun : A.HasRunVisits p ws q c) (htr : A.toBuchi.Tr q w r) :
    A.HasRunVisits p (ws ++ [w]) r (c + by classical exact if r ∈ A.buchi then 1 else 0) := by
  classical
  induction hrun with
  | nil p =>
    simpa using SymbolicBuchi.HasRunVisits.cons htr (SymbolicBuchi.HasRunVisits.nil r)
  | @cons p q' r' w' ws' c' h1 h2 ih =>
    have hstep := SymbolicBuchi.HasRunVisits.cons h1 (ih htr)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep

/-- Splitting a finite run over `ws ++ [w]` at the final transition. -/
theorem SymbolicBuchi.hasRunVisits_append_singleton_iff {I O Q : Type*}
    {A : SymbolicBuchi I O Q} {p r : Q} {ws : List (IOVal I O)} {w : IOVal I O} {c : ℕ} :
    A.HasRunVisits p (ws ++ [w]) r c ↔
      ∃ q c', A.HasRunVisits p ws q c' ∧ A.toBuchi.Tr q w r ∧
        c = c' + by classical exact if r ∈ A.buchi then 1 else 0 := by
  classical
  constructor
  · intro h
    induction ws generalizing p c with
    | nil =>
      cases h with
      | cons htr hrest =>
        cases hrest with
        | nil => exact ⟨p, 0, SymbolicBuchi.HasRunVisits.nil p, htr, by omega⟩
    | cons u us ih =>
      cases h with
      | cons htr hrest =>
        rcases ih hrest with ⟨q, c', hrun, hlast, hc⟩
        refine ⟨q, c' + (if _ ∈ A.buchi then 1 else 0),
          SymbolicBuchi.HasRunVisits.cons htr hrun, hlast, by omega⟩
  · rintro ⟨q, c', hrun, hlast, rfl⟩
    exact hrun.snoc hlast

/-- The output player wins the `k`-co-Büchi safety game on `A` iff she has a strategy ensuring
every finite run from `A.init` visits `A.buchi` at most `k` times (`main.tex:164-175`). -/
def SymbolicBuchi.OutputWinsKCoBuchi {I O Q : Type*} (A : SymbolicBuchi I O Q) (k : ℕ) : Prop :=
  ∃ σ : OutputStrategy I O, ∀ (αs : ωSequence (InputVal I)) (n : ℕ) (q : Q) (c : ℕ),
    A.HasRunVisits A.init ((playOfOutputStrategy σ αs).take n) q c → c ≤ k

/-- Characterization of `OutputWinsKCoBuchi`. -/
theorem SymbolicBuchi.outputWinsKCoBuchi_iff {I O Q : Type*} (A : SymbolicBuchi I O Q) {k : ℕ} :
    A.OutputWinsKCoBuchi k ↔
      ∃ σ : OutputStrategy I O, ∀ (αs : ωSequence (InputVal I)) (n : ℕ) (q : Q) (c : ℕ),
        A.HasRunVisits A.init ((playOfOutputStrategy σ αs).take n) q c → c ≤ k := by rfl

/-- The input player wins the `k`-co-Büchi reachability game on `A` iff he has a Moore strategy
forcing a run from `A.init` that visits `A.buchi` strictly more than `k` times. -/
def SymbolicBuchi.InputWinsKCoBuchi {I O Q : Type*} (A : SymbolicBuchi I O Q) (k : ℕ) : Prop :=
  ∃ τ : InputStrategy I O, ∀ βs : ωSequence (OutputVal O),
    ∃ (n : ℕ) (q : Q) (c : ℕ),
      A.HasRunVisits A.init ((playOfInputStrategy τ βs).take n) q c ∧ k < c

/-- Finite IO prefix generated by an output strategy `σ` on a finite list of inputs `h`. -/
def prefixOfOutputStrategy {I O : Type*} (σ : OutputStrategy I O) :
    List (InputVal I) → List (IOVal I O)
  | [] => []
  | α :: rest =>
    (α, σ [] α) :: (prefixOfOutputStrategy (fun h x ↦ σ (α :: h) x) rest)

private theorem prefixOfOutputStrategy_snoc {I O : Type*} (σ : OutputStrategy I O)
    (h : List (InputVal I)) (α : InputVal I) :
    prefixOfOutputStrategy σ (h ++ [α]) = prefixOfOutputStrategy σ h ++ [(α, σ h α)] := by
  induction h generalizing σ with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.cons_append, prefixOfOutputStrategy, List.cons.injEq, true_and]
    exact ih (fun h' x ↦ σ (a :: h') x)

private theorem take_playOfOutputStrategy {I O : Type*} (σ : OutputStrategy I O)
    (αs : ωSequence (InputVal I)) (n : ℕ) :
    (playOfOutputStrategy σ αs).take n = prefixOfOutputStrategy σ (αs.take n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [omega_take_succ (playOfOutputStrategy σ αs) m, omega_take_succ αs m,
      prefixOfOutputStrategy_snoc, ih]
    rfl

private theorem prefixOfOutputStrategy_eq_take {I O : Type*} (σ : OutputStrategy I O)
    (h : List (InputVal I)) :
    let αs : ωSequence (InputVal I) :=
      ⟨fun n ↦ h.getD n (fun _ ↦ false)⟩
    (playOfOutputStrategy σ αs).take h.length = prefixOfOutputStrategy σ h := by
  dsimp only
  rw [take_playOfOutputStrategy]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp [hi2]

/-- **Exact Game Characterization of `BackwardRealizability` (`main.tex:164-175`)**:
for any `k > 0`, `A.BackwardRealizability k` holds if and only if the output player wins the
`k`-co-Büchi safety game on `A`. -/
theorem SymbolicBuchi.backwardRealizability_iff_outputWinsKCoBuchi {I O Q : Type*}
    (A : SymbolicBuchi I O Q) {k : ℕ} (hk : 0 < k) :
    A.BackwardRealizability k ↔ A.OutputWinsKCoBuchi k := by
  classical
  rw [A.backwardRealizability_iff]
  constructor
  · rintro ⟨_, v₀, hv₀S, hv₀_nonneg⟩
    let S := A.cpreStar (safeSet Q k)
    have hstep_exists : ∀ (v : Vec Q k), v ∈ S → ∀ α : InputVal I,
        ∃ (β : OutputVal O) (v' : Vec Q k), v' ∈ S ∧ v ≤ A.bwdVec v' {(α, β)} := by
      intro v hv α
      have hv' : v ∈ A.cpreDown ({α} : InputExpr I) S := by
        rw [A.cpreDown_cpreStar_eq _ (isPureInput_iff.mpr ⟨α, rfl⟩)]
        exact hv
      rcases A.mem_cpreDown_iff.mp hv' with ⟨_, x, hxp, hix, v', hv'S, hvv'⟩
      rcases isPureIO_iff.mp hxp with ⟨⟨α', β⟩, rfl⟩
      have hα' : α' = α := Set.mem_singleton_iff.mp (inputCompatibleIO_singleton.mp hix)
      subst hα'
      exact ⟨β, v', hv'S, hvv'⟩
    let nextPair : (v : {v : Vec Q k // v ∈ S}) → InputVal I →
        OutputVal O × {v : Vec Q k // v ∈ S} := fun ⟨v, hv⟩ α ↦
      let β := Classical.choose (hstep_exists v hv α)
      let hβ := Classical.choose_spec (hstep_exists v hv α)
      (β, ⟨Classical.choose hβ, (Classical.choose_spec hβ).1⟩)
    have hnext_le : ∀ (v : {v : Vec Q k // v ∈ S}) (α : InputVal I),
        v.1 ≤ A.bwdVec (nextPair v α).2.1 {(α, (nextPair v α).1)} := fun ⟨v, hv⟩ α ↦
      (Classical.choose_spec (Classical.choose_spec (hstep_exists v hv α))).2
    let runState : List (InputVal I) → {v : Vec Q k // v ∈ S} :=
      fun h ↦ h.foldl (fun st α ↦ (nextPair st α).2) ⟨v₀, hv₀S⟩
    let σ : OutputStrategy I O := fun h α ↦ (nextPair (runState h) α).1
    refine ⟨σ, ?_⟩
    have hinv : ∀ (h : List (InputVal I)) (q : Q) (c : ℕ),
        A.HasRunVisits A.init (prefixOfOutputStrategy σ h) q c →
        (v₀ A.init).val + (c : ℤ) ≤ ((runState h).1 q).val := by
      intro h
      induction h using List.reverseRecOn with
      | nil =>
        intro q c hrun
        cases hrun with
        | nil => simp [runState]
      | append_singleton tl α ih =>
        intro q c hrun
        rw [prefixOfOutputStrategy_snoc] at hrun
        rcases A.hasRunVisits_append_singleton_iff.mp hrun with ⟨p, c', hrun', htr, rfl⟩
        have ihp := ih p c' hrun'
        have hioact : (p, q) ∈ A.ioact ({(α, σ tl α)} : IOExpr I O) := by
          rcases A.toBuchi_tr_iff.mp htr with ⟨y, hty, hwy⟩
          exact A.mem_ioact_iff.mpr ⟨y, hty, compatible_singleton_left.mpr hwy⟩
        have hstep_le : (runState tl).1 p ≤
            clampedSub ((runState (tl ++ [α])).1 q) (decide (q ∈ A.buchi)) := by
          have h1 := hnext_le (runState tl) α
          rw [A.bwdVec_eq_bwdAction] at h1
          have h2 := (A.le_bwdAction_iff.mp (h1 p)) q hioact
          have hrs : runState (tl ++ [α]) = (nextPair (runState tl) α).2 := by
            simp [runState, List.foldl_append]
          simpa [hrs] using h2
        have hnonneg : 0 ≤ ((runState tl).1 p).val := by omega
        have harith := le_clampedSub_of_nonneg hnonneg hstep_le
        by_cases hqB : q ∈ A.buchi
        · simp only [hqB, decide_true, ↓reduceIte] at harith ⊢
          omega
        · simp only [hqB, decide_false, Bool.false_eq_true, ↓reduceIte] at harith ⊢
          omega
    intro αs n q c hrun
    rw [take_playOfOutputStrategy] at hrun
    have hbound := hinv (αs.take n) q c hrun
    have hle_k := ((runState (αs.take n)).1 q).le_bound
    omega
  · rintro ⟨σ, hσ⟩
    refine ⟨hk, ?_⟩
    have hvisit_le : ∀ (h : List (InputVal I)) (q : Q) (c : ℕ),
        A.HasRunVisits A.init (prefixOfOutputStrategy σ h) q c → c ≤ k := by
      intro h q c hrun
      let αs : ωSequence (InputVal I) := ⟨fun n ↦ h.getD n (fun _ ↦ false)⟩
      have heq : (playOfOutputStrategy σ αs).take h.length = prefixOfOutputStrategy σ h :=
        prefixOfOutputStrategy_eq_take σ h
      exact hσ αs h.length q c (heq.symm ▸ hrun)
    let visitFinset (h : List (InputVal I)) (q : Q) : Finset ℕ :=
      (Finset.range (k + 1)).filter fun c ↦ A.HasRunVisits A.init (prefixOfOutputStrategy σ h) q c
    let histVec (h : List (InputVal I)) : Vec Q k := fun q ↦
      if hne : (visitFinset h q).Nonempty then
        let m := (visitFinset h q).max' hne
        ⟨(m : ℤ), by omega, by
          have hm : m ∈ visitFinset h q := Finset.max'_mem _ hne
          have hlt : m < k + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          omega⟩
      else ⊥
    have hhist_ge : ∀ (h : List (InputVal I)) (q : Q) (c : ℕ),
        A.HasRunVisits A.init (prefixOfOutputStrategy σ h) q c →
        (c : ℤ) ≤ (histVec h q).val := by
      intro h q c hrun
      have hc : c ∈ visitFinset h q :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hvisit_le h q c hrun)), hrun⟩
      have hne : (visitFinset h q).Nonempty := ⟨c, hc⟩
      simp only [histVec, hne, ↓reduceDIte]
      exact Int.ofNat_le.mpr (Finset.le_max' _ c hc)
    let T : LowerSet (Vec Q k) := lowerClosure (Set.range histVec)
    have hT_le : T ≤ A.cpreStar (safeSet Q k) := by
      refine A.le_cpreStar (by rw [safeSet_eq_top]; exact le_top) fun i hi ↦ ?_
      rcases isPureInput_iff.mp hi with ⟨α, rfl⟩
      intro u hu
      rcases mem_lowerClosure.mp hu with ⟨_, ⟨h, rfl⟩, huh⟩
      let w : IOVal I O := (α, σ h α)
      refine A.mem_cpreDown_iff.mpr ⟨hu, {w}, isPureIO_iff.mpr ⟨w, rfl⟩,
        inputCompatibleIO_singleton.mpr (Set.mem_singleton α), histVec (h ++ [α]),
        subset_lowerClosure ⟨h ++ [α], rfl⟩, le_trans huh ?_⟩
      intro p
      rw [A.bwdVec_eq_bwdAction, A.le_bwdAction_iff]
      intro q hpq
      by_cases hne : (visitFinset h p).Nonempty
      · set m := (visitFinset h p).max' hne
        have hm_run : A.HasRunVisits A.init (prefixOfOutputStrategy σ h) p m :=
          (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
        have htr : A.toBuchi.Tr p w q := by
          rcases A.mem_ioact_iff.mp hpq with ⟨y, hty, hc⟩
          exact A.toBuchi_tr_iff.mpr ⟨y, hty, compatible_singleton_left.mp hc⟩
        have hrun' : A.HasRunVisits A.init (prefixOfOutputStrategy σ (h ++ [α])) q
            (m + if q ∈ A.buchi then 1 else 0) := by
          rw [prefixOfOutputStrategy_snoc]
          exact hm_run.snoc htr
        have hge := hhist_ge (h ++ [α]) q _ hrun'
        have hval_p : (histVec h p).val = (m : ℤ) := by
          simp only [histVec, hne, ↓reduceDIte, m]
        have hnonneg : 0 ≤ (histVec h p).val := by rw [hval_p]; omega
        rw [le_clampedSub_iff_of_nonneg hnonneg, hval_p]
        by_cases hqB : q ∈ A.buchi
        · simp only [hqB, decide_true, ↓reduceIte] at hge ⊢
          omega
        · simp only [hqB, decide_false, Bool.false_eq_true, ↓reduceIte] at hge ⊢
          omega
      · simp only [histVec, hne, ↓reduceDIte]
        exact bot_le
    refine ⟨histVec [], hT_le (subset_lowerClosure ⟨[], rfl⟩), ?_⟩
    exact le_trans (by omega : (0 : ℤ) ≤ (0 : ℕ))
      (hhist_ge [] A.init 0 (SymbolicBuchi.HasRunVisits.nil A.init))

/-- **Soundness for Gale–Stewart Realizability (`main.tex:172-175`)**: if
`A.BackwardRealizability k` holds for any `k`, then the output player wins the Gale–Stewart game
with payoff set the complement of the language of `A`. -/
theorem SymbolicBuchi.backwardRealizability_implies_outputWinsGame {I O Q : Type*}
    (A : SymbolicBuchi I O Q) {k : ℕ} (h : A.BackwardRealizability k) :
    OutputWinsGame (ωAcceptor.language A.toBuchi).toSetᶜ := by
  classical
  have hk : 0 < k := (A.backwardRealizability_iff.mp h).1
  rcases (A.backwardRealizability_iff_outputWinsKCoBuchi hk).mp h with ⟨σ, hσ⟩
  refine ⟨σ, fun αs hacc ↦ ?_⟩
  rcases hacc with ⟨ss, hrun, hinf⟩
  rw [SymbolicBuchi.toBuchi_accept] at hinf
  have hprefix_count : ∀ n : ℕ,
      A.HasRunVisits A.init ((playOfOutputStrategy σ αs).take n) (ss n)
        ((Finset.range n).filter fun t ↦ ss (t + 1) ∈ A.buchi).card := by
    intro n
    induction n with
    | zero =>
      have h0 : ss 0 = A.init := by
        have hs := hrun.start
        rw [SymbolicBuchi.toBuchi_start] at hs
        exact Set.mem_singleton_iff.mp hs
      rw [h0]
      exact SymbolicBuchi.HasRunVisits.nil A.init
    | succ m ih =>
      rw [omega_take_succ, Finset.range_add_one, Finset.filter_insert]
      have hstep := ih.snoc (hrun.trans m)
      have hnotmem : m ∉ (Finset.range m).filter fun t ↦ ss (t + 1) ∈ A.buchi := by
        simp
      by_cases hmB : ss (m + 1) ∈ A.buchi
      · simp only [hmB, ↓reduceIte, Finset.card_insert_of_notMem hnotmem] at hstep ⊢
        exact hstep
      · simp only [hmB, ↓reduceIte, Nat.add_zero] at hstep ⊢
        exact hstep
  have hex_big : ∀ m : ℕ, ∃ n : ℕ,
      m ≤ ((Finset.range n).filter fun t ↦ ss (t + 1) ∈ A.buchi).card := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ r ihr =>
      rcases ihr with ⟨n, hn⟩
      rcases (Filter.frequently_atTop.mp hinf) (n + 1) with ⟨j, hj_ge, hjB⟩
      refine ⟨j, ?_⟩
      have hsub : (Finset.range n).filter (fun t ↦ ss (t + 1) ∈ A.buchi) ⊂
          (Finset.range j).filter (fun t ↦ ss (t + 1) ∈ A.buchi) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨j - 1, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_range]
            have hj1 : j - 1 + 1 = j := by omega
            exact ⟨by omega, hj1 ▸ hjB⟩
          · rw [Finset.mem_filter, Finset.mem_range]
            intro ⟨hlt, _⟩
            omega
        · intro t ht
          rw [Finset.mem_filter, Finset.mem_range] at ht ⊢
          exact ⟨by omega, ht.2⟩
      have hlt := Finset.card_lt_card hsub
      omega
  rcases hex_big (k + 1) with ⟨n, hn⟩
  have hle := hσ αs n (ss n) _ (hprefix_count n)
  omega

/-- A finite-memory Mealy controller with memory type `M`. -/
structure FiniteMemoryStrategy (I O M : Type*) where
  /-- Initial memory state. -/
  init : M
  /-- Memory transition function. -/
  step : M → InputVal I → M
  /-- Output function reacting to current memory state and input. -/
  out : M → InputVal I → OutputVal O

/-- Memory state reached by a finite-memory strategy after input prefix `h`. -/
def FiniteMemoryStrategy.runMem {I O M : Type*} (S : FiniteMemoryStrategy I O M)
    (h : List (InputVal I)) : M :=
  h.foldl S.step S.init

/-- The `OutputStrategy` induced by a `FiniteMemoryStrategy`. -/
def FiniteMemoryStrategy.toOutputStrategy {I O M : Type*} (S : FiniteMemoryStrategy I O M) :
    OutputStrategy I O :=
  fun h α ↦ S.out (S.runMem h) α

private theorem mod_succ_eq_ite {r d : ℕ} (hd : 0 < d) :
    (r + 1) % d = if r % d + 1 = d then 0 else r % d + 1 := by
  by_cases hwrap : r % d + 1 = d
  · simp only [hwrap, ↓reduceIte]
    have hdiv : r + 1 = d * (r / d + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have h := Nat.div_add_mod r d
      omega
    rw [hdiv, Nat.mul_mod_right]
  · simp only [hwrap, ↓reduceIte]
    have hlt : r % d + 1 < d := by
      have := Nat.mod_lt r hd
      omega
    have h1 : r + 1 = d * (r / d) + (r % d + 1) := by
      have h := Nat.div_add_mod r d
      omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- **Finite-memory completeness (`main.tex:172-175`)**: if the output player wins the Gale–Stewart
game `(ωAcceptor.language A.toBuchi).toSetᶜ` via a finite-memory controller `S` on finite `Q` and
`M`, then `A.BackwardRealizability (max 1 (Fintype.card Q * Fintype.card M))` holds. -/
theorem SymbolicBuchi.finiteMemory_outputWinsGame_implies_backwardRealizability
    {I O Q M : Type*} [Fintype Q] [Fintype M]
    (A : SymbolicBuchi I O Q) (S : FiniteMemoryStrategy I O M)
    (hwin : ∀ αs : ωSequence (InputVal I),
      playOfOutputStrategy S.toOutputStrategy αs ∉ (ωAcceptor.language A.toBuchi).toSet) :
    A.BackwardRealizability (max 1 (Fintype.card Q * Fintype.card M)) := by
  classical
  have hk : 0 < max 1 (Fintype.card Q * Fintype.card M) :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  rw [A.backwardRealizability_iff_outputWinsKCoBuchi hk]
  refine ⟨S.toOutputStrategy, fun αs n q c hrun ↦ ?_⟩
  by_contra hgt
  have hbig : Fintype.card Q * Fintype.card M < c := by omega
  have hExtract : ∀ (p r : Q) (ws : List (IOVal I O)) (d : ℕ),
      A.HasRunVisits p ws r d →
      ∃ qs : ℕ → Q, qs 0 = p ∧ qs ws.length = r ∧
        (∀ i (hi : i < ws.length), A.toBuchi.Tr (qs i) ws[i] (qs (i + 1))) ∧
        ((Finset.range ws.length).filter fun i ↦ qs (i + 1) ∈ A.buchi).card = d := by
    intro p r ws d hr
    induction hr with
    | nil p =>
      exact ⟨fun _ ↦ p, rfl, rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, by simp⟩
    | @cons p q' r' w' ws' d' h1 h2 ih =>
      rcases ih with ⟨qs, hq0, hqn, htr, hcard⟩
      let qs' : ℕ → Q := fun i ↦ match i with | 0 => p | j + 1 => qs j
      refine ⟨qs', rfl, by simpa [qs'] using hqn, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa [qs', hq0] using h1
        | succ j => exact htr j (Nat.lt_of_succ_lt_succ hi)
      · have hcard' :
            ((Finset.range (ws'.length + 1)).filter fun i ↦ qs' (i + 1) ∈ A.buchi).card =
            ((Finset.range ws'.length).filter fun i ↦ qs (i + 1) ∈ A.buchi).card +
              (if q' ∈ A.buchi then 1 else 0) := by
          have hbij : ((Finset.range (ws'.length + 1)).filter fun i ↦ qs' (i + 1) ∈ A.buchi) =
              (if q' ∈ A.buchi then {0} else ∅) ∪
              ((Finset.range ws'.length).filter fun j ↦ qs (j + 1) ∈ A.buchi).map
                ⟨Nat.succ, Nat.succ_injective⟩ := by
            ext i
            cases i with
            | zero =>
              by_cases hq' : q' ∈ A.buchi <;> simp [qs', hq0, hq']
            | succ j =>
              by_cases hq' : q' ∈ A.buchi <;> simp [qs', hq']
          rw [hbij, Finset.card_union_of_disjoint]
          · rw [Finset.card_map]
            by_cases hq' : q' ∈ A.buchi <;> simp [hq', Nat.add_comm]
          · by_cases hq' : q' ∈ A.buchi <;> simp [hq']
        simpa [List.length_cons, hcard] using hcard'
  rcases hExtract A.init q ((playOfOutputStrategy S.toOutputStrategy αs).take n) c hrun with
    ⟨qs, hq0, _, htr, hcard⟩
  have hlen : ((playOfOutputStrategy S.toOutputStrategy αs).take n).length = n := by simp
  rw [hlen] at hcard
  let hits := (Finset.range n).filter fun i ↦ qs (i + 1) ∈ A.buchi
  have hcard_lt : Fintype.card (Q × M) < Fintype.card hits := by
    rw [Fintype.card_prod, Fintype.card_coe]
    exact hcard.symm ▸ hbig
  let tag : hits → Q × M := fun i ↦ (qs (i.1 + 1), S.runMem (αs.take (i.1 + 1)))
  rcases Fintype.exists_ne_map_eq_of_card_lt tag hcard_lt with ⟨i₁, i₂, hne, heq⟩
  have hneq : i₁.1 ≠ i₂.1 := fun h ↦ hne (Subtype.ext h)
  wlog hlt : i₁.1 < i₂.1 generalizing i₁ i₂
  · exact this i₂ i₁ hne.symm heq.symm hneq.symm (by omega)
  let a := i₁.1 + 1
  let b := i₂.1 + 1
  have hab : a < b := Nat.add_lt_add_right hlt 1
  have hbn : b ≤ n := by
    have hmem : i₂.1 < n := Finset.mem_range.mp (Finset.mem_filter.mp i₂.2).1
    omega
  have hq_eq : qs a = qs b := congrArg Prod.fst heq
  have hm_eq : S.runMem (αs.take a) = S.runMem (αs.take b) := congrArg Prod.snd heq
  have hqB : qs a ∈ A.buchi := (Finset.mem_filter.mp i₁.2).2
  let d := b - a
  have hd_pos : 0 < d := by omega
  let idx (t : ℕ) : ℕ := if t < a then t else a + (t - a) % d
  have hidx_lt : ∀ t, idx t < b := by
    intro t
    by_cases ht : t < a
    · simp only [idx, ht, ↓reduceIte]; omega
    · simp only [idx, ht, ↓reduceIte]
      have hmod := Nat.mod_lt (t - a) hd_pos
      omega
  have hidx_step : ∀ t, idx (t + 1) = idx t + 1 ∨ (idx t + 1 = b ∧ idx (t + 1) = a) := by
    intro t
    by_cases h1 : t + 1 < a
    · left
      have h0 : t < a := by omega
      simp [idx, h0, h1]
    · by_cases h0 : t < a
      · left
        have ht_eq : t + 1 = a := by omega
        simp [idx, h0, ht_eq]
      · have hsub : t + 1 - a = (t - a) + 1 := by omega
        by_cases hwrap : (t - a) % d + 1 = d
        · right
          refine ⟨?_, ?_⟩
          · simp only [idx, h0, ↓reduceIte]
            omega
          · simp [idx, h1, hsub, mod_succ_eq_ite hd_pos, hwrap]
        · left
          simp only [idx, h0, h1, ↓reduceIte, hsub, mod_succ_eq_ite hd_pos, hwrap]
          omega
  let αs' : ωSequence (InputVal I) := ⟨fun t ↦ αs (idx t)⟩
  let ss' : ωSequence Q := ⟨fun t ↦ qs (idx t)⟩
  have hmem_inv : ∀ t : ℕ, S.runMem (αs'.take t) = S.runMem (αs.take (idx t)) := by
    intro t
    induction t with
    | zero =>
      have ha : 0 < a := by omega
      simp [idx, ha, ωSequence.take, FiniteMemoryStrategy.runMem]
    | succ t ih =>
      rw [omega_take_succ αs' t, FiniteMemoryStrategy.runMem, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      change S.step (S.runMem (αs'.take t)) (αs (idx t)) = S.runMem (αs.take (idx (t + 1)))
      rw [ih]
      have hstep_orig : S.step (S.runMem (αs.take (idx t))) (αs (idx t)) =
          S.runMem (αs.take (idx t + 1)) := by
        rw [FiniteMemoryStrategy.runMem, FiniteMemoryStrategy.runMem,
          omega_take_succ αs (idx t), List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep_orig]
      rcases hidx_step t with hsucc | ⟨hb_eq, ha_eq⟩
      · rw [hsucc]
      · rw [hb_eq, ha_eq, hm_eq]
  apply hwin αs'
  refine ⟨ss', ⟨?_, ?_⟩, ?_⟩
  · have ha : 0 < a := by omega
    rw [SymbolicBuchi.toBuchi_start, Set.mem_singleton_iff]
    change qs (idx 0) = A.init
    simp [idx, ha, hq0]
  · intro t
    have hlt_len : idx t < ((playOfOutputStrategy S.toOutputStrategy αs).take n).length := by
      rw [hlen]
      exact lt_of_lt_of_le (hidx_lt t) hbn
    have htr_t := htr (idx t) hlt_len
    have hget : ((playOfOutputStrategy S.toOutputStrategy αs).take n)[idx t]'hlt_len =
        (αs (idx t), S.out (S.runMem (αs.take (idx t))) (αs (idx t))) := by
      simp [playOfOutputStrategy, FiniteMemoryStrategy.toOutputStrategy]
    rw [hget] at htr_t
    have hplay_eq : playOfOutputStrategy S.toOutputStrategy αs' t =
        (αs (idx t), S.out (S.runMem (αs.take (idx t))) (αs (idx t))) := by
      change (αs (idx t), S.out (S.runMem (αs'.take t)) (αs (idx t))) = _
      rw [hmem_inv t]
    change A.toBuchi.Tr (qs (idx t)) (playOfOutputStrategy S.toOutputStrategy αs' t)
      (qs (idx (t + 1)))
    rw [hplay_eq]
    rcases hidx_step t with hsucc | ⟨hb_eq, ha_eq⟩
    · rw [hsucc]
      exact htr_t
    · rw [ha_eq, hq_eq, ← hb_eq]
      exact htr_t
  · rw [SymbolicBuchi.toBuchi_accept, Filter.frequently_atTop]
    intro N
    refine ⟨a + N * d, by nlinarith, ?_⟩
    change qs (idx (a + N * d)) ∈ A.buchi
    have hnotlt : ¬ (a + N * d < a) := by omega
    simp only [idx, hnotlt, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mul_mod_left, Nat.add_zero]
    exact hqB

/-- Small-`k` incompleteness (`main.tex:513-515`): a concrete 4-state automaton where the output
player wins the Gale–Stewart game (and `A.BackwardRealizability 2` holds), yet
`A.BackwardRealizability 1` is false. -/
theorem exists_outputWinsGame_and_not_backwardRealizability_one :
    ∃ (A : SymbolicBuchi Unit Empty (Fin 4)),
      OutputWinsGame (ωAcceptor.language A.toBuchi).toSetᶜ ∧
      A.BackwardRealizability 2 ∧
      ¬ A.BackwardRealizability 1 := by
  let A : SymbolicBuchi Unit Empty (Fin 4) :=
    { init := 0
      transitions := {(0, Set.univ, 1), (1, Set.univ, 2), (2, Set.univ, 3), (3, Set.univ, 3)}
      buchi := {1, 2} }
  have hreal2 : A.BackwardRealizability 2 := by
    rw [A.backwardRealizability_iff_outputWinsKCoBuchi (by omega : 0 < 2)]
    refine ⟨fun _ _ ↦ Empty.elim, fun αs n q c hrun ↦ ?_⟩
    have hbound : ∀ (p r : Fin 4) (ws : List (IOVal Unit Empty)) (d : ℕ),
        A.HasRunVisits p ws r d → d ≤ (if p = 0 then 2 else if p = 1 then 1 else 0) := by
      intro p r ws d hr
      induction hr with
      | nil p => omega
      | @cons p q' r' w ws' d' h1 h2 ih =>
        rcases A.toBuchi_tr_iff.mp h1 with ⟨y, hty, _⟩
        simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hty
        rcases hty with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
        · have h1B : (1 : Fin 4) ∈ A.buchi := by simp [A]
          simp [h1B] at ih ⊢
          omega
        · have h2B : (2 : Fin 4) ∈ A.buchi := by simp [A]
          simp [h2B] at ih ⊢
          omega
        · have h3notB : (3 : Fin 4) ∉ A.buchi := by simp [A]
          simp [h3notB] at ih ⊢
          omega
        · have h3notB : (3 : Fin 4) ∉ A.buchi := by simp [A]
          simp [h3notB] at ih ⊢
          omega
    have h := hbound 0 q _ c hrun
    simpa using h
  have hnot1 : ¬ A.BackwardRealizability 1 := by
    intro h1
    rcases (A.backwardRealizability_iff_outputWinsKCoBuchi Nat.zero_lt_one).mp h1 with ⟨σ, hσ⟩
    let αs : ωSequence (InputVal Unit) := ⟨fun _ _ ↦ true⟩
    let w₀ := playOfOutputStrategy σ αs 0
    let w₁ := playOfOutputStrategy σ αs 1
    have htake2 : (playOfOutputStrategy σ αs).take 2 = [w₀, w₁] := by
      rw [omega_take_succ, omega_take_succ]
      rfl
    have htr01 : A.toBuchi.Tr 0 w₀ 1 := A.toBuchi_tr_iff.mpr ⟨Set.univ, Or.inl rfl, Set.mem_univ _⟩
    have htr12 : A.toBuchi.Tr 1 w₁ 2 :=
      A.toBuchi_tr_iff.mpr ⟨Set.univ, Or.inr (Or.inl rfl), Set.mem_univ _⟩
    have hrun2 : A.HasRunVisits 0 [w₀, w₁] 2 2 := by
      have h1B : (1 : Fin 4) ∈ A.buchi := by simp [A]
      have h2B : (2 : Fin 4) ∈ A.buchi := by simp [A]
      have h := SymbolicBuchi.HasRunVisits.cons htr01
        (SymbolicBuchi.HasRunVisits.cons htr12 (SymbolicBuchi.HasRunVisits.nil 2))
      simpa [h1B, h2B] using h
    have hle := hσ αs 2 2 2 (htake2.symm ▸ hrun2)
    omega
  exact ⟨A, A.backwardRealizability_implies_outputWinsGame hreal2, hreal2, hnot1⟩

/-- **Safety-Game Determinacy of `k`-co-Büchi Games (`main.tex:172-175, 515-518`)**: for any
finite-state automaton `A` and `0 < k`, if the output player does not win the `k`-co-Büchi game
(equivalently `¬ A.BackwardRealizability k`), then the input player has a winning Moore strategy
forcing a run with strictly more than `k` visits to `B`. -/
theorem SymbolicBuchi.not_outputWinsKCoBuchi_implies_inputWinsKCoBuchi {I O Q : Type*}
    [Finite Q] (A : SymbolicBuchi I O Q) {k : ℕ} (hk : 0 < k)
    (hnot : ¬ A.OutputWinsKCoBuchi k) :
    A.InputWinsKCoBuchi k := by
  classical
  have _ : Fintype Q := Fintype.ofFinite Q
  have hnot_br : ¬ A.BackwardRealizability k :=
    fun h ↦ hnot ((A.backwardRealizability_iff_outputWinsKCoBuchi hk).mp h)
  let W (m : ℕ) : LowerSet (Vec Q k) := (A.cpreAll k)^[m] (safeSet Q k)
  have hW_zero : W 0 = safeSet Q k := rfl
  have hW_succ : ∀ m, W (m + 1) = A.cpreAll k (W m) := fun m ↦ Function.iterate_succ_apply' _ m _
  have hW_anti : ∀ m, W (m + 1) ≤ W m := fun m ↦ by
    rw [hW_succ]
    exact A.cpreAll_le (W m)
  have hW_le_of_le : ∀ {m n}, m ≤ n → W n ≤ W m := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact le_trans (hW_anti _) ih
  have hstar_le_W : ∀ m, A.cpreStar (safeSet Q k) ≤ W m := by
    intro m
    induction m with
    | zero => exact A.cpreStar_le (safeSet Q k)
    | succ r ih =>
      rw [hW_succ, A.cpreAll_apply]
      refine le_iInf₂ fun i hi ↦ ?_
      rw [← A.cpreDown_cpreStar_eq (safeSet Q k) hi]
      exact A.cpreDown_mono i ih
  have hW_eq_cpreStar : ∃ N : ℕ, W N = A.cpreStar (safeSet Q k) := by
    have hfix_ex : ∃ N ≤ (k + 2) ^ Fintype.card Q, W (N + 1) = W N := by
      by_contra hall
      push Not at hall
      have hstrict : ∀ m ≤ (k + 2) ^ Fintype.card Q,
          downsetCard (W (m + 1)) < downsetCard (W m) :=
        fun m hm ↦ downsetCard_lt_of_lt (lt_of_le_of_ne (hW_anti m) (hall m hm))
      have hdrop : ∀ m ≤ (k + 2) ^ Fintype.card Q + 1,
          downsetCard (W m) + m ≤ downsetCard (W 0) := by
        intro m hm
        induction m with
        | zero => simp
        | succ r ih =>
          have h1 := hstrict r (by omega)
          have h2 := ih (by omega)
          omega
      have hcard0 : downsetCard (W 0) ≤ (k + 2) ^ Fintype.card Q := downsetCard_le_pow (W 0)
      have hbot := hdrop ((k + 2) ^ Fintype.card Q + 1) le_rfl
      omega
    rcases hfix_ex with ⟨N, _, hfix⟩
    refine ⟨N, le_antisymm ?_ (hstar_le_W N)⟩
    refine A.le_cpreStar (hW_le_of_le (Nat.zero_le N)) fun i hi ↦ ?_
    have hle : A.cpreAll k (W N) ≤ A.cpreDown i (W N) := by
      rw [A.cpreAll_apply]
      exact iInf₂_le i hi
    rw [← hW_succ N, hfix] at hle
    exact hle
  rcases hW_eq_cpreStar with ⟨N, hWN⟩
  let vInit : Vec Q k := fun q ↦ if q = A.init then BoundedVal.zeroVal k else ⊥
  have hvInit_not_WN : vInit ∉ W N := by
    intro hmem
    rw [hWN] at hmem
    exact hnot_br (A.backwardRealizability_iff.mpr ⟨hk, vInit, hmem, by simp [vInit]⟩)
  let minRank (v : Vec Q k) (hv : v ∉ W N) : ℕ := Nat.find (⟨N, hv⟩ : ∃ r, v ∉ W r)
  have hminRank_not : ∀ (v : Vec Q k) (hv : v ∉ W N), v ∉ W (minRank v hv) :=
    fun v hv ↦ Nat.find_spec (⟨N, hv⟩ : ∃ r, v ∉ W r)
  have hminRank_le : ∀ (v : Vec Q k) (hv : v ∉ W N) (m : ℕ), v ∉ W m → minRank v hv ≤ m :=
    fun v hv m hm ↦ Nat.find_min' (⟨N, hv⟩ : ∃ r, v ∉ W r) hm
  have hminRank_pos : ∀ (v : Vec Q k) (hv : v ∉ W N), 0 < minRank v hv := by
    intro v hv
    by_contra h0
    have hr0 : minRank v hv = 0 := by omega
    have hnot := hminRank_not v hv
    rw [hr0, hW_zero, safeSet_eq_top] at hnot
    exact hnot trivial
  have hminRank_prev : ∀ (v : Vec Q k) (hv : v ∉ W N), v ∈ W (minRank v hv - 1) := by
    intro v hv
    by_contra hprev
    have hpos := hminRank_pos v hv
    exact Nat.find_min (⟨N, hv⟩ : ∃ r, v ∉ W r)
      (by omega : minRank v hv - 1 < minRank v hv) hprev
  have hpick_ex : ∀ (v : Vec Q k) (hv : v ∉ W N),
      ∃ α : InputVal I, v ∉ A.cpreDown ({α} : InputExpr I) (W (minRank v hv - 1)) := by
    intro v hv
    have hr_not := hminRank_not v hv
    have hr_pos := hminRank_pos v hv
    have hr_eq : W (minRank v hv) = A.cpreAll k (W (minRank v hv - 1)) := by
      have h1 : minRank v hv = (minRank v hv - 1) + 1 := by omega
      conv_lhs => rw [h1, hW_succ]
    rw [hr_eq, A.mem_cpreAll_iff] at hr_not
    push Not at hr_not
    rcases hr_not with ⟨i, hi, hnot_i⟩
    rcases isPureInput_iff.mp hi with ⟨α, rfl⟩
    exact ⟨α, hnot_i⟩
  let fwdStep (v : Vec Q k) (w : IOVal I O) : Option (Vec Q k) :=
    if hok : ∀ p q, 0 ≤ (v p).val → A.toBuchi.Tr p w q →
        (v p).val + (if q ∈ A.buchi then 1 else 0) ≤ k then
      some fun q ↦
        let S : Finset ℤ := (Finset.univ.filter fun p : Q ↦
            0 ≤ (v p).val ∧ A.toBuchi.Tr p w q).image
          fun p ↦ (v p).val + (if q ∈ A.buchi then 1 else 0)
        if hne : S.Nonempty then
          let m := S.max' hne
          ⟨m, by
            rcases Finset.mem_image.mp (Finset.max'_mem S hne) with ⟨p, hp, hpeq⟩
            have hp0 := (Finset.mem_filter.mp hp).2.1
            have hm_eq : m = (v p).val + (if q ∈ A.buchi then 1 else 0) := hpeq.symm
            omega, by
            rcases Finset.mem_image.mp (Finset.max'_mem S hne) with ⟨p, hp, hpeq⟩
            rcases (Finset.mem_filter.mp hp).2 with ⟨hp0, htr⟩
            have hm_eq : m = (v p).val + (if q ∈ A.buchi then 1 else 0) := hpeq.symm
            rw [hm_eq]
            exact hok p q hp0 htr⟩
        else ⊥
    else none
  have hfwd_le_bwd : ∀ (v v' : Vec Q k) (w : IOVal I O),
      fwdStep v w = some v' → v ≤ A.bwdVec v' {w} := by
    intro v v' w hsome p
    simp only [fwdStep] at hsome
    split_ifs at hsome with hok
    · cases hsome
      rw [A.bwdVec_eq_bwdAction, A.le_bwdAction_iff]
      intro q hpq
      have htr : A.toBuchi.Tr p w q := by
        rcases A.mem_ioact_iff.mp hpq with ⟨y, hty, hc⟩
        exact A.toBuchi_tr_iff.mpr ⟨y, hty, compatible_singleton_left.mp hc⟩
      by_cases hp0 : 0 ≤ (v p).val
      · rw [le_clampedSub_iff_of_nonneg hp0]
        set S : Finset ℤ := (Finset.univ.filter fun r : Q ↦
            0 ≤ (v r).val ∧ A.toBuchi.Tr r w q).image
          fun r ↦ (v r).val + (if q ∈ A.buchi then 1 else 0)
        have hmemS : (v p).val + (if q ∈ A.buchi then 1 else 0) ∈ S :=
          Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp0, htr⟩, rfl⟩
        have hne : S.Nonempty := ⟨_, hmemS⟩
        have hle := Finset.le_max' S _ hmemS
        rw [dite_eq_left_of_eq_true (eq_true hne)]
        dsimp only
        simp only [decide_eq_true_eq]
        exact hle
      · have hbot : v p = ⊥ := BoundedVal.ext (by
          rw [BoundedVal.bot_val]
          have := (v p).neg_one_le
          omega)
        rw [hbot]
        exact bot_le
  let chooseInput (st : Option (Vec Q k)) : InputVal I :=
    match st with
    | none => fun _ ↦ false
    | some v =>
      if hv : v ∉ W N then Classical.choose (hpick_ex v hv) else fun _ ↦ false
  let stepState (st : Option (Vec Q k)) (β : OutputVal O) : Option (Vec Q k) :=
    match st with
    | none => none
    | some v => fwdStep v (chooseInput (some v), β)
  let runSt (h : List (OutputVal O)) : Option (Vec Q k) :=
    h.foldl stepState (some vInit)
  let τ : InputStrategy I O := fun h ↦ chooseInput (runSt h)
  refine ⟨τ, fun βs ↦ ?_⟩
  have hrunSt_succ : ∀ m, runSt (βs.take (m + 1)) = stepState (runSt (βs.take m)) (βs m) := by
    intro m
    dsimp only [runSt]
    rw [omega_take_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hrealize : ∀ n : ℕ,
      (∀ v, runSt (βs.take n) = some v → ∀ q, 0 ≤ (v q).val →
        A.HasRunVisits A.init ((playOfInputStrategy τ βs).take n) q (v q).val.toNat) ∧
      (runSt (βs.take n) = none → ∃ m ≤ n, ∃ q c,
        A.HasRunVisits A.init ((playOfInputStrategy τ βs).take m) q c ∧ k < c) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun v hv q hq0 ↦ ?_, fun hnone ↦ by simp [runSt, ωSequence.take] at hnone⟩
      simp only [runSt, ωSequence.take, List.foldl_nil, Option.some.injEq] at hv
      subst hv
      by_cases hq : q = A.init
      · subst hq
        simpa [vInit] using SymbolicBuchi.HasRunVisits.nil A.init
      · simp [vInit, hq] at hq0
    | succ m ih =>
      rw [hrunSt_succ m]
      cases hprev : runSt (βs.take m) with
      | none =>
        refine ⟨fun _ h ↦ by simp [stepState] at h, fun _ ↦ ?_⟩
        rcases ih.2 hprev with ⟨r, hrm, q, c, hrun, hc⟩
        exact ⟨r, Nat.le_succ_of_le hrm, q, c, hrun, hc⟩
      | some v =>
        have hαm : playOfInputStrategy τ βs m = (chooseInput (some v), βs m) := by
          rw [playOfInputStrategy_apply]
          simp [τ, hprev]
        dsimp only [stepState, fwdStep]
        by_cases hok : ∀ p q, 0 ≤ (v p).val → A.toBuchi.Tr p (chooseInput (some v), βs m) q →
            (v p).val + (if q ∈ A.buchi then 1 else 0) ≤ k
        · rw [dite_eq_left_of_eq_true (eq_true hok)]
          refine ⟨fun v' hv' q hq0 ↦ ?_, fun h ↦ by simp at h⟩
          cases hv'
          dsimp only at hq0 ⊢
          set S : Finset ℤ := (Finset.univ.filter fun p : Q ↦
              0 ≤ (v p).val ∧ A.toBuchi.Tr p (chooseInput (some v), βs m) q).image
            fun p ↦ (v p).val + (if q ∈ A.buchi then 1 else 0)
          by_cases hne : S.Nonempty
          · rw [dite_eq_left_of_eq_true (eq_true hne)] at hq0 ⊢
            dsimp only at hq0 ⊢
            rcases Finset.mem_image.mp (Finset.max'_mem S hne) with ⟨p, hp, hpeq⟩
            rcases (Finset.mem_filter.mp hp).2 with ⟨hp0, htr⟩
            have hrunp := ih.1 v hprev p hp0
            rw [omega_take_succ, hαm]
            have hstep := hrunp.snoc htr
            have hnat : (S.max' hne).toNat =
                (v p).val.toNat + (if q ∈ A.buchi then 1 else 0) := by
              rw [← hpeq]
              by_cases hqB : q ∈ A.buchi
              · simp [hqB]; omega
              · simp [hqB]
            rw [hnat]
            exact hstep
          · rw [dite_eq_right_of_eq_false (eq_false hne)] at hq0
            rw [BoundedVal.bot_val] at hq0
            omega
        · rw [dite_eq_right_of_eq_false (eq_false hok)]
          refine ⟨fun _ h ↦ by simp at h, fun _ ↦ ?_⟩
          push Not at hok
          rcases hok with ⟨p, q, hp0, htr, hgt⟩
          have hrunp := ih.1 v hprev p hp0
          refine ⟨m + 1, le_rfl, q, (v p).val.toNat + (if q ∈ A.buchi then 1 else 0), ?_, ?_⟩
          · rw [omega_take_succ, hαm]
            exact hrunp.snoc htr
          · by_cases hqB : q ∈ A.buchi <;> simp [hqB] at hgt ⊢ <;> omega
  have hrank : ∀ n ≤ N, ∀ v, runSt (βs.take n) = some v → v ∉ W (N - n) := by
    intro n hn
    induction n with
    | zero =>
      intro v hv
      simp only [runSt, ωSequence.take, List.foldl_nil, Option.some.injEq] at hv
      subst hv
      simpa using hvInit_not_WN
    | succ m ih =>
      intro v' hv'
      rw [hrunSt_succ m] at hv'
      cases hprev : runSt (βs.take m) with
      | none => simp [hprev, stepState] at hv'
      | some v =>
        rw [hprev] at hv'
        have hv_not_Nm : v ∉ W (N - m) := ih (by omega) v hprev
        have hv_not_N : v ∉ W N := fun h ↦ hv_not_Nm (hW_le_of_le (Nat.sub_le N m) h)
        have hr_le : minRank v hv_not_N ≤ N - m := hminRank_le v hv_not_N (N - m) hv_not_Nm
        have hr_prev : v ∈ W (minRank v hv_not_N - 1) := hminRank_prev v hv_not_N
        have hnot_cpre := Classical.choose_spec (hpick_ex v hv_not_N)
        intro hv'_mem
        have hv'_in : v' ∈ W (minRank v hv_not_N - 1) :=
          hW_le_of_le (by omega : minRank v hv_not_N - 1 ≤ N - (m + 1)) hv'_mem
        have hle_bwd : v ≤ A.bwdVec v' {(chooseInput (some v), βs m)} :=
          hfwd_le_bwd v v' (chooseInput (some v), βs m) hv'
        have hα_eq : chooseInput (some v) = Classical.choose (hpick_ex v hv_not_N) := by
          simp [chooseInput, hv_not_N]
        rw [hα_eq] at hle_bwd
        exact hnot_cpre (A.mem_cpreDown_iff.mpr ⟨hr_prev,
          {(Classical.choose (hpick_ex v hv_not_N), βs m)},
          isPureIO_iff.mpr ⟨_, rfl⟩,
          inputCompatibleIO_singleton.mpr (Set.mem_singleton _), v', hv'_in, hle_bwd⟩)
  cases hN : runSt (βs.take N) with
  | none =>
    rcases (hrealize N).2 hN with ⟨m, _, q, c, hrun, hc⟩
    exact ⟨m, q, c, hrun, hc⟩
  | some v =>
    have hv_not := hrank N le_rfl v hN
    rw [Nat.sub_self, hW_zero, safeSet_eq_top] at hv_not
    exact (hv_not trivial).elim

/-! ## Unconditional Büchi–Landweber Completeness (`main.tex:172-175`) -/

private def FiniteMemoryStrategy.reindex {I O M M' : Type*} (S : FiniteMemoryStrategy I O M)
    (e : M ≃ M') : FiniteMemoryStrategy I O M' where
  init := e S.init
  step m α := e (S.step (e.symm m) α)
  out m α := S.out (e.symm m) α

private theorem FiniteMemoryStrategy.runMem_reindex {I O M M' : Type*}
    (S : FiniteMemoryStrategy I O M) (e : M ≃ M') (h : List (InputVal I)) :
    (S.reindex e).runMem h = e (S.runMem h) := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton tl α ih =>
    rw [FiniteMemoryStrategy.runMem, FiniteMemoryStrategy.runMem, List.foldl_append,
      List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil]
    change (S.reindex e).step ((S.reindex e).runMem tl) α = e (S.step (S.runMem tl) α)
    rw [ih]
    simp [FiniteMemoryStrategy.reindex]

private theorem FiniteMemoryStrategy.toOutputStrategy_reindex {I O M M' : Type*}
    (S : FiniteMemoryStrategy I O M) (e : M ≃ M') :
    (S.reindex e).toOutputStrategy = S.toOutputStrategy := by
  funext h α
  dsimp only [FiniteMemoryStrategy.toOutputStrategy]
  rw [FiniteMemoryStrategy.runMem_reindex]
  simp [FiniteMemoryStrategy.reindex]

private def gsArena (I O : Type*) : TurnArena (Option (OutputVal O) ⊕ InputVal I) where
  owner
    | Sum.inl _ => .adam
    | Sum.inr _ => .eve
  succs
    | Sum.inl _ => Set.range Sum.inr
    | Sum.inr _ => {u | ∃ β : OutputVal O, u = Sum.inl (some β)}

private theorem gsArena_isSinkFree (I O : Type*) : (gsArena I O).IsSinkFree := by
  rintro (o | _)
  · exact ⟨Sum.inr (fun _ ↦ false), fun _ ↦ false, rfl⟩
  · exact ⟨Sum.inl (some (fun _ ↦ false)), fun _ ↦ false, rfl⟩

private def gsEdgeLabel {I O : Type*} :
    (Option (OutputVal O) ⊕ InputVal I) → (Option (OutputVal O) ⊕ InputVal I) →
      Option (IOVal I O)
  | Sum.inr α, Sum.inl (some β) => some (α, β)
  | _, _ => none

private def stutterDPA {α S : Type*} (M₀ : DeterministicParityAutomaton α S) :
    DeterministicParityAutomaton (Option α) S where
  init := M₀.init
  step s
    | none => s
    | some a => M₀.step s a
  priority := M₀.priority

private theorem stutterDPA_run_eq {α S : Type*} (M₀ : DeterministicParityAutomaton α S)
    (v : ℕ → Option α) (w : ℕ → α)
    (h0 : ∀ t, v (2 * t) = none) (h1 : ∀ t, v (2 * t + 1) = some (w t)) (n : ℕ) :
    (stutterDPA M₀).run v n = M₀.run w (n / 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [DeterministicParityAutomaton.run_succ, ih]
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h2 : t + t = 2 * t := by omega
      rw [h2, h0 t]
      have hdiv1 : (2 * t + 1) / 2 = t := by omega
      have hdiv2 : (2 * t) / 2 = t := by omega
      rw [hdiv1, hdiv2]
      rfl
    · have h2 : (2 * t + 1) / 2 = t := by omega
      have h2s : (2 * t + 1 + 1) / 2 = t + 1 := by omega
      rw [h1 t, h2, h2s]
      rfl

private theorem stutterDPA_accepts_iff {α S : Type*} (M₀ : DeterministicParityAutomaton α S)
    (v : ℕ → Option α) (w : ℕ → α)
    (h0 : ∀ t, v (2 * t) = none) (h1 : ∀ t, v (2 * t + 1) = some (w t)) :
    (stutterDPA M₀).Accepts v ↔ M₀.Accepts w := by
  have hinf : (stutterDPA M₀).toParityGame.infOftenPriorities ((stutterDPA M₀).run v) =
      M₀.toParityGame.infOftenPriorities (M₀.run w) := by
    ext c
    simp only [ParityGame.mem_infOftenPriorities_iff,
      DeterministicParityAutomaton.toParityGame_priority, Filter.frequently_atTop]
    simp only [stutterDPA_run_eq M₀ v w h0 h1]
    dsimp only [stutterDPA]
    constructor
    · intro h N
      obtain ⟨n, hn, hc⟩ := h (2 * N)
      exact ⟨n / 2, by omega, hc⟩
    · intro h N
      obtain ⟨t, ht, hc⟩ := h N
      exact ⟨2 * t, by omega, by rwa [Nat.mul_div_cancel_left _ (by omega)]⟩
  simp only [DeterministicParityAutomaton.accepts_iff_toParityGame_eveWinsPlay,
    ParityGame.eveWinsPlay_iff, DeterministicParityAutomaton.minInfPriority_def,
    DeterministicParityAutomaton.infOftenPriorities_def]
  change ((stutterDPA M₀).toParityGame.infOftenPriorities ((stutterDPA M₀).run v)).Nonempty ∧
      Even (sInf ((stutterDPA M₀).toParityGame.infOftenPriorities ((stutterDPA M₀).run v))) ↔
    (M₀.toParityGame.infOftenPriorities (M₀.run w)).Nonempty ∧
      Even (sInf (M₀.toParityGame.infOftenPriorities (M₀.run w)))
  rw [hinf]

private theorem syncHistory_append_singleton {V α Q : Type*}
    (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q) :
    ∀ (hist : List V) (q : Q) (v v' : V),
      TurnArena.syncHistory edgeLabel M q (hist ++ [v]) v' =
        let res := TurnArena.syncHistory edgeLabel M q hist v
        (res.1 ++ [(v, res.2)], M.step res.2 (edgeLabel v v')) := by
  intro hist
  induction hist with
  | nil => intro q v v'; simp
  | cons u rest ih =>
    intro q v v'
    cases rest with
    | nil => simp
    | cons w tl =>
      rw [List.cons_append, List.cons_append, TurnArena.syncHistory_cons_cons,
        TurnArena.syncHistory_cons_cons]
      dsimp only
      have hcons : w :: (tl ++ [v]) = (w :: tl) ++ [v] := rfl
      rw [hcons, ih]
      rfl

private theorem syncHistory_map_range_snd {V α Q : Type*}
    (edgeLabel : V → V → α) (M : DeterministicParityAutomaton α Q) (play : ℕ → V) (n : ℕ) :
    (TurnArena.syncHistory edgeLabel M M.init ((List.range n).map play) (play n)).2 =
      M.run (fun k ↦ edgeLabel (play k) (play (k + 1))) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, syncHistory_append_singleton]
    dsimp only
    rw [ih, DeterministicParityAutomaton.run_succ]

private theorem gsArena_play_alt {I O : Type*}
    {play : ℕ → Option (OutputVal O) ⊕ InputVal I}
    (h0 : play 0 = Sum.inl none) (hplay : (gsArena I O).IsPlay play) :
    ∀ t : ℕ, (∃ o, play (2 * t) = Sum.inl o) ∧ (∃ α, play (2 * t + 1) = Sum.inr α) := by
  intro t
  induction t with
  | zero =>
    refine ⟨⟨none, h0⟩, ?_⟩
    have h1 := hplay 0
    rw [h0] at h1
    rcases h1 with ⟨α, hα⟩
    exact ⟨α, hα.symm⟩
  | succ t ih =>
    rcases ih.2 with ⟨α, hα⟩
    have h2 := hplay (2 * t + 1)
    rw [hα] at h2
    rcases h2 with ⟨β, hβ⟩
    have h3 := hplay (2 * t + 2)
    rw [hβ] at h3
    rcases h3 with ⟨α', hα'⟩
    exact ⟨⟨some β, hβ⟩, ⟨α', hα'.symm⟩⟩

private theorem extractInputs_map_range {I O : Type*}
    (play : ℕ → Option (OutputVal O) ⊕ InputVal I) (αs : ωSequence (InputVal I))
    (heven : ∀ t, ∃ o, play (2 * t) = Sum.inl o)
    (hodd : ∀ t, play (2 * t + 1) = Sum.inr (αs t)) :
    ∀ t : ℕ,
      (((List.range (2 * t + 1)).map play).filterMap fun v ↦
          match v with | Sum.inr α => some α | Sum.inl _ => none) =
        αs.take t := by
  intro t
  induction t with
  | zero =>
    rcases heven 0 with ⟨o, ho⟩
    simp [ωSequence.take, ho]
  | succ t ih =>
    have hlen : 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 := by omega
    rcases heven (t + 1) with ⟨o, ho⟩
    have hstep1 : (([Sum.inr (αs t)] : List (Option (OutputVal O) ⊕ InputVal I)).filterMap
        fun v ↦ match v with | Sum.inr α => some α | Sum.inl _ => none) = [αs t] := rfl
    have hstep2 : (([Sum.inl o] : List (Option (OutputVal O) ⊕ InputVal I)).filterMap
        fun v ↦ match v with | Sum.inr α => some α | Sum.inl _ => none) = [] := rfl
    rw [hlen, List.range_succ, List.range_succ, List.map_append, List.map_append,
      List.map_singleton, List.map_singleton, List.filterMap_append, List.filterMap_append,
      ih, show 2 * t + 1 + 1 = 2 * (t + 1) by omega, ho, hodd t, hstep1, hstep2,
      List.append_nil, omega_take_succ]

/-- **Büchi–Landweber Finite-Memory Completeness (`main.tex:172-175`)**: if the output player wins
the Gale–Stewart game `(ωAcceptor.language A.toBuchi).toSetᶜ` via any (possibly infinite-memory)
strategy on a finite symbolic Büchi automaton `A`, then she also has a winning finite-memory
controller `S : FiniteMemoryStrategy I O M` for some finite memory type `M`. -/
theorem SymbolicBuchi.outputWinsGame_implies_exists_finiteMemoryStrategy
    {I O Q : Type*} [Finite I] [Finite O] [Finite Q]
    (A : SymbolicBuchi I O Q)
    (hwin : OutputWinsGame (ωAcceptor.language A.toBuchi).toSetᶜ) :
    ∃ (M : Type) (_ : Fintype M) (S : FiniteMemoryStrategy I O M),
      ∀ αs : ωSequence (InputVal I),
        playOfOutputStrategy S.toOutputStrategy αs ∉ (ωAcceptor.language A.toBuchi).toSet := by
  classical
  have _ : Fintype I := Fintype.ofFinite I
  have _ : Fintype O := Fintype.ofFinite O
  have _ : Fintype Q := Fintype.ofFinite Q
  let succ : IOVal I O → Q → Finset Q := fun w q ↦ Finset.univ.filter (fun q' ↦ A.toBuchi.Tr q w q')
  let accept : Finset Q := Finset.univ.filter (fun q ↦ q ∈ A.buchi)
  let M₀ := nbaComplementDPA succ {A.init} accept
  let M := stutterDPA M₀
  let Obj : (ℕ → Option (OutputVal O) ⊕ InputVal I) → Prop :=
    fun play ↦ M.Accepts (fun n ↦ gsEdgeLabel (play n) (play (n + 1)))
  have hacc_iff : ∀ w : ωSequence (IOVal I O),
      M₀.Accepts (fun t ↦ w t) ↔ w ∉ (ωAcceptor.language A.toBuchi).toSet := by
    intro w
    rw [nbaComplementDPA_accepts_iff]
    constructor
    · rintro hno ⟨ss, hrun, hinf⟩
      apply hno
      refine ⟨ss, ?_, ?_, ?_⟩
      · have hs := hrun.start
        rw [A.toBuchi_start, Set.mem_singleton_iff] at hs
        simp [hs]
      · intro t
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrun.trans t⟩
      · rw [A.toBuchi_accept] at hinf
        simpa [accept] using hinf
    · rintro hnot ⟨ρ, h0, hstep, hinf⟩
      apply hnot
      refine ⟨⟨ρ⟩, ⟨?_, fun t ↦ ?_⟩, ?_⟩
      · rw [A.toBuchi_start, Set.mem_singleton_iff]
        simpa using h0
      · exact (Finset.mem_filter.mp (hstep t)).2
      · rw [A.toBuchi_accept]
        simpa [accept] using hinf
  have hWinsArena : (gsArena I O).WinsObjectiveFrom .eve Obj (Sum.inl none) := by
    rcases hwin with ⟨σ, hσ⟩
    let extractInputs : List (Option (OutputVal O) ⊕ InputVal I) → List (InputVal I) :=
      fun h ↦ h.filterMap fun v ↦ match v with | Sum.inr α => some α | Sum.inl _ => none
    let τ_eve : TurnArena.Strategy (Option (OutputVal O) ⊕ InputVal I) := fun hist u ↦
      match u with
      | Sum.inr α => Sum.inl (some (σ (extractInputs hist) α))
      | Sum.inl _ => Sum.inl none
    refine ⟨τ_eve, ?_, ?_⟩
    · rintro pref (o | α) _ hown
      · simp [gsArena] at hown
      · exact ⟨σ (extractInputs pref) α, rfl⟩
    · intro play h0 hplay hfol
      have halt := gsArena_play_alt h0 hplay
      let αs : ωSequence (InputVal I) := ⟨fun t ↦
        match play (2 * t + 1) with | Sum.inr α => α | Sum.inl _ => fun _ ↦ false⟩
      have hodd : ∀ t, play (2 * t + 1) = Sum.inr (αs t) := by
        intro t
        rcases (halt t).2 with ⟨α, hα⟩
        simp [αs, hα]
      have heven : ∀ t, ∃ o, play (2 * t) = Sum.inl o := fun t ↦ (halt t).1
      have hsucc : ∀ t,
          play (2 * t + 2) = Sum.inl (some (σ (αs.take t) (αs t))) := by
        intro t
        have hown : (gsArena I O).owner (play (2 * t + 1)) = .eve := by
          rw [hodd t]; rfl
        have hstep := hfol (2 * t + 1) hown
        rw [hodd t] at hstep
        simpa [τ_eve, extractInputs, extractInputs_map_range play αs heven hodd t] using hstep
      have hlbl0 : ∀ t, gsEdgeLabel (play (2 * t)) (play (2 * t + 1)) = none := by
        intro t
        rcases heven t with ⟨o, ho⟩
        rw [ho]
        rfl
      have hlbl1 : ∀ t,
          gsEdgeLabel (play (2 * t + 1)) (play (2 * t + 2)) =
            some (playOfOutputStrategy σ αs t) := by
        intro t
        rw [hodd t, hsucc t]
        rfl
      rw [show Obj play ↔ M.Accepts (fun n ↦ gsEdgeLabel (play n) (play (n + 1))) from Iff.rfl,
        stutterDPA_accepts_iff M₀ _ _ hlbl0 hlbl1]
      exact (hacc_iff (playOfOutputStrategy σ αs)).mpr (hσ αs)
  obtain ⟨f, _, hprod⟩ :=
    (TurnArena.winsObjectiveFrom_eve_iff_exists_positional_product
      (gsArena_isSinkFree I O) gsEdgeLabel M (fun _ _ ↦ Iff.rfl) (Sum.inl none)).mp hWinsArena
  let S_mem :
      FiniteMemoryStrategy I O (IARState (Computability.SafraTree Q) (2 * Fintype.card Q)) :=
    { init := M₀.init
      out := fun s α ↦
        match (f (Sum.inr α, s)).1 with
        | Sum.inl (some β) => β
        | _ => fun _ ↦ false
      step := fun s α ↦ M₀.step s (α,
        match (f (Sum.inr α, s)).1 with
        | Sum.inl (some β) => β
        | _ => fun _ ↦ false) }
  let e := Fintype.equivFin (IARState (Computability.SafraTree Q) (2 * Fintype.card Q))
  refine ⟨Fin (Fintype.card (IARState (Computability.SafraTree Q) (2 * Fintype.card Q))),
    inferInstance, S_mem.reindex e, fun αs ↦ ?_⟩
  rw [FiniteMemoryStrategy.toOutputStrategy_reindex]
  let playOf : ℕ → Option (OutputVal O) ⊕ InputVal I
    | 0 => Sum.inl none
    | n + 1 =>
      if n % 2 = 0 then Sum.inr (αs (n / 2))
      else Sum.inl (some (S_mem.toOutputStrategy (αs.take (n / 2)) (αs (n / 2))))
  have hplayOf0 : playOf 0 = Sum.inl none := rfl
  have hplayOf_odd : ∀ t, playOf (2 * t + 1) = Sum.inr (αs t) := by
    intro t
    have hmod : (2 * t) % 2 = 0 := by omega
    have hdiv : (2 * t) / 2 = t := by omega
    simp [playOf, hmod, hdiv]
  have hplayOf_succ_odd : ∀ t,
      playOf (2 * t + 2) = Sum.inl (some (S_mem.toOutputStrategy (αs.take t) (αs t))) := by
    intro t
    have hdiv : (2 * t + 1) / 2 = t := by omega
    change (if (2 * t + 1) % 2 = 0 then Sum.inr (αs ((2 * t + 1) / 2))
      else Sum.inl (some (S_mem.toOutputStrategy (αs.take ((2 * t + 1) / 2))
        (αs ((2 * t + 1) / 2))))) = _
    simp [hdiv]
  have hplayOf_legal : (gsArena I O).IsPlay playOf := by
    intro n
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h2 : t + t = 2 * t := by omega
      rw [h2, hplayOf_odd t]
      rcases t with _ | t
      · exact ⟨αs 0, rfl⟩
      · rw [show 2 * (t + 1) = 2 * t + 2 by omega, hplayOf_succ_odd t]
        exact ⟨αs (t + 1), rfl⟩
    · rw [show 2 * t + 1 + 1 = 2 * t + 2 by omega, hplayOf_odd t, hplayOf_succ_odd t]
      exact ⟨_, rfl⟩
  have hlbl0 : ∀ t, gsEdgeLabel (playOf (2 * t)) (playOf (2 * t + 1)) = none := by
    intro t
    rcases t with _ | t
    · rfl
    · rw [show 2 * (t + 1) = 2 * t + 2 by omega, hplayOf_succ_odd t]
      rfl
  have hlbl1 : ∀ t,
      gsEdgeLabel (playOf (2 * t + 1)) (playOf (2 * t + 2)) =
        some (playOfOutputStrategy S_mem.toOutputStrategy αs t) := by
    intro t
    rw [hplayOf_odd t, hplayOf_succ_odd t]
    rfl
  have hrun_mem : ∀ t : ℕ,
      M₀.run (fun k ↦ playOfOutputStrategy S_mem.toOutputStrategy αs k) t =
        S_mem.runMem (αs.take t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [DeterministicParityAutomaton.run_succ, ih, omega_take_succ]
      simp only [FiniteMemoryStrategy.runMem, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
  have hfol : (gsArena I O).FollowsStrategy .eve
      (TurnArena.projProductStrategy gsEdgeLabel M f.toStrategy) playOf := by
    intro n hown
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exfalso
      have h2 : t + t = 2 * t := by omega
      rw [h2] at hown
      rcases t with _ | t
      · simp [playOf, gsArena] at hown
      · rw [show 2 * (t + 1) = 2 * t + 2 by omega, hplayOf_succ_odd t] at hown
        simp [gsArena] at hown
    · have hhist : (gsArena I O).IsPlayHistory
          (((List.range (2 * t + 1)).map playOf) ++ [playOf (2 * t + 1)]) := by
        have hp := TurnArena.IsPlay.isPlayHistory_playPrefix hplayOf_legal (2 * t + 1)
        simpa [TurnArena.playPrefix, List.range_succ] using hp
      have hlegal_move := hprod.1 ((List.range (2 * t + 1)).map playOf) (playOf (2 * t + 1))
        hhist hown
      rw [hplayOf_odd t] at hlegal_move ⊢
      rcases hlegal_move with ⟨β, hβ⟩
      have hsync : (TurnArena.syncHistory gsEdgeLabel M M.init
          ((List.range (2 * t + 1)).map playOf) (Sum.inr (αs t))).2 =
          S_mem.runMem (αs.take t) := by
        rw [← hplayOf_odd t, syncHistory_map_range_snd,
          stutterDPA_run_eq M₀ _ (fun k ↦ playOfOutputStrategy S_mem.toOutputStrategy αs k)
            hlbl0 hlbl1,
          show (2 * t + 1) / 2 = t by omega, hrun_mem t]
      have hproj_eq : TurnArena.projProductStrategy gsEdgeLabel M f.toStrategy
          ((List.range (2 * t + 1)).map playOf) (Sum.inr (αs t)) =
          (f (Sum.inr (αs t), S_mem.runMem (αs.take t))).1 := by
        rw [TurnArena.projProductStrategy_apply, hsync]
        rfl
      rw [hproj_eq] at hβ
      rw [show 2 * t + 1 + 1 = 2 * t + 2 by omega, hplayOf_succ_odd t, hproj_eq, hβ]
      simp [FiniteMemoryStrategy.toOutputStrategy, S_mem, hβ]
  have hwinPlay : Obj playOf := hprod.2 playOf hplayOf0 hplayOf_legal hfol
  rw [show Obj playOf ↔ M.Accepts (fun n ↦ gsEdgeLabel (playOf n) (playOf (n + 1))) from Iff.rfl,
    stutterDPA_accepts_iff M₀ _ _ hlbl0 hlbl1] at hwinPlay
  exact (hacc_iff (playOfOutputStrategy S_mem.toOutputStrategy αs)).mp hwinPlay

/-- **Full Unconditional Completeness (`main.tex:172-175`)**: for any finite symbolic Büchi
automaton `A`, if the output player wins `(ωAcceptor.language A.toBuchi).toSetᶜ`, then
`A.BackwardRealizability k` holds for some `k > 0`. -/
theorem SymbolicBuchi.outputWinsGame_implies_exists_backwardRealizability
    {I O Q : Type*} [Finite I] [Finite O] [Finite Q]
    (A : SymbolicBuchi I O Q)
    (hwin : OutputWinsGame (ωAcceptor.language A.toBuchi).toSetᶜ) :
    ∃ k : ℕ, 0 < k ∧ A.BackwardRealizability k := by
  have _ : Fintype Q := Fintype.ofFinite Q
  rcases A.outputWinsGame_implies_exists_finiteMemoryStrategy hwin with ⟨M, _, S, hS⟩
  exact ⟨max 1 (Fintype.card Q * Fintype.card M),
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    A.finiteMemory_outputWinsGame_implies_backwardRealizability S hS⟩

/-- Upward monotonicity of `BackwardRealizability` in the visit bound `k`. -/
theorem SymbolicBuchi.backwardRealizability_mono {I O Q : Type*} (A : SymbolicBuchi I O Q)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : A.BackwardRealizability k₁) :
    A.BackwardRealizability k₂ := by
  have hk₁ : 0 < k₁ := (A.backwardRealizability_iff.mp h).1
  have hk₂ : 0 < k₂ := lt_of_lt_of_le hk₁ hk
  rcases (A.backwardRealizability_iff_outputWinsKCoBuchi hk₁).mp h with ⟨σ, hσ⟩
  exact (A.backwardRealizability_iff_outputWinsKCoBuchi hk₂).mpr
    ⟨σ, fun αs n q c hrun ↦ le_trans (hσ αs n q c hrun) hk⟩

/-- **Background Realizability Equivalence (`main.tex:172-176`)**: for any finite symbolic Büchi
automaton `A`, `A.BackwardRealizability k` holds for some `k > 0` iff the output player wins the
Gale–Stewart game with payoff set `(ωAcceptor.language A.toBuchi).toSetᶜ`. -/
theorem SymbolicBuchi.exists_backwardRealizability_iff_outputWinsGame
    {I O Q : Type*} [Finite I] [Finite O] [Finite Q]
    (A : SymbolicBuchi I O Q) :
    (∃ k : ℕ, 0 < k ∧ A.BackwardRealizability k) ↔
      OutputWinsGame (ωAcceptor.language A.toBuchi).toSetᶜ :=
  ⟨fun ⟨_, _, h⟩ ↦ A.backwardRealizability_implies_outputWinsGame h,
    A.outputWinsGame_implies_exists_backwardRealizability⟩

/-- **Threshold Realizability Equivalence (`main.tex:172-176`)**: for any finite symbolic Büchi
automaton `A`, `A.BackwardRealizability k` holds for all sufficiently large `k` iff the output
player wins `(ωAcceptor.language A.toBuchi).toSetᶜ`. -/
theorem SymbolicBuchi.exists_forall_backwardRealizability_iff_outputWinsGame
    {I O Q : Type*} [Finite I] [Finite O] [Finite Q]
    (A : SymbolicBuchi I O Q) :
    (∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, A.BackwardRealizability k) ↔
      OutputWinsGame (ωAcceptor.language A.toBuchi).toSetᶜ := by
  constructor
  · rintro ⟨k₀, _, hk₀⟩
    exact A.backwardRealizability_implies_outputWinsGame (hk₀ k₀ le_rfl)
  · intro hwin
    rcases A.outputWinsGame_implies_exists_backwardRealizability hwin with ⟨k₀, hk₀, hbr⟩
    exact ⟨k₀, hk₀, fun k hk ↦ A.backwardRealizability_mono hk hbr⟩

attribute [nolint defsWithUnderscore]
  FiniteMemoryStrategy.init FiniteMemoryStrategy.out FiniteMemoryStrategy.runMem
  FiniteMemoryStrategy.step FiniteMemoryStrategy.toOutputStrategy InputStrategy InputWinsGame
  OutputStrategy OutputWinsGame SymbolicBuchi.InputWinsKCoBuchi
  SymbolicBuchi.OutputWinsKCoBuchi playOfInputStrategy playOfOutputStrategy
  prefixOfOutputStrategy

end Papers.arxiv_2204_06079
