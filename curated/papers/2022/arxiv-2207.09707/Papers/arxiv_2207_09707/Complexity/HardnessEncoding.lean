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

public import Papers.arxiv_2207_09707.Complexity.Instance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two-Player Zero-Sum LTL Game Embedding and Polynomial-Time LTL Builders

Embeds any finite serial two-player turn-based zero-sum LTL game into `BoundedCarefulInstance`
(with two players, objectives `[φ, ¬φ]`, global objective `φ`, and a single zero-cost resource of
capacity `0`), proves that `BoundedCarefulLTL` membership is equivalent to System (`0`) having a
winning strategy against Environment (`1`) for `φ`, and establishes polynomial-time computability
of the embedding together with raw polynomial-time LTL AST combinators.

## Main definitions

* `Papers.arxiv_2207_09707.toCareful2P`: embeds a 2-player zero-sum LTL game into
  `BoundedCarefulInstance`.
* `Papers.arxiv_2207_09707.profile2`: pairs strategies of player `0` and player `1` into a
  two-player profile.
* `Papers.arxiv_2207_09707.ltlTT`, `ltlFF`, `ltlAnd`, `ltlImp`, `ltlIff`, `ltlEventually`,
  `ltlAlways`, `ltlNextIter`, `ltlAndList`, `ltlOrList`: raw polynomial-time LTL AST combinators.

## Main results

* `Papers.arxiv_2207_09707.toCareful2P_wellFormed`: well-formedness of `toCareful2P`.
* `Papers.arxiv_2207_09707.toCareful2P_mem_BoundedCarefulLTL_iff`: exact equivalence between
  `toCareful2P … ∈ BoundedCarefulLTL` and existence of a System (`0`) winning strategy for `obj`.
* `Papers.arxiv_2207_09707.computableInPolyTime_toCareful2P`: `toCareful2P` is computable in
  polynomial time.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* A. Pnueli and R. Rosner, *On the Synthesis of a Reactive Module*, POPL 1989.
-/

public section

namespace Papers.arxiv_2207_09707

open Turing.MultiTapeTM

/-! ### Two-Player Strategy Pairing and Embedding into `BoundedCarefulInstance` -/

/-- Pair a System (`0`) strategy and an Environment (`1`) strategy into a two-player profile. -/
def profile2 {S AP : Type*} (G : Arena S (Fin 2) AP)
    (σ₀ : G.Strategy 0) (σ₁ : G.Strategy 1) : G.Profile :=
  fun i => match i with
    | ⟨0, _⟩ => σ₀
    | ⟨1, _⟩ => σ₁

@[simp]
theorem profile2_zero {S AP : Type*} (G : Arena S (Fin 2) AP)
    (σ₀ : G.Strategy 0) (σ₁ : G.Strategy 1) : profile2 G σ₀ σ₁ 0 = σ₀ := by
  rfl

@[simp]
theorem profile2_one {S AP : Type*} (G : Arena S (Fin 2) AP)
    (σ₀ : G.Strategy 0) (σ₁ : G.Strategy 1) : profile2 G σ₀ σ₁ 1 = σ₁ := by
  rfl

theorem updateProfile_profile2_one {S AP : Type*} (G : Arena S (Fin 2) AP)
    (σ₀ : G.Strategy 0) (σ₁ σ₁' : G.Strategy 1) :
    G.updateProfile (profile2 G σ₀ σ₁) 1 σ₁' = profile2 G σ₀ σ₁' := by
  funext i
  fin_cases i
  · exact G.updateProfile_ne (profile2 G σ₀ σ₁) (by decide) σ₁'
  · exact G.updateProfile_same (profile2 G σ₀ σ₁) 1 σ₁'

theorem profile2_eta {S AP : Type*} (G : Arena S (Fin 2) AP) (σ : G.Profile) :
    profile2 G (σ 0) (σ 1) = σ := by
  funext i
  fin_cases i <;> rfl

/-- Embed a finite serial two-player turn-based zero-sum LTL game into `BoundedCarefulInstance`
with two players (`0` = System, `1` = Environment), objectives `[obj, ¬obj]`, global specification
`obj`, and one zero-cost resource of capacity `0`. -/
@[expose] def toCareful2P (numStates initState : ℕ) (sysTurn : List Bool)
    (edges : List (List Bool)) (labels : List (List ℕ)) (obj : LTLFormula ℕ) :
    BoundedCarefulInstance where
  numStates := numStates
  initState := initState
  numPlayers := 2
  ownerList := sysTurn.map fun b => if b then 0 else 1
  edges := edges
  labels := labels
  bounds := [0]
  costs := List.replicate numStates (List.replicate numStates [0])
  playerObjs := [obj, LTLFormula.not obj]
  globalObj := obj

theorem toCareful2P_numStates (s i : ℕ) (t : List Bool) (e : List (List Bool))
    (l : List (List ℕ)) (φ : LTLFormula ℕ) : (toCareful2P s i t e l φ).numStates = s := by rfl

theorem toCareful2P_initState (s i : ℕ) (t : List Bool) (e : List (List Bool))
    (l : List (List ℕ)) (φ : LTLFormula ℕ) : (toCareful2P s i t e l φ).initState = i := by rfl

theorem toCareful2P_ownerList (s i : ℕ) (t : List Bool) (e : List (List Bool))
    (l : List (List ℕ)) (φ : LTLFormula ℕ) :
    (toCareful2P s i t e l φ).ownerList = t.map fun b => if b then 0 else 1 := by rfl

theorem toCareful2P_numPlayers (s i : ℕ) (t : List Bool) (e : List (List Bool))
    (l : List (List ℕ)) (φ : LTLFormula ℕ) : (toCareful2P s i t e l φ).numPlayers = 2 := by rfl

theorem toCareful2P_edges (s i : ℕ) (t : List Bool) (e : List (List Bool))
    (l : List (List ℕ)) (φ : LTLFormula ℕ) : (toCareful2P s i t e l φ).edges = e := by rfl

theorem toCareful2P_labels (s i : ℕ) (t : List Bool) (e : List (List Bool))
    (l : List (List ℕ)) (φ : LTLFormula ℕ) : (toCareful2P s i t e l φ).labels = l := by rfl

theorem toCareful2P_globalObj (s i : ℕ) (t : List Bool) (e : List (List Bool))
    (l : List (List ℕ)) (φ : LTLFormula ℕ) : (toCareful2P s i t e l φ).globalObj = φ := by rfl

/-- Structural well-formedness of `toCareful2P`. -/
theorem toCareful2P_wellFormed {numStates initState : ℕ} {sysTurn : List Bool}
    {edges : List (List Bool)} {labels : List (List ℕ)} (obj : LTLFormula ℕ)
    (hs : 0 < numStates) (hi : initState < numStates) (ht : sysTurn.length = numStates)
    (he : edges.length = numStates)
    (her : ∀ row ∈ edges, row.length = numStates ∧ row.any id = true)
    (hl : labels.length = numStates) :
    (toCareful2P numStates initState sysTurn edges labels obj).WellFormed := by
  have h1 : ∀ o ∈ (toCareful2P numStates initState sysTurn edges labels obj).ownerList, o < 2 := by
    intro o ho
    simp only [toCareful2P, List.mem_map] at ho
    obtain ⟨b, _, rfl⟩ := ho
    cases b <;> decide
  have h2 : ∀ mat ∈ (toCareful2P numStates initState sysTurn edges labels obj).costs,
      mat.length = numStates ∧ ∀ vec ∈ mat, vec.length = 1 := by
    intro mat hmat
    simp only [toCareful2P, List.mem_replicate] at hmat
    rw [hmat.2]
    refine ⟨by simp, fun vec hvec => ?_⟩
    simp only [List.mem_replicate] at hvec
    rw [hvec.2]
    rfl
  exact (BoundedCarefulInstance.wellFormed_iff _).mpr
    ⟨hs, hi, by simp [toCareful2P], by simp [toCareful2P, ht], h1, he, her, hl,
      by simp [toCareful2P], h2, by simp [toCareful2P]⟩

private theorem toCareful2P_playBoundedCost_zero (numStates initState : ℕ) (sysTurn : List Bool)
    (edges : List (List Bool)) (labels : List (List ℕ)) (obj : LTLFormula ℕ)
    (π : ℕ → Fin (toCareful2P numStates initState sysTurn edges labels obj).numStates)
    (k : ℕ) (r : Fin (toCareful2P numStates initState sysTurn edges labels obj).bounds.length) :
    let inst := toCareful2P numStates initState sysTurn edges labels obj
    Arena.playBoundedCost inst.toCost inst.toBounds π k r = 0 := by
  intro inst
  have hcost0 : ∀ u v : Fin inst.numStates, inst.toCost u v r = 0 := by
    intro u v
    rw [inst.toCost_apply]
    have hr0 : r.val = 0 := by
      have := r.isLt; dsimp only [inst, toCareful2P] at this; simp at this; omega
    have hu : u.val < numStates := u.isLt
    have hv : v.val < numStates := v.isLt
    have hgu : (List.replicate numStates (List.replicate numStates [(0 : ℤ)]))[u.val]? =
        some (List.replicate numStates [0]) := by simp [hu]
    have hgv : (List.replicate numStates [(0 : ℤ)])[v.val]? = some [0] := by simp [hv]
    simp only [inst, toCareful2P, List.getD_eq_getElem?_getD, hgu, hgv, Option.getD_some, hr0]
    rfl
  have hbd0 : inst.toBounds r = 0 := by
    rw [inst.toBounds_apply]
    have hr0 : r.val = 0 := by
      have := r.isLt; dsimp only [inst, toCareful2P] at this; simp at this; omega
    simp [inst, toCareful2P, hr0]
  induction k with
  | zero => exact Arena.playBoundedCost_zero _ _ _ _
  | succ k ih =>
    rw [Arena.playBoundedCost_succ, ih, hcost0, hbd0]
    simp

/-- **Two-Player Zero-Sum Equivalence**: `toCareful2P … ∈ BoundedCarefulLTL` holds if and only if
System (player `0`) has a strategy winning `obj` against every strategy of Environment
(player `1`). -/
theorem toCareful2P_mem_BoundedCarefulLTL_iff (numStates initState : ℕ)
    (sysTurn : List Bool) (edges : List (List Bool)) (labels : List (List ℕ))
    (obj : LTLFormula ℕ)
    (hwf : (toCareful2P numStates initState sysTurn edges labels obj).WellFormed) :
    toCareful2P numStates initState sysTurn edges labels obj ∈ BoundedCarefulLTL ↔
      let inst := toCareful2P numStates initState sysTurn edges labels obj
      let G : Arena (Fin inst.numStates) (Fin 2) ℕ := inst.toArena hwf
      let hser := inst.toArena_isSerial hwf
      ∃ σ₀ : G.Strategy 0, ∀ σ₁ : G.Strategy 1,
        G.outcome hser (profile2 G σ₀ σ₁) ∈ obj.objective G := by
  let inst := toCareful2P numStates initState sysTurn edges labels obj
  let G : Arena (Fin inst.numStates) (Fin 2) ℕ := inst.toArena hwf
  have hser : G.IsSerial := inst.toArena_isSerial hwf
  have hbme : ∀ π : ℕ → Fin inst.numStates,
      π ∈ G.boundedMultiEnergy inst.toCost inst.toBounds ↔ π ∈ G.Plays := by
    intro π
    rw [G.mem_boundedMultiEnergy_iff]
    refine and_iff_left_of_imp fun _ k r => ?_
    rw [toCareful2P_playBoundedCost_zero numStates initState sysTurn edges labels obj π k r]
  have hobj0 : inst.toPlayerObj hwf (0 : Fin 2) = obj.objective G := by
    rw [inst.toPlayerObj_eq hwf (0 : Fin 2)]; rfl
  have hobj1 : inst.toPlayerObj hwf (1 : Fin 2) = (LTLFormula.not obj).objective G := by
    rw [inst.toPlayerObj_eq hwf (1 : Fin 2)]; rfl
  have hglob : inst.toGlobalObj hwf = obj.objective G := inst.toGlobalObj_eq hwf
  rw [mem_BoundedCarefulLTL_iff]
  constructor
  · rintro ⟨hwf', hhas⟩
    rw [Arena.hasBoundedCarefulSolution_iff] at hhas
    obtain ⟨σ, hsol⟩ := hhas
    rw [Arena.isBoundedCarefulSolution_iff] at hsol
    obtain ⟨π, hπ, _, hwinG, hne⟩ := hsol
    have hπeq : π = G.outcome hser σ := hπ.unique (G.isOutcome_outcome hser σ)
    subst hπeq
    rw [hglob] at hwinG
    refine ⟨σ (0 : Fin 2), fun σ₁ => ?_⟩
    by_contra hnot
    have hdev : G.outcome hser (G.updateProfile σ (1 : Fin 2) σ₁) ∈
        inst.toPlayerObj hwf (1 : Fin 2) := by
      rw [hobj1, LTLFormula.mem_objective_iff, LTLFormula.eval_not]
      have heq : G.updateProfile σ (1 : Fin 2) σ₁ = profile2 G (σ (0 : Fin 2)) σ₁ := by
        funext i
        fin_cases i
        · exact G.updateProfile_ne σ (by decide) σ₁
        · exact G.updateProfile_same σ (1 : Fin 2) σ₁
      rw [heq]
      exact fun h => hnot ((LTLFormula.mem_objective_iff G obj _).mpr h)
    have hdev_me :
        G.outcome hser (G.updateProfile σ (1 : Fin 2) σ₁) ∈
          G.boundedMultiEnergy inst.toCost inst.toBounds :=
      (hbme _).mpr (G.isOutcome_outcome hser _).mem_Plays
    have h1 := hne (1 : Fin 2) σ₁ _ (G.isOutcome_outcome hser _) hdev hdev_me
    rw [hobj1, LTLFormula.mem_objective_iff, LTLFormula.eval_not] at h1
    exact h1 ((LTLFormula.mem_objective_iff G obj _).mp hwinG)
  · rintro ⟨σ₀, hσ₀⟩
    refine ⟨hwf, (G.hasBoundedCarefulSolution_iff _ _ _ _).mpr ?_⟩
    classical
    let σ₁_def : G.Strategy 1 :=
      { move := fun h hh =>
          Classical.choose (hser.exists_edge (G.histLast (G.mem_Hist_of_mem_HistOf hh)))
        valid := fun h hh =>
          Classical.choose_spec (hser.exists_edge (G.histLast (G.mem_Hist_of_mem_HistOf hh))) }
    refine ⟨profile2 G σ₀ σ₁_def, (G.isBoundedCarefulSolution_iff _ _ _ _ _).mpr ?_⟩
    have hwin0 : G.outcome hser (profile2 G σ₀ σ₁_def) ∈ obj.objective G := hσ₀ σ₁_def
    refine ⟨G.outcome hser (profile2 G σ₀ σ₁_def), G.isOutcome_outcome hser _,
      (hbme _).mpr (G.isOutcome_outcome hser _).mem_Plays,
      by rw [hglob]; exact hwin0, fun i σ' π' hπ' hdev _ => ?_⟩
    have hπ'eq : π' = G.outcome hser (G.updateProfile (profile2 G σ₀ σ₁_def) i σ') :=
      hπ'.unique (G.isOutcome_outcome hser _)
    subst hπ'eq
    change G.outcome hser (profile2 G σ₀ σ₁_def) ∈ inst.toPlayerObj hwf (i : Fin 2)
    change G.outcome hser (G.updateProfile (profile2 G σ₀ σ₁_def) (i : Fin 2) σ') ∈
      inst.toPlayerObj hwf (i : Fin 2) at hdev
    fin_cases i
    · exact hobj0.symm ▸ hwin0
    · change G.outcome hser (G.updateProfile (profile2 G σ₀ σ₁_def) (1 : Fin 2) σ') ∈
        inst.toPlayerObj hwf (1 : Fin 2) at hdev
      rw [updateProfile_profile2_one, hobj1, LTLFormula.mem_objective_iff, LTLFormula.eval_not]
        at hdev
      exact (hdev ((LTLFormula.mem_objective_iff G obj _).mp (hσ₀ σ'))).elim

/-! ### Raw Polynomial-Time LTL Formula Combinators -/

private theorem poly_congr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut := by
  rwa [show g = f from funext fun x => (h x).symm]

private abbrev encTok : (ℕ × ℕ) ↪ List Bool :=
  encPair encNat encNat

private abbrev encTokList : List (ℕ × ℕ) ↪ List Bool :=
  encList encTok

/-- Lift polynomial-time computability across two outputs with identical bit encodings. -/
theorem computableInPolyTime_of_enc_eq {α β γ : Type*}
    {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime f encIn encB) (h : ∀ a, encC (g a) = encB (f a)) :
    ComputableInPolyTime g encIn encC := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hf
  exact ⟨t, s, ht, hs, k, State, hfin, tm, fun a => by rw [h a]; exact htm a⟩

/-- Lift polynomial-time computability on Polish token lists directly to `encLTLFormula`. -/
theorem computableInPolyTime_of_toTokens {α : Type} {enc : α ↪ List Bool}
    {f : α → LTLFormula ℕ}
    (h : ComputableInPolyTime (fun a => (f a).toTokens) enc (encList (encPair encNat encNat))) :
    ComputableInPolyTime f enc encLTLFormula :=
  computableInPolyTime_of_enc_eq h fun a => encLTLFormula_apply (f a)

/-- Raw tautology `atom 0 ∨ ¬atom 0`. -/
def ltlTT : LTLFormula ℕ :=
  .or (.atom 0) (.not (.atom 0))

/-- Raw falsum `¬(atom 0 ∨ ¬atom 0)`. -/
def ltlFF : LTLFormula ℕ :=
  .not ltlTT

/-- Raw conjunction `¬(¬φ ∨ ¬ψ)`. -/
def ltlAnd (φ ψ : LTLFormula ℕ) : LTLFormula ℕ :=
  .not (.or (.not φ) (.not ψ))

/-- Raw implication `¬φ ∨ ψ`. -/
def ltlImp (φ ψ : LTLFormula ℕ) : LTLFormula ℕ :=
  .or (.not φ) ψ

/-- Raw biconditional `(φ → ψ) ∧ (ψ → φ)` (call only on bounded-size formulas). -/
def ltlIff (φ ψ : LTLFormula ℕ) : LTLFormula ℕ :=
  ltlAnd (ltlImp φ ψ) (ltlImp ψ φ)

/-- Raw eventually `◇φ := ltlTT U φ`. -/
def ltlEventually (φ : LTLFormula ℕ) : LTLFormula ℕ :=
  .untl ltlTT φ

/-- Raw globally `□φ := ¬◇¬φ`. -/
def ltlAlways (φ : LTLFormula ℕ) : LTLFormula ℕ :=
  .not (ltlEventually (.not φ))

/-- Iterated next `X^k φ`. -/
def ltlNextIter : ℕ → LTLFormula ℕ → LTLFormula ℕ
  | 0, φ => φ
  | k + 1, φ => .next (ltlNextIter k φ)

/-- Conjunction of a list of LTL formulas. -/
def ltlAndList (l : List (LTLFormula ℕ)) : LTLFormula ℕ :=
  l.foldl ltlAnd ltlTT

/-- Disjunction of a list of LTL formulas. -/
def ltlOrList (l : List (LTLFormula ℕ)) : LTLFormula ℕ :=
  l.foldl .or ltlFF

@[simp]
theorem eval_ltlTT {S : Type*} (lab : S → Set ℕ) (ρ : ℕ → S) :
    LTLFormula.eval lab ρ ltlTT ↔ True := by
  simp [ltlTT, em]

@[simp]
theorem eval_ltlFF {S : Type*} (lab : S → Set ℕ) (ρ : ℕ → S) :
    LTLFormula.eval lab ρ ltlFF ↔ False := by
  simp [ltlFF]

@[simp]
theorem eval_ltlAnd {S : Type*} (lab : S → Set ℕ) (ρ : ℕ → S) (φ ψ : LTLFormula ℕ) :
    LTLFormula.eval lab ρ (ltlAnd φ ψ) ↔
      LTLFormula.eval lab ρ φ ∧ LTLFormula.eval lab ρ ψ := by
  simp [ltlAnd, not_or]

@[simp]
theorem eval_ltlImp {S : Type*} (lab : S → Set ℕ) (ρ : ℕ → S) (φ ψ : LTLFormula ℕ) :
    LTLFormula.eval lab ρ (ltlImp φ ψ) ↔
      (LTLFormula.eval lab ρ φ → LTLFormula.eval lab ρ ψ) := by
  simp [ltlImp, imp_iff_not_or]

@[simp]
theorem eval_ltlIff {S : Type*} (lab : S → Set ℕ) (ρ : ℕ → S) (φ ψ : LTLFormula ℕ) :
    LTLFormula.eval lab ρ (ltlIff φ ψ) ↔
      (LTLFormula.eval lab ρ φ ↔ LTLFormula.eval lab ρ ψ) := by
  simp [ltlIff, iff_iff_implies_and_implies]

theorem eval_ltlEventually {S : Type*} (lab : S → Set ℕ) (ρ : ℕ → S) (φ : LTLFormula ℕ) :
    LTLFormula.eval lab ρ (ltlEventually φ) ↔
      ∃ i : ℕ, LTLFormula.eval lab (LTLFormula.shift ρ i) φ := by
  simp [ltlEventually, LTLFormula.eval_untl]

theorem eval_ltlAlways {S : Type*} (lab : S → Set ℕ) (ρ : ℕ → S) (φ : LTLFormula ℕ) :
    LTLFormula.eval lab ρ (ltlAlways φ) ↔
      ∀ i : ℕ, LTLFormula.eval lab (LTLFormula.shift ρ i) φ := by
  simp [ltlAlways, eval_ltlEventually]

@[simp]
theorem eval_ltlNextIter {S : Type*} (lab : S → Set ℕ) (ρ : ℕ → S) (k : ℕ) (φ : LTLFormula ℕ) :
    LTLFormula.eval lab ρ (ltlNextIter k φ) ↔
      LTLFormula.eval lab (LTLFormula.shift ρ k) φ := by
  induction k generalizing ρ with
  | zero => simp [ltlNextIter]
  | succ k ih =>
    simp [ltlNextIter, ih, Nat.add_comm]

theorem eval_ltlAndList {S : Type*} (lab : S → Set ℕ) (ρ : ℕ → S) (l : List (LTLFormula ℕ)) :
    LTLFormula.eval lab ρ (ltlAndList l) ↔ ∀ φ ∈ l, LTLFormula.eval lab ρ φ := by
  have haux : ∀ (xs : List (LTLFormula ℕ)) (acc : LTLFormula ℕ),
      LTLFormula.eval lab ρ (xs.foldl ltlAnd acc) ↔
        LTLFormula.eval lab ρ acc ∧ ∀ φ ∈ xs, LTLFormula.eval lab ρ φ := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, eval_ltlAnd, List.mem_cons, forall_eq_or_imp]
      tauto
  simpa [ltlAndList] using haux l ltlTT

theorem eval_ltlOrList {S : Type*} (lab : S → Set ℕ) (ρ : ℕ → S) (l : List (LTLFormula ℕ)) :
    LTLFormula.eval lab ρ (ltlOrList l) ↔ ∃ φ ∈ l, LTLFormula.eval lab ρ φ := by
  have haux : ∀ (xs : List (LTLFormula ℕ)) (acc : LTLFormula ℕ),
      LTLFormula.eval lab ρ (xs.foldl .or acc) ↔
        LTLFormula.eval lab ρ acc ∨ ∃ φ ∈ xs, LTLFormula.eval lab ρ φ := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, LTLFormula.eval_or, List.mem_cons, exists_eq_or_imp]
      tauto
  simpa [ltlOrList] using haux l ltlFF

/-! ### Polynomial-Time Certificates for LTL Builders and `toCareful2P` -/

theorem computableInPolyTime_ltlAtom :
    ComputableInPolyTime (LTLFormula.atom : ℕ → LTLFormula ℕ) encNat encLTLFormula :=
  computableInPolyTime_of_toTokens <|
    poly_congr
      ((ComputableInPolyTime.cons encTok).comp
        (((ComputableInPolyTime.const 0).prod ComputableInPolyTime.id').prod
          (ComputableInPolyTime.const [])))
      fun a => (LTLFormula.toTokens_atom a).symm

theorem computableInPolyTime_ltlNot :
    ComputableInPolyTime (LTLFormula.not : LTLFormula ℕ → LTLFormula ℕ)
      encLTLFormula encLTLFormula :=
  computableInPolyTime_of_toTokens <|
    poly_congr
      ((ComputableInPolyTime.cons encTok).comp
        ((ComputableInPolyTime.const (1, 0)).prod computableInPolyTime_toTokens))
      fun φ => (LTLFormula.toTokens_not φ).symm

theorem computableInPolyTime_ltlNext :
    ComputableInPolyTime (LTLFormula.next : LTLFormula ℕ → LTLFormula ℕ)
      encLTLFormula encLTLFormula :=
  computableInPolyTime_of_toTokens <|
    poly_congr
      ((ComputableInPolyTime.cons encTok).comp
        ((ComputableInPolyTime.const (3, 0)).prod computableInPolyTime_toTokens))
      fun φ => (LTLFormula.toTokens_next φ).symm

theorem computableInPolyTime_ltlOr :
    ComputableInPolyTime (fun p : LTLFormula ℕ × LTLFormula ℕ => LTLFormula.or p.1 p.2)
      (encPair encLTLFormula encLTLFormula) encLTLFormula :=
  computableInPolyTime_of_toTokens <|
    poly_congr
      ((ComputableInPolyTime.cons encTok).comp
        ((ComputableInPolyTime.const (2, 0)).prod
          ((ComputableInPolyTime.listAppend encTok).comp
            ((computableInPolyTime_toTokens.comp (ComputableInPolyTime.fst _ _)).prod
              (computableInPolyTime_toTokens.comp (ComputableInPolyTime.snd _ _))))))
      fun p => (LTLFormula.toTokens_or p.1 p.2).symm

theorem computableInPolyTime_ltlUntl :
    ComputableInPolyTime (fun p : LTLFormula ℕ × LTLFormula ℕ => LTLFormula.untl p.1 p.2)
      (encPair encLTLFormula encLTLFormula) encLTLFormula :=
  computableInPolyTime_of_toTokens <|
    poly_congr
      ((ComputableInPolyTime.cons encTok).comp
        ((ComputableInPolyTime.const (4, 0)).prod
          ((ComputableInPolyTime.listAppend encTok).comp
            ((computableInPolyTime_toTokens.comp (ComputableInPolyTime.fst _ _)).prod
              (computableInPolyTime_toTokens.comp (ComputableInPolyTime.snd _ _))))))
      fun p => (LTLFormula.toTokens_untl p.1 p.2).symm

theorem computableInPolyTime_ltlAnd :
    ComputableInPolyTime (fun p : LTLFormula ℕ × LTLFormula ℕ => ltlAnd p.1 p.2)
      (encPair encLTLFormula encLTLFormula) encLTLFormula :=
  poly_congr
    (computableInPolyTime_ltlNot.comp
      (computableInPolyTime_ltlOr.comp
        ((computableInPolyTime_ltlNot.comp (ComputableInPolyTime.fst _ _)).prod
          (computableInPolyTime_ltlNot.comp (ComputableInPolyTime.snd _ _)))))
    fun _ => rfl

theorem computableInPolyTime_ltlImp :
    ComputableInPolyTime (fun p : LTLFormula ℕ × LTLFormula ℕ => ltlImp p.1 p.2)
      (encPair encLTLFormula encLTLFormula) encLTLFormula :=
  poly_congr
    (computableInPolyTime_ltlOr.comp
      ((computableInPolyTime_ltlNot.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))
    fun _ => rfl

theorem computableInPolyTime_ltlIff :
    ComputableInPolyTime (fun p : LTLFormula ℕ × LTLFormula ℕ => ltlIff p.1 p.2)
      (encPair encLTLFormula encLTLFormula) encLTLFormula :=
  poly_congr
    (computableInPolyTime_ltlAnd.comp
      ((computableInPolyTime_ltlImp.comp
          ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _))).prod
        (computableInPolyTime_ltlImp.comp
          ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.fst _ _)))))
    fun _ => rfl

theorem computableInPolyTime_ltlEventually :
    ComputableInPolyTime ltlEventually encLTLFormula encLTLFormula :=
  poly_congr
    (computableInPolyTime_ltlUntl.comp
      ((ComputableInPolyTime.const ltlTT).prod ComputableInPolyTime.id'))
    fun _ => rfl

theorem computableInPolyTime_ltlAlways :
    ComputableInPolyTime ltlAlways encLTLFormula encLTLFormula :=
  poly_congr
    (computableInPolyTime_ltlNot.comp
      (computableInPolyTime_ltlEventually.comp computableInPolyTime_ltlNot))
    fun _ => rfl

theorem computableInPolyTime_ltlNextIter :
    ComputableInPolyTime (fun p : ℕ × LTLFormula ℕ => ltlNextIter p.1 p.2)
      (encPair encUnary encLTLFormula) encLTLFormula := by
  let encIn := encPair encUnary encLTLFormula
  let cNext : ℕ := (frame (encTok (3, 0))).length
  have hiter_eq : ∀ k φ, ltlNextIter k φ = (LTLFormula.next)^[k] φ := by
    intro k φ
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl
  have hstep : ComputableInPolyTime
      (fun p : Bool × LTLFormula ℕ => LTLFormula.next p.2)
      (encPair encBool encLTLFormula) encLTLFormula :=
    computableInPolyTime_ltlNext.comp (ComputableInPolyTime.snd _ _)
  have hiter := ComputableInPolyTime.iterateWith
    (par := fun _ : ℕ × LTLFormula ℕ => false) (count := Prod.fst) (init := Prod.snd)
    (step := fun _ φ => LTLFormula.next φ)
    (ComputableInPolyTime.const false) (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.snd _ _) hstep
    (bound := fun p => (cNext + 1) * ((encIn p).length + 1))
    (PolyBounded.of_forall_le (cNext + 1) 1 fun _ => by simp only [pow_one]; exact le_rfl)
    (fun p i hi => by
      have hlen : ∀ j, (encLTLFormula ((LTLFormula.next)^[j] p.2)).length =
          (encLTLFormula p.2).length + j * cNext := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Function.iterate_succ_apply', encLTLFormula_apply, LTLFormula.toTokens_next,
            encList_cons, List.length_append, ← encLTLFormula_apply, ih]
          dsimp only [cNext, encTok]
          ring
      have hp1 : p.1 ≤ (encIn p).length := by
        dsimp only [encIn]; rw [length_encPair]; simp only [encUnary_apply, List.length_replicate]
        omega
      have hp2 : (encLTLFormula p.2).length ≤ (encIn p).length := by
        dsimp only [encIn]; rw [length_encPair]; omega
      rw [hlen i]
      have hmul : i * cNext ≤ (encIn p).length * cNext := Nat.mul_le_mul_right _ (by omega)
      nlinarith)
  exact poly_congr hiter fun p => (hiter_eq p.1 p.2).symm

theorem computableInPolyTime_ltlAndList :
    ComputableInPolyTime ltlAndList (encList encLTLFormula) encLTLFormula := by
  let cAnd : ℕ :=
    3 * (frame (encTok (1, 0))).length + (frame (encTok (2, 0))).length
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encBool) (encA := encLTLFormula) (encB := encLTLFormula)
    (encL := encList encLTLFormula)
    (par := fun _ : List (LTLFormula ℕ) => false) (list := id) (init := fun _ => ltlTT)
    (step := fun _ acc φ => ltlAnd acc φ)
    (ComputableInPolyTime.const false) ComputableInPolyTime.id'
    (ComputableInPolyTime.const ltlTT)
    (computableInPolyTime_ltlAnd.comp
      (((ComputableInPolyTime.snd encBool encLTLFormula).comp
          (ComputableInPolyTime.fst (encPair encBool encLTLFormula) encLTLFormula)).prod
        (ComputableInPolyTime.snd (encPair encBool encLTLFormula) encLTLFormula)))
    (growth := fun l => (encList encLTLFormula l).length + cAnd)
    (PolyBounded.of_forall_le (cAnd + 1) 1 fun _ => by simp only [pow_one]; nlinarith)
    (fun l acc φ hφ => by
      have hle_elem : (encLTLFormula φ).length ≤ (encList encLTLFormula l).length :=
        (inferInstance : SizedListEncoding encLTLFormula
          (encList encLTLFormula)).length_elem_le l φ hφ
      have hstep_len : (encLTLFormula (ltlAnd acc φ)).length =
          (encLTLFormula acc).length + (encLTLFormula φ).length + cAnd := by
        simp only [ltlAnd, encLTLFormula_apply, LTLFormula.toTokens_not, LTLFormula.toTokens_or,
          encList_cons, encList_append, List.length_append, cAnd, encTok]
        ring
      omega)
  exact poly_congr hfold fun _ => rfl

theorem computableInPolyTime_ltlOrList :
    ComputableInPolyTime ltlOrList (encList encLTLFormula) encLTLFormula := by
  let cOr : ℕ := (frame (encTok (2, 0))).length
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encBool) (encA := encLTLFormula) (encB := encLTLFormula)
    (encL := encList encLTLFormula)
    (par := fun _ : List (LTLFormula ℕ) => false) (list := id) (init := fun _ => ltlFF)
    (step := fun _ acc φ => LTLFormula.or acc φ)
    (ComputableInPolyTime.const false) ComputableInPolyTime.id'
    (ComputableInPolyTime.const ltlFF)
    (computableInPolyTime_ltlOr.comp
      (((ComputableInPolyTime.snd encBool encLTLFormula).comp
          (ComputableInPolyTime.fst (encPair encBool encLTLFormula) encLTLFormula)).prod
        (ComputableInPolyTime.snd (encPair encBool encLTLFormula) encLTLFormula)))
    (growth := fun l => (encList encLTLFormula l).length + cOr)
    (PolyBounded.of_forall_le (cOr + 1) 1 fun _ => by simp only [pow_one]; nlinarith)
    (fun l acc φ hφ => by
      have hle_elem : (encLTLFormula φ).length ≤ (encList encLTLFormula l).length :=
        (inferInstance : SizedListEncoding encLTLFormula
          (encList encLTLFormula)).length_elem_le l φ hφ
      have hstep_len : (encLTLFormula (LTLFormula.or acc φ)).length =
          (encLTLFormula acc).length + (encLTLFormula φ).length + cOr := by
        simp only [encLTLFormula_apply, LTLFormula.toTokens_or, encList_cons, encList_append,
          List.length_append, cOr, encTok]
        ring
      omega)
  exact poly_congr hfold fun _ => rfl

/-- Mapping a fixed finite list of polynomial-time functions to a list is polynomial-time. -/
theorem computableInPolyTime_mapConstList {α β ι : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (l : List ι) (f : ι → α → β)
    (hf : ∀ x ∈ l, ComputableInPolyTime (f x) encIn encOut) :
    ComputableInPolyTime (fun a => l.map fun x => f x a) encIn (encList encOut) := by
  induction l with
  | nil => exact ComputableInPolyTime.const []
  | cons x xs ih =>
    have hx := hf x (by simp)
    have hxs := ih fun y hy => hf y (by simp [hy])
    exact poly_congr ((ComputableInPolyTime.cons encOut).comp (hx.prod hxs)) fun _ => rfl

/-- `toCareful2P` is computable in polynomial time (with `numStates` and `initState` in unary). -/
theorem computableInPolyTime_toCareful2P :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool × List (List Bool) × List (List ℕ) × LTLFormula ℕ =>
        toCareful2P p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair encBits (encPair (encList encBits)
          (encPair (encList (encList encNat)) encLTLFormula))))
      encBoundedCarefulInstance := by
  let encIn := encPair (encPair encUnary encUnary)
    (encPair encBits (encPair (encList encBits)
      (encPair (encList (encList encNat)) encLTLFormula)))
  have hs : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool × List (List Bool) × List (List ℕ) × LTLFormula ℕ => p.1.1)
      encIn encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool × List (List Bool) × List (List ℕ) × LTLFormula ℕ => p.1.2)
      encIn encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hturn : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool × List (List Bool) × List (List ℕ) × LTLFormula ℕ => p.2.1)
      encIn encBits := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hedges : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool × List (List Bool) × List (List ℕ) × LTLFormula ℕ => p.2.2.1)
      encIn (encList encBits) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hlbls : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool × List (List Bool) × List (List ℕ) × LTLFormula ℕ => p.2.2.2.1)
      encIn (encList (encList encNat)) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hobj : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool × List (List Bool) × List (List ℕ) × LTLFormula ℕ => p.2.2.2.2)
      encIn encLTLFormula :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hown : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool × List (List Bool) × List (List ℕ) × LTLFormula ℕ =>
        p.2.1.map fun b => if b then 0 else 1) encIn (encList encNat) := by
    have hbit : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD p.2 false)
        (encPair encBits encUnary) encBool :=
      ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.bitsGetElem?
          (ComputableInPolyTime.fst encBits encUnary)
          (ComputableInPolyTime.snd encBits encUnary))
        (ComputableInPolyTime.const false)
    have hrange := ComputableInPolyTime.range.comp
      (ComputableInPolyTime.length_bits.comp hturn)
    have hownBody : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool × List (List Bool) × List (List ℕ) × LTLFormula ℕ) × ℕ =>
          if q.1.2.1.getD q.2 false = true then (0 : ℕ) else 1)
        (encPair encIn encUnary) encNat :=
      poly_congr
        ((hbit.comp ((hturn.comp (ComputableInPolyTime.fst encIn encUnary)).prod
            (ComputableInPolyTime.snd encIn encUnary))).ite'
          (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1))
        fun _ => by simp only [Function.comp_apply]
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun (p : (ℕ × ℕ) × List Bool × List (List Bool) × List (List ℕ) × LTLFormula ℕ)
          (i : ℕ) => if p.2.1.getD i false = true then (0 : ℕ) else 1)
      hrange hownBody
    exact poly_congr hmap fun p => by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hi : i < p.2.1.length := by simpa using hi2
        simp only [Function.comp_apply, List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hcosts : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool × List (List Bool) × List (List ℕ) × LTLFormula ℕ =>
        List.replicate p.1.1 (List.replicate p.1.1 [(0 : ℤ)]))
      encIn (encList (encList (encList encIntBin))) :=
    ComputableInPolyTime.replicate hs
      (ComputableInPolyTime.replicate hs (ComputableInPolyTime.const [(0 : ℤ)]))
  have hpObjs : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool × List (List Bool) × List (List ℕ) × LTLFormula ℕ =>
        [p.2.2.2.2, LTLFormula.not p.2.2.2.2]) encIn (encList encLTLFormula) :=
    (ComputableInPolyTime.cons encLTLFormula).comp
      (hobj.prod
        ((ComputableInPolyTime.cons encLTLFormula).comp
          ((computableInPolyTime_ltlNot.comp hobj).prod (ComputableInPolyTime.const []))))
  exact computableInPolyTime_mkBoundedCarefulInstance
    (poly_congr (ComputableInPolyTime.unary_to_binary.comp hs) fun _ => rfl)
    (poly_congr (ComputableInPolyTime.unary_to_binary.comp hi) fun _ => rfl)
    (ComputableInPolyTime.const 2)
    hown hedges hlbls (ComputableInPolyTime.const [0]) hcosts hpObjs hobj

end Papers.arxiv_2207_09707
