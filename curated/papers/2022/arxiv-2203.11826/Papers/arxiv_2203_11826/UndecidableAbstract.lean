module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Takata, Ryoma Senda, Hiroyuki
   Seki, "Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in
   LTL Model Checking", arXiv:2203.11826v1, https://arxiv.org/abs/2203.11826, DOI:
   https://doi.org/10.1587/transinf.2022EDL8030. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2203_11826.HLRA
public import Papers.arxiv_2203_11826.LTL
public import Papers.arxiv_2203_11826.RPDS
public import Papers.arxiv_2203_11826.RegEquiv

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Relation

/-!
# Abstract Semantic Reduction and Concrete RPDS Model Checking Problem (Theorem 1)

Part 1 of the formalization of Theorem 1 (`th:undecidable`, `main.tex:829-877`) of Takata, Senda,
and Seki (`arXiv:2203.11826v1`):

1. The abstract semantic reduction from `k`-RA universality to `(k + 1)`-RPDS LTL model checking
   with regular valuations over an arbitrary data domain `D` (`main.tex:841-876`).
2. The concrete `Primcodable` decision problem `RPDSModelCheckProblem` over `D = ℕ` with a
   surjective Polish-prefix LTL codec `encodeLTL`/`decodeLTL` and unconditional regularity proof
   `FinRPDSModelCheckInstance.isRegularValuation_toValuation`.

## Main definitions

* `Papers.arxiv_2203_11826.univReductionRPDS`, `univReductionRA`, `univReductionVal`:
  abstract `(k + 1)`-RPDS, `(k + 1)`-RA, and regular valuation (`main.tex:843-871`).
* `Papers.arxiv_2203_11826.encodeLTL`, `decodeLTL`: Polish-prefix codec for `LTLFormula ℕ`.
* `Papers.arxiv_2203_11826.FinRegAtomRA`, `FinRPDSModelCheckInstance`,
  `RPDSModelCheckProblem`: concrete `Primcodable` decision problem for general RPDS LTL model
  checking with regular valuations.

## Main results

* `Papers.arxiv_2203_11826.univReductionRA_language_iff`: exact language equivalence
  `(q₀, θ₀, w) ∈ L(A) ↔ (q₀, θ'₀, w ++ [d_bot]) ∈ L(A')` (`main.tex:860-863`).
* `Papers.arxiv_2203_11826.univReductionVal_isRegular`: regularity of `univReductionVal`.
* `Papers.arxiv_2203_11826.raUniversality_iff_rpdsModelCheck`: abstract semantic equivalence
  between RA universality and RPDS LTL model checking (`main.tex:872-875`).
* `Papers.arxiv_2203_11826.decodeLTL_encodeLTL`: surjectivity of `decodeLTL`.
* `Papers.arxiv_2203_11826.FinRPDSModelCheckInstance.isRegularValuation_toValuation`: every
  concrete instance genuinely denotes a regular valuation.
-/

public section

namespace Papers.arxiv_2203_11826

open Cslib

/-! ### Abstract semantic reduction (`main.tex:841-876`) -/

/-- Restrict a `(k + 1)`-register assignment to its first `k` registers. -/
@[expose] def restrictAssign {k : ℕ} {D : Type*} (θ : Assignment (k + 1) D) : Assignment k D :=
  fun i => θ i.castSucc

/-- Evaluation of `restrictAssign` at index `i`. -/
@[simp] theorem restrictAssign_apply {k : ℕ} {D : Type*} (θ : Assignment (k + 1) D) (i : Fin k) :
    restrictAssign θ i = θ i.castSucc := by rfl

/-- Extend a `k`-register assignment by placing `x` into the `(k + 1)`-th register
(`Fin.last k`). -/
@[expose] def extendAssign {k : ℕ} {D : Type*} (θ : Assignment k D) (x : D) :
    Assignment (k + 1) D :=
  Fin.snoc (α := fun _ => D) θ x

/-- Evaluation of `extendAssign` on the first `k` registers. -/
@[simp] theorem extendAssign_castSucc {k : ℕ} {D : Type*} (θ : Assignment k D) (x : D)
    (i : Fin k) : extendAssign θ x i.castSucc = θ i := by
  simp [extendAssign]

@[simp] theorem restrictAssign_extendAssign {k : ℕ} {D : Type*} (θ : Assignment k D) (x : D) :
    restrictAssign (extendAssign θ x) = θ := by
  funext i
  simp [restrictAssign, extendAssign]

@[simp] theorem extendAssign_last {k : ℕ} {D : Type*} (θ : Assignment k D) (x : D) :
    extendAssign θ x (Fin.last k) = x := by
  simp [extendAssign]

/-- Embed `RegSym k` into `RegSym (k + 1)` by sending each register `i : Fin k` to `i.castSucc`
and preserving `top`. -/
@[expose] def liftRegSym {k : ℕ} : RegSym k → RegSym (k + 1)
  | .left i => .left i.castSucc
  | .right i => .right i.castSucc
  | .top => .top

/-- `liftRegSym` on a left register symbol. -/
@[simp] theorem liftRegSym_left {k : ℕ} (i : Fin k) :
    liftRegSym (.left i) = .left i.castSucc := by rfl

/-- `liftRegSym` on a right register symbol. -/
@[simp] theorem liftRegSym_right {k : ℕ} (i : Fin k) :
    liftRegSym (.right i) = .right i.castSucc := by rfl

/-- `liftRegSym` on the stack-top symbol. -/
@[simp] theorem liftRegSym_top {k : ℕ} : liftRegSym (k := k) .top = .top := by rfl

@[simp] theorem eval_liftRegSym {k : ℕ} {D : Type*} (θ θ' : Assignment (k + 1) D) (d : D)
    (s : RegSym k) :
    RegSym.eval θ d θ' (liftRegSym s) =
      RegSym.eval (restrictAssign θ) d (restrictAssign θ') s := by
  cases s <;> rfl

/-- Single-state `(k + 1)`-RPDS `P` that never modifies the first `k` registers and in every step
loads an arbitrary data value into register `k + 1` (`Fin.last k`) and pushes it onto the stack
(`main.tex:848-856`). -/
def univReductionRPDS (k : ℕ) : RPDS (k + 1) Unit where
  rules :=
    { r | r.cmd = .push (Fin.last k) ∧
      ∀ i : Fin k, r.guard.rel (.left i.castSucc) (.right i.castSucc) = true }

/-- Exact characterization of one-step transitions of `univReductionRPDS k`. -/
theorem univReductionRPDS_step_iff {k : ℕ} {D : Type*}
    (c₁ c₂ : RPDSConfig (k + 1) Unit D) :
    (univReductionRPDS k).Step c₁ c₂ ↔
      ∃ (θ θ' : Assignment (k + 1) D) (d : D) (u : List D),
        c₁ = ⟨(), θ, d :: u⟩ ∧
        c₂ = ⟨(), θ', θ' (Fin.last k) :: d :: u⟩ ∧
        restrictAssign θ' = restrictAssign θ := by
  constructor
  · intro h
    cases h with
    | mk hrule hsat =>
      rcases hrule with ⟨hcmd, hpres⟩
      subst hcmd
      refine ⟨_, _, _, _, rfl, rfl, ?_⟩
      funext i
      have hiff :=
        (RegEquivRel.satisfies_iff _ _ _ _).mp hsat (.left i.castSucc) (.right i.castSucc)
      exact (hiff.mp (hpres i)).symm
  · rintro ⟨θ, θ', d, u, rfl, rfl, hrest⟩
    refine RPDS.Step.mk (φ := RegEquivRel.ofTriple θ d θ') (com := .push (Fin.last k))
      ⟨rfl, ?_⟩ (RegEquivRel.satisfies_ofTriple θ d θ')
    intro i
    have hi : θ i.castSucc = θ' i.castSucc := (congrFun hrest i).symm
    have hiff := (RegEquivRel.satisfies_iff θ d θ' (RegEquivRel.ofTriple θ d θ')).mp
      (RegEquivRel.satisfies_ofTriple θ d θ') (.left i.castSucc) (.right i.castSucc)
    exact hiff.mpr hi

/-- Every configuration visited on a run of `univReductionRPDS k` from `((), θ'₀, [d_bot])` has
stack `w ++ [d_bot]` and preserves the first `k` registers. -/
theorem univReductionRPDS_run_form {k : ℕ} {D : Type*}
    (θ'₀ : Assignment (k + 1) D) (d_bot : D)
    {ρ : ωSequence (RPDSConfig (k + 1) Unit D)}
    (hrun : (univReductionRPDS k).IsRun ρ) (hinit : ρ 0 = ⟨(), θ'₀, [d_bot]⟩) :
    ∀ n : ℕ, ∃ (w : List D) (θ' : Assignment (k + 1) D),
      ρ n = ⟨(), θ', w ++ [d_bot]⟩ ∧ restrictAssign θ' = restrictAssign θ'₀ := by
  intro n
  induction n with
  | zero => exact ⟨[], θ'₀, hinit, rfl⟩
  | succ m ih =>
    obtain ⟨w, θ, hρm, hrest⟩ := ih
    have hstep : (univReductionRPDS k).Step (ρ m) (ρ (m + 1)) :=
      ((univReductionRPDS k).isRun_iff ρ).mp hrun m
    rw [hρm, univReductionRPDS_step_iff] at hstep
    obtain ⟨θ₁, θ₂, d, u, h1, h2, hrest'⟩ := hstep
    rcases RPDSConfig.mk.inj h1 with ⟨_, rfl, hstk⟩
    refine ⟨θ₂ (Fin.last k) :: w, θ₂, ?_, hrest'.trans hrest⟩
    rw [h2, ← hstk]
    rfl

private def pushStackAt {D : Type*} (rev : List D) (d_bot : D) : ℕ → List D
  | 0 => [d_bot]
  | m + 1 => rev.getD m d_bot :: pushStackAt rev d_bot m

/-- For every `w : List D`, there is an infinite run of `univReductionRPDS k` from
`((), θ'₀, [d_bot])` visiting stack `w ++ [d_bot]` at step `w.length`. -/
theorem univReductionRPDS_exists_run_visiting {k : ℕ} {D : Type*}
    (θ'₀ : Assignment (k + 1) D) (d_bot : D) (w : List D) :
    ∃ ρ : ωSequence (RPDSConfig (k + 1) Unit D),
      (univReductionRPDS k).IsRun ρ ∧
      ρ 0 = ⟨(), θ'₀, [d_bot]⟩ ∧
      ∃ θ' : Assignment (k + 1) D,
        ρ w.length = ⟨(), θ', w ++ [d_bot]⟩ ∧ restrictAssign θ' = restrictAssign θ'₀ := by
  let rev := w.reverse
  let assignAt : ℕ → Assignment (k + 1) D
    | 0 => θ'₀
    | m + 1 => extendAssign (restrictAssign θ'₀) (rev.getD m d_bot)
  let ρ : ωSequence (RPDSConfig (k + 1) Unit D) :=
    ⟨fun n => ⟨(), assignAt n, pushStackAt rev d_bot n⟩⟩
  have hstack_ne : ∀ m, ∃ d u, pushStackAt rev d_bot m = d :: u := by
    intro m
    cases m with
    | zero => exact ⟨d_bot, [], rfl⟩
    | succ m' => exact ⟨rev.getD m' d_bot, pushStackAt rev d_bot m', rfl⟩
  have hrest_at : ∀ m, restrictAssign (assignAt m) = restrictAssign θ'₀ := by
    intro m
    cases m with
    | zero => rfl
    | succ _ => exact restrictAssign_extendAssign _ _
  have hrun : (univReductionRPDS k).IsRun ρ := by
    rw [RPDS.isRun_iff]
    intro m
    obtain ⟨d, u, hstk⟩ := hstack_ne m
    rw [univReductionRPDS_step_iff]
    refine ⟨assignAt m, assignAt (m + 1), d, u, ?_, ?_, ?_⟩
    · change RPDSConfig.mk () (assignAt m) (pushStackAt rev d_bot m) = _
      rw [hstk]
    · change RPDSConfig.mk () (assignAt (m + 1)) (pushStackAt rev d_bot (m + 1)) = _
      simp only [assignAt, extendAssign_last, pushStackAt, hstk]
    · rw [hrest_at (m + 1), hrest_at m]
  have htake : ∀ m ≤ rev.length, pushStackAt rev d_bot m = (rev.take m).reverse ++ [d_bot] := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m' ih =>
      intro hm
      have hlt : m' < rev.length := by omega
      have hget : rev.getD m' d_bot = rev[m'] := by
        simp [List.getD, List.getElem?_eq_getElem hlt]
      have htake_succ : rev.take (m' + 1) = rev.take m' ++ [rev[m']] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]; simp
      simp only [pushStackAt, ih (by omega), hget, htake_succ, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have hfinal : pushStackAt rev d_bot w.length = w ++ [d_bot] := by
    have hlen : w.length = rev.length := (List.length_reverse).symm
    rw [hlen, htake rev.length le_rfl, List.take_length, List.reverse_reverse]
  refine ⟨ρ, hrun, rfl, assignAt w.length, ?_, hrest_at w.length⟩
  change RPDSConfig.mk () (assignAt w.length) (pushStackAt rev d_bot w.length) = _
  rw [hfinal]

/-- Helper predicate: a `(k + 1)`-guard `φ'` restricts on `liftRegSym` to a `k`-guard `φ`. -/
@[expose] def GuardRestrictsTo {k : ℕ} (φ' : RegEquivRel (k + 1)) (φ : RegEquivRel k) : Prop :=
  ∀ s₁ s₂ : RegSym k, φ'.rel (liftRegSym s₁) (liftRegSym s₂) = φ.rel s₁ s₂

/-- Helper predicate: a `(k + 1)`-guard `φ'` checks `ψ` on the first `k` left registers and sets
all `k + 1` right registers equal to one another. -/
@[expose] def IsBotPopGuard {k : ℕ} (φ' : RegEquivRel (k + 1)) (ψ : RegAssignRel k) : Prop :=
  (∀ i j : Fin k, φ'.rel (.left i.castSucc) (.left j.castSucc) = ψ.rel i j) ∧
  (∀ i j : Fin (k + 1), φ'.rel (.right i) (.right j) = true)

/-- The all-equal register assignment equivalence relation on `Fin m`. -/
@[expose] def allEqAssignRel (m : ℕ) : RegAssignRel m where
  rel _ _ := true
  refl _ := rfl
  symm _ _ _ := rfl
  trans _ _ _ _ _ := rfl

/-- Relation predicate of `allEqAssignRel`. -/
@[simp] theorem allEqAssignRel_rel (m : ℕ) (i j : Fin m) :
    (allEqAssignRel m).rel i j = true := by rfl

/-- The `(k + 1)`-RA `A'` simulating `A` from `q₀` on `w` and popping the bottom marker `d_bot`
on the final step (`main.tex:857-864`). Its state space `Unit ⊕ (Q ⊕ Unit)` directly matches
`RPDS.IsRegular` with `P = Unit` and `QExt = Q ⊕ Unit`. -/
@[expose] def univReductionRA {k : ℕ} {Q : Type*} (A : RA k Q) (q₀ : Q) :
    RA (k + 1) (Unit ⊕ (Q ⊕ Unit)) where
  init := Set.range Sum.inl
  accept := { p | p.1 = Sum.inr (Sum.inr ()) ∧ p.2 = allEqAssignRel (k + 1) }
  rules :=
    { r |
      (∃ (q : Q) (φ : RegEquivRel k),
        q₀ ∈ A.init ∧ r.src = Sum.inl () ∧ r.dst = Sum.inr (Sum.inl q) ∧
        ⟨q₀, φ, q⟩ ∈ A.rules ∧ GuardRestrictsTo r.guard φ) ∨
      (∃ (p q : Q) (φ : RegEquivRel k),
        r.src = Sum.inr (Sum.inl p) ∧ r.dst = Sum.inr (Sum.inl q) ∧
        ⟨p, φ, q⟩ ∈ A.rules ∧ GuardRestrictsTo r.guard φ) ∨
      (∃ ψ : RegAssignRel k,
        q₀ ∈ A.init ∧ r.src = Sum.inl () ∧ r.dst = Sum.inr (Sum.inr ()) ∧
        (q₀, ψ) ∈ A.accept ∧ IsBotPopGuard r.guard ψ) ∨
      (∃ (p : Q) (ψ : RegAssignRel k),
        r.src = Sum.inr (Sum.inl p) ∧ r.dst = Sum.inr (Sum.inr ()) ∧
        (p, ψ) ∈ A.accept ∧ IsBotPopGuard r.guard ψ) }

/-- Accepting-condition characterization of `univReductionRA`. -/
theorem mem_univReductionRA_accept_iff {k : ℕ} {Q : Type*} (A : RA k Q) (q₀ : Q)
    (p : (Unit ⊕ (Q ⊕ Unit)) × RegAssignRel (k + 1)) :
    p ∈ (univReductionRA A q₀).accept ↔
      p.1 = Sum.inr (Sum.inr ()) ∧ p.2 = allEqAssignRel (k + 1) :=
  by rfl

private lemma ra_steps_nil_eq {k : ℕ} {Q D : Type*} (A : RA k Q)
    {p : Q} {θ : Assignment k D} {c' : RPDSConfig k Q D}
    (h : A.Steps ⟨p, θ, []⟩ c') : c' = ⟨p, θ, []⟩ := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ =>
    rw [RA.step_iff] at hstep
    rcases hstep with ⟨_, _, _, _, _, _, _, h1, _, _, _⟩
    cases h1

private lemma univReductionRA_not_step_sink {k : ℕ} {Q D : Type*}
    (A : RA k Q) (q₀ : Q) (θ : Assignment (k + 1) D) (u : List D)
    (c' : RPDSConfig (k + 1) (Unit ⊕ (Q ⊕ Unit)) D) :
    ¬ (univReductionRA A q₀).Step ⟨Sum.inr (Sum.inr ()), θ, u⟩ c' := by
  intro h
  rw [RA.step_iff] at h
  rcases h with ⟨p, q, φ, θ₁, θ₂, d, u', h1, _, hmem, _⟩
  cases h1
  rcases hmem with ⟨_, _, _, hsrc, _⟩ | ⟨_, _, _, hsrc, _⟩ |
    ⟨_, _, hsrc, _⟩ | ⟨_, _, hsrc, _⟩ <;> cases hsrc

private lemma univReductionRA_accept_sim_iff {k : ℕ} {Q D : Type*}
    (A : RA k Q) (q₀ : Q) (d_bot : D) :
    ∀ (w : List D) (p : Q) (θ : Assignment (k + 1) D),
      (∃ c'', (univReductionRA A q₀).Steps ⟨Sum.inr (Sum.inl p), θ, w ++ [d_bot]⟩ c'' ∧
          (univReductionRA A q₀).Accepting c'') ↔
        ∃ c', A.Steps ⟨p, restrictAssign θ, w⟩ c' ∧ A.Accepting c' := by
  intro w
  induction w with
  | nil =>
    intro p θ
    constructor
    · rintro ⟨c'', hsteps, hacc⟩
      cases hsteps using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have hstk := ((RA.accepting_iff _ _).mp hacc).1
        simp at hstk
      | head hstep hrest =>
        rw [RA.step_iff] at hstep
        rcases hstep with ⟨s₁, s₂, φ', θ₁, θ₂, d, u, h1, rfl, hmem, hsat⟩
        cases h1
        have heq := ra_steps_nil_eq (univReductionRA A q₀) hrest
        subst heq
        obtain ⟨_, ψ', hacc_mem, _⟩ := (RA.accepting_iff _ _).mp hacc
        have hs₂ : s₂ = Sum.inr (Sum.inr ()) := hacc_mem.1
        subst hs₂
        rcases hmem with ⟨_, _, _, _, hdst, _⟩ | ⟨_, _, _, _, hdst, _⟩ |
          ⟨_, _, hsrc, _⟩ | ⟨p', ψ, hsrc, _, hp_acc, hbot⟩
        · cases hdst
        · cases hdst
        · cases hsrc
        · cases hsrc
          refine ⟨⟨p, restrictAssign θ, []⟩, .refl, (RA.accepting_iff _ _).mpr ⟨rfl, ψ, hp_acc, ?_⟩⟩
          rw [RegAssignRel.satisfies_iff]
          intro i j
          rw [← hbot.1 i j]
          exact (RegEquivRel.satisfies_iff _ _ _ _).mp hsat (.left i.castSucc) (.left j.castSucc)
    · rintro ⟨c', hsteps, hacc⟩
      have heq := ra_steps_nil_eq A hsteps
      subst heq
      obtain ⟨_, ψ, hp_acc, hsatψ⟩ := (RA.accepting_iff _ _).mp hacc
      let θ_end : Assignment (k + 1) D := fun _ => d_bot
      let φ' : RegEquivRel (k + 1) := RegEquivRel.ofTriple θ d_bot θ_end
      have hsat_of := (RegEquivRel.satisfies_iff θ d_bot θ_end φ').mp
        (RegEquivRel.satisfies_ofTriple θ d_bot θ_end)
      have hbot : IsBotPopGuard φ' ψ := by
        refine ⟨fun i j => ?_, fun i j => ?_⟩
        · exact Bool.eq_iff_iff.mpr
            ((hsat_of (.left i.castSucc) (.left j.castSucc)).trans
              ((RegAssignRel.satisfies_iff _ _).mp hsatψ i j).symm)
        · exact (hsat_of (.right i) (.right j)).mpr rfl
      have hrule : ⟨Sum.inr (Sum.inl p), φ', Sum.inr (Sum.inr ())⟩ ∈
          (univReductionRA A q₀).rules :=
        Or.inr (Or.inr (Or.inr ⟨p, ψ, rfl, rfl, hp_acc, hbot⟩))
      have hstep : (univReductionRA A q₀).Step
          ⟨Sum.inr (Sum.inl p), θ, [d_bot]⟩ ⟨Sum.inr (Sum.inr ()), θ_end, []⟩ :=
        (RA.step_iff _ _ _).mpr ⟨_, _, φ', θ, θ_end, d_bot, [], rfl, rfl, hrule,
          RegEquivRel.satisfies_ofTriple θ d_bot θ_end⟩
      refine ⟨⟨Sum.inr (Sum.inr ()), θ_end, []⟩, Relation.ReflTransGen.single hstep,
        (RA.accepting_iff _ _).mpr ⟨rfl, allEqAssignRel (k + 1), ⟨rfl, rfl⟩,
          (RegAssignRel.satisfies_iff _ _).mpr fun _ _ => by simp [allEqAssignRel, θ_end]⟩⟩
  | cons d w' ih =>
    intro p θ
    constructor
    · rintro ⟨c'', hsteps, hacc⟩
      cases hsteps using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have hstk := ((RA.accepting_iff _ _).mp hacc).1
        simp at hstk
      | head hstep hrest =>
        rw [RA.step_iff] at hstep
        rcases hstep with ⟨s₁, s₂, φ', θ₁, θ₂, d₁, u, h1, rfl, hmem, hsat⟩
        cases h1
        rcases hmem with ⟨_, _, _, hsrc, _⟩ | ⟨p', q, φ, hsrc, hdst, hArule, hres⟩ |
          ⟨_, _, hsrc, _⟩ | ⟨p', ψ, hsrc, hdst, _, _⟩
        · cases hsrc
        · cases hsrc; cases hdst
          obtain ⟨c', hc'steps, hc'acc⟩ := (ih q θ₂).mp ⟨c'', hrest, hacc⟩
          have hsatA : φ.Satisfies (restrictAssign θ) d (restrictAssign θ₂) := by
            rw [RegEquivRel.satisfies_iff]
            intro a b
            rw [← hres a b]
            simpa only [eval_liftRegSym] using
              (RegEquivRel.satisfies_iff _ _ _ _).mp hsat (liftRegSym a) (liftRegSym b)
          have hstepA : A.Step ⟨p, restrictAssign θ, d :: w'⟩ ⟨q, restrictAssign θ₂, w'⟩ :=
            (RA.step_iff _ _ _).mpr ⟨_, _, φ, _, _, d, w', rfl, rfl, hArule, hsatA⟩
          exact ⟨c', Relation.ReflTransGen.head hstepA hc'steps, hc'acc⟩
        · cases hsrc
        · cases hsrc; cases hdst
          cases hrest using Relation.ReflTransGen.head_induction_on with
          | refl =>
            have hstk := ((RA.accepting_iff _ _).mp hacc).1
            simp at hstk
          | head hbad _ =>
            exact False.elim (univReductionRA_not_step_sink A q₀ _ _ _ hbad)
    · rintro ⟨c', hsteps, hacc⟩
      cases hsteps using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have hstk := ((RA.accepting_iff _ _).mp hacc).1
        simp at hstk
      | head hstep hrest =>
        rw [RA.step_iff] at hstep
        rcases hstep with ⟨p', q, φ, θ₁, θ₂, d₁, u, h1, rfl, hArule, hsatA⟩
        cases h1
        let θ₂' : Assignment (k + 1) D := extendAssign θ₂ d
        let φ' : RegEquivRel (k + 1) := RegEquivRel.ofTriple θ d θ₂'
        have hsat_of := (RegEquivRel.satisfies_iff θ d θ₂' φ').mp
          (RegEquivRel.satisfies_ofTriple θ d θ₂')
        have hres : GuardRestrictsTo φ' φ := by
          intro a b
          refine Bool.eq_iff_iff.mpr ?_
          rw [hsat_of (liftRegSym a) (liftRegSym b), eval_liftRegSym, eval_liftRegSym,
            restrictAssign_extendAssign]
          exact ((RegEquivRel.satisfies_iff _ _ _ _).mp hsatA a b).symm
        have hrule : ⟨Sum.inr (Sum.inl p), φ', Sum.inr (Sum.inl q)⟩ ∈
            (univReductionRA A q₀).rules :=
          Or.inr (Or.inl ⟨p, q, φ, rfl, rfl, hArule, hres⟩)
        have hstep' : (univReductionRA A q₀).Step
            ⟨Sum.inr (Sum.inl p), θ, d :: (w' ++ [d_bot])⟩
            ⟨Sum.inr (Sum.inl q), θ₂', w' ++ [d_bot]⟩ :=
          (RA.step_iff _ _ _).mpr ⟨_, _, φ', θ, θ₂', d, w' ++ [d_bot], rfl, rfl, hrule,
            RegEquivRel.satisfies_ofTriple θ d θ₂'⟩
        have hrest' : ∃ c', A.Steps ⟨q, restrictAssign θ₂', w'⟩ c' ∧ A.Accepting c' := by
          rw [restrictAssign_extendAssign]
          exact ⟨c', hrest, hacc⟩
        obtain ⟨c'', hsteps'', hacc''⟩ := (ih q θ₂').mpr hrest'
        exact ⟨c'', Relation.ReflTransGen.head hstep' hsteps'', hacc''⟩

/-- Exact language equivalence for `univReductionRA` (`main.tex:860-863`):
for any `θ'₀` extending `θ₀` and any stack bottom `d_bot`,
`(q₀, restrictAssign θ'₀, w) ∈ L(A) ↔ (Sum.inl (), θ'₀, w ++ [d_bot]) ∈ L(univReductionRA A q₀)`. -/
theorem univReductionRA_language_iff {k : ℕ} {Q D : Type*}
    (A : RA k Q) (q₀ : Q) (θ'₀ : Assignment (k + 1) D) (d_bot : D) (w : List D) :
    (⟨Sum.inl (), θ'₀, w ++ [d_bot]⟩ : RPDSConfig (k + 1) (Unit ⊕ (Q ⊕ Unit)) D) ∈
        (univReductionRA A q₀).language ↔
      (⟨q₀, restrictAssign θ'₀, w⟩ : RPDSConfig k Q D) ∈ A.language := by
  rw [RA.mem_language_iff, RA.mem_language_iff]
  have hinit' : (Sum.inl () : Unit ⊕ (Q ⊕ Unit)) ∈ (univReductionRA A q₀).init := ⟨(), rfl⟩
  simp only [hinit', true_and]
  cases w with
  | nil =>
    constructor
    · rintro ⟨c'', hsteps, hacc⟩
      cases hsteps using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have hstk := ((RA.accepting_iff _ _).mp hacc).1
        simp at hstk
      | head hstep hrest =>
        rw [RA.step_iff] at hstep
        rcases hstep with ⟨s₁, s₂, φ', θ₁, θ₂, d, u, h1, rfl, hmem, hsat⟩
        cases h1
        have heq := ra_steps_nil_eq (univReductionRA A q₀) hrest
        subst heq
        obtain ⟨_, ψ', hacc_mem, _⟩ := (RA.accepting_iff _ _).mp hacc
        have hs₂ : s₂ = Sum.inr (Sum.inr ()) := hacc_mem.1
        subst hs₂
        rcases hmem with ⟨_, _, _, _, hdst, _⟩ | ⟨_, _, _, hsrc, _⟩ |
          ⟨ψ, hq₀, _, _, hq_acc, hbot⟩ | ⟨_, _, hsrc, _⟩
        · cases hdst
        · cases hsrc
        · refine ⟨hq₀, ⟨q₀, restrictAssign θ'₀, []⟩, .refl,
            (RA.accepting_iff _ _).mpr ⟨rfl, ψ, hq_acc, ?_⟩⟩
          rw [RegAssignRel.satisfies_iff]
          intro i j
          rw [← hbot.1 i j]
          exact (RegEquivRel.satisfies_iff _ _ _ _).mp hsat (.left i.castSucc) (.left j.castSucc)
        · cases hsrc
    · rintro ⟨hq₀, c', hsteps, hacc⟩
      have heq := ra_steps_nil_eq A hsteps
      subst heq
      obtain ⟨_, ψ, hq_acc, hsatψ⟩ := (RA.accepting_iff _ _).mp hacc
      let θ_end : Assignment (k + 1) D := fun _ => d_bot
      let φ' : RegEquivRel (k + 1) := RegEquivRel.ofTriple θ'₀ d_bot θ_end
      have hsat_of := (RegEquivRel.satisfies_iff θ'₀ d_bot θ_end φ').mp
        (RegEquivRel.satisfies_ofTriple θ'₀ d_bot θ_end)
      have hbot : IsBotPopGuard φ' ψ := by
        refine ⟨fun i j => ?_, fun i j => ?_⟩
        · exact Bool.eq_iff_iff.mpr
            ((hsat_of (.left i.castSucc) (.left j.castSucc)).trans
              ((RegAssignRel.satisfies_iff _ _).mp hsatψ i j).symm)
        · exact (hsat_of (.right i) (.right j)).mpr rfl
      have hrule : ⟨Sum.inl (), φ', Sum.inr (Sum.inr ())⟩ ∈ (univReductionRA A q₀).rules :=
        Or.inr (Or.inr (Or.inl ⟨ψ, hq₀, rfl, rfl, hq_acc, hbot⟩))
      have hstep : (univReductionRA A q₀).Step
          ⟨Sum.inl (), θ'₀, [d_bot]⟩ ⟨Sum.inr (Sum.inr ()), θ_end, []⟩ :=
        (RA.step_iff _ _ _).mpr ⟨_, _, φ', θ'₀, θ_end, d_bot, [], rfl, rfl, hrule,
          RegEquivRel.satisfies_ofTriple θ'₀ d_bot θ_end⟩
      exact ⟨⟨Sum.inr (Sum.inr ()), θ_end, []⟩, Relation.ReflTransGen.single hstep,
        (RA.accepting_iff _ _).mpr ⟨rfl, allEqAssignRel (k + 1), ⟨rfl, rfl⟩,
          (RegAssignRel.satisfies_iff _ _).mpr fun _ _ => by simp [allEqAssignRel, θ_end]⟩⟩
  | cons d w' =>
    constructor
    · rintro ⟨c'', hsteps, hacc⟩
      cases hsteps using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have hstk := ((RA.accepting_iff _ _).mp hacc).1
        simp at hstk
      | head hstep hrest =>
        rw [RA.step_iff] at hstep
        rcases hstep with ⟨s₁, s₂, φ', θ₁, θ₂, d₁, u, h1, rfl, hmem, hsat⟩
        cases h1
        rcases hmem with ⟨q, φ, hq₀, _, hdst, hArule, hres⟩ | ⟨_, _, _, hsrc, _⟩ |
          ⟨_, _, _, hdst, _⟩ | ⟨_, _, hsrc, _⟩
        · cases hdst
          obtain ⟨c', hc'steps, hc'acc⟩ :=
            (univReductionRA_accept_sim_iff A q₀ d_bot w' q θ₂).mp ⟨c'', hrest, hacc⟩
          have hsatA : φ.Satisfies (restrictAssign θ'₀) d (restrictAssign θ₂) := by
            rw [RegEquivRel.satisfies_iff]
            intro a b
            rw [← hres a b]
            simpa only [eval_liftRegSym] using
              (RegEquivRel.satisfies_iff _ _ _ _).mp hsat (liftRegSym a) (liftRegSym b)
          have hstepA : A.Step ⟨q₀, restrictAssign θ'₀, d :: w'⟩ ⟨q, restrictAssign θ₂, w'⟩ :=
            (RA.step_iff _ _ _).mpr ⟨_, _, φ, _, _, d, w', rfl, rfl, hArule, hsatA⟩
          exact ⟨hq₀, c', Relation.ReflTransGen.head hstepA hc'steps, hc'acc⟩
        · cases hsrc
        · cases hdst
          cases hrest using Relation.ReflTransGen.head_induction_on with
          | refl =>
            have hstk := ((RA.accepting_iff _ _).mp hacc).1
            simp at hstk
          | head hbad _ =>
            exact False.elim (univReductionRA_not_step_sink A q₀ _ _ _ hbad)
        · cases hsrc
    · rintro ⟨hq₀, c', hsteps, hacc⟩
      cases hsteps using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have hstk := ((RA.accepting_iff _ _).mp hacc).1
        simp at hstk
      | head hstep hrest =>
        rw [RA.step_iff] at hstep
        rcases hstep with ⟨p', q, φ, θ₁, θ₂, d₁, u, h1, rfl, hArule, hsatA⟩
        cases h1
        let θ₂' : Assignment (k + 1) D := extendAssign θ₂ d
        let φ' : RegEquivRel (k + 1) := RegEquivRel.ofTriple θ'₀ d θ₂'
        have hsat_of := (RegEquivRel.satisfies_iff θ'₀ d θ₂' φ').mp
          (RegEquivRel.satisfies_ofTriple θ'₀ d θ₂')
        have hres : GuardRestrictsTo φ' φ := by
          intro a b
          refine Bool.eq_iff_iff.mpr ?_
          rw [hsat_of (liftRegSym a) (liftRegSym b), eval_liftRegSym, eval_liftRegSym,
            restrictAssign_extendAssign]
          exact ((RegEquivRel.satisfies_iff _ _ _ _).mp hsatA a b).symm
        have hrule : ⟨Sum.inl (), φ', Sum.inr (Sum.inl q)⟩ ∈ (univReductionRA A q₀).rules :=
          Or.inl ⟨q, φ, hq₀, rfl, rfl, hArule, hres⟩
        have hstep' : (univReductionRA A q₀).Step
            ⟨Sum.inl (), θ'₀, d :: (w' ++ [d_bot])⟩
            ⟨Sum.inr (Sum.inl q), θ₂', w' ++ [d_bot]⟩ :=
          (RA.step_iff _ _ _).mpr ⟨_, _, φ', θ'₀, θ₂', d, w' ++ [d_bot], rfl, rfl, hrule,
            RegEquivRel.satisfies_ofTriple θ'₀ d θ₂'⟩
        have hrest' : ∃ c', A.Steps ⟨q, restrictAssign θ₂', w'⟩ c' ∧ A.Accepting c' := by
          rw [restrictAssign_extendAssign]
          exact ⟨c', hrest, hacc⟩
        obtain ⟨c'', hsteps'', hacc''⟩ :=
          (univReductionRA_accept_sim_iff A q₀ d_bot w' q θ₂').mpr hrest'
        exact ⟨c'', Relation.ReflTransGen.head hstep' hsteps'', hacc''⟩

/-- Regular valuation `Λ` over single atomic proposition `Unit` (`At = {A}`, `main.tex:865-867`):
`Λ(c) = {()}` iff `c ∈ L(univReductionRA A q₀)`. -/
@[expose] def univReductionVal {k : ℕ} {Q D : Type*} (A : RA k Q) (q₀ : Q) :
    RPDSConfig (k + 1) Unit D → Set Unit :=
  fun c => { _u : Unit | (⟨Sum.inl c.state, c.assign, c.stack⟩ :
    RPDSConfig (k + 1) (Unit ⊕ (Q ⊕ Unit)) D) ∈ (univReductionRA A q₀).language }

/-- `univReductionVal A q₀` is a regular valuation whenever `Q` is finite (`main.tex:865-867`). -/
theorem univReductionVal_isRegular {k : ℕ} {Q : Type} [Finite Q] {D : Type*}
    (A : RA k Q) (q₀ : Q) :
    RPDS.IsRegularValuation (univReductionVal (D := D) A q₀) := by
  rw [RPDS.isRegularValuation_iff]
  intro _
  rw [RPDS.isRegular_iff]
  exact ⟨Q ⊕ Unit, inferInstance, univReductionRA A q₀, rfl, fun p θ w => Iff.rfl⟩

/-- Semantic reduction of RA universality to general RPDS LTL model checking
(`main.tex:871-875`): `(q₀, θ₀, w) ∈ L(A)` for all `w ∈ D*` iff every run of
`univReductionRPDS k` from `((), θ'₀, [d_bot])` satisfies `□ A` under `univReductionVal A q₀`. -/
theorem raUniversality_iff_rpdsModelCheck {k : ℕ} {Q D : Type*}
    (A : RA k Q) (q₀ : Q) (θ₀ : Assignment k D) (θ'₀ : Assignment (k + 1) D)
    (hθ : restrictAssign θ'₀ = θ₀) (d_bot : D) :
    (∀ w : List D, (⟨q₀, θ₀, w⟩ : RPDSConfig k Q D) ∈ A.language) ↔
      (univReductionRPDS k).SatisfiesLTL (univReductionVal A q₀)
        (LTLFormula.always (.atom ())) ⟨(), θ'₀, [d_bot]⟩ := by
  rw [RPDS.satisfiesLTL_iff]
  constructor
  · intro huniv ρ hrun hinit
    rw [LTLFormula.satisfies_always_atom_iff]
    intro j
    obtain ⟨w, θ', hρj, hrest⟩ := univReductionRPDS_run_form θ'₀ d_bot hrun hinit j
    change () ∈ univReductionVal A q₀ (ρ j)
    rw [hρj]
    change (⟨Sum.inl (), θ', w ++ [d_bot]⟩ :
      RPDSConfig (k + 1) (Unit ⊕ (Q ⊕ Unit)) D) ∈ (univReductionRA A q₀).language
    rw [univReductionRA_language_iff A q₀ θ' d_bot w, hrest, hθ]
    exact huniv w
  · intro hmc w
    obtain ⟨ρ, hrun, hinit, θ', hρw, hrest⟩ := univReductionRPDS_exists_run_visiting θ'₀ d_bot w
    have hsat := (LTLFormula.satisfies_always_atom_iff (ρ.map (univReductionVal A q₀)) ()).mp
      (hmc ρ hrun hinit) w.length
    change () ∈ univReductionVal A q₀ (ρ w.length) at hsat
    rw [hρw] at hsat
    change (⟨Sum.inl (), θ', w ++ [d_bot]⟩ :
      RPDSConfig (k + 1) (Unit ⊕ (Q ⊕ Unit)) D) ∈ (univReductionRA A q₀).language at hsat
    rw [univReductionRA_language_iff A q₀ θ' d_bot w, hrest, hθ] at hsat
    exact hsat

/-! ### Concrete `Primcodable` RPDS model checking problem (`main.tex:753-788, 829-832`) -/

/-- Polish prefix encoding of an arbitrary `LTLFormula ℕ` as a `List ℕ`. -/
@[expose] def encodeLTL : LTLFormula ℕ → List ℕ
  | .tt => [0]
  | .atom a => [1, a]
  | .neg φ => 2 :: encodeLTL φ
  | .and φ₁ φ₂ => 3 :: encodeLTL φ₁ ++ encodeLTL φ₂
  | .next φ => 4 :: encodeLTL φ
  | .until φ₁ φ₂ => 5 :: encodeLTL φ₁ ++ encodeLTL φ₂

/-- Fueled Polish prefix parser for `LTLFormula ℕ`. -/
@[expose] def decodeLTLGo : ℕ → List ℕ → LTLFormula ℕ × List ℕ
  | 0, rest => (.tt, rest)
  | _ + 1, [] => (.tt, [])
  | _ + 1, 0 :: rest => (.tt, rest)
  | _ + 1, 1 :: a :: rest => (.atom a, rest)
  | n + 1, 2 :: rest =>
    let r := decodeLTLGo n rest
    (.neg r.1, r.2)
  | n + 1, 3 :: rest =>
    let r₁ := decodeLTLGo n rest
    let r₂ := decodeLTLGo n r₁.2
    (.and r₁.1 r₂.1, r₂.2)
  | n + 1, 4 :: rest =>
    let r := decodeLTLGo n rest
    (.next r.1, r.2)
  | n + 1, 5 :: rest =>
    let r₁ := decodeLTLGo n rest
    let r₂ := decodeLTLGo n r₁.2
    (.until r₁.1 r₂.1, r₂.2)
  | _ + 1, _ :: rest => (.tt, rest)

/-- Decode a Polish prefix `List ℕ` into an `LTLFormula ℕ`. -/
@[expose] def decodeLTL (code : List ℕ) : LTLFormula ℕ :=
  (decodeLTLGo code.length code).1

private lemma decodeLTLGo_encodeLTL : ∀ (φ : LTLFormula ℕ) (rest : List ℕ) (n : ℕ),
    (encodeLTL φ).length ≤ n →
    decodeLTLGo n (encodeLTL φ ++ rest) = (φ, rest) := by
  intro φ
  induction φ with
  | tt =>
    intro rest n hn
    cases n with
    | zero => simp [encodeLTL] at hn
    | succ _ => rfl
  | atom a =>
    intro rest n hn
    cases n with
    | zero => simp [encodeLTL] at hn
    | succ _ => rfl
  | neg φ ih =>
    intro rest n hn
    cases n with
    | zero => simp [encodeLTL] at hn
    | succ m =>
      simp only [encodeLTL, List.cons_append, decodeLTLGo]
      rw [ih rest m (by simp [encodeLTL] at hn; omega)]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro rest n hn
    cases n with
    | zero => simp [encodeLTL] at hn
    | succ m =>
      simp only [encodeLTL, List.cons_append, List.append_assoc, decodeLTLGo]
      have h1 : (encodeLTL φ₁).length ≤ m := by simp [encodeLTL] at hn; omega
      have h2 : (encodeLTL φ₂).length ≤ m := by simp [encodeLTL] at hn; omega
      rw [ih₁ (encodeLTL φ₂ ++ rest) m h1, ih₂ rest m h2]
  | next φ ih =>
    intro rest n hn
    cases n with
    | zero => simp [encodeLTL] at hn
    | succ m =>
      simp only [encodeLTL, List.cons_append, decodeLTLGo]
      rw [ih rest m (by simp [encodeLTL] at hn; omega)]
  | «until» φ₁ φ₂ ih₁ ih₂ =>
    intro rest n hn
    cases n with
    | zero => simp [encodeLTL] at hn
    | succ m =>
      simp only [encodeLTL, List.cons_append, List.append_assoc, decodeLTLGo]
      have h1 : (encodeLTL φ₁).length ≤ m := by simp [encodeLTL] at hn; omega
      have h2 : (encodeLTL φ₂).length ≤ m := by simp [encodeLTL] at hn; omega
      rw [ih₁ (encodeLTL φ₂ ++ rest) m h1, ih₂ rest m h2]

/-- Every `LTLFormula ℕ` is faithfully round-tripped by `decodeLTL ∘ encodeLTL`. -/
theorem decodeLTL_encodeLTL (φ : LTLFormula ℕ) : decodeLTL (encodeLTL φ) = φ := by
  have h := decodeLTLGo_encodeLTL φ [] (encodeLTL φ).length le_rfl
  simpa [decodeLTL] using congrArg Prod.fst h

/-- Concrete finite `k`-RA recognizing the configurations where atomic proposition `atom` holds.
States `0 .. numStates - 1` correspond to `Sum.inl` (RPDS states) and `numStates .. numStates +
numExtStates - 1` correspond to `Sum.inr` (auxiliary RA states). -/
@[ext]
structure FinRegAtomRA : Type where
  /-- Atomic proposition index `a : ℕ`. -/
  atom : ℕ
  /-- Number of auxiliary RA states `|QExt|`. -/
  numExtStates : ℕ
  /-- Accepting conditions `(stateIdx, assignLabels) ∈ ξ`. -/
  acceptConds : List (ℕ × List ℕ)
  /-- Pop transition rules `(srcIdx, guardLabels, dstIdx) ∈ δ`. -/
  rules : List (ℕ × List ℕ × ℕ)
  deriving DecidableEq

namespace FinRegAtomRA

/-- Tuple equivalence for deriving `Primcodable FinRegAtomRA`. -/
@[expose] def equivTuple :
    FinRegAtomRA ≃ ℕ × ℕ × List (ℕ × List ℕ) × List (ℕ × List ℕ × ℕ) where
  toFun r := (r.atom, r.numExtStates, r.acceptConds, r.rules)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable FinRegAtomRA :=
  Primcodable.ofEquiv _ equivTuple

/-- Map a `Fin numStates ⊕ Fin numExtStates` state to its flat index in `ℕ`. -/
@[expose] def stateIdx {numStates numExtStates : ℕ} :
    Fin numStates ⊕ Fin numExtStates → ℕ
  | .inl p => p.1
  | .inr q => numStates + q.1

/-- Flat index of an RPDS state `Sum.inl p`. -/
@[simp] theorem stateIdx_inl {numStates numExtStates : ℕ} (p : Fin numStates) :
    stateIdx (numExtStates := numExtStates) (.inl p) = p.1 := by rfl

/-- Flat index of an auxiliary RA state `Sum.inr q`. -/
@[simp] theorem stateIdx_inr {numStates numExtStates : ℕ} (q : Fin numExtStates) :
    stateIdx (numStates := numStates) (.inr q) = numStates + q.1 := by rfl

/-- The `k`-RA over `Fin numStates ⊕ Fin r.numExtStates` denoted by `r : FinRegAtomRA`. -/
@[expose] def toRA (k numStates : ℕ) (r : FinRegAtomRA) :
    RA k (Fin numStates ⊕ Fin r.numExtStates) where
  init := Set.range Sum.inl
  accept :=
    { p | ∃ l : List ℕ, (stateIdx p.1, l) ∈ r.acceptConds ∧ p.2 = regAssignOfLabels k l }
  rules :=
    { e | ∃ l : List ℕ,
      (stateIdx e.src, l, stateIdx e.dst) ∈ r.rules ∧ e.guard = regEquivOfLabels k l }

/-- Accepting-condition characterization of `FinRegAtomRA.toRA`. -/
theorem mem_toRA_accept_iff (k numStates : ℕ) (r : FinRegAtomRA)
    (p : (Fin numStates ⊕ Fin r.numExtStates) × RegAssignRel k) :
    p ∈ (r.toRA k numStates).accept ↔
      ∃ l : List ℕ, (stateIdx p.1, l) ∈ r.acceptConds ∧ p.2 = regAssignOfLabels k l :=
  by rfl

end FinRegAtomRA

/-- Concrete finite representation of an instance `(P, Λ, φ, c₀)` of the LTL model checking
problem with regular valuations for general `k`-RPDSs over `D = ℕ` (`main.tex:753-788, 829-832`).
Each RPDS rule `(src, guardLabels, dst, cmdTag, pushReg)` encodes `.pop` (`cmdTag = 0`), `.skip`
(`cmdTag = 1`), or `.push ⟨pushReg, _⟩` (`cmdTag ≥ 2` and `pushReg < k`). -/
@[ext]
structure FinRPDSModelCheckInstance : Type where
  /-- Number of registers `k`. -/
  k : ℕ
  /-- Number of RPDS control states `|P|`. -/
  numStates : ℕ
  /-- RPDS transition rules `(src, guardLabels, dst, cmdTag, pushReg)`. -/
  rules : List (ℕ × List ℕ × ℕ × ℕ × ℕ)
  /-- Regular valuation `Λ`: finite list of `(atom, k-RA)` recognizers. -/
  valAutomata : List FinRegAtomRA
  /-- Polish prefix encoding of the LTL formula `φ : LTLFormula ℕ`. -/
  formulaCode : List ℕ
  /-- Starting control state index `p₀`. -/
  startState : ℕ
  /-- Starting register assignment `θ₀ : Fin k → ℕ` encoded as a list. -/
  startAssign : List ℕ
  /-- Starting stack `w₀ ∈ ℕ*`. -/
  startStack : List ℕ
  deriving DecidableEq

namespace FinRPDSModelCheckInstance

/-- Tuple equivalence for deriving `Primcodable FinRPDSModelCheckInstance`. -/
@[expose] def equivTuple :
    FinRPDSModelCheckInstance ≃
      ℕ × ℕ × List (ℕ × List ℕ × ℕ × ℕ × ℕ) × List FinRegAtomRA ×
        List ℕ × ℕ × List ℕ × List ℕ where
  toFun a :=
    (a.k, a.numStates, a.rules, a.valAutomata, a.formulaCode,
      a.startState, a.startAssign, a.startStack)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable FinRPDSModelCheckInstance :=
  Primcodable.ofEquiv _ equivTuple

/-- Decode `(cmdTag, pushReg)` into an optional `Command (Fin k)`. -/
@[expose] def decodeCmd (k cmdTag pushReg : ℕ) : Option (Command (Fin k)) :=
  if cmdTag = 0 then some .pop
  else if cmdTag = 1 then some .skip
  else if h : pushReg < k then some (.push ⟨pushReg, h⟩)
  else none

/-- Decoding tag `0` produces `.pop`. -/
@[simp] theorem decodeCmd_zero (k pushReg : ℕ) : decodeCmd k 0 pushReg = some .pop := by rfl

/-- Decoding tag `1` produces `.skip`. -/
@[simp] theorem decodeCmd_one (k pushReg : ℕ) : decodeCmd k 1 pushReg = some .skip := by rfl

/-- Decoding tag `tag + 2` produces `.push ⟨pushReg, _⟩` when `pushReg < k`. -/
@[simp] theorem decodeCmd_add_two (k tag pushReg : ℕ) :
    decodeCmd k (tag + 2) pushReg =
      if h : pushReg < k then some (.push ⟨pushReg, h⟩) else none := by
  simp [decodeCmd]

/-- The `k`-RPDS `P` denoted by a `FinRPDSModelCheckInstance`. -/
@[expose] def toRPDS (inst : FinRPDSModelCheckInstance) : RPDS inst.k (Fin inst.numStates) where
  rules :=
    { r | ∃ (l : List ℕ) (tag j : ℕ),
      (r.src.1, l, r.dst.1, tag, j) ∈ inst.rules ∧
      r.guard = regEquivOfLabels inst.k l ∧
      decodeCmd inst.k tag j = some r.cmd }

/-- The regular valuation `Λ : ID_P → Set ℕ` denoted by `inst.valAutomata`. -/
@[expose] def toValuation (inst : FinRPDSModelCheckInstance) :
    RPDSConfig inst.k (Fin inst.numStates) ℕ → Set ℕ :=
  fun c =>
    { a : ℕ |
      match inst.valAutomata.find? (fun r => decide (r.atom = a)) with
      | none => False
      | some r =>
        (⟨Sum.inl c.state, c.assign, c.stack⟩ :
          RPDSConfig inst.k (Fin inst.numStates ⊕ Fin r.numExtStates) ℕ) ∈
            (r.toRA inst.k inst.numStates).language }

/-- Membership characterization for `FinRPDSModelCheckInstance.toValuation`. -/
theorem mem_toValuation_iff (inst : FinRPDSModelCheckInstance)
    (c : RPDSConfig inst.k (Fin inst.numStates) ℕ) (a : ℕ) :
    a ∈ inst.toValuation c ↔
      match inst.valAutomata.find? (fun r => decide (r.atom = a)) with
      | none => False
      | some r =>
        (⟨Sum.inl c.state, c.assign, c.stack⟩ :
          RPDSConfig inst.k (Fin inst.numStates ⊕ Fin r.numExtStates) ℕ) ∈
            (r.toRA inst.k inst.numStates).language :=
  by rfl

/-- The LTL formula `φ : LTLFormula ℕ` denoted by `inst.formulaCode`. -/
@[expose] def toFormula (inst : FinRPDSModelCheckInstance) : LTLFormula ℕ :=
  decodeLTL inst.formulaCode

/-- The starting register assignment `θ₀ : Fin inst.k → ℕ`. -/
@[expose] def toStartAssign (inst : FinRPDSModelCheckInstance) : Assignment inst.k ℕ :=
  fun i => inst.startAssign.getD i.1 0

/-- Register lookup of `FinRPDSModelCheckInstance.toStartAssign`. -/
@[simp] theorem toStartAssign_apply (inst : FinRPDSModelCheckInstance) (i : Fin inst.k) :
    inst.toStartAssign i = inst.startAssign.getD i.1 0 := by rfl

/-- Every `FinRPDSModelCheckInstance` genuinely denotes a regular valuation in the sense of
Definition 8 (`RPDS.IsRegularValuation`, `main.tex:777-781`). -/
theorem isRegularValuation_toValuation (inst : FinRPDSModelCheckInstance) :
    RPDS.IsRegularValuation inst.toValuation := by
  rw [RPDS.isRegularValuation_iff]
  intro a
  rw [RPDS.isRegular_iff]
  cases hfind : inst.valAutomata.find? (fun r => decide (r.atom = a)) with
  | none =>
    refine ⟨Empty, inferInstance, ⟨Set.range Sum.inl, ∅, ∅⟩, rfl, fun p θ w => ?_⟩
    simp only [Set.mem_ofPred_eq, toValuation, hfind, false_iff, RA.mem_language_iff,
      not_and, not_exists]
    intro _ c' _ hacc
    obtain ⟨_, ψ, hψ, _⟩ := (RA.accepting_iff _ _).mp hacc
    exact hψ
  | some r =>
    refine ⟨Fin r.numExtStates, inferInstance, r.toRA inst.k inst.numStates, rfl, fun p θ w => ?_⟩
    simp [toValuation, hfind]

end FinRPDSModelCheckInstance

/-- The LTL model checking problem with regular valuations for general RPDSs
(`main.tex:753-788, 829-832`): given a finite `k`-RPDS `P`, regular valuation `Λ`, LTL formula
`φ`, and starting ID `c₀`, does every infinite run of `P` starting from `c₀` satisfy `φ`? -/
@[expose] def RPDSModelCheckProblem (inst : FinRPDSModelCheckInstance) : Prop :=
  ∃ h : inst.startState < inst.numStates,
    inst.toRPDS.SatisfiesLTL inst.toValuation inst.toFormula
      ⟨⟨inst.startState, h⟩, inst.toStartAssign, inst.startStack⟩

end Papers.arxiv_2203_11826
