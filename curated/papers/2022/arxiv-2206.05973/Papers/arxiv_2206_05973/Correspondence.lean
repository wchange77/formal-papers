module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Li, Francesco Belardinelli, "A
   Sahlqvist-style Correspondence Theorem for Linear-time Temporal Logic", arXiv:2206.05973,
   https://arxiv.org/abs/2206.05973. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05973.Sahlqvist

/-!
# Main Lemma and Sahlqvist Correspondence Theorem for LTL and LTL'

This module formalizes Section 4.2 and Section 4.3 of Rui Li and Francesco Belardinelli,
*A Sahlqvist-style Correspondence Theorem for Linear-time Temporal Logic* (`arXiv:2206.05973`):

* Section 4.2: Prenex extraction of `F_x` operators from `LTL'` untied formulas, replacement of
  negative subformulas by `⊤` (`LTLPrime.replaceNegWithTop`), the minimal assignment `h₀`
  (`main.tex:605–629`), first-order minimal predicates and substitution (`main.tex:599–601`), the
  sharp repaired Main Lemma (`main_lemma_repaired` and `main_lemma_eventuallyFree`), and a
  counterexample (`main_lemma_literal_counterexample`) showing that the literal `F_x`-independent
  biconditional of `main.tex:641–650` fails for `E = F_x q`.
* Section 4.3: Constructive first-order correspondents (`untiedCorrespondentBoundedFO`,
  `sahlqvistCorrespondentFO`, `ltlSahlqvistCorrespondentFO`), the **LTL' Correspondence Theorem**
  (`ltlPrime_sahlqvist_correspondence`, `main.tex:679–766`), and the **LTL Correspondence Theorem**
  (`ltl_sahlqvist_correspondence`, `main.tex:772–773`) in both first-order and second-order forms.
-/

public section

namespace Papers.arxiv_2206_05973

universe u v

open FirstOrder Language

/-! ### First-Order Relabeling and Prenex Index Arithmetic -/

section RelabelFO

/-- Relabel bound path variables of `pathLang.BoundedFormula Empty n` along `f : Fin n → Fin n'`. -/
def relabelFO : {n n' : ℕ} → (Fin n → Fin n') →
    pathLang.BoundedFormula Empty n → pathLang.BoundedFormula Empty n'
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t₁ t₂ =>
      .equal (t₁.relabel (Sum.map id f)) (t₂.relabel (Sum.map id f))
  | _, _, f, .rel R ts =>
      .rel R (fun i => (ts i).relabel (Sum.map id f))
  | _, _, f, .imp φ ψ => .imp (relabelFO f φ) (relabelFO f ψ)
  | _, _, f, .all φ => .all (relabelFO (PathTerm.liftFin f) φ)

private theorem elim_comp_sumMap {M : Type*} {n n' : ℕ}
    (f : Fin n → Fin n') (xs' : Fin n' → M) :
    Sum.elim Empty.elim xs' ∘ Sum.map id f = Sum.elim Empty.elim (xs' ∘ f) := by
  funext v
  cases v with
  | inl e => exact Empty.elim e
  | inr i => rfl

/-- Realization of `relabelFO f φ` matches realization of `φ` under `xs' ∘ f`. -/
theorem realize_relabelFO {State : Type v} (T : TransitionSystem State)
    {n n' : ℕ} (f : Fin n → Fin n') (φ : pathLang.BoundedFormula Empty n)
    (xs' : Fin n' → Path T) :
    (relabelFO f φ).Realize Empty.elim xs' ↔ φ.Realize Empty.elim (xs' ∘ f) := by
  induction φ generalizing n' with
  | falsum => rfl
  | equal t₁ t₂ =>
      simp only [relabelFO, BoundedFormula.Realize, Term.realize_relabel, elim_comp_sumMap]
  | rel R ts =>
      simp only [relabelFO, BoundedFormula.Realize, Term.realize_relabel, elim_comp_sumMap]
  | imp φ ψ ihφ ihψ =>
      simp only [relabelFO, BoundedFormula.realize_imp, ihφ, ihψ]
  | all φ ih =>
      simp only [relabelFO, BoundedFormula.realize_all]
      refine forall_congr' fun a => ?_
      rw [ih (PathTerm.liftFin f) (Fin.snoc xs' a), PathTerm.snoc_comp_liftFin]

private def castAssoc (n m : ℕ) : Fin ((n + 1) + m) → Fin (n + (1 + m)) :=
  fun i => ⟨i.val, by omega⟩

private def joinCons {M : Type*} {m : ℕ} (x : M) (ys : Fin m → M) : Fin (1 + m) → M :=
  fun j => if hj : j.val = 0 then x else ys ⟨j.val - 1, by omega⟩

private theorem append_joinCons_comp_castAssoc {M : Type*} {n m : ℕ}
    (xs : Fin n → M) (x : M) (ys : Fin m → M) :
    Fin.append xs (joinCons x ys) ∘ castAssoc n m = Fin.append (Fin.snoc xs x) ys := by
  funext i
  simp only [Function.comp_apply, castAssoc]
  by_cases hi : i.val < n
  · have h1 : (⟨i.val, by omega⟩ : Fin (n + (1 + m))) = Fin.castAdd (1 + m) ⟨i.val, hi⟩ := rfl
    have h2 : i = Fin.castAdd m (Fin.castSucc ⟨i.val, hi⟩) := by ext; rfl
    rw [h1, Fin.append_left]
    conv_rhs => rw [h2]
    rw [Fin.append_left, Fin.snoc_castSucc]
  · by_cases heq : i.val = n
    · have h1 : (⟨i.val, by omega⟩ : Fin (n + (1 + m))) = Fin.natAdd n ⟨0, by omega⟩ := by
        ext; simp [heq]
      have h2 : i = Fin.castAdd m (Fin.last n) := by ext; simp [heq]
      rw [h1, Fin.append_right]
      conv_rhs => rw [h2]
      rw [Fin.append_left, Fin.snoc_last]
      simp [joinCons]
    · have h1 : (⟨i.val, by omega⟩ : Fin (n + (1 + m))) =
          Fin.natAdd n ⟨i.val - n, by omega⟩ := by
        ext; simp; omega
      have h2 : i = Fin.natAdd (n + 1) ⟨i.val - (n + 1), by omega⟩ := by
        ext; simp; omega
      rw [h1, Fin.append_right]
      conv_rhs => rw [h2]
      rw [Fin.append_right]
      have hne : i.val - n ≠ 0 := by omega
      simp only [joinCons, hne, ↓reduceDIte]
      congr 1

private theorem joinCons_split {M : Type*} {m : ℕ} (zs : Fin (1 + m) → M) :
    joinCons (zs ⟨0, by omega⟩) (fun j : Fin m => zs ⟨j.val + 1, by omega⟩) = zs := by
  funext j
  by_cases hj : j.val = 0
  · simp only [joinCons, hj, ↓reduceDIte]
    congr 1
    exact Fin.ext hj.symm
  · simp only [joinCons, hj, ↓reduceDIte]
    congr 1
    ext
    dsimp
    omega

private def injLeft (n m₁ m₂ : ℕ) : Fin (n + m₁) → Fin (n + (m₁ + m₂)) :=
  fun i => ⟨i.val, by omega⟩

private def injRight (n m₁ m₂ : ℕ) : Fin (n + m₂) → Fin (n + (m₁ + m₂)) :=
  fun i => if hi : i.val < n then ⟨i.val, by omega⟩ else ⟨i.val + m₁, by omega⟩

private theorem append_append_comp_injLeft {M : Type*} {n m₁ m₂ : ℕ}
    (xs : Fin n → M) (ys₁ : Fin m₁ → M) (ys₂ : Fin m₂ → M) :
    Fin.append xs (Fin.append ys₁ ys₂) ∘ injLeft n m₁ m₂ = Fin.append xs ys₁ := by
  funext i
  simp only [Function.comp_apply, injLeft]
  by_cases hi : i.val < n
  · have h1 : (⟨i.val, by omega⟩ : Fin (n + (m₁ + m₂))) =
        Fin.castAdd (m₁ + m₂) ⟨i.val, hi⟩ := rfl
    have h2 : i = Fin.castAdd m₁ ⟨i.val, hi⟩ := by ext; rfl
    rw [h1, Fin.append_left]
    conv_rhs => rw [h2]
    rw [Fin.append_left]
  · have h1 : (⟨i.val, by omega⟩ : Fin (n + (m₁ + m₂))) =
        Fin.natAdd n (Fin.castAdd m₂ ⟨i.val - n, by omega⟩) := by
      ext; simp; omega
    have h2 : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := by
      ext; simp; omega
    rw [h1, Fin.append_right, Fin.append_left]
    conv_rhs => rw [h2]
    rw [Fin.append_right]

private theorem append_append_comp_injRight {M : Type*} {n m₁ m₂ : ℕ}
    (xs : Fin n → M) (ys₁ : Fin m₁ → M) (ys₂ : Fin m₂ → M) :
    Fin.append xs (Fin.append ys₁ ys₂) ∘ injRight n m₁ m₂ = Fin.append xs ys₂ := by
  funext i
  simp only [Function.comp_apply, injRight]
  by_cases hi : i.val < n
  · simp only [hi, ↓reduceDIte]
    have h1 : (⟨i.val, by omega⟩ : Fin (n + (m₁ + m₂))) =
        Fin.castAdd (m₁ + m₂) ⟨i.val, hi⟩ := rfl
    have h2 : i = Fin.castAdd m₂ ⟨i.val, hi⟩ := by ext; rfl
    rw [h1, Fin.append_left]
    conv_rhs => rw [h2]
    rw [Fin.append_left]
  · simp only [hi, ↓reduceDIte]
    have h1 : (⟨i.val + m₁, by omega⟩ : Fin (n + (m₁ + m₂))) =
        Fin.natAdd n (Fin.natAdd m₁ ⟨i.val - n, by omega⟩) := by
      ext; simp; omega
    have h2 : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := by
      ext; simp; omega
    rw [h1, Fin.append_right, Fin.append_right]
    conv_rhs => rw [h2]
    rw [Fin.append_right]

private theorem append_split_pair {M : Type*} {m₁ m₂ : ℕ} (ys : Fin (m₁ + m₂) → M) :
    Fin.append (fun i : Fin m₁ => ys (Fin.castAdd m₂ i))
      (fun j : Fin m₂ => ys (Fin.natAdd m₁ j)) = ys := by
  funext k
  refine Fin.addCases (fun a => ?_) (fun b => ?_) k
  · rw [Fin.append_left]
  · rw [Fin.append_right]

end RelabelFO

/-! ### Section 4.2: Prenex Extraction, Minimal Assignment, and Main Lemma (`main.tex:585–673`) -/

section MainLemma

variable {Atom : Type u} {State : Type v}

/-- Computable Boolean decision for `LTLPrime.IsBoxed` (needs no `DecidableEq Atom`). -/
def LTLPrime.isBoxedBool : {n : ℕ} → LTLPrime Atom n → Bool
  | _, .atom _ => true
  | _, .always φ => φ.isBoxedBool
  | _, .next φ => φ.isBoxedBool
  | _, .boundedAlways _ _ φ => φ.isBoxedBool
  | _, _ => false

/-- `LTLPrime.isBoxedBool` agrees with `LTLPrime.IsBoxed`. -/
theorem LTLPrime.isBoxedBool_eq_true_iff :
    {n : ℕ} → (φ : LTLPrime Atom n) → (φ.isBoxedBool = true ↔ φ.IsBoxed)
  | _, .atom q => by
      simp only [LTLPrime.isBoxedBool, true_iff]
      exact .atom q
  | _, .bot => by
      simp only [LTLPrime.isBoxedBool, Bool.false_eq_true, false_iff]
      rintro ⟨⟩
  | _, .top => by
      simp only [LTLPrime.isBoxedBool, Bool.false_eq_true, false_iff]
      rintro ⟨⟩
  | _, .neg _ => by
      simp only [LTLPrime.isBoxedBool, Bool.false_eq_true, false_iff]
      rintro ⟨⟩
  | _, .and _ _ => by
      simp only [LTLPrime.isBoxedBool, Bool.false_eq_true, false_iff]
      rintro ⟨⟩
  | _, .or _ _ => by
      simp only [LTLPrime.isBoxedBool, Bool.false_eq_true, false_iff]
      rintro ⟨⟩
  | _, .always φ => by
      simp only [LTLPrime.isBoxedBool]
      exact (isBoxedBool_eq_true_iff φ).trans ⟨.always, fun h => by cases h; assumption⟩
  | _, .eventually _ => by
      simp only [LTLPrime.isBoxedBool, Bool.false_eq_true, false_iff]
      rintro ⟨⟩
  | _, .boundedAlways s s' φ => by
      simp only [LTLPrime.isBoxedBool]
      exact (isBoxedBool_eq_true_iff φ).trans
        ⟨.boundedAlways s s', fun h => by cases h; assumption⟩
  | _, .next φ => by
      simp only [LTLPrime.isBoxedBool]
      exact (isBoxedBool_eq_true_iff φ).trans ⟨.next, fun h => by cases h; assumption⟩

private theorem isNegative_of_isUntied_not_isBoxed {n : ℕ}
    {s s' : pathLang.Term (Fin n)} {φ : LTLPrime Atom (n + 1)}
    (hu : (LTLPrime.boundedAlways s s' φ).IsUntied)
    (hnb : ¬ (LTLPrime.boundedAlways s s' φ).IsBoxed) :
    (LTLPrime.boundedAlways s s' φ).IsNegative := by
  cases hu with
  | ofBoxed hb => exact absurd hb hnb
  | ofNegative hn => exact hn

private theorem isUntied_and_left {n : ℕ} {E₁ E₂ : LTLPrime Atom n}
    (h : (LTLPrime.and E₁ E₂).IsUntied) : E₁.IsUntied := by
  cases h with
  | ofBoxed hb => cases hb
  | ofNegative hn => cases hn
  | and h₁ _ => exact h₁

private theorem isUntied_and_right {n : ℕ} {E₁ E₂ : LTLPrime Atom n}
    (h : (LTLPrime.and E₁ E₂).IsUntied) : E₂.IsUntied := by
  cases h with
  | ofBoxed hb => cases hb
  | ofNegative hn => cases hn
  | and _ h₂ => exact h₂

private theorem isUntied_eventually_body {n : ℕ} {E : LTLPrime Atom (n + 1)}
    (h : (LTLPrime.eventually E).IsUntied) : E.IsUntied := by
  cases h with
  | ofBoxed hb => cases hb
  | ofNegative hn => cases hn
  | eventually h' => exact h'

private theorem isBoxed_of_isUntied_always {n : ℕ} {φ : LTLPrime Atom (n + 1)}
    (h : (LTLPrime.always φ).IsUntied) : (LTLPrime.always φ).IsBoxed := by
  cases h with
  | ofBoxed hb => exact hb
  | ofNegative hn => cases hn

private theorem isBoxed_of_isUntied_next {n : ℕ} {φ : LTLPrime Atom n}
    (h : (LTLPrime.next φ).IsUntied) : (LTLPrime.next φ).IsBoxed := by
  cases h with
  | ofBoxed hb => exact hb
  | ofNegative hn => cases hn

private theorem isNegative_of_isUntied_neg {n : ℕ} {φ : LTLPrime Atom n}
    (h : (LTLPrime.neg φ).IsUntied) : (LTLPrime.neg φ).IsNegative := by
  cases h with
  | ofBoxed hb => cases hb
  | ofNegative hn => exact hn

/-- Replace every maximal negative subformula in an `LTL'` untied formula `E` by `⊤`, yielding
the formula `B` of the Main Lemma (`main.tex:648`). -/
def LTLPrime.replaceNegWithTop :
    {n : ℕ} → (E : LTLPrime Atom n) → E.IsUntied → LTLPrime Atom n
  | _, .atom q, _ => .atom q
  | _, .always φ, _ => .always φ
  | _, .next φ, _ => .next φ
  | _, .neg _, _ => .top
  | _, .boundedAlways s s' φ, _ =>
      if (LTLPrime.boundedAlways s s' φ).isBoxedBool then .boundedAlways s s' φ else .top
  | _, .and E₁ E₂, h =>
      .and (replaceNegWithTop E₁ (isUntied_and_left h))
        (replaceNegWithTop E₂ (isUntied_and_right h))
  | _, .eventually E, h =>
      .eventually (replaceNegWithTop E (isUntied_eventually_body h))
  | _, .bot, h => absurd h (by rintro (hb | hn) <;> cases ‹_›)
  | _, .top, h => absurd h (by rintro (hb | hn) <;> cases ‹_›)
  | _, .or _ _, h => absurd h (by rintro (hb | hn) <;> cases ‹_›)

/-- Internal record of a boxed obligation `(A, u)` extracted from a prenexed untied formula. -/
private structure BoxedOblig (Atom : Type u) (d : ℕ) where
  formula : LTLPrime Atom d
  isBoxed : formula.IsBoxed
  evalTerm : pathLang.Term (Fin d)

private def BoxedOblig.relabel {d d' : ℕ} (f : Fin d → Fin d') (b : BoxedOblig Atom d) :
    BoxedOblig Atom d' where
  formula := b.formula.relabel f
  isBoxed := b.isBoxed.relabel f
  evalTerm := b.evalTerm.relabel f

/-- Internal record of a negative obligation `(N, v)` extracted from a prenexed untied formula. -/
private structure NegOblig (Atom : Type u) (d : ℕ) where
  formula : LTLPrime Atom d
  isNegative : formula.IsNegative
  evalTerm : pathLang.Term (Fin d)

private def NegOblig.relabel {d d' : ℕ} (f : Fin d → Fin d') (N : NegOblig Atom d) :
    NegOblig Atom d' where
  formula := N.formula.relabel f
  isNegative := N.isNegative.relabel f
  evalTerm := N.evalTerm.relabel f

/-- Internal prenex decomposition of an `LTL'` untied formula: `exCount` existential path
variables, their `≤`-guards, and the resulting lists of boxed and negative obligations. -/
private structure UntiedPrenex (Atom : Type u) (n : ℕ) where
  exCount : ℕ
  guards : pathLang.BoundedFormula Empty (n + exCount)
  boxedObligs : List (BoxedOblig Atom (n + exCount))
  negObligs : List (NegOblig Atom (n + exCount))

private def prenexUntied :
    {n : ℕ} → (E : LTLPrime Atom n) → E.IsUntied → pathLang.Term (Fin n) → UntiedPrenex Atom n
  | _, .atom q, _, t =>
      { exCount := 0
        guards := ⊤
        boxedObligs := [⟨.atom q, .atom q, t⟩]
        negObligs := [] }
  | _, .always φ, h, t =>
      { exCount := 0
        guards := ⊤
        boxedObligs := [⟨.always φ, isBoxed_of_isUntied_always h, t⟩]
        negObligs := [] }
  | _, .next φ, h, t =>
      { exCount := 0
        guards := ⊤
        boxedObligs := [⟨.next φ, isBoxed_of_isUntied_next h, t⟩]
        negObligs := [] }
  | _, .neg φ, h, t =>
      { exCount := 0
        guards := ⊤
        boxedObligs := []
        negObligs := [⟨.neg φ, isNegative_of_isUntied_neg h, t⟩] }
  | _, .boundedAlways s s' φ, h, t =>
      { exCount := 0
        guards := ⊤
        boxedObligs :=
          if hb : (LTLPrime.boundedAlways s s' φ).isBoxedBool = true then
            [⟨.boundedAlways s s' φ, (LTLPrime.isBoxedBool_eq_true_iff _).1 hb, t⟩]
          else []
        negObligs :=
          if hb : (LTLPrime.boundedAlways s s' φ).isBoxedBool = true then []
          else
            [⟨.boundedAlways s s' φ,
              isNegative_of_isUntied_not_isBoxed h
                (fun hbox => hb ((LTLPrime.isBoxedBool_eq_true_iff _).2 hbox)), t⟩] }
  | n, .and E₁ E₂, h, t =>
      let p₁ := prenexUntied E₁ (isUntied_and_left h) t
      let p₂ := prenexUntied E₂ (isUntied_and_right h) t
      let f₁ := injLeft n p₁.exCount p₂.exCount
      let f₂ := injRight n p₁.exCount p₂.exCount
      { exCount := p₁.exCount + p₂.exCount
        guards := relabelFO f₁ p₁.guards ⊓ relabelFO f₂ p₂.guards
        boxedObligs := p₁.boxedObligs.map (BoxedOblig.relabel f₁) ++
          p₂.boxedObligs.map (BoxedOblig.relabel f₂)
        negObligs := p₁.negObligs.map (NegOblig.relabel f₁) ++
          p₂.negObligs.map (NegOblig.relabel f₂) }
  | n, .eventually E, h, t =>
      let p := prenexUntied E (isUntied_eventually_body h) (.var (Fin.last n))
      let f := castAssoc n p.exCount
      let tExt : pathLang.Term (Fin (n + (1 + p.exCount))) :=
        t.relabel (fun i => ⟨i.val, by omega⟩)
      let xVar : pathLang.Term (Fin (n + (1 + p.exCount))) :=
        .var ⟨n, by omega⟩
      { exCount := 1 + p.exCount
        guards := PathTerm.leFO (PathTerm.toFO tExt) (PathTerm.toFO xVar) ⊓ relabelFO f p.guards
        boxedObligs := p.boxedObligs.map (BoxedOblig.relabel f)
        negObligs := p.negObligs.map (NegOblig.relabel f) }
  | _, .bot, h, _ => absurd h (by rintro (hb | hn) <;> cases ‹_›)
  | _, .top, h, _ => absurd h (by rintro (hb | hn) <;> cases ‹_›)
  | _, .or _ _, h, _ => absurd h (by rintro (hb | hn) <;> cases ‹_›)

/-- The number of `F_x` existential path variables in an `LTL'` untied formula `E`. -/
def LTLPrime.prenexCount {n : ℕ} (E : LTLPrime Atom n) (hE : E.IsUntied)
    (t : pathLang.Term (Fin n)) : ℕ :=
  (prenexUntied E hE t).exCount

/-- First-order guard formula expressing that a tuple `ys` of `F_x` witness paths satisfies all
`t_r ≤ x_r` order constraints of `E` at `t`. -/
def LTLPrime.prenexGuards {n : ℕ} (E : LTLPrime Atom n) (hE : E.IsUntied)
    (t : pathLang.Term (Fin n)) : pathLang.BoundedFormula Empty (n + E.prenexCount hE t) :=
  (prenexUntied E hE t).guards

/-- **Definition (Minimal Assignment)** (`main.tex:605–629`): given an `LTL'` untied formula `E`
at term `t` and a combined valuation `env : Fin (n + m) → Path T` for the free and `F_x`-bound
path variables, `minAssign E hE t env q` is the union of `{v | R_A(u, v)}` over all boxed
subformulas `(A, u)` of `E` whose core atom is `q`. -/
def LTLPrime.minAssign (T : TransitionSystem State) {n : ℕ} (E : LTLPrime Atom n)
    (hE : E.IsUntied) (t : pathLang.Term (Fin n))
    (env : Fin (n + E.prenexCount hE t) → Path T) (q : Atom) : Set (Path T) :=
  { v : Path T | ∃ b ∈ (prenexUntied E hE t).boxedObligs,
      LTLPrime.boxedAtom b.formula b.isBoxed = q ∧
      LTLPrime.accessRel T b.formula b.isBoxed env (b.evalTerm.realize env) v }

private theorem realize_relabel_left_joinCons {State : Type v} {T : TransitionSystem State}
    {m k : ℕ} (t : pathLang.Term (Fin m)) (xs : Fin m → Path T) (x : Path T)
    (ys : Fin k → Path T) :
    (t.relabel (fun i : Fin m => (⟨i.val, by omega⟩ : Fin (m + (1 + k))))).realize
        (Fin.append xs (joinCons x ys)) = t.realize xs := by
  rw [Term.realize_relabel]
  congr 1
  funext i
  have hi : (⟨i.val, by omega⟩ : Fin (m + (1 + k))) = Fin.castAdd (1 + k) i := rfl
  simp [hi, Fin.append_left]

private theorem realize_var_head_joinCons {State : Type v} {T : TransitionSystem State}
    {m k : ℕ} (xs : Fin m → Path T) (x : Path T) (ys : Fin k → Path T) :
    (Term.var (L := pathLang) (⟨m, by omega⟩ : Fin (m + (1 + k)))).realize
        (Fin.append xs (joinCons x ys)) = x := by
  have hidx : (⟨m, by omega⟩ : Fin (m + (1 + k))) = Fin.natAdd m ⟨0, by omega⟩ := by
    ext
    simp
  rw [Term.realize_var, hidx, Fin.append_right]
  simp [joinCons]

private theorem append_elim0_eq {M : Type*} {n : ℕ} (xs : Fin n → M) (ys : Fin 0 → M) :
    Fin.append xs ys = xs := by
  funext i
  have hi : i = Fin.castAdd 0 i := by ext; simp
  conv_lhs => rw [hi]
  rw [Fin.append_left]

private theorem sat_untied_iff_prenex (T : TransitionSystem State) (h : Atom → Set (Path T))
    {n : ℕ} (E : LTLPrime Atom n) (hE : E.IsUntied)
    (t : pathLang.Term (Fin n)) (xs : Fin n → Path T) :
    LTLPrime.Sat T h xs (t.realize xs) E ↔
      ∃ ys : Fin (prenexUntied E hE t).exCount → Path T,
        (prenexUntied E hE t).guards.Realize Empty.elim (Fin.append xs ys) ∧
        (∀ b ∈ (prenexUntied E hE t).boxedObligs,
          LTLPrime.Sat T h (Fin.append xs ys)
            (b.evalTerm.realize (Fin.append xs ys)) b.formula) ∧
        (∀ N ∈ (prenexUntied E hE t).negObligs,
          LTLPrime.Sat T h (Fin.append xs ys)
            (N.evalTerm.realize (Fin.append xs ys)) N.formula) := by
  induction E with
  | atom q =>
      dsimp only [prenexUntied]
      constructor
      · intro hs
        refine ⟨Fin.elim0, BoundedFormula.realize_top.2 trivial, ?_, ?_⟩
        · intro b hb
          rcases List.mem_singleton.1 hb with rfl
          simpa [append_elim0_eq] using hs
        · intro N hN; cases hN
      · rintro ⟨ys, _, hb, _⟩
        have hs := hb _ List.mem_cons_self
        simpa [append_elim0_eq] using hs
  | always φ =>
      dsimp only [prenexUntied]
      constructor
      · intro hs
        refine ⟨Fin.elim0, BoundedFormula.realize_top.2 trivial, ?_, ?_⟩
        · intro b hb
          rcases List.mem_singleton.1 hb with rfl
          simpa [append_elim0_eq] using hs
        · intro N hN; cases hN
      · rintro ⟨ys, _, hb, _⟩
        have hs := hb _ List.mem_cons_self
        simpa [append_elim0_eq] using hs
  | next φ =>
      dsimp only [prenexUntied]
      constructor
      · intro hs
        refine ⟨Fin.elim0, BoundedFormula.realize_top.2 trivial, ?_, ?_⟩
        · intro b hb
          rcases List.mem_singleton.1 hb with rfl
          simpa [append_elim0_eq] using hs
        · intro N hN; cases hN
      · rintro ⟨ys, _, hb, _⟩
        have hs := hb _ List.mem_cons_self
        simpa [append_elim0_eq] using hs
  | neg φ =>
      dsimp only [prenexUntied]
      constructor
      · intro hs
        refine ⟨Fin.elim0, BoundedFormula.realize_top.2 trivial, ?_, ?_⟩
        · intro b hb; cases hb
        · intro N hN
          rcases List.mem_singleton.1 hN with rfl
          simpa [append_elim0_eq] using hs
      · rintro ⟨ys, _, _, hn⟩
        have hs := hn _ List.mem_cons_self
        simpa [append_elim0_eq] using hs
  | boundedAlways s s' φ =>
      dsimp only [prenexUntied]
      by_cases hb : (LTLPrime.boundedAlways s s' φ).isBoxedBool = true
      · simp only [hb, ↓reduceDIte]
        constructor
        · intro hs
          refine ⟨Fin.elim0, BoundedFormula.realize_top.2 trivial, ?_, ?_⟩
          · intro b hbm
            rcases List.mem_singleton.1 hbm with rfl
            simpa [append_elim0_eq] using hs
          · intro N hN; cases hN
        · rintro ⟨ys, _, hbm, _⟩
          have hs := hbm _ List.mem_cons_self
          simpa [append_elim0_eq] using hs
      · simp only [hb]
        constructor
        · intro hs
          refine ⟨Fin.elim0, BoundedFormula.realize_top.2 trivial, ?_, ?_⟩
          · intro b hbm; cases hbm
          · intro N hN
            rcases List.mem_singleton.1 hN with rfl
            simpa [append_elim0_eq] using hs
        · rintro ⟨ys, _, _, hnm⟩
          have hs := hnm _ List.mem_cons_self
          simpa [append_elim0_eq] using hs
  | bot => exact absurd hE (by rintro (hb | hn) <;> cases ‹_›)
  | top => exact absurd hE (by rintro (hb | hn) <;> cases ‹_›)
  | or _ _ => exact absurd hE (by rintro (hb | hn) <;> cases ‹_›)
  | and E₁ E₂ ih₁ ih₂ =>
      have h₁ := isUntied_and_left hE
      have h₂ := isUntied_and_right hE
      rw [LTLPrime.sat_and_iff, ih₁ h₁ t xs, ih₂ h₂ t xs]
      dsimp only [prenexUntied]
      simp only [BoundedFormula.realize_inf, realize_relabelFO]
      constructor
      · rintro ⟨⟨ys₁, hg₁, hb₁, hn₁⟩, ⟨ys₂, hg₂, hb₂, hn₂⟩⟩
        refine ⟨Fin.append ys₁ ys₂, ?_, ?_, ?_⟩
        · rw [append_append_comp_injLeft, append_append_comp_injRight]
          exact ⟨hg₁, hg₂⟩
        · intro b hbmem
          rcases List.mem_append.1 hbmem with hm₁ | hm₂
          · rcases List.mem_map.1 hm₁ with ⟨b₁, hb₁mem, rfl⟩
            simp only [BoxedOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
              append_append_comp_injLeft]
            exact hb₁ b₁ hb₁mem
          · rcases List.mem_map.1 hm₂ with ⟨b₂, hb₂mem, rfl⟩
            simp only [BoxedOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
              append_append_comp_injRight]
            exact hb₂ b₂ hb₂mem
        · intro N hNmem
          rcases List.mem_append.1 hNmem with hm₁ | hm₂
          · rcases List.mem_map.1 hm₁ with ⟨N₁, hN₁mem, rfl⟩
            simp only [NegOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
              append_append_comp_injLeft]
            exact hn₁ N₁ hN₁mem
          · rcases List.mem_map.1 hm₂ with ⟨N₂, hN₂mem, rfl⟩
            simp only [NegOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
              append_append_comp_injRight]
            exact hn₂ N₂ hN₂mem
      · rintro ⟨ys, ⟨hg₁, hg₂⟩, hb, hn⟩
        let ys₁ := fun i => ys (Fin.castAdd _ i)
        let ys₂ := fun j => ys (Fin.natAdd _ j)
        have hys : Fin.append ys₁ ys₂ = ys := append_split_pair ys
        rw [← hys, append_append_comp_injLeft] at hg₁
        rw [← hys, append_append_comp_injRight] at hg₂
        refine ⟨⟨ys₁, hg₁, ?_, ?_⟩, ⟨ys₂, hg₂, ?_, ?_⟩⟩
        · intro b₁ hb₁mem
          have hstep := hb (b₁.relabel _) (List.mem_append_left _ (List.mem_map_of_mem hb₁mem))
          simpa only [BoxedOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
            ← hys, append_append_comp_injLeft] using hstep
        · intro N₁ hN₁mem
          have hstep := hn (N₁.relabel _) (List.mem_append_left _ (List.mem_map_of_mem hN₁mem))
          simpa only [NegOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
            ← hys, append_append_comp_injLeft] using hstep
        · intro b₂ hb₂mem
          have hstep := hb (b₂.relabel _) (List.mem_append_right _ (List.mem_map_of_mem hb₂mem))
          simpa only [BoxedOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
            ← hys, append_append_comp_injRight] using hstep
        · intro N₂ hN₂mem
          have hstep := hn (N₂.relabel _) (List.mem_append_right _ (List.mem_map_of_mem hN₂mem))
          simpa only [NegOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
            ← hys, append_append_comp_injRight] using hstep
  | eventually E ih =>
      rename_i m
      have h' := isUntied_eventually_body hE
      rw [LTLPrime.sat_eventually_iff]
      dsimp only [prenexUntied]
      simp only [BoundedFormula.realize_inf, PathTerm.realize_leFO,
        PathTerm.realize_toFO, realize_relabelFO]
      constructor
      · rintro ⟨x, hle, hsat⟩
        have hsat' : LTLPrime.Sat T h (Fin.snoc xs x)
            ((Term.var (L := pathLang) (Fin.last m)).realize (Fin.snoc xs x)) E := by
          simpa using hsat
        rcases (ih h' (.var (Fin.last m)) (Fin.snoc xs x)).1 hsat' with ⟨ys, hg, hb, hn⟩
        refine ⟨joinCons x ys, ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [realize_relabel_left_joinCons, realize_var_head_joinCons]
          exact hle
        · rwa [append_joinCons_comp_castAssoc]
        · intro b hbmem
          rcases List.mem_map.1 hbmem with ⟨b₀, hb₀mem, rfl⟩
          simp only [BoxedOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
            append_joinCons_comp_castAssoc]
          exact hb b₀ hb₀mem
        · intro N hNmem
          rcases List.mem_map.1 hNmem with ⟨N₀, hN₀mem, rfl⟩
          simp only [NegOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
            append_joinCons_comp_castAssoc]
          exact hn N₀ hN₀mem
      · rintro ⟨zs, ⟨hle, hg⟩, hb, hn⟩
        let x := zs ⟨0, by omega⟩
        let ys := fun j : Fin (prenexUntied E h' (.var (Fin.last m))).exCount =>
          zs ⟨j.val + 1, by omega⟩
        have hzs : joinCons x ys = zs := joinCons_split zs
        rw [← hzs] at hle hg hb hn
        rw [realize_relabel_left_joinCons, realize_var_head_joinCons] at hle
        rw [append_joinCons_comp_castAssoc] at hg
        refine ⟨x, hle, ?_⟩
        have hsat' := (ih h' (.var (Fin.last m)) (Fin.snoc xs x)).2 ⟨ys, hg, ?_, ?_⟩
        · simpa using hsat'
        · intro b hbmem
          have hstep := hb (b.relabel _) (List.mem_map_of_mem hbmem)
          simpa only [BoxedOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
            append_joinCons_comp_castAssoc] using hstep
        · intro N hNmem
          have hstep := hn (N.relabel _) (List.mem_map_of_mem hNmem)
          simpa only [NegOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
            append_joinCons_comp_castAssoc] using hstep

private theorem sat_replaceNegWithTop_iff_prenex (T : TransitionSystem State)
    (h : Atom → Set (Path T)) {n : ℕ} (E : LTLPrime Atom n) (hE : E.IsUntied)
    (t : pathLang.Term (Fin n)) (xs : Fin n → Path T) :
    LTLPrime.Sat T h xs (t.realize xs) (LTLPrime.replaceNegWithTop E hE) ↔
      ∃ ys : Fin (prenexUntied E hE t).exCount → Path T,
        (prenexUntied E hE t).guards.Realize Empty.elim (Fin.append xs ys) ∧
        (∀ b ∈ (prenexUntied E hE t).boxedObligs,
          LTLPrime.Sat T h (Fin.append xs ys)
            (b.evalTerm.realize (Fin.append xs ys)) b.formula) := by
  induction E with
  | atom q =>
      dsimp only [LTLPrime.replaceNegWithTop, prenexUntied]
      constructor
      · intro hs
        refine ⟨Fin.elim0, BoundedFormula.realize_top.2 trivial, ?_⟩
        intro b hb
        rcases List.mem_singleton.1 hb with rfl
        simpa [append_elim0_eq] using hs
      · rintro ⟨ys, _, hb⟩
        have hs := hb _ List.mem_cons_self
        simpa [append_elim0_eq] using hs
  | always φ =>
      dsimp only [LTLPrime.replaceNegWithTop, prenexUntied]
      constructor
      · intro hs
        refine ⟨Fin.elim0, BoundedFormula.realize_top.2 trivial, ?_⟩
        intro b hb
        rcases List.mem_singleton.1 hb with rfl
        simpa [append_elim0_eq] using hs
      · rintro ⟨ys, _, hb⟩
        have hs := hb _ List.mem_cons_self
        simpa [append_elim0_eq] using hs
  | next φ =>
      dsimp only [LTLPrime.replaceNegWithTop, prenexUntied]
      constructor
      · intro hs
        refine ⟨Fin.elim0, BoundedFormula.realize_top.2 trivial, ?_⟩
        intro b hb
        rcases List.mem_singleton.1 hb with rfl
        simpa [append_elim0_eq] using hs
      · rintro ⟨ys, _, hb⟩
        have hs := hb _ List.mem_cons_self
        simpa [append_elim0_eq] using hs
  | neg φ =>
      dsimp only [LTLPrime.replaceNegWithTop, prenexUntied]
      simp only [LTLPrime.sat_top]
      exact ⟨fun _ => ⟨Fin.elim0, BoundedFormula.realize_top.2 trivial, fun _ hb => nomatch hb⟩,
        fun _ => trivial⟩
  | boundedAlways s s' φ =>
      dsimp only [LTLPrime.replaceNegWithTop, prenexUntied]
      by_cases hb : (LTLPrime.boundedAlways s s' φ).isBoxedBool = true
      · simp only [hb, ↓reduceIte, ↓reduceDIte]
        constructor
        · intro hs
          refine ⟨Fin.elim0, BoundedFormula.realize_top.2 trivial, ?_⟩
          intro b hbm
          rcases List.mem_singleton.1 hbm with rfl
          simpa [append_elim0_eq] using hs
        · rintro ⟨ys, _, hbm⟩
          have hs := hbm _ List.mem_cons_self
          simpa [append_elim0_eq] using hs
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, LTLPrime.sat_top]
        exact ⟨fun _ => ⟨Fin.elim0, BoundedFormula.realize_top.2 trivial, fun _ hm => nomatch hm⟩,
          fun _ => trivial⟩
  | bot => exact absurd hE (by rintro (hb | hn) <;> cases ‹_›)
  | top => exact absurd hE (by rintro (hb | hn) <;> cases ‹_›)
  | or _ _ => exact absurd hE (by rintro (hb | hn) <;> cases ‹_›)
  | and E₁ E₂ ih₁ ih₂ =>
      have h₁ := isUntied_and_left hE
      have h₂ := isUntied_and_right hE
      dsimp only [LTLPrime.replaceNegWithTop, prenexUntied]
      rw [LTLPrime.sat_and_iff, ih₁ h₁ t xs, ih₂ h₂ t xs]
      simp only [BoundedFormula.realize_inf, realize_relabelFO]
      constructor
      · rintro ⟨⟨ys₁, hg₁, hb₁⟩, ⟨ys₂, hg₂, hb₂⟩⟩
        refine ⟨Fin.append ys₁ ys₂, ?_, ?_⟩
        · rw [append_append_comp_injLeft, append_append_comp_injRight]
          exact ⟨hg₁, hg₂⟩
        · intro b hbmem
          rcases List.mem_append.1 hbmem with hm₁ | hm₂
          · rcases List.mem_map.1 hm₁ with ⟨b₁, hb₁mem, rfl⟩
            simp only [BoxedOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
              append_append_comp_injLeft]
            exact hb₁ b₁ hb₁mem
          · rcases List.mem_map.1 hm₂ with ⟨b₂, hb₂mem, rfl⟩
            simp only [BoxedOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
              append_append_comp_injRight]
            exact hb₂ b₂ hb₂mem
      · rintro ⟨ys, ⟨hg₁, hg₂⟩, hb⟩
        let ys₁ := fun i => ys (Fin.castAdd _ i)
        let ys₂ := fun j => ys (Fin.natAdd _ j)
        have hys : Fin.append ys₁ ys₂ = ys := append_split_pair ys
        rw [← hys, append_append_comp_injLeft] at hg₁
        rw [← hys, append_append_comp_injRight] at hg₂
        refine ⟨⟨ys₁, hg₁, ?_⟩, ⟨ys₂, hg₂, ?_⟩⟩
        · intro b₁ hb₁mem
          have hstep := hb (b₁.relabel _) (List.mem_append_left _ (List.mem_map_of_mem hb₁mem))
          simpa only [BoxedOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
            ← hys, append_append_comp_injLeft] using hstep
        · intro b₂ hb₂mem
          have hstep := hb (b₂.relabel _) (List.mem_append_right _ (List.mem_map_of_mem hb₂mem))
          simpa only [BoxedOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
            ← hys, append_append_comp_injRight] using hstep
  | eventually E ih =>
      rename_i m
      have h' := isUntied_eventually_body hE
      dsimp only [LTLPrime.replaceNegWithTop, prenexUntied]
      rw [LTLPrime.sat_eventually_iff]
      simp only [BoundedFormula.realize_inf, PathTerm.realize_leFO,
        PathTerm.realize_toFO, realize_relabelFO]
      constructor
      · rintro ⟨x, hle, hsat⟩
        have hsat' : LTLPrime.Sat T h (Fin.snoc xs x)
            ((Term.var (L := pathLang) (Fin.last m)).realize (Fin.snoc xs x))
            (LTLPrime.replaceNegWithTop E h') := by
          simpa using hsat
        rcases (ih h' (.var (Fin.last m)) (Fin.snoc xs x)).1 hsat' with ⟨ys, hg, hb⟩
        refine ⟨joinCons x ys, ⟨?_, ?_⟩, ?_⟩
        · rw [realize_relabel_left_joinCons, realize_var_head_joinCons]
          exact hle
        · rwa [append_joinCons_comp_castAssoc]
        · intro b hbmem
          rcases List.mem_map.1 hbmem with ⟨b₀, hb₀mem, rfl⟩
          simp only [BoxedOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
            append_joinCons_comp_castAssoc]
          exact hb b₀ hb₀mem
      · rintro ⟨zs, ⟨hle, hg⟩, hb⟩
        let x := zs ⟨0, by omega⟩
        let ys := fun j : Fin (prenexUntied E h' (.var (Fin.last m))).exCount =>
          zs ⟨j.val + 1, by omega⟩
        have hzs : joinCons x ys = zs := joinCons_split zs
        rw [← hzs] at hle hg hb
        rw [realize_relabel_left_joinCons, realize_var_head_joinCons] at hle
        rw [append_joinCons_comp_castAssoc] at hg
        refine ⟨x, hle, ?_⟩
        have hsat' := (ih h' (.var (Fin.last m)) (Fin.snoc xs x)).2 ⟨ys, hg, ?_⟩
        · simpa using hsat'
        · intro b hbmem
          have hstep := hb (b.relabel _) (List.mem_map_of_mem hbmem)
          simpa only [BoxedOblig.relabel, Term.realize_relabel, LTLPrime.sat_relabel_iff,
            append_joinCons_comp_castAssoc] using hstep

private theorem main_lemma_matrix (T : TransitionSystem State) (h : Atom → Set (Path T))
    {n : ℕ} (E : LTLPrime Atom n) (hE : E.IsUntied) (t : pathLang.Term (Fin n))
    (env : Fin (n + E.prenexCount hE t) → Path T) :
    (∀ q : Atom, LTLPrime.minAssign T E hE t env q ⊆ h q) ↔
      (∀ b ∈ (prenexUntied E hE t).boxedObligs,
        LTLPrime.Sat T h env (b.evalTerm.realize env) b.formula) := by
  constructor
  · intro hsub b hbmem
    rw [LTLPrime.sat_boxed_iff T h env (b.evalTerm.realize env) b.formula b.isBoxed]
    intro v hacc
    exact hsub (LTLPrime.boxedAtom b.formula b.isBoxed) ⟨b, hbmem, rfl, hacc⟩
  · intro hall q v ⟨b, hbmem, hq, hacc⟩
    have hsat := hall b hbmem
    rw [LTLPrime.sat_boxed_iff T h env (b.evalTerm.realize env) b.formula b.isBoxed] at hsat
    rw [← hq]
    exact hsat v hacc

/-- **Repaired Main Lemma (, `main.tex:641–650`)**:
for every `LTL'` untied formula `E`, evaluation term `t`, path context `xs`, and assignment `h`,
`[B]^h_t = 1` (where `B = replaceNegWithTop E hE`) holds iff there exists a tuple `ys` of valid
`F_x` witness paths satisfying all `≤`-guards of `E` such that `h₀(E, t, xs ++ ys) ⊆ h`. -/
theorem main_lemma_repaired (T : TransitionSystem State) (h : Atom → Set (Path T))
    {n : ℕ} (E : LTLPrime Atom n) (hE : E.IsUntied)
    (t : pathLang.Term (Fin n)) (xs : Fin n → Path T) :
    LTLPrime.Sat T h xs (t.realize xs) (LTLPrime.replaceNegWithTop E hE) ↔
      ∃ ys : Fin (E.prenexCount hE t) → Path T,
        (E.prenexGuards hE t).Realize Empty.elim (Fin.append xs ys) ∧
        ∀ q : Atom, LTLPrime.minAssign T E hE t (Fin.append xs ys) q ⊆ h q := by
  rw [sat_replaceNegWithTop_iff_prenex T h E hE t xs]
  refine exists_congr fun ys => and_congr_right fun _ => ?_
  exact (main_lemma_matrix T h E hE t (Fin.append xs ys)).symm

/-- Predicate asserting that an `LTL'` untied formula contains no top-level `F_x` operators. -/
inductive LTLPrime.IsEventuallyFree : {n : ℕ} → LTLPrime Atom n → Prop
  | ofBoxed {n : ℕ} {φ : LTLPrime Atom n} : φ.IsBoxed → IsEventuallyFree φ
  | ofNegative {n : ℕ} {φ : LTLPrime Atom n} : φ.IsNegative → IsEventuallyFree φ
  | and {n : ℕ} {φ ψ : LTLPrime Atom n} :
      IsEventuallyFree φ → IsEventuallyFree ψ → IsEventuallyFree (.and φ ψ)

private theorem isEventuallyFree_and_left {n : ℕ} {E₁ E₂ : LTLPrime Atom n}
    (h : (LTLPrime.and E₁ E₂).IsEventuallyFree) : E₁.IsEventuallyFree := by
  cases h with
  | ofBoxed hb => cases hb
  | ofNegative hn => cases hn
  | and h₁ _ => exact h₁

private theorem isEventuallyFree_and_right {n : ℕ} {E₁ E₂ : LTLPrime Atom n}
    (h : (LTLPrime.and E₁ E₂).IsEventuallyFree) : E₂.IsEventuallyFree := by
  cases h with
  | ofBoxed hb => cases hb
  | ofNegative hn => cases hn
  | and _ h₂ => exact h₂

/-- An `F_x`-free `LTL'` untied formula has zero prenex existential path variables. -/
theorem prenexCount_eq_zero_of_isEventuallyFree {n : ℕ} (E : LTLPrime Atom n)
    (hE : E.IsUntied) (hF : E.IsEventuallyFree) (t : pathLang.Term (Fin n)) :
    E.prenexCount hE t = 0 := by
  induction E with
  | atom _ => rfl
  | always _ => rfl
  | next _ => rfl
  | neg _ => rfl
  | boundedAlways _ _ _ => rfl
  | bot => exact absurd hE (by rintro (hb | hn) <;> cases ‹_›)
  | top => exact absurd hE (by rintro (hb | hn) <;> cases ‹_›)
  | or _ _ => exact absurd hE (by rintro (hb | hn) <;> cases ‹_›)
  | eventually _ =>
      cases hF with
      | ofBoxed hb => cases hb
      | ofNegative hn => cases hn
  | and E₁ E₂ ih₁ ih₂ =>
      have h₁ := isUntied_and_left hE
      have h₂ := isUntied_and_right hE
      have hf₁ := isEventuallyFree_and_left hF
      have hf₂ := isEventuallyFree_and_right hF
      change E₁.prenexCount h₁ t + E₂.prenexCount h₂ t = 0
      rw [ih₁ h₁ hf₁ t, ih₂ h₂ hf₂ t]

private theorem prenexGuards_realize_of_isEventuallyFree (T : TransitionSystem State)
    {n : ℕ} (E : LTLPrime Atom n) (hE : E.IsUntied) (hF : E.IsEventuallyFree)
    (t : pathLang.Term (Fin n)) (env : Fin (n + (prenexUntied E hE t).exCount) → Path T) :
    (prenexUntied E hE t).guards.Realize Empty.elim env := by
  induction E with
  | atom _ =>
      dsimp only [prenexUntied]
      exact BoundedFormula.realize_top.2 trivial
  | always _ =>
      dsimp only [prenexUntied]
      exact BoundedFormula.realize_top.2 trivial
  | next _ =>
      dsimp only [prenexUntied]
      exact BoundedFormula.realize_top.2 trivial
  | neg _ =>
      dsimp only [prenexUntied]
      exact BoundedFormula.realize_top.2 trivial
  | boundedAlways _ _ _ =>
      dsimp only [prenexUntied]
      exact BoundedFormula.realize_top.2 trivial
  | bot => exact absurd hE (by rintro (hb | hn) <;> cases ‹_›)
  | top => exact absurd hE (by rintro (hb | hn) <;> cases ‹_›)
  | or _ _ => exact absurd hE (by rintro (hb | hn) <;> cases ‹_›)
  | eventually _ =>
      cases hF with
      | ofBoxed hb => cases hb
      | ofNegative hn => cases hn
  | and E₁ E₂ ih₁ ih₂ =>
      have h₁ := isUntied_and_left hE
      have h₂ := isUntied_and_right hE
      have hf₁ := isEventuallyFree_and_left hF
      have hf₂ := isEventuallyFree_and_right hF
      dsimp only [prenexUntied] at env ⊢
      rw [BoundedFormula.realize_inf, realize_relabelFO, realize_relabelFO]
      exact ⟨ih₁ h₁ hf₁ t (env ∘ injLeft _ _ _), ih₂ h₂ hf₂ t (env ∘ injRight _ _ _)⟩

/-- **Main Lemma for `F_x`-free untied formulas** (, `main.tex:641–650`):
when `E` contains no `F_x` operators, the literal biconditional `(∀ q, h₀(q) ⊆ h(q)) ↔ [B]^h_t = 1`
holds unconditionally for every assignment `h`. -/
theorem main_lemma_eventuallyFree (T : TransitionSystem State) (h : Atom → Set (Path T))
    {n : ℕ} (E : LTLPrime Atom n) (hE : E.IsUntied) (hF : E.IsEventuallyFree)
    (t : pathLang.Term (Fin n)) (xs : Fin n → Path T) :
    (∀ q : Atom,
        LTLPrime.minAssign T E hE t
          (Fin.append xs
            (fun i => Fin.elim0 (i.cast (prenexCount_eq_zero_of_isEventuallyFree E hE hF t))))
          q ⊆ h q) ↔
      LTLPrime.Sat T h xs (t.realize xs) (LTLPrime.replaceNegWithTop E hE) := by
  have hz : E.prenexCount hE t = 0 := prenexCount_eq_zero_of_isEventuallyFree E hE hF t
  rw [main_lemma_repaired T h E hE t xs]
  constructor
  · intro hsub
    refine ⟨fun i => Fin.elim0 (i.cast hz),
      prenexGuards_realize_of_isEventuallyFree T E hE hF t _, hsub⟩
  · rintro ⟨ys, _, hsub⟩
    have hys : ys = fun i => Fin.elim0 (i.cast hz) := by
      funext i
      exact Fin.elim0 (i.cast hz)
    rwa [← hys]

/-- A serial two-state transition system (`0 → 1`, `1 → 1`) with two distinct comparable paths. -/
def twoStateStepTS : TransitionSystem (Fin 2) where
  step _ b := b = 1

/-- `twoStateStepTS` is serial. -/
theorem twoStateStepTS_isSerial : twoStateStepTS.IsSerial := by
  rw [TransitionSystem.isSerial_iff]
  intro _
  exact ⟨1, rfl⟩

/-- The path `(0, 1, 1, 1, …)` in `twoStateStepTS`. -/
def zeroThenOnesPath : Path twoStateStepTS where
  toSeq := ⟨fun i => if i = 0 then 0 else 1⟩
  step_mem i := by
    change (if i + 1 = 0 then (0 : Fin 2) else 1) = 1
    simp

/-- Evaluation of `zeroThenOnesPath` at index `i`. -/
theorem zeroThenOnesPath_apply (i : ℕ) :
    zeroThenOnesPath i = if i = 0 then 0 else 1 := by
  rfl

/-- The constant path `(1, 1, 1, …)` in `twoStateStepTS`, which is `zeroThenOnesPath.tail`. -/
def allOnesPath : Path twoStateStepTS where
  toSeq := ⟨fun _ => 1⟩
  step_mem _ := rfl

/-- Evaluation of `allOnesPath` at index `i`. -/
theorem allOnesPath_apply (i : ℕ) : allOnesPath i = 1 := by
  rfl

/-- **Counterexample to the literal `F_x`-independent Main Lemma (`main.tex:641–650`)**:
For the serial transition system `twoStateStepTS`, the path `w₀ = (0, 1, 1, …)`, and the `LTL'`
untied formula `E = F_x q`, there exists an assignment `g` satisfying `E` at `w₀` (so all standing
and local hypotheses of Lemma `\ref{main}` hold), yet there is **no** single assignment
`h₀ : Unit → Set (Path twoStateStepTS)` such that `(∀ q, h₀ q ⊆ h q) ↔ [B]^h_{w₀} = 1`
for all `h`. -/
theorem main_lemma_literal_counterexample :
    let E : LTLPrime Unit 1 := .eventually (.atom ())
    have hE : E.IsUntied := .eventually (.ofBoxed (.atom ()))
    twoStateStepTS.IsSerial ∧
    (∃ g : Unit → Set (Path twoStateStepTS),
      LTLPrime.Sat twoStateStepTS g ![zeroThenOnesPath] zeroThenOnesPath E) ∧
    ¬ ∃ h₀ : Unit → Set (Path twoStateStepTS),
      ∀ h : Unit → Set (Path twoStateStepTS),
        (∀ q : Unit, h₀ q ⊆ h q) ↔
          LTLPrime.Sat twoStateStepTS h ![zeroThenOnesPath] zeroThenOnesPath
            (LTLPrime.replaceNegWithTop E hE) := by
  intro E hE
  refine ⟨twoStateStepTS_isSerial, ?_, ?_⟩
  · refine ⟨fun _ => Set.univ, ?_⟩
    rw [LTLPrime.sat_eventually_iff]
    refine ⟨zeroThenOnesPath, Path.le_refl _, ?_⟩
    rw [LTLPrime.sat_atom]
    trivial
  · rintro ⟨h₀, hh₀⟩
    have hle1 : zeroThenOnesPath.Le allOnesPath := by
      rw [Path.le_iff]
      refine ⟨1, ?_⟩
      apply DFunLike.ext
      intro i
      rw [Path.drop_apply]
      change (1 : Fin 2) = if i + 1 = 0 then 0 else 1
      simp
    have hne : zeroThenOnesPath ≠ allOnesPath := by
      intro heq
      have h0 := congrArg (fun p : Path twoStateStepTS => p 0) heq
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      exact hne01 h0
    have hsat0 : LTLPrime.Sat twoStateStepTS (fun _ => {zeroThenOnesPath})
        ![zeroThenOnesPath] zeroThenOnesPath (LTLPrime.replaceNegWithTop E hE) := by
      change LTLPrime.Sat twoStateStepTS (fun _ => {zeroThenOnesPath})
        ![zeroThenOnesPath] zeroThenOnesPath (.eventually (.atom ()))
      rw [LTLPrime.sat_eventually_iff]
      exact ⟨zeroThenOnesPath, Path.le_refl _, (LTLPrime.sat_atom ..).2 rfl⟩
    have hsat1 : LTLPrime.Sat twoStateStepTS (fun _ => {allOnesPath})
        ![zeroThenOnesPath] zeroThenOnesPath (LTLPrime.replaceNegWithTop E hE) := by
      change LTLPrime.Sat twoStateStepTS (fun _ => {allOnesPath})
        ![zeroThenOnesPath] zeroThenOnesPath (.eventually (.atom ()))
      rw [LTLPrime.sat_eventually_iff]
      exact ⟨allOnesPath, hle1, (LTLPrime.sat_atom ..).2 rfl⟩
    have hsub0 : h₀ () ⊆ {zeroThenOnesPath} := ((hh₀ _).2 hsat0) ()
    have hsub1 : h₀ () ⊆ {allOnesPath} := ((hh₀ _).2 hsat1) ()
    have hempty : ∀ q : Unit, h₀ q ⊆ (∅ : Set (Path twoStateStepTS)) := by
      intro q w hw
      have h0 : w = zeroThenOnesPath := hsub0 hw
      have h1 : w = allOnesPath := hsub1 hw
      exact hne (h0.symm.trans h1)
    have hsatEmpty := (hh₀ (fun _ => ∅)).1 hempty
    change LTLPrime.Sat twoStateStepTS (fun _ => ∅) ![zeroThenOnesPath] zeroThenOnesPath
      (.eventually (.atom ())) at hsatEmpty
    rw [LTLPrime.sat_eventually_iff] at hsatEmpty
    rcases hsatEmpty with ⟨_, _, hx⟩
    rw [LTLPrime.sat_atom] at hx
    exact hx

/-! ### Section 4.3: Minimal Predicates, Substitution, and Correspondence Theorem -/

/-- First-order formula `Q_{q,0}(y)` defining the minimal predicate for atom `q` at term `y`
under an ambient variable embedding `emb : Fin d → Fin k` (`main.tex:605–629`). -/
private def minPredFormula [DecidableEq Atom] {d k : ℕ}
    (boxedList : List (BoxedOblig Atom d)) (q : Atom) (emb : Fin d → Fin k)
    (y : pathLang.Term (Fin k)) : pathLang.BoundedFormula Empty k :=
  (boxedList.filter (fun b => decide (LTLPrime.boxedAtom b.formula b.isBoxed = q))).foldr
    (fun b acc =>
      LTLPrime.accessFormula (b.formula.relabel emb) (b.isBoxed.relabel emb)
        (b.evalTerm.relabel emb) y ⊔ acc)
    ⊥

private theorem realize_minPredFormula [DecidableEq Atom] (T : TransitionSystem State)
    {d k : ℕ} (boxedList : List (BoxedOblig Atom d)) (q : Atom) (emb : Fin d → Fin k)
    (y : pathLang.Term (Fin k)) (env' : Fin k → Path T) :
    (minPredFormula boxedList q emb y).Realize Empty.elim env' ↔
      ∃ b ∈ boxedList,
        LTLPrime.boxedAtom b.formula b.isBoxed = q ∧
        LTLPrime.accessRel T b.formula b.isBoxed (env' ∘ emb)
          (b.evalTerm.realize (env' ∘ emb)) (y.realize env') := by
  induction boxedList with
  | nil =>
      simp [minPredFormula]
  | cons b bs ih =>
      by_cases hq : LTLPrime.boxedAtom b.formula b.isBoxed = q
      · have heq : minPredFormula (b :: bs) q emb y =
            LTLPrime.accessFormula (b.formula.relabel emb) (b.isBoxed.relabel emb)
              (b.evalTerm.relabel emb) y ⊔ minPredFormula bs q emb y := by
          simp [minPredFormula, hq]
        rw [heq, BoundedFormula.realize_sup, LTLPrime.realize_accessFormula, Term.realize_relabel,
          LTLPrime.accessRel_relabel T b.formula b.isBoxed emb, ih]
        constructor
        · rintro (hhead | ⟨b', hb', hq', hacc'⟩)
          · exact ⟨b, List.mem_cons_self, hq, hhead⟩
          · exact ⟨b', List.mem_cons_of_mem _ hb', hq', hacc'⟩
        · rintro ⟨b', hb', hq', hacc'⟩
          rcases List.mem_cons.1 hb' with rfl | hb'tail
          · exact Or.inl hacc'
          · exact Or.inr ⟨b', hb'tail, hq', hacc'⟩
      · have heq : minPredFormula (b :: bs) q emb y = minPredFormula bs q emb y := by
          simp [minPredFormula, hq]
        rw [heq, ih]
        constructor
        · rintro ⟨b', hb', hq', hacc'⟩
          exact ⟨b', List.mem_cons_of_mem _ hb', hq', hacc'⟩
        · rintro ⟨b', hb', hq', hacc'⟩
          rcases List.mem_cons.1 hb' with rfl | hb'tail
          · exact absurd hq' hq
          · exact ⟨b', hb'tail, hq', hacc'⟩

/-- **Definition (Substitution of Minimal Predicates)** (`main.tex:599–601`):
translates an `LTL'` formula `φ` directly into a `pathLang` first-order formula by substituting
the first-order minimal predicate `minPredFormula` for every atomic proposition. -/
private def substMinPred [DecidableEq Atom] {d : ℕ} (boxedList : List (BoxedOblig Atom d)) :
    {k : ℕ} → (Fin d → Fin k) → pathLang.Term (Fin k) → LTLPrime Atom k →
    pathLang.BoundedFormula Empty k
  | _, emb, cur, .atom q => minPredFormula boxedList q emb cur
  | _, _, _, .bot => ⊥
  | _, _, _, .top => ⊤
  | _, emb, cur, .neg φ => (substMinPred boxedList emb cur φ).not
  | _, emb, cur, .and φ ψ =>
      substMinPred boxedList emb cur φ ⊓ substMinPred boxedList emb cur ψ
  | _, emb, cur, .or φ ψ =>
      substMinPred boxedList emb cur φ ⊔ substMinPred boxedList emb cur ψ
  | k, emb, cur, .always φ =>
      ((PathTerm.leFO (PathTerm.toFO (PathTerm.weaken cur)) (.var (.inr (Fin.last k)))).imp
        (substMinPred boxedList (Fin.castSucc ∘ emb) (.var (Fin.last k)) φ)).all
  | k, emb, cur, .eventually φ =>
      (PathTerm.leFO (PathTerm.toFO (PathTerm.weaken cur)) (.var (.inr (Fin.last k))) ⊓
        substMinPred boxedList (Fin.castSucc ∘ emb) (.var (Fin.last k)) φ).ex
  | k, emb, _, .boundedAlways s s' φ =>
      (((PathTerm.leFO (PathTerm.toFO (PathTerm.weaken s)) (.var (.inr (Fin.last k))) ⊓
          PathTerm.ltFO (.var (.inr (Fin.last k))) (PathTerm.toFO (PathTerm.weaken s'))).imp
        (substMinPred boxedList (Fin.castSucc ∘ emb) (.var (Fin.last k)) φ))).all
  | _, emb, cur, .next φ => substMinPred boxedList emb (PathTerm.succ cur) φ

private theorem snoc_comp_castSucc_comp {M : Type*} {d k : ℕ}
    (env' : Fin k → M) (a : M) (emb : Fin d → Fin k) :
    Fin.snoc env' a ∘ (Fin.castSucc ∘ emb) = env' ∘ emb := by
  funext i
  simp [Function.comp_apply]

private theorem realize_substMinPred [DecidableEq Atom] (T : TransitionSystem State)
    {d : ℕ} (boxedList : List (BoxedOblig Atom d))
    {k : ℕ} (emb : Fin d → Fin k) (cur : pathLang.Term (Fin k))
    (env' : Fin k → Path T) (φ : LTLPrime Atom k) :
    (substMinPred boxedList emb cur φ).Realize Empty.elim env' ↔
      LTLPrime.Sat T
        (fun q => { v | ∃ b ∈ boxedList,
          LTLPrime.boxedAtom b.formula b.isBoxed = q ∧
          LTLPrime.accessRel T b.formula b.isBoxed (env' ∘ emb)
            (b.evalTerm.realize (env' ∘ emb)) v })
        env' (cur.realize env') φ := by
  induction φ with
  | atom q =>
      simp only [substMinPred, LTLPrime.sat_atom, Set.mem_ofPred_eq]
      exact realize_minPredFormula T boxedList q emb cur env'
  | bot => simp [substMinPred]
  | top => simp [substMinPred]
  | neg φ ih =>
      simp only [substMinPred, BoundedFormula.realize_not, LTLPrime.sat_neg]
      exact not_congr (ih emb cur env')
  | and φ ψ ihφ ihψ =>
      simp only [substMinPred, BoundedFormula.realize_inf, LTLPrime.sat_and_iff]
      exact and_congr (ihφ emb cur env') (ihψ emb cur env')
  | or φ ψ ihφ ihψ =>
      simp only [substMinPred, BoundedFormula.realize_sup, LTLPrime.sat_or_iff]
      exact or_congr (ihφ emb cur env') (ihψ emb cur env')
  | always φ ih =>
      simp only [substMinPred, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        PathTerm.realize_leFO, PathTerm.realize_toFO, PathTerm.realize_weaken, Term.realize_var,
        Sum.elim_inr, Fin.snoc_last, LTLPrime.sat_always_iff]
      refine forall_congr' fun v => imp_congr_right fun _ => ?_
      have hstep := ih (Fin.castSucc ∘ emb) (.var (Fin.last _)) (Fin.snoc env' v)
      simpa [snoc_comp_castSucc_comp] using hstep
  | eventually φ ih =>
      simp only [substMinPred, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        PathTerm.realize_leFO, PathTerm.realize_toFO, PathTerm.realize_weaken, Term.realize_var,
        Sum.elim_inr, Fin.snoc_last, LTLPrime.sat_eventually_iff]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      have hstep := ih (Fin.castSucc ∘ emb) (.var (Fin.last _)) (Fin.snoc env' x)
      simpa [snoc_comp_castSucc_comp] using hstep
  | boundedAlways s s' φ ih =>
      simp only [substMinPred, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_inf, PathTerm.realize_leFO, PathTerm.realize_ltFO,
        PathTerm.realize_toFO, PathTerm.realize_weaken, Term.realize_var, Sum.elim_inr,
        Fin.snoc_last, LTLPrime.sat_boundedAlways_iff]
      refine forall_congr' fun u => ?_
      rw [and_imp]
      refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
      have hstep := ih (Fin.castSucc ∘ emb) (.var (Fin.last _)) (Fin.snoc env' u)
      simpa [snoc_comp_castSucc_comp] using hstep
  | next φ ih =>
      simp only [substMinPred, LTLPrime.sat_next]
      simpa [PathTerm.realize_succ] using ih emb (PathTerm.succ cur) env'

/-- Constructive first-order formula corresponding to `∃ Q₁ … Qₖ ST_t(E)` for an `LTL'` untied
formula `E` (`main.tex:686–734`). -/
def untiedCorrespondentBoundedFO [DecidableEq Atom] {n : ℕ}
    (E : LTLPrime Atom n) (hE : E.IsUntied) (t : pathLang.Term (Fin n)) :
    pathLang.BoundedFormula Empty n :=
  let p := prenexUntied E hE t
  exsM p.exCount
    (p.guards ⊓
      p.negObligs.foldr
        (fun N acc => substMinPred p.boxedObligs id N.evalTerm N.formula ⊓ acc) ⊤)

/-- **Existential Correspondence for Untied Formulas**: for every `LTL'` untied formula `E`,
there exists a path assignment `h` satisfying `E` at `(xs, t)` iff `untiedCorrespondentBoundedFO`
holds at `xs`. -/
theorem exists_sat_untied_iff_realize_untiedCorrespondentBoundedFO [DecidableEq Atom]
    (T : TransitionSystem State) {n : ℕ} (E : LTLPrime Atom n) (hE : E.IsUntied)
    (t : pathLang.Term (Fin n)) (xs : Fin n → Path T) :
    (∃ h : Atom → Set (Path T), LTLPrime.Sat T h xs (t.realize xs) E) ↔
      (untiedCorrespondentBoundedFO E hE t).Realize Empty.elim xs := by
  simp only [untiedCorrespondentBoundedFO, realize_exsM, BoundedFormula.realize_inf]
  constructor
  · rintro ⟨h, hsat⟩
    rcases (sat_untied_iff_prenex T h E hE t xs).1 hsat with ⟨ys, hguard, hboxed, hneg⟩
    refine ⟨ys, hguard, ?_⟩
    have hsub : ∀ q : Atom, LTLPrime.minAssign T E hE t (Fin.append xs ys) q ⊆ h q :=
      (main_lemma_matrix T h E hE t (Fin.append xs ys)).2 hboxed
    have hfold : ∀ (l : List (NegOblig Atom (n + (prenexUntied E hE t).exCount))),
        (∀ N ∈ l, LTLPrime.Sat T h (Fin.append xs ys)
          (N.evalTerm.realize (Fin.append xs ys)) N.formula) →
        (l.foldr (fun N acc =>
          substMinPred (prenexUntied E hE t).boxedObligs id N.evalTerm N.formula ⊓ acc) ⊤).Realize
            Empty.elim (Fin.append xs ys) := by
      intro l hl
      induction l with
      | nil => simp
      | cons N Ns ih =>
          simp only [List.foldr_cons, BoundedFormula.realize_inf]
          refine ⟨?_, ih fun N' hN' => hl N' (List.mem_cons_of_mem _ hN')⟩
          rw [realize_substMinPred]
          exact LTLPrime.sat_anti_of_isNegative T N.isNegative (fun q _ => hsub q)
            (Fin.append xs ys) (N.evalTerm.realize (Fin.append xs ys))
            (hl N List.mem_cons_self)
    exact hfold _ hneg
  · rintro ⟨ys, hguard, hfold⟩
    let env := Fin.append xs ys
    let h₀ : Atom → Set (Path T) := LTLPrime.minAssign T E hE t env
    refine ⟨h₀, (sat_untied_iff_prenex T h₀ E hE t xs).2 ⟨ys, hguard, ?_, ?_⟩⟩
    · exact (main_lemma_matrix T h₀ E hE t env).1 (fun _ => Set.Subset.rfl)
    · have hunfold : ∀ (l : List (NegOblig Atom (n + (prenexUntied E hE t).exCount))),
          (l.foldr (fun N acc =>
            substMinPred (prenexUntied E hE t).boxedObligs id N.evalTerm N.formula ⊓ acc) ⊤).Realize
              Empty.elim env →
          ∀ N ∈ l, LTLPrime.Sat T h₀ env (N.evalTerm.realize env) N.formula := by
        intro l hl
        induction l with
        | nil => intro N hN; cases hN
        | cons N Ns ih =>
            simp only [List.foldr_cons, BoundedFormula.realize_inf] at hl
            intro N' hN'
            rcases List.mem_cons.1 hN' with rfl | hN'tail
            · exact (realize_substMinPred T (prenexUntied E hE t).boxedObligs id
                N'.evalTerm env N'.formula).1 hl.1
            · exact ih hl.2 N' hN'tail
      exact hunfold _ hfold

/-- Constructive first-order bounded formula corresponding to an `LTL'` Sahlqvist formula `S` at
path term `t` (`main.tex:679–766`). -/
def sahlqvistCorrespondentBoundedFO [DecidableEq Atom] :
    {n : ℕ} → (S : LTLPrime Atom n) → S.IsSahlqvist → pathLang.Term (Fin n) →
    pathLang.BoundedFormula Empty n
  | _, .neg E, hS, t =>
      (untiedCorrespondentBoundedFO E (by cases hS with | neg hu => exact hu) t).not
  | _, .and S₁ S₂, hS, t =>
      sahlqvistCorrespondentBoundedFO S₁ (by cases hS with | and h₁ _ => exact h₁) t ⊓
        sahlqvistCorrespondentBoundedFO S₂ (by cases hS with | and _ h₂ => exact h₂) t
  | _, .atom _, hS, _ => absurd hS (by rintro ⟨⟩)
  | _, .bot, hS, _ => absurd hS (by rintro ⟨⟩)
  | _, .top, hS, _ => absurd hS (by rintro ⟨⟩)
  | _, .or _ _, hS, _ => absurd hS (by rintro ⟨⟩)
  | _, .always _, hS, _ => absurd hS (by rintro ⟨⟩)
  | _, .eventually _, hS, _ => absurd hS (by rintro ⟨⟩)
  | _, .boundedAlways _ _ _, hS, _ => absurd hS (by rintro ⟨⟩)
  | _, .next _, hS, _ => absurd hS (by rintro ⟨⟩)

/-- Constructive first-order formula `ψ : pathLang.Formula (Fin n)` corresponding to an `LTL'`
Sahlqvist formula `S` at path term `t`. -/
def sahlqvistCorrespondentFO [DecidableEq Atom] {n : ℕ}
    (S : LTLPrime Atom n) (hS : S.IsSahlqvist) (t : pathLang.Term (Fin n)) :
    pathLang.Formula (Fin n) :=
  toFormula (sahlqvistCorrespondentBoundedFO S hS t)

/-- Correctness of the constructive Sahlqvist first-order correspondent
`sahlqvistCorrespondentFO`. -/
theorem sahlqvistCorrespondentFO_corresponds [DecidableEq Atom] {n : ℕ}
    (S : LTLPrime Atom n) (hS : S.IsSahlqvist) (t : pathLang.Term (Fin n)) :
    LocallyCorrespondsFO.{u, v} S t (sahlqvistCorrespondentFO S hS t) := by
  rw [locallyCorrespondsFO_iff]
  intro State T xs
  rw [sahlqvistCorrespondentFO, realize_toFormula]
  induction hS with
  | neg hu =>
      simp only [sahlqvistCorrespondentBoundedFO, BoundedFormula.realize_not, LTLPrime.sat_neg]
      rw [← exists_sat_untied_iff_realize_untiedCorrespondentBoundedFO T _ hu t xs, not_exists]
  | and h₁ h₂ ih₁ ih₂ =>
      simp only [sahlqvistCorrespondentBoundedFO, BoundedFormula.realize_inf, LTLPrime.sat_and_iff,
        forall_and]
      exact and_congr ih₁ ih₂

/-- **Theorem (LTL' Correspondence Theorem)** (`main.tex:679–766`):
every `LTL'` Sahlqvist formula `S` locally corresponds at any path term `t` to a first-order
formula `ψ : pathLang.Formula (Fin n)` over transition-system path frames `(Path T, S, ≤, <)`. -/
theorem ltlPrime_sahlqvist_correspondence {n : ℕ}
    (S : LTLPrime Atom n) (hS : S.IsSahlqvist) (t : pathLang.Term (Fin n)) :
    ∃ ψ : pathLang.Formula (Fin n), LocallyCorrespondsFO.{u, v} S t ψ := by
  classical
  exact ⟨sahlqvistCorrespondentFO S hS t, sahlqvistCorrespondentFO_corresponds S hS t⟩

/-- **Theorem (LTL' Correspondence Theorem — Second-Order Equivalence Form)** (`main.tex:679–681`):
the second-order standard translation `∀ Q₁ … ∀ Qₖ ST_t(S)` of an `LTL'` Sahlqvist formula is
equivalent across all transition systems to a first-order formula `ψ : pathLang.Formula (Fin n)`. -/
theorem ltlPrime_sahlqvist_correspondence_so {Atom : Type} [Finite Atom] {n : ℕ}
    (S : LTLPrime Atom n) (hS : S.IsSahlqvist) (t : pathLang.Term (Fin n)) :
    ∃ ψ : pathLang.Formula (Fin n),
      ∀ {State : Type v} (T : TransitionSystem State) (xs : Fin n → Path T),
        (S.secondOrderStandardTranslation t).Realize Empty.elim xs ↔ ψ.Realize xs := by
  rcases ltlPrime_sahlqvist_correspondence.{0, v} S hS t with ⟨ψ, hψ⟩
  refine ⟨ψ, fun {State} T xs => ?_⟩
  rw [← (locallyCorrespondsSO_iff S t _).1
    (LTLPrime.locallyCorrespondsSO_secondOrderStandardTranslation S t) T xs,
    (locallyCorrespondsFO_iff S t ψ).1 hψ T xs]

/-- Constructive first-order formula `ψ : pathLang.Formula (Fin 1)` corresponding to an `LTL`
Sahlqvist formula `φ`. -/
def ltlSahlqvistCorrespondentFO [DecidableEq Atom] (φ : LTL Atom) (hφ : φ.IsSahlqvist) :
    pathLang.Formula (Fin 1) :=
  sahlqvistCorrespondentFO φ.translate (LTL.isSahlqvist_translate hφ) (.var 0)

/-- Correctness of `ltlSahlqvistCorrespondentFO`. -/
theorem ltlSahlqvistCorrespondentFO_corresponds [DecidableEq Atom]
    (φ : LTL Atom) (hφ : φ.IsSahlqvist) :
    LTLLocallyCorrespondsFO.{u, v} φ (ltlSahlqvistCorrespondentFO φ hφ) := by
  rw [ltlLocallyCorrespondsFO_iff]
  intro State T w
  have hcor := (locallyCorrespondsFO_iff φ.translate (.var 0) _).1
    (sahlqvistCorrespondentFO_corresponds.{u, v} φ.translate
      (LTL.isSahlqvist_translate hφ) (.var 0)) T (![w])
  rw [ltlSahlqvistCorrespondentFO, ← hcor]
  exact forall_congr' fun h => (LTL.sat_translate_iff T h w φ).symm

/-- **Corollary (LTL Correspondence Theorem)** (`main.tex:772–773`, `main.tex:176`, `main.tex:407`):
every `LTL` Sahlqvist formula `φ` locally corresponds to a first-order formula
`ψ : pathLang.Formula (Fin 1)` over transition-system path frames `(Path T, S, ≤, <)`. -/
theorem ltl_sahlqvist_correspondence (φ : LTL Atom) (hφ : φ.IsSahlqvist) :
    ∃ ψ : pathLang.Formula (Fin 1), LTLLocallyCorrespondsFO.{u, v} φ ψ :=
  ltl_correspondence_of_ltlPrime_correspondence
    (fun ψ hψ => ltlPrime_sahlqvist_correspondence ψ hψ (.var 0)) φ hφ

/-- **Corollary (LTL Correspondence Theorem — Second-Order Equivalence Form)**:
for every `LTL` Sahlqvist formula `φ` over a finite atom type `Atom`, the second-order standard
translation of `τ(φ)` is equivalent across all transition systems to a first-order formula
`ψ : pathLang.Formula (Fin 1)`. -/
theorem ltl_sahlqvist_correspondence_so {Atom : Type} [Finite Atom]
    (φ : LTL Atom) (hφ : φ.IsSahlqvist) :
    ∃ ψ : pathLang.Formula (Fin 1),
      ∀ {State : Type v} (T : TransitionSystem State) (w : Path T),
        (φ.translate.secondOrderStandardTranslation (.var 0)).Realize Empty.elim ![w] ↔
          ψ.Realize ![w] := by
  rcases ltlPrime_sahlqvist_correspondence_so.{v} φ.translate
    (LTL.isSahlqvist_translate hφ) (.var 0) with ⟨ψ, hψ⟩
  exact ⟨ψ, fun {State} T w => hψ T ![w]⟩

end MainLemma

end Papers.arxiv_2206_05973
