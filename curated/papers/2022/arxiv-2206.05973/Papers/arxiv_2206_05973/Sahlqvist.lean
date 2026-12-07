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

public import Papers.arxiv_2206_05973.StandardTranslation

/-!
# Boxed, Positive, Negative, Untied, and Sahlqvist Formulas for LTL and LTL'

This module formalizes Section 3 and Section 4.1 of Rui Li and Francesco Belardinelli,
*A Sahlqvist-style Correspondence Theorem for Linear-time Temporal Logic* (`arXiv:2206.05973`):

* Section 3.1: `LTL'` boxed formulas (`LTLPrime.IsBoxed`), the inductive accessibility relation
  `R_{⊞^n}` (, `main.tex:426–440`) both semantically (`LTLPrime.accessRel`)
  and as a first-order formula (`LTLPrime.accessFormula`), and the Boxed Formulas Lemma
  (, `main.tex:443–458`).
* Section 3.2: `LTL'` positive and negative formulas (`LTLPrime.IsPositive`, `LTLPrime.IsNegative`),
  the Monotonicity Lemma (, `main.tex:484–494`), Converse Monotonicity
  (, `main.tex:496–504`), the examples of `main.tex:477`, and
  Remark `main.tex:480`.
* Section 3.3: `LTL` and `LTL'` untied and Sahlqvist formulas (,
  `main.tex:512–547`), plus Remark `main.tex:529–531` recovering `F φ` via `(¬⊥) U φ`.
* Section 4.1: Preservation of boxed, positive, negative, untied, and Sahlqvist formulas under the
  translation `τ` (`main.tex:560–576`), and the reduction from `LTL` Sahlqvist correspondence to
  `LTL'` Sahlqvist correspondence (`main.tex:580–582`).
-/

public section

namespace Papers.arxiv_2206_05973

universe u v

open FirstOrder Language

/-! ### Section 3.1: LTL' Boxed Formulas and Accessibility Relation (`main.tex:418–461`) -/

namespace LTLPrime

variable {Atom : Type u} {State : Type v}

/-- An `LTL'` boxed formula `⊞^n q` consists of zero or more boxed operators from
`{G, X, Ĝ_{s,s'}}` applied to an atomic proposition `q` (`main.tex:424`). -/
inductive IsBoxed : {n : ℕ} → LTLPrime Atom n → Prop
  | atom {n : ℕ} (q : Atom) : IsBoxed (.atom q : LTLPrime Atom n)
  | always {n : ℕ} {φ : LTLPrime Atom (n + 1)} : IsBoxed φ → IsBoxed (.always φ)
  | next {n : ℕ} {φ : LTLPrime Atom n} : IsBoxed φ → IsBoxed (.next φ)
  | boundedAlways {n : ℕ} (s s' : pathLang.Term (Fin n)) {φ : LTLPrime Atom (n + 1)} :
      IsBoxed φ → IsBoxed (.boundedAlways s s' φ)

/-- Relabeling path variables preserves `LTLPrime.IsBoxed`. -/
theorem IsBoxed.relabel {n n' : ℕ} {φ : LTLPrime Atom n} (h : φ.IsBoxed) (f : Fin n → Fin n') :
    (φ.relabel f).IsBoxed := by
  induction h generalizing n' with
  | atom q => rw [relabel_atom]; exact .atom q
  | always _ ih => rw [relabel_always]; exact .always (ih (PathTerm.liftFin f))
  | next _ ih => rw [relabel_next]; exact .next (ih f)
  | boundedAlways s s' _ ih =>
      rw [relabel_boundedAlways]
      exact .boundedAlways (s.relabel f) (s'.relabel f) (ih (PathTerm.liftFin f))

/-- Extract the unique atomic proposition `q` at the core of an `LTL'` boxed formula `⊞^n q`. -/
def boxedAtom : {n : ℕ} → (φ : LTLPrime Atom n) → φ.IsBoxed → Atom
  | _, .atom q, _ => q
  | _, .always φ, h => boxedAtom φ (by cases h; assumption)
  | _, .next φ, h => boxedAtom φ (by cases h; assumption)
  | _, .boundedAlways _ _ φ, h => boxedAtom φ (by cases h; assumption)
  | _, .bot, h => absurd h (by rintro ⟨⟩)
  | _, .top, h => absurd h (by rintro ⟨⟩)
  | _, .neg _, h => absurd h (by rintro ⟨⟩)
  | _, .and _ _, h => absurd h (by rintro ⟨⟩)
  | _, .or _ _, h => absurd h (by rintro ⟨⟩)
  | _, .eventually _, h => absurd h (by rintro ⟨⟩)

@[simp]
theorem boxedAtom_atom {n : ℕ} (q : Atom) :
    boxedAtom (.atom q : LTLPrime Atom n) (.atom q) = q := by rfl

theorem boxedAtom_relabel {n n' : ℕ} (φ : LTLPrime Atom n) (h : φ.IsBoxed) (f : Fin n → Fin n') :
    boxedAtom (φ.relabel f) (h.relabel f) = boxedAtom φ h := by
  induction h generalizing n' with
  | atom q => simp only [relabel_atom, boxedAtom]
  | always _ ih =>
      simp only [relabel_always, boxedAtom]
      exact ih (PathTerm.liftFin f)
  | next _ ih =>
      simp only [relabel_next, boxedAtom]
      exact ih f
  | boundedAlways _ _ _ ih =>
      simp only [relabel_boundedAlways, boxedAtom]
      exact ih (PathTerm.liftFin f)

/-- **Definition (Accessibility Relation `R_{⊞^n}`)** (, `main.tex:426–440`):
the binary path accessibility relation induced by an `LTL'` boxed formula `⊞^n q` under context
`xs`. -/
def accessRel (T : TransitionSystem State) :
    {n : ℕ} → (φ : LTLPrime Atom n) → φ.IsBoxed →
    (Fin n → Path T) → Path T → Path T → Prop
  | _, .atom _, _, _, w, v => w = v
  | _, .always φ, h, xs, w, v =>
      ∃ u : Path T, w.Le u ∧ accessRel T φ (by cases h; assumption) (Fin.snoc xs u) u v
  | _, .next φ, h, xs, w, v =>
      accessRel T φ (by cases h; assumption) xs w.tail v
  | _, .boundedAlways s s' φ, h, xs, _, v =>
      ∃ u : Path T, (s.realize xs).Le u ∧ u.Lt (s'.realize xs) ∧
        accessRel T φ (by cases h; assumption) (Fin.snoc xs u) u v
  | _, .bot, h, _, _, _ => absurd h (by rintro ⟨⟩)
  | _, .top, h, _, _, _ => absurd h (by rintro ⟨⟩)
  | _, .neg _, h, _, _, _ => absurd h (by rintro ⟨⟩)
  | _, .and _ _, h, _, _, _ => absurd h (by rintro ⟨⟩)
  | _, .or _ _, h, _, _, _ => absurd h (by rintro ⟨⟩)
  | _, .eventually _, h, _, _, _ => absurd h (by rintro ⟨⟩)

/-- Relabeling path variables commutes with `accessRel`. -/
theorem accessRel_relabel (T : TransitionSystem State) {n n' : ℕ}
    (φ : LTLPrime Atom n) (h : φ.IsBoxed) (f : Fin n → Fin n')
    (xs' : Fin n' → Path T) (w v : Path T) :
    accessRel T (φ.relabel f) (h.relabel f) xs' w v ↔ accessRel T φ h (xs' ∘ f) w v := by
  induction h generalizing n' w with
  | atom q => simp only [relabel_atom, accessRel]
  | always hφ ih =>
      simp only [relabel_always, accessRel]
      refine exists_congr fun u => and_congr_right fun _ => ?_
      rw [ih (PathTerm.liftFin f) (Fin.snoc xs' u) u, PathTerm.snoc_comp_liftFin]
  | next hφ ih =>
      simp only [relabel_next, accessRel]
      exact ih f xs' w.tail
  | boundedAlways s s' hφ ih =>
      simp only [relabel_boundedAlways, accessRel, Term.realize_relabel]
      refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [ih (PathTerm.liftFin f) (Fin.snoc xs' u) u, PathTerm.snoc_comp_liftFin]

/-- First-order formula defining the accessibility relation `R_{⊞^n}(t, y)` in `pathLang`
(`main.tex:426–440`, `main.tex:459–461`). -/
def accessFormula :
    {n : ℕ} → (φ : LTLPrime Atom n) → φ.IsBoxed →
    pathLang.Term (Fin n) → pathLang.Term (Fin n) → pathLang.BoundedFormula Empty n
  | _, .atom _, _, t, y =>
      Term.bdEqual (PathTerm.toFO t) (PathTerm.toFO y)
  | n, .always φ, h, t, y =>
      (PathTerm.leFO (PathTerm.toFO (PathTerm.weaken t)) (.var (.inr (Fin.last n))) ⊓
        accessFormula φ (by cases h; assumption) (.var (Fin.last n)) (PathTerm.weaken y)).ex
  | _, .next φ, h, t, y =>
      accessFormula φ (by cases h; assumption) (PathTerm.succ t) y
  | n, .boundedAlways s s' φ, h, _, y =>
      ((PathTerm.leFO (PathTerm.toFO (PathTerm.weaken s)) (.var (.inr (Fin.last n))) ⊓
          PathTerm.ltFO (.var (.inr (Fin.last n))) (PathTerm.toFO (PathTerm.weaken s'))) ⊓
        accessFormula φ (by cases h; assumption) (.var (Fin.last n)) (PathTerm.weaken y)).ex
  | _, .bot, h, _, _ => absurd h (by rintro ⟨⟩)
  | _, .top, h, _, _ => absurd h (by rintro ⟨⟩)
  | _, .neg _, h, _, _ => absurd h (by rintro ⟨⟩)
  | _, .and _ _, h, _, _ => absurd h (by rintro ⟨⟩)
  | _, .or _ _, h, _, _ => absurd h (by rintro ⟨⟩)
  | _, .eventually _, h, _, _ => absurd h (by rintro ⟨⟩)

/-- `accessFormula` faithfully defines `accessRel` in first-order logic over `pathLang`. -/
theorem realize_accessFormula (T : TransitionSystem State) {n : ℕ}
    (φ : LTLPrime Atom n) (h : φ.IsBoxed)
    (t y : pathLang.Term (Fin n)) (xs : Fin n → Path T) :
    (accessFormula φ h t y).Realize Empty.elim xs ↔
      accessRel T φ h xs (t.realize xs) (y.realize xs) := by
  induction h with
  | atom q =>
      simp [accessFormula, accessRel]
  | always hφ ih =>
      simp only [accessFormula, accessRel, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        PathTerm.realize_leFO, PathTerm.realize_toFO, PathTerm.realize_weaken, Term.realize_var,
        Sum.elim_inr, Fin.snoc_last]
      refine exists_congr fun u => and_congr_right fun _ => ?_
      simpa using ih (.var (Fin.last _)) (PathTerm.weaken y) (Fin.snoc xs u)
  | next hφ ih =>
      simp only [accessFormula, accessRel]
      simpa [PathTerm.realize_succ] using ih (PathTerm.succ t) y xs
  | boundedAlways s s' hφ ih =>
      simp only [accessFormula, accessRel, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        PathTerm.realize_leFO, PathTerm.realize_ltFO, PathTerm.realize_toFO,
        PathTerm.realize_weaken, Term.realize_var, Sum.elim_inr, Fin.snoc_last, and_assoc]
      refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ => ?_
      simpa using ih (.var (Fin.last _)) (PathTerm.weaken y) (Fin.snoc xs u)

/-- **Lemma (Boxed Formulas Lemma)** (, `main.tex:443–458`):
for any `LTL'` boxed formula `φ = ⊞^n q`, `w ⊨ ⊞^n q` iff `v ⊨ q` for all `v` with `R^n(w, v)`. -/
theorem sat_boxed_iff (T : TransitionSystem State) (h : Atom → Set (Path T))
    {n : ℕ} (xs : Fin n → Path T) (w : Path T) (φ : LTLPrime Atom n) (hb : φ.IsBoxed) :
    Sat T h xs w φ ↔ ∀ v : Path T, accessRel T φ hb xs w v → v ∈ h (boxedAtom φ hb) := by
  induction hb generalizing w with
  | atom q =>
      simp only [sat_atom, accessRel, boxedAtom_atom]
      exact ⟨fun hw v hv => hv ▸ hw, fun hall => hall w rfl⟩
  | always hφ ih =>
      simp only [sat_always_iff, accessRel]
      constructor
      · intro hall v ⟨u, hwu, huv⟩
        exact (ih (Fin.snoc xs u) u).1 (hall u hwu) v huv
      · intro hall u hwu
        exact (ih (Fin.snoc xs u) u).2 fun v huv => hall v ⟨u, hwu, huv⟩
  | next hφ ih =>
      simp only [sat_next, accessRel]
      exact ih xs w.tail
  | boundedAlways s s' hφ ih =>
      simp only [sat_boundedAlways_iff, accessRel]
      constructor
      · intro hall v ⟨u, hsu, hus', huv⟩
        exact (ih (Fin.snoc xs u) u).1 (hall u hsu hus') v huv
      · intro hall u hsu hus'
        exact (ih (Fin.snoc xs u) u).2 fun v huv => hall v ⟨u, hsu, hus', huv⟩

/-! ### Section 3.2: Positive and Negative Formulas (`main.tex:464–504`) -/

/-- `LTL'` positive formulas, constructed from atoms, `⊥`, `⊤` using `∧, ∨, G, F_x, Ĝ_{s,s'}, X`
without negation (`main.tex:466–469`). -/
inductive IsPositive : {n : ℕ} → LTLPrime Atom n → Prop
  | atom {n : ℕ} (q : Atom) : IsPositive (.atom q : LTLPrime Atom n)
  | bot {n : ℕ} : IsPositive (.bot : LTLPrime Atom n)
  | top {n : ℕ} : IsPositive (.top : LTLPrime Atom n)
  | and {n : ℕ} {φ ψ : LTLPrime Atom n} : IsPositive φ → IsPositive ψ → IsPositive (.and φ ψ)
  | or {n : ℕ} {φ ψ : LTLPrime Atom n} : IsPositive φ → IsPositive ψ → IsPositive (.or φ ψ)
  | always {n : ℕ} {φ : LTLPrime Atom (n + 1)} : IsPositive φ → IsPositive (.always φ)
  | eventually {n : ℕ} {φ : LTLPrime Atom (n + 1)} : IsPositive φ → IsPositive (.eventually φ)
  | boundedAlways {n : ℕ} (s s' : pathLang.Term (Fin n)) {φ : LTLPrime Atom (n + 1)} :
      IsPositive φ → IsPositive (.boundedAlways s s' φ)
  | next {n : ℕ} {φ : LTLPrime Atom n} : IsPositive φ → IsPositive (.next φ)

/-- `LTL'` negative formulas (`main.tex:471–475`): either `¬φ` with `φ` positive, or
`Ĝ_{s,s'} N` with `N` negative. -/
inductive IsNegative : {n : ℕ} → LTLPrime Atom n → Prop
  | neg {n : ℕ} {φ : LTLPrime Atom n} : IsPositive φ → IsNegative (.neg φ)
  | boundedAlways {n : ℕ} (s s' : pathLang.Term (Fin n)) {φ : LTLPrime Atom (n + 1)} :
      IsNegative φ → IsNegative (.boundedAlways s s' φ)

/-- Relabeling path variables preserves `LTLPrime.IsPositive`. -/
theorem IsPositive.relabel {n n' : ℕ} {φ : LTLPrime Atom n} (h : φ.IsPositive)
    (f : Fin n → Fin n') :
    (φ.relabel f).IsPositive := by
  induction h generalizing n' with
  | atom q => rw [relabel_atom]; exact .atom q
  | bot => rw [relabel_bot]; exact .bot
  | top => rw [relabel_top]; exact .top
  | and _ _ ih₁ ih₂ => rw [relabel_and]; exact .and (ih₁ f) (ih₂ f)
  | or _ _ ih₁ ih₂ => rw [relabel_or]; exact .or (ih₁ f) (ih₂ f)
  | always _ ih => rw [relabel_always]; exact .always (ih (PathTerm.liftFin f))
  | eventually _ ih => rw [relabel_eventually]; exact .eventually (ih (PathTerm.liftFin f))
  | boundedAlways s s' _ ih =>
      rw [relabel_boundedAlways]
      exact .boundedAlways (s.relabel f) (s'.relabel f) (ih (PathTerm.liftFin f))
  | next _ ih => rw [relabel_next]; exact .next (ih f)

/-- Relabeling path variables preserves `LTLPrime.IsNegative`. -/
theorem IsNegative.relabel {n n' : ℕ} {φ : LTLPrime Atom n} (h : φ.IsNegative)
    (f : Fin n → Fin n') :
    (φ.relabel f).IsNegative := by
  induction h generalizing n' with
  | neg hp => rw [relabel_neg]; exact .neg (hp.relabel f)
  | boundedAlways s s' _ ih =>
      rw [relabel_boundedAlways]
      exact .boundedAlways (s.relabel f) (s'.relabel f) (ih (PathTerm.liftFin f))

/-- No `LTL'` formula is simultaneously boxed and negative. -/
theorem not_isBoxed_and_isNegative {n : ℕ} {φ : LTLPrime Atom n}
    (hb : φ.IsBoxed) (hn : φ.IsNegative) : False := by
  induction hb with
  | atom _ => cases hn
  | always _ => cases hn
  | next _ => cases hn
  | boundedAlways _ _ _ ih =>
      cases hn with
      | boundedAlways _ _ hn' => exact ih hn'

/-- **Lemma (Monotonicity)** (, `main.tex:484–494`):
satisfaction of an `LTL'` positive formula is monotone in the assignment on its occurring atoms. -/
theorem sat_mono_of_isPositive (T : TransitionSystem State)
    {h₁ h₂ : Atom → Set (Path T)} {n : ℕ} {φ : LTLPrime Atom n}
    (hp : φ.IsPositive) (hsub : ∀ q ∈ φ.atoms, h₁ q ⊆ h₂ q)
    (xs : Fin n → Path T) (w : Path T) (hsat : Sat T h₁ xs w φ) :
    Sat T h₂ xs w φ := by
  induction hp generalizing w with
  | atom q =>
      rw [sat_atom] at hsat ⊢
      exact hsub q (by simp) hsat
  | bot =>
      rw [sat_bot] at hsat ⊢
      exact hsat
  | top =>
      rw [sat_top]
      trivial
  | and _ _ ih₁ ih₂ =>
      rw [sat_and_iff] at hsat ⊢
      exact ⟨ih₁ (fun q hq => hsub q (by simp [hq])) xs w hsat.1,
        ih₂ (fun q hq => hsub q (by simp [hq])) xs w hsat.2⟩
  | or _ _ ih₁ ih₂ =>
      rw [sat_or_iff] at hsat ⊢
      rcases hsat with hsat₁ | hsat₂
      · exact Or.inl (ih₁ (fun q hq => hsub q (by simp [hq])) xs w hsat₁)
      · exact Or.inr (ih₂ (fun q hq => hsub q (by simp [hq])) xs w hsat₂)
  | always _ ih =>
      rw [sat_always_iff] at hsat ⊢
      intro v hle
      exact ih (fun q hq => hsub q (by simp [hq])) (Fin.snoc xs v) v (hsat v hle)
  | eventually _ ih =>
      rw [sat_eventually_iff] at hsat ⊢
      rcases hsat with ⟨x, hle, hx⟩
      exact ⟨x, hle, ih (fun q hq => hsub q (by simp [hq])) (Fin.snoc xs x) x hx⟩
  | boundedAlways _ _ _ ih =>
      rw [sat_boundedAlways_iff] at hsat ⊢
      intro u hsu hus'
      exact ih (fun q hq => hsub q (by simp [hq])) (Fin.snoc xs u) u (hsat u hsu hus')
  | next _ ih =>
      rw [sat_next] at hsat ⊢
      exact ih (fun q hq => hsub q (by simp [hq])) xs w.tail hsat

/-- Set-level statement of **Lemma (Monotonicity)** (, `main.tex:484–494`):
if `h₁(q) ⊆ h₂(q)` for every atom `q` occurring in a positive `LTL'` formula `φ`, then
`h₁(φ) ⊆ h₂(φ)`. -/
theorem evalSet_mono_of_isPositive (T : TransitionSystem State)
    {h₁ h₂ : Atom → Set (Path T)} {n : ℕ} (xs : Fin n → Path T)
    {φ : LTLPrime Atom n} (hp : φ.IsPositive) (hsub : ∀ q ∈ φ.atoms, h₁ q ⊆ h₂ q) :
    evalSet T h₁ xs φ ⊆ evalSet T h₂ xs φ := fun w hw => by
  rw [mem_evalSet_iff] at hw ⊢
  exact sat_mono_of_isPositive T hp hsub xs w hw

/-- **Corollary (Converse Monotonicity)** (, `main.tex:496–504`):
satisfaction of an `LTL'` negative formula is antitone in the assignment on its occurring atoms. -/
theorem sat_anti_of_isNegative (T : TransitionSystem State)
    {h₁ h₂ : Atom → Set (Path T)} {n : ℕ} {φ : LTLPrime Atom n}
    (hn : φ.IsNegative) (hsub : ∀ q ∈ φ.atoms, h₁ q ⊆ h₂ q)
    (xs : Fin n → Path T) (w : Path T) (hsat : Sat T h₂ xs w φ) :
    Sat T h₁ xs w φ := by
  induction hn generalizing w with
  | neg hp =>
      rw [sat_neg] at hsat ⊢
      intro h1
      exact hsat (sat_mono_of_isPositive T hp (fun q hq => hsub q (by simp [hq])) xs w h1)
  | boundedAlways _ _ _ ih =>
      rw [sat_boundedAlways_iff] at hsat ⊢
      intro u hsu hus'
      exact ih (fun q hq => hsub q (by simp [hq])) (Fin.snoc xs u) u (hsat u hsu hus')

/-- Set-level statement of **Corollary (Converse Monotonicity)** (,
`main.tex:496–504`): if `h₁(q) ⊆ h₂(q)` for every atom `q` occurring in a negative `LTL'` formula
`N`, then `h₂(N) ⊆ h₁(N)`. -/
theorem evalSet_anti_of_isNegative (T : TransitionSystem State)
    {h₁ h₂ : Atom → Set (Path T)} {n : ℕ} (xs : Fin n → Path T)
    {φ : LTLPrime Atom n} (hn : φ.IsNegative) (hsub : ∀ q ∈ φ.atoms, h₁ q ⊆ h₂ q) :
    evalSet T h₂ xs φ ⊆ evalSet T h₁ xs φ := fun w hw => by
  rw [mem_evalSet_iff] at hw ⊢
  exact sat_anti_of_isNegative T hn hsub xs w hw

/-- Remark (`main.tex:480`): if `N` is an `LTL'` negative formula, then `G N` is antitone
(and when `N = ¬φ` with `φ` positive, `G N` is semantically equivalent to the negative formula
`¬ F_x φ`). -/
theorem sat_always_anti_of_isNegative (T : TransitionSystem State)
    {h₁ h₂ : Atom → Set (Path T)} {n : ℕ} {φ : LTLPrime Atom (n + 1)}
    (hn : φ.IsNegative) (hsub : ∀ q ∈ φ.atoms, h₁ q ⊆ h₂ q)
    (xs : Fin n → Path T) (w : Path T) (hsat : Sat T h₂ xs w (.always φ)) :
    Sat T h₁ xs w (.always φ) := by
  rw [sat_always_iff] at hsat ⊢
  exact fun v hle => sat_anti_of_isNegative T hn hsub (Fin.snoc xs v) v (hsat v hle)

/-- Examples from `main.tex:477`: `G F_x q` is positive, `Ĝ_{w,w'} ¬(q₁ ∧ q₂)` is negative, while
`F_x (Ĝ_{w,x} q₁ ∧ ¬q₂)` and `¬ X ¬ X q` are neither positive nor negative. -/
theorem section3_positive_negative_examples :
    let exPos : LTLPrime (Fin 2) 1 := .always (.eventually (.atom 0))
    let exNeg : LTLPrime (Fin 2) 2 :=
      .boundedAlways (.var 0) (.var 1) (.neg (.and (.atom 0) (.atom 1)))
    let exNeither1 : LTLPrime (Fin 2) 1 :=
      .eventually (.and (.boundedAlways (.var 0) (.var 1) (.atom 0)) (.neg (.atom 1)))
    let exNeither2 : LTLPrime (Fin 2) 1 :=
      .neg (.next (.neg (.next (.atom 0))))
    exPos.IsPositive ∧ exNeg.IsNegative ∧
      (¬ exNeither1.IsPositive ∧ ¬ exNeither1.IsNegative) ∧
      (¬ exNeither2.IsPositive ∧ ¬ exNeither2.IsNegative) := by
  refine ⟨.always (.eventually (.atom 0)),
    .boundedAlways _ _ (.neg (.and (.atom 0) (.atom 1))), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    cases h with
    | eventually h =>
        cases h with
        | and _ hneg => cases hneg
  · intro h
    cases h
  · intro h
    cases h
  · intro h
    cases h with
    | neg h =>
        cases h with
        | next h => cases h

/-! ### Section 3.3: LTL' Untied and Sahlqvist Formulas (`main.tex:535–547`) -/

/-- **Definition (LTL' Untied Formulas)** (`main.tex:535–541`): constructed from `LTL'` boxed
formulas and `LTL'` negative formulas using only conjunction `∧` and `F_x`. -/
inductive IsUntied : {n : ℕ} → LTLPrime Atom n → Prop
  | ofBoxed {n : ℕ} {φ : LTLPrime Atom n} : IsBoxed φ → IsUntied φ
  | ofNegative {n : ℕ} {φ : LTLPrime Atom n} : IsNegative φ → IsUntied φ
  | and {n : ℕ} {φ ψ : LTLPrime Atom n} : IsUntied φ → IsUntied ψ → IsUntied (.and φ ψ)
  | eventually {n : ℕ} {φ : LTLPrime Atom (n + 1)} : IsUntied φ → IsUntied (.eventually φ)

/-- **Definition (LTL' Sahlqvist Formulas)** (`main.tex:546`): conjunctions of negations of `LTL'`
untied formulas. -/
inductive IsSahlqvist : {n : ℕ} → LTLPrime Atom n → Prop
  | neg {n : ℕ} {φ : LTLPrime Atom n} : IsUntied φ → IsSahlqvist (.neg φ)
  | and {n : ℕ} {φ ψ : LTLPrime Atom n} : IsSahlqvist φ → IsSahlqvist ψ → IsSahlqvist (.and φ ψ)

/-- Relabeling path variables preserves `LTLPrime.IsUntied`. -/
theorem IsUntied.relabel {n n' : ℕ} {φ : LTLPrime Atom n} (h : φ.IsUntied)
    (f : Fin n → Fin n') :
    (φ.relabel f).IsUntied := by
  induction h generalizing n' with
  | ofBoxed hb => exact .ofBoxed (hb.relabel f)
  | ofNegative hn => exact .ofNegative (hn.relabel f)
  | and _ _ ih₁ ih₂ => rw [relabel_and]; exact .and (ih₁ f) (ih₂ f)
  | eventually _ ih => rw [relabel_eventually]; exact .eventually (ih (PathTerm.liftFin f))

/-- Relabeling path variables preserves `LTLPrime.IsSahlqvist`. -/
theorem IsSahlqvist.relabel {n n' : ℕ} {φ : LTLPrime Atom n} (h : φ.IsSahlqvist)
    (f : Fin n → Fin n') :
    (φ.relabel f).IsSahlqvist := by
  induction h generalizing n' with
  | neg hu => rw [relabel_neg]; exact .neg (hu.relabel f)
  | and _ _ ih₁ ih₂ => rw [relabel_and]; exact .and (ih₁ f) (ih₂ f)

end LTLPrime

/-! ### Section 3.3 & Section 4.1: LTL Sahlqvist Formulas and Translation (`main.tex:512–582`) -/

namespace LTL

variable {Atom : Type u} {State : Type v}

/-- `LTL` boxed formulas `A_{LTL}`: sequences of `G` and `X` followed by an atom
(`main.tex:512–514`). -/
inductive IsBoxed : LTL Atom → Prop
  | atom (q : Atom) : IsBoxed (.atom q)
  | always {φ : LTL Atom} : IsBoxed φ → IsBoxed (.always φ)
  | next {φ : LTL Atom} : IsBoxed φ → IsBoxed (.next φ)

/-- `LTL` positive formulas: constructed from all symbols of `LTL` except negation
(`main.tex:514`). -/
inductive IsPositive : LTL Atom → Prop
  | atom (q : Atom) : IsPositive (.atom q)
  | bot : IsPositive .bot
  | top : IsPositive .top
  | and {φ ψ : LTL Atom} : IsPositive φ → IsPositive ψ → IsPositive (.and φ ψ)
  | or {φ ψ : LTL Atom} : IsPositive φ → IsPositive ψ → IsPositive (.or φ ψ)
  | always {φ : LTL Atom} : IsPositive φ → IsPositive (.always φ)
  | eventually {φ : LTL Atom} : IsPositive φ → IsPositive (.eventually φ)
  | next {φ : LTL Atom} : IsPositive φ → IsPositive (.next φ)
  | untilOp {φ ψ : LTL Atom} : IsPositive φ → IsPositive ψ → IsPositive (.untilOp φ ψ)

/-- `LTL` negative formulas `N_{LTL}`: negations of `LTL` positive formulas (`main.tex:514`). -/
inductive IsNegative : LTL Atom → Prop
  | neg {φ : LTL Atom} : IsPositive φ → IsNegative (.neg φ)

/-- **Definition (LTL Untied Formulas)** (, `main.tex:521–526`):
`ϕ ::= A_{LTL} | N_{LTL} | β U ϕ | ϕ ∧ ϕ`, where `β` is an `LTL` boxed or negative formula. -/
inductive IsUntied : LTL Atom → Prop
  | ofBoxed {φ : LTL Atom} : IsBoxed φ → IsUntied φ
  | ofNegative {φ : LTL Atom} : IsNegative φ → IsUntied φ
  | untilOp {β φ : LTL Atom} : (IsBoxed β ∨ IsNegative β) → IsUntied φ → IsUntied (.untilOp β φ)
  | and {φ ψ : LTL Atom} : IsUntied φ → IsUntied ψ → IsUntied (.and φ ψ)

/-- **Definition (LTL Sahlqvist Formulas)** (, `main.tex:527`):
conjunctions of negations of `LTL` untied formulas. -/
inductive IsSahlqvist : LTL Atom → Prop
  | neg {φ : LTL Atom} : IsUntied φ → IsSahlqvist (.neg φ)
  | and {φ ψ : LTL Atom} : IsSahlqvist φ → IsSahlqvist ψ → IsSahlqvist (.and φ ψ)

/-- Remark (`main.tex:529–531`): `F φ` is semantically equivalent to `(¬⊥) U φ`, and `(¬⊥) U φ`
is `LTL` untied whenever `φ` is `LTL` untied (since `¬⊥` is `LTL` negative). -/
theorem sat_eventually_iff_neg_bot_untilOp (T : TransitionSystem State)
    (h : Atom → Set (Path T)) (w : Path T) (φ : LTL Atom) :
    Sat T h w (.eventually φ) ↔ Sat T h w (.untilOp (.neg .bot) φ) := by
  simp only [sat_eventually_iff, sat_untilOp_iff, sat_neg, sat_bot, not_false_eq_true,
    implies_true, and_true]

/-- `(¬⊥) U φ` is an `LTL` untied formula whenever `φ` is `LTL` untied (`main.tex:529–531`). -/
theorem isUntied_neg_bot_untilOp {φ : LTL Atom} (hφ : φ.IsUntied) :
    (LTL.untilOp (.neg .bot) φ).IsUntied :=
  .untilOp (Or.inr (.neg .bot)) hφ

/-- Translation `τ` maps `LTL` boxed formulas to `LTL'` boxed formulas. -/
theorem isBoxed_translateAt {n : ℕ} (t : pathLang.Term (Fin n)) {φ : LTL Atom}
    (h : φ.IsBoxed) :
    (translateAt t φ).IsBoxed := by
  induction h generalizing n with
  | atom q => rw [translateAt_atom]; exact .atom q
  | always _ ih => rw [translateAt_always]; exact .always (ih (.var (Fin.last n)))
  | next _ ih => rw [translateAt_next]; exact .next (ih (PathTerm.succ t))

/-- Translation `τ` maps `LTL` positive formulas to `LTL'` positive formulas. -/
theorem isPositive_translateAt {n : ℕ} (t : pathLang.Term (Fin n)) {φ : LTL Atom}
    (h : φ.IsPositive) :
    (translateAt t φ).IsPositive := by
  induction h generalizing n with
  | atom q => rw [translateAt_atom]; exact .atom q
  | bot => rw [translateAt_bot]; exact .bot
  | top => rw [translateAt_top]; exact .top
  | and _ _ ih₁ ih₂ => rw [translateAt_and]; exact .and (ih₁ t) (ih₂ t)
  | or _ _ ih₁ ih₂ => rw [translateAt_or]; exact .or (ih₁ t) (ih₂ t)
  | always _ ih => rw [translateAt_always]; exact .always (ih (.var (Fin.last n)))
  | eventually _ ih => rw [translateAt_eventually]; exact .eventually (ih (.var (Fin.last n)))
  | next _ ih => rw [translateAt_next]; exact .next (ih (PathTerm.succ t))
  | untilOp _ _ ih₁ ih₂ =>
      rw [translateAt_untilOp]
      exact .eventually (.and (ih₂ (.var (Fin.last n)))
        (.boundedAlways (PathTerm.weaken t) (.var (Fin.last n))
          (ih₁ (.var (Fin.last (n + 1))))))

/-- Translation `τ` maps `LTL` negative formulas to `LTL'` negative formulas. -/
theorem isNegative_translateAt {n : ℕ} (t : pathLang.Term (Fin n)) {φ : LTL Atom}
    (h : φ.IsNegative) :
    (translateAt t φ).IsNegative := by
  cases h with
  | neg hp => rw [translateAt_neg]; exact .neg (isPositive_translateAt t hp)

/-- **Section 4.1 Lemma (1)** (`main.tex:560–576`): translation `τ` maps every `LTL` untied
formula to an `LTL'` untied formula. -/
theorem isUntied_translateAt {n : ℕ} (t : pathLang.Term (Fin n)) {φ : LTL Atom}
    (h : φ.IsUntied) :
    (translateAt t φ).IsUntied := by
  induction h generalizing n with
  | ofBoxed hb => exact .ofBoxed (isBoxed_translateAt t hb)
  | ofNegative hn => exact .ofNegative (isNegative_translateAt t hn)
  | untilOp hβ _ ih =>
      rw [translateAt_untilOp]
      refine .eventually (.and (ih (.var (Fin.last n))) ?_)
      rcases hβ with hb | hn
      · exact .ofBoxed (.boundedAlways (PathTerm.weaken t) (.var (Fin.last n))
          (isBoxed_translateAt (.var (Fin.last (n + 1))) hb))
      · exact .ofNegative (.boundedAlways (PathTerm.weaken t) (.var (Fin.last n))
          (isNegative_translateAt (.var (Fin.last (n + 1))) hn))
  | and _ _ ih₁ ih₂ => rw [translateAt_and]; exact .and (ih₁ t) (ih₂ t)

/-- Top-level form of **Section 4.1 Lemma (1)** (`main.tex:560–566`): if `φ` is `LTL` untied,
then `τ(φ)` is `LTL'` untied. -/
theorem isUntied_translate {φ : LTL Atom} (h : φ.IsUntied) :
    (translate φ).IsUntied := by
  rw [translate_eq]
  exact isUntied_translateAt (.var 0) h

/-- Translation `τ` maps every `LTL` Sahlqvist formula to an `LTL'` Sahlqvist formula. -/
theorem isSahlqvist_translateAt {n : ℕ} (t : pathLang.Term (Fin n)) {φ : LTL Atom}
    (h : φ.IsSahlqvist) :
    (translateAt t φ).IsSahlqvist := by
  induction h with
  | neg hu => rw [translateAt_neg]; exact .neg (isUntied_translateAt t hu)
  | and _ _ ih₁ ih₂ => rw [translateAt_and]; exact .and ih₁ ih₂

/-- Top-level preservation of `LTL` Sahlqvist formulas under `τ`. -/
theorem isSahlqvist_translate {φ : LTL Atom} (h : φ.IsSahlqvist) :
    (translate φ).IsSahlqvist := by
  rw [translate_eq]
  exact isSahlqvist_translateAt (.var 0) h

end LTL

/-- **Section 4.1 Reduction Lemma** (`main.tex:580–582`):
if every `LTL'` Sahlqvist formula locally corresponds to a first-order formula over `pathLang`,
then every `LTL` Sahlqvist formula locally corresponds to a first-order formula over `pathLang`. -/
theorem ltl_correspondence_of_ltlPrime_correspondence {Atom : Type u}
    (hPrime : ∀ (ψ : LTLPrime Atom 1), ψ.IsSahlqvist →
      ∃ χ : pathLang.Formula (Fin 1), LocallyCorrespondsFO.{u, v} ψ (.var 0) χ)
    (φ : LTL Atom) (hφ : φ.IsSahlqvist) :
    ∃ χ : pathLang.Formula (Fin 1), LTLLocallyCorrespondsFO.{u, v} φ χ := by
  rcases hPrime φ.translate (LTL.isSahlqvist_translate hφ) with ⟨χ, hχ⟩
  refine ⟨χ, (ltlLocallyCorrespondsFO_iff φ χ).2 fun {State} T w => ?_⟩
  rw [← (locallyCorrespondsFO_iff φ.translate (.var 0) χ).1 hχ T (![w])]
  exact forall_congr' fun h => (LTL.sat_translate_iff T h w φ).symm

end Papers.arxiv_2206_05973
