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

public import CslibFrontier.Logics.SecondOrder.Basic
public import Papers.arxiv_2206_05973.Defs

/-!
# Standard Translation and Local Correspondence

This module formalizes Section 2.3 of Rui Li and Francesco Belardinelli,
*A Sahlqvist-style Correspondence Theorem for Linear-time Temporal Logic* (`arXiv:2206.05973`):

* Conversion helpers (`shiftBoundToFree`, `toFormula`, `exsM`) between Mathlib's
  `FirstOrder.Language.BoundedFormula` and `FirstOrder.Language.Formula`.
* The first-order standard translation `ST_w(φ)` for `LTL'` (,
  `main.tex:355–367`) and for `LTL` (`main.tex:407–410`), together with semantic adequacy.
* The second-order standard translation `∀ Q₁ … ∀ Qₖ ST_w(φ)` expressed in
  `Cslib.Logic.SO.Formula`, local correspondence (`main.tex:381–387`), and the local
  correspondence lemma (`main.tex:392–399`) for both finite and arbitrary atom types.
* A counterexample (`stateLifted_correspondence_counterexample`) witnessing that the local
  correspondence lemma requires path-based assignments `h : Prop → Set (Path T)` (Definition
  Assignment, `main.tex:274–283`) rather than state-lifted assignments `h : Prop → Set S`
  (`main.tex:242–243`).
-/

public section

namespace Papers.arxiv_2206_05973

universe u v

open FirstOrder Language

/-! ### BoundedFormula Conversion Helpers -/

section FormulaHelpers

variable {L : Language}

/-- Move the first `n` bound variables of `L.BoundedFormula Empty (n + k)` into the free-variable
slot `Fin n`. -/
def shiftBoundToFree : {n k : ℕ} → L.BoundedFormula Empty (n + k) → L.BoundedFormula (Fin n) k
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ =>
      .equal
        (t₁.relabel (Sum.elim Empty.elim finSumFinEquiv.symm))
        (t₂.relabel (Sum.elim Empty.elim finSumFinEquiv.symm))
  | _, _, .rel R ts =>
      .rel R (fun i => (ts i).relabel (Sum.elim Empty.elim finSumFinEquiv.symm))
  | _, _, .imp φ ψ => .imp (shiftBoundToFree φ) (shiftBoundToFree ψ)
  | _, _, .all φ => .all (shiftBoundToFree φ)

private theorem elim_comp_finSumFinEquiv_symm {M : Type*} {n k : ℕ}
    (xs : Fin n → M) (ys : Fin k → M) :
    Sum.elim xs ys ∘ finSumFinEquiv.symm = Fin.append xs ys := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

private theorem snoc_append {M : Type*} {n k : ℕ} (xs : Fin n → M) (ys : Fin k → M) (a : M) :
    Fin.snoc (Fin.append xs ys) a = Fin.append xs (Fin.snoc ys a) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hlast : Fin.last (n.add k) = Fin.natAdd n (Fin.last k) := by
      ext
      simp [Nat.add_eq]
    rw [Fin.snoc_last, hlast, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun p => ?_) (fun q => ?_) j
    · have hcast : (Fin.castAdd k p).castSucc = Fin.castAdd (k + 1) p := by
        ext
        simp
      rw [hcast, Fin.append_left, Fin.append_left]
    · have hnat : (Fin.natAdd n q).castSucc = Fin.natAdd n q.castSucc := by
        ext
        simp
      rw [hnat, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private theorem realize_relabel_shiftTerm {M : Type*} [L.Structure M] {n k : ℕ}
    (t : L.Term (Empty ⊕ Fin (n + k))) (xs : Fin n → M) (ys : Fin k → M) :
    (t.relabel (Sum.elim Empty.elim finSumFinEquiv.symm)).realize (Sum.elim xs ys) =
      t.realize (Sum.elim Empty.elim (Fin.append xs ys)) := by
  rw [Term.realize_relabel]
  congr 1
  funext v
  cases v with
  | inl e => exact Empty.elim e
  | inr i =>
      simpa using congrFun (elim_comp_finSumFinEquiv_symm xs ys) i

/-- Realization of `shiftBoundToFree` matches realization under `Fin.append`. -/
theorem realize_shiftBoundToFree {M : Type*} [L.Structure M] {n : ℕ} :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty (n + k)) (xs : Fin n → M) (ys : Fin k → M),
      (shiftBoundToFree φ).Realize xs ys ↔ φ.Realize Empty.elim (Fin.append xs ys)
  | _, .falsum, _, _ => by
      simp [shiftBoundToFree, BoundedFormula.Realize]
  | _, .equal t₁ t₂, xs, ys => by
      simp only [shiftBoundToFree, BoundedFormula.Realize, realize_relabel_shiftTerm]
  | _, .rel R ts, xs, ys => by
      simp only [shiftBoundToFree, BoundedFormula.Realize, realize_relabel_shiftTerm]
  | _, .imp φ ψ, xs, ys => by
      simp only [shiftBoundToFree, BoundedFormula.realize_imp,
        realize_shiftBoundToFree φ, realize_shiftBoundToFree ψ]
  | k, .all φ, xs, ys => by
      simp only [shiftBoundToFree, BoundedFormula.realize_all]
      refine forall_congr' fun a => ?_
      rw [realize_shiftBoundToFree (k := k + 1) φ xs (Fin.snoc ys a), snoc_append]

/-- Convert a bounded formula with `n` bound variables and no free variables into an
`L.Formula (Fin n)` with `n` free variables. -/
def toFormula {n : ℕ} (φ : L.BoundedFormula Empty n) : L.Formula (Fin n) :=
  shiftBoundToFree (k := 0) φ

/-- Realization of `toFormula φ` agrees with realization of `φ`. -/
theorem realize_toFormula {M : Type*} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula Empty n) (xs : Fin n → M) :
    (toFormula φ).Realize xs ↔ φ.Realize Empty.elim xs := by
  rw [Formula.Realize, toFormula, realize_shiftBoundToFree]
  have happ : Fin.append xs (default : Fin 0 → M) = xs := by
    funext i
    have hi : i = Fin.castAdd 0 i := by ext; simp
    conv_lhs => rw [hi]
    rw [Fin.append_left]
  rw [happ]

/-- Existentially bind the last `m` bound variables of `L.BoundedFormula Empty (n + m)`. -/
def exsM {n : ℕ} : (m : ℕ) → L.BoundedFormula Empty (n + m) → L.BoundedFormula Empty n
  | 0, φ => φ
  | m + 1, φ => exsM m φ.ex

/-- Realization of `exsM m φ` is existential quantification over `ys : Fin m → M`. -/
theorem realize_exsM {M : Type*} [L.Structure M] {n : ℕ} :
    ∀ (m : ℕ) (φ : L.BoundedFormula Empty (n + m)) (xs : Fin n → M),
      (exsM m φ).Realize Empty.elim xs ↔
        ∃ ys : Fin m → M, φ.Realize Empty.elim (Fin.append xs ys)
  | 0, φ, xs => by
      simp only [exsM]
      constructor
      · intro h
        refine ⟨Fin.elim0, ?_⟩
        have happ : Fin.append xs (Fin.elim0 : Fin 0 → M) = xs := by
          funext i
          have hi : i = Fin.castAdd 0 i := by ext; simp
          conv_lhs => rw [hi]
          rw [Fin.append_left]
        simpa [happ] using h
      · rintro ⟨ys, h⟩
        have happ : Fin.append xs ys = xs := by
          funext i
          have hi : i = Fin.castAdd 0 i := by ext; simp
          conv_lhs => rw [hi]
          rw [Fin.append_left]
        simpa [happ] using h
  | m + 1, φ, xs => by
      simp only [exsM]
      rw [realize_exsM m φ.ex xs]
      constructor
      · rintro ⟨ys, h⟩
        rw [BoundedFormula.realize_ex] at h
        rcases h with ⟨a, ha⟩
        refine ⟨Fin.snoc ys a, ?_⟩
        rwa [← snoc_append]
      · rintro ⟨zs, hzs⟩
        refine ⟨Fin.init zs, ?_⟩
        rw [BoundedFormula.realize_ex]
        refine ⟨zs (Fin.last m), ?_⟩
        rw [snoc_append, Fin.snoc_init_self]
        exact hzs

end FormulaHelpers

/-! ### Standard Translation of LTL' and LTL (Definition `sttranslation`, `main.tex:355–367`) -/

section StandardTranslation

variable {Atom : Type u} {State : Type v}

/-- Atomic unary predicate `Q_q(t)` in `modelLang Atom`. -/
def atomPred {n : ℕ} (q : Atom) (t : pathLang.Term (Fin n)) :
    (modelLang Atom).BoundedFormula Empty n :=
  Relations.boundedFormula₁ (L := modelLang Atom) (modelAtomRel q) (PathTerm.toModel t)

/-- Subpath relation `t₁ ≤ t₂` in `modelLang Atom`. -/
def leModel {n : ℕ} (t₁ t₂ : pathLang.Term (Fin n)) :
    (modelLang Atom).BoundedFormula Empty n :=
  LHom.sumInl.onBoundedFormula (PathTerm.leFO (PathTerm.toFO t₁) (PathTerm.toFO t₂))

/-- Strict subpath relation `t₁ < t₂` in `modelLang Atom`. -/
def ltModel {n : ℕ} (t₁ t₂ : pathLang.Term (Fin n)) :
    (modelLang Atom).BoundedFormula Empty n :=
  LHom.sumInl.onBoundedFormula (PathTerm.ltFO (PathTerm.toFO t₁) (PathTerm.toFO t₂))

@[simp]
theorem realize_atomPred (T : TransitionSystem State) (h : Atom → Set (Path T))
    {n : ℕ} (q : Atom) (t : pathLang.Term (Fin n)) (xs : Fin n → Path T) :
    let _ := modelLangStructure h
    (atomPred q t).Realize Empty.elim xs ↔ t.realize xs ∈ h q := by
  let _ : (atomLang Atom).Structure (Path T) := atomLangStructure h
  change (Relations.boundedFormula₁ (L := modelLang Atom) (modelAtomRel q)
    (PathTerm.toModel t)).Realize Empty.elim xs ↔ t.realize xs ∈ h q
  rw [BoundedFormula.realize_rel₁]
  have hrel := modelLang_relMap_atom h q
    ![(PathTerm.toModel (Atom := Atom) t).realize (Sum.elim Empty.elim xs)]
  have hterm := PathTerm.realize_toModel h t xs
  rw [hrel]
  simp [hterm]

@[simp]
theorem realize_leModel (T : TransitionSystem State) (h : Atom → Set (Path T))
    {n : ℕ} (t₁ t₂ : pathLang.Term (Fin n)) (xs : Fin n → Path T) :
    let _ := modelLangStructure h
    (leModel (Atom := Atom) t₁ t₂).Realize Empty.elim xs ↔
      (t₁.realize xs).Le (t₂.realize xs) := by
  let _ : (atomLang Atom).Structure (Path T) := atomLangStructure h
  simp [leModel]

@[simp]
theorem realize_ltModel (T : TransitionSystem State) (h : Atom → Set (Path T))
    {n : ℕ} (t₁ t₂ : pathLang.Term (Fin n)) (xs : Fin n → Path T) :
    let _ := modelLangStructure h
    (ltModel (Atom := Atom) t₁ t₂).Realize Empty.elim xs ↔
      (t₁.realize xs).Lt (t₂.realize xs) := by
  let _ : (atomLang Atom).Structure (Path T) := atomLangStructure h
  simp [ltModel]

/-- **Definition (Standard Translation)** (, `main.tex:355–367`):
the first-order standard translation `ST_t(φ)` of an `LTL'` formula `φ` evaluated at path term `t`,
as a Mathlib `BoundedFormula` over `modelLang Atom`. -/
def LTLPrime.standardTranslation :
    {n : ℕ} → pathLang.Term (Fin n) → LTLPrime Atom n → (modelLang Atom).BoundedFormula Empty n
  | _, t, .atom q => atomPred q t
  | _, _, .bot => ⊥
  | _, _, .top => ⊤
  | _, t, .neg φ => (LTLPrime.standardTranslation t φ).not
  | _, t, .and φ ψ => LTLPrime.standardTranslation t φ ⊓ LTLPrime.standardTranslation t ψ
  | _, t, .or φ ψ => LTLPrime.standardTranslation t φ ⊔ LTLPrime.standardTranslation t ψ
  | n, t, .always φ =>
      ((leModel (PathTerm.weaken t) (.var (Fin.last n))).imp
        (LTLPrime.standardTranslation (.var (Fin.last n)) φ)).all
  | n, t, .eventually φ =>
      (leModel (PathTerm.weaken t) (.var (Fin.last n)) ⊓
        LTLPrime.standardTranslation (.var (Fin.last n)) φ).ex
  | n, _, .boundedAlways s s' φ =>
      (((leModel (PathTerm.weaken s) (.var (Fin.last n)) ⊓
          ltModel (.var (Fin.last n)) (PathTerm.weaken s')).imp
        (LTLPrime.standardTranslation (.var (Fin.last n)) φ))).all
  | _, t, .next φ => LTLPrime.standardTranslation (PathTerm.succ t) φ

/-- Standard translation of `LTL'` packaged as a Mathlib `Formula (Fin n)`. -/
def LTLPrime.standardTranslationFormula {n : ℕ} (t : pathLang.Term (Fin n))
    (φ : LTLPrime Atom n) : (modelLang Atom).Formula (Fin n) :=
  toFormula (φ.standardTranslation t)

/-- Semantic adequacy of the first-order standard translation `ST_t(φ)` for `LTL'`. -/
theorem LTLPrime.realize_standardTranslation (T : TransitionSystem State)
    (h : Atom → Set (Path T)) {n : ℕ} (t : pathLang.Term (Fin n))
    (xs : Fin n → Path T) (φ : LTLPrime Atom n) :
    let _ := modelLangStructure h
    (φ.standardTranslation t).Realize Empty.elim xs ↔
      LTLPrime.Sat T h xs (t.realize xs) φ := by
  let _ : (atomLang Atom).Structure (Path T) := atomLangStructure h
  induction φ with
  | atom q =>
      simp [LTLPrime.standardTranslation]
  | bot =>
      simp [LTLPrime.standardTranslation]
  | top =>
      simp [LTLPrime.standardTranslation]
  | neg φ ih =>
      simp only [LTLPrime.standardTranslation, BoundedFormula.realize_not, LTLPrime.sat_neg]
      exact not_congr (ih t xs)
  | and φ ψ ihφ ihψ =>
      simp only [LTLPrime.standardTranslation, BoundedFormula.realize_inf, LTLPrime.sat_and_iff]
      exact and_congr (ihφ t xs) (ihψ t xs)
  | or φ ψ ihφ ihψ =>
      simp only [LTLPrime.standardTranslation, BoundedFormula.realize_sup, LTLPrime.sat_or_iff]
      exact or_congr (ihφ t xs) (ihψ t xs)
  | always φ ih =>
      simp only [LTLPrime.standardTranslation, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, realize_leModel, PathTerm.realize_weaken, Term.realize_var,
        Fin.snoc_last, LTLPrime.sat_always_iff]
      refine forall_congr' fun v => imp_congr_right fun _ => ?_
      simpa using ih (.var (Fin.last _)) (Fin.snoc xs v)
  | eventually φ ih =>
      simp only [LTLPrime.standardTranslation, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, realize_leModel, PathTerm.realize_weaken, Term.realize_var,
        Fin.snoc_last, LTLPrime.sat_eventually_iff]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      simpa using ih (.var (Fin.last _)) (Fin.snoc xs x)
  | boundedAlways s s' φ ih =>
      simp only [LTLPrime.standardTranslation, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_leModel, realize_ltModel,
        PathTerm.realize_weaken, Term.realize_var, Fin.snoc_last, LTLPrime.sat_boundedAlways_iff]
      refine forall_congr' fun u => ?_
      rw [and_imp]
      refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
      simpa using ih (.var (Fin.last _)) (Fin.snoc xs u)
  | next φ ih =>
      simp only [LTLPrime.standardTranslation, LTLPrime.sat_next]
      simpa [PathTerm.realize_succ] using ih (PathTerm.succ t) xs

/-- Semantic adequacy of `LTLPrime.standardTranslationFormula`. -/
theorem LTLPrime.realize_standardTranslationFormula (T : TransitionSystem State)
    (h : Atom → Set (Path T)) {n : ℕ} (t : pathLang.Term (Fin n))
    (xs : Fin n → Path T) (φ : LTLPrime Atom n) :
    let _ := modelLangStructure h
    (φ.standardTranslationFormula t).Realize xs ↔
      LTLPrime.Sat T h xs (t.realize xs) φ := by
  let _ : (atomLang Atom).Structure (Path T) := atomLangStructure h
  change (toFormula (φ.standardTranslation t)).Realize xs ↔
    LTLPrime.Sat T h xs (t.realize xs) φ
  rw [realize_toFormula]
  exact LTLPrime.realize_standardTranslation T h t xs φ

/-- Direct first-order standard translation of `LTL` at term `t` (with the `U` clause of
`main.tex:407–410`, correcting the paper's swap typo on line 409). -/
def LTL.standardTranslationAt :
    {n : ℕ} → pathLang.Term (Fin n) → LTL Atom → (modelLang Atom).BoundedFormula Empty n
  | _, t, .atom q => atomPred q t
  | _, _, .bot => ⊥
  | _, _, .top => ⊤
  | _, t, .neg φ => (LTL.standardTranslationAt t φ).not
  | _, t, .and φ ψ => LTL.standardTranslationAt t φ ⊓ LTL.standardTranslationAt t ψ
  | _, t, .or φ ψ => LTL.standardTranslationAt t φ ⊔ LTL.standardTranslationAt t ψ
  | n, t, .always φ =>
      ((leModel (PathTerm.weaken t) (.var (Fin.last n))).imp
        (LTL.standardTranslationAt (.var (Fin.last n)) φ)).all
  | n, t, .eventually φ =>
      (leModel (PathTerm.weaken t) (.var (Fin.last n)) ⊓
        LTL.standardTranslationAt (.var (Fin.last n)) φ).ex
  | _, t, .next φ => LTL.standardTranslationAt (PathTerm.succ t) φ
  | n, t, .untilOp φ ψ =>
      (leModel (PathTerm.weaken t) (.var (Fin.last n)) ⊓
        (LTL.standardTranslationAt (.var (Fin.last n)) ψ ⊓
          (((leModel (PathTerm.weaken (PathTerm.weaken t)) (.var (Fin.last (n + 1))) ⊓
              ltModel (.var (Fin.last (n + 1))) (.var (Fin.castSucc (Fin.last n)))).imp
            (LTL.standardTranslationAt (.var (Fin.last (n + 1))) φ))).all)).ex

/-- First-order standard translation of an `LTL` formula at root path variable `0`. -/
def LTL.standardTranslation (φ : LTL Atom) : (modelLang Atom).Formula (Fin 1) :=
  toFormula (LTL.standardTranslationAt (.var 0) φ)

/-- Semantic adequacy of `LTL.standardTranslationAt`. -/
theorem LTL.realize_standardTranslationAt (T : TransitionSystem State)
    (h : Atom → Set (Path T)) {n : ℕ} (t : pathLang.Term (Fin n))
    (xs : Fin n → Path T) (φ : LTL Atom) :
    let _ := modelLangStructure h
    (LTL.standardTranslationAt t φ).Realize Empty.elim xs ↔
      LTL.Sat T h (t.realize xs) φ := by
  let _ : (atomLang Atom).Structure (Path T) := atomLangStructure h
  induction φ generalizing n with
  | atom q => simp [LTL.standardTranslationAt]
  | bot => simp [LTL.standardTranslationAt]
  | top => simp [LTL.standardTranslationAt]
  | neg φ ih =>
      simp only [LTL.standardTranslationAt, BoundedFormula.realize_not, LTL.sat_neg]
      exact not_congr (ih t xs)
  | and φ ψ ihφ ihψ =>
      simp only [LTL.standardTranslationAt, BoundedFormula.realize_inf, LTL.sat_and_iff]
      exact and_congr (ihφ t xs) (ihψ t xs)
  | or φ ψ ihφ ihψ =>
      simp only [LTL.standardTranslationAt, BoundedFormula.realize_sup, LTL.sat_or_iff]
      exact or_congr (ihφ t xs) (ihψ t xs)
  | always φ ih =>
      simp only [LTL.standardTranslationAt, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, realize_leModel, PathTerm.realize_weaken, Term.realize_var,
        Fin.snoc_last, LTL.sat_always_iff]
      refine forall_congr' fun v => imp_congr_right fun _ => ?_
      simpa using ih (.var (Fin.last n)) (Fin.snoc xs v)
  | eventually φ ih =>
      simp only [LTL.standardTranslationAt, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, realize_leModel, PathTerm.realize_weaken, Term.realize_var,
        Fin.snoc_last, LTL.sat_eventually_iff]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      simpa using ih (.var (Fin.last n)) (Fin.snoc xs x)
  | next φ ih =>
      simp only [LTL.standardTranslationAt, LTL.sat_next]
      simpa [PathTerm.realize_succ] using ih (PathTerm.succ t) xs
  | untilOp φ ψ ihφ ihψ =>
      simp only [LTL.standardTranslationAt, BoundedFormula.realize_ex,
        BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        realize_leModel, realize_ltModel, PathTerm.realize_weaken, Term.realize_var,
        Fin.snoc_last, Fin.snoc_castSucc, LTL.sat_untilOp_iff]
      refine exists_congr fun u => and_congr_right fun _ => and_congr ?_ ?_
      · simpa using ihψ (.var (Fin.last n)) (Fin.snoc xs u)
      · refine forall_congr' fun v => ?_
        rw [and_imp]
        refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
        simpa using ihφ (.var (Fin.last (n + 1))) (Fin.snoc (Fin.snoc xs u) v)

/-- Semantic adequacy of `LTL.standardTranslation`. -/
theorem LTL.realize_standardTranslation (T : TransitionSystem State)
    (h : Atom → Set (Path T)) (w : Path T) (φ : LTL Atom) :
    let _ := modelLangStructure h
    φ.standardTranslation.Realize ![w] ↔ LTL.Sat T h w φ := by
  let _ : (atomLang Atom).Structure (Path T) := atomLangStructure h
  change (toFormula (LTL.standardTranslationAt (.var 0) φ)).Realize ![w] ↔ LTL.Sat T h w φ
  rw [realize_toFormula]
  simpa using LTL.realize_standardTranslationAt T h (.var (0 : Fin 1)) ![w] φ

end StandardTranslation

/-! ### Second-Order Standard Translation and Local Correspondence (`main.tex:369–399`) -/

section Correspondence

/-- Second-order standard translation `∀ Q₁ … ∀ Qₖ ST_t(φ)` in `Cslib.Logic.SO.Formula`
(`main.tex:369–379`) for a finite type of atoms `Atom`. -/
def LTLPrime.secondOrderStandardTranslation {Atom : Type} [Finite Atom] {n : ℕ}
    (t : pathLang.Term (Fin n)) (φ : LTLPrime Atom n) :
    Cslib.Logic.SO.Formula Empty pathLang n :=
  .allRel inferInstance (fun _ : Atom ↦ 1)
    (.ofFirstOrder ((modelLangEquivESO Atom).toLHom.onBoundedFormula (φ.standardTranslation t)))

/-- **Definition (Correspondence — second-order)** (`main.tex:381–387`): an `LTL'` formula `φ`
locally corresponds at term `t` to a second-order formula `ψ` over `pathLang` when for every
transition system `T` and path context `xs`, `φ` holds under all path assignments iff `ψ` holds. -/
def LocallyCorrespondsSO {Atom : Type u} {n : ℕ} (φ : LTLPrime Atom n)
    (t : pathLang.Term (Fin n)) (ψ : Cslib.Logic.SO.Formula Empty pathLang n) : Prop :=
  ∀ {State : Type v} (T : TransitionSystem State) (xs : Fin n → Path T),
    (∀ h : Atom → Set (Path T), LTLPrime.Sat T h xs (t.realize xs) φ) ↔
      ψ.Realize Empty.elim xs

/-- **Definition (Correspondence — first-order, `LTL'`)** (`main.tex:381–387`, `main.tex:679–681`):
an `LTL'` formula `φ` locally corresponds at term `t` to a first-order formula
`ψ : pathLang.Formula (Fin n)` when `φ` holds under all path assignments iff `ψ` holds. -/
def LocallyCorrespondsFO {Atom : Type u} {n : ℕ} (φ : LTLPrime Atom n)
    (t : pathLang.Term (Fin n)) (ψ : pathLang.Formula (Fin n)) : Prop :=
  ∀ {State : Type v} (T : TransitionSystem State) (xs : Fin n → Path T),
    (∀ h : Atom → Set (Path T), LTLPrime.Sat T h xs (t.realize xs) φ) ↔
      ψ.Realize xs

/-- Local correspondence of an `LTL` formula `φ` to a first-order formula
`ψ : pathLang.Formula (Fin 1)` over path frames (`main.tex:407–410`, `main.tex:580–582`). -/
def LTLLocallyCorrespondsFO {Atom : Type u} (φ : LTL Atom)
    (ψ : pathLang.Formula (Fin 1)) : Prop :=
  ∀ {State : Type v} (T : TransitionSystem State) (w : Path T),
    (∀ h : Atom → Set (Path T), LTL.Sat T h w φ) ↔ ψ.Realize ![w]

/-- Characterization of `LocallyCorrespondsSO`. -/
theorem locallyCorrespondsSO_iff {Atom : Type u} {n : ℕ} (φ : LTLPrime Atom n)
    (t : pathLang.Term (Fin n)) (ψ : Cslib.Logic.SO.Formula Empty pathLang n) :
    LocallyCorrespondsSO.{u, v} φ t ψ ↔
      ∀ {State : Type v} (T : TransitionSystem State) (xs : Fin n → Path T),
        (∀ h : Atom → Set (Path T), LTLPrime.Sat T h xs (t.realize xs) φ) ↔
          ψ.Realize Empty.elim xs := by rfl

/-- Characterization of `LocallyCorrespondsFO`. -/
theorem locallyCorrespondsFO_iff {Atom : Type u} {n : ℕ} (φ : LTLPrime Atom n)
    (t : pathLang.Term (Fin n)) (ψ : pathLang.Formula (Fin n)) :
    LocallyCorrespondsFO.{u, v} φ t ψ ↔
      ∀ {State : Type v} (T : TransitionSystem State) (xs : Fin n → Path T),
        (∀ h : Atom → Set (Path T), LTLPrime.Sat T h xs (t.realize xs) φ) ↔
          ψ.Realize xs := by rfl

/-- Characterization of `LTLLocallyCorrespondsFO`. -/
theorem ltlLocallyCorrespondsFO_iff {Atom : Type u} (φ : LTL Atom)
    (ψ : pathLang.Formula (Fin 1)) :
    LTLLocallyCorrespondsFO.{u, v} φ ψ ↔
      ∀ {State : Type v} (T : TransitionSystem State) (w : Path T),
        (∀ h : Atom → Set (Path T), LTL.Sat T h w φ) ↔ ψ.Realize ![w] := by rfl

/-- First-order local correspondence embeds into second-order local correspondence via
`Cslib.Logic.SO.BoundedFormula.ofFirstOrder`. -/
theorem locallyCorrespondsSO_of_locallyCorrespondsFO {Atom : Type u} {n : ℕ}
    {φ : LTLPrime Atom n} {t : pathLang.Term (Fin n)} {ψ : pathLang.Formula (Fin n)}
    (h : LocallyCorrespondsFO.{u, v} φ t ψ) :
    LocallyCorrespondsSO.{u, v} φ t
      (.ofFirstOrder (BoundedFormula.relabel Sum.inr ψ)) := by
  intro State T xs
  rw [h T xs]
  change ψ.Realize xs ↔ (BoundedFormula.relabel Sum.inr ψ).Realize Empty.elim xs
  exact (Formula.realize_relabel_sumInr ψ).symm

private theorem isExpansionOn_modelLangEquivESO {State : Type v} (T : TransitionSystem State)
    {Atom : Type} (R : ∀ _ : Atom, Set (Fin 1 → Path T)) :
    @LHom.IsExpansionOn _ _ (modelLangEquivESO Atom).toLHom (Path T)
      (modelLangStructure (fun q => { w : Path T | ![w] ∈ R q }))
      (@sumStructure _ _ (Path T) _ (Cslib.Logic.ESO.varLanguage.structure R)) := by
  let _ : (atomLang Atom).Structure (Path T) :=
    atomLangStructure (fun q => { w : Path T | ![w] ∈ R q })
  let _ : (Cslib.Logic.ESO.varLanguage (fun _ : Atom ↦ 1)).Structure (Path T) :=
    Cslib.Logic.ESO.varLanguage.structure R
  refine
    { map_onFunction := fun {k} f xs => ?_
      map_onRelation := fun {k} r xs => ?_ }
  · cases f with
    | inl f => rfl
    | inr f => exact PEmpty.elim f
  · cases r with
    | inl r => rfl
    | inr r =>
        match k, r with
        | 0, r => exact PEmpty.elim r
        | 1, q =>
            apply propext
            change (xs ∘ Fin.cast rfl ∈ R q) ↔ (xs 0 ∈ { w : Path T | ![w] ∈ R q })
            have hxs : xs = ![xs 0] := by
              funext i
              have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
              subst hi
              rfl
            conv_lhs => rw [hxs]
            simp
        | _ + 2, r => exact PEmpty.elim r

/-- **Lemma (Second-Order Local Correspondence)** (`main.tex:392–399`): every `LTL'` formula `φ`
over a finite set of atoms locally corresponds to its second-order standard translation
`∀ Q₁ … ∀ Qₖ ST_t(φ)` at every path term `t`. -/
theorem LTLPrime.locallyCorrespondsSO_secondOrderStandardTranslation
    {Atom : Type} [Finite Atom] {n : ℕ} (φ : LTLPrime Atom n) (t : pathLang.Term (Fin n)) :
    LocallyCorrespondsSO.{0, v} φ t (φ.secondOrderStandardTranslation t) := by
  intro State T xs
  simp only [LTLPrime.secondOrderStandardTranslation, Cslib.Logic.SO.BoundedFormula.Realize]
  constructor
  · intro hall R
    have hexp := isExpansionOn_modelLangEquivESO T R
    let _ : (Cslib.Logic.ESO.varLanguage (fun _ : Atom ↦ 1)).Structure (Path T) :=
      Cslib.Logic.ESO.varLanguage.structure R
    have hreal := @LHom.realize_onBoundedFormula _ _ (Path T)
      (modelLangStructure (fun q => { w : Path T | ![w] ∈ R q })) _ _
      (modelLangEquivESO Atom).toLHom hexp n (φ.standardTranslation t) Empty.elim xs
    rw [hreal]
    exact (LTLPrime.realize_standardTranslation T
      (fun q => { w : Path T | ![w] ∈ R q }) t xs φ).2 (hall _)
  · intro hall h
    let R : ∀ _ : Atom, Set (Fin 1 → Path T) := fun q => { v | v 0 ∈ h q }
    have hR := hall R
    have hexp := isExpansionOn_modelLangEquivESO T R
    let _ : (Cslib.Logic.ESO.varLanguage (fun _ : Atom ↦ 1)).Structure (Path T) :=
      Cslib.Logic.ESO.varLanguage.structure R
    have hreal := @LHom.realize_onBoundedFormula _ _ (Path T)
      (modelLangStructure (fun q => { w : Path T | ![w] ∈ R q })) _ _
      (modelLangEquivESO Atom).toLHom hexp n (φ.standardTranslation t) Empty.elim xs
    rw [hreal] at hR
    have hEq : (fun q => { w : Path T | ![w] ∈ R q }) = h := by
      funext q
      ext w
      simp [R]
    rw [hEq] at hR
    exact (LTLPrime.realize_standardTranslation T h t xs φ).1 hR

/-- The finite list of atoms syntactically occurring in an `LTL'` formula. -/
def LTLPrime.atoms {Atom : Type u} : {n : ℕ} → LTLPrime Atom n → List Atom
  | _, .atom q => [q]
  | _, .bot => []
  | _, .top => []
  | _, .neg φ => φ.atoms
  | _, .and φ ψ => φ.atoms ++ ψ.atoms
  | _, .or φ ψ => φ.atoms ++ ψ.atoms
  | _, .always φ => φ.atoms
  | _, .eventually φ => φ.atoms
  | _, .boundedAlways _ _ φ => φ.atoms
  | _, .next φ => φ.atoms

@[simp]
theorem LTLPrime.atoms_atom {Atom : Type u} {n : ℕ} (q : Atom) :
    (LTLPrime.atom q : LTLPrime Atom n).atoms = [q] := by rfl

@[simp]
theorem LTLPrime.atoms_bot {Atom : Type u} {n : ℕ} :
    (LTLPrime.bot : LTLPrime Atom n).atoms = [] := by rfl

@[simp]
theorem LTLPrime.atoms_top {Atom : Type u} {n : ℕ} :
    (LTLPrime.top : LTLPrime Atom n).atoms = [] := by rfl

@[simp]
theorem LTLPrime.atoms_neg {Atom : Type u} {n : ℕ} (φ : LTLPrime Atom n) :
    (LTLPrime.neg φ).atoms = φ.atoms := by rfl

@[simp]
theorem LTLPrime.atoms_and {Atom : Type u} {n : ℕ} (φ ψ : LTLPrime Atom n) :
    (LTLPrime.and φ ψ).atoms = φ.atoms ++ ψ.atoms := by rfl

@[simp]
theorem LTLPrime.atoms_or {Atom : Type u} {n : ℕ} (φ ψ : LTLPrime Atom n) :
    (LTLPrime.or φ ψ).atoms = φ.atoms ++ ψ.atoms := by rfl

@[simp]
theorem LTLPrime.atoms_always {Atom : Type u} {n : ℕ} (φ : LTLPrime Atom (n + 1)) :
    (LTLPrime.always φ).atoms = φ.atoms := by rfl

@[simp]
theorem LTLPrime.atoms_eventually {Atom : Type u} {n : ℕ} (φ : LTLPrime Atom (n + 1)) :
    (LTLPrime.eventually φ).atoms = φ.atoms := by rfl

@[simp]
theorem LTLPrime.atoms_boundedAlways {Atom : Type u} {n : ℕ}
    (s s' : pathLang.Term (Fin n)) (φ : LTLPrime Atom (n + 1)) :
    (LTLPrime.boundedAlways s s' φ).atoms = φ.atoms := by rfl

@[simp]
theorem LTLPrime.atoms_next {Atom : Type u} {n : ℕ} (φ : LTLPrime Atom n) :
    (LTLPrime.next φ).atoms = φ.atoms := by rfl

/-- Satisfaction of an `LTL'` formula depends only on the values of `h` on `φ.atoms`. -/
theorem LTLPrime.sat_congr_atoms {Atom : Type u} {State : Type v}
    (T : TransitionSystem State) {h₁ h₂ : Atom → Set (Path T)}
    {n : ℕ} (xs : Fin n → Path T) (w : Path T) (φ : LTLPrime Atom n)
    (heq : ∀ q ∈ φ.atoms, h₁ q = h₂ q) :
    LTLPrime.Sat T h₁ xs w φ ↔ LTLPrime.Sat T h₂ xs w φ := by
  induction φ generalizing w with
  | atom q =>
      simp only [LTLPrime.sat_atom]
      rw [heq q (by simp [LTLPrime.atoms])]
  | bot => simp [LTLPrime.sat_bot]
  | top => simp [LTLPrime.sat_top]
  | neg φ ih =>
      simp only [LTLPrime.sat_neg]
      exact not_congr (ih xs w heq)
  | and φ ψ ihφ ihψ =>
      simp only [LTLPrime.sat_and_iff]
      exact and_congr
        (ihφ xs w fun q hq => heq q (by simp [LTLPrime.atoms, hq]))
        (ihψ xs w fun q hq => heq q (by simp [LTLPrime.atoms, hq]))
  | or φ ψ ihφ ihψ =>
      simp only [LTLPrime.sat_or_iff]
      exact or_congr
        (ihφ xs w fun q hq => heq q (by simp [LTLPrime.atoms, hq]))
        (ihψ xs w fun q hq => heq q (by simp [LTLPrime.atoms, hq]))
  | always φ ih =>
      simp only [LTLPrime.sat_always_iff]
      exact forall_congr' fun v => imp_congr_right fun _ => ih (Fin.snoc xs v) v heq
  | eventually φ ih =>
      simp only [LTLPrime.sat_eventually_iff]
      exact exists_congr fun x => and_congr_right fun _ => ih (Fin.snoc xs x) x heq
  | boundedAlways s s' φ ih =>
      simp only [LTLPrime.sat_boundedAlways_iff]
      exact forall_congr' fun u => imp_congr_right fun _ => imp_congr_right fun _ =>
        ih (Fin.snoc xs u) u heq
  | next φ ih =>
      simp only [LTLPrime.sat_next]
      exact ih xs w.tail heq

private def reindexByList {Atom : Type u} [DecidableEq Atom] (l : List Atom) :
    {n : ℕ} → (φ : LTLPrime Atom n) → (∀ q ∈ φ.atoms, q ∈ l) → LTLPrime (Fin l.length) n
  | _, .atom q, hq =>
      .atom ⟨l.idxOf q, List.idxOf_lt_length_iff.mpr (hq q (by simp [LTLPrime.atoms]))⟩
  | _, .bot, _ => .bot
  | _, .top, _ => .top
  | _, .neg φ, hq => .neg (reindexByList l φ hq)
  | _, .and φ ψ, hq =>
      .and
        (reindexByList l φ fun q h => hq q (by simp [LTLPrime.atoms, h]))
        (reindexByList l ψ fun q h => hq q (by simp [LTLPrime.atoms, h]))
  | _, .or φ ψ, hq =>
      .or
        (reindexByList l φ fun q h => hq q (by simp [LTLPrime.atoms, h]))
        (reindexByList l ψ fun q h => hq q (by simp [LTLPrime.atoms, h]))
  | _, .always φ, hq => .always (reindexByList l φ hq)
  | _, .eventually φ, hq => .eventually (reindexByList l φ hq)
  | _, .boundedAlways s s' φ, hq => .boundedAlways s s' (reindexByList l φ hq)
  | _, .next φ, hq => .next (reindexByList l φ hq)

private theorem mapAtom_reindexByList {Atom : Type u} [DecidableEq Atom] (l : List Atom)
    {n : ℕ} (φ : LTLPrime Atom n) (hq : ∀ q ∈ φ.atoms, q ∈ l) :
    LTLPrime.mapAtom (fun i : Fin l.length => l[i]) (reindexByList l φ hq) = φ := by
  induction φ with
  | atom q =>
      simp [reindexByList]
  | bot => simp [reindexByList]
  | top => simp [reindexByList]
  | neg φ ih =>
      rw [reindexByList, LTLPrime.mapAtom_neg, ih hq]
  | and φ ψ ihφ ihψ =>
      rw [reindexByList, LTLPrime.mapAtom_and,
        ihφ (fun q h => hq q (by simp [LTLPrime.atoms, h])),
        ihψ (fun q h => hq q (by simp [LTLPrime.atoms, h]))]
  | or φ ψ ihφ ihψ =>
      rw [reindexByList, LTLPrime.mapAtom_or,
        ihφ (fun q h => hq q (by simp [LTLPrime.atoms, h])),
        ihψ (fun q h => hq q (by simp [LTLPrime.atoms, h]))]
  | always φ ih =>
      rw [reindexByList, LTLPrime.mapAtom_always, ih hq]
  | eventually φ ih =>
      rw [reindexByList, LTLPrime.mapAtom_eventually, ih hq]
  | boundedAlways s s' φ ih =>
      rw [reindexByList, LTLPrime.mapAtom_boundedAlways, ih hq]
  | next φ ih =>
      rw [reindexByList, LTLPrime.mapAtom_next, ih hq]

/-- **Lemma (Second-Order Local Correspondence — arbitrary `Atom`)** (`main.tex:392–399`):
for an arbitrary (possibly infinite) atom type `Atom : Type u`, every `LTL'` formula `φ` mentions
finitely many atoms `q₁, …, qₖ` and locally corresponds to `∀ Q₁ … ∀ Qₖ ST_t(φ')` over `Fin k`. -/
theorem LTLPrime.exists_locallyCorrespondsSO_secondOrderStandardTranslation
    {Atom : Type u} {n : ℕ} (φ : LTLPrime Atom n) (t : pathLang.Term (Fin n)) :
    ∃ (k : ℕ) (φ' : LTLPrime (Fin k) n),
      LocallyCorrespondsSO.{u, v} φ t (φ'.secondOrderStandardTranslation t) := by
  classical
  let l : List Atom := φ.atoms.dedup
  have hmem : ∀ q ∈ φ.atoms, q ∈ l := fun q hq => List.mem_dedup.mpr hq
  let φ' : LTLPrime (Fin l.length) n := reindexByList l φ hmem
  refine ⟨l.length, φ', fun {State} T xs => ?_⟩
  rw [← LTLPrime.locallyCorrespondsSO_secondOrderStandardTranslation φ' t T xs]
  have hmap : LTLPrime.mapAtom (fun i : Fin l.length => l[i]) φ' = φ :=
    mapAtom_reindexByList l φ hmem
  constructor
  · intro hall h'
    let h : Atom → Set (Path T) := fun q =>
      if hq : q ∈ l then h' ⟨l.idxOf q, List.idxOf_lt_length_iff.mpr hq⟩ else ∅
    have hsat : LTLPrime.Sat T h xs (t.realize xs) φ := hall h
    rw [← hmap, LTLPrime.sat_mapAtom_iff] at hsat
    have hcomp : h ∘ (fun i : Fin l.length => l[i]) = h' := by
      funext i
      have hnodup : l.Nodup := List.nodup_dedup φ.atoms
      have hget : l[i] ∈ l := List.getElem_mem i.isLt
      simp only [Function.comp_apply, h, hget, ↓reduceDIte]
      have hidx : l.idxOf l[i] = i.val := List.Nodup.idxOf_getElem hnodup i.val i.isLt
      congr 1
      exact Fin.ext hidx
    rwa [hcomp] at hsat
  · intro hall h
    have hsat := hall (h ∘ fun i : Fin l.length => l[i])
    rw [← LTLPrime.sat_mapAtom_iff, hmap] at hsat
    exact hsat

/-! ### Counterexample: State-Lifted vs. Path-Based Assignments (`main.tex:242–243` vs `276`) -/

/-- Lift a state-based assignment `hS : Atom → Set State` to paths via the initial state
(`main.tex:242–243`). -/
def liftStateAssignment {Atom : Type u} {State : Type v} {T : TransitionSystem State}
    (hS : Atom → Set State) : Atom → Set (Path T) :=
  fun q => { w : Path T | w 0 ∈ hS q }

/-- A serial two-state transition system (`0 → 0`, `0 → 1`, `1 → 1`) separating state-lifted
assignments (`main.tex:242–243`) from path-based assignments (`main.tex:274–283`). -/
def twoStateBranchTS : TransitionSystem (Fin 2) where
  step a b := a = 0 ∨ b = 1

/-- `twoStateBranchTS` is serial. -/
theorem twoStateBranchTS_isSerial : twoStateBranchTS.IsSerial := by
  rw [TransitionSystem.isSerial_iff]
  intro _
  exact ⟨1, Or.inr rfl⟩

/-- The path `(0, 0, 1, 1, 1, …)` in `twoStateBranchTS`, which shares initial state `0` with its
distinct successor `(0, 1, 1, 1, …)`. -/
def doubleZeroTailOnePath : Path twoStateBranchTS where
  toSeq := ⟨fun i => if i ≤ 1 then 0 else 1⟩
  step_mem i := by
    change (if i ≤ 1 then (0 : Fin 2) else 1) = 0 ∨
      (if i + 1 ≤ 1 then (0 : Fin 2) else 1) = 1
    by_cases hi : i ≤ 1
    · left; simp [hi]
    · right
      have hi' : ¬ i + 1 ≤ 1 := by omega
      simp [hi']

/-- **Counterexample for state-lifted assignments (`main.tex:242–243` vs. `main.tex:392`)**:
The LTL formula `φ = ¬(q ∧ ¬ X q)` (i.e. `q → X q`) holds at `doubleZeroTailOnePath` under every
state-lifted assignment `hS : Unit → Set (Fin 2)` (because `w 0 = 0 = w.tail 0`), whereas its
second-order standard translation `∀ Q ⊆ Path T, ST_w(τ(φ))` is false at `w` (because
`w ≠ w.tail`, so `Q = {w}` refutes `Q(w) → Q(S(w))`). -/
theorem stateLifted_correspondence_counterexample :
    let φ : LTL Unit := .neg (.and (.atom ()) (.neg (.next (.atom ()))))
    twoStateBranchTS.IsSerial ∧
    (∀ hS : Unit → Set (Fin 2),
      LTL.Sat twoStateBranchTS (liftStateAssignment hS) doubleZeroTailOnePath φ) ∧
    ¬ (φ.translate.secondOrderStandardTranslation (.var 0)).Realize Empty.elim
        ![doubleZeroTailOnePath] := by
  refine ⟨twoStateBranchTS_isSerial, ?_, ?_⟩
  · intro hS
    rw [LTL.sat_neg, LTL.sat_and_iff, LTL.sat_atom, LTL.sat_neg, LTL.sat_next, LTL.sat_atom]
    rintro ⟨h1, h2⟩
    apply h2
    have h0 : doubleZeroTailOnePath 0 = doubleZeroTailOnePath.tail 0 := by
      rw [Path.tail_apply]
      rfl
    change doubleZeroTailOnePath.tail 0 ∈ hS ()
    rw [← h0]
    exact h1
  · intro hso
    have hall :
        ∀ h : Unit → Set (Path twoStateBranchTS),
          LTLPrime.Sat twoStateBranchTS h ![doubleZeroTailOnePath] doubleZeroTailOnePath
            (LTL.translate (.neg (.and (.atom ()) (.neg (.next (.atom ())))))) :=
      (LTLPrime.locallyCorrespondsSO_secondOrderStandardTranslation
        (LTL.translate (.neg (.and (.atom ()) (.neg (.next (.atom ())))))) (.var 0)
        twoStateBranchTS ![doubleZeroTailOnePath]).2 hso
    have hsat := hall (fun _ => {doubleZeroTailOnePath})
    rw [LTL.sat_translate_iff, LTL.sat_neg, LTL.sat_and_iff, LTL.sat_atom,
      LTL.sat_neg, LTL.sat_next, LTL.sat_atom] at hsat
    apply hsat
    refine ⟨rfl, ?_⟩
    intro heq
    have h1 : doubleZeroTailOnePath.tail 1 = doubleZeroTailOnePath 1 :=
      congrArg (fun p : Path twoStateBranchTS => p 1) heq
    rw [Path.tail_apply] at h1
    have hne : (1 : Fin 2) ≠ 0 := by decide
    exact hne h1

end Correspondence

end Papers.arxiv_2206_05973
