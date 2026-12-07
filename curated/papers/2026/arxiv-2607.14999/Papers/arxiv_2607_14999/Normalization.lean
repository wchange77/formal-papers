module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Dijkstra, Benedikt Ahrens,
   "Verification of a DPLL Transition System in Rocq", arXiv:2607.14999,
   https://arxiv.org/abs/2607.14999. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14999.Transition

/-!
# Normalization and Satisfiability Reflection

This module formalizes the four-step normalization procedure and satisfiability reflection theorem
from Section 3.2 (`main.tex:651-726`) of "Verification of a DPLL Transition System in Rocq"
(`arXiv:2607.14999`).

## Main definitions

* `Papers.arxiv_2607_14999.cTotalize`, `fTotalize`: totalization of a partial assignment over a
  formula.
* `Papers.arxiv_2607_14999.convertProp`: converting propagated annotations to decision
  annotations.
* `Papers.arxiv_2607_14999.bound`: restricting a partial assignment to atoms occurring in `f`.
* `Papers.arxiv_2607_14999.dedupe`: deduplicating a partial assignment (keeping the newest
  occurrence of each atom).
* `Papers.arxiv_2607_14999.normalize`: the four-stage composition `dedupe ∘ bound ∘ convertProp ∘
  fTotalize`.
* `Papers.arxiv_2607_14999.AllDef`: every literal occurring in `f` is defined in `m`.

## Main results

* `Papers.arxiv_2607_14999.normalize_f` (`lemma:normalize_f`): normalization preserves models.
* `Papers.arxiv_2607_14999.normalize_all_def` (`lemma:normalize_all_def`): normalization defines
  every literal in `f`.
* `Papers.arxiv_2607_14999.normalize_only_dec` (`lemma:normalize_only_dec`): every literal in
  `normalize f m` is a decision literal.
* `Papers.arxiv_2607_14999.normalize_bounded` (`lemma:normalize_bounded`): `normalize f m` is
  bounded by `f`.
* `Papers.arxiv_2607_14999.normalize_no_duplicates` (`lemma:normalize_no_duplicates`):
  `normalize f m` is duplicate-free.
* `Papers.arxiv_2607_14999.normalize_derivation_aux` (`lemma:normalize_derivation_aux`): every
  well-formed decision-only partial assignment is derivable from `∅ ∥ f`.
* `Papers.arxiv_2607_14999.normalize_derivation` (`corollary:normalize_derivation`):
  `normalize f m ∥ f` is derivable from `∅ ∥ f`.
* `Papers.arxiv_2607_14999.final_sat_refl` (`theorem:final_sat_refl`): there exists a derivation
  from `∅ ∥ f` to a final non-fail state `m ∥ f` iff `f` is satisfiable.
-/

public section

namespace Papers.arxiv_2607_14999

open Cslib.Logic.PL
open Cslib.Algorithms.Lean.CDCL

/-! ### Four-step normalization (`main.tex:651-663`) -/

/-- Totalize partial assignment `m` over a single clause `c` by extending with each literal of `c`
that is currently undefined in `m`. -/
@[expose] def cTotalize : Clause → PA → PA
  | [], m => m
  | l :: c, m =>
    let m' := if lEval m l == .U then addProp m l else m
    cTotalize c m'

/-- Step 1 of normalization (`f_totalize`, `main.tex:651`): totalize `m` over every clause of `f`,
so that every literal occurring in `f` is defined. -/
@[expose] def fTotalize : CNF → PA → PA
  | [], m => m
  | c :: f, m => fTotalize f (cTotalize c m)

/-- Step 2 of normalization (`convert_prop`, `main.tex:651`): mark every literal in `m` as a
decision literal. -/
@[expose] def convertProp (m : PA) : PA :=
  m.map fun e ↦ ⟨e.lit, true⟩

/-- Step 3 of normalization (`bound`, `main.tex:651`): keep only literals whose atoms occur in
`f`. -/
@[expose] def bound (f : CNF) (m : PA) : PA :=
  m.filter fun e ↦ decide (e.var ∈ f.vars)

/-- Step 4 of normalization (`dedupe`, `main.tex:651`): remove duplicate atoms from `m`, keeping the
first (newest/rightmost) occurrence of each atom. -/
@[expose] def dedupe : PA → PA
  | [] => []
  | e :: rest => e :: (dedupe rest).filter fun e' ↦ decide (e'.var ≠ e.var)

/-- Complete four-step normalization procedure (`main.tex:651`). -/
@[expose] def normalize (f : CNF) (m : PA) : PA :=
  dedupe (bound f (convertProp (fTotalize f m)))

/-! ### Stage-by-stage invariants -/

/-- `cTotalize` preserves the evaluation of every literal already defined in `m`. -/
theorem lEval_cTotalize_of_ne_U (c : Clause) (m : PA) {k : Lit} (hk : lEval m k ≠ .U) :
    lEval (cTotalize c m) k = lEval m k := by
  induction c generalizing m with
  | nil => rfl
  | cons l rest ih =>
    simp only [cTotalize]
    by_cases hU : lEval m l = .U
    · have hbeq : (lEval m l == .U) = true := beq_iff_eq.2 hU
      simp only [hbeq, ite_true]
      have hne : l.1 ≠ k.1 := by
        intro heq
        exact hk ((lEval_eq_U_of_var_eq heq).1 hU)
      have hstep : lEval (addProp m l) k = lEval m k := lEval_cons_of_var_ne hne
      rw [ih (addProp m l) (hstep.symm ▸ hk), hstep]
    · have hbeq : (lEval m l == .U) = false := beq_false_of_ne hU
      simp only [hbeq, Bool.false_eq_true, ite_false]
      exact ih m hk

/-- `fTotalize` preserves the evaluation of every literal already defined in `m`. -/
theorem lEval_fTotalize_of_ne_U (f : CNF) (m : PA) {k : Lit} (hk : lEval m k ≠ .U) :
    lEval (fTotalize f m) k = lEval m k := by
  induction f generalizing m with
  | nil => rfl
  | cons c rest ih =>
    simp only [fTotalize]
    have hc := lEval_cTotalize_of_ne_U c m hk
    rw [ih (cTotalize c m) (hc.symm ▸ hk), hc]

/-- After `cTotalize c m`, every literal in `c` is defined. -/
theorem lEval_cTotalize_ne_U_of_mem (c : Clause) (m : PA) {l : Lit} (hl : l ∈ c) :
    lEval (cTotalize c m) l ≠ .U := by
  induction c generalizing m with
  | nil => cases hl
  | cons l₀ rest ih =>
    simp only [cTotalize]
    rcases List.mem_cons.1 hl with rfl | hmem
    · by_cases hU : lEval m l = .U
      · have hbeq : (lEval m l == .U) = true := beq_iff_eq.2 hU
        simp only [hbeq, ite_true]
        have hT : lEval (addProp m l) l ≠ .U := by
          rw [lEval_addProp_self]
          decide
        rw [lEval_cTotalize_of_ne_U rest (addProp m l) hT]
        exact hT
      · have hbeq : (lEval m l == .U) = false := beq_false_of_ne hU
        simp only [hbeq, Bool.false_eq_true, ite_false]
        rw [lEval_cTotalize_of_ne_U rest m hU]
        exact hU
    · exact ih _ hmem

/-- After `fTotalize f m`, every literal occurring in `f` is defined. -/
theorem allDef_fTotalize (f : CNF) (m : PA) : AllDef (fTotalize f m) f := by
  rw [allDef_iff]
  induction f generalizing m with
  | nil => intro c hc; cases hc
  | cons c rest ih =>
    intro c' hc' l hl
    simp only [fTotalize]
    rcases List.mem_cons.1 hc' with rfl | hrest
    · have hne := lEval_cTotalize_ne_U_of_mem c' m hl
      rw [lEval_fTotalize_of_ne_U rest (cTotalize c' m) hne]
      exact hne
    · exact ih (cTotalize c m) c' hrest l hl

/-- `fTotalize` preserves models of `f`. -/
theorem model_fTotalize {f : CNF} {m : PA} (hmod : Model m f) : Model (fTotalize f m) f := by
  rw [model_iff] at hmod ⊢
  intro c hc
  obtain ⟨l, hl, hT⟩ := hmod c hc
  refine ⟨l, hl, ?_⟩
  rw [lEval_fTotalize_of_ne_U f m (by rw [hT]; decide)]
  exact hT

/-- `convertProp` leaves `lEval` unchanged on all literals. -/
@[simp] theorem lEval_convertProp (m : PA) (l : Lit) : lEval (convertProp m) l = lEval m l := by
  induction m with
  | nil => rfl
  | cons e rest ih =>
    simp only [convertProp, List.map_cons, lEval_cons_eq]
    split_ifs
    · rfl
    · rfl
    · exact ih

/-- Every literal in `convertProp m` is a decision literal. -/
theorem onlyDec_convertProp (m : PA) : OnlyDec (convertProp m) := by
  rw [onlyDec_iff]
  intro e he
  obtain ⟨e', _, rfl⟩ := List.mem_map.1 he
  rfl

/-- Filtering out entries whose atom differs from `l.1` does not change `lEval · l`. -/
theorem lEval_filter_of_keep {m : PA} {p : Entry → Bool} {l : Lit}
    (hp : ∀ e ∈ m, e.var = l.1 → p e = true) :
    lEval (m.filter p) l = lEval m l := by
  induction m with
  | nil => rfl
  | cons e rest ih =>
    have ih' := ih fun e' he' hv ↦ hp e' (List.mem_cons_of_mem _ he') hv
    simp only [List.filter_cons]
    by_cases hv : e.var = l.1
    · have hpe : p e = true := hp e List.mem_cons_self hv
      simp only [hpe, ite_true, lEval_cons_eq, ih']
    · cases hpe : p e
      · simp only [Bool.false_eq_true, ite_false]
        rw [lEval_cons_of_var_ne hv, ih']
      · simp only [ite_true]
        rw [lEval_cons_of_var_ne hv, lEval_cons_of_var_ne hv, ih']

/-- `bound f m` agrees with `m` on every literal whose atom occurs in `f`. -/
theorem lEval_bound_of_mem_vars (f : CNF) (m : PA) {l : Lit} (hl : l.1 ∈ f.vars) :
    lEval (bound f m) l = lEval m l := by
  refine lEval_filter_of_keep fun e _ hv ↦ ?_
  rw [hv]
  exact decide_eq_true hl

/-- `bound f m` is bounded by `f`. -/
theorem bounded_bound (f : CNF) (m : PA) : Bounded (bound f m) f := by
  rw [bounded_iff]
  intro e he
  exact of_decide_eq_true (List.mem_filter.1 he).2

/-- `bound f` preserves `OnlyDec`. -/
theorem onlyDec_bound {f : CNF} {m : PA} (h : OnlyDec m) : OnlyDec (bound f m) :=
  (onlyDec_iff _).2 fun e he ↦ (onlyDec_iff _).1 h e (List.mem_filter.1 he).1

/-- Every entry of `dedupe m` is an entry of `m`. -/
theorem mem_of_mem_dedupe {m : PA} {e : Entry} (he : e ∈ dedupe m) : e ∈ m := by
  induction m with
  | nil => cases he
  | cons e₀ rest ih =>
    simp only [dedupe, List.mem_cons, List.mem_filter] at he
    rcases he with rfl | ⟨hmem, _⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hmem)

/-- `dedupe m` evaluates every literal identically to `m`. -/
@[simp] theorem lEval_dedupe (m : PA) (l : Lit) : lEval (dedupe m) l = lEval m l := by
  induction m with
  | nil => rfl
  | cons e rest ih =>
    simp only [dedupe]
    by_cases hv : e.var = l.1
    · rcases (fst_eq_iff_eq_or_eq_neg e.lit l).1 hv with h1 | h2
      · rw [lEval_cons_eq_self h1, lEval_cons_eq_self h1]
      · rw [lEval_cons_eq_neg h2, lEval_cons_eq_neg h2]
    · rw [lEval_cons_of_var_ne hv, lEval_cons_of_var_ne hv]
      rw [lEval_filter_of_keep]
      · exact ih
      · intro e' _ he'
        exact decide_eq_true (he' ▸ Ne.symm hv)

/-- `dedupe m` is duplicate-free. -/
theorem noDuplicates_dedupe (m : PA) : NoDuplicates (dedupe m) := by
  induction m with
  | nil => exact noDuplicates_nil
  | cons e rest ih =>
    rw [dedupe, noDuplicates_cons_iff]
    constructor
    · intro hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.1 hmem
      have hne : e'.var ≠ e.var := of_decide_eq_true (List.mem_filter.1 he').2
      exact hne heq
    · rw [noDuplicates_iff] at ih ⊢
      exact ih.sublist (List.filter_sublist.map Entry.var)

/-! ### Main normalization lemmas (`main.tex:666-713`) -/

/-- **Lemma `normalize_f`** (`lemma:normalize_f`, `main.tex:667-671`): if `m` satisfies `f`,
then `normalize f m` also satisfies `f`. -/
theorem normalize_f {m : PA} {f : CNF} (hmod : Model m f) : Model (normalize f m) f := by
  rw [model_iff_fEval_eq_T, normalize]
  rw [fEval_congr (m₂ := fTotalize f m) fun l hl ↦ by
    rw [lEval_dedupe, lEval_bound_of_mem_vars f _ hl, lEval_convertProp]]
  exact (model_iff_fEval_eq_T _ f).1 (model_fTotalize hmod)

/-- **Lemma `normalize_all_def`** (`lemma:normalize_all_def`, `main.tex:673-677`): every literal
occurring in `f` is defined in `normalize f m`. -/
theorem normalize_all_def (m : PA) (f : CNF) : AllDef (normalize f m) f := by
  rw [allDef_iff]
  intro c hc l hl
  rw [normalize, lEval_dedupe, lEval_bound_of_mem_vars f _ (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩),
    lEval_convertProp]
  exact (allDef_iff _ f).1 (allDef_fTotalize f m) c hc l hl

/-- **Lemma `normalize_only_dec`** (`lemma:normalize_only_dec`, `main.tex:679-683`): every literal
in `normalize f m` is a decision literal. -/
theorem normalize_only_dec (m : PA) (f : CNF) : OnlyDec (normalize f m) :=
  (onlyDec_iff _).2 fun e he ↦
    (onlyDec_iff _).1 (onlyDec_bound (onlyDec_convertProp (fTotalize f m))) e (mem_of_mem_dedupe he)

/-- **Lemma `normalize_bounded`** (`lemma:normalize_bounded`, `main.tex:685-689`): `normalize f m`
is bounded by `f`. -/
theorem normalize_bounded (m : PA) (f : CNF) : Bounded (normalize f m) f :=
  (bounded_iff _ f).2 fun e he ↦
    (bounded_iff _ f).1 (bounded_bound f _) e (mem_of_mem_dedupe he)

/-- **Lemma `normalize_no_duplicates`** (`lemma:normalize_no_duplicates`, `main.tex:691-695`):
`normalize f m` is duplicate-free. -/
theorem normalize_no_duplicates (m : PA) (f : CNF) : NoDuplicates (normalize f m) :=
  noDuplicates_dedupe _

/-- `normalize f m` is well-formed in `f`. -/
theorem normalize_wellFormed (m : PA) (f : CNF) : WellFormed (normalize f m) f :=
  (wellFormed_iff _ f).2 ⟨normalize_no_duplicates m f, normalize_bounded m f⟩

/-- **Lemma `normalize_derivation_aux`** (`lemma:normalize_derivation_aux`, `main.tex:697-701`):
every well-formed partial assignment `m` consisting only of decision literals is derivable from
the initial state `∅ ∥ f`. -/
theorem normalize_derivation_aux {m : PA} {f : CNF} (hwf : WellFormed m f) (hdec : OnlyDec m) :
    Derivation (initState f) (.state m f) := by
  induction m with
  | nil => exact Relation.ReflTransGen.refl
  | cons e rest ih =>
    rcases (wellFormed_iff _ f).1 hwf with ⟨hnd, hbd⟩
    rw [noDuplicates_cons_iff] at hnd
    rw [bounded_cons_iff] at hbd
    rw [onlyDec_cons_iff] at hdec
    have hprev : Derivation (initState f) (.state rest f) :=
      ih ((wellFormed_iff _ f).2 ⟨hnd.2, hbd.2⟩) hdec.2
    have hstep : Trans (.state rest f) (.state (e :: rest) f) := by
      obtain ⟨l, d⟩ := e
      obtain ⟨hd, _⟩ := hdec
      simp only at hd
      subst hd
      exact Trans.decide hbd.1 ((lEval_eq_U_iff rest l).2 hnd.1)
    exact hprev.tail hstep

/-- **Corollary `normalize_derivation`** (`corollary:normalize_derivation`, `main.tex:709-713`):
for every partial assignment `m` and formula `f`, there exists a derivation from `∅ ∥ f` to
`normalize f m ∥ f`. -/
theorem normalize_derivation (m : PA) (f : CNF) :
    Derivation (initState f) (.state (normalize f m) f) :=
  normalize_derivation_aux (normalize_wellFormed m f) (normalize_only_dec m f)

/-! ### Satisfiability reflection (`theorem:final_sat_refl`, `main.tex:721-726`) -/

/-- **Theorem `final_sat_refl`** (`theorem:final_sat_refl`, `main.tex:721-726`): there exists a
derivation from the initial state `∅ ∥ f` to some final state `m ∥ f` if and only if `f` is
satisfiable. -/
theorem final_sat_refl (f : CNF) :
    (∃ m : PA, Derivation (initState f) (.state m f) ∧ Final (.state m f)) ↔ Sat f := by
  rw [sat_iff]
  constructor
  · rintro ⟨m, _, hfin⟩
    exact ⟨m, final_model hfin⟩
  · rintro ⟨m, hmod⟩
    exact ⟨normalize f m, normalize_derivation m f,
      final_of_model_of_allDef (normalize_f hmod) (normalize_all_def m f)⟩

/-! ### Normalization example (`main.tex:652-663`) -/

/-- Verification of the normalization example (`main.tex:652-663`): for
`f = (x₁ ∨ x₂) ∧ x₃` and `m = ¬x₁ x₁ x₃ᵈ x₄`, the four stages produce `¬x₁ x₁ x₃ᵈ x₄ x₂`,
`¬x₁ᵈ x₁ᵈ x₃ᵈ x₄ᵈ x₂ᵈ`, `¬x₁ᵈ x₁ᵈ x₃ᵈ x₂ᵈ`, and `x₁ᵈ x₃ᵈ x₂ᵈ`. -/
theorem example_normalize :
    let f : CNF := [[posLit 1, posLit 2], [posLit 3]]
    let m : PA := addProp (addDec (addProp (addProp [] (negLit 1)) (posLit 1)) (posLit 3))
      (posLit 4)
    let expected : PA := addDec (addDec (addDec [] (posLit 1)) (posLit 3)) (posLit 2)
    normalize f m = expected ∧ Model m f ∧ Model expected f := by
  exact ⟨rfl, (model_iff_fEval_eq_T _ _).2 rfl, (model_iff_fEval_eq_T _ _).2 rfl⟩

end Papers.arxiv_2607_14999
