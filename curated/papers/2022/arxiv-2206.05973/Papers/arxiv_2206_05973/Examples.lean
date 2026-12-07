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

public import Papers.arxiv_2206_05973.Correspondence

/-!
# Section 4.3 Examples and Intended-Domain Non-Vacuity Witnesses

This module formalizes Section 4.3 (Example, `main.tex:778–792`) of Rui Li and Francesco
Belardinelli, *A Sahlqvist-style Correspondence Theorem for Linear-time Temporal Logic*
(`arXiv:2206.05973`), together with non-vacuity witnesses on serial transition systems:

* `example_neg_neg_q_until_q`: `φ = ¬(¬q U q)` (`main.tex:782`) is an `LTL` Sahlqvist formula
  locally corresponding to `¬ ∃ v, w ≤ v` (`main.tex:788`), which holds at no path of any
  transition system (`main.tex:790`).
* `example_neg_neg_q_until_always_q` and `example_twoCycle_counterexample`: `φ' = ¬(¬q U G q)`
  (whose standard translation appears at `main.tex:785`) locally corresponds to
  `¬ ∃ v (w ≤ v ∧ ∀ z (w ≤ z ∧ z < v → ¬(v ≤ z)))`; this reduces to `¬ ∃ v, w ≤ v` on frames
  with antisymmetric `≤`, but holds at every path of the serial 2-cycle `twoCycleTS` (`0 ↔ 1`).
* `witness_nontrivial_sahlqvist_correspondence`: `¬(q ∧ ¬ X q)` locally corresponds to the
  nontrivial first-order condition `w = S(w)`, separating paths inside `twoStateStepTS`.
-/

public section

namespace Papers.arxiv_2206_05973

universe v

open FirstOrder Language

/-- The first-order formula `¬ ∃ v, w ≤ v` (Equation `\ref{example}`, `main.tex:788`). -/
def notExistsGeFO : pathLang.Formula (Fin 1) :=
  toFormula (PathTerm.leFO (.var (.inr 0)) (.var (.inr 1))).ex.not

/-- **Example (`main.tex:782–790`) for `φ = ¬(¬q U q)`**:
1. `φ` is an `LTL` Sahlqvist formula;
2. `φ` locally corresponds to `¬ ∃ v, w ≤ v` (`notExistsGeFO`);
3. `φ` identifies the empty class of frames: it is false at every path of every transition
   system. -/
theorem example_neg_neg_q_until_q :
    let φ : LTL Unit := .neg (.untilOp (.neg (.atom ())) (.atom ()))
    φ.IsSahlqvist ∧
    LTLLocallyCorrespondsFO.{0, v} φ notExistsGeFO ∧
    (∀ {State : Type v} (T : TransitionSystem State) (w : Path T),
      ¬ (∀ h : Unit → Set (Path T), LTL.Sat T h w φ)) := by
  intro φ
  have hSahl : φ.IsSahlqvist :=
    .neg (.untilOp (Or.inr (.neg (.atom ()))) (.ofBoxed (.atom ())))
  have hfalse : ∀ {State : Type v} (T : TransitionSystem State) (w : Path T),
      ¬ (∀ h : Unit → Set (Path T), LTL.Sat T h w φ) := by
    intro State T w hall
    have hsat := hall (fun _ => {w})
    rw [LTL.sat_neg, LTL.sat_untilOp_iff] at hsat
    apply hsat
    refine ⟨w, Path.le_refl w, ?_, ?_⟩
    · rw [LTL.sat_atom]
      rfl
    · intro z _ hlt
      rw [LTL.sat_neg, LTL.sat_atom]
      exact Path.lt_ne hlt
  refine ⟨hSahl, ?_, hfalse⟩
  rw [ltlLocallyCorrespondsFO_iff]
  intro State T w
  rw [notExistsGeFO, realize_toFormula, BoundedFormula.realize_not, BoundedFormula.realize_ex]
  constructor
  · intro hall
    exact absurd hall (hfalse T w)
  · intro hno
    exfalso
    apply hno
    refine ⟨w, ?_⟩
    rw [PathTerm.realize_leFO]
    exact Path.le_refl w

/-- The first-order formula `¬ ∃ v (w ≤ v ∧ ∀ z (w ≤ z ∧ z < v → ¬(v ≤ z)))` corresponding to
`¬(¬q U G q)` (whose standard translation is written at `main.tex:785`). -/
def negNegUntilAlwaysCorrespondentFO : pathLang.Formula (Fin 1) :=
  toFormula
    ((PathTerm.leFO (.var (.inr 0)) (.var (.inr 1)) ⊓
      (((PathTerm.leFO (.var (.inr 0)) (.var (.inr 2)) ⊓
          PathTerm.ltFO (.var (.inr 2)) (.var (.inr 1))).imp
        (PathTerm.leFO (.var (.inr 1)) (.var (.inr 2))).not)).all).ex).not

/-- **Exact correspondence for `φ' = ¬(¬q U G q)` (`main.tex:785–786`)**:
`φ'` is an `LTL` Sahlqvist formula, its exact first-order local correspondent is
`negNegUntilAlwaysCorrespondentFO`, and on any path frame where `Path.Le` is antisymmetric it
reduces to `notExistsGeFO` (`¬ ∃ v, w ≤ v`). -/
theorem example_neg_neg_q_until_always_q :
    let φ' : LTL Unit := .neg (.untilOp (.neg (.atom ())) (.always (.atom ())))
    φ'.IsSahlqvist ∧
    LTLLocallyCorrespondsFO.{0, v} φ' negNegUntilAlwaysCorrespondentFO ∧
    (∀ {State : Type v} (T : TransitionSystem State),
      (∀ u v : Path T, u.Le v → v.Le u → u = v) →
      ∀ w : Path T,
        negNegUntilAlwaysCorrespondentFO.Realize ![w] ↔ notExistsGeFO.Realize ![w]) := by
  intro φ'
  have hSahl : φ'.IsSahlqvist :=
    .neg (.untilOp (Or.inr (.neg (.atom ()))) (.ofBoxed (.always (.atom ()))))
  refine ⟨hSahl, ?_, ?_⟩
  · rw [ltlLocallyCorrespondsFO_iff]
    intro State T w
    rw [negNegUntilAlwaysCorrespondentFO, realize_toFormula, BoundedFormula.realize_not,
      BoundedFormula.realize_ex]
    constructor
    · intro hall hex
      rcases hex with ⟨v, hv⟩
      rw [BoundedFormula.realize_inf, PathTerm.realize_leFO, BoundedFormula.realize_all] at hv
      rcases hv with ⟨hwv, hfor⟩
      have hsat := hall (fun _ => { u : Path T | v.Le u })
      rw [LTL.sat_neg, LTL.sat_untilOp_iff] at hsat
      apply hsat
      refine ⟨v, hwv, ?_, ?_⟩
      · rw [LTL.sat_always_iff]
        intro u hvu
        rw [LTL.sat_atom]
        exact hvu
      · intro z hwz hzv
        rw [LTL.sat_neg, LTL.sat_atom]
        have hz := hfor z
        rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf, PathTerm.realize_leFO,
          PathTerm.realize_ltFO, BoundedFormula.realize_not, PathTerm.realize_leFO] at hz
        exact hz ⟨hwz, hzv⟩
    · intro hno h
      rw [LTL.sat_neg, LTL.sat_untilOp_iff]
      rintro ⟨v, hwv, hG, hU⟩
      apply hno
      refine ⟨v, ?_⟩
      rw [BoundedFormula.realize_inf, PathTerm.realize_leFO, BoundedFormula.realize_all]
      refine ⟨hwv, fun z => ?_⟩
      rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf, PathTerm.realize_leFO,
        PathTerm.realize_ltFO, BoundedFormula.realize_not, PathTerm.realize_leFO]
      rintro ⟨hwz, hzv⟩ hvz
      rw [LTL.sat_always_iff] at hG
      have hzIn : z ∈ h () := by
        have := hG z hvz
        rwa [LTL.sat_atom] at this
      have hzOut := hU z hwz hzv
      rw [LTL.sat_neg, LTL.sat_atom] at hzOut
      exact hzOut hzIn
  · intro State T hanti w
    rw [negNegUntilAlwaysCorrespondentFO, notExistsGeFO, realize_toFormula, realize_toFormula,
      BoundedFormula.realize_not, BoundedFormula.realize_not, BoundedFormula.realize_ex,
      BoundedFormula.realize_ex]
    refine not_congr (exists_congr fun v => ?_)
    rw [BoundedFormula.realize_inf, PathTerm.realize_leFO, BoundedFormula.realize_all]
    constructor
    · exact And.left
    · intro hwv
      refine ⟨hwv, fun z => ?_⟩
      rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf, PathTerm.realize_leFO,
        PathTerm.realize_ltFO, BoundedFormula.realize_not, PathTerm.realize_leFO]
      rintro ⟨_, hzv⟩ hvz
      exact Path.lt_ne hzv (hanti z v (Path.le_of_lt hzv) hvz)

/-- The serial two-state cycle transition system (`0 ↔ 1`), where every path is periodic of
period `2`. -/
def twoCycleTS : TransitionSystem (Fin 2) where
  step a b := a ≠ b

/-- `twoCycleTS` is serial. -/
theorem twoCycleTS_isSerial : twoCycleTS.IsSerial := by
  rw [TransitionSystem.isSerial_iff]
  intro s
  by_cases hs : s = 0
  · refine ⟨1, ?_⟩
    rw [hs]
    change (0 : Fin 2) ≠ 1
    decide
  · exact ⟨0, hs⟩

/-- The alternating path `(0, 1, 0, 1, …)` in `twoCycleTS`. -/
def alternatingPath : Path twoCycleTS where
  toSeq := ⟨fun i => if i % 2 = 0 then 0 else 1⟩
  step_mem i := by
    change (if i % 2 = 0 then (0 : Fin 2) else 1) ≠ if (i + 1) % 2 = 0 then 0 else 1
    by_cases hi : i % 2 = 0
    · have hi' : (i + 1) % 2 ≠ 0 := by omega
      simp [hi, hi']
    · have hi' : (i + 1) % 2 = 0 := by omega
      simp [hi, hi']

private theorem twoCycle_drop_two (w : Path twoCycleTS) : w.drop 2 = w := by
  apply DFunLike.ext
  intro i
  rw [Path.drop_apply]
  have h1 : w i ≠ w (i + 1) := w.step_mem i
  have h2 : w (i + 1) ≠ w (i + 2) := w.step_mem (i + 1)
  have hfin : ∀ a b c : Fin 2, a ≠ b → b ≠ c → c = a := by decide
  exact hfin (w i) (w (i + 1)) (w (i + 2)) h1 h2

/-- **Counterexample for `¬(¬q U G q)` on cyclic frames (`main.tex:785–791`)**:
On the serial 2-cycle `twoCycleTS`, `φ' = ¬(¬q U G q)` is **valid** at every path `w` under all
assignments `h` (so `negNegUntilAlwaysCorrespondentFO` is true, whereas `notExistsGeFO` is false).
This confirms that the reduction from `main.tex:785` to `main.tex:788` holds only for
`¬(¬q U q)` (or on frames where `≤` is antisymmetric), not for `¬(¬q U G q)` in general. -/
theorem example_twoCycle_counterexample :
    let φ' : LTL Unit := .neg (.untilOp (.neg (.atom ())) (.always (.atom ())))
    twoCycleTS.IsSerial ∧
    (∀ (w : Path twoCycleTS) (h : Unit → Set (Path twoCycleTS)), LTL.Sat twoCycleTS h w φ') ∧
    ¬ notExistsGeFO.Realize ![alternatingPath] := by
  refine ⟨twoCycleTS_isSerial, ?_, ?_⟩
  · intro w h
    rw [LTL.sat_neg, LTL.sat_untilOp_iff]
    rintro ⟨u, hwu, hG, hU⟩
    rw [LTL.sat_always_iff] at hG
    have hzIn : u.tail ∈ h () := by
      have := hG u.tail (Path.le_tail u)
      rwa [LTL.sat_atom] at this
    have hwz : w.Le u.tail := Path.le_trans hwu (Path.le_tail u)
    have hzu : u.tail.Le u := by
      rw [Path.le_iff]
      refine ⟨1, ?_⟩
      rw [Path.tail_eq_drop_one, Path.drop_drop]
      exact (twoCycle_drop_two u).symm
    have hne : u.tail ≠ u := by
      intro heq
      have h0 := congrArg (fun p : Path twoCycleTS => p 0) heq
      rw [Path.tail_apply] at h0
      exact u.step_mem 0 h0.symm
    have hzOut := hU u.tail hwz ((Path.lt_iff u.tail u).2 ⟨hzu, hne⟩)
    rw [LTL.sat_neg, LTL.sat_atom] at hzOut
    exact hzOut hzIn
  · rw [notExistsGeFO, realize_toFormula, BoundedFormula.realize_not, BoundedFormula.realize_ex]
    intro hno
    apply hno
    refine ⟨alternatingPath, ?_⟩
    rw [PathTerm.realize_leFO]
    exact Path.le_refl alternatingPath

/-- **Non-degenerate intended-domain witness with nontrivial frame condition**:
The LTL Sahlqvist formula `φ = ¬(q ∧ ¬ X q)` (`q → X q`) locally corresponds to the first-order
fixed-point condition `w = S(w)`, which is **true** at `allOnesPath` and **false** at
`zeroThenOnesPath` inside the serial transition system `twoStateStepTS`. -/
theorem witness_nontrivial_sahlqvist_correspondence :
    let φ : LTL Unit := .neg (.and (.atom ()) (.neg (.next (.atom ()))))
    let ψ : pathLang.Formula (Fin 1) := Term.equal (.var 0) (PathTerm.succ (.var 0))
    φ.IsSahlqvist ∧
    LTLLocallyCorrespondsFO.{0, v} φ ψ ∧
    twoStateStepTS.IsSerial ∧
    ψ.Realize ![allOnesPath] ∧
    ¬ ψ.Realize ![zeroThenOnesPath] := by
  intro φ ψ
  have hSahl : φ.IsSahlqvist :=
    .neg (.and (.ofBoxed (.atom ())) (.ofNegative (.neg (.next (.atom ())))))
  refine ⟨hSahl, ?_, twoStateStepTS_isSerial, ?_, ?_⟩
  · rw [ltlLocallyCorrespondsFO_iff]
    intro State T w
    rw [show ψ = Term.equal (.var 0) (PathTerm.succ (.var 0)) from rfl, Formula.realize_equal]
    simp only [Term.realize_var, PathTerm.realize_succ, Matrix.cons_val_zero]
    constructor
    · intro hall
      have hsat := hall (fun _ => {w})
      rw [LTL.sat_neg, LTL.sat_and_iff, LTL.sat_atom, LTL.sat_neg, LTL.sat_next, LTL.sat_atom]
        at hsat
      by_contra hne
      apply hsat
      exact ⟨rfl, fun hmem => hne hmem.symm⟩
    · intro heq h
      rw [LTL.sat_neg, LTL.sat_and_iff, LTL.sat_atom, LTL.sat_neg, LTL.sat_next, LTL.sat_atom]
      rintro ⟨hw, hnot⟩
      exact hnot (heq ▸ hw)
  · rw [show ψ = Term.equal (.var 0) (PathTerm.succ (.var 0)) from rfl, Formula.realize_equal]
    simp only [Term.realize_var, PathTerm.realize_succ, Matrix.cons_val_zero]
    apply DFunLike.ext
    intro i
    rw [Path.tail_apply, allOnesPath_apply, allOnesPath_apply]
  · rw [show ψ = Term.equal (.var 0) (PathTerm.succ (.var 0)) from rfl, Formula.realize_equal]
    simp only [Term.realize_var, PathTerm.realize_succ, Matrix.cons_val_zero]
    intro heq
    have h0 := congrArg (fun p : Path twoStateStepTS => p 0) heq
    rw [Path.tail_apply, zeroThenOnesPath_apply, zeroThenOnesPath_apply] at h0
    have hne : (0 : Fin 2) ≠ 1 := by decide
    exact hne h0

end Papers.arxiv_2206_05973
