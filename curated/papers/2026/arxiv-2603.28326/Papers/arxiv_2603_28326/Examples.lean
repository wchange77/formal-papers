module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wannes Tas, Bart Jacobs, "Towards verifying
   unsafe Rust programs against Rust's pointer-aliasing restrictions", arXiv:2603.28326,
   https://arxiv.org/abs/2603.28326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28326.Semantics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Qify

/-!
# Examples, Immutability Theorems, and Unprovability of Aliasing Violations in `λ_PA`

Formalizes the concrete `λ_PA` programs, Hoare-logic derivations, immutability properties,
and unprovability results from Tas and Jacobs, *Towards verifying unsafe Rust programs against
Rust's pointer-aliasing restrictions* (`arXiv:2603.28326`):

- Section 1 (Listing 1 R): proves that the unsafe pointer-aliasing
  violation program `listing1` cannot evaluate safely and has no Hoare derivation for any
  postcondition (`listing1_not_derivable`).
- Section 3.1: derives the mutable-borrow proof outline (`mutBorrowExample_derivable`).
- Section 3.2: derives the two-shared-borrow fractional-permission proof outline
  (`sharedBorrowExample_derivable`), proves the verbatim Section 3.2 immutability claims
  (`shared_borrow_forbids_lender_write_vs`, `shared_ref_forbids_write_vs`), and proves
  unprovability of writing while a shared borrow is live or writing through a shared reference.
- Section 3: proves unprovability of freeing a mutable reference
  (`freeMutRefExample_not_derivable`).
- Section 4 (Recursive Freezing): derives the nested
  `&&mut T` write-through example demonstrating why the core logic permits writing through a
  `&mut T` read out of a `&&mut T` (`recursiveFreezingExample_derivable`).

## Main results

- `mutBorrowExample_derivable`: Section 3.1 mutable-borrow derivation.
- `sharedBorrowExample_derivable`: Section 3.2 fractional shared-borrow derivation.
- `recursiveFreezingExample_derivable`: Section 4 `&&mut T` write-through derivation.
- `listing1_not_derivable`: unprovability of Listing 1 for every postcondition `Q`.
- `shared_borrow_forbids_lender_write_vs`, `shared_ref_forbids_write_vs`: general view-shift
  immutability theorems for shared borrows and shared references.
- `sharedWriteWhileLiveExample_not_derivable`, `sharedWriteThroughRefExample_not_derivable`,
  `freeMutRefExample_not_derivable`: unprovability of invalid aliasing/deallocation programs.
- `nonvacuity_shared_borrow_state`: concrete non-degenerate multi-borrow state witness.
-/

public section

namespace Papers.arxiv_2603_28326

open scoped Papers.arxiv_2603_28326

/-! ### Concrete `λ_PA` Programs from `arXiv:2603.28326` -/

/-- Listing 1 (R) from Section 1:
```
let x := new(42) in
let y := &mut *x in
*y := 43;
*x := 44;
*y := 5
```
Violates Rust's pointer-aliasing restrictions on the final write `*y := 5`. -/
def listing1 : Expr :=
  .letIn "x" (.new (.val (.int 42))) <|
  .letIn "y" (.mutBorrow (.var "x")) <|
  Expr.seq (.write (.var "y") (.val (.int 43))) <|
  Expr.seq (.write (.var "x") (.val (.int 44))) <|
  .write (.var "y") (.val (.int 5))

/-- Section 3.1 mutable-borrow example:
```
let x := new(42) in
let y := &mut *x in
*y := 43;
*x := 44;
free(x)
```
Valid under Rust's pointer-aliasing rules. -/
def mutBorrowExample : Expr :=
  .letIn "x" (.new (.val (.int 42))) <|
  .letIn "y" (.mutBorrow (.var "x")) <|
  Expr.seq (.write (.var "y") (.val (.int 43))) <|
  Expr.seq (.write (.var "x") (.val (.int 44))) <|
  .free (.var "x")

/-- Section 3.2 shared-borrow example with nested fractional splitting
(`1 → 1/2, 1/2 → 1/4, 1/2, 1/4`):
```
let x := new(42) in
let y := &*x in
let z := &*x in
*y;
*z;
*x := 43;
free(x)
```
Valid under Rust's pointer-aliasing rules. -/
def sharedBorrowExample : Expr :=
  .letIn "x" (.new (.val (.int 42))) <|
  .letIn "y" (.shrBorrow (.var "x")) <|
  .letIn "z" (.shrBorrow (.var "x")) <|
  Expr.seq (.deref (.var "y")) <|
  Expr.seq (.deref (.var "z")) <|
  Expr.seq (.write (.var "x") (.val (.int 43))) <|
  .free (.var "x")

/-- Section 3.2 aliasing violation: writing through the lender `x` invalidates the shared
borrow `y`, making the subsequent read `*y` undefined behavior. -/
def sharedWriteWhileLiveExample : Expr :=
  .letIn "x" (.new (.val (.int 42))) <|
  .letIn "y" (.shrBorrow (.var "x")) <|
  Expr.seq (.write (.var "x") (.val (.int 44))) <|
  .deref (.var "y")

/-- Section 3.2 immutability violation: attempting to write directly through a shared
reference `y := &*x`. -/
def sharedWriteThroughRefExample : Expr :=
  .letIn "x" (.new (.val (.int 42))) <|
  .letIn "y" (.shrBorrow (.var "x")) <|
  .write (.var "y") (.val (.int 44))

/-- Section 3 deallocation violation: attempting to `free` a mutable reference `y := &mut *x`
rather than an owning pointer. -/
def freeMutRefExample : Expr :=
  .letIn "x" (.new (.val (.int 42))) <|
  .letIn "y" (.mutBorrow (.var "x")) <|
  .free (.var "y")

/-- Section 4 (Recursive Freezing) write-through example:
creates `d : &&mut i32` pointing to `b : &mut i32`, reads `p := *d`, writes `*p := 99` while
`d` is still live, and then cleanly frees both allocations. -/
def recursiveFreezingExample : Expr :=
  .letIn "a" (.new (.val (.int 10))) <|
  .letIn "b" (.mutBorrow (.var "a")) <|
  .letIn "c" (.new (.var "b")) <|
  .letIn "d" (.shrBorrow (.var "c")) <|
  .letIn "p" (.deref (.var "d")) <|
  Expr.seq (.write (.var "p") (.val (.int 99))) <|
  Expr.seq (.free (.var "c")) <|
  .free (.var "a")

/-! ### Helper Combinators for Hoare Derivations -/

private theorem hoare_let_new {v : Value} {x : Var} {e : Expr} {Q : Value → Assertion}
    (hbody : ∀ p : Pointer, p.isOwning → Hoare (pointsTo p 1 v) (e.subst x (.ptr p)) Q) :
    Hoare emp (.letIn x (.new (.val v)) e) Q := by
  refine Hoare.letIn (Hoare.new v) (fun r ↦ Hoare.ex fun p ↦ ?_)
  exact hoare_pure_left fun ⟨hr, hown⟩ ↦ hr ▸ hbody p hown

private theorem hoare_let_mutBorrow {p : Pointer} {v : Value} {x : Var} {e : Expr}
    {Q : Value → Assertion}
    (hbody : ∀ p' : Pointer,
      Hoare (pointsTo p' 1 v ∗ refEnd p' 1 p) (e.subst x (.ptr p')) Q) :
    Hoare (pointsTo p 1 v) (.letIn x (.mutBorrow (.val (.ptr p))) e) Q := by
  refine Hoare.letIn Hoare.mutBorrow (fun r ↦ Hoare.ex fun p' ↦ ?_)
  exact hoare_pure_left fun hr ↦ hr ▸ hbody p'

private theorem hoare_let_shrBorrow {p : Pointer} {q : ℚ≥0} {v : Value} {x : Var} {e : Expr}
    {Q : Value → Assertion} (hq : 0 < q) (hq1 : q ≤ 1)
    (hbody : ∀ p' : Pointer,
      Hoare (pointsTo p (q / (2 : ℚ≥0)) v ∗ pointsTo p' (q / (2 : ℚ≥0)) v ∗
        refEnd p' (q / (2 : ℚ≥0)) p) (e.subst x (.ptr p')) Q) :
    Hoare (pointsTo p q v) (.letIn x (.shrBorrow (.val (.ptr p))) e) Q := by
  refine Hoare.letIn (Hoare.shrBorrow hq hq1) (fun r ↦ Hoare.ex fun p' ↦ ?_)
  exact hoare_pure_left fun hr ↦ hr ▸ hbody p'

private theorem hoare_read_drop {p : Pointer} {q : ℚ≥0} {v : Value} (hq : 0 < q) (hq1 : q ≤ 1) :
    Hoare (pointsTo p q v) (.deref (.val (.ptr p))) (fun _ ↦ pointsTo p q v) := by
  refine hoare_post_subset (Hoare.read hq hq1)
    (fun r h (hm : h ∈ pointsTo p q v ∗ pure (r = v)) ↦ ?_)
  rw [mem_sepConj_pure_iff] at hm
  exact hm.1

/-! ### Verified Derivations from Sections 3.1, 3.2, and 4 -/

/-- Section 3.1 proof outline derivation: allocating `x`, mutably borrowing `y := &mut *x`,
writing `*y := 43`, ending the borrow via `reference-end` (`y ↦ 43 ∗ y ⇑ x ⇛ x ↦ 43`),
writing `*x := 44`, and freeing `x`. -/
theorem mutBorrowExample_derivable : Hoare emp mutBorrowExample (fun _ ↦ emp) := by
  unfold mutBorrowExample
  refine hoare_let_new fun px hown ↦ ?_
  simp only [Expr.subst_letIn_ne (by decide : "y" ≠ "x"), Expr.subst_mutBorrow,
    PureExpr.subst_var_self, Expr.subst_seq (by decide : "x" ≠ "_"),
    Expr.subst_write, PureExpr.subst_var_ne (by decide : "y" ≠ "x"),
    PureExpr.subst_val, Expr.subst_free]
  refine hoare_let_mutBorrow fun py ↦ ?_
  simp only [Expr.subst_seq (by decide : "y" ≠ "_"), Expr.subst_write,
    PureExpr.subst_var_self, PureExpr.subst_val, Expr.subst_free]
  refine hoare_seq (hoare_frame_right Hoare.write) (fun _ ↦ ?_)
  simp only [Expr.subst_seq_discard, Expr.subst_write, PureExpr.subst_val]
  refine hoare_pre_vs (ViewShift.refEnd zero_lt_one le_rfl) ?_
  refine hoare_seq Hoare.write (fun _ ↦ ?_)
  simp only [Expr.subst_free, PureExpr.subst_val]
  exact Hoare.free hown

/-- Section 3.2 proof outline derivation: allocating `x`, taking two shared borrows `y`
(fraction `1/2`) and `z` (fraction `1/4`), reading `*y` and `*z`, ending `y` then `z`
and merging fractions (`1/4 + 1/2 = 3/4`, `3/4 + 1/4 = 1`), writing `*x := 43`, and freeing `x`.
-/
theorem sharedBorrowExample_derivable : Hoare emp sharedBorrowExample (fun _ ↦ emp) := by
  unfold sharedBorrowExample
  have h1 : (0 : ℚ≥0) < 1 := zero_lt_one
  have h1_le : (1 : ℚ≥0) ≤ 1 := le_rfl
  have h2 : (0 : ℚ≥0) < (1 : ℚ≥0) / (2 : ℚ≥0) := by norm_num
  have h2_le : (1 : ℚ≥0) / (2 : ℚ≥0) ≤ 1 := by qify; norm_num
  have h4 : (0 : ℚ≥0) < (1 : ℚ≥0) / (2 : ℚ≥0) / (2 : ℚ≥0) := by norm_num
  have h4_le : (1 : ℚ≥0) / (2 : ℚ≥0) / (2 : ℚ≥0) ≤ 1 := by qify; norm_num
  have h34 : (0 : ℚ≥0) < (3 : ℚ≥0) / (4 : ℚ≥0) := by norm_num
  have h142 : (1 : ℚ≥0) / (2 : ℚ≥0) / (2 : ℚ≥0) + (1 : ℚ≥0) / (2 : ℚ≥0) =
      (3 : ℚ≥0) / (4 : ℚ≥0) := by norm_num
  have h3414 : (3 : ℚ≥0) / (4 : ℚ≥0) + (1 : ℚ≥0) / (2 : ℚ≥0) / (2 : ℚ≥0) = 1 := by norm_num
  refine hoare_let_new fun px hown ↦ ?_
  simp only [Expr.subst_letIn_ne (by decide : "y" ≠ "x"),
    Expr.subst_letIn_ne (by decide : "z" ≠ "x"),
    Expr.subst_shrBorrow, PureExpr.subst_var_self,
    Expr.subst_seq (by decide : "x" ≠ "_"),
    Expr.subst_deref, PureExpr.subst_var_ne (by decide : "y" ≠ "x"),
    PureExpr.subst_var_ne (by decide : "z" ≠ "x"),
    Expr.subst_write, PureExpr.subst_val, Expr.subst_free]
  refine hoare_let_shrBorrow h1 h1_le fun py ↦ ?_
  simp only [Expr.subst_letIn_ne (by decide : "z" ≠ "y"),
    Expr.subst_shrBorrow, PureExpr.subst_val,
    Expr.subst_seq (by decide : "y" ≠ "_"),
    Expr.subst_deref, PureExpr.subst_var_self,
    PureExpr.subst_var_ne (by decide : "z" ≠ "y"),
    Expr.subst_write, Expr.subst_free]
  refine Hoare.letIn (hoare_frame_right (Hoare.shrBorrow h2 h2_le)) (fun rz ↦ ?_)
  rw [ex_sepConj]
  refine Hoare.ex fun pz ↦ ?_
  rw [sepConj_assoc]
  refine hoare_pure_left fun hrz ↦ ?_
  subst hrz
  simp only [Expr.subst_seq (by decide : "z" ≠ "_"),
    Expr.subst_deref, PureExpr.subst_var_self, PureExpr.subst_val,
    Expr.subst_write, Expr.subst_free]
  -- Read `*y` using `py ↦^{1/2} 42`
  have hread_y :
      Hoare (pointsTo px ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
          pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
          refEnd pz ((1 : ℚ≥0) / 2 / 2) px ∗
          pointsTo py ((1 : ℚ≥0) / 2) (.int 42) ∗
          refEnd py ((1 : ℚ≥0) / 2) px)
        (.deref (.val (.ptr py)))
        (fun _ ↦ pointsTo px ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
          pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
          refEnd pz ((1 : ℚ≥0) / 2 / 2) px ∗
          pointsTo py ((1 : ℚ≥0) / 2) (.int 42) ∗
          refEnd py ((1 : ℚ≥0) / 2) px) := by
    have hstep := hoare_frame_left
      (R := pointsTo px ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
        pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
        refEnd pz ((1 : ℚ≥0) / 2 / 2) px)
      (hoare_frame_right (R := refEnd py ((1 : ℚ≥0) / 2) px)
        (hoare_read_drop (p := py) (v := .int 42) h2 h2_le))
    simpa only [sepConj_assoc] using hstep
  refine hoare_seq (by simpa only [sepConj_assoc] using hread_y) (fun _ ↦ ?_)
  simp only [Expr.subst_seq_discard, Expr.subst_deref, PureExpr.subst_val]
  -- Read `*z` using `pz ↦^{1/4} 42`
  have hread_z :
      Hoare (pointsTo px ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
          pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
          refEnd pz ((1 : ℚ≥0) / 2 / 2) px ∗
          pointsTo py ((1 : ℚ≥0) / 2) (.int 42) ∗
          refEnd py ((1 : ℚ≥0) / 2) px)
        (.deref (.val (.ptr pz)))
        (fun _ ↦ pointsTo px ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
          pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
          refEnd pz ((1 : ℚ≥0) / 2 / 2) px ∗
          pointsTo py ((1 : ℚ≥0) / 2) (.int 42) ∗
          refEnd py ((1 : ℚ≥0) / 2) px) := by
    have hstep := hoare_frame_left
      (R := pointsTo px ((1 : ℚ≥0) / 2 / 2) (.int 42))
      (hoare_frame_right
        (R := refEnd pz ((1 : ℚ≥0) / 2 / 2) px ∗
          pointsTo py ((1 : ℚ≥0) / 2) (.int 42) ∗
          refEnd py ((1 : ℚ≥0) / 2) px)
        (hoare_read_drop (p := pz) (v := .int 42) h4 h4_le))
    simpa only [sepConj_assoc] using hstep
  refine hoare_seq hread_z (fun _ ↦ ?_)
  simp only [Expr.subst_seq_discard, Expr.subst_write, PureExpr.subst_val]
  -- End `y ⇑^{1/2} x`, merge `1/4 + 1/2 = 3/4`, end `z ⇑^{1/4} x`, merge `3/4 + 1/4 = 1`
  have hreassoc :
      pointsTo px ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
        pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
        refEnd pz ((1 : ℚ≥0) / 2 / 2) px ∗
        pointsTo py ((1 : ℚ≥0) / 2) (.int 42) ∗
        refEnd py ((1 : ℚ≥0) / 2) px =
      (pointsTo px ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
        (pointsTo py ((1 : ℚ≥0) / 2) (.int 42) ∗ refEnd py ((1 : ℚ≥0) / 2) px)) ∗
        (pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗ refEnd pz ((1 : ℚ≥0) / 2 / 2) px) := by
    rw [← sepConj_assoc (pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42)),
      sepConj_comm (pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗ refEnd pz ((1 : ℚ≥0) / 2 / 2) px),
      ← sepConj_assoc]
  have hvs_y :
      pointsTo px ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
        pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
        refEnd pz ((1 : ℚ≥0) / 2 / 2) px ∗
        pointsTo py ((1 : ℚ≥0) / 2) (.int 42) ∗
        refEnd py ((1 : ℚ≥0) / 2) px ⇛
      pointsTo px ((3 : ℚ≥0) / 4) (.int 42) ∗
        (pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗ refEnd pz ((1 : ℚ≥0) / 2 / 2) px) := by
    have hstep1 :
        (pointsTo px ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
          (pointsTo py ((1 : ℚ≥0) / 2) (.int 42) ∗ refEnd py ((1 : ℚ≥0) / 2) px)) ∗
          (pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗ refEnd pz ((1 : ℚ≥0) / 2 / 2) px) ⇛
        (pointsTo px ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗
          pointsTo px ((1 : ℚ≥0) / 2) (.int 42)) ∗
          (pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗ refEnd pz ((1 : ℚ≥0) / 2 / 2) px) :=
      viewShift_frame_right (viewShift_frame_left (ViewShift.refEnd h2 h2_le))
    refine ViewShift.trans (ViewShift.subset (by rw [hreassoc]; exact Assertion.subset_refl _))
      (ViewShift.trans hstep1 (ViewShift.subset ?_))
    rw [← pointsTo_add h4 h2, h142]
    exact Assertion.subset_refl _
  have hvs_z :
      pointsTo px ((3 : ℚ≥0) / 4) (.int 42) ∗
        (pointsTo pz ((1 : ℚ≥0) / 2 / 2) (.int 42) ∗ refEnd pz ((1 : ℚ≥0) / 2 / 2) px) ⇛
      pointsTo px 1 (.int 42) := by
    refine ViewShift.trans (viewShift_frame_left (ViewShift.refEnd h4 h4_le)) (ViewShift.subset ?_)
    rw [← pointsTo_add h34 h4, h3414]
    exact Assertion.subset_refl _
  refine hoare_pre_vs (ViewShift.trans hvs_y hvs_z) ?_
  refine hoare_seq Hoare.write (fun _ ↦ ?_)
  simp only [Expr.subst_free, PureExpr.subst_val]
  exact Hoare.free hown

/-- Section 4 (Recursive Freezing) derivation: confirms the
paper's observation that without recursive freezing, one can read a `&mut i32` pointer `p`
out of a shared reference `d : &&mut i32` and write `*p := 99` while `d` remains live. -/
theorem recursiveFreezingExample_derivable :
    Hoare emp recursiveFreezingExample (fun _ ↦ emp) := by
  unfold recursiveFreezingExample
  have h1 : (0 : ℚ≥0) < 1 := zero_lt_one
  have h1_le : (1 : ℚ≥0) ≤ 1 := le_rfl
  have h2 : (0 : ℚ≥0) < (1 : ℚ≥0) / (2 : ℚ≥0) := by norm_num
  have h2_le : (1 : ℚ≥0) / (2 : ℚ≥0) ≤ 1 := by qify; norm_num
  have h22 : (1 : ℚ≥0) / (2 : ℚ≥0) + (1 : ℚ≥0) / (2 : ℚ≥0) = 1 := by norm_num
  refine hoare_let_new fun pa hown_a ↦ ?_
  simp only [Expr.subst_letIn_ne (by decide : "b" ≠ "a"),
    Expr.subst_letIn_ne (by decide : "c" ≠ "a"),
    Expr.subst_letIn_ne (by decide : "d" ≠ "a"),
    Expr.subst_letIn_ne (by decide : "p" ≠ "a"),
    Expr.subst_mutBorrow, PureExpr.subst_var_self,
    Expr.subst_new, PureExpr.subst_var_ne (by decide : "b" ≠ "a"),
    Expr.subst_shrBorrow, PureExpr.subst_var_ne (by decide : "c" ≠ "a"),
    Expr.subst_deref, PureExpr.subst_var_ne (by decide : "d" ≠ "a"),
    Expr.subst_seq (by decide : "a" ≠ "_"),
    Expr.subst_write, PureExpr.subst_var_ne (by decide : "p" ≠ "a"),
    PureExpr.subst_val, Expr.subst_free]
  refine hoare_let_mutBorrow fun pb ↦ ?_
  simp only [Expr.subst_letIn_ne (by decide : "c" ≠ "b"),
    Expr.subst_letIn_ne (by decide : "d" ≠ "b"),
    Expr.subst_letIn_ne (by decide : "p" ≠ "b"),
    Expr.subst_new, PureExpr.subst_var_self,
    Expr.subst_shrBorrow, PureExpr.subst_var_ne (by decide : "c" ≠ "b"),
    Expr.subst_deref, PureExpr.subst_var_ne (by decide : "d" ≠ "b"),
    Expr.subst_seq (by decide : "b" ≠ "_"),
    Expr.subst_write, PureExpr.subst_var_ne (by decide : "p" ≠ "b"),
    PureExpr.subst_val, Expr.subst_free]
  -- Allocate `c := new(pb)` framing `pb ↦ 10 ∗ pb ⇑ pa`
  refine Hoare.letIn
    (hoare_pre_subset (by rw [emp_sepConj]; exact Assertion.subset_refl _)
      (hoare_frame_right (Hoare.new (.ptr pb))))
    (fun rc ↦ ?_)
  rw [ex_sepConj]
  refine Hoare.ex fun pc ↦ ?_
  rw [sepConj_assoc]
  refine hoare_pure_left fun ⟨hrc, hown_c⟩ ↦ ?_
  subst hrc
  simp only [Expr.subst_letIn_ne (by decide : "d" ≠ "c"),
    Expr.subst_letIn_ne (by decide : "p" ≠ "c"),
    Expr.subst_shrBorrow, PureExpr.subst_var_self,
    Expr.subst_deref, PureExpr.subst_var_ne (by decide : "d" ≠ "c"),
    Expr.subst_seq (by decide : "c" ≠ "_"),
    Expr.subst_write, PureExpr.subst_var_ne (by decide : "p" ≠ "c"),
    PureExpr.subst_val, Expr.subst_free]
  -- Shared borrow `d := &*pc` (`d : &&mut i32`)
  refine Hoare.letIn (hoare_frame_right (Hoare.shrBorrow h1 h1_le)) (fun rd ↦ ?_)
  rw [ex_sepConj]
  refine Hoare.ex fun pd ↦ ?_
  rw [sepConj_assoc]
  refine hoare_pure_left fun hrd ↦ ?_
  subst hrd
  simp only [Expr.subst_letIn_ne (by decide : "p" ≠ "d"),
    Expr.subst_deref, PureExpr.subst_var_self,
    Expr.subst_seq (by decide : "d" ≠ "_"),
    Expr.subst_write, PureExpr.subst_var_ne (by decide : "p" ≠ "d"),
    PureExpr.subst_val, Expr.subst_free]
  -- Read `p := *pd`, yielding `p = pb` while `pd` is still live
  have hread_d :
      Hoare (pointsTo pc ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          pointsTo pd ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          refEnd pd ((1 : ℚ≥0) / 2) pc ∗
          pointsTo pb 1 (.int 10) ∗ refEnd pb 1 pa)
        (.deref (.val (.ptr pd)))
        (fun rp ↦ pure (rp = .ptr pb) ∗
          pointsTo pc ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          pointsTo pd ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          refEnd pd ((1 : ℚ≥0) / 2) pc ∗
          pointsTo pb 1 (.int 10) ∗ refEnd pb 1 pa) := by
    have hstep := hoare_frame_left
      (R := pointsTo pc ((1 : ℚ≥0) / 2) (.ptr pb))
      (hoare_frame_right
        (R := refEnd pd ((1 : ℚ≥0) / 2) pc ∗ pointsTo pb 1 (.int 10) ∗ refEnd pb 1 pa)
        (Hoare.read (p := pd) (v := .ptr pb) h2 h2_le))
    refine hoare_post_subset (by simpa only [sepConj_assoc] using hstep) (fun rp h hm ↦ ?_)
    have heq :
        pointsTo pc ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          pointsTo pd ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          pure (rp = .ptr pb) ∗
          refEnd pd ((1 : ℚ≥0) / 2) pc ∗
          pointsTo pb 1 (.int 10) ∗ refEnd pb 1 pa =
        pure (rp = .ptr pb) ∗
          pointsTo pc ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          pointsTo pd ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          refEnd pd ((1 : ℚ≥0) / 2) pc ∗
          pointsTo pb 1 (.int 10) ∗ refEnd pb 1 pa := by
      ext h'
      simp only [mem_sepConj_iff, mem_pure_iff]
      constructor
      · rintro ⟨hv, h1', h2', rfl, hp1, hv₂, h3', h4', rfl, hp2, hv₃, h5', h6', rfl,
          ⟨rfl, hrp⟩, hrest⟩
        have hv₄ : (h3' + h6').Valid := fun c ↦ by
          have hle := hv₂ c
          rw [Finsupp.add_apply, zero_add] at hle
          exact hle
        have hv₅ : (h1' + (h3' + h6')).Valid := fun c ↦ by
          simpa [add_assoc] using hv c
        exact ⟨hv, 0, h1' + (h3' + h6'), by simp, ⟨rfl, hrp⟩, hv₅, h1', h3' + h6', rfl, hp1,
          hv₄, h3', h6', rfl, hp2, hrest⟩
      · rintro ⟨hv, h0, hrest, rfl, ⟨rfl, hrp⟩, hv₅, h1', h2', rfl, hp1, hv₄, h3', h4', rfl,
          hp2, h5⟩
        have hv₃ : (0 + h4').Valid := fun c ↦ by
          simpa using le_trans le_add_self (hv₄ c)
        have hv₂ : (h3' + (0 + h4')).Valid := fun c ↦ by
          simpa using hv₄ c
        exact ⟨hv, h1', h3' + (0 + h4'), by simp, hp1, hv₂, h3', 0 + h4', rfl, hp2,
          hv₃, 0, h4', rfl, ⟨rfl, hrp⟩, h5⟩
    rw [← heq]
    simpa only [sepConj_assoc] using hm
  refine Hoare.letIn (by simpa only [sepConj_assoc] using hread_d) (fun rp ↦ ?_)
  refine hoare_pure_left fun hrp ↦ ?_
  subst hrp
  simp only [Expr.subst_seq (by decide : "p" ≠ "_"),
    Expr.subst_write, PureExpr.subst_var_self, PureExpr.subst_val, Expr.subst_free]
  -- Write `*pb := 99` while `pd : &&mut i32` is STILL live!
  have hwrite_b :
      Hoare (pointsTo pc ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          pointsTo pd ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          refEnd pd ((1 : ℚ≥0) / 2) pc ∗
          pointsTo pb 1 (.int 10) ∗ refEnd pb 1 pa)
        (.write (.val (.ptr pb)) (.val (.int 99)))
        (fun _ ↦ pointsTo pc ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          pointsTo pd ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          refEnd pd ((1 : ℚ≥0) / 2) pc ∗
          pointsTo pb 1 (.int 99) ∗ refEnd pb 1 pa) := by
    have hstep := hoare_frame_left
      (R := pointsTo pc ((1 : ℚ≥0) / 2) (.ptr pb) ∗
        pointsTo pd ((1 : ℚ≥0) / 2) (.ptr pb) ∗
        refEnd pd ((1 : ℚ≥0) / 2) pc)
      (hoare_frame_right (R := refEnd pb 1 pa)
        (Hoare.write (p := pb) (v₀ := .int 10) (v := .int 99)))
    simpa only [sepConj_assoc] using hstep
  refine hoare_seq hwrite_b (fun _ ↦ ?_)
  simp only [Expr.subst_seq_discard, Expr.subst_free, PureExpr.subst_val]
  -- End `pd ⇑^{1/2} pc`, merge `pc ↦^1 pb`, free `pc`, end `pb ⇑^1 pa`, free `pa`
  have hvs_c :
      pointsTo pc ((1 : ℚ≥0) / 2) (.ptr pb) ∗
        pointsTo pd ((1 : ℚ≥0) / 2) (.ptr pb) ∗
        refEnd pd ((1 : ℚ≥0) / 2) pc ∗
        pointsTo pb 1 (.int 99) ∗ refEnd pb 1 pa ⇛
      pointsTo pc 1 (.ptr pb) ∗ (pointsTo pb 1 (.int 99) ∗ refEnd pb 1 pa) := by
    have hstep1 :
        pointsTo pc ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          ((pointsTo pd ((1 : ℚ≥0) / 2) (.ptr pb) ∗ refEnd pd ((1 : ℚ≥0) / 2) pc) ∗
            (pointsTo pb 1 (.int 99) ∗ refEnd pb 1 pa)) ⇛
        pointsTo pc ((1 : ℚ≥0) / 2) (.ptr pb) ∗
          (pointsTo pc ((1 : ℚ≥0) / 2) (.ptr pb) ∗
            (pointsTo pb 1 (.int 99) ∗ refEnd pb 1 pa)) :=
      viewShift_frame_left (viewShift_frame_right (ViewShift.refEnd h2 h2_le))
    refine ViewShift.trans
      (ViewShift.subset (by simp only [sepConj_assoc]; exact Assertion.subset_refl _))
      (ViewShift.trans hstep1 (ViewShift.subset ?_))
    rw [← sepConj_assoc, ← pointsTo_add h2 h2, h22]
    exact Assertion.subset_refl _
  refine hoare_pre_vs hvs_c ?_
  refine hoare_seq
    (hoare_post_subset (hoare_frame_right (Hoare.free hown_c))
      (fun _ ↦ by rw [emp_sepConj]; exact Assertion.subset_refl _))
    (fun _ ↦ ?_)
  simp only [Expr.subst_free, PureExpr.subst_val]
  refine hoare_pre_vs (ViewShift.refEnd h1 h1_le) ?_
  exact Hoare.free hown_a

/-- Safety corollary: `mutBorrowExample` evaluates safely from `MachineState.empty`. -/
theorem mutBorrowExample_safe :
    ∃ σ' v, σ'.WF ∧ Eval MachineState.empty mutBorrowExample σ' v ∧
      σ'.toFractionalHeap = 0 := by
  obtain ⟨σ', v, hσ', hev, hq⟩ := hoare_empty_safe mutBorrowExample_derivable
  exact ⟨σ', v, hσ', hev, (mem_emp_iff _).mp hq⟩

/-- Safety corollary: `sharedBorrowExample` evaluates safely from `MachineState.empty`. -/
theorem sharedBorrowExample_safe :
    ∃ σ' v, σ'.WF ∧ Eval MachineState.empty sharedBorrowExample σ' v ∧
      σ'.toFractionalHeap = 0 := by
  obtain ⟨σ', v, hσ', hev, hq⟩ := hoare_empty_safe sharedBorrowExample_derivable
  exact ⟨σ', v, hσ', hev, (mem_emp_iff _).mp hq⟩

/-- Safety corollary: `recursiveFreezingExample` evaluates safely from `MachineState.empty`. -/
theorem recursiveFreezingExample_safe :
    ∃ σ' v, σ'.WF ∧ Eval MachineState.empty recursiveFreezingExample σ' v ∧
      σ'.toFractionalHeap = 0 := by
  obtain ⟨σ', v, hσ', hev, hq⟩ := hoare_empty_safe recursiveFreezingExample_derivable
  exact ⟨σ', v, hσ', hev, (mem_emp_iff _).mp hq⟩

/-! ### General View-Shift Immutability Theorems (Section 3.2) -/

/-- Section 3.2 immutability theorem: whenever a framed resource `h_f` holds positive points-to
permission for a distinct live pointer `p' ≠ p` at the same address (`p'.address = p.address`),
no view shift from `P` can ever acquire full permission `pointsTo p 1 v₁ ∗ R` for `p`, so
`write` through `p` cannot be applied while the borrow `p'` remains live. -/
theorem shared_borrow_forbids_lender_write_vs {σ : MachineState} {h_p h_f : FractionalHeap}
    {P R : Assertion} {p p' : Pointer} {v' v₁ : Value}
    (hσ : σ.WF) (hp : h_p ∈ P) (hsplit : σ.toFractionalHeap = h_p + h_f)
    (haddr : p'.address = p.address) (hne : p' ≠ p)
    (hlive : 0 < h_f (.pointsTo p' v')) :
    ¬ (P ⇛ pointsTo p 1 v₁ ∗ R) := by
  intro hvs
  obtain ⟨σ', h_q, hσ', _, hq, hsplit'⟩ := viewShift_sound hvs σ h_p h_f hσ hp hsplit
  rw [mem_sepConj_iff] at hq
  obtain ⟨_, h₁, h₂, rfl, hpt, _⟩ := hq
  rw [mem_pointsTo_iff] at hpt
  obtain ⟨_, _, rfl⟩ := hpt
  have hp_eval := congrArg (fun f : FractionalHeap ↦ f (.pointsTo p v₁)) hsplit'
  rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.single_eq_same] at hp_eval
  have h1 : σ'.perm p = 1 := by
    apply le_antisymm (hσ'.perm_le_one p)
    split_ifs at hp_eval with hmem
    · qify at hp_eval ⊢
      linarith [NNRat.coe_nonneg (h₂ (.pointsTo p v₁)), NNRat.coe_nonneg (h_f (.pointsTo p v₁))]
    · qify at hp_eval
      linarith [NNRat.coe_nonneg (h₂ (.pointsTo p v₁)), NNRat.coe_nonneg (h_f (.pointsTo p v₁))]
  have hp'_eval := congrArg (fun f : FractionalHeap ↦ f (.pointsTo p' v')) hsplit'
  rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.add_apply] at hp'_eval
  have hp'_zero : σ'.perm p' = 0 := hσ'.perm_one_others_zero h1 haddr hne
  rw [hp'_zero, ite_self] at hp'_eval
  qify at hp'_eval hlive
  linarith [NNRat.coe_nonneg (Finsupp.single (Chunk.pointsTo p v₁) 1 (.pointsTo p' v')),
    NNRat.coe_nonneg (h₂ (.pointsTo p' v'))]

/-- Section 3.2 shared-reference immutability theorem: no view shift from a valid state can
ever grant full permission `pointsTo p 1 v₁ ∗ R` to a shared reference `p ∈ SharedRefs`. -/
theorem shared_ref_forbids_write_vs {σ : MachineState} {h_p h_f : FractionalHeap}
    {P R : Assertion} {p : Pointer} {v₁ : Value}
    (hσ : σ.WF) (hp : h_p ∈ P) (hsplit : σ.toFractionalHeap = h_p + h_f)
    (hshr : p.isSharedRef) :
    ¬ (P ⇛ pointsTo p 1 v₁ ∗ R) := by
  intro hvs
  obtain ⟨σ', h_q, hσ', _, hq, hsplit'⟩ := viewShift_sound hvs σ h_p h_f hσ hp hsplit
  rw [mem_sepConj_iff] at hq
  obtain ⟨_, h₁, h₂, rfl, hpt, _⟩ := hq
  rw [mem_pointsTo_iff] at hpt
  obtain ⟨_, _, rfl⟩ := hpt
  have hp_eval := congrArg (fun f : FractionalHeap ↦ f (.pointsTo p v₁)) hsplit'
  rw [MachineState.toFractionalHeap_pointsTo, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.single_eq_same] at hp_eval
  have hlt : σ'.perm p < 1 := hσ'.shared_perm_lt_one hshr
  split_ifs at hp_eval
  · qify at hp_eval hlt
    linarith [NNRat.coe_nonneg (h₂ (.pointsTo p v₁)), NNRat.coe_nonneg (h_f (.pointsTo p v₁))]
  · qify at hp_eval
    linarith [NNRat.coe_nonneg (h₂ (.pointsTo p v₁)), NNRat.coe_nonneg (h_f (.pointsTo p v₁))]

/-! ### Unprovability of Pointer-Aliasing Violations (Listing 1 & Sections 3, 3.2) -/

/-- Listing 1 (R) cannot evaluate safely from `MachineState.empty`: writing
`*x := 44` requires full permission on the owning pointer `x`, which permanently clears all
permissions and borrow edges for `y`, leaving `*y := 5` stuck. -/
theorem listing1_eval_impossible : ∀ σ' v, ¬ Eval MachineState.empty listing1 σ' v := by
  intro σ' v hev
  unfold listing1 at hev
  obtain ⟨σ₁, v₁, hev₁, hev₂⟩ := eval_letIn_inv hev
  obtain ⟨_, px, _, _, rfl, hown_x, _⟩ := eval_new_inv hev₁
  have hσ₁ : σ₁.WF := eval_wf MachineState.empty_wf hev₁
  simp only [Expr.subst_letIn_ne (by decide : "y" ≠ "x"), Expr.subst_mutBorrow,
    PureExpr.subst_var_self, Expr.subst_seq (by decide : "x" ≠ "_"),
    Expr.subst_write, PureExpr.subst_var_ne (by decide : "y" ≠ "x"),
    PureExpr.subst_val] at hev₂
  obtain ⟨σ₂, v₂, hev₃, hev₄⟩ := eval_letIn_inv hev₂
  obtain ⟨_, py, _, _, _, rfl, hmut_y, haddr_y, _⟩ := eval_mutBorrow_inv hev₃
  have hσ₂ : σ₂.WF := eval_wf hσ₁ hev₃
  simp only [Expr.subst_seq (by decide : "y" ≠ "_"), Expr.subst_write,
    PureExpr.subst_var_self, PureExpr.subst_val] at hev₄
  obtain ⟨σ₃, _, hev₅, hev₆⟩ := eval_letIn_inv hev₄
  have hσ₃ : σ₃.WF := eval_wf hσ₂ hev₅
  simp only [Expr.subst_seq_discard, Expr.subst_write, PureExpr.subst_val] at hev₆
  obtain ⟨σ₄, _, hev₇, hev₈⟩ := eval_letIn_inv hev₆
  obtain ⟨σw, hgs_pre, hperm_x, hmem_x, hgs_post, _⟩ := eval_write_inv hev₇
  have hσw : σw.WF := ghostSteps_wf hσ₃ hgs_pre
  have hne : py ≠ px := (Pointer.ne_of_isOwning_isMutRef hown_x hmut_y).symm
  have hnob_w := hσw.owning_perm_one_no_borrows hown_x hperm_x
  have hpy0_w : σw.perm py = 0 := hσw.perm_one_others_zero hperm_x haddr_y hne
  have hσw' : (σw.writeAddr px.address (.int 44)).WF := hσw.writeAddr (.int 44) hmem_x
  have hpres₁ := ghostSteps_preserve_addr_without_borrows hσw' hgs_post (a := px.address)
    (fun p₁ p₂ ha ↦ by rw [MachineState.writeAddr_borrows]; exact hnob_w p₁ p₂ ha)
  simp only [Expr.subst_write, PureExpr.subst_val] at hev₈
  obtain ⟨σf, hgs_f, hperm_y, _, _, _⟩ := eval_write_inv hev₈
  have hσ₄ : σ₄.WF := ghostSteps_wf hσw' hgs_post
  have hpres₂ := ghostSteps_preserve_addr_without_borrows hσ₄ hgs_f (a := px.address) hpres₁.1
  have hpy0_f : σf.perm py = 0 := by
    rw [hpres₂.2 py haddr_y, hpres₁.2 py haddr_y, MachineState.writeAddr_perm, hpy0_w]
  rw [hpy0_f] at hperm_y
  exact zero_ne_one hperm_y

/-- Listing 1 (R) has no derivation in the `λ_PA` Hoare logic for any
postcondition `Q`. -/
theorem listing1_not_derivable (Q : Value → Assertion) : ¬ Hoare emp listing1 Q := by
  intro hder
  obtain ⟨σ', v, _, hev, _⟩ := hoare_empty_safe hder
  exact listing1_eval_impossible σ' v hev

/-- Section 3.2 aliasing violation: mutating `*x := 44` permanently invalidates the shared
borrow `y := &*x`, making the subsequent read `*y` impossible to evaluate safely. -/
theorem sharedWriteWhileLiveExample_eval_impossible :
    ∀ σ' v, ¬ Eval MachineState.empty sharedWriteWhileLiveExample σ' v := by
  intro σ' v hev
  unfold sharedWriteWhileLiveExample at hev
  obtain ⟨σ₁, v₁, hev₁, hev₂⟩ := eval_letIn_inv hev
  obtain ⟨_, px, _, _, rfl, hown_x, _⟩ := eval_new_inv hev₁
  have hσ₁ : σ₁.WF := eval_wf MachineState.empty_wf hev₁
  simp only [Expr.subst_letIn_ne (by decide : "y" ≠ "x"), Expr.subst_shrBorrow,
    PureExpr.subst_var_self, Expr.subst_seq (by decide : "x" ≠ "_"),
    Expr.subst_write, PureExpr.subst_val, Expr.subst_deref,
    PureExpr.subst_var_ne (by decide : "y" ≠ "x")] at hev₂
  obtain ⟨σ₂, v₂, hev₃, hev₄⟩ := eval_letIn_inv hev₂
  obtain ⟨_, _, py, _, _, _, _, rfl, hshr_y, haddr_y, _⟩ := eval_shrBorrow_inv hev₃
  have hσ₂ : σ₂.WF := eval_wf hσ₁ hev₃
  simp only [Expr.subst_seq (by decide : "y" ≠ "_"), Expr.subst_write, PureExpr.subst_val,
    Expr.subst_deref, PureExpr.subst_var_self] at hev₄
  obtain ⟨σ₃, _, hev₅, hev₆⟩ := eval_letIn_inv hev₄
  obtain ⟨σw, hgs_pre, hperm_x, hmem_x, hgs_post, _⟩ := eval_write_inv hev₅
  have hσw : σw.WF := ghostSteps_wf hσ₂ hgs_pre
  have hne : py ≠ px := (Pointer.ne_of_isOwning_isSharedRef hown_x hshr_y).symm
  have hnob_w := hσw.owning_perm_one_no_borrows hown_x hperm_x
  have hpy0_w : σw.perm py = 0 := hσw.perm_one_others_zero hperm_x haddr_y hne
  have hσw' : (σw.writeAddr px.address (.int 44)).WF := hσw.writeAddr (.int 44) hmem_x
  have hpres₁ := ghostSteps_preserve_addr_without_borrows hσw' hgs_post (a := px.address)
    (fun p₁ p₂ ha ↦ by rw [MachineState.writeAddr_borrows]; exact hnob_w p₁ p₂ ha)
  simp only [Expr.subst_deref, PureExpr.subst_val] at hev₆
  obtain ⟨σf, hgs_f, hperm_y, _, _⟩ := eval_deref_inv hev₆
  have hσ₃ : σ₃.WF := ghostSteps_wf hσw' hgs_post
  have hpres₂ := ghostSteps_preserve_addr_without_borrows hσ₃ hgs_f (a := px.address) hpres₁.1
  have hpy0_f : σf.perm py = 0 := by
    rw [hpres₂.2 py haddr_y, hpres₁.2 py haddr_y, MachineState.writeAddr_perm, hpy0_w]
  rw [hpy0_f] at hperm_y
  exact (lt_irrefl 0) hperm_y

/-- `sharedWriteWhileLiveExample` has no Hoare derivation for any postcondition `Q`. -/
theorem sharedWriteWhileLiveExample_not_derivable (Q : Value → Assertion) :
    ¬ Hoare emp sharedWriteWhileLiveExample Q := by
  intro hder
  obtain ⟨σ', v, _, hev, _⟩ := hoare_empty_safe hder
  exact sharedWriteWhileLiveExample_eval_impossible σ' v hev

/-- Section 3.2 immutability violation: writing directly through a shared reference `y := &*x`
cannot evaluate safely because `y` always has permission strictly less than `1`. -/
theorem sharedWriteThroughRefExample_eval_impossible :
    ∀ σ' v, ¬ Eval MachineState.empty sharedWriteThroughRefExample σ' v := by
  intro σ' v hev
  unfold sharedWriteThroughRefExample at hev
  obtain ⟨σ₁, v₁, hev₁, hev₂⟩ := eval_letIn_inv hev
  obtain ⟨_, px, _, _, rfl, _, _⟩ := eval_new_inv hev₁
  have hσ₁ : σ₁.WF := eval_wf MachineState.empty_wf hev₁
  simp only [Expr.subst_letIn_ne (by decide : "y" ≠ "x"), Expr.subst_shrBorrow,
    PureExpr.subst_var_self, Expr.subst_write,
    PureExpr.subst_var_ne (by decide : "y" ≠ "x"), PureExpr.subst_val] at hev₂
  obtain ⟨σ₂, v₂, hev₃, hev₄⟩ := eval_letIn_inv hev₂
  obtain ⟨_, _, py, _, _, _, _, rfl, hshr_y, _, _⟩ := eval_shrBorrow_inv hev₃
  have hσ₂ : σ₂.WF := eval_wf hσ₁ hev₃
  simp only [Expr.subst_write, PureExpr.subst_var_self, PureExpr.subst_val] at hev₄
  obtain ⟨σw, hgs_pre, hperm_y, _, _, _⟩ := eval_write_inv hev₄
  have hσw : σw.WF := ghostSteps_wf hσ₂ hgs_pre
  have hlt : σw.perm py < 1 := hσw.shared_perm_lt_one hshr_y
  rw [hperm_y] at hlt
  exact (lt_irrefl 1) hlt

/-- `sharedWriteThroughRefExample` has no Hoare derivation for any postcondition `Q`. -/
theorem sharedWriteThroughRefExample_not_derivable (Q : Value → Assertion) :
    ¬ Hoare emp sharedWriteThroughRefExample Q := by
  intro hder
  obtain ⟨σ', v, _, hev, _⟩ := hoare_empty_safe hder
  exact sharedWriteThroughRefExample_eval_impossible σ' v hev

/-- Section 3 deallocation rule: freeing a mutable reference `y := &mut *x` is impossible
because `free` requires an owning pointer (`OwningPointers`). -/
theorem freeMutRefExample_eval_impossible :
    ∀ σ' v, ¬ Eval MachineState.empty freeMutRefExample σ' v := by
  intro σ' v hev
  unfold freeMutRefExample at hev
  obtain ⟨σ₁, v₁, hev₁, hev₂⟩ := eval_letIn_inv hev
  obtain ⟨_, px, _, _, rfl, _, _⟩ := eval_new_inv hev₁
  simp only [Expr.subst_letIn_ne (by decide : "y" ≠ "x"), Expr.subst_mutBorrow,
    PureExpr.subst_var_self, Expr.subst_free,
    PureExpr.subst_var_ne (by decide : "y" ≠ "x")] at hev₂
  obtain ⟨σ₂, v₂, hev₃, hev₄⟩ := eval_letIn_inv hev₂
  obtain ⟨_, py, _, _, _, rfl, hmut_y, _, _⟩ := eval_mutBorrow_inv hev₃
  simp only [Expr.subst_free, PureExpr.subst_var_self] at hev₄
  obtain ⟨_, _, hown_y, _, _, _, _⟩ := eval_free_inv hev₄
  exact Pointer.not_isMutRef_of_isOwning hown_y hmut_y

/-- `freeMutRefExample` has no Hoare derivation for any postcondition `Q`. -/
theorem freeMutRefExample_not_derivable (Q : Value → Assertion) :
    ¬ Hoare emp freeMutRefExample Q := by
  intro hder
  obtain ⟨σ', v, _, hev, _⟩ := hoare_empty_safe hder
  exact freeMutRefExample_eval_impossible σ' v hev

/-! ### Unconditional Non-Degenerate Joint Witness -/

/-- Unconditional non-degenerate witness inhabiting `MachineState.WF`, `ViewShift`, and the
exact Section 3.2 multi-borrow state (`x ↦^{1/4} 42`, `y ↦^{1/2} 42 ∗ y ⇑^{1/2} x`,
`z ↦^{1/4} 42 ∗ z ⇑^{1/4} x`), jointly demonstrating non-vacuity of `viewShift_sound`,
`hoare_sound`, and `shared_borrow_forbids_lender_write_vs`. -/
theorem nonvacuity_shared_borrow_state :
    ∃ (σ : MachineState) (px py pz : Pointer),
      σ.WF ∧ px.isOwning ∧ py.isSharedRef ∧ pz.isSharedRef ∧
        px ≠ py ∧ px ≠ pz ∧ py ≠ pz ∧
        σ.perm px = (1 : ℚ≥0) / (4 : ℚ≥0) ∧
        σ.perm py = (1 : ℚ≥0) / (2 : ℚ≥0) ∧
        σ.perm pz = (1 : ℚ≥0) / (4 : ℚ≥0) ∧
        σ.addrMass 0 = 1 ∧
        σ.toFractionalHeap ∈
          pointsTo px ((1 : ℚ≥0) / (4 : ℚ≥0)) (.int 42) ∗
            (pointsTo py ((1 : ℚ≥0) / (2 : ℚ≥0)) (.int 42) ∗
              refEnd py ((1 : ℚ≥0) / (2 : ℚ≥0)) px) ∗
            (pointsTo pz ((1 : ℚ≥0) / (4 : ℚ≥0)) (.int 42) ∗
              refEnd pz ((1 : ℚ≥0) / (4 : ℚ≥0)) px) := by
  set σ₀ := MachineState.empty
  set σ₁ := σ₀.alloc (.int 42)
  set px := σ₀.freshOwningPtr
  set σ₂ := σ₁.doShrBorrow px 1
  set py := σ₁.freshShrPtr px.address
  set σ₃ := σ₂.doShrBorrow px ((1 : ℚ≥0) / (2 : ℚ≥0))
  set pz := σ₂.freshShrPtr px.address
  have hσ₁ : σ₁.WF := MachineState.empty_wf.alloc (.int 42)
  have hpx_perm1 : σ₁.perm px = 1 := by
    simp [σ₁, σ₀, px]
  have hpx_mem1 : σ₁.mem px.address = some (.int 42) := by
    simp [σ₁, σ₀, px]
  have hσ₂ : σ₂.WF := hσ₁.doShrBorrow zero_lt_one (by rw [hpx_perm1])
  have hpy_ne_px : py ≠ px :=
    (Pointer.ne_of_isOwning_isSharedRef σ₀.freshOwningPtr_isOwning
      (σ₁.freshShrPtr_isSharedRef _)).symm
  have hpx_perm2 : σ₂.perm px = (1 : ℚ≥0) / (2 : ℚ≥0) := by
    rw [MachineState.doShrBorrow_perm, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_apply, Finsupp.single_apply, hpx_perm1]
    rw [show σ₁.freshShrPtr px.address = py from rfl]
    simp only [↓reduceIte, hpy_ne_px, add_zero]
    exact tsub_eq_of_eq_add (by norm_num)
  have hpy_perm2 : σ₂.perm py = (1 : ℚ≥0) / (2 : ℚ≥0) := by
    have hpy0 : σ₁.perm py = 0 :=
      hσ₁.fresh_perm_zero (p := py) (by simp [py])
    rw [MachineState.doShrBorrow_perm, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_apply, Finsupp.single_apply, hpy0]
    rw [show σ₁.freshShrPtr px.address = py from rfl]
    simp [Ne.symm hpy_ne_px]
  have hσ₃ : σ₃.WF := hσ₂.doShrBorrow (by norm_num) (by rw [hpx_perm2])
  have hpz_ne_px : pz ≠ px :=
    (Pointer.ne_of_isOwning_isSharedRef σ₀.freshOwningPtr_isOwning
      (σ₂.freshShrPtr_isSharedRef _)).symm
  have hpz_ne_py : pz ≠ py := by
    intro h
    have hid := congrArg (fun p ↦ p.prov.id) h
    have h1 : pz.prov.id = 2 := by simp [pz, σ₂, σ₁, σ₀]
    have h2 : py.prov.id = 1 := by simp [py, σ₁, σ₀]
    omega
  have hpx_perm3 : σ₃.perm px = (1 : ℚ≥0) / (4 : ℚ≥0) := by
    rw [MachineState.doShrBorrow_perm, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_apply, Finsupp.single_apply, hpx_perm2]
    rw [show σ₂.freshShrPtr px.address = pz from rfl]
    simp only [↓reduceIte, hpz_ne_px, add_zero]
    exact tsub_eq_of_eq_add (by norm_num)
  have hpy_perm3 : σ₃.perm py = (1 : ℚ≥0) / (2 : ℚ≥0) := by
    rw [MachineState.doShrBorrow_perm, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_apply, Finsupp.single_apply, hpy_perm2]
    rw [show σ₂.freshShrPtr px.address = pz from rfl]
    simp [Ne.symm hpy_ne_px, hpz_ne_py]
  have hpz_perm3 : σ₃.perm pz = (1 : ℚ≥0) / (4 : ℚ≥0) := by
    have hpz0 : σ₂.perm pz = 0 :=
      hσ₂.fresh_perm_zero (p := pz) (by simp [pz])
    rw [MachineState.doShrBorrow_perm, Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_apply, Finsupp.single_apply, hpz0]
    rw [show σ₂.freshShrPtr px.address = pz from rfl]
    simp only [Ne.symm hpz_ne_px, ↓reduceIte, tsub_zero, zero_add]
    norm_num
  have hmass : σ₃.addrMass 0 = 1 := by
    rw [hσ₃.addrMass_eq 0]
    simp [σ₃, σ₂, σ₁, σ₀]
  have hheap1 : σ₁.toFractionalHeap = Finsupp.single (.pointsTo px (.int 42)) 1 + 0 := by
    rw [MachineState.empty_wf.alloc_toFractionalHeap (.int 42), MachineState.empty_toFractionalHeap]
  have hheap2 :
      σ₂.toFractionalHeap =
        Finsupp.single (.pointsTo px (.int 42)) ((1 : ℚ≥0) / 2) +
          (Finsupp.single (.pointsTo py (.int 42)) ((1 : ℚ≥0) / 2) +
            Finsupp.single (.refEnd py px) ((1 : ℚ≥0) / 2)) := by
    have h := hσ₁.doShrBorrow_toFractionalHeap (q := 1) zero_lt_one hpx_mem1 hheap1
    simpa [σ₂, py, add_assoc] using h
  have hheap3 :
      σ₃.toFractionalHeap =
        Finsupp.single (.pointsTo px (.int 42)) ((1 : ℚ≥0) / 4) +
          ((Finsupp.single (.pointsTo py (.int 42)) ((1 : ℚ≥0) / 2) +
              Finsupp.single (.refEnd py px) ((1 : ℚ≥0) / 2)) +
            (Finsupp.single (.pointsTo pz (.int 42)) ((1 : ℚ≥0) / 4) +
              Finsupp.single (.refEnd pz px) ((1 : ℚ≥0) / 4))) := by
    have hmem2 : σ₂.mem px.address = some (.int 42) := by
      rw [MachineState.doShrBorrow_mem]; exact hpx_mem1
    have h := hσ₂.doShrBorrow_toFractionalHeap (q := (1 : ℚ≥0) / 2) (by norm_num) hmem2 hheap2
    have hdiv : ((1 : ℚ≥0) / (2 : ℚ≥0)) / (2 : ℚ≥0) = (1 : ℚ≥0) / (4 : ℚ≥0) := by norm_num
    rw [hdiv] at h
    rw [h]
    change _ + _ + _ + _ = _
    ac_rfl
  refine ⟨σ₃, px, py, pz, hσ₃, σ₀.freshOwningPtr_isOwning,
    σ₁.freshShrPtr_isSharedRef _, σ₂.freshShrPtr_isSharedRef _,
    Ne.symm hpy_ne_px, Ne.symm hpz_ne_px, Ne.symm hpz_ne_py,
    hpx_perm3, hpy_perm3, hpz_perm3, hmass, ?_⟩
  have hvalid : σ₃.toFractionalHeap.Valid := hσ₃.toFractionalHeap_valid
  have hvalid₁ :
      FractionalHeap.Valid
        ((Finsupp.single (Chunk.pointsTo py (.int 42)) ((1 : ℚ≥0) / 2) +
            Finsupp.single (Chunk.refEnd py px) ((1 : ℚ≥0) / 2)) +
          (Finsupp.single (Chunk.pointsTo pz (.int 42)) ((1 : ℚ≥0) / 4) +
            Finsupp.single (Chunk.refEnd pz px) ((1 : ℚ≥0) / 4))) := fun c ↦ by
    have hle := hvalid c
    rw [hheap3, Finsupp.add_apply] at hle
    exact le_trans le_add_self hle
  have hvalid₂ :
      FractionalHeap.Valid
        (Finsupp.single (Chunk.pointsTo py (.int 42)) ((1 : ℚ≥0) / 2) +
          Finsupp.single (Chunk.refEnd py px) ((1 : ℚ≥0) / 2)) := fun c ↦ by
    have hle := hvalid₁ c
    rw [Finsupp.add_apply] at hle
    exact le_trans le_self_add hle
  have hvalid₃ :
      FractionalHeap.Valid
        (Finsupp.single (Chunk.pointsTo pz (.int 42)) ((1 : ℚ≥0) / 4) +
          Finsupp.single (Chunk.refEnd pz px) ((1 : ℚ≥0) / 4)) := fun c ↦ by
    have hle := hvalid₁ c
    rw [Finsupp.add_apply] at hle
    exact le_trans le_add_self hle
  rw [hheap3, mem_sepConj_iff]
  refine ⟨by rw [← hheap3]; exact hvalid, _, _, rfl,
    single_mem_pointsTo (by norm_num) (by qify; norm_num), ?_⟩
  rw [mem_sepConj_iff]
  refine ⟨hvalid₁, _, _, rfl, ?_, ?_⟩
  · rw [mem_sepConj_iff]
    exact ⟨hvalid₂, _, _, rfl, single_mem_pointsTo (by norm_num) (by qify; norm_num),
      single_mem_refEnd (by norm_num) (by qify; norm_num)⟩
  · rw [mem_sepConj_iff]
    exact ⟨hvalid₃, _, _, rfl, single_mem_pointsTo (by norm_num) (by qify; norm_num),
      single_mem_refEnd (by norm_num) (by qify; norm_num)⟩

end Papers.arxiv_2603_28326

end
