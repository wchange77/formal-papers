module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Wils, Bart Jacobs, "Certifying C
   program correctness with respect to CH2O with VeriFast", arXiv:2308.15567,
   https://arxiv.org/abs/2308.15567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Perm.Basic
public import Papers.arxiv_2308_15567.CH2OCBSem
public import Papers.arxiv_2308_15567.VfcxCBSem
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Insert

/-!
# Soundness Bridges: VeriFast `cbsem` → CH2O Big-Step → CH2O Small-Step

This module formalizes Sections 4.2 and 4.3 of Stefan Wils and Bart Jacobs,
*"Certifying C program correctness with respect to CH2O with VeriFast"* (`arXiv:2308.15567`).

## Main definitions

- `StoreRel`: inductive relation between VeriFast Cx stores and CH2O big-step stores
  (`store_rel`, `main.tex:695-704`).
- `ExprRelInt`, `ExprRelBool`, `StmtRel`: inductive AST relations linking VeriFast Cx
  expressions and statements to CH2O Core C (`def:vfcx_cbsem__ch2o_cbsem.stmt_rel`,
  `main.tex:706-731`).

## Main results

- `vfcx_cbsem_to_ch2o_cbsem_exec_func`: soundness of `cbsem` with respect to CH2O big-step
  semantics for functions (`thm:vfcx_cbsem__ch2o_cbsem.exec_func`, `main.tex:734-747`).
- `vfcx_cbsem_to_ch2o_cbsem_exec_prog`: soundness of `cbsem` with respect to CH2O big-step
  semantics for programs (`thm:vfcx_cbsem__ch2o_cbsem.exec_prog`, `main.tex:749-759`).
- `ch2o_cbsem_to_ch2o_rs_exec_func`: soundness of CH2O big-step semantics with respect to CH2O
  Core C small-step semantics for functions (`thm:ch2o_cbsem__ch2o_rs.exec_func`,
  `main.tex:797-806`).
- `ch2o_cbsem_to_ch2o_rs_exec_prog`: soundness of CH2O big-step semantics with respect to CH2O
  Core C small-step semantics for programs (`thm:ch2o_cbsem__ch2o_rs.exec_prog`,
  `main.tex:831-840`).
- `vfcx_symexec_to_ch2o_rs_exec_prog`: full end-to-end certificate soundness chain linking
  VeriFast symbolic execution directly to CH2O Core C small-step correctness
  (Section 2.4.5, `main.tex:356-399`).
-/

public section

namespace Papers.arxiv_2308_15567

/-! ### Store, Expression, and Statement Relations (`Section 4.2`) -/

/-- Inductive relation `store_rel` linking a VeriFast Cx store (`VfcxStore`) and a CH2O
big-step store (`CH2OStore`) along the list `xs` of declared local variables
(`main.tex:695-704`). Constructor `push` reflects that VeriFast Cx has no uninitialized
variables. -/
inductive StoreRel : List String → VfcxStore → CH2OStore → Prop where
  | nil : StoreRel [] VfcxStore.empty []
  | push {x : String} {xs : List String} {σv : VfcxStore} {σh : CH2OStore} {z : ℤ} :
      x ∉ xs → StoreRel xs σv σh →
      StoreRel (x :: xs) (σv.insert x z) (some z :: σh)

/-- `StoreRel` implies `xs` has no duplicates. -/
theorem StoreRel.nodup {xs : List String} {σv : VfcxStore} {σh : CH2OStore}
    (h : StoreRel xs σv σh) : xs.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | push hx _ ih => exact List.nodup_cons.mpr ⟨hx, ih⟩

/-- `StoreRel` preserves store length against the declared variable list `xs`. -/
theorem StoreRel.length_eq {xs : List String} {σv : VfcxStore} {σh : CH2OStore}
    (h : StoreRel xs σv σh) : σh.length = xs.length := by
  induction h with
  | nil => rfl
  | push _ _ ih => simp [ih]

/-- `StoreRel` equates `σv.dom` with `xs.toFinset`. -/
theorem StoreRel.dom_eq {xs : List String} {σv : VfcxStore} {σh : CH2OStore}
    (h : StoreRel xs σv σh) : σv.dom = xs.toFinset := by
  induction h with
  | nil => simp
  | push _ _ ih => simp [ih]

/-- Lookup agreement under `StoreRel`: if `xs[i]? = some x` and `σv.lookup x = some z`, then
`σh[i]? = some (σv.lookup x)`. -/
theorem StoreRel.lookup_eq {xs : List String} {σv : VfcxStore} {σh : CH2OStore}
    (h : StoreRel xs σv σh) {i : ℕ} {x : String} (hi : xs[i]? = some x) :
    σh[i]? = some (σv.lookup x) := by
  induction h generalizing i with
  | nil => simp at hi
  | push hx hrel ih =>
    rename_i x0 xs' σv' σh' z0
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi ⊢
      have hne : x ≠ x0 := fun heq => hx (heq ▸ List.mem_of_getElem? hi)
      rw [VfcxStore.lookup_insert_of_ne _ hne]
      exact ih hi

/-- Updating variable `xs[i] = x` in `σv` corresponds to `σh.set i (some z)` under `StoreRel`. -/
theorem StoreRel.update {xs : List String} {σv : VfcxStore} {σh : CH2OStore}
    (h : StoreRel xs σv σh) {i : ℕ} {x : String} (hi : xs[i]? = some x) (z : ℤ) :
    StoreRel xs (σv.insert x z) (σh.set i (some z)) := by
  induction h generalizing i with
  | nil => simp at hi
  | push hx hrel ih =>
    rename_i x0 xs' σv' σh' z0
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hins : (σv'.insert x0 z0).insert x0 z = σv'.insert x0 z := by
        apply VfcxStore.ext_lookup
        intro y
        by_cases hyx : y = x0
        · subst hyx; simp
        · simp [hyx]
      rw [hins, List.set_cons_zero]
      exact .push hx hrel
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi
      have hne : x ≠ x0 := fun heq => hx (heq ▸ List.mem_of_getElem? hi)
      have hcomm : (σv'.insert x0 z0).insert x z = (σv'.insert x z).insert x0 z0 := by
        apply VfcxStore.ext_lookup
        intro y
        by_cases hyx : y = x
        · subst hyx; simp [hne]
        · by_cases hyx0 : y = x0
          · subst hyx0; simp [hyx]
          · simp [hyx, hyx0]
      rw [hcomm, List.set_cons_succ]
      exact .push hx (ih hi)

/-- Popping the head variable of `StoreRel (x :: xs) σv σh` via `σv.delete x` and `σh.tail`. -/
theorem StoreRel.pop {x : String} {xs : List String} {σv : VfcxStore} {σh : CH2OStore}
    (h : StoreRel (x :: xs) σv σh) :
    ∃ o σh', σh = o :: σh' ∧ StoreRel xs (σv.delete x) σh' := by
  cases h with
  | push hx hrel =>
    rename_i σv' σh' z
    have hxdom : x ∉ σv'.dom := by
      rw [hrel.dom_eq]
      simpa using hx
    refine ⟨some z, σh', rfl, ?_⟩
    rw [VfcxStore.delete_insert_of_notMem hxdom z]
    exact hrel

/-- Constructing a VeriFast store `σv` related to any typed CH2O store `σh` for a duplicate-free
parameter list `ys`. -/
theorem exists_storeRel_of_typed {K : Arch} {ys : List String} {σh : CH2OStore}
    (hnd : ys.Nodup) (hlen : σh.length = ys.length) (htyp : CH2OStoreTyped K σh) :
    ∃ σv : VfcxStore, StoreRel ys σv σh ∧ σv.wb K := by
  induction ys generalizing σh with
  | nil =>
    cases σh with
    | nil => exact ⟨VfcxStore.empty, .nil, VfcxStore.wb_empty K⟩
    | cons _ _ => simp at hlen
  | cons y ys' ih =>
    cases σh with
    | nil => simp at hlen
    | cons o σh' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.nodup_cons] at hnd
      obtain ⟨z, rfl, hzr⟩ := htyp.mem List.mem_cons_self
      have htyp' : CH2OStoreTyped K σh' :=
        CH2OStoreTyped.of_forall fun o' ho' => htyp.mem (List.mem_cons_of_mem _ ho')
      obtain ⟨σv', hrel', hwb'⟩ := ih hnd.2 hlen htyp'
      exact ⟨σv'.insert y z, .push hnd.1 hrel', VfcxStore.wb_insert hwb' hzr⟩

/-- Arithmetic expression relation `expr_rel_int` between VeriFast Cx and CH2O Core C
(`main.tex:706`). -/
inductive ExprRelInt : List String → VfcxExpr → CExpr → Prop where
  | int {xs : List String} {z : ℤ} :
      ExprRelInt xs (.eInt z) (.eVal (.vInt z))
  | var {xs : List String} {i : ℕ} {x : String} :
      xs[i]? = some x → ExprRelInt xs (.eVar x) (.eLoad (.eVar i))
  | neg {xs : List String} {ev : VfcxExpr} {eh : CExpr} :
      ExprRelInt xs ev eh → ExprRelInt xs (.eUnOp .neg ev) (.eUnOp .neg eh)
  | add {xs : List String} {e1v e2v : VfcxExpr} {e1h e2h : CExpr} :
      ExprRelInt xs e1v e1h → ExprRelInt xs e2v e2h →
      ExprRelInt xs (.eBinOp .add e1v e2v) (.eBinOp .add e1h e2h)
  | sub {xs : List String} {e1v e2v : VfcxExpr} {e1h e2h : CExpr} :
      ExprRelInt xs e1v e1h → ExprRelInt xs e2v e2h →
      ExprRelInt xs (.eBinOp .sub e1v e2v) (.eBinOp .sub e1h e2h)
  | mul {xs : List String} {e1v e2v : VfcxExpr} {e1h e2h : CExpr} :
      ExprRelInt xs e1v e1h → ExprRelInt xs e2v e2h →
      ExprRelInt xs (.eBinOp .mul e1v e2v) (.eBinOp .mul e1h e2h)
  | div {xs : List String} {e1v e2v : VfcxExpr} {e1h e2h : CExpr} :
      ExprRelInt xs e1v e1h → ExprRelInt xs e2v e2h →
      ExprRelInt xs (.eBinOp .div e1v e2v) (.eBinOp .div e1h e2h)
  | mod {xs : List String} {e1v e2v : VfcxExpr} {e1h e2h : CExpr} :
      ExprRelInt xs e1v e1h → ExprRelInt xs e2v e2h →
      ExprRelInt xs (.eBinOp .mod e1v e2v) (.eBinOp .mod e1h e2h)

/-- Boolean/comparison expression relation `expr_rel_bool` between VeriFast Cx and CH2O Core C
(`main.tex:706`). -/
inductive ExprRelBool : List String → VfcxExpr → CExpr → Prop where
  | boolTrue {xs : List String} :
      ExprRelBool xs (.eBool true) (.eVal (.vInt 1))
  | boolFalse {xs : List String} :
      ExprRelBool xs (.eBool false) (.eVal (.vInt 0))
  | intLit {xs : List String} {z : ℤ} :
      ExprRelBool xs (.eInt z) (.eVal (.vInt z))
  | not {xs : List String} {ev : VfcxExpr} {eh : CExpr} :
      ExprRelBool xs ev eh → ExprRelBool xs (.eUnOp .not ev) (.eUnOp .not eh)
  | eq {xs : List String} {e1v e2v : VfcxExpr} {e1h e2h : CExpr} :
      ExprRelInt xs e1v e1h → ExprRelInt xs e2v e2h →
      ExprRelBool xs (.eBinOp .eq e1v e2v) (.eBinOp .eq e1h e2h)
  | ne {xs : List String} {e1v e2v : VfcxExpr} {e1h e2h : CExpr} :
      ExprRelInt xs e1v e1h → ExprRelInt xs e2v e2h →
      ExprRelBool xs (.eBinOp .ne e1v e2v) (.eBinOp .ne e1h e2h)
  | lt {xs : List String} {e1v e2v : VfcxExpr} {e1h e2h : CExpr} :
      ExprRelInt xs e1v e1h → ExprRelInt xs e2v e2h →
      ExprRelBool xs (.eBinOp .lt e1v e2v) (.eBinOp .lt e1h e2h)
  | le {xs : List String} {e1v e2v : VfcxExpr} {e1h e2h : CExpr} :
      ExprRelInt xs e1v e1h → ExprRelInt xs e2v e2h →
      ExprRelBool xs (.eBinOp .le e1v e2v) (.eBinOp .le e1h e2h)
  | gt {xs : List String} {e1v e2v : VfcxExpr} {e1h e2h : CExpr} :
      ExprRelInt xs e1v e1h → ExprRelInt xs e2v e2h →
      ExprRelBool xs (.eBinOp .gt e1v e2v) (.eBinOp .gt e1h e2h)
  | ge {xs : List String} {e1v e2v : VfcxExpr} {e1h e2h : CExpr} :
      ExprRelInt xs e1v e1h → ExprRelInt xs e2v e2h →
      ExprRelBool xs (.eBinOp .ge e1v e2v) (.eBinOp .ge e1h e2h)

/-- Simulation lemma for `ExprRelInt`: successful VeriFast integer evaluation implies
matching `CH2OEval`. -/
theorem exprRelInt_eval {K : Arch} {xs : List String} {σv : VfcxStore} {σh : CH2OStore}
    {ev : VfcxExpr} {eh : CExpr} {z : ℤ}
    (hstore : StoreRel xs σv σh) (hrel : ExprRelInt xs ev eh)
    (heval : vfcxEvalInt K σv ev = some z) : CH2OEval K σh eh z := by
  induction hrel generalizing z with
  | @int w =>
    rw [vfcxEvalInt_eInt] at heval
    by_cases hr : K.inRange w
    · simp only [hr, ↓reduceIte, Option.some.injEq] at heval
      subst heval; exact .val hr
    · simp [hr] at heval
  | @var i x hi =>
    rw [vfcxEvalInt_eVar] at heval
    cases hlk : σv.lookup x with
    | none => rw [hlk] at heval; cases heval
    | some w =>
      rw [hlk] at heval
      dsimp only at heval
      by_cases hr : K.inRange w
      · simp only [hr, ↓reduceIte, Option.some.injEq] at heval
        subst heval
        have hσh := hstore.lookup_eq hi
        rw [hlk] at hσh
        exact .var hσh hr
      · simp [hr] at heval
  | @neg ev' _ _ ih =>
    rw [vfcxEvalInt_eUnOp_neg] at heval
    cases h1 : vfcxEvalInt K σv ev' with
    | none => rw [h1] at heval; cases heval
    | some w =>
      rw [h1] at heval
      exact .unOp .neg (ih h1) heval
  | @add e1v e2v _ _ _ _ ih1 ih2 =>
    rw [vfcxEvalInt_eBinOp_add] at heval
    cases h1 : vfcxEvalInt K σv e1v with
    | none => rw [h1] at heval; cases heval
    | some w1 =>
      cases h2 : vfcxEvalInt K σv e2v with
      | none => rw [h1, h2] at heval; cases heval
      | some w2 =>
        rw [h1, h2] at heval
        exact .binOp .add (ih1 h1) (ih2 h2) heval
  | @sub e1v e2v _ _ _ _ ih1 ih2 =>
    rw [vfcxEvalInt_eBinOp_sub] at heval
    cases h1 : vfcxEvalInt K σv e1v with
    | none => rw [h1] at heval; cases heval
    | some w1 =>
      cases h2 : vfcxEvalInt K σv e2v with
      | none => rw [h1, h2] at heval; cases heval
      | some w2 =>
        rw [h1, h2] at heval
        exact .binOp .sub (ih1 h1) (ih2 h2) heval
  | @mul e1v e2v _ _ _ _ ih1 ih2 =>
    rw [vfcxEvalInt_eBinOp_mul] at heval
    cases h1 : vfcxEvalInt K σv e1v with
    | none => rw [h1] at heval; cases heval
    | some w1 =>
      cases h2 : vfcxEvalInt K σv e2v with
      | none => rw [h1, h2] at heval; cases heval
      | some w2 =>
        rw [h1, h2] at heval
        exact .binOp .mul (ih1 h1) (ih2 h2) heval
  | @div e1v e2v _ _ _ _ ih1 ih2 =>
    rw [vfcxEvalInt_eBinOp_div] at heval
    cases h1 : vfcxEvalInt K σv e1v with
    | none => rw [h1] at heval; cases heval
    | some w1 =>
      cases h2 : vfcxEvalInt K σv e2v with
      | none => rw [h1, h2] at heval; cases heval
      | some w2 =>
        rw [h1, h2] at heval
        exact .binOp .div (ih1 h1) (ih2 h2) heval
  | @mod e1v e2v _ _ _ _ ih1 ih2 =>
    rw [vfcxEvalInt_eBinOp_mod] at heval
    cases h1 : vfcxEvalInt K σv e1v with
    | none => rw [h1] at heval; cases heval
    | some w1 =>
      cases h2 : vfcxEvalInt K σv e2v with
      | none => rw [h1, h2] at heval; cases heval
      | some w2 =>
        rw [h1, h2] at heval
        exact .binOp .mod (ih1 h1) (ih2 h2) heval

/-- Simulation lemma for `ExprRelBool`: successful VeriFast boolean evaluation yields a
matching CH2O integer value (`z ≠ 0 ↔ b = true`). -/
theorem exprRelBool_eval {K : Arch} {xs : List String} {σv : VfcxStore} {σh : CH2OStore}
    {ev : VfcxExpr} {eh : CExpr} {b : Bool}
    (hstore : StoreRel xs σv σh) (hrel : ExprRelBool xs ev eh)
    (heval : vfcxEvalBool K σv ev = some b) :
    ∃ z, CH2OEval K σh eh z ∧ (z ≠ 0 ↔ b = true) := by
  induction hrel generalizing b with
  | boolTrue =>
    rw [vfcxEvalBool_eBool] at heval; cases heval
    exact ⟨1, .val K.inRange_one, by simp⟩
  | boolFalse =>
    rw [vfcxEvalBool_eBool] at heval; cases heval
    exact ⟨0, .val K.inRange_zero, by simp⟩
  | @intLit w =>
    rw [vfcxEvalBool_eInt] at heval
    by_cases hr : K.inRange w
    · simp only [hr, ↓reduceIte, Option.some.injEq] at heval
      subst heval
      exact ⟨w, .val hr, by simp⟩
    · simp [hr] at heval
  | @not ev' _ _ ih =>
    rw [vfcxEvalBool_eUnOp_not] at heval
    cases h1 : vfcxEvalBool K σv ev' with
    | none => rw [h1] at heval; cases heval
    | some b1 =>
      rw [h1] at heval
      cases heval
      obtain ⟨z1, hz1, hiff⟩ := ih h1
      refine ⟨if z1 = 0 then 1 else 0, .unOp .not hz1 (evalCUnOp_not_of_inRange hz1.inRange), ?_⟩
      by_cases hz0 : z1 = 0
      · simp only [hz0, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, true_iff]
        cases b1 with
        | false => rfl
        | true => exact False.elim ((hiff.mpr rfl) hz0)
      · simp only [hz0, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
        cases b1 with
        | true => simp
        | false => exact False.elim (by have := hiff.mp hz0; cases this)
  | @eq e1v e2v _ _ h1 h2 =>
    rw [vfcxEvalBool_eBinOp_eq] at heval
    cases he1 : vfcxEvalInt K σv e1v with
    | none => rw [he1] at heval; cases heval
    | some z1 =>
      cases he2 : vfcxEvalInt K σv e2v with
      | none => rw [he1, he2] at heval; cases heval
      | some z2 =>
        rw [he1, he2] at heval; cases heval
        have hc1 := exprRelInt_eval hstore h1 he1
        have hc2 := exprRelInt_eval hstore h2 he2
        refine ⟨if z1 = z2 then 1 else 0,
          .binOp .eq hc1 hc2 (evalCBinOp_eq_of_inRange hc1.inRange hc2.inRange), ?_⟩
        by_cases hcmp : z1 = z2 <;> simp [hcmp]
  | @ne e1v e2v _ _ h1 h2 =>
    rw [vfcxEvalBool_eBinOp_ne] at heval
    cases he1 : vfcxEvalInt K σv e1v with
    | none => rw [he1] at heval; cases heval
    | some z1 =>
      cases he2 : vfcxEvalInt K σv e2v with
      | none => rw [he1, he2] at heval; cases heval
      | some z2 =>
        rw [he1, he2] at heval; cases heval
        have hc1 := exprRelInt_eval hstore h1 he1
        have hc2 := exprRelInt_eval hstore h2 he2
        refine ⟨if z1 ≠ z2 then 1 else 0,
          .binOp .ne hc1 hc2 (evalCBinOp_ne_of_inRange hc1.inRange hc2.inRange), ?_⟩
        by_cases hcmp : z1 = z2 <;> simp [hcmp]
  | @lt e1v e2v _ _ h1 h2 =>
    rw [vfcxEvalBool_eBinOp_lt] at heval
    cases he1 : vfcxEvalInt K σv e1v with
    | none => rw [he1] at heval; cases heval
    | some z1 =>
      cases he2 : vfcxEvalInt K σv e2v with
      | none => rw [he1, he2] at heval; cases heval
      | some z2 =>
        rw [he1, he2] at heval; cases heval
        have hc1 := exprRelInt_eval hstore h1 he1
        have hc2 := exprRelInt_eval hstore h2 he2
        refine ⟨if z1 < z2 then 1 else 0,
          .binOp .lt hc1 hc2 (evalCBinOp_lt_of_inRange hc1.inRange hc2.inRange), ?_⟩
        by_cases hcmp : z1 < z2 <;> simp [hcmp]
  | @le e1v e2v _ _ h1 h2 =>
    rw [vfcxEvalBool_eBinOp_le] at heval
    cases he1 : vfcxEvalInt K σv e1v with
    | none => rw [he1] at heval; cases heval
    | some z1 =>
      cases he2 : vfcxEvalInt K σv e2v with
      | none => rw [he1, he2] at heval; cases heval
      | some z2 =>
        rw [he1, he2] at heval; cases heval
        have hc1 := exprRelInt_eval hstore h1 he1
        have hc2 := exprRelInt_eval hstore h2 he2
        refine ⟨if z1 ≤ z2 then 1 else 0,
          .binOp .le hc1 hc2 (evalCBinOp_le_of_inRange hc1.inRange hc2.inRange), ?_⟩
        by_cases hcmp : z1 ≤ z2 <;> simp [hcmp]
  | @gt e1v e2v _ _ h1 h2 =>
    rw [vfcxEvalBool_eBinOp_gt] at heval
    cases he1 : vfcxEvalInt K σv e1v with
    | none => rw [he1] at heval; cases heval
    | some z1 =>
      cases he2 : vfcxEvalInt K σv e2v with
      | none => rw [he1, he2] at heval; cases heval
      | some z2 =>
        rw [he1, he2] at heval; cases heval
        have hc1 := exprRelInt_eval hstore h1 he1
        have hc2 := exprRelInt_eval hstore h2 he2
        refine ⟨if z1 > z2 then 1 else 0,
          .binOp .gt hc1 hc2 (evalCBinOp_gt_of_inRange hc1.inRange hc2.inRange), ?_⟩
        by_cases hcmp : z1 > z2 <;> simp [hcmp]
  | @ge e1v e2v _ _ h1 h2 =>
    rw [vfcxEvalBool_eBinOp_ge] at heval
    cases he1 : vfcxEvalInt K σv e1v with
    | none => rw [he1] at heval; cases heval
    | some z1 =>
      cases he2 : vfcxEvalInt K σv e2v with
      | none => rw [he1, he2] at heval; cases heval
      | some z2 =>
        rw [he1, he2] at heval; cases heval
        have hc1 := exprRelInt_eval hstore h1 he1
        have hc2 := exprRelInt_eval hstore h2 he2
        refine ⟨if z1 ≥ z2 then 1 else 0,
          .binOp .ge hc1 hc2 (evalCBinOp_ge_of_inRange hc1.inRange hc2.inRange), ?_⟩
        by_cases hcmp : z1 ≥ z2 <;> simp [hcmp]

/-- Inductive statement relation `stmt_rel` mapping VeriFast Cx statements to CH2O Core C
statements (`def:vfcx_cbsem__ch2o_cbsem.stmt_rel`, `main.tex:708-731`), including
`stmt_rel_let` (declaring a local `int` and immediately assigning it) and `stmt_rel_while`
(encoding `while` via Core C `catch`/`loop`/`throw`). -/
inductive StmtRel : List String → VfcxStmt → CStmt → Prop where
  | skip {xs : List String} :
      StmtRel xs .sSkip .sSkip
  | seq {xs : List String} {s1v s2v : VfcxStmt} {s1h s2h : CStmt} :
      StmtRel xs s1v s1h → StmtRel xs s2v s2h →
      StmtRel xs (.sSeq s1v s2v) (.sComp s1h s2h)
  | letStmt {xs : List String} {x : String} {ev : VfcxExpr} {eh : CExpr}
      {bodyv : VfcxStmt} {bodyh : CStmt} :
      x ∉ xs → ExprRelInt xs ev eh → StmtRel (x :: xs) bodyv bodyh →
      StmtRel xs (.sLet x ev bodyv)
        (.sLocal .int (.sComp (.sDo (.eAssign (.eVar 0) (eh.shift 0))) bodyh))
  | assign {xs : List String} {i : ℕ} {x : String} {ev : VfcxExpr} {eh : CExpr} :
      xs[i]? = some x → ExprRelInt xs ev eh →
      StmtRel xs (.sAssign x ev) (.sDo (.eAssign (.eVar i) eh))
  | ifStmt {xs : List String} {cv : VfcxExpr} {ch : CExpr}
      {s1v s2v : VfcxStmt} {s1h s2h : CStmt} :
      ExprRelBool xs cv ch → StmtRel xs s1v s1h → StmtRel xs s2v s2h →
      StmtRel xs (.sIf cv s1v s2v) (.sIf ch s1h s2h)
  | whileStmt {xs : List String} {cv inv : VfcxExpr} {ch : CExpr}
      {bodyv : VfcxStmt} {bodyh : CStmt} :
      ExprRelBool xs cv ch → StmtRel xs bodyv bodyh →
      StmtRel xs (.sWhile cv inv bodyv) (.sCatch (.sLoop (.sIf ch bodyh (.sThrow 0))))
  | ret {xs : List String} {ev : VfcxExpr} {eh : CExpr} :
      ExprRelInt xs ev eh → StmtRel xs (.sReturn ev) (.sReturn (some eh))

/-- Terminating simulation from VeriFast `cbsem` to CH2O big-step semantics. -/
theorem stmtRel_exec_sound {K : Arch} {sv : VfcxStmt} {σv σv' : VfcxStore} {out : VfcxOutcome}
    (hex : VfcxExecStmt K sv σv σv' out) :
    ∀ {xs : List String} {σh : CH2OStore} {sh : CStmt},
      StoreRel xs σv σh → StmtRel xs sv sh →
      (out = .normal → ∃ σh', CH2OExecStmt K sh σh (.normal σh') ∧ StoreRel xs σv' σh') ∧
      (∀ v, out = .ret v → CH2OExecStmt K sh σh (.ret v)) := by
  induction hex with
  | skip =>
    intro xs σh sh hstore hrel
    cases hrel
    exact ⟨fun _ => ⟨σh, .skip, hstore⟩, fun _ h => by cases h⟩
  | seqNormal _ _ ih1 ih2 =>
    intro xs σh sh hstore hrel
    cases hrel with
    | seq hrel1 hrel2 =>
      obtain ⟨σh1, hc1, hst1⟩ := (ih1 hstore hrel1).1 rfl
      refine ⟨fun hn => ?_, fun v hr => ?_⟩
      · obtain ⟨σh2, hc2, hst2⟩ := (ih2 hst1 hrel2).1 hn
        exact ⟨σh2, .compNormal hc1 hc2, hst2⟩
      · exact .compNormal hc1 ((ih2 hst1 hrel2).2 v hr)
  | seqRet _ ih1 =>
    intro xs σh sh hstore hrel
    cases hrel with
    | seq hrel1 _ =>
      refine ⟨fun h => (by cases h), fun v hr => ?_⟩
      cases hr
      exact .compRet ((ih1 hstore hrel1).2 _ rfl)
  | letNormal hx he _ ih =>
    intro xs σh sh hstore hrel
    cases hrel with
    | letStmt hxxs he_rel hbody =>
      have hce := exprRelInt_eval hstore he_rel he
      have hce' := hce.shift_cons none
      have hassign : CH2OExecStmt K (.sDo (.eAssign (.eVar 0) _)) (none :: σh)
          (.normal (some _ :: σh)) :=
        CH2OExecStmt.assign (by simp) hce'
      obtain ⟨σh', hcbody, hst'⟩ := (ih (.push hxxs hstore) hbody).1 rfl
      obtain ⟨o, σh_out, rfl, hst_out⟩ := hst'.pop
      exact ⟨fun _ => ⟨σh_out, .localNormal (.compNormal hassign hcbody), hst_out⟩,
        fun _ h => by cases h⟩
  | letRet hx he _ ih =>
    intro xs σh sh hstore hrel
    cases hrel with
    | letStmt hxxs he_rel hbody =>
      have hce := exprRelInt_eval hstore he_rel he
      have hce' := hce.shift_cons none
      have hassign : CH2OExecStmt K (.sDo (.eAssign (.eVar 0) _)) (none :: σh)
          (.normal (some _ :: σh)) :=
        CH2OExecStmt.assign (by simp) hce'
      have hcbody := (ih (.push hxxs hstore) hbody).2 _ rfl
      exact ⟨fun h => (by cases h),
        fun v hr => by cases hr; exact .localRet (.compNormal hassign hcbody)⟩
  | assign _ he =>
    intro xs σh sh hstore hrel
    cases hrel with
    | @assign _ i _ _ _ hi he_rel =>
      have hce := exprRelInt_eval hstore he_rel he
      have hlt : i < σh.length := by
        rw [hstore.length_eq]
        exact (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨fun _ => ⟨_, .assign hlt hce, hstore.update hi _⟩, fun _ h => by cases h⟩
  | ifTrue hc _ ih =>
    intro xs σh sh hstore hrel
    cases hrel with
    | ifStmt hcrel h1 _ =>
      obtain ⟨z, hcz, hiff⟩ := exprRelBool_eval hstore hcrel hc
      have hzne : z ≠ 0 := hiff.mpr rfl
      refine ⟨fun hn => ?_, fun v hr => ?_⟩
      · obtain ⟨σh', hc1, hst'⟩ := (ih hstore h1).1 hn
        exact ⟨σh', .ifTrue hcz hzne hc1, hst'⟩
      · exact .ifTrue hcz hzne ((ih hstore h1).2 v hr)
  | ifFalse hc _ ih =>
    intro xs σh sh hstore hrel
    cases hrel with
    | ifStmt hcrel _ h2 =>
      obtain ⟨z, hcz, hiff⟩ := exprRelBool_eval hstore hcrel hc
      have hz0 : z = 0 := by
        by_contra hne
        have := hiff.mp hne; cases this
      subst hz0
      refine ⟨fun hn => ?_, fun v hr => ?_⟩
      · obtain ⟨σh', hc2, hst'⟩ := (ih hstore h2).1 hn
        exact ⟨σh', .ifFalse hcz hc2, hst'⟩
      · exact .ifFalse hcz ((ih hstore h2).2 v hr)
  | whileFalse hc =>
    intro xs σh sh hstore hrel
    cases hrel with
    | whileStmt hcrel _ =>
      obtain ⟨z, hcz, hiff⟩ := exprRelBool_eval hstore hcrel hc
      have hz0 : z = 0 := by
        by_contra hne
        have := hiff.mp hne; cases this
      subst hz0
      exact ⟨fun _ => ⟨σh, .catchThrowZero (.loopThrow (.ifFalse hcz .throw)), hstore⟩,
        fun _ h => by cases h⟩
  | whileTrueNormal hc _ _ ihB ihW =>
    intro xs σh sh hstore hrel
    cases hrel with
    | whileStmt hcrel hbody =>
      obtain ⟨z, hcz, hiff⟩ := exprRelBool_eval hstore hcrel hc
      have hzne : z ≠ 0 := hiff.mpr rfl
      obtain ⟨σh1, hcb, hst1⟩ := (ihB hstore hbody).1 rfl
      refine ⟨fun hn => ?_, fun v hr => ?_⟩
      · obtain ⟨σh2, hcw, hst2⟩ := (ihW hst1 (.whileStmt hcrel hbody)).1 hn
        cases hcw with
        | catchNormal hl =>
          exact ⟨σh2, .catchNormal (.loopNormal (.ifTrue hcz hzne hcb) hl), hst2⟩
        | catchThrowZero hl =>
          exact ⟨σh2, .catchThrowZero (.loopNormal (.ifTrue hcz hzne hcb) hl), hst2⟩
      · have hcw := (ihW hst1 (.whileStmt hcrel hbody)).2 v hr
        cases hcw with
        | catchRet hl => exact .catchRet (.loopNormal (.ifTrue hcz hzne hcb) hl)
  | whileTrueRet hc _ ihB =>
    intro xs σh sh hstore hrel
    cases hrel with
    | whileStmt hcrel hbody =>
      obtain ⟨z, hcz, hiff⟩ := exprRelBool_eval hstore hcrel hc
      have hzne : z ≠ 0 := hiff.mpr rfl
      have hcb := (ihB hstore hbody).2 _ rfl
      exact ⟨fun h => (by cases h),
        fun v hr => by cases hr; exact .catchRet (.loopRet (.ifTrue hcz hzne hcb))⟩
  | ret he =>
    intro xs σh sh hstore hrel
    cases hrel with
    | ret he_rel =>
      have hce := exprRelInt_eval hstore he_rel he
      exact ⟨fun h => (by cases h), fun v hr => by cases hr; exact .ret hce⟩

/-- Coinductive diverging simulation from VeriFast `cbsem` to CH2O big-step semantics. -/
theorem stmtRel_execInf_sound {K : Arch} {xs : List String} {sv : VfcxStmt} {sh : CStmt}
    {σv : VfcxStore} {σh : CH2OStore}
    (hstore : StoreRel xs σv σh) (hrel : StmtRel xs sv sh)
    (hinf : VfcxExecInfStmt K sv σv) : CH2OExecInfStmt K sh σh := by
  let R : CStmt → CH2OStore → Prop := fun t τh =>
    (∃ xs' sv' τv, StoreRel xs' τv τh ∧ StmtRel xs' sv' t ∧ VfcxExecInfStmt K sv' τv) ∨
    (∃ xs' cv ch inv bodyv bodyh τv,
      t = .sLoop (.sIf ch bodyh (.sThrow 0)) ∧
      StoreRel xs' τv τh ∧ ExprRelBool xs' cv ch ∧ StmtRel xs' bodyv bodyh ∧
      VfcxExecInfStmt K (.sWhile cv inv bodyv) τv) ∨
    (∃ xs' cv ch bodyv bodyh τv,
      t = .sIf ch bodyh (.sThrow 0) ∧
      StoreRel xs' τv τh ∧ ExprRelBool xs' cv ch ∧ StmtRel xs' bodyv bodyh ∧
      vfcxEvalBool K τv cv = some true ∧ VfcxExecInfStmt K bodyv τv) ∨
    (∃ xs' x ev eh bodyv bodyh τv,
      t = .sComp (.sDo (.eAssign (.eVar 0) (eh.shift 0))) bodyh ∧
      x ∉ xs' ∧
      (∃ τh0, τh = none :: τh0 ∧ StoreRel xs' τv τh0) ∧
      ExprRelInt xs' ev eh ∧ StmtRel (x :: xs') bodyv bodyh ∧
      VfcxExecInfStmt K (.sLet x ev bodyv) τv)
  apply CH2OExecInfStmt.coind (R := R) ?_ (Or.inl ⟨xs, sv, σv, hstore, hrel, hinf⟩)
  intro t τh hR
  rcases hR with ⟨xs', sv', τv, hst, hsr, hvf⟩ |
      ⟨xs', cv, ch, inv, bodyv, bodyh, τv, rfl, hst, hcr, hbr, hvf⟩ |
      ⟨xs', cv, ch, bodyv, bodyh, τv, rfl, hst, hcr, hbr, hc, hinfB⟩ |
      ⟨xs', x, ev, eh, bodyv, bodyh, τv, rfl, hxxs, ⟨τh0, rfl, hst0⟩, her, hbr, hvf⟩
  · cases hsr with
    | skip => cases VfcxExecInfStmt.unfold hvf
    | assign _ _ => cases VfcxExecInfStmt.unfold hvf
    | ret _ => cases VfcxExecInfStmt.unfold hvf
    | seq hsr1 hsr2 =>
      cases VfcxExecInfStmt.unfold hvf with
      | seqLeft h1 =>
        exact .compLeft (Or.inl ⟨xs', _, τv, hst, hsr1, h1⟩)
      | seqRight hex1 h2 =>
        obtain ⟨τh1, hc1, hst1⟩ := (stmtRel_exec_sound hex1 hst hsr1).1 rfl
        exact .compRight hc1 (Or.inl ⟨xs', _, _, hst1, hsr2, h2⟩)
    | letStmt hxxs her hbr =>
      exact .localBody (Or.inr (Or.inr (Or.inr
        ⟨xs', _, _, _, _, _, τv, rfl, hxxs, ⟨τh, rfl, hst⟩, her, hbr, hvf⟩)))
    | ifStmt hcr hsr1 hsr2 =>
      cases VfcxExecInfStmt.unfold hvf with
      | ifTrue hc h1 =>
        obtain ⟨z, hcz, hiff⟩ := exprRelBool_eval hst hcr hc
        exact .ifTrue hcz (hiff.mpr rfl) (Or.inl ⟨xs', _, τv, hst, hsr1, h1⟩)
      | ifFalse hc h2 =>
        obtain ⟨z, hcz, hiff⟩ := exprRelBool_eval hst hcr hc
        have hz0 : z = 0 := by by_contra hne; have := hiff.mp hne; cases this
        subst hz0
        exact .ifFalse hcz (Or.inl ⟨xs', _, τv, hst, hsr2, h2⟩)
    | whileStmt hcr hbr =>
      exact .catchBody (Or.inr (Or.inl ⟨xs', _, _, _, _, _, τv, rfl, hst, hcr, hbr, hvf⟩))
  · cases VfcxExecInfStmt.unfold hvf with
    | whileBody hc hinfB =>
      exact .loopBody (Or.inr (Or.inr (Or.inl
        ⟨xs', cv, ch, bodyv, bodyh, τv, rfl, hst, hcr, hbr, hc, hinfB⟩)))
    | whileLoop hc hexB hinfW =>
      obtain ⟨z, hcz, hiff⟩ := exprRelBool_eval hst hcr hc
      obtain ⟨τh1, hcb, hst1⟩ := (stmtRel_exec_sound hexB hst hbr).1 rfl
      exact .loopIter (.ifTrue hcz (hiff.mpr rfl) hcb)
        (Or.inr (Or.inl ⟨xs', cv, ch, inv, bodyv, bodyh, _, rfl, hst1, hcr, hbr, hinfW⟩))
  · obtain ⟨z, hcz, hiff⟩ := exprRelBool_eval hst hcr hc
    exact .ifTrue hcz (hiff.mpr rfl) (Or.inl ⟨xs', bodyv, τv, hst, hbr, hinfB⟩)
  · cases VfcxExecInfStmt.unfold hvf with
    | letBody _ he hinfB =>
      have hce := (exprRelInt_eval hst0 her he).shift_cons none
      have hassign : CH2OExecStmt K (.sDo (.eAssign (.eVar 0) (eh.shift 0))) (none :: τh0)
          (.normal (some _ :: τh0)) :=
        CH2OExecStmt.assign (by simp) hce
      exact .compRight hassign (Or.inl ⟨x :: xs', bodyv, _, .push hxxs hst0, hbr, hinfB⟩)

/-! ### Soundness of `cbsem` w.r.t. CH2O Big-Step Semantics (Section 4.2) -/

/-- **Theorem (Soundness of `cbsem` with respect to CH2O big-step semantics for functions)**
(`thm:vfcx_cbsem__ch2o_cbsem.exec_func`, `main.tex:734-747`):
under permutational equivalence `ys.Perm xs.toList` (`≡_p`) of function argument names and
`StmtRel ys sv sh`, VeriFast `cbsem` function correctness implies CH2O big-step function
correctness. -/
theorem vfcx_cbsem_to_ch2o_cbsem_exec_func (K : Arch) (xs : Finset String) (ys : List String)
    (sv : VfcxStmt) (q : VfcxExpr) (sh : CStmt)
    (hperm : ys.Perm xs.toList)
    (hrel : StmtRel ys sv sh)
    (hvf : vfcxCbsemExecFuncCorrect K xs (.eBool true) sv q) :
    ch2oCbsemExecFuncCorrect K ys.length sh := by
  refine ch2oCbsemExecFuncCorrect.of_forall ?_
  intro σh hlen htyp
  have hnd : ys.Nodup := (hperm.nodup_iff).mpr (Finset.nodup_toList xs)
  obtain ⟨σv, hstore, hwb⟩ := exists_storeRel_of_typed hnd hlen htyp
  have hdom : σv.dom = xs := by
    rw [hstore.dom_eq]
    ext y
    simp only [List.mem_toFinset]
    rw [hperm.mem_iff, Finset.mem_toList]
  have heqv : VfcxStore.storeEquivMod xs VfcxStore.empty σv := by
    refine VfcxStore.storeEquivMod.of_eq fun y hy => ?_
    rw [VfcxStore.lookup_empty]
    symm
    by_contra hne
    have hmem : y ∈ σv.dom := (σv.mem_dom_iff y).mpr hne
    rw [hdom] at hmem
    exact hy hmem
  have hsub : xs ⊆ σv.dom := by rw [hdom]
  rcases hvf.apply hwb heqv hsub (by simp) with ⟨σv', v, hex, _⟩ | hinf
  · exact Or.inl ⟨v, (stmtRel_exec_sound hex hstore hrel).2 v rfl⟩
  · exact Or.inr (stmtRel_execInf_sound hstore hrel hinf)

/-- **Theorem (Soundness of `cbsem` with respect to CH2O big-step semantics for programs)**
(`thm:vfcx_cbsem__ch2o_cbsem.exec_prog`, `main.tex:749-759`). -/
theorem vfcx_cbsem_to_ch2o_cbsem_exec_prog (K : Arch) (sv : VfcxStmt) (q : VfcxExpr) (sh : CStmt)
    (hrel : StmtRel [] sv sh)
    (hvf : vfcxCbsemExecProgCorrect K sv q) :
    ch2oCbsemExecProgCorrect K sh := by
  rw [vfcxCbsemExecProgCorrect_eq_func] at hvf
  rw [ch2oCbsemExecProgCorrect_eq_func]
  exact vfcx_cbsem_to_ch2o_cbsem_exec_func K ∅ [] sv q sh (by simp) hrel hvf

/-! ### Soundness of CH2O Big-Step Semantics w.r.t. CH2O Small-Step Semantics (Section 4.3) -/

/-- Return-environment compatibility invariant at nesting depth `d`: any `CH2OStore` of length
at least `d` satisfies `assertStack σ ⊑ R (.vInt v)` for every in-range integer `v`. -/
def RetOk (K : Arch) (d : ℕ) (R : Val → Assert) : Prop :=
  ∀ (v : ℤ) (σ : CH2OStore), K.inRange v → d ≤ σ.length →
    Assert.entails (assertStack σ) (R (.vInt v))

/-- Base return compatibility at nesting depth `0` for `Assert.retInt K`. -/
theorem retOk_retInt (K : Arch) : RetOk K 0 (Assert.retInt K) := by
  intro v σ hv _
  exact Assert.entails_retInt hv

/-- Lifting `RetOk` across one enclosing `sLocal` block increases the required depth by `1`. -/
theorem RetOk.liftLocal {K : Arch} {d : ℕ} {R : Val → Assert} (h : RetOk K d R) :
    RetOk K (d + 1) (fun v => Assert.liftLocal (R v)) := by
  intro v σ hv hlen
  refine Assert.entails.of_forall fun ρ m hstk => ?_
  cases σ with
  | nil => simp at hlen
  | cons o σ' =>
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
    rw [assertStack_cons_iff] at hstk
    rw [Assert.liftLocal_eq]
    exact (Assert.sep_mono (Assert.varPointsTo_entails_varAny 0 (optIntToVal o))
      (Assert.shift_mono (h v σ' hv hlen))).apply hstk

/-- Lifting `RetOk` monotonically to a larger depth. -/
theorem RetOk.mono {K : Arch} {d1 d2 : ℕ} {R : Val → Assert} (hd : d1 ≤ d2) (h : RetOk K d1 R) :
    RetOk K d2 R :=
  fun v σ hv hlen => h v σ hv (le_trans hd hlen)

/-- Translating a terminating CH2O big-step derivation `CH2OExecStmt K s σ out` into a
step-indexed CH2O axiomatic semantics judgment `AxStmtN`. -/
theorem ch2o_exec_to_axN (K : Arch) (Γ : TypeEnv) (δ : FunEnv)
    {s : CStmt} {σ : CH2OStore} {out : CH2OOutcome}
    (hex : CH2OExecStmt K s σ out) :
    ∀ (n : ℕ) (R : Val → Assert) (J : String → Assert) (T : ℕ → Assert)
      (C : Option ℤ → Assert) (Q : Assert),
      RetOk K σ.length R →
      (∀ σ', out = .normal σ' → Assert.entails (assertStack σ') Q) →
      (∀ d σ', out = .throw d σ' → Assert.entails (assertStack σ') (T d)) →
      AxStmtN K Γ δ n R J T C (assertStack σ) s Q := by
  induction hex with
  | skip =>
    intro n R J T C Q _ hQ _
    exact axN_weaken (Assert.entails_refl _) (hQ _ rfl) (fun _ => Assert.entails_refl _)
      (fun _ => Assert.entails_refl _) (fun _ => Assert.entails_refl _)
      (fun _ => Assert.entails_refl _) axN_skip
  | @assign n_idx _ _ z hlt heval =>
    intro n R J T C Q _ hQ _
    apply axN_do_assign (z := z)
    intro ρ m hstk
    obtain ⟨a, v, hρa, hma, hset⟩ := assertStack_set (some z) hstk hlt
    exact ⟨a, v, hρa, hma, heval.evalRVal_of_assertStack hstk,
      (hQ _ rfl).apply (by simpa [optIntToVal_some] using hset)⟩
  | throw =>
    intro n R J T C Q _ _ hT
    exact axN_weaken (hT _ _ rfl) (Assert.entails_refl _) (fun _ => Assert.entails_refl _)
      (fun _ => Assert.entails_refl _) (fun _ => Assert.entails_refl _)
      (fun _ => Assert.entails_refl _) axN_throw
  | ret heval =>
    intro n R J T C Q hR _ _
    exact axN_return (fun _ _ hstk => heval.evalRVal_of_assertStack hstk)
      (hR _ _ heval.inRange le_rfl)
  | compNormal hex1 _ ih1 ih2 =>
    intro n R J T C Q hR hQ hT
    have hlen1 := hex1.length_eq.1 _ rfl
    exact axN_comp
      (ih1 n R J T C (assertStack _) hR (fun _ h => by cases h; exact Assert.entails_refl _)
        (fun _ _ h => by cases h))
      (ih2 n R J T C Q (hlen1.symm ▸ hR) hQ hT)
  | compRet _ ih1 =>
    intro n R J T C Q hR _ _
    exact axN_comp
      (ih1 n R J T C Assert.false hR (fun _ h => by cases h) (fun _ _ h => by cases h))
      axN_false
  | compThrow _ ih1 =>
    intro n R J T C Q hR _ hT
    exact axN_comp
      (ih1 n R J T C Assert.false hR (fun _ h => by cases h) hT)
      axN_false
  | ifTrue heval hz _ ih =>
    intro n R J T C Q hR hQ hT
    exact axN_if_true (fun _ _ hstk => heval.evalRVal_of_assertStack hstk) hz
      (ih n R J T C Q hR hQ hT)
  | ifFalse heval _ ih =>
    intro n R J T C Q hR hQ hT
    exact axN_if_false (fun _ _ hstk => heval.evalRVal_of_assertStack hstk)
      (ih n R J T C Q hR hQ hT)
  | loopNormal hex1 _ ih1 ih2 =>
    intro n R J T C Q hR hQ hT
    have hlen1 := hex1.length_eq.1 _ rfl
    cases n with
    | zero => exact axN_zero
    | succ n' =>
      exact ax_loop_unroll_step
        (ih1 n' R J T C (assertStack _) hR (fun _ h => by cases h; exact Assert.entails_refl _)
          (fun _ _ h => by cases h))
        (ih2 n' R J T C Q (hlen1.symm ▸ hR) hQ hT)
  | loopRet _ ih1 =>
    intro n R J T C Q hR _ _
    cases n with
    | zero => exact axN_zero
    | succ n' =>
      exact ax_loop_unroll_step
        (ih1 n' R J T C Assert.false hR (fun _ h => by cases h) (fun _ _ h => by cases h))
        axN_false
  | loopThrow _ ih1 =>
    intro n R J T C Q hR _ hT
    cases n with
    | zero => exact axN_zero
    | succ n' =>
      exact ax_loop_unroll_step
        (ih1 n' R J T C Assert.false hR (fun _ h => by cases h) hT)
        axN_false
  | catchNormal _ ih =>
    intro n R J T C Q hR hQ _
    exact axN_catch (ih n R J (Assert.catchThrowEnv Q T) C Q hR
      (fun _ h => by cases h; exact hQ _ rfl) (fun _ _ h => by cases h))
  | catchRet _ ih =>
    intro n R J T C Q hR _ _
    exact axN_catch (ih n R J (Assert.catchThrowEnv Q T) C Q hR
      (fun _ h => by cases h) (fun _ _ h => by cases h))
  | catchThrowZero _ ih =>
    intro n R J T C Q hR hQ _
    exact axN_catch (ih n R J (Assert.catchThrowEnv Q T) C Q hR
      (fun _ h => by cases h)
      (fun d σ' h => by cases h; simpa using hQ _ rfl))
  | catchThrowSucc _ ih =>
    intro n R J T C Q hR _ hT
    exact axN_catch (ih n R J (Assert.catchThrowEnv Q T) C Q hR
      (fun _ h => by cases h)
      (fun d σ' h => by cases h; simpa using hT _ _ rfl))
  | localNormal _ ih =>
    intro n R J T C Q hR hQ _
    apply axN_local
    rw [← optIntToVal_none]
    apply axN_weaken (sep_varPointsTo_shift_entails_assertStack_cons none _)
      (Assert.entails_refl _) (fun _ => Assert.entails_refl _) (fun _ => Assert.entails_refl _)
      (fun _ => Assert.entails_refl _) (fun _ => Assert.entails_refl _)
    exact ih n _ _ _ _ (Assert.liftLocal Q) hR.liftLocal
      (fun _ h => by
        cases h
        exact Assert.entails_trans (assertStack_cons_entails_liftLocal _ _)
          (Assert.liftLocal_mono (hQ _ rfl)))
      (fun _ _ h => by cases h)
  | localRet _ ih =>
    intro n R J T C Q hR _ _
    apply axN_local
    rw [← optIntToVal_none]
    apply axN_weaken (sep_varPointsTo_shift_entails_assertStack_cons none _)
      (Assert.entails_refl _) (fun _ => Assert.entails_refl _) (fun _ => Assert.entails_refl _)
      (fun _ => Assert.entails_refl _) (fun _ => Assert.entails_refl _)
    exact ih n _ _ _ _ (Assert.liftLocal Q) hR.liftLocal
      (fun _ h => by cases h) (fun _ _ h => by cases h)
  | localThrow _ ih =>
    intro n R J T C Q hR _ hT
    apply axN_local
    rw [← optIntToVal_none]
    apply axN_weaken (sep_varPointsTo_shift_entails_assertStack_cons none _)
      (Assert.entails_refl _) (fun _ => Assert.entails_refl _) (fun _ => Assert.entails_refl _)
      (fun _ => Assert.entails_refl _) (fun _ => Assert.entails_refl _)
    exact ih n _ _ _ _ (Assert.liftLocal Q) hR.liftLocal
      (fun _ h => by cases h)
      (fun _ _ h => by
        cases h
        exact Assert.entails_trans (assertStack_cons_entails_liftLocal _ _)
          (Assert.liftLocal_mono (hT _ _ rfl)))

/-- Translating a coinductive diverging CH2O big-step derivation `CH2OExecInfStmt K s σ` into
a step-indexed CH2O axiomatic semantics judgment `AxStmtN` via outer induction on `n` and
inner structural induction on `s`, using `ax_loop_unroll_step` to peel one loop iteration
per step budget. -/
theorem ch2o_execInf_to_axN (K : Arch) (Γ : TypeEnv) (δ : FunEnv) (n : ℕ) :
    ∀ (s : CStmt) (σ : CH2OStore) (R : Val → Assert) (J : String → Assert)
      (T : ℕ → Assert) (C : Option ℤ → Assert) (Q : Assert),
      RetOk K σ.length R →
      CH2OExecInfStmt K s σ →
      AxStmtN K Γ δ n R J T C (assertStack σ) s Q := by
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ _ _
    exact axN_zero
  | succ n' ihN =>
    intro s
    induction s with
    | sSkip =>
      intro _ _ _ _ _ _ _ hinf; cases CH2OExecInfStmt.unfold hinf
    | sDo _ =>
      intro _ _ _ _ _ _ _ hinf; cases CH2OExecInfStmt.unfold hinf
    | sGoto _ =>
      intro _ _ _ _ _ _ _ hinf; cases CH2OExecInfStmt.unfold hinf
    | sThrow _ =>
      intro _ _ _ _ _ _ _ hinf; cases CH2OExecInfStmt.unfold hinf
    | sReturn _ =>
      intro _ _ _ _ _ _ _ hinf; cases CH2OExecInfStmt.unfold hinf
    | sCase _ =>
      intro _ _ _ _ _ _ _ hinf; cases CH2OExecInfStmt.unfold hinf
    | sSwitch _ _ =>
      intro _ _ _ _ _ _ _ hinf; cases CH2OExecInfStmt.unfold hinf
    | sLabel _ _ =>
      intro _ _ _ _ _ _ _ hinf; cases CH2OExecInfStmt.unfold hinf
    | sComp s1 s2 ih1 ih2 =>
      intro σ R J T C Q hR hinf
      cases CH2OExecInfStmt.unfold hinf with
      | compLeft hinf1 =>
        exact axN_comp (ih1 σ R J T C Assert.false hR hinf1) axN_false
      | compRight hex1 hinf2 =>
        have hlen1 := hex1.length_eq.1 _ rfl
        exact axN_comp
          (ch2o_exec_to_axN K Γ δ hex1 (n' + 1) R J T C (assertStack _) hR
            (fun _ h => by cases h; exact Assert.entails_refl _)
            (fun _ _ h => by cases h))
          (ih2 _ R J T C Q (hlen1.symm ▸ hR) hinf2)
    | sIf e s1 s2 ih1 ih2 =>
      intro σ R J T C Q hR hinf
      cases CH2OExecInfStmt.unfold hinf with
      | ifTrue heval hz hinf1 =>
        exact axN_if_true (fun _ _ hstk => heval.evalRVal_of_assertStack hstk) hz
          (ih1 σ R J T C Q hR hinf1)
      | ifFalse heval hinf2 =>
        exact axN_if_false (fun _ _ hstk => heval.evalRVal_of_assertStack hstk)
          (ih2 σ R J T C Q hR hinf2)
    | sLoop body ihBody =>
      intro σ R J T C Q hR hinf
      cases CH2OExecInfStmt.unfold hinf with
      | loopBody hinfB =>
        exact ax_loop_unroll_step
          (AxStmtN.mono (Nat.le_succ n') (ihBody σ R J T C Assert.false hR hinfB))
          axN_false
      | loopIter hexB hinfL =>
        have hlen1 := hexB.length_eq.1 _ rfl
        exact ax_loop_unroll_step
          (ch2o_exec_to_axN K Γ δ hexB n' R J T C (assertStack _) hR
            (fun _ h => by cases h; exact Assert.entails_refl _)
            (fun _ _ h => by cases h))
          (ihN (.sLoop body) _ R J T C Q (hlen1.symm ▸ hR) hinfL)
    | sCatch body ihBody =>
      intro σ R J T C Q hR hinf
      cases CH2OExecInfStmt.unfold hinf with
      | catchBody hinfB =>
        exact axN_catch (ihBody σ R J (Assert.catchThrowEnv Q T) C Q hR hinfB)
    | sLocal τ body ihBody =>
      intro σ R J T C Q hR hinf
      cases CH2OExecInfStmt.unfold hinf with
      | localBody hinfB =>
        apply axN_local
        rw [← optIntToVal_none]
        apply axN_weaken (sep_varPointsTo_shift_entails_assertStack_cons none σ)
          (Assert.entails_refl _) (fun _ => Assert.entails_refl _) (fun _ => Assert.entails_refl _)
          (fun _ => Assert.entails_refl _) (fun _ => Assert.entails_refl _)
        exact ihBody (none :: σ) _ _ _ _ (Assert.liftLocal Q) hR.liftLocal hinfB

/-- **Theorem (Soundness of CH2O big-step semantics with respect to CH2O Core C small-step
semantics for functions)** (`thm:ch2o_cbsem__ch2o_rs.exec_func`, `main.tex:797-806`). -/
theorem ch2o_cbsem_to_ch2o_rs_exec_func (K : Arch) (n : ℕ) (s : CStmt)
    (hcb : ch2oCbsemExecFuncCorrect K n s) :
    ch2oRsExecFuncCorrect K n s := by
  refine ch2oRsExecFuncCorrect.of_forall ?_
  intro Γ δ ρ m₀ _ _ _ hinit S hstar
  obtain ⟨σ, mLocals, mFrame, hlen, htyp, hd, rfl, hstk⟩ :=
    exists_assertStack_of_heapStackInit hinit
  have hcbσ := hcb.apply hlen (CH2OStoreTyped.of_forall htyp)
  have hax : AxStmt K Γ δ (Assert.retInt K) (fun _ => Assert.false) (fun _ => Assert.false)
      (fun _ => Assert.false) (assertStack σ) s Assert.false := by
    refine AxStmt.of_forall fun k => ?_
    rcases hcbσ with ⟨v, hex⟩ | hinf
    · exact ch2o_exec_to_axN K Γ δ hex k _ _ _ _ _
        ((retOk_retInt K).mono (Nat.zero_le _))
        (fun _ h => by cases h) (fun _ _ h => by cases h)
    · exact ch2o_execInf_to_axN K Γ δ k s σ _ _ _ _ _
        ((retOk_retInt K).mono (Nat.zero_le _)) hinf
  exact ax_stmt_adequate hax hd hstk hstar

/-- **Theorem (Soundness of CH2O big-step semantics with respect to CH2O Core C small-step
semantics for programs)** (`thm:ch2o_cbsem__ch2o_rs.exec_prog`, `main.tex:831-840`). -/
theorem ch2o_cbsem_to_ch2o_rs_exec_prog (K : Arch) (s : CStmt)
    (hcb : ch2oCbsemExecProgCorrect K s) :
    ch2oRsExecProgCorrect K s := by
  rw [ch2oCbsemExecProgCorrect_eq_func] at hcb
  rw [ch2oRsExecProgCorrect_eq_func]
  exact ch2o_cbsem_to_ch2o_rs_exec_func K 0 s hcb

/-- **End-to-End Certificate Soundness Chain (Section 2.4.5, `main.tex:356-399`)**:
applying `ch2o_cbsem_to_ch2o_rs_exec_prog`, `vfcx_cbsem_to_ch2o_cbsem_exec_prog`, and
`vfcx_symexec_exec_prog_sound` in reverse reduces CH2O Core C small-step correctness to
VeriFast symbolic execution plus AST relation `StmtRel [] sv sh`. -/
theorem vfcx_symexec_to_ch2o_rs_exec_prog (K : Arch) (sv : VfcxStmt) (q : VfcxExpr) (sh : CStmt)
    (hrel : StmtRel [] sv sh)
    (hse : vfcxSymExecProgCorrect K sv q) :
    ch2oRsExecProgCorrect K sh := by
  apply ch2o_cbsem_to_ch2o_rs_exec_prog K sh
  apply vfcx_cbsem_to_ch2o_cbsem_exec_prog K sv q sh hrel
  exact vfcx_symexec_exec_prog_sound K sv q hse

end Papers.arxiv_2308_15567

