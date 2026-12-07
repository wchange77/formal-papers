module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Capogrosso, Luca Geretti, Marco
   Cristani, Franco Fummi, Tiziano Villa, "HermesBDD: A Multi-Core and Multi-Platform Binary
   Decision Diagram Package", arXiv:2305.00039, https://arxiv.org/abs/2305.00039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Logic.Function.Basic

/-!
# Boolean Functions, Cofactors, Shannon Decomposition, and the `ITE` Operator

Formalizes the Boolean-function foundations from Appendix B.1 (`main.tex:315-331`) and
Appendix B.4 (`main.tex:359-410`) of Capogrosso et al., *HermesBDD: A Multi-Core and
Multi-Platform Binary Decision Diagram Package* (`arXiv:2305.00039`), building directly on
`Cslib.BitString` and `Cslib.BooleanFunction`.

## Main definitions

- `bfFalse`, `bfTrue`, `bfVar`: constant and coordinate Boolean functions.
- `bfNot`, `bfAnd`, `bfOr`, `bfXor`, `bfImp`, `bfRevImp`, `bfIff`, `bfNimp`, `bfRevNimp`,
  `bfNor`, `bfNand`: pointwise Boolean operations on `Cslib.BooleanFunction n`.
- `cofactor`: restriction `f|_{x_i ← b}` of a Boolean function (Eq. 1, `main.tex:321-323`).
- `iteOp`: the `ITE(f, g, h) = (f ∧ g) ∨ (¬f ∧ h)` operator (Eq. 3, `main.tex:399-402`).
- `DependsOn`: semantic dependence of a Boolean function on a variable `x_i`.

## Main results

- `shannon_decomposition`: Shannon decomposition `f = (x_i ∧ f|_{x_i←1}) ∨ (¬x_i ∧ f|_{x_i←0})`
  (Eq. 2, `main.tex:327-330`).
- `iteOp_rec`: recursive cofactor expansion of `ITE` (Eq. 4, `main.tex:404-407`).
- `bfNot_iteOp_not`: complemented-edge invariance `¬ITE(v, ¬t, ¬e) = ITE(v, t, e)`.
- `table4_row0` through `table4_row15` and `exists_iteNormalForm_of_binaryOp`: verification of
  all 16 binary Boolean operators in Table 4 (`tab:ite`, `main.tex:360-396`), including the
  counterexample `table4_row14_nand_literal_counterexample` to the literal Row 14 entry
  `ITE(f, g', 0)` (`main.tex:391`) and its sharp repair `table4_row14_nand_repaired`.
-/

public section

namespace Papers.arxiv_2305_00039

open Cslib

/-! ### Constants, variables, and pointwise Boolean operations -/

/-- The constant-`false` (`0`) Boolean function on `n` variables (`main.tex:316`). -/
def bfFalse (n : ℕ) : BooleanFunction n := fun _ ↦ false

/-- The constant-`true` (`1`) Boolean function on `n` variables (`main.tex:316`). -/
def bfTrue (n : ℕ) : BooleanFunction n := fun _ ↦ true

/-- The projection Boolean function returning variable `x_i` (`main.tex:316`). -/
def bfVar {n : ℕ} (i : Fin n) : BooleanFunction n := fun a ↦ a i

/-- Pointwise negation `¬f` on `BooleanFunction n` (`main.tex:318`). -/
def bfNot {n : ℕ} (f : BooleanFunction n) : BooleanFunction n := fun a ↦ !f a

/-- Pointwise conjunction `f ∧ g` on `BooleanFunction n` (`main.tex:318`). -/
def bfAnd {n : ℕ} (f g : BooleanFunction n) : BooleanFunction n := fun a ↦ f a && g a

/-- Pointwise disjunction `f ∨ g` on `BooleanFunction n` (`main.tex:318`). -/
def bfOr {n : ℕ} (f g : BooleanFunction n) : BooleanFunction n := fun a ↦ f a || g a

/-- Pointwise exclusive-or `f ⊕ g` on `BooleanFunction n` (`main.tex:318`). -/
def bfXor {n : ℕ} (f g : BooleanFunction n) : BooleanFunction n := fun a ↦ xor (f a) (g a)

/-- Pointwise implication `f ⇒ g` (Table 4 row 13, `main.tex:390`). -/
def bfImp {n : ℕ} (f g : BooleanFunction n) : BooleanFunction n := fun a ↦ !f a || g a

/-- Pointwise converse implication `f ⇐ g` (Table 4 row 11, `main.tex:388`). -/
def bfRevImp {n : ℕ} (f g : BooleanFunction n) : BooleanFunction n := fun a ↦ f a || !g a

/-- Pointwise biconditional `f ⇔ g` (Table 4 row 9, `main.tex:386`). -/
def bfIff {n : ℕ} (f g : BooleanFunction n) : BooleanFunction n := fun a ↦ f a == g a

/-- Pointwise negated implication `f ⇏ g`, i.e., `f ∧ ¬g` (Table 4 row 2, `main.tex:371`). -/
def bfNimp {n : ℕ} (f g : BooleanFunction n) : BooleanFunction n := fun a ↦ f a && !g a

/-- Pointwise negated converse implication `f ⇍ g`, i.e., `¬f ∧ g`
(Table 4 row 4, `main.tex:373`). -/
def bfRevNimp {n : ℕ} (f g : BooleanFunction n) : BooleanFunction n := fun a ↦ !f a && g a

/-- Pointwise NOR `¬(f ∨ g)` (Table 4 row 8, `main.tex:385`). -/
def bfNor {n : ℕ} (f g : BooleanFunction n) : BooleanFunction n := fun a ↦ !(f a || g a)

/-- Pointwise NAND `f ⊼ g = ¬(f ∧ g)` (Table 4 row 14, `main.tex:391`). -/
def bfNand {n : ℕ} (f g : BooleanFunction n) : BooleanFunction n := fun a ↦ !(f a && g a)

/-- Evaluation of `bfFalse` at any assignment. -/
@[simp] theorem bfFalse_eval {n : ℕ} (a : BitString n) : bfFalse n a = false := by rfl

/-- Evaluation of `bfTrue` at any assignment. -/
@[simp] theorem bfTrue_eval {n : ℕ} (a : BitString n) : bfTrue n a = true := by rfl

/-- Evaluation of `bfVar` at any assignment. -/
@[simp] theorem bfVar_eval {n : ℕ} (i : Fin n) (a : BitString n) : bfVar i a = a i := by rfl

/-- Evaluation of `bfNot` at any assignment. -/
@[simp] theorem bfNot_eval {n : ℕ} (f : BooleanFunction n) (a : BitString n) :
    bfNot f a = !f a := by rfl

/-- Evaluation of `bfAnd` at any assignment. -/
@[simp] theorem bfAnd_eval {n : ℕ} (f g : BooleanFunction n) (a : BitString n) :
    bfAnd f g a = (f a && g a) := by rfl

/-- Evaluation of `bfOr` at any assignment. -/
@[simp] theorem bfOr_eval {n : ℕ} (f g : BooleanFunction n) (a : BitString n) :
    bfOr f g a = (f a || g a) := by rfl

/-- Evaluation of `bfXor` at any assignment. -/
@[simp] theorem bfXor_eval {n : ℕ} (f g : BooleanFunction n) (a : BitString n) :
    bfXor f g a = xor (f a) (g a) := by rfl

/-- Evaluation of `bfImp` at any assignment. -/
@[simp] theorem bfImp_eval {n : ℕ} (f g : BooleanFunction n) (a : BitString n) :
    bfImp f g a = (!f a || g a) := by rfl

/-- Evaluation of `bfRevImp` at any assignment. -/
@[simp] theorem bfRevImp_eval {n : ℕ} (f g : BooleanFunction n) (a : BitString n) :
    bfRevImp f g a = (f a || !g a) := by rfl

/-- Evaluation of `bfIff` at any assignment. -/
@[simp] theorem bfIff_eval {n : ℕ} (f g : BooleanFunction n) (a : BitString n) :
    bfIff f g a = (f a == g a) := by rfl

/-- Evaluation of `bfNimp` at any assignment. -/
@[simp] theorem bfNimp_eval {n : ℕ} (f g : BooleanFunction n) (a : BitString n) :
    bfNimp f g a = (f a && !g a) := by rfl

/-- Evaluation of `bfRevNimp` at any assignment. -/
@[simp] theorem bfRevNimp_eval {n : ℕ} (f g : BooleanFunction n) (a : BitString n) :
    bfRevNimp f g a = (!f a && g a) := by rfl

/-- Evaluation of `bfNor` at any assignment. -/
@[simp] theorem bfNor_eval {n : ℕ} (f g : BooleanFunction n) (a : BitString n) :
    bfNor f g a = !(f a || g a) := by rfl

/-- Evaluation of `bfNand` at any assignment. -/
@[simp] theorem bfNand_eval {n : ℕ} (f g : BooleanFunction n) (a : BitString n) :
    bfNand f g a = !(f a && g a) := by rfl

/-- Negating the constant `0` function yields the constant `1` function. -/
@[simp] theorem bfNot_bfFalse (n : ℕ) : bfNot (bfFalse n) = bfTrue n := by rfl

/-- Negating the constant `1` function yields the constant `0` function. -/
@[simp] theorem bfNot_bfTrue (n : ℕ) : bfNot (bfTrue n) = bfFalse n := by rfl

/-- Pointwise Boolean negation is involutive. -/
@[simp] theorem bfNot_bfNot {n : ℕ} (f : BooleanFunction n) : bfNot (bfNot f) = f := by
  funext a
  simp

/-- Pointwise Boolean negation is injective. -/
theorem bfNot_injective (n : ℕ) : Function.Injective (@bfNot n) := by
  intro f g h
  simpa using congrArg bfNot h

/-! ### Cofactors and Shannon decomposition (Appendix B.1, Eq. 1–2) -/

/-- The restriction (cofactor) `f|_{x_i ← b}` of `f : BooleanFunction n` setting variable `i` to
`b` (Eq. 1, `main.tex:321-323`). -/
def cofactor {n : ℕ} (f : BooleanFunction n) (i : Fin n) (b : Bool) : BooleanFunction n :=
  fun a ↦ f (Function.update a i b)

/-- Evaluation of `cofactor` at an assignment `a`. -/
@[simp] theorem cofactor_eval {n : ℕ} (f : BooleanFunction n) (i : Fin n) (b : Bool)
    (a : BitString n) : cofactor f i b a = f (Function.update a i b) := by rfl

/-- Taking a cofactor of the constant `false` function yields `false`. -/
@[simp] theorem cofactor_bfFalse {n : ℕ} (i : Fin n) (b : Bool) :
    cofactor (bfFalse n) i b = bfFalse n := by rfl

/-- Taking a cofactor of the constant `true` function yields `true`. -/
@[simp] theorem cofactor_bfTrue {n : ℕ} (i : Fin n) (b : Bool) :
    cofactor (bfTrue n) i b = bfTrue n := by rfl

/-- Evaluating a cofactor of `bfVar i` at `i` yields the constant `b`. -/
@[simp] theorem cofactor_bfVar_self {n : ℕ} (i : Fin n) (b : Bool) :
    cofactor (bfVar i) i b = fun _ ↦ b := by
  funext a
  simp

/-- Evaluating a cofactor of `bfVar j` at a distinct variable `i ≠ j` leaves `bfVar j` fixed. -/
theorem cofactor_bfVar_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (b : Bool) :
    cofactor (bfVar j) i b = bfVar j := by
  funext a
  simp [Function.update_of_ne h]

/-- Cofactor commutes with pointwise negation. -/
@[simp] theorem cofactor_bfNot {n : ℕ} (f : BooleanFunction n) (i : Fin n) (b : Bool) :
    cofactor (bfNot f) i b = bfNot (cofactor f i b) := by rfl

/-- Cofactor commutes with pointwise conjunction. -/
@[simp] theorem cofactor_bfAnd {n : ℕ} (f g : BooleanFunction n) (i : Fin n) (b : Bool) :
    cofactor (bfAnd f g) i b = bfAnd (cofactor f i b) (cofactor g i b) := by rfl

/-- Cofactor commutes with pointwise disjunction. -/
@[simp] theorem cofactor_bfOr {n : ℕ} (f g : BooleanFunction n) (i : Fin n) (b : Bool) :
    cofactor (bfOr f g) i b = bfOr (cofactor f i b) (cofactor g i b) := by rfl

/-- Cofactor commutes with pointwise exclusive-or. -/
@[simp] theorem cofactor_bfXor {n : ℕ} (f g : BooleanFunction n) (i : Fin n) (b : Bool) :
    cofactor (bfXor f g) i b = bfXor (cofactor f i b) (cofactor g i b) := by rfl

/-- Repeated restriction on the same variable retains the outer assignment `b₁`. -/
@[simp] theorem cofactor_cofactor_self {n : ℕ} (f : BooleanFunction n) (i : Fin n)
    (b₁ b₂ : Bool) : cofactor (cofactor f i b₁) i b₂ = cofactor f i b₁ := by
  funext a
  simp

/-- Restrictions on distinct variables commute. -/
theorem cofactor_cofactor_comm {n : ℕ} (f : BooleanFunction n) {i j : Fin n} (hij : i ≠ j)
    (b₁ b₂ : Bool) :
    cofactor (cofactor f i b₁) j b₂ = cofactor (cofactor f j b₂) i b₁ := by
  funext a
  simp [Function.update_comm hij]

/-- **Shannon decomposition** (Eq. 2, `main.tex:327-330`): every Boolean function `f` decomposes
around any variable `x_i` as `(x_i ∧ f|_{x_i←1}) ∨ (¬x_i ∧ f|_{x_i←0})`. -/
theorem shannon_decomposition {n : ℕ} (f : BooleanFunction n) (i : Fin n) :
    f = bfOr (bfAnd (bfVar i) (cofactor f i true))
      (bfAnd (bfNot (bfVar i)) (cofactor f i false)) := by
  funext a
  simp only [bfOr_eval, bfAnd_eval, bfVar_eval, bfNot_eval, cofactor_eval]
  cases ha : a i
  · rw [← ha, Function.update_eq_self, ha]; simp
  · rw [← ha, Function.update_eq_self, ha]; simp

/-- Semantic dependence of a Boolean function `f` on variable `x_i`: the positive and negative
cofactors of `f` with respect to `x_i` differ. -/
def DependsOn {n : ℕ} (f : BooleanFunction n) (i : Fin n) : Prop :=
  cofactor f i true ≠ cofactor f i false

/-- Characterization of non-dependence: `f` does not depend on `x_i` iff its two cofactors on `i`
coincide. -/
theorem not_dependsOn_iff {n : ℕ} (f : BooleanFunction n) (i : Fin n) :
    ¬DependsOn f i ↔ cofactor f i true = cofactor f i false := by
  unfold DependsOn
  exact not_not

/-- If `f` does not depend on `x_i`, then taking either cofactor on `x_i` leaves `f` unchanged. -/
theorem cofactor_eq_self_of_not_dependsOn {n : ℕ} {f : BooleanFunction n} {i : Fin n}
    (h : ¬DependsOn f i) (b : Bool) : cofactor f i b = f := by
  have heq : cofactor f i true = cofactor f i false := (not_dependsOn_iff f i).mp h
  funext a
  simp only [cofactor_eval]
  cases hb : b
  · cases ha : a i
    · rw [← ha, Function.update_eq_self]
    · have hval := congrFun heq a
      simp only [cofactor_eval] at hval
      rw [← hval, ← ha, Function.update_eq_self]
  · cases ha : a i
    · have hval := congrFun heq a
      simp only [cofactor_eval] at hval
      rw [hval, ← ha, Function.update_eq_self]
    · rw [← ha, Function.update_eq_self]

/-- A cofactor `cofactor f i b` never depends on variable `x_i`. -/
theorem not_dependsOn_cofactor {n : ℕ} (f : BooleanFunction n) (i : Fin n) (b : Bool) :
    ¬DependsOn (cofactor f i b) i := by
  rw [not_dependsOn_iff]
  simp

/-- A Boolean function whose value depends on no variable is constant. -/
theorem eq_const_of_forall_not_dependsOn {n : ℕ} {f : BooleanFunction n}
    (h : ∀ i, ¬DependsOn f i) (a b : BitString n) : f a = f b := by
  suffices ∀ (k : ℕ) (hk : k ≤ n) (x y : BitString n),
      (∀ i : Fin n, k ≤ i.val → x i = y i) → f x = f y from
    this n le_rfl a b (fun i hi ↦ absurd i.isLt (Nat.not_lt.mpr hi))
  intro k
  induction k with
  | zero =>
    intro _ x y hxy
    congr 1
    funext i
    exact hxy i (Nat.zero_le _)
  | succ k ih =>
    intro hk x y hxy
    let idx : Fin n := ⟨k, hk⟩
    have hx : f x = f (Function.update x idx (y idx)) := by
      have hcf := congrFun (cofactor_eq_self_of_not_dependsOn (h idx) (y idx)) x
      simpa using hcf.symm
    rw [hx]
    apply ih (Nat.le_of_succ_le hk)
    intro i hi
    by_cases hki : i = idx
    · subst hki
      simp
    · rw [Function.update_of_ne hki]
      apply hxy i
      have hne : i.val ≠ k := fun hval ↦ hki (Fin.ext hval)
      omega

/-! ### The `ITE` operator (Appendix B.4, Eq. 3–4 and Table 4) -/

/-- The ternary If-Then-Else operator `ITE(f, g, h) = (f ∧ g) ∨ (¬f ∧ h)` on Boolean functions
(Eq. 3, `main.tex:399-402`). -/
def iteOp {n : ℕ} (f g h : BooleanFunction n) : BooleanFunction n :=
  bfOr (bfAnd f g) (bfAnd (bfNot f) h)

/-- Pointwise evaluation of `iteOp` as a conditional branch on `f a`. -/
@[simp] theorem iteOp_eval {n : ℕ} (f g h : BooleanFunction n) (a : BitString n) :
    iteOp f g h a = cond (f a) (g a) (h a) := by
  unfold iteOp
  simp only [bfOr_eval, bfAnd_eval, bfNot_eval]
  cases f a <;> simp

/-- Direct correspondence with the paper's formula `ITE(f, g, h) = (f ∧ g) ∨ (f' ∧ h)`
(Eq. 3, `main.tex:399-402`). -/
theorem iteOp_eq_or_and {n : ℕ} (f g h : BooleanFunction n) :
    iteOp f g h = bfOr (bfAnd f g) (bfAnd (bfNot f) h) := by rfl

/-- Cofactor distributes over `iteOp`. -/
@[simp] theorem cofactor_iteOp {n : ℕ} (f g h : BooleanFunction n) (i : Fin n) (b : Bool) :
    cofactor (iteOp f g h) i b = iteOp (cofactor f i b) (cofactor g i b) (cofactor h i b) := by
  funext a
  simp

/-- Terminal case `ITE(1, g, h) = g` (`main.tex:418-419, 438`). -/
@[simp] theorem iteOp_bfTrue {n : ℕ} (g h : BooleanFunction n) :
    iteOp (bfTrue n) g h = g := by
  funext a
  simp

/-- Terminal case `ITE(0, g, h) = h` (`main.tex:418-419, 438`). -/
@[simp] theorem iteOp_bfFalse {n : ℕ} (g h : BooleanFunction n) :
    iteOp (bfFalse n) g h = h := by
  funext a
  simp

/-- Terminal case `ITE(f, g, g) = g` (`main.tex:418-419, 438`). -/
@[simp] theorem iteOp_same {n : ℕ} (f g : BooleanFunction n) :
    iteOp f g g = g := by
  funext a
  simp only [iteOp_eval]
  cases f a <;> rfl

/-- Terminal case `ITE(f, 1, 0) = f` (`main.tex:418-419, 438`). -/
@[simp] theorem iteOp_bfTrue_bfFalse {n : ℕ} (f : BooleanFunction n) :
    iteOp f (bfTrue n) (bfFalse n) = f := by
  funext a
  simp only [iteOp_eval, bfTrue_eval, bfFalse_eval]
  cases f a <;> rfl

/-- Terminal case `ITE(f, 0, 1) = ¬f` (`main.tex:418-419, 438`). -/
@[simp] theorem iteOp_bfFalse_bfTrue {n : ℕ} (f : BooleanFunction n) :
    iteOp f (bfFalse n) (bfTrue n) = bfNot f := by
  funext a
  simp only [iteOp_eval, bfFalse_eval, bfTrue_eval, bfNot_eval]
  cases f a <;> rfl

/-- Negation pushes into the `then` and `else` branches of `iteOp`. -/
theorem bfNot_iteOp {n : ℕ} (f g h : BooleanFunction n) :
    bfNot (iteOp f g h) = iteOp f (bfNot g) (bfNot h) := by
  funext a
  simp only [bfNot_eval, iteOp_eval]
  cases f a <;> rfl

/-- Complemented-edge normalization identity (Minato 1990): complementing both branches and the
result leaves `iteOp` unchanged. -/
theorem bfNot_iteOp_not {n : ℕ} (f g h : BooleanFunction n) :
    bfNot (iteOp f (bfNot g) (bfNot h)) = iteOp f g h := by
  rw [bfNot_iteOp, bfNot_bfNot, bfNot_bfNot]

/-- **Recursive `ITE` expansion** (Eq. 4, `main.tex:404-407`):
`ITE(f, g, h) = ITE(v, ITE(f_v, g_v, h_v), ITE(f_{v'}, g_{v'}, h_{v'}))`. -/
theorem iteOp_rec {n : ℕ} (f g h : BooleanFunction n) (v : Fin n) :
    iteOp f g h =
      iteOp (bfVar v)
        (iteOp (cofactor f v true) (cofactor g v true) (cofactor h v true))
        (iteOp (cofactor f v false) (cofactor g v false) (cofactor h v false)) := by
  funext a
  simp only [iteOp_eval, bfVar_eval, cofactor_eval]
  cases hv : a v
  · rw [← hv, Function.update_eq_self, hv]; simp
  · rw [← hv, Function.update_eq_self, hv]; simp

/-- Shannon decomposition expressed directly via `iteOp`. -/
theorem shannon_iteOp {n : ℕ} (f : BooleanFunction n) (i : Fin n) :
    f = iteOp (bfVar i) (cofactor f i true) (cofactor f i false) := by
  funext a
  simp only [iteOp_eval, bfVar_eval, cofactor_eval]
  cases ha : a i
  · rw [← ha, Function.update_eq_self, ha]; simp
  · rw [← ha, Function.update_eq_self, ha]; simp

/-! ### Table 4 (`tab:ite`, `main.tex:360-396`): All 16 binary Boolean operators -/

/-- Table 4, Row 0 (`main.tex:369`): constant `0 = ITE(0, 0, 0)`. -/
theorem table4_row0 {n : ℕ} :
    bfFalse n = iteOp (bfFalse n) (bfFalse n) (bfFalse n) := by simp

/-- Table 4, Row 1 (`main.tex:370`): `f ∧ g = ITE(f, g, 0)`. -/
theorem table4_row1 {n : ℕ} (f g : BooleanFunction n) :
    bfAnd f g = iteOp f g (bfFalse n) := by
  funext a
  simp only [bfAnd_eval, iteOp_eval, bfFalse_eval]
  cases f a <;> cases g a <;> rfl

/-- Table 4, Row 2 (`main.tex:371`): `f ⇏ g = ITE(f, g', 0)`. -/
theorem table4_row2 {n : ℕ} (f g : BooleanFunction n) :
    bfNimp f g = iteOp f (bfNot g) (bfFalse n) := by
  funext a
  simp only [bfNimp_eval, iteOp_eval, bfNot_eval, bfFalse_eval]
  cases f a <;> cases g a <;> rfl

/-- Table 4, Row 3 (`main.tex:372`): projection `f = ITE(f, 1, 0)`. -/
theorem table4_row3 {n : ℕ} (f : BooleanFunction n) :
    f = iteOp f (bfTrue n) (bfFalse n) := (iteOp_bfTrue_bfFalse f).symm

/-- Table 4, Row 4 (`main.tex:373`): `f ⇍ g = ITE(f, 0, g)`. -/
theorem table4_row4 {n : ℕ} (f g : BooleanFunction n) :
    bfRevNimp f g = iteOp f (bfFalse n) g := by
  funext a
  simp only [bfRevNimp_eval, iteOp_eval, bfFalse_eval]
  cases f a <;> cases g a <;> rfl

/-- Table 4, Row 5 (`main.tex:374`): projection `g = ITE(g, 1, 0)`. -/
theorem table4_row5 {n : ℕ} (g : BooleanFunction n) :
    g = iteOp g (bfTrue n) (bfFalse n) := (iteOp_bfTrue_bfFalse g).symm

/-- Table 4, Row 6 (`main.tex:375`): `f ⊕ g = ITE(f, g', g)`. -/
theorem table4_row6 {n : ℕ} (f g : BooleanFunction n) :
    bfXor f g = iteOp f (bfNot g) g := by
  funext a
  simp only [bfXor_eval, iteOp_eval, bfNot_eval]
  cases f a <;> cases g a <;> rfl

/-- Table 4, Row 7 (`main.tex:376`): `f ∨ g = ITE(f, 1, g)`. -/
theorem table4_row7 {n : ℕ} (f g : BooleanFunction n) :
    bfOr f g = iteOp f (bfTrue n) g := by
  funext a
  simp only [bfOr_eval, iteOp_eval, bfTrue_eval]
  cases f a <;> cases g a <;> rfl

/-- Table 4, Row 8 (`main.tex:385`): NOR `¬(f ∨ g) = ITE(f, 0, g')`
(typeset in the source table as `f ∓ g`). -/
theorem table4_row8 {n : ℕ} (f g : BooleanFunction n) :
    bfNor f g = iteOp f (bfFalse n) (bfNot g) := by
  funext a
  simp only [bfNor_eval, iteOp_eval, bfFalse_eval, bfNot_eval]
  cases f a <;> cases g a <;> rfl

/-- Table 4, Row 9 (`main.tex:386`): `f ⇔ g = ITE(f, g, g')`. -/
theorem table4_row9 {n : ℕ} (f g : BooleanFunction n) :
    bfIff f g = iteOp f g (bfNot g) := by
  funext a
  simp only [bfIff_eval, iteOp_eval, bfNot_eval]
  cases f a <;> cases g a <;> rfl

/-- Table 4, Row 10 (`main.tex:387`): `¬g = ITE(g, 0, 1)`. -/
theorem table4_row10 {n : ℕ} (g : BooleanFunction n) :
    bfNot g = iteOp g (bfFalse n) (bfTrue n) := (iteOp_bfFalse_bfTrue g).symm

/-- Table 4, Row 11 (`main.tex:388`): `f ⇐ g = ITE(f, 1, g')`. -/
theorem table4_row11 {n : ℕ} (f g : BooleanFunction n) :
    bfRevImp f g = iteOp f (bfTrue n) (bfNot g) := by
  funext a
  simp only [bfRevImp_eval, iteOp_eval, bfTrue_eval, bfNot_eval]
  cases f a <;> cases g a <;> rfl

/-- Table 4, Row 12 (`main.tex:389`): `¬f = ITE(f, 0, 1)`. -/
theorem table4_row12 {n : ℕ} (f : BooleanFunction n) :
    bfNot f = iteOp f (bfFalse n) (bfTrue n) := (iteOp_bfFalse_bfTrue f).symm

/-- Table 4, Row 13 (`main.tex:390`): `f ⇒ g = ITE(f, g, 1)`. -/
theorem table4_row13 {n : ℕ} (f g : BooleanFunction n) :
    bfImp f g = iteOp f g (bfTrue n) := by
  funext a
  simp only [bfImp_eval, iteOp_eval, bfTrue_eval]
  cases f a <;> cases g a <;> rfl

/-- **Counterexample to literal Table 4, Row 14 (`main.tex:391`)**: the source table lists
`f ⊼ g` (NAND) as `ITE(f, g', 0)`, which disagrees with NAND on `f = 0, g = 0`
(evaluating to `false` instead of `true`). -/
theorem table4_row14_nand_literal_counterexample (n : ℕ) :
    bfNand (bfFalse n) (bfFalse n) ≠
      iteOp (bfFalse n) (bfNot (bfFalse n)) (bfFalse n) := by
  intro h
  have h0 := congrFun h (fun _ ↦ false)
  simp at h0

/-- **Sharp repair of Table 4, Row 14 (`main.tex:391`)**: `f ⊼ g = ITE(f, g', 1)`. -/
theorem table4_row14_nand_repaired {n : ℕ} (f g : BooleanFunction n) :
    bfNand f g = iteOp f (bfNot g) (bfTrue n) := by
  funext a
  simp only [bfNand_eval, iteOp_eval, bfNot_eval, bfTrue_eval]
  cases f a <;> cases g a <;> rfl

/-- Table 4, Row 15 (`main.tex:392`): constant `1 = ITE(1, 1, 1)`. -/
theorem table4_row15 {n : ℕ} :
    bfTrue n = iteOp (bfTrue n) (bfTrue n) (bfTrue n) := by simp

/-- Syntactic ITE normal form built from arguments `f`, `g`, their negations, and constants `0`, `1`
(`main.tex:397, 410`). -/
inductive IteBinaryArg where
  /-- Constant `0`. -/
  | zero
  /-- Constant `1`. -/
  | one
  /-- First Boolean function argument `f`. -/
  | varF
  /-- Second Boolean function argument `g`. -/
  | varG
  /-- Negation `¬f` of the first argument. -/
  | notF
  /-- Negation `¬g` of the second argument. -/
  | notG
  deriving DecidableEq

/-- Evaluate an `IteBinaryArg` on two Boolean functions `f` and `g`. -/
def IteBinaryArg.eval {n : ℕ} (f g : BooleanFunction n) : IteBinaryArg → BooleanFunction n
  | .zero => bfFalse n
  | .one => bfTrue n
  | .varF => f
  | .varG => g
  | .notF => bfNot f
  | .notG => bfNot g

/-- **Completeness of `ITE` normal form for all 16 binary Boolean operators**
(`main.tex:397, 410`, Table 4): every binary Boolean connective `op : Bool → Bool → Bool` is
uniformly expressible as `ITE(a, b, c)` with `a, b, c ∈ {0, 1, f, g, ¬f, ¬g}`. -/
theorem exists_iteNormalForm_of_binaryOp (op : Bool → Bool → Bool) :
    ∃ a b c : IteBinaryArg, ∀ {n : ℕ} (f g : BooleanFunction n),
      (fun x ↦ op (f x) (g x)) = iteOp (a.eval f g) (b.eval f g) (c.eval f g) := by
  have check : ∀ (a b c : IteBinaryArg),
      (∀ x y : Bool, op x y = cond (a.eval (fun (_ : BitString 1) ↦ x) (fun _ ↦ y) (fun _ ↦ false))
        (b.eval (fun (_ : BitString 1) ↦ x) (fun _ ↦ y) (fun _ ↦ false))
        (c.eval (fun (_ : BitString 1) ↦ x) (fun _ ↦ y) (fun _ ↦ false))) →
      ∀ {n : ℕ} (f g : BooleanFunction n),
        (fun x ↦ op (f x) (g x)) = iteOp (a.eval f g) (b.eval f g) (c.eval f g) := by
    intro a b c h n f g
    funext x
    specialize h (f x) (g x)
    cases a <;> cases b <;> cases c <;>
      simpa [IteBinaryArg.eval, iteOp_eval] using h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true
  · exact ⟨.zero, .zero, .zero, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varF, .varG, .zero, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varF, .notG, .zero, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varF, .one, .zero, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varF, .zero, .varG, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varG, .one, .zero, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varF, .notG, .varG, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varF, .one, .varG, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varF, .zero, .notG, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varF, .varG, .notG, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varG, .zero, .one, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varF, .one, .notG, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varF, .zero, .one, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varF, .varG, .one, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.varF, .notG, .one, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩
  · exact ⟨.one, .one, .one, check _ _ _ fun x y ↦ by
      cases x <;> cases y <;> simp [IteBinaryArg.eval, h00, h01, h10, h11]⟩

end Papers.arxiv_2305_00039
