module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jort van Leenen, Tobias Kappé, "Octopus:
   Practical Equivalence Checking of P4 Packet Parsers", arXiv:2608.01982,
   https://arxiv.org/abs/2608.01982, DOI: https://doi.org/10.1007/978-3-032-32519-8_11. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01982.AutomataModel

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.ToFinsupp

/-!
# Relational Bit-Vector Logic and Template-Guarded Formulas

This module formalizes the relational first-order bit-vector logic, simultaneous store/buffer
substitutions, and template-guarded formulas (TGFs) used for symbolic equivalence checking of P4
packet parsers under standard Lean axioms, following Jort van Leenen and Tobias Kappé,
*Octopus: Practical Equivalence Checking of P4 Packet Parsers* (`arXiv:2608.01982`).

To avoid enumerating concrete configuration pairs across exponentially large header stores and bit
buffers, configuration pairs of two parsers `P₁` and `P₂` are represented symbolically by 5-tuples
$\gamma = \langle q^<_\gamma, q^>_\gamma, n^<_\gamma, n^>_\gamma, \varphi_\gamma \rangle$ consisting
of a control-and-buffer-length *template* $\tau_\gamma = \langle q^<_\gamma, q^>_\gamma, n^<_\gamma,
n^>_\gamma \rangle$ and a relational first-order bit-vector formula $\varphi_\gamma$ over the left
and right stores and bit buffers.

## Main declarations

- `Papers.«arxiv-2608.01982».Side`, `Papers.«arxiv-2608.01982».Term`,
  `Papers.«arxiv-2608.01982».Formula`: relational bit-vector term and first-order formula syntax
  with de Bruijn bound bit-vector variables, store/buffer terms, slicing, concatenation, and
  fixed-width bit-vector quantifiers `existsBV` and `forallBV`.
- `Papers.«arxiv-2608.01982».Term.eval`, `Papers.«arxiv-2608.01982».Formula.Holds`,
  `Papers.«arxiv-2608.01982».Formula.Sat`, `Papers.«arxiv-2608.01982».Formula.Entails`:
  denotational semantics, decidable satisfaction and finite-model entailment, and disjunction lists.
- `Papers.«arxiv-2608.01982».Term.shift`, `Papers.«arxiv-2608.01982».Formula.shift`,
  `Papers.«arxiv-2608.01982».StateSubst`, `Papers.«arxiv-2608.01982».Term.subst`,
  `Papers.«arxiv-2608.01982».Formula.subst`: de Bruijn variable shifting, simultaneous store/buffer
  substitution, and semantic commutation theorems `Term.eval_subst` and `Formula.holds_subst_iff`.
- `Papers.«arxiv-2608.01982».Template`, `Papers.«arxiv-2608.01982».TGF`,
  `Papers.«arxiv-2608.01982».initTGF`, `Papers.«arxiv-2608.01982».denoteTGFSet`,
  `Papers.«arxiv-2608.01982».denoteTGFFinset`, `Papers.«arxiv-2608.01982».disjSameTemplate`:
  templates, template-guarded formulas, validity, concrete configuration satisfaction, finite
  denotations, and same-template disjunctions.

## Source correspondence

- Relational bit-vector formulas, templates, and template-guarded formulas (TGFs): Section 4,
  Definition 4.2 (pp. 6–7) of `arXiv:2608.01982`.
- Initial TGF and same-template entailment coverage: Section 4, Algorithm 1 Lines 1–15 (p. 7) of
  `arXiv:2608.01982`.
-/

@[expose] public section

namespace Papers.arxiv_2608_01982

/-! ### 1. First-order bit-vector terms and formulas -/

/-- Parser side selector distinguishing the left (`<`) and right (`>`) parsers in relational
symbolic formulas. -/
inductive Side : Type where
  | left
  | right
  deriving DecidableEq, Repr

namespace Side

/-- Selects `H₁` for `Side.left` and `Side.right` for `H₂`. -/
def Header.{u} (side : Side) (H₁ H₂ : Type u) : Type u :=
  match side with
  | .left => H₁
  | .right => H₂

/-- Selects field-width map `size₁` for `Side.left` and `size₂` for `Side.right`. -/
def size.{u} (side : Side) {H₁ H₂ : Type u} (size₁ : H₁ → ℕ) (size₂ : H₂ → ℕ) :
    side.Header H₁ H₂ → ℕ :=
  match side with
  | .left => size₁
  | .right => size₂

end Side

/-- Bit-vector terms over left header identifiers `H₁`, right header identifiers `H₂`, left/right
packet buffers, and de Bruijn bound bit-vector variables. -/
inductive Term (H₁ H₂ : Type*) : Type _ where
  /-- De Bruijn bound bit-vector variable of index `idx`. -/
  | var (idx : ℕ) : Term H₁ H₂
  /-- Literal bit-vector constant. -/
  | const (v : List Bool) : Term H₁ H₂
  /-- Header field `h` in the left store $\mathrm{st}^<.h$. -/
  | stLeft (h : H₁) : Term H₁ H₂
  /-- Header field `h` in the right store $\mathrm{st}^>.h$. -/
  | stRight (h : H₂) : Term H₁ H₂
  /-- Buffered input bits $\mathrm{buf}^<$ of the left parser. -/
  | bufLeft : Term H₁ H₂
  /-- Buffered input bits $\mathrm{buf}^>$ of the right parser. -/
  | bufRight : Term H₁ H₂
  /-- Bit-vector concatenation $t_1 \mathbin{{+}{+}} t_2$. -/
  | concat (t₁ t₂ : Term H₁ H₂) : Term H₁ H₂
  /-- Big-endian bit-vector slice $t[\mathrm{hi}:\mathrm{lo}]$ assuming nominal width `w`. -/
  | slice (w hi lo : ℕ) (t : Term H₁ H₂) : Term H₁ H₂
  deriving DecidableEq, Repr

/-- Embeds a left-parser store expression into `Term H₁ H₂`. -/
def Expr.toTermLeft {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} : {w : ℕ} → Expr size₁ w → Term H₁ H₂
  | _, .const v => .const v
  | _, .field h => .stLeft h
  | _, .concat e₁ e₂ => .concat e₁.toTermLeft e₂.toTermLeft
  | _, .slice (w := w') hi lo _ _ e => .slice w' hi lo e.toTermLeft

/-- Embeds a right-parser store expression into `Term H₁ H₂`. -/
def Expr.toTermRight {H₁ H₂ : Type*} {size₂ : H₂ → ℕ} : {w : ℕ} → Expr size₂ w → Term H₁ H₂
  | _, .const v => .const v
  | _, .field h => .stRight h
  | _, .concat e₁ e₂ => .concat e₁.toTermRight e₂.toTermRight
  | _, .slice (w := w') hi lo _ _ e => .slice w' hi lo e.toTermRight

@[simp, grind =] theorem Expr.toTermLeft_const {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} (v : List Bool) :
    (Expr.const (size := size₁) v).toTermLeft (H₂ := H₂) = .const v := rfl
@[simp, grind =] theorem Expr.toTermLeft_field {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} (h : H₁) :
    (Expr.field (size := size₁) h).toTermLeft (H₂ := H₂) = .stLeft h := rfl
@[simp, grind =] theorem Expr.toTermLeft_concat {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} {w₁ w₂ : ℕ}
    (e₁ : Expr size₁ w₁) (e₂ : Expr size₁ w₂) :
    (Expr.concat e₁ e₂).toTermLeft (H₂ := H₂) = .concat e₁.toTermLeft e₂.toTermLeft := rfl
@[simp, grind =] theorem Expr.toTermLeft_slice {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} {w : ℕ}
    (hi lo : ℕ) (hlo : lo ≤ hi) (hhi : hi < w) (e : Expr size₁ w) :
    (Expr.slice hi lo hlo hhi e).toTermLeft (H₂ := H₂) = .slice w hi lo e.toTermLeft := rfl

@[simp, grind =] theorem Expr.toTermRight_const {H₁ H₂ : Type*} {size₂ : H₂ → ℕ} (v : List Bool) :
    (Expr.const (size := size₂) v).toTermRight (H₁ := H₁) = .const v := rfl
@[simp, grind =] theorem Expr.toTermRight_field {H₁ H₂ : Type*} {size₂ : H₂ → ℕ} (h : H₂) :
    (Expr.field (size := size₂) h).toTermRight (H₁ := H₁) = .stRight h := rfl
@[simp, grind =] theorem Expr.toTermRight_concat {H₁ H₂ : Type*} {size₂ : H₂ → ℕ} {w₁ w₂ : ℕ}
    (e₁ : Expr size₂ w₁) (e₂ : Expr size₂ w₂) :
    (Expr.concat e₁ e₂).toTermRight (H₁ := H₁) = .concat e₁.toTermRight e₂.toTermRight := rfl
@[simp, grind =] theorem Expr.toTermRight_slice {H₁ H₂ : Type*} {size₂ : H₂ → ℕ} {w : ℕ}
    (hi lo : ℕ) (hlo : lo ≤ hi) (hhi : hi < w) (e : Expr size₂ w) :
    (Expr.slice hi lo hlo hhi e).toTermRight (H₁ := H₁) = .slice w hi lo e.toTermRight := rfl

/-- First-order relational formulas over left and right stores, buffers, and bounded-width
bit-vector quantifiers. -/
inductive Formula (H₁ H₂ : Type*) : Type _ where
  /-- Truth constant $\top$. -/
  | top : Formula H₁ H₂
  /-- Falsity constant $\bot$. -/
  | bot : Formula H₁ H₂
  /-- Bit-vector equality $t_1 = t_2$. -/
  | eq (t₁ t₂ : Term H₁ H₂) : Formula H₁ H₂
  /-- Logical negation $\neg \varphi$. -/
  | not (φ : Formula H₁ H₂) : Formula H₁ H₂
  /-- Logical conjunction $\varphi \land \psi$. -/
  | and (φ ψ : Formula H₁ H₂) : Formula H₁ H₂
  /-- Logical disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : Formula H₁ H₂) : Formula H₁ H₂
  /-- Logical implication $\varphi \to \psi$. -/
  | imp (φ ψ : Formula H₁ H₂) : Formula H₁ H₂
  /-- Logical bi-implication $\varphi \leftrightarrow \psi$. -/
  | iff (φ ψ : Formula H₁ H₂) : Formula H₁ H₂
  /-- Existential bit-vector quantification $\exists y \in \{0, 1\}^{\mathrm{width}},\; \psi$. -/
  | existsBV (width : ℕ) (body : Formula H₁ H₂) : Formula H₁ H₂
  /-- Universal bit-vector quantification $\forall y \in \{0, 1\}^{\mathrm{width}},\; \psi$. -/
  | forallBV (width : ℕ) (body : Formula H₁ H₂) : Formula H₁ H₂
  deriving DecidableEq, Repr

namespace Term

variable {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}

/-- Evaluates a relational bit-vector term under bound-variable environment `env`, left store `s₁`
and buffer `b₁`, and right store `s₂` and buffer `b₂`. -/
def eval (env : List (List Bool)) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) : Term H₁ H₂ → List Bool
  | .var idx => env.getD idx []
  | .const v => v
  | .stLeft h => s₁.val h
  | .stRight h => s₂.val h
  | .bufLeft => b₁
  | .bufRight => b₂
  | .concat t₁ t₂ => t₁.eval env s₁ b₁ s₂ b₂ ++ t₂.eval env s₁ b₁ s₂ b₂
  | .slice w hi lo t => sliceBits w hi lo (t.eval env s₁ b₁ s₂ b₂)

section EvalSimp
variable (env : List (List Bool)) (s₁ : Store H₁ size₁) (b₁ : List Bool)
  (s₂ : Store H₂ size₂) (b₂ : List Bool)

@[simp, grind =] theorem eval_var (idx : ℕ) :
    (Term.var (H₁ := H₁) (H₂ := H₂) idx).eval env s₁ b₁ s₂ b₂ = env.getD idx [] := rfl
@[simp, grind =] theorem eval_const (v : List Bool) :
    (Term.const (H₁ := H₁) (H₂ := H₂) v).eval env s₁ b₁ s₂ b₂ = v := rfl
@[simp, grind =] theorem eval_stLeft (h : H₁) :
    (Term.stLeft (H₂ := H₂) h).eval env s₁ b₁ s₂ b₂ = s₁.val h := rfl
@[simp, grind =] theorem eval_stRight (h : H₂) :
    (Term.stRight (H₁ := H₁) h).eval env s₁ b₁ s₂ b₂ = s₂.val h := rfl
@[simp, grind =] theorem eval_bufLeft :
    (Term.bufLeft (H₁ := H₁) (H₂ := H₂)).eval env s₁ b₁ s₂ b₂ = b₁ := rfl
@[simp, grind =] theorem eval_bufRight :
    (Term.bufRight (H₁ := H₁) (H₂ := H₂)).eval env s₁ b₁ s₂ b₂ = b₂ := rfl
@[simp, grind =] theorem eval_concat (t₁ t₂ : Term H₁ H₂) :
    (Term.concat t₁ t₂).eval env s₁ b₁ s₂ b₂ =
      t₁.eval env s₁ b₁ s₂ b₂ ++ t₂.eval env s₁ b₁ s₂ b₂ := rfl
@[simp, grind =] theorem eval_slice (w hi lo : ℕ) (t : Term H₁ H₂) :
    (Term.slice w hi lo t).eval env s₁ b₁ s₂ b₂ =
      sliceBits w hi lo (t.eval env s₁ b₁ s₂ b₂) := rfl
end EvalSimp

end Term

/-- Evaluating an embedded left store expression agrees with `Expr.eval` on the left store. -/
@[simp, grind =]
theorem eval_toTermLeft {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ} {w : ℕ}
    (e : Expr size₁ w) (env : List (List Bool)) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    (e.toTermLeft (H₂ := H₂)).eval env s₁ b₁ s₂ b₂ = e.eval s₁ := by
  induction e with
  | const _ | field _ => rfl
  | concat _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | slice _ _ _ _ _ ih => simp [ih]

/-- Evaluating an embedded right store expression agrees with `Expr.eval` on the right store. -/
@[simp, grind =]
theorem eval_toTermRight {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ} {w : ℕ}
    (e : Expr size₂ w) (env : List (List Bool)) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    (e.toTermRight (H₁ := H₁)).eval env s₁ b₁ s₂ b₂ = e.eval s₂ := by
  induction e with
  | const _ | field _ => rfl
  | concat _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | slice _ _ _ _ _ ih => simp [ih]

namespace Formula

variable {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}

/-- Satisfaction of a relational formula under bound-variable environment `env`, left store `s₁`
and buffer `b₁`, and right store `s₂` and buffer `b₂`. -/
def Holds (env : List (List Bool)) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) : Formula H₁ H₂ → Prop
  | .top => True
  | .bot => False
  | .eq t₁ t₂ => t₁.eval env s₁ b₁ s₂ b₂ = t₂.eval env s₁ b₁ s₂ b₂
  | .not φ => ¬ Holds env s₁ b₁ s₂ b₂ φ
  | .and φ ψ => Holds env s₁ b₁ s₂ b₂ φ ∧ Holds env s₁ b₁ s₂ b₂ ψ
  | .or φ ψ => Holds env s₁ b₁ s₂ b₂ φ ∨ Holds env s₁ b₁ s₂ b₂ ψ
  | .imp φ ψ => Holds env s₁ b₁ s₂ b₂ φ → Holds env s₁ b₁ s₂ b₂ ψ
  | .iff φ ψ => Holds env s₁ b₁ s₂ b₂ φ ↔ Holds env s₁ b₁ s₂ b₂ ψ
  | .existsBV width body =>
      ∃ y : { v : List Bool // v.length = width }, Holds (y.1 :: env) s₁ b₁ s₂ b₂ body
  | .forallBV width body =>
      ∀ y : { v : List Bool // v.length = width }, Holds (y.1 :: env) s₁ b₁ s₂ b₂ body

section HoldsSimp
variable (env : List (List Bool)) (s₁ : Store H₁ size₁) (b₁ : List Bool)
  (s₂ : Store H₂ size₂) (b₂ : List Bool)

@[simp, grind =] theorem holds_top :
    Holds (H₁ := H₁) (H₂ := H₂) env s₁ b₁ s₂ b₂ .top ↔ True := Iff.rfl
@[simp, grind =] theorem holds_bot :
    Holds (H₁ := H₁) (H₂ := H₂) env s₁ b₁ s₂ b₂ .bot ↔ False := Iff.rfl
@[simp, grind =] theorem holds_eq (t₁ t₂ : Term H₁ H₂) :
    Holds env s₁ b₁ s₂ b₂ (.eq t₁ t₂) ↔
      t₁.eval env s₁ b₁ s₂ b₂ = t₂.eval env s₁ b₁ s₂ b₂ := Iff.rfl
@[simp, grind =] theorem holds_not (φ : Formula H₁ H₂) :
    Holds env s₁ b₁ s₂ b₂ (.not φ) ↔ ¬ Holds env s₁ b₁ s₂ b₂ φ := Iff.rfl
@[simp, grind =] theorem holds_and (φ ψ : Formula H₁ H₂) :
    Holds env s₁ b₁ s₂ b₂ (.and φ ψ) ↔
      Holds env s₁ b₁ s₂ b₂ φ ∧ Holds env s₁ b₁ s₂ b₂ ψ := Iff.rfl
@[simp, grind =] theorem holds_or (φ ψ : Formula H₁ H₂) :
    Holds env s₁ b₁ s₂ b₂ (.or φ ψ) ↔
      Holds env s₁ b₁ s₂ b₂ φ ∨ Holds env s₁ b₁ s₂ b₂ ψ := Iff.rfl
@[simp, grind =] theorem holds_imp (φ ψ : Formula H₁ H₂) :
    Holds env s₁ b₁ s₂ b₂ (.imp φ ψ) ↔
      (Holds env s₁ b₁ s₂ b₂ φ → Holds env s₁ b₁ s₂ b₂ ψ) := Iff.rfl
@[simp, grind =] theorem holds_iff (φ ψ : Formula H₁ H₂) :
    Holds env s₁ b₁ s₂ b₂ (.iff φ ψ) ↔
      (Holds env s₁ b₁ s₂ b₂ φ ↔ Holds env s₁ b₁ s₂ b₂ ψ) := Iff.rfl
@[simp, grind =] theorem holds_existsBV (width : ℕ) (body : Formula H₁ H₂) :
    Holds env s₁ b₁ s₂ b₂ (.existsBV width body) ↔
      ∃ y : { v : List Bool // v.length = width }, Holds (y.1 :: env) s₁ b₁ s₂ b₂ body := Iff.rfl
@[simp, grind =] theorem holds_forallBV (width : ℕ) (body : Formula H₁ H₂) :
    Holds env s₁ b₁ s₂ b₂ (.forallBV width body) ↔
      ∀ y : { v : List Bool // v.length = width }, Holds (y.1 :: env) s₁ b₁ s₂ b₂ body := Iff.rfl
end HoldsSimp

/-- Computable decision procedure for `Formula.Holds` via finite enumeration of fixed-width bit
lists at every quantifier. -/
instance instDecidableHolds (env : List (List Bool)) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) (φ : Formula H₁ H₂) :
    Decidable (Holds env s₁ b₁ s₂ b₂ φ) := by
  match φ with
  | .top => exact isTrue trivial
  | .bot => exact isFalse False.elim
  | .eq t₁ t₂ => exact inferInstanceAs (Decidable (t₁.eval env s₁ b₁ s₂ b₂ = _))
  | .not ψ =>
      have := instDecidableHolds env s₁ b₁ s₂ b₂ ψ; exact instDecidableNot
  | .and ψ₁ ψ₂ =>
      have := instDecidableHolds env s₁ b₁ s₂ b₂ ψ₁
      have := instDecidableHolds env s₁ b₁ s₂ b₂ ψ₂; exact instDecidableAnd
  | .or ψ₁ ψ₂ =>
      have := instDecidableHolds env s₁ b₁ s₂ b₂ ψ₁
      have := instDecidableHolds env s₁ b₁ s₂ b₂ ψ₂; exact instDecidableOr
  | .imp ψ₁ ψ₂ =>
      have := instDecidableHolds env s₁ b₁ s₂ b₂ ψ₁
      have := instDecidableHolds env s₁ b₁ s₂ b₂ ψ₂; exact instDecidableForall
  | .iff ψ₁ ψ₂ =>
      have := instDecidableHolds env s₁ b₁ s₂ b₂ ψ₁
      have := instDecidableHolds env s₁ b₁ s₂ b₂ ψ₂; exact instDecidableIff
  | .existsBV width body =>
      have : ∀ y : { v : List Bool // v.length = width },
          Decidable (Holds (y.1 :: env) s₁ b₁ s₂ b₂ body) :=
        fun y ↦ instDecidableHolds (y.1 :: env) s₁ b₁ s₂ b₂ body
      exact Fintype.decidableExistsFintype
  | .forallBV width body =>
      have : ∀ y : { v : List Bool // v.length = width },
          Decidable (Holds (y.1 :: env) s₁ b₁ s₂ b₂ body) :=
        fun y ↦ instDecidableHolds (y.1 :: env) s₁ b₁ s₂ b₂ body
      exact Fintype.decidableForallFintype

/-- Top-level satisfaction $\varphi(s_1, b_1, s_2, b_2)$ in the empty bound-variable environment. -/
def Sat (φ : Formula H₁ H₂) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) : Prop :=
  Holds [] s₁ b₁ s₂ b₂ φ

theorem sat_def (φ : Formula H₁ H₂) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    φ.Sat s₁ b₁ s₂ b₂ = Holds [] s₁ b₁ s₂ b₂ φ := rfl

instance instDecidableSat (φ : Formula H₁ H₂) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) : Decidable (φ.Sat s₁ b₁ s₂ b₂) :=
  instDecidableHolds [] s₁ b₁ s₂ b₂ φ

section SatSimp
variable (s₁ : Store H₁ size₁) (b₁ : List Bool) (s₂ : Store H₂ size₂) (b₂ : List Bool)

@[simp, grind =] theorem sat_top :
    (Formula.top (H₁ := H₁) (H₂ := H₂)).Sat s₁ b₁ s₂ b₂ ↔ True := Iff.rfl
@[simp, grind =] theorem sat_bot :
    (Formula.bot (H₁ := H₁) (H₂ := H₂)).Sat s₁ b₁ s₂ b₂ ↔ False := Iff.rfl
@[simp, grind =] theorem sat_eq (t₁ t₂ : Term H₁ H₂) :
    (Formula.eq t₁ t₂).Sat s₁ b₁ s₂ b₂ ↔
      t₁.eval [] s₁ b₁ s₂ b₂ = t₂.eval [] s₁ b₁ s₂ b₂ := Iff.rfl
@[simp, grind =] theorem sat_not (φ : Formula H₁ H₂) :
    (Formula.not φ).Sat s₁ b₁ s₂ b₂ ↔ ¬ φ.Sat s₁ b₁ s₂ b₂ := Iff.rfl
@[simp, grind =] theorem sat_and (φ ψ : Formula H₁ H₂) :
    (Formula.and φ ψ).Sat s₁ b₁ s₂ b₂ ↔ φ.Sat s₁ b₁ s₂ b₂ ∧ ψ.Sat s₁ b₁ s₂ b₂ := Iff.rfl
@[simp, grind =] theorem sat_or (φ ψ : Formula H₁ H₂) :
    (Formula.or φ ψ).Sat s₁ b₁ s₂ b₂ ↔ φ.Sat s₁ b₁ s₂ b₂ ∨ ψ.Sat s₁ b₁ s₂ b₂ := Iff.rfl
@[simp, grind =] theorem sat_imp (φ ψ : Formula H₁ H₂) :
    (Formula.imp φ ψ).Sat s₁ b₁ s₂ b₂ ↔ (φ.Sat s₁ b₁ s₂ b₂ → ψ.Sat s₁ b₁ s₂ b₂) := Iff.rfl
@[simp, grind =] theorem sat_iff (φ ψ : Formula H₁ H₂) :
    (Formula.iff φ ψ).Sat s₁ b₁ s₂ b₂ ↔ (φ.Sat s₁ b₁ s₂ b₂ ↔ ψ.Sat s₁ b₁ s₂ b₂) := Iff.rfl
@[simp, grind =] theorem sat_existsBV (width : ℕ) (body : Formula H₁ H₂) :
    (Formula.existsBV width body).Sat s₁ b₁ s₂ b₂ ↔
      ∃ y : { v : List Bool // v.length = width }, Holds [y.1] s₁ b₁ s₂ b₂ body := Iff.rfl
@[simp, grind =] theorem sat_forallBV (width : ℕ) (body : Formula H₁ H₂) :
    (Formula.forallBV width body).Sat s₁ b₁ s₂ b₂ ↔
      ∀ y : { v : List Bool // v.length = width }, Holds [y.1] s₁ b₁ s₂ b₂ body := Iff.rfl
end SatSimp

/-- Semantic entailment $\varphi \models_{n_1, n_2} \psi$ over all left/right stores and bit
buffers of exact widths `n₁` and `n₂`. -/
def Entails (size₁ : H₁ → ℕ) (size₂ : H₂ → ℕ) (n₁ n₂ : ℕ) (φ ψ : Formula H₁ H₂) : Prop :=
  ∀ (s₁ : Store H₁ size₁) (w₁ : { v : List Bool // v.length = n₁ })
    (s₂ : Store H₂ size₂) (w₂ : { v : List Bool // v.length = n₂ }),
    φ.Sat s₁ w₁.1 s₂ w₂.1 → ψ.Sat s₁ w₁.1 s₂ w₂.1

theorem entails_def (size₁ : H₁ → ℕ) (size₂ : H₂ → ℕ) (n₁ n₂ : ℕ) (φ ψ : Formula H₁ H₂) :
    Entails size₁ size₂ n₁ n₂ φ ψ =
      (∀ (s₁ : Store H₁ size₁) (w₁ : { v : List Bool // v.length = n₁ })
        (s₂ : Store H₂ size₂) (w₂ : { v : List Bool // v.length = n₂ }),
        φ.Sat s₁ w₁.1 s₂ w₂.1 → ψ.Sat s₁ w₁.1 s₂ w₂.1) := rfl

theorem entails_iff {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ} {n₁ n₂ : ℕ} {φ ψ : Formula H₁ H₂} :
    Entails size₁ size₂ n₁ n₂ φ ψ ↔
      ∀ (s₁ : Store H₁ size₁) (w₁ : { v : List Bool // v.length = n₁ })
        (s₂ : Store H₂ size₂) (w₂ : { v : List Bool // v.length = n₂ }),
        φ.Sat s₁ w₁.1 s₂ w₂.1 → ψ.Sat s₁ w₁.1 s₂ w₂.1 := Iff.rfl

theorem Entails.refl {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ} {n₁ n₂ : ℕ} (φ : Formula H₁ H₂) :
    Entails size₁ size₂ n₁ n₂ φ φ := fun _ _ _ _ h ↦ h

theorem Entails.trans {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ} {n₁ n₂ : ℕ} {φ ψ χ : Formula H₁ H₂}
    (h₁ : Entails size₁ size₂ n₁ n₂ φ ψ) (h₂ : Entails size₁ size₂ n₁ n₂ ψ χ) :
    Entails size₁ size₂ n₁ n₂ φ χ :=
  fun s₁ w₁ s₂ w₂ h ↦ h₂ s₁ w₁ s₂ w₂ (h₁ s₁ w₁ s₂ w₂ h)

/-- Computable decision procedure for `Formula.Entails` over finite header sets `H₁` and `H₂`. -/
instance instDecidableEntails [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    (size₁ : H₁ → ℕ) (size₂ : H₂ → ℕ) (n₁ n₂ : ℕ) (φ ψ : Formula H₁ H₂) :
    Decidable (Entails size₁ size₂ n₁ n₂ φ ψ) :=
  inferInstanceAs <|
    Decidable (∀ (s₁ : Store H₁ size₁) (w₁ : { v : List Bool // v.length = n₁ })
      (s₂ : Store H₂ size₂) (w₂ : { v : List Bool // v.length = n₂ }),
      φ.Sat s₁ w₁.1 s₂ w₂.1 → ψ.Sat s₁ w₁.1 s₂ w₂.1)

/-- Finite disjunction $\bigvee_{\psi \in L} \psi$ of a list of formulas, defaulting to `.bot` on
the empty list. -/
def disjList : List (Formula H₁ H₂) → Formula H₁ H₂
  | [] => .bot
  | φ :: rest => .or φ (disjList rest)

@[simp, grind =] theorem disjList_nil : disjList (H₁ := H₁) (H₂ := H₂) [] = .bot := rfl
@[simp, grind =] theorem disjList_cons (φ : Formula H₁ H₂) (rest : List (Formula H₁ H₂)) :
    disjList (φ :: rest) = .or φ (disjList rest) := rfl

@[simp, grind =] theorem holds_disjList_iff (L : List (Formula H₁ H₂)) (env : List (List Bool))
    (s₁ : Store H₁ size₁) (b₁ : List Bool) (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    Holds env s₁ b₁ s₂ b₂ (disjList L) ↔ ∃ φ ∈ L, Holds env s₁ b₁ s₂ b₂ φ := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp [ih]

@[simp, grind =] theorem sat_disjList_iff (L : List (Formula H₁ H₂)) (s₁ : Store H₁ size₁)
    (b₁ : List Bool) (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    (disjList L).Sat s₁ b₁ s₂ b₂ ↔ ∃ φ ∈ L, φ.Sat s₁ b₁ s₂ b₂ :=
  holds_disjList_iff L [] s₁ b₁ s₂ b₂

end Formula

/-! ### 2. De Bruijn shifting and simultaneous store/buffer substitution -/

/-- Shifts de Bruijn indices `≥ cutoff` in a bit-vector term up by `1`. -/
def Term.shift {H₁ H₂ : Type*} (cutoff : ℕ) : Term H₁ H₂ → Term H₁ H₂
  | .var idx => if idx < cutoff then .var idx else .var (idx + 1)
  | .const v => .const v
  | .stLeft h => .stLeft h
  | .stRight h => .stRight h
  | .bufLeft => .bufLeft
  | .bufRight => .bufRight
  | .concat t₁ t₂ => .concat (t₁.shift cutoff) (t₂.shift cutoff)
  | .slice w hi lo t => .slice w hi lo (t.shift cutoff)

namespace Term

variable {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}

@[simp, grind =] theorem shift_var (cutoff idx : ℕ) :
    (Term.var (H₁ := H₁) (H₂ := H₂) idx).shift cutoff =
      if idx < cutoff then .var idx else .var (idx + 1) := rfl
@[simp, grind =] theorem shift_const (cutoff : ℕ) (v : List Bool) :
    (Term.const (H₁ := H₁) (H₂ := H₂) v).shift cutoff = .const v := rfl
@[simp, grind =] theorem shift_stLeft (cutoff : ℕ) (h : H₁) :
    (Term.stLeft (H₂ := H₂) h).shift cutoff = .stLeft h := rfl
@[simp, grind =] theorem shift_stRight (cutoff : ℕ) (h : H₂) :
    (Term.stRight (H₁ := H₁) h).shift cutoff = .stRight h := rfl
@[simp, grind =] theorem shift_bufLeft (cutoff : ℕ) :
    (Term.bufLeft (H₁ := H₁) (H₂ := H₂)).shift cutoff = .bufLeft := rfl
@[simp, grind =] theorem shift_bufRight (cutoff : ℕ) :
    (Term.bufRight (H₁ := H₁) (H₂ := H₂)).shift cutoff = .bufRight := rfl
@[simp, grind =] theorem shift_concat (cutoff : ℕ) (t₁ t₂ : Term H₁ H₂) :
    (Term.concat t₁ t₂).shift cutoff = .concat (t₁.shift cutoff) (t₂.shift cutoff) := rfl
@[simp, grind =] theorem shift_slice (cutoff w hi lo : ℕ) (t : Term H₁ H₂) :
    (Term.slice w hi lo t).shift cutoff = .slice w hi lo (t.shift cutoff) := rfl

private theorem getD_insert (env₁ env₂ : List (List Bool)) (y : List Bool) (idx : ℕ) :
    (env₁ ++ y :: env₂).getD (if idx < env₁.length then idx else idx + 1) [] =
      (env₁ ++ env₂).getD idx [] := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with hlt
  · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · have hle : env₁.length ≤ idx := Nat.le_of_not_lt hlt
    have hle' : env₁.length ≤ idx + 1 := by omega
    rw [List.getElem?_append_right hle', List.getElem?_append_right hle]
    have hsub : idx + 1 - env₁.length = (idx - env₁.length) + 1 := by omega
    rw [hsub, List.getElem?_cons_succ]

/-- Shifting a term at `env₁.length` preserves evaluation when inserting `y` after `env₁`. -/
theorem eval_shift (t : Term H₁ H₂) (env₁ env₂ : List (List Bool)) (y : List Bool)
    (s₁ : Store H₁ size₁) (b₁ : List Bool) (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    (t.shift env₁.length).eval (env₁ ++ y :: env₂) s₁ b₁ s₂ b₂ =
      t.eval (env₁ ++ env₂) s₁ b₁ s₂ b₂ := by
  induction t with
  | var idx =>
      have h := getD_insert env₁ env₂ y idx
      simp only [shift_var]; split_ifs with hlt <;> simp_all
  | const _ | stLeft _ | stRight _ | bufLeft | bufRight => rfl
  | concat _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | slice _ _ _ _ ih => simp [ih]

/-- Shifting a term at cutoff `0` preserves evaluation under an extended head environment
`y :: env`. -/
@[simp, grind =] theorem eval_shift_zero (t : Term H₁ H₂) (y : List Bool) (env : List (List Bool))
    (s₁ : Store H₁ size₁) (b₁ : List Bool) (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    (t.shift 0).eval (y :: env) s₁ b₁ s₂ b₂ = t.eval env s₁ b₁ s₂ b₂ :=
  t.eval_shift [] env y s₁ b₁ s₂ b₂

end Term

/-- Shifts free de Bruijn indices `≥ cutoff` in a relational formula up by `1`. -/
def Formula.shift {H₁ H₂ : Type*} (cutoff : ℕ) : Formula H₁ H₂ → Formula H₁ H₂
  | .top => .top
  | .bot => .bot
  | .eq t₁ t₂ => .eq (t₁.shift cutoff) (t₂.shift cutoff)
  | .not φ => .not (φ.shift cutoff)
  | .and φ ψ => .and (φ.shift cutoff) (ψ.shift cutoff)
  | .or φ ψ => .or (φ.shift cutoff) (ψ.shift cutoff)
  | .imp φ ψ => .imp (φ.shift cutoff) (ψ.shift cutoff)
  | .iff φ ψ => .iff (φ.shift cutoff) (ψ.shift cutoff)
  | .existsBV width body => .existsBV width (body.shift (cutoff + 1))
  | .forallBV width body => .forallBV width (body.shift (cutoff + 1))

namespace Formula

variable {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}

/-- Shifting a formula at `env₁.length` preserves satisfaction when inserting `y` after `env₁`. -/
theorem holds_shift_iff (φ : Formula H₁ H₂) (env₁ env₂ : List (List Bool)) (y : List Bool)
    (s₁ : Store H₁ size₁) (b₁ : List Bool) (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    Holds (env₁ ++ y :: env₂) s₁ b₁ s₂ b₂ (φ.shift env₁.length) ↔
      Holds (env₁ ++ env₂) s₁ b₁ s₂ b₂ φ := by
  induction φ generalizing env₁ with
  | top | bot => rfl
  | eq t₁ t₂ => simp [Formula.shift, t₁.eval_shift env₁ env₂ y, t₂.eval_shift env₁ env₂ y]
  | not _ ih => simp [Formula.shift, ih env₁]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | iff _ _ ih₁ ih₂ =>
      simp [Formula.shift, ih₁ env₁, ih₂ env₁]
  | existsBV width body ih =>
      simp only [Formula.shift, holds_existsBV]; exact exists_congr fun z ↦ ih (z.1 :: env₁)
  | forallBV width body ih =>
      simp only [Formula.shift, holds_forallBV]; exact forall_congr' fun z ↦ ih (z.1 :: env₁)

/-- Shifting a formula at cutoff `0` preserves satisfaction under `y :: env`. -/
@[simp, grind =] theorem holds_shift_zero_iff (φ : Formula H₁ H₂) (y : List Bool)
    (env : List (List Bool)) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    Holds (y :: env) s₁ b₁ s₂ b₂ (φ.shift 0) ↔ Holds env s₁ b₁ s₂ b₂ φ :=
  φ.holds_shift_iff [] env y s₁ b₁ s₂ b₂

end Formula

/-- Simultaneous substitution replacing left/right store field accesses and packet buffers with
bit-vector terms. -/
structure StateSubst (H₁ H₂ : Type*) where
  /-- Replacement term for left store field `h`. -/
  stLeft : H₁ → Term H₁ H₂
  /-- Replacement term for left buffer `bufLeft`. -/
  bufLeft : Term H₁ H₂
  /-- Replacement term for right store field `h`. -/
  stRight : H₂ → Term H₁ H₂
  /-- Replacement term for right buffer `bufRight`. -/
  bufRight : Term H₁ H₂

namespace StateSubst

variable {H₁ H₂ : Type*}

/-- Identity store/buffer substitution. -/
def id (H₁ H₂ : Type*) : StateSubst H₁ H₂ := ⟨Term.stLeft, .bufLeft, Term.stRight, .bufRight⟩

/-- Shifts every replacement term in `σ` up by `1` at cutoff `0` when crossing a quantifier
binder. -/
def shift (σ : StateSubst H₁ H₂) : StateSubst H₁ H₂ :=
  ⟨fun h ↦ (σ.stLeft h).shift 0, σ.bufLeft.shift 0,
    fun h ↦ (σ.stRight h).shift 0, σ.bufRight.shift 0⟩

@[simp, grind =] theorem shift_stLeft (σ : StateSubst H₁ H₂) (h : H₁) :
    σ.shift.stLeft h = (σ.stLeft h).shift 0 := rfl
@[simp, grind =] theorem shift_bufLeft (σ : StateSubst H₁ H₂) :
    σ.shift.bufLeft = σ.bufLeft.shift 0 := rfl
@[simp, grind =] theorem shift_stRight (σ : StateSubst H₁ H₂) (h : H₂) :
    σ.shift.stRight h = (σ.stRight h).shift 0 := rfl
@[simp, grind =] theorem shift_bufRight (σ : StateSubst H₁ H₂) :
    σ.shift.bufRight = σ.bufRight.shift 0 := rfl

end StateSubst

/-- Applies simultaneous store/buffer substitution `σ` to a bit-vector term. -/
def Term.subst {H₁ H₂ : Type*} (σ : StateSubst H₁ H₂) : Term H₁ H₂ → Term H₁ H₂
  | .var idx => .var idx
  | .const v => .const v
  | .stLeft h => σ.stLeft h
  | .stRight h => σ.stRight h
  | .bufLeft => σ.bufLeft
  | .bufRight => σ.bufRight
  | .concat t₁ t₂ => .concat (t₁.subst σ) (t₂.subst σ)
  | .slice w hi lo t => .slice w hi lo (t.subst σ)

/-- Applies simultaneous store/buffer substitution `σ` to a relational formula, shifting `σ`
whenever crossing a bounded bit-vector quantifier. -/
def Formula.subst {H₁ H₂ : Type*} (σ : StateSubst H₁ H₂) : Formula H₁ H₂ → Formula H₁ H₂
  | .top => .top
  | .bot => .bot
  | .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | .not φ => .not (φ.subst σ)
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | .iff φ ψ => .iff (φ.subst σ) (ψ.subst σ)
  | .existsBV width body => .existsBV width (body.subst σ.shift)
  | .forallBV width body => .forallBV width (body.subst σ.shift)

namespace Term

variable {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}

@[simp, grind =] theorem subst_var (σ : StateSubst H₁ H₂) (idx : ℕ) :
    (Term.var idx).subst σ = .var idx := rfl
@[simp, grind =] theorem subst_const (σ : StateSubst H₁ H₂) (v : List Bool) :
    (Term.const v).subst σ = .const v := rfl
@[simp, grind =] theorem subst_stLeft (σ : StateSubst H₁ H₂) (h : H₁) :
    (Term.stLeft h).subst σ = σ.stLeft h := rfl
@[simp, grind =] theorem subst_stRight (σ : StateSubst H₁ H₂) (h : H₂) :
    (Term.stRight h).subst σ = σ.stRight h := rfl
@[simp, grind =] theorem subst_bufLeft (σ : StateSubst H₁ H₂) :
    (Term.bufLeft).subst σ = σ.bufLeft := rfl
@[simp, grind =] theorem subst_bufRight (σ : StateSubst H₁ H₂) :
    (Term.bufRight).subst σ = σ.bufRight := rfl
@[simp, grind =] theorem subst_concat (σ : StateSubst H₁ H₂) (t₁ t₂ : Term H₁ H₂) :
    (Term.concat t₁ t₂).subst σ = .concat (t₁.subst σ) (t₂.subst σ) := rfl
@[simp, grind =] theorem subst_slice (σ : StateSubst H₁ H₂) (w hi lo : ℕ) (t : Term H₁ H₂) :
    (Term.slice w hi lo t).subst σ = .slice w hi lo (t.subst σ) := rfl

/-- Semantic substitution commutation for terms: evaluating `t.subst σ` agrees with evaluating `t`
in the stores and buffers obtained by evaluating `σ`. -/
theorem eval_subst (t : Term H₁ H₂) (σ : StateSubst H₁ H₂) (env : List (List Bool))
    (s₁ : Store H₁ size₁) (b₁ : List Bool) (s₂ : Store H₂ size₂) (b₂ : List Bool)
    (hs₁ : ∀ h : H₁, ((σ.stLeft h).eval env s₁ b₁ s₂ b₂).length = size₁ h)
    (hs₂ : ∀ h : H₂, ((σ.stRight h).eval env s₁ b₁ s₂ b₂).length = size₂ h) :
    (t.subst σ).eval env s₁ b₁ s₂ b₂ =
      t.eval env
        ⟨fun h ↦ (σ.stLeft h).eval env s₁ b₁ s₂ b₂, hs₁⟩
        (σ.bufLeft.eval env s₁ b₁ s₂ b₂)
        ⟨fun h ↦ (σ.stRight h).eval env s₁ b₁ s₂ b₂, hs₂⟩
        (σ.bufRight.eval env s₁ b₁ s₂ b₂) := by
  induction t with
  | var _ | const _ | stLeft _ | stRight _ | bufLeft | bufRight => rfl
  | concat _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | slice _ _ _ _ ih => simp [ih]

end Term

namespace Formula

variable {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}

@[simp, grind =] theorem subst_top (σ : StateSubst H₁ H₂) : (Formula.top).subst σ = .top := rfl
@[simp, grind =] theorem subst_bot (σ : StateSubst H₁ H₂) : (Formula.bot).subst σ = .bot := rfl
@[simp, grind =] theorem subst_eq (σ : StateSubst H₁ H₂) (t₁ t₂ : Term H₁ H₂) :
    (Formula.eq t₁ t₂).subst σ = .eq (t₁.subst σ) (t₂.subst σ) := rfl
@[simp, grind =] theorem subst_not (σ : StateSubst H₁ H₂) (φ : Formula H₁ H₂) :
    (Formula.not φ).subst σ = .not (φ.subst σ) := rfl
@[simp, grind =] theorem subst_and (σ : StateSubst H₁ H₂) (φ ψ : Formula H₁ H₂) :
    (Formula.and φ ψ).subst σ = .and (φ.subst σ) (ψ.subst σ) := rfl
@[simp, grind =] theorem subst_or (σ : StateSubst H₁ H₂) (φ ψ : Formula H₁ H₂) :
    (Formula.or φ ψ).subst σ = .or (φ.subst σ) (ψ.subst σ) := rfl
@[simp, grind =] theorem subst_imp (σ : StateSubst H₁ H₂) (φ ψ : Formula H₁ H₂) :
    (Formula.imp φ ψ).subst σ = .imp (φ.subst σ) (ψ.subst σ) := rfl
@[simp, grind =] theorem subst_iff (σ : StateSubst H₁ H₂) (φ ψ : Formula H₁ H₂) :
    (Formula.iff φ ψ).subst σ = .iff (φ.subst σ) (ψ.subst σ) := rfl
@[simp, grind =] theorem subst_existsBV (σ : StateSubst H₁ H₂) (width : ℕ) (body : Formula H₁ H₂) :
    (Formula.existsBV width body).subst σ = .existsBV width (body.subst σ.shift) := rfl
@[simp, grind =] theorem subst_forallBV (σ : StateSubst H₁ H₂) (width : ℕ) (body : Formula H₁ H₂) :
    (Formula.forallBV width body).subst σ = .forallBV width (body.subst σ.shift) := rfl

/-- Semantic substitution commutation for formulas: `φ.subst σ` holds in `(env, s₁, b₁, s₂, b₂)`
if and only if `φ` holds in the stores and buffers obtained by evaluating `σ`. -/
theorem holds_subst_iff (φ : Formula H₁ H₂) (σ : StateSubst H₁ H₂) (env : List (List Bool))
    (s₁ : Store H₁ size₁) (b₁ : List Bool) (s₂ : Store H₂ size₂) (b₂ : List Bool)
    (hs₁ : ∀ h : H₁, ((σ.stLeft h).eval env s₁ b₁ s₂ b₂).length = size₁ h)
    (hs₂ : ∀ h : H₂, ((σ.stRight h).eval env s₁ b₁ s₂ b₂).length = size₂ h) :
    Holds env s₁ b₁ s₂ b₂ (φ.subst σ) ↔
      Holds env
        ⟨fun h ↦ (σ.stLeft h).eval env s₁ b₁ s₂ b₂, hs₁⟩
        (σ.bufLeft.eval env s₁ b₁ s₂ b₂)
        ⟨fun h ↦ (σ.stRight h).eval env s₁ b₁ s₂ b₂, hs₂⟩
        (σ.bufRight.eval env s₁ b₁ s₂ b₂)
        φ := by
  induction φ generalizing σ env with
  | top | bot => rfl
  | eq t₁ t₂ =>
      simp [t₁.eval_subst σ env s₁ b₁ s₂ b₂ hs₁ hs₂, t₂.eval_subst σ env s₁ b₁ s₂ b₂ hs₁ hs₂]
  | not _ ih => simp [ih σ env hs₁ hs₂]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | iff _ _ ih₁ ih₂ =>
      simp [ih₁ σ env hs₁ hs₂, ih₂ σ env hs₁ hs₂]
  | existsBV width body ih =>
      simp only [subst_existsBV, holds_existsBV]; refine exists_congr fun y ↦ ?_
      have hs₁' (h : H₁) :
          ((σ.shift.stLeft h).eval (y.1 :: env) s₁ b₁ s₂ b₂).length = size₁ h := by simp [hs₁ h]
      have hs₂' (h : H₂) :
          ((σ.shift.stRight h).eval (y.1 :: env) s₁ b₁ s₂ b₂).length = size₂ h := by simp [hs₂ h]
      refine (ih σ.shift (y.1 :: env) hs₁' hs₂').trans ?_
      have h₁ : (⟨_, hs₁'⟩ : Store H₁ size₁) = ⟨_, hs₁⟩ := by ext : 2; simp
      have h₂ : (⟨_, hs₂'⟩ : Store H₂ size₂) = ⟨_, hs₂⟩ := by ext : 2; simp
      rw [h₁, h₂]; simp
  | forallBV width body ih =>
      simp only [subst_forallBV, holds_forallBV]; refine forall_congr' fun y ↦ ?_
      have hs₁' (h : H₁) :
          ((σ.shift.stLeft h).eval (y.1 :: env) s₁ b₁ s₂ b₂).length = size₁ h := by simp [hs₁ h]
      have hs₂' (h : H₂) :
          ((σ.shift.stRight h).eval (y.1 :: env) s₁ b₁ s₂ b₂).length = size₂ h := by simp [hs₂ h]
      refine (ih σ.shift (y.1 :: env) hs₁' hs₂').trans ?_
      have h₁ : (⟨_, hs₁'⟩ : Store H₁ size₁) = ⟨_, hs₁⟩ := by ext : 2; simp
      have h₂ : (⟨_, hs₂'⟩ : Store H₂ size₂) = ⟨_, hs₂⟩ := by ext : 2; simp
      rw [h₁, h₂]; simp

/-- Special case of `holds_subst_iff` when only buffer terms are substituted. -/
theorem holds_subst_bufOnly_iff (φ : Formula H₁ H₂) (bufL bufR : Term H₁ H₂)
    (env : List (List Bool)) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    Holds env s₁ b₁ s₂ b₂ (φ.subst ⟨Term.stLeft, bufL, Term.stRight, bufR⟩) ↔
      Holds env s₁ (bufL.eval env s₁ b₁ s₂ b₂) s₂ (bufR.eval env s₁ b₁ s₂ b₂) φ :=
  φ.holds_subst_iff ⟨Term.stLeft, bufL, Term.stRight, bufR⟩ env s₁ b₁ s₂ b₂
    s₁.length_val s₂.length_val

end Formula

/-! ### 3. Templates and template-guarded formulas (TGFs) -/

/-- Control-and-buffer-length template $\tau = \langle q^<, q^>, n^<, n^> \rangle$ tracking left and
right parser states and buffered bit counts. -/
@[ext]
structure Template (Q₁ Q₂ : Type*) where
  /-- Current control state of the left parser. -/
  qLeft : Q₁
  /-- Current control state of the right parser. -/
  qRight : Q₂
  /-- Number of buffered bits in the left parser. -/
  nLeft : ℕ
  /-- Number of buffered bits in the right parser. -/
  nRight : ℕ
  deriving DecidableEq, Repr

/-- A template-guarded formula $\gamma = \langle q^<_\gamma, q^>_\gamma, n^<_\gamma, n^>_\gamma,
\varphi_\gamma \rangle$ representing a symbolic set of pairs of concrete configurations of `P₁` and
`P₂`. -/
@[ext]
structure TGF (P₁ P₂ : P4Parser) where
  /-- Left parser control state $q^<_\gamma$. -/
  qLeft : P₁.State
  /-- Right parser control state $q^>_\gamma$. -/
  qRight : P₂.State
  /-- Left buffer bit length $n^<_\gamma$. -/
  nLeft : ℕ
  /-- Right buffer bit length $n^>_\gamma$. -/
  nRight : ℕ
  /-- Relational bit-vector constraint $\varphi_\gamma$ over stores and buffers. -/
  formula : Formula P₁.Header P₂.Header
  deriving DecidableEq

namespace TGF

variable {P₁ P₂ : P4Parser}

/-- Underlying template $\tau_\gamma = \langle q^<_\gamma, q^>_\gamma, n^<_\gamma, n^>_\gamma
\rangle$ of a TGF $\gamma$. -/
def template (γ : TGF P₁ P₂) : Template P₁.State P₂.State :=
  ⟨γ.qLeft, γ.qRight, γ.nLeft, γ.nRight⟩

theorem template_def (γ : TGF P₁ P₂) :
    γ.template = ⟨γ.qLeft, γ.qRight, γ.nLeft, γ.nRight⟩ := rfl

@[simp, grind =] theorem template_qLeft (γ : TGF P₁ P₂) : γ.template.qLeft = γ.qLeft := rfl
@[simp, grind =] theorem template_qRight (γ : TGF P₁ P₂) : γ.template.qRight = γ.qRight := rfl
@[simp, grind =] theorem template_nLeft (γ : TGF P₁ P₂) : γ.template.nLeft = γ.nLeft := rfl
@[simp, grind =] theorem template_nRight (γ : TGF P₁ P₂) : γ.template.nRight = γ.nRight := rfl

/-- Buffer-capacity well-formedness invariant $n^<_\gamma < \mathrm{bufCap}(q^<_\gamma) \land
n^>_\gamma < \mathrm{bufCap}(q^>_\gamma)$. -/
def IsValid (γ : TGF P₁ P₂) : Prop :=
  γ.nLeft < P₁.bufCap γ.qLeft ∧ γ.nRight < P₂.bufCap γ.qRight

theorem isValid_def (γ : TGF P₁ P₂) :
    γ.IsValid = (γ.nLeft < P₁.bufCap γ.qLeft ∧ γ.nRight < P₂.bufCap γ.qRight) := rfl

@[simp, grind =]
theorem isValid_iff (γ : TGF P₁ P₂) :
    γ.IsValid ↔ γ.nLeft < P₁.bufCap γ.qLeft ∧ γ.nRight < P₂.bufCap γ.qRight := Iff.rfl

instance instDecidableIsValid (γ : TGF P₁ P₂) : Decidable γ.IsValid :=
  inferInstanceAs (Decidable (γ.nLeft < P₁.bufCap γ.qLeft ∧ γ.nRight < P₂.bufCap γ.qRight))

/-- Concrete satisfaction relation `(c₁, c₂) ⊨ γ`: states and buffer lengths match `γ.template` and
`(c₁.store, c₁.buf, c₂.store, c₂.buf)` satisfies `γ.formula`. -/
def Models (γ : TGF P₁ P₂) (c₁ : P₁.Config) (c₂ : P₂.Config) : Prop :=
  c₁.state = γ.qLeft ∧ c₂.state = γ.qRight ∧
    c₁.buf.length = γ.nLeft ∧ c₂.buf.length = γ.nRight ∧
    γ.formula.Sat c₁.store c₁.buf c₂.store c₂.buf

theorem models_def (γ : TGF P₁ P₂) (c₁ : P₁.Config) (c₂ : P₂.Config) :
    γ.Models c₁ c₂ =
      (c₁.state = γ.qLeft ∧ c₂.state = γ.qRight ∧
        c₁.buf.length = γ.nLeft ∧ c₂.buf.length = γ.nRight ∧
        γ.formula.Sat c₁.store c₁.buf c₂.store c₂.buf) := rfl

@[simp, grind =]
theorem models_iff (γ : TGF P₁ P₂) (c₁ : P₁.Config) (c₂ : P₂.Config) :
    γ.Models c₁ c₂ ↔
      c₁.state = γ.qLeft ∧ c₂.state = γ.qRight ∧
        c₁.buf.length = γ.nLeft ∧ c₂.buf.length = γ.nRight ∧
        γ.formula.Sat c₁.store c₁.buf c₂.store c₂.buf := Iff.rfl

instance instDecidableModels (γ : TGF P₁ P₂) (c₁ : P₁.Config) (c₂ : P₂.Config) :
    Decidable (γ.Models c₁ c₂) :=
  inferInstanceAs <| Decidable
    (c₁.state = γ.qLeft ∧ c₂.state = γ.qRight ∧
      c₁.buf.length = γ.nLeft ∧ c₂.buf.length = γ.nRight ∧
      γ.formula.Sat c₁.store c₁.buf c₂.store c₂.buf)

/-- Any concrete configuration pair modeled by `γ` determines `γ.template` uniquely. -/
theorem template_eq_of_models {γ : TGF P₁ P₂} {c₁ : P₁.Config} {c₂ : P₂.Config}
    (h : γ.Models c₁ c₂) :
    γ.template = ⟨c₁.state, c₂.state, c₁.buf.length, c₂.buf.length⟩ := by
  rcases h with ⟨h₁, h₂, h₃, h₄, _⟩
  ext <;> simp [h₁, h₂, h₃, h₄]

/-- Every satisfiable TGF automatically satisfies `TGF.IsValid`. -/
theorem isValid_of_models {γ : TGF P₁ P₂} {c₁ : P₁.Config} {c₂ : P₂.Config}
    (h : γ.Models c₁ c₂) : γ.IsValid := by
  rcases h with ⟨h₁, h₂, h₃, h₄, _⟩
  exact ⟨h₁ ▸ h₃ ▸ c₁.buf_lt, h₂ ▸ h₄ ▸ c₂.buf_lt⟩

end TGF

/-- Initial template-guarded formula $\langle \mathsf{start}, \mathsf{start}, 0, 0, \top \rangle$
representing all pairs of initial parser configurations with arbitrary uninitialized stores. -/
def initTGF (P₁ P₂ : P4Parser) : TGF P₁ P₂ :=
  ⟨P₁.start, P₂.start, 0, 0, .top⟩

theorem initTGF_def (P₁ P₂ : P4Parser) :
    initTGF P₁ P₂ = ⟨P₁.start, P₂.start, 0, 0, .top⟩ := rfl

@[simp, grind =] theorem initTGF_qLeft (P₁ P₂ : P4Parser) :
    (initTGF P₁ P₂).qLeft = P₁.start := rfl
@[simp, grind =] theorem initTGF_qRight (P₁ P₂ : P4Parser) :
    (initTGF P₁ P₂).qRight = P₂.start := rfl
@[simp, grind =] theorem initTGF_nLeft (P₁ P₂ : P4Parser) : (initTGF P₁ P₂).nLeft = 0 := rfl
@[simp, grind =] theorem initTGF_nRight (P₁ P₂ : P4Parser) : (initTGF P₁ P₂).nRight = 0 := rfl
@[simp, grind =] theorem initTGF_formula (P₁ P₂ : P4Parser) :
    (initTGF P₁ P₂).formula = .top := rfl

/-- `initTGF P₁ P₂` always satisfies buffer-capacity validity. -/
theorem isValid_initTGF (P₁ P₂ : P4Parser) : (initTGF P₁ P₂).IsValid :=
  ⟨P₁.bufCap_pos P₁.start, P₂.bufCap_pos P₂.start⟩

/-- `initTGF P₁ P₂` models every pair of initial configurations
`(P₁.initConfig s₁, P₂.initConfig s₂)`. -/
theorem initTGF_models_initConfig (P₁ P₂ : P4Parser)
    (s₁ : Store P₁.Header P₁.headerSize) (s₂ : Store P₂.Header P₂.headerSize) :
    (initTGF P₁ P₂).Models (P₁.initConfig s₁) (P₂.initConfig s₂) := by
  simp [TGF.models_iff]

/-- Relational configuration-pair denotation $\llbracket S \rrbracket \subseteq C_1 \times C_2$ of a
finite set `S` of TGFs. -/
def denoteTGFSet (P₁ P₂ : P4Parser) (S : Finset (TGF P₁ P₂))
    (c₁ : P₁.Config) (c₂ : P₂.Config) : Prop :=
  ∃ γ ∈ S, γ.Models c₁ c₂

theorem denoteTGFSet_def (P₁ P₂ : P4Parser) (S : Finset (TGF P₁ P₂))
    (c₁ : P₁.Config) (c₂ : P₂.Config) :
    denoteTGFSet P₁ P₂ S c₁ c₂ = (∃ γ ∈ S, γ.Models c₁ c₂) := rfl

@[simp, grind =]
theorem denoteTGFSet_iff (P₁ P₂ : P4Parser) (S : Finset (TGF P₁ P₂))
    (c₁ : P₁.Config) (c₂ : P₂.Config) :
    denoteTGFSet P₁ P₂ S c₁ c₂ ↔ ∃ γ ∈ S, γ.Models c₁ c₂ := Iff.rfl

instance instDecidableDenoteTGFSet (P₁ P₂ : P4Parser) (S : Finset (TGF P₁ P₂))
    (c₁ : P₁.Config) (c₂ : P₂.Config) : Decidable (denoteTGFSet P₁ P₂ S c₁ c₂) :=
  inferInstanceAs (Decidable (∃ γ ∈ S, γ.Models c₁ c₂))

/-- Finite set of concrete configuration pairs `(c₁, c₂)` modeled by at least one TGF in `S`. -/
def denoteTGFFinset (P₁ P₂ : P4Parser) (S : Finset (TGF P₁ P₂)) :
    Finset (P₁.Config × P₂.Config) :=
  Finset.univ.filter fun p ↦ denoteTGFSet P₁ P₂ S p.1 p.2

theorem denoteTGFFinset_def (P₁ P₂ : P4Parser) (S : Finset (TGF P₁ P₂)) :
    denoteTGFFinset P₁ P₂ S = Finset.univ.filter fun p ↦ denoteTGFSet P₁ P₂ S p.1 p.2 := rfl

@[simp, grind =]
theorem mem_denoteTGFFinset_iff (P₁ P₂ : P4Parser) (S : Finset (TGF P₁ P₂))
    (p : P₁.Config × P₂.Config) :
    p ∈ denoteTGFFinset P₁ P₂ S ↔ ∃ γ ∈ S, γ.Models p.1 p.2 := by
  simp [denoteTGFFinset]

/-- Disjunction $\bigvee \{ \varphi_{\gamma'} \mid \gamma' \in S,\; \tau_{\gamma'} = \tau \}$ of all
formulas in `S` sharing template `τ`. -/
noncomputable def disjSameTemplate (P₁ P₂ : P4Parser) (S : Finset (TGF P₁ P₂))
    (τ : Template P₁.State P₂.State) : Formula P₁.Header P₂.Header :=
  Formula.disjList (((S.filter fun γ ↦ γ.template = τ).toList).map TGF.formula)

theorem disjSameTemplate_def (P₁ P₂ : P4Parser) (S : Finset (TGF P₁ P₂))
    (τ : Template P₁.State P₂.State) :
    disjSameTemplate P₁ P₂ S τ =
      Formula.disjList (((S.filter fun γ ↦ γ.template = τ).toList).map TGF.formula) := rfl

@[simp, grind =]
theorem sat_disjSameTemplate_iff (P₁ P₂ : P4Parser) (S : Finset (TGF P₁ P₂))
    (τ : Template P₁.State P₂.State) (s₁ : Store P₁.Header P₁.headerSize) (b₁ : List Bool)
    (s₂ : Store P₂.Header P₂.headerSize) (b₂ : List Bool) :
    (disjSameTemplate P₁ P₂ S τ).Sat s₁ b₁ s₂ b₂ ↔
      ∃ γ ∈ S, γ.template = τ ∧ γ.formula.Sat s₁ b₁ s₂ b₂ := by
  simp only [disjSameTemplate, Formula.sat_disjList_iff, List.mem_map, Finset.mem_toList,
    Finset.mem_filter]
  exact ⟨fun ⟨_, ⟨γ, ⟨hS, hτ⟩, rfl⟩, hsat⟩ ↦ ⟨γ, hS, hτ, hsat⟩,
    fun ⟨γ, hS, hτ, hsat⟩ ↦ ⟨γ.formula, ⟨γ, ⟨hS, hτ⟩, rfl⟩, hsat⟩⟩

end Papers.arxiv_2608_01982
