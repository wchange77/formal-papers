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

public import Papers.arxiv_2608_01982.SymbolicLogic

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod

/-!
# Symbolic Leap-Step Postconditions, Transitions, and Successor Generation

This module builds on `Papers.«arxiv-2608.01982».SymbolicLogic` to formalize symbolic buffer
extension (`extendFormula`), strongest postcondition transformers (`spOpLeft`, `spOpRight`, `spOp`,
`spDiscardLeft`, `spDiscardRight`), exclusive `select`-branch symbolic transitions (`stTransLeft`,
`stTransRight`), and symbolic leap-step successor generation (`succTGFs`) together with their
exactness theorems under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.01982».extendFormula`, `Papers.«arxiv-2608.01982».sat_extendFormula_iff`:
  symbolic $\ell$-bit buffer extension $\mathsf{Extend}(\varphi, \ell)$ and its exactness theorem.
- `Papers.«arxiv-2608.01982».spOpLeft`, `Papers.«arxiv-2608.01982».spOpRight`,
  `Papers.«arxiv-2608.01982».spOp`, `Papers.«arxiv-2608.01982».sat_spOpLeft_iff`,
  `Papers.«arxiv-2608.01982».sat_spOpRight_iff`: strongest postcondition transformers
  $\mathrm{SP}^<$ and $\mathrm{SP}^>$ on operation blocks and their exactness theorems.
- `Papers.«arxiv-2608.01982».spDiscardLeft`, `Papers.«arxiv-2608.01982».spDiscardRight`,
  `Papers.«arxiv-2608.01982».sat_spDiscardLeft_iff`,
  `Papers.«arxiv-2608.01982».sat_spDiscardRight_iff`: single-bit terminal buffer discard
  transformers and their exactness theorems.
- `Papers.«arxiv-2608.01982».stTransLeft`, `Papers.«arxiv-2608.01982».stTransRight`,
  `Papers.«arxiv-2608.01982».exists_mem_stTransLeft_iff`,
  `Papers.«arxiv-2608.01982».exists_mem_stTransRight_iff`: exclusive symbolic transition branches
  $\mathrm{ST}^<$ and $\mathrm{ST}^>$ and their exactness theorems.
- `Papers.«arxiv-2608.01982».succTGFs`, `Papers.«arxiv-2608.01982».isValid_of_mem_succTGFs`,
  `Papers.«arxiv-2608.01982».exists_succTGFs_models_iff`: symbolic leap-step successor TGFs,
  validity preservation, and master symbolic step exactness.

## Source correspondence

- Buffer extension $\mathsf{Extend}(\varphi, \ell)$ and strongest postcondition rules
  $\mathrm{SP}^\lessgtr(\varphi, \mathrm{prog})$: Section 4 and Figure 2 (pp. 7–8) of
  `arXiv:2608.01982`.
- Exclusive `select`-branch symbolic transitions $\mathrm{ST}^\lessgtr(\mathrm{tz}(q))$ and
  symbolic successor generation: Section 4, Algorithm 1 Lines 16–26 (pp. 7–8) of `arXiv:2608.01982`.
-/

@[expose] public section

namespace Papers.arxiv_2608_01982

/-! ### 1. Buffer extension $\mathsf{Extend}(\varphi, \ell)$ -/

/-- Symbolic buffer extension $\mathsf{Extend}(\varphi, \ell)$ reading `ℓ` shared input bits `z` and
extending old buffers `w₁` (of width `n₁`) and `w₂` (of width `n₂`) to `w₁ ++ z` and `w₂ ++ z`. -/
def extendFormula {H₁ H₂ : Type*} (n₁ n₂ ℓ : ℕ) (φ : Formula H₁ H₂) : Formula H₁ H₂ :=
  .existsBV n₁ <| .existsBV n₂ <| .existsBV ℓ <|
    .and (.eq .bufLeft (.concat (.var 2) (.var 0))) <|
    .and (.eq .bufRight (.concat (.var 1) (.var 0))) <|
      (((φ.shift 0).shift 0).shift 0).subst
        { stLeft := Term.stLeft
          bufLeft := .var 2
          stRight := Term.stRight
          bufRight := .var 1 }

theorem extendFormula_def {H₁ H₂ : Type*} (n₁ n₂ ℓ : ℕ) (φ : Formula H₁ H₂) :
    extendFormula n₁ n₂ ℓ φ =
      (.existsBV n₁ <| .existsBV n₂ <| .existsBV ℓ <|
        .and (.eq .bufLeft (.concat (.var 2) (.var 0))) <|
        .and (.eq .bufRight (.concat (.var 1) (.var 0))) <|
          (((φ.shift 0).shift 0).shift 0).subst
            { stLeft := Term.stLeft
              bufLeft := .var 2
              stRight := Term.stRight
              bufRight := .var 1 }) := rfl

/-- Exactness of `extendFormula`: `(extendFormula n₁ n₂ ℓ φ).Sat s₁ b₁ s₂ b₂` holds if and only if
`b₁ = w₁ ++ z` and `b₂ = w₂ ++ z` for bit lists `w₁`, `w₂`, `z` of widths `n₁`, `n₂`, `ℓ` with
`φ.Sat s₁ w₁ s₂ w₂`. -/
@[simp, grind =]
theorem sat_extendFormula_iff {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}
    (n₁ n₂ ℓ : ℕ) (φ : Formula H₁ H₂) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    (extendFormula n₁ n₂ ℓ φ).Sat s₁ b₁ s₂ b₂ ↔
      ∃ w₁ w₂ z : List Bool,
        w₁.length = n₁ ∧ w₂.length = n₂ ∧ z.length = ℓ ∧
        b₁ = w₁ ++ z ∧ b₂ = w₂ ++ z ∧ φ.Sat s₁ w₁ s₂ w₂ := by
  let σ : StateSubst H₁ H₂ :=
    { stLeft := Term.stLeft, bufLeft := .var 2, stRight := Term.stRight, bufRight := .var 1 }
  simp only [extendFormula, Formula.sat_existsBV, Formula.holds_existsBV, Formula.holds_and,
    Formula.holds_eq, Term.eval_bufLeft, Term.eval_bufRight, Term.eval_concat, Term.eval_var]
  constructor
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, ⟨z, hz⟩, hb₁, hb₂, hbody⟩
    have hs₁ : ∀ h : H₁, ((σ.stLeft h).eval [z, w₂, w₁] s₁ b₁ s₂ b₂).length = size₁ h :=
      fun h ↦ s₁.length_val h
    have hs₂ : ∀ h : H₂, ((σ.stRight h).eval [z, w₂, w₁] s₁ b₁ s₂ b₂).length = size₂ h :=
      fun h ↦ s₂.length_val h
    rw [Formula.holds_subst_iff _ σ [z, w₂, w₁] s₁ b₁ s₂ b₂ hs₁ hs₂] at hbody
    simp only [σ, Term.eval_var, List.getD_cons_zero, List.getD_cons_succ,
      Formula.holds_shift_zero_iff] at hbody
    exact ⟨w₁, w₂, z, hw₁, hw₂, hz, hb₁, hb₂, hbody⟩
  · rintro ⟨w₁, w₂, z, hw₁, hw₂, hz, hb₁, hb₂, hsat⟩
    refine ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, ⟨z, hz⟩, hb₁, hb₂, ?_⟩
    have hs₁ : ∀ h : H₁, ((σ.stLeft h).eval [z, w₂, w₁] s₁ b₁ s₂ b₂).length = size₁ h :=
      fun h ↦ s₁.length_val h
    have hs₂ : ∀ h : H₂, ((σ.stRight h).eval [z, w₂, w₁] s₁ b₁ s₂ b₂).length = size₂ h :=
      fun h ↦ s₂.length_val h
    rw [Formula.holds_subst_iff _ σ [z, w₂, w₁] s₁ b₁ s₂ b₂ hs₁ hs₂]
    simpa [σ, Formula.sat_def] using hsat

/-! ### 2. Strongest postcondition transformers $\mathrm{SP}^\lessgtr$ -/

/-- Substitution mapping $\mathrm{st}^<.h \mapsto y$ and $\mathrm{buf}^< \mapsto \mathrm{st}^<.h
\mathbin{{+}{+}} \mathrm{buf}^<$ for left-parser `extract h`. -/
def substExtractLeft {H₁ H₂ : Type*} [DecidableEq H₁] (h : H₁) : StateSubst H₁ H₂ where
  stLeft h' := if h' = h then .var 0 else .stLeft h'
  bufLeft := .concat (.stLeft h) .bufLeft
  stRight := Term.stRight
  bufRight := .bufRight

/-- Substitution mapping $\mathrm{st}^>.h \mapsto y$ and $\mathrm{buf}^> \mapsto \mathrm{st}^>.h
\mathbin{{+}{+}} \mathrm{buf}^>$ for right-parser `extract h`. -/
def substExtractRight {H₁ H₂ : Type*} [DecidableEq H₂] (h : H₂) : StateSubst H₁ H₂ where
  stLeft := Term.stLeft
  bufLeft := .bufLeft
  stRight h' := if h' = h then .var 0 else .stRight h'
  bufRight := .concat (.stRight h) .bufRight

/-- Substitution mapping $\mathrm{st}^<.x \mapsto y$ for left-parser field assignment `x = e`. -/
def substAssignLeft {H₁ H₂ : Type*} [DecidableEq H₁] (x : H₁) : StateSubst H₁ H₂ where
  stLeft h' := if h' = x then .var 0 else .stLeft h'
  bufLeft := .bufLeft
  stRight := Term.stRight
  bufRight := .bufRight

/-- Substitution mapping $\mathrm{st}^>.x \mapsto y$ for right-parser field assignment `x = e`. -/
def substAssignRight {H₁ H₂ : Type*} [DecidableEq H₂] (x : H₂) : StateSubst H₁ H₂ where
  stLeft := Term.stLeft
  bufLeft := .bufLeft
  stRight h' := if h' = x then .var 0 else .stRight h'
  bufRight := .bufRight

private theorem holds_subst_left_update {H₁ H₂ : Type*} [DecidableEq H₁]
    {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ} (h : H₁) (bufTerm : Term H₁ H₂)
    (φ : Formula H₁ H₂) (y : List Bool) (hy : y.length = size₁ h)
    (s₁' : Store H₁ size₁) (b₁' : List Bool) (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    let σ : StateSubst H₁ H₂ :=
      { stLeft := fun h' ↦ if h' = h then .var 0 else .stLeft h'
        bufLeft := bufTerm, stRight := Term.stRight, bufRight := .bufRight }
    Formula.Holds [y] s₁' b₁' s₂ b₂ ((φ.shift 0).subst σ) ↔
      φ.Sat (s₁'.update h y hy) (bufTerm.eval [y] s₁' b₁' s₂ b₂) s₂ b₂ := by
  intro σ
  have hs₁ : ∀ h' : H₁, ((σ.stLeft h').eval [y] s₁' b₁' s₂ b₂).length = size₁ h' := by
    intro h'; simp only [σ]; split_ifs with heq
    · subst heq; simpa using hy
    · exact s₁'.length_val h'
  have hs₂ : ∀ h' : H₂, ((σ.stRight h').eval [y] s₁' b₁' s₂ b₂).length = size₂ h' :=
    fun h' ↦ s₂.length_val h'
  rw [Formula.holds_subst_iff _ σ [y] s₁' b₁' s₂ b₂ hs₁ hs₂]
  have hst : (⟨fun h' ↦ (σ.stLeft h').eval [y] s₁' b₁' s₂ b₂, hs₁⟩ : Store H₁ size₁) =
      s₁'.update h y hy := by
    ext h' : 2; simp only [σ, Store.update_val]; split_ifs <;> rfl
  have hs₂_eq : (⟨fun h' ↦ (σ.stRight h').eval [y] s₁' b₁' s₂ b₂, hs₂⟩ : Store H₂ size₂) = s₂ := by
    ext h' : 2; rfl
  rw [hst, hs₂_eq]; simp [σ, Formula.sat_def]

private theorem eval_toTermLeft_substAssign {H₁ H₂ : Type*} [DecidableEq H₁]
    {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ} {w : ℕ} (x : H₁) (e : Expr size₁ w)
    (y : List Bool) (hy : y.length = size₁ x)
    (s₁' : Store H₁ size₁) (b₁' : List Bool) (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    ((e.toTermLeft (H₂ := H₂)).subst (substAssignLeft x)).eval [y] s₁' b₁' s₂ b₂ =
      e.eval (s₁'.update x y hy) := by
  have hs₁ : ∀ h' : H₁,
      (((substAssignLeft (H₂ := H₂) x).stLeft h').eval [y] s₁' b₁' s₂ b₂).length = size₁ h' := by
    intro h'; simp only [substAssignLeft]; split_ifs with heq
    · subst heq; simpa using hy
    · exact s₁'.length_val h'
  have hs₂ : ∀ h' : H₂,
      (((substAssignLeft (H₂ := H₂) x).stRight h').eval [y] s₁' b₁' s₂ b₂).length = size₂ h' :=
    fun h' ↦ s₂.length_val h'
  rw [Term.eval_subst _ (substAssignLeft x) [y] s₁' b₁' s₂ b₂ hs₁ hs₂]
  have hst : (⟨fun h' ↦ ((substAssignLeft (H₂ := H₂) x).stLeft h').eval [y] s₁' b₁' s₂ b₂, hs₁⟩ :
      Store H₁ size₁) = s₁'.update x y hy := by
    ext h' : 2; simp only [substAssignLeft, Store.update_val]; split_ifs <;> rfl
  rw [hst, eval_toTermLeft]

private theorem holds_subst_right_update {H₁ H₂ : Type*} [DecidableEq H₂]
    {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ} (h : H₂) (bufTerm : Term H₁ H₂)
    (φ : Formula H₁ H₂) (y : List Bool) (hy : y.length = size₂ h)
    (s₁ : Store H₁ size₁) (b₁ : List Bool) (s₂' : Store H₂ size₂) (b₂' : List Bool) :
    let σ : StateSubst H₁ H₂ :=
      { stLeft := Term.stLeft, bufLeft := .bufLeft
        stRight := fun h' ↦ if h' = h then .var 0 else .stRight h', bufRight := bufTerm }
    Formula.Holds [y] s₁ b₁ s₂' b₂' ((φ.shift 0).subst σ) ↔
      φ.Sat s₁ b₁ (s₂'.update h y hy) (bufTerm.eval [y] s₁ b₁ s₂' b₂') := by
  intro σ
  have hs₁ : ∀ h' : H₁, ((σ.stLeft h').eval [y] s₁ b₁ s₂' b₂').length = size₁ h' :=
    fun h' ↦ s₁.length_val h'
  have hs₂ : ∀ h' : H₂, ((σ.stRight h').eval [y] s₁ b₁ s₂' b₂').length = size₂ h' := by
    intro h'; simp only [σ]; split_ifs with heq
    · subst heq; simpa using hy
    · exact s₂'.length_val h'
  rw [Formula.holds_subst_iff _ σ [y] s₁ b₁ s₂' b₂' hs₁ hs₂]
  have hs₁_eq : (⟨fun h' ↦ (σ.stLeft h').eval [y] s₁ b₁ s₂' b₂', hs₁⟩ : Store H₁ size₁) = s₁ := by
    ext h' : 2; rfl
  have hst : (⟨fun h' ↦ (σ.stRight h').eval [y] s₁ b₁ s₂' b₂', hs₂⟩ : Store H₂ size₂) =
      s₂'.update h y hy := by
    ext h' : 2; simp only [σ, Store.update_val]; split_ifs <;> rfl
  rw [hs₁_eq, hst]; simp [σ, Formula.sat_def]

private theorem eval_toTermRight_substAssign {H₁ H₂ : Type*} [DecidableEq H₂]
    {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ} {w : ℕ} (x : H₂) (e : Expr size₂ w)
    (y : List Bool) (hy : y.length = size₂ x)
    (s₁ : Store H₁ size₁) (b₁ : List Bool) (s₂' : Store H₂ size₂) (b₂' : List Bool) :
    ((e.toTermRight (H₁ := H₁)).subst (substAssignRight x)).eval [y] s₁ b₁ s₂' b₂' =
      e.eval (s₂'.update x y hy) := by
  have hs₁ : ∀ h' : H₁,
      (((substAssignRight (H₁ := H₁) x).stLeft h').eval [y] s₁ b₁ s₂' b₂').length = size₁ h' :=
    fun h' ↦ s₁.length_val h'
  have hs₂ : ∀ h' : H₂,
      (((substAssignRight (H₁ := H₁) x).stRight h').eval [y] s₁ b₁ s₂' b₂').length = size₂ h' := by
    intro h'; simp only [substAssignRight]; split_ifs with heq
    · subst heq; simpa using hy
    · exact s₂'.length_val h'
  rw [Term.eval_subst _ (substAssignRight x) [y] s₁ b₁ s₂' b₂' hs₁ hs₂]
  have hst : (⟨fun h' ↦ ((substAssignRight (H₁ := H₁) x).stRight h').eval [y] s₁ b₁ s₂' b₂', hs₂⟩ :
      Store H₂ size₂) = s₂'.update x y hy := by
    ext h' : 2; simp only [substAssignRight, Store.update_val]; split_ifs <;> rfl
  rw [hst, eval_toTermRight]

/-- Left-parser strongest postcondition transformer $\mathrm{SP}^<(\mathrm{prog}, \varphi)$ on an
operation block `prog`. -/
def spOpLeft {H₁ H₂ : Type*} [DecidableEq H₁] (size₁ : H₁ → ℕ) :
    OpBlock H₁ size₁ → Formula H₁ H₂ → Formula H₁ H₂
  | .extract h, φ =>
      .existsBV (size₁ h) ((φ.shift 0).subst (substExtractLeft h))
  | .assign x e, φ =>
      .existsBV (size₁ x)
        (.and ((φ.shift 0).subst (substAssignLeft x))
          (.eq (.stLeft x) ((e.toTermLeft (H₂ := H₂)).subst (substAssignLeft x))))
  | .seq p₁ p₂, φ =>
      spOpLeft size₁ p₂ (spOpLeft size₁ p₁ φ)

/-- Right-parser strongest postcondition transformer $\mathrm{SP}^>(\mathrm{prog}, \varphi)$ on an
operation block `prog`. -/
def spOpRight {H₁ H₂ : Type*} [DecidableEq H₂] (size₂ : H₂ → ℕ) :
    OpBlock H₂ size₂ → Formula H₁ H₂ → Formula H₁ H₂
  | .extract h, φ =>
      .existsBV (size₂ h) ((φ.shift 0).subst (substExtractRight h))
  | .assign x e, φ =>
      .existsBV (size₂ x)
        (.and ((φ.shift 0).subst (substAssignRight x))
          (.eq (.stRight x) ((e.toTermRight (H₁ := H₁)).subst (substAssignRight x))))
  | .seq p₁ p₂, φ =>
      spOpRight size₂ p₂ (spOpRight size₂ p₁ φ)

/-- Side-indexed strongest postcondition transformer $\mathrm{SP}^\lessgtr$ unifying `spOpLeft` and
`spOpRight`. -/
def spOp.{u} (side : Side) {H₁ H₂ : Type u} [DecidableEq H₁] [DecidableEq H₂]
    (size₁ : H₁ → ℕ) (size₂ : H₂ → ℕ)
    (prog : OpBlock (side.Header H₁ H₂) (side.size size₁ size₂))
    (φ : Formula H₁ H₂) : Formula H₁ H₂ :=
  match side, prog with
  | .left, p => spOpLeft size₁ p φ
  | .right, p => spOpRight size₂ p φ

@[simp, grind =] theorem spOp_left.{u} {H₁ H₂ : Type u} [DecidableEq H₁] [DecidableEq H₂]
    (size₁ : H₁ → ℕ) (size₂ : H₂ → ℕ) (prog : OpBlock H₁ size₁) (φ : Formula H₁ H₂) :
    spOp .left size₁ size₂ prog φ = spOpLeft size₁ prog φ := rfl
@[simp, grind =] theorem spOp_right.{u} {H₁ H₂ : Type u} [DecidableEq H₁] [DecidableEq H₂]
    (size₁ : H₁ → ℕ) (size₂ : H₂ → ℕ) (prog : OpBlock H₂ size₂) (φ : Formula H₁ H₂) :
    spOp .right size₁ size₂ prog φ = spOpRight size₂ prog φ := rfl

@[simp, grind =] theorem spOpLeft_extract {H₁ H₂ : Type*} [DecidableEq H₁] (size₁ : H₁ → ℕ)
    (h : H₁) (φ : Formula H₁ H₂) :
    spOpLeft size₁ (.extract h) φ =
      .existsBV (size₁ h) ((φ.shift 0).subst (substExtractLeft h)) := rfl
@[simp, grind =] theorem spOpLeft_assign {H₁ H₂ : Type*} [DecidableEq H₁] (size₁ : H₁ → ℕ)
    (x : H₁) (e : Expr size₁ (size₁ x)) (φ : Formula H₁ H₂) :
    spOpLeft size₁ (.assign x e) φ =
      .existsBV (size₁ x)
        (.and ((φ.shift 0).subst (substAssignLeft x))
          (.eq (.stLeft x) ((e.toTermLeft (H₂ := H₂)).subst (substAssignLeft x)))) := rfl
@[simp, grind =] theorem spOpLeft_seq {H₁ H₂ : Type*} [DecidableEq H₁] (size₁ : H₁ → ℕ)
    (p₁ p₂ : OpBlock H₁ size₁) (φ : Formula H₁ H₂) :
    spOpLeft size₁ (.seq p₁ p₂) φ = spOpLeft size₁ p₂ (spOpLeft size₁ p₁ φ) := rfl

@[simp, grind =] theorem spOpRight_extract {H₁ H₂ : Type*} [DecidableEq H₂] (size₂ : H₂ → ℕ)
    (h : H₂) (φ : Formula H₁ H₂) :
    spOpRight size₂ (.extract h) φ =
      .existsBV (size₂ h) ((φ.shift 0).subst (substExtractRight h)) := rfl
@[simp, grind =] theorem spOpRight_assign {H₁ H₂ : Type*} [DecidableEq H₂] (size₂ : H₂ → ℕ)
    (x : H₂) (e : Expr size₂ (size₂ x)) (φ : Formula H₁ H₂) :
    spOpRight size₂ (.assign x e) φ =
      .existsBV (size₂ x)
        (.and ((φ.shift 0).subst (substAssignRight x))
          (.eq (.stRight x) ((e.toTermRight (H₁ := H₁)).subst (substAssignRight x)))) := rfl
@[simp, grind =] theorem spOpRight_seq {H₁ H₂ : Type*} [DecidableEq H₂] (size₂ : H₂ → ℕ)
    (p₁ p₂ : OpBlock H₂ size₂) (φ : Formula H₁ H₂) :
    spOpRight size₂ (.seq p₁ p₂) φ = spOpRight size₂ p₂ (spOpRight size₂ p₁ φ) := rfl

/-- Exactness of the left strongest postcondition transformer `spOpLeft` with respect to
`OpBlock.evalStep`. -/
theorem sat_spOpLeft_iff {H₁ H₂ : Type*} [DecidableEq H₁] {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}
    (prog : OpBlock H₁ size₁) (φ : Formula H₁ H₂) (s₁' : Store H₁ size₁) (b₁' : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    (spOpLeft size₁ prog φ).Sat s₁' b₁' s₂ b₂ ↔
      ∃ (s₁ : Store H₁ size₁) (b₁ : List Bool) (hb₁ : prog.bitSize ≤ b₁.length),
        φ.Sat s₁ b₁ s₂ b₂ ∧ prog.evalStep s₁ b₁ hb₁ = (s₁', b₁') := by
  induction prog generalizing φ s₁' b₁' with
  | extract h =>
      simp only [spOpLeft_extract, Formula.sat_existsBV, OpBlock.evalStep_extract]
      constructor
      · rintro ⟨⟨y, hy⟩, hbody⟩
        have hsat := (holds_subst_left_update h (.concat (.stLeft h) .bufLeft) φ y hy
          s₁' b₁' s₂ b₂).mp hbody
        simp only [Term.eval_concat, Term.eval_stLeft, Term.eval_bufLeft] at hsat
        have hb₁ : (OpBlock.extract (size := size₁) h).bitSize ≤ (s₁'.val h ++ b₁').length := by
          simp
        refine ⟨s₁'.update h y hy, s₁'.val h ++ b₁', hb₁, hsat, ?_⟩
        have htake : (s₁'.val h ++ b₁').take (size₁ h) = s₁'.val h := by simp [s₁'.length_val h]
        have hdrop : (s₁'.val h ++ b₁').drop (size₁ h) = b₁' := by simp [s₁'.length_val h]
        ext : 1
        · dsimp only
          have hupd : (s₁'.update h y hy).update h ((s₁'.val h ++ b₁').take (size₁ h))
              (List.length_take.trans (Nat.min_eq_left hb₁)) =
              (s₁'.update h y hy).update h (s₁'.val h) (s₁'.length_val h) := by
            ext h' : 2; by_cases heq : h' = h <;> simp [heq, htake]
          rw [hupd, Store.update_update_self, Store.update_self]
        · exact hdrop
      · rintro ⟨s₁, b₁, _, hsat, hstep⟩
        rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
        refine ⟨⟨s₁.val h, s₁.length_val h⟩,
          (holds_subst_left_update h (.concat (.stLeft h) .bufLeft) φ
            (s₁.val h) (s₁.length_val h) _ _ s₂ b₂).mpr ?_⟩
        simpa [List.take_append_drop] using hsat
  | assign x e =>
      simp only [spOpLeft_assign, Formula.sat_existsBV, Formula.holds_and, Formula.holds_eq,
        OpBlock.evalStep_assign]
      constructor
      · rintro ⟨⟨y, hy⟩, hbody, heq⟩
        have hsat := (holds_subst_left_update x .bufLeft φ y hy s₁' b₁' s₂ b₂).mp hbody
        simp only [Term.eval_bufLeft] at hsat
        rw [Term.eval_stLeft, eval_toTermLeft_substAssign x e y hy s₁' b₁' s₂ b₂] at heq
        refine ⟨s₁'.update x y hy, b₁', by simp, hsat, ?_⟩
        ext : 1
        · dsimp only
          have hupd : (s₁'.update x y hy).update x (e.eval (s₁'.update x y hy))
              (e.length_eval _) =
              (s₁'.update x y hy).update x (s₁'.val x) (s₁'.length_val x) := by
            ext h' : 2; by_cases heq' : h' = x <;> simp [heq', heq]
          rw [hupd, Store.update_update_self, Store.update_self]
        · rfl
      · rintro ⟨s₁, b₁, _, hsat, hstep⟩
        rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
        refine ⟨⟨s₁.val x, s₁.length_val x⟩, ?_, ?_⟩
        · exact (holds_subst_left_update x .bufLeft φ (s₁.val x) (s₁.length_val x)
            _ b₁ s₂ b₂).mpr (by simpa using hsat)
        · rw [Term.eval_stLeft, eval_toTermLeft_substAssign x e (s₁.val x) (s₁.length_val x)]
          simp
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [spOpLeft_seq, ih₂, ih₁]
      constructor
      · rintro ⟨s_mid, b_mid, hb₂, ⟨s₁, b₁, hb₁, hsat, hstep₁⟩, hstep₂⟩
        have hlen_mid : b_mid.length = b₁.length - p₁.bitSize := by
          rw [← p₁.length_snd_evalStep s₁ b₁ hb₁, hstep₁]
        have hb₁₂ : (p₁.seq p₂).bitSize ≤ b₁.length := by rw [OpBlock.bitSize_seq]; omega
        refine ⟨s₁, b₁, hb₁₂, hsat, ?_⟩
        rw [OpBlock.evalStep_seq]; dsimp only
        rw [OpBlock.evalStep_congr p₂ (congrArg Prod.fst hstep₁) (congrArg Prod.snd hstep₁) _ hb₂]
        exact hstep₂
      · rintro ⟨s₁, b₁, hb₁₂, hsat, hstep⟩
        rw [OpBlock.evalStep_seq] at hstep; dsimp only at hstep
        let r₁ := p₁.evalStep s₁ b₁ (Nat.le_of_add_right_le hb₁₂)
        have hb₂ : p₂.bitSize ≤ r₁.2.length := by
          rw [p₁.length_snd_evalStep]; exact Nat.le_sub_of_add_le' hb₁₂
        exact ⟨r₁.1, r₁.2, hb₂, ⟨s₁, b₁, Nat.le_of_add_right_le hb₁₂, hsat, rfl⟩, hstep⟩

/-- Exactness of the right strongest postcondition transformer `spOpRight` with respect to
`OpBlock.evalStep`. -/
theorem sat_spOpRight_iff {H₁ H₂ : Type*} [DecidableEq H₂] {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}
    (prog : OpBlock H₂ size₂) (φ : Formula H₁ H₂) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂' : Store H₂ size₂) (b₂' : List Bool) :
    (spOpRight size₂ prog φ).Sat s₁ b₁ s₂' b₂' ↔
      ∃ (s₂ : Store H₂ size₂) (b₂ : List Bool) (hb₂ : prog.bitSize ≤ b₂.length),
        φ.Sat s₁ b₁ s₂ b₂ ∧ prog.evalStep s₂ b₂ hb₂ = (s₂', b₂') := by
  induction prog generalizing φ s₂' b₂' with
  | extract h =>
      simp only [spOpRight_extract, Formula.sat_existsBV, OpBlock.evalStep_extract]
      constructor
      · rintro ⟨⟨y, hy⟩, hbody⟩
        have hsat := (holds_subst_right_update h (.concat (.stRight h) .bufRight) φ y hy
          s₁ b₁ s₂' b₂').mp hbody
        simp only [Term.eval_concat, Term.eval_stRight, Term.eval_bufRight] at hsat
        have hb₂ : (OpBlock.extract (size := size₂) h).bitSize ≤ (s₂'.val h ++ b₂').length := by
          simp
        refine ⟨s₂'.update h y hy, s₂'.val h ++ b₂', hb₂, hsat, ?_⟩
        have htake : (s₂'.val h ++ b₂').take (size₂ h) = s₂'.val h := by simp [s₂'.length_val h]
        have hdrop : (s₂'.val h ++ b₂').drop (size₂ h) = b₂' := by simp [s₂'.length_val h]
        ext : 1
        · dsimp only
          have hupd : (s₂'.update h y hy).update h ((s₂'.val h ++ b₂').take (size₂ h))
              (List.length_take.trans (Nat.min_eq_left hb₂)) =
              (s₂'.update h y hy).update h (s₂'.val h) (s₂'.length_val h) := by
            ext h' : 2; by_cases heq : h' = h <;> simp [heq, htake]
          rw [hupd, Store.update_update_self, Store.update_self]
        · exact hdrop
      · rintro ⟨s₂, b₂, _, hsat, hstep⟩
        rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
        refine ⟨⟨s₂.val h, s₂.length_val h⟩,
          (holds_subst_right_update h (.concat (.stRight h) .bufRight) φ
            (s₂.val h) (s₂.length_val h) s₁ b₁ _ _).mpr ?_⟩
        simpa [List.take_append_drop] using hsat
  | assign x e =>
      simp only [spOpRight_assign, Formula.sat_existsBV, Formula.holds_and, Formula.holds_eq,
        OpBlock.evalStep_assign]
      constructor
      · rintro ⟨⟨y, hy⟩, hbody, heq⟩
        have hsat := (holds_subst_right_update x .bufRight φ y hy s₁ b₁ s₂' b₂').mp hbody
        simp only [Term.eval_bufRight] at hsat
        rw [Term.eval_stRight, eval_toTermRight_substAssign x e y hy s₁ b₁ s₂' b₂'] at heq
        refine ⟨s₂'.update x y hy, b₂', by simp, hsat, ?_⟩
        ext : 1
        · dsimp only
          have hupd : (s₂'.update x y hy).update x (e.eval (s₂'.update x y hy))
              (e.length_eval _) =
              (s₂'.update x y hy).update x (s₂'.val x) (s₂'.length_val x) := by
            ext h' : 2; by_cases heq' : h' = x <;> simp [heq', heq]
          rw [hupd, Store.update_update_self, Store.update_self]
        · rfl
      · rintro ⟨s₂, b₂, _, hsat, hstep⟩
        rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
        refine ⟨⟨s₂.val x, s₂.length_val x⟩, ?_, ?_⟩
        · exact (holds_subst_right_update x .bufRight φ (s₂.val x) (s₂.length_val x)
            s₁ b₁ _ b₂).mpr (by simpa using hsat)
        · rw [Term.eval_stRight, eval_toTermRight_substAssign x e (s₂.val x) (s₂.length_val x)]
          simp
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [spOpRight_seq, ih₂, ih₁]
      constructor
      · rintro ⟨s_mid, b_mid, hb₂, ⟨s₂, b₂, hb₁, hsat, hstep₁⟩, hstep₂⟩
        have hlen_mid : b_mid.length = b₂.length - p₁.bitSize := by
          rw [← p₁.length_snd_evalStep s₂ b₂ hb₁, hstep₁]
        have hb₁₂ : (p₁.seq p₂).bitSize ≤ b₂.length := by rw [OpBlock.bitSize_seq]; omega
        refine ⟨s₂, b₂, hb₁₂, hsat, ?_⟩
        rw [OpBlock.evalStep_seq]; dsimp only
        rw [OpBlock.evalStep_congr p₂ (congrArg Prod.fst hstep₁) (congrArg Prod.snd hstep₁) _ hb₂]
        exact hstep₂
      · rintro ⟨s₂, b₂, hb₁₂, hsat, hstep⟩
        rw [OpBlock.evalStep_seq] at hstep; dsimp only at hstep
        let r₁ := p₁.evalStep s₂ b₂ (Nat.le_of_add_right_le hb₁₂)
        have hb₂ : p₂.bitSize ≤ r₁.2.length := by
          rw [p₁.length_snd_evalStep]; exact Nat.le_sub_of_add_le' hb₁₂
        exact ⟨r₁.1, r₁.2, hb₂, ⟨s₂, b₂, Nat.le_of_add_right_le hb₁₂, hsat, rfl⟩, hstep⟩

/-- Single-bit strongest postcondition transformer discarding one buffered input bit on a terminal
left-parser state (`accept` or `reject`). -/
def spDiscardLeft {H₁ H₂ : Type*} (φ : Formula H₁ H₂) : Formula H₁ H₂ :=
  .existsBV 1 ((φ.shift 0).subst ⟨Term.stLeft, .concat (.var 0) .bufLeft, Term.stRight, .bufRight⟩)

/-- Single-bit strongest postcondition transformer discarding one buffered input bit on a terminal
right-parser state (`accept` or `reject`). -/
def spDiscardRight {H₁ H₂ : Type*} (φ : Formula H₁ H₂) : Formula H₁ H₂ :=
  .existsBV 1 ((φ.shift 0).subst ⟨Term.stLeft, .bufLeft, Term.stRight, .concat (.var 0) .bufRight⟩)

theorem spDiscardLeft_def {H₁ H₂ : Type*} (φ : Formula H₁ H₂) :
    spDiscardLeft φ =
      .existsBV 1
        ((φ.shift 0).subst ⟨Term.stLeft, .concat (.var 0) .bufLeft, Term.stRight, .bufRight⟩) := rfl

theorem spDiscardRight_def {H₁ H₂ : Type*} (φ : Formula H₁ H₂) :
    spDiscardRight φ =
      .existsBV 1
        ((φ.shift 0).subst ⟨Term.stLeft, .bufLeft, Term.stRight, .concat (.var 0) .bufRight⟩) := rfl

/-- Exactness of `spDiscardLeft`: `(spDiscardLeft φ).Sat s₁ b₁' s₂ b₂` holds iff
`φ.Sat s₁ (y ++ b₁') s₂ b₂` for some 1-bit list `y`. -/
@[simp, grind =]
theorem sat_spDiscardLeft_iff {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}
    (φ : Formula H₁ H₂) (s₁ : Store H₁ size₁) (b₁' : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    (spDiscardLeft φ).Sat s₁ b₁' s₂ b₂ ↔
      ∃ y : List Bool, y.length = 1 ∧ φ.Sat s₁ (y ++ b₁') s₂ b₂ := by
  rw [spDiscardLeft_def, Formula.sat_existsBV]
  simp only [Formula.holds_subst_bufOnly_iff, Term.eval_concat, Term.eval_var,
    Term.eval_bufLeft, Term.eval_bufRight, List.getD_cons_zero, Formula.holds_shift_zero_iff,
    Subtype.exists, Formula.sat_def, exists_prop]

/-- Exactness of `spDiscardRight`: `(spDiscardRight φ).Sat s₁ b₁ s₂ b₂'` holds iff
`φ.Sat s₁ b₁ s₂ (y ++ b₂')` for some 1-bit list `y`. -/
@[simp, grind =]
theorem sat_spDiscardRight_iff {H₁ H₂ : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}
    (φ : Formula H₁ H₂) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂' : List Bool) :
    (spDiscardRight φ).Sat s₁ b₁ s₂ b₂' ↔
      ∃ y : List Bool, y.length = 1 ∧ φ.Sat s₁ b₁ s₂ (y ++ b₂') := by
  rw [spDiscardRight_def, Formula.sat_existsBV]
  simp only [Formula.holds_subst_bufOnly_iff, Term.eval_concat, Term.eval_var,
    Term.eval_bufLeft, Term.eval_bufRight, List.getD_cons_zero, Formula.holds_shift_zero_iff,
    Subtype.exists, Formula.sat_def, exists_prop]

/-! ### 3. Exclusive symbolic transition transformers $\mathrm{ST}^\lessgtr$ -/

/-- Ordered exclusive symbolic branch list for a `select` switch over `scrut`, conjoining the
negation of every preceding case onto subsequent branches and the default target. -/
def stSelectCases {H₁ H₂ Q : Type*} {w : ℕ} (scrut : Term H₁ H₂) :
    List ({ pat : List Bool // pat.length = w } × Q) → Q → List (Formula H₁ H₂ × Q)
  | [], defaultTarget => [(.top, defaultTarget)]
  | (pat, q) :: rest, defaultTarget =>
      let cond := Formula.eq (.const pat.1) scrut
      (cond, q) :: (stSelectCases scrut rest defaultTarget).map
        fun cq ↦ (.and (.not cond) cq.1, cq.2)

@[simp, grind =] theorem stSelectCases_nil {H₁ H₂ Q : Type*} {w : ℕ} (scrut : Term H₁ H₂)
    (defaultTarget : Q) :
    stSelectCases (w := w) scrut [] defaultTarget = [(.top, defaultTarget)] := rfl
@[simp, grind =] theorem stSelectCases_cons {H₁ H₂ Q : Type*} {w : ℕ} (scrut : Term H₁ H₂)
    (pat : { pat : List Bool // pat.length = w }) (q : Q)
    (rest : List ({ pat : List Bool // pat.length = w } × Q)) (defaultTarget : Q) :
    stSelectCases scrut ((pat, q) :: rest) defaultTarget =
      (.eq (.const pat.1) scrut, q) :: (stSelectCases scrut rest defaultTarget).map
        fun cq ↦ (.and (.not (.eq (.const pat.1) scrut)) cq.1, cq.2) := rfl

/-- Exactness of `stSelectCases` with respect to ordered `evalSelectCases`. -/
theorem exists_mem_stSelectCases_iff {H₁ H₂ Q : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}
    {w : ℕ} (scrut : Term H₁ H₂) (cases : List ({ pat : List Bool // pat.length = w } × Q))
    (defaultTarget q' : Q) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    (∃ cq ∈ stSelectCases scrut cases defaultTarget,
      cq.2 = q' ∧ cq.1.Sat s₁ b₁ s₂ b₂) ↔
      evalSelectCases (scrut.eval [] s₁ b₁ s₂ b₂) cases defaultTarget = q' := by
  induction cases with
  | nil => simp [eq_comm]
  | cons hd rest ih =>
      rcases hd with ⟨pat, q⟩
      simp only [stSelectCases_cons, List.mem_cons, List.mem_map, evalSelectCases_cons]
      by_cases hpat : pat.1 = scrut.eval [] s₁ b₁ s₂ b₂
      · simp [hpat, eq_comm]
      · simp [hpat, ← ih]

/-- Left-parser symbolic transition transformer $\mathrm{ST}^<(\mathrm{tz})$. -/
def stTransLeft {H₁ H₂ Q₁ : Type*} {size₁ : H₁ → ℕ} :
    TransBlock H₁ size₁ Q₁ → List (Formula H₁ H₂ × Q₁)
  | .goto target => [(.top, target)]
  | .select scrutinee cases defaultTarget =>
      stSelectCases (scrutinee.toTermLeft (H₂ := H₂)) cases defaultTarget

/-- Right-parser symbolic transition transformer $\mathrm{ST}^>(\mathrm{tz})$. -/
def stTransRight {H₁ H₂ Q₂ : Type*} {size₂ : H₂ → ℕ} :
    TransBlock H₂ size₂ Q₂ → List (Formula H₁ H₂ × Q₂)
  | .goto target => [(.top, target)]
  | .select scrutinee cases defaultTarget =>
      stSelectCases (scrutinee.toTermRight (H₁ := H₁)) cases defaultTarget

@[simp, grind =] theorem stTransLeft_goto {H₁ H₂ Q₁ : Type*} {size₁ : H₁ → ℕ} (target : Q₁) :
    stTransLeft (H₂ := H₂) (TransBlock.goto (H := H₁) (size := size₁) target) =
      [(.top, target)] := rfl
@[simp, grind =] theorem stTransLeft_select {H₁ H₂ Q₁ : Type*} {size₁ : H₁ → ℕ} {w : ℕ}
    (scrutinee : Expr size₁ w) (cases : List ({ pat : List Bool // pat.length = w } × Q₁))
    (defaultTarget : Q₁) :
    stTransLeft (H₂ := H₂) (.select scrutinee cases defaultTarget) =
      stSelectCases (scrutinee.toTermLeft (H₂ := H₂)) cases defaultTarget := rfl

@[simp, grind =] theorem stTransRight_goto {H₁ H₂ Q₂ : Type*} {size₂ : H₂ → ℕ} (target : Q₂) :
    stTransRight (H₁ := H₁) (TransBlock.goto (H := H₂) (size := size₂) target) =
      [(.top, target)] := rfl
@[simp, grind =] theorem stTransRight_select {H₁ H₂ Q₂ : Type*} {size₂ : H₂ → ℕ} {w : ℕ}
    (scrutinee : Expr size₂ w) (cases : List ({ pat : List Bool // pat.length = w } × Q₂))
    (defaultTarget : Q₂) :
    stTransRight (H₁ := H₁) (.select scrutinee cases defaultTarget) =
      stSelectCases (scrutinee.toTermRight (H₁ := H₁)) cases defaultTarget := rfl

/-- Exactness of `stTransLeft`: some exclusive branch `(c, q') ∈ stTransLeft tz` holds on `s₁` iff
`tz.eval s₁ = q'`. -/
theorem exists_mem_stTransLeft_iff {H₁ H₂ Q₁ : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}
    (tz : TransBlock H₁ size₁ Q₁) (q' : Q₁) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    (∃ cq ∈ stTransLeft (H₂ := H₂) tz, cq.2 = q' ∧ cq.1.Sat s₁ b₁ s₂ b₂) ↔
      tz.eval s₁ = q' := by
  cases tz with
  | goto target => simp [eq_comm]
  | select scrutinee cases defaultTarget =>
      simpa [stTransLeft_select, TransBlock.eval_select] using
        exists_mem_stSelectCases_iff (scrutinee.toTermLeft (H₂ := H₂))
          cases defaultTarget q' s₁ b₁ s₂ b₂

/-- Exactness of `stTransRight`: some exclusive branch `(c, q') ∈ stTransRight tz` holds on `s₂`
iff `tz.eval s₂ = q'`. -/
theorem exists_mem_stTransRight_iff {H₁ H₂ Q₂ : Type*} {size₁ : H₁ → ℕ} {size₂ : H₂ → ℕ}
    (tz : TransBlock H₂ size₂ Q₂) (q' : Q₂) (s₁ : Store H₁ size₁) (b₁ : List Bool)
    (s₂ : Store H₂ size₂) (b₂ : List Bool) :
    (∃ cq ∈ stTransRight (H₁ := H₁) tz, cq.2 = q' ∧ cq.1.Sat s₁ b₁ s₂ b₂) ↔
      tz.eval s₂ = q' := by
  cases tz with
  | goto target => simp [eq_comm]
  | select scrutinee cases defaultTarget =>
      simpa [stTransRight_select, TransBlock.eval_select] using
        exists_mem_stSelectCases_iff (scrutinee.toTermRight (H₁ := H₁))
          cases defaultTarget q' s₁ b₁ s₂ b₂

/-! ### 4. Symbolic leap-step successors and step exactness -/

/-- Left-parser symbolic step triple `(φ₁, n₁', L)` after extending the left buffer to length
`m₁`. -/
def symStepLeft (P₁ : P4Parser) {H₂ : Type*} (q₁ : P₁.State) (m₁ : ℕ)
    (ψ : Formula P₁.Header H₂) :
    Formula P₁.Header H₂ × ℕ × List (Formula P₁.Header H₂ × P₁.State) :=
  if m₁ = P₁.bufCap q₁ then
    if hq₁ : q₁ ≠ P₁.accept ∧ q₁ ≠ P₁.reject then
      (spOpLeft P₁.headerSize (P₁.op q₁ hq₁) ψ, 0, stTransLeft (P₁.tz q₁ hq₁))
    else
      (spDiscardLeft ψ, 0, [(.top, P₁.reject)])
  else
    (ψ, m₁, [(.top, q₁)])

/-- Right-parser symbolic step triple `(φ₂, n₂', R)` after extending the right buffer to length
`m₂`. -/
def symStepRight {H₁ : Type*} (P₂ : P4Parser) (q₂ : P₂.State) (m₂ : ℕ)
    (ψ : Formula H₁ P₂.Header) :
    Formula H₁ P₂.Header × ℕ × List (Formula H₁ P₂.Header × P₂.State) :=
  if m₂ = P₂.bufCap q₂ then
    if hq₂ : q₂ ≠ P₂.accept ∧ q₂ ≠ P₂.reject then
      (spOpRight P₂.headerSize (P₂.op q₂ hq₂) ψ, 0, stTransRight (P₂.tz q₂ hq₂))
    else
      (spDiscardRight ψ, 0, [(.top, P₂.reject)])
  else
    (ψ, m₂, [(.top, q₂)])

/-- Symbolic leap-step successor TGFs of `γ` for parsers `P₁` and `P₂`. -/
def succTGFs (P₁ P₂ : P4Parser) (γ : TGF P₁ P₂) : Finset (TGF P₁ P₂) :=
  let ℓ := leapLen P₁ P₂ γ.qLeft γ.nLeft γ.qRight γ.nRight
  let φ₀ := extendFormula γ.nLeft γ.nRight ℓ γ.formula
  let rL := symStepLeft P₁ γ.qLeft (γ.nLeft + ℓ) φ₀
  let rR := symStepRight P₂ γ.qRight (γ.nRight + ℓ) rL.1
  (rL.2.2.flatMap fun cqL ↦ rR.2.2.map fun cqR ↦
    (⟨cqL.2, cqR.2, rL.2.1, rR.2.1, .and rR.1 (.and cqL.1 cqR.1)⟩ : TGF P₁ P₂)).toFinset

theorem succTGFs_def (P₁ P₂ : P4Parser) (γ : TGF P₁ P₂) :
    succTGFs P₁ P₂ γ =
      let ℓ := leapLen P₁ P₂ γ.qLeft γ.nLeft γ.qRight γ.nRight
      let φ₀ := extendFormula γ.nLeft γ.nRight ℓ γ.formula
      let rL := symStepLeft P₁ γ.qLeft (γ.nLeft + ℓ) φ₀
      let rR := symStepRight P₂ γ.qRight (γ.nRight + ℓ) rL.1
      (rL.2.2.flatMap fun cqL ↦ rR.2.2.map fun cqR ↦
        (⟨cqL.2, cqR.2, rL.2.1, rR.2.1, .and rR.1 (.and cqL.1 cqR.1)⟩ : TGF P₁ P₂)).toFinset := rfl

/-- Symbolic successor generation preserves buffer-capacity validity `TGF.IsValid`. -/
theorem isValid_of_mem_succTGFs {P₁ P₂ : P4Parser} {γ σ : TGF P₁ P₂}
    (hγ : γ.IsValid) (hσ : σ ∈ succTGFs P₁ P₂ γ) : σ.IsValid := by
  rcases hγ with ⟨h₁, h₂⟩
  have hle₁ := add_leapLen_le_bufCap_left (P₁ := P₁) (P₂ := P₂) (q₁ := γ.qLeft) (n₁ := γ.nLeft)
    (q₂ := γ.qRight) (n₂ := γ.nRight) (Nat.le_of_lt h₁)
  have hle₂ := add_leapLen_le_bufCap_right (P₁ := P₁) (P₂ := P₂) (q₁ := γ.qLeft) (n₁ := γ.nLeft)
    (q₂ := γ.qRight) (n₂ := γ.nRight) (Nat.le_of_lt h₂)
  simp only [succTGFs, List.mem_toFinset, List.mem_flatMap, List.mem_map] at hσ
  rcases hσ with ⟨cqL, hcqL, cqR, hcqR, rfl⟩
  refine ⟨?_, ?_⟩
  · dsimp; unfold symStepLeft at hcqL ⊢
    split_ifs at hcqL ⊢ with heq₁ hq₁
    · exact P₁.bufCap_pos _
    · exact P₁.bufCap_pos _
    · simp only [List.mem_singleton] at hcqL; rw [hcqL]; dsimp; omega
  · dsimp; unfold symStepRight at hcqR ⊢
    split_ifs at hcqR ⊢ with heq₂ hq₂
    · exact P₂.bufCap_pos _
    · exact P₂.bufCap_pos _
    · simp only [List.mem_singleton] at hcqR; rw [hcqR]; dsimp; omega

private def evalCombinedBuf (P : P4Parser) (q : P.State) (s : Store P.Header P.headerSize)
    (b : List Bool) (hle : b.length ≤ P.bufCap q) : P.Config :=
  if hq : q ≠ P.accept ∧ q ≠ P.reject then
    if hlt : b.length < (P.op q hq).bitSize then
      ⟨q, s, b, by rwa [P.bufCap_of_nonTerminal hq]⟩
    else
      let s' := (P.op q hq).eval s b (by rw [P.bufCap_of_nonTerminal hq] at hle; omega)
      ⟨(P.tz q hq).eval s', s', [], P.bufCap_pos _⟩
  else
    ⟨P.reject, s, [], P.bufCap_pos _⟩

private theorem evalFrom_eq_evalCombinedBuf (P : P4Parser) (c : P.Config) {z : List Bool}
    (hz : 0 < z.length) (hle : (c.buf ++ z).length ≤ P.bufCap c.state) :
    P.toDetAutomaton.evalFrom c z = evalCombinedBuf P c.state c.store (c.buf ++ z) hle := by
  have hzne : z ≠ [] := List.ne_nil_of_length_pos hz
  unfold evalCombinedBuf
  split_ifs with hq hlt
  · exact P.evalFrom_lt_bufCap c z hq (by simpa using hlt)
  · have heq : (c.buf ++ z).length = (P.op c.state hq).bitSize := by
      rw [P.bufCap_of_nonTerminal hq] at hle; omega
    exact P.evalFrom_eq_bufCap c z hq heq
  · exact P.evalFrom_terminal_of_nonempty c ((P.not_isNonTerminal_iff c.state).mp hq) hzne

private theorem evalCombinedBuf_eq_op {P : P4Parser} {q : P.State}
    (hq : q ≠ P.accept ∧ q ≠ P.reject) {s : Store P.Header P.headerSize} {b : List Bool}
    {hle : b.length ≤ P.bufCap q} (hlen : b.length = (P.op q hq).bitSize) (c' : P.Config) :
    c' = evalCombinedBuf P q s b hle ↔
      let s' := (P.op q hq).eval s b hlen
      c'.state = (P.tz q hq).eval s' ∧ c'.store = s' ∧ c'.buf = [] := by
  unfold evalCombinedBuf
  rw [dite_eq_left_of_eq_true (eq_true hq), dite_eq_right_of_eq_false (eq_false (by omega))]
  simp [P4Parser.Config.ext_iff, OpBlock.eval_def]

private theorem evalCombinedBuf_eq_term {P : P4Parser} {q : P.State}
    (hq : ¬ (q ≠ P.accept ∧ q ≠ P.reject)) {s : Store P.Header P.headerSize} {b : List Bool}
    {hle : b.length ≤ P.bufCap q} (c' : P.Config) :
    c' = evalCombinedBuf P q s b hle ↔
      c'.state = P.reject ∧ c'.store = s ∧ c'.buf = [] := by
  unfold evalCombinedBuf; split_ifs; simp [P4Parser.Config.ext_iff]

private theorem evalCombinedBuf_eq_lt {P : P4Parser} {q : P.State}
    (hq : q ≠ P.accept ∧ q ≠ P.reject) {s : Store P.Header P.headerSize} {b : List Bool}
    {hle : b.length ≤ P.bufCap q} (hlt : b.length < (P.op q hq).bitSize) (c' : P.Config) :
    c' = evalCombinedBuf P q s b hle ↔
      c'.state = q ∧ c'.store = s ∧ c'.buf = b := by
  unfold evalCombinedBuf; split_ifs; simp [P4Parser.Config.ext_iff]

private theorem symStepLeft_iff (P₁ : P4Parser) {H₂ : Type*} {size₂ : H₂ → ℕ}
    (q₁ : P₁.State) {m₁ : ℕ} (hm_pos : 0 < m₁) (hm_le : m₁ ≤ P₁.bufCap q₁)
    (ψ : Formula P₁.Header H₂) (c₁' : P₁.Config)
    (s₂ s₂' : Store H₂ size₂) (b₂ b₂' : List Bool) :
    (c₁'.buf.length = (symStepLeft P₁ q₁ m₁ ψ).2.1 ∧
      (symStepLeft P₁ q₁ m₁ ψ).1.Sat c₁'.store c₁'.buf s₂ b₂ ∧
      ∃ cqL ∈ (symStepLeft P₁ q₁ m₁ ψ).2.2,
        cqL.2 = c₁'.state ∧ cqL.1.Sat c₁'.store c₁'.buf s₂' b₂') ↔
      ∃ (s₁ : Store P₁.Header P₁.headerSize) (b₁ : List Bool) (hb₁ : b₁.length = m₁),
        ψ.Sat s₁ b₁ s₂ b₂ ∧ c₁' = evalCombinedBuf P₁ q₁ s₁ b₁ (hb₁ ▸ hm_le) := by
  unfold symStepLeft; split_ifs with heq hq₁
  · have hmop : m₁ = (P₁.op q₁ hq₁).bitSize := heq.trans (P₁.bufCap_of_nonTerminal hq₁)
    simp only [List.length_eq_zero_iff, exists_mem_stTransLeft_iff]
    constructor
    · rintro ⟨hbuf, hsp, htz⟩
      rw [hbuf, sat_spOpLeft_iff] at hsp
      rcases hsp with ⟨s₁, b₁, hb₁_ge, hsat, hstep⟩
      have hlen : b₁.length = (P₁.op q₁ hq₁).bitSize := by
        have := (P₁.op q₁ hq₁).length_snd_evalStep s₁ b₁ hb₁_ge
        rw [hstep] at this; dsimp at this; omega
      have heval : (P₁.op q₁ hq₁).eval s₁ b₁ hlen = c₁'.store := by
        rw [OpBlock.eval_def, OpBlock.evalStep_congr _ rfl rfl _ hb₁_ge, hstep]
      refine ⟨s₁, b₁, hlen.trans hmop.symm, hsat, (evalCombinedBuf_eq_op hq₁ hlen c₁').mpr ?_⟩
      exact ⟨by rw [← htz, heval], heval.symm, hbuf⟩
    · rintro ⟨s₁, b₁, hb₁, hsat, hcfg⟩
      have hlen : b₁.length = (P₁.op q₁ hq₁).bitSize := hb₁.trans hmop
      rcases (evalCombinedBuf_eq_op hq₁ hlen c₁').mp hcfg with ⟨hst, hstore, hbuf⟩
      refine ⟨hbuf, (sat_spOpLeft_iff _ _ _ _ _ _).mpr ⟨s₁, b₁, hlen.ge, hsat, ?_⟩, ?_⟩
      · refine Prod.ext (by rw [← OpBlock.eval_def, hstore]) ?_
        simpa [hbuf] using (P₁.op q₁ hq₁).snd_evalStep_of_length_eq s₁ b₁ hlen
      · rw [hst, ← hstore]
  · have hterm := (P₁.not_isNonTerminal_iff q₁).mp hq₁
    have hm1 : m₁ = 1 := heq.trans (P₁.bufCap_of_terminal hterm)
    subst hm1
    simp only [List.length_eq_zero_iff, List.mem_singleton, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨hbuf, hsp, _, _, ⟨rfl, rfl⟩, hst, _⟩
      rw [hbuf, sat_spDiscardLeft_iff] at hsp
      rcases hsp with ⟨b₁, hb₁, hsat⟩
      exact ⟨c₁'.store, b₁, hb₁, by simpa using hsat,
        (evalCombinedBuf_eq_term hq₁ c₁').mpr ⟨hst.symm, rfl, hbuf⟩⟩
    · rintro ⟨s₁, b₁, hb₁, hsat, hcfg⟩
      rcases (evalCombinedBuf_eq_term hq₁ c₁').mp hcfg with ⟨hst, hstore, hbuf⟩
      exact ⟨hbuf, (sat_spDiscardLeft_iff _ _ _ _ _).mpr
        ⟨b₁, hb₁, by simpa [hbuf, hstore] using hsat⟩,
        .top, P₁.reject, ⟨rfl, rfl⟩, hst.symm, trivial⟩
  · have hlt : m₁ < P₁.bufCap q₁ := by omega
    have hq₁' : q₁ ≠ P₁.accept ∧ q₁ ≠ P₁.reject := by
      by_contra hnot
      have := P₁.bufCap_of_terminal ((P₁.not_isNonTerminal_iff q₁).mp hnot)
      omega
    constructor
    · rintro ⟨hbuf, hsat, cqL, hmem, hst, _⟩
      simp only [List.mem_singleton] at hmem; subst hmem
      have hlt_op : c₁'.buf.length < (P₁.op q₁ hq₁').bitSize := by
        rw [hbuf, ← P₁.bufCap_of_nonTerminal hq₁']; exact hlt
      exact ⟨c₁'.store, c₁'.buf, hbuf, hsat,
        (evalCombinedBuf_eq_lt hq₁' hlt_op c₁').mpr ⟨hst.symm, rfl, rfl⟩⟩
    · rintro ⟨s₁, b₁, hb₁, hsat, hcfg⟩
      have hlt_op : b₁.length < (P₁.op q₁ hq₁').bitSize := by
        rw [hb₁, ← P₁.bufCap_of_nonTerminal hq₁']; exact hlt
      rcases (evalCombinedBuf_eq_lt hq₁' hlt_op c₁').mp hcfg with ⟨hst, hstore, hbuf⟩
      refine ⟨by simp [hbuf, hb₁], by simpa [hstore, hbuf] using hsat,
        (.top, q₁), List.mem_singleton_self _, hst.symm, trivial⟩

private theorem symStepRight_iff {H₁ : Type*} {size₁ : H₁ → ℕ} (P₂ : P4Parser)
    (q₂ : P₂.State) {m₂ : ℕ} (hm_pos : 0 < m₂) (hm_le : m₂ ≤ P₂.bufCap q₂)
    (ψ : Formula H₁ P₂.Header) (s₁ : Store H₁ size₁) (b₁ : List Bool) (c₂' : P₂.Config) :
    (c₂'.buf.length = (symStepRight P₂ q₂ m₂ ψ).2.1 ∧
      (symStepRight P₂ q₂ m₂ ψ).1.Sat s₁ b₁ c₂'.store c₂'.buf ∧
      ∃ cqR ∈ (symStepRight P₂ q₂ m₂ ψ).2.2,
        cqR.2 = c₂'.state ∧ cqR.1.Sat s₁ b₁ c₂'.store c₂'.buf) ↔
      ∃ (s₂ : Store P₂.Header P₂.headerSize) (b₂ : List Bool) (hb₂ : b₂.length = m₂),
        ψ.Sat s₁ b₁ s₂ b₂ ∧ c₂' = evalCombinedBuf P₂ q₂ s₂ b₂ (hb₂ ▸ hm_le) := by
  unfold symStepRight; split_ifs with heq hq₂
  · have hmop : m₂ = (P₂.op q₂ hq₂).bitSize := heq.trans (P₂.bufCap_of_nonTerminal hq₂)
    simp only [List.length_eq_zero_iff, exists_mem_stTransRight_iff]
    constructor
    · rintro ⟨hbuf, hsp, htz⟩
      rw [hbuf, sat_spOpRight_iff] at hsp
      rcases hsp with ⟨s₂, b₂, hb₂_ge, hsat, hstep⟩
      have hlen : b₂.length = (P₂.op q₂ hq₂).bitSize := by
        have := (P₂.op q₂ hq₂).length_snd_evalStep s₂ b₂ hb₂_ge
        rw [hstep] at this; dsimp at this; omega
      have heval : (P₂.op q₂ hq₂).eval s₂ b₂ hlen = c₂'.store := by
        rw [OpBlock.eval_def, OpBlock.evalStep_congr _ rfl rfl _ hb₂_ge, hstep]
      refine ⟨s₂, b₂, hlen.trans hmop.symm, hsat, (evalCombinedBuf_eq_op hq₂ hlen c₂').mpr ?_⟩
      exact ⟨by rw [← htz, heval], heval.symm, hbuf⟩
    · rintro ⟨s₂, b₂, hb₂, hsat, hcfg⟩
      have hlen : b₂.length = (P₂.op q₂ hq₂).bitSize := hb₂.trans hmop
      rcases (evalCombinedBuf_eq_op hq₂ hlen c₂').mp hcfg with ⟨hst, hstore, hbuf⟩
      refine ⟨hbuf, (sat_spOpRight_iff _ _ _ _ _ _).mpr ⟨s₂, b₂, hlen.ge, hsat, ?_⟩, ?_⟩
      · refine Prod.ext (by rw [← OpBlock.eval_def, hstore]) ?_
        simpa [hbuf] using (P₂.op q₂ hq₂).snd_evalStep_of_length_eq s₂ b₂ hlen
      · rw [hst, ← hstore]
  · have hterm := (P₂.not_isNonTerminal_iff q₂).mp hq₂
    have hm2 : m₂ = 1 := heq.trans (P₂.bufCap_of_terminal hterm)
    subst hm2
    simp only [List.length_eq_zero_iff, List.mem_singleton, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨hbuf, hsp, _, _, ⟨rfl, rfl⟩, hst, _⟩
      rw [hbuf, sat_spDiscardRight_iff] at hsp
      rcases hsp with ⟨b₂, hb₂, hsat⟩
      exact ⟨c₂'.store, b₂, hb₂, by simpa using hsat,
        (evalCombinedBuf_eq_term hq₂ c₂').mpr ⟨hst.symm, rfl, hbuf⟩⟩
    · rintro ⟨s₂, b₂, hb₂, hsat, hcfg⟩
      rcases (evalCombinedBuf_eq_term hq₂ c₂').mp hcfg with ⟨hst, hstore, hbuf⟩
      exact ⟨hbuf, (sat_spDiscardRight_iff _ _ _ _ _).mpr
        ⟨b₂, hb₂, by simpa [hbuf, hstore] using hsat⟩,
        .top, P₂.reject, ⟨rfl, rfl⟩, hst.symm, trivial⟩
  · have hlt : m₂ < P₂.bufCap q₂ := by omega
    have hq₂' : q₂ ≠ P₂.accept ∧ q₂ ≠ P₂.reject := by
      by_contra hnot
      have := P₂.bufCap_of_terminal ((P₂.not_isNonTerminal_iff q₂).mp hnot)
      omega
    constructor
    · rintro ⟨hbuf, hsat, cqR, hmem, hst, _⟩
      simp only [List.mem_singleton] at hmem; subst hmem
      have hlt_op : c₂'.buf.length < (P₂.op q₂ hq₂').bitSize := by
        rw [hbuf, ← P₂.bufCap_of_nonTerminal hq₂']; exact hlt
      exact ⟨c₂'.store, c₂'.buf, hbuf, hsat,
        (evalCombinedBuf_eq_lt hq₂' hlt_op c₂').mpr ⟨hst.symm, rfl, rfl⟩⟩
    · rintro ⟨s₂, b₂, hb₂, hsat, hcfg⟩
      have hlt_op : b₂.length < (P₂.op q₂ hq₂').bitSize := by
        rw [hb₂, ← P₂.bufCap_of_nonTerminal hq₂']; exact hlt
      rcases (evalCombinedBuf_eq_lt hq₂' hlt_op c₂').mp hcfg with ⟨hst, hstore, hbuf⟩
      refine ⟨by simp [hbuf, hb₂], by simpa [hstore, hbuf] using hsat,
        (.top, q₂), List.mem_singleton_self _, hst.symm, trivial⟩

/-- **Master symbolic leap-step exactness**: for any valid TGF `γ`, a concrete configuration pair
`(c₁', c₂')` is modeled by some symbolic successor `σ ∈ succTGFs P₁ P₂ γ` if and only if
`(c₁', c₂')` arises from some `(c₁, c₂)` modeled by `γ` via a shared input bit-list `z` of leap
length `leapLen P₁ P₂ γ.qLeft γ.nLeft γ.qRight γ.nRight`. -/
theorem exists_succTGFs_models_iff {P₁ P₂ : P4Parser} {γ : TGF P₁ P₂} (hγ : γ.IsValid)
    (c₁' : P₁.Config) (c₂' : P₂.Config) :
    (∃ σ ∈ succTGFs P₁ P₂ γ, σ.Models c₁' c₂') ↔
      ∃ (c₁ : P₁.Config) (c₂ : P₂.Config),
        γ.Models c₁ c₂ ∧
        ∃ z : List Bool,
          z.length = leapLen P₁ P₂ γ.qLeft γ.nLeft γ.qRight γ.nRight ∧
          c₁' = P₁.toDetAutomaton.evalFrom c₁ z ∧
          c₂' = P₂.toDetAutomaton.evalFrom c₂ z := by
  let ℓ := leapLen P₁ P₂ γ.qLeft γ.nLeft γ.qRight γ.nRight
  have hℓ_pos : 0 < ℓ := leapLen_pos hγ.1 hγ.2
  have hm₁_le : γ.nLeft + ℓ ≤ P₁.bufCap γ.qLeft :=
    add_leapLen_le_bufCap_left (P₁ := P₁) (P₂ := P₂) (q₁ := γ.qLeft) (n₁ := γ.nLeft)
      (q₂ := γ.qRight) (n₂ := γ.nRight) (Nat.le_of_lt hγ.1)
  have hm₂_le : γ.nRight + ℓ ≤ P₂.bufCap γ.qRight :=
    add_leapLen_le_bufCap_right (P₁ := P₁) (P₂ := P₂) (q₁ := γ.qLeft) (n₁ := γ.nLeft)
      (q₂ := γ.qRight) (n₂ := γ.nRight) (Nat.le_of_lt hγ.2)
  let φ₀ := extendFormula γ.nLeft γ.nRight ℓ γ.formula
  let rL := symStepLeft P₁ γ.qLeft (γ.nLeft + ℓ) φ₀
  let rR := symStepRight P₂ γ.qRight (γ.nRight + ℓ) rL.1
  have hmem : (∃ σ ∈ succTGFs P₁ P₂ γ, σ.Models c₁' c₂') ↔
      (c₁'.buf.length = rL.2.1 ∧
        (∃ cqL ∈ rL.2.2, cqL.2 = c₁'.state ∧ cqL.1.Sat c₁'.store c₁'.buf c₂'.store c₂'.buf)) ∧
      (c₂'.buf.length = rR.2.1 ∧ rR.1.Sat c₁'.store c₁'.buf c₂'.store c₂'.buf ∧
        (∃ cqR ∈ rR.2.2, cqR.2 = c₂'.state ∧ cqR.1.Sat c₁'.store c₁'.buf c₂'.store c₂'.buf)) := by
    simp only [succTGFs, List.mem_toFinset, List.mem_flatMap, List.mem_map, TGF.models_iff]
    constructor
    · rintro ⟨_, ⟨cqL, hcqL, cqR, hcqR, rfl⟩, hq₁, hq₂, hn₁, hn₂, hrR⟩
      rw [Formula.sat_and, Formula.sat_and] at hrR
      exact ⟨⟨hn₁, cqL, hcqL, hq₁.symm, hrR.2.1⟩, ⟨hn₂, hrR.1, cqR, hcqR, hq₂.symm, hrR.2.2⟩⟩
    · rintro ⟨⟨hn₁, cqL, hcqL, hq₁, hcqLs⟩, ⟨hn₂, hrR, cqR, hcqR, hq₂, hcqRs⟩⟩
      exact ⟨_, ⟨cqL, hcqL, cqR, hcqR, rfl⟩, hq₁.symm, hq₂.symm, hn₁, hn₂,
        (Formula.sat_and _ _ _ _ _ _).mpr ⟨hrR, (Formula.sat_and _ _ _ _ _ _).mpr ⟨hcqLs, hcqRs⟩⟩⟩
  rw [hmem, symStepRight_iff P₂ γ.qRight (by omega) hm₂_le rL.1 c₁'.store c₁'.buf c₂']
  constructor
  · rintro ⟨⟨hn₁, hexL⟩, s₂, b₂, hb₂, hrL, hc₂'⟩
    have hL := (symStepLeft_iff P₁ γ.qLeft (by omega) hm₁_le φ₀ c₁'
      s₂ c₂'.store b₂ c₂'.buf).mp ⟨hn₁, hrL, hexL⟩
    rcases hL with ⟨s₁, b₁, hb₁, hφ₀, hc₁'⟩
    rw [sat_extendFormula_iff] at hφ₀
    rcases hφ₀ with ⟨w₁, w₂, z, hw₁, hw₂, hz, hb₁_eq, hb₂_eq, hsat⟩
    let c₁ : P₁.Config := ⟨γ.qLeft, s₁, w₁, hw₁ ▸ hγ.1⟩
    let c₂ : P₂.Config := ⟨γ.qRight, s₂, w₂, hw₂ ▸ hγ.2⟩
    refine ⟨c₁, c₂, ⟨rfl, rfl, hw₁, hw₂, hsat⟩, z, hz, ?_, ?_⟩
    · subst hb₁_eq; rw [evalFrom_eq_evalCombinedBuf P₁ c₁ (hz ▸ hℓ_pos) (hb₁ ▸ hm₁_le)]; exact hc₁'
    · subst hb₂_eq; rw [evalFrom_eq_evalCombinedBuf P₂ c₂ (hz ▸ hℓ_pos) (hb₂ ▸ hm₂_le)]; exact hc₂'
  · rintro ⟨c₁, c₂, ⟨hq₁, hq₂, hw₁, hw₂, hsat⟩, z, hz, hc₁', hc₂'⟩
    change z.length = ℓ at hz
    have hb₁ : (c₁.buf ++ z).length = γ.nLeft + ℓ := by simp [hw₁, hz]
    have hb₂ : (c₂.buf ++ z).length = γ.nRight + ℓ := by simp [hw₂, hz]
    have hφ₀ : φ₀.Sat c₁.store (c₁.buf ++ z) c₂.store (c₂.buf ++ z) :=
      (sat_extendFormula_iff _ _ _ _ _ _ _ _).mpr
        ⟨c₁.buf, c₂.buf, z, hw₁, hw₂, hz, rfl, rfl, hsat⟩
    have hc₁'_eq : c₁' = evalCombinedBuf P₁ γ.qLeft c₁.store (c₁.buf ++ z) (hb₁ ▸ hm₁_le) := by
      cases c₁; dsimp at hq₁; subst hq₁
      rw [hc₁', evalFrom_eq_evalCombinedBuf P₁ _ (hz ▸ hℓ_pos) (hb₁ ▸ hm₁_le)]
    have hc₂'_eq : c₂' = evalCombinedBuf P₂ γ.qRight c₂.store (c₂.buf ++ z) (hb₂ ▸ hm₂_le) := by
      cases c₂; dsimp at hq₂; subst hq₂
      rw [hc₂', evalFrom_eq_evalCombinedBuf P₂ _ (hz ▸ hℓ_pos) (hb₂ ▸ hm₂_le)]
    have hL := (symStepLeft_iff P₁ γ.qLeft (by omega) hm₁_le φ₀ c₁'
      c₂.store c₂'.store (c₂.buf ++ z) c₂'.buf).mpr ⟨c₁.store, c₁.buf ++ z, hb₁, hφ₀, hc₁'_eq⟩
    exact ⟨⟨hL.1, hL.2.2⟩, c₂.store, c₂.buf ++ z, hb₂, hL.2.1, hc₂'_eq⟩

end Papers.arxiv_2608_01982
