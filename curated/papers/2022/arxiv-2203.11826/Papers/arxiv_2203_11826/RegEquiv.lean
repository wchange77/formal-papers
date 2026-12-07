module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Takata, Ryoma Senda, Hiroyuki
   Seki, "Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in
   LTL Model Checking", arXiv:2203.11826v1, https://arxiv.org/abs/2203.11826, DOI:
   https://doi.org/10.1587/transinf.2022EDL8030. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Setoid.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma

/-!
# Equivalence Relations Over Registers and Their Composition

Formalization of Section 2.3 (*Equivalence relations over registers*), Section 6.2 (*Composition
of equivalence relations*), and the Bell-number cardinality identity of Section 6.4 of Takata,
Senda, and Seki (`arXiv:2203.11826v1`, `main.tex:505-550, 1130-1300, 1600-1601`).

## Main definitions

* `Papers.arxiv_2203_11826.Assignment`: register assignments `θ : Fin k → D` (`Θ_k`).
* `Papers.arxiv_2203_11826.RegSym`: the `2k + 1` register/stack-top symbols
  `X_k = {x_1, ..., x_k, x'_1, ..., x'_k, x_top}`.
* `Papers.arxiv_2203_11826.RegEquivRel`: equivalence relations `Φ_k` over `X_k`, with
  `Satisfies`, `ofTriple`, `lat`, `Composable` (`⊙`), `ComposableT` (`⊙_T`), `comp` (`∘`),
  `compT` (`∘_T`), and `eqAt` (`φ^=_j`).
* `Papers.arxiv_2203_11826.RegAssignRel`: equivalence relations `Φ'_k` over `{x_1, ..., x_k}`.

## Main results

* `Papers.arxiv_2203_11826.RegEquivRel.existsUnique_satisfies`: every triple `(θ, d, θ')`
  satisfies a unique equivalence relation in `Φ_k`.
* `Papers.arxiv_2203_11826.RegEquivRel.comp_assoc`, `compT_assoc`: associativity of `∘` and
  `∘_T` (`main.tex:1272`).
* `Papers.arxiv_2203_11826.RegEquivRel.satisfies_comp`, `satisfies_compT_of_fresh`,
  `satisfies_eqAt_of_satisfies`: semantic composition laws (`main.tex:1213-1220, 1290-1292`).
* `Papers.arxiv_2203_11826.card_regEquivRel_eq_bell`: `|Φ_k| = Nat.bell (2 * k + 1)`
  (`main.tex:1600`).
* `Papers.arxiv_2203_11826.card_regEquivRel_le_pow`: `|Φ_k| ≤ (2 * k + 1) ^ (2 * k + 1)`.
-/

public section

namespace Papers.arxiv_2203_11826

/-- An assignment `θ : Fin k → D` of data values to `k` registers (`Θ_k`, `main.tex:366-369`). -/
abbrev Assignment (k : ℕ) (D : Type*) : Type _ := Fin k → D

/-- Membership `d ∈ θ` of a data value in the image of a register assignment
(`main.tex:370-372`). -/
def memAssignment {k : ℕ} {D : Type*} (d : D) (θ : Assignment k D) : Prop :=
  ∃ i : Fin k, θ i = d

theorem memAssignment_iff {k : ℕ} {D : Type*} (d : D) (θ : Assignment k D) :
    memAssignment d θ ↔ ∃ i : Fin k, θ i = d :=
  Iff.rfl

/-- The `2k + 1` symbols `X_k = {x_1, ..., x_k, x'_1, ..., x'_k, x_top}`
(`main.tex:508-510`). -/
inductive RegSym (k : ℕ) : Type where
  /-- Source register symbol `x_i` (`i ∈ [k]`). -/
  | left (i : Fin k) : RegSym k
  /-- Target register symbol `x'_i` (`i ∈ [k]`). -/
  | right (i : Fin k) : RegSym k
  /-- Stack-top symbol `x_top`. -/
  | top : RegSym k
  deriving DecidableEq

namespace RegSym

/-- Explicit bijection `X_k ≃ Fin (2k + 1)`. -/
def equivFin (k : ℕ) : RegSym k ≃ Fin (2 * k + 1) where
  toFun
    | .left i => ⟨i.1, by omega⟩
    | .right i => ⟨k + i.1, by omega⟩
    | .top => ⟨2 * k, by omega⟩
  invFun j :=
    if h1 : j.1 < k then .left ⟨j.1, h1⟩
    else if h2 : j.1 < 2 * k then .right ⟨j.1 - k, by omega⟩
    else .top
  left_inv x := by
    cases x with
    | left i => simp [i.2]
    | right i =>
      have h1 : ¬ (k + i.1 < k) := by omega
      have h2 : k + i.1 < 2 * k := by omega
      simp [h1, h2]
    | top =>
      have h1 : ¬ (2 * k < k) := by omega
      have h2 : ¬ (2 * k < 2 * k) := by omega
      simp [h1]
  right_inv j := by
    by_cases h1 : j.1 < k
    · simp [h1]
    · by_cases h2 : j.1 < 2 * k
      · simp only [h1, ↓reduceDIte, h2]
        apply Fin.ext
        change k + (j.1 - k) = j.1
        omega
      · simp only [h1, ↓reduceDIte, h2]
        apply Fin.ext
        change 2 * k = j.1
        omega

instance (k : ℕ) : Fintype (RegSym k) :=
  Fintype.ofEquiv _ (equivFin k).symm

@[simp] theorem equivFin_left_val (k : ℕ) (i : Fin k) :
    (equivFin k (.left i)).1 = i.1 := by rfl

@[simp] theorem equivFin_right_val (k : ℕ) (i : Fin k) :
    (equivFin k (.right i)).1 = k + i.1 := by rfl

@[simp] theorem equivFin_top_val (k : ℕ) :
    (equivFin k .top).1 = 2 * k := by rfl

@[simp] theorem card (k : ℕ) : Fintype.card (RegSym k) = 2 * k + 1 := by
  rw [Fintype.card_congr (equivFin k), Fintype.card_fin]

/-- Evaluation of a symbol in `X_k` at `(θ, d, θ')`. -/
@[expose] def eval {k : ℕ} {D : Type*} (θ : Assignment k D) (d : D)
    (θ' : Assignment k D) : RegSym k → D
  | .left i => θ i
  | .right i => θ' i
  | .top => d

/-- Evaluation of a left register symbol `x_i`. -/
@[simp] theorem eval_left {k : ℕ} {D : Type*} (θ : Assignment k D) (d : D)
    (θ' : Assignment k D) (i : Fin k) : eval θ d θ' (.left i) = θ i := by rfl

/-- Evaluation of a right register symbol `x'_i`. -/
@[simp] theorem eval_right {k : ℕ} {D : Type*} (θ : Assignment k D) (d : D)
    (θ' : Assignment k D) (i : Fin k) : eval θ d θ' (.right i) = θ' i := by rfl

/-- Evaluation of the stack-top symbol `x_top`. -/
@[simp] theorem eval_top {k : ℕ} {D : Type*} (θ : Assignment k D) (d : D)
    (θ' : Assignment k D) : eval θ d θ' .top = d := by rfl

end RegSym

/-- An equivalence relation over `X_k` (`Φ_k`, `main.tex:507-513`), represented by a Boolean
equivalence relation for decidability and finiteness. -/
@[ext]
structure RegEquivRel (k : ℕ) : Type where
  /-- Boolean equivalence predicate `a ≡_φ b`. -/
  rel : RegSym k → RegSym k → Bool
  /-- Reflexivity. -/
  refl : ∀ a, rel a a = true
  /-- Symmetry. -/
  symm : ∀ a b, rel a b = true → rel b a = true
  /-- Transitivity. -/
  trans : ∀ a b c, rel a b = true → rel b c = true → rel a c = true

/-- An equivalence relation over `{x_1, ..., x_k}` (`Φ'_k`, `main.tex:536-537`). -/
@[ext]
structure RegAssignRel (k : ℕ) : Type where
  /-- Boolean equivalence predicate `x_i ≡_{φ'} x_j`. -/
  rel : Fin k → Fin k → Bool
  /-- Reflexivity. -/
  refl : ∀ i, rel i i = true
  /-- Symmetry. -/
  symm : ∀ i j, rel i j = true → rel j i = true
  /-- Transitivity. -/
  trans : ∀ i j l, rel i j = true → rel j l = true → rel i l = true

namespace RegAssignRel

variable {k : ℕ}

instance : DecidableEq (RegAssignRel k) := fun a b =>
  decidable_of_iff (a.rel = b.rel) ⟨fun h => RegAssignRel.ext h, fun h => by rw [h]⟩

instance : Fintype (RegAssignRel k) :=
  Fintype.ofEquiv
    { r : Fin k → Fin k → Bool //
      (∀ i, r i i = true) ∧ (∀ i j, r i j = true → r j i = true) ∧
      (∀ i j l, r i j = true → r j l = true → r i l = true) }
    { toFun := fun s => ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩
      invFun := fun φ => ⟨φ.rel, φ.refl, φ.symm, φ.trans⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- View a `RegAssignRel k` as a `Setoid (Fin k)`. -/
def toSetoid (ψ : RegAssignRel k) : Setoid (Fin k) where
  r i j := ψ.rel i j = true
  iseqv := ⟨ψ.refl, fun h => ψ.symm _ _ h, fun h1 h2 => ψ.trans _ _ _ h1 h2⟩

/-- Equivalence between `RegAssignRel k` and `Setoid (Fin k)`. -/
noncomputable def equivSetoid (k : ℕ) : RegAssignRel k ≃ Setoid (Fin k) := by
  classical
  exact
    { toFun := toSetoid
      invFun := fun s =>
        { rel := fun i j => decide (s.r i j)
          refl := fun i => decide_eq_true (s.iseqv.refl i)
          symm := fun i j h => decide_eq_true (s.iseqv.symm (of_decide_eq_true h))
          trans := fun i j l h1 h2 =>
            decide_eq_true (s.iseqv.trans (of_decide_eq_true h1) (of_decide_eq_true h2)) }
      left_inv := fun ψ => by
        ext i j
        exact Bool.eq_iff_iff.mpr decide_eq_true_iff
      right_inv := fun s => by
        ext i j
        exact decide_eq_true_iff }

/-- Construct an equivalence relation in `Φ'_k` from a class-labeling function. -/
def ofClassFn {α : Type*} [DecidableEq α] (f : Fin k → α) : RegAssignRel k where
  rel i j := decide (f i = f j)
  refl i := by simp
  symm i j h := by
    simp only [decide_eq_true_eq] at h ⊢
    exact h.symm
  trans i j l h1 h2 := by
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    exact h1.trans h2

@[simp] theorem ofClassFn_rel {α : Type*} [DecidableEq α] (f : Fin k → α) (i j : Fin k) :
    (ofClassFn f).rel i j = decide (f i = f j) := by
  rfl

/-- Satisfaction `θ ⊨ ψ` for an assignment `θ ∈ Θ_k` and `ψ ∈ Φ'_k` (`main.tex:538-541`). -/
def Satisfies {D : Type*} (θ : Assignment k D) (ψ : RegAssignRel k) : Prop :=
  ∀ i j : Fin k, ψ.rel i j = true ↔ θ i = θ j

theorem satisfies_iff {D : Type*} (θ : Assignment k D) (ψ : RegAssignRel k) :
    Satisfies θ ψ ↔ ∀ i j : Fin k, ψ.rel i j = true ↔ θ i = θ j :=
  Iff.rfl

/-- The canonical equivalence relation in `Φ'_k` induced by an assignment `θ`. -/
noncomputable def ofAssignment {D : Type*} (θ : Assignment k D) : RegAssignRel k := by
  classical
  exact ofClassFn θ

theorem satisfies_ofAssignment {D : Type*} (θ : Assignment k D) :
    Satisfies θ (ofAssignment θ) := by
  classical
  intro i j
  simp [ofAssignment, ofClassFn]

theorem satisfies_unique {D : Type*} {θ : Assignment k D} {ψ₁ ψ₂ : RegAssignRel k}
    (h₁ : Satisfies θ ψ₁) (h₂ : Satisfies θ ψ₂) : ψ₁ = ψ₂ := by
  ext i j
  exact Bool.eq_iff_iff.mpr ((h₁ i j).trans (h₂ i j).symm)

theorem existsUnique_satisfies {D : Type*} (θ : Assignment k D) :
    ∃! ψ : RegAssignRel k, Satisfies θ ψ :=
  ⟨ofAssignment θ, satisfies_ofAssignment θ,
    fun _ h => satisfies_unique h (satisfies_ofAssignment θ)⟩

end RegAssignRel

namespace RegEquivRel

variable {k : ℕ}

instance : DecidableEq (RegEquivRel k) := fun a b =>
  decidable_of_iff (a.rel = b.rel) ⟨fun h => RegEquivRel.ext h, fun h => by rw [h]⟩

instance : Fintype (RegEquivRel k) :=
  Fintype.ofEquiv
    { r : RegSym k → RegSym k → Bool //
      (∀ a, r a a = true) ∧ (∀ a b, r a b = true → r b a = true) ∧
      (∀ a b c, r a b = true → r b c = true → r a c = true) }
    { toFun := fun s => ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩
      invFun := fun φ => ⟨φ.rel, φ.refl, φ.symm, φ.trans⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- View a `RegEquivRel k` as a `Setoid (RegSym k)`. -/
def toSetoid (φ : RegEquivRel k) : Setoid (RegSym k) where
  r a b := φ.rel a b = true
  iseqv := ⟨φ.refl, fun h => φ.symm _ _ h, fun h1 h2 => φ.trans _ _ _ h1 h2⟩

/-- Equivalence between `RegEquivRel k` and `Setoid (RegSym k)`. -/
noncomputable def equivSetoid (k : ℕ) : RegEquivRel k ≃ Setoid (RegSym k) := by
  classical
  exact
    { toFun := toSetoid
      invFun := fun s =>
        { rel := fun a b => decide (s.r a b)
          refl := fun a => decide_eq_true (s.iseqv.refl a)
          symm := fun a b h => decide_eq_true (s.iseqv.symm (of_decide_eq_true h))
          trans := fun a b c h1 h2 =>
            decide_eq_true (s.iseqv.trans (of_decide_eq_true h1) (of_decide_eq_true h2)) }
      left_inv := fun φ => by
        ext a b
        exact Bool.eq_iff_iff.mpr decide_eq_true_iff
      right_inv := fun s => by
        ext a b
        exact decide_eq_true_iff }

theorem rel_comm (φ : RegEquivRel k) (a b : RegSym k) : φ.rel a b = φ.rel b a :=
  Bool.eq_iff_iff.mpr ⟨φ.symm a b, φ.symm b a⟩

/-- Construct an equivalence relation in `Φ_k` from a class-labeling function. -/
def ofClassFn {α : Type*} [DecidableEq α] (f : RegSym k → α) : RegEquivRel k where
  rel a b := decide (f a = f b)
  refl a := by simp
  symm a b h := by
    simp only [decide_eq_true_eq] at h ⊢
    exact h.symm
  trans a b c h1 h2 := by
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    exact h1.trans h2

@[simp] theorem ofClassFn_rel {α : Type*} [DecidableEq α] (f : RegSym k → α) (a b : RegSym k) :
    (ofClassFn f).rel a b = decide (f a = f b) := by
  rfl

/-- Satisfaction `(θ, d, θ') ⊨ φ` (`main.tex:520-530`). -/
def Satisfies {D : Type*} (θ : Assignment k D) (d : D) (θ' : Assignment k D)
    (φ : RegEquivRel k) : Prop :=
  ∀ a b : RegSym k, φ.rel a b = true ↔ RegSym.eval θ d θ' a = RegSym.eval θ d θ' b

theorem satisfies_iff {D : Type*} (θ : Assignment k D) (d : D) (θ' : Assignment k D)
    (φ : RegEquivRel k) :
    Satisfies θ d θ' φ ↔
      ∀ a b : RegSym k, φ.rel a b = true ↔ RegSym.eval θ d θ' a = RegSym.eval θ d θ' b :=
  Iff.rfl

/-- Equivalence with the five explicit pairwise clauses in `main.tex:524-529`. -/
theorem satisfies_iff_clauses {D : Type*} (θ : Assignment k D) (d : D) (θ' : Assignment k D)
    (φ : RegEquivRel k) :
    Satisfies θ d θ' φ ↔
      (∀ i j, φ.rel (.left i) (.left j) = true ↔ θ i = θ j) ∧
      (∀ i, φ.rel (.left i) .top = true ↔ θ i = d) ∧
      (∀ i j, φ.rel (.left i) (.right j) = true ↔ θ i = θ' j) ∧
      (∀ j, φ.rel (.right j) .top = true ↔ θ' j = d) ∧
      (∀ i j, φ.rel (.right i) (.right j) = true ↔ θ' i = θ' j) := by
  constructor
  · intro h
    exact ⟨fun i j => h (.left i) (.left j), fun i => h (.left i) .top,
      fun i j => h (.left i) (.right j), fun j => h (.right j) .top,
      fun i j => h (.right i) (.right j)⟩
  · rintro ⟨hll, hlt, hlr, hrt, hrr⟩ a b
    cases a <;> cases b
    · exact hll _ _
    · exact hlr _ _
    · exact hlt _
    · rw [φ.rel_comm]; exact (hlr _ _).trans eq_comm
    · exact hrr _ _
    · exact hrt _
    · rw [φ.rel_comm]; exact (hlt _).trans eq_comm
    · rw [φ.rel_comm]; exact (hrt _).trans eq_comm
    · simp [φ.refl, RegSym.eval]

/-- The canonical equivalence relation in `Φ_k` induced by `(θ, d, θ')`. -/
noncomputable def ofTriple {D : Type*} (θ : Assignment k D) (d : D)
    (θ' : Assignment k D) : RegEquivRel k := by
  classical
  exact ofClassFn (RegSym.eval θ d θ')

theorem satisfies_ofTriple {D : Type*} (θ : Assignment k D) (d : D) (θ' : Assignment k D) :
    Satisfies θ d θ' (ofTriple θ d θ') := by
  classical
  intro a b
  simp [ofTriple, ofClassFn]

theorem satisfies_unique {D : Type*} {θ : Assignment k D} {d : D} {θ' : Assignment k D}
    {φ₁ φ₂ : RegEquivRel k} (h₁ : Satisfies θ d θ' φ₁) (h₂ : Satisfies θ d θ' φ₂) :
    φ₁ = φ₂ := by
  ext a b
  exact Bool.eq_iff_iff.mpr ((h₁ a b).trans (h₂ a b).symm)

theorem existsUnique_satisfies {D : Type*} (θ : Assignment k D) (d : D) (θ' : Assignment k D) :
    ∃! φ : RegEquivRel k, Satisfies θ d θ' φ :=
  ⟨ofTriple θ d θ', satisfies_ofTriple θ d θ',
    fun _ h => satisfies_unique h (satisfies_ofTriple θ d θ')⟩

/-- Projection `lat : Φ_k → Φ'_k` onto the target registers (`main.tex:547-549`). -/
def lat (φ : RegEquivRel k) : RegAssignRel k where
  rel i j := φ.rel (.right i) (.right j)
  refl i := φ.refl (.right i)
  symm i j h := φ.symm (.right i) (.right j) h
  trans i j l h1 h2 := φ.trans (.right i) (.right j) (.right l) h1 h2

@[simp] theorem lat_rel (φ : RegEquivRel k) (i j : Fin k) :
    φ.lat.rel i j = φ.rel (.right i) (.right j) := by
  rfl

theorem satisfies_lat_of_satisfies {D : Type*} {θ : Assignment k D} {d : D} {θ' : Assignment k D}
    {φ : RegEquivRel k} (h : Satisfies θ d θ' φ) : RegAssignRel.Satisfies θ' φ.lat :=
  fun i j => h (.right i) (.right j)

/-! ### Composability and composition (`main.tex:1130-1300`) -/

/-- Composability `φ₁ ⊙ φ₂` (`main.tex:1135-1137`): `x'_i ≡_{φ₁} x'_j ↔ x_i ≡_{φ₂} x_j`. -/
@[expose] def Composable (φ₁ φ₂ : RegEquivRel k) : Prop :=
  ∀ i j : Fin k, φ₁.rel (.right i) (.right j) = φ₂.rel (.left i) (.left j)

instance (φ₁ φ₂ : RegEquivRel k) : Decidable (Composable φ₁ φ₂) :=
  Fintype.decidableForallFintype

/-- Stack-top-aware composability `φ₁ ⊙_T φ₂` (`main.tex:1140-1144`). -/
@[expose] def ComposableT (φ₁ φ₂ : RegEquivRel k) : Prop :=
  Composable φ₁ φ₂ ∧ ∀ i : Fin k, φ₁.rel (.right i) .top = φ₂.rel (.left i) .top

instance (φ₁ φ₂ : RegEquivRel k) : Decidable (ComposableT φ₁ φ₂) :=
  instDecidableAnd

theorem composable_of_satisfies {D : Type*} {θ₁ θ₂ θ₃ : Assignment k D} {d₁ d₂ : D}
    {φ₁ φ₂ : RegEquivRel k} (h₁ : Satisfies θ₁ d₁ θ₂ φ₁) (h₂ : Satisfies θ₂ d₂ θ₃ φ₂) :
    Composable φ₁ φ₂ := by
  intro i j
  exact Bool.eq_iff_iff.mpr ((h₁ (.right i) (.right j)).trans (h₂ (.left i) (.left j)).symm)

theorem composableT_of_satisfies {D : Type*} {θ₁ θ₂ θ₃ : Assignment k D} {d : D}
    {φ₁ φ₂ : RegEquivRel k} (h₁ : Satisfies θ₁ d θ₂ φ₁) (h₂ : Satisfies θ₂ d θ₃ φ₂) :
    ComposableT φ₁ φ₂ := by
  refine ⟨composable_of_satisfies h₁ h₂, fun i => ?_⟩
  exact Bool.eq_iff_iff.mpr ((h₁ (.right i) .top).trans (h₂ (.left i) .top).symm)

/-- Generic Boolean composition kernel across a finite interface `I` with embeddings `f₁, f₂`. -/
private def compRelAux {I : Type*} [Fintype I] (φ₁ φ₂ : RegEquivRel k)
    (f₁ f₂ : I → RegSym k) : RegSym k → RegSym k → Bool
  | .right i, .right j => φ₂.rel (.right i) (.right j)
  | .right j, a => decide (∃ u : I, φ₁.rel a (f₁ u) = true ∧ φ₂.rel (f₂ u) (.right j) = true)
  | a, .right j => decide (∃ u : I, φ₁.rel a (f₁ u) = true ∧ φ₂.rel (f₂ u) (.right j) = true)
  | a, b => φ₁.rel a b

private lemma compRelAux_refl {I : Type*} [Fintype I] (φ₁ φ₂ : RegEquivRel k)
    (f₁ f₂ : I → RegSym k) (a : RegSym k) : compRelAux φ₁ φ₂ f₁ f₂ a a = true := by
  cases a <;> simp [compRelAux, φ₁.refl, φ₂.refl]

private lemma compRelAux_symm {I : Type*} [Fintype I] (φ₁ φ₂ : RegEquivRel k)
    (f₁ f₂ : I → RegSym k) (a b : RegSym k) (h : compRelAux φ₁ φ₂ f₁ f₂ a b = true) :
    compRelAux φ₁ φ₂ f₁ f₂ b a = true := by
  cases a <;> cases b <;> simp only [compRelAux] at h ⊢
  · exact φ₁.symm _ _ h
  · exact h
  · exact φ₁.symm _ _ h
  · exact h
  · exact φ₂.symm _ _ h
  · exact h
  · exact φ₁.symm _ _ h
  · exact h
  · exact φ₁.symm _ _ h

private lemma compRelAux_trans {I : Type*} [Fintype I] (φ₁ φ₂ : RegEquivRel k)
    (f₁ f₂ : I → RegSym k)
    (hiface : ∀ u v : I, φ₁.rel (f₁ u) (f₁ v) = φ₂.rel (f₂ u) (f₂ v))
    (a b c : RegSym k)
    (hab : compRelAux φ₁ φ₂ f₁ f₂ a b = true)
    (hbc : compRelAux φ₁ φ₂ f₁ f₂ b c = true) :
    compRelAux φ₁ φ₂ f₁ f₂ a c = true := by
  have left_right_left : ∀ {x y : RegSym k} {j : Fin k},
      (∃ u, φ₁.rel x (f₁ u) = true ∧ φ₂.rel (f₂ u) (.right j) = true) →
      (∃ v, φ₁.rel y (f₁ v) = true ∧ φ₂.rel (f₂ v) (.right j) = true) →
      φ₁.rel x y = true := by
    rintro x y j ⟨u, hxu, huj⟩ ⟨v, hyv, hvj⟩
    have huv₂ : φ₂.rel (f₂ u) (f₂ v) = true := φ₂.trans _ _ _ huj (φ₂.symm _ _ hvj)
    have huv₁ : φ₁.rel (f₁ u) (f₁ v) = true := by rw [hiface u v]; exact huv₂
    exact φ₁.trans _ _ _ hxu (φ₁.trans _ _ _ huv₁ (φ₁.symm _ _ hyv))
  have right_left_right : ∀ {x : RegSym k} {i j : Fin k},
      (∃ u, φ₁.rel x (f₁ u) = true ∧ φ₂.rel (f₂ u) (.right i) = true) →
      (∃ v, φ₁.rel x (f₁ v) = true ∧ φ₂.rel (f₂ v) (.right j) = true) →
      φ₂.rel (.right i) (.right j) = true := by
    rintro x i j ⟨u, hxu, hui⟩ ⟨v, hxv, hvj⟩
    have huv₁ : φ₁.rel (f₁ u) (f₁ v) = true := φ₁.trans _ _ _ (φ₁.symm _ _ hxu) hxv
    have huv₂ : φ₂.rel (f₂ u) (f₂ v) = true := by rw [← hiface u v]; exact huv₁
    exact φ₂.trans _ _ _ (φ₂.symm _ _ hui) (φ₂.trans _ _ _ huv₂ hvj)
  cases a <;> cases b <;> cases c <;>
    simp only [compRelAux, decide_eq_true_eq] at hab hbc ⊢
  · exact φ₁.trans _ _ _ hab hbc
  · rcases hbc with ⟨u, hbu, huj⟩; exact ⟨u, φ₁.trans _ _ _ hab hbu, huj⟩
  · exact φ₁.trans _ _ _ hab hbc
  · exact left_right_left hab hbc
  · rcases hab with ⟨u, hau, hui⟩; exact ⟨u, hau, φ₂.trans _ _ _ hui hbc⟩
  · exact left_right_left hab hbc
  · exact φ₁.trans _ _ _ hab hbc
  · rcases hbc with ⟨u, hbu, huj⟩; exact ⟨u, φ₁.trans _ _ _ hab hbu, huj⟩
  · exact φ₁.trans _ _ _ hab hbc
  · rcases hab with ⟨u, hbu, hui⟩; exact ⟨u, φ₁.trans _ _ _ (φ₁.symm _ _ hbc) hbu, hui⟩
  · exact right_left_right hab hbc
  · rcases hab with ⟨u, hbu, hui⟩; exact ⟨u, φ₁.trans _ _ _ (φ₁.symm _ _ hbc) hbu, hui⟩
  · rcases hbc with ⟨u, hcu, huj⟩; exact ⟨u, hcu, φ₂.trans _ _ _ huj (φ₂.symm _ _ hab)⟩
  · exact φ₂.trans _ _ _ hab hbc
  · rcases hbc with ⟨u, hcu, huj⟩; exact ⟨u, hcu, φ₂.trans _ _ _ huj (φ₂.symm _ _ hab)⟩
  · rcases hab with ⟨u, hbu, hui⟩; exact ⟨u, φ₁.trans _ _ _ (φ₁.symm _ _ hbc) hbu, hui⟩
  · exact right_left_right hab hbc
  · rcases hab with ⟨u, hbu, hui⟩; exact ⟨u, φ₁.trans _ _ _ (φ₁.symm _ _ hbc) hbu, hui⟩
  · exact φ₁.trans _ _ _ hab hbc
  · rcases hbc with ⟨u, hbu, huj⟩; exact ⟨u, φ₁.trans _ _ _ hab hbu, huj⟩
  · exact φ₁.trans _ _ _ hab hbc
  · exact left_right_left hab hbc
  · rcases hab with ⟨u, hau, hui⟩; exact ⟨u, hau, φ₂.trans _ _ _ hui hbc⟩
  · exact left_right_left hab hbc
  · exact φ₁.trans _ _ _ hab hbc
  · rcases hbc with ⟨u, hbu, huj⟩; exact ⟨u, φ₁.trans _ _ _ hab hbu, huj⟩
  · exact φ₁.trans _ _ _ hab hbc

/-- Composition `φ₁ ∘ φ₂` of composable equivalence relations `φ₁ ⊙ φ₂`
(`main.tex:1194-1210`). -/
def comp (φ₁ φ₂ : RegEquivRel k) (h : Composable φ₁ φ₂) : RegEquivRel k where
  rel := compRelAux φ₁ φ₂ RegSym.right RegSym.left
  refl := compRelAux_refl φ₁ φ₂ RegSym.right RegSym.left
  symm := compRelAux_symm φ₁ φ₂ RegSym.right RegSym.left
  trans := compRelAux_trans φ₁ φ₂ RegSym.right RegSym.left h

private def ifaceRight (k : ℕ) : Fin k ⊕ Unit → RegSym k
  | .inl l => .right l
  | .inr () => .top

private def ifaceLeft (k : ℕ) : Fin k ⊕ Unit → RegSym k
  | .inl l => .left l
  | .inr () => .top

private lemma iface_eq_of_composableT {φ₁ φ₂ : RegEquivRel k} (h : ComposableT φ₁ φ₂) :
    ∀ u v : Fin k ⊕ Unit, φ₁.rel (ifaceRight k u) (ifaceRight k v) =
      φ₂.rel (ifaceLeft k u) (ifaceLeft k v) := by
  rintro (i | ⟨⟩) (j | ⟨⟩)
  · exact h.1 i j
  · exact h.2 i
  · rw [φ₁.rel_comm, φ₂.rel_comm]; exact h.2 j
  · simp [ifaceRight, ifaceLeft, φ₁.refl, φ₂.refl]

/-- Stack-top-preserving composition `φ₁ ∘_T φ₂` for `φ₁ ⊙_T φ₂` (`main.tex:1253-1270`). -/
def compT (φ₁ φ₂ : RegEquivRel k) (h : ComposableT φ₁ φ₂) : RegEquivRel k where
  rel := compRelAux φ₁ φ₂ (ifaceRight k) (ifaceLeft k)
  refl := compRelAux_refl φ₁ φ₂ (ifaceRight k) (ifaceLeft k)
  symm := compRelAux_symm φ₁ φ₂ (ifaceRight k) (ifaceLeft k)
  trans := compRelAux_trans φ₁ φ₂ (ifaceRight k) (ifaceLeft k) (iface_eq_of_composableT h)

@[simp] theorem comp_rel_left_left (φ₁ φ₂ : RegEquivRel k) (h : Composable φ₁ φ₂) (i j : Fin k) :
    (φ₁.comp φ₂ h).rel (.left i) (.left j) = φ₁.rel (.left i) (.left j) := by rfl

@[simp] theorem comp_rel_left_top (φ₁ φ₂ : RegEquivRel k) (h : Composable φ₁ φ₂) (i : Fin k) :
    (φ₁.comp φ₂ h).rel (.left i) .top = φ₁.rel (.left i) .top := by rfl

@[simp] theorem comp_rel_right_right (φ₁ φ₂ : RegEquivRel k) (h : Composable φ₁ φ₂)
    (i j : Fin k) :
    (φ₁.comp φ₂ h).rel (.right i) (.right j) = φ₂.rel (.right i) (.right j) := by rfl

theorem comp_rel_left_right_iff (φ₁ φ₂ : RegEquivRel k) (h : Composable φ₁ φ₂) (i j : Fin k) :
    (φ₁.comp φ₂ h).rel (.left i) (.right j) = true ↔
      ∃ l : Fin k, φ₁.rel (.left i) (.right l) = true ∧ φ₂.rel (.left l) (.right j) = true := by
  simp [comp, compRelAux]

theorem comp_rel_top_right_iff (φ₁ φ₂ : RegEquivRel k) (h : Composable φ₁ φ₂) (j : Fin k) :
    (φ₁.comp φ₂ h).rel .top (.right j) = true ↔
      ∃ l : Fin k, φ₁.rel .top (.right l) = true ∧ φ₂.rel (.left l) (.right j) = true := by
  simp [comp, compRelAux]

@[simp] theorem compT_rel_left_left (φ₁ φ₂ : RegEquivRel k) (h : ComposableT φ₁ φ₂)
    (i j : Fin k) :
    (φ₁.compT φ₂ h).rel (.left i) (.left j) = φ₁.rel (.left i) (.left j) := by rfl

@[simp] theorem compT_rel_left_top (φ₁ φ₂ : RegEquivRel k) (h : ComposableT φ₁ φ₂) (i : Fin k) :
    (φ₁.compT φ₂ h).rel (.left i) .top = φ₁.rel (.left i) .top := by rfl

@[simp] theorem compT_rel_right_right (φ₁ φ₂ : RegEquivRel k) (h : ComposableT φ₁ φ₂)
    (i j : Fin k) :
    (φ₁.compT φ₂ h).rel (.right i) (.right j) = φ₂.rel (.right i) (.right j) := by rfl

theorem compT_rel_left_right_iff (φ₁ φ₂ : RegEquivRel k) (h : ComposableT φ₁ φ₂) (i j : Fin k) :
    (φ₁.compT φ₂ h).rel (.left i) (.right j) = true ↔
      (∃ l : Fin k, φ₁.rel (.left i) (.right l) = true ∧ φ₂.rel (.left l) (.right j) = true) ∨
      (φ₁.rel (.left i) .top = true ∧ φ₂.rel .top (.right j) = true) := by
  simp only [compT, compRelAux, decide_eq_true_eq, Sum.exists, ifaceRight, ifaceLeft]
  simp

theorem compT_rel_top_right_iff (φ₁ φ₂ : RegEquivRel k) (h : ComposableT φ₁ φ₂) (j : Fin k) :
    (φ₁.compT φ₂ h).rel .top (.right j) = true ↔ φ₂.rel .top (.right j) = true := by
  simp only [compT, compRelAux, decide_eq_true_eq, Sum.exists, ifaceRight, ifaceLeft]
  constructor
  · rintro (⟨l, hl₁, hl₂⟩ | ⟨⟨⟩, _, h2⟩)
    · have htop : φ₂.rel (.left l) .top = true := by
        rw [← h.2 l, φ₁.rel_comm]
        exact hl₁
      exact φ₂.trans _ _ _ (φ₂.symm _ _ htop) hl₂
    · exact h2
  · intro h2
    exact Or.inr ⟨(), φ₁.refl .top, h2⟩

theorem compT_rel_right_top (φ₁ φ₂ : RegEquivRel k) (h : ComposableT φ₁ φ₂) (j : Fin k) :
    (φ₁.compT φ₂ h).rel (.right j) .top = φ₂.rel (.right j) .top := by
  rw [rel_comm, φ₂.rel_comm]
  exact Bool.eq_iff_iff.mpr (compT_rel_top_right_iff φ₁ φ₂ h j)

theorem composable_comp_left {φ₁ φ₂ φ₃ : RegEquivRel k} (h₁₂ : Composable φ₁ φ₂)
    (h₂₃ : Composable φ₂ φ₃) : Composable (φ₁.comp φ₂ h₁₂) φ₃ :=
  fun i j => h₂₃ i j

theorem composable_comp_right {φ₁ φ₂ φ₃ : RegEquivRel k} (h₁₂ : Composable φ₁ φ₂)
    (h₂₃ : Composable φ₂ φ₃) : Composable φ₁ (φ₂.comp φ₃ h₂₃) :=
  fun i j => h₁₂ i j

theorem composable_compT_right {φ₁ φ₂ φ₃ : RegEquivRel k} (h₁₂ : Composable φ₁ φ₂)
    (h₂₃ : ComposableT φ₂ φ₃) : Composable φ₁ (φ₂.compT φ₃ h₂₃) :=
  fun i j => h₁₂ i j

theorem composableT_compT_left {φ₁ φ₂ φ₃ : RegEquivRel k} (h₁₂ : ComposableT φ₁ φ₂)
    (h₂₃ : ComposableT φ₂ φ₃) : ComposableT (φ₁.compT φ₂ h₁₂) φ₃ := by
  refine ⟨fun i j => h₂₃.1 i j, fun i => ?_⟩
  rw [compT_rel_right_top]
  exact h₂₃.2 i

theorem composableT_compT_right {φ₁ φ₂ φ₃ : RegEquivRel k} (h₁₂ : ComposableT φ₁ φ₂)
    (h₂₃ : ComposableT φ₂ φ₃) : ComposableT φ₁ (φ₂.compT φ₃ h₂₃) :=
  ⟨fun i j => h₁₂.1 i j, fun i => h₁₂.2 i⟩

/-- Associativity of composition `∘` (`main.tex:1272`). -/
theorem comp_assoc {φ₁ φ₂ φ₃ : RegEquivRel k} (h₁₂ : Composable φ₁ φ₂) (h₂₃ : Composable φ₂ φ₃) :
    (φ₁.comp φ₂ h₁₂).comp φ₃ (composable_comp_left h₁₂ h₂₃) =
      φ₁.comp (φ₂.comp φ₃ h₂₃) (composable_comp_right h₁₂ h₂₃) := by
  ext a b
  cases a <;> cases b
  · rfl
  · exact Bool.eq_iff_iff.mpr <| by
      simp only [comp_rel_left_right_iff]
      constructor
      · rintro ⟨m, ⟨l, h1, h2⟩, h3⟩; exact ⟨l, h1, m, h2, h3⟩
      · rintro ⟨l, h1, m, h2, h3⟩; exact ⟨m, ⟨l, h1, h2⟩, h3⟩
  · rfl
  · rw [rel_comm (a := .right _), rel_comm (a := .right _)]
    exact Bool.eq_iff_iff.mpr <| by
      simp only [comp_rel_left_right_iff]
      constructor
      · rintro ⟨m, ⟨l, h1, h2⟩, h3⟩; exact ⟨l, h1, m, h2, h3⟩
      · rintro ⟨l, h1, m, h2, h3⟩; exact ⟨m, ⟨l, h1, h2⟩, h3⟩
  · rfl
  · rw [rel_comm (a := .right _), rel_comm (a := .right _)]
    exact Bool.eq_iff_iff.mpr <| by
      simp only [comp_rel_top_right_iff, comp_rel_left_right_iff]
      constructor
      · rintro ⟨m, ⟨l, h1, h2⟩, h3⟩; exact ⟨l, h1, m, h2, h3⟩
      · rintro ⟨l, h1, m, h2, h3⟩; exact ⟨m, ⟨l, h1, h2⟩, h3⟩
  · rfl
  · exact Bool.eq_iff_iff.mpr <| by
      simp only [comp_rel_top_right_iff, comp_rel_left_right_iff]
      constructor
      · rintro ⟨m, ⟨l, h1, h2⟩, h3⟩; exact ⟨l, h1, m, h2, h3⟩
      · rintro ⟨l, h1, m, h2, h3⟩; exact ⟨m, ⟨l, h1, h2⟩, h3⟩
  · rfl

/-- Associativity of stack-top-preserving composition `∘_T` (`main.tex:1272`). -/
theorem compT_assoc {φ₁ φ₂ φ₃ : RegEquivRel k} (h₁₂ : ComposableT φ₁ φ₂)
    (h₂₃ : ComposableT φ₂ φ₃) :
    (φ₁.compT φ₂ h₁₂).compT φ₃ (composableT_compT_left h₁₂ h₂₃) =
      φ₁.compT (φ₂.compT φ₃ h₂₃) (composableT_compT_right h₁₂ h₂₃) := by
  have hlr : ∀ i j,
      ((φ₁.compT φ₂ h₁₂).compT φ₃ (composableT_compT_left h₁₂ h₂₃)).rel (.left i) (.right j) =
      (φ₁.compT (φ₂.compT φ₃ h₂₃) (composableT_compT_right h₁₂ h₂₃)).rel (.left i) (.right j) := by
    intro i j
    refine Bool.eq_iff_iff.mpr ?_
    simp only [compT_rel_left_right_iff, compT_rel_top_right_iff, compT_rel_left_top]
    constructor
    · rintro (⟨m, ⟨l, h1, h2⟩ | ⟨h1, h2⟩, h3⟩ | ⟨h1, h3⟩)
      · exact Or.inl ⟨l, h1, Or.inl ⟨m, h2, h3⟩⟩
      · exact Or.inr ⟨h1, by
          have htop : φ₃.rel (.left m) .top = true := by
            rw [← h₂₃.2 m, φ₂.rel_comm]; exact h2
          exact φ₃.trans _ _ _ (φ₃.symm _ _ htop) h3⟩
      · exact Or.inr ⟨h1, h3⟩
    · rintro (⟨l, h1, ⟨m, h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, h3⟩)
      · exact Or.inl ⟨m, Or.inl ⟨l, h1, h2⟩, h3⟩
      · have htop : φ₁.rel (.right l) .top = true := by rw [h₁₂.2 l]; exact h2
        exact Or.inr ⟨φ₁.trans _ _ _ h1 htop, h3⟩
      · exact Or.inr ⟨h1, h3⟩
  ext a b
  cases a <;> cases b
  · rfl
  · exact hlr _ _
  · rfl
  · rw [rel_comm (a := .right _), rel_comm (a := .right _)]; exact hlr _ _
  · rfl
  · rw [compT_rel_right_top, compT_rel_right_top, compT_rel_right_top]
  · rfl
  · rw [rel_comm (a := .top), rel_comm (a := .top),
      compT_rel_right_top, compT_rel_right_top, compT_rel_right_top]
  · rfl

private def eqAtMap {k : ℕ} (j : Fin k) : RegSym k → RegSym k
  | .left i => .right i
  | .right i => .right i
  | .top => .right j

/-- The push-reset equivalence relation `φ^=_j` (`main.tex:1275-1284`): identifies `x_i` with `x'_i`
and `x_top` with `x_j` using the target-register equality pattern of `φ`. -/
def eqAt (φ : RegEquivRel k) (j : Fin k) : RegEquivRel k where
  rel a b := φ.rel (eqAtMap j a) (eqAtMap j b)
  refl a := φ.refl (eqAtMap j a)
  symm _ _ h := φ.symm _ _ h
  trans _ _ _ h1 h2 := φ.trans _ _ _ h1 h2

/-- Semantic specification of `φ^=_j` (`main.tex:1290-1292`): whenever `(θ, d, θ') ⊨ φ`, we have
`(θ', θ' j, θ') ⊨ φ^=_j`. -/
theorem satisfies_eqAt_of_satisfies {D : Type*} {θ : Assignment k D} {d : D} {θ' : Assignment k D}
    {φ : RegEquivRel k} (j : Fin k) (h : Satisfies θ d θ' φ) :
    Satisfies θ' (θ' j) θ' (φ.eqAt j) := by
  intro a b
  have heval : ∀ x : RegSym k, RegSym.eval θ' (θ' j) θ' x = RegSym.eval θ d θ' (eqAtMap j x) := by
    intro x
    cases x <;> rfl
  rw [heval a, heval b]
  exact h (eqAtMap j a) (eqAtMap j b)

/-- Semantic specification of `φ₁ ∘ φ₂` (`main.tex:1213-1220`). -/
theorem satisfies_comp {D : Type*} {θ₁ θ₂ θ₃ : Assignment k D} {d₁ d₂ : D}
    {φ₁ φ₂ : RegEquivRel k} (h₁ : Satisfies θ₁ d₁ θ₂ φ₁) (h₂ : Satisfies θ₂ d₂ θ₃ φ₂)
    (hprop₁ : ∀ i j : Fin k, θ₁ i = θ₃ j → memAssignment (θ₁ i) θ₂)
    (hpropd : ∀ j : Fin k, d₁ = θ₃ j → memAssignment d₁ θ₂) :
    Satisfies θ₁ d₁ θ₃ (φ₁.comp φ₂ (composable_of_satisfies h₁ h₂)) := by
  rw [satisfies_iff_clauses]
  refine ⟨fun i j => h₁ (.left i) (.left j), fun i => h₁ (.left i) .top, ?_, ?_,
    fun i j => h₂ (.right i) (.right j)⟩
  · intro i j
    rw [comp_rel_left_right_iff]
    constructor
    · rintro ⟨l, h1, h2⟩
      exact ((h₁ (.left i) (.right l)).mp h1).trans ((h₂ (.left l) (.right j)).mp h2)
    · intro heq
      obtain ⟨l, hl⟩ := hprop₁ i j heq
      exact ⟨l, (h₁ (.left i) (.right l)).mpr hl.symm,
        (h₂ (.left l) (.right j)).mpr (hl.trans heq)⟩
  · intro j
    rw [rel_comm, comp_rel_top_right_iff]
    constructor
    · rintro ⟨l, h1, h2⟩
      exact (((h₁ .top (.right l)).mp h1).trans ((h₂ (.left l) (.right j)).mp h2)).symm
    · intro heq
      obtain ⟨l, hl⟩ := hpropd j heq.symm
      exact ⟨l, (h₁ .top (.right l)).mpr hl.symm,
        (h₂ (.left l) (.right j)).mpr (hl.trans heq.symm)⟩

/-- Semantic specification of `φ₁ ∘_T φ₂` under the freshness condition on `θ₃`. -/
theorem satisfies_compT_of_fresh {D : Type*} {θ₁ θ₂ θ₃ : Assignment k D} {d : D}
    {φ₁ φ₂ : RegEquivRel k} (h₁ : Satisfies θ₁ d θ₂ φ₁) (h₂ : Satisfies θ₂ d θ₃ φ₂)
    (hfr : ∀ j : Fin k, memAssignment (θ₃ j) θ₂ ∨ θ₃ j = d ∨ ¬ memAssignment (θ₃ j) θ₁) :
    Satisfies θ₁ d θ₃ (φ₁.compT φ₂ (composableT_of_satisfies h₁ h₂)) := by
  rw [satisfies_iff_clauses]
  refine ⟨fun i j => h₁ (.left i) (.left j), fun i => h₁ (.left i) .top, ?_, ?_,
    fun i j => h₂ (.right i) (.right j)⟩
  · intro i j
    rw [compT_rel_left_right_iff]
    constructor
    · rintro (⟨l, h1, h2⟩ | ⟨h1, h2⟩)
      · exact ((h₁ (.left i) (.right l)).mp h1).trans ((h₂ (.left l) (.right j)).mp h2)
      · exact ((h₁ (.left i) .top).mp h1).trans ((h₂ .top (.right j)).mp h2)
    · intro heq
      rcases hfr j with ⟨l, hl⟩ | hd | hnot
      · exact Or.inl ⟨l, (h₁ (.left i) (.right l)).mpr (heq.trans hl.symm),
          (h₂ (.left l) (.right j)).mpr hl⟩
      · exact Or.inr ⟨(h₁ (.left i) .top).mpr (heq.trans hd),
          (h₂ .top (.right j)).mpr hd.symm⟩
      · exact False.elim (hnot ⟨i, heq⟩)
  · intro j
    rw [compT_rel_right_top]
    exact h₂ (.right j) .top

end RegEquivRel

/-! ### Cardinality of `Φ_k` (`|Φ_k| = B_{2k+1}`, `main.tex:1600-1601`) -/

@[ext]
private structure BoolEquivRel (α : Type*) where
  rel : α → α → Bool
  refl : ∀ a, rel a a = true
  symm : ∀ a b, rel a b = true → rel b a = true
  trans : ∀ a b c, rel a b = true → rel b c = true → rel a c = true

private instance instFintypeBoolEquivRel {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype (BoolEquivRel α) :=
  Fintype.ofEquiv
    { r : α → α → Bool //
      (∀ a, r a a = true) ∧ (∀ a b, r a b = true → r b a = true) ∧
      (∀ a b c, r a b = true → r b c = true → r a c = true) }
    { toFun := fun s => ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩
      invFun := fun r => ⟨r.rel, r.refl, r.symm, r.trans⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def boolEquivRelCongr {α β : Type*} (e : α ≃ β) :
    BoolEquivRel α ≃ BoolEquivRel β where
  toFun r :=
    { rel := fun a b => r.rel (e.symm a) (e.symm b)
      refl := fun _ => r.refl _
      symm := fun _ _ h => r.symm _ _ h
      trans := fun _ _ _ h1 h2 => r.trans _ _ _ h1 h2 }
  invFun r :=
    { rel := fun a b => r.rel (e a) (e b)
      refl := fun _ => r.refl _
      symm := fun _ _ h => r.symm _ _ h
      trans := fun _ _ _ h1 h2 => r.trans _ _ _ h1 h2 }
  left_inv r := by ext a b; simp
  right_inv r := by ext a b; simp

private lemma card_boolEquivRel_fin :
    ∀ n : ℕ, Fintype.card (BoolEquivRel (Fin n)) = Nat.bell n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Nat.bell_zero, Fintype.card_eq_one_iff]
      refine ⟨⟨fun _ _ => true, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, ?_⟩
      intro r
      ext a
      exact Fin.elim0 a
    | succ m =>
      rw [Nat.bell_succ]
      let f : BoolEquivRel (Fin (m + 1)) →
          Σ s : Finset (Fin m), BoolEquivRel {x : Fin m // x ∉ s} := fun r =>
        let s : Finset (Fin m) :=
          Finset.univ.filter (fun x => r.rel (Fin.castSucc x) (Fin.last m) = true)
        ⟨s,
          { rel := fun a b => r.rel (Fin.castSucc a.1) (Fin.castSucc b.1)
            refl := fun _ => r.refl _
            symm := fun _ _ h => r.symm _ _ h
            trans := fun _ _ _ h1 h2 => r.trans _ _ _ h1 h2 }⟩
      let g : (Σ s : Finset (Fin m), BoolEquivRel {x : Fin m // x ∉ s}) →
          BoolEquivRel (Fin (m + 1)) := fun ⟨s, r'⟩ =>
        { rel := fun a b =>
            match Fin.lastCases none some a, Fin.lastCases none some b with
            | none, none => true
            | none, some y => decide (y ∈ s)
            | some x, none => decide (x ∈ s)
            | some x, some y =>
              if hx : x ∈ s then decide (y ∈ s)
              else if hy : y ∈ s then false
              else r'.rel ⟨x, hx⟩ ⟨y, hy⟩
          refl := fun a => by
            refine Fin.lastCases ?_ ?_ a
            · simp
            · intro x
              simp only [Fin.lastCases_castSucc]
              by_cases hx : x ∈ s
              · simp [hx]
              · simp [hx, r'.refl]
          symm := fun a b => by
            refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
            · simp
            · intro y; simp
            · intro x; simp
            · intro x y
              simp only [Fin.lastCases_castSucc]
              by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
              · simp [hx, hy]
              · simp [hx, hy]
              · simp [hx, hy]
              · simp only [hx, hy, ↓reduceDIte]
                exact fun h => r'.symm _ _ h
          trans := fun a b c => by
            refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b <;>
              refine Fin.lastCases ?_ ?_ c
            · simp
            · intro z; simp
            · intro y; simp
            · intro y z
              simp only [Fin.lastCases_castSucc]
              by_cases hy : y ∈ s <;> by_cases hz : z ∈ s <;> simp [hy, hz]
            · intro x; simp
            · intro x z
              simp only [Fin.lastCases_castSucc]
              by_cases hx : x ∈ s <;> by_cases hz : z ∈ s <;> simp [hx, hz]
            · intro x y
              simp only [Fin.lastCases_castSucc]
              by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx, hy]
            · intro x y z
              simp only [Fin.lastCases_castSucc]
              by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> by_cases hz : z ∈ s
              · simp [hx, hy, hz]
              · simp [hx, hy, hz]
              · simp [hx, hy, hz]
              · simp [hx, hy, hz]
              · simp [hx, hy, hz]
              · simp [hx, hy, hz]
              · simp [hx, hy, hz]
              · simp only [hx, hy, hz, ↓reduceDIte]
                exact fun h1 h2 => r'.trans _ _ _ h1 h2 }
      have heq : BoolEquivRel (Fin (m + 1)) ≃
          Σ s : Finset (Fin m), BoolEquivRel {x : Fin m // x ∉ s} :=
        { toFun := f
          invFun := g
          left_inv := fun r => by
            ext a b
            refine Fin.lastCases ?_ (fun x => ?_) a
            · refine Fin.lastCases ?_ (fun y => ?_) b
              · simp [f, g, r.refl]
              · simp only [f, g, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                exact Bool.eq_iff_iff.mpr <| by
                  simp only [decide_eq_true_eq]
                  exact ⟨fun h => r.symm _ _ h, fun h => r.symm _ _ h⟩
            · refine Fin.lastCases ?_ (fun y => ?_) b
              · simp only [f, g, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                cases r.rel x.castSucc (Fin.last m) <;> rfl
              · simp only [f, g, Fin.lastCases_castSucc, Finset.mem_filter, Finset.mem_univ,
                  true_and]
                by_cases hx : r.rel x.castSucc (Fin.last m) = true
                · simp only [hx, ↓reduceDIte]
                  exact Bool.eq_iff_iff.mpr <| by
                    simp only [decide_eq_true_eq]
                    exact ⟨fun hy => r.trans _ _ _ hx (r.symm _ _ hy),
                      fun hxy => r.trans _ _ _ (r.symm _ _ hxy) hx⟩
                · by_cases hy : r.rel y.castSucc (Fin.last m) = true
                  · simp only [hx, hy, ↓reduceDIte]
                    exact (Bool.eq_false_iff.mpr fun hxy => hx (r.trans _ _ _ hxy hy)).symm
                  · simp [hx, hy]
          right_inv := fun ⟨s, r'⟩ => by
            have hs : Finset.univ.filter (fun x : Fin m =>
                (g ⟨s, r'⟩).rel x.castSucc (Fin.last m) = true) = s := by
              ext x
              simp [g]
            change (⟨Finset.univ.filter (fun x : Fin m =>
                (g ⟨s, r'⟩).rel x.castSucc (Fin.last m) = true), _⟩ :
                Σ t : Finset (Fin m), BoolEquivRel {x : Fin m // x ∉ t}) = ⟨s, r'⟩
            have hstep : ∀ (t : Finset (Fin m)) (ht : t = s)
                (q : BoolEquivRel {x : Fin m // x ∉ t}),
                (∀ (x y : Fin m) (hx : x ∉ t) (hy : y ∉ t) (hx' : x ∉ s) (hy' : y ∉ s),
                  q.rel ⟨x, hx⟩ ⟨y, hy⟩ = r'.rel ⟨x, hx'⟩ ⟨y, hy'⟩) →
                (⟨t, q⟩ : Σ u : Finset (Fin m), BoolEquivRel {x : Fin m // x ∉ u}) = ⟨s, r'⟩ := by
              rintro t rfl q hq
              congr 1
              ext ⟨x, hx⟩ ⟨y, hy⟩
              exact hq x y hx hy hx hy
            refine hstep _ hs _ fun x y _ _ hx' hy' => ?_
            simp [g, hx', hy'] }
      rw [Fintype.card_congr heq, Fintype.card_sigma]
      have hcard_sub : ∀ s : Finset (Fin m),
          Fintype.card (BoolEquivRel {x : Fin m // x ∉ s}) = (m - s.card).bell := by
        intro s
        have hc : Fintype.card {x : Fin m // x ∉ s} = m - s.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
        let e : {x : Fin m // x ∉ s} ≃ Fin (m - s.card) := Fintype.equivFinOfCardEq hc
        rw [Fintype.card_congr (boolEquivRelCongr e)]
        exact ih (m - s.card) (by omega)
      simp_rw [hcard_sub]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Iic m)
        (fun s _ => Finset.mem_Iic.mpr (by simpa using Finset.card_le_univ s))]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hconst : ∑ x ∈ Finset.univ.filter (fun s : Finset (Fin m) => s.card = i),
          (m - x.card).bell =
          (Finset.univ.filter (fun s : Finset (Fin m) => s.card = i)).card * (m - i).bell := by
        calc
          ∑ x ∈ Finset.univ.filter (fun s : Finset (Fin m) => s.card = i), (m - x.card).bell =
              ∑ _x ∈ Finset.univ.filter (fun s : Finset (Fin m) => s.card = i), (m - i).bell :=
            Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
          _ = (Finset.univ.filter (fun s : Finset (Fin m) => s.card = i)).card * (m - i).bell := by
            rw [Finset.sum_const, smul_eq_mul]
      rw [hconst]
      congr 1
      have hpow : Finset.univ.filter (fun s : Finset (Fin m) => s.card = i) =
          Finset.powersetCard i (Finset.univ : Finset (Fin m)) := by
        ext s
        simp [Finset.mem_powersetCard]
      rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact Bell-number cardinality `|Φ_k| = B_{2k+1}` (`main.tex:1600`). -/
theorem card_regEquivRel_eq_bell (k : ℕ) :
    Fintype.card (RegEquivRel k) = Nat.bell (2 * k + 1) := by
  let e₁ : RegEquivRel k ≃ BoolEquivRel (RegSym k) :=
    { toFun := fun φ => ⟨φ.rel, φ.refl, φ.symm, φ.trans⟩
      invFun := fun r => ⟨r.rel, r.refl, r.symm, r.trans⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr (e₁.trans (boolEquivRelCongr (RegSym.equivFin k))), card_boolEquivRel_fin]

/-- Elementary exponential upper bound `|Φ_k| ≤ (2k + 1)^(2k + 1)` witnessing
`|Φ_k| = 2^{O(k log k)}` (`main.tex:1600-1601`). -/
theorem card_regEquivRel_le_pow (k : ℕ) :
    Fintype.card (RegEquivRel k) ≤ (2 * k + 1) ^ (2 * k + 1) := by
  classical
  let rep : RegEquivRel k → (RegSym k → RegSym k) := fun φ a =>
    let e := RegSym.equivFin k
    let S : Finset (Fin (2 * k + 1)) :=
      Finset.univ.filter (fun j => φ.rel a (e.symm j) = true)
    have hne : S.Nonempty := ⟨e a, by simp [S, φ.refl]⟩
    e.symm (S.min' hne)
  have hinj : Function.Injective rep := by
    intro φ₁ φ₂ h
    ext a b
    have hrep : ∀ (φ : RegEquivRel k) (x y : RegSym k),
        φ.rel x y = true ↔ rep φ x = rep φ y := by
      intro φ x y
      let e := RegSym.equivFin k
      let Sx : Finset (Fin (2 * k + 1)) :=
        Finset.univ.filter (fun j => φ.rel x (e.symm j) = true)
      let Sy : Finset (Fin (2 * k + 1)) :=
        Finset.univ.filter (fun j => φ.rel y (e.symm j) = true)
      have hnex : Sx.Nonempty := ⟨e x, by simp [Sx, φ.refl]⟩
      have hney : Sy.Nonempty := ⟨e y, by simp [Sy, φ.refl]⟩
      constructor
      · intro hxy
        have hS : Sx = Sy := by
          ext j
          simp only [Sx, Sy, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h1 => φ.trans _ _ _ (φ.symm _ _ hxy) h1,
            fun h2 => φ.trans _ _ _ hxy h2⟩
        change e.symm (Sx.min' hnex) = e.symm (Sy.min' hney)
        congr 1
        simp [hS]
      · intro heq
        have hmx : φ.rel x (rep φ x) = true := by
          have hm := Sx.min'_mem hnex
          simpa [Sx] using hm
        have hmy : φ.rel y (rep φ y) = true := by
          have hm := Sy.min'_mem hney
          simpa [Sy] using hm
        rw [heq] at hmx
        exact φ.trans _ _ _ hmx (φ.symm _ _ hmy)
    exact Bool.eq_iff_iff.mpr <| by
      rw [hrep φ₁ a b, hrep φ₂ a b, h]
  calc
    Fintype.card (RegEquivRel k) ≤ Fintype.card (RegSym k → RegSym k) :=
      Fintype.card_le_of_injective rep hinj
    _ = (2 * k + 1) ^ (2 * k + 1) := by
      rw [Fintype.card_fun, RegSym.card]

end Papers.arxiv_2203_11826
