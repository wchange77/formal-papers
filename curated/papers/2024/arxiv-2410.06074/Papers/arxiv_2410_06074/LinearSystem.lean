module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Dingling Yao, Adeel Pervez, Dan
   Alistarh, Francesco Locatello, "Scalable Mechanistic Neural Networks for Differential
   Equations and Machine Learning", arXiv:2410.06074 (v1), https://arxiv.org/abs/2410.06074v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# S-MNN Overdetermined Linear System and Block-Tridiagonal Definitions (`arXiv:2410.06074v1`)

Formalization of the overdetermined linear system formulation and block-tridiagonal matrix and
right-hand side definitions for Scalable Mechanistic Neural Networks (S-MNN):

1. **Overdetermined linear system `A y = b` and diagonal weight matrix `W` (`Section 3.1`,
   `Appendix A.1`)**:
   `SmnnRow`, `SmnnCol`, `smnnColEquiv`, cardinality formulas `card_smnnRow` and `card_smnnCol`,
   overdetermination `card_smnnCol_lt_card_smnnRow`, system matrix `smnnA`, right-hand side
   `smnnB`, square-root weight vector `smnnSqrtWeightVec`, weight vector `smnnWeightVec`,
   diagonal weight matrices `smnnW` and `smnnSqrtW`, trajectory vector `smnnY`, and row-wise
   equivalence `smnnA_mulVec_eq_smnnB_iff` to the governing, initial-value, forward-smoothness,
   and backward-smoothness equations.
2. **Block-tridiagonal matrix and right-hand side blocks (`Appendix A.2`)**:
   `blockC`, `vecD`, `blockU`, `vecU`, `factorialUpperMat`, `stepDiagPos`, `stepDiagNeg`,
   `stepDiagSq`, `smoothDiagBlock`, `smoothOffDiagBlock`, `blockRepeatDiag`, `smoothBlockDiag`,
   `smnnMBlock`, `smnnNBlock`, `smnnBetaBlock`, and `smnnBetaVec`.

The assembly theorems `Aᵀ W A = M`, `Aᵀ W b = β`, positive definiteness, and weighted
least-squares solver integration are established in `Papers.arxiv_2410_06074.NormalEquations`.

## Main declarations

* `SmnnRow`, `SmnnCol`, `smnnColEquiv`, `card_smnnRow`, `card_smnnCol`,
  `card_smnnCol_lt_card_smnnRow`.
* `smnnA`, `smnnB`, `smnnSqrtWeightVec`, `smnnWeightVec`, `smnnW`, `smnnSqrtW`, `smnnY`,
  `smnnA_mulVec_gov`, `smnnA_mulVec_init`, `smnnA_mulVec_sf`, `smnnA_mulVec_sb`,
  `smnnA_mulVec_eq_smnnB_iff`.
* `blockC`, `vecD`, `blockU`, `vecU`, `factorialUpperMat`, `stepDiagPos`, `stepDiagNeg`,
  `stepDiagSq`, `smoothDiagBlock`, `smoothOffDiagBlock`, `blockRepeatDiag`, `smoothBlockDiag`,
  `smnnMBlock`, `smnnNBlock`, `smnnBetaBlock`, `smnnBetaVec`.

## Source correspondence

Corresponds to `arXiv:2410.06074v1` (`main.tex`), Section 3.1 and Appendix A:
* `\label{eq:constraints_eq}`,
  `\label{eq:constraints_sb}`: `smnnA_mulVec_gov`, `smnnA_mulVec_init`, `smnnA_mulVec_sf`,
  `smnnA_mulVec_sb`, `smnnA_mulVec_eq_smnnB_iff`.
* `\label{eq:mn}`: `SmnnRow`, `SmnnCol`, `card_smnnRow`, `card_smnnCol`,
  `card_smnnCol_lt_card_smnnRow`.
* `\label{appendix:define_abwy}`: `smnnA`, `smnnB`, `smnnWeightVec`, `smnnW`, `smnnY`.
* `\label{appendix:compute_m_and_beta}`: `blockC`, `vecD`, `blockU`, `vecU`, `factorialUpperMat`,
  `stepDiagPos`, `stepDiagNeg`, `stepDiagSq`, `smoothDiagBlock`, `smoothOffDiagBlock`,
  `smoothBlockDiag`, `smnnMBlock`, `smnnNBlock`, `smnnBetaBlock`, `smnnBetaVec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_06074

open Matrix
open scoped Matrix

/-! ### 1. Overdetermined Linear System `A y = b` and Diagonal Weight Matrix `W` -/

section LinearSystemDefs

/-- Row index type of the S-MNN overdetermined linear system `A y = b` (`eq:mn`, Appendix A.1). -/
abbrev SmnnRow (T V Q R T_init R_init : ℕ) : Type :=
  (Fin T × Fin Q) ⊕
  (Fin T_init × (Fin V × Fin (R_init + 1))) ⊕
  (Fin (T - 1) × (Fin V × Fin (R + 1))) ⊕
  (Fin (T - 1) × (Fin V × Fin (R + 1)))

/-- Column index type of the S-MNN overdetermined linear system (`eq:mn`, Appendix A.1):
`Fin T × (Fin V × Fin (R + 1))`. -/
abbrev SmnnCol (T V R : ℕ) : Type :=
  Fin T × (Fin V × Fin (R + 1))

/-- Equivalence between `SmnnCol T V R` and the block-tridiagonal index
`Fin T × Fin (V * (R + 1))` from `BlockTridiagSolver.lean`. -/
@[expose] def smnnColEquiv (T V R : ℕ) : SmnnCol T V R ≃ Fin T × Fin (V * (R + 1)) :=
  (Equiv.refl (Fin T)).prodCongr finProdFinEquiv

/-- Total number of rows `m = T * Q + T_init * V * (R_init + 1) + 2 * (T - 1) * V * (R + 1)`
(`eq:mn`). -/
theorem card_smnnRow (T V Q R T_init R_init : ℕ) :
    Fintype.card (SmnnRow T V Q R T_init R_init) =
      T * Q + T_init * V * (R_init + 1) + 2 * (T - 1) * V * (R + 1) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Total number of columns `n = T * V * (R + 1)` (`eq:mn`). -/
theorem card_smnnCol (T V R : ℕ) :
    Fintype.card (SmnnCol T V R) = T * V * (R + 1) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- Overdetermination (`n < m`) whenever `2 ≤ T` and `1 ≤ Q` (`eq:mn`). -/
theorem card_smnnCol_lt_card_smnnRow {T V Q R T_init R_init : ℕ}
    (hT : 2 ≤ T) (hQ : 1 ≤ Q) :
    Fintype.card (SmnnCol T V R) < Fintype.card (SmnnRow T V Q R T_init R_init) := by
  rw [card_smnnCol, card_smnnRow]
  have h1 : 1 ≤ T * Q := Nat.mul_pos (by omega) (by omega)
  have h2 : T ≤ 2 * (T - 1) := by omega
  have h3 : T * V * (R + 1) ≤ 2 * (T - 1) * V * (R + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  omega

/-- System matrix `A ∈ ℝ^{m × n}` of the S-MNN overdetermined linear system (`Appendix A.1`). -/
@[expose] noncomputable def smnnA (T_init R_init : ℕ) {T V Q R : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) :
    Matrix (SmnnRow T V Q R T_init R_init) (SmnnCol T V R) ℝ :=
  Matrix.of fun row (t', (v', r')) ↦
    match row with
    | Sum.inl (t, q) => if t = t' then c t q v' r' else 0
    | Sum.inr (Sum.inl (t_i, (v_i, r_i))) =>
        if t'.1 = t_i.1 ∧ v' = v_i ∧ r'.1 = r_i.1 then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl (t, (v, r)))) =>
        if t'.1 = t.1 ∧ v' = v ∧ r ≤ r' then
          (s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)
        else if t'.1 = t.1 + 1 ∧ v' = v ∧ r' = r then -1
        else 0
    | Sum.inr (Sum.inr (Sum.inr (t, (v, r)))) =>
        if t'.1 = t.1 ∧ v' = v ∧ r' = r then -1
        else if t'.1 = t.1 + 1 ∧ v' = v ∧ r ≤ r' then
          (-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)
        else 0

theorem smnnA_def (T_init R_init : ℕ) {T V Q R : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ) :
    smnnA T_init R_init c s =
      Matrix.of fun row (t', (v', r')) ↦
        match row with
        | Sum.inl (t, q) => if t = t' then c t q v' r' else 0
        | Sum.inr (Sum.inl (t_i, (v_i, r_i))) =>
            if t'.1 = t_i.1 ∧ v' = v_i ∧ r'.1 = r_i.1 then 1 else 0
        | Sum.inr (Sum.inr (Sum.inl (t, (v, r)))) =>
            if t'.1 = t.1 ∧ v' = v ∧ r ≤ r' then
              (s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)
            else if t'.1 = t.1 + 1 ∧ v' = v ∧ r' = r then -1
            else 0
        | Sum.inr (Sum.inr (Sum.inr (t, (v, r)))) =>
            if t'.1 = t.1 ∧ v' = v ∧ r' = r then -1
            else if t'.1 = t.1 + 1 ∧ v' = v ∧ r ≤ r' then
              (-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)
            else 0 := rfl

@[simp] theorem smnnA_apply_gov (T_init R_init : ℕ) {T V Q R : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (t : Fin T) (q : Fin Q) (t' : Fin T) (v' : Fin V) (r' : Fin (R + 1)) :
    smnnA T_init R_init c s (Sum.inl (t, q)) (t', (v', r')) =
      if t = t' then c t q v' r' else 0 := rfl

@[simp] theorem smnnA_apply_init (T_init R_init : ℕ) {T V Q R : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (t_i : Fin T_init) (v_i : Fin V) (r_i : Fin (R_init + 1))
    (t' : Fin T) (v' : Fin V) (r' : Fin (R + 1)) :
    smnnA T_init R_init c s (Sum.inr (Sum.inl (t_i, (v_i, r_i)))) (t', (v', r')) =
      if t'.1 = t_i.1 ∧ v' = v_i ∧ r'.1 = r_i.1 then 1 else 0 := rfl

@[simp] theorem smnnA_apply_sf (T_init R_init : ℕ) {T V Q R : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (t : Fin (T - 1)) (v : Fin V) (r : Fin (R + 1))
    (t' : Fin T) (v' : Fin V) (r' : Fin (R + 1)) :
    smnnA T_init R_init c s (Sum.inr (Sum.inr (Sum.inl (t, (v, r))))) (t', (v', r')) =
      if t'.1 = t.1 ∧ v' = v ∧ r ≤ r' then
        (s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)
      else if t'.1 = t.1 + 1 ∧ v' = v ∧ r' = r then -1
      else 0 := rfl

@[simp] theorem smnnA_apply_sb (T_init R_init : ℕ) {T V Q R : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (t : Fin (T - 1)) (v : Fin V) (r : Fin (R + 1))
    (t' : Fin T) (v' : Fin V) (r' : Fin (R + 1)) :
    smnnA T_init R_init c s (Sum.inr (Sum.inr (Sum.inr (t, (v, r))))) (t', (v', r')) =
      if t'.1 = t.1 ∧ v' = v ∧ r' = r then -1
      else if t'.1 = t.1 + 1 ∧ v' = v ∧ r ≤ r' then
        (-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ)
      else 0 := rfl

/-- Right-hand side vector `b ∈ ℝ^m` of the S-MNN linear system (`Appendix A.1`). -/
@[expose] def smnnB (R : ℕ) {T V Q T_init R_init : ℕ}
    (d : Fin T → Fin Q → ℝ) (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ) :
    SmnnRow T V Q R T_init R_init → ℝ
  | Sum.inl (t, q) => d t q
  | Sum.inr (Sum.inl (t_i, (v_i, r_i))) => u t_i v_i r_i
  | Sum.inr (Sum.inr _) => 0

theorem smnnB_def (R : ℕ) {T V Q T_init R_init : ℕ}
    (d : Fin T → Fin Q → ℝ) (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ) :
    smnnB R d u = fun row ↦
      match row with
      | Sum.inl (t, q) => d t q
      | Sum.inr (Sum.inl (t_i, (v_i, r_i))) => u t_i v_i r_i
      | Sum.inr (Sum.inr _) => 0 := by
  ext row; cases row <;> rfl

@[simp] theorem smnnB_apply_gov (R : ℕ) {T V Q T_init R_init : ℕ}
    (d : Fin T → Fin Q → ℝ) (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (t : Fin T) (q : Fin Q) : smnnB R d u (Sum.inl (t, q)) = d t q := rfl

@[simp] theorem smnnB_apply_init (R : ℕ) {T V Q T_init R_init : ℕ}
    (d : Fin T → Fin Q → ℝ) (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (t_i : Fin T_init) (v_i : Fin V) (r_i : Fin (R_init + 1)) :
    smnnB R d u (Sum.inr (Sum.inl (t_i, (v_i, r_i)))) = u t_i v_i r_i := rfl

@[simp] theorem smnnB_apply_sf (R : ℕ) {T V Q T_init R_init : ℕ}
    (d : Fin T → Fin Q → ℝ) (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (t : Fin (T - 1)) (v : Fin V) (r : Fin (R + 1)) :
    smnnB R d u (Sum.inr (Sum.inr (Sum.inl (t, (v, r))))) = 0 := rfl

@[simp] theorem smnnB_apply_sb (R : ℕ) {T V Q T_init R_init : ℕ}
    (d : Fin T → Fin Q → ℝ) (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (t : Fin (T - 1)) (v : Fin V) (r : Fin (R + 1)) :
    smnnB R d u (Sum.inr (Sum.inr (Sum.inr (t, (v, r))))) = 0 := rfl

/-- Square-root diagonal weight vector `w^{1/2} ∈ ℝ^m` (`Appendix A.1`). -/
@[expose] def smnnSqrtWeightVec (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    SmnnRow T V Q R T_init R_init → ℝ
  | Sum.inl _ => w_gov
  | Sum.inr (Sum.inl _) => w_init
  | Sum.inr (Sum.inr (Sum.inl (t, (_, r)))) => w_smooth * (s t) ^ r.1
  | Sum.inr (Sum.inr (Sum.inr (t, (_, r)))) => w_smooth * (s t) ^ r.1

theorem smnnSqrtWeightVec_def (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    smnnSqrtWeightVec T V Q R T_init R_init s w_gov w_init w_smooth = fun row ↦
      match row with
      | Sum.inl _ => w_gov
      | Sum.inr (Sum.inl _) => w_init
      | Sum.inr (Sum.inr (Sum.inl (t, (_, r)))) => w_smooth * (s t) ^ r.1
      | Sum.inr (Sum.inr (Sum.inr (t, (_, r)))) => w_smooth * (s t) ^ r.1 := by
  ext row; rcases row with _ | _ | _ | _ <;> rfl

/-- Diagonal weight vector `w ∈ ℝ^m` (`Appendix A.1`). -/
@[expose] def smnnWeightVec (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    SmnnRow T V Q R T_init R_init → ℝ
  | Sum.inl _ => w_gov ^ 2
  | Sum.inr (Sum.inl _) => w_init ^ 2
  | Sum.inr (Sum.inr (Sum.inl (t, (_, r)))) => (w_smooth * (s t) ^ r.1) ^ 2
  | Sum.inr (Sum.inr (Sum.inr (t, (_, r)))) => (w_smooth * (s t) ^ r.1) ^ 2

theorem smnnWeightVec_def (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth = fun row ↦
      match row with
      | Sum.inl _ => w_gov ^ 2
      | Sum.inr (Sum.inl _) => w_init ^ 2
      | Sum.inr (Sum.inr (Sum.inl (t, (_, r)))) => (w_smooth * (s t) ^ r.1) ^ 2
      | Sum.inr (Sum.inr (Sum.inr (t, (_, r)))) => (w_smooth * (s t) ^ r.1) ^ 2 := by
  ext row; rcases row with _ | _ | _ | _ <;> rfl

@[simp] theorem smnnWeightVec_apply_gov (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) (t : Fin T) (q : Fin Q) :
    smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth (Sum.inl (t, q)) =
      w_gov ^ 2 := rfl

@[simp] theorem smnnWeightVec_apply_init (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ)
    (t_i : Fin T_init) (v_i : Fin V) (r_i : Fin (R_init + 1)) :
    smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth
      (Sum.inr (Sum.inl (t_i, (v_i, r_i)))) = w_init ^ 2 := rfl

@[simp] theorem smnnWeightVec_apply_sf (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ)
    (t : Fin (T - 1)) (v : Fin V) (r : Fin (R + 1)) :
    smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth
      (Sum.inr (Sum.inr (Sum.inl (t, (v, r))))) = (w_smooth * (s t) ^ r.1) ^ 2 := rfl

@[simp] theorem smnnWeightVec_apply_sb (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ)
    (t : Fin (T - 1)) (v : Fin V) (r : Fin (R + 1)) :
    smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth
      (Sum.inr (Sum.inr (Sum.inr (t, (v, r))))) = (w_smooth * (s t) ^ r.1) ^ 2 := rfl

theorem smnnSqrtWeightVec_sq (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ)
    (row : SmnnRow T V Q R T_init R_init) :
    (smnnSqrtWeightVec T V Q R T_init R_init s w_gov w_init w_smooth row) ^ 2 =
      smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth row := by
  rcases row with _ | _ | _ | _ <;> rfl

theorem smnnWeightVec_nonneg (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ)
    (row : SmnnRow T V Q R T_init R_init) :
    0 ≤ smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth row := by
  rw [← smnnSqrtWeightVec_sq]; exact sq_nonneg _

/-- Diagonal weight matrix `W = diag(w) ∈ ℝ^{m × m}` (`Appendix A.1`). -/
@[expose] noncomputable def smnnW (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    Matrix (SmnnRow T V Q R T_init R_init) (SmnnRow T V Q R T_init R_init) ℝ :=
  let _ := Classical.decEq (SmnnRow T V Q R T_init R_init)
  Matrix.diagonal (smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth)

theorem smnnW_def (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    smnnW T V Q R T_init R_init s w_gov w_init w_smooth =
      let _ := Classical.decEq (SmnnRow T V Q R T_init R_init)
      Matrix.diagonal (smnnWeightVec T V Q R T_init R_init s w_gov w_init w_smooth) := rfl

/-- Square-root diagonal weight matrix `W^{1/2} = diag(w^{1/2}) ∈ ℝ^{m × m}`. -/
@[expose] noncomputable def smnnSqrtW (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    Matrix (SmnnRow T V Q R T_init R_init) (SmnnRow T V Q R T_init R_init) ℝ :=
  let _ := Classical.decEq (SmnnRow T V Q R T_init R_init)
  Matrix.diagonal (smnnSqrtWeightVec T V Q R T_init R_init s w_gov w_init w_smooth)

theorem smnnSqrtW_def (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth =
      let _ := Classical.decEq (SmnnRow T V Q R T_init R_init)
      Matrix.diagonal (smnnSqrtWeightVec T V Q R T_init R_init s w_gov w_init w_smooth) := rfl

theorem smnnSqrtW_transpose_mul_self (T V Q R T_init R_init : ℕ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) :
    (smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth)ᵀ *
      smnnSqrtW T V Q R T_init R_init s w_gov w_init w_smooth =
      smnnW T V Q R T_init R_init s w_gov w_init w_smooth := by
  classical
  rw [smnnSqrtW_def, smnnW_def, diagonal_transpose, diagonal_mul_diagonal]
  congr 1; ext row; rw [← sq, smnnSqrtWeightVec_sq]

/-- Trajectory unknown vector `y ∈ ℝ^n` ordered by `(t, (v, r))` (`Appendix A.1`). -/
@[expose] def smnnY {T V R : ℕ} (y : Fin T → Fin V → Fin (R + 1) → ℝ) : SmnnCol T V R → ℝ
  | (t, (v, r)) => y t v r

theorem smnnY_def {T V R : ℕ} (y : Fin T → Fin V → Fin (R + 1) → ℝ) :
    smnnY y = fun (t, (v, r)) ↦ y t v r := by
  ext ⟨t, v, r⟩; rfl

@[simp] theorem smnnY_apply {T V R : ℕ} (y : Fin T → Fin V → Fin (R + 1) → ℝ)
    (t : Fin T) (v : Fin V) (r : Fin (R + 1)) : smnnY y (t, (v, r)) = y t v r := rfl

/-- Governing-equation row product (`eq:constraints_eq`). -/
theorem smnnA_mulVec_gov (T_init R_init : ℕ) {T V Q R : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (y : Fin T → Fin V → Fin (R + 1) → ℝ) (t : Fin T) (q : Fin Q) :
    (smnnA T_init R_init c s *ᵥ smnnY y) (Sum.inl (t, q)) =
      ∑ v : Fin V, ∑ r : Fin (R + 1), c t q v r * y t v r := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, smnnA_apply_gov, smnnY_apply,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ ht'; simp [ht'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Initial-condition row product (`eq:constraints_in`). -/
theorem smnnA_mulVec_init {T V Q R T_init R_init : ℕ}
    (hT : T_init ≤ T) (hR : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (y : Fin T → Fin V → Fin (R + 1) → ℝ)
    (t_i : Fin T_init) (v_i : Fin V) (r_i : Fin (R_init + 1)) :
    (smnnA T_init R_init c s *ᵥ smnnY y) (Sum.inr (Sum.inl (t_i, (v_i, r_i)))) =
      y (Fin.castLE hT t_i) v_i (Fin.castLE (Nat.succ_le_succ hR) r_i) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, smnnA_apply_init, smnnY_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Fin.castLE hT t_i)]
  · rw [Finset.sum_eq_single v_i]
    · rw [Finset.sum_eq_single (Fin.castLE (Nat.succ_le_succ hR) r_i)]
      · simp
      · intro r _ hr
        have hne : r.1 ≠ r_i.1 := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv; simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro t _ ht
    have hne : t.1 ≠ t_i.1 := fun h ↦ ht (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_fin_pair {T : ℕ} (a b : Fin T) (hab : a ≠ b) (f : Fin T → ℝ)
    (hf : ∀ t : Fin T, t ≠ a → t ≠ b → f t = 0) :
    ∑ t : Fin T, f t = f a + f b := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  congr 1
  rw [Finset.sum_eq_single b]
  · intro t ht htb
    rw [Finset.mem_erase] at ht
    exact hf t ht.1 htb
  · intro hb; exact absurd (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) hb

/-- Forward-smoothness row product (`eq:constraints_sf`). -/
theorem smnnA_mulVec_sf (T_init R_init : ℕ) {T V Q R : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (y : Fin T → Fin V → Fin (R + 1) → ℝ)
    (t : Fin (T - 1)) (v : Fin V) (r : Fin (R + 1)) :
    (smnnA T_init R_init c s *ᵥ smnnY y) (Sum.inr (Sum.inr (Sum.inl (t, (v, r))))) =
      (∑ r' ∈ Finset.Ici r,
        (s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ) * y ⟨t.1, by omega⟩ v r') -
        y ⟨t.1 + 1, by omega⟩ v r := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, smnnA_apply_sf, smnnY_apply]
  have hdisj : (⟨t.1, by omega⟩ : Fin T) ≠ ⟨t.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [sum_fin_pair ⟨t.1, by omega⟩ ⟨t.1 + 1, by omega⟩ hdisj]
  · simp only [sub_eq_add_neg]
    have hne : t.1 + 1 ≠ t.1 := by omega
    have hne0 : t.1 ≠ t.1 + 1 := by omega
    congr 1
    · rw [Finset.sum_eq_single v]
      · simp only [true_and, hne0, false_and, ↓reduceIte, ite_mul, zero_mul,
          ← Finset.sum_filter, Finset.filter_le_eq_Ici]
      · intro v' _ hv'; simp [hv']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hne, false_and, ↓reduceIte]
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [hr']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro v' _ hv'; simp [hv']
      · intro h; exact absurd (Finset.mem_univ _) h
  · intro t' h1 h2
    have h1' : t'.1 ≠ t.1 := fun h ↦ h1 (Fin.ext h)
    have h2' : t'.1 ≠ t.1 + 1 := fun h ↦ h2 (Fin.ext h)
    simp [h1', h2']

/-- Backward-smoothness row product (`eq:constraints_sb`). -/
theorem smnnA_mulVec_sb (T_init R_init : ℕ) {T V Q R : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ) (s : Fin (T - 1) → ℝ)
    (y : Fin T → Fin V → Fin (R + 1) → ℝ)
    (t : Fin (T - 1)) (v : Fin V) (r : Fin (R + 1)) :
    (smnnA T_init R_init c s *ᵥ smnnY y) (Sum.inr (Sum.inr (Sum.inr (t, (v, r))))) =
      (∑ r' ∈ Finset.Ici r,
        (-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ) * y ⟨t.1 + 1, by omega⟩ v r') -
        y ⟨t.1, by omega⟩ v r := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, smnnA_apply_sb, smnnY_apply]
  have hdisj : (⟨t.1, by omega⟩ : Fin T) ≠ ⟨t.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [sum_fin_pair ⟨t.1, by omega⟩ ⟨t.1 + 1, by omega⟩ hdisj]
  · rw [add_comm, sub_eq_add_neg]
    have hne : t.1 + 1 ≠ t.1 := by omega
    congr 1
    · simp only [hne, false_and, ↓reduceIte]
      rw [Finset.sum_eq_single v]
      · simp only [true_and, ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_le_eq_Ici]
      · intro v' _ hv'; simp [hv']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [hr']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro v' _ hv'; simp [hv']
      · intro h; exact absurd (Finset.mem_univ _) h
  · intro t' h1 h2
    have h1' : t'.1 ≠ t.1 := fun h ↦ h1 (Fin.ext h)
    have h2' : t'.1 ≠ t.1 + 1 := fun h ↦ h2 (Fin.ext h)
    simp [h1', h2']

/-- Equivalence of `A *ᵥ y = b` with the four S-MNN constraint systems (`eq:constraints_eq`,
`eq:constraints_in`, `eq:constraints_sf`, `eq:constraints_sb`). -/
theorem smnnA_mulVec_eq_smnnB_iff {T V Q R T_init R_init : ℕ}
    (hT : T_init ≤ T) (hR : R_init ≤ R)
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (s : Fin (T - 1) → ℝ)
    (y : Fin T → Fin V → Fin (R + 1) → ℝ) :
    smnnA T_init R_init c s *ᵥ smnnY y = smnnB R d u ↔
      (∀ (t : Fin T) (q : Fin Q),
        ∑ v : Fin V, ∑ r : Fin (R + 1), c t q v r * y t v r = d t q) ∧
      (∀ (t_i : Fin T_init) (v_i : Fin V) (r_i : Fin (R_init + 1)),
        y (Fin.castLE hT t_i) v_i (Fin.castLE (Nat.succ_le_succ hR) r_i) = u t_i v_i r_i) ∧
      (∀ (t : Fin (T - 1)) (v : Fin V) (r : Fin (R + 1)),
        y ⟨t.1 + 1, by omega⟩ v r = ∑ r' ∈ Finset.Ici r,
          (s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ) * y ⟨t.1, by omega⟩ v r') ∧
      (∀ (t : Fin (T - 1)) (v : Fin V) (r : Fin (R + 1)),
        y ⟨t.1, by omega⟩ v r = ∑ r' ∈ Finset.Ici r,
          (-s t) ^ (r'.1 - r.1) / ((r'.1 - r.1).factorial : ℝ) * y ⟨t.1 + 1, by omega⟩ v r') := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t q
      have := congrFun h (Sum.inl (t, q)); rwa [smnnA_mulVec_gov, smnnB_apply_gov] at this
    · intro t_i v_i r_i
      have := congrFun h (Sum.inr (Sum.inl (t_i, (v_i, r_i))))
      rwa [smnnA_mulVec_init hT hR, smnnB_apply_init] at this
    · intro t v r
      have := congrFun h (Sum.inr (Sum.inr (Sum.inl (t, (v, r)))))
      rw [smnnA_mulVec_sf, smnnB_apply_sf, sub_eq_zero] at this; exact this.symm
    · intro t v r
      have := congrFun h (Sum.inr (Sum.inr (Sum.inr (t, (v, r)))))
      rw [smnnA_mulVec_sb, smnnB_apply_sb, sub_eq_zero] at this; exact this.symm
  · rintro ⟨hgov, hinit, hsf, hsb⟩
    ext row
    rcases row with ⟨t, q⟩ | ⟨t_i, v_i, r_i⟩ | ⟨t, v, r⟩ | ⟨t, v, r⟩
    · rw [smnnA_mulVec_gov, smnnB_apply_gov]; exact hgov t q
    · rw [smnnA_mulVec_init hT hR, smnnB_apply_init]; exact hinit t_i v_i r_i
    · rw [smnnA_mulVec_sf, smnnB_apply_sf, sub_eq_zero]; exact (hsf t v r).symm
    · rw [smnnA_mulVec_sb, smnnB_apply_sb, sub_eq_zero]; exact (hsb t v r).symm

end LinearSystemDefs

/-! ### 2. Block-Tridiagonal Assembly `Aᵀ W A = M` and `Aᵀ W b = β` (`Appendix A.2`) -/

section BlockAssembly

/-- Governing-equation coefficient matrix `C_t ∈ ℝ^{Q × V(R+1)}` (`Appendix A.2`). -/
@[expose] def blockC {V Q R : ℕ} (c_t : Fin Q → Fin V → Fin (R + 1) → ℝ) :
    Matrix (Fin Q) (Fin (V * (R + 1))) ℝ :=
  Matrix.of fun q i ↦ let p := finProdFinEquiv.symm i; c_t q p.1 p.2

theorem blockC_def {V Q R : ℕ} (c_t : Fin Q → Fin V → Fin (R + 1) → ℝ) :
    blockC c_t = Matrix.of fun q i ↦ let p := finProdFinEquiv.symm i; c_t q p.1 p.2 := rfl

@[simp] theorem blockC_apply_finProdFinEquiv {V Q R : ℕ}
    (c_t : Fin Q → Fin V → Fin (R + 1) → ℝ) (q : Fin Q) (v : Fin V) (r : Fin (R + 1)) :
    blockC c_t q (finProdFinEquiv (v, r)) = c_t q v r := by
  simp only [blockC_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Governing-equation right-hand side vector `d_t ∈ ℝ^Q` (`Appendix A.2`). -/
@[expose] def vecD {Q : ℕ} (d_t : Fin Q → ℝ) : Fin Q → ℝ := d_t

theorem vecD_def {Q : ℕ} (d_t : Fin Q → ℝ) : vecD d_t = d_t := rfl

@[simp] theorem vecD_apply {Q : ℕ} (d_t : Fin Q → ℝ) (q : Fin Q) : vecD d_t q = d_t q := rfl

/-- Initial-value selector matrix `U_t ∈ ℝ^{V(R+1) × V(R+1)}` (`Appendix A.2`). -/
@[expose] def blockU (V R T_init R_init t : ℕ) :
    Matrix (Fin (V * (R + 1))) (Fin (V * (R + 1))) ℝ :=
  Matrix.of fun i j ↦
    let p := finProdFinEquiv.symm i
    if t < T_init ∧ p.2.1 ≤ R_init ∧ i = j then 1 else 0

theorem blockU_def (V R T_init R_init t : ℕ) :
    blockU V R T_init R_init t = Matrix.of fun i j ↦
      let p := finProdFinEquiv.symm i
      if t < T_init ∧ p.2.1 ≤ R_init ∧ i = j then 1 else 0 := rfl

@[simp] theorem blockU_apply_finProdFinEquiv (V R T_init R_init t : ℕ)
    (v : Fin V) (r : Fin (R + 1)) (v' : Fin V) (r' : Fin (R + 1)) :
    blockU V R T_init R_init t (finProdFinEquiv (v, r)) (finProdFinEquiv (v', r')) =
      if t < T_init ∧ r.1 ≤ R_init ∧ v = v' ∧ r = r' then 1 else 0 := by
  simp only [blockU_def, Matrix.of_apply, Equiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]

/-- Initial-value target vector `u_t ∈ ℝ^{V(R+1)}` (`Appendix A.2`). -/
@[expose] def vecU (V R : ℕ) {T_init R_init : ℕ}
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ) (t : ℕ) :
    Fin (V * (R + 1)) → ℝ :=
  fun i ↦
    let p := finProdFinEquiv.symm i
    if ht : t < T_init then
      if hr : p.2.1 < R_init + 1 then u ⟨t, ht⟩ p.1 ⟨p.2.1, hr⟩ else 0
    else 0

theorem vecU_def (V R : ℕ) {T_init R_init : ℕ}
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ) (t : ℕ) :
    vecU V R u t = fun i ↦
      let p := finProdFinEquiv.symm i
      if ht : t < T_init then
        if hr : p.2.1 < R_init + 1 then u ⟨t, ht⟩ p.1 ⟨p.2.1, hr⟩ else 0
      else 0 := rfl

@[simp] theorem vecU_apply_finProdFinEquiv (V R : ℕ) {T_init R_init : ℕ}
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ) (t : ℕ)
    (v : Fin V) (r : Fin (R + 1)) :
    vecU V R u t (finProdFinEquiv (v, r)) =
      if ht : t < T_init then
        if hr : r.1 < R_init + 1 then u ⟨t, ht⟩ v ⟨r.1, hr⟩ else 0
      else 0 := by
  simp only [vecU_def, Equiv.symm_apply_apply]

/-- Upper-triangular factorial matrix `F ∈ ℝ^{(R+1) × (R+1)}` (`Appendix A.2`). -/
@[expose] noncomputable def factorialUpperMat (R : ℕ) :
    Matrix (Fin (R + 1)) (Fin (R + 1)) ℝ :=
  Matrix.of fun i j ↦ if i.1 ≤ j.1 then (1 : ℝ) / ((j.1 - i.1).factorial : ℝ) else 0

theorem factorialUpperMat_def (R : ℕ) :
    factorialUpperMat R =
      Matrix.of fun i j ↦ if i.1 ≤ j.1 then (1 : ℝ) / ((j.1 - i.1).factorial : ℝ) else 0 := rfl

@[simp] theorem factorialUpperMat_apply (R : ℕ) (i j : Fin (R + 1)) :
    factorialUpperMat R i j =
      if i.1 ≤ j.1 then (1 : ℝ) / ((j.1 - i.1).factorial : ℝ) else 0 := rfl

/-- Diagonal forward step matrix `S_t^+ = diag(s_t^0, ..., s_t^R)` (`Appendix A.2`). -/
@[expose] def stepDiagPos (R : ℕ) (s_t : ℝ) : Matrix (Fin (R + 1)) (Fin (R + 1)) ℝ :=
  Matrix.diagonal fun r ↦ s_t ^ r.1

theorem stepDiagPos_def (R : ℕ) (s_t : ℝ) :
    stepDiagPos R s_t = Matrix.diagonal fun r ↦ s_t ^ r.1 := rfl

@[simp] theorem stepDiagPos_apply (R : ℕ) (s_t : ℝ) (i j : Fin (R + 1)) :
    stepDiagPos R s_t i j = if i = j then s_t ^ i.1 else 0 := by
  simp [stepDiagPos_def, Matrix.diagonal_apply]

/-- Diagonal backward step matrix `S_t^- = diag((-s_t)^0, ..., (-s_t)^R)` (`Appendix A.2`). -/
@[expose] def stepDiagNeg (R : ℕ) (s_t : ℝ) : Matrix (Fin (R + 1)) (Fin (R + 1)) ℝ :=
  Matrix.diagonal fun r ↦ (-s_t) ^ r.1

theorem stepDiagNeg_def (R : ℕ) (s_t : ℝ) :
    stepDiagNeg R s_t = Matrix.diagonal fun r ↦ (-s_t) ^ r.1 := rfl

@[simp] theorem stepDiagNeg_apply (R : ℕ) (s_t : ℝ) (i j : Fin (R + 1)) :
    stepDiagNeg R s_t i j = if i = j then (-s_t) ^ i.1 else 0 := by
  simp [stepDiagNeg_def, Matrix.diagonal_apply]

/-- Diagonal squared step matrix `S_t^2 = diag(s_t^0, s_t^2, ..., s_t^{2R})` (`Appendix A.2`). -/
@[expose] def stepDiagSq (R : ℕ) (s_t : ℝ) : Matrix (Fin (R + 1)) (Fin (R + 1)) ℝ :=
  Matrix.diagonal fun r ↦ s_t ^ (2 * r.1)

theorem stepDiagSq_def (R : ℕ) (s_t : ℝ) :
    stepDiagSq R s_t = Matrix.diagonal fun r ↦ s_t ^ (2 * r.1) := rfl

@[simp] theorem stepDiagSq_apply (R : ℕ) (s_t : ℝ) (i j : Fin (R + 1)) :
    stepDiagSq R s_t i j = if i = j then s_t ^ (2 * i.1) else 0 := by
  simp [stepDiagSq_def, Matrix.diagonal_apply]

/-- Smoothness diagonal block `S_t^* ∈ ℝ^{(R+1) × (R+1)}` (`Appendix A.2`). -/
@[expose] noncomputable def smoothDiagBlock (T R : ℕ) (s : Fin (T - 1) → ℝ) (t : Fin T) :
    Matrix (Fin (R + 1)) (Fin (R + 1)) ℝ :=
  (if ht : t.1 + 1 < T then
    (stepDiagPos R (s ⟨t.1, by omega⟩))ᵀ * (factorialUpperMat R)ᵀ *
      factorialUpperMat R * stepDiagPos R (s ⟨t.1, by omega⟩) +
      stepDiagSq R (s ⟨t.1, by omega⟩)
  else 0) +
  (if ht0 : 0 < t.1 then
    (stepDiagNeg R (s ⟨t.1 - 1, by omega⟩))ᵀ * (factorialUpperMat R)ᵀ *
      factorialUpperMat R * stepDiagNeg R (s ⟨t.1 - 1, by omega⟩) +
      stepDiagSq R (s ⟨t.1 - 1, by omega⟩)
  else 0)

theorem smoothDiagBlock_def (T R : ℕ) (s : Fin (T - 1) → ℝ) (t : Fin T) :
    smoothDiagBlock T R s t =
      (if ht : t.1 + 1 < T then
        (stepDiagPos R (s ⟨t.1, by omega⟩))ᵀ * (factorialUpperMat R)ᵀ *
          factorialUpperMat R * stepDiagPos R (s ⟨t.1, by omega⟩) +
          stepDiagSq R (s ⟨t.1, by omega⟩)
      else 0) +
      (if ht0 : 0 < t.1 then
        (stepDiagNeg R (s ⟨t.1 - 1, by omega⟩))ᵀ * (factorialUpperMat R)ᵀ *
          factorialUpperMat R * stepDiagNeg R (s ⟨t.1 - 1, by omega⟩) +
          stepDiagSq R (s ⟨t.1 - 1, by omega⟩)
      else 0) := rfl

/-- Smoothness subdiagonal block `S_t^{**} = -(S_t^+)ᵀ F S_t^+ - (S_t^-)ᵀ Fᵀ S_t^-`
(`Appendix A.2`). -/
@[expose] noncomputable def smoothOffDiagBlock (R : ℕ) (s_t : ℝ) :
    Matrix (Fin (R + 1)) (Fin (R + 1)) ℝ :=
  -((stepDiagPos R s_t)ᵀ * factorialUpperMat R * stepDiagPos R s_t) -
    (stepDiagNeg R s_t)ᵀ * (factorialUpperMat R)ᵀ * stepDiagNeg R s_t

theorem smoothOffDiagBlock_def (R : ℕ) (s_t : ℝ) :
    smoothOffDiagBlock R s_t =
      -((stepDiagPos R s_t)ᵀ * factorialUpperMat R * stepDiagPos R s_t) -
        (stepDiagNeg R s_t)ᵀ * (factorialUpperMat R)ᵀ * stepDiagNeg R s_t := rfl

/-- Block-diagonal repetition `Diag(B, ..., B) ∈ ℝ^{V(R+1) × V(R+1)}` across `V` variables. -/
@[expose] def blockRepeatDiag (V R : ℕ) (B : Matrix (Fin (R + 1)) (Fin (R + 1)) ℝ) :
    Matrix (Fin (V * (R + 1))) (Fin (V * (R + 1))) ℝ :=
  Matrix.of fun i j ↦
    let p := finProdFinEquiv.symm i
    let q := finProdFinEquiv.symm j
    if p.1 = q.1 then B p.2 q.2 else 0

theorem blockRepeatDiag_def (V R : ℕ) (B : Matrix (Fin (R + 1)) (Fin (R + 1)) ℝ) :
    blockRepeatDiag V R B = Matrix.of fun i j ↦
      let p := finProdFinEquiv.symm i
      let q := finProdFinEquiv.symm j
      if p.1 = q.1 then B p.2 q.2 else 0 := rfl

@[simp] theorem blockRepeatDiag_apply_finProdFinEquiv (V R : ℕ)
    (B : Matrix (Fin (R + 1)) (Fin (R + 1)) ℝ)
    (v : Fin V) (r : Fin (R + 1)) (v' : Fin V) (r' : Fin (R + 1)) :
    blockRepeatDiag V R B (finProdFinEquiv (v, r)) (finProdFinEquiv (v', r')) =
      if v = v' then B r r' else 0 := by
  simp only [blockRepeatDiag_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Smoothness diagonal block `S_t = Diag(S_t^*, ..., S_t^*) ∈ ℝ^{V(R+1) × V(R+1)}`
(`Appendix A.2`). -/
@[expose] noncomputable def smoothBlockDiag (T V R : ℕ) (s : Fin (T - 1) → ℝ) (t : Fin T) :
    Matrix (Fin (V * (R + 1))) (Fin (V * (R + 1))) ℝ :=
  blockRepeatDiag V R (smoothDiagBlock T R s t)

theorem smoothBlockDiag_def (T V R : ℕ) (s : Fin (T - 1) → ℝ) (t : Fin T) :
    smoothBlockDiag T V R s t = blockRepeatDiag V R (smoothDiagBlock T R s t) := rfl

/-- Diagonal block `M_t = w_gov^2 C_tᵀ C_t + w_init^2 U_t + w_smooth^2 S_t` (`Appendix A.2`). -/
@[expose] noncomputable def smnnMBlock (T_init R_init : ℕ) {T V Q R : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) (t : Fin T) :
    Matrix (Fin (V * (R + 1))) (Fin (V * (R + 1))) ℝ :=
  w_gov ^ 2 • ((blockC (c t))ᵀ * blockC (c t)) +
    w_init ^ 2 • blockU V R T_init R_init t.1 +
    w_smooth ^ 2 • smoothBlockDiag T V R s t

theorem smnnMBlock_def (T_init R_init : ℕ) {T V Q R : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (s : Fin (T - 1) → ℝ) (w_gov w_init w_smooth : ℝ) (t : Fin T) :
    smnnMBlock T_init R_init c s w_gov w_init w_smooth t =
      w_gov ^ 2 • ((blockC (c t))ᵀ * blockC (c t)) +
        w_init ^ 2 • blockU V R T_init R_init t.1 +
        w_smooth ^ 2 • smoothBlockDiag T V R s t := rfl

/-- Subdiagonal block `N_t = w_smooth^2 Diag(S_t^{**}, ..., S_t^{**})` (`Appendix A.2`). -/
@[expose] noncomputable def smnnNBlock (V : ℕ) {T R : ℕ}
    (s : Fin (T - 1) → ℝ) (w_smooth : ℝ) (t : Fin (T - 1)) :
    Matrix (Fin (V * (R + 1))) (Fin (V * (R + 1))) ℝ :=
  w_smooth ^ 2 • blockRepeatDiag V R (smoothOffDiagBlock R (s t))

theorem smnnNBlock_def (V : ℕ) {T R : ℕ}
    (s : Fin (T - 1) → ℝ) (w_smooth : ℝ) (t : Fin (T - 1)) :
    smnnNBlock V s w_smooth t =
      w_smooth ^ 2 • blockRepeatDiag V R (smoothOffDiagBlock R (s t)) := rfl

/-- Right-hand side block `β_t = w_gov^2 C_tᵀ d_t + w_init^2 u_t` (`Appendix A.2`). -/
@[expose] def smnnBetaBlock {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (w_gov w_init : ℝ) (t : Fin T) : Fin (V * (R + 1)) → ℝ :=
  w_gov ^ 2 • ((blockC (c t))ᵀ *ᵥ vecD (d t)) + w_init ^ 2 • vecU V R u t.1

theorem smnnBetaBlock_def {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (w_gov w_init : ℝ) (t : Fin T) :
    smnnBetaBlock c d u w_gov w_init t =
      w_gov ^ 2 • ((blockC (c t))ᵀ *ᵥ vecD (d t)) + w_init ^ 2 • vecU V R u t.1 := rfl

/-- Full assembled right-hand side vector `β ∈ ℝ^{T × V(R+1)}`. -/
@[expose] def smnnBetaVec {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (w_gov w_init : ℝ) : Fin T × Fin (V * (R + 1)) → ℝ :=
  fun (t, i) ↦ smnnBetaBlock c d u w_gov w_init t i

theorem smnnBetaVec_def {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (w_gov w_init : ℝ) :
    smnnBetaVec c d u w_gov w_init = fun (t, i) ↦ smnnBetaBlock c d u w_gov w_init t i := rfl

@[simp] theorem smnnBetaVec_apply {T V Q R T_init R_init : ℕ}
    (c : Fin T → Fin Q → Fin V → Fin (R + 1) → ℝ)
    (d : Fin T → Fin Q → ℝ)
    (u : Fin T_init → Fin V → Fin (R_init + 1) → ℝ)
    (w_gov w_init : ℝ) (t : Fin T) (i : Fin (V * (R + 1))) :
    smnnBetaVec c d u w_gov w_init (t, i) = smnnBetaBlock c d u w_gov w_init t i := rfl


end BlockAssembly

end Papers.arxiv_2410_06074

end
