module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Jalilian, A. Abdi, G. Hojjati, "Variable
   stepsize SDIMSIMs for ordinary differential equations", arXiv:2105.05668,
   https://arxiv.org/abs/2105.05668. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2105_05668.OrderConditions

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Variable-Stepsize SDIMSIMs of Orders $p = 1$ and $p = 2$

Explicit VS SDIMSIMs of orders $p = 1$ and $p = 2$ from Section 3 (``,
``, ``, `main.tex:581-752`) of Jalilian, Abdi, and Hojjati
(`arXiv:2105.05668`), under standard Lean axioms.

## Main declarations

- `uniformAbscissa`: uniform abscissa $c = [0, 1/(s-1), \dots, 1]^T \in \mathbb{R}^s$
  (`main.tex:585-587`).
- `vsSdimsimOrderOneParam`, `vsSdimsimOrderOne`,
  `vsSdimsimOrderOneParam_eq_of_satisfiesOrderConditions`: order-$1$ family, classification of all
  explicit rank-one order-$1$ methods, and $\overline{b} = 499/1000$ method (``,
  `main.tex:615-640`), $R(z) = 1 + z + \overline{b} z^2$, and $\mathcal{C}_1 = 10^{-3}$.
- `vsSdimsimOrderTwoParam`, `vsSdimsimOrderTwoParam_eq_of_satisfiesOrderConditions`,
  `ord2ParamP1Poly`, `ord2ParamP0Poly`: six-parameter explicit order-$2$, stage-order-$2$ family and
  classification theorem (`main.tex:642-705`), rank-one $V(\sigma)$, `\eqref{OC.Matrix}` for
  $\sigma_{n,1} \ne 0$, and $p(w, z; \sigma) = w^2 + p_1(z; \sigma) w + p_0(z; \sigma)$ with
  $\deg p_1, \deg p_0 \le 4$.
- `vsSdimsimOrderTwoWeight`, `vsSdimsimOrderTwo`: specific RK-stable order-$2$ VS SDIMSIM
  (`main.tex:706-751`), $p_0(z; \sigma) \equiv 0$, degree analysis of $p_1(z; \sigma)$,
  $p(w, z; \sigma) = w(w - \mathrm{tr}(M))$, and $\mathcal{C}_2 = 10^{-3}$.

## Source correspondence

- `main.tex` (``, `arXiv:2105.05668`): `main.tex:585-587`
  (`uniformAbscissa`), `` (`main.tex:615-640`), ``
  (`main.tex:642-752`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2105_05668

/-! ### Uniform Stage Abscissa Vector (`main.tex:585-587`) -/

/-- Uniformly spaced stage abscissa vector
$c = [0, \frac{1}{s-1}, \dots, \frac{s-2}{s-1}, 1]^T \in \mathbb{R}^s$ (`main.tex:585-587`),
defaulting to $0$ when $s \le 1$. -/
noncomputable def uniformAbscissa (s : ℕ) : Fin s → ℝ :=
  fun i ↦ if s ≤ 1 then 0 else (i : ℝ) / ((s : ℝ) - 1)

/-- Definitional unfolding of `uniformAbscissa`. -/
lemma uniformAbscissa_def (s : ℕ) :
    uniformAbscissa s = fun i : Fin s ↦ if s ≤ 1 then 0 else (i : ℝ) / ((s : ℝ) - 1) := by rfl

/-- Componentwise evaluation of `uniformAbscissa`. -/
@[simp, grind =] lemma uniformAbscissa_apply (s : ℕ) (i : Fin s) :
    uniformAbscissa s i = if s ≤ 1 then 0 else (i : ℝ) / ((s : ℝ) - 1) := by rfl

/-- For $s = 1$, `uniformAbscissa 1` is the zero vector $[0]$. -/
theorem uniformAbscissa_one (i : Fin 1) : uniformAbscissa 1 i = 0 := by simp

/-- For $s = 2$, the first abscissa is $c_0 = 0$. -/
theorem uniformAbscissa_two_zero : uniformAbscissa 2 0 = 0 := by simp

/-- For $s = 2$, the second abscissa is $c_1 = 1$. -/
theorem uniformAbscissa_two_one : uniformAbscissa 2 1 = 1 := by
  simp only [uniformAbscissa_apply, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
  norm_num

/-! ### Explicit VS SDIMSIMs of Order $p = 1$ (``, `main.tex:615-640`) -/

/-- One-parameter family of explicit one-stage, one-value VS SDIMSIMs of order $p = 1$
(`main.tex:616-637`) with $A = [0]$, $\overline{A} = [0]$, $U = [1]$, $B = [1]$,
$\overline{B} = [\overline{b}]$, $V = [1]$, and $c = [0]$. -/
noncomputable def vsSdimsimOrderOneParam (bbar : ℝ) : VSSDIMSIM 1 1 0 where
  A _ := 0
  Abar _ := 0
  U _ := 1
  B _ := 1
  Bbar _ := Matrix.of fun _ _ ↦ bbar
  V _ := 1
  c _ := uniformAbscissa 1

/-- Definitional unfolding of `vsSdimsimOrderOneParam`. -/
lemma vsSdimsimOrderOneParam_def (bbar : ℝ) :
    vsSdimsimOrderOneParam bbar =
      { A := fun _ ↦ 0, Abar := fun _ ↦ 0, U := fun _ ↦ 1, B := fun _ ↦ 1,
        Bbar := fun _ ↦ Matrix.of fun _ _ ↦ bbar, V := fun _ ↦ 1,
        c := fun _ ↦ uniformAbscissa 1 } := by rfl

/-- First-derivative stage matrix of `vsSdimsimOrderOneParam`. -/
@[simp, grind =] lemma vsSdimsimOrderOneParam_A (bbar : ℝ) (σ : Fin 0 → ℝ) :
    (vsSdimsimOrderOneParam bbar).A σ = 0 := by rfl

/-- Second-derivative stage matrix of `vsSdimsimOrderOneParam`. -/
@[simp, grind =] lemma vsSdimsimOrderOneParam_Abar (bbar : ℝ) (σ : Fin 0 → ℝ) :
    (vsSdimsimOrderOneParam bbar).Abar σ = 0 := by rfl

/-- Input-to-stage matrix of `vsSdimsimOrderOneParam`. -/
@[simp, grind =] lemma vsSdimsimOrderOneParam_U (bbar : ℝ) (σ : Fin 0 → ℝ) :
    (vsSdimsimOrderOneParam bbar).U σ = 1 := by rfl

/-- First-derivative output matrix of `vsSdimsimOrderOneParam`. -/
@[simp, grind =] lemma vsSdimsimOrderOneParam_B (bbar : ℝ) (σ : Fin 0 → ℝ) :
    (vsSdimsimOrderOneParam bbar).B σ = 1 := by rfl

/-- Entrywise second-derivative output matrix of `vsSdimsimOrderOneParam`. -/
@[simp, grind =] lemma vsSdimsimOrderOneParam_Bbar_apply (bbar : ℝ) (σ : Fin 0 → ℝ)
    (i j : Fin 1) : (vsSdimsimOrderOneParam bbar).Bbar σ i j = bbar := by rfl

/-- Propagation matrix $V$ of `vsSdimsimOrderOneParam`. -/
@[simp, grind =] lemma vsSdimsimOrderOneParam_V (bbar : ℝ) (σ : Fin 0 → ℝ) :
    (vsSdimsimOrderOneParam bbar).V σ = 1 := by rfl

/-- Stage abscissa vector of `vsSdimsimOrderOneParam`. -/
@[simp, grind =] lemma vsSdimsimOrderOneParam_c (bbar : ℝ) (σ : Fin 0 → ℝ) :
    (vsSdimsimOrderOneParam bbar).c σ = uniformAbscissa 1 := by rfl

/-- Every member of `vsSdimsimOrderOneParam` is an explicit VS SDIMSIM. -/
theorem vsSdimsimOrderOneParam_isExplicit (bbar : ℝ) :
    (vsSdimsimOrderOneParam bbar).IsExplicit := by
  rw [VSSDIMSIM.isExplicit_def]
  intro σ i j _
  simp

/-- Every member of `vsSdimsimOrderOneParam` has rank-one propagation matrix $V = e v^T$ with
$v = [1]^T$ and $v^T e = 1$. -/
theorem vsSdimsimOrderOneParam_hasRankOneV (bbar : ℝ) :
    (vsSdimsimOrderOneParam bbar).HasRankOneV (fun _ _ ↦ 1) := by
  rw [VSSDIMSIM.hasRankOneV_def]
  intro σ
  refine ⟨?_, by simp⟩
  ext i j; fin_cases i; fin_cases j; simp [Matrix.vecMulVec_apply]

/-- Every member of `vsSdimsimOrderOneParam` satisfies the order-$p = 1$ and stage-order-$q = 1$
matrix conditions `\eqref{OC.Matrix}` with $\beta = [1]$ for every $\sigma$. -/
theorem vsSdimsimOrderOneParam_satisfiesOrderConditions (bbar : ℝ) (σ : Fin 0 → ℝ) :
    (vsSdimsimOrderOneParam bbar).SatisfiesOrderConditions 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) σ := by
  rw [VSSDIMSIM.satisfiesOrderConditions_def]
  dsimp only
  rw [nilpotentShiftMatrix_pow_succ_eq_zero 1, vsSdimsimOrderOneParam_A,
    vsSdimsimOrderOneParam_Abar, vsSdimsimOrderOneParam_U, vsSdimsimOrderOneParam_B,
    vsSdimsimOrderOneParam_V, vsSdimsimOrderOneParam_c]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · ext i μ
    simp only [stageTaylorMatrix_apply, pastHistoryTaylorMatrix_apply, uniformAbscissa_one,
      Finset.sum_filter, Fin.sum_univ_zero, neg_zero]
  · ext i μ
    simp only [Matrix.add_apply, stageTaylorMatrix_mul_nilpotentShiftMatrix,
      futureHistoryTaylorMatrix_apply, pastHistoryTaylorMatrix_apply, uniformAbscissa_one,
      Finset.sum_filter, Fin.sum_univ_zero, neg_zero]
    fin_cases i; fin_cases μ <;> norm_num [Nat.factorial]

/-- The scalar stability function $M(z; \sigma)_{0,0} = R(z) = 1 + z + \overline{b} z^2$ of
`vsSdimsimOrderOneParam bbar` (`main.tex:639`). -/
theorem vsSdimsimOrderOneParam_propagationMatrix_apply (bbar : ℝ) (z : ℂ) (σ : Fin 0 → ℝ) :
    (vsSdimsimOrderOneParam bbar).propagationMatrix z σ 0 0 = 1 + (bbar : ℂ) * z ^ 2 + z := by
  have hpencil : (vsSdimsimOrderOneParam bbar).stageStabilityPencil z σ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [VSSDIMSIM.stageStabilityPencil_def]
  have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one _)
  rw [VSSDIMSIM.propagationMatrix_def, hpencil, hinv]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Fin.sum_univ_one, Fin.isValue, vsSdimsimOrderOneParam_V, vsSdimsimOrderOneParam_B,
    vsSdimsimOrderOneParam_Bbar_apply, vsSdimsimOrderOneParam_U, Matrix.one_apply_eq,
    Complex.ofReal_one]
  ring

/-- Specific explicit order-$p = 1$ VS SDIMSIM with $\overline{b} = 499 / 1000$ (`main.tex:640`).
-/
noncomputable def vsSdimsimOrderOne : VSSDIMSIM 1 1 0 :=
  vsSdimsimOrderOneParam (499 / 1000)

/-- Definitional unfolding of `vsSdimsimOrderOne`. -/
lemma vsSdimsimOrderOne_def :
    vsSdimsimOrderOne = vsSdimsimOrderOneParam (499 / 1000) := by rfl

/-- `vsSdimsimOrderOne` is an explicit VS SDIMSIM. -/
theorem vsSdimsimOrderOne_isExplicit : vsSdimsimOrderOne.IsExplicit :=
  vsSdimsimOrderOneParam_isExplicit (499 / 1000)

/-- `vsSdimsimOrderOne` has rank-one propagation matrix $V = e v^T$ with $v = [1]^T$. -/
theorem vsSdimsimOrderOne_hasRankOneV : vsSdimsimOrderOne.HasRankOneV (fun _ _ ↦ 1) :=
  vsSdimsimOrderOneParam_hasRankOneV (499 / 1000)

/-- `vsSdimsimOrderOne` satisfies the order-$p = 1$ matrix conditions `\eqref{OC.Matrix}` with
$\beta = [1]$. -/
theorem vsSdimsimOrderOne_satisfiesOrderConditions (σ : Fin 0 → ℝ) :
    vsSdimsimOrderOne.SatisfiesOrderConditions 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) σ :=
  vsSdimsimOrderOneParam_satisfiesOrderConditions (499 / 1000) σ

/-- Stability function $R(z) = 1 + z + \frac{499}{1000} z^2$ of `vsSdimsimOrderOne`
(`main.tex:639-640`). -/
theorem vsSdimsimOrderOne_propagationMatrix_apply (z : ℂ) (σ : Fin 0 → ℝ) :
    vsSdimsimOrderOne.propagationMatrix z σ 0 0 = 1 + (499 / 1000 : ℂ) * z ^ 2 + z := by
  simpa [vsSdimsimOrderOne_def] using
    vsSdimsimOrderOneParam_propagationMatrix_apply (499 / 1000) z σ

/-- Principal local truncation error coefficient $\phi_1(\sigma)_0 = 1 / 1000$ of
`vsSdimsimOrderOne`, yielding $\mathcal{C}_1 = 10^{-3}$ (`main.tex:639-640`). -/
theorem vsSdimsimOrderOne_lteCoeff (σ : Fin 0 → ℝ) :
    (vsSdimsimOrderOne.lteCoeff 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) σ) 0 = 1 / 1000 := by
  rw [VSSDIMSIM.lteCoeff_apply, vsSdimsimOrderOne_def]
  simp only [one_ne_zero, ↓reduceIte, Fin.sum_univ_succ, Fin.sum_univ_zero,
    futureHistoryTaylorCol_apply, pastHistoryTaylorCol_apply, stageTaylorCol_apply,
    vsSdimsimOrderOneParam_B, vsSdimsimOrderOneParam_Bbar_apply, vsSdimsimOrderOneParam_V,
    vsSdimsimOrderOneParam_c, uniformAbscissa_one, Matrix.one_apply_eq, Fin.isValue, Fin.val_zero]
  norm_num [Nat.factorial]

/-- Principal local truncation error coefficient $\phi_1(\sigma)_0 = 1/2 - \overline{b}$ for
every member of `vsSdimsimOrderOneParam` (`main.tex:639-640`). -/
theorem vsSdimsimOrderOneParam_lteCoeff (bbar : ℝ) (σ : Fin 0 → ℝ) :
    (vsSdimsimOrderOneParam bbar).lteCoeff 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) σ 0 =
      1 / 2 - bbar := by
  rw [VSSDIMSIM.lteCoeff_apply]
  simp only [one_ne_zero, ↓reduceIte, Fin.sum_univ_succ, Fin.sum_univ_zero,
    futureHistoryTaylorCol_apply, pastHistoryTaylorCol_apply, stageTaylorCol_apply,
    vsSdimsimOrderOneParam_B, vsSdimsimOrderOneParam_Bbar_apply, vsSdimsimOrderOneParam_V,
    vsSdimsimOrderOneParam_c, uniformAbscissa_one, Matrix.one_apply_eq, Fin.isValue, Fin.val_zero]
  norm_num [Nat.factorial]

/-- The error-constant condition $\phi_1(\sigma)_0 = 1/1000$ uniquely determines
$\overline{b} = 499/1000$ within `vsSdimsimOrderOneParam` (`main.tex:639-640`). -/
theorem vsSdimsimOrderOneParam_lteCoeff_eq_iff (bbar : ℝ) (σ : Fin 0 → ℝ) :
    (vsSdimsimOrderOneParam bbar).lteCoeff 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) σ 0 = 1 / 1000 ↔
      bbar = 499 / 1000 := by
  rw [vsSdimsimOrderOneParam_lteCoeff]
  constructor <;> intro h <;> linarith

/-- Classification of explicit one-stage, one-value VS SDIMSIMs of order $p = 1$ with rank-one
propagation matrix $V$ and abscissa $c = [0]$ (``, `main.tex:616-637`): every
such method coincides at $\sigma$ with `vsSdimsimOrderOneParam (M.Bbar σ 0 0)`. -/
theorem vsSdimsimOrderOneParam_eq_of_satisfiesOrderConditions
    (M : VSSDIMSIM 1 1 0) (v : (Fin 0 → ℝ) → (Fin 1 → ℝ)) (σ : Fin 0 → ℝ)
    (hExp : M.IsExplicit) (hV : M.HasRankOneV v)
    (hc : M.c σ = uniformAbscissa 1)
    (hoc : M.SatisfiesOrderConditions 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) σ) :
    M.A σ = (vsSdimsimOrderOneParam (M.Bbar σ 0 0)).A σ ∧
      M.Abar σ = (vsSdimsimOrderOneParam (M.Bbar σ 0 0)).Abar σ ∧
      M.U σ = (vsSdimsimOrderOneParam (M.Bbar σ 0 0)).U σ ∧
      M.B σ = (vsSdimsimOrderOneParam (M.Bbar σ 0 0)).B σ ∧
      M.Bbar σ = (vsSdimsimOrderOneParam (M.Bbar σ 0 0)).Bbar σ ∧
      M.V σ = (vsSdimsimOrderOneParam (M.Bbar σ 0 0)).V σ ∧
      M.c σ = (vsSdimsimOrderOneParam (M.Bbar σ 0 0)).c σ := by
  rw [VSSDIMSIM.isExplicit_def] at hExp
  rw [VSSDIMSIM.hasRankOneV_def] at hV
  have hocVec := (M.cor_OC_Matrix 1 1 σ).mp hoc
  have hC0 := congr_fun (hocVec 0).1 0
  have hCh1 := congr_fun (hocVec 1).2 0
  simp only [Fin.isValue, Fin.val_zero, stageOrderErrorVec_zero_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.one_apply_eq, add_zero, mul_one,
    Pi.zero_apply, sub_eq_zero] at hC0
  simp only [Fin.isValue, Fin.val_one, outputOrderErrorVec_one_apply,
    Matrix.one_apply_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_filter,
    Fin.val_zero, add_zero, Pi.zero_apply] at hCh1
  norm_num at hCh1
  have hB00 : M.B σ 0 0 = 1 := by linarith
  rcases hExp σ 0 0 le_rfl with ⟨hA00, hAbar00⟩
  rcases hV σ with ⟨hVσ, hvσ⟩
  rw [Fin.sum_univ_one] at hvσ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [hA00]
  · ext i j; fin_cases i; fin_cases j; simp [hAbar00]
  · ext i j; fin_cases i; fin_cases j; simp [← hC0]
  · ext i j; fin_cases i; fin_cases j; simp [hB00]
  · ext i j; fin_cases i; fin_cases j; simp
  · ext i j; fin_cases i; fin_cases j; simp [hVσ, Matrix.vecMulVec_apply, hvσ]
  · simp [hc]

/-! ### Explicit VS SDIMSIMs of Order $p = 2$ (``, `main.tex:642-752`) -/

private lemma mat2_apply (a b c d : ℝ) (i j : Fin 2) :
    (![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) ℝ) i j =
      if (i : ℕ) = 0 then (if (j : ℕ) = 0 then a else b)
      else (if (j : ℕ) = 0 then c else d) := by
  fin_cases i <;> fin_cases j <;> simp

private lemma uniformAbscissa_two_if (i : Fin 2) :
    uniformAbscissa 2 i = if (i : ℕ) = 0 then 0 else 1 := by
  fin_cases i
  · simp
  · rw [uniformAbscissa_apply]
    dsimp
    norm_num

/-- Six-parameter family of explicit two-stage, two-value VS SDIMSIMs of order $p = 2$ and
stage order $q = 2$ on $\rho = 1$ past stepsize ratio with abscissa vector $c = [0, 1]^T$
(`main.tex:644-691`), parameterized by $\overline{a}_{21}$, $\overline{b}_{11}$,
$\overline{b}_{12}$, $\overline{b}_{21}$, $\overline{b}_{22}$, and $v_1$. -/
noncomputable def vsSdimsimOrderTwoParam
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) : VSSDIMSIM 2 2 1 where
  A σ := ![![0, 0], ![(σ 0 + 1 - 2 * a21bar σ) / σ 0, 0]]
  Abar σ := ![![0, 0], ![a21bar σ, 0]]
  U σ :=
    let u21 := (-1 + 2 * a21bar σ + (σ 0) ^ 2) / (σ 0) ^ 2
    ![![1, 0], ![u21, 1 - u21]]
  B σ :=
    let s0 := σ 0
    ![![1 / 2 + b11bar σ + b12bar σ + (1 / 2) * s0 ^ 2 - (1 / 2) * s0 ^ 2 * v1 σ +
          s0 - s0 * v1 σ,
        1 / 2 - b11bar σ - b12bar σ - (1 / 2) * s0 ^ 2 + (1 / 2) * s0 ^ 2 * v1 σ],
      ![b21bar σ + b22bar σ + (1 / 2) * s0 ^ 2 - (1 / 2) * s0 ^ 2 * v1 σ + s0 - s0 * v1 σ,
        -b21bar σ - b22bar σ - (1 / 2) * s0 ^ 2 + (1 / 2) * s0 ^ 2 * v1 σ]]
  Bbar σ := ![![b11bar σ, b12bar σ], ![b21bar σ, b22bar σ]]
  V σ := ![![v1 σ, 1 - v1 σ], ![v1 σ, 1 - v1 σ]]
  c _ := uniformAbscissa 2

/-- Definitional unfolding of `vsSdimsimOrderTwoParam`. -/
lemma vsSdimsimOrderTwoParam_def (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) :
    vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1 =
      { A := fun σ ↦ ![![0, 0], ![(σ 0 + 1 - 2 * a21bar σ) / σ 0, 0]]
        Abar := fun σ ↦ ![![0, 0], ![a21bar σ, 0]]
        U := fun σ ↦ let u21 := (-1 + 2 * a21bar σ + (σ 0) ^ 2) / (σ 0) ^ 2
          ![![1, 0], ![u21, 1 - u21]]
        B := fun σ ↦ let s0 := σ 0
          ![![1 / 2 + b11bar σ + b12bar σ + (1 / 2) * s0 ^ 2 - (1 / 2) * s0 ^ 2 * v1 σ +
                s0 - s0 * v1 σ,
              1 / 2 - b11bar σ - b12bar σ - (1 / 2) * s0 ^ 2 + (1 / 2) * s0 ^ 2 * v1 σ],
            ![b21bar σ + b22bar σ + (1 / 2) * s0 ^ 2 - (1 / 2) * s0 ^ 2 * v1 σ + s0 -
                s0 * v1 σ,
              -b21bar σ - b22bar σ - (1 / 2) * s0 ^ 2 + (1 / 2) * s0 ^ 2 * v1 σ]]
        Bbar := fun σ ↦ ![![b11bar σ, b12bar σ], ![b21bar σ, b22bar σ]]
        V := fun σ ↦ ![![v1 σ, 1 - v1 σ], ![v1 σ, 1 - v1 σ]]
        c := fun _ ↦ uniformAbscissa 2 } := by rfl

/-- Entrywise evaluation of `(vsSdimsimOrderTwoParam ...).A`. -/
@[simp, grind =] lemma vsSdimsimOrderTwoParam_A_apply
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) (i j : Fin 2) :
    (vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).A σ i j =
      (![![0, 0], ![(σ 0 + 1 - 2 * a21bar σ) / σ 0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  rfl

/-- Entrywise evaluation of `(vsSdimsimOrderTwoParam ...).Abar`. -/
@[simp, grind =] lemma vsSdimsimOrderTwoParam_Abar_apply
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) (i j : Fin 2) :
    (vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).Abar σ i j =
      (![![0, 0], ![a21bar σ, 0]] : Matrix (Fin 2) (Fin 2) ℝ) i j := by rfl

/-- Entrywise evaluation of `(vsSdimsimOrderTwoParam ...).U`. -/
@[simp, grind =] lemma vsSdimsimOrderTwoParam_U_apply
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) (i j : Fin 2) :
    (vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).U σ i j =
      (let u21 := (-1 + 2 * a21bar σ + (σ 0) ^ 2) / (σ 0) ^ 2
       (![![1, 0], ![u21, 1 - u21]] : Matrix (Fin 2) (Fin 2) ℝ)) i j := by rfl

/-- Entrywise evaluation of `(vsSdimsimOrderTwoParam ...).B`. -/
@[simp, grind =] lemma vsSdimsimOrderTwoParam_B_apply
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) (i j : Fin 2) :
    (vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).B σ i j =
      (let s0 := σ 0
       (![![1 / 2 + b11bar σ + b12bar σ + (1 / 2) * s0 ^ 2 - (1 / 2) * s0 ^ 2 * v1 σ +
              s0 - s0 * v1 σ,
            1 / 2 - b11bar σ - b12bar σ - (1 / 2) * s0 ^ 2 + (1 / 2) * s0 ^ 2 * v1 σ],
          ![b21bar σ + b22bar σ + (1 / 2) * s0 ^ 2 - (1 / 2) * s0 ^ 2 * v1 σ + s0 -
              s0 * v1 σ,
            -b21bar σ - b22bar σ - (1 / 2) * s0 ^ 2 + (1 / 2) * s0 ^ 2 * v1 σ]] :
          Matrix (Fin 2) (Fin 2) ℝ)) i j := by rfl

/-- Entrywise evaluation of `(vsSdimsimOrderTwoParam ...).Bbar`. -/
@[simp, grind =] lemma vsSdimsimOrderTwoParam_Bbar_apply
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) (i j : Fin 2) :
    (vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).Bbar σ i j =
      (![![b11bar σ, b12bar σ], ![b21bar σ, b22bar σ]] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  rfl

/-- Entrywise evaluation of `(vsSdimsimOrderTwoParam ...).V`. -/
@[simp, grind =] lemma vsSdimsimOrderTwoParam_V_apply
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) (i j : Fin 2) :
    (vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).V σ i j =
      (![![v1 σ, 1 - v1 σ], ![v1 σ, 1 - v1 σ]] : Matrix (Fin 2) (Fin 2) ℝ) i j := by rfl

/-- Componentwise evaluation of `(vsSdimsimOrderTwoParam ...).c`. -/
@[simp, grind =] lemma vsSdimsimOrderTwoParam_c_apply
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) (i : Fin 2) :
    (vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).c σ i =
      uniformAbscissa 2 i := by rfl

/-- Every member of `vsSdimsimOrderTwoParam` is an explicit VS SDIMSIM ($A_{ij} =
\overline{A}_{ij} = 0$ for $i \le j$). -/
theorem vsSdimsimOrderTwoParam_isExplicit
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) :
    (vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).IsExplicit := by
  rw [VSSDIMSIM.isExplicit_def]
  intro σ i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Every member of `vsSdimsimOrderTwoParam` has rank-one propagation matrix $V(\sigma) =
e v(\sigma)^T$ with $v(\sigma) = [v_1(\sigma), 1 - v_1(\sigma)]^T$ and $v(\sigma)^T e = 1$. -/
theorem vsSdimsimOrderTwoParam_hasRankOneV
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) :
    (vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).HasRankOneV
      (fun σ ↦ ![v1 σ, 1 - v1 σ]) := by
  rw [VSSDIMSIM.hasRankOneV_def]
  intro σ
  refine ⟨?_, by simp [Fin.sum_univ_two]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]

/-- Every member of `vsSdimsimOrderTwoParam` satisfies the order-$p = 2$ and stage-order-$q = 2$
matrix conditions `\eqref{OC.Matrix}` with $\beta = I_2$ for every stepsize ratio vector
$\sigma = [\sigma_{n,1}]^T$ with $\sigma_{n,1} \ne 0$ (`main.tex:665-691`). -/
theorem vsSdimsimOrderTwoParam_satisfiesOrderConditions
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ)
    {σ : Fin 1 → ℝ} (hσ : σ 0 ≠ 0) :
    (vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).SatisfiesOrderConditions
      2 (1 : Matrix (Fin 2) (Fin 2) ℝ) σ := by
  rw [VSSDIMSIM.satisfiesOrderConditions_def]
  refine ⟨?_, ?_⟩
  · ext i μ
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.isValue, Fin.succ_zero_eq_one, Fin.val_zero, Fin.val_one, stageTaylorMatrix_apply,
      nilpotentShiftMatrix_apply, nilpotentShiftMatrix_pow_apply, pastHistoryTaylorMatrix_apply,
      Finset.sum_filter, vsSdimsimOrderTwoParam_c_apply, vsSdimsimOrderTwoParam_A_apply,
      vsSdimsimOrderTwoParam_Abar_apply, vsSdimsimOrderTwoParam_U_apply, uniformAbscissa_two_if,
      mat2_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases μ <;> norm_num [Nat.factorial] <;> field_simp [hσ] <;> ring
  · ext i μ
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.isValue, Fin.succ_zero_eq_one, Fin.val_zero, Fin.val_one,
      futureHistoryTaylorMatrix_apply, stageTaylorMatrix_apply, nilpotentShiftMatrix_apply,
      nilpotentShiftMatrix_pow_apply, pastHistoryTaylorMatrix_apply, Finset.sum_filter,
      vsSdimsimOrderTwoParam_c_apply, vsSdimsimOrderTwoParam_B_apply,
      vsSdimsimOrderTwoParam_Bbar_apply, vsSdimsimOrderTwoParam_V_apply, uniformAbscissa_two_if,
      mat2_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases μ <;> norm_num [Nat.factorial] <;> ring

/-- Classification of explicit two-stage, two-value VS SDIMSIMs of order $p = 2$ and stage order
$q = 2$ on $\rho = 1$ past stepsize ratio with rank-one propagation matrix $V$ and abscissa
$c = [0, 1]^T$ (``, `main.tex:644-691`): whenever $\sigma_{n,1} \ne 0$, every
such method coincides at $\sigma$ with `vsSdimsimOrderTwoParam` instantiated at
$(\overline{A}_{10}, \overline{B}_{00}, \overline{B}_{01}, \overline{B}_{10}, \overline{B}_{11},
v_1)$. -/
theorem vsSdimsimOrderTwoParam_eq_of_satisfiesOrderConditions
    (M : VSSDIMSIM 2 2 1) (v : (Fin 1 → ℝ) → (Fin 2 → ℝ))
    {σ : Fin 1 → ℝ} (hσ : σ 0 ≠ 0)
    (hExp : M.IsExplicit) (hV : M.HasRankOneV v)
    (hc : M.c σ = uniformAbscissa 2)
    (hoc : M.SatisfiesOrderConditions 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) σ) :
    let P := vsSdimsimOrderTwoParam (fun _ ↦ M.Abar σ 1 0) (fun _ ↦ M.Bbar σ 0 0)
      (fun _ ↦ M.Bbar σ 0 1) (fun _ ↦ M.Bbar σ 1 0) (fun _ ↦ M.Bbar σ 1 1) (fun _ ↦ v σ 0)
    M.A σ = P.A σ ∧ M.Abar σ = P.Abar σ ∧ M.U σ = P.U σ ∧ M.B σ = P.B σ ∧
      M.Bbar σ = P.Bbar σ ∧ M.V σ = P.V σ ∧ M.c σ = P.c σ := by
  dsimp only
  rw [VSSDIMSIM.isExplicit_def] at hExp
  rw [VSSDIMSIM.hasRankOneV_def] at hV
  rcases hExp σ 0 0 le_rfl with ⟨hA00, hAbar00⟩
  rcases hExp σ 0 1 (by decide) with ⟨hA01, hAbar01⟩
  rcases hExp σ 1 1 le_rfl with ⟨hA11, hAbar11⟩
  rcases hV σ with ⟨hVσ, hvσ⟩
  rw [Fin.sum_univ_two] at hvσ
  have hv1 : v σ 1 = 1 - v σ 0 := eq_sub_of_add_eq' hvσ
  have hV00 : M.V σ 0 0 = v σ 0 := by simp [hVσ, Matrix.vecMulVec_apply]
  have hV01 : M.V σ 0 1 = 1 - v σ 0 := by simp [hVσ, Matrix.vecMulVec_apply, hv1]
  have hV10 : M.V σ 1 0 = v σ 0 := by simp [hVσ, Matrix.vecMulVec_apply]
  have hV11 : M.V σ 1 1 = 1 - v σ 0 := by simp [hVσ, Matrix.vecMulVec_apply, hv1]
  have hc0 : M.c σ 0 = 0 := by rw [hc, uniformAbscissa_two_zero]
  have hc1 : M.c σ 1 = 1 := by rw [hc, uniformAbscissa_two_one]
  have hocVec := (M.cor_OC_Matrix 2 1 σ).mp hoc
  have hC00 := congr_fun (hocVec 0).1 0
  have hC01 := congr_fun (hocVec 0).1 1
  have hC10 := congr_fun (hocVec 1).1 0
  have hC11 := congr_fun (hocVec 1).1 1
  have hC20 := congr_fun (hocVec 2).1 0
  have hC21 := congr_fun (hocVec 2).1 1
  have hCh10 := congr_fun (hocVec 1).2 0
  have hCh11 := congr_fun (hocVec 1).2 1
  have hCh20 := congr_fun (hocVec 2).2 0
  have hCh21 := congr_fun (hocVec 2).2 1
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    stageOrderErrorVec_zero_apply, stageOrderErrorVec_one_apply, stageOrderErrorVec_add_two_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Finset.sum_filter,
    Matrix.one_apply, Pi.zero_apply] at hC00 hC01 hC10 hC11 hC20 hC21
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    outputOrderErrorVec_one_apply, outputOrderErrorVec_add_two_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Finset.sum_filter,
    Matrix.one_apply, Pi.zero_apply] at hCh10 hCh11 hCh20 hCh21
  norm_num [Nat.factorial] at hC00 hC01 hC10 hC11 hC20 hC21 hCh10 hCh11 hCh20 hCh21
  simp only [hc0, hc1, hA00, hA01, hA11, hAbar00, hAbar01, hAbar11]
    at hC10 hC11 hC20 hC21
  simp only [hc0, hc1, hV01, hV11] at hCh10 hCh11 hCh20 hCh21
  have hU01 : M.U σ 0 1 = 0 := by
    have hmul : M.U σ 0 1 * σ 0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hσ
  have hU00 : M.U σ 0 0 = 1 := by linarith
  have hU11 : M.U σ 1 1 = 1 - M.U σ 1 0 := by linarith
  have hU10 :
      M.U σ 1 0 = (-1 + 2 * M.Abar σ 1 0 + (σ 0) ^ 2) / (σ 0) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hσ)]
    linear_combination 2 * hC21 + (σ 0) ^ 2 * hU11
  have hA10 :
      M.A σ 1 0 = (σ 0 + 1 - 2 * M.Abar σ 1 0) / σ 0 := by
    rw [eq_div_iff hσ]
    have hmul : σ 0 * (M.A σ 1 0 * σ 0 - (σ 0 + 1 - 2 * M.Abar σ 1 0)) = 0 := by
      linear_combination -(σ 0) ^ 2 * hC11 - 2 * σ 0 * hC21
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hσ)
  have hB01 :
      M.B σ 0 1 = 1 / 2 - M.Bbar σ 0 0 - M.Bbar σ 0 1 -
        (1 / 2) * (σ 0) ^ 2 + (1 / 2) * (σ 0) ^ 2 * v σ 0 := by
    linear_combination -hCh20
  have hB00 :
      M.B σ 0 0 = 1 / 2 + M.Bbar σ 0 0 + M.Bbar σ 0 1 +
        (1 / 2) * (σ 0) ^ 2 - (1 / 2) * (σ 0) ^ 2 * v σ 0 +
        σ 0 - σ 0 * v σ 0 := by
    linear_combination -hCh10 - hB01
  have hB11 :
      M.B σ 1 1 = -M.Bbar σ 1 0 - M.Bbar σ 1 1 -
        (1 / 2) * (σ 0) ^ 2 + (1 / 2) * (σ 0) ^ 2 * v σ 0 := by
    linear_combination -hCh21
  have hB10 :
      M.B σ 1 0 = M.Bbar σ 1 0 + M.Bbar σ 1 1 +
        (1 / 2) * (σ 0) ^ 2 - (1 / 2) * (σ 0) ^ 2 * v σ 0 +
        σ 0 - σ 0 * v σ 0 := by
    linear_combination -hCh11 - hB11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hA00, hA01, hA10, hA11]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hAbar00, hAbar01, hAbar11]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hU00, hU01, hU10, hU11]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hB00, hB01, hB10, hB11]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hV00, hV01, hV10, hV11]
  · ext i; rw [hc, vsSdimsimOrderTwoParam_c_apply]

/-- Stability characteristic polynomial $p(w, z; \sigma) = \det(w I_2 - M(z; \sigma)) =
w^2 - \mathrm{tr}(M(z; \sigma)) w + \det(M(z; \sigma))$ for every member of
`vsSdimsimOrderTwoParam` (`main.tex:696-705`). -/
theorem vsSdimsimOrderTwoParam_stabilityCharPoly
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ)
    (w z : ℂ) (σ : Fin 1 → ℝ) :
    (vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).stabilityCharPoly w z σ =
      w ^ 2 -
        ((vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).propagationMatrix
          z σ).trace * w +
        ((vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).propagationMatrix
          z σ).det := by
  rw [VSSDIMSIM.stabilityCharPoly_def, Matrix.det_fin_two, Matrix.det_fin_two,
    Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
  ring

/-- Polynomial $p_1(z; \sigma) = -\mathrm{tr}(M(z; \sigma)) \in \mathbb{C}[z]$ in the stability
characteristic polynomial $p(w, z; \sigma) = w^2 + p_1(z; \sigma) w + p_0(z; \sigma)$ of the
six-parameter family `vsSdimsimOrderTwoParam` (`main.tex:701-706`). -/
noncomputable def ord2ParamP1Poly
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) :
    Polynomial ℂ :=
  let M := vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1
  let u := (M.U σ 1 0 : ℂ); let a := (M.A σ 1 0 : ℂ); let ab := (M.Abar σ 1 0 : ℂ)
  let b00 := (M.B σ 0 0 : ℂ); let b01 := (M.B σ 0 1 : ℂ); let b11 := (M.B σ 1 1 : ℂ)
  let bb00 := (M.Bbar σ 0 0 : ℂ); let bb01 := (M.Bbar σ 0 1 : ℂ); let bb11 := (M.Bbar σ 1 1 : ℂ)
  Polynomial.C (-1 : ℂ) +
    Polynomial.C (-(b00 + u * b01 + (1 - u) * b11)) * Polynomial.X +
    Polynomial.C (-(bb00 + u * bb01 + a * b01 + (1 - u) * bb11)) * Polynomial.X ^ 2 +
    Polynomial.C (-(a * bb01 + ab * b01)) * Polynomial.X ^ 3 +
    Polynomial.C (-(ab * bb01)) * Polynomial.X ^ 4

/-- Definitional unfolding of `ord2ParamP1Poly`. -/
lemma ord2ParamP1Poly_def
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) :
    ord2ParamP1Poly a21bar b11bar b12bar b21bar b22bar v1 σ =
      let M := vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1
      let u := (M.U σ 1 0 : ℂ); let a := (M.A σ 1 0 : ℂ); let ab := (M.Abar σ 1 0 : ℂ)
      let b00 := (M.B σ 0 0 : ℂ); let b01 := (M.B σ 0 1 : ℂ); let b11 := (M.B σ 1 1 : ℂ)
      let bb00 := (M.Bbar σ 0 0 : ℂ); let bb01 := (M.Bbar σ 0 1 : ℂ)
      let bb11 := (M.Bbar σ 1 1 : ℂ)
      Polynomial.C (-1 : ℂ) +
        Polynomial.C (-(b00 + u * b01 + (1 - u) * b11)) * Polynomial.X +
        Polynomial.C (-(bb00 + u * bb01 + a * b01 + (1 - u) * bb11)) * Polynomial.X ^ 2 +
        Polynomial.C (-(a * bb01 + ab * b01)) * Polynomial.X ^ 3 +
        Polynomial.C (-(ab * bb01)) * Polynomial.X ^ 4 := by rfl

private lemma natDegree_C_mul_X_le_one (c : ℂ) :
    (Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
  simpa using Polynomial.natDegree_C_mul_X_pow_le c 1

/-- Degree bound $\deg p_1(z; \sigma) \le 4$ (`main.tex:705-706`). -/
theorem ord2ParamP1Poly_natDegree_le
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) :
    (ord2ParamP1Poly a21bar b11bar b12bar b21bar b22bar v1 σ).natDegree ≤ 4 := by
  rw [ord2ParamP1Poly_def]; dsimp only
  refine Polynomial.natDegree_add_le_of_degree_le ?_ (Polynomial.natDegree_C_mul_X_pow_le _ 4)
  refine Polynomial.natDegree_add_le_of_degree_le ?_
    ((Polynomial.natDegree_C_mul_X_pow_le _ 3).trans (by decide))
  refine Polynomial.natDegree_add_le_of_degree_le ?_
    ((Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by decide))
  refine Polynomial.natDegree_add_le_of_degree_le ?_
    ((natDegree_C_mul_X_le_one _).trans (by decide))
  exact (Polynomial.natDegree_C _).le.trans (by decide)

/-- Leading $z^4$-coefficient of `ord2ParamP1Poly`: $-\overline{a}_{21}(\sigma)
\overline{b}_{12}(\sigma)$. -/
lemma ord2ParamP1Poly_coeff_four
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) :
    (ord2ParamP1Poly a21bar b11bar b12bar b21bar b22bar v1 σ).coeff 4 =
      -((a21bar σ : ℂ) * (b12bar σ : ℂ)) := by
  rw [ord2ParamP1Poly_def]; dsimp only
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C, vsSdimsimOrderTwoParam_Abar_apply, vsSdimsimOrderTwoParam_Bbar_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Polynomial $p_0(z; \sigma) = \det(M(z; \sigma)) \in \mathbb{C}[z]$ in the stability
characteristic polynomial $p(w, z; \sigma) = w^2 + p_1(z; \sigma) w + p_0(z; \sigma)$ of the
six-parameter family `vsSdimsimOrderTwoParam` (`main.tex:701-706`). -/
noncomputable def ord2ParamP0Poly
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) :
    Polynomial ℂ :=
  let M := vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1
  let v := (M.V σ 0 0 : ℂ); let u := (M.U σ 1 0 : ℂ)
  let a := (M.A σ 1 0 : ℂ); let ab := (M.Abar σ 1 0 : ℂ)
  let b00 := (M.B σ 0 0 : ℂ); let b01 := (M.B σ 0 1 : ℂ)
  let b10 := (M.B σ 1 0 : ℂ); let b11 := (M.B σ 1 1 : ℂ)
  let bb00 := (M.Bbar σ 0 0 : ℂ); let bb01 := (M.Bbar σ 0 1 : ℂ)
  let bb10 := (M.Bbar σ 1 0 : ℂ); let bb11 := (M.Bbar σ 1 1 : ℂ)
  Polynomial.C ((1 - v) * (b00 - b10) + (u - v) * (b01 - b11)) * Polynomial.X +
    Polynomial.C ((1 - v) * (bb00 - bb10 + a * (b01 - b11)) + (u - v) * (bb01 - bb11) +
      (1 - u) * (b00 * b11 - b01 * b10)) * Polynomial.X ^ 2 +
    Polynomial.C ((1 - v) * (a * (bb01 - bb11) + ab * (b01 - b11)) +
      (1 - u) * (b00 * bb11 + bb00 * b11 - b01 * bb10 - bb01 * b10)) * Polynomial.X ^ 3 +
    Polynomial.C ((1 - v) * (ab * (bb01 - bb11)) +
      (1 - u) * (bb00 * bb11 - bb01 * bb10)) * Polynomial.X ^ 4

/-- Definitional unfolding of `ord2ParamP0Poly`. -/
lemma ord2ParamP0Poly_def
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) :
    ord2ParamP0Poly a21bar b11bar b12bar b21bar b22bar v1 σ =
      let M := vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1
      let v := (M.V σ 0 0 : ℂ); let u := (M.U σ 1 0 : ℂ)
      let a := (M.A σ 1 0 : ℂ); let ab := (M.Abar σ 1 0 : ℂ)
      let b00 := (M.B σ 0 0 : ℂ); let b01 := (M.B σ 0 1 : ℂ)
      let b10 := (M.B σ 1 0 : ℂ); let b11 := (M.B σ 1 1 : ℂ)
      let bb00 := (M.Bbar σ 0 0 : ℂ); let bb01 := (M.Bbar σ 0 1 : ℂ)
      let bb10 := (M.Bbar σ 1 0 : ℂ); let bb11 := (M.Bbar σ 1 1 : ℂ)
      Polynomial.C ((1 - v) * (b00 - b10) + (u - v) * (b01 - b11)) * Polynomial.X +
        Polynomial.C ((1 - v) * (bb00 - bb10 + a * (b01 - b11)) + (u - v) * (bb01 - bb11) +
          (1 - u) * (b00 * b11 - b01 * b10)) * Polynomial.X ^ 2 +
        Polynomial.C ((1 - v) * (a * (bb01 - bb11) + ab * (b01 - b11)) +
          (1 - u) * (b00 * bb11 + bb00 * b11 - b01 * bb10 - bb01 * b10)) * Polynomial.X ^ 3 +
        Polynomial.C ((1 - v) * (ab * (bb01 - bb11)) +
          (1 - u) * (bb00 * bb11 - bb01 * bb10)) * Polynomial.X ^ 4 := by rfl

/-- Degree bound $\deg p_0(z; \sigma) \le 4$ (`main.tex:705-706`). -/
theorem ord2ParamP0Poly_natDegree_le
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (σ : Fin 1 → ℝ) :
    (ord2ParamP0Poly a21bar b11bar b12bar b21bar b22bar v1 σ).natDegree ≤ 4 := by
  rw [ord2ParamP0Poly_def]; dsimp only
  refine Polynomial.natDegree_add_le_of_degree_le ?_ (Polynomial.natDegree_C_mul_X_pow_le _ 4)
  refine Polynomial.natDegree_add_le_of_degree_le ?_
    ((Polynomial.natDegree_C_mul_X_pow_le _ 3).trans (by decide))
  refine Polynomial.natDegree_add_le_of_degree_le ?_
    ((Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by decide))
  exact (natDegree_C_mul_X_le_one _).trans (by decide)

private lemma ord2Param_stageStabilityPencil_inv
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ) (z : ℂ) (σ : Fin 1 → ℝ) :
    ((vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).stageStabilityPencil
      z σ)⁻¹ =
      Matrix.of ![![1, 0],
        ![z * ((vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).A σ 1 0 : ℂ) +
            z ^ 2 *
              ((vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).Abar σ 1 0 : ℂ),
          1]] := by
  let M := vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1
  let α : ℂ := z * (M.A σ 1 0 : ℂ) + z ^ 2 * (M.Abar σ 1 0 : ℂ)
  let Pinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![α, 1]]
  have hP : M.stageStabilityPencil z σ = Matrix.of ![![1, 0], ![-α, 1]] := by
    rw [← Matrix.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [VSSDIMSIM.stageStabilityPencil_def, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, M, α,
        vsSdimsimOrderTwoParam_A_apply, vsSdimsimOrderTwoParam_Abar_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      norm_num; ring
  refine Matrix.inv_eq_right_inv ?_
  change M.stageStabilityPencil z σ * Pinv = 1
  rw [hP, ← Matrix.ext_iff]
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.one_apply, Pinv, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    norm_num

/-- Negated trace identity $-\mathrm{tr}(M(z; \sigma)) = p_1(z; \sigma)$ for every member of
`vsSdimsimOrderTwoParam` (`main.tex:701-706`). -/
theorem vsSdimsimOrderTwoParam_trace_eq_neg_eval_p1Poly
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ)
    (z : ℂ) (σ : Fin 1 → ℝ) :
    -((vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).propagationMatrix
      z σ).trace =
      (ord2ParamP1Poly a21bar b11bar b12bar b21bar b22bar v1 σ).eval z := by
  let M := vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1
  have hU00 : M.U σ 0 0 = 1 := by simp [M]
  have hU01 : M.U σ 0 1 = 0 := by simp [M]
  have hU11 : M.U σ 1 1 = 1 - M.U σ 1 0 := by simp [M]
  have hV11 : M.V σ 1 1 = 1 - M.V σ 0 0 := by simp [M]
  rw [VSSDIMSIM.propagationMatrix_def, ord2Param_stageStabilityPencil_inv, Matrix.trace_fin_two,
    ord2ParamP1Poly_def]
  dsimp only
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  rw [hU00, hU01, hU11, hV11]; push_cast; ring

/-- Determinant identity $\det(M(z; \sigma)) = p_0(z; \sigma)$ for every member of
`vsSdimsimOrderTwoParam` (`main.tex:701-706`). -/
theorem vsSdimsimOrderTwoParam_det_eq_eval_p0Poly
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ)
    (z : ℂ) (σ : Fin 1 → ℝ) :
    ((vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).propagationMatrix
      z σ).det =
      (ord2ParamP0Poly a21bar b11bar b12bar b21bar b22bar v1 σ).eval z := by
  let M := vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1
  have hU00 : M.U σ 0 0 = 1 := by simp [M]
  have hU01 : M.U σ 0 1 = 0 := by simp [M]
  have hU11 : M.U σ 1 1 = 1 - M.U σ 1 0 := by simp [M]
  have hV01 : M.V σ 0 1 = 1 - M.V σ 0 0 := by simp [M]
  have hV10 : M.V σ 1 0 = M.V σ 0 0 := by simp [M]
  have hV11 : M.V σ 1 1 = 1 - M.V σ 0 0 := by simp [M]
  rw [VSSDIMSIM.propagationMatrix_def, ord2Param_stageStabilityPencil_inv, Matrix.det_fin_two,
    ord2ParamP0Poly_def]
  dsimp only
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  rw [hU00, hU01, hU11, hV01, hV10, hV11]; push_cast; ring

/-- Polynomial factorization $p(w, z; \sigma) = w^2 + p_1(z; \sigma) w + p_0(z; \sigma)$ for
every member of `vsSdimsimOrderTwoParam` (`main.tex:701-706`). -/
theorem vsSdimsimOrderTwoParam_stabilityCharPoly_eq_poly
    (a21bar b11bar b12bar b21bar b22bar v1 : (Fin 1 → ℝ) → ℝ)
    (w z : ℂ) (σ : Fin 1 → ℝ) :
    (vsSdimsimOrderTwoParam a21bar b11bar b12bar b21bar b22bar v1).stabilityCharPoly w z σ =
      w ^ 2 +
        (ord2ParamP1Poly a21bar b11bar b12bar b21bar b22bar v1 σ).eval z * w +
        (ord2ParamP0Poly a21bar b11bar b12bar b21bar b22bar v1 σ).eval z := by
  rw [vsSdimsimOrderTwoParam_stabilityCharPoly,
    ← vsSdimsimOrderTwoParam_trace_eq_neg_eval_p1Poly,
    ← vsSdimsimOrderTwoParam_det_eq_eval_p0Poly]
  ring

/-- Rank-one weight vector $v_2 = [4247/4500, 253/4500]^T$ of the specific Runge–Kutta-stable
order-$p = 2$ VS SDIMSIM (`main.tex:746-751`). -/
noncomputable def vsSdimsimOrderTwoWeight : Fin 2 → ℝ := ![4247 / 4500, 253 / 4500]

/-- Definitional unfolding of `vsSdimsimOrderTwoWeight`. -/
lemma vsSdimsimOrderTwoWeight_def :
    vsSdimsimOrderTwoWeight = ![4247 / 4500, 253 / 4500] := by rfl

/-- Componentwise evaluation of `vsSdimsimOrderTwoWeight`. -/
@[simp, grind =] lemma vsSdimsimOrderTwoWeight_apply (i : Fin 2) :
    vsSdimsimOrderTwoWeight i = (![4247 / 4500, 253 / 4500] : Fin 2 → ℝ) i := by rfl

/-- Specific Runge–Kutta-stable explicit two-stage, two-value VS SDIMSIM of order $p = 2$ and
stage order $q = 2$ on $\rho = 1$ past stepsize ratio (``,
`main.tex:706-751`). -/
noncomputable def vsSdimsimOrderTwo : VSSDIMSIM 2 2 1 where
  A σ := ![![0, 0], ![1 + 1 / (5 * σ 0), 0]]
  Abar _ := ![![0, 0], ![2 / 5, 0]]
  U σ := ![![1, 0], ![1 - 1 / (5 * (σ 0) ^ 2), 1 / (5 * (σ 0) ^ 2)]]
  B σ :=
    let s0 := σ 0
    ![![3 / 4 + 253 / 4500 * s0, 1 / 4],
      ![-1 / 4 + 253 / 4500 * s0 + 253 / 900 * s0 ^ 2, 1 / 4 - 253 / 900 * s0 ^ 2]]
  Bbar σ :=
    let s0 := σ 0
    ![![1 / 8 + 253 / 6000 * s0 ^ 2, 1 / 8 - 253 / 3600 * s0 ^ 2],
      ![-1 / 8 + 3289 / 18000 * s0 ^ 2, -1 / 8 + 253 / 3600 * s0 ^ 2]]
  V _ := ![![4247 / 4500, 253 / 4500], ![4247 / 4500, 253 / 4500]]
  c _ := uniformAbscissa 2

/-- Definitional unfolding of `vsSdimsimOrderTwo`. -/
lemma vsSdimsimOrderTwo_def :
    vsSdimsimOrderTwo =
      { A := fun σ ↦ ![![0, 0], ![1 + 1 / (5 * σ 0), 0]]
        Abar := fun _ ↦ ![![0, 0], ![2 / 5, 0]]
        U := fun σ ↦ ![![1, 0], ![1 - 1 / (5 * (σ 0) ^ 2), 1 / (5 * (σ 0) ^ 2)]]
        B := fun σ ↦ let s0 := σ 0
          ![![3 / 4 + 253 / 4500 * s0, 1 / 4],
            ![-1 / 4 + 253 / 4500 * s0 + 253 / 900 * s0 ^ 2, 1 / 4 - 253 / 900 * s0 ^ 2]]
        Bbar := fun σ ↦ let s0 := σ 0
          ![![1 / 8 + 253 / 6000 * s0 ^ 2, 1 / 8 - 253 / 3600 * s0 ^ 2],
            ![-1 / 8 + 3289 / 18000 * s0 ^ 2, -1 / 8 + 253 / 3600 * s0 ^ 2]]
        V := fun _ ↦ ![![4247 / 4500, 253 / 4500], ![4247 / 4500, 253 / 4500]]
        c := fun _ ↦ uniformAbscissa 2 } := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderTwo.A`. -/
@[simp, grind =] lemma vsSdimsimOrderTwo_A_apply (σ : Fin 1 → ℝ) (i j : Fin 2) :
    vsSdimsimOrderTwo.A σ i j =
      (![![0, 0], ![1 + 1 / (5 * σ 0), 0]] : Matrix (Fin 2) (Fin 2) ℝ) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderTwo.Abar`. -/
@[simp, grind =] lemma vsSdimsimOrderTwo_Abar_apply (σ : Fin 1 → ℝ) (i j : Fin 2) :
    vsSdimsimOrderTwo.Abar σ i j =
      (![![0, 0], ![2 / 5, 0]] : Matrix (Fin 2) (Fin 2) ℝ) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderTwo.U`. -/
@[simp, grind =] lemma vsSdimsimOrderTwo_U_apply (σ : Fin 1 → ℝ) (i j : Fin 2) :
    vsSdimsimOrderTwo.U σ i j =
      (![![1, 0], ![1 - 1 / (5 * (σ 0) ^ 2), 1 / (5 * (σ 0) ^ 2)]] :
        Matrix (Fin 2) (Fin 2) ℝ) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderTwo.B`. -/
@[simp, grind =] lemma vsSdimsimOrderTwo_B_apply (σ : Fin 1 → ℝ) (i j : Fin 2) :
    vsSdimsimOrderTwo.B σ i j =
      (let s0 := σ 0
       (![![3 / 4 + 253 / 4500 * s0, 1 / 4],
          ![-1 / 4 + 253 / 4500 * s0 + 253 / 900 * s0 ^ 2, 1 / 4 - 253 / 900 * s0 ^ 2]] :
          Matrix (Fin 2) (Fin 2) ℝ)) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderTwo.Bbar`. -/
@[simp, grind =] lemma vsSdimsimOrderTwo_Bbar_apply (σ : Fin 1 → ℝ) (i j : Fin 2) :
    vsSdimsimOrderTwo.Bbar σ i j =
      (let s0 := σ 0
       (![![1 / 8 + 253 / 6000 * s0 ^ 2, 1 / 8 - 253 / 3600 * s0 ^ 2],
          ![-1 / 8 + 3289 / 18000 * s0 ^ 2, -1 / 8 + 253 / 3600 * s0 ^ 2]] :
          Matrix (Fin 2) (Fin 2) ℝ)) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderTwo.V`. -/
@[simp, grind =] lemma vsSdimsimOrderTwo_V_apply (σ : Fin 1 → ℝ) (i j : Fin 2) :
    vsSdimsimOrderTwo.V σ i j =
      (![![4247 / 4500, 253 / 4500], ![4247 / 4500, 253 / 4500]] :
        Matrix (Fin 2) (Fin 2) ℝ) i j := by rfl

/-- Componentwise evaluation of `vsSdimsimOrderTwo.c`. -/
@[simp, grind =] lemma vsSdimsimOrderTwo_c_apply (σ : Fin 1 → ℝ) (i : Fin 2) :
    vsSdimsimOrderTwo.c σ i = uniformAbscissa 2 i := by rfl

/-- For every $\sigma$ with $\sigma_{n,1} \ne 0$, the coefficient matrices of `vsSdimsimOrderTwo`
agree with `vsSdimsimOrderTwoParam` evaluated at $\overline{a}_{21} = 2/5$,
$\overline{b}_{11} = \frac{1}{8} + \frac{253}{6000}\sigma_{n,1}^2$,
$\overline{b}_{12} = \frac{1}{8} - \frac{253}{3600}\sigma_{n,1}^2$,
$\overline{b}_{21} = -\frac{1}{8} + \frac{3289}{18000}\sigma_{n,1}^2$,
$\overline{b}_{22} = -\frac{1}{8} + \frac{253}{3600}\sigma_{n,1}^2$, and $v_1 = 4247/4500$. -/
theorem vsSdimsimOrderTwo_eq_param {σ : Fin 1 → ℝ} (hσ : σ 0 ≠ 0) :
    let P := vsSdimsimOrderTwoParam
      (fun _ ↦ 2 / 5) (fun s ↦ 1 / 8 + 253 / 6000 * (s 0) ^ 2)
      (fun s ↦ 1 / 8 - 253 / 3600 * (s 0) ^ 2) (fun s ↦ -1 / 8 + 3289 / 18000 * (s 0) ^ 2)
      (fun s ↦ -1 / 8 + 253 / 3600 * (s 0) ^ 2) (fun _ ↦ 4247 / 4500)
    vsSdimsimOrderTwo.A σ = P.A σ ∧ vsSdimsimOrderTwo.Abar σ = P.Abar σ ∧
      vsSdimsimOrderTwo.U σ = P.U σ ∧ vsSdimsimOrderTwo.B σ = P.B σ ∧
      vsSdimsimOrderTwo.Bbar σ = P.Bbar σ ∧ vsSdimsimOrderTwo.V σ = P.V σ ∧
      vsSdimsimOrderTwo.c σ = P.c σ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · ext i j; simp only [vsSdimsimOrderTwo_A_apply, vsSdimsimOrderTwoParam_A_apply, mat2_apply]
    fin_cases i <;> fin_cases j <;> (dsimp only; field_simp [hσ]; ring)
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; simp only [vsSdimsimOrderTwo_U_apply, vsSdimsimOrderTwoParam_U_apply, mat2_apply]
    fin_cases i <;> fin_cases j <;> (dsimp only; field_simp [hσ]; ring)
  · ext i j; simp only [vsSdimsimOrderTwo_B_apply, vsSdimsimOrderTwoParam_B_apply, mat2_apply]
    fin_cases i <;> fin_cases j <;> (dsimp only; ring)
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; simp only [vsSdimsimOrderTwo_V_apply, vsSdimsimOrderTwoParam_V_apply, mat2_apply]
    fin_cases i <;> fin_cases j <;> (dsimp only; norm_num)

/-- `vsSdimsimOrderTwo` is an explicit VS SDIMSIM ($A_{ij} = \overline{A}_{ij} = 0$ for
$i \le j$). -/
theorem vsSdimsimOrderTwo_isExplicit : vsSdimsimOrderTwo.IsExplicit := by
  rw [VSSDIMSIM.isExplicit_def]
  intro σ i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `vsSdimsimOrderTwo` has rank-one propagation matrix $V(\sigma) = e v_2^T$ with
$v_2 = [4247/4500, 253/4500]^T$ and $v_2^T e = 1$ (`main.tex:746-751`). -/
theorem vsSdimsimOrderTwo_hasRankOneV :
    vsSdimsimOrderTwo.HasRankOneV (fun _ ↦ vsSdimsimOrderTwoWeight) := by
  rw [VSSDIMSIM.hasRankOneV_def]
  intro σ
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
  · simp only [Fin.sum_univ_two, vsSdimsimOrderTwoWeight_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

/-- `vsSdimsimOrderTwo` satisfies the order-$p = 2$ and stage-order-$q = 2$ matrix conditions
`\eqref{OC.Matrix}` with $\beta = I_2$ for every stepsize ratio vector
$\sigma = [\sigma_{n,1}]^T$ with $\sigma_{n,1} \ne 0$ (``, `main.tex:710-751`).
-/
theorem vsSdimsimOrderTwo_satisfiesOrderConditions {σ : Fin 1 → ℝ} (hσ : σ 0 ≠ 0) :
    vsSdimsimOrderTwo.SatisfiesOrderConditions 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) σ := by
  obtain ⟨hA, hAbar, hU, hB, hBbar, hV, hc⟩ := vsSdimsimOrderTwo_eq_param hσ
  have hparam := vsSdimsimOrderTwoParam_satisfiesOrderConditions
    (fun _ ↦ 2 / 5) (fun s ↦ 1 / 8 + 253 / 6000 * (s 0) ^ 2)
    (fun s ↦ 1 / 8 - 253 / 3600 * (s 0) ^ 2) (fun s ↦ -1 / 8 + 3289 / 18000 * (s 0) ^ 2)
    (fun s ↦ -1 / 8 + 253 / 3600 * (s 0) ^ 2) (fun _ ↦ 4247 / 4500) hσ
  rw [VSSDIMSIM.satisfiesOrderConditions_def] at hparam ⊢
  rw [hA, hAbar, hU, hB, hBbar, hV, hc]; exact hparam

private lemma vsSdimsimOrderTwo_propagationMatrix_eq_param
    (z : ℂ) {σ : Fin 1 → ℝ} (hσ : σ 0 ≠ 0) :
    vsSdimsimOrderTwo.propagationMatrix z σ =
      (vsSdimsimOrderTwoParam (fun _ ↦ 2 / 5) (fun s ↦ 1 / 8 + 253 / 6000 * (s 0) ^ 2)
        (fun s ↦ 1 / 8 - 253 / 3600 * (s 0) ^ 2) (fun s ↦ -1 / 8 + 3289 / 18000 * (s 0) ^ 2)
        (fun s ↦ -1 / 8 + 253 / 3600 * (s 0) ^ 2) (fun _ ↦ 4247 / 4500)).propagationMatrix
        z σ := by
  obtain ⟨hA, hAbar, hU, hB, hBbar, hV, _⟩ := vsSdimsimOrderTwo_eq_param hσ
  simp only [VSSDIMSIM.propagationMatrix_def, VSSDIMSIM.stageStabilityPencil_def,
    hA, hAbar, hU, hB, hBbar, hV]

/-- Identical polynomial vanishing $p_0(z; \sigma) = 0 \in \mathbb{C}[z]$ (Runge–Kutta stability,
`main.tex:706-707`) for `ord2ParamP0Poly` specialized to `vsSdimsimOrderTwo` whenever
$\sigma_{n,1} \ne 0$. -/
theorem vsSdimsimOrderTwo_p0Poly_eq_zero {σ : Fin 1 → ℝ} (hσ : σ 0 ≠ 0) :
    ord2ParamP0Poly (fun _ ↦ 2 / 5) (fun s ↦ 1 / 8 + 253 / 6000 * (s 0) ^ 2)
      (fun s ↦ 1 / 8 - 253 / 3600 * (s 0) ^ 2) (fun s ↦ -1 / 8 + 3289 / 18000 * (s 0) ^ 2)
      (fun s ↦ -1 / 8 + 253 / 3600 * (s 0) ^ 2) (fun _ ↦ 4247 / 4500) σ = 0 := by
  have hs : (σ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  ext n
  rw [ord2ParamP0Poly_def]; dsimp only
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_zero, vsSdimsimOrderTwoParam_A_apply, vsSdimsimOrderTwoParam_Abar_apply,
    vsSdimsimOrderTwoParam_U_apply, vsSdimsimOrderTwoParam_V_apply,
    vsSdimsimOrderTwoParam_B_apply, vsSdimsimOrderTwoParam_Bbar_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases n with _ | _ | _ | _ | _ | n
  · norm_num
  · norm_num; field_simp [hs]; ring
  · norm_num; field_simp [hs]; ring
  · norm_num; field_simp [hs]; ring
  · norm_num; field_simp [hs]; ring
  · simp only [Nat.add_eq_right, Nat.add_eq_zero_iff, one_ne_zero, and_false, and_self,
      ↓reduceIte, Nat.reduceEqDiff, add_zero]

/-- Runge–Kutta stability property $p_0(z; \sigma) = \det(M(z; \sigma)) = 0$ for all $z \in
\mathbb{C}$ and every $\sigma$ with $\sigma_{n,1} \ne 0$ (`main.tex:706-707`). -/
theorem vsSdimsimOrderTwo_det_propagationMatrix_eq_zero (z : ℂ) {σ : Fin 1 → ℝ} (hσ : σ 0 ≠ 0) :
    (vsSdimsimOrderTwo.propagationMatrix z σ).det = 0 := by
  rw [vsSdimsimOrderTwo_propagationMatrix_eq_param z hσ,
    vsSdimsimOrderTwoParam_det_eq_eval_p0Poly, vsSdimsimOrderTwo_p0Poly_eq_zero hσ,
    Polynomial.eval_zero]

/-- Degree bound $\deg p_1(z; \sigma) \le 4$ for `ord2ParamP1Poly` specialized to
`vsSdimsimOrderTwo`. -/
theorem vsSdimsimOrderTwo_p1Poly_natDegree_le (σ : Fin 1 → ℝ) :
    (ord2ParamP1Poly (fun _ ↦ 2 / 5) (fun s ↦ 1 / 8 + 253 / 6000 * (s 0) ^ 2)
      (fun s ↦ 1 / 8 - 253 / 3600 * (s 0) ^ 2) (fun s ↦ -1 / 8 + 3289 / 18000 * (s 0) ^ 2)
      (fun s ↦ -1 / 8 + 253 / 3600 * (s 0) ^ 2) (fun _ ↦ 4247 / 4500) σ).natDegree ≤ 4 :=
  ord2ParamP1Poly_natDegree_le _ _ _ _ _ _ σ

/-- When $253 \sigma_{n,1}^2 \ne 450$ (in particular at constant stepsize $\sigma = [1]$), the
polynomial $p_1(z; \sigma)$ of `vsSdimsimOrderTwo` has exact degree $4$ (`main.tex:705-708`). -/
theorem vsSdimsimOrderTwo_p1Poly_natDegree_eq_four {σ : Fin 1 → ℝ}
    (hdeg : 253 * (σ 0) ^ 2 ≠ 450) :
    (ord2ParamP1Poly (fun _ ↦ 2 / 5) (fun s ↦ 1 / 8 + 253 / 6000 * (s 0) ^ 2)
      (fun s ↦ 1 / 8 - 253 / 3600 * (s 0) ^ 2) (fun s ↦ -1 / 8 + 3289 / 18000 * (s 0) ^ 2)
      (fun s ↦ -1 / 8 + 253 / 3600 * (s 0) ^ 2) (fun _ ↦ 4247 / 4500) σ).natDegree = 4 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (vsSdimsimOrderTwo_p1Poly_natDegree_le σ) ?_
  rw [ord2ParamP1Poly_coeff_four]
  exact_mod_cast (show -((2 / 5 : ℝ) * (1 / 8 - 253 / 3600 * (σ 0) ^ 2)) ≠ 0 from
    fun h ↦ hdeg (by linarith))

/-- At constant stepsize $\sigma = [1]$, $p_1(z; [1])$ of `vsSdimsimOrderTwo` has degree $4$
(`main.tex:705-708`). -/
theorem vsSdimsimOrderTwo_p1Poly_natDegree_const :
    (ord2ParamP1Poly (fun _ ↦ 2 / 5) (fun s ↦ 1 / 8 + 253 / 6000 * (s 0) ^ 2)
      (fun s ↦ 1 / 8 - 253 / 3600 * (s 0) ^ 2) (fun s ↦ -1 / 8 + 3289 / 18000 * (s 0) ^ 2)
      (fun s ↦ -1 / 8 + 253 / 3600 * (s 0) ^ 2) (fun _ ↦ 4247 / 4500)
      (fun _ ↦ 1)).natDegree = 4 :=
  vsSdimsimOrderTwo_p1Poly_natDegree_eq_four (by norm_num)

/-- At the exceptional stepsize ratio $253 \sigma_{n,1}^2 = 450$, the $z^4$ coefficient of
$p_1(z; \sigma)$ vanishes while its $z^3$ coefficient equals $-1/10 \ne 0$, so
$\deg p_1(z; \sigma) = 3$. -/
theorem vsSdimsimOrderTwo_p1Poly_natDegree_eq_three {σ : Fin 1 → ℝ}
    (hdeg : 253 * (σ 0) ^ 2 = 450) :
    (ord2ParamP1Poly (fun _ ↦ 2 / 5) (fun s ↦ 1 / 8 + 253 / 6000 * (s 0) ^ 2)
      (fun s ↦ 1 / 8 - 253 / 3600 * (s 0) ^ 2) (fun s ↦ -1 / 8 + 3289 / 18000 * (s 0) ^ 2)
      (fun s ↦ -1 / 8 + 253 / 3600 * (s 0) ^ 2) (fun _ ↦ 4247 / 4500) σ).natDegree = 3 := by
  have hs : (σ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun h0 ↦ by
    rw [h0] at hdeg; norm_num at hdeg
  have hs2 : (σ 0 : ℂ) ^ 2 = 450 / 253 := by
    have h0 : (253 : ℂ) * (σ 0 : ℂ) ^ 2 = 450 := by exact_mod_cast hdeg
    linear_combination h0 / 253
  let P := ord2ParamP1Poly (fun _ ↦ 2 / 5) (fun s ↦ 1 / 8 + 253 / 6000 * (s 0) ^ 2)
    (fun s ↦ 1 / 8 - 253 / 3600 * (s 0) ^ 2) (fun s ↦ -1 / 8 + 3289 / 18000 * (s 0) ^ 2)
    (fun s ↦ -1 / 8 + 253 / 3600 * (s 0) ^ 2) (fun _ ↦ 4247 / 4500) σ
  have hc4 : P.coeff 4 = 0 := by
    change (ord2ParamP1Poly _ _ _ _ _ _ σ).coeff 4 = 0
    rw [ord2ParamP1Poly_coeff_four]; push_cast; rw [hs2]; norm_num
  have hne4 : P.natDegree ≠ 4 := fun h4 ↦ by
    have hp0 : P = 0 :=
      Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, h4]; exact hc4)
    rw [hp0, Polynomial.natDegree_zero] at h4; exact absurd h4 (by decide)
  have hc3 : P.coeff 3 = (-1 / 10 : ℂ) := by
    change (ord2ParamP1Poly _ _ _ _ _ _ σ).coeff 3 = (-1 / 10 : ℂ)
    rw [ord2ParamP1Poly_def]; dsimp only
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, vsSdimsimOrderTwoParam_A_apply, vsSdimsimOrderTwoParam_Abar_apply,
      vsSdimsimOrderTwoParam_B_apply, vsSdimsimOrderTwoParam_Bbar_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num; rw [hs2]; field_simp [hs]; ring
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Nat.lt_succ_iff.mp (lt_of_le_of_ne (vsSdimsimOrderTwo_p1Poly_natDegree_le σ) hne4)) ?_
  rw [hc3]; norm_num

/-- Negated trace identity $-\mathrm{tr}(M(z; \sigma)) = p_1(z; \sigma)$ for `vsSdimsimOrderTwo`
whenever $\sigma_{n,1} \ne 0$. -/
theorem vsSdimsimOrderTwo_trace_eq_neg_eval_p1Poly (z : ℂ) {σ : Fin 1 → ℝ} (hσ : σ 0 ≠ 0) :
    -(vsSdimsimOrderTwo.propagationMatrix z σ).trace =
      (ord2ParamP1Poly (fun _ ↦ 2 / 5) (fun s ↦ 1 / 8 + 253 / 6000 * (s 0) ^ 2)
        (fun s ↦ 1 / 8 - 253 / 3600 * (s 0) ^ 2) (fun s ↦ -1 / 8 + 3289 / 18000 * (s 0) ^ 2)
        (fun s ↦ -1 / 8 + 253 / 3600 * (s 0) ^ 2) (fun _ ↦ 4247 / 4500) σ).eval z := by
  rw [vsSdimsimOrderTwo_propagationMatrix_eq_param z hσ]
  exact vsSdimsimOrderTwoParam_trace_eq_neg_eval_p1Poly _ _ _ _ _ _ z σ

/-- Runge–Kutta stability factorization $p(w, z; \sigma) = w (w - \mathrm{tr}(M(z; \sigma)))$
for `vsSdimsimOrderTwo` whenever $\sigma_{n,1} \ne 0$ (`main.tex:703-707`). -/
theorem vsSdimsimOrderTwo_stabilityCharPoly_eq_rk (w z : ℂ) {σ : Fin 1 → ℝ} (hσ : σ 0 ≠ 0) :
    vsSdimsimOrderTwo.stabilityCharPoly w z σ =
      w * (w - (vsSdimsimOrderTwo.propagationMatrix z σ).trace) := by
  have hdet := vsSdimsimOrderTwo_det_propagationMatrix_eq_zero z hσ
  rw [VSSDIMSIM.stabilityCharPoly_def, Matrix.det_fin_two, Matrix.trace_fin_two]
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
  linear_combination hdet

/-- At constant stepsize $\sigma = [1]$, the principal error constant
$\mathcal{C}_2 = |v_2^T \phi_2(1)|$ of `vsSdimsimOrderTwo` equals $10^{-3}$ (`main.tex:710`). -/
theorem vsSdimsimOrderTwo_principalErrorConst :
    |∑ i : Fin 2,
      vsSdimsimOrderTwoWeight i * vsSdimsimOrderTwo.lteCoeff 2 1 (fun _ ↦ 1) i| = 1 / 1000 := by
  simp only [VSSDIMSIM.lteCoeff_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.one_apply,
    futureHistoryTaylorCol_apply, pastHistoryTaylorCol_apply, stageTaylorCol_apply,
    Finset.sum_filter, vsSdimsimOrderTwoWeight_apply, vsSdimsimOrderTwo_c_apply,
    vsSdimsimOrderTwo_B_apply, vsSdimsimOrderTwo_Bbar_apply, vsSdimsimOrderTwo_V_apply,
    uniformAbscissa_two_zero, uniformAbscissa_two_one, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num [Nat.factorial]

end Papers.arxiv_2105_05668
