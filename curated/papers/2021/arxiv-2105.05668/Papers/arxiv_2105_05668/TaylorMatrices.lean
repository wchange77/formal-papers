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

public import Papers.arxiv_2105_05668.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Taylor Matrices, Matrix Order Conditions, and Local Discretization Defects

Canonical Taylor-expansion matrices ($C$, $K$, $E = \exp(K)$, $T$, $\widehat{T}$), constant-stepsize
and variable-stepsize algebraic order-condition predicates, and local discretization defects
$d_1, d_2$ from Sections 1 and 2 (`main.tex:186-206`, `355-383`, `460-551`) of Jalilian, Abdi, and
Hojjati (`arXiv:2105.05668`).

## Main declarations

- `stageTaylorMatrix`, `nilpotentShiftMatrix`, `expNilpotentShiftMatrix`,
  `pastHistoryTaylorMatrix`, `futureHistoryTaylorMatrix`, `stageTaylorCol`,
  `pastHistoryTaylorCol`, `futureHistoryTaylorCol`: Vandermonde-Taylor matrices and higher-order
  columns (`main.tex:195-206`, `460-497`, `539-551`).
- `pastHistoryTaylorMatrix_one_mul_expNilpotentShiftMatrix`: constant-stepsize identity
  $T(e) \exp(K) = \widehat{T}(e)$ linking Sections 1 and 2.
- `ConstantSGLM.SatisfiesConstantOrderConditions`, `VSSDIMSIM.toConstantSGLM`,
  `VSSDIMSIM.SatisfiesOrderConditions`,
  `VSSDIMSIM.satisfiesConstantOrderConditions_toConstantSGLM_iff`:
  algebraic order conditions `\eqref{OC.SGLMs}` and `\eqref{OC.Matrix}` and their equivalence at
  constant stepsize.
- `stageDefect`, `outputDefect`, `stageDefect_eq_approximate`, `outputDefect_eq_approximate`,
  `stageDefect_eq_approximate_ode`, `outputDefect_eq_approximate_ode`: local discretization defects
  (`\eqref{Errors}`, `\eqref{Approximate}`).

## Source correspondence

- `main.tex` (``, ``, `arXiv:2105.05668`):
  - `\eqref{OC.SGLMs}` (`main.tex:188-206`): `stageTaylorMatrix`, `nilpotentShiftMatrix`,
    `expNilpotentShiftMatrix`, `ConstantSGLM.SatisfiesConstantOrderConditions`.
  - `\eqref{Approximate}`, `\eqref{Errors}` (`main.tex:355-383`): `stageDefect`, `outputDefect`,
    `stageDefect_eq_approximate`, `outputDefect_eq_approximate`, `stageDefect_eq_approximate_ode`,
    `outputDefect_eq_approximate_ode`.
  - Taylor matrices and `\eqref{OC.Matrix}` (`main.tex:460-513`, `539-551`):
    `pastHistoryTaylorMatrix`, `futureHistoryTaylorMatrix`, `stageTaylorCol`,
    `pastHistoryTaylorCol`, `futureHistoryTaylorCol`, `VSSDIMSIM.SatisfiesOrderConditions`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2105_05668

/-! ### Stage, Nilpotent Shift, and Matrix-Exponential Matrices -/

/-- Stage Taylor Vandermonde matrix $C \in \mathbb{R}^{s \times (p+1)}$ with entries
$C_{i,\mu} = c_i^\mu / \mu!$ for stage abscissa vector $c : \mathrm{Fin}\,s \to \mathbb{R}$. -/
noncomputable def stageTaylorMatrix {s : ℕ} (p : ℕ) (c : Fin s → ℝ) :
    Matrix (Fin s) (Fin (p + 1)) ℝ :=
  Matrix.of fun (i : Fin s) (μ : Fin (p + 1)) ↦ (c i) ^ (μ : ℕ) / ((μ : ℕ).factorial : ℝ)

/-- Definitional unfolding of `stageTaylorMatrix`. -/
lemma stageTaylorMatrix_def {s : ℕ} (p : ℕ) (c : Fin s → ℝ) :
    stageTaylorMatrix p c =
      Matrix.of fun (i : Fin s) (μ : Fin (p + 1)) ↦
        (c i) ^ (μ : ℕ) / ((μ : ℕ).factorial : ℝ) := by rfl

/-- Entrywise evaluation of `stageTaylorMatrix`. -/
@[simp, grind =] lemma stageTaylorMatrix_apply {s : ℕ} (p : ℕ) (c : Fin s → ℝ)
    (i : Fin s) (μ : Fin (p + 1)) :
    stageTaylorMatrix p c i μ = (c i) ^ (μ : ℕ) / ((μ : ℕ).factorial : ℝ) := by rfl

/-- Nilpotent superdiagonal shift matrix
$K = [0\ e_1\ \cdots\ e_p] \in \mathbb{R}^{(p+1)\times(p+1)}$ with $K_{i,j} = 1$ when $j = i + 1$
and $0$ otherwise. -/
def nilpotentShiftMatrix (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun (i j : Fin (p + 1)) ↦ if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `nilpotentShiftMatrix`. -/
lemma nilpotentShiftMatrix_def (p : ℕ) :
    nilpotentShiftMatrix p =
      Matrix.of fun (i j : Fin (p + 1)) ↦ if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `nilpotentShiftMatrix`. -/
@[simp, grind =] lemma nilpotentShiftMatrix_apply (p : ℕ) (i j : Fin (p + 1)) :
    nilpotentShiftMatrix p i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by rfl

/-- Entrywise power formula $(K^k)_{i,j} = 1$ iff $j = i + k$ (and $0$ otherwise) for any
$k : \mathbb{N}$. -/
theorem nilpotentShiftMatrix_pow_apply (p k : ℕ) (i j : Fin (p + 1)) :
    (nilpotentShiftMatrix p ^ k) i j = if (j : ℕ) = (i : ℕ) + k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
      simp [hij, hne]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [nilpotentShiftMatrix_apply, ih]
    by_cases hj : (j : ℕ) = (i : ℕ) + (k + 1)
    · have hi1 : (i : ℕ) + 1 < p + 1 := by omega
      rw [ite_eq_left hj, Finset.sum_eq_single ⟨(i : ℕ) + 1, hi1⟩]
      · have heq : (j : ℕ) = (i : ℕ) + 1 + k := by omega
        simp [heq]
      · intro r _ hr
        have hr' : (r : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hr (Fin.ext h)
        simp [hr']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr1 : (r : ℕ) = (i : ℕ) + 1
      · simp [hr1]; omega
      · simp [hr1]

/-- Nilpotency $K^{p+1} = 0$ of `nilpotentShiftMatrix p`. -/
theorem nilpotentShiftMatrix_pow_succ_eq_zero (p : ℕ) :
    nilpotentShiftMatrix p ^ (p + 1) = 0 := by
  ext i j
  rw [nilpotentShiftMatrix_pow_apply, Matrix.zero_apply, ite_eq_right]
  intro h
  have := j.isLt
  omega

/-- Right-multiplying `stageTaylorMatrix p c` by `nilpotentShiftMatrix p` shifts columns right,
producing $0$ in column $0$ and $c_i^{\mu - 1} / (\mu - 1)!$ in column $\mu \ge 1$. -/
theorem stageTaylorMatrix_mul_nilpotentShiftMatrix {s : ℕ} (p : ℕ) (c : Fin s → ℝ)
    (i : Fin s) (μ : Fin (p + 1)) :
    (stageTaylorMatrix p c * nilpotentShiftMatrix p) i μ =
      if (μ : ℕ) = 0 then 0
      else (c i) ^ ((μ : ℕ) - 1) / (((μ : ℕ) - 1).factorial : ℝ) := by
  rw [Matrix.mul_apply]
  split_ifs with hμ
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [nilpotentShiftMatrix_apply, ite_eq_right (by omega), mul_zero]
  · have hlt : (μ : ℕ) - 1 < p + 1 := by omega
    let r₀ : Fin (p + 1) := ⟨(μ : ℕ) - 1, hlt⟩
    rw [Finset.sum_eq_single r₀]
    · have heq : (μ : ℕ) = (r₀ : ℕ) + 1 := by simp only [r₀]; omega
      rw [nilpotentShiftMatrix_apply, ite_eq_left heq, mul_one, stageTaylorMatrix_apply]
    · intro r _ hr
      have hr' : (r : ℕ) + 1 ≠ (μ : ℕ) := by
        intro h
        apply hr
        exact Fin.ext (by simp only [r₀]; omega)
      rw [nilpotentShiftMatrix_apply, ite_eq_right hr'.symm, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Right-multiplying `stageTaylorMatrix p c` by $K^2$ produces $0$ in columns $0, 1$ and
$c_i^{\mu - 2} / (\mu - 2)!$ in column $\mu \ge 2$. -/
theorem stageTaylorMatrix_mul_nilpotentShiftMatrix_sq {s : ℕ} (p : ℕ) (c : Fin s → ℝ)
    (i : Fin s) (μ : Fin (p + 1)) :
    ((stageTaylorMatrix p c * (nilpotentShiftMatrix p ^ 2)) :
        Matrix (Fin s) (Fin (p + 1)) ℝ) i μ =
      if (μ : ℕ) < 2 then 0
      else (c i) ^ ((μ : ℕ) - 2) / (((μ : ℕ) - 2).factorial : ℝ) := by
  rw [Matrix.mul_apply]
  split_ifs with hμ
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [nilpotentShiftMatrix_pow_apply, ite_eq_right (by omega), mul_zero]
  · have hlt : (μ : ℕ) - 2 < p + 1 := by omega
    let r₀ : Fin (p + 1) := ⟨(μ : ℕ) - 2, hlt⟩
    rw [Finset.sum_eq_single r₀]
    · have heq : (μ : ℕ) = (r₀ : ℕ) + 2 := by simp only [r₀]; omega
      rw [nilpotentShiftMatrix_pow_apply, ite_eq_left heq, mul_one, stageTaylorMatrix_apply]
    · intro r _ hr
      have hr' : (r : ℕ) + 2 ≠ (μ : ℕ) := by
        intro h
        apply hr
        exact Fin.ext (by simp only [r₀]; omega)
      rw [nilpotentShiftMatrix_pow_apply, ite_eq_right hr'.symm, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Matrix exponential $E = \exp(K) \in \mathbb{R}^{(p+1)\times(p+1)}$ of the nilpotent shift
matrix `nilpotentShiftMatrix p`. -/
noncomputable def expNilpotentShiftMatrix (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  NormedSpace.exp (nilpotentShiftMatrix p)

/-- Definitional unfolding of `expNilpotentShiftMatrix`. -/
lemma expNilpotentShiftMatrix_def (p : ℕ) :
    expNilpotentShiftMatrix p = NormedSpace.exp (nilpotentShiftMatrix p) := by rfl

/-- Explicit upper-triangular entrywise formula for $E = \exp(K)$:
$E_{i,j} = 1 / (j - i)!$ for $i \le j$ and $0$ for $j < i$. -/
theorem expNilpotentShiftMatrix_apply (p : ℕ) (i j : Fin (p + 1)) :
    expNilpotentShiftMatrix p i j =
      if (i : ℕ) ≤ (j : ℕ) then (1 : ℝ) / (((j : ℕ) - (i : ℕ)).factorial : ℝ) else 0 := by
  rw [expNilpotentShiftMatrix_def, NormedSpace.exp_eq_tsum_rat]
  dsimp only
  have hfin : ∑' n : ℕ, ((n.factorial : ℚ)⁻¹) • nilpotentShiftMatrix p ^ n =
      ∑ n ∈ Finset.range (p + 1), ((n.factorial : ℚ)⁻¹) • nilpotentShiftMatrix p ^ n := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, nilpotentShiftMatrix_pow_succ_eq_zero, zero_mul, smul_zero]
  rw [hfin, Matrix.sum_apply]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · rw [ite_eq_left hij]
    have hlt : (j : ℕ) - (i : ℕ) < p + 1 := by have := j.isLt; omega
    rw [Finset.sum_eq_single ((j : ℕ) - (i : ℕ))]
    · have heq : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := by omega
      rw [Matrix.smul_apply, Rat.smul_def, nilpotentShiftMatrix_pow_apply, ite_eq_left heq,
        mul_one, Rat.cast_inv, Rat.cast_natCast, one_div]
    · intro n _ hn
      simp only [Matrix.smul_apply, Rat.smul_def, nilpotentShiftMatrix_pow_apply]
      rw [ite_eq_right (by omega), mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hlt))
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    simp only [Matrix.smul_apply, Rat.smul_def, nilpotentShiftMatrix_pow_apply]
    rw [ite_eq_right (by omega), mul_zero]

/-! ### Variable-Stepsize History Taylor Matrices $T(\sigma)$, $\widehat{T}(\sigma)$, and Columns -/

/-- Past-history Taylor matrix $T(\sigma) \in \mathbb{R}^{(\rho+1) \times (p+1)}$
(`main.tex:466-481`) whose $(l, \mu)$ entry is $(-\sum_{\nu=1}^l \sigma_\nu)^\mu / \mu!$. -/
noncomputable def pastHistoryTaylorMatrix (ρ p : ℕ) (σ : Fin ρ → ℝ) :
    Matrix (Fin (ρ + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun (l : Fin (ρ + 1)) (μ : Fin (p + 1)) ↦
    (-(∑ ν ∈ Finset.filter (fun i : Fin ρ ↦ (i : ℕ) < (l : ℕ)) Finset.univ, σ ν)) ^ (μ : ℕ) /
      ((μ : ℕ).factorial : ℝ)

/-- Definitional unfolding of `pastHistoryTaylorMatrix`. -/
lemma pastHistoryTaylorMatrix_def (ρ p : ℕ) (σ : Fin ρ → ℝ) :
    pastHistoryTaylorMatrix ρ p σ =
      Matrix.of fun (l : Fin (ρ + 1)) (μ : Fin (p + 1)) ↦
        (-(∑ ν ∈ Finset.filter (fun i : Fin ρ ↦ (i : ℕ) < (l : ℕ)) Finset.univ, σ ν)) ^
          (μ : ℕ) / ((μ : ℕ).factorial : ℝ) := by rfl

/-- Entrywise evaluation of `pastHistoryTaylorMatrix`. -/
@[simp, grind =] lemma pastHistoryTaylorMatrix_apply (ρ p : ℕ) (σ : Fin ρ → ℝ)
    (l : Fin (ρ + 1)) (μ : Fin (p + 1)) :
    pastHistoryTaylorMatrix ρ p σ l μ =
      (-(∑ ν ∈ Finset.filter (fun i : Fin ρ ↦ (i : ℕ) < (l : ℕ)) Finset.univ, σ ν)) ^
        (μ : ℕ) / ((μ : ℕ).factorial : ℝ) := by rfl

/-- Row $0$ of `pastHistoryTaylorMatrix` is $[1, 0, \dots, 0]$. -/
lemma pastHistoryTaylorMatrix_zero_row (ρ p : ℕ) (σ : Fin ρ → ℝ)
    (μ : Fin (p + 1)) :
    pastHistoryTaylorMatrix ρ p σ 0 μ = if (μ : ℕ) = 0 then 1 else 0 := by
  have hempty : Finset.filter (fun i : Fin ρ ↦ (i : ℕ) < ((0 : Fin (ρ + 1)) : ℕ)) Finset.univ =
      ∅ := by
    ext i; simp
  rw [pastHistoryTaylorMatrix_apply, hempty, Finset.sum_empty, neg_zero]
  split_ifs with hμ
  · simp [hμ]
  · simp [zero_pow hμ]

/-- Future-shifted history Taylor matrix
$\widehat{T}(\sigma) \in \mathbb{R}^{(\rho+1) \times (p+1)}$ (`main.tex:486-497`) whose row $0$ is
$[1, 1, 1/2!, \dots, 1/p!]$ and row $l \ge 1$ is row $l - 1$ of $T(\sigma)$. -/
noncomputable def futureHistoryTaylorMatrix (ρ p : ℕ) (σ : Fin ρ → ℝ) :
    Matrix (Fin (ρ + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun (l : Fin (ρ + 1)) (μ : Fin (p + 1)) ↦
    if (l : ℕ) = 0 then
      (1 : ℝ) / ((μ : ℕ).factorial : ℝ)
    else
      pastHistoryTaylorMatrix ρ p σ ⟨(l : ℕ) - 1, by have := l.isLt; omega⟩ μ

/-- Definitional unfolding of `futureHistoryTaylorMatrix`. -/
lemma futureHistoryTaylorMatrix_def (ρ p : ℕ) (σ : Fin ρ → ℝ) :
    futureHistoryTaylorMatrix ρ p σ =
      Matrix.of fun (l : Fin (ρ + 1)) (μ : Fin (p + 1)) ↦
        if (l : ℕ) = 0 then
          (1 : ℝ) / ((μ : ℕ).factorial : ℝ)
        else
          pastHistoryTaylorMatrix ρ p σ ⟨(l : ℕ) - 1, by have := l.isLt; omega⟩ μ := by rfl

/-- Entrywise evaluation of `futureHistoryTaylorMatrix`. -/
@[simp, grind =] lemma futureHistoryTaylorMatrix_apply (ρ p : ℕ) (σ : Fin ρ → ℝ)
    (l : Fin (ρ + 1)) (μ : Fin (p + 1)) :
    futureHistoryTaylorMatrix ρ p σ l μ =
      if (l : ℕ) = 0 then
        (1 : ℝ) / ((μ : ℕ).factorial : ℝ)
      else
        pastHistoryTaylorMatrix ρ p σ ⟨(l : ℕ) - 1, by have := l.isLt; omega⟩ μ := by rfl

/-- Higher-order stage Taylor column $C_k(\sigma) = c(\sigma)^k / k! \in \mathbb{R}^s$
(`main.tex:539-540`). -/
noncomputable def stageTaylorCol {s : ℕ} (k : ℕ) (c : Fin s → ℝ) : Fin s → ℝ :=
  fun i ↦ (c i) ^ k / (k.factorial : ℝ)

/-- Definitional unfolding of `stageTaylorCol`. -/
lemma stageTaylorCol_def {s : ℕ} (k : ℕ) (c : Fin s → ℝ) :
    stageTaylorCol k c = fun i ↦ (c i) ^ k / (k.factorial : ℝ) := by rfl

/-- Evaluation formula for `stageTaylorCol`. -/
@[simp, grind =] lemma stageTaylorCol_apply {s : ℕ} (k : ℕ) (c : Fin s → ℝ) (i : Fin s) :
    stageTaylorCol k c i = (c i) ^ k / (k.factorial : ℝ) := by rfl

/-- Higher-order past-history Taylor column
$T_{p+1}(\sigma) \in \mathbb{R}^{\rho+1}$ (`main.tex:541-545`) with entry $0$ at $l = 0$ and
$(-\sum_{\nu=1}^l \sigma_\nu)^{p+1} / (p+1)!$ at $l \ge 1$. -/
noncomputable def pastHistoryTaylorCol (ρ p : ℕ) (σ : Fin ρ → ℝ) : Fin (ρ + 1) → ℝ :=
  fun l ↦
    (-(∑ ν ∈ Finset.filter (fun i : Fin ρ ↦ (i : ℕ) < (l : ℕ)) Finset.univ, σ ν)) ^ (p + 1) /
      ((p + 1).factorial : ℝ)

/-- Definitional unfolding of `pastHistoryTaylorCol`. -/
lemma pastHistoryTaylorCol_def (ρ p : ℕ) (σ : Fin ρ → ℝ) :
    pastHistoryTaylorCol ρ p σ = fun l : Fin (ρ + 1) ↦
      (-(∑ ν ∈ Finset.filter (fun i : Fin ρ ↦ (i : ℕ) < (l : ℕ)) Finset.univ, σ ν)) ^ (p + 1) /
        ((p + 1).factorial : ℝ) := by rfl

/-- Evaluation formula for `pastHistoryTaylorCol`. -/
@[simp, grind =] lemma pastHistoryTaylorCol_apply (ρ p : ℕ) (σ : Fin ρ → ℝ) (l : Fin (ρ + 1)) :
    pastHistoryTaylorCol ρ p σ l =
      (-(∑ ν ∈ Finset.filter (fun i : Fin ρ ↦ (i : ℕ) < (l : ℕ)) Finset.univ, σ ν)) ^ (p + 1) /
        ((p + 1).factorial : ℝ) := by rfl

/-- Higher-order future-history Taylor column
$\widehat{T}_{p+1}(\sigma) \in \mathbb{R}^{\rho+1}$ (`main.tex:547-551`) with entry $1/(p+1)!$ at
$l = 0$, $0$ at $l = 1$, and $(-\sum_{\nu=1}^{l-1} \sigma_\nu)^{p+1} / (p+1)!$ at $l \ge 2$. -/
noncomputable def futureHistoryTaylorCol (ρ p : ℕ) (σ : Fin ρ → ℝ) : Fin (ρ + 1) → ℝ :=
  fun l ↦
    if (l : ℕ) = 0 then
      (1 : ℝ) / ((p + 1).factorial : ℝ)
    else
      pastHistoryTaylorCol ρ p σ ⟨(l : ℕ) - 1, by have := l.isLt; omega⟩

/-- Definitional unfolding of `futureHistoryTaylorCol`. -/
lemma futureHistoryTaylorCol_def (ρ p : ℕ) (σ : Fin ρ → ℝ) :
    futureHistoryTaylorCol ρ p σ = fun l : Fin (ρ + 1) ↦
      if (l : ℕ) = 0 then
        (1 : ℝ) / ((p + 1).factorial : ℝ)
      else
        pastHistoryTaylorCol ρ p σ ⟨(l : ℕ) - 1, by have := l.isLt; omega⟩ := by rfl

/-- Evaluation formula for `futureHistoryTaylorCol`. -/
@[simp, grind =] lemma futureHistoryTaylorCol_apply (ρ p : ℕ) (σ : Fin ρ → ℝ) (l : Fin (ρ + 1)) :
    futureHistoryTaylorCol ρ p σ l =
      if (l : ℕ) = 0 then
        (1 : ℝ) / ((p + 1).factorial : ℝ)
      else
        pastHistoryTaylorCol ρ p σ ⟨(l : ℕ) - 1, by have := l.isLt; omega⟩ := by rfl

private lemma sum_filter_lt_ones (ρ : ℕ) (l : Fin (ρ + 1)) :
    (∑ _ ∈ Finset.filter (fun i : Fin ρ ↦ (i : ℕ) < (l : ℕ)) Finset.univ, (1 : ℝ)) =
      ((l : ℕ) : ℝ) := by
  have hcard : (Finset.filter (fun i : Fin ρ ↦ (i : ℕ) < (l : ℕ)) Finset.univ).card =
      (l : ℕ) := by
    have heq : Finset.filter (fun i : Fin ρ ↦ (i : ℕ) < (l : ℕ)) Finset.univ =
        (Finset.range (l : ℕ)).attach.image
          fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) (Nat.lt_succ_iff.mp l.isLt)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi; exact ⟨(i : ℕ), hi, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro x y h; exact Subtype.ext (congrArg Fin.val h)
  simp [hcard]

/-- At constant stepsize $\sigma = e$, multiplying the past-history Taylor matrix on the right by
$E = \exp(K)$ yields the future-history Taylor matrix: $T(e) \exp(K) = \widehat{T}(e)$. -/
theorem pastHistoryTaylorMatrix_one_mul_expNilpotentShiftMatrix (ρ p : ℕ) :
    pastHistoryTaylorMatrix ρ p (fun _ ↦ 1) * expNilpotentShiftMatrix p =
      futureHistoryTaylorMatrix ρ p (fun _ ↦ 1) := by
  ext l μ
  rw [Matrix.mul_apply, futureHistoryTaylorMatrix_apply]
  have hterm : ∀ k : Fin (p + 1),
      pastHistoryTaylorMatrix ρ p (fun _ ↦ 1) l k * expNilpotentShiftMatrix p k μ =
        if (k : ℕ) ≤ (μ : ℕ) then
          (((-(l : ℝ)) ^ (k : ℕ) * (1 : ℝ) ^ ((μ : ℕ) - (k : ℕ)) *
            ((μ : ℕ).choose (k : ℕ) : ℝ)) / ((μ : ℕ).factorial : ℝ))
        else 0 := by
    intro k
    rw [pastHistoryTaylorMatrix_apply, expNilpotentShiftMatrix_apply, sum_filter_lt_ones]
    by_cases hk : (k : ℕ) ≤ (μ : ℕ)
    · rw [ite_eq_left hk, ite_eq_left hk]
      have hfac : ((k : ℕ).factorial : ℝ) * (((μ : ℕ) - (k : ℕ)).factorial : ℝ) *
          ((μ : ℕ).choose (k : ℕ) : ℝ) = ((μ : ℕ).factorial : ℝ) := by
        exact_mod_cast (by rw [mul_comm, ← Nat.choose_mul_factorial_mul_factorial hk]; ring :
          (k : ℕ).factorial * ((μ : ℕ) - (k : ℕ)).factorial * (μ : ℕ).choose (k : ℕ) =
            (μ : ℕ).factorial)
      have hk_ne : ((k : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmk_ne : (((μ : ℕ) - (k : ℕ)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hμ_ne : ((μ : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hk_ne, hmk_ne, hμ_ne]
      rw [← hfac]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
  simp_rw [hterm]
  have hrange : (∑ k : Fin (p + 1),
      if (k : ℕ) ≤ (μ : ℕ) then
        (((-(l : ℝ)) ^ (k : ℕ) * (1 : ℝ) ^ ((μ : ℕ) - (k : ℕ)) *
          ((μ : ℕ).choose (k : ℕ) : ℝ)) / ((μ : ℕ).factorial : ℝ))
      else 0) =
      (∑ k ∈ Finset.range ((μ : ℕ) + 1),
        (-(l : ℝ)) ^ k * (1 : ℝ) ^ ((μ : ℕ) - k) * ((μ : ℕ).choose k : ℝ)) /
        ((μ : ℕ).factorial : ℝ) := by
    rw [← Finset.sum_filter]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    congr 1
    refine Finset.sum_nbij (fun k : Fin (p + 1) ↦ (k : ℕ)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_range] at hn
      refine ⟨⟨n, lt_of_le_of_lt (Nat.lt_succ_iff.mp hn) μ.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Nat.lt_succ_iff.mp hn
    · intro _ _; rfl
  rw [hrange, ← add_pow (-(l : ℝ)) (1 : ℝ) (μ : ℕ)]
  by_cases hl0 : (l : ℕ) = 0
  · rw [ite_eq_left hl0, hl0]
    simp
  · rw [ite_eq_right hl0, pastHistoryTaylorMatrix_apply, sum_filter_lt_ones]
    have hshift : (-(l : ℝ)) + 1 = -(((l : ℕ) - 1 : ℕ) : ℝ) := by
      have hl1 : 1 ≤ (l : ℕ) := Nat.one_le_iff_ne_zero.mpr hl0
      rw [Nat.cast_sub hl1]; ring
    dsimp only
    rw [hshift]

/-! ### Constant and Variable-Stepsize Matrix Order Conditions -/

/-- Constant-stepsize SGLM order-$p$ and stage-order-$q = p$ algebraic conditions `\eqref{OC.SGLMs}`
(`main.tex:188-193`):
$C = A C K + \overline{A} C K^2 + U W$ and $W E = B C K + \overline{B} C K^2 + V W$. -/
def ConstantSGLM.SatisfiesConstantOrderConditions {s r p : ℕ} (M : ConstantSGLM s r p) : Prop :=
  let C := stageTaylorMatrix p M.c
  let K := nilpotentShiftMatrix p
  let E := expNilpotentShiftMatrix p
  C = M.A * C * K + M.Abar * C * (K ^ 2) + M.U * M.W ∧
    M.W * E = M.B * C * K + M.Bbar * C * (K ^ 2) + M.V * M.W

/-- Definitional unfolding of `ConstantSGLM.SatisfiesConstantOrderConditions`. -/
lemma ConstantSGLM.satisfiesConstantOrderConditions_def {s r p : ℕ} (M : ConstantSGLM s r p) :
    M.SatisfiesConstantOrderConditions =
      (let C := stageTaylorMatrix p M.c
       let K := nilpotentShiftMatrix p
       let E := expNilpotentShiftMatrix p
       C = M.A * C * K + M.Abar * C * (K ^ 2) + M.U * M.W ∧
         M.W * E = M.B * C * K + M.Bbar * C * (K ^ 2) + M.V * M.W) := by rfl

namespace VSSDIMSIM

/-- Freeze a VS SDIMSIM at stepsize ratio $\sigma$ with output combination matrix $\beta$ into a
`ConstantSGLM` with $W = \beta T(\sigma)$. -/
noncomputable def toConstantSGLM {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (p : ℕ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) : ConstantSGLM s r p where
  A := M.A σ
  Abar := M.Abar σ
  U := M.U σ
  B := M.B σ
  Bbar := M.Bbar σ
  V := M.V σ
  c := M.c σ
  W := β * pastHistoryTaylorMatrix ρ p σ

/-- Definitional unfolding of `VSSDIMSIM.toConstantSGLM`. -/
lemma toConstantSGLM_def {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (p : ℕ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) :
    M.toConstantSGLM p β σ =
      ⟨M.A σ, M.Abar σ, M.U σ, M.B σ, M.Bbar σ, M.V σ, M.c σ,
        β * pastHistoryTaylorMatrix ρ p σ⟩ := by rfl

/-- Matrix algebraic form `\eqref{OC.Matrix}` (`main.tex:505-511`) of the order-$p$ and
stage-order-$q = p$ conditions at $(\beta, \sigma)$:
$C(\sigma) = A(\sigma) C(\sigma) K + \overline{A}(\sigma) C(\sigma) K^2 + U(\sigma) \beta T(\sigma)$
and
$\beta \widehat{T}(\sigma) = B(\sigma) C(\sigma) K + \overline{B}(\sigma) C(\sigma) K^2 +
V(\sigma) \beta T(\sigma)$. -/
def SatisfiesOrderConditions {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (p : ℕ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) : Prop :=
  let C := stageTaylorMatrix p (M.c σ)
  let K := nilpotentShiftMatrix p
  let T := pastHistoryTaylorMatrix ρ p σ
  let That := futureHistoryTaylorMatrix ρ p σ
  C = M.A σ * C * K + M.Abar σ * C * (K ^ 2) + M.U σ * β * T ∧
    β * That = M.B σ * C * K + M.Bbar σ * C * (K ^ 2) + M.V σ * β * T

/-- Definitional unfolding of `VSSDIMSIM.SatisfiesOrderConditions`. -/
lemma satisfiesOrderConditions_def {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (p : ℕ)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (σ : Fin ρ → ℝ) :
    M.SatisfiesOrderConditions p β σ =
      (let C := stageTaylorMatrix p (M.c σ)
       let K := nilpotentShiftMatrix p
       let T := pastHistoryTaylorMatrix ρ p σ
       let That := futureHistoryTaylorMatrix ρ p σ
       C = M.A σ * C * K + M.Abar σ * C * (K ^ 2) + M.U σ * β * T ∧
         β * That = M.B σ * C * K + M.Bbar σ * C * (K ^ 2) + M.V σ * β * T) := by rfl

/-- At constant stepsize $\sigma = e$, the variable-stepsize order conditions `\eqref{OC.Matrix}`
coincide with the constant-stepsize SGLM order conditions `\eqref{OC.SGLMs}` for
$W = \beta T(e)$. -/
theorem satisfiesConstantOrderConditions_toConstantSGLM_iff {s r ρ : ℕ} (M : VSSDIMSIM s r ρ)
    (p : ℕ) (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) :
    (M.toConstantSGLM p β (fun _ ↦ 1)).SatisfiesConstantOrderConditions ↔
      M.SatisfiesOrderConditions p β (fun _ ↦ 1) := by
  rw [ConstantSGLM.satisfiesConstantOrderConditions_def, satisfiesOrderConditions_def,
    toConstantSGLM_def]
  dsimp only
  rw [Matrix.mul_assoc β (pastHistoryTaylorMatrix ρ p (fun _ ↦ 1)) (expNilpotentShiftMatrix p),
    pastHistoryTaylorMatrix_one_mul_expNilpotentShiftMatrix, Matrix.mul_assoc (M.U _),
    Matrix.mul_assoc (M.V _)]

end VSSDIMSIM

/-! ### Local Discretization Defects (`\eqref{Approximate}`, `\eqref{Errors}`) -/

/-- Stage local discretization defect $d_1(x_{n+1}) \in \mathbb{R}^s$ obtained by dividing
`\eqref{Errors}` (`main.tex:373-377`) by the positive local stepsize $h_n = G.\mathrm{stepSize}\,n$.
-/
noncomputable def stageDefect {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (y : ℝ → ℝ) (n : ℤ) : Fin s → ℝ :=
  fun i ↦
    (y (G.point n + M.c (G.stepRatioVec ρ n) i * G.stepSize n) -
      G.stepSize n * ∑ j : Fin s,
        M.A (G.stepRatioVec ρ n) i j *
          deriv y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n) -
      G.stepSize n ^ 2 * ∑ j : Fin s,
        M.Abar (G.stepRatioVec ρ n) i j *
          iteratedDeriv 2 y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n) -
      ∑ j : Fin r, M.U (G.stepRatioVec ρ n) i j *
        ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))) / G.stepSize n

/-- Definitional unfolding of `stageDefect`. -/
lemma stageDefect_def {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (y : ℝ → ℝ) (n : ℤ) :
    stageDefect M G β y n = fun i ↦
      (y (G.point n + M.c (G.stepRatioVec ρ n) i * G.stepSize n) -
        G.stepSize n * ∑ j : Fin s,
          M.A (G.stepRatioVec ρ n) i j *
            deriv y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n) -
        G.stepSize n ^ 2 * ∑ j : Fin s,
          M.Abar (G.stepRatioVec ρ n) i j *
            iteratedDeriv 2 y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n) -
        ∑ j : Fin r, M.U (G.stepRatioVec ρ n) i j *
          ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))) / G.stepSize n := by rfl

/-- Componentwise evaluation of `stageDefect`. -/
@[simp, grind =] lemma stageDefect_apply {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (y : ℝ → ℝ) (n : ℤ) (i : Fin s) :
    stageDefect M G β y n i =
      (y (G.point n + M.c (G.stepRatioVec ρ n) i * G.stepSize n) -
        G.stepSize n * ∑ j : Fin s,
          M.A (G.stepRatioVec ρ n) i j *
            deriv y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n) -
        G.stepSize n ^ 2 * ∑ j : Fin s,
          M.Abar (G.stepRatioVec ρ n) i j *
            iteratedDeriv 2 y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n) -
        ∑ j : Fin r, M.U (G.stepRatioVec ρ n) i j *
          ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))) / G.stepSize n := by rfl

/-- Output local discretization defect $d_2(x_{n+1}) \in \mathbb{R}^r$ obtained by dividing
`\eqref{Errors}` (`main.tex:379-382`) by the positive local stepsize $h_n = G.\mathrm{stepSize}\,n$.
-/
noncomputable def outputDefect {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (y : ℝ → ℝ) (n : ℤ) : Fin r → ℝ :=
  fun i ↦
    ((∑ l : Fin (ρ + 1), β i l * y (G.point (n + 1 - (l : ℕ)))) -
      G.stepSize n * ∑ j : Fin s,
        M.B (G.stepRatioVec ρ n) i j *
          deriv y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n) -
      G.stepSize n ^ 2 * ∑ j : Fin s,
        M.Bbar (G.stepRatioVec ρ n) i j *
          iteratedDeriv 2 y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n) -
      ∑ j : Fin r, M.V (G.stepRatioVec ρ n) i j *
        ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))) / G.stepSize n

/-- Definitional unfolding of `outputDefect`. -/
lemma outputDefect_def {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (y : ℝ → ℝ) (n : ℤ) :
    outputDefect M G β y n = fun i ↦
      ((∑ l : Fin (ρ + 1), β i l * y (G.point (n + 1 - (l : ℕ)))) -
        G.stepSize n * ∑ j : Fin s,
          M.B (G.stepRatioVec ρ n) i j *
            deriv y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n) -
        G.stepSize n ^ 2 * ∑ j : Fin s,
          M.Bbar (G.stepRatioVec ρ n) i j *
            iteratedDeriv 2 y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n) -
        ∑ j : Fin r, M.V (G.stepRatioVec ρ n) i j *
          ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))) / G.stepSize n := by rfl

/-- Componentwise evaluation of `outputDefect`. -/
@[simp, grind =] lemma outputDefect_apply {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (y : ℝ → ℝ) (n : ℤ) (i : Fin r) :
    outputDefect M G β y n i =
      ((∑ l : Fin (ρ + 1), β i l * y (G.point (n + 1 - (l : ℕ)))) -
        G.stepSize n * ∑ j : Fin s,
          M.B (G.stepRatioVec ρ n) i j *
            deriv y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n) -
        G.stepSize n ^ 2 * ∑ j : Fin s,
          M.Bbar (G.stepRatioVec ρ n) i j *
            iteratedDeriv 2 y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n) -
        ∑ j : Fin r, M.V (G.stepRatioVec ρ n) i j *
          ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ)))) / G.stepSize n := by rfl

/-- Equivalence between `stageDefect` and the first equation of `\eqref{Approximate}`
(`main.tex:360-362`). -/
theorem stageDefect_eq_approximate {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (y : ℝ → ℝ) (n : ℤ)
    (f g : (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (hf : ∀ j : Fin s,
      f (fun _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)) 0 =
        deriv y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n))
    (hg : ∀ j : Fin s,
      g (fun _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)) 0 =
        iteratedDeriv 2 y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n))
    (i : Fin s) :
    y (G.point n + M.c (G.stepRatioVec ρ n) i * G.stepSize n) =
      M.stageStep f g (G.stepSize n) (G.stepRatioVec ρ n)
        (fun j _ ↦ ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ))))
        (fun j _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)) i 0 +
      (G.stepSize n • stageDefect M G β y n) i := by
  simp only [VSSDIMSIM.stageStep_apply, stageDefect_apply, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, hf, hg]
  rw [mul_div_cancel₀ _ (G.stepSize_ne_zero n)]
  ring

/-- Equivalence between `outputDefect` and the second equation of `\eqref{Approximate}`
(`main.tex:363-365`). -/
theorem outputDefect_eq_approximate {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (y : ℝ → ℝ) (n : ℤ)
    (f g : (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (hf : ∀ j : Fin s,
      f (fun _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)) 0 =
        deriv y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n))
    (hg : ∀ j : Fin s,
      g (fun _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)) 0 =
        iteratedDeriv 2 y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n))
    (i : Fin r) :
    (∑ l : Fin (ρ + 1), β i l * y (G.point (n + 1 - (l : ℕ)))) =
      M.outputStep f g (G.stepSize n) (G.stepRatioVec ρ n)
        (fun j _ ↦ ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ))))
        (fun j _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)) i 0 +
      (G.stepSize n • outputDefect M G β y n) i := by
  simp only [VSSDIMSIM.outputStep_apply, outputDefect_apply, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, hf, hg]
  rw [mul_div_cancel₀ _ (G.stepSize_ne_zero n)]
  ring

private lemma ode_secondDeriv_component (f : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (hf : Differentiable ℝ f)
    {y : ℝ → ℝ} (hy : ∀ x : ℝ, HasDerivAt y (f (fun _ ↦ y x) 0) x) (x : ℝ) :
    secondDerivVectorField f (fun _ ↦ y x) 0 = iteratedDeriv 2 y x := by
  let emb : ℝ →L[ℝ] Fin 1 → ℝ :=
    ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ
  let pr : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hy_vec : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ emb (y s)) (f (fun _ ↦ y t)) t := by
    intro t
    have heq : emb (f (fun _ ↦ y t) 0) = f (fun _ ↦ y t) :=
      funext fun j ↦ congrArg (f (fun _ ↦ y t)) (Subsingleton.elim 0 j)
    exact heq ▸ emb.hasFDerivAt.comp_hasDerivAt t (hy t)
  have hcomp : HasDerivAt (fun s ↦ f (emb (y s)))
      (secondDerivVectorField f (fun _ ↦ y x)) x := by
    rw [secondDerivVectorField_apply]
    exact HasFDerivAt.comp_hasDerivAt x (hf (emb (y x))).hasFDerivAt (hy_vec x)
  have hcomp0 : HasDerivAt (fun s ↦ f (fun _ ↦ y s) 0)
      (secondDerivVectorField f (fun _ ↦ y x) 0) x :=
    pr.hasFDerivAt.comp_hasDerivAt x hcomp
  have hy_deriv : deriv y = fun s ↦ f (fun _ ↦ y s) 0 := funext fun s ↦ (hy s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hy_deriv, hcomp0.deriv]

/-- When $y : \mathbb{R} \to \mathbb{R}$ solves an autonomous ODE $y'(x) = f(y(x))$ with
differentiable vector field $f : \mathbb{R}^1 \to \mathbb{R}^1$ and second-derivative vector field
$g = \mathrm{secondDerivVectorField}\,f$, `stageDefect` satisfies `\eqref{Approximate}` directly. -/
theorem stageDefect_eq_approximate_ode {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (f : (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (hf : Differentiable ℝ f) {y : ℝ → ℝ}
    (hy : ∀ x : ℝ, HasDerivAt y (f (fun _ ↦ y x) 0) x) (n : ℤ) (i : Fin s) :
    y (G.point n + M.c (G.stepRatioVec ρ n) i * G.stepSize n) =
      M.stageStep f (secondDerivVectorField f) (G.stepSize n) (G.stepRatioVec ρ n)
        (fun j _ ↦ ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ))))
        (fun j _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)) i 0 +
      (G.stepSize n • stageDefect M G β y n) i :=
  stageDefect_eq_approximate M G β y n f (secondDerivVectorField f)
    (fun _ ↦ ((hy _).deriv).symm) (fun _ ↦ ode_secondDeriv_component f hf hy _) i

/-- When $y : \mathbb{R} \to \mathbb{R}$ solves an autonomous ODE $y'(x) = f(y(x))$ with
differentiable vector field $f : \mathbb{R}^1 \to \mathbb{R}^1$ and second-derivative vector field
$g = \mathrm{secondDerivVectorField}\,f$, `outputDefect` satisfies `\eqref{Approximate}`
directly. -/
theorem outputDefect_eq_approximate_ode {s r ρ : ℕ} (M : VSSDIMSIM s r ρ) (G : NonuniformGrid)
    (β : Matrix (Fin r) (Fin (ρ + 1)) ℝ) (f : (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (hf : Differentiable ℝ f) {y : ℝ → ℝ}
    (hy : ∀ x : ℝ, HasDerivAt y (f (fun _ ↦ y x) 0) x) (n : ℤ) (i : Fin r) :
    (∑ l : Fin (ρ + 1), β i l * y (G.point (n + 1 - (l : ℕ)))) =
      M.outputStep f (secondDerivVectorField f) (G.stepSize n) (G.stepRatioVec ρ n)
        (fun j _ ↦ ∑ l : Fin (ρ + 1), β j l * y (G.point (n - (l : ℕ))))
        (fun j _ ↦ y (G.point n + M.c (G.stepRatioVec ρ n) j * G.stepSize n)) i 0 +
      (G.stepSize n • outputDefect M G β y n) i :=
  outputDefect_eq_approximate M G β y n f (secondDerivVectorField f)
    (fun _ ↦ ((hy _).deriv).symm) (fun _ ↦ ode_secondDeriv_component f hf hy _) i

end Papers.arxiv_2105_05668
