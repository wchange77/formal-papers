module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine P. Leeman, Johannes Köhler,
   Melanie N. Zeilinger, "Guaranteed Robust Nonlinear MPC via Disturbance Feedback",
   arXiv:2509.18760, https://arxiv.org/abs/2509.18760. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Problem Setup: Norms, Uncertain Nonlinear Dynamics, Constraints, and Quadratic Costs

Stacked state-input vectors, componentwise absolute values, $\ell_\infty$ and $\ell_1$ norms,
uncertain discrete-time nonlinear dynamics, compact polytopic state-input constraints, and
quadratic stage/terminal costs with coercivity and Lipschitz bounds for *Guaranteed Robust
Nonlinear MPC via Disturbance Feedback* (`arXiv:2509.18760v1`).

## Main declarations

- `Papers.arxiv_2509_18760.stackXU`, `Papers.arxiv_2509_18760.vecAbs`,
  `Papers.arxiv_2509_18760.unitInfBall`, `Papers.arxiv_2509_18760.vecL1Norm`,
  `Papers.arxiv_2509_18760.matInfNorm`: stacked vectors, unit $\ell_\infty$ ball, and dual norms.
- `Papers.arxiv_2509_18760.nonlinearStep`, `Papers.arxiv_2509_18760.nonlinearRollout`,
  `Papers.arxiv_2509_18760.IsWellPosedSystem`, `Papers.arxiv_2509_18760.constraintPolytope`,
  `Papers.arxiv_2509_18760.IsAdmissibleConstraintSet`, `Papers.arxiv_2509_18760.stageCost`,
  `Papers.arxiv_2509_18760.terminalCost`: uncertain nonlinear dynamics, polytopic constraints,
  and quadratic costs.

## Source correspondence

- §I Notation (`root.tex` lines 117–128): `stackXU`, `vecAbs`, `unitInfBall`, `vecL1Norm`,
  `matInfNorm`.
- §II Problem Setup: `nonlinearStep`, `nonlinearRollout`,
  `IsWellPosedSystem`, `constraintPolytope`, `IsAdmissibleConstraintSet`, `stageCost`,
  `terminalCost`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix
open scoped NNReal

namespace Papers.arxiv_2509_18760

/-! ## §I Notation: Stacked Vectors, Componentwise Bounds, and $\ell_1$/$\ell_\infty$ Norms -/

section Notation

/-- Stacked state-input vector $(x, u) \in \mathbb{R}^{n_{\mathrm{x}} + n_{\mathrm{u}}}$ indexed by
`Fin nx ⊕ Fin nu`. -/
def stackXU {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) : Fin nx ⊕ Fin nu → ℝ :=
  Sum.elim x u

theorem stackXU_def {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    stackXU x u = Sum.elim x u :=
  rfl

@[simp, grind =]
theorem stackXU_inl {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) (i : Fin nx) :
    stackXU x u (Sum.inl i) = x i :=
  rfl

@[simp, grind =]
theorem stackXU_inr {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) (j : Fin nu) :
    stackXU x u (Sum.inr j) = u j :=
  rfl

@[simp]
theorem stackXU_zero {nx nu : ℕ} :
    stackXU (0 : Fin nx → ℝ) (0 : Fin nu → ℝ) = 0 := by
  ext r
  cases r <;> rfl

@[simp]
theorem stackXU_add {nx nu : ℕ} (x₁ x₂ : Fin nx → ℝ) (u₁ u₂ : Fin nu → ℝ) :
    stackXU (x₁ + x₂) (u₁ + u₂) = stackXU x₁ u₁ + stackXU x₂ u₂ := by
  ext r
  cases r <;> rfl

@[simp]
theorem stackXU_sub {nx nu : ℕ} (x₁ x₂ : Fin nx → ℝ) (u₁ u₂ : Fin nu → ℝ) :
    stackXU (x₁ - x₂) (u₁ - u₂) = stackXU x₁ u₁ - stackXU x₂ u₂ := by
  ext r
  cases r <;> rfl

/-- The $\ell_\infty$ norm of `Sum.elim x u` coincides with the product $\ell_\infty$ norm
`‖(x, u)‖ = max ‖x‖ ‖u‖`. -/
@[simp, grind =]
theorem norm_sumElim {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    ‖(Sum.elim x u : Fin nx ⊕ Fin nu → ℝ)‖ = ‖(x, u)‖ := by
  rw [Prod.norm_def]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    rintro (i | j)
    · exact (norm_le_pi_norm x i).trans (le_max_left _ _)
    · exact (norm_le_pi_norm u j).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      exact norm_le_pi_norm (Sum.elim x u) (Sum.inl i)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      exact norm_le_pi_norm (Sum.elim x u) (Sum.inr j)

@[simp, grind =]
theorem norm_stackXU {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    ‖stackXU x u‖ = ‖(x, u)‖ :=
  norm_sumElim x u

/-- Componentwise absolute value $|v| \in \mathbb{R}^n$ of a vector $v \in \mathbb{R}^n$. -/
def vecAbs {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ |v i|

theorem vecAbs_def {n : ℕ} (v : Fin n → ℝ) : vecAbs v = fun i ↦ |v i| :=
  rfl

@[simp, grind =]
theorem vecAbs_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : vecAbs v i = |v i| :=
  rfl

@[simp]
theorem vecAbs_zero {n : ℕ} : vecAbs (0 : Fin n → ℝ) = 0 := by
  ext i
  simp

@[simp]
theorem vecAbs_neg {n : ℕ} (v : Fin n → ℝ) : vecAbs (-v) = vecAbs v := by
  ext i
  simp

theorem vecAbs_sub_comm {n : ℕ} (u v : Fin n → ℝ) : vecAbs (u - v) = vecAbs (v - u) := by
  ext i
  exact abs_sub_comm (u i) (v i)

theorem vecAbs_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecAbs v :=
  fun i ↦ abs_nonneg (v i)

theorem vecAbs_le_iff {n : ℕ} {v s : Fin n → ℝ} :
    vecAbs v ≤ s ↔ ∀ i, |v i| ≤ s i :=
  Iff.rfl

@[simp]
theorem norm_vecAbs {n : ℕ} (v : Fin n → ℝ) : ‖vecAbs v‖ = ‖v‖ := by
  simp only [Pi.norm_def, vecAbs_apply, Real.nnNorm_abs]

theorem vecAbs_add_le {n : ℕ} (u v : Fin n → ℝ) :
    vecAbs (u + v) ≤ vecAbs u + vecAbs v :=
  fun i ↦ abs_add_le (u i) (v i)

/-- Unit $\ell_\infty$ ball $\mathcal{B}^m = \{d \in \mathbb{R}^m \mid \|d\|_\infty \le 1\}$. -/
def unitInfBall (m : ℕ) : Set (Fin m → ℝ) :=
  {d | ‖d‖ ≤ 1}

theorem unitInfBall_def (m : ℕ) : unitInfBall m = {d : Fin m → ℝ | ‖d‖ ≤ 1} :=
  rfl

theorem mem_unitInfBall_iff_norm_le_one {m : ℕ} {d : Fin m → ℝ} :
    d ∈ unitInfBall m ↔ ‖d‖ ≤ 1 :=
  Iff.rfl

@[simp, grind =]
theorem mem_unitInfBall_iff {m : ℕ} {d : Fin m → ℝ} :
    d ∈ unitInfBall m ↔ ∀ i : Fin m, |d i| ≤ 1 := by
  rw [mem_unitInfBall_iff_norm_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Real.norm_eq_abs]

theorem norm_le_one_of_mem_unitInfBall {m : ℕ} {d : Fin m → ℝ} (hd : d ∈ unitInfBall m) :
    ‖d‖ ≤ 1 :=
  hd

theorem zero_mem_unitInfBall (m : ℕ) : (0 : Fin m → ℝ) ∈ unitInfBall m := by
  simp [unitInfBall]

theorem neg_mem_unitInfBall {m : ℕ} {d : Fin m → ℝ} (hd : d ∈ unitInfBall m) :
    -d ∈ unitInfBall m := by
  simpa [mem_unitInfBall_iff_norm_le_one] using hd

theorem unitInfBall_eq_closedBall (m : ℕ) :
    unitInfBall m = Metric.closedBall (0 : Fin m → ℝ) 1 := by
  ext d
  simp [unitInfBall]

/-- The unit $\ell_\infty$ disturbance ball is convex. -/
theorem convex_unitInfBall (m : ℕ) : Convex ℝ (unitInfBall m) := by
  rw [unitInfBall_eq_closedBall]
  exact convex_closedBall 0 1

/-- The unit $\ell_\infty$ disturbance ball in $\mathbb{R}^m$ is compact. -/
theorem isCompact_unitInfBall (m : ℕ) : IsCompact (unitInfBall m) := by
  rw [unitInfBall_eq_closedBall]
  exact isCompact_closedBall 0 1

theorem isBounded_unitInfBall (m : ℕ) : Bornology.IsBounded (unitInfBall m) :=
  (isCompact_unitInfBall m).isBounded

/-- Vector $\ell_1$ norm $\|v\|_1 = \sum_{i=1}^n |v_i|$ on $\mathbb{R}^n$. -/
def vecL1Norm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |v i|

theorem vecL1Norm_def {n : ℕ} (v : Fin n → ℝ) : vecL1Norm v = ∑ i : Fin n, |v i| :=
  rfl

@[simp]
theorem vecL1Norm_zero {n : ℕ} : vecL1Norm (0 : Fin n → ℝ) = 0 := by
  simp [vecL1Norm]

@[simp]
theorem vecL1Norm_neg {n : ℕ} (v : Fin n → ℝ) : vecL1Norm (-v) = vecL1Norm v := by
  simp [vecL1Norm]

theorem vecL1Norm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecL1Norm v :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)

theorem vecL1Norm_smul {n : ℕ} (a : ℝ) (v : Fin n → ℝ) :
    vecL1Norm (a • v) = |a| * vecL1Norm v := by
  simp [vecL1Norm, abs_mul, Finset.mul_sum]

theorem vecL1Norm_add_le {n : ℕ} (u v : Fin n → ℝ) :
    vecL1Norm (u + v) ≤ vecL1Norm u + vecL1Norm v := by
  rw [vecL1Norm, vecL1Norm, vecL1Norm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)

theorem norm_le_vecL1Norm {n : ℕ} (v : Fin n → ℝ) : ‖v‖ ≤ vecL1Norm v := by
  rw [pi_norm_le_iff_of_nonneg (vecL1Norm_nonneg v)]
  intro i
  rw [Real.norm_eq_abs, vecL1Norm]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)

theorem vecL1Norm_le_card_mul_norm {n : ℕ} (v : Fin n → ℝ) :
    vecL1Norm v ≤ n * ‖v‖ := by
  calc
    vecL1Norm v = ∑ i : Fin n, |v i| := rfl
    _ ≤ ∑ _i : Fin n, ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    _ = n * ‖v‖ := by simp

/-- Hölder duality bound $v^\top d \le \|v\|_1$ for every $d \in \mathcal{B}^n$. -/
theorem dotProduct_le_vecL1Norm_of_mem_unitInfBall {n : ℕ} (v : Fin n → ℝ) {d : Fin n → ℝ}
    (hd : d ∈ unitInfBall n) : v ⬝ᵥ d ≤ vecL1Norm v := by
  rw [dotProduct, vecL1Norm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdi : |d i| ≤ 1 := mem_unitInfBall_iff.mp hd i
  calc
    v i * d i ≤ |v i * d i| := le_abs_self _
    _ = |v i| * |d i| := abs_mul (v i) (d i)
    _ ≤ |v i| * 1 := mul_le_mul_of_nonneg_left hdi (abs_nonneg _)
    _ = |v i| := mul_one _

theorem abs_dotProduct_le_vecL1Norm_of_mem_unitInfBall {n : ℕ} (v : Fin n → ℝ) {d : Fin n → ℝ}
    (hd : d ∈ unitInfBall n) : |v ⬝ᵥ d| ≤ vecL1Norm v := by
  rw [abs_le]
  refine ⟨?_, dotProduct_le_vecL1Norm_of_mem_unitInfBall v hd⟩
  have hneg := dotProduct_le_vecL1Norm_of_mem_unitInfBall v (neg_mem_unitInfBall hd)
  linarith [dotProduct_neg v d]

/-- Exact dual-norm attainment: for every $v \in \mathbb{R}^n$, there exists $d \in \mathcal{B}^n$
such that $v^\top d = \|v\|_1$. -/
theorem exists_mem_unitInfBall_dotProduct_eq_vecL1Norm {n : ℕ} (v : Fin n → ℝ) :
    ∃ d ∈ unitInfBall n, v ⬝ᵥ d = vecL1Norm v := by
  refine ⟨fun i ↦ if 0 ≤ v i then 1 else -1, ?_, ?_⟩
  · rw [mem_unitInfBall_iff]
    intro i
    split_ifs <;> simp
  · rw [dotProduct, vecL1Norm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h
      simp [abs_of_neg h]

/-- Matrix $\ell_\infty$ operator (maximum row-sum) norm
$\|M\|_\infty = \sup_i \sum_j |M_{ij}|$, agreeing with `Matrix.linfty_opNorm_def` and remaining
nonnegative when `m` is empty. -/
def matInfNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ((Finset.univ : Finset m).sup fun i ↦ ∑ j : n, ‖M i j‖₊ : ℝ≥0)

theorem matInfNorm_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matInfNorm M = ((Finset.univ : Finset m).sup fun i ↦ ∑ j : n, ‖M i j‖₊ : ℝ≥0) :=
  rfl

theorem matInfNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ matInfNorm M :=
  NNReal.coe_nonneg _

@[simp]
theorem matInfNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    matInfNorm (0 : Matrix m n ℝ) = 0 := by
  simp [matInfNorm]

@[simp]
theorem matInfNorm_neg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matInfNorm (-M) = matInfNorm M := by
  simp [matInfNorm]

/-- Every row $\ell_1$ sum is bounded above by `matInfNorm M`. -/
theorem row_l1_le_matInfNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (i : m) :
    (∑ j : n, |M i j|) ≤ matInfNorm M := by
  have hle : (∑ j : n, ‖M i j‖₊) ≤ (Finset.univ : Finset m).sup fun r ↦ ∑ j : n, ‖M r j‖₊ :=
    Finset.le_sup (f := fun r ↦ ∑ j : n, ‖M r j‖₊) (Finset.mem_univ i)
  have hcoe : ((∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ matInfNorm M := by
    exact_mod_cast hle
  simpa [NNReal.coe_sum, coe_nnNorm] using hcoe

/-- For $\tau \ge 0$, `matInfNorm M ≤ τ` holds if and only if every row $\ell_1$ sum is at most
$\tau$. -/
theorem matInfNorm_le_iff {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} {τ : ℝ} (hτ : 0 ≤ τ) :
    matInfNorm M ≤ τ ↔ ∀ i : m, (∑ j : n, |M i j|) ≤ τ := by
  constructor
  · intro h i
    exact (row_l1_le_matInfNorm M i).trans h
  · intro h
    lift τ to ℝ≥0 using hτ
    rw [matInfNorm, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _
    have hi : ((∑ j : n, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ (τ : ℝ) := by
      simpa [NNReal.coe_sum, coe_nnNorm] using h i
    exact_mod_cast hi

/-- On a nonempty row index type, `matInfNorm M` equals the indexed supremum
$\sup_i \sum_j |M_{ij}|$. -/
theorem matInfNorm_eq_ciSup {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    (M : Matrix m n ℝ) :
    matInfNorm M = ⨆ i : m, ∑ j : n, |M i j| := by
  refine le_antisymm ?_ ?_
  · rw [matInfNorm_le_iff]
    · intro i
      exact le_ciSup (Finite.bddAbove_range (fun k : m ↦ ∑ j : n, |M k j|)) i
    · exact Real.iSup_nonneg fun i ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  · exact ciSup_le (row_l1_le_matInfNorm M)

theorem matInfNorm_add_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    matInfNorm (A + B) ≤ matInfNorm A + matInfNorm B := by
  rw [matInfNorm_le_iff (add_nonneg (matInfNorm_nonneg A) (matInfNorm_nonneg B))]
  intro i
  calc
    (∑ j : n, |(A + B) i j|) ≤ ∑ j : n, (|A i j| + |B i j|) :=
      Finset.sum_le_sum fun j _ ↦ abs_add_le (A i j) (B i j)
    _ = (∑ j : n, |A i j|) + ∑ j : n, |B i j| := Finset.sum_add_distrib
    _ ≤ matInfNorm A + matInfNorm B :=
      add_le_add (row_l1_le_matInfNorm A i) (row_l1_le_matInfNorm B i)

/-- Submultiplicativity $\|M v\|_\infty \le \|M\|_\infty \|v\|_\infty$. -/
theorem norm_mulVec_le_matInfNorm_mul_norm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    ‖M *ᵥ v‖ ≤ matInfNorm M * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (matInfNorm_nonneg M) (norm_nonneg v))]
  intro i
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  calc
    |∑ j : n, M i j * v j| ≤ ∑ j : n, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : n, |M i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : n, |M i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
        (abs_nonneg _)
    _ = (∑ j : n, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ matInfNorm M * ‖v‖ :=
      mul_le_mul_of_nonneg_right (row_l1_le_matInfNorm M i) (norm_nonneg v)

/-- Operator-norm bound $\|M d\|_\infty \le \|M\|_\infty$ for $\|d\|_\infty \le 1$. -/
theorem norm_mulVec_le_matInfNorm_of_norm_le_one {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) {d : n → ℝ} (hd : ‖d‖ ≤ 1) :
    ‖M *ᵥ d‖ ≤ matInfNorm M :=
  (norm_mulVec_le_matInfNorm_mul_norm M d).trans
    (mul_le_of_le_one_right (matInfNorm_nonneg M) hd)

@[simp]
theorem matInfNorm_diagonal {m : Type*} [Fintype m] [DecidableEq m] (v : m → ℝ) :
    matInfNorm (Matrix.diagonal v) = ‖v‖ := by
  let _ := Matrix.linftyOpSeminormedAddCommGroup (m := m) (n := m) (α := ℝ)
  simp [matInfNorm, ← Matrix.linfty_opNorm_def]

/-- Exact componentwise characterization of the image $\mathrm{diag}(s)\,\mathcal{B}^n$:
for any $e, s \in \mathbb{R}^n$, if $|e_i| \le s_i$ for all $i$, there exists
$d \in \mathcal{B}^n$ with $\mathrm{diag}(s) d = e$. -/
theorem exists_mem_unitInfBall_diagonal_mulVec_eq {n : ℕ} {e s : Fin n → ℝ}
    (h : vecAbs e ≤ s) :
    ∃ d ∈ unitInfBall n, Matrix.diagonal s *ᵥ d = e := by
  refine ⟨fun i ↦ if s i = 0 then 0 else e i / s i, ?_, ?_⟩
  · rw [mem_unitInfBall_iff]
    intro i
    have hi : |e i| ≤ s i := h i
    split_ifs with hsi
    · simp
    · have hspos : 0 < s i := lt_of_le_of_ne ((abs_nonneg (e i)).trans hi) (Ne.symm hsi)
      rw [abs_div, abs_of_pos hspos, div_le_one hspos]
      exact hi
  · ext i
    have hi : |e i| ≤ s i := h i
    rw [mulVec_diagonal]
    split_ifs with hsi
    · have hei : e i = 0 := abs_eq_zero.mp (le_antisymm (hsi ▸ hi) (abs_nonneg _))
      simp [hsi, hei]
    · exact mul_div_cancel₀ (e i) hsi

theorem vecAbs_diagonal_mulVec_le_of_mem_unitInfBall {n : ℕ} {s d : Fin n → ℝ}
    (hs : 0 ≤ s) (hd : d ∈ unitInfBall n) :
    vecAbs (Matrix.diagonal s *ᵥ d) ≤ s := by
  intro i
  rw [vecAbs_apply, mulVec_diagonal, abs_mul, abs_of_nonneg (hs i)]
  exact mul_le_of_le_one_right (hs i) (mem_unitInfBall_iff.mp hd i)

end Notation

/-! ## §II Problem Setup: Uncertain Nonlinear Dynamics, Polytopic Constraints, and Costs -/

section ProblemSetup

/-- One-step uncertain discrete-time nonlinear dynamics
$x^+ = f(x, u) + E(x, u) w$. -/
def nonlinearStep {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nx → ℝ) : Fin nx → ℝ :=
  f (x, u) + E (x, u) *ᵥ w

theorem nonlinearStep_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nx → ℝ) :
    nonlinearStep f E x u w = f (x, u) + E (x, u) *ᵥ w :=
  rfl

@[simp, grind =]
theorem nonlinearStep_apply {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nx → ℝ) (i : Fin nx) :
    nonlinearStep f E x u w i = f (x, u) i + (E (x, u) *ᵥ w) i :=
  rfl

@[simp]
theorem nonlinearStep_zero_disturbance {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    nonlinearStep f E x u 0 = f (x, u) := by
  simp [nonlinearStep]

/-- Open-loop uncertain nonlinear state trajectory rolled out from initial state $x_0$ under input
sequence $u$ and disturbance sequence $w$. -/
def nonlinearRollout {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (w : ℕ → Fin nx → ℝ) : ℕ → Fin nx → ℝ
  | 0 => x₀
  | t + 1 => nonlinearStep f E (nonlinearRollout f E x₀ u w t) (u t) (w t)

@[simp, grind =]
theorem nonlinearRollout_zero {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (w : ℕ → Fin nx → ℝ) :
    nonlinearRollout f E x₀ u w 0 = x₀ :=
  rfl

@[simp, grind =]
theorem nonlinearRollout_succ {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (w : ℕ → Fin nx → ℝ) (t : ℕ) :
    nonlinearRollout f E x₀ u w (t + 1) =
      nonlinearStep f E (nonlinearRollout f E x₀ u w t) (u t) (w t) :=
  rfl

/-- Closed-loop uncertain nonlinear state trajectory under state-feedback law $\kappa(t, x)$ and
disturbance realization $w$. -/
def closedLoopRollout {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (κ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ))
    (w : ℕ → Fin nx → ℝ) : ℕ → Fin nx → ℝ
  | 0 => x₀
  | t + 1 =>
    let xt := closedLoopRollout f E x₀ κ w t
    nonlinearStep f E xt (κ t xt) (w t)

@[simp, grind =]
theorem closedLoopRollout_zero {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (κ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ)) (w : ℕ → Fin nx → ℝ) :
    closedLoopRollout f E x₀ κ w 0 = x₀ :=
  rfl

@[simp, grind =]
theorem closedLoopRollout_succ {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (κ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ)) (w : ℕ → Fin nx → ℝ) (t : ℕ) :
    closedLoopRollout f E x₀ κ w (t + 1) =
      nonlinearStep f E (closedLoopRollout f E x₀ κ w t)
        (κ t (closedLoopRollout f E x₀ κ w t)) (w t) :=
  rfl

/-- Standing regularity assumptions on the uncertain nonlinear system: $C^2$ nominal dynamics $f$
fixing the origin $f(0, 0) = 0$, together with a continuous, pointwise invertible disturbance
matrix $E(x, u)$. -/
def IsWellPosedSystem {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ f (0, 0) = 0 ∧ Continuous E ∧ ∀ x u, IsUnit (E (x, u)).det

theorem isWellPosedSystem_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ) :
    IsWellPosedSystem f E ↔
      ContDiff ℝ 2 f ∧ f (0, 0) = 0 ∧ Continuous E ∧ ∀ x u, IsUnit (E (x, u)).det :=
  Iff.rfl

theorem IsWellPosedSystem.contDiff_f {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    (h : IsWellPosedSystem f E) : ContDiff ℝ 2 f :=
  h.1

theorem IsWellPosedSystem.f_zero {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    (h : IsWellPosedSystem f E) : f (0, 0) = 0 :=
  h.2.1

theorem IsWellPosedSystem.continuous_E {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    (h : IsWellPosedSystem f E) : Continuous E :=
  h.2.2.1

theorem IsWellPosedSystem.isUnit_det_E {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    (h : IsWellPosedSystem f E) (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    IsUnit (E (x, u)).det :=
  h.2.2.2 x u

/-- Every $C^2$ dynamics map is Lipschitz on any compact subset of the state-input space. -/
theorem IsWellPosedSystem.exists_lipschitzOnWith_f {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    (h : IsWellPosedSystem f E) {s : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    (hs : IsCompact s) :
    ∃ K : ℝ≥0, LipschitzOnWith K f s := by
  have hc1 : ContDiff ℝ 1 f := h.contDiff_f.of_le (by norm_num)
  exact (hc1.locallyLipschitz.locallyLipschitzOn (s := s)).exists_lipschitzOnWith_of_compact hs

/-- On any compact state-input set, `matInfNorm (E p)` is uniformly bounded above. -/
theorem IsWellPosedSystem.exists_matInfNorm_E_le {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    (h : IsWellPosedSystem f E) {s : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    (hs : IsCompact s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ s, matInfNorm (E p) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  · have hcont : Continuous (fun p ↦ matInfNorm (E p)) := by
      let _ := Matrix.linftyOpSeminormedAddCommGroup
        (m := Fin nx) (n := Fin nx) (α := ℝ)
      have hEq : (fun p ↦ matInfNorm (E p)) = fun p ↦ ‖E p‖ := by
        ext p
        rw [matInfNorm, Matrix.linfty_opNorm_def]
      rw [hEq]
      exact continuous_norm.comp h.continuous_E
    obtain ⟨p₀, hp₀, hmax⟩ := hs.exists_isMaxOn hne hcont.continuousOn
    exact ⟨matInfNorm (E p₀), matInfNorm_nonneg _, fun p hp ↦ hmax hp⟩

/-- Polytopic state-input constraint set
$\mathcal{C} = \{(x, u) \mid c_i^\top (x, u) + b_i \le 0,\; \forall i\}$. -/
def constraintPolytope {nx nu nc : ℕ}
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ) :
    Set ((Fin nx → ℝ) × (Fin nu → ℝ)) :=
  {p | ∀ i : Fin nc, c i ⬝ᵥ Sum.elim p.1 p.2 + b i ≤ 0}

theorem constraintPolytope_def {nx nu nc : ℕ}
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ) :
    constraintPolytope c b = {p | ∀ i : Fin nc, c i ⬝ᵥ Sum.elim p.1 p.2 + b i ≤ 0} :=
  rfl

@[simp, grind =]
theorem mem_constraintPolytope_iff {nx nu nc : ℕ}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {p : (Fin nx → ℝ) × (Fin nu → ℝ)} :
    p ∈ constraintPolytope c b ↔ ∀ i : Fin nc, c i ⬝ᵥ Sum.elim p.1 p.2 + b i ≤ 0 :=
  Iff.rfl

/-- Polytopic state-input constraint sets are closed. -/
theorem isClosed_constraintPolytope {nx nu nc : ℕ}
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ) :
    IsClosed (constraintPolytope c b) := by
  have hEq : constraintPolytope c b =
      ⋂ i : Fin nc,
        {p : (Fin nx → ℝ) × (Fin nu → ℝ) | c i ⬝ᵥ Sum.elim p.1 p.2 + b i ≤ 0} := by
    ext p
    simp [constraintPolytope]
  rw [hEq]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  have hsum : Continuous (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦
      (∑ r : Fin nx ⊕ Fin nu, c i r * Sum.elim p.1 p.2 r) + b i) := by
    refine Continuous.add
      (continuous_finsetSum _ fun r _ ↦ Continuous.mul continuous_const ?_) continuous_const
    cases r with
    | inl ix => exact (continuous_apply ix).comp continuous_fst
    | inr iu => exact (continuous_apply iu).comp continuous_snd
  simpa [dotProduct] using hsum

/-- Polytopic state-input constraint sets are convex. -/
theorem convex_constraintPolytope {nx nu nc : ℕ}
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ) :
    Convex ℝ (constraintPolytope c b) := by
  intro p hp q hq a₁ a₂ ha₁ ha₂ ha12 i
  have hlin : Sum.elim (a₁ • p.1 + a₂ • q.1) (a₁ • p.2 + a₂ • q.2) =
      a₁ • Sum.elim p.1 p.2 + a₂ • Sum.elim q.1 q.2 := by
    ext r
    cases r <;> simp [Pi.add_apply, Pi.smul_apply]
  change c i ⬝ᵥ Sum.elim (a₁ • p.1 + a₂ • q.1) (a₁ • p.2 + a₂ • q.2) + b i ≤ 0
  rw [hlin, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hp' := mul_le_mul_of_nonneg_left (hp i) ha₁
  have hq' := mul_le_mul_of_nonneg_left (hq i) ha₂
  calc
    a₁ * (c i ⬝ᵥ Sum.elim p.1 p.2) + a₂ * (c i ⬝ᵥ Sum.elim q.1 q.2) + b i
      = a₁ * (c i ⬝ᵥ Sum.elim p.1 p.2) + a₂ * (c i ⬝ᵥ Sum.elim q.1 q.2) +
          (a₁ + a₂) * b i := by rw [ha12, one_mul]
    _ = a₁ * (c i ⬝ᵥ Sum.elim p.1 p.2 + b i) + a₂ * (c i ⬝ᵥ Sum.elim q.1 q.2 + b i) := by
        ring
    _ ≤ a₁ * 0 + a₂ * 0 := add_le_add hp' hq'
    _ = 0 := by ring

/-- The origin $(0, 0)$ lies in `constraintPolytope c b` if and only if $b_i \le 0$ for all $i$. -/
theorem zero_mem_constraintPolytope_iff {nx nu nc : ℕ}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ} :
    ((0 : Fin nx → ℝ), (0 : Fin nu → ℝ)) ∈ constraintPolytope c b ↔ ∀ i : Fin nc, b i ≤ 0 := by
  have hzero : (Sum.elim (0 : Fin nx → ℝ) (0 : Fin nu → ℝ)) = 0 := stackXU_zero
  simp [constraintPolytope, hzero]

/-- Standing admissibility assumption on $\mathcal{C}$: compactness together with
$(0, 0) \in \mathcal{C}$. -/
def IsAdmissibleConstraintSet {nx nu nc : ℕ}
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ) : Prop :=
  IsCompact (constraintPolytope c b) ∧
    ((0 : Fin nx → ℝ), (0 : Fin nu → ℝ)) ∈ constraintPolytope c b

theorem isAdmissibleConstraintSet_def {nx nu nc : ℕ}
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ) :
    IsAdmissibleConstraintSet c b ↔
      IsCompact (constraintPolytope c b) ∧
        ((0 : Fin nx → ℝ), (0 : Fin nu → ℝ)) ∈ constraintPolytope c b :=
  Iff.rfl

theorem IsAdmissibleConstraintSet.isCompact {nx nu nc : ℕ}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    (h : IsAdmissibleConstraintSet c b) : IsCompact (constraintPolytope c b) :=
  h.1

theorem IsAdmissibleConstraintSet.zero_mem {nx nu nc : ℕ}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    (h : IsAdmissibleConstraintSet c b) :
    ((0 : Fin nx → ℝ), (0 : Fin nu → ℝ)) ∈ constraintPolytope c b :=
  h.2

theorem IsAdmissibleConstraintSet.isBounded {nx nu nc : ℕ}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    (h : IsAdmissibleConstraintSet c b) : Bornology.IsBounded (constraintPolytope c b) :=
  h.isCompact.isBounded

/-- Quadratic stage cost $\ell(x, u) = x^\top Q x + u^\top R u$. -/
def stageCost {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)

theorem stageCost_def {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    stageCost Q R x u = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) :=
  rfl

/-- Quadratic terminal cost $\ell_{\mathrm{f}}(x) = x^\top P x$. -/
def terminalCost {nx : ℕ} (P : Matrix (Fin nx) (Fin nx) ℝ) (x : Fin nx → ℝ) : ℝ :=
  x ⬝ᵥ (P *ᵥ x)

theorem terminalCost_def {nx : ℕ} (P : Matrix (Fin nx) (Fin nx) ℝ) (x : Fin nx → ℝ) :
    terminalCost P x = x ⬝ᵥ (P *ᵥ x) :=
  rfl

@[simp]
theorem stageCost_zero {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ) :
    stageCost Q R 0 0 = 0 := by
  simp [stageCost]

@[simp]
theorem terminalCost_zero {nx : ℕ} (P : Matrix (Fin nx) (Fin nx) ℝ) :
    terminalCost P 0 = 0 := by
  simp [terminalCost]

theorem terminalCost_nonneg {nx : ℕ} {P : Matrix (Fin nx) (Fin nx) ℝ}
    (hP : P.PosSemidef) (x : Fin nx → ℝ) :
    0 ≤ terminalCost P x := by
  simpa [terminalCost] using hP.dotProduct_mulVec_nonneg x

theorem stageCost_nonneg {nx nu : ℕ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    0 ≤ stageCost Q R x u :=
  add_nonneg (by simpa using hQ.dotProduct_mulVec_nonneg x)
    (by simpa using hR.dotProduct_mulVec_nonneg u)

theorem stateQuadForm_le_stageCost {nx nu : ℕ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    (hR : R.PosSemidef) (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) ≤ stageCost Q R x u := by
  have hu : 0 ≤ u ⬝ᵥ (R *ᵥ u) := by simpa using hR.dotProduct_mulVec_nonneg u
  linarith [stageCost_def Q R x u]

private lemma quadForm_continuous {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) := by
  change Continuous (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i * ∑ j : Fin n, M i j * x j)
  refine continuous_finsetSum _ fun i _ ↦ ?_
  refine Continuous.mul (continuous_apply i) ?_
  exact continuous_finsetSum _ fun j _ ↦ Continuous.mul continuous_const (continuous_apply j)

/-- Every positive-definite matrix $M$ on $\mathbb{R}^n$ is coercive with respect to the
$\ell_\infty$ norm: there exists $c_1 > 0$ such that $c_1 \|x\|_\infty^2 \le x^\top M x$ for all
$x \in \mathbb{R}^n$. -/
theorem exists_pos_mul_norm_sq_le_terminalCost {nx : ℕ} {P : Matrix (Fin nx) (Fin nx) ℝ}
    (hP : P.PosDef) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : Fin nx → ℝ, c₁ * ‖x‖ ^ 2 ≤ terminalCost P x := by
  rcases Nat.eq_zero_or_pos nx with rfl | hnx
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := funext fun i ↦ Fin.elim0 i
    rw [hx, norm_zero, sq, mul_zero, mul_zero, terminalCost_zero]
  · have _ : Nonempty (Fin nx) := ⟨⟨0, hnx⟩⟩
    let S : Set (Fin nx → ℝ) := Metric.sphere 0 1
    have hScomp : IsCompact S := isCompact_sphere 0 1
    have hSne : S.Nonempty := by
      refine ⟨fun _ ↦ 1, ?_⟩
      change dist (fun _ : Fin nx ↦ (1 : ℝ)) 0 = 1
      rw [dist_zero_right, pi_norm_const]
      simp
    obtain ⟨x₀, hx₀S, hmin⟩ := hScomp.exists_isMinOn hSne (quadForm_continuous P).continuousOn
    have hx₀norm : ‖x₀‖ = 1 := by
      change dist x₀ 0 = 1 at hx₀S
      rwa [dist_zero_right] at hx₀S
    have hx₀ne : x₀ ≠ 0 := by
      intro h0
      simp [h0] at hx₀norm
    have hc₁pos : 0 < x₀ ⬝ᵥ (P *ᵥ x₀) := by
      simpa using hP.re_dotProduct_pos hx₀ne
    refine ⟨x₀ ⬝ᵥ (P *ᵥ x₀), hc₁pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : Fin nx → ℝ := ‖x‖⁻¹ • x
      have hyS : y ∈ S := by
        simp [S, y, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hle : x₀ ⬝ᵥ (P *ᵥ x₀) ≤ y ⬝ᵥ (P *ᵥ y) := hmin hyS
      have hy_eq : y ⬝ᵥ (P *ᵥ y) = (‖x‖ ^ 2)⁻¹ * (x ⬝ᵥ (P *ᵥ x)) := by
        simp only [y, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hy_eq] at hle
      have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm_pos
      have := (le_inv_mul_iff₀ hsq_pos).mp hle
      simpa [terminalCost, mul_comm] using this

/-- Coercivity of the quadratic stage cost in the state component when $Q \succ 0$ and
$R \succeq 0$. -/
theorem exists_pos_mul_norm_sq_le_stageCost {nx nu : ℕ}
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : Q.PosDef) (hR : R.PosSemidef) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (x : Fin nx → ℝ) (u : Fin nu → ℝ),
      c₁ * ‖x‖ ^ 2 ≤ stageCost Q R x u := by
  obtain ⟨c₁, hc₁, hbound⟩ := exists_pos_mul_norm_sq_le_terminalCost hQ
  exact ⟨c₁, hc₁, fun x u ↦ (hbound x).trans (stateQuadForm_le_stageCost hR x u)⟩

/-- Upper quadratic bound $x^\top P x \le (n_{\mathrm{x}}\,\|P\|_\infty)\,\|x\|_\infty^2$. -/
theorem terminalCost_le_mul_norm_sq {nx : ℕ} (P : Matrix (Fin nx) (Fin nx) ℝ)
    (x : Fin nx → ℝ) :
    terminalCost P x ≤ (nx * matInfNorm P) * ‖x‖ ^ 2 := by
  rw [terminalCost, dotProduct]
  calc
    (∑ i : Fin nx, x i * (P *ᵥ x) i) ≤ ∑ i : Fin nx, |x i * (P *ᵥ x) i| :=
      Finset.sum_le_sum fun i _ ↦ le_abs_self _
    _ = ∑ i : Fin nx, |x i| * |(P *ᵥ x) i| := by simp_rw [abs_mul]
    _ ≤ ∑ _i : Fin nx, ‖x‖ * ‖P *ᵥ x‖ := Finset.sum_le_sum fun i _ ↦
      mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (P *ᵥ x) i)
        (abs_nonneg _) (norm_nonneg _)
    _ = nx * (‖x‖ * ‖P *ᵥ x‖) := by simp
    _ ≤ nx * (‖x‖ * (matInfNorm P * ‖x‖)) := by
      gcongr
      exact norm_mulVec_le_matInfNorm_mul_norm P x
    _ = (nx * matInfNorm P) * ‖x‖ ^ 2 := by ring

theorem stageCost_le_mul_norm_sq {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    stageCost Q R x u ≤ (nx * matInfNorm Q + nu * matInfNorm R) * ‖(x, u)‖ ^ 2 := by
  have hx : ‖x‖ ^ 2 ≤ ‖(x, u)‖ ^ 2 :=
     pow_le_pow_left₀ (norm_nonneg x) (le_max_left ‖x‖ ‖u‖) 2
  have hu : ‖u‖ ^ 2 ≤ ‖(x, u)‖ ^ 2 :=
     pow_le_pow_left₀ (norm_nonneg u) (le_max_right ‖x‖ ‖u‖) 2
  have hQle := terminalCost_le_mul_norm_sq Q x
  have hRle := terminalCost_le_mul_norm_sq R u
  have hQnn : 0 ≤ (nx : ℝ) * matInfNorm Q :=
    mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg Q)
  have hRnn : 0 ≤ (nu : ℝ) * matInfNorm R :=
    mul_nonneg (Nat.cast_nonneg _) (matInfNorm_nonneg R)
  calc
    stageCost Q R x u = terminalCost Q x + terminalCost R u := rfl
    _ ≤ (nx * matInfNorm Q) * ‖x‖ ^ 2 + (nu * matInfNorm R) * ‖u‖ ^ 2 := add_le_add hQle hRle
    _ ≤ (nx * matInfNorm Q) * ‖(x, u)‖ ^ 2 + (nu * matInfNorm R) * ‖(x, u)‖ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hx hQnn) (mul_le_mul_of_nonneg_left hu hRnn)
    _ = (nx * matInfNorm Q + nu * matInfNorm R) * ‖(x, u)‖ ^ 2 := by ring

private lemma quadForm_contDiff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 2 (fun x : Fin n → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) := by
  change ContDiff ℝ 2 (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i * ∑ j : Fin n, M i j * x j)
  refine ContDiff.sum fun i _ ↦ ContDiff.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i) ?_
  exact ContDiff.sum fun j _ ↦
    ContDiff.mul contDiff_const (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j)

/-- The quadratic terminal cost is Lipschitz on every bounded subset of
$\mathbb{R}^{n_{\mathrm{x}}}$. -/
theorem exists_lipschitzOnWith_terminalCost {nx : ℕ}
    (P : Matrix (Fin nx) (Fin nx) ℝ) {s : Set (Fin nx → ℝ)} (hs : Bornology.IsBounded s) :
    ∃ K : ℝ≥0, LipschitzOnWith K (terminalCost P) s := by
  have hc1 : ContDiff ℝ 1 (terminalCost P) := (quadForm_contDiff P).of_le (by norm_num)
  obtain ⟨K, hK⟩ :=
    (hc1.locallyLipschitz.locallyLipschitzOn (s := closure s)).exists_lipschitzOnWith_of_compact
      hs.isCompact_closure
  exact ⟨K, hK.mono subset_closure⟩

/-- The quadratic stage cost is Lipschitz on every bounded subset of
$\mathbb{R}^{n_{\mathrm{x}}} \times \mathbb{R}^{n_{\mathrm{u}}}$. -/
theorem exists_lipschitzOnWith_stageCost {nx nu : ℕ}
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    {s : Set ((Fin nx → ℝ) × (Fin nu → ℝ))} (hs : Bornology.IsBounded s) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun p ↦ stageCost Q R p.1 p.2) s := by
  have hc2 : ContDiff ℝ 2 (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ stageCost Q R p.1 p.2) :=
    ((quadForm_contDiff Q).comp contDiff_fst).add ((quadForm_contDiff R).comp contDiff_snd)
  have hc1 : ContDiff ℝ 1 (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ stageCost Q R p.1 p.2) :=
    hc2.of_le (by norm_num)
  obtain ⟨K, hK⟩ :=
    (hc1.locallyLipschitz.locallyLipschitzOn (s := closure s)).exists_lipschitzOnWith_of_compact
      hs.isCompact_closure
  exact ⟨K, hK.mono subset_closure⟩

end ProblemSetup

end Papers.arxiv_2509_18760
