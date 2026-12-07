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

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Variable-Stepsize SDIMSIMs: Core Structures, Nonuniform Grids, and Stability

Core mathematical structures and definitions for constant-stepsize general linear methods (GLMs),
second derivative general linear methods (SGLMs), nonuniform grids, and variable-stepsize second
derivative diagonally implicit multistage integration methods (VS SDIMSIMs), following Jalilian,
Abdi, and Hojjati (`arXiv:2105.05668`, Sections 1 and 2).

## Main declarations

- `secondDerivVectorField`, `iteratedDeriv_two_eq_secondDerivVectorField`: second-derivative
  vector field $g(y) = f'(y) f(y)$ for autonomous ODE systems `\eqref{ODEs}`.
- `ConstantSGLM`, `ConstantSGLM.ofGLM`, `ConstantSGLM.stageStep`, `ConstantSGLM.outputStep`,
  `ConstantSGLM.stageStepKronecker`, `ConstantSGLM.outputStepKronecker`: fixed-stepsize GLM/SGLM
  tableaus (`\eqref{GLMs}`, `\eqref{SGLMs}`) and Kronecker-product equivalence.
- `NonuniformGrid`, `NonuniformGrid.stepSize`, `NonuniformGrid.stepRatio`,
  `NonuniformGrid.stepRatioVec`, `NonuniformGrid.maxStepSize`: strictly increasing nonuniform mesh
  $x_{-\rho} < \dots < x_0 < x_1 < \dots < x_N$ (`\eqref{mesh}`) with telescoping displacements.
- `VSSDIMSIM`, `VSSDIMSIM.stageStep`, `VSSDIMSIM.outputStep`, `VSSDIMSIM.stageStepKronecker`,
  `VSSDIMSIM.outputStepKronecker`, `VSSDIMSIM.IsDiagonallyImplicit`, `VSSDIMSIM.IsExplicit`,
  `VSSDIMSIM.HasRankOneV`, `VSSDIMSIM.stageStabilityPencil`, `VSSDIMSIM.propagationMatrix`,
  `VSSDIMSIM.stabilityCharPoly`: variable-stepsize SDIMSIM formulation (`\eqref{vs-SGLMs}`,
  `\eqref{VS.SGLMs}`), unconditional zero-stability on $y' = 0$, and propagation-matrix iteration
  on the linear test equation $y' = \xi y$.

## Source correspondence

- `main.tex` (``, ``, `arXiv:2105.05668`):
  - `\eqref{ODEs}` (`main.tex:84-90`): `secondDerivVectorField`,
    `iteratedDeriv_two_eq_secondDerivVectorField`.
  - `\eqref{GLMs}`, `\eqref{SGLMs}` (`main.tex:102-185`): `ConstantSGLM`, `ConstantSGLM.ofGLM`,
    `ConstantSGLM.stageStep`, `ConstantSGLM.outputStep`, `ConstantSGLM.stageStepKronecker`,
    `ConstantSGLM.outputStepKronecker`.
  - `\eqref{mesh}` (`main.tex:245-256`): `NonuniformGrid`, `NonuniformGrid.stepSize`,
    `NonuniformGrid.stepRatio`, `NonuniformGrid.stepRatioVec`, `NonuniformGrid.maxStepSize`.
  - `\eqref{vs-SGLMs}`, `\eqref{VS.SGLMs}` (`main.tex:257-296`): `VSSDIMSIM`,
    `VSSDIMSIM.stageStep`, `VSSDIMSIM.outputStep`, `VSSDIMSIM.stageStepKronecker`,
    `VSSDIMSIM.outputStepKronecker`, `VSSDIMSIM.stageStep_eq_kronecker`,
    `VSSDIMSIM.outputStep_eq_kronecker`.
  - Zero-stability and propagation matrix (`main.tex:297-322`, `692-698`):
    `VSSDIMSIM.HasRankOneV`, `VSSDIMSIM.HasRankOneV.mul_eq`, `VSSDIMSIM.HasRankOneV.orderedProd_eq`,
    `VSSDIMSIM.HasRankOneV.zero_rhs_iter_eq`, `VSSDIMSIM.HasRankOneV.mulVec_ones`,
    `VSSDIMSIM.HasRankOneV.sq_eq`, `VSSDIMSIM.HasRankOneV.eigenvalue_eq_zero_or_one`,
    `VSSDIMSIM.stageStabilityPencil`,
    `VSSDIMSIM.propagationMatrix`, `VSSDIMSIM.stabilityCharPoly`,
    `VSSDIMSIM.linearTest_output_eq_propagationMatrix_mulVec`,
    `VSSDIMSIM.linearTest_iter_eq_prod_propagationMatrix`.

## Formalization notes

- `main.tex:305-307`: For a rank-one family $V(\sigma_k) = e v(\sigma_k)^T$ satisfying
  $v(\sigma_k)^T e = 1$, applying $y^{[k+1]} = V(\sigma_k) y^{[k]}$ for $n \ge 1$ steps yields
  $y^{[n]} = (\prod_{j=0}^{n-1} V(\sigma_{n-1-j})) y^{[0]} = e v(\sigma_0)^T y^{[0]}$, whereas
  `main.tex:305-307` displays an extraneous outer exponent $(\cdots)^n$ and omits the transpose on
  $v(\sigma_0)$ in `main.tex:307`. `VSSDIMSIM.HasRankOneV.orderedProd_eq` and
  `VSSDIMSIM.HasRankOneV.zero_rhs_iter_eq` formalize the exact product identity.
-/

public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2105_05668

/-! ### Autonomous ODE Second-Derivative Vector Field -/

/-- Second-derivative vector field $g(y) = f'(y) f(y)$ for an autonomous system
$y'(x) = f(y(x))$ on $\mathbb{R}^m$ (`main.tex:84-90`, `174`). -/
noncomputable def secondDerivVectorField {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (y : Fin m → ℝ) : Fin m → ℝ :=
  fderiv ℝ f y (f y)

/-- Definitional unfolding of `secondDerivVectorField`. -/
lemma secondDerivVectorField_def {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) (y : Fin m → ℝ) :
    secondDerivVectorField f y = fderiv ℝ f y (f y) := by rfl

/-- Evaluation formula for `secondDerivVectorField`. -/
@[simp, grind =] lemma secondDerivVectorField_apply {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (y : Fin m → ℝ) : secondDerivVectorField f y = fderiv ℝ f y (f y) := by rfl

/-- On any trajectory $y : \mathbb{R} \to \mathbb{R}^m$ solving $y'(x) = f(y(x))$ with
differentiable $f$, the second derivative satisfies $y''(x) = g(y(x))$ where
$g(y) = f'(y) f(y)$. -/
theorem iteratedDeriv_two_eq_secondDerivVectorField {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {y : ℝ → (Fin m → ℝ)} (hf : Differentiable ℝ f)
    (hy : ∀ x : ℝ, HasDerivAt y (f (y x)) x) (x : ℝ) :
    iteratedDeriv 2 y x = secondDerivVectorField f (y x) := by
  have hy_deriv : deriv y = fun s ↦ f (y s) := funext fun s ↦ (hy s).deriv
  have hcomp : HasDerivAt (fun s ↦ f (y s)) (fderiv ℝ f (y x) (f (y x))) x :=
    HasFDerivAt.comp_hasDerivAt x (hf (y x)).hasFDerivAt (hy x)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hy_deriv, hcomp.deriv, secondDerivVectorField_apply]

/-! ### Constant-Stepsize GLMs and SGLMs (Section 1, `\eqref{GLMs}`, `\eqref{SGLMs}`) -/

/-- Coefficient tableau $(A, \overline{A}, U, B, \overline{B}, V, c, W)$ of a constant-stepsize
second derivative general linear method (SGLM) (`main.tex:177-206`). Setting
$\overline{A} = 0$ and $\overline{B} = 0$ recovers a general linear method `\eqref{GLMs}`. -/
@[ext] structure ConstantSGLM (s r p : ℕ) where
  /-- First-derivative stage matrix $A \in \mathbb{R}^{s \times s}$. -/
  A : Matrix (Fin s) (Fin s) ℝ
  /-- Second-derivative stage matrix $\overline{A} \in \mathbb{R}^{s \times s}$. -/
  Abar : Matrix (Fin s) (Fin s) ℝ
  /-- Input-to-stage matrix $U \in \mathbb{R}^{s \times r}$. -/
  U : Matrix (Fin s) (Fin r) ℝ
  /-- First-derivative output matrix $B \in \mathbb{R}^{r \times s}$. -/
  B : Matrix (Fin r) (Fin s) ℝ
  /-- Second-derivative output matrix $\overline{B} \in \mathbb{R}^{r \times s}$. -/
  Bbar : Matrix (Fin r) (Fin s) ℝ
  /-- Input-to-output propagation matrix $V \in \mathbb{R}^{r \times r}$. -/
  V : Matrix (Fin r) (Fin r) ℝ
  /-- Stage abscissa vector $c \in \mathbb{R}^s$. -/
  c : Fin s → ℝ
  /-- Output derivative combination matrix $W \in \mathbb{R}^{r \times (p+1)}$. -/
  W : Matrix (Fin r) (Fin (p + 1)) ℝ

namespace ConstantSGLM

variable {s r p : ℕ}

/-- Embed a classical GLM $(A, U, B, V, c, W)$ (`\eqref{GLMs}`, `main.tex:102-110`) as an SGLM
with $\overline{A} = 0$ and $\overline{B} = 0$. -/
def ofGLM (A : Matrix (Fin s) (Fin s) ℝ) (U : Matrix (Fin s) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin s) ℝ) (V : Matrix (Fin r) (Fin r) ℝ)
    (c : Fin s → ℝ) (W : Matrix (Fin r) (Fin (p + 1)) ℝ) : ConstantSGLM s r p where
  A := A
  Abar := 0
  U := U
  B := B
  Bbar := 0
  V := V
  c := c
  W := W

/-- Definitional unfolding of `ConstantSGLM.ofGLM`. -/
lemma ofGLM_def (A : Matrix (Fin s) (Fin s) ℝ) (U : Matrix (Fin s) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin s) ℝ) (V : Matrix (Fin r) (Fin r) ℝ)
    (c : Fin s → ℝ) (W : Matrix (Fin r) (Fin (p + 1)) ℝ) :
    ofGLM A U B V c W = ⟨A, 0, U, B, 0, V, c, W⟩ := by rfl

/-- Componentwise stage equation `\eqref{SGLMs}` for a constant-stepsize SGLM on $\mathbb{R}^m$. -/
def stageStep {m : ℕ} (M : ConstantSGLM s r p) (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ)
    (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) : Fin s → Fin m → ℝ :=
  fun i ↦
    h • ∑ j : Fin s, M.A i j • f (Y j) +
      h ^ 2 • ∑ j : Fin s, M.Abar i j • g (Y j) +
      ∑ j : Fin r, M.U i j • yIn j

/-- Definitional unfolding of `ConstantSGLM.stageStep`. -/
lemma stageStep_def {m : ℕ} (M : ConstantSGLM s r p) (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ)
    (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) :
    M.stageStep f g h yIn Y = fun i ↦
      h • ∑ j : Fin s, M.A i j • f (Y j) +
        h ^ 2 • ∑ j : Fin s, M.Abar i j • g (Y j) +
        ∑ j : Fin r, M.U i j • yIn j := by rfl

/-- Evaluation formula for `ConstantSGLM.stageStep`. -/
@[simp, grind =] lemma stageStep_apply {m : ℕ} (M : ConstantSGLM s r p)
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ) (yIn : Fin r → Fin m → ℝ)
    (Y : Fin s → Fin m → ℝ) (i : Fin s) :
    M.stageStep f g h yIn Y i =
      h • ∑ j : Fin s, M.A i j • f (Y j) +
        h ^ 2 • ∑ j : Fin s, M.Abar i j • g (Y j) +
        ∑ j : Fin r, M.U i j • yIn j := by rfl

/-- Componentwise output equation `\eqref{SGLMs}` for a constant-stepsize SGLM on $\mathbb{R}^m$. -/
def outputStep {m : ℕ} (M : ConstantSGLM s r p) (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ)
    (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) : Fin r → Fin m → ℝ :=
  fun i ↦
    h • ∑ j : Fin s, M.B i j • f (Y j) +
      h ^ 2 • ∑ j : Fin s, M.Bbar i j • g (Y j) +
      ∑ j : Fin r, M.V i j • yIn j

/-- Definitional unfolding of `ConstantSGLM.outputStep`. -/
lemma outputStep_def {m : ℕ} (M : ConstantSGLM s r p) (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ)
    (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) :
    M.outputStep f g h yIn Y = fun i ↦
      h • ∑ j : Fin s, M.B i j • f (Y j) +
        h ^ 2 • ∑ j : Fin s, M.Bbar i j • g (Y j) +
        ∑ j : Fin r, M.V i j • yIn j := by rfl

/-- Evaluation formula for `ConstantSGLM.outputStep`. -/
@[simp, grind =] lemma outputStep_apply {m : ℕ} (M : ConstantSGLM s r p)
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ) (yIn : Fin r → Fin m → ℝ)
    (Y : Fin s → Fin m → ℝ) (i : Fin r) :
    M.outputStep f g h yIn Y i =
      h • ∑ j : Fin s, M.B i j • f (Y j) +
        h ^ 2 • ∑ j : Fin s, M.Bbar i j • g (Y j) +
        ∑ j : Fin r, M.V i j • yIn j := by rfl

/-- Specialization of `ConstantSGLM.stageStep` to a classical GLM `\eqref{GLMs}`
(`main.tex:104-105`). -/
theorem stageStep_ofGLM {m : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (U : Matrix (Fin s) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin s) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) (c : Fin s → ℝ)
    (W : Matrix (Fin r) (Fin (p + 1)) ℝ) (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ)
    (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) (i : Fin s) :
    (ofGLM A U B V c W).stageStep f g h yIn Y i =
      h • ∑ j : Fin s, A i j • f (Y j) + ∑ j : Fin r, U i j • yIn j := by
  simp [ofGLM]

/-- Specialization of `ConstantSGLM.outputStep` to a classical GLM `\eqref{GLMs}`
(`main.tex:106-107`). -/
theorem outputStep_ofGLM {m : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (U : Matrix (Fin s) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin s) ℝ) (V : Matrix (Fin r) (Fin r) ℝ) (c : Fin s → ℝ)
    (W : Matrix (Fin r) (Fin (p + 1)) ℝ) (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ)
    (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) (i : Fin r) :
    (ofGLM A U B V c W).outputStep f g h yIn Y i =
      h • ∑ j : Fin s, B i j • f (Y j) + ∑ j : Fin r, V i j • yIn j := by
  simp [ofGLM]

/-- Kronecker-product stage right-hand side
$h(A \otimes I_m) f(Y) + h^2(\overline{A} \otimes I_m) g(Y) + (U \otimes I_m) y^{[n]}$ on
$\mathrm{Fin}\,s \times \mathrm{Fin}\,m \to \mathbb{R}$. -/
def stageStepKronecker {m : ℕ} (M : ConstantSGLM s r p) (f g : (Fin m → ℝ) → (Fin m → ℝ))
    (h : ℝ) (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) : Fin s × Fin m → ℝ :=
  h • ((M.A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ f (Y q.1) q.2) +
    h ^ 2 • ((M.Abar ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ g (Y q.1) q.2) +
    ((M.U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ yIn q.1 q.2)

/-- Definitional unfolding of `ConstantSGLM.stageStepKronecker`. -/
lemma stageStepKronecker_def {m : ℕ} (M : ConstantSGLM s r p)
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ) (yIn : Fin r → Fin m → ℝ)
    (Y : Fin s → Fin m → ℝ) :
    M.stageStepKronecker f g h yIn Y =
      h • ((M.A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ f (Y q.1) q.2) +
        h ^ 2 • ((M.Abar ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ g (Y q.1) q.2) +
        ((M.U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ yIn q.1 q.2) := by rfl

/-- Kronecker-product output right-hand side
$h(B \otimes I_m) f(Y) + h^2(\overline{B} \otimes I_m) g(Y) + (V \otimes I_m) y^{[n]}$ on
$\mathrm{Fin}\,r \times \mathrm{Fin}\,m \to \mathbb{R}$. -/
def outputStepKronecker {m : ℕ} (M : ConstantSGLM s r p) (f g : (Fin m → ℝ) → (Fin m → ℝ))
    (h : ℝ) (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) : Fin r × Fin m → ℝ :=
  h • ((M.B ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ f (Y q.1) q.2) +
    h ^ 2 • ((M.Bbar ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ g (Y q.1) q.2) +
    ((M.V ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ yIn q.1 q.2)

/-- Definitional unfolding of `ConstantSGLM.outputStepKronecker`. -/
lemma outputStepKronecker_def {m : ℕ} (M : ConstantSGLM s r p)
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ) (yIn : Fin r → Fin m → ℝ)
    (Y : Fin s → Fin m → ℝ) :
    M.outputStepKronecker f g h yIn Y =
      h • ((M.B ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ f (Y q.1) q.2) +
        h ^ 2 • ((M.Bbar ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ g (Y q.1) q.2) +
        ((M.V ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ yIn q.1 q.2) := by rfl

private lemma kronecker_one_mulVec_apply {k l m : ℕ} (P : Matrix (Fin k) (Fin l) ℝ)
    (v : Fin l → Fin m → ℝ) (i : Fin k) (α : Fin m) :
    ((P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q : Fin l × Fin m ↦ v q.1 q.2) (i, α) =
      ∑ j : Fin l, P i j * v j α := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβ; simp [hβ.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Equivalence between componentwise `ConstantSGLM.stageStep` and Kronecker-product
`ConstantSGLM.stageStepKronecker`. -/
theorem stageStep_eq_kronecker {m : ℕ} (M : ConstantSGLM s r p)
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ) (yIn : Fin r → Fin m → ℝ)
    (Y : Fin s → Fin m → ℝ) (i : Fin s) (α : Fin m) :
    M.stageStep f g h yIn Y i α = M.stageStepKronecker f g h yIn Y (i, α) := by
  simp only [stageStep_apply, stageStepKronecker_def, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  rw [kronecker_one_mulVec_apply M.A (fun j ↦ f (Y j)) i α,
    kronecker_one_mulVec_apply M.Abar (fun j ↦ g (Y j)) i α,
    kronecker_one_mulVec_apply M.U yIn i α]

/-- Equivalence between componentwise `ConstantSGLM.outputStep` and Kronecker-product
`ConstantSGLM.outputStepKronecker`. -/
theorem outputStep_eq_kronecker {m : ℕ} (M : ConstantSGLM s r p)
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ) (yIn : Fin r → Fin m → ℝ)
    (Y : Fin s → Fin m → ℝ) (i : Fin r) (α : Fin m) :
    M.outputStep f g h yIn Y i α = M.outputStepKronecker f g h yIn Y (i, α) := by
  simp only [outputStep_apply, outputStepKronecker_def, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  rw [kronecker_one_mulVec_apply M.B (fun j ↦ f (Y j)) i α,
    kronecker_one_mulVec_apply M.Bbar (fun j ↦ g (Y j)) i α,
    kronecker_one_mulVec_apply M.V yIn i α]

end ConstantSGLM

/-! ### Nonuniform Grids and Stepsize Ratios (Section 2, `\eqref{mesh}`) -/

/-- A nonuniform grid $x : \mathbb{Z} \to \mathbb{R}$ with strictly increasing nodes
$x_n < x_{n+1}$ (`\eqref{mesh}`, `main.tex:245-256`). -/
@[ext] structure NonuniformGrid where
  /-- Grid points $x_n$ indexed by $n \in \mathbb{Z}$. -/
  point : ℤ → ℝ
  /-- Strict monotonicity $x_m < x_n$ for $m < n$. -/
  strictMono : StrictMono point

namespace NonuniformGrid

/-- Local stepsize $h_n = x_{n+1} - x_n$ at index $n \in \mathbb{Z}$. -/
def stepSize (G : NonuniformGrid) (n : ℤ) : ℝ :=
  G.point (n + 1) - G.point n

/-- Definitional unfolding of `NonuniformGrid.stepSize`. -/
lemma stepSize_def (G : NonuniformGrid) (n : ℤ) :
    G.stepSize n = G.point (n + 1) - G.point n := by rfl

/-- Positivity $0 < h_n$ of every local stepsize on a `NonuniformGrid`. -/
theorem stepSize_pos (G : NonuniformGrid) (n : ℤ) : 0 < G.stepSize n :=
  sub_pos.mpr (G.strictMono (lt_add_one n))

/-- Nonvanishing $h_n \ne 0$ of every local stepsize on a `NonuniformGrid`. -/
theorem stepSize_ne_zero (G : NonuniformGrid) (n : ℤ) : G.stepSize n ≠ 0 :=
  (G.stepSize_pos n).ne'

/-- Stepsize ratio $\sigma_{n,i} = h_{n-i} / h_n$ for $n \in \mathbb{Z}$ and $i \ge 1$. -/
noncomputable def stepRatio (G : NonuniformGrid) (n : ℤ) (i : ℕ) : ℝ :=
  G.stepSize (n - i) / G.stepSize n

/-- Definitional unfolding of `NonuniformGrid.stepRatio`. -/
lemma stepRatio_def (G : NonuniformGrid) (n : ℤ) (i : ℕ) :
    G.stepRatio n i = G.stepSize (n - i) / G.stepSize n := by rfl

/-- Positivity $0 < \sigma_{n,i}$ of every stepsize ratio on a `NonuniformGrid`. -/
theorem stepRatio_pos (G : NonuniformGrid) (n : ℤ) (i : ℕ) : 0 < G.stepRatio n i :=
  div_pos (G.stepSize_pos _) (G.stepSize_pos _)

/-- Stepsize ratio vector $\sigma_n = [\sigma_{n,1}, \dots, \sigma_{n,\rho}]^T \in \mathbb{R}^\rho$
for $n \in \mathbb{Z}$. -/
noncomputable def stepRatioVec (G : NonuniformGrid) (ρ : ℕ) (n : ℤ) : Fin ρ → ℝ :=
  fun i ↦ G.stepRatio n ((i : ℕ) + 1)

/-- Definitional unfolding of `NonuniformGrid.stepRatioVec`. -/
lemma stepRatioVec_def (G : NonuniformGrid) (ρ : ℕ) (n : ℤ) :
    G.stepRatioVec ρ n = fun i : Fin ρ ↦ G.stepRatio n ((i : ℕ) + 1) := by rfl

/-- Evaluation formula for `NonuniformGrid.stepRatioVec`. -/
@[simp, grind =] lemma stepRatioVec_apply (G : NonuniformGrid) (ρ : ℕ) (n : ℤ) (i : Fin ρ) :
    G.stepRatioVec ρ n i = G.stepRatio n ((i : ℕ) + 1) := by rfl

/-- Positivity of every entry of `NonuniformGrid.stepRatioVec`. -/
theorem stepRatioVec_pos (G : NonuniformGrid) (ρ : ℕ) (n : ℤ) (i : Fin ρ) :
    0 < G.stepRatioVec ρ n i :=
  G.stepRatio_pos n ((i : ℕ) + 1)

/-- Telescoping grid displacement identity: for every $l \in \mathbb{N}$,
$x_{n-l} - x_n = - h_n \sum_{\nu=1}^l \sigma_{n,\nu}$. -/
theorem point_sub_eq_neg_stepSize_mul_sum_stepRatio (G : NonuniformGrid) (n : ℤ) (l : ℕ) :
    G.point (n - l) - G.point n =
      -G.stepSize n * ∑ ν ∈ Finset.Icc 1 l, G.stepRatio n ν := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hsum : ∑ ν ∈ Finset.Icc 1 (l + 1), G.stepRatio n ν =
        (∑ ν ∈ Finset.Icc 1 l, G.stepRatio n ν) + G.stepRatio n (l + 1) := by
      have hsub : Finset.Icc 1 l ⊆ Finset.Icc 1 (l + 1) :=
        Finset.Icc_subset_Icc_right (Nat.le_succ l)
      have hdiff : Finset.Icc 1 (l + 1) \ Finset.Icc 1 l = {l + 1} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [← Finset.sum_sdiff hsub, hdiff, Finset.sum_singleton, add_comm]
    have hidx : (n - ((l + 1 : ℕ) : ℤ)) + 1 = n - (l : ℤ) := by push_cast; omega
    have hsplit : G.point (n - ((l + 1 : ℕ) : ℤ)) - G.point n =
        (G.point (n - (l : ℤ)) - G.point n) - G.stepSize (n - ((l + 1 : ℕ) : ℤ)) := by
      rw [stepSize_def, hidx]; ring
    have hcancel : G.stepSize n * G.stepRatio n (l + 1) = G.stepSize (n - ((l + 1 : ℕ) : ℤ)) := by
      rw [stepRatio_def, mul_div_cancel₀ _ (G.stepSize_ne_zero n)]
    rw [hsplit, ih, hsum, mul_add]
    linarith [hcancel]

/-- Forward-shifted telescoping grid displacement identity: for every $l \ge 1$,
$x_{n+1-l} - x_n = - h_n \sum_{\nu=1}^{l-1} \sigma_{n,\nu}$. -/
theorem point_add_one_sub_eq_neg_stepSize_mul_sum_stepRatio (G : NonuniformGrid) (n : ℤ)
    {l : ℕ} (hl : 1 ≤ l) :
    G.point (n + 1 - l) - G.point n =
      -G.stepSize n * ∑ ν ∈ Finset.Icc 1 (l - 1), G.stepRatio n ν := by
  have hidx : n + 1 - (l : ℤ) = n - ((l - 1 : ℕ) : ℤ) := by omega
  rw [hidx, G.point_sub_eq_neg_stepSize_mul_sum_stepRatio n (l - 1)]

/-- Maximum stepsize $h = \max_{0 \le n < N} h_n$ over $N$ steps (`0` when $N = 0$). -/
noncomputable def maxStepSize (G : NonuniformGrid) (N : ℕ) : ℝ :=
  if hN : 0 < N then
    Finset.univ.sup' ⟨(⟨0, hN⟩ : Fin N), Finset.mem_univ _⟩ fun n : Fin N ↦ G.stepSize (n : ℤ)
  else 0

/-- Definitional unfolding of `NonuniformGrid.maxStepSize`. -/
lemma maxStepSize_def (G : NonuniformGrid) (N : ℕ) :
    G.maxStepSize N =
      if hN : 0 < N then
        Finset.univ.sup' ⟨(⟨0, hN⟩ : Fin N), Finset.mem_univ _⟩ fun n : Fin N ↦ G.stepSize (n : ℤ)
      else 0 := by rfl

/-- Every stepsize $h_n$ for $n < N$ is bounded above by `G.maxStepSize N`. -/
theorem stepSize_le_maxStepSize (G : NonuniformGrid) {N : ℕ} (n : Fin N) :
    G.stepSize (n : ℤ) ≤ G.maxStepSize N := by
  rw [maxStepSize_def, dite_eq_left (Nat.zero_lt_of_lt n.isLt)]
  exact Finset.le_sup' (fun k : Fin N ↦ G.stepSize (k : ℤ)) (Finset.mem_univ n)

/-- Positivity $0 < \max_{0 \le n < N} h_n$ whenever $0 < N$. -/
theorem maxStepSize_pos (G : NonuniformGrid) {N : ℕ} (hN : 0 < N) :
    0 < G.maxStepSize N :=
  lt_of_lt_of_le (G.stepSize_pos 0) (G.stepSize_le_maxStepSize ⟨0, hN⟩)

end NonuniformGrid

/-! ### Variable-Stepsize SDIMSIMs (Section 2, `\eqref{vs-SGLMs}`–`\eqref{VS.SGLMs}`) -/

/-- A variable-stepsize second derivative general linear method / SDIMSIM parameterized by the
stepsize ratio vector $\sigma \in \mathbb{R}^\rho$ (`main.tex:257-300`), with $s$ internal stages,
$r$ external values, and history length $\rho$. -/
@[ext] structure VSSDIMSIM (s r ρ : ℕ) where
  /-- First-derivative stage matrix $A(\sigma) \in \mathbb{R}^{s \times s}$. -/
  A : (Fin ρ → ℝ) → Matrix (Fin s) (Fin s) ℝ
  /-- Second-derivative stage matrix $\overline{A}(\sigma) \in \mathbb{R}^{s \times s}$. -/
  Abar : (Fin ρ → ℝ) → Matrix (Fin s) (Fin s) ℝ
  /-- Input-to-stage matrix $U(\sigma) \in \mathbb{R}^{s \times r}$. -/
  U : (Fin ρ → ℝ) → Matrix (Fin s) (Fin r) ℝ
  /-- First-derivative output matrix $B(\sigma) \in \mathbb{R}^{r \times s}$. -/
  B : (Fin ρ → ℝ) → Matrix (Fin r) (Fin s) ℝ
  /-- Second-derivative output matrix $\overline{B}(\sigma) \in \mathbb{R}^{r \times s}$. -/
  Bbar : (Fin ρ → ℝ) → Matrix (Fin r) (Fin s) ℝ
  /-- Input-to-output propagation matrix $V(\sigma) \in \mathbb{R}^{r \times r}$. -/
  V : (Fin ρ → ℝ) → Matrix (Fin r) (Fin r) ℝ
  /-- Stage abscissa vector $c(\sigma) \in \mathbb{R}^s$. -/
  c : (Fin ρ → ℝ) → Fin s → ℝ

namespace VSSDIMSIM

variable {s r ρ : ℕ}

/-- Componentwise stage equation `\eqref{vs-SGLMs}` for a VS SDIMSIM on $\mathbb{R}^m$. -/
def stageStep {m : ℕ} (M : VSSDIMSIM s r ρ) (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ)
    (σ : Fin ρ → ℝ) (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) :
    Fin s → Fin m → ℝ :=
  fun i ↦
    h • ∑ j : Fin s, M.A σ i j • f (Y j) +
      h ^ 2 • ∑ j : Fin s, M.Abar σ i j • g (Y j) +
      ∑ j : Fin r, M.U σ i j • yIn j

/-- Definitional unfolding of `VSSDIMSIM.stageStep`. -/
lemma stageStep_def {m : ℕ} (M : VSSDIMSIM s r ρ) (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ)
    (σ : Fin ρ → ℝ) (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) :
    M.stageStep f g h σ yIn Y = fun i ↦
      h • ∑ j : Fin s, M.A σ i j • f (Y j) +
        h ^ 2 • ∑ j : Fin s, M.Abar σ i j • g (Y j) +
        ∑ j : Fin r, M.U σ i j • yIn j := by rfl

/-- Evaluation formula for `VSSDIMSIM.stageStep`. -/
@[simp, grind =] lemma stageStep_apply {m : ℕ} (M : VSSDIMSIM s r ρ)
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ) (σ : Fin ρ → ℝ) (yIn : Fin r → Fin m → ℝ)
    (Y : Fin s → Fin m → ℝ) (i : Fin s) :
    M.stageStep f g h σ yIn Y i =
      h • ∑ j : Fin s, M.A σ i j • f (Y j) +
        h ^ 2 • ∑ j : Fin s, M.Abar σ i j • g (Y j) +
        ∑ j : Fin r, M.U σ i j • yIn j := by rfl

/-- Componentwise output equation `\eqref{vs-SGLMs}` for a VS SDIMSIM on $\mathbb{R}^m$. -/
def outputStep {m : ℕ} (M : VSSDIMSIM s r ρ) (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ)
    (σ : Fin ρ → ℝ) (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) :
    Fin r → Fin m → ℝ :=
  fun i ↦
    h • ∑ j : Fin s, M.B σ i j • f (Y j) +
      h ^ 2 • ∑ j : Fin s, M.Bbar σ i j • g (Y j) +
      ∑ j : Fin r, M.V σ i j • yIn j

/-- Definitional unfolding of `VSSDIMSIM.outputStep`. -/
lemma outputStep_def {m : ℕ} (M : VSSDIMSIM s r ρ) (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ)
    (σ : Fin ρ → ℝ) (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) :
    M.outputStep f g h σ yIn Y = fun i ↦
      h • ∑ j : Fin s, M.B σ i j • f (Y j) +
        h ^ 2 • ∑ j : Fin s, M.Bbar σ i j • g (Y j) +
        ∑ j : Fin r, M.V σ i j • yIn j := by rfl

/-- Evaluation formula for `VSSDIMSIM.outputStep`. -/
@[simp, grind =] lemma outputStep_apply {m : ℕ} (M : VSSDIMSIM s r ρ)
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ) (σ : Fin ρ → ℝ) (yIn : Fin r → Fin m → ℝ)
    (Y : Fin s → Fin m → ℝ) (i : Fin r) :
    M.outputStep f g h σ yIn Y i =
      h • ∑ j : Fin s, M.B σ i j • f (Y j) +
        h ^ 2 • ∑ j : Fin s, M.Bbar σ i j • g (Y j) +
        ∑ j : Fin r, M.V σ i j • yIn j := by rfl

/-- Kronecker-product stage right-hand side `\eqref{VS.SGLMs}` on
$\mathrm{Fin}\,s \times \mathrm{Fin}\,m \to \mathbb{R}$. -/
def stageStepKronecker {m : ℕ} (M : VSSDIMSIM s r ρ) (f g : (Fin m → ℝ) → (Fin m → ℝ))
    (h : ℝ) (σ : Fin ρ → ℝ) (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) :
    Fin s × Fin m → ℝ :=
  h • ((M.A σ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ f (Y q.1) q.2) +
    h ^ 2 • ((M.Abar σ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ g (Y q.1) q.2) +
    ((M.U σ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ yIn q.1 q.2)

/-- Definitional unfolding of `VSSDIMSIM.stageStepKronecker`. -/
lemma stageStepKronecker_def {m : ℕ} (M : VSSDIMSIM s r ρ) (f g : (Fin m → ℝ) → (Fin m → ℝ))
    (h : ℝ) (σ : Fin ρ → ℝ) (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) :
    M.stageStepKronecker f g h σ yIn Y =
      h • ((M.A σ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ f (Y q.1) q.2) +
        h ^ 2 • ((M.Abar σ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ g (Y q.1) q.2) +
        ((M.U σ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ yIn q.1 q.2) := by rfl

/-- Kronecker-product output right-hand side `\eqref{VS.SGLMs}` on
$\mathrm{Fin}\,r \times \mathrm{Fin}\,m \to \mathbb{R}$. -/
def outputStepKronecker {m : ℕ} (M : VSSDIMSIM s r ρ) (f g : (Fin m → ℝ) → (Fin m → ℝ))
    (h : ℝ) (σ : Fin ρ → ℝ) (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) :
    Fin r × Fin m → ℝ :=
  h • ((M.B σ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ f (Y q.1) q.2) +
    h ^ 2 • ((M.Bbar σ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ g (Y q.1) q.2) +
    ((M.V σ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ yIn q.1 q.2)

/-- Definitional unfolding of `VSSDIMSIM.outputStepKronecker`. -/
lemma outputStepKronecker_def {m : ℕ} (M : VSSDIMSIM s r ρ) (f g : (Fin m → ℝ) → (Fin m → ℝ))
    (h : ℝ) (σ : Fin ρ → ℝ) (yIn : Fin r → Fin m → ℝ) (Y : Fin s → Fin m → ℝ) :
    M.outputStepKronecker f g h σ yIn Y =
      h • ((M.B σ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ f (Y q.1) q.2) +
        h ^ 2 • ((M.Bbar σ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ g (Y q.1) q.2) +
        ((M.V σ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q ↦ yIn q.1 q.2) := by rfl

private lemma kronecker_one_mulVec_apply {k l m : ℕ} (P : Matrix (Fin k) (Fin l) ℝ)
    (v : Fin l → Fin m → ℝ) (i : Fin k) (α : Fin m) :
    ((P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ fun q : Fin l × Fin m ↦ v q.1 q.2) (i, α) =
      ∑ j : Fin l, P i j * v j α := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβ; simp [hβ.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Equivalence between componentwise `VSSDIMSIM.stageStep` and Kronecker-product
`VSSDIMSIM.stageStepKronecker` (`\eqref{vs-SGLMs}` vs `\eqref{VS.SGLMs}`). -/
theorem stageStep_eq_kronecker {m : ℕ} (M : VSSDIMSIM s r ρ)
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ) (σ : Fin ρ → ℝ) (yIn : Fin r → Fin m → ℝ)
    (Y : Fin s → Fin m → ℝ) (i : Fin s) (α : Fin m) :
    M.stageStep f g h σ yIn Y i α = M.stageStepKronecker f g h σ yIn Y (i, α) := by
  simp only [stageStep_apply, stageStepKronecker_def, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  rw [kronecker_one_mulVec_apply (M.A σ) (fun j ↦ f (Y j)) i α,
    kronecker_one_mulVec_apply (M.Abar σ) (fun j ↦ g (Y j)) i α,
    kronecker_one_mulVec_apply (M.U σ) yIn i α]

/-- Equivalence between componentwise `VSSDIMSIM.outputStep` and Kronecker-product
`VSSDIMSIM.outputStepKronecker` (`\eqref{vs-SGLMs}` vs `\eqref{VS.SGLMs}`). -/
theorem outputStep_eq_kronecker {m : ℕ} (M : VSSDIMSIM s r ρ)
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (h : ℝ) (σ : Fin ρ → ℝ) (yIn : Fin r → Fin m → ℝ)
    (Y : Fin s → Fin m → ℝ) (i : Fin r) (α : Fin m) :
    M.outputStep f g h σ yIn Y i α = M.outputStepKronecker f g h σ yIn Y (i, α) := by
  simp only [outputStep_apply, outputStepKronecker_def, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  rw [kronecker_one_mulVec_apply (M.B σ) (fun j ↦ f (Y j)) i α,
    kronecker_one_mulVec_apply (M.Bbar σ) (fun j ↦ g (Y j)) i α,
    kronecker_one_mulVec_apply (M.V σ) yIn i α]

/-- A VS SDIMSIM is diagonally implicit if $A(\sigma)_{ij} = \overline{A}(\sigma)_{ij} = 0$ for
all $i < j$ and every $\sigma$. -/
def IsDiagonallyImplicit (M : VSSDIMSIM s r ρ) : Prop :=
  ∀ (σ : Fin ρ → ℝ) (i j : Fin s), i < j → M.A σ i j = 0 ∧ M.Abar σ i j = 0

/-- Definitional unfolding of `VSSDIMSIM.IsDiagonallyImplicit`. -/
lemma isDiagonallyImplicit_def (M : VSSDIMSIM s r ρ) :
    M.IsDiagonallyImplicit =
      (∀ (σ : Fin ρ → ℝ) (i j : Fin s), i < j → M.A σ i j = 0 ∧ M.Abar σ i j = 0) := by rfl

/-- A VS SDIMSIM is explicit if $A(\sigma)_{ij} = \overline{A}(\sigma)_{ij} = 0$ for all $i \le j$
and every $\sigma$. -/
def IsExplicit (M : VSSDIMSIM s r ρ) : Prop :=
  ∀ (σ : Fin ρ → ℝ) (i j : Fin s), i ≤ j → M.A σ i j = 0 ∧ M.Abar σ i j = 0

/-- Definitional unfolding of `VSSDIMSIM.IsExplicit`. -/
lemma isExplicit_def (M : VSSDIMSIM s r ρ) :
    M.IsExplicit =
      (∀ (σ : Fin ρ → ℝ) (i j : Fin s), i ≤ j → M.A σ i j = 0 ∧ M.Abar σ i j = 0) := by rfl

/-- Every explicit VS SDIMSIM is diagonally implicit. -/
theorem IsExplicit.isDiagonallyImplicit {M : VSSDIMSIM s r ρ} (h : M.IsExplicit) :
    M.IsDiagonallyImplicit :=
  fun σ i j hij ↦ h σ i j (le_of_lt hij)

/-- Rank-one zero-stability structure $V(\sigma) = e v(\sigma)^T$ with $v(\sigma)^T e = 1$
(`main.tex:297-300`). -/
def HasRankOneV (M : VSSDIMSIM s r ρ) (v : (Fin ρ → ℝ) → (Fin r → ℝ)) : Prop :=
  ∀ σ : Fin ρ → ℝ, M.V σ = Matrix.vecMulVec (fun _ : Fin r ↦ 1) (v σ) ∧ ∑ i : Fin r, v σ i = 1

/-- Definitional unfolding of `VSSDIMSIM.HasRankOneV`. -/
lemma hasRankOneV_def (M : VSSDIMSIM s r ρ) (v : (Fin ρ → ℝ) → (Fin r → ℝ)) :
    M.HasRankOneV v =
      (∀ σ : Fin ρ → ℝ,
        M.V σ = Matrix.vecMulVec (fun _ : Fin r ↦ 1) (v σ) ∧ ∑ i : Fin r, v σ i = 1) := by rfl

/-- Every rank-one propagation matrix $V(\sigma) = e v(\sigma)^T$ with $v(\sigma)^T e = 1$ has unit
row sums $V(\sigma) e = e$. -/
theorem HasRankOneV.row_sum_eq_one {M : VSSDIMSIM s r ρ} {v : (Fin ρ → ℝ) → (Fin r → ℝ)}
    (hV : M.HasRankOneV v) (σ : Fin ρ → ℝ) (i : Fin r) :
    ∑ j : Fin r, M.V σ i j = 1 := by
  rcases hV σ with ⟨hVσ, hvσ⟩
  rw [hVσ]
  simp [Matrix.vecMulVec_apply, hvσ]

/-- The all-ones vector $e$ is an eigenvector of $V(\sigma)$ with eigenvalue $1$
(`main.tex:309-310`). -/
theorem HasRankOneV.mulVec_ones {M : VSSDIMSIM s r ρ} {v : (Fin ρ → ℝ) → (Fin r → ℝ)}
    (hV : M.HasRankOneV v) (σ : Fin ρ → ℝ) :
    M.V σ *ᵥ (fun _ : Fin r ↦ 1) = fun _ : Fin r ↦ 1 := by
  ext i
  simp [Matrix.mulVec, dotProduct, hV.row_sum_eq_one σ i]

/-- Product of two rank-one propagation matrices collapses:
$(e v(\sigma_1)^T)(e v(\sigma_0)^T) = e v(\sigma_0)^T$. -/
theorem HasRankOneV.mul_eq {M : VSSDIMSIM s r ρ} {v : (Fin ρ → ℝ) → (Fin r → ℝ)}
    (hV : M.HasRankOneV v) (σ₁ σ₀ : Fin ρ → ℝ) :
    M.V σ₁ * M.V σ₀ = M.V σ₀ := by
  rcases hV σ₁ with ⟨hV₁, hv₁⟩
  rcases hV σ₀ with ⟨hV₀, _⟩
  rw [hV₁, hV₀]
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, one_mul, ← Finset.sum_mul, hv₁]

/-- Idempotence $V(\sigma)^2 = V(\sigma)$ of a rank-one propagation matrix (`main.tex:307-310`). -/
theorem HasRankOneV.sq_eq {M : VSSDIMSIM s r ρ} {v : (Fin ρ → ℝ) → (Fin r → ℝ)}
    (hV : M.HasRankOneV v) (σ : Fin ρ → ℝ) : M.V σ * M.V σ = M.V σ :=
  hV.mul_eq σ σ

/-- Any eigenvalue $\mu$ of a rank-one propagation matrix $V(\sigma) = e v(\sigma)^T$ with
$v(\sigma)^T e = 1$ equals $0$ or $1$ (`main.tex:309-310`). -/
theorem HasRankOneV.eigenvalue_eq_zero_or_one {M : VSSDIMSIM s r ρ}
    {v : (Fin ρ → ℝ) → (Fin r → ℝ)} (hV : M.HasRankOneV v) (σ : Fin ρ → ℝ)
    {μ : ℝ} {w : Fin r → ℝ} (hw : w ≠ 0) (heig : M.V σ *ᵥ w = μ • w) :
    μ = 0 ∨ μ = 1 := by
  have hsq : (M.V σ * M.V σ) *ᵥ w = M.V σ *ᵥ w := by rw [hV.sq_eq]
  rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul] at hsq
  have hdiff : (μ * μ - μ) • w = 0 := by rw [sub_smul, hsq, sub_self]
  rcases smul_eq_zero.mp hdiff with hμ | hw0
  · have hfac : μ * (μ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h1)
  · exact False.elim (hw hw0)

/-- For any sequence of stepsize ratio vectors $\sigma_0, \sigma_1, \dots$ and any $n \ge 1$, the
ordered product $\prod_{j=0}^{n-1} V(\sigma_{n-1-j})$ reduces to $V(\sigma_0) = e v(\sigma_0)^T$,
establishing unconditional zero-stability on $y' = 0$ (`main.tex:300-309`). -/
theorem HasRankOneV.orderedProd_eq {M : VSSDIMSIM s r ρ} {v : (Fin ρ → ℝ) → (Fin r → ℝ)}
    (hV : M.HasRankOneV v) (σ : ℕ → Fin ρ → ℝ) :
    ∀ n : ℕ, (List.range (n + 1)).reverse.foldl (fun acc k ↦ acc * M.V (σ k)) 1 = M.V (σ 0)
  | 0 => by simp
  | n + 1 => by
    have hrange : (List.range (n + 2)).reverse = (n + 1) :: (List.range (n + 1)).reverse := by
      rw [List.range_succ, List.reverse_append]; rfl
    rw [hrange, List.foldl_cons, one_mul]
    have hfold : ∀ (L : List ℕ) (P : Matrix (Fin r) (Fin r) ℝ),
        L.foldl (fun acc k ↦ acc * M.V (σ k)) P =
          P * L.foldl (fun acc k ↦ acc * M.V (σ k)) 1 := by
      intro L
      induction L with
      | nil => intro P; simp
      | cons a tl ih =>
        intro P
        simp only [List.foldl_cons, one_mul]
        rw [ih (P * M.V (σ a)), ih (M.V (σ a)), Matrix.mul_assoc]
    rw [hfold, HasRankOneV.orderedProd_eq hV σ n]
    exact hV.mul_eq (σ (n + 1)) (σ 0)

/-- If $y^{[k+1]} = V(\sigma_k) y^{[k]}$ for all $k \ge 0$ (the zero-RHS equation $y' = 0$), then
$y^{[n]} = e v(\sigma_0)^T y^{[0]}$ for every $n \ge 1$ (`main.tex:302-308`). -/
theorem HasRankOneV.zero_rhs_iter_eq {M : VSSDIMSIM s r ρ} {v : (Fin ρ → ℝ) → (Fin r → ℝ)}
    (hV : M.HasRankOneV v) (σ : ℕ → Fin ρ → ℝ) (y : ℕ → Fin r → ℝ)
    (hstep : ∀ k : ℕ, y (k + 1) = M.V (σ k) *ᵥ y k) :
    ∀ n : ℕ, y (n + 1) = Matrix.vecMulVec (fun _ : Fin r ↦ 1) (v (σ 0)) *ᵥ y 0
  | 0 => by
    rw [hstep 0, (hV (σ 0)).1]
  | n + 1 => by
    rw [hstep (n + 1), HasRankOneV.zero_rhs_iter_eq hV σ y hstep n, ← (hV (σ 0)).1,
      Matrix.mulVec_mulVec, hV.mul_eq (σ (n + 1)) (σ 0), (hV (σ 0)).1]

/-- Stage pencil $I_s - z A(\sigma) - z^2 \overline{A}(\sigma) \in \mathbb{C}^{s \times s}$ at
$z \in \mathbb{C}$. -/
def stageStabilityPencil (M : VSSDIMSIM s r ρ) (z : ℂ) (σ : Fin ρ → ℝ) :
    Matrix (Fin s) (Fin s) ℂ :=
  1 - z • (M.A σ).map Complex.ofReal - (z ^ 2) • (M.Abar σ).map Complex.ofReal

/-- Definitional unfolding of `VSSDIMSIM.stageStabilityPencil`. -/
lemma stageStabilityPencil_def (M : VSSDIMSIM s r ρ) (z : ℂ) (σ : Fin ρ → ℝ) :
    M.stageStabilityPencil z σ =
      1 - z • (M.A σ).map Complex.ofReal - (z ^ 2) • (M.Abar σ).map Complex.ofReal := by rfl

/-- Propagation (stability) matrix
$M(z; \sigma) = V(\sigma) + (z B(\sigma) + z^2 \overline{B}(\sigma))
(I - z A(\sigma) - z^2 \overline{A}(\sigma))^{-1} U(\sigma)$ (`main.tex:316-322`, `692-694`). -/
noncomputable def propagationMatrix (M : VSSDIMSIM s r ρ) (z : ℂ) (σ : Fin ρ → ℝ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (M.V σ).map Complex.ofReal +
    (z • (M.B σ).map Complex.ofReal + (z ^ 2) • (M.Bbar σ).map Complex.ofReal) *
      (M.stageStabilityPencil z σ)⁻¹ *
      (M.U σ).map Complex.ofReal

/-- Definitional unfolding of `VSSDIMSIM.propagationMatrix`. -/
lemma propagationMatrix_def (M : VSSDIMSIM s r ρ) (z : ℂ) (σ : Fin ρ → ℝ) :
    M.propagationMatrix z σ =
      (M.V σ).map Complex.ofReal +
        (z • (M.B σ).map Complex.ofReal + (z ^ 2) • (M.Bbar σ).map Complex.ofReal) *
          (M.stageStabilityPencil z σ)⁻¹ *
          (M.U σ).map Complex.ofReal := by rfl

/-- Stability characteristic polynomial $p(w, z; \sigma) = \det(w I_r - M(z; \sigma))$
(`main.tex:696-698`). -/
noncomputable def stabilityCharPoly (M : VSSDIMSIM s r ρ) (w z : ℂ) (σ : Fin ρ → ℝ) : ℂ :=
  (w • (1 : Matrix (Fin r) (Fin r) ℂ) - M.propagationMatrix z σ).det

/-- Definitional unfolding of `VSSDIMSIM.stabilityCharPoly`. -/
lemma stabilityCharPoly_def (M : VSSDIMSIM s r ρ) (w z : ℂ) (σ : Fin ρ → ℝ) :
    M.stabilityCharPoly w z σ =
      (w • (1 : Matrix (Fin r) (Fin r) ℂ) - M.propagationMatrix z σ).det := by rfl

/-- Applying the VS SDIMSIM `\eqref{VS.SGLMs}` to the scalar linear test equation $y' = \xi y$
with $z = \xi h$ and invertible stage stability pencil yields $y^{[n+1]} = M(z; \sigma) y^{[n]}$
(`main.tex:311-322`). -/
theorem linearTest_output_eq_propagationMatrix_mulVec (M : VSSDIMSIM s r ρ) (z : ℂ)
    (σ : Fin ρ → ℝ) (yIn yOut : Fin r → ℂ) (Y : Fin s → ℂ)
    (hdet : IsUnit (M.stageStabilityPencil z σ).det)
    (hstage : Y =
      z • ((M.A σ).map Complex.ofReal *ᵥ Y) +
        (z ^ 2) • ((M.Abar σ).map Complex.ofReal *ᵥ Y) +
        ((M.U σ).map Complex.ofReal *ᵥ yIn))
    (hout : yOut =
      z • ((M.B σ).map Complex.ofReal *ᵥ Y) +
        (z ^ 2) • ((M.Bbar σ).map Complex.ofReal *ᵥ Y) +
        ((M.V σ).map Complex.ofReal *ᵥ yIn)) :
    yOut = M.propagationMatrix z σ *ᵥ yIn := by
  have hpencil : M.stageStabilityPencil z σ *ᵥ Y = (M.U σ).map Complex.ofReal *ᵥ yIn := by
    rw [stageStabilityPencil_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, sub_sub]
    exact (eq_sub_of_add_eq' hstage.symm).symm
  have hY : Y = (M.stageStabilityPencil z σ)⁻¹ *ᵥ ((M.U σ).map Complex.ofReal *ᵥ yIn) := by
    calc Y = ((M.stageStabilityPencil z σ)⁻¹ * M.stageStabilityPencil z σ) *ᵥ Y := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (M.stageStabilityPencil z σ)⁻¹ *ᵥ (M.stageStabilityPencil z σ *ᵥ Y) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (M.stageStabilityPencil z σ)⁻¹ *ᵥ ((M.U σ).map Complex.ofReal *ᵥ yIn) := by
          rw [hpencil]
  rw [propagationMatrix_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, ← hY, add_comm]
  exact hout

/-- Iterating the linear test equation $y' = \xi y$ for $n$ steps gives
$y^{[n]} = \bigl(\prod_{j=0}^{n-1} M(z_j; \sigma_j)\bigr) y^{[0]}$ (`main.tex:313-314`). -/
theorem linearTest_iter_eq_prod_propagationMatrix (M : VSSDIMSIM s r ρ) (z : ℕ → ℂ)
    (σ : ℕ → Fin ρ → ℝ) (y : ℕ → Fin r → ℂ)
    (hstep : ∀ k : ℕ, y (k + 1) = M.propagationMatrix (z k) (σ k) *ᵥ y k) :
    ∀ n : ℕ,
      y n = (List.range n).reverse.foldl (fun acc k ↦ acc * M.propagationMatrix (z k) (σ k)) 1 *ᵥ
        y 0
  | 0 => by simp
  | n + 1 => by
    have hrange : (List.range (n + 1)).reverse = n :: (List.range n).reverse := by
      rw [List.range_succ, List.reverse_append]; rfl
    rw [hrange, List.foldl_cons, one_mul]
    have hfold : ∀ (L : List ℕ) (P : Matrix (Fin r) (Fin r) ℂ),
        L.foldl (fun acc k ↦ acc * M.propagationMatrix (z k) (σ k)) P =
          P * L.foldl (fun acc k ↦ acc * M.propagationMatrix (z k) (σ k)) 1 := by
      intro L
      induction L with
      | nil => intro P; simp
      | cons a tl ih =>
        intro P
        simp only [List.foldl_cons, one_mul]
        rw [ih (P * M.propagationMatrix (z a) (σ a)), ih (M.propagationMatrix (z a) (σ a)),
          Matrix.mul_assoc]
    rw [hfold, ← Matrix.mulVec_mulVec, ← linearTest_iter_eq_prod_propagationMatrix M z σ y hstep n]
    exact hstep n

end VSSDIMSIM

end Papers.arxiv_2105_05668
