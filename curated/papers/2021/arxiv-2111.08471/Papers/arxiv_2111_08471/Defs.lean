module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Lu Liu, Haibo Ji, Xinghu Wang,
   "Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced
   Directed Networks", arXiv:2111.08471 (v1), https://arxiv.org/abs/2111.08471, DOI:
   https://doi.org/10.1109/TCYB.2022.3191938. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Shared Definitions for `arXiv:2111.08471v1`

Shared mathematical carriers, heterogeneous multi-agent linear dynamics, optimization objective,
standing assumptions (Assumptions 1–3), regulator matrix equations, and state-feedback /
observer-based output-feedback closed-loop systems for Jin Zhang, Lu Liu, Haibo Ji, and
Xinghu Wang, *Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over
Weight-Unbalanced Directed Networks* (`arXiv:2111.08471v1`).

## Main declarations

* `HeteroMAS`: Heterogeneous linear multi-agent dynamics `(A_i, B_i, C_i)` for `N` agents with
  common output dimension `q`, along with stacked block-diagonal matrices `blockA`, `blockB`,
  `blockC` (`Matrix.blockDiagonal'`).
* `globalCost`, `liftCost`, `consensusSet`: Global optimization problem `(3)` and constrained
  lifted reformulation `(4)`.
* `AssumpCost`, `AssumpGraph`, `AssumpRegulator`: Standing Assumptions 1, 2, and 3 on canonical
  `StrongConvexOn`, `TauCeti.HasLipschitzGrad`, `Matrix.IsNonnegWeightMatrix`,
  `Matrix.IsStronglyConnected`, and `Matrix.IsContinuousStabilizable` / block rank.
* `IsRegulatorTriplet`, `StateFeedbackParams`, `OutputFeedbackParams`: Matrix equations `(5)` and
  Hurwitz controller/observer gains.
* `IsStateFeedbackSol`, `IsOutputFeedbackSol`: Trajectories of the state-feedback `(6)/(7)` and
  observer-based output-feedback `(29)/(30)` closed-loop systems on `[0, ∞)`.

## Source correspondence

* Equations `(2)`–`(5)` and Assumptions 1–3 (`arXiv.tex:158-224`).
* Equations `(6)`–`(7)` (`arXiv.tex:238-256`) and `(29)`–`(30)` (`arXiv.tex:502-522`).

## Formalization Notes

* None in these core definitions.
-/

public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2111_08471

section EuclideanBridge

/-- Euclidean `L²` norm identification on `d → ℝ`, via `WithLp.toLp 2`. -/
noncomputable abbrev toEuclid {d : Type*} (x : d → ℝ) : EuclideanSpace ℝ d :=
  WithLp.toLp 2 x

/-- The Euclidean `ℓ²` norm of a vector `x : d → ℝ`. -/
noncomputable def eucNorm {d : Type*} [Fintype d] (x : d → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖

/-- Definitional unfolding of `eucNorm`. -/
theorem eucNorm_def {d : Type*} [Fintype d] (x : d → ℝ) :
    eucNorm x = ‖WithLp.toLp 2 x‖ := by
  rfl

@[simp, grind =]
theorem eucNorm_sq {d : Type*} [Fintype d] (x : d → ℝ) :
    eucNorm x ^ 2 = x ⬝ᵥ x := by
  rw [eucNorm_def, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp]
  simp only [star_trivial]

theorem eucNorm_nonneg {d : Type*} [Fintype d] (x : d → ℝ) :
    0 ≤ eucNorm x := by
  rw [eucNorm_def]
  exact norm_nonneg _

@[simp, grind =]
theorem eucNorm_zero {d : Type*} [Fintype d] :
    eucNorm (0 : d → ℝ) = 0 := by
  simp [eucNorm_def]

@[simp, grind =]
theorem eucNorm_eq_zero {d : Type*} [Fintype d] {x : d → ℝ} :
    eucNorm x = 0 ↔ x = 0 := by
  simp [eucNorm_def]

theorem eucNorm_add_le {d : Type*} [Fintype d] (x y : d → ℝ) :
    eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  rw [eucNorm_def, eucNorm_def, eucNorm_def, WithLp.toLp_add]
  exact norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

theorem eucNorm_sub_comm {d : Type*} [Fintype d] (x y : d → ℝ) :
    eucNorm (x - y) = eucNorm (y - x) := by
  rw [eucNorm_def, eucNorm_def, WithLp.toLp_sub, WithLp.toLp_sub]
  exact norm_sub_rev (WithLp.toLp 2 x) (WithLp.toLp 2 y)

theorem abs_dotProduct_le_eucNorm {d : Type*} [Fintype d] (x y : d → ℝ) :
    |x ⬝ᵥ y| ≤ eucNorm x * eucNorm y := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial] at h
  rw [eucNorm_def, eucNorm_def, mul_comm]
  exact h

theorem eucNorm_coord_le {d : Type*} [Fintype d] (x : d → ℝ) (i : d) :
    |x i| ≤ eucNorm x := by
  simpa only [eucNorm_def, Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x) i

end EuclideanBridge

section HeterogeneousSystem

/-- A heterogeneous linear multi-agent system with `N` agents, input dimensions `p i`,
state dimensions `n i`, and common output dimension `q`:
$\dot{x}_i = A_i x_i + B_i u_i$, $y_i = C_i x_i$. -/
@[ext]
structure HeteroMAS (N : ℕ) (p n : Fin N → ℕ) (q : ℕ) where
  /-- State transition matrix $A_i \in \mathbb{R}^{n_i \times n_i}$ for agent `i`. -/
  A : ∀ i : Fin N, Matrix (Fin (n i)) (Fin (n i)) ℝ
  /-- Input matrix $B_i \in \mathbb{R}^{n_i \times p_i}$ for agent `i`. -/
  B : ∀ i : Fin N, Matrix (Fin (n i)) (Fin (p i)) ℝ
  /-- Output matrix $C_i \in \mathbb{R}^{q \times n_i}$ for agent `i`. -/
  C : ∀ i : Fin N, Matrix (Fin q) (Fin (n i)) ℝ

/-- State index type of the stacked heterogeneous multi-agent system,
indexed by `(Σ i, Fin (n i))`. -/
abbrev StateIdx (N : ℕ) (n : Fin N → ℕ) := (i : Fin N) × (Fin (n i))

/-- Flatten a family of agent vectors `∀ i, Fin (d i) → ℝ` into `(Σ i, Fin (d i)) → ℝ`. -/
def stackVec {N : ℕ} {d : Fin N → ℕ} (v : ∀ i : Fin N, Fin (d i) → ℝ) :
    (Σ i : Fin N, Fin (d i)) → ℝ :=
  fun ij ↦ v ij.1 ij.2

/-- Unflatten a stacked vector `(Σ i, Fin (d i)) → ℝ` into agent components. -/
def unstackVec {N : ℕ} {d : Fin N → ℕ} (v : (Σ i : Fin N, Fin (d i)) → ℝ) :
    ∀ i : Fin N, Fin (d i) → ℝ :=
  fun i j ↦ v ⟨i, j⟩

@[simp, grind =]
theorem stackVec_apply {N : ℕ} {d : Fin N → ℕ} (v : ∀ i, Fin (d i) → ℝ) (i : Fin N)
    (j : Fin (d i)) : stackVec v ⟨i, j⟩ = v i j := by
  rfl

@[simp, grind =]
theorem unstackVec_apply {N : ℕ} {d : Fin N → ℕ} (v : (Σ i, Fin (d i)) → ℝ) (i : Fin N)
    (j : Fin (d i)) : unstackVec v i j = v ⟨i, j⟩ := by
  rfl

@[simp]
theorem unstackVec_stackVec {N : ℕ} {d : Fin N → ℕ} (v : ∀ i, Fin (d i) → ℝ) :
    unstackVec (stackVec v) = v := by
  rfl

@[simp]
theorem stackVec_unstackVec {N : ℕ} {d : Fin N → ℕ} (v : (Σ i, Fin (d i)) → ℝ) :
    stackVec (unstackVec v) = v := by
  ext ⟨i, j⟩; rfl

/-- Index equivalence `(Fin N × Fin q) ≃ (Σ _ : Fin N, Fin q)` at universe `0`. -/
def prodSigmaEquiv (N q : ℕ) : (Fin N × Fin q) ≃ (Σ _ : Fin N, Fin q) :=
  (Equiv.sigmaEquivProd (Fin N) (Fin q)).symm

theorem prodSigmaEquiv_apply (N q : ℕ) (ij : Fin N × Fin q) :
    prodSigmaEquiv N q ij = ⟨ij.1, ij.2⟩ := by
  rfl

/-- Block-diagonal state matrix `A = diag(A_1, ..., A_N)` on stacked coordinates. -/
def HeteroMAS.blockA {N : ℕ} {p n : Fin N → ℕ} {q : ℕ} (sys : HeteroMAS N p n q) :
    Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℝ :=
  Matrix.blockDiagonal' sys.A

/-- Block-diagonal input matrix `B = diag(B_1, ..., B_N)` on stacked coordinates. -/
def HeteroMAS.blockB {N : ℕ} {p n : Fin N → ℕ} {q : ℕ} (sys : HeteroMAS N p n q) :
    Matrix (Σ i, Fin (n i)) (Σ i, Fin (p i)) ℝ :=
  Matrix.blockDiagonal' sys.B

/-- Block-diagonal output matrix `C = diag(C_1, ..., C_N)` on stacked coordinates. -/
def HeteroMAS.blockC {N : ℕ} {p n : Fin N → ℕ} {q : ℕ} (sys : HeteroMAS N p n q) :
    Matrix (Fin N × Fin q) (Σ i, Fin (n i)) ℝ :=
  (Matrix.blockDiagonal' sys.C).submatrix (prodSigmaEquiv N q) id

theorem HeteroMAS.blockA_def {N : ℕ} {p n : Fin N → ℕ} {q : ℕ} (sys : HeteroMAS N p n q) :
    sys.blockA = Matrix.blockDiagonal' sys.A := by
  rfl

theorem HeteroMAS.blockB_def {N : ℕ} {p n : Fin N → ℕ} {q : ℕ} (sys : HeteroMAS N p n q) :
    sys.blockB = Matrix.blockDiagonal' sys.B := by
  rfl

theorem HeteroMAS.blockC_def {N : ℕ} {p n : Fin N → ℕ} {q : ℕ} (sys : HeteroMAS N p n q) :
    sys.blockC = (Matrix.blockDiagonal' sys.C).submatrix (prodSigmaEquiv N q) id := by
  rfl

/-- Individual agent outputs `y_i = C_i x_i` packed as `Fin N × Fin q → ℝ`. -/
def agentOutput {N : ℕ} {p n : Fin N → ℕ} {q : ℕ} (sys : HeteroMAS N p n q)
    (x : ∀ i : Fin N, Fin (n i) → ℝ) : Fin N × Fin q → ℝ :=
  fun ij ↦ (sys.C ij.1 *ᵥ x ij.1) ij.2

@[simp, grind =]
theorem agentOutput_apply {N : ℕ} {p n : Fin N → ℕ} {q : ℕ} (sys : HeteroMAS N p n q)
    (x : ∀ i : Fin N, Fin (n i) → ℝ) (i : Fin N) (k : Fin q) :
    agentOutput sys x (i, k) = (sys.C i *ᵥ x i) k := by
  rfl

theorem blockC_mulVec_stackVec {N : ℕ} {p n : Fin N → ℕ} {q : ℕ} (sys : HeteroMAS N p n q)
    (x : ∀ i : Fin N, Fin (n i) → ℝ) :
    sys.blockC *ᵥ stackVec x = agentOutput sys x := by
  ext ⟨i, k⟩
  simp only [HeteroMAS.blockC_def, Matrix.mulVec, Matrix.submatrix_apply, id_eq,
    prodSigmaEquiv_apply, dotProduct, Matrix.blockDiagonal'_apply, agentOutput_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

end HeterogeneousSystem

section OptimizationObjective

/-- Replicate an output vector `y : Fin q → ℝ` across all `N` agents (`1_N ⊗ y`). -/
def replicateOut (N : ℕ) {q : ℕ} (y : Fin q → ℝ) : Fin N × Fin q → ℝ :=
  fun ij ↦ y ij.2

@[simp, grind =]
theorem replicateOut_apply (N : ℕ) {q : ℕ} (y : Fin q → ℝ) (i : Fin N) (k : Fin q) :
    replicateOut N y (i, k) = y k := by
  rfl

/-- Global cost function $f(y) = \sum_{i=1}^N f_i(y)$ on `EuclideanSpace ℝ (Fin q)`. -/
def globalCost {N q : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    (y : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ∑ i : Fin N, f i y

theorem globalCost_def {N q : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ) :
    globalCost f = fun y ↦ ∑ i : Fin N, f i y := by
  rfl

@[simp, grind =]
theorem globalCost_apply {N q : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    (y : EuclideanSpace ℝ (Fin q)) :
    globalCost f y = ∑ i : Fin N, f i y := by
  rfl

/-- Lifted separable cost function $\tilde{f}(Y) = \sum_{i=1}^N f_i(y_i)$ for
$Y = (y_1, \dots, y_N) \in (\mathbb{R}^q)^N$. -/
def liftCost {N q : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    (Y : Fin N × Fin q → ℝ) : ℝ :=
  ∑ i : Fin N, f i (WithLp.toLp 2 (fun k ↦ Y (i, k)))

theorem liftCost_def {N q : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ) :
    liftCost f = fun Y ↦ ∑ i : Fin N, f i (WithLp.toLp 2 (fun k ↦ Y (i, k))) := by
  rfl

@[simp, grind =]
theorem liftCost_apply {N q : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    (Y : Fin N × Fin q → ℝ) :
    liftCost f Y = ∑ i : Fin N, f i (WithLp.toLp 2 (fun k ↦ Y (i, k))) := by
  rfl

theorem liftCost_replicateOut {N q : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    (y : EuclideanSpace ℝ (Fin q)) :
    liftCost f (replicateOut N y.ofLp) = globalCost f y := by
  simp only [liftCost_apply, replicateOut_apply, globalCost_apply, WithLp.toLp_ofLp]

/-- Stacked gradient $\nabla \tilde{f}(Y)$ collecting agentwise gradients $\nabla f_i(y_i)$. -/
noncomputable def liftGrad {N q : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    (Y : Fin N × Fin q → ℝ) : Fin N × Fin q → ℝ :=
  fun ik ↦ (gradient (f ik.1) (WithLp.toLp 2 (fun k ↦ Y (ik.1, k)))).ofLp ik.2

@[simp, grind =]
theorem liftGrad_apply {N q : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    (Y : Fin N × Fin q → ℝ) (i : Fin N) (k : Fin q) :
    liftGrad f Y (i, k) = (gradient (f i) (WithLp.toLp 2 (fun j ↦ Y (i, j)))).ofLp k := by
  rfl

/-- Consensus subspace $\{Y \in \mathbb{R}^{Nq} \mid (\mathcal{L} \otimes I_q) Y = 0\}$. -/
def consensusSet {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (q : ℕ) :
    Set (Fin N × Fin q → ℝ) :=
  {Y | (A.outLaplacian ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ Y = 0}

@[simp, grind =]
theorem mem_consensusSet_iff {N q : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (Y : Fin N × Fin q → ℝ) :
    Y ∈ consensusSet A q ↔
      (A.outLaplacian ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ Y = 0 := Iff.rfl

end OptimizationObjective

section StandingAssumptions

/-- **Assumption 1**: Each local cost function `f_i : ℝ^q → ℝ` is continuously differentiable,
strongly convex on `ℝ^q` with constant `m_i > 0`, and its gradient `∇ f_i` is globally Lipschitz
on `ℝ^q` with constant `M_i > 0`. -/
structure AssumpCost {N q : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    (m M : Fin N → ℝ) : Prop where
  /-- Strong convexity constants `m_i` are strictly positive. -/
  m_pos : ∀ i : Fin N, 0 < m i
  /-- Lipschitz gradient constants `M_i` are strictly positive. -/
  M_pos : ∀ i : Fin N, 0 < M i
  /-- Each local cost function `f_i` is continuously differentiable (`C^1`). -/
  contDiff : ∀ i : Fin N, ContDiff ℝ 1 (f i)
  /-- Each local cost function `f_i` is strongly convex with parameter `m_i`. -/
  strongConvex : ∀ i : Fin N, StrongConvexOn Set.univ (m i) (f i)
  /-- Each gradient `∇ f_i` is globally Lipschitz with constant `M_i`. -/
  lipschitzGrad : ∀ i : Fin N, TauCeti.HasLipschitzGrad (M i) (f i) (gradient (f i))

/-- **Assumption 2**: The communication weighted directed graph `(V, E, A)` of order `N ≥ 1` has
nonnegative adjacency weights, no self-loops (`a_{ii} = 0`), and is strongly connected. -/
structure AssumpGraph {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop where
  /-- There is at least one agent (`N ≥ 1`). -/
  nonempty_agents : Nonempty (Fin N)
  /-- Edge weights are nonnegative (`a_{ij} ≥ 0`). -/
  nonneg : A.IsNonnegWeightMatrix
  /-- There are no self-loops (`a_{ii} = 0`). -/
  zero_diag : ∀ i : Fin N, A i i = 0
  /-- The weighted digraph is strongly connected. -/
  stronglyConnected : A.IsStronglyConnected

/-- **Assumption 3**: For each agent `i`, `(A_i, B_i)` is stabilizable and the block matrix
`[[C_i B_i, 0], [-A_i B_i, B_i]]` has full row rank `n_i + q`. -/
structure AssumpRegulator {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) : Prop where
  /-- Each pair `(A_i, B_i)` is continuous-time stabilizable. -/
  stabilizable : ∀ i : Fin N, Matrix.IsContinuousStabilizable (sys.A i) (sys.B i)
  /-- Each block matrix `[[C_i B_i, 0], [-A_i B_i, B_i]]` has rank `n_i + q`. -/
  fullRank : ∀ i : Fin N,
    (Matrix.fromBlocks (sys.C i * sys.B i) 0 (-(sys.A i * sys.B i)) (sys.B i)).rank =
      n i + q

/-- Regulator matrix equations `(5)` for an agent `i`:
$C_i \Psi_i = I_q$, $B_i \Phi_i = A_i \Psi_i$, and $B_i \Upsilon_i = \Psi_i$. -/
structure IsRegulatorTriplet {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q)
    (Ups Phi : ∀ i : Fin N, Matrix (Fin (p i)) (Fin q) ℝ)
    (Psi : ∀ i : Fin N, Matrix (Fin (n i)) (Fin q) ℝ) : Prop where
  /-- Output regulation matching $C_i \Psi_i - I_q = 0$. -/
  outputEq : ∀ i : Fin N, sys.C i * Psi i = 1
  /-- State invariance equation $B_i \Phi_i - A_i \Psi_i = 0$. -/
  stateEq : ∀ i : Fin N, sys.B i * Phi i = sys.A i * Psi i
  /-- Input matching equation $B_i \Upsilon_i - \Psi_i = 0$. -/
  inputEq : ∀ i : Fin N, sys.B i * Ups i = Psi i

/-- Admissible state-feedback controller parameters: solution triplets `(Υ, Φ, Ψ)` of `(5)`,
stabilizing state-feedback gains `K_i` (`A_i - B_i K_i` Hurwitz), and positive coupling gains
`γ_1, γ_2`. -/
structure StateFeedbackParams {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) where
  /-- Input matrix gain $\Upsilon_i \in \mathbb{R}^{p_i \times q}$. -/
  Ups : ∀ i : Fin N, Matrix (Fin (p i)) (Fin q) ℝ
  /-- Regulator feed-forward gain $\Phi_i \in \mathbb{R}^{p_i \times q}$. -/
  Phi : ∀ i : Fin N, Matrix (Fin (p i)) (Fin q) ℝ
  /-- Output injection matrix $\Psi_i \in \mathbb{R}^{n_i \times q}$. -/
  Psi : ∀ i : Fin N, Matrix (Fin (n i)) (Fin q) ℝ
  /-- State-feedback gain matrix $K_i \in \mathbb{R}^{p_i \times n_i}$. -/
  K : ∀ i : Fin N, Matrix (Fin (p i)) (Fin (n i)) ℝ
  /-- Coupling gain $\gamma_1 > 0$. -/
  γ₁ : ℝ
  /-- Coupling gain $\gamma_2 > 0$. -/
  γ₂ : ℝ
  /-- Matrix equations `(5)` hold for `(Υ, Φ, Ψ)`. -/
  triplet_valid : IsRegulatorTriplet sys Ups Phi Psi
  /-- Each closed-loop matrix `A_i - B_i K_i` is Hurwitz stable. -/
  hurwitz_K : ∀ i : Fin N, (sys.A i - sys.B i * K i).IsHurwitzStable
  /-- Coupling gain $\gamma_1$ is strictly positive. -/
  γ₁_pos : 0 < γ₁
  /-- Coupling gain $\gamma_2$ is strictly positive. -/
  γ₂_pos : 0 < γ₂

/-- Block-diagonal gain matrix `K = diag(K_1, ..., K_N)`. -/
def StateFeedbackParams.blockK {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} (P : StateFeedbackParams sys) :
    Matrix (Σ i, Fin (p i)) (Σ i, Fin (n i)) ℝ :=
  Matrix.blockDiagonal' P.K

/-- Block-diagonal matrix `Υ = diag(Υ_1, ..., Υ_N)`. -/
def StateFeedbackParams.blockUps {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} (P : StateFeedbackParams sys) :
    Matrix (Σ i, Fin (p i)) (Fin N × Fin q) ℝ :=
  (Matrix.blockDiagonal' P.Ups).submatrix id (prodSigmaEquiv N q)

/-- Block-diagonal matrix `Φ = diag(Φ_1, ..., Φ_N)`. -/
def StateFeedbackParams.blockPhi {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} (P : StateFeedbackParams sys) :
    Matrix (Σ i, Fin (p i)) (Fin N × Fin q) ℝ :=
  (Matrix.blockDiagonal' P.Phi).submatrix id (prodSigmaEquiv N q)

/-- Block-diagonal matrix `Ψ = diag(Ψ_1, ..., Ψ_N)`. -/
def StateFeedbackParams.blockPsi {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} (P : StateFeedbackParams sys) :
    Matrix (Σ i, Fin (n i)) (Fin N × Fin q) ℝ :=
  (Matrix.blockDiagonal' P.Psi).submatrix id (prodSigmaEquiv N q)

/-- Admissible observer-based output-feedback controller parameters: state-feedback parameters
plus observer gain matrices `H_i` such that `A_i - H_i C_i` is Hurwitz stable. -/
structure OutputFeedbackParams {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) extends StateFeedbackParams sys where
  /-- Observer injection gain $H_i \in \mathbb{R}^{n_i \times q}$. -/
  H : ∀ i : Fin N, Matrix (Fin (n i)) (Fin q) ℝ
  /-- Each observer error matrix `A_i - H_i C_i` is Hurwitz stable. -/
  hurwitz_H : ∀ i : Fin N, (sys.A i - H i * sys.C i).IsHurwitzStable

/-- Block-diagonal observer gain `H = diag(H_1, ..., H_N)`. -/
def OutputFeedbackParams.blockH {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} (P : OutputFeedbackParams sys) :
    Matrix (Σ i, Fin (n i)) (Fin N × Fin q) ℝ :=
  (Matrix.blockDiagonal' P.H).submatrix id (prodSigmaEquiv N q)

end StandingAssumptions

section ClosedLoopSystems

/-- Intermediate controller signal $\omega_i(t)$ in `(6b)` and `(29)` on `t ≥ 0`:
$\omega_i(t) = -\frac{\nabla f_i(y_i)}{z_i^i(t)} -
\gamma_1 \sum_j a_{ij}(y_i - y_j) - \gamma_2 v_i$. -/
noncomputable def omegaTerm {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ) (γ₁ γ₂ : ℝ)
    (x : ∀ i : Fin N, Fin (n i) → ℝ) (v : Fin N → Fin q → ℝ)
    (z : Fin N → Fin N → ℝ) (i : Fin N) : Fin q → ℝ :=
  let y : Fin N → Fin q → ℝ := fun j ↦ sys.C j *ᵥ x j;
  -((z i i)⁻¹ • (gradient (f i) (WithLp.toLp 2 (y i))).ofLp) -
    γ₁ • (∑ j : Fin N, A i j • (y i - y j)) - γ₂ • v i

theorem omegaTerm_def {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ) (γ₁ γ₂ : ℝ)
    (x : ∀ i, Fin (n i) → ℝ) (v : Fin N → Fin q → ℝ) (z : Fin N → Fin N → ℝ) (i : Fin N) :
    omegaTerm sys A f γ₁ γ₂ x v z i =
      let y : Fin N → Fin q → ℝ := fun j ↦ sys.C j *ᵥ x j;
      -((z i i)⁻¹ • (gradient (f i) (WithLp.toLp 2 (y i))).ofLp) -
        γ₁ • (∑ j : Fin N, A i j • (y i - y j)) - γ₂ • v i := by
  rfl

/-- Trajectory predicate on `[0, ∞)` for the distributed state-feedback closed-loop system `(2)+(6)`
with initial conditions `z_i^i(0) = 1`, `z_i^j(0) = 0 (j ≠ i)`, and `v_i(0) = 0`. -/
structure IsStateFeedbackSol {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ) (P : StateFeedbackParams sys)
    (x : ℝ → ∀ i : Fin N, Fin (n i) → ℝ)
    (ρ v : ℝ → Fin N → Fin q → ℝ)
    (z : ℝ → Fin N → Fin N → ℝ) : Prop where
  /-- States `x` are continuous on `[0, ∞)`. -/
  x_cont : ContinuousOn (fun t ↦ stackVec (x t)) (Set.Ici 0)
  /-- Auxiliary variables `ρ` are continuous on `[0, ∞)`. -/
  rho_cont : ContinuousOn ρ (Set.Ici 0)
  /-- Integral variables `v` are continuous on `[0, ∞)`. -/
  v_cont : ContinuousOn v (Set.Ici 0)
  /-- Left-eigenvector estimates `z` are continuous on `[0, ∞)`. -/
  z_cont : ContinuousOn z (Set.Ici 0)
  /-- Initial condition $v_i(0) = 0$. -/
  v_init : ∀ i : Fin N, v 0 i = 0
  /-- Initial condition $z_i(0) = e_i$ ($z_i^i(0) = 1$, $z_i^j(0) = 0$ for $j \neq i$). -/
  z_init : ∀ i j : Fin N, z 0 i j = if i = j then 1 else 0
  /-- Diagonal estimator entries remain strictly positive (`z_i^i(t) ≠ 0`). -/
  z_diag_pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N, 0 < z t i i
  /-- Plant dynamics `(2)` under state-feedback control law `(6a)` on `[0, ∞)`. -/
  x_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
    HasDerivWithinAt (fun s ↦ x s i)
      (sys.A i *ᵥ x t i + sys.B i *ᵥ
        (-(P.K i *ᵥ x t i) +
          P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (z t) i -
          (P.Phi i - P.K i * P.Psi i) *ᵥ ρ t i))
      (Set.Ici 0) t
  /-- Equation `(6b)` for `ρ̇_i` on `[0, ∞)`. -/
  rho_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
    HasDerivWithinAt (fun s ↦ ρ s i)
      (omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (z t) i) (Set.Ici 0) t
  /-- Equation `(6c)` for `v̇_i` on `[0, ∞)`. -/
  v_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
    HasDerivWithinAt (fun s ↦ v s i)
      (P.γ₁ • ∑ j : Fin N, A i j • (sys.C i *ᵥ x t i - sys.C j *ᵥ x t j))
      (Set.Ici 0) t
  /-- Equation `(6d)` for `ż_i` on `[0, ∞)`. -/
  z_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
    HasDerivWithinAt (fun s ↦ z s i)
      (-∑ j : Fin N, A i j • (z t i - z t j)) (Set.Ici 0) t

/-- Trajectory predicate on `[0, ∞)` for the distributed observer-based output-feedback
closed-loop system `(2)+(29)` with initial conditions `z_i(0) = e_i` and `v_i(0) = 0`. -/
structure IsOutputFeedbackSol {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ) (P : OutputFeedbackParams sys)
    (x xHat : ℝ → ∀ i : Fin N, Fin (n i) → ℝ)
    (ρ v : ℝ → Fin N → Fin q → ℝ)
    (z : ℝ → Fin N → Fin N → ℝ) : Prop where
  /-- Plant states `x` are continuous on `[0, ∞)`. -/
  x_cont : ContinuousOn (fun t ↦ stackVec (x t)) (Set.Ici 0)
  /-- Observer estimates `x̂` are continuous on `[0, ∞)`. -/
  xHat_cont : ContinuousOn (fun t ↦ stackVec (xHat t)) (Set.Ici 0)
  /-- Auxiliary variables `ρ` are continuous on `[0, ∞)`. -/
  rho_cont : ContinuousOn ρ (Set.Ici 0)
  /-- Integral variables `v` are continuous on `[0, ∞)`. -/
  v_cont : ContinuousOn v (Set.Ici 0)
  /-- Left-eigenvector estimates `z` are continuous on `[0, ∞)`. -/
  z_cont : ContinuousOn z (Set.Ici 0)
  /-- Initial condition $v_i(0) = 0$. -/
  v_init : ∀ i : Fin N, v 0 i = 0
  /-- Initial condition $z_i(0) = e_i$. -/
  z_init : ∀ i j : Fin N, z 0 i j = if i = j then 1 else 0
  /-- Diagonal estimator entries remain strictly positive (`z_i^i(t) ≠ 0`). -/
  z_diag_pos : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N, 0 < z t i i
  /-- Plant dynamics `(2)` under output-feedback control law `(29)` on `[0, ∞)`. -/
  x_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
    HasDerivWithinAt (fun s ↦ x s i)
      (sys.A i *ᵥ x t i + sys.B i *ᵥ
        (-(P.K i *ᵥ xHat t i) +
          P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (z t) i -
          (P.Phi i - P.K i * P.Psi i) *ᵥ ρ t i))
      (Set.Ici 0) t
  /-- Observer dynamics in `(29)` on `[0, ∞)`. -/
  xHat_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
    HasDerivWithinAt (fun s ↦ xHat s i)
      (sys.A i *ᵥ xHat t i +
        sys.B i *ᵥ
          (-(P.K i *ᵥ xHat t i) +
            P.Ups i *ᵥ omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (z t) i -
            (P.Phi i - P.K i * P.Psi i) *ᵥ ρ t i) +
        P.H i *ᵥ (sys.C i *ᵥ x t i - sys.C i *ᵥ xHat t i))
      (Set.Ici 0) t
  /-- Controller equation for `ρ̇_i` in `(29)` on `[0, ∞)`. -/
  rho_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
    HasDerivWithinAt (fun s ↦ ρ s i)
      (omegaTerm sys A f P.γ₁ P.γ₂ (x t) (v t) (z t) i) (Set.Ici 0) t
  /-- Controller equation for `v̇_i` in `(29)` on `[0, ∞)`. -/
  v_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
    HasDerivWithinAt (fun s ↦ v s i)
      (P.γ₁ • ∑ j : Fin N, A i j • (sys.C i *ᵥ x t i - sys.C j *ᵥ x t j))
      (Set.Ici 0) t
  /-- Estimator equation for `ż_i` in `(29)` on `[0, ∞)`. -/
  z_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
    HasDerivWithinAt (fun s ↦ z s i)
      (-∑ j : Fin N, A i j • (z t i - z t j)) (Set.Ici 0) t

end ClosedLoopSystems

end Papers.arxiv_2111_08471
