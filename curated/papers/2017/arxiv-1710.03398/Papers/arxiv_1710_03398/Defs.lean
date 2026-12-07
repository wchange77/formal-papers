module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji-Lie Zhang, Xiang Chen, Guoxiang Gu,
   "State Consensus for Discrete-time Multi-agent Systems over Time-varying Graphs",
   arXiv:1710.03398 (v2), https://arxiv.org/abs/1710.03398. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for Discrete-Time Multi-Agent Consensus over Time-Varying Graphs

Canonical definitions and structural predicates for linear shift-invariant discrete-time
homogeneous multi-agent systems (MASs) over directed time-varying graphs on canonical `Matrix`
carriers over $\mathbb{R}$ and $\mathbb{C}$:

1. **Frequency-domain quantities**: Mahler measure `mahlerMeasure`, maximum singular value
   `maxSingularValue`, rational transfer matrix `transferMatrix`, $\mathcal{H}_\infty$ norm
   `hinfNorm`, positive-real predicate `IsPositiveRealShifted`, and bounded-real predicates
   `IsBoundedRealBy` and `IsStrictlyBoundedRealBy`.
2. **Multi-agent dynamics, digraph Laplacians, and state consensus**: agent trajectories
   `agentTrajectory`, digraph Laplacian `digraphLaplacian` and `IsDigraphLaplacian`, distributed
   state-feedback consensus protocol `consensusControl`, Kronecker closed-loop matrix and
   trajectory `masClosedLoopMatrix` and `masClosedLoopTrajectory`, state consensus
   `AchievesStateConsensus` and `AchievesGlobalStateConsensus`, average Laplacian `avgLaplacian`,
   uniform connectedness `IsUniformlyConnected`, and standing hypotheses `AssumptionA` and
   `AssumptionL`.
3. **Orthogonal dimension reduction and uniform observability**: orthogonal consensus frame
   `OrthogonalConsensusFrame`, reduced Laplacian `reducedLaplacian`, cross-coupling term
   `crossLaplacian`, lifted reduced system operators `reducedA`, `reducedB`, `reducedF`,
   `reducedLaplacianM`, `reducedDeltaM`, `reducedClosedLoopMatrix`, reduced trajectories
   `reducedTrajectory` and `meanTrajectory`, asymptotic stability `IsReducedAsympStable`,
   time-varying observability Gramian `obsGramian`, weak uniform observability
   `IsWeaklyUniformlyObservable`, strong uniform observability `IsStronglyUniformlyObservable`,
   and algebraic Riccati equation predicates `IsAreSolution` and `areFeedbackGain`.

## Main declarations

- `Papers.arxiv_1710_03398.mahlerMeasure`, `Papers.arxiv_1710_03398.maxSingularValue`,
  `Papers.arxiv_1710_03398.transferMatrix`, `Papers.arxiv_1710_03398.hinfNorm`,
  `Papers.arxiv_1710_03398.IsPositiveRealShifted`,
  `Papers.arxiv_1710_03398.IsBoundedRealBy`,
  `Papers.arxiv_1710_03398.IsStrictlyBoundedRealBy`.
- `Papers.arxiv_1710_03398.agentTrajectory`, `Papers.arxiv_1710_03398.digraphLaplacian`,
  `Papers.arxiv_1710_03398.IsDigraphLaplacian`, `Papers.arxiv_1710_03398.consensusControl`,
  `Papers.arxiv_1710_03398.masClosedLoopMatrix`,
  `Papers.arxiv_1710_03398.masClosedLoopTrajectory`,
  `Papers.arxiv_1710_03398.AchievesStateConsensus`,
  `Papers.arxiv_1710_03398.AchievesGlobalStateConsensus`,
  `Papers.arxiv_1710_03398.avgLaplacian`, `Papers.arxiv_1710_03398.IsUniformlyConnected`,
  `Papers.arxiv_1710_03398.AssumptionA`, `Papers.arxiv_1710_03398.AssumptionL`.
- `Papers.arxiv_1710_03398.OrthogonalConsensusFrame`,
  `Papers.arxiv_1710_03398.reducedLaplacian`, `Papers.arxiv_1710_03398.crossLaplacian`,
  `Papers.arxiv_1710_03398.reducedClosedLoopMatrix`,
  `Papers.arxiv_1710_03398.reducedTrajectory`, `Papers.arxiv_1710_03398.meanTrajectory`,
  `Papers.arxiv_1710_03398.IsReducedAsympStable`, `Papers.arxiv_1710_03398.obsGramian`,
  `Papers.arxiv_1710_03398.IsWeaklyUniformlyObservable`,
  `Papers.arxiv_1710_03398.IsStronglyUniformlyObservable`,
  `Papers.arxiv_1710_03398.IsAreSolution`, `Papers.arxiv_1710_03398.areFeedbackGain`.

## Source correspondence

Compiled source `Discrete2017_draft_one_colume.tex` (`arXiv:1710.03398v2`):
- Eqs. (1) and (2) (Section I): `mahlerMeasure`, `maxSingularValue`, `transferMatrix`, `hinfNorm`.
- Eqs. (3)–(7), Definition 1, Assumption (A), and Assumption (L) (Eq. (8)) (Section II):
  `agentTrajectory`, `consensusControl`, `digraphLaplacian`, `IsDigraphLaplacian`,
  `masClosedLoopMatrix`, `masClosedLoopTrajectory`, `AchievesStateConsensus`,
  `AchievesGlobalStateConsensus`, `avgLaplacian`, `IsUniformlyConnected`, `AssumptionA`,
  `AssumptionL`.
- Remark 1 (Eq. (9)), Eqs. (10a)–(10b), Remark 2 (Eq. (11)), Eqs. (14)–(16), and Definition 2
  (Eq. (12)) (Sections II–III): `OrthogonalConsensusFrame`, `reducedLaplacian`, `crossLaplacian`,
  `reducedA`, `reducedB`, `reducedF`, `reducedLaplacianM`, `reducedDeltaM`,
  `reducedClosedLoopMatrix`, `reducedTrajectory`, `meanTrajectory`, `IsReducedAsympStable`,
  `obsGramian`, `IsWeaklyUniformlyObservable`.
- Definition $2'$ (Eq. (21)) and Eqs. (22)–(23) (Section IV):
  `IsStronglyUniformlyObservable`, `IsAreSolution`, `areFeedbackGain`.
-/

public section

open Filter Matrix
open scoped Topology Kronecker ComplexOrder

namespace Papers.arxiv_1710_03398

/-! ### 1. Frequency-domain norms, Mahler measure, and positive/bounded real predicates -/

section FrequencyDomain

/-- The Mahler measure $M(A) = \prod_{i=1}^n \max\{1, |\lambda_i(A)|\}$ of a real
square matrix $A$, defined as the product over the complex roots of `A.charpoly` counted with
multiplicity. -/
@[expose] noncomputable def mahlerMeasure {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) : ℝ :=
  ((A.charpoly.map (algebraMap ℝ ℂ)).roots.map fun z : ℂ ↦ max 1 ‖z‖).prod

/-- Definitional formula for `mahlerMeasure`. -/
theorem mahlerMeasure_def {S : Type*} [Fintype S] [DecidableEq S] (A : Matrix S S ℝ) :
    mahlerMeasure A =
      ((A.charpoly.map (algebraMap ℝ ℂ)).roots.map fun z : ℂ ↦ max 1 ‖z‖).prod := rfl

/-- The Mahler measure of any real square matrix satisfies $M(A) \ge 1$. -/
theorem one_le_mahlerMeasure {S : Type*} [Fintype S] [DecidableEq S] (A : Matrix S S ℝ) :
    1 ≤ mahlerMeasure A := by
  rw [mahlerMeasure_def]
  exact Multiset.one_le_prod fun r hr ↦ by
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hr
    exact le_max_left 1 ‖z‖

/-- Maximum singular value $\overline{\sigma}(M)$ of a complex matrix $M$, realized as the
Euclidean operator norm of `M.toEuclideanLin`. -/
@[expose] noncomputable def maxSingularValue {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (M : Matrix p q ℂ) : ℝ :=
  ‖M.toEuclideanLin.toContinuousLinearMap‖

/-- Definitional formula for `maxSingularValue`. -/
theorem maxSingularValue_def {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (M : Matrix p q ℂ) :
    maxSingularValue M = ‖M.toEuclideanLin.toContinuousLinearMap‖ := rfl

/-- Maximum singular value is nonnegative. -/
theorem maxSingularValue_nonneg {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (M : Matrix p q ℂ) :
    0 ≤ maxSingularValue M :=
  norm_nonneg _

/-- Discrete-time rational transfer matrix $T(z) = C (z I - A)^{-1} B$ evaluated at
$z \in \mathbb{C}$ for a real state-space realization $(A, B, C)$. -/
@[expose] noncomputable def transferMatrix {S U Y : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (C : Matrix Y S ℝ) (z : ℂ) : Matrix Y U ℂ :=
  (C.map Complex.ofRealHom) * (z • (1 : Matrix S S ℂ) - A.map Complex.ofRealHom)⁻¹ *
    (B.map Complex.ofRealHom)

/-- Definitional formula for `transferMatrix`. -/
theorem transferMatrix_def {S U Y : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (C : Matrix Y S ℝ) (z : ℂ) :
    transferMatrix A B C z =
      (C.map Complex.ofRealHom) * (z • (1 : Matrix S S ℂ) - A.map Complex.ofRealHom)⁻¹ *
        (B.map Complex.ofRealHom) := rfl

/-- The $\mathcal{H}_\infty$ norm (Section I)
$\|T\|_{\mathcal{H}_\infty} = \sup_{|z| > 1} \overline{\sigma}(T(z))$
of the rational transfer matrix $T(z) = C(zI - A)^{-1}B$. -/
@[expose] noncomputable def hinfNorm {S U Y : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype Y]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (C : Matrix Y S ℝ) : ℝ :=
  sSup { r : ℝ | ∃ z : ℂ, 1 < ‖z‖ ∧ r = maxSingularValue (transferMatrix A B C z) }

/-- Definitional formula for `hinfNorm`. -/
theorem hinfNorm_def {S U Y : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype Y]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (C : Matrix Y S ℝ) :
    hinfNorm A B C =
      sSup { r : ℝ | ∃ z : ℂ, 1 < ‖z‖ ∧ r = maxSingularValue (transferMatrix A B C z) } := rfl

/-- Positive real (PR) property for $G(z) + \frac{1}{2} I$ outside the unit disk: for every
$z \in \mathbb{C}$ with $|z| \ge 1$ and $z \notin \mathrm{spec}(A)$, the Hermitian part
$[G(z) + \frac{1}{2} I]^* + [G(z) + \frac{1}{2} I]$ is positive semidefinite. -/
@[expose] def IsPositiveRealShifted {S U : Type*} [Fintype S] [DecidableEq S] [DecidableEq U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) : Prop :=
  ∀ z : ℂ, 1 ≤ ‖z‖ → z ∉ spectrum ℂ (A.map Complex.ofRealHom) →
    let H : Matrix U U ℂ := transferMatrix A B F z + ((1 / 2 : ℂ) • (1 : Matrix U U ℂ))
    (Hᴴ + H).PosSemidef

/-- Definitional unfolding of `IsPositiveRealShifted`. -/
theorem isPositiveRealShifted_def {S U : Type*} [Fintype S] [DecidableEq S] [DecidableEq U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) :
    IsPositiveRealShifted A B F =
      ∀ z : ℂ, 1 ≤ ‖z‖ → z ∉ spectrum ℂ (A.map Complex.ofRealHom) →
        let H : Matrix U U ℂ := transferMatrix A B F z + ((1 / 2 : ℂ) • (1 : Matrix U U ℂ))
        (Hᴴ + H).PosSemidef := rfl

/-- Bounded real property with gain bound $\gamma > 0$: $A$ is Schur stable and
$T(z)^* T(z) \le \gamma^2 I$ (i.e. $\gamma^2 I - T(z)^* T(z) \ge 0$) for all $|z| \ge 1$. -/
@[expose] def IsBoundedRealBy {S U Y : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq U] [Fintype Y]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (C : Matrix Y S ℝ) (γ : ℝ) : Prop :=
  A.IsSchurStable ∧ 0 < γ ∧
    ∀ z : ℂ, 1 ≤ ‖z‖ →
      (((γ ^ 2 : ℂ) • (1 : Matrix U U ℂ)) -
        (transferMatrix A B C z)ᴴ * transferMatrix A B C z).PosSemidef

/-- Definitional unfolding of `IsBoundedRealBy`. -/
theorem isBoundedRealBy_def {S U Y : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq U] [Fintype Y]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (C : Matrix Y S ℝ) (γ : ℝ) :
    IsBoundedRealBy A B C γ =
      (A.IsSchurStable ∧ 0 < γ ∧
        ∀ z : ℂ, 1 ≤ ‖z‖ →
          (((γ ^ 2 : ℂ) • (1 : Matrix U U ℂ)) -
            (transferMatrix A B C z)ᴴ * transferMatrix A B C z).PosSemidef) := rfl

/-- Strict bounded real property $\|T\|_{\mathcal{H}_\infty} < \gamma$: $A$ is Schur stable,
$\gamma > 0$, and there exists $\eta > 0$ such that $(\gamma^2 - \eta) I - T(z)^* T(z) \ge 0$
for all $|z| \ge 1$. -/
@[expose] def IsStrictlyBoundedRealBy {S U Y : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq U] [Fintype Y]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (C : Matrix Y S ℝ) (γ : ℝ) : Prop :=
  A.IsSchurStable ∧ 0 < γ ∧
    ∃ η : ℝ, 0 < η ∧
      ∀ z : ℂ, 1 ≤ ‖z‖ →
        ((((γ ^ 2 - η : ℝ) : ℂ) • (1 : Matrix U U ℂ)) -
          (transferMatrix A B C z)ᴴ * transferMatrix A B C z).PosSemidef

/-- Definitional unfolding of `IsStrictlyBoundedRealBy`. -/
theorem isStrictlyBoundedRealBy_def {S U Y : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq U] [Fintype Y]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (C : Matrix Y S ℝ) (γ : ℝ) :
    IsStrictlyBoundedRealBy A B C γ =
      (A.IsSchurStable ∧ 0 < γ ∧
        ∃ η : ℝ, 0 < η ∧
          ∀ z : ℂ, 1 ≤ ‖z‖ →
            ((((γ ^ 2 - η : ℝ) : ℂ) • (1 : Matrix U U ℂ)) -
              (transferMatrix A B C z)ᴴ * transferMatrix A B C z).PosSemidef) := rfl

end FrequencyDomain

/-! ### 2. Multi-agent dynamics, digraph Laplacians, consensus, and standing assumptions -/

section MultiAgentSystem

/-- Node-level trajectory (Eq. (1)) $x_i(k)$ of $N$ homogeneous discrete-time agents
$x_i(k + 1) = A x_i(k) + B u_i(k)$ starting from $x_i(0) = x_{i0}$. -/
@[expose] def agentTrajectory {V S U : Type*} [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (x₀ : V → S → ℝ) (u : ℕ → V → U → ℝ) :
    ℕ → V → S → ℝ :=
  fun k i ↦ Matrix.controlTrajectory A B (x₀ i) (fun t ↦ u t i) k

/-- Definitional formula for `agentTrajectory`. -/
theorem agentTrajectory_def {V S U : Type*} [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (x₀ : V → S → ℝ) (u : ℕ → V → U → ℝ) :
    agentTrajectory A B x₀ u =
      fun k i ↦ Matrix.controlTrajectory A B (x₀ i) (fun t ↦ u t i) k := rfl

@[simp, grind =]
lemma agentTrajectory_zero {V S U : Type*} [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (x₀ : V → S → ℝ) (u : ℕ → V → U → ℝ) (i : V) :
    agentTrajectory A B x₀ u 0 i = x₀ i := rfl

@[simp, grind =]
lemma agentTrajectory_succ {V S U : Type*} [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (x₀ : V → S → ℝ) (u : ℕ → V → U → ℝ)
    (k : ℕ) (i : V) :
    agentTrajectory A B x₀ u (k + 1) i =
      A *ᵥ agentTrajectory A B x₀ u k i + B *ᵥ u k i := rfl

/-- Graph Laplacian matrix $\mathcal{L}$ associated with edge weights $a_{i,j}$
($a_{i,j}$ is the weight from node $j$ to node $i$): $(\mathcal{L})_{i,i} = \sum_r a_{i,r}$ and
$(\mathcal{L})_{i,j} = -a_{i,j}$ for $i \neq j$. -/
@[expose] def digraphLaplacian {V : Type*} [Fintype V] [DecidableEq V] (a : V → V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ r : V, a i r else -a i j

/-- Definitional formula for `digraphLaplacian`. -/
theorem digraphLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (a : V → V → ℝ) :
    digraphLaplacian a = Matrix.of fun i j ↦ if i = j then ∑ r : V, a i r else -a i j := rfl

@[simp, grind =]
lemma digraphLaplacian_apply {V : Type*} [Fintype V] [DecidableEq V] (a : V → V → ℝ) (i j : V) :
    digraphLaplacian a i j = if i = j then ∑ r : V, a i r else -a i j := rfl

/-- A matrix $L \in \mathbb{R}^{V \times V}$ is a valid weighted digraph Laplacian if
$L = \mathcal{L}(a)$ for nonnegative edge weights $a_{i,j} \ge 0$ with zero self-loops
$a_{i,i} = 0$. -/
@[expose] def IsDigraphLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) : Prop :=
  ∃ a : V → V → ℝ, (∀ i j, 0 ≤ a i j) ∧ (∀ i, a i i = 0) ∧ L = digraphLaplacian a

/-- Definitional unfolding of `IsDigraphLaplacian`. -/
theorem isDigraphLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (L : Matrix V V ℝ) :
    IsDigraphLaplacian L =
      ∃ a : V → V → ℝ, (∀ i j, 0 ≤ a i j) ∧ (∀ i, a i i = 0) ∧ L = digraphLaplacian a := rfl

/-- Distributed state-feedback consensus protocol (Eq. (2))
$u_i(k) = -\mu F \sum_{j=1}^N a_{i,j}(k) [x_i(k) - x_j(k)]$. -/
@[expose] def consensusControl {V S U : Type*} [Fintype V] [Fintype S]
    (μ : ℝ) (F : Matrix U S ℝ) (a : ℕ → V → V → ℝ) (x : ℕ → V → S → ℝ) (k : ℕ) (i : V) :
    U → ℝ :=
  (-μ) • (F *ᵥ ∑ j : V, a k i j • (x k i - x k j))

/-- Definitional formula for `consensusControl`. -/
theorem consensusControl_def {V S U : Type*} [Fintype V] [Fintype S]
    (μ : ℝ) (F : Matrix U S ℝ) (a : ℕ → V → V → ℝ) (x : ℕ → V → S → ℝ) (k : ℕ) (i : V) :
    consensusControl μ F a x k i =
      (-μ) • (F *ᵥ ∑ j : V, a k i j • (x k i - x k j)) := rfl

/-- Global closed-loop transition matrix (Section II)
$I_N \otimes A - \mu \mathcal{L}(k) \otimes (B F)$. -/
@[expose] def masClosedLoopMatrix {V S U : Type*} [DecidableEq V] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ) (Lk : Matrix V V ℝ) :
    Matrix (V × S) (V × S) ℝ :=
  (1 : Matrix V V ℝ) ⊗ₖ A - μ • (Lk ⊗ₖ (B * F))

/-- Definitional formula for `masClosedLoopMatrix`. -/
theorem masClosedLoopMatrix_def {V S U : Type*} [DecidableEq V] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ) (Lk : Matrix V V ℝ) :
    masClosedLoopMatrix A B F μ Lk = (1 : Matrix V V ℝ) ⊗ₖ A - μ • (Lk ⊗ₖ (B * F)) := rfl

/-- Global closed-loop state trajectory (Section II)
$x(k + 1) = [I_N \otimes A - \mu \mathcal{L}(k) \otimes (BF)] x(k)$
from initial stacked state $x_0 \in \mathbb{R}^{V \times S}$. -/
@[expose] def masClosedLoopTrajectory {V S U : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (L : ℕ → Matrix V V ℝ) (x₀ : V × S → ℝ) : ℕ → V × S → ℝ
  | 0 => x₀
  | k + 1 => masClosedLoopMatrix A B F μ (L k) *ᵥ
      masClosedLoopTrajectory A B F μ L x₀ k

/-- Definitional recursion for `masClosedLoopTrajectory`. -/
theorem masClosedLoopTrajectory_def {V S U : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (L : ℕ → Matrix V V ℝ) (x₀ : V × S → ℝ) :
    masClosedLoopTrajectory A B F μ L x₀ =
      Nat.rec x₀ (fun k xk ↦ masClosedLoopMatrix A B F μ (L k) *ᵥ xk) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp only [masClosedLoopTrajectory, ih]

@[simp, grind =]
lemma masClosedLoopTrajectory_zero {V S U : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (L : ℕ → Matrix V V ℝ) (x₀ : V × S → ℝ) :
    masClosedLoopTrajectory A B F μ L x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma masClosedLoopTrajectory_succ {V S U : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (L : ℕ → Matrix V V ℝ) (x₀ : V × S → ℝ) (k : ℕ) :
    masClosedLoopTrajectory A B F μ L x₀ (k + 1) =
      masClosedLoopMatrix A B F μ (L k) *ᵥ masClosedLoopTrajectory A B F μ L x₀ k := rfl

/-- Asymptotic state consensus (Eq. (3)) for a multi-agent trajectory:
$\lim_{k \to \infty} [x_i(k) - x_j(k)] = 0$ for all agent pairs $i, j \in V$. -/
@[expose] def AchievesStateConsensus {V S : Type*} (x : ℕ → V → S → ℝ) : Prop :=
  ∀ i j : V, Tendsto (fun k ↦ x k i - x k j) atTop (𝓝 0)

/-- Definitional unfolding of `AchievesStateConsensus`. -/
theorem achievesStateConsensus_def {V S : Type*} (x : ℕ → V → S → ℝ) :
    AchievesStateConsensus x = ∀ i j : V, Tendsto (fun k ↦ x k i - x k j) atTop (𝓝 0) := rfl

/-- Global state consensus for the closed-loop MAS across all initial conditions $x_0$. -/
@[expose] def AchievesGlobalStateConsensus {V S U : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (L : ℕ → Matrix V V ℝ) : Prop :=
  ∀ x₀ : V × S → ℝ,
    AchievesStateConsensus (fun k i s ↦ masClosedLoopTrajectory A B F μ L x₀ k (i, s))

/-- Definitional unfolding of `AchievesGlobalStateConsensus`. -/
theorem achievesGlobalStateConsensus_def {V S U : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (L : ℕ → Matrix V V ℝ) :
    AchievesGlobalStateConsensus A B F μ L =
      ∀ x₀ : V × S → ℝ,
        AchievesStateConsensus (fun k i s ↦ masClosedLoopTrajectory A B F μ L x₀ k (i, s)) := rfl

/-- Average Laplacian matrix (Eq. (4))
$\overline{\mathcal{L}}_{T_c}(k) = \frac{1}{T_c} \sum_{i=0}^{T_c-1} \mathcal{L}(k+i)$
over window $[k, k + T_c)$. -/
@[expose] noncomputable def avgLaplacian {V : Type*} (L : ℕ → Matrix V V ℝ) (Tc k : ℕ) :
    Matrix V V ℝ :=
  ((Tc : ℝ)⁻¹) • ∑ i ∈ Finset.range Tc, L (k + i)

/-- Definitional formula for `avgLaplacian`. -/
theorem avgLaplacian_def {V : Type*} (L : ℕ → Matrix V V ℝ) (Tc k : ℕ) :
    avgLaplacian L Tc k = ((Tc : ℝ)⁻¹) • ∑ i ∈ Finset.range Tc, L (k + i) := rfl

/-- **Definition 1** (Section II): uniform connectedness of a time-varying digraph sequence.
There exists an integer $T_c > 0$ such that for every $k \ge 0$, the average Laplacian
$\overline{\mathcal{L}}_{T_c}(k)$ has trivial kernel on the zero-sum subspace $\mathbf{1}_V^\perp$
(equivalently $|\lambda_2(\overline{\mathcal{L}}_{T_c}(k))| > 0$). -/
@[expose] def IsUniformlyConnected {V : Type*} [Fintype V] (L : ℕ → Matrix V V ℝ) : Prop :=
  ∃ Tc : ℕ, 0 < Tc ∧ ∀ k : ℕ, ∀ w : V → ℝ,
    (∑ i : V, w i = 0) → avgLaplacian L Tc k *ᵥ w = 0 → w = 0

/-- Definitional unfolding of `IsUniformlyConnected`. -/
theorem isUniformlyConnected_def {V : Type*} [Fintype V] (L : ℕ → Matrix V V ℝ) :
    IsUniformlyConnected L =
      ∃ Tc : ℕ, 0 < Tc ∧ ∀ k : ℕ, ∀ w : V → ℝ,
        (∑ i : V, w i = 0) → avgLaplacian L Tc k *ᵥ w = 0 → w = 0 := rfl

/-- Standing **Assumption (A)**: every eigenvalue of $A$ lies on the unit circle ($|\lambda| = 1$)
and the pair $(A, B)$ is reachable (`Matrix.IsControllable A B`). -/
@[expose] def AssumptionA {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) : Prop :=
  (∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ = 1) ∧ Matrix.IsControllable A B

/-- Definitional unfolding of `AssumptionA`. -/
theorem assumptionA_def {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) :
    AssumptionA A B =
      ((∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ = 1) ∧ Matrix.IsControllable A B) := rfl

/-- Standing **Assumption (L)** (Section II): each $\mathcal{L}(k)$ is a weighted digraph
Laplacian, $0 < \mu < \overline{\mu}$, and $\mathcal{L}(k) + \mathcal{L}(k)^\top \ge
\overline{\mu} \mathcal{L}(k)^\top \mathcal{L}(k)$ for all $k \ge 0$. -/
@[expose] def AssumptionL {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ → Matrix V V ℝ) (μ μBar : ℝ) : Prop :=
  0 < μ ∧ μ < μBar ∧ (∀ k : ℕ, IsDigraphLaplacian (L k)) ∧
    (∀ k : ℕ, (L k + (L k)ᵀ - μBar • ((L k)ᵀ * L k)).PosSemidef)

/-- Definitional unfolding of `AssumptionL`. -/
theorem assumptionL_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℕ → Matrix V V ℝ) (μ μBar : ℝ) :
    AssumptionL L μ μBar =
      (0 < μ ∧ μ < μBar ∧ (∀ k : ℕ, IsDigraphLaplacian (L k)) ∧
        (∀ k : ℕ, (L k + (L k)ᵀ - μBar • ((L k)ᵀ * L k)).PosSemidef)) := rfl

end MultiAgentSystem

/-! ### 3. Orthogonal dimension reduction, observability Gramians, and ARE predicates -/

section ReducedSystemAndObservability

/-- Orthogonal similarity frame $V = [v_1 \;\; \widehat{V}] \in O(N)$ on agent index type `V`
with normalized consensus direction $v_1 = \frac{1}{\sqrt{|V|}} \mathbf{1}_V$ and orthogonal
complement basis $\widehat{V} \in \mathbb{R}^{V \times V_{\mathrm{red}}}$. -/
structure OrthogonalConsensusFrame (V V_red : Type*) [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red] where
  /-- Unit consensus vector $v_1 = \frac{1}{\sqrt{|V|}} \mathbf{1}_V$. -/
  v₁ : V → ℝ
  /-- Orthonormal basis matrix $\widehat{V}$ of $\mathbf{1}_V^\perp$. -/
  vHat : Matrix V V_red ℝ
  /-- Entrywise formula for $v_1$. -/
  v₁_eq : v₁ = fun _ ↦ (Real.sqrt (Fintype.card V : ℝ))⁻¹
  /-- Unit norm $v_1^\top v_1 = 1$. -/
  dotProduct_v₁_self : v₁ ⬝ᵥ v₁ = 1
  /-- Orthogonality $\widehat{V}^\top v_1 = 0$. -/
  transpose_vHat_mulVec_v₁ : vHatᵀ *ᵥ v₁ = 0
  /-- Orthonormality $\widehat{V}^\top \widehat{V} = I_{N-1}$. -/
  transpose_vHat_mul_vHat : vHatᵀ * vHat = 1
  /-- Completeness $v_1 v_1^\top + \widehat{V} \widehat{V}^\top = I_N$. -/
  outer_add_outer_eq_one :
    Matrix.replicateCol (Fin 1) v₁ * (Matrix.replicateCol (Fin 1) v₁)ᵀ + vHat * vHatᵀ = 1

/-- Dimension-reduced Laplacian matrix
$\widehat{\mathcal{L}}(k) = \widehat{V}^\top \mathcal{L}(k) \widehat{V}$. -/
@[expose] def reducedLaplacian {V V_red : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red]
    (frame : OrthogonalConsensusFrame V V_red) (Lk : Matrix V V ℝ) :
    Matrix V_red V_red ℝ :=
  frame.vHatᵀ * Lk * frame.vHat

/-- Definitional formula for `reducedLaplacian`. -/
theorem reducedLaplacian_def {V V_red : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red]
    (frame : OrthogonalConsensusFrame V V_red) (Lk : Matrix V V ℝ) :
    reducedLaplacian frame Lk = frame.vHatᵀ * Lk * frame.vHat := rfl

/-- Cross-coupling row vector $\ell(k) = v_1^\top \mathcal{L}(k) \widehat{V}$. -/
@[expose] def crossLaplacian {V V_red : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red]
    (frame : OrthogonalConsensusFrame V V_red) (Lk : Matrix V V ℝ) :
    Matrix (Fin 1) V_red ℝ :=
  (Matrix.replicateCol (Fin 1) frame.v₁)ᵀ * Lk * frame.vHat

/-- Definitional formula for `crossLaplacian`. -/
theorem crossLaplacian_def {V V_red : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red]
    (frame : OrthogonalConsensusFrame V V_red) (Lk : Matrix V V ℝ) :
    crossLaplacian frame Lk = (Matrix.replicateCol (Fin 1) frame.v₁)ᵀ * Lk * frame.vHat := rfl

/-- Lifted reduced state matrix $\widehat{A} = I_{N-1} \otimes A$. -/
@[expose] def reducedA {V_red S : Type*} [DecidableEq V_red] (A : Matrix S S ℝ) :
    Matrix (V_red × S) (V_red × S) ℝ :=
  (1 : Matrix V_red V_red ℝ) ⊗ₖ A

/-- Definitional formula for `reducedA`. -/
theorem reducedA_def {V_red S : Type*} [DecidableEq V_red] (A : Matrix S S ℝ) :
    reducedA (V_red := V_red) A = (1 : Matrix V_red V_red ℝ) ⊗ₖ A := rfl

/-- Lifted reduced input matrix $\widehat{B} = I_{N-1} \otimes B$. -/
@[expose] def reducedB {V_red S U : Type*} [DecidableEq V_red] (B : Matrix S U ℝ) :
    Matrix (V_red × S) (V_red × U) ℝ :=
  (1 : Matrix V_red V_red ℝ) ⊗ₖ B

/-- Definitional formula for `reducedB`. -/
theorem reducedB_def {V_red S U : Type*} [DecidableEq V_red] (B : Matrix S U ℝ) :
    reducedB (V_red := V_red) B = (1 : Matrix V_red V_red ℝ) ⊗ₖ B := rfl

/-- Lifted reduced feedback matrix $\widehat{F} = I_{N-1} \otimes F$. -/
@[expose] def reducedF {V_red S U : Type*} [DecidableEq V_red] (F : Matrix U S ℝ) :
    Matrix (V_red × U) (V_red × S) ℝ :=
  (1 : Matrix V_red V_red ℝ) ⊗ₖ F

/-- Definitional formula for `reducedF`. -/
theorem reducedF_def {V_red S U : Type*} [DecidableEq V_red] (F : Matrix U S ℝ) :
    reducedF (V_red := V_red) F = (1 : Matrix V_red V_red ℝ) ⊗ₖ F := rfl

/-- Input-lifted reduced Laplacian
$\widehat{\mathcal{L}}_m(k) = \widehat{\mathcal{L}}(k) \otimes I_m$. -/
@[expose] def reducedLaplacianM {V_red U : Type*} [DecidableEq U]
    (LHat_k : Matrix V_red V_red ℝ) :
    Matrix (V_red × U) (V_red × U) ℝ :=
  LHat_k ⊗ₖ (1 : Matrix U U ℝ)

/-- Definitional formula for `reducedLaplacianM`. -/
theorem reducedLaplacianM_def {V_red U : Type*} [DecidableEq U]
    (LHat_k : Matrix V_red V_red ℝ) :
    reducedLaplacianM (U := U) LHat_k = LHat_k ⊗ₖ (1 : Matrix U U ℝ) := rfl

/-- Feedback perturbation operator (Section II)
$\widehat{\Delta}_m(k) = I - \mu \widehat{\mathcal{L}}_m(k)$. -/
@[expose] def reducedDeltaM {V_red U : Type*} [DecidableEq V_red] [DecidableEq U]
    (μ : ℝ) (LHat_k : Matrix V_red V_red ℝ) :
    Matrix (V_red × U) (V_red × U) ℝ :=
  1 - μ • reducedLaplacianM (U := U) LHat_k

/-- Definitional formula for `reducedDeltaM`. -/
theorem reducedDeltaM_def {V_red U : Type*} [DecidableEq V_red] [DecidableEq U]
    (μ : ℝ) (LHat_k : Matrix V_red V_red ℝ) :
    reducedDeltaM (U := U) μ LHat_k = 1 - μ • reducedLaplacianM (U := U) LHat_k := rfl

/-- Reduced closed-loop matrix
$I_{N-1} \otimes A - \mu \widehat{\mathcal{L}}(k) \otimes (BF)$. -/
@[expose] def reducedClosedLoopMatrix {V_red S U : Type*} [DecidableEq V_red] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (LHat_k : Matrix V_red V_red ℝ) :
    Matrix (V_red × S) (V_red × S) ℝ :=
  (1 : Matrix V_red V_red ℝ) ⊗ₖ A - μ • (LHat_k ⊗ₖ (B * F))

/-- Definitional formula for `reducedClosedLoopMatrix`. -/
theorem reducedClosedLoopMatrix_def {V_red S U : Type*} [DecidableEq V_red] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (LHat_k : Matrix V_red V_red ℝ) :
    reducedClosedLoopMatrix A B F μ LHat_k =
      (1 : Matrix V_red V_red ℝ) ⊗ₖ A - μ • (LHat_k ⊗ₖ (B * F)) := rfl

/-- Reduced consensus-error trajectory
$\widehat{x}(k + 1) = [I_{N-1} \otimes A - \mu \widehat{\mathcal{L}}(k) \otimes (BF)]
\widehat{x}(k)$. -/
@[expose] def reducedTrajectory {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (LHat : ℕ → Matrix V_red V_red ℝ) (xHat₀ : V_red × S → ℝ) : ℕ → V_red × S → ℝ
  | 0 => xHat₀
  | k + 1 => reducedClosedLoopMatrix A B F μ (LHat k) *ᵥ
      reducedTrajectory A B F μ LHat xHat₀ k

/-- Definitional recursion for `reducedTrajectory`. -/
theorem reducedTrajectory_def {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (LHat : ℕ → Matrix V_red V_red ℝ) (xHat₀ : V_red × S → ℝ) :
    reducedTrajectory A B F μ LHat xHat₀ =
      Nat.rec xHat₀ (fun k xk ↦ reducedClosedLoopMatrix A B F μ (LHat k) *ᵥ xk) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp only [reducedTrajectory, ih]

@[simp, grind =]
lemma reducedTrajectory_zero {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (LHat : ℕ → Matrix V_red V_red ℝ) (xHat₀ : V_red × S → ℝ) :
    reducedTrajectory A B F μ LHat xHat₀ 0 = xHat₀ := rfl

@[simp, grind =]
lemma reducedTrajectory_succ {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (LHat : ℕ → Matrix V_red V_red ℝ) (xHat₀ : V_red × S → ℝ) (k : ℕ) :
    reducedTrajectory A B F μ LHat xHat₀ (k + 1) =
      reducedClosedLoopMatrix A B F μ (LHat k) *ᵥ reducedTrajectory A B F μ LHat xHat₀ k := rfl

/-- Average state projection $\overline{x}(k) = (v_1^\top \otimes I_n) x(k)$. -/
@[expose] def meanTrajectory {V V_red S : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red] [Fintype S] [DecidableEq S]
    (frame : OrthogonalConsensusFrame V V_red) (x : ℕ → V × S → ℝ) (k : ℕ) :
    Fin 1 × S → ℝ :=
  ((Matrix.replicateCol (Fin 1) frame.v₁)ᵀ ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ x k

/-- Definitional formula for `meanTrajectory`. -/
theorem meanTrajectory_def {V V_red S : Type*} [Fintype V] [DecidableEq V]
    [Fintype V_red] [DecidableEq V_red] [Fintype S] [DecidableEq S]
    (frame : OrthogonalConsensusFrame V V_red) (x : ℕ → V × S → ℝ) (k : ℕ) :
    meanTrajectory frame x k =
      ((Matrix.replicateCol (Fin 1) frame.v₁)ᵀ ⊗ₖ (1 : Matrix S S ℝ)) *ᵥ x k := rfl

/-- Asymptotic stability of the reduced consensus-error system:
$\lim_{k \to \infty} \widehat{x}(k) = 0$ for every initial reduced state $\widehat{x}_0$. -/
@[expose] def IsReducedAsympStable {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (LHat : ℕ → Matrix V_red V_red ℝ) : Prop :=
  ∀ xHat₀ : V_red × S → ℝ, Tendsto (reducedTrajectory A B F μ LHat xHat₀) atTop (𝓝 0)

/-- Definitional unfolding of `IsReducedAsympStable`. -/
theorem isReducedAsympStable_def {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [Fintype U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (F : Matrix U S ℝ) (μ : ℝ)
    (LHat : ℕ → Matrix V_red V_red ℝ) :
    IsReducedAsympStable A B F μ LHat =
      ∀ xHat₀ : V_red × S → ℝ, Tendsto (reducedTrajectory A B F μ LHat xHat₀) atTop (𝓝 0) := rfl

/-- Time-varying observability Gramian (Section II)
$O(k_0, T_o) = \sum_{k=k_0}^{k_0 + T_o} (\widehat{A}^\top)^k \widehat{F}^\top
\widehat{\mathcal{L}}_m(k)^\top \widehat{\mathcal{L}}_m(k) \widehat{F} \widehat{A}^k$. -/
@[expose] def obsGramian {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (F : Matrix U S ℝ) (LHat : ℕ → Matrix V_red V_red ℝ)
    (k₀ To : ℕ) : Matrix (V_red × S) (V_red × S) ℝ :=
  ∑ k ∈ Finset.Icc k₀ (k₀ + To),
    ((reducedA (V_red := V_red) A)ᵀ ^ k) * (reducedF (V_red := V_red) F)ᵀ *
      (reducedLaplacianM (U := U) (LHat k))ᵀ * reducedLaplacianM (U := U) (LHat k) *
      reducedF (V_red := V_red) F * (reducedA (V_red := V_red) A ^ k)

/-- Definitional formula for `obsGramian`. -/
theorem obsGramian_def {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (F : Matrix U S ℝ) (LHat : ℕ → Matrix V_red V_red ℝ)
    (k₀ To : ℕ) :
    obsGramian A F LHat k₀ To =
      ∑ k ∈ Finset.Icc k₀ (k₀ + To),
        ((reducedA (V_red := V_red) A)ᵀ ^ k) * (reducedF (V_red := V_red) F)ᵀ *
          (reducedLaplacianM (U := U) (LHat k))ᵀ * reducedLaplacianM (U := U) (LHat k) *
          reducedF (V_red := V_red) F * (reducedA (V_red := V_red) A ^ k) := rfl

/-- **Definition 2** (Section II): weak uniform observability of
$\{\widehat{\mathcal{L}}_m(k)\widehat{F}, \widehat{A}\}$. There exists $T_o > 0$ such that
$O(k_0, T_o) > 0$ (`PosDef`) for every $k_0 \ge 0$. -/
@[expose] def IsWeaklyUniformlyObservable {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (F : Matrix U S ℝ) (LHat : ℕ → Matrix V_red V_red ℝ) : Prop :=
  ∃ To : ℕ, 0 < To ∧ ∀ k₀ : ℕ, (obsGramian A F LHat k₀ To).PosDef

/-- Definitional unfolding of `IsWeaklyUniformlyObservable`. -/
theorem isWeaklyUniformlyObservable_def {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (F : Matrix U S ℝ) (LHat : ℕ → Matrix V_red V_red ℝ) :
    IsWeaklyUniformlyObservable A F LHat =
      ∃ To : ℕ, 0 < To ∧ ∀ k₀ : ℕ, (obsGramian A F LHat k₀ To).PosDef := rfl

/-- **Definition $2'$** (Section IV): strong uniform observability of
$\{\widehat{\mathcal{L}}_m(k)\widehat{F}, \widehat{A}\}$. There exist $T_o > 0$ and
$\varepsilon_o > 0$ such that $O(k, T_o) \ge \varepsilon_o I$ for every $k \ge 0$. -/
@[expose] def IsStronglyUniformlyObservable {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (F : Matrix U S ℝ) (LHat : ℕ → Matrix V_red V_red ℝ) : Prop :=
  ∃ To : ℕ, 0 < To ∧ ∃ εo : ℝ, 0 < εo ∧
    ∀ k : ℕ, (obsGramian A F LHat k To - εo • (1 : Matrix (V_red × S) (V_red × S) ℝ)).PosSemidef

/-- Definitional unfolding of `IsStronglyUniformlyObservable`. -/
theorem isStronglyUniformlyObservable_def {V_red S U : Type*} [Fintype V_red] [DecidableEq V_red]
    [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (F : Matrix U S ℝ) (LHat : ℕ → Matrix V_red V_red ℝ) :
    IsStronglyUniformlyObservable A F LHat =
      ∃ To : ℕ, 0 < To ∧ ∃ εo : ℝ, 0 < εo ∧
        ∀ k : ℕ,
          (obsGramian A F LHat k To - εo • (1 : Matrix (V_red × S) (V_red × S) ℝ)).PosSemidef :=
  rfl

/-- State feedback gain (Section IV)
$F = [I + (1 - \gamma^{-2}) B^\top X B]^{-1} B^\top X A$ associated with an algebraic Riccati
solution $X$. -/
@[expose] noncomputable def areFeedbackGain {S U : Type*} [Fintype S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (X : Matrix S S ℝ) (γ : ℝ) : Matrix U S ℝ :=
  ((1 : Matrix U U ℝ) + (1 - γ ^ (-2 : ℤ)) • (Bᵀ * X * B))⁻¹ * (Bᵀ * X * A)

/-- Definitional formula for `areFeedbackGain`. -/
theorem areFeedbackGain_def {S U : Type*} [Fintype S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (X : Matrix S S ℝ) (γ : ℝ) :
    areFeedbackGain A B X γ =
      ((1 : Matrix U U ℝ) + (1 - γ ^ (-2 : ℤ)) • (Bᵀ * X * B))⁻¹ * (Bᵀ * X * A) := rfl

/-- Algebraic Riccati equation (ARE) solution predicate (Section IV): $X > 0$ satisfies
$B^\top X B < \gamma^2 I$ and
$X = A^\top X [I + (1 - \gamma^{-2}) B B^\top X]^{-1} A + \varepsilon_\gamma I$. -/
@[expose] def IsAreSolution {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (γ εγ : ℝ) (X : Matrix S S ℝ) : Prop :=
  1 < γ ∧ 0 < εγ ∧ X.PosDef ∧
    ((γ ^ 2) • (1 : Matrix U U ℝ) - Bᵀ * X * B).PosDef ∧
    X = Aᵀ * X * ((1 : Matrix S S ℝ) + (1 - γ ^ (-2 : ℤ)) • (B * Bᵀ * X))⁻¹ * A +
      εγ • (1 : Matrix S S ℝ)

/-- Definitional unfolding of `IsAreSolution`. -/
theorem isAreSolution_def {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (A : Matrix S S ℝ) (B : Matrix S U ℝ) (γ εγ : ℝ) (X : Matrix S S ℝ) :
    IsAreSolution A B γ εγ X =
      (1 < γ ∧ 0 < εγ ∧ X.PosDef ∧
        ((γ ^ 2) • (1 : Matrix U U ℝ) - Bᵀ * X * B).PosDef ∧
        X = Aᵀ * X * ((1 : Matrix S S ℝ) + (1 - γ ^ (-2 : ℤ)) • (B * Bᵀ * X))⁻¹ * A +
          εγ • (1 : Matrix S S ℝ)) := rfl

end ReducedSystemAndObservability

end Papers.arxiv_1710_03398
