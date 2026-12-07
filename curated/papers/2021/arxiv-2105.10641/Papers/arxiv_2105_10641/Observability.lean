module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Themistoklis
   Charalambous, Miadreza Shafie-khah, Hamid R. Rabiee, Usman A. Khan, "Analysis of Contractions
   in System Graphs: Application to State Estimation", arXiv:2105.10641 (v1),
   https://arxiv.org/abs/2105.10641. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2105_10641.MatchingTheory

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Structural Observability, Unmatched States, and Contraction Necessity in LSI System Graphs

This module formalizes the state-estimation models, system graph construction, structural rank
deficiency identities, Theorem 1, Theorem 2, and
output-reachability necessity of Section 3 of Doostmohammadian et al.,
*Analysis of Contractions in System Graphs: Application to State Estimation*
(`arXiv:2105.10641v1`), under standard Lean axioms:

1. **Nonlinear autonomous dynamic systems, LSI models, Jacobians, and system graphs**
   (Equations (1)–(4)): `IsNonlinearSystemTrajectory`, `nonlinearMeasurement`, `IsLSITrajectory`,
   `lsiMeasurement`, `jacobianMatrix`, `systemGraphOfVectorField`, `systemGraphOfMatrix` (with
   directed arc `j → i` iff `A i j ≠ 0`, matching `systemGraphOfVectorField` with no transpose),
   `HasStructureInvariance`, `jacobian_hasStructureInvariance`, `systemGraphOfVectorField_mulVec`,
   `HasTimeInvariantStructure`, `IsSupportedOnSensors`, `sensorIndicatorMatrix`, and
   `matchingRealizationMatrix`.
2. **Structural rank and rank-deficiency identities** (Section 3, line 156): `structuralRank`,
   `structuralRankDeficiency`, `IsMaxSystemMatching.card_unmatchedPlus_eq_structuralRankDeficiency`,
   and `IsMaxSystemMatching.card_contractionFamily_eq_structuralRankDeficiency`.
3. **Theorem 1 — Unmatched-state observability necessity**:
   `HasTrivialZeroModeKernel`, `IsMatchingCoveredBySensors`, `IsStructurallyObservableByMatching`,
   the general existence of a maximum system matching covered by sensors for *any* observable
   matrix realization supported on `D`
   (`isStructurallyObservableByMatching_of_hasTrivialZeroModeKernel`,
   `isStructurallyObservableByMatching_of_isObservable`,
   `isStructurallyObservableByMatching_of_isTrajectoryObservable`,
   `isStructurallyObservableByMatching_iff_exists_hasTrivialZeroModeKernel`), and the
   matching-realization necessity/sufficiency characterizations.
4. **Theorem 2 — Contraction kernel existence and measurement necessity**:
   `exists_ne_zero_supportedOn_contractionFinset_mulVec_eq_zero`,
   `forall_mem_contractionFamily_nonempty_inter_of_isObservable`,
   `forall_mem_contractionFamily_nonempty_inter_of_isTrajectoryObservable`, and
   `forall_mem_contractionFamily_nonempty_inter_of_isStructurallyObservableByMatching`.
5. **Output-reachability necessity**: `IsOutputReachable`,
   `isOutputReachable_of_isStronglyConnected`, `isOutputReachable_of_isObservable`, and
   `isOutputReachable_of_isTrajectoryObservable`.

## Main declarations

- `Papers.arxiv_2105_10641.IsNonlinearSystemTrajectory`,
  `Papers.arxiv_2105_10641.nonlinearMeasurement`, `Papers.arxiv_2105_10641.IsLSITrajectory`,
  `Papers.arxiv_2105_10641.lsiMeasurement`, `Papers.arxiv_2105_10641.jacobianMatrix`,
  `Papers.arxiv_2105_10641.systemGraphOfVectorField`,
  `Papers.arxiv_2105_10641.systemGraphOfMatrix`,
  `Papers.arxiv_2105_10641.HasStructureInvariance`,
  `Papers.arxiv_2105_10641.IsSupportedOnSensors`,
  `Papers.arxiv_2105_10641.sensorIndicatorMatrix`,
  `Papers.arxiv_2105_10641.matchingRealizationMatrix`,
  `Papers.arxiv_2105_10641.structuralRank`, `Papers.arxiv_2105_10641.structuralRankDeficiency`
- `Papers.arxiv_2105_10641.IsStructurallyObservableByMatching`,
  `Papers.arxiv_2105_10641.isStructurallyObservableByMatching_of_isObservable`,
  `Papers.arxiv_2105_10641.isStructurallyObservableByMatching_of_isTrajectoryObservable`,
  `Papers.arxiv_2105_10641.isStructurallyObservableByMatching_iff_exists_hasTrivialZeroModeKernel`
- `Papers.arxiv_2105_10641.exists_ne_zero_supportedOn_contractionFinset_mulVec_eq_zero`,
  `Papers.arxiv_2105_10641.forall_mem_contractionFamily_nonempty_inter_of_isObservable`,
  `Papers.arxiv_2105_10641.forall_mem_contractionFamily_nonempty_inter_of_isTrajectoryObservable`,
  `Papers.arxiv_2105_10641.IsOutputReachable`,
  `Papers.arxiv_2105_10641.isOutputReachable_of_isObservable`

## Source correspondence

- `Contraction_conf2.tex`: Section 3 (`\label{sec_sys}`, lines
  125–157), Equations (1)–(4), Theorem 1 (`\label{thm_unmatched}`, line 143), and Theorem 2
  (`\label{thm_contr}`, line 148).

## Formalization Notes

See `README.md#formalization-notes` for the bipartite orientation repair and Theorem 1
matching-quantifier clarification.
-/

@[expose] public section

open Finset Function Matrix Relation
open scoped Matrix

namespace Papers.arxiv_2105_10641

/-! ### 1. Nonlinear Autonomous Systems, LSI Systems, Jacobians, and System Graphs -/

section SystemModels
variable {V κ K : Type*}

/-- A trajectory `x : ℝ → V → ℝ` satisfies $\dot{\mathbf{x}} = f(\mathbf{x}(t)) + \mathbf{v}(t)$. -/
def IsNonlinearSystemTrajectory (f : (V → ℝ) → (V → ℝ)) (v x : ℝ → V → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (f (x t) + v t) t

/-- Definitional unfolding of `IsNonlinearSystemTrajectory`. -/
lemma isNonlinearSystemTrajectory_def (f : (V → ℝ) → (V → ℝ)) (v x : ℝ → V → ℝ) :
    IsNonlinearSystemTrajectory f v x = (∀ t : ℝ, HasDerivAt x (f (x t) + v t) t) := rfl

/-- Logical equivalence unfolding `IsNonlinearSystemTrajectory`. -/
@[simp, grind =] theorem isNonlinearSystemTrajectory_iff {f : (V → ℝ) → (V → ℝ)}
    {v x : ℝ → V → ℝ} :
    IsNonlinearSystemTrajectory f v x ↔ ∀ t : ℝ, HasDerivAt x (f (x t) + v t) t := .rfl

/-- The nonlinear measurement equation $\mathbf{y}(t) = g(\mathbf{x}(t)) + \mathbf{r}(t)$. -/
def nonlinearMeasurement (g : (V → ℝ) → (κ → ℝ)) (r : ℝ → κ → ℝ) (x : ℝ → V → ℝ)
    (t : ℝ) : κ → ℝ := g (x t) + r t

/-- Definitional unfolding of `nonlinearMeasurement`. -/
lemma nonlinearMeasurement_def (g : (V → ℝ) → (κ → ℝ)) (r : ℝ → κ → ℝ) (x : ℝ → V → ℝ) :
    nonlinearMeasurement g r x = fun t ↦ g (x t) + r t := rfl

/-- Pointwise evaluation of `nonlinearMeasurement`. -/
@[simp, grind =] theorem nonlinearMeasurement_apply (g : (V → ℝ) → (κ → ℝ))
    (r : ℝ → κ → ℝ) (x : ℝ → V → ℝ) (t : ℝ) : nonlinearMeasurement g r x t = g (x t) + r t := rfl

/-- A trajectory `x : ℝ → V → ℝ` satisfies the LSI equation. -/
def IsLSITrajectory [Fintype V] (A : ℝ → Matrix V V ℝ) (v x : ℝ → V → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (A t *ᵥ x t + v t) t

/-- Definitional unfolding of `IsLSITrajectory`. -/
lemma isLSITrajectory_def [Fintype V] (A : ℝ → Matrix V V ℝ) (v x : ℝ → V → ℝ) :
    IsLSITrajectory A v x = (∀ t : ℝ, HasDerivAt x (A t *ᵥ x t + v t) t) := rfl

/-- Logical equivalence unfolding `IsLSITrajectory`. -/
@[simp, grind =] theorem isLSITrajectory_iff [Fintype V] {A : ℝ → Matrix V V ℝ}
    {v x : ℝ → V → ℝ} : IsLSITrajectory A v x ↔ ∀ t : ℝ, HasDerivAt x (A t *ᵥ x t + v t) t := .rfl

/-- The LSI measurement equation $\mathbf{y}(t) = C(t)\mathbf{x}(t) + \mathbf{r}(t)$. -/
def lsiMeasurement [Fintype V] (C : ℝ → Matrix κ V ℝ) (r : ℝ → κ → ℝ) (x : ℝ → V → ℝ)
    (t : ℝ) : κ → ℝ := C t *ᵥ x t + r t

/-- Definitional unfolding of `lsiMeasurement`. -/
lemma lsiMeasurement_def [Fintype V] (C : ℝ → Matrix κ V ℝ) (r : ℝ → κ → ℝ) (x : ℝ → V → ℝ) :
    lsiMeasurement C r x = fun t ↦ C t *ᵥ x t + r t := rfl

/-- Pointwise evaluation of `lsiMeasurement`. -/
@[simp, grind =] theorem lsiMeasurement_apply [Fintype V] (C : ℝ → Matrix κ V ℝ)
    (r : ℝ → κ → ℝ) (x : ℝ → V → ℝ) (t : ℝ) : lsiMeasurement C r x t = C t *ᵥ x t + r t := rfl

/-- Every time-invariant linear system $(A, C)$ is a special case of the nonlinear system. -/
theorem isLSITrajectory_const_iff_isNonlinearSystemTrajectory [Fintype V]
    (A : Matrix V V ℝ) (v x : ℝ → V → ℝ) :
    IsLSITrajectory (fun _ ↦ A) v x ↔ IsNonlinearSystemTrajectory (fun z ↦ A *ᵥ z) v x := .rfl

/-- At each instant `t`, `lsiMeasurement C r x t` coincides with `nonlinearMeasurement`. -/
theorem lsiMeasurement_eq_nonlinearMeasurement_at [Fintype V] (C : ℝ → Matrix κ V ℝ)
    (r : ℝ → κ → ℝ) (x : ℝ → V → ℝ) (t : ℝ) :
    lsiMeasurement C r x t = nonlinearMeasurement (fun z ↦ C t *ᵥ z) r x t := rfl

/-- Under `Matrix.IsTrajectoryObservable A C`, two LSI trajectories with identical measurements
are equal (`x₁ = x₂`). -/
theorem eq_of_isLSITrajectory_of_lsiMeasurement_eq_of_isTrajectoryObservable [Fintype V]
    {A : Matrix V V ℝ} {C : Matrix κ V ℝ} {v : ℝ → V → ℝ} {r : ℝ → κ → ℝ}
    {x₁ x₂ : ℝ → V → ℝ} (hobs : Matrix.IsTrajectoryObservable A C)
    (hx₁ : IsLSITrajectory (fun _ ↦ A) v x₁) (hx₂ : IsLSITrajectory (fun _ ↦ A) v x₂)
    (hy : lsiMeasurement (fun _ ↦ C) r x₁ = lsiMeasurement (fun _ ↦ C) r x₂) : x₁ = x₂ := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ x₁ s - x₂ s) (A *ᵥ (x₁ t - x₂ t)) t := fun t ↦ by
    have h := (hx₁ t).sub (hx₂ t); rwa [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub] at h
  have hmeas : ∀ t : ℝ, C *ᵥ (x₁ t - x₂ t) = 0 := fun t ↦ by
    have ht : C *ᵥ x₁ t + r t = C *ᵥ x₂ t + r t := congrFun hy t
    rw [Matrix.mulVec_sub, sub_eq_zero]; exact add_right_cancel ht
  funext t; exact sub_eq_zero.mp
    ((Matrix.isTrajectoryObservable_iff.mp hobs) (fun s ↦ x₁ s - x₂ s) hderiv hmeas t)

/-- Under `Matrix.IsObservable A C`, the global state trajectory `x` of an autonomous LSI system is
uniquely determined by its measurements `y`. -/
theorem eq_of_isLSITrajectory_of_lsiMeasurement_eq_of_isObservable [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {C : Matrix κ V ℝ} {v : ℝ → V → ℝ} {r : ℝ → κ → ℝ}
    {x₁ x₂ : ℝ → V → ℝ} (hobs : Matrix.IsObservable A C)
    (hx₁ : IsLSITrajectory (fun _ ↦ A) v x₁) (hx₂ : IsLSITrajectory (fun _ ↦ A) v x₂)
    (hy : lsiMeasurement (fun _ ↦ C) r x₁ = lsiMeasurement (fun _ ↦ C) r x₂) : x₁ = x₂ :=
  eq_of_isLSITrajectory_of_lsiMeasurement_eq_of_isTrajectoryObservable
    hobs.isTrajectoryObservable hx₁ hx₂ hy

/-- The linearized Jacobian matrix of `f : (V → ℝ) → (V → ℝ)` at `x₀ : V → ℝ`, with entry
`(i, j)` given by $\frac{\partial f^i}{\partial x^j}(x_0)$. -/
noncomputable def jacobianMatrix [DecidableEq V] (f : (V → ℝ) → (V → ℝ))
    (x₀ : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ f x i) x₀ (Pi.single j 1)

/-- Definitional unfolding of `jacobianMatrix`. -/
lemma jacobianMatrix_def [DecidableEq V] (f : (V → ℝ) → (V → ℝ)) (x₀ : V → ℝ) :
    jacobianMatrix f x₀ = Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ f x i) x₀ (Pi.single j 1) := rfl

/-- Entrywise evaluation of `jacobianMatrix`. -/
@[simp, grind =] theorem jacobianMatrix_apply [DecidableEq V] (f : (V → ℝ) → (V → ℝ))
    (x₀ : V → ℝ) (i j : V) :
    jacobianMatrix f x₀ i j = fderiv ℝ (fun x ↦ f x i) x₀ (Pi.single j 1) := rfl

/-- The system graph $\mathcal{G}_A = (\mathcal{V}, \mathcal{E}_A)$ of `f : (V → ℝ) → (V → ℝ)`,
with directed edge $v_j \to v_i$ whenever $\frac{\partial f^i}{\partial x^j} \neq 0$ at some
operating point. -/
def systemGraphOfVectorField [DecidableEq V] (f : (V → ℝ) → (V → ℝ)) : Digraph V where
  Adj j i := ∃ x₀ : V → ℝ, jacobianMatrix f x₀ i j ≠ 0

/-- Definitional unfolding of `systemGraphOfVectorField`. -/
lemma systemGraphOfVectorField_def [DecidableEq V] (f : (V → ℝ) → (V → ℝ)) :
    systemGraphOfVectorField f = { Adj := fun j i ↦ ∃ x₀ : V → ℝ, jacobianMatrix f x₀ i j ≠ 0 } :=
  rfl

/-- Adjacency characterization for `systemGraphOfVectorField`. -/
@[simp, grind =] theorem systemGraphOfVectorField_adj [DecidableEq V]
    (f : (V → ℝ) → (V → ℝ)) (j i : V) :
    (systemGraphOfVectorField f).Adj j i ↔ ∃ x₀ : V → ℝ, jacobianMatrix f x₀ i j ≠ 0 := .rfl

/-- The system digraph $\mathcal{G}_A = (\mathcal{V}, \mathcal{E}_A)$ associated to
`A : Matrix V V K`, with directed arc `j → i` whenever `A i j ≠ 0` (so state `x^j` influences
`\dot{x}^i`). -/
def systemGraphOfMatrix [Zero K] (A : Matrix V V K) : Digraph V where Adj j i := A i j ≠ 0

/-- Definitional unfolding of `systemGraphOfMatrix`. -/
lemma systemGraphOfMatrix_def [Zero K] (A : Matrix V V K) :
    systemGraphOfMatrix A = { Adj := fun j i ↦ A i j ≠ 0 } := rfl

/-- Adjacency characterization for `systemGraphOfMatrix`. -/
@[simp, grind =] theorem systemGraphOfMatrix_adj [Zero K] (A : Matrix V V K) (j i : V) :
    (systemGraphOfMatrix A).Adj j i ↔ A i j ≠ 0 := .rfl

/-- The Jacobian matrix of a linear vector field `x ↦ A *ᵥ x` at any point `x₀` is `A`. -/
theorem jacobianMatrix_mulVec [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (x₀ : V → ℝ) :
    jacobianMatrix (fun x ↦ A *ᵥ x) x₀ = A := by
  ext i j
  let L : (V → ℝ) →L[ℝ] ℝ :=
    ((LinearMap.proj i).comp A.mulVecLin).toContinuousLinearMap
  have hfun : (fun x : V → ℝ ↦ (A *ᵥ x) i) = (L : (V → ℝ) → ℝ) := rfl
  rw [jacobianMatrix_apply, hfun, L.fderiv]
  change (A *ᵥ Pi.single j (1 : ℝ)) i = A i j
  simp [Matrix.mulVec_single]

/-- For a linear vector field `x ↦ A *ᵥ x`, `systemGraphOfVectorField` coincides with
`systemGraphOfMatrix A` (with no transpose). -/
theorem systemGraphOfVectorField_mulVec [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    systemGraphOfVectorField (fun x ↦ A *ᵥ x) = systemGraphOfMatrix A := by
  ext j i
  simp only [systemGraphOfVectorField_adj, systemGraphOfMatrix_adj, jacobianMatrix_mulVec,
    exists_const]

/-- A matrix `A : Matrix V V K` has structure invariance on `D : Digraph V` if every nonzero entry
`A i j ≠ 0` corresponds to a directed edge `j → i` in `D`. -/
def HasStructureInvariance [Zero K] (D : Digraph V) (A : Matrix V V K) : Prop :=
  ∀ i j : V, A i j ≠ 0 → D.Adj j i

/-- Definitional unfolding of `HasStructureInvariance`. -/
lemma hasStructureInvariance_def [Zero K] (D : Digraph V) (A : Matrix V V K) :
    HasStructureInvariance D A = (∀ i j : V, A i j ≠ 0 → D.Adj j i) := rfl

/-- Logical equivalence unfolding `HasStructureInvariance`. -/
@[simp, grind =] theorem hasStructureInvariance_iff [Zero K] {D : Digraph V} {A : Matrix V V K} :
    HasStructureInvariance D A ↔ ∀ i j : V, A i j ≠ 0 → D.Adj j i := .rfl

/-- `HasStructureInvariance D A` is equivalent to `systemGraphOfMatrix A ≤ D`. -/
theorem hasStructureInvariance_iff_systemGraphOfMatrix_le [Zero K] {D : Digraph V}
    {A : Matrix V V K} : HasStructureInvariance D A ↔ systemGraphOfMatrix A ≤ D :=
  ⟨fun h j i hji ↦ h i j hji, fun h _ _ hij ↦ h hij⟩

/-- Every matrix `A` has structure invariance with respect to `systemGraphOfMatrix A`. -/
theorem hasStructureInvariance_systemGraphOfMatrix [Zero K] (A : Matrix V V K) :
    HasStructureInvariance (systemGraphOfMatrix A) A := fun _ _ h ↦ h

/-- At every operating point `x₀`, the Jacobian `jacobianMatrix f x₀` itself (without transpose)
has structure invariance on `systemGraphOfVectorField f`. -/
theorem jacobian_hasStructureInvariance [DecidableEq V] (f : (V → ℝ) → (V → ℝ)) (x₀ : V → ℝ) :
    HasStructureInvariance (systemGraphOfVectorField f) (jacobianMatrix f x₀) :=
  fun _ _ h ↦ ⟨x₀, h⟩

/-- A time-varying system matrix `A : ℝ → Matrix V V K` has time-invariant structure on `D`. -/
def HasTimeInvariantStructure [Zero K] (D : Digraph V) (A : ℝ → Matrix V V K) : Prop :=
  ∀ t : ℝ, HasStructureInvariance D (A t)

/-- Definitional unfolding of `HasTimeInvariantStructure`. -/
lemma hasTimeInvariantStructure_def [Zero K] (D : Digraph V) (A : ℝ → Matrix V V K) :
    HasTimeInvariantStructure D A = (∀ t : ℝ, HasStructureInvariance D (A t)) := rfl

/-- Logical equivalence unfolding `HasTimeInvariantStructure`. -/
@[simp, grind =] theorem hasTimeInvariantStructure_iff [Zero K] {D : Digraph V}
    {A : ℝ → Matrix V V K} :
    HasTimeInvariantStructure D A ↔ ∀ t : ℝ, HasStructureInvariance D (A t) := .rfl

/-- The linearized Jacobian along any state trajectory `x` has time-invariant structure on
`systemGraphOfVectorField f`. -/
theorem hasTimeInvariantStructure_jacobian_along_trajectory [DecidableEq V]
    (f : (V → ℝ) → (V → ℝ)) (x : ℝ → V → ℝ) :
    HasTimeInvariantStructure (systemGraphOfVectorField f)
      (fun t ↦ jacobianMatrix f (x t)) := fun t ↦ jacobian_hasStructureInvariance f (x t)

/-- A measurement matrix `C : Matrix κ V K` is supported on `S : Finset V`. -/
def IsSupportedOnSensors [Zero K] (S : Finset V) (C : Matrix κ V K) : Prop :=
  ∀ (r : κ) (w : V), C r w ≠ 0 → w ∈ S

/-- Definitional unfolding of `IsSupportedOnSensors`. -/
lemma isSupportedOnSensors_def [Zero K] (S : Finset V) (C : Matrix κ V K) :
    IsSupportedOnSensors S C = (∀ (r : κ) (w : V), C r w ≠ 0 → w ∈ S) := rfl

/-- Logical equivalence unfolding `IsSupportedOnSensors`. -/
@[simp, grind =] theorem isSupportedOnSensors_iff [Zero K] {S : Finset V} {C : Matrix κ V K} :
    IsSupportedOnSensors S C ↔ ∀ (r : κ) (w : V), C r w ≠ 0 → w ∈ S := .rfl

/-- Monotonicity of `IsSupportedOnSensors` with respect to sensor-set inclusion `S₁ ⊆ S₂`. -/
theorem IsSupportedOnSensors.mono [Zero K] {S₁ S₂ : Finset V} {C : Matrix κ V K}
    (hC : IsSupportedOnSensors S₁ C) (hsub : S₁ ⊆ S₂) : IsSupportedOnSensors S₂ C :=
  fun r w hrw ↦ hsub (hC r w hrw)

/-- If `C` is supported on `S` and `x` vanishes on `S`, then `C *ᵥ x = 0`. -/
theorem mulVec_eq_zero_of_isSupportedOnSensors [Fintype V] [Semiring K] {S : Finset V}
    {C : Matrix κ V K} (hC : IsSupportedOnSensors S C) {x : V → K}
    (hx : ∀ w ∈ S, x w = 0) : C *ᵥ x = 0 := by
  ext r; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hw : w ∈ S; · rw [hx w hw, mul_zero]
  · rw [by_contra fun hne ↦ hw (hC r w hne), zero_mul]

/-- The canonical sensor indicator measurement matrix `sensorIndicatorMatrix K S : Matrix S V K`. -/
def sensorIndicatorMatrix [DecidableEq V] (K : Type*) [Zero K] [One K] (S : Finset V) :
    Matrix S V K := Matrix.of fun s w ↦ if s.1 = w then 1 else 0

/-- Definitional unfolding of `sensorIndicatorMatrix`. -/
lemma sensorIndicatorMatrix_def [DecidableEq V] (K : Type*) [Zero K] [One K] (S : Finset V) :
    sensorIndicatorMatrix K S = Matrix.of fun (s : S) (w : V) ↦ if s.1 = w then 1 else 0 := rfl

/-- Entrywise evaluation of `sensorIndicatorMatrix`. -/
@[simp, grind =] theorem sensorIndicatorMatrix_apply [DecidableEq V] (K : Type*) [Zero K] [One K]
    (S : Finset V) (s : S) (w : V) :
    sensorIndicatorMatrix K S s w = if s.1 = w then 1 else 0 := rfl

/-- `sensorIndicatorMatrix K S` is supported on `S`. -/
theorem isSupportedOnSensors_sensorIndicatorMatrix [DecidableEq V] (K : Type*) [Zero K] [One K]
    (S : Finset V) : IsSupportedOnSensors S (sensorIndicatorMatrix K S) := by
  intro s w hne; by_cases h : s.1 = w; exacts [h ▸ s.2, False.elim (hne (by simp [h]))]

/-- Multiplying `sensorIndicatorMatrix K S` by `x : V → K` restricts `x` to `s ∈ S`. -/
@[simp] theorem sensorIndicatorMatrix_mulVec_apply [Fintype V] [DecidableEq V] [Semiring K]
    (S : Finset V) (x : V → K) (s : S) :
    (sensorIndicatorMatrix K S *ᵥ x) s = x s.1 := by simp [Matrix.mulVec, dotProduct]

/-- `sensorIndicatorMatrix K S *ᵥ x = 0` iff `x w = 0` for every sensor node `w ∈ S`. -/
theorem sensorIndicatorMatrix_mulVec_eq_zero_iff [Fintype V] [DecidableEq V] [Semiring K]
    {S : Finset V} {x : V → K} :
    sensorIndicatorMatrix K S *ᵥ x = 0 ↔ ∀ w ∈ S, x w = 0 :=
  ⟨fun h w hw ↦ by simpa using congrFun h ⟨w, hw⟩, fun h ↦ by ext ⟨w, hw⟩; simpa using h w hw⟩

/-- The canonical `{0, 1}` matching realization matrix `A_M` associated to `M : Finset (V × V)`,
with `A_M i j = 1` iff `(j, i) ∈ M`. -/
def matchingRealizationMatrix [DecidableEq V] (K : Type*) [Zero K] [One K]
    (M : Finset (V × V)) : Matrix V V K := Matrix.of fun i j ↦ if (j, i) ∈ M then 1 else 0

/-- Definitional unfolding of `matchingRealizationMatrix`. -/
lemma matchingRealizationMatrix_def [DecidableEq V] (K : Type*) [Zero K] [One K]
    (M : Finset (V × V)) :
    matchingRealizationMatrix K M = Matrix.of fun i j ↦ if (j, i) ∈ M then 1 else 0 := rfl

/-- Entrywise evaluation of `matchingRealizationMatrix`. -/
@[simp, grind =] theorem matchingRealizationMatrix_apply [DecidableEq V] (K : Type*)
    [Zero K] [One K] (M : Finset (V × V)) (i j : V) :
    matchingRealizationMatrix K M i j = if (j, i) ∈ M then 1 else 0 := rfl

/-- For any system matching `M` of `D`, `matchingRealizationMatrix K M` has structure invariance on
`D`. -/
theorem hasStructureInvariance_matchingRealizationMatrix [DecidableEq V] (K : Type*)
    [Zero K] [One K] {D : Digraph V} {M : Finset (V × V)} (hM : IsSystemMatching D M) :
    HasStructureInvariance D (matchingRealizationMatrix K M) := by
  intro i j hne; by_cases h : (j, i) ∈ M; exacts [hM.adj_of_mem h, False.elim (hne (by simp [h]))]

end SystemModels

/-! ### 2. Structural Rank and Structural Rank Deficiency Identity -/

section StructuralRank
variable {V : Type*}

/-- The structural rank of `D : Digraph V`, defined as the cardinality of a maximum matching. -/
noncomputable def structuralRank [Finite V] (D : Digraph V) : ℕ :=
  (exists_isMaxSystemMatching D).choose.card

/-- Definitional unfolding of `structuralRank`. -/
lemma structuralRank_def [Finite V] (D : Digraph V) :
    structuralRank D = (exists_isMaxSystemMatching D).choose.card := rfl

/-- Every maximum system matching `M` of `D` has cardinality equal to `structuralRank D`. -/
theorem IsMaxSystemMatching.card_eq_structuralRank [Finite V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) : M.card = structuralRank D :=
  hM.card_eq_of_isMaxSystemMatching (exists_isMaxSystemMatching D).choose_spec

/-- The structural rank of any system digraph on a finite vertex type is at most `Fintype.card V`.
-/
theorem structuralRank_le_card [Fintype V] (D : Digraph V) : structuralRank D ≤ Fintype.card V :=
  (exists_isMaxSystemMatching D).choose_spec.1.card_le_card_univ

/-- The structural rank deficiency $|V| - \mathrm{structuralRank}(D)$ of a system digraph `D`. -/
noncomputable def structuralRankDeficiency [Fintype V] (D : Digraph V) : ℕ :=
  Fintype.card V - structuralRank D

/-- Definitional unfolding of `structuralRankDeficiency`. -/
lemma structuralRankDeficiency_def [Fintype V] (D : Digraph V) :
    structuralRankDeficiency D = Fintype.card V - structuralRank D := rfl

/-- For any maximum system matching `M` of `D`,
`(unmatchedPlus M).card = structuralRankDeficiency D`. -/
theorem IsMaxSystemMatching.card_unmatchedPlus_eq_structuralRankDeficiency [Fintype V]
    [DecidableEq V] {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) :
    (unmatchedPlus M).card = structuralRankDeficiency D := by
  rw [hM.1.card_unmatchedPlus, structuralRankDeficiency_def, hM.card_eq_structuralRank]

/-- For any maximum system matching `M` of `D`,
`(contractionFamily D M).card = structuralRankDeficiency D`. -/
theorem IsMaxSystemMatching.card_contractionFamily_eq_structuralRankDeficiency [Fintype V]
    [DecidableEq V] {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) :
    (contractionFamily D M).card = structuralRankDeficiency D := by
  rw [card_contractionFamily, hM.card_unmatchedPlus_eq_structuralRankDeficiency]

end StructuralRank

/-! ### 3. Theorem 1: Unmatched-State Observability Necessity -/

section UnmatchedObservability
variable {V κ K : Type*}

/-- A matrix pair `(A, C)` has a trivial zero-mode kernel ($\ker A \cap \ker C = \{0\}$). -/
def HasTrivialZeroModeKernel [Fintype V] [Semiring K] (A : Matrix V V K)
    (C : Matrix κ V K) : Prop := ∀ x : V → K, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0

/-- Definitional unfolding of `HasTrivialZeroModeKernel`. -/
lemma hasTrivialZeroModeKernel_def [Fintype V] [Semiring K] (A : Matrix V V K)
    (C : Matrix κ V K) :
    HasTrivialZeroModeKernel A C = (∀ x : V → K, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) := rfl

/-- Logical equivalence unfolding `HasTrivialZeroModeKernel`. -/
@[simp, grind =] theorem hasTrivialZeroModeKernel_iff [Fintype V] [Semiring K]
    {A : Matrix V V K} {C : Matrix κ V K} :
    HasTrivialZeroModeKernel A C ↔ ∀ x : V → K, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0 := .rfl

/-- `Matrix.IsObservable A C` implies `HasTrivialZeroModeKernel A C`. -/
theorem HasTrivialZeroModeKernel.of_isObservable [Fintype V] [DecidableEq V] [CommRing K]
    {A : Matrix V V K} {C : Matrix κ V K} (hobs : Matrix.IsObservable A C) :
    HasTrivialZeroModeKernel A C := by
  intro x hAx hCx; refine Matrix.isObservable_iff_forall_eq_zero.mp hobs x fun k ↦ ?_
  induction k with
  | zero => simpa using hCx
  | succ k _ => rw [pow_succ, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero]

/-- `Matrix.IsTrajectoryObservable A C` implies `HasTrivialZeroModeKernel A C`. -/
theorem HasTrivialZeroModeKernel.of_isTrajectoryObservable [Fintype V]
    {A : Matrix V V ℝ} {C : Matrix κ V ℝ} (hobs : Matrix.IsTrajectoryObservable A C) :
    HasTrivialZeroModeKernel A C := fun x hAx hCx ↦
  (Matrix.isTrajectoryObservable_iff.mp hobs) (fun _ ↦ x)
    (fun t ↦ by rw [hAx]; exact hasDerivAt_const t x) (fun _ ↦ hCx) 0

/-- A matching `M` is covered by a sensor set `S` if `matchedPlus M ∪ S = Finset.univ`. -/
def IsMatchingCoveredBySensors [Fintype V] [DecidableEq V] (M : Finset (V × V))
    (S : Finset V) : Prop := matchedPlus M ∪ S = Finset.univ

/-- Definitional unfolding of `IsMatchingCoveredBySensors`. -/
lemma isMatchingCoveredBySensors_def [Fintype V] [DecidableEq V] (M : Finset (V × V))
    (S : Finset V) : IsMatchingCoveredBySensors M S = (matchedPlus M ∪ S = Finset.univ) := rfl

/-- Logical equivalence unfolding `IsMatchingCoveredBySensors`. -/
@[simp, grind =] theorem isMatchingCoveredBySensors_iff [Fintype V] [DecidableEq V]
    {M : Finset (V × V)} {S : Finset V} :
    IsMatchingCoveredBySensors M S ↔ matchedPlus M ∪ S = Finset.univ := .rfl

/-- `IsMatchingCoveredBySensors M S` holds iff `unmatchedPlus M ⊆ S`. -/
theorem isMatchingCoveredBySensors_iff_unmatchedPlus_subset [Fintype V] [DecidableEq V]
    {M : Finset (V × V)} {S : Finset V} :
    IsMatchingCoveredBySensors M S ↔ unmatchedPlus M ⊆ S := by
  simp only [isMatchingCoveredBySensors_iff, Finset.ext_iff, Finset.mem_union,
    Finset.mem_univ, iff_true, Finset.subset_iff, mem_unmatchedPlus]
  refine ⟨fun h u hu ↦ (h u).resolve_left hu, fun h u ↦ ?_⟩
  by_cases hu : u ∈ matchedPlus M; exacts [.inl hu, .inr (h hu)]

/-- A system digraph `D` is structurally observable by matching with respect to `S` if there exists
a maximum system matching `M'` of `D` with `unmatchedPlus M' ⊆ S`. -/
def IsStructurallyObservableByMatching [Fintype V] [DecidableEq V] (D : Digraph V)
    (S : Finset V) : Prop :=
  ∃ M' : Finset (V × V), IsMaxSystemMatching D M' ∧ unmatchedPlus M' ⊆ S

/-- Definitional unfolding of `IsStructurallyObservableByMatching`. -/
lemma isStructurallyObservableByMatching_def [Fintype V] [DecidableEq V] (D : Digraph V)
    (S : Finset V) :
    IsStructurallyObservableByMatching D S =
      (∃ M' : Finset (V × V), IsMaxSystemMatching D M' ∧ unmatchedPlus M' ⊆ S) := rfl

/-- Logical equivalence unfolding `IsStructurallyObservableByMatching`. -/
@[simp, grind =] theorem isStructurallyObservableByMatching_iff [Fintype V] [DecidableEq V]
    {D : Digraph V} {S : Finset V} :
    IsStructurallyObservableByMatching D S ↔
      ∃ M' : Finset (V × V), IsMaxSystemMatching D M' ∧ unmatchedPlus M' ⊆ S := .rfl

/-- For any maximum system matching `M` of `D`, `unmatchedPlus M` makes `D` structurally observable
by matching. -/
theorem isStructurallyObservableByMatching_unmatchedPlus [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) :
    IsStructurallyObservableByMatching D (unmatchedPlus M) := ⟨M, hM, Finset.Subset.rfl⟩

/-- Monotonicity of `IsStructurallyObservableByMatching` under `S₁ ⊆ S₂`. -/
theorem IsStructurallyObservableByMatching.mono [Fintype V] [DecidableEq V] {D : Digraph V}
    {S₁ S₂ : Finset V} (h : IsStructurallyObservableByMatching D S₁) (hsub : S₁ ⊆ S₂) :
    IsStructurallyObservableByMatching D S₂ :=
  let ⟨M', hM', hM'S₁⟩ := h; ⟨M', hM', hM'S₁.trans hsub⟩

/-- If `IsStructurallyObservableByMatching D S`, then `structuralRankDeficiency D ≤ S.card`. -/
theorem structuralRankDeficiency_le_card_of_isStructurallyObservableByMatching [Fintype V]
    [DecidableEq V] {D : Digraph V} {S : Finset V}
    (hobs : IsStructurallyObservableByMatching D S) : structuralRankDeficiency D ≤ S.card := by
  obtain ⟨M', hM', hsub⟩ := hobs
  rw [← hM'.card_unmatchedPlus_eq_structuralRankDeficiency]; exact Finset.card_le_card hsub

/-- For $u \in \delta \mathcal{M}$, `matchingRealizationMatrix K M *ᵥ Pi.single u 1 = 0`. -/
theorem matchingRealizationMatrix_mulVec_single_of_mem_unmatchedPlus [Fintype V] [DecidableEq V]
    [Semiring K] {M : Finset (V × V)} {u : V} (hu : u ∈ unmatchedPlus M) :
    matchingRealizationMatrix K M *ᵥ Pi.single u (1 : K) = 0 := by
  ext i; have hnotMem : (u, i) ∉ M := notMem_of_mem_unmatchedPlus hu i
  simp only [Matrix.mulVec, dotProduct, matchingRealizationMatrix_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hw : w = u; · subst hw; simp [hnotMem]
  · simp [Pi.single_eq_of_ne hw]

/-- If `(matchingRealizationMatrix K M, C)` has a trivial zero-mode unobservable kernel over a
nontrivial semiring `K` and `C` is supported on `S`, then `unmatchedPlus M ⊆ S`. -/
theorem unmatchedPlus_subset_of_hasTrivialZeroModeKernel_matchingRealization [Fintype V]
    [DecidableEq V] [Semiring K] [Nontrivial K] {M : Finset (V × V)} {S : Finset V}
    {C : Matrix κ V K} (hC : IsSupportedOnSensors S C)
    (hker : HasTrivialZeroModeKernel (matchingRealizationMatrix K M) C) :
    unmatchedPlus M ⊆ S := by
  intro u hu; by_contra huS
  have hAx := matchingRealizationMatrix_mulVec_single_of_mem_unmatchedPlus (K := K) hu
  have hCx : C *ᵥ Pi.single u (1 : K) = 0 := by
    refine mulVec_eq_zero_of_isSupportedOnSensors hC fun w hw ↦ ?_
    have hne : w ≠ u := fun h ↦ huS (h ▸ hw); exact Pi.single_eq_of_ne hne 1
  have hzero := congrFun (hker (Pi.single u (1 : K)) hAx hCx) u; simp at hzero

/-- Necessity of measuring every unmatched state in $\delta \mathcal{M}$ for the matching
realization (Kalman observability form). -/
theorem unmatchedPlus_subset_of_isObservable_matchingRealization [Fintype V] [DecidableEq V]
    [CommRing K] [Nontrivial K] {M : Finset (V × V)} {S : Finset V} {C : Matrix κ V K}
    (hC : IsSupportedOnSensors S C)
    (hobs : Matrix.IsObservable (matchingRealizationMatrix K M) C) : unmatchedPlus M ⊆ S :=
  unmatchedPlus_subset_of_hasTrivialZeroModeKernel_matchingRealization hC (.of_isObservable hobs)

/-- Necessity of measuring every unmatched state in $\delta \mathcal{M}$ for the matching
realization (trajectory observability form). -/
theorem unmatchedPlus_subset_of_isTrajectoryObservable_matchingRealization [Fintype V]
    [DecidableEq V] {M : Finset (V × V)} {S : Finset V} {C : Matrix κ V ℝ}
    (hC : IsSupportedOnSensors S C)
    (hobs : Matrix.IsTrajectoryObservable (matchingRealizationMatrix ℝ M) C) :
    unmatchedPlus M ⊆ S :=
  unmatchedPlus_subset_of_hasTrivialZeroModeKernel_matchingRealization hC
    (.of_isTrajectoryObservable hobs)

/-- For a system matching `M` and `(u, v) ∈ M`, `(matchingRealizationMatrix K M *ᵥ x) v = x u`. -/
theorem matchingRealizationMatrix_mulVec_apply_of_mem [Fintype V] [DecidableEq V] [Semiring K]
    {D : Digraph V} {M : Finset (V × V)} (hM : IsSystemMatching D M) {u v : V}
    (huv : (u, v) ∈ M) (x : V → K) : (matchingRealizationMatrix K M *ᵥ x) v = x u := by
  simp only [Matrix.mulVec, dotProduct, matchingRealizationMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single u]
  · simp [huv]
  · intro w _ hne; have hnot : (w, v) ∉ M := fun hwv ↦ hne (hM.fst_eq_of_mem hwv huv); simp [hnot]
  · exact fun h ↦ False.elim (h (Finset.mem_univ u))

/-- Sufficiency of `unmatchedPlus M ⊆ S` for `HasTrivialZeroModeKernel` of
`matchingRealizationMatrix K M` and `sensorIndicatorMatrix K S`. -/
theorem hasTrivialZeroModeKernel_matchingRealizationMatrix_of_unmatchedPlus_subset [Fintype V]
    [DecidableEq V] [Semiring K] {D : Digraph V} {M : Finset (V × V)} {S : Finset V}
    (hM : IsSystemMatching D M) (hsub : unmatchedPlus M ⊆ S) :
    HasTrivialZeroModeKernel (matchingRealizationMatrix K M) (sensorIndicatorMatrix K S) := by
  intro x hAx hCx; have hxS := sensorIndicatorMatrix_mulVec_eq_zero_iff.mp hCx
  ext u; by_cases hu : u ∈ matchedPlus M
  · obtain ⟨v, huv⟩ := mem_matchedPlus.mp hu; have hv := congrFun hAx v
    rwa [matchingRealizationMatrix_mulVec_apply_of_mem hM huv x] at hv
  · exact hxS u (hsub (mem_unmatchedPlus.mpr hu))

/-- Exact equivalence for zero-mode observability of `matchingRealizationMatrix K M`:
`HasTrivialZeroModeKernel` holds if and only if `unmatchedPlus M ⊆ S`. -/
theorem hasTrivialZeroModeKernel_matchingRealizationMatrix_iff_unmatchedPlus_subset [Fintype V]
    [DecidableEq V] [Semiring K] [Nontrivial K] {D : Digraph V} {M : Finset (V × V)}
    {S : Finset V} (hM : IsSystemMatching D M) :
    HasTrivialZeroModeKernel (matchingRealizationMatrix K M) (sensorIndicatorMatrix K S) ↔
      unmatchedPlus M ⊆ S :=
  ⟨unmatchedPlus_subset_of_hasTrivialZeroModeKernel_matchingRealization
    (isSupportedOnSensors_sensorIndicatorMatrix K S),
   hasTrivialZeroModeKernel_matchingRealizationMatrix_of_unmatchedPlus_subset hM⟩

/-- Sufficiency of measuring `unmatchedPlus M` and `matchedMinus M` for full algebraic Kalman
observability of `matchingRealizationMatrix K M`. -/
theorem isObservable_matchingRealization_of_unmatchedPlus_subset
    [Fintype V] [DecidableEq V] [CommRing K] {D : Digraph V} {M : Finset (V × V)} {S : Finset V}
    (hM : IsSystemMatching D M) (hsub : unmatchedPlus M ⊆ S) (hminus : matchedMinus M ⊆ S) :
    Matrix.IsObservable (matchingRealizationMatrix K M) (sensorIndicatorMatrix K S) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx
  have h0 : sensorIndicatorMatrix K S *ᵥ x = 0 := by simpa using hx 0
  have h1 : sensorIndicatorMatrix K S *ᵥ (matchingRealizationMatrix K M *ᵥ x) = 0 := by
    have hk := hx 1; rwa [pow_one, ← Matrix.mulVec_mulVec] at hk
  have hxS := sensorIndicatorMatrix_mulVec_eq_zero_iff.mp h0
  have hAxS := sensorIndicatorMatrix_mulVec_eq_zero_iff.mp h1
  ext u; by_cases hu : u ∈ matchedPlus M
  · obtain ⟨v, huv⟩ := mem_matchedPlus.mp hu
    have hval := hAxS v (hminus (mem_matchedMinus.mpr ⟨u, huv⟩))
    rwa [matchingRealizationMatrix_mulVec_apply_of_mem hM huv x] at hval
  · exact hxS u (hsub (mem_unmatchedPlus.mpr hu))

/-- If `IsStructurallyObservableByMatching D S`, then over any semiring `K` there exists a matrix
`A : Matrix V V K` supported on `D` with `HasTrivialZeroModeKernel A (sensorIndicatorMatrix K S)`.
-/
theorem IsStructurallyObservableByMatching.exists_hasTrivialZeroModeKernel
    [Fintype V] [DecidableEq V] (K : Type*) [Semiring K] {D : Digraph V} {S : Finset V}
    (hobs : IsStructurallyObservableByMatching D S) :
    ∃ A : Matrix V V K,
      HasStructureInvariance D A ∧ HasTrivialZeroModeKernel A (sensorIndicatorMatrix K S) :=
  let ⟨M', hM', hsub⟩ := hobs
  ⟨matchingRealizationMatrix K M', hasStructureInvariance_matchingRealizationMatrix K hM'.1,
    hasTrivialZeroModeKernel_matchingRealizationMatrix_of_unmatchedPlus_subset hM'.1 hsub⟩

/-- General zero-mode unmatched-state necessity: for *any* matrix `A : Matrix V V K` over a field
`K` supported on `D` and *any* measurement matrix `C` supported on `S`, if
`HasTrivialZeroModeKernel A C` then there exists a maximum system matching `M` of `D` with
`unmatchedPlus M ⊆ S` (`IsStructurallyObservableByMatching D S`). -/
theorem isStructurallyObservableByMatching_of_hasTrivialZeroModeKernel [Fintype V] [DecidableEq V]
    [Field K] {D : Digraph V} {S : Finset V} {A : Matrix V V K} {C : Matrix κ V K}
    (hA : HasStructureInvariance D A) (hC : IsSupportedOnSensors S C)
    (hker : HasTrivialZeroModeKernel A C) : IsStructurallyObservableByMatching D S := by
  let U : Finset V := Finset.univ \ S
  let B : Matrix V U K := Matrix.of fun i j ↦ A i j.1
  have hB_inj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    let x : V → K := fun w ↦ if hw : w ∈ U then y ⟨w, hw⟩ else 0
    have hCx : C *ᵥ x = 0 := mulVec_eq_zero_of_isSupportedOnSensors hC fun w hw ↦ by
      have hwU : w ∉ U := by simp [U, hw]
      simp [x, hwU]
    have hAx : A *ᵥ x = 0 := by
      ext i
      have hi : (B *ᵥ y) i = 0 := congrFun (LinearMap.mem_ker.mp hy) i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
      have hsub : (∑ w : V, A i w * x w) = ∑ w ∈ U, A i w * x w :=
        (Finset.sum_subset (Finset.subset_univ U) fun w _ hw ↦ by simp [x, hw]).symm
      rw [hsub, ← Finset.sum_attach U]
      simpa [B, x] using hi
    have hx0 : x = 0 := hker x hAx hCx
    ext ⟨w, hw⟩
    simpa [x, hw] using congrFun hx0 w
  have hrank_B : B.rank = Fintype.card U := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hB_inj, Module.finrank_fintype_fun_eq_card]
  have hrange_BT : LinearMap.range Bᵀ.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, Matrix.rank_transpose, hrank_B, Module.finrank_fintype_fun_eq_card]
  have hspan_rows : Submodule.span K (Set.range fun i : V ↦ B i) = ⊤ := by
    rw [← hrange_BT]
    ext z; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    have hmul : ∀ c : V → K, Bᵀ *ᵥ c = ∑ i : V, c i • B i := fun c ↦ by
      ext j; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    refine ⟨fun hz ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · rw [Submodule.mem_span_range_iff_exists_fun] at hz
      obtain ⟨c, hc⟩ := hz; exact ⟨c, by rw [hmul]; exact hc⟩
    · rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨c, by rw [← hmul]; exact hc⟩
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent K (Set.range fun i : V ↦ B i)
  rw [hspan_rows] at hs_span
  let b : Module.Basis s K (U → K) :=
    Module.Basis.mk hs_indep (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span])
  have hs_fin : s.Finite := (Set.finite_range fun i : V ↦ B i).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  have hcard_s : Fintype.card s = Fintype.card U := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let e : U ≃ s := Fintype.equivOfCardEq hcard_s.symm
  have hrow_ex : ∀ u : U, ∃ i : V, B i = (e u).1 := fun u ↦ hs_sub (e u).2
  let row : U → V := fun u ↦ (hrow_ex u).choose
  have hrow_eq : ∀ u : U, B (row u) = (e u).1 := fun u ↦ (hrow_ex u).choose_spec
  have hrow_inj : Function.Injective row := by
    intro u₁ u₂ h
    have h' : (e u₁).1 = (e u₂).1 := by rw [← hrow_eq u₁, ← hrow_eq u₂, h]
    exact e.injective (Subtype.ext h')
  let Msq : Matrix U U K := Matrix.of fun u j ↦ B (row u) j
  have hMsq_rows : LinearIndependent K Msq := by
    have hfun : (fun u : U ↦ Msq u) = (fun u : U ↦ (e u).1) := funext hrow_eq
    change LinearIndependent K (fun u : U ↦ Msq u)
    rw [hfun]
    exact hs_indep.comp e e.injective
  have hdet_ne : Msq.det ≠ 0 := by
    intro hdet0
    have hdetT : Msqᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hlin : ∑ u : U, c u • Msq u = 0 := by
      ext j
      have hj := congrFun hMc j
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hj
    exact hc0 (funext (Fintype.linearIndependent_iff.mp hMsq_rows c hlin))
  rw [Matrix.det_apply] at hdet_ne
  obtain ⟨σ, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet_ne
  have hprod_ne : (∏ j : U, Msq (σ j) j) ≠ 0 := fun h0 ↦ hterm (by rw [h0, smul_zero])
  have hentry_ne : ∀ j : U, A (row (σ j)) j.1 ≠ 0 := fun j h0 ↦
    hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [Msq, B] using h0))
  let M₀ : Finset (V × V) := Finset.univ.image fun j : U ↦ (j.1, row (σ j))
  have hM₀ : IsSystemMatching D M₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
      exact hA (row (σ j)) j.1 (hentry_ne j)
    · intro e₁ h₁ e₂ h₂ hfst
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp h₂
      have hj : j₁ = j₂ := Subtype.ext hfst
      subst hj; rfl
    · intro e₁ h₁ e₂ h₂ hsnd
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp h₂
      have hj : j₁ = j₂ := σ.injective (hrow_inj hsnd)
      subst hj; rfl
  have hunm₀ : unmatchedPlus M₀ ⊆ S := by
    intro w hw
    by_contra hwS
    have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩
    exact mem_unmatchedPlus.mp hw
      (mem_matchedPlus.mpr ⟨row (σ ⟨w, hwU⟩),
        Finset.mem_image.mpr ⟨⟨w, hwU⟩, Finset.mem_univ _, rfl⟩⟩)
  obtain ⟨M, hM, hsub, _⟩ := exists_isMaxSystemMatching_unmatchedPlus_subset hM₀
  exact ⟨M, hM, hsub.trans hunm₀⟩

/-- Unmatched-state necessity for Kalman observability: if `(A, C)` is Kalman observable over a
field `K` with `HasStructureInvariance D A` and `IsSupportedOnSensors S C`, then there exists a
maximum system matching `M` of `D` whose unmatched nodes are all measured
(`unmatchedPlus M ⊆ S`). -/
theorem isStructurallyObservableByMatching_of_isObservable [Fintype V] [DecidableEq V] [Field K]
    {D : Digraph V} {S : Finset V} {A : Matrix V V K} {C : Matrix κ V K}
    (hA : HasStructureInvariance D A) (hC : IsSupportedOnSensors S C)
    (hobs : Matrix.IsObservable A C) : IsStructurallyObservableByMatching D S :=
  isStructurallyObservableByMatching_of_hasTrivialZeroModeKernel hA hC (.of_isObservable hobs)

/-- Unmatched-state necessity for continuous-time trajectory observability: if `(A, C)` is
trajectory observable over `ℝ` with `HasStructureInvariance D A` and `IsSupportedOnSensors S C`,
then there exists a maximum system matching `M` of `D` with `unmatchedPlus M ⊆ S`. -/
theorem isStructurallyObservableByMatching_of_isTrajectoryObservable [Fintype V] [DecidableEq V]
    {D : Digraph V} {S : Finset V} {A : Matrix V V ℝ} {C : Matrix κ V ℝ}
    (hA : HasStructureInvariance D A) (hC : IsSupportedOnSensors S C)
    (hobs : Matrix.IsTrajectoryObservable A C) : IsStructurallyObservableByMatching D S :=
  isStructurallyObservableByMatching_of_hasTrivialZeroModeKernel hA hC
    (.of_isTrajectoryObservable hobs)

/-- Exact zero-mode structural characterization over any field `K`: `D` is structurally observable
by matching from sensor set `S` if and only if there exists a matrix `A : Matrix V V K` supported
on `D` with `HasTrivialZeroModeKernel A (sensorIndicatorMatrix K S)`. -/
theorem isStructurallyObservableByMatching_iff_exists_hasTrivialZeroModeKernel [Fintype V]
    [DecidableEq V] (K : Type*) [Field K] {D : Digraph V} {S : Finset V} :
    IsStructurallyObservableByMatching D S ↔
      ∃ A : Matrix V V K,
        HasStructureInvariance D A ∧
          HasTrivialZeroModeKernel A (sensorIndicatorMatrix K S) :=
  ⟨fun h ↦ h.exists_hasTrivialZeroModeKernel K,
   fun ⟨_, hA, hker⟩ ↦ isStructurallyObservableByMatching_of_hasTrivialZeroModeKernel hA
     (isSupportedOnSensors_sensorIndicatorMatrix K S) hker⟩

end UnmatchedObservability

/-! ### 4. Theorem 2: Contraction Kernel & Measurement Necessity -/

section ContractionObservability
variable {V κ K : Type*}

/-- Contraction kernel existence theorem: for any maximum system matching `M` of `D`,
$u \in \delta \mathcal{M}$, and *any* matrix `A : Matrix V V K` over a field `K` satisfying
`HasStructureInvariance D A`, there exists a nonzero vector `x : V → K` supported on
`contractionFinset D M u` such that `A *ᵥ x = 0`. -/
theorem exists_ne_zero_supportedOn_contractionFinset_mulVec_eq_zero [Fintype V] [DecidableEq V]
    [Field K] {D : Digraph V} {M : Finset (V × V)} (hM : IsMaxSystemMatching D M) {u : V}
    (hu : u ∈ unmatchedPlus M) {A : Matrix V V K} (hA : HasStructureInvariance D A) :
    ∃ x : V → K, x ≠ 0 ∧ (∀ w ∉ contractionFinset D M u, x w = 0) ∧ A *ᵥ x = 0 := by
  let C_u := contractionFinset D M u; let N_u := outNeighborhoodOfContraction D M u
  let L : (C_u → K) →ₗ[K] (N_u → K) :=
    { toFun := fun y i ↦ ∑ w : C_u, A i.1 w.1 * y w
      map_add' := fun y₁ y₂ ↦ by ext i; simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by ext i; simp [Pi.smul_apply, mul_left_comm, Finset.mul_sum] }
  have hfinrank : Module.finrank K (N_u → K) < Module.finrank K (C_u → K) := by
    rw [Module.finrank_fintype_fun_eq_card K, Module.finrank_fintype_fun_eq_card K,
      Fintype.card_coe, Fintype.card_coe]; exact card_outNeighborhoodOfContraction_lt hM hu
  have hsum := L.finrank_range_add_finrank_ker
  have hrange := Submodule.finrank_le (LinearMap.range L)
  have hker_pos : 0 < Module.finrank K (LinearMap.ker L) := by omega
  have hker_exists : ∃ y ∈ LinearMap.ker L, y ≠ 0 := by
    by_contra! hbot
    rw [(Submodule.eq_bot_iff (LinearMap.ker L)).mpr hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨y, hy_ker, hy_ne⟩ := hker_exists
  let x : V → K := fun w ↦ if hw : w ∈ C_u then y ⟨w, hw⟩ else 0
  refine ⟨x, ?_, fun w hw ↦ by simp [x, C_u, hw], ?_⟩
  · intro hx; apply hy_ne; ext ⟨w, hw⟩; simpa [x, hw] using congrFun hx w
  · ext i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hi : i ∈ N_u
    · have hsum' : (∑ w : V, A i w * x w) = ∑ w ∈ C_u, A i w * x w :=
        (Finset.sum_subset (Finset.subset_univ C_u) fun w _ hw ↦ by simp [x, hw]).symm
      rw [hsum', ← Finset.sum_attach C_u]
      simpa [L, x] using congrFun (LinearMap.mem_ker.mp hy_ker) ⟨i, hi⟩
    · refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hw : w ∈ C_u
      · have hnotAdj : ¬ D.Adj w i :=
          fun hadj ↦ hi (mem_outNeighborhoodOfContraction.mpr ⟨w, hw, hadj⟩)
        rw [by_contra fun hne ↦ hnotAdj (hA i w hne), zero_mul]
      · simp [x, hw]

/-- Contraction measurement necessity (zero-mode kernel form): over a field `K`, if
`hM : IsMaxSystemMatching D M`, `hu : u ∈ unmatchedPlus M`, `hA : HasStructureInvariance D A`,
`hC : IsSupportedOnSensors S C`, and `HasTrivialZeroModeKernel A C`, then
`(contractionFinset D M u ∩ S).Nonempty`. -/
theorem nonempty_contractionFinset_inter_of_hasTrivialZeroModeKernel [Fintype V] [DecidableEq V]
    [Field K] {D : Digraph V} {M : Finset (V × V)} {S : Finset V} {A : Matrix V V K}
    {C : Matrix κ V K} (hM : IsMaxSystemMatching D M) {u : V} (hu : u ∈ unmatchedPlus M)
    (hA : HasStructureInvariance D A) (hC : IsSupportedOnSensors S C)
    (hker : HasTrivialZeroModeKernel A C) : (contractionFinset D M u ∩ S).Nonempty := by
  obtain ⟨x, hx_ne, hx_supp, hAx⟩ :=
    exists_ne_zero_supportedOn_contractionFinset_mulVec_eq_zero hM hu hA
  by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot
  exact hx_ne (hker x hAx (mulVec_eq_zero_of_isSupportedOnSensors hC fun w hw ↦ hx_supp w
    fun hwC ↦ Finset.notMem_empty w (hnot ▸ Finset.mem_inter.mpr ⟨hwC, hw⟩)))

/-- Family form of `nonempty_contractionFinset_inter_of_hasTrivialZeroModeKernel`. -/
theorem forall_mem_contractionFamily_nonempty_inter_of_hasTrivialZeroModeKernel [Fintype V]
    [DecidableEq V] [Field K] {D : Digraph V} {M : Finset (V × V)} {S : Finset V}
    {A : Matrix V V K} {C : Matrix κ V K} (hM : IsMaxSystemMatching D M)
    (hA : HasStructureInvariance D A) (hC : IsSupportedOnSensors S C)
    (hker : HasTrivialZeroModeKernel A C) : ∀ C_i ∈ contractionFamily D M, (C_i ∩ S).Nonempty := by
  intro C_i hC_i; obtain ⟨u, hu, rfl⟩ := mem_contractionFamily.mp hC_i
  exact nonempty_contractionFinset_inter_of_hasTrivialZeroModeKernel hM hu hA hC hker

/-- Contraction measurement necessity (Kalman observability form): if `(A, C)` is Kalman observable
with `HasStructureInvariance D A` and `IsSupportedOnSensors S C`, then
`(contractionFinset D M u ∩ S).Nonempty`. -/
theorem nonempty_contractionFinset_inter_of_isObservable [Fintype V] [DecidableEq V] [Field K]
    {D : Digraph V} {M : Finset (V × V)} {S : Finset V} {A : Matrix V V K} {C : Matrix κ V K}
    (hM : IsMaxSystemMatching D M) {u : V} (hu : u ∈ unmatchedPlus M)
    (hA : HasStructureInvariance D A) (hC : IsSupportedOnSensors S C)
    (hobs : Matrix.IsObservable A C) : (contractionFinset D M u ∩ S).Nonempty :=
  nonempty_contractionFinset_inter_of_hasTrivialZeroModeKernel hM hu hA hC (.of_isObservable hobs)

/-- Family contraction measurement necessity (Kalman observability form): `S` measures at least one
state node in every contraction `C_i ∈ contractionFamily D M`. -/
theorem forall_mem_contractionFamily_nonempty_inter_of_isObservable [Fintype V] [DecidableEq V]
    [Field K] {D : Digraph V} {M : Finset (V × V)} {S : Finset V} {A : Matrix V V K}
    {C : Matrix κ V K} (hM : IsMaxSystemMatching D M) (hA : HasStructureInvariance D A)
    (hC : IsSupportedOnSensors S C) (hobs : Matrix.IsObservable A C) :
    ∀ C_i ∈ contractionFamily D M, (C_i ∩ S).Nonempty :=
  forall_mem_contractionFamily_nonempty_inter_of_hasTrivialZeroModeKernel hM hA hC
    (.of_isObservable hobs)

/-- Contraction measurement necessity (trajectory observability form): over `ℝ`, if `(A, C)` is
trajectory observable with `HasStructureInvariance D A` and `IsSupportedOnSensors S C`, then
`(contractionFinset D M u ∩ S).Nonempty`. -/
theorem nonempty_contractionFinset_inter_of_isTrajectoryObservable [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset (V × V)} {S : Finset V} {A : Matrix V V ℝ} {C : Matrix κ V ℝ}
    (hM : IsMaxSystemMatching D M) {u : V} (hu : u ∈ unmatchedPlus M)
    (hA : HasStructureInvariance D A) (hC : IsSupportedOnSensors S C)
    (hobs : Matrix.IsTrajectoryObservable A C) : (contractionFinset D M u ∩ S).Nonempty :=
  nonempty_contractionFinset_inter_of_hasTrivialZeroModeKernel hM hu hA hC
    (.of_isTrajectoryObservable hobs)

/-- Family contraction measurement necessity (trajectory observability form): `S` measures at least
one state node in every contraction `C_i ∈ contractionFamily D M`. -/
theorem forall_mem_contractionFamily_nonempty_inter_of_isTrajectoryObservable [Fintype V]
    [DecidableEq V] {D : Digraph V} {M : Finset (V × V)} {S : Finset V} {A : Matrix V V ℝ}
    {C : Matrix κ V ℝ} (hM : IsMaxSystemMatching D M) (hA : HasStructureInvariance D A)
    (hC : IsSupportedOnSensors S C) (hobs : Matrix.IsTrajectoryObservable A C) :
    ∀ C_i ∈ contractionFamily D M, (C_i ∩ S).Nonempty :=
  forall_mem_contractionFamily_nonempty_inter_of_hasTrivialZeroModeKernel hM hA hC
    (.of_isTrajectoryObservable hobs)

/-- Contraction measurement necessity (structural matching form): if
`IsStructurallyObservableByMatching D S`, then `(contractionFinset D M u ∩ S).Nonempty`. -/
theorem nonempty_contractionFinset_inter_of_isStructurallyObservableByMatching [Fintype V]
    [DecidableEq V] {D : Digraph V} {M : Finset (V × V)} {S : Finset V}
    (hM : IsMaxSystemMatching D M) {u : V} (hu : u ∈ unmatchedPlus M)
    (hobs : IsStructurallyObservableByMatching D S) : (contractionFinset D M u ∩ S).Nonempty := by
  obtain ⟨M', hM', hsub⟩ := hobs
  obtain ⟨w, hw⟩ :=
    nonempty_contractionFinset_inter_unmatchedPlus_of_isSystemMatching hM hu hM'.1
  rw [Finset.mem_inter] at hw; exact ⟨w, Finset.mem_inter.mpr ⟨hw.1, hsub hw.2⟩⟩

/-- Contraction family measurement necessity (structural matching form): if
`IsStructurallyObservableByMatching D S`, then `S` intersects every `C_i ∈ contractionFamily D M`.
-/
theorem forall_mem_contractionFamily_nonempty_inter_of_isStructurallyObservableByMatching
    [Fintype V] [DecidableEq V] {D : Digraph V} {M : Finset (V × V)} {S : Finset V}
    (hM : IsMaxSystemMatching D M) (hobs : IsStructurallyObservableByMatching D S) :
    ∀ C_i ∈ contractionFamily D M, (C_i ∩ S).Nonempty := by
  intro C_i hC_i; obtain ⟨u, hu, rfl⟩ := mem_contractionFamily.mp hC_i
  exact nonempty_contractionFinset_inter_of_isStructurallyObservableByMatching hM hu hobs

end ContractionObservability

/-! ### 5. Output-Reachability Necessity -/

section OutputReachability
variable {V κ K : Type*}

/-- Every state vertex `v : V` can reach at least one measured sensor vertex `s ∈ S` along a
directed path in `D`. -/
def IsOutputReachable (D : Digraph V) (S : Finset V) : Prop :=
  ∀ v : V, ∃ s ∈ S, ReflTransGen D.Adj v s

/-- Definitional unfolding of `IsOutputReachable`. -/
lemma isOutputReachable_def (D : Digraph V) (S : Finset V) :
    IsOutputReachable D S = (∀ v : V, ∃ s ∈ S, ReflTransGen D.Adj v s) := rfl

/-- Logical equivalence unfolding `IsOutputReachable`. -/
@[simp, grind =] theorem isOutputReachable_iff {D : Digraph V} {S : Finset V} :
    IsOutputReachable D S ↔ ∀ v : V, ∃ s ∈ S, ReflTransGen D.Adj v s := .rfl

/-- Every strongly connected digraph is output-reachable from any nonempty sensor set `S`. -/
theorem isOutputReachable_of_isStronglyConnected {D : Digraph V} {S : Finset V}
    (hsc : D.IsStronglyConnected) (hS : S.Nonempty) : IsOutputReachable D S := by
  intro v; obtain ⟨s, hs⟩ := hS; exact ⟨s, hs, hsc v s⟩

private lemma pow_mulVec_single_eq_zero_of_not_reachable [Fintype V] [DecidableEq V] [CommRing K]
    {D : Digraph V} {S : Finset V} {A : Matrix V V K} (hA : HasStructureInvariance D A)
    {v : V} (hnot : ¬ ∃ s ∈ S, ReflTransGen D.Adj v s) (k : ℕ) {w : V}
    (hw : ∃ s ∈ S, ReflTransGen D.Adj w s) : ((A ^ k) *ᵥ Pi.single v (1 : K)) w = 0 := by
  induction k generalizing w with
  | zero =>
    have hne : w ≠ v := fun h ↦ hnot (h ▸ hw)
    rw [pow_zero, Matrix.one_mulVec]
    exact Pi.single_eq_of_ne (M := fun _ ↦ K) hne (1 : K)
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change ∑ j : V, A w j * ((A ^ k) *ᵥ Pi.single v (1 : K)) j = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : A w j = 0
    · rw [hij, zero_mul]
    · have hadj : D.Adj j w := hA w j hij
      obtain ⟨s, hs, hws⟩ := hw
      rw [ih ⟨s, hs, ReflTransGen.head hadj hws⟩, mul_zero]

/-- Output-reachability necessity for Kalman observability: if `(A, C)` is Kalman observable over a
nontrivial commutative ring `K` with `HasStructureInvariance D A` and `IsSupportedOnSensors S C`,
then every state node `v` can reach `S` in `D`. -/
theorem isOutputReachable_of_isObservable [Fintype V] [DecidableEq V] [CommRing K] [Nontrivial K]
    {D : Digraph V} {S : Finset V} {A : Matrix V V K} {C : Matrix κ V K}
    (hA : HasStructureInvariance D A) (hC : IsSupportedOnSensors S C)
    (hobs : Matrix.IsObservable A C) : IsOutputReachable D S := by
  intro v
  by_contra hnot
  let e_v : V → K := Pi.single v (1 : K)
  have hzero : e_v = 0 := by
    refine Matrix.isObservable_iff_forall_eq_zero.mp hobs e_v fun k ↦ ?_
    rw [← Matrix.mulVec_mulVec]
    exact mulVec_eq_zero_of_isSupportedOnSensors hC fun w hw ↦
      pow_mulVec_single_eq_zero_of_not_reachable hA hnot k ⟨w, hw, .refl⟩
  have h1 := congrFun hzero v
  simp [e_v] at h1

/-- Output-reachability necessity for continuous-time trajectory observability over `ℝ`: if
`(A, C)` is trajectory observable with `HasStructureInvariance D A` and `IsSupportedOnSensors S C`,
then every state node `v` can reach `S` in `D`. -/
theorem isOutputReachable_of_isTrajectoryObservable [Fintype V] {D : Digraph V}
    {S : Finset V} {A : Matrix V V ℝ} {C : Matrix κ V ℝ}
    (hA : HasStructureInvariance D A) (hC : IsSupportedOnSensors S C)
    (hobs : Matrix.IsTrajectoryObservable A C) : IsOutputReachable D S := by
  classical
  intro v
  by_contra hnot
  let e_v : V → ℝ := Pi.single v (1 : ℝ)
  let L : (V → ℝ) →L[ℝ] (V → ℝ) := LinearMap.toContinuousLinearMap A.mulVecLin
  let x : ℝ → V → ℝ := fun t ↦ NormedSpace.exp (t • L) e_v
  have hL_pow : ∀ (n : ℕ) (z : V → ℝ), (L ^ n) z = (A ^ n) *ᵥ z := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [pow_succ', pow_succ']
      change L ((L ^ n) z) = _
      rw [ih, ← Matrix.mulVec_mulVec]
      rfl
  have hderiv : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t := fun t ↦ by
    have hE := hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t
    have hcomp := HasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.apply ℝ (V → ℝ) e_v).hasFDerivAt) hE
    simpa [x, L, Function.comp_def] using hcomp
  have hCx : ∀ t : ℝ, C *ᵥ x t = 0 := fun t ↦ by
    refine mulVec_eq_zero_of_isSupportedOnSensors hC fun w hw ↦ ?_
    let ev : ((V → ℝ) →L[ℝ] (V → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) w).comp
        (ContinuousLinearMap.apply ℝ (V → ℝ) e_v)
    have hsum := ev.hasSum (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • L))
    have hterm : ∀ n : ℕ, ev (NormedSpace.expSeries ℝ ((V → ℝ) →L[ℝ] (V → ℝ)) n fun _ ↦ t • L) =
        0 := fun n ↦ by
      rw [NormedSpace.expSeries_apply_eq, smul_pow, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change (n.factorial : ℝ)⁻¹ * (t ^ n * ((L ^ n) e_v w)) = 0
      rw [hL_pow n e_v, pow_mulVec_single_eq_zero_of_not_reachable hA hnot n ⟨w, hw, .refl⟩,
        mul_zero, mul_zero]
    have hsum0 : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (ev (NormedSpace.exp (t • L))) := by
      simpa only [hterm] using hsum
    exact hsum0.unique hasSum_zero
  have hx0 : x 0 = 0 := Matrix.isTrajectoryObservable_iff.mp hobs x hderiv hCx 0
  have h1 : x 0 v = 0 := congrFun hx0 v
  simp [x, e_v] at h1

end OutputReachability

end Papers.arxiv_2105_10641
