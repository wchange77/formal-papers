module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar
   Mulagaleti, Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva,
   "Configuration-Constrained Tube MPC for Tracking", arXiv:2405.03629,
   https://arxiv.org/abs/2405.03629, DOI: https://doi.org/10.1109/LCSYS.2024.3408750. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Filippo Badalamenti, Sampath Kumar Mulagaleti,
Alberto Bemporad, Boris Houska, Mario Eduardo Villanueva, "Configuration-Constrained Tube MPC for
Tracking", arXiv:2405.03629 (v1), https://arxiv.org/abs/2405.03629, DOI:
10.1109/LCSYS.2024.3408750. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import Papers.arxiv_2405_03629.TrackingMPC

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Implemented Single-QP CCTMPC Formulation, Problem Equivalences, and Control Law

Formalization of the end of Section 3.2 and Section 3.3.1 of Filippo Badalamenti, Sampath Kumar
Mulagaleti, Alberto Bemporad,
Boris Houska, and Mario Eduardo Villanueva, *Configuration-Constrained Tube MPC for Tracking*
(`arXiv:2405.03629v1`):

1. **Implemented single-QP CCTMPC problem**:
   - Feasibility predicate `IsFeasibleImplementedCCTMPC`, objective `implementedCCTMPCObj`,
     feasible set `implementedCCTMPCFeasibleSet`, optimal value `implementedCCTMPCValue`
     ($\mathcal{C}^*(x, r)$), minimizer predicate `IsOptimalImplementedCCTMPC`, and lower bound
     $\mathcal{C}_{\mathrm{o}}(r) \le \mathrm{implementedCCTMPCObj}$.
2. **Exact feasibility and optimal-value equivalences of Problems (9), (11), and (19)**:
   - Feasibility equivalences `exists_isFeasibleImplementedCCTMPC_iff_isFeasibleCostToTravelCCTMPC`
     and `isFeasibleTrackingCCTMPC_of_isFeasibleImplementedCCTMPC`.
   - Two-sided optimal-value equalities `implementedCCTMPCValue_eq_costToTravelCCTMPCValue` and
     `trackingCCTMPCValue_eq_implementedCCTMPCValue` showing that Problems `\label{eq:CCTMPC_new}`
     (with contractive terminal ingredients), and
     `\label{eq:CCTMPC_implemented}` share the same optimal value $\mathcal{C}^*(x, r)$.
3. **Vertex convex-combination control law**:
   - Simplex weight predicate `IsSimplexWeight`, vertex convex-combination representation
     `IsVertexConvexComb`, existence `exists_isVertexConvexComb_of_mem_configPolytope`,
     minimum-norm weight QP objective `simplexWeightNormSq`, optimality predicate
     `IsOptimalVertexWeight`, and existence and uniqueness of the minimum-norm weight vector
     `existsUnique_isOptimalVertexWeight_of_mem_configPolytope`.
   - Closed-loop vertex feedback control law `mpcControlLaw`
     ($\mu(x, r) := \sum_{j=1}^v \lambda_j(x, r) U_j u_0^*(x, r)$), closed-loop state transition
     `closedLoopNextState`, output `closedLoopOutput`, and one-step robust tube containment
     `mpcControlLaw_mem_and_closedLoopNextState_mem_configPolytope`.

## Main declarations

- `Papers.arxiv_2405_03629.IsFeasibleImplementedCCTMPC`,
  `Papers.arxiv_2405_03629.implementedCCTMPCObj`,
  `Papers.arxiv_2405_03629.implementedCCTMPCFeasibleSet`,
  `Papers.arxiv_2405_03629.implementedCCTMPCValue`,
  `Papers.arxiv_2405_03629.IsOptimalImplementedCCTMPC`,
  `Papers.arxiv_2405_03629.implementedCCTMPCValue_eq_of_isOptimalImplementedCCTMPC`,
  `Papers.arxiv_2405_03629.optimalRCIValue_le_implementedCCTMPCObj`.
- `Papers.arxiv_2405_03629.trackingCCTMPCFeasibleSet`,
  `Papers.arxiv_2405_03629.trackingCCTMPCValue`,
  `Papers.arxiv_2405_03629.costToTravelCCTMPCFeasibleSet`,
  `Papers.arxiv_2405_03629.costToTravelCCTMPCValue`,
  `Papers.arxiv_2405_03629.exists_isFeasibleImplementedCCTMPC_iff_isFeasibleCostToTravelCCTMPC`,
  `Papers.arxiv_2405_03629.costToTravelCCTMPCObj_le_implementedCCTMPCObj`,
  `Papers.arxiv_2405_03629.implementedCCTMPCValue_eq_costToTravelCCTMPCValue`,
  `Papers.arxiv_2405_03629.trackingCCTMPCValue_eq_implementedCCTMPCValue`.
- `Papers.arxiv_2405_03629.IsSimplexWeight`,
  `Papers.arxiv_2405_03629.IsVertexConvexComb`,
  `Papers.arxiv_2405_03629.exists_isVertexConvexComb_of_mem_configPolytope`,
  `Papers.arxiv_2405_03629.simplexWeightNormSq`,
  `Papers.arxiv_2405_03629.IsOptimalVertexWeight`,
  `Papers.arxiv_2405_03629.existsUnique_isOptimalVertexWeight_of_mem_configPolytope`,
  `Papers.arxiv_2405_03629.mpcControlLaw`,
  `Papers.arxiv_2405_03629.closedLoopNextState`,
  `Papers.arxiv_2405_03629.closedLoopOutput`,
  `Papers.arxiv_2405_03629.mpcControlLaw_mem_and_closedLoopNextState_mem_configPolytope`.

## Source correspondence

In `cctmpc_t.tex`:
- `\label{eq:CCTMPC_implemented}`: `IsFeasibleImplementedCCTMPC`, `implementedCCTMPCObj`,
  `implementedCCTMPCFeasibleSet`, `implementedCCTMPCValue`, `IsOptimalImplementedCCTMPC`,
  `implementedCCTMPCValue_eq_of_isOptimalImplementedCCTMPC`,
  `optimalRCIValue_le_implementedCCTMPCObj`,
  `exists_isFeasibleImplementedCCTMPC_iff_isFeasibleCostToTravelCCTMPC`,
  `costToTravelCCTMPCObj_le_implementedCCTMPCObj`,
  `implementedCCTMPCValue_eq_costToTravelCCTMPCValue`,
  `trackingCCTMPCValue_eq_implementedCCTMPCValue`.
- `\label{eq:MPC_control_law}`: `IsSimplexWeight`, `IsVertexConvexComb`,
  `exists_isVertexConvexComb_of_mem_configPolytope`, `simplexWeightNormSq`,
  `IsOptimalVertexWeight`, `existsUnique_isOptimalVertexWeight_of_mem_configPolytope`,
  `mpcControlLaw`, `closedLoopNextState`, `closedLoopOutput`,
  `mpcControlLaw_mem_and_closedLoopNextState_mem_configPolytope`.

## Formalization Notes

None in `\label{eq:CCTMPC_implemented}` or `\label{eq:MPC_control_law}`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2405_03629

/-! ## Section 3.2.2: Implemented Single-QP CCTMPC Formulation and Equivalences -/

section ImplementedCCTMPC

variable {p v e m n_x n_u n_z : Type*}
variable [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype v]

/-- Feasibility predicate for the implemented single-QP CCTMPC problem:
$F x \le y_0$, $(y_{\mathrm{s}}, u_{\mathrm{s}}, y_{\mathrm{s}}) \in \mathbb{S}$,
$(y_k, u_k, y_{k+1}) \in \mathbb{S}$ for all $0 \le k < N$, and
$(y_N, u_N, \gamma y_N + (1 - \gamma) y_{\mathrm{s}}) \in \mathbb{S}$. -/
def IsFeasibleImplementedCCTMPC
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) : Prop :=
  F *ᵥ x ≤ y 0 ∧
    (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧
    (∀ k < N, (y k, u k, y (k + 1)) ∈ transitionSet A B F E V U d 𝒳 𝒰) ∧
    (y N, u N, contractTarget γ (y N) y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰

/-- Definitional expansion of `IsFeasibleImplementedCCTMPC`. -/
theorem isFeasibleImplementedCCTMPC_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x y u y_s u_s =
      (F *ᵥ x ≤ y 0 ∧
        (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧
        (∀ k < N, (y k, u k, y (k + 1)) ∈ transitionSet A B F E V U d 𝒳 𝒰) ∧
        (y N, u N, contractTarget γ (y N) y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰) := by
  unfold IsFeasibleImplementedCCTMPC; rfl

@[simp, grind =]
lemma isFeasibleImplementedCCTMPC_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {γ : ℝ} {N : ℕ} {x : n_x → ℝ}
    {y : ℕ → m → ℝ} {u : ℕ → v × n_u → ℝ}
    {y_s : m → ℝ} {u_s : v × n_u → ℝ} :
    IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x y u y_s u_s ↔
      F *ᵥ x ≤ y 0 ∧
        (y_s, u_s, y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧
        (∀ k < N, (y k, u k, y (k + 1)) ∈ transitionSet A B F E V U d 𝒳 𝒰) ∧
        (y N, u N, contractTarget γ (y N) y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 := Iff.rfl

/-- Objective function
$\ell(y_{\mathrm{s}}, u_{\mathrm{s}}, r) +
  \sum_{k=0}^{N-1} \|(y_k - y_{\mathrm{s}}, u_k - u_{\mathrm{s}})\|_Q^2 +
  \|(y_N - y_{\mathrm{s}}, u_N - u_{\mathrm{s}})\|_P^2$
of the implemented single-QP CCTMPC problem. -/
def implementedCCTMPCObj
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (N : ℕ) (r : n_z → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) : ℝ :=
  ℓ y_s u_s r +
    (∑ k ∈ Finset.range N, trackingStageCost Q (y k) (u k) y_s u_s) +
    trackingStageCost P (y N) (u N) y_s u_s

/-- Definitional expansion of `implementedCCTMPCObj`. -/
theorem implementedCCTMPCObj_def
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (N : ℕ) (r : n_z → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    implementedCCTMPCObj ℓ P Q N r y u y_s u_s =
      ℓ y_s u_s r +
        (∑ k ∈ Finset.range N, trackingStageCost Q (y k) (u k) y_s u_s) +
        trackingStageCost P (y N) (u N) y_s u_s := by
  unfold implementedCCTMPCObj; rfl

/-- Set of feasible decision tuples $(\mathbf{y}, \mathbf{u}, y_{\mathrm{s}}, u_{\mathrm{s}})$ for
the implemented single-QP CCTMPC problem at state $x$. -/
def implementedCCTMPCFeasibleSet
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) :
    Set ((ℕ → m → ℝ) × (ℕ → v × n_u → ℝ) × (m → ℝ) × (v × n_u → ℝ)) :=
  {sol | IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x
    sol.1 sol.2.1 sol.2.2.1 sol.2.2.2}

/-- Definitional expansion of `implementedCCTMPCFeasibleSet`. -/
theorem implementedCCTMPCFeasibleSet_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) :
    implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x =
      {sol | IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x
        sol.1 sol.2.1 sol.2.2.1 sol.2.2.2} := by
  unfold implementedCCTMPCFeasibleSet; rfl

/-- Optimal value $\mathcal{C}^*(x, r)$ of the implemented single-QP CCTMPC problem. -/
noncomputable def implementedCCTMPCValue
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) (r : n_z → ℝ) : ℝ :=
  sInf ((fun sol : (ℕ → m → ℝ) × (ℕ → v × n_u → ℝ) × (m → ℝ) × (v × n_u → ℝ) ↦
      implementedCCTMPCObj ℓ P Q N r sol.1 sol.2.1 sol.2.2.1 sol.2.2.2) ''
    implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x)

/-- Definitional expansion of `implementedCCTMPCValue`. -/
theorem implementedCCTMPCValue_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) (r : n_z → ℝ) :
    implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r =
      sInf ((fun sol : (ℕ → m → ℝ) × (ℕ → v × n_u → ℝ) × (m → ℝ) × (v × n_u → ℝ) ↦
          implementedCCTMPCObj ℓ P Q N r sol.1 sol.2.1 sol.2.2.1 sol.2.2.2) ''
        implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x) := by
  unfold implementedCCTMPCValue; rfl

/-- Predicate stating that $(\mathbf{y}^*, \mathbf{u}^*, y_{\mathrm{s}}^*, u_{\mathrm{s}}^*)$ is a
minimizer of the implemented single-QP CCTMPC problem at $(x, r)$. -/
def IsOptimalImplementedCCTMPC
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) (r : n_z → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) : Prop :=
  IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x y u y_s u_s ∧
    ∀ y' u' y_s' u_s',
      IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x y' u' y_s' u_s' →
        implementedCCTMPCObj ℓ P Q N r y u y_s u_s ≤
          implementedCCTMPCObj ℓ P Q N r y' u' y_s' u_s'

/-- Definitional expansion of `IsOptimalImplementedCCTMPC`. -/
theorem isOptimalImplementedCCTMPC_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) (r : n_z → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ)
    (y_s : m → ℝ) (u_s : v × n_u → ℝ) :
    IsOptimalImplementedCCTMPC A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r y u y_s u_s =
      (IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x y u y_s u_s ∧
        ∀ y' u' y_s' u_s',
          IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x y' u' y_s' u_s' →
            implementedCCTMPCObj ℓ P Q N r y u y_s u_s ≤
              implementedCCTMPCObj ℓ P Q N r y' u' y_s' u_s') := by
  unfold IsOptimalImplementedCCTMPC; rfl

/-- If $(\mathbf{y}^*, \mathbf{u}^*, y_{\mathrm{s}}^*, u_{\mathrm{s}}^*)$ is a minimizer of the
implemented CCTMPC problem at $(x, r)$, then $\mathcal{C}^*(x, r)$ equals its objective value. -/
theorem implementedCCTMPCValue_eq_of_isOptimalImplementedCCTMPC
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    {γ : ℝ} {N : ℕ} {x : n_x → ℝ} {r : n_z → ℝ}
    {y : ℕ → m → ℝ} {u : ℕ → v × n_u → ℝ}
    {y_s : m → ℝ} {u_s : v × n_u → ℝ}
    (hopt : IsOptimalImplementedCCTMPC A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r y u y_s u_s) :
    implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r =
      implementedCCTMPCObj ℓ P Q N r y u y_s u_s := by
  rw [implementedCCTMPCValue_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨implementedCCTMPCObj ℓ P Q N r y u y_s u_s, ?_⟩
      ⟨(y, u, y_s, u_s), hopt.1, rfl⟩
    rintro _ ⟨⟨y', u', y_s', u_s'⟩, hfeas', rfl⟩
    exact hopt.2 y' u' y_s' u_s' hfeas'
  · refine le_csInf ⟨_, ⟨(y, u, y_s, u_s), hopt.1, rfl⟩⟩ ?_
    rintro _ ⟨⟨y', u', y_s', u_s'⟩, hfeas', rfl⟩
    exact hopt.2 y' u' y_s' u_s' hfeas'

/-- When $P \succeq 0$, $Q \succeq 0$, and $\ell(\cdot, \cdot, r)$ is bounded below on
`rciParameterSet`, every feasible point $(\mathbf{y}, \mathbf{u}, y_{\mathrm{s}}, u_{\mathrm{s}})$
satisfies $\mathcal{C}_{\mathrm{o}}(r) \le \ell(y_{\mathrm{s}}, u_{\mathrm{s}}, r) \le
\mathrm{implementedCCTMPCObj}$. -/
theorem optimalRCIValue_le_implementedCCTMPCObj
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    {γ : ℝ} {N : ℕ} {x : n_x → ℝ} {r : n_z → ℝ}
    (hbdd : BddBelow ((fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r) ''
      rciParameterSet A B F E V U d 𝒳 𝒰))
    {y : ℕ → m → ℝ} {u : ℕ → v × n_u → ℝ}
    {y_s : m → ℝ} {u_s : v × n_u → ℝ}
    (hfeas : IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x y u y_s u_s) :
    optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r ≤
      implementedCCTMPCObj ℓ P Q N r y u y_s u_s := by
  have hℓ : optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r ≤ ℓ y_s u_s r := by
    rw [optimalRCIValue_def]
    exact csInf_le hbdd ⟨(y_s, u_s), mem_rciParameterSet_iff.mpr hfeas.2.1, rfl⟩
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, trackingStageCost Q (y k) (u k) y_s u_s :=
    Finset.sum_nonneg fun k _ ↦ trackingStageCost_nonneg hQ (y k) (u k) y_s u_s
  have hterm : 0 ≤ trackingStageCost P (y N) (u N) y_s u_s :=
    trackingStageCost_nonneg hP (y N) (u N) y_s u_s
  rw [implementedCCTMPCObj_def]
  linarith

/-! ### Exact Feasibility and Optimal-Value Equivalences of Problems (9), (11), and (19) -/

/-- Feasible set for the reference-tracking CCTMPC problem with implicit contractive terminal set
$\mathbb{T}(y_{\mathrm{s}}, u_{\mathrm{s}})$. -/
def trackingCCTMPCFeasibleSet
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) :
    Set ((ℕ → m → ℝ) × (ℕ → v × n_u → ℝ) × (m → ℝ) × (v × n_u → ℝ)) :=
  {sol | IsFeasibleTrackingCCTMPC A B F E V U d 𝒳 𝒰
    (fun y_s _ ↦ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s) N x
    sol.1 sol.2.1 sol.2.2.1 sol.2.2.2}

/-- Definitional expansion of `trackingCCTMPCFeasibleSet`. -/
theorem trackingCCTMPCFeasibleSet_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) :
    trackingCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x =
      {sol | IsFeasibleTrackingCCTMPC A B F E V U d 𝒳 𝒰
        (fun y_s _ ↦ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s) N x
        sol.1 sol.2.1 sol.2.2.1 sol.2.2.2} := by
  unfold trackingCCTMPCFeasibleSet; rfl

/-- Optimal value of the reference-tracking CCTMPC problem with contractive terminal cost
$\mathrm{M}$ and implicit terminal set $\mathbb{T}$. -/
noncomputable def trackingCCTMPCValue
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) (r : n_z → ℝ) : ℝ :=
  sInf ((fun sol : (ℕ → m → ℝ) × (ℕ → v × n_u → ℝ) × (m → ℝ) × (v × n_u → ℝ) ↦
      trackingCCTMPCObj ℓ Q
        (terminalCost A B F E V U d 𝒳 𝒰 P γ) N r sol.1 sol.2.1 sol.2.2.1 sol.2.2.2) ''
    trackingCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x)

/-- Definitional expansion of `trackingCCTMPCValue`. -/
theorem trackingCCTMPCValue_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) (r : n_z → ℝ) :
    trackingCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r =
      sInf ((fun sol : (ℕ → m → ℝ) × (ℕ → v × n_u → ℝ) × (m → ℝ) × (v × n_u → ℝ) ↦
          trackingCCTMPCObj ℓ Q
            (terminalCost A B F E V U d 𝒳 𝒰 P γ) N r sol.1 sol.2.1 sol.2.2.1 sol.2.2.2) ''
        trackingCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x) := by
  unfold trackingCCTMPCValue; rfl

/-- Feasible set for the cost-to-travel CCTMPC reformulation at state $x$. -/
def costToTravelCCTMPCFeasibleSet
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) :
    Set ((ℕ → m → ℝ) × (m → ℝ) × (v × n_u → ℝ)) :=
  {sol | IsFeasibleCostToTravelCCTMPC A B F E V U d 𝒳 𝒰 γ N x sol.1 sol.2.1 sol.2.2}

/-- Definitional expansion of `costToTravelCCTMPCFeasibleSet`. -/
theorem costToTravelCCTMPCFeasibleSet_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) :
    costToTravelCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x =
      {sol | IsFeasibleCostToTravelCCTMPC A B F E V U d 𝒳 𝒰 γ N x sol.1 sol.2.1 sol.2.2} := by
  unfold costToTravelCCTMPCFeasibleSet; rfl

/-- Optimal value of the cost-to-travel CCTMPC reformulation at $(x, r)$. -/
noncomputable def costToTravelCCTMPCValue
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) (r : n_z → ℝ) : ℝ :=
  sInf ((fun sol : (ℕ → m → ℝ) × (m → ℝ) × (v × n_u → ℝ) ↦
      costToTravelCCTMPCObj A B F E V U d 𝒳 𝒰 ℓ P Q γ N r sol.1 sol.2.1 sol.2.2) ''
    costToTravelCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x)

/-- Definitional expansion of `costToTravelCCTMPCValue`. -/
theorem costToTravelCCTMPCValue_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ)
    (γ : ℝ) (N : ℕ) (x : n_x → ℝ) (r : n_z → ℝ) :
    costToTravelCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r =
      sInf ((fun sol : (ℕ → m → ℝ) × (m → ℝ) × (v × n_u → ℝ) ↦
          costToTravelCCTMPCObj A B F E V U d 𝒳 𝒰 ℓ P Q γ N r sol.1 sol.2.1 sol.2.2) ''
        costToTravelCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x) := by
  unfold costToTravelCCTMPCValue; rfl

/-- Feasibility equivalence between the implemented single-QP CCTMPC problem and the
cost-to-travel reformulation: a tube sequence $(\mathbf{y}, y_{\mathrm{s}}, u_{\mathrm{s}})$ is
feasible for the cost-to-travel reformulation if and only if there exists a vertex control sequence
$\mathbf{u}$ making $(\mathbf{y}, \mathbf{u}, y_{\mathrm{s}}, u_{\mathrm{s}})$ feasible for the
implemented single-QP problem. -/
theorem exists_isFeasibleImplementedCCTMPC_iff_isFeasibleCostToTravelCCTMPC
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {γ : ℝ} {N : ℕ} {x : n_x → ℝ}
    {y : ℕ → m → ℝ} {y_s : m → ℝ} {u_s : v × n_u → ℝ} :
    (∃ u : ℕ → v × n_u → ℝ,
      IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x y u y_s u_s) ↔
      IsFeasibleCostToTravelCCTMPC A B F E V U d 𝒳 𝒰 γ N x y y_s u_s := by
  rw [isFeasibleCostToTravelCCTMPC_def]
  constructor
  · rintro ⟨u, hx, hs, hstep, hN⟩
    exact ⟨hx, hs, mem_implicitTerminalSet_iff.mpr ⟨u N, hN⟩,
      fun k hk ↦ isFeasibleCostToTravel_iff.mpr ⟨u k, hstep k hk⟩⟩
  · rintro ⟨hx, hs, hyN, hstep⟩
    obtain ⟨u_N, hu_N⟩ := mem_implicitTerminalSet_iff.mp hyN
    have hstep' : ∀ k < N, ∃ u_k, (y k, u_k, y (k + 1)) ∈ transitionSet A B F E V U d 𝒳 𝒰 :=
      fun k hk ↦ isFeasibleCostToTravel_iff.mp (hstep k hk)
    classical
    refine ⟨fun k ↦
      if hk : k < N then (hstep' k hk).choose
      else if k = N then u_N else 0, hx, hs, ?_, ?_⟩
    · intro k hk
      simp only [hk, ↓reduceDIte]
      exact (hstep' k hk).choose_spec
    · have hN_not_lt : ¬ N < N := lt_irrefl N
      simp only [hN_not_lt, ↓reduceDIte, ↓reduceIte]
      exact hu_N

/-- Every feasible solution of the implemented single-QP CCTMPC problem is also feasible for the
reference-tracking CCTMPC problem with implicit terminal set $\mathbb{T}$, with
$\mathrm{trackingCCTMPCObj} \le \mathrm{implementedCCTMPCObj}$. -/
theorem isFeasibleTrackingCCTMPC_of_isFeasibleImplementedCCTMPC
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hP : P.PosSemidef)
    {γ : ℝ} {N : ℕ} {x : n_x → ℝ} {r : n_z → ℝ}
    {y : ℕ → m → ℝ} {u : ℕ → v × n_u → ℝ}
    {y_s : m → ℝ} {u_s : v × n_u → ℝ}
    (hfeas : IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x y u y_s u_s) :
    IsFeasibleTrackingCCTMPC A B F E V U d 𝒳 𝒰
        (fun y_s _ ↦ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s) N x y u y_s u_s ∧
      trackingCCTMPCObj ℓ Q (terminalCost A B F E V U d 𝒳 𝒰 P γ) N r y u y_s u_s ≤
        implementedCCTMPCObj ℓ P Q N r y u y_s u_s := by
  rcases hfeas with ⟨hx, hs, hstep, hN⟩
  refine ⟨isFeasibleTrackingCCTMPC_iff.mpr
    ⟨hx, hs, mem_implicitTerminalSet_iff.mpr ⟨u N, hN⟩, hstep⟩, ?_⟩
  have hterm :
      terminalCost A B F E V U d 𝒳 𝒰 P γ (y N) y_s u_s ≤
        trackingStageCost P (y N) (u N) y_s u_s :=
    terminalCost_le_of_mem_terminalControlSet hP (mem_terminalControlSet_iff.mpr hN) u_s
  rw [trackingCCTMPCObj_def, implementedCCTMPCObj_def]
  linarith

/-- Every feasible solution $(\mathbf{y}, \mathbf{u}, y_{\mathrm{s}}, u_{\mathrm{s}})$ of the
reference-tracking CCTMPC problem with implicit terminal set $\mathbb{T}$ yields a feasible
solution $(\mathbf{y}, y_{\mathrm{s}}, u_{\mathrm{s}})$ of the cost-to-travel reformulation with
$\mathrm{costToTravelCCTMPCObj} \le \mathrm{trackingCCTMPCObj}$. -/
theorem isFeasibleCostToTravelCCTMPC_of_isFeasibleTrackingCCTMPC
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ} (hQ : Q.PosSemidef)
    {γ : ℝ} {N : ℕ} {x : n_x → ℝ} {r : n_z → ℝ}
    {y : ℕ → m → ℝ} {u : ℕ → v × n_u → ℝ}
    {y_s : m → ℝ} {u_s : v × n_u → ℝ}
    (hfeas : IsFeasibleTrackingCCTMPC A B F E V U d 𝒳 𝒰
      (fun y_s _ ↦ implicitTerminalSet A B F E V U d 𝒳 𝒰 γ y_s) N x y u y_s u_s) :
    IsFeasibleCostToTravelCCTMPC A B F E V U d 𝒳 𝒰 γ N x y y_s u_s ∧
      costToTravelCCTMPCObj A B F E V U d 𝒳 𝒰 ℓ P Q γ N r y y_s u_s ≤
        trackingCCTMPCObj ℓ Q (terminalCost A B F E V U d 𝒳 𝒰 P γ) N r y u y_s u_s := by
  rw [isFeasibleTrackingCCTMPC_iff] at hfeas
  rcases hfeas with ⟨hx, hs, hyN, hstep⟩
  refine ⟨?_, ?_⟩
  · rw [isFeasibleCostToTravelCCTMPC_def]
    exact ⟨hx, hs, hyN, fun k hk ↦ isFeasibleCostToTravel_iff.mpr ⟨u k, hstep k hk⟩⟩
  · have hsum :
        horizonCostToTravel A B F E V U d 𝒳 𝒰 Q N y y_s u_s ≤
          ∑ k ∈ Finset.range N, trackingStageCost Q (y k) (u k) y_s u_s := by
      rw [horizonCostToTravel_def]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      exact costToTravel_le_of_mem_transitionSet hQ (hstep k (Finset.mem_range.mp hk)) y_s u_s
    rw [costToTravelCCTMPCObj_def, trackingCCTMPCObj_def]
    linarith

/-- For every feasible solution $(\mathbf{y}, \mathbf{u}, y_{\mathrm{s}}, u_{\mathrm{s}})$ of the
implemented single-QP CCTMPC problem, the cost-to-travel reformulation objective bounds the
implemented single-QP objective from below. -/
theorem costToTravelCCTMPCObj_le_implementedCCTMPCObj
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    {γ : ℝ} {N : ℕ} {x : n_x → ℝ} {r : n_z → ℝ}
    {y : ℕ → m → ℝ} {u : ℕ → v × n_u → ℝ}
    {y_s : m → ℝ} {u_s : v × n_u → ℝ}
    (hfeas : IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x y u y_s u_s) :
    costToTravelCCTMPCObj A B F E V U d 𝒳 𝒰 ℓ P Q γ N r y y_s u_s ≤
      implementedCCTMPCObj ℓ P Q N r y u y_s u_s := by
  have h1 := isFeasibleTrackingCCTMPC_of_isFeasibleImplementedCCTMPC (ℓ := ℓ) (Q := Q) (r := r)
    hP hfeas
  have h2 := isFeasibleCostToTravelCCTMPC_of_isFeasibleTrackingCCTMPC (ℓ := ℓ) (P := P) (r := r)
    hQ h1.1
  exact h2.2.trans h1.2

/-- Exact two-sided optimal-value equivalence between the implemented single-QP CCTMPC problem
and the cost-to-travel reformulation. -/
theorem implementedCCTMPCValue_eq_costToTravelCCTMPCValue
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    {γ : ℝ} {N : ℕ} {x : n_x → ℝ} {r : n_z → ℝ}
    (hbdd : BddBelow ((fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r) ''
      rciParameterSet A B F E V U d 𝒳 𝒰)) :
    implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r =
      costToTravelCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r := by
  have hne_iff :
      (implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty ↔
        (costToTravelCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty := by
    constructor
    · rintro ⟨⟨y, u, y_s, u_s⟩, hfeas⟩
      exact ⟨(y, y_s, u_s),
        exists_isFeasibleImplementedCCTMPC_iff_isFeasibleCostToTravelCCTMPC.mp ⟨u, hfeas⟩⟩
    · rintro ⟨⟨y, y_s, u_s⟩, hfeas⟩
      obtain ⟨u, hu⟩ :=
        exists_isFeasibleImplementedCCTMPC_iff_isFeasibleCostToTravelCCTMPC.mpr hfeas
      exact ⟨(y, u, y_s, u_s), hu⟩
  by_cases hne : (costToTravelCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty
  · have hne_impl : (implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty :=
      hne_iff.mpr hne
    have hbdd_impl :
        BddBelow ((fun sol : (ℕ → m → ℝ) × (ℕ → v × n_u → ℝ) × (m → ℝ) × (v × n_u → ℝ) ↦
            implementedCCTMPCObj ℓ P Q N r sol.1 sol.2.1 sol.2.2.1 sol.2.2.2) ''
          implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x) := by
      refine ⟨optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r, ?_⟩
      rintro _ ⟨⟨y, u, y_s, u_s⟩, hfeas, rfl⟩
      exact optimalRCIValue_le_implementedCCTMPCObj hP hQ hbdd hfeas
    have hbdd_ctt :
        BddBelow ((fun sol : (ℕ → m → ℝ) × (m → ℝ) × (v × n_u → ℝ) ↦
            costToTravelCCTMPCObj A B F E V U d 𝒳 𝒰 ℓ P Q γ N r sol.1 sol.2.1 sol.2.2) ''
          costToTravelCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x) := by
      refine ⟨optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r, ?_⟩
      rintro _ ⟨⟨y, y_s, u_s⟩, hfeas, rfl⟩
      rw [costToTravelCCTMPCFeasibleSet_def, Set.mem_ofPred_eq,
        isFeasibleCostToTravelCCTMPC_def] at hfeas
      have hℓ : optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r ≤ ℓ y_s u_s r := by
        rw [optimalRCIValue_def]
        exact csInf_le hbdd ⟨(y_s, u_s), mem_rciParameterSet_iff.mpr hfeas.2.1, rfl⟩
      have hV : 0 ≤ horizonCostToTravel A B F E V U d 𝒳 𝒰 Q N y y_s u_s := by
        rw [horizonCostToTravel_def]
        exact Finset.sum_nonneg fun k _ ↦ costToTravel_nonneg hQ (y k) (y (k + 1)) y_s u_s
      have hM : 0 ≤ terminalCost A B F E V U d 𝒳 𝒰 P γ (y N) y_s u_s :=
        terminalCost_nonneg hP γ (y N) y_s u_s
      dsimp only
      rw [costToTravelCCTMPCObj_def]
      linarith
    refine le_antisymm ?_ ?_
    · rw [costToTravelCCTMPCValue_def]
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨⟨y, y_s, u_s⟩, hfeas, rfl⟩
      rw [costToTravelCCTMPCFeasibleSet_def, Set.mem_ofPred_eq,
        isFeasibleCostToTravelCCTMPC_def] at hfeas
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := ε / ((N : ℝ) + 1)
      have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hδ_pos : 0 < δ := div_pos hε hN1_pos
      have hstep_eps : ∀ k < N, ∃ u_k : v × n_u → ℝ,
          (y k, u_k, y (k + 1)) ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧
            trackingStageCost Q (y k) u_k y_s u_s <
              costToTravel A B F E V U d 𝒳 𝒰 Q (y k) (y (k + 1)) y_s u_s + δ := by
        intro k hk
        have hlt :
            sInf ((fun u ↦ trackingStageCost Q (y k) u y_s u_s) ''
              costToTravelControlSet A B F E V U d 𝒳 𝒰 (y k) (y (k + 1))) <
              costToTravel A B F E V U d 𝒳 𝒰 Q (y k) (y (k + 1)) y_s u_s + δ := by
          rw [← costToTravel_def]
          linarith
        have hne_k : (costToTravelControlSet A B F E V U d 𝒳 𝒰 (y k) (y (k + 1))).Nonempty := by
          rw [← isFeasibleCostToTravel_def]
          exact hfeas.2.2.2 k hk
        obtain ⟨_, ⟨u_k, hu_k, rfl⟩, hlt_k⟩ := exists_lt_of_csInf_lt (hne_k.image _) hlt
        exact ⟨u_k, mem_costToTravelControlSet_iff.mp hu_k, hlt_k⟩
      have hterm_eps : ∃ u_N : v × n_u → ℝ,
          (y N, u_N, contractTarget γ (y N) y_s) ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧
            trackingStageCost P (y N) u_N y_s u_s <
              terminalCost A B F E V U d 𝒳 𝒰 P γ (y N) y_s u_s + δ := by
        have hlt :
            sInf ((fun u ↦ trackingStageCost P (y N) u y_s u_s) ''
              terminalControlSet A B F E V U d 𝒳 𝒰 γ (y N) y_s) <
              terminalCost A B F E V U d 𝒳 𝒰 P γ (y N) y_s u_s + δ := by
          rw [← terminalCost_def]
          linarith
        have hne_N : (terminalControlSet A B F E V U d 𝒳 𝒰 γ (y N) y_s).Nonempty := by
          obtain ⟨u₀, hu₀⟩ := mem_implicitTerminalSet_iff.mp hfeas.2.2.1
          exact ⟨u₀, mem_terminalControlSet_iff.mpr hu₀⟩
        obtain ⟨_, ⟨u_N, hu_N, rfl⟩, hlt_N⟩ := exists_lt_of_csInf_lt (hne_N.image _) hlt
        exact ⟨u_N, mem_terminalControlSet_iff.mp hu_N, hlt_N⟩
      obtain ⟨u_N, hu_N_mem, hu_N_lt⟩ := hterm_eps
      classical
      let u : ℕ → v × n_u → ℝ := fun k ↦
        if hk : k < N then (hstep_eps k hk).choose
        else if k = N then u_N else 0
      have hfeas_u : IsFeasibleImplementedCCTMPC A B F E V U d 𝒳 𝒰 γ N x y u y_s u_s := by
        refine ⟨hfeas.1, hfeas.2.1, ?_, ?_⟩
        · intro k hk
          simp only [u, hk, ↓reduceDIte]
          exact (hstep_eps k hk).choose_spec.1
        · have hN_not_lt : ¬ N < N := lt_irrefl N
          simp only [u, hN_not_lt, ↓reduceDIte, ↓reduceIte]
          exact hu_N_mem
      have hval_le :
          implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r ≤
            implementedCCTMPCObj ℓ P Q N r y u y_s u_s := by
        rw [implementedCCTMPCValue_def]
        exact csInf_le hbdd_impl ⟨(y, u, y_s, u_s), hfeas_u, rfl⟩
      have hsum_le :
          ∑ k ∈ Finset.range N, trackingStageCost Q (y k) (u k) y_s u_s ≤
            horizonCostToTravel A B F E V U d 𝒳 𝒰 Q N y y_s u_s + (N : ℝ) * δ := by
        rw [horizonCostToTravel_def]
        calc
          ∑ k ∈ Finset.range N, trackingStageCost Q (y k) (u k) y_s u_s ≤
              ∑ k ∈ Finset.range N,
                (costToTravel A B F E V U d 𝒳 𝒰 Q (y k) (y (k + 1)) y_s u_s + δ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < N := Finset.mem_range.mp hk
            simp only [u, hk_lt, ↓reduceDIte]
            exact (hstep_eps k hk_lt).choose_spec.2.le
          _ = (∑ k ∈ Finset.range N,
                costToTravel A B F E V U d 𝒳 𝒰 Q (y k) (y (k + 1)) y_s u_s) + (N : ℝ) * δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hterm_le :
          trackingStageCost P (y N) (u N) y_s u_s ≤
            terminalCost A B F E V U d 𝒳 𝒰 P γ (y N) y_s u_s + δ := by
        have hN_not_lt : ¬ N < N := lt_irrefl N
        simp only [u, hN_not_lt, ↓reduceDIte, ↓reduceIte]
        exact hu_N_lt.le
      have hN1_δ : (N : ℝ) * δ + δ = ε := by
        have h1 : (N : ℝ) * δ + δ = ((N : ℝ) + 1) * δ := by ring
        rw [h1]
        exact mul_div_cancel₀ ε hN1_pos.ne'
      rw [implementedCCTMPCObj_def] at hval_le
      dsimp only
      rw [costToTravelCCTMPCObj_def]
      linarith
    · rw [implementedCCTMPCValue_def]
      refine le_csInf (hne_impl.image _) ?_
      rintro _ ⟨⟨y, u, y_s, u_s⟩, hfeas, rfl⟩
      have hctt_feas : IsFeasibleCostToTravelCCTMPC A B F E V U d 𝒳 𝒰 γ N x y y_s u_s :=
        exists_isFeasibleImplementedCCTMPC_iff_isFeasibleCostToTravelCCTMPC.mp ⟨u, hfeas⟩
      have hctt_le :
          costToTravelCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r ≤
            costToTravelCCTMPCObj A B F E V U d 𝒳 𝒰 ℓ P Q γ N r y y_s u_s := by
        rw [costToTravelCCTMPCValue_def]
        exact csInf_le hbdd_ctt ⟨(y, y_s, u_s), hctt_feas, rfl⟩
      exact hctt_le.trans (costToTravelCCTMPCObj_le_implementedCCTMPCObj hP hQ hfeas)
  · have hne_impl : ¬ (implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty :=
      fun h ↦ hne (hne_iff.mp h)
    rw [Set.not_nonempty_iff_eq_empty] at hne hne_impl
    simp [implementedCCTMPCValue_def, costToTravelCCTMPCValue_def, hne, hne_impl]

/-- Exact two-sided optimal-value equivalence between the reference-tracking CCTMPC problem
(with contractive terminal ingredients) and the implemented single-QP CCTMPC problem. -/
theorem trackingCCTMPCValue_eq_implementedCCTMPCValue
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ}
    {P Q : Matrix (m ⊕ v × n_u) (m ⊕ v × n_u) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    {γ : ℝ} {N : ℕ} {x : n_x → ℝ} {r : n_z → ℝ}
    (hbdd : BddBelow ((fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r) ''
      rciParameterSet A B F E V U d 𝒳 𝒰)) :
    trackingCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r =
      implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r := by
  have hne_tr_impl :
      (trackingCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty ↔
        (implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty := by
    constructor
    · rintro ⟨⟨y, u, y_s, u_s⟩, hfeas⟩
      have hctt := (isFeasibleCostToTravelCCTMPC_of_isFeasibleTrackingCCTMPC
        (ℓ := ℓ) (P := P) (r := r) hQ hfeas).1
      obtain ⟨u', hu'⟩ :=
        exists_isFeasibleImplementedCCTMPC_iff_isFeasibleCostToTravelCCTMPC.mpr hctt
      exact ⟨(y, u', y_s, u_s), hu'⟩
    · rintro ⟨⟨y, u, y_s, u_s⟩, hfeas⟩
      exact ⟨(y, u, y_s, u_s),
        (isFeasibleTrackingCCTMPC_of_isFeasibleImplementedCCTMPC
          (ℓ := ℓ) (Q := Q) (r := r) hP hfeas).1⟩
  by_cases hne : (implementedCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty
  · have hne_tr : (trackingCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty :=
      hne_tr_impl.mpr hne
    have hbdd_tr :
        BddBelow ((fun sol : (ℕ → m → ℝ) × (ℕ → v × n_u → ℝ) × (m → ℝ) × (v × n_u → ℝ) ↦
            trackingCCTMPCObj ℓ Q
              (terminalCost A B F E V U d 𝒳 𝒰 P γ) N r sol.1 sol.2.1 sol.2.2.1 sol.2.2.2) ''
          trackingCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x) := by
      refine ⟨optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r, ?_⟩
      rintro _ ⟨⟨y, u, y_s, u_s⟩, hfeas, rfl⟩
      rw [trackingCCTMPCFeasibleSet_def, Set.mem_ofPred_eq,
        isFeasibleTrackingCCTMPC_iff] at hfeas
      have hℓ : optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r ≤ ℓ y_s u_s r := by
        rw [optimalRCIValue_def]
        exact csInf_le hbdd ⟨(y_s, u_s), mem_rciParameterSet_iff.mpr hfeas.2.1, rfl⟩
      have hsum : 0 ≤ ∑ k ∈ Finset.range N, trackingStageCost Q (y k) (u k) y_s u_s :=
        Finset.sum_nonneg fun k _ ↦ trackingStageCost_nonneg hQ (y k) (u k) y_s u_s
      have hM : 0 ≤ terminalCost A B F E V U d 𝒳 𝒰 P γ (y N) y_s u_s :=
        terminalCost_nonneg hP γ (y N) y_s u_s
      dsimp only
      rw [trackingCCTMPCObj_def]
      linarith
    have hbdd_ctt :
        BddBelow ((fun sol : (ℕ → m → ℝ) × (m → ℝ) × (v × n_u → ℝ) ↦
            costToTravelCCTMPCObj A B F E V U d 𝒳 𝒰 ℓ P Q γ N r sol.1 sol.2.1 sol.2.2) ''
          costToTravelCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x) := by
      refine ⟨optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r, ?_⟩
      rintro _ ⟨⟨y, y_s, u_s⟩, hfeas, rfl⟩
      rw [costToTravelCCTMPCFeasibleSet_def, Set.mem_ofPred_eq,
        isFeasibleCostToTravelCCTMPC_def] at hfeas
      have hℓ : optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r ≤ ℓ y_s u_s r := by
        rw [optimalRCIValue_def]
        exact csInf_le hbdd ⟨(y_s, u_s), mem_rciParameterSet_iff.mpr hfeas.2.1, rfl⟩
      have hV : 0 ≤ horizonCostToTravel A B F E V U d 𝒳 𝒰 Q N y y_s u_s := by
        rw [horizonCostToTravel_def]
        exact Finset.sum_nonneg fun k _ ↦ costToTravel_nonneg hQ (y k) (y (k + 1)) y_s u_s
      have hM : 0 ≤ terminalCost A B F E V U d 𝒳 𝒰 P γ (y N) y_s u_s :=
        terminalCost_nonneg hP γ (y N) y_s u_s
      dsimp only
      rw [costToTravelCCTMPCObj_def]
      linarith
    have hle1 :
        trackingCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r ≤
          implementedCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r := by
      rw [implementedCCTMPCValue_def]
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨⟨y, u, y_s, u_s⟩, hfeas, rfl⟩
      have h1 := isFeasibleTrackingCCTMPC_of_isFeasibleImplementedCCTMPC
        (ℓ := ℓ) (Q := Q) (r := r) hP hfeas
      have htr_le :
          trackingCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r ≤
            trackingCCTMPCObj ℓ Q (terminalCost A B F E V U d 𝒳 𝒰 P γ) N r y u y_s u_s := by
        rw [trackingCCTMPCValue_def]
        exact csInf_le hbdd_tr ⟨(y, u, y_s, u_s), h1.1, rfl⟩
      exact htr_le.trans h1.2
    have hle2 :
        costToTravelCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r ≤
          trackingCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r := by
      rw [trackingCCTMPCValue_def]
      refine le_csInf (hne_tr.image _) ?_
      rintro _ ⟨⟨y, u, y_s, u_s⟩, hfeas, rfl⟩
      have h2 := isFeasibleCostToTravelCCTMPC_of_isFeasibleTrackingCCTMPC
        (ℓ := ℓ) (P := P) (r := r) hQ hfeas
      have hctt_le :
          costToTravelCCTMPCValue A B F E V U d 𝒳 𝒰 ℓ P Q γ N x r ≤
            costToTravelCCTMPCObj A B F E V U d 𝒳 𝒰 ℓ P Q γ N r y y_s u_s := by
        rw [costToTravelCCTMPCValue_def]
        exact csInf_le hbdd_ctt ⟨(y, y_s, u_s), h2.1, rfl⟩
      exact hctt_le.trans h2.2
    rw [← implementedCCTMPCValue_eq_costToTravelCCTMPCValue hP hQ hbdd] at hle2
    exact le_antisymm hle1 hle2
  · have hne_tr : ¬ (trackingCCTMPCFeasibleSet A B F E V U d 𝒳 𝒰 γ N x).Nonempty :=
      fun h ↦ hne (hne_tr_impl.mp h)
    rw [Set.not_nonempty_iff_eq_empty] at hne hne_tr
    simp [trackingCCTMPCValue_def, implementedCCTMPCValue_def, hne, hne_tr]

end ImplementedCCTMPC

/-! ## Section 3.3.1: Vertex Convex-Combination Control Law -/

section ControlLaw

variable {p v e m n_x n_u n_z : Type*}

/-- A weight vector $\lambda \in \mathbb{R}^v$ lies in the standard simplex if $\lambda_j \ge 0$
for all $j$ and $\sum_{j=1}^v \lambda_j = 1$. -/
def IsSimplexWeight [Fintype v] (lam : v → ℝ) : Prop :=
  (∀ j : v, 0 ≤ lam j) ∧ ∑ j : v, lam j = 1

/-- Definitional expansion of `IsSimplexWeight`. -/
theorem isSimplexWeight_def [Fintype v] (lam : v → ℝ) :
    IsSimplexWeight lam = ((∀ j : v, 0 ≤ lam j) ∧ ∑ j : v, lam j = 1) := by
  unfold IsSimplexWeight; rfl

@[simp, grind =]
lemma isSimplexWeight_iff [Fintype v] {lam : v → ℝ} :
    IsSimplexWeight lam ↔ (∀ j : v, 0 ≤ lam j) ∧ ∑ j : v, lam j = 1 := Iff.rfl

/-- A weight vector $\lambda \in \mathbb{R}^v$ expresses $x \in \mathbb{R}^{n_x}$ as a convex
combination of the parameterized vertices $\{V_j y_0\}_{j=1}^v$ if $\lambda$ is a simplex weight
and $\sum_{j=1}^v \lambda_j V_j y_0 = x$. -/
def IsVertexConvexComb [Fintype v] [Fintype m]
    (V : v → Matrix n_x m ℝ) (y₀ : m → ℝ) (x : n_x → ℝ) (lam : v → ℝ) : Prop :=
  IsSimplexWeight lam ∧ ∑ j : v, lam j • (V j *ᵥ y₀) = x

/-- Definitional expansion of `IsVertexConvexComb`. -/
theorem isVertexConvexComb_def [Fintype v] [Fintype m]
    (V : v → Matrix n_x m ℝ) (y₀ : m → ℝ) (x : n_x → ℝ) (lam : v → ℝ) :
    IsVertexConvexComb V y₀ x lam =
      (IsSimplexWeight lam ∧ ∑ j : v, lam j • (V j *ᵥ y₀) = x) := by
  unfold IsVertexConvexComb; rfl

@[simp, grind =]
lemma isVertexConvexComb_iff [Fintype v] [Fintype m]
    {V : v → Matrix n_x m ℝ} {y₀ : m → ℝ} {x : n_x → ℝ} {lam : v → ℝ} :
    IsVertexConvexComb V y₀ x lam ↔
      IsSimplexWeight lam ∧ ∑ j : v, lam j • (V j *ᵥ y₀) = x := Iff.rfl

/-- Squared Euclidean norm $\|\lambda\|_2^2 := \sum_{j=1}^v \lambda_j^2$ minimized by the vertex
weight selection QP. -/
def simplexWeightNormSq [Fintype v] (lam : v → ℝ) : ℝ :=
  ∑ j : v, (lam j) ^ 2

/-- Definitional expansion of `simplexWeightNormSq`. -/
theorem simplexWeightNormSq_def [Fintype v] (lam : v → ℝ) :
    simplexWeightNormSq lam = ∑ j : v, (lam j) ^ 2 := by
  unfold simplexWeightNormSq; rfl

/-- Continuity of the squared Euclidean norm `simplexWeightNormSq`. -/
theorem continuous_simplexWeightNormSq [Fintype v] :
    Continuous (simplexWeightNormSq : (v → ℝ) → ℝ) := by
  have hfn : (simplexWeightNormSq : (v → ℝ) → ℝ) = fun lam ↦ ∑ j : v, (lam j) ^ 2 :=
    funext fun lam ↦ simplexWeightNormSq_def lam
  rw [hfn]
  fun_prop

/-- Optimality predicate for the vertex weight QP
$\min_{\lambda \ge 0} \|\lambda\|_2^2$ subject to $x = \sum_{j=1}^v \lambda_j V_j y_0$ and
$\sum_{j=1}^v \lambda_j = 1$. -/
def IsOptimalVertexWeight [Fintype v] [Fintype m]
    (V : v → Matrix n_x m ℝ) (y₀ : m → ℝ) (x : n_x → ℝ) (lam : v → ℝ) : Prop :=
  IsVertexConvexComb V y₀ x lam ∧
    ∀ μ_w : v → ℝ, IsVertexConvexComb V y₀ x μ_w →
      simplexWeightNormSq lam ≤ simplexWeightNormSq μ_w

/-- Definitional expansion of `IsOptimalVertexWeight`. -/
theorem isOptimalVertexWeight_def [Fintype v] [Fintype m]
    (V : v → Matrix n_x m ℝ) (y₀ : m → ℝ) (x : n_x → ℝ) (lam : v → ℝ) :
    IsOptimalVertexWeight V y₀ x lam =
      (IsVertexConvexComb V y₀ x lam ∧
        ∀ μ_w : v → ℝ, IsVertexConvexComb V y₀ x μ_w →
          simplexWeightNormSq lam ≤ simplexWeightNormSq μ_w) := by
  unfold IsOptimalVertexWeight; rfl

/-- Under `HasVertexParameterization F E V`, every state $x \in X(y_0)$ with $y_0 \in \mathcal{E}$
admits a vertex convex-combination weight vector $\lambda \in \mathbb{R}^v$ satisfying
`IsVertexConvexComb V y₀ x lam`. -/
theorem exists_isVertexConvexComb_of_mem_configPolytope
    [Fintype v] [Fintype m] [Fintype n_x]
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ} {V : v → Matrix n_x m ℝ}
    (hV : HasVertexParameterization F E V)
    {y₀ : m → ℝ} (hy₀ : y₀ ∈ configCone E)
    {x : n_x → ℝ} (hx : x ∈ configPolytope F y₀) :
    ∃ lam : v → ℝ, IsVertexConvexComb V y₀ x lam := by
  classical
  rw [(hasVertexParameterization_def F E V).mp hV y₀ hy₀] at hx
  have hsub :
      convexHull ℝ (Set.range fun j ↦ V j *ᵥ y₀) ⊆
        {z : n_x → ℝ | ∃ lam : v → ℝ, IsVertexConvexComb V y₀ z lam} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j₀, rfl⟩
      refine ⟨fun j ↦ if j = j₀ then 1 else 0, ⟨fun j ↦ ?_, ?_⟩, ?_⟩
      · dsimp; split_ifs <;> norm_num
      · simp
      · simp
    · rintro x₁ ⟨lam₁, ⟨hlam₁_nonneg, hlam₁_sum⟩, rfl⟩
        x₂ ⟨lam₂, ⟨hlam₂_nonneg, hlam₂_sum⟩, rfl⟩ a b ha hb hab
      refine ⟨fun j ↦ a * lam₁ j + b * lam₂ j, ⟨fun j ↦ ?_, ?_⟩, ?_⟩
      · exact add_nonneg (mul_nonneg ha (hlam₁_nonneg j)) (mul_nonneg hb (hlam₂_nonneg j))
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hlam₁_sum, hlam₂_sum, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  exact hsub hx

/-- Existence and uniqueness of the minimum-norm vertex convex-combination weight vector solving
the strictly convex QP in `\label{eq:MPC_control_law}` whenever $y_0 \in \mathcal{E}$ and
$x \in X(y_0)$. -/
theorem existsUnique_isOptimalVertexWeight_of_mem_configPolytope
    [Fintype v] [Fintype m] [Fintype n_x]
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ} {V : v → Matrix n_x m ℝ}
    (hV : HasVertexParameterization F E V)
    {y₀ : m → ℝ} (hy₀ : y₀ ∈ configCone E)
    {x : n_x → ℝ} (hx : x ∈ configPolytope F y₀) :
    ∃! lam : v → ℝ, IsOptimalVertexWeight V y₀ x lam := by
  let S : Set (v → ℝ) := {lam | IsVertexConvexComb V y₀ x lam}
  have hS_ne : S.Nonempty := exists_isVertexConvexComb_of_mem_configPolytope hV hy₀ hx
  have hS_closed : IsClosed S := by
    have heq :
        S = (⋂ j : v, {lam : v → ℝ | 0 ≤ lam j}) ∩
            {lam : v → ℝ | ∑ j : v, lam j = 1} ∩
            (⋂ r : n_x, {lam : v → ℝ | (∑ j : v, lam j • (V j *ᵥ y₀)) r = x r}) := by
      ext lam
      simp only [S, Set.mem_ofPred_eq, isVertexConvexComb_iff, isSimplexWeight_iff,
        Set.mem_inter_iff, Set.mem_iInter, funext_iff]
    rw [heq]
    refine ((isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter ?_
    refine isClosed_iInter fun r ↦ isClosed_eq ?_ continuous_const
    have hfn :
        (fun lam : v → ℝ ↦ (∑ j : v, lam j • (V j *ᵥ y₀)) r) =
          fun lam ↦ ∑ j : v, lam j * (V j *ᵥ y₀) r := by
      ext lam; simp [Finset.sum_apply]
    rw [hfn]
    fun_prop
  have hS_sub : S ⊆ Metric.closedBall (0 : v → ℝ) 1 := by
    intro lam hlam
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (hlam.1.1 j)]
    calc
      lam j ≤ ∑ k : v, lam k :=
        Finset.single_le_sum (fun k _ ↦ hlam.1.1 k) (Finset.mem_univ j)
      _ = 1 := hlam.1.2
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : v → ℝ) 1).of_isClosed_subset hS_closed hS_sub
  obtain ⟨lam_opt, hlam_S, hlam_min⟩ :=
    hS_compact.exists_isMinOn hS_ne continuous_simplexWeightNormSq.continuousOn
  refine ⟨lam_opt, ⟨hlam_S, fun μ hμ ↦ hlam_min hμ⟩, fun μ hμ ↦ ?_⟩
  let lam_mid : v → ℝ := fun j ↦ (μ j + lam_opt j) / 2
  have hmid_S : IsVertexConvexComb V y₀ x lam_mid := by
    refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · exact div_nonneg (add_nonneg (hμ.1.1.1 j) (hlam_S.1.1 j)) zero_le_two
    · simp only [lam_mid, ← Finset.sum_div, Finset.sum_add_distrib, hμ.1.1.2, hlam_S.1.2]
      norm_num
    · have hcomb :
          ∑ j : v, lam_mid j • (V j *ᵥ y₀) =
            (2⁻¹ : ℝ) • (∑ j : v, μ j • (V j *ᵥ y₀)) +
              (2⁻¹ : ℝ) • (∑ j : v, lam_opt j • (V j *ᵥ y₀)) := by
        simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ext r
        simp only [lam_mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hcomb, hμ.1.2, hlam_S.2]
      ext r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hpar :
      simplexWeightNormSq lam_mid + ∑ j : v, ((μ j - lam_opt j) / 2) ^ 2 =
        (simplexWeightNormSq μ + simplexWeightNormSq lam_opt) / 2 := by
    simp only [simplexWeightNormSq_def, lam_mid, ← Finset.sum_add_distrib]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hle₁ : simplexWeightNormSq lam_opt ≤ simplexWeightNormSq lam_mid := hlam_min hmid_S
  have hle₂ : simplexWeightNormSq lam_opt ≤ simplexWeightNormSq μ := hlam_min hμ.1
  have hle₃ : simplexWeightNormSq μ ≤ simplexWeightNormSq lam_opt := hμ.2 lam_opt hlam_S
  have hdiff_le : ∑ j : v, ((μ j - lam_opt j) / 2) ^ 2 ≤ 0 := by linarith
  have hdiff_eq : ∑ j : v, ((μ j - lam_opt j) / 2) ^ 2 = 0 :=
    le_antisymm hdiff_le (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  ext j
  have hj_sq : ((μ j - lam_opt j) / 2) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hdiff_eq j (Finset.mem_univ j)
  have hj : (μ j - lam_opt j) / 2 = 0 := sq_eq_zero_iff.mp hj_sq
  linarith

/-- Closed-loop CCTMPC control law
$\mu(x, r) := \sum_{j=1}^v \lambda_j(x, r) u_{0, j}^*(x, r) =
\sum_{j=1}^v \lambda_j(x, r) U_j u_0^*(x, r)$. -/
def mpcControlLaw [Fintype v] [Fintype n_u]
    (U : v → Matrix n_u (v × n_u) ℝ) (lam : v → ℝ) (u₀ : v × n_u → ℝ) : n_u → ℝ :=
  ∑ j : v, lam j • (U j *ᵥ u₀)

/-- Definitional expansion of `mpcControlLaw`. -/
theorem mpcControlLaw_def [Fintype v] [Fintype n_u]
    (U : v → Matrix n_u (v × n_u) ℝ) (lam : v → ℝ) (u₀ : v × n_u → ℝ) :
    mpcControlLaw U lam u₀ = ∑ j : v, lam j • (U j *ᵥ u₀) := by
  unfold mpcControlLaw; rfl

/-- Closed-loop state transition
$x_{t+1} = A_t x_t + B_t \mu(x_t, r_t) + w_t$. -/
def closedLoopNextState [Fintype v] [Fintype n_x] [Fintype n_u]
    (A_t : Matrix n_x n_x ℝ) (B_t : Matrix n_x n_u ℝ)
    (U : v → Matrix n_u (v × n_u) ℝ)
    (x_t : n_x → ℝ) (lam_t : v → ℝ) (u₀_t : v × n_u → ℝ) (w_t : n_x → ℝ) : n_x → ℝ :=
  nextState A_t B_t x_t (mpcControlLaw U lam_t u₀_t) w_t

/-- Definitional expansion of `closedLoopNextState`. -/
theorem closedLoopNextState_def [Fintype v] [Fintype n_x] [Fintype n_u]
    (A_t : Matrix n_x n_x ℝ) (B_t : Matrix n_x n_u ℝ)
    (U : v → Matrix n_u (v × n_u) ℝ)
    (x_t : n_x → ℝ) (lam_t : v → ℝ) (u₀_t : v × n_u → ℝ) (w_t : n_x → ℝ) :
    closedLoopNextState A_t B_t U x_t lam_t u₀_t w_t =
      nextState A_t B_t x_t (mpcControlLaw U lam_t u₀_t) w_t := by
  unfold closedLoopNextState; rfl

/-- Closed-loop system output
$z_t = C x_t + D \mu(x_t, r_t)$. -/
def closedLoopOutput [Fintype v] [Fintype n_x] [Fintype n_u]
    (C : Matrix n_z n_x ℝ) (D : Matrix n_z n_u ℝ)
    (U : v → Matrix n_u (v × n_u) ℝ)
    (x_t : n_x → ℝ) (lam_t : v → ℝ) (u₀_t : v × n_u → ℝ) : n_z → ℝ :=
  systemOutput C D x_t (mpcControlLaw U lam_t u₀_t)

/-- Definitional expansion of `closedLoopOutput`. -/
theorem closedLoopOutput_def [Fintype v] [Fintype n_x] [Fintype n_u]
    (C : Matrix n_z n_x ℝ) (D : Matrix n_z n_u ℝ)
    (U : v → Matrix n_u (v × n_u) ℝ)
    (x_t : n_x → ℝ) (lam_t : v → ℝ) (u₀_t : v × n_u → ℝ) :
    closedLoopOutput C D U x_t lam_t u₀_t =
      systemOutput C D x_t (mpcControlLaw U lam_t u₀_t) := by
  unfold closedLoopOutput; rfl

variable [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype v]

/-- Helper lemma: matrix-vector multiplication distributes over weighted finite sums. -/
private lemma mulVec_sum_smul {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) (lam : v → ℝ) (f : v → β → ℝ) :
    M *ᵥ (∑ j : v, lam j • f j) = ∑ j : v, lam j • (M *ᵥ f j) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- One-step robust tube containment under the vertex convex-combination control law: if
$(y_0, u_0, y_1) \in \mathbb{S}$ and `lam_t` satisfies `IsVertexConvexComb V y₀ x_t lam_t`,
then $x_t \in \mathcal{X}$, $\mu(x_t, r_t) \in \mathcal{U}$, and for every model realization
$(A_t, B_t) \in \Delta$ and disturbance $w_t \in \mathcal{W}$, the next state $x_{t+1}$ lies in
$X(y_1)$ ($F x_{t+1} \le y_1$). -/
theorem mpcControlLaw_mem_and_closedLoopNextState_mem_configPolytope
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} {𝒲 : Set (n_x → ℝ)}
    {y₀ y₁ : m → ℝ} {u₀ : v × n_u → ℝ}
    (htr : (y₀, u₀, y₁) ∈ transitionSet A B F E V U d 𝒳 𝒰)
    {x_t : n_x → ℝ} {lam_t : v → ℝ}
    (hlam : IsVertexConvexComb V y₀ x_t lam_t)
    (hd : IsDisturbanceSupport F 𝒲 d)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰) :
    x_t ∈ 𝒳 ∧
      mpcControlLaw U lam_t u₀ ∈ 𝒰 ∧
      ∀ AB ∈ uncertaintyPolytope A B, ∀ w_t ∈ 𝒲,
        closedLoopNextState AB.1 AB.2 U x_t lam_t u₀ w_t ∈ configPolytope F y₁ := by
  rw [mem_transitionSet_iff] at htr
  rcases hlam with ⟨⟨hlam_nonneg, hlam_sum⟩, hx_eq⟩
  have hx_mem : x_t ∈ 𝒳 := by
    rw [← hx_eq]
    exact h𝒳.sum_mem (fun j _ ↦ hlam_nonneg j) hlam_sum (fun j _ ↦ htr.2.2.1 j)
  have hu_mem : mpcControlLaw U lam_t u₀ ∈ 𝒰 := by
    rw [mpcControlLaw_def]
    exact h𝒰.sum_mem (fun j _ ↦ hlam_nonneg j) hlam_sum (fun j _ ↦ htr.2.2.2 j)
  refine ⟨hx_mem, hu_mem, ?_⟩
  have h_vert_model :
      ∀ i : p, F *ᵥ (A i *ᵥ x_t + B i *ᵥ mpcControlLaw U lam_t u₀) + d ≤ y₁ := by
    intro i k
    have hA_sum :
        A i *ᵥ x_t = ∑ j : v, lam_t j • (A i *ᵥ (V j *ᵥ y₀)) := by
      rw [← hx_eq, mulVec_sum_smul]
    have hB_sum :
        B i *ᵥ mpcControlLaw U lam_t u₀ = ∑ j : v, lam_t j • (B i *ᵥ (U j *ᵥ u₀)) := by
      rw [mpcControlLaw_def]
      exact mulVec_sum_smul (B i) lam_t fun j ↦ U j *ᵥ u₀
    have hF_sum :
        (F *ᵥ (A i *ᵥ x_t + B i *ᵥ mpcControlLaw U lam_t u₀) + d) k =
          ∑ j : v, lam_t j * ((F *ᵥ (A i *ᵥ (V j *ᵥ y₀) + B i *ᵥ (U j *ᵥ u₀)) + d) k) := by
      rw [hA_sum, hB_sum, ← Finset.sum_add_distrib]
      have h1 :
          (∑ j : v, (lam_t j • (A i *ᵥ (V j *ᵥ y₀)) + lam_t j • (B i *ᵥ (U j *ᵥ u₀)))) =
            ∑ j : v, lam_t j • (A i *ᵥ (V j *ᵥ y₀) + B i *ᵥ (U j *ᵥ u₀)) := by
        refine Finset.sum_congr rfl fun j _ ↦ (smul_add (lam_t j) _ _).symm
      rw [h1, mulVec_sum_smul]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, hlam_sum, one_mul]
    calc
      (F *ᵥ (A i *ᵥ x_t + B i *ᵥ mpcControlLaw U lam_t u₀) + d) k =
          ∑ j : v, lam_t j * ((F *ᵥ (A i *ᵥ (V j *ᵥ y₀) + B i *ᵥ (U j *ᵥ u₀)) + d) k) := hF_sum
      _ ≤ ∑ j : v, lam_t j * y₁ k :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (htr.2.1 i j k) (hlam_nonneg j)
      _ = (∑ j : v, lam_t j) * y₁ k := by rw [← Finset.sum_mul]
      _ = y₁ k := by rw [hlam_sum, one_mul]
  have h_uncert :
      uncertaintyPolytope A B ⊆
        {AB : Matrix n_x n_x ℝ × Matrix n_x n_u ℝ |
          F *ᵥ (AB.1 *ᵥ x_t + AB.2 *ᵥ mpcControlLaw U lam_t u₀) + d ≤ y₁} := by
    rw [uncertaintyPolytope_def]
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact h_vert_model i
    · intro AB₁ hAB₁ AB₂ hAB₂ a b ha hb hab k
      have h1 := mul_le_mul_of_nonneg_left (hAB₁ k) ha
      have h2 := mul_le_mul_of_nonneg_left (hAB₂ k) hb
      have hd_ab : a * d k + b * d k = d k := by linear_combination d k * hab
      have hy_ab : a * y₁ k + b * y₁ k = y₁ k := by linear_combination y₁ k * hab
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at h1 h2 ⊢
      linarith
  intro AB hAB w_t hw_t
  rw [mem_configPolytope_iff]
  intro k
  have hAB_le := h_uncert hAB k
  have hw_le := (isDisturbanceSupport_def F 𝒲 d).mp hd w_t hw_t k
  simp only [closedLoopNextState_def, nextState_def, Matrix.mulVec_add, Pi.add_apply] at hAB_le ⊢
  linarith

end ControlLaw

end Papers.arxiv_2405_03629
