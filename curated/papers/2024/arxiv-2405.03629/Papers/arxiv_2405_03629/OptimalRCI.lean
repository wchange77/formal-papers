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

public import Papers.arxiv_2405_03629.TubeMPC

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Order.Real

/-!
# Optimal Robust Control Invariant Sets and Stabilizing Tube MPC Formulations

Formalization of Sections 2.4 ("Optimal robust control invariant set") and 2.5 ("Tube MPC with
Stabilizing Initial and Terminal costs") of Filippo Badalamenti, Sampath Kumar Mulagaleti,
Alberto Bemporad, Boris Houska, and Mario Eduardo Villanueva,
*Configuration-Constrained Tube MPC for Tracking* (`arXiv:2405.03629v1`):

1. **Optimal RCI stage cost**:
   - Mean vertex and control matrices `meanVertexMatrix` ($\overline{V}$) and `meanControlMatrix`
     ($\overline{U}$), vertex dispersion cost `vertexDispersionCost` ($\ell_1$), mean system
     matrices `meanSystemA` ($\overline{A}$) and `meanSystemB` ($\overline{B}$).
   - Steady-state nullspace condition `IsSteadyStateMatrix` and full nullspace-basis predicate
     `IsSteadyStateBasis` characterizing matrices $M \in \mathbb{R}^{(n_x + n_u) \times n_u}$ whose
     columns form a basis for $\ker[\overline{A} - \mathbb{I} \ \ \overline{B}]$.
   - Steady-state tracking cost `steadyStateTrackingCost` ($\ell_2$), optimal RCI stage cost
     `rciStageCost` ($\ell$), nonnegativity `rciStageCost_nonneg`, and global convexity
     `convexOn_rciStageCost`.
2. **RCI feasible set, Assumption 1, and optimal RCI value**:
   - RCI parameter set `rciParameterSet` ($\{(y, u) \mid (y, u, y) \in \mathbb{S}\}$), convexity
     `convex_rciParameterSet`, closedness `isClosed_rciParameterSet`, feasibility condition
     `HasFeasibleRCI`, optimal RCI value `optimalRCIValue` ($\mathcal{C}_{\mathrm{o}}$), and
     minimizer predicate `IsOptimalRCI`.
3. **Fixed-reference economic CCTMPC and split-variable RCI reformulation**:
   - Economic CCTMPC feasibility `IsFeasibleEconomicCCTMPC` and objective `economicCCTMPCObj`, and
     split-variable RCI reformulation `IsFeasibleSplitRCI`, `optimalSplitRCIValue`, and exact
     value equivalence `optimalSplitRCIValue_eq_optimalRCIValue`.

## Main declarations

- `Papers.arxiv_2405_03629.meanVertexMatrix`,
  `Papers.arxiv_2405_03629.meanControlMatrix`,
  `Papers.arxiv_2405_03629.vertexDispersionCost`,
  `Papers.arxiv_2405_03629.meanSystemA`,
  `Papers.arxiv_2405_03629.meanSystemB`,
  `Papers.arxiv_2405_03629.meanSystem_mem_uncertaintyPolytope`,
  `Papers.arxiv_2405_03629.IsSteadyStateMatrix`,
  `Papers.arxiv_2405_03629.IsSteadyStateBasis`,
  `Papers.arxiv_2405_03629.steadyState_fixedPoint_of_isSteadyStateMatrix`,
  `Papers.arxiv_2405_03629.steadyStateTrackingCost`,
  `Papers.arxiv_2405_03629.rciStageCost`,
  `Papers.arxiv_2405_03629.rciStageCost_nonneg`,
  `Papers.arxiv_2405_03629.convexOn_rciStageCost`.
- `Papers.arxiv_2405_03629.rciParameterSet`,
  `Papers.arxiv_2405_03629.convex_rciParameterSet`,
  `Papers.arxiv_2405_03629.isClosed_rciParameterSet`,
  `Papers.arxiv_2405_03629.HasFeasibleRCI`,
  `Papers.arxiv_2405_03629.exists_isRCISet_of_hasFeasibleRCI`,
  `Papers.arxiv_2405_03629.optimalRCIValue`,
  `Papers.arxiv_2405_03629.IsOptimalRCI`,
  `Papers.arxiv_2405_03629.optimalRCIValue_eq_of_isOptimalRCI`.
- `Papers.arxiv_2405_03629.IsFeasibleEconomicCCTMPC`,
  `Papers.arxiv_2405_03629.economicCCTMPCObj`,
  `Papers.arxiv_2405_03629.IsFeasibleSplitRCI`,
  `Papers.arxiv_2405_03629.optimalSplitRCIValue`,
  `Papers.arxiv_2405_03629.optimalSplitRCIValue_eq_optimalRCIValue`.

## Source correspondence

In `cctmpc_t.tex` (`\label{sec:Sect2}`, Sections 2.4–2.5):
- `\label{eq:means_definition}`: `meanVertexMatrix`, `meanControlMatrix`, `vertexDispersionCost`,
  `meanSystemA`, `meanSystemB`, `IsSteadyStateMatrix`, `IsSteadyStateBasis`,
  `steadyStateTrackingCost`, `rciStageCost`, `convexOn_rciStageCost`.
- `\label{eq:OTI_set}`, `\label{ass:feasibility}`: `rciParameterSet`, `HasFeasibleRCI`,
  `optimalRCIValue`, `IsOptimalRCI`.
- `\label{eq:CCTMPC_orig}`, `\label{eq:OTI_multiplier}`: `IsFeasibleEconomicCCTMPC`,
  `economicCCTMPCObj`, `IsFeasibleSplitRCI`, `optimalSplitRCIValue`,
  `optimalSplitRCIValue_eq_optimalRCIValue`.

## Formalization Notes

- In Section 2.4, $\ell_1(y, u, r)$ inside the display for $\ell(y, u, r)$ denotes the
  reference-independent dispersion cost $\ell_1(y, u)$ defined on line 164.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2405_03629

section OptimalRCISet

variable {p v e m n_x n_u n_z : Type*}

/-- Mean vertex parameterization matrix $\overline{V} := \frac{1}{v} \sum_{j=1}^v V_j$. -/
noncomputable def meanVertexMatrix [Fintype v]
    (V : v → Matrix n_x m ℝ) : Matrix n_x m ℝ :=
  (Fintype.card v : ℝ)⁻¹ • ∑ j : v, V j

/-- Definitional expansion of `meanVertexMatrix`. -/
theorem meanVertexMatrix_def [Fintype v] (V : v → Matrix n_x m ℝ) :
    meanVertexMatrix V = (Fintype.card v : ℝ)⁻¹ • ∑ j : v, V j := by
  unfold meanVertexMatrix; rfl

/-- Action of `meanVertexMatrix V` on $y$: $\overline{V} y = \frac{1}{v} \sum_{j=1}^v V_j y$. -/
theorem meanVertexMatrix_mulVec [Fintype v] [Fintype m]
    (V : v → Matrix n_x m ℝ) (y : m → ℝ) :
    meanVertexMatrix V *ᵥ y = (Fintype.card v : ℝ)⁻¹ • ∑ j : v, (V j *ᵥ y) := by
  have hsum : (∑ j : v, V j) *ᵥ y = ∑ j : v, (V j *ᵥ y) := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  rw [meanVertexMatrix_def, Matrix.smul_mulVec, hsum]

/-- Mean vertex control extraction matrix $\overline{U} := \frac{1}{v} \sum_{j=1}^v U_j$. -/
noncomputable def meanControlMatrix [Fintype v]
    (U : v → Matrix n_u (v × n_u) ℝ) : Matrix n_u (v × n_u) ℝ :=
  (Fintype.card v : ℝ)⁻¹ • ∑ j : v, U j

/-- Definitional expansion of `meanControlMatrix`. -/
theorem meanControlMatrix_def [Fintype v] (U : v → Matrix n_u (v × n_u) ℝ) :
    meanControlMatrix U = (Fintype.card v : ℝ)⁻¹ • ∑ j : v, U j := by
  unfold meanControlMatrix; rfl

/-- Action of `meanControlMatrix U` on $u$: $\overline{U} u = \frac{1}{v} \sum_{j=1}^v U_j u$. -/
theorem meanControlMatrix_mulVec [Fintype v] [Fintype n_u]
    (U : v → Matrix n_u (v × n_u) ℝ) (u : v × n_u → ℝ) :
    meanControlMatrix U *ᵥ u = (Fintype.card v : ℝ)⁻¹ • ∑ j : v, (U j *ᵥ u) := by
  have hsum : (∑ j : v, U j) *ᵥ u = ∑ j : v, (U j *ᵥ u) := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  rw [meanControlMatrix_def, Matrix.smul_mulVec, hsum]

/-- Vertex dispersion cost
$\ell_1(y, u) :=
  \sum_{j=1}^v \|((\overline{V} - V_j) y, (\overline{U} - U_j) u)\|_{Q_{\mathrm{v}}}^2$
penalizing the distance of the vertices of $X(y)$ and vertex control inputs to their centers. -/
noncomputable def vertexDispersionCost
    [Fintype v] [Fintype m] [Fintype n_x] [Fintype n_u]
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (Qv : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ)
    (y : m → ℝ) (u : v × n_u → ℝ) : ℝ :=
  ∑ j : v, quadNormSq Qv
    (pairVec ((meanVertexMatrix V - V j) *ᵥ y) ((meanControlMatrix U - U j) *ᵥ u))

/-- Definitional expansion of `vertexDispersionCost`. -/
theorem vertexDispersionCost_def
    [Fintype v] [Fintype m] [Fintype n_x] [Fintype n_u]
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (Qv : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ)
    (y : m → ℝ) (u : v × n_u → ℝ) :
    vertexDispersionCost V U Qv y u =
      ∑ j : v, quadNormSq Qv
        (pairVec ((meanVertexMatrix V - V j) *ᵥ y) ((meanControlMatrix U - U j) *ᵥ u)) := by
  unfold vertexDispersionCost; rfl

/-- The vertex dispersion cost $\ell_1(0, 0)$ vanishes at the origin. -/
theorem vertexDispersionCost_zero
    [Fintype v] [Fintype m] [Fintype n_x] [Fintype n_u]
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (Qv : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ) :
    vertexDispersionCost V U Qv 0 0 = 0 := by
  simp [vertexDispersionCost_def]

/-- When $Q_{\mathrm{v}}$ is positive semidefinite, $\ell_1(y, u) \ge 0$ for all $(y, u)$. -/
theorem vertexDispersionCost_nonneg
    [Fintype v] [Fintype m] [Fintype n_x] [Fintype n_u]
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    {Qv : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ} (hQv : Qv.PosSemidef)
    (y : m → ℝ) (u : v × n_u → ℝ) :
    0 ≤ vertexDispersionCost V U Qv y u :=
  Finset.sum_nonneg fun _ _ ↦ quadNormSq_nonneg hQv _

/-- Average state transition matrix $\overline{A} := \frac{1}{p} \sum_{i=1}^p A_i$. -/
noncomputable def meanSystemA [Fintype p]
    (A : p → Matrix n_x n_x ℝ) : Matrix n_x n_x ℝ :=
  (Fintype.card p : ℝ)⁻¹ • ∑ i : p, A i

/-- Definitional expansion of `meanSystemA`. -/
theorem meanSystemA_def [Fintype p] (A : p → Matrix n_x n_x ℝ) :
    meanSystemA A = (Fintype.card p : ℝ)⁻¹ • ∑ i : p, A i := by
  unfold meanSystemA; rfl

/-- Average input matrix $\overline{B} := \frac{1}{p} \sum_{i=1}^p B_i$. -/
noncomputable def meanSystemB [Fintype p]
    (B : p → Matrix n_x n_u ℝ) : Matrix n_x n_u ℝ :=
  (Fintype.card p : ℝ)⁻¹ • ∑ i : p, B i

/-- Definitional expansion of `meanSystemB`. -/
theorem meanSystemB_def [Fintype p] (B : p → Matrix n_x n_u ℝ) :
    meanSystemB B = (Fintype.card p : ℝ)⁻¹ • ∑ i : p, B i := by
  unfold meanSystemB; rfl

/-- When the vertex index type `p` is nonempty, the average system model
$(\overline{A}, \overline{B})$ belongs to the model uncertainty polytope $\Delta$. -/
theorem meanSystem_mem_uncertaintyPolytope [Fintype p] [Nonempty p]
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ) :
    (meanSystemA A, meanSystemB B) ∈ uncertaintyPolytope A B := by
  have hcard : (0 : ℝ) < Fintype.card p := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ _i : p, (Fintype.card p : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard.ne'
  have hcm :
      Finset.univ.centerMass (fun _ : p ↦ (Fintype.card p : ℝ)⁻¹) (fun i ↦ (A i, B i)) ∈
        uncertaintyPolytope A B := by
    rw [uncertaintyPolytope_def]
    exact Finset.centerMass_mem_convexHull Finset.univ
      (fun _ _ ↦ inv_nonneg.mpr hcard.le) (by linarith)
      (fun i _ ↦ Set.mem_range_self i)
  convert hcm using 1
  refine Prod.ext ?_ ?_ <;>
    simp [Finset.centerMass, hsum, meanSystemA_def, meanSystemB_def, Finset.smul_sum,
      Prod.fst_sum, Prod.snd_sum]

/-- A matrix $M \in \mathbb{R}^{(n_x + n_u) \times n_u}$ parameterizes steady states of
$x^+ = \overline{A} x + \overline{B} u$ if $[\overline{A} - \mathbb{I} \ \ \overline{B}] M = 0$. -/
def IsSteadyStateMatrix [Fintype n_x] [Fintype n_u] [DecidableEq n_x]
    (A_bar : Matrix n_x n_x ℝ) (B_bar : Matrix n_x n_u ℝ)
    (M : Matrix (n_x ⊕ n_u) n_u ℝ) : Prop :=
  blockRow2 (A_bar - 1) B_bar * M = 0

/-- Definitional expansion of `IsSteadyStateMatrix`. -/
theorem isSteadyStateMatrix_def [Fintype n_x] [Fintype n_u] [DecidableEq n_x]
    (A_bar : Matrix n_x n_x ℝ) (B_bar : Matrix n_x n_u ℝ)
    (M : Matrix (n_x ⊕ n_u) n_u ℝ) :
    IsSteadyStateMatrix A_bar B_bar M = (blockRow2 (A_bar - 1) B_bar * M = 0) := by
  unfold IsSteadyStateMatrix; rfl

/-- Full steady-state nullspace basis condition: the columns of
$M \in \mathbb{R}^{(n_x + n_u) \times n_u}$ form a basis for the nullspace of
$[\overline{A} - \mathbb{I} \ \ \overline{B}]$, i.e.,
$[\overline{A} - \mathbb{I} \ \ \overline{B}] M = 0$, $M$ has linearly independent columns
(`Function.Injective M.mulVec`), and every steady state $(x_{\mathrm{ss}}, u_{\mathrm{ss}})$
satisfying $\overline{A} x_{\mathrm{ss}} + \overline{B} u_{\mathrm{ss}} = x_{\mathrm{ss}}$
is of the form $M \theta$ for some $\theta \in \mathbb{R}^{n_u}$. -/
def IsSteadyStateBasis [Fintype n_x] [Fintype n_u] [DecidableEq n_x]
    (A_bar : Matrix n_x n_x ℝ) (B_bar : Matrix n_x n_u ℝ)
    (M : Matrix (n_x ⊕ n_u) n_u ℝ) : Prop :=
  IsSteadyStateMatrix A_bar B_bar M ∧
    Function.Injective (fun θ : n_u → ℝ ↦ M *ᵥ θ) ∧
    ∀ (x : n_x → ℝ) (u : n_u → ℝ),
      A_bar *ᵥ x + B_bar *ᵥ u = x → ∃ θ : n_u → ℝ, pairVec x u = M *ᵥ θ

/-- Definitional expansion of `IsSteadyStateBasis`. -/
theorem isSteadyStateBasis_def [Fintype n_x] [Fintype n_u] [DecidableEq n_x]
    (A_bar : Matrix n_x n_x ℝ) (B_bar : Matrix n_x n_u ℝ)
    (M : Matrix (n_x ⊕ n_u) n_u ℝ) :
    IsSteadyStateBasis A_bar B_bar M =
      (IsSteadyStateMatrix A_bar B_bar M ∧
        Function.Injective (fun θ : n_u → ℝ ↦ M *ᵥ θ) ∧
        ∀ (x : n_x → ℝ) (u : n_u → ℝ),
          A_bar *ᵥ x + B_bar *ᵥ u = x → ∃ θ : n_u → ℝ, pairVec x u = M *ᵥ θ) := by
  unfold IsSteadyStateBasis; rfl

/-- If `IsSteadyStateMatrix A_bar B_bar M` holds, then every
$(x_{\mathrm{ss}}, u_{\mathrm{ss}}) = M \theta$ is a steady state satisfying
$\overline{A} x_{\mathrm{ss}} + \overline{B} u_{\mathrm{ss}} = x_{\mathrm{ss}}$. -/
theorem steadyState_fixedPoint_of_isSteadyStateMatrix
    [Fintype n_x] [Fintype n_u] [DecidableEq n_x]
    {A_bar : Matrix n_x n_x ℝ} {B_bar : Matrix n_x n_u ℝ}
    {M : Matrix (n_x ⊕ n_u) n_u ℝ} (hM : IsSteadyStateMatrix A_bar B_bar M) (θ : n_u → ℝ) :
    A_bar *ᵥ ((M *ᵥ θ) ∘ Sum.inl) + B_bar *ᵥ ((M *ᵥ θ) ∘ Sum.inr) = (M *ᵥ θ) ∘ Sum.inl := by
  have hzero : (blockRow2 (A_bar - 1) B_bar * M) *ᵥ θ = 0 := by
    rw [isSteadyStateMatrix_def] at hM
    rw [hM, Matrix.zero_mulVec]
  rw [← Matrix.mulVec_mulVec, blockRow2_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec] at hzero
  ext i
  have hi := congr_fun hzero i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
  linarith

/-- Under `IsSteadyStateBasis A_bar B_bar M`, a state-input pair $(x, u)$ is a steady state of
$x^+ = \overline{A} x + \overline{B} u$ if and only if there exists a unique $\theta$ with
$(x, u) = M \theta$. -/
theorem steadyState_iff_existsUnique_of_isSteadyStateBasis
    [Fintype n_x] [Fintype n_u] [DecidableEq n_x]
    {A_bar : Matrix n_x n_x ℝ} {B_bar : Matrix n_x n_u ℝ}
    {M : Matrix (n_x ⊕ n_u) n_u ℝ} (hM : IsSteadyStateBasis A_bar B_bar M)
    (x : n_x → ℝ) (u : n_u → ℝ) :
    A_bar *ᵥ x + B_bar *ᵥ u = x ↔ ∃! θ : n_u → ℝ, pairVec x u = M *ᵥ θ := by
  constructor
  · intro hss
    obtain ⟨θ, hθ⟩ := hM.2.2 x u hss
    exact ⟨θ, hθ, fun θ' hθ' ↦ hM.2.1 (hθ'.symm.trans hθ)⟩
  · rintro ⟨θ, hθ, _⟩
    have hx : (M *ᵥ θ) ∘ Sum.inl = x := by
      ext i
      simpa using (congr_fun hθ (Sum.inl i)).symm
    have hu : (M *ᵥ θ) ∘ Sum.inr = u := by
      ext j
      simpa using (congr_fun hθ (Sum.inr j)).symm
    simpa [hx, hu] using steadyState_fixedPoint_of_isSteadyStateMatrix hM.1 θ

/-- Steady-state and reference tracking cost
$\ell_2(y, u, r, \theta) := \|(\overline{V} y, \overline{U} u) - M \theta\|_{Q_{\mathrm{c}}}^2
+ \|r - [C \ \ D] M \theta\|_{Q_{\mathrm{r}}}^2$
penalizing the distance of the center $(\overline{V} y, \overline{U} u)$ to the steady state
$M \theta$ and the distance of its output $[C \ \ D] M \theta$ to the reference $r$. -/
noncomputable def steadyStateTrackingCost
    [Fintype v] [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype n_z]
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (C : Matrix n_z n_x ℝ) (D : Matrix n_z n_u ℝ)
    (M : Matrix (n_x ⊕ n_u) n_u ℝ)
    (Qc : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ) (Qr : Matrix n_z n_z ℝ)
    (y : m → ℝ) (u : v × n_u → ℝ) (r : n_z → ℝ) (θ : n_u → ℝ) : ℝ :=
  quadNormSq Qc (pairVec (meanVertexMatrix V *ᵥ y) (meanControlMatrix U *ᵥ u) - M *ᵥ θ) +
    quadNormSq Qr (r - blockRow2 C D *ᵥ (M *ᵥ θ))

/-- Definitional expansion of `steadyStateTrackingCost`. -/
theorem steadyStateTrackingCost_def
    [Fintype v] [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype n_z]
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (C : Matrix n_z n_x ℝ) (D : Matrix n_z n_u ℝ)
    (M : Matrix (n_x ⊕ n_u) n_u ℝ)
    (Qc : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ) (Qr : Matrix n_z n_z ℝ)
    (y : m → ℝ) (u : v × n_u → ℝ) (r : n_z → ℝ) (θ : n_u → ℝ) :
    steadyStateTrackingCost V U C D M Qc Qr y u r θ =
      quadNormSq Qc (pairVec (meanVertexMatrix V *ᵥ y) (meanControlMatrix U *ᵥ u) - M *ᵥ θ) +
        quadNormSq Qr (r - blockRow2 C D *ᵥ (M *ᵥ θ)) := by
  unfold steadyStateTrackingCost; rfl

/-- When $Q_{\mathrm{c}}$ and $Q_{\mathrm{r}}$ are positive semidefinite,
$\ell_2(y, u, r, \theta) \ge 0$. -/
theorem steadyStateTrackingCost_nonneg
    [Fintype v] [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype n_z]
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (C : Matrix n_z n_x ℝ) (D : Matrix n_z n_u ℝ)
    (M : Matrix (n_x ⊕ n_u) n_u ℝ)
    {Qc : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ} {Qr : Matrix n_z n_z ℝ}
    (hQc : Qc.PosSemidef) (hQr : Qr.PosSemidef)
    (y : m → ℝ) (u : v × n_u → ℝ) (r : n_z → ℝ) (θ : n_u → ℝ) :
    0 ≤ steadyStateTrackingCost V U C D M Qc Qr y u r θ :=
  add_nonneg (quadNormSq_nonneg hQc _) (quadNormSq_nonneg hQr _)

/-- Optimal RCI stage cost
$\ell(y, u, r) := \inf_{\theta} (\ell_1(y, u) + \ell_2(y, u, r, \theta))$. -/
noncomputable def rciStageCost
    [Fintype v] [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype n_z]
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (C : Matrix n_z n_x ℝ) (D : Matrix n_z n_u ℝ)
    (M : Matrix (n_x ⊕ n_u) n_u ℝ)
    (Qv Qc : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ) (Qr : Matrix n_z n_z ℝ)
    (y : m → ℝ) (u : v × n_u → ℝ) (r : n_z → ℝ) : ℝ :=
  sInf (Set.range fun θ : n_u → ℝ ↦
    vertexDispersionCost V U Qv y u + steadyStateTrackingCost V U C D M Qc Qr y u r θ)

/-- Definitional expansion of `rciStageCost`. -/
theorem rciStageCost_def
    [Fintype v] [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype n_z]
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (C : Matrix n_z n_x ℝ) (D : Matrix n_z n_u ℝ)
    (M : Matrix (n_x ⊕ n_u) n_u ℝ)
    (Qv Qc : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ) (Qr : Matrix n_z n_z ℝ)
    (y : m → ℝ) (u : v × n_u → ℝ) (r : n_z → ℝ) :
    rciStageCost V U C D M Qv Qc Qr y u r =
      sInf (Set.range fun θ : n_u → ℝ ↦
        vertexDispersionCost V U Qv y u + steadyStateTrackingCost V U C D M Qc Qr y u r θ) := by
  unfold rciStageCost; rfl

/-- When $Q_{\mathrm{v}}, Q_{\mathrm{c}}, Q_{\mathrm{r}}$ are positive semidefinite,
$\ell(y, u, r) \le \ell_1(y, u) + \ell_2(y, u, r, \theta)$ for every steady-state parameter
$\theta$. -/
theorem rciStageCost_le
    [Fintype v] [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype n_z]
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (C : Matrix n_z n_x ℝ) (D : Matrix n_z n_u ℝ)
    (M : Matrix (n_x ⊕ n_u) n_u ℝ)
    {Qv Qc : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ} {Qr : Matrix n_z n_z ℝ}
    (hQv : Qv.PosSemidef) (hQc : Qc.PosSemidef) (hQr : Qr.PosSemidef)
    (y : m → ℝ) (u : v × n_u → ℝ) (r : n_z → ℝ) (θ : n_u → ℝ) :
    rciStageCost V U C D M Qv Qc Qr y u r ≤
      vertexDispersionCost V U Qv y u + steadyStateTrackingCost V U C D M Qc Qr y u r θ := by
  refine csInf_le ⟨0, ?_⟩ ⟨θ, rfl⟩
  rintro _ ⟨θ', rfl⟩
  exact add_nonneg (vertexDispersionCost_nonneg V U hQv y u)
    (steadyStateTrackingCost_nonneg V U C D M hQc hQr y u r θ')

/-- When $Q_{\mathrm{v}}, Q_{\mathrm{c}}, Q_{\mathrm{r}}$ are positive semidefinite,
$\ell(y, u, r) \ge 0$ for all $(y, u, r)$. -/
theorem rciStageCost_nonneg
    [Fintype v] [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype n_z]
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (C : Matrix n_z n_x ℝ) (D : Matrix n_z n_u ℝ)
    (M : Matrix (n_x ⊕ n_u) n_u ℝ)
    {Qv Qc : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ} {Qr : Matrix n_z n_z ℝ}
    (hQv : Qv.PosSemidef) (hQc : Qc.PosSemidef) (hQr : Qr.PosSemidef)
    (y : m → ℝ) (u : v × n_u → ℝ) (r : n_z → ℝ) :
    0 ≤ rciStageCost V U C D M Qv Qc Qr y u r := by
  refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨θ, rfl⟩
  exact add_nonneg (vertexDispersionCost_nonneg V U hQv y u)
    (steadyStateTrackingCost_nonneg V U C D M hQc hQr y u r θ)

/-- When $Q_{\mathrm{v}}, Q_{\mathrm{c}}, Q_{\mathrm{r}}$ are positive semidefinite, the optimal
RCI stage cost $(y, u) \mapsto \ell(y, u, r)$ is convex on $\mathbb{R}^m \times \mathbb{R}^{v n_u}$.
-/
theorem convexOn_rciStageCost
    [Fintype v] [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype n_z]
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (C : Matrix n_z n_x ℝ) (D : Matrix n_z n_u ℝ)
    (M : Matrix (n_x ⊕ n_u) n_u ℝ)
    {Qv Qc : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ} {Qr : Matrix n_z n_z ℝ}
    (hQv : Qv.PosSemidef) (hQc : Qc.PosSemidef) (hQr : Qr.PosSemidef)
    (r : n_z → ℝ) :
    ConvexOn ℝ Set.univ (fun yu : (m → ℝ) × (v × n_u → ℝ) ↦
      rciStageCost V U C D M Qv Qc Qr yu.1 yu.2 r) := by
  refine ⟨convex_univ, fun yu₁ _ yu₂ _ a b ha hb hab ↦ ?_⟩
  let f : (m → ℝ) → (v × n_u → ℝ) → (n_u → ℝ) → ℝ := fun y u θ ↦
    vertexDispersionCost V U Qv y u + steadyStateTrackingCost V U C D M Qc Qr y u r θ
  have hf_conv : ∀ θ₁ θ₂ : n_u → ℝ,
      f (a • yu₁.1 + b • yu₂.1) (a • yu₁.2 + b • yu₂.2) (a • θ₁ + b • θ₂) ≤
        a * f yu₁.1 yu₁.2 θ₁ + b * f yu₂.1 yu₂.2 θ₂ := by
    intro θ₁ θ₂
    have hdisp :
        vertexDispersionCost V U Qv (a • yu₁.1 + b • yu₂.1) (a • yu₁.2 + b • yu₂.2) ≤
          a * vertexDispersionCost V U Qv yu₁.1 yu₁.2 +
            b * vertexDispersionCost V U Qv yu₂.1 yu₂.2 := by
      simp only [vertexDispersionCost_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have harg :
          pairVec ((meanVertexMatrix V - V j) *ᵥ (a • yu₁.1 + b • yu₂.1))
              ((meanControlMatrix U - U j) *ᵥ (a • yu₁.2 + b • yu₂.2)) =
            a • pairVec ((meanVertexMatrix V - V j) *ᵥ yu₁.1)
                ((meanControlMatrix U - U j) *ᵥ yu₁.2) +
              b • pairVec ((meanVertexMatrix V - V j) *ᵥ yu₂.1)
                ((meanControlMatrix U - U j) *ᵥ yu₂.2) := by
        simp [Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [harg]
      simpa only [smul_eq_mul] using (convexOn_quadNormSq hQv).2 trivial trivial ha hb hab
    have hqc :
        quadNormSq Qc
            (pairVec (meanVertexMatrix V *ᵥ (a • yu₁.1 + b • yu₂.1))
              (meanControlMatrix U *ᵥ (a • yu₁.2 + b • yu₂.2)) - M *ᵥ (a • θ₁ + b • θ₂)) ≤
          a * quadNormSq Qc
              (pairVec (meanVertexMatrix V *ᵥ yu₁.1) (meanControlMatrix U *ᵥ yu₁.2) - M *ᵥ θ₁) +
            b * quadNormSq Qc
              (pairVec (meanVertexMatrix V *ᵥ yu₂.1) (meanControlMatrix U *ᵥ yu₂.2) - M *ᵥ θ₂) := by
      have harg :
          pairVec (meanVertexMatrix V *ᵥ (a • yu₁.1 + b • yu₂.1))
              (meanControlMatrix U *ᵥ (a • yu₁.2 + b • yu₂.2)) - M *ᵥ (a • θ₁ + b • θ₂) =
            a • (pairVec (meanVertexMatrix V *ᵥ yu₁.1) (meanControlMatrix U *ᵥ yu₁.2) - M *ᵥ θ₁) +
              b • (pairVec (meanVertexMatrix V *ᵥ yu₂.1)
                (meanControlMatrix U *ᵥ yu₂.2) - M *ᵥ θ₂) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, pairVec_add, pairVec_smul, smul_sub]
        abel
      rw [harg]
      simpa only [smul_eq_mul] using (convexOn_quadNormSq hQc).2 trivial trivial ha hb hab
    have hqr :
        quadNormSq Qr (r - blockRow2 C D *ᵥ (M *ᵥ (a • θ₁ + b • θ₂))) ≤
          a * quadNormSq Qr (r - blockRow2 C D *ᵥ (M *ᵥ θ₁)) +
            b * quadNormSq Qr (r - blockRow2 C D *ᵥ (M *ᵥ θ₂)) := by
      have harg :
          r - blockRow2 C D *ᵥ (M *ᵥ (a • θ₁ + b • θ₂)) =
            a • (r - blockRow2 C D *ᵥ (M *ᵥ θ₁)) + b • (r - blockRow2 C D *ᵥ (M *ᵥ θ₂)) := by
        ext k
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        linear_combination -r k * hab
      rw [harg]
      simpa only [smul_eq_mul] using (convexOn_quadNormSq hQr).2 trivial trivial ha hb hab
    simp only [f, steadyStateTrackingCost_def]
    linarith
  have hstep1 : ∀ θ₁ θ₂ : n_u → ℝ,
      rciStageCost V U C D M Qv Qc Qr (a • yu₁.1 + b • yu₂.1) (a • yu₁.2 + b • yu₂.2) r ≤
        a * f yu₁.1 yu₁.2 θ₁ + b * f yu₂.1 yu₂.2 θ₂ := fun θ₁ θ₂ ↦
    (rciStageCost_le V U C D M hQv hQc hQr _ _ r (a • θ₁ + b • θ₂)).trans (hf_conv θ₁ θ₂)
  have hstep2 : ∀ θ₁ : n_u → ℝ,
      rciStageCost V U C D M Qv Qc Qr (a • yu₁.1 + b • yu₂.1) (a • yu₁.2 + b • yu₂.2) r ≤
        a * f yu₁.1 yu₁.2 θ₁ + b * rciStageCost V U C D M Qv Qc Qr yu₂.1 yu₂.2 r := by
    intro θ₁
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simpa using hstep1 θ₁ 0
    · have hle : (rciStageCost V U C D M Qv Qc Qr (a • yu₁.1 + b • yu₂.1)
          (a • yu₁.2 + b • yu₂.2) r - a * f yu₁.1 yu₁.2 θ₁) / b ≤
          rciStageCost V U C D M Qv Qc Qr yu₂.1 yu₂.2 r := by
        refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
        rintro _ ⟨θ₂, rfl⟩
        rw [div_le_iff₀ hb_pos]
        have := hstep1 θ₁ θ₂
        linarith
      rw [div_le_iff₀ hb_pos] at hle
      linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] using hstep2 0
  · have hle : (rciStageCost V U C D M Qv Qc Qr (a • yu₁.1 + b • yu₂.1)
        (a • yu₁.2 + b • yu₂.2) r - b * rciStageCost V U C D M Qv Qc Qr yu₂.1 yu₂.2 r) / a ≤
        rciStageCost V U C D M Qv Qc Qr yu₁.1 yu₁.2 r := by
      refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨θ₁, rfl⟩
      rw [div_le_iff₀ ha_pos]
      have := hstep2 θ₁
      linarith
    rw [div_le_iff₀ ha_pos] at hle
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linarith

variable [Fintype m] [Fintype n_x] [Fintype n_u] [Fintype v]

/-- Set of RCI tube parameter pairs $\{(y, u) \mid (y, u, y) \in \mathbb{S}\}$. -/
def rciParameterSet
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) :
    Set ((m → ℝ) × (v × n_u → ℝ)) :=
  {yu | (yu.1, yu.2, yu.1) ∈ transitionSet A B F E V U d 𝒳 𝒰}

/-- Definitional expansion of `rciParameterSet`. -/
theorem rciParameterSet_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) :
    rciParameterSet A B F E V U d 𝒳 𝒰 =
      {yu | (yu.1, yu.2, yu.1) ∈ transitionSet A B F E V U d 𝒳 𝒰} := by
  unfold rciParameterSet; rfl

@[simp, grind =]
lemma mem_rciParameterSet_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {yu : (m → ℝ) × (v × n_u → ℝ)} :
    yu ∈ rciParameterSet A B F E V U d 𝒳 𝒰 ↔
      (yu.1, yu.2, yu.1) ∈ transitionSet A B F E V U d 𝒳 𝒰 := Iff.rfl

/-- The RCI parameter set $\{(y, u) \mid (y, u, y) \in \mathbb{S}\}$ is convex whenever
$\mathcal{X}$ and $\mathcal{U}$ are convex. -/
theorem convex_rciParameterSet
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰) :
    Convex ℝ (rciParameterSet A B F E V U d 𝒳 𝒰) := by
  intro yu₁ hyu₁ yu₂ hyu₂ a b ha hb hab
  exact convex_transitionSet A B F E V U d h𝒳 h𝒰 hyu₁ hyu₂ ha hb hab

/-- The RCI parameter set $\{(y, u) \mid (y, u, y) \in \mathbb{S}\}$ is closed whenever
$\mathcal{X}$ and $\mathcal{U}$ are closed. -/
theorem isClosed_rciParameterSet
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    (h𝒳 : IsClosed 𝒳) (h𝒰 : IsClosed 𝒰) :
    IsClosed (rciParameterSet A B F E V U d 𝒳 𝒰) := by
  have hcont : Continuous (fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ (yu.1, yu.2, yu.1)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_fst)
  exact (isClosed_transitionSet A B F E V U d h𝒳 h𝒰).preimage hcont

/-- Existence of a feasible RCI parameter pair $(y, u)$ satisfying $(y, u, y) \in \mathbb{S}$. -/
def HasFeasibleRCI
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) : Prop :=
  (rciParameterSet A B F E V U d 𝒳 𝒰).Nonempty

/-- Definitional expansion of `HasFeasibleRCI`. -/
theorem hasFeasibleRCI_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ)) :
    HasFeasibleRCI A B F E V U d 𝒳 𝒰 = (rciParameterSet A B F E V U d 𝒳 𝒰).Nonempty := by
  unfold HasFeasibleRCI; rfl

@[simp, grind =]
lemma hasFeasibleRCI_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} :
    HasFeasibleRCI A B F E V U d 𝒳 𝒰 ↔
      ∃ y u, (y, u, y) ∈ transitionSet A B F E V U d 𝒳 𝒰 := by
  simp [HasFeasibleRCI, Set.Nonempty, Prod.exists]

/-- Under `HasFeasibleRCI`, there exists a pair $(y, u)$ satisfying $(y, u, y) \in \mathbb{S}$
such that $X(y)$ is a Robust Control Invariant (RCI) set. -/
theorem exists_isRCISet_of_hasFeasibleRCI
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)} {𝒲 : Set (n_x → ℝ)}
    (hfeas : HasFeasibleRCI A B F E V U d 𝒳 𝒰)
    (hV : HasVertexParameterization F E V)
    (hd : IsDisturbanceSupport F 𝒲 d)
    (h𝒳 : Convex ℝ 𝒳) (h𝒰 : Convex ℝ 𝒰) :
    ∃ y u, (y, u, y) ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧
      IsRCISet (uncertaintyPolytope A B) 𝒳 𝒰 𝒲 (configPolytope F y) := by
  obtain ⟨y, u, hyu⟩ := hasFeasibleRCI_iff.mp hfeas
  exact ⟨y, u, hyu, isRCISet_configPolytope_of_mem_transitionSet hyu hV hd h𝒳 h𝒰⟩

/-- Optimal RCI cost
$\mathcal{C}_{\mathrm{o}}(r) := \inf_{(y, u, y) \in \mathbb{S}} \ell(y, u, r)$. -/
noncomputable def optimalRCIValue
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ) (r : n_z → ℝ) : ℝ :=
  sInf ((fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r) ''
    rciParameterSet A B F E V U d 𝒳 𝒰)

/-- Definitional expansion of `optimalRCIValue`. -/
theorem optimalRCIValue_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ) (r : n_z → ℝ) :
    optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r =
      sInf ((fun yu : (m → ℝ) × (v × n_u → ℝ) ↦ ℓ yu.1 yu.2 r) ''
        rciParameterSet A B F E V U d 𝒳 𝒰) := by
  unfold optimalRCIValue; rfl

/-- A pair $(y_{\mathrm{o}}, u_{\mathrm{o}})$ is an optimal RCI parameter pair for reference $r$
if $(y_{\mathrm{o}}, u_{\mathrm{o}}, y_{\mathrm{o}}) \in \mathbb{S}$ and it minimizes
$\ell(y, u, r)$ over all $(y, u, y) \in \mathbb{S}$. -/
def IsOptimalRCI
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ) (r : n_z → ℝ)
    (y_o : m → ℝ) (u_o : v × n_u → ℝ) : Prop :=
  (y_o, u_o) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 ∧
    ∀ y u, (y, u) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 → ℓ y_o u_o r ≤ ℓ y u r

/-- Definitional expansion of `IsOptimalRCI`. -/
theorem isOptimalRCI_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ) (r : n_z → ℝ)
    (y_o : m → ℝ) (u_o : v × n_u → ℝ) :
    IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ r y_o u_o =
      ((y_o, u_o) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 ∧
        ∀ y u, (y, u) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 → ℓ y_o u_o r ≤ ℓ y u r) := by
  unfold IsOptimalRCI; rfl

@[simp, grind =]
lemma isOptimalRCI_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ} {r : n_z → ℝ}
    {y_o : m → ℝ} {u_o : v × n_u → ℝ} :
    IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ r y_o u_o ↔
      (y_o, u_o) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 ∧
        ∀ y u, (y, u) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 → ℓ y_o u_o r ≤ ℓ y u r := Iff.rfl

/-- If $(y_{\mathrm{o}}, u_{\mathrm{o}})$ is an optimal RCI parameter pair for reference $r$, then
$\mathcal{C}_{\mathrm{o}}(r) = \ell(y_{\mathrm{o}}, u_{\mathrm{o}}, r)$. -/
theorem optimalRCIValue_eq_of_isOptimalRCI
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ} {r : n_z → ℝ}
    {y_o : m → ℝ} {u_o : v × n_u → ℝ}
    (hopt : IsOptimalRCI A B F E V U d 𝒳 𝒰 ℓ r y_o u_o) :
    optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r = ℓ y_o u_o r := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨ℓ y_o u_o r, ?_⟩ ⟨(y_o, u_o), hopt.1, rfl⟩
    rintro _ ⟨⟨y, u⟩, hyu, rfl⟩
    exact hopt.2 y u hyu
  · refine le_csInf ⟨ℓ y_o u_o r, ⟨(y_o, u_o), hopt.1, rfl⟩⟩ ?_
    rintro _ ⟨⟨y, u⟩, hyu, rfl⟩
    exact hopt.2 y u hyu

/-! ## Section 2.5: Tube MPC with Stabilizing Initial and Terminal Costs -/

/-- Feasibility of a tube and control sequence $(\mathbf{y}, \mathbf{u})$ for the fixed-reference
CCTMPC problem with terminal region $\mathbb{X}_N$:
$F x \le y_0$, $y_N \in \mathbb{X}_N$, and $(y_k, u_k, y_{k+1}) \in \mathbb{S}$ for all
$0 \le k < N$. -/
def IsFeasibleEconomicCCTMPC
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (𝕏_N : Set (m → ℝ)) (N : ℕ) (x : n_x → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ) : Prop :=
  F *ᵥ x ≤ y 0 ∧ y N ∈ 𝕏_N ∧
    ∀ k < N, (y k, u k, y (k + 1)) ∈ transitionSet A B F E V U d 𝒳 𝒰

/-- Definitional expansion of `IsFeasibleEconomicCCTMPC`. -/
theorem isFeasibleEconomicCCTMPC_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (𝕏_N : Set (m → ℝ)) (N : ℕ) (x : n_x → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ) :
    IsFeasibleEconomicCCTMPC A B F E V U d 𝒳 𝒰 𝕏_N N x y u =
      (F *ᵥ x ≤ y 0 ∧ y N ∈ 𝕏_N ∧
        ∀ k < N, (y k, u k, y (k + 1)) ∈ transitionSet A B F E V U d 𝒳 𝒰) := by
  unfold IsFeasibleEconomicCCTMPC; rfl

@[simp, grind =]
lemma isFeasibleEconomicCCTMPC_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {𝕏_N : Set (m → ℝ)} {N : ℕ} {x : n_x → ℝ}
    {y : ℕ → m → ℝ} {u : ℕ → v × n_u → ℝ} :
    IsFeasibleEconomicCCTMPC A B F E V U d 𝒳 𝒰 𝕏_N N x y u ↔
      F *ᵥ x ≤ y 0 ∧ y N ∈ 𝕏_N ∧
        ∀ k < N, (y k, u k, y (k + 1)) ∈ transitionSet A B F E V U d 𝒳 𝒰 := Iff.rfl

/-- Objective function
$L_0(y_0, r) + \sum_{k=0}^{N-1} \ell(y_k, u_k, r) + L_N(y_N, r)$
of the stabilizing initial/terminal cost CCTMPC problem. -/
def economicCCTMPCObj
    (L₀ L_N : (m → ℝ) → (n_z → ℝ) → ℝ)
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (N : ℕ) (r : n_z → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ) : ℝ :=
  L₀ (y 0) r + (∑ k ∈ Finset.range N, ℓ (y k) (u k) r) + L_N (y N) r

omit [Fintype m] [Fintype n_u] [Fintype v] in
/-- Definitional expansion of `economicCCTMPCObj`. -/
theorem economicCCTMPCObj_def
    (L₀ L_N : (m → ℝ) → (n_z → ℝ) → ℝ)
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ)
    (N : ℕ) (r : n_z → ℝ)
    (y : ℕ → m → ℝ) (u : ℕ → v × n_u → ℝ) :
    economicCCTMPCObj L₀ L_N ℓ N r y u =
      L₀ (y 0) r + (∑ k ∈ Finset.range N, ℓ (y k) (u k) r) + L_N (y N) r := by
  unfold economicCCTMPCObj; rfl

/-- Feasibility predicate $(y, u, y^+) \in \mathbb{S} \land y = y^+$ for the split-variable
optimal RCI reformulation with equality constraint $y = y^+$. -/
def IsFeasibleSplitRCI
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ)) : Prop :=
  tr ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧ tr.1 = tr.2.2

/-- Definitional expansion of `IsFeasibleSplitRCI`. -/
theorem isFeasibleSplitRCI_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ)) :
    IsFeasibleSplitRCI A B F E V U d 𝒳 𝒰 tr =
      (tr ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧ tr.1 = tr.2.2) := by
  unfold IsFeasibleSplitRCI; rfl

@[simp, grind =]
lemma isFeasibleSplitRCI_iff
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ)} :
    IsFeasibleSplitRCI A B F E V U d 𝒳 𝒰 tr ↔
      tr ∈ transitionSet A B F E V U d 𝒳 𝒰 ∧ tr.1 = tr.2.2 := Iff.rfl

/-- Equivalence between split-variable RCI feasibility of $(y, u, y^+)$ and membership of
$(y, u)$ in `rciParameterSet` with $y^+ = y$. -/
theorem isFeasibleSplitRCI_iff_mem_rciParameterSet
    {A : p → Matrix n_x n_x ℝ} {B : p → Matrix n_x n_u ℝ}
    {F : Matrix m n_x ℝ} {E : Matrix e m ℝ}
    {V : v → Matrix n_x m ℝ} {U : v → Matrix n_u (v × n_u) ℝ}
    {d : m → ℝ} {𝒳 : Set (n_x → ℝ)} {𝒰 : Set (n_u → ℝ)}
    {y : m → ℝ} {u : v × n_u → ℝ} {y_next : m → ℝ} :
    IsFeasibleSplitRCI A B F E V U d 𝒳 𝒰 (y, u, y_next) ↔
      (y, u) ∈ rciParameterSet A B F E V U d 𝒳 𝒰 ∧ y = y_next := by
  constructor
  · rintro ⟨htr, hEq⟩
    change y = y_next at hEq
    subst hEq
    exact ⟨htr, rfl⟩
  · rintro ⟨hyu, rfl⟩
    exact ⟨hyu, rfl⟩

/-- Optimal value of the split-variable RCI problem
$\inf \{\ell(y, u, r) \mid (y, u, y^+) \in \mathbb{S}, \ y = y^+\}$. -/
noncomputable def optimalSplitRCIValue
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ) (r : n_z → ℝ) : ℝ :=
  sInf ((fun tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) ↦ ℓ tr.1 tr.2.1 r) ''
    {tr | IsFeasibleSplitRCI A B F E V U d 𝒳 𝒰 tr})

/-- Definitional expansion of `optimalSplitRCIValue`. -/
theorem optimalSplitRCIValue_def
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ) (r : n_z → ℝ) :
    optimalSplitRCIValue A B F E V U d 𝒳 𝒰 ℓ r =
      sInf ((fun tr : (m → ℝ) × (v × n_u → ℝ) × (m → ℝ) ↦ ℓ tr.1 tr.2.1 r) ''
        {tr | IsFeasibleSplitRCI A B F E V U d 𝒳 𝒰 tr}) := by
  unfold optimalSplitRCIValue; rfl

/-- The split-variable RCI problem with constraint $y = y^+$ has the exact same optimal value
$\mathcal{C}_{\mathrm{o}}(r)$ as the unsplit RCI problem. -/
theorem optimalSplitRCIValue_eq_optimalRCIValue
    (A : p → Matrix n_x n_x ℝ) (B : p → Matrix n_x n_u ℝ)
    (F : Matrix m n_x ℝ) (E : Matrix e m ℝ)
    (V : v → Matrix n_x m ℝ) (U : v → Matrix n_u (v × n_u) ℝ)
    (d : m → ℝ) (𝒳 : Set (n_x → ℝ)) (𝒰 : Set (n_u → ℝ))
    (ℓ : (m → ℝ) → (v × n_u → ℝ) → (n_z → ℝ) → ℝ) (r : n_z → ℝ) :
    optimalSplitRCIValue A B F E V U d 𝒳 𝒰 ℓ r =
      optimalRCIValue A B F E V U d 𝒳 𝒰 ℓ r := by
  rw [optimalSplitRCIValue_def, optimalRCIValue_def]
  congr 1
  ext c
  constructor
  · rintro ⟨⟨y, u, y_next⟩, ⟨htr, hEq⟩, rfl⟩
    change y = y_next at hEq
    subst hEq
    exact ⟨(y, u), htr, rfl⟩
  · rintro ⟨⟨y, u⟩, hyu, rfl⟩
    exact ⟨(y, u, y), ⟨hyu, rfl⟩, rfl⟩

end OptimalRCISet

end Papers.arxiv_2405_03629
