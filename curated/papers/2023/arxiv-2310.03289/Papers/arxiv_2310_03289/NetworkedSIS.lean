module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks A. Butler, Philip E. Paré,
   "Collaborative Safety-Critical Control for Dynamically Coupled Networked Systems",
   arXiv:2310.03289 (v1), https://arxiv.org/abs/2310.03289. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03289.CollaborativeCBF
public import Mathlib.Data.Matrix.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Networked SIS Epidemic Process and Collaborative Safety Application

Formalization of Section 5 of Brooks A. Butler and Philip E. Paré,
*"Collaborative Safety-Critical Control for Dynamically Coupled Networked Systems"*
(`arXiv:2310.03289v1`), instantiating the Section 2 `ControlAffineNetwork` and Section 3 CCBF
(`CollaborativeCBF`) framework on the coupled networked SIS epidemic model, verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Networked SIS model as a `ControlAffineNetwork`**:
   scalar coordinates `sisCoord`/`sisVec`, parameter structure `NetworkedSIS`, digraph `sisGraph`,
   `sisToNetwork`, exact coordinate vector field `sisVectorField_coord`, local Lipschitz regularity
   `sisToNetwork_isLocallyLipschitz`, and control set compactness
   `sisControlSet_nonempty_convex_closed_compact`.
2. **Hypercube forward invariance**: `sisCube` and `sisCube_forwardInvariant` via a $C^1$ quadratic
   slack potential and Grönwall comparison (`ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc`).
3. **Barriers, safe sets, and linear gains**: `sisBarrier`, `sisNodeSafeSet`, `sisNetSafeSet`, and
   `sisLinearGain_isClassK_iff`.
4. **Exact Lie derivatives and CCBF residuals**: `sis_nodeLfH`, `sis_nodeLgH`, `sis_nodeLfiSqH`,
   `sis_nodeLgiSqHQuad`, `sis_nodeLfjLfiH`, `sis_ccbfCouplingCoeff`, `sis_nodeLgiLfiH`,
   `sis_nodeLfiLgiH`, `sis_ccbfPsi1`, `sis_ccbfPsi2_full`, and `sis_ccbfPsi2_full_of_nonneg`.
5. **Non-interference and CCBF invariance**: `sis_coupling_inner_nonneg`,
   `sis_weaklyNonInterfering_iff`, `sis_weaklyNonInterfering_of_safe_pos`, and
   `sis_ccbf_forward_invariant`.
6. **Three-node benchmark, discrepancy witnesses, and collaboration necessity**:
   `sisBenchmark3`, `sisBenchInit`, `sis_nodeLfiSqH_paper_discrepancy`,
   `sis_nodeLfjLfiH_paper_discrepancy`, `sis_ccbfCouplingCoeff_paper_discrepancy`,
   `sisBenchmark3_boundary_not_weaklyNonInterfering`, `sisBenchmark3_init_jointly_feasible`,
   `sisBenchmark3_collaboration_needed`, and `sisBenchmark3_corner_infeasible_psi1`.

## Main declarations

* `sisDim`, `sisCoord`, `sisVec`, `NetworkedSIS`, `sisGraph`, `sisDriftScalar`, `sisToNetwork`,
  `sisVectorField_coord`, `sisToNetwork_isLocallyLipschitz`.
* `sisCube`, `sisCube_forwardInvariant`, `sisBarrier`, `sisNodeSafeSet`, `sisNetSafeSet`,
  `sisLinearGain_isClassK_iff`.
* `sis_nodeLfH`, `sis_nodeLgH`, `sis_nodeLfiSqH`, `sis_nodeLgiSqHQuad`, `sis_nodeLfjLfiH`,
  `sis_ccbfCouplingCoeff`, `sis_nodeLgiLfiH`, `sis_nodeLfiLgiH`, `sis_ccbfPsi1`,
  `sis_ccbfPsi2_full`, `sis_ccbfPsi2_full_of_nonneg`.
* `sis_coupling_inner_nonneg`, `sis_weaklyNonInterfering_iff`,
  `sis_weaklyNonInterfering_of_safe_pos`, `sis_ccbf_forward_invariant`.
* `sisBenchmark3`, `sisBenchInit`, `sisBenchCollab`, `sisBenchCorner`,
  `sis_nodeLfiSqH_paper_discrepancy`, `sis_nodeLfjLfiH_paper_discrepancy`,
  `sis_ccbfCouplingCoeff_paper_discrepancy`, `sisBenchmark3_boundary_not_weaklyNonInterfering`,
  `sisBenchmark3_init_jointly_feasible`, `sisBenchmark3_collabState_mem_sets`,
  `sisBenchmark3_collaboration_needed`, `sisBenchmark3_corner_infeasible_psi1`.

## Source correspondence

* `main.tex` (`\label{sec:applications}`, lines 716–776):
  `\label{eq:sis_networked}` (`lines 721–725`), `\label{eq:sis_indv_bar_func}` and
  `\label{eq:sis_indv_safe_set}` (`lines 726–734`), 3-node benchmark and Lie derivatives
  (`lines 735–747`), and non-interference / simulation (`lines 748–775`).

## Formalization Notes

* Section 5 (`lines 733, 740, 742, 743, 752`) of `arXiv:2310.03289v1`:
  - `line 740`: published $\mathcal{L}_{f_i}^2 h_i(x)$ omits $+\sum_{j \in \mathcal{N}_i^+}
    \beta_{ij} x_j$ in the factor multiplying $f_i(x)$ (`sis_nodeLfiSqH_paper_discrepancy`).
  - `line 742`: published $\mathcal{L}_{f_j}\mathcal{L}_{f_i} h_i(x)$ has an extraneous factor $x_j$
    (`sis_nodeLfjLfiH_paper_discrepancy`).
  - `lines 743, 752`: published $\mathcal{L}_{g_j}\mathcal{L}_{f_i} h_i(x)$ has an extraneous $x_j$
    factor ($x_j^2$ instead of $x_j$; correspondingly $x_i^2$ on `line 752`), witnessed by
    `sis_ccbfCouplingCoeff_paper_discrepancy`.
  - `line 733`: linear gains require `0 < c` (`sisLinearGain_isClassK_iff`); `line 752`: strict
    weak non-interference fails at boundary states
    (`sisBenchmark3_boundary_not_weaklyNonInterfering`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2310_03289

/-! ## 1. Scalar Coordinates and Networked SIS Construction -/

section SISModel

/-- Uniform scalar state and control dimension (`1`) at every node of an `n`-node SIS network. -/
abbrev sisDim (n : ℕ) : Fin n → ℕ := fun _ ↦ 1

/-- Extract the scalar value of a vector in `EuclideanSpace ℝ (Fin 1)`. -/
def sisCoord (z : EuclideanSpace ℝ (Fin 1)) : ℝ := z 0

theorem sisCoord_def (z : EuclideanSpace ℝ (Fin 1)) : sisCoord z = z 0 := rfl

/-- Embed a real scalar into `EuclideanSpace ℝ (Fin 1)`. -/
def sisVec (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ r)

theorem sisVec_def (r : ℝ) : sisVec r = WithLp.toLp 2 (fun _ ↦ r) := rfl

@[simp, grind =] theorem sisCoord_sisVec (r : ℝ) : sisCoord (sisVec r) = r := rfl

@[simp, grind =] theorem sisVec_sisCoord (z : EuclideanSpace ℝ (Fin 1)) :
    sisVec (sisCoord z) = z := by ext k; fin_cases k; rfl

@[simp, grind =] theorem sisCoord_zero : sisCoord 0 = 0 := rfl

@[simp, grind =] theorem sisCoord_add (z₁ z₂ : EuclideanSpace ℝ (Fin 1)) :
    sisCoord (z₁ + z₂) = sisCoord z₁ + sisCoord z₂ := rfl

@[simp, grind =] theorem sisCoord_sub (z₁ z₂ : EuclideanSpace ℝ (Fin 1)) :
    sisCoord (z₁ - z₂) = sisCoord z₁ - sisCoord z₂ := rfl

@[simp, grind =] theorem sisCoord_neg (z : EuclideanSpace ℝ (Fin 1)) :
    sisCoord (-z) = -sisCoord z := rfl

@[simp, grind =] theorem sisCoord_smul (c : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    sisCoord (c • z) = c * sisCoord z := rfl

@[simp] theorem sisVec_zero : sisVec 0 = 0 := by ext k; rfl
@[simp] theorem sisVec_add (a b : ℝ) : sisVec (a + b) = sisVec a + sisVec b := by ext k; rfl
@[simp] theorem sisVec_sub (a b : ℝ) : sisVec (a - b) = sisVec a - sisVec b := by ext k; rfl
@[simp] theorem sisVec_neg (a : ℝ) : sisVec (-a) = -sisVec a := by ext k; rfl
@[simp] theorem sisVec_smul (c a : ℝ) : sisVec (c * a) = c • sisVec a := by ext k; rfl

/-- Real inner product on `EuclideanSpace ℝ (Fin 1)` equals the product of scalar coordinates. -/
@[scoped simp]
theorem inner_euclidean_fin_one (z₁ z₂ : EuclideanSpace ℝ (Fin 1)) :
    ⟪z₁, z₂⟫_ℝ = sisCoord z₁ * sisCoord z₂ := by
  rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]; simp [sisCoord, mul_comm]

/-- Inner product of two scalar vectors `sisVec a` and `sisVec b` equals `a * b`. -/
@[grind =] theorem inner_sisVec (a b : ℝ) : ⟪sisVec a, sisVec b⟫_ℝ = a * b := by simp

/-- Euclidean norm of `sisVec a` equals `|a|`. -/
theorem norm_sisVec (a : ℝ) : ‖sisVec a‖ = |a| := by
  have h : ‖sisVec a‖ ^ 2 = |a| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Finset.sum_singleton]; simp [sisVec, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp h

/-- Continuous linear map projecting `EuclideanSpace ℝ (Fin 1)` onto its scalar coordinate. -/
noncomputable def sisCoordL : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

@[simp, grind =]
theorem sisCoordL_apply (z : EuclideanSpace ℝ (Fin 1)) : sisCoordL z = sisCoord z := rfl

/-- Continuous linear map embedding `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def sisVecL : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.mkContinuous
    ({ toFun := sisVec, map_add' := sisVec_add, map_smul' := fun c a ↦ by simp } :
      ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
    1 (fun a ↦ by change ‖sisVec a‖ ≤ 1 * ‖a‖; rw [one_mul, norm_sisVec, Real.norm_eq_abs])

@[simp, grind =] theorem sisVecL_apply (a : ℝ) : sisVecL a = sisVec a := rfl

/-- Fréchet derivative of `sisCoord` is `sisCoordL`. -/
theorem hasFDerivAt_sisCoord (z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt sisCoord sisCoordL z := sisCoordL.hasFDerivAt

/-- Fréchet derivative of `sisVec` is `sisVecL`. -/
theorem hasFDerivAt_sisVec (r : ℝ) : HasFDerivAt sisVec sisVecL r := by
  rw [show sisVec = (sisVecL : ℝ → EuclideanSpace ℝ (Fin 1)) from funext fun _ ↦ rfl]
  exact sisVecL.hasFDerivAt

/-- Chain-rule derivative of `s ↦ sisCoord (φ s)` within `T`. -/
theorem hasDerivAt_sisCoord_comp {φ : ℝ → EuclideanSpace ℝ (Fin 1)}
    {d : EuclideanSpace ℝ (Fin 1)} {T : Set ℝ} {t : ℝ} (hφ : HasDerivWithinAt φ d T t) :
    HasDerivWithinAt (fun s ↦ sisCoord (φ s)) (sisCoord d) T t :=
  (hasFDerivAt_sisCoord (φ t)).comp_hasDerivWithinAt t hφ

/-- Parameters defining an `n`-node networked susceptible-infected-susceptible (SIS) epidemic
process with healing-rate boost control. -/
@[ext]
structure NetworkedSIS (n : ℕ) where
  /-- Baseline recovery rates $\gamma_i > 0$. -/
  γ : Fin n → ℝ
  /-- Infection coupling matrix $\beta_{ij} \ge 0$ (infection rate from node $j$ to node $i$). -/
  β : Matrix (Fin n) (Fin n) ℝ
  /-- Upper limits $\bar{u}_i \ge 0$ on the healing-rate control boost $\mathcal{U}_i =
  [0, \bar{u}_i]$. -/
  ubar : Fin n → ℝ
  /-- Maximum acceptable infected-population thresholds $\bar{x}_i \in (0, 1]$. -/
  xbar : Fin n → ℝ

/-- Coupling digraph of `sis`: node `i` has an incoming edge from `j ≠ i` precisely when the
infection rate `sis.β i j` is strictly positive. -/
def sisGraph {n : ℕ} (sis : NetworkedSIS n) : Digraph (Fin n) where
  Adj i j := i ≠ j ∧ 0 < sis.β i j

theorem sisGraph_adj_iff {n : ℕ} (sis : NetworkedSIS n) (i j : Fin n) :
    (sisGraph sis).Adj i j ↔ i ≠ j ∧ 0 < sis.β i j := Iff.rfl

@[grind =]
theorem mem_inNeighbors_sisGraph_iff {n : ℕ} (sis : NetworkedSIS n) (i j : Fin n) :
    j ∈ inNeighbors (sisGraph sis) i ↔ j ≠ i ∧ 0 < sis.β i j := by
  simp [mem_inNeighbors_iff, sisGraph_adj_iff, ne_comm]

@[grind =]
theorem mem_outNeighbors_sisGraph_iff {n : ℕ} (sis : NetworkedSIS n) (i j : Fin n) :
    j ∈ outNeighbors (sisGraph sis) i ↔ j ≠ i ∧ 0 < sis.β j i := by
  simp [mem_outNeighbors_iff, sisGraph_adj_iff, ne_comm]

/-- For nonnegative coupling weights `hβ : ∀ i j, 0 ≤ sis.β i j`, summing `sis.β i j * ϕ j` over
all `j : Fin n` decomposes into the self-infection term `sis.β i i * ϕ i` plus the sum over
`inNeighbors (sisGraph sis) i`. -/
theorem sis_sum_inNeighbors_add_diag {n : ℕ} (sis : NetworkedSIS n)
    (hβ : ∀ i j, 0 ≤ sis.β i j) (i : Fin n) (ϕ : Fin n → ℝ) :
    sis.β i i * ϕ i + ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * ϕ j.1 =
      ∑ j : Fin n, sis.β i j * ϕ j := by
  classical
  have hsub : ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * ϕ j.1 =
      ∑ j ∈ inNeighbors (sisGraph sis) i, sis.β i j * ϕ j := by
    rw [← Finset.sum_coe_sort (inNeighbors (sisGraph sis) i)]
  rw [hsub]
  have hsplit : ∑ j : Fin n, sis.β i j * ϕ j =
      sis.β i i * ϕ i + ∑ j ∈ Finset.univ.erase i, sis.β i j * ϕ j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ sis.β i j * ϕ j) (Finset.mem_univ i)]
  rw [hsplit]
  congr 1
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj1 hj2 ↦ ?_)
  · exact Finset.mem_erase.mpr ⟨(mem_inNeighbors_sisGraph_iff sis i j).mp hj |>.1,
      Finset.mem_univ j⟩
  · have hne : j ≠ i := (Finset.mem_erase.mp hj1).1
    have hnotpos : ¬ 0 < sis.β i j := fun hpos ↦
      hj2 ((mem_inNeighbors_sisGraph_iff sis i j).mpr ⟨hne, hpos⟩)
    have hzero : sis.β i j = 0 := le_antisymm (not_lt.mp hnotpos) (hβ i j)
    simp [hzero]

/-- Scalar control-free SIS drift at node `i` evaluated on
`OneHopState (sisGraph sis) (sisDim n) i`. -/
noncomputable def sisDriftScalar {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) : ℝ :=
  -sis.γ i * sisCoord x_oh.fst +
    (1 - sisCoord x_oh.fst) *
      (sis.β i i * sisCoord x_oh.fst +
        ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * sisCoord (x_oh.snd j))

theorem sisDriftScalar_def {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) :
    sisDriftScalar sis i x_oh =
      -sis.γ i * sisCoord x_oh.fst +
        (1 - sisCoord x_oh.fst) *
          (sis.β i i * sisCoord x_oh.fst +
            ∑ j : inNeighbors (sisGraph sis) i,
              sis.β i j.1 * sisCoord (x_oh.snd j)) := rfl

/-- Evaluation of `sisDriftScalar` on `oneHopProj (sisGraph sis) (sisDim n) i x` for nonnegative
coupling matrix `sis.β`. -/
theorem sisDriftScalar_oneHopProj {n : ℕ} (sis : NetworkedSIS n)
    (hβ : ∀ i j, 0 ≤ sis.β i j) (i : Fin n) (x : NetState (sisDim n)) :
    sisDriftScalar sis i (oneHopProj (sisGraph sis) (sisDim n) i x) =
      -sis.γ i * sisCoord (x i) +
        (1 - sisCoord (x i)) * ∑ j : Fin n, sis.β i j * sisCoord (x j) := by
  simp only [sisDriftScalar_def, oneHopProj_apply, oneHopPack_fst, oneHopPack_snd,
    inNeighborStateProj_apply]
  rw [sis_sum_inNeighbors_add_diag sis hβ i (fun j ↦ sisCoord (x j))]

@[simp]
theorem sisCoord_oneHopProj_fst {n : ℕ} (G : Digraph (Fin n)) (x : NetState (sisDim n))
    (i : Fin n) : sisCoord (oneHopProj G (sisDim n) i x).fst = sisCoord (x i) := rfl

@[grind =]
theorem sisCoord_oneHopProj_snd {n : ℕ} (G : Digraph (Fin n)) (x : NetState (sisDim n))
    (i : Fin n) (j : inNeighbors G i) :
    sisCoord ((oneHopProj G (sisDim n) i x).snd j) = sisCoord (x j.1) := by
  simp [oneHopProj_apply, inNeighborStateProj_apply]

/-- Networked SIS epidemic system packaged as a `ControlAffineNetwork`. -/
noncomputable def sisToNetwork {n : ℕ} (sis : NetworkedSIS n) :
    ControlAffineNetwork n (sisDim n) (sisDim n) where
  graph := sisGraph sis
  drift i x_oh := sisVec (sisDriftScalar sis i x_oh)
  actuation i x_i := (-sisCoord x_i) • ContinuousLinearMap.id ℝ (NodeControl (sisDim n) i)
  controlSet i := {u_i : NodeControl (sisDim n) i | sisCoord u_i ∈ Icc 0 (sis.ubar i)}

@[simp, grind =] theorem sisToNetwork_graph {n : ℕ} (sis : NetworkedSIS n) :
    (sisToNetwork sis).graph = sisGraph sis := rfl

@[simp, grind =] theorem sisToNetwork_drift {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) :
    (sisToNetwork sis).drift i x_oh = sisVec (sisDriftScalar sis i x_oh) := rfl

@[simp, grind =] theorem sisToNetwork_actuation {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_i : NodeState (sisDim n) i) (u_i : NodeControl (sisDim n) i) :
    (sisToNetwork sis).actuation i x_i u_i = (-sisCoord x_i) • u_i := rfl

@[simp, grind =] theorem mem_sisControlSet_iff {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (u_i : NodeControl (sisDim n) i) :
    u_i ∈ (sisToNetwork sis).controlSet i ↔ sisCoord u_i ∈ Icc 0 (sis.ubar i) := Iff.rfl

/-- Exact coordinate formula: for nonnegative `β`, the `i`-th coordinate of
`netVectorField (sisToNetwork sis) x u` equals
`-(γ_i + u_i) * x_i + (1 - x_i) * ∑ j, β_{ij} * x_j`. -/
theorem sisVectorField_coord {n : ℕ} (sis : NetworkedSIS n) (hβ : ∀ i j, 0 ≤ sis.β i j)
    (x : NetState (sisDim n)) (u : NetControl (sisDim n)) (i : Fin n) :
    sisCoord (netVectorField (sisToNetwork sis) x u i) =
      -(sis.γ i + sisCoord (u i)) * sisCoord (x i) +
        (1 - sisCoord (x i)) * ∑ j : Fin n, sis.β i j * sisCoord (x j) := by
  rw [netVectorField_apply, nodeVectorField_def]
  change sisCoord ((sisToNetwork sis).drift i (oneHopProj (sisGraph sis) (sisDim n) i x) +
      (sisToNetwork sis).actuation i (x i) (u i)) = _
  rw [sisToNetwork_drift, sisToNetwork_actuation, sisCoord_add, sisCoord_sisVec, sisCoord_smul,
    sisDriftScalar_oneHopProj sis hβ i x]
  ring

/-- Smoothness (`ContDiff ℝ ⊤`) of `sisDriftScalar sis i`. -/
theorem contDiff_sisDriftScalar {n : ℕ} (sis : NetworkedSIS n) (i : Fin n) :
    ContDiff ℝ ⊤ (sisDriftScalar sis i) := by
  let x1 := sisCoordL.comp (oneHopFst (sisGraph sis) (sisDim n) i)
  let xnb : inNeighbors (sisGraph sis) i → OneHopState (sisGraph sis) (sisDim n) i →L[ℝ] ℝ :=
    fun j ↦ sisCoordL.comp ((inNeighborStateCoordProj (sisGraph sis) (sisDim n) i j).comp
      (oneHopSnd (sisGraph sis) (sisDim n) i))
  have hfn : sisDriftScalar sis i = fun x_oh ↦ -sis.γ i * x1 x_oh + (1 - x1 x_oh) *
      (sis.β i i * x1 x_oh + ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * xnb j x_oh) := by
    funext x_oh; rfl
  rw [hfn]
  have hx1 : ContDiff ℝ ⊤ x1 := x1.contDiff
  have hsum : ContDiff ℝ ⊤ (fun x_oh ↦
      ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * xnb j x_oh) :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (xnb j).contDiff
  exact (contDiff_const.mul hx1).add
    ((contDiff_const.sub hx1).mul ((contDiff_const.mul hx1).add hsum))

/-- The networked SIS system `sisToNetwork sis` satisfies `IsLocallyLipschitzNetwork`. -/
theorem sisToNetwork_isLocallyLipschitz {n : ℕ} (sis : NetworkedSIS n) :
    IsLocallyLipschitzNetwork (sisToNetwork sis) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hd : (sisToNetwork sis).drift i = fun x_oh ↦ sisVecL (sisDriftScalar sis i x_oh) := by
      funext x_oh; rfl
    rw [hd]
    exact ((sisVecL.contDiff.comp (contDiff_sisDriftScalar sis i)).of_le (by simp)).locallyLipschitz
  · let A : NodeState (sisDim n) i →L[ℝ]
        (NodeControl (sisDim n) i →L[ℝ] NodeState (sisDim n) i) :=
      (-sisCoordL).smulRight (ContinuousLinearMap.id ℝ (NodeControl (sisDim n) i))
    have ha : (sisToNetwork sis).actuation i = A := by ext x_i u_i k; simp [A, sisToNetwork]
    rw [ha]; exact A.lipschitzWith.locallyLipschitz

/-- Whenever `0 ≤ sis.ubar i`, the admissible control set `(sisToNetwork sis).controlSet i` is
nonempty, convex, closed, and compact. -/
theorem sisControlSet_nonempty_convex_closed_compact {n : ℕ} (sis : NetworkedSIS n)
    {i : Fin n} (hu : 0 ≤ sis.ubar i) :
    ((sisToNetwork sis).controlSet i).Nonempty ∧ Convex ℝ ((sisToNetwork sis).controlSet i) ∧
      IsClosed ((sisToNetwork sis).controlSet i) ∧
      IsCompact ((sisToNetwork sis).controlSet i) := by
  have heq : (sisToNetwork sis).controlSet i = sisCoordL ⁻¹' Icc 0 (sis.ubar i) := rfl
  refine ⟨⟨0, by simp [hu]⟩, ?_, ?_, ?_⟩
  · rw [heq]; exact (convex_Icc 0 (sis.ubar i)).linear_preimage sisCoordL.toLinearMap
  · rw [heq]; exact isClosed_Icc.preimage sisCoordL.continuous
  · have himg : (sisToNetwork sis).controlSet i = sisVec '' Icc 0 (sis.ubar i) := by
      ext u_i; refine ⟨fun h ↦ ⟨sisCoord u_i, h, sisVec_sisCoord u_i⟩, ?_⟩
      rintro ⟨r, hr, rfl⟩; simpa using hr
    have hcont : Continuous sisVec := by
      simpa only [show sisVec = (sisVecL : ℝ → EuclideanSpace ℝ (Fin 1)) from
        funext fun a ↦ (sisVecL_apply a).symm] using sisVecL.continuous
    rw [himg]; exact isCompact_Icc.image hcont

end SISModel

/-! ## 2. Forward Invariance of the Epidemic Hypercube `[0, 1]^n` -/

section SISCubeInvariance

/-- Epidemic state hypercube $[0, 1]^n \subseteq \mathbb{R}^n$ of valid infection proportions. -/
def sisCube (n : ℕ) : Set (NetState (sisDim n)) :=
  {x | ∀ i : Fin n, sisCoord (x i) ∈ Icc 0 1}

theorem sisCube_def (n : ℕ) : sisCube n = {x | ∀ i : Fin n, sisCoord (x i) ∈ Icc 0 1} := rfl

@[simp, grind =]
theorem mem_sisCube_iff {n : ℕ} {x : NetState (sisDim n)} :
    x ∈ sisCube n ↔ ∀ i : Fin n, sisCoord (x i) ∈ Icc 0 1 := Iff.rfl

/-- The hypercube `[0, 1]^n` of valid epidemic population fractions is closed. -/
theorem isClosed_sisCube (n : ℕ) : IsClosed (sisCube n) := by
  rw [show sisCube n = ⋂ i : Fin n, (fun x : NetState (sisDim n) ↦ sisCoord (x i)) ⁻¹' Icc 0 1 by
    ext x; simp]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (sisCoordL.continuous.comp (nodeStateProj (sisDim n) i).continuous)

private lemma hasDerivAt_min_zero_sq (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min 0 s) ^ 2) (2 * min 0 r) r := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · have hev : (fun s : ℝ ↦ (min 0 s) ^ 2) =ᶠ[𝓝 r] fun s ↦ s ^ 2 :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by rw [min_eq_right hs.le]
    rw [min_eq_right hlt.le]
    exact ((hasDerivAt_id' r).pow 2 |>.congr_deriv (by ring)).congr_of_eventuallyEq hev
  · rw [min_self, mul_zero]
    have hd_left : HasDerivWithinAt (fun s : ℝ ↦ (min 0 s) ^ 2) 0 (Iic 0) 0 := by
      have hsq : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) 0 (Iic 0) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).pow 2).hasDerivWithinAt (s := Iic 0)).congr_deriv
          (by norm_num)
      exact hsq.congr (fun s hs ↦ by rw [min_eq_right hs]) (by simp)
    have hd_right : HasDerivWithinAt (fun s : ℝ ↦ (min 0 s) ^ 2) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) 0).congr
        (fun s hs ↦ by rw [min_eq_left hs]; ring) (by simp)
    have hfull := hd_right.union hd_left
    rwa [Ici_union_Iic, hasDerivWithinAt_univ] at hfull
  · have hev : (fun s : ℝ ↦ (min 0 s) ^ 2) =ᶠ[𝓝 r] fun _ ↦ 0 :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by rw [min_eq_left hs.le]; ring
    rw [min_eq_left hgt.le, mul_zero]
    exact (hasDerivAt_const r 0).congr_of_eventuallyEq hev

private lemma hasDerivAt_max_zero_sub_one_sq (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 (s - 1)) ^ 2) (2 * max 0 (r - 1)) r := by
  have heq : (fun s : ℝ ↦ (max 0 (s - 1)) ^ 2) = fun s ↦ (min 0 (1 - s)) ^ 2 := by
    funext s; rcases le_or_gt s 1 with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left (sub_nonneg.mpr h)]
    · rw [max_eq_right (sub_nonneg.mpr h.le), min_eq_right (sub_nonpos.mpr h.le)]; ring
  have hmax : max 0 (r - 1) = -min 0 (1 - r) := by
    rcases le_or_gt r 1 with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left (sub_nonneg.mpr h), neg_zero]
    · rw [max_eq_right (sub_nonneg.mpr h.le), min_eq_right (sub_nonpos.mpr h.le)]; ring
  rw [heq]
  have hd := (hasDerivAt_min_zero_sq (1 - r)).comp r
    ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r))
  refine hd.congr_deriv ?_; rw [hmax]; ring

private lemma sis_slack_deriv_le {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ j, 0 ≤ β j)
    {γu x_i z R : ℝ} (hγu : 0 ≤ γu) (hzx : 0 ≤ z * x_i) (hz1 : z * (1 - x_i) ≤ 0)
    (hR : |1 - x_i| ≤ R) (hRnn : 0 ≤ R) (w : Fin n → ℝ) :
    2 * z * (-γu * x_i + (1 - x_i) * ∑ j : Fin n, β j * w j) ≤
      ∑ j : Fin n, R * β j * (z ^ 2 + (min 0 (w j)) ^ 2) := by
  have hdamp : 2 * z * (-γu * x_i) ≤ 0 := by
    have hpos : 0 ≤ γu * (z * x_i) := mul_nonneg hγu hzx; linarith
  have hsum_ge : ∑ j : Fin n, β j * min 0 (w j) ≤ ∑ j : Fin n, β j * w j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (min_le_right _ _) (hβ j)
  have hcouple : 2 * z * ((1 - x_i) * ∑ j : Fin n, β j * w j) ≤
      ∑ j : Fin n, 2 * z * (1 - x_i) * β j * min 0 (w j) := by
    calc 2 * z * ((1 - x_i) * ∑ j : Fin n, β j * w j)
        = (2 * z * (1 - x_i)) * ∑ j : Fin n, β j * w j := by ring
      _ ≤ (2 * z * (1 - x_i)) * ∑ j : Fin n, β j * min 0 (w j) :=
          mul_le_mul_of_nonpos_left hsum_ge (by linarith)
      _ = ∑ j : Fin n, 2 * z * (1 - x_i) * β j * min 0 (w j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hprod : ∀ j : Fin n,
      2 * z * (1 - x_i) * β j * min 0 (w j) ≤ R * β j * (z ^ 2 + (min 0 (w j)) ^ 2) := fun j ↦ by
    have hsq : 2 * |z| * |min 0 (w j)| ≤ z ^ 2 + (min 0 (w j)) ^ 2 := by
      nlinarith [sq_nonneg (|z| - |min 0 (w j)|), sq_abs z, sq_abs (min 0 (w j))]
    have habs : 2 * z * (1 - x_i) * min 0 (w j) ≤ |1 - x_i| * (2 * |z| * |min 0 (w j)|) := by
      calc 2 * z * (1 - x_i) * min 0 (w j)
          ≤ |2 * z * (1 - x_i) * min 0 (w j)| := le_abs_self _
        _ = |1 - x_i| * (2 * |z| * |min 0 (w j)|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    calc 2 * z * (1 - x_i) * β j * min 0 (w j)
        = β j * (2 * z * (1 - x_i) * min 0 (w j)) := by ring
      _ ≤ β j * (|1 - x_i| * (2 * |z| * |min 0 (w j)|)) := mul_le_mul_of_nonneg_left habs (hβ j)
      _ ≤ β j * (R * (z ^ 2 + (min 0 (w j)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hR hsq (by positivity) hRnn) (hβ j)
      _ = R * β j * (z ^ 2 + (min 0 (w j)) ^ 2) := by ring
  have hsplit : 2 * z * (-γu * x_i + (1 - x_i) * ∑ j : Fin n, β j * w j) =
      2 * z * (-γu * x_i) + 2 * z * ((1 - x_i) * ∑ j : Fin n, β j * w j) := by ring
  rw [hsplit]; linarith [hdamp, hcouple.trans (Finset.sum_le_sum fun j _ ↦ hprod j)]

private lemma sis_sum_weighted_sq_add_le {n : ℕ} (β : Matrix (Fin n) (Fin n) ℝ)
    (hβ : ∀ i j, 0 ≤ β i j) {R : ℝ} (hR : 0 ≤ R) (a b : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, R * β i j * (a i ^ 2 + b j ^ 2) ≤
      R * (∑ i, ∑ j, β i j) * (∑ i, a i ^ 2) +
        (n : ℝ) * R * (∑ i, ∑ j, β i j) * (∑ j, b j ^ 2) := by
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin n, β i j
  have hβ_le_B : ∀ i j : Fin n, β i j ≤ B := fun i j ↦
    (Finset.single_le_sum (fun k _ ↦ hβ i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hβ k l) (Finset.mem_univ i))
  have h1 : ∀ i : Fin n, ∑ j : Fin n, R * β i j * a i ^ 2 ≤ R * B * a i ^ 2 := fun i ↦ by
    rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hβ k l) (Finset.mem_univ i)) hR
  have h2 : ∀ i : Fin n, ∑ j : Fin n, R * β i j * b j ^ 2 ≤ R * B * (∑ j, b j ^ 2) := fun i ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ_le_B i j) hR) (sq_nonneg _)
  have hsp : ∑ i : Fin n, ∑ j : Fin n, R * β i j * (a i ^ 2 + b j ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, R * β i j * a i ^ 2 +
        ∑ i : Fin n, ∑ j : Fin n, R * β i j * b j ^ 2 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsp]
  have hs1 : ∑ i : Fin n, ∑ j : Fin n, R * β i j * a i ^ 2 ≤ R * B * (∑ i, a i ^ 2) := by
    simpa [Finset.mul_sum] using Finset.sum_le_sum fun i _ ↦ h1 i
  have hs2 : ∑ i : Fin n, ∑ j : Fin n, R * β i j * b j ^ 2 ≤
      (n : ℝ) * (R * B * (∑ j, b j ^ 2)) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h2 i
  linarith

/-- **Forward invariance of `[0, 1]^n`**: when `0 ≤ γ_i` and `0 ≤ β_{ij}`, any admissible network
trajectory `(x, u)` of `sisToNetwork sis` on `[0, ∞)` starting in `sisCube n` remains in
`sisCube n` for all `t ≥ 0`. -/
theorem sisCube_forwardInvariant {n : ℕ} (sis : NetworkedSIS n)
    (hγ : ∀ i, 0 ≤ sis.γ i) (hβ : ∀ i j, 0 ≤ sis.β i j)
    {x : ℝ → NetState (sisDim n)} {u : ℝ → NetControl (sisDim n)}
    (hx : IsNetworkTrajectoryOn (sisToNetwork sis) (Ici 0) x u)
    (hx0 : x 0 ∈ sisCube n) : ∀ t, 0 ≤ t → x t ∈ sisCube n := by
  intro t ht; rcases eq_or_lt_of_le ht with rfl | _
  · exact hx0
  have hx_cont : ContinuousOn x (Icc 0 t) := fun s hs ↦
    (hx s hs.1).2.continuousWithinAt.mono Icc_subset_Ici_self
  have hcoord_cont : ∀ i : Fin n, ContinuousOn (fun s ↦ sisCoord (x s i)) (Icc 0 t) := fun i ↦
    (sisCoordL.comp (nodeStateProj (sisDim n) i)).continuous.comp_continuousOn hx_cont
  let Rᵢ : Fin n → ℝ := fun i ↦ sSup ((fun s ↦ |1 - sisCoord (x s i)|) '' Icc 0 t)
  have himg_bdd : ∀ i : Fin n, BddAbove ((fun s ↦ |1 - sisCoord (x s i)|) '' Icc 0 t) := fun i ↦
    (isCompact_Icc.image_of_continuousOn ((continuousOn_const.sub (hcoord_cont i)).abs)).bddAbove
  let R : ℝ := ∑ i : Fin n, Rᵢ i
  have hRi_nn : ∀ k : Fin n, 0 ≤ Rᵢ k := fun k ↦
    (abs_nonneg _).trans (le_csSup (himg_bdd k) ⟨0, ⟨le_rfl, ht⟩, rfl⟩)
  have hR_bound : ∀ i : Fin n, ∀ s ∈ Icc 0 t, |1 - sisCoord (x s i)| ≤ R := fun i s hs ↦
    (le_csSup (himg_bdd i) ⟨s, hs, rfl⟩).trans
      (Finset.single_le_sum (fun k _ ↦ hRi_nn k) (Finset.mem_univ i))
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun k _ ↦ hRi_nn k
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin n, sis.β i j
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hβ i j
  let V : ℝ → ℝ := fun s ↦
    ∑ i : Fin n, (min 0 (sisCoord (x s i))) ^ 2 + ∑ i : Fin n, (max 0 (sisCoord (x s i) - 1)) ^ 2
  let V' : ℝ → ℝ := fun s ↦
    ∑ i : Fin n, 2 * min 0 (sisCoord (x s i)) *
        sisCoord (netVectorField (sisToNetwork sis) (x s) (u s) i) +
      ∑ i : Fin n, 2 * max 0 (sisCoord (x s i) - 1) *
        sisCoord (netVectorField (sisToNetwork sis) (x s) (u s) i)
  have hV_cont : ContinuousOn V (Icc 0 t) := by
    let W : NetState (sisDim n) → ℝ := fun z ↦
      ∑ i : Fin n, (min 0 (sisCoordL (nodeStateProj (sisDim n) i z))) ^ 2 +
        ∑ i : Fin n, (max 0 (sisCoordL (nodeStateProj (sisDim n) i z) - 1)) ^ 2
    have hW : Continuous W := by fun_prop
    exact hW.comp_continuousOn hx_cont
  have hV_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have hxs := hasDerivWithinAt_netState_iff.mp ((hx s hs.1).2.mono (Ici_subset_Ici.mpr hs.1))
    have hcoord_d : ∀ i : Fin n, HasDerivWithinAt (fun τ ↦ sisCoord (x τ i))
        (sisCoord (netVectorField (sisToNetwork sis) (x s) (u s) i)) (Ici s) s :=
      fun i ↦ hasDerivAt_sisCoord_comp (hxs i)
    have hsum1 := HasDerivWithinAt.fun_sum fun (i : Fin n) (_ : i ∈ Finset.univ) ↦
      (hasDerivAt_min_zero_sq (sisCoord (x s i))).comp_hasDerivWithinAt s (hcoord_d i)
    have hsum2 := HasDerivWithinAt.fun_sum fun (i : Fin n) (_ : i ∈ Finset.univ) ↦
      (hasDerivAt_max_zero_sub_one_sq (sisCoord (x s i))).comp_hasDerivWithinAt s (hcoord_d i)
    simpa only [Function.comp_def] using hsum1.fun_add hsum2
  let K : ℝ := (2 * (n : ℝ) + 1) * R * B
  have hV_le : ∀ s ∈ Ico 0 t, V' s ≤ -(-K) * V s := fun s hs ↦ by
    rw [neg_neg]
    have hs_cc : s ∈ Icc 0 t := Ico_subset_Icc_self hs
    have h_low_term : ∀ i : Fin n, 2 * min 0 (sisCoord (x s i)) *
          sisCoord (netVectorField (sisToNetwork sis) (x s) (u s) i) ≤
        ∑ j : Fin n, R * sis.β i j *
          ((min 0 (sisCoord (x s i))) ^ 2 + (min 0 (sisCoord (x s j))) ^ 2) := fun i ↦ by
      rw [sisVectorField_coord sis hβ (x s) (u s) i]
      rcases le_or_gt 0 (sisCoord (x s i)) with hxi | hxi
      · rw [min_eq_left hxi, mul_zero, zero_mul]
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg hR_nn (hβ i j)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      · rw [min_eq_right hxi.le]
        exact sis_slack_deriv_le (sis.β i) (hβ i) (add_nonneg (hγ i) ((hx s hs.1).1 i).1)
          (mul_nonneg_of_nonpos_of_nonpos hxi.le hxi.le)
          (mul_nonpos_of_nonpos_of_nonneg hxi.le (by linarith))
          (hR_bound i s hs_cc) hR_nn (fun j ↦ sisCoord (x s j))
    have h_up_term : ∀ i : Fin n, 2 * max 0 (sisCoord (x s i) - 1) *
          sisCoord (netVectorField (sisToNetwork sis) (x s) (u s) i) ≤
        ∑ j : Fin n, R * sis.β i j *
          ((max 0 (sisCoord (x s i) - 1)) ^ 2 + (min 0 (sisCoord (x s j))) ^ 2) := fun i ↦ by
      rw [sisVectorField_coord sis hβ (x s) (u s) i]
      rcases le_or_gt (sisCoord (x s i)) 1 with hxi | hxi
      · rw [max_eq_left (sub_nonpos.mpr hxi), mul_zero, zero_mul]
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg hR_nn (hβ i j)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      · rw [max_eq_right (sub_nonneg.mpr hxi.le)]
        exact sis_slack_deriv_le (sis.β i) (hβ i) (add_nonneg (hγ i) ((hx s hs.1).1 i).1)
          (mul_nonneg (by linarith) (by linarith))
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
          (hR_bound i s hs_cc) hR_nn (fun j ↦ sisCoord (x s j))
    let Smin : ℝ := ∑ i : Fin n, (min 0 (sisCoord (x s i))) ^ 2
    let Smax : ℝ := ∑ i : Fin n, (max 0 (sisCoord (x s i) - 1)) ^ 2
    have hcomb1 := (Finset.sum_le_sum fun i _ ↦ h_low_term i).trans
      (sis_sum_weighted_sq_add_le sis.β hβ hR_nn
        (fun i ↦ min 0 (sisCoord (x s i))) (fun j ↦ min 0 (sisCoord (x s j))))
    have hcomb2 := (Finset.sum_le_sum fun i _ ↦ h_up_term i).trans
      (sis_sum_weighted_sq_add_le sis.β hβ hR_nn
        (fun i ↦ max 0 (sisCoord (x s i) - 1)) (fun j ↦ min 0 (sisCoord (x s j))))
    have hSmax_nn : 0 ≤ Smax := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hle_Smax : R * B * Smax ≤ (2 * (n : ℝ) + 1) * (R * B) * Smax := by
      have hfactor : 0 ≤ (2 * (n : ℝ)) * (R * B * Smax) :=
        mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hR_nn hB_nn) hSmax_nn)
      linarith
    have hK_eq : K * V s = (2 * (n : ℝ) + 1) * (R * B) * Smin +
        (2 * (n : ℝ) + 1) * (R * B) * Smax := by change K * (Smin + Smax) = _; simp only [K]; ring
    change V' s ≤ K * V s; dsimp only [V']; linarith [hcomb1, hcomb2, hle_Smax, hK_eq]
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V) (V' := V') (lam := -K)
    hV_cont hV_deriv hV_le ⟨ht, le_rfl⟩
  have hV0 : V 0 = 0 := by
    simp only [V]; rw [Finset.sum_eq_zero, Finset.sum_eq_zero, zero_add]
    · intro i _; rw [max_eq_left (sub_nonpos.mpr (hx0 i).2)]; norm_num
    · intro i _; rw [min_eq_left (hx0 i).1]; norm_num
  rw [hV0, zero_mul] at hgron
  have h1_nn : 0 ≤ ∑ i : Fin n, (min 0 (sisCoord (x t i))) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2_nn : 0 ≤ ∑ i : Fin n, (max 0 (sisCoord (x t i) - 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_low0 : ∑ i : Fin n, (min 0 (sisCoord (x t i))) ^ 2 = 0 := by
    change _ + _ ≤ 0 at hgron; linarith
  have hsum_up0 : ∑ i : Fin n, (max 0 (sisCoord (x t i) - 1)) ^ 2 = 0 := by
    change _ + _ ≤ 0 at hgron; linarith
  intro i
  have hmin0 : min 0 (sisCoord (x t i)) = 0 := sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_low0 i (Finset.mem_univ i))
  have hmax0 : max 0 (sisCoord (x t i) - 1) = 0 := sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_up0 i (Finset.mem_univ i))
  exact ⟨min_eq_left_iff.mp hmin0, sub_nonpos.mp (max_eq_left_iff.mp hmax0)⟩

end SISCubeInvariance

/-! ## 3. Individual Barriers, Safe Sets, and Linear Class-$\mathcal{K}$ Gains -/

section SISBarriersAndGains

/-- Individual infection-threshold barrier function $h_i(x_i) = \bar{x}_i - x_i$. -/
def sisBarrier {n : ℕ} (sis : NetworkedSIS n) (i : Fin n) (x_i : NodeState (sisDim n) i) : ℝ :=
  sis.xbar i - sisCoord x_i

theorem sisBarrier_def {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_i : NodeState (sisDim n) i) :
    sisBarrier sis i x_i = sis.xbar i - sisCoord x_i := rfl

/-- Fréchet derivative of `sisBarrier sis i` is `-sisCoordL`. -/
theorem hasFDerivAt_sisBarrier {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_i : NodeState (sisDim n) i) :
    HasFDerivAt (sisBarrier sis i) (-sisCoordL) x_i := by
  rw [show sisBarrier sis i = fun z ↦ sis.xbar i - sisCoordL z from rfl]
  simpa using (hasFDerivAt_const (sis.xbar i) x_i).fun_sub sisCoordL.hasFDerivAt

/-- `fderiv` of `sisBarrier sis i` equals `-sisCoordL`. -/
theorem fderiv_sisBarrier {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_i : NodeState (sisDim n) i) :
    fderiv ℝ (sisBarrier sis i) x_i = -sisCoordL := (hasFDerivAt_sisBarrier sis i x_i).fderiv

/-- `sisBarrier sis i` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_sisBarrier {n : ℕ} (sis : NetworkedSIS n) (i : Fin n) :
    ContDiff ℝ ⊤ (sisBarrier sis i) := contDiff_const.sub sisCoordL.contDiff

/-- Individual SIS safe set $\mathcal{C}_i = \{x \in [0, 1]^n \mid h_i(x_i) \ge 0\}$. -/
def sisNodeSafeSet {n : ℕ} (sis : NetworkedSIS n) (i : Fin n) : Set (NetState (sisDim n)) :=
  {x ∈ sisCube n | 0 ≤ sisBarrier sis i (x i)}

theorem sisNodeSafeSet_def {n : ℕ} (sis : NetworkedSIS n) (i : Fin n) :
    sisNodeSafeSet sis i = {x ∈ sisCube n | 0 ≤ sisBarrier sis i (x i)} := rfl

@[simp, grind =] theorem mem_sisNodeSafeSet_iff {n : ℕ} {sis : NetworkedSIS n} {i : Fin n}
    {x : NetState (sisDim n)} :
    x ∈ sisNodeSafeSet sis i ↔ x ∈ sisCube n ∧ 0 ≤ sisBarrier sis i (x i) := Iff.rfl

/-- `sisNodeSafeSet` equals `sisCube n` intersected with the preimage of `nodeSafeSet`. -/
theorem sisNodeSafeSet_eq_inter_nodeSafeSet {n : ℕ} (sis : NetworkedSIS n) (i : Fin n) :
    sisNodeSafeSet sis i =
      sisCube n ∩ (nodeStateProj (sisDim n) i) ⁻¹' nodeSafeSet (sisBarrier sis i) := rfl

/-- Full-network SIS safe set $\mathcal{C} = \{x \in [0, 1]^n \mid \forall i,\, h_i(x_i) \ge 0\}$.
-/
def sisNetSafeSet {n : ℕ} (sis : NetworkedSIS n) : Set (NetState (sisDim n)) :=
  {x ∈ sisCube n | ∀ i : Fin n, 0 ≤ sisBarrier sis i (x i)}

theorem sisNetSafeSet_def {n : ℕ} (sis : NetworkedSIS n) :
    sisNetSafeSet sis = {x ∈ sisCube n | ∀ i : Fin n, 0 ≤ sisBarrier sis i (x i)} := rfl

@[simp, grind =] theorem mem_sisNetSafeSet_iff {n : ℕ} {sis : NetworkedSIS n}
    {x : NetState (sisDim n)} :
    x ∈ sisNetSafeSet sis ↔ x ∈ sisCube n ∧ ∀ i : Fin n, 0 ≤ sisBarrier sis i (x i) := Iff.rfl

/-- `sisNetSafeSet` equals `sisCube n ∩ networkSafeSet (sisBarrier sis)`. -/
theorem sisNetSafeSet_eq_inter_networkSafeSet {n : ℕ} (sis : NetworkedSIS n) :
    sisNetSafeSet sis = sisCube n ∩ networkSafeSet (sisBarrier sis) := rfl

/-- Sharpness of linear class-$\mathcal{K}$ gains: `fun z ↦ c * z` satisfies
`ODE.IsClassK` if and only if `0 < c` (since `c = 0` yields the constant zero map, which is not
strictly increasing). -/
theorem sisLinearGain_isClassK_iff (c : ℝ) : ODE.IsClassK (fun z ↦ c * z) ↔ 0 < c := by
  refine ⟨fun hc ↦ ?_, ODE.isClassK_mul_left⟩
  have hlt : c * 0 < c * 1 := hc.strictMonoOn le_rfl zero_le_one zero_lt_one; linarith

/-- For `0 < c`, the linear gain `fun z ↦ c * z` belongs to class $\mathcal{K}_\infty$ and is
smooth (`ContDiff ℝ ⊤`). -/
theorem sisLinearGain_isClassKInf_of_pos {c : ℝ} (hc : 0 < c) :
    ODE.IsClassKInf (fun z ↦ c * z) ∧ ContDiff ℝ ⊤ (fun z ↦ c * z) :=
  ⟨ODE.isClassKInf_mul_left hc, contDiff_const.mul contDiff_id⟩

end SISBarriersAndGains

/-! ## 4. Exact Node-Level Lie Derivatives and CCBF Residuals -/

section SISLieDerivatives

/-- First-order drift Lie derivative:
$\mathcal{L}_{f_i} h_i(\mathbf{x}_i) = -f_i(\mathbf{x}_i)$. -/
theorem sis_nodeLfH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) :
    nodeLfH (sisToNetwork sis) i (sisBarrier sis i) x_oh = -sisDriftScalar sis i x_oh := by
  change fderiv ℝ (sisBarrier sis i) x_oh.fst ((sisToNetwork sis).drift i x_oh) = _
  rw [fderiv_sisBarrier, sisToNetwork_drift]; simp

/-- First-order actuation Lie derivative:
$\mathcal{L}_{g_i} h_i(x_i) = x_i$ (as a vector in `NodeControl (sisDim n) i`). -/
theorem sis_nodeLgH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n) (x_i : NodeState (sisDim n) i) :
    nodeLgH (sisToNetwork sis) i (sisBarrier sis i) x_i = x_i := by
  apply PiLp.ext; intro k; have hk : k = 0 := Subsingleton.elim k 0; subst hk
  have hinner := inner_nodeLgH (sisToNetwork sis) i (sisBarrier sis i) x_i (sisVec 1)
  rw [fderiv_sisBarrier] at hinner
  change sisCoord (nodeLgH (sisToNetwork sis) i (sisBarrier sis i) x_i) = sisCoord x_i
  have h1 : ⟪nodeLgH (sisToNetwork sis) i (sisBarrier sis i) x_i, sisVec 1⟫_ℝ =
      sisCoord (nodeLgH (sisToNetwork sis) i (sisBarrier sis i) x_i) := by
    rw [inner_euclidean_fin_one, sisCoord_sisVec, mul_one]
  have h2 : (-sisCoordL) ((sisToNetwork sis).actuation i x_i (sisVec 1)) = sisCoord x_i := by
    simp [sisToNetwork_actuation]
  linarith

@[simp, grind =] theorem sisCoord_nodeLgH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_i : NodeState (sisDim n) i) :
    sisCoord (nodeLgH (sisToNetwork sis) i (sisBarrier sis i) x_i) = sisCoord x_i := by
  rw [sis_nodeLgH]

/-- Quadratic self-actuation Lie derivative:
$u_i^\top (\mathcal{L}_{g_i}^2 h_i(x_i)) u_i = -x_i u_i^2$. -/
theorem sis_nodeLgiSqHQuad {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_i : NodeState (sisDim n) i) (u_i : NodeControl (sisDim n) i) :
    nodeLgiSqHQuad (sisToNetwork sis) i (sisBarrier sis i) x_i u_i =
      -sisCoord x_i * sisCoord u_i ^ 2 := by
  have hlg : nodeLgH (sisToNetwork sis) i (sisBarrier sis i) = id := funext (sis_nodeLgH sis i)
  change ⟪fderiv ℝ (nodeLgH (sisToNetwork sis) i (sisBarrier sis i)) x_i
      ((sisToNetwork sis).actuation i x_i u_i), u_i⟫_ℝ = -sisCoord x_i * sisCoord u_i ^ 2
  rw [hlg, fderiv_id, ContinuousLinearMap.id_apply, sisToNetwork_actuation,
    inner_smul_left, inner_euclidean_fin_one]
  simp only [starRingEnd_apply, star_trivial]; ring

/-- Mixed actuation-drift Lie derivative:
$\mathcal{L}_{f_i} \mathcal{L}_{g_i} h_i(\mathbf{x}_i) = f_i(\mathbf{x}_i)$. -/
theorem sis_nodeLfiLgiH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) :
    nodeLfiLgiH (sisToNetwork sis) i (sisBarrier sis i) x_oh = (sisToNetwork sis).drift i x_oh := by
  have hlg : nodeLgH (sisToNetwork sis) i (sisBarrier sis i) = id := funext (sis_nodeLgH sis i)
  change fderiv ℝ (nodeLgH (sisToNetwork sis) i (sisBarrier sis i)) x_oh.fst
      ((sisToNetwork sis).drift i x_oh) = (sisToNetwork sis).drift i x_oh
  rw [hlg, fderiv_id, ContinuousLinearMap.id_apply]

@[simp, grind =] theorem sisCoord_nodeLfiLgiH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) :
    sisCoord (nodeLfiLgiH (sisToNetwork sis) i (sisBarrier sis i) x_oh) =
      sisDriftScalar sis i x_oh := by
  rw [sis_nodeLfiLgiH, sisToNetwork_drift, sisCoord_sisVec]

/-- Explicit Fréchet derivative of `nodeLfH (sisToNetwork sis) i (sisBarrier sis i)` at any
1-hop neighborhood state `x_oh`. -/
theorem hasFDerivAt_sisNodeLfH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) :
    HasFDerivAt (nodeLfH (sisToNetwork sis) i (sisBarrier sis i))
      ((sis.γ i - (1 - 2 * sisCoord x_oh.fst) * sis.β i i +
          ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * sisCoord (x_oh.snd j)) •
          (sisCoordL.comp (oneHopFst (sisGraph sis) (sisDim n) i)) -
        (1 - sisCoord x_oh.fst) •
          ∑ j : inNeighbors (sisGraph sis) i,
            sis.β i j.1 •
              (sisCoordL.comp ((inNeighborStateCoordProj (sisGraph sis) (sisDim n) i j).comp
                (oneHopSnd (sisGraph sis) (sisDim n) i))))
      x_oh := by
  let x1 := sisCoordL.comp (oneHopFst (sisGraph sis) (sisDim n) i)
  let xnb : inNeighbors (sisGraph sis) i → OneHopState (sisGraph sis) (sisDim n) i →L[ℝ] ℝ :=
    fun j ↦ sisCoordL.comp ((inNeighborStateCoordProj (sisGraph sis) (sisDim n) i j).comp
      (oneHopSnd (sisGraph sis) (sisDim n) i))
  let S : OneHopState (sisGraph sis) (sisDim n) i → ℝ := fun z ↦
    sis.β i i * x1 z + ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * xnb j z
  let dS : OneHopState (sisGraph sis) (sisDim n) i →L[ℝ] ℝ :=
    sis.β i i • x1 + ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 • xnb j
  have hS : HasFDerivAt S dS x_oh := (x1.hasFDerivAt.const_mul (sis.β i i)).fun_add
    (HasFDerivAt.fun_sum fun j _ ↦ (xnb j).hasFDerivAt.const_mul (sis.β i j.1))
  have h1mx : HasFDerivAt (fun z ↦ 1 - x1 z) (-x1) x_oh := by
    simpa using (hasFDerivAt_const (1 : ℝ) x_oh).fun_sub x1.hasFDerivAt
  have hprod : HasFDerivAt (fun z ↦ (1 - x1 z) * S z)
      ((1 - x1 x_oh) • dS + S x_oh • (-x1)) x_oh := h1mx.fun_mul hS
  have hlin : HasFDerivAt (fun z ↦ sis.γ i * x1 z) (sis.γ i • x1) x_oh :=
    x1.hasFDerivAt.const_mul (sis.γ i)
  have hfn : (fun z : OneHopState (sisGraph sis) (sisDim n) i ↦
      sis.γ i * x1 z - (1 - x1 z) * S z) =
      nodeLfH (sisToNetwork sis) i (sisBarrier sis i) := by
    funext z; rw [sis_nodeLfH, sisDriftScalar_def]
    change sis.γ i * sisCoord z.fst - (1 - sisCoord z.fst) * (sis.β i i * sisCoord z.fst +
      ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * sisCoord (z.snd j)) = _
    ring
  have hd_raw : HasFDerivAt (nodeLfH (sisToNetwork sis) i (sisBarrier sis i))
      (sis.γ i • x1 - ((1 - x1 x_oh) • dS + S x_oh • (-x1))) x_oh := by
    rw [← hfn]; exact hlin.fun_sub hprod
  refine hd_raw.congr_fderiv ?_; ext v
  simp only [sub_apply, add_apply, smul_apply, neg_apply, sum_apply, smul_eq_mul, x1, xnb, S, dS,
    ContinuousLinearMap.comp_apply, sisCoordL_apply, oneHopFst_apply, oneHopSnd_apply,
    inNeighborStateCoordProj_apply]
  ring

/-- Differentiability of `nodeLfH (sisToNetwork sis) i (sisBarrier sis i)` at `x_oh`. -/
theorem differentiableAt_sisNodeLfH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) :
    DifferentiableAt ℝ (nodeLfH (sisToNetwork sis) i (sisBarrier sis i)) x_oh :=
  (hasFDerivAt_sisNodeLfH sis i x_oh).differentiableAt

/-- Continuity of `nodeLfH (sisToNetwork sis) i (sisBarrier sis i)`. -/
theorem continuous_sisNodeLfH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n) :
    Continuous (nodeLfH (sisToNetwork sis) i (sisBarrier sis i)) :=
  continuous_iff_continuousAt.mpr fun x_oh ↦ (differentiableAt_sisNodeLfH sis i x_oh).continuousAt

/-- Continuity of `nodeLgH (sisToNetwork sis) i (sisBarrier sis i)`. -/
theorem continuous_sisNodeLgH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n) :
    Continuous (nodeLgH (sisToNetwork sis) i (sisBarrier sis i)) := by
  rw [funext (sis_nodeLgH sis i)]; exact continuous_id

/-- Differentiability of `nodeLgH (sisToNetwork sis) i (sisBarrier sis i)`. -/
theorem differentiable_sisNodeLgH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n) :
    Differentiable ℝ (nodeLgH (sisToNetwork sis) i (sisBarrier sis i)) := by
  rw [funext (sis_nodeLgH sis i)]; exact differentiable_id

private lemma sis_nodeDxiLfH_apply {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) (v : NodeState (sisDim n) i) :
    nodeDxiLfH (sisToNetwork sis) i (sisBarrier sis i) x_oh v =
      (sis.γ i - (1 - 2 * sisCoord x_oh.fst) * sis.β i i +
        ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * sisCoord (x_oh.snd j)) *
        sisCoord v := by
  have hf0 : HasFDerivAt (fun z : OneHopState (sisGraph sis) (sisDim n) i ↦
      nodeLfH (sisToNetwork sis) i (sisBarrier sis i) z) _ x_oh :=
    hasFDerivAt_sisNodeLfH sis i x_oh
  have hf := congrArg (fun (L : OneHopState (sisGraph sis) (sisDim n) i →L[ℝ] ℝ) ↦
      L (oneHopInl (sisGraph sis) (sisDim n) i v)) hf0.fderiv
  dsimp only [sisToNetwork]; refine hf.trans ?_; simp [oneHopInl_apply]

private lemma sis_nodeDxjLfH_apply {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i)
    (j : inNeighbors (sisGraph sis) i) (w : NodeState (sisDim n) j.1) :
    nodeDxjLfH (sisToNetwork sis) i (sisBarrier sis i) x_oh j w =
      -(1 - sisCoord x_oh.fst) * sis.β i j.1 * sisCoord w := by
  have hf0 : HasFDerivAt (fun z : OneHopState (sisGraph sis) (sisDim n) i ↦
      nodeLfH (sisToNetwork sis) i (sisBarrier sis i) z) _ x_oh :=
    hasFDerivAt_sisNodeLfH sis i x_oh
  have hf := congrArg (fun (L : OneHopState (sisGraph sis) (sisDim n) i →L[ℝ] ℝ) ↦
      L (oneHopInr (sisGraph sis) (sisDim n) i
        (inNeighborStateSingle (sisGraph sis) (sisDim n) i j w))) hf0.fderiv
  dsimp only [sisToNetwork]; refine hf.trans ?_
  simp only [sub_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, sisCoordL_apply,
    oneHopFst_apply, oneHopSnd_apply, oneHopInr_apply, oneHopPack_fst, oneHopPack_snd,
    inNeighborStateCoordProj_apply, sisCoord_zero, smul_eq_mul, mul_zero, zero_sub]
  have hsum : ∑ k : inNeighbors (sisGraph sis) i,
      sis.β i k.1 * sisCoord (inNeighborStateSingle (sisGraph sis) (sisDim n) i j w k) =
      sis.β i j.1 * sisCoord w := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hsum]; ring

/-- Second-order self-drift Lie derivative:
$\mathcal{L}_{f_i}^2 h_i(\mathbf{x}_i) =
(\gamma_i - (1 - 2 x_i)\beta_{ii} + \sum_{j \in \mathcal{N}_i^+} \beta_{ij} x_j)\,
f_i(\mathbf{x}_i)$. -/
theorem sis_nodeLfiSqH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) :
    nodeLfiSqH (sisToNetwork sis) i (sisBarrier sis i) x_oh =
      (sis.γ i - (1 - 2 * sisCoord x_oh.fst) * sis.β i i +
        ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * sisCoord (x_oh.snd j)) *
        sisDriftScalar sis i x_oh := by
  change nodeDxiLfH (sisToNetwork sis) i (sisBarrier sis i) x_oh
      ((sisToNetwork sis).drift i x_oh) = _
  rw [sis_nodeDxiLfH_apply, sisToNetwork_drift, sisCoord_sisVec]

/-- Cross drift-actuation Lie derivative:
$\mathcal{L}_{g_i}\mathcal{L}_{f_i} h_i(\mathbf{x}_i) =
((1 - 2 x_i)\beta_{ii} - \gamma_i - \sum_{j \in \mathcal{N}_i^+} \beta_{ij} x_j)\, x_i$. -/
theorem sis_nodeLgiLfiH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) :
    nodeLgiLfiH (sisToNetwork sis) i (sisBarrier sis i) x_oh =
      sisVec (((1 - 2 * sisCoord x_oh.fst) * sis.β i i - sis.γ i -
        ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * sisCoord (x_oh.snd j)) *
        sisCoord x_oh.fst) := by
  apply PiLp.ext; intro k; have hk : k = 0 := Subsingleton.elim k 0; subst hk
  have hinner := nodeLgiLfiH_inner (sisToNetwork sis) i (sisBarrier sis i) x_oh (sisVec 1)
  rw [sis_nodeDxiLfH_apply, sisToNetwork_actuation, sisCoord_smul, sisCoord_sisVec, mul_one]
    at hinner
  change sisCoord (nodeLgiLfiH (sisToNetwork sis) i (sisBarrier sis i) x_oh) = _
  have hlhs : ⟪nodeLgiLfiH (sisToNetwork sis) i (sisBarrier sis i) x_oh, sisVec 1⟫_ℝ =
      sisCoord (nodeLgiLfiH (sisToNetwork sis) i (sisBarrier sis i) x_oh) := by
    rw [inner_euclidean_fin_one, sisCoord_sisVec, mul_one]
  rw [hlhs] at hinner
  change sisCoord (nodeLgiLfiH (sisToNetwork sis) i (sisBarrier sis i) x_oh) =
    sisCoord (sisVec (((1 - 2 * sisCoord x_oh.fst) * sis.β i i - sis.γ i -
      ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * sisCoord (x_oh.snd j)) *
      sisCoord x_oh.fst))
  rw [hinner, sisCoord_sisVec]; dsimp only [sisToNetwork]; ring

@[simp, grind =]
theorem sisCoord_nodeLgiLfiH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) :
    sisCoord (nodeLgiLfiH (sisToNetwork sis) i (sisBarrier sis i) x_oh) =
      ((1 - 2 * sisCoord x_oh.fst) * sis.β i i - sis.γ i -
        ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * sisCoord (x_oh.snd j)) *
        sisCoord x_oh.fst := by
  rw [sis_nodeLgiLfiH, sisCoord_sisVec]

/-- Neighbor-drift coupling Lie derivative:
$\mathcal{L}_{f_j}\mathcal{L}_{f_i} h_i(\mathbf{x}_i^+) =
-(1 - x_i)\beta_{ij} f_j(\mathbf{x}_j)$. -/
theorem sis_nodeLfjLfiH {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_th : TwoHopState (sisGraph sis) (sisDim n) i) (j : inNeighbors (sisGraph sis) i) :
    nodeLfjLfiH (sisToNetwork sis) i (sisBarrier sis i) x_th j =
      -(1 - sisCoord x_th.fst.fst) * sis.β i j.1 *
        sisDriftScalar sis j.1 (twoHopToNeighborOneHop (sisGraph sis) (sisDim n) i j x_th) := by
  change nodeDxjLfH (sisToNetwork sis) i (sisBarrier sis i)
      (twoHopToOneHop (sisGraph sis) (sisDim n) i x_th) j
      ((sisToNetwork sis).drift j.1 (twoHopToNeighborOneHop (sisGraph sis) (sisDim n) i j x_th)) =
    _
  rw [sis_nodeDxjLfH_apply, sisToNetwork_drift, sisCoord_sisVec]; rfl

/-- Neighbor control coupling coefficient:
$a_{ij}(\mathbf{x}_i) = \mathcal{L}_{g_j}\mathcal{L}_{f_i} h_i(\mathbf{x}_i) =
(1 - x_i)\beta_{ij} x_j$. -/
theorem sis_ccbfCouplingCoeff {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) (j : inNeighbors (sisGraph sis) i) :
    ccbfCouplingCoeff (sisToNetwork sis) i (sisBarrier sis i) x_oh j =
      sisVec ((1 - sisCoord x_oh.fst) * sis.β i j.1 * sisCoord (x_oh.snd j)) := by
  apply PiLp.ext; intro k; have hk : k = 0 := Subsingleton.elim k 0; subst hk
  have hinner := ccbfCouplingCoeff_inner (sisToNetwork sis) i (sisBarrier sis i) x_oh j (sisVec 1)
  rw [sis_nodeDxjLfH_apply, sisToNetwork_actuation, sisCoord_smul, sisCoord_sisVec, mul_one]
    at hinner
  change sisCoord (ccbfCouplingCoeff (sisToNetwork sis) i (sisBarrier sis i) x_oh j) = _
  have hlhs : ⟪ccbfCouplingCoeff (sisToNetwork sis) i (sisBarrier sis i) x_oh j, sisVec 1⟫_ℝ =
      sisCoord (ccbfCouplingCoeff (sisToNetwork sis) i (sisBarrier sis i) x_oh j) := by
    rw [inner_euclidean_fin_one, sisCoord_sisVec, mul_one]
  rw [hlhs] at hinner
  change sisCoord (ccbfCouplingCoeff (sisToNetwork sis) i (sisBarrier sis i) x_oh j) =
    sisCoord (sisVec ((1 - sisCoord x_oh.fst) * sis.β i j.1 * sisCoord (x_oh.snd j)))
  rw [hinner, sisCoord_sisVec]; dsimp only [sisToNetwork]; ring

@[simp, grind =]
theorem sisCoord_ccbfCouplingCoeff {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) (j : inNeighbors (sisGraph sis) i) :
    sisCoord (ccbfCouplingCoeff (sisToNetwork sis) i (sisBarrier sis i) x_oh j) =
      (1 - sisCoord x_oh.fst) * sis.β i j.1 * sisCoord (x_oh.snd j) := by
  rw [sis_ccbfCouplingCoeff, sisCoord_sisVec]

/-- Explicit scalar formula for `ccbfPsi1` on `sisToNetwork sis` with linear gain
`fun z ↦ η * z`. -/
theorem sis_ccbfPsi1 {n : ℕ} (sis : NetworkedSIS n) (i : Fin n) (η : ℝ)
    (x_oh : OneHopState (sisGraph sis) (sisDim n) i) (u_i : NodeControl (sisDim n) i) :
    ccbfPsi1 (sisToNetwork sis) i (sisBarrier sis i) (fun z ↦ η * z) x_oh u_i =
      -sisDriftScalar sis i x_oh + sisCoord x_oh.fst * sisCoord u_i +
        η * (sis.xbar i - sisCoord x_oh.fst) := by
  change nodeLfH (sisToNetwork sis) i (sisBarrier sis i) x_oh +
      ⟪nodeLgH (sisToNetwork sis) i (sisBarrier sis i) x_oh.fst, u_i⟫_ℝ +
      η * sisBarrier sis i x_oh.fst = _
  rw [sis_nodeLfH, inner_euclidean_fin_one, sisCoord_nodeLgH, sisBarrier_def]

/-- Explicit scalar formula for `ccbfPsi2` on `sisToNetwork sis` at full network `(x, u)` with
linear gains `(fun z ↦ η * z)`, `(fun z ↦ κ * z)` and zero input dynamics `d_i = 0`. -/
theorem sis_ccbfPsi2_full {n : ℕ} (sis : NetworkedSIS n)
    (i : Fin n) (η κ : ℝ) (x : NetState (sisDim n)) (u : NetControl (sisDim n)) :
    ccbfPsi2 (sisToNetwork sis) i (sisBarrier sis i) 0 (fun z ↦ η * z) (fun z ↦ κ * z)
        (twoHopProj (sisGraph sis) (sisDim n) i x) (u i)
        (inNeighborControlProj (sisGraph sis) (sisDim n) i u) =
      (∑ j : inNeighbors (sisGraph sis) i,
          (1 - sisCoord (x i)) * sis.β i j.1 * sisCoord (x j.1) * sisCoord (u j.1)) +
        ((∑ j : inNeighbors (sisGraph sis) i,
            -(1 - sisCoord (x i)) * sis.β i j.1 *
              sisDriftScalar sis j.1 (oneHopProj (sisGraph sis) (sisDim n) j.1 x)) +
          (sis.γ i - (1 - 2 * sisCoord (x i)) * sis.β i i +
            ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * sisCoord (x j.1)) *
            sisDriftScalar sis i (oneHopProj (sisGraph sis) (sisDim n) i x) -
          sisCoord (x i) * sisCoord (u i) ^ 2 +
          (sisDriftScalar sis i (oneHopProj (sisGraph sis) (sisDim n) i x) +
            ((1 - 2 * sisCoord (x i)) * sis.β i i - sis.γ i -
              ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * sisCoord (x j.1)) *
              sisCoord (x i)) * sisCoord (u i) +
          η * (-sisDriftScalar sis i (oneHopProj (sisGraph sis) (sisDim n) i x) +
            sisCoord (x i) * sisCoord (u i)) +
          κ * (-sisDriftScalar sis i (oneHopProj (sisGraph sis) (sisDim n) i x) +
            sisCoord (x i) * sisCoord (u i) + η * (sis.xbar i - sisCoord (x i)))) := by
  let y₀ : ℝ := sisBarrier sis i (twoHopToOneHop (sisToNetwork sis).graph (sisDim n) i
    (twoHopProj (sisToNetwork sis).graph (sisDim n) i x)).fst
  have hderiv : deriv (fun z : ℝ ↦ η * z) y₀ = η := by
    have hd : HasDerivAt (fun z : ℝ ↦ η * z) η y₀ := by simpa using (hasDerivAt_id' y₀).const_mul η
    exact hd.deriv
  have hto : twoHopToOneHop (sisGraph sis) (sisDim n) i
      (twoHopProj (sisGraph sis) (sisDim n) i x) =
      oneHopProj (sisGraph sis) (sisDim n) i x := by simp
  have htonb : ∀ j : inNeighbors (sisGraph sis) i,
      twoHopToNeighborOneHop (sisGraph sis) (sisDim n) i j
        (twoHopProj (sisGraph sis) (sisDim n) i x) =
      oneHopProj (sisGraph sis) (sisDim n) j.1 x := fun j ↦ by simp
  let xth := twoHopProj (sisGraph sis) (sisDim n) i x
  let xoh := twoHopToOneHop (sisGraph sis) (sisDim n) i xth
  change ccbfPsi2 (sisToNetwork sis) i (sisBarrier sis i) 0 (fun z ↦ η * z) (fun z ↦ κ * z)
      (twoHopProj (sisToNetwork sis).graph (sisDim n) i x) (u i)
      (inNeighborControlProj (sisToNetwork sis).graph (sisDim n) i u) = _
  rw [ccbfPsi2_eq_grouped]
  change (∑ j : inNeighbors (sisGraph sis) i,
        ⟪ccbfCouplingCoeff (sisToNetwork sis) i (sisBarrier sis i) xoh j,
          inNeighborControlProj (sisGraph sis) (sisDim n) i u j⟫_ℝ) +
      ((∑ j : inNeighbors (sisGraph sis) i,
          nodeLfjLfiH (sisToNetwork sis) i (sisBarrier sis i) xth j) +
        nodeLfiSqH (sisToNetwork sis) i (sisBarrier sis i) xoh +
        nodeLgiSqHQuad (sisToNetwork sis) i (sisBarrier sis i) xoh.fst (u i) +
        ⟪nodeLfiLgiH (sisToNetwork sis) i (sisBarrier sis i) xoh +
          nodeLgiLfiH (sisToNetwork sis) i (sisBarrier sis i) xoh, u i⟫_ℝ +
        ⟪nodeLgH (sisToNetwork sis) i (sisBarrier sis i) xoh.fst, 0⟫_ℝ +
        deriv (fun z : ℝ ↦ η * z) y₀ *
          nodeHdot (sisToNetwork sis) i (sisBarrier sis i) xoh (u i) +
        κ * ccbfPsi1 (sisToNetwork sis) i (sisBarrier sis i) (fun z ↦ η * z) xoh (u i)) = _
  dsimp only [xoh, xth]
  rw [hderiv, hto]
  have hnb1 : ∑ j : inNeighbors (sisGraph sis) i,
      ⟪ccbfCouplingCoeff (sisToNetwork sis) i (sisBarrier sis i)
          (oneHopProj (sisGraph sis) (sisDim n) i x) j,
        inNeighborControlProj (sisGraph sis) (sisDim n) i u j⟫_ℝ =
      ∑ j : inNeighbors (sisGraph sis) i,
        (1 - sisCoord (x i)) * sis.β i j.1 * sisCoord (x j.1) * sisCoord (u j.1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_euclidean_fin_one, sisCoord_ccbfCouplingCoeff, inNeighborControlProj_apply]; simp
  have hnb2 : ∑ j : inNeighbors (sisGraph sis) i,
      nodeLfjLfiH (sisToNetwork sis) i (sisBarrier sis i)
        (twoHopProj (sisGraph sis) (sisDim n) i x) j =
      ∑ j : inNeighbors (sisGraph sis) i,
        -(1 - sisCoord (x i)) * sis.β i j.1 *
          sisDriftScalar sis j.1 (oneHopProj (sisGraph sis) (sisDim n) j.1 x) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sis_nodeLfjLfiH, htonb j]; simp
  rw [hnb1, hnb2, sis_nodeLfiSqH, sis_nodeLgiSqHQuad, sis_ccbfPsi1]
  simp only [inner_zero_right, add_zero, inner_add_left, inner_euclidean_fin_one,
    sisCoord_nodeLfiLgiH, sisCoord_nodeLgiLfiH]
  change _ + ((_ + _ + _ + _ + η * (nodeLfH (sisToNetwork sis) i (sisBarrier sis i)
      (oneHopProj (sisGraph sis) (sisDim n) i x) +
    ⟪nodeLgH (sisToNetwork sis) i (sisBarrier sis i)
      (oneHopProj (sisGraph sis) (sisDim n) i x).fst, u i⟫_ℝ)) + _) = _
  rw [sis_nodeLfH, inner_euclidean_fin_one, sisCoord_nodeLgH]
  simp only [oneHopProj_apply, oneHopPack_fst, oneHopPack_snd, inNeighborStateProj_apply]
  ring

/-- Full-network scalar SIS drift at node `j`:
$-\gamma_j x_j + (1 - x_j) \sum_{k=1}^n \beta_{jk} x_k$. -/
noncomputable def sisDriftCoord {n : ℕ} (sis : NetworkedSIS n) (x : NetState (sisDim n))
    (j : Fin n) : ℝ :=
  -sis.γ j * sisCoord (x j) +
    (1 - sisCoord (x j)) * ∑ k : Fin n, sis.β j k * sisCoord (x k)

theorem sisDriftCoord_def {n : ℕ} (sis : NetworkedSIS n) (x : NetState (sisDim n)) (j : Fin n) :
    sisDriftCoord sis x j = -sis.γ j * sisCoord (x j) +
      (1 - sisCoord (x j)) * ∑ k : Fin n, sis.β j k * sisCoord (x k) := rfl

/-- For nonnegative coupling weights `hβ : ∀ a b, 0 ≤ sis.β a b`, summing `sis.β i j.1 * ϕ j.1`
over `inNeighbors (sisGraph sis) i` equals the full sum minus the diagonal term. -/
theorem sis_sum_inNeighbors_sub_diag {n : ℕ} (sis : NetworkedSIS n)
    (hβ : ∀ a b, 0 ≤ sis.β a b) (i : Fin n) (ϕ : Fin n → ℝ) :
    ∑ j : inNeighbors (sisGraph sis) i, sis.β i j.1 * ϕ j.1 =
      (∑ j : Fin n, sis.β i j * ϕ j) - sis.β i i * ϕ i := by
  linarith [sis_sum_inNeighbors_add_diag sis hβ i ϕ]

/-- Full-network scalar `ccbfPsi2` formula expressed purely over `Fin n` sums (eliminating
`inNeighbors` subtype sums) whenever `∀ a b, 0 ≤ sis.β a b`. -/
theorem sis_ccbfPsi2_full_of_nonneg {n : ℕ} (sis : NetworkedSIS n)
    (hβ : ∀ a b, 0 ≤ sis.β a b) (i : Fin n) (η κ : ℝ)
    (x : NetState (sisDim n)) (u : NetControl (sisDim n)) :
    ccbfPsi2 (sisToNetwork sis) i (sisBarrier sis i) 0 (fun z ↦ η * z) (fun z ↦ κ * z)
        (twoHopProj (sisGraph sis) (sisDim n) i x) (u i)
        (inNeighborControlProj (sisGraph sis) (sisDim n) i u) =
      (1 - sisCoord (x i)) *
          ((∑ j : Fin n, sis.β i j * (sisCoord (x j) * sisCoord (u j))) -
            sis.β i i * (sisCoord (x i) * sisCoord (u i))) +
        (-(1 - sisCoord (x i)) *
            ((∑ j : Fin n, sis.β i j * sisDriftCoord sis x j) -
              sis.β i i * sisDriftCoord sis x i) +
          (sis.γ i - (1 - 2 * sisCoord (x i)) * sis.β i i +
            ((∑ j : Fin n, sis.β i j * sisCoord (x j)) -
              sis.β i i * sisCoord (x i))) * sisDriftCoord sis x i -
          sisCoord (x i) * sisCoord (u i) ^ 2 +
          (sisDriftCoord sis x i +
            ((1 - 2 * sisCoord (x i)) * sis.β i i - sis.γ i -
              ((∑ j : Fin n, sis.β i j * sisCoord (x j)) -
                sis.β i i * sisCoord (x i))) * sisCoord (x i)) * sisCoord (u i) +
          η * (-sisDriftCoord sis x i + sisCoord (x i) * sisCoord (u i)) +
          κ * (-sisDriftCoord sis x i + sisCoord (x i) * sisCoord (u i) +
            η * (sis.xbar i - sisCoord (x i)))) := by
  rw [sis_ccbfPsi2_full]
  have hs_drift : ∀ j : Fin n,
      sisDriftScalar sis j (oneHopProj (sisGraph sis) (sisDim n) j x) = sisDriftCoord sis x j :=
    fun j ↦ sisDriftScalar_oneHopProj sis hβ j x
  simp_rw [hs_drift]
  have hnbA : ∑ j : inNeighbors (sisGraph sis) i,
      (1 - sisCoord (x i)) * sis.β i j.1 * sisCoord (x j.1) * sisCoord (u j.1) =
      (1 - sisCoord (x i)) * ((∑ j : Fin n, sis.β i j * (sisCoord (x j) * sisCoord (u j))) -
        sis.β i i * (sisCoord (x i) * sisCoord (u i))) := by
    rw [← sis_sum_inNeighbors_sub_diag sis hβ i (fun j ↦ sisCoord (x j) * sisCoord (u j)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hnbB : ∑ j : inNeighbors (sisGraph sis) i,
      -(1 - sisCoord (x i)) * sis.β i j.1 * sisDriftCoord sis x j.1 =
      -(1 - sisCoord (x i)) * ((∑ j : Fin n, sis.β i j * sisDriftCoord sis x j) -
        sis.β i i * sisDriftCoord sis x i) := by
    rw [← sis_sum_inNeighbors_sub_diag sis hβ i (sisDriftCoord sis x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hnbA, hnbB, sis_sum_inNeighbors_sub_diag sis hβ i (fun j ↦ sisCoord (x j))]

end SISLieDerivatives

/-! ## 5. Non-Interference Analysis and CCBF Forward Invariance -/

section SISNonInterference

/-- Reciprocity helper: if `k ∈ outNeighbors (sisGraph sis) i`, then
`i ∈ inNeighbors (sisGraph sis) k`. -/
def sisOutToIn {n : ℕ} (sis : NetworkedSIS n) (i : Fin n)
    (k : outNeighbors (sisGraph sis) i) : inNeighbors (sisGraph sis) k.1 :=
  ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩

/-- **Pairwise coupling inner-product nonnegativity on `[0, 1]^n`**: for every `x ∈ sisCube n` and
nonnegative `β`, all outgoing neighbor coupling vectors $a_{ki}(x)$ ($k \in \mathcal{N}_i^-$)
have nonnegative pairwise inner products $\langle a_{ki}(x), a_{li}(x) \rangle \ge 0$. -/
theorem sis_coupling_inner_nonneg {n : ℕ} (sis : NetworkedSIS n) (hβ : ∀ a b, 0 ≤ sis.β a b)
    {x : NetState (sisDim n)} (hx : x ∈ sisCube n) (i : Fin n)
    (k l : outNeighbors (sisGraph sis) i) :
    0 ≤ ⟪ccbfCouplingCoeff (sisToNetwork sis) k.1 (sisBarrier sis k.1)
          (oneHopProj (sisGraph sis) (sisDim n) k.1 x) (sisOutToIn sis i k),
        ccbfCouplingCoeff (sisToNetwork sis) l.1 (sisBarrier sis l.1)
          (oneHopProj (sisGraph sis) (sisDim n) l.1 x) (sisOutToIn sis i l)⟫_ℝ := by
  rw [inner_euclidean_fin_one, sisCoord_ccbfCouplingCoeff, sisCoord_ccbfCouplingCoeff]
  simp only [oneHopProj_apply, oneHopPack_fst, oneHopPack_snd, inNeighborStateProj_apply,
    sisOutToIn]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hx k.1).2) (hβ k.1 i)) (hx i).1)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hx l.1).2) (hβ l.1 i)) (hx i).1)

/-- **Sharp characterization of strict weak non-interference on `[0, 1]^n`**: when
`outNeighbors (sisGraph sis) i` is nonempty and `x ∈ sisCube n`, there exists a separating vector
`a` with `0 < ⟪a, a_{ki}(x)⟫_ℝ` for all `k ∈ outNeighbors (sisGraph sis) i` if and only if
`0 < x_i` and `x_k < 1` for every outgoing neighbor `k`. -/
theorem sis_weaklyNonInterfering_iff {n : ℕ} (sis : NetworkedSIS n)
    {x : NetState (sisDim n)} (hx : x ∈ sisCube n) (i : Fin n)
    (hne : (outNeighbors (sisGraph sis) i).Nonempty) :
    (∃ a : NodeControl (sisDim n) i, ∀ k : outNeighbors (sisGraph sis) i,
      0 < ⟪a, ccbfCouplingCoeff (sisToNetwork sis) k.1 (sisBarrier sis k.1)
        (oneHopProj (sisGraph sis) (sisDim n) k.1 x) (sisOutToIn sis i k)⟫_ℝ) ↔
      0 < sisCoord (x i) ∧ ∀ k : outNeighbors (sisGraph sis) i, sisCoord (x k.1) < 1 := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨k₀, hk₀⟩ := hne
    have hk₀_val := ha ⟨k₀, hk₀⟩
    rw [inner_euclidean_fin_one, sisCoord_ccbfCouplingCoeff] at hk₀_val
    simp only [oneHopProj_apply, oneHopPack_fst, oneHopPack_snd, inNeighborStateProj_apply,
      sisOutToIn] at hk₀_val
    have hxi_pos : 0 < sisCoord (x i) :=
      lt_of_le_of_ne (hx i).1 fun h0 ↦ by simp [← h0] at hk₀_val
    refine ⟨hxi_pos, fun k ↦ lt_of_le_of_ne (hx k.1).2 fun h1 ↦ ?_⟩
    have hk_val := ha k
    rw [inner_euclidean_fin_one, sisCoord_ccbfCouplingCoeff] at hk_val
    simp only [oneHopProj_apply, oneHopPack_fst, oneHopPack_snd, inNeighborStateProj_apply,
      sisOutToIn, h1, sub_self, zero_mul, mul_zero] at hk_val
    exact lt_irrefl 0 hk_val
  · rintro ⟨hxi_pos, hxk_lt⟩
    refine ⟨sisVec 1, fun k ↦ ?_⟩
    rw [inner_euclidean_fin_one, sisCoord_sisVec, one_mul, sisCoord_ccbfCouplingCoeff]
    simp only [oneHopProj_apply, oneHopPack_fst, oneHopPack_snd, inNeighborStateProj_apply,
      sisOutToIn]
    exact mul_pos (mul_pos (sub_pos.mpr (hxk_lt k))
      ((mem_outNeighbors_sisGraph_iff sis i k.1).mp k.2).2) hxi_pos

/-- **Interior safe-state weak non-interference**: whenever every infection threshold satisfies
`sis.xbar k < 1`, at any safe state `x ∈ sisNetSafeSet sis` with `0 < sisCoord (x i)`, node `i`'s
outgoing neighbor safety constraints satisfy strict weak non-interference. -/
theorem sis_weaklyNonInterfering_of_safe_pos {n : ℕ} (sis : NetworkedSIS n)
    (hxbar_lt : ∀ k : Fin n, sis.xbar k < 1) {x : NetState (sisDim n)}
    (hx : x ∈ sisNetSafeSet sis) (i : Fin n) (hxi_pos : 0 < sisCoord (x i)) :
    ∃ a : NodeControl (sisDim n) i, ∀ k : outNeighbors (sisGraph sis) i,
      0 < ⟪a, ccbfCouplingCoeff (sisToNetwork sis) k.1 (sisBarrier sis k.1)
        (oneHopProj (sisGraph sis) (sisDim n) k.1 x) (sisOutToIn sis i k)⟫_ℝ := by
  refine ⟨sisVec 1, fun k ↦ ?_⟩
  rw [inner_euclidean_fin_one, sisCoord_sisVec, one_mul, sisCoord_ccbfCouplingCoeff]
  simp only [oneHopProj_apply, oneHopPack_fst, oneHopPack_snd, inNeighborStateProj_apply,
    sisOutToIn]
  have hsafe : 0 ≤ sis.xbar k.1 - sisCoord (x k.1) := hx.2 k.1
  exact mul_pos (mul_pos (sub_pos.mpr (by linarith [hxbar_lt k.1]))
    ((mem_outNeighbors_sisGraph_iff sis i k.1).mp k.2).2) hxi_pos

/-- **SIS CCBF forward invariance**: combining `sisCube_forwardInvariant` and
`ccbf_forward_invariant_along` for positive linear gains `0 < η`, `0 < κ`: any admissible SIS
trajectory `(x, u)` on `[0, ∞)` starting in `sisCube n` with `0 ≤ sisBarrier sis i` and
`0 ≤ ccbfPsi1` at `t = 0` whose control obeys $\dot{u}_i = d_i(u_i)$ and `0 ≤ ccbfPsi2` on `[0, ∞)`
remains in `sisNodeSafeSet sis i` and `ccbfSet1 ∩ ccbfSet2` for all `t ≥ 0`. -/
theorem sis_ccbf_forward_invariant {n : ℕ} (sis : NetworkedSIS n)
    (hγ : ∀ k, 0 ≤ sis.γ k) (hβ : ∀ a b, 0 ≤ sis.β a b)
    {x : ℝ → NetState (sisDim n)} {u : ℝ → NetControl (sisDim n)}
    (hx : IsNetworkTrajectoryOn (sisToNetwork sis) (Ici 0) x u)
    (i : Fin n) {d_i : NodeControl (sisDim n) i → NodeControl (sisDim n) i}
    {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hu_mem : ∀ s, 0 ≤ s → u s i ∈ (sisToNetwork sis).controlSet i)
    (hu_dyn : ODE.IsGlobalForwardODESol d_i ((sisToNetwork sis).controlSet i) (u 0 i)
      (fun s ↦ u s i))
    (hpsi2_ge : ∀ s, 0 ≤ s →
      0 ≤ ccbfPsi2 (sisToNetwork sis) i (sisBarrier sis i) d_i (fun z ↦ η * z) (fun z ↦ κ * z)
        (twoHopProj (sisGraph sis) (sisDim n) i (x s)) (u s i)
        (inNeighborControlProj (sisGraph sis) (sisDim n) i (u s)))
    (hcube0 : x 0 ∈ sisCube n)
    (hinit0 : 0 ≤ sisBarrier sis i (x 0 i))
    (hinit1 : 0 ≤ ccbfPsi1 (sisToNetwork sis) i (sisBarrier sis i) (fun z ↦ η * z)
      (oneHopProj (sisGraph sis) (sisDim n) i (x 0)) (u 0 i)) :
    ∀ t, 0 ≤ t →
      x t ∈ sisNodeSafeSet sis i ∧
      oneHopProj (sisGraph sis) (sisDim n) i (x t) ∈
        ccbfSet1 (sisToNetwork sis) i (sisBarrier sis i) ∩
          ccbfSet2 (sisToNetwork sis) i (sisBarrier sis i) (fun z ↦ η * z)
            ((sisToNetwork sis).controlSet i) := by
  have hccbf := ccbf_forward_invariant_along hx i (δ := 1) (L_η := η) (L_κ := κ) one_pos
    (fun r hr ↦ by nlinarith [hr.2]) (fun r hr ↦ by nlinarith [hr.2])
    (fun s _ ↦ (contDiff_sisBarrier sis i).differentiable (by simp) (x s i))
    (fun s _ ↦ differentiableAt_sisNodeLfH sis i _)
    (fun s _ ↦ (differentiable_sisNodeLgH sis i) _) ((differentiable_id).const_mul η)
    hu_mem hu_dyn hpsi2_ge hinit0 hinit1
  have hcube := sisCube_forwardInvariant sis hγ hβ hx hcube0
  intro t ht
  obtain ⟨_, h0, hset⟩ := hccbf t ht
  exact ⟨⟨hcube t ht, h0⟩, hset⟩

end SISNonInterference

/-! ## 6. Concrete 3-Node Epidemic Benchmark, Collaboration Necessity, and Discrepancies -/

section SISBenchmark

/-- Helper constructing a 3-node SIS state vector `[a, b, c]`. -/
noncomputable def sisState3 (a b c : ℝ) : NetState (sisDim 3) :=
  WithLp.toLp 2 (fun i ↦ sisVec (![a, b, c] i))

/-- Helper constructing a 3-node SIS control vector `[a, b, c]`. -/
noncomputable def sisCtrl3 (a b c : ℝ) : NetControl (sisDim 3) :=
  WithLp.toLp 2 (fun i ↦ sisVec (![a, b, c] i))

@[simp] theorem sisCoord_sisState3 (a b c : ℝ) (i : Fin 3) :
    sisCoord (sisState3 a b c i) = ![a, b, c] i := by simp [sisState3]

@[simp] theorem sisCoord_sisCtrl3 (a b c : ℝ) (i : Fin 3) :
    sisCoord (sisCtrl3 a b c i) = ![a, b, c] i := by simp [sisCtrl3]

/-- Canonical 3-node symmetric networked SIS epidemic benchmark with recovery rates
$\gamma_i = 0.3$, coupling $\beta_{ii} = 0.5$, $\beta_{ij} = 0.25$ ($i \ne j$), control bounds
$\bar{u}_i = 0.75$, and thresholds $\bar{x} = (0.10, 0.12, 0.18)$. -/
noncomputable def sisBenchmark3 : NetworkedSIS 3 where
  γ := fun _ ↦ 3 / 10
  β := Matrix.of fun i j ↦ if i = j then 1 / 2 else 1 / 4
  ubar := fun _ ↦ 3 / 4
  xbar := ![1 / 10, 3 / 25, 9 / 50]

@[simp, grind =] theorem sisBenchmark3_γ (i : Fin 3) : sisBenchmark3.γ i = 3 / 10 := rfl
@[simp, grind =] theorem sisBenchmark3_β (i j : Fin 3) :
    sisBenchmark3.β i j = if i = j then 1 / 2 else 1 / 4 := rfl
@[simp, grind =] theorem sisBenchmark3_ubar (i : Fin 3) : sisBenchmark3.ubar i = 3 / 4 := rfl
@[simp, grind =] theorem sisBenchmark3_xbar (i : Fin 3) :
    sisBenchmark3.xbar i = ![1 / 10, 3 / 25, 9 / 50] i := rfl

/-- Nominal safe initial state `![0.04, 0.01, 0.02]` for `sisBenchmark3`. -/
noncomputable def sisBenchInit : NetState (sisDim 3) := sisState3 (1 / 25) (1 / 100) (1 / 50)

@[simp, grind =] theorem sisCoord_sisBenchInit (i : Fin 3) :
    sisCoord (sisBenchInit i) = ![1 / 25, 1 / 100, 1 / 50] i := by simp [sisBenchInit]

/-- Interior collaboration-requiring safe state `![0.095, 0.11, 0.16]` for `sisBenchmark3`. -/
noncomputable def sisBenchCollab : NetState (sisDim 3) := sisState3 (19 / 200) (11 / 100) (4 / 25)

/-- Upper-right threshold corner `![0.10, 0.12, 0.18]` of `sisNetSafeSet sisBenchmark3`. -/
noncomputable def sisBenchCorner : NetState (sisDim 3) := sisState3 (1 / 10) (3 / 25) (9 / 50)

/-- Every infection coupling entry of `sisBenchmark3` is nonnegative. -/
theorem sisBenchmark3_β_nonneg (i j : Fin 3) : 0 ≤ sisBenchmark3.β i j := by
  fin_cases i <;> fin_cases j <;> norm_num [sisBenchmark3]

private theorem sisBenchmark3_outNeighbor_mem {i j : Fin 3} (hij : i ≠ j) :
    j ∈ outNeighbors (sisGraph sisBenchmark3) i := by
  refine (mem_outNeighbors_sisGraph_iff sisBenchmark3 i j).mpr ⟨hij.symm, ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [sisBenchmark3]

/-- Every distinct node `j ≠ i` is an incoming neighbor of `i` in `sisBenchmark3`. -/
theorem sisBenchmark3_inNeighbor_mem {i j : Fin 3} (hij : j ≠ i) :
    j ∈ inNeighbors (sisGraph sisBenchmark3) i := by
  refine (mem_inNeighbors_sisGraph_iff sisBenchmark3 i j).mpr ⟨hij, ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [sisBenchmark3]

/-- All benchmark parameters satisfy the standing model assumptions (`0 < γ`, `0 ≤ β`,
`0 ≤ ubar`, `xbar ∈ (0, 1)`). -/
theorem sisBenchmark3_params_valid :
    (∀ i, 0 < sisBenchmark3.γ i) ∧ (∀ i j, 0 ≤ sisBenchmark3.β i j) ∧
      (∀ i, 0 ≤ sisBenchmark3.ubar i) ∧ (∀ i, sisBenchmark3.xbar i ∈ Ioo 0 1) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [sisBenchmark3], sisBenchmark3_β_nonneg,
    fun i ↦ by fin_cases i <;> norm_num [sisBenchmark3],
    fun i ↦ by fin_cases i <;> norm_num [sisBenchmark3]⟩

/-- Discrepancy witness 1: `nodeLfiSqH` at node `0` of `sisBenchmark3` at `sisBenchInit`
disagrees with the published expression omitting $\sum_{j \in \mathcal{N}_i^+} \beta_{ij} x_j$. -/
theorem sis_nodeLfiSqH_paper_discrepancy :
    nodeLfiSqH (sisToNetwork sisBenchmark3) 0 (sisBarrier sisBenchmark3 0)
        (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) 0 sisBenchInit) ≠
      (sisBenchmark3.γ 0 -
          (1 - 2 * sisCoord (sisBenchInit 0)) * sisBenchmark3.β 0 0) *
        sisDriftScalar sisBenchmark3 0
          (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) 0 sisBenchInit) := by
  rw [sis_nodeLfiSqH, sisDriftScalar_oneHopProj sisBenchmark3 sisBenchmark3_β_nonneg 0 sisBenchInit]
  simp only [oneHopProj_apply, oneHopPack_fst, oneHopPack_snd, inNeighborStateProj_apply]
  rw [sis_sum_inNeighbors_sub_diag sisBenchmark3 sisBenchmark3_β_nonneg 0
    (fun j ↦ sisCoord (sisBenchInit j))]
  simp only [sisBenchInit, Fin.sum_univ_three, sisCoord_sisState3, sisBenchmark3, Matrix.of_apply]
  norm_num

/-- Discrepancy witness 2: `nodeLfjLfiH` at `(i = 0, j = 1)` of `sisBenchmark3` at `sisBenchInit`
disagrees with the published expression carrying an extraneous factor $x_j$. -/
theorem sis_nodeLfjLfiH_paper_discrepancy :
    let j1 : inNeighbors (sisGraph sisBenchmark3) 0 := ⟨1, sisBenchmark3_inNeighbor_mem (by decide)⟩
    nodeLfjLfiH (sisToNetwork sisBenchmark3) 0 (sisBarrier sisBenchmark3 0)
        (twoHopProj (sisGraph sisBenchmark3) (sisDim 3) 0 sisBenchInit) j1 ≠
      -(1 - sisCoord (sisBenchInit 0)) * sisBenchmark3.β 0 1 * sisCoord (sisBenchInit 1) *
        sisDriftScalar sisBenchmark3 1
          (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) 1 sisBenchInit) := by
  intro j1
  rw [sis_nodeLfjLfiH]
  have hnb : twoHopToNeighborOneHop (sisGraph sisBenchmark3) (sisDim 3) 0 j1
      (twoHopProj (sisGraph sisBenchmark3) (sisDim 3) 0 sisBenchInit) =
      oneHopProj (sisGraph sisBenchmark3) (sisDim 3) 1 sisBenchInit := by
    simpa [j1] using
      DFunLike.congr_fun (twoHopToNeighborOneHop_comp_twoHopProj (sisGraph sisBenchmark3)
        (sisDim 3) 0 j1) sisBenchInit
  rw [hnb, sisDriftScalar_oneHopProj sisBenchmark3 sisBenchmark3_β_nonneg 1 sisBenchInit]
  change -(1 - sisCoord (sisBenchInit 0)) * sisBenchmark3.β 0 1 * _ ≠ _
  simp only [sisBenchInit, Fin.sum_univ_three, sisCoord_sisState3, sisBenchmark3, Matrix.of_apply]
  norm_num

/-- Discrepancy witness 3: `ccbfCouplingCoeff` at `(i = 0, j = 1)` of `sisBenchmark3` at
`sisBenchInit` equals `(1 - x_0) * β_{01} * x_1`, disagreeing with the published expression
carrying an extra $x_1$ factor. -/
theorem sis_ccbfCouplingCoeff_paper_discrepancy :
    let j1 : inNeighbors (sisGraph sisBenchmark3) 0 := ⟨1, sisBenchmark3_inNeighbor_mem (by decide)⟩
    sisCoord (ccbfCouplingCoeff (sisToNetwork sisBenchmark3) 0 (sisBarrier sisBenchmark3 0)
        (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) 0 sisBenchInit) j1) ≠
      (1 - sisCoord (sisBenchInit 0)) * sisBenchmark3.β 0 1 * sisCoord (sisBenchInit 1) ^ 2 := by
  intro j1
  rw [sisCoord_ccbfCouplingCoeff, sisCoord_oneHopProj_fst, sisCoord_oneHopProj_snd]
  simp only [j1, sisBenchInit, sisCoord_sisState3, sisBenchmark3, Matrix.of_apply]
  norm_num

/-- Boundary failure of strict weak non-interference: at `x = ![0, 0.01, 0.02] ∈ sisCube 3`, node
`0` has nonempty outgoing neighbors yet no separating vector `a` can satisfy `0 < ⟪a, a_{k0}(x)⟫`.
-/
theorem sisBenchmark3_boundary_not_weaklyNonInterfering :
    let x := sisState3 0 (1 / 100) (1 / 50)
    x ∈ sisCube 3 ∧ (outNeighbors (sisGraph sisBenchmark3) 0).Nonempty ∧
      ¬ ∃ a : NodeControl (sisDim 3) 0, ∀ k : outNeighbors (sisGraph sisBenchmark3) 0,
        0 < ⟪a, ccbfCouplingCoeff (sisToNetwork sisBenchmark3) k.1
          (sisBarrier sisBenchmark3 k.1)
          (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) k.1 x)
          (sisOutToIn sisBenchmark3 0 k)⟫_ℝ := by
  intro x
  have hcube : x ∈ sisCube 3 := fun i ↦ by fin_cases i <;> norm_num [x]
  have hne : (outNeighbors (sisGraph sisBenchmark3) 0).Nonempty :=
    ⟨1, sisBenchmark3_outNeighbor_mem (by decide)⟩
  refine ⟨hcube, hne, ?_⟩
  rw [sis_weaklyNonInterfering_iff sisBenchmark3 hcube 0 hne]
  rintro ⟨h0, _⟩; simp [x] at h0

/-- Joint intended-domain feasibility: `sisBenchInit` with `u = 0` and unit gains `η = κ = 1`
strictly satisfies every safe-set, control-set, `ccbfPsi1`, `ccbfPsi2`, and weak non-interference
condition at all 3 nodes simultaneously. -/
theorem sisBenchmark3_init_jointly_feasible :
    let u₀ := sisCtrl3 0 0 0
    sisBenchInit ∈ sisNetSafeSet sisBenchmark3 ∧
      (∀ i, u₀ i ∈ (sisToNetwork sisBenchmark3).controlSet i) ∧
      (∀ i, oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i sisBenchInit ∈
        ccbfSet1 (sisToNetwork sisBenchmark3) i (sisBarrier sisBenchmark3 i) ∩
          ccbfSet2 (sisToNetwork sisBenchmark3) i (sisBarrier sisBenchmark3 i) (fun z ↦ 1 * z)
            ((sisToNetwork sisBenchmark3).controlSet i)) ∧
      (∀ i, 0 < ccbfPsi1 (sisToNetwork sisBenchmark3) i (sisBarrier sisBenchmark3 i)
        (fun z ↦ 1 * z) (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i sisBenchInit) (u₀ i)) ∧
      (∀ i, 0 < ccbfPsi2 (sisToNetwork sisBenchmark3) i (sisBarrier sisBenchmark3 i) 0
        (fun z ↦ 1 * z) (fun z ↦ 1 * z)
        (twoHopProj (sisGraph sisBenchmark3) (sisDim 3) i sisBenchInit) (u₀ i)
        (inNeighborControlProj (sisGraph sisBenchmark3) (sisDim 3) i u₀)) ∧
      (∀ i, ∃ a : NodeControl (sisDim 3) i, ∀ k : outNeighbors (sisGraph sisBenchmark3) i,
        0 < ⟪a, ccbfCouplingCoeff (sisToNetwork sisBenchmark3) k.1 (sisBarrier sisBenchmark3 k.1)
          (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) k.1 sisBenchInit)
          (sisOutToIn sisBenchmark3 i k)⟫_ℝ) := by
  intro u₀
  have hsafe : sisBenchInit ∈ sisNetSafeSet sisBenchmark3 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [sisBenchInit],
      fun i ↦ by fin_cases i <;> norm_num [sisBarrier, sisBenchInit, sisBenchmark3]⟩
  have hu : ∀ i, u₀ i ∈ (sisToNetwork sisBenchmark3).controlSet i := fun i ↦ by
    fin_cases i <;> norm_num [mem_sisControlSet_iff, u₀, sisBenchmark3]
  have hpsi1 : ∀ i, 0 < ccbfPsi1 (sisToNetwork sisBenchmark3) i (sisBarrier sisBenchmark3 i)
      (fun z ↦ 1 * z) (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i sisBenchInit) (u₀ i) := by
    intro i
    rw [sis_ccbfPsi1, sisDriftScalar_oneHopProj sisBenchmark3 sisBenchmark3_β_nonneg i sisBenchInit,
      sisCoord_oneHopProj_fst]
    fin_cases i <;> simp [sisBenchInit, u₀, Fin.sum_univ_three, sisBenchmark3] <;> norm_num
  have hpsi2 : ∀ i, 0 < ccbfPsi2 (sisToNetwork sisBenchmark3) i (sisBarrier sisBenchmark3 i) 0
      (fun z ↦ 1 * z) (fun z ↦ 1 * z)
      (twoHopProj (sisGraph sisBenchmark3) (sisDim 3) i sisBenchInit) (u₀ i)
      (inNeighborControlProj (sisGraph sisBenchmark3) (sisDim 3) i u₀) := by
    intro i; rw [sis_ccbfPsi2_full_of_nonneg sisBenchmark3 sisBenchmark3_β_nonneg i]
    fin_cases i <;>
      simp [sisDriftCoord, sisBenchInit, u₀, Fin.sum_univ_three, sisBenchmark3] <;> norm_num
  have hwni : ∀ i, ∃ a : NodeControl (sisDim 3) i,
      ∀ k : outNeighbors (sisGraph sisBenchmark3) i,
        0 < ⟪a, ccbfCouplingCoeff (sisToNetwork sisBenchmark3) k.1 (sisBarrier sisBenchmark3 k.1)
          (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) k.1 sisBenchInit)
          (sisOutToIn sisBenchmark3 i k)⟫_ℝ := fun i ↦
    sis_weaklyNonInterfering_of_safe_pos sisBenchmark3
      (fun k ↦ by fin_cases k <;> norm_num [sisBenchmark3]) hsafe i
      (by fin_cases i <;> norm_num [sisBenchInit])
  exact ⟨hsafe, hu, fun i ↦ ⟨hsafe.2 i, u₀ i, hu i, (hpsi1 i).le⟩, hpsi1, hpsi2, hwni⟩

/-- `sisBenchCollab` lies in `sisNetSafeSet` and in `ccbfSet1 ∩ ccbfSet2` at all 3 nodes. -/
theorem sisBenchmark3_collabState_mem_sets :
    sisBenchCollab ∈ sisNetSafeSet sisBenchmark3 ∧
      ∀ i : Fin 3, oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i sisBenchCollab ∈
        ccbfSet1 (sisToNetwork sisBenchmark3) i (sisBarrier sisBenchmark3 i) ∩
          ccbfSet2 (sisToNetwork sisBenchmark3) i (sisBarrier sisBenchmark3 i) (fun z ↦ 1 * z)
            ((sisToNetwork sisBenchmark3).controlSet i) := by
  have hsafe : sisBenchCollab ∈ sisNetSafeSet sisBenchmark3 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [sisBenchCollab],
      fun i ↦ by fin_cases i <;> norm_num [sisBarrier, sisBenchCollab, sisBenchmark3]⟩
  let u_max := sisCtrl3 (3 / 4) (3 / 4) (3 / 4)
  refine ⟨hsafe, fun i ↦ ⟨hsafe.2 i, u_max i,
      by fin_cases i <;> norm_num [mem_sisControlSet_iff, u_max, sisBenchmark3], ?_⟩⟩
  rw [sis_ccbfPsi1, sisDriftScalar_oneHopProj sisBenchmark3 sisBenchmark3_β_nonneg i sisBenchCollab,
    sisCoord_oneHopProj_fst]
  fin_cases i <;>
    simp [sisBenchCollab, u_max, Fin.sum_univ_three, sisBenchmark3] <;> norm_num

/-- **Necessity of neighbor collaboration at `sisBenchCollab`**:
(1) If neighbors apply zero control (`u 1 = 0`, `u 2 = 0`), then `ccbfPsi2 < 0` at node `0` for
every admissible control `u 0 ∈ [0, 0.75]`.
(2) Under collaborative control `u = (0.75, 0.75, 0.75)`, all 3 nodes satisfy `0 < ccbfPsi2`. -/
theorem sisBenchmark3_collaboration_needed :
    (∀ u : NetControl (sisDim 3), u 0 ∈ (sisToNetwork sisBenchmark3).controlSet 0 →
        u 1 = 0 → u 2 = 0 →
        ccbfPsi2 (sisToNetwork sisBenchmark3) 0 (sisBarrier sisBenchmark3 0) 0
          (fun z ↦ 1 * z) (fun z ↦ 1 * z)
          (twoHopProj (sisGraph sisBenchmark3) (sisDim 3) 0 sisBenchCollab) (u 0)
          (inNeighborControlProj (sisGraph sisBenchmark3) (sisDim 3) 0 u) < 0) ∧
      (let u_help := sisCtrl3 (3 / 4) (3 / 4) (3 / 4)
       (∀ i, u_help i ∈ (sisToNetwork sisBenchmark3).controlSet i) ∧
         ∀ i : Fin 3, 0 < ccbfPsi2 (sisToNetwork sisBenchmark3) i (sisBarrier sisBenchmark3 i) 0
           (fun z ↦ 1 * z) (fun z ↦ 1 * z)
           (twoHopProj (sisGraph sisBenchmark3) (sisDim 3) i sisBenchCollab) (u_help i)
           (inNeighborControlProj (sisGraph sisBenchmark3) (sisDim 3) i u_help)) := by
  constructor
  · intro u hu0 hu1 hu2
    rw [sis_ccbfPsi2_full_of_nonneg sisBenchmark3 sisBenchmark3_β_nonneg 0]
    simp only [sisDriftCoord, sisBenchCollab, Fin.sum_univ_three, sisCoord_sisState3,
      sisBenchmark3, Matrix.of_apply, hu1, hu2, sisCoord_zero, mul_zero]
    have hlo : 0 ≤ sisCoord (u 0) := hu0.1
    have hhi : sisCoord (u 0) ≤ 3 / 4 := hu0.2
    norm_num at *; nlinarith
  · intro u_help
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [mem_sisControlSet_iff, u_help, sisBenchmark3], ?_⟩
    intro i; rw [sis_ccbfPsi2_full_of_nonneg sisBenchmark3 sisBenchmark3_β_nonneg i]
    fin_cases i <;>
      simp [sisDriftCoord, sisBenchCollab, u_help, Fin.sum_univ_three, sisBenchmark3] <;> norm_num

/-- **Corner / budget infeasibility**: `sisBenchCorner ∈ sisNetSafeSet sisBenchmark3`, yet for
every gain `η` and every admissible `u_0 ∈ [0, 0.75]`, `ccbfPsi1 < 0`, proving
`ccbfSet2 ⊊ ccbfSet1`. -/
theorem sisBenchmark3_corner_infeasible_psi1 :
    sisBenchCorner ∈ sisNetSafeSet sisBenchmark3 ∧
      ∀ (η : ℝ) (u_0 : NodeControl (sisDim 3) 0),
        u_0 ∈ (sisToNetwork sisBenchmark3).controlSet 0 →
        ccbfPsi1 (sisToNetwork sisBenchmark3) 0 (sisBarrier sisBenchmark3 0) (fun z ↦ η * z)
          (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) 0 sisBenchCorner) u_0 < 0 := by
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [sisBenchCorner],
      fun i ↦ by fin_cases i <;> norm_num [sisBarrier, sisBenchCorner, sisBenchmark3]⟩, ?_⟩
  intro η u_0 hu0
  rw [sis_ccbfPsi1, sisDriftScalar_oneHopProj sisBenchmark3 sisBenchmark3_β_nonneg 0 sisBenchCorner,
    sisCoord_oneHopProj_fst]
  simp only [sisBenchCorner, Fin.sum_univ_three, sisCoord_sisState3, sisBenchmark3,
    Matrix.of_apply]
  have hhi : sisCoord u_0 ≤ 3 / 4 := hu0.2
  norm_num at *; linarith

end SISBenchmark

end Papers.arxiv_2310_03289
