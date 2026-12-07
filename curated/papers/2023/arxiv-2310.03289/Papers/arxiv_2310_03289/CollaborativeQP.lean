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
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Collaborative Safety QP, Responsibility Partitioning, and Weak Non-Interference

Formalization of the first half of Section 4 of Brooks A. Butler and
Philip E. Paré, *"Collaborative Safety-Critical Control for Dynamically Coupled Networked Systems"*
(`arXiv:2310.03289v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Collaborative QP**: `CollabControlPair`,
  `collabPairPack`, `collabControlObjective`, `collabSafeControlSet`,
  `IsCCBF.nonempty_collabSafeControlSet`,
  `IsCollabSafeControlMinimizer`, `existsUnique_collabSafeControl_of_isClosed_convex`,
  `existsUnique_collabSafeControl_of_concaveOn`.
* **Responsibility partitioning**: `outCouplingCoeff`,
  `IsMaxCapability`, `maxCapability`, `isMaxCapability_maxCapability`, `l1NormVec`,
  `couplingL1Weight`, `responsibilityShare`, `responsibilityDeficit`,
  `ccbfPsi2_nonneg_of_responsibility_partition`.
* **Halfspaces & weak non-interference**: `neighborRequestHalfspace`, `allNeighborHalfspaces`,
  `IsWeaklyNonInterfering`, `IsWeaklyNonInterferingAt`, `weaklyNonInterfering_neg_inner_witness`,
  `allNeighborHalfspaces_nonempty_of_weaklyNonInterfering`.

## Source correspondence

* `main.tex` (`\label{sec:colab_safety}`, lines 413–489, 578–606):
  - `\label{eq:min_safe_control_colab}` (`lines 416–421`): `IsCCBF.nonempty_collabSafeControlSet`,
    `IsCollabSafeControlMinimizer`, `existsUnique_collabSafeControl_of_isClosed_convex`,
    `existsUnique_collabSafeControl_of_concaveOn`.
  - `\label{eq:max_cap}`, `\label{eq:control_deficit}` (`lines 439–488`): `maxCapability`,
    `couplingL1Weight`, `responsibilityShare`, `responsibilityDeficit`,
    `ccbfPsi2_nonneg_of_responsibility_partition`.
  - `\label{eq:in_neighbor_constraint_k}`, `\label{eq:in_neighbor_constraint_all}`
    (`lines 467–473`): `neighborRequestHalfspace`, `allNeighborHalfspaces`.
  - Definition 5 `\label{def:weakly_non_interfering}` and Lemma 2
    `\label{lem:non_empty_constraints}` (`lines 583–605`): `IsWeaklyNonInterfering`,
    `IsWeaklyNonInterferingAt`, `allNeighborHalfspaces_nonempty_of_weaklyNonInterfering`.

## Formalization Notes

None in the declarations of this module (pairwise nonnegativity separation remark at
`lines 586–590` is sharpened in `weaklyNonInterfering_neg_inner_witness` and
`zero_pairwise_nonneg_not_weaklyNonInterfering`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_03289

/-! ## 1. Collaborative Safety Quadratic Program -/

section CollaborativeQP

variable {n : ℕ} {N M : Fin n → ℕ}

/-- Combined Hilbert $L^2$ space $\mathbb{R}^{M_i} \times \mathbb{R}^{M_i^+}$ of self and
incoming-neighbor controls for node `i`. -/
abbrev CollabControlPair (G : Digraph (Fin n)) (M : Fin n → ℕ) (i : Fin n) : Type :=
  WithLp 2 (NodeControl M i × InNeighborControl G M i)

/-- Pack a self control `u_i` and neighbor control `u_nb` into `CollabControlPair`. -/
def collabPairPack {G : Digraph (Fin n)} {M : Fin n → ℕ} {i : Fin n}
    (u_i : NodeControl M i) (u_nb : InNeighborControl G M i) : CollabControlPair G M i :=
  WithLp.toLp 2 (u_i, u_nb)

/-- First projection of `collabPairPack u_i u_nb`. -/
@[simp, grind =]
theorem collabPairPack_fst {G : Digraph (Fin n)} {M : Fin n → ℕ} {i : Fin n}
    (u_i : NodeControl M i) (u_nb : InNeighborControl G M i) :
    (collabPairPack u_i u_nb).fst = u_i := rfl

/-- Second projection of `collabPairPack u_i u_nb`. -/
@[simp, grind =]
theorem collabPairPack_snd {G : Digraph (Fin n)} {M : Fin n → ℕ} {i : Fin n}
    (u_i : NodeControl M i) (u_nb : InNeighborControl G M i) :
    (collabPairPack u_i u_nb).snd = u_nb := rfl

/-- Extensionality for `CollabControlPair G M i`. -/
@[scoped ext]
theorem collabControlPair_ext {G : Digraph (Fin n)} {M : Fin n → ℕ} {i : Fin n}
    {p₁ p₂ : CollabControlPair G M i} (h1 : p₁.fst = p₂.fst) (h2 : p₁.snd = p₂.snd) :
    p₁ = p₂ :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Quadratic nominal-tracking objective $\|u_i - u_i^n\|^2 + \|u_{\mathcal{N}_i^+} -
u_{\mathcal{N}_i^+}^n\|^2$. -/
noncomputable def collabControlObjective {G : Digraph (Fin n)} {M : Fin n → ℕ} {i : Fin n}
    (u_i_nom : NodeControl M i) (u_nb_nom : InNeighborControl G M i)
    (u_i : NodeControl M i) (u_nb : InNeighborControl G M i) : ℝ :=
  ‖u_i - u_i_nom‖ ^ 2 + ‖u_nb - u_nb_nom‖ ^ 2

/-- Definitional unfolding of `collabControlObjective`. -/
theorem collabControlObjective_def {G : Digraph (Fin n)} {M : Fin n → ℕ} {i : Fin n}
    (u_i_nom : NodeControl M i) (u_nb_nom : InNeighborControl G M i)
    (u_i : NodeControl M i) (u_nb : InNeighborControl G M i) :
    collabControlObjective u_i_nom u_nb_nom u_i u_nb =
      ‖u_i - u_i_nom‖ ^ 2 + ‖u_nb - u_nb_nom‖ ^ 2 := rfl

/-- Squared $L^2$-distance on `CollabControlPair` equals `collabControlObjective`. -/
theorem dist_sq_collabPair_eq {G : Digraph (Fin n)} {M : Fin n → ℕ} {i : Fin n}
    (u_i_nom : NodeControl M i) (u_nb_nom : InNeighborControl G M i)
    (u_i : NodeControl M i) (u_nb : InNeighborControl G M i) :
    dist (collabPairPack u_i_nom u_nb_nom) (collabPairPack u_i u_nb) ^ 2 =
      collabControlObjective u_i_nom u_nb_nom u_i u_nb := by
  rw [dist_comm, dist_eq_norm, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp [collabPairPack, collabControlObjective]

/-- Feasible set of collaborative control pairs satisfying box constraints and `0 ≤ ccbfPsi2`. -/
def collabSafeControlSet (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) (U : ∀ k : Fin n, Set (NodeControl M k))
    (x_th : TwoHopState net.graph N i) : Set (CollabControlPair net.graph M i) :=
  {p | p.fst ∈ U i ∧ (∀ j, p.snd j ∈ U j.1) ∧
    0 ≤ ccbfPsi2 net i h_i d_i η_i κ_i x_th p.fst p.snd}

/-- Membership characterization for `collabSafeControlSet`. -/
@[simp, grind =]
theorem mem_collabSafeControlSet_iff (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) (U : ∀ k : Fin n, Set (NodeControl M k))
    (x_th : TwoHopState net.graph N i) (p : CollabControlPair net.graph M i) :
    p ∈ collabSafeControlSet net i h_i d_i η_i κ_i U x_th ↔
      p.fst ∈ U i ∧ (∀ j, p.snd j ∈ U j.1) ∧
        0 ≤ ccbfPsi2 net i h_i d_i η_i κ_i x_th p.fst p.snd := Iff.rfl

/-- Every `IsCCBF` guarantees nonemptiness of `collabSafeControlSet` at any 2-hop state `x_th`
whose 1-hop projection lies in `ccbfSet1 net i h_i ∩ ccbfSet2 net i h_i η_i (U i)`. -/
theorem IsCCBF.nonempty_collabSafeControlSet
    {net : ControlAffineNetwork n N M} {i : Fin n} {h_i : NodeState N i → ℝ}
    {U : ∀ k : Fin n, Set (NodeControl M k)} {d_i : NodeControl M i → NodeControl M i}
    {η_i κ_i : ℝ → ℝ} (hccbf : IsCCBF net i h_i U d_i η_i κ_i)
    {x_th : TwoHopState net.graph N i}
    (hx : twoHopToOneHop net.graph N i x_th ∈
      ccbfSet1 net i h_i ∩ ccbfSet2 net i h_i η_i (U i)) :
    (collabSafeControlSet net i h_i d_i η_i κ_i U x_th).Nonempty := by
  obtain ⟨u_i, hui, u_nb, hunb, hpsi2⟩ := hccbf.2.2.2.2.2 x_th hx
  exact ⟨collabPairPack u_i u_nb, hui, hunb, hpsi2⟩

/-- Minimizer predicate for the collaborative safety quadratic program. -/
def IsCollabSafeControlMinimizer (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) (U : ∀ k : Fin n, Set (NodeControl M k))
    (x_th : TwoHopState net.graph N i)
    (u_i_nom : NodeControl M i) (u_nb_nom : InNeighborControl net.graph M i)
    (u_i : NodeControl M i) (u_nb : InNeighborControl net.graph M i) : Prop :=
  u_i ∈ U i ∧ (∀ j, u_nb j ∈ U j.1) ∧
    0 ≤ ccbfPsi2 net i h_i d_i η_i κ_i x_th u_i u_nb ∧
    ∀ (v_i : NodeControl M i) (v_nb : InNeighborControl net.graph M i),
      v_i ∈ U i → (∀ j, v_nb j ∈ U j.1) →
      0 ≤ ccbfPsi2 net i h_i d_i η_i κ_i x_th v_i v_nb →
      collabControlObjective u_i_nom u_nb_nom u_i u_nb ≤
        collabControlObjective u_i_nom u_nb_nom v_i v_nb

/-- Equivalence between `IsCollabSafeControlMinimizer` and nearest-point projection. -/
theorem isCollabSafeControlMinimizer_iff_mem_nearestPts
    (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) (U : ∀ k : Fin n, Set (NodeControl M k))
    (x_th : TwoHopState net.graph N i) (u_i_nom : NodeControl M i)
    (u_nb_nom : InNeighborControl net.graph M i) (u_i : NodeControl M i)
    (u_nb : InNeighborControl net.graph M i) :
    IsCollabSafeControlMinimizer net i h_i d_i η_i κ_i U x_th u_i_nom u_nb_nom u_i u_nb ↔
      collabPairPack u_i u_nb ∈
        VariationalAnalysis.nearestPts (collabSafeControlSet net i h_i d_i η_i κ_i U x_th)
          (collabPairPack u_i_nom u_nb_nom) := by
  rw [VariationalAnalysis.mem_nearestPts_iff, mem_collabSafeControlSet_iff]
  simp only [IsCollabSafeControlMinimizer, collabPairPack_fst, collabPairPack_snd]
  constructor
  · rintro ⟨hu, hnb, hpsi, hmin⟩
    refine ⟨⟨hu, hnb, hpsi⟩, fun q hq ↦ ?_⟩
    have hsq := hmin q.fst q.snd hq.1 hq.2.1 hq.2.2
    rw [← dist_sq_collabPair_eq, ← dist_sq_collabPair_eq, show collabPairPack q.fst q.snd = q by
      ext <;> rfl] at hsq
    exact le_of_sq_le_sq hsq dist_nonneg
  · rintro ⟨⟨hu, hnb, hpsi⟩, hdist⟩
    refine ⟨hu, hnb, hpsi, fun v_i v_nb hv hvnb hvpsi ↦ ?_⟩
    rw [← dist_sq_collabPair_eq, ← dist_sq_collabPair_eq]
    exact pow_le_pow_left₀ dist_nonneg (hdist (collabPairPack v_i v_nb) ⟨hv, hvnb, hvpsi⟩) 2

/-- Unique existence of the collaborative QP minimizer on nonempty closed convex feasible sets. -/
theorem existsUnique_collabSafeControl_of_isClosed_convex
    {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} {d_i : NodeControl M i → NodeControl M i}
    {η_i κ_i : ℝ → ℝ} {U : ∀ k : Fin n, Set (NodeControl M k)}
    {x_th : TwoHopState net.graph N i}
    (hne : (collabSafeControlSet net i h_i d_i η_i κ_i U x_th).Nonempty)
    (hcl : IsClosed (collabSafeControlSet net i h_i d_i η_i κ_i U x_th))
    (hcvx : Convex ℝ (collabSafeControlSet net i h_i d_i η_i κ_i U x_th))
    (u_i_nom : NodeControl M i) (u_nb_nom : InNeighborControl net.graph M i) :
    ∃! p : CollabControlPair net.graph M i,
      IsCollabSafeControlMinimizer net i h_i d_i η_i κ_i U x_th u_i_nom u_nb_nom p.fst p.snd := by
  obtain ⟨p, hp, huniq⟩ := VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex
    hne hcl hcvx (collabPairPack u_i_nom u_nb_nom)
  refine ⟨p, (isCollabSafeControlMinimizer_iff_mem_nearestPts ..).mpr (by convert hp; ext <;> rfl),
    fun q hq ↦ ?_⟩
  dsimp only at hq
  exact huniq q (by convert (isCollabSafeControlMinimizer_iff_mem_nearestPts ..).mp hq; ext <;> rfl)

/-- Closedness of `collabSafeControlSet` under closed control sets and continuous self-capability.
-/
theorem isClosed_collabSafeControlSet_of_continuousOn
    {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} {d_i : NodeControl M i → NodeControl M i}
    {η_i κ_i : ℝ → ℝ} {U : ∀ k : Fin n, Set (NodeControl M k)}
    {x_th : TwoHopState net.graph N i}
    (hUi : IsClosed (U i)) (hUnb : ∀ j : inNeighbors net.graph i, IsClosed (U j.1))
    (hcont : ContinuousOn (fun u_i ↦ ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i) (U i)) :
    IsClosed (collabSafeControlSet net i h_i d_i η_i κ_i U x_th) := by
  let fstL := WithLp.fstL 2 ℝ (NodeControl M i) (InNeighborControl net.graph M i)
  let sndL := WithLp.sndL 2 ℝ (NodeControl M i) (InNeighborControl net.graph M i)
  let box := (fstL ⁻¹' U i) ∩ ⋂ j : inNeighbors net.graph i,
    ((PiLp.proj 2 (fun k ↦ NodeControl M k.1) j).comp sndL) ⁻¹' U j.1
  have hbox : IsClosed box := (hUi.preimage fstL.continuous).inter (isClosed_iInter fun j ↦
    (hUnb j).preimage ((PiLp.proj 2 (fun k ↦ NodeControl M k.1) j).comp sndL).continuous)
  let φ : CollabControlPair net.graph M i → ℝ := fun p ↦
    ccbfPsi2 net i h_i d_i η_i κ_i x_th p.fst p.snd
  have hφ : ContinuousOn φ box := by
    rw [show φ = fun p ↦ (∑ j : inNeighbors net.graph i,
        ⟪ccbfCouplingCoeff net i h_i (twoHopToOneHop net.graph N i x_th) j,
          ((PiLp.proj 2 (fun k ↦ NodeControl M k.1) j).comp sndL) p⟫_ℝ) +
        ccbfSelfCapability net i h_i d_i η_i κ_i x_th (fstL p) from funext fun p ↦ by
      simpa [φ, fstL, sndL] using ccbfPsi2_eq_grouped net i h_i d_i η_i κ_i x_th p.fst p.snd]
    exact ContinuousOn.add (Continuous.continuousOn (by fun_prop))
      (hcont.comp fstL.continuous.continuousOn fun _ hp ↦ hp.1)
  rw [show collabSafeControlSet net i h_i d_i η_i κ_i U x_th = box ∩ φ ⁻¹' Ici 0 from by
    ext p; simp [box, φ, fstL, sndL]; tauto]
  exact hφ.preimage_isClosed_of_isClosed hbox isClosed_Ici

/-- Convexity of `collabSafeControlSet` under convex control sets and concave self-capability. -/
theorem convex_collabSafeControlSet_of_concaveOn
    {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} {d_i : NodeControl M i → NodeControl M i}
    {η_i κ_i : ℝ → ℝ} {U : ∀ k : Fin n, Set (NodeControl M k)}
    {x_th : TwoHopState net.graph N i}
    (hUi : Convex ℝ (U i)) (hUnb : ∀ j : inNeighbors net.graph i, Convex ℝ (U j.1))
    (hcav : ConcaveOn ℝ (U i) (fun u_i ↦ ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i)) :
    Convex ℝ (collabSafeControlSet net i h_i d_i η_i κ_i U x_th) := by
  intro p hp q hq a b ha hb hab
  refine ⟨hUi hp.1 hq.1 ha hb hab, fun j ↦ hUnb j (hp.2.1 j) (hq.2.1 j) ha hb hab, ?_⟩
  rw [ccbfPsi2_eq_grouped]
  have h1 := hp.2.2; rw [ccbfPsi2_eq_grouped] at h1
  have h2 := hq.2.2; rw [ccbfPsi2_eq_grouped] at h2
  have hlin : (∑ j : inNeighbors net.graph i,
      ⟪ccbfCouplingCoeff net i h_i (twoHopToOneHop net.graph N i x_th) j,
        (a • p + b • q).snd j⟫_ℝ) =
      a * (∑ j : inNeighbors net.graph i,
        ⟪ccbfCouplingCoeff net i h_i (twoHopToOneHop net.graph N i x_th) j, p.snd j⟫_ℝ) +
      b * (∑ j : inNeighbors net.graph i,
        ⟪ccbfCouplingCoeff net i h_i (twoHopToOneHop net.graph N i x_th) j, q.snd j⟫_ℝ) := by
    rw [show (a • p + b • q).snd = a • p.snd + b • q.snd from rfl]
    simp only [PiLp.add_apply, PiLp.smul_apply, inner_add_right, inner_smul_right,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc := hcav.2 hp.1 hq.1 ha hb hab
  simp only [smul_eq_mul] at hc
  rw [hlin, show (a • p + b • q).fst = a • p.fst + b • q.fst from rfl]
  nlinarith

/-- Unique existence of the collaborative QP minimizer under closed convex control sets and
continuous concave self-capability. -/
theorem existsUnique_collabSafeControl_of_concaveOn
    {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} {d_i : NodeControl M i → NodeControl M i}
    {η_i κ_i : ℝ → ℝ} {U : ∀ k : Fin n, Set (NodeControl M k)}
    {x_th : TwoHopState net.graph N i}
    (hne : (collabSafeControlSet net i h_i d_i η_i κ_i U x_th).Nonempty)
    (hUi : IsClosed (U i) ∧ Convex ℝ (U i))
    (hUnb : ∀ j : inNeighbors net.graph i, IsClosed (U j.1) ∧ Convex ℝ (U j.1))
    (hcont : ContinuousOn (fun u_i ↦ ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i) (U i))
    (hcav : ConcaveOn ℝ (U i) (fun u_i ↦ ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i))
    (u_i_nom : NodeControl M i) (u_nb_nom : InNeighborControl net.graph M i) :
    ∃! p : CollabControlPair net.graph M i,
      IsCollabSafeControlMinimizer net i h_i d_i η_i κ_i U x_th u_i_nom u_nb_nom p.fst p.snd :=
  existsUnique_collabSafeControl_of_isClosed_convex hne
    (isClosed_collabSafeControlSet_of_continuousOn hUi.1 (fun j ↦ (hUnb j).1) hcont)
    (convex_collabSafeControlSet_of_concaveOn hUi.2 (fun j ↦ (hUnb j).2) hcav)
    u_i_nom u_nb_nom

end CollaborativeQP

/-! ## 2. Outgoing Coupling, Maximum Capability, and Responsibility Partitioning -/

section ResponsibilityPartition

variable {n : ℕ} {N M : Fin n → ℕ}

/-- Outgoing-perspective coupling vector $a_{ki}(\mathbf{x}_k) =
\mathcal{L}_{g_i}\mathcal{L}_{f_k} h_k(\mathbf{x}_k) \in \mathbb{R}^{M_i}$. -/
noncomputable def outCouplingCoeff (net : ControlAffineNetwork n N M)
    (h : (i : Fin n) → NodeState N i → ℝ) (x : NetState N) (i : Fin n)
    (k : outNeighbors net.graph i) : NodeControl M i :=
  ccbfCouplingCoeff net k.1 (h k.1) (oneHopProj net.graph N k.1 x)
    ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩

/-- Definitional unfolding of `outCouplingCoeff`. -/
theorem outCouplingCoeff_def (net : ControlAffineNetwork n N M)
    (h : (i : Fin n) → NodeState N i → ℝ) (x : NetState N) (i : Fin n)
    (k : outNeighbors net.graph i) :
    outCouplingCoeff net h x i k =
      ccbfCouplingCoeff net k.1 (h k.1) (oneHopProj net.graph N k.1 x)
        ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩ := rfl

/-- Pairing `outCouplingCoeff net h x i k` with `u_i` equals the directional derivative of
node `k`'s drift Lie derivative along `net.actuation i (x i) u_i`. -/
theorem outCouplingCoeff_inner (net : ControlAffineNetwork n N M)
    (h : (i : Fin n) → NodeState N i → ℝ) (x : NetState N) (i : Fin n)
    (k : outNeighbors net.graph i) (u_i : NodeControl M i) :
    ⟪outCouplingCoeff net h x i k, u_i⟫_ℝ =
      nodeDxjLfH net k.1 (h k.1) (oneHopProj net.graph N k.1 x)
        ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩ (net.actuation i (x i) u_i) := by
  rw [outCouplingCoeff_def, ccbfCouplingCoeff_inner]
  simp [oneHopProj_apply, oneHopPack_snd, inNeighborStateProj_apply]

/-- Predicate asserting `cbar_i` attains the maximum self-capability over `Ubar_i`. -/
def IsMaxCapability (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) (x_th : TwoHopState net.graph N i)
    (Ubar_i : Set (NodeControl M i)) (cbar_i : ℝ) : Prop :=
  IsGreatest ((fun u_i ↦ ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i) '' Ubar_i) cbar_i

/-- Equivalence characterization of `IsMaxCapability`. -/
theorem isMaxCapability_iff (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) (x_th : TwoHopState net.graph N i)
    (Ubar_i : Set (NodeControl M i)) (cbar_i : ℝ) :
    IsMaxCapability net i h_i d_i η_i κ_i x_th Ubar_i cbar_i ↔
      (∃ u_i ∈ Ubar_i, ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i = cbar_i) ∧
        ∀ u_i ∈ Ubar_i, ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i ≤ cbar_i := by
  simp only [IsMaxCapability, IsGreatest, upperBounds, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun u hu ↦ h2 ⟨u, hu, rfl⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ⟨u, hu, heq⟩ ↦ heq ▸ h2 u hu⟩⟩

/-- Supremum expression for maximum node capability over `Ubar_i`. -/
noncomputable def maxCapability (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) (x_th : TwoHopState net.graph N i)
    (Ubar_i : Set (NodeControl M i)) : ℝ :=
  sSup ((fun u_i ↦ ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i) '' Ubar_i)

/-- Definitional unfolding of `maxCapability`. -/
theorem maxCapability_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) (x_th : TwoHopState net.graph N i)
    (Ubar_i : Set (NodeControl M i)) :
    maxCapability net i h_i d_i η_i κ_i x_th Ubar_i =
      sSup ((fun u_i ↦ ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i) '' Ubar_i) := rfl

/-- Attainment of `IsMaxCapability` by `maxCapability` on nonempty compact sets when self-capability
is continuous on `Ubar_i`. -/
theorem isMaxCapability_maxCapability {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} {d_i : NodeControl M i → NodeControl M i}
    {η_i κ_i : ℝ → ℝ} {x_th : TwoHopState net.graph N i} {Ubar_i : Set (NodeControl M i)}
    (hne : Ubar_i.Nonempty) (hcp : IsCompact Ubar_i)
    (hcont : ContinuousOn (fun u_i ↦ ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i) Ubar_i) :
    IsMaxCapability net i h_i d_i η_i κ_i x_th Ubar_i
      (maxCapability net i h_i d_i η_i κ_i x_th Ubar_i) := by
  have him_cp := hcp.image_of_continuousOn hcont
  rw [IsMaxCapability, maxCapability_def]
  exact ⟨him_cp.isClosed.csSup_mem (hne.image _) him_cp.bddAbove,
    fun _ hy ↦ le_csSup him_cp.bddAbove hy⟩

/-- Extract an admissible maximizer `u_i ∈ Ubar_i` from `IsMaxCapability`. -/
theorem exists_attainer_of_isMaxCapability {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} {d_i : NodeControl M i → NodeControl M i}
    {η_i κ_i : ℝ → ℝ} {x_th : TwoHopState net.graph N i} {Ubar_i : Set (NodeControl M i)}
    {cbar_i : ℝ} (hmax : IsMaxCapability net i h_i d_i η_i κ_i x_th Ubar_i cbar_i) :
    ∃ u_i ∈ Ubar_i, ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i = cbar_i ∧
      ∀ v_i ∈ Ubar_i, ccbfSelfCapability net i h_i d_i η_i κ_i x_th v_i ≤ cbar_i := by
  rw [isMaxCapability_iff] at hmax
  exact ⟨hmax.1.choose, hmax.1.choose_spec.1, hmax.1.choose_spec.2, hmax.2⟩

/-- Vector $\ell^1$-norm $\sum_{m=1}^d |v_m|$ on `EuclideanSpace ℝ (Fin d)`. -/
def l1NormVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ m : Fin d, |v m|

/-- Definitional unfolding of `l1NormVec`. -/
theorem l1NormVec_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    l1NormVec v = ∑ m : Fin d, |v m| := rfl

/-- Nonnegativity of `l1NormVec`. -/
theorem l1NormVec_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1NormVec v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `l1NormVec v = 0` if and only if `v = 0`. -/
@[simp, grind =]
theorem l1NormVec_eq_zero_iff {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    l1NormVec v = 0 ↔ v = 0 := by
  rw [l1NormVec_def, Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ abs_nonneg (v m)]
  exact ⟨fun h ↦ by ext m; exact abs_eq_zero.mp (h m (Finset.mem_univ m)),
    fun h m _ ↦ by simp [h]⟩

/-- Positivity of `l1NormVec` characterizes nonzero vectors. -/
theorem l1NormVec_pos_iff {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    0 < l1NormVec v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]; simp [l1NormVec_nonneg v]

/-- Candidate responsibility weight $W_i(j) = \|a_{ij}(\mathbf{x}_i)\|_1$. -/
noncomputable def couplingL1Weight (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i)
    (j : inNeighbors net.graph i) : ℝ :=
  l1NormVec (ccbfCouplingCoeff net i h_i x_oh j)

/-- Definitional unfolding of `couplingL1Weight`. -/
theorem couplingL1Weight_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i)
    (j : inNeighbors net.graph i) :
    couplingL1Weight net i h_i x_oh j = l1NormVec (ccbfCouplingCoeff net i h_i x_oh j) := rfl

/-- Nonnegativity of `couplingL1Weight`. -/
theorem couplingL1Weight_nonneg (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i)
    (j : inNeighbors net.graph i) : 0 ≤ couplingL1Weight net i h_i x_oh j :=
  l1NormVec_nonneg _

/-- `couplingL1Weight ... j = 0` if and only if `ccbfCouplingCoeff ... j = 0`. -/
@[simp, grind =]
theorem couplingL1Weight_eq_zero_iff (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i)
    (j : inNeighbors net.graph i) :
    couplingL1Weight net i h_i x_oh j = 0 ↔ ccbfCouplingCoeff net i h_i x_oh j = 0 :=
  l1NormVec_eq_zero_iff _

/-- Weighted responsibility share $\bar{c}\, w_j / \sum_{l \in s} w_l$ across neighbor set `s`. -/
noncomputable def responsibilityShare {α : Type*} (s : Finset α) (cbar : ℝ) (w : α → ℝ)
    (j : α) : ℝ :=
  cbar * w j / ∑ l ∈ s, w l

/-- Definitional unfolding of `responsibilityShare`. -/
theorem responsibilityShare_def {α : Type*} (s : Finset α) (cbar : ℝ) (w : α → ℝ) (j : α) :
    responsibilityShare s cbar w j = cbar * w j / ∑ l ∈ s, w l := rfl

/-- Exact partition identity $\sum_{j \in s} \mathrm{share}_j = \bar{c}$ when total weight is
nonzero. -/
theorem sum_responsibilityShare_eq {α : Type*} {s : Finset α} (cbar : ℝ) {w : α → ℝ}
    (hw : ∑ l ∈ s, w l ≠ 0) :
    ∑ j ∈ s, responsibilityShare s cbar w j = cbar := by
  simp only [responsibilityShare_def, ← Finset.sum_div, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ cbar hw

/-- Exact partition identity when total weight over `s` is strictly positive. -/
theorem sum_responsibilityShare_eq_of_pos {α : Type*} {s : Finset α} (cbar : ℝ) {w : α → ℝ}
    (hw : 0 < ∑ l ∈ s, w l) :
    ∑ j ∈ s, responsibilityShare s cbar w j = cbar :=
  sum_responsibilityShare_eq cbar hw.ne'

/-- Responsibility-partition soundness bridge: if `cbar_i ≤ ccbfSelfCapability ... u_i`, neighbor
shares `cbar_nb` sum to `cbar_i`, and every neighbor satisfies `0 ≤ ⟪a_{ij}, u_nb j⟫ + cbar_nb j`,
then `0 ≤ ccbfPsi2 net i h_i d_i η_i κ_i x_th u_i u_nb`. -/
theorem ccbfPsi2_nonneg_of_responsibility_partition
    {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} {d_i : NodeControl M i → NodeControl M i}
    {η_i κ_i : ℝ → ℝ} {x_th : TwoHopState net.graph N i}
    {u_i : NodeControl M i} {u_nb : InNeighborControl net.graph M i}
    {cbar_i : ℝ} {cbar_nb : inNeighbors net.graph i → ℝ}
    (hc_le : cbar_i ≤ ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i)
    (hpart : ∑ j : inNeighbors net.graph i, cbar_nb j = cbar_i)
    (hresp : ∀ j : inNeighbors net.graph i,
      0 ≤ ⟪ccbfCouplingCoeff net i h_i (twoHopToOneHop net.graph N i x_th) j, u_nb j⟫_ℝ +
        cbar_nb j) :
    0 ≤ ccbfPsi2 net i h_i d_i η_i κ_i x_th u_i u_nb := by
  rw [ccbfPsi2_eq_grouped]
  have hsum : 0 ≤ ∑ j : inNeighbors net.graph i,
      (⟪ccbfCouplingCoeff net i h_i (twoHopToOneHop net.graph N i x_th) j, u_nb j⟫_ℝ +
        cbar_nb j) := Finset.sum_nonneg fun j _ ↦ hresp j
  rw [Finset.sum_add_distrib, hpart] at hsum
  linarith

/-- Weighted-responsibility specialization of `ccbfPsi2_nonneg_of_responsibility_partition`. -/
theorem ccbfPsi2_nonneg_of_weighted_responsibility
    {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} {d_i : NodeControl M i → NodeControl M i}
    {η_i κ_i : ℝ → ℝ} {x_th : TwoHopState net.graph N i}
    {u_i : NodeControl M i} {u_nb : InNeighborControl net.graph M i}
    {cbar_i : ℝ} {w : inNeighbors net.graph i → ℝ}
    (hw : ∑ l : inNeighbors net.graph i, w l ≠ 0)
    (hc_le : cbar_i ≤ ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i)
    (hresp : ∀ j : inNeighbors net.graph i,
      0 ≤ ⟪ccbfCouplingCoeff net i h_i (twoHopToOneHop net.graph N i x_th) j, u_nb j⟫_ℝ +
        responsibilityShare Finset.univ cbar_i w j) :
    0 ≤ ccbfPsi2 net i h_i d_i η_i κ_i x_th u_i u_nb :=
  ccbfPsi2_nonneg_of_responsibility_partition hc_le (sum_responsibilityShare_eq cbar_i hw) hresp

/-- Responsibility deficit $\delta_i = \bar{c}_i - \sum_{j \in \mathcal{N}_i^+} \bar{c}_{ij}$. -/
noncomputable def responsibilityDeficit {n : ℕ} {G : Digraph (Fin n)} (i : Fin n) (cbar_i : ℝ)
    (cbar_in : inNeighbors G i → ℝ) : ℝ :=
  cbar_i - ∑ j : inNeighbors G i, cbar_in j

/-- Definitional unfolding of `responsibilityDeficit`. -/
theorem responsibilityDeficit_def {n : ℕ} {G : Digraph (Fin n)} (i : Fin n) (cbar_i : ℝ)
    (cbar_in : inNeighbors G i → ℝ) :
    responsibilityDeficit i cbar_i cbar_in = cbar_i - ∑ j : inNeighbors G i, cbar_in j := rfl

end ResponsibilityPartition

/-! ## 3. Halfspace Constraints and Weakly Non-Interfering Feasibility -/

section HalfspacesAndWeaklyNonInterfering

/-- Closed halfspace $\{u_i \mid 0 \le \langle a_{ki}, u_i \rangle + \mathrm{req}\}$. -/
def neighborRequestHalfspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a_ki : E) (req : ℝ) : Set E :=
  {u_i | 0 ≤ ⟪a_ki, u_i⟫_ℝ + req}

/-- Membership characterization for `neighborRequestHalfspace`. -/
@[simp, grind =]
theorem mem_neighborRequestHalfspace_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a_ki u_i : E} {req : ℝ} :
    u_i ∈ neighborRequestHalfspace a_ki req ↔ 0 ≤ ⟪a_ki, u_i⟫_ℝ + req := Iff.rfl

/-- Every `neighborRequestHalfspace` is closed. -/
theorem isClosed_neighborRequestHalfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a_ki : E) (req : ℝ) :
    IsClosed (neighborRequestHalfspace a_ki req) :=
  isClosed_Ici.preimage ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).add
    continuous_const)

/-- Every `neighborRequestHalfspace` is convex. -/
theorem convex_neighborRequestHalfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a_ki : E) (req : ℝ) :
    Convex ℝ (neighborRequestHalfspace a_ki req) := by
  intro u hu v hv a b ha hb hab
  simp only [mem_neighborRequestHalfspace_iff, inner_add_right, inner_smul_right] at *
  have h1 := mul_nonneg ha hu
  have h2 := mul_nonneg hb hv
  have hreq : (a + b) * req = req := by rw [hab, one_mul]
  linarith

/-- Intersection $\bigcap_{k \in \mathcal{N}_i^-} \overline{\mathcal{U}}_{ki}$ of all
outgoing-neighbor request halfspaces for node `i`. -/
noncomputable def allNeighborHalfspaces {n : ℕ} {M : Fin n → ℕ} (G : Digraph (Fin n)) (i : Fin n)
    (a_out : outNeighbors G i → NodeControl M i) (req : outNeighbors G i → ℝ) :
    Set (NodeControl M i) :=
  ⋂ k : outNeighbors G i, neighborRequestHalfspace (a_out k) (req k)

/-- Membership characterization for `allNeighborHalfspaces`. -/
@[simp, grind =]
theorem mem_allNeighborHalfspaces_iff {n : ℕ} {M : Fin n → ℕ} {G : Digraph (Fin n)} {i : Fin n}
    {a_out : outNeighbors G i → NodeControl M i} {req : outNeighbors G i → ℝ}
    {u_i : NodeControl M i} :
    u_i ∈ allNeighborHalfspaces G i a_out req ↔
      ∀ k : outNeighbors G i, 0 ≤ ⟪a_out k, u_i⟫_ℝ + req k := by
  simp [allNeighborHalfspaces]

/-- `allNeighborHalfspaces` is unconditionally closed. -/
theorem isClosed_allNeighborHalfspaces {n : ℕ} {M : Fin n → ℕ} (G : Digraph (Fin n)) (i : Fin n)
    (a_out : outNeighbors G i → NodeControl M i) (req : outNeighbors G i → ℝ) :
    IsClosed (allNeighborHalfspaces G i a_out req) :=
  isClosed_iInter fun k ↦ isClosed_neighborRequestHalfspace (a_out k) (req k)

/-- `allNeighborHalfspaces` is unconditionally convex. -/
theorem convex_allNeighborHalfspaces {n : ℕ} {M : Fin n → ℕ} (G : Digraph (Fin n)) (i : Fin n)
    (a_out : outNeighbors G i → NodeControl M i) (req : outNeighbors G i → ℝ) :
    Convex ℝ (allNeighborHalfspaces G i a_out req) :=
  convex_iInter fun k ↦ convex_neighborRequestHalfspace (a_out k) (req k)

/-- Weakly non-interfering coupling family: there exists `a` with `0 < ⟪a, a_out k⟫_ℝ` for all `k`.
-/
def IsWeaklyNonInterfering {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a_out : ι → E) : Prop :=
  ∃ a : E, ∀ k : ι, 0 < ⟪a, a_out k⟫_ℝ

/-- Equivalence characterization of `IsWeaklyNonInterfering`. -/
theorem isWeaklyNonInterfering_iff {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a_out : ι → E) :
    IsWeaklyNonInterfering a_out ↔ ∃ a : E, ∀ k : ι, 0 < ⟪a, a_out k⟫_ℝ := Iff.rfl

/-- Network specialization of `IsWeaklyNonInterfering` to outgoing couplings at `i`. -/
def IsWeaklyNonInterferingAt {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (h : (i : Fin n) → NodeState N i → ℝ) (x : NetState N) (i : Fin n) : Prop :=
  IsWeaklyNonInterfering (outCouplingCoeff net h x i)

/-- Equivalence characterization of `IsWeaklyNonInterferingAt`. -/
theorem isWeaklyNonInterferingAt_iff {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (h : (i : Fin n) → NodeState N i → ℝ) (x : NetState N) (i : Fin n) :
    IsWeaklyNonInterferingAt net h x i ↔
      ∃ a : NodeControl M i, ∀ k : outNeighbors net.graph i,
        0 < ⟪a, outCouplingCoeff net h x i k⟫_ℝ := Iff.rfl

/-- Every vector in a weakly non-interfering family is nonzero. -/
theorem IsWeaklyNonInterfering.ne_zero {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a_out : ι → E} (h : IsWeaklyNonInterfering a_out) (k : ι) :
    a_out k ≠ 0 := by
  obtain ⟨a, ha⟩ := h
  intro hk0
  have hpos := ha k
  rw [hk0, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- Planar separation witness: `a₁ = (1, -2)` and `a₂ = (1, 2)` satisfy `IsWeaklyNonInterfering`
with `a = (1, 0)` even though `⟪a₁, a₂⟫_ℝ = -3 < 0`. -/
theorem weaklyNonInterfering_neg_inner_witness :
    let a₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -2]
    let a₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
    IsWeaklyNonInterfering ![a₁, a₂] ∧ ⟪a₁, a₂⟫_ℝ < 0 := by
  intro a₁ a₂
  refine ⟨⟨WithLp.toLp 2 ![(1 : ℝ), 0], fun k ↦ ?_⟩, ?_⟩
  · fin_cases k
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [a₁]
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [a₂]
  · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [a₁, a₂]; norm_num

/-- Pairwise nonnegative inner products do not imply weak non-interference when a vector vanishes.
-/
theorem zero_pairwise_nonneg_not_weaklyNonInterfering :
    let a_out : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    (∀ k l, 0 ≤ ⟪a_out k, a_out l⟫_ℝ) ∧ ¬ IsWeaklyNonInterfering a_out := by
  intro a_out
  refine ⟨fun k l ↦ by simp [a_out], fun h ↦ h.ne_zero 0 rfl⟩

/-- Weakly non-interfering coupling vectors guarantee `allNeighborHalfspaces` is nonempty for any
request values `req`. -/
theorem allNeighborHalfspaces_nonempty_of_weaklyNonInterfering
    {n : ℕ} {M : Fin n → ℕ} (G : Digraph (Fin n)) (i : Fin n)
    {a_out : outNeighbors G i → NodeControl M i} (hw : IsWeaklyNonInterfering a_out)
    (req : outNeighbors G i → ℝ) :
    (allNeighborHalfspaces G i a_out req).Nonempty := by
  obtain ⟨a, ha⟩ := hw
  let f : outNeighbors G i → ℝ := fun l ↦ max 0 (-req l) / ⟪a, a_out l⟫_ℝ
  let t : ℝ := ∑ k : outNeighbors G i, f k
  refine ⟨t • a, mem_allNeighborHalfspaces_iff.mpr fun k ↦ ?_⟩
  have hle : f k ≤ t :=
    Finset.single_le_sum (f := f) (fun l _ ↦ div_nonneg (le_max_left _ _) (ha l).le)
      (Finset.mem_univ k)
  have hmul : max 0 (-req k) ≤ t * ⟪a, a_out k⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_right hle (ha k).le
    rwa [show f k * ⟪a, a_out k⟫_ℝ = max 0 (-req k) by
      dsimp [f]; exact div_mul_cancel₀ _ (ha k).ne'] at h1
  rw [inner_smul_right, real_inner_comm]
  linarith [le_max_right (0 : ℝ) (-req k)]

end HalfspacesAndWeaklyNonInterfering

end Papers.arxiv_2310_03289
