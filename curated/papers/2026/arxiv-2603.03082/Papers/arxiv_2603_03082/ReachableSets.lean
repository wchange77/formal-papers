module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Maxwell Fitzsimmons, Jun
   Liu, "Safe and Robust Domains of Attraction for Discrete-Time Systems: A Set-Based
   Characterization and Certifiable Neural Network Estimation", arXiv:2603.03082 (v1),
   https://arxiv.org/abs/2603.03082v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import Papers.arxiv_2603_03082.Hyperspace

import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Feedforward Neural Networks, Set-Valued Dynamics, and Reachable Sets

This module formalizes continuity for feedforward neural networks (`TauCeti.Neuromanifold.MLPSpec`
from `TauCeti.Geometry.Neuromanifold.MLP.Basic`) in Section II and the uncertain discrete-time
set-valued dynamics, trajectories, reachable sets, semigroup identities, and Hausdorff continuity
results from Section III and Appendices C and D of Serry, Fitzsimmons, and Liu
(`arXiv:2603.03082v1`) in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_03082.continuous_evalPrefix`,
  `Papers.arxiv_2603_03082.continuous_realize`: continuity of prefix evaluations and
  realizations for multi-layer feedforward neural networks `TauCeti.Neuromanifold.MLPSpec` with
  continuous hidden scalar activations.
- `Papers.arxiv_2603_03082.setMap`, `continuous_setMap`: the one-step compact set map
  `X ↦ f(X, W)` and its continuity with respect to the Hausdorff metric.
- `Papers.arxiv_2603_03082.trajectory`, `IsAdmissibleDisturbance`, `reachableSetRaw`,
  `reachableSet`, `coe_reachableSet`: discrete-time trajectories, admissible disturbance signals,
  raw and compact reachable sets, and their set-level identification.
- `Papers.arxiv_2603_03082.reachableSet_eq_setMap_sub_one`,
  `reachableSet_eq_reachableSet_setMap`, `reachableSet_eq_iterate`, `isCompact_reachableSetRaw`,
  `nonempty_reachableSetRaw`, `continuous_reachableSet`: semigroup laws, compactness,
  nonemptiness, and Hausdorff continuity of finite-horizon reachable-set maps.

## Source correspondence

- `\label{sec:Preliminaries}`: `TauCeti.Neuromanifold.MLPSpec`, `continuous_evalPrefix`,
  `continuous_realize`.
- `\label{sec:ProblemFormulation}`, `\label{eq:System}`: `setMap`, `trajectory`,
  `IsAdmissibleDisturbance`, `reachableSetRaw`, `reachableSet`.
- `\label{lem:FCts}`: `continuous_setMap`.
- `\label{lem:SemiGroup}`: `reachableSet_eq_setMap_sub_one`,
  `reachableSet_eq_reachableSet_setMap`, `reachableSet_eq_iterate`, `coe_reachableSet`.
- `\label{lem:ReachableSetMap}`: `isCompact_reachableSetRaw`, `nonempty_reachableSetRaw`,
  `continuous_reachableSet`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Metric
open scoped Pointwise Topology

namespace Papers.arxiv_2603_03082

/-! ### Feedforward Neural Network Continuity (`TauCeti.Neuromanifold.MLPSpec`) -/

section NeuralNetworks

private lemma continuous_layerActivation {K : Type*} [TopologicalSpace K] {L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec K L) (hA : ∀ j : Fin (L - 1), Continuous (A.activation j))
    (i : Fin L) : Continuous (A.layerActivation i) := by
  by_cases hi : i.val + 1 < L
  · rw [A.layerActivation_of_lt i hi]
    exact hA ⟨i.val, by omega⟩
  · rw [A.layerActivation_of_val_add_one_eq i (by omega)]
    exact continuous_id

/-- If every hidden scalar activation `A.activation j` is continuous, then every prefix evaluation
`x ↦ A.evalPrefix θ x i` of `A : TauCeti.Neuromanifold.MLPSpec K L` is continuous. -/
@[continuity, fun_prop]
theorem continuous_evalPrefix {K : Type*} [NonUnitalNonAssocSemiring K] [TopologicalSpace K]
    [IsTopologicalSemiring K] {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec K L)
    (hA : ∀ j : Fin (L - 1), Continuous (A.activation j)) (θ : A.Parameters)
    (i : Fin (L + 1)) : Continuous (fun x ↦ A.evalPrefix θ x i) := by
  induction i using Fin.induction with
  | zero =>
    have h0 : (fun x ↦ A.evalPrefix θ x 0) = id := funext (A.evalPrefix_zero θ)
    rw [h0]
    exact continuous_id
  | succ i ih =>
    have hs :
        (fun x ↦ A.evalPrefix θ x i.succ) =
          fun x j ↦
            A.layerActivation i (((θ i).1.mulVec (A.evalPrefix θ x i.castSucc)) j + (θ i).2 j) :=
      funext fun x ↦ A.evalPrefix_succ θ x i
    rw [hs]
    refine continuous_pi fun j ↦ (continuous_layerActivation A hA i).comp ?_
    refine Continuous.add ?_ continuous_const
    simp only [Matrix.mulVec, dotProduct]
    have hsum : ∀ s : Finset (Fin (A.width i.castSucc)),
        Continuous (fun x ↦ ∑ k ∈ s, (θ i).1 j k * A.evalPrefix θ x i.castSucc k) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | @insert k t hkt ih_s =>
        simp only [Finset.sum_insert hkt]
        exact (continuous_const.mul ((continuous_apply k).comp ih)).add ih_s
    exact hsum Finset.univ

/-- If every hidden scalar activation `A.activation j` is continuous, then the realization
`A.realize θ : (Fin (A.width 0) → K) → (Fin (A.width (Fin.last L)) → K)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_realize {K : Type*} [NonUnitalNonAssocSemiring K] [TopologicalSpace K]
    [IsTopologicalSemiring K] {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec K L)
    (hA : ∀ j : Fin (L - 1), Continuous (A.activation j)) (θ : A.Parameters) :
    Continuous (A.realize θ) := by
  have hr : A.realize θ = fun x ↦ A.evalPrefix θ x (Fin.last L) :=
    funext (A.realize_def θ)
  rw [hr]
  exact continuous_evalPrefix A hA θ (Fin.last L)

end NeuralNetworks

/-! ### Uncertain Dynamics, Set Map, Trajectories, and Reachable Sets -/

section DynamicsAndReachableSets

/-- Set-valued one-step evolution map `X ↦ f(X, W) = Set.image2 (fun x w ↦ f (x, w)) X W` on
nonempty compact subsets. -/
def setMap {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (X : TopologicalSpace.NonemptyCompacts E) : TopologicalSpace.NonemptyCompacts E where
  carrier := Set.image2 (fun x w ↦ f (x, w)) (X : Set E) (W : Set F)
  isCompact' := by
    rw [Set.image2_curry]
    exact (X.isCompact.prod W.isCompact).image hf
  nonempty' := X.nonempty.image2 W.nonempty

@[simp, grind =]
theorem coe_setMap {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (X : TopologicalSpace.NonemptyCompacts E) :
    ((setMap f hf W X : TopologicalSpace.NonemptyCompacts E) : Set E) =
      Set.image2 (fun x w ↦ f (x, w)) (X : Set E) (W : Set F) := by
  exact rfl

/-- Membership characterization for `setMap f hf W X`. -/
theorem mem_setMap {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {f : E × F → E}
    {hf : Continuous f} {W : TopologicalSpace.NonemptyCompacts F}
    {X : TopologicalSpace.NonemptyCompacts E} {z : E} :
    z ∈ (setMap f hf W X : Set E) ↔ ∃ x ∈ (X : Set E), ∃ w ∈ (W : Set F), f (x, w) = z := by
  rw [coe_setMap, Set.mem_image2]

/-- `setMap` is monotone with respect to set inclusion. -/
theorem setMap_mono {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    {X Y : TopologicalSpace.NonemptyCompacts E} (hXY : (X : Set E) ⊆ (Y : Set E)) :
    (setMap f hf W X : Set E) ⊆ (setMap f hf W Y : Set E) := by
  simpa only [coe_setMap] using Set.image2_subset hXY Subset.rfl

/-- The one-step set map `setMap f hf W` is continuous on `TopologicalSpace.NonemptyCompacts E`
with respect to the Hausdorff distance. -/
@[continuity, fun_prop]
theorem continuous_setMap {E F : Type*} [MetricSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) :
    Continuous (setMap f hf W) := by
  rw [Metric.continuous_iff]
  intro X ε hε
  have hloc : ∀ p : ↥((X : Set E) ×ˢ (W : Set F)),
      ∃ δ > 0, ∃ V : Set F, IsOpen V ∧ p.1.2 ∈ V ∧
        ∀ x' ∈ Metric.ball p.1.1 δ, ∀ w' ∈ V, dist (f (x', w')) (f p.1) < ε / 4 := by
    intro ⟨⟨x, w⟩, _⟩
    have hnhds : f ⁻¹' Metric.ball (f (x, w)) (ε / 4) ∈ 𝓝 (x, w) :=
      hf.continuousAt (Metric.ball_mem_nhds _ (by positivity))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨U₁, hU₁, V₁, hV₁, hUV⟩ := hnhds
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨V, hVsub, hVopen, hwV⟩ := mem_nhds_iff.mp hV₁
    refine ⟨δ, hδ, V, hVopen, hwV, fun x' hx' w' hw' ↦ ?_⟩
    exact hUV ⟨hball hx', hVsub hw'⟩
  choose δ hδ V hVopen hwV hVdist using hloc
  have hcompact : IsCompact ((X : Set E) ×ˢ (W : Set F)) := X.isCompact.prod W.isCompact
  have hopen_cov : ∀ p : ↥((X : Set E) ×ˢ (W : Set F)),
      IsOpen (Metric.ball p.1.1 (δ p / 2) ×ˢ V p) := fun p ↦
    Metric.isOpen_ball.prod (hVopen p)
  have hsub_cov : (X : Set E) ×ˢ (W : Set F) ⊆
      ⋃ p : ↥((X : Set E) ×ˢ (W : Set F)), Metric.ball p.1.1 (δ p / 2) ×ˢ V p := by
    rintro ⟨x, w⟩ hxw
    exact Set.mem_iUnion.mpr ⟨⟨(x, w), hxw⟩,
      Metric.mem_ball_self (half_pos (hδ ⟨(x, w), hxw⟩)), hwV ⟨(x, w), hxw⟩⟩
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover _ hopen_cov hsub_cov
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := X.nonempty
    obtain ⟨w₀, hw₀⟩ := W.nonempty
    have hmem : (x₀, w₀) ∈ ⋃ p ∈ s, Metric.ball p.1.1 (δ p / 2) ×ˢ V p :=
      hs (Set.mk_mem_prod hx₀ hw₀)
    obtain ⟨p, hp, _⟩ := Set.mem_iUnion₂.mp hmem
    exact ⟨p, hp⟩
  let δ₀ : ℝ := s.inf' hs_ne (fun p ↦ δ p / 2)
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ half_pos (hδ p)
  refine ⟨δ₀, hδ₀, fun Y hYX ↦ ?_⟩
  have hdist_est : ∀ x ∈ (X : Set E), ∀ y : E, dist x y < δ₀ → ∀ w ∈ (W : Set F),
      dist (f (x, w)) (f (y, w)) ≤ ε / 2 := by
    intro x hx y hxy w hw
    have hxw := hs (Set.mk_mem_prod hx hw)
    obtain ⟨p, hp, hxp, hwp⟩ := Set.mem_iUnion₂.mp hxw
    have hδp : δ₀ ≤ δ p / 2 := Finset.inf'_le _ hp
    have hx_ball : x ∈ Metric.ball p.1.1 (δ p) :=
      (Metric.mem_ball.mp hxp).trans (half_lt_self (hδ p))
    have hy_ball : y ∈ Metric.ball p.1.1 (δ p) := by
      rw [Metric.mem_ball] at hxp ⊢
      calc
        dist y p.1.1 ≤ dist y x + dist x p.1.1 := dist_triangle y x p.1.1
        _ < δ₀ + δ p / 2 := add_lt_add (by rwa [dist_comm]) hxp
        _ ≤ δ p / 2 + δ p / 2 := by gcongr
        _ = δ p := add_halves (δ p)
    have h1 := hVdist p x hx_ball w hwp
    have h2 := hVdist p y hy_ball w hwp
    refine le_of_lt ?_
    calc
      dist (f (x, w)) (f (y, w)) ≤ dist (f (x, w)) (f p.1) + dist (f p.1) (f (y, w)) :=
        dist_triangle _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add h1 (by rwa [dist_comm] at h2)
      _ = ε / 2 := by ring
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hYX ⊢
  have hfin : Metric.hausdorffEDist (Y : Set E) (X : Set E) ≠ ⊤ := edist_ne_top Y X
  have hle : Metric.hausdorffDist ((setMap f hf W Y : TopologicalSpace.NonemptyCompacts E) : Set E)
      ((setMap f hf W X : TopologicalSpace.NonemptyCompacts E) : Set E) ≤ ε / 2 := by
    simp only [coe_setMap]
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · rintro z ⟨y, hy, w, hw, rfl⟩
      obtain ⟨x, hx, hyx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hYX hfin
      refine ⟨f (x, w), ⟨x, hx, w, hw, rfl⟩, ?_⟩
      rw [dist_comm]
      exact hdist_est x hx y (by rwa [dist_comm]) w hw
    · rintro z ⟨x, hx, w, hw, rfl⟩
      obtain ⟨y, hy, hyx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hx hYX hfin
      refine ⟨f (y, w), ⟨y, hy, w, hw, rfl⟩, ?_⟩
      exact hdist_est x hx y (by rwa [dist_comm]) w hw
  exact hle.trans_lt (half_lt_self hε)

/-- Trajectory `k ↦ φ_x^π(k)` of the discrete-time system `x_{k+1} = f(x_k, π_k)` starting at
`x` under disturbance sequence `π : ℕ → F`. -/
def trajectory {E F : Type*} (f : E × F → E) (x : E) (π : ℕ → F) : ℕ → E
  | 0 => x
  | k + 1 => f (trajectory f x π k, π k)

@[simp, grind =]
theorem trajectory_zero {E F : Type*} (f : E × F → E) (x : E) (π : ℕ → F) :
    trajectory f x π 0 = x := by
  exact rfl

@[simp, grind =]
theorem trajectory_succ {E F : Type*} (f : E × F → E) (x : E) (π : ℕ → F) (k : ℕ) :
    trajectory f x π (k + 1) = f (trajectory f x π k, π k) := by
  exact rfl

/-- Semigroup shift identity for `trajectory`:
`trajectory f x π (k + j) = trajectory f (trajectory f x π k) (fun i ↦ π (k + i)) j`. -/
theorem trajectory_add {E F : Type*} (f : E × F → E) (x : E) (π : ℕ → F) (k j : ℕ) :
    trajectory f x π (k + j) = trajectory f (trajectory f x π k) (fun i ↦ π (k + i)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, trajectory_succ, ih, trajectory_succ]

/-- First-step shift identity for `trajectory`:
`trajectory f x π (k + 1) = trajectory f (f (x, π 0)) (fun i ↦ π (i + 1)) k`. -/
theorem trajectory_one_add {E F : Type*} (f : E × F → E) (x : E) (π : ℕ → F) (k : ℕ) :
    trajectory f x π (k + 1) = trajectory f (f (x, π 0)) (fun i ↦ π (i + 1)) k := by
  rw [Nat.add_comm k 1, trajectory_add]
  simp only [trajectory_succ, trajectory_zero]
  congr 1
  ext i
  rw [Nat.add_comm 1 i]

/-- A disturbance sequence `π : ℕ → F` is admissible for `W : Set F` if `π k ∈ W` for all
`k : ℕ`. -/
def IsAdmissibleDisturbance {F : Type*} (W : Set F) (π : ℕ → F) : Prop :=
  ∀ k : ℕ, π k ∈ W

theorem isAdmissibleDisturbance_def {F : Type*} (W : Set F) (π : ℕ → F) :
    IsAdmissibleDisturbance W π ↔ ∀ k : ℕ, π k ∈ W := by
  exact Iff.rfl

/-- Time-shifting an admissible disturbance sequence preserves admissibility. -/
theorem isAdmissibleDisturbance_shift {F : Type*} {W : Set F} {π : ℕ → F}
    (hπ : IsAdmissibleDisturbance W π) (k : ℕ) :
    IsAdmissibleDisturbance W (fun i ↦ π (k + i)) := fun i ↦
  hπ (k + i)

/-- Raw reachable set `R(X, k)` of all states `trajectory f x π k` reached at step `k` from
`x ∈ X` under admissible disturbances `π` valued in `W`. -/
def reachableSetRaw {E F : Type*} (f : E × F → E) (W : Set F) (X : Set E) (k : ℕ) : Set E :=
  {y : E | ∃ x ∈ X, ∃ π : ℕ → F, IsAdmissibleDisturbance W π ∧ y = trajectory f x π k}

theorem reachableSetRaw_def {E F : Type*} (f : E × F → E) (W : Set F) (X : Set E) (k : ℕ) :
    reachableSetRaw f W X k =
      {y : E | ∃ x ∈ X, ∃ π : ℕ → F, IsAdmissibleDisturbance W π ∧ y = trajectory f x π k} := by
  exact rfl

@[simp, grind =]
theorem mem_reachableSetRaw {E F : Type*} {f : E × F → E} {W : Set F} {X : Set E} {k : ℕ}
    {y : E} :
    y ∈ reachableSetRaw f W X k ↔
      ∃ x ∈ X, ∃ π : ℕ → F, IsAdmissibleDisturbance W π ∧ y = trajectory f x π k := by
  exact Iff.rfl

/-- At time `0`, `reachableSetRaw f W X 0 = X` whenever `W` is nonempty. -/
@[simp]
theorem reachableSetRaw_zero {E F : Type*} {f : E × F → E} {W : Set F} (hW : W.Nonempty)
    (X : Set E) : reachableSetRaw f W X 0 = X := by
  ext y
  constructor
  · rintro ⟨x, hx, _, _, rfl⟩
    exact hx
  · intro hy
    obtain ⟨w₀, hw₀⟩ := hW
    exact ⟨y, hy, fun _ ↦ w₀, fun _ ↦ hw₀, rfl⟩

/-- Monotonicity of `reachableSetRaw` in the initial set `X`. -/
theorem reachableSetRaw_mono {E F : Type*} (f : E × F → E) (W : Set F) {X Y : Set E}
    (hXY : X ⊆ Y) (k : ℕ) : reachableSetRaw f W X k ⊆ reachableSetRaw f W Y k := by
  rintro y ⟨x, hx, π, hπ, rfl⟩
  exact ⟨x, hXY hx, π, hπ, rfl⟩

/-- Monotonicity of `reachableSetRaw` in the disturbance set `W`. -/
theorem reachableSetRaw_mono_disturbance {E F : Type*} (f : E × F → E) {W₁ W₂ : Set F}
    (hW : W₁ ⊆ W₂) (X : Set E) (k : ℕ) :
    reachableSetRaw f W₁ X k ⊆ reachableSetRaw f W₂ X k := by
  rintro y ⟨x, hx, π, hπ, rfl⟩
  exact ⟨x, hx, π, fun j ↦ hW (hπ j), rfl⟩

/-- `reachableSetRaw` commutes with arbitrary unions of initial sets. -/
theorem reachableSetRaw_iUnion {E F ι : Type*} (f : E × F → E) (W : Set F) (X : ι → Set E)
    (k : ℕ) : reachableSetRaw f W (⋃ i, X i) k = ⋃ i, reachableSetRaw f W (X i) k := by
  ext y
  simp only [mem_reachableSetRaw, Set.mem_iUnion]
  constructor
  · rintro ⟨x, ⟨i, hx⟩, π, hπ, rfl⟩
    exact ⟨i, x, hx, π, hπ, rfl⟩
  · rintro ⟨i, x, hx, π, hπ, rfl⟩
    exact ⟨x, ⟨i, hx⟩, π, hπ, rfl⟩

private lemma trajectory_eq_of_lt {E F : Type*} (f : E × F → E) (x : E) (π π' : ℕ → F)
    {k : ℕ} (hagree : ∀ j < k, π' j = π j) :
    trajectory f x π' k = trajectory f x π k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [trajectory_succ]
    have hprev : trajectory f x π' k = trajectory f x π k :=
      ih fun j hj ↦ hagree j (Nat.lt_succ_of_lt hj)
    rw [hprev, hagree k (Nat.lt_succ_self k)]

/-- One-step image formula
`reachableSetRaw f W X (k + 1) = Set.image2 (fun x w ↦ f (x, w)) (reachableSetRaw f W X k) W`.
-/
theorem reachableSetRaw_succ {E F : Type*} (f : E × F → E) (W : Set F) (X : Set E) (k : ℕ) :
    reachableSetRaw f W X (k + 1) =
      Set.image2 (fun x w ↦ f (x, w)) (reachableSetRaw f W X k) W := by
  classical
  ext y
  constructor
  · rintro ⟨x, hx, π, hπ, rfl⟩
    refine ⟨trajectory f x π k, ⟨x, hx, π, hπ, rfl⟩, π k, hπ k, rfl⟩
  · rintro ⟨z, ⟨x, hx, π, hπ, rfl⟩, w, hw, rfl⟩
    let π' : ℕ → F := fun i ↦ if i = k then w else π i
    have hπ' : IsAdmissibleDisturbance W π' := fun i ↦ by
      dsimp [π']
      split_ifs with hi
      · exact hw
      · exact hπ i
    refine ⟨x, hx, π', hπ', ?_⟩
    rw [trajectory_succ]
    have htraj : trajectory f x π' k = trajectory f x π k :=
      trajectory_eq_of_lt f x π π' fun j hj ↦ by simp [π', hj.ne]
    rw [htraj]
    simp [π']

/-- Commutation of `reachableSetRaw` with one-step image from the initial set:
`reachableSetRaw f W X (k + 1) = reachableSetRaw f W (Set.image2 (fun x w ↦ f (x, w)) X W) k`.
-/
theorem reachableSetRaw_succ' {E F : Type*} (f : E × F → E) {W : Set F} (hW : W.Nonempty)
    (X : Set E) (k : ℕ) :
    reachableSetRaw f W X (k + 1) =
      reachableSetRaw f W (Set.image2 (fun x w ↦ f (x, w)) X W) k := by
  induction k generalizing X with
  | zero => simp [reachableSetRaw_succ, reachableSetRaw_zero hW]
  | succ k ih =>
    rw [reachableSetRaw_succ, ih, ← reachableSetRaw_succ]

/-- Semigroup property for `reachableSetRaw`:
`reachableSetRaw f W X (k + j) = reachableSetRaw f W (reachableSetRaw f W X k) j`. -/
theorem reachableSetRaw_add {E F : Type*} (f : E × F → E) {W : Set F} (hW : W.Nonempty)
    (X : Set E) (k j : ℕ) :
    reachableSetRaw f W X (k + j) = reachableSetRaw f W (reachableSetRaw f W X k) j := by
  induction j with
  | zero => simp [reachableSetRaw_zero hW]
  | succ j ih =>
    rw [← Nat.add_assoc, reachableSetRaw_succ, ih, ← reachableSetRaw_succ]

/-- Reachable set at time `k` as an element of `TopologicalSpace.NonemptyCompacts E`, defined
by iterating `setMap f hf W`. -/
def reachableSet {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (X : TopologicalSpace.NonemptyCompacts E) (k : ℕ) : TopologicalSpace.NonemptyCompacts E :=
  (setMap f hf W)^[k] X

@[simp]
theorem reachableSet_zero {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (X : TopologicalSpace.NonemptyCompacts E) : reachableSet f hf W X 0 = X := by
  exact rfl

/-- One-step outer composition for `reachableSet`. -/
theorem reachableSet_succ {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (X : TopologicalSpace.NonemptyCompacts E) (k : ℕ) :
    reachableSet f hf W X (k + 1) = setMap f hf W (reachableSet f hf W X k) :=
  Function.iterate_succ_apply' (setMap f hf W) k X

/-- One-step inner composition for `reachableSet`. -/
theorem reachableSet_succ' {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (X : TopologicalSpace.NonemptyCompacts E) (k : ℕ) :
    reachableSet f hf W X (k + 1) = reachableSet f hf W (setMap f hf W X) k :=
  Function.iterate_succ_apply (setMap f hf W) k X

/-- Identification of the underlying set of `reachableSet` with `reachableSetRaw`. -/
@[simp]
theorem coe_reachableSet {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E)
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (X : TopologicalSpace.NonemptyCompacts E) (k : ℕ) :
    ((reachableSet f hf W X k : TopologicalSpace.NonemptyCompacts E) : Set E) =
      reachableSetRaw f (W : Set F) (X : Set E) k := by
  induction k with
  | zero => simp [reachableSetRaw_zero W.nonempty]
  | succ k ih =>
    rw [reachableSet_succ, coe_setMap, ih, reachableSetRaw_succ]

/-- For `k ≥ 1`, `reachableSet f hf W X k = setMap f hf W (reachableSet f hf W X (k - 1))`. -/
theorem reachableSet_eq_setMap_sub_one {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (X : TopologicalSpace.NonemptyCompacts E) {k : ℕ} (hk : 1 ≤ k) :
    reachableSet f hf W X k = setMap f hf W (reachableSet f hf W X (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  exact reachableSet_succ f hf W X m

/-- For `k ≥ 1`, `reachableSet f hf W X k = reachableSet f hf W (setMap f hf W X) (k - 1)`. -/
theorem reachableSet_eq_reachableSet_setMap {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] (f : E × F → E) (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) (X : TopologicalSpace.NonemptyCompacts E)
    {k : ℕ} (hk : 1 ≤ k) :
    reachableSet f hf W X k = reachableSet f hf W (setMap f hf W X) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  exact reachableSet_succ' f hf W X m

/-- Unfolding `reachableSet` as an iterate of `setMap`. -/
theorem reachableSet_eq_iterate {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (X : TopologicalSpace.NonemptyCompacts E) (k : ℕ) :
    reachableSet f hf W X k = (setMap f hf W)^[k] X := by
  exact rfl

/-- Set-level semigroup formula for `k ≥ 1`:
`reachableSetRaw f W X k = Set.image2 (fun x w ↦ f (x, w)) (reachableSetRaw f W X (k - 1)) W`.
-/
theorem reachableSetRaw_eq_image2_sub_one {E F : Type*} (f : E × F → E) (W : Set F)
    (X : Set E) {k : ℕ} (hk : 1 ≤ k) :
    reachableSetRaw f W X k =
      Set.image2 (fun x w ↦ f (x, w)) (reachableSetRaw f W X (k - 1)) W := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  exact reachableSetRaw_succ f W X m

/-- Set-level semigroup formula for `k ≥ 1` and nonempty `W`:
`reachableSetRaw f W X k = reachableSetRaw f W (Set.image2 (fun x w ↦ f (x, w)) X W) (k - 1)`.
-/
theorem reachableSetRaw_eq_reachableSetRaw_image2 {E F : Type*} (f : E × F → E) {W : Set F}
    (hW : W.Nonempty) (X : Set E) {k : ℕ} (hk : 1 ≤ k) :
    reachableSetRaw f W X k =
      reachableSetRaw f W (Set.image2 (fun x w ↦ f (x, w)) X W) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  exact reachableSetRaw_succ' f hW X m

/-- `reachableSet` is monotone with respect to set inclusion. -/
theorem reachableSet_mono {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    {X Y : TopologicalSpace.NonemptyCompacts E} (hXY : (X : Set E) ⊆ (Y : Set E)) (k : ℕ) :
    (reachableSet f hf W X k : Set E) ⊆ (reachableSet f hf W Y k : Set E) := by
  simpa only [coe_reachableSet] using reachableSetRaw_mono f (W : Set F) hXY k

/-- Semigroup composition:
`reachableSet f hf W X (k + j) = reachableSet f hf W (reachableSet f hf W X k) j`. -/
theorem reachableSet_add {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F)
    (X : TopologicalSpace.NonemptyCompacts E) (k j : ℕ) :
    reachableSet f hf W X (k + j) = reachableSet f hf W (reachableSet f hf W X k) j := by
  simpa [reachableSet, Nat.add_comm] using Function.iterate_add_apply (setMap f hf W) j k X

/-- Every finite-time reachable set `reachableSetRaw f W X k` of a compact set `X` under
continuous dynamics `f` and compact disturbance set `W` is compact. -/
theorem isCompact_reachableSetRaw {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → E} (hf : Continuous f) {W : Set F} (hW : IsCompact W) {X : Set E}
    (hX : IsCompact X) (k : ℕ) : IsCompact (reachableSetRaw f W X k) := by
  induction k with
  | zero =>
    rcases W.eq_empty_or_nonempty with rfl | hWne
    · have hempty : reachableSetRaw f (∅ : Set F) X 0 = ∅ := by
        ext y
        simp [mem_reachableSetRaw, IsAdmissibleDisturbance]
      rw [hempty]
      exact isCompact_empty
    · rw [reachableSetRaw_zero hWne]
      exact hX
  | succ k ih =>
    rw [reachableSetRaw_succ, Set.image2_curry]
    exact (ih.prod hW).image hf

/-- Every finite-time reachable set `reachableSetRaw f W X k` is nonempty whenever both `W`
and `X` are nonempty. -/
theorem nonempty_reachableSetRaw {E F : Type*} {f : E × F → E} {W : Set F} (hW : W.Nonempty)
    {X : Set E} (hX : X.Nonempty) (k : ℕ) : (reachableSetRaw f W X k).Nonempty := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨w, hw⟩ := hW
  exact ⟨trajectory f x (fun _ ↦ w) k, x, hx, fun _ ↦ w, fun _ ↦ hw, rfl⟩

/-- For each fixed horizon `k : ℕ`, the reachable-set map `X ↦ reachableSet f hf W X k` is
continuous on `TopologicalSpace.NonemptyCompacts E` with respect to the Hausdorff distance. -/
@[continuity, fun_prop]
theorem continuous_reachableSet {E F : Type*} [MetricSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) (k : ℕ) :
    Continuous (fun X : TopologicalSpace.NonemptyCompacts E ↦ reachableSet f hf W X k) :=
  (continuous_setMap f hf W).iterate k

end DynamicsAndReachableSets

end Papers.arxiv_2603_03082

end
