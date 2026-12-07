module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Li, Yunpeng Shi, Gilad Lerman,
   "Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent
   Synchronization", arXiv:2511.02329 (v1), https://arxiv.org/abs/2511.02329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02329.MessagePassing
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# WLS Convexity, Cycle-Sync Iteration, and Calibrated Epipolar Geometry

This module formalizes the weighted least squares (WLS) subproblem convexity, closed-form scale
optimality, the full iterative Cycle-Sync algorithm, and calibrated epipolar subspace orthogonality
of the Cycle-Sync framework:

1. **WLS Subproblem Convexity and Iterative Cycle-Sync Solver**: joint convexity of `wlsObjective`
   in `(t, α)` (`convexOn_wlsObjective`), optimality of `optimalEdgeScale`, and the iterative
   algorithm `cycleSyncStep` / `cycleSyncRun` (feasibility, minimality, zero objective at ground
   truth, and strict weight positivity).
2. **Calibrated Epipolar Subspace Orthogonality and Non-Vacuity Witnesses**: orthogonality of
   `epipolarNormal` to camera baselines and ground-truth directions
   (`epipolar_orthogonal_to_camera_baseline`, `epipolar_direction_orthogonal`, and
   `groundTruthDir_mem_epipolarSpan_orthogonal`), together with explicit non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2511_02329.wlsObjective`,
  `Papers.arxiv_2511_02329.wlsObjective_def`,
  `Papers.arxiv_2511_02329.wlsObjective_nonneg`,
  `Papers.arxiv_2511_02329.convexOn_wlsObjective`,
  `Papers.arxiv_2511_02329.one_le_optimalEdgeScale`,
  `Papers.arxiv_2511_02329.edgeResidual_optimalEdgeScale_le`
- `Papers.arxiv_2511_02329.IsWlsMinimizer`,
  `Papers.arxiv_2511_02329.isWlsMinimizer_def`,
  `Papers.arxiv_2511_02329.defaultAnnealingSchedule_mem_Icc`,
  `Papers.arxiv_2511_02329.cycleSyncStep`,
  `Papers.arxiv_2511_02329.weights_cycleSyncStep_mk`,
  `Papers.arxiv_2511_02329.step_cycleSyncStep`,
  `Papers.arxiv_2511_02329.isFeasibleLocationState_cycleSyncStep`,
  `Papers.arxiv_2511_02329.wlsObjective_cycleSyncStep_le`,
  `Papers.arxiv_2511_02329.wlsObjective_cycleSyncStep_groundTruth_eq_zero`,
  `Papers.arxiv_2511_02329.weights_pos_cycleSyncStep`,
  `Papers.arxiv_2511_02329.cycleSyncRun`,
  `Papers.arxiv_2511_02329.cycleSyncRun_def`,
  `Papers.arxiv_2511_02329.step_cycleSyncRun`,
  `Papers.arxiv_2511_02329.isFeasibleLocationState_cycleSyncRun`,
  `Papers.arxiv_2511_02329.weights_pos_cycleSyncRun`
- `Papers.arxiv_2511_02329.epipolarNormal_anticomm`,
  `Papers.arxiv_2511_02329.epipolar_orthogonal_to_camera_baseline`,
  `Papers.arxiv_2511_02329.epipolar_direction_orthogonal`,
  `Papers.arxiv_2511_02329.groundTruthDir_mem_epipolarSpan_orthogonal`,
  `Papers.arxiv_2511_02329.cycleSync_threeCamera_witness`,
  `Papers.arxiv_2511_02329.locationObjective_and_wlsMinimizer_witness`

## Source correspondence

Formalized from `main.tex` (`arXiv:2511.02329v1`):
- Section 2.2 (Solution of the proposed optimization with emphasis on cycles) and Algorithm 1
  (`alg:main`): WLS subproblem `eq:wls_2` and iterative Cycle-Sync updates.
- Section 2.4 (Our full pipeline for camera pose estimation): calibrated epipolar normal
  orthogonality $\langle \gamma_{ij}^*, R_i \eta_i^k \times R_j \eta_j^k \rangle = 0$.
-/

public section

namespace Papers.arxiv_2511_02329

open Real Matrix WithLp
open scoped Matrix InnerProductSpace

private lemma norm_sub_smul_groundTruthDir {V : Type*}
    (tStar : V → EuclideanSpace ℝ (Fin 3)) (u v : V) :
    ‖tStar u - tStar v‖ • groundTruthDir tStar u v = tStar u - tStar v := by
  rw [groundTruthDir_def, smul_smul]
  by_cases h : ‖tStar u - tStar v‖ = 0
  · rw [h, zero_mul, zero_smul]
    exact (norm_eq_zero.mp h).symm
  · rw [mul_inv_cancel₀ h, one_smul]

private lemma norm_sub_smul_proj_sq {u γ : EuclideanSpace ℝ (Fin 3)} (hγ : ‖γ‖ = 1) (α : ℝ) :
    ‖u - α • γ‖ ^ 2 = ‖u - ⟪u, γ⟫_ℝ • γ‖ ^ 2 + (α - ⟪u, γ⟫_ℝ) ^ 2 := by
  have hexpand : ∀ β : ℝ, ‖u - β • γ‖ ^ 2 = ‖u‖ ^ 2 - 2 * β * ⟪u, γ⟫_ℝ + β ^ 2 := fun β ↦ by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hγ, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [hexpand α, hexpand ⟪u, γ⟫_ℝ]
  ring

private lemma so3_inv_coe (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ((g⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  rfl

/-! ### 1. WLS Subproblem Convexity and Iterative Cycle-Sync Solver -/

section CycleSyncIteration

/-- Weighted least squares (WLS) subproblem objective
`∑ e ∈ G.edgeFinset, w e * symEdgeResidual γ hγ t (α e) e ^ 2` minimized at each Cycle-Sync
iteration. -/
noncomputable def wlsObjective {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e * symEdgeResidual γ hγ t (α e) e ^ 2

/-- Definitional unfolding of `wlsObjective`. -/
theorem wlsObjective_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : Sym2 V → ℝ) :
    wlsObjective G w γ hγ t α =
      ∑ e ∈ G.edgeFinset, w e * symEdgeResidual γ hγ t (α e) e ^ 2 := by rfl

/-- Nonnegativity of `wlsObjective` whenever all edge weights are nonnegative. -/
theorem wlsObjective_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : Sym2 V → ℝ) :
    0 ≤ wlsObjective G w γ hγ t α := by
  rw [wlsObjective_def]
  exact Finset.sum_nonneg fun e he ↦ mul_nonneg (hw e he) (sq_nonneg _)

private lemma convexOn_norm_sq :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by
    calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
        = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
          rw [hab, one_mul]
      _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
  have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hnn : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
    linarith
  exact hsq1.trans hsq2

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Finset ι} {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 trivial trivial ha hb hab

/-- Joint convexity of the WLS subproblem objective in `(t, α)` on the entire product space
`Set.univ` whenever `∀ e ∈ G.edgeFinset, 0 ≤ w e`. -/
theorem convexOn_wlsObjective {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v) :
    ConvexOn ℝ Set.univ
      (fun (p : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ)) ↦
        wlsObjective G w γ hγ p.1 p.2) := by
  have hsum : (fun (p : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ)) ↦
      wlsObjective G w γ hγ p.1 p.2) =
      fun p ↦ ∑ e ∈ G.edgeFinset, w e * symEdgeResidual γ hγ p.1 (p.2 e) e ^ 2 := by rfl
  rw [hsum]
  refine convexOn_finset_sum fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    let L : ((V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun p ↦ p.1 u - p.1 v - p.2 s(u, v) • γ u v
        map_add' := fun p q ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul]
          abel
        map_smul' := fun c p ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            smul_sub, smul_smul] }
    have hL : (fun p : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ) ↦
        w s(u, v) * symEdgeResidual γ hγ p.1 (p.2 s(u, v)) s(u, v) ^ 2) =
        fun p ↦ w s(u, v) • (‖L p‖ ^ 2) := by
      ext p
      rw [symEdgeResidual_mk, edgeResidual_def]
      rfl
    rw [hL]
    exact (convexOn_norm_sq.comp_linearMap L).smul (hw s(u, v) he)

/-- Feasibility of `optimalEdgeScale`: `1 ≤ optimalEdgeScale t γ u v`. -/
theorem one_le_optimalEdgeScale {V : Type*} (t : V → EuclideanSpace ℝ (Fin 3))
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (u v : V) :
    1 ≤ optimalEdgeScale t γ u v := by
  rw [optimalEdgeScale_def]
  exact le_max_left 1 _

/-- Optimality of `optimalEdgeScale` for the constrained 1D scale subproblem: when `‖γ u v‖ = 1`
and `1 ≤ α`, `edgeResidual γ t (optimalEdgeScale t γ u v) u v ≤ edgeResidual γ t α u v`. -/
theorem edgeResidual_optimalEdgeScale_le {V : Type*}
    {t : V → EuclideanSpace ℝ (Fin 3)} {γ : V → V → EuclideanSpace ℝ (Fin 3)}
    {u v : V} (hγ : ‖γ u v‖ = 1) {α : ℝ} (hα : 1 ≤ α) :
    edgeResidual γ t (optimalEdgeScale t γ u v) u v ≤ edgeResidual γ t α u v := by
  rw [edgeResidual_def, edgeResidual_def,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_smul_proj_sq hγ (optimalEdgeScale t γ u v),
    norm_sub_smul_proj_sq hγ α]
  have hsq : (optimalEdgeScale t γ u v - ⟪t u - t v, γ u v⟫_ℝ) ^ 2 ≤
      (α - ⟪t u - t v, γ u v⟫_ℝ) ^ 2 := by
    rw [optimalEdgeScale_def]
    set x : ℝ := ⟪t u - t v, γ u v⟫_ℝ
    rcases le_total 1 x with hx | hx
    · rw [max_eq_right hx, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [max_eq_left hx]
      have h0 : 0 ≤ 1 - x := sub_nonneg.mpr hx
      have hle : 1 - x ≤ α - x := sub_le_sub_right hα x
      exact pow_le_pow_left₀ h0 hle 2
  linarith

/-- Predicate stating that `(t, α)` is a global minimizer of the constrained WLS subproblem with
weights `w`. -/
def IsWlsMinimizer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : Sym2 V → ℝ) : Prop :=
  IsFeasibleLocationState G t α ∧
    ∀ t' α', IsFeasibleLocationState G t' α' →
      wlsObjective G w γ hγ t α ≤ wlsObjective G w γ hγ t' α'

/-- Definitional unfolding of `IsWlsMinimizer`. -/
theorem isWlsMinimizer_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : Sym2 V → ℝ) :
    IsWlsMinimizer G w γ hγ t α ↔
      IsFeasibleLocationState G t α ∧
        ∀ t' α', IsFeasibleLocationState G t' α' →
          wlsObjective G w γ hγ t α ≤ wlsObjective G w γ hγ t' α' := by
  rfl

/-- For every `t : ℕ`, `defaultAnnealingSchedule t` lies in `[0, 1]`. -/
theorem defaultAnnealingSchedule_mem_Icc (t : ℕ) :
    defaultAnnealingSchedule t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [defaultAnnealingSchedule_def, Set.mem_Icc]
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by linarith)]
  linarith

private lemma exists_wlsSolverCandidate {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v) :
    ∃ p : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ),
      IsFeasibleLocationState G p.1 p.2 ∧
        ((∃ q : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ),
            IsWlsMinimizer G w γ hγ q.1 q.2) →
          IsWlsMinimizer G w γ hγ p.1 p.2) := by
  by_cases hex : ∃ q : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ),
      IsWlsMinimizer G w γ hγ q.1 q.2
  · obtain ⟨q, hq⟩ := hex
    exact ⟨q, hq.1, fun _ ↦ hq⟩
  · refine ⟨(0, fun _ ↦ 1),
      (isFeasibleLocationState_def G 0 (fun _ ↦ 1)).mpr ⟨fun _ _ ↦ le_rfl, Finset.sum_const_zero⟩,
      fun h ↦ absurd h hex⟩

private lemma wlsSubproblemChoice_spec {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v) :
    let sol : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ) :=
      Classical.epsilon fun p : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ) ↦
        IsFeasibleLocationState G p.1 p.2 ∧
          ((∃ q : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ),
              IsWlsMinimizer G w γ hγ q.1 q.2) →
            IsWlsMinimizer G w γ hγ p.1 p.2)
    IsFeasibleLocationState G sol.1 sol.2 ∧
      ((∃ q : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ),
          IsWlsMinimizer G w γ hγ q.1 q.2) →
        IsWlsMinimizer G w γ hγ sol.1 sol.2) :=
  Classical.epsilon_spec (exists_wlsSolverCandidate G w γ hγ)

private lemma blendedIrlsWeight_symm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {γ : V → V → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ u v, γ v u = -γ u v)
    (β δ lamVal : ℝ) (tNext : V → EuclideanSpace ℝ (Fin 3)) (αNext : Sym2 V → ℝ)
    (u v : V) :
    let rNext : V → V → ℝ := fun x y ↦ edgeResidual γ tNext (αNext s(x, y)) x y
    let sNext : V → V → ℝ := messagePassingScore G β rNext tNext γ
    irlsWeightFn 4 δ ((1 - lamVal) * rNext u v + lamVal * sNext u v) / 4 =
      irlsWeightFn 4 δ ((1 - lamVal) * rNext v u + lamVal * sNext v u) / 4 := by
  intro rNext sNext
  have hr : ∀ x y : V, rNext y x = rNext x y := fun x y ↦ by
    dsimp only [rNext]
    rw [Sym2.eq_swap, edgeResidual_symm hγ]
  have hs : sNext v u = sNext u v :=
    messagePassingScore_symm G β rNext tNext hγ u v
  rw [hr u v, hs]

/-- One iteration of the Cycle-Sync algorithm: increments `step`, solves the constrained WLS
subproblem for `(tNext, αNext)` under `state.weights`, computes edge residuals `r_{ij,t}` and
cycle-edge message-passing scores `s_{ij,t}`, blends them via `lam (state.step + 1)`, and updates
edge weights via `irlsWeightFn 4 δ h / 4`. -/
noncomputable def cycleSyncStep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β δ : ℝ) (lam : ℕ → ℝ) (state : CycleSyncState V) : CycleSyncState V :=
  let tIdx : ℕ := state.step + 1
  let sol : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ) :=
    Classical.epsilon fun p : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ) ↦
      IsFeasibleLocationState G p.1 p.2 ∧
        ((∃ q : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ),
            IsWlsMinimizer G state.weights γ hγ q.1 q.2) →
          IsWlsMinimizer G state.weights γ hγ p.1 p.2)
  let tNext := sol.1
  let αNext := sol.2
  let rNext : V → V → ℝ := fun u v ↦ edgeResidual γ tNext (αNext s(u, v)) u v
  let sNext : V → V → ℝ := messagePassingScore G β rNext tNext γ
  let hNext : V → V → ℝ := fun u v ↦ (1 - lam tIdx) * rNext u v + lam tIdx * sNext u v
  { step := tIdx
    weights := Sym2.lift ⟨fun u v ↦ irlsWeightFn 4 δ (hNext u v) / 4,
      blendedIrlsWeight_symm G hγ β δ (lam tIdx) tNext αNext⟩
    locations := tNext
    scales := αNext }

/-- Evaluation of the updated symmetric edge weight `(cycleSyncStep ...).weights s(u, v)` in terms
of the updated locations and edge scales. -/
@[simp]
theorem weights_cycleSyncStep_mk {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β δ : ℝ) (lam : ℕ → ℝ) (state : CycleSyncState V) (u v : V) :
    let next := cycleSyncStep G γ hγ β δ lam state
    let rNext : V → V → ℝ := fun x y ↦ edgeResidual γ next.locations (next.scales s(x, y)) x y
    let sNext : V → V → ℝ := messagePassingScore G β rNext next.locations γ
    let huv : ℝ := (1 - lam (state.step + 1)) * rNext u v + lam (state.step + 1) * sNext u v
    next.weights s(u, v) = irlsWeightFn 4 δ huv / 4 := by rfl

/-- `cycleSyncStep` increments `state.step` by `1`. -/
@[simp, grind =]
theorem step_cycleSyncStep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β δ : ℝ) (lam : ℕ → ℝ) (state : CycleSyncState V) :
    (cycleSyncStep G γ hγ β δ lam state).step = state.step + 1 := by rfl

/-- The location and scale iterates produced by `cycleSyncStep` always satisfy
`IsFeasibleLocationState`. -/
theorem isFeasibleLocationState_cycleSyncStep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β δ : ℝ) (lam : ℕ → ℝ) (state : CycleSyncState V) :
    IsFeasibleLocationState G
      (cycleSyncStep G γ hγ β δ lam state).locations
      (cycleSyncStep G γ hγ β δ lam state).scales :=
  (wlsSubproblemChoice_spec G state.weights γ hγ).1

/-- Whenever the WLS subproblem admits a minimizer under `state.weights`, `cycleSyncStep`
achieves the minimum WLS objective among all feasible states `(t', α')`. -/
theorem wlsObjective_cycleSyncStep_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β δ : ℝ) (lam : ℕ → ℝ) (state : CycleSyncState V)
    (hex : ∃ q : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ),
      IsWlsMinimizer G state.weights γ hγ q.1 q.2)
    {t' : V → EuclideanSpace ℝ (Fin 3)} {α' : Sym2 V → ℝ}
    (hfeas : IsFeasibleLocationState G t' α') :
    wlsObjective G state.weights γ hγ
        (cycleSyncStep G γ hγ β δ lam state).locations
        (cycleSyncStep G γ hγ β δ lam state).scales ≤
      wlsObjective G state.weights γ hγ t' α' :=
  ((wlsSubproblemChoice_spec G state.weights γ hγ).2 hex).2 t' α' hfeas

/-- Under clean ground-truth directions, minimum baseline lengths `≥ 1`, centered ground-truth
locations, and nonnegative edge weights, `cycleSyncStep` attains zero WLS objective. -/
theorem wlsObjective_cycleSyncStep_groundTruth_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {tStar : V → EuclideanSpace ℝ (Fin 3)}
    {γ : V → V → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ u v, γ v u = -γ u v)
    (hdir : ∀ u v, G.Adj u v → γ u v = groundTruthDir tStar u v)
    (hdist : ∀ u v, G.Adj u v → 1 ≤ ‖tStar u - tStar v‖)
    (hzero : ∑ i : V, tStar i = 0)
    (β δ : ℝ) (lam : ℕ → ℝ) (state : CycleSyncState V)
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ state.weights e) :
    wlsObjective G state.weights γ hγ
      (cycleSyncStep G γ hγ β δ lam state).locations
      (cycleSyncStep G γ hγ β δ lam state).scales = 0 := by
  let αStar : Sym2 V → ℝ := groundTruthScale tStar
  have hfeasStar : IsFeasibleLocationState G tStar αStar := by
    refine (isFeasibleLocationState_def G tStar αStar).mpr ⟨fun e he ↦ ?_, hzero⟩
    induction e using Sym2.ind with
    | _ u v =>
      dsimp only [αStar]
      rw [groundTruthScale_mk]
      exact hdist u v (G.mem_edgeFinset.mp he)
  have hwlsStar : wlsObjective G state.weights γ hγ tStar αStar = 0 := by
    rw [wlsObjective_def]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hres : symEdgeResidual γ hγ tStar (αStar s(u, v)) s(u, v) = 0 := by
        dsimp only [αStar]
        rw [symEdgeResidual_mk, edgeResidual_def, groundTruthScale_mk, hdir u v huv,
          norm_sub_smul_groundTruthDir, sub_self, norm_zero]
      rw [hres, sq, mul_zero, mul_zero]
  have hex : ∃ q : (V → EuclideanSpace ℝ (Fin 3)) × (Sym2 V → ℝ),
      IsWlsMinimizer G state.weights γ hγ q.1 q.2 :=
    ⟨(tStar, αStar), hfeasStar, fun t' α' _ ↦
      hwlsStar ▸ wlsObjective_nonneg G hw γ hγ t' α'⟩
  exact le_antisymm
    ((wlsObjective_cycleSyncStep_le G γ hγ β δ lam state hex hfeasStar).trans_eq hwlsStar)
    (wlsObjective_nonneg G hw γ hγ _ _)

/-- Strict positivity of all updated edge weights after `cycleSyncStep` whenever `0 < δ` and
`lam (state.step + 1) ∈ [0, 1]`. -/
theorem weights_pos_cycleSyncStep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (lam : ℕ → ℝ) (state : CycleSyncState V)
    (hlam : lam (state.step + 1) ∈ Set.Icc (0 : ℝ) 1) (e : Sym2 V) :
    0 < (cycleSyncStep G γ hγ β δ lam state).weights e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [weights_cycleSyncStep_mk]
    set next := cycleSyncStep G γ hγ β δ lam state
    have hr : 0 ≤ edgeResidual γ next.locations (next.scales s(u, v)) u v :=
      edgeResidual_nonneg _ _ _ _ _
    have hs : 0 ≤ messagePassingScore G β
        (fun x y ↦ edgeResidual γ next.locations (next.scales s(x, y)) x y)
        next.locations γ u v :=
      messagePassingScore_nonneg _ _ _ _ _ _ _
    have hh : 0 ≤ (1 - lam (state.step + 1)) *
        edgeResidual γ next.locations (next.scales s(u, v)) u v +
        lam (state.step + 1) * messagePassingScore G β
          (fun x y ↦ edgeResidual γ next.locations (next.scales s(x, y)) x y)
          next.locations γ u v :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hlam.2) hr) (mul_nonneg hlam.1 hs)
    exact div_pos (irlsWeightFn_pos (by norm_num) hδ hh) (by norm_num)

/-- Multi-step execution of the Cycle-Sync algorithm starting from initial state `init` for `n`
iterations. -/
noncomputable def cycleSyncRun {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β δ : ℝ) (lam : ℕ → ℝ) (init : CycleSyncState V) : ℕ → CycleSyncState V
  | 0 => init
  | n + 1 => cycleSyncStep G γ hγ β δ lam (cycleSyncRun G γ hγ β δ lam init n)

/-- Definitional unfolding of `cycleSyncRun`. -/
theorem cycleSyncRun_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β δ : ℝ) (lam : ℕ → ℝ) (init : CycleSyncState V) (n : ℕ) :
    cycleSyncRun G γ hγ β δ lam init n =
      match n with
      | 0 => init
      | k + 1 => cycleSyncStep G γ hγ β δ lam (cycleSyncRun G γ hγ β δ lam init k) := by
  cases n <;> rfl

/-- Step counter invariant along `cycleSyncRun`. -/
@[simp, grind =]
theorem step_cycleSyncRun {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β δ : ℝ) (lam : ℕ → ℝ) (init : CycleSyncState V) (n : ℕ) :
    (cycleSyncRun G γ hγ β δ lam init n).step = init.step + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [cycleSyncRun, step_cycleSyncStep, ih, add_assoc]

/-- For every positive iteration count `n + 1`, the iterate `cycleSyncRun ... (n + 1)` satisfies
`IsFeasibleLocationState`. -/
theorem isFeasibleLocationState_cycleSyncRun {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β δ : ℝ) (lam : ℕ → ℝ) (init : CycleSyncState V) (n : ℕ) :
    IsFeasibleLocationState G
      (cycleSyncRun G γ hγ β δ lam init (n + 1)).locations
      (cycleSyncRun G γ hγ β δ lam init (n + 1)).scales :=
  isFeasibleLocationState_cycleSyncStep G γ hγ β δ lam _

/-- For every positive iteration count `n + 1`, all edge weights of `cycleSyncRun ... (n + 1)`
are strictly positive whenever `0 < δ` and `lam` maps positive steps into `[0, 1]`. -/
theorem weights_pos_cycleSyncRun {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (hγ : ∀ u v, γ v u = -γ u v)
    (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (lam : ℕ → ℝ)
    (hlam : ∀ t, lam (t + 1) ∈ Set.Icc (0 : ℝ) 1)
    (init : CycleSyncState V) (n : ℕ) (e : Sym2 V) :
    0 < (cycleSyncRun G γ hγ β δ lam init (n + 1)).weights e :=
  weights_pos_cycleSyncStep G γ hγ β hδ lam _ (hlam _) e

end CycleSyncIteration

/-! ### 2. Calibrated Epipolar Subspace Orthogonality and Non-Vacuity Witnesses -/

section EpipolarGeometry

/-- Antisymmetry of `epipolarNormal` under swapping camera-ray pairs. -/
theorem epipolarNormal_anticomm {V : Type*}
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : V)
    (ηi ηj : EuclideanSpace ℝ (Fin 3)) :
    epipolarNormal R j i ηj ηi = -epipolarNormal R i j ηi ηj := by
  rw [epipolarNormal_def, epipolarNormal_def]
  exact EuclideanSpace.cross_anticomm _ _

private lemma so3_mul_transpose_mulVec (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      WithLp.ofLp (WithLp.toLp 2 ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ WithLp.ofLp x))) = x := by
  ext k
  have hmul : (g : Matrix (Fin 3) (Fin 3) ℝ) * (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
    rw [← so3_inv_coe g]
    exact congrArg Subtype.val (mul_inv_cancel g)
  change ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
    ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ WithLp.ofLp x)) k = WithLp.ofLp x k
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- Epipolar coplanarity with camera baseline: if `ηi` and `ηj` are calibrated camera-frame rays
of a common 3D point `X`, then `epipolarNormal R i j ηi ηj` is orthogonal to the camera baseline
`tStar i - tStar j`. -/
theorem epipolar_orthogonal_to_camera_baseline {V : Type*}
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (tStar : V → EuclideanSpace ℝ (Fin 3)) (X : EuclideanSpace ℝ (Fin 3))
    (i j : V) (c₁ c₂ : ℝ) {ηi ηj : EuclideanSpace ℝ (Fin 3)}
    (hηi : ηi = WithLp.toLp 2
      ((R i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ WithLp.ofLp (c₁ • (X - tStar i))))
    (hηj : ηj = WithLp.toLp 2
      ((R j : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ WithLp.ofLp (c₂ • (X - tStar j)))) :
    ⟪tStar i - tStar j, epipolarNormal R i j ηi ηj⟫_ℝ = 0 := by
  rw [epipolarNormal_def, hηi, hηj, so3_mul_transpose_mulVec, so3_mul_transpose_mulVec,
    EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right, real_inner_smul_right,
    real_inner_smul_right]
  have hbase : tStar i - tStar j = (X - tStar j) - (X - tStar i) := by abel
  rw [hbase, inner_sub_left, EuclideanSpace.inner_cross_self, EuclideanSpace.inner_self_cross,
    sub_zero, mul_zero, mul_zero]

/-- Epipolar subspace orthogonality: if `ηi` and `ηj` are calibrated camera-frame rays of a
common 3D point `X`, then the ground-truth direction `groundTruthDir tStar i j` is orthogonal to
`epipolarNormal R i j ηi ηj`. -/
theorem epipolar_direction_orthogonal {V : Type*}
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (tStar : V → EuclideanSpace ℝ (Fin 3)) (X : EuclideanSpace ℝ (Fin 3))
    (i j : V) (c₁ c₂ : ℝ) {ηi ηj : EuclideanSpace ℝ (Fin 3)}
    (hηi : ηi = WithLp.toLp 2
      ((R i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ WithLp.ofLp (c₁ • (X - tStar i))))
    (hηj : ηj = WithLp.toLp 2
      ((R j : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ WithLp.ofLp (c₂ • (X - tStar j)))) :
    ⟪groundTruthDir tStar i j, epipolarNormal R i j ηi ηj⟫_ℝ = 0 := by
  rw [groundTruthDir_def, real_inner_smul_left,
    epipolar_orthogonal_to_camera_baseline R tStar X i j c₁ c₂ hηi hηj, mul_zero]

/-- Subspace formulation of calibrated epipolar orthogonality: for any family of 3D points
`X : ι → EuclideanSpace ℝ (Fin 3)` observed by calibrated cameras `R i` and `R j`, the
ground-truth direction `groundTruthDir tStar i j` lies in the orthogonal complement of the
subspace spanned by the induced epipolar normals `epipolarNormal R i j (ηi k) (ηj k)`. -/
theorem groundTruthDir_mem_epipolarSpan_orthogonal {V ι : Type*}
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (tStar : V → EuclideanSpace ℝ (Fin 3)) (X : ι → EuclideanSpace ℝ (Fin 3))
    (i j : V) (c₁ c₂ : ι → ℝ) {ηi ηj : ι → EuclideanSpace ℝ (Fin 3)}
    (hηi : ∀ k, ηi k = WithLp.toLp 2
      ((R i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ WithLp.ofLp (c₁ k • (X k - tStar i))))
    (hηj : ∀ k, ηj k = WithLp.toLp 2
      ((R j : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ WithLp.ofLp (c₂ k • (X k - tStar j)))) :
    groundTruthDir tStar i j ∈
      (Submodule.span ℝ (Set.range fun k ↦ epipolarNormal R i j (ηi k) (ηj k)))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨k, rfl⟩
    dsimp only
    rw [real_inner_comm]
    exact epipolar_direction_orthogonal R tStar (X k) i j (c₁ k) (c₂ k) (hηi k) (hηj k)
  | zero => exact inner_zero_left _
  | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
  | smul a _ _ ih => rw [real_inner_smul_left, ih, mul_zero]

private lemma euc3_norm_sq (x y z : ℝ) :
    ‖WithLp.toLp 2 (![x, y, z] : Fin 3 → ℝ)‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Non-vacuity witness on a nondegenerate three-camera configuration in $\mathbb{R}^3$ with
complete viewing graph `⊤ : SimpleGraph (Fin 3)`: exhibits centered camera centers with pairwise
distances $\ge 1$, a corrupted edge `(0, 1)` whose 3-cycle inconsistency through camera `2`
strictly exceeds `0` and equals `groundTruthCorruption`, strictly positive updated Cycle-Sync
weights, and a nonzero epipolar normal orthogonal to `groundTruthDir`. -/
theorem cycleSync_threeCamera_witness :
    ∃ (tStar : Fin 3 → EuclideanSpace ℝ (Fin 3))
      (γ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3))
      (hγ : ∀ u v, γ v u = -γ u v)
      (R : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (X : EuclideanSpace ℝ (Fin 3)),
      (∀ u v, (⊤ : SimpleGraph (Fin 3)).Adj u v → 1 ≤ ‖tStar u - tStar v‖) ∧
      (∑ i : Fin 3, tStar i = 0) ∧
      0 < cycleInconsistency tStar γ 0 1 2 ∧
      cycleInconsistency tStar γ 0 1 2 = groundTruthCorruption tStar γ 0 1 ∧
      let η0 := WithLp.toLp 2
        ((R 0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ WithLp.ofLp (X - tStar 0))
      let η1 := WithLp.toLp 2
        ((R 1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ WithLp.ofLp (X - tStar 1))
      epipolarNormal R 0 1 η0 η1 ≠ 0 ∧
      ⟪groundTruthDir tStar 0 1, epipolarNormal R 0 1 η0 η1⟫_ℝ = 0 ∧
      ∀ e : Sym2 (Fin 3),
        0 < (cycleSyncStep (⊤ : SimpleGraph (Fin 3)) γ hγ 20 (1e-8)
          defaultAnnealingSchedule
          ⟨0, fun _ ↦ 1, 0, fun _ ↦ 1⟩).weights e := by
  let tStar : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![-1, 0, 0], WithLp.toLp 2 ![0, 0, 0]]
  let γ01 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let γ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) := fun u v ↦
    if u = 0 ∧ v = 1 then γ01
    else if u = 1 ∧ v = 0 then -γ01
    else groundTruthDir tStar u v
  have hγ : ∀ u v, γ v u = -γ u v := by
    intro u v
    by_cases h01 : u = 0 ∧ v = 1
    · rcases h01 with ⟨rfl, rfl⟩; simp [γ]
    · by_cases h10 : u = 1 ∧ v = 0
      · rcases h10 with ⟨rfl, rfl⟩; simp [γ]
      · have hv01 : ¬ (v = 0 ∧ u = 1) := fun ⟨hv, hu⟩ ↦ h10 ⟨hu, hv⟩
        have hv10 : ¬ (v = 1 ∧ u = 0) := fun ⟨hv, hu⟩ ↦ h01 ⟨hu, hv⟩
        simp only [γ, h01, h10, hv01, hv10, ↓reduceIte]
        exact groundTruthDir_symm tStar u v
  let R : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun _ ↦ 1
  let X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  have hnorm_mk : ∀ x y z : ℝ,
      ‖WithLp.toLp 2 (![x, y, z] : Fin 3 → ℝ)‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := euc3_norm_sq
  have h01_sub : tStar 0 - tStar 1 = WithLp.toLp 2 ![2, 0, 0] := by
    ext i; fin_cases i <;> norm_num [tStar]
  have h01_norm : ‖tStar 0 - tStar 1‖ = 2 := by
    have hsq : ‖tStar 0 - tStar 1‖ ^ 2 = 2 ^ 2 := by
      rw [h01_sub, hnorm_mk]; norm_num
    nlinarith [norm_nonneg (tStar 0 - tStar 1)]
  have hdist : ∀ u v, (⊤ : SimpleGraph (Fin 3)).Adj u v → 1 ≤ ‖tStar u - tStar v‖ := by
    intro u v huv
    have hne : u ≠ v := huv
    have hsq : 1 ^ 2 ≤ ‖tStar u - tStar v‖ ^ 2 := by
      fin_cases u <;> fin_cases v <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hne ⊢
      · exact absurd rfl hne
      · rw [h01_norm]; norm_num
      · rw [show tStar 0 - tStar 2 = WithLp.toLp 2 ![1, 0, 0] by
          ext i; fin_cases i <;> norm_num [tStar], hnorm_mk]; norm_num
      · rw [norm_sub_rev, h01_norm]; norm_num
      · exact absurd rfl hne
      · rw [show tStar 1 - tStar 2 = WithLp.toLp 2 ![-1, 0, 0] by
          ext i; fin_cases i <;> norm_num [tStar], hnorm_mk]; norm_num
      · rw [show tStar 2 - tStar 0 = WithLp.toLp 2 ![-1, 0, 0] by
          ext i; fin_cases i <;> norm_num [tStar], hnorm_mk]; norm_num
      · rw [show tStar 2 - tStar 1 = WithLp.toLp 2 ![1, 0, 0] by
          ext i; fin_cases i <;> norm_num [tStar], hnorm_mk]; norm_num
      · exact absurd rfl hne
    nlinarith [norm_nonneg (tStar u - tStar v)]
  have hzero : ∑ i : Fin 3, tStar i = 0 := by
    ext i
    rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num [tStar]
  have hjk : γ 1 2 = groundTruthDir tStar 1 2 := by simp [γ]
  have hki : γ 2 0 = groundTruthDir tStar 2 0 := by simp [γ]
  have hwedge : cycleInconsistency tStar γ 0 1 2 = groundTruthCorruption tStar γ 0 1 :=
    cycleInconsistency_cleanWedge_eq_groundTruthCorruption tStar hjk hki
  have hcorr_pos : 0 < groundTruthCorruption tStar γ 0 1 := by
    rw [groundTruthCorruption_def, h01_norm]
    have hdir01 : groundTruthDir tStar 0 1 = WithLp.toLp 2 ![1, 0, 0] := by
      rw [groundTruthDir_def, h01_norm, h01_sub]
      ext i; fin_cases i <;> norm_num
    have hne0 : γ 0 1 - groundTruthDir tStar 0 1 ≠ 0 := by
      intro h
      have h0 := congr_fun (congrArg WithLp.ofLp h) 0
      have hγ01 : γ 0 1 = γ01 := by simp [γ]
      rw [hγ01, hdir01] at h0
      norm_num [γ01] at h0
    exact mul_pos (by norm_num) (norm_pos_iff.mpr hne0)
  refine ⟨tStar, γ, hγ, R, X, hdist, hzero, hwedge ▸ hcorr_pos, hwedge, ?_, ?_, ?_⟩
  · intro h0
    have hval : epipolarNormal R 0 1
        (WithLp.toLp 2 ((R 0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ WithLp.ofLp (X - tStar 0)))
        (WithLp.toLp 2 ((R 1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ WithLp.ofLp (X - tStar 1))) =
        WithLp.toLp 2 ![0, 0, -2] := by
      rw [epipolarNormal_def, so3_mul_transpose_mulVec, so3_mul_transpose_mulVec]
      ext i
      rw [EuclideanSpace.ofLp_cross]
      (fin_cases i <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp [crossProduct, tStar, X]); norm_num
    rw [hval] at h0
    have h2 := congr_fun (congrArg WithLp.ofLp h0) 2
    norm_num at h2
  · exact epipolar_direction_orthogonal R tStar X 0 1 1 1
      (by simp) (by simp)
  · exact weights_pos_cycleSyncStep (⊤ : SimpleGraph (Fin 3)) γ hγ 20 (by norm_num)
      defaultAnnealingSchedule ⟨0, fun _ ↦ 1, 0, fun _ ↦ 1⟩
      (defaultAnnealingSchedule_mem_Icc 1)

/-- Joint non-vacuity witness for `IsFeasibleLocationState`, `locationObjective`, and
`IsWlsMinimizer` on a nondegenerate three-camera configuration in $\mathbb{R}^3$. -/
theorem locationObjective_and_wlsMinimizer_witness :
    ∃ (tStar : Fin 3 → EuclideanSpace ℝ (Fin 3))
      (αStar : Sym2 (Fin 3) → ℝ)
      (γ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3))
      (hγ : ∀ u v, γ v u = -γ u v),
      IsFeasibleLocationState (⊤ : SimpleGraph (Fin 3)) tStar αStar ∧
      locationObjective (⊤ : SimpleGraph (Fin 3)) (welschL1Loss 4) γ hγ tStar αStar = 0 ∧
      IsWlsMinimizer (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) γ hγ tStar αStar := by
  let tStar : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![-1, 0, 0], WithLp.toLp 2 ![0, 0, 0]]
  let γ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) := groundTruthDir tStar
  have hγ : ∀ u v, γ v u = -γ u v := groundTruthDir_symm tStar
  have hnorm_mk : ∀ x y z : ℝ,
      ‖WithLp.toLp 2 (![x, y, z] : Fin 3 → ℝ)‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := euc3_norm_sq
  have h01_sub : tStar 0 - tStar 1 = WithLp.toLp 2 ![2, 0, 0] := by
    ext i; fin_cases i <;> norm_num [tStar]
  have h01_norm : ‖tStar 0 - tStar 1‖ = 2 := by
    have hsq : ‖tStar 0 - tStar 1‖ ^ 2 = 2 ^ 2 := by
      rw [h01_sub, hnorm_mk]; norm_num
    nlinarith [norm_nonneg (tStar 0 - tStar 1)]
  have hdist : ∀ u v, (⊤ : SimpleGraph (Fin 3)).Adj u v → 1 ≤ ‖tStar u - tStar v‖ := by
    intro u v huv
    have hne : u ≠ v := huv
    have hsq : 1 ^ 2 ≤ ‖tStar u - tStar v‖ ^ 2 := by
      fin_cases u <;> fin_cases v <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hne ⊢
      · exact absurd rfl hne
      · rw [h01_norm]; norm_num
      · rw [show tStar 0 - tStar 2 = WithLp.toLp 2 ![1, 0, 0] by
          ext i; fin_cases i <;> norm_num [tStar], hnorm_mk]; norm_num
      · rw [norm_sub_rev, h01_norm]; norm_num
      · exact absurd rfl hne
      · rw [show tStar 1 - tStar 2 = WithLp.toLp 2 ![-1, 0, 0] by
          ext i; fin_cases i <;> norm_num [tStar], hnorm_mk]; norm_num
      · rw [show tStar 2 - tStar 0 = WithLp.toLp 2 ![-1, 0, 0] by
          ext i; fin_cases i <;> norm_num [tStar], hnorm_mk]; norm_num
      · rw [show tStar 2 - tStar 1 = WithLp.toLp 2 ![1, 0, 0] by
          ext i; fin_cases i <;> norm_num [tStar], hnorm_mk]; norm_num
      · exact absurd rfl hne
    nlinarith [norm_nonneg (tStar u - tStar v)]
  have hzero : ∑ i : Fin 3, tStar i = 0 := by
    ext i
    rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num [tStar]
  obtain ⟨hfeas, hobj⟩ := locationObjective_groundTruth_eq_zero (⊤ : SimpleGraph (Fin 3)) hγ
    (fun _ _ _ ↦ rfl) hdist hzero 4
  let αStar : Sym2 (Fin 3) → ℝ :=
    Sym2.lift ⟨fun u v ↦ ‖tStar u - tStar v‖, fun u v ↦ norm_sub_rev (tStar u) (tStar v)⟩
  have hwls0 : wlsObjective (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) γ hγ tStar αStar = 0 := by
    rw [wlsObjective_def]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hres : symEdgeResidual γ hγ tStar (αStar s(u, v)) s(u, v) = 0 := by
        rw [symEdgeResidual_mk, edgeResidual_def]
        have hα : αStar s(u, v) = ‖tStar u - tStar v‖ := rfl
        rw [hα]
        dsimp only [γ]
        rw [norm_sub_smul_groundTruthDir, sub_self, norm_zero]
      rw [hres, sq, mul_zero, mul_zero]
  have hmin : IsWlsMinimizer (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) γ hγ tStar αStar :=
    ⟨hfeas, fun t' α' _ ↦ hwls0 ▸ wlsObjective_nonneg (⊤ : SimpleGraph (Fin 3))
      (fun _ _ ↦ zero_le_one) γ hγ t' α'⟩
  exact ⟨tStar, αStar, γ, hγ, hfeas, hobj, hmin⟩

end EpipolarGeometry

end Papers.arxiv_2511_02329

end
