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

public import PaperLib.Geometry.Sphere.Triangle
public import PaperLib.Geometry.Sphere.Covering
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Core Definitions for Cycle-Sync Camera Pose Synchronization

This module provides the shared definitions, state structures, and unfolding lemmas for the
Cycle-Sync global camera pose estimation framework (`arXiv:2511.02329v1`).
-/

public section

namespace Papers.arxiv_2511_02329

open Real Matrix WithLp
open scoped Matrix InnerProductSpace

/-- Ground-truth unit direction `(tStar i - tStar j) / ‖tStar i - tStar j‖` in $\mathbb{R}^3$. -/
noncomputable def groundTruthDir {V : Type*} (tStar : V → EuclideanSpace ℝ (Fin 3))
    (i j : V) : EuclideanSpace ℝ (Fin 3) :=
  ‖tStar i - tStar j‖⁻¹ • (tStar i - tStar j)

theorem groundTruthDir_def {V : Type*} (tStar : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    groundTruthDir tStar i j = ‖tStar i - tStar j‖⁻¹ • (tStar i - tStar j) := by rfl

theorem groundTruthDir_symm {V : Type*} (tStar : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    groundTruthDir tStar j i = -groundTruthDir tStar i j := by
  rw [groundTruthDir_def, groundTruthDir_def, norm_sub_rev (tStar j) (tStar i),
    ← neg_sub (tStar i) (tStar j), smul_neg]

/-- Relative rotation matrix `R i * (R j)ᵀ` induced by absolute orientations in `SO(3)`. -/
def relativeRotation {V : Type*}
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : V) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (R i : Matrix (Fin 3) (Fin 3) ℝ) * (R j : Matrix (Fin 3) (Fin 3) ℝ)ᵀ

theorem relativeRotation_def {V : Type*}
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : V) :
    relativeRotation R i j =
      (R i : Matrix (Fin 3) (Fin 3) ℝ) * (R j : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by rfl

/-- Exponential-$L_1$ (Welsch-$L_1$) robust loss $\rho(x) = 1 - \exp(-a |x|)$. -/
noncomputable def welschL1Loss (a x : ℝ) : ℝ :=
  1 - Real.exp (-a * |x|)

theorem welschL1Loss_def (a x : ℝ) :
    welschL1Loss a x = 1 - Real.exp (-a * |x|) := by rfl

/-- Directed edge location residual `‖t u - t v - α • γ u v‖`. -/
noncomputable def edgeResidual {V : Type*} (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : ℝ) (u v : V) : ℝ :=
  ‖t u - t v - α • γ u v‖

theorem edgeResidual_def {V : Type*} (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : ℝ) (u v : V) :
    edgeResidual γ t α u v = ‖t u - t v - α • γ u v‖ := by rfl

/-- Feasibility constraints: `1 ≤ α e` on all edges and `∑ i, t i = 0`. -/
def IsFeasibleLocationState {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 1 ≤ α e) ∧ (∑ i : V, t i = 0)

theorem isFeasibleLocationState_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : V → EuclideanSpace ℝ (Fin 3)) (α : Sym2 V → ℝ) :
    IsFeasibleLocationState G t α ↔ (∀ e ∈ G.edgeFinset, 1 ≤ α e) ∧ (∑ i : V, t i = 0) := by
  rfl

/-- Canonical pairwise Euclidean distance assignment `‖tStar u - tStar v‖` on `Sym2 V`. -/
noncomputable def groundTruthScale {V : Type*} (tStar : V → EuclideanSpace ℝ (Fin 3)) :
    Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ ‖tStar u - tStar v‖, fun u v ↦ norm_sub_rev (tStar u) (tStar v)⟩

@[simp, grind =]
theorem groundTruthScale_mk {V : Type*} (tStar : V → EuclideanSpace ℝ (Fin 3)) (u v : V) :
    groundTruthScale tStar s(u, v) = ‖tStar u - tStar v‖ := by rfl

/-- IRLS reweighting function `f(x) = a * exp(-a * x) / (x + δ)`. -/
noncomputable def irlsWeightFn (a δ x : ℝ) : ℝ :=
  a * Real.exp (-a * x) / (x + δ)

theorem irlsWeightFn_def (a δ x : ℝ) :
    irlsWeightFn a δ x = a * Real.exp (-a * x) / (x + δ) := by rfl

/-- Ground-truth edge corruption level `s_{ij}^* = ‖tStar i - tStar j‖ * ‖γ i j - γ_{ij}^*‖`. -/
noncomputable def groundTruthCorruption {V : Type*} (tStar : V → EuclideanSpace ℝ (Fin 3))
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j : V) : ℝ :=
  ‖tStar i - tStar j‖ * ‖γ i j - groundTruthDir tStar i j‖

theorem groundTruthCorruption_def {V : Type*} (tStar : V → EuclideanSpace ℝ (Fin 3))
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    groundTruthCorruption tStar γ i j =
      ‖tStar i - tStar j‖ * ‖γ i j - groundTruthDir tStar i j‖ := by rfl

/-- Distance-weighted 3-cycle inconsistency
`‖‖t i - t j‖ • γ i j + ‖t j - t k‖ • γ j k + ‖t k - t i‖ • γ k i‖`. -/
noncomputable def cycleInconsistency {V : Type*} (t : V → EuclideanSpace ℝ (Fin 3))
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j k : V) : ℝ :=
  ‖‖t i - t j‖ • γ i j + ‖t j - t k‖ • γ j k + ‖t k - t i‖ • γ k i‖

theorem cycleInconsistency_def {V : Type*} (t : V → EuclideanSpace ℝ (Fin 3))
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    cycleInconsistency t γ i j k =
      ‖‖t i - t j‖ • γ i j + ‖t j - t k‖ • γ j k + ‖t k - t i‖ • γ k i‖ := by rfl

/-- Common neighbors `N_{ij} = {k ∈ V | G.Adj i k ∧ G.Adj j k}` closing 3-cycles on `(i, j)`. -/
def commonNeighborsFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : Finset V :=
  Finset.univ.filter (fun k ↦ G.Adj i k ∧ G.Adj j k)

@[simp, grind =]
theorem mem_commonNeighborsFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j k : V) :
    k ∈ commonNeighborsFinset G i j ↔ G.Adj i k ∧ G.Adj j k := by
  simp [commonNeighborsFinset]

/-- Cycle-edge message-passing corruption estimator `s_{ij,t}`. -/
noncomputable def messagePassingScore {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (r : V → V → ℝ)
    (t : V → EuclideanSpace ℝ (Fin 3)) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (i j : V) : ℝ :=
  (∑ k ∈ commonNeighborsFinset G i j,
      Real.exp (-β * (r i k + r j k)) * cycleInconsistency t γ i j k) /
    (∑ k ∈ commonNeighborsFinset G i j, Real.exp (-β * (r i k + r j k)))

theorem messagePassingScore_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (r : V → V → ℝ)
    (t : V → EuclideanSpace ℝ (Fin 3)) (γ : V → V → EuclideanSpace ℝ (Fin 3))
    (i j : V) :
    messagePassingScore G β r t γ i j =
      (∑ k ∈ commonNeighborsFinset G i j,
          Real.exp (-β * (r i k + r j k)) * cycleInconsistency t γ i j k) /
        (∑ k ∈ commonNeighborsFinset G i j, Real.exp (-β * (r i k + r j k))) := by rfl

/-- Closed-form optimal edge scale `max 1 ⟪t u - t v, γ u v⟫_ℝ` subject to `1 ≤ α`. -/
noncomputable def optimalEdgeScale {V : Type*} (t : V → EuclideanSpace ℝ (Fin 3))
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (u v : V) : ℝ :=
  max 1 ⟪t u - t v, γ u v⟫_ℝ

theorem optimalEdgeScale_def {V : Type*} (t : V → EuclideanSpace ℝ (Fin 3))
    (γ : V → V → EuclideanSpace ℝ (Fin 3)) (u v : V) :
    optimalEdgeScale t γ u v = max 1 ⟪t u - t v, γ u v⟫_ℝ := by rfl

/-- State record of the Cycle-Sync iterative solver at step `step`. -/
@[ext]
structure CycleSyncState (V : Type*) where
  /-- Current iteration index. -/
  step : ℕ
  /-- Current symmetric WLS edge weights indexed by unordered vertex pairs. -/
  weights : Sym2 V → ℝ
  /-- Current estimated camera centers in $\mathbb{R}^3$. -/
  locations : V → EuclideanSpace ℝ (Fin 3)
  /-- Current estimated edge distance variables indexed by unordered vertex pairs. -/
  scales : Sym2 V → ℝ

/-- Default Cycle-Sync annealing schedule $\lambda_t = t / (t + 10)$. -/
noncomputable def defaultAnnealingSchedule (t : ℕ) : ℝ :=
  (t : ℝ) / ((t : ℝ) + 10)

theorem defaultAnnealingSchedule_def (t : ℕ) :
    defaultAnnealingSchedule t = (t : ℝ) / ((t : ℝ) + 10) := by rfl

/-- Epipolar normal vector `(R i *ᵥ ηi) × (R j *ᵥ ηj)` in $\mathbb{R}^3$. -/
noncomputable def epipolarNormal {V : Type*}
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : V)
    (ηi ηj : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.cross
    (WithLp.toLp 2 ((R i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp ηi))
    (WithLp.toLp 2 ((R j : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp ηj))

theorem epipolarNormal_def {V : Type*}
    (R : V → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : V)
    (ηi ηj : EuclideanSpace ℝ (Fin 3)) :
    epipolarNormal R i j ηi ηj =
      EuclideanSpace.cross
        (WithLp.toLp 2 ((R i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp ηi))
        (WithLp.toLp 2 ((R j : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp ηj)) := by rfl

/-- Normalized angular corruption $\tilde s_{ij}^* = \frac{1}{\pi} \angle(\gamma, \gamma^*)$. -/
noncomputable def angularCorruption (γ γStar : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  InnerProductGeometry.angle γ γStar / Real.pi

theorem angularCorruption_def (γ γStar : EuclideanSpace ℝ (Fin 3)) :
    angularCorruption γ γStar = InnerProductGeometry.angle γ γStar / Real.pi := by rfl

/-- AAB positive spherical cone $\Omega(\gamma_{jk}, \gamma_{ki}) \subseteq S^2$. -/
def aabConeSet (γjk γki : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {γ | ‖γ‖ = 1 ∧ ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a • γ + b • γjk + c • γki = 0}

@[simp, grind =]
theorem mem_aabConeSet_iff {γ γjk γki : EuclideanSpace ℝ (Fin 3)} :
    γ ∈ aabConeSet γjk γki ↔
      ‖γ‖ = 1 ∧ ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a • γ + b • γjk + c • γki = 0 := by
  rfl

/-- AAB 3-cycle inconsistency
$\tilde d_{ij,k} = \frac{1}{\pi} \inf_{\gamma \in \Omega(\gamma_{jk}, \gamma_{ki})}
\angle(\gamma_{ij}, \gamma)$. -/
noncomputable def aabInconsistency (γij γjk γki : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf ((fun γ ↦ InnerProductGeometry.angle γij γ / Real.pi) '' aabConeSet γjk γki)

theorem aabInconsistency_def (γij γjk γki : EuclideanSpace ℝ (Fin 3)) :
    aabInconsistency γij γjk γki =
      sInf ((fun γ ↦ InnerProductGeometry.angle γij γ / Real.pi) '' aabConeSet γjk γki) := by
  rfl

/-- Stability constant
$C_\alpha = \frac{2(\cos \alpha + \sqrt{5 - 4\cos^2 \alpha})}{\sin^2 \alpha}$. -/
noncomputable def stabilityConst (α : ℝ) : ℝ :=
  2 * (Real.cos α + Real.sqrt (5 - 4 * Real.cos α ^ 2)) / Real.sin α ^ 2

theorem stabilityConst_def (α : ℝ) :
    stabilityConst α =
      2 * (Real.cos α + Real.sqrt (5 - 4 * Real.cos α ^ 2)) / Real.sin α ^ 2 := by
  rfl

/-- Exact-recovery corruption threshold
$1 + \frac{eC}{\mu} - \frac{\sqrt{eC(2\mu + eC)}}{\mu}$ from Theorem 2.1. -/
noncomputable def recoveryThreshold (C μ : ℝ) : ℝ :=
  1 + Real.exp 1 * C / μ - Real.sqrt (Real.exp 1 * C * (2 * μ + Real.exp 1 * C)) / μ

theorem recoveryThreshold_def (C μ : ℝ) :
    recoveryThreshold C μ =
      1 + Real.exp 1 * C / μ - Real.sqrt (Real.exp 1 * C * (2 * μ + Real.exp 1 * C)) / μ := by
  rfl

end Papers.arxiv_2511_02329
