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

public import Papers.arxiv_2603_03082.Approximation
public import Papers.arxiv_2603_03082.EllipsoidalMatrix

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Benchmark Uncertain Systems (`twoMachineDynamics`, `pendulumDynamics`, `rationalDynamics`)

This module formalizes the three additional nonlinear uncertain benchmark systems from Section
VII of Serry, Fitzsimmons, and Liu (`arXiv:2603.03082v1`) in Lean
under standard Lean axioms: the 2D perturbed two-machine power system, the 3D rigid rod with
gravity and saturated torque, and the 2D perturbed rational system, together with safe sets,
admissible barrier costs, and hyper-rectangular one-step reachable-set and injective-embedding
certifications. Origin linearization, polytopic Stein certification, 2-neuron `MLPSpec` neural
Lyapunov certification, and the end-to-end joint intended-domain theorem for `twoMachineDynamics`
build atop this module in `TwoMachineCertification`.

Note on source notation: in `\label{sec:TwoMachine}` (`ArxiV.tex:1789`), the damping term in the
second component of the discretized two-machine power system is printed as $w x_k$, which is a
subscript typo for the angular-velocity damping term $w x_2$ of the Willems /
Vannelli--Vidyasagar two-machine power system, as confirmed by Schur stability of the origin
linearization across $w \in [0.25, 0.75]$ (whereas $w x_1$ gives Jacobian determinant
$1.02 + 0.04 w > 1$). Also, in `\label{sec:Rational}` (`ArxiV.tex:1870`), the ambient space
written as $\mathbb{R}^3$ is a dimension typo for $\mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2603_03082.euclidHyperRectEmbedding`,
  `euclidHyperRectEmbedding_singletonCompact`: Euclidean hyper-interval center-radius embedding and
  its closed-form singleton evaluation.
- `Papers.arxiv_2603_03082.twoMachineDynamics`, `twoMachineDisturbance`, `twoMachineSafeSet`,
  `twoMachineVerifDomain`, `isRobustInvariantSet_twoMachine_origin`,
  `isAdmissibleGamma_twoMachine_max`, `isAdmissibleGamma_twoMachine_superposition`,
  `setMap_twoMachineDynamics_singleton`, `isInjectiveSetEmbedding_twoMachine`: perturbed
  two-machine power system, obstacle-avoidance safe set, admissible barrier costs, and
  hyper-rectangular one-step reachable sets.
- `Papers.arxiv_2603_03082.pendulum_inertia_add_sq_pos`, `pendulumOpenLoop`, `pendulumControl`,
  `pendulumDynamics`, `pendulumDisturbance`, `pendulumSafeSet`,
  `isRobustInvariantSet_pendulum_origin`, `isAdmissibleGamma_pendulum`,
  `setMap_pendulumDynamics_singleton`: 3D rigid rod with gravity and saturated feedback torque,
  inertia denominator guard, safe-set constraints, and compact 3D hyper-rectangle one-step
  reachable sets.
- `Papers.arxiv_2603_03082.one_add_ofLp_one_sq_pos`, `rationalDynamics`,
  `rationalDisturbance`, `isRobustInvariantSet_rational_origin`, `isAdmissibleGamma_rational`,
  `setMap_rationalDynamics_singleton`: 2D perturbed rational system, denominator guard, and exact
  2D hyper-rectangle one-step reachable sets.

## Source correspondence

- `\label{sec:TwoMachine}` (`ArxiV.tex:1782-1814`): `twoMachineDynamics`,
  `twoMachineDisturbance`, `twoMachineG1`, `twoMachineG2`, `twoMachineSafeSet`,
  `twoMachineVerifDomain`, `setMap_twoMachineDynamics_singleton`,
  `isInjectiveSetEmbedding_twoMachine` (with joint certification in `TwoMachineCertification`).
- `\label{sec:Pendulum}` (`ArxiV.tex:1837-1860`): `pendulum_inertia_add_sq_pos`,
  `pendulumOpenLoop`, `pendulumControl`, `pendulumDynamics`, `pendulumDisturbance`, `pendulumG1`,
  `pendulumG2`, `pendulumG3`, `pendulumG4`, `pendulumSafeSet`,
  `setMap_pendulumDynamics_singleton`, `isInjectiveSetEmbedding_pendulum`.
- `\label{sec:Rational}` (`ArxiV.tex:1861-1871`): `one_add_ofLp_one_sq_pos`,
  `rationalDynamics`, `rationalDisturbance`, `isRobustInvariantSet_rational_origin`,
  `isAdmissibleGamma_rational`, `setMap_rationalDynamics_singleton`,
  `isInjectiveSetEmbedding_rational`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Metric Filter TopologicalSpace
open scoped Pointwise Topology

namespace Papers.arxiv_2603_03082

/-! ### Shared Analytical and Hyper-Rectangle Reachable-Set Helpers -/

section SharedHelpers

private lemma continuous_euclidCoord (n : ℕ) (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ)

private lemma setMap_singleCoord_affine_hyperRect
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f)
    {W : NonemptyCompacts ℝ} {wLo wHi : ℝ} (hw : wLo ≤ wHi)
    (hW : (W : Set ℝ) = Set.Icc wLo wHi) (x : EuclideanSpace ℝ (Fin 2))
    (h0 : ∀ w : ℝ, (f (x, w)).ofLp 0 = (f (x, wLo)).ofLp 0)
    (h1 : ∃ c s : ℝ, ∀ w : ℝ, (f (x, w)).ofLp 1 = c + s * w) :
    (setMap f hf W (singletonCompact x) : Set (EuclideanSpace ℝ (Fin 2))) =
      WithLp.ofLp ⁻¹'
        hyperRect
          ![(f (x, wLo)).ofLp 0, min ((f (x, wLo)).ofLp 1) ((f (x, wHi)).ofLp 1)]
          ![(f (x, wLo)).ofLp 0, max ((f (x, wLo)).ofLp 1) ((f (x, wHi)).ofLp 1)] := by
  obtain ⟨c, s, hs⟩ := h1
  ext y
  rw [mem_setMap, Set.mem_preimage, mem_hyperRect_iff_forall]
  constructor
  · rintro ⟨x', hx', w, hwW, rfl⟩
    rw [coe_singletonCompact, Set.mem_singleton_iff] at hx'
    subst hx'; rw [hW, Set.mem_Icc] at hwW
    intro i; fin_cases i
    · simp [h0 w]
    · dsimp; rw [hs w, hs wLo, hs wHi]
      rcases le_total 0 s with hs0 | hs0
      · exact ⟨le_trans (min_le_left _ _) (by nlinarith [hwW.1]),
          le_trans (by nlinarith [hwW.2]) (le_max_right _ _)⟩
      · exact ⟨le_trans (min_le_right _ _) (by nlinarith [hwW.2]),
          le_trans (by nlinarith [hwW.1]) (le_max_left _ _)⟩
  · intro hy
    have hy0 := hy 0; have hy1 := hy 1
    dsimp at hy0 hy1
    have hy0_eq : y.ofLp 0 = (f (x, wLo)).ofLp 0 := le_antisymm hy0.2 hy0.1
    have hcont : Continuous (fun w : ℝ ↦ (f (x, w)).ofLp 1) :=
      (continuous_euclidCoord 2 1).comp (hf.comp (continuous_const.prodMk continuous_id))
    have himg : Set.Icc (min ((f (x, wLo)).ofLp 1) ((f (x, wHi)).ofLp 1))
        (max ((f (x, wLo)).ofLp 1) ((f (x, wHi)).ofLp 1)) ⊆
        (fun w : ℝ ↦ (f (x, w)).ofLp 1) '' Set.Icc wLo wHi := by
      have hconn := (isPreconnected_Icc (a := wLo) (b := wHi)).image
        (fun w : ℝ ↦ (f (x, w)).ofLp 1) hcont.continuousOn
      rcases le_total ((f (x, wLo)).ofLp 1) ((f (x, wHi)).ofLp 1) with h12 | h12
      · rw [min_eq_left h12, max_eq_right h12]
        exact hconn.Icc_subset ⟨wLo, left_mem_Icc.mpr hw, rfl⟩ ⟨wHi, right_mem_Icc.mpr hw, rfl⟩
      · rw [min_eq_right h12, max_eq_left h12]
        exact hconn.Icc_subset ⟨wHi, right_mem_Icc.mpr hw, rfl⟩ ⟨wLo, left_mem_Icc.mpr hw, rfl⟩
    obtain ⟨w, hwIcc, hw_eq⟩ := himg hy1
    refine ⟨x, by simp, w, by rwa [hW], ?_⟩
    ext i; fin_cases i
    · exact (h0 w).trans hy0_eq.symm
    · exact hw_eq

/-- Hyper-interval center-radius embedding on `EuclideanSpace ℝ (Fin n)` via `WithLp.ofLp`. -/
def euclidHyperRectEmbedding {n : ℕ} (K : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) :
    Fin (n + n) → ℝ :=
  hyperRectCenterRadiusEmbedding (K.map WithLp.ofLp (PiLp.continuous_ofLp 2 _))

theorem euclidHyperRectEmbedding_def {n : ℕ} (K : NonemptyCompacts (EuclideanSpace ℝ (Fin n))) :
    euclidHyperRectEmbedding K =
      hyperRectCenterRadiusEmbedding (K.map WithLp.ofLp (PiLp.continuous_ofLp 2 _)) := by rfl

/-- Closed-form evaluation of `euclidHyperRectEmbedding` on `singletonCompact x`:
center `x.ofLp` paired with zero radius `0 : Fin n → ℝ`. -/
@[simp]
theorem euclidHyperRectEmbedding_singletonCompact {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    euclidHyperRectEmbedding (singletonCompact x) = Fin.append x.ofLp (0 : Fin n → ℝ) := by
  rw [euclidHyperRectEmbedding_def]
  have hmap :
      (singletonCompact x).map WithLp.ofLp (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ) =
        hyperRectCompact (le_rfl : x.ofLp ≤ x.ofLp) := by
    ext z; simp [coe_hyperRectCompact, hyperRect_def, coe_singletonCompact]
  rw [hmap]
  ext j
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · rw [hyperRectCenterRadiusEmbedding_castAdd, Fin.append_left]
    simp only [compactBoxLower_hyperRectCompact, compactBoxUpper_hyperRectCompact,
      hyperRectCenter_apply]
    ring
  · rw [hyperRectCenterRadiusEmbedding_natAdd, Fin.append_right]
    simp only [compactBoxLower_hyperRectCompact, compactBoxUpper_hyperRectCompact,
      hyperRectRadius_apply, sub_self, zero_div, Pi.zero_apply]

private lemma isInjectiveSetEmbedding_euclidHyperRect {n : ℕ} {F : Type*} [TopologicalSpace F]
    (f : EuclideanSpace ℝ (Fin n) × F → EuclideanSpace ℝ (Fin n)) (hf : Continuous f)
    (W : NonemptyCompacts F)
    (hbox : ∀ x : EuclideanSpace ℝ (Fin n), ∃ a b : Fin n → ℝ, a ≤ b ∧
      (setMap f hf W (singletonCompact x) : Set (EuclideanSpace ℝ (Fin n))) =
        WithLp.ofLp ⁻¹' hyperRect a b) :
    IsInjectiveSetEmbedding f hf W (euclidHyperRectEmbedding (n := n)) := by
  rw [isInjectiveSetEmbedding_iff]
  have hmap_inj :=
    NonemptyCompacts.map_injective (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ)
      (WithLp.ofLp_injective 2)
  intro K₁ hK₁ K₂ hK₂ hEq
  have hmem_rect : ∀ K ∈ oneStepSetFamily f hf W,
      ∃ a b : Fin n → ℝ, ∃ hab : a ≤ b,
        K.map WithLp.ofLp (PiLp.continuous_ofLp 2 _) = hyperRectCompact hab := by
    intro K hK
    rcases mem_oneStepSetFamily.mp hK with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine ⟨x.ofLp, x.ofLp, le_rfl, ?_⟩
      ext z; simp [coe_hyperRectCompact, hyperRect_def, coe_singletonCompact]
    · obtain ⟨a, b, hab, hset⟩ := hbox x
      refine ⟨a, b, hab, SetLike.ext' ?_⟩
      rw [NonemptyCompacts.coe_map, coe_hyperRectCompact, hset,
        Set.image_preimage_eq _ (WithLp.ofLp_surjective 2)]
  obtain ⟨a₁, b₁, hab₁, hrect₁⟩ := hmem_rect K₁ hK₁
  obtain ⟨a₂, b₂, hab₂, hrect₂⟩ := hmem_rect K₂ hK₂
  exact hmap_inj (injOn_hyperRectCenterRadiusEmbedding ⟨a₁, b₁, hab₁, hrect₁⟩
    ⟨a₂, b₂, hab₂, hrect₂⟩ hEq)

end SharedHelpers

/-! ### Perturbed Two-Machine Power System -/

section TwoMachineSystem

/-- Discretized perturbed two-machine power system dynamics with
sampling time $\Delta_t = 0.2 = 1/5$ and angular-velocity damping term $w x_2$. -/
def twoMachineDynamics (xw : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    xw.1.ofLp 0 + (1 / 5 : ℝ) * xw.1.ofLp 1,
    xw.1.ofLp 1 - (1 / 5 : ℝ) *
      (xw.2 * xw.1.ofLp 1 + Real.sin (xw.1.ofLp 0 + Real.pi / 3) - Real.sin (Real.pi / 3))]

theorem twoMachineDynamics_def :
    twoMachineDynamics = fun xw : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      WithLp.toLp 2 ![
        xw.1.ofLp 0 + (1 / 5 : ℝ) * xw.1.ofLp 1,
        xw.1.ofLp 1 - (1 / 5 : ℝ) *
          (xw.2 * xw.1.ofLp 1 + Real.sin (xw.1.ofLp 0 + Real.pi / 3) - Real.sin (Real.pi / 3))] :=
  by rfl

@[simp]
theorem twoMachineDynamics_ofLp_zero (x : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    (twoMachineDynamics (x, w)).ofLp 0 = x.ofLp 0 + (1 / 5 : ℝ) * x.ofLp 1 := by rfl

@[simp]
theorem twoMachineDynamics_ofLp_one (x : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    (twoMachineDynamics (x, w)).ofLp 1 =
      x.ofLp 1 - (1 / 5 : ℝ) *
        (w * x.ofLp 1 + Real.sin (x.ofLp 0 + Real.pi / 3) - Real.sin (Real.pi / 3)) := by rfl

theorem twoMachineDynamics_zero_left (w : ℝ) : twoMachineDynamics (0, w) = 0 := by
  ext i; fin_cases i <;> simp

@[continuity, fun_prop]
theorem continuous_twoMachineDynamics : Continuous twoMachineDynamics := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1.ofLp 0) :=
    (continuous_euclidCoord 2 0).comp continuous_fst
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1.ofLp 1) :=
    (continuous_euclidCoord 2 1).comp continuous_fst
  fin_cases i <;> dsimp [twoMachineDynamics] <;> fun_prop

/-- Disturbance interval $W = [1/4, 3/4]$ for `twoMachineDynamics`. -/
def twoMachineDisturbance : Set ℝ := Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ)

theorem twoMachineDisturbance_def :
    twoMachineDisturbance = Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ) := by rfl

@[simp, grind =]
theorem mem_twoMachineDisturbance {w : ℝ} :
    w ∈ twoMachineDisturbance ↔ (1 / 4 : ℝ) ≤ w ∧ w ≤ (3 / 4 : ℝ) := by exact Iff.rfl

/-- Compact disturbance set $[1/4, 3/4]$ packaged in `NonemptyCompacts ℝ`. -/
def twoMachineDisturbanceCompact : NonemptyCompacts ℝ where
  carrier := twoMachineDisturbance
  isCompact' := isCompact_Icc
  nonempty' := Set.nonempty_Icc.mpr (by norm_num)

@[simp]
theorem coe_twoMachineDisturbanceCompact :
    ((twoMachineDisturbanceCompact : NonemptyCompacts ℝ) : Set ℝ) = twoMachineDisturbance := by
  rfl

/-- First obstacle constraint function $g_1(x) = 1 + 1/16 - ((x_1 + 1/2)^2 + (x_2 - 1/2)^2)$. -/
def twoMachineG1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + 1 / 16 - ((x.ofLp 0 + 1 / 2) ^ 2 + (x.ofLp 1 - 1 / 2) ^ 2)

theorem twoMachineG1_def :
    twoMachineG1 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      1 + 1 / 16 - ((x.ofLp 0 + 1 / 2) ^ 2 + (x.ofLp 1 - 1 / 2) ^ 2) := by rfl

@[simp]
theorem twoMachineG1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    twoMachineG1 x = 1 + 1 / 16 - ((x.ofLp 0 + 1 / 2) ^ 2 + (x.ofLp 1 - 1 / 2) ^ 2) := by rfl

@[continuity, fun_prop]
theorem continuous_twoMachineG1 : Continuous twoMachineG1 := by
  have hc0 := continuous_euclidCoord 2 0; have hc1 := continuous_euclidCoord 2 1
  rw [twoMachineG1_def]; fun_prop

/-- Second obstacle constraint function $g_2(x) = 1 + 1/16 - (x_1^2 + (x_2 + 1/2)^2)$. -/
def twoMachineG2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + 1 / 16 - ((x.ofLp 0) ^ 2 + (x.ofLp 1 + 1 / 2) ^ 2)

theorem twoMachineG2_def :
    twoMachineG2 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      1 + 1 / 16 - ((x.ofLp 0) ^ 2 + (x.ofLp 1 + 1 / 2) ^ 2) := by rfl

@[simp]
theorem twoMachineG2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    twoMachineG2 x = 1 + 1 / 16 - ((x.ofLp 0) ^ 2 + (x.ofLp 1 + 1 / 2) ^ 2) := by rfl

@[continuity, fun_prop]
theorem continuous_twoMachineG2 : Continuous twoMachineG2 := by
  have hc0 := continuous_euclidCoord 2 0; have hc1 := continuous_euclidCoord 2 1
  rw [twoMachineG2_def]; fun_prop

/-- Pair of obstacle constraint functions `![twoMachineG1, twoMachineG2]`. -/
def twoMachineConstraintVec : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![twoMachineG1, twoMachineG2]

theorem twoMachineConstraintVec_def :
    twoMachineConstraintVec = ![twoMachineG1, twoMachineG2] := by rfl

/-- Open safe set $\mathcal{X} = \mathcal{X}_1 \cap \mathcal{X}_2$ for `twoMachineDynamics`. -/
def twoMachineSafeSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  strictSublevelSafeSet (maxConstraintFn twoMachineConstraintVec)

theorem twoMachineSafeSet_def :
    twoMachineSafeSet = strictSublevelSafeSet (maxConstraintFn twoMachineConstraintVec) := by rfl

theorem twoMachineSafeSet_eq_inter :
    twoMachineSafeSet =
      strictSublevelSafeSet twoMachineG1 ∩ strictSublevelSafeSet twoMachineG2 := by
  rw [twoMachineSafeSet_def, strictSublevelSafeSet_maxConstraintFn]
  ext x; simp [twoMachineConstraintVec_def]

theorem isOpen_twoMachineSafeSet : IsOpen twoMachineSafeSet := by
  rw [twoMachineSafeSet_eq_inter]
  exact (isOpen_strictSublevelSafeSet continuous_twoMachineG1).inter
    (isOpen_strictSublevelSafeSet continuous_twoMachineG2)

theorem zero_mem_twoMachineSafeSet : (0 : EuclideanSpace ℝ (Fin 2)) ∈ twoMachineSafeSet := by
  rw [twoMachineSafeSet_eq_inter]
  simp only [Set.mem_inter_iff, mem_strictSublevelSafeSet, twoMachineG1_apply,
    twoMachineG2_apply, PiLp.zero_apply]
  norm_num

/-- Verification domain $\mathbb{X}_v = [-0.7, 0.7]^2$ from Table 1 (`ArxiV.tex:1761`). -/
def twoMachineVerifDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  euclidHyperRect (fun _ : Fin 2 ↦ (7 / 10 : ℝ))

theorem twoMachineVerifDomain_def :
    twoMachineVerifDomain = euclidHyperRect (fun _ : Fin 2 ↦ (7 / 10 : ℝ)) := by rfl

@[simp, grind =]
theorem mem_twoMachineVerifDomain {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ twoMachineVerifDomain ↔ ∀ i : Fin 2, -(7 / 10 : ℝ) ≤ x.ofLp i ∧ x.ofLp i ≤ 7 / 10 := by
  rw [twoMachineVerifDomain_def, mem_euclidHyperRect]

/-- `{0}` is a robust invariant set for `twoMachineDynamics` inside `twoMachineSafeSet`. -/
theorem isRobustInvariantSet_twoMachine_origin :
    IsRobustInvariantSet twoMachineDynamics twoMachineDisturbance twoMachineSafeSet
      (singletonCompact (0 : EuclideanSpace ℝ (Fin 2))) := by
  rw [isRobustInvariantSet_def]
  refine ⟨fun x hx ↦ ?_, fun x hx w _ ↦ ?_⟩
  · rw [coe_singletonCompact, Set.mem_singleton_iff] at hx; subst hx
    exact zero_mem_twoMachineSafeSet
  · rw [coe_singletonCompact, Set.mem_singleton_iff] at hx ⊢; subst hx
    exact twoMachineDynamics_zero_left w

/-- Admissibility of the max-constraint barrier `sublevelGamma (maxConstraintFn ...)` on
`twoMachineSafeSet`. -/
theorem isAdmissibleGamma_twoMachine_max {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    IsAdmissibleGamma twoMachineSafeSet
      (sublevelGamma (maxConstraintFn twoMachineConstraintVec) γ₀) := by
  rw [twoMachineSafeSet_def]
  exact isAdmissibleGamma_sublevelGamma
    (continuous_maxConstraintFn fun i ↦ by
      fin_cases i <;> rw [twoMachineConstraintVec_def] <;> dsimp <;> fun_prop) hγ₀

/-- Admissibility of the superposition barrier `superpositionGamma twoMachineConstraintVec γ₀` on
`twoMachineSafeSet`. -/
theorem isAdmissibleGamma_twoMachine_superposition {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    IsAdmissibleGamma twoMachineSafeSet (superpositionGamma twoMachineConstraintVec γ₀) := by
  rw [twoMachineSafeSet_def, strictSublevelSafeSet_maxConstraintFn]
  exact isAdmissibleGamma_superpositionGamma
    (fun i ↦ by fin_cases i <;> rw [twoMachineConstraintVec_def] <;> dsimp <;> fun_prop) hγ₀

/-- Componentwise lower endpoint of `F({x})` for `twoMachineDynamics`. -/
def twoMachineBoxLower (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![x.ofLp 0 + (1 / 5 : ℝ) * x.ofLp 1,
    min ((twoMachineDynamics (x, 1 / 4)).ofLp 1) ((twoMachineDynamics (x, 3 / 4)).ofLp 1)]

theorem twoMachineBoxLower_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoMachineBoxLower x = ![x.ofLp 0 + (1 / 5 : ℝ) * x.ofLp 1,
      min ((twoMachineDynamics (x, 1 / 4)).ofLp 1) ((twoMachineDynamics (x, 3 / 4)).ofLp 1)] := by
  rfl

/-- Componentwise upper endpoint of `F({x})` for `twoMachineDynamics`. -/
def twoMachineBoxUpper (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![x.ofLp 0 + (1 / 5 : ℝ) * x.ofLp 1,
    max ((twoMachineDynamics (x, 1 / 4)).ofLp 1) ((twoMachineDynamics (x, 3 / 4)).ofLp 1)]

theorem twoMachineBoxUpper_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoMachineBoxUpper x = ![x.ofLp 0 + (1 / 5 : ℝ) * x.ofLp 1,
      max ((twoMachineDynamics (x, 1 / 4)).ofLp 1) ((twoMachineDynamics (x, 3 / 4)).ofLp 1)] := by
  rfl

theorem twoMachineBoxLower_le_twoMachineBoxUpper (x : EuclideanSpace ℝ (Fin 2)) :
    twoMachineBoxLower x ≤ twoMachineBoxUpper x := by
  intro i; fin_cases i <;> [exact le_rfl; exact min_le_max]

/-- Exact hyper-rectangle representation of the one-step reachable set `F({x})` for
`twoMachineDynamics`. -/
theorem setMap_twoMachineDynamics_singleton (x : EuclideanSpace ℝ (Fin 2)) :
    (setMap twoMachineDynamics continuous_twoMachineDynamics twoMachineDisturbanceCompact
      (singletonCompact x) : Set (EuclideanSpace ℝ (Fin 2))) =
      WithLp.ofLp ⁻¹' hyperRect (twoMachineBoxLower x) (twoMachineBoxUpper x) := by
  rw [twoMachineBoxLower_def, twoMachineBoxUpper_def]
  exact setMap_singleCoord_affine_hyperRect continuous_twoMachineDynamics
    (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) coe_twoMachineDisturbanceCompact x (fun _ ↦ rfl)
    ⟨x.ofLp 1 - (1 / 5 : ℝ) * (Real.sin (x.ofLp 0 + Real.pi / 3) - Real.sin (Real.pi / 3)),
      -(1 / 5 : ℝ) * x.ofLp 1, fun w ↦ by simp only [twoMachineDynamics_ofLp_one]; ring⟩

/-- Injectivity of `euclidHyperRectEmbedding` on `oneStepSetFamily` for `twoMachineDynamics`. -/
theorem isInjectiveSetEmbedding_twoMachine :
    IsInjectiveSetEmbedding twoMachineDynamics continuous_twoMachineDynamics
      twoMachineDisturbanceCompact (euclidHyperRectEmbedding (n := 2)) :=
  isInjectiveSetEmbedding_euclidHyperRect twoMachineDynamics continuous_twoMachineDynamics
    twoMachineDisturbanceCompact fun x ↦ ⟨twoMachineBoxLower x, twoMachineBoxUpper x,
      twoMachineBoxLower_le_twoMachineBoxUpper x, setMap_twoMachineDynamics_singleton x⟩

end TwoMachineSystem

/-! ### Rigid Rod with Gravity and Saturated Torque -/

section RigidRodPendulum

/-- Denominator positivity guard $I + m w^2 = 1/12 + w^2 > 0$ for the rigid-rod inertia. -/
theorem pendulum_inertia_add_sq_pos (w : ℝ) : 0 < (1 / 12 : ℝ) + w ^ 2 := by positivity

/-- Open-loop discrete-time rigid-rod dynamics (`\label{sec:Pendulum}`, `ArxiV.tex:1842-1848`)
with $m = 1$, $l = 1$, $I = 1/12$, $\Delta_t = 0.2$, and $g = 9.81$. -/
def pendulumOpenLoop (x : EuclideanSpace ℝ (Fin 3)) (u w : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    x.ofLp 0 + (1 / 5 : ℝ) * x.ofLp 1,
    x.ofLp 1 + (1 / 5 : ℝ) * ((1 / ((1 / 12 : ℝ) + w ^ 2)) *
      (x.ofLp 2 - (981 / 100 : ℝ) * w * Real.sin (x.ofLp 0))),
    x.ofLp 2 + (1 / 5 : ℝ) * u]

theorem pendulumOpenLoop_def (x : EuclideanSpace ℝ (Fin 3)) (u w : ℝ) :
    pendulumOpenLoop x u w = WithLp.toLp 2 ![
      x.ofLp 0 + (1 / 5 : ℝ) * x.ofLp 1,
      x.ofLp 1 + (1 / 5 : ℝ) * ((1 / ((1 / 12 : ℝ) + w ^ 2)) *
        (x.ofLp 2 - (981 / 100 : ℝ) * w * Real.sin (x.ofLp 0))),
      x.ofLp 2 + (1 / 5 : ℝ) * u] := by rfl

/-- Linear state-feedback law $\tilde{u}(x) = K x$. -/
def pendulumControl (K : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, K i * x.ofLp i

theorem pendulumControl_def (K : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    pendulumControl K x = ∑ i : Fin 3, K i * x.ofLp i := by rfl

@[simp]
theorem pendulumControl_zero (K : Fin 3 → ℝ) :
    pendulumControl K (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
  simp [pendulumControl_def]

@[continuity, fun_prop]
theorem continuous_pendulumControl (K : Fin 3 → ℝ) : Continuous (pendulumControl K) := by
  have hc : ∀ i : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp i) :=
    continuous_euclidCoord 3
  rw [show pendulumControl K =
      fun x ↦ K 0 * x.ofLp 0 + K 1 * x.ofLp 1 + K 2 * x.ofLp 2 by
    ext x; rw [pendulumControl_def, Fin.sum_univ_three, add_assoc]]
  fun_prop

/-- Closed-loop discrete-time rigid-rod dynamics $f(x, w) = \tilde{f}(x, K x, w)$. -/
def pendulumDynamics (K : Fin 3 → ℝ) (xw : EuclideanSpace ℝ (Fin 3) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  pendulumOpenLoop xw.1 (pendulumControl K xw.1) xw.2

theorem pendulumDynamics_def (K : Fin 3 → ℝ) (xw : EuclideanSpace ℝ (Fin 3) × ℝ) :
    pendulumDynamics K xw = pendulumOpenLoop xw.1 (pendulumControl K xw.1) xw.2 := by rfl

@[simp]
theorem pendulumDynamics_ofLp_zero (K : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (w : ℝ) :
    (pendulumDynamics K (x, w)).ofLp 0 = x.ofLp 0 + (1 / 5 : ℝ) * x.ofLp 1 := by rfl

@[simp]
theorem pendulumDynamics_ofLp_one (K : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (w : ℝ) :
    (pendulumDynamics K (x, w)).ofLp 1 = x.ofLp 1 + (1 / 5 : ℝ) *
      ((1 / ((1 / 12 : ℝ) + w ^ 2)) * (x.ofLp 2 - (981 / 100 : ℝ) * w * Real.sin (x.ofLp 0))) := by
  rfl

@[simp]
theorem pendulumDynamics_ofLp_two (K : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (w : ℝ) :
    (pendulumDynamics K (x, w)).ofLp 2 = x.ofLp 2 + (1 / 5 : ℝ) * pendulumControl K x := by rfl

theorem pendulumDynamics_zero_left (K : Fin 3 → ℝ) (w : ℝ) :
    pendulumDynamics K (0, w) = 0 := by ext i; fin_cases i <;> simp

@[continuity, fun_prop]
theorem continuous_pendulumDynamics (K : Fin 3 → ℝ) : Continuous (pendulumDynamics K) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1.ofLp 0) :=
    (continuous_euclidCoord 3 0).comp continuous_fst
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1.ofLp 1) :=
    (continuous_euclidCoord 3 1).comp continuous_fst
  have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1.ofLp 2) :=
    (continuous_euclidCoord 3 2).comp continuous_fst
  have hctrl : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ pendulumControl K p.1) :=
    (continuous_pendulumControl K).comp continuous_fst
  fin_cases i
  · dsimp [pendulumDynamics, pendulumOpenLoop]; fun_prop
  · dsimp [pendulumDynamics, pendulumOpenLoop]
    refine hc1.add (continuous_const.mul ((continuous_const.div
      (continuous_const.add (continuous_snd.pow 2))
      fun p ↦ (pendulum_inertia_add_sq_pos p.2).ne').mul
      (hc2.sub ((continuous_const.mul continuous_snd).mul (Real.continuous_sin.comp hc0)))))
  · dsimp [pendulumDynamics, pendulumOpenLoop]; fun_prop

/-- Disturbance interval $W = [0.46, 0.54]$ for `pendulumDynamics`. -/
def pendulumDisturbance : Set ℝ := Set.Icc (46 / 100 : ℝ) (54 / 100 : ℝ)

theorem pendulumDisturbance_def : pendulumDisturbance = Set.Icc (46 / 100 : ℝ) (54 / 100 : ℝ) :=
  by rfl

@[simp, grind =]
theorem mem_pendulumDisturbance {w : ℝ} :
    w ∈ pendulumDisturbance ↔ (46 / 100 : ℝ) ≤ w ∧ w ≤ (54 / 100 : ℝ) := by exact Iff.rfl

/-- Compact disturbance set $[0.46, 0.54]$ packaged in `NonemptyCompacts ℝ`. -/
def pendulumDisturbanceCompact : NonemptyCompacts ℝ where
  carrier := pendulumDisturbance
  isCompact' := isCompact_Icc
  nonempty' := Set.nonempty_Icc.mpr (by norm_num)

@[simp]
theorem coe_pendulumDisturbanceCompact :
    ((pendulumDisturbanceCompact : NonemptyCompacts ℝ) : Set ℝ) = pendulumDisturbance := by rfl

/-- Angle constraint $g_1(x) = x_1^2 / (\pi / 4)^2$. -/
def pendulumG1 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (x.ofLp 0) ^ 2 / (Real.pi / 4) ^ 2

@[simp] theorem pendulumG1_apply (x : EuclideanSpace ℝ (Fin 3)) :
    pendulumG1 x = (x.ofLp 0) ^ 2 / (Real.pi / 4) ^ 2 := by rfl

@[continuity, fun_prop] theorem continuous_pendulumG1 : Continuous pendulumG1 := by
  have hc0 := continuous_euclidCoord 3 0
  rw [show pendulumG1 = fun x ↦ (x.ofLp 0) ^ 2 / (Real.pi / 4) ^ 2 from funext pendulumG1_apply]
  fun_prop

/-- Angular-velocity constraint $g_2(x) = x_2^2$. -/
def pendulumG2 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (x.ofLp 1) ^ 2

@[simp] theorem pendulumG2_apply (x : EuclideanSpace ℝ (Fin 3)) :
    pendulumG2 x = (x.ofLp 1) ^ 2 := by rfl

@[continuity, fun_prop] theorem continuous_pendulumG2 : Continuous pendulumG2 :=
  (continuous_euclidCoord 3 1).pow 2

/-- Torque constraint $g_3(x) = x_3^2$. -/
def pendulumG3 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (x.ofLp 2) ^ 2

@[simp] theorem pendulumG3_apply (x : EuclideanSpace ℝ (Fin 3)) :
    pendulumG3 x = (x.ofLp 2) ^ 2 := by rfl

@[continuity, fun_prop] theorem continuous_pendulumG3 : Continuous pendulumG3 :=
  (continuous_euclidCoord 3 2).pow 2

/-- Torque-rate saturation constraint $g_4(x) = (K x)^2 / 5^2$. -/
def pendulumG4 (K : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (pendulumControl K x) ^ 2 / 5 ^ 2

@[simp] theorem pendulumG4_apply (K : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    pendulumG4 K x = (pendulumControl K x) ^ 2 / 5 ^ 2 := by rfl

@[continuity, fun_prop] theorem continuous_pendulumG4 (K : Fin 3 → ℝ) :
    Continuous (pendulumG4 K) := ((continuous_pendulumControl K).pow 2).div_const (5 ^ 2)

/-- Four state and input constraint functions `![pendulumG1, pendulumG2, pendulumG3, pendulumG4 K]`.
-/
def pendulumConstraintVec (K : Fin 3 → ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3) → ℝ :=
  ![pendulumG1, pendulumG2, pendulumG3, pendulumG4 K]

theorem pendulumConstraintVec_def (K : Fin 3 → ℝ) :
    pendulumConstraintVec K = ![pendulumG1, pendulumG2, pendulumG3, pendulumG4 K] := by rfl

/-- Open safe set $\mathcal{X} = \bigcap_{i=1}^4 \{x \mid g_i(x) < 1\}$ for `pendulumDynamics`. -/
def pendulumSafeSet (K : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  strictSublevelSafeSet (maxConstraintFn (pendulumConstraintVec K))

theorem pendulumSafeSet_def (K : Fin 3 → ℝ) :
    pendulumSafeSet K = strictSublevelSafeSet (maxConstraintFn (pendulumConstraintVec K)) := by rfl

/-- Explicit box-and-input characterization of `pendulumSafeSet K`. -/
theorem mem_pendulumSafeSet (K : Fin 3 → ℝ) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ pendulumSafeSet K ↔
      |x.ofLp 0| < Real.pi / 4 ∧ |x.ofLp 1| < 1 ∧ |x.ofLp 2| < 1 ∧ |pendulumControl K x| < 5 := by
  have hpi : 0 < Real.pi / 4 := by positivity
  have hdiv : ∀ {u b : ℝ}, 0 < b → (u ^ 2 / b ^ 2 < 1 ↔ |u| < b) := fun hb ↦ by
    rw [div_lt_one (sq_pos_of_pos hb), sq_lt_sq, abs_of_pos hb]
  have h1 : ∀ {u : ℝ}, u ^ 2 < 1 ↔ |u| < 1 := fun {u} ↦ by
    simpa only [one_pow, div_one] using hdiv zero_lt_one (u := u)
  rw [pendulumSafeSet_def, strictSublevelSafeSet_maxConstraintFn]
  simp only [Set.mem_iInter, mem_strictSublevelSafeSet, Fin.forall_fin_succ, Fin.isValue,
    pendulumConstraintVec_def, Matrix.cons_val_zero, Matrix.cons_val_succ, pendulumG1_apply,
    pendulumG2_apply, pendulumG3_apply, pendulumG4_apply, IsEmpty.forall_iff, and_true]
  rw [hdiv hpi, h1, h1, hdiv (by norm_num : (0 : ℝ) < 5)]

theorem isOpen_pendulumSafeSet (K : Fin 3 → ℝ) : IsOpen (pendulumSafeSet K) := by
  rw [pendulumSafeSet_def]
  exact isOpen_strictSublevelSafeSet (continuous_maxConstraintFn fun i ↦ by
    fin_cases i <;> rw [pendulumConstraintVec_def] <;> dsimp <;> fun_prop)

theorem zero_mem_pendulumSafeSet (K : Fin 3 → ℝ) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ pendulumSafeSet K := by
  rw [mem_pendulumSafeSet]; simp [Real.pi_pos]

/-- Verification domain $[-\pi/4, \pi/4] \times [-1, 1]^2$ from Table 1 (`ArxiV.tex:1768`). -/
def pendulumVerifDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  euclidHyperRect ![Real.pi / 4, 1, 1]

theorem pendulumVerifDomain_def :
    pendulumVerifDomain = euclidHyperRect ![Real.pi / 4, 1, 1] := by rfl

@[simp, grind =]
theorem mem_pendulumVerifDomain {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ pendulumVerifDomain ↔
      ∀ i : Fin 3, -(![Real.pi / 4, 1, 1] i) ≤ x.ofLp i ∧ x.ofLp i ≤ ![Real.pi / 4, 1, 1] i := by
  rw [pendulumVerifDomain_def, mem_euclidHyperRect]

/-- `{0}` is a robust invariant set for `pendulumDynamics K` inside `pendulumSafeSet K`. -/
theorem isRobustInvariantSet_pendulum_origin (K : Fin 3 → ℝ) :
    IsRobustInvariantSet (pendulumDynamics K) pendulumDisturbance (pendulumSafeSet K)
      (singletonCompact (0 : EuclideanSpace ℝ (Fin 3))) := by
  rw [isRobustInvariantSet_def]
  refine ⟨fun x hx ↦ ?_, fun x hx w _ ↦ ?_⟩
  · rw [coe_singletonCompact, Set.mem_singleton_iff] at hx; subst hx
    exact zero_mem_pendulumSafeSet K
  · rw [coe_singletonCompact, Set.mem_singleton_iff] at hx ⊢; subst hx
    exact pendulumDynamics_zero_left K w

/-- Admissibility of the max-constraint barrier on `pendulumSafeSet K`. -/
theorem isAdmissibleGamma_pendulum (K : Fin 3 → ℝ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    IsAdmissibleGamma (pendulumSafeSet K)
      (sublevelGamma (maxConstraintFn (pendulumConstraintVec K)) γ₀) := by
  rw [pendulumSafeSet_def]
  exact isAdmissibleGamma_sublevelGamma (continuous_maxConstraintFn fun i ↦ by
    fin_cases i <;> rw [pendulumConstraintVec_def] <;> dsimp <;> fun_prop) hγ₀

/-- Admissibility of the superposition barrier on `pendulumSafeSet K`. -/
theorem isAdmissibleGamma_pendulum_superposition (K : Fin 3 → ℝ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    IsAdmissibleGamma (pendulumSafeSet K) (superpositionGamma (pendulumConstraintVec K) γ₀) := by
  rw [pendulumSafeSet_def, strictSublevelSafeSet_maxConstraintFn]
  exact isAdmissibleGamma_superpositionGamma
    (fun i ↦ by fin_cases i <;> rw [pendulumConstraintVec_def] <;> dsimp <;> fun_prop) hγ₀

/-- Every one-step reachable set `F({x})` of `pendulumDynamics K` over `[46/100, 54/100]` is a
compact 3D hyper-rectangle (`WithLp.ofLp ⁻¹' hyperRect a b` with `a ≤ b`). -/
theorem setMap_pendulumDynamics_singleton (K : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ a b : Fin 3 → ℝ, a ≤ b ∧
      (setMap (pendulumDynamics K) (continuous_pendulumDynamics K) pendulumDisturbanceCompact
        (singletonCompact x) : Set (EuclideanSpace ℝ (Fin 3))) =
        WithLp.ofLp ⁻¹' hyperRect a b := by
  let φ : ℝ → ℝ := fun w ↦ (pendulumDynamics K (x, w)).ofLp 1
  have hφ_cont : Continuous φ := (continuous_euclidCoord 3 1).comp
    ((continuous_pendulumDynamics K).comp (continuous_const.prodMk continuous_id))
  have hI_ne : (Set.Icc (46 / 100 : ℝ) (54 / 100)).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  obtain ⟨wMin, hwMin, hmin⟩ := isCompact_Icc.exists_isMinOn hI_ne hφ_cont.continuousOn
  obtain ⟨wMax, hwMax, hmax⟩ := isCompact_Icc.exists_isMaxOn hI_ne hφ_cont.continuousOn
  let a : Fin 3 → ℝ :=
    ![x.ofLp 0 + (1 / 5 : ℝ) * x.ofLp 1, φ wMin, x.ofLp 2 + (1 / 5 : ℝ) * pendulumControl K x]
  let b : Fin 3 → ℝ :=
    ![x.ofLp 0 + (1 / 5 : ℝ) * x.ofLp 1, φ wMax, x.ofLp 2 + (1 / 5 : ℝ) * pendulumControl K x]
  refine ⟨a, b, fun i ↦ by fin_cases i <;> [exact le_rfl; exact hmin hwMax; exact le_rfl], ?_⟩
  ext y
  rw [mem_setMap, Set.mem_preimage, mem_hyperRect_iff_forall]
  constructor
  · rintro ⟨x', hx', w, hwW, rfl⟩
    rw [coe_singletonCompact, Set.mem_singleton_iff] at hx'
    subst hx'; rw [coe_pendulumDisturbanceCompact, pendulumDisturbance_def] at hwW
    intro i; fin_cases i <;> [simp [a, b]; exact ⟨hmin hwW, hmax hwW⟩; simp [a, b]]
  · intro hy
    have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2
    dsimp [a, b] at hy0 hy1 hy2
    have himg : Set.Icc (φ wMin) (φ wMax) ⊆ φ '' Set.Icc (46 / 100 : ℝ) (54 / 100) :=
      (isPreconnected_Icc.image φ hφ_cont.continuousOn).Icc_subset
        ⟨wMin, hwMin, rfl⟩ ⟨wMax, hwMax, rfl⟩
    obtain ⟨w, hwW, hw_eq⟩ := himg hy1
    refine ⟨x, by simp, w, by rwa [coe_pendulumDisturbanceCompact, pendulumDisturbance_def], ?_⟩
    ext i; fin_cases i <;>
      [exact (le_antisymm hy0.2 hy0.1).symm; exact hw_eq; exact (le_antisymm hy2.2 hy2.1).symm]

/-- Injectivity of `euclidHyperRectEmbedding` on `oneStepSetFamily` for `pendulumDynamics K`. -/
theorem isInjectiveSetEmbedding_pendulum (K : Fin 3 → ℝ) :
    IsInjectiveSetEmbedding (pendulumDynamics K) (continuous_pendulumDynamics K)
      pendulumDisturbanceCompact (euclidHyperRectEmbedding (n := 3)) :=
  isInjectiveSetEmbedding_euclidHyperRect (pendulumDynamics K) (continuous_pendulumDynamics K)
    pendulumDisturbanceCompact (setMap_pendulumDynamics_singleton K)

end RigidRodPendulum

/-! ### Perturbed Rational System -/

section PerturbedRationalSystem

/-- Denominator positivity guard $1 + x_2^2 > 0$ for `rationalDynamics`. -/
theorem one_add_ofLp_one_sq_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < 1 + (x.ofLp 1) ^ 2 := by
  positivity

/-- Discrete-time perturbed rational dynamics (`\label{sec:Rational}`, `ArxiV.tex:1864-1869`)
with sampling time $\Delta_t = 0.01 = 1/100$. -/
def rationalDynamics (xw : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    xw.1.ofLp 0 - (1 / 100 : ℝ) * ((xw.1.ofLp 0 + (xw.1.ofLp 1) ^ 3) / (1 + (xw.1.ofLp 1) ^ 2)),
    xw.1.ofLp 1 + (1 / 100 : ℝ) *
      (((xw.1.ofLp 0) ^ 3 - ((1 / 4 : ℝ) + xw.2) * xw.1.ofLp 1) / (1 + (xw.1.ofLp 1) ^ 2))]

theorem rationalDynamics_def :
    rationalDynamics = fun xw : EuclideanSpace ℝ (Fin 2) × ℝ ↦ WithLp.toLp 2 ![
      xw.1.ofLp 0 - (1 / 100 : ℝ) * ((xw.1.ofLp 0 + (xw.1.ofLp 1) ^ 3) / (1 + (xw.1.ofLp 1) ^ 2)),
      xw.1.ofLp 1 + (1 / 100 : ℝ) *
        (((xw.1.ofLp 0) ^ 3 - ((1 / 4 : ℝ) + xw.2) * xw.1.ofLp 1) / (1 + (xw.1.ofLp 1) ^ 2))] :=
  by rfl

@[simp]
theorem rationalDynamics_ofLp_zero (x : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    (rationalDynamics (x, w)).ofLp 0 =
      x.ofLp 0 - (1 / 100 : ℝ) * ((x.ofLp 0 + (x.ofLp 1) ^ 3) / (1 + (x.ofLp 1) ^ 2)) := by rfl

@[simp]
theorem rationalDynamics_ofLp_one (x : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    (rationalDynamics (x, w)).ofLp 1 = x.ofLp 1 + (1 / 100 : ℝ) *
      (((x.ofLp 0) ^ 3 - ((1 / 4 : ℝ) + w) * x.ofLp 1) / (1 + (x.ofLp 1) ^ 2)) := by rfl

theorem rationalDynamics_zero_left (w : ℝ) : rationalDynamics (0, w) = 0 := by
  ext i; fin_cases i <;> simp

@[continuity, fun_prop]
theorem continuous_rationalDynamics : Continuous rationalDynamics := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1.ofLp 0) :=
    (continuous_euclidCoord 2 0).comp continuous_fst
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1.ofLp 1) :=
    (continuous_euclidCoord 2 1).comp continuous_fst
  have hden : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ 1 + (p.1.ofLp 1) ^ 2) :=
    continuous_const.add (hc1.pow 2)
  have hne : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, 1 + (p.1.ofLp 1) ^ 2 ≠ 0 :=
    fun p ↦ (one_add_ofLp_one_sq_pos p.1).ne'
  fin_cases i <;> dsimp [rationalDynamics]
  · exact hc0.sub (continuous_const.mul ((hc0.add (hc1.pow 3)).div hden hne))
  · exact hc1.add (continuous_const.mul
      (((hc0.pow 3).sub ((continuous_const.add continuous_snd).mul hc1)).div hden hne))

/-- Disturbance interval $W = [-0.15, 0.15]$ for `rationalDynamics`. -/
def rationalDisturbance : Set ℝ := Set.Icc (-15 / 100 : ℝ) (15 / 100 : ℝ)

theorem rationalDisturbance_def : rationalDisturbance = Set.Icc (-15 / 100 : ℝ) (15 / 100 : ℝ) :=
  by rfl

@[simp, grind =] theorem mem_rationalDisturbance {w : ℝ} :
    w ∈ rationalDisturbance ↔ (-15 / 100 : ℝ) ≤ w ∧ w ≤ (15 / 100 : ℝ) := by exact Iff.rfl

/-- Compact disturbance set $[-0.15, 0.15]$ packaged in `NonemptyCompacts ℝ`. -/
def rationalDisturbanceCompact : NonemptyCompacts ℝ where
  carrier := rationalDisturbance
  isCompact' := isCompact_Icc
  nonempty' := Set.nonempty_Icc.mpr (by norm_num)

@[simp] theorem coe_rationalDisturbanceCompact :
    ((rationalDisturbanceCompact : NonemptyCompacts ℝ) : Set ℝ) = rationalDisturbance := by rfl

/-- Verification domain $[-3, 3]^2$ from Table 1 (`ArxiV.tex:1772`). -/
def rationalVerifDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  euclidHyperRect (fun _ : Fin 2 ↦ (3 : ℝ))

theorem rationalVerifDomain_def :
    rationalVerifDomain = euclidHyperRect (fun _ : Fin 2 ↦ (3 : ℝ)) := by rfl

@[simp, grind =] theorem mem_rationalVerifDomain {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rationalVerifDomain ↔ ∀ i : Fin 2, -(3 : ℝ) ≤ x.ofLp i ∧ x.ofLp i ≤ 3 := by
  rw [rationalVerifDomain_def, mem_euclidHyperRect]

/-- `{0}` is a robust invariant set for `rationalDynamics` inside `Set.univ`. -/
theorem isRobustInvariantSet_rational_origin :
    IsRobustInvariantSet rationalDynamics rationalDisturbance Set.univ
      (singletonCompact (0 : EuclideanSpace ℝ (Fin 2))) := by
  rw [isRobustInvariantSet_def]
  refine ⟨Set.subset_univ _, fun x hx w _ ↦ ?_⟩
  rw [coe_singletonCompact, Set.mem_singleton_iff] at hx ⊢; subst hx
  exact rationalDynamics_zero_left w

/-- Admissibility of the constant barrier `univGamma` on `Set.univ` for `rationalDynamics`. -/
theorem isAdmissibleGamma_rational :
    IsAdmissibleGamma (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (univGamma (EuclideanSpace ℝ (Fin 2))) :=
  isAdmissibleGamma_univGamma (EuclideanSpace ℝ (Fin 2))

/-- Componentwise lower endpoint of `F({x})` for `rationalDynamics`. -/
def rationalBoxLower (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![(rationalDynamics (x, -15 / 100)).ofLp 0,
    min ((rationalDynamics (x, -15 / 100)).ofLp 1) ((rationalDynamics (x, 15 / 100)).ofLp 1)]

theorem rationalBoxLower_def (x : EuclideanSpace ℝ (Fin 2)) :
    rationalBoxLower x =
      ![(rationalDynamics (x, -15 / 100)).ofLp 0,
        min ((rationalDynamics (x, -15 / 100)).ofLp 1)
          ((rationalDynamics (x, 15 / 100)).ofLp 1)] := by rfl

/-- Componentwise upper endpoint of `F({x})` for `rationalDynamics`. -/
def rationalBoxUpper (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![(rationalDynamics (x, -15 / 100)).ofLp 0,
    max ((rationalDynamics (x, -15 / 100)).ofLp 1) ((rationalDynamics (x, 15 / 100)).ofLp 1)]

theorem rationalBoxUpper_def (x : EuclideanSpace ℝ (Fin 2)) :
    rationalBoxUpper x =
      ![(rationalDynamics (x, -15 / 100)).ofLp 0,
        max ((rationalDynamics (x, -15 / 100)).ofLp 1)
          ((rationalDynamics (x, 15 / 100)).ofLp 1)] := by rfl

theorem rationalBoxLower_le_rationalBoxUpper (x : EuclideanSpace ℝ (Fin 2)) :
    rationalBoxLower x ≤ rationalBoxUpper x := by
  intro i; fin_cases i <;> [exact le_rfl; exact min_le_max]

/-- Exact 2D hyper-rectangle characterization of `F({x})` for `rationalDynamics`. -/
theorem setMap_rationalDynamics_singleton (x : EuclideanSpace ℝ (Fin 2)) :
    (setMap rationalDynamics continuous_rationalDynamics rationalDisturbanceCompact
      (singletonCompact x) : Set (EuclideanSpace ℝ (Fin 2))) =
      WithLp.ofLp ⁻¹' hyperRect (rationalBoxLower x) (rationalBoxUpper x) := by
  rw [rationalBoxLower_def, rationalBoxUpper_def]
  exact setMap_singleCoord_affine_hyperRect continuous_rationalDynamics
    (by norm_num : (-15 / 100 : ℝ) ≤ 15 / 100) coe_rationalDisturbanceCompact x (fun _ ↦ rfl)
    ⟨x.ofLp 1 + (1 / 100 : ℝ) * (((x.ofLp 0) ^ 3 - (1 / 4 : ℝ) * x.ofLp 1) /
        (1 + (x.ofLp 1) ^ 2)),
      -((1 / 100 : ℝ) * x.ofLp 1 / (1 + (x.ofLp 1) ^ 2)),
      fun w ↦ by simp only [rationalDynamics_ofLp_one]; ring⟩

/-- Injectivity of `euclidHyperRectEmbedding` on `oneStepSetFamily` for `rationalDynamics`. -/
theorem isInjectiveSetEmbedding_rational :
    IsInjectiveSetEmbedding rationalDynamics continuous_rationalDynamics
      rationalDisturbanceCompact (euclidHyperRectEmbedding (n := 2)) :=
  isInjectiveSetEmbedding_euclidHyperRect rationalDynamics continuous_rationalDynamics
    rationalDisturbanceCompact fun x ↦ ⟨rationalBoxLower x, rationalBoxUpper x,
      rationalBoxLower_le_rationalBoxUpper x, setMap_rationalDynamics_singleton x⟩

end PerturbedRationalSystem

end Papers.arxiv_2603_03082

end
