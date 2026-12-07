module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew J. H. Wright, "Enhancing Neural Network Differential Equation Solvers", arXiv:2301.13146
(v1), https://arxiv.org/abs/2301.13146. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Sinusoidal Networks, ReLU Regularity Dichotomy, and Random Fourier Features

This module formalizes Section 3.1 (sinusoidal representation networks versus ReLU activation
regularity and second-derivative approximation) and Section 3.2 (Gaussian random Fourier feature
mappings, induced stationary neural tangent kernels, and kernel bandwidth tuning) of Matthew J. H.
Wright, *Enhancing Neural Network Differential Equation Solvers* (`arXiv:2301.13146v1`), under
standard Lean axioms.

## Main declarations

- **Section 3.1 — Sinusoidal (`Real.sin`) vs. ReLU (`Real.relu`) regularity and second-derivative
  dichotomy**:
  - Deep SIREN smoothness: `Papers.«arxiv-2301.13146».ANN.contDiff_realize_sin`,
    `Papers.«arxiv-2301.13146».ANN.contDiff_realizeEuclidVec_sin`,
    `Papers.«arxiv-2301.13146».ANN.contDiff_realizeEuclidScalar_sin`.
  - ReLU kink non-differentiability and non-smoothness:
    `Papers.«arxiv-2301.13146».not_differentiableAt_relu_zero`,
    `Papers.«arxiv-2301.13146».not_contDiff_relu`.
  - ReLU $C^0$ (`α = 0`) uniform supremum density on nonempty compact Euclidean sets:
    `Papers.«arxiv-2301.13146».exists_reluRidgeNet_sup_sub_lt`.
  - Local affine smoothness and vanishing Hessian/Laplacian of ReLU ridge networks off kink
    hyperplanes, hyperplanes-complement density, and second-order PDE approximation failure:
    `Papers.«arxiv-2301.13146».contDiffAt_reluRidgeNet`,
    `Papers.«arxiv-2301.13146».iteratedFDeriv_two_reluRidgeNet_eq_zero`,
    `Papers.«arxiv-2301.13146».laplacian_reluRidgeNet_eq_zero`,
    `Papers.«arxiv-2301.13146».exists_mem_open_forall_inner_add_ne_zero`,
    `Papers.«arxiv-2301.13146».not_exists_reluRidgeNet_laplacian_approx`.
- **Section 3.2 — Gaussian random Fourier features and stationary composed NTK**:
  - Random Fourier feature mapping (`\label{FFmap}`): `Papers.«arxiv-2301.13146».fourierFeatureMap`,
    `Papers.«arxiv-2301.13146».fourierFeatureMap_def`,
    `Papers.«arxiv-2301.13146».fourierFeatureMap_castAdd`,
    `Papers.«arxiv-2301.13146».fourierFeatureMap_natAdd`,
    `Papers.«arxiv-2301.13146».contDiff_fourierFeatureMap`,
    `Papers.«arxiv-2301.13146».ANN.contDiff_realizeEuclidScalar_comp_fourierFeatureMap`.
  - Exact shift-invariant inner-product cosine-sum and constant squared-norm identities:
    `Papers.«arxiv-2301.13146».inner_fourierFeatureMap`,
    `Papers.«arxiv-2301.13146».norm_sq_fourierFeatureMap`.
  - Stationary composed neural tangent kernel: `Papers.«arxiv-2301.13146».fourierFeatureNTK`,
    `Papers.«arxiv-2301.13146».fourierFeatureNTK_def`,
    `Papers.«arxiv-2301.13146».fourierFeatureNTK_eq_cos_diff`,
    `Papers.«arxiv-2301.13146».fourierFeatureNTK_symm`,
    `Papers.«arxiv-2301.13146».fourierFeatureNTK_self`,
    `Papers.«arxiv-2301.13146».fourierFeatureNTK_add_right`,
    `Papers.«arxiv-2301.13146».fourierFeatureNTK_add_left`.
  - Exact Gaussian random matrix expectations, joint-inhabitation witness, and kernel bandwidth
    monotonicity/decay in the standard deviation parameter `σ_std`:
    `Papers.«arxiv-2301.13146».integral_cos_fourierFeature_gaussian`,
    `Papers.«arxiv-2301.13146».integral_inner_fourierFeatureMap_gaussian`,
    `Papers.«arxiv-2301.13146».integral_normalized_inner_fourierFeatureMap_gaussian`,
    `Papers.«arxiv-2301.13146».exists_gaussian_fourierFeature_matrix`,
    `Papers.«arxiv-2301.13146».exp_fourierFeature_strictAnti_sigma`,
    `Papers.«arxiv-2301.13146».strictAntiOn_exp_fourierFeature_sigma`,
    `Papers.«arxiv-2301.13146».tendsto_exp_fourierFeature_atTop`,
    `Papers.«arxiv-2301.13146».witness_gaussian_fourierFeature_kernel`.

## Source correspondence

From `main.tex` (`arXiv:2301.13146v1`):

- Section 3.1 (lines 209–222, sinusoidal representation networks vs. ReLU networks):
  `ANN.contDiff_realize_sin`, `ANN.contDiff_realizeEuclidVec_sin`,
  `ANN.contDiff_realizeEuclidScalar_sin`, `not_differentiableAt_relu_zero`, `not_contDiff_relu`,
  `exists_reluRidgeNet_sup_sub_lt`, `contDiffAt_reluRidgeNet`,
  `iteratedFDeriv_two_reluRidgeNet_eq_zero`, `laplacian_reluRidgeNet_eq_zero`,
  `exists_mem_open_forall_inner_add_ne_zero`, `not_exists_reluRidgeNet_laplacian_approx`.
- Section 3.2, Equation (4) (`\label{FFmap}`, lines 241–247):
  `fourierFeatureMap`, `fourierFeatureMap_castAdd`, `fourierFeatureMap_natAdd`,
  `contDiff_fourierFeatureMap`, `ANN.contDiff_realizeEuclidScalar_comp_fourierFeatureMap`,
  `norm_sq_fourierFeatureMap`.
- Section 3.2, composed NTK shift-invariance and Gaussian bandwidth tuning (lines 235–262):
  `inner_fourierFeatureMap`, `fourierFeatureNTK`, `fourierFeatureNTK_eq_cos_diff`,
  `fourierFeatureNTK_symm`, `fourierFeatureNTK_self`, `fourierFeatureNTK_add_right`,
  `fourierFeatureNTK_add_left`, `integral_cos_fourierFeature_gaussian`,
  `integral_inner_fourierFeatureMap_gaussian`,
  `integral_normalized_inner_fourierFeatureMap_gaussian`,
  `exists_gaussian_fourierFeature_matrix`, `exp_fourierFeature_strictAnti_sigma`,
  `strictAntiOn_exp_fourierFeature_sigma`, `tendsto_exp_fourierFeature_atTop`,
  `witness_gaussian_fourierFeature_kernel`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13146

open scoped ContDiff Laplacian InnerProductSpace NNReal

/-! ### Section 3.1: Sinusoidal Networks (`Real.sin`) vs. ReLU (`Real.relu`) Regularity -/

section SirenSmoothness

/-- Every feedforward network `Φ : NeuralNetwork.ANN` realized with sinusoidal activation `Real.sin`
(a SIREN) is `ContDiff ℝ k` for every regularity order `k : WithTop ℕ∞` (including `C^∞` for
`k = ⊤`). -/
theorem ANN.contDiff_realize_sin (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} :
    ContDiff ℝ k (Φ.realize Real.sin) :=
  Φ.contDiff_realize Real.contDiff_sin

/-- Every Euclidean vector SIREN realization `Φ.realizeEuclidVec Real.sin hin hout` on
`EuclideanSpace ℝ (Fin d)` is `ContDiff ℝ k` for every regularity order `k : WithTop ℕ∞`. -/
theorem ANN.contDiff_realizeEuclidVec_sin (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    ContDiff ℝ k (Φ.realizeEuclidVec Real.sin hin hout) :=
  Φ.contDiff_realizeEuclidVec Real.contDiff_sin hin hout

/-- Every scalar SIREN realization `Φ.realizeEuclidScalar Real.sin hin hout` on
`EuclideanSpace ℝ (Fin d)` is `ContDiff ℝ k` for every regularity order `k : WithTop ℕ∞`
(including `C^∞` for `k = ⊤`). -/
theorem ANN.contDiff_realizeEuclidScalar_sin (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    ContDiff ℝ k (Φ.realizeEuclidScalar Real.sin hin hout) :=
  Φ.contDiff_realizeEuclidScalar Real.contDiff_sin hin hout

end SirenSmoothness

section ReluDichotomy

/-- The scalar ReLU activation `Real.relu` is not differentiable at `0`: its right derivative on
`Set.Ici 0` is `1`, whereas its left derivative on `Set.Iic 0` is `0`. -/
theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ Real.relu 0 := by
  intro h
  have hd := h.hasDerivAt
  have h_right : HasDerivWithinAt Real.relu 1 (Set.Ici 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).congr
      (fun x hx ↦ Real.relu_of_nonneg hx) Real.relu_zero
  have h_left : HasDerivWithinAt Real.relu 0 (Set.Iic 0) 0 :=
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
      (fun x hx ↦ Real.relu_of_nonpos hx) Real.relu_zero
  have hu_right : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 :=
    uniqueDiffOn_Ici 0 0 (by simp)
  have hu_left : UniqueDiffWithinAt ℝ (Set.Iic (0 : ℝ)) 0 :=
    uniqueDiffOn_Iic 0 0 (by simp)
  have eq1 : deriv Real.relu 0 = 1 :=
    (hd.hasDerivWithinAt.derivWithin hu_right).symm.trans (h_right.derivWithin hu_right)
  have eq0 : deriv Real.relu 0 = 0 :=
    (hd.hasDerivWithinAt.derivWithin hu_left).symm.trans (h_left.derivWithin hu_left)
  linarith

/-- For every regularity order `k ≥ 1`, `Real.relu` fails to be `ContDiff ℝ k` on `ℝ`. -/
theorem not_contDiff_relu {k : WithTop ℕ∞} (hk : 1 ≤ k) : ¬ ContDiff ℝ k Real.relu := by
  intro h
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact not_le.mpr (by simp) hk
  exact not_differentiableAt_relu_zero (h.differentiable hk0).differentiableAt

/-- Uniform $C^0$ (`α = 0`) density of shallow ReLU ridge networks on nonempty compact subsets of
`EuclideanSpace ℝ (Fin d)`: for every nonempty compact `Ω`, `ContinuousOn φ Ω`, and `0 < ε`, there
exists a shallow ReLU ridge network whose uniform supremum error on `Ω` is strictly below `ε`. -/
theorem exists_reluRidgeNet_sup_sub_lt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (hΩne : Ω.Nonempty) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContinuousOn φ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
      (bias : ℝ),
      sSup ((fun x ↦ |Real.reluRidgeNet c w b bias x - φ x|) '' Ω) < ε := by
  obtain ⟨N, c, w, b, bias, hpt⟩ :=
    Real.exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact hΩ hφ hε
  refine ⟨N, c, w, b, bias, ?_⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ |Real.reluRidgeNet c w b bias x - φ x|
  have hcont : ContinuousOn g Ω :=
    ((Real.continuous_reluRidgeNet c w b bias).continuousOn.sub hφ).abs
  have hmem : sSup (g '' Ω) ∈ g '' Ω :=
    (hΩ.image_of_continuousOn hcont).sSup_mem (hΩne.image g)
  rcases hmem with ⟨x₀, hx₀, hx₀_eq⟩
  rw [← hx₀_eq]
  simpa [g, abs_sub_comm] using hpt x₀ hx₀

private lemma reluRidgeNet_eventuallyEq_affine {d N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) (bias : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, w i ≠ 0 → ⟪w i, x⟫_ℝ + b i ≠ 0) :
    let s : Fin N → ℝ := fun i ↦ if 0 < ⟪w i, x⟫_ℝ + b i then 1 else 0
    let C₀ : ℝ := bias + ∑ i : Fin N, c i * s i * b i
    let Λ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      ∑ i : Fin N, (c i * s i) • innerSL ℝ (w i)
    Real.reluRidgeNet c w b bias =ᶠ[nhds x] fun y ↦ C₀ + Λ y := by
  classical
  intro s C₀ Λ
  have hterm : ∀ i : Fin N,
      (fun y ↦ Real.relu (⟪w i, y⟫_ℝ + b i)) =ᶠ[nhds x]
        fun y ↦ s i * (⟪w i, y⟫_ℝ + b i) := by
    intro i
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w i, y⟫_ℝ + b i) :=
      (continuous_const.inner continuous_id).add continuous_const
    rcases lt_trichotomy 0 (⟪w i, x⟫_ℝ + b i) with hpos | heq | hneg
    · have hev : ∀ᶠ y in nhds x, 0 < ⟪w i, y⟫_ℝ + b i :=
        hcont.tendsto x (Ioi_mem_nhds hpos)
      filter_upwards [hev] with y hy
      simp [s, hpos, Real.relu_of_nonneg hy.le]
    · have hw0 : w i = 0 := by
        by_contra hne
        exact hx i hne heq.symm
      have hb0 : b i = 0 := by simpa [hw0] using heq.symm
      exact Filter.Eventually.of_forall fun y ↦ by simp [s, hw0, hb0]
    · have hev : ∀ᶠ y in nhds x, ⟪w i, y⟫_ℝ + b i < 0 :=
        hcont.tendsto x (Iio_mem_nhds hneg)
      filter_upwards [hev] with y hy
      have hnotpos : ¬ (0 < ⟪w i, x⟫_ℝ + b i) := not_lt.mpr hneg.le
      simp [s, hnotpos, Real.relu_of_nonpos hy.le]
  have hsum : ∀ᶠ y in nhds x,
      ∀ i : Fin N, Real.relu (⟪w i, y⟫_ℝ + b i) = s i * (⟪w i, y⟫_ℝ + b i) :=
    Filter.eventually_all.mpr hterm
  filter_upwards [hsum] with y hy
  rw [Real.reluRidgeNet_def]
  simp only [C₀, Λ, sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hy]
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Off the finite union of neuron kink hyperplanes `{y | ⟪w i, y⟫_ℝ + b i = 0}` (`w i ≠ 0`),
every shallow ReLU ridge network agrees locally with an affine map and is therefore `ContDiffAt ℝ k`
for every regularity order `k : WithTop ℕ∞` (including `k = ⊤`). -/
theorem contDiffAt_reluRidgeNet {d N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) (bias : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, w i ≠ 0 → ⟪w i, x⟫_ℝ + b i ≠ 0)
    {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (Real.reluRidgeNet c w b bias) x := by
  set s : Fin N → ℝ := fun i ↦ if 0 < ⟪w i, x⟫_ℝ + b i then 1 else 0
  set C₀ : ℝ := bias + ∑ i : Fin N, c i * s i * b i
  set Λ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ∑ i : Fin N, (c i * s i) • innerSL ℝ (w i)
  have hev : Real.reluRidgeNet c w b bias =ᶠ[nhds x] fun y ↦ C₀ + Λ y :=
    reluRidgeNet_eventuallyEq_affine c w b bias hx
  exact ((contDiff_const.add Λ.contDiff).contDiffAt).congr_of_eventuallyEq hev

/-- Off the finite union of neuron kink hyperplanes `{y | ⟪w i, y⟫_ℝ + b i = 0}` (`w i ≠ 0`), the
second iterated Fréchet derivative `iteratedFDeriv ℝ 2` of any shallow ReLU ridge network vanishes
identically. -/
theorem iteratedFDeriv_two_reluRidgeNet_eq_zero {d N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) (bias : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, w i ≠ 0 → ⟪w i, x⟫_ℝ + b i ≠ 0) :
    iteratedFDeriv ℝ 2 (Real.reluRidgeNet c w b bias) x = 0 := by
  set s : Fin N → ℝ := fun i ↦ if 0 < ⟪w i, x⟫_ℝ + b i then 1 else 0
  set C₀ : ℝ := bias + ∑ i : Fin N, c i * s i * b i
  set Λ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ∑ i : Fin N, (c i * s i) • innerSL ℝ (w i)
  have hev : Real.reluRidgeNet c w b bias =ᶠ[nhds x] fun y ↦ C₀ + Λ y :=
    reluRidgeNet_eventuallyEq_affine c w b bias hx
  rw [(hev.iteratedFDeriv ℝ 2).self_of_nhds]
  ext m
  rw [iteratedFDeriv_two_apply]
  have hf1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ C₀ + Λ y) = fun _ ↦ Λ := by
    ext z v
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ C₀ + Λ y) (0 + Λ) z :=
      (hasFDerivAt_const C₀ z).add Λ.hasFDerivAt
    rw [zero_add] at hd
    rw [hd.fderiv]
  simp [hf1]

/-- Off the finite union of neuron kink hyperplanes `{y | ⟪w i, y⟫_ℝ + b i = 0}` (`w i ≠ 0`), the
Laplacian `Δ` of any shallow ReLU ridge network vanishes identically. -/
theorem laplacian_reluRidgeNet_eq_zero {d N : ℕ} (c : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) (bias : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, w i ≠ 0 → ⟪w i, x⟫_ℝ + b i ≠ 0) :
    Δ (Real.reluRidgeNet c w b bias) x = 0 := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis
    (Real.reluRidgeNet c w b bias)) x,
    iteratedFDeriv_two_reluRidgeNet_eq_zero c w b bias hx]
  simp

private lemma exists_pos_le_finset {ι : Type*} (s : Finset ι) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (g : ι → ℝ) (hg : ∀ i ∈ s, 0 < g i) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r₀ ∧ ∀ i ∈ s, δ ≤ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨r₀, hr₀, le_rfl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨δ₁, hδ₁_pos, hδ₁_r₀, hδ₁_s⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    refine ⟨min δ₁ (g a), lt_min hδ₁_pos (hg a (Finset.mem_insert_self a s)),
      (min_le_left _ _).trans hδ₁_r₀, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hδ₁_s i his)

/-- Every nonempty open set `U ⊆ EuclideanSpace ℝ (Fin d)` contains a point avoiding any finite
collection of nondegenerate affine hyperplanes `{x | ⟪w i, x⟫_ℝ + b i = 0}` (`w i ≠ 0`). -/
theorem exists_mem_open_forall_inner_add_ne_zero {d N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUne : U.Nonempty)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) :
    ∃ x ∈ U, ∀ i : Fin N, w i ≠ 0 → ⟪w i, x⟫_ℝ + b i ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  suffices hstep : ∀ k : ℕ, k ≤ N → ∃ x ∈ Metric.ball x₀ r,
      ∀ i : Fin N, i.1 < k → w i ≠ 0 → ⟪w i, x⟫_ℝ + b i ≠ 0 by
    obtain ⟨x, hx_ball, hx_ne⟩ := hstep N le_rfl
    exact ⟨x, hball hx_ball, fun i hwi ↦ hx_ne i i.isLt hwi⟩
  intro k hk
  induction k with
  | zero =>
    exact ⟨x₀, Metric.mem_ball_self hr, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨x, hx_ball, hx_prev⟩ := ih (Nat.le_of_succ_le hk)
    let ik : Fin N := ⟨k, hk⟩
    by_cases hcur : w ik = 0 ∨ ⟪w ik, x⟫_ℝ + b ik ≠ 0
    · refine ⟨x, hx_ball, fun i hi hwi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hx_prev i hlt hwi
      · have hik : i = ik := Fin.ext heq
        subst hik
        exact hcur.resolve_left hwi
    · push Not at hcur
      obtain ⟨hwk, hxk_zero⟩ := hcur
      have hwk_pos : 0 < ‖w ik‖ := norm_pos_iff.mpr hwk
      have hrad_pos : 0 < r - dist x x₀ := sub_pos.mpr (Metric.mem_ball.mp hx_ball)
      let r₀ : ℝ := (r - dist x x₀) / (2 * ‖w ik‖)
      have hr₀_pos : 0 < r₀ := div_pos hrad_pos (by positivity)
      let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 < k ∧ w i ≠ 0
      let g : Fin N → ℝ := fun i ↦ |⟪w i, x⟫_ℝ + b i| / (2 * (‖w i‖ * ‖w ik‖ + 1))
      have hg_pos : ∀ i ∈ S, 0 < g i := by
        intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact div_pos (abs_pos.mpr (hx_prev i hi.1 hi.2)) (by positivity)
      obtain ⟨δ, hδ_pos, hδ_r₀, hδ_S⟩ := exists_pos_le_finset S hr₀_pos g hg_pos
      refine ⟨x + δ • w ik, ?_, ?_⟩
      · rw [Metric.mem_ball]
        have hd1 : dist (x + δ • w ik) x₀ ≤ ‖δ • w ik‖ + dist x x₀ := by
          simpa [dist_eq_norm] using dist_triangle (x + δ • w ik) x x₀
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos] at hd1
        have hd2 : δ * ‖w ik‖ ≤ (r - dist x x₀) / 2 := by
          have := mul_le_mul_of_nonneg_right hδ_r₀ hwk_pos.le
          have hne : ‖w ik‖ ≠ 0 := hwk_pos.ne'
          calc δ * ‖w ik‖ ≤ (r - dist x x₀) / (2 * ‖w ik‖) * ‖w ik‖ := this
            _ = (r - dist x x₀) / 2 := by field_simp [hne]
        linarith
      · intro i hi hwi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hiS : i ∈ S := by simp [S, hlt, hwi]
          have hδi := hδ_S i hiS
          have hcs : |δ * ⟪w i, w ik⟫_ℝ| < |⟪w i, x⟫_ℝ + b i| := by
            rw [abs_mul, abs_of_pos hδ_pos]
            have h1 : |⟪w i, w ik⟫_ℝ| < ‖w i‖ * ‖w ik‖ + 1 :=
              lt_of_le_of_lt (abs_real_inner_le_norm (w i) (w ik)) (by linarith)
            have h2 : δ * (‖w i‖ * ‖w ik‖ + 1) ≤ |⟪w i, x⟫_ℝ + b i| / 2 := by
              have hpos_den : 0 < ‖w i‖ * ‖w ik‖ + 1 := by positivity
              have hm := mul_le_mul_of_nonneg_right hδi hpos_den.le
              calc δ * (‖w i‖ * ‖w ik‖ + 1)
                  ≤ |⟪w i, x⟫_ℝ + b i| / (2 * (‖w i‖ * ‖w ik‖ + 1)) *
                      (‖w i‖ * ‖w ik‖ + 1) := hm
                _ = |⟪w i, x⟫_ℝ + b i| / 2 := by field_simp [hpos_den.ne']
            have habs_pos : 0 < |⟪w i, x⟫_ℝ + b i| := abs_pos.mpr (hx_prev i hlt hwi)
            nlinarith
          have hexp : ⟪w i, x + δ • w ik⟫_ℝ + b i =
              (⟪w i, x⟫_ℝ + b i) + δ * ⟪w i, w ik⟫_ℝ := by
            rw [inner_add_right, real_inner_smul_right]; ring
          rw [hexp]
          intro hzero
          have heq_abs : |δ * ⟪w i, w ik⟫_ℝ| = |⟪w i, x⟫_ℝ + b i| := by
            rw [show δ * ⟪w i, w ik⟫_ℝ = -(⟪w i, x⟫_ℝ + b i) by linarith, abs_neg]
          linarith
        · have hik : i = ik := Fin.ext heq
          subst hik
          rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
            show ⟪w ik, x⟫_ℝ + δ * ‖w ik‖ ^ 2 + b ik =
              (⟪w ik, x⟫_ℝ + b ik) + δ * ‖w ik‖ ^ 2 by ring,
            hxk_zero, zero_add]
          exact (mul_pos hδ_pos (sq_pos_of_pos hwk_pos)).ne'

/-- Second-derivative approximation failure for shallow ReLU ridge networks: in positive dimension
`[NeZero d]`, on any set `Ω ⊆ EuclideanSpace ℝ (Fin d)` with nonempty interior, no shallow ReLU
ridge network of any width `N` can approximate the Laplacian of `φ(y) = ‖y‖ ^ 2` (which equals
`2 * d` everywhere) within `2 * d` across `Ω`. -/
theorem not_exists_reluRidgeNet_laplacian_approx {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : (interior Ω).Nonempty) :
    ¬ ∃ (N : ℕ) (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
      (bias : ℝ),
      ∀ x ∈ Ω,
        |Δ (Real.reluRidgeNet c w b bias) x -
          Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x| < 2 * (d : ℝ) := by
  rintro ⟨N, c, w, b, bias, happrox⟩
  obtain ⟨x, hx_int, hx_kink⟩ :=
    exists_mem_open_forall_inner_add_ne_zero isOpen_interior hΩ w b
  have hlt := happrox x (interior_subset hx_int)
  rw [laplacian_reluRidgeNet_eq_zero c w b bias hx_kink, TauCeti.laplacian_norm_sq x,
    finrank_euclideanSpace_fin, zero_sub, abs_neg] at hlt
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    linarith
  rw [abs_of_pos hd_pos] at hlt
  exact lt_irrefl _ hlt

end ReluDichotomy

/-! ### Section 3.2: Gaussian Random Fourier Features and Stationary NTK -/

section FourierFeatureMap

/-- Random Fourier feature mapping `γ(x) = [cos(2π B x), sin(2π B x)]ᵀ` sending
`x : EuclideanSpace ℝ (Fin d)` to `EuclideanSpace ℝ (Fin (n + n))` for a frequency matrix
`B : Matrix (Fin n) (Fin d) ℝ`. -/
def fourierFeatureMap {d n : ℕ} (B : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 (Fin.append
    (fun i : Fin n ↦ Real.cos (2 * Real.pi * ∑ j : Fin d, B i j * x.ofLp j))
    (fun i : Fin n ↦ Real.sin (2 * Real.pi * ∑ j : Fin d, B i j * x.ofLp j)))

/-- Definitional expansion of `fourierFeatureMap`. -/
theorem fourierFeatureMap_def {d n : ℕ} (B : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fourierFeatureMap B x =
      WithLp.toLp 2 (Fin.append
        (fun i : Fin n ↦ Real.cos (2 * Real.pi * ∑ j : Fin d, B i j * x.ofLp j))
        (fun i : Fin n ↦ Real.sin (2 * Real.pi * ∑ j : Fin d, B i j * x.ofLp j))) := by
  unfold fourierFeatureMap; rfl

/-- Cosine coordinate of `fourierFeatureMap B x` at `Fin.castAdd n i`. -/
@[simp, grind =]
theorem fourierFeatureMap_castAdd {d n : ℕ} (B : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    fourierFeatureMap B x (Fin.castAdd n i) =
      Real.cos (2 * Real.pi * ∑ j : Fin d, B i j * x.ofLp j) := by
  simp [fourierFeatureMap_def]

/-- Sine coordinate of `fourierFeatureMap B x` at `Fin.natAdd n i`. -/
@[simp, grind =]
theorem fourierFeatureMap_natAdd {d n : ℕ} (B : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    fourierFeatureMap B x (Fin.natAdd n i) =
      Real.sin (2 * Real.pi * ∑ j : Fin d, B i j * x.ofLp j) := by
  rw [fourierFeatureMap_def, PiLp.toLp_apply, Fin.append_right]

/-- The Fourier feature map `fourierFeatureMap B` is smooth (`ContDiff ℝ k` for every
`k : WithTop ℕ∞`, including `k = ⊤`). -/
theorem contDiff_fourierFeatureMap {d n : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fourierFeatureMap B) := by
  have hlin : ∀ i : Fin n,
      ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin d) ↦
        2 * Real.pi * ∑ j : Fin d, B i j * x.ofLp j) := fun i ↦
    contDiff_const.mul (ContDiff.sum fun j _ ↦
      contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).comp
        (PiLp.contDiff_ofLp (p := 2))))
  let g : EuclideanSpace ℝ (Fin d) → (Fin (n + n) → ℝ) := fun x ↦
    Fin.append
      (fun i : Fin n ↦ Real.cos (2 * Real.pi * ∑ j : Fin d, B i j * x.ofLp j))
      (fun i : Fin n ↦ Real.sin (2 * Real.pi * ∑ j : Fin d, B i j * x.ofLp j))
  have hg : ContDiff ℝ k g := by
    refine contDiff_pi.mpr fun m ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) m
    · dsimp [g]
      simp_rw [Fin.append_left]
      exact Real.contDiff_cos.comp (hlin i)
    · dsimp [g]
      simp_rw [Fin.append_right]
      exact Real.contDiff_sin.comp (hlin i)
  exact (PiLp.contDiff_toLp (p := 2)).comp hg

/-- Precomposing any `ContDiff ℝ k`-activated feedforward network scalar realization on
`EuclideanSpace ℝ (Fin (n + n))` with `fourierFeatureMap B` yields a `ContDiff ℝ k` function on
`EuclideanSpace ℝ (Fin d)`. -/
theorem ANN.contDiff_realizeEuclidScalar_comp_fourierFeatureMap {d n : ℕ}
    (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a)
    (hin : Φ.inDim = n + n) (hout : Φ.outDim = 1) (B : Matrix (Fin n) (Fin d) ℝ) :
    ContDiff ℝ k (fun x ↦ Φ.realizeEuclidScalar a hin hout (fourierFeatureMap B x)) :=
  (Φ.contDiff_realizeEuclidScalar ha hin hout).comp (contDiff_fourierFeatureMap B)

/-- Exact shift-invariant cosine-sum formula for the Euclidean inner product of two Fourier feature
vectors: `⟪γ(x), γ(x')⟫_ℝ = ∑ i, cos(2π ∑ j, B_{ij} (x_j - x'_j))`. -/
theorem inner_fourierFeatureMap {d n : ℕ} (B : Matrix (Fin n) (Fin d) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    ⟪fourierFeatureMap B x, fourierFeatureMap B x'⟫_ℝ =
      ∑ i : Fin n, Real.cos (2 * Real.pi * ∑ j : Fin d, B i j * (x - x').ofLp j) := by
  rw [PiLp.inner_apply, Fin.sum_univ_add]
  simp only [RCLike.inner_apply, conj_trivial, fourierFeatureMap_castAdd,
    fourierFeatureMap_natAdd]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcos := Real.cos_sub
    (2 * Real.pi * ∑ j : Fin d, B i j * x.ofLp j)
    (2 * Real.pi * ∑ j : Fin d, B i j * x'.ofLp j)
  have hdiff :
      2 * Real.pi * ∑ j : Fin d, B i j * x.ofLp j -
        2 * Real.pi * ∑ j : Fin d, B i j * x'.ofLp j =
        2 * Real.pi * ∑ j : Fin d, B i j * (x - x').ofLp j := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [PiLp.sub_apply, mul_sub]
  rw [← hdiff, hcos]
  ring

/-- Every Fourier feature vector `fourierFeatureMap B x` has constant squared Euclidean norm `n`. -/
@[simp]
theorem norm_sq_fourierFeatureMap {d n : ℕ} (B : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fourierFeatureMap B x‖ ^ 2 = (n : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_fourierFeatureMap]
  simp

end FourierFeatureMap

section StationaryNTK

/-- Neural tangent kernel `NTK(γ(x), γ(x')) = h(⟪γ(x), γ(x')⟫_ℝ)` induced by composing a
dot-product MLP kernel `h : ℝ → ℝ` with the Fourier feature mapping `fourierFeatureMap B`. -/
def fourierFeatureNTK {d n : ℕ} (h : ℝ → ℝ) (B : Matrix (Fin n) (Fin d) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  h ⟪fourierFeatureMap B x, fourierFeatureMap B x'⟫_ℝ

/-- Definitional expansion of `fourierFeatureNTK`. -/
theorem fourierFeatureNTK_def {d n : ℕ} (h : ℝ → ℝ) (B : Matrix (Fin n) (Fin d) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    fourierFeatureNTK h B x x' = h ⟪fourierFeatureMap B x, fourierFeatureMap B x'⟫_ℝ := by
  unfold fourierFeatureNTK; rfl

/-- Shift-invariant cosine-difference representation of the composed Fourier-feature NTK:
`fourierFeatureNTK h B x x' = h (∑ i, cos(2π ∑ j, B_{ij} (x_j - x'_j)))`. -/
theorem fourierFeatureNTK_eq_cos_diff {d n : ℕ} (h : ℝ → ℝ) (B : Matrix (Fin n) (Fin d) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    fourierFeatureNTK h B x x' =
      h (∑ i : Fin n, Real.cos (2 * Real.pi * ∑ j : Fin d, B i j * (x - x').ofLp j)) := by
  rw [fourierFeatureNTK_def, inner_fourierFeatureMap]

/-- Symmetry of the composed Fourier-feature NTK in `(x, x')`. -/
theorem fourierFeatureNTK_symm {d n : ℕ} (h : ℝ → ℝ) (B : Matrix (Fin n) (Fin d) ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    fourierFeatureNTK h B x x' = fourierFeatureNTK h B x' x := by
  rw [fourierFeatureNTK_def, fourierFeatureNTK_def, real_inner_comm]

/-- Diagonal value of the composed Fourier-feature NTK: `fourierFeatureNTK h B x x = h n`. -/
@[simp, grind =]
theorem fourierFeatureNTK_self {d n : ℕ} (h : ℝ → ℝ) (B : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fourierFeatureNTK h B x x = h (n : ℝ) := by
  rw [fourierFeatureNTK_def, real_inner_self_eq_norm_sq, norm_sq_fourierFeatureMap]

/-- Right-translation invariance (stationarity) of the composed Fourier-feature NTK. -/
@[simp]
theorem fourierFeatureNTK_add_right {d n : ℕ} (h : ℝ → ℝ) (B : Matrix (Fin n) (Fin d) ℝ)
    (x x' z : EuclideanSpace ℝ (Fin d)) :
    fourierFeatureNTK h B (x + z) (x' + z) = fourierFeatureNTK h B x x' := by
  rw [fourierFeatureNTK_eq_cos_diff, fourierFeatureNTK_eq_cos_diff, add_sub_add_right_eq_sub]

/-- Left-translation invariance (stationarity) of the composed Fourier-feature NTK. -/
@[simp]
theorem fourierFeatureNTK_add_left {d n : ℕ} (h : ℝ → ℝ) (B : Matrix (Fin n) (Fin d) ℝ)
    (z x x' : EuclideanSpace ℝ (Fin d)) :
    fourierFeatureNTK h B (z + x) (z + x') = fourierFeatureNTK h B x x' := by
  rw [fourierFeatureNTK_eq_cos_diff, fourierFeatureNTK_eq_cos_diff, add_sub_add_left_eq_sub]

end StationaryNTK

section GaussianExpectationAndBandwidth

/-- Exact expectation of a single Fourier-feature cosine inner-product term when `B` has mutually
independent entries distributed as `gaussianReal 0 (σ_std ^ 2)`:
`𝔼[cos(2π (B (x - x'))_i)] = exp(-2 π^2 σ_std^2 ‖x - x'‖^2)`. -/
theorem integral_cos_fourierFeature_gaussian {α : Type*} [MeasurableSpace α]
    {P : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure P]
    {d n : ℕ} {σ_std : ℝ} {B : α → Matrix (Fin n) (Fin d) ℝ}
    (h_meas : ∀ i j, AEMeasurable (fun a ↦ B a i j) P)
    (h_indep : ProbabilityTheory.iIndepFun (fun p : Fin n × Fin d ↦ fun a ↦ B a p.1 p.2) P)
    (h_law : ∀ i j, MeasureTheory.Measure.map (fun a ↦ B a i j) P =
      ProbabilityTheory.gaussianReal 0 ⟨σ_std ^ 2, sq_nonneg σ_std⟩)
    (i : Fin n) (x x' : EuclideanSpace ℝ (Fin d)) :
    ∫ a, Real.cos (2 * Real.pi * ∑ j : Fin d, B a i j * (x - x').ofLp j) ∂P =
      Real.exp (-2 * Real.pi ^ 2 * σ_std ^ 2 * ‖x - x'‖ ^ 2) := by
  let t : Fin d → ℝ := fun j ↦ 2 * Real.pi * (x - x').ofLp j
  let f : Fin d → ℝ → ℂ := fun j z ↦ Complex.exp (↑(t j) * ↑z * Complex.I)
  have hcos_eq : ∀ a : α,
      Real.cos (2 * Real.pi * ∑ j : Fin d, B a i j * (x - x').ofLp j) =
        (∏ j : Fin d, f j (B a i j)).re := by
    intro a
    have harg : (↑(2 * Real.pi * ∑ j : Fin d, B a i j * (x - x').ofLp j) : ℂ) * Complex.I =
        ∑ j : Fin d, ↑(t j) * ↑(B a i j) * Complex.I := by
      push_cast [t, Finset.mul_sum]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← Complex.exp_ofReal_mul_I_re, harg, Complex.exp_sum]
  simp_rw [hcos_eq]
  have hf_cont : ∀ j : Fin d, Continuous (f j) := fun j ↦ by
    dsimp [f]
    fun_prop
  have hprod_aesm : MeasureTheory.AEStronglyMeasurable
      (fun a ↦ ∏ j : Fin d, f j (B a i j)) P := by
    refine Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦ ?_
    exact (hf_cont j).comp_aestronglyMeasurable (h_meas i j).aestronglyMeasurable
  have hprod_int : MeasureTheory.Integrable (fun a ↦ ∏ j : Fin d, f j (B a i j)) P := by
    refine MeasureTheory.Integrable.of_bound hprod_aesm 1 (Filter.Eventually.of_forall fun a ↦ ?_)
    rw [norm_prod]
    have hnorm1 : ∀ j : Fin d, ‖f j (B a i j)‖ = 1 := fun j ↦ by
      dsimp [f]
      rw [show (↑(t j) : ℂ) * ↑(B a i j) = ↑(t j * B a i j) by push_cast; rfl]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [hnorm1]
  have hre : ∫ a, (∏ j : Fin d, f j (B a i j)).re ∂P =
      (∫ a, ∏ j : Fin d, f j (B a i j) ∂P).re :=
    Complex.reCLM.integral_comp_comm hprod_int
  rw [hre]
  have hrow_indep : ProbabilityTheory.iIndepFun (fun j : Fin d ↦ fun a ↦ B a i j) P :=
    h_indep.precomp (g := fun j : Fin d ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  rw [hrow_indep.integral_fun_prod_comp (h_meas i) (fun j ↦ (hf_cont j).aestronglyMeasurable)]
  let v : ℝ≥0 := ⟨σ_std ^ 2, sq_nonneg σ_std⟩
  have hv : (v : ℝ) = σ_std ^ 2 := rfl
  have h1d : ∀ j : Fin d, ∫ a, f j (B a i j) ∂P =
      (Real.exp (-2 * Real.pi ^ 2 * σ_std ^ 2 * ((x - x').ofLp j) ^ 2) : ℂ) := by
    intro j
    rw [← MeasureTheory.integral_map (h_meas i j) (hf_cont j).aestronglyMeasurable]
    change (∫ z, Complex.exp (↑(t j) * ↑z * Complex.I) ∂(P.map (fun a ↦ B a i j))) = _
    rw [← MeasureTheory.charFun_apply_real, h_law i j]
    change MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 v) (t j) = _
    rw [ProbabilityTheory.charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    simp only [t, hv]
    push_cast
    ring
  simp_rw [h1d, ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq (x - x'), Complex.ofReal_re]

/-- Exact unnormalized expectation of the Euclidean inner product of Gaussian random Fourier
feature vectors: `𝔼[⟪γ(x), γ(x')⟫_ℝ] = n * exp(-2 π^2 σ_std^2 ‖x - x'‖^2)`. -/
theorem integral_inner_fourierFeatureMap_gaussian {α : Type*} [MeasurableSpace α]
    {P : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure P]
    {d n : ℕ} {σ_std : ℝ} {B : α → Matrix (Fin n) (Fin d) ℝ}
    (h_meas : ∀ i j, AEMeasurable (fun a ↦ B a i j) P)
    (h_indep : ProbabilityTheory.iIndepFun (fun p : Fin n × Fin d ↦ fun a ↦ B a p.1 p.2) P)
    (h_law : ∀ i j, MeasureTheory.Measure.map (fun a ↦ B a i j) P =
      ProbabilityTheory.gaussianReal 0 ⟨σ_std ^ 2, sq_nonneg σ_std⟩)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    ∫ a, ⟪fourierFeatureMap (B a) x, fourierFeatureMap (B a) x'⟫_ℝ ∂P =
      (n : ℝ) * Real.exp (-2 * Real.pi ^ 2 * σ_std ^ 2 * ‖x - x'‖ ^ 2) := by
  simp_rw [inner_fourierFeatureMap]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      MeasureTheory.Integrable
        (fun a ↦ Real.cos (2 * Real.pi * ∑ j : Fin d, B a i j * (x - x').ofLp j)) P := by
    intro i _
    have haesm : MeasureTheory.AEStronglyMeasurable
        (fun a ↦ Real.cos (2 * Real.pi * ∑ j : Fin d, B a i j * (x - x').ofLp j)) P := by
      have hsum : AEMeasurable (fun a ↦ ∑ j : Fin d, B a i j * (x - x').ofLp j) P :=
        Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (h_meas i j).mul_const _
      exact Real.continuous_cos.comp_aestronglyMeasurable
        (hsum.const_mul (2 * Real.pi)).aestronglyMeasurable
    exact MeasureTheory.Integrable.of_bound haesm 1
      (Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _)
  rw [MeasureTheory.integral_finsetSum Finset.univ hint]
  simp_rw [integral_cos_fourierFeature_gaussian h_meas h_indep h_law _ x x']
  simp

/-- Exact normalized expectation of the Gaussian random Fourier feature inner product for positive
feature count `[NeZero n]` (Bochner's theorem for the Gaussian radial basis kernel):
`𝔼[(1 / n) * ⟪γ(x), γ(x')⟫_ℝ] = exp(-2 π^2 σ_std^2 ‖x - x'‖^2)`. -/
theorem integral_normalized_inner_fourierFeatureMap_gaussian {α : Type*} [MeasurableSpace α]
    {P : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure P]
    {d n : ℕ} [NeZero n] {σ_std : ℝ} {B : α → Matrix (Fin n) (Fin d) ℝ}
    (h_meas : ∀ i j, AEMeasurable (fun a ↦ B a i j) P)
    (h_indep : ProbabilityTheory.iIndepFun (fun p : Fin n × Fin d ↦ fun a ↦ B a p.1 p.2) P)
    (h_law : ∀ i j, MeasureTheory.Measure.map (fun a ↦ B a i j) P =
      ProbabilityTheory.gaussianReal 0 ⟨σ_std ^ 2, sq_nonneg σ_std⟩)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    ∫ a, (1 / (n : ℝ)) * ⟪fourierFeatureMap (B a) x, fourierFeatureMap (B a) x'⟫_ℝ ∂P =
      Real.exp (-2 * Real.pi ^ 2 * σ_std ^ 2 * ‖x - x'‖ ^ 2) := by
  rw [MeasureTheory.integral_const_mul,
    integral_inner_fourierFeatureMap_gaussian h_meas h_indep h_law x x']
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn]

/-- Canonical product-measure inhabitation witness: for any dimensions `n, d : ℕ` and standard
deviation parameter `σ_std : ℝ`, the product space `(Fin n × Fin d) → ℝ` equipped with independent
`gaussianReal 0 (σ_std ^ 2)` marginals realizes a random matrix `B` jointly satisfying all
hypotheses of `integral_cos_fourierFeature_gaussian` and
`integral_normalized_inner_fourierFeatureMap_gaussian`. -/
theorem exists_gaussian_fourierFeature_matrix (n d : ℕ) (σ_std : ℝ) :
    ∃ (P : MeasureTheory.Measure ((Fin n × Fin d) → ℝ))
      (B : ((Fin n × Fin d) → ℝ) → Matrix (Fin n) (Fin d) ℝ),
      MeasureTheory.IsProbabilityMeasure P ∧
      (∀ i j, AEMeasurable (fun a ↦ B a i j) P) ∧
      ProbabilityTheory.iIndepFun (fun p : Fin n × Fin d ↦ fun a ↦ B a p.1 p.2) P ∧
      (∀ i j, MeasureTheory.Measure.map (fun a ↦ B a i j) P =
        ProbabilityTheory.gaussianReal 0 ⟨σ_std ^ 2, sq_nonneg σ_std⟩) := by
  let v : ℝ≥0 := ⟨σ_std ^ 2, sq_nonneg σ_std⟩
  refine ⟨MeasureTheory.Measure.pi fun _ : Fin n × Fin d ↦
      ProbabilityTheory.gaussianReal 0 v,
    fun a ↦ Matrix.of fun i j ↦ a (i, j), inferInstance, ?_, ?_, ?_⟩
  · intro i j
    exact (measurable_pi_apply (i, j)).aemeasurable
  · simpa using
      (ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Fin n × Fin d ↦ ProbabilityTheory.gaussianReal 0 v)
        (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id))
  · intro i j
    simpa [v] using
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin n × Fin d ↦ ProbabilityTheory.gaussianReal 0 v) (i, j)).map_eq

/-- Bandwidth tuning monotonicity: for any two distinct inputs `x ≠ x'`, increasing the Gaussian
standard deviation `0 ≤ s₁ < s₂` strictly decreases the expected Gaussian Fourier-feature kernel
value `exp(-2 π^2 s^2 ‖x - x'‖^2)` (narrowing the kernel width as `σ_std` grows). -/
theorem exp_fourierFeature_strictAnti_sigma {d : ℕ} {x x' : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ x') {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : s₁ < s₂) :
    Real.exp (-2 * Real.pi ^ 2 * s₂ ^ 2 * ‖x - x'‖ ^ 2) <
      Real.exp (-2 * Real.pi ^ 2 * s₁ ^ 2 * ‖x - x'‖ ^ 2) := by
  apply Real.exp_lt_exp.mpr
  have hnorm_pos : 0 < ‖x - x'‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hpi_pos : 0 < 2 * Real.pi ^ 2 := by positivity
  have hsq : s₁ ^ 2 < s₂ ^ 2 := pow_lt_pow_left₀ hs₂ hs₁ two_ne_zero
  have hmul : (2 * Real.pi ^ 2 * ‖x - x'‖ ^ 2) * s₁ ^ 2 <
      (2 * Real.pi ^ 2 * ‖x - x'‖ ^ 2) * s₂ ^ 2 :=
    mul_lt_mul_of_pos_left hsq (mul_pos hpi_pos hnorm_pos)
  linarith

/-- On `Set.Ici 0`, the expected Gaussian Fourier-feature kernel `s ↦ exp(-2 π^2 s^2 ‖x - x'‖^2)`
is `StrictAntiOn` whenever `x ≠ x'`. -/
theorem strictAntiOn_exp_fourierFeature_sigma {d : ℕ} {x x' : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ x') :
    StrictAntiOn (fun s : ℝ ↦ Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * ‖x - x'‖ ^ 2))
      (Set.Ici 0) :=
  fun _ hs₁ _ _ hlt ↦ exp_fourierFeature_strictAnti_sigma hx hs₁ hlt

/-- Large-`σ_std` narrow-kernel limit: for any distinct points `x ≠ x'`, the expected Gaussian
Fourier-feature kernel `exp(-2 π^2 s^2 ‖x - x'‖^2)` decays to `0` as `s → +∞`. -/
theorem tendsto_exp_fourierFeature_atTop {d : ℕ} {x x' : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ x') :
    Filter.Tendsto (fun s : ℝ ↦ Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * ‖x - x'‖ ^ 2))
      Filter.atTop (nhds 0) := by
  have hc_pos : 0 < 2 * Real.pi ^ 2 * ‖x - x'‖ ^ 2 := by
    have hnorm_pos : 0 < ‖x - x'‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    positivity
  have hsq : Filter.Tendsto (fun s : ℝ ↦ s ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop two_ne_zero
  have hmul : Filter.Tendsto
      (fun s : ℝ ↦ (2 * Real.pi ^ 2 * ‖x - x'‖ ^ 2) * s ^ 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos hsq
  have hneg : Filter.Tendsto
      (fun s : ℝ ↦ -2 * Real.pi ^ 2 * s ^ 2 * ‖x - x'‖ ^ 2) Filter.atTop Filter.atBot := by
    have h1 := Filter.tendsto_neg_atTop_atBot.comp hmul
    refine h1.congr fun s ↦ ?_
    dsimp
    ring
  exact Real.tendsto_exp_atBot.comp hneg

/-- Unconditional joint non-vacuity witness instantiating the Gaussian Fourier feature matrix
existence, normalized kernel expectation, bandwidth monotonicity (`s₁ = 1 < s₂ = 2`), and
large-bandwidth decay on `(n, d) = (2, 2)` and `x ≠ x'`. -/
theorem witness_gaussian_fourierFeature_kernel :
    ∃ (x x' : EuclideanSpace ℝ (Fin 2))
      (P : MeasureTheory.Measure ((Fin 2 × Fin 2) → ℝ))
      (B : ((Fin 2 × Fin 2) → ℝ) → Matrix (Fin 2) (Fin 2) ℝ),
      x ≠ x' ∧
      MeasureTheory.IsProbabilityMeasure P ∧
      (∀ i j, AEMeasurable (fun a ↦ B a i j) P) ∧
      ProbabilityTheory.iIndepFun (fun p : Fin 2 × Fin 2 ↦ fun a ↦ B a p.1 p.2) P ∧
      (∀ i j, MeasureTheory.Measure.map (fun a ↦ B a i j) P =
        ProbabilityTheory.gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) ∧
      (∫ a, (1 / (2 : ℝ)) * ⟪fourierFeatureMap (B a) x, fourierFeatureMap (B a) x'⟫_ℝ ∂P =
        Real.exp (-2 * Real.pi ^ 2 * (1 : ℝ) ^ 2 * ‖x - x'‖ ^ 2)) ∧
      (Real.exp (-2 * Real.pi ^ 2 * (2 : ℝ) ^ 2 * ‖x - x'‖ ^ 2) <
        Real.exp (-2 * Real.pi ^ 2 * (1 : ℝ) ^ 2 * ‖x - x'‖ ^ 2)) ∧
      Filter.Tendsto (fun s : ℝ ↦ Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * ‖x - x'‖ ^ 2))
        Filter.atTop (nhds 0) := by
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hx : x ≠ x' := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num [x, x'] at h0
  obtain ⟨P, B, hP, hmeas, hindep, hlaw⟩ := exists_gaussian_fourierFeature_matrix 2 2 1
  have : MeasureTheory.IsProbabilityMeasure P := hP
  exact ⟨x, x', P, B, hx, hP, hmeas, hindep, hlaw,
    integral_normalized_inner_fourierFeatureMap_gaussian hmeas hindep hlaw x x',
    exp_fourierFeature_strictAnti_sigma hx zero_le_one one_lt_two,
    tendsto_exp_fourierFeature_atTop hx⟩

end GaussianExpectationAndBandwidth

end Papers.arxiv_2301_13146

end
