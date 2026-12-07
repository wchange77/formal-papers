module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Hariz, Sina Ober-Blöbaum, Fernando
   Jimenez, "On Runge-Kutta convolution quadrature based fractional variational integrators",
   arXiv:2510.11082 (v1), https://arxiv.org/abs/2510.11082. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Papers.arxiv_2510_11082.DiscreteMechanics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Galerkin Variational Methods and Multi-Node Discrete Hamilton's Principle

Formalization of Section 2.3 ("Galerkin Variational Methods") of Belgacem, Ober-Blöbaum, and
Jiménez (`arXiv:2510.11082v1`), developing `(s + 1)`-node polynomial trajectory reconstruction,
quadrature-discretized Galerkin Lagrangians, Galerkin discrete Euler–Lagrange equations,
partial gradient calculus, and concrete non-vacuity / sharpness witnesses.

## Main declarations

* Local polynomial trajectory & discrete Lagrangian (Section 2.3):
  `Papers.«arxiv-2510.11082».galerkinLocalCurve`,
  `Papers.«arxiv-2510.11082».galerkinLocalCurve_node`,
  `Papers.«arxiv-2510.11082».deriv_galerkinLocalCurve`,
  `Papers.«arxiv-2510.11082».IsGalerkinContinuous`,
  `Papers.«arxiv-2510.11082».IsGalerkinFixedEndpoint`,
  `Papers.«arxiv-2510.11082».galerkinExactDiscreteLagrangian`,
  `Papers.«arxiv-2510.11082».galerkinDiscreteLagrangian`.
* Multi-node Galerkin action & discrete Hamilton's principle:
  `Papers.«arxiv-2510.11082».galerkinActionSum`,
  `Papers.«arxiv-2510.11082».galerkinPartialFDeriv`,
  `Papers.«arxiv-2510.11082».galerkinPartialGrad`,
  `Papers.«arxiv-2510.11082».sum_galerkinContinuous_split`,
  `Papers.«arxiv-2510.11082».sum_inner_galerkinContinuous_split`,
  `Papers.«arxiv-2510.11082».hasDerivAt_galerkinActionSum_raw`,
  `Papers.«arxiv-2510.11082».hasDerivAt_galerkinActionSum`,
  `Papers.«arxiv-2510.11082».IsGalerkinEulerLagrange`,
  `Papers.«arxiv-2510.11082».isStationary_galerkinActionSum_iff`,
  `Papers.«arxiv-2510.11082».isStationary_galerkinActionSum_iff_grad`,
  `Papers.«arxiv-2510.11082».differentiable_galerkinDiscreteLagrangian`,
  `Papers.«arxiv-2510.11082».galerkinPartialGrad_galerkinDiscreteLagrangian`.
* Non-vacuity and sharpness witnesses:
  `Papers.«arxiv-2510.11082».exists_galerkin_s_two_witness_euclidean_two`,
  `Papers.«arxiv-2510.11082».not_isStationary_galerkinActionSum_of_panel_zero_nonzero`.

## Source correspondence

Read against `main_RKCQ.tex` (`arXiv:2510.11082v1`), Section 2.3
(`\label{HO-Action}`, `\label{Polynomials}`, `\label{QuadforL_d}`, `\label{DiscLag}`,
lines 224–262). See `README.md` (`Formalization Notes`) for the index-range note on the
interior-stage equations.
-/

@[expose] public section

namespace Papers.arxiv_2510_11082

open ContinuousLinearMap Filter Function MeasureTheory Set VariationalIntegrator
open scoped ContDiff Interval InnerProductSpace Polynomial Topology

private theorem hasFDerivAt_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c x : E) :
    HasFDerivAt (fun u : E ↦ (1 / 2 : ℝ) * ‖u - c‖ ^ 2) (innerSL ℝ (x - c)) x := by
  have hsub : HasFDerivAt (fun u : E ↦ u - c) (ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const c x)).congr_fderiv (sub_zero _)
  have hns : HasFDerivAt (fun u : E ↦ ‖u - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - c)) x := by
    simpa only [real_inner_self_eq_norm_sq] using (hsub.inner ℝ hsub).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
          real_inner_comm]
        ring)
  simpa [smul_smul] using hns.const_mul (1 / 2 : ℝ)

/-! ### 1. Galerkin Local Polynomial Trajectories and Discrete Lagrangians -/

section GalerkinLocalCurve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local Galerkin polynomial trajectory `q_d(τ; k) = ∑ ν, ℓ_ν(τ / h) • q_k^ν` on `[0, h]`, guarded
to `qk 0` when `h = 0`. -/
noncomputable def galerkinLocalCurve {s : ℕ} (nodes : Fin (s + 1) → ℝ) (h : ℝ)
    (qk : Fin (s + 1) → E) (τ : ℝ) : E :=
  if h = 0 then qk 0 else Lagrange.nodalReconstruct nodes qk (τ / h)

/-- Unfolding lemma for `galerkinLocalCurve`. -/
theorem galerkinLocalCurve_def {s : ℕ} (nodes : Fin (s + 1) → ℝ) (h : ℝ)
    (qk : Fin (s + 1) → E) (τ : ℝ) :
    galerkinLocalCurve nodes h qk τ =
      if h = 0 then qk 0 else Lagrange.nodalReconstruct nodes qk (τ / h) := rfl

@[simp, grind =] theorem galerkinLocalCurve_zero_step {s : ℕ} (nodes : Fin (s + 1) → ℝ)
    (qk : Fin (s + 1) → E) (τ : ℝ) : galerkinLocalCurve nodes 0 qk τ = qk 0 := by
  simp [galerkinLocalCurve_def]

@[simp, grind =] theorem galerkinLocalCurve_of_ne_zero {s : ℕ} (nodes : Fin (s + 1) → ℝ) {h : ℝ}
    (hh : h ≠ 0) (qk : Fin (s + 1) → E) (τ : ℝ) :
    galerkinLocalCurve nodes h qk τ = Lagrange.nodalReconstruct nodes qk (τ / h) := by
  simp [galerkinLocalCurve_def, hh]

/-- Explicit Lagrange basis expansion `∑ ν, ℓ_ν(τ / h) • q_k^ν` when `h ≠ 0`. -/
theorem galerkinLocalCurve_eq_sum {s : ℕ} (nodes : Fin (s + 1) → ℝ) {h : ℝ} (hh : h ≠ 0)
    (qk : Fin (s + 1) → E) (τ : ℝ) :
    galerkinLocalCurve nodes h qk τ =
      ∑ ν : Fin (s + 1), (Lagrange.basis Finset.univ nodes ν).eval (τ / h) • qk ν := by
  rw [galerkinLocalCurve_of_ne_zero nodes hh, Lagrange.nodalReconstruct_apply]

/-- Evaluation of `galerkinLocalCurve` at a scaled abscissa `c * h` (`h ≠ 0`). -/
theorem galerkinLocalCurve_quadNode {s : ℕ} (nodes : Fin (s + 1) → ℝ) {h : ℝ} (hh : h ≠ 0)
    (qk : Fin (s + 1) → E) (c : ℝ) :
    galerkinLocalCurve nodes h qk (c * h) = Lagrange.nodalReconstruct nodes qk c := by
  rw [galerkinLocalCurve_of_ne_zero nodes hh, mul_div_cancel_right₀ c hh]

/-- Exact nodal interpolation: for `h ≠ 0` and injective `nodes`,
`galerkinLocalCurve nodes h qk (nodes ν * h) = qk ν`. -/
theorem galerkinLocalCurve_node {s : ℕ} {nodes : Fin (s + 1) → ℝ} {h : ℝ} (hh : h ≠ 0)
    (hnodes : Function.Injective nodes) (qk : Fin (s + 1) → E) (ν : Fin (s + 1)) :
    galerkinLocalCurve nodes h qk (nodes ν * h) = qk ν := by
  rw [galerkinLocalCurve_quadNode nodes hh, Lagrange.nodalReconstruct_node hnodes]

/-- Left-endpoint value `galerkinLocalCurve nodes h qk 0 = qk 0` when `nodes 0 = 0`. -/
theorem galerkinLocalCurve_zero_time {s : ℕ} {nodes : Fin (s + 1) → ℝ}
    (hnodes : Function.Injective nodes) (hd0 : nodes 0 = 0) (h : ℝ) (qk : Fin (s + 1) → E) :
    galerkinLocalCurve nodes h qk 0 = qk 0 := by
  by_cases hh : h = 0
  · subst hh; simp
  · simpa [hd0] using galerkinLocalCurve_node hh hnodes qk 0

/-- Right-endpoint value `galerkinLocalCurve nodes h qk h = qk (Fin.last s)` when `h ≠ 0` and
`nodes (Fin.last s) = 1`. -/
theorem galerkinLocalCurve_step {s : ℕ} {nodes : Fin (s + 1) → ℝ} {h : ℝ} (hh : h ≠ 0)
    (hnodes : Function.Injective nodes) (hds : nodes (Fin.last s) = 1) (qk : Fin (s + 1) → E) :
    galerkinLocalCurve nodes h qk h = qk (Fin.last s) := by
  simpa [hds] using galerkinLocalCurve_node hh hnodes qk (Fin.last s)

/-- `galerkinLocalCurve` is `C^n` in time `τ` for every smoothness order `n`. -/
theorem contDiff_galerkinLocalCurve {s : ℕ} (nodes : Fin (s + 1) → ℝ) (h : ℝ)
    (qk : Fin (s + 1) → E) (n : WithTop ℕ∞) :
    ContDiff ℝ n (galerkinLocalCurve nodes h qk) := by
  by_cases hh : h = 0
  · subst hh
    have heq : galerkinLocalCurve nodes 0 qk = fun _ ↦ qk 0 := by ext; simp
    rw [heq]; exact contDiff_const
  · have heq : galerkinLocalCurve nodes h qk =
        fun τ ↦ Lagrange.nodalReconstruct nodes qk (τ / h) := by
      ext τ; exact galerkinLocalCurve_of_ne_zero nodes hh qk τ
    rw [heq]; exact (Lagrange.contDiff_nodalReconstruct nodes qk n).comp (contDiff_id.div_const h)

/-- Exact time derivative (`HasDerivAt`) of `galerkinLocalCurve` when `h ≠ 0`. -/
theorem hasDerivAt_galerkinLocalCurve {s : ℕ} (nodes : Fin (s + 1) → ℝ) {h : ℝ} (hh : h ≠ 0)
    (qk : Fin (s + 1) → E) (τ : ℝ) :
    HasDerivAt (galerkinLocalCurve nodes h qk)
      (h⁻¹ • ∑ ν : Fin (s + 1),
        (Lagrange.basis Finset.univ nodes ν).derivative.eval (τ / h) • qk ν) τ := by
  let g : ℝ → ℝ := fun t ↦ t * h⁻¹
  have heq : galerkinLocalCurve nodes h qk = fun t ↦ Lagrange.nodalReconstruct nodes qk (g t) := by
    ext t; simp [galerkinLocalCurve_of_ne_zero nodes hh, g, div_eq_mul_inv]
  rw [heq]
  have hg : HasDerivAt g h⁻¹ τ := by simpa [g] using (hasDerivAt_id τ).mul_const h⁻¹
  simpa [Function.comp_def, g, div_eq_mul_inv] using
    (Lagrange.hasDerivAt_nodalReconstruct nodes qk (g τ)).scomp τ hg

/-- Exact time derivative formula `deriv (galerkinLocalCurve nodes h qk) τ` when `h ≠ 0`. -/
theorem deriv_galerkinLocalCurve {s : ℕ} (nodes : Fin (s + 1) → ℝ) {h : ℝ} (hh : h ≠ 0)
    (qk : Fin (s + 1) → E) (τ : ℝ) :
    deriv (galerkinLocalCurve nodes h qk) τ =
      h⁻¹ • ∑ ν : Fin (s + 1),
        (Lagrange.basis Finset.univ nodes ν).derivative.eval (τ / h) • qk ν :=
  (hasDerivAt_galerkinLocalCurve nodes hh qk τ).deriv

@[simp, grind =] theorem deriv_galerkinLocalCurve_zero_step {s : ℕ} (nodes : Fin (s + 1) → ℝ)
    (qk : Fin (s + 1) → E) (τ : ℝ) : deriv (galerkinLocalCurve nodes 0 qk) τ = 0 := by
  have heq : galerkinLocalCurve nodes 0 qk = fun _ ↦ qk 0 := by ext; simp
  rw [heq, deriv_const]

/-- Evaluation of `deriv (galerkinLocalCurve nodes h qk)` at a scaled abscissa `c * h` (`h ≠ 0`). -/
theorem deriv_galerkinLocalCurve_quadNode {s : ℕ} (nodes : Fin (s + 1) → ℝ) {h : ℝ} (hh : h ≠ 0)
    (qk : Fin (s + 1) → E) (c : ℝ) :
    deriv (galerkinLocalCurve nodes h qk) (c * h) =
      h⁻¹ • ∑ ν : Fin (s + 1),
        (Lagrange.basis Finset.univ nodes ν).derivative.eval c • qk ν := by
  rw [deriv_galerkinLocalCurve nodes hh, mul_div_cancel_right₀ c hh]
end GalerkinLocalCurve

section GalerkinContinuityAndLagrangian

/-- Global inter-element continuity condition `q_k^s = q_{k+1}^0` at shared main nodes. -/
def IsGalerkinContinuous {E : Type*} {N s : ℕ} (q : Fin N → Fin (s + 1) → E) : Prop :=
  ∀ (k : Fin N) (hk : k.1 + 1 < N), q k (Fin.last s) = q ⟨k.1 + 1, hk⟩ 0

/-- Unfolding lemma for `IsGalerkinContinuous`. -/
theorem isGalerkinContinuous_def {E : Type*} {N s : ℕ} (q : Fin N → Fin (s + 1) → E) :
    IsGalerkinContinuous q =
      (∀ (k : Fin N) (hk : k.1 + 1 < N), q k (Fin.last s) = q ⟨k.1 + 1, hk⟩ 0) := rfl

@[simp, grind =] theorem isGalerkinContinuous_iff {E : Type*} {N s : ℕ}
    {q : Fin N → Fin (s + 1) → E} :
    IsGalerkinContinuous q ↔
      ∀ (k : Fin N) (hk : k.1 + 1 < N), q k (Fin.last s) = q ⟨k.1 + 1, hk⟩ 0 := Iff.rfl

/-- Piecewise polynomial continuity at shared junctions for Lobatto control nodes (`nodes 0 = 0`,
`nodes (Fin.last s) = 1`) and `h ≠ 0`. -/
theorem galerkinLocalCurve_junction_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N s : ℕ} {nodes : Fin (s + 1) → ℝ} {h : ℝ} (hh : h ≠ 0) (hnodes : Function.Injective nodes)
    (hd0 : nodes 0 = 0) (hds : nodes (Fin.last s) = 1) {q : Fin N → Fin (s + 1) → E}
    (hq : IsGalerkinContinuous q) (k : Fin N) (hk : k.1 + 1 < N) :
    galerkinLocalCurve nodes h (q k) h = galerkinLocalCurve nodes h (q ⟨k.1 + 1, hk⟩) 0 := by
  rw [galerkinLocalCurve_step hh hnodes hds, galerkinLocalCurve_zero_time hnodes hd0, hq k hk]

/-- Admissible fixed-endpoint Galerkin variation `δq`: continuous across shared main nodes and
vanishing at the initial and final boundary endpoints (`δq_0^0 = 0`, `δq_{N-1}^s = 0`). -/
def IsGalerkinFixedEndpoint {E : Type*} [Zero E] {N s : ℕ}
    (δq : Fin N → Fin (s + 1) → E) : Prop :=
  IsGalerkinContinuous δq ∧
    (∀ hN : 0 < N, δq ⟨0, hN⟩ 0 = 0) ∧
    (∀ hN : 0 < N, δq ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ (Fin.last s) = 0)

/-- Unfolding lemma for `IsGalerkinFixedEndpoint`. -/
theorem isGalerkinFixedEndpoint_def {E : Type*} [Zero E] {N s : ℕ}
    (δq : Fin N → Fin (s + 1) → E) :
    IsGalerkinFixedEndpoint δq = (IsGalerkinContinuous δq ∧
      (∀ hN : 0 < N, δq ⟨0, hN⟩ 0 = 0) ∧
      (∀ hN : 0 < N, δq ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ (Fin.last s) = 0)) := rfl

@[simp, grind =] theorem isGalerkinFixedEndpoint_iff {E : Type*} [Zero E] {N s : ℕ}
    {δq : Fin N → Fin (s + 1) → E} :
    IsGalerkinFixedEndpoint δq ↔ IsGalerkinContinuous δq ∧
      (∀ hN : 0 < N, δq ⟨0, hN⟩ 0 = 0) ∧
      (∀ hN : 0 < N, δq ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ (Fin.last s) = 0) := Iff.rfl

theorem isGalerkinFixedEndpoint_succ_iff {E : Type*} [Zero E] {N s : ℕ}
    {δq : Fin (N + 1) → Fin (s + 1) → E} :
    IsGalerkinFixedEndpoint δq ↔
      IsGalerkinContinuous δq ∧ δq 0 0 = 0 ∧ δq (Fin.last N) (Fin.last s) = 0 := by
  rw [isGalerkinFixedEndpoint_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h0, hN⟩ ↦ ⟨h0 (Nat.succ_pos N), hN (Nat.succ_pos N)⟩,
    fun ⟨h0, hN⟩ ↦ ⟨fun _ ↦ h0, fun _ ↦ hN⟩⟩

/-- The zero variation is an admissible fixed-endpoint Galerkin variation. -/
theorem isGalerkinFixedEndpoint_zero {E : Type*} [Zero E] {N s : ℕ} :
    IsGalerkinFixedEndpoint (0 : Fin N → Fin (s + 1) → E) :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Pointwise sum of fixed-endpoint Galerkin variations is a fixed-endpoint Galerkin variation. -/
theorem IsGalerkinFixedEndpoint.add {E : Type*} [AddZeroClass E] {N s : ℕ}
    {δq₁ δq₂ : Fin N → Fin (s + 1) → E} (h₁ : IsGalerkinFixedEndpoint δq₁)
    (h₂ : IsGalerkinFixedEndpoint δq₂) : IsGalerkinFixedEndpoint (δq₁ + δq₂) :=
  ⟨fun k hk ↦ by simp [h₁.1 k hk, h₂.1 k hk], fun hN ↦ by simp [h₁.2.1 hN, h₂.2.1 hN],
   fun hN ↦ by simp [h₁.2.2 hN, h₂.2.2 hN]⟩

/-- Scalar multiple of a fixed-endpoint Galerkin variation is a fixed-endpoint Galerkin
variation. -/
theorem IsGalerkinFixedEndpoint.smul {R E : Type*} [Zero E] [SMulZeroClass R E] {N s : ℕ}
    {δq : Fin N → Fin (s + 1) → E} (h : IsGalerkinFixedEndpoint δq) (c : R) :
    IsGalerkinFixedEndpoint (c • δq) :=
  ⟨fun k hk ↦ by simp [h.1 k hk], fun hN ↦ by simp [h.2.1 hN], fun hN ↦ by simp [h.2.2 hN]⟩

section SubintervalActions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact subinterval Galerkin action integral `∫ τ in 0..h, L(q_d(τ; k), q_d'(τ; k))`. -/
noncomputable def galerkinExactDiscreteLagrangian {s : ℕ} (L : E × E → ℝ)
    (nodes : Fin (s + 1) → ℝ) (h : ℝ) (qk : Fin (s + 1) → E) : ℝ :=
  ∫ τ in (0 : ℝ)..h,
    L (galerkinLocalCurve nodes h qk τ, deriv (galerkinLocalCurve nodes h qk) τ)

/-- Unfolding lemma for `galerkinExactDiscreteLagrangian`. -/
theorem galerkinExactDiscreteLagrangian_def {s : ℕ} (L : E × E → ℝ)
    (nodes : Fin (s + 1) → ℝ) (h : ℝ) (qk : Fin (s + 1) → E) :
    galerkinExactDiscreteLagrangian L nodes h qk = ∫ τ in (0 : ℝ)..h,
      L (galerkinLocalCurve nodes h qk τ, deriv (galerkinLocalCurve nodes h qk) τ) := rfl

/-- For `0 ≤ h`, `galerkinExactDiscreteLagrangian` agrees with `autonomousAction` on
`galerkinLocalCurve nodes h qk`. -/
theorem galerkinExactDiscreteLagrangian_eq_autonomousAction {s : ℕ} (L : E × E → ℝ)
    (nodes : Fin (s + 1) → ℝ) {h : ℝ} (hh : 0 ≤ h) (qk : Fin (s + 1) → E) :
    galerkinExactDiscreteLagrangian L nodes h qk =
      autonomousAction L h (galerkinLocalCurve nodes h qk) := by
  rw [autonomousAction_eq_lagrangianAction L hh, TauCeti.lagrangianAction_def,
    galerkinExactDiscreteLagrangian_def]

/-- Quadrature-discretized `(s + 1)`-node Galerkin discrete Lagrangian
`L_d(q_k^0, ..., q_k^s) = h * ∑ i, b_i * L(q_d(c_i h; k), q_d'(c_i h; k))`. -/
noncomputable def galerkinDiscreteLagrangian {s r : ℕ} (L : E × E → ℝ)
    (nodes : Fin (s + 1) → ℝ) (b c : Fin r → ℝ) (h : ℝ) (qk : Fin (s + 1) → E) : ℝ :=
  h * ∑ i : Fin r,
    b i * L (galerkinLocalCurve nodes h qk (c i * h),
      deriv (galerkinLocalCurve nodes h qk) (c i * h))

/-- Unfolding lemma for `galerkinDiscreteLagrangian`. -/
theorem galerkinDiscreteLagrangian_def {s r : ℕ} (L : E × E → ℝ)
    (nodes : Fin (s + 1) → ℝ) (b c : Fin r → ℝ) (h : ℝ) (qk : Fin (s + 1) → E) :
    galerkinDiscreteLagrangian L nodes b c h qk = h * ∑ i : Fin r,
      b i * L (galerkinLocalCurve nodes h qk (c i * h),
        deriv (galerkinLocalCurve nodes h qk) (c i * h)) := rfl

@[simp, grind =] theorem galerkinDiscreteLagrangian_zero_step {s r : ℕ} (L : E × E → ℝ)
    (nodes : Fin (s + 1) → ℝ) (b c : Fin r → ℝ) (qk : Fin (s + 1) → E) :
    galerkinDiscreteLagrangian L nodes b c 0 qk = 0 := by simp [galerkinDiscreteLagrangian_def]

/-- Bridge expressing `galerkinDiscreteLagrangian` via `Quadrature.UnitRule.evalInterval`. -/
theorem galerkinDiscreteLagrangian_eq_evalInterval {s r : ℕ} (L : E × E → ℝ)
    (nodes : Fin (s + 1) → ℝ) (Q : Quadrature.UnitRule r) (h : ℝ) (qk : Fin (s + 1) → E) :
    galerkinDiscreteLagrangian L nodes Q.weights Q.nodes h qk =
      Q.evalInterval 0 h (fun τ ↦
        L (galerkinLocalCurve nodes h qk τ, deriv (galerkinLocalCurve nodes h qk) τ)) := by
  simp only [galerkinDiscreteLagrangian_def, Quadrature.UnitRule.evalInterval_apply, zero_add,
    smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_comm h (Q.nodes i)]
end SubintervalActions
end GalerkinContinuityAndLagrangian

/-! ### 2. Multi-Node Galerkin First Variation and Discrete Hamilton's Principle -/

section GalerkinActionAndStationarity

/-- General `(s + 1)`-node discrete action sum `∑ k : Fin N, Ld (q k)`. -/
def galerkinActionSum {E : Type*} {N s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (q : Fin N → Fin (s + 1) → E) : ℝ := ∑ k : Fin N, Ld (q k)

/-- Unfolding lemma for `galerkinActionSum`. -/
theorem galerkinActionSum_def {E : Type*} {N s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (q : Fin N → Fin (s + 1) → E) : galerkinActionSum Ld q = ∑ k : Fin N, Ld (q k) := rfl

@[simp, grind =] theorem galerkinActionSum_zero {E : Type*} {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (q : Fin 0 → Fin (s + 1) → E) : galerkinActionSum Ld q = 0 := by simp [galerkinActionSum_def]

/-- Splitting the final panel off `galerkinActionSum` on `N + 1` subintervals. -/
theorem galerkinActionSum_succ {E : Type*} {N s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (q : Fin (N + 1) → Fin (s + 1) → E) :
    galerkinActionSum Ld q =
      galerkinActionSum Ld (fun k ↦ q k.castSucc) + Ld (q (Fin.last N)) := by
  rw [galerkinActionSum_def, galerkinActionSum_def, Fin.sum_univ_castSucc]

section NormedGalerkin
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial Fréchet derivative `D_i L_d(q_k) ∈ E*` of `Ld` with respect to stage `q_k i`. -/
noncomputable def galerkinPartialFDeriv {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (qk : Fin (s + 1) → E) (i : Fin (s + 1)) : StrongDual ℝ E :=
  fderiv ℝ (fun x ↦ Ld (Function.update qk i x)) (qk i)

/-- Unfolding lemma for `galerkinPartialFDeriv`. -/
theorem galerkinPartialFDeriv_def {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (qk : Fin (s + 1) → E) (i : Fin (s + 1)) :
    galerkinPartialFDeriv Ld qk i = fderiv ℝ (fun x ↦ Ld (Function.update qk i x)) (qk i) := rfl

@[simp, grind =] theorem galerkinPartialFDeriv_apply {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (qk : Fin (s + 1) → E) (i : Fin (s + 1)) (v : E) :
    galerkinPartialFDeriv Ld qk i v =
      fderiv ℝ (fun x ↦ Ld (Function.update qk i x)) (qk i) v := rfl

private theorem hasFDerivAt_update_slot {s : ℕ} (qk : Fin (s + 1) → E) (i : Fin (s + 1)) :
    HasFDerivAt (fun x ↦ Function.update qk i x)
      (ContinuousLinearMap.single ℝ (fun _ : Fin (s + 1) ↦ E) i) (qk i) := by
  have heq : (fun x ↦ Function.update qk i x) =
      fun x ↦ qk + ContinuousLinearMap.single ℝ (fun _ : Fin (s + 1) ↦ E) i (x - qk i) := by
    ext x j; by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  rw [heq]
  simpa [sub_zero] using
    (((ContinuousLinearMap.single ℝ (fun _ : Fin (s + 1) ↦ E) i).hasFDerivAt.comp (qk i)
      ((hasFDerivAt_id (qk i)).sub (hasFDerivAt_const (qk i) (qk i)))).const_add qk)

/-- When `Ld` is differentiable at `qk`, `galerkinPartialFDeriv Ld qk i v` equals
`fderiv ℝ Ld qk (Pi.single i v)`. -/
theorem galerkinPartialFDeriv_eq_fderiv_single {s : ℕ} {Ld : (Fin (s + 1) → E) → ℝ}
    {qk : Fin (s + 1) → E} (hLd : DifferentiableAt ℝ Ld qk) (i : Fin (s + 1)) (v : E) :
    galerkinPartialFDeriv Ld qk i v = fderiv ℝ Ld qk (Pi.single i v) := by
  have hLd' : HasFDerivAt Ld (fderiv ℝ Ld qk) (Function.update qk i (qk i)) := by
    rw [Function.update_eq_self]; exact hLd.hasFDerivAt
  have hcomp : HasFDerivAt (fun x ↦ Ld (Function.update qk i x))
      ((fderiv ℝ Ld qk).comp (ContinuousLinearMap.single ℝ (fun _ : Fin (s + 1) ↦ E) i)) (qk i) :=
    hLd'.comp (qk i) (hasFDerivAt_update_slot qk i)
  rw [galerkinPartialFDeriv_apply, hcomp.fderiv]; rfl

/-- Total Fréchet derivative decomposition of `Ld` across all `s + 1` local stages. -/
theorem sum_galerkinPartialFDeriv_eq_fderiv {s : ℕ} {Ld : (Fin (s + 1) → E) → ℝ}
    {qk : Fin (s + 1) → E} (hLd : DifferentiableAt ℝ Ld qk) (δqk : Fin (s + 1) → E) :
    ∑ i : Fin (s + 1), galerkinPartialFDeriv Ld qk i (δqk i) = fderiv ℝ Ld qk δqk := by
  simp_rw [galerkinPartialFDeriv_eq_fderiv_single hLd, ← map_sum, Finset.univ_sum_single]

private theorem sum_fin_split_endpoints {M : Type*} [AddCommMonoid M] {s : ℕ} (hs : 1 ≤ s)
    (f : Fin (s + 1) → M) :
    (∑ i : Fin (s + 1), f i) =
      f 0 + (∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s), f i) +
        f (Fin.last s) := by
  have h0l : (0 : Fin (s + 1)) ≠ Fin.last s := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hv; omega
  have hs1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin (s + 1)))).symm
  have hs2 := (Finset.add_sum_erase (Finset.univ.erase (0 : Fin (s + 1))) f
    (Finset.mem_erase.mpr ⟨h0l.symm, Finset.mem_univ _⟩)).symm
  have hfilt : (Finset.univ.erase (0 : Fin (s + 1))).erase (Fin.last s) =
      Finset.univ.filter (fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    refine ⟨fun ⟨hil, hi0⟩ ↦ ?_, fun ⟨hi0, his⟩ ↦
      ⟨fun h ↦ his.ne (congrArg Fin.val h), fun h ↦ hi0.ne' (congrArg Fin.val h)⟩⟩
    have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext (by simpa using h))
    have hil' : i.1 ≠ s := fun h ↦ hil (Fin.ext (by simpa using h))
    have his := i.isLt
    omega
  rw [hs1, hs2, hfilt, add_comm (f (Fin.last s)), add_assoc]

/-- Summation by parts over `N + 1` Galerkin panels for linear functionals `F` paired with a
junction-continuous variation `δq` (`IsGalerkinContinuous δq`, `1 ≤ s`). -/
theorem sum_galerkinContinuous_split {N s : ℕ} (hs : 1 ≤ s)
    (F : Fin (N + 1) → Fin (s + 1) → StrongDual ℝ E) {δq : Fin (N + 1) → Fin (s + 1) → E}
    (hcont : IsGalerkinContinuous δq) :
    (∑ k : Fin (N + 1), ∑ i : Fin (s + 1), F k i (δq k i)) =
      F 0 0 (δq 0 0) + F (Fin.last N) (Fin.last s) (δq (Fin.last N) (Fin.last s)) +
        (∑ k : Fin N, (F k.castSucc (Fin.last s) + F k.succ 0) (δq k.succ 0)) +
        ∑ k : Fin (N + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s),
            F k i (δq k i) := by
  simp_rw [sum_fin_split_endpoints hs]
  have hrearr : (∑ k : Fin (N + 1), (F k 0 (δq k 0) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s), F k i (δq k i)) +
      F k (Fin.last s) (δq k (Fin.last s)))) =
      (∑ k : Fin (N + 1), (F k 0 (δq k 0) + F k (Fin.last s) (δq k (Fin.last s)))) +
        ∑ k : Fin (N + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s),
            F k i (δq k i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrearr]; refine congrArg (· + _) ?_
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hmid : (∑ k : Fin N, F k.succ 0 (δq k.succ 0)) +
      (∑ k : Fin N, F k.castSucc (Fin.last s) (δq k.castSucc (Fin.last s))) =
      ∑ k : Fin N, (F k.castSucc (Fin.last s) + F k.succ 0) (δq k.succ 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck := hcont k.castSucc (Nat.succ_lt_succ k.isLt)
    rw [(Fin.ext rfl : (⟨k.castSucc.1 + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (N + 1)) = k.succ)] at hck
    rw [hck, add_apply, add_comm]
  linarith

/-- Unsplit first variation formula for `galerkinActionSum` along `q + ε • δq`. -/
theorem hasDerivAt_galerkinActionSum_raw {N s : ℕ} {Ld : (Fin (s + 1) → E) → ℝ}
    (q δq : Fin N → Fin (s + 1) → E) (hLd : ∀ k : Fin N, DifferentiableAt ℝ Ld (q k)) :
    HasDerivAt (fun ε : ℝ ↦ galerkinActionSum Ld (fun k i ↦ q k i + ε • δq k i))
      (∑ k : Fin N, ∑ i : Fin (s + 1), galerkinPartialFDeriv Ld (q k) i (δq k i)) 0 := by
  simp_rw [galerkinActionSum_def, sum_galerkinPartialFDeriv_eq_fderiv (hLd _)]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hlin : HasDerivAt (fun ε : ℝ ↦ fun i : Fin (s + 1) ↦ q k i + ε • δq k i) (δq k) 0 :=
    (HasDerivAt.const_add (q k) (HasDerivAt.smul_const (hasDerivAt_id' (0 : ℝ)) (δq k))).congr_deriv
      (one_smul ℝ (δq k))
  have hbase : HasFDerivAt Ld (fderiv ℝ Ld (q k))
      ((fun ε : ℝ ↦ fun i : Fin (s + 1) ↦ q k i + ε • δq k i) 0) := by
    simpa using (hLd k).hasFDerivAt
  exact hbase.comp_hasDerivAt 0 hlin

/-- First variation formula for `galerkinActionSum` on `N + 1` panels (`1 ≤ s`) along any
junction-continuous variation `δq`, decomposed into boundary, shared main-node, and interior-stage
terms. -/
theorem hasDerivAt_galerkinActionSum {N s : ℕ} {Ld : (Fin (s + 1) → E) → ℝ}
    (hs : 1 ≤ s) (q : Fin (N + 1) → Fin (s + 1) → E) {δq : Fin (N + 1) → Fin (s + 1) → E}
    (hcont : IsGalerkinContinuous δq) (hLd : ∀ k : Fin (N + 1), DifferentiableAt ℝ Ld (q k)) :
    HasDerivAt (fun ε : ℝ ↦ galerkinActionSum Ld (fun k i ↦ q k i + ε • δq k i))
      (galerkinPartialFDeriv Ld (q 0) 0 (δq 0 0) +
        galerkinPartialFDeriv Ld (q (Fin.last N)) (Fin.last s) (δq (Fin.last N) (Fin.last s)) +
        (∑ k : Fin N,
          (galerkinPartialFDeriv Ld (q k.castSucc) (Fin.last s) +
            galerkinPartialFDeriv Ld (q k.succ) 0) (δq k.succ 0)) +
        ∑ k : Fin (N + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s),
            galerkinPartialFDeriv Ld (q k) i (δq k i)) 0 := by
  rw [← sum_galerkinContinuous_split hs (fun k i ↦ galerkinPartialFDeriv Ld (q k) i) hcont]
  exact hasDerivAt_galerkinActionSum_raw q δq hLd

/-- First variation formula for `galerkinActionSum` under fixed-endpoint variations
`IsGalerkinFixedEndpoint δq`. -/
theorem hasDerivAt_galerkinActionSum_of_isGalerkinFixedEndpoint {N s : ℕ}
    {Ld : (Fin (s + 1) → E) → ℝ} (hs : 1 ≤ s) (q : Fin (N + 1) → Fin (s + 1) → E)
    {δq : Fin (N + 1) → Fin (s + 1) → E} (hfix : IsGalerkinFixedEndpoint δq)
    (hLd : ∀ k : Fin (N + 1), DifferentiableAt ℝ Ld (q k)) :
    HasDerivAt (fun ε : ℝ ↦ galerkinActionSum Ld (fun k i ↦ q k i + ε • δq k i))
      ((∑ k : Fin N,
          (galerkinPartialFDeriv Ld (q k.castSucc) (Fin.last s) +
            galerkinPartialFDeriv Ld (q k.succ) 0) (δq k.succ 0)) +
        ∑ k : Fin (N + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s),
            galerkinPartialFDeriv Ld (q k) i (δq k i)) 0 := by
  obtain ⟨hcont, h0, hN⟩ := isGalerkinFixedEndpoint_succ_iff.mp hfix
  have h := hasDerivAt_galerkinActionSum hs q hcont hLd
  rwa [h0, hN, map_zero, map_zero, add_zero, zero_add] at h

/-- General `(s + 1)`-node Galerkin discrete Euler–Lagrange equations for main nodes and interior
stages. -/
def IsGalerkinEulerLagrange {N s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (q : Fin N → Fin (s + 1) → E) : Prop :=
  (∀ (k : Fin N) (hk : k.1 + 1 < N),
    galerkinPartialFDeriv Ld (q k) (Fin.last s) +
      galerkinPartialFDeriv Ld (q ⟨k.1 + 1, hk⟩) 0 = 0) ∧
  (∀ (k : Fin N) (i : Fin (s + 1)), 0 < i.1 → i.1 < s → galerkinPartialFDeriv Ld (q k) i = 0)

/-- Unfolding lemma for `IsGalerkinEulerLagrange`. -/
theorem isGalerkinEulerLagrange_def {N s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (q : Fin N → Fin (s + 1) → E) :
    IsGalerkinEulerLagrange Ld q =
      ((∀ (k : Fin N) (hk : k.1 + 1 < N),
        galerkinPartialFDeriv Ld (q k) (Fin.last s) +
          galerkinPartialFDeriv Ld (q ⟨k.1 + 1, hk⟩) 0 = 0) ∧
      (∀ (k : Fin N) (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
        galerkinPartialFDeriv Ld (q k) i = 0)) := rfl

@[simp, grind =] theorem isGalerkinEulerLagrange_iff {N s : ℕ} {Ld : (Fin (s + 1) → E) → ℝ}
    {q : Fin N → Fin (s + 1) → E} :
    IsGalerkinEulerLagrange Ld q ↔
      (∀ (k : Fin N) (hk : k.1 + 1 < N),
        galerkinPartialFDeriv Ld (q k) (Fin.last s) +
          galerkinPartialFDeriv Ld (q ⟨k.1 + 1, hk⟩) 0 = 0) ∧
      (∀ (k : Fin N) (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
        galerkinPartialFDeriv Ld (q k) i = 0) := Iff.rfl

/-- General `(s + 1)`-node Galerkin Discrete Hamilton's Principle (`1 ≤ s`). -/
theorem isStationary_galerkinActionSum_iff {N s : ℕ} {Ld : (Fin (s + 1) → E) → ℝ}
    {q : Fin N → Fin (s + 1) → E} (hs : 1 ≤ s) (hLd : ∀ k : Fin N, DifferentiableAt ℝ Ld (q k)) :
    (∀ δq : Fin N → Fin (s + 1) → E, IsGalerkinFixedEndpoint δq →
      HasDerivAt (fun ε : ℝ ↦ galerkinActionSum Ld (fun k i ↦ q k i + ε • δq k i)) 0 0) ↔
      IsGalerkinEulerLagrange Ld q := by
  cases N with
  | zero =>
    refine ⟨fun _ ↦ ⟨fun k _ ↦ Fin.elim0 k, fun k _ _ _ ↦ Fin.elim0 k⟩, fun _ _ _ ↦ ?_⟩
    simpa [galerkinActionSum_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | succ M =>
    constructor
    · intro hstat; refine ⟨fun j hj ↦ ?_, fun k i hi0 his ↦ ?_⟩
      · ext v; let j0 : Fin M := ⟨j.1, by omega⟩
        let δq : Fin (M + 1) → Fin (s + 1) → E := fun r m ↦
          if (r = j0.castSucc ∧ m = Fin.last s) ∨ (r = j0.succ ∧ m = 0) then v else 0
        have h0l : (0 : Fin (s + 1)) ≠ Fin.last s := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hv; omega
        have hfix : IsGalerkinFixedEndpoint δq := by
          rw [isGalerkinFixedEndpoint_succ_iff]; refine ⟨fun r hr ↦ ?_, ?_, ?_⟩
          · by_cases hrj : r.1 = j.1
            · have hd1 : δq r (Fin.last s) = v := by
                dsimp only [δq]; split_ifs with hc
                · rfl
                · exact absurd (Or.inl ⟨Fin.ext hrj, rfl⟩) hc
              have hd2 : δq ⟨r.1 + 1, hr⟩ 0 = v := by
                dsimp only [δq]; split_ifs with hc
                · rfl
                · exact absurd (Or.inr ⟨Fin.ext (by simp [j0, hrj]), rfl⟩) hc
              rw [hd1, hd2]
            · have hr1 : r ≠ j0.castSucc := fun h ↦ hrj (congrArg Fin.val h)
              have hr2 : (⟨r.1 + 1, hr⟩ : Fin (M + 1)) ≠ j0.succ := fun h ↦
                hrj (Nat.succ.inj (congrArg Fin.val h))
              simp [δq, hr1, hr2, h0l, h0l.symm]
          · simp [δq, h0l, (Fin.succ_ne_zero j0).symm]
          · have hne : Fin.last M ≠ j0.castSucc := fun h ↦
              j0.isLt.ne (congrArg Fin.val h).symm
            simp [δq, hne, h0l.symm]
        have heq := (hasDerivAt_galerkinActionSum_of_isGalerkinFixedEndpoint hs q hfix hLd).unique
          (hstat δq hfix)
        have hint0 : (∑ r : Fin (M + 1),
            ∑ m ∈ Finset.univ.filter (fun m : Fin (s + 1) ↦ 0 < m.1 ∧ m.1 < s),
              galerkinPartialFDeriv Ld (q r) m (δq r m)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun m hm ↦ by
            obtain ⟨hm0, hms⟩ := (Finset.mem_filter.mp hm).2
            have hd : δq r m = 0 := by
              dsimp only [δq]; split_ifs with hc
              · rcases hc with ⟨_, hm1⟩ | ⟨_, hm2⟩
                · exact absurd (congrArg Fin.val hm1) hms.ne
                · exact absurd (congrArg Fin.val hm2) hm0.ne'
              · rfl
            rw [hd, map_zero]
        have hmain : (∑ r : Fin M,
            (galerkinPartialFDeriv Ld (q r.castSucc) (Fin.last s) +
              galerkinPartialFDeriv Ld (q r.succ) 0) (δq r.succ 0)) =
            (galerkinPartialFDeriv Ld (q j) (Fin.last s) +
              galerkinPartialFDeriv Ld (q ⟨j.1 + 1, hj⟩) 0) v := by
          rw [Finset.sum_eq_single j0]
          · simp [δq, (Fin.ext rfl : j0.castSucc = j), (Fin.ext rfl : j0.succ = ⟨j.1 + 1, hj⟩)]
          · intro r _ hr
            have hd : δq r.succ 0 = 0 := by
              dsimp only [δq]; split_ifs with hc
              · rcases hc with ⟨_, hm⟩ | ⟨hs1, _⟩
                · exact absurd hm h0l
                · exact absurd (Fin.succ_inj.mp hs1) hr
              · rfl
            rw [hd, map_zero]
          · intro hmem; exact absurd (Finset.mem_univ j0) hmem
        rw [hint0, add_zero, hmain] at heq; simpa using heq
      · ext v
        have hi0' : i ≠ 0 := fun h ↦ hi0.ne' (congrArg Fin.val h)
        have hil' : i ≠ Fin.last s := fun h ↦ his.ne (congrArg Fin.val h)
        let δq : Fin (M + 1) → Fin (s + 1) → E := fun r m ↦ if r = k ∧ m = i then v else 0
        have hfix : IsGalerkinFixedEndpoint δq := by
          rw [isGalerkinFixedEndpoint_succ_iff]
          refine ⟨fun _ _ ↦ ?_, ?_, ?_⟩ <;> simp [δq, hi0'.symm, hil'.symm]
        have heq := (hasDerivAt_galerkinActionSum_of_isGalerkinFixedEndpoint hs q hfix hLd).unique
          (hstat δq hfix)
        have hm0 : (∑ r : Fin M,
            (galerkinPartialFDeriv Ld (q r.castSucc) (Fin.last s) +
              galerkinPartialFDeriv Ld (q r.succ) 0) (δq r.succ 0)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by simp [δq, hi0'.symm]
        have hint : (∑ r : Fin (M + 1),
            ∑ m ∈ Finset.univ.filter (fun m : Fin (s + 1) ↦ 0 < m.1 ∧ m.1 < s),
              galerkinPartialFDeriv Ld (q r) m (δq r m)) = galerkinPartialFDeriv Ld (q k) i v := by
          rw [Finset.sum_eq_single k]
          · rw [Finset.sum_eq_single i]
            · simp [δq]
            · intro m _ hm; simp [δq, hm]
            · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0, his⟩) hmem
          · intro r _ hr; exact Finset.sum_eq_zero fun m _ ↦ by simp [δq, hr]
          · intro hmem; exact absurd (Finset.mem_univ k) hmem
        rw [hm0, zero_add, hint] at heq; simpa using heq
    · rintro ⟨hmain, hint⟩ δq hfix
      have h := hasDerivAt_galerkinActionSum_of_isGalerkinFixedEndpoint hs q hfix hLd
      have hm0 : (∑ r : Fin M,
          (galerkinPartialFDeriv Ld (q r.castSucc) (Fin.last s) +
            galerkinPartialFDeriv Ld (q r.succ) 0) (δq r.succ 0)) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          have hr := hmain r.castSucc (Nat.succ_lt_succ r.isLt)
          rw [(Fin.ext rfl : (⟨r.castSucc.1 + 1, Nat.succ_lt_succ r.isLt⟩ : Fin (M + 1)) = r.succ)]
            at hr
          rw [hr, zero_apply]
      have hi0 : (∑ r : Fin (M + 1),
          ∑ m ∈ Finset.univ.filter (fun m : Fin (s + 1) ↦ 0 < m.1 ∧ m.1 < s),
            galerkinPartialFDeriv Ld (q r) m (δq r m)) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun m hm ↦ by
          obtain ⟨hm1, hm2⟩ := (Finset.mem_filter.mp hm).2; rw [hint r m hm1 hm2, zero_apply]
      rwa [hm0, hi0, add_zero] at h
end NormedGalerkin

section InnerGalerkinSplit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product summation by parts over `N + 1` Galerkin panels for a stage family `G` paired
with a junction-continuous variation `δq` (`IsGalerkinContinuous δq`, `1 ≤ s`). -/
theorem sum_inner_galerkinContinuous_split {N s : ℕ} (hs : 1 ≤ s)
    (G : Fin (N + 1) → Fin (s + 1) → E) {δq : Fin (N + 1) → Fin (s + 1) → E}
    (hcont : IsGalerkinContinuous δq) :
    (∑ k : Fin (N + 1), ∑ i : Fin (s + 1), ⟪G k i, δq k i⟫_ℝ) =
      ⟪G 0 0, δq 0 0⟫_ℝ + ⟪G (Fin.last N) (Fin.last s), δq (Fin.last N) (Fin.last s)⟫_ℝ +
        (∑ k : Fin N, ⟪G k.castSucc (Fin.last s) + G k.succ 0, δq k.succ 0⟫_ℝ) +
        ∑ k : Fin (N + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s),
            ⟪G k i, δq k i⟫_ℝ := by
  simpa only [innerSL_apply_apply, add_apply, inner_add_left] using
    sum_galerkinContinuous_split hs (fun k i ↦ innerSL ℝ (G k i)) hcont
end InnerGalerkinSplit

section HilbertGalerkin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Hilbert-space Riesz gradient `D_i L_d(q_k) ∈ E` of `Ld` with respect to stage `q_k i`. -/
noncomputable def galerkinPartialGrad {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (qk : Fin (s + 1) → E) (i : Fin (s + 1)) : E :=
  (InnerProductSpace.toDual ℝ E).symm (galerkinPartialFDeriv Ld qk i)

/-- Unfolding lemma for `galerkinPartialGrad`. -/
theorem galerkinPartialGrad_def {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (qk : Fin (s + 1) → E) (i : Fin (s + 1)) :
    galerkinPartialGrad Ld qk i =
      (InnerProductSpace.toDual ℝ E).symm (galerkinPartialFDeriv Ld qk i) := rfl

@[simp, grind =] theorem inner_galerkinPartialGrad_left {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (qk : Fin (s + 1) → E) (i : Fin (s + 1)) (v : E) :
    ⟪galerkinPartialGrad Ld qk i, v⟫_ℝ = galerkinPartialFDeriv Ld qk i v :=
  InnerProductSpace.toDual_symm_apply

@[simp, grind =] theorem inner_galerkinPartialGrad_right {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (qk : Fin (s + 1) → E) (i : Fin (s + 1)) (v : E) :
    ⟪v, galerkinPartialGrad Ld qk i⟫_ℝ = galerkinPartialFDeriv Ld qk i v := by
  rw [real_inner_comm, inner_galerkinPartialGrad_left]

/-- Hilbert-space Riesz gradient form of the first variation formula for `galerkinActionSum`. -/
theorem hasDerivAt_galerkinActionSum_grad {N s : ℕ} {Ld : (Fin (s + 1) → E) → ℝ}
    (hs : 1 ≤ s) (q : Fin (N + 1) → Fin (s + 1) → E) {δq : Fin (N + 1) → Fin (s + 1) → E}
    (hcont : IsGalerkinContinuous δq) (hLd : ∀ k : Fin (N + 1), DifferentiableAt ℝ Ld (q k)) :
    HasDerivAt (fun ε : ℝ ↦ galerkinActionSum Ld (fun k i ↦ q k i + ε • δq k i))
      (⟪galerkinPartialGrad Ld (q 0) 0, δq 0 0⟫_ℝ +
        ⟪galerkinPartialGrad Ld (q (Fin.last N)) (Fin.last s),
          δq (Fin.last N) (Fin.last s)⟫_ℝ +
        (∑ k : Fin N,
          ⟪galerkinPartialGrad Ld (q k.castSucc) (Fin.last s) +
            galerkinPartialGrad Ld (q k.succ) 0, δq k.succ 0⟫_ℝ) +
        ∑ k : Fin (N + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s),
            ⟪galerkinPartialGrad Ld (q k) i, δq k i⟫_ℝ) 0 := by
  simpa only [inner_add_left, inner_galerkinPartialGrad_left, ← add_apply] using
    hasDerivAt_galerkinActionSum hs q hcont hLd

/-- Equivalence of `IsGalerkinEulerLagrange Ld q` with Riesz gradient discrete Euler–Lagrange
equations on a real Hilbert space `E`. -/
theorem isGalerkinEulerLagrange_iff_grad {N s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (q : Fin N → Fin (s + 1) → E) :
    IsGalerkinEulerLagrange Ld q ↔
      (∀ (k : Fin N) (hk : k.1 + 1 < N),
        galerkinPartialGrad Ld (q k) (Fin.last s) +
          galerkinPartialGrad Ld (q ⟨k.1 + 1, hk⟩) 0 = 0) ∧
      (∀ (k : Fin N) (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
        galerkinPartialGrad Ld (q k) i = 0) := by
  rw [isGalerkinEulerLagrange_iff]
  refine and_congr (forall₂_congr fun k hk ↦ ?_) (forall₄_congr fun k i _ _ ↦ ?_)
  · rw [← (InnerProductSpace.toDual ℝ E).symm.map_eq_zero_iff, map_add, galerkinPartialGrad_def,
      galerkinPartialGrad_def]
  · rw [← (InnerProductSpace.toDual ℝ E).symm.map_eq_zero_iff, galerkinPartialGrad_def]

/-- General `(s + 1)`-node Galerkin Discrete Hamilton's Principle in Riesz gradient form on a real
Hilbert space `E`. -/
theorem isStationary_galerkinActionSum_iff_grad_hilbert {N s : ℕ}
    {Ld : (Fin (s + 1) → E) → ℝ} {q : Fin N → Fin (s + 1) → E} (hs : 1 ≤ s)
    (hLd : ∀ k : Fin N, DifferentiableAt ℝ Ld (q k)) :
    (∀ δq : Fin N → Fin (s + 1) → E, IsGalerkinFixedEndpoint δq →
      HasDerivAt (fun ε : ℝ ↦ galerkinActionSum Ld (fun k i ↦ q k i + ε • δq k i)) 0 0) ↔
      (∀ (k : Fin N) (hk : k.1 + 1 < N),
        galerkinPartialGrad Ld (q k) (Fin.last s) +
          galerkinPartialGrad Ld (q ⟨k.1 + 1, hk⟩) 0 = 0) ∧
      (∀ (k : Fin N) (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
        galerkinPartialGrad Ld (q k) i = 0) :=
  (isStationary_galerkinActionSum_iff hs hLd).trans (isGalerkinEulerLagrange_iff_grad Ld q)

/-- General `(s + 1)`-node Galerkin Discrete Hamilton's Principle in Riesz gradient form on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isStationary_galerkinActionSum_iff_grad {d N s : ℕ}
    {Ld : (Fin (s + 1) → EuclideanSpace ℝ (Fin d)) → ℝ}
    {q : Fin N → Fin (s + 1) → EuclideanSpace ℝ (Fin d)} (hs : 1 ≤ s)
    (hLd : ∀ k : Fin N, DifferentiableAt ℝ Ld (q k)) :
    (∀ δq : Fin N → Fin (s + 1) → EuclideanSpace ℝ (Fin d), IsGalerkinFixedEndpoint δq →
      HasDerivAt (fun ε : ℝ ↦ galerkinActionSum Ld (fun k i ↦ q k i + ε • δq k i)) 0 0) ↔
      (∀ (k : Fin N) (hk : k.1 + 1 < N),
        galerkinPartialGrad Ld (q k) (Fin.last s) +
          galerkinPartialGrad Ld (q ⟨k.1 + 1, hk⟩) 0 = 0) ∧
      (∀ (k : Fin N) (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
        galerkinPartialGrad Ld (q k) i = 0) :=
  isStationary_galerkinActionSum_iff_grad_hilbert hs hLd
end HilbertGalerkin
end GalerkinActionAndStationarity

/-! ### 3. Differentiability and Partial Gradients of `galerkinDiscreteLagrangian` -/

section GalerkinDiscreteLagrangianCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def galerkinPosEvalCLM {s : ℕ} (nodes : Fin (s + 1) → ℝ) (h τ : ℝ) :
    (Fin (s + 1) → E) →L[ℝ] E :=
  if h = 0 then ContinuousLinearMap.proj 0
  else ∑ ν : Fin (s + 1),
    (Lagrange.basis Finset.univ nodes ν).eval (τ / h) • ContinuousLinearMap.proj ν

private theorem galerkinPosEvalCLM_apply {s : ℕ} (nodes : Fin (s + 1) → ℝ) (h τ : ℝ)
    (qk : Fin (s + 1) → E) : galerkinPosEvalCLM nodes h τ qk = galerkinLocalCurve nodes h qk τ := by
  by_cases hh : h = 0
  · simp [galerkinPosEvalCLM, hh]
  · rw [galerkinLocalCurve_eq_sum nodes hh]; simp [galerkinPosEvalCLM, hh]

private noncomputable def galerkinVelEvalCLM {s : ℕ} (nodes : Fin (s + 1) → ℝ) (h τ : ℝ) :
    (Fin (s + 1) → E) →L[ℝ] E :=
  if h = 0 then 0
  else ∑ ν : Fin (s + 1),
    (h⁻¹ * (Lagrange.basis Finset.univ nodes ν).derivative.eval (τ / h)) •
      ContinuousLinearMap.proj ν

private theorem galerkinVelEvalCLM_apply {s : ℕ} (nodes : Fin (s + 1) → ℝ) (h τ : ℝ)
    (qk : Fin (s + 1) → E) :
    galerkinVelEvalCLM nodes h τ qk = deriv (galerkinLocalCurve nodes h qk) τ := by
  by_cases hh : h = 0
  · simp [galerkinVelEvalCLM, hh]
  · rw [deriv_galerkinLocalCurve nodes hh]
    simp [galerkinVelEvalCLM, hh, Finset.smul_sum, smul_smul]

/-- Pointwise differentiability of `galerkinDiscreteLagrangian` when `L` is differentiable at each
quadrature node `(q_d(c_i h; k), q_d'(c_i h; k))`. -/
theorem differentiableAt_galerkinDiscreteLagrangian {s r : ℕ} {L : E × E → ℝ}
    (nodes : Fin (s + 1) → ℝ) (b c : Fin r → ℝ) (h : ℝ) {qk : Fin (s + 1) → E}
    (hL : ∀ i : Fin r, DifferentiableAt ℝ L
      (galerkinLocalCurve nodes h qk (c i * h),
        deriv (galerkinLocalCurve nodes h qk) (c i * h))) :
    DifferentiableAt ℝ (galerkinDiscreteLagrangian L nodes b c h) qk := by
  let J : Fin r → (Fin (s + 1) → E) →L[ℝ] E × E := fun i ↦
    (galerkinPosEvalCLM nodes h (c i * h)).prod (galerkinVelEvalCLM nodes h (c i * h))
  have heq : galerkinDiscreteLagrangian L nodes b c h =
      fun y ↦ h * ∑ i : Fin r, b i * L (J i y) := by
    ext y; simp [galerkinDiscreteLagrangian_def, J, galerkinPosEvalCLM_apply,
      galerkinVelEvalCLM_apply]
  rw [heq]; refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun i _ ↦ ?_) h
  have hLi : DifferentiableAt ℝ L (J i qk) := by
    simpa [J, galerkinPosEvalCLM_apply, galerkinVelEvalCLM_apply] using hL i
  exact (hLi.comp qk (J i).differentiableAt).const_mul (b i)

/-- Global differentiability of `galerkinDiscreteLagrangian` when `L` is differentiable. -/
theorem differentiable_galerkinDiscreteLagrangian {s r : ℕ} {L : E × E → ℝ}
    (hL : Differentiable ℝ L) (nodes : Fin (s + 1) → ℝ) (b c : Fin r → ℝ) (h : ℝ) :
    Differentiable ℝ (galerkinDiscreteLagrangian L nodes b c h) := by
  intro qk; exact differentiableAt_galerkinDiscreteLagrangian nodes b c h fun _ ↦ hL _

/-- Explicit partial Fréchet derivative of `galerkinDiscreteLagrangian` (`h ≠ 0`) with respect to
stage `qk ν`. -/
theorem galerkinPartialFDeriv_galerkinDiscreteLagrangian {s r : ℕ} {L : E × E → ℝ}
    (nodes : Fin (s + 1) → ℝ) (b c : Fin r → ℝ) {h : ℝ} (hh : h ≠ 0) {qk : Fin (s + 1) → E}
    (hL : ∀ i : Fin r, DifferentiableAt ℝ L
      (galerkinLocalCurve nodes h qk (c i * h),
        deriv (galerkinLocalCurve nodes h qk) (c i * h)))
    (ν : Fin (s + 1)) (v : E) :
    galerkinPartialFDeriv (galerkinDiscreteLagrangian L nodes b c h) qk ν v =
      h * ∑ i : Fin r, b i *
        fderiv ℝ L
          (galerkinLocalCurve nodes h qk (c i * h),
            deriv (galerkinLocalCurve nodes h qk) (c i * h))
          ((Lagrange.basis Finset.univ nodes ν).eval (c i) • v,
            (h⁻¹ * (Lagrange.basis Finset.univ nodes ν).derivative.eval (c i)) • v) := by
  let J : Fin r → (Fin (s + 1) → E) →L[ℝ] E × E := fun i ↦
    (galerkinPosEvalCLM nodes h (c i * h)).prod (galerkinVelEvalCLM nodes h (c i * h))
  have heq : galerkinDiscreteLagrangian L nodes b c h =
      fun y ↦ h * ∑ i : Fin r, b i * L (J i y) := by
    ext y; simp [galerkinDiscreteLagrangian_def, J, galerkinPosEvalCLM_apply,
      galerkinVelEvalCLM_apply]
  have hJ_qk : ∀ i : Fin r, J i qk =
      (galerkinLocalCurve nodes h qk (c i * h),
        deriv (galerkinLocalCurve nodes h qk) (c i * h)) := fun i ↦ by
    simp [J, galerkinPosEvalCLM_apply, galerkinVelEvalCLM_apply]
  have hfderiv : HasFDerivAt (galerkinDiscreteLagrangian L nodes b c h)
      (h • ∑ i : Fin r, b i • ((fderiv ℝ L (J i qk)).comp (J i))) qk := by
    rw [heq]; refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).const_mul h
    have hLi : HasFDerivAt L (fderiv ℝ L (J i qk)) (J i qk) := (hJ_qk i ▸ hL i).hasFDerivAt
    exact (hLi.comp qk (J i).hasFDerivAt).const_mul (b i)
  have hsum_single : ∀ φ : Fin (s + 1) → ℝ,
      (∑ μ : Fin (s + 1), φ μ • (Pi.single ν v : Fin (s + 1) → E) μ) = φ ν • v := fun φ ↦ by
    rw [Finset.sum_eq_single ν]
    · rw [Pi.single_eq_same]
    · intro μ _ hμ; rw [Pi.single_eq_of_ne hμ, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ ν) hmem
  rw [galerkinPartialFDeriv_eq_fderiv_single
    (differentiableAt_galerkinDiscreteLagrangian nodes b c h hL), hfderiv.fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hJ_qk i]; congr 2; refine Prod.ext ?_ ?_
  · simp only [J, ContinuousLinearMap.prod_apply, galerkinPosEvalCLM, hh, ↓reduceIte, sum_apply,
      smul_apply, proj_apply, mul_div_cancel_right₀ _ hh]
    exact hsum_single _
  · simp only [J, ContinuousLinearMap.prod_apply, galerkinVelEvalCLM, hh, ↓reduceIte, sum_apply,
      smul_apply, proj_apply, mul_div_cancel_right₀ _ hh]
    exact hsum_single _

/-- Explicit Hilbert-space Riesz gradient `galerkinPartialGrad` of `galerkinDiscreteLagrangian`
(`h ≠ 0`) in terms of `lagrangianPosGrad` and `lagrangianVelGrad`. -/
theorem galerkinPartialGrad_galerkinDiscreteLagrangian
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {s r : ℕ} {L : F × F → ℝ} (nodes : Fin (s + 1) → ℝ) (b c : Fin r → ℝ) {h : ℝ} (hh : h ≠ 0)
    {qk : Fin (s + 1) → F}
    (hL : ∀ i : Fin r, DifferentiableAt ℝ L
      (galerkinLocalCurve nodes h qk (c i * h),
        deriv (galerkinLocalCurve nodes h qk) (c i * h)))
    (ν : Fin (s + 1)) :
    galerkinPartialGrad (galerkinDiscreteLagrangian L nodes b c h) qk ν =
      h • ∑ i : Fin r, b i •
        ((Lagrange.basis Finset.univ nodes ν).eval (c i) •
            lagrangianPosGrad L
              (galerkinLocalCurve nodes h qk (c i * h),
                deriv (galerkinLocalCurve nodes h qk) (c i * h)) +
          (h⁻¹ * (Lagrange.basis Finset.univ nodes ν).derivative.eval (c i)) •
            lagrangianVelGrad L
              (galerkinLocalCurve nodes h qk (c i * h),
                deriv (galerkinLocalCurve nodes h qk) (c i * h))) := by
  apply ext_inner_right ℝ; intro v
  rw [inner_galerkinPartialGrad_left,
    galerkinPartialFDeriv_galerkinDiscreteLagrangian nodes b c hh hL, real_inner_smul_left,
    sum_inner]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hasFDerivAt_lagrangian_coprod (hL i)).fderiv]
  simp only [coprod_apply, innerSL_apply_apply, real_inner_smul_left, inner_add_left,
    inner_lagrangianPosGrad_left, inner_lagrangianVelGrad_left, real_inner_smul_right]
end GalerkinDiscreteLagrangianCalculus

/-! ### 4. Concrete Non-Vacuity (`s = 2`, `EuclideanSpace ℝ (Fin 2)`) and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `s = 2` (`3` Lobatto control
nodes `0, 1/2, 1`, `3`-point Simpson/Lobatto IIIC quadrature, and `N = 2` panels) for the planar
free-particle Lagrangian `L(q, v) = (1/2) ‖v‖²` along a non-constant affine trajectory. -/
theorem exists_galerkin_s_two_witness_euclidean_two :
    ∃ (L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
      (nodes b c : Fin 3 → ℝ) (h : ℝ)
      (q : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      0 < h ∧ Function.Injective nodes ∧ nodes 0 = 0 ∧ nodes (Fin.last 2) = 1 ∧
      Differentiable ℝ (galerkinDiscreteLagrangian L nodes b c h) ∧
      IsGalerkinContinuous q ∧ q 0 0 ≠ q 1 (Fin.last 2) ∧
      ((∀ (k : Fin 2) (hk : k.1 + 1 < 2),
          galerkinPartialGrad (galerkinDiscreteLagrangian L nodes b c h) (q k) (Fin.last 2) +
            galerkinPartialGrad (galerkinDiscreteLagrangian L nodes b c h)
              (q ⟨k.1 + 1, hk⟩) 0 = 0) ∧
        (∀ (k : Fin 2) (i : Fin 3), 0 < i.1 → i.1 < 2 →
          galerkinPartialGrad (galerkinDiscreteLagrangian L nodes b c h) (q k) i = 0)) ∧
      (∀ δq : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2), IsGalerkinFixedEndpoint δq →
        HasDerivAt (fun ε : ℝ ↦
          galerkinActionSum (galerkinDiscreteLagrangian L nodes b c h)
            (fun k i ↦ q k i + ε • δq k i)) 0 0) := by
  let L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ (1 / 2 : ℝ) * ‖p.2‖ ^ 2
  let Q : Quadrature.UnitRule 3 := Quadrature.closedNewtonCotesRule 2
  let nodes : Fin 3 → ℝ := Quadrature.equidistantUnitNodes 2
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), -2]
  let q : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ν ↦ ((k : ℝ) + nodes ν) • v₀
  have hnodes_inj : Function.Injective nodes := Quadrature.injective_equidistantUnitNodes 2
  have hd0 : nodes 0 = 0 := Quadrature.equidistantUnitNodes_zero 2
  have hd2 : nodes (Fin.last 2) = 1 := Quadrature.equidistantUnitNodes_last (by omega)
  have hL_diff : Differentiable ℝ L := fun p ↦ by
    have hd : HasFDerivAt L
        ((innerSL ℝ p.2).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) p := by
      simpa [L, Function.comp_def] using
        (hasFDerivAt_half_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) p.2).comp p
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2))).hasFDerivAt
    exact hd.differentiableAt
  have hpos_grad : ∀ p, lagrangianPosGrad L p = 0 := fun p ↦ by
    apply ext_inner_right ℝ; intro w; simp [L]
  have hvel_grad : ∀ p, lagrangianVelGrad L p = p.2 := fun p ↦ by
    apply ext_inner_right ℝ; intro w; rw [inner_lagrangianVelGrad_left]
    have hd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
        (innerSL ℝ p.2) p.2 := by
      simpa using hasFDerivAt_half_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) p.2
    rw [show (fun u ↦ L (p.1, u)) = fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 from rfl, hd.fderiv]; rfl
  have hcurve : ∀ (k : Fin 2) (τ : ℝ), galerkinLocalCurve nodes 1 (q k) τ =
      ((k : ℝ) + τ) • v₀ := fun k τ ↦ by
    let pk : ℝ[X] := Polynomial.C (k : ℝ) + Polynomial.X
    have hpk_deg : pk.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans (by simp)
    have hpk_eval : ∀ s : ℝ, pk.eval s = (k : ℝ) + s := fun s ↦ by simp [pk]
    rw [galerkinLocalCurve_of_ne_zero nodes one_ne_zero, div_one, Lagrange.nodalReconstruct_apply]
    have hsum : (∑ j : Fin 3, (Lagrange.basis Finset.univ nodes j).eval τ • q k j) =
        (∑ j : Fin 3, (Lagrange.basis Finset.univ nodes j).eval τ * pk.eval (nodes j)) • v₀ := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hpk_eval]; simp [q, smul_smul]
    rw [hsum]; congr 1
    simpa [Lagrange.nodalReconstruct_apply, smul_eq_mul, hpk_eval] using
      Lagrange.nodalReconstruct_eval_poly hnodes_inj hpk_deg τ
  have hderiv_curve : ∀ (k : Fin 2) (τ : ℝ),
      deriv (galerkinLocalCurve nodes 1 (q k)) τ = v₀ := fun k τ ↦ by
    rw [show galerkinLocalCurve nodes 1 (q k) = fun s ↦ ((k : ℝ) + s) • v₀ from funext (hcurve k)]
    simpa using (HasDerivAt.smul_const (HasDerivAt.const_add (k : ℝ) (hasDerivAt_id τ)) v₀).deriv
  have hgrad_k : ∀ (k : Fin 2) (ν : Fin 3),
      galerkinPartialGrad (galerkinDiscreteLagrangian L nodes Q.weights Q.nodes 1) (q k) ν =
        ((Lagrange.basis Finset.univ nodes ν).eval 1 -
          (Lagrange.basis Finset.univ nodes ν).eval 0) • v₀ := fun k ν ↦ by
    rw [galerkinPartialGrad_galerkinDiscreteLagrangian nodes Q.weights Q.nodes one_ne_zero
      (fun _ ↦ hL_diff _) ν]
    have hsimp : (1 : ℝ) • ∑ i : Fin 3, Q.weights i •
        ((Lagrange.basis Finset.univ nodes ν).eval (Q.nodes i) •
            lagrangianPosGrad L
              (galerkinLocalCurve nodes 1 (q k) (Q.nodes i * 1),
                deriv (galerkinLocalCurve nodes 1 (q k)) (Q.nodes i * 1)) +
          ((1 : ℝ)⁻¹ * (Lagrange.basis Finset.univ nodes ν).derivative.eval (Q.nodes i)) •
            lagrangianVelGrad L
              (galerkinLocalCurve nodes 1 (q k) (Q.nodes i * 1),
                deriv (galerkinLocalCurve nodes 1 (q k)) (Q.nodes i * 1))) =
        (∑ i : Fin 3, Q.weights i *
          (Lagrange.basis Finset.univ nodes ν).derivative.eval (Q.nodes i)) • v₀ := by
      rw [one_smul, Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hpos_grad, smul_zero, zero_add, hvel_grad, hderiv_curve, inv_one, one_mul, smul_smul]
    rw [hsimp]; congr 1
    let dℓ : ℝ[X] := (Lagrange.basis Finset.univ nodes ν).derivative
    have hdℓ_deg : dℓ.natDegree ≤ 2 := (Polynomial.natDegree_derivative_le _).trans (by
      have hb : (Lagrange.basis Finset.univ nodes ν).natDegree = 2 := by
        simpa using Lagrange.natDegree_basis hnodes_inj.injOn (Finset.mem_univ ν)
      omega)
    have hquad : ∑ i : Fin 3, Q.weights i * dℓ.eval (Q.nodes i) =
        ∫ t in (0 : ℝ)..1, dℓ.eval t := by
      simpa [Q, Quadrature.closedNewtonCotesRule_nodes, Quadrature.UnitRule.eval_apply,
        smul_eq_mul] using (Quadrature.isExactOfDegree_closedNewtonCotesRule 2) dℓ hdℓ_deg
    exact hquad.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ Polynomial.hasDerivAt (Lagrange.basis Finset.univ nodes ν) t)
      ((continuous_iff_continuousAt.mpr fun t ↦
        (Polynomial.hasDerivAt dℓ t).continuousAt).intervalIntegrable _ _))
  have hq_cont : IsGalerkinContinuous q := fun k hk ↦ by
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0; rw [(Fin.ext rfl : (⟨(0 : Fin 2).1 + 1, hk⟩ : Fin 2) = 1)]
    dsimp only [q]; rw [hd0, hd2]; simp
  have hq_ne : q 0 0 ≠ q 1 (Fin.last 2) := fun h ↦ by
    dsimp only [q] at h; rw [hd0, hd2] at h
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, zero_smul, Fin.val_one, Nat.cast_one] at h
    have h2 : ((2 : ℝ) • v₀) 0 = 0 := by rw [← (show (1 + 1 : ℝ) = 2 by norm_num), ← h]; rfl
    simp [v₀] at h2
  have h02 : (0 : Fin 3) ≠ Fin.last 2 := Fin.ne_of_val_ne (by norm_num)
  have h12 : (1 : Fin 3) ≠ Fin.last 2 := Fin.ne_of_val_ne (by norm_num)
  have h10 : (1 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by norm_num)
  have hdel : (∀ (k : Fin 2) (hk : k.1 + 1 < 2),
        galerkinPartialGrad (galerkinDiscreteLagrangian L nodes Q.weights Q.nodes 1)
            (q k) (Fin.last 2) +
          galerkinPartialGrad (galerkinDiscreteLagrangian L nodes Q.weights Q.nodes 1)
            (q ⟨k.1 + 1, hk⟩) 0 = 0) ∧
      (∀ (k : Fin 2) (i : Fin 3), 0 < i.1 → i.1 < 2 →
        galerkinPartialGrad (galerkinDiscreteLagrangian L nodes Q.weights Q.nodes 1) (q k) i =
          0) := by
    refine ⟨fun k hk ↦ ?_, fun k i hi0 hi2 ↦ ?_⟩
    · rw [hgrad_k k (Fin.last 2), hgrad_k ⟨k.1 + 1, hk⟩ 0, ← hd2, ← hd0,
        Lagrange.eval_basis_self hnodes_inj.injOn (Finset.mem_univ (Fin.last 2)),
        Lagrange.eval_basis_of_ne h02.symm (Finset.mem_univ 0),
        Lagrange.eval_basis_of_ne h02 (Finset.mem_univ (Fin.last 2)),
        Lagrange.eval_basis_self hnodes_inj.injOn (Finset.mem_univ (0 : Fin 3))]
      simp
    · have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1
      rw [hgrad_k k 1, ← hd2, ← hd0,
        Lagrange.eval_basis_of_ne h12 (Finset.mem_univ (Fin.last 2)),
        Lagrange.eval_basis_of_ne h10 (Finset.mem_univ 0)]
      simp
  have hLd_diff := differentiable_galerkinDiscreteLagrangian hL_diff nodes Q.weights Q.nodes 1
  exact ⟨L, nodes, Q.weights, Q.nodes, 1, q, zero_lt_one, hnodes_inj, hd0, hd2, hLd_diff,
    hq_cont, hq_ne, hdel,
    (isStationary_galerkinActionSum_iff_grad (by omega) fun k ↦ hLd_diff (q k)).2 hdel⟩

/-- Sharpness witness for the `k = 0` interior-stage index in Section 2.3 (`s = 2`, `N = 2` on
`EuclideanSpace ℝ (Fin 2)`): `D_3 L_d(q_0) + D_1 L_d(q_1) = 0` and `D_2 L_d(q_1) = 0` do not
suffice for fixed-endpoint stationarity when `D_2 L_d(q_0) ≠ 0`. -/
theorem not_isStationary_galerkinActionSum_of_panel_zero_nonzero :
    ∃ (Ld : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → ℝ)
      (q : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      Differentiable ℝ Ld ∧ IsGalerkinContinuous q ∧
      (∀ (k : Fin 2) (hk : k.1 + 1 < 2),
        galerkinPartialGrad Ld (q k) (Fin.last 2) +
          galerkinPartialGrad Ld (q ⟨k.1 + 1, hk⟩) 0 = 0) ∧
      (∀ (i : Fin 3), 0 < i.1 → i.1 < 2 → galerkinPartialGrad Ld (q 1) i = 0) ∧
      galerkinPartialGrad Ld (q 0) 1 ≠ 0 ∧
      ¬ (∀ δq : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2), IsGalerkinFixedEndpoint δq →
          HasDerivAt (fun ε : ℝ ↦ galerkinActionSum Ld (fun k i ↦ q k i + ε • δq k i)) 0 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e₀] at h0
  let Ld : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → ℝ := fun qk ↦ (1 / 2 : ℝ) * ‖qk 1 - e₀‖ ^ 2
  let q : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k i ↦ if k = 1 ∧ i = 1 then e₀ else 0
  have hLd_diff : Differentiable ℝ Ld := fun qk ↦
    ((hasFDerivAt_half_norm_sq_sub e₀ (qk 1)).comp qk
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).hasFDerivAt).differentiableAt
  have hgrad0 : ∀ qk, galerkinPartialGrad Ld qk 0 = 0 := fun qk ↦ by
    apply ext_inner_right ℝ; intro v
    rw [inner_galerkinPartialGrad_left, galerkinPartialFDeriv_apply,
      show (fun x ↦ Ld (Function.update qk 0 x)) = fun _ ↦ Ld qk by ext x; simp [Ld],
      fderiv_const_apply, zero_apply, inner_zero_left]
  have hgrad2 : ∀ qk, galerkinPartialGrad Ld qk (Fin.last 2) = 0 := fun qk ↦ by
    apply ext_inner_right ℝ; intro v
    rw [inner_galerkinPartialGrad_left, galerkinPartialFDeriv_apply,
      show (fun x ↦ Ld (Function.update qk (Fin.last 2) x)) = fun _ ↦ Ld qk by ext x; simp [Ld],
      fderiv_const_apply, zero_apply, inner_zero_left]
  have hgrad1 : ∀ qk, galerkinPartialGrad Ld qk 1 = qk 1 - e₀ := fun qk ↦ by
    apply ext_inner_right ℝ; intro v
    rw [inner_galerkinPartialGrad_left, galerkinPartialFDeriv_apply,
      show (fun x ↦ Ld (Function.update qk 1 x)) = fun x ↦ (1 / 2 : ℝ) * ‖x - e₀‖ ^ 2 by
        ext x; simp [Ld], (hasFDerivAt_half_norm_sq_sub e₀ (qk 1)).fderiv]; rfl
  have hgrad_q0_ne : galerkinPartialGrad Ld (q 0) 1 ≠ 0 := by rw [hgrad1]; simp [q, he₀_ne]
  refine ⟨Ld, q, hLd_diff, fun _ _ ↦ by simp [q], fun k hk ↦ by rw [hgrad2, hgrad0, add_zero],
    fun i hi0 hi2 ↦ ?_, hgrad_q0_ne, fun hstat ↦ hgrad_q0_ne
      (((isStationary_galerkinActionSum_iff_grad (by omega) fun k ↦ hLd_diff (q k)).1 hstat).2
        0 1 (by norm_num) (by norm_num))⟩
  have hi1 : i = 1 := Fin.ext (by omega)
  subst hi1; simp [hgrad1, q]
end Witnesses

end Papers.arxiv_2510_11082
