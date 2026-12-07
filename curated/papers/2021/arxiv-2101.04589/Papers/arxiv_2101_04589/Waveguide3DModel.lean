module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Gradoni, Federico Panichi, Giorgio
   Turchetti, "Propagation of rays in 2D and 3D waveguides: a stability analysis with Lyapunov
   and Reversibility fast indicators", arXiv:2101.04589 (v1), https://arxiv.org/abs/2101.04589,
   DOI: https://doi.org/10.1063/5.0043782. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04589.Waveguide2DTangent
public import Papers.arxiv_2101_04589.Waveguide3D
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# 3D Cosine Waveguide Model, Invariant Slices, and Critical Points

Formalization of the Section 6 3D cosine waveguide model `f(x, y) = cos x * cos y` (`eq31`),
reduction to the invariant `(x, v_x)` plane (`y = v_y = 0`) and rotated diagonal `π/4` plane
(`x = y, v_x = v_y`), decoupled `4 × 4` block-matrix algebra (`diagSumBlocks`, `prod4DMatrixCLM`,
`eq32`), Taylor expansions at `(0, 0)` and `(0, π)` (repairing `L1004`), elliptic/hyperbolic
critical-point families, and `critBlockMat` from Gradoni–Panichi–Turchetti
(`arXiv:2101.04589v1`), proved under standard Lean axioms.

## Source Correspondence

`paper.tex`, Section 6 (`eq31`–`eq32`, lines 959–1006).

## Formalization Notes

* Section 6 (line 1004) prints `f ≈ 1 + (1/2)(x² + (y - π)²)` near `(0, π)`; the exact expansion
  around the minimum `-1` is `-1 + (1/2)(x² + (y - π)²)` (`cosSurf3D_taylor_zero_pi`,
  `l1004_paper_taylor_counterexample`).
-/

namespace Papers.arxiv_2101_04589

public section

open Filter Matrix
open scoped Topology

section CosineWaveguide3D

/-- 3D cosine corrugation profile `f(x, y) = cos x * cos y` (`eq31`). -/
noncomputable def cosSurf3D (p : ℝ × ℝ) : ℝ := Real.cos p.1 * Real.cos p.2

theorem cosSurf3D_def (p : ℝ × ℝ) : cosSurf3D p = Real.cos p.1 * Real.cos p.2 := by rfl

@[simp] theorem cosSurf3D_apply (x y : ℝ) :
    cosSurf3D (x, y) = Real.cos x * Real.cos y := by rfl

/-- Partial derivative `∂f/∂x = -sin x * cos y` of `cosSurf3D`. -/
noncomputable def cosSurf3DX (p : ℝ × ℝ) : ℝ := -Real.sin p.1 * Real.cos p.2

theorem cosSurf3DX_def (p : ℝ × ℝ) : cosSurf3DX p = -Real.sin p.1 * Real.cos p.2 := by rfl

@[simp] theorem cosSurf3DX_apply (x y : ℝ) :
    cosSurf3DX (x, y) = -Real.sin x * Real.cos y := by rfl

/-- Partial derivative `∂f/∂y = -cos x * sin y` of `cosSurf3D`. -/
noncomputable def cosSurf3DY (p : ℝ × ℝ) : ℝ := -Real.cos p.1 * Real.sin p.2

theorem cosSurf3DY_def (p : ℝ × ℝ) : cosSurf3DY p = -Real.cos p.1 * Real.sin p.2 := by rfl

@[simp] theorem cosSurf3DY_apply (x y : ℝ) :
    cosSurf3DY (x, y) = -Real.cos x * Real.sin y := by rfl

/-- Product-to-sum identity `cos x cos y = (1/2) cos(x + y) + (1/2) cos(x - y)` (`eq31`). -/
theorem cosSurf3D_eq_half_add_sub (x y : ℝ) :
    cosSurf3D (x, y) = (1 / 2 : ℝ) * Real.cos (x + y) + (1 / 2 : ℝ) * Real.cos (x - y) := by
  rw [cosSurf3D_apply, Real.cos_add, Real.cos_sub]; ring

theorem abs_cosSurf3D_le_one (p : ℝ × ℝ) : |cosSurf3D p| ≤ 1 := by
  rw [cosSurf3D_def, abs_mul]
  simpa using mul_le_mul (Real.abs_cos_le_one p.1) (Real.abs_cos_le_one p.2)
    (abs_nonneg _) zero_le_one

theorem cosSurf3D_periodic_x (x y : ℝ) : cosSurf3D (x + 2 * Real.pi, y) = cosSurf3D (x, y) := by
  simp [Real.cos_add_two_pi]

theorem cosSurf3D_periodic_y (x y : ℝ) : cosSurf3D (x, y + 2 * Real.pi) = cosSurf3D (x, y) := by
  simp [Real.cos_add_two_pi]

/-- Strict Fréchet derivative of `cosSurf3D` on `ℝ × ℝ`. -/
theorem hasStrictFDerivAt_cosSurf3D (p : ℝ × ℝ) :
    HasStrictFDerivAt cosSurf3D
      (cosSurf3DX p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        cosSurf3DY p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 := (Real.hasStrictDerivAt_cos p.1).comp_hasStrictFDerivAt p
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have h2 := (Real.hasStrictDerivAt_cos p.2).comp_hasStrictFDerivAt p
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have heq : cosSurf3D = fun q : ℝ × ℝ ↦ Real.cos q.1 * Real.cos q.2 := by
    ext q; exact cosSurf3D_def q
  rw [heq]
  refine (h1.fun_mul h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [cosSurf3DX_def, cosSurf3DY_def]; ring

theorem contDiff_cosSurf3D (n : WithTop ℕ∞) : ContDiff ℝ n cosSurf3D := by
  have heq : cosSurf3D = fun q : ℝ × ℝ ↦ Real.cos q.1 * Real.cos q.2 := by
    ext q; exact cosSurf3D_def q
  rw [heq]
  exact (Real.contDiff_cos.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)

/-- 3D corrugated waveguide map for `f(x, y) = cos x * cos y`. -/
noncomputable def cosWaveguide3D (ε τ : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  corrugated3DMap cosSurf3DX cosSurf3DY ε τ z

theorem cosWaveguide3D_def (ε τ : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    cosWaveguide3D ε τ z = corrugated3DMap cosSurf3DX cosSurf3DY ε τ z := by rfl

@[simp] theorem cosWaveguide3D_apply (ε τ x y vx vy : ℝ) :
    cosWaveguide3D ε τ ((x, y), (vx, vy)) =
      corrugated3DMap cosSurf3DX cosSurf3DY ε τ ((x, y), (vx, vy)) := by rfl

/-- On the invariant slice `y = 0, v_y = 0`, the 3D transit equation reduces to `transitEq2D`
for `Real.cos` (`L968`). -/
theorem transitEq3D_cos_y_zero (ε x vx τ : ℝ) :
    transitEq3D cosSurf3D ε x 0 vx 0 τ = transitEq2D Real.cos ε x vx τ := by
  simp [transitEq3D_def, transitEq2D_def]

/-- On `y = 0, v_y = 0`, `cosWaveguide3D` reduces to `cosWaveguide2D` embedded in 4D (`L968`). -/
theorem cosWaveguide3D_y_zero (ε τ x vx : ℝ) :
    cosWaveguide3D ε τ ((x, 0), (vx, 0)) =
      let z₁ := cosWaveguide2D ε τ (x, vx)
      ((z₁.1, 0), (z₁.2, 0)) := by
  simp only [cosWaveguide3D_apply, corrugated3DMap_apply, cosWaveguide2D_apply,
    corrugated2DMap_apply, cosSurf3DX_apply, cosSurf3DY_apply]
  simp only [mul_zero, add_zero, sub_zero, zero_mul, Real.sin_zero,
    Real.cos_zero, mul_one, zero_pow two_ne_zero, zero_div]
  have hvx₁ : vx - 2 * (ε * -Real.sin (x + τ * vx)) *
      (ε * -Real.sin (x + τ * vx) * vx - Real.sqrt (1 - vx ^ 2)) /
      (1 + ε ^ 2 * (-Real.sin (x + τ * vx)) ^ 2) =
      vx - 2 * (ε ^ 2 * (-Real.sin (x + τ * vx)) ^ 2 * vx -
        ε * -Real.sin (x + τ * vx) * Real.sqrt (1 - vx ^ 2)) /
      (1 + ε ^ 2 * (-Real.sin (x + τ * vx)) ^ 2) := by ring
  rw [hvx₁]

/-- Iterating any 4D `cosWaveguide3D` step map whose transit-time selector agrees on `y = v_y = 0`
with a 2D selector `τ₂` preserves the `(x, v_x)` plane and matches `M₂^[n]` (`L968`). -/
theorem cosWaveguide3D_iterate_y_zero {ε : ℝ} {τ₄ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} {τ₂ : ℝ × ℝ → ℝ}
    (hτ : ∀ x vx, τ₄ ((x, 0), (vx, 0)) = τ₂ (x, vx)) (n : ℕ) (x vx : ℝ) :
    (fun z ↦ cosWaveguide3D ε (τ₄ z) z)^[n] ((x, 0), (vx, 0)) =
      let w := (fun u ↦ cosWaveguide2D ε (τ₂ u) u)^[n] (x, vx)
      ((w.1, 0), (w.2, 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    dsimp only
    rw [hτ, cosWaveguide3D_y_zero]

/-- Diagonal-slice profile `g(x') = (1/2) (cos(√2 x') + 1)` under `π/4` rotation (`L974`). -/
noncomputable def cosDiagProfile3D (x' : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.cos (Real.sqrt 2 * x') + 1)

theorem cosDiagProfile3D_def (x' : ℝ) :
    cosDiagProfile3D x' = (1 / 2 : ℝ) * (Real.cos (Real.sqrt 2 * x') + 1) := by rfl

/-- Derivative `g'(x') = -(√2 / 2) sin(√2 x')` of `cosDiagProfile3D`. -/
noncomputable def cosDiagProfile3D_deriv (x' : ℝ) : ℝ :=
  -(Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * x')

theorem cosDiagProfile3D_deriv_def (x' : ℝ) :
    cosDiagProfile3D_deriv x' = -(Real.sqrt 2 / 2) * Real.sin (Real.sqrt 2 * x') := by rfl

theorem hasStrictDerivAt_cosDiagProfile3D (x' : ℝ) :
    HasStrictDerivAt cosDiagProfile3D (cosDiagProfile3D_deriv x') x' := by
  have hlin : HasStrictDerivAt (fun u : ℝ ↦ Real.sqrt 2 * u) (Real.sqrt 2) x' := by
    simpa using (hasStrictDerivAt_id x').const_mul (Real.sqrt 2)
  have hcos := ((Real.hasStrictDerivAt_cos (Real.sqrt 2 * x')).comp x' hlin).add_const 1
  refine (hcos.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [cosDiagProfile3D_deriv_def]; ring

/-- Periodicity of `cosDiagProfile3D` with period `√2 π` (`L974`–`L975`). -/
theorem cosDiagProfile3D_periodic (x' : ℝ) :
    cosDiagProfile3D (x' + Real.sqrt 2 * Real.pi) = cosDiagProfile3D x' := by
  have h2 : Real.sqrt 2 * (x' + Real.sqrt 2 * Real.pi) = Real.sqrt 2 * x' + 2 * Real.pi := by
    calc Real.sqrt 2 * (x' + Real.sqrt 2 * Real.pi)
        = Real.sqrt 2 * x' + (Real.sqrt 2 * Real.sqrt 2) * Real.pi := by ring
      _ = Real.sqrt 2 * x' + 2 * Real.pi := by rw [Real.mul_self_sqrt (by norm_num)]
  rw [cosDiagProfile3D_def, cosDiagProfile3D_def, h2, Real.cos_add_two_pi]

/-- On the diagonal `x = y`, `cosSurf3D (x, x) = cosDiagProfile3D (√2 x)` (`L974`). -/
theorem cosSurf3D_diag (x : ℝ) :
    cosSurf3D (x, x) = cosDiagProfile3D (Real.sqrt 2 * x) := by
  have h2 : Real.sqrt 2 * (Real.sqrt 2 * x) = 2 * x := by
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  rw [cosSurf3D_apply, cosDiagProfile3D_def, h2, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq x]

/-- Diagonal `π/4` reduction of the 3D transit equation to 2D (`L970`–`L975`). -/
theorem transitEq3D_cos_diag (ε x v τ : ℝ) :
    transitEq3D cosSurf3D ε x x v v τ =
      transitEq2D cosDiagProfile3D ε (Real.sqrt 2 * x) (Real.sqrt 2 * v) τ := by
  have hsq : (Real.sqrt 2 * v) ^ 2 = 2 * v ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [transitEq3D_def, transitEq2D_def,
    show Real.sqrt 2 * x + τ * (Real.sqrt 2 * v) = Real.sqrt 2 * (x + τ * v) by ring,
    ← cosSurf3D_diag (x + τ * v), hsq]
  ring_nf

/-- Exact conjugacy on the diagonal `π/4` invariant plane `x = y, v_x = v_y`: `cosWaveguide3D`
preserves `x = y, v_x = v_y` and reduces to `corrugated2DMap cosDiagProfile3D_deriv` in
rotated coordinates `x' = √2 x, v' = √2 v` (`L969`–`L975`). -/
theorem cosWaveguide3D_diag (ε τ x v : ℝ) :
    cosWaveguide3D ε τ ((x, x), (v, v)) =
      let z₁ := corrugated2DMap cosDiagProfile3D_deriv ε τ (Real.sqrt 2 * x, Real.sqrt 2 * v)
      ((z₁.1 / Real.sqrt 2, z₁.1 / Real.sqrt 2), (z₁.2 / Real.sqrt 2, z₁.2 / Real.sqrt 2)) := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2u : ∀ u : ℝ, Real.sqrt 2 * (Real.sqrt 2 * u) = 2 * u := fun u ↦ by
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  set u := x + τ * v
  have hfx_eq : cosSurf3DX (u, u) = cosDiagProfile3D_deriv (Real.sqrt 2 * u) / Real.sqrt 2 := by
    rw [cosSurf3DX_apply, cosDiagProfile3D_deriv_def, h2u u, Real.sin_two_mul]
    field_simp [hs2_ne]
  have hfy_eq : cosSurf3DY (u, u) = cosSurf3DX (u, u) := by
    rw [cosSurf3DY_apply, cosSurf3DX_apply]; ring
  set g' := cosDiagProfile3D_deriv (Real.sqrt 2 * u)
  have hf_sum : cosSurf3DX (u, u) ^ 2 + cosSurf3DY (u, u) ^ 2 = g' ^ 2 := by
    rw [hfy_eq, hfx_eq, div_pow, hs2_sq]; ring
  have hfxv : cosSurf3DX (u, u) * v + cosSurf3DY (u, u) * v = g' * (Real.sqrt 2 * v) := by
    rw [hfy_eq, hfx_eq]; field_simp [hs2_ne]; rw [hs2_sq]; ring
  have hv_sq : 1 - v ^ 2 - v ^ 2 = 1 - (Real.sqrt 2 * v) ^ 2 := by
    rw [mul_pow, hs2_sq]; ring
  simp only [cosWaveguide3D_apply, corrugated3DMap_apply, corrugated2DMap_apply,
    show Real.sqrt 2 * x + τ * (Real.sqrt 2 * v) = Real.sqrt 2 * u from by dsimp only [u]; ring]
  rw [hf_sum, hv_sq]
  have hcongr : ε * cosSurf3DX (u, u) * v + ε * cosSurf3DY (u, u) * v -
      Real.sqrt (1 - (Real.sqrt 2 * v) ^ 2) =
      ε * g' * (Real.sqrt 2 * v) - Real.sqrt (1 - (Real.sqrt 2 * v) ^ 2) := by
    rw [show ε * cosSurf3DX (u, u) * v + ε * cosSurf3DY (u, u) * v =
      ε * (cosSurf3DX (u, u) * v + cosSurf3DY (u, u) * v) by ring, hfxv]; ring
  set vz := Real.sqrt (1 - (Real.sqrt 2 * v) ^ 2)
  set den := 1 + ε ^ 2 * g' ^ 2
  set v₁' := Real.sqrt 2 * v - 2 * (ε ^ 2 * g' ^ 2 * (Real.sqrt 2 * v) - ε * g' * vz) / den
  have hv₁_x : v - 2 * (ε * cosSurf3DX (u, u)) *
      (ε * cosSurf3DX (u, u) * v + ε * cosSurf3DY (u, u) * v - vz) / den = v₁' / Real.sqrt 2 := by
    rw [hcongr, hfx_eq]; dsimp only [v₁', g']
    field_simp [hs2_ne, (by positivity : den ≠ 0)]
  have hv₁_y : v - 2 * (ε * cosSurf3DY (u, u)) *
      (ε * cosSurf3DX (u, u) * v + ε * cosSurf3DY (u, u) * v - vz) / den = v₁' / Real.sqrt 2 := by
    rw [hfy_eq]; rw [hfy_eq] at hv₁_x; exact hv₁_x
  have hv₁_sq : 1 - (v₁' / Real.sqrt 2) ^ 2 - (v₁' / Real.sqrt 2) ^ 2 = 1 - v₁' ^ 2 := by
    rw [div_pow, hs2_sq]; ring
  ext <;> dsimp only
  · rw [hv₁_x, hv₁_y, hv₁_sq]; field_simp [hs2_ne]
  · rw [hv₁_x, hv₁_y, hv₁_sq]; field_simp [hs2_ne]
  · exact hv₁_x
  · exact hv₁_y

/-- `n`-step iterate conjugacy on the diagonal `π/4` invariant plane `x = y, v_x = v_y`. -/
theorem cosWaveguide3D_iterate_diag {ε : ℝ} {τ₄ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} {τ₂ : ℝ × ℝ → ℝ}
    (hτ : ∀ x v, τ₄ ((x, x), (v, v)) = τ₂ (Real.sqrt 2 * x, Real.sqrt 2 * v))
    (n : ℕ) (x v : ℝ) :
    (fun z ↦ cosWaveguide3D ε (τ₄ z) z)^[n] ((x, x), (v, v)) =
      let w := (fun u ↦ corrugated2DMap cosDiagProfile3D_deriv ε (τ₂ u) u)^[n]
        (Real.sqrt 2 * x, Real.sqrt 2 * v)
      ((w.1 / Real.sqrt 2, w.1 / Real.sqrt 2), (w.2 / Real.sqrt 2, w.2 / Real.sqrt 2)) := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    ext <;> dsimp only <;> field_simp [hs2_ne]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    dsimp only
    set w := (fun u ↦ corrugated2DMap cosDiagProfile3D_deriv ε (τ₂ u) u)^[n]
      (Real.sqrt 2 * x, Real.sqrt 2 * v)
    rw [hτ, cosWaveguide3D_diag,
      show Real.sqrt 2 * (w.1 / Real.sqrt 2) = w.1 by field_simp [hs2_ne],
      show Real.sqrt 2 * (w.2 / Real.sqrt 2) = w.2 by field_simp [hs2_ne], Prod.mk.eta]

end CosineWaveguide3D

section Cosine3DFixedPointsAndTaylor

/-- Embed two `2 × 2` (`Fin 1 ⊕ Fin 1`) symplectic-type matrices `(A, B)` as a decoupled
`4 × 4` (`Fin 2 ⊕ Fin 2`) matrix acting on `(x, y, v_x, v_y)`. -/
def diagSumBlocks (A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal ![A (Sum.inl 0) (Sum.inl 0), B (Sum.inl 0) (Sum.inl 0)])
    (Matrix.diagonal ![A (Sum.inl 0) (Sum.inr 0), B (Sum.inl 0) (Sum.inr 0)])
    (Matrix.diagonal ![A (Sum.inr 0) (Sum.inl 0), B (Sum.inr 0) (Sum.inl 0)])
    (Matrix.diagonal ![A (Sum.inr 0) (Sum.inr 0), B (Sum.inr 0) (Sum.inr 0)])

theorem diagSumBlocks_def (A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    diagSumBlocks A B = Matrix.fromBlocks
      (Matrix.diagonal ![A (Sum.inl 0) (Sum.inl 0), B (Sum.inl 0) (Sum.inl 0)])
      (Matrix.diagonal ![A (Sum.inl 0) (Sum.inr 0), B (Sum.inl 0) (Sum.inr 0)])
      (Matrix.diagonal ![A (Sum.inr 0) (Sum.inl 0), B (Sum.inr 0) (Sum.inl 0)])
      (Matrix.diagonal ![A (Sum.inr 0) (Sum.inr 0), B (Sum.inr 0) (Sum.inr 0)]) := by rfl

theorem diagSumBlocks_mul (A₁ B₁ A₂ B₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    diagSumBlocks A₁ B₁ * diagSumBlocks A₂ B₂ = diagSumBlocks (A₁ * A₂) (B₁ * B₂) := by
  simp only [diagSumBlocks_def, Matrix.fromBlocks_multiply, Matrix.diagonal_mul_diagonal]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem diagSumBlocks_one :
    diagSumBlocks (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagSumBlocks_def]

theorem diagSumBlocks_transpose (A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    (diagSumBlocks A B)ᵀ = diagSumBlocks Aᵀ Bᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagSumBlocks_def]

theorem diagSumBlocks_pow (A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (n : ℕ) :
    (diagSumBlocks A B) ^ n = diagSumBlocks (A ^ n) (B ^ n) := by
  induction n with
  | zero => simp [diagSumBlocks_one]
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, diagSumBlocks_mul]

private lemma J_fin_two_eq_diagSumBlocks :
    Matrix.J (Fin 2) ℝ = diagSumBlocks (Matrix.J (Fin 1) ℝ) (Matrix.J (Fin 1) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.J, diagSumBlocks_def]

/-- Decoupled `4 × 4` block matrix `diagSumBlocks A B` lies in `Matrix.symplecticGroup (Fin 2) ℝ`
if and only if `A` and `B` both lie in `Matrix.symplecticGroup (Fin 1) ℝ`. -/
theorem diagSumBlocks_mem_symplecticGroup_iff
    {A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} :
    diagSumBlocks A B ∈ Matrix.symplecticGroup (Fin 2) ℝ ↔
      A ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧ B ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
  rw [SymplecticGroup.mem_iff', SymplecticGroup.mem_iff', SymplecticGroup.mem_iff',
    diagSumBlocks_transpose, J_fin_two_eq_diagSumBlocks, diagSumBlocks_mul, diagSumBlocks_mul]
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j
    · simpa [diagSumBlocks_def] using congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
    · simpa [diagSumBlocks_def] using congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
    · simpa [diagSumBlocks_def] using congrFun (congrFun h (Sum.inr 0)) (Sum.inl 0)
    · simpa [diagSumBlocks_def] using congrFun (congrFun h (Sum.inr 0)) (Sum.inr 0)
    · simpa [diagSumBlocks_def] using congrFun (congrFun h (Sum.inl 1)) (Sum.inl 1)
    · simpa [diagSumBlocks_def] using congrFun (congrFun h (Sum.inl 1)) (Sum.inr 1)
    · simpa [diagSumBlocks_def] using congrFun (congrFun h (Sum.inr 1)) (Sum.inl 1)
    · simpa [diagSumBlocks_def] using congrFun (congrFun h (Sum.inr 1)) (Sum.inr 1)
  · rintro ⟨hA, hB⟩; rw [hA, hB]

/-- Exact Lyapunov-error additivity `E_L^2(diagSumBlocks A B) = E_L^2(A) + E_L^2(B)`. -/
theorem lyapunovErrorSq_diagSumBlocks (A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    lyapunovErrorSq (diagSumBlocks A B) = lyapunovErrorSq A + lyapunovErrorSq B := by
  simp only [lyapunovErrorSq_eq_sum_sq, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  simp [diagSumBlocks_def]; ring

/-- Whenever the decoupled transverse block `B` is symplectic, `E_L^2(diagSumBlocks A B) ≥ E_L^2(A)
+ 2 > E_L^2(A)` strictly (`L1050`–`L1060`). -/
theorem lyapunovErrorSq_lt_diagSumBlocks_of_symplectic
    (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    {B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    (hB : B ∈ Matrix.symplecticGroup (Fin 1) ℝ) :
    lyapunovErrorSq A + 2 ≤ lyapunovErrorSq (diagSumBlocks A B) ∧
      lyapunovErrorSq A < lyapunovErrorSq (diagSumBlocks A B) := by
  have h2 : (2 : ℝ) ≤ lyapunovErrorSq B := by
    simpa using two_mul_card_le_lyapunovErrorSq_of_mem_symplecticGroup hB
  rw [lyapunovErrorSq_diagSumBlocks]; exact ⟨by linarith, by linarith⟩

/-- Continuous linear map on `(ℝ × ℝ) × (ℝ × ℝ)` induced by a `Matrix (Fin 2 ⊕ Fin 2)
(Fin 2 ⊕ Fin 2) ℝ`. -/
noncomputable def prod4DMatrixCLM (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  let prX := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let prY := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let prVX := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  let prVY := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  let row (a : Fin 2 ⊕ Fin 2) : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    M a (Sum.inl 0) • prX + M a (Sum.inl 1) • prY +
      M a (Sum.inr 0) • prVX + M a (Sum.inr 1) • prVY
  (row (Sum.inl 0)).prod (row (Sum.inl 1)) |>.prod ((row (Sum.inr 0)).prod (row (Sum.inr 1)))

@[simp] theorem prod4DMatrixCLM_apply (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (x y vx vy : ℝ) :
    prod4DMatrixCLM M ((x, y), (vx, vy)) =
      ((M (Sum.inl 0) (Sum.inl 0) * x + M (Sum.inl 0) (Sum.inl 1) * y +
          M (Sum.inl 0) (Sum.inr 0) * vx + M (Sum.inl 0) (Sum.inr 1) * vy,
        M (Sum.inl 1) (Sum.inl 0) * x + M (Sum.inl 1) (Sum.inl 1) * y +
          M (Sum.inl 1) (Sum.inr 0) * vx + M (Sum.inl 1) (Sum.inr 1) * vy),
       (M (Sum.inr 0) (Sum.inl 0) * x + M (Sum.inr 0) (Sum.inl 1) * y +
          M (Sum.inr 0) (Sum.inr 0) * vx + M (Sum.inr 0) (Sum.inr 1) * vy,
        M (Sum.inr 1) (Sum.inl 0) * x + M (Sum.inr 1) (Sum.inl 1) * y +
          M (Sum.inr 1) (Sum.inr 0) * vx + M (Sum.inr 1) (Sum.inr 1) * vy)) := by
  simp [prod4DMatrixCLM]

/-- `prod4DMatrixCLM (diagSumBlocks A B)` decouples into independent 2D maps on `(x, v_x)` and
`(y, v_y)` (`eq32`). -/
theorem prod4DMatrixCLM_diagSumBlocks (A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (x y vx vy : ℝ) :
    prod4DMatrixCLM (diagSumBlocks A B) ((x, y), (vx, vy)) =
      (((prodMatrixCLM A (x, vx)).1, (prodMatrixCLM B (y, vy)).1),
       ((prodMatrixCLM A (x, vx)).2, (prodMatrixCLM B (y, vy)).2)) := by
  simp [prod4DMatrixCLM_apply, prodMatrixCLM_apply, diagSumBlocks_def]

/-- Exact `eq32` linearized map formula for `diagSumBlocks (cosEllipticMatrix ε)
(cosEllipticMatrix ε)`. -/
theorem prod4DMatrixCLM_cosElliptic4D (ε x y vx vy : ℝ) :
    let τ := 1 + ε
    let vx₁ := vx - 2 * ε * (x + τ * vx); let vy₁ := vy - 2 * ε * (y + τ * vy)
    prod4DMatrixCLM (diagSumBlocks (cosEllipticMatrix ε) (cosEllipticMatrix ε)) ((x, y), (vx, vy)) =
      ((x + τ * (vx + vx₁), y + τ * (vy + vy₁)), (vx₁, vy₁)) := by
  dsimp only
  rw [prod4DMatrixCLM_diagSumBlocks, prodMatrixCLM_cosEllipticMatrix,
    prodMatrixCLM_cosEllipticMatrix]

private lemma abs_cos_sub_taylor2_le (u : ℝ) : |Real.cos u - (1 - u ^ 2 / 2)| ≤ u ^ 4 / 2 := by
  have h1cos : ∀ t : ℝ, |1 - Real.cos t| ≤ t ^ 2 / 2 := fun t ↦ by
    have h2 : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      have hc := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at hc
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    rw [h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sq]
    linarith
  have hsin : ∀ t : ℝ, |Real.sin t - t| ≤ |t| ^ 3 / 2 := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; simp
    · let g : ℝ → ℝ := fun r ↦ Real.sin r - r
      have hg : ∀ r : ℝ, HasDerivAt g (Real.cos r - 1) r := fun r ↦
        (Real.hasDerivAt_sin r).sub (hasDerivAt_id r)
      have hmvt : ∀ {a b : ℝ}, a < b → (a = 0 ∧ b = t ∨ a = t ∧ b = 0) →
          |g t| ≤ |t| ^ 3 / 2 := by
        intro a b hab hcases
        obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope g (fun r ↦ Real.cos r - 1) hab
          (continuous_iff_continuousAt.mpr fun r ↦ (hg r).continuousAt).continuousOn
          (fun r _ ↦ hg r)
        have hg0 : g 0 = 0 := by simp [g]
        have hgt : g t = t * (Real.cos c - 1) := by
          have hs := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
        have hc_abs : |c| ≤ |t| := by
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [abs_of_pos hab, abs_of_pos hcIoo.1]; exact hcIoo.2.le
          · rw [abs_of_neg hab, abs_of_neg hcIoo.2]; linarith [hcIoo.1]
        have hcos1 : |Real.cos c - 1| ≤ t ^ 2 / 2 := by
          rw [abs_sub_comm]; refine (h1cos c).trans ?_
          rw [← sq_abs c, ← sq_abs t]
          have hcsq : |c| ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (abs_nonneg c) hc_abs 2
          linarith
        rw [hgt, abs_mul, show |t| ^ 3 / 2 = |t| * (t ^ 2 / 2) by rw [← sq_abs t]; ring]
        exact mul_le_mul_of_nonneg_left hcos1 (abs_nonneg t)
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · exact hmvt hlt (Or.inr ⟨rfl, rfl⟩)
      · exact hmvt hgt (Or.inl ⟨rfl, rfl⟩)
  by_cases hu : u = 0
  · subst hu; simp
  · let g : ℝ → ℝ := fun r ↦ Real.cos r - (1 - r ^ 2 / 2)
    have hg : ∀ r : ℝ, HasDerivAt g (r - Real.sin r) r := fun r ↦ by
      have h1 := ((hasDerivAt_pow 2 r).div_const 2).const_sub (1 : ℝ)
      exact ((Real.hasDerivAt_cos r).sub h1).congr_deriv (by ring)
    have hmvt : ∀ {a b : ℝ}, a < b → (a = 0 ∧ b = u ∨ a = u ∧ b = 0) → |g u| ≤ u ^ 4 / 2 := by
      intro a b hab hcases
      obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope g (fun r ↦ r - Real.sin r) hab
        (continuous_iff_continuousAt.mpr fun r ↦ (hg r).continuousAt).continuousOn
        (fun r _ ↦ hg r)
      have hg0 : g 0 = 0 := by simp [g]
      have hgu : g u = u * (c - Real.sin c) := by
        have hs := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      have hc_abs : |c| ≤ |u| := by
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [abs_of_pos hab, abs_of_pos hcIoo.1]; exact hcIoo.2.le
        · rw [abs_of_neg hab, abs_of_neg hcIoo.2]; linarith [hcIoo.1]
      have hc3 : |c| ^ 3 ≤ |u| ^ 3 := pow_le_pow_left₀ (abs_nonneg c) hc_abs 3
      have hcs : |c - Real.sin c| ≤ |u| ^ 3 / 2 := by
        rw [abs_sub_comm]; exact (hsin c).trans (by linarith)
      rw [hgu, abs_mul, show u ^ 4 / 2 = |u| * (|u| ^ 3 / 2) by
        rw [show u ^ 4 = |u| ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]; ring]
      exact mul_le_mul_of_nonneg_left hcs (abs_nonneg u)
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · exact hmvt hlt (Or.inr ⟨rfl, rfl⟩)
    · exact hmvt hgt (Or.inl ⟨rfl, rfl⟩)

/-- Local Taylor approximation `f(x, y) = 1 - (1/2)(x² + y²) + O((x² + y²)²)` near `(0, 0)`
(`L986`). -/
theorem cosSurf3D_taylor_zero {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1) :
    |cosSurf3D (x, y) - (1 - (1 / 2 : ℝ) * (x ^ 2 + y ^ 2))| ≤ (x ^ 2 + y ^ 2) ^ 2 := by
  have hx1 : x ^ 2 ≤ 1 := by linarith [sq_nonneg y]
  have hx_bnd : |1 - x ^ 2 / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [sq_nonneg x]⟩
  have hsplit : cosSurf3D (x, y) - (1 - (1 / 2 : ℝ) * (x ^ 2 + y ^ 2)) =
      (Real.cos x - (1 - x ^ 2 / 2)) * Real.cos y +
        (1 - x ^ 2 / 2) * (Real.cos y - (1 - y ^ 2 / 2)) + x ^ 2 * y ^ 2 / 4 := by
    rw [cosSurf3D_apply]; ring
  have ht1 : |(Real.cos x - (1 - x ^ 2 / 2)) * Real.cos y| ≤ x ^ 4 / 2 := by
    rw [abs_mul]
    calc |Real.cos x - (1 - x ^ 2 / 2)| * |Real.cos y| ≤ (x ^ 4 / 2) * 1 :=
          mul_le_mul (abs_cos_sub_taylor2_le x) (Real.abs_cos_le_one y) (abs_nonneg _)
            (by positivity)
      _ = x ^ 4 / 2 := mul_one _
  have ht2 : |(1 - x ^ 2 / 2) * (Real.cos y - (1 - y ^ 2 / 2))| ≤ y ^ 4 / 2 := by
    rw [abs_mul]
    calc |1 - x ^ 2 / 2| * |Real.cos y - (1 - y ^ 2 / 2)| ≤ 1 * (y ^ 4 / 2) :=
          mul_le_mul hx_bnd (abs_cos_sub_taylor2_le y) (abs_nonneg _) zero_le_one
      _ = y ^ 4 / 2 := one_mul _
  have ht3 : |x ^ 2 * y ^ 2 / 4| = x ^ 2 * y ^ 2 / 4 := abs_of_nonneg (by positivity)
  rw [hsplit]
  have htri := abs_add_le ((Real.cos x - (1 - x ^ 2 / 2)) * Real.cos y +
      (1 - x ^ 2 / 2) * (Real.cos y - (1 - y ^ 2 / 2))) (x ^ 2 * y ^ 2 / 4)
  have htri2 := abs_add_le ((Real.cos x - (1 - x ^ 2 / 2)) * Real.cos y)
      ((1 - x ^ 2 / 2) * (Real.cos y - (1 - y ^ 2 / 2)))
  nlinarith [htri, htri2, ht1, ht2, ht3, sq_nonneg (x ^ 2), sq_nonneg (y ^ 2),
    mul_nonneg (sq_nonneg x) (sq_nonneg y)]

/-- Local Taylor approximation `f(x, y) = -1 + (1/2)(x² + (y - π)²) + O((x² + (y - π)²)²)` near
`(0, π)` (repaired from `L1004` printed `+1`). -/
theorem cosSurf3D_taylor_zero_pi {x y : ℝ} (hxy : x ^ 2 + (y - Real.pi) ^ 2 ≤ 1) :
    |cosSurf3D (x, y) - (-1 + (1 / 2 : ℝ) * (x ^ 2 + (y - Real.pi) ^ 2))| ≤
      (x ^ 2 + (y - Real.pi) ^ 2) ^ 2 := by
  have hcos : cosSurf3D (x, y) = -cosSurf3D (x, y - Real.pi) := by
    rw [cosSurf3D_apply, cosSurf3D_apply,
      show y = (y - Real.pi) + Real.pi by ring, Real.cos_add_pi]; ring
  rw [hcos, show -cosSurf3D (x, y - Real.pi) - (-1 + (1 / 2 : ℝ) * (x ^ 2 + (y - Real.pi) ^ 2)) =
      -(cosSurf3D (x, y - Real.pi) - (1 - (1 / 2 : ℝ) * (x ^ 2 + (y - Real.pi) ^ 2))) by ring,
    abs_neg]
  exact cosSurf3D_taylor_zero hxy

/-- Counterexample showing `L1004` printed `1 + (1/2)(x² + (y - π)²)` disagrees with `cosSurf3D`
at `(0, π)` (`-1 ≠ 1`). -/
theorem l1004_paper_taylor_counterexample :
    cosSurf3D (0, Real.pi) = -1 ∧
      cosSurf3D (0, Real.pi) ≠ 1 + (1 / 2 : ℝ) * (0 ^ 2 + (Real.pi - Real.pi) ^ 2) := by
  refine ⟨by simp, by simp; norm_num⟩

/-- Elliptic critical points `(0, 0), (±π, ±π), (±π, ∓π)` of `cosSurf3D` (`L1005`–`L1006`). -/
theorem cosSurf3D_elliptic_critical_mem :
    ∀ p ∈ ([(0, 0), (Real.pi, Real.pi), (-Real.pi, -Real.pi),
      (Real.pi, -Real.pi), (-Real.pi, Real.pi)] : List (ℝ × ℝ)),
      Real.sin p.1 = 0 ∧ Real.sin p.2 = 0 ∧ Real.cos p.1 * Real.cos p.2 = 1 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · simp
  · rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · rcases List.mem_singleton.mp hp with rfl; simp

/-- Hyperbolic critical points `(0, ±π), (±π, 0)` of `cosSurf3D` (`L1006`). -/
theorem cosSurf3D_hyperbolic_critical_mem :
    ∀ p ∈ ([(0, Real.pi), (0, -Real.pi), (Real.pi, 0), (-Real.pi, 0)] : List (ℝ × ℝ)),
      Real.sin p.1 = 0 ∧ Real.sin p.2 = 0 ∧ Real.cos p.1 * Real.cos p.2 = -1 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · simp
  · rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · rcases List.mem_singleton.mp hp with rfl; simp

/-- Properties of elliptic critical points `(xc, yc)` of `cosSurf3D`: global max (`+1`),
zero gradient, `τ = 1 + ε`, fixed point `((xc, yc), (0, 0))`, and downward reflection. -/
theorem cosSurf3D_elliptic_fixed {xc yc : ℝ}
    (hsx : Real.sin xc = 0) (hsy : Real.sin yc = 0) (hcc : Real.cos xc * Real.cos yc = 1)
    (ε τ : ℝ) :
    cosSurf3D (xc, yc) = 1 ∧ cosSurf3DX (xc, yc) = 0 ∧ cosSurf3DY (xc, yc) = 0 ∧
      (∀ p : ℝ × ℝ, cosSurf3D p ≤ cosSurf3D (xc, yc)) ∧
      (transitEq3D cosSurf3D ε xc yc 0 0 τ = 0 ↔ τ = 1 + ε) ∧
      cosWaveguide3D ε (1 + ε) ((xc, yc), (0, 0)) = ((xc, yc), (0, 0)) ∧
      reflectedVel3D cosSurf3DX cosSurf3DY ε (1 + ε) xc yc 0 0 2 = -1 := by
  refine ⟨by rw [cosSurf3D_apply, hcc], by simp [hsx], by simp [hsy], fun p ↦ ?_, ?_, ?_, ?_⟩
  · rw [cosSurf3D_apply, cosSurf3D_apply, hcc]
    exact (abs_le.mp (abs_cosSurf3D_le_one p)).2
  · simp only [transitEq3D_def, mul_zero, add_zero, sub_zero, zero_pow two_ne_zero, Real.sqrt_one,
      cosSurf3D_apply, hcc, mul_one]
    constructor <;> intro h <;> linarith
  · simp [cosWaveguide3D_apply, corrugated3DMap_apply, hsx, hsy]
  · simp [reflectedVel3D_def, normalVec3D_def, hsx, hsy]; norm_num

/-- Properties of hyperbolic critical points `(xc, yc)` of `cosSurf3D`: global min (`-1`),
zero gradient, `τ = 1 - ε`, fixed point `((xc, yc), (0, 0))`, and downward reflection. -/
theorem cosSurf3D_hyperbolic_fixed {xc yc : ℝ}
    (hsx : Real.sin xc = 0) (hsy : Real.sin yc = 0) (hcc : Real.cos xc * Real.cos yc = -1)
    (ε τ : ℝ) :
    cosSurf3D (xc, yc) = -1 ∧ cosSurf3DX (xc, yc) = 0 ∧ cosSurf3DY (xc, yc) = 0 ∧
      (∀ p : ℝ × ℝ, cosSurf3D (xc, yc) ≤ cosSurf3D p) ∧
      (transitEq3D cosSurf3D ε xc yc 0 0 τ = 0 ↔ τ = 1 - ε) ∧
      cosWaveguide3D ε (1 - ε) ((xc, yc), (0, 0)) = ((xc, yc), (0, 0)) ∧
      reflectedVel3D cosSurf3DX cosSurf3DY ε (1 - ε) xc yc 0 0 2 = -1 := by
  refine ⟨by rw [cosSurf3D_apply, hcc], by simp [hsx], by simp [hsy], fun p ↦ ?_, ?_, ?_, ?_⟩
  · rw [cosSurf3D_apply, cosSurf3D_apply, hcc]
    exact (abs_le.mp (abs_cosSurf3D_le_one p)).1
  · simp only [transitEq3D_def, mul_zero, add_zero, sub_zero, zero_pow two_ne_zero, Real.sqrt_one,
      cosSurf3D_apply, hcc, mul_neg_one]
    constructor <;> intro h <;> linarith
  · simp [cosWaveguide3D_apply, corrugated3DMap_apply, hsx, hsy]
  · simp [reflectedVel3D_def, normalVec3D_def, hsx, hsy]; norm_num

/-- Symplectic `2 × 2` critical-point block `[[1 + 2 k τ, 2 τ + 2 k τ²], [2 k, 1 + 2 k τ]]`. -/
noncomputable def critBlockMat (k τ : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1 + 2 * k * τ)
    (Matrix.of fun _ _ ↦ 2 * τ + 2 * k * τ ^ 2) (Matrix.of fun _ _ ↦ 2 * k)
    (Matrix.of fun _ _ ↦ 1 + 2 * k * τ)

theorem critBlockMat_def (k τ : ℝ) :
    critBlockMat k τ =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1 + 2 * k * τ)
        (Matrix.of fun _ _ ↦ 2 * τ + 2 * k * τ ^ 2) (Matrix.of fun _ _ ↦ 2 * k)
        (Matrix.of fun _ _ ↦ 1 + 2 * k * τ) := by rfl

@[simp] theorem critBlockMat_inl_inl (k τ : ℝ) :
    critBlockMat k τ (Sum.inl 0) (Sum.inl 0) = 1 + 2 * k * τ := by rfl

@[simp] theorem critBlockMat_inl_inr (k τ : ℝ) :
    critBlockMat k τ (Sum.inl 0) (Sum.inr 0) = 2 * τ + 2 * k * τ ^ 2 := by rfl

@[simp] theorem critBlockMat_inr_inl (k τ : ℝ) :
    critBlockMat k τ (Sum.inr 0) (Sum.inl 0) = 2 * k := by rfl

@[simp] theorem critBlockMat_inr_inr (k τ : ℝ) :
    critBlockMat k τ (Sum.inr 0) (Sum.inr 0) = 1 + 2 * k * τ := by rfl

theorem critBlockMat_det (k τ : ℝ) : (critBlockMat k τ).det = 1 := by
  rw [← Matrix.det_reindex_self (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2), Matrix.det_fin_two]
  have h0 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := rfl
  have h1 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := rfl
  simp [Matrix.reindex_apply, h0, h1, critBlockMat_def]; ring

theorem critBlockMat_mem_symplecticGroup (k τ : ℝ) :
    critBlockMat k τ ∈ Matrix.symplecticGroup (Fin 1) ℝ :=
  mem_symplecticGroup_fin_one_iff_det_eq_one.mpr (critBlockMat_det k τ)

end Cosine3DFixedPointsAndTaylor

end

end Papers.arxiv_2101_04589
