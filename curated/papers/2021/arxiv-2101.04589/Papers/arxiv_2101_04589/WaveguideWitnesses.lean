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

public import Papers.arxiv_2101_04589.IntegrableMaps
public import Papers.arxiv_2101_04589.Waveguide3DTangent
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bisection Root Existence, Non-Vacuity Witnesses, and Erratum Counterexamples

Formalization of bisection root existence without `hslope` in 2D and 3D (`L867`–`L875`),
implicit-time existence witnesses for 2D/3D cosine fixed points, joint instantiation of
`fermat3D_mem_symplecticGroup`, and counterexamples for the Appendix B `eqB2` (`L1487`) and
Section 4.3 (`L745`) errata from Gradoni–Panichi–Turchetti (`arXiv:2101.04589v1`), proved under
standard Lean axioms.

## Source Correspondence

`paper.tex`, Section 4.3 (line 745), Section 5 (lines 867–875),
Section 6 (lines 980–1006), and Appendix B (`eqB2`, line 1487).

## Formalization Notes

* Section 4.3 (line 745) states that `E_{R,n}` has linear growth with oscillations for
  `M = T R(ω) T⁻¹`; in fact `E_{R,n}^2` grows linearly while `E_{R,n} = O(√n)` and
  `E_{R,n} / n → 0` (`l745_paper_linear_counterexample`).
* Appendix B (`eqB2`, line 1487) prints `ds_y = √(1 + ε² f_x²) dy` instead of
  `√(1 + ε² f_y²) dy` (`eqB2_paper_deriv_counterexample`).
-/

namespace Papers.arxiv_2101_04589

public section

open Filter Matrix
open scoped Topology

section BisectionAndWitnesses

/-- Sign-change bracket for 2D bisection (`L867`–`L875`): holds for ALL `|v| < 1` whenever
`0 ≤ ε ≤ 1/2` and `|f| ≤ 1`, without `hslope`. -/
theorem transitEq2D_bisection_signs {f : ℝ → ℝ} {ε x v : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (hv : |v| < 1) (hf_bnd : ∀ y, |f y| ≤ 1) :
    let s := Real.sqrt (1 - v ^ 2)
    0 ≤ transitEq2D f ε x v (0.5 / s) ∧ transitEq2D f ε x v (1.5 / s) ≤ 0 := by
  dsimp only
  have hs : 0 < Real.sqrt (1 - v ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one v).mpr hv))
  refine ⟨?_, ?_⟩
  · rw [transitEq2D_def, div_mul_cancel₀ _ hs.ne']
    have h := abs_le.mp (hf_bnd (x + 0.5 / Real.sqrt (1 - v ^ 2) * v)); nlinarith
  · rw [transitEq2D_def, div_mul_cancel₀ _ hs.ne']
    have h := abs_le.mp (hf_bnd (x + 1.5 / Real.sqrt (1 - v ^ 2) * v)); nlinarith

/-- Existence of a transit-time root in `[0.5 / √(1 - v²), 1.5 / √(1 - v²)]` for ALL `|v| < 1`
under continuity alone (without `hslope`, explaining bisection convergence as `v → ±1`,
`L868`–`L870`). -/
theorem exists_transitTime2D_bisection {f : ℝ → ℝ} {ε x v : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (hv : |v| < 1) (hf_cont : Continuous f) (hf_bnd : ∀ y, |f y| ≤ 1) :
    ∃ τ ∈ Set.Icc ((0.5 : ℝ) / Real.sqrt (1 - v ^ 2)) ((1.5 : ℝ) / Real.sqrt (1 - v ^ 2)),
      transitEq2D f ε x v τ = 0 := by
  set s := Real.sqrt (1 - v ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one v).mpr hv))
  have hGcont : Continuous (transitEq2D f ε x v) := by
    have heq : transitEq2D f ε x v = fun τ ↦ 1 + ε * f (x + τ * v) - τ * s := by
      ext τ; rw [transitEq2D_def]
    rw [heq]
    exact (continuous_const.add (continuous_const.mul (hf_cont.comp (continuous_const.add
      (continuous_id.mul continuous_const))))).sub (continuous_id.mul continuous_const)
  obtain ⟨h0, h1⟩ := transitEq2D_bisection_signs (x := x) hε₀ hε₁ hv hf_bnd
  exact intermediate_value_Icc' (div_le_div_of_nonneg_right (by norm_num) hs.le)
    hGcont.continuousOn ⟨h1, h0⟩

/-- Existence of a 3D transit-time root in `[0.5 / v_z, 1.5 / v_z]` for ALL `v_x² + v_y² < 1`
under continuity alone (without `hslope`). -/
theorem exists_transitTime3D_bisection {f : ℝ × ℝ → ℝ} {ε x y vx vy : ℝ} (hε₀ : 0 ≤ ε)
    (hε₁ : ε ≤ 1 / 2) (hv : vx ^ 2 + vy ^ 2 < 1) (hf_cont : Continuous f)
    (hf_bnd : ∀ p : ℝ × ℝ, |f p| ≤ 1) :
    ∃ τ ∈ Set.Icc ((0.5 : ℝ) / Real.sqrt (1 - vx ^ 2 - vy ^ 2))
        ((1.5 : ℝ) / Real.sqrt (1 - vx ^ 2 - vy ^ 2)),
      transitEq3D f ε x y vx vy τ = 0 := by
  set s := Real.sqrt (1 - vx ^ 2 - vy ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hGcont : Continuous (transitEq3D f ε x y vx vy) := by
    have heq : transitEq3D f ε x y vx vy =
        fun τ ↦ 1 + ε * f (x + τ * vx, y + τ * vy) - τ * s := by
      ext τ; rw [transitEq3D_def]
    rw [heq]
    exact (continuous_const.add (continuous_const.mul (hf_cont.comp ((continuous_const.add
      (continuous_id.mul continuous_const)).prodMk (continuous_const.add
        (continuous_id.mul continuous_const)))))).sub (continuous_id.mul continuous_const)
  have h0 : 0 ≤ transitEq3D f ε x y vx vy (0.5 / s) := by
    rw [transitEq3D_def, div_mul_cancel₀ _ hs.ne']
    have h := abs_le.mp (hf_bnd (x + 0.5 / s * vx, y + 0.5 / s * vy)); nlinarith
  have h1 : transitEq3D f ε x y vx vy (1.5 / s) ≤ 0 := by
    rw [transitEq3D_def, div_mul_cancel₀ _ hs.ne']
    have h := abs_le.mp (hf_bnd (x + 1.5 / s * vx, y + 1.5 / s * vy)); nlinarith
  exact intermediate_value_Icc' (div_le_div_of_nonneg_right (by norm_num) hs.le)
    hGcont.continuousOn ⟨h1, h0⟩

/-- Unique bisection root instantiation for `f = Real.cos` when `ε |v| < √(1 - v²)`. -/
theorem existsUnique_transitTime2D_cos_bisection {ε x v : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (hv : |v| < 1) (hslope : ε * |v| < Real.sqrt (1 - v ^ 2)) :
    ∃ τ ∈ Set.Icc ((0.5 : ℝ) / Real.sqrt (1 - v ^ 2)) ((1.5 : ℝ) / Real.sqrt (1 - v ^ 2)),
      transitEq2D Real.cos ε x v τ = 0 ∧ ∀ τ', transitEq2D Real.cos ε x v τ' = 0 → τ' = τ :=
  existsUnique_transitTime2D_bisection hε₀ hε₁ hv Real.hasDerivAt_cos Real.abs_cos_le_one
    fun y ↦ by
      have h1 : ε * |v| * |-Real.sin y| ≤ ε * |v| * 1 :=
        mul_le_mul_of_nonneg_left (by simpa using Real.abs_sin_le_one y) (by positivity)
      linarith

/-- Non-vacuity witness for `hasFDerivAt_cosWaveguide2D_zero`: for every `ε`, there exists a
local continuous root `τ` around `(0, 0)` with `τ (0, 0) = 1 + ε` satisfying `hasFDerivAt`. -/
theorem exists_cosWaveguide2D_zero_fderiv_witness (ε : ℝ) :
    ∃ τ : ℝ × ℝ → ℝ, τ (0, 0) = 1 + ε ∧ ContinuousAt τ (0, 0) ∧
      (∀ᶠ z in 𝓝 (0, 0), transitEq2D Real.cos ε z.1 z.2 (τ z) = 0) ∧
      HasFDerivAt (fun z ↦ cosWaveguide2D ε (τ z) z)
        (prodMatrixCLM (cosEllipticMatrix ε)) (0, 0) := by
  obtain ⟨τ, hpt, hev, hd⟩ := hasStrictFDerivAt_implicitTransitTime2D (f := Real.cos)
    (f' := fun y ↦ -Real.sin y) (ε := ε) (x₀ := 0) (v₀ := 0) (τ₀ := 1 + ε)
    (by norm_num) (by simpa using Real.hasStrictDerivAt_cos (0 : ℝ))
    ((transitEq2D_cos_at_zero ε (1 + ε)).mpr rfl) (by norm_num)
  exact ⟨τ, hpt, hd.continuousAt, hev, hasFDerivAt_cosWaveguide2D_zero hev hd.continuousAt⟩

/-- Non-vacuity witness for `hasFDerivAt_cosWaveguide2D_pi`: for every `ε`, there exists a local
continuous root `τ` around `(π, 0)` with `τ (π, 0) = 1 - ε` satisfying `hasFDerivAt`. -/
theorem exists_cosWaveguide2D_pi_fderiv_witness (ε : ℝ) :
    ∃ τ : ℝ × ℝ → ℝ, τ (Real.pi, 0) = 1 - ε ∧ ContinuousAt τ (Real.pi, 0) ∧
      (∀ᶠ z in 𝓝 (Real.pi, 0), transitEq2D Real.cos ε z.1 z.2 (τ z) = 0) ∧
      HasFDerivAt (fun z ↦ cosWaveguide2D ε (τ z) z)
        (prodMatrixCLM (cosHyperbolicMatrix ε)) (Real.pi, 0) := by
  obtain ⟨τ, hpt, hev, hd⟩ := hasStrictFDerivAt_implicitTransitTime2D (f := Real.cos)
    (f' := fun y ↦ -Real.sin y) (ε := ε) (x₀ := Real.pi) (v₀ := 0) (τ₀ := 1 - ε)
    (by norm_num) (by simpa using Real.hasStrictDerivAt_cos Real.pi)
    ((transitEq2D_cos_at_pi ε (1 - ε)).mpr rfl) (by norm_num)
  exact ⟨τ, hpt, hd.continuousAt, hev, hasFDerivAt_cosWaveguide2D_pi hev hd.continuousAt⟩

/-- Non-vacuity witness for `hasFDerivAt_cosWaveguide3D_elliptic` and
`hasFDerivAt_cosWaveguide3D_hyperbolic`: existence of local 3D implicit transit-time maps `τ`
around `(0, 0, 0, 0)` and `(0, π, 0, 0)`. -/
theorem exists_cosWaveguide3D_fixed_witness (ε : ℝ) :
    (∃ τ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, τ ((0, 0), (0, 0)) = 1 + ε ∧
      HasFDerivAt (fun z ↦ cosWaveguide3D ε (τ z) z)
        (prod4DMatrixCLM (diagSumBlocks (cosEllipticMatrix ε) (cosEllipticMatrix ε)))
        ((0, 0), (0, 0))) ∧
    (∃ τ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, τ ((0, Real.pi), (0, 0)) = 1 - ε ∧
      HasFDerivAt (fun z ↦ cosWaveguide3D ε (τ z) z)
        (prod4DMatrixCLM (diagSumBlocks (cosHyperbolicMatrix ε) (cosHyperbolicMatrix ε)))
        ((0, Real.pi), (0, 0))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨τ, hpt, hev, hd⟩ := hasStrictFDerivAt_implicitTransitTime3D (f := cosSurf3D)
      (fx := cosSurf3DX) (fy := cosSurf3DY) (ε := ε) (x₀ := 0) (y₀ := 0) (vx₀ := 0) (vy₀ := 0)
      (τ₀ := 1 + ε) (by norm_num) (by simpa using hasStrictFDerivAt_cosSurf3D (0, 0))
      (((cosSurf3D_elliptic_fixed (by simp) (by simp) (by simp) ε (1 + ε)).2.2.2.2.1).mpr rfl)
      (by norm_num)
    exact ⟨τ, hpt, (hasFDerivAt_cosWaveguide3D_elliptic (by simp) (by simp) (by simp) hev
      hd.continuousAt).1⟩
  · obtain ⟨τ, hpt, hev, hd⟩ := hasStrictFDerivAt_implicitTransitTime3D (f := cosSurf3D)
      (fx := cosSurf3DX) (fy := cosSurf3DY) (ε := ε) (x₀ := 0) (y₀ := Real.pi) (vx₀ := 0)
      (vy₀ := 0) (τ₀ := 1 - ε) (by norm_num)
      (by simpa using hasStrictFDerivAt_cosSurf3D (0, Real.pi))
      (((cosSurf3D_hyperbolic_fixed (by simp) (by simp) (by simp) ε (1 - ε)).2.2.2.2.1).mpr rfl)
      (by norm_num)
    exact ⟨τ, hpt, (hasFDerivAt_cosWaveguide3D_hyperbolic (by simp) (by simp) (by simp) hev
      hd.continuousAt).1⟩

/-- Joint non-vacuity witness for `fermat3D_mem_symplecticGroup`: at the moving ray
`(q₀, v₀) = ((0, 0), (1/2, 0))` in the flat 3D waveguide (`f = 0, ε = 0`), every hypothesis of
`fermat3D_mem_symplecticGroup` holds jointly on a neighborhood of `z₀`, yielding
`genFuncJacobian dq₁ dp₁ ∈ Matrix.symplecticGroup (Fin 2) ℝ`. -/
theorem fermat3D_mem_symplecticGroup_moving_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let q₁ : E2 × E2 → E2 := fun z ↦
      let vz := Real.sqrt (1 - z.2 0 ^ 2 - z.2 1 ^ 2)
      WithLp.toLp 2 ![z.1 0 + 2 * z.2 0 / vz, z.1 1 + 2 * z.2 1 / vz]
    let p₁ : E2 × E2 → E2 := fun z ↦ z.2
    let z₀ : E2 × E2 := (0, WithLp.toLp 2 ![1 / 2, 0])
    ∃ dq₁ dp₁ : (E2 × E2) →L[ℝ] E2,
      HasFDerivAt q₁ dq₁ z₀ ∧ HasFDerivAt p₁ dp₁ z₀ ∧
        genFuncJacobian dq₁ dp₁ ∈ Matrix.symplecticGroup (Fin 2) ℝ := by
  dsimp only
  let E2 := EuclideanSpace ℝ (Fin 2)
  let f : ℝ × ℝ → ℝ := fun _ ↦ 0
  let x_star : E2 × E2 → ℝ × ℝ := fun p ↦ ((p.1 0 + p.2 0) / 2, (p.1 1 + p.2 1) / 2)
  let q₁ : E2 × E2 → E2 := fun z ↦
    let vz := Real.sqrt (1 - z.2 0 ^ 2 - z.2 1 ^ 2)
    WithLp.toLp 2 ![z.1 0 + 2 * z.2 0 / vz, z.1 1 + 2 * z.2 1 / vz]
  let p₁ : E2 × E2 → E2 := fun z ↦ z.2
  let z₀ : E2 × E2 := (0, WithLp.toLp 2 ![1 / 2, 0])
  have hx_contDiff : ContDiff ℝ 2 x_star := by
    let hL : (E2 × E2) →L[ℝ] (ℝ × ℝ) :=
      ((2⁻¹ : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.fst ℝ E2 E2) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ E2 E2))).prod
      ((2⁻¹ : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
          (ContinuousLinearMap.fst ℝ E2 E2) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ E2 E2)))
    have heq : x_star = hL := by
      ext p <;> simp [x_star, hL, div_eq_mul_inv] <;> ring
    rw [heq]; exact hL.contDiff
  have hnb : ∀ᶠ z : E2 × E2 in 𝓝 z₀, z.2 0 ^ 2 + z.2 1 ^ 2 < 1 := by
    have hc : Continuous (fun z : E2 × E2 ↦ z.2 0 ^ 2 + z.2 1 ^ 2) := by
      have hsnd : Continuous (Prod.snd : E2 × E2 → E2) := continuous_snd
      have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hsnd
      have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hsnd
      exact (hp0.pow 2).add (hp1.pow 2)
    exact hc.continuousAt.eventually (Iio_mem_nhds (by simp [z₀]; norm_num))
  have hq₁_diff : DifferentiableAt ℝ q₁ z₀ := by
    have hd0 : DifferentiableAt ℝ (fun z : E2 × E2 ↦ z.1 0) z₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
        (ContinuousLinearMap.fst ℝ E2 E2)).differentiableAt
    have hd1 : DifferentiableAt ℝ (fun z : E2 × E2 ↦ z.1 1) z₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.fst ℝ E2 E2)).differentiableAt
    have hv0 : DifferentiableAt ℝ (fun z : E2 × E2 ↦ z.2 0) z₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ E2 E2)).differentiableAt
    have hv1 : DifferentiableAt ℝ (fun z : E2 × E2 ↦ z.2 1) z₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ E2 E2)).differentiableAt
    have hrad_ne : 1 - z₀.2 0 ^ 2 - z₀.2 1 ^ 2 ≠ 0 := by simp [z₀]; norm_num
    have hvz : DifferentiableAt ℝ (fun z : E2 × E2 ↦ Real.sqrt (1 - z.2 0 ^ 2 - z.2 1 ^ 2)) z₀ :=
      (((differentiableAt_const (1 : ℝ)).sub (hv0.pow 2)).sub (hv1.pow 2)).sqrt hrad_ne
    have hvz_ne : (fun z : E2 × E2 ↦ Real.sqrt (1 - z.2 0 ^ 2 - z.2 1 ^ 2)) z₀ ≠ 0 := by
      dsimp only; simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have hc0 := hd0.add ((hv0.const_mul 2).mul (hvz.inv hvz_ne))
    have hc1 := hd1.add ((hv1.const_mul 2).mul (hvz.inv hvz_ne))
    have heq : q₁ = fun z ↦
        (z.1 0 + 2 * z.2 0 * (Real.sqrt (1 - z.2 0 ^ 2 - z.2 1 ^ 2))⁻¹) •
          EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (z.1 1 + 2 * z.2 1 * (Real.sqrt (1 - z.2 0 ^ 2 - z.2 1 ^ 2))⁻¹) •
          EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext z i; fin_cases i <;> simp [q₁, EuclideanSpace.basisFun_apply, div_eq_mul_inv]
    rw [heq]; exact (hc0.smul_const _).add (hc1.smul_const _)
  have hstat : ∀ᶠ p : E2 × E2 in 𝓝 (z₀.1, q₁ z₀),
      let fx : ℝ × ℝ → ℝ := fun u ↦ fderiv ℝ f u (1, 0)
      let fy : ℝ × ℝ → ℝ := fun u ↦ fderiv ℝ f u (0, 1)
      let xs := x_star p
      incomingVel3D f 0 (p.1 0) (p.1 1) xs.1 xs.2 ⬝ᵥ tangentVec3DX fx 0 xs.1 xs.2 =
        outgoingVel3D f 0 (p.2 0) (p.2 1) xs.1 xs.2 ⬝ᵥ tangentVec3DX fx 0 xs.1 xs.2 ∧
      incomingVel3D f 0 (p.1 0) (p.1 1) xs.1 xs.2 ⬝ᵥ tangentVec3DY fy 0 xs.1 xs.2 =
        outgoingVel3D f 0 (p.2 0) (p.2 1) xs.1 xs.2 ⬝ᵥ tangentVec3DY fy 0 xs.1 xs.2 := by
    refine Eventually.of_forall fun p ↦ ?_
    have hl : rayLen3D f 0 (p.1 0) (p.1 1) ((p.1 0 + p.2 0) / 2) ((p.1 1 + p.2 1) / 2) =
        rayLen3D f 0 (p.2 0) (p.2 1) ((p.1 0 + p.2 0) / 2) ((p.1 1 + p.2 1) / 2) := by
      simp only [rayLen3D_def, f, mul_zero, add_zero]; congr 1; ring
    simp only [incomingVel3D_def, outgoingVel3D_def, tangentVec3DX_def, tangentVec3DY_def,
      x_star, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_pow two_ne_zero,
      add_zero, Real.sqrt_one, inv_one, one_mul, zero_mul, hl]
    constructor <;> ring
  have hvel : ∀ᶠ z in 𝓝 z₀,
      let xs := x_star (z.1, q₁ z)
      (z.2 0 = incomingVel3D f 0 (z.1 0) (z.1 1) xs.1 xs.2 0 ∧
       z.2 1 = incomingVel3D f 0 (z.1 0) (z.1 1) xs.1 xs.2 1) ∧
      (p₁ z 0 = outgoingVel3D f 0 (q₁ z 0) (q₁ z 1) xs.1 xs.2 0 ∧
       p₁ z 1 = outgoingVel3D f 0 (q₁ z 0) (q₁ z 1) xs.1 xs.2 1) := by
    filter_upwards [hnb] with z hz
    dsimp only
    set vz := Real.sqrt (1 - z.2 0 ^ 2 - z.2 1 ^ 2)
    have hvz_pos : 0 < vz := Real.sqrt_pos.mpr (by linarith)
    have hvz_sq : vz ^ 2 = 1 - z.2 0 ^ 2 - z.2 1 ^ 2 := Real.sq_sqrt (by linarith)
    have hxs1 : (x_star (z.1, q₁ z)).1 - z.1 0 = z.2 0 / vz := by
      simp [x_star, q₁, vz]; ring
    have hxs2 : (x_star (z.1, q₁ z)).2 - z.1 1 = z.2 1 / vz := by
      simp [x_star, q₁, vz]; ring
    have hxs1' : q₁ z 0 - (x_star (z.1, q₁ z)).1 = z.2 0 / vz := by
      simp [x_star, q₁, vz]; ring
    have hxs2' : q₁ z 1 - (x_star (z.1, q₁ z)).2 = z.2 1 / vz := by
      simp [x_star, q₁, vz]; ring
    have hlen_in : rayLen3D f 0 (z.1 0) (z.1 1)
        (x_star (z.1, q₁ z)).1 (x_star (z.1, q₁ z)).2 = vz⁻¹ := by
      rw [rayLen3D_def, hxs1, hxs2]
      have harg : (z.2 0 / vz) ^ 2 + (z.2 1 / vz) ^ 2 + (1 + 0 * f (0, 0)) ^ 2 = (vz⁻¹) ^ 2 := by
        field_simp [hvz_pos.ne']; linarith [hvz_sq]
      rw [harg, Real.sqrt_sq (inv_pos.mpr hvz_pos).le]
    have hlen_out : rayLen3D f 0 (q₁ z 0) (q₁ z 1)
        (x_star (z.1, q₁ z)).1 (x_star (z.1, q₁ z)).2 = vz⁻¹ := by
      rw [rayLen3D_def, show (x_star (z.1, q₁ z)).1 - q₁ z 0 = -(z.2 0 / vz) by linarith [hxs1'],
        show (x_star (z.1, q₁ z)).2 - q₁ z 1 = -(z.2 1 / vz) by linarith [hxs2']]
      have harg : (-(z.2 0 / vz)) ^ 2 + (-(z.2 1 / vz)) ^ 2 + (1 + 0 * f (0, 0)) ^ 2 =
          (vz⁻¹) ^ 2 := by
        field_simp [hvz_pos.ne']; linarith [hvz_sq]
      rw [harg, Real.sqrt_sq (inv_pos.mpr hvz_pos).le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [incomingVel3D_def, hlen_in, hxs1, smul_eq_mul, inv_inv, Pi.smul_apply,
        Matrix.cons_val_zero]
      exact (mul_div_cancel₀ _ hvz_pos.ne').symm
    · simp only [incomingVel3D_def, hlen_in, hxs2, smul_eq_mul, inv_inv, Pi.smul_apply,
        Matrix.cons_val_one]
      exact (mul_div_cancel₀ _ hvz_pos.ne').symm
    · simp only [outgoingVel3D_def, hlen_out, hxs1', smul_eq_mul, inv_inv, p₁, Pi.smul_apply,
        Matrix.cons_val_zero]
      exact (mul_div_cancel₀ _ hvz_pos.ne').symm
    · simp only [outgoingVel3D_def, hlen_out, hxs2', smul_eq_mul, inv_inv, p₁, Pi.smul_apply,
        Matrix.cons_val_one]
      exact (mul_div_cancel₀ _ hvz_pos.ne').symm
  refine ⟨fderiv ℝ q₁ z₀, ContinuousLinearMap.snd ℝ E2 E2, hq₁_diff.hasFDerivAt,
    hasFDerivAt_snd, ?_⟩
  exact fermat3D_mem_symplecticGroup (f := f) (ε := 0) (x_star := x_star) (z₀ := z₀)
    contDiffAt_const hx_contDiff.contDiffAt hq₁_diff.hasFDerivAt hasFDerivAt_snd
    (by norm_num) hstat hvel

/-- Counterexample showing `ds_y` in `eqB2` (`L1487`) uses `f_y²` rather than printed `f_x²`. -/
theorem eqB2_paper_deriv_counterexample :
    deriv (fun y' ↦ arcLength3DY cosSurf3D 1 (Real.pi / 2) y') 0 = 1 ∧
      deriv (fun y' ↦ arcLength3DY cosSurf3D 1 (Real.pi / 2) y') 0 ≠
        Real.sqrt (1 + 1 ^ 2 * cosSurf3DX (Real.pi / 2, 0) ^ 2) := by
  have hd := hasDerivAt_arcLength3DY (f := cosSurf3D) (fy := cosSurf3DY) (ε := 1)
    (x := Real.pi / 2) (y := 0)
    (fun t ↦ by
      have heq : (fun v ↦ cosSurf3D (Real.pi / 2, v)) = fun _ ↦ 0 := by ext v; simp
      rw [heq]; simpa using hasDerivAt_const t (0 : ℝ))
    (by simpa [cosSurf3DY_apply] using continuous_const)
  rw [hd.deriv]
  simp only [cosSurf3DX_apply, cosSurf3DY_apply, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.cos_zero, Real.sin_zero, neg_zero, mul_zero, mul_one,
    zero_pow two_ne_zero, add_zero, Real.sqrt_one, one_pow, one_mul]
  refine ⟨trivial, fun h ↦ ?_⟩
  have h2 := congrArg (· ^ 2) h
  norm_num [Real.sq_sqrt] at h2

/-- Explicit `T = 1` specialization of `L745`: `E_{R,n} = 2 √n` grows as `√n` (`E_{R,n} / n → 0`),
not linearly in `n`. -/
theorem l745_paper_linear_counterexample (ω : ℝ) :
    (∀ n : ℕ, Real.sqrt (reversibilityErrorSq
      (fun k : ℕ ↦ (Matrix.SpecialLinearGroup.rotation ω : Matrix (Fin 2) (Fin 2) ℝ) ^ k) n) =
        2 * Real.sqrt (n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt (reversibilityErrorSq
      (fun k : ℕ ↦ (Matrix.SpecialLinearGroup.rotation ω : Matrix (Fin 2) (Fin 2) ℝ) ^ k) n) /
        (n : ℝ)) atTop (𝓝 0) := by
  have hrot : (fun k : ℕ ↦
      (Matrix.SpecialLinearGroup.rotation ω : Matrix (Fin 2) (Fin 2) ℝ) ^ k) =
      fun k : ℕ ↦
        (Matrix.SpecialLinearGroup.rotation ((k : ℝ) * ω) : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext k i j; rw [rotation_pow]
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [hrot, reversibilityErrorSq_rotation, show (4 : ℝ) * (n : ℝ) = 2 ^ 2 * (n : ℝ) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · simpa [hrot] using tendsto_sqrt_reversibilityErrorSq_conj_rot_div
      (T := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by simp) ω

end BisectionAndWitnesses

end

end Papers.arxiv_2101_04589
