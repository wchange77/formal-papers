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

public import Papers.arxiv_2101_04589.Waveguide2D
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Three-Dimensional Waveguide Map, Fermat Principle, and 4D Symplecticity

Formalization of the unperturbed and corrugated 3D waveguide ray maps, normal and tangent frames,
curvilinear abscissas, 3D Fermat variational reflection principle, generating-function differential,
4D symplectic Jacobian membership in `Matrix.symplecticGroup (Fin 2) ℝ`, implicit transit time,
cylinder periodicity, and time-reversal symmetry from Section 3 and Appendix B of
Gradoni–Panichi–Turchetti (`arXiv:2101.04589v1`), proved under standard Lean axioms.

## Source Correspondence

`paper.tex`, Section 3 (`eq10`–`eq14`, lines 474–555) and
Appendix B (`eqB1`–`eqB7`, lines 1459–1575).

## Formalization Notes

* `eq10` (L481): `v_z = √(1 - v_x² + v_y²)` has a sign typo for `√(1 - v_x² - v_y²)`
  (`eq10_paper_sign_counterexample`).
* `eq11` (L499): `y_{n+1}` prints `x_n + 2 v_{y,n}/v_{z,n}` for `y_n + 2 v_{y,n}/v_{z,n}`
  (`eq11_paper_var_counterexample`).
* `eqB1` (L1469) & `eqB2` (L1487): `τ_y` is mislabeled `τ_x`, and `ds_y` prints `f_x²` for
  `f_y²` (`hasDerivAt_arcLength3DY`).
* `eqB4` (L1509): `v` prints `(x₁ - x₀, y₁ - y₀, 1 + ε f)^T / h₁` instead of
  `(x₁ - x, y₁ - y, -(1 + ε f))^T / h₁` (`eqB4_paper_vel_counterexample`).
* Appendix B (L1533–1534): stationarity prints `v₀ · τ_α = v₀ · τ_α` for `v₀ · τ_α = v · τ_α`.
* `eqB6` (L1545): `∂h₁/∂y₁` prints spurious `h₁` on LHS and `-v_{y,1}` for `+v_{y,1}`
  (`eqB6_paper_sign_counterexample`).
-/

namespace Papers.arxiv_2101_04589

public section

open MeasureTheory Matrix Filter
open scoped InnerProductSpace Topology

section UnperturbedWaveguide3D

/-- Vertical velocity `v_z = √(1 - v_x² - v_y²)` (`eq10`, repaired from `+ v_y²`). -/
noncomputable def unperturbed3DVelZ (vx vy : ℝ) : ℝ := Real.sqrt (1 - vx ^ 2 - vy ^ 2)

theorem unperturbed3DVelZ_def (vx vy : ℝ) :
    unperturbed3DVelZ vx vy = Real.sqrt (1 - vx ^ 2 - vy ^ 2) := by rw [unperturbed3DVelZ]

private lemma one_sub_sq_sub_sq_pos {vx vy : ℝ} (hv : vx ^ 2 + vy ^ 2 < 1) :
    0 < 1 - vx ^ 2 - vy ^ 2 := by linarith

theorem unperturbed3DVelZ_pos {vx vy : ℝ} (hv : vx ^ 2 + vy ^ 2 < 1) :
    0 < unperturbed3DVelZ vx vy := by
  rw [unperturbed3DVelZ_def]; exact Real.sqrt_pos.mpr (one_sub_sq_sub_sq_pos hv)

/-- Unit norm `v_x² + v_y² + v_z² = 1` on `v_x² + v_y² ≤ 1`. -/
theorem unperturbed3DVelZ_unit_norm {vx vy : ℝ} (hv : vx ^ 2 + vy ^ 2 ≤ 1) :
    vx ^ 2 + vy ^ 2 + unperturbed3DVelZ vx vy ^ 2 = 1 := by
  rw [unperturbed3DVelZ_def, Real.sq_sqrt (by linarith)]; ring

/-- Counterexample showing the printed sign `+ v_y²` in `eq10` (L481) breaks unit length. -/
theorem eq10_paper_sign_counterexample :
    let vx : ℝ := 0; let vy : ℝ := 1 / 2
    vx ^ 2 + vy ^ 2 ≤ 1 ∧ vx ^ 2 + vy ^ 2 + (Real.sqrt (1 - vx ^ 2 + vy ^ 2)) ^ 2 ≠ 1 := by
  dsimp only
  rw [show (1 : ℝ) - 0 ^ 2 + (1 / 2) ^ 2 = 5 / 4 by norm_num, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Interpolating Hamiltonian `H(v_x, v_y) = -2 √(1 - v_x² - v_y²)` of the unperturbed 3D map. -/
noncomputable def unperturbed3DHam (vx vy : ℝ) : ℝ := -2 * Real.sqrt (1 - vx ^ 2 - vy ^ 2)

theorem unperturbed3DHam_def (vx vy : ℝ) :
    unperturbed3DHam vx vy = -2 * Real.sqrt (1 - vx ^ 2 - vy ^ 2) := by rw [unperturbed3DHam]

/-- Gradient of `unperturbed3DHam` on the open velocity disk: `∇H = (2 v_x / v_z, 2 v_y / v_z)`. -/
theorem hasFDerivAt_unperturbed3DHam {vx vy : ℝ} (hv : vx ^ 2 + vy ^ 2 < 1) :
    HasFDerivAt (fun v : ℝ × ℝ ↦ unperturbed3DHam v.1 v.2)
      ((2 * vx / unperturbed3DVelZ vx vy) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * vy / unperturbed3DVelZ vx vy) • ContinuousLinearMap.snd ℝ ℝ ℝ) (vx, vy) := by
  have hpos : 0 < 1 - vx ^ 2 - vy ^ 2 := one_sub_sq_sub_sq_pos hv
  have hspos : 0 < unperturbed3DVelZ vx vy := unperturbed3DVelZ_pos hv
  have h1 : HasFDerivAt (fun v : ℝ × ℝ ↦ 1 - v.1 ^ 2 - v.2 ^ 2)
      ((-2 * vx) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-2 * vy) • ContinuousLinearMap.snd ℝ ℝ ℝ) (vx, vy) := by
    have hsq1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (vx, vy))).pow 2
    have hsq2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (vx, vy))).pow 2
    refine ((hsq1.const_sub (1 : ℝ)).fun_sub hsq2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp; ring
  have heq : (fun v : ℝ × ℝ ↦ unperturbed3DHam v.1 v.2) =
      fun v : ℝ × ℝ ↦ -2 * Real.sqrt (1 - v.1 ^ 2 - v.2 ^ 2) := by
    ext v; rw [unperturbed3DHam_def]
  rw [heq]
  refine ((h1.sqrt hpos.ne').const_mul (-2)).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  simp only [FunLike.coe_smul, add_apply, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [← unperturbed3DVelZ_def]; field_simp [hspos.ne']; ring

/-- Unperturbed 3D waveguide map `((x, y), (v_x, v_y)) ↦ ((x + 2 v_x / v_z, y + 2 v_y / v_z),
(v_x, v_y))` (`eq11`, repaired `y`-coordinate). -/
noncomputable def unperturbed3DMap (z : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let vz := unperturbed3DVelZ z.2.1 z.2.2
  ((z.1.1 + 2 * z.2.1 / vz, z.1.2 + 2 * z.2.2 / vz), z.2)

theorem unperturbed3DMap_def (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    unperturbed3DMap z =
      ((z.1.1 + 2 * z.2.1 / unperturbed3DVelZ z.2.1 z.2.2,
        z.1.2 + 2 * z.2.2 / unperturbed3DVelZ z.2.1 z.2.2), z.2) := by rw [unperturbed3DMap]

@[simp] theorem unperturbed3DMap_apply (x y vx vy : ℝ) :
    unperturbed3DMap ((x, y), (vx, vy)) =
      ((x + 2 * vx / unperturbed3DVelZ vx vy,
        y + 2 * vy / unperturbed3DVelZ vx vy), (vx, vy)) := by rw [unperturbed3DMap_def]

/-- Exact `n`-step iterate of `unperturbed3DMap`. -/
theorem unperturbed3DMap_iterate (n : ℕ) (x y vx vy : ℝ) :
    unperturbed3DMap^[n] ((x, y), (vx, vy)) =
      ((x + (n : ℝ) * (2 * vx / unperturbed3DVelZ vx vy),
        y + (n : ℝ) * (2 * vy / unperturbed3DVelZ vx vy)), (vx, vy)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, unperturbed3DMap_apply]
    ext <;> simp <;> ring

private theorem measurePreserving_shear_add_prod {φ : ℝ × ℝ → ℝ × ℝ} (hφ : Measurable φ)
    (ν : Measure (ℝ × ℝ)) [SFinite ν] :
    MeasurePreserving (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1 + φ z.2, z.2))
      ((volume : Measure (ℝ × ℝ)).prod ν) ((volume : Measure (ℝ × ℝ)).prod ν) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1 + φ z.2, z.2)) :=
    (measurable_fst.add (hφ.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun v ↦ ?_
  have hpre : (fun q ↦ (q, v)) ⁻¹' ((fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1 + φ z.2, z.2)) ⁻¹' s) =
      (· + φ v) ⁻¹' ((fun q ↦ (q, v)) ⁻¹' s) := rfl
  rw [hpre, Measure.volume_eq_prod ℝ ℝ]
  let t : Set (ℝ × ℝ) := (fun q ↦ (q, v)) ⁻¹' s
  have ht : MeasurableSet t := hs.preimage (measurable_id.prodMk measurable_const)
  have ht1 : MeasurableSet ((· + φ v) ⁻¹' t) := ht.preimage (measurable_id.add_const (φ v))
  rw [Measure.prod_apply ht1, Measure.prod_apply ht]
  calc
    ∫⁻ x, volume (Prod.mk x ⁻¹' ((· + φ v) ⁻¹' t)) ∂volume
        = ∫⁻ x, volume (Prod.mk (x + (φ v).1) ⁻¹' t) ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          have heq : Prod.mk x ⁻¹' ((· + φ v) ⁻¹' t) =
              (· + (φ v).2) ⁻¹' (Prod.mk (x + (φ v).1) ⁻¹' t) := rfl
          rw [heq, measure_preimage_add_right volume (φ v).2]
    _ = ∫⁻ x, volume (Prod.mk x ⁻¹' t) ∂volume :=
        lintegral_add_right_eq_self (fun x : ℝ ↦ volume (Prod.mk x ⁻¹' t)) (φ v).1

/-- `unperturbed3DMap` preserves Lebesgue measure on `ℝ² × D²`. -/
theorem measurePreserving_unperturbed3DMap :
    MeasurePreserving unperturbed3DMap
      ((volume : Measure (ℝ × ℝ)).prod
        ((volume : Measure (ℝ × ℝ)).restrict {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 1}))
      ((volume : Measure (ℝ × ℝ)).prod
        ((volume : Measure (ℝ × ℝ)).restrict {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 1})) := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun v ↦
    (2 * v.1 / unperturbed3DVelZ v.1 v.2, 2 * v.2 / unperturbed3DVelZ v.1 v.2)
  have hφ : Measurable φ := by
    have h : φ = fun v : ℝ × ℝ ↦ (2 * v.1 / Real.sqrt (1 - v.1 ^ 2 - v.2 ^ 2),
        2 * v.2 / Real.sqrt (1 - v.1 ^ 2 - v.2 ^ 2)) := by
      ext v <;> simp [φ, unperturbed3DVelZ_def]
    rw [h]; fun_prop
  have heq : unperturbed3DMap = fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1 + φ z.2, z.2) := by
    ext ⟨⟨x, y⟩, ⟨vx, vy⟩⟩ <;> simp [φ, unperturbed3DMap_apply]
  rw [heq]
  exact measurePreserving_shear_add_prod hφ _

/-- Counterexample showing printed `x_n + 2 v_{y,n}/v_{z,n}` for `y_{n+1}` in `eq11` (L499) fails
whenever `x_n ≠ y_n`. -/
theorem eq11_paper_var_counterexample {x y vx vy : ℝ} (hxy : x ≠ y)
    (_hv : vx ^ 2 + vy ^ 2 < 1) :
    (unperturbed3DMap ((x, y), (vx, vy))).1.2 ≠ x + 2 * vy / unperturbed3DVelZ vx vy := by
  simp only [unperturbed3DMap_apply]
  intro h; exact hxy (add_right_cancel h).symm

end UnperturbedWaveguide3D

section CorrugatedSurface3D

/-- Corrugated upper 3D waveguide surface `z(x, y) = 1 + ε f(x, y)` (`eq12`). -/
def corrugatedSurf3D (f : ℝ × ℝ → ℝ) (ε x y : ℝ) : ℝ := 1 + ε * f (x, y)

theorem corrugatedSurf3D_def (f : ℝ × ℝ → ℝ) (ε x y : ℝ) :
    corrugatedSurf3D f ε x y = 1 + ε * f (x, y) := by rw [corrugatedSurf3D]

/-- Inward unit normal vector `ν(x, y)` to the corrugated 3D surface (`eq13`, `eqB1`). -/
noncomputable def normalVec3D (fx fy : ℝ × ℝ → ℝ) (ε x y : ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (1 + ε ^ 2 * (fx (x, y) ^ 2 + fy (x, y) ^ 2)))⁻¹ •
    ![ε * fx (x, y), ε * fy (x, y), -1]

theorem normalVec3D_def (fx fy : ℝ × ℝ → ℝ) (ε x y : ℝ) :
    normalVec3D fx fy ε x y =
      (Real.sqrt (1 + ε ^ 2 * (fx (x, y) ^ 2 + fy (x, y) ^ 2)))⁻¹ •
        ![ε * fx (x, y), ε * fy (x, y), -1] := by rw [normalVec3D]

/-- Unit tangent vector `τ_x(x, y)` along fixed `y` (`eqB1`). -/
noncomputable def tangentVec3DX (fx : ℝ × ℝ → ℝ) (ε x y : ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (1 + ε ^ 2 * fx (x, y) ^ 2))⁻¹ • ![1, 0, ε * fx (x, y)]

theorem tangentVec3DX_def (fx : ℝ × ℝ → ℝ) (ε x y : ℝ) :
    tangentVec3DX fx ε x y =
      (Real.sqrt (1 + ε ^ 2 * fx (x, y) ^ 2))⁻¹ • ![1, 0, ε * fx (x, y)] := by rw [tangentVec3DX]

/-- Unit tangent vector `τ_y(x, y)` along fixed `x` (`eqB1`, repaired label from `τ_x`). -/
noncomputable def tangentVec3DY (fy : ℝ × ℝ → ℝ) (ε x y : ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (1 + ε ^ 2 * fy (x, y) ^ 2))⁻¹ • ![0, 1, ε * fy (x, y)]

theorem tangentVec3DY_def (fy : ℝ × ℝ → ℝ) (ε x y : ℝ) :
    tangentVec3DY fy ε x y =
      (Real.sqrt (1 + ε ^ 2 * fy (x, y) ^ 2))⁻¹ • ![0, 1, ε * fy (x, y)] := by rw [tangentVec3DY]

private lemma fin3_inv_sqrt_dot_self (a b c d : ℝ) (hp : 0 < a ^ 2 + b ^ 2 + c ^ 2)
    (hd : d ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) : (d⁻¹ • ![a, b, c]) ⬝ᵥ (d⁻¹ • ![a, b, c]) = 1 := by
  have hdne : d ≠ 0 := fun h ↦ by subst h; linarith
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hdne]; linarith

theorem normalVec3D_dot_self (fx fy : ℝ × ℝ → ℝ) (ε x y : ℝ) :
    normalVec3D fx fy ε x y ⬝ᵥ normalVec3D fx fy ε x y = 1 := by
  rw [normalVec3D_def]
  exact fin3_inv_sqrt_dot_self _ _ _ _ (by positivity) (by rw [Real.sq_sqrt (by positivity)]; ring)

theorem tangentVec3DX_dot_self (fx : ℝ × ℝ → ℝ) (ε x y : ℝ) :
    tangentVec3DX fx ε x y ⬝ᵥ tangentVec3DX fx ε x y = 1 := by
  rw [tangentVec3DX_def]
  exact fin3_inv_sqrt_dot_self _ _ _ _ (by positivity) (by rw [Real.sq_sqrt (by positivity)]; ring)

theorem tangentVec3DY_dot_self (fy : ℝ × ℝ → ℝ) (ε x y : ℝ) :
    tangentVec3DY fy ε x y ⬝ᵥ tangentVec3DY fy ε x y = 1 := by
  rw [tangentVec3DY_def]
  exact fin3_inv_sqrt_dot_self _ _ _ _ (by positivity) (by rw [Real.sq_sqrt (by positivity)]; ring)

theorem normalVec3D_dot_tangentVec3DX (fx fy : ℝ × ℝ → ℝ) (ε x y : ℝ) :
    normalVec3D fx fy ε x y ⬝ᵥ tangentVec3DX fx ε x y = 0 := by
  simp only [normalVec3D_def, tangentVec3DX_def, dotProduct, Fin.sum_univ_three, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem normalVec3D_dot_tangentVec3DY (fx fy : ℝ × ℝ → ℝ) (ε x y : ℝ) :
    normalVec3D fx fy ε x y ⬝ᵥ tangentVec3DY fy ε x y = 0 := by
  simp only [normalVec3D_def, tangentVec3DY_def, dotProduct, Fin.sum_univ_three, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Curvilinear abscissa `s_x(x, y) = ∫₀ˣ √(1 + ε² f_x(x', y)²) dx'` (`eqB2`). -/
noncomputable def arcLength3DX (f : ℝ × ℝ → ℝ) (ε x y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.sqrt (1 + ε ^ 2 * deriv (fun u ↦ f (u, y)) t ^ 2)

theorem arcLength3DX_def (f : ℝ × ℝ → ℝ) (ε x y : ℝ) :
    arcLength3DX f ε x y =
      ∫ t in (0 : ℝ)..x, Real.sqrt (1 + ε ^ 2 * deriv (fun u ↦ f (u, y)) t ^ 2) := by
  rw [arcLength3DX]

/-- Curvilinear abscissa `s_y(x, y) = ∫₀ʸ √(1 + ε² f_y(x, y')²) dy'` (`eqB2`). -/
noncomputable def arcLength3DY (f : ℝ × ℝ → ℝ) (ε x y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, Real.sqrt (1 + ε ^ 2 * deriv (fun v ↦ f (x, v)) t ^ 2)

theorem arcLength3DY_def (f : ℝ × ℝ → ℝ) (ε x y : ℝ) :
    arcLength3DY f ε x y =
      ∫ t in (0 : ℝ)..y, Real.sqrt (1 + ε ^ 2 * deriv (fun v ↦ f (x, v)) t ^ 2) := by
  rw [arcLength3DY]

/-- `∂s_x/∂x = √(1 + ε² f_x(x, y)²)` (`eqB2`). -/
theorem hasDerivAt_arcLength3DX {f fx : ℝ × ℝ → ℝ} {ε x y : ℝ}
    (hfx : ∀ t, HasDerivAt (fun u ↦ f (u, y)) (fx (t, y)) t)
    (hcont : Continuous (fun t ↦ fx (t, y))) :
    HasDerivAt (fun x' ↦ arcLength3DX f ε x' y) (Real.sqrt (1 + ε ^ 2 * fx (x, y) ^ 2)) x := by
  have heq : (fun t ↦ Real.sqrt (1 + ε ^ 2 * deriv (fun u ↦ f (u, y)) t ^ 2)) =
      (fun t ↦ Real.sqrt (1 + ε ^ 2 * fx (t, y) ^ 2)) := by
    ext t; rw [(hfx t).deriv]
  have hfun : (fun x' ↦ arcLength3DX f ε x' y) =
      (fun x' ↦ ∫ t in (0 : ℝ)..x', Real.sqrt (1 + ε ^ 2 * fx (t, y) ^ 2)) := by
    ext x'; simp only [arcLength3DX_def, heq]
  rw [hfun]
  exact ((continuous_const.add (continuous_const.mul (hcont.pow 2))).sqrt.integral_hasStrictDerivAt
    0 x).hasDerivAt

/-- `∂s_y/∂y = √(1 + ε² f_y(x, y)²)` (`eqB2`, repaired from L1487 `f_x²` typo). -/
theorem hasDerivAt_arcLength3DY {f fy : ℝ × ℝ → ℝ} {ε x y : ℝ}
    (hfy : ∀ t, HasDerivAt (fun v ↦ f (x, v)) (fy (x, t)) t)
    (hcont : Continuous (fun t ↦ fy (x, t))) :
    HasDerivAt (fun y' ↦ arcLength3DY f ε x y') (Real.sqrt (1 + ε ^ 2 * fy (x, y) ^ 2)) y := by
  have heq : (fun t ↦ Real.sqrt (1 + ε ^ 2 * deriv (fun v ↦ f (x, v)) t ^ 2)) =
      (fun t ↦ Real.sqrt (1 + ε ^ 2 * fy (x, t) ^ 2)) := by
    ext t; rw [(hfy t).deriv]
  have hfun : (fun y' ↦ arcLength3DY f ε x y') =
      (fun y' ↦ ∫ t in (0 : ℝ)..y', Real.sqrt (1 + ε ^ 2 * fy (x, t) ^ 2)) := by
    ext y'; simp only [arcLength3DY_def, heq]
  rw [hfun]
  exact ((continuous_const.add (continuous_const.mul (hcont.pow 2))).sqrt.integral_hasStrictDerivAt
    0 y).hasDerivAt

theorem strictMono_arcLength3DX {f fx : ℝ × ℝ → ℝ} {ε y : ℝ}
    (hfx : ∀ t, HasDerivAt (fun u ↦ f (u, y)) (fx (t, y)) t)
    (hcont : Continuous (fun t ↦ fx (t, y))) :
    StrictMono (fun x ↦ arcLength3DX f ε x y) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_arcLength3DX hfx hcont).deriv]; exact Real.sqrt_pos.mpr (by positivity)

theorem strictMono_arcLength3DY {f fy : ℝ × ℝ → ℝ} {ε x : ℝ}
    (hfy : ∀ t, HasDerivAt (fun v ↦ f (x, v)) (fy (x, t)) t)
    (hcont : Continuous (fun t ↦ fy (x, t))) :
    StrictMono (fun y ↦ arcLength3DY f ε x y) := by
  refine strictMono_of_deriv_pos fun y ↦ ?_
  rw [(hasDerivAt_arcLength3DY hfy hcont).deriv]; exact Real.sqrt_pos.mpr (by positivity)

end CorrugatedSurface3D

section CorrugatedFermat3D

/-- Distance `h(a, b, x, y)` from `(a, b, 0)` to `(x, y, 1 + ε f(x, y))` (`eqB3`). -/
noncomputable def rayLen3D (f : ℝ × ℝ → ℝ) (ε a b x y : ℝ) : ℝ :=
  Real.sqrt ((x - a) ^ 2 + (y - b) ^ 2 + (1 + ε * f (x, y)) ^ 2)

theorem rayLen3D_def (f : ℝ × ℝ → ℝ) (ε a b x y : ℝ) :
    rayLen3D f ε a b x y =
      Real.sqrt ((x - a) ^ 2 + (y - b) ^ 2 + (1 + ε * f (x, y)) ^ 2) := by rw [rayLen3D]

/-- Total 3D Fermat path length `H(x, y) = h(x₀, y₀, x, y) + h(x₁, y₁, x, y)` (`eqB3`). -/
noncomputable def fermatPath3D (f : ℝ × ℝ → ℝ) (ε x₀ y₀ x₁ y₁ x y : ℝ) : ℝ :=
  rayLen3D f ε x₀ y₀ x y + rayLen3D f ε x₁ y₁ x y

theorem fermatPath3D_def (f : ℝ × ℝ → ℝ) (ε x₀ y₀ x₁ y₁ x y : ℝ) :
    fermatPath3D f ε x₀ y₀ x₁ y₁ x y =
      rayLen3D f ε x₀ y₀ x y + rayLen3D f ε x₁ y₁ x y := by rw [fermatPath3D]

/-- Incoming unit velocity `v₀` from `(x₀, y₀, 0)` to `(x, y, 1 + ε f(x, y))` (`eqB4`). -/
noncomputable def incomingVel3D (f : ℝ × ℝ → ℝ) (ε x₀ y₀ x y : ℝ) : Fin 3 → ℝ :=
  (rayLen3D f ε x₀ y₀ x y)⁻¹ • ![x - x₀, y - y₀, 1 + ε * f (x, y)]

theorem incomingVel3D_def (f : ℝ × ℝ → ℝ) (ε x₀ y₀ x y : ℝ) :
    incomingVel3D f ε x₀ y₀ x y =
      (rayLen3D f ε x₀ y₀ x y)⁻¹ • ![x - x₀, y - y₀, 1 + ε * f (x, y)] := by rw [incomingVel3D]

/-- Outgoing unit velocity `v` (`eqB4`, repaired to `![x₁ - x, y₁ - y, -(1 + ε f)]`). -/
noncomputable def outgoingVel3D (f : ℝ × ℝ → ℝ) (ε x₁ y₁ x y : ℝ) : Fin 3 → ℝ :=
  (rayLen3D f ε x₁ y₁ x y)⁻¹ • ![x₁ - x, y₁ - y, -(1 + ε * f (x, y))]

theorem outgoingVel3D_def (f : ℝ × ℝ → ℝ) (ε x₁ y₁ x y : ℝ) :
    outgoingVel3D f ε x₁ y₁ x y =
      (rayLen3D f ε x₁ y₁ x y)⁻¹ • ![x₁ - x, y₁ - y, -(1 + ε * f (x, y))] := by rw [outgoingVel3D]

theorem rayLen3D_pos {f : ℝ × ℝ → ℝ} {ε a b x y : ℝ} (hz : 0 < 1 + ε * f (x, y)) :
    0 < rayLen3D f ε a b x y := by rw [rayLen3D_def]; exact Real.sqrt_pos.mpr (by positivity)

theorem incomingVel3D_dot_self {f : ℝ × ℝ → ℝ} {ε x₀ y₀ x y : ℝ}
    (hz : 0 < 1 + ε * f (x, y)) :
    incomingVel3D f ε x₀ y₀ x y ⬝ᵥ incomingVel3D f ε x₀ y₀ x y = 1 := by
  rw [incomingVel3D_def]
  exact fin3_inv_sqrt_dot_self _ _ _ _ (by positivity)
    (by rw [rayLen3D_def, Real.sq_sqrt (by positivity)])

theorem outgoingVel3D_dot_self {f : ℝ × ℝ → ℝ} {ε x₁ y₁ x y : ℝ}
    (hz : 0 < 1 + ε * f (x, y)) :
    outgoingVel3D f ε x₁ y₁ x y ⬝ᵥ outgoingVel3D f ε x₁ y₁ x y = 1 := by
  rw [outgoingVel3D_def]
  exact fin3_inv_sqrt_dot_self _ _ _ _ (by rw [neg_sq]; positivity)
    (by rw [rayLen3D_def, Real.sq_sqrt (by positivity)]; ring)

private lemma hasDerivAt_rayLen3D_hit_x {f fx : ℝ × ℝ → ℝ} {ε a b x y : ℝ}
    (hfx : HasDerivAt (fun u ↦ f (u, y)) (fx (x, y)) x) (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun u ↦ rayLen3D f ε a b u y)
      ((x - a + (1 + ε * f (x, y)) * (ε * fx (x, y))) / rayLen3D f ε a b x y) x := by
  have hp : 0 < (x - a) ^ 2 + (y - b) ^ 2 + (1 + ε * f (x, y)) ^ 2 := by positivity
  have hsub : HasDerivAt (fun u : ℝ ↦ u - a) 1 x := (hasDerivAt_id x).sub_const a
  have hcurve : HasDerivAt (fun u : ℝ ↦ 1 + ε * f (u, y)) (ε * fx (x, y)) x :=
    (hfx.const_mul ε).const_add 1
  have hinner : HasDerivAt (fun u ↦ (u - a) ^ 2 + (y - b) ^ 2 + (1 + ε * f (u, y)) ^ 2)
      (2 * (x - a) + 2 * (1 + ε * f (x, y)) * (ε * fx (x, y))) x :=
    (((hsub.pow 2).add_const ((y - b) ^ 2)).fun_add (hcurve.pow 2)).congr_deriv (by ring)
  have heq : (fun u ↦ rayLen3D f ε a b u y) =
      fun u ↦ Real.sqrt ((u - a) ^ 2 + (y - b) ^ 2 + (1 + ε * f (u, y)) ^ 2) := by
    ext u; rw [rayLen3D_def]
  rw [heq]
  refine (hinner.sqrt hp.ne').congr_deriv ?_
  rw [rayLen3D_def]; field_simp [(Real.sqrt_pos.mpr hp).ne']

private lemma hasDerivAt_rayLen3D_hit_y {f fy : ℝ × ℝ → ℝ} {ε a b x y : ℝ}
    (hfy : HasDerivAt (fun v ↦ f (x, v)) (fy (x, y)) y) (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun v ↦ rayLen3D f ε a b x v)
      ((y - b + (1 + ε * f (x, y)) * (ε * fy (x, y))) / rayLen3D f ε a b x y) y := by
  have hp : 0 < (x - a) ^ 2 + (y - b) ^ 2 + (1 + ε * f (x, y)) ^ 2 := by positivity
  have hsub : HasDerivAt (fun v : ℝ ↦ v - b) 1 y := (hasDerivAt_id y).sub_const b
  have hcurve : HasDerivAt (fun v : ℝ ↦ 1 + ε * f (x, v)) (ε * fy (x, y)) y :=
    (hfy.const_mul ε).const_add 1
  have hinner : HasDerivAt (fun v ↦ (x - a) ^ 2 + (v - b) ^ 2 + (1 + ε * f (x, v)) ^ 2)
      (2 * (y - b) + 2 * (1 + ε * f (x, y)) * (ε * fy (x, y))) y :=
    (((hsub.pow 2).const_add ((x - a) ^ 2)).fun_add (hcurve.pow 2)).congr_deriv (by ring)
  have heq : (fun v ↦ rayLen3D f ε a b x v) =
      fun v ↦ Real.sqrt ((x - a) ^ 2 + (v - b) ^ 2 + (1 + ε * f (x, v)) ^ 2) := by
    ext v; rw [rayLen3D_def]
  rw [heq]
  refine (hinner.sqrt hp.ne').congr_deriv ?_
  rw [rayLen3D_def]; field_simp [(Real.sqrt_pos.mpr hp).ne']

/-- `eqB5` partial derivative `∂h₀/∂x = (v₀ · τ_x) √(1 + ε² f_x²)`. -/
theorem hasDerivAt_rayLen3D_x {f fx : ℝ × ℝ → ℝ} {ε x₀ y₀ x y : ℝ}
    (hfx : HasDerivAt (fun u ↦ f (u, y)) (fx (x, y)) x) (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun u ↦ rayLen3D f ε x₀ y₀ u y)
      ((incomingVel3D f ε x₀ y₀ x y ⬝ᵥ tangentVec3DX fx ε x y) *
        Real.sqrt (1 + ε ^ 2 * fx (x, y) ^ 2)) x := by
  refine (hasDerivAt_rayLen3D_hit_x hfx hz).congr_deriv ?_
  have hsne : rayLen3D f ε x₀ y₀ x y ≠ 0 := (rayLen3D_pos hz).ne'
  have htn : Real.sqrt (1 + ε ^ 2 * fx (x, y) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [incomingVel3D_def, tangentVec3DX_def, dotProduct, Fin.sum_univ_three, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hsne, htn]; ring

/-- `eqB5` partial derivative `∂h₀/∂y = (v₀ · τ_y) √(1 + ε² f_y²)`. -/
theorem hasDerivAt_rayLen3D_y {f fy : ℝ × ℝ → ℝ} {ε x₀ y₀ x y : ℝ}
    (hfy : HasDerivAt (fun v ↦ f (x, v)) (fy (x, y)) y) (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun v ↦ rayLen3D f ε x₀ y₀ x v)
      ((incomingVel3D f ε x₀ y₀ x y ⬝ᵥ tangentVec3DY fy ε x y) *
        Real.sqrt (1 + ε ^ 2 * fy (x, y) ^ 2)) y := by
  refine (hasDerivAt_rayLen3D_hit_y hfy hz).congr_deriv ?_
  have hsne : rayLen3D f ε x₀ y₀ x y ≠ 0 := (rayLen3D_pos hz).ne'
  have htn : Real.sqrt (1 + ε ^ 2 * fy (x, y) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [incomingVel3D_def, tangentVec3DY_def, dotProduct, Fin.sum_univ_three, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hsne, htn]; ring

/-- `eqB5` partial derivative `∂h₁/∂x = -(v · τ_x) √(1 + ε² f_x²)`. -/
theorem hasDerivAt_rayLen3D_target_x {f fx : ℝ × ℝ → ℝ} {ε x₁ y₁ x y : ℝ}
    (hfx : HasDerivAt (fun u ↦ f (u, y)) (fx (x, y)) x) (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun u ↦ rayLen3D f ε x₁ y₁ u y)
      (-(outgoingVel3D f ε x₁ y₁ x y ⬝ᵥ tangentVec3DX fx ε x y) *
        Real.sqrt (1 + ε ^ 2 * fx (x, y) ^ 2)) x := by
  refine (hasDerivAt_rayLen3D_hit_x hfx hz).congr_deriv ?_
  have hsne : rayLen3D f ε x₁ y₁ x y ≠ 0 := (rayLen3D_pos hz).ne'
  have htn : Real.sqrt (1 + ε ^ 2 * fx (x, y) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [outgoingVel3D_def, tangentVec3DX_def, dotProduct, Fin.sum_univ_three, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hsne, htn]; ring

/-- `eqB5` partial derivative `∂h₁/∂y = -(v · τ_y) √(1 + ε² f_y²)`. -/
theorem hasDerivAt_rayLen3D_target_y {f fy : ℝ × ℝ → ℝ} {ε x₁ y₁ x y : ℝ}
    (hfy : HasDerivAt (fun v ↦ f (x, v)) (fy (x, y)) y) (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun v ↦ rayLen3D f ε x₁ y₁ x v)
      (-(outgoingVel3D f ε x₁ y₁ x y ⬝ᵥ tangentVec3DY fy ε x y) *
        Real.sqrt (1 + ε ^ 2 * fy (x, y) ^ 2)) y := by
  refine (hasDerivAt_rayLen3D_hit_y hfy hz).congr_deriv ?_
  have hsne : rayLen3D f ε x₁ y₁ x y ≠ 0 := (rayLen3D_pos hz).ne'
  have htn : Real.sqrt (1 + ε ^ 2 * fy (x, y) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [outgoingVel3D_def, tangentVec3DY_def, dotProduct, Fin.sum_univ_three, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hsne, htn]; ring

/-- Counterexample showing printed `![x₁ - x₀, y₁ - y₀, 1 + ε f]` in `eqB4` (L1509) fails unit
length and `eqB5`. -/
theorem eqB4_paper_vel_counterexample :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1; let fx : ℝ × ℝ → ℝ := fun _ ↦ 1
    let vPaper : Fin 3 → ℝ := (rayLen3D f 1 2 0 1 0)⁻¹ • ![2 - 0, 0 - 0, 1 + 1 * f (1, 0)]
    vPaper ⬝ᵥ vPaper ≠ 1 ∧
      deriv (fun u ↦ rayLen3D f 1 2 0 u 0) 1 ≠
        -(vPaper ⬝ᵥ tangentVec3DX fx 1 1 0) * Real.sqrt (1 + 1 ^ 2 * fx (1, 0) ^ 2) := by
  dsimp only
  have hd := hasDerivAt_rayLen3D_target_x (f := fun p : ℝ × ℝ ↦ p.1) (fx := fun _ ↦ 1)
    (ε := 1) (x₁ := 2) (y₁ := 0) (x := 1) (y := 0) (hasDerivAt_id 1) (by norm_num)
  rw [hd.deriv]
  simp only [outgoingVel3D_def, tangentVec3DX_def, rayLen3D_def, dotProduct, Fin.sum_univ_three,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  have h5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 1 / 5 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · intro h; linarith
  · intro h; have hs : 0 < (Real.sqrt 5)⁻¹ := by positivity
    have hs2 : 0 < (Real.sqrt 2)⁻¹ := by positivity
    nlinarith

theorem hasDerivAt_fermatPath3D_x {f fx : ℝ × ℝ → ℝ} {ε x₀ y₀ x₁ y₁ x y : ℝ}
    (hfx : HasDerivAt (fun u ↦ f (u, y)) (fx (x, y)) x) (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun u ↦ fermatPath3D f ε x₀ y₀ x₁ y₁ u y)
      (((incomingVel3D f ε x₀ y₀ x y ⬝ᵥ tangentVec3DX fx ε x y) -
        (outgoingVel3D f ε x₁ y₁ x y ⬝ᵥ tangentVec3DX fx ε x y)) *
          Real.sqrt (1 + ε ^ 2 * fx (x, y) ^ 2)) x := by
  have heq : (fun u ↦ fermatPath3D f ε x₀ y₀ x₁ y₁ u y) =
      fun u ↦ rayLen3D f ε x₀ y₀ u y + rayLen3D f ε x₁ y₁ u y := by
    ext u; rw [fermatPath3D_def]
  rw [heq]
  exact ((hasDerivAt_rayLen3D_x hfx hz).fun_add
    (hasDerivAt_rayLen3D_target_x hfx hz)).congr_deriv (by ring)

theorem hasDerivAt_fermatPath3D_y {f fy : ℝ × ℝ → ℝ} {ε x₀ y₀ x₁ y₁ x y : ℝ}
    (hfy : HasDerivAt (fun v ↦ f (x, v)) (fy (x, y)) y) (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun v ↦ fermatPath3D f ε x₀ y₀ x₁ y₁ x v)
      (((incomingVel3D f ε x₀ y₀ x y ⬝ᵥ tangentVec3DY fy ε x y) -
        (outgoingVel3D f ε x₁ y₁ x y ⬝ᵥ tangentVec3DY fy ε x y)) *
          Real.sqrt (1 + ε ^ 2 * fy (x, y) ^ 2)) y := by
  have heq : (fun v ↦ fermatPath3D f ε x₀ y₀ x₁ y₁ x v) =
      fun v ↦ rayLen3D f ε x₀ y₀ x v + rayLen3D f ε x₁ y₁ x v := by
    ext v; rw [fermatPath3D_def]
  rw [heq]
  exact ((hasDerivAt_rayLen3D_y hfy hz).fun_add
    (hasDerivAt_rayLen3D_target_y hfy hz)).congr_deriv (by ring)

private lemma fin3_orth_tangent_eq_normal_proj {a b : ℝ} (w : Fin 3 → ℝ)
    (hx : w ⬝ᵥ (Real.sqrt (1 + a ^ 2))⁻¹ • ![1, 0, a] = 0)
    (hy : w ⬝ᵥ (Real.sqrt (1 + b ^ 2))⁻¹ • ![0, 1, b] = 0) :
    w = (w ⬝ᵥ ((Real.sqrt (1 + (a ^ 2 + b ^ 2)))⁻¹ • ![a, b, -1])) •
      ((Real.sqrt (1 + (a ^ 2 + b ^ 2)))⁻¹ • ![a, b, -1]) := by
  have htx : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hty : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcn : 0 < Real.sqrt (1 + (a ^ 2 + b ^ 2)) := Real.sqrt_pos.mpr (by positivity)
  have hcsq : Real.sqrt (1 + (a ^ 2 + b ^ 2)) ^ 2 = 1 + (a ^ 2 + b ^ 2) :=
    Real.sq_sqrt (by positivity)
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx hy
  have hw0 : w 0 = -a * w 2 := by
    have h1 : (Real.sqrt (1 + a ^ 2))⁻¹ * (w 0 + w 2 * a) = 0 := by linarith
    have h2 : w 0 + w 2 * a = 0 := by nlinarith [inv_pos.mpr htx]
    linarith
  have hw1 : w 1 = -b * w 2 := by
    have h1 : (Real.sqrt (1 + b ^ 2))⁻¹ * (w 1 + w 2 * b) = 0 := by linarith
    have h2 : w 1 + w 2 * b = 0 := by nlinarith [inv_pos.mpr hty]
    linarith
  have hdot : w ⬝ᵥ (Real.sqrt (1 + (a ^ 2 + b ^ 2)))⁻¹ • ![a, b, -1] =
      -(Real.sqrt (1 + (a ^ 2 + b ^ 2)))⁻¹ * (1 + (a ^ 2 + b ^ 2)) * w 2 := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw0, hw1]; ring
  have h0 : w 0 = (w ⬝ᵥ (Real.sqrt (1 + (a ^ 2 + b ^ 2)))⁻¹ • ![a, b, -1]) *
      ((Real.sqrt (1 + (a ^ 2 + b ^ 2)))⁻¹ * a) := by
    rw [hdot, hw0]; field_simp [hcn.ne']; rw [hcsq]
  have h1 : w 1 = (w ⬝ᵥ (Real.sqrt (1 + (a ^ 2 + b ^ 2)))⁻¹ • ![a, b, -1]) *
      ((Real.sqrt (1 + (a ^ 2 + b ^ 2)))⁻¹ * b) := by
    rw [hdot, hw1]; field_simp [hcn.ne']; rw [hcsq]
  have h2 : w 2 = (w ⬝ᵥ (Real.sqrt (1 + (a ^ 2 + b ^ 2)))⁻¹ • ![a, b, -1]) *
      ((Real.sqrt (1 + (a ^ 2 + b ^ 2)))⁻¹ * (-1)) := by
    rw [hdot]; field_simp [hcn.ne']; rw [hcsq]
  ext i; rcases i with ⟨_ | _ | _ | _, hk⟩
  · simpa [Pi.smul_apply, smul_eq_mul] using h0
  · simpa [Pi.smul_apply, smul_eq_mul] using h1
  · simpa [Pi.smul_apply, smul_eq_mul] using h2
  · omega

/-- 3D Fermat stationary principle: `∂H/∂x = 0 ∧ ∂H/∂y = 0 ↔ v₀ · τ_x = v · τ_x ∧ v₀ · τ_y =
v · τ_y`, forcing specular reflection `v = v₀ - 2 (v₀ · ν) ν` with `v₀ · ν < 0 < v · ν`. -/
theorem fermat3D_stationary_iff_reflection {f fx fy : ℝ × ℝ → ℝ} {ε x₀ y₀ x₁ y₁ x y : ℝ}
    (hfx : HasDerivAt (fun u ↦ f (u, y)) (fx (x, y)) x)
    (hfy : HasDerivAt (fun v ↦ f (x, v)) (fy (x, y)) y)
    (hz : 0 < 1 + ε * f (x, y)) :
    ((HasDerivAt (fun u ↦ fermatPath3D f ε x₀ y₀ x₁ y₁ u y) 0 x ∧
        HasDerivAt (fun v ↦ fermatPath3D f ε x₀ y₀ x₁ y₁ x v) 0 y) ↔
      (incomingVel3D f ε x₀ y₀ x y ⬝ᵥ tangentVec3DX fx ε x y =
          outgoingVel3D f ε x₁ y₁ x y ⬝ᵥ tangentVec3DX fx ε x y ∧
        incomingVel3D f ε x₀ y₀ x y ⬝ᵥ tangentVec3DY fy ε x y =
          outgoingVel3D f ε x₁ y₁ x y ⬝ᵥ tangentVec3DY fy ε x y)) ∧
    ((incomingVel3D f ε x₀ y₀ x y ⬝ᵥ tangentVec3DX fx ε x y =
          outgoingVel3D f ε x₁ y₁ x y ⬝ᵥ tangentVec3DX fx ε x y ∧
        incomingVel3D f ε x₀ y₀ x y ⬝ᵥ tangentVec3DY fy ε x y =
          outgoingVel3D f ε x₁ y₁ x y ⬝ᵥ tangentVec3DY fy ε x y) →
      outgoingVel3D f ε x₁ y₁ x y =
        incomingVel3D f ε x₀ y₀ x y -
          (2 * (incomingVel3D f ε x₀ y₀ x y ⬝ᵥ normalVec3D fx fy ε x y)) •
            normalVec3D fx fy ε x y ∧
      incomingVel3D f ε x₀ y₀ x y ⬝ᵥ normalVec3D fx fy ε x y < 0 ∧
      0 < outgoingVel3D f ε x₁ y₁ x y ⬝ᵥ normalVec3D fx fy ε x y) := by
  have hxpos : 0 < Real.sqrt (1 + ε ^ 2 * fx (x, y) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hypos : 0 < Real.sqrt (1 + ε ^ 2 * fy (x, y) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdx := hasDerivAt_fermatPath3D_x (x₀ := x₀) (y₀ := y₀) (x₁ := x₁) (y₁ := y₁) hfx hz
  have hdy := hasDerivAt_fermatPath3D_y (x₀ := x₀) (y₀ := y₀) (x₁ := x₁) (y₁ := y₁) hfy hz
  refine ⟨⟨fun ⟨h0x, h0y⟩ ↦ ⟨by have := h0x.unique hdx; nlinarith,
      by have := h0y.unique hdy; nlinarith⟩,
    fun ⟨hex, hey⟩ ↦ ⟨hdx.congr_deriv (by rw [hex]; ring),
      hdy.congr_deriv (by rw [hey]; ring)⟩⟩, fun ⟨hex, hey⟩ ↦ ?_⟩
  let v₀ := incomingVel3D f ε x₀ y₀ x y; let v := outgoingVel3D f ε x₁ y₁ x y
  let τx := tangentVec3DX fx ε x y; let τy := tangentVec3DY fy ε x y
  let ν := normalVec3D fx fy ε x y
  have hwx : (v - v₀) ⬝ᵥ τx = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply] at hex ⊢; linarith
  have hwy : (v - v₀) ⬝ᵥ τy = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply] at hey ⊢; linarith
  have hmx : (ε * fx (x, y)) ^ 2 = ε ^ 2 * fx (x, y) ^ 2 := by ring
  have hmy : (ε * fy (x, y)) ^ 2 = ε ^ 2 * fy (x, y) ^ 2 := by ring
  have hw_col := fin3_orth_tangent_eq_normal_proj (a := ε * fx (x, y)) (b := ε * fy (x, y))
    (v - v₀) (by simpa [τx, tangentVec3DX_def, hmx] using hwx)
    (by simpa [τy, tangentVec3DY_def, hmy] using hwy)
  have hν_eq : (Real.sqrt (1 + ((ε * fx (x, y)) ^ 2 + (ε * fy (x, y)) ^ 2)))⁻¹ •
      ![ε * fx (x, y), ε * fy (x, y), -1] = ν := by
    simp only [ν, normalVec3D_def, hmx, hmy]; ring_nf
  rw [hν_eq] at hw_col
  set α := (v - v₀) ⬝ᵥ ν
  have hv_eq : v = v₀ + α • ν := by
    ext i; have hi := congrFun hw_col i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hquad : α * (α + 2 * (v₀ ⬝ᵥ ν)) = 0 := by
    have hdot : v ⬝ᵥ v = v₀ ⬝ᵥ v₀ + 2 * α * (v₀ ⬝ᵥ ν) + α ^ 2 * (ν ⬝ᵥ ν) := by
      rw [hv_eq]; simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    rw [outgoingVel3D_dot_self hz, incomingVel3D_dot_self hz, normalVec3D_dot_self] at hdot
    linarith
  have hv0_2 : 0 < v₀ 2 := by
    rw [show v₀ = incomingVel3D f ε x₀ y₀ x y from rfl, incomingVel3D_def]
    exact mul_pos (inv_pos.mpr (rayLen3D_pos hz)) hz
  have hv_2 : v 2 < 0 := by
    rw [show v = outgoingVel3D f ε x₁ y₁ x y from rfl, outgoingVel3D_def]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (rayLen3D_pos hz)) (neg_lt_zero.mpr hz)
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have h2 : v 2 = v₀ 2 := by rw [congrFun hv_eq 2]; simp [h0]
    linarith
  have hα : α = -2 * (v₀ ⬝ᵥ ν) := by linarith [(mul_eq_zero.mp hquad).resolve_left hα_ne]
  have hrefl : v = v₀ - (2 * (v₀ ⬝ᵥ ν)) • ν := by
    rw [hv_eq, hα]; ext i; simp; ring
  have hν_2 : ν 2 < 0 := by
    rw [show ν = normalVec3D fx fy ε x y from rfl, normalVec3D_def]
    exact mul_neg_of_pos_of_neg
      (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (by norm_num)
  have hv2_diff : v 2 - v₀ 2 = -2 * (v₀ ⬝ᵥ ν) * ν 2 := by
    rw [congrFun hrefl 2]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hv_dot : v ⬝ᵥ ν = -(v₀ ⬝ᵥ ν) := by
    have hdot : v ⬝ᵥ ν = v₀ ⬝ᵥ ν - 2 * (v₀ ⬝ᵥ ν) * (ν ⬝ᵥ ν) := by
      rw [hrefl]; simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    rw [normalVec3D_dot_self] at hdot; linarith
  change v = v₀ - (2 * (v₀ ⬝ᵥ ν)) • ν ∧ v₀ ⬝ᵥ ν < 0 ∧ 0 < v ⬝ᵥ ν
  have hv0_dot : v₀ ⬝ᵥ ν < 0 := by nlinarith
  exact ⟨hrefl, hv0_dot, by linarith⟩

private lemma hasDerivAt_rayLen3D_param_x {f : ℝ × ℝ → ℝ} {ε a₀ b₀ x y : ℝ}
    (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun a ↦ rayLen3D f ε a b₀ x y) ((a₀ - x) / rayLen3D f ε a₀ b₀ x y) a₀ := by
  have hp : 0 < (x - a₀) ^ 2 + (y - b₀) ^ 2 + (1 + ε * f (x, y)) ^ 2 := by positivity
  have hinner : HasDerivAt (fun a ↦ (x - a) ^ 2 + (y - b₀) ^ 2 + (1 + ε * f (x, y)) ^ 2)
      (2 * (a₀ - x)) a₀ :=
    (((((hasDerivAt_id' a₀).const_sub x).pow 2).add_const ((y - b₀) ^ 2)).add_const
      ((1 + ε * f (x, y)) ^ 2)).congr_deriv (by ring)
  have heq : (fun a ↦ rayLen3D f ε a b₀ x y) =
      fun a ↦ Real.sqrt ((x - a) ^ 2 + (y - b₀) ^ 2 + (1 + ε * f (x, y)) ^ 2) := by
    ext a; rw [rayLen3D_def]
  rw [heq]; refine (hinner.sqrt hp.ne').congr_deriv ?_
  rw [rayLen3D_def]; field_simp [(Real.sqrt_pos.mpr hp).ne']

private lemma hasDerivAt_rayLen3D_param_y {f : ℝ × ℝ → ℝ} {ε a₀ b₀ x y : ℝ}
    (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun b ↦ rayLen3D f ε a₀ b x y) ((b₀ - y) / rayLen3D f ε a₀ b₀ x y) b₀ := by
  have hp : 0 < (x - a₀) ^ 2 + (y - b₀) ^ 2 + (1 + ε * f (x, y)) ^ 2 := by positivity
  have hinner : HasDerivAt (fun b ↦ (x - a₀) ^ 2 + (y - b) ^ 2 + (1 + ε * f (x, y)) ^ 2)
      (2 * (b₀ - y)) b₀ :=
    (((((hasDerivAt_id' b₀).const_sub y).pow 2).const_add ((x - a₀) ^ 2)).add_const
      ((1 + ε * f (x, y)) ^ 2)).congr_deriv (by ring)
  have heq : (fun b ↦ rayLen3D f ε a₀ b x y) =
      fun b ↦ Real.sqrt ((x - a₀) ^ 2 + (y - b) ^ 2 + (1 + ε * f (x, y)) ^ 2) := by
    ext b; rw [rayLen3D_def]
  rw [heq]; refine (hinner.sqrt hp.ne').congr_deriv ?_
  rw [rayLen3D_def]; field_simp [(Real.sqrt_pos.mpr hp).ne']

theorem hasDerivAt_rayLen3D_x₀ {f : ℝ × ℝ → ℝ} {ε x₀ y₀ x y : ℝ} (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun a ↦ rayLen3D f ε a y₀ x y) (-incomingVel3D f ε x₀ y₀ x y 0) x₀ := by
  refine (hasDerivAt_rayLen3D_param_x hz).congr_deriv ?_
  simp [incomingVel3D_def, div_eq_mul_inv]; ring

theorem hasDerivAt_rayLen3D_y₀ {f : ℝ × ℝ → ℝ} {ε x₀ y₀ x y : ℝ} (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun b ↦ rayLen3D f ε x₀ b x y) (-incomingVel3D f ε x₀ y₀ x y 1) y₀ := by
  refine (hasDerivAt_rayLen3D_param_y hz).congr_deriv ?_
  simp [incomingVel3D_def, div_eq_mul_inv]; ring

theorem hasDerivAt_rayLen3D_x₁ {f : ℝ × ℝ → ℝ} {ε x₁ y₁ x y : ℝ} (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun a ↦ rayLen3D f ε a y₁ x y) (outgoingVel3D f ε x₁ y₁ x y 0) x₁ := by
  refine (hasDerivAt_rayLen3D_param_x hz).congr_deriv ?_
  simp [outgoingVel3D_def, div_eq_mul_inv]; ring

/-- `eqB6` partial derivative `∂h₁/∂y₁ = +v_{y,1}` (repaired from printed `-v_{y,1}`). -/
theorem hasDerivAt_rayLen3D_y₁ {f : ℝ × ℝ → ℝ} {ε x₁ y₁ x y : ℝ} (hz : 0 < 1 + ε * f (x, y)) :
    HasDerivAt (fun b ↦ rayLen3D f ε x₁ b x y) (outgoingVel3D f ε x₁ y₁ x y 1) y₁ := by
  refine (hasDerivAt_rayLen3D_param_y hz).congr_deriv ?_
  simp [outgoingVel3D_def, div_eq_mul_inv]; ring

/-- Counterexample showing `∂h₁/∂y₁` in `eqB6` (L1545) equals `+v_{y,1}`, not `-v_{y,1}`. -/
theorem eqB6_paper_sign_counterexample :
    let f : ℝ × ℝ → ℝ := fun _ ↦ 0
    deriv (fun b ↦ rayLen3D f 0 0 b 0 0) 1 ≠ -(outgoingVel3D f 0 0 1 0 0 1) := by
  dsimp only
  have hd := hasDerivAt_rayLen3D_y₁ (f := fun _ : ℝ × ℝ ↦ 0) (ε := 0) (x₁ := 0) (y₁ := 1)
    (x := 0) (y := 0) (by norm_num)
  rw [hd.deriv]; simp only [outgoingVel3D_def, rayLen3D_def, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_one]
  norm_num
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  intro h; linarith

/-- 3D Fermat generating function `F(q₀, q₁) = H(x_*(q₀, q₁))` (`eqB7`). -/
noncomputable def fermatGeneratingFunction3D (f : ℝ × ℝ → ℝ) (ε : ℝ)
    (x_star : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (q₀ q₁ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fermatPath3D f ε (q₀ 0) (q₀ 1) (q₁ 0) (q₁ 1) (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2

theorem fermatGeneratingFunction3D_def (f : ℝ × ℝ → ℝ) (ε : ℝ)
    (x_star : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (q₀ q₁ : EuclideanSpace ℝ (Fin 2)) :
    fermatGeneratingFunction3D f ε x_star q₀ q₁ =
      fermatPath3D f ε (q₀ 0) (q₀ 1) (q₁ 0) (q₁ 1)
        (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2 := by rw [fermatGeneratingFunction3D]

private lemma hasFDerivAt_rayLen3D_quad {f fx fy : ℝ × ℝ → ℝ} {ε a₀ b₀ xs ys : ℝ}
    (hf : HasFDerivAt f (fx (xs, ys) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fy (xs, ys) • ContinuousLinearMap.snd ℝ ℝ ℝ) (xs, ys))
    (hz : 0 < 1 + ε * f (xs, ys)) :
    HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ rayLen3D f ε p.1.1 p.1.2 p.2.1 p.2.2)
      (((a₀ - xs) / rayLen3D f ε a₀ b₀ xs ys) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        ((b₀ - ys) / rayLen3D f ε a₀ b₀ xs ys) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        ((xs - a₀ + (1 + ε * f (xs, ys)) * (ε * fx (xs, ys))) / rayLen3D f ε a₀ b₀ xs ys) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        ((ys - b₀ + (1 + ε * f (xs, ys)) * (ε * fy (xs, ys))) / rayLen3D f ε a₀ b₀ xs ys) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))))
      ((a₀, b₀), (xs, ys)) := by
  have hp : 0 < (xs - a₀) ^ 2 + (ys - b₀) ^ 2 + (1 + ε * f (xs, ys)) ^ 2 := by positivity
  let p0 : (ℝ × ℝ) × (ℝ × ℝ) := ((a₀, b₀), (xs, ys))
  have ha : HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1) _ p0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (a₀, b₀))).comp p0
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) (p := p0))
  have hb : HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2) _ p0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (a₀, b₀))).comp p0
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) (p := p0))
  have hx : HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.1) _ p0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (xs, ys))).comp p0
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) (p := p0))
  have hy : HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2) _ p0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (xs, ys))).comp p0
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) (p := p0))
  have hfc := ((hf.comp p0
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) (p := p0))).const_mul ε).const_add 1
  have hsq := ((((hx.fun_sub ha).pow 2).fun_add ((hy.fun_sub hb).pow 2)).fun_add
    (hfc.pow 2)).sqrt hp.ne'
  have heq : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ rayLen3D f ε p.1.1 p.1.2 p.2.1 p.2.2) =
      fun p ↦ Real.sqrt ((p.2.1 - p.1.1) ^ 2 + (p.2.2 - p.1.2) ^ 2 + (1 + ε * f p.2) ^ 2) := by
    ext p; rw [rayLen3D_def]
  rw [heq]; refine hsq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hsne : rayLen3D f ε a₀ b₀ xs ys ≠ 0 := (rayLen3D_pos hz).ne'
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
    rayLen3D_def, p0]
  field_simp [hsne]; ring

private lemma fermat3D_stat_cancel_x {f fx : ℝ × ℝ → ℝ} {ε x₀ y₀ x₁ y₁ xs ys : ℝ}
    (hz : 0 < 1 + ε * f (xs, ys))
    (hstatX : incomingVel3D f ε x₀ y₀ xs ys ⬝ᵥ tangentVec3DX fx ε xs ys =
      outgoingVel3D f ε x₁ y₁ xs ys ⬝ᵥ tangentVec3DX fx ε xs ys) :
    (xs - x₀ + (1 + ε * f (xs, ys)) * (ε * fx (xs, ys))) / rayLen3D f ε x₀ y₀ xs ys +
      (xs - x₁ + (1 + ε * f (xs, ys)) * (ε * fx (xs, ys))) / rayLen3D f ε x₁ y₁ xs ys = 0 := by
  have hs0 : rayLen3D f ε x₀ y₀ xs ys ≠ 0 := (rayLen3D_pos hz).ne'
  have hs1 : rayLen3D f ε x₁ y₁ xs ys ≠ 0 := (rayLen3D_pos hz).ne'
  have htn : Real.sqrt (1 + ε ^ 2 * fx (xs, ys) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [incomingVel3D_def, outgoingVel3D_def, tangentVec3DX_def, dotProduct,
    Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hstatX
  field_simp [hs0, hs1, htn] at hstatX ⊢; linarith

private lemma fermat3D_stat_cancel_y {f fy : ℝ × ℝ → ℝ} {ε x₀ y₀ x₁ y₁ xs ys : ℝ}
    (hz : 0 < 1 + ε * f (xs, ys))
    (hstatY : incomingVel3D f ε x₀ y₀ xs ys ⬝ᵥ tangentVec3DY fy ε xs ys =
      outgoingVel3D f ε x₁ y₁ xs ys ⬝ᵥ tangentVec3DY fy ε xs ys) :
    (ys - y₀ + (1 + ε * f (xs, ys)) * (ε * fy (xs, ys))) / rayLen3D f ε x₀ y₀ xs ys +
      (ys - y₁ + (1 + ε * f (xs, ys)) * (ε * fy (xs, ys))) / rayLen3D f ε x₁ y₁ xs ys = 0 := by
  have hs0 : rayLen3D f ε x₀ y₀ xs ys ≠ 0 := (rayLen3D_pos hz).ne'
  have hs1 : rayLen3D f ε x₁ y₁ xs ys ≠ 0 := (rayLen3D_pos hz).ne'
  have htn : Real.sqrt (1 + ε ^ 2 * fy (xs, ys) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [incomingVel3D_def, outgoingVel3D_def, tangentVec3DY_def, dotProduct,
    Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hstatY
  field_simp [hs0, hs1, htn] at hstatY ⊢; linarith

/-- Differential `dF = -v_{x,0} dx₀ - v_{y,0} dy₀ + v_{x,1} dx₁ + v_{y,1} dy₁` (`eqB7`). -/
theorem hasFDerivAt_fermatGeneratingFunction3D {f fx fy : ℝ × ℝ → ℝ} {ε : ℝ}
    {q₀ q₁ : EuclideanSpace ℝ (Fin 2)}
    {x_star : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ}
    {dx : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] (ℝ × ℝ)}
    (hx : HasFDerivAt x_star dx (q₀, q₁))
    (hf : HasFDerivAt f (fx (x_star (q₀, q₁)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fy (x_star (q₀, q₁)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x_star (q₀, q₁)))
    (hz : 0 < 1 + ε * f (x_star (q₀, q₁)))
    (hstatX : incomingVel3D f ε (q₀ 0) (q₀ 1) (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2 ⬝ᵥ
        tangentVec3DX fx ε (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2 =
      outgoingVel3D f ε (q₁ 0) (q₁ 1) (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2 ⬝ᵥ
        tangentVec3DX fx ε (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2)
    (hstatY : incomingVel3D f ε (q₀ 0) (q₀ 1) (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2 ⬝ᵥ
        tangentVec3DY fy ε (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2 =
      outgoingVel3D f ε (q₁ 0) (q₁ 1) (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2 ⬝ᵥ
        tangentVec3DY fy ε (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2) :
    HasFDerivAt (Function.uncurry (fermatGeneratingFunction3D f ε x_star))
      (-((innerSL ℝ (WithLp.toLp 2
          ![incomingVel3D f ε (q₀ 0) (q₀ 1) (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2 0,
            incomingVel3D f ε (q₀ 0) (q₀ 1) (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2 1])).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) +
        ((innerSL ℝ (WithLp.toLp 2
          ![outgoingVel3D f ε (q₁ 0) (q₁ 1) (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2 0,
            outgoingVel3D f ε (q₁ 0) (q₁ 1) (x_star (q₀, q₁)).1 (x_star (q₀, q₁)).2 1])).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))))
      (q₀, q₁) := by
  set xs := x_star (q₀, q₁)
  have hfx' : HasFDerivAt f (fx (xs.1, xs.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fy (xs.1, xs.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (xs.1, xs.2) := by simpa [xs] using hf
  have hhz' : 0 < 1 + ε * f (xs.1, xs.2) := by simpa [xs] using hz
  let pr0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let pr1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let mapQ0 := (pr0.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)))).prod (pr1.comp (ContinuousLinearMap.fst ℝ _ _))
  let mapQ1 := (pr0.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)))).prod (pr1.comp (ContinuousLinearMap.snd ℝ _ _))
  have h0 := (hasFDerivAt_rayLen3D_quad (a₀ := q₀ 0) (b₀ := q₀ 1) hfx' hhz').comp (q₀, q₁)
    (mapQ0.hasFDerivAt.prodMk hx)
  have h1 := (hasFDerivAt_rayLen3D_quad (a₀ := q₁ 0) (b₀ := q₁ 1) hfx' hhz').comp (q₀, q₁)
    (mapQ1.hasFDerivAt.prodMk hx)
  have heq_fn : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      rayLen3D f ε (p.1 0) (p.1 1) (x_star p).1 (x_star p).2 +
        rayLen3D f ε (p.2 0) (p.2 1) (x_star p).1 (x_star p).2) =
      Function.uncurry (fermatGeneratingFunction3D f ε x_star) := by
    ext p; simp [Function.uncurry, fermatGeneratingFunction3D_def, fermatPath3D_def]
  rw [← heq_fn]; refine (h0.fun_add h1).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  have hpx := fermat3D_stat_cancel_x hhz' (by simpa [xs] using hstatX)
  have hpy := fermat3D_stat_cancel_y hhz' (by simpa [xs] using hstatY)
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
    mapQ0, mapQ1, pr0, pr1, PiLp.proj_apply, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, incomingVel3D_def, outgoingVel3D_def, Pi.smul_apply]
  linear_combination (dx p).1 * hpx + (dx p).2 * hpy +
    (p.1 0) * (by ring : (q₀ 0 - xs.1) / rayLen3D f ε (q₀ 0) (q₀ 1) xs.1 xs.2 +
      (rayLen3D f ε (q₀ 0) (q₀ 1) xs.1 xs.2)⁻¹ * (xs.1 - q₀ 0) = 0) +
    (p.1 1) * (by ring : (q₀ 1 - xs.2) / rayLen3D f ε (q₀ 0) (q₀ 1) xs.1 xs.2 +
      (rayLen3D f ε (q₀ 0) (q₀ 1) xs.1 xs.2)⁻¹ * (xs.2 - q₀ 1) = 0) +
    (p.2 0) * (by ring : (q₁ 0 - xs.1) / rayLen3D f ε (q₁ 0) (q₁ 1) xs.1 xs.2 -
      (rayLen3D f ε (q₁ 0) (q₁ 1) xs.1 xs.2)⁻¹ * (q₁ 0 - xs.1) = 0) +
    (p.2 1) * (by ring : (q₁ 1 - xs.2) / rayLen3D f ε (q₁ 0) (q₁ 1) xs.1 xs.2 -
      (rayLen3D f ε (q₁ 0) (q₁ 1) xs.1 xs.2)⁻¹ * (q₁ 1 - xs.2) = 0)

private lemma clm_prod_real_eq (L : ℝ × ℝ →L[ℝ] ℝ) :
    L = (L (1, 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (L (0, 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
  have h1 : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [h1, map_add, map_smul, map_smul]
  simp [smul_eq_mul]; ring

private lemma contDiffAt_fermatGeneratingFunction3D {f : ℝ × ℝ → ℝ} {ε : ℝ}
    {x_star : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x_star p₀)) (hx : ContDiffAt ℝ 2 x_star p₀)
    (hz : 0 < 1 + ε * f (x_star p₀)) :
    ContDiffAt ℝ 2 (Function.uncurry (fermatGeneratingFunction3D f ε x_star)) p₀ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let pr0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let pr1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hq00 : ContDiffAt ℝ 2 (fun p : E × E ↦ p.1 0) p₀ :=
    (pr0.comp (ContinuousLinearMap.fst ℝ E E)).contDiff.contDiffAt
  have hq01 : ContDiffAt ℝ 2 (fun p : E × E ↦ p.1 1) p₀ :=
    (pr1.comp (ContinuousLinearMap.fst ℝ E E)).contDiff.contDiffAt
  have hq10 : ContDiffAt ℝ 2 (fun p : E × E ↦ p.2 0) p₀ :=
    (pr0.comp (ContinuousLinearMap.snd ℝ E E)).contDiff.contDiffAt
  have hq11 : ContDiffAt ℝ 2 (fun p : E × E ↦ p.2 1) p₀ :=
    (pr1.comp (ContinuousLinearMap.snd ℝ E E)).contDiff.contDiffAt
  have hxs1 : ContDiffAt ℝ 2 (fun p ↦ (x_star p).1) p₀ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp p₀ hx
  have hxs2 : ContDiffAt ℝ 2 (fun p ↦ (x_star p).2) p₀ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt.comp p₀ hx
  have hsurf : ContDiffAt ℝ 2 (fun p ↦ 1 + ε * f (x_star p)) p₀ :=
    contDiffAt_const.add (contDiffAt_const.mul (hf.comp p₀ hx))
  have harg0 : ((x_star p₀).1 - p₀.1 0) ^ 2 + ((x_star p₀).2 - p₀.1 1) ^ 2 +
      (1 + ε * f (x_star p₀)) ^ 2 ≠ 0 := by positivity
  have harg1 : ((x_star p₀).1 - p₀.2 0) ^ 2 + ((x_star p₀).2 - p₀.2 1) ^ 2 +
      (1 + ε * f (x_star p₀)) ^ 2 ≠ 0 := by positivity
  have heq : Function.uncurry (fermatGeneratingFunction3D f ε x_star) =
      fun p : E × E ↦
        Real.sqrt (((x_star p).1 - p.1 0) ^ 2 + ((x_star p).2 - p.1 1) ^ 2 +
          (1 + ε * f (x_star p)) ^ 2) +
        Real.sqrt (((x_star p).1 - p.2 0) ^ 2 + ((x_star p).2 - p.2 1) ^ 2 +
          (1 + ε * f (x_star p)) ^ 2) := by
    ext p; simp [Function.uncurry, fermatGeneratingFunction3D_def, fermatPath3D_def, rayLen3D_def]
  rw [heq]
  exact (((((hxs1.sub hq00).pow 2).add ((hxs2.sub hq01).pow 2)).add (hsurf.pow 2)).sqrt harg0).add
    (((((hxs1.sub hq10).pow 2).add ((hxs2.sub hq11).pow 2)).add (hsurf.pow 2)).sqrt harg1)

/-- Instantiation of `generatingFunction_mem_symplecticGroup` (`Waveguide2D.lean`) for `l = Fin 2`:
the `4 × 4` Jacobian matrix lies in `Matrix.symplecticGroup (Fin 2) ℝ`. -/
theorem fermat3D_mem_symplecticGroup {f : ℝ × ℝ → ℝ} {ε : ℝ}
    {q₁ p₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x_star : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ}
    {z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    {dq₁ dp₁ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x_star (z₀.1, q₁ z₀)))
    (hx : ContDiffAt ℝ 2 x_star (z₀.1, q₁ z₀))
    (hq₁ : HasFDerivAt q₁ dq₁ z₀) (hp₁ : HasFDerivAt p₁ dp₁ z₀)
    (hz : 0 < 1 + ε * f (x_star (z₀.1, q₁ z₀)))
    (hstat : ∀ᶠ p in 𝓝 (z₀.1, q₁ z₀),
      let fx : ℝ × ℝ → ℝ := fun u ↦ fderiv ℝ f u (1, 0)
      let fy : ℝ × ℝ → ℝ := fun u ↦ fderiv ℝ f u (0, 1)
      let xs := x_star p
      incomingVel3D f ε (p.1 0) (p.1 1) xs.1 xs.2 ⬝ᵥ tangentVec3DX fx ε xs.1 xs.2 =
        outgoingVel3D f ε (p.2 0) (p.2 1) xs.1 xs.2 ⬝ᵥ tangentVec3DX fx ε xs.1 xs.2 ∧
      incomingVel3D f ε (p.1 0) (p.1 1) xs.1 xs.2 ⬝ᵥ tangentVec3DY fy ε xs.1 xs.2 =
        outgoingVel3D f ε (p.2 0) (p.2 1) xs.1 xs.2 ⬝ᵥ tangentVec3DY fy ε xs.1 xs.2)
    (hvel : ∀ᶠ z in 𝓝 z₀,
      let xs := x_star (z.1, q₁ z)
      (z.2 0 = incomingVel3D f ε (z.1 0) (z.1 1) xs.1 xs.2 0 ∧
       z.2 1 = incomingVel3D f ε (z.1 0) (z.1 1) xs.1 xs.2 1) ∧
      (p₁ z 0 = outgoingVel3D f ε (q₁ z 0) (q₁ z 1) xs.1 xs.2 0 ∧
       p₁ z 1 = outgoingVel3D f ε (q₁ z 0) (q₁ z 1) xs.1 xs.2 1)) :
    genFuncJacobian dq₁ dp₁ ∈ Matrix.symplecticGroup (Fin 2) ℝ := by
  let F := fermatGeneratingFunction3D f ε x_star; let p₀ := (z₀.1, q₁ z₀)
  have hF := contDiffAt_fermatGeneratingFunction3D hf hx hz
  have hfx_ev : ∀ᶠ u in 𝓝 (x_star p₀), DifferentiableAt ℝ f u :=
    (hf.eventually (by simp)).mono fun _ hu ↦ hu.differentiableAt (by simp)
  have hx_ev : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ x_star p :=
    (hx.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp)
  have hsurf_ev : ∀ᶠ p in 𝓝 p₀, 0 < 1 + ε * f (x_star p) :=
    (continuousAt_const.add (continuousAt_const.mul
      (hf.continuousAt.comp hx.continuousAt))).eventually (Ioi_mem_nhds hz)
  have hmap_cont : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (z.1, q₁ z)) z₀ := continuousAt_fst.prodMk hq₁.continuousAt
  have hdiff_p := hx_ev.and ((hx.continuousAt.eventually hfx_ev).and hsurf_ev)
  have hgen : ∀ᶠ z in 𝓝 z₀, HasFDerivAt (Function.uncurry F)
      (-((innerSL ℝ z.2).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)))) +
        (innerSL ℝ (p₁ z)).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)))) (z.1, q₁ z) := by
    filter_upwards [hmap_cont.eventually (hdiff_p.and hstat), hvel] with
      z ⟨⟨hdx, hdf, hzp⟩, hstatz⟩ hvz
    have hdf' : HasFDerivAt f ((fun u ↦ fderiv ℝ f u (1, 0)) (x_star (z.1, q₁ z)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
        (fun u ↦ fderiv ℝ f u (0, 1)) (x_star (z.1, q₁ z)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (x_star (z.1, q₁ z)) := by
      simpa [← clm_prod_real_eq] using hdf.hasFDerivAt
    have hdF := hasFDerivAt_fermatGeneratingFunction3D
      (fx := fun u ↦ fderiv ℝ f u (1, 0)) (fy := fun u ↦ fderiv ℝ f u (0, 1)) (ε := ε)
      hdx.hasFDerivAt hdf' hzp hstatz.1 hstatz.2
    have hvin : WithLp.toLp 2
        ![incomingVel3D f ε (z.1 0) (z.1 1) (x_star (z.1, q₁ z)).1 (x_star (z.1, q₁ z)).2 0,
          incomingVel3D f ε (z.1 0) (z.1 1) (x_star (z.1, q₁ z)).1 (x_star (z.1, q₁ z)).2 1] =
        z.2 := by ext i; fin_cases i <;> [exact hvz.1.1.symm; exact hvz.1.2.symm]
    have hvout : WithLp.toLp 2
        ![outgoingVel3D f ε (q₁ z 0) (q₁ z 1) (x_star (z.1, q₁ z)).1 (x_star (z.1, q₁ z)).2 0,
          outgoingVel3D f ε (q₁ z 0) (q₁ z 1) (x_star (z.1, q₁ z)).1 (x_star (z.1, q₁ z)).2 1] =
        p₁ z := by ext i; fin_cases i <;> [exact hvz.2.1.symm; exact hvz.2.2.symm]
    simpa [F, hvin, hvout] using hdF
  exact generatingFunction_mem_symplecticGroup (l := Fin 2) hF hq₁ hp₁
    (hgen.mono fun _ hz δ ↦ by rw [hz.fderiv]; simp)
    (hgen.mono fun _ hz δ ↦ by rw [hz.fderiv]; simp)

end CorrugatedFermat3D

section CorrugatedMap3D

/-- Implicit 3D transit-time equation `1 + ε f(x + τ v_x, y + τ v_y) - τ √(1 - v_x² - v_y²) = 0`
(`eq14`). -/
noncomputable def transitEq3D (f : ℝ × ℝ → ℝ) (ε x y vx vy τ : ℝ) : ℝ :=
  1 + ε * f (x + τ * vx, y + τ * vy) - τ * Real.sqrt (1 - vx ^ 2 - vy ^ 2)

theorem transitEq3D_def (f : ℝ × ℝ → ℝ) (ε x y vx vy τ : ℝ) :
    transitEq3D f ε x y vx vy τ =
      1 + ε * f (x + τ * vx, y + τ * vy) - τ * Real.sqrt (1 - vx ^ 2 - vy ^ 2) := by
  rw [transitEq3D]

/-- Existence and global uniqueness of the 3D transit time `τ` in `[c₁ / v_z, c₂ / v_z]`. -/
theorem existsUnique_transitTime3D {f fx fy : ℝ × ℝ → ℝ} {ε x y vx vy c₁ c₂ : ℝ}
    (hv : vx ^ 2 + vy ^ 2 < 1)
    (hf : ∀ p : ℝ × ℝ, HasFDerivAt f (fx p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hc : c₁ ≤ c₂) (hf_bnd : ∀ p : ℝ × ℝ, c₁ ≤ 1 + ε * f p ∧ 1 + ε * f p ≤ c₂)
    (hslope : ∀ p : ℝ × ℝ, |ε * (vx * fx p + vy * fy p)| < Real.sqrt (1 - vx ^ 2 - vy ^ 2)) :
    ∃ τ ∈ Set.Icc (c₁ / Real.sqrt (1 - vx ^ 2 - vy ^ 2))
        (c₂ / Real.sqrt (1 - vx ^ 2 - vy ^ 2)),
      transitEq3D f ε x y vx vy τ = 0 ∧
        ∀ τ', transitEq3D f ε x y vx vy τ' = 0 → τ' = τ := by
  let s := Real.sqrt (1 - vx ^ 2 - vy ^ 2)
  have hs : 0 < s := by
    dsimp only [s]; rw [← unperturbed3DVelZ_def]; exact unperturbed3DVelZ_pos hv
  let G : ℝ → ℝ := fun τ ↦ 1 + ε * f (x + τ * vx, y + τ * vy) - τ * s
  have hG_pt : ∀ τ : ℝ, transitEq3D f ε x y vx vy τ = G τ := fun _ ↦ rfl
  simp_rw [hG_pt]
  have hGderiv : ∀ τ, HasDerivAt G
      (ε * (vx * fx (x + τ * vx, y + τ * vy) + vy * fy (x + τ * vx, y + τ * vy)) - s) τ := by
    intro τ
    have harg : HasDerivAt (fun t ↦ (x + t * vx, y + t * vy)) (vx, vy) τ :=
      ((((hasDerivAt_id' τ).mul_const vx).const_add x).congr_deriv (by ring)).prodMk
        ((((hasDerivAt_id' τ).mul_const vy).const_add y).congr_deriv (by ring))
    have hfc := (((hf (x + τ * vx, y + τ * vy)).comp_hasDerivAt τ harg).const_mul ε).const_add 1
    refine (hfc.fun_sub ((hasDerivAt_id' τ).mul_const s)).congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  have hanti : StrictAnti G := strictAnti_of_deriv_neg fun τ ↦ by
    rw [(hGderiv τ).deriv]
    have hsl := le_abs_self
      (ε * (vx * fx (x + τ * vx, y + τ * vy) + vy * fy (x + τ * vx, y + τ * vy)))
    linarith [hslope (x + τ * vx, y + τ * vy)]
  have hcont : Continuous G := continuous_iff_continuousAt.mpr fun τ ↦ (hGderiv τ).continuousAt
  have hG1 : 0 ≤ G (c₁ / s) := by
    dsimp only [G]; rw [div_mul_cancel₀ c₁ hs.ne']
    linarith [(hf_bnd (x + c₁ / s * vx, y + c₁ / s * vy)).1]
  have hG2 : G (c₂ / s) ≤ 0 := by
    dsimp only [G]; rw [div_mul_cancel₀ c₂ hs.ne']
    linarith [(hf_bnd (x + c₂ / s * vx, y + c₂ / s * vy)).2]
  rcases intermediate_value_Icc' (div_le_div_of_nonneg_right hc hs.le) hcont.continuousOn
      (⟨hG2, hG1⟩ : (0 : ℝ) ∈ Set.Icc (G (c₂ / s)) (G (c₁ / s))) with ⟨τ, hτIcc, hτ0⟩
  exact ⟨τ, hτIcc, hτ0, fun τ' hτ' ↦ hanti.injective (hτ'.trans hτ0.symm)⟩

/-- Bisection bracket `[0.5 / v_z, 1.5 / v_z]` when `0 ≤ ε ≤ 1/2` and `|f| ≤ 1`. -/
theorem existsUnique_transitTime3D_bisection {f fx fy : ℝ × ℝ → ℝ} {ε x y vx vy : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2) (hv : vx ^ 2 + vy ^ 2 < 1)
    (hf : ∀ p : ℝ × ℝ, HasFDerivAt f (fx p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hf_bnd : ∀ p : ℝ × ℝ, |f p| ≤ 1)
    (hslope : ∀ p : ℝ × ℝ, ε * (|vx| * |fx p| + |vy| * |fy p|) < Real.sqrt (1 - vx ^ 2 - vy ^ 2)) :
    ∃ τ ∈ Set.Icc ((0.5 : ℝ) / Real.sqrt (1 - vx ^ 2 - vy ^ 2))
        ((1.5 : ℝ) / Real.sqrt (1 - vx ^ 2 - vy ^ 2)),
      transitEq3D f ε x y vx vy τ = 0 ∧
        ∀ τ', transitEq3D f ε x y vx vy τ' = 0 → τ' = τ := by
  refine existsUnique_transitTime3D hv hf (by norm_num)
    (fun p ↦ by have h := abs_le.mp (hf_bnd p); constructor <;> nlinarith) fun p ↦ ?_
  calc
    |ε * (vx * fx p + vy * fy p)| = |ε| * |vx * fx p + vy * fy p| := abs_mul _ _
    _ ≤ ε * (|vx * fx p| + |vy * fy p|) := by
      rw [abs_of_nonneg hε₀]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hε₀
    _ = ε * (|vx| * |fx p| + |vy| * |fy p|) := by simp [abs_mul]
    _ < Real.sqrt (1 - vx ^ 2 - vy ^ 2) := hslope p

private lemma hasStrictFDerivAt_transitEq3D {f fx fy : ℝ × ℝ → ℝ} {ε x₀ y₀ vx₀ vy₀ τ₀ : ℝ}
    (hv : vx₀ ^ 2 + vy₀ ^ 2 < 1)
    (hf : HasStrictFDerivAt f (fx (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fy (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀))
    (hnondeg : Real.sqrt (1 - vx₀ ^ 2 - vy₀ ^ 2) -
      ε * (vx₀ * fx (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀) +
        vy₀ * fy (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀)) ≠ 0) :
    let vz := Real.sqrt (1 - vx₀ ^ 2 - vy₀ ^ 2)
    let fxp := fx (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀)
    let fyp := fy (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀)
    let denom := vz - ε * (vx₀ * fxp + vy₀ * fyp)
    let L₁ : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
      ((ε * fxp) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (ε * fyp) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
      ((ε * τ₀ * fxp + τ₀ * vx₀ / vz) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (ε * τ₀ * fyp + τ₀ * vy₀ / vz) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
    let L₂ : ℝ →L[ℝ] ℝ := (-denom) • ContinuousLinearMap.id ℝ ℝ
    let G' := L₁.comp (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × (ℝ × ℝ)) ℝ) +
      L₂.comp (ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × (ℝ × ℝ)) ℝ)
    HasStrictFDerivAt (fun u : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦
        transitEq3D f ε u.1.1.1 u.1.1.2 u.1.2.1 u.1.2.2 u.2)
      G' (((x₀, y₀), (vx₀, vy₀)), τ₀) ∧
      (G' ∘L ContinuousLinearMap.inr ℝ ((ℝ × ℝ) × (ℝ × ℝ)) ℝ).IsInvertible ∧
      (G' ∘L ContinuousLinearMap.inr ℝ ((ℝ × ℝ) × (ℝ × ℝ)) ℝ).inverse =
        (-denom)⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
  dsimp only
  set vz := Real.sqrt (1 - vx₀ ^ 2 - vy₀ ^ 2)
  set fxp := fx (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀)
  set fyp := fy (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀)
  set denom := vz - ε * (vx₀ * fxp + vy₀ * fyp)
  have hp : 0 < 1 - vx₀ ^ 2 - vy₀ ^ 2 := one_sub_sq_sub_sq_pos hv
  have hspos : 0 < vz := Real.sqrt_pos.mpr hp
  let z₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((x₀, y₀), (vx₀, vy₀))
  let L₁ : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    ((ε * fxp) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (ε * fyp) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
    ((ε * τ₀ * fxp + τ₀ * vx₀ / vz) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (ε * τ₀ * fyp + τ₀ * vy₀ / vz) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  let L₂ : ℝ →L[ℝ] ℝ := (-denom) • ContinuousLinearMap.id ℝ ℝ
  let G' := L₁.comp (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × (ℝ × ℝ)) ℝ) +
    L₂.comp (ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × (ℝ × ℝ)) ℝ)
  have hq : HasStrictFDerivAt (fun u : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ u.1.1) _ (z₀, τ₀) :=
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) (p := z₀)).comp (z₀, τ₀)
      (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := (ℝ × ℝ) × (ℝ × ℝ)) (F := ℝ) (p := (z₀, τ₀)))
  have hv' : HasStrictFDerivAt (fun u : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ u.1.2) _ (z₀, τ₀) :=
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ) (p := z₀)).comp (z₀, τ₀)
      (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := (ℝ × ℝ) × (ℝ × ℝ)) (F := ℝ) (p := (z₀, τ₀)))
  have hτ : HasStrictFDerivAt (fun u : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ u.2) _ (z₀, τ₀) :=
    hasStrictFDerivAt_snd (𝕜 := ℝ) (E := (ℝ × ℝ) × (ℝ × ℝ)) (F := ℝ) (p := (z₀, τ₀))
  have hx := (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x₀, y₀))).comp (z₀, τ₀) hq
  have hy := (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x₀, y₀))).comp (z₀, τ₀) hq
  have hvx :=
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (vx₀, vy₀))).comp (z₀, τ₀) hv'
  have hvy :=
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (vx₀, vy₀))).comp (z₀, τ₀) hv'
  have hf_comp := ((hf.comp (z₀, τ₀) ((hx.fun_add (hτ.fun_mul hvx)).prodMk
    (hy.fun_add (hτ.fun_mul hvy)))).const_mul ε).const_add 1
  have hsqrt := (((hasStrictFDerivAt_const (1 : ℝ) (z₀, τ₀)).fun_sub (hvx.pow 2)).fun_sub
    (hvy.pow 2)).sqrt hp.ne'
  have heq : (fun u : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦
      transitEq3D f ε u.1.1.1 u.1.1.2 u.1.2.1 u.1.2.2 u.2) =
      fun u ↦ 1 + ε * f (u.1.1.1 + u.2 * u.1.2.1, u.1.1.2 + u.2 * u.1.2.2) -
        u.2 * Real.sqrt (1 - u.1.2.1 ^ 2 - u.1.2.2 ^ 2) := by
    ext u; rw [transitEq3D_def]
  rw [heq]
  have dG : HasStrictFDerivAt (fun u : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦
      1 + ε * f (u.1.1.1 + u.2 * u.1.2.1, u.1.1.2 + u.2 * u.1.2.2) -
        u.2 * Real.sqrt (1 - u.1.2.1 ^ 2 - u.1.2.2 ^ 2)) G' (z₀, τ₀) := by
    refine (hf_comp.fun_sub (hτ.fun_mul hsqrt)).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.id_apply, zero_apply, G', L₁, L₂, denom, z₀]
    rw [show Real.sqrt (1 - vx₀ ^ 2 - vy₀ ^ 2) = vz from rfl]
    field_simp [hspos.ne']; ring
  have heq_inr : G' ∘L ContinuousLinearMap.inr ℝ ((ℝ × ℝ) × (ℝ × ℝ)) ℝ = L₂ :=
    ContinuousLinearMap.ext fun _ ↦ by simp [G', L₂]
  have hid1 : L₂ ∘L ((-denom)⁻¹ • ContinuousLinearMap.id ℝ ℝ) = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun t ↦ by simp [L₂, smul_eq_mul]; field_simp [hnondeg]
  have hid2 : ((-denom)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ∘L L₂ = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun t ↦ by simp [L₂, smul_eq_mul]; field_simp [hnondeg]
  rw [heq_inr]
  exact ⟨dG, ContinuousLinearMap.IsInvertible.of_inverse hid1 hid2,
    ContinuousLinearMap.inverse_eq hid1 hid2⟩

/-- Local strict differentiability of the implicit 3D transit-time function `τ(x, y, v_x, v_y)`. -/
theorem hasStrictFDerivAt_implicitTransitTime3D {f fx fy : ℝ × ℝ → ℝ}
    {ε x₀ y₀ vx₀ vy₀ τ₀ : ℝ} (hv : vx₀ ^ 2 + vy₀ ^ 2 < 1)
    (hf : HasStrictFDerivAt f (fx (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fy (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀))
    (hroot : transitEq3D f ε x₀ y₀ vx₀ vy₀ τ₀ = 0)
    (hnondeg : Real.sqrt (1 - vx₀ ^ 2 - vy₀ ^ 2) -
      ε * (vx₀ * fx (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀) +
        vy₀ * fy (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀)) ≠ 0) :
    let vz := Real.sqrt (1 - vx₀ ^ 2 - vy₀ ^ 2)
    let fxp := fx (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀)
    let fyp := fy (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀)
    let denom := vz - ε * (vx₀ * fxp + vy₀ * fyp)
    ∃ τ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, τ ((x₀, y₀), (vx₀, vy₀)) = τ₀ ∧
      (∀ᶠ z in 𝓝 ((x₀, y₀), (vx₀, vy₀)), transitEq3D f ε z.1.1 z.1.2 z.2.1 z.2.2 (τ z) = 0) ∧
      HasStrictFDerivAt τ
        ((((ε * fxp) / denom) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((ε * fyp) / denom) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
        (((ε * τ₀ * fxp + τ₀ * vx₀ / vz) / denom) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((ε * τ₀ * fyp + τ₀ * vy₀ / vz) / denom) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
        ((x₀, y₀), (vx₀, vy₀)) := by
  rcases hasStrictFDerivAt_transitEq3D hv hf hnondeg with ⟨dG, hinv2, hinv_eq⟩
  let τ := dG.implicitFunctionOfProdDomain hinv2
  have hpt : τ ((x₀, y₀), (vx₀, vy₀)) = τ₀ :=
    (dG.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv2).self_of_nhds.mp rfl
  have hev : ∀ᶠ z in 𝓝 ((x₀, y₀), (vx₀, vy₀)),
      transitEq3D f ε z.1.1 z.1.2 z.2.1 z.2.2 (τ z) = 0 := by
    filter_upwards [dG.eventually_apply_implicitFunctionOfProdDomain hinv2] with z hz
    exact hz.trans hroot
  refine ⟨τ, hpt, hev, (dG.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv2).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ ?_)⟩
  rw [hinv_eq]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    smul_apply, ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hnondeg]; ring

/-- Transfer strict differentiability to any continuous 3D transit-time selector `τ`. -/
theorem hasStrictFDerivAt_transitTime3D {f fx fy : ℝ × ℝ → ℝ} {ε x₀ y₀ vx₀ vy₀ : ℝ}
    {τ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hv : vx₀ ^ 2 + vy₀ ^ 2 < 1)
    (hf : HasStrictFDerivAt f
      (fx (x₀ + τ ((x₀, y₀), (vx₀, vy₀)) * vx₀, y₀ + τ ((x₀, y₀), (vx₀, vy₀)) * vy₀) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        fy (x₀ + τ ((x₀, y₀), (vx₀, vy₀)) * vx₀, y₀ + τ ((x₀, y₀), (vx₀, vy₀)) * vy₀) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x₀ + τ ((x₀, y₀), (vx₀, vy₀)) * vx₀, y₀ + τ ((x₀, y₀), (vx₀, vy₀)) * vy₀))
    (hroot : ∀ᶠ z in 𝓝 ((x₀, y₀), (vx₀, vy₀)),
      transitEq3D f ε z.1.1 z.1.2 z.2.1 z.2.2 (τ z) = 0)
    (hcont : ContinuousAt τ ((x₀, y₀), (vx₀, vy₀)))
    (hnondeg : Real.sqrt (1 - vx₀ ^ 2 - vy₀ ^ 2) -
      ε * (vx₀ * fx (x₀ + τ ((x₀, y₀), (vx₀, vy₀)) * vx₀,
          y₀ + τ ((x₀, y₀), (vx₀, vy₀)) * vy₀) +
        vy₀ * fy (x₀ + τ ((x₀, y₀), (vx₀, vy₀)) * vx₀,
          y₀ + τ ((x₀, y₀), (vx₀, vy₀)) * vy₀)) ≠ 0) :
    let τ₀ := τ ((x₀, y₀), (vx₀, vy₀)); let vz := Real.sqrt (1 - vx₀ ^ 2 - vy₀ ^ 2)
    let fxp := fx (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀); let fyp := fy (x₀ + τ₀ * vx₀, y₀ + τ₀ * vy₀)
    let denom := vz - ε * (vx₀ * fxp + vy₀ * fyp)
    HasStrictFDerivAt τ
      ((((ε * fxp) / denom) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((ε * fyp) / denom) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
      (((ε * τ₀ * fxp + τ₀ * vx₀ / vz) / denom) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((ε * τ₀ * fyp + τ₀ * vy₀ / vz) / denom) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
      ((x₀, y₀), (vx₀, vy₀)) := by
  let τ₀ := τ ((x₀, y₀), (vx₀, vy₀))
  have hroot0 : transitEq3D f ε x₀ y₀ vx₀ vy₀ τ₀ = 0 := hroot.self_of_nhds
  rcases hasStrictFDerivAt_implicitTransitTime3D hv hf hroot0 hnondeg with
    ⟨τ_imp, hpt, hev_imp, hd_imp⟩
  rcases hasStrictFDerivAt_transitEq3D hv hf hnondeg with ⟨dG, hinv2, _⟩
  have heq_iff := dG.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv2
  have h1 : ∀ᶠ z in 𝓝 ((x₀, y₀), (vx₀, vy₀)), dG.implicitFunctionOfProdDomain hinv2 z = τ z := by
    filter_upwards [hroot, (continuousAt_id.prodMk hcont).eventually heq_iff] with z hz hiff
    exact hiff.mp (hz.trans hroot0.symm)
  have h2 : ∀ᶠ z in 𝓝 ((x₀, y₀), (vx₀, vy₀)),
      dG.implicitFunctionOfProdDomain hinv2 z = τ_imp z := by
    have hT : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z, τ_imp z))
        (𝓝 ((x₀, y₀), (vx₀, vy₀))) (𝓝 (((x₀, y₀), (vx₀, vy₀)), τ₀)) := by
      dsimp only [τ₀]; rw [← hpt]; exact continuousAt_id.prodMk hd_imp.continuousAt
    filter_upwards [hev_imp, hT.eventually heq_iff] with z hz hiff
    exact hiff.mp (hz.trans hroot0.symm)
  refine hd_imp.congr_of_eventuallyEq ?_
  filter_upwards [h1, h2] with z hz1 hz2; exact hz2.symm.trans hz1

/-- Reflected velocity `v_* = v₀ - 2 (ν · v₀) ν` at the corrugated 3D surface. -/
noncomputable def reflectedVel3D (fx fy : ℝ × ℝ → ℝ) (ε τ x y vx vy : ℝ) : Fin 3 → ℝ :=
  let v₀ : Fin 3 → ℝ := ![vx, vy, Real.sqrt (1 - vx ^ 2 - vy ^ 2)]
  let ν : Fin 3 → ℝ := normalVec3D fx fy ε (x + τ * vx) (y + τ * vy)
  v₀ - (2 * (ν ⬝ᵥ v₀)) • ν

theorem reflectedVel3D_def (fx fy : ℝ × ℝ → ℝ) (ε τ x y vx vy : ℝ) :
    reflectedVel3D fx fy ε τ x y vx vy =
      ![vx, vy, Real.sqrt (1 - vx ^ 2 - vy ^ 2)] -
        (2 * (normalVec3D fx fy ε (x + τ * vx) (y + τ * vy) ⬝ᵥ
          ![vx, vy, Real.sqrt (1 - vx ^ 2 - vy ^ 2)])) •
            normalVec3D fx fy ε (x + τ * vx) (y + τ * vy) := by rw [reflectedVel3D]

/-- Corrugated 3D waveguide reflection map given transit time `τ` (`eq14`). -/
noncomputable def corrugated3DMap (fx fy : ℝ × ℝ → ℝ) (ε τ : ℝ)
    (z : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let q := (z.1.1 + τ * z.2.1, z.1.2 + τ * z.2.2)
  let fxp := fx q; let fyp := fy q
  let vz := Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2)
  let denom := 1 + ε ^ 2 * (fxp ^ 2 + fyp ^ 2)
  let s := ε * fxp * z.2.1 + ε * fyp * z.2.2 - vz
  let vx₁ := z.2.1 - 2 * (ε * fxp) * s / denom
  let vy₁ := z.2.2 - 2 * (ε * fyp) * s / denom
  let vz₁ := Real.sqrt (1 - vx₁ ^ 2 - vy₁ ^ 2)
  ((z.1.1 + τ * (z.2.1 + vx₁ * (vz / vz₁)), z.1.2 + τ * (z.2.2 + vy₁ * (vz / vz₁))), (vx₁, vy₁))

theorem corrugated3DMap_def (fx fy : ℝ × ℝ → ℝ) (ε τ : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    corrugated3DMap fx fy ε τ z =
      let q := (z.1.1 + τ * z.2.1, z.1.2 + τ * z.2.2)
      let fxp := fx q; let fyp := fy q
      let vz := Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2)
      let denom := 1 + ε ^ 2 * (fxp ^ 2 + fyp ^ 2)
      let s := ε * fxp * z.2.1 + ε * fyp * z.2.2 - vz
      let vx₁ := z.2.1 - 2 * (ε * fxp) * s / denom
      let vy₁ := z.2.2 - 2 * (ε * fyp) * s / denom
      let vz₁ := Real.sqrt (1 - vx₁ ^ 2 - vy₁ ^ 2)
      ((z.1.1 + τ * (z.2.1 + vx₁ * (vz / vz₁)),
        z.1.2 + τ * (z.2.2 + vy₁ * (vz / vz₁))), (vx₁, vy₁)) := by rw [corrugated3DMap]

theorem corrugated3DMap_apply (fx fy : ℝ × ℝ → ℝ) (ε τ x y vx vy : ℝ) :
    corrugated3DMap fx fy ε τ ((x, y), (vx, vy)) =
      let q := (x + τ * vx, y + τ * vy)
      let fxp := fx q; let fyp := fy q
      let vz := Real.sqrt (1 - vx ^ 2 - vy ^ 2)
      let denom := 1 + ε ^ 2 * (fxp ^ 2 + fyp ^ 2)
      let s := ε * fxp * vx + ε * fyp * vy - vz
      let vx₁ := vx - 2 * (ε * fxp) * s / denom
      let vy₁ := vy - 2 * (ε * fyp) * s / denom
      let vz₁ := Real.sqrt (1 - vx₁ ^ 2 - vy₁ ^ 2)
      ((x + τ * (vx + vx₁ * (vz / vz₁)),
        y + τ * (vy + vy₁ * (vz / vz₁))), (vx₁, vy₁)) := by rw [corrugated3DMap_def]

/-- Outgoing horizontal velocity of `corrugated3DMap` matches `reflectedVel3D`. -/
theorem corrugated3DMap_vel_eq_reflectedVel3D (fx fy : ℝ × ℝ → ℝ) (ε τ x y vx vy : ℝ) :
    (corrugated3DMap fx fy ε τ ((x, y), (vx, vy))).2 =
      (reflectedVel3D fx fy ε τ x y vx vy 0, reflectedVel3D fx fy ε τ x y vx vy 1) := by
  have hp : 0 < 1 + ε ^ 2 * (fx (x + τ * vx, y + τ * vy) ^ 2 +
      fy (x + τ * vx, y + τ * vy) ^ 2) := by positivity
  simp only [corrugated3DMap_def, reflectedVel3D_def, normalVec3D_def, dotProduct,
    Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ext <;> simp only [] <;> field_simp [hp.ne'] <;>
    rw [Real.sq_sqrt (by positivity)] <;> ring

/-- Reflected 3D velocity `v_*` has unit norm whenever `v_x² + v_y² ≤ 1`. -/
theorem reflectedVel3D_dot_self {fx fy : ℝ × ℝ → ℝ} {ε τ x y vx vy : ℝ}
    (hv : vx ^ 2 + vy ^ 2 ≤ 1) :
    reflectedVel3D fx fy ε τ x y vx vy ⬝ᵥ reflectedVel3D fx fy ε τ x y vx vy = 1 := by
  let v₀ : Fin 3 → ℝ := ![vx, vy, Real.sqrt (1 - vx ^ 2 - vy ^ 2)]
  let ν : Fin 3 → ℝ := normalVec3D fx fy ε (x + τ * vx) (y + τ * vy)
  have hv₀ : v₀ ⬝ᵥ v₀ = 1 := by
    simp only [v₀, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [Real.mul_self_sqrt (by linarith)]; ring
  have hν : ν ⬝ᵥ ν = 1 := normalVec3D_dot_self fx fy ε (x + τ * vx) (y + τ * vy)
  have hdot : (v₀ - (2 * (ν ⬝ᵥ v₀)) • ν) ⬝ᵥ (v₀ - (2 * (ν ⬝ᵥ v₀)) • ν) =
      v₀ ⬝ᵥ v₀ - 4 * (ν ⬝ᵥ v₀) ^ 2 + 4 * (ν ⬝ᵥ v₀) ^ 2 * (ν ⬝ᵥ ν) := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [reflectedVel3D_def]
  change (v₀ - (2 * (ν ⬝ᵥ v₀)) • ν) ⬝ᵥ (v₀ - (2 * (ν ⬝ᵥ v₀)) • ν) = 1
  rw [hdot, hv₀, hν]; ring

theorem reflectedVel3D_sq_add_sq {fx fy : ℝ × ℝ → ℝ} {ε τ x y vx vy : ℝ}
    (hv : vx ^ 2 + vy ^ 2 ≤ 1) :
    (corrugated3DMap fx fy ε τ ((x, y), (vx, vy))).2.1 ^ 2 +
      (corrugated3DMap fx fy ε τ ((x, y), (vx, vy))).2.2 ^ 2 +
      reflectedVel3D fx fy ε τ x y vx vy 2 ^ 2 = 1 := by
  have hvel := corrugated3DMap_vel_eq_reflectedVel3D fx fy ε τ x y vx vy
  rw [congrArg Prod.fst hvel, congrArg Prod.snd hvel]
  simpa [dotProduct, Fin.sum_univ_three, pow_two] using
    (reflectedVel3D_dot_self (fx := fx) (fy := fy) (ε := ε) (τ := τ) (x := x) (y := y) hv)

theorem transitEq3D_add_two_pi_x {f : ℝ × ℝ → ℝ}
    (hf_per : ∀ a b : ℝ, f (a + 2 * Real.pi, b) = f (a, b)) (ε x y vx vy τ : ℝ) :
    transitEq3D f ε (x + 2 * Real.pi) y vx vy τ = transitEq3D f ε x y vx vy τ := by
  simp only [transitEq3D_def]
  rw [show x + 2 * Real.pi + τ * vx = (x + τ * vx) + 2 * Real.pi by ring, hf_per]

theorem transitEq3D_add_two_pi_y {f : ℝ × ℝ → ℝ}
    (hf_per : ∀ a b : ℝ, f (a, b + 2 * Real.pi) = f (a, b)) (ε x y vx vy τ : ℝ) :
    transitEq3D f ε x (y + 2 * Real.pi) vx vy τ = transitEq3D f ε x y vx vy τ := by
  simp only [transitEq3D_def]
  rw [show y + 2 * Real.pi + τ * vy = (y + τ * vy) + 2 * Real.pi by ring, hf_per]

/-- `2π`-periodicity of `corrugated3DMap` in `x`. -/
theorem corrugated3DMap_add_two_pi_x {fx fy : ℝ × ℝ → ℝ}
    (hfx_per : ∀ a b : ℝ, fx (a + 2 * Real.pi, b) = fx (a, b))
    (hfy_per : ∀ a b : ℝ, fy (a + 2 * Real.pi, b) = fy (a, b)) (ε τ x y vx vy : ℝ) :
    corrugated3DMap fx fy ε τ ((x + 2 * Real.pi, y), (vx, vy)) =
      (((corrugated3DMap fx fy ε τ ((x, y), (vx, vy))).1.1 + 2 * Real.pi,
        (corrugated3DMap fx fy ε τ ((x, y), (vx, vy))).1.2),
        (corrugated3DMap fx fy ε τ ((x, y), (vx, vy))).2) := by
  simp only [corrugated3DMap_def]
  rw [show x + 2 * Real.pi + τ * vx = (x + τ * vx) + 2 * Real.pi by ring, hfx_per, hfy_per]
  ext <;> simp; ring

/-- `2π`-periodicity of `corrugated3DMap` in `y`. -/
theorem corrugated3DMap_add_two_pi_y {fx fy : ℝ × ℝ → ℝ}
    (hfx_per : ∀ a b : ℝ, fx (a, b + 2 * Real.pi) = fx (a, b))
    (hfy_per : ∀ a b : ℝ, fy (a, b + 2 * Real.pi) = fy (a, b)) (ε τ x y vx vy : ℝ) :
    corrugated3DMap fx fy ε τ ((x, y + 2 * Real.pi), (vx, vy)) =
      (((corrugated3DMap fx fy ε τ ((x, y), (vx, vy))).1.1,
        (corrugated3DMap fx fy ε τ ((x, y), (vx, vy))).1.2 + 2 * Real.pi),
        (corrugated3DMap fx fy ε τ ((x, y), (vx, vy))).2) := by
  simp only [corrugated3DMap_def]
  rw [show y + 2 * Real.pi + τ * vy = (y + τ * vy) + 2 * Real.pi by ring, hfx_per, hfy_per]
  ext <;> simp; ring

/-- Velocity-flip involution `S((x, y), (v_x, v_y)) = ((x, y), (-v_x, -v_y))`. -/
def velFlip3D (z : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) := (z.1, (-z.2.1, -z.2.2))

theorem velFlip3D_def (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    velFlip3D z = (z.1, (-z.2.1, -z.2.2)) := by rw [velFlip3D]

@[simp] theorem velFlip3D_apply (x y vx vy : ℝ) :
    velFlip3D ((x, y), (vx, vy)) = ((x, y), (-vx, -vy)) := by rw [velFlip3D_def]

/-- Time-reversal symmetry of `corrugated3DMap` under `velFlip3D`. -/
theorem corrugated3DMap_time_reversal {f fx fy : ℝ × ℝ → ℝ} {ε τ x y vx vy : ℝ}
    (hv : vx ^ 2 + vy ^ 2 < 1) (hroot : transitEq3D f ε x y vx vy τ = 0)
    (hdown : reflectedVel3D fx fy ε τ x y vx vy 2 < 0) :
    let z₁ := corrugated3DMap fx fy ε τ ((x, y), (vx, vy))
    let τ' := τ * Real.sqrt (1 - vx ^ 2 - vy ^ 2) / Real.sqrt (1 - z₁.2.1 ^ 2 - z₁.2.2 ^ 2)
    transitEq3D f ε z₁.1.1 z₁.1.2 (-z₁.2.1) (-z₁.2.2) τ' = 0 ∧
      corrugated3DMap fx fy ε τ' (velFlip3D z₁) = velFlip3D ((x, y), (vx, vy)) := by
  dsimp only
  let v_star := reflectedVel3D fx fy ε τ x y vx vy
  have hsq_sum := reflectedVel3D_sq_add_sq (fx := fx) (fy := fy) (ε := ε) (τ := τ)
    (x := x) (y := y) hv.le
  set z₁ := corrugated3DMap fx fy ε τ ((x, y), (vx, vy))
  have hv₁_eq := corrugated3DMap_vel_eq_reflectedVel3D fx fy ε τ x y vx vy
  have hv₁_x : z₁.2.1 = v_star 0 := congrArg Prod.fst hv₁_eq
  have hv₁_y : z₁.2.2 = v_star 1 := congrArg Prod.snd hv₁_eq
  have hvz1 : Real.sqrt (1 - z₁.2.1 ^ 2 - z₁.2.2 ^ 2) = -v_star 2 := by
    rw [show 1 - z₁.2.1 ^ 2 - z₁.2.2 ^ 2 = v_star 2 ^ 2 by linarith,
      Real.sqrt_sq_eq_abs, abs_of_neg hdown]
  have hvz1_pos : 0 < Real.sqrt (1 - z₁.2.1 ^ 2 - z₁.2.2 ^ 2) := by linarith
  have hvz0_pos : 0 < Real.sqrt (1 - vx ^ 2 - vy ^ 2) := by
    rw [← unperturbed3DVelZ_def]; exact unperturbed3DVelZ_pos hv
  let τ' := τ * Real.sqrt (1 - vx ^ 2 - vy ^ 2) / Real.sqrt (1 - z₁.2.1 ^ 2 - z₁.2.2 ^ 2)
  have hx_hit : z₁.1.1 + τ' * (-z₁.2.1) = x + τ * vx := by
    change (x + τ * (vx + z₁.2.1 * (Real.sqrt (1 - vx ^ 2 - vy ^ 2) /
      Real.sqrt (1 - z₁.2.1 ^ 2 - z₁.2.2 ^ 2)))) + τ' * (-z₁.2.1) = x + τ * vx
    dsimp only [τ']; ring
  have hy_hit : z₁.1.2 + τ' * (-z₁.2.2) = y + τ * vy := by
    change (y + τ * (vy + z₁.2.2 * (Real.sqrt (1 - vx ^ 2 - vy ^ 2) /
      Real.sqrt (1 - z₁.2.1 ^ 2 - z₁.2.2 ^ 2)))) + τ' * (-z₁.2.2) = y + τ * vy
    dsimp only [τ']; ring
  have hroot' : transitEq3D f ε z₁.1.1 z₁.1.2 (-z₁.2.1) (-z₁.2.2) τ' = 0 := by
    simp only [transitEq3D_def, neg_sq, hx_hit, hy_hit]
    rw [show τ' * Real.sqrt (1 - z₁.2.1 ^ 2 - z₁.2.2 ^ 2) = τ * Real.sqrt (1 - vx ^ 2 - vy ^ 2) by
      dsimp only [τ']; field_simp [hvz1_pos.ne']]
    simpa [transitEq3D_def] using hroot
  refine ⟨hroot', ?_⟩
  let ν := normalVec3D fx fy ε (x + τ * vx) (y + τ * vy)
  have hν_sq : ν 0 * ν 0 + ν 1 * ν 1 + ν 2 * ν 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using
      normalVec3D_dot_self fx fy ε (x + τ * vx) (y + τ * vy)
  let v₀ : Fin 3 → ℝ := ![vx, vy, Real.sqrt (1 - vx ^ 2 - vy ^ 2)]
  let u₀ : Fin 3 → ℝ := ![-z₁.2.1, -z₁.2.2, Real.sqrt (1 - z₁.2.1 ^ 2 - z₁.2.2 ^ 2)]
  have hu₀_eq : u₀ = -v_star := by
    ext i; fin_cases i <;> [simp [u₀, hv₁_x]; simp [u₀, hv₁_y]; simp [u₀, hvz1]]
  have hrefl_invol : ∀ w : Fin 3 → ℝ,
      (w - (2 * (ν ⬝ᵥ w)) • ν) - (2 * (ν ⬝ᵥ (w - (2 * (ν ⬝ᵥ w)) • ν))) • ν = w := fun w ↦ by
    have hlin : ν ⬝ᵥ (w - (2 * (ν ⬝ᵥ w)) • ν) = -(ν ⬝ᵥ w) := by
      simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(2 * (ν 0 * w 0 + ν 1 * w 1 + ν 2 * w 2)) * hν_sq
    rw [hlin]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hv2_eq : (corrugated3DMap fx fy ε τ' (velFlip3D z₁)).2 = (-vx, -vy) := by
    rw [velFlip3D_def, corrugated3DMap_vel_eq_reflectedVel3D]
    have hvel_eq : reflectedVel3D fx fy ε τ' z₁.1.1 z₁.1.2 (-z₁.2.1) (-z₁.2.2) = -v₀ := by
      simp only [reflectedVel3D_def, neg_sq, hx_hit, hy_hit]
      change u₀ - (2 * (ν ⬝ᵥ u₀)) • ν = -v₀
      rw [hu₀_eq, show (-v_star) - (2 * (ν ⬝ᵥ (-v_star))) • ν =
        -(v_star - (2 * (ν ⬝ᵥ v_star)) • ν) by
        ext i; simp [dotProduct, Fin.sum_univ_three, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]; ring]
      exact congrArg Neg.neg (hrefl_invol v₀)
    ext <;> [simpa [v₀] using congrFun hvel_eq 0; simpa [v₀] using congrFun hvel_eq 1]
  ext
  · simp only [velFlip3D_def, corrugated3DMap_def]
    change z₁.1.1 + τ' * (-z₁.2.1 + (corrugated3DMap fx fy ε τ' (velFlip3D z₁)).2.1 *
        (Real.sqrt (1 - (-z₁.2.1) ^ 2 - (-z₁.2.2) ^ 2) /
          Real.sqrt (1 - (corrugated3DMap fx fy ε τ' (velFlip3D z₁)).2.1 ^ 2 -
            (corrugated3DMap fx fy ε τ' (velFlip3D z₁)).2.2 ^ 2))) = x
    rw [hv2_eq, neg_sq, neg_sq]
    change (x + τ * (vx + z₁.2.1 * (Real.sqrt (1 - vx ^ 2 - vy ^ 2) /
      Real.sqrt (1 - z₁.2.1 ^ 2 - z₁.2.2 ^ 2)))) + _ = x
    dsimp only [τ']; field_simp [hvz1_pos.ne', hvz0_pos.ne']; ring
  · simp only [velFlip3D_def, corrugated3DMap_def]
    change z₁.1.2 + τ' * (-z₁.2.2 + (corrugated3DMap fx fy ε τ' (velFlip3D z₁)).2.2 *
        (Real.sqrt (1 - (-z₁.2.1) ^ 2 - (-z₁.2.2) ^ 2) /
          Real.sqrt (1 - (corrugated3DMap fx fy ε τ' (velFlip3D z₁)).2.1 ^ 2 -
            (corrugated3DMap fx fy ε τ' (velFlip3D z₁)).2.2 ^ 2))) = y
    rw [hv2_eq, neg_sq, neg_sq]
    change (y + τ * (vy + z₁.2.2 * (Real.sqrt (1 - vx ^ 2 - vy ^ 2) /
      Real.sqrt (1 - z₁.2.1 ^ 2 - z₁.2.2 ^ 2)))) + _ = y
    dsimp only [τ']; field_simp [hvz1_pos.ne', hvz0_pos.ne']; ring
  · exact congrArg Prod.fst hv2_eq
  · exact congrArg Prod.snd hv2_eq

end CorrugatedMap3D

end

end Papers.arxiv_2101_04589
