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

public import Papers.arxiv_2101_04589.SymplecticIndicators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Two-Dimensional Waveguide Map and Generating-Function Symplecticity

Formalization of general generating-function symplecticity in `2d` phase space together with the
2D flat and corrugated waveguide maps, invariant measure, arc-length parameterization, Fermat
stationary reflection principle, implicit transit time, and time-reversal symmetry from Section 2
of Gradoni–Panichi–Turchetti (`arXiv:2101.04589v1`), proved under standard Lean axioms.

## Main Declarations

* `genFuncJacobian`, `generatingFunction_symplectic_form`,
  `generatingFunction_mem_symplecticGroup`: general `d`-dimensional proof that a smooth generating
  function produces a Jacobian in `Matrix.symplecticGroup l ℝ`.
* `unperturbed2DFreq`, `unperturbed2DHam`, `unperturbed2DMap`, `unperturbedAngle2DMap`:
  unperturbed waveguide map, Hamiltonian, separatrix blow-up, and `sin θ` invariant measure.
* `corrugatedCurve2D`, `arcLength2D`, `rayLen2D`, `fermatPath2D`: corrugated profile, arc length,
  Fermat variational functional, repaired `eq7` partial derivatives, reflection law, and envelope
  theorem (`eq8`).
* `transitEq2D`, `existsUnique_transitTime2D`, `existsUnique_transitTime2D_bisection`,
  `hasStrictFDerivAt_transitTime2D`, `corrugated2DMap`: implicit transit time existence/uniqueness,
  bisection bracket `[0.5 / √(1 - v²), 1.5 / √(1 - v²)]`, strict differentiability, `2π` cylinder
  periodicity, and velocity-flip time-reversal symmetry.

## Source Correspondence

`paper.tex`, Section 2 (`eq1`–`eq9`, lines 303–467), Section 5
bisection bracket (lines 867–875), Section 4.2 velocity-flip reversibility (lines 733–735), and
Appendix A (`eqA4`, lines 1425–1446).

## Formalization Notes

* In `eq7` (line 407), the paper writes `∂h(x₁, s)/∂s = v · τ = -cos ψ'`, dropping the minus
  sign on `v · τ`: the exact derivative is `-(v · τ) = -cos ψ'` (`hasDerivAt_rayLen2D_target_x`,
  witnessed by `eq7_paper_sign_counterexample`).
* In `eq7` (line 408), the paper writes `(x₁ - x) / h(x₀, s)` with `h(x₀, s)` in the denominator
  instead of `h(x₁, s)` (`hasDerivAt_rayLen2D_target_x1`, witnessed by
  `eq7_paper_denom_counterexample`).
-/

namespace Papers.arxiv_2101_04589

public section

open MeasureTheory Matrix Filter
open scoped InnerProductSpace Topology NNReal ENNReal

section GeneratingFunctionSymplecticity

/-- Standard coordinate basis vectors of `EuclideanSpace ℝ l × EuclideanSpace ℝ l` indexed by
`l ⊕ l`. -/
@[expose] noncomputable def genFuncBasisVec (l : Type*) [Fintype l] :
    l ⊕ l → EuclideanSpace ℝ l × EuclideanSpace ℝ l
  | Sum.inl i => (EuclideanSpace.basisFun l ℝ i, 0)
  | Sum.inr i => (0, EuclideanSpace.basisFun l ℝ i)

@[simp] theorem genFuncBasisVec_inl {l : Type*} [Fintype l] (i : l) :
    genFuncBasisVec l (Sum.inl i) = (EuclideanSpace.basisFun l ℝ i, 0) := rfl

@[simp] theorem genFuncBasisVec_inr {l : Type*} [Fintype l] (i : l) :
    genFuncBasisVec l (Sum.inr i) = (0, EuclideanSpace.basisFun l ℝ i) := rfl

/-- Flattened `l ⊕ l → ℝ` coordinate vector of a point in
`EuclideanSpace ℝ l × EuclideanSpace ℝ l`. -/
@[expose] def genFuncCoord {l : Type*} (z : EuclideanSpace ℝ l × EuclideanSpace ℝ l) :
    l ⊕ l → ℝ :=
  Sum.elim z.1 z.2

@[simp] theorem genFuncCoord_inl {l : Type*} (z : EuclideanSpace ℝ l × EuclideanSpace ℝ l)
    (i : l) : genFuncCoord z (Sum.inl i) = z.1 i := rfl

@[simp] theorem genFuncCoord_inr {l : Type*} (z : EuclideanSpace ℝ l × EuclideanSpace ℝ l)
    (i : l) : genFuncCoord z (Sum.inr i) = z.2 i := rfl

/-- Jacobian matrix in `Matrix (l ⊕ l) (l ⊕ l) ℝ` attached to differential components
`(dq₁, dp₁)` on `EuclideanSpace ℝ l × EuclideanSpace ℝ l`. -/
@[expose] noncomputable def genFuncJacobian {l : Type*} [Fintype l]
    (dq₁ dp₁ : (EuclideanSpace ℝ l × EuclideanSpace ℝ l) →L[ℝ] EuclideanSpace ℝ l) :
    Matrix (l ⊕ l) (l ⊕ l) ℝ :=
  fun a b ↦ genFuncCoord (dq₁ (genFuncBasisVec l b), dp₁ (genFuncBasisVec l b)) a

@[simp] theorem genFuncJacobian_apply {l : Type*} [Fintype l]
    (dq₁ dp₁ : (EuclideanSpace ℝ l × EuclideanSpace ℝ l) →L[ℝ] EuclideanSpace ℝ l)
    (a b : l ⊕ l) :
    genFuncJacobian dq₁ dp₁ a b =
      genFuncCoord (dq₁ (genFuncBasisVec l b), dp₁ (genFuncBasisVec l b)) a := rfl

private theorem genFuncCoord_dotProduct_J_mulVec {l : Type*} [Fintype l] [DecidableEq l]
    (u v : EuclideanSpace ℝ l × EuclideanSpace ℝ l) :
    genFuncCoord u ⬝ᵥ (Matrix.J l ℝ *ᵥ genFuncCoord v) = ⟪u.2, v.1⟫_ℝ - ⟪v.2, u.1⟫_ℝ := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, genFuncCoord_inl, genFuncCoord_inr]
  have h1 : ∀ i : l, (∑ b : l, Matrix.J l ℝ (Sum.inl i) (Sum.inl b) * v.1 b +
      ∑ b : l, Matrix.J l ℝ (Sum.inl i) (Sum.inr b) * v.2 b) = -v.2 i := fun i ↦ by
    simp [Matrix.J, Matrix.one_apply]
  have h2 : ∀ i : l, (∑ b : l, Matrix.J l ℝ (Sum.inr i) (Sum.inl b) * v.1 b +
      ∑ b : l, Matrix.J l ℝ (Sum.inr i) (Sum.inr b) * v.2 b) = v.1 i := fun i ↦ by
    simp [Matrix.J, Matrix.one_apply]
  simp_rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_neg,
    Finset.sum_neg_distrib]
  rw [sub_eq_neg_add]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem genFuncCoord_basisVec {l : Type*} [Fintype l] [DecidableEq l] (a : l ⊕ l) :
    genFuncCoord (genFuncBasisVec l a) = Pi.single a (1 : ℝ) := by
  ext r; cases a <;> cases r <;> simp [EuclideanSpace.basisFun_apply, Pi.single_apply, eq_comm]

/-- Coordinate-free symplectic invariance of a `C²` generating function: the canonical
symplectic form is preserved by the differential `(dq₁, dp₁)`. -/
theorem generatingFunction_symplectic_form {l : Type*} [Fintype l]
    {F : EuclideanSpace ℝ l → EuclideanSpace ℝ l → ℝ}
    {q₁ p₁ : EuclideanSpace ℝ l × EuclideanSpace ℝ l → EuclideanSpace ℝ l}
    {z₀ : EuclideanSpace ℝ l × EuclideanSpace ℝ l}
    {dq₁ dp₁ : (EuclideanSpace ℝ l × EuclideanSpace ℝ l) →L[ℝ] EuclideanSpace ℝ l}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (z₀.1, q₁ z₀))
    (hq₁ : HasFDerivAt q₁ dq₁ z₀) (hp₁ : HasFDerivAt p₁ dp₁ z₀)
    (hgen₀ : ∀ᶠ z in 𝓝 z₀, ∀ δ : EuclideanSpace ℝ l,
      -⟪z.2, δ⟫_ℝ = fderiv ℝ (Function.uncurry F) (z.1, q₁ z) (δ, 0))
    (hgen₁ : ∀ᶠ z in 𝓝 z₀, ∀ δ : EuclideanSpace ℝ l,
      ⟪p₁ z, δ⟫_ℝ = fderiv ℝ (Function.uncurry F) (z.1, q₁ z) (0, δ))
    (u v : EuclideanSpace ℝ l × EuclideanSpace ℝ l) :
    ⟪dp₁ u, dq₁ v⟫_ℝ - ⟪dp₁ v, dq₁ u⟫_ℝ = ⟪u.2, v.1⟫_ℝ - ⟪v.2, u.1⟫_ℝ := by
  let Fp := Function.uncurry F
  let φ : EuclideanSpace ℝ l × EuclideanSpace ℝ l →
      EuclideanSpace ℝ l × EuclideanSpace ℝ l := fun z ↦ (z.1, q₁ z)
  let dφ := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ l) (EuclideanSpace ℝ l)).prod dq₁
  have hφ : HasFDerivAt φ dφ z₀ := hasFDerivAt_fst.prodMk hq₁
  let H := fderiv ℝ (fderiv ℝ Fp) (φ z₀)
  have hsymm : ∀ a b, H a b = H b a := (hF.isSymmSndFDerivAt (by simp)).eq
  have hpair : ∀ a b : EuclideanSpace ℝ l × EuclideanSpace ℝ l,
      -⟪a.2, b.1⟫_ℝ + ⟪dp₁ a, dq₁ b⟫_ℝ = H (dφ a) (dφ b) := by
    intro a b
    have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ l × EuclideanSpace ℝ l ↦ -⟪z.2, b.1⟫_ℝ)
        (-((innerSL ℝ b.1).comp (ContinuousLinearMap.snd ℝ _ _))) z₀ := by
      have hl : (fun z : EuclideanSpace ℝ l × EuclideanSpace ℝ l ↦ -⟪z.2, b.1⟫_ℝ) =
          -((innerSL ℝ b.1).comp (ContinuousLinearMap.snd ℝ _ _)) := by
        ext z; simp [real_inner_comm]
      rw [hl]; exact ContinuousLinearMap.hasFDerivAt _
    have hf2a := hF.hasFDerivAt_fderiv_apply (𝕜 := ℝ) (by simp) (b.1, 0)
    have h1 := ((hf2a.comp z₀ hφ).congr_of_eventuallyEq
      (hgen₀.mono fun z hz ↦ hz b.1)).unique hd1
    have h1a : -⟪a.2, b.1⟫_ℝ = H (dφ a) (b.1, 0) := by
      simpa [real_inner_comm] using (DFunLike.congr_fun h1 a).symm
    have hd2 : HasFDerivAt (fun z ↦ ⟪p₁ z, dq₁ b⟫_ℝ) ((innerSL ℝ (dq₁ b)).comp dp₁) z₀ := by
      have hl : (fun z ↦ ⟪p₁ z, dq₁ b⟫_ℝ) = (innerSL ℝ (dq₁ b)) ∘ p₁ := by
        ext z; simp [real_inner_comm]
      rw [hl]; exact (ContinuousLinearMap.hasFDerivAt _).comp z₀ hp₁
    have hf2b := hF.hasFDerivAt_fderiv_apply (𝕜 := ℝ) (by simp) (0, dq₁ b)
    have h2 := ((hf2b.comp z₀ hφ).congr_of_eventuallyEq
      (hgen₁.mono fun z hz ↦ hz (dq₁ b))).unique hd2
    have h2a : ⟪dp₁ a, dq₁ b⟫_ℝ = H (dφ a) (0, dq₁ b) := by
      simpa [real_inner_comm] using (DFunLike.congr_fun h2 a).symm
    rw [h1a, h2a, ← map_add (H (dφ a))]
    simp [dφ]
  have huv := hpair u v; have hvu := hpair v u
  rw [hsymm (dφ u) (dφ v)] at huv; linarith

/-- A `C²` generating function yields a Jacobian matrix in `Matrix.symplecticGroup l ℝ`. -/
theorem generatingFunction_mem_symplecticGroup {l : Type*} [Fintype l] [DecidableEq l]
    {F : EuclideanSpace ℝ l → EuclideanSpace ℝ l → ℝ}
    {q₁ p₁ : EuclideanSpace ℝ l × EuclideanSpace ℝ l → EuclideanSpace ℝ l}
    {z₀ : EuclideanSpace ℝ l × EuclideanSpace ℝ l}
    {dq₁ dp₁ : (EuclideanSpace ℝ l × EuclideanSpace ℝ l) →L[ℝ] EuclideanSpace ℝ l}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (z₀.1, q₁ z₀))
    (hq₁ : HasFDerivAt q₁ dq₁ z₀) (hp₁ : HasFDerivAt p₁ dp₁ z₀)
    (hgen₀ : ∀ᶠ z in 𝓝 z₀, ∀ δ : EuclideanSpace ℝ l,
      -⟪z.2, δ⟫_ℝ = fderiv ℝ (Function.uncurry F) (z.1, q₁ z) (δ, 0))
    (hgen₁ : ∀ᶠ z in 𝓝 z₀, ∀ δ : EuclideanSpace ℝ l,
      ⟪p₁ z, δ⟫_ℝ = fderiv ℝ (Function.uncurry F) (z.1, q₁ z) (0, δ)) :
    genFuncJacobian dq₁ dp₁ ∈ Matrix.symplecticGroup l ℝ := by
  rw [SymplecticGroup.mem_iff']
  let A := genFuncJacobian dq₁ dp₁
  ext a b
  have hcol : ∀ c : l ⊕ l, (fun r ↦ A r c) =
      genFuncCoord (dq₁ (genFuncBasisVec l c), dp₁ (genFuncBasisVec l c)) := fun _ ↦ rfl
  have hEntry : (Aᵀ * Matrix.J l ℝ * A) a b =
      genFuncCoord (dq₁ (genFuncBasisVec l a), dp₁ (genFuncBasisVec l a)) ⬝ᵥ
        (Matrix.J l ℝ *ᵥ
          genFuncCoord (dq₁ (genFuncBasisVec l b), dp₁ (genFuncBasisVec l b))) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum, ← hcol a, ← hcol b, mul_assoc]
  rw [hEntry, genFuncCoord_dotProduct_J_mulVec,
    generatingFunction_symplectic_form hF hq₁ hp₁ hgen₀ hgen₁,
    ← genFuncCoord_dotProduct_J_mulVec, genFuncCoord_basisVec, genFuncCoord_basisVec]
  cases a <;> cases b <;> simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- Wrapper for `generatingFunction_mem_symplecticGroup` assuming `HasFDerivAt` of `F` in a
neighborhood of `z₀`. -/
theorem generatingFunction_mem_symplecticGroup_of_hasFDerivAt
    {l : Type*} [Fintype l] [DecidableEq l]
    {F : EuclideanSpace ℝ l → EuclideanSpace ℝ l → ℝ}
    {q₁ p₁ : EuclideanSpace ℝ l × EuclideanSpace ℝ l → EuclideanSpace ℝ l}
    {z₀ : EuclideanSpace ℝ l × EuclideanSpace ℝ l}
    {dq₁ dp₁ : (EuclideanSpace ℝ l × EuclideanSpace ℝ l) →L[ℝ] EuclideanSpace ℝ l}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (z₀.1, q₁ z₀))
    (hq₁ : HasFDerivAt q₁ dq₁ z₀) (hp₁ : HasFDerivAt p₁ dp₁ z₀)
    (hgen : ∀ᶠ z in 𝓝 z₀, HasFDerivAt (Function.uncurry F)
      (-((innerSL ℝ z.2).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ l) (EuclideanSpace ℝ l))) +
        (innerSL ℝ (p₁ z)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ l) (EuclideanSpace ℝ l)))
      (z.1, q₁ z)) :
    genFuncJacobian dq₁ dp₁ ∈ Matrix.symplecticGroup l ℝ :=
  generatingFunction_mem_symplecticGroup hF hq₁ hp₁
    (hgen.mono fun _ hz δ ↦ by rw [hz.fderiv]; simp)
    (hgen.mono fun _ hz δ ↦ by rw [hz.fderiv]; simp)

end GeneratingFunctionSymplecticity

section UnperturbedWaveguide2D

-- Unperturbed 2D waveguide `eq1`, `eq2`, `eqA4` (L304–336, L1425–1446).

/-- Frequency shift `2 v / √(1 - v²)` of the unperturbed 2D waveguide. -/
@[expose] noncomputable def unperturbed2DFreq (v : ℝ) : ℝ := 2 * v / Real.sqrt (1 - v ^ 2)

/-- Interpolating Hamiltonian `-2 √(1 - v²)` of the unperturbed 2D waveguide. -/
@[expose] noncomputable def unperturbed2DHam (v : ℝ) : ℝ := -2 * Real.sqrt (1 - v ^ 2)

private lemma one_sub_sq_pos_of_abs_lt_one {v : ℝ} (hv : |v| < 1) : 0 < 1 - v ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one v).mpr hv)

private lemma hasDerivAt_one_sub_sq (v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * v) v :=
  ((hasDerivAt_pow 2 v).const_sub (1 : ℝ)).congr_deriv (by ring)

private lemma rpow_neg_three_halves {y : ℝ} (hy : 0 < y) :
    y ^ (-(3 / 2 : ℝ)) = (y * Real.sqrt y)⁻¹ := by
  rw [Real.rpow_neg hy.le, show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
    Real.rpow_add hy, Real.rpow_one, Real.sqrt_eq_rpow]

/-- Derivative of the interpolating Hamiltonian equals the frequency: `H'(v) = Ω(v)`. -/
theorem hasDerivAt_unperturbed2DHam {v : ℝ} (hv : |v| < 1) :
    HasDerivAt unperturbed2DHam (unperturbed2DFreq v) v := by
  have hpos := one_sub_sq_pos_of_abs_lt_one hv
  refine (((hasDerivAt_one_sub_sq v).sqrt hpos.ne').const_mul (-2)).congr_deriv ?_
  have hsne : Real.sqrt (1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [unperturbed2DFreq]; field_simp

/-- Derivative of the unperturbed 2D waveguide frequency `Ω'(v) = 2 (1 - v²)^(-3/2)`. -/
theorem hasDerivAt_unperturbed2DFreq {v : ℝ} (hv : |v| < 1) :
    HasDerivAt unperturbed2DFreq (2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ))) v := by
  have hpos := one_sub_sq_pos_of_abs_lt_one hv
  have hspos := Real.sqrt_pos.mpr hpos
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 v :=
    ((hasDerivAt_id' v).const_mul (2 : ℝ)).congr_deriv (by ring)
  refine (hnum.div ((hasDerivAt_one_sub_sq v).sqrt hpos.ne') hspos.ne').congr_deriv ?_
  rw [rpow_neg_three_halves hpos]
  have hsq : Real.sqrt (1 - v ^ 2) * Real.sqrt (1 - v ^ 2) = 1 - v ^ 2 :=
    Real.mul_self_sqrt hpos.le
  field_simp [hspos.ne', hpos.ne']; nlinarith [hsq]

private lemma tendsto_abs_freq_nhds (b : ℝ) (hb : |b| = 1)
    {s : Set ℝ} (hs : ∀ᶠ v in 𝓝[s] b, v ∈ Set.Ioo (-1) 1) :
    Tendsto (fun v : ℝ ↦ |unperturbed2DFreq v|) (𝓝[s] b) atTop := by
  have hnum : Tendsto (fun v : ℝ ↦ |2 * v|) (𝓝[s] b) (𝓝 2) := by
    have hb2 : |2 * b| = 2 := by rw [abs_mul, abs_of_pos (by norm_num), hb, mul_one]
    have hc : Continuous (fun v : ℝ ↦ |2 * v|) := (continuous_const.mul continuous_id).abs
    simpa [hb2] using (hc.tendsto b).mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun v : ℝ ↦ (Real.sqrt (1 - v ^ 2))⁻¹) (𝓝[s] b) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have h0 : Real.sqrt (1 - b ^ 2) = 0 := by rw [← sq_abs b, hb]; norm_num
      have hc : Continuous (fun v : ℝ ↦ Real.sqrt (1 - v ^ 2)) :=
        (continuous_const.sub (continuous_id.pow 2)).sqrt
      simpa [h0] using (hc.tendsto b).mono_left nhdsWithin_le_nhds
    · filter_upwards [hs] with v hv
      exact Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one (abs_lt.mpr hv))
  refine (hnum.pos_mul_atTop (by norm_num) hinv).congr' (Eventually.of_forall fun v ↦ ?_)
  simp [unperturbed2DFreq, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]

private lemma tendsto_deriv_freq_nhds (b : ℝ) (hb : |b| = 1)
    {s : Set ℝ} (hs : ∀ᶠ v in 𝓝[s] b, v ∈ Set.Ioo (-1) 1) :
    Tendsto (fun v : ℝ ↦ 2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ))) (𝓝[s] b) atTop := by
  have hden : Tendsto (fun v : ℝ ↦ (1 - v ^ 2) * Real.sqrt (1 - v ^ 2)) (𝓝[s] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : (1 - b ^ 2) * Real.sqrt (1 - b ^ 2) = 0 := by rw [← sq_abs b, hb]; norm_num
      have hc : Continuous (fun v : ℝ ↦ (1 - v ^ 2) * Real.sqrt (1 - v ^ 2)) :=
        (continuous_const.sub (continuous_id.pow 2)).mul
          ((continuous_const.sub (continuous_id.pow 2)).sqrt)
      simpa [h0] using (hc.tendsto b).mono_left nhdsWithin_le_nhds
    · filter_upwards [hs] with v hv
      have hp := one_sub_sq_pos_of_abs_lt_one (abs_lt.mpr hv)
      exact mul_pos hp (Real.sqrt_pos.mpr hp)
  refine ((tendsto_inv_nhdsGT_zero.comp hden).const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr'
    ?_
  filter_upwards [hs] with v hv
  rw [rpow_neg_three_halves (one_sub_sq_pos_of_abs_lt_one (abs_lt.mpr hv))]; rfl

/-- The frequency magnitude `|Ω(v)|` diverges to `+∞` as `v → 1⁻`. -/
theorem tendsto_abs_unperturbed2DFreq_nhdsLT_one :
    Tendsto (fun v : ℝ ↦ |unperturbed2DFreq v|) (𝓝[<] 1) atTop :=
  tendsto_abs_freq_nhds 1 (by norm_num) (Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num))

/-- The frequency magnitude `|Ω(v)|` diverges to `+∞` as `v → (-1)⁺`. -/
theorem tendsto_abs_unperturbed2DFreq_nhdsGT_neg_one :
    Tendsto (fun v : ℝ ↦ |unperturbed2DFreq v|) (𝓝[>] (-1)) atTop :=
  tendsto_abs_freq_nhds (-1) (by norm_num) (Ioo_mem_nhdsGT (show (-1 : ℝ) < 1 by norm_num))

/-- The frequency derivative `Ω'(v)` diverges to `+∞` as `v → 1⁻`. -/
theorem tendsto_deriv_unperturbed2DFreq_nhdsLT_one :
    Tendsto (fun v : ℝ ↦ 2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ))) (𝓝[<] 1) atTop :=
  tendsto_deriv_freq_nhds 1 (by norm_num) (Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num))

/-- The frequency derivative `Ω'(v)` diverges to `+∞` as `v → (-1)⁺`. -/
theorem tendsto_deriv_unperturbed2DFreq_nhdsGT_neg_one :
    Tendsto (fun v : ℝ ↦ 2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ))) (𝓝[>] (-1)) atTop :=
  tendsto_deriv_freq_nhds (-1) (by norm_num) (Ioo_mem_nhdsGT (show (-1 : ℝ) < 1 by norm_num))

/-- Phase-space map `(x, v) ↦ (x + 2 v / √(1 - v²), v)` of the unperturbed 2D waveguide. -/
@[expose] noncomputable def unperturbed2DMap (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + unperturbed2DFreq z.2, z.2)

@[simp] theorem unperturbed2DMap_apply (x v : ℝ) :
    unperturbed2DMap (x, v) = (x + unperturbed2DFreq v, v) := rfl

/-- Exact `n`-step iterate of the unperturbed 2D waveguide map. -/
theorem unperturbed2DMap_iterate (n : ℕ) (x v : ℝ) :
    unperturbed2DMap^[n] (x, v) = (x + (n : ℝ) * unperturbed2DFreq v, v) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, unperturbed2DMap_apply]; ext <;> simp; ring

/-- Exact `2 × 2` Jacobian matrix of the unperturbed 2D waveguide map. -/
@[expose] noncomputable def unperturbed2DJacobian (v : ℝ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (Matrix.of fun _ _ ↦ 2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ)))
    (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Fréchet derivative of the unperturbed 2D waveguide map for `|v| < 1`. -/
theorem hasFDerivAt_unperturbed2DMap {x v : ℝ} (hv : |v| < 1) :
    HasFDerivAt unperturbed2DMap
      (((ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ))) • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, v) := by
  have hfreq : HasFDerivAt (unperturbed2DFreq ∘ Prod.snd)
      ((2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, v) :=
    (hasDerivAt_unperturbed2DFreq hv).comp_hasFDerivAt (x, v) hasFDerivAt_snd
  exact (hasFDerivAt_fst.add hfreq).prodMk hasFDerivAt_snd

/-- Entrywise identification of `unperturbed2DJacobian` with the Fréchet derivative matrix of the
unperturbed 2D waveguide map (`eqA4`). -/
theorem unperturbed2DJacobian_eq_fderiv_matrix (v : ℝ) :
    let df := ((ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (2 * (1 - v ^ 2) ^ (-(3 / 2 : ℝ))) • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
    unperturbed2DJacobian v =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (df (1, 0)).1) (Matrix.of fun _ _ ↦ (df (0, 1)).1)
        (Matrix.of fun _ _ ↦ (df (1, 0)).2) (Matrix.of fun _ _ ↦ (df (0, 1)).2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unperturbed2DJacobian]

/-- The Jacobian matrix of the unperturbed 2D waveguide map belongs to `Matrix.symplecticGroup`. -/
theorem unperturbed2DJacobian_mem_symplecticGroup (v : ℝ) :
    unperturbed2DJacobian v ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
  refine SymplecticGroup.fromBlocks_upper_mem ?_
  ext i j; fin_cases i; fin_cases j; rfl

/-- Angle-coordinate form `(x, θ) ↦ (x + 2 cot θ, θ)` of the unperturbed 2D waveguide map. -/
@[expose] noncomputable def unperturbedAngle2DMap (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + 2 * Real.cot z.2, z.2)

@[simp] theorem unperturbedAngle2DMap_apply (x θ : ℝ) :
    unperturbedAngle2DMap (x, θ) = (x + 2 * Real.cot θ, θ) := rfl

/-- Coordinate map `(x, θ) ↦ (x, cos θ)` from angle coordinates to `(x, v_x)`. -/
@[expose] noncomputable def angleToVel2D (z : ℝ × ℝ) : ℝ × ℝ := (z.1, Real.cos z.2)

@[simp] theorem angleToVel2D_apply (x θ : ℝ) : angleToVel2D (x, θ) = (x, Real.cos θ) := rfl

/-- Conjugacy between the angle-coordinate and horizontal-velocity unperturbed 2D maps on
`ℝ × (0, π)`. -/
theorem unperturbed2DMap_angleToVel2D {x θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    unperturbed2DMap (angleToVel2D (x, θ)) = angleToVel2D (unperturbedAngle2DMap (x, θ)) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq hsin.le]
  simp only [unperturbed2DMap_apply, angleToVel2D_apply, unperturbedAngle2DMap_apply,
    unperturbed2DFreq, hsq, Real.cot_eq_cos_div_sin]
  ext <;> simp; ring

/-- Canonical invariant measure `sin θ dθ dx` on `ℝ × (0, π)` (embedded in `ℝ × ℝ`). -/
@[expose] noncomputable def unperturbedAngle2DMeasure : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod
    ((volume.restrict (Set.Ioo 0 Real.pi)).withDensity (fun θ ↦ ENNReal.ofReal (Real.sin θ)))

private theorem measurePreserving_shear_add {φ : ℝ → ℝ} (hφ : Measurable φ)
    (ν : Measure ℝ) [SFinite ν] :
    MeasurePreserving (fun z : ℝ × ℝ ↦ (z.1 + φ z.2, z.2))
      ((volume : Measure ℝ).prod ν) ((volume : Measure ℝ).prod ν) := by
  have hm : Measurable (fun z : ℝ × ℝ ↦ (z.1 + φ z.2, z.2)) :=
    (measurable_fst.add (hφ.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (fun x ↦ (x, y)) ⁻¹' ((fun z : ℝ × ℝ ↦ (z.1 + φ z.2, z.2)) ⁻¹' s) =
      (· + φ y) ⁻¹' ((fun x ↦ (x, y)) ⁻¹' s) := rfl
  rw [hpre, measure_preimage_add_right volume (φ y)]

/-- The unperturbed 2D waveguide map preserves Lebesgue measure on `ℝ × (-1, 1)`. -/
theorem measurePreserving_unperturbed2DMap :
    MeasurePreserving unperturbed2DMap
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo (-1) 1)))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo (-1) 1))) :=
  measurePreserving_shear_add (by unfold unperturbed2DFreq; fun_prop) _

private theorem isFiniteMeasure_sin_density :
    IsFiniteMeasure ((volume.restrict (Set.Ioo 0 Real.pi)).withDensity
      (fun θ ↦ ENNReal.ofReal (Real.sin θ))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  calc
    ∫⁻ θ, ENNReal.ofReal (Real.sin θ) ∂(volume.restrict (Set.Ioo 0 Real.pi))
        ≤ ∫⁻ _θ, (1 : ℝ≥0∞) ∂(volume.restrict (Set.Ioo 0 Real.pi)) :=
          lintegral_mono fun θ ↦ ENNReal.ofReal_le_one.mpr (Real.sin_le_one θ)
    _ = volume (Set.Ioo (0 : ℝ) Real.pi) := by simp
    _ < ⊤ := by simp [Real.volume_Ioo]

/-- The change of variables `(x, θ) ↦ (x, cos θ)` pushes `sin θ dθ dx` forward to Lebesgue
measure on `ℝ × (-1, 1)`. -/
theorem measurePreserving_angleToVel2D :
    MeasurePreserving angleToVel2D unperturbedAngle2DMeasure
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo (-1) 1))) := by
  have _ := isFiniteMeasure_sin_density
  have hcos : MeasurePreserving Real.cos
      ((volume.restrict (Set.Ioo 0 Real.pi)).withDensity (fun θ ↦ ENNReal.ofReal (Real.sin θ)))
      (volume.restrict (Set.Ioo (-1) 1)) := by
    refine ⟨Real.measurable_cos, ?_⟩
    ext s hs
    rw [Measure.map_apply Real.measurable_cos hs, withDensity_apply _ (Real.measurable_cos hs),
      Measure.restrict_apply hs]
    have himg : Real.cos '' Set.Ioo 0 Real.pi = Set.Ioo (-1) 1 :=
      Set.Subset.antisymm Real.mapsTo_cos_Ioo.image_subset fun v hv ↦
        ⟨Real.arccos v, ⟨Real.arccos_pos.mpr hv.2, Real.arccos_lt_pi.mpr hv.1⟩,
          Real.cos_arccos hv.1.le hv.2.le⟩
    have hl := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
      measurableSet_Ioo (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.strictAntiOn_cos.antitoneOn.mono Set.Ioo_subset_Icc_self)
      (s.indicator (1 : ℝ → ℝ≥0∞))
    calc
      ∫⁻ a in Real.cos ⁻¹' s, ENNReal.ofReal (Real.sin a) ∂volume.restrict (Set.Ioo 0 Real.pi)
          = ∫⁻ θ in Set.Ioo 0 Real.pi,
              ENNReal.ofReal (-(-Real.sin θ)) * (s.indicator 1) (Real.cos θ) := by
            rw [← lintegral_indicator (Real.measurable_cos hs)]
            refine lintegral_congr fun θ ↦ ?_
            by_cases h2 : Real.cos θ ∈ s <;> simp [h2]
      _ = ∫⁻ v in Set.Ioo (-1) 1, s.indicator (1 : ℝ → ℝ≥0∞) v := by rw [← himg, ← hl]
      _ = volume (s ∩ Set.Ioo (-1) 1) := by
          rw [lintegral_indicator hs]; simp [Measure.restrict_apply hs]
  exact (MeasurePreserving.id volume).prod hcos

/-- The angle-coordinate unperturbed 2D map preserves `sin θ dθ dx` on `ℝ × (0, π)`. -/
theorem measurePreserving_unperturbedAngle2DMap :
    MeasurePreserving unperturbedAngle2DMap
      unperturbedAngle2DMeasure unperturbedAngle2DMeasure := by
  have _ := isFiniteMeasure_sin_density
  have hm : Measurable (fun θ : ℝ ↦ 2 * Real.cot θ) := by
    have hcot : (fun θ : ℝ ↦ 2 * Real.cot θ) = fun θ ↦ 2 * (Real.cos θ / Real.sin θ) := by
      ext θ; rw [Real.cot_eq_cos_div_sin]
    rw [hcot]; fun_prop
  exact measurePreserving_shear_add hm _

/-- Change-of-variables integral identity for the `sin θ dθ dx` invariant measure under the
angle-coordinate unperturbed 2D waveguide map. -/
theorem integral_unperturbedAngle2DMap_sin (g : ℝ × ℝ → ℝ)
    (hg : Integrable g unperturbedAngle2DMeasure) :
    ∫ z, g (unperturbedAngle2DMap z) ∂unperturbedAngle2DMeasure =
      ∫ z, g z ∂unperturbedAngle2DMeasure := by
  have hmp := measurePreserving_unperturbedAngle2DMap
  have hmeas : AEStronglyMeasurable g
      (Measure.map unperturbedAngle2DMap unperturbedAngle2DMeasure) := by
    rw [hmp.map_eq]; exact hg.aestronglyMeasurable
  rw [← integral_map hmp.measurable.aemeasurable hmeas, hmp.map_eq]

/-- Weighted Lebesgue integral form of `sin θ dθ dx` preservation over `ℝ × (0, π)`. -/
theorem setIntegral_unperturbedAngle2DMap_sin (g : ℝ × ℝ → ℝ)
    (hg : IntegrableOn (fun z ↦ Real.sin z.2 * g z) (Set.univ ×ˢ Set.Ioo 0 Real.pi)) :
    ∫ z in Set.univ ×ˢ Set.Ioo 0 Real.pi, Real.sin z.2 * g (unperturbedAngle2DMap z) =
      ∫ z in Set.univ ×ˢ Set.Ioo 0 Real.pi, Real.sin z.2 * g z := by
  let μ₀ : Measure (ℝ × ℝ) :=
    (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ Set.Ioo 0 Real.pi)
  let w : ℝ × ℝ → ℝ≥0 := fun z ↦ Real.toNNReal (Real.sin z.2)
  have hw_meas : Measurable w := by fun_prop
  have hμ_eq : unperturbedAngle2DMeasure = μ₀.withDensity (fun z ↦ (w z : ℝ≥0∞)) := by
    rw [unperturbedAngle2DMeasure, MeasureTheory.prod_withDensity_right (by fun_prop)]
    nth_rw 1 [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    rfl
  have hae : ∀ᵐ z ∂μ₀, (w z : ℝ) = Real.sin z.2 := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with z hz
    simp [w, (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).le]
  have hg_int : Integrable g unperturbedAngle2DMeasure := by
    rw [hμ_eq, integrable_withDensity_iff_integrable_coe_smul hw_meas]
    exact hg.congr_fun_ae (hae.mono fun z hz ↦ by simp [hz, smul_eq_mul])
  have hcomp := integral_unperturbedAngle2DMap_sin g hg_int
  have hw_eq : ∀ h : ℝ × ℝ → ℝ, ∫ z, h z ∂unperturbedAngle2DMeasure =
      ∫ z in Set.univ ×ˢ Set.Ioo 0 Real.pi, Real.sin z.2 * h z := fun h ↦ by
    rw [hμ_eq, integral_withDensity_eq_integral_smul hw_meas]
    exact integral_congr_ae (hae.mono fun z hz ↦ by simp [NNReal.smul_def, hz])
  rw [hw_eq (fun z ↦ g (unperturbedAngle2DMap z)), hw_eq g] at hcomp
  exact hcomp

end UnperturbedWaveguide2D

section CorrugatedFermat2D

-- Corrugated boundary `eq3`, arc length `eq4`, Fermat length `eq5`, vectors `eq6`,
-- derivatives `eq7` (with repairs and counterexamples), and `eq8` (L337–428).

/-- Corrugated upper waveguide boundary `z(x) = 1 + ε f(x)`. -/
@[expose] def corrugatedCurve2D (f : ℝ → ℝ) (ε x : ℝ) : ℝ := 1 + ε * f x

/-- Arc length `s(x) = ∫₀ˣ √(1 + ε² f'(t)²) dt` along the corrugated curve. -/
@[expose] noncomputable def arcLength2D (f : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.sqrt (1 + ε ^ 2 * deriv f t ^ 2)

/-- Derivative of the arc length along a `C¹` corrugated boundary. -/
theorem hasDerivAt_arcLength2D {f : ℝ → ℝ} (hf : Continuous (deriv f)) (ε x : ℝ) :
    HasDerivAt (arcLength2D f ε) (Real.sqrt (1 + ε ^ 2 * deriv f x ^ 2)) x :=
  ((Continuous.sqrt (by fun_prop) :
    Continuous (fun t ↦ Real.sqrt (1 + ε ^ 2 * deriv f t ^ 2))).integral_hasStrictDerivAt 0
      x).hasDerivAt

/-- The arc-length parameterization is strictly monotone increasing. -/
theorem strictMono_arcLength2D {f : ℝ → ℝ} (hf : Continuous (deriv f)) (ε : ℝ) :
    StrictMono (arcLength2D f ε) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_arcLength2D hf ε x).deriv]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Euclidean distance from `(a, 0)` on the flat bottom wall to `(x, 1 + ε f(x))` on the
corrugated upper wall. -/
@[expose] noncomputable def rayLen2D (f : ℝ → ℝ) (ε a x : ℝ) : ℝ :=
  Real.sqrt ((x - a) ^ 2 + (1 + ε * f x) ^ 2)

/-- Total Fermat optical path length `h(x₀, x) + h(x₁, x)` from `(x₀, 0)` to `(x, 1 + ε f(x))`
and back to `(x₁, 0)`. -/
@[expose] noncomputable def fermatPath2D (f : ℝ → ℝ) (ε x₀ x₁ x : ℝ) : ℝ :=
  rayLen2D f ε x₀ x + rayLen2D f ε x₁ x

/-- Incoming unit velocity vector `v₀` from `(x₀, 0)` to `(x, 1 + ε f(x))`. -/
@[expose] noncomputable def incomingVel2D (f : ℝ → ℝ) (ε x₀ x : ℝ) : Fin 2 → ℝ :=
  (rayLen2D f ε x₀ x)⁻¹ • ![x - x₀, 1 + ε * f x]

/-- Outgoing unit velocity vector `v` from `(x, 1 + ε f(x))` to `(x₁, 0)`. -/
@[expose] noncomputable def outgoingVel2D (f : ℝ → ℝ) (ε x₁ x : ℝ) : Fin 2 → ℝ :=
  (rayLen2D f ε x₁ x)⁻¹ • ![x₁ - x, -(1 + ε * f x)]

/-- Unit tangent vector `τ` to the corrugated boundary at `x`. -/
@[expose] noncomputable def tangentVec2D (f' : ℝ → ℝ) (ε x : ℝ) : Fin 2 → ℝ :=
  (Real.sqrt (1 + ε ^ 2 * f' x ^ 2))⁻¹ • ![1, ε * f' x]

/-- Inward unit normal vector `ν` to the corrugated boundary at `x`. -/
@[expose] noncomputable def normalVec2D (f' : ℝ → ℝ) (ε x : ℝ) : Fin 2 → ℝ :=
  (Real.sqrt (1 + ε ^ 2 * f' x ^ 2))⁻¹ • ![ε * f' x, -1]

theorem rayLen2D_pos {f : ℝ → ℝ} {ε a x : ℝ} (hz : 0 < 1 + ε * f x) :
    0 < rayLen2D f ε a x :=
  Real.sqrt_pos.mpr (by positivity)

private lemma fin2_inv_sqrt_dot_self (a b c : ℝ) (hp : 0 < a ^ 2 + b ^ 2)
    (hc : c ^ 2 = a ^ 2 + b ^ 2) : (c⁻¹ • ![a, b]) ⬝ᵥ (c⁻¹ • ![a, b]) = 1 := by
  have hcne : c ≠ 0 := fun h ↦ by subst h; linarith
  simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hcne]; linarith

theorem incomingVel2D_dot_self {f : ℝ → ℝ} {ε x₀ x : ℝ} (hz : 0 < 1 + ε * f x) :
    incomingVel2D f ε x₀ x ⬝ᵥ incomingVel2D f ε x₀ x = 1 :=
  fin2_inv_sqrt_dot_self _ _ _ (by positivity) (Real.sq_sqrt (by positivity))

theorem outgoingVel2D_dot_self {f : ℝ → ℝ} {ε x₁ x : ℝ} (hz : 0 < 1 + ε * f x) :
    outgoingVel2D f ε x₁ x ⬝ᵥ outgoingVel2D f ε x₁ x = 1 :=
  fin2_inv_sqrt_dot_self _ _ _ (by rw [neg_sq]; positivity)
    (by rw [rayLen2D, Real.sq_sqrt (by positivity)]; ring)

theorem tangentVec2D_dot_self (f' : ℝ → ℝ) (ε x : ℝ) :
    tangentVec2D f' ε x ⬝ᵥ tangentVec2D f' ε x = 1 :=
  fin2_inv_sqrt_dot_self _ _ _ (by positivity) (by rw [Real.sq_sqrt (by positivity)]; ring)

theorem normalVec2D_dot_self (f' : ℝ → ℝ) (ε x : ℝ) :
    normalVec2D f' ε x ⬝ᵥ normalVec2D f' ε x = 1 :=
  fin2_inv_sqrt_dot_self _ _ _ (by positivity) (by rw [Real.sq_sqrt (by positivity)]; ring)

theorem tangentVec2D_dot_normalVec2D (f' : ℝ → ℝ) (ε x : ℝ) :
    tangentVec2D f' ε x ⬝ᵥ normalVec2D f' ε x = 0 := by
  simp only [tangentVec2D, normalVec2D, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma hasDerivAt_rayLen2D_param {f : ℝ → ℝ} {ε a₀ x : ℝ} (hz : 0 < 1 + ε * f x) :
    HasDerivAt (fun a ↦ rayLen2D f ε a x) ((a₀ - x) / rayLen2D f ε a₀ x) a₀ := by
  have hp : 0 < (x - a₀) ^ 2 + (1 + ε * f x) ^ 2 := by positivity
  have hinner : HasDerivAt (fun a ↦ (x - a) ^ 2 + (1 + ε * f x) ^ 2) (2 * (a₀ - x)) a₀ :=
    ((((hasDerivAt_id' a₀).const_sub x).pow 2).add_const ((1 + ε * f x) ^ 2)).congr_deriv (by ring)
  refine (hinner.sqrt hp.ne').congr_deriv ?_
  rw [rayLen2D]; field_simp [(rayLen2D_pos hz).ne']

/-- Partial derivative of `h(x₀, x)` with respect to `x₀`. -/
theorem hasDerivAt_rayLen2D_left {f : ℝ → ℝ} {ε x₀ x : ℝ} (hz : 0 < 1 + ε * f x) :
    HasDerivAt (fun a ↦ rayLen2D f ε a x) (-incomingVel2D f ε x₀ x 0) x₀ := by
  refine (hasDerivAt_rayLen2D_param hz).congr_deriv ?_
  simp [incomingVel2D, div_eq_mul_inv]; ring

/-- Partial derivative of `h(x₁, x)` with respect to `x₁` (with repaired `h(x₁, s)`
denominator). -/
theorem hasDerivAt_rayLen2D_target_x1 {f : ℝ → ℝ} {ε x₁ x : ℝ} (hz : 0 < 1 + ε * f x) :
    HasDerivAt (fun b ↦ rayLen2D f ε b x) (outgoingVel2D f ε x₁ x 0) x₁ := by
  refine (hasDerivAt_rayLen2D_param hz).congr_deriv ?_
  simp [outgoingVel2D, div_eq_mul_inv]; ring

private lemma hasDerivAt_rayLen2D_hit {f f' : ℝ → ℝ} {ε a x : ℝ}
    (hf : HasDerivAt f (f' x) x) (hz : 0 < 1 + ε * f x) :
    HasDerivAt (fun y ↦ rayLen2D f ε a y)
      ((x - a + (1 + ε * f x) * (ε * f' x)) / rayLen2D f ε a x) x := by
  have hp : 0 < (x - a) ^ 2 + (1 + ε * f x) ^ 2 := by positivity
  have hsub : HasDerivAt (fun y : ℝ ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
  have hcurve : HasDerivAt (fun y : ℝ ↦ 1 + ε * f y) (ε * f' x) x :=
    (hf.const_mul ε).const_add 1
  have hinner : HasDerivAt (fun y ↦ (y - a) ^ 2 + (1 + ε * f y) ^ 2)
      (2 * (x - a) + 2 * (1 + ε * f x) * (ε * f' x)) x :=
    ((hsub.pow 2).fun_add (hcurve.pow 2)).congr_deriv (by ring)
  refine (hinner.sqrt hp.ne').congr_deriv ?_
  rw [rayLen2D]; field_simp [(rayLen2D_pos hz).ne']

/-- Partial derivative of `h(x₀, x)` with respect to `x`. -/
theorem hasDerivAt_rayLen2D_x {f f' : ℝ → ℝ} {ε x₀ x : ℝ}
    (hf : HasDerivAt f (f' x) x) (hz : 0 < 1 + ε * f x) :
    HasDerivAt (fun y ↦ rayLen2D f ε x₀ y)
      ((incomingVel2D f ε x₀ x ⬝ᵥ tangentVec2D f' ε x) * Real.sqrt (1 + ε ^ 2 * f' x ^ 2)) x := by
  refine (hasDerivAt_rayLen2D_hit hf hz).congr_deriv ?_
  have hsne : rayLen2D f ε x₀ x ≠ 0 := (rayLen2D_pos hz).ne'
  have htn : Real.sqrt (1 + ε ^ 2 * f' x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [incomingVel2D, tangentVec2D, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hsne, htn]

/-- Partial derivative of `h(x₁, x)` with respect to `x` (with repaired minus sign). -/
theorem hasDerivAt_rayLen2D_target_x {f f' : ℝ → ℝ} {ε x₁ x : ℝ}
    (hf : HasDerivAt f (f' x) x) (hz : 0 < 1 + ε * f x) :
    HasDerivAt (fun y ↦ rayLen2D f ε x₁ y)
      (-(outgoingVel2D f ε x₁ x ⬝ᵥ tangentVec2D f' ε x) *
        Real.sqrt (1 + ε ^ 2 * f' x ^ 2)) x := by
  refine (hasDerivAt_rayLen2D_hit hf hz).congr_deriv ?_
  have hsne : rayLen2D f ε x₁ x ≠ 0 := (rayLen2D_pos hz).ne'
  have htn : Real.sqrt (1 + ε ^ 2 * f' x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [outgoingVel2D, tangentVec2D, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hsne, htn]; ring

-- Counterexample witnesses for the two printed typos in `eq7` (L407 sign and L408 denominator).

/-- Genuine counterexample showing that `∂h(x₁, s)/∂s` does not equal `+v · τ` (it equals
`-v · τ`). -/
theorem eq7_paper_sign_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 0
    let f' : ℝ → ℝ := fun _ ↦ 0
    let ε : ℝ := 0
    let x : ℝ := 0
    let x₁ : ℝ := 1
    deriv (fun y ↦ rayLen2D f ε x₁ y) x / Real.sqrt (1 + ε ^ 2 * f' x ^ 2) ≠
      outgoingVel2D f ε x₁ x ⬝ᵥ tangentVec2D f' ε x := by
  dsimp only
  have hd := hasDerivAt_rayLen2D_target_x (f := fun _ ↦ 0) (f' := fun _ ↦ 0)
    (ε := 0) (x₁ := 1) (x := 0) (hasDerivAt_const 0 0) (by norm_num)
  rw [hd.deriv]
  simp only [outgoingVel2D, tangentVec2D, rayLen2D, dotProduct, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  intro heq
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  linarith

/-- Genuine counterexample showing that `∂h(x₁, s)/∂x₁` has denominator `h(x₁, s)` rather than
`h(x₀, s)`. -/
theorem eq7_paper_denom_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 0
    let ε : ℝ := 0
    let x₀ : ℝ := 2
    let x : ℝ := 0
    let x₁ : ℝ := 1
    deriv (fun b ↦ rayLen2D f ε b x) x₁ ≠ (x₁ - x) / rayLen2D f ε x₀ x := by
  dsimp only
  have hd := hasDerivAt_rayLen2D_target_x1 (f := fun _ ↦ 0) (ε := 0) (x₁ := 1) (x := 0)
    (by norm_num)
  rw [hd.deriv]
  simp only [outgoingVel2D, rayLen2D, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  norm_num [Real.sqrt_inj]

/-- Derivative of the Fermat optical path length `H(x)` with respect to `x`. -/
theorem hasDerivAt_fermatPath2D_x {f f' : ℝ → ℝ} {ε x₀ x₁ x : ℝ}
    (hf : HasDerivAt f (f' x) x) (hz : 0 < 1 + ε * f x) :
    HasDerivAt (fermatPath2D f ε x₀ x₁)
      (((incomingVel2D f ε x₀ x ⬝ᵥ tangentVec2D f' ε x) -
        (outgoingVel2D f ε x₁ x ⬝ᵥ tangentVec2D f' ε x)) *
          Real.sqrt (1 + ε ^ 2 * f' x ^ 2)) x :=
  ((hasDerivAt_rayLen2D_x (x₀ := x₀) hf hz).fun_add
    (hasDerivAt_rayLen2D_target_x (x₁ := x₁) hf hz)).congr_deriv (by ring)

private lemma fin2_orthonormal_expansion (τ ν : Fin 2 → ℝ)
    (hττ : τ ⬝ᵥ τ = 1) (hνν : ν ⬝ᵥ ν = 1) (hτν : τ ⬝ᵥ ν = 0)
    (hdet : τ 0 * ν 1 - τ 1 * ν 0 ≠ 0) (w : Fin 2 → ℝ) :
    w = (w ⬝ᵥ τ) • τ + (w ⬝ᵥ ν) • ν := by
  have h1 : τ 0 * τ 0 + τ 1 * τ 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hττ
  have h2 : ν 0 * ν 0 + ν 1 * ν 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hνν
  have h12 : τ 0 * ν 0 + τ 1 * ν 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hτν
  let d := w - ((w ⬝ᵥ τ) • τ + (w ⬝ᵥ ν) • ν)
  have hdτ : d 0 * τ 0 + d 1 * τ 1 = 0 := by
    simp only [d, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_two]
    linear_combination -(w 0 * τ 0 + w 1 * τ 1) * h1 - (w 0 * ν 0 + w 1 * ν 1) * h12
  have hdν : d 0 * ν 0 + d 1 * ν 1 = 0 := by
    simp only [d, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_two]
    linear_combination -(w 0 * τ 0 + w 1 * τ 1) * h12 - (w 0 * ν 0 + w 1 * ν 1) * h2
  have hd0 : d 0 = 0 := (mul_eq_zero.mp (show d 0 * (τ 0 * ν 1 - τ 1 * ν 0) = 0 by
    linear_combination ν 1 * hdτ - τ 1 * hdν)).resolve_right hdet
  have hd1 : d 1 = 0 := (mul_eq_zero.mp (show d 1 * (τ 0 * ν 1 - τ 1 * ν 0) = 0 by
    linear_combination τ 0 * hdν - ν 0 * hdτ)).resolve_right hdet
  ext i; fin_cases i
  · simpa [d] using sub_eq_zero.mp hd0
  · simpa [d] using sub_eq_zero.mp hd1

private lemma fin2_dot_orth_sq {τ ν w : Fin 2 → ℝ} (hτ : τ ⬝ᵥ τ = 1) (hν : ν ⬝ᵥ ν = 1)
    (hτν : τ ⬝ᵥ ν = 0) (hw : w = (w ⬝ᵥ τ) • τ + (w ⬝ᵥ ν) • ν) :
    w ⬝ᵥ w = (w ⬝ᵥ τ) ^ 2 + (w ⬝ᵥ ν) ^ 2 := by
  set a := w ⬝ᵥ τ; set b := w ⬝ᵥ ν
  have h1 : τ 0 * τ 0 + τ 1 * τ 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hτ
  have h2 : ν 0 * ν 0 + ν 1 * ν 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hν
  have h12 : τ 0 * ν 0 + τ 1 * ν 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hτν
  have hww := congrArg₂ dotProduct hw hw
  change w ⬝ᵥ w = (a • τ + b • ν) ⬝ᵥ (a • τ + b • ν) at hww
  rw [hww]; simp only [dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination a ^ 2 * h1 + 2 * a * b * h12 + b ^ 2 * h2

/-- Fermat stationary condition (`∂H/∂x = 0`) is equivalent to equality of tangential velocity
projections `v₀ · τ = v · τ`, and forces specular reflection `v = v₀ - 2 (v₀ · ν) ν` with
`v₀ · ν < 0 < v · ν`. -/
theorem fermat_stationary_iff_reflection {f f' : ℝ → ℝ} {ε x₀ x₁ x : ℝ}
    (hf : HasDerivAt f (f' x) x) (hz : 0 < 1 + ε * f x) :
    (HasDerivAt (fermatPath2D f ε x₀ x₁) 0 x ↔
      incomingVel2D f ε x₀ x ⬝ᵥ tangentVec2D f' ε x =
        outgoingVel2D f ε x₁ x ⬝ᵥ tangentVec2D f' ε x) ∧
    (incomingVel2D f ε x₀ x ⬝ᵥ tangentVec2D f' ε x =
        outgoingVel2D f ε x₁ x ⬝ᵥ tangentVec2D f' ε x →
      outgoingVel2D f ε x₁ x = incomingVel2D f ε x₀ x -
        (2 * (incomingVel2D f ε x₀ x ⬝ᵥ normalVec2D f' ε x)) • normalVec2D f' ε x ∧
      incomingVel2D f ε x₀ x ⬝ᵥ normalVec2D f' ε x < 0 ∧
      0 < outgoingVel2D f ε x₁ x ⬝ᵥ normalVec2D f' ε x) := by
  have hspos : 0 < Real.sqrt (1 + ε ^ 2 * f' x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hiff : HasDerivAt (fermatPath2D f ε x₀ x₁) 0 x ↔
      incomingVel2D f ε x₀ x ⬝ᵥ tangentVec2D f' ε x =
        outgoingVel2D f ε x₁ x ⬝ᵥ tangentVec2D f' ε x := by
    have hd := hasDerivAt_fermatPath2D_x (x₀ := x₀) (x₁ := x₁) hf hz
    exact ⟨fun h0 ↦ by have := h0.unique hd; nlinarith [hspos],
      fun heq ↦ hd.congr_deriv (by rw [heq]; ring)⟩
  refine ⟨hiff, fun heq ↦ ?_⟩
  let v₀ := incomingVel2D f ε x₀ x; let v := outgoingVel2D f ε x₁ x
  let τ := tangentVec2D f' ε x; let ν := normalVec2D f' ε x
  have hdet : τ 0 * ν 1 - τ 1 * ν 0 ≠ 0 := by
    have hsq : Real.sqrt (1 + ε ^ 2 * f' x ^ 2) ^ 2 = 1 + ε ^ 2 * f' x ^ 2 :=
      Real.sq_sqrt (by positivity)
    simp only [τ, ν, tangentVec2D, normalVec2D, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hval : (Real.sqrt (1 + ε ^ 2 * f' x ^ 2))⁻¹ * 1 *
        ((Real.sqrt (1 + ε ^ 2 * f' x ^ 2))⁻¹ * (-1)) -
        (Real.sqrt (1 + ε ^ 2 * f' x ^ 2))⁻¹ * (ε * f' x) *
          ((Real.sqrt (1 + ε ^ 2 * f' x ^ 2))⁻¹ * (ε * f' x)) = -1 := by
      field_simp [hspos.ne']; linarith [hsq]
    rw [hval]; norm_num
  have hdecom := fin2_orthonormal_expansion τ ν (tangentVec2D_dot_self f' ε x)
    (normalVec2D_dot_self f' ε x) (tangentVec2D_dot_normalVec2D f' ε x) hdet
  have h0_sq := (fin2_dot_orth_sq (tangentVec2D_dot_self f' ε x) (normalVec2D_dot_self f' ε x)
    (tangentVec2D_dot_normalVec2D f' ε x) (hdecom v₀)).symm.trans (incomingVel2D_dot_self hz)
  have hv_sq := (fin2_dot_orth_sq (tangentVec2D_dot_self f' ε x) (normalVec2D_dot_self f' ε x)
    (tangentVec2D_dot_normalVec2D f' ε x) (hdecom v)).symm.trans (outgoingVel2D_dot_self hz)
  have hν_sq : (v ⬝ᵥ ν) ^ 2 = (v₀ ⬝ᵥ ν) ^ 2 := by
    change (v₀ ⬝ᵥ τ) ^ 2 + (v₀ ⬝ᵥ ν) ^ 2 = 1 at h0_sq
    change (v ⬝ᵥ τ) ^ 2 + (v ⬝ᵥ ν) ^ 2 = 1 at hv_sq
    rw [show v₀ ⬝ᵥ τ = v ⬝ᵥ τ from heq] at h0_sq; linarith
  have hv0_pos : 0 < v₀ 1 := mul_pos (inv_pos.mpr (rayLen2D_pos hz)) hz
  have hv_neg : v 1 < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.mpr (rayLen2D_pos hz)) (neg_lt_zero.mpr hz)
  have hne : v ⬝ᵥ ν ≠ v₀ ⬝ᵥ ν := fun hsame ↦ by
    have hveq : v = v₀ := by rw [hdecom v, hdecom v₀, ← heq, hsame]
    linarith [congrFun hveq 1]
  have hopp : v ⬝ᵥ ν = -(v₀ ⬝ᵥ ν) := (sq_eq_sq_iff_eq_or_eq_neg.mp hν_sq).resolve_left hne
  have hv1_diff : v 1 - v₀ 1 = (v ⬝ᵥ ν - v₀ ⬝ᵥ ν) * ν 1 := by
    have h1 := congrFun (hdecom v) 1; have h0 := congrFun (hdecom v₀) 1
    rw [h1, h0, show v ⬝ᵥ τ = v₀ ⬝ᵥ τ from heq.symm]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hν1_neg : ν 1 < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hspos) (by norm_num)
  have hpos_diff : 0 < v ⬝ᵥ ν - v₀ ⬝ᵥ ν := by nlinarith
  refine ⟨?_, by linarith, by linarith⟩
  change v = v₀ - (2 * (v₀ ⬝ᵥ ν)) • ν
  rw [hdecom v, ← heq, hopp]; nth_rw 2 [hdecom v₀]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_rayLen2D_pair {f f' : ℝ → ℝ} {ε a₀ xs : ℝ}
    (hf : HasDerivAt f (f' xs) xs) (hz : 0 < 1 + ε * f xs) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ rayLen2D f ε p.1 p.2)
      (((a₀ - xs) / rayLen2D f ε a₀ xs) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((xs - a₀ + (1 + ε * f xs) * (ε * f' xs)) / rayLen2D f ε a₀ xs) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (a₀, xs) := by
  have hp : 0 < (xs - a₀) ^ 2 + (1 + ε * f xs) ^ 2 := by positivity
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 - p.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) (a₀, xs) :=
    hasFDerivAt_snd.fun_sub hasFDerivAt_fst
  have hf2 := ((hf.comp_hasFDerivAt (a₀, xs)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (a₀, xs)))).const_mul ε).const_add 1
  have hsq := ((h1.pow 2).fun_add (hf2.pow 2)).sqrt hp.ne'
  refine hsq.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  have hsne : rayLen2D f ε a₀ xs ≠ 0 := (rayLen2D_pos hz).ne'
  simp only [Function.comp_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', rayLen2D]
  field_simp [hsne]; ring

private lemma fermat_stat_cancel {f f' : ℝ → ℝ} {ε x₀ x₁ xs : ℝ} (hz : 0 < 1 + ε * f xs)
    (hstat : incomingVel2D f ε x₀ xs ⬝ᵥ tangentVec2D f' ε xs =
      outgoingVel2D f ε x₁ xs ⬝ᵥ tangentVec2D f' ε xs) :
    (xs - x₀ + (1 + ε * f xs) * (ε * f' xs)) / rayLen2D f ε x₀ xs +
      (xs - x₁ + (1 + ε * f xs) * (ε * f' xs)) / rayLen2D f ε x₁ xs = 0 := by
  have hs0 : rayLen2D f ε x₀ xs ≠ 0 := (rayLen2D_pos hz).ne'
  have hs1 : rayLen2D f ε x₁ xs ≠ 0 := (rayLen2D_pos hz).ne'
  have htn : Real.sqrt (1 + ε ^ 2 * f' xs ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [incomingVel2D, outgoingVel2D, tangentVec2D, dotProduct, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hstat
  field_simp [hs0, hs1, htn] at hstat ⊢; linarith

/-- Combined differential `dF(x₀, x₁) = -v_{x,0} dx₀ + v_{x,1} dx₁` of the Fermat generating
function for a differentiable 2-parameter stationary family `x_star (x₀, x₁)`. -/
theorem hasFDerivAt_fermatGeneratingFunction {f f' : ℝ → ℝ} {ε x₀ x₁ : ℝ}
    {x_star : ℝ × ℝ → ℝ} {dx : ℝ × ℝ →L[ℝ] ℝ}
    (hx : HasFDerivAt x_star dx (x₀, x₁))
    (hf : HasDerivAt f (f' (x_star (x₀, x₁))) (x_star (x₀, x₁)))
    (hz : 0 < 1 + ε * f (x_star (x₀, x₁)))
    (hstat : incomingVel2D f ε x₀ (x_star (x₀, x₁)) ⬝ᵥ tangentVec2D f' ε (x_star (x₀, x₁)) =
      outgoingVel2D f ε x₁ (x_star (x₀, x₁)) ⬝ᵥ tangentVec2D f' ε (x_star (x₀, x₁))) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ fermatPath2D f ε p.1 p.2 (x_star p))
      ((-incomingVel2D f ε x₀ (x_star (x₀, x₁)) 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (outgoingVel2D f ε x₁ (x_star (x₀, x₁)) 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, x₁) := by
  set xs := x_star (x₀, x₁)
  have h0 := (hasFDerivAt_rayLen2D_pair (a₀ := x₀) hf hz).comp (x₀, x₁) (hasFDerivAt_fst.prodMk hx)
  have h1 := (hasFDerivAt_rayLen2D_pair (a₀ := x₁) hf hz).comp (x₀, x₁) (hasFDerivAt_snd.prodMk hx)
  refine (h0.fun_add h1).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  have hperp := fermat_stat_cancel hz hstat
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
    incomingVel2D, outgoingVel2D, Pi.smul_apply, Matrix.cons_val_zero]
  linear_combination (dx p) * hperp + p.1 * (by ring :
    (x₀ - xs) / rayLen2D f ε x₀ xs - -((rayLen2D f ε x₀ xs)⁻¹ * (xs - x₀)) = 0) +
    p.2 * (by ring : (x₁ - xs) / rayLen2D f ε x₁ xs - (rayLen2D f ε x₁ xs)⁻¹ * (x₁ - xs) = 0)

/-- Envelope theorem (`∂F/∂x₀ = -v_{x,0}`) for a differentiable stationary reflection family. -/
theorem hasDerivAt_fermatGeneratingFunction_left {f f' : ℝ → ℝ} {ε x₀ x₁ : ℝ}
    {x_star : ℝ → ℝ} {dx₀ : ℝ}
    (hx : HasDerivAt x_star dx₀ x₀) (hf : HasDerivAt f (f' (x_star x₀)) (x_star x₀))
    (hz : 0 < 1 + ε * f (x_star x₀))
    (hstat : incomingVel2D f ε x₀ (x_star x₀) ⬝ᵥ tangentVec2D f' ε (x_star x₀) =
      outgoingVel2D f ε x₁ (x_star x₀) ⬝ᵥ tangentVec2D f' ε (x_star x₀)) :
    HasDerivAt (fun a ↦ fermatPath2D f ε a x₁ (x_star a))
      (-incomingVel2D f ε x₀ (x_star x₀) 0) x₀ := by
  have hx2 : HasFDerivAt (fun p : ℝ × ℝ ↦ x_star p.1)
      (dx₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) (x₀, x₁) :=
    hx.comp_hasFDerivAt (x₀, x₁) (hasFDerivAt_fst (p := (x₀, x₁)))
  have hF := hasFDerivAt_fermatGeneratingFunction (f := f) (f' := f') (ε := ε) hx2 hf hz hstat
  have hcomp := hF.comp_hasDerivAt x₀
    (HasDerivAt.prodMk (hasDerivAt_id x₀) (hasDerivAt_const x₀ x₁))
  exact hcomp.congr_deriv (by simp)

/-- Envelope theorem (`∂F/∂x₁ = v_{x,1}`) for a differentiable stationary reflection family. -/
theorem hasDerivAt_fermatGeneratingFunction_right {f f' : ℝ → ℝ} {ε x₀ x₁ : ℝ}
    {x_star : ℝ → ℝ} {dx₁ : ℝ}
    (hx : HasDerivAt x_star dx₁ x₁) (hf : HasDerivAt f (f' (x_star x₁)) (x_star x₁))
    (hz : 0 < 1 + ε * f (x_star x₁))
    (hstat : incomingVel2D f ε x₀ (x_star x₁) ⬝ᵥ tangentVec2D f' ε (x_star x₁) =
      outgoingVel2D f ε x₁ (x_star x₁) ⬝ᵥ tangentVec2D f' ε (x_star x₁)) :
    HasDerivAt (fun b ↦ fermatPath2D f ε x₀ b (x_star b))
      (outgoingVel2D f ε x₁ (x_star x₁) 0) x₁ := by
  have hx2 : HasFDerivAt (fun p : ℝ × ℝ ↦ x_star p.2)
      (dx₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, x₁) :=
    hx.comp_hasFDerivAt (x₀, x₁) (hasFDerivAt_snd (p := (x₀, x₁)))
  have hF := hasFDerivAt_fermatGeneratingFunction (f := f) (f' := f') (ε := ε) hx2 hf hz hstat
  have hcomp := hF.comp_hasDerivAt x₁
    (HasDerivAt.prodMk (hasDerivAt_const x₁ x₀) (hasDerivAt_id x₁))
  exact hcomp.congr_deriv (by simp)

end CorrugatedFermat2D

section CorrugatedMap2D

-- Implicit transit time `τ(x, v)`, bisection bracket (L867–875), and `corrugated2DMap` (`eq9`).

/-- Implicit transit-time equation `G(x, v, τ) = 1 + ε f(x + τ v) - τ √(1 - v²) = 0`. -/
@[expose] noncomputable def transitEq2D (f : ℝ → ℝ) (ε x v τ : ℝ) : ℝ :=
  1 + ε * f (x + τ * v) - τ * Real.sqrt (1 - v ^ 2)

/-- Existence and global uniqueness of the transit time `τ` in `[c₁ / √(1 - v²), c₂ / √(1 - v²)]`
under uniform slope dominance `|ε| |v| |f'(y)| < √(1 - v²)`. -/
theorem existsUnique_transitTime2D {f f' : ℝ → ℝ} {ε x v c₁ c₂ : ℝ}
    (hv : |v| < 1) (hf : ∀ y, HasDerivAt f (f' y) y)
    (hc : c₁ ≤ c₂) (hf_bnd : ∀ y, c₁ ≤ 1 + ε * f y ∧ 1 + ε * f y ≤ c₂)
    (hslope : ∀ y, |ε| * |v| * |f' y| < Real.sqrt (1 - v ^ 2)) :
    ∃ τ ∈ Set.Icc (c₁ / Real.sqrt (1 - v ^ 2)) (c₂ / Real.sqrt (1 - v ^ 2)),
      transitEq2D f ε x v τ = 0 ∧ ∀ τ', transitEq2D f ε x v τ' = 0 → τ' = τ := by
  let s := Real.sqrt (1 - v ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hv)
  let G : ℝ → ℝ := fun τ ↦ transitEq2D f ε x v τ
  have hGderiv : ∀ τ, HasDerivAt G (ε * v * f' (x + τ * v) - s) τ := fun τ ↦ by
    have harg : HasDerivAt (fun t ↦ x + t * v) v τ :=
      (((hasDerivAt_id' τ).mul_const v).const_add x).congr_deriv (by ring)
    exact (((((hf (x + τ * v)).comp τ harg).const_mul ε).const_add 1).fun_sub
      ((hasDerivAt_id' τ).mul_const s)).congr_deriv (by ring)
  have hanti : StrictAnti G := strictAnti_of_deriv_neg fun τ ↦ by
    rw [(hGderiv τ).deriv]
    have hsl : ε * v * f' (x + τ * v) ≤ |ε| * |v| * |f' (x + τ * v)| := by
      simpa [abs_mul] using le_abs_self (ε * v * f' (x + τ * v))
    linarith [hslope (x + τ * v)]
  have hcont : Continuous G := continuous_iff_continuousAt.mpr fun τ ↦ (hGderiv τ).continuousAt
  have hG1 : 0 ≤ G (c₁ / s) := by
    change 0 ≤ 1 + ε * f (x + c₁ / s * v) - c₁ / s * s
    rw [div_mul_cancel₀ c₁ hs.ne']; linarith [(hf_bnd (x + c₁ / s * v)).1]
  have hG2 : G (c₂ / s) ≤ 0 := by
    change 1 + ε * f (x + c₂ / s * v) - c₂ / s * s ≤ 0
    rw [div_mul_cancel₀ c₂ hs.ne']; linarith [(hf_bnd (x + c₂ / s * v)).2]
  rcases intermediate_value_Icc' (div_le_div_of_nonneg_right hc hs.le) hcont.continuousOn
      (⟨hG2, hG1⟩ : (0 : ℝ) ∈ Set.Icc (G (c₂ / s)) (G (c₁ / s))) with ⟨τ, hτIcc, hτ0⟩
  exact ⟨τ, hτIcc, hτ0, fun τ' hτ' ↦ hanti.injective (hτ'.trans hτ0.symm)⟩

/-- Bisection interval bracket `[0.5 / √(1 - v²), 1.5 / √(1 - v²)]` when `0 ≤ ε ≤ 1/2` and
`|f| ≤ 1`. -/
theorem existsUnique_transitTime2D_bisection {f f' : ℝ → ℝ} {ε x v : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2) (hv : |v| < 1)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf_bnd : ∀ y, |f y| ≤ 1)
    (hslope : ∀ y, ε * |v| * |f' y| < Real.sqrt (1 - v ^ 2)) :
    ∃ τ ∈ Set.Icc ((0.5 : ℝ) / Real.sqrt (1 - v ^ 2)) ((1.5 : ℝ) / Real.sqrt (1 - v ^ 2)),
      transitEq2D f ε x v τ = 0 ∧ ∀ τ', transitEq2D f ε x v τ' = 0 → τ' = τ :=
  existsUnique_transitTime2D hv hf (by norm_num)
    (fun y ↦ by have h := abs_le.mp (hf_bnd y); constructor <;> nlinarith)
    (fun y ↦ by rw [abs_of_nonneg hε₀]; exact hslope y)

private lemma hasStrictFDerivAt_transitEq2D {f f' : ℝ → ℝ} {ε x₀ v₀ τ₀ : ℝ}
    (hv : |v₀| < 1) (hf : HasStrictDerivAt f (f' (x₀ + τ₀ * v₀)) (x₀ + τ₀ * v₀))
    (hnondeg : Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ₀ * v₀) ≠ 0) :
    let s₀ := Real.sqrt (1 - v₀ ^ 2)
    let fp := f' (x₀ + τ₀ * v₀)
    let L₁ : (ℝ × ℝ) →L[ℝ] ℝ := (ε * fp) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (ε * fp * τ₀ + τ₀ * v₀ / s₀) • ContinuousLinearMap.snd ℝ ℝ ℝ
    let L₂ : ℝ →L[ℝ] ℝ := (-(s₀ - ε * v₀ * fp)) • ContinuousLinearMap.id ℝ ℝ
    let G' := L₁.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
      L₂.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
    HasStrictFDerivAt (fun u : (ℝ × ℝ) × ℝ ↦ transitEq2D f ε u.1.1 u.1.2 u.2) G' ((x₀, v₀), τ₀) ∧
      (G' ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible ∧
      (G' ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).inverse =
        (-(s₀ - ε * v₀ * fp))⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
  dsimp only
  set s₀ := Real.sqrt (1 - v₀ ^ 2); set fp := f' (x₀ + τ₀ * v₀); set denom := s₀ - ε * v₀ * fp
  have hp := one_sub_sq_pos_of_abs_lt_one hv; have hspos : 0 < s₀ := Real.sqrt_pos.mpr hp
  let L₁ : (ℝ × ℝ) →L[ℝ] ℝ := (ε * fp) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (ε * fp * τ₀ + τ₀ * v₀ / s₀) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let L₂ : ℝ →L[ℝ] ℝ := (-denom) • ContinuousLinearMap.id ℝ ℝ
  let G' := L₁.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
    L₂.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  have hx : HasStrictFDerivAt (fun u : (ℝ × ℝ) × ℝ ↦ u.1.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
      ((x₀, v₀), τ₀) :=
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x₀, v₀))).comp ((x₀, v₀), τ₀)
      (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (p := ((x₀, v₀), τ₀)))
  have hv' : HasStrictFDerivAt (fun u : (ℝ × ℝ) × ℝ ↦ u.1.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
      ((x₀, v₀), τ₀) :=
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x₀, v₀))).comp ((x₀, v₀), τ₀)
      (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (p := ((x₀, v₀), τ₀)))
  have harg := hx.fun_add ((hasStrictFDerivAt_snd (p := ((x₀, v₀), τ₀))).fun_mul hv')
  have hf_comp := ((hf.comp_hasStrictFDerivAt ((x₀, v₀), τ₀) harg).const_mul ε).const_add 1
  have hsub : HasStrictDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * v₀) v₀ :=
    ((hasStrictDerivAt_pow 2 v₀).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hsqrt := (hsub.sqrt hp.ne').comp_hasStrictFDerivAt ((x₀, v₀), τ₀) hv'
  have hprod := (hasStrictFDerivAt_snd (p := ((x₀, v₀), τ₀))).fun_mul hsqrt
  have dG : HasStrictFDerivAt (fun u : (ℝ × ℝ) × ℝ ↦ transitEq2D f ε u.1.1 u.1.2 u.2)
      G' ((x₀, v₀), τ₀) := by
    refine (hf_comp.fun_sub hprod).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp only [Function.comp_apply, sub_apply, smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.id_apply, G', L₁, L₂, denom, smul_eq_mul]
    rw [show Real.sqrt (1 - v₀ ^ 2) = s₀ from rfl]
    field_simp [hspos.ne']; ring
  have heq_inr : G' ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ = L₂ :=
    ContinuousLinearMap.ext fun _ ↦ by simp [G', L₂]
  have hid1 : L₂ ∘L ((-denom)⁻¹ • ContinuousLinearMap.id ℝ ℝ) = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun t ↦ by simp [L₂, smul_eq_mul]; field_simp [hnondeg]
  have hid2 : ((-denom)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ∘L L₂ = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun t ↦ by simp [L₂, smul_eq_mul]; field_simp [hnondeg]
  rw [heq_inr]
  exact ⟨dG, ContinuousLinearMap.IsInvertible.of_inverse hid1 hid2,
    ContinuousLinearMap.inverse_eq hid1 hid2⟩

/-- Local strict differentiability of the implicit transit-time function `τ(x, v)`. -/
theorem hasStrictFDerivAt_implicitTransitTime2D {f f' : ℝ → ℝ} {ε x₀ v₀ τ₀ : ℝ}
    (hv : |v₀| < 1) (hf : HasStrictDerivAt f (f' (x₀ + τ₀ * v₀)) (x₀ + τ₀ * v₀))
    (hroot : transitEq2D f ε x₀ v₀ τ₀ = 0)
    (hnondeg : Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ₀ * v₀) ≠ 0) :
    ∃ τ : ℝ × ℝ → ℝ, τ (x₀, v₀) = τ₀ ∧
      (∀ᶠ z in 𝓝 (x₀, v₀), transitEq2D f ε z.1 z.2 (τ z) = 0) ∧
      HasStrictFDerivAt τ
        (((ε * f' (x₀ + τ₀ * v₀)) / (Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ₀ * v₀))) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((ε * τ₀ * f' (x₀ + τ₀ * v₀) + τ₀ * v₀ / Real.sqrt (1 - v₀ ^ 2)) /
            (Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ₀ * v₀))) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, v₀) := by
  rcases hasStrictFDerivAt_transitEq2D hv hf hnondeg with ⟨dG, hinv2, hinv_eq⟩
  let τ := dG.implicitFunctionOfProdDomain hinv2
  have hpt : τ (x₀, v₀) = τ₀ :=
    (dG.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv2).self_of_nhds.mp rfl
  have hev : ∀ᶠ z in 𝓝 (x₀, v₀), transitEq2D f ε z.1 z.2 (τ z) = 0 := by
    filter_upwards [dG.eventually_apply_implicitFunctionOfProdDomain hinv2] with z hz
    exact hz.trans hroot
  refine ⟨τ, hpt, hev, (dG.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv2).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ ?_)⟩
  rw [hinv_eq]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    smul_apply, ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hnondeg]; ring

/-- Transfer strict differentiability to any continuous transit-time selector `τ : ℝ × ℝ → ℝ`. -/
theorem hasStrictFDerivAt_transitTime2D {f f' : ℝ → ℝ} {ε x₀ v₀ : ℝ} {τ : ℝ × ℝ → ℝ}
    (hv : |v₀| < 1) (hf : HasStrictDerivAt f (f' (x₀ + τ (x₀, v₀) * v₀)) (x₀ + τ (x₀, v₀) * v₀))
    (hroot : ∀ᶠ z in 𝓝 (x₀, v₀), transitEq2D f ε z.1 z.2 (τ z) = 0)
    (hcont : ContinuousAt τ (x₀, v₀))
    (hnondeg : Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ (x₀, v₀) * v₀) ≠ 0) :
    HasStrictFDerivAt τ
      (((ε * f' (x₀ + τ (x₀, v₀) * v₀)) /
          (Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ (x₀, v₀) * v₀))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((ε * τ (x₀, v₀) * f' (x₀ + τ (x₀, v₀) * v₀) +
            τ (x₀, v₀) * v₀ / Real.sqrt (1 - v₀ ^ 2)) /
          (Real.sqrt (1 - v₀ ^ 2) - ε * v₀ * f' (x₀ + τ (x₀, v₀) * v₀))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, v₀) := by
  let τ₀ := τ (x₀, v₀)
  have hroot0 : transitEq2D f ε x₀ v₀ τ₀ = 0 := hroot.self_of_nhds
  rcases hasStrictFDerivAt_implicitTransitTime2D hv hf hroot0 hnondeg with
    ⟨τ_imp, hpt, hev_imp, hd_imp⟩
  rcases hasStrictFDerivAt_transitEq2D hv hf hnondeg with ⟨dG, hinv2, _⟩
  have heq_iff := dG.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv2
  have h1 : ∀ᶠ z in 𝓝 (x₀, v₀), dG.implicitFunctionOfProdDomain hinv2 z = τ z := by
    filter_upwards [hroot, (continuousAt_id.prodMk hcont).eventually heq_iff] with z hz hiff
    exact hiff.mp (hz.trans hroot0.symm)
  have h2 : ∀ᶠ z in 𝓝 (x₀, v₀), dG.implicitFunctionOfProdDomain hinv2 z = τ_imp z := by
    have hT : Tendsto (fun z : ℝ × ℝ ↦ (z, τ_imp z)) (𝓝 (x₀, v₀)) (𝓝 ((x₀, v₀), τ₀)) := by
      dsimp only [τ₀]; rw [← hpt]; exact continuousAt_id.prodMk hd_imp.continuousAt
    filter_upwards [hev_imp, hT.eventually heq_iff] with z hz hiff
    exact hiff.mp (hz.trans hroot0.symm)
  refine hd_imp.congr_of_eventuallyEq ?_
  filter_upwards [h1, h2] with z hz1 hz2; exact hz2.symm.trans hz1

/-- Reflected velocity vector `v_* = v₀ - 2 (ν · v₀) ν` at the corrugated upper wall. -/
@[expose] noncomputable def reflectedVel2D (f' : ℝ → ℝ) (ε τ x v : ℝ) : Fin 2 → ℝ :=
  let v₀ : Fin 2 → ℝ := ![v, Real.sqrt (1 - v ^ 2)]
  let ν : Fin 2 → ℝ := normalVec2D f' ε (x + τ * v)
  v₀ - (2 * (ν ⬝ᵥ v₀)) • ν

/-- Corrugated 2D waveguide reflection map given transit time `τ`. -/
@[expose] noncomputable def corrugated2DMap (f' : ℝ → ℝ) (ε τ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let fp := f' (z.1 + τ * z.2)
  let vz := Real.sqrt (1 - z.2 ^ 2)
  let v₁ := z.2 - 2 * (ε ^ 2 * fp ^ 2 * z.2 - ε * fp * vz) / (1 + ε ^ 2 * fp ^ 2)
  (z.1 + τ * (z.2 + v₁ * (vz / Real.sqrt (1 - v₁ ^ 2))), v₁)

/-- The new horizontal velocity of `corrugated2DMap` equals the horizontal component of the
specular reflection `v₀ - 2 (ν · v₀) ν`. -/
theorem corrugated2DMap_vel_eq_reflectedVel2D (f' : ℝ → ℝ) (ε τ x v : ℝ) :
    (corrugated2DMap f' ε τ (x, v)).2 = reflectedVel2D f' ε τ x v 0 := by
  set fp := f' (x + τ * v)
  have hp : 0 < 1 + ε ^ 2 * fp ^ 2 := by positivity
  have hsq : Real.sqrt (1 + ε ^ 2 * fp ^ 2) ^ 2 = 1 + ε ^ 2 * fp ^ 2 := Real.sq_sqrt hp.le
  simp only [corrugated2DMap, reflectedVel2D, normalVec2D, dotProduct, Fin.sum_univ_two,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  change v - 2 * (ε ^ 2 * fp ^ 2 * v - ε * fp * Real.sqrt (1 - v ^ 2)) / (1 + ε ^ 2 * fp ^ 2) =
    v - 2 * ((Real.sqrt (1 + ε ^ 2 * fp ^ 2))⁻¹ * (ε * fp) * v +
      (Real.sqrt (1 + ε ^ 2 * fp ^ 2))⁻¹ * -1 * Real.sqrt (1 - v ^ 2)) *
      ((Real.sqrt (1 + ε ^ 2 * fp ^ 2))⁻¹ * (ε * fp))
  field_simp [hp.ne']; rw [hsq]; ring

/-- The reflected velocity vector `v_*` has unit Euclidean norm whenever `|v| ≤ 1`. -/
theorem reflectedVel2D_dot_self {f' : ℝ → ℝ} {ε τ x v : ℝ} (hv : |v| ≤ 1) :
    reflectedVel2D f' ε τ x v ⬝ᵥ reflectedVel2D f' ε τ x v = 1 := by
  let v₀ : Fin 2 → ℝ := ![v, Real.sqrt (1 - v ^ 2)]
  let ν : Fin 2 → ℝ := normalVec2D f' ε (x + τ * v)
  have hv₀ : v₀ ⬝ᵥ v₀ = 1 := by
    have hnonneg : 0 ≤ 1 - v ^ 2 := by nlinarith [abs_le.mp hv]
    simp only [v₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.mul_self_sqrt hnonneg]; ring
  have hν : ν ⬝ᵥ ν = 1 := normalVec2D_dot_self f' ε (x + τ * v)
  have hdot : (v₀ - (2 * (ν ⬝ᵥ v₀)) • ν) ⬝ᵥ (v₀ - (2 * (ν ⬝ᵥ v₀)) • ν) =
      v₀ ⬝ᵥ v₀ - 4 * (ν ⬝ᵥ v₀) ^ 2 + 4 * (ν ⬝ᵥ v₀) ^ 2 * (ν ⬝ᵥ ν) := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  change (v₀ - (2 * (ν ⬝ᵥ v₀)) • ν) ⬝ᵥ (v₀ - (2 * (ν ⬝ᵥ v₀)) • ν) = 1
  rw [hdot, hv₀, hν]; ring

/-- Squared components of the reflected velocity sum to `1`: `v₁² + v_{*,z}² = 1`. -/
theorem reflectedVel2D_sq_add_sq {f' : ℝ → ℝ} {ε τ x v : ℝ} (hv : |v| ≤ 1) :
    (corrugated2DMap f' ε τ (x, v)).2 ^ 2 + reflectedVel2D f' ε τ x v 1 ^ 2 = 1 := by
  rw [corrugated2DMap_vel_eq_reflectedVel2D]
  simpa [dotProduct, Fin.sum_univ_two, pow_two] using
    (reflectedVel2D_dot_self (f' := f') (ε := ε) (τ := τ) (x := x) hv)

/-- `2π`-periodicity of the implicit transit-time equation in `x`. -/
theorem transitEq2D_add_two_pi {f : ℝ → ℝ} (hf_per : ∀ y, f (y + 2 * Real.pi) = f y)
    (ε x v τ : ℝ) :
    transitEq2D f ε (x + 2 * Real.pi) v τ = transitEq2D f ε x v τ := by
  simp only [transitEq2D]
  rw [show x + 2 * Real.pi + τ * v = (x + τ * v) + 2 * Real.pi by ring, hf_per]

/-- `2π`-periodicity of `corrugated2DMap` in `x` (cylinder symmetry). -/
theorem corrugated2DMap_add_two_pi {f' : ℝ → ℝ} (hf'_per : ∀ y, f' (y + 2 * Real.pi) = f' y)
    (ε τ x v : ℝ) :
    corrugated2DMap f' ε τ (x + 2 * Real.pi, v) =
      ((corrugated2DMap f' ε τ (x, v)).1 + 2 * Real.pi, (corrugated2DMap f' ε τ (x, v)).2) := by
  simp only [corrugated2DMap]
  rw [show x + 2 * Real.pi + τ * v = (x + τ * v) + 2 * Real.pi by ring, hf'_per]
  ext <;> simp; ring

/-- Velocity-flip involution `S(x, v) = (x, -v)` for waveguide time reversal. -/
@[expose] def velFlip2D (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)

@[simp] theorem velFlip2D_apply (x v : ℝ) : velFlip2D (x, v) = (x, -v) := rfl

/-- Time-reversal symmetry of the corrugated 2D waveguide map: flipping the horizontal velocity
after a downward reflection returns the ray along the reversed segment to `(x, -v)`. -/
theorem corrugated2DMap_time_reversal {f f' : ℝ → ℝ} {ε τ x v : ℝ}
    (hv : |v| < 1) (hroot : transitEq2D f ε x v τ = 0)
    (hdown : reflectedVel2D f' ε τ x v 1 < 0) :
    let z₁ := corrugated2DMap f' ε τ (x, v)
    let τ' := τ * Real.sqrt (1 - v ^ 2) / Real.sqrt (1 - z₁.2 ^ 2)
    transitEq2D f ε z₁.1 (-z₁.2) τ' = 0 ∧
      corrugated2DMap f' ε τ' (velFlip2D z₁) = velFlip2D (x, v) := by
  dsimp only
  let v_star := reflectedVel2D f' ε τ x v
  have hsq_sum := reflectedVel2D_sq_add_sq (f' := f') (ε := ε) (τ := τ) (x := x) hv.le
  set z₁ := corrugated2DMap f' ε τ (x, v)
  have hv₁_eq : z₁.2 = v_star 0 := corrugated2DMap_vel_eq_reflectedVel2D f' ε τ x v
  have hvz1 : Real.sqrt (1 - z₁.2 ^ 2) = -v_star 1 := by
    rw [show 1 - z₁.2 ^ 2 = v_star 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_neg hdown]
  have hvz1_pos : 0 < Real.sqrt (1 - z₁.2 ^ 2) := by linarith
  have hvz0_pos : 0 < Real.sqrt (1 - v ^ 2) :=
    Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hv)
  let τ' := τ * Real.sqrt (1 - v ^ 2) / Real.sqrt (1 - z₁.2 ^ 2)
  have hx_hit : z₁.1 + τ' * (-z₁.2) = x + τ * v := by
    change (x + τ * (v + z₁.2 * (Real.sqrt (1 - v ^ 2) / Real.sqrt (1 - z₁.2 ^ 2)))) +
      τ' * (-z₁.2) = x + τ * v
    dsimp only [τ']; ring
  have hroot' : transitEq2D f ε z₁.1 (-z₁.2) τ' = 0 := by
    simp only [transitEq2D, neg_sq, hx_hit]
    rw [show τ' * Real.sqrt (1 - z₁.2 ^ 2) = τ * Real.sqrt (1 - v ^ 2) by
      dsimp only [τ']; field_simp [hvz1_pos.ne']]
    exact hroot
  refine ⟨hroot', ?_⟩
  let ν := normalVec2D f' ε (x + τ * v)
  have hν_sq : ν 0 * ν 0 + ν 1 * ν 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using normalVec2D_dot_self f' ε (x + τ * v)
  let v₀ : Fin 2 → ℝ := ![v, Real.sqrt (1 - v ^ 2)]
  let u₀ : Fin 2 → ℝ := ![-z₁.2, Real.sqrt (1 - (-z₁.2) ^ 2)]
  have hu₀_eq : u₀ = -v_star := by
    ext i; fin_cases i <;> [simp [u₀, hv₁_eq]; simp [u₀, hvz1]]
  have hrefl_invol : ∀ w : Fin 2 → ℝ,
      (w - (2 * (ν ⬝ᵥ w)) • ν) - (2 * (ν ⬝ᵥ (w - (2 * (ν ⬝ᵥ w)) • ν))) • ν = w := fun w ↦ by
    have hlin : ν ⬝ᵥ (w - (2 * (ν ⬝ᵥ w)) • ν) = -(ν ⬝ᵥ w) := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(2 * (ν 0 * w 0 + ν 1 * w 1)) * hν_sq
    rw [hlin]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hv2_eq : (corrugated2DMap f' ε τ' (velFlip2D z₁)).2 = -v := by
    rw [velFlip2D_apply, corrugated2DMap_vel_eq_reflectedVel2D]
    have hvel_eq : reflectedVel2D f' ε τ' z₁.1 (-z₁.2) = -v₀ := by
      simp only [reflectedVel2D, hx_hit]
      change u₀ - (2 * (ν ⬝ᵥ u₀)) • ν = -v₀
      rw [hu₀_eq, show (-v_star) - (2 * (ν ⬝ᵥ (-v_star))) • ν =
        -(v_star - (2 * (ν ⬝ᵥ v_star)) • ν) by
        ext i; simp [dotProduct, Fin.sum_univ_two, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]; ring]
      exact congrArg Neg.neg (hrefl_invol v₀)
    rw [hvel_eq]; simp [v₀]
  ext
  · simp only [velFlip2D_apply, corrugated2DMap]
    change z₁.1 + τ' * (-z₁.2 + (corrugated2DMap f' ε τ' (velFlip2D z₁)).2 *
        (Real.sqrt (1 - (-z₁.2) ^ 2) /
          Real.sqrt (1 - (corrugated2DMap f' ε τ' (velFlip2D z₁)).2 ^ 2))) = x
    rw [hv2_eq, neg_sq, neg_sq]
    change (x + τ * (v + z₁.2 * (Real.sqrt (1 - v ^ 2) / Real.sqrt (1 - z₁.2 ^ 2)))) + _ = x
    dsimp only [τ']; field_simp [hvz1_pos.ne', hvz0_pos.ne']; ring
  · simpa [velFlip2D_apply] using hv2_eq

/-- Unfolding lemma for `unperturbed2DFreq`. -/
theorem unperturbed2DFreq_def (v : ℝ) :
    unperturbed2DFreq v = 2 * v / Real.sqrt (1 - v ^ 2) := rfl

/-- Unfolding lemma for `unperturbed2DHam`. -/
theorem unperturbed2DHam_def (v : ℝ) :
    unperturbed2DHam v = -2 * Real.sqrt (1 - v ^ 2) := rfl

/-- Unfolding lemma for `transitEq2D`. -/
theorem transitEq2D_def (f : ℝ → ℝ) (ε x v τ : ℝ) :
    transitEq2D f ε x v τ = 1 + ε * f (x + τ * v) - τ * Real.sqrt (1 - v ^ 2) := rfl

/-- Evaluation lemma for `normalVec2D`. -/
theorem normalVec2D_def (f' : ℝ → ℝ) (ε x : ℝ) :
    normalVec2D f' ε x = (Real.sqrt (1 + ε ^ 2 * f' x ^ 2))⁻¹ • ![ε * f' x, -1] := rfl

/-- Evaluation lemma for `reflectedVel2D`. -/
theorem reflectedVel2D_def (f' : ℝ → ℝ) (ε τ x v : ℝ) :
    reflectedVel2D f' ε τ x v =
      ![v, Real.sqrt (1 - v ^ 2)] -
        (2 * (normalVec2D f' ε (x + τ * v) ⬝ᵥ ![v, Real.sqrt (1 - v ^ 2)])) •
          normalVec2D f' ε (x + τ * v) := rfl

/-- Evaluation lemma for `corrugated2DMap`. -/
theorem corrugated2DMap_apply (f' : ℝ → ℝ) (ε τ x v : ℝ) :
    corrugated2DMap f' ε τ (x, v) =
      let fp := f' (x + τ * v)
      let vz := Real.sqrt (1 - v ^ 2)
      let v₁ := v - 2 * (ε ^ 2 * fp ^ 2 * v - ε * fp * vz) / (1 + ε ^ 2 * fp ^ 2)
      (x + τ * (v + v₁ * (vz / Real.sqrt (1 - v₁ ^ 2))), v₁) := rfl

end CorrugatedMap2D

end

end Papers.arxiv_2101_04589
