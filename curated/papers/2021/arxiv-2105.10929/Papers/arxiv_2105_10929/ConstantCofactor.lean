module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin K Tapley, "On the preservation of
   second integrals by Runge-Kutta methods", arXiv:2105.10929, https://arxiv.org/abs/2105.10929.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10929.AffinePreservation

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Constant-Cofactor Affine Second Integrals, Stability Function, and Modified Integrals

This module formalizes Subsection 3.1 and Appendix A of Tapley (`arXiv:2105.10929v1`):
iteration-index-dependent first integrals for constant discrete cofactors, reduction of the
discrete affine cofactor to the Runge–Kutta stability function `R(λ h)`, the direct Dahlquist
test-ODE matrix-pencil derivation in Appendix A, preservation of modified non-rational first
integrals `p₁(x)^σTilde / p₂(x)` with `σTilde = log R(h c₂) / log R(h c₁)`, and the continuum
limit `σTilde → c₂ / c₁` as `h → 0`.

## Main declarations

- `Papers.arxiv_2105_10929.IsDiscreteSecondIntegral.iterate_const_cofactor_inv`,
  `Papers.arxiv_2105_10929.IsDiscreteSecondIntegral.iterate_const_cofactor_step_inv`:
  iteration-index-dependent first integral `cTilde^(-k) * p(φ^[k](x)) = p(x)` for a constant
  nonzero discrete cofactor `cTilde`.
- `Papers.arxiv_2105_10929.stageOut_affineForm_eq_stabilityFunction_re`,
  `Papers.arxiv_2105_10929.isDiscreteSecondIntegral_explicitStep_const_cofactor`,
  `Papers.arxiv_2105_10929.linear_test_stageOut_eq_stabilityFunction`:
  constant-cofactor discrete cofactor `R(λ h)` and Appendix A derivation on Dahlquist's test ODE.
- `Papers.arxiv_2105_10929.tendsto_discreteAffineCofactor_sub_one_div`:
  general continuum limit `(cTilde(x) - 1) / h → c(x)` as `h → 0` for explicit order-1 methods.
- `Papers.arxiv_2105_10929.isFirstIntegralOn_rpow_div_of_const_cofactor`,
  `Papers.arxiv_2105_10929.stageOut_rpow_div_preserved`,
  `Papers.arxiv_2105_10929.isDiscreteFirstIntegralOn_explicitStep_rpow_div`,
  `Papers.arxiv_2105_10929.tendsto_modifiedExponent_zero`,
  `Papers.arxiv_2105_10929.tendsto_modifiedIntegral_zero`,
  `Papers.arxiv_2105_10929.stageOut_rpow_div_preserved_nonvacuous`:
  continuous non-rational first integral `p₁(x)^(c₂/c₁) / p₂(x)`, Runge–Kutta preservation of the
  modified integral `p₁(x)^σTilde / p₂(x)` with domain invariance, convergence `σTilde(h) → c₂ / c₁`
  and `H̃(x) → H(x)` as `h → 0`, and an unconditional forward-Euler non-vacuity witness.

## Source correspondence

- `AffineDPs.tex` (Section 3, Subsection 3.1 & Appendix A,
  `arXiv:2105.10929v1`):
  - Continuum limit of the discrete affine cofactor (line 277):
    `Papers.arxiv_2105_10929.tendsto_discreteAffineCofactor_sub_one_div`.
  - Proposition 1 (lines 383–394):
    `Papers.arxiv_2105_10929.IsDiscreteSecondIntegral.iterate_const_cofactor_inv`,
    `Papers.arxiv_2105_10929.IsDiscreteSecondIntegral.iterate_const_cofactor_step_inv`.
  - `` (lines 423–436) & Appendix `` (lines 983–997):
    `Papers.arxiv_2105_10929.stageOut_affineForm_eq_stabilityFunction_re`,
    `Papers.arxiv_2105_10929.isDiscreteSecondIntegral_explicitStep_const_cofactor`,
    `Papers.arxiv_2105_10929.linear_test_stageOut_eq_stabilityFunction`.
  - `` (lines 444–464) & continuum limit (line 491):
    `Papers.arxiv_2105_10929.isFirstIntegralOn_rpow_div_of_const_cofactor`,
    `Papers.arxiv_2105_10929.stageOut_rpow_div_preserved`,
    `Papers.arxiv_2105_10929.isDiscreteFirstIntegralOn_explicitStep_rpow_div`,
    `Papers.arxiv_2105_10929.tendsto_modifiedExponent_zero`,
    `Papers.arxiv_2105_10929.tendsto_modifiedIntegral_zero`,
    `Papers.arxiv_2105_10929.stageOut_rpow_div_preserved_nonvacuous`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10929

open scoped Matrix Topology
open ButcherTableau

/-! ### Iteration-Index-Dependent Invariants for Constant Discrete Cofactors -/

section ConstantDiscreteCofactor
variable {X : Type*}

/-- If `p` is a discrete second integral of `φ` with constant nonzero discrete cofactor `cTilde`,
then `cTilde ^ (-(k : ℤ)) * p (φ^[k] x) = p x` for every iteration index `k : ℕ`. -/
theorem IsDiscreteSecondIntegral.iterate_const_cofactor_inv {φ : X → X} {p : X → ℝ} {cTilde : ℝ}
    (hp : IsDiscreteSecondIntegral φ p (fun _ ↦ cTilde)) (hc : cTilde ≠ 0) (k : ℕ) (x : X) :
    cTilde ^ (-(k : ℤ)) * p (φ^[k] x) = p x := by
  rw [hp.iterate_const_cofactor k x, zpow_neg, zpow_natCast, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero k hc), one_mul]

/-- Step invariance of the iteration-index-dependent first integral
`k ↦ cTilde ^ (-k) * p (φ^[k] x)` for a constant nonzero discrete cofactor `cTilde`. -/
theorem IsDiscreteSecondIntegral.iterate_const_cofactor_step_inv {φ : X → X} {p : X → ℝ}
    {cTilde : ℝ} (hp : IsDiscreteSecondIntegral φ p (fun _ ↦ cTilde)) (hc : cTilde ≠ 0)
    (k : ℕ) (x : X) :
    cTilde ^ (-((k + 1 : ℕ) : ℤ)) * p (φ^[k + 1] x) = cTilde ^ (-(k : ℤ)) * p (φ^[k] x) := by
  rw [hp.iterate_const_cofactor_inv hc (k + 1) x, hp.iterate_const_cofactor_inv hc k x]

end ConstantDiscreteCofactor

/-! ### Constant Continuous Cofactor, Stability Function, and Dahlquist Test ODE -/

section StabilityFunctionCofactor
variable {s n : ℕ}

/-- **Constant-Cofactor Preservation (``)**: if `affineForm p r` is a second
integral of `f` with constant cofactor `lam : ℝ`, then any Runge–Kutta stage solution `hY`
(with nonsingular `I_s - (h * lam) • A`) multiplies `affineForm p r x` by
`(T.stabilityFunction (h * lam)).re`. -/
theorem stageOut_affineForm_eq_stabilityFunction_re (T : ButcherTableau s)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {p : Fin n → ℝ} {r lam : ℝ}
    (hp : IsSecondIntegral f (affineForm p r) (fun _ ↦ lam))
    {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ} (hY : T.IsStageSolution f h x g)
    (hu : IsUnit (1 - (h * lam) • T.matrix).det) :
    affineForm p r (T.stageOut f h x g) =
      (T.stabilityFunction ((h * lam : ℝ) : ℂ)).re * affineForm p r x := by
  have hu' : IsUnit (discreteCofactorPencil T h (fun _ ↦ lam)).det := by
    rwa [discreteCofactorPencil_const]
  rw [stageOut_affineForm_eq_discreteAffineCofactor T hp hY hu',
    re_stabilityFunction_ofReal_eq_discreteAffineCofactor T hu]

/-- Every explicit Runge–Kutta method preserves an affine second integral with constant cofactor
`lam` as a discrete second integral with constant discrete cofactor
`(T.stabilityFunction ((h * lam : ℝ) : ℂ)).re`. -/
theorem isDiscreteSecondIntegral_explicitStep_const_cofactor {T : ButcherTableau s}
    (hT : T.IsExplicit) (f : (Fin n → ℝ) → (Fin n → ℝ))
    {p : Fin n → ℝ} {r lam : ℝ}
    (hp : IsSecondIntegral f (affineForm p r) (fun _ ↦ lam)) (h : ℝ) :
    IsDiscreteSecondIntegral (T.explicitStep f h) (affineForm p r)
      (fun _ ↦ (T.stabilityFunction ((h * lam : ℝ) : ℂ)).re) := by
  have hu : IsUnit (1 - (h * lam) • T.matrix).det := by
    rw [← discreteCofactorPencil_const, det_discreteCofactorPencil_of_isExplicit hT]
    exact isUnit_one
  rw [isDiscreteSecondIntegral_iff]
  intro x
  rw [explicitStep_apply]
  exact stageOut_affineForm_eq_stabilityFunction_re T hp
    (T.isStageSolution_explicitStages hT f h x) hu

/-- **Appendix A (``) Matrix-Pencil Derivation on Dahlquist's Test ODE**: for the linear
test vector field `f x = lam • x` on `Fin n → ℝ`, any stage solution `hY` with nonsingular
`P = I_s - (h * lam) • A` has stage vectors `g i = ((P⁻¹ *ᵥ 1) i) • x` and step output
`T.stageOut (fun x ↦ lam • x) h x g = (T.stabilityFunction ((h * lam : ℝ) : ℂ)).re • x`. -/
theorem linear_test_stageOut_eq_stabilityFunction (T : ButcherTableau s) (lam h : ℝ)
    (x : Fin n → ℝ) (g : Fin s → Fin n → ℝ)
    (hY : T.IsStageSolution (fun y : Fin n → ℝ ↦ lam • y) h x g)
    (hu : IsUnit (1 - (h * lam) • T.matrix).det) :
    (∀ i : Fin s, g i = (((1 - (h * lam) • T.matrix)⁻¹ *ᵥ (1 : Fin s → ℝ)) i) • x) ∧
      T.stageOut (fun y : Fin n → ℝ ↦ lam • y) h x g =
        (T.stabilityFunction ((h * lam : ℝ) : ℂ)).re • x := by
  let P : Matrix (Fin s) (Fin s) ℝ := 1 - (h * lam) • T.matrix
  have hg : ∀ i : Fin s, g i = ((P⁻¹ *ᵥ (1 : Fin s → ℝ)) i) • x := by
    intro i
    ext k
    let u : Fin s → ℝ := fun j ↦ g j k
    have hPu : P *ᵥ u = x k • (1 : Fin s → ℝ) := by
      ext m
      have hm := congrFun (isStageSolution_iff_forall.mp hY m).symm k
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hm
      change (∑ j : Fin s, P m j * u j) = x k * 1
      simp only [P, u, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      have hmul : (∑ j : Fin s, h * lam * T.matrix m j * g j k) =
          h * ∑ j : Fin s, T.matrix m j * (lam * g j k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul]; linarith
    have hu_eq : u = x k • (P⁻¹ *ᵥ (1 : Fin s → ℝ)) := by
      have hmul := congrArg (P⁻¹ *ᵥ ·) hPu
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hu, Matrix.one_mulVec,
        Matrix.mulVec_smul] at hmul
    have hui := congrFun hu_eq i
    simpa [u, Pi.smul_apply, smul_eq_mul, mul_comm] using hui
  refine ⟨hg, ?_⟩
  rw [stageOut_apply, re_stabilityFunction_ofReal_eq_discreteAffineCofactor T hu,
    discreteAffineCofactor_const]
  ext k
  simp only [hg, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, dotProduct]
  have hsum : (∑ i : Fin s, T.weights i * (lam * (((P⁻¹ *ᵥ 1) i) * x k))) =
      (lam * ∑ i : Fin s, T.weights i * (P⁻¹ *ᵥ 1) i) * x k := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

end StabilityFunctionCofactor

/-! ### General Continuum Limit of the Discrete Affine Cofactor -/

section DiscreteCofactorContinuumLimit
variable {s n : ℕ}

private lemma continuous_explicitStages_step (T : ButcherTableau s)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : Continuous f) (x : Fin n → ℝ) (i : Fin s) :
    Continuous (fun h : ℝ ↦ T.explicitStages f h x i) := by
  obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hfun : (fun h : ℝ ↦ T.explicitStages f h x ⟨m, hm⟩) =
        fun h : ℝ ↦ x + h • ∑ j : Fin s,
          if j.1 < m then T.matrix ⟨m, hm⟩ j • f (T.explicitStages f h x j) else 0 :=
      funext fun h ↦ T.explicitStages_apply f h x ⟨m, hm⟩
    rw [hfun]
    have hterm : ∀ j : Fin s, Continuous fun h : ℝ ↦
        if j.1 < m then T.matrix ⟨m, hm⟩ j • f (T.explicitStages f h x j) else 0 := by
      intro j
      by_cases hj : j.1 < m
      · simp only [hj, ↓reduceIte]
        exact (hf.comp (ih j.1 hj (lt_trans hj hm))).const_smul (T.matrix ⟨m, hm⟩ j)
      · simp only [hj, ↓reduceIte]
        exact continuous_const
    have hsum : Continuous fun h : ℝ ↦
        ∑ j : Fin s,
          if j.1 < m then T.matrix ⟨m, hm⟩ j • f (T.explicitStages f h x j) else 0 := by
      induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
      | empty => simpa only [Finset.sum_empty] using continuous_const
      | cons a S _ ihS => simpa only [Finset.sum_cons, Pi.add_def] using (hterm a).add ihS
    exact continuous_const.add (continuous_id.smul hsum)

/-- **General Continuum Limit of the Discrete Affine Cofactor**: for any explicit order-1
Runge–Kutta method (`∑ i, T.weights i = 1`) and continuous vector field `f` and cofactor `c`,
the scaled discrete affine cofactor `(cTilde(x) - 1) / h` converges to `c(x)` as `h → 0`
(`h ≠ 0`). -/
theorem tendsto_discreteAffineCofactor_sub_one_div {T : ButcherTableau s}
    (hT : T.IsExplicit) (hOrd : T.IsOrderOne)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : Continuous f)
    {c : (Fin n → ℝ) → ℝ} (hc : Continuous c) (x : Fin n → ℝ) :
    Filter.Tendsto
      (fun h : ℝ ↦
        (discreteAffineCofactor T h (fun i ↦ c (T.explicitStages f h x i)) - 1) / h)
      (𝓝[≠] 0) (𝓝 (c x)) := by
  let cVals : ℝ → Fin s → ℝ := fun h i ↦ c (T.explicitStages f h x i)
  have hcVals_cont : Continuous cVals :=
    continuous_pi fun i ↦ hc.comp (continuous_explicitStages_step T hf x i)
  have hcVals_zero : cVals 0 = fun _ ↦ c x := by
    ext i
    simp [cVals, T.explicitStages_zero_step]
  let P : ℝ → Matrix (Fin s) (Fin s) ℝ := fun h ↦ discreteCofactorPencil T h (cVals h)
  have hP_cont : Continuous P := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [P, discreteCofactorPencil_apply]
    exact continuous_const.sub
      (continuous_id.mul (continuous_const.mul ((continuous_apply j).comp hcVals_cont)))
  have hP_zero : P 0 = 1 := discreteCofactorPencil_zero T (cVals 0)
  have hPinv_cont : ContinuousAt (fun h : ℝ ↦ (P h)⁻¹) 0 := by
    have hmat_inv : ContinuousAt Inv.inv (P 0) := by
      refine continuousAt_matrix_inv _ ?_
      rw [det_discreteCofactorPencil_of_isExplicit hT, Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero
    exact hmat_inv.comp (x := (0 : ℝ)) hP_cont.continuousAt
  have hvec_cont : ContinuousAt (fun h : ℝ ↦ (P h)⁻¹ *ᵥ (1 : Fin s → ℝ)) 0 :=
    (continuous_id.matrix_mulVec continuous_const).continuousAt.comp hPinv_cont
  let g : ℝ → ℝ := fun h ↦
    dotProduct T.weights (Matrix.diagonal (cVals h) *ᵥ ((P h)⁻¹ *ᵥ 1))
  have hg_eq : g = fun h ↦ ∑ i : Fin s, T.weights i * (cVals h i * ((P h)⁻¹ *ᵥ 1) i) := by
    ext h
    simp [g, dotProduct, Matrix.mulVec_diagonal]
  have hg_cont : ContinuousAt g 0 := by
    rw [hg_eq]
    have hterm : ∀ i : Fin s,
        ContinuousAt (fun h : ℝ ↦ T.weights i * (cVals h i * ((P h)⁻¹ *ᵥ 1) i)) 0 := fun i ↦
      continuousAt_const.mul
        (((continuous_apply i).comp hcVals_cont).continuousAt.mul
          ((continuous_apply i).continuousAt.comp hvec_cont))
    induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
    | empty => simpa only [Finset.sum_empty] using continuousAt_const
    | cons a S _ ihS => simpa only [Finset.sum_cons, Pi.add_def] using (hterm a).add ihS
  have hg0 : g 0 = c x := by
    rw [hg_eq]
    simp only [hcVals_zero, hP_zero, inv_one, Matrix.one_mulVec, Pi.one_apply, mul_one]
    rw [← Finset.sum_mul, isOrderOne_iff.mp hOrd, one_mul]
  have hg_tend : Filter.Tendsto g (𝓝[≠] 0) (𝓝 (c x)) :=
    (hg0 ▸ hg_cont.tendsto).mono_left nhdsWithin_le_nhds
  refine hg_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh0
  dsimp only [g, P, cVals]
  rw [discreteAffineCofactor_def, add_sub_cancel_left, mul_div_cancel_left₀ _ hh0]

end DiscreteCofactorContinuumLimit

/-! ### Preservation of Modified Non-Rational First Integrals and Continuum Limit -/

section NonRationalIntegrals
variable {s n : ℕ}

/-- **Continuous Non-Rational First Integral**: if `p₁ = affineForm q₁ r₁` and
`p₂ = affineForm q₂ r₂` are affine second integrals of `f` with constant cofactors `c₁, c₂`
(`c₁ ≠ 0`), then `H(x) = p₁(x)^(c₂/c₁) / p₂(x)` is a continuous first integral of `f` on
`{x | 0 < p₁ x ∧ p₂ x ≠ 0}`. -/
theorem isFirstIntegralOn_rpow_div_of_const_cofactor {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {q₁ q₂ : Fin n → ℝ} {r₁ r₂ c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0)
    (hp₁ : IsSecondIntegral f (affineForm q₁ r₁) (fun _ ↦ c₁))
    (hp₂ : IsSecondIntegral f (affineForm q₂ r₂) (fun _ ↦ c₂)) :
    let σ : ℝ := c₂ / c₁
    IsFirstIntegralOn {x : Fin n → ℝ | 0 < affineForm q₁ r₁ x ∧ affineForm q₂ r₂ x ≠ 0} f
      (fun x ↦ (affineForm q₁ r₁ x) ^ σ / affineForm q₂ r₂ x) := by
  intro σ
  have hderiv : ∀ x : Fin n → ℝ, 0 < affineForm q₁ r₁ x → affineForm q₂ r₂ x ≠ 0 →
      HasFDerivAt (fun y : Fin n → ℝ ↦ (affineForm q₁ r₁ y) ^ σ / affineForm q₂ r₂ y)
        (((affineForm q₂ r₂ x)⁻¹ •
            ((σ * (affineForm q₁ r₁ x) ^ (σ - 1)) •
              (fderiv ℝ (affineForm q₁ r₁) x))) +
          ((affineForm q₁ r₁ x) ^ σ •
            ((ContinuousLinearMap.toSpanSingleton ℝ (-((affineForm q₂ r₂ x) ^ 2)⁻¹)).comp
              (fderiv ℝ (affineForm q₂ r₂) x)))) x := by
    intro x hx₁ hx₂
    have hd₁ : HasFDerivAt (fun y : Fin n → ℝ ↦ (affineForm q₁ r₁ y) ^ σ)
        ((σ * (affineForm q₁ r₁ x) ^ (σ - 1)) • fderiv ℝ (affineForm q₁ r₁) x) x :=
      ((differentiable_affineForm q₁ r₁ x).hasFDerivAt.rpow_const (Or.inl hx₁.ne')).congr_fderiv
        (by ext v; simp [mul_comm])
    have hd₂ : HasFDerivAt (fun y : Fin n → ℝ ↦ (affineForm q₂ r₂ y)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-((affineForm q₂ r₂ x) ^ 2)⁻¹)).comp
          (fderiv ℝ (affineForm q₂ r₂) x)) x :=
      (hasFDerivAt_inv hx₂).comp x (differentiable_affineForm q₂ r₂ x).hasFDerivAt
    have hfn : (fun y : Fin n → ℝ ↦ (affineForm q₁ r₁ y) ^ σ / affineForm q₂ r₂ y) =
        fun y ↦ (affineForm q₁ r₁ y) ^ σ * (affineForm q₂ r₂ y)⁻¹ :=
      funext fun _ ↦ div_eq_mul_inv _ _
    rw [hfn]
    simpa [add_comm] using hd₁.fun_mul hd₂
  refine ⟨fun x hx ↦ (hderiv x hx.1 hx.2).differentiableAt, fun x hx ↦ ?_⟩
  rw [(hderiv x hx.1 hx.2).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    hp₁.fderiv_apply x, hp₂.fderiv_apply x]
  have hpow : (affineForm q₁ r₁ x) ^ (σ - 1) * (affineForm q₁ r₁ x) =
      (affineForm q₁ r₁ x) ^ σ := by
    have h1 : (affineForm q₁ r₁ x) ^ (σ - 1) * (affineForm q₁ r₁ x) ^ (1 : ℝ) =
        (affineForm q₁ r₁ x) ^ (σ - 1 + 1) :=
      (Real.rpow_add hx.1 (σ - 1) 1).symm
    simpa [sub_add_cancel] using h1
  have hx₂ : affineForm q₂ r₂ x ≠ 0 := hx.2
  have hσc : σ * c₁ = c₂ := div_mul_cancel₀ c₂ hc₁
  calc (affineForm q₂ r₂ x)⁻¹ * (σ * (affineForm q₁ r₁ x) ^ (σ - 1) * (c₁ * affineForm q₁ r₁ x)) +
        (affineForm q₁ r₁ x) ^ σ * (c₂ * affineForm q₂ r₂ x * -((affineForm q₂ r₂ x) ^ 2)⁻¹)
      = (affineForm q₂ r₂ x)⁻¹ * ((σ * c₁) * ((affineForm q₁ r₁ x) ^ (σ - 1) *
          affineForm q₁ r₁ x)) +
        (affineForm q₁ r₁ x) ^ σ * (c₂ * affineForm q₂ r₂ x * -((affineForm q₂ r₂ x) ^ 2)⁻¹) := by
        ring
    _ = (affineForm q₂ r₂ x)⁻¹ * (c₂ * (affineForm q₁ r₁ x) ^ σ) +
        (affineForm q₁ r₁ x) ^ σ * (c₂ * affineForm q₂ r₂ x * -((affineForm q₂ r₂ x) ^ 2)⁻¹) := by
        rw [hσc, hpow]
    _ = 0 := by field_simp [hx₂]; ring

/-- **Preservation of Modified Non-Rational Integrals (``)**:
if `p₁ = affineForm q₁ r₁` and `p₂ = affineForm q₂ r₂` are affine second integrals of `f` with
constant cofactors `c₁, c₂`, then for any Runge–Kutta stage solution `hY` with `R₁ = R(h c₁) > 0`,
`R₁ ≠ 1`, `R₂ = R(h c₂) > 0`, and `σTilde = Real.log R₂ / Real.log R₁`, the step preserves both
the domain `{x | 0 < p₁ x ∧ p₂ x ≠ 0}` and the modified non-rational integral
`p₁(x)^σTilde / p₂(x)`. -/
theorem stageOut_rpow_div_preserved (T : ButcherTableau s) {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {q₁ q₂ : Fin n → ℝ} {r₁ r₂ c₁ c₂ h : ℝ}
    (hp₁ : IsSecondIntegral f (affineForm q₁ r₁) (fun _ ↦ c₁))
    (hp₂ : IsSecondIntegral f (affineForm q₂ r₂) (fun _ ↦ c₂))
    (hu₁ : IsUnit (1 - (h * c₁) • T.matrix).det)
    (hu₂ : IsUnit (1 - (h * c₂) • T.matrix).det)
    (hR₁_pos : 0 < (T.stabilityFunction ((h * c₁ : ℝ) : ℂ)).re)
    (hR₁_ne : (T.stabilityFunction ((h * c₁ : ℝ) : ℂ)).re ≠ 1)
    (hR₂_pos : 0 < (T.stabilityFunction ((h * c₂ : ℝ) : ℂ)).re)
    {x : Fin n → ℝ} (hx₁ : 0 < affineForm q₁ r₁ x) (hx₂ : affineForm q₂ r₂ x ≠ 0)
    {g : Fin s → Fin n → ℝ} (hY : T.IsStageSolution f h x g) :
    let R₁ : ℝ := (T.stabilityFunction ((h * c₁ : ℝ) : ℂ)).re
    let R₂ : ℝ := (T.stabilityFunction ((h * c₂ : ℝ) : ℂ)).re
    let σTilde : ℝ := Real.log R₂ / Real.log R₁
    0 < affineForm q₁ r₁ (T.stageOut f h x g) ∧
      affineForm q₂ r₂ (T.stageOut f h x g) ≠ 0 ∧
      (affineForm q₁ r₁ (T.stageOut f h x g)) ^ σTilde /
          affineForm q₂ r₂ (T.stageOut f h x g) =
        (affineForm q₁ r₁ x) ^ σTilde / affineForm q₂ r₂ x := by
  intro R₁ R₂ σTilde
  have hp₁' : affineForm q₁ r₁ (T.stageOut f h x g) = R₁ * affineForm q₁ r₁ x :=
    stageOut_affineForm_eq_stabilityFunction_re T hp₁ hY hu₁
  have hp₂' : affineForm q₂ r₂ (T.stageOut f h x g) = R₂ * affineForm q₂ r₂ x :=
    stageOut_affineForm_eq_stabilityFunction_re T hp₂ hY hu₂
  have hlog₁ : Real.log R₁ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hR₁_pos hR₁_ne
  have hR₁_pow : R₁ ^ σTilde = R₂ := by
    rw [Real.rpow_def_of_pos hR₁_pos]
    dsimp only [σTilde]
    rw [mul_div_cancel₀ _ hlog₁, Real.exp_log hR₂_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [hp₁']
    exact mul_pos hR₁_pos hx₁
  · rw [hp₂']
    exact mul_ne_zero hR₂_pos.ne' hx₂
  · rw [hp₁', hp₂', Real.mul_rpow hR₁_pos.le hx₁.le, hR₁_pow, mul_div_mul_left _ _ hR₂_pos.ne']

/-- Explicit Runge–Kutta specialization of `stageOut_rpow_div_preserved`. -/
theorem isDiscreteFirstIntegralOn_explicitStep_rpow_div {T : ButcherTableau s}
    (hT : T.IsExplicit) (f : (Fin n → ℝ) → (Fin n → ℝ))
    {q₁ q₂ : Fin n → ℝ} {r₁ r₂ c₁ c₂ : ℝ}
    (hp₁ : IsSecondIntegral f (affineForm q₁ r₁) (fun _ ↦ c₁))
    (hp₂ : IsSecondIntegral f (affineForm q₂ r₂) (fun _ ↦ c₂))
    {h : ℝ}
    (hR₁_pos : 0 < (T.stabilityFunction ((h * c₁ : ℝ) : ℂ)).re)
    (hR₁_ne : (T.stabilityFunction ((h * c₁ : ℝ) : ℂ)).re ≠ 1)
    (hR₂_pos : 0 < (T.stabilityFunction ((h * c₂ : ℝ) : ℂ)).re) :
    let R₁ : ℝ := (T.stabilityFunction ((h * c₁ : ℝ) : ℂ)).re
    let R₂ : ℝ := (T.stabilityFunction ((h * c₂ : ℝ) : ℂ)).re
    let σTilde : ℝ := Real.log R₂ / Real.log R₁
    IsDiscreteFirstIntegralOn {x : Fin n → ℝ | 0 < affineForm q₁ r₁ x ∧ affineForm q₂ r₂ x ≠ 0}
      (T.explicitStep f h) (fun x ↦ (affineForm q₁ r₁ x) ^ σTilde / affineForm q₂ r₂ x) := by
  intro R₁ R₂ σTilde x hx
  have hu₁ : IsUnit (1 - (h * c₁) • T.matrix).det := by
    rw [← discreteCofactorPencil_const, det_discreteCofactorPencil_of_isExplicit hT]
    exact isUnit_one
  have hu₂ : IsUnit (1 - (h * c₂) • T.matrix).det := by
    rw [← discreteCofactorPencil_const, det_discreteCofactorPencil_of_isExplicit hT]
    exact isUnit_one
  rw [explicitStep_apply]
  exact (stageOut_rpow_div_preserved T hp₁ hp₂ hu₁ hu₂ hR₁_pos hR₁_ne hR₂_pos hx.1 hx.2
    (T.isStageSolution_explicitStages hT f h x)).2.2

private lemma hasDerivAt_re_stabilityFunction_mul (T : ButcherTableau s) (c : ℝ) :
    HasDerivAt (fun h : ℝ ↦ (T.stabilityFunction ((h * c : ℝ) : ℂ)).re)
      (c * ∑ i : Fin s, T.weights i) 0 := by
  have hcont_pen : Continuous fun h : ℝ ↦ T.stabilityPencil ((h * c : ℝ) : ℂ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [stabilityPencil_apply]
    exact continuous_const.sub
      ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)
  have hpen0 : T.stabilityPencil (((0 : ℝ) * c : ℝ) : ℂ) = 1 := by
    simp [T.stabilityPencil_zero]
  have hinv_cont : ContinuousAt
      (fun h : ℝ ↦ (T.stabilityPencil ((h * c : ℝ) : ℂ))⁻¹ *ᵥ (1 : Fin s → ℂ)) 0 := by
    have hmat_inv : ContinuousAt Inv.inv (T.stabilityPencil (((0 : ℝ) * c : ℝ) : ℂ)) := by
      refine continuousAt_matrix_inv _ ?_
      rw [hpen0, Matrix.det_one, Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero
    exact (continuous_id.matrix_mulVec continuous_const).continuousAt.comp
      (hmat_inv.comp (x := (0 : ℝ)) hcont_pen.continuousAt)
  have hdet_nhds : ∀ᶠ h : ℝ in 𝓝 0, (T.stabilityPencil ((h * c : ℝ) : ℂ)).det ≠ 0 := by
    have hdet_cont : Continuous fun h : ℝ ↦ (T.stabilityPencil ((h * c : ℝ) : ℂ)).det :=
      hcont_pen.matrix_det
    refine hdet_cont.continuousAt.eventually_ne ?_
    rw [hpen0, Matrix.det_one]
    exact one_ne_zero
  let g : ℝ → ℂ := fun h ↦
    (c : ℂ) * dotProduct T.complexWeights ((T.stabilityPencil ((h * c : ℝ) : ℂ))⁻¹ *ᵥ 1)
  have hg_cont : ContinuousAt g 0 := by
    dsimp only [g, dotProduct]
    have hsum_cont : Continuous fun v : Fin s → ℂ ↦ ∑ i : Fin s, T.complexWeights i * v i := by
      fun_prop
    exact continuousAt_const.mul (hsum_cont.continuousAt.comp hinv_cont)
  have hg0 : g 0 = (c : ℂ) * ∑ i : Fin s, (T.weights i : ℂ) := by
    simp [g, inv_one, Matrix.one_mulVec, dotProduct, complexWeights_apply]
  have hg_tend : Filter.Tendsto g (𝓝 0) (𝓝 ((c : ℂ) * ∑ i : Fin s, (T.weights i : ℂ))) :=
    hg0 ▸ hg_cont.tendsto
  have hhasDerivℂ : HasDerivAt (fun h : ℝ ↦ T.stabilityFunction ((h * c : ℝ) : ℂ))
      ((c : ℂ) * ∑ i : Fin s, (T.weights i : ℂ)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0,
        slope (fun t : ℝ ↦ T.stabilityFunction ((t * c : ℝ) : ℂ)) 0 h = g h := by
      filter_upwards [nhdsWithin_le_nhds hdet_nhds, self_mem_nhdsWithin] with h hdet hh0
      have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0
      rw [slope_def_module, sub_zero, zero_mul, Complex.ofReal_zero, T.stabilityFunction_zero,
        T.stabilityFunction_of_det_ne_zero hdet, add_sub_cancel_left]
      dsimp only [g]
      rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, mul_assoc,
        inv_mul_cancel_left₀ hh_ne]
    refine (hg_tend.mono_left nhdsWithin_le_nhds).congr' ?_
    · filter_upwards [hev] with h hh; exact hh.symm
  have hre : HasDerivAt (fun h : ℝ ↦ (T.stabilityFunction ((h * c : ℝ) : ℂ)).re)
      (((c : ℂ) * ∑ i : Fin s, (T.weights i : ℂ)).re) 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hhasDerivℂ
  simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum] using hre

private lemma hasDerivAt_log_re_stabilityFunction (T : ButcherTableau s) (c : ℝ) :
    HasDerivAt (fun h : ℝ ↦ Real.log (T.stabilityFunction ((h * c : ℝ) : ℂ)).re)
      (c * ∑ i : Fin s, T.weights i) 0 := by
  have h0 : (T.stabilityFunction (((0 : ℝ) * c : ℝ) : ℂ)).re = 1 := by
    simp
  have hlog : HasDerivAt Real.log (1 : ℝ)⁻¹ ((T.stabilityFunction (((0 : ℝ) * c : ℝ) : ℂ)).re) := by
    rw [h0]
    exact Real.hasDerivAt_log one_ne_zero
  have hcomp : HasDerivAt (fun h : ℝ ↦ Real.log (T.stabilityFunction ((h * c : ℝ) : ℂ)).re)
      ((1 : ℝ)⁻¹ * (c * ∑ i : Fin s, T.weights i)) 0 := by
    exact hlog.comp 0 (hasDerivAt_re_stabilityFunction_mul T c)
  rwa [inv_one, one_mul] at hcomp

/-- **Continuum Limit of the Modified Exponent (``)**: for any order-1
Runge–Kutta Butcher tableau (`∑ i, T.weights i = 1`) and `c₁ ≠ 0`, the modified exponent
`σTilde(h) = Real.log (R(h c₂)).re / Real.log (R(h c₁)).re` converges to `c₂ / c₁` as `h → 0`
(`h ≠ 0`). -/
theorem tendsto_modifiedExponent_zero {T : ButcherTableau s} (hT : T.IsOrderOne)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) :
    Filter.Tendsto
      (fun h : ℝ ↦
        Real.log (T.stabilityFunction ((h * c₂ : ℝ) : ℂ)).re /
          Real.log (T.stabilityFunction ((h * c₁ : ℝ) : ℂ)).re)
      (𝓝[≠] 0) (𝓝 (c₂ / c₁)) := by
  have hb : ∑ i : Fin s, T.weights i = 1 := isOrderOne_iff.mp hT
  have hd₁ :
      HasDerivAt (fun h : ℝ ↦ Real.log (T.stabilityFunction ((h * c₁ : ℝ) : ℂ)).re) c₁ 0 := by
    have h := hasDerivAt_log_re_stabilityFunction T c₁
    rwa [hb, mul_one] at h
  have hd₂ :
      HasDerivAt (fun h : ℝ ↦ Real.log (T.stabilityFunction ((h * c₂ : ℝ) : ℂ)).re) c₂ 0 := by
    have h := hasDerivAt_log_re_stabilityFunction T c₂
    rwa [hb, mul_one] at h
  have hval₁ : Real.log (T.stabilityFunction (((0 : ℝ) * c₁ : ℝ) : ℂ)).re = 0 := by
    simp
  have hval₂ : Real.log (T.stabilityFunction (((0 : ℝ) * c₂ : ℝ) : ℂ)).re = 0 := by
    simp
  have hs₁ : Filter.Tendsto
      (fun h : ℝ ↦ Real.log (T.stabilityFunction ((h * c₁ : ℝ) : ℂ)).re / h) (𝓝[≠] 0) (𝓝 c₁) := by
    simpa [hval₁, smul_eq_mul, div_eq_inv_mul] using hd₁.tendsto_slope_zero
  have hs₂ : Filter.Tendsto
      (fun h : ℝ ↦ Real.log (T.stabilityFunction ((h * c₂ : ℝ) : ℂ)).re / h) (𝓝[≠] 0) (𝓝 c₂) := by
    simpa [hval₂, smul_eq_mul, div_eq_inv_mul] using hd₂.tendsto_slope_zero
  have hdiv := hs₂.div hs₁ hc₁
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh0
  simp only [Pi.div_apply, div_div_div_cancel_right₀ hh0]

/-- **Pointwise Continuum Limit of the Modified Non-Rational Integral**: for any order-1
Runge–Kutta Butcher tableau, `c₁ ≠ 0`, and `x` with `0 < affineForm q₁ r₁ x`, the modified
non-rational integral `p₁(x)^σTilde(h) / p₂(x)` converges pointwise to `p₁(x)^(c₂ / c₁) / p₂(x)`
as `h → 0` (`h ≠ 0`). -/
theorem tendsto_modifiedIntegral_zero {T : ButcherTableau s} (hT : T.IsOrderOne)
    {q₁ q₂ : Fin n → ℝ} {r₁ r₂ c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0)
    {x : Fin n → ℝ} (hx₁ : 0 < affineForm q₁ r₁ x) :
    Filter.Tendsto
      (fun h : ℝ ↦
        (affineForm q₁ r₁ x) ^
            (Real.log (T.stabilityFunction ((h * c₂ : ℝ) : ℂ)).re /
              Real.log (T.stabilityFunction ((h * c₁ : ℝ) : ℂ)).re) /
          affineForm q₂ r₂ x)
      (𝓝[≠] 0)
      (𝓝 ((affineForm q₁ r₁ x) ^ (c₂ / c₁) / affineForm q₂ r₂ x)) := by
  have hpow :
      ContinuousAt (fun t : ℝ ↦ (affineForm q₁ r₁ x) ^ t / affineForm q₂ r₂ x) (c₂ / c₁) :=
    (Real.continuousAt_const_rpow hx₁.ne').div_const (affineForm q₂ r₂ x)
  exact hpow.tendsto.comp (tendsto_modifiedExponent_zero hT hc₁)

/-- Unconditional non-vacuity witness for `stageOut_rpow_div_preserved` using the explicit
forward Euler tableau at step size `h = 1` on `f(x₀, x₁) = (x₀, 2 x₁)` with `p₁(x) = x₀`
(`c₁ = 1`), `p₂(x) = x₁` (`c₂ = 2`), and `x = (2, 3)`. -/
theorem stageOut_rpow_div_preserved_nonvacuous :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ ![y 0, 2 * y 1]
    let q₁ : Fin 2 → ℝ := ![1, 0]
    let q₂ : Fin 2 → ℝ := ![0, 1]
    let x : Fin 2 → ℝ := ![2, 3]
    let g : Fin 1 → Fin 2 → ℝ := forwardEulerTableau.explicitStages f 1 x
    let R₁ : ℝ := (forwardEulerTableau.stabilityFunction ((1 * 1 : ℝ) : ℂ)).re
    let R₂ : ℝ := (forwardEulerTableau.stabilityFunction ((1 * 2 : ℝ) : ℂ)).re
    let σTilde : ℝ := Real.log R₂ / Real.log R₁
    IsSecondIntegral f (affineForm q₁ 0) (fun _ ↦ 1) ∧
      IsSecondIntegral f (affineForm q₂ 0) (fun _ ↦ 2) ∧
      IsUnit (1 - (1 * 1 : ℝ) • forwardEulerTableau.matrix).det ∧
      IsUnit (1 - (1 * 2 : ℝ) • forwardEulerTableau.matrix).det ∧
      0 < R₁ ∧ R₁ ≠ 1 ∧ 0 < R₂ ∧
      0 < affineForm q₁ 0 x ∧ affineForm q₂ 0 x ≠ 0 ∧
      forwardEulerTableau.IsStageSolution f 1 x g ∧
      0 < affineForm q₁ 0 (forwardEulerTableau.stageOut f 1 x g) ∧
      affineForm q₂ 0 (forwardEulerTableau.stageOut f 1 x g) ≠ 0 ∧
      (affineForm q₁ 0 (forwardEulerTableau.stageOut f 1 x g)) ^ σTilde /
          affineForm q₂ 0 (forwardEulerTableau.stageOut f 1 x g) =
        (affineForm q₁ 0 x) ^ σTilde / affineForm q₂ 0 x := by
  intro f q₁ q₂ x g R₁ R₂ σTilde
  have hp₁ : IsSecondIntegral f (affineForm q₁ 0) (fun _ ↦ 1) := by
    rw [isSecondIntegral_affineForm_iff]
    intro y
    simp [f, q₁, dotProduct, Fin.sum_univ_two]
  have hp₂ : IsSecondIntegral f (affineForm q₂ 0) (fun _ ↦ 2) := by
    rw [isSecondIntegral_affineForm_iff]
    intro y
    simp [f, q₂, dotProduct, Fin.sum_univ_two]
  have hu₁ : IsUnit (1 - (1 * 1 : ℝ) • forwardEulerTableau.matrix).det := by
    rw [← discreteCofactorPencil_const,
      det_discreteCofactorPencil_of_isExplicit forwardEulerTableau_isExplicit]
    exact isUnit_one
  have hu₂ : IsUnit (1 - (1 * 2 : ℝ) • forwardEulerTableau.matrix).det := by
    rw [← discreteCofactorPencil_const,
      det_discreteCofactorPencil_of_isExplicit forwardEulerTableau_isExplicit]
    exact isUnit_one
  have hR₁_eq : R₁ = 2 := by
    dsimp only [R₁]
    rw [re_stabilityFunction_ofReal_eq_discreteAffineCofactor forwardEulerTableau hu₁,
      discreteAffineCofactor_const]
    have hmat : (1 - (1 * 1 : ℝ) • forwardEulerTableau.matrix) = 1 := by
      ext i j
      simp [forwardEulerTableau_matrix_apply]
    rw [hmat, inv_one, Matrix.one_mulVec]
    simp [dotProduct, forwardEulerTableau_weights_apply]
    norm_num
  have hR₂_eq : R₂ = 3 := by
    dsimp only [R₂]
    rw [re_stabilityFunction_ofReal_eq_discreteAffineCofactor forwardEulerTableau hu₂,
      discreteAffineCofactor_const]
    have hmat : (1 - (1 * 2 : ℝ) • forwardEulerTableau.matrix) = 1 := by
      ext i j
      simp [forwardEulerTableau_matrix_apply]
    rw [hmat, inv_one, Matrix.one_mulVec]
    simp [dotProduct, forwardEulerTableau_weights_apply]
    norm_num
  have hR₁_pos : 0 < R₁ := by rw [hR₁_eq]; norm_num
  have hR₁_ne : R₁ ≠ 1 := by rw [hR₁_eq]; norm_num
  have hR₂_pos : 0 < R₂ := by rw [hR₂_eq]; norm_num
  have hx₁ : 0 < affineForm q₁ 0 x := by
    norm_num [affineForm_apply, dotProduct, Fin.sum_univ_two, q₁, x]
  have hx₂ : affineForm q₂ 0 x ≠ 0 := by
    norm_num [affineForm_apply, dotProduct, Fin.sum_univ_two, q₂, x]
  have hY : forwardEulerTableau.IsStageSolution f 1 x g :=
    forwardEulerTableau.isStageSolution_explicitStages forwardEulerTableau_isExplicit f 1 x
  have hpres := stageOut_rpow_div_preserved forwardEulerTableau hp₁ hp₂ hu₁ hu₂
    hR₁_pos hR₁_ne hR₂_pos hx₁ hx₂ hY
  exact ⟨hp₁, hp₂, hu₁, hu₂, hR₁_pos, hR₁_ne, hR₂_pos, hx₁, hx₂, hY, hpres⟩

end NonRationalIntegrals

end Papers.arxiv_2105_10929
