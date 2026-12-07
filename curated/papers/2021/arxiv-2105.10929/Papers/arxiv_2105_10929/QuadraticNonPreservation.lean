module

/- Source paper attribution (adapted work):
   Adapted from: Benjamin K Tapley, "On the preservation of second integrals by Runge-Kutta
   methods", arXiv:2105.10929 (v1), https://arxiv.org/abs/2105.10929.
   Copyright (c) 2021 Benjamin K Tapley, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_10929.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Quadratic Form Expansions and General Non-Preservation by Runge–Kutta Methods

This module formalizes Section 2 of Tapley (`arXiv:2105.10929v1`) on quadratic second integrals
and their general non-preservation by Runge–Kutta methods: exact quadratic stage and step
expansions, the coefficient-vanishing characterization, irreducibility of the homogeneous light-cone
quadratic polynomial `X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2`, preservation of reducible products of affine
second integrals, a non-degenerate counterexample to the literal universal-ODE reading, and the
sharp general non-preservation theorem for every Butcher tableau with nonzero weight sum.

## Main declarations

- `Papers.arxiv_2105_10929.quadForm`, `Papers.arxiv_2105_10929.hasFDerivAt_quadForm`,
  `Papers.arxiv_2105_10929.fderiv_quadForm_apply`,
  `Papers.arxiv_2105_10929.isSecondIntegral_quadForm_iff`,
  `Papers.arxiv_2105_10929.isDiscreteSecondIntegral_affineForm_mul`,
  `Papers.arxiv_2105_10929.isDiscreteSecondIntegral_forwardEuler_rayQuadField_quadForm`:
  real matrix quadratic forms, their Fréchet derivatives and second-integral characterization,
  product-of-affines preservation, and quadratic-form preservation by forward Euler on
  `rayQuadField`.
- `Papers.arxiv_2105_10929.quadStageTensor`,
  `Papers.arxiv_2105_10929.quadStageRemainderVec`,
  `Papers.arxiv_2105_10929.quadForm_stageOut_eq_sum_stage`,
  `Papers.arxiv_2105_10929.quadForm_stage_expansion`,
  `Papers.arxiv_2105_10929.quadForm_stageOut_cofactor_expansion`,
  `Papers.arxiv_2105_10929.burrageButcher_and_quadStageTensor_eq_zero_iff`,
  `Papers.arxiv_2105_10929.quadForm_vecMulVec_stageOut`: exact quadratic stage and step
  expansions, coefficient-vanishing equivalence, and rank-one quadratic preservation.
- `Papers.arxiv_2105_10929.lightConeQuad`, `Papers.arxiv_2105_10929.totalDegree_lightConeQuad`,
  `Papers.arxiv_2105_10929.irreducible_lightConeQuad`, `Papers.arxiv_2105_10929.rayQuadField`,
  `Papers.arxiv_2105_10929.isDarbouxPolynomial_rayQuadField_lightConeQuad`: irreducibility of
  the 3-variable light-cone quadratic polynomial and the nonlinear Darboux counterexample field.
- `Papers.arxiv_2105_10929.forwardEulerTableau_preserves_lightConeQuad`,
  `Papers.arxiv_2105_10929.exists_forwardEuler_irreducible_quad_preserved`,
  `Papers.arxiv_2105_10929.not_forall_preserves_lightConeQuad`,
  `Papers.arxiv_2105_10929.isOrderOne_not_forall_preserves_lightConeQuad`,
  `Papers.arxiv_2105_10929.exists_zeroWeightSum_preserves_all_quad`: explicit preservation
  witness on `rayQuadField`, the sharp general non-preservation theorem (with nonzero cofactor) for
  every Butcher tableau with `∑ i, T.weights i ≠ 0` (in particular every order-1 method) and every
  nonzero step size `h ≠ 0`, and the sharpness witness for vanishing weight sum
  `∑ i, T.weights i = 0`.

## Source correspondence

- `AffineDPs.tex` (Section 2, `arXiv:2105.10929v1`):
  - ``: `Papers.arxiv_2105_10929.quadForm_stageOut_eq_sum_stage`.
  - ``: `Papers.arxiv_2105_10929.quadStageTensor`,
    `Papers.arxiv_2105_10929.quadStageRemainderVec`,
    `Papers.arxiv_2105_10929.quadForm_stage_expansion`.
  - ``: `Papers.arxiv_2105_10929.quadForm_stageOut_cofactor_expansion`.
  - Equation (126) (line 126):
    `Papers.arxiv_2105_10929.burrageButcher_and_quadStageTensor_eq_zero_iff`.
  - Lines 131–132 (reducible product-of-affines remark):
    `Papers.arxiv_2105_10929.isDiscreteSecondIntegral_affineForm_mul`,
    `Papers.arxiv_2105_10929.quadForm_vecMulVec_stageOut`.
  - `` (lines 91–128) & line 133:
    `Papers.arxiv_2105_10929.irreducible_lightConeQuad`,
    `Papers.arxiv_2105_10929.isDarbouxPolynomial_rayQuadField_lightConeQuad`,
    `Papers.arxiv_2105_10929.forwardEulerTableau_preserves_lightConeQuad`,
    `Papers.arxiv_2105_10929.exists_forwardEuler_irreducible_quad_preserved`,
    `Papers.arxiv_2105_10929.not_forall_preserves_lightConeQuad`,
    `Papers.arxiv_2105_10929.isOrderOne_not_forall_preserves_lightConeQuad`,
    `Papers.arxiv_2105_10929.exists_zeroWeightSum_preserves_all_quad`.

## Formalization Notes

- **Universal-quantifier statement discrepancy in `` (`arXiv:2105.10929v1`,
  Section 2, line 92)**: Literally stated, Theorem `` asserts that given *any*
  autonomous ODE with an irreducible quadratic Darboux polynomial `p`, no Runge–Kutta method can
  preserve `p`. As already noted informally in the paper's abstract ("in general", line 51), proof
  conclusion ("in general", line 128), and remark on Kahan's method (line 133), special ODE/method
  pairs can preserve an irreducible quadratic Darboux polynomial. Specifically, the nonlinear
  polynomial vector field `rayQuadField` `(x₀², x₀ x₁, x₀ x₂)` admits the irreducible quadratic
  Darboux polynomial `lightConeQuad = x₀² + x₁² - x₂²` with nonconstant cofactor `2 x₀`
  (`isDarbouxPolynomial_rayQuadField_lightConeQuad`), and the order-1 explicit Forward Euler
  method `forwardEulerTableau` preserves `lightConeQuad` (and in fact every real quadratic form)
  with polynomial discrete cofactor `(1 + h x₀)²` (`forwardEulerTableau_preserves_lightConeQuad`,
  `isDiscreteSecondIntegral_forwardEuler_rayQuadField_quadForm`). The sharp true statement proved
  here (`not_forall_preserves_lightConeQuad`, `isOrderOne_not_forall_preserves_lightConeQuad`) swaps
  the quantifiers to match "in general": for every Butcher tableau `T` with `∑ i, T.weights i ≠ 0`
  and every `h ≠ 0`, there exists a globally Lipschitz polynomial ODE admitting `lightConeQuad` as
  an irreducible quadratic Darboux polynomial with nonzero cofactor `c ≠ 0` that `T` fails to
  preserve at `h`, and `exists_zeroWeightSum_preserves_all_quad` shows that the weight-sum
  condition `∑ i, T.weights i ≠ 0` is sharp.
-/

@[expose] public section

namespace Papers.arxiv_2105_10929

open scoped Matrix Topology
open MvPolynomial ButcherTableau

/-! ### Real Matrix Quadratic Forms and Product-of-Affines Preservation -/

section QuadraticForms
variable {n : ℕ}

/-- The real homogeneous quadratic form `x ↦ x ⬝ᵥ (Q *ᵥ x)` induced by a square matrix
`Q : Matrix (Fin n) (Fin n) ℝ`. -/
def quadForm (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := dotProduct x (Q *ᵥ x)

/-- Definitional unfolding of `NumericalAnalysis.quadForm`. -/
lemma quadForm_def (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadForm Q = fun x ↦ dotProduct x (Q *ᵥ x) := rfl

/-- Pointwise evaluation of `NumericalAnalysis.quadForm`. -/
@[simp, grind =] lemma quadForm_apply (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm Q x = dotProduct x (Q *ᵥ x) := rfl

private lemma dotProduct_mulVec_comm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ = Q)
    (u v : Fin n → ℝ) : dotProduct u (Q *ᵥ v) = dotProduct v (Q *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hQ, dotProduct_comm]

/-- Quadratic homogeneity `quadForm Q (a • x) = a ^ 2 * quadForm Q x`. -/
@[grind =] theorem quadForm_smul (Q : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (x : Fin n → ℝ) :
    quadForm Q (a • x) = a ^ 2 * quadForm Q x := by
  simp only [quadForm_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Polarization expansion of `quadForm Q (u + v)` when `Qᵀ = Q`. -/
theorem quadForm_add_of_transpose_eq {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ = Q)
    (u v : Fin n → ℝ) :
    quadForm Q (u + v) = quadForm Q u + 2 * dotProduct u (Q *ᵥ v) + quadForm Q v := by
  simp only [quadForm_apply, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_mulVec_comm hQ v u]
  ring

/-- Exact Fréchet derivative of a symmetric quadratic form `quadForm Q` (`Qᵀ = Q`) at `x`. -/
theorem hasFDerivAt_quadForm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q) (x : Fin n → ℝ) :
    HasFDerivAt (quadForm Q)
      (∑ j : Fin n, (2 * (Q *ᵥ x) j) • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ))
      x := by
  have hcoord : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ y i * (Q *ᵥ y) i)
      ((Q *ᵥ x) i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) +
        x i • ∑ j : Fin n, Q i j • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    intro i
    have hmulVec : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ j : Fin n, Q i j * y j)
        (∑ j : Fin n, Q i j • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
      HasFDerivAt.fun_sum fun j _ ↦ (hasFDerivAt_apply j x).const_smul (Q i j)
    simpa only [Matrix.mulVec, dotProduct, add_comm] using
      (hasFDerivAt_apply i x).fun_mul hmulVec
  have hfn : quadForm Q = fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i * (Q *ᵥ y) i := rfl
  refine (hfn ▸ HasFDerivAt.fun_sum fun i _ ↦ hcoord i).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, x i * (Q i j * v j)) =
      ∑ j : Fin n, (Q *ᵥ x) j * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (Q *ᵥ x) j = ∑ i : Fin n, Q i j * x i := by
      conv_lhs => rw [← hQ]
      simp [Matrix.mulVec, dotProduct]
    rw [hj, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every symmetric quadratic form `quadForm Q` (`Qᵀ = Q`) is differentiable over `ℝ`. -/
theorem differentiable_quadForm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q) :
    Differentiable ℝ (quadForm Q) :=
  fun x ↦ (hasFDerivAt_quadForm Q hQ x).differentiableAt

/-- Directional evaluation `fderiv ℝ (quadForm Q) x v = 2 * (x ⬝ᵥ (Q *ᵥ v))` when `Qᵀ = Q`. -/
@[simp, grind =] theorem fderiv_quadForm_apply {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ = Q)
    (x v : Fin n → ℝ) : fderiv ℝ (quadForm Q) x v = 2 * dotProduct x (Q *ᵥ v) := by
  rw [(hasFDerivAt_quadForm Q hQ x).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  rw [dotProduct_mulVec_comm hQ x v]
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- A symmetric quadratic form `quadForm Q` (`Qᵀ = Q`) is a second integral of `f` with cofactor
`c` if and only if `2 * (x ⬝ᵥ (Q *ᵥ f x)) = c x * quadForm Q x` for all `x : Fin n → ℝ`. -/
@[simp, grind =] theorem isSecondIntegral_quadForm_iff {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ = Q) {c : (Fin n → ℝ) → ℝ} :
    IsSecondIntegral f (quadForm Q) c ↔
      ∀ x : Fin n → ℝ, 2 * dotProduct x (Q *ᵥ f x) = c x * quadForm Q x := by
  rw [isSecondIntegral_iff]
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨differentiable_quadForm Q hQ, fun x ↦ ?_⟩⟩
  · have hx := h.2 x
    rwa [fderiv_quadForm_apply hQ] at hx
  · rw [fderiv_quadForm_apply hQ]
    exact h x

/-- Product of two affine discrete second integrals of a map `φ` is a quadratic discrete second
integral of `φ` with product discrete cofactor `c₁ * c₂`. -/
theorem isDiscreteSecondIntegral_affineForm_mul {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {u v : Fin n → ℝ} {r₁ r₂ : ℝ} {c₁ c₂ : (Fin n → ℝ) → ℝ}
    (h₁ : IsDiscreteSecondIntegral φ (affineForm u r₁) c₁)
    (h₂ : IsDiscreteSecondIntegral φ (affineForm v r₂) c₂) :
    IsDiscreteSecondIntegral φ (fun x ↦ affineForm u r₁ x * affineForm v r₂ x)
      (fun x ↦ c₁ x * c₂ x) :=
  h₁.mul h₂

/-- Rank-one quadratic form `quadForm (Matrix.vecMulVec u v)` evaluates to `(u ⬝ᵥ x) * (v ⬝ᵥ x)`. -/
@[grind =] theorem quadForm_vecMulVec (u v x : Fin n → ℝ) :
    quadForm (Matrix.vecMulVec u v) x = dotProduct u x * dotProduct v x := by
  simp only [quadForm_apply, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end QuadraticForms

/-! ### Multivariate Light-Cone Quadratic Polynomial and Nonlinear Counterexample Field -/

/-- The homogeneous 3-variable light-cone quadratic polynomial `X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2`. -/
noncomputable def lightConeQuad : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2

/-- Definitional unfolding of `lightConeQuad`. -/
lemma lightConeQuad_def : lightConeQuad = X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 := rfl

/-- Evaluation of `lightConeQuad` at `x : Fin 3 → ℝ`. -/
@[simp, grind =] lemma eval_lightConeQuad (x : Fin 3 → ℝ) :
    eval x lightConeQuad = x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 := by
  simp [lightConeQuad_def]

/-- Total degree of `lightConeQuad` is `2`. -/
theorem totalDegree_lightConeQuad : lightConeQuad.totalDegree = 2 := by
  refine le_antisymm ?_ ?_
  · rw [lightConeQuad_def]
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))
  · have hcoeff : lightConeQuad.coeff (Finsupp.single 0 2) = 1 := by
      have h0 : (Finsupp.single (0 : Fin 3) 2) ≠ Finsupp.single 1 2 := fun h ↦ by
        have := DFunLike.congr_fun h 0; simp at this
      have h1 : (Finsupp.single (0 : Fin 3) 2) ≠ Finsupp.single 2 2 := fun h ↦ by
        have := DFunLike.congr_fun h 0; simp at this
      simp [lightConeQuad_def, X_pow_eq_monomial, coeff_monomial, h0.symm, h1.symm]
    calc 2 = (Finsupp.single (0 : Fin 3) 2).sum (fun _ e ↦ e) := by simp
      _ ≤ lightConeQuad.totalDegree :=
        le_totalDegree (mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))

private lemma isUnit_of_totalDegree_eq_zero {p : MvPolynomial (Fin 3) ℝ}
    (hp0 : p ≠ 0) (hpdeg : p.totalDegree = 0) : IsUnit p := by
  rw [totalDegree_eq_zero_iff_eq_C] at hpdeg
  have hc0 : p.coeff 0 ≠ 0 := fun hc ↦ hp0 (by rw [hpdeg, hc, map_zero])
  exact hpdeg ▸ RingHom.isUnit_map _ (isUnit_iff_ne_zero.mpr hc0)

private lemma eq_affine_of_totalDegree_le_one {w : MvPolynomial (Fin 3) ℝ}
    (hw : w.totalDegree ≤ 1) :
    ∃ c a₀ a₁ a₂ : ℝ, w = C c + C a₀ * X 0 + C a₁ * X 1 + C a₂ * X 2 := by
  refine ⟨w.coeff 0, w.coeff (Finsupp.single 0 1), w.coeff (Finsupp.single 1 1),
    w.coeff (Finsupp.single 2 1), ?_⟩
  let rhs : MvPolynomial (Fin 3) ℝ :=
    C (w.coeff 0) + C (w.coeff (Finsupp.single 0 1)) * X 0 +
      C (w.coeff (Finsupp.single 1 1)) * X 1 + C (w.coeff (Finsupp.single 2 1)) * X 2
  have hrhs_deg : rhs.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans (by simp)))
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans (by simp)))
    exact (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  ext m
  change w.coeff m = rhs.coeff m
  have hsum_m : (∑ i ∈ m.support, m i) = m 0 + m 1 + m 2 := by
    change m.sum (fun _ e ↦ e) = m 0 + m 1 + m 2
    rw [Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl), Fin.sum_univ_three]
  by_cases hgt : 1 < m 0 + m 1 + m 2
  · rw [coeff_eq_zero_of_totalDegree_lt (hw.trans_lt (hsum_m ▸ hgt)),
      coeff_eq_zero_of_totalDegree_lt (hrhs_deg.trans_lt (hsum_m ▸ hgt))]
  · have hle : m 0 + m 1 + m 2 ≤ 1 := Nat.le_of_not_lt hgt
    have hm_cases : m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨
        m = Finsupp.single 2 1 := by
      rcases (by omega : m 0 = 0 ∨ m 0 = 1) with h0 | h0
      · rcases (by omega : m 1 = 0 ∨ m 1 = 1) with h1 | h1
        · rcases (by omega : m 2 = 0 ∨ m 2 = 1) with h2 | h2
          · left; ext k; fin_cases k <;> simp [h0, h1, h2]
          · right; right; right; ext k; fin_cases k <;> simp [h0, h1, h2]
        · right; right; left; ext k; fin_cases k <;> simp [h0, h1, (by omega : m 2 = 0)]
      · right; left; ext k; fin_cases k <;> simp [h0, (by omega : m 1 = 0), (by omega : m 2 = 0)]
    have hs : ∀ {a b : Fin 3}, a ≠ b →
        (Finsupp.single a 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single b 1 := fun hab heq ↦
      hab (Finsupp.single_left_inj one_ne_zero |>.mp heq)
    have hz : ∀ a : Fin 3, (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single a 1 := fun a heq ↦
      Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : ℕ) ≠ 0) heq.symm
    rcases hm_cases with rfl | rfl | rfl | rfl <;>
      simp [rhs, C_mul_X_eq_monomial, coeff_monomial, Finsupp.single_eq_zero,
        hz 0, hz 1, hz 2, hs (by decide : (0 : Fin 3) ≠ 1), hs (by decide : (1 : Fin 3) ≠ 0),
        hs (by decide : (0 : Fin 3) ≠ 2), hs (by decide : (2 : Fin 3) ≠ 0),
        hs (by decide : (1 : Fin 3) ≠ 2), hs (by decide : (2 : Fin 3) ≠ 1)]

private lemma not_lightConeQuad_eq_mul_of_eval_zero {u v : MvPolynomial (Fin 3) ℝ}
    (heq : lightConeQuad = u * v) (hu_deg : u.totalDegree ≤ 1) (hu0 : eval 0 u = 0) : False := by
  obtain ⟨c, a₀, a₁, a₂, hu⟩ := eq_affine_of_totalDegree_le_one hu_deg
  have hc0 : c = 0 := by simpa [hu] using hu0
  have heval : ∀ x : Fin 3 → ℝ, x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 =
      (a₀ * x 0 + a₁ * x 1 + a₂ * x 2) * eval x v := fun x ↦ by
    have h := congrArg (eval x) heq
    rw [eval_lightConeQuad, map_mul, hu, hc0] at h
    simpa [add_assoc] using h
  have hperp := heval ![-a₁, a₀, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hperp
  have ha0 : a₀ = 0 ∧ a₁ = 0 := by
    have h0 : (-a₁) ^ 2 + a₀ ^ 2 - 0 ^ 2 = 0 := by rw [hperp]; ring
    exact ⟨by nlinarith, by nlinarith⟩
  have hunit := heval ![1, 0, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ha0.1, ha0.2] at hunit
  norm_num at hunit

/-- The homogeneous light-cone quadratic polynomial `X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2` is irreducible
in `MvPolynomial (Fin 3) ℝ`. -/
theorem irreducible_lightConeQuad : Irreducible lightConeQuad := by
  have hne_p : lightConeQuad ≠ 0 := fun h0 ↦ by
    have hdeg := totalDegree_lightConeQuad
    rw [h0, totalDegree_zero] at hdeg
    omega
  refine ⟨?_, fun u v huv ↦ ?_⟩
  · rintro ⟨w, hw⟩
    have hne_winv : (w⁻¹ : (MvPolynomial (Fin 3) ℝ)ˣ).1 ≠ 0 := fun hw0 ↦
      (zero_ne_one : (0 : MvPolynomial (Fin 3) ℝ) ≠ 1) (by simpa [hw0] using w.mul_inv)
    have hdeg := totalDegree_mul_of_isDomain hne_p hne_winv
    have hw_deg : (w : MvPolynomial (Fin 3) ℝ).totalDegree = 2 := hw ▸ totalDegree_lightConeQuad
    rw [← hw, w.mul_inv, totalDegree_one, hw_deg] at hdeg
    omega
  · by_contra hnot
    rw [not_or] at hnot
    have hu_ne : u ≠ 0 := fun hu0 ↦ hne_p (by simp [huv, hu0])
    have hv_ne : v ≠ 0 := fun hv0 ↦ hne_p (by simp [huv, hv0])
    have hu_deg0 : u.totalDegree ≠ 0 := fun hd ↦ hnot.1 (isUnit_of_totalDegree_eq_zero hu_ne hd)
    have hv_deg0 : v.totalDegree ≠ 0 := fun hd ↦ hnot.2 (isUnit_of_totalDegree_eq_zero hv_ne hd)
    have hsum : u.totalDegree + v.totalDegree = 2 := by
      rw [← totalDegree_mul_of_isDomain hu_ne hv_ne, ← huv, totalDegree_lightConeQuad]
    have h0 := congrArg (eval (0 : Fin 3 → ℝ)) huv
    rw [eval_lightConeQuad, map_mul] at h0
    rcases mul_eq_zero.mp (by simpa using h0.symm : eval 0 u * eval 0 v = 0) with hu0 | hv0
    · exact not_lightConeQuad_eq_mul_of_eval_zero huv (by omega) hu0
    · exact not_lightConeQuad_eq_mul_of_eval_zero (huv.trans (mul_comm u v)) (by omega) hv0

/-- The nonlinear radial quadratic polynomial vector field `![X 0 ^ 2, X 0 * X 1, X 0 * X 2]` on
`Fin 3 → ℝ`. -/
noncomputable def rayQuadField : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![X 0 ^ 2, X 0 * X 1, X 0 * X 2]

/-- Definitional unfolding of `rayQuadField`. -/
lemma rayQuadField_def : rayQuadField = ![X 0 ^ 2, X 0 * X 1, X 0 * X 2] := rfl

/-- Componentwise real evaluation of `rayQuadField`. -/
@[simp, grind =] lemma eval_rayQuadField_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    eval x (rayQuadField i) = x 0 * x i := by
  fin_cases i <;> simp [rayQuadField_def, sq]

/-- Vector form of real evaluation of `rayQuadField` at `x : Fin 3 → ℝ`: `x 0 • x`. -/
lemma eval_rayQuadField (x : Fin 3 → ℝ) :
    (fun i : Fin 3 ↦ eval x (rayQuadField i)) = x 0 • x := by
  ext i
  simp [eval_rayQuadField_apply]

/-- The irreducible quadratic polynomial `lightConeQuad` is an algebraic Darboux polynomial of the
nonlinear vector field `rayQuadField` with nonconstant nonzero cofactor `2 * X 0`. -/
theorem isDarbouxPolynomial_rayQuadField_lightConeQuad :
    IsDarbouxPolynomial rayQuadField lightConeQuad (2 * X 0) := by
  rw [isDarbouxPolynomial_iff, lieDeriv_def, Fin.sum_univ_three]
  simp [rayQuadField_def, lightConeQuad_def, pderiv_X]
  ring

/-! ### Forward Euler Counterexample Witness for Quadratic Forms -/

/-- Explicit Forward Euler preserves *every* real homogeneous quadratic form `quadForm Q` along
the nonlinear vector field `rayQuadField`, with the same basis-independent polynomial discrete
cofactor `x ↦ (1 + h * x 0) ^ 2`. -/
theorem isDiscreteSecondIntegral_forwardEuler_rayQuadField_quadForm
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (h : ℝ) :
    IsDiscreteSecondIntegral
      (forwardEulerTableau.explicitStep
        (fun x i ↦ eval x (rayQuadField i)) h)
      (quadForm Q) (fun x ↦ (1 + h * x 0) ^ 2) := by
  rw [isDiscreteSecondIntegral_iff]
  intro x
  rw [explicitStep_eq_add_smul, Fin.sum_univ_one]
  simp only [Fin.isValue, forwardEulerTableau_weights_apply,
    explicitStages_zero, one_smul, eval_rayQuadField]
  rw [show x + h • (x 0 • x) = (1 + h * x 0) • x by rw [smul_smul, add_smul, one_smul],
    quadForm_smul]

/-! ### Exact Quadratic Form Stage/Step Expansions and Non-Preservation Theorem -/

section QuadraticExpansions
variable {s n : ℕ}

/-- The cubic stage tensor `T_{ijk} = a_{ij} a_{ik} - a_{ij} a_{jk} - a_{ik} a_{kj}` appearing in
the quadratic stage expansion of a Runge–Kutta method. -/
def quadStageTensor (T : ButcherTableau s) (i j k : Fin s) : ℝ :=
  T.matrix i j * T.matrix i k - T.matrix i j * T.matrix j k - T.matrix i k * T.matrix k j

/-- Definitional unfolding of `quadStageTensor`. -/
lemma quadStageTensor_def (T : ButcherTableau s) (i j k : Fin s) :
    quadStageTensor T i j k =
      T.matrix i j * T.matrix i k - T.matrix i j * T.matrix j k -
        T.matrix i k * T.matrix k j := rfl

/-- Entrywise evaluation of `quadStageTensor`. -/
@[simp, grind =] lemma quadStageTensor_apply (T : ButcherTableau s) (i j k : Fin s) :
    quadStageTensor T i j k =
      T.matrix i j * T.matrix i k - T.matrix i j * T.matrix j k -
        T.matrix i k * T.matrix k j := rfl

/-- The quadratic stage remainder vector `H_i` measuring the `O(h^2)` quadratic defect at stage `i`
for a matrix quadratic form `quadForm Q`, vector field `f`, step size `h`, and stages `g`. -/
def quadStageRemainderVec (T : ButcherTableau s) (Q : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ) (g : Fin s → Fin n → ℝ) (i : Fin s) : ℝ :=
  h ^ 2 * ∑ j : Fin s, ∑ k : Fin s,
    quadStageTensor T i j k * dotProduct (f (g j)) (Q *ᵥ f (g k))

/-- Definitional unfolding of `quadStageRemainderVec`. -/
lemma quadStageRemainderVec_def (T : ButcherTableau s) (Q : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ) (g : Fin s → Fin n → ℝ) :
    quadStageRemainderVec T Q f h g = fun i ↦
      h ^ 2 * ∑ j : Fin s, ∑ k : Fin s,
        quadStageTensor T i j k * dotProduct (f (g j)) (Q *ᵥ f (g k)) := rfl

/-- Componentwise evaluation of `quadStageRemainderVec`. -/
@[simp, grind =] lemma quadStageRemainderVec_apply (T : ButcherTableau s)
    (Q : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ)
    (g : Fin s → Fin n → ℝ) (i : Fin s) :
    quadStageRemainderVec T Q f h g i =
      h ^ 2 * ∑ j : Fin s, ∑ k : Fin s,
        quadStageTensor T i j k * dotProduct (f (g j)) (Q *ᵥ f (g k)) := rfl

private lemma dotProduct_mulVec_symm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ = Q)
    (u v : Fin n → ℝ) : dotProduct u (Q *ᵥ v) = dotProduct v (Q *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hQ, dotProduct_comm]

private lemma quadForm_add_smul_sum {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ = Q)
    (w : Fin s → ℝ) (F : Fin s → Fin n → ℝ) (h : ℝ) (x : Fin n → ℝ) :
    quadForm Q (x + h • ∑ i : Fin s, w i • F i) =
      quadForm Q x +
        2 * h * (∑ i : Fin s, w i * dotProduct x (Q *ᵥ F i)) +
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s, (w i * w j) * dotProduct (F i) (Q *ᵥ F j) := by
  rw [quadForm_add_of_transpose_eq hQ]
  simp only [quadForm_apply, Matrix.mulVec_smul, Matrix.mulVec_sum,
    dotProduct_smul, dotProduct_sum, smul_dotProduct, sum_dotProduct, smul_eq_mul]
  have hquad : (∑ i : Fin s, w i * (h * ∑ j : Fin s, w j * dotProduct (F j) (Q *ᵥ F i))) =
      h * ∑ i : Fin s, ∑ j : Fin s, (w i * w j) * dotProduct (F i) (Q *ᵥ F j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_mulVec_symm hQ (F j) (F i)]
    ring
  rw [hquad]
  ring

private lemma sum_swap_symm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ = Q)
    (c : Fin s → Fin s → ℝ) (F : Fin s → Fin n → ℝ) :
    (∑ i : Fin s, ∑ j : Fin s, c j i * dotProduct (F i) (Q *ᵥ F j)) =
      ∑ i : Fin s, ∑ j : Fin s, c i j * dotProduct (F i) (Q *ᵥ F j) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dotProduct_mulVec_symm hQ (F j) (F i)]

/-- Exact quadratic step expansion: for symmetric `Q` (`Qᵀ = Q`) and any stage solution
`hY : T.IsStageSolution f h x g`, `quadForm Q (T.stageOut f h x g)` decomposes into `quadForm Q x`,
the linear stage pairing `2 h ∑_i b_i g_iᵀ Q f(g_i)`, and the Burrage–Butcher quadratic term
`-h^2 ∑_{i,j} M_{ij} f(g_i)ᵀ Q f(g_j)`. -/
theorem quadForm_stageOut_eq_sum_stage (T : ButcherTableau s) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ = Q) {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : ℝ} {x : Fin n → ℝ}
    {g : Fin s → Fin n → ℝ} (hY : T.IsStageSolution f h x g) :
    quadForm Q (T.stageOut f h x g) =
      quadForm Q x +
        2 * h * (∑ i : Fin s, T.weights i * dotProduct (g i) (Q *ᵥ f (g i))) -
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
          T.burrageButcherMatrix i j * dotProduct (f (g i)) (Q *ᵥ f (g j)) := by
  have hstep := stageOut_apply T f h x g ▸ quadForm_add_smul_sum hQ T.weights (fun i ↦ f (g i)) h x
  have hterm : ∀ i : Fin s,
      T.weights i * dotProduct x (Q *ᵥ f (g i)) =
        T.weights i * dotProduct (g i) (Q *ᵥ f (g i)) -
          h * ∑ j : Fin s, T.weights i * T.matrix i j * dotProduct (f (g i)) (Q *ᵥ f (g j)) := by
    intro i
    have hx : x = g i - h • ∑ j : Fin s, T.matrix i j • f (g j) := by
      rw [← isStageSolution_iff_forall.mp hY i]; abel
    nth_rw 1 [hx]
    simp only [sub_dotProduct, smul_dotProduct, sum_dotProduct, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, mul_comm (T.weights i) h, mul_assoc, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [dotProduct_mulVec_symm hQ (f (g j)) (f (g i))]; ring
  have hswap := sum_swap_symm hQ (fun j i ↦ T.weights j * T.matrix j i) (fun i ↦ f (g i))
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum] at hstep
  rw [hstep]
  simp_rw [burrageButcherMatrix_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hswap]
  ring

/-- Exact quadratic stage expansion: for symmetric `Q` (`Qᵀ = Q`), cofactor identity
`2 zᵀ Q f(z) = c(z) quadForm Q z`, and stage solution `hY : T.IsStageSolution f h x g`, every stage
`i` satisfies `quadForm Q (g i) = quadForm Q x + h ∑_j a_{ij} c(g_j) quadForm Q (g_j) + H_i`. -/
theorem quadForm_stage_expansion (T : ButcherTableau s) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ = Q) {f : (Fin n → ℝ) → (Fin n → ℝ)} {c : (Fin n → ℝ) → ℝ}
    (hc : ∀ z : Fin n → ℝ, 2 * dotProduct z (Q *ᵥ f z) = c z * quadForm Q z)
    {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ} (hY : T.IsStageSolution f h x g)
    (i : Fin s) :
    quadForm Q (g i) =
      quadForm Q x +
        h * (∑ j : Fin s, T.matrix i j * c (g j) * quadForm Q (g j)) +
        h ^ 2 * ∑ j : Fin s, ∑ k : Fin s,
          quadStageTensor T i j k * dotProduct (f (g j)) (Q *ᵥ f (g k)) := by
  have hgi : g i = x + h • ∑ j : Fin s, T.matrix i j • f (g j) :=
    (isStageSolution_iff_forall.mp hY i).symm
  have hquad_gi := hgi ▸ quadForm_add_smul_sum hQ (T.matrix i) (fun j ↦ f (g j)) h x
  have hterm : ∀ j : Fin s,
      2 * (T.matrix i j * dotProduct x (Q *ᵥ f (g j))) =
        T.matrix i j * c (g j) * quadForm Q (g j) -
          2 * h * ∑ k : Fin s,
            T.matrix i j * T.matrix j k * dotProduct (f (g j)) (Q *ᵥ f (g k)) := by
    intro j
    have hx : x = g j - h • ∑ k : Fin s, T.matrix j k • f (g k) := by
      rw [← isStageSolution_iff_forall.mp hY j]; abel
    nth_rw 1 [hx]
    simp only [sub_dotProduct, smul_dotProduct, sum_dotProduct, smul_eq_mul]
    have hsum_comm : (∑ k : Fin s, T.matrix j k * dotProduct (f (g k)) (Q *ᵥ f (g j))) =
        ∑ k : Fin s, T.matrix j k * dotProduct (f (g j)) (Q *ᵥ f (g k)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [dotProduct_mulVec_symm hQ (f (g k)) (f (g j))]
    rw [hsum_comm]
    have hcj := hc (g j)
    have hmul : 2 * (T.matrix i j * (dotProduct (g j) (Q *ᵥ f (g j)) -
          h * ∑ k : Fin s, T.matrix j k * dotProduct (f (g j)) (Q *ᵥ f (g k)))) =
        T.matrix i j * (2 * dotProduct (g j) (Q *ᵥ f (g j))) -
          2 * h * ∑ k : Fin s, T.matrix i j * T.matrix j k *
            dotProduct (f (g j)) (Q *ᵥ f (g k)) := by
      rw [mul_sub, mul_sub]
      congr 1
      · ring
      · simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, hcj]
    ring
  have hmul_sum : 2 * h * (∑ j : Fin s, T.matrix i j * dotProduct x (Q *ᵥ f (g j))) =
      h * ∑ j : Fin s, 2 * (T.matrix i j * dotProduct x (Q *ᵥ f (g j))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap := sum_swap_symm hQ (fun k j ↦ T.matrix i j * T.matrix j k) (fun j ↦ f (g j))
  rw [hmul_sum] at hquad_gi
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum] at hquad_gi
  rw [hquad_gi]
  simp_rw [quadStageTensor_apply, sub_mul, Finset.sum_sub_distrib]
  rw [← hswap]
  ring

/-- Solved cofactor-pencil quadratic step expansion: eliminating the linear stage vector
`i ↦ quadForm Q (g i)` via `(I_s - h A D_c)⁻¹` expresses `quadForm Q (T.stageOut f h x g)` in
terms of `discreteAffineCofactor`, `quadStageRemainderVec`, and `T.burrageButcherMatrix`. -/
theorem quadForm_stageOut_cofactor_expansion (T : ButcherTableau s) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ = Q) {f : (Fin n → ℝ) → (Fin n → ℝ)} {c : (Fin n → ℝ) → ℝ}
    (hc : ∀ z : Fin n → ℝ, 2 * dotProduct z (Q *ᵥ f z) = c z * quadForm Q z)
    {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ} (hY : T.IsStageSolution f h x g)
    (hu : IsUnit (discreteCofactorPencil T h (fun i ↦ c (g i))).det) :
    quadForm Q (T.stageOut f h x g) =
      discreteAffineCofactor T h (fun i ↦ c (g i)) * quadForm Q x +
        h * dotProduct T.weights (Matrix.diagonal (fun i ↦ c (g i)) *ᵥ
          ((discreteCofactorPencil T h (fun i ↦ c (g i)))⁻¹ *ᵥ
            quadStageRemainderVec T Q f h g)) -
        h ^ 2 * ∑ i : Fin s, ∑ j : Fin s,
          T.burrageButcherMatrix i j * dotProduct (f (g i)) (Q *ᵥ f (g j)) := by
  let cVals : Fin s → ℝ := fun i ↦ c (g i)
  let P : Fin s → ℝ := fun i ↦ quadForm Q (g i)
  let H : Fin s → ℝ := quadStageRemainderVec T Q f h g
  let M : Matrix (Fin s) (Fin s) ℝ := discreteCofactorPencil T h cVals
  have hlin : M *ᵥ P = quadForm Q x • (1 : Fin s → ℝ) + H := by
    ext i
    have hexp := quadForm_stage_expansion T hQ hc hY i
    simp only [M, P, Matrix.mulVec, dotProduct, discreteCofactorPencil_apply,
      Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one, cVals]
    dsimp only [H]
    rw [quadStageRemainderVec_apply T Q f h g i]
    have hmul : (∑ j : Fin s, h * (T.matrix i j * c (g j)) * quadForm Q (g j)) =
        h * ∑ j : Fin s, T.matrix i j * c (g j) * quadForm Q (g j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]; linarith
  have hP : P = quadForm Q x • (M⁻¹ *ᵥ 1) + M⁻¹ *ᵥ H := by
    have hmul := congrArg (M⁻¹ *ᵥ ·) hlin
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul] at hmul
  have hdot : 2 * h * (∑ i : Fin s, T.weights i * dotProduct (g i) (Q *ᵥ f (g i))) =
      h * dotProduct T.weights (Matrix.diagonal cVals *ᵥ P) := by
    have hsum : (2 * h * ∑ i : Fin s, T.weights i * dotProduct (g i) (Q *ᵥ f (g i))) =
        h * ∑ i : Fin s, T.weights i * (cVals i * P i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hci := hc (g i)
      dsimp only [cVals, P]
      linear_combination (h * T.weights i) * hci
    rw [hsum]; congr 1; simp [dotProduct, Matrix.mulVec_diagonal]
  rw [quadForm_stageOut_eq_sum_stage T hQ hY, hdot, hP, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul, discreteAffineCofactor_def]
  ring

/-- Vanishing of both the Burrage–Butcher matrix and the cubic stage tensor `quadStageTensor` is
equivalent to vanishing of the entire Butcher tableau matrix `T.matrix` and weights `T.weights`. -/
theorem burrageButcher_and_quadStageTensor_eq_zero_iff (T : ButcherTableau s) :
    (T.burrageButcherMatrix = 0 ∧ ∀ i j k : Fin s, quadStageTensor T i j k = 0) ↔
      T.matrix = 0 ∧ T.weights = 0 := by
  constructor
  · rintro ⟨hM, hT⟩
    have hdiag : ∀ i : Fin s, T.matrix i i = 0 := fun i ↦
      mul_self_eq_zero.mp (by have := hT i i i; rw [quadStageTensor_apply] at this; linarith)
    have hA : T.matrix = 0 := by
      ext i j
      have hijj := hT i j j
      rw [quadStageTensor_apply, hdiag j, mul_zero, sub_zero, sub_zero] at hijj
      exact mul_self_eq_zero.mp hijj
    have hb : T.weights = 0 := by
      ext i
      have hii := congrFun (congrFun hM i) i
      simp only [burrageButcherMatrix_apply, hdiag i, mul_zero, add_zero, zero_sub,
        Matrix.zero_apply, neg_eq_zero] at hii
      exact mul_self_eq_zero.mp hii
    exact ⟨hA, hb⟩
  · rintro ⟨hA, hb⟩
    refine ⟨by ext i j; simp [burrageButcherMatrix_apply, hA, hb],
      fun i j k ↦ by simp [quadStageTensor_apply, hA]⟩

/-- Preservation of reducible rank-one quadratic second integrals `quadForm (Matrix.vecMulVec u v)`:
if `u ⬝ᵥ x` and `v ⬝ᵥ x` are second integrals of `f` with cofactors `c₁` and `c₂`, then any
Runge–Kutta stage solution with invertible stage cofactor pencils preserves
`quadForm (Matrix.vecMulVec u v)` with discrete cofactor
`discreteAffineCofactor T h (c₁ ∘ g) * discreteAffineCofactor T h (c₂ ∘ g)`. -/
theorem quadForm_vecMulVec_stageOut (T : ButcherTableau s) {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {u v : Fin n → ℝ} {c₁ c₂ : (Fin n → ℝ) → ℝ}
    (hu_int : IsSecondIntegral f (affineForm u 0) c₁)
    (hv_int : IsSecondIntegral f (affineForm v 0) c₂)
    {h : ℝ} {x : Fin n → ℝ} {g : Fin s → Fin n → ℝ} (hY : T.IsStageSolution f h x g)
    (hu₁ : IsUnit (discreteCofactorPencil T h (fun i ↦ c₁ (g i))).det)
    (hu₂ : IsUnit (discreteCofactorPencil T h (fun i ↦ c₂ (g i))).det) :
    quadForm (Matrix.vecMulVec u v) (T.stageOut f h x g) =
      (discreteAffineCofactor T h (fun i ↦ c₁ (g i)) *
          discreteAffineCofactor T h (fun i ↦ c₂ (g i))) *
        quadForm (Matrix.vecMulVec u v) x := by
  have hlin : ∀ (p : Fin n → ℝ) (c : (Fin n → ℝ) → ℝ),
      IsSecondIntegral f (affineForm p 0) c →
      IsUnit (discreteCofactorPencil T h (fun i ↦ c (g i))).det →
      dotProduct p (T.stageOut f h x g) =
        discreteAffineCofactor T h (fun i ↦ c (g i)) * dotProduct p x := by
    intro p c hp hc_unit
    have hpc : ∀ z : Fin n → ℝ, dotProduct p (f z) = c z * dotProduct p z := by
      simpa using isSecondIntegral_affineForm_iff.mp hp
    let P : Fin s → ℝ := fun i ↦ dotProduct p (g i)
    let M : Matrix (Fin s) (Fin s) ℝ := discreteCofactorPencil T h (fun i ↦ c (g i))
    have hMP : M *ᵥ P = dotProduct p x • (1 : Fin s → ℝ) := by
      ext i
      have hi := congrArg (dotProduct p) (isStageSolution_iff_forall.mp hY i).symm
      simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, smul_eq_mul, hpc] at hi
      change (∑ j : Fin s, M i j * P j) = dotProduct p x * 1
      simp only [M, P, discreteCofactorPencil_apply, Matrix.one_apply, sub_mul,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      have hmul : (∑ j : Fin s, h * (T.matrix i j * c (g j)) * dotProduct p (g j)) =
          h * ∑ j : Fin s, T.matrix i j * (c (g j) * dotProduct p (g j)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul]; linarith
    have hP : P = dotProduct p x • (M⁻¹ *ᵥ 1) := by
      have hmul := congrArg (M⁻¹ *ᵥ ·) hMP
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hc_unit, Matrix.one_mulVec,
        Matrix.mulVec_smul] at hmul
    rw [stageOut_apply, dotProduct_add, dotProduct_smul, dotProduct_sum]
    simp_rw [dotProduct_smul, smul_eq_mul, hpc]
    have hsum : (∑ i : Fin s, T.weights i * (c (g i) * dotProduct p (g i))) =
        dotProduct T.weights (Matrix.diagonal (fun i ↦ c (g i)) *ᵥ P) := by
      simp [P, dotProduct, Matrix.mulVec_diagonal]
    rw [hsum, hP, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, discreteAffineCofactor_def]
    ring
  rw [quadForm_vecMulVec, quadForm_vecMulVec,
    hlin u c₁ hu_int hu₁, hlin v c₂ hv_int hu₂]
  ring

end QuadraticExpansions

/-! ### Forward Euler Preservation Witness and General Non-Preservation Theorem -/

section NonPreservation

/-- Explicit order-1 Forward Euler preserves the irreducible quadratic Darboux polynomial
`lightConeQuad` of the nonlinear vector field `rayQuadField` with
polynomial discrete cofactor `x ↦ (1 + h * x 0) ^ 2`. -/
theorem forwardEulerTableau_preserves_lightConeQuad (h : ℝ) :
    IsDiscreteSecondIntegral
      (forwardEulerTableau.explicitStep
        (fun x i ↦ eval x (rayQuadField i)) h)
      (fun x ↦ eval x lightConeQuad)
      (fun x ↦ (1 + h * x 0) ^ 2) := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
  have hQ_eval : (fun x : Fin 3 → ℝ ↦ eval x lightConeQuad) =
      quadForm Q := by
    ext x; simp [Q, quadForm_apply, dotProduct, Matrix.mulVec_diagonal,
      Fin.sum_univ_three]; ring
  rw [hQ_eval]
  exact isDiscreteSecondIntegral_forwardEuler_rayQuadField_quadForm Q h

/-- Bundled counterexample witness for the universal-ODE reading of quadratic non-preservation:
there exist a polynomial vector field `f`, an irreducible degree-2 polynomial `p`, and a nonzero
cofactor `c` such that `IsDarbouxPolynomial f p c`, while explicit order-1 `forwardEulerTableau`
preserves `x ↦ eval x p` for every step size `h : ℝ` with polynomial discrete cofactor. -/
theorem exists_forwardEuler_irreducible_quad_preserved :
    ∃ (f : Fin 3 → MvPolynomial (Fin 3) ℝ) (p c : MvPolynomial (Fin 3) ℝ),
      p.totalDegree = 2 ∧ Irreducible p ∧ c ≠ 0 ∧ IsDarbouxPolynomial f p c ∧
        forwardEulerTableau.IsExplicit ∧ forwardEulerTableau.IsOrderOne ∧
        ∀ h : ℝ, IsDiscreteSecondIntegral
          (forwardEulerTableau.explicitStep (fun x i ↦ eval x (f i)) h)
          (fun x ↦ eval x p) (fun x ↦ (1 + h * x 0) ^ 2) := by
  refine ⟨rayQuadField, lightConeQuad, 2 * X 0,
    totalDegree_lightConeQuad, irreducible_lightConeQuad, ?_,
    isDarbouxPolynomial_rayQuadField_lightConeQuad,
    forwardEulerTableau_isExplicit, forwardEulerTableau_isOrderOne,
    forwardEulerTableau_preserves_lightConeQuad⟩
  intro h0
  have hev := congrArg (eval ![1, 0, 0]) h0
  simp at hev

private noncomputable def linearLightConeField (lam om : ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![MvPolynomial.C lam * MvPolynomial.X 0 + MvPolynomial.C om * MvPolynomial.X 1,
    -MvPolynomial.C om * MvPolynomial.X 0 + MvPolynomial.C lam * MvPolynomial.X 1,
    MvPolynomial.C lam * MvPolynomial.X 2]

private lemma eval_linearLightConeField (lam om : ℝ) (x : Fin 3 → ℝ) :
    (fun i : Fin 3 ↦ MvPolynomial.eval x (linearLightConeField lam om i)) =
      ![lam * x 0 + om * x 1, -om * x 0 + lam * x 1, lam * x 2] := by
  ext i; fin_cases i <;> simp [linearLightConeField]

private lemma isDarbouxPolynomial_linearLightConeField (lam om : ℝ) :
    IsDarbouxPolynomial (linearLightConeField lam om) lightConeQuad
      (C (2 * lam)) := by
  rw [isDarbouxPolynomial_iff, lieDeriv_def, Fin.sum_univ_three,
    show (2 : ℝ) * lam = ((2 : ℕ) : ℝ) * lam by norm_num, map_mul, map_natCast, Nat.cast_ofNat]
  simp [linearLightConeField, lightConeQuad_def, pderiv_X]; ring

private lemma lipschitz_eval_linearLightConeField (lam om : ℝ) (u v : Fin 3 → ℝ) :
    ‖(fun x i ↦ MvPolynomial.eval x (linearLightConeField lam om i)) u -
      (fun x i ↦ MvPolynomial.eval x (linearLightConeField lam om i)) v‖ ≤
      (|lam| + |om|) * ‖u - v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  change |(fun i ↦ MvPolynomial.eval u (linearLightConeField lam om i)) i -
      (fun i ↦ MvPolynomial.eval v (linearLightConeField lam om i)) i| ≤ (|lam| + |om|) * ‖u - v‖
  rw [eval_linearLightConeField, eval_linearLightConeField]
  have hu0 := norm_le_pi_norm (u - v) 0
  have hu1 := norm_le_pi_norm (u - v) 1
  have hu2 := norm_le_pi_norm (u - v) 2
  fin_cases i
  · calc |(lam * u 0 + om * u 1) - (lam * v 0 + om * v 1)|
        = |lam * (u 0 - v 0) + om * (u 1 - v 1)| := by ring_nf
      _ ≤ |lam| * |u 0 - v 0| + |om| * |u 1 - v 1| := by
        simpa [abs_mul] using abs_add_le (lam * (u 0 - v 0)) (om * (u 1 - v 1))
      _ ≤ |lam| * ‖u - v‖ + |om| * ‖u - v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hu0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _))
      _ = (|lam| + |om|) * ‖u - v‖ := by ring
  · calc |(-om * u 0 + lam * u 1) - (-om * v 0 + lam * v 1)|
        = |(-om) * (u 0 - v 0) + lam * (u 1 - v 1)| := by ring_nf
      _ ≤ |om| * |u 0 - v 0| + |lam| * |u 1 - v 1| := by
        simpa [abs_mul, abs_neg] using abs_add_le ((-om) * (u 0 - v 0)) (lam * (u 1 - v 1))
      _ ≤ |om| * ‖u - v‖ + |lam| * ‖u - v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hu0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _))
      _ = (|lam| + |om|) * ‖u - v‖ := by ring
  · calc |lam * u 2 - lam * v 2| = |lam| * |u 2 - v 2| := by rw [← mul_sub, abs_mul]
      _ ≤ |lam| * ‖u - v‖ := mul_le_mul_of_nonneg_left hu2 (abs_nonneg _)
      _ ≤ (|lam| + |om|) * ‖u - v‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (norm_nonneg _)

private lemma stage_and_stageOut_linearLightConeField {s : ℕ} (T : ButcherTableau s)
    (lam om h : ℝ)
    (hz₁ : (T.stabilityPencil (((lam : ℂ) - Complex.I * om) * h)).det ≠ 0)
    (hz₂ : (T.stabilityPencil ((lam * h : ℝ) : ℂ)).det ≠ 0) :
    let fReal : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun x i ↦ eval x (linearLightConeField lam om i)
    let z₁ : ℂ := ((lam : ℂ) - Complex.I * om) * h
    let z₂ : ℂ := ((lam * h : ℝ) : ℂ)
    let w₁ : Fin s → ℂ := (T.stabilityPencil z₁)⁻¹ *ᵥ 1
    let w₂ : Fin s → ℝ := (1 - (lam * h) • T.matrix)⁻¹ *ᵥ 1
    let Y : Fin s → Fin 3 → ℝ := fun i ↦ ![(w₁ i).re, (w₁ i).im, w₂ i]
    T.IsStageSolution fReal h ![1, 0, 1] Y ∧
      eval (T.stageOut fReal h ![1, 0, 1] Y) lightConeQuad =
        Complex.normSq (T.stabilityFunction z₁) - Complex.normSq (T.stabilityFunction z₂) := by
  intro fReal z₁ z₂ w₁ w₂ Y
  have hP₂_det : IsUnit (1 - (lam * h) • T.matrix).det := by
    have hdet : Complex.ofRealHom (1 - (lam * h) • T.matrix).det = (T.stabilityPencil z₂).det := by
      rw [RingHom.map_det, ← aeval_complex_stabilityDenom T, aeval_stabilityDenom T]
      congr 1; ext i j
      by_cases hij : i = j <;> simp [hij, z₂]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ hz₂ (by rw [← hdet, h0, map_zero])
  have hw₁_eq : T.stabilityPencil z₁ *ᵥ w₁ = 1 := by
    dsimp only [w₁]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hz₁), Matrix.one_mulVec]
  have hw₂_eq : (1 - (lam * h) • T.matrix) *ᵥ w₂ = 1 := by
    dsimp only [w₂]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP₂_det, Matrix.one_mulVec]
  have hre_sum : ∀ (v : Fin s → ℝ) (c₀ : ℝ),
      (c₀ + (h : ℂ) * ∑ j : Fin s, (v j : ℂ) * (((lam : ℂ) - Complex.I * om) * w₁ j)).re =
        c₀ + h * ∑ j : Fin s, v j * (lam * (w₁ j).re + om * (w₁ j).im) := fun v c₀ ↦ by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, one_mul, sub_self]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have him_sum : ∀ (v : Fin s → ℝ) (c₀ : ℝ),
      (c₀ + (h : ℂ) * ∑ j : Fin s, (v j : ℂ) * (((lam : ℂ) - Complex.I * om) * w₁ j)).im =
        h * ∑ j : Fin s, v j * (-om * (w₁ j).re + lam * (w₁ j).im) := fun v c₀ ↦ by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
      add_zero, zero_add, Complex.im_sum, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, mul_zero, one_mul, sub_self, zero_sub]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hY_sol : T.IsStageSolution fReal h ![1, 0, 1] Y := by
    rw [isStageSolution_iff_forall]
    intro i
    have hi₁ := congrFun hw₁_eq i
    simp only [Matrix.mulVec, dotProduct, stabilityPencil_apply, Pi.one_apply, sub_mul,
      Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum] at hi₁
    have hi₁' : (1 : ℂ) + (h : ℂ) * ∑ j : Fin s,
        (T.matrix i j : ℂ) * (((lam : ℂ) - Complex.I * om) * w₁ j) = w₁ i := by
      have hsum : (h : ℂ) * ∑ j : Fin s,
            (T.matrix i j : ℂ) * (((lam : ℂ) - Complex.I * om) * w₁ j) =
          z₁ * ∑ j : Fin s, (T.matrix i j : ℂ) * w₁ j := by
        dsimp only [z₁]; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]; linear_combination -hi₁
    have hi₂ := congrFun hw₂_eq i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.one_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi₂
    have hi₂' : 1 + h * ∑ j : Fin s, T.matrix i j * (lam * w₂ j) = w₂ i := by
      have hsum : h * ∑ j : Fin s, T.matrix i j * (lam * w₂ j) =
          ∑ j : Fin s, lam * h * T.matrix i j * w₂ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]; linarith
    ext k
    simp only [fReal, eval_linearLightConeField, Y, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    fin_cases k
    · simpa [Y] using (congrArg Complex.re hi₁').symm.trans (hre_sum (T.matrix i) 1) |>.symm
    · simpa [Y] using (congrArg Complex.im hi₁').symm.trans (him_sum (T.matrix i) 1) |>.symm
    · simpa using hi₂'
  refine ⟨hY_sol, ?_⟩
  have hst₁ : T.stabilityFunction z₁ = (1 : ℂ) + (h : ℂ) * ∑ i : Fin s,
      (T.weights i : ℂ) * (((lam : ℂ) - Complex.I * om) * w₁ i) := by
    rw [T.stabilityFunction_of_det_ne_zero hz₁]
    dsimp only [z₁, dotProduct, complexWeights_apply, w₁]
    simp_rw [Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hst₂ : T.stabilityFunction z₂ =
      ((discreteAffineCofactor T h (fun _ ↦ lam) : ℝ) : ℂ) := by
    have hP₂' : IsUnit (1 - (h * lam) • T.matrix).det := by rwa [mul_comm h lam]
    simpa [z₂, mul_comm h lam] using stabilityFunction_ofReal_eq_discreteAffineCofactor T hP₂'
  have hout0 : T.stageOut fReal h ![1, 0, 1] Y 0 = (T.stabilityFunction z₁).re := by
    have hre := hre_sum T.weights 1
    simp only [Complex.ofReal_one] at hre
    rw [hst₁, stageOut_apply, hre]
    simp [fReal, eval_linearLightConeField, Y]
  have hout1 : T.stageOut fReal h ![1, 0, 1] Y 1 = (T.stabilityFunction z₁).im := by
    have him := him_sum T.weights 1
    simp only [Complex.ofReal_one] at him
    rw [hst₁, stageOut_apply, him]
    simp [fReal, eval_linearLightConeField, Y]
  have hout2 : T.stageOut fReal h ![1, 0, 1] Y 2 = discreteAffineCofactor T h (fun _ ↦ lam) := by
    rw [stageOut_apply, discreteAffineCofactor_const, mul_comm h lam]
    simp only [fReal, eval_linearLightConeField, Y, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      Matrix.cons_val, smul_eq_mul, dotProduct, w₂, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [eval_lightConeQuad, hout0, hout1, hout2, hst₂, Complex.normSq_apply,
    Complex.normSq_ofReal]
  ring

private lemma exists_stability_nonvanishing_radius {s : ℕ} (T : ButcherTableau s) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r → (T.stabilityPencil z).det ≠ 0 := by
  have hcont : Continuous fun z : ℂ ↦ (T.stabilityPencil z).det := by
    have hfun : (fun z : ℂ ↦ (T.stabilityPencil z).det) =
        fun z : ℂ ↦ ((stabilityDenom T).map (algebraMap ℝ ℂ)).eval z := by
      ext z; rw [Polynomial.eval_map, ← Polynomial.aeval_def, aeval_complex_stabilityDenom T]
    rw [hfun]; exact Polynomial.continuous_eval₂ _ _
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0))
    (1 / 2) (by norm_num)
  refine ⟨r, hr_pos, fun z hz h0 ↦ ?_⟩
  have hdist := hr (by simpa [dist_zero_right] using hz)
  rw [T.stabilityPencil_zero, Matrix.det_one, h0, Complex.dist_eq, zero_sub, norm_neg, norm_one]
    at hdist
  linarith

private lemma eq_zero_of_eval_seq_zero (Φ : Polynomial ℂ) {ε : ℝ} (hε : 0 < ε)
    (hseq : ∀ k : ℕ, Φ.eval ((ε / (k + 2 : ℝ) : ℝ) : ℂ) = 0) : Φ = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot Φ ?_
  let seq : ℕ → ℂ := fun k ↦ ((ε / (k + 2 : ℝ) : ℝ) : ℂ)
  have hinj : Function.Injective seq := fun a b hab ↦ by
    have hre := congrArg Complex.re hab
    simp only [seq, Complex.ofReal_re] at hre
    have ha : (a : ℝ) + 2 ≠ 0 := by positivity
    have hb : (b : ℝ) + 2 ≠ 0 := by positivity
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp [ha, hb, hε0] at hre
    exact Nat.cast_injective (show (a : ℝ) = (b : ℝ) by linarith)
  have hsub : Set.range seq ⊆ {w : ℂ | Polynomial.IsRoot Φ w} := by
    rintro _ ⟨k, rfl⟩
    exact hseq k
  exact (Set.infinite_range_of_injective hinj).mono hsub

private lemma eq_zero_of_cofinite_eval_zero (Φ : Polynomial ℂ) (S : Finset ℂ)
    (hcof : ∀ u : ℂ, u ∉ S → Φ.eval u = 0) : Φ = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot Φ ?_
  have hinf : (Set.range (Complex.ofReal : ℝ → ℂ) \ (S : Set ℂ)).Infinite :=
    (Set.infinite_range_of_injective Complex.ofReal_injective).sdiff S.finite_toSet
  have hsub : Set.range (Complex.ofReal : ℝ → ℂ) \ (S : Set ℂ) ⊆
      {w : ℂ | Polynomial.IsRoot Φ w} :=
    fun u hu ↦ hcof u hu.2
  exact hinf.mono hsub

private lemma poly_degree_le_zero_of_mul_comp_eq_zero {a b : Polynomial ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : IsCoprime a b)
    (heq : ∀ z w : ℂ, a.eval z * a.eval w * b.eval ((z + w) / 2) ^ 2 =
      a.eval ((z + w) / 2) ^ 2 * b.eval z * b.eval w) : a.degree ≤ 0 := by
  by_contra hlt
  obtain ⟨z₀, hz₀⟩ := Complex.exists_root (lt_of_not_ge hlt)
  rw [Polynomial.IsRoot] at hz₀
  have hbz₀ : b.eval z₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨c, d, hcd⟩ := hcop
    have h1 := congrArg (Polynomial.eval z₀) hcd
    simp [hz₀, h0] at h1
  let mid : Polynomial ℂ := Polynomial.C (1 / 2 : ℂ) * (Polynomial.X + Polynomial.C z₀)
  have hprod0 : (a.comp mid) ^ 2 * Polynomial.C (b.eval z₀) * b = 0 := by
    refine Polynomial.funext fun w ↦ ?_
    have hzw := heq z₀ w
    rw [hz₀, zero_mul, zero_mul] at hzw
    have hmid_eq : (1 / 2 : ℂ) * (w + z₀) = (z₀ + w) / 2 := by ring
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp, mid,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, hmid_eq]
    exact hzw.symm
  rcases mul_eq_zero.mp hprod0 with h1 | hb0
  · rcases mul_eq_zero.mp h1 with h2 | hbc0
    · apply ha
      refine Polynomial.funext fun u ↦ ?_
      have hval := congrArg (Polynomial.eval (2 * u - z₀)) (eq_zero_of_pow_eq_zero h2)
      simp only [Polynomial.eval_comp, mid, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hval
      simpa [show (1 / 2 : ℂ) * (2 * u - z₀ + z₀) = u by ring] using hval
    · exact hbz₀ (by simpa using congrArg (Polynomial.eval 0) hbc0)
  · exact hb hb0

private lemma stability_normSq_identity_poly {s : ℕ} (T : ButcherTableau s) (ε : ℝ) (hε : 0 < ε)
    (hid : ∀ u v : ℝ, 0 < u → u < ε → |v| < ε →
      Complex.normSq (T.stabilityFunction ((u : ℂ) + Complex.I * (v : ℂ))) =
        Complex.normSq (T.stabilityFunction (u : ℂ)))
    (hdet : ∀ z : ℂ, ‖z‖ < 2 * ε → (T.stabilityPencil z).det ≠ 0) :
    ∀ z w : ℂ,
      ((stabilityNum T).map (algebraMap ℝ ℂ)).eval z *
          ((stabilityNum T).map (algebraMap ℝ ℂ)).eval w *
          ((stabilityDenom T).map (algebraMap ℝ ℂ)).eval ((z + w) / 2) ^ 2 =
        ((stabilityNum T).map (algebraMap ℝ ℂ)).eval ((z + w) / 2) ^ 2 *
          ((stabilityDenom T).map (algebraMap ℝ ℂ)).eval z *
          ((stabilityDenom T).map (algebraMap ℝ ℂ)).eval w := by
  let Pℂ : Polynomial ℂ := (stabilityNum T).map (algebraMap ℝ ℂ)
  let Qℂ : Polynomial ℂ := (stabilityDenom T).map (algebraMap ℝ ℂ)
  change ∀ z w : ℂ, Pℂ.eval z * Pℂ.eval w * Qℂ.eval ((z + w) / 2) ^ 2 =
    Pℂ.eval ((z + w) / 2) ^ 2 * Qℂ.eval z * Qℂ.eval w
  have hP_eval : ∀ z : ℂ, Pℂ.eval z = Polynomial.aeval z (stabilityNum T) := fun z ↦ by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
  have hQ_eval : ∀ z : ℂ, Qℂ.eval z = (T.stabilityPencil z).det := fun z ↦ by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, aeval_complex_stabilityDenom T]
  have hconj_hom : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ :=
    RingHom.ext Complex.conj_ofReal
  have hconj_eval : ∀ (R : Polynomial ℝ) (z : ℂ),
      (R.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
        starRingEnd ℂ ((R.map (algebraMap ℝ ℂ)).eval z) := fun R z ↦ by
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, hconj_hom]
  have hP_conj : ∀ z : ℂ, Pℂ.eval (starRingEnd ℂ z) = starRingEnd ℂ (Pℂ.eval z) :=
    hconj_eval (stabilityNum T)
  have hQ_conj : ∀ z : ℂ, Qℂ.eval (starRingEnd ℂ z) = starRingEnd ℂ (Qℂ.eval z) :=
    hconj_eval (stabilityDenom T)
  have hpoly_uv : ∀ u v : ℝ, 0 < u → u < ε → |v| < ε →
      Pℂ.eval ((u : ℂ) + Complex.I * (v : ℂ)) * Pℂ.eval ((u : ℂ) - Complex.I * (v : ℂ)) *
          Qℂ.eval (u : ℂ) ^ 2 =
        Pℂ.eval (u : ℂ) ^ 2 * Qℂ.eval ((u : ℂ) + Complex.I * (v : ℂ)) *
          Qℂ.eval ((u : ℂ) - Complex.I * (v : ℂ)) := by
    intro u v hu0 huε hvε
    have hnorm_uv : ‖(u : ℂ) + Complex.I * (v : ℂ)‖ < 2 * ε :=
      (norm_add_le _ _).trans_lt (by
        simpa [Complex.norm_real, abs_of_pos hu0, two_mul] using add_lt_add huε hvε)
    have hnorm_u : ‖(u : ℂ)‖ < 2 * ε := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]; linarith
    have hdet_uv : (T.stabilityPencil ((u : ℂ) + Complex.I * (v : ℂ))).det ≠ 0 := hdet _ hnorm_uv
    have hdet_u : (T.stabilityPencil (u : ℂ)).det ≠ 0 := hdet _ hnorm_u
    have hQ_uv : Qℂ.eval ((u : ℂ) + Complex.I * (v : ℂ)) ≠ 0 := by rwa [hQ_eval]
    have hQ_u : Qℂ.eval (u : ℂ) ≠ 0 := by rwa [hQ_eval]
    have hconj_eq : starRingEnd ℂ ((u : ℂ) + Complex.I * (v : ℂ)) =
        (u : ℂ) - Complex.I * (v : ℂ) := by
      simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    have hQ_uv_conj : Qℂ.eval ((u : ℂ) - Complex.I * (v : ℂ)) ≠ 0 := by
      rw [← hconj_eq, hQ_conj]
      exact fun h0 ↦ hQ_uv (by have := congrArg (starRingEnd ℂ) h0; rwa [map_zero,
        starRingEnd_self_apply] at this)
    have hhid := congrArg (fun r : ℝ ↦ (r : ℂ)) (hid u v hu0 huε hvε)
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self,
      stabilityFunction_eq_aeval_div T hdet_uv, stabilityFunction_eq_aeval_div T hdet_u,
      aeval_complex_stabilityDenom T, aeval_complex_stabilityDenom T,
      ← hP_eval, ← hP_eval, ← hQ_eval, ← hQ_eval] at hhid
    rw [map_div₀, map_div₀, ← hP_conj, ← hQ_conj, ← hP_conj, ← hQ_conj, Complex.conj_ofReal,
      hconj_eq] at hhid
    field_simp [hQ_uv, hQ_uv_conj, hQ_u] at hhid
    linear_combination hhid
  have hpoly_uc : ∀ (u : ℝ), 0 < u → u < ε → ∀ z : ℂ,
      Pℂ.eval ((u : ℂ) + Complex.I * z) * Pℂ.eval ((u : ℂ) - Complex.I * z) *
          Qℂ.eval (u : ℂ) ^ 2 =
        Pℂ.eval (u : ℂ) ^ 2 * Qℂ.eval ((u : ℂ) + Complex.I * z) *
          Qℂ.eval ((u : ℂ) - Complex.I * z) := by
    intro u hu0 huε z
    let Φ₁ : Polynomial ℂ :=
      Pℂ.comp (Polynomial.C (u : ℂ) + Polynomial.C Complex.I * Polynomial.X) *
        Pℂ.comp (Polynomial.C (u : ℂ) - Polynomial.C Complex.I * Polynomial.X) *
        Polynomial.C (Qℂ.eval (u : ℂ) ^ 2) -
      Polynomial.C (Pℂ.eval (u : ℂ) ^ 2) *
        Qℂ.comp (Polynomial.C (u : ℂ) + Polynomial.C Complex.I * Polynomial.X) *
        Qℂ.comp (Polynomial.C (u : ℂ) - Polynomial.C Complex.I * Polynomial.X)
    have hΦ₁0 : Φ₁ = 0 := eq_zero_of_eval_seq_zero Φ₁ hε fun k ↦ by
      have hk_pos : 0 < ε / (k + 2 : ℝ) := by positivity
      have hk_abs : |ε / (k + 2 : ℝ)| < ε :=
        (abs_of_pos hk_pos).symm ▸ div_lt_self hε (by linarith)
      simpa [Φ₁, sub_eq_zero] using hpoly_uv u (ε / (k + 2 : ℝ)) hu0 huε hk_abs
    simpa [Φ₁, sub_eq_zero] using congrArg (Polynomial.eval z) hΦ₁0
  intro z w
  let Ψ : Polynomial ℂ :=
    Polynomial.C (Pℂ.eval z) * Pℂ.comp (2 * Polynomial.X - Polynomial.C z) * Qℂ ^ 2 -
      Pℂ ^ 2 * Polynomial.C (Qℂ.eval z) * Qℂ.comp (2 * Polynomial.X - Polynomial.C z)
  have hΨ0 : Ψ = 0 := eq_zero_of_eval_seq_zero Ψ hε fun k ↦ by
    have hk_pos : 0 < ε / (k + 2 : ℝ) := by positivity
    have hk_lt : ε / (k + 2 : ℝ) < ε := div_lt_self hε (by linarith)
    let uk : ℂ := ((ε / (k + 2 : ℝ) : ℝ) : ℂ)
    have hspec := hpoly_uc (ε / (k + 2 : ℝ)) hk_pos hk_lt (-Complex.I * (z - uk))
    have h1 : uk + Complex.I * (-Complex.I * (z - uk)) = z := by
      calc uk + Complex.I * (-Complex.I * (z - uk))
          = uk - (Complex.I * Complex.I) * (z - uk) := by ring
        _ = z := by rw [Complex.I_mul_I]; ring
    have h2 : uk - Complex.I * (-Complex.I * (z - uk)) = 2 * uk - z := by
      calc uk - Complex.I * (-Complex.I * (z - uk))
          = uk + (Complex.I * Complex.I) * (z - uk) := by ring
        _ = 2 * uk - z := by rw [Complex.I_mul_I]; ring
    rw [h1, h2] at hspec
    simpa [uk, Ψ, sub_eq_zero] using hspec
  have hval := congrArg (Polynomial.eval ((z + w) / 2)) hΨ0
  have h2 : 2 * ((z + w) / 2) - z = w := by ring
  simp only [Ψ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_zero, h2, sub_eq_zero] at hval
  exact hval

private lemma stability_normSq_identity_implies_weight_sum_zero {s : ℕ} (T : ButcherTableau s)
    (ε : ℝ) (hε : 0 < ε)
    (hid : ∀ u v : ℝ, 0 < u → u < ε → |v| < ε →
      Complex.normSq (T.stabilityFunction ((u : ℂ) + Complex.I * (v : ℂ))) =
        Complex.normSq (T.stabilityFunction (u : ℂ)))
    (hdet : ∀ z : ℂ, ‖z‖ < 2 * ε → (T.stabilityPencil z).det ≠ 0) :
    (∑ i : Fin s, T.weights i) = 0 := by
  let Pℂ : Polynomial ℂ := (stabilityNum T).map (algebraMap ℝ ℂ)
  let Qℂ : Polynomial ℂ := (stabilityDenom T).map (algebraMap ℝ ℂ)
  have hP_eval : ∀ z : ℂ, Pℂ.eval z = Polynomial.aeval z (stabilityNum T) := fun z ↦ by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
  have hQ_eval : ∀ z : ℂ, Qℂ.eval z = (T.stabilityPencil z).det := fun z ↦ by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, aeval_complex_stabilityDenom T]
  have hP0 : Pℂ.eval 0 = 1 := by
    dsimp only [Pℂ]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      eval_zero_stabilityNum T, map_one]
  have hQ0 : Qℂ.eval 0 = 1 := by rw [hQ_eval, T.stabilityPencil_zero, Matrix.det_one]
  have hP_ne : Pℂ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, Polynomial.eval_zero] at hP0)
  have hQ_ne : Qℂ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, Polynomial.eval_zero] at hQ0)
  have hpoly_zw : ∀ z w : ℂ,
      Pℂ.eval z * Pℂ.eval w * Qℂ.eval ((z + w) / 2) ^ 2 =
        Pℂ.eval ((z + w) / 2) ^ 2 * Qℂ.eval z * Qℂ.eval w :=
    stability_normSq_identity_poly T ε hε hid hdet
  let g : Polynomial ℂ := EuclideanDomain.gcd Pℂ Qℂ
  obtain ⟨p, hp_eq⟩ := EuclideanDomain.gcd_dvd_left Pℂ Qℂ
  obtain ⟨q, hq_eq⟩ := EuclideanDomain.gcd_dvd_right Pℂ Qℂ
  have hg_ne : g ≠ 0 := fun h0 ↦ hQ_ne (by dsimp only [g] at h0; rw [hq_eq, h0, zero_mul])
  have hp_ne : p ≠ 0 := fun h0 ↦ hP_ne (by rw [hp_eq, h0, mul_zero])
  have hq_ne : q ≠ 0 := fun h0 ↦ hQ_ne (by rw [hq_eq, h0, mul_zero])
  have hcop : IsCoprime p q := by
    refine ⟨EuclideanDomain.gcdA Pℂ Qℂ, EuclideanDomain.gcdB Pℂ Qℂ, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab Pℂ Qℂ
    change g = Pℂ * EuclideanDomain.gcdA Pℂ Qℂ + Qℂ * EuclideanDomain.gcdB Pℂ Qℂ at hbez
    conv_rhs at hbez => lhs; arg 1; rw [hp_eq]
    conv_rhs at hbez => rhs; arg 1; rw [hq_eq]
    have hmul : g * 1 = g * (EuclideanDomain.gcdA Pℂ Qℂ * p + EuclideanDomain.gcdB Pℂ Qℂ * q) := by
      calc g * 1 = g := mul_one g
        _ = g * p * EuclideanDomain.gcdA Pℂ Qℂ + g * q * EuclideanDomain.gcdB Pℂ Qℂ := hbez
        _ = g * (EuclideanDomain.gcdA Pℂ Qℂ * p + EuclideanDomain.gcdB Pℂ Qℂ * q) := by ring
    exact (mul_left_cancel₀ hg_ne hmul).symm
  have hp_ev : ∀ t : ℂ, Pℂ.eval t = g.eval t * p.eval t := fun t ↦ by
    conv_lhs => rw [hp_eq]
    rw [Polynomial.eval_mul]
  have hq_ev : ∀ t : ℂ, Qℂ.eval t = g.eval t * q.eval t := fun t ↦ by
    conv_lhs => rw [hq_eq]
    rw [Polynomial.eval_mul]
  have hpq_zw : ∀ z w : ℂ,
      p.eval z * p.eval w * q.eval ((z + w) / 2) ^ 2 =
        p.eval ((z + w) / 2) ^ 2 * q.eval z * q.eval w := by
    have hpq_w : ∀ w : ℂ, g.eval w ≠ 0 → ∀ z : ℂ,
        p.eval z * p.eval w * q.eval ((z + w) / 2) ^ 2 =
          p.eval ((z + w) / 2) ^ 2 * q.eval z * q.eval w := by
      intro w hgw z
      let mid : Polynomial ℂ := Polynomial.C (1 / 2 : ℂ) * (Polynomial.X + Polynomial.C w)
      let bad : Polynomial ℂ := g * g.comp mid
      have hmid_ne : g.comp mid ≠ 0 := fun h0 ↦ hg_ne <| Polynomial.funext fun u ↦ by
        have hval := congrArg (Polynomial.eval (2 * u - w)) h0
        simp only [Polynomial.eval_comp, mid, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hval
        simpa [show (1 / 2 : ℂ) * (2 * u - w + w) = u by ring] using hval
      let Fz : Polynomial ℂ := p * Polynomial.C (p.eval w) * (q.comp mid) ^ 2 -
        (p.comp mid) ^ 2 * q * Polynomial.C (q.eval w)
      have hFz0 : Fz = 0 := eq_zero_of_cofinite_eval_zero Fz bad.roots.toFinset fun u hu ↦ by
        have hbu : bad.eval u ≠ 0 := fun h0 ↦ hu <|
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero hg_ne hmid_ne)).mpr h0)
        have hgu : g.eval u ≠ 0 := fun h0 ↦ hbu (by simp [bad, h0])
        have hgmid : g.eval ((u + w) / 2) ≠ 0 := fun h0 ↦ hbu <| by
          have hmid_eq : (g.comp mid).eval u = g.eval ((u + w) / 2) := by
            simp only [Polynomial.eval_comp, mid, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X]; ring_nf
          simp [bad, hmid_eq, h0]
        have hfull := hpoly_zw u w
        rw [hp_ev u, hp_ev w, hq_ev ((u + w) / 2), hp_ev ((u + w) / 2), hq_ev u, hq_ev w] at hfull
        have hprod_ne : g.eval u * g.eval w * g.eval ((u + w) / 2) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero hgu hgw) (pow_ne_zero 2 hgmid)
        have hres := mul_left_cancel₀ hprod_ne (by linear_combination hfull :
          g.eval u * g.eval w * g.eval ((u + w) / 2) ^ 2 *
            (p.eval u * p.eval w * q.eval ((u + w) / 2) ^ 2) =
          g.eval u * g.eval w * g.eval ((u + w) / 2) ^ 2 *
            (p.eval ((u + w) / 2) ^ 2 * q.eval u * q.eval w))
        have hmid_eq : (1 / 2 : ℂ) * (u + w) = (u + w) / 2 := by ring
        simp only [Fz, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_comp, mid, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
          hmid_eq, sub_eq_zero]
        exact hres
      have hmid_eq : (1 / 2 : ℂ) * (z + w) = (z + w) / 2 := by ring
      have hval := congrArg (Polynomial.eval z) hFz0
      simp only [Fz, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_comp, mid, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_zero, hmid_eq, sub_eq_zero] at hval
      exact hval
    intro z w
    let mid : Polynomial ℂ := Polynomial.C (1 / 2 : ℂ) * (Polynomial.C z + Polynomial.X)
    let Fw : Polynomial ℂ := Polynomial.C (p.eval z) * p * (q.comp mid) ^ 2 -
      (p.comp mid) ^ 2 * Polynomial.C (q.eval z) * q
    have hFw0 : Fw = 0 := eq_zero_of_cofinite_eval_zero Fw g.roots.toFinset fun u hu ↦ by
      have hgu : g.eval u ≠ 0 := fun h0 ↦ hu <|
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg_ne).mpr h0)
      have hmid_eq : (1 / 2 : ℂ) * (z + u) = (z + u) / 2 := by ring
      simp only [Fw, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_comp, mid, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        hmid_eq, sub_eq_zero]
      exact hpq_w u hgu z
    have hmid_eq : (1 / 2 : ℂ) * (z + w) = (z + w) / 2 := by ring
    have hval := congrArg (Polynomial.eval w) hFw0
    simp only [Fw, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_comp, mid, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_zero, hmid_eq, sub_eq_zero] at hval
    exact hval
  have hp_deg := poly_degree_le_zero_of_mul_comp_eq_zero hp_ne hq_ne hcop hpq_zw
  have hq_deg := poly_degree_le_zero_of_mul_comp_eq_zero hq_ne hp_ne hcop.symm fun z w ↦ by
    have h := hpq_zw z w; linear_combination -h
  let a : ℂ := p.coeff 0
  let b : ℂ := q.coeff 0
  have ha : p = Polynomial.C a := Polynomial.eq_C_of_degree_le_zero hp_deg
  have hb : q = Polynomial.C b := Polynomial.eq_C_of_degree_le_zero hq_deg
  have hg0 : g.eval 0 ≠ 0 := fun h0 ↦ zero_ne_one (by
    have h1 := hQ0; rwa [hq_ev 0, h0, zero_mul] at h1)
  have hab_eq : a = b := by
    have hp0_val := hP0; have hq0_val := hQ0
    rw [hp_ev 0, ha, Polynomial.eval_C] at hp0_val
    rw [hq_ev 0, hb, Polynomial.eval_C] at hq0_val
    exact mul_left_cancel₀ hg0 (hp0_val.trans hq0_val.symm)
  have hdot_zero : ∀ u : ℝ, 0 < u → u < ε →
      dotProduct T.complexWeights ((T.stabilityPencil (u : ℂ))⁻¹ *ᵥ 1) = 0 := by
    intro u hu0 huε
    have hnorm_u : ‖(u : ℂ)‖ < 2 * ε := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]; linarith
    have hdet_u : (T.stabilityPencil (u : ℂ)).det ≠ 0 := hdet _ hnorm_u
    have hQu_ne : Qℂ.eval (u : ℂ) ≠ 0 := by rwa [hQ_eval]
    have hbu_ne : b ≠ 0 := fun hb0 ↦ hQu_ne (by
      rw [hq_ev (u : ℂ), hb, hb0, map_zero, Polynomial.eval_zero, mul_zero])
    have hgu_ne : g.eval (u : ℂ) ≠ 0 := fun h0 ↦ hQu_ne (by
      rw [hq_ev (u : ℂ), h0, zero_mul])
    have hstab_one : T.stabilityFunction (u : ℂ) = 1 := by
      rw [stabilityFunction_eq_aeval_div T hdet_u, aeval_complex_stabilityDenom T,
        ← hP_eval, ← hQ_eval, hp_ev (u : ℂ), hq_ev (u : ℂ), ha, hb, hab_eq, Polynomial.eval_C]
      exact div_self (mul_ne_zero hgu_ne hbu_ne)
    rw [T.stabilityFunction_of_det_ne_zero hdet_u] at hstab_one
    have hmul0 :
        (u : ℂ) * dotProduct T.complexWeights ((T.stabilityPencil (u : ℂ))⁻¹ *ᵥ 1) = 0 := by
      linear_combination hstab_one
    exact (mul_eq_zero.mp hmul0).resolve_left (Complex.ofReal_ne_zero.mpr hu0.ne')
  have hcont_dot : ContinuousAt
      (fun z : ℂ ↦ dotProduct T.complexWeights ((T.stabilityPencil z)⁻¹ *ᵥ 1)) 0 := by
    have hpen_cont : ContinuousAt T.stabilityPencil 0 := by
      change ContinuousAt (fun z i j ↦ T.stabilityPencil z i j) 0
      rw [continuousAt_pi]; intro i; rw [continuousAt_pi]; intro j
      simp only [stabilityPencil_apply]
      exact continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
    have hinv_cont : ContinuousAt Inv.inv (T.stabilityPencil 0) := by
      refine continuousAt_matrix_inv (T.stabilityPencil 0) ?_
      rw [T.stabilityPencil_zero, Matrix.det_one, Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero
    exact (continuous_const.dotProduct
      (continuous_id.matrix_mulVec continuous_const)).continuousAt.comp
      (hinv_cont.comp hpen_cont)
  let seq : ℕ → ℂ := fun k ↦ ((ε / (k + 2 : ℝ) : ℝ) : ℂ)
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (𝓝 0) := by
    have hreal : Filter.Tendsto (fun k : ℕ ↦ ε / (k + 2 : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 (tendsto_natCast_atTop_atTop))
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr (fun _ ↦ rfl)
  have hconst : Filter.Tendsto
      (fun k : ℕ ↦ dotProduct T.complexWeights ((T.stabilityPencil (seq k))⁻¹ *ᵥ 1))
      Filter.atTop (𝓝 0) := by
    have hev : ∀ k : ℕ,
        dotProduct T.complexWeights ((T.stabilityPencil (seq k))⁻¹ *ᵥ 1) = 0 := fun k ↦
      hdot_zero (ε / (k + 2 : ℝ)) (by positivity) (div_lt_self hε (by linarith))
    simp_rw [hev]
    exact tendsto_const_nhds
  have h0_eq : dotProduct T.complexWeights ((T.stabilityPencil 0)⁻¹ *ᵥ 1) = 0 :=
    tendsto_nhds_unique (hcont_dot.tendsto.comp hseq_tendsto) hconst
  rw [T.stabilityPencil_zero, inv_one, Matrix.one_mulVec] at h0_eq
  exact Complex.ofReal_injective (by simpa [dotProduct, complexWeights_apply] using h0_eq)

/-- **Sharp General Non-Preservation of Irreducible Quadratic Second Integrals**: for every
Runge–Kutta Butcher tableau `T` with nonzero weight sum (`∑ i, T.weights i ≠ 0`) and every nonzero
step size `h ≠ 0`, there exist a polynomial vector field `f` and nonzero cofactor `c ≠ 0` such that
`lightConeQuad` is a Darboux polynomial of `f` (a genuine non-first-integral quadratic second
integral), the induced ODE is globally Lipschitz with contraction constant satisfying
`|h| * T.rowSumNorm * L ≤ 1 / 2`, some point `x₀` on the zero level set
`eval x₀ lightConeQuad = 0` leaves the zero level set for every stage solution (in particular under
`T.rkStep`), and no discrete cofactor `cTilde` makes `eval · lightConeQuad` a discrete second
integral of `T.rkStep`. -/
theorem not_forall_preserves_lightConeQuad {s : ℕ} (T : ButcherTableau s)
    (hb : ∑ i : Fin s, T.weights i ≠ 0) {h : ℝ} (hh : h ≠ 0) :
    ∃ (f : Fin 3 → MvPolynomial (Fin 3) ℝ) (c : MvPolynomial (Fin 3) ℝ) (L : ℝ) (hL : 0 ≤ L)
      (hf : ∀ u v : Fin 3 → ℝ,
        ‖(fun x i ↦ eval x (f i)) u - (fun x i ↦ eval x (f i)) v‖ ≤
          L * ‖u - v‖)
      (hcontr : |h| * T.rowSumNorm * L ≤ 1 / 2),
      c ≠ 0 ∧ IsDarbouxPolynomial f lightConeQuad c ∧
        (∃ x₀ : Fin 3 → ℝ, ∃ Y : Fin s → Fin 3 → ℝ,
          T.IsStageSolution (fun x i ↦ eval x (f i)) h x₀ Y ∧
            eval x₀ lightConeQuad = 0 ∧
            eval
              (T.stageOut (fun x i ↦ eval x (f i)) h x₀ Y)
              lightConeQuad ≠ 0) ∧
        ∀ cTilde : (Fin 3 → ℝ) → ℝ,
          ¬ IsDiscreteSecondIntegral
              (T.rkStep hf hL (by norm_num) hcontr)
              (fun x ↦ eval x lightConeQuad) cTilde := by
  obtain ⟨r, hr_pos, hr⟩ := exists_stability_nonvanishing_radius T
  let M : ℝ := |h| * T.rowSumNorm + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg)
    zero_lt_one
  let δ : ℝ := min (r / (4 * |h|)) (1 / (4 * M))
  have hδ_pos : 0 < δ :=
    lt_min (div_pos hr_pos (by positivity)) (div_pos zero_lt_one (by positivity))
  let ε : ℝ := δ * |h|
  have hε_pos : 0 < ε := mul_pos hδ_pos (abs_pos.mpr hh)
  have hdet_2ε : ∀ z : ℂ, ‖z‖ < 2 * ε → (T.stabilityPencil z).det ≠ 0 := fun z hz ↦ by
    refine hr z (hz.trans_le ?_)
    have hmul : δ * (4 * |h|) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    change 2 * (δ * |h|) ≤ r; linarith
  have hex_bad : ∃ u v : ℝ, 0 < u ∧ u < ε ∧ |v| < ε ∧
      Complex.normSq (T.stabilityFunction ((u : ℂ) + Complex.I * (v : ℂ))) ≠
        Complex.normSq (T.stabilityFunction (u : ℂ)) := by
    by_contra hall; push Not at hall
    exact hb (stability_normSq_identity_implies_weight_sum_zero T ε hε_pos hall hdet_2ε)
  obtain ⟨u, v, hu0, huε, hvε, hbad⟩ := hex_bad
  let lam : ℝ := u / h
  let om : ℝ := -v / h
  have hlam_abs : |lam| < δ := by
    rw [show lam = u / h from rfl, abs_div, div_lt_iff₀ (abs_pos.mpr hh)]; rwa [abs_of_pos hu0]
  have hom_abs : |om| < δ := by
    rw [show om = -v / h from rfl, abs_div, abs_neg, div_lt_iff₀ (abs_pos.mpr hh)]; exact hvε
  let fReal : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun x i ↦ eval x (linearLightConeField lam om i)
  let L : ℝ := |lam| + |om|
  have hL : 0 ≤ L := by positivity
  have hf_lip : ∀ a b : Fin 3 → ℝ, ‖fReal a - fReal b‖ ≤ L * ‖a - b‖ :=
    lipschitz_eval_linearLightConeField lam om
  have hcontr : |h| * T.rowSumNorm * L ≤ 1 / 2 := by
    have hδ_le : δ ≤ 1 / (4 * M) := min_le_right _ _
    have hL_le : L ≤ 1 / (2 * M) := calc
      L = |lam| + |om| := rfl
      _ ≤ δ + δ := add_le_add hlam_abs.le hom_abs.le
      _ ≤ 1 / (4 * M) + 1 / (4 * M) := add_le_add hδ_le hδ_le
      _ = 1 / (2 * M) := by field_simp [hM_pos.ne']; ring
    exact (mul_le_mul (by linarith [show M = |h| * T.rowSumNorm + 1 by rfl]) hL_le hL
      hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
  have hlam_h : lam * h = u := div_mul_cancel₀ u hh
  have hom_h : -om * h = v := by dsimp only [om]; field_simp [hh]
  have hz₁_eq : ((lam : ℂ) - Complex.I * om) * h = (u : ℂ) + Complex.I * (v : ℂ) := by
    have h1 : ((lam : ℂ) - Complex.I * om) * h =
        ((lam * h : ℝ) : ℂ) + Complex.I * ((-om * h : ℝ) : ℂ) := by push_cast; ring
    rw [h1, hlam_h, hom_h]
  have hz₂_eq : ((lam * h : ℝ) : ℂ) = (u : ℂ) := by rw [hlam_h]
  have hdet₁ : (T.stabilityPencil (((lam : ℂ) - Complex.I * om) * h)).det ≠ 0 := by
    rw [hz₁_eq]; refine hdet_2ε _ ((norm_add_le _ _).trans_lt ?_)
    simpa [Complex.norm_real, abs_of_pos hu0, two_mul] using add_lt_add huε hvε
  have hdet₂ : (T.stabilityPencil ((lam * h : ℝ) : ℂ)).det ≠ 0 := by
    rw [hz₂_eq]
    refine hdet_2ε _ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]; linarith)
  obtain ⟨hY_sol, hY_out⟩ := stage_and_stageOut_linearLightConeField T lam om h hdet₁ hdet₂
  set Y : Fin s → Fin 3 → ℝ := _
  have hY_out_ne : eval (T.stageOut fReal h ![1, 0, 1] Y) lightConeQuad ≠
      0 := by rw [hY_out, hz₁_eq, hz₂_eq]; exact sub_ne_zero.mpr hbad
  have hx0_zero : eval ![1, 0, 1] lightConeQuad = 0 := by
    simp [eval_lightConeQuad]
  have hc_ne : (C (2 * lam) : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
    intro h0
    have h2lam : 2 * lam = 0 := by simpa using congrArg (eval 0) h0
    exact mul_ne_zero two_ne_zero (div_ne_zero hu0.ne' hh) h2lam
  refine ⟨linearLightConeField lam om, C (2 * lam), L, hL, hf_lip, hcontr,
    hc_ne, isDarbouxPolynomial_linearLightConeField lam om,
    ⟨![1, 0, 1], Y, hY_sol, hx0_zero, hY_out_ne⟩, ?_⟩
  intro cTilde hdisc
  have hY_eq := T.eq_stages_of_isStageSolution hf_lip hL (by norm_num) hcontr hY_sol
  have hrk_eq : T.rkStep hf_lip hL (by norm_num) hcontr ![1, 0, 1] =
      T.stageOut fReal h ![1, 0, 1] Y := by
    rw [rkStep_apply]
    change T.stageOut fReal h ![1, 0, 1] (T.stages hf_lip hL (by norm_num) hcontr ![1, 0, 1]) = _
    rw [← hY_eq]
  have hstep_zero := isDiscreteSecondIntegral_iff.mp hdisc ![1, 0, 1]
  rw [hx0_zero, mul_zero, hrk_eq] at hstep_zero
  exact hY_out_ne hstep_zero

/-- Specialization of `not_forall_preserves_lightConeQuad` to every order-1
Runge–Kutta Butcher tableau (`∑ i, T.weights i = 1 ≠ 0`) and nonzero step size `h ≠ 0`, yielding a
nonzero-cofactor (`c ≠ 0`) irreducible quadratic Darboux polynomial not preserved by `T.rkStep`. -/
theorem isOrderOne_not_forall_preserves_lightConeQuad {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsOrderOne) {h : ℝ} (hh : h ≠ 0) :
    ∃ (f : Fin 3 → MvPolynomial (Fin 3) ℝ) (c : MvPolynomial (Fin 3) ℝ) (L : ℝ) (hL : 0 ≤ L)
      (hf : ∀ u v : Fin 3 → ℝ,
        ‖(fun x i ↦ eval x (f i)) u - (fun x i ↦ eval x (f i)) v‖ ≤
          L * ‖u - v‖)
      (hcontr : |h| * T.rowSumNorm * L ≤ 1 / 2),
      c ≠ 0 ∧ IsDarbouxPolynomial f lightConeQuad c ∧
        (∃ x₀ : Fin 3 → ℝ, ∃ Y : Fin s → Fin 3 → ℝ,
          T.IsStageSolution (fun x i ↦ eval x (f i)) h x₀ Y ∧
            eval x₀ lightConeQuad = 0 ∧
            eval
              (T.stageOut (fun x i ↦ eval x (f i)) h x₀ Y)
              lightConeQuad ≠ 0) ∧
        ∀ cTilde : (Fin 3 → ℝ) → ℝ,
          ¬ IsDiscreteSecondIntegral
              (T.rkStep hf hL (by norm_num) hcontr)
              (fun x ↦ eval x lightConeQuad) cTilde :=
  not_forall_preserves_lightConeQuad T (by rw [isOrderOne_iff.mp hT]; exact one_ne_zero) hh

/-- **Sharpness Witness for Zero Weight Sum**: there exists an explicit 2-stage Butcher tableau `T`
with `T.matrix = 0`, nonzero weight vector `T.weights ≠ 0`, vanishing weight sum
`∑ i, T.weights i = 0`, and nonzero Burrage–Butcher matrix `T.burrageButcherMatrix ≠ 0` such that
`T.explicitStep f h = id` for every vector field `f` and step size `h : ℝ`. Consequently `T`
preserves every polynomial `p` (in particular the irreducible quadratic `lightConeQuad`) with
discrete cofactor `1` for every ODE `f` and every `h : ℝ`, showing that the hypothesis
`∑ i, T.weights i ≠ 0` in `not_forall_preserves_lightConeQuad` is sharp and cannot be weakened to
`T.weights ≠ 0` (even though `burrageButcher_and_quadStageTensor_eq_zero_iff` characterizes
simultaneous vanishing of both quadratic-expansion tensors by `T.matrix = 0 ∧ T.weights = 0`). -/
theorem exists_zeroWeightSum_preserves_all_quad :
    ∃ T : ButcherTableau 2,
      T.IsExplicit ∧ T.matrix = 0 ∧ T.weights ≠ 0 ∧ (∑ i : Fin 2, T.weights i = 0) ∧
        T.burrageButcherMatrix ≠ 0 ∧
        (∀ {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ), T.explicitStep f h = id) ∧
        (∀ {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ) (p : MvPolynomial (Fin n) ℝ),
          IsDiscreteSecondIntegral (T.explicitStep f h) (fun x ↦ eval x p) (fun _ ↦ 1)) ∧
        (∀ (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (h : ℝ),
          IsDiscreteSecondIntegral (T.explicitStep f h) (fun x ↦ eval x lightConeQuad)
            (fun _ ↦ 1)) := by
  let T : ButcherTableau 2 := ⟨0, ![1, -1], ![0, 0]⟩
  have hStep : ∀ {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : ℝ), T.explicitStep f h = id := by
    intro n f h
    funext x
    have hStages : ∀ i : Fin 2, T.explicitStages f h x i = x := fun i ↦ by
      rw [explicitStages_apply]
      have hzero : ∀ j : Fin 2,
          (if (j : ℕ) < (i : ℕ) then T.matrix i j • f (T.explicitStages f h x j) else 0) = 0 :=
        fun j ↦ by
          split_ifs
          · change (0 : ℝ) • f (T.explicitStages f h x j) = 0
            exact zero_smul ℝ _
          · rfl
      simp_rw [hzero, Finset.sum_const_zero, smul_zero, add_zero]
    rw [explicitStep_apply, stageOut_apply, id_eq]
    simp_rw [hStages, Fin.sum_univ_two]
    change x + h • ((1 : ℝ) • f x + (-1 : ℝ) • f x) = x
    rw [one_smul, neg_one_smul, add_neg_cancel, smul_zero, add_zero]
  refine ⟨T, ?_, rfl, ?_, ?_, ?_, hStep, ?_, ?_⟩
  · rw [isExplicit_iff]
    intro i j _
    rfl
  · intro h0
    have h1 := congrFun h0 0
    change (1 : ℝ) = 0 at h1
    exact one_ne_zero h1
  · rw [Fin.sum_univ_two]
    change (1 : ℝ) + (-1 : ℝ) = 0
    exact add_neg_cancel 1
  · intro h0
    have h1 := congrFun (congrFun h0 0) 0
    rw [burrageButcherMatrix_apply] at h1
    change (1 : ℝ) * 0 + 1 * 0 - 1 * 1 = 0 at h1
    norm_num at h1
  · intro n f h p
    rw [hStep f h, isDiscreteSecondIntegral_iff]
    intro x
    rw [id_eq, one_mul]
  · intro f h
    rw [hStep f h, isDiscreteSecondIntegral_iff]
    intro x
    rw [id_eq, one_mul]

end NonPreservation

end Papers.arxiv_2105_10929
