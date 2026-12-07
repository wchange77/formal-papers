module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Chen Ling, Hong Yan, "Dual
   Quaternions and Dual Quaternion Vectors", arXiv:2111.04491, https://arxiv.org/abs/2111.04491.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.DualQuaternion
public import Mathlib.Analysis.Quaternion
public import Papers.arxiv_2111_04491.DualNumberOrder

import Mathlib.Tactic.Ring

/-!
# Mixed Product Sum of Quaternions and Magnitude of Dual Quaternions

This module formalizes Sections 4 and 5 of Liqun Qi, Chen Ling, and Hong Yan,
*Dual Quaternions and Dual Quaternion Vectors* (`arXiv:2111.04491`), inside
`namespace Papers.arxiv_2111_04491` under standard Lean axioms, building on Hamilton's real
quaternions `ℍ[ℝ]` (`Mathlib.Analysis.Quaternion`), dual
quaternion algebra equivalences (`PaperLib.Algebra.Quaternion.DualQuaternion`), and the
lexicographic total order, square root, and absolute value on `ℝ[ε]`
(`Papers.arxiv_2111_04491.DualNumberOrder`):

1. **Quaternion norm, inverse, and mixed product sum (Section 4)**: coordinate norm and inverse
   identities on `ℍ[ℝ]`, all five norm and conjugation laws of Proposition 4.1, and Theorem 4.2
   proving that the symmetric mixed conjugate sums `p * star q + q * star p` and
   `star p * q + star q * p` coincide with the real scalar
   `2 * p.re * q.re + 2 * p.imI * q.imI + 2 * p.imJ * q.imJ + 2 * p.imK * q.imK = 2 * inner ℝ p q`.
2. **Componentwise conjugation and invertibility on dual quaternions (Section 5)**: scoped
   `Star`, `InvolutiveStar`, `StarAddMonoid`, and `StarRing` instances on `R[ε]` modeling
   $q^* = q_{\mathrm{st}}^* + q_{\mathcal{I}}^*\varepsilon$, compatibility with
   `Quaternion.dualNumberEquiv : ℍ[R[ε]] ≃ₐ[R] ℍ[R][ε]`, and specialization of appreciable
   invertibility and the first-order inverse formula `q⁻¹ = inl q.fst⁻¹ - inr (q.fst⁻¹ * q.snd *
   q.fst⁻¹)` to `ℍ[ℝ][ε]`.
3. **Dual quaternion reduced norm and magnitude (Section 5, Theorem 5.1)**: the `ℝ[ε]`-valued
   squared norm `dualNormSq` ($q q^*$) and piecewise `ℝ[ε]`-valued magnitude
   `dualMagnitude` ($|q|$), reductions to `|z|` on `ℝ[ε]` and `‖p‖` on `ℍ[ℝ]`, the
   appreciable square-root representation `dualMagnitude q = sqrt (dualNormSq q)` (with
   `ε` sharpness witness) and unconditional squaring identity `dualMagnitude q ^ 2 = dualNormSq q`,
   normality `q * star q = star q * q`, conjugation invariance, nonnegativity and definiteness,
   multiplicativity `dualMagnitude (p * q) = dualMagnitude p * dualMagnitude q` with the explicit
   mixed-product expansion, and the triangle inequality
   `dualMagnitude (p + q) ≤ dualMagnitude p + dualMagnitude q`.
4. **Unit dual quaternions and Study's quadric**: `IsUnitDualQuaternion`
   (`dualMagnitude q = 1`), equivalence with `‖q.fst‖ = 1 ∧ q.fst * star q.snd + q.snd *
   star q.fst = 0` and with `q * star q = 1`, bridge to `unitary ℍ[ℝ[ε]]` under
   `Quaternion.dualNumberEquiv`, multiplicative/star closure, and an explicit non-commuting unit
   dual quaternion witness with nonzero infinitesimal parts.

## Main declarations

- `re_eq_zero_iff_eq_im`, `norm_eq_sqrt_coords`,
  `inv_eq_norm_sq_inv_smul_star`, `inv_eq_star_div_norm_sq`
- `norm_eq_norm_star`, `star_mul_self_and_norm_sq`,
  `norm_eq_zero_iff_quat`, `norm_add_le_quat`, `norm_mul_quat`,
  `norm_and_star_properties`
- `mul_star_add_mul_star_eq_coe`, `star_mul_add_star_mul_eq_coe`,
  `mul_star_add_eq_star_mul_add`, `inner_eq_coords`,
  `mul_star_add_mul_star_eq_two_inner`, `star_mul_add_star_mul_eq_two_inner`,
  `re_mul_star_add_mul_star`, `re_star_mul_add_star_mul`
- `instStar`, `instInvolutiveStar`, `instStarAddMonoid`,
  `instStarRing`, `fst_star`, `snd_star`, `star_inl`,
  `star_inr`, `star_smul_eps`, `star_eps`,
  `star_eq_inl_add_inr`, `isAppreciable_star_iff`,
  `isInfinitesimal_star_iff`, `dualNumberEquiv_star`
- `isUnit_dualQuat_iff_isAppreciable`,
  `not_isUnit_dualQuat_of_isInfinitesimal`,
  `dualQuat_inv_eq_of_isAppreciable`
- `dualNormSq`, `fst_dualNormSq`, `snd_dualNormSq`,
  `snd_dualNormSq_eq_two_inner`, `dualNumberMap_dualNormSq_eq_mul_star`,
  `dualNumberMap_dualNormSq_eq_star_mul`, `dualNormSq_dualNumberEquiv`,
  `dualNormSq_mul`, `dualNormSq_nonneg`,
  `dualNormSq_eq_zero_iff_isInfinitesimal`
- `instQuaternionDecidableEq`, `dualMagnitude`,
  `dualMagnitude_of_isAppreciable`,
  `dualMagnitude_of_isAppreciable_inner`, `dualMagnitude_of_isInfinitesimal`,
  `fst_dualMagnitude`, `snd_dualMagnitude_of_isAppreciable`,
  `snd_dualMagnitude_of_isAppreciable_inner`,
  `snd_dualMagnitude_of_isInfinitesimal`, `dualMagnitude_dualNumberMap`,
  `dualMagnitude_inl`, `dualMagnitude_inr`,
  `dualMagnitude_smul_eps`
- `dualMagnitude_eq_sqrt_dualNormSq`, `dualMagnitude_sq`,
  `dualMagnitude_eps_ne_sqrt_dualNormSq_eps`, `dualQuat_mul_star_comm`,
  `dualMagnitude_star`, `dualMagnitude_nonneg`,
  `dualMagnitude_mem_nonnegCone`, `dualMagnitude_eq_zero_iff`,
  `mul_snd_mixed_product_eq`, `re_mul_snd_mixed_product_eq`,
  `dualMagnitude_mul`, `dualMagnitude_le_inl_add_inr`,
  `dualMagnitude_add_le`
- `IsUnitDualQuaternion`, `isUnitDualQuaternion_iff`,
  `isUnitDualQuaternion_iff_mul_star_eq_one`,
  `isUnitDualQuaternion_dualNumberEquiv_iff`,
  `IsUnitDualQuaternion.mul`, `IsUnitDualQuaternion.inv_eq_star`,
  `unitDualQuaternion_noncomm_witness`

## Source correspondence

- `main.tex`, Section 4 (*A Mixed Product Sum of Two Quaternions*,
  lines 274–319):
  - Imaginary part, conjugate, Euclidean norm, and inverse formula $q^{-1} = q^* / |q|^2$
    (lines 282–292): `re_eq_zero_iff_eq_im`, `norm_eq_sqrt_coords`,
    `inv_eq_norm_sq_inv_smul_star`, `inv_eq_star_div_norm_sq`.
  - Proposition 4.1 (``, lines 295–307): `norm_eq_norm_star`,
    `star_mul_self_and_norm_sq`, `norm_eq_zero_iff_quat`,
    `norm_add_le_quat`, `norm_mul_quat`,
    `norm_and_star_properties`.
  - Theorem 4.2 (``, Equation ``, lines 311–318):
    `mul_star_add_mul_star_eq_coe`, `star_mul_add_star_mul_eq_coe`,
    `mul_star_add_eq_star_mul_add`, `inner_eq_coords`,
    `mul_star_add_mul_star_eq_two_inner`,
    `star_mul_add_star_mul_eq_two_inner`, `re_mul_star_add_mul_star`,
    `re_star_mul_add_star_mul`.
- `main.tex`, Section 5 (*The Magnitude of a Dual Quaternion*,
  lines 336–442):
  - Dual quaternion conjugate $q^* = q_{\mathrm{st}}^* + q_{\mathcal{I}}^*\varepsilon$
    (lines 339–344): `instStar`, `instInvolutiveStar`,
    `instStarAddMonoid`, `instStarRing`, `star_def`,
    `fst_star`, `snd_star`, `star_inl`, `star_inr`,
    `star_smul_eps`, `star_eps`, `star_eq_inl_add_inr`,
    `isAppreciable_star_iff`, `isInfinitesimal_star_iff`,
    `dualNumberEquiv_star`, `dualNumberEquiv_symm_star`.
  - Appreciable invertibility and inverse formula $q^{-1} = q_{\mathrm{st}}^{-1} -
    q_{\mathrm{st}}^{-1} q_{\mathcal{I}} q_{\mathrm{st}}^{-1}\varepsilon$ (lines 346–348):
    `isUnit_dualQuat_iff_isAppreciable`,
    `not_isUnit_dualQuat_of_isInfinitesimal`,
    `dualQuat_inv_eq_of_isAppreciable`.
  - Dual quaternion reduced norm $q q^*$ and magnitude `` with reductions to
    $\mathbb{D}$ and $\mathbb{Q}$ (lines 350–356): `dualNormSq`,
    `dualNormSq_def`, `fst_dualNormSq`, `snd_dualNormSq`,
    `snd_dualNormSq_eq_two_inner`, `dualNumberMap_dualNormSq_eq_mul_star`,
    `dualNumberMap_dualNormSq_eq_star_mul`, `dualNormSq_dualNumberEquiv`,
    `dualNormSq_mul`, `dualNormSq_zero`, `dualNormSq_one`,
    `dualNormSq_star`, `dualNormSq_nonneg`,
    `dualNormSq_eq_zero_iff_isInfinitesimal`, `instQuaternionDecidableEq`,
    `dualMagnitude`, `dualMagnitude_def`,
    `dualMagnitude_of_isAppreciable`,
    `dualMagnitude_of_isAppreciable_inner`,
    `dualMagnitude_of_isInfinitesimal`,
    `fst_dualMagnitude`, `snd_dualMagnitude_of_isAppreciable`,
    `snd_dualMagnitude_of_isAppreciable_inner`,
    `snd_dualMagnitude_of_isInfinitesimal`, `dualMagnitude_zero`,
    `dualMagnitude_one`, `dualMagnitude_eps`, `dualMagnitude_neg`,
    `isAppreciable_dualMagnitude_iff`, `isInfinitesimal_dualMagnitude_iff`,
    `dualMagnitude_dualNumberMap`, `dualMagnitude_inl`,
    `dualMagnitude_inr`, `dualMagnitude_smul_eps`.
  - Theorem 5.1 (``, Equations `` and ``, lines 358–437):
    `dualMagnitude_eq_sqrt_dualNormSq`, `dualMagnitude_sq`,
    `dualMagnitude_eps_ne_sqrt_dualNormSq_eps`, `dualQuat_mul_star_comm`,
    `dualMagnitude_star`, `dualMagnitude_nonneg`,
    `dualMagnitude_mem_nonnegCone`, `dualMagnitude_eq_zero_iff`,
    `dualMagnitude_pos_iff`, `mul_snd_mixed_product_eq`,
    `re_mul_snd_mixed_product_eq`, `dualMagnitude_mul`,
    `dualMagnitude_le_inl_add_inr`, `dualMagnitude_add_le`.
  - Unit dual quaternions $|q| = 1$ and Study's quadric condition (lines 439–442):
    `IsUnitDualQuaternion`, `isUnitDualQuaternion_def`,
    `isUnitDualQuaternion_iff`, `isUnitDualQuaternion_iff_mul_star_eq_one`,
    `isUnitDualQuaternion_iff_star_mul_eq_one`,
    `isUnitDualQuaternion_dualNumberEquiv_iff`, `IsUnitDualQuaternion.one`,
    `IsUnitDualQuaternion.mul`, `IsUnitDualQuaternion.star`,
    `IsUnitDualQuaternion.inv_eq_star`,
    `unitDualQuaternion_noncomm_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open TrivSqZeroExt DualNumber Quaternion
open scoped DualNumber Quaternion Papers.arxiv_2111_04491

/-! ### 1. Quaternion norm, inverse, and mixed product sum (Section 4) -/

namespace Papers.arxiv_2111_04491

section QuaternionPreliminaries

/-- A real quaternion is purely imaginary (`q = q.im`) if and only if its scalar part vanishes
(`q.re = 0`). -/
theorem re_eq_zero_iff_eq_im (q : ℍ[ℝ]) : q.re = 0 ↔ q = q.im := by
  constructor
  · intro h
    ext <;> simp [h]
  · intro h
    rw [h, re_im]

/-- Coordinate formula `‖q‖ = √(q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)` for the magnitude
of a real quaternion `q : ℍ[ℝ]`. -/
theorem norm_eq_sqrt_coords (q : ℍ[ℝ]) :
    ‖q‖ = √(q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
  rw [norm_eq_sqrt_real_inner, inner_self, normSq_def']

/-- Inverse formula `q⁻¹ = (‖q‖ ^ 2)⁻¹ • star q` on `ℍ[ℝ]` (valid at `q = 0` via `0⁻¹ = 0`). -/
theorem inv_eq_norm_sq_inv_smul_star (q : ℍ[ℝ]) : q⁻¹ = (‖q‖ ^ 2)⁻¹ • star q := by
  rw [Quaternion.inv_def, normSq_eq_norm_mul_self, ← sq]

/-- Quotient form `q⁻¹ = star q / ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ])` of the quaternion inverse on `ℍ[ℝ]`. -/
theorem inv_eq_star_div_norm_sq (q : ℍ[ℝ]) : q⁻¹ = star q / ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [div_eq_mul_inv, ← coe_inv, mul_coe_eq_smul, inv_eq_norm_sq_inv_smul_star]

/-- A real quaternion and its conjugate have equal magnitude (`‖q‖ = ‖star q‖`). -/
theorem norm_eq_norm_star (q : ℍ[ℝ]) : ‖q‖ = ‖star q‖ :=
  (Quaternion.norm_star q).symm

/-- Conjugation norm identities `star q * q = q * star q = (‖q‖ ^ 2 : ℍ[ℝ])` and coordinate formula
`‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2`. -/
theorem star_mul_self_and_norm_sq (q : ℍ[ℝ]) :
    star q * q = q * star q ∧
      q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) ∧
      ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [star_mul_self, self_mul_star]
  · rw [self_mul_star, normSq_eq_norm_mul_self, sq]
  · rw [sq, ← normSq_eq_norm_mul_self, normSq_def']

/-- Definiteness `‖q‖ = 0 ↔ q = 0` of the quaternion magnitude. -/
theorem norm_eq_zero_iff_quat (q : ℍ[ℝ]) : ‖q‖ = 0 ↔ q = 0 :=
  norm_eq_zero

/-- Triangle inequality `‖p + q‖ ≤ ‖p‖ + ‖q‖` on `ℍ[ℝ]`. -/
theorem norm_add_le_quat (p q : ℍ[ℝ]) : ‖p + q‖ ≤ ‖p‖ + ‖q‖ :=
  norm_add_le p q

/-- Multiplicativity `‖p * q‖ = ‖p‖ * ‖q‖` of the quaternion magnitude. -/
theorem norm_mul_quat (p q : ℍ[ℝ]) : ‖p * q‖ = ‖p‖ * ‖q‖ :=
  norm_mul p q

/-- Combined norm and conjugation identities and inequalities for `p, q : ℍ[ℝ]`. -/
theorem norm_and_star_properties (p q : ℍ[ℝ]) :
    ‖q‖ = ‖star q‖ ∧
      (star q * q = q * star q ∧
        q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) ∧
        ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ∧
      (‖q‖ = 0 ↔ q = 0) ∧
      ‖p + q‖ ≤ ‖p‖ + ‖q‖ ∧
      ‖p * q‖ = ‖p‖ * ‖q‖ :=
  ⟨norm_eq_norm_star q, star_mul_self_and_norm_sq q, norm_eq_zero_iff_quat q,
    norm_add_le_quat p q, norm_mul_quat p q⟩

end QuaternionPreliminaries

section MixedProductSum

/-- For `p, q : ℍ[ℝ]`, the mixed product sum `p * star q + q * star p` equals the coerced real
scalar `2 * p.re * q.re + 2 * p.imI * q.imI + 2 * p.imJ * q.imJ + 2 * p.imK * q.imK`. -/
theorem mul_star_add_mul_star_eq_coe (p q : ℍ[ℝ]) :
    p * star q + q * star p =
      ((2 * p.re * q.re + 2 * p.imI * q.imI + 2 * p.imJ * q.imJ + 2 * p.imK * q.imK : ℝ) :
        ℍ[ℝ]) := by
  ext <;> simp only [re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul, imK_mul,
    re_star, imI_star, imJ_star, imK_star, re_coe, imI_coe, imJ_coe, imK_coe] <;> ring

/-- For `p, q : ℍ[ℝ]`, the mixed product sum `star p * q + star q * p` equals the coerced real
scalar `2 * p.re * q.re + 2 * p.imI * q.imI + 2 * p.imJ * q.imJ + 2 * p.imK * q.imK`. -/
theorem star_mul_add_star_mul_eq_coe (p q : ℍ[ℝ]) :
    star p * q + star q * p =
      ((2 * p.re * q.re + 2 * p.imI * q.imI + 2 * p.imJ * q.imJ + 2 * p.imK * q.imK : ℝ) :
        ℍ[ℝ]) := by
  ext <;> simp only [re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul, imK_mul,
    re_star, imI_star, imJ_star, imK_star, re_coe, imI_coe, imJ_coe, imK_coe] <;> ring

/-- Symmetry of the mixed product sum: `p * star q + q * star p = star p * q + star q * p` for all
`p, q : ℍ[ℝ]`. -/
theorem mul_star_add_eq_star_mul_add (p q : ℍ[ℝ]) :
    p * star q + q * star p = star p * q + star q * p := by
  rw [mul_star_add_mul_star_eq_coe, star_mul_add_star_mul_eq_coe]

/-- Coordinate expansion of the real inner product `inner ℝ p q = (p * star q).re` on `ℍ[ℝ]`. -/
theorem inner_eq_coords (p q : ℍ[ℝ]) :
    inner ℝ p q = p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by
  rw [Quaternion.inner_def]
  simp only [re_mul, re_star, imI_star, imJ_star, imK_star]
  ring

/-- Inner-product identity `p * star q + q * star p = ((2 * inner ℝ p q : ℝ) : ℍ[ℝ])` on
`ℍ[ℝ]`. -/
theorem mul_star_add_mul_star_eq_two_inner (p q : ℍ[ℝ]) :
    p * star q + q * star p = ((2 * inner ℝ p q : ℝ) : ℍ[ℝ]) := by
  rw [mul_star_add_mul_star_eq_coe, inner_eq_coords]
  congr 1
  ring

/-- Inner-product identity `star p * q + star q * p = ((2 * inner ℝ p q : ℝ) : ℍ[ℝ])` on
`ℍ[ℝ]`. -/
theorem star_mul_add_star_mul_eq_two_inner (p q : ℍ[ℝ]) :
    star p * q + star q * p = ((2 * inner ℝ p q : ℝ) : ℍ[ℝ]) := by
  rw [← mul_star_add_eq_star_mul_add, mul_star_add_mul_star_eq_two_inner]

/-- Scalar part of `p * star q + q * star p` equals `2 * inner ℝ p q`. -/
theorem re_mul_star_add_mul_star (p q : ℍ[ℝ]) :
    (p * star q + q * star p).re = 2 * inner ℝ p q := by
  rw [mul_star_add_mul_star_eq_two_inner, re_coe]

/-- Scalar part of `star p * q + star q * p` equals `2 * inner ℝ p q`. -/
theorem re_star_mul_add_star_mul (p q : ℍ[ℝ]) :
    (star p * q + star q * p).re = 2 * inner ℝ p q := by
  rw [← mul_star_add_eq_star_mul_add, re_mul_star_add_mul_star]

end MixedProductSum

/-! ### 2. Componentwise star involution on dual numbers and dual quaternions -/

section Star

/-- Scoped componentwise `Star` operation `(q.fst, q.snd) ↦ (star q.fst, star q.snd)` on `R[ε]`,
modeling dual quaternion conjugation $q^* = q_{\mathrm{st}}^* + q_{\mathcal{I}}^*\varepsilon$. -/
scoped instance instStar {R : Type*} [Star R] : Star R[ε] :=
  ⟨fun q ↦ (star q.fst, star q.snd)⟩

/-- Explicit coordinate formula for `star` on `R[ε]`. -/
theorem star_def {R : Type*} [Star R] (q : R[ε]) : star q = (star q.fst, star q.snd) :=
  rfl

/-- Standard coordinate of `star q`. -/
@[simp, grind =]
theorem fst_star {R : Type*} [Star R] (q : R[ε]) : (star q).fst = star q.fst :=
  rfl

/-- Infinitesimal coordinate of `star q`. -/
@[simp, grind =]
theorem snd_star {R : Type*} [Star R] (q : R[ε]) : (star q).snd = star q.snd :=
  rfl

/-- Scoped `InvolutiveStar` on `R[ε]` induced componentwise from `InvolutiveStar R`. -/
scoped instance instInvolutiveStar {R : Type*} [InvolutiveStar R] : InvolutiveStar R[ε] where
  star_involutive q := ext (star_star q.fst) (star_star q.snd)

/-- Scoped `StarAddMonoid` on `R[ε]` induced componentwise from `StarAddMonoid R`. -/
scoped instance instStarAddMonoid {R : Type*} [AddMonoid R] [StarAddMonoid R] :
    StarAddMonoid R[ε] where
  star_add p q := ext (star_add p.fst q.fst) (star_add p.snd q.snd)

/-- Scoped `StarRing` on `R[ε]` induced componentwise from `StarRing R` over any semiring `R`. -/
scoped instance instStarRing {R : Type*} [Semiring R] [StarRing R] : StarRing R[ε] where
  star_mul p q := by
    ext
    · exact star_mul p.fst q.fst
    · simp only [snd_star, DualNumber.snd_mul, star_add, star_mul, fst_star]
      exact add_comm _ _
  star_add p q := ext (star_add p.fst q.fst) (star_add p.snd q.snd)

@[simp, grind =]
theorem star_inl {R : Type*} [AddMonoid R] [StarAddMonoid R] (a : R) :
    star (inl a : R[ε]) = inl (star a) := by
  ext <;> simp

/-- Componentwise `star` sends `inr b` to `inr (star b)`. -/
@[grind =]
theorem star_inr {R : Type*} [AddMonoid R] [StarAddMonoid R] (b : R) :
    star (inr b : R[ε]) = inr (star b) := by
  ext <;> simp

@[simp, grind =]
theorem star_smul_eps {R : Type*} [Semiring R] [StarRing R] (b : R) :
    star (b • ε : R[ε]) = star b • ε := by
  rw [← inr_eq_smul_eps, ← inr_eq_smul_eps, star_inr]

@[simp, grind =]
theorem star_eps {R : Type*} [Semiring R] [StarRing R] : star (ε : R[ε]) = ε := by
  ext <;> simp

/-- Standard-and-infinitesimal decomposition `star q = inl (star q.fst) + inr (star q.snd)` of the
componentwise conjugate on `R[ε]`. -/
theorem star_eq_inl_add_inr {R : Type*} [AddMonoid R] [StarAddMonoid R] (q : R[ε]) :
    star q = inl (star q.fst) + inr (star q.snd) :=
  (inl_fst_add_inr_snd_eq (star q)).symm

@[simp, grind =]
theorem isAppreciable_star_iff {R : Type*} [AddMonoid R] [StarAddMonoid R] (q : R[ε]) :
    IsAppreciable (star q) ↔ IsAppreciable q := by
  simp [isAppreciable_iff]

@[simp, grind =]
theorem isInfinitesimal_star_iff {R : Type*} [AddMonoid R] [StarAddMonoid R] (q : R[ε]) :
    IsInfinitesimal (star q) ↔ IsInfinitesimal q := by
  simp [isInfinitesimal_iff]

end Star


/-! ### 3. Equivalence compatibility and invertibility of dual quaternions -/

section DualQuaternionStarAndInv

/-- `Quaternion.dualNumberEquiv : ℍ[R[ε]] ≃ₐ[R] ℍ[R][ε]` intertwines quaternion conjugation `star`
on `ℍ[R[ε]]` with the componentwise `star` involution on `ℍ[R][ε]`. -/
@[simp, grind =]
theorem dualNumberEquiv_star {R : Type*} [CommRing R] (q : ℍ[R[ε]]) :
    Quaternion.dualNumberEquiv (star q) = star (Quaternion.dualNumberEquiv q) := by
  ext1 <;> ext <;> simp

/-- `(Quaternion.dualNumberEquiv).symm` intertwines componentwise `star` on `ℍ[R][ε]` with
quaternion conjugation `star` on `ℍ[R[ε]]`. -/
@[simp, grind =]
theorem dualNumberEquiv_symm_star {R : Type*} [CommRing R] (q : ℍ[R][ε]) :
    Quaternion.dualNumberEquiv.symm (star q) = star (Quaternion.dualNumberEquiv.symm q) := by
  apply Quaternion.dualNumberEquiv.injective
  simp

/-- A dual quaternion `q : ℍ[ℝ][ε]` is invertible (`IsUnit q`) if and only if it is appreciable
(`q.fst ≠ 0`). -/
theorem isUnit_dualQuat_iff_isAppreciable (q : ℍ[ℝ][ε]) :
    IsUnit q ↔ IsAppreciable q :=
  isUnit_iff_isAppreciable q

/-- Every infinitesimal dual quaternion `q : ℍ[ℝ][ε]` (`q.fst = 0`) is non-invertible. -/
theorem not_isUnit_dualQuat_of_isInfinitesimal {q : ℍ[ℝ][ε]} (hq : IsInfinitesimal q) :
    ¬ IsUnit q :=
  not_isUnit_of_isInfinitesimal hq

/-- Explicit first-order inverse formula `q⁻¹ = inl q.fst⁻¹ - inr (q.fst⁻¹ * q.snd * q.fst⁻¹)` for
any appreciable dual quaternion `q : ℍ[ℝ][ε]`. -/
theorem dualQuat_inv_eq_of_isAppreciable {q : ℍ[ℝ][ε]} (hq : IsAppreciable q) :
    q⁻¹ = inl q.fst⁻¹ - inr (q.fst⁻¹ * q.snd * q.fst⁻¹) :=
  inv_eq_of_isAppreciable hq

/-- Normality of dual quaternion conjugation: `q * star q = star q * q` for every `q : ℍ[ℝ][ε]`. -/
theorem dualQuat_mul_star_comm (q : ℍ[ℝ][ε]) : q * star q = star q * q := by
  ext1
  · exact (star_mul_self_and_norm_sq q.fst).1.symm
  · exact mul_star_add_eq_star_mul_add q.fst q.snd

end DualQuaternionStarAndInv

/-! ### 4. Dual quaternion reduced norm `dualNormSq` and magnitude `dualMagnitude` -/

section DualNormSqAndMagnitude

/-- The `ℝ[ε]`-valued squared norm of a dual quaternion `q : ℍ[ℝ][ε]`:
`inl (‖q.fst‖ ^ 2) + inr (q.fst * star q.snd + q.snd * star q.fst).re`, representing the scalar
dual number $q q^* = q^* q \in \mathbb{D}$. -/
noncomputable def dualNormSq (q : ℍ[ℝ][ε]) : ℝ[ε] :=
  inl (‖q.fst‖ ^ 2) + inr (q.fst * star q.snd + q.snd * star q.fst).re

/-- Definitional unfolding of `dualNormSq`. -/
theorem dualNormSq_def (q : ℍ[ℝ][ε]) :
    dualNormSq q = inl (‖q.fst‖ ^ 2) + inr (q.fst * star q.snd + q.snd * star q.fst).re :=
  rfl

@[simp, grind =]
theorem fst_dualNormSq (q : ℍ[ℝ][ε]) : (dualNormSq q).fst = ‖q.fst‖ ^ 2 := by
  simp [dualNormSq_def]

@[simp, grind =]
theorem snd_dualNormSq (q : ℍ[ℝ][ε]) :
    (dualNormSq q).snd = (q.fst * star q.snd + q.snd * star q.fst).re := by
  simp [dualNormSq_def]

/-- Inner-product expression `(dualNormSq q).snd = 2 * inner ℝ q.fst q.snd` for the infinitesimal
part of `dualNormSq q`. -/
theorem snd_dualNormSq_eq_two_inner (q : ℍ[ℝ][ε]) :
    (dualNormSq q).snd = 2 * inner ℝ q.fst q.snd := by
  rw [snd_dualNormSq, re_mul_star_add_mul_star]

@[simp, grind =]
theorem dualNormSq_zero : dualNormSq 0 = 0 := by
  ext <;> simp

@[simp, grind =]
theorem dualNormSq_one : dualNormSq 1 = 1 := by
  ext <;> simp

@[simp, grind =]
theorem dualNormSq_star (q : ℍ[ℝ][ε]) : dualNormSq (star q) = dualNormSq q := by
  ext
  · simp
  · simp [← mul_star_add_eq_star_mul_add]

/-- Embedding `dualNormSq q : ℝ[ε]` into `ℍ[ℝ][ε]` via `(Algebra.ofId ℝ ℍ[ℝ]).dualNumberMap`
recovers `q * star q`. -/
theorem dualNumberMap_dualNormSq_eq_mul_star (q : ℍ[ℝ][ε]) :
    (Algebra.ofId ℝ ℍ[ℝ]).dualNumberMap (dualNormSq q) = q * star q := by
  ext1
  · simp only [AlgHom.dualNumberMap_fst, fst_dualNormSq, Algebra.ofId_apply, algebraMap_def,
      fst_mul, fst_star]
    exact (star_mul_self_and_norm_sq q.fst).2.1.symm
  · simp only [AlgHom.dualNumberMap_snd, snd_dualNormSq_eq_two_inner, Algebra.ofId_apply,
      algebraMap_def, DualNumber.snd_mul, fst_star, snd_star]
    exact (mul_star_add_mul_star_eq_two_inner q.fst q.snd).symm

/-- Embedding `dualNormSq q : ℝ[ε]` into `ℍ[ℝ][ε]` via `(Algebra.ofId ℝ ℍ[ℝ]).dualNumberMap`
recovers `star q * q`. -/
theorem dualNumberMap_dualNormSq_eq_star_mul (q : ℍ[ℝ][ε]) :
    (Algebra.ofId ℝ ℍ[ℝ]).dualNumberMap (dualNormSq q) = star q * q := by
  rw [dualNumberMap_dualNormSq_eq_mul_star, dualQuat_mul_star_comm]

/-- Compatibility of `dualNormSq` with Mathlib's `Quaternion.normSq` on `ℍ[ℝ[ε]]` across
`Quaternion.dualNumberEquiv`. -/
theorem dualNormSq_dualNumberEquiv (q : ℍ[ℝ[ε]]) :
    dualNormSq (Quaternion.dualNumberEquiv q) = Quaternion.normSq q := by
  have hmul : Quaternion.dualNumberEquiv (q * star q) =
      Quaternion.dualNumberEquiv q * star (Quaternion.dualNumberEquiv q) := by
    rw [map_mul, dualNumberEquiv_star]
  ext
  · have hfst := congrArg (fun d ↦ d.fst.re) hmul
    rw [re_fst_dualNumberEquiv] at hfst
    rw [fst_dualNormSq, Quaternion.normSq_def, hfst, fst_mul, fst_star, ← Quaternion.normSq_def,
      normSq_eq_norm_mul_self, sq]
  · have hsnd := congrArg (fun d ↦ d.snd.re) hmul
    rw [re_snd_dualNumberEquiv] at hsnd
    rw [snd_dualNormSq, Quaternion.normSq_def, hsnd, DualNumber.snd_mul, fst_star, snd_star]

/-- Multiplicativity of the `ℝ[ε]`-valued squared norm `dualNormSq` on `ℍ[ℝ][ε]`. -/
@[simp, grind =]
theorem dualNormSq_mul (p q : ℍ[ℝ][ε]) :
    dualNormSq (p * q) = dualNormSq p * dualNormSq q := by
  rw [← Quaternion.dualNumberEquiv.apply_symm_apply (p * q), dualNormSq_dualNumberEquiv,
    map_mul, map_mul, ← dualNormSq_dualNumberEquiv, ← dualNormSq_dualNumberEquiv,
    Quaternion.dualNumberEquiv.apply_symm_apply, Quaternion.dualNumberEquiv.apply_symm_apply]

/-- `dualNormSq q` is nonnegative in `ℝ[ε]` for every dual quaternion `q : ℍ[ℝ][ε]`. -/
theorem dualNormSq_nonneg (q : ℍ[ℝ][ε]) : 0 ≤ dualNormSq q := by
  rw [zero_le_iff]
  rcases ne_or_eq q.fst 0 with hfst | hfst
  · exact Or.inl (by rw [fst_dualNormSq]; exact pow_pos (norm_pos_iff.mpr hfst) 2)
  · exact Or.inr ⟨by simp [hfst], by simp [hfst]⟩

/-- `dualNormSq q = 0` holds if and only if `q` is infinitesimal (`q.fst = 0`). -/
@[simp, grind =]
theorem dualNormSq_eq_zero_iff_isInfinitesimal (q : ℍ[ℝ][ε]) :
    dualNormSq q = 0 ↔ IsInfinitesimal q := by
  rw [TrivSqZeroExt.ext_iff, fst_dualNormSq, snd_dualNormSq, fst_zero, snd_zero,
    isInfinitesimal_iff]
  constructor
  · rintro ⟨hfst, _⟩
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hfst)
  · intro hfst
    simp [hfst]

/-- Computable `DecidableEq` on `ℍ[R]` induced coordinatewise from `DecidableEq R`. -/
scoped instance instQuaternionDecidableEq {R : Type*} [Zero R] [One R] [Neg R] [DecidableEq R] :
    DecidableEq ℍ[R] := fun p q ↦
  decidable_of_iff (p.re = q.re ∧ p.imI = q.imI ∧ p.imJ = q.imJ ∧ p.imK = q.imK)
    QuaternionAlgebra.ext_iff.symm

/-- The `ℝ[ε]`-valued magnitude of a dual quaternion `q : ℍ[ℝ][ε]`:
when `q.fst ≠ 0`,
`inl ‖q.fst‖ + inr ((q.fst * star q.snd + q.snd * star q.fst).re / (2 * ‖q.fst‖))`;
when `q.fst = 0`, `inr ‖q.snd‖`. -/
noncomputable def dualMagnitude (q : ℍ[ℝ][ε]) : ℝ[ε] :=
  if q.fst ≠ 0 then
    inl ‖q.fst‖ + inr ((q.fst * star q.snd + q.snd * star q.fst).re / (2 * ‖q.fst‖))
  else
    inr ‖q.snd‖

/-- Definitional unfolding of `dualMagnitude`. -/
theorem dualMagnitude_def (q : ℍ[ℝ][ε]) :
    dualMagnitude q =
      if q.fst ≠ 0 then
        inl ‖q.fst‖ + inr ((q.fst * star q.snd + q.snd * star q.fst).re / (2 * ‖q.fst‖))
      else
        inr ‖q.snd‖ :=
  rfl

/-- Appreciable branch formula for `dualMagnitude q`. -/
theorem dualMagnitude_of_isAppreciable {q : ℍ[ℝ][ε]} (hq : IsAppreciable q) :
    dualMagnitude q =
      inl ‖q.fst‖ + inr ((q.fst * star q.snd + q.snd * star q.fst).re / (2 * ‖q.fst‖)) :=
  ite_eq_left (isAppreciable_iff.mp hq)

/-- Inner-product form `dualMagnitude q = inl ‖q.fst‖ + inr (inner ℝ q.fst q.snd / ‖q.fst‖)` for an
appreciable dual quaternion `q : ℍ[ℝ][ε]`. -/
theorem dualMagnitude_of_isAppreciable_inner {q : ℍ[ℝ][ε]} (hq : IsAppreciable q) :
    dualMagnitude q = inl ‖q.fst‖ + inr (inner ℝ q.fst q.snd / ‖q.fst‖) := by
  rw [dualMagnitude_of_isAppreciable hq, re_mul_star_add_mul_star,
    mul_div_mul_left _ _ two_ne_zero]

/-- Infinitesimal branch formula `dualMagnitude q = inr ‖q.snd‖` when `q.fst = 0`. -/
theorem dualMagnitude_of_isInfinitesimal {q : ℍ[ℝ][ε]} (hq : IsInfinitesimal q) :
    dualMagnitude q = inr ‖q.snd‖ :=
  ite_eq_right (not_not.mpr (isInfinitesimal_iff.mp hq))

/-- Standard coordinate `(dualMagnitude q).fst = ‖q.fst‖` for all `q : ℍ[ℝ][ε]`. -/
@[simp, grind =]
theorem fst_dualMagnitude (q : ℍ[ℝ][ε]) : (dualMagnitude q).fst = ‖q.fst‖ := by
  rw [dualMagnitude_def]
  split_ifs with h
  · simp
  · rw [not_ne_iff] at h
    simp [h]

/-- Infinitesimal coordinate of `dualMagnitude q` when `q` is appreciable. -/
theorem snd_dualMagnitude_of_isAppreciable {q : ℍ[ℝ][ε]} (hq : IsAppreciable q) :
    (dualMagnitude q).snd = (q.fst * star q.snd + q.snd * star q.fst).re / (2 * ‖q.fst‖) := by
  rw [dualMagnitude_of_isAppreciable hq]
  simp

/-- Inner-product formula `(dualMagnitude q).snd = inner ℝ q.fst q.snd / ‖q.fst‖` when `q` is
appreciable. -/
theorem snd_dualMagnitude_of_isAppreciable_inner {q : ℍ[ℝ][ε]} (hq : IsAppreciable q) :
    (dualMagnitude q).snd = inner ℝ q.fst q.snd / ‖q.fst‖ := by
  rw [dualMagnitude_of_isAppreciable_inner hq]
  simp

/-- Infinitesimal coordinate `(dualMagnitude q).snd = ‖q.snd‖` when `q` is infinitesimal. -/
theorem snd_dualMagnitude_of_isInfinitesimal {q : ℍ[ℝ][ε]} (hq : IsInfinitesimal q) :
    (dualMagnitude q).snd = ‖q.snd‖ := by
  rw [dualMagnitude_of_isInfinitesimal hq]
  simp

@[simp, grind =]
theorem dualMagnitude_zero : dualMagnitude 0 = 0 := by
  rw [dualMagnitude_of_isInfinitesimal isInfinitesimal_zero]
  simp

@[simp, grind =]
theorem dualMagnitude_one : dualMagnitude 1 = 1 := by
  rw [dualMagnitude_of_isAppreciable isAppreciable_one]
  ext <;> simp

@[simp, grind =]
theorem dualMagnitude_eps : dualMagnitude (ε : ℍ[ℝ][ε]) = ε := by
  rw [dualMagnitude_of_isInfinitesimal isInfinitesimal_eps]
  ext <;> simp

@[simp, grind =]
theorem dualMagnitude_neg (q : ℍ[ℝ][ε]) : dualMagnitude (-q) = dualMagnitude q := by
  rcases isAppreciable_or_isInfinitesimal q with hq | hq
  · rw [dualMagnitude_of_isAppreciable (isAppreciable_neg_iff.mpr hq),
      dualMagnitude_of_isAppreciable hq]
    simp
  · rw [dualMagnitude_of_isInfinitesimal (isInfinitesimal_neg_iff.mpr hq),
      dualMagnitude_of_isInfinitesimal hq]
    simp

@[simp, grind =]
theorem isAppreciable_dualMagnitude_iff (q : ℍ[ℝ][ε]) :
    IsAppreciable (dualMagnitude q) ↔ IsAppreciable q := by
  simp [isAppreciable_iff]

@[simp, grind =]
theorem isInfinitesimal_dualMagnitude_iff (q : ℍ[ℝ][ε]) :
    IsInfinitesimal (dualMagnitude q) ↔ IsInfinitesimal q := by
  simp [isInfinitesimal_iff]

/-- Reduction of `dualMagnitude` to the dual absolute value `|z|` for real dual numbers `z : ℝ[ε]`
embedded into `ℍ[ℝ][ε]` via `(Algebra.ofId ℝ ℍ[ℝ]).dualNumberMap`. -/
@[simp, grind =]
theorem dualMagnitude_dualNumberMap (z : ℝ[ε]) :
    dualMagnitude ((Algebra.ofId ℝ ℍ[ℝ]).dualNumberMap z) = |z| := by
  rcases ne_or_eq z.fst 0 with hz | hz
  · have hq : IsAppreciable ((Algebra.ofId ℝ ℍ[ℝ]).dualNumberMap z) := by
      rw [isAppreciable_iff, AlgHom.dualNumberMap_fst, Algebra.ofId_apply, algebraMap_def, ne_eq,
        ← coe_zero, coe_inj]
      exact hz
    rw [dualMagnitude_of_isAppreciable_inner hq, abs_eq_ite, ite_eq_left hz]
    ext
    · simp [Real.norm_eq_abs]
    · simp only [snd_add, snd_inl, snd_inr, zero_add, AlgHom.dualNumberMap_fst,
        AlgHom.dualNumberMap_snd, Algebra.ofId_apply, algebraMap_def, Quaternion.inner_def,
        star_coe, ← coe_mul, re_coe, norm_coe, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
        have hne : z.fst ≠ 0 := hneg.ne
        field_simp
      · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
        have hne : z.fst ≠ 0 := hpos.ne'
        field_simp
  · have hq : IsInfinitesimal ((Algebra.ofId ℝ ℍ[ℝ]).dualNumberMap z) := by
      rw [isInfinitesimal_iff, AlgHom.dualNumberMap_fst, hz, map_zero]
    rw [dualMagnitude_of_isInfinitesimal hq, abs_eq_ite, ite_eq_right (not_not.mpr hz)]
    ext <;> simp [Real.norm_eq_abs]

/-- Reduction of `dualMagnitude` to the Euclidean quaternion norm `‖p‖` on standard quaternions
`inl p : ℍ[ℝ][ε]`. -/
@[simp, grind =]
theorem dualMagnitude_inl (p : ℍ[ℝ]) : dualMagnitude (inl p) = inl ‖p‖ := by
  rcases ne_or_eq p 0 with hp | rfl
  · rw [dualMagnitude_of_isAppreciable (isAppreciable_inl.mpr hp)]
    ext <;> simp
  · simp

/-- Magnitude of a purely infinitesimal dual quaternion `inr d : ℍ[ℝ][ε]`. -/
@[grind =]
theorem dualMagnitude_inr (d : ℍ[ℝ]) : dualMagnitude (inr d) = inr ‖d‖ := by
  rw [dualMagnitude_of_isInfinitesimal (isInfinitesimal_inr d), snd_inr]

@[simp, grind =]
theorem dualMagnitude_smul_eps (d : ℍ[ℝ]) : dualMagnitude (d • ε) = ‖d‖ • ε := by
  rw [← inr_eq_smul_eps, ← inr_eq_smul_eps, dualMagnitude_inr]

end DualNormSqAndMagnitude

/-! ### 5. Properties of dual quaternion magnitude (Theorem 5.1) -/

section Theorem5_1

/-- When `q : ℍ[ℝ][ε]` is appreciable, its magnitude equals `sqrt (dualNormSq q)`. -/
theorem dualMagnitude_eq_sqrt_dualNormSq {q : ℍ[ℝ][ε]} (hq : IsAppreciable q) :
    dualMagnitude q = sqrt (dualNormSq q) := by
  have hpos : 0 < (dualNormSq q).fst := by
    rw [fst_dualNormSq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (isAppreciable_iff.mp hq))
  rw [dualMagnitude_of_isAppreciable hq, sqrt_of_fst_pos hpos, fst_dualNormSq,
    snd_dualNormSq, Real.sqrt_sq (norm_nonneg q.fst)]

/-- Unconditional squaring identity `dualMagnitude q ^ 2 = dualNormSq q` for all `q : ℍ[ℝ][ε]`. -/
@[simp, grind =]
theorem dualMagnitude_sq (q : ℍ[ℝ][ε]) : dualMagnitude q ^ 2 = dualNormSq q := by
  rcases isAppreciable_or_isInfinitesimal q with hq | hq
  · have hpos : 0 < (dualNormSq q).fst := by
      rw [fst_dualNormSq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (isAppreciable_iff.mp hq))
    rw [dualMagnitude_eq_sqrt_dualNormSq hq]
    exact sq_sqrt_of_eq_zero_or_fst_pos (Or.inr hpos)
  · rw [dualMagnitude_of_isInfinitesimal hq, sq, inr_mul_inr,
      (dualNormSq_eq_zero_iff_isInfinitesimal q).mpr hq]

/-- Sharpness of the appreciable hypothesis in `dualMagnitude_eq_sqrt_dualNormSq`: at `q = ε`,
`dualMagnitude ε = ε ≠ 0 = sqrt (dualNormSq ε)`. -/
theorem dualMagnitude_eps_ne_sqrt_dualNormSq_eps :
    dualMagnitude (ε : ℍ[ℝ][ε]) ≠ sqrt (dualNormSq (ε : ℍ[ℝ][ε])) := by
  rw [dualMagnitude_eps, (dualNormSq_eq_zero_iff_isInfinitesimal _).mpr isInfinitesimal_eps,
    sqrt_zero]
  exact DualNumber.eps_ne_zero

/-- Conjugation invariance `dualMagnitude (star q) = dualMagnitude q` for all `q : ℍ[ℝ][ε]`. -/
@[simp, grind =]
theorem dualMagnitude_star (q : ℍ[ℝ][ε]) : dualMagnitude (star q) = dualMagnitude q := by
  rcases isAppreciable_or_isInfinitesimal q with hq | hq
  · rw [dualMagnitude_eq_sqrt_dualNormSq ((isAppreciable_star_iff q).mpr hq),
      dualMagnitude_eq_sqrt_dualNormSq hq, dualNormSq_star]
  · rw [dualMagnitude_of_isInfinitesimal ((isInfinitesimal_star_iff q).mpr hq),
      dualMagnitude_of_isInfinitesimal hq, snd_star, norm_star]

/-- Nonnegativity `0 ≤ dualMagnitude q` for all `q : ℍ[ℝ][ε]`. -/
theorem dualMagnitude_nonneg (q : ℍ[ℝ][ε]) : 0 ≤ dualMagnitude q := by
  rw [zero_le_iff]
  rcases isAppreciable_or_isInfinitesimal q with hq | hq
  · exact Or.inl (by rw [fst_dualMagnitude]; exact norm_pos_iff.mpr (isAppreciable_iff.mp hq))
  · exact Or.inr ⟨by rw [fst_dualMagnitude, isInfinitesimal_iff.mp hq, norm_zero],
      by rw [snd_dualMagnitude_of_isInfinitesimal hq]; exact norm_nonneg _⟩

/-- `dualMagnitude` maps `ℍ[ℝ][ε]` into the nonnegative dual cone `nonnegCone ℝ`. -/
theorem dualMagnitude_mem_nonnegCone (q : ℍ[ℝ][ε]) : dualMagnitude q ∈ nonnegCone ℝ :=
  dualMagnitude_nonneg q

/-- Definiteness `dualMagnitude q = 0 ↔ q = 0` for all `q : ℍ[ℝ][ε]`. -/
@[simp, grind =]
theorem dualMagnitude_eq_zero_iff (q : ℍ[ℝ][ε]) : dualMagnitude q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hfst0 : q.fst = 0 := by
      have hf := congrArg TrivSqZeroExt.fst h
      rw [fst_dualMagnitude, fst_zero] at hf
      exact norm_eq_zero.mp hf
    have hsnd0 : q.snd = 0 := by
      have hs := congrArg TrivSqZeroExt.snd h
      rw [snd_dualMagnitude_of_isInfinitesimal (isInfinitesimal_iff.mpr hfst0), snd_zero] at hs
      exact norm_eq_zero.mp hs
    exact TrivSqZeroExt.ext hfst0 hsnd0
  · rintro rfl
    exact dualMagnitude_zero

/-- Strict positivity characterization `0 < dualMagnitude q ↔ q ≠ 0` on `ℍ[ℝ][ε]`. -/
theorem dualMagnitude_pos_iff (q : ℍ[ℝ][ε]) : 0 < dualMagnitude q ↔ q ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h hq ↦ h.2 (by simp [hq]),
    fun h ↦ ⟨dualMagnitude_nonneg q, Ne.symm ((dualMagnitude_eq_zero_iff q).not.mpr h)⟩⟩

/-- Mixed-product identity for the standard and infinitesimal parts of `p * q`. -/
theorem mul_snd_mixed_product_eq (p q : ℍ[ℝ][ε]) :
    (p * q).fst * star (p * q).snd + (p * q).snd * star (p * q).fst =
      (‖p.fst‖ ^ 2) • (q.fst * star q.snd + q.snd * star q.fst) +
        (‖q.fst‖ ^ 2) • (p.fst * star p.snd + p.snd * star p.fst) := by
  have hmap := congrArg TrivSqZeroExt.snd (dualNumberMap_dualNormSq_eq_mul_star (p * q))
  rw [dualNormSq_mul, map_mul, DualNumber.snd_mul, dualNumberMap_dualNormSq_eq_mul_star,
    dualNumberMap_dualNormSq_eq_mul_star] at hmap
  simp only [fst_mul, DualNumber.snd_mul, fst_star, snd_star] at hmap ⊢
  rw [← hmap, (star_mul_self_and_norm_sq p.fst).2.1, (star_mul_self_and_norm_sq q.fst).2.1,
    coe_mul_eq_smul, mul_coe_eq_smul, add_comm]

/-- Scalar-part form of the mixed-product identity for `p * q`. -/
theorem re_mul_snd_mixed_product_eq (p q : ℍ[ℝ][ε]) :
    ((p * q).fst * star (p * q).snd + (p * q).snd * star (p * q).fst).re =
      ‖p.fst‖ ^ 2 * (q.fst * star q.snd + q.snd * star q.fst).re +
        ‖q.fst‖ ^ 2 * (p.fst * star p.snd + p.snd * star p.fst).re := by
  rw [mul_snd_mixed_product_eq, re_add, re_smul, re_smul, smul_eq_mul, smul_eq_mul]

/-- Multiplicativity `dualMagnitude (p * q) = dualMagnitude p * dualMagnitude q` for all
`p, q : ℍ[ℝ][ε]`. -/
@[simp, grind =]
theorem dualMagnitude_mul (p q : ℍ[ℝ][ε]) :
    dualMagnitude (p * q) = dualMagnitude p * dualMagnitude q := by
  rcases isAppreciable_or_isInfinitesimal p with hp | hp
  · rcases isAppreciable_or_isInfinitesimal q with hq | hq
    · have hpq : IsAppreciable (p * q) := hp.mul hq
      have hpos : 0 < (dualNormSq (p * q)).fst := by
        rw [fst_dualNormSq]
        exact sq_pos_of_pos (norm_pos_iff.mpr (isAppreciable_iff.mp hpq))
      have hnn : 0 ≤ dualMagnitude p * dualMagnitude q :=
        mul_nonneg_dual (dualMagnitude_nonneg p) (dualMagnitude_nonneg q)
      have hsq : (dualMagnitude p * dualMagnitude q) ^ 2 = dualNormSq (p * q) := by
        rw [mul_pow, dualMagnitude_sq, dualMagnitude_sq, dualNormSq_mul]
      rw [dualMagnitude_eq_sqrt_dualNormSq hpq,
        ← (sq_eq_iff_eq_sqrt hnn hpos).mp hsq]
    · have hpq : IsInfinitesimal (p * q) := IsInfinitesimal.mul_left p hq
      rw [dualMagnitude_of_isInfinitesimal hpq, dualMagnitude_of_isInfinitesimal hq]
      ext
      · simp
      · simp [isInfinitesimal_iff.mp hq, mul_comm]
  · have hpq : IsInfinitesimal (p * q) := hp.mul_right q
    rw [dualMagnitude_of_isInfinitesimal hpq, dualMagnitude_of_isInfinitesimal hp]
    ext
    · simp
    · simp [isInfinitesimal_iff.mp hp]

/-- Componentwise upper bound `dualMagnitude q ≤ inl ‖q.fst‖ + inr ‖q.snd‖` on `ℍ[ℝ][ε]`. -/
theorem dualMagnitude_le_inl_add_inr (q : ℍ[ℝ][ε]) :
    dualMagnitude q ≤ inl ‖q.fst‖ + inr ‖q.snd‖ := by
  rw [le_def]
  right
  refine ⟨by simp, ?_⟩
  rcases isAppreciable_or_isInfinitesimal q with hq | hq
  · rw [snd_dualMagnitude_of_isAppreciable_inner hq]
    simp only [snd_add, snd_inl, snd_inr, zero_add]
    have hnorm : 0 < ‖q.fst‖ := norm_pos_iff.mpr (isAppreciable_iff.mp hq)
    rw [div_le_iff₀ hnorm]
    simpa only [mul_comm] using real_inner_le_norm q.fst q.snd
  · rw [snd_dualMagnitude_of_isInfinitesimal hq]
    simp

/-- Triangle inequality `dualMagnitude (p + q) ≤ dualMagnitude p + dualMagnitude q` for all
`p, q : ℍ[ℝ][ε]`. -/
theorem dualMagnitude_add_le (p q : ℍ[ℝ][ε]) :
    dualMagnitude (p + q) ≤ dualMagnitude p + dualMagnitude q := by
  rw [le_def, fst_dualMagnitude, fst_add, fst_add, fst_dualMagnitude,
    fst_dualMagnitude]
  rcases (norm_add_le p.fst q.fst).lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    rw [snd_add]
    rcases eq_or_ne p.fst 0 with hp0 | hp0
    · rcases eq_or_ne q.fst 0 with hq0 | hq0
      · have hp : IsInfinitesimal p := isInfinitesimal_iff.mpr hp0
        have hq : IsInfinitesimal q := isInfinitesimal_iff.mpr hq0
        rw [snd_dualMagnitude_of_isInfinitesimal (hp.add hq),
          snd_dualMagnitude_of_isInfinitesimal hp, snd_dualMagnitude_of_isInfinitesimal hq, snd_add]
        exact norm_add_le p.snd q.snd
      · have hp : IsInfinitesimal p := isInfinitesimal_iff.mpr hp0
        have hq : IsAppreciable q := isAppreciable_iff.mpr hq0
        have hpq : IsAppreciable (p + q) := by
          rw [isAppreciable_iff, fst_add, hp0, zero_add]
          exact hq0
        rw [snd_dualMagnitude_of_isAppreciable_inner hpq, snd_dualMagnitude_of_isInfinitesimal hp,
          snd_dualMagnitude_of_isAppreciable_inner hq, fst_add, hp0, zero_add, snd_add,
          inner_add_right, add_div]
        gcongr
        have hnorm : 0 < ‖q.fst‖ := norm_pos_iff.mpr hq0
        rw [div_le_iff₀ hnorm]
        simpa only [mul_comm] using real_inner_le_norm q.fst p.snd
    · rcases eq_or_ne q.fst 0 with hq0 | hq0
      · have hp : IsAppreciable p := isAppreciable_iff.mpr hp0
        have hq : IsInfinitesimal q := isInfinitesimal_iff.mpr hq0
        have hpq : IsAppreciable (p + q) := by
          rw [isAppreciable_iff, fst_add, hq0, add_zero]
          exact hp0
        rw [snd_dualMagnitude_of_isAppreciable_inner hpq,
          snd_dualMagnitude_of_isAppreciable_inner hp, snd_dualMagnitude_of_isInfinitesimal hq,
          fst_add, hq0, add_zero, snd_add, inner_add_right, add_div]
        gcongr
        have hnorm : 0 < ‖p.fst‖ := norm_pos_iff.mpr hp0
        rw [div_le_iff₀ hnorm]
        simpa only [mul_comm] using real_inner_le_norm p.fst q.snd
      · have hp : IsAppreciable p := isAppreciable_iff.mpr hp0
        have hq : IsAppreciable q := isAppreciable_iff.mpr hq0
        have hp_pos : 0 < ‖p.fst‖ := norm_pos_iff.mpr hp0
        have hq_pos : 0 < ‖q.fst‖ := norm_pos_iff.mpr hq0
        have hpq_pos : 0 < ‖p.fst + q.fst‖ := by linarith
        have hpq : IsAppreciable (p + q) := isAppreciable_iff.mpr (norm_pos_iff.mp hpq_pos)
        have hcol : ‖q.fst‖ • p.fst = ‖p.fst‖ • q.fst := norm_add_eq_iff_real.mp heq
        let u : ℍ[ℝ] := ‖p.fst‖⁻¹ • p.fst
        have hpu : p.fst = ‖p.fst‖ • u := by
          simp [u, hp_pos.ne']
        have hqu : q.fst = ‖q.fst‖ • u := by
          calc q.fst = ‖p.fst‖⁻¹ • (‖p.fst‖ • q.fst) := by simp [hp_pos.ne']
            _ = ‖p.fst‖⁻¹ • (‖q.fst‖ • p.fst) := by rw [← hcol]
            _ = ‖q.fst‖ • u := smul_comm _ _ _
        have hpqu : p.fst + q.fst = ‖p.fst + q.fst‖ • u := by
          rw [heq, add_smul, ← hpu, ← hqu]
        rw [snd_dualMagnitude_of_isAppreciable_inner hpq,
          snd_dualMagnitude_of_isAppreciable_inner hp,
          snd_dualMagnitude_of_isAppreciable_inner hq, fst_add, snd_add]
        have h1 : inner ℝ (p.fst + q.fst) (p.snd + q.snd) / ‖p.fst + q.fst‖ =
            inner ℝ u (p.snd + q.snd) := by
          conv_lhs => enter [1]; rw [hpqu, real_inner_smul_left]
          exact mul_div_cancel_left₀ _ hpq_pos.ne'
        have h2 : inner ℝ p.fst p.snd / ‖p.fst‖ = inner ℝ u p.snd := by
          conv_lhs => enter [1]; rw [hpu, real_inner_smul_left]
          exact mul_div_cancel_left₀ _ hp_pos.ne'
        have h3 : inner ℝ q.fst q.snd / ‖q.fst‖ = inner ℝ u q.snd := by
          conv_lhs => enter [1]; rw [hqu, real_inner_smul_left]
          exact mul_div_cancel_left₀ _ hq_pos.ne'
        rw [h1, h2, h3, inner_add_right]

end Theorem5_1

/-! ### 6. Unit dual quaternions and Study's quadric -/

section UnitDualQuaternion

/-- A dual quaternion `q : ℍ[ℝ][ε]` is a *unit dual quaternion* when `dualMagnitude q = 1`. -/
def IsUnitDualQuaternion (q : ℍ[ℝ][ε]) : Prop :=
  dualMagnitude q = 1

/-- Definitional unfolding of `IsUnitDualQuaternion`. -/
theorem isUnitDualQuaternion_def (q : ℍ[ℝ][ε]) :
    IsUnitDualQuaternion q ↔ dualMagnitude q = 1 :=
  Iff.rfl

/-- Coordinate characterization of unit dual quaternions: `IsUnitDualQuaternion q` holds if and
only if `‖q.fst‖ = 1` and `q.fst * star q.snd + q.snd * star q.fst = 0`. -/
theorem isUnitDualQuaternion_iff (q : ℍ[ℝ][ε]) :
    IsUnitDualQuaternion q ↔
      ‖q.fst‖ = 1 ∧ q.fst * star q.snd + q.snd * star q.fst = 0 := by
  rw [isUnitDualQuaternion_def]
  constructor
  · intro h
    have hnorm : ‖q.fst‖ = 1 := by
      simpa only [fst_dualMagnitude, fst_one] using congrArg TrivSqZeroExt.fst h
    have hq : IsAppreciable q := by
      rw [isAppreciable_iff, ← norm_ne_zero_iff, hnorm]
      exact one_ne_zero
    have hsnd : (q.fst * star q.snd + q.snd * star q.fst).re = 0 := by
      have hs := congrArg TrivSqZeroExt.snd h
      rw [snd_dualMagnitude_of_isAppreciable hq, hnorm, mul_one, snd_one, div_eq_zero_iff] at hs
      exact hs.resolve_right two_ne_zero
    refine ⟨hnorm, ?_⟩
    rw [mul_star_add_mul_star_eq_two_inner, ← re_mul_star_add_mul_star, hsnd, coe_zero]
  · rintro ⟨hnorm, horth⟩
    have hq : IsAppreciable q := by
      rw [isAppreciable_iff, ← norm_ne_zero_iff, hnorm]
      exact one_ne_zero
    rw [dualMagnitude_of_isAppreciable hq, hnorm, horth]
    ext <;> simp

/-- Norm-product characterization `IsUnitDualQuaternion q ↔ q * star q = 1` on `ℍ[ℝ][ε]`. -/
theorem isUnitDualQuaternion_iff_mul_star_eq_one (q : ℍ[ℝ][ε]) :
    IsUnitDualQuaternion q ↔ q * star q = 1 := by
  rw [isUnitDualQuaternion_iff, TrivSqZeroExt.ext_iff, fst_mul, fst_star, DualNumber.snd_mul,
    fst_star, snd_star, fst_one, snd_one, (star_mul_self_and_norm_sq q.fst).2.1, ← coe_one,
    coe_inj, sq_eq_one_iff]
  refine and_congr_left' ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right ?_⟩
  have hnn : 0 ≤ ‖q.fst‖ := norm_nonneg q.fst
  linarith

/-- Left-conjugated norm-product characterization `IsUnitDualQuaternion q ↔ star q * q = 1`. -/
theorem isUnitDualQuaternion_iff_star_mul_eq_one (q : ℍ[ℝ][ε]) :
    IsUnitDualQuaternion q ↔ star q * q = 1 := by
  rw [← dualQuat_mul_star_comm, isUnitDualQuaternion_iff_mul_star_eq_one]

/-- Bridge to Study's quadric (`unitary ℍ[ℝ[ε]]`): `q ∈ unitary ℍ[ℝ[ε]]` if and only if
`Quaternion.dualNumberEquiv q` is a unit dual quaternion. -/
theorem isUnitDualQuaternion_dualNumberEquiv_iff (q : ℍ[ℝ[ε]]) :
    IsUnitDualQuaternion (Quaternion.dualNumberEquiv q) ↔ q ∈ unitary ℍ[ℝ[ε]] := by
  rw [Unitary.mem_iff, isUnitDualQuaternion_iff_mul_star_eq_one]
  have hmul : q * star q = 1 ↔
      Quaternion.dualNumberEquiv q * star (Quaternion.dualNumberEquiv q) = 1 := by
    rw [← dualNumberEquiv_star, ← map_mul, ← map_one Quaternion.dualNumberEquiv,
      Quaternion.dualNumberEquiv.injective.eq_iff]
  have hcomm : star q * q = q * star q := by
    apply Quaternion.dualNumberEquiv.injective
    rw [map_mul, map_mul, dualNumberEquiv_star, dualQuat_mul_star_comm]
  rw [hcomm, and_self, hmul]

/-- `1 : ℍ[ℝ][ε]` is a unit dual quaternion. -/
theorem IsUnitDualQuaternion.one : IsUnitDualQuaternion 1 :=
  dualMagnitude_one

/-- Unit dual quaternions are closed under multiplication. -/
theorem IsUnitDualQuaternion.mul {p q : ℍ[ℝ][ε]}
    (hp : IsUnitDualQuaternion p) (hq : IsUnitDualQuaternion q) :
    IsUnitDualQuaternion (p * q) := by
  rw [isUnitDualQuaternion_def, dualMagnitude_mul, hp, hq, mul_one]

/-- Unit dual quaternions are closed under conjugation `star`. -/
theorem IsUnitDualQuaternion.star {q : ℍ[ℝ][ε]} (hq : IsUnitDualQuaternion q) :
    IsUnitDualQuaternion (Star.star q) := by
  rwa [isUnitDualQuaternion_def, dualMagnitude_star]

/-- The inverse of a unit dual quaternion equals its conjugate `star q`. -/
theorem IsUnitDualQuaternion.inv_eq_star {q : ℍ[ℝ][ε]} (hq : IsUnitDualQuaternion q) :
    q⁻¹ = Star.star q := by
  have ha : IsAppreciable q := by
    rw [isAppreciable_iff, ← norm_ne_zero_iff, (isUnitDualQuaternion_iff q).mp hq |>.1]
    exact one_ne_zero
  exact left_inv_eq_right_inv (inv_mul_cancel_of_isAppreciable ha)
    ((isUnitDualQuaternion_iff_mul_star_eq_one q).mp hq)

/-- Non-commuting intended-domain witness: explicit unit dual quaternions `p = i + j ε` and
`q = j + k ε` in `ℍ[ℝ][ε]` with nonzero infinitesimal parts whose product `p * q` is also a unit
dual quaternion and satisfies `p * q ≠ q * p`. -/
theorem unitDualQuaternion_noncomm_witness :
    ∃ p q : ℍ[ℝ][ε],
      IsUnitDualQuaternion p ∧
        IsUnitDualQuaternion q ∧
        IsUnitDualQuaternion (p * q) ∧
        p.snd ≠ 0 ∧
        q.snd ≠ 0 ∧
        p * q ≠ q * p := by
  let p : ℍ[ℝ][ε] := inl ⟨0, 1, 0, 0⟩ + inr ⟨0, 0, 1, 0⟩
  let q : ℍ[ℝ][ε] := inl ⟨0, 0, 1, 0⟩ + inr ⟨0, 0, 0, 1⟩
  have hp : IsUnitDualQuaternion p := by
    rw [isUnitDualQuaternion_iff_mul_star_eq_one]
    ext1 <;> ext <;> simp [p]
  have hq : IsUnitDualQuaternion q := by
    rw [isUnitDualQuaternion_iff_mul_star_eq_one]
    ext1 <;> ext <;> simp [q]
  refine ⟨p, q, hp, hq, hp.mul hq, ?_, ?_, ?_⟩
  · intro h
    have hj := congrArg QuaternionAlgebra.imJ h
    simp [p] at hj
  · intro h
    have hk := congrArg QuaternionAlgebra.imK h
    simp [q] at hk
  · intro h
    have hk := congrArg (fun d : ℍ[ℝ][ε] ↦ d.fst.imK) h
    simp [p, q] at hk
    linarith

end UnitDualQuaternion

end Papers.arxiv_2111_04491
