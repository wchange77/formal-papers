module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Breiter and K. Langner,
"Kustaanheimo-Stiefel transformation with an arbitrary defining vector",
arXiv:1701.02147v1 (2017-01-09), https://arxiv.org/abs/1701.02147,
DOI 10.1007/s10569-017-9754-z. Original paper copyright (c) 2017 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import Papers.arxiv_1701_02147.PointTransformation
public import Papers.arxiv_1701_02147.QuaternionAlgebra
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Canonical Extension and Generalized Kustaanheimo–Stiefel Momenta

Formalization of Section 3.2 (*Canonical extension / KS momenta*) of S. Breiter and K. Langner,
*"Kustaanheimo-Stiefel transformation with an arbitrary defining vector"* (`arXiv:1701.02147v1`,
`main.tex`, lines 563–665).

Working on `ℍ` (`Quaternion ℝ`) and `EuclideanSpace ℝ (Fin 3)` together with
`TauCeti.stdSymplecticForm`, we formalize:

1. **KS momentum lift and vector expansions**: `ksMomentumQuat` and `ksMomentum`, together with the
   iterated quaternion-cross-product and explicit Euclidean vector formulas.
2. **KS bilinear invariant and constraint surface**: `ksBilinearQuat`, `ksBilinearVec`, and
   `ksBilinear`, equivalence `(ksMomentumQuat α c v V).re = 0 ↔ ksBilinear c v V = 0` (`0 < α`,
   `v ≠ 0`), recovery of `v · (V e₁)` and `ks1Bilinear`, unique determination of `V.re` when
   `⟪v.vecPart, c⟫ ≠ 0`, and the exact `c₀`-dependent scalar formula resolving line 595.
3. **Inverse momentum transformation**: `ksMomentumInvQuat` and `ksMomentumInv`, right- and
   left-inverse theorems, unconditional vanishing `ksBilinear c v (ksMomentumInv α c v X) = 0`,
   and explicit scalar/vector expansions.
4. **Mathieu canonical 1-form and symplectic pullback**: Fréchet derivatives `ksForwardDeriv`,
   `ksMomentumFDeriv` (`ksMomentumDeriv`), and `ksBilinearFDeriv`, the exact 1-form identity
   `⟪ksMomentum α c v V, ksForwardDeriv α c v dv⟫ = ⟪V, dv⟫ - (normSq v)⁻¹ * ksBilinear c v V *
   ksBilinear c v dv`, metric adjointness of `ksMomentumInv` and `ksForwardDeriv`, and pullback
   invariance of `TauCeti.stdSymplecticForm` along tangent vectors to `ksBilinear c v V = 0`.
5. **Phase-space fiber invariance and SKS momenta**: covariance of `ksMomentumInv` and invariance
   of `ksMomentum` and `ksBilinear` along `ksFiberQuat`, explicit SKS scalar and vector momentum
   formulas, the repaired antipodal scalar momentum formula resolving line 639, and SKS gauge
   reduction via `sksGaugeQuat`.
6. **Non-axis benchmark witness**: explicit canonical check on `c = (3 / 5, 0, 4 / 5)`.

## Main declarations

* `Papers.arxiv_1701_02147.ksMomentumQuat`, `Papers.arxiv_1701_02147.ksMomentum`,
  `Papers.arxiv_1701_02147.ksMomentum_eq_wedge`, `Papers.arxiv_1701_02147.ksMomentum_eq_vector`:
  quaternionic and Euclidean KS momentum maps and their commutator/vector expansions.
* `Papers.arxiv_1701_02147.ksBilinearQuat`, `Papers.arxiv_1701_02147.ksBilinearVec`,
  `Papers.arxiv_1701_02147.ksBilinear`, `Papers.arxiv_1701_02147.ksBilinear_eq_inner_quatWedge`,
  `Papers.arxiv_1701_02147.ksBilinear_eq_inner_mul`,
  `Papers.arxiv_1701_02147.ksBilinear_depritOfVivarelli_e1`,
  `Papers.arxiv_1701_02147.re_ksMomentumQuat`,
  `Papers.arxiv_1701_02147.re_eq_of_ksBilinear_eq_zero`:
  generalized KS bilinear invariant, scalar momentum identity, KS1 specialization, and `V.re`
  determination.
* `Papers.arxiv_1701_02147.re_inv_two_ksRadius_smul_mul_mkVec_mul_star`,
  `Papers.arxiv_1701_02147.re_momentum_mkVec_ne_ksBilinear_counterexample`:
  exact `c₀`-dependent scalar formula and unit-quaternion counterexample for line 595.
* `Papers.arxiv_1701_02147.ksMomentumInvQuat`, `Papers.arxiv_1701_02147.ksMomentumInv`,
  `Papers.arxiv_1701_02147.ksMomentum_ksMomentumInv`,
  `Papers.arxiv_1701_02147.ksBilinear_ksMomentumInv`,
  `Papers.arxiv_1701_02147.ksMomentumInv_ksMomentum`, `Papers.arxiv_1701_02147.re_ksMomentumInv`,
  `Papers.arxiv_1701_02147.vecPart_ksMomentumInv`: inverse momentum transformation and inversions.
* `Papers.arxiv_1701_02147.ksForwardDeriv`, `Papers.arxiv_1701_02147.hasFDerivAt_ksForward`,
  `Papers.arxiv_1701_02147.inner_ksMomentum_ksForwardDeriv`,
  `Papers.arxiv_1701_02147.inner_ksMomentumInv_eq_inner_ksForwardDeriv`,
  `Papers.arxiv_1701_02147.ksMomentumDeriv`, `Papers.arxiv_1701_02147.ksMomentumFDeriv`,
  `Papers.arxiv_1701_02147.hasFDerivAt_ksMomentum`,
  `Papers.arxiv_1701_02147.stdSymplecticForm_ksMapDeriv_of_ksBilinear_eq_zero`:
  Mathieu canonical 1-form identity and `TauCeti.stdSymplecticForm` pullback theorem.
* `Papers.arxiv_1701_02147.ksMomentumInv_mul_ksFiberQuat`,
  `Papers.arxiv_1701_02147.ksMomentum_mul_ksFiberQuat`,
  `Papers.arxiv_1701_02147.ksBilinear_mul_ksFiberQuat`,
  `Papers.arxiv_1701_02147.re_ksMomentumInv_ofVec_sksVec`,
  `Papers.arxiv_1701_02147.vecPart_ksMomentumInv_ofVec_sksVec`,
  `Papers.arxiv_1701_02147.re_ksMomentumInv_ksInvAntipodal`,
  `Papers.arxiv_1701_02147.re_ksMomentumInv_ksInvAntipodal_ne_zero_counterexample`,
  `Papers.arxiv_1701_02147.ofVec_mul_sksGaugeQuat_mul_star`,
  `Papers.arxiv_1701_02147.ksMomentumInv_mul_sksGaugeQuat`,
  `Papers.arxiv_1701_02147.ksMomentumInv_ofVec_sksVec_eq_mul_sksGaugeQuat`:
  phase-space fiber symmetry, SKS momentum formulas, antipodal correction, and gauge reduction.
* `Papers.arxiv_1701_02147.ksCanonical_benchmark_witness`: non-axis canonical benchmark check.

## Source correspondence

* `main.tex` (Section 3.2, lines 563–665):
  - Line 569 (Mathieu transformation `X · dx = V · dv`): `ksForwardDeriv`, `hasFDerivAt_ksForward`,
    `inner_ksMomentum_ksForwardDeriv`, `inner_ksMomentum_ksForwardDeriv_of_ksBilinear_eq_zero`,
    `inner_ksMomentumInv_eq_inner_ksForwardDeriv`, `inner_ksMomentum_deriv_ksForward`,
    `ksMomentumDeriv`, `ksMomentumFDeriv`, `hasFDerivAt_ksMomentum`, `ksBilinearFDeriv`,
    `hasFDerivAt_ksBilinear`, `stdSymplecticForm_ksMapDeriv_of_ksBilinear_eq_zero`.
  - Eq. (47) (573), Eq. (48) (577–580): `ksMomentumQuat`, `ksMomentum`,
    `ksMomentum_eq_wedge`, `ksMomentum_eq_vector`.
  - Eq. (49) (584–585), Eq. (50) (590), Eq. (51) (594), line 595,
    Eq. (52) (601), lines 605–606: `ksBilinearQuat`, `ksBilinearVec`, `ksBilinear`,
    `ksBilinearVec_eq`, `re_ksMomentumQuat`, `re_ksMomentumQuat_eq_zero_iff`,
    `ofVec_ksMomentum_of_ksBilinear_eq_zero`, `ksBilinear_eq_inner_quatWedge`,
    `ksBilinear_eq_inner_mul`, `ksBilinear_e1_eq_inner_mul`, `ksBilinear_depritOfVivarelli_e1`,
    `re_eq_of_ksBilinear_eq_zero`, `re_inv_two_ksRadius_smul_mul_mkVec_mul_star`,
    `re_momentum_mkVec_ne_ksBilinear_counterexample`.
  - Eq. (53) (613), Eq. (54) (617–621): `ksMomentumInvQuat`, `ksMomentumInv`,
    `ksMomentumQuat_ksMomentumInv`, `ksMomentum_ksMomentumInv`, `ksBilinear_ksMomentumInv`,
    `ksMomentumInv_ksMomentum`, `re_ksMomentumInv_eq_wedge`, `re_ksMomentumInv`,
    `vecPart_ksMomentumInv`.
  - Lines 624–649, Eq. (55) (637), line 639, Eq. (56) (646):
    `ksMomentumInv_mul_ksFiberQuat`, `ksMomentumQuat_mul_ksFiberQuat`,
    `ksMomentum_mul_ksFiberQuat`, `ksBilinear_mul_ksFiberQuat`, `re_ksMomentumInv_of_re_eq_zero`,
    `re_ksMomentumInv_ofVec_sksVec`, `re_ksMomentumInv_ksInvAntipodal`,
    `re_ksMomentumInv_ksInvAntipodal_eq_zero_iff`,
    `re_ksMomentumInv_ksInvAntipodal_ne_zero_counterexample`,
    `vecPart_ksMomentumInv_ofVec_sksVec`.
  - Eq. (57) (655), line 658, Eq. (58) (662): `ofVec_mul_sksGaugeQuat_mul_star`,
    `ksMomentumInv_mul_ofVec_mul_sksGaugeQuat_mul_star`, `ksMomentumInv_mul_sksGaugeQuat`,
    `ksMomentumInv_neg_mul_sksGaugeQuat`, `ksMomentumInv_ofVec_sksVec_eq_mul_sksGaugeQuat`.

## Implementation notes

* **Section 3.2, Eq. (51) and line 595 (`arXiv:1701.02147v1`)**: While the inner
  product `(star v ∧ star V) · c_q` is independent of the scalar component `c₀` of a general
  defining quaternion `c_q = (c₀, c)` (`ksBilinear_eq_inner_quatWedge_mkVec`), the scalar part
  `X₀` of `(V * c_q * star v) / (2 r)` acquires an extra term `c₀ * (v · V) / (2 r)` when `c₀ ≠ 0`
  (`re_inv_two_ksRadius_smul_mul_mkVec_mul_star`, witnessed on a unit defining quaternion by
  `re_momentum_mkVec_ne_ksBilinear_counterexample`). Thus `X₀ = ((star v ∧ star V) · c_q) / (2 r)`
  requires `c₀ = 0` (the paper's standing choice made on line 441).
* **Section 3.2, line 639 (`arXiv:1701.02147v1`)**: At the antipodal direction `x̂ = -c`, where the
  SKS prescription selects the antipodal representative `v = √(α r) (0, n)` with unit `n ⊥ x`
  (`ksInvAntipodal`), the scalar momentum component `V₀ₛ` is `2 √(‖x‖ / α) ((n × c) · X)`
  (`re_ksMomentumInv_ksInvAntipodal`), rather than identically `0`. Since `n ⊥ c` implies
  `‖n × c‖ = 1`, `V₀ₛ` vanishes if and only if `(n × c) · X = 0`
  (`re_ksMomentumInv_ksInvAntipodal_eq_zero_iff`), as witnessed by
  `re_ksMomentumInv_ksInvAntipodal_ne_zero_counterexample`.
-/

public section

open scoped Matrix Quaternion RealInnerProductSpace

namespace Papers.arxiv_1701_02147

/-! ### Internal Euclidean and Quaternion Calculus Helpers -/

private lemma canon_inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

private lemma canon_norm_sq_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, canon_inner_fin3]; ring

private lemma canon_dotProduct_ofLp (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp u ⬝ᵥ WithLp.ofLp v = ⟪u, v⟫ := by
  rw [canon_inner_fin3, dotProduct, Fin.sum_univ_three]

private lemma canon_cross_smul_left (r : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp (r • u) ⨯₃ WithLp.ofLp v) =
      r • WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
  change WithLp.toLp 2 ((r • WithLp.ofLp u) ⨯₃ WithLp.ofLp v) = _
  rw [LinearMap.map_smul₂, WithLp.toLp_smul]

private lemma canon_cross_smul_right (r : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp (r • v)) =
      r • WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
  change WithLp.toLp 2 (WithLp.ofLp u ⨯₃ (r • WithLp.ofLp v)) = _
  rw [map_smul, WithLp.toLp_smul]

private lemma canon_cross_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp (-v)) =
      -WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
  rw [← neg_one_smul ℝ v, canon_cross_smul_right, neg_one_smul]

private lemma canon_cross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) =
      -WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp u) := by
  rw [← WithLp.toLp_neg, cross_anticomm]

private lemma canon_cross_add_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp (u + v) ⨯₃ WithLp.ofLp w) =
      WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp w) +
        WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w) := by
  change WithLp.toLp 2 ((WithLp.ofLp u + WithLp.ofLp v) ⨯₃ WithLp.ofLp w) = _
  rw [LinearMap.map_add₂, WithLp.toLp_add]

private lemma canon_cross_add_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp (v + w)) =
      WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) +
        WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp w) := by
  change WithLp.toLp 2 (WithLp.ofLp u ⨯₃ (WithLp.ofLp v + WithLp.ofLp w)) = _
  rw [map_add, WithLp.toLp_add]

private lemma canon_cross_cross_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ((WithLp.ofLp u ⨯₃ WithLp.ofLp v) ⨯₃ WithLp.ofLp w) =
      ⟪u, w⟫ • v - ⟪v, w⟫ • u := by
  ext i; rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]
  change ((WithLp.ofLp u ⨯₃ WithLp.ofLp v) ⨯₃ WithLp.ofLp w) i = ⟪u, w⟫ • v i - ⟪v, w⟫ • u i
  rw [cross_cross_eq_smul_sub_smul, canon_dotProduct_ofLp, canon_dotProduct_ofLp]
  simp [smul_eq_mul]

private lemma canon_cross_cross_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ (WithLp.ofLp v ⨯₃ WithLp.ofLp w)) =
      ⟪u, w⟫ • v - ⟪v, u⟫ • w := by
  ext i; rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]
  change (WithLp.ofLp u ⨯₃ (WithLp.ofLp v ⨯₃ WithLp.ofLp w)) i = ⟪u, w⟫ • v i - ⟪v, u⟫ • w i
  rw [cross_cross_eq_smul_sub_smul', canon_dotProduct_ofLp, canon_dotProduct_ofLp]
  simp [smul_eq_mul]

private lemma canon_inner_cross_cycle (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v), w⟫ =
      ⟪WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w), u⟫ := by
  rw [canon_inner_fin3, canon_inner_fin3]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma canon_ofVec_neg (u : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.ofVec (-u) = -Quaternion.ofVec u := by
  rw [← neg_one_smul ℝ u, Quaternion.ofVec_smul, neg_one_smul]

private lemma canon_norm_unit_mk {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [canon_norm_sq_fin3]; simpa using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))]

private lemma canon_mul_ofVec_mul_star (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    V * Quaternion.ofVec c * star v =
      Quaternion.mkVec
        ⟪-v.re • V.vecPart + V.re • v.vecPart +
          WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp V.vecPart), c⟫
        (⟪c, v.vecPart⟫ • V.vecPart +
          (v.re * V.re - ⟪v.vecPart, V.vecPart⟫) • c +
          WithLp.toLp 2
            (WithLp.ofLp (V.re • v.vecPart + v.re • V.vecPart) ⨯₃ WithLp.ofLp c) +
          ⟪c, V.vecPart⟫ • v.vecPart) := by
  conv_lhs =>
    rw [← Quaternion.mkVec_re_vecPart V, ← Quaternion.mkVec_re_vecPart v, Quaternion.ofVec_def,
      Quaternion.star_mkVec]
  rw [Quaternion.mkVec_mul_mkVec, mul_zero, zero_smul, add_zero, zero_sub,
    Quaternion.mkVec_mul_mkVec, inner_neg_right, sub_neg_eq_add, inner_add_left,
    real_inner_smul_left, smul_neg, canon_cross_neg_right, canon_cross_add_left,
    canon_cross_smul_left, canon_cross_cross_left, canon_cross_add_left,
    canon_cross_smul_left, canon_cross_smul_left, canon_cross_anticomm c v.vecPart,
    Quaternion.mkVec_inj]
  refine ⟨?_, ?_⟩
  · rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      canon_inner_cross_cycle V.vecPart c v.vecPart, canon_inner_cross_cycle c v.vecPart V.vecPart,
      real_inner_comm c v.vecPart]; ring
  · rw [real_inner_comm V.vecPart c, real_inner_comm V.vecPart v.vecPart]; module

private noncomputable def canonReCLM : ℍ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := QuaternionAlgebra.re, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] private lemma canonReCLM_apply (q : ℍ) : canonReCLM q = q.re := rfl

private noncomputable def canonVecPartCLM : ℍ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := Quaternion.vecPart
      map_add' := Quaternion.vecPart_add, map_smul' := Quaternion.vecPart_smul }

@[simp] private lemma canonVecPartCLM_apply (q : ℍ) : canonVecPartCLM q = q.vecPart := rfl

private noncomputable def canonStarCLM : ℍ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul }

@[simp] private lemma canonStarCLM_apply (q : ℍ) : canonStarCLM q = star q := rfl

/-! ### 1. KS Momentum Lift and Vector Forms -/

section MomentumLift

/-- Quaternionic generalized Kustaanheimo–Stiefel momentum map:
`ksMomentumQuat α c v V = (2 * ksRadius α v)⁻¹ • (V * Quaternion.ofVec c * star v)`. -/
@[expose]
noncomputable def ksMomentumQuat (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) : ℍ :=
  (2 * ksRadius α v)⁻¹ • (V * Quaternion.ofVec c * star v)

/-- Definitional formula for `Papers.arxiv_1701_02147.ksMomentumQuat`. -/
theorem ksMomentumQuat_def (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksMomentumQuat α c v V = (2 * ksRadius α v)⁻¹ • (V * Quaternion.ofVec c * star v) := rfl

/-- Euclidean three-vector generalized KS momentum map `(ksMomentumQuat α c v V).vecPart`. -/
@[expose]
noncomputable def ksMomentum (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    EuclideanSpace ℝ (Fin 3) := (ksMomentumQuat α c v V).vecPart

/-- Definitional formula for `Papers.arxiv_1701_02147.ksMomentum`. -/
theorem ksMomentum_def (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksMomentum α c v V = (ksMomentumQuat α c v V).vecPart := rfl

@[simp, grind =] theorem ksMomentumQuat_zero_left (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (V : ℍ) :
    ksMomentumQuat α c 0 V = 0 := by rw [ksMomentumQuat_def, star_zero, mul_zero, smul_zero]

@[simp, grind =] theorem ksMomentumQuat_zero_right (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksMomentumQuat α c v 0 = 0 := by rw [ksMomentumQuat_def, zero_mul, zero_mul, smul_zero]

@[simp, grind =] theorem ksMomentumQuat_neg_left (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksMomentumQuat α c (-v) V = -ksMomentumQuat α c v V := by
  rw [ksMomentumQuat_def, ksMomentumQuat_def, ksRadius_neg, star_neg, mul_neg, smul_neg]

@[simp, grind =] theorem ksMomentumQuat_neg_right (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksMomentumQuat α c v (-V) = -ksMomentumQuat α c v V := by
  rw [ksMomentumQuat_def, ksMomentumQuat_def, neg_mul, neg_mul, smul_neg]

/-- Right additivity of `ksMomentumQuat` in the conjugate momentum `V`. -/
theorem ksMomentumQuat_add_right (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V₁ V₂ : ℍ) :
    ksMomentumQuat α c v (V₁ + V₂) = ksMomentumQuat α c v V₁ + ksMomentumQuat α c v V₂ := by
  rw [ksMomentumQuat_def, ksMomentumQuat_def, ksMomentumQuat_def, add_mul, add_mul, smul_add]

@[simp, grind =] theorem ksMomentumQuat_smul_right (α s : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (v V : ℍ) : ksMomentumQuat α c v (s • V) = s • ksMomentumQuat α c v V := by
  rw [ksMomentumQuat_def, ksMomentumQuat_def, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
    smul_comm]

@[simp, grind =] theorem ksMomentum_zero_left (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (V : ℍ) :
    ksMomentum α c 0 V = 0 := by
  rw [ksMomentum_def, ksMomentumQuat_zero_left, Quaternion.vecPart_zero]

@[simp, grind =] theorem ksMomentum_zero_right (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksMomentum α c v 0 = 0 := by
  rw [ksMomentum_def, ksMomentumQuat_zero_right, Quaternion.vecPart_zero]

@[simp, grind =] theorem ksMomentum_neg_left (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksMomentum α c (-v) V = -ksMomentum α c v V := by
  rw [ksMomentum_def, ksMomentumQuat_neg_left, Quaternion.vecPart_neg, ksMomentum_def]

@[simp, grind =] theorem ksMomentum_neg_right (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksMomentum α c v (-V) = -ksMomentum α c v V := by
  rw [ksMomentum_def, ksMomentumQuat_neg_right, Quaternion.vecPart_neg, ksMomentum_def]

/-- Right additivity of `ksMomentum` in the conjugate momentum `V`. -/
theorem ksMomentum_add_right (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V₁ V₂ : ℍ) :
    ksMomentum α c v (V₁ + V₂) = ksMomentum α c v V₁ + ksMomentum α c v V₂ := by
  rw [ksMomentum_def, ksMomentumQuat_add_right, Quaternion.vecPart_add, ksMomentum_def,
    ksMomentum_def]

@[simp, grind =] theorem ksMomentum_smul_right (α s : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksMomentum α c v (s • V) = s • ksMomentum α c v V := by
  rw [ksMomentum_def, ksMomentumQuat_smul_right, Quaternion.vecPart_smul, ksMomentum_def]

/-- Explicit Euclidean vector expansion of `ksMomentum`. -/
theorem ksMomentum_eq_vector (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksMomentum α c v V =
      (2 * ksRadius α v)⁻¹ •
        (⟪c, v.vecPart⟫ • V.vecPart +
          (v.re * V.re - ⟪v.vecPart, V.vecPart⟫) • c +
          WithLp.toLp 2
            (WithLp.ofLp (V.re • v.vecPart + v.re • V.vecPart) ⨯₃ WithLp.ofLp c) +
          ⟪c, V.vecPart⟫ • v.vecPart) := by
  rw [ksMomentum_def, ksMomentumQuat_def, canon_mul_ofVec_mul_star, Quaternion.vecPart_smul,
    Quaternion.vecPart_mkVec]

/-- Iterated quaternion-cross-product (`quatWedge`) expansion of `ksMomentum`. -/
theorem ksMomentum_eq_wedge (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksMomentum α c v V =
      (2 * ksRadius α v)⁻¹ •
        (⟪c, v.vecPart⟫ • V.vecPart +
          (quatWedge V (quatWedge v (Quaternion.ofVec c))).vecPart) := by
  rw [ksMomentum_eq_vector]; congr 1
  rw [quatWedge_eq_ofVec v (Quaternion.ofVec c), Quaternion.re_ofVec, Quaternion.vecPart_ofVec,
    zero_smul, sub_zero, vecPart_quatWedge, Quaternion.re_ofVec, Quaternion.vecPart_ofVec,
    zero_smul, sub_zero, smul_add, smul_smul, canon_cross_add_right, canon_cross_smul_right,
    canon_cross_cross_right, canon_cross_add_left, canon_cross_smul_left, canon_cross_smul_left,
    real_inner_comm c V.vecPart, mul_comm v.re V.re]; module

end MomentumLift

/-! ### 2. KS Bilinear Invariant and Defining-Quaternion Scalar Erratum -/

section BilinearInvariant

/-- Quaternionic KS bilinear vector `ksBilinearQuat v V = quatWedge (star v) (star V)`. -/
@[expose]
noncomputable def ksBilinearQuat (v V : ℍ) : ℍ := quatWedge (star v) (star V)

/-- Definitional formula for `Papers.arxiv_1701_02147.ksBilinearQuat`. -/
theorem ksBilinearQuat_def (v V : ℍ) : ksBilinearQuat v V = quatWedge (star v) (star V) := rfl

/-- Three-dimensional Euclidean KS bilinear vector `(ksBilinearQuat v V).vecPart`. -/
@[expose]
noncomputable def ksBilinearVec (v V : ℍ) : EuclideanSpace ℝ (Fin 3) :=
  (ksBilinearQuat v V).vecPart

/-- Definitional formula for `Papers.arxiv_1701_02147.ksBilinearVec`. -/
theorem ksBilinearVec_def (v V : ℍ) : ksBilinearVec v V = (ksBilinearQuat v V).vecPart := rfl

/-- Scalar KS bilinear constraint `ksBilinear c v V = ⟪ksBilinearVec v V, c⟫`. -/
@[expose]
noncomputable def ksBilinear (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) : ℝ :=
  ⟪ksBilinearVec v V, c⟫

/-- Definitional formula for `Papers.arxiv_1701_02147.ksBilinear`. -/
theorem ksBilinear_def (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksBilinear c v V = ⟪ksBilinearVec v V, c⟫ := rfl

/-- `ksBilinearQuat v V` is always a pure quaternion (`re = 0`). -/
@[simp, grind =] theorem re_ksBilinearQuat (v V : ℍ) : (ksBilinearQuat v V).re = 0 := by
  rw [ksBilinearQuat_def, re_quatWedge]

/-- Explicit scalar–vector formula `ksBilinearVec v V = -v.re • V.vecPart + V.re • v.vecPart +
v.vecPart × V.vecPart`. -/
theorem ksBilinearVec_eq (v V : ℍ) :
    ksBilinearVec v V =
      -v.re • V.vecPart + V.re • v.vecPart +
        WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp V.vecPart) := by
  rw [ksBilinearVec_def, ksBilinearQuat_def, quatWedge_star_star, Quaternion.vecPart_ofVec]
  module

/-- Pure-quaternion embedding of `ksBilinearVec v V` recovers `ksBilinearQuat v V`. -/
@[simp, grind =] theorem ofVec_ksBilinearVec (v V : ℍ) :
    Quaternion.ofVec (ksBilinearVec v V) = ksBilinearQuat v V := by
  rw [ksBilinearVec_def, ksBilinearQuat_def, quatWedge_star_star, Quaternion.vecPart_ofVec]

@[simp, grind =] theorem ksBilinearQuat_zero_left (V : ℍ) : ksBilinearQuat 0 V = 0 := by
  rw [ksBilinearQuat_def, star_zero, quatWedge_zero_left]

@[simp, grind =] theorem ksBilinearQuat_zero_right (v : ℍ) : ksBilinearQuat v 0 = 0 := by
  rw [ksBilinearQuat_def, star_zero, quatWedge_zero_right]

@[simp, grind =] theorem ksBilinearQuat_self (v : ℍ) : ksBilinearQuat v v = 0 := by
  rw [ksBilinearQuat_def, quatWedge_self]

/-- Antisymmetry of `ksBilinearQuat`: `ksBilinearQuat v V = -ksBilinearQuat V v`. -/
theorem ksBilinearQuat_anticomm (v V : ℍ) : ksBilinearQuat v V = -ksBilinearQuat V v := by
  rw [ksBilinearQuat_def, ksBilinearQuat_def, quatWedge_anticomm]

@[simp, grind =] theorem ksBilinearVec_zero_left (V : ℍ) : ksBilinearVec 0 V = 0 := by
  rw [ksBilinearVec_def, ksBilinearQuat_zero_left, Quaternion.vecPart_zero]

@[simp, grind =] theorem ksBilinearVec_zero_right (v : ℍ) : ksBilinearVec v 0 = 0 := by
  rw [ksBilinearVec_def, ksBilinearQuat_zero_right, Quaternion.vecPart_zero]

@[simp, grind =] theorem ksBilinearVec_self (v : ℍ) : ksBilinearVec v v = 0 := by
  rw [ksBilinearVec_def, ksBilinearQuat_self, Quaternion.vecPart_zero]

/-- Antisymmetry of `ksBilinearVec`: `ksBilinearVec v V = -ksBilinearVec V v`. -/
theorem ksBilinearVec_anticomm (v V : ℍ) : ksBilinearVec v V = -ksBilinearVec V v := by
  rw [ksBilinearVec_def, ksBilinearQuat_anticomm, Quaternion.vecPart_neg, ksBilinearVec_def]

@[simp, grind =] theorem ksBilinear_zero_defining (v V : ℍ) : ksBilinear 0 v V = 0 := by
  rw [ksBilinear_def, inner_zero_right]

@[simp, grind =] theorem ksBilinear_zero_left (c : EuclideanSpace ℝ (Fin 3)) (V : ℍ) :
    ksBilinear c 0 V = 0 := by rw [ksBilinear_def, ksBilinearVec_zero_left, inner_zero_left]

@[simp, grind =] theorem ksBilinear_zero_right (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksBilinear c v 0 = 0 := by rw [ksBilinear_def, ksBilinearVec_zero_right, inner_zero_left]

@[simp, grind =] theorem ksBilinear_self (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksBilinear c v v = 0 := by rw [ksBilinear_def, ksBilinearVec_self, inner_zero_left]

/-- Antisymmetry of `ksBilinear`: `ksBilinear c v V = -ksBilinear c V v`. -/
theorem ksBilinear_anticomm (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksBilinear c v V = -ksBilinear c V v := by
  rw [ksBilinear_def, ksBilinearVec_anticomm, inner_neg_left, ksBilinear_def]

@[simp, grind =] theorem ksBilinear_neg_left (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksBilinear c (-v) V = -ksBilinear c v V := by
  rw [ksBilinear_def, ksBilinearVec_def, ksBilinearQuat_def, star_neg, quatWedge_neg_left,
    Quaternion.vecPart_neg, inner_neg_left, ← ksBilinearQuat_def, ← ksBilinearVec_def,
    ksBilinear_def]

@[simp, grind =] theorem ksBilinear_neg_right (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksBilinear c v (-V) = -ksBilinear c v V := by
  rw [ksBilinear_def, ksBilinearVec_def, ksBilinearQuat_def, star_neg, quatWedge_neg_right,
    Quaternion.vecPart_neg, inner_neg_left, ← ksBilinearQuat_def, ← ksBilinearVec_def,
    ksBilinear_def]

/-- Left additivity of `ksBilinear` in `v`. -/
theorem ksBilinear_add_left (c : EuclideanSpace ℝ (Fin 3)) (v₁ v₂ V : ℍ) :
    ksBilinear c (v₁ + v₂) V = ksBilinear c v₁ V + ksBilinear c v₂ V := by
  rw [ksBilinear_def, ksBilinearVec_def, ksBilinearQuat_def, star_add, quatWedge_add_left,
    Quaternion.vecPart_add, inner_add_left, ← ksBilinearQuat_def, ← ksBilinearQuat_def,
    ← ksBilinearVec_def, ← ksBilinearVec_def, ksBilinear_def, ksBilinear_def]

/-- Right additivity of `ksBilinear` in `V`. -/
theorem ksBilinear_add_right (c : EuclideanSpace ℝ (Fin 3)) (v V₁ V₂ : ℍ) :
    ksBilinear c v (V₁ + V₂) = ksBilinear c v V₁ + ksBilinear c v V₂ := by
  rw [ksBilinear_def, ksBilinearVec_def, ksBilinearQuat_def, star_add, quatWedge_add_right,
    Quaternion.vecPart_add, inner_add_left, ← ksBilinearQuat_def, ← ksBilinearQuat_def,
    ← ksBilinearVec_def, ← ksBilinearVec_def, ksBilinear_def, ksBilinear_def]

@[simp, grind =] theorem ksBilinear_smul_left (s : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksBilinear c (s • v) V = s * ksBilinear c v V := by
  rw [ksBilinear_def, ksBilinearVec_def, ksBilinearQuat_def, Quaternion.star_smul,
    quatWedge_smul_left, Quaternion.vecPart_smul, real_inner_smul_left, ← ksBilinearQuat_def,
    ← ksBilinearVec_def, ksBilinear_def]

@[simp, grind =] theorem ksBilinear_smul_right (s : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksBilinear c v (s • V) = s * ksBilinear c v V := by
  rw [ksBilinear_def, ksBilinearVec_def, ksBilinearQuat_def, Quaternion.star_smul,
    quatWedge_smul_right, Quaternion.vecPart_smul, real_inner_smul_left, ← ksBilinearQuat_def,
    ← ksBilinearVec_def, ksBilinear_def]

/-- Scalar part of `V * ofVec c * star v` equals `ksBilinear c v V`. -/
theorem re_mul_ofVec_mul_star (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    (V * Quaternion.ofVec c * star v).re = ksBilinear c v V := by
  rw [canon_mul_ofVec_mul_star, Quaternion.re_mkVec, ksBilinear_def, ksBilinearVec_eq]

/-- Quaternionic cross-product inner-product form `ksBilinear c v V =
⟪quatWedge (star v) (star V), ofVec c⟫`. -/
theorem ksBilinear_eq_inner_quatWedge (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksBilinear c v V = ⟪quatWedge (star v) (star V), Quaternion.ofVec c⟫ := by
  rw [inner_eq_re_mul_add_inner_vecPart, re_quatWedge, zero_mul, zero_add,
    Quaternion.vecPart_ofVec, ← ksBilinearQuat_def, ← ksBilinearVec_def, ksBilinear_def]

/-- Independence of `⟪quatWedge (star v) (star V), mkVec c₀ c⟫` from the scalar component `c₀`. -/
theorem ksBilinear_eq_inner_quatWedge_mkVec (c₀ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksBilinear c v V = ⟪quatWedge (star v) (star V), Quaternion.mkVec c₀ c⟫ := by
  rw [inner_eq_re_mul_add_inner_vecPart, re_quatWedge, zero_mul, zero_add,
    Quaternion.vecPart_mkVec, ← ksBilinearQuat_def, ← ksBilinearVec_def, ksBilinear_def]

/-- Quaternionic inner-product representation `ksBilinear c v V = ⟪v, V * ofVec c⟫`. -/
theorem ksBilinear_eq_inner_mul (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ksBilinear c v V = ⟪v, V * Quaternion.ofVec c⟫ := by
  rw [← re_mul_ofVec_mul_star, Quaternion.inner_def]
  calc (V * Quaternion.ofVec c * star v).re
      = (star (V * Quaternion.ofVec c * star v)).re := (Quaternion.re_star _).symm
    _ = (v * star (V * Quaternion.ofVec c)).re := by rw [star_mul, star_star]

/-- Specialization of `ksBilinear_eq_inner_mul` to `c = e₁ = (1, 0, 0)` recovering `v · (V e₁)`. -/
theorem ksBilinear_e1_eq_inner_mul (v V : ℍ) :
    ksBilinear (WithLp.toLp 2 ![1, 0, 0]) v V = ⟪v, V * (⟨0, 1, 0, 0⟩ : ℍ)⟫ := by
  have he1 : Quaternion.ofVec (WithLp.toLp 2 ![1, 0, 0]) = (⟨0, 1, 0, 0⟩ : ℍ) := by
    rw [Quaternion.ofVec_def, Quaternion.mkVec_def]; simp
  rw [ksBilinear_eq_inner_mul, he1]

/-- Under `depritOfVivarelli` with `c = e₁`, `ksBilinear` coincides identically with `ks1Bilinear`.
-/
theorem ksBilinear_depritOfVivarelli_e1 (u U : Fin 4 → ℝ) :
    ksBilinear (WithLp.toLp 2 ![1, 0, 0]) (depritOfVivarelli u) (depritOfVivarelli U) =
      ks1Bilinear u U := by
  rw [ksBilinear_e1_eq_inner_mul, Quaternion.inner_def, depritOfVivarelli_def,
    depritOfVivarelli_def, ks1Bilinear_def]
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]; ring

/-- Scalar part `(ksMomentumQuat α c v V).re = ksBilinear c v V / (2 * ksRadius α v)`. -/
@[simp, grind =] theorem re_ksMomentumQuat (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    (ksMomentumQuat α c v V).re = ksBilinear c v V / (2 * ksRadius α v) := by
  rw [ksMomentumQuat_def, Quaternion.re_smul, re_mul_ofVec_mul_star, smul_eq_mul, div_eq_inv_mul]

/-- For `0 < α` and `v ≠ 0`, `(ksMomentumQuat α c v V).re = 0 ↔ ksBilinear c v V = 0`. -/
theorem re_ksMomentumQuat_eq_zero_iff {α : ℝ} (hα : 0 < α) (c : EuclideanSpace ℝ (Fin 3))
    {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    (ksMomentumQuat α c v V).re = 0 ↔ ksBilinear c v V = 0 := by
  have hden : 2 * ksRadius α v ≠ 0 := by linarith [ksRadius_pos hα hv]
  rw [re_ksMomentumQuat, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right hden, fun h ↦ Or.inl h⟩

/-- Whenever `ksBilinear c v V = 0`, `ofVec (ksMomentum α c v V) = ksMomentumQuat α c v V`. -/
theorem ofVec_ksMomentum_of_ksBilinear_eq_zero (α : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    {v V : ℍ} (hJ : ksBilinear c v V = 0) :
    Quaternion.ofVec (ksMomentum α c v V) = ksMomentumQuat α c v V := by
  have hre : (ksMomentumQuat α c v V).re = 0 := by rw [re_ksMomentumQuat, hJ, zero_div]
  rw [ksMomentum_def, Quaternion.ofVec_def, ← hre, Quaternion.mkVec_re_vecPart]

/-- Unique determination of `V.re` from `(v, V.vecPart)` under `ksBilinear c v V = 0` when
`⟪v.vecPart, c⟫ ≠ 0`. -/
theorem re_eq_of_ksBilinear_eq_zero {c : EuclideanSpace ℝ (Fin 3)} {v V : ℍ}
    (hvc : ⟪v.vecPart, c⟫ ≠ 0) (hJ : ksBilinear c v V = 0) :
    V.re =
      (v.re * ⟪V.vecPart, c⟫ -
          ⟪WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp V.vecPart), c⟫) /
        ⟪v.vecPart, c⟫ := by
  rw [ksBilinear_def, ksBilinearVec_eq, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left] at hJ
  rw [eq_div_iff hvc]; linarith

/-- Equivalence form of `re_eq_of_ksBilinear_eq_zero` when `⟪v.vecPart, c⟫ ≠ 0`. -/
theorem ksBilinear_eq_zero_iff_re_eq {c : EuclideanSpace ℝ (Fin 3)} {v V : ℍ}
    (hvc : ⟪v.vecPart, c⟫ ≠ 0) :
    ksBilinear c v V = 0 ↔
      V.re =
        (v.re * ⟪V.vecPart, c⟫ -
            ⟪WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp V.vecPart), c⟫) /
          ⟪v.vecPart, c⟫ := by
  refine ⟨re_eq_of_ksBilinear_eq_zero hvc, fun hre ↦ ?_⟩
  have hmul := (eq_div_iff hvc).mp hre
  rw [ksBilinear_def, ksBilinearVec_eq, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]; linarith

/-- Exact scalar part of `(2 * ksRadius α v)⁻¹ • (V * mkVec c₀ c * star v)` for a general
defining quaternion `mkVec c₀ c`: an additional `c₀ * ⟪v, V⟫` term appears whenever `c₀ ≠ 0`. -/
theorem re_inv_two_ksRadius_smul_mul_mkVec_mul_star (α c₀ : ℝ)
    (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    ((2 * ksRadius α v)⁻¹ • (V * Quaternion.mkVec c₀ c * star v)).re =
      (c₀ * ⟪v, V⟫ + ksBilinear c v V) / (2 * ksRadius α v) := by
  have hsplit : Quaternion.mkVec c₀ c = (c₀ : ℍ) + Quaternion.ofVec c := by
    rw [Quaternion.ofVec_def]; ext <;> simp
  have hinner : (V * star v).re = ⟪v, V⟫ := by
    rw [Quaternion.inner_def, ← Quaternion.re_star (V * star v), star_mul, star_star]
  rw [hsplit, mul_add, add_mul, Quaternion.mul_coe_eq_smul, Algebra.smul_mul_assoc,
    Quaternion.re_smul, Quaternion.re_add, Quaternion.re_smul, hinner, re_mul_ofVec_mul_star,
    smul_eq_mul, smul_eq_mul, div_eq_inv_mul]

/-- Counterexample to line 595 (`X₀ = ((star v ∧ star V) · c_q) / (2 r)` regardless of `c₀`): for
the unit defining quaternion `c_q = mkVec (3 / 5) ((4 / 5) • e₁)`, `α = 1`, `v = 1`, and `V = 1`,
the scalar part of `(V * c_q * star v) / (2 r)` is `3 / 10 ≠ 0 = ⟪ksBilinearQuat v V, c_q⟫ / (2 r)`.
-/
theorem re_momentum_mkVec_ne_ksBilinear_counterexample :
    let cq : ℍ := Quaternion.mkVec (3 / 5) ((4 / 5 : ℝ) • WithLp.toLp 2 ![1, 0, 0])
    Quaternion.normSq cq = 1 ∧
      ((2 * ksRadius 1 (1 : ℍ))⁻¹ • ((1 : ℍ) * cq * star (1 : ℍ))).re = 3 / 10 ∧
      ⟪ksBilinearQuat (1 : ℍ) (1 : ℍ), cq⟫ / (2 * ksRadius 1 (1 : ℍ)) = 0 ∧
      ((2 * ksRadius 1 (1 : ℍ))⁻¹ • ((1 : ℍ) * cq * star (1 : ℍ))).re ≠
        ⟪ksBilinearQuat (1 : ℍ) (1 : ℍ), cq⟫ / (2 * ksRadius 1 (1 : ℍ)) := by
  intro cq
  have he1 : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    canon_norm_unit_mk (by norm_num)
  have hns : Quaternion.normSq cq = 1 := by
    rw [Quaternion.normSq_mkVec, norm_smul, Real.norm_eq_abs, he1]; norm_num
  have hrad : ksRadius 1 (1 : ℍ) = 1 := by rw [ksRadius_def, map_one, div_one]
  have hlhs : ((2 * ksRadius 1 (1 : ℍ))⁻¹ • ((1 : ℍ) * cq * star (1 : ℍ))).re = 3 / 10 := by
    rw [re_inv_two_ksRadius_smul_mul_mkVec_mul_star, ksBilinear_self, hrad, Quaternion.inner_self,
      map_one]; norm_num
  have hrhs : ⟪ksBilinearQuat (1 : ℍ) (1 : ℍ), cq⟫ / (2 * ksRadius 1 (1 : ℍ)) = 0 := by
    rw [ksBilinearQuat_self, inner_zero_left, zero_div]
  refine ⟨hns, hlhs, hrhs, ?_⟩; rw [hlhs, hrhs]; norm_num

end BilinearInvariant

/-! ### 3. Inverse Momentum Map and Right/Left Inversions -/

section MomentumInverse

/-- Quaternionic inverse KS momentum map `ksMomentumInvQuat α c v Xq = (2 / α) • (Xq * v * star c)`.
-/
@[expose]
noncomputable def ksMomentumInvQuat (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v Xq : ℍ) : ℍ :=
  (2 / α) • (Xq * v * star (Quaternion.ofVec c))

/-- Definitional formula for `Papers.arxiv_1701_02147.ksMomentumInvQuat`. -/
theorem ksMomentumInvQuat_def (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v Xq : ℍ) :
    ksMomentumInvQuat α c v Xq = (2 / α) • (Xq * v * star (Quaternion.ofVec c)) := rfl

/-- Inverse KS momentum map `ksMomentumInv α c v X = ksMomentumInvQuat α c v (ofVec X)`. -/
@[expose]
noncomputable def ksMomentumInv (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ)
    (X : EuclideanSpace ℝ (Fin 3)) : ℍ := ksMomentumInvQuat α c v (Quaternion.ofVec X)

/-- Definitional formula for `Papers.arxiv_1701_02147.ksMomentumInv`. -/
theorem ksMomentumInv_def (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    ksMomentumInv α c v X = ksMomentumInvQuat α c v (Quaternion.ofVec X) := rfl

@[simp, grind =] theorem ksMomentumInvQuat_zero_left (α : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (Xq : ℍ) : ksMomentumInvQuat α c 0 Xq = 0 := by
  rw [ksMomentumInvQuat_def, mul_zero, zero_mul, smul_zero]

@[simp, grind =] theorem ksMomentumInvQuat_zero_right (α : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (v : ℍ) : ksMomentumInvQuat α c v 0 = 0 := by
  rw [ksMomentumInvQuat_def, zero_mul, zero_mul, smul_zero]

@[simp, grind =] theorem ksMomentumInv_zero_left (α : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3)) : ksMomentumInv α c 0 X = 0 := by
  rw [ksMomentumInv_def, ksMomentumInvQuat_zero_left]

@[simp, grind =] theorem ksMomentumInv_zero_right (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksMomentumInv α c v 0 = 0 := by
  rw [ksMomentumInv_def, Quaternion.ofVec_zero, ksMomentumInvQuat_zero_right]

@[simp, grind =] theorem ksMomentumInv_neg_left (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ)
    (X : EuclideanSpace ℝ (Fin 3)) : ksMomentumInv α c (-v) X = -ksMomentumInv α c v X := by
  rw [ksMomentumInv_def, ksMomentumInv_def, ksMomentumInvQuat_def, ksMomentumInvQuat_def,
    mul_neg, neg_mul, smul_neg]

@[simp, grind =] theorem ksMomentumInv_neg_right (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ)
    (X : EuclideanSpace ℝ (Fin 3)) : ksMomentumInv α c v (-X) = -ksMomentumInv α c v X := by
  rw [ksMomentumInv_def, ksMomentumInv_def, ksMomentumInvQuat_def, ksMomentumInvQuat_def,
    canon_ofVec_neg, neg_mul, neg_mul, smul_neg]

/-- Right additivity of `ksMomentumInv` in `X`. -/
theorem ksMomentumInv_add_right (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ)
    (X₁ X₂ : EuclideanSpace ℝ (Fin 3)) :
    ksMomentumInv α c v (X₁ + X₂) = ksMomentumInv α c v X₁ + ksMomentumInv α c v X₂ := by
  rw [ksMomentumInv_def, ksMomentumInv_def, ksMomentumInv_def, ksMomentumInvQuat_def,
    ksMomentumInvQuat_def, ksMomentumInvQuat_def, Quaternion.ofVec_add, add_mul, add_mul,
    smul_add]

@[simp, grind =] theorem ksMomentumInv_smul_right (α s : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ)
    (X : EuclideanSpace ℝ (Fin 3)) : ksMomentumInv α c v (s • X) = s • ksMomentumInv α c v X := by
  rw [ksMomentumInv_def, ksMomentumInv_def, ksMomentumInvQuat_def, ksMomentumInvQuat_def,
    Quaternion.ofVec_smul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smul_comm]

/-- Right-inverse identity on full quaternions for `α ≠ 0`, `‖c‖ = 1`, and `v ≠ 0`. -/
theorem ksMomentumQuat_ksMomentumInvQuat {α : ℝ} (hα : α ≠ 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (Xq : ℍ) :
    ksMomentumQuat α c v (ksMomentumInvQuat α c v Xq) = Xq := by
  have hns : Quaternion.normSq v ≠ 0 := Quaternion.normSq_ne_zero.mpr hv
  have hc_mul : star (Quaternion.ofVec c) * Quaternion.ofVec c = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_ofVec, hc, one_pow, Quaternion.coe_one]
  rw [ksMomentumQuat_def, ksMomentumInvQuat_def, ksRadius_def, Algebra.smul_mul_assoc,
    Algebra.smul_mul_assoc, smul_smul]
  have hprod : Xq * v * star (Quaternion.ofVec c) * Quaternion.ofVec c * star v =
      Quaternion.normSq v • Xq := by
    calc Xq * v * star (Quaternion.ofVec c) * Quaternion.ofVec c * star v
        = Xq * v * (star (Quaternion.ofVec c) * Quaternion.ofVec c) * star v := by
          simp only [mul_assoc]
      _ = Xq * (v * star v) := by rw [hc_mul, mul_one, mul_assoc]
      _ = Quaternion.normSq v • Xq := by rw [Quaternion.self_mul_star, Quaternion.mul_coe_eq_smul]
  rw [hprod, smul_smul,
    show (2 * (Quaternion.normSq v / α))⁻¹ * (2 / α) * Quaternion.normSq v = 1 by
      field_simp [hα, hns],
    one_smul]

/-- Quaternionic right-inverse identity (`α ≠ 0`, `‖c‖ = 1`, `v ≠ 0`). -/
theorem ksMomentumQuat_ksMomentumInv {α : ℝ} (hα : α ≠ 0) {c : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (X : EuclideanSpace ℝ (Fin 3)) :
    ksMomentumQuat α c v (ksMomentumInv α c v X) = Quaternion.ofVec X := by
  rw [ksMomentumInv_def, ksMomentumQuat_ksMomentumInvQuat hα hc hv]

/-- Euclidean right-inverse identity: `ksMomentum α c v (ksMomentumInv α c v X) = X` when `α ≠ 0`,
`‖c‖ = 1`, and `v ≠ 0`. -/
theorem ksMomentum_ksMomentumInv {α : ℝ} (hα : α ≠ 0) {c : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (X : EuclideanSpace ℝ (Fin 3)) :
    ksMomentum α c v (ksMomentumInv α c v X) = X := by
  rw [ksMomentum_def, ksMomentumQuat_ksMomentumInv hα hc hv, Quaternion.vecPart_ofVec]

/-- Unconditional bilinear vanishing `ksBilinear c v (ksMomentumInv α c v X) = 0`. -/
@[simp, grind =] theorem ksBilinear_ksMomentumInv (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ)
    (X : EuclideanSpace ℝ (Fin 3)) : ksBilinear c v (ksMomentumInv α c v X) = 0 := by
  have horth : ⟪v, Quaternion.ofVec X * v⟫ = 0 := by
    rw [Quaternion.inner_def, star_mul, Quaternion.star_ofVec, mul_neg, mul_neg, ← mul_assoc,
      Quaternion.self_mul_star, Quaternion.coe_mul_eq_smul, Quaternion.re_neg, Quaternion.re_smul,
      Quaternion.re_ofVec, smul_zero, neg_zero]
  rw [ksBilinear_eq_inner_mul, ksMomentumInv_def, ksMomentumInvQuat_def, Algebra.smul_mul_assoc,
    mul_assoc (Quaternion.ofVec X * v), Quaternion.star_mul_self, Quaternion.mul_coe_eq_smul,
    inner_smul_right, inner_smul_right, horth, mul_zero, mul_zero]

/-- Left-inverse identity on full quaternions for `α ≠ 0`, `‖c‖ = 1`, and `v ≠ 0`. -/
theorem ksMomentumInvQuat_ksMomentumQuat {α : ℝ} (hα : α ≠ 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    ksMomentumInvQuat α c v (ksMomentumQuat α c v V) = V := by
  have hns : Quaternion.normSq v ≠ 0 := Quaternion.normSq_ne_zero.mpr hv
  have hc_mul : Quaternion.ofVec c * star (Quaternion.ofVec c) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_ofVec, hc, one_pow, Quaternion.coe_one]
  rw [ksMomentumInvQuat_def, ksMomentumQuat_def, ksRadius_def, Algebra.smul_mul_assoc,
    Algebra.smul_mul_assoc, smul_smul]
  have hprod : V * Quaternion.ofVec c * star v * v * star (Quaternion.ofVec c) =
      Quaternion.normSq v • V := by
    calc V * Quaternion.ofVec c * star v * v * star (Quaternion.ofVec c)
        = V * Quaternion.ofVec c * (star v * v) * star (Quaternion.ofVec c) := by
          simp only [mul_assoc]
      _ = Quaternion.normSq v • (V * (Quaternion.ofVec c * star (Quaternion.ofVec c))) := by
          rw [Quaternion.star_mul_self, Quaternion.mul_coe_eq_smul, Algebra.smul_mul_assoc,
            mul_assoc]
      _ = Quaternion.normSq v • V := by rw [hc_mul, mul_one]
  rw [hprod, smul_smul,
    show 2 / α * (2 * (Quaternion.normSq v / α))⁻¹ * Quaternion.normSq v = 1 by
      field_simp [hα, hns],
    one_smul]

/-- Constrained left-inverse theorem (`ksBilinear c v V = 0`, `α ≠ 0`, `‖c‖ = 1`, `v ≠ 0`). -/
theorem ksMomentumInv_ksMomentum {α : ℝ} (hα : α ≠ 0) {c : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) {V : ℍ} (hJ : ksBilinear c v V = 0) :
    ksMomentumInv α c v (ksMomentum α c v V) = V := by
  rw [ksMomentumInv_def, ofVec_ksMomentum_of_ksBilinear_eq_zero α c hJ,
    ksMomentumInvQuat_ksMomentumQuat hα hc hv]

private lemma ofVec_mul_mul_star_ofVec (c X : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    Quaternion.ofVec X * v * star (Quaternion.ofVec c) =
      Quaternion.mkVec
        ⟪v.re • c + WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp c), X⟫
        (⟪c, v.vecPart⟫ • X + ⟪v.vecPart, X⟫ • c - ⟪c, X⟫ • v.vecPart +
          v.re • WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp X)) := by
  conv_lhs => rw [← Quaternion.mkVec_re_vecPart v]
  rw [Quaternion.star_ofVec, ← canon_ofVec_neg, Quaternion.ofVec_def, Quaternion.ofVec_def,
    Quaternion.mkVec_mul_mkVec, zero_mul, zero_smul, zero_add, zero_sub,
    Quaternion.mkVec_mul_mkVec, mul_zero, zero_smul, add_zero, inner_neg_right, sub_neg_eq_add,
    neg_smul, smul_neg, neg_neg, canon_cross_neg_right, canon_cross_add_left,
    canon_cross_smul_left, canon_cross_cross_left, Quaternion.mkVec_inj]
  refine ⟨?_, ?_⟩
  · rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      canon_inner_cross_cycle X v.vecPart c, real_inner_comm X c]; ring
  · rw [real_inner_comm X v.vecPart, real_inner_comm X c, real_inner_comm v.vecPart c,
      canon_cross_anticomm X c]; module

/-- Quaternion-wedge formula for the scalar part of `ksMomentumInv α c v X`. -/
theorem re_ksMomentumInv_eq_wedge (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    (ksMomentumInv α c v X).re =
      2 * ⟪quatWedge (star v) (Quaternion.ofVec X), Quaternion.ofVec c⟫ / α := by
  rw [ksMomentumInv_def, ksMomentumInvQuat_def, ofVec_mul_mul_star_ofVec, Quaternion.re_smul,
    Quaternion.re_mkVec, smul_eq_mul, inner_eq_re_mul_add_inner_vecPart, re_quatWedge, zero_mul,
    zero_add, vecPart_quatWedge, Quaternion.re_star, Quaternion.re_ofVec, Quaternion.vecPart_star,
    Quaternion.vecPart_ofVec, Quaternion.vecPart_ofVec, zero_smul, sub_zero,
    ← neg_one_smul ℝ v.vecPart, canon_cross_smul_left, neg_one_smul,
    canon_cross_anticomm v.vecPart X, neg_neg, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, canon_inner_cross_cycle X v.vecPart c,
    real_inner_comm X c]; ring

/-- Euclidean vector formula for the scalar part of `ksMomentumInv α c v X`. -/
theorem re_ksMomentumInv (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    (ksMomentumInv α c v X).re =
      2 * ⟪v.re • c + WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp c), X⟫ / α := by
  rw [ksMomentumInv_def, ksMomentumInvQuat_def, ofVec_mul_mul_star_ofVec, Quaternion.re_smul,
    Quaternion.re_mkVec, smul_eq_mul]; ring

/-- Euclidean vector part of `ksMomentumInv α c v X`. -/
theorem vecPart_ksMomentumInv (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    (ksMomentumInv α c v X).vecPart =
      (2 / α) •
        (⟪c, v.vecPart⟫ • X + ⟪v.vecPart, X⟫ • c - ⟪c, X⟫ • v.vecPart +
          v.re • WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp X)) := by
  rw [ksMomentumInv_def, ksMomentumInvQuat_def, ofVec_mul_mul_star_ofVec, Quaternion.vecPart_smul,
    Quaternion.vecPart_mkVec]

end MomentumInverse

/-! ### 4. Mathieu Canonical 1-Form and Symplectic Pullback -/

section SymplecticPullback

private lemma vecPart_mul_ofVec_mul_star_comm (c : EuclideanSpace ℝ (Fin 3)) (p q : ℍ) :
    (p * Quaternion.ofVec c * star q).vecPart = (q * Quaternion.ofVec c * star p).vecPart := by
  have hstar : star (q * Quaternion.ofVec c * star p) = -(p * Quaternion.ofVec c * star q) := by
    rw [star_mul, star_mul, star_star, Quaternion.star_ofVec]
    simp only [mul_neg, neg_mul, mul_assoc]
  have hv := congrArg Quaternion.vecPart hstar
  rw [Quaternion.vecPart_star, Quaternion.vecPart_neg, neg_inj] at hv; exact hv.symm

/-- Continuous `ℝ`-linear Fréchet derivative of `ksForward α c` at `v`:
`ksForwardDeriv α c v dv = (2 / α) • (dv * ofVec c * star v).vecPart`. -/
@[expose]
noncomputable def ksForwardDeriv (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ℍ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dv ↦ (2 / α) • (dv * Quaternion.ofVec c * star v).vecPart
      map_add' := fun dv₁ dv₂ ↦ by rw [add_mul, add_mul, Quaternion.vecPart_add, smul_add]
      map_smul' := fun r dv ↦ by
        rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Quaternion.vecPart_smul,
          RingHom.id_apply, smul_comm] }

/-- Explicit evaluation formula for `Papers.arxiv_1701_02147.ksForwardDeriv`. -/
theorem ksForwardDeriv_def (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v dv : ℍ) :
    ksForwardDeriv α c v dv = (2 / α) • (dv * Quaternion.ofVec c * star v).vecPart := rfl

/-- Symmetrized product-rule formula for `ksForwardDeriv α c v dv`. -/
theorem ksForwardDeriv_eq_symm (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v dv : ℍ) :
    ksForwardDeriv α c v dv =
      α⁻¹ • (dv * Quaternion.ofVec c * star v + v * Quaternion.ofVec c * star dv).vecPart := by
  rw [ksForwardDeriv_def, Quaternion.vecPart_add,
    ← vecPart_mul_ofVec_mul_star_comm c dv v, ← two_smul ℝ, smul_smul, div_eq_inv_mul,
    mul_comm α⁻¹ 2]

/-- `ksForwardDeriv α c v` is the true Fréchet derivative of `ksForward α c` at `v`. -/
theorem hasFDerivAt_ksForward (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    HasFDerivAt (ksForward α c) (ksForwardDeriv α c v) v := by
  have h1 := (hasFDerivAt_id (𝕜 := ℝ) v).mul' (hasFDerivAt_const (Quaternion.ofVec c) v)
  have h2 := h1.mul' (canonStarCLM.hasFDerivAt (x := v))
  have h3 := (canonVecPartCLM.hasFDerivAt.comp v h2).const_smul α⁻¹
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun dv ↦ ?_)
  · simp [ksForward_def, ksForwardQuat_def]
  · rw [ksForwardDeriv_eq_symm]; simp [add_comm]

/-- Directional / curve derivative of `ksForward α c` along `vCurve : ℝ → ℍ`. -/
theorem hasDerivAt_ksForward (α : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    {vCurve : ℝ → ℍ} {dv : ℍ} {τ : ℝ} (hv : HasDerivAt vCurve dv τ) :
    HasDerivAt (fun t ↦ ksForward α c (vCurve t)) (ksForwardDeriv α c (vCurve τ) dv) τ :=
  (hasFDerivAt_ksForward α c (vCurve τ)).comp_hasDerivAt τ hv

/-- Exact Mathieu 1-form identity (`α ≠ 0`, `‖c‖ = 1`, `v ≠ 0`):
`⟪ksMomentum α c v V, ksForwardDeriv α c v dv⟫ = ⟪V, dv⟫ -
(Quaternion.normSq v)⁻¹ * ksBilinear c v V * ksBilinear c v dv`. -/
theorem inner_ksMomentum_ksForwardDeriv {α : ℝ} (hα : α ≠ 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (V dv : ℍ) :
    ⟪ksMomentum α c v V, ksForwardDeriv α c v dv⟫ =
      ⟪V, dv⟫ - (Quaternion.normSq v)⁻¹ * ksBilinear c v V * ksBilinear c v dv := by
  have hns : Quaternion.normSq v ≠ 0 := Quaternion.normSq_ne_zero.mpr hv
  have hc_mul : Quaternion.ofVec c * star (Quaternion.ofVec c) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_ofVec, hc, one_pow, Quaternion.coe_one]
  set A : ℍ := V * Quaternion.ofVec c * star v
  set B : ℍ := dv * Quaternion.ofVec c * star v
  have hAB_quat : ⟪A, B⟫ = Quaternion.normSq v * ⟪V, dv⟫ := by
    rw [Quaternion.inner_def, Quaternion.inner_def]
    calc (A * star B).re
        = (V * Quaternion.ofVec c * (star v * v) *
            star (Quaternion.ofVec c) * star dv).re := by
          simp only [A, B, star_mul, star_star, mul_assoc]
      _ = Quaternion.normSq v * (V * (Quaternion.ofVec c * star (Quaternion.ofVec c)) *
            star dv).re := by
          rw [Quaternion.star_mul_self, Quaternion.mul_coe_eq_smul, Algebra.smul_mul_assoc,
            Algebra.smul_mul_assoc, Quaternion.re_smul, smul_eq_mul]; simp only [mul_assoc]
      _ = Quaternion.normSq v * (V * star dv).re := by rw [hc_mul, mul_one]
  have hAB_vec : ⟪A.vecPart, B.vecPart⟫ =
      Quaternion.normSq v * ⟪V, dv⟫ - ksBilinear c v V * ksBilinear c v dv := by
    have hsplit := inner_eq_re_mul_add_inner_vecPart A B
    rw [hAB_quat, re_mul_ofVec_mul_star c v V, re_mul_ofVec_mul_star c v dv] at hsplit; linarith
  rw [ksMomentum_def, ksMomentumQuat_def, ksForwardDeriv_def, Quaternion.vecPart_smul,
    real_inner_smul_left, real_inner_smul_right, hAB_vec, ksRadius_def]; field_simp [hα, hns]

/-- Mathieu canonical 1-form identity on the KS bilinear constraint surface `ksBilinear c v V = 0`:
`⟪ksMomentum α c v V, ksForwardDeriv α c v dv⟫ = ⟪V, dv⟫`. -/
theorem inner_ksMomentum_ksForwardDeriv_of_ksBilinear_eq_zero {α : ℝ} (hα : α ≠ 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) {V : ℍ}
    (hJ : ksBilinear c v V = 0) (dv : ℍ) :
    ⟪ksMomentum α c v V, ksForwardDeriv α c v dv⟫ = ⟪V, dv⟫ := by
  rw [inner_ksMomentum_ksForwardDeriv hα hc hv, hJ, mul_zero, zero_mul, sub_zero]

/-- Unconditional metric adjointness between `ksMomentumInv` and `ksForwardDeriv`:
`⟪ksMomentumInv α c v X, dv⟫ = ⟪X, ksForwardDeriv α c v dv⟫`. -/
theorem inner_ksMomentumInv_eq_inner_ksForwardDeriv (α : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (v dv : ℍ) (X : EuclideanSpace ℝ (Fin 3)) :
    ⟪ksMomentumInv α c v X, dv⟫ = ⟪X, ksForwardDeriv α c v dv⟫ := by
  rw [ksMomentumInv_def, ksMomentumInvQuat_def, ksForwardDeriv_def, real_inner_smul_left,
    real_inner_smul_right, Quaternion.inner_def]; congr 1
  calc (Quaternion.ofVec X * v * star (Quaternion.ofVec c) * star dv).re
      = (Quaternion.ofVec X * star (dv * Quaternion.ofVec c * star v)).re := by
        rw [star_mul, star_mul, star_star]; simp only [mul_assoc]
    _ = ⟪Quaternion.ofVec X, dv * Quaternion.ofVec c * star v⟫ := by rw [Quaternion.inner_def]
    _ = ⟪X, (dv * Quaternion.ofVec c * star v).vecPart⟫ := by
        rw [inner_eq_re_mul_add_inner_vecPart, Quaternion.re_ofVec, Quaternion.vecPart_ofVec,
          zero_mul, zero_add]

/-- Curve version of the Mathieu canonical 1-form identity (`X · dx/dτ = V · dv/dτ`). -/
theorem inner_ksMomentum_deriv_ksForward {α : ℝ} (hα : α ≠ 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {vCurve : ℝ → ℍ} {τ : ℝ}
    (hdiff : DifferentiableAt ℝ vCurve τ) (hv : vCurve τ ≠ 0) {V : ℍ}
    (hJ : ksBilinear c (vCurve τ) V = 0) :
    ⟪ksMomentum α c (vCurve τ) V, deriv (fun t ↦ ksForward α c (vCurve t)) τ⟫ =
      ⟪V, deriv vCurve τ⟫ := by
  rw [(hasDerivAt_ksForward α c hdiff.hasDerivAt).deriv]
  exact inner_ksMomentum_ksForwardDeriv_of_ksBilinear_eq_zero hα hc hv hJ (deriv vCurve τ)

/-- Directional derivative expression of `(v, V) ↦ ksMomentum α c v V` along `(dv, dV)`. -/
@[expose]
noncomputable def ksMomentumDeriv (α : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (v V dv dV : ℍ) : EuclideanSpace ℝ (Fin 3) :=
  (2 * ksRadius α v)⁻¹ •
      (dV * Quaternion.ofVec c * star v + V * Quaternion.ofVec c * star dv).vecPart -
    (2 * ⟪v, dv⟫ / Quaternion.normSq v) • ksMomentum α c v V

/-- Definitional formula for `Papers.arxiv_1701_02147.ksMomentumDeriv`. -/
theorem ksMomentumDeriv_def (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V dv dV : ℍ) :
    ksMomentumDeriv α c v V dv dV =
      (2 * ksRadius α v)⁻¹ •
          (dV * Quaternion.ofVec c * star v + V * Quaternion.ofVec c * star dv).vecPart -
        (2 * ⟪v, dv⟫ / Quaternion.normSq v) • ksMomentum α c v V := rfl

/-- Bundled continuous `ℝ`-linear Fréchet derivative of `(v, V) ↦ ksMomentum α c v V` at `(v, V)`.
-/
@[expose]
noncomputable def ksMomentumFDeriv (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    (ℍ × ℍ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ ksMomentumDeriv α c v V p.1 p.2
      map_add' := fun p q ↦ by
        simp only [ksMomentumDeriv_def, Prod.fst_add, Prod.snd_add, star_add, add_mul, mul_add,
          Quaternion.vecPart_add, smul_add, inner_add_right]
        rw [add_div, add_smul]; module
      map_smul' := fun r p ↦ by
        simp only [ksMomentumDeriv_def, Prod.smul_fst, Prod.smul_snd, Quaternion.star_smul,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, real_inner_smul_right, RingHom.id_apply]
        have hlin : 2 * (r * ⟪v, p.1⟫) / Quaternion.normSq v =
            r * (2 * ⟪v, p.1⟫ / Quaternion.normSq v) := by ring
        rw [hlin, ← smul_add, Quaternion.vecPart_smul, smul_comm (2 * ksRadius α v)⁻¹ r, mul_smul,
          smul_sub] }

@[simp, grind =] theorem ksMomentumFDeriv_apply (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ)
    (p : ℍ × ℍ) : ksMomentumFDeriv α c v V p = ksMomentumDeriv α c v V p.1 p.2 := rfl

private lemma hasFDerivAt_inv_normSq_fst {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ (Quaternion.normSq p.1)⁻¹)
      ((-(Quaternion.normSq v ^ 2)⁻¹) •
        (((2 : ℝ) • innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ ℍ ℍ))) (v, V) := by
  have hns : Quaternion.normSq v ≠ 0 := Quaternion.normSq_ne_zero.mpr hv
  have hnq : HasFDerivAt Quaternion.normSq ((2 : ℝ) • innerSL ℝ v) v := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) v).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) v)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
      (Quaternion.inner_self w).symm)).congr_fderiv (ContinuousLinearMap.ext fun dv ↦ ?_)
    simp [real_inner_comm dv v, two_smul]
  have hcomp := ((hasStrictDerivAt_inv hns).hasDerivAt.hasFDerivAt.comp v hnq).comp (v, V)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V)))
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
    ContinuousLinearMap.coe_fst', innerSL_apply_apply, smul_eq_mul, neg_mul]; ring

/-- `ksMomentumFDeriv α c v V` is the true Fréchet derivative of `(v, V) ↦ ksMomentum α c v V` at
any `(v, V)` with `v ≠ 0`. -/
theorem hasFDerivAt_ksMomentum (α : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ ksMomentum α c p.1 p.2) (ksMomentumFDeriv α c v V) (v, V) := by
  have hscalar := (hasFDerivAt_inv_normSq_fst hv V).const_smul (α * (2 : ℝ)⁻¹)
  have hprod :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V))).mul'
      (hasFDerivAt_const (Quaternion.ofVec c) (v, V))).mul'
        (canonStarCLM.hasFDerivAt.comp (v, V)
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V))))
  have hsmul := hscalar.smul (canonVecPartCLM.hasFDerivAt.comp (v, V) hprod)
  have hrad_inv : ∀ w : ℍ, (2 * ksRadius α w)⁻¹ = α * (2 : ℝ)⁻¹ * (Quaternion.normSq w)⁻¹ := by
    intro w; rw [ksRadius_def, ← mul_div_assoc, inv_div, div_eq_mul_inv, mul_inv]; ring
  refine (hsmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ ?_)
  · dsimp; rw [ksMomentum_def, ksMomentumQuat_def, Quaternion.vecPart_smul, hrad_inv]
  · rcases p with ⟨dv, dV⟩
    rw [ksMomentumFDeriv_apply, ksMomentumDeriv_def, ksMomentum_def, ksMomentumQuat_def,
      Quaternion.vecPart_smul, hrad_inv v]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, Pi.smul_apply, Pi.mul_apply, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_zero, zero_add,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_mul, MulOpposite.unop_op, innerSL_apply_apply,
      canonStarCLM_apply, canonVecPartCLM_apply, smul_eq_mul, mul_assoc, smul_smul,
      sub_eq_add_neg, ← neg_smul]
    congr 1
    · rw [add_comm]
    · congr 1; simp only [div_eq_mul_inv]; ring

/-- Bundled continuous `ℝ`-linear Fréchet derivative of `(v, V) ↦ ksBilinear c v V` at `(v, V)`. -/
@[expose]
noncomputable def ksBilinearFDeriv (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    (ℍ × ℍ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ ksBilinear c p.1 V + ksBilinear c v p.2
      map_add' := fun p q ↦ by
        rw [Prod.fst_add, Prod.snd_add, ksBilinear_add_left, ksBilinear_add_right]; ring
      map_smul' := fun r p ↦ by
        rw [Prod.smul_fst, Prod.smul_snd, ksBilinear_smul_left, ksBilinear_smul_right]
        simp only [RingHom.id_apply, smul_eq_mul]; ring }

@[simp, grind =] theorem ksBilinearFDeriv_apply (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ)
    (p : ℍ × ℍ) : ksBilinearFDeriv c v V p = ksBilinear c p.1 V + ksBilinear c v p.2 := rfl

/-- `ksBilinearFDeriv c v V` is the true Fréchet derivative of `(v, V) ↦ ksBilinear c v V`. -/
theorem hasFDerivAt_ksBilinear (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    HasFDerivAt (fun p : ℍ × ℍ ↦ ksBilinear c p.1 p.2) (ksBilinearFDeriv c v V) (v, V) := by
  have hprod :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V))).mul'
      (hasFDerivAt_const (Quaternion.ofVec c) (v, V))).mul'
        (canonStarCLM.hasFDerivAt.comp (v, V)
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V))))
  have hre := canonReCLM.hasFDerivAt.comp (v, V) hprod
  refine (hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ ?_)
  · dsimp; exact (re_mul_ofVec_mul_star c p.1 p.2).symm
  · rcases p with ⟨dv, dV⟩
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, Pi.mul_apply,
      Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_zero,
      zero_add, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, canonStarCLM_apply,
      canonReCLM_apply, ksBilinearFDeriv_apply, smul_eq_mul, QuaternionAlgebra.re_add,
      re_mul_ofVec_mul_star]

private noncomputable def ksForwardDerivRightCLM (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (dv : ℍ) :
    ℍ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ksForwardDeriv α c w dv
      map_add' := fun w₁ w₂ ↦ by
        rw [ksForwardDeriv_def, ksForwardDeriv_def, ksForwardDeriv_def, star_add, mul_add,
          Quaternion.vecPart_add, smul_add]
      map_smul' := fun r w ↦ by
        rw [ksForwardDeriv_def, ksForwardDeriv_def, Quaternion.star_smul, mul_smul_comm,
          Quaternion.vecPart_smul, RingHom.id_apply, smul_comm] }

@[simp] private lemma ksForwardDerivRightCLM_apply (α : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (dv w : ℍ) : ksForwardDerivRightCLM α c dv w = ksForwardDeriv α c w dv := rfl

private lemma fderiv_one_form_at_constraint {α : ℝ} (hα : α ≠ 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) {V : ℍ}
    (hJ : ksBilinear c v V = 0) (dv₁ dV₁ dv₂ : ℍ) :
    ⟪ksMomentumDeriv α c v V dv₁ dV₁, ksForwardDeriv α c v dv₂⟫ +
        ⟪ksMomentum α c v V, ksForwardDeriv α c dv₁ dv₂⟫ =
      ⟪dV₁, dv₂⟫ -
        (Quaternion.normSq v)⁻¹ * (ksBilinear c dv₁ V + ksBilinear c v dV₁) *
          ksBilinear c v dv₂ := by
  have hL_fwd : HasFDerivAt (fun p : ℍ × ℍ ↦ ksForwardDeriv α c p.1 dv₂)
      ((ksForwardDerivRightCLM α c dv₂).comp (ContinuousLinearMap.fst ℝ ℍ ℍ)) (v, V) :=
    (ksForwardDerivRightCLM α c dv₂).hasFDerivAt.comp (v, V)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V)))
  have hLHS := (hasFDerivAt_ksMomentum α c hv V).inner ℝ hL_fwd
  have hR_main : HasFDerivAt (fun p : ℍ × ℍ ↦ ⟪p.2, dv₂⟫)
      ((innerSL ℝ dv₂).comp (ContinuousLinearMap.snd ℝ ℍ ℍ)) (v, V) := by
    have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V))).inner ℝ
      (hasFDerivAt_const dv₂ (v, V))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_); simp [real_inner_comm]
  have hJ2 : HasFDerivAt (fun p : ℍ × ℍ ↦ ksBilinear c p.1 dv₂)
      ((ksBilinearFDeriv c v dv₂).comp ((ContinuousLinearMap.fst ℝ ℍ ℍ).prod 0)) (v, V) := by
    have hcomp := (hasFDerivAt_ksBilinear c v dv₂).comp (v, V)
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℍ) (F := ℍ) (p := (v, V))).prodMk
        (hasFDerivAt_const dv₂ (v, V)))
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hRHS := hR_main.sub (((hasFDerivAt_inv_normSq_fst hv V).mul
    (hasFDerivAt_ksBilinear c v V)).mul hJ2)
  have hopen : IsOpen { p : ℍ × ℍ | p.1 ≠ 0 } := isOpen_compl_singleton.preimage continuous_fst
  have hev :
      ((fun p : ℍ × ℍ ↦ ⟪p.2, dv₂⟫) -
          ((fun p : ℍ × ℍ ↦ (Quaternion.normSq p.1)⁻¹) * fun p : ℍ × ℍ ↦ ksBilinear c p.1 p.2) *
            fun p : ℍ × ℍ ↦ ksBilinear c p.1 dv₂) =ᶠ[nhds (v, V)]
        fun p : ℍ × ℍ ↦ ⟪ksMomentum α c p.1 p.2, ksForwardDeriv α c p.1 dv₂⟫ :=
    Filter.eventually_of_mem (hopen.mem_nhds hv) fun p hp ↦
      (inner_ksMomentum_ksForwardDeriv hα hc hp p.2 dv₂).symm
  have huniq := ContinuousLinearMap.ext_iff.mp ((hLHS.congr_of_eventuallyEq hev).unique hRHS)
    (dv₁, dV₁)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, sub_apply, add_apply,
    smul_apply, zero_apply, Pi.mul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', fderivInnerCLM_apply, ksMomentumFDeriv_apply,
    ksBilinearFDeriv_apply, ksForwardDerivRightCLM_apply, innerSL_apply_apply, hJ,
    ksBilinear_zero_right, add_zero, smul_eq_mul, mul_zero, zero_mul] at huniq
  rw [real_inner_comm dV₁ dv₂] at huniq
  linarith

/-- Exact pullback formula for `TauCeti.stdSymplecticForm` at any point `(v, V)` on the KS
constraint manifold `ksBilinear c v V = 0` (`α ≠ 0`, `‖c‖ = 1`, `v ≠ 0`). -/
theorem stdSymplecticForm_ksMapDeriv_eq {α : ℝ} (hα : α ≠ 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) {V : ℍ}
    (hJ : ksBilinear c v V = 0) (dv₁ dV₁ dv₂ dV₂ : ℍ) :
    TauCeti.stdSymplecticForm
        (ksForwardDeriv α c v dv₁, ksMomentumDeriv α c v V dv₁ dV₁)
        (ksForwardDeriv α c v dv₂, ksMomentumDeriv α c v V dv₂ dV₂) =
      TauCeti.stdSymplecticForm (dv₁, dV₁) (dv₂, dV₂) +
        (Quaternion.normSq v)⁻¹ *
          ((ksBilinear c dv₁ V + ksBilinear c v dV₁) * ksBilinear c v dv₂ -
            (ksBilinear c dv₂ V + ksBilinear c v dV₂) * ksBilinear c v dv₁) := by
  have h12 := fderiv_one_form_at_constraint hα hc hv hJ dv₁ dV₁ dv₂
  have h21 := fderiv_one_form_at_constraint hα hc hv hJ dv₂ dV₂ dv₁
  have hsymm : ksForwardDeriv α c dv₁ dv₂ = ksForwardDeriv α c dv₂ dv₁ := by
    rw [ksForwardDeriv_def, ksForwardDeriv_def, vecPart_mul_ofVec_mul_star_comm]
  rw [hsymm] at h12
  rw [real_inner_comm (ksForwardDeriv α c v dv₁), real_inner_comm dv₁ dV₂] at h21
  rw [TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply]
  dsimp only; linarith

/-- Symplectic pullback theorem for the generalized Kustaanheimo–Stiefel canonical extension: at
any `(v, V)` with `α ≠ 0`, `‖c‖ = 1`, `v ≠ 0`, and `ksBilinear c v V = 0`, the linearized KS
phase-space map preserves `TauCeti.stdSymplecticForm` on all pairs of tangent vectors `(dv₁, dV₁)`
and `(dv₂, dV₂)` tangent to the constraint submanifold `ksBilinear c v V = 0`. -/
theorem stdSymplecticForm_ksMapDeriv_of_ksBilinear_eq_zero {α : ℝ} (hα : α ≠ 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) {V : ℍ}
    (hJ : ksBilinear c v V = 0) {dv₁ dV₁ dv₂ dV₂ : ℍ}
    (ht₁ : ksBilinear c dv₁ V + ksBilinear c v dV₁ = 0)
    (ht₂ : ksBilinear c dv₂ V + ksBilinear c v dV₂ = 0) :
    TauCeti.stdSymplecticForm
        (ksForwardDeriv α c v dv₁, ksMomentumDeriv α c v V dv₁ dV₁)
        (ksForwardDeriv α c v dv₂, ksMomentumDeriv α c v V dv₂ dV₂) =
      TauCeti.stdSymplecticForm (dv₁, dV₁) (dv₂, dV₂) := by
  rw [stdSymplecticForm_ksMapDeriv_eq hα hc hv hJ, ht₁, ht₂, zero_mul, zero_mul, sub_self,
    mul_zero, add_zero]

end SymplecticPullback

/-! ### 5. Phase-Space Fiber Invariance, SKS Momenta, and Antipodal Erratum -/

section FiberAndSKSMomenta

private lemma mkVec_smul_c_comm_star_ofVec (a b : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.mkVec a (b • c) * star (Quaternion.ofVec c) =
      star (Quaternion.ofVec c) * Quaternion.mkVec a (b • c) := by
  rw [Quaternion.star_ofVec, ← canon_ofVec_neg, Quaternion.ofVec_def,
    Quaternion.mkVec_mul_mkVec, Quaternion.mkVec_mul_mkVec, mul_zero, zero_mul, zero_smul,
    zero_add, add_zero, real_inner_comm (b • c) (-c), canon_cross_smul_left,
    canon_cross_smul_right, canon_cross_neg_right, ← neg_one_smul ℝ c, canon_cross_smul_left]
  have hself : WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp c) = 0 := by
    rw [cross_self, WithLp.toLp_zero]
  rw [hself, neg_zero, smul_zero, smul_zero, smul_zero]

/-- Covariance of `ksMomentumInv` along the KS fiber. -/
theorem ksMomentumInv_mul_ksFiberQuat (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ)
    (X : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    ksMomentumInv α c (v * ksFiberQuat c φ) X = ksMomentumInv α c v X * ksFiberQuat c φ := by
  rw [ksMomentumInv_def, ksMomentumInv_def, ksMomentumInvQuat_def, ksMomentumInvQuat_def,
    ksFiberQuat_eq_mkVec, Algebra.smul_mul_assoc]; congr 1
  calc Quaternion.ofVec X * (v * Quaternion.mkVec (Real.cos φ) (Real.sin φ • c)) *
        star (Quaternion.ofVec c)
      = Quaternion.ofVec X * v *
          (Quaternion.mkVec (Real.cos φ) (Real.sin φ • c) * star (Quaternion.ofVec c)) := by
        simp only [mul_assoc]
    _ = Quaternion.ofVec X * v * star (Quaternion.ofVec c) *
          Quaternion.mkVec (Real.cos φ) (Real.sin φ • c) := by
        rw [mkVec_smul_c_comm_star_ofVec]; simp only [mul_assoc]

/-- Phase-space fiber invariance of `ksMomentumQuat` when `‖c‖ = 1`. -/
theorem ksMomentumQuat_mul_ksFiberQuat {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (α : ℝ) (v V : ℍ) (φ : ℝ) :
    ksMomentumQuat α c (v * ksFiberQuat c φ) (V * ksFiberQuat c φ) = ksMomentumQuat α c v V := by
  have hconj : ksFiberQuat c φ * Quaternion.ofVec c * star (ksFiberQuat c φ) =
      Quaternion.ofVec c := by simpa using mul_ksFiberQuat_conj_ofVec hc 1 φ
  rw [ksMomentumQuat_def, ksMomentumQuat_def, ksRadius_mul_ksFiberQuat hc, star_mul]; congr 1
  calc V * ksFiberQuat c φ * Quaternion.ofVec c * (star (ksFiberQuat c φ) * star v)
      = V * (ksFiberQuat c φ * Quaternion.ofVec c * star (ksFiberQuat c φ)) * star v := by
        simp only [mul_assoc]
    _ = V * Quaternion.ofVec c * star v := by rw [hconj]

/-- Phase-space fiber invariance of `ksMomentum` when `‖c‖ = 1`. -/
theorem ksMomentum_mul_ksFiberQuat {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (α : ℝ) (v V : ℍ) (φ : ℝ) :
    ksMomentum α c (v * ksFiberQuat c φ) (V * ksFiberQuat c φ) = ksMomentum α c v V := by
  rw [ksMomentum_def, ksMomentumQuat_mul_ksFiberQuat hc, ksMomentum_def]

/-- Phase-space fiber invariance of `ksBilinear` when `‖c‖ = 1`. -/
theorem ksBilinear_mul_ksFiberQuat {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (v V : ℍ) (φ : ℝ) :
    ksBilinear c (v * ksFiberQuat c φ) (V * ksFiberQuat c φ) = ksBilinear c v V := by
  have hconj : ksFiberQuat c φ * Quaternion.ofVec c * star (ksFiberQuat c φ) =
      Quaternion.ofVec c := by simpa using mul_ksFiberQuat_conj_ofVec hc 1 φ
  rw [← re_mul_ofVec_mul_star, ← re_mul_ofVec_mul_star, star_mul]; congr 1
  calc V * ksFiberQuat c φ * Quaternion.ofVec c * (star (ksFiberQuat c φ) * star v)
      = V * (ksFiberQuat c φ * Quaternion.ofVec c * star (ksFiberQuat c φ)) * star v := by
        simp only [mul_assoc]
    _ = V * Quaternion.ofVec c * star v := by rw [hconj]

/-- For a pure-vector KS coordinate (`v.re = 0`), the scalar momentum simplifies to
`-2 * ⟪(v.vecPart × X), c⟫ / α`. -/
theorem re_ksMomentumInv_of_re_eq_zero (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) {v : ℍ}
    (hv : v.re = 0) (X : EuclideanSpace ℝ (Fin 3)) :
    (ksMomentumInv α c v X).re =
      -2 * ⟪WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp X), c⟫ / α := by
  rw [re_ksMomentumInv, hv, zero_smul, zero_add, canon_inner_cross_cycle v.vecPart c X,
    canon_cross_anticomm c X, inner_neg_left, ← canon_inner_cross_cycle v.vecPart X c]; ring

private lemma two_div_mul_sqrt_sks {α : ℝ} (hα : 0 < α) (c x : EuclideanSpace ℝ (Fin 3)) :
    (2 / α) * Real.sqrt (α / (2 * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫))) =
      Real.sqrt (2 / (α * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫))) := by
  set E : ℝ := ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫)
  rw [show 2 * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫) = 2 * E by ring,
    show α * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫) = α * E by ring]
  by_cases hE : 0 < E
  · have hpos : 0 ≤ (2 / α) * Real.sqrt (α / (2 * E)) := by positivity
    rw [← Real.sqrt_sq hpos]; congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hα.ne', hE.ne']
  · have hE_le : E ≤ 0 := le_of_not_gt hE
    have h1 : α / (2 * E) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hα.le (by linarith)
    have h2 : 2 / (α * E) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos hα.le hE_le)
    rw [Real.sqrt_eq_zero_of_nonpos h1, Real.sqrt_eq_zero_of_nonpos h2, mul_zero]

/-- Scalar part `V₀ₛ` of the SKS momentum (`+` branch of `sksVec`, `0 < α`), proportional to the
projection of the Cartesian angular momentum `x × X` onto `c`. -/
theorem re_ksMomentumInv_ofVec_sksVec {α : ℝ} (hα : 0 < α)
    (c x X : EuclideanSpace ℝ (Fin 3)) :
    (ksMomentumInv α c (Quaternion.ofVec (sksVec α c x)) X).re =
      -Real.sqrt (2 / (α * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫))) *
        ⟪WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp X), c⟫ := by
  have hc_orth : ⟪WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp X), c⟫ = 0 := by
    rw [canon_inner_cross_cycle c X c, canon_inner_cross_cycle X c c, cross_self,
      WithLp.toLp_zero, inner_zero_left]
  rw [re_ksMomentumInv_of_re_eq_zero α c (Quaternion.re_ofVec _) X, Quaternion.vecPart_ofVec,
    sksVec_def, canon_cross_smul_left, canon_cross_add_left, canon_cross_smul_left,
    real_inner_smul_left, inner_add_left, real_inner_smul_left, hc_orth, mul_zero, add_zero]
  calc -2 * (Real.sqrt (α / (2 * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫))) *
          ⟪WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp X), c⟫) / α
      = -((2 / α) * Real.sqrt (α / (2 * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫)))) *
          ⟪WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp X), c⟫ := by ring
    _ = -Real.sqrt (2 / (α * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫))) *
          ⟪WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp X), c⟫ := by
        rw [two_div_mul_sqrt_sks hα c x]

/-- Vector part `Vₛ` of the SKS momentum (`+` branch of `sksVec`, `0 < α`, `‖c‖ = 1`). -/
theorem vecPart_ksMomentumInv_ofVec_sksVec {α : ℝ} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) (x X : EuclideanSpace ℝ (Fin 3)) :
    (ksMomentumInv α c (Quaternion.ofVec (sksVec α c x)) X).vecPart =
      Real.sqrt (2 / (α * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫))) •
        (‖x‖ • X + ⟪x, X⟫ • c +
          WithLp.toLp 2
            (WithLp.ofLp (WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp X)) ⨯₃ WithLp.ofLp c)) := by
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  set s := Real.sqrt (α / (2 * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫)))
  have hfactor :
      ⟪c, s • (x + ‖x‖ • c)⟫ • X + ⟪s • (x + ‖x‖ • c), X⟫ • c - ⟪c, X⟫ • (s • (x + ‖x‖ • c)) =
        s • (⟪c, x + ‖x‖ • c⟫ • X + ⟪x + ‖x‖ • c, X⟫ • c - ⟪c, X⟫ • (x + ‖x‖ • c)) := by
    rw [real_inner_smul_right, real_inner_smul_left]; module
  rw [vecPart_ksMomentumInv, Quaternion.re_ofVec, Quaternion.vecPart_ofVec, zero_smul, add_zero,
    sksVec_def, hfactor, smul_smul, two_div_mul_sqrt_sks hα c x]; congr 1
  rw [WithLp.ofLp_toLp, canon_cross_cross_left, inner_add_right, real_inner_smul_right, hcc,
    mul_one, inner_add_left, real_inner_smul_left, real_inner_comm x c, real_inner_comm X c]
  module

/-- Repaired antipodal scalar momentum formula (correcting line 639 of `arXiv:1701.02147v1`): at
`ksInvAntipodal α ‖x‖ n`, for `0 < α`, `(ksMomentumInv α c (ksInvAntipodal α ‖x‖ n) X).re =
2 * √(‖x‖ / α) * ⟪n × c, X⟫`. -/
theorem re_ksMomentumInv_ksInvAntipodal {α : ℝ} (hα : 0 < α)
    (c x n X : EuclideanSpace ℝ (Fin 3)) :
    (ksMomentumInv α c (ksInvAntipodal α ‖x‖ n) X).re =
      2 * Real.sqrt (‖x‖ / α) *
        ⟪WithLp.toLp 2 (WithLp.ofLp n ⨯₃ WithLp.ofLp c), X⟫ := by
  have hrad : (Real.sqrt (α * ‖x‖)) / α = Real.sqrt (‖x‖ / α) := by
    have hpos : 0 ≤ Real.sqrt (α * ‖x‖) / α := by positivity
    rw [← Real.sqrt_sq hpos]; congr 1
    rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hα.ne']
  rw [re_ksMomentumInv, re_ksInvAntipodal, vecPart_ksInvAntipodal, zero_smul, zero_add,
    canon_cross_smul_left, real_inner_smul_left]
  calc 2 * (Real.sqrt (α * ‖x‖) * ⟪WithLp.toLp 2 (WithLp.ofLp n ⨯₃ WithLp.ofLp c), X⟫) / α
      = 2 * (Real.sqrt (α * ‖x‖) / α) *
          ⟪WithLp.toLp 2 (WithLp.ofLp n ⨯₃ WithLp.ofLp c), X⟫ := by ring
    _ = 2 * Real.sqrt (‖x‖ / α) *
          ⟪WithLp.toLp 2 (WithLp.ofLp n ⨯₃ WithLp.ofLp c), X⟫ := by rw [hrad]

/-- Vanishing characterization of the antipodal scalar momentum (`0 < α`, `x ≠ 0`). -/
theorem re_ksMomentumInv_ksInvAntipodal_eq_zero_iff {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (c n X : EuclideanSpace ℝ (Fin 3)) :
    (ksMomentumInv α c (ksInvAntipodal α ‖x‖ n) X).re = 0 ↔
      ⟪WithLp.toLp 2 (WithLp.ofLp n ⨯₃ WithLp.ofLp c), X⟫ = 0 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfac : 2 * Real.sqrt (‖x‖ / α) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (div_pos hr hα)).ne'
  rw [re_ksMomentumInv_ksInvAntipodal hα, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hfac, fun h ↦ Or.inr h⟩

/-- Counterexample to line 639 (`V₀ₛ = 0` at `x̂ = -c`): for `α = 1`, `c = e₃`, `x = -e₃`,
`n = e₁`, and `X = e₂`, all standing and antipodal hypotheses hold, yet
`(ksMomentumInv 1 c (ksInvAntipodal 1 ‖x‖ n) X).re = -2 ≠ 0`. -/
theorem re_ksMomentumInv_ksInvAntipodal_ne_zero_counterexample :
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -1]
    let n : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    ‖c‖ = 1 ∧ x ≠ 0 ∧ ⟪c, ‖x‖⁻¹ • x⟫ = -1 ∧ ‖n‖ = 1 ∧ ⟪n, x⟫ = 0 ∧
      ksForward 1 c (ksInvAntipodal 1 ‖x‖ n) = x ∧
      (ksMomentumInv 1 c (ksInvAntipodal 1 ‖x‖ n) X).re = -2 ∧
      (ksMomentumInv 1 c (ksInvAntipodal 1 ‖x‖ n) X).re ≠ 0 := by
  intro c x n X
  have hc : ‖c‖ = 1 := canon_norm_unit_mk (by norm_num)
  have hn : ‖n‖ = 1 := canon_norm_unit_mk (by norm_num)
  have hnorm_x : ‖x‖ = 1 := canon_norm_unit_mk (by norm_num)
  have hx : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_x; norm_num at hnorm_x
  have hcx : ⟪c, ‖x‖⁻¹ • x⟫ = -1 := by
    rw [hnorm_x, inv_one, one_smul, canon_inner_fin3]; norm_num [c, x]
  have hnx : ⟪n, x⟫ = 0 := by rw [canon_inner_fin3]; norm_num [n, x]
  have hfw : ksForward 1 c (ksInvAntipodal 1 ‖x‖ n) = x :=
    ksForward_ksInvAntipodal zero_lt_one hc hx hcx hn hnx
  have hval : (ksMomentumInv 1 c (ksInvAntipodal 1 ‖x‖ n) X).re = -2 := by
    rw [re_ksMomentumInv_ksInvAntipodal zero_lt_one, hnorm_x, div_one, Real.sqrt_one, mul_one,
      canon_inner_fin3]
    simp [n, c, X, cross_apply]
  refine ⟨hc, hx, hcx, hn, hnx, hfw, hval, ?_⟩; rw [hval]; norm_num

private lemma sksGaugeQuat_comm_star_ofVec (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    sksGaugeQuat c v * star (Quaternion.ofVec c) =
      star (Quaternion.ofVec c) * sksGaugeQuat c v := by
  rw [sksGaugeQuat_def, Algebra.smul_mul_assoc, mul_smul_comm, mkVec_smul_c_comm_star_ofVec]

/-- Conjugation invariance of the SKS gauge quaternion along `c` (`‖c‖ = 1`). -/
theorem ofVec_mul_sksGaugeQuat_mul_star {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) (v : ℍ) :
    Quaternion.ofVec c * sksGaugeQuat c v * star (Quaternion.ofVec c) = sksGaugeQuat c v := by
  have hc_mul : Quaternion.ofVec c * star (Quaternion.ofVec c) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_ofVec, hc, one_pow, Quaternion.coe_one]
  rw [mul_assoc, sksGaugeQuat_comm_star_ofVec, ← mul_assoc, hc_mul, one_mul]

/-- Intermediate conjugated SKS momentum reduction identity (`‖c‖ = 1`). -/
theorem ksMomentumInv_mul_ofVec_mul_sksGaugeQuat_mul_star {c : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) (α : ℝ) (v : ℍ) (X : EuclideanSpace ℝ (Fin 3)) :
    ksMomentumInv α c v X * Quaternion.ofVec c * sksGaugeQuat c v * star (Quaternion.ofVec c) =
      ksMomentumInv α c (v * sksGaugeQuat c v) X := by
  have hc_mul : star (Quaternion.ofVec c) * Quaternion.ofVec c = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_ofVec, hc, one_pow, Quaternion.coe_one]
  rw [ksMomentumInv_def, ksMomentumInv_def, ksMomentumInvQuat_def, ksMomentumInvQuat_def,
    Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]; congr 1
  calc Quaternion.ofVec X * v * star (Quaternion.ofVec c) * Quaternion.ofVec c *
        sksGaugeQuat c v * star (Quaternion.ofVec c)
      = Quaternion.ofVec X * v * (star (Quaternion.ofVec c) * Quaternion.ofVec c) *
          sksGaugeQuat c v * star (Quaternion.ofVec c) := by simp only [mul_assoc]
    _ = Quaternion.ofVec X * (v * sksGaugeQuat c v) * star (Quaternion.ofVec c) := by
        rw [hc_mul, mul_one, mul_assoc (Quaternion.ofVec X) v]

/-- SKS momentum gauge reduction (`+` branch). -/
theorem ksMomentumInv_mul_sksGaugeQuat (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    ksMomentumInv α c (v * sksGaugeQuat c v) X = ksMomentumInv α c v X * sksGaugeQuat c v := by
  rw [ksMomentumInv_def, ksMomentumInv_def, ksMomentumInvQuat_def, ksMomentumInvQuat_def,
    Algebra.smul_mul_assoc]; congr 1
  calc Quaternion.ofVec X * (v * sksGaugeQuat c v) * star (Quaternion.ofVec c)
      = Quaternion.ofVec X * v * (sksGaugeQuat c v * star (Quaternion.ofVec c)) := by
        simp only [mul_assoc]
    _ = Quaternion.ofVec X * v * star (Quaternion.ofVec c) * sksGaugeQuat c v := by
        rw [sksGaugeQuat_comm_star_ofVec]; simp only [mul_assoc]

/-- SKS momentum gauge reduction (`-` branch). -/
theorem ksMomentumInv_neg_mul_sksGaugeQuat (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    ksMomentumInv α c (-(v * sksGaugeQuat c v)) X =
      -(ksMomentumInv α c v X * sksGaugeQuat c v) := by
  rw [ksMomentumInv_neg_left, ksMomentumInv_mul_sksGaugeQuat]

/-- Direct SKS coordinate-free momentum reduction (`0 < α`, `‖c‖ = 1`, `v.re ≠ 0`). -/
theorem ksMomentumInv_ofVec_sksVec_eq_mul_sksGaugeQuat {α : ℝ} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v.re ≠ 0)
    (X : EuclideanSpace ℝ (Fin 3)) :
    ksMomentumInv α c (Quaternion.ofVec (sksVec α c (ksForward α c v))) X =
      ksMomentumInv α c v X * sksGaugeQuat c v := by
  rw [ofVec_sksVec_ksForward_eq_mul_sksGaugeQuat hα hc hv, ksMomentumInv_mul_sksGaugeQuat]

/-- Coordinate-free reduction of a constrained KS momentum `V` (`ksBilinear c v V = 0`, `0 < α`,
`‖c‖ = 1`, `v.re ≠ 0`) to its SKS representative `V * sksGaugeQuat c v`. -/
theorem ksMomentumInv_ofVec_sksVec_ksMomentum {α : ℝ} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v V : ℍ} (hv : v.re ≠ 0)
    (hJ : ksBilinear c v V = 0) :
    ksMomentumInv α c (Quaternion.ofVec (sksVec α c (ksForward α c v))) (ksMomentum α c v V) =
      V * sksGaugeQuat c v := by
  have hv0 : v ≠ 0 := fun h0 ↦ hv (by rw [h0, Quaternion.re_zero])
  rw [ksMomentumInv_ofVec_sksVec_eq_mul_sksGaugeQuat hα hc hv,
    ksMomentumInv_ksMomentum hα.ne' hc hv0 hJ]

end FiberAndSKSMomenta

/-! ### 6. Non-Axis Concrete Canonical Benchmark Witness -/

section BenchmarkWitness

/-- Concrete non-axis canonical benchmark witness on `c = (3 / 5, 0, 4 / 5)`, `v = ⟨1, 2, -1, 3⟩`,
`X = (1, -2, 3)`, and `α = 1`. -/
theorem ksCanonical_benchmark_witness :
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 5, 0, 4 / 5]
    let v : ℍ := ⟨1, 2, -1, 3⟩
    let X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -2, 3]
    let V : ℍ := ⟨36 / 5, 14, -52 / 5, 22⟩
    ‖c‖ = 1 ∧
      ksMomentumInv 1 c v X = V ∧
      ksBilinearVec v V = WithLp.toLp 2 ![48 / 5, 6 / 5, -36 / 5] ∧
      ksBilinear c v V = 0 ∧
      ksMomentum 1 c v V = X ∧
      (ksMomentumQuat 1 c v V).re = 0 ∧
      ksMomentum 1 c (v * ksFiberQuat c (Real.pi / 3)) (V * ksFiberQuat c (Real.pi / 3)) = X ∧
      ksMomentumInv 1 c (Quaternion.ofVec (sksVec 1 c (ksForward 1 c v))) X =
        V * sksGaugeQuat c v := by
  intro c v X V
  have hc : ‖c‖ = 1 := canon_norm_unit_mk (by norm_num)
  have hv : v ≠ 0 := fun h ↦ by have hre := congrArg QuaternionAlgebra.re h; norm_num [v] at hre
  have hv_re : v.re ≠ 0 := by norm_num [v]
  have hV : ksMomentumInv 1 c v X = V := by
    rw [ksMomentumInv_def, ksMomentumInvQuat_def, Quaternion.ofVec_def, Quaternion.ofVec_def,
      Quaternion.mkVec_def, Quaternion.mkVec_def]
    ext <;> simp [c, v, X, V] <;> norm_num
  have hJvec : ksBilinearVec v V = WithLp.toLp 2 ![48 / 5, 6 / 5, -36 / 5] := by
    rw [ksBilinearVec_eq]
    ext i; fin_cases i <;> simp [v, V, Quaternion.vecPart_def, cross_apply] <;> norm_num
  have hJ : ksBilinear c v V = 0 := by rw [← hV]; exact ksBilinear_ksMomentumInv 1 c v X
  have hMom : ksMomentum 1 c v V = X := by
    rw [← hV]; exact ksMomentum_ksMomentumInv one_ne_zero hc hv X
  have hRe : (ksMomentumQuat 1 c v V).re = 0 := by rw [re_ksMomentumQuat, hJ, zero_div]
  refine ⟨hc, hV, hJvec, hJ, hMom, hRe, ?_, ?_⟩
  · rw [ksMomentum_mul_ksFiberQuat hc, hMom]
  · rw [ksMomentumInv_ofVec_sksVec_eq_mul_sksGaugeQuat zero_lt_one hc hv_re, hV]

end BenchmarkWitness

end Papers.arxiv_1701_02147
