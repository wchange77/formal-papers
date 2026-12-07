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

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import PaperLib.Algebra.Quaternion.SpatialRotation

/-!
# Generalized Kustaanheimo–Stiefel Point Transformation

Formalization of Section 3.1 (*Point transformation*, Section 3) of Breiter and Langner
(2017), *Kustaanheimo–Stiefel transformation with an arbitrary defining vector*
(`main.tex`, lines 422–562).

Working on the canonical carriers `ℍ` (`Quaternion ℝ`) and `EuclideanSpace ℝ (Fin 3)` with scale
parameter `α > 0` and unit defining vector `c` (`‖c‖ = 1`), we formalize:

1. **Generalized KS point transformation**: quaternionic and Euclidean forward maps
   `ksForwardQuat` and `ksForward`, independence of the vector part from the scalar component `c₀`
   of the defining quaternion, and equivalence between the conjugation, `rotMatrix`, vector, and
   iterated commutator (`wedge`) formulations.
2. **Fibration property**: fiber rotations `ksFiberQuat`, explicit scalar–vector product expansion,
   fibration invariance `ksForward α c (v * ksFiberQuat c φ) = ksForward α c v`, and the converse
   fiber characterization for `v ≠ 0`.
3. **Norm, rotation, and $\mathrm{SO}(3)$ interpretation**: radial norm identity
   `‖ksForward α c v‖ = ksRadius α v`, unit-quaternion normalization `‖v‖⁻¹ • v` inside
   $\mathrm{SO}(3)$, and the half-angle `Quaternion.arcQuat` axis–angle characterization.
4. **Inversion rules and SKS reduction**: primary inversion `ksInv`, antipodal inversion
   `ksInvAntipodal`, pure-vector SKS inversion `sksVec` (together with `ksInv α c x * ofVec c`),
   and the SKS gauge quaternion `sksGaugeQuat` reducing any quaternion with `v.re ≠ 0` to `sksVec`.
5. **Nontrivial benchmark witnesses**: explicit checks on a non-axis unit defining vector
   `(3 / 5, 0, 4 / 5)` for both the regular and antipodal regimes.

## Main declarations

* `Papers.arxiv_1701_02147.ksForwardQuat`, `Papers.arxiv_1701_02147.ksForward`: generalized KS
  transformation in `ℍ` and `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_1701_02147.re_mul_mkVec_mul_star`,
  `Papers.arxiv_1701_02147.vecPart_mul_mkVec_mul_star`:
  scalar component and vector-part independence of the defining quaternion's scalar part `c₀`.
* `Papers.arxiv_1701_02147.smul_ofLp_ksForward_eq_rotMatrix_mulVec`,
  `Papers.arxiv_1701_02147.rotateVec_eq_vector`, `Papers.arxiv_1701_02147.smul_ksForward_eq_vector`,
  `Papers.arxiv_1701_02147.smul_ksForward_eq_wedge`: matrix, vector, and commutator forms of
  `ksForward`.
* `Papers.arxiv_1701_02147.ksFiberQuat`, `Papers.arxiv_1701_02147.mul_ksFiberQuat_eq_mkVec`,
  `Papers.arxiv_1701_02147.ksForward_mul_ksFiberQuat`,
  `Papers.arxiv_1701_02147.exists_eq_mul_ksFiberQuat_of_ksForward_eq`: KS fiber rotation, product
  expansion, fibration invariance, and converse fiber characterization.
* `Papers.arxiv_1701_02147.ksRadius`, `Papers.arxiv_1701_02147.norm_ksForward`,
  `Papers.arxiv_1701_02147.rotMatrix_inv_norm_smul_mem_SO3`,
  `Papers.arxiv_1701_02147.inv_normSq_smul_smul_ofLp_ksForward`,
  `Papers.arxiv_1701_02147.inv_norm_smul_ksForward`: radius identity and $\mathrm{SO}(3)$ rotation
  factorization.
* `Papers.arxiv_1701_02147.re_arcQuat_of_norm_eq_one`,
  `Papers.arxiv_1701_02147.vecPart_arcQuat_of_norm_eq_one`,
  `Papers.arxiv_1701_02147.cos_half_angle_eq_re_arcQuat`: half-angle axis–angle `arcQuat`
  identities.
* `Papers.arxiv_1701_02147.ksInv`, `Papers.arxiv_1701_02147.ksForward_ksInv`,
  `Papers.arxiv_1701_02147.ksInvAntipodal`, `Papers.arxiv_1701_02147.ksForward_ksInvAntipodal`,
  `Papers.arxiv_1701_02147.sksVec`, `Papers.arxiv_1701_02147.ofVec_sksVec_eq_ksInv_mul_ofVec`,
  `Papers.arxiv_1701_02147.ksForward_ofVec_sksVec`,
  `Papers.arxiv_1701_02147.ksForward_neg_ofVec_sksVec`:
  primary, antipodal, and SKS pure-vector inversion formulas.
* `Papers.arxiv_1701_02147.sksGaugeQuat`, `Papers.arxiv_1701_02147.normSq_sksGaugeQuat`,
  `Papers.arxiv_1701_02147.re_mul_sksGaugeQuat`,
  `Papers.arxiv_1701_02147.ksForward_mul_sksGaugeQuat`,
  `Papers.arxiv_1701_02147.ksRadius_add_inner_ksForward`,
  `Papers.arxiv_1701_02147.vecPart_mul_sksGaugeQuat_eq_sksVec`,
  `Papers.arxiv_1701_02147.ofVec_sksVec_ksForward_eq_mul_sksGaugeQuat`: SKS gauge reduction for
  `v.re ≠ 0`.
* `Papers.arxiv_1701_02147.ksForward_benchmark_witness`,
  `Papers.arxiv_1701_02147.ksInvAntipodal_benchmark_witness`: non-axis concrete benchmark checks.

## Source correspondence

* `main.tex` (Section 3, Section 3.1, lines 422–562):
  - Eq. (31) & lines 439–443: `Papers.arxiv_1701_02147.ksForwardQuat`,
    `Papers.arxiv_1701_02147.smul_ksForwardQuat`, `Papers.arxiv_1701_02147.re_mul_mkVec_mul_star`,
    `Papers.arxiv_1701_02147.vecPart_mul_mkVec_mul_star`, `Papers.arxiv_1701_02147.ksForward`.
  - Eq. (32): `Papers.arxiv_1701_02147.ksForward_eq_toLp_rotMatrix_mulVec`,
    `Papers.arxiv_1701_02147.smul_ofLp_ksForward_eq_rotMatrix_mulVec`.
  - Eq. (33): `Papers.arxiv_1701_02147.rotateVec_eq_vector`,
    `Papers.arxiv_1701_02147.smul_ksForward_eq_vector`.
  - Eq. (34): `Papers.arxiv_1701_02147.smul_ksForward_eq_wedge`.
  - Eq. (35), (Eq. (36)): `Papers.arxiv_1701_02147.ksFiberQuat`,
    `Papers.arxiv_1701_02147.mul_ksFiberQuat_eq_mkVec`,
    `Papers.arxiv_1701_02147.mul_ksFiberQuat_conj_ofVec`,
    `Papers.arxiv_1701_02147.ksForward_mul_ksFiberQuat`,
    `Papers.arxiv_1701_02147.exists_eq_mul_ksFiberQuat_of_ksForward_eq`.
  - Eq. (37), (Eq. (38)), (Eq. (39)): `Papers.arxiv_1701_02147.ksRadius`,
    `Papers.arxiv_1701_02147.norm_ksForward`,
    `Papers.arxiv_1701_02147.rotMatrix_inv_norm_smul_mem_SO3`,
    `Papers.arxiv_1701_02147.inv_normSq_smul_smul_ofLp_ksForward`,
    `Papers.arxiv_1701_02147.inv_norm_smul_ksForward`,
    `Papers.arxiv_1701_02147.inv_norm_smul_ofLp_ksForward`.
  - Eq. (40), (Eq. (41)): `Papers.arxiv_1701_02147.re_arcQuat_of_norm_eq_one`,
    `Papers.arxiv_1701_02147.vecPart_arcQuat_of_norm_eq_one`,
    `Papers.arxiv_1701_02147.rotateVec_arcQuat_unit`,
    `Papers.arxiv_1701_02147.cos_half_angle_eq_re_arcQuat`.
  - Eq. (42): `Papers.arxiv_1701_02147.ksInv`,
    `Papers.arxiv_1701_02147.ksInv_eq_sqrt_smul_arcQuat`, `Papers.arxiv_1701_02147.ksForward_ksInv`.
  - Eq. (43): `Papers.arxiv_1701_02147.ksInvAntipodal`,
    `Papers.arxiv_1701_02147.ksForward_ksInvAntipodal`.
  - Line 537 & Eq. (44): `Papers.arxiv_1701_02147.sksVec`,
    `Papers.arxiv_1701_02147.sksVec_eq_simplified`,
    `Papers.arxiv_1701_02147.ofVec_sksVec_eq_ksInv_mul_ofVec`,
    `Papers.arxiv_1701_02147.ksForward_ofVec_sksVec`,
    `Papers.arxiv_1701_02147.ksForward_neg_ofVec_sksVec`.
  - Eq. (45), (Eq. (46)): `Papers.arxiv_1701_02147.sksGaugeQuat`,
    `Papers.arxiv_1701_02147.normSq_sksGaugeQuat`, `Papers.arxiv_1701_02147.re_mul_sksGaugeQuat`,
    `Papers.arxiv_1701_02147.ksForward_mul_sksGaugeQuat`,
    `Papers.arxiv_1701_02147.ksRadius_add_inner_ksForward`,
    `Papers.arxiv_1701_02147.neg_one_lt_inner_unit_ksForward_of_re_ne_zero`,
    `Papers.arxiv_1701_02147.vecPart_mul_sksGaugeQuat_eq_sksVec`,
    `Papers.arxiv_1701_02147.ofVec_sksVec_ksForward_eq_mul_sksGaugeQuat`.

-/

public section

open scoped Matrix Quaternion RealInnerProductSpace

namespace Papers.arxiv_1701_02147

/-! ### Internal Euclidean and Quaternion Algebra Helpers -/

private lemma inner_euclidean_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private lemma norm_sq_euclidean_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclidean_fin3]
  ring

private lemma dotProduct_ofLp (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp u ⬝ᵥ WithLp.ofLp v = ⟪u, v⟫ := by
  rw [inner_euclidean_fin3, dotProduct, Fin.sum_univ_three]

private lemma cross_smul_left (r : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp (r • u) ⨯₃ WithLp.ofLp v) =
      r • WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
  change WithLp.toLp 2 ((r • WithLp.ofLp u) ⨯₃ WithLp.ofLp v) = _
  rw [LinearMap.map_smul₂, WithLp.toLp_smul]

private lemma cross_smul_right (r : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp (r • v)) =
      r • WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
  change WithLp.toLp 2 (WithLp.ofLp u ⨯₃ (r • WithLp.ofLp v)) = _
  rw [map_smul, WithLp.toLp_smul]

private lemma cross_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp (-v)) =
      -WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
  rw [← neg_one_smul ℝ v, cross_smul_right, neg_one_smul]

private lemma cross_anticomm_lp (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) =
      -WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp u) := by
  rw [← WithLp.toLp_neg, cross_anticomm]

private lemma cross_add_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp (u + v) ⨯₃ WithLp.ofLp w) =
      WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp w) +
        WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w) := by
  change WithLp.toLp 2 ((WithLp.ofLp u + WithLp.ofLp v) ⨯₃ WithLp.ofLp w) = _
  rw [LinearMap.map_add₂, WithLp.toLp_add]

private lemma cross_add_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp (v + w)) =
      WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) +
        WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp w) := by
  change WithLp.toLp 2 (WithLp.ofLp u ⨯₃ (WithLp.ofLp v + WithLp.ofLp w)) = _
  rw [map_add, WithLp.toLp_add]

private lemma cross_cross_eq (u v w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ((WithLp.ofLp u ⨯₃ WithLp.ofLp v) ⨯₃ WithLp.ofLp w) =
      ⟪u, w⟫ • v - ⟪v, w⟫ • u := by
  ext i
  rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]
  change ((WithLp.ofLp u ⨯₃ WithLp.ofLp v) ⨯₃ WithLp.ofLp w) i =
    ⟪u, w⟫ • v i - ⟪v, w⟫ • u i
  rw [cross_cross_eq_smul_sub_smul, dotProduct_ofLp, dotProduct_ofLp]
  simp [smul_eq_mul]

private lemma cross_cross_right_eq (u v w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ (WithLp.ofLp v ⨯₃ WithLp.ofLp w)) =
      ⟪u, w⟫ • v - ⟪v, u⟫ • w := by
  ext i
  rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]
  change (WithLp.ofLp u ⨯₃ (WithLp.ofLp v ⨯₃ WithLp.ofLp w)) i =
    ⟪u, w⟫ • v i - ⟪v, u⟫ • w i
  rw [cross_cross_eq_smul_sub_smul', dotProduct_ofLp, dotProduct_ofLp]
  simp [smul_eq_mul]

private lemma inner_cross_self_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)⟫ = 0 := by
  rw [← dotProduct_ofLp]
  exact dot_self_cross (WithLp.ofLp u) (WithLp.ofLp v)

private lemma inner_cross_self_left' (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v), u⟫ = 0 := by
  rw [real_inner_comm]
  exact inner_cross_self_left u v

private lemma inner_cross_self_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)⟫ = 0 := by
  rw [← dotProduct_ofLp]
  exact dot_cross_self (WithLp.ofLp u) (WithLp.ofLp v)

private lemma vecPart_sub (p q : ℍ) : (p - q).vecPart = p.vecPart - q.vecPart := by
  rw [sub_eq_add_neg, Quaternion.vecPart_add, Quaternion.vecPart_neg, sub_eq_add_neg]

private lemma vecPart_coe (r : ℝ) : ((r : ℍ)).vecPart = 0 := by
  rw [← mul_one (r : ℍ), Quaternion.coe_mul_eq_smul, Quaternion.vecPart_smul,
    Quaternion.vecPart_one, smul_zero]

private lemma mul_mkVec (v : ℍ) (s : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    v * Quaternion.mkVec s w =
      Quaternion.mkVec (v.re * s - ⟪v.vecPart, w⟫)
        (v.re • w + s • v.vecPart + WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp w)) := by
  conv_lhs => rw [← Quaternion.mkVec_re_vecPart v]
  exact Quaternion.mkVec_mul_mkVec v.re s v.vecPart w

private lemma normSq_eq_re_sq_add_inner (v : ℍ) :
    Quaternion.normSq v = v.re ^ 2 + ⟪v.vecPart, v.vecPart⟫ := by
  have h := Quaternion.normSq_mkVec v.re v.vecPart
  rwa [Quaternion.mkVec_re_vecPart, ← real_inner_self_eq_norm_sq] at h

private lemma pureOfVec_ofLp_eq_ofVec (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.pureOfVec (WithLp.ofLp v) = Quaternion.ofVec v := by
  rw [Quaternion.ofVec_def]
  ext <;> simp

private lemma rotateVec_smul_left (s : ℝ) (q : ℍ) (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.rotateVec (s • q) v = s ^ 2 • Quaternion.rotateVec q v := by
  rw [Quaternion.rotateVec_def, Quaternion.rotateVec_def, Quaternion.star_smul,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, ← sq, Quaternion.vecPart_smul]

private lemma half_commutator_ofVec (u : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    (1 / 2 : ℝ) • (Quaternion.ofVec u * star v - v * star (Quaternion.ofVec u)) =
      Quaternion.ofVec (v.re • u + WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp u)) := by
  have hv : v = Quaternion.mkVec v.re v.vecPart := (Quaternion.mkVec_re_vecPart v).symm
  conv_lhs => rw [hv]
  rw [Quaternion.ofVec_def, Quaternion.star_mkVec, Quaternion.star_mkVec,
    Quaternion.mkVec_mul_mkVec, Quaternion.mkVec_mul_mkVec]
  simp only [zero_mul, mul_zero, zero_smul, add_zero, zero_sub, inner_neg_right,
    neg_neg, neg_zero, cross_neg_right, smul_neg, cross_anticomm_lp u v.vecPart]
  have hcomm : ⟪v.vecPart, u⟫ = ⟪u, v.vecPart⟫ := real_inner_comm u v.vecPart
  rw [hcomm, ← Quaternion.mkVec_re_vecPart (_ - _), Quaternion.re_sub, Quaternion.re_mkVec,
    Quaternion.re_mkVec, sub_self, vecPart_sub, Quaternion.vecPart_mkVec,
    Quaternion.vecPart_mkVec, Quaternion.ofVec_def, Quaternion.mkVec_smul, mul_zero]
  congr 1
  module

private lemma norm_unit_vec_mk {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_sq_euclidean_fin3]
    simpa using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))]

private lemma one_add_inner_unit_pos {c u : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) (hu : ‖u‖ = 1) (hcu : ⟪c, u⟫ ≠ -1) : 0 < 1 + ⟪c, u⟫ := by
  have hcs : |⟪c, u⟫| ≤ 1 := by simpa [hc, hu] using abs_real_inner_le_norm c u
  linarith [lt_of_le_of_ne (abs_le.mp hcs).1 hcu.symm]

private lemma exists_cos_sin_eq_of_sq_add_sq {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = a ∧ Real.sin φ = b := by
  let z : ℂ := ⟨a, b⟩
  have hns : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply]
    nlinarith
  have hnz : ‖z‖ = 1 := by
    rw [Complex.norm_def, hns, Real.sqrt_one]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hnz]; exact one_ne_zero)
  refine ⟨z.arg, ?_, ?_⟩
  · rw [Complex.cos_arg hz0, hnz, div_one]
  · rw [Complex.sin_arg z, hnz, div_one]

/-! ### 1. Generalized KS Point Transformation -/

section PointTransformation

/-- Quaternionic form of the generalized Kustaanheimo–Stiefel point transformation with scale
parameter `α : ℝ` and defining vector `c : EuclideanSpace ℝ (Fin 3)`:
`ksForwardQuat α c v = α⁻¹ • (v * Quaternion.ofVec c * star v)`. -/
@[expose]
noncomputable def ksForwardQuat (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) : ℍ :=
  α⁻¹ • (v * Quaternion.ofVec c * star v)

/-- Definitional formula for `Papers.arxiv_1701_02147.ksForwardQuat`. -/
theorem ksForwardQuat_def (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksForwardQuat α c v = α⁻¹ • (v * Quaternion.ofVec c * star v) := rfl

/-- The scalar (`re`) part of `ksForwardQuat α c v` vanishes identically. -/
@[simp, grind =]
theorem re_ksForwardQuat (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    (ksForwardQuat α c v).re = 0 := by
  rw [ksForwardQuat_def, ← Quaternion.ofVec_rotateVec, Quaternion.re_smul, Quaternion.re_ofVec,
    smul_zero]

/-- `ksForwardQuat α c` maps `0` to `0`. -/
@[simp, grind =]
theorem ksForwardQuat_zero (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    ksForwardQuat α c 0 = 0 := by
  rw [ksForwardQuat_def, zero_mul, zero_mul, smul_zero]

/-- `ksForwardQuat α c` is invariant under sign flip `v ↦ -v`. -/
@[simp, grind =]
theorem ksForwardQuat_neg (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksForwardQuat α c (-v) = ksForwardQuat α c v := by
  simp only [ksForwardQuat_def, star_neg, neg_mul, mul_neg, neg_neg]

/-- `ksForwardQuat α c` is homogeneous of degree `2` under real scalar multiplication. -/
theorem ksForwardQuat_smul (α s : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksForwardQuat α c (s • v) = (s ^ 2) • ksForwardQuat α c v := by
  simp only [ksForwardQuat_def, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  ring_nf

/-- Scaled forward relation `α • ksForwardQuat α c v = v * ofVec c * star v` for `α ≠ 0`. -/
theorem smul_ksForwardQuat {α : ℝ} (hα : α ≠ 0) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    α • ksForwardQuat α c v = v * Quaternion.ofVec c * star v := by
  rw [ksForwardQuat_def, smul_smul, mul_inv_cancel₀ hα, one_smul]

/-- For any defining quaternion `mkVec c₀ c`, the scalar part of `v * mkVec c₀ c * star v` equals
`c₀ * normSq v`. -/
theorem re_mul_mkVec_mul_star (c₀ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    (v * Quaternion.mkVec c₀ c * star v).re = c₀ * Quaternion.normSq v := by
  have hsplit : Quaternion.mkVec c₀ c = (c₀ : ℍ) + Quaternion.ofVec c := by
    rw [Quaternion.ofVec_def]
    ext <;> simp
  rw [hsplit, mul_add, add_mul, Quaternion.re_add, ← Quaternion.ofVec_rotateVec,
    Quaternion.re_ofVec, add_zero, Quaternion.mul_coe_eq_smul, Algebra.smul_mul_assoc,
    Quaternion.self_mul_star, Quaternion.re_smul, Quaternion.re_coe, smul_eq_mul]

/-- The vector part of `v * mkVec c₀ c * star v` is independent of the scalar component `c₀` and
coincides with `(v * ofVec c * star v).vecPart`. -/
theorem vecPart_mul_mkVec_mul_star (c₀ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    (v * Quaternion.mkVec c₀ c * star v).vecPart = (v * Quaternion.ofVec c * star v).vecPart := by
  have hsplit : Quaternion.mkVec c₀ c = (c₀ : ℍ) + Quaternion.ofVec c := by
    rw [Quaternion.ofVec_def]
    ext <;> simp
  rw [hsplit, mul_add, add_mul, Quaternion.vecPart_add, Quaternion.mul_coe_eq_smul,
    Algebra.smul_mul_assoc, Quaternion.self_mul_star, Quaternion.vecPart_smul,
    vecPart_coe, smul_zero, zero_add]

/-- Euclidean three-vector form of the generalized Kustaanheimo–Stiefel point transformation:
`ksForward α c v = (ksForwardQuat α c v).vecPart`. -/
@[expose]
noncomputable def ksForward (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    EuclideanSpace ℝ (Fin 3) :=
  (ksForwardQuat α c v).vecPart

/-- Definitional formula for `Papers.arxiv_1701_02147.ksForward`. -/
theorem ksForward_def (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksForward α c v = (ksForwardQuat α c v).vecPart := rfl

/-- Expression of `ksForward` in terms of `Quaternion.rotateVec`. -/
theorem ksForward_eq_inv_smul_rotateVec (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksForward α c v = α⁻¹ • Quaternion.rotateVec v c := by
  rw [ksForward_def, ksForwardQuat_def, Quaternion.vecPart_smul, Quaternion.rotateVec_def]

/-- Pure-quaternion lift of `ksForward α c v` recovers `ksForwardQuat α c v`. -/
@[simp, grind =]
theorem ofVec_ksForward (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    Quaternion.ofVec (ksForward α c v) = ksForwardQuat α c v := by
  rw [ksForward_eq_inv_smul_rotateVec, Quaternion.ofVec_smul, Quaternion.ofVec_rotateVec,
    ksForwardQuat_def]

/-- `ksForward α c` maps `0` to `0`. -/
@[simp, grind =]
theorem ksForward_zero (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    ksForward α c 0 = 0 := by
  rw [ksForward_def, ksForwardQuat_zero, Quaternion.vecPart_zero]

/-- `ksForward α c` is invariant under sign flip `v ↦ -v`. -/
@[simp, grind =]
theorem ksForward_neg (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksForward α c (-v) = ksForward α c v := by
  rw [ksForward_def, ksForwardQuat_neg, ksForward_def]

/-- `ksForward α c` is homogeneous of degree `2` under real scalar multiplication. -/
theorem ksForward_smul (α s : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksForward α c (s • v) = (s ^ 2) • ksForward α c v := by
  rw [ksForward_def, ksForwardQuat_smul, Quaternion.vecPart_smul, ksForward_def]

/-- Scaled Euclidean forward equation `α • ksForward α c v = Quaternion.rotateVec v c` for
`α ≠ 0`. -/
theorem smul_ksForward {α : ℝ} (hα : α ≠ 0) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    α • ksForward α c v = Quaternion.rotateVec v c := by
  rw [ksForward_eq_inv_smul_rotateVec, smul_smul, mul_inv_cancel₀ hα, one_smul]

/-- Unconditional matrix–vector form of `ksForward` via `Quaternion.rotMatrix`. -/
theorem ksForward_eq_toLp_rotMatrix_mulVec (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    ksForward α c v = α⁻¹ • WithLp.toLp 2 (Quaternion.rotMatrix v *ᵥ WithLp.ofLp c) := by
  rw [ksForward_eq_inv_smul_rotateVec]
  congr 1
  apply Quaternion.ofVec_inj.mp
  rw [Quaternion.ofVec_rotateVec, ← pureOfVec_ofLp_eq_ofVec,
    ← Quaternion.pureOfVec_rotMatrix_mulVec, ← WithLp.ofLp_toLp (p := 2)
      (Quaternion.rotMatrix v *ᵥ WithLp.ofLp c), pureOfVec_ofLp_eq_ofVec]

/-- Matrix–vector representation `α • x = R(v) c` (Eq. (32)) for `α ≠ 0`. -/
theorem smul_ofLp_ksForward_eq_rotMatrix_mulVec {α : ℝ} (hα : α ≠ 0)
    (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    α • WithLp.ofLp (ksForward α c v) = Quaternion.rotMatrix v *ᵥ WithLp.ofLp c := by
  rw [ksForward_eq_toLp_rotMatrix_mulVec, WithLp.ofLp_smul, WithLp.ofLp_toLp, smul_smul,
    mul_inv_cancel₀ hα, one_smul]

/-- Vector expansion of `Quaternion.rotateVec v c` in terms of `v.re`, `v.vecPart`, and `c`. -/
theorem rotateVec_eq_vector (v : ℍ) (c : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.rotateVec v c =
      (v.re ^ 2 - ⟪v.vecPart, v.vecPart⟫) • c +
        (2 * ⟪c, v.vecPart⟫) • v.vecPart +
        (2 * v.re) • WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp c) := by
  have hv : v = Quaternion.mkVec v.re v.vecPart := (Quaternion.mkVec_re_vecPart v).symm
  rw [Quaternion.rotateVec_def]
  conv_lhs => rw [hv]
  rw [Quaternion.ofVec_def, Quaternion.star_mkVec, Quaternion.mkVec_mul_mkVec, zero_smul, add_zero,
    mul_zero, zero_sub, Quaternion.vecPart_mkVec_mul_mkVec, neg_smul, smul_neg, neg_neg,
    cross_neg_right, cross_add_left, cross_smul_left, cross_anticomm_lp c v.vecPart, smul_neg,
    cross_cross_eq, real_inner_comm v.vecPart c]
  module

/-- Vector form of the generalized KS point transformation (Eq. (33)) for `α ≠ 0`. -/
theorem smul_ksForward_eq_vector {α : ℝ} (hα : α ≠ 0) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    α • ksForward α c v =
      (v.re ^ 2 - ⟪v.vecPart, v.vecPart⟫) • c +
        (2 * ⟪c, v.vecPart⟫) • v.vecPart +
        (2 * v.re) • WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp c) := by
  rw [smul_ksForward hα, rotateVec_eq_vector]

/-- Iterated quaternion-commutator (`\wedge`) form of the generalized KS transformation
(Eq. (34)) for `α ≠ 0`. -/
theorem smul_ksForward_eq_wedge {α : ℝ} (hα : α ≠ 0) (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    α • ksForward α c v =
      ⟪c, v.vecPart⟫ • v.vecPart +
        ((1 / 2 : ℝ) •
          (((1 / 2 : ℝ) • (Quaternion.ofVec c * star v - v * star (Quaternion.ofVec c))) *
              star v -
            v * star
              ((1 / 2 : ℝ) •
                (Quaternion.ofVec c * star v - v * star (Quaternion.ofVec c))))).vecPart := by
  rw [smul_ksForward_eq_vector hα, half_commutator_ofVec c v, half_commutator_ofVec,
    Quaternion.vecPart_ofVec, cross_add_right, cross_smul_right, cross_cross_right_eq,
    real_inner_comm v.vecPart c]
  module

end PointTransformation

/-! ### 2. Fibration Property -/

section Fibration

/-- One-parameter fiber quaternion `(cos φ, sin φ · c)` generating the KS fiber along defining
vector `c`. -/
@[expose]
noncomputable def ksFiberQuat (c : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) : ℍ :=
  Quaternion.axisAngleQuat c φ

/-- Definitional formula for `Papers.arxiv_1701_02147.ksFiberQuat`. -/
theorem ksFiberQuat_def (c : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    ksFiberQuat c φ = Quaternion.axisAngleQuat c φ := rfl

/-- Scalar–vector formula for `ksFiberQuat c φ`. -/
theorem ksFiberQuat_eq_mkVec (c : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    ksFiberQuat c φ = Quaternion.mkVec (Real.cos φ) (Real.sin φ • c) :=
  Quaternion.axisAngleQuat_def c φ

/-- Scalar part of `ksFiberQuat c φ`. -/
@[simp, grind =]
theorem re_ksFiberQuat (c : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    (ksFiberQuat c φ).re = Real.cos φ :=
  Quaternion.re_axisAngleQuat c φ

/-- Vector part of `ksFiberQuat c φ`. -/
@[simp, grind =]
theorem vecPart_ksFiberQuat (c : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    (ksFiberQuat c φ).vecPart = Real.sin φ • c :=
  Quaternion.vecPart_axisAngleQuat c φ

/-- Conjugation of `ksFiberQuat c φ` negates the fiber angle `φ`. -/
@[simp, grind =]
theorem star_ksFiberQuat (c : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    star (ksFiberQuat c φ) = ksFiberQuat c (-φ) :=
  Quaternion.star_axisAngleQuat c φ

/-- At angle `0`, `ksFiberQuat c 0 = 1`. -/
@[simp, grind =]
theorem ksFiberQuat_zero (c : EuclideanSpace ℝ (Fin 3)) :
    ksFiberQuat c 0 = 1 :=
  Quaternion.axisAngleQuat_zero c

/-- For a unit defining vector `‖c‖ = 1`, `ksFiberQuat c φ` is a unit quaternion. -/
theorem normSq_ksFiberQuat {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) (φ : ℝ) :
    Quaternion.normSq (ksFiberQuat c φ) = 1 :=
  Quaternion.normSq_axisAngleQuat hc φ

/-- Group law along the KS fiber when `‖c‖ = 1`: angles add under multiplication. -/
theorem ksFiberQuat_add {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) (φ₁ φ₂ : ℝ) :
    ksFiberQuat c φ₁ * ksFiberQuat c φ₂ = ksFiberQuat c (φ₁ + φ₂) :=
  Quaternion.axisAngleQuat_add hc φ₁ φ₂

/-- At `φ = π / 2`, the fiber quaternion reduces to the pure defining quaternion `ofVec c`. -/
theorem ksFiberQuat_pi_div_two (c : EuclideanSpace ℝ (Fin 3)) :
    ksFiberQuat c (Real.pi / 2) = Quaternion.ofVec c := by
  rw [ksFiberQuat_eq_mkVec, Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul,
    Quaternion.ofVec_def]

/-- Explicit scalar–vector expansion (Eq. (35)) of `v * ksFiberQuat c φ`. -/
theorem mul_ksFiberQuat_eq_mkVec (v : ℍ) (c : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    v * ksFiberQuat c φ =
      Quaternion.mkVec (v.re * Real.cos φ - ⟪v.vecPart, c⟫ * Real.sin φ)
        (Real.cos φ • v.vecPart +
          Real.sin φ • (v.re • c + WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp c))) := by
  have hv : v = Quaternion.mkVec v.re v.vecPart := (Quaternion.mkVec_re_vecPart v).symm
  conv_lhs => rw [hv, ksFiberQuat_eq_mkVec]
  rw [Quaternion.mkVec_mul_mkVec, real_inner_smul_right, cross_smul_right]
  congr 1
  · ring
  · module

/-- Scalar part of `v * ksFiberQuat c φ`. -/
theorem re_mul_ksFiberQuat (v : ℍ) (c : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    (v * ksFiberQuat c φ).re = v.re * Real.cos φ - ⟪v.vecPart, c⟫ * Real.sin φ := by
  rw [mul_ksFiberQuat_eq_mkVec, Quaternion.re_mkVec]

/-- Vector part of `v * ksFiberQuat c φ`. -/
theorem vecPart_mul_ksFiberQuat (v : ℍ) (c : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    (v * ksFiberQuat c φ).vecPart =
      Real.cos φ • v.vecPart +
        Real.sin φ • (v.re • c + WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp c)) := by
  rw [mul_ksFiberQuat_eq_mkVec, Quaternion.vecPart_mkVec]

/-- Quaternionic fibration identity (Eq. (36)): right multiplication by `ksFiberQuat c φ`
leaves `v * ofVec c * star v` invariant when `‖c‖ = 1`. -/
theorem mul_ksFiberQuat_conj_ofVec {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (v : ℍ) (φ : ℝ) :
    (v * ksFiberQuat c φ) * Quaternion.ofVec c * star (v * ksFiberQuat c φ) =
      v * Quaternion.ofVec c * star v := by
  rw [← Quaternion.ofVec_rotateVec, ← Quaternion.ofVec_rotateVec, Quaternion.rotateVec_mul,
    ksFiberQuat_def, Quaternion.rotateVec_axisAngleQuat_self hc φ]

/-- Quaternionic KS forward map invariance along the fiber (`‖c‖ = 1`). -/
theorem ksForwardQuat_mul_ksFiberQuat {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (α : ℝ) (v : ℍ) (φ : ℝ) :
    ksForwardQuat α c (v * ksFiberQuat c φ) = ksForwardQuat α c v := by
  rw [ksForwardQuat_def, ksForwardQuat_def, mul_ksFiberQuat_conj_ofVec hc v φ]

/-- Fibration invariance of `ksForward`: for `‖c‖ = 1`, all `v * ksFiberQuat c φ` map to the
same point in `EuclideanSpace ℝ (Fin 3)`. -/
theorem ksForward_mul_ksFiberQuat {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (α : ℝ) (v : ℍ) (φ : ℝ) :
    ksForward α c (v * ksFiberQuat c φ) = ksForward α c v := by
  rw [ksForward_def, ksForwardQuat_mul_ksFiberQuat hc, ksForward_def]

/-- Converse fiber characterization: if `‖c‖ = 1`, `0 < α`, `v ≠ 0`, and
`ksForward α c w = ksForward α c v`, then `w = v * ksFiberQuat c φ` for some fiber angle `φ : ℝ`.
-/
theorem exists_eq_mul_ksFiberQuat_of_ksForward_eq {α : ℝ} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v w : ℍ} (hv : v ≠ 0)
    (hfw : ksForward α c w = ksForward α c v) :
    ∃ φ : ℝ, w = v * ksFiberQuat c φ := by
  have hconj : w * Quaternion.ofVec c * star w = v * Quaternion.ofVec c * star v := by
    rw [← Quaternion.ofVec_rotateVec, ← Quaternion.ofVec_rotateVec, ← smul_ksForward hα.ne',
      ← smul_ksForward hα.ne', hfw]
  have hofVec_ns : Quaternion.normSq (Quaternion.ofVec c) = 1 := by
    rw [Quaternion.normSq_ofVec, hc, one_pow]
  have hns_sq : Quaternion.normSq w ^ 2 = Quaternion.normSq v ^ 2 := by
    have hns := congrArg Quaternion.normSq hconj
    simp only [map_mul, Quaternion.normSq_star, hofVec_ns, mul_one] at hns
    simpa only [sq] using hns
  have hns_eq : Quaternion.normSq w = Quaternion.normSq v := by
    nlinarith [Quaternion.normSq_nonneg (R := ℝ) (a := w),
      Quaternion.normSq_nonneg (R := ℝ) (a := v)]
  have hns_v : Quaternion.normSq v ≠ 0 := Quaternion.normSq_ne_zero.mpr hv
  let u : ℍ := v⁻¹ * w
  have hvu : v * u = w := mul_inv_cancel_left₀ hv w
  have hu_ns : Quaternion.normSq u = 1 := by
    rw [show u = v⁻¹ * w from rfl, map_mul, Quaternion.normSq_inv, hns_eq, inv_mul_cancel₀ hns_v]
  have hu_conj : u * Quaternion.ofVec c * star u = Quaternion.ofVec c := by
    have h1 : (Quaternion.normSq v ^ 2) • (u * Quaternion.ofVec c * star u) =
        (Quaternion.normSq v ^ 2) • Quaternion.ofVec c := by
      have hmid : (star v * v) * (u * Quaternion.ofVec c * star u) * (star v * v) =
          (star v * v) * Quaternion.ofVec c * (star v * v) := by
        calc (star v * v) * (u * Quaternion.ofVec c * star u) * (star v * v)
            = star v * ((v * u) * Quaternion.ofVec c * (star u * star v)) * v := by
              simp only [mul_assoc]
          _ = star v * (w * Quaternion.ofVec c * star w) * v := by
              rw [hvu, ← star_mul, hvu]
          _ = star v * (v * Quaternion.ofVec c * star v) * v := by rw [hconj]
          _ = (star v * v) * Quaternion.ofVec c * (star v * v) := by simp only [mul_assoc]
      simp only [Quaternion.star_mul_self, Quaternion.coe_mul_eq_smul,
        Quaternion.mul_coe_eq_smul, smul_smul, ← sq] at hmid
      exact hmid
    exact smul_right_injective ℍ (pow_ne_zero 2 hns_v) h1
  have hu_comm : u * Quaternion.ofVec c = Quaternion.ofVec c * u := by
    calc u * Quaternion.ofVec c
        = u * Quaternion.ofVec c * (star u * u) := by
          rw [Quaternion.star_mul_self, hu_ns, Quaternion.coe_one, mul_one]
      _ = (u * Quaternion.ofVec c * star u) * u := by simp only [mul_assoc]
      _ = Quaternion.ofVec c * u := by rw [hu_conj]
  have hu_vec_comm :
      Quaternion.mkVec u.re u.vecPart * Quaternion.mkVec 0 c =
        Quaternion.mkVec 0 c * Quaternion.mkVec u.re u.vecPart := by
    simpa only [Quaternion.mkVec_re_vecPart, Quaternion.ofVec_def] using hu_comm
  rw [Quaternion.mkVec_mul_mkVec, Quaternion.mkVec_mul_mkVec] at hu_vec_comm
  have hvec_eq := (Quaternion.mkVec_inj.mp hu_vec_comm).2
  rw [zero_smul, zero_add, add_zero, cross_anticomm_lp c u.vecPart] at hvec_eq
  have hcross_zero : WithLp.toLp 2 (WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp c) = 0 := by
    have h2 : (2 : ℝ) • WithLp.toLp 2 (WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp c) = 0 := by
      have hsub : u.re • c + WithLp.toLp 2 (WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp c) -
          (u.re • c + -WithLp.toLp 2 (WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp c)) = 0 :=
        sub_eq_zero.mpr hvec_eq
      rw [← hsub]
      module
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hvec_par : u.vecPart = ⟪u.vecPart, c⟫ • c := by
    have hcc : WithLp.toLp 2 ((WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp c) ⨯₃ WithLp.ofLp c) = 0 := by
      have h0 : WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp c = 0 := congrArg WithLp.ofLp hcross_zero
      rw [h0]
      simp
    rw [cross_cross_eq, real_inner_self_eq_norm_sq, hc, one_pow, one_smul, sub_eq_zero] at hcc
    exact hcc.symm
  have hab : u.re ^ 2 + ⟪u.vecPart, c⟫ ^ 2 = 1 := by
    have hnorm := hu_ns
    rw [← Quaternion.mkVec_re_vecPart u, hvec_par, Quaternion.normSq_mkVec, norm_smul,
      Real.norm_eq_abs, hc, mul_one, sq_abs] at hnorm
    exact hnorm
  obtain ⟨φ, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq hab
  refine ⟨φ, ?_⟩
  rw [← hvu]
  congr 1
  rw [ksFiberQuat_eq_mkVec, hcos, hsin, ← hvec_par, Quaternion.mkVec_re_vecPart]

/-- Exact fiber equivalence (`v ≠ 0`, `‖c‖ = 1`, `0 < α`): two quaternions share the same KS
image if and only if they differ by right multiplication by `ksFiberQuat c φ`. -/
theorem ksForward_eq_iff_exists_ksFiberQuat {α : ℝ} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v w : ℍ} (hv : v ≠ 0) :
    ksForward α c w = ksForward α c v ↔ ∃ φ : ℝ, w = v * ksFiberQuat c φ :=
  ⟨exists_eq_mul_ksFiberQuat_of_ksForward_eq hα hc hv,
    fun ⟨φ, hφ⟩ ↦ hφ ▸ ksForward_mul_ksFiberQuat hc α v φ⟩

end Fibration

/-! ### 3. Norm, Rotation, and SO(3) Interpretation -/

section RadiusAndSO3

/-- Radial distance `normSq v / α` associated to a KS quaternion `v` (Eq. (38)). -/
@[expose]
noncomputable def ksRadius (α : ℝ) (v : ℍ) : ℝ :=
  Quaternion.normSq v / α

/-- Definitional formula for `Papers.arxiv_1701_02147.ksRadius`. -/
theorem ksRadius_def (α : ℝ) (v : ℍ) : ksRadius α v = Quaternion.normSq v / α := rfl

/-- `ksRadius α 0 = 0`. -/
@[simp, grind =]
theorem ksRadius_zero (α : ℝ) : ksRadius α 0 = 0 := by
  rw [ksRadius_def, map_zero, zero_div]

/-- `ksRadius α (-v) = ksRadius α v`. -/
@[simp, grind =]
theorem ksRadius_neg (α : ℝ) (v : ℍ) : ksRadius α (-v) = ksRadius α v := by
  rw [ksRadius_def, Quaternion.normSq_neg, ksRadius_def]

/-- `ksRadius α` scales quadratically under real scalar multiplication. -/
theorem ksRadius_smul (α s : ℝ) (v : ℍ) : ksRadius α (s • v) = s ^ 2 * ksRadius α v := by
  rw [ksRadius_def, Quaternion.normSq_smul, ksRadius_def, mul_div_assoc]

/-- Nonnegativity of `ksRadius α v` for `0 ≤ α`. -/
theorem ksRadius_nonneg {α : ℝ} (hα : 0 ≤ α) (v : ℍ) : 0 ≤ ksRadius α v :=
  div_nonneg Quaternion.normSq_nonneg hα

/-- Positivity of `ksRadius α v` for `0 < α` and `v ≠ 0`. -/
theorem ksRadius_pos {α : ℝ} (hα : 0 < α) {v : ℍ} (hv : v ≠ 0) : 0 < ksRadius α v :=
  div_pos (lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hv).symm) hα

/-- Invariance of `ksRadius` along the KS fiber when `‖c‖ = 1`. -/
theorem ksRadius_mul_ksFiberQuat {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (α : ℝ) (v : ℍ) (φ : ℝ) :
    ksRadius α (v * ksFiberQuat c φ) = ksRadius α v := by
  rw [ksRadius_def, map_mul, normSq_ksFiberQuat hc φ, mul_one, ksRadius_def]

/-- Euclidean norm of `ksForward α c v` equals `ksRadius α v` (Eq. (38)) when `0 < α` and
`‖c‖ = 1`. -/
theorem norm_ksForward {α : ℝ} (hα : 0 < α) {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (v : ℍ) :
    ‖ksForward α c v‖ = ksRadius α v := by
  have hrot : ‖Quaternion.rotateVec v c‖ = Quaternion.normSq v := by
    have hsq : ‖Quaternion.rotateVec v c‖ ^ 2 = Quaternion.normSq v ^ 2 := by
      rw [← Quaternion.normSq_ofVec, Quaternion.ofVec_rotateVec, map_mul, map_mul,
        Quaternion.normSq_star, Quaternion.normSq_ofVec, hc, one_pow, mul_one, sq]
    nlinarith [norm_nonneg (Quaternion.rotateVec v c),
      Quaternion.normSq_nonneg (R := ℝ) (a := v)]
  rw [ksForward_eq_inv_smul_rotateVec, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hα.le), hrot, ksRadius_def, div_eq_inv_mul]

/-- Normalizing a nonzero quaternion `v` yields a unit quaternion `‖v‖⁻¹ • v`. -/
theorem normSq_inv_norm_smul {v : ℍ} (hv : v ≠ 0) :
    Quaternion.normSq (‖v‖⁻¹ • v) = 1 := by
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [Quaternion.normSq_smul, inv_pow, Quaternion.normSq_eq_norm_mul_self, ← sq,
    inv_mul_cancel₀ (pow_ne_zero 2 hnorm)]

/-- For any nonzero quaternion `v`, `rotMatrix (‖v‖⁻¹ • v)` belongs to $\mathrm{SO}(3)$. -/
theorem rotMatrix_inv_norm_smul_mem_SO3 {v : ℍ} (hv : v ≠ 0) :
    Quaternion.rotMatrix (‖v‖⁻¹ • v) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Quaternion.rotMatrix_mem_specialOrthogonalGroup (normSq_inv_norm_smul hv)

/-- Normalized rotation relation `α x / |v|² = rotateVec (v / |v|) c` (Eq. (37)). -/
theorem inv_normSq_smul_smul_ksForward {α : ℝ} (hα : α ≠ 0) (c : EuclideanSpace ℝ (Fin 3))
    (v : ℍ) :
    (Quaternion.normSq v)⁻¹ • (α • ksForward α c v) = Quaternion.rotateVec (‖v‖⁻¹ • v) c := by
  rw [smul_ksForward hα, rotateVec_smul_left, inv_pow, Quaternion.normSq_eq_norm_mul_self, ← sq]

/-- Matrix–vector form `α x / |v|² = R(v / |v|) c` (Eq. (37)). -/
theorem inv_normSq_smul_smul_ofLp_ksForward {α : ℝ} (hα : α ≠ 0)
    (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    (Quaternion.normSq v)⁻¹ • (α • WithLp.ofLp (ksForward α c v)) =
      Quaternion.rotMatrix (‖v‖⁻¹ • v) *ᵥ WithLp.ofLp c := by
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp u)
    (inv_normSq_smul_smul_ksForward hα c v)
  rw [WithLp.ofLp_smul, WithLp.ofLp_smul] at h
  rw [h]
  apply Quaternion.pureOfVec_injective
  rw [pureOfVec_ofLp_eq_ofVec, Quaternion.ofVec_rotateVec, Quaternion.pureOfVec_rotMatrix_mulVec,
    pureOfVec_ofLp_eq_ofVec]

/-- Unit-direction rotation formula `x / ‖x‖ = rotateVec (v / |v|) c` (Eq. (39)). -/
theorem inv_norm_smul_ksForward {α : ℝ} (hα : 0 < α) {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (v : ℍ) :
    ‖ksForward α c v‖⁻¹ • ksForward α c v = Quaternion.rotateVec (‖v‖⁻¹ • v) c := by
  rw [norm_ksForward hα hc v, ksRadius_def, inv_div, div_eq_mul_inv, mul_comm α, mul_smul,
    inv_normSq_smul_smul_ksForward hα.ne' c v]

/-- Matrix–vector unit-direction formula `x / ‖x‖ = R(v / |v|) c` (Eq. (39)). -/
theorem inv_norm_smul_ofLp_ksForward {α : ℝ} (hα : 0 < α) {c : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) (v : ℍ) :
    ‖ksForward α c v‖⁻¹ • WithLp.ofLp (ksForward α c v) =
      Quaternion.rotMatrix (‖v‖⁻¹ • v) *ᵥ WithLp.ofLp c := by
  rw [norm_ksForward hα hc v, ksRadius_def, inv_div, div_eq_mul_inv, mul_comm α, mul_smul,
    inv_normSq_smul_smul_ofLp_ksForward hα.ne' c v]

/-- Scalar part `q₀ = √((1 + c · x̂) / 2)` (Eq. (41)) of the shortest-arc unit quaternion
`arcQuat c (‖x‖⁻¹ • x)`. -/
theorem re_arcQuat_of_norm_eq_one {c x : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (hx : x ≠ 0) (hcx : ⟪c, ‖x‖⁻¹ • x⟫ ≠ -1) :
    (Quaternion.arcQuat c (‖x‖⁻¹ • x)).re = Real.sqrt ((1 + ⟪c, ‖x‖⁻¹ • x⟫) / 2) := by
  have hxhat : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
  have ht : 0 < 1 + ⟪c, ‖x‖⁻¹ • x⟫ := one_add_inner_unit_pos hc hxhat hcx
  have h2t : 0 < 2 * (1 + ⟪c, ‖x‖⁻¹ • x⟫) := by linarith
  rw [Quaternion.arcQuat_def, Quaternion.re_smul, Quaternion.re_mkVec, smul_eq_mul]
  have hsqrt_ne : Real.sqrt (2 * (1 + ⟪c, ‖x‖⁻¹ • x⟫)) ≠ 0 := (Real.sqrt_pos.mpr h2t).ne'
  have hsqrt_nonneg : 0 ≤ (Real.sqrt (2 * (1 + ⟪c, ‖x‖⁻¹ • x⟫)))⁻¹ * (1 + ⟪c, ‖x‖⁻¹ • x⟫) :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ht.le
  rw [← Real.sqrt_sq hsqrt_nonneg]
  congr 1
  rw [mul_pow, inv_pow, Real.sq_sqrt h2t.le]
  field_simp [ht.ne']

/-- Vector part `(c × x̂) / (2 q₀)` (Eq. (40)) of the shortest-arc unit quaternion
`arcQuat c (‖x‖⁻¹ • x)`. -/
theorem vecPart_arcQuat_of_norm_eq_one {c x : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (hx : x ≠ 0) (hcx : ⟪c, ‖x‖⁻¹ • x⟫ ≠ -1) :
    (Quaternion.arcQuat c (‖x‖⁻¹ • x)).vecPart =
      (2 * (Quaternion.arcQuat c (‖x‖⁻¹ • x)).re)⁻¹ •
        WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp (‖x‖⁻¹ • x)) := by
  have hxhat : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
  have ht : 0 < 1 + ⟪c, ‖x‖⁻¹ • x⟫ := one_add_inner_unit_pos hc hxhat hcx
  conv_lhs =>
    rw [Quaternion.arcQuat_def, Quaternion.vecPart_smul, Quaternion.vecPart_mkVec]
  rw [re_arcQuat_of_norm_eq_one hc hx hcx]
  congr 2
  have h4 : 2 * Real.sqrt ((1 + ⟪c, ‖x‖⁻¹ • x⟫) / 2) =
      Real.sqrt (2 * (1 + ⟪c, ‖x‖⁻¹ • x⟫)) := by
    have hnonneg : 0 ≤ 2 * Real.sqrt ((1 + ⟪c, ‖x‖⁻¹ • x⟫) / 2) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  rw [h4]

/-- The shortest-arc quaternion `arcQuat c (‖x‖⁻¹ • x)` rotates `c` to the unit vector `‖x‖⁻¹ • x`.
-/
theorem rotateVec_arcQuat_unit {c x : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (hx : x ≠ 0) (hcx : ⟪c, ‖x‖⁻¹ • x⟫ ≠ -1) :
    Quaternion.rotateVec (Quaternion.arcQuat c (‖x‖⁻¹ • x)) c = ‖x‖⁻¹ • x :=
  Quaternion.rotateVec_arcQuat hc (norm_smul_inv_norm hx) hcx

/-- Half-angle cosine identity `cos (angle c x̂ / 2) = (arcQuat c x̂).re` (Eq. (41)). -/
theorem cos_half_angle_eq_re_arcQuat {c x : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (hx : x ≠ 0) (hcx : ⟪c, ‖x‖⁻¹ • x⟫ ≠ -1) :
    Real.cos (InnerProductGeometry.angle c (‖x‖⁻¹ • x) / 2) =
      (Quaternion.arcQuat c (‖x‖⁻¹ • x)).re := by
  set u : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
  set a : ℝ := InnerProductGeometry.angle c u
  have ha0 : 0 ≤ a := InnerProductGeometry.angle_nonneg c u
  have hapi : a ≤ Real.pi := InnerProductGeometry.angle_le_pi c u
  have hcos_a : Real.cos a = ⟪c, u⟫ := by
    simpa [a, hc, hu] using InnerProductGeometry.cos_angle c u
  have hcos_half_nonneg : 0 ≤ Real.cos (a / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos_half_sq : Real.cos (a / 2) ^ 2 = (1 + Real.cos a) / 2 := by
    have h := Real.cos_two_mul (a / 2)
    rw [show 2 * (a / 2) = a by ring] at h
    linarith
  rw [re_arcQuat_of_norm_eq_one hc hx hcx, ← hcos_a, ← hcos_half_sq,
    Real.sqrt_sq hcos_half_nonneg]

end RadiusAndSO3

/-! ### 4. Inversion Rules and SKS Reduction -/

section InversionAndSKS

/-- Primary generalized KS inversion rule (Eq. (42)) for `c · x̂ > -1`:
`ksInv α c x = √(α / 2) • mkVec √(‖x‖ + ⟪c, x⟫) ((√(‖x‖ + ⟪c, x⟫))⁻¹ • (c × x))`. -/
@[expose]
noncomputable def ksInv (α : ℝ) (c x : EuclideanSpace ℝ (Fin 3)) : ℍ :=
  Real.sqrt (α / 2) •
    Quaternion.mkVec (Real.sqrt (‖x‖ + ⟪c, x⟫))
      ((Real.sqrt (‖x‖ + ⟪c, x⟫))⁻¹ • WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp x))

/-- Definitional formula for `Papers.arxiv_1701_02147.ksInv`. -/
theorem ksInv_def (α : ℝ) (c x : EuclideanSpace ℝ (Fin 3)) :
    ksInv α c x =
      Real.sqrt (α / 2) •
        Quaternion.mkVec (Real.sqrt (‖x‖ + ⟪c, x⟫))
          ((Real.sqrt (‖x‖ + ⟪c, x⟫))⁻¹ • WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp x)) :=
  rfl

/-- `ksInv α c 0 = 0`. -/
@[simp, grind =]
theorem ksInv_zero (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) : ksInv α c 0 = 0 := by
  rw [ksInv_def, norm_zero, inner_zero_right, add_zero, Real.sqrt_zero, WithLp.ofLp_zero,
    map_zero, WithLp.toLp_zero, smul_zero, Quaternion.mkVec_zero, smul_zero]

/-- Relation between `ksInv` and the shortest-arc quaternion:
`ksInv α c x = √(α * ‖x‖) • arcQuat c (‖x‖⁻¹ • x)` when `0 < α`, `x ≠ 0`, and
`-1 < ⟪c, ‖x‖⁻¹ • x⟫`. -/
theorem ksInv_eq_sqrt_smul_arcQuat {α : ℝ} (hα : 0 < α) {c x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (hcx : -1 < ⟪c, ‖x‖⁻¹ • x⟫) :
    ksInv α c x = Real.sqrt (α * ‖x‖) • Quaternion.arcQuat c (‖x‖⁻¹ • x) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ht : 0 < 1 + ⟪c, ‖x‖⁻¹ • x⟫ := by linarith
  have hsum_eq : ‖x‖ + ⟪c, x⟫ = ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫) := by
    rw [real_inner_smul_right, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hsum_pos : 0 < ‖x‖ + ⟪c, x⟫ := by rw [hsum_eq]; positivity
  have hcross_eq :
      WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp x) =
        ‖x‖ • WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp (‖x‖⁻¹ • x)) := by
    rw [cross_smul_right, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [ksInv_def, Quaternion.arcQuat_def, smul_smul, Quaternion.mkVec_smul,
    Quaternion.mkVec_smul, hcross_eq, smul_smul, smul_smul, Quaternion.mkVec_inj]
  refine ⟨?_, ?_⟩
  · have hpos1 : 0 ≤ Real.sqrt (α / 2) * Real.sqrt (‖x‖ + ⟪c, x⟫) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hpos2 : 0 ≤ Real.sqrt (α * ‖x‖) * (Real.sqrt (2 * (1 + ⟪c, ‖x‖⁻¹ • x⟫)))⁻¹ *
        (1 + ⟪c, ‖x‖⁻¹ • x⟫) := by positivity
    rw [← Real.sqrt_sq hpos1, ← Real.sqrt_sq hpos2]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hsum_pos.le, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hsum_eq]
    field_simp [ht.ne']
  · congr 1
    have hpos1 : 0 ≤ Real.sqrt (α / 2) * (Real.sqrt (‖x‖ + ⟪c, x⟫))⁻¹ * ‖x‖ := by positivity
    have hpos2 : 0 ≤ Real.sqrt (α * ‖x‖) * (Real.sqrt (2 * (1 + ⟪c, ‖x‖⁻¹ • x⟫)))⁻¹ := by
      positivity
    rw [← Real.sqrt_sq hpos1, ← Real.sqrt_sq hpos2]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hsum_pos.le, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hsum_eq]
    field_simp [hr.ne', ht.ne']

/-- Reduced norm of `ksInv α c x` is `α * ‖x‖` for `0 < α`, `‖c‖ = 1`, `x ≠ 0`, and
`-1 < ⟪c, ‖x‖⁻¹ • x⟫`. -/
theorem normSq_ksInv {α : ℝ} (hα : 0 < α) {c x : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) (hx : x ≠ 0) (hcx : -1 < ⟪c, ‖x‖⁻¹ • x⟫) :
    Quaternion.normSq (ksInv α c x) = α * ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxhat : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
  rw [ksInv_eq_sqrt_smul_arcQuat hα hx hcx, Quaternion.normSq_smul,
    Quaternion.normSq_arcQuat hc hxhat hcx.ne', mul_one, Real.sq_sqrt (mul_pos hα hr).le]

/-- Primary right-inverse theorem (Eq. (42)): `ksForward α c (ksInv α c x) = x` when `0 < α`,
`‖c‖ = 1`, `x ≠ 0`, and `-1 < ⟪c, ‖x‖⁻¹ • x⟫`. -/
theorem ksForward_ksInv {α : ℝ} (hα : 0 < α) {c x : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) (hx : x ≠ 0) (hcx : -1 < ⟪c, ‖x‖⁻¹ • x⟫) :
    ksForward α c (ksInv α c x) = x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [ksInv_eq_sqrt_smul_arcQuat hα hx hcx, ksForward_smul, Real.sq_sqrt (mul_pos hα hr).le,
    ksForward_eq_inv_smul_rotateVec, rotateVec_arcQuat_unit hc hx hcx.ne', smul_smul, smul_smul]
  have h1 : α * ‖x‖ * α⁻¹ * ‖x‖⁻¹ = 1 := by field_simp [hα.ne', hr.ne']
  rw [h1, one_smul]

/-- Antipodal inversion quaternion (Eq. (43)) at `c · x̂ = -1`:
`ksInvAntipodal α r n = √(α * r) • ofVec n`. -/
@[expose]
noncomputable def ksInvAntipodal (α r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) : ℍ :=
  Real.sqrt (α * r) • Quaternion.ofVec n

/-- Definitional formula for `Papers.arxiv_1701_02147.ksInvAntipodal`. -/
theorem ksInvAntipodal_def (α r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    ksInvAntipodal α r n = Real.sqrt (α * r) • Quaternion.ofVec n := rfl

/-- Scalar part of `ksInvAntipodal α r n` vanishes identically. -/
@[simp, grind =]
theorem re_ksInvAntipodal (α r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    (ksInvAntipodal α r n).re = 0 := by
  rw [ksInvAntipodal_def, Quaternion.re_smul, Quaternion.re_ofVec, smul_zero]

/-- Vector part of `ksInvAntipodal α r n` is `√(α * r) • n`. -/
@[simp, grind =]
theorem vecPart_ksInvAntipodal (α r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    (ksInvAntipodal α r n).vecPart = Real.sqrt (α * r) • n := by
  rw [ksInvAntipodal_def, Quaternion.vecPart_smul, Quaternion.vecPart_ofVec]

/-- Antipodal right-inverse theorem (Eq. (43)): when `0 < α`, `‖c‖ = 1`, `x ≠ 0`,
`⟪c, ‖x‖⁻¹ • x⟫ = -1`, `‖n‖ = 1`, and `⟪n, x⟫ = 0`, `ksForward α c (ksInvAntipodal α ‖x‖ n) = x`.
-/
theorem ksForward_ksInvAntipodal {α : ℝ} (hα : 0 < α) {c x n : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) (hx : x ≠ 0) (hcx : ⟪c, ‖x‖⁻¹ • x⟫ = -1) (hn : ‖n‖ = 1)
    (hnx : ⟪n, x⟫ = 0) :
    ksForward α c (ksInvAntipodal α ‖x‖ n) = x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxhat : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
  have hsum_sq : ‖c + ‖x‖⁻¹ • x‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm c (‖x‖⁻¹ • x), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hc, hxhat, hcx]
    ring
  have hcu_zero : c + ‖x‖⁻¹ • x = 0 := by
    have h0 : ‖c + ‖x‖⁻¹ • x‖ = 0 := by nlinarith [norm_nonneg (c + ‖x‖⁻¹ • x)]
    exact norm_eq_zero.mp h0
  have hc_eq : c = -(‖x‖⁻¹ • x) := eq_neg_of_add_eq_zero_left hcu_zero
  have hcn : ⟪c, n⟫ = 0 := by
    rw [hc_eq, inner_neg_left, real_inner_smul_left, real_inner_comm n x, hnx, mul_zero, neg_zero]
  have hrot_n : Quaternion.rotateVec (Quaternion.ofVec n) c = ‖x‖⁻¹ • x := by
    rw [rotateVec_eq_vector, Quaternion.re_ofVec, Quaternion.vecPart_ofVec,
      real_inner_self_eq_norm_sq, hn, hcn, hc_eq]
    simp
  rw [ksInvAntipodal_def, ksForward_smul, Real.sq_sqrt (mul_pos hα hr).le,
    ksForward_eq_inv_smul_rotateVec, hrot_n, smul_smul, smul_smul]
  have h1 : α * ‖x‖ * α⁻¹ * ‖x‖⁻¹ = 1 := by field_simp [hα.ne', hr.ne']
  rw [h1, one_smul]

/-- Pure-vector SKS inversion (Eq. (44)) for `c · x̂ > -1`:
`sksVec α c x = √(α / (2 * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫))) • (x + ‖x‖ • c)`. -/
@[expose]
noncomputable def sksVec (α : ℝ) (c x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Real.sqrt (α / (2 * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫))) • (x + ‖x‖ • c)

/-- Definitional formula for `Papers.arxiv_1701_02147.sksVec`. -/
theorem sksVec_def (α : ℝ) (c x : EuclideanSpace ℝ (Fin 3)) :
    sksVec α c x = Real.sqrt (α / (2 * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫))) • (x + ‖x‖ • c) := rfl

/-- `sksVec α c 0 = 0`. -/
@[simp, grind =]
theorem sksVec_zero (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) : sksVec α c 0 = 0 := by
  rw [sksVec_def, norm_zero, zero_smul, zero_add, smul_zero]

/-- Simplified denominator formula for `sksVec` when `x ≠ 0`:
`sksVec α c x = √(α / (2 * (‖x‖ + ⟪c, x⟫))) • (x + ‖x‖ • c)`. -/
theorem sksVec_eq_simplified (α : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    sksVec α c x = Real.sqrt (α / (2 * (‖x‖ + ⟪c, x⟫))) • (x + ‖x‖ • c) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hden : 2 * ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫) = 2 * (‖x‖ + ⟪c, x⟫) := by
    rw [real_inner_smul_right]
    field_simp [hr]
  rw [sksVec_def, hden]

/-- Fiber link between primary and SKS inversion: `ofVec (sksVec α c x) = ksInv α c x * ofVec c`
when `0 < α`, `‖c‖ = 1`, `x ≠ 0`, and `-1 < ⟪c, ‖x‖⁻¹ • x⟫`. -/
theorem ofVec_sksVec_eq_ksInv_mul_ofVec {α : ℝ} (hα : 0 < α) {c x : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) (hx : x ≠ 0) (hcx : -1 < ⟪c, ‖x‖⁻¹ • x⟫) :
    Quaternion.ofVec (sksVec α c x) = ksInv α c x * Quaternion.ofVec c := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ht : 0 < 1 + ⟪c, ‖x‖⁻¹ • x⟫ := by linarith
  have hsum_eq : ‖x‖ + ⟪c, x⟫ = ‖x‖ * (1 + ⟪c, ‖x‖⁻¹ • x⟫) := by
    rw [real_inner_smul_right, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hsum_pos : 0 < ‖x‖ + ⟪c, x⟫ := by rw [hsum_eq]; positivity
  have hsqrt_sum_pos : 0 < Real.sqrt (‖x‖ + ⟪c, x⟫) := Real.sqrt_pos.mpr hsum_pos
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  have hprod :
      Quaternion.mkVec (Real.sqrt (‖x‖ + ⟪c, x⟫))
          ((Real.sqrt (‖x‖ + ⟪c, x⟫))⁻¹ • WithLp.toLp 2 (WithLp.ofLp c ⨯₃ WithLp.ofLp x)) *
        Quaternion.ofVec c =
      Quaternion.ofVec
        ((Real.sqrt (‖x‖ + ⟪c, x⟫))⁻¹ • (x + ‖x‖ • c)) := by
    rw [Quaternion.ofVec_def, Quaternion.ofVec_def, Quaternion.mkVec_mul_mkVec, mul_zero,
      zero_smul, add_zero, real_inner_smul_left, inner_cross_self_left', mul_zero, zero_sub,
      neg_zero, cross_smul_left, cross_cross_eq, hcc, one_smul, real_inner_comm c x,
      Quaternion.mkVec_inj]
    refine ⟨rfl, ?_⟩
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hsqrt_sum_pos.ne']
    rw [Real.sq_sqrt hsum_pos.le]
    ring
  rw [ksInv_def, Algebra.smul_mul_assoc, hprod, ← Quaternion.ofVec_smul, smul_smul,
    sksVec_eq_simplified α c hx]
  congr 2
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (div_nonneg hα.le (by norm_num))]
  congr 1
  field_simp [hsum_pos.ne']

/-- SKS pure-vector right-inverse theorem (Eq. (44), `+` branch):
`ksForward α c (ofVec (sksVec α c x)) = x`. -/
theorem ksForward_ofVec_sksVec {α : ℝ} (hα : 0 < α) {c x : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) (hx : x ≠ 0) (hcx : -1 < ⟪c, ‖x‖⁻¹ • x⟫) :
    ksForward α c (Quaternion.ofVec (sksVec α c x)) = x := by
  rw [ofVec_sksVec_eq_ksInv_mul_ofVec hα hc hx hcx, ← ksFiberQuat_pi_div_two c,
    ksForward_mul_ksFiberQuat hc, ksForward_ksInv hα hc hx hcx]

/-- SKS pure-vector right-inverse theorem (Eq. (44), `-` branch):
`ksForward α c (-ofVec (sksVec α c x)) = x`. -/
theorem ksForward_neg_ofVec_sksVec {α : ℝ} (hα : 0 < α) {c x : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) (hx : x ≠ 0) (hcx : -1 < ⟪c, ‖x‖⁻¹ • x⟫) :
    ksForward α c (-Quaternion.ofVec (sksVec α c x)) = x := by
  rw [ksForward_neg, ksForward_ofVec_sksVec hα hc hx hcx]

/-- SKS gauge quaternion (Eq. (46)) reducing a KS quaternion `v` with `v.re ≠ 0` to a pure
vector quaternion via right multiplication `v * sksGaugeQuat c v`. -/
@[expose]
noncomputable def sksGaugeQuat (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) : ℍ :=
  (Real.sqrt (v.re ^ 2 + ⟪v.vecPart, c⟫ ^ 2))⁻¹ •
    Quaternion.mkVec ⟪v.vecPart, c⟫ (v.re • c)

/-- Definitional formula for `Papers.arxiv_1701_02147.sksGaugeQuat`. -/
theorem sksGaugeQuat_def (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    sksGaugeQuat c v =
      (Real.sqrt (v.re ^ 2 + ⟪v.vecPart, c⟫ ^ 2))⁻¹ •
        Quaternion.mkVec ⟪v.vecPart, c⟫ (v.re • c) := rfl

/-- When `‖c‖ = 1` and `v.re ≠ 0`, `sksGaugeQuat c v` is a unit quaternion (`normSq = 1`). -/
theorem normSq_sksGaugeQuat {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ}
    (hv : v.re ≠ 0) :
    Quaternion.normSq (sksGaugeQuat c v) = 1 := by
  have hd : 0 < v.re ^ 2 + ⟪v.vecPart, c⟫ ^ 2 := by positivity
  rw [sksGaugeQuat_def, Quaternion.normSq_smul, Quaternion.normSq_mkVec, norm_smul,
    Real.norm_eq_abs, hc, mul_one, sq_abs, add_comm (⟪v.vecPart, c⟫ ^ 2), inv_pow,
    Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']

/-- Right multiplication by `sksGaugeQuat c v` unconditionally annihilates the scalar part
(Eq. (45)). -/
theorem re_mul_sksGaugeQuat (c : EuclideanSpace ℝ (Fin 3)) (v : ℍ) :
    (v * sksGaugeQuat c v).re = 0 := by
  rw [sksGaugeQuat_def, mul_smul_comm, Quaternion.re_smul, smul_eq_mul, mul_mkVec,
    Quaternion.re_mkVec, real_inner_smul_right, mul_comm v.re, sub_self, mul_zero]

/-- Fibration invariance of `sksGaugeQuat`: when `‖c‖ = 1` and `v.re ≠ 0`,
`ksForward α c (v * sksGaugeQuat c v) = ksForward α c v`. -/
theorem ksForward_mul_sksGaugeQuat {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1)
    (α : ℝ) {v : ℍ} (hv : v.re ≠ 0) :
    ksForward α c (v * sksGaugeQuat c v) = ksForward α c v := by
  let d : ℝ := Real.sqrt (v.re ^ 2 + ⟪v.vecPart, c⟫ ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hab : (d⁻¹ * ⟪v.vecPart, c⟫) ^ 2 + (d⁻¹ * v.re) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, ← mul_add, inv_pow, Real.sq_sqrt (by positivity), add_comm,
      inv_mul_cancel₀ (by positivity)]
  obtain ⟨φ, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq hab
  have hgauge : sksGaugeQuat c v = ksFiberQuat c φ := by
    rw [sksGaugeQuat_def, Quaternion.mkVec_smul, smul_smul, ksFiberQuat_eq_mkVec, hcos, hsin]
  rw [hgauge, ksForward_mul_ksFiberQuat hc]

/-- Radius–projection identity: for `0 < α` and `‖c‖ = 1`,
`ksRadius α v + ⟪c, ksForward α c v⟫ = 2 * (v.re ^ 2 + ⟪v.vecPart, c⟫ ^ 2) / α`. -/
theorem ksRadius_add_inner_ksForward {α : ℝ} (hα : 0 < α) {c : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) (v : ℍ) :
    ksRadius α v + ⟪c, ksForward α c v⟫ = 2 * (v.re ^ 2 + ⟪v.vecPart, c⟫ ^ 2) / α := by
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  have hns : Quaternion.normSq v = v.re ^ 2 + ⟪v.vecPart, v.vecPart⟫ :=
    normSq_eq_re_sq_add_inner v
  have hfw : ksForward α c v =
      α⁻¹ • ((v.re ^ 2 - ⟪v.vecPart, v.vecPart⟫) • c +
        (2 * ⟪c, v.vecPart⟫) • v.vecPart +
        (2 * v.re) • WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp c)) := by
    rw [ksForward_eq_inv_smul_rotateVec, rotateVec_eq_vector]
  rw [ksRadius_def, hns, hfw, real_inner_smul_right, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hcc,
    inner_cross_self_right, mul_zero, add_zero, real_inner_comm c v.vecPart]
  field_simp [hα.ne']
  ring

/-- Whenever `0 < α`, `‖c‖ = 1`, and `v.re ≠ 0`, `ksForward α c v` avoids the antipodal locus:
`-1 < ⟪c, ‖ksForward α c v‖⁻¹ • ksForward α c v⟫`. -/
theorem neg_one_lt_inner_unit_ksForward_of_re_ne_zero {α : ℝ} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v.re ≠ 0) :
    -1 < ⟪c, ‖ksForward α c v‖⁻¹ • ksForward α c v⟫ := by
  have hv0 : v ≠ 0 := fun h0 ↦ hv (by rw [h0, Quaternion.re_zero])
  have hr_pos : 0 < ‖ksForward α c v‖ := by
    rw [norm_ksForward hα hc v]
    exact ksRadius_pos hα hv0
  have hsum_pos : 0 < ‖ksForward α c v‖ + ⟪c, ksForward α c v⟫ := by
    rw [norm_ksForward hα hc v, ksRadius_add_inner_ksForward hα hc v]
    positivity
  have hmul : 0 < ‖ksForward α c v‖ * (1 + ⟪c, ‖ksForward α c v‖⁻¹ • ksForward α c v⟫) := by
    rw [real_inner_smul_right, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    exact hsum_pos
  have hpos := (mul_pos_iff_of_pos_left hr_pos).mp hmul
  linarith

/-- SKS gauge reduction theorem (Eq. (45)): for `0 < α`, `‖c‖ = 1`, and `v.re ≠ 0`,
`(v * sksGaugeQuat c v).vecPart = sksVec α c (ksForward α c v)`. -/
theorem vecPart_mul_sksGaugeQuat_eq_sksVec {α : ℝ} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v.re ≠ 0) :
    (v * sksGaugeQuat c v).vecPart = sksVec α c (ksForward α c v) := by
  let d : ℝ := Real.sqrt (v.re ^ 2 + ⟪v.vecPart, c⟫ ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hv0 : v ≠ 0 := fun h0 ↦ hv (by rw [h0, Quaternion.re_zero])
  have hx_ne : ksForward α c v ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_ksForward hα hc v]
    exact (ksRadius_pos hα hv0).ne'
  have hns : Quaternion.normSq v = v.re ^ 2 + ⟪v.vecPart, v.vecPart⟫ :=
    normSq_eq_re_sq_add_inner v
  have hlhs : (v * sksGaugeQuat c v).vecPart =
      d⁻¹ • (v.re ^ 2 • c + ⟪v.vecPart, c⟫ • v.vecPart +
        v.re • WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp c)) := by
    rw [sksGaugeQuat_def, mul_smul_comm, Quaternion.vecPart_smul, mul_mkVec,
      Quaternion.vecPart_mkVec, smul_smul, ← sq, cross_smul_right]
  have hx_add :
      ksForward α c v + ‖ksForward α c v‖ • c =
        (2 * α⁻¹) • (v.re ^ 2 • c + ⟪v.vecPart, c⟫ • v.vecPart +
          v.re • WithLp.toLp 2 (WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp c)) := by
    rw [norm_ksForward hα hc v, ksRadius_def, ksForward_eq_inv_smul_rotateVec, rotateVec_eq_vector,
      hns, real_inner_comm c v.vecPart]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
    ring
  have hden : 2 * (‖ksForward α c v‖ + ⟪c, ksForward α c v⟫) = 4 * d ^ 2 / α := by
    rw [norm_ksForward hα hc v, ksRadius_add_inner_ksForward hα hc v,
      Real.sq_sqrt (by positivity)]
    ring
  have hcoeff : Real.sqrt (α / (2 * (‖ksForward α c v‖ + ⟪c, ksForward α c v⟫))) =
      α / (2 * d) := by
    rw [hden, show α / (4 * d ^ 2 / α) = (α / (2 * d)) ^ 2 by field_simp [hα.ne', hd_pos.ne']; ring,
      Real.sqrt_sq (by positivity)]
  rw [sksVec_eq_simplified α c hx_ne, hcoeff, hx_add, smul_smul, hlhs]
  congr 1
  field_simp [hα.ne', hd_pos.ne']

/-- Quaternionic form of the SKS gauge reduction theorem (Eq. (45)): for `0 < α`, `‖c‖ = 1`,
and `v.re ≠ 0`, `ofVec (sksVec α c (ksForward α c v)) = v * sksGaugeQuat c v`. -/
theorem ofVec_sksVec_ksForward_eq_mul_sksGaugeQuat {α : ℝ} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v.re ≠ 0) :
    Quaternion.ofVec (sksVec α c (ksForward α c v)) = v * sksGaugeQuat c v := by
  rw [← Quaternion.mkVec_re_vecPart (v * sksGaugeQuat c v), re_mul_sksGaugeQuat,
    vecPart_mul_sksGaugeQuat_eq_sksVec hα hc hv, Quaternion.ofVec_def]

end InversionAndSKS

/-! ### 5. Concrete Nontrivial Non-Axis Benchmark Witnesses -/

section Witnesses

private lemma benchmark_c_norm :
    ‖(WithLp.toLp 2 ![3 / 5, 0, 4 / 5] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  norm_unit_vec_mk (by norm_num)

/-- Concrete non-axis benchmark witness: for `c = (3 / 5, 0, 4 / 5)`, `v = ⟨1, 2, -1, 3⟩`, and
`α = 1`, verifies `ksForward`, `ksRadius`, fiber invariance at `φ = π / 3`, primary inversion
`ksInv`, SKS pure-vector inversion `sksVec`, and SKS gauge reduction `sksGaugeQuat`. -/
theorem ksForward_benchmark_witness :
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 5, 0, 4 / 5]
    let v : ℍ := ⟨1, 2, -1, 3⟩
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5, -34 / 5, 62 / 5]
    ‖c‖ = 1 ∧
      ksForward 1 c v = x ∧
      ksRadius 1 v = 15 ∧
      ‖x‖ = 15 ∧
      ksForward 1 c (v * ksFiberQuat c (Real.pi / 3)) = x ∧
      -1 < ⟪c, ‖x‖⁻¹ • x⟫ ∧
      ksForward 1 c (ksInv 1 c x) = x ∧
      ksForward 1 c (Quaternion.ofVec (sksVec 1 c x)) = x ∧
      (v * sksGaugeQuat c v).re = 0 ∧
      (v * sksGaugeQuat c v).vecPart = sksVec 1 c x := by
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 5, 0, 4 / 5]
  let v : ℍ := ⟨1, 2, -1, 3⟩
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5, -34 / 5, 62 / 5]
  have hc : ‖c‖ = 1 := benchmark_c_norm
  have hfw : ksForward 1 c v = x := by
    rw [ksForward_eq_toLp_rotMatrix_mulVec, inv_one, one_smul]
    ext i
    fin_cases i <;> simp [c, v, x, Quaternion.rotMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> norm_num
  have hrad : ksRadius 1 v = 15 := by
    rw [ksRadius_def, Quaternion.normSq_def']
    norm_num [v]
  have hnorm_x : ‖x‖ = 15 := by
    rw [← hfw, norm_ksForward zero_lt_one hc v, hrad]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_x
    norm_num at hnorm_x
  have hcx : -1 < ⟪c, ‖x‖⁻¹ • x⟫ := by
    rw [hnorm_x, real_inner_smul_right, inner_euclidean_fin3]
    norm_num [c, x]
  have hv_re : v.re ≠ 0 := by norm_num [v]
  refine ⟨hc, hfw, hrad, hnorm_x, ?_, hcx, ?_, ?_, ?_, ?_⟩
  · rw [ksForward_mul_ksFiberQuat hc, hfw]
  · exact ksForward_ksInv zero_lt_one hc hx_ne hcx
  · exact ksForward_ofVec_sksVec zero_lt_one hc hx_ne hcx
  · exact re_mul_sksGaugeQuat c v
  · rw [vecPart_mul_sksGaugeQuat_eq_sksVec zero_lt_one hc hv_re, hfw]

/-- Concrete non-axis antipodal witness: for `c = (3 / 5, 0, 4 / 5)`, `x = (-3, 0, -4)` (so
`‖x‖ = 5` and `⟪c, ‖x‖⁻¹ • x⟫ = -1`), and unit orthogonal normal `n = (-4 / 5, 0, 3 / 5)`, verifies
`ksForward 1 c (ksInvAntipodal 1 ‖x‖ n) = x`. -/
theorem ksInvAntipodal_benchmark_witness :
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 5, 0, 4 / 5]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-3, 0, -4]
    let n : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-4 / 5, 0, 3 / 5]
    ‖c‖ = 1 ∧ x ≠ 0 ∧ ⟪c, ‖x‖⁻¹ • x⟫ = -1 ∧ ‖n‖ = 1 ∧ ⟪n, x⟫ = 0 ∧
      ksForward 1 c (ksInvAntipodal 1 ‖x‖ n) = x := by
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 5, 0, 4 / 5]
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-3, 0, -4]
  let n : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-4 / 5, 0, 3 / 5]
  have hc : ‖c‖ = 1 := benchmark_c_norm
  have hn : ‖n‖ = 1 := norm_unit_vec_mk (by norm_num)
  have hnorm_x : ‖x‖ = 5 := by
    have hsq : ‖x‖ ^ 2 = 25 := by
      rw [norm_sq_euclidean_fin3]
      norm_num [x]
    nlinarith [norm_nonneg x]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_x
    norm_num at hnorm_x
  have hcx : ⟪c, ‖x‖⁻¹ • x⟫ = -1 := by
    rw [hnorm_x, real_inner_smul_right, inner_euclidean_fin3]
    norm_num [c, x]
  have hnx : ⟪n, x⟫ = 0 := by
    rw [inner_euclidean_fin3]
    norm_num [n, x]
  exact ⟨hc, hx_ne, hcx, hn, hnx, ksForward_ksInvAntipodal zero_lt_one hc hx_ne hcx hn hnx⟩

end Witnesses

end Papers.arxiv_1701_02147
