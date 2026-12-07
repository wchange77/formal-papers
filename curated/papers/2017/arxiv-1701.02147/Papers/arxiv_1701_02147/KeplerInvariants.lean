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

public import Papers.arxiv_1701_02147.HamiltonianInvariants

/-!
# Keplerian First Integrals in Generalized KS Variables

Formalization of Section 4.2.2 (*Kepler problem*, Section 4.2.2, lines 826–921) of S. Breiter
and K. Langner, *"Kustaanheimo-Stiefel transformation with an arbitrary defining vector"*
(`arXiv:1701.02147v1`, `main.tex`), together with the non-axis
benchmark witness for Section 4:

1. **Cartesian angular momentum in KS variables**: `keplerAngMom`, the factor-exchange reduction
   `quatWedge_ksForwardQuat_ksMomentumQuat`, the explicit quaternion-wedge representation
   `keplerAngMom_eq_wedge`, and the `angMomTensor` coordinate expansion
   `keplerAngMom_eq_angMomTensor`.
2. **Laplace (Runge–Lenz) vector and line 892 erratum**: `keplerLaplaceVec`, cross-product
   equivalence `keplerLaplaceVec_eq_cross`, radial inner product `inner_ksForward_ksMomentum`, the
   repaired KS formula `keplerLaplaceVec_ks_repaired` (correcting the `+` sign on
   `(J · c)² / (2 α r)`), and counterexample `keplerLaplaceVec_ks_paper_sign_counterexample`.
3. **Fradkin–Laplace matrix**: `fradkinLaplaceMatrix`, diagonal identities linking `Eᵢᵢ` to
   `ksExtH0`, `4 μ / (α ω₀)`, and `fradkinTensor`, compact rotation-matrix identity
   `fradkinLaplaceMatrix_eq_rotMatrix`, and the full representation
   `keplerLaplaceVec_eq_fradkinLaplaceMatrix` (and its specialization
   `keplerLaplaceVec_eq_fradkinLaplaceMatrix_on_manifold`).
4. **Non-axis concrete benchmark witness**: `ksHamiltonianInvariants_benchmark_witness` on
   `c = (3 / 5, 0, 4 / 5)`, `α = 1`, `μ = 10` both on and off the constraint manifold.

## Main declarations

* `Papers.arxiv_1701_02147.keplerAngMom`, `Papers.arxiv_1701_02147.keplerAngMom_eq_quatWedge_add`,
  `Papers.arxiv_1701_02147.quatWedge_ksForwardQuat_ksMomentumQuat`,
  `Papers.arxiv_1701_02147.keplerAngMom_eq_wedge`,
  `Papers.arxiv_1701_02147.keplerAngMom_eq_angMomTensor`.
* `Papers.arxiv_1701_02147.keplerLaplaceVec`, `Papers.arxiv_1701_02147.keplerLaplaceVec_eq_cross`,
  `Papers.arxiv_1701_02147.inner_ksForward_ksMomentum`,
  `Papers.arxiv_1701_02147.keplerLaplaceVec_ks_repaired`,
  `Papers.arxiv_1701_02147.keplerLaplaceVec_ks_paper_sign_counterexample`.
* `Papers.arxiv_1701_02147.fradkinLaplaceMatrix`,
  `Papers.arxiv_1701_02147.fradkinLaplaceMatrix_zero_zero_eq`,
  `Papers.arxiv_1701_02147.fradkinLaplaceMatrix_one_one_eq`,
  `Papers.arxiv_1701_02147.fradkinLaplaceMatrix_two_two_eq`,
  `Papers.arxiv_1701_02147.fradkinLaplaceMatrix_eq_rotMatrix`,
  `Papers.arxiv_1701_02147.ksMomentumQuat_mul_ksForwardQuat_mul_star`,
  `Papers.arxiv_1701_02147.keplerLaplaceVec_eq_fradkinLaplaceMatrix`,
  `Papers.arxiv_1701_02147.keplerLaplaceVec_eq_fradkinLaplaceMatrix_on_manifold`.
* `Papers.arxiv_1701_02147.ksHamiltonianInvariants_benchmark_witness`.

## Source correspondence

* `main.tex` (Section 4.2.2, Section 4.2.2, lines 826–921):
  - Eq. (81) (834), Eq. (82) (840), Eq. (83) (846–849),
    Eq. (84) (854–856), Eq. (85) (869–871): `keplerAngMom`,
    `keplerAngMom_eq_quatWedge_add`, `quatWedge_ksForwardQuat_ksMomentumQuat`,
    `keplerAngMom_eq_wedge`, `keplerAngMom_eq_wedge_quat`,
    `keplerAngMom_eq_of_ksBilinear_eq_zero`, `keplerAngMom_eq_angMomTensor`.
  - Eq. (86) (879), Eq. (87) (884–887), Eq. (88) (891–893):
    `keplerLaplaceVec`, `keplerLaplaceVec_eq_cross`, `inner_ksForward_ksMomentum`,
    `keplerLaplaceVec_ks_repaired`, `keplerLaplaceVec_ks_paper_sign_counterexample`.
  - Eq. (89) (898), Eq. (90) (903–909), Eq. (91) (914–918):
    `fradkinLaplaceMatrix`, `fradkinLaplaceMatrix_zero_zero_eq`,
    `fradkinLaplaceMatrix_one_one_eq`, `fradkinLaplaceMatrix_two_two_eq`,
    `fradkinLaplaceMatrix_eq_rotMatrix`, `ksMomentumQuat_mul_ksForwardQuat_mul_star`,
    `keplerLaplaceVec_eq_fradkinLaplaceMatrix`,
    `keplerLaplaceVec_eq_fradkinLaplaceMatrix_on_manifold`.

## Implementation notes

* **Section 4.2.2, Eq. (88), line 892 (`arXiv:1701.02147v1`)**: Inside the
  quaternionic Laplace vector formula, the squared bilinear term is printed with a `+` sign as
  `+ (J · c)² / (2 α r)` rather than `- (J · c)² / (2 α r)`, which follows from substituting
  `X · X = (α / (4 r)) V · V - (J · c)² / (4 r²)` into `(X · X - μ / r) x - (x · X) X`. The
  repaired formula is `keplerLaplaceVec_ks_repaired`, and the printed sign is refuted by
  `keplerLaplaceVec_ks_paper_sign_counterexample` at `α = 1`, `μ = 1`, `c = e₁`, `v = 1`,
  `V = ⟨0, 1, 0, 0⟩`.
-/

public section

open scoped Matrix Quaternion RealInnerProductSpace

namespace Papers.arxiv_1701_02147

/-! ### Internal Helpers -/

private lemma kep_inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

private lemma kep_cross_cross_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ((WithLp.ofLp u ⨯₃ WithLp.ofLp v) ⨯₃ WithLp.ofLp w) =
      ⟪u, w⟫ • v - ⟪v, w⟫ • u := by
  ext i; rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]
  change ((WithLp.ofLp u ⨯₃ WithLp.ofLp v) ⨯₃ WithLp.ofLp w) i = ⟪u, w⟫ • v i - ⟪v, w⟫ • u i
  rw [cross_cross_eq_smul_sub_smul, dotProduct, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_three, kep_inner_fin3, kep_inner_fin3]
  simp [smul_eq_mul]

private lemma kep_cross_cross_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp u ⨯₃ (WithLp.ofLp v ⨯₃ WithLp.ofLp w)) =
      ⟪u, w⟫ • v - ⟪v, u⟫ • w := by
  ext i; rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]
  change (WithLp.ofLp u ⨯₃ (WithLp.ofLp v ⨯₃ WithLp.ofLp w)) i = ⟪u, w⟫ • v i - ⟪v, u⟫ • w i
  rw [cross_cross_eq_smul_sub_smul', dotProduct, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_three, kep_inner_fin3, kep_inner_fin3]
  simp [smul_eq_mul]

private lemma kep_norm_unit_mk {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, kep_inner_fin3]; simpa [sq] using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))]

private lemma kep_vecPart_sub (p q : ℍ) : (p - q).vecPart = p.vecPart - q.vecPart := by
  rw [sub_eq_add_neg, Quaternion.vecPart_add, Quaternion.vecPart_neg, sub_eq_add_neg]

private lemma kep_coe_add_ofVec (q : ℍ) : q = (q.re : ℍ) + Quaternion.ofVec q.vecPart := by
  rw [Quaternion.ofVec_def, Quaternion.mkVec_def]; ext <;> simp [Quaternion.vecPart_def]

/-! ### 1. Keplerian Angular Momentum and Laplace Vector (§4.2.2) -/

section KeplerFirstIntegrals

/-- Cartesian angular momentum vector `x × X`. -/
@[expose]
def keplerAngMom (x X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp X)

/-- Explicit definition of `Papers.arxiv_1701_02147.keplerAngMom`. -/
theorem keplerAngMom_def (x X : EuclideanSpace ℝ (Fin 3)) :
    keplerAngMom x X = WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp X) := rfl

@[simp, grind =] theorem keplerAngMom_zero_left (X : EuclideanSpace ℝ (Fin 3)) :
    keplerAngMom 0 X = 0 := by simp [keplerAngMom_def]
@[simp, grind =] theorem keplerAngMom_zero_right (x : EuclideanSpace ℝ (Fin 3)) :
    keplerAngMom x 0 = 0 := by simp [keplerAngMom_def]
@[simp, grind =] theorem keplerAngMom_self (x : EuclideanSpace ℝ (Fin 3)) :
    keplerAngMom x x = 0 := by rw [keplerAngMom_def, cross_self, WithLp.toLp_zero]

/-- Antisymmetry of Cartesian angular momentum `x × X = -(X × x)`. -/
theorem keplerAngMom_anticomm (x X : EuclideanSpace ℝ (Fin 3)) :
    keplerAngMom x X = -keplerAngMom X x := by
  rw [keplerAngMom_def, keplerAngMom_def, ← WithLp.toLp_neg, cross_anticomm]

/-- Decomposition `x × X = (ksForwardQuat ∧ ksMomentumQuat).vecPart + X₀ • x`. -/
theorem keplerAngMom_eq_quatWedge_add (α : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (v V : ℍ) :
    keplerAngMom (ksForward α c v) (ksMomentum α c v V) =
      (quatWedge (ksForwardQuat α c v) (ksMomentumQuat α c v V)).vecPart +
        (ksMomentumQuat α c v V).re • ksForward α c v := by
  rw [vecPart_quatWedge, re_ksForwardQuat, zero_smul, zero_sub, ← ksForward_def,
    ← ksMomentum_def, ← keplerAngMom_def]
  module

/-- Factor-exchange identity `(ksForwardQuat α c v) ∧ (ksMomentumQuat α c v V) =
(1 / 2) • quatWedge v V` (`α ≠ 0`, `‖c‖ = 1`, `v ≠ 0`). -/
theorem quatWedge_ksForwardQuat_ksMomentumQuat {α : ℝ} (hα : α ≠ 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    quatWedge (ksForwardQuat α c v) (ksMomentumQuat α c v V) = (1 / 2 : ℝ) • quatWedge v V := by
  have hns : Quaternion.normSq v ≠ 0 := Quaternion.normSq_ne_zero.mpr hv
  have hc_mul : Quaternion.ofVec c * star (Quaternion.ofVec c) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_ofVec, hc, one_pow, Quaternion.coe_one]
  have hv_mul : star v * v = ((Quaternion.normSq v : ℝ) : ℍ) := Quaternion.star_mul_self v
  have hwedge : quatWedge (v * Quaternion.ofVec c * star v) (V * Quaternion.ofVec c * star v) =
      Quaternion.normSq v • quatWedge v V := by
    rw [quatWedge_mul_left, star_star]
    calc quatWedge (v * Quaternion.ofVec c) (V * Quaternion.ofVec c * star v * v)
        = quatWedge (v * Quaternion.ofVec c) (Quaternion.normSq v • (V * Quaternion.ofVec c)) := by
          rw [mul_assoc (V * Quaternion.ofVec c), hv_mul, Quaternion.mul_coe_eq_smul]
      _ = Quaternion.normSq v • quatWedge (v * Quaternion.ofVec c) (V * Quaternion.ofVec c) := by
          rw [quatWedge_smul_right]
      _ = Quaternion.normSq v •
            quatWedge v (V * (Quaternion.ofVec c * star (Quaternion.ofVec c))) := by
          rw [quatWedge_mul_left, mul_assoc]
      _ = Quaternion.normSq v • quatWedge v V := by rw [hc_mul, mul_one]
  rw [ksForwardQuat_def, ksMomentumQuat_def, quatWedge_smul_left, quatWedge_smul_right, hwedge,
    smul_smul, smul_smul, ksRadius_def]
  congr 1; field_simp [hα, hns]

/-- Exact KS expression for the Cartesian angular momentum vector (`α ≠ 0`, `‖c‖ = 1`, `v ≠ 0`). -/
theorem keplerAngMom_eq_wedge {α : ℝ} (hα : α ≠ 0) {c : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    keplerAngMom (ksForward α c v) (ksMomentum α c v V) =
      (1 / 2 : ℝ) • (quatWedge v V).vecPart +
        (ksBilinear c v V / (2 * ksRadius α v)) • ksForward α c v := by
  rw [keplerAngMom_eq_quatWedge_add, quatWedge_ksForwardQuat_ksMomentumQuat hα hc hv,
    Quaternion.vecPart_smul, re_ksMomentumQuat]

/-- Quaternion-sum form of `keplerAngMom_eq_wedge` (`α ≠ 0`, `‖c‖ = 1`, `v ≠ 0`). -/
theorem keplerAngMom_eq_wedge_quat {α : ℝ} (hα : α ≠ 0) {c : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    keplerAngMom (ksForward α c v) (ksMomentum α c v V) =
      (1 / 2 : ℝ) • (quatWedge v V +
        (ksBilinear c v V / (α * ksRadius α v)) • (v * Quaternion.ofVec c * star v)).vecPart := by
  have hr_ne : ksRadius α v ≠ 0 := by
    rw [ksRadius_def]; exact div_ne_zero (Quaternion.normSq_ne_zero.mpr hv) hα
  rw [keplerAngMom_eq_wedge hα hc hv V, ksForward_def, ksForwardQuat_def, Quaternion.vecPart_smul,
    Quaternion.vecPart_add, Quaternion.vecPart_smul, smul_add, smul_smul, smul_smul]
  congr 2; field_simp [hα, hr_ne]

/-- On `ksBilinear c v V = 0`, Cartesian angular momentum reduces to `(1 / 2) • (v ∧ V).vecPart`. -/
theorem keplerAngMom_eq_of_ksBilinear_eq_zero {α : ℝ} (hα : α ≠ 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) {V : ℍ}
    (hJ : ksBilinear c v V = 0) :
    keplerAngMom (ksForward α c v) (ksMomentum α c v V) =
      (1 / 2 : ℝ) • (quatWedge v V).vecPart := by
  rw [keplerAngMom_eq_wedge hα hc hv V, hJ, zero_div, zero_smul, add_zero]

/-- Cartesian angular momentum in terms of `angMomTensor` (`α ≠ 0`, `‖c‖ = 1`, `v ≠ 0`). -/
theorem keplerAngMom_eq_angMomTensor {α : ℝ} (hα : α ≠ 0) {c : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    keplerAngMom (ksForward α c v) (ksMomentum α c v V) =
      WithLp.toLp 2
          ![(angMomTensor 0 1 v V + angMomTensor 2 3 v V) / 2,
            (angMomTensor 0 2 v V + angMomTensor 3 1 v V) / 2,
            (angMomTensor 0 3 v V + angMomTensor 1 2 v V) / 2] +
        (ksBilinear c v V / (2 * ksRadius α v)) • ksForward α c v := by
  rw [keplerAngMom_eq_wedge hα hc hv V, vecPart_quatWedge_eq_angMomTensor]
  congr 1; ext i; fin_cases i <;> simp <;> ring

/-- Scaled Laplace (Runge–Lenz) vector `μ e = (⟪X, X⟫ - μ / ‖x‖) • x - ⟪x, X⟫ • X`. -/
@[expose]
noncomputable def keplerLaplaceVec (μ : ℝ) (x X : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (⟪X, X⟫ - μ / ‖x‖) • x - ⟪x, X⟫ • X

/-- Explicit definition of `Papers.arxiv_1701_02147.keplerLaplaceVec`. -/
theorem keplerLaplaceVec_def (μ : ℝ) (x X : EuclideanSpace ℝ (Fin 3)) :
    keplerLaplaceVec μ x X = (⟪X, X⟫ - μ / ‖x‖) • x - ⟪x, X⟫ • X := rfl

/-- Cross-product equivalence `keplerLaplaceVec μ x X = X × (x × X) - μ • (‖x‖⁻¹ • x)`. -/
theorem keplerLaplaceVec_eq_cross (μ : ℝ) (x X : EuclideanSpace ℝ (Fin 3)) :
    keplerLaplaceVec μ x X =
      WithLp.toLp 2 (WithLp.ofLp X ⨯₃ WithLp.ofLp (keplerAngMom x X)) - μ • (‖x‖⁻¹ • x) := by
  rw [keplerLaplaceVec_def, keplerAngMom_def, WithLp.ofLp_toLp, kep_cross_cross_right,
    real_inner_comm X x, smul_smul, div_eq_mul_inv]
  module

/-- Radial dot product identity `⟪ksForward α c v, ksMomentum α c v V⟫ = ⟪v, V⟫ / 2`
(`α ≠ 0`, `‖c‖ = 1`, `v ≠ 0`). -/
theorem inner_ksForward_ksMomentum {α : ℝ} (hα : α ≠ 0) {c : EuclideanSpace ℝ (Fin 3)}
    (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    ⟪ksForward α c v, ksMomentum α c v V⟫ = ⟪v, V⟫ / 2 := by
  have hns : Quaternion.normSq v ≠ 0 := Quaternion.normSq_ne_zero.mpr hv
  have hc_mul : Quaternion.ofVec c * star (Quaternion.ofVec c) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_ofVec, hc, one_pow, Quaternion.coe_one]
  have hv_mul : star v * v = ((Quaternion.normSq v : ℝ) : ℍ) := Quaternion.star_mul_self v
  have hq : ⟪v * Quaternion.ofVec c * star v, V * Quaternion.ofVec c * star v⟫ =
      Quaternion.normSq v * ⟪v, V⟫ := by
    rw [Quaternion.inner_def, Quaternion.inner_def]
    calc (v * Quaternion.ofVec c * star v * star (V * Quaternion.ofVec c * star v)).re
        = (v * Quaternion.ofVec c * (star v * v) * star (Quaternion.ofVec c) * star V).re := by
          simp only [star_mul, star_star, mul_assoc]
      _ = Quaternion.normSq v *
            (v * (Quaternion.ofVec c * star (Quaternion.ofVec c)) * star V).re := by
          rw [hv_mul, Quaternion.mul_coe_eq_smul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
            Quaternion.re_smul, smul_eq_mul]; simp only [mul_assoc]
      _ = Quaternion.normSq v * (v * star V).re := by rw [hc_mul, mul_one]
  have hsplit := inner_eq_re_mul_add_inner_vecPart
    (ksForwardQuat α c v) (ksMomentumQuat α c v V)
  rw [re_ksForwardQuat, zero_mul, zero_add, ← ksForward_def, ← ksMomentum_def] at hsplit
  rw [← hsplit, ksForwardQuat_def, ksMomentumQuat_def, real_inner_smul_left,
    real_inner_smul_right, hq, ksRadius_def]
  field_simp [hα, hns]

/-- Repaired KS quaternion formula for the Laplace vector (correcting the `+` sign on
`(J · c)² / (2 α r)` in line 892 of `arXiv:1701.02147v1`) for `0 < α`, `‖c‖ = 1`, `v ≠ 0`. -/
theorem keplerLaplaceVec_ks_repaired {α : ℝ} (hα : 0 < α) (μ : ℝ)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    keplerLaplaceVec μ (ksForward α c v) (ksMomentum α c v V) =
      (2 * ksRadius α v)⁻¹ •
        ((((⟪V, V⟫ / 2 - 2 * μ / α - (ksBilinear c v V) ^ 2 / (2 * α * ksRadius α v)) • v -
            (⟪v, V⟫ / 2) • V) * Quaternion.ofVec c * star v).vecPart) := by
  have hr_ne : ksRadius α v ≠ 0 := (ksRadius_pos hα hv).ne'
  have hc1 : (α / (4 * ksRadius α v) * ⟪V, V⟫ - ksBilinear c v V ^ 2 / (4 * ksRadius α v ^ 2) -
        μ / ksRadius α v) * α⁻¹ =
      (2 * ksRadius α v)⁻¹ *
        (⟪V, V⟫ / 2 - 2 * μ / α - ksBilinear c v V ^ 2 / (2 * α * ksRadius α v)) := by
    field_simp [hα.ne', hr_ne]; ring
  have hc2 : (⟪v, V⟫ / 2) * (2 * ksRadius α v)⁻¹ = (2 * ksRadius α v)⁻¹ * (⟪v, V⟫ / 2) := by ring
  rw [keplerLaplaceVec_def, norm_ksForward hα hc v, inner_ksMomentum_self hα.ne' hc hv V,
    inner_ksForward_ksMomentum hα.ne' hc hv V, ksForward_def, ksForwardQuat_def,
    ksMomentum_def, ksMomentumQuat_def, Quaternion.vecPart_smul, Quaternion.vecPart_smul,
    smul_smul, smul_smul, hc1, hc2]
  simp only [sub_mul, Algebra.smul_mul_assoc, kep_vecPart_sub, Quaternion.vecPart_smul, smul_sub,
    smul_smul]

/-- Counterexample to the printed `+ (J · c)² / (2 α r)` sign on line 892 of `arXiv:1701.02147v1`
at `α = 1`, `μ = 1`, `c = e₁`, `v = 1`, `V = ⟨0, 1, 0, 0⟩`. -/
theorem keplerLaplaceVec_ks_paper_sign_counterexample :
    let α : ℝ := 1
    let μ : ℝ := 1
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let v : ℍ := 1
    let V : ℍ := ⟨0, 1, 0, 0⟩
    let printedRHS : EuclideanSpace ℝ (Fin 3) :=
      (2 * ksRadius α v)⁻¹ •
        ((((⟪V, V⟫ / 2 - 2 * μ / α + (ksBilinear c v V) ^ 2 / (2 * α * ksRadius α v)) • v -
            (⟪v, V⟫ / 2) • V) * Quaternion.ofVec c * star v).vecPart)
    0 < α ∧ ‖c‖ = 1 ∧ v ≠ 0 ∧ ksBilinear c v V = -1 ∧ ksBilinear c v V ≠ 0 ∧
      keplerLaplaceVec μ (ksForward α c v) (ksMomentum α c v V) = -c ∧
      printedRHS = -(1 / 2 : ℝ) • c ∧
      keplerLaplaceVec μ (ksForward α c v) (ksMomentum α c v V) ≠ printedRHS := by
  intro α μ c v V printedRHS
  have hc : ‖c‖ = 1 := kep_norm_unit_mk (by norm_num)
  have hv : v ≠ 0 := one_ne_zero
  have hr : ksRadius α v = 1 := by rw [ksRadius_def, map_one, div_one]
  have hofc : Quaternion.ofVec c = (⟨0, 1, 0, 0⟩ : ℍ) := by
    rw [Quaternion.ofVec_def, Quaternion.mkVec_def]; simp [c]
  have hJ : ksBilinear c v V = -1 := by
    rw [ksBilinear_eq_inner_mul, hofc, Quaternion.inner_def]; simp [v, V]
  have hVV : ⟪V, V⟫ = 1 := by rw [Quaternion.inner_self, Quaternion.normSq_def']; norm_num [V]
  have hvV : ⟪v, V⟫ = 0 := by rw [Quaternion.inner_def]; simp [v, V]
  have hlhs : keplerLaplaceVec μ (ksForward α c v) (ksMomentum α c v V) = -c := by
    rw [keplerLaplaceVec_ks_repaired zero_lt_one μ hc hv V, hr, hJ, hVV, hvV, hofc]
    simp only [μ, v, star_one, mul_one]
    ext i; fin_cases i <;> simp [c, Quaternion.vecPart_def]
  have hrhs : printedRHS = -(1 / 2 : ℝ) • c := by
    dsimp [printedRHS]; rw [hr, hJ, hVV, hvV, hofc]
    simp only [α, μ, v, star_one, mul_one]
    ext i; fin_cases i
    · simp [c, Quaternion.vecPart_def]; norm_num
    · simp [c, Quaternion.vecPart_def]
    · simp [c, Quaternion.vecPart_def]
  refine ⟨zero_lt_one, hc, hv, hJ, by rw [hJ]; norm_num, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; intro heq
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) heq
  simp [c] at h0

/-- Fradkin–Laplace `3 × 3` matrix `E` built from `fradkinTensor`. -/
@[expose]
noncomputable def fradkinLaplaceMatrix (ω₀ : ℝ) (v V : ℍ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![(fradkinTensor ω₀ 0 0 v V + fradkinTensor ω₀ 1 1 v V -
          fradkinTensor ω₀ 2 2 v V - fradkinTensor ω₀ 3 3 v V) / 2,
        fradkinTensor ω₀ 1 2 v V - fradkinTensor ω₀ 0 3 v V,
        fradkinTensor ω₀ 1 3 v V + fradkinTensor ω₀ 0 2 v V],
      ![fradkinTensor ω₀ 1 2 v V + fradkinTensor ω₀ 0 3 v V,
        (fradkinTensor ω₀ 0 0 v V - fradkinTensor ω₀ 1 1 v V +
          fradkinTensor ω₀ 2 2 v V - fradkinTensor ω₀ 3 3 v V) / 2,
        fradkinTensor ω₀ 2 3 v V - fradkinTensor ω₀ 0 1 v V],
      ![fradkinTensor ω₀ 1 3 v V - fradkinTensor ω₀ 0 2 v V,
        fradkinTensor ω₀ 2 3 v V + fradkinTensor ω₀ 0 1 v V,
        (fradkinTensor ω₀ 0 0 v V - fradkinTensor ω₀ 1 1 v V -
          fradkinTensor ω₀ 2 2 v V + fradkinTensor ω₀ 3 3 v V) / 2]]

/-- Explicit definition of `Papers.arxiv_1701_02147.fradkinLaplaceMatrix`. -/
theorem fradkinLaplaceMatrix_def (ω₀ : ℝ) (v V : ℍ) :
    fradkinLaplaceMatrix ω₀ v V =
      Matrix.of
        ![![(fradkinTensor ω₀ 0 0 v V + fradkinTensor ω₀ 1 1 v V -
              fradkinTensor ω₀ 2 2 v V - fradkinTensor ω₀ 3 3 v V) / 2,
            fradkinTensor ω₀ 1 2 v V - fradkinTensor ω₀ 0 3 v V,
            fradkinTensor ω₀ 1 3 v V + fradkinTensor ω₀ 0 2 v V],
          ![fradkinTensor ω₀ 1 2 v V + fradkinTensor ω₀ 0 3 v V,
            (fradkinTensor ω₀ 0 0 v V - fradkinTensor ω₀ 1 1 v V +
              fradkinTensor ω₀ 2 2 v V - fradkinTensor ω₀ 3 3 v V) / 2,
            fradkinTensor ω₀ 2 3 v V - fradkinTensor ω₀ 0 1 v V],
          ![fradkinTensor ω₀ 1 3 v V - fradkinTensor ω₀ 0 2 v V,
            fradkinTensor ω₀ 2 3 v V + fradkinTensor ω₀ 0 1 v V,
            (fradkinTensor ω₀ 0 0 v V - fradkinTensor ω₀ 1 1 v V -
              fradkinTensor ω₀ 2 2 v V + fradkinTensor ω₀ 3 3 v V) / 2]] := rfl

private lemma kep_sum_fradkin_diag_eq {α ω₀ Vstar : ℝ} (hω : ω₀ ≠ 0)
    (hfreq : ω₀ ^ 2 = 8 * Vstar / α ^ 2) (μ : ℝ) (v V : ℍ) :
    (fradkinTensor ω₀ 0 0 v V + fradkinTensor ω₀ 1 1 v V +
        fradkinTensor ω₀ 2 2 v V + fradkinTensor ω₀ 3 3 v V) / 2 =
      ksExtH0 α μ ((v, V), (0, Vstar)) / ω₀ + 4 * μ / (α * ω₀) := by
  have hsum := sum_oscEnergy0_sub_eq_ksExtH0 hfreq μ v V 0
  rw [Fin.sum_univ_four] at hsum
  simp only [fradkinTensor_diag]
  have hsum' : oscEnergy0 ω₀ 0 v V + oscEnergy0 ω₀ 1 v V +
      oscEnergy0 ω₀ 2 v V + oscEnergy0 ω₀ 3 v V =
      ksExtH0 α μ ((v, V), (0, Vstar)) + 4 * μ / α := by linarith
  calc (2 * oscEnergy0 ω₀ 0 v V / ω₀ + 2 * oscEnergy0 ω₀ 1 v V / ω₀ +
        2 * oscEnergy0 ω₀ 2 v V / ω₀ + 2 * oscEnergy0 ω₀ 3 v V / ω₀) / 2
      = (oscEnergy0 ω₀ 0 v V + oscEnergy0 ω₀ 1 v V +
          oscEnergy0 ω₀ 2 v V + oscEnergy0 ω₀ 3 v V) / ω₀ := by field_simp [hω]
    _ = (ksExtH0 α μ ((v, V), (0, Vstar)) + 4 * μ / α) / ω₀ := by rw [hsum']
    _ = ksExtH0 α μ ((v, V), (0, Vstar)) / ω₀ + 4 * μ / (α * ω₀) := by
          rw [add_div, div_div, mul_comm α ω₀]

/-- First diagonal entry `E₁₁` expressed via `ksExtH0`, `4 μ / (α ω₀)`, `F₂₂`, and `F₃₃`. -/
theorem fradkinLaplaceMatrix_zero_zero_eq {α ω₀ Vstar : ℝ} (hω : ω₀ ≠ 0)
    (hfreq : ω₀ ^ 2 = 8 * Vstar / α ^ 2) (μ : ℝ) (v V : ℍ) :
    fradkinLaplaceMatrix ω₀ v V 0 0 =
      ksExtH0 α μ ((v, V), (0, Vstar)) / ω₀ + 4 * μ / (α * ω₀) -
        fradkinTensor ω₀ 2 2 v V - fradkinTensor ω₀ 3 3 v V := by
  have hsum := kep_sum_fradkin_diag_eq hω hfreq μ v V
  rw [fradkinLaplaceMatrix_def]; simp only [Matrix.of_apply, Matrix.cons_val_zero]; linarith

/-- Second diagonal entry `E₂₂` expressed via `ksExtH0`, `4 μ / (α ω₀)`, `F₁₁`, and `F₃₃`. -/
theorem fradkinLaplaceMatrix_one_one_eq {α ω₀ Vstar : ℝ} (hω : ω₀ ≠ 0)
    (hfreq : ω₀ ^ 2 = 8 * Vstar / α ^ 2) (μ : ℝ) (v V : ℍ) :
    fradkinLaplaceMatrix ω₀ v V 1 1 =
      ksExtH0 α μ ((v, V), (0, Vstar)) / ω₀ + 4 * μ / (α * ω₀) -
        fradkinTensor ω₀ 1 1 v V - fradkinTensor ω₀ 3 3 v V := by
  have hsum := kep_sum_fradkin_diag_eq hω hfreq μ v V
  rw [fradkinLaplaceMatrix_def]; simp only [Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero]; linarith

/-- Third diagonal entry `E₃₃` expressed via `ksExtH0`, `4 μ / (α ω₀)`, `F₁₁`, and `F₂₂`. -/
theorem fradkinLaplaceMatrix_two_two_eq {α ω₀ Vstar : ℝ} (hω : ω₀ ≠ 0)
    (hfreq : ω₀ ^ 2 = 8 * Vstar / α ^ 2) (μ : ℝ) (v V : ℍ) :
    fradkinLaplaceMatrix ω₀ v V 2 2 =
      ksExtH0 α μ ((v, V), (0, Vstar)) / ω₀ + 4 * μ / (α * ω₀) -
        fradkinTensor ω₀ 1 1 v V - fradkinTensor ω₀ 2 2 v V := by
  have hsum := kep_sum_fradkin_diag_eq hω hfreq μ v V
  rw [fradkinLaplaceMatrix_def]; simp only [Matrix.of_apply, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; linarith

/-- Compact quaternion rotation-matrix identity for `fradkinLaplaceMatrix` (`ω₀ ≠ 0`). -/
theorem fradkinLaplaceMatrix_eq_rotMatrix {ω₀ : ℝ} (hω : ω₀ ≠ 0) (v V : ℍ) :
    fradkinLaplaceMatrix ω₀ v V =
      (2 * ω₀)⁻¹ • Quaternion.rotMatrix V + (ω₀ / 2) • Quaternion.rotMatrix v := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fradkinLaplaceMatrix_def, fradkinTensor_def, Quaternion.rotMatrix_def] <;>
    field_simp [hω] <;> ring

/-- Quaternionic triple-product identity linking `V * ofVec c * star V` to
`ksMomentumQuat * ksForwardQuat * star ksMomentumQuat` (`α ≠ 0`, `‖c‖ = 1`, `v ≠ 0`). -/
theorem ksMomentumQuat_mul_ksForwardQuat_mul_star {α : ℝ} (hα : α ≠ 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    ksMomentumQuat α c v V * ksForwardQuat α c v * star (ksMomentumQuat α c v V) =
      (α / 4) • (V * Quaternion.ofVec c * star V) := by
  have hns : Quaternion.normSq v ≠ 0 := Quaternion.normSq_ne_zero.mpr hv
  have hv_mul : star v * v = ((Quaternion.normSq v : ℝ) : ℍ) := Quaternion.star_mul_self v
  have hcoe (a : ℍ) (r : ℝ) (b : ℍ) : a * (r : ℍ) * b = r • (a * b) := by
    rw [Quaternion.mul_coe_eq_smul, Algebra.smul_mul_assoc]
  have hc_sq : Quaternion.ofVec c * Quaternion.ofVec c = -1 := by
    rw [Quaternion.ofVec_mul_ofVec, real_inner_self_eq_norm_sq, hc, one_pow, cross_self,
      WithLp.toLp_zero, Quaternion.mkVec_def]; ext <;> simp
  have hprod :
      V * Quaternion.ofVec c * star v * (v * Quaternion.ofVec c * star v) *
          (v * Quaternion.ofVec c * star V) =
        (Quaternion.normSq v ^ 2) • (-(V * Quaternion.ofVec c * star V)) := by
    calc V * Quaternion.ofVec c * star v * (v * Quaternion.ofVec c * star v) *
            (v * Quaternion.ofVec c * star V)
        = (V * Quaternion.ofVec c) * (star v * v) *
            (Quaternion.ofVec c * (star v * v) * (Quaternion.ofVec c * star V)) := by
          simp only [mul_assoc]
      _ = Quaternion.normSq v •
            (V * Quaternion.ofVec c *
              (Quaternion.normSq v • (Quaternion.ofVec c * (Quaternion.ofVec c * star V)))) := by
          rw [hv_mul, hcoe, hcoe]
      _ = (Quaternion.normSq v ^ 2) • (-(V * Quaternion.ofVec c * star V)) := by
          rw [Algebra.mul_smul_comm, smul_smul, ← sq]; congr 1
          calc V * Quaternion.ofVec c * (Quaternion.ofVec c * (Quaternion.ofVec c * star V))
              = V * (Quaternion.ofVec c * Quaternion.ofVec c) * (Quaternion.ofVec c * star V) := by
                simp only [mul_assoc]
            _ = -(V * Quaternion.ofVec c * star V) := by
                rw [hc_sq, mul_neg_one, neg_mul, mul_assoc]
  rw [ksMomentumQuat_def, ksForwardQuat_def, Quaternion.star_smul, star_mul, star_mul, star_star,
    Quaternion.star_ofVec]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_neg, neg_mul]
  have hassoc :
      V * Quaternion.ofVec c * star v * (v * Quaternion.ofVec c * star v) *
          (v * (Quaternion.ofVec c * star V)) =
        V * Quaternion.ofVec c * star v * (v * Quaternion.ofVec c * star v) *
          (v * Quaternion.ofVec c * star V) := by simp only [mul_assoc]
  rw [hassoc, hprod]
  simp only [smul_neg, neg_neg, smul_smul, ksRadius_def]
  congr 1; field_simp [hα, hns]; ring

/-- Fradkin–Laplace representation of the Laplace vector (`0 < α`, `ω₀ ≠ 0`,
`ω₀ ^ 2 = 8 * V* / α ^ 2`, `‖c‖ = 1`, `v ≠ 0`). -/
theorem keplerLaplaceVec_eq_fradkinLaplaceMatrix {α ω₀ Vstar : ℝ} (hα : 0 < α)
    (hω : ω₀ ≠ 0) (hfreq : ω₀ ^ 2 = 8 * Vstar / α ^ 2) (μ : ℝ)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) (V : ℍ) :
    keplerLaplaceVec μ (ksForward α c v) (ksMomentum α c v V) =
      -((α * ω₀ / 4) • WithLp.toLp 2 (fradkinLaplaceMatrix ω₀ v V *ᵥ WithLp.ofLp c)) -
        (ksBilinear c v V / (2 * ksRadius α v)) •
          keplerAngMom (ksForward α c v) (ksMomentum α c v V) +
        (α * ksExtH0 α μ ((v, V), (0, Vstar)) / (4 * ksRadius α v)) • ksForward α c v := by
  have hr_ne : ksRadius α v ≠ 0 := (ksRadius_pos hα hv).ne'
  set x := ksForward α c v
  set X := ksMomentum α c v V
  set Xq := ksMomentumQuat α c v V
  set X₀ := Xq.re
  have hXq : Xq = (X₀ : ℍ) + Quaternion.ofVec X := kep_coe_add_ofVec Xq
  have hstar_Xq : star Xq = (X₀ : ℍ) - Quaternion.ofVec X := by
    rw [hXq, star_add, Quaternion.star_coe, Quaternion.star_ofVec, sub_eq_add_neg]
  have hXX : Quaternion.ofVec X * Quaternion.ofVec x * Quaternion.ofVec X =
      Quaternion.ofVec (⟪X, X⟫ • x - (2 * ⟪x, X⟫) • X) := by
    have hinner_orth : ⟪WithLp.toLp 2 (WithLp.ofLp X ⨯₃ WithLp.ofLp x), X⟫ = 0 := by
      rw [kep_inner_fin3]; simp [cross_apply]; ring
    rw [Quaternion.ofVec_mul_ofVec, Quaternion.ofVec_def, Quaternion.ofVec_def,
      Quaternion.mkVec_mul_mkVec, mul_zero, zero_smul, add_zero, WithLp.ofLp_toLp,
      kep_cross_cross_left, hinner_orth, sub_zero, Quaternion.mkVec_inj]
    refine ⟨rfl, ?_⟩
    simp only [real_inner_comm x]
    change -⟪x, X⟫ • X + (⟪X, X⟫ • x - ⟪x, X⟫ • X) = ⟪X, X⟫ • x - (2 * ⟪x, X⟫) • X
    module
  have hcomm_Xx : Quaternion.ofVec X * Quaternion.ofVec x -
      Quaternion.ofVec x * Quaternion.ofVec X = (-2 : ℝ) • Quaternion.ofVec (keplerAngMom x X) := by
    rw [Quaternion.ofVec_mul_ofVec, Quaternion.ofVec_mul_ofVec, Quaternion.ofVec_def,
      Quaternion.mkVec_def, Quaternion.mkVec_def, Quaternion.mkVec_def, keplerAngMom_def]
    ext <;> simp [real_inner_comm x X, cross_apply] <;> ring
  have htriple_vec : (Xq * ksForwardQuat α c v * star Xq).vecPart =
      X₀ ^ 2 • x - (2 * X₀) • keplerAngMom x X - ⟪X, X⟫ • x + (2 * ⟪x, X⟫) • X := by
    have hq_exp : Xq * ksForwardQuat α c v * star Xq =
        (X₀ ^ 2) • Quaternion.ofVec x + X₀ • (Quaternion.ofVec X * Quaternion.ofVec x -
          Quaternion.ofVec x * Quaternion.ofVec X) -
          Quaternion.ofVec X * Quaternion.ofVec x * Quaternion.ofVec X := by
      rw [← ofVec_ksForward α c v, hstar_Xq, hXq]
      change ((X₀ : ℍ) + Quaternion.ofVec X) * Quaternion.ofVec x *
          ((X₀ : ℍ) - Quaternion.ofVec X) = _
      simp only [add_mul, mul_sub, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
        Algebra.smul_mul_assoc, smul_smul, smul_sub, ← sq]
      abel
    rw [hq_exp, hcomm_Xx, hXX]
    simp only [kep_vecPart_sub, Quaternion.vecPart_add, Quaternion.vecPart_smul,
      Quaternion.vecPart_ofVec]
    module
  have hrot_fn (q : ℍ) : WithLp.toLp 2 (Quaternion.rotMatrix q *ᵥ WithLp.ofLp c) =
      Quaternion.rotateVec q c := by
    apply Quaternion.ofVec_inj.mp
    rw [Quaternion.ofVec_rotateVec, ofVec_eq_pureOfVec, ofVec_eq_pureOfVec, WithLp.ofLp_toLp,
      Quaternion.pureOfVec_rotMatrix_mulVec]
  have hE_mul : WithLp.toLp 2 (fradkinLaplaceMatrix ω₀ v V *ᵥ WithLp.ofLp c) =
      (2 * ω₀)⁻¹ • Quaternion.rotateVec V c + (α * ω₀ / 2) • x := by
    rw [fradkinLaplaceMatrix_eq_rotMatrix hω v V, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul, hrot_fn V,
      hrot_fn v, ← smul_ksForward hα.ne' c v, smul_smul]
    congr 2; ring
  have hrotV_eq : Quaternion.rotateVec V c =
      (4 / α) • (Xq * ksForwardQuat α c v * star Xq).vecPart := by
    rw [Quaternion.rotateVec_def, ksMomentumQuat_mul_ksForwardQuat_mul_star hα.ne' hc hv V,
      Quaternion.vecPart_smul, smul_smul, show (4 / α) * (α / 4) = 1 by field_simp [hα.ne'],
      one_smul]
  have hK0_coeff :
      α * ksExtH0 α μ ((v, V), (0, Vstar)) / (4 * ksRadius α v) - (α * ω₀ / 4) * (α * ω₀ / 2) =
        (α / (8 * ksRadius α v)) * ⟪V, V⟫ - μ / ksRadius α v := by
    rw [ksExtH0_def, Quaternion.inner_self, Quaternion.inner_self,
      show (α * ω₀ / 4) * (α * ω₀ / 2) = α ^ 2 * ω₀ ^ 2 / 8 by ring, hfreq, ksRadius_def]
    have hns : Quaternion.normSq v ≠ 0 := Quaternion.normSq_ne_zero.mpr hv
    field_simp [hα.ne', hns]; ring
  have hX0_eq : X₀ = ksBilinear c v V / (2 * ksRadius α v) := re_ksMomentumQuat α c v V
  have hX2_eq : ⟪X, X⟫ = (α / (4 * ksRadius α v)) * ⟪V, V⟫ - X₀ ^ 2 := by
    rw [hX0_eq, inner_ksMomentum_self hα.ne' hc hv V]; ring
  have hcoeff1 : (α * ω₀ / 4) * (2 * ω₀)⁻¹ * (4 / α) = 1 / 2 := by field_simp [hα.ne', hω]
  rw [hE_mul, smul_add, smul_smul, smul_smul, hrotV_eq, smul_smul, htriple_vec, hcoeff1,
    keplerLaplaceVec_def, norm_ksForward hα hc v, hX2_eq, ← hX0_eq]
  have hlin :
      -((1 / 2 : ℝ) •
          (X₀ ^ 2 • x - (2 * X₀) • keplerAngMom x X -
            ((α / (4 * ksRadius α v)) * ⟪V, V⟫ - X₀ ^ 2) • x + (2 * ⟪x, X⟫) • X)) -
          X₀ • keplerAngMom x X +
          (α * ksExtH0 α μ ((v, V), (0, Vstar)) / (4 * ksRadius α v) -
            (α * ω₀ / 4) * (α * ω₀ / 2)) • x =
        (((α / (4 * ksRadius α v)) * ⟪V, V⟫ - X₀ ^ 2) - μ / ksRadius α v) • x -
          ⟪x, X⟫ • X := by
    rw [hK0_coeff]; module
  rw [← hlin]; module

/-- On `ksBilinear c v V = 0` and `ksExtH0 α μ ((v, V), (0, V*)) = 0`, the Laplace vector
equals `-((α * ω₀ / 4) • (E *ᵥ c))`. -/
theorem keplerLaplaceVec_eq_fradkinLaplaceMatrix_on_manifold {α ω₀ Vstar : ℝ} (hα : 0 < α)
    (hω : ω₀ ≠ 0) (hfreq : ω₀ ^ 2 = 8 * Vstar / α ^ 2) (μ : ℝ)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) {v : ℍ} (hv : v ≠ 0) {V : ℍ}
    (hJ : ksBilinear c v V = 0) (hK0 : ksExtH0 α μ ((v, V), (0, Vstar)) = 0) :
    keplerLaplaceVec μ (ksForward α c v) (ksMomentum α c v V) =
      -((α * ω₀ / 4) • WithLp.toLp 2 (fradkinLaplaceMatrix ω₀ v V *ᵥ WithLp.ofLp c)) := by
  rw [keplerLaplaceVec_eq_fradkinLaplaceMatrix hα hω hfreq μ hc hv V, hJ, hK0, zero_div,
    mul_zero, zero_div, zero_smul, zero_smul, sub_zero, add_zero]

end KeplerFirstIntegrals

/-! ### 2. Concrete Nontrivial Non-Axis Benchmark Witness -/

section BenchmarkWitness

/-- Concrete non-axis benchmark witness on `c = (3 / 5, 0, 4 / 5)`, `α = 1`, `μ = 10` verifying
`inner_ksMomentum_self`, `keplerAngMom_eq_wedge`, `keplerLaplaceVec_ks_repaired`, and
`keplerLaplaceVec_eq_fradkinLaplaceMatrix` both on and off the constraint manifold. -/
theorem ksHamiltonianInvariants_benchmark_witness :
    let α : ℝ := 1
    let μ : ℝ := 10
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 5, 0, 4 / 5]
    let v : ℍ := ⟨2, 2, 2, 2⟩
    let V : ℍ := ⟨2, 2, -2, -2⟩
    let Vstar : ℝ := 1 / 2
    let ω₀ : ℝ := 2
    let V' : ℍ := ⟨3, 2, -2, -2⟩
    let Vstar' : ℝ := 1 / 8
    let ω₀' : ℝ := 1
    ‖c‖ = 1 ∧ v ≠ 0 ∧ ksRadius α v = 16 ∧
      ksBilinear c v V = 0 ∧ ksExtH0 α μ ((v, V), (0, Vstar)) = 0 ∧
      ksFreq0 α Vstar = ω₀ ∧ ⟪ksMomentum α c v V, ksMomentum α c v V⟫ = 1 / 4 ∧
      keplerAngMom (ksForward α c v) (ksMomentum α c v V) = WithLp.toLp 2 ![0, 0, -8] ∧
      keplerLaplaceVec μ (ksForward α c v) (ksMomentum α c v V) =
        (2 * ksRadius α v)⁻¹ •
          ((((⟪V, V⟫ / 2 - 2 * μ / α - (ksBilinear c v V) ^ 2 / (2 * α * ksRadius α v)) • v -
              (⟪v, V⟫ / 2) • V) * Quaternion.ofVec c * star v).vecPart) ∧
      keplerLaplaceVec μ (ksForward α c v) (ksMomentum α c v V) =
        -((α * ω₀ / 4) • WithLp.toLp 2 (fradkinLaplaceMatrix ω₀ v V *ᵥ WithLp.ofLp c)) ∧
      ksBilinear c v V' = 14 / 5 ∧ ksExtH0 α μ ((v, V'), (0, Vstar')) = -43 / 2 ∧
      ksFreq0 α Vstar' = ω₀' ∧
      ⟪ksMomentum α c v V', ksMomentum α c v V'⟫ =
        (α / (4 * ksRadius α v)) * ⟪V', V'⟫ - (ksBilinear c v V') ^ 2 / (4 * ksRadius α v ^ 2) ∧
      keplerAngMom (ksForward α c v) (ksMomentum α c v V') =
        (1 / 2 : ℝ) • (quatWedge v V').vecPart +
          (ksBilinear c v V' / (2 * ksRadius α v)) • ksForward α c v ∧
      keplerLaplaceVec μ (ksForward α c v) (ksMomentum α c v V') =
        (2 * ksRadius α v)⁻¹ •
          ((((⟪V', V'⟫ / 2 - 2 * μ / α -
              (ksBilinear c v V') ^ 2 / (2 * α * ksRadius α v)) • v -
              (⟪v, V'⟫ / 2) • V') * Quaternion.ofVec c * star v).vecPart) ∧
      keplerLaplaceVec μ (ksForward α c v) (ksMomentum α c v V') =
        -((α * ω₀' / 4) • WithLp.toLp 2 (fradkinLaplaceMatrix ω₀' v V' *ᵥ WithLp.ofLp c)) -
          (ksBilinear c v V' / (2 * ksRadius α v)) •
            keplerAngMom (ksForward α c v) (ksMomentum α c v V') +
          (α * ksExtH0 α μ ((v, V'), (0, Vstar')) / (4 * ksRadius α v)) •
            ksForward α c v := by
  intro α μ c v V Vstar ω₀ V' Vstar' ω₀'
  have hc : ‖c‖ = 1 := kep_norm_unit_mk (by norm_num)
  have hv : v ≠ 0 := fun h ↦ by
    have hre := congrArg QuaternionAlgebra.re h; norm_num [v] at hre
  have hrad : ksRadius α v = 16 := by rw [ksRadius_def, Quaternion.normSq_def']; norm_num [α, v]
  have hofc : Quaternion.ofVec c = (⟨0, 3 / 5, 0, 4 / 5⟩ : ℍ) := by
    rw [Quaternion.ofVec_def, Quaternion.mkVec_def]; ext <;> simp [c]
  have hJ : ksBilinear c v V = 0 := by
    rw [ksBilinear_eq_inner_mul, hofc, Quaternion.inner_def]; simp [v, V]; norm_num
  have hvv : ⟪v, v⟫ = 16 := by rw [Quaternion.inner_self, Quaternion.normSq_def']; norm_num [v]
  have hVV : ⟪V, V⟫ = 16 := by rw [Quaternion.inner_self, Quaternion.normSq_def']; norm_num [V]
  have hK0 : ksExtH0 α μ ((v, V), (0, Vstar)) = 0 := by
    rw [ksExtH0_def, hvv, hVV]; norm_num [α, μ, Vstar]
  have hfreq : ksFreq0 α Vstar = ω₀ := by rw [ksFreq0_def]; norm_num [α, Vstar, ω₀]
  have hX2 : ⟪ksMomentum α c v V, ksMomentum α c v V⟫ = 1 / 4 := by
    rw [inner_ksMomentum_self one_ne_zero hc hv V, hrad, hVV, hJ]; norm_num [α]
  have hG : keplerAngMom (ksForward α c v) (ksMomentum α c v V) = WithLp.toLp 2 ![0, 0, -8] := by
    rw [keplerAngMom_eq_of_ksBilinear_eq_zero one_ne_zero hc hv hJ, vecPart_quatWedge]
    ext i; fin_cases i <;> simp [v, V, Quaternion.vecPart_def, cross_apply] <;> norm_num
  have hJ' : ksBilinear c v V' = 14 / 5 := by
    rw [ksBilinear_eq_inner_mul, hofc, Quaternion.inner_def]; simp [v, V']; norm_num
  have hV'V' : ⟪V', V'⟫ = 21 := by rw [Quaternion.inner_self, Quaternion.normSq_def']; norm_num [V']
  have hK0' : ksExtH0 α μ ((v, V'), (0, Vstar')) = -43 / 2 := by
    rw [ksExtH0_def, hvv, hV'V']; norm_num [α, μ, Vstar']
  have hfreq' : ksFreq0 α Vstar' = ω₀' := by
    rw [ksFreq0_def, show 2 * Vstar' = (1 / 2 : ℝ) ^ 2 by norm_num [Vstar'],
      Real.sqrt_sq (by norm_num)]
    norm_num [α, ω₀']
  have hfreq_sq : ω₀ ^ 2 = 8 * Vstar / α ^ 2 := by norm_num [α, Vstar, ω₀]
  have hfreq_sq' : ω₀' ^ 2 = 8 * Vstar' / α ^ 2 := by norm_num [α, Vstar', ω₀']
  exact ⟨hc, hv, hrad, hJ, hK0, hfreq, hX2, hG,
    keplerLaplaceVec_ks_repaired zero_lt_one μ hc hv V,
    keplerLaplaceVec_eq_fradkinLaplaceMatrix_on_manifold zero_lt_one (by norm_num [ω₀])
      hfreq_sq μ hc hv hJ hK0,
    hJ', hK0', hfreq',
    inner_ksMomentum_self one_ne_zero hc hv V',
    keplerAngMom_eq_wedge one_ne_zero hc hv V',
    keplerLaplaceVec_ks_repaired zero_lt_one μ hc hv V',
    keplerLaplaceVec_eq_fradkinLaplaceMatrix zero_lt_one (by norm_num [ω₀'])
      hfreq_sq' μ hc hv V'⟩

end BenchmarkWitness

end Papers.arxiv_1701_02147
