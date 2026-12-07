module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Sargent, "Minimum-distortion
   continuous cartograms by numerically optimized meshes", arXiv:2411.17129 (v1),
   https://arxiv.org/abs/2411.17129v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Basic

/-!
# Matrix Distortion Functionals for Continuous Cartograms

Formalizes the $2 \times 2$ Jacobian distortion functionals introduced in Section 3 of
Robert C. Sargent, *Minimum-Distortion Continuous Cartograms by Numerically Optimized Meshes*
(`arXiv:2411.17129v1`).

## Main declarations

- `Papers.arxiv_2411_17129.frobeniusNormSq`: squared Frobenius norm of a $2 \times 2$ real matrix.
- `Papers.arxiv_2411_17129.shapeDistortionReal` and `shapeDistortion`: conformal shape
  distortion $\frac{a^2 + b^2 + c^2 + d^2}{ad - bc} - 2$ (extended by $\infty$ when $\det A \le 0$).
- `Papers.arxiv_2411_17129.shapeDistortionReal_nonneg` and `shapeDistortionReal_eq_zero_iff`:
  nonnegativity and characterization of zero shape distortion via positive multiples of
  $\mathrm{SO}(2)$.
- `Papers.arxiv_2411_17129.shapeDistortion_mul_so2_left` and `shapeDistortion_mul_so2_right`:
  left and right invariance under $\mathrm{SO}(2)$.
- `Papers.arxiv_2411_17129.exists_svd_so2`, `exists_svd_so2_pos`, and
  `shapeDistortionReal_svd`: $2 \times 2$ singular value decomposition and the singular-value
  identity $\sigma_1/\sigma_2 + \sigma_2/\sigma_1 - 2$.
- `Papers.arxiv_2411_17129.strictConvexOn_singularValueDistortion` and
  `strictConvexOn_singularValueDistortion_left`: strict convexity in each singular value for fixed
  positive other singular value.
- `Papers.arxiv_2411_17129.scaleDistortionReal`, `scaleDistortion`,
  `scaleDistortion_eq_zero_iff`, `scaleDistortion_mul_so2_left`, and
  `scaleDistortion_mul_so2_right`: area scale distortion $\frac{\det K}{s} + \frac{s}{\det K} - 2$,
  characterization of zero scale distortion, and $\mathrm{SO}(2)$ invariance.
- `Papers.arxiv_2411_17129.continuous_scaleDistortion`,
  `continuous_shapeScaleDistortion`, and `not_continuousAt_shapeDistortion_zero`: continuity into
  $[0, \infty]$ via positive scale weighting and failure of continuity for pure shape distortion.
- `Papers.arxiv_2411_17129.hasFDerivAt_det2`, `hasFDerivAt_shapeDistortionReal`,
  `hasFDerivAt_scaleDistortionReal`, `det2FDeriv_skew_mul`, `shapeDistortionRealFDeriv_skew_mul`,
  and `scaleDistortionRealFDeriv_skew_mul`: exact Fréchet derivatives and first-order invariance
  under infinitesimal tangent-frame rotations.

## Source correspondence

- `ms.tex`, Section 2 (`\label{overview}`, line 170),
  Section 3 (`\label{plane}`, lines 223–251 and 332–338), and Section 4 (`\label{sphere}`,
  line 402).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_17129

open Matrix

/-- Squared Frobenius norm $a^2 + b^2 + c^2 + d^2$ of a $2 \times 2$ real matrix. -/
def frobeniusNormSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

lemma frobeniusNormSq_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusNormSq A = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
  unfold frobeniusNormSq; rfl

lemma frobeniusNormSq_eq_sum (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusNormSq A = ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2 := by
  simp [frobeniusNormSq, Fin.sum_univ_two, add_assoc]

@[simp]
lemma frobeniusNormSq_of (a b c d : ℝ) :
    frobeniusNormSq !![a, b; c, d] = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  simp [frobeniusNormSq]

@[simp]
lemma frobeniusNormSq_diagonal (σ₁ σ₂ : ℝ) :
    frobeniusNormSq (Matrix.diagonal ![σ₁, σ₂]) = σ₁ ^ 2 + σ₂ ^ 2 := by
  simp [frobeniusNormSq]

lemma frobeniusNormSq_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ frobeniusNormSq A := by
  rw [frobeniusNormSq_def]
  positivity

/-- Real-valued shape distortion $\frac{a^2 + b^2 + c^2 + d^2}{ad - bc} - 2$ of a $2 \times 2$
real matrix $A$ on the orientation-preserving locus $\det A > 0$. -/
noncomputable def shapeDistortionReal (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  frobeniusNormSq A / A.det - 2

lemma shapeDistortionReal_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    shapeDistortionReal A = frobeniusNormSq A / A.det - 2 := by
  unfold shapeDistortionReal; rfl

/-- Extended-real shape distortion of a $2 \times 2$ real matrix $A$, taking the value
$\frac{a^2 + b^2 + c^2 + d^2}{ad - bc} - 2$ when $\det A > 0$ and $\infty$ otherwise. -/
noncomputable def shapeDistortion (A : Matrix (Fin 2) (Fin 2) ℝ) : ENNReal := by
  classical
  exact if 0 < A.det then ENNReal.ofReal (shapeDistortionReal A) else ⊤

lemma shapeDistortion_of_det_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 < A.det) :
    shapeDistortion A = ENNReal.ofReal (shapeDistortionReal A) := by
  classical
  unfold shapeDistortion
  split_ifs
  rfl

lemma shapeDistortion_of_det_nonpos {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det ≤ 0) :
    shapeDistortion A = ⊤ := by
  classical
  unfold shapeDistortion
  split_ifs with h
  · exact absurd h (not_lt.mpr hdet)
  · rfl

@[simp]
lemma shapeDistortion_eq_top_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    shapeDistortion A = ⊤ ↔ A.det ≤ 0 := by
  classical
  by_cases hdet : 0 < A.det
  · simp [shapeDistortion_of_det_pos hdet, not_le.mpr hdet]
  · simp [shapeDistortion_of_det_nonpos (not_lt.mp hdet), not_lt.mp hdet]

/-- Algebraic identity $(a - d)^2 + (b + c)^2 = \|A\|_F^2 - 2 \det A$. -/
lemma frobeniusNormSq_sub_two_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusNormSq A - 2 * A.det = (A 0 0 - A 1 1) ^ 2 + (A 0 1 + A 1 0) ^ 2 := by
  rw [frobeniusNormSq_def, Matrix.det_fin_two]
  ring

/-- Shape distortion is nonnegative whenever $\det A > 0$. -/
theorem shapeDistortionReal_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 < A.det) :
    0 ≤ shapeDistortionReal A := by
  rw [shapeDistortionReal_def, sub_nonneg, le_div_iff₀ hdet]
  have hsq : 0 ≤ (A 0 0 - A 1 1) ^ 2 + (A 0 1 + A 1 0) ^ 2 := by positivity
  linarith [frobeniusNormSq_sub_two_det A]

/-- Shape distortion vanishes on $\{\det A > 0\}$ if and only if $A$ is a positive scalar multiple
of a $2 \times 2$ rotation matrix in $\mathrm{SO}(2)$. -/
theorem shapeDistortionReal_eq_zero_iff {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 < A.det) :
    shapeDistortionReal A = 0 ↔
      ∃ (c : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ), 0 < c ∧ A = c • R.1 := by
  constructor
  · intro h0
    rw [shapeDistortionReal_def, sub_eq_zero, div_eq_iff hdet.ne'] at h0
    have hsq : (A 0 0 - A 1 1) ^ 2 + (A 0 1 + A 1 0) ^ 2 = 0 := by
      linarith [frobeniusNormSq_sub_two_det A]
    have h1 : A 0 0 - A 1 1 = 0 := by
      nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]
    have h2 : A 0 1 + A 1 0 = 0 := by
      nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]
    have ha : A 1 1 = A 0 0 := by linarith
    have hb : A 1 0 = -A 0 1 := by linarith
    let c : ℝ := Real.sqrt A.det
    have hc : 0 < c := Real.sqrt_pos.mpr hdet
    have hc_sq : c ^ 2 = A.det := Real.sq_sqrt hdet.le
    have hdet_eq : A.det = A 0 0 ^ 2 + A 0 1 ^ 2 := by
      rw [Matrix.det_fin_two, ha, hb]
      ring
    let Rmat : Matrix (Fin 2) (Fin 2) ℝ := !![A 0 0 / c, A 0 1 / c; -A 0 1 / c, A 0 0 / c]
    have hRmem : Rmat ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
      rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
      refine ⟨rfl, by ring, ?_⟩
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
      calc
        (A 0 0 / c) ^ 2 + (A 0 1 / c) ^ 2 = (A 0 0 ^ 2 + A 0 1 ^ 2) / c ^ 2 := by ring
        _ = A.det / A.det := by rw [← hdet_eq, hc_sq]
        _ = 1 := div_self hdet.ne'
    refine ⟨c, ⟨Rmat, hRmem⟩, hc, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rmat, ha, hb, mul_div_cancel₀ _ hc.ne']
  · rintro ⟨c, R, hc, rfl⟩
    have hR := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R.2
    rw [shapeDistortionReal_def, sub_eq_zero, div_eq_iff hdet.ne']
    rw [frobeniusNormSq_def, Matrix.det_fin_two]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hR.1, hR.2.1]
    have hnorm : R.1 1 1 ^ 2 + R.1 1 0 ^ 2 = 1 := by
      have h0 := hR.2.2
      rw [hR.1, hR.2.1] at h0
      linarith [show (-R.1 1 0) ^ 2 = R.1 1 0 ^ 2 by ring]
    calc
      (c * R.1 1 1) ^ 2 + (c * -R.1 1 0) ^ 2 + (c * R.1 1 0) ^ 2 + (c * R.1 1 1) ^ 2
          = 2 * c ^ 2 * (R.1 1 1 ^ 2 + R.1 1 0 ^ 2) := by ring
      _ = 2 * c ^ 2 * 1 := by rw [hnorm]
      _ = 2 * (c * R.1 1 1 * (c * R.1 1 1) - c * -R.1 1 0 * (c * R.1 1 0)) := by
          linear_combination 2 * c ^ 2 * hnorm.symm

private lemma scalar_frob_rot_left (u v a b c d : ℝ) (huv : u ^ 2 + v ^ 2 = 1) :
    (u * a + -v * c) ^ 2 + (u * b + -v * d) ^ 2 + (v * a + u * c) ^ 2 + (v * b + u * d) ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  calc
    (u * a + -v * c) ^ 2 + (u * b + -v * d) ^ 2 + (v * a + u * c) ^ 2 + (v * b + u * d) ^ 2
      = (u ^ 2 + v ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by ring
    _ = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by rw [huv, one_mul]

private lemma scalar_frob_rot_right (u v a b c d : ℝ) (huv : u ^ 2 + v ^ 2 = 1) :
    (a * u + b * v) ^ 2 + (a * -v + b * u) ^ 2 + (c * u + d * v) ^ 2 + (c * -v + d * u) ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  calc
    (a * u + b * v) ^ 2 + (a * -v + b * u) ^ 2 + (c * u + d * v) ^ 2 + (c * -v + d * u) ^ 2
      = (u ^ 2 + v ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by ring
    _ = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by rw [huv, one_mul]

/-- Left multiplication by an element of $\mathrm{SO}(2)$ preserves squared Frobenius norm. -/
theorem frobeniusNormSq_mul_so2_left (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusNormSq (R.1 * A) = frobeniusNormSq A := by
  have hR := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R.2
  have hnorm : R.1 1 1 ^ 2 + R.1 1 0 ^ 2 = 1 := by
    have h0 := hR.2.2
    rw [hR.1, hR.2.1] at h0
    linarith [show (-R.1 1 0) ^ 2 = R.1 1 0 ^ 2 by ring]
  rw [frobeniusNormSq_def, frobeniusNormSq_def]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hR.1, hR.2.1]
  exact scalar_frob_rot_left (R.1 1 1) (R.1 1 0) (A 0 0) (A 0 1) (A 1 0) (A 1 1) hnorm

/-- Right multiplication by an element of $\mathrm{SO}(2)$ preserves squared Frobenius norm. -/
theorem frobeniusNormSq_mul_so2_right (A : Matrix (Fin 2) (Fin 2) ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    frobeniusNormSq (A * R.1) = frobeniusNormSq A := by
  have hR := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R.2
  have hnorm : R.1 1 1 ^ 2 + R.1 1 0 ^ 2 = 1 := by
    have h0 := hR.2.2
    rw [hR.1, hR.2.1] at h0
    linarith [show (-R.1 1 0) ^ 2 = R.1 1 0 ^ 2 by ring]
  rw [frobeniusNormSq_def, frobeniusNormSq_def]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hR.1, hR.2.1]
  exact scalar_frob_rot_right (R.1 1 1) (R.1 1 0) (A 0 0) (A 0 1) (A 1 0) (A 1 1) hnorm

private lemma det_mul_so2_left (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (R.1 * A).det = A.det := by
  rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2, one_mul]

private lemma det_mul_so2_right (A : Matrix (Fin 2) (Fin 2) ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (A * R.1).det = A.det := by
  rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2, mul_one]

/-- Pure positive scaling $c I_2$ ($c > 0$) has zero shape distortion. -/
theorem shapeDistortionReal_smul_one {c : ℝ} (hc : 0 < c) :
    shapeDistortionReal (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  have hdet : 0 < (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
    simp [hc]
  exact (shapeDistortionReal_eq_zero_iff hdet).mpr ⟨c, 1, hc, by simp⟩

/-- Extended-real shape distortion vanishes if and only if $A = c R$ for some $c > 0$ and
$R \in \mathrm{SO}(2)$. -/
theorem shapeDistortion_eq_zero_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    shapeDistortion A = 0 ↔
      ∃ (c : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ), 0 < c ∧ A = c • R.1 := by
  classical
  constructor
  · intro h0
    have hdet : 0 < A.det := by
      by_contra hle
      have htop : shapeDistortion A = ⊤ := shapeDistortion_of_det_nonpos (not_lt.mp hle)
      simp [htop] at h0
    rw [shapeDistortion_of_det_pos hdet, ENNReal.ofReal_eq_zero] at h0
    have hle0 : shapeDistortionReal A = 0 :=
      le_antisymm h0 (shapeDistortionReal_nonneg hdet)
    exact (shapeDistortionReal_eq_zero_iff hdet).mp hle0
  · rintro ⟨c, R, hc, rfl⟩
    have hdet : 0 < (c • R.1).det := by
      rw [Matrix.det_smul, Fintype.card_fin, (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2,
        mul_one]
      exact sq_pos_of_pos hc
    rw [shapeDistortion_of_det_pos hdet,
      (shapeDistortionReal_eq_zero_iff hdet).mpr ⟨c, R, hc, rfl⟩, ENNReal.ofReal_zero]

/-- Left invariance of shape distortion under $\mathrm{SO}(2)$. -/
theorem shapeDistortion_mul_so2_left (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    shapeDistortion (R.1 * A) = shapeDistortion A := by
  classical
  rw [shapeDistortion, shapeDistortion, shapeDistortionReal, shapeDistortionReal,
    frobeniusNormSq_mul_so2_left, det_mul_so2_left]

/-- Right invariance of shape distortion under $\mathrm{SO}(2)$. -/
theorem shapeDistortion_mul_so2_right (A : Matrix (Fin 2) (Fin 2) ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    shapeDistortion (A * R.1) = shapeDistortion A := by
  classical
  rw [shapeDistortion, shapeDistortion, shapeDistortionReal, shapeDistortionReal,
    frobeniusNormSq_mul_so2_right, det_mul_so2_right]

private noncomputable def rot2 (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
    refine ⟨rfl, by ring, ?_⟩
    simpa [sq] using Real.cos_sq_add_sin_sq θ⟩

private lemma exists_unit_vec_angle (x y : ℝ) :
    ∃ α : ℝ, x * Real.sin α + y * Real.cos α = 0 := by
  by_cases hx : x = 0
  · refine ⟨Real.pi / 2, ?_⟩
    simp [hx]
  · refine ⟨Real.arctan (-y / x), ?_⟩
    have hcos : Real.cos (Real.arctan (-y / x)) ≠ 0 :=
      (Real.cos_arctan_pos (-y / x)).ne'
    have htan : Real.sin (Real.arctan (-y / x)) / Real.cos (Real.arctan (-y / x)) = -y / x := by
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    calc
      x * Real.sin (Real.arctan (-y / x)) + y * Real.cos (Real.arctan (-y / x))
          = (x * (Real.sin (Real.arctan (-y / x)) / Real.cos (Real.arctan (-y / x))) + y) *
              Real.cos (Real.arctan (-y / x)) := by field_simp [hcos]
      _ = (x * (-y / x) + y) * Real.cos (Real.arctan (-y / x)) := by rw [htan]
      _ = 0 := by field_simp [hx]; ring

private lemma scalar_col_orth_angle (a b c d α : ℝ)
    (hα : -(a ^ 2 + c ^ 2 - (b ^ 2 + d ^ 2)) * Real.sin (2 * α) +
      2 * (a * b + c * d) * Real.cos (2 * α) = 0) :
    (a * Real.cos α + b * Real.sin α) * (a * -Real.sin α + b * Real.cos α) +
      (c * Real.cos α + d * Real.sin α) * (c * -Real.sin α + d * Real.cos α) = 0 := by
  have hsin2 : 2 * Real.sin α * Real.cos α = Real.sin (2 * α) := (Real.sin_two_mul α).symm
  have hcos2 : Real.cos α ^ 2 - Real.sin α ^ 2 = Real.cos (2 * α) := by
    linear_combination -Real.cos_sq_add_sin_sq α + (Real.cos_two_mul α).symm
  calc
    (a * Real.cos α + b * Real.sin α) * (a * -Real.sin α + b * Real.cos α) +
        (c * Real.cos α + d * Real.sin α) * (c * -Real.sin α + d * Real.cos α)
      = (-(a ^ 2 + c ^ 2 - (b ^ 2 + d ^ 2)) * (2 * Real.sin α * Real.cos α) +
        2 * (a * b + c * d) * (Real.cos α ^ 2 - Real.sin α ^ 2)) / 2 := by ring
    _ = (-(a ^ 2 + c ^ 2 - (b ^ 2 + d ^ 2)) * Real.sin (2 * α) +
        2 * (a * b + c * d) * Real.cos (2 * α)) / 2 := by rw [hsin2, hcos2]
    _ = 0 := by rw [hα, zero_div]

/-- Every $2 \times 2$ real matrix admits an $\mathrm{SO}(2)$ singular value decomposition
$A = R_2 \mathrm{diag}(\sigma_1, \sigma_2) R_1$. -/
theorem exists_svd_so2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (σ₁ σ₂ : ℝ),
      A = R₂.1 * Matrix.diagonal ![σ₁, σ₂] * R₁.1 := by
  obtain ⟨two_α, htwo_α⟩ := exists_unit_vec_angle
    (-(A 0 0 ^ 2 + A 1 0 ^ 2 - (A 0 1 ^ 2 + A 1 1 ^ 2)))
    (2 * (A 0 0 * A 0 1 + A 1 0 * A 1 1))
  let α : ℝ := two_α / 2
  have hα : -(A 0 0 ^ 2 + A 1 0 ^ 2 - (A 0 1 ^ 2 + A 1 1 ^ 2)) * Real.sin (2 * α) +
      2 * (A 0 0 * A 0 1 + A 1 0 * A 1 1) * Real.cos (2 * α) = 0 := by
    have h2 : 2 * α = two_α := mul_div_cancel₀ two_α two_ne_zero
    rw [h2]
    exact htwo_α
  let U := rot2 α
  let B := A * U.1
  have hB_orth : B 0 0 * B 0 1 + B 1 0 * B 1 1 = 0 := by
    simp only [B, U, rot2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact scalar_col_orth_angle (A 0 0) (A 0 1) (A 1 0) (A 1 1) α hα
  by_cases hBcol0 : B 0 0 = 0 ∧ B 1 0 = 0
  · obtain ⟨β, hβ⟩ := exists_unit_vec_angle (B 1 1) (B 0 1)
    let V := rot2 (-β)
    let D := V.1 * B
    have hD10 : D 1 0 = 0 := by
      change ∑ j, V.1 1 j * B j 0 = 0
      simp [Fin.sum_univ_two, hBcol0.1, hBcol0.2]
    have hD01 : D 0 1 = 0 := by
      simp only [D, V, rot2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_neg, Real.cos_neg, neg_neg]
      linarith
    have hD_diag : D = Matrix.diagonal ![D 0 0, D 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hD01, hD10]
    refine ⟨U⁻¹, V⁻¹, D 0 0, D 1 1, ?_⟩
    have hV_mul : V⁻¹.1 * V.1 = 1 := by
      have hV := (Matrix.mem_specialOrthogonalGroup_iff.mp V.2).1
      rw [Matrix.mem_orthogonalGroup_iff'] at hV
      exact hV
    have hU_mul : U.1 * U⁻¹.1 = 1 := by
      have hU := (Matrix.mem_specialOrthogonalGroup_iff.mp U.2).1
      rw [Matrix.mem_orthogonalGroup_iff] at hU
      exact hU
    calc
      A = 1 * A * 1 := by rw [one_mul, mul_one]
      _ = (V⁻¹.1 * V.1) * A * (U.1 * U⁻¹.1) := by rw [hV_mul, hU_mul]
      _ = V⁻¹.1 * (V.1 * (A * U.1)) * U⁻¹.1 := by simp only [Matrix.mul_assoc]
      _ = V⁻¹.1 * D * U⁻¹.1 := rfl
      _ = V⁻¹.1 * Matrix.diagonal ![D 0 0, D 1 1] * U⁻¹.1 := by rw [← hD_diag]
  · obtain ⟨β, hβ⟩ := exists_unit_vec_angle (B 0 0) (-B 1 0)
    let V := rot2 (-β)
    let D := V.1 * B
    have hD10 : D 1 0 = 0 := by
      simp only [D, V, rot2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_neg, Real.cos_neg, neg_neg]
      linarith
    have hD01 : D 0 1 = 0 := by
      have hD_orth : D 0 0 * D 0 1 + D 1 0 * D 1 1 = 0 := by
        simp only [D, V, rot2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_neg, Real.cos_neg, neg_neg]
        have hsc : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
        have hpol (c s x₀ x₁ y₀ y₁ : ℝ) (h1 : c ^ 2 + s ^ 2 = 1) (h2 : x₀ * y₀ + x₁ * y₁ = 0) :
            (c * x₀ + s * x₁) * (c * y₀ + s * y₁) +
              (-s * x₀ + c * x₁) * (-s * y₀ + c * y₁) = 0 := by
          calc
            (c * x₀ + s * x₁) * (c * y₀ + s * y₁) +
                (-s * x₀ + c * x₁) * (-s * y₀ + c * y₁)
              = (c ^ 2 + s ^ 2) * (x₀ * y₀ + x₁ * y₁) := by ring
            _ = 0 := by rw [h1, h2, mul_zero]
        exact hpol (Real.cos β) (Real.sin β) (B 0 0) (B 1 0) (B 0 1) (B 1 1) hsc hB_orth
      rw [hD10, zero_mul, add_zero] at hD_orth
      rcases mul_eq_zero.mp hD_orth with hD00 | hD01
      · exfalso
        apply hBcol0
        have hsum : D 0 0 ^ 2 + D 1 0 ^ 2 = B 0 0 ^ 2 + B 1 0 ^ 2 := by
          simp only [D, V, rot2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_neg, Real.cos_neg, neg_neg]
          have hcol (c s x₀ x₁ : ℝ) (h1 : c ^ 2 + s ^ 2 = 1) :
              (c * x₀ + s * x₁) ^ 2 + (-s * x₀ + c * x₁) ^ 2 = x₀ ^ 2 + x₁ ^ 2 := by
            calc
              (c * x₀ + s * x₁) ^ 2 + (-s * x₀ + c * x₁) ^ 2
                = (c ^ 2 + s ^ 2) * (x₀ ^ 2 + x₁ ^ 2) := by ring
              _ = x₀ ^ 2 + x₁ ^ 2 := by rw [h1, one_mul]
          exact hcol (Real.cos β) (Real.sin β) (B 0 0) (B 1 0) (Real.cos_sq_add_sin_sq β)
        rw [hD00, hD10] at hsum
        exact ⟨by nlinarith [sq_nonneg (B 0 0), sq_nonneg (B 1 0)],
          by nlinarith [sq_nonneg (B 0 0), sq_nonneg (B 1 0)]⟩
      · exact hD01
    have hD_diag : D = Matrix.diagonal ![D 0 0, D 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hD01, hD10]
    refine ⟨U⁻¹, V⁻¹, D 0 0, D 1 1, ?_⟩
    have hV_mul : V⁻¹.1 * V.1 = 1 := by
      have hV := (Matrix.mem_specialOrthogonalGroup_iff.mp V.2).1
      rw [Matrix.mem_orthogonalGroup_iff'] at hV
      exact hV
    have hU_mul : U.1 * U⁻¹.1 = 1 := by
      have hU := (Matrix.mem_specialOrthogonalGroup_iff.mp U.2).1
      rw [Matrix.mem_orthogonalGroup_iff] at hU
      exact hU
    calc
      A = 1 * A * 1 := by rw [one_mul, mul_one]
      _ = (V⁻¹.1 * V.1) * A * (U.1 * U⁻¹.1) := by rw [hV_mul, hU_mul]
      _ = V⁻¹.1 * (V.1 * (A * U.1)) * U⁻¹.1 := by simp only [Matrix.mul_assoc]
      _ = V⁻¹.1 * D * U⁻¹.1 := rfl
      _ = V⁻¹.1 * Matrix.diagonal ![D 0 0, D 1 1] * U⁻¹.1 := by rw [← hD_diag]

/-- Every $2 \times 2$ real matrix with positive determinant admits an $\mathrm{SO}(2)$ singular
value decomposition $A = R_2 \mathrm{diag}(\sigma_1, \sigma_2) R_1$ with strictly positive singular
values $\sigma_1, \sigma_2 > 0$. -/
theorem exists_svd_so2_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 < A.det) :
    ∃ (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (σ₁ σ₂ : ℝ),
      0 < σ₁ ∧ 0 < σ₂ ∧ A = R₂.1 * Matrix.diagonal ![σ₁, σ₂] * R₁.1 := by
  obtain ⟨R₁, R₂, σ₁, σ₂, hsvd⟩ := exists_svd_so2 A
  have hdet_eq : A.det = σ₁ * σ₂ := by
    rw [hsvd, det_mul_so2_right, det_mul_so2_left, Matrix.det_diagonal]
    simp [Fin.prod_univ_two]
  have hprod : 0 < σ₁ * σ₂ := hdet_eq ▸ hdet
  rcases mul_pos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨R₁, R₂, σ₁, σ₂, h1, h2, hsvd⟩
  · let negOne : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
      ⟨-1, by
        rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
        simp⟩
    refine ⟨R₁, R₂ * negOne, -σ₁, -σ₂, neg_pos.mpr h1, neg_pos.mpr h2, ?_⟩
    have hdiag : negOne.1 * Matrix.diagonal ![-σ₁, -σ₂] = Matrix.diagonal ![σ₁, σ₂] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [negOne]
    calc
      A = R₂.1 * Matrix.diagonal ![σ₁, σ₂] * R₁.1 := hsvd
      _ = R₂.1 * (negOne.1 * Matrix.diagonal ![-σ₁, -σ₂]) * R₁.1 := by rw [hdiag]
      _ = (R₂ * negOne).1 * Matrix.diagonal ![-σ₁, -σ₂] * R₁.1 := by
        simp only [Submonoid.coe_mul, Matrix.mul_assoc]

/-- Singular-value formula $\frac{\sigma_1^2 + \sigma_2^2}{\sigma_1 \sigma_2} - 2 =
\frac{\sigma_1}{\sigma_2} + \frac{\sigma_2}{\sigma_1} - 2$ for shape distortion under an
$\mathrm{SO}(2)$ singular value decomposition. -/
theorem shapeDistortionReal_svd {A : Matrix (Fin 2) (Fin 2) ℝ}
    {R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ} {σ₁ σ₂ : ℝ}
    (hsvd : A = R₂.1 * Matrix.diagonal ![σ₁, σ₂] * R₁.1) (hdet : 0 < A.det) :
    shapeDistortionReal A = σ₁ / σ₂ + σ₂ / σ₁ - 2 := by
  have hfrob : frobeniusNormSq A = σ₁ ^ 2 + σ₂ ^ 2 := by
    rw [hsvd, frobeniusNormSq_mul_so2_right, frobeniusNormSq_mul_so2_left, frobeniusNormSq_diagonal]
  have hdet_eq : A.det = σ₁ * σ₂ := by
    rw [hsvd, det_mul_so2_right, det_mul_so2_left, Matrix.det_diagonal]
    simp [Fin.prod_univ_two]
  have hσ₁ : σ₁ ≠ 0 := by
    intro h0
    rw [hdet_eq, h0, zero_mul] at hdet
    exact lt_irrefl 0 hdet
  have hσ₂ : σ₂ ≠ 0 := by
    intro h0
    rw [hdet_eq, h0, mul_zero] at hdet
    exact lt_irrefl 0 hdet
  rw [shapeDistortionReal_def, hfrob, hdet_eq]
  field_simp [hσ₁, hσ₂]

private lemma convex_combo_identity (σ₁ a b x y : ℝ) (hab : a + b = 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hcomb : a * x + b * y ≠ 0) :
    a * (σ₁ / x + x / σ₁ - 2) + b * (σ₁ / y + y / σ₁ - 2) -
      (σ₁ / (a * x + b * y) + (a * x + b * y) / σ₁ - 2) =
    σ₁ * a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) := by
  have ha2 : a ^ 2 - a = -a * b := by linear_combination a * hab
  have hb2 : b ^ 2 - b = -a * b := by linear_combination b * hab
  have hnum :
      (a * y * (a * x + b * y) + b * x * (a * x + b * y) - x * y) = a * b * (x - y) ^ 2 := by
    calc
      a * y * (a * x + b * y) + b * x * (a * x + b * y) - x * y
        = a * y * (a * x + b * y) + b * x * (a * x + b * y) - (a + b) * x * y := by
          rw [hab, one_mul]
      _ = (a ^ 2 - a) * x * y + a * b * y ^ 2 + a * b * x ^ 2 + (b ^ 2 - b) * x * y := by ring
      _ = -a * b * x * y + a * b * y ^ 2 + a * b * x ^ 2 + -a * b * x * y := by rw [ha2, hb2]
      _ = a * b * (x - y) ^ 2 := by ring
  calc
    a * (σ₁ / x + x / σ₁ - 2) + b * (σ₁ / y + y / σ₁ - 2) -
        (σ₁ / (a * x + b * y) + (a * x + b * y) / σ₁ - 2)
      = σ₁ * (a / x + b / y - 1 / (a * x + b * y)) - 2 * (a + b - 1) := by ring
    _ = σ₁ * ((a * y * (a * x + b * y) + b * x * (a * x + b * y) - x * y) /
          (x * y * (a * x + b * y))) - 2 * (a + b - 1) := by
        field_simp [hx, hy, hcomb]
    _ = σ₁ * ((a * b * (x - y) ^ 2) / (x * y * (a * x + b * y))) - 2 * (1 - 1) := by
        rw [hnum, hab]
    _ = σ₁ * a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) := by ring

/-- For fixed $\sigma_1 > 0$, the distortion function
$\sigma_2 \mapsto \frac{\sigma_1}{\sigma_2} + \frac{\sigma_2}{\sigma_1} - 2$ is strictly convex
on $(0, \infty)$, preventing necking artifacts. -/
theorem strictConvexOn_singularValueDistortion {σ₁ : ℝ} (hσ₁ : 0 < σ₁) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun σ₂ : ℝ ↦ σ₁ / σ₂ + σ₂ / σ₁ - 2) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hcomb : 0 < a * x + b * y := add_pos (mul_pos ha hx0) (mul_pos hb hy0)
  simp only [smul_eq_mul]
  rw [← sub_pos, convex_combo_identity σ₁ a b x y hab hx0.ne' hy0.ne' hcomb.ne']
  have hxy2 : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  exact div_pos (mul_pos (mul_pos (mul_pos hσ₁ ha) hb) hxy2)
    (mul_pos (mul_pos hx0 hy0) hcomb)

/-- Symmetric strict convexity in the first singular value: for fixed $\sigma_2 > 0$,
$\sigma_1 \mapsto \frac{\sigma_1}{\sigma_2} + \frac{\sigma_2}{\sigma_1} - 2$ is strictly convex on
$(0, \infty)$. -/
theorem strictConvexOn_singularValueDistortion_left {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun σ₁ : ℝ ↦ σ₁ / σ₂ + σ₂ / σ₁ - 2) := by
  have hfn : (fun σ₁ : ℝ ↦ σ₁ / σ₂ + σ₂ / σ₁ - 2) = fun σ₁ : ℝ ↦ σ₂ / σ₁ + σ₁ / σ₂ - 2 := by
    ext σ₁
    ring
  rw [hfn]
  exact strictConvexOn_singularValueDistortion hσ₂

/-- Real-valued scale distortion $\frac{\det K}{s} + \frac{s}{\det K} - 2$ for intended scale $s$
on the orientation-preserving locus $\det K > 0$. -/
noncomputable def scaleDistortionReal (s : ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  K.det / s + s / K.det - 2

lemma scaleDistortionReal_def (s : ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    scaleDistortionReal s K = K.det / s + s / K.det - 2 := by
  unfold scaleDistortionReal; rfl

/-- Extended-real scale distortion, taking the value $\frac{\det K}{s} + \frac{s}{\det K} - 2$ when
$\det K > 0$ and $\infty$ otherwise. -/
noncomputable def scaleDistortion (s : ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ) : ENNReal := by
  classical
  exact if 0 < K.det then ENNReal.ofReal (scaleDistortionReal s K) else ⊤

lemma scaleDistortion_of_det_pos {s : ℝ} {K : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 < K.det) :
    scaleDistortion s K = ENNReal.ofReal (scaleDistortionReal s K) := by
  classical
  unfold scaleDistortion
  split_ifs
  rfl

lemma scaleDistortion_of_det_nonpos {s : ℝ} {K : Matrix (Fin 2) (Fin 2) ℝ} (hdet : K.det ≤ 0) :
    scaleDistortion s K = ⊤ := by
  classical
  unfold scaleDistortion
  split_ifs with h
  · exact absurd h (not_lt.mpr hdet)
  · rfl

/-- Scale distortion is nonnegative for $s > 0$ and $\det K > 0$. -/
theorem scaleDistortionReal_nonneg {s : ℝ} {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : 0 < s) (hdet : 0 < K.det) :
    0 ≤ scaleDistortionReal s K := by
  rw [scaleDistortionReal_def, sub_nonneg]
  have hsq : 0 ≤ (K.det - s) ^ 2 := sq_nonneg _
  have hdiv : K.det / s + s / K.det = (K.det ^ 2 + s ^ 2) / (s * K.det) := by
    field_simp [hs.ne', hdet.ne']
  rw [hdiv, le_div_iff₀ (mul_pos hs hdet)]
  linarith

/-- Scale distortion vanishes on $\{s > 0, \det K > 0\}$ if and only if $\det K = s$. -/
theorem scaleDistortionReal_eq_zero_iff {s : ℝ} {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : 0 < s) (hdet : 0 < K.det) :
    scaleDistortionReal s K = 0 ↔ K.det = s := by
  rw [scaleDistortionReal_def, sub_eq_zero]
  have hdiv : K.det / s + s / K.det = (K.det ^ 2 + s ^ 2) / (s * K.det) := by
    field_simp [hs.ne', hdet.ne']
  rw [hdiv, div_eq_iff (mul_pos hs hdet).ne']
  constructor
  · intro h
    have hsq : (K.det - s) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    rw [h]
    ring

@[simp]
lemma scaleDistortion_eq_top_iff {s : ℝ} {K : Matrix (Fin 2) (Fin 2) ℝ} :
    scaleDistortion s K = ⊤ ↔ K.det ≤ 0 := by
  classical
  by_cases hdet : 0 < K.det
  · simp [scaleDistortion_of_det_pos hdet, not_le.mpr hdet]
  · simp [scaleDistortion_of_det_nonpos (not_lt.mp hdet), not_lt.mp hdet]

/-- Extended-real scale distortion vanishes for $s > 0$ if and only if $\det K = s$. -/
theorem scaleDistortion_eq_zero_iff {s : ℝ} {K : Matrix (Fin 2) (Fin 2) ℝ} (hs : 0 < s) :
    scaleDistortion s K = 0 ↔ K.det = s := by
  constructor
  · intro h0
    have hdet : 0 < K.det := by
      by_contra hle
      have htop : scaleDistortion s K = ⊤ := scaleDistortion_of_det_nonpos (not_lt.mp hle)
      simp [htop] at h0
    rw [scaleDistortion_of_det_pos hdet, ENNReal.ofReal_eq_zero] at h0
    have hle0 : scaleDistortionReal s K = 0 :=
      le_antisymm h0 (scaleDistortionReal_nonneg hs hdet)
    exact (scaleDistortionReal_eq_zero_iff hs hdet).mp hle0
  · intro hdet_eq
    have hdet : 0 < K.det := hdet_eq ▸ hs
    rw [scaleDistortion_of_det_pos hdet,
      (scaleDistortionReal_eq_zero_iff hs hdet).mpr hdet_eq, ENNReal.ofReal_zero]

/-- Left invariance of scale distortion under $\mathrm{SO}(2)$. -/
theorem scaleDistortion_mul_so2_left (s : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (K : Matrix (Fin 2) (Fin 2) ℝ) :
    scaleDistortion s (R.1 * K) = scaleDistortion s K := by
  classical
  rw [scaleDistortion, scaleDistortion, scaleDistortionReal, scaleDistortionReal, det_mul_so2_left]

/-- Right invariance of scale distortion under $\mathrm{SO}(2)$. -/
theorem scaleDistortion_mul_so2_right (s : ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    scaleDistortion s (K * R.1) = scaleDistortion s K := by
  classical
  rw [scaleDistortion, scaleDistortion, scaleDistortionReal, scaleDistortionReal, det_mul_so2_right]

private lemma continuous_det2 : Continuous (fun K : Matrix (Fin 2) (Fin 2) ℝ ↦ K.det) :=
  continuous_id.matrix_det

private lemma continuous_frobeniusNormSq : Continuous frobeniusNormSq := by
  rw [funext frobeniusNormSq_def]
  exact ((((continuous_id.matrix_elem 0 0).pow 2).add ((continuous_id.matrix_elem 0 1).pow 2)).add
    ((continuous_id.matrix_elem 1 0).pow 2)).add ((continuous_id.matrix_elem 1 1).pow 2)

private lemma continuousAt_scaleDistortionReal {s : ℝ} {K₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < K₀.det) : ContinuousAt (scaleDistortionReal s) K₀ := by
  have hfn : scaleDistortionReal s =
      fun K : Matrix (Fin 2) (Fin 2) ℝ ↦ K.det * s⁻¹ + s * (K.det)⁻¹ - 2 := by
    ext K; simp [scaleDistortionReal_def, div_eq_mul_inv]
  rw [hfn]
  have hdet : ContinuousAt (fun K : Matrix (Fin 2) (Fin 2) ℝ ↦ K.det) K₀ :=
    continuous_det2.continuousAt
  exact ((hdet.mul continuousAt_const).add
    (continuousAt_const.mul (hdet.inv₀ hpos.ne'))).sub continuousAt_const

/-- For any positive intended scale $s > 0$, the extended-real scale distortion
`scaleDistortion s` is continuous into $[0, \infty]$ (`ENNReal`), including at singular and
flipped matrices where it equals $\infty$. -/
theorem continuous_scaleDistortion {s : ℝ} (hs : 0 < s) :
    Continuous (scaleDistortion s) := by
  rw [continuous_iff_continuousAt]
  intro K₀
  rcases lt_trichotomy 0 K₀.det with hpos | hzero | hneg
  · have hmem : {K : Matrix (Fin 2) (Fin 2) ℝ | 0 < K.det} ∈ nhds K₀ :=
      (isOpen_lt continuous_const continuous_det2).mem_nhds hpos
    have hreal : ContinuousAt (fun K : Matrix (Fin 2) (Fin 2) ℝ ↦
        ENNReal.ofReal (scaleDistortionReal s K)) K₀ :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_scaleDistortionReal hpos)
    exact hreal.congr (Filter.Eventually.mono hmem fun K hK ↦
      (scaleDistortion_of_det_pos hK).symm)
  · rw [ContinuousAt, scaleDistortion_of_det_nonpos hzero.symm.le,
      ENNReal.tendsto_nhds_top_iff_nat]
    intro n
    have hδ : 0 < s / ((n : ℝ) + 3) := div_pos hs (by positivity)
    have hev : ∀ᶠ K : Matrix (Fin 2) (Fin 2) ℝ in nhds K₀,
        K.det < s / ((n : ℝ) + 3) := by
      have ht := continuous_det2.tendsto K₀
      rw [← hzero] at ht
      exact ht.eventually (gt_mem_nhds hδ)
    filter_upwards [hev] with K hK
    by_cases hKpos : 0 < K.det
    · rw [scaleDistortion_of_det_pos hKpos]
      have hgt : (n : ℝ) < scaleDistortionReal s K := by
        rw [scaleDistortionReal_def]
        have hs_div : (n : ℝ) + 3 < s / K.det := by
          rw [lt_div_iff₀ hKpos]
          have hmul := (lt_div_iff₀ (show (0 : ℝ) < (n : ℝ) + 3 by positivity)).mp hK
          linarith
        have hnonneg : 0 ≤ K.det / s := div_nonneg hKpos.le hs.le
        linarith
      rw [← ENNReal.ofReal_natCast n]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Nat.cast_nonneg n) hgt)).mpr hgt
    · rw [scaleDistortion_of_det_nonpos (not_lt.mp hKpos)]
      exact ENNReal.natCast_lt_top n
  · have hmem : {K : Matrix (Fin 2) (Fin 2) ℝ | K.det < 0} ∈ nhds K₀ :=
      (isOpen_lt continuous_det2 continuous_const).mem_nhds hneg
    exact (continuousAt_const (y := (⊤ : ENNReal))).congr
      (Filter.Eventually.mono hmem fun K hK ↦ (scaleDistortion_of_det_nonpos hK.le).symm)

/-- When $w^{\mathrm{shape}} \ge 0$, $w^{\mathrm{scale}} > 0$, and $s > 0$, the weighted triangle
distortion $w^{\mathrm{shape}} d^{\mathrm{shape}}(K) + w^{\mathrm{scale}} d^{\mathrm{scale}}(s, K)$
is continuous into $[0, \infty]$ (`ENNReal`), preventing discontinuous jumps to $\infty$ as
$\det K \to 0^+$. -/
theorem continuous_shapeScaleDistortion {wShp wScl s : ℝ}
    (hwShp : 0 ≤ wShp) (hwScl : 0 < wScl) (hs : 0 < s) :
    Continuous (fun K : Matrix (Fin 2) (Fin 2) ℝ ↦
      ENNReal.ofReal wShp * shapeDistortion K + ENNReal.ofReal wScl * scaleDistortion s K) := by
  rw [continuous_iff_continuousAt]
  intro K₀
  by_cases hpos : 0 < K₀.det
  · have hmem : {K : Matrix (Fin 2) (Fin 2) ℝ | 0 < K.det} ∈ nhds K₀ :=
      (isOpen_lt continuous_const continuous_det2).mem_nhds hpos
    have hreal : ContinuousAt (fun K : Matrix (Fin 2) (Fin 2) ℝ ↦
        ENNReal.ofReal (wShp * shapeDistortionReal K + wScl * scaleDistortionReal s K)) K₀ := by
      refine ENNReal.continuous_ofReal.continuousAt.comp ?_
      have hshp : ContinuousAt shapeDistortionReal K₀ := by
        have hfn : shapeDistortionReal =
            fun K : Matrix (Fin 2) (Fin 2) ℝ ↦ frobeniusNormSq K * (K.det)⁻¹ - 2 := by
          ext K; simp [shapeDistortionReal_def, div_eq_mul_inv]
        rw [hfn]
        exact (continuous_frobeniusNormSq.continuousAt.mul
          (continuous_det2.continuousAt.inv₀ hpos.ne')).sub continuousAt_const
      exact (continuousAt_const.mul hshp).add
        (continuousAt_const.mul (continuousAt_scaleDistortionReal hpos))
    refine hreal.congr (Filter.Eventually.mono hmem fun K hK ↦ ?_)
    dsimp only
    rw [shapeDistortion_of_det_pos hK, scaleDistortion_of_det_pos hK,
      ← ENNReal.ofReal_mul hwShp, ← ENNReal.ofReal_mul hwScl.le,
      ← ENNReal.ofReal_add (mul_nonneg hwShp (shapeDistortionReal_nonneg hK))
        (mul_nonneg hwScl.le (scaleDistortionReal_nonneg hs hK))]
  · have hle : K₀.det ≤ 0 := not_lt.mp hpos
    have hval : ENNReal.ofReal wShp * shapeDistortion K₀ +
        ENNReal.ofReal wScl * scaleDistortion s K₀ = ⊤ := by
      rw [scaleDistortion_of_det_nonpos hle,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hwScl).ne', add_top]
    rw [ContinuousAt, hval]
    have hscl_lim : Filter.Tendsto (fun K : Matrix (Fin 2) (Fin 2) ℝ ↦
        ENNReal.ofReal wScl * scaleDistortion s K) (nhds K₀) (nhds ⊤) := by
      have h1 : Filter.Tendsto (scaleDistortion s) (nhds K₀) (nhds ⊤) := by
        have ht := (continuous_scaleDistortion hs).tendsto K₀
        rwa [scaleDistortion_of_det_nonpos hle] at ht
      have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal wScl) h1
        (Or.inl ENNReal.top_ne_zero)
      rwa [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hwScl).ne'] at h2
    exact tendsto_nhds_top_mono' hscl_lim fun K ↦ le_add_self

/-- Pure shape distortion `shapeDistortion` is NOT continuous at the zero matrix $0$, since
uniform positive scalings $t I_2$ ($t > 0$) have zero shape distortion while
$\mathrm{shapeDistortion}(0) = \infty$. -/
theorem not_continuousAt_shapeDistortion_zero :
    ¬ ContinuousAt shapeDistortion 0 := by
  intro hcont
  have hline : Filter.Tendsto (fun t : ℝ ↦ t • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont_smul : Continuous (fun t : ℝ ↦ t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
      continuous_id.smul continuous_const
    simpa using (hcont_smul.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_top : Filter.Tendsto (fun t : ℝ ↦ shapeDistortion (t • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ⊤) := by
    have h0 : shapeDistortion 0 = ⊤ := shapeDistortion_of_det_nonpos (by simp)
    rw [← h0]
    exact hcont.tendsto.comp hline
  have hlim_zero : Filter.Tendsto (fun t : ℝ ↦ shapeDistortion (t • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hev : (fun t : ℝ ↦ shapeDistortion (t • (1 : Matrix (Fin 2) (Fin 2) ℝ))) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hdet : 0 < (t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by simp [ht]
      rw [shapeDistortion_of_det_pos hdet, shapeDistortionReal_smul_one ht, ENNReal.ofReal_zero]
    exact tendsto_const_nhds.congr' hev.symm
  exact ENNReal.top_ne_zero (tendsto_nhds_unique hlim_top hlim_zero)

/-- Continuous linear map giving the differential of `Matrix.det` on $2 \times 2$ real matrices
at $K$. -/
def det2FDeriv (K : Fin 2 → Fin 2 → ℝ) : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ where
  toFun dK := K 1 1 * dK 0 0 - K 1 0 * dK 0 1 - K 0 1 * dK 1 0 + K 0 0 * dK 1 1
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring
  cont := by fun_prop

@[simp]
lemma det2FDeriv_apply (K dK : Fin 2 → Fin 2 → ℝ) :
    det2FDeriv K dK = K 1 1 * dK 0 0 - K 1 0 * dK 0 1 - K 0 1 * dK 1 0 + K 0 0 * dK 1 1 := by
  unfold det2FDeriv; rfl

private def matEntryCLM (i j : Fin 2) : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

/-- Fréchet derivative of $2 \times 2$ matrix determinant. -/
theorem hasFDerivAt_det2 (K : Fin 2 → Fin 2 → ℝ) :
    HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ (Matrix.of M).det) (det2FDeriv K) K := by
  have h00 : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ M 0 0) (matEntryCLM 0 0) K :=
    (matEntryCLM 0 0).hasFDerivAt
  have h01 : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ M 0 1) (matEntryCLM 0 1) K :=
    (matEntryCLM 0 1).hasFDerivAt
  have h10 : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ M 1 0) (matEntryCLM 1 0) K :=
    (matEntryCLM 1 0).hasFDerivAt
  have h11 : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ M 1 1) (matEntryCLM 1 1) K :=
    (matEntryCLM 1 1).hasFDerivAt
  have hdet_fun : (fun M : Fin 2 → Fin 2 → ℝ ↦ (Matrix.of M).det) =
      fun M ↦ M 0 0 * M 1 1 - M 0 1 * M 1 0 := funext fun M ↦ Matrix.det_fin_two (Matrix.of M)
  rw [hdet_fun]
  convert (h00.mul h11).sub (h01.mul h10) using 1
  ext dK
  simp [det2FDeriv_apply, matEntryCLM]
  ring

/-- Continuous linear map giving the differential of `frobeniusNormSq` at $K$. -/
def frobeniusNormSqFDeriv (K : Fin 2 → Fin 2 → ℝ) : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ where
  toFun dK := 2 * (K 0 0 * dK 0 0 + K 0 1 * dK 0 1 + K 1 0 * dK 1 0 + K 1 1 * dK 1 1)
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring
  cont := by fun_prop

@[simp]
lemma frobeniusNormSqFDeriv_apply (K dK : Fin 2 → Fin 2 → ℝ) :
    frobeniusNormSqFDeriv K dK =
      2 * (K 0 0 * dK 0 0 + K 0 1 * dK 0 1 + K 1 0 * dK 1 0 + K 1 1 * dK 1 1) := by
  unfold frobeniusNormSqFDeriv; rfl

/-- Fréchet derivative of `frobeniusNormSq`. -/
theorem hasFDerivAt_frobeniusNormSq (K : Fin 2 → Fin 2 → ℝ) :
    HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ frobeniusNormSq (Matrix.of M))
      (frobeniusNormSqFDeriv K) K := by
  have h00 : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ M 0 0) (matEntryCLM 0 0) K :=
    (matEntryCLM 0 0).hasFDerivAt
  have h01 : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ M 0 1) (matEntryCLM 0 1) K :=
    (matEntryCLM 0 1).hasFDerivAt
  have h10 : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ M 1 0) (matEntryCLM 1 0) K :=
    (matEntryCLM 1 0).hasFDerivAt
  have h11 : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ M 1 1) (matEntryCLM 1 1) K :=
    (matEntryCLM 1 1).hasFDerivAt
  have hf : (fun M : Fin 2 → Fin 2 → ℝ ↦ frobeniusNormSq (Matrix.of M)) =
      fun M : Fin 2 → Fin 2 → ℝ ↦ M 0 0 * M 0 0 + M 0 1 * M 0 1 +
        M 1 0 * M 1 0 + M 1 1 * M 1 1 := by
    ext M
    simp [frobeniusNormSq, sq]
  rw [hf]
  convert (((h00.mul h00).add (h01.mul h01)).add (h10.mul h10)).add (h11.mul h11) using 1
  ext dK
  simp [frobeniusNormSqFDeriv_apply, matEntryCLM]
  ring

/-- Differential of `shapeDistortionReal` at an invertible $2 \times 2$ matrix $K$. -/
noncomputable def shapeDistortionRealFDeriv (K : Fin 2 → Fin 2 → ℝ) :
    (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ :=
  ((Matrix.of K).det)⁻¹ • frobeniusNormSqFDeriv K -
    (frobeniusNormSq (Matrix.of K) / (Matrix.of K).det ^ 2) • det2FDeriv K

@[simp]
lemma shapeDistortionRealFDeriv_apply (K dK : Fin 2 → Fin 2 → ℝ) :
    shapeDistortionRealFDeriv K dK =
      ((Matrix.of K).det)⁻¹ * frobeniusNormSqFDeriv K dK -
        (frobeniusNormSq (Matrix.of K) / (Matrix.of K).det ^ 2) * det2FDeriv K dK := by
  unfold shapeDistortionRealFDeriv; rfl

/-- Fréchet derivative of `shapeDistortionReal` at any $K$ with $\det K \ne 0$. -/
theorem hasFDerivAt_shapeDistortionReal {K : Fin 2 → Fin 2 → ℝ} (hdet : (Matrix.of K).det ≠ 0) :
    HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ shapeDistortionReal (Matrix.of M))
      (shapeDistortionRealFDeriv K) K := by
  have hinv : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ ((Matrix.of M).det)⁻¹)
      ((-((Matrix.of K).det ^ 2)⁻¹) • det2FDeriv K) K :=
    (hasDerivAt_inv hdet).comp_hasFDerivAt K (hasFDerivAt_det2 K)
  have hprod := (hasFDerivAt_frobeniusNormSq K).mul hinv
  have hsub := hprod.sub (hasFDerivAt_const (2 : ℝ) K)
  have hfn : (((fun M : Fin 2 → Fin 2 → ℝ ↦ frobeniusNormSq (Matrix.of M)) *
      fun M : Fin 2 → Fin 2 → ℝ ↦ ((Matrix.of M).det)⁻¹) - fun _ ↦ (2 : ℝ)) =
      fun M ↦ shapeDistortionReal (Matrix.of M) := by
    ext M
    simp [shapeDistortionReal, div_eq_mul_inv]
  rw [hfn] at hsub
  convert hsub using 1
  ext dK
  simp only [shapeDistortionRealFDeriv_apply]
  change (Matrix.of K).det⁻¹ * frobeniusNormSqFDeriv K dK -
      frobeniusNormSq (Matrix.of K) / (Matrix.of K).det ^ 2 * det2FDeriv K dK =
    frobeniusNormSq (Matrix.of K) * (-((Matrix.of K).det ^ 2)⁻¹ * det2FDeriv K dK) +
      (Matrix.of K).det⁻¹ * frobeniusNormSqFDeriv K dK - 0
  field_simp [hdet]
  ring

/-- Differential of `scaleDistortionReal s` at an invertible $2 \times 2$ matrix $K$. -/
noncomputable def scaleDistortionRealFDeriv (s : ℝ) (K : Fin 2 → Fin 2 → ℝ) :
    (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ :=
  (s⁻¹ - s / (Matrix.of K).det ^ 2) • det2FDeriv K

@[simp]
lemma scaleDistortionRealFDeriv_apply (s : ℝ) (K dK : Fin 2 → Fin 2 → ℝ) :
    scaleDistortionRealFDeriv s K dK = (s⁻¹ - s / (Matrix.of K).det ^ 2) * det2FDeriv K dK := by
  unfold scaleDistortionRealFDeriv; rfl

/-- Fréchet derivative of `scaleDistortionReal s` at any $K$ with $\det K \ne 0$. -/
theorem hasFDerivAt_scaleDistortionReal (s : ℝ) {K : Fin 2 → Fin 2 → ℝ}
    (hdet : (Matrix.of K).det ≠ 0) :
    HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ scaleDistortionReal s (Matrix.of M))
      (scaleDistortionRealFDeriv s K) K := by
  have h1 : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ (Matrix.of M).det * s⁻¹)
      (s⁻¹ • det2FDeriv K) K := by
    simpa [mul_comm] using (hasFDerivAt_det2 K).const_mul s⁻¹
  have hinv : HasFDerivAt (fun M : Fin 2 → Fin 2 → ℝ ↦ ((Matrix.of M).det)⁻¹)
      ((-((Matrix.of K).det ^ 2)⁻¹) • det2FDeriv K) K :=
    (hasDerivAt_inv hdet).comp_hasFDerivAt K (hasFDerivAt_det2 K)
  have h2 := hinv.const_mul s
  have hsub := (h1.add h2).sub (hasFDerivAt_const (2 : ℝ) K)
  have hfn : (((fun M : Fin 2 → Fin 2 → ℝ ↦ (Matrix.of M).det * s⁻¹) +
      fun M : Fin 2 → Fin 2 → ℝ ↦ s * ((Matrix.of M).det)⁻¹) - fun _ ↦ (2 : ℝ)) =
      fun M ↦ scaleDistortionReal s (Matrix.of M) := by
    ext M
    simp [scaleDistortionReal, div_eq_mul_inv]
  rw [hfn] at hsub
  convert hsub using 1
  ext dK
  simp only [scaleDistortionRealFDeriv_apply]
  change (s⁻¹ - s / (Matrix.of K).det ^ 2) * det2FDeriv K dK =
    s⁻¹ * det2FDeriv K dK + s * (-((Matrix.of K).det ^ 2)⁻¹ * det2FDeriv K dK) - 0
  field_simp [hdet]
  ring

/-- First-order invariance of $\det K$ under an infinitesimal left rotation $dK = J K$ with
skew-symmetric $J$ ($J_{00} = 0$, $J_{11} = 0$, $J_{01} + J_{10} = 0$). -/
theorem det2FDeriv_skew_mul {J K : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ00 : J 0 0 = 0) (hJ11 : J 1 1 = 0) (hJskew : J 0 1 + J 1 0 = 0) :
    det2FDeriv K (J * K) = 0 := by
  rw [det2FDeriv_apply (K : Fin 2 → Fin 2 → ℝ)
    ((J * K : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → Fin 2 → ℝ)]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hJ00, hJ11, zero_mul, zero_add, add_zero]
  rw [eq_neg_of_add_eq_zero_left hJskew]
  ring

/-- First-order invariance of $\|K\|_F^2$ under an infinitesimal left rotation $dK = J K$ with
skew-symmetric $J$. -/
theorem frobeniusNormSqFDeriv_skew_mul {J K : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ00 : J 0 0 = 0) (hJ11 : J 1 1 = 0) (hJskew : J 0 1 + J 1 0 = 0) :
    frobeniusNormSqFDeriv K (J * K) = 0 := by
  rw [frobeniusNormSqFDeriv_apply (K : Fin 2 → Fin 2 → ℝ)
    ((J * K : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → Fin 2 → ℝ)]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hJ00, hJ11, zero_mul, zero_add, add_zero]
  linear_combination 2 * (K 0 0 * K 1 0 + K 0 1 * K 1 1) * hJskew

/-- First-order invariance of `shapeDistortionReal` under an infinitesimal tangent-frame rotation
$dK = J K$ with skew-symmetric $J$. -/
theorem shapeDistortionRealFDeriv_skew_mul {J K : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ00 : J 0 0 = 0) (hJ11 : J 1 1 = 0) (hJskew : J 0 1 + J 1 0 = 0) :
    shapeDistortionRealFDeriv K (J * K) = 0 := by
  rw [shapeDistortionRealFDeriv_apply (K : Fin 2 → Fin 2 → ℝ)
    ((J * K : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → Fin 2 → ℝ),
    frobeniusNormSqFDeriv_skew_mul hJ00 hJ11 hJskew,
    det2FDeriv_skew_mul hJ00 hJ11 hJskew, mul_zero, mul_zero, sub_self]

/-- First-order invariance of `scaleDistortionReal` under an infinitesimal tangent-frame rotation
$dK = J K$ with skew-symmetric $J$. -/
theorem scaleDistortionRealFDeriv_skew_mul (s : ℝ) {J K : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ00 : J 0 0 = 0) (hJ11 : J 1 1 = 0) (hJskew : J 0 1 + J 1 0 = 0) :
    scaleDistortionRealFDeriv s K (J * K) = 0 := by
  rw [scaleDistortionRealFDeriv_apply s (K : Fin 2 → Fin 2 → ℝ)
    ((J * K : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → Fin 2 → ℝ),
    det2FDeriv_skew_mul hJ00 hJ11 hJskew, mul_zero]

end Papers.arxiv_2411_17129
