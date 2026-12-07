module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Karolina Prawda,
   "Structured Pruning of Feedback Delay Networks", arXiv:2610.38768 (v1),
   https://arxiv.org/abs/2610.38768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Local Cayley Coordinates on the Orthogonal Group

This module formalizes the local Cayley parametrization used for joint unconstrained refinement
of orthogonal blocks in `arXiv:2610.38768v1` (Section III.C, Eq. (8)).

## Main declarations

* `Papers.«arxiv-2610.38768».skewSymmSubmodule` and `Papers.«arxiv-2610.38768».SkewSymmMatrix`:
  real `b × b` skew-symmetric matrices `Kᵀ = -K`.
* `Papers.«arxiv-2610.38768».skewSymmCoordEquiv`: linear equivalence between `SkewSymmMatrix b`
  and the `b * (b - 1) / 2` strictly upper-triangular coordinates.
* `Papers.«arxiv-2610.38768».isUnit_one_add_skewSymm`: invertibility of `I + K` for skew-symmetric
  `K`.
* `Papers.«arxiv-2610.38768».cayleyTransform` and `Papers.«arxiv-2610.38768».cayleyChart`: the
  Cayley transform `C(K) = (I + K)⁻¹ (I - K)` and local chart `W(K) = C(K) W₀` around `W₀ ∈ O(b)`.
* `Papers.«arxiv-2610.38768».cayleyTransform_mem_specialOrthogonalGroup`: `C(K) ∈ SO(b)`, so
  `W(K) ∈ O(b)` with `det W(K) = det W₀`.
* `Papers.«arxiv-2610.38768».cayleyChartEquiv`: bijection between `SkewSymmMatrix b` and the
  Cayley chart `{W ∈ O(b) | det W = det W₀ ∧ IsUnit (I + W W₀ᵀ)}`.
* `Papers.«arxiv-2610.38768».cayleyChart_not_surjective_of_two_le`: non-globality of the Cayley
  chart for `b ≥ 2` due to relative rotations `W W₀ᵀ` with eigenvalue `-1`.

## Source correspondence

* Section III.C (`\eqref{eq:cayley}`): `cayleyTransform`, `cayleyChart`,
  `skewSymmCoordEquiv`, `isUnit_one_add_skewSymm`, `cayleyTransform_mem_specialOrthogonalGroup`,
  `cayleyChartEquiv`, and `cayleyChart_not_surjective_of_two_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_38768

open scoped Matrix

/-- The real subspace of `b × b` skew-symmetric matrices `Kᵀ = -K` (the Lie algebra `𝔰𝔬(b)`). -/
def skewSymmSubmodule (b : ℕ) : Submodule ℝ (Matrix (Fin b) (Fin b) ℝ) where
  carrier := {K | Kᵀ = -K}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ = -(A + B)
    change Aᵀ = -A at hA
    change Bᵀ = -B at hB
    rw [Matrix.transpose_add, hA, hB, neg_add_rev, add_comm]
  smul_mem' c {A} hA := by
    change (c • A)ᵀ = -(c • A)
    change Aᵀ = -A at hA
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- Membership in `skewSymmSubmodule b` is skew-symmetry `Kᵀ = -K`. -/
@[simp]
theorem mem_skewSymmSubmodule_iff {b : ℕ} {K : Matrix (Fin b) (Fin b) ℝ} :
    K ∈ skewSymmSubmodule b ↔ Kᵀ = -K := Iff.rfl

/-- Real `b × b` skew-symmetric matrices `Kᵀ = -K`. -/
abbrev SkewSymmMatrix (b : ℕ) : Type :=
  skewSymmSubmodule b

/-- Strictly upper-triangular index pairs `(i, j)` with `i < j` in `Fin b`. -/
abbrev UpperTriIndex (b : ℕ) : Type :=
  {p : Fin b × Fin b // p.1 < p.2}

/-- Assemble a `b × b` skew-symmetric matrix from its `b(b - 1)/2` strictly upper-triangular
entries. -/
def skewSymmOfCoords {b : ℕ} (coords : UpperTriIndex b → ℝ) : SkewSymmMatrix b :=
  ⟨Matrix.of fun i j ↦
    if hij : i < j then coords ⟨(i, j), hij⟩
    else if hji : j < i then -coords ⟨(j, i), hji⟩
    else 0, by
    rw [mem_skewSymmSubmodule_iff]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    by_cases hij : i < j
    · have hji : ¬ j < i := not_lt_of_gt hij
      simp [hij, hji]
    · by_cases hji : j < i
      · simp [hij, hji]
      · simp [hij, hji]⟩

/-- Linear equivalence identifying `SkewSymmMatrix b` with `UpperTriIndex b → ℝ`. -/
def skewSymmCoordEquiv (b : ℕ) : SkewSymmMatrix b ≃ₗ[ℝ] (UpperTriIndex b → ℝ) where
  toFun K p := K.1 p.1.1 p.1.2
  invFun := skewSymmOfCoords
  left_inv K := by
    ext i j
    have hKsym : K.1ᵀ = -K.1 := mem_skewSymmSubmodule_iff.mp K.2
    simp only [skewSymmOfCoords, Matrix.of_apply]
    by_cases hij : i < j
    · simp [hij]
    · by_cases hji : j < i
      · have hK : K.1 i j = -K.1 j i := by
          have := congrFun (congrFun hKsym j) i
          simpa [Matrix.transpose_apply] using this
        simp [hij, hji, hK]
      · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        subst heq
        have hdiag : K.1 i i = 0 := by
          have := congrFun (congrFun hKsym i) i
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
          linarith
        simp [hdiag]
  right_inv coords := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [skewSymmOfCoords, hij]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The number of strictly upper-triangular coordinates of a `b × b` skew-symmetric matrix is
`b * (b - 1) / 2`. -/
theorem card_upperTriIndex (b : ℕ) : Fintype.card (UpperTriIndex b) = b * (b - 1) / 2 := by
  have h1 : Fintype.card (UpperTriIndex b) =
      (Finset.univ.filter fun p : Fin b × Fin b ↦ p.1 < p.2).card :=
    Fintype.card_subtype _
  rw [h1]
  have h2 : (Finset.univ.filter fun p : Fin b × Fin b ↦ p.1 < p.2).card =
      ∑ j : Fin b, (Finset.univ.filter fun i : Fin b ↦ i < j).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      simp only [Sigma.mk.injEq] at h
      obtain ⟨hj, hi⟩ := h
      subst hj
      obtain rfl := eq_of_heq hi
      rfl
    · intro ⟨j, i⟩ hji
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hji
      exact ⟨(i, j), by simp [hji], rfl⟩
  rw [h2]
  have h3 : ∀ j : Fin b, (Finset.univ.filter fun i : Fin b ↦ i < j).card = j.1 := by
    intro j
    rw [← Finset.card_range j.1]
    refine Finset.card_bij (fun (i : Fin b) _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k, lt_trans hk j.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
  simp_rw [h3]
  have hsum : (∑ j : Fin b, (j.1 : ℕ)) = ∑ k ∈ Finset.range b, k := by
    refine Finset.sum_bij (fun (j : Fin b) _ ↦ j.1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr j.2
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro k hk; rw [Finset.mem_range] at hk; exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum, Finset.sum_range_id]

/-- For a skew-symmetric matrix `K`, the quadratic form `x ⬝ᵥ (K *ᵥ x)` vanishes identically. -/
theorem dotProduct_skewSymm_mulVec_self {b : ℕ} {K : Matrix (Fin b) (Fin b) ℝ}
    (hK : Kᵀ = -K) (x : Fin b → ℝ) : dotProduct x (K *ᵥ x) = 0 := by
  have h1 : dotProduct x (K *ᵥ x) = dotProduct (Kᵀ *ᵥ x) x := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [hK, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm (K *ᵥ x) x] at h1
  linarith

/-- Every real eigenvalue of a skew-symmetric matrix is zero. -/
theorem real_eigenvalue_eq_zero_of_skewSymm {b : ℕ} {K : Matrix (Fin b) (Fin b) ℝ}
    (hK : Kᵀ = -K) {μ : ℝ} {v : Fin b → ℝ} (hv : v ≠ 0) (heig : K *ᵥ v = μ • v) : μ = 0 := by
  have h0 := dotProduct_skewSymm_mulVec_self hK v
  rw [heig, dotProduct_smul, smul_eq_mul] at h0
  have hv_norm : dotProduct v v ≠ 0 := by
    intro hvv
    apply hv
    ext i
    have hsum : ∑ j : Fin b, v j * v j = 0 := hvv
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin b)), 0 ≤ v j * v j :=
      fun j _ ↦ mul_self_nonneg _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  exact (mul_eq_zero.mp h0).resolve_right hv_norm

/-- Every complex eigenvalue of a real skew-symmetric matrix is purely imaginary (`μ.re = 0`). -/
theorem complex_eigenvalue_re_eq_zero_of_skewSymm {b : ℕ} {K : Matrix (Fin b) (Fin b) ℝ}
    (hK : Kᵀ = -K) {μ : ℂ} {v : Fin b → ℂ} (hv : v ≠ 0)
    (heig : K.map Complex.ofReal *ᵥ v = μ • v) : μ.re = 0 := by
  let vr : Fin b → ℝ := fun i ↦ (v i).re
  let vi : Fin b → ℝ := fun i ↦ (v i).im
  have hre_vec : K *ᵥ vr = μ.re • vr - μ.im • vi := by
    ext i
    have hi := congrFun heig i
    have hre := congrArg Complex.re hi
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply] at hre ⊢
    exact hre
  have him_vec : K *ᵥ vi = μ.im • vr + μ.re • vi := by
    ext i
    have hi := congrFun heig i
    have him := congrArg Complex.im hi
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Pi.smul_apply,
      smul_eq_mul, Pi.add_apply] at him ⊢
    linarith
  have h1 := dotProduct_skewSymm_mulVec_self hK vr
  have h2 := dotProduct_skewSymm_mulVec_self hK vi
  rw [hre_vec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
  rw [him_vec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h2
  rw [dotProduct_comm vi vr] at h2
  have hsum : μ.re * (dotProduct vr vr + dotProduct vi vi) = 0 := by linarith
  have hnorm : dotProduct vr vr + dotProduct vi vi ≠ 0 := by
    intro h0
    have hvr_nonneg : 0 ≤ dotProduct vr vr := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hvi_nonneg : 0 ≤ dotProduct vi vi := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hvr0 : dotProduct vr vr = 0 := by linarith
    have hvi0 : dotProduct vi vi = 0 := by linarith
    apply hv
    ext i
    apply Complex.ext
    · have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (vr j))).mp hvr0 i
        (Finset.mem_univ i)
      exact mul_self_eq_zero.mp this
    · have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (vi j))).mp hvi0 i
        (Finset.mem_univ i)
      exact mul_self_eq_zero.mp this
  exact (mul_eq_zero.mp hsum).resolve_right hnorm

/-- For any skew-symmetric `K`, `I + K` has trivial kernel. -/
theorem one_add_mulVec_injective_of_skewSymm {b : ℕ} {K : Matrix (Fin b) (Fin b) ℝ}
    (hK : Kᵀ = -K) : Function.Injective ((1 + K).mulVec) := by
  change Function.Injective (Matrix.mulVecLin (1 + K))
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.one_mulVec] at hx
  have hdot : dotProduct x (x + K *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
  rw [dotProduct_add, dotProduct_skewSymm_mulVec_self hK x, add_zero] at hdot
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (x j))).mp hdot i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

/-- For any skew-symmetric `K`, `I + K` is invertible (`IsUnit (1 + K)`). -/
theorem isUnit_one_add_skewSymm {b : ℕ} {K : Matrix (Fin b) (Fin b) ℝ} (hK : Kᵀ = -K) :
    IsUnit (1 + K) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (one_add_mulVec_injective_of_skewSymm hK (hv_eq.trans (Matrix.mulVec_zero _).symm))

/-- The Cayley transform `C(K) = (I + K)⁻¹ (I - K)` (Eq. (8)). -/
noncomputable def cayleyTransform {b : ℕ} (K : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin b) (Fin b) ℝ :=
  (1 + K)⁻¹ * (1 - K)

/-- Local Cayley coordinate chart `W(K) = C(K) W₀` centered at `W₀` (Eq. (8)). -/
noncomputable def cayleyChart {b : ℕ} (W₀ K : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin b) (Fin b) ℝ :=
  cayleyTransform K * W₀

/-- Definitional expansion of `cayleyTransform`. -/
theorem cayleyTransform_def {b : ℕ} (K : Matrix (Fin b) (Fin b) ℝ) :
    cayleyTransform K = (1 + K)⁻¹ * (1 - K) := rfl

/-- Definitional expansion of `cayleyChart`. -/
theorem cayleyChart_def {b : ℕ} (W₀ K : Matrix (Fin b) (Fin b) ℝ) :
    cayleyChart W₀ K = cayleyTransform K * W₀ := rfl

/-- At `K = 0`, the Cayley transform is the identity matrix. -/
@[simp]
theorem cayleyTransform_zero (b : ℕ) : cayleyTransform (0 : Matrix (Fin b) (Fin b) ℝ) = 1 := by
  simp [cayleyTransform]

/-- At `K = 0`, the Cayley chart evaluates to the base point `W₀`. -/
@[simp]
theorem cayleyChart_zero {b : ℕ} (W₀ : Matrix (Fin b) (Fin b) ℝ) :
    cayleyChart W₀ 0 = W₀ := by
  simp [cayleyChart]

private lemma one_add_comm_one_sub {b : ℕ} (K : Matrix (Fin b) (Fin b) ℝ) :
    (1 + K) * (1 - K) = (1 - K) * (1 + K) := by
  noncomm_ring

private lemma transpose_one_add_skewSymm {b : ℕ} {K : Matrix (Fin b) (Fin b) ℝ} (hK : Kᵀ = -K) :
    (1 + K)ᵀ = 1 - K := by
  rw [Matrix.transpose_add, Matrix.transpose_one, hK, sub_eq_add_neg]

private lemma transpose_one_sub_skewSymm {b : ℕ} {K : Matrix (Fin b) (Fin b) ℝ} (hK : Kᵀ = -K) :
    (1 - K)ᵀ = 1 + K := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, hK, sub_neg_eq_add]

/-- The Cayley transform `C(K)` of a skew-symmetric matrix is orthogonal (`C(K)ᵀ C(K) = I`). -/
theorem cayleyTransform_mem_orthogonalGroup {b : ℕ} {K : Matrix (Fin b) (Fin b) ℝ}
    (hK : Kᵀ = -K) : cayleyTransform K ∈ Matrix.orthogonalGroup (Fin b) ℝ := by
  have hunit : IsUnit (1 + K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_skewSymm hK)
  have hcomm : (1 + K)⁻¹ * (1 - K) = (1 - K) * (1 + K)⁻¹ := by
    calc (1 + K)⁻¹ * (1 - K)
        = (1 + K)⁻¹ * ((1 - K) * ((1 + K) * (1 + K)⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
      _ = (1 + K)⁻¹ * (((1 - K) * (1 + K)) * (1 + K)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (1 + K)⁻¹ * (((1 + K) * (1 - K)) * (1 + K)⁻¹) := by rw [one_add_comm_one_sub]
      _ = ((1 + K)⁻¹ * (1 + K)) * ((1 - K) * (1 + K)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (1 - K) * (1 + K)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  rw [Matrix.mem_orthogonalGroup_iff']
  calc (cayleyTransform K)ᵀ * cayleyTransform K
      = ((1 + K)⁻¹ * (1 - K))ᵀ * ((1 + K)⁻¹ * (1 - K)) := rfl
    _ = ((1 - K)ᵀ * (1 + K)⁻¹ᵀ) * ((1 + K)⁻¹ * (1 - K)) := by rw [Matrix.transpose_mul]
    _ = ((1 + K) * (1 + K)⁻¹ᵀ) * ((1 - K) * (1 + K)⁻¹) := by
        rw [transpose_one_sub_skewSymm hK, hcomm]
    _ = (1 + K) * ((1 + K)⁻¹ᵀ * (1 - K)) * (1 + K)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (1 + K) * ((1 + K)ᵀ⁻¹ * (1 + K)ᵀ) * (1 + K)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, transpose_one_add_skewSymm hK]
    _ = (1 + K) * 1 * (1 + K)⁻¹ := by
        have hunitT : IsUnit (1 + K)ᵀ.det := by rw [Matrix.det_transpose]; exact hunit
        rw [Matrix.nonsing_inv_mul _ hunitT]
    _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hunit]

/-- The Cayley transform `C(K)` of a skew-symmetric matrix has determinant `1`. -/
theorem cayleyTransform_det {b : ℕ} {K : Matrix (Fin b) (Fin b) ℝ} (hK : Kᵀ = -K) :
    (cayleyTransform K).det = 1 := by
  have hunit : IsUnit (1 + K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_skewSymm hK)
  rw [cayleyTransform_def, Matrix.det_mul, ← Matrix.det_transpose (1 - K),
    transpose_one_sub_skewSymm hK, Matrix.det_nonsing_inv_mul_det (A := 1 + K) hunit]

/-- The Cayley transform `C(K)` lies in the special orthogonal group `SO(b)`. -/
theorem cayleyTransform_mem_specialOrthogonalGroup {b : ℕ} {K : Matrix (Fin b) (Fin b) ℝ}
    (hK : Kᵀ = -K) : cayleyTransform K ∈ Matrix.specialOrthogonalGroup (Fin b) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨cayleyTransform_mem_orthogonalGroup hK, cayleyTransform_det hK⟩

/-- Applying the local Cayley chart around `W₀ ∈ O(b)` preserves orthogonality. -/
theorem cayleyChart_mem_orthogonalGroup {b : ℕ} {W₀ K : Matrix (Fin b) (Fin b) ℝ}
    (hW₀ : W₀ ∈ Matrix.orthogonalGroup (Fin b) ℝ) (hK : Kᵀ = -K) :
    cayleyChart W₀ K ∈ Matrix.orthogonalGroup (Fin b) ℝ :=
  Submonoid.mul_mem _ (cayleyTransform_mem_orthogonalGroup hK) hW₀

/-- Applying the local Cayley chart around `W₀` preserves the determinant sign `det W₀`. -/
theorem cayleyChart_det {b : ℕ} {W₀ K : Matrix (Fin b) (Fin b) ℝ} (hK : Kᵀ = -K) :
    (cayleyChart W₀ K).det = W₀.det := by
  rw [cayleyChart_def, Matrix.det_mul, cayleyTransform_det hK, one_mul]

/-- The inverse Cayley map `W ↦ (I - W W₀ᵀ)(I + W W₀ᵀ)⁻¹` on the chart domain. -/
noncomputable def cayleyChartInv {b : ℕ} (W₀ W : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin b) (Fin b) ℝ :=
  (1 - W * W₀ᵀ) * (1 + W * W₀ᵀ)⁻¹

/-- Identity `1 + C(K) = 2 • (1 + K)⁻¹` showing `1 + C(K)` is invertible. -/
theorem one_add_cayleyTransform_eq {b : ℕ} {K : Matrix (Fin b) (Fin b) ℝ} (hK : Kᵀ = -K) :
    1 + cayleyTransform K = (2 : ℝ) • (1 + K)⁻¹ := by
  have hunit : IsUnit (1 + K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_skewSymm hK)
  calc 1 + cayleyTransform K
      = (1 + K)⁻¹ * (1 + K) + (1 + K)⁻¹ * (1 - K) := by
        rw [Matrix.nonsing_inv_mul _ hunit, cayleyTransform_def]
    _ = (1 + K)⁻¹ * ((1 + K) + (1 - K)) := by rw [← Matrix.mul_add]
    _ = (1 + K)⁻¹ * ((2 : ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ)) := by
        congr 1
        ext i j
        simp [two_mul]
    _ = (2 : ℝ) • (1 + K)⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]

/-- For every `K` with `Kᵀ = -K`, `1 + W(K) W₀ᵀ` is invertible when `W₀ ∈ O(b)`. -/
theorem isUnit_one_add_cayleyChart_mul_transpose {b : ℕ} {W₀ K : Matrix (Fin b) (Fin b) ℝ}
    (hW₀ : W₀ ∈ Matrix.orthogonalGroup (Fin b) ℝ) (hK : Kᵀ = -K) :
    IsUnit (1 + cayleyChart W₀ K * W₀ᵀ) := by
  have hW₀' : W₀ * W₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hW₀
  have hrel : cayleyChart W₀ K * W₀ᵀ = cayleyTransform K := by
    rw [cayleyChart_def, Matrix.mul_assoc, hW₀', Matrix.mul_one]
  have hdetK : IsUnit (1 + K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_skewSymm hK)
  have hinvK : IsUnit (1 + K)⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact hdetK.inv
  rw [hrel, one_add_cayleyTransform_eq hK, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact IsUnit.mul (IsUnit.pow _ (Ne.isUnit (by norm_num)))
    ((Matrix.isUnit_iff_isUnit_det _).mp hinvK)

/-- If `Q ∈ O(b)` satisfies `IsUnit (1 + Q)`, then `(1 - Q)(1 + Q)⁻¹` is skew-symmetric. -/
theorem cayleyChartInv_skewSymm {b : ℕ} {W₀ W : Matrix (Fin b) (Fin b) ℝ}
    (hW₀ : W₀ ∈ Matrix.orthogonalGroup (Fin b) ℝ) (hW : W ∈ Matrix.orthogonalGroup (Fin b) ℝ)
    (hunit : IsUnit (1 + W * W₀ᵀ)) :
    (cayleyChartInv W₀ W)ᵀ = -cayleyChartInv W₀ W := by
  set Q := W * W₀ᵀ
  have hW₀' : W₀ᵀ * W₀ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hW₀
  have hW₁ : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hW
  have hW₂ : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hW
  have hQ1 : Qᵀ * Q = 1 := by
    dsimp only [Q]
    calc (W * W₀ᵀ)ᵀ * (W * W₀ᵀ)
        = W₀ * (Wᵀ * W) * W₀ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW₁, Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff _ _).mp hW₀]
  have hQ2 : Q * Qᵀ = 1 := by
    dsimp only [Q]
    calc (W * W₀ᵀ) * (W * W₀ᵀ)ᵀ
        = W * (W₀ᵀ * W₀) * Wᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW₀', Matrix.mul_one, hW₂]
  have hdet : IsUnit (1 + Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hdetT : IsUnit (1 + Q)ᵀ.det := by rw [Matrix.det_transpose]; exact hdet
  have h1 : (1 + Q)ᵀ * Q = 1 + Q := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul, hQ1, add_comm]
  have h2 : (1 - Q)ᵀ * Q = -(1 - Q) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul, hQ1, neg_sub]
  have h3 : (1 + Q)ᵀ⁻¹ * (1 + Q) = Q := by
    calc (1 + Q)ᵀ⁻¹ * (1 + Q)
        = (1 + Q)ᵀ⁻¹ * ((1 + Q)ᵀ * Q) := by rw [h1]
      _ = Q := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mul]
  calc (cayleyChartInv W₀ W)ᵀ
      = ((1 - Q) * (1 + Q)⁻¹)ᵀ := rfl
    _ = (1 + Q)⁻¹ᵀ * (1 - Q)ᵀ := by rw [Matrix.transpose_mul]
    _ = (1 + Q)ᵀ⁻¹ * ((1 - Q)ᵀ * (Q * Qᵀ)) := by
        rw [Matrix.transpose_nonsing_inv, hQ2, Matrix.mul_one]
    _ = ((1 + Q)ᵀ⁻¹ * ((1 - Q)ᵀ * Q)) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = ((1 + Q)ᵀ⁻¹ * (-(1 - Q))) * Qᵀ := by rw [h2]
    _ = -((1 + Q)ᵀ⁻¹ * ((1 - Q) * Qᵀ)) := by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -((1 + Q)ᵀ⁻¹ * ((1 + Q) * (1 - Q) * (1 + Q)⁻¹ * Qᵀ)) := by
        rw [one_add_comm_one_sub Q, Matrix.mul_assoc (1 - Q), Matrix.mul_nonsing_inv _ hdet,
          Matrix.mul_one]
    _ = -(((1 + Q)ᵀ⁻¹ * (1 + Q)) * ((1 - Q) * (1 + Q)⁻¹) * Qᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = -(Q * ((1 - Q) * (1 + Q)⁻¹) * Qᵀ) := by rw [h3]
    _ = -((Q * (1 - Q)) * (1 + Q)⁻¹ * Qᵀ) := by simp only [Matrix.mul_assoc]
    _ = -(((1 - Q) * Q) * (1 + Q)⁻¹ * Qᵀ) := by
        have : Q * (1 - Q) = (1 - Q) * Q := by noncomm_ring
        rw [this]
    _ = -((1 - Q) * (Q * (1 + Q)⁻¹ * Qᵀ)) := by simp only [Matrix.mul_assoc]
    _ = -((1 - Q) * (1 + Q)⁻¹) := by
        congr 2
        calc Q * (1 + Q)⁻¹ * Qᵀ
            = ((1 + Q)⁻¹ * ((1 + Q) * Q)) * (1 + Q)⁻¹ * Qᵀ := by
              rw [← Matrix.mul_assoc (1 + Q)⁻¹ (1 + Q), Matrix.nonsing_inv_mul _ hdet,
                Matrix.one_mul]
          _ = (1 + Q)⁻¹ * (Q * (1 + Q)) * (1 + Q)⁻¹ * Qᵀ := by
              have : (1 + Q) * Q = Q * (1 + Q) := by noncomm_ring
              rw [this]
          _ = (1 + Q)⁻¹ * (Q * ((1 + Q) * (1 + Q)⁻¹)) * Qᵀ := by simp only [Matrix.mul_assoc]
          _ = (1 + Q)⁻¹ * (Q * Qᵀ) := by
              rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.mul_assoc]
          _ = (1 + Q)⁻¹ := by rw [hQ2, Matrix.mul_one]

/-- Left inverse of `cayleyChart` on skew-symmetric matrices. -/
theorem cayleyChartInv_cayleyChart {b : ℕ} {W₀ K : Matrix (Fin b) (Fin b) ℝ}
    (hW₀ : W₀ ∈ Matrix.orthogonalGroup (Fin b) ℝ) (hK : Kᵀ = -K) :
    cayleyChartInv W₀ (cayleyChart W₀ K) = K := by
  have hW₀' : W₀ * W₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hW₀
  have hrel : cayleyChart W₀ K * W₀ᵀ = cayleyTransform K := by
    rw [cayleyChart_def, Matrix.mul_assoc, hW₀', Matrix.mul_one]
  have hunitK : IsUnit (1 + K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_skewSymm hK)
  have h1 : (1 - cayleyTransform K) * (1 + K) = (2 : ℝ) • K := by
    calc (1 - cayleyTransform K) * (1 + K)
        = (1 + K) - ((1 + K)⁻¹ * (1 - K)) * (1 + K) := by
          rw [Matrix.sub_mul, Matrix.one_mul, cayleyTransform_def]
      _ = (1 + K) - (1 + K)⁻¹ * ((1 + K) * (1 - K)) := by
          rw [Matrix.mul_assoc, one_add_comm_one_sub]
      _ = (1 + K) - (1 - K) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunitK, Matrix.one_mul]
      _ = (2 : ℝ) • K := by
          ext i j
          simp [two_mul]
  have h2 : (1 + cayleyTransform K) * (1 + K) = (2 : ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ) := by
    rw [one_add_cayleyTransform_eq hK, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hunitK]
  have hinv2 : ((2 : ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ))⁻¹ =
      ((2 : ℝ)⁻¹) • (1 : Matrix (Fin b) (Fin b) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num
  rw [cayleyChartInv, hrel]
  calc (1 - cayleyTransform K) * (1 + cayleyTransform K)⁻¹
      = ((1 - cayleyTransform K) * ((1 + K) * (1 + K)⁻¹)) * (1 + cayleyTransform K)⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hunitK, Matrix.mul_one]
    _ = ((2 : ℝ) • K) * ((1 + K)⁻¹ * (1 + cayleyTransform K)⁻¹) := by
        rw [← Matrix.mul_assoc (1 - cayleyTransform K), h1, Matrix.mul_assoc]
    _ = ((2 : ℝ) • K) * ((1 + cayleyTransform K) * (1 + K))⁻¹ := by
        rw [Matrix.mul_inv_rev]
    _ = ((2 : ℝ) • K) * ((2 : ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ))⁻¹ := by rw [h2]
    _ = K := by
        rw [hinv2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
        norm_num

/-- Right inverse of `cayleyChart` on `{W ∈ O(b) | IsUnit (1 + W W₀ᵀ)}`. -/
theorem cayleyChart_cayleyChartInv {b : ℕ} {W₀ W : Matrix (Fin b) (Fin b) ℝ}
    (hW₀ : W₀ ∈ Matrix.orthogonalGroup (Fin b) ℝ) (hunit : IsUnit (1 + W * W₀ᵀ)) :
    cayleyChart W₀ (cayleyChartInv W₀ W) = W := by
  set Q := W * W₀ᵀ
  have hW₀' : W₀ᵀ * W₀ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hW₀
  have hdetQ : IsUnit (1 + Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have h1 : (1 + cayleyChartInv W₀ W) * (1 + Q) = (2 : ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ) := by
    rw [cayleyChartInv, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdetQ, Matrix.mul_one]
    dsimp only [Q]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h2 : (1 - cayleyChartInv W₀ W) * (1 + Q) = (2 : ℝ) • Q := by
    rw [cayleyChartInv, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdetQ, Matrix.mul_one]
    dsimp only [Q]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h3 : cayleyTransform (cayleyChartInv W₀ W) = Q := by
    have hunit1K : IsUnit (1 + cayleyChartInv W₀ W).det := by
      have hdet2 : IsUnit ((2 : ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ)).det := by
        rw [Matrix.det_smul, Matrix.det_one, mul_one]
        exact IsUnit.pow _ (Ne.isUnit (by norm_num))
      rw [← h1, Matrix.det_mul] at hdet2
      exact isUnit_of_mul_isUnit_left hdet2
    calc cayleyTransform (cayleyChartInv W₀ W)
        = (1 + cayleyChartInv W₀ W)⁻¹ * ((1 - cayleyChartInv W₀ W) * ((1 + Q) * (1 + Q)⁻¹)) := by
          rw [cayleyTransform_def, Matrix.mul_nonsing_inv _ hdetQ, Matrix.mul_one]
      _ = (1 + cayleyChartInv W₀ W)⁻¹ * (((2 : ℝ) • Q) * (1 + Q)⁻¹) := by
          rw [← Matrix.mul_assoc (1 - cayleyChartInv W₀ W), h2]
      _ = (((1 + cayleyChartInv W₀ W)⁻¹ * ((2 : ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ))) * Q) *
            (1 + Q)⁻¹ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_assoc]
          simp only [Q, Matrix.mul_assoc]
      _ = (((1 + cayleyChartInv W₀ W)⁻¹ * ((1 + cayleyChartInv W₀ W) * (1 + Q))) * Q) *
            (1 + Q)⁻¹ := by
          rw [← h1]
      _ = ((1 + Q) * Q) * (1 + Q)⁻¹ := by
          rw [← Matrix.mul_assoc (1 + cayleyChartInv W₀ W)⁻¹,
            Matrix.nonsing_inv_mul _ hunit1K, Matrix.one_mul]
      _ = Q * ((1 + Q) * (1 + Q)⁻¹) := by
          have : (1 + Q) * Q = Q * (1 + Q) := by noncomm_ring
          rw [this, Matrix.mul_assoc]
      _ = Q := by rw [Matrix.mul_nonsing_inv _ hdetQ, Matrix.mul_one]
  rw [cayleyChart_def, h3]
  dsimp only [Q]
  rw [Matrix.mul_assoc, hW₀', Matrix.mul_one]

/-- The local Cayley chart around `W₀ ∈ O(b)` is a bijection between `SkewSymmMatrix b` and the
open neighborhood `{W ∈ O(b) | det W = det W₀ ∧ IsUnit (1 + W W₀ᵀ)}` (Section III.C). -/
noncomputable def cayleyChartEquiv {b : ℕ} (W₀ : Matrix.orthogonalGroup (Fin b) ℝ) :
    SkewSymmMatrix b ≃
      {W : Matrix.orthogonalGroup (Fin b) ℝ //
        (W : Matrix (Fin b) (Fin b) ℝ).det = (W₀ : Matrix (Fin b) (Fin b) ℝ).det ∧
        IsUnit (1 + (W : Matrix (Fin b) (Fin b) ℝ) * (W₀ : Matrix (Fin b) (Fin b) ℝ)ᵀ)} where
  toFun K :=
    ⟨⟨cayleyChart W₀.1 K.1,
        cayleyChart_mem_orthogonalGroup W₀.2 (mem_skewSymmSubmodule_iff.mp K.2)⟩,
      cayleyChart_det (mem_skewSymmSubmodule_iff.mp K.2),
      isUnit_one_add_cayleyChart_mul_transpose W₀.2 (mem_skewSymmSubmodule_iff.mp K.2)⟩
  invFun W :=
    ⟨cayleyChartInv W₀.1 W.1.1,
      mem_skewSymmSubmodule_iff.mpr (cayleyChartInv_skewSymm W₀.2 W.1.2 W.2.2)⟩
  left_inv K := Subtype.ext (cayleyChartInv_cayleyChart W₀.2 (mem_skewSymmSubmodule_iff.mp K.2))
  right_inv W := Subtype.ext (Subtype.ext (cayleyChart_cayleyChartInv W₀.2 W.2.2))

/-- For `b ≥ 2`, the Cayley chart centered at `W₀ ∈ O(b)` is not a global parametrization of the
connected component `{W ∈ O(b) | det W = det W₀}`: any relative rotation `W W₀ᵀ` with eigenvalue
`-1` (such as `diag(-1, -1, 1, ..., 1)`) is omitted (Section III.C). -/
theorem cayleyChart_not_surjective_of_two_le {b : ℕ} (hb : 2 ≤ b)
    (W₀ : Matrix.orthogonalGroup (Fin b) ℝ) :
    ∃ W : Matrix.orthogonalGroup (Fin b) ℝ,
      (W : Matrix (Fin b) (Fin b) ℝ).det = (W₀ : Matrix (Fin b) (Fin b) ℝ).det ∧
      ∀ K : SkewSymmMatrix b, cayleyChart W₀.1 K.1 ≠ W.1 := by
  let i0 : Fin b := ⟨0, lt_of_lt_of_le (by norm_num) hb⟩
  let i1 : Fin b := ⟨1, lt_of_lt_of_le (by norm_num) hb⟩
  let d : Fin b → ℝ := fun i ↦ if i.1 < 2 then -1 else 1
  let J : Matrix (Fin b) (Fin b) ℝ := Matrix.diagonal d
  have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin b) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    ext i
    dsimp [d]
    split_ifs <;> norm_num
  have hJ_det : J.det = 1 := by
    rw [Matrix.det_diagonal]
    have h01 : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      simp [i0, i1] at this
    have hsplit : (∏ i : Fin b, d i) =
        d i0 * (d i1 * ∏ i ∈ (Finset.univ.erase i0).erase i1, d i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
      congr 1
      exact (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)).symm
    rw [hsplit]
    have hprod1 : ∏ i ∈ (Finset.univ.erase i0).erase i1, d i = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have hge2 : ¬ i.1 < 2 := by
        intro hlt
        interval_cases h : i.1
        · exact hi.2 (Fin.ext h)
        · exact hi.1 (Fin.ext h)
      dsimp [d]
      rw [ite_eq_right]
      intro hlt
      exact absurd hlt hge2
    rw [hprod1]
    simp [d, i0, i1]
  refine ⟨⟨J * W₀.1, Submonoid.mul_mem _ hJ_orth W₀.2⟩, ?_, ?_⟩
  · simp [Matrix.det_mul, hJ_det]
  · intro K hK
    have hunit := isUnit_one_add_cayleyChart_mul_transpose W₀.2 (mem_skewSymmSubmodule_iff.mp K.2)
    have hW₀' : W₀.1 * W₀.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp W₀.2
    rw [hK, Matrix.mul_assoc, hW₀', Matrix.mul_one] at hunit
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hzero : (1 + J).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero i0 fun j ↦ ?_
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, J, d, i0]
      split_ifs with h0j hlt
      · norm_num
      · exact absurd (by norm_num : (0 : ℕ) < 2) hlt
      · norm_num
    rw [hzero] at hdet
    exact not_isUnit_zero hdet

end Papers.arxiv_2610_38768
