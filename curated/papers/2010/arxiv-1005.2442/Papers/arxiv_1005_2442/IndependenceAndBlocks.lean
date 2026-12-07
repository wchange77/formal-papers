module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilin Mo and Bruno Sinopoli, "Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations", arXiv:1005.2442 (v1), https://arxiv.org/abs/1005.2442v1. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_1005_2442.LinearEstimator

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Parameter Independence, Subsystem Block Lower Bounds, and Spectral Relaxation

Properties of the normalized critical arrival probability for intermittent Kalman filtering from
Yilin Mo and Bruno Sinopoli, *Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations* (`arXiv:1005.2442v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1005_2442`:

- **Parameter independence & similarity invariance**: `posDef_exists_bounds_smul_one`,
  `isExpectedRiccatiBounded_iff_normalized`,
  `isExpectedRiccatiBounded_forall_posSemidef_iff_normalized`,
  `criticalArrivalProb_eq_normalizedCriticalProb`,
  `uniformCriticalArrivalProb_eq_normalizedCriticalProb`, `theorem_independent`,
  `normalizedCriticalProb_conj`, `normalizedCriticalProb_map_ofReal`,
  `normalizedCriticalProb_eq_diagonal_of_isComplexDiagonalizable`.
- **Subsystem block lower bound**: `intermittentRiccati_block_le`,
  `isExpectedRiccatiBounded_block_of_isExpectedRiccatiBounded`,
  `normalizedCriticalProb_block_le_of_nonempty`, `theorem_criticalfunction`.
- **Reindexing, radial monotonicity, stable-mode elimination, and spectral relaxation**:
  `isExpectedRiccatiBounded_submatrix_equiv`, `normalizedCriticalProb_submatrix_equiv`,
  `intermittentKalmanStep_smul_A_mono`, `normalizedCriticalProb_smul_le_of_nonempty`,
  `monotoneOn_normalizedCriticalProb_smul`,
  `monotoneOn_normalizedCriticalProb_smul_of_isComplexDetectable`,
  `isExpectedRiccatiBounded_elim_stable`, `normalizedCriticalProb_elim_stable`,
  `isObservable_block_of_isComplexDetectable`, `theorem_relaxation`,
  `theorem_relaxation_diag_blocks`.

## Source correspondence

`journal2009kalman.tex`:
- `\label{theorem:independent}` (lines 119–122 & 207–231):
  `isExpectedRiccatiBounded_iff_normalized`, `criticalArrivalProb_eq_normalizedCriticalProb`,
  `uniformCriticalArrivalProb_eq_normalizedCriticalProb`, `theorem_independent`,
  `normalizedCriticalProb_conj`,
  `normalizedCriticalProb_eq_diagonal_of_isComplexDiagonalizable`.
- `\label{theorem:criticalfunction}` (lines 137–144 & 234–296): `intermittentRiccati_block_le`,
  `isExpectedRiccatiBounded_block_of_isExpectedRiccatiBounded`, `theorem_criticalfunction`.
- `\label{theorem:relaxation}` (lines 329–336 & 789–904): `intermittentKalmanStep_smul_A_mono`,
  `normalizedCriticalProb_elim_stable`, `theorem_relaxation`, `theorem_relaxation_diag_blocks`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder Topology

/-! ### 1. Positive-Definite Scalar Sandwich, Parameter Independence, and Similarity Invariance -/

private lemma ofReal_nonneg_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 ≤ r) :
    (0 : 𝕜) ≤ (r : 𝕜) := by
  rw [RCLike.nonneg_iff]; exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

private lemma ofReal_pos_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 < r) :
    (0 : 𝕜) < (r : 𝕜) := by
  rw [RCLike.pos_iff]; exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

private lemma posDef_re_trace_pos {n 𝕜 : Type*} [Fintype n] [Nonempty n] [RCLike 𝕜]
    {M : Matrix n n 𝕜} (hM : M.PosDef) : 0 < RCLike.re M.trace := by
  classical
  have hdiag : ∀ i : n, 0 < RCLike.re (M i i) := fun i ↦ by
    let ei : n → 𝕜 := Pi.single i 1
    have hei : ei ≠ 0 := fun h ↦ by simpa [ei] using congrFun h i
    have hpos := hM.dotProduct_mulVec_pos hei
    rw [show star ei ⬝ᵥ (M *ᵥ ei) = M i i by
      simp [ei, dotProduct, Matrix.mulVec, Pi.single_apply], RCLike.pos_iff] at hpos
    exact hpos.1
  rw [Matrix.trace, map_sum]; obtain ⟨i₀⟩ := ‹Nonempty n›
  exact Finset.sum_pos (fun i _ ↦ hdiag i) ⟨i₀, Finset.mem_univ i₀⟩

/-- Every positive-definite matrix `M` over `[RCLike 𝕜]` is sandwiched between positive scalar
multiples of the identity matrix `(α_lo : 𝕜) • 1 ≤ M ≤ (α_hi : 𝕜) • 1`. -/
theorem posDef_exists_bounds_smul_one {n 𝕜 : Type*} [Finite n] [DecidableEq n] [RCLike 𝕜]
    {M : Matrix n n 𝕜} (hM : M.PosDef) :
    ∃ α_lo > (0 : ℝ), ∃ α_hi > (0 : ℝ),
      (α_lo : 𝕜) • (1 : Matrix n n 𝕜) ≤ M ∧ M ≤ (α_hi : 𝕜) • (1 : Matrix n n 𝕜) := by
  have := Fintype.ofFinite n
  by_cases hn : Nonempty n
  · have htr_pos := posDef_re_trace_pos hM
    have htr_inv_pos := posDef_re_trace_pos hM.inv
    have hlo_inv := inv_le_inv_of_posDef hM.inv (posSemidef_le_re_trace_smul_one hM.inv.posSemidef)
    have hMii : (M⁻¹)⁻¹ = M := nonsing_inv_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM.isUnit)
    have hsmul_inv : ((RCLike.re (M⁻¹).trace : 𝕜) • (1 : Matrix n n 𝕜))⁻¹ =
        (((RCLike.re (M⁻¹).trace)⁻¹ : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) := by
      refine Matrix.inv_eq_right_inv ?_
      have hne : (RCLike.re (M⁻¹).trace : 𝕜) ≠ 0 := by
        simpa [map_eq_zero] using htr_inv_pos.ne'
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, RCLike.ofReal_inv,
        mul_inv_cancel₀ hne, one_smul]
    rw [hMii, hsmul_inv] at hlo_inv
    exact ⟨(RCLike.re (M⁻¹).trace)⁻¹, inv_pos.mpr htr_inv_pos, RCLike.re M.trace, htr_pos,
      hlo_inv, posSemidef_le_re_trace_smul_one hM.posSemidef⟩
  · have : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_, ?_⟩ <;>
      rw [Subsingleton.elim (((1 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)) M]

private lemma smul_one_le_smul_one_of_le {n 𝕜 : Type*} [DecidableEq n] [RCLike 𝕜]
    {a b : ℝ} (hab : a ≤ b) :
    (a : 𝕜) • (1 : Matrix n n 𝕜) ≤ (b : 𝕜) • (1 : Matrix n n 𝕜) := by
  rw [le_iff, ← sub_smul, ← RCLike.ofReal_sub]
  exact PosSemidef.one.smul (ofReal_nonneg_rclike (sub_nonneg.mpr hab))

section ParameterIndependence
variable {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [RCLike 𝕜]

/-- Boundedness of the expected intermittent Riccati sequence at arrival probability `p` is
independent of positive-definite noise/initial covariances `Q, S₀, R`. -/
theorem isExpectedRiccatiBounded_iff_normalized (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsExpectedRiccatiBounded A C Q S₀ R p ↔ IsExpectedRiccatiBounded A C 1 1 1 p := by
  obtain ⟨q_lo, hq_lo, q_hi, hq_hi, hQ_lo, hQ_hi⟩ := posDef_exists_bounds_smul_one hQ
  obtain ⟨s_lo, hs_lo, s_hi, _, hS_lo, hS_hi⟩ := posDef_exists_bounds_smul_one hS₀
  obtain ⟨r_lo, hr_lo, r_hi, _, hR_lo, hR_hi⟩ := posDef_exists_bounds_smul_one hR
  let α_lo := min q_lo (min s_lo r_lo); let α_hi := max q_hi (max s_hi r_hi)
  have hα_lo : 0 < α_lo := lt_min hq_lo (lt_min hs_lo hr_lo)
  have hα_hi : 0 < α_hi := lt_max_of_lt_left hq_hi
  have hα_lo_n : ((α_lo : 𝕜) • (1 : Matrix n n 𝕜)).PosDef :=
    PosDef.one.smul (ofReal_pos_rclike hα_lo)
  have hα_lo_m : ((α_lo : 𝕜) • (1 : Matrix m m 𝕜)).PosDef :=
    PosDef.one.smul (ofReal_pos_rclike hα_lo)
  refine ⟨fun hbdd ↦ (isExpectedRiccatiBounded_smul A C 1 1 1 hα_lo p).mp
      (isExpectedRiccatiBounded_mono_params A C hα_lo_n.posSemidef
        ((smul_one_le_smul_one_of_le ((min_le_right _ _).trans (min_le_left _ _))).trans hS_lo)
        hα_lo_n.posSemidef ((smul_one_le_smul_one_of_le (min_le_left _ _)).trans hQ_lo)
        hα_lo_m ((smul_one_le_smul_one_of_le
          ((min_le_right _ _).trans (min_le_right _ _))).trans hR_lo) hp hbdd),
    fun hbdd ↦ isExpectedRiccatiBounded_mono_params A C hS₀.posSemidef
      (hS_hi.trans (smul_one_le_smul_one_of_le ((le_max_left _ _).trans (le_max_right _ _))))
      hQ.posSemidef (hQ_hi.trans (smul_one_le_smul_one_of_le (le_max_left _ _)))
      hR (hR_hi.trans (smul_one_le_smul_one_of_le ((le_max_right _ _).trans (le_max_right _ _))))
      hp ((isExpectedRiccatiBounded_smul A C 1 1 1 hα_hi p).mpr hbdd)⟩

/-- Uniform expected Riccati boundedness over all positive-semidefinite initial covariances `P₀`
is equivalent to boundedness from normalized parameters `(1, 1, 1)`. -/
theorem isExpectedRiccatiBounded_forall_posSemidef_iff_normalized (A : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosDef) (hR : R.PosDef)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (∀ P₀ : Matrix n n 𝕜, P₀.PosSemidef → IsExpectedRiccatiBounded A C Q P₀ R p) ↔
      IsExpectedRiccatiBounded A C 1 1 1 p := by
  refine ⟨fun h ↦ (isExpectedRiccatiBounded_iff_normalized A C hQ PosDef.one hR hp).mp
    (h 1 PosDef.one.posSemidef), fun h1 P₀ hP₀ ↦ ?_⟩
  let t : ℝ := max 1 (RCLike.re P₀.trace)
  have ht_pd : ((t : 𝕜) • (1 : Matrix n n 𝕜)).PosDef :=
    PosDef.one.smul (ofReal_pos_rclike (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  exact isExpectedRiccatiBounded_mono_params A C hP₀
    ((posSemidef_le_re_trace_smul_one hP₀).trans (smul_one_le_smul_one_of_le (le_max_right _ _)))
    hQ.posSemidef le_rfl hR le_rfl hp
    ((isExpectedRiccatiBounded_iff_normalized A C hQ ht_pd hR hp).mpr h1)

/-- For any positive-definite covariances `Q`, `S₀`, and `R`,
`criticalArrivalProb A C Q S₀ R = normalizedCriticalProb A C`. -/
theorem criticalArrivalProb_eq_normalizedCriticalProb (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosDef) (hS₀ : S₀.PosDef)
    (hR : R.PosDef) : criticalArrivalProb A C Q S₀ R = normalizedCriticalProb A C := by
  rw [criticalArrivalProb_def, normalizedCriticalProb_def, criticalArrivalProb_def]
  congr 1; ext p; exact and_congr_right fun hp ↦
    isExpectedRiccatiBounded_iff_normalized A C hQ hS₀ hR hp

/-- For any positive-definite noise covariances `Q` and `R`,
`uniformCriticalArrivalProb A C Q R = normalizedCriticalProb A C`. -/
theorem uniformCriticalArrivalProb_eq_normalizedCriticalProb (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosDef) (hR : R.PosDef) :
    uniformCriticalArrivalProb A C Q R = normalizedCriticalProb A C := by
  rw [uniformCriticalArrivalProb_def, normalizedCriticalProb_def, criticalArrivalProb_def]
  congr 1; ext p; exact and_congr_right fun hp ↦
    isExpectedRiccatiBounded_forall_posSemidef_iff_normalized A C hQ hR hp

/-- Both the fixed-initial-covariance critical probability `criticalArrivalProb A C Q S₀ R` and
the initial-condition-uniform critical probability `uniformCriticalArrivalProb A C Q R` equal
`normalizedCriticalProb A C` whenever `Q`, `S₀`, and `R` are positive definite. -/
theorem theorem_independent (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) {Q S₀ : Matrix n n 𝕜}
    {R : Matrix m m 𝕜} (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef) :
    criticalArrivalProb A C Q S₀ R = normalizedCriticalProb A C ∧
      uniformCriticalArrivalProb A C Q R = normalizedCriticalProb A C :=
  ⟨criticalArrivalProb_eq_normalizedCriticalProb A C hQ hS₀ hR,
    uniformCriticalArrivalProb_eq_normalizedCriticalProb A C hQ hR⟩

/-- Similarity invariance of `normalizedCriticalProb`: for any invertible `T : Matrix n n 𝕜`,
`normalizedCriticalProb (T⁻¹ * A * T) (C * T) = normalizedCriticalProb A C`. -/
theorem normalizedCriticalProb_conj (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) {T : Matrix n n 𝕜}
    (hT : IsUnit T) :
    normalizedCriticalProb (T⁻¹ * A * T) (C * T) = normalizedCriticalProb A C := by
  have hQ' : (T⁻¹ * (1 : Matrix n n 𝕜) * (T⁻¹)ᴴ).PosDef := by
    have hTinv_h : IsUnit (T⁻¹)ᴴ := by
      simpa only [← star_eq_conjTranspose] using (isUnit_nonsing_inv_iff.mpr hT).star
    rw [show T⁻¹ * (1 : Matrix n n 𝕜) * (T⁻¹)ᴴ = ((T⁻¹)ᴴ)ᴴ * (T⁻¹)ᴴ by
      simp only [Matrix.mul_one, conjTranspose_conjTranspose]]
    exact PosDef.conjTranspose_mul_self (T⁻¹)ᴴ (mulVec_injective_iff_isUnit.mpr hTinv_h)
  rw [← criticalArrivalProb_eq_normalizedCriticalProb (T⁻¹ * A * T) (C * T) hQ' hQ' PosDef.one,
    criticalArrivalProb_def, normalizedCriticalProb_def, criticalArrivalProb_def]
  congr 1; ext p; exact and_congr_right fun _ ↦ isExpectedRiccatiBounded_conj A C 1 1 1 hT p

end ParameterIndependence

section ScalarExtensionAndDiagonalization
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Scalar extension of `normalizedCriticalProb` from `ℝ` to `ℂ`. -/
theorem normalizedCriticalProb_map_ofReal (A : Matrix n n ℝ) (C : Matrix m n ℝ) :
    normalizedCriticalProb (A.map Complex.ofRealHom) (C.map Complex.ofRealHom) =
      normalizedCriticalProb A C := by
  have h1n : (1 : Matrix n n ℝ).map Complex.ofRealHom = (1 : Matrix n n ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have h1m : (1 : Matrix m m ℝ).map Complex.ofRealHom = (1 : Matrix m m ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [normalizedCriticalProb_def, normalizedCriticalProb_def,
    ← criticalArrivalProb_map_ofReal A C PosDef.one.posSemidef PosDef.one.posSemidef PosDef.one,
    h1n, h1m]

/-- For a real system `(A, C)` whose complexification is diagonalized by `V` (`IsUnit V.det` and
`V⁻¹ * A.map Complex.ofRealHom * V = diagonal lam`), `normalizedCriticalProb A C` equals
`normalizedCriticalProb (diagonal lam) (C.map Complex.ofRealHom * V)`. -/
theorem normalizedCriticalProb_eq_diagonal_of_isComplexDiagonalizable {A : Matrix n n ℝ}
    {V : Matrix n n ℂ} {lam : n → ℂ} (C : Matrix m n ℝ) (hV : IsUnit V.det)
    (hdiag : V⁻¹ * A.map Complex.ofRealHom * V = diagonal lam) :
    normalizedCriticalProb A C =
      normalizedCriticalProb (diagonal lam) (C.map Complex.ofRealHom * V) := by
  rw [← normalizedCriticalProb_map_ofReal A C,
    ← normalizedCriticalProb_conj (A.map Complex.ofRealHom) (C.map Complex.ofRealHom)
      ((Matrix.isUnit_iff_isUnit_det V).mpr hV), hdiag]

end ScalarExtensionAndDiagonalization

/-! ### 2. Subsystem Block Lower Bound (`Theorem~\ref{theorem:criticalfunction}`) -/

section SubsystemBlockLowerBound
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private def blockCombine {R : Type*} [Zero R] (ℐ : Finset n)
    (M₁ : Matrix ℐ ℐ R) (M₂ : Matrix (ℐᶜ : Finset n) (ℐᶜ : Finset n) R) : Matrix n n R :=
  Matrix.of fun i j ↦
    if hi : i ∈ ℐ then if hj : j ∈ ℐ then M₁ ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if hj : j ∈ ℐ then 0
      else M₂ ⟨i, Finset.mem_compl.mpr hi⟩ ⟨j, Finset.mem_compl.mpr hj⟩

private lemma blockCombine_one (ℐ : Finset n) :
    blockCombine ℐ (1 : Matrix ℐ ℐ ℂ) (1 : Matrix (ℐᶜ : Finset n) (ℐᶜ : Finset n) ℂ) = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ ℐ <;> simp [blockCombine, Matrix.one_apply, hi]
  · by_cases hi : i ∈ ℐ <;> by_cases hj : j ∈ ℐ <;>
      simp [blockCombine, Matrix.one_apply, hi, hj, hij, Subtype.ext_iff]

private lemma blockCombine_add (ℐ : Finset n) (A₁ B₁ : Matrix ℐ ℐ ℂ)
    (A₂ B₂ : Matrix (ℐᶜ : Finset n) (ℐᶜ : Finset n) ℂ) :
    blockCombine ℐ A₁ A₂ + blockCombine ℐ B₁ B₂ = blockCombine ℐ (A₁ + B₁) (A₂ + B₂) := by
  ext i j; by_cases hi : i ∈ ℐ <;> by_cases hj : j ∈ ℐ <;> simp [blockCombine, hi, hj]

private lemma blockCombine_conjTranspose (ℐ : Finset n) (A₁ : Matrix ℐ ℐ ℂ)
    (A₂ : Matrix (ℐᶜ : Finset n) (ℐᶜ : Finset n) ℂ) :
    (blockCombine ℐ A₁ A₂)ᴴ = blockCombine ℐ A₁ᴴ A₂ᴴ := by
  ext i j; by_cases hi : i ∈ ℐ <;> by_cases hj : j ∈ ℐ <;> simp [blockCombine, hi, hj]

private lemma blockCombine_mul (ℐ : Finset n) (A₁ B₁ : Matrix ℐ ℐ ℂ)
    (A₂ B₂ : Matrix (ℐᶜ : Finset n) (ℐᶜ : Finset n) ℂ) :
    blockCombine ℐ A₁ A₂ * blockCombine ℐ B₁ B₂ = blockCombine ℐ (A₁ * B₁) (A₂ * B₂) := by
  ext i j; simp only [Matrix.mul_apply, blockCombine, Matrix.of_apply]
  rw [← Finset.sum_add_sum_compl ℐ]
  by_cases hi : i ∈ ℐ <;> by_cases hj : j ∈ ℐ
  · simp only [hi, hj, ↓reduceDIte]
    have h2 : (∑ x ∈ ℐᶜ, (if hx : x ∈ ℐ then A₁ ⟨i, hi⟩ ⟨x, hx⟩ else 0) *
        (if hx : x ∈ ℐ then B₁ ⟨x, hx⟩ ⟨j, hj⟩ else 0)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [Finset.mem_compl.mp hx]
    rw [h2, add_zero, ← Finset.sum_coe_sort ℐ]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [x.2]
  · simp only [hi, hj, ↓reduceDIte]
    rw [Finset.sum_eq_zero (fun x hx ↦ by simp [hx]),
      Finset.sum_eq_zero (fun x hx ↦ by simp [Finset.mem_compl.mp hx]), add_zero]
  · simp only [hi, hj, ↓reduceDIte]
    rw [Finset.sum_eq_zero (fun x hx ↦ by simp [hx]),
      Finset.sum_eq_zero (fun x hx ↦ by simp [Finset.mem_compl.mp hx]), add_zero]
  · simp only [hi, hj, ↓reduceDIte]
    rw [Finset.sum_eq_zero (fun x hx ↦ by simp [hx]), zero_add, ← Finset.sum_coe_sort ℐᶜ]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [Finset.mem_compl.mp x.2]

private lemma blockCombine_inv (ℐ : Finset n) {A₁ : Matrix ℐ ℐ ℂ}
    {A₂ : Matrix (ℐᶜ : Finset n) (ℐᶜ : Finset n) ℂ} (h₁ : IsUnit A₁) (h₂ : IsUnit A₂) :
    (blockCombine ℐ A₁ A₂)⁻¹ = blockCombine ℐ A₁⁻¹ A₂⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [blockCombine_mul, mul_nonsing_inv A₁ ((Matrix.isUnit_iff_isUnit_det A₁).mp h₁),
    mul_nonsing_inv A₂ ((Matrix.isUnit_iff_isUnit_det A₂).mp h₂), blockCombine_one]

private lemma blockMatrix_blockCombine (ℐ : Finset n) (A₁ : Matrix ℐ ℐ ℂ)
    (A₂ : Matrix (ℐᶜ : Finset n) (ℐᶜ : Finset n) ℂ) :
    blockMatrix (blockCombine ℐ A₁ A₂) ℐ = A₁ := by
  ext i j; simp [blockMatrix_apply, blockCombine, i.2, j.2]

private lemma blockCombine_diagonal (lam : n → ℂ) (ℐ : Finset n) :
    diagonal lam =
      blockCombine ℐ (blockMatrix (diagonal lam) ℐ) (blockMatrix (diagonal lam) ℐᶜ) := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ ℐ <;> simp [blockCombine, hi]
  · by_cases hi : i ∈ ℐ <;> by_cases hj : j ∈ ℐ <;> simp [blockCombine, hi, hj, hij]

private def obsPart (C : Matrix m n ℂ) (ℐ : Finset n) : Matrix m n ℂ :=
  Matrix.of fun r c ↦ if c ∈ ℐ then C r c else 0
private def splitObs (C : Matrix m n ℂ) (ℐ : Finset n) : Matrix (m ⊕ m) n ℂ :=
  Matrix.fromRows (obsPart C ℐ) (obsPart C ℐᶜ)
private noncomputable def splitR (d : Type*) [DecidableEq d] : Matrix (d ⊕ d) (d ⊕ d) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℂ)

private lemma half_smul_posDef (d : Type*) [DecidableEq d] :
    (((1 / 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ)).PosDef :=
  PosDef.one.smul (ofReal_pos_rclike (by norm_num : (0 : ℝ) < 1 / 2))

private lemma half_smul_inv (d : Type*) [Fintype d] [DecidableEq d] :
    (((1 / 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ))⁻¹ = (2 : ℂ) • (1 : Matrix d d ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; norm_num

private lemma splitObs_prec_sub_posSemidef (C : Matrix m n ℂ) (ℐ : Finset n) :
    ((splitObs C ℐ)ᴴ * (splitR m)⁻¹ * splitObs C ℐ -
      Cᴴ * (1 : Matrix m m ℂ)⁻¹ * C).PosSemidef := by
  have hsplit_sum : obsPart C ℐ + obsPart C ℐᶜ = C := by
    ext r c; by_cases hc : c ∈ ℐ <;> simp [obsPart, hc]
  have hsplit_mul : (splitObs C ℐ)ᴴ * splitObs C ℐ =
      (obsPart C ℐ)ᴴ * obsPart C ℐ + (obsPart C ℐᶜ)ᴴ * obsPart C ℐᶜ := by
    rw [splitObs, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have hC_sq : Cᴴ * (1 : Matrix m m ℂ)⁻¹ * C =
      (obsPart C ℐ + obsPart C ℐᶜ)ᴴ * (obsPart C ℐ + obsPart C ℐᶜ) := by
    rw [inv_one, Matrix.mul_one, hsplit_sum]
  rw [splitR, half_smul_inv (m ⊕ m), Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hsplit_mul,
    hC_sq]
  rw [show (2 : ℂ) • ((obsPart C ℐ)ᴴ * obsPart C ℐ + (obsPart C ℐᶜ)ᴴ * obsPart C ℐᶜ) -
      (obsPart C ℐ + obsPart C ℐᶜ)ᴴ * (obsPart C ℐ + obsPart C ℐᶜ) =
      (obsPart C ℐ - obsPart C ℐᶜ)ᴴ * (obsPart C ℐ - obsPart C ℐᶜ) by
    rw [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, two_smul]; abel]
  exact posSemidef_conjTranspose_mul_self _

private lemma splitObs_prec_eq_blockCombine (C : Matrix m n ℂ) (ℐ : Finset n) :
    (splitObs C ℐ)ᴴ * (splitR m)⁻¹ * splitObs C ℐ =
      blockCombine ℐ
        ((blockObs C ℐ)ᴴ * (((1 / 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ))⁻¹ * blockObs C ℐ)
        ((blockObs C ℐᶜ)ᴴ * (((1 / 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ))⁻¹ * blockObs C ℐᶜ) := by
  rw [splitR, half_smul_inv (m ⊕ m), half_smul_inv m]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [splitObs, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have h_eq : (obsPart C ℐ)ᴴ * obsPart C ℐ + (obsPart C ℐᶜ)ᴴ * obsPart C ℐᶜ =
      blockCombine ℐ ((blockObs C ℐ)ᴴ * blockObs C ℐ) ((blockObs C ℐᶜ)ᴴ * blockObs C ℐᶜ) := by
    ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, obsPart,
      Matrix.of_apply]
    by_cases hi : i ∈ ℐ <;> by_cases hj : j ∈ ℐ <;>
      simp [blockCombine, Matrix.mul_apply, blockObs_apply, hi, hj]
  rw [h_eq]; ext i j
  by_cases hi : i ∈ ℐ <;> by_cases hj : j ∈ ℐ <;> simp [blockCombine, hi, hj]

private lemma posDef_intermittentRiccati_one {d p : Type*} [Fintype d] [DecidableEq d]
    [Fintype p] [DecidableEq p] (A : Matrix d d ℂ) (C : Matrix p d ℂ) {R : Matrix p p ℂ}
    (hR : R.PosDef) (γ : ℕ → Bool) (k : ℕ) :
    (intermittentRiccati A C 1 1 R γ k).PosDef := by
  cases k with
  | zero => exact PosDef.one
  | succ k' =>
    exact posDef_intermittentRiccati_of_posDef_noise A C PosDef.one.posSemidef
      PosDef.one hR γ (Nat.succ_pos k')

private lemma conj_blockCombine_diagonal (lam : n → ℂ) (ℐ : Finset n) (A₁ : Matrix ℐ ℐ ℂ)
    (A₂ : Matrix (ℐᶜ : Finset n) (ℐᶜ : Finset n) ℂ) :
    diagonal lam * blockCombine ℐ A₁ A₂ * (diagonal lam)ᴴ + 1 =
      blockCombine ℐ (blockMatrix (diagonal lam) ℐ * A₁ * (blockMatrix (diagonal lam) ℐ)ᴴ + 1)
        (blockMatrix (diagonal lam) ℐᶜ * A₂ * (blockMatrix (diagonal lam) ℐᶜ)ᴴ + 1) := by
  have hd := blockCombine_diagonal lam ℐ
  conv_lhs => arg 1; arg 1; arg 1; rw [hd]
  conv_lhs => arg 1; arg 2; arg 1; rw [hd]
  rw [blockCombine_conjTranspose, blockCombine_mul, blockCombine_mul, ← blockCombine_one ℐ,
    blockCombine_add]

private lemma intermittentRiccati_splitObs_eq_blockCombine (lam : n → ℂ) (C : Matrix m n ℂ)
    (ℐ : Finset n) (γ : ℕ → Bool) (k : ℕ) :
    intermittentRiccati (diagonal lam) (splitObs C ℐ) 1 1 (splitR m) γ k =
      blockCombine ℐ
        (intermittentRiccati (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) 1 1
          (((1 / 2 : ℝ) : ℂ) • 1) γ k)
        (intermittentRiccati (blockMatrix (diagonal lam) ℐᶜ) (blockObs C ℐᶜ) 1 1
          (((1 / 2 : ℝ) : ℂ) • 1) γ k) := by
  let Rhalf : Matrix m m ℂ := ((1 / 2 : ℝ) : ℂ) • 1
  have hRhalf_pd : Rhalf.PosDef := half_smul_posDef m
  have hRsplit_pd : (splitR m).PosDef := half_smul_posDef (m ⊕ m)
  induction k with
  | zero => simp [blockCombine_one]
  | succ k ih =>
    let PI := intermittentRiccati (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) 1 1 Rhalf γ k
    let PJ := intermittentRiccati (blockMatrix (diagonal lam) ℐᶜ) (blockObs C ℐᶜ) 1 1 Rhalf γ k
    let Ptilde := intermittentRiccati (diagonal lam) (splitObs C ℐ) 1 1 (splitR m) γ k
    have hPI_pd : PI.PosDef := posDef_intermittentRiccati_one _ _ hRhalf_pd γ k
    have hPJ_pd : PJ.PosDef := posDef_intermittentRiccati_one _ _ hRhalf_pd γ k
    have hPt_pd : Ptilde.PosDef := posDef_intermittentRiccati_one _ _ hRsplit_pd γ k
    rw [intermittentRiccati_succ, intermittentRiccati_succ, intermittentRiccati_succ]
    change intermittentKalmanStep (diagonal lam) (splitObs C ℐ) 1 (splitR m) Ptilde (γ k) =
      blockCombine ℐ
        (intermittentKalmanStep (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) 1 Rhalf PI (γ k))
        (intermittentKalmanStep (blockMatrix (diagonal lam) ℐᶜ) (blockObs C ℐᶜ) 1 Rhalf PJ (γ k))
    cases hγ : γ k
    · rw [intermittentKalmanStep_false, intermittentKalmanStep_false, intermittentKalmanStep_false]
      dsimp only [Ptilde, PI, PJ]; rw [ih]; exact conj_blockCombine_diagonal lam ℐ _ _
    · rw [intermittentKalmanStep_true_eq_inv_precision _ _ _ hPt_pd hRsplit_pd,
        intermittentKalmanStep_true_eq_inv_precision _ _ _ hPI_pd hRhalf_pd,
        intermittentKalmanStep_true_eq_inv_precision _ _ _ hPJ_pd hRhalf_pd]
      have hPrecI : (PI⁻¹ + (blockObs C ℐ)ᴴ * Rhalf⁻¹ * blockObs C ℐ).PosDef :=
        hPI_pd.inv.add_posSemidef (hRhalf_pd.inv.posSemidef.conjTranspose_mul_mul_same _)
      have hPrecJ : (PJ⁻¹ + (blockObs C ℐᶜ)ᴴ * Rhalf⁻¹ * blockObs C ℐᶜ).PosDef :=
        hPJ_pd.inv.add_posSemidef (hRhalf_pd.inv.posSemidef.conjTranspose_mul_mul_same _)
      dsimp only [Ptilde, PI, PJ] at ih hPrecI hPrecJ ⊢
      rw [ih]; change _ * (_ + _)⁻¹ * _ + _ = _
      rw [blockCombine_inv ℐ hPI_pd.isUnit hPJ_pd.isUnit, splitObs_prec_eq_blockCombine C ℐ,
        blockCombine_add, blockCombine_inv ℐ hPrecI.isUnit hPrecJ.isUnit]
      exact conj_blockCombine_diagonal lam ℐ _ _

private lemma intermittentRiccati_splitObs_le (lam : n → ℂ) (C : Matrix m n ℂ)
    (ℐ : Finset n) (γ : ℕ → Bool) (k : ℕ) :
    intermittentRiccati (diagonal lam) (splitObs C ℐ) 1 1 (splitR m) γ k ≤
      intermittentRiccati (diagonal lam) C 1 1 1 γ k := by
  have hRsplit_pd : (splitR m).PosDef := half_smul_posDef (m ⊕ m)
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    let Pt := intermittentRiccati (diagonal lam) (splitObs C ℐ) 1 1 (splitR m) γ k
    let P := intermittentRiccati (diagonal lam) C 1 1 1 γ k
    have hPt_pd := posDef_intermittentRiccati_one (diagonal lam) (splitObs C ℐ) hRsplit_pd γ k
    have hP_pd := posDef_intermittentRiccati_one (diagonal lam) C PosDef.one γ k
    rw [intermittentRiccati_succ, intermittentRiccati_succ]
    change intermittentKalmanStep (diagonal lam) (splitObs C ℐ) 1 (splitR m) Pt (γ k) ≤
      intermittentKalmanStep (diagonal lam) C 1 1 P (γ k)
    cases hγ : γ k
    · rw [intermittentKalmanStep_false, intermittentKalmanStep_false, le_iff,
        show (diagonal lam * P * (diagonal lam)ᴴ + 1) -
            (diagonal lam * Pt * (diagonal lam)ᴴ + 1) =
          diagonal lam * (P - Pt) * (diagonal lam)ᴴ by rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
      exact (le_iff.mp ih).mul_mul_conjTranspose_same _
    · rw [intermittentKalmanStep_true_eq_inv_precision _ _ _ hPt_pd hRsplit_pd,
        intermittentKalmanStep_true_eq_inv_precision _ _ _ hP_pd PosDef.one]
      have hPrec_pd : (P⁻¹ + Cᴴ * (1 : Matrix m m ℂ)⁻¹ * C).PosDef :=
        hP_pd.inv.add_posSemidef (PosDef.one.inv.posSemidef.conjTranspose_mul_mul_same _)
      have hprec_le : P⁻¹ + Cᴴ * (1 : Matrix m m ℂ)⁻¹ * C ≤
          Pt⁻¹ + (splitObs C ℐ)ᴴ * (splitR m)⁻¹ * splitObs C ℐ := by
        rw [le_iff, show (Pt⁻¹ + (splitObs C ℐ)ᴴ * (splitR m)⁻¹ * splitObs C ℐ) -
            (P⁻¹ + Cᴴ * (1 : Matrix m m ℂ)⁻¹ * C) = (Pt⁻¹ - P⁻¹) +
            ((splitObs C ℐ)ᴴ * (splitR m)⁻¹ * splitObs C ℐ - Cᴴ * (1 : Matrix m m ℂ)⁻¹ * C) by
          abel]
        exact (le_iff.mp (inv_le_inv_of_posDef hPt_pd ih)).add (splitObs_prec_sub_posSemidef C ℐ)
      rw [le_iff, show (diagonal lam * (P⁻¹ + Cᴴ * (1 : Matrix m m ℂ)⁻¹ * C)⁻¹ * (diagonal lam)ᴴ +
            1) - (diagonal lam * (Pt⁻¹ + (splitObs C ℐ)ᴴ * (splitR m)⁻¹ * splitObs C ℐ)⁻¹ *
            (diagonal lam)ᴴ + 1) =
          diagonal lam * ((P⁻¹ + Cᴴ * (1 : Matrix m m ℂ)⁻¹ * C)⁻¹ -
            (Pt⁻¹ + (splitObs C ℐ)ᴴ * (splitR m)⁻¹ * splitObs C ℐ)⁻¹) * (diagonal lam)ᴴ by
        rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
      exact (le_iff.mp (inv_le_inv_of_posDef hPrec_pd hprec_le)).mul_mul_conjTranspose_same _

/-- Pathwise Riccati lower bound for any principal subsystem `(blockMatrix (diagonal lam) ℐ,
blockObs C ℐ)` with halved measurement noise `((1 / 2 : ℝ) : ℂ) • 1`. -/
theorem intermittentRiccati_block_le (lam : n → ℂ) (C : Matrix m n ℂ) (ℐ : Finset n)
    (γ : ℕ → Bool) (k : ℕ) :
    intermittentRiccati (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) 1 1
        (((1 / 2 : ℝ) : ℂ) • 1) γ k ≤
      blockMatrix (intermittentRiccati (diagonal lam) C 1 1 1 γ k) ℐ := by
  have hdiff := posSemidef_blockMatrix (le_iff.mp (intermittentRiccati_splitObs_le lam C ℐ γ k)) ℐ
  rw [intermittentRiccati_splitObs_eq_blockCombine] at hdiff
  have hblk := blockMatrix_blockCombine ℐ
    (intermittentRiccati (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) 1 1
      (((1 / 2 : ℝ) : ℂ) • 1) γ k)
    (intermittentRiccati (blockMatrix (diagonal lam) ℐᶜ) (blockObs C ℐᶜ) 1 1
      (((1 / 2 : ℝ) : ℂ) • 1) γ k)
  rw [le_iff, ← hblk]; exact hdiff

/-- Expected Riccati boundedness descends from `(diagonal lam, C)` to every subsystem block
`(blockMatrix (diagonal lam) ℐ, blockObs C ℐ)`. -/
theorem isExpectedRiccatiBounded_block_of_isExpectedRiccatiBounded (lam : n → ℂ) (C : Matrix m n ℂ)
    (ℐ : Finset n) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hbdd : IsExpectedRiccatiBounded (diagonal lam) C 1 1 1 p) :
    IsExpectedRiccatiBounded (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) 1 1 1 p := by
  obtain ⟨M, hM_psd, hM⟩ := hbdd
  refine (isExpectedRiccatiBounded_iff_normalized _ _ PosDef.one PosDef.one
    (half_smul_posDef m) hp).mp ⟨blockMatrix M ℐ, posSemidef_blockMatrix hM_psd ℐ, fun k ↦ ?_⟩
  have hsum : (blockMatrix (expectedIntermittentRiccati (diagonal lam) C 1 1 1 p k) ℐ -
      expectedIntermittentRiccati (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) 1 1
        (((1 / 2 : ℝ) : ℂ) • 1) p k).PosSemidef := by
    suffices h : blockMatrix (expectedIntermittentRiccati (diagonal lam) C 1 1 1 p k) ℐ -
        expectedIntermittentRiccati (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) 1 1
          (((1 / 2 : ℝ) : ℂ) • 1) p k =
        ∑ σ : Fin k → Bool, (bernoulliPrefixProb p σ : ℂ) •
          (blockMatrix (intermittentRiccati (diagonal lam) C 1 1 1
            (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k) ℐ -
          intermittentRiccati (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) 1 1
            (((1 / 2 : ℝ) : ℂ) • 1) (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k) by
      rw [h]; exact posSemidef_sum Finset.univ fun σ _ ↦
        (le_iff.mp (intermittentRiccati_block_le lam C ℐ _ k)).smul
          (ofReal_nonneg_rclike (bernoulliPrefixProb_nonneg hp σ))
    rw [expectedIntermittentRiccati_def, expectedIntermittentRiccati_def]
    ext i j; simp [blockMatrix_apply, Matrix.sum_apply, Finset.sum_sub_distrib, mul_sub]
  have hMblk : (blockMatrix M ℐ -
      blockMatrix (expectedIntermittentRiccati (diagonal lam) C 1 1 1 p k) ℐ).PosSemidef :=
    posSemidef_blockMatrix (hM k) ℐ
  simpa only [sub_add_sub_cancel] using hMblk.add hsum

/-- Block lower bound on `normalizedCriticalProb` whenever the full system's boundedness set is
nonempty. -/
theorem normalizedCriticalProb_block_le_of_nonempty (lam : n → ℂ) (C : Matrix m n ℂ)
    (ℐ : Finset n)
    (hne : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
      IsExpectedRiccatiBounded (diagonal lam) C 1 1 1 p}).Nonempty) :
    normalizedCriticalProb (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) ≤
      normalizedCriticalProb (diagonal lam) C := by
  rw [← (theorem_independent (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ)
      PosDef.one PosDef.one PosDef.one).1,
    ← (theorem_independent (diagonal lam) C PosDef.one PosDef.one PosDef.one).1]
  exact csInf_le_csInf ⟨0, fun _ hq ↦ hq.1.1⟩ hne fun p ⟨hp, hbdd⟩ ↦
    ⟨hp, isExpectedRiccatiBounded_block_of_isExpectedRiccatiBounded lam C ℐ hp hbdd⟩

/-- Subsystem block lower bound: for any complex-detectable diagonal system `(diagonal lam, C)`
and any index subset `ℐ : Finset n`,
`normalizedCriticalProb (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) ≤
normalizedCriticalProb (diagonal lam) C`. -/
theorem theorem_criticalfunction (lam : n → ℂ) (C : Matrix m n ℂ) (ℐ : Finset n)
    (hdet : IsComplexDetectable (diagonal lam) C) :
    normalizedCriticalProb (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) ≤
      normalizedCriticalProb (diagonal lam) C :=
  normalizedCriticalProb_block_le_of_nonempty lam C ℐ
    ⟨1, ⟨by norm_num, by norm_num⟩, isExpectedRiccatiBounded_one_of_isComplexDetectable hdet⟩

end SubsystemBlockLowerBound

/-! ### 3. Reindexing, Radial Monotonicity, Eliminating Stable Modes, and Spectral Relaxation -/

section SpectralRelaxation

section ReindexEquiv
variable {n n' m 𝕜 : Type*} [Fintype n] [Fintype n'] [Fintype m] [DecidableEq m] [RCLike 𝕜]

private lemma intermittentKalmanStep_submatrix_equiv (e : n' ≃ n) (A Q P : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) (R : Matrix m m 𝕜) (γ : Bool) :
    intermittentKalmanStep (A.submatrix e e) (C.submatrix id e) (Q.submatrix e e) R
        (P.submatrix e e) γ =
      (intermittentKalmanStep A C Q R P γ).submatrix e e := by
  cases γ
  · rw [intermittentKalmanStep_false, intermittentKalmanStep_false, conjTranspose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv]; rfl
  · rw [intermittentKalmanStep_true, intermittentKalmanStep_true, conjTranspose_submatrix,
      conjTranspose_submatrix]
    have hCPC : C.submatrix id e * P.submatrix e e * Cᴴ.submatrix e id = C * P * Cᴴ := by
      rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
    have hAPC : A.submatrix e e * P.submatrix e e * Cᴴ.submatrix e id =
        (A * P * Cᴴ).submatrix e id := by rw [submatrix_mul_equiv, submatrix_mul_equiv]
    have hCPA : C.submatrix id e * P.submatrix e e * Aᴴ.submatrix e e =
        (C * P * Aᴴ).submatrix id e := by rw [submatrix_mul_equiv, submatrix_mul_equiv]
    have hmid : (A * P * Cᴴ).submatrix e id * (C * P * Cᴴ + R)⁻¹ * (C * P * Aᴴ).submatrix id e =
        (A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * (C * P * Aᴴ)).submatrix e e := by
      have h1 : (A * P * Cᴴ).submatrix e id * (C * P * Cᴴ + R)⁻¹ =
          (A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹).submatrix e id := by
        simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using
          submatrix_mul_equiv (A * P * Cᴴ) (C * P * Cᴴ + R)⁻¹ e (Equiv.refl m) id
      rw [h1]
      simpa only [Equiv.coe_refl] using
        submatrix_mul_equiv (A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹) (C * P * Aᴴ) e (Equiv.refl m) e
    have hsub1 : A.submatrix e e * P.submatrix e e * Aᴴ.submatrix e e =
        (A * P * Aᴴ).submatrix e e := by rw [submatrix_mul_equiv, submatrix_mul_equiv]
    have hsub2 : A.submatrix e e * P.submatrix e e * Cᴴ.submatrix e id *
        (C.submatrix id e * P.submatrix e e * Cᴴ.submatrix e id + R)⁻¹ *
        C.submatrix id e * P.submatrix e e * Aᴴ.submatrix e e =
        (A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * C * P * Aᴴ).submatrix e e := by
      rw [hCPC, hAPC]
      calc (A * P * Cᴴ).submatrix e id * (C * P * Cᴴ + R)⁻¹ * C.submatrix id e * P.submatrix e e *
              Aᴴ.submatrix e e
          = (A * P * Cᴴ).submatrix e id * (C * P * Cᴴ + R)⁻¹ *
              (C.submatrix id e * P.submatrix e e * Aᴴ.submatrix e e) := by
            simp only [Matrix.mul_assoc]
        _ = (A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * (C * P * Aᴴ)).submatrix e e := by rw [hCPA, hmid]
        _ = (A * P * Cᴴ * (C * P * Cᴴ + R)⁻¹ * C * P * Aᴴ).submatrix e e := by
            simp only [Matrix.mul_assoc]
    rw [hsub1, hsub2]; rfl

private lemma intermittentRiccati_submatrix_equiv (e : n' ≃ n) (A Q P₀ : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) (k : ℕ) :
    intermittentRiccati (A.submatrix e e) (C.submatrix id e) (Q.submatrix e e)
        (P₀.submatrix e e) R γ k =
      (intermittentRiccati A C Q P₀ R γ k).submatrix e e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [intermittentRiccati_succ, intermittentRiccati_succ, ih]
    exact intermittentKalmanStep_submatrix_equiv e A Q _ C R (γ k)

/-- Boundedness of the expected intermittent Riccati sequence is invariant under index-type
equivalence `e : n' ≃ n`. -/
theorem isExpectedRiccatiBounded_submatrix_equiv [DecidableEq n] [DecidableEq n'] (e : n' ≃ n)
    (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (p : ℝ) :
    IsExpectedRiccatiBounded (A.submatrix e e) (C.submatrix id e) 1 1 1 p ↔
      IsExpectedRiccatiBounded A C 1 1 1 p := by
  have hexp : ∀ k, expectedIntermittentRiccati (A.submatrix e e) (C.submatrix id e) 1 1 1 p k =
      (expectedIntermittentRiccati A C 1 1 1 p k).submatrix e e := fun k ↦ by
    rw [expectedIntermittentRiccati_def, expectedIntermittentRiccati_def]
    have h1 : (1 : Matrix n' n' 𝕜) = (1 : Matrix n n 𝕜).submatrix e e :=
      (submatrix_one_equiv e).symm
    ext i j; simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [h1, intermittentRiccati_submatrix_equiv]; rfl
  refine ⟨fun ⟨M', hM'_psd, hM'⟩ ↦ ⟨M'.submatrix e.symm e.symm, hM'_psd.submatrix _,
      fun k ↦ ?_⟩, fun ⟨M, hM_psd, hM⟩ ↦ ⟨M.submatrix e e, hM_psd.submatrix _, fun k ↦ ?_⟩⟩
  · have h := (hM' k).submatrix e.symm
    rw [hexp k] at h; simpa [submatrix_submatrix, submatrix_sub] using h
  · rw [hexp k]; exact (hM k).submatrix e

/-- `normalizedCriticalProb` is invariant under index-type equivalence `e : n' ≃ n`. -/
theorem normalizedCriticalProb_submatrix_equiv [DecidableEq n] [DecidableEq n'] (e : n' ≃ n)
    (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) :
    normalizedCriticalProb (A.submatrix e e) (C.submatrix id e) = normalizedCriticalProb A C := by
  rw [normalizedCriticalProb_def, normalizedCriticalProb_def, criticalArrivalProb_def,
    criticalArrivalProb_def]
  congr 1; ext p; exact and_congr_right fun _ ↦ isExpectedRiccatiBounded_submatrix_equiv e A C p

end ReindexEquiv

section RadialMonotonicity
variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq m] [RCLike 𝕜]

/-- Monotonicity of `intermittentKalmanStep` with respect to nonnegative radial scaling `α • A`
(`0 ≤ α₁ ≤ α₂`). -/
theorem intermittentKalmanStep_smul_A_mono (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (Q : Matrix n n 𝕜)
    {R : Matrix m m 𝕜} {P : Matrix n n 𝕜} (hP : P.PosSemidef) (hR : R.PosDef) (γ : Bool)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) :
    intermittentKalmanStep ((α₁ : 𝕜) • A) C Q R P γ ≤
      intermittentKalmanStep ((α₂ : 𝕜) • A) C Q R P γ := by
  classical
  have hsq : (0 : 𝕜) ≤ ((α₂ ^ 2 - α₁ ^ 2 : ℝ) : 𝕜) :=
    ofReal_nonneg_rclike (by nlinarith)
  have hconj : ∀ α : ℝ, ((α : 𝕜) • A)ᴴ = (α : 𝕜) • Aᴴ := fun α ↦ by
    rw [conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal]
  cases γ
  · rw [intermittentKalmanStep_false, intermittentKalmanStep_false, le_iff, hconj α₁, hconj α₂]
    rw [show (((α₂ : 𝕜) • A) * P * ((α₂ : 𝕜) • Aᴴ) + Q) -
        (((α₁ : 𝕜) • A) * P * ((α₁ : 𝕜) • Aᴴ) + Q) =
        ((α₂ ^ 2 - α₁ ^ 2 : ℝ) : 𝕜) • (A * P * Aᴴ) by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, RCLike.ofReal_sub,
        RCLike.ofReal_pow, sub_smul]; abel]
    exact (hP.mul_mul_conjTranspose_same A).smul hsq
  · rw [intermittentKalmanStep_true_eq_joseph ((α₁ : 𝕜) • A) C Q hP hR,
      intermittentKalmanStep_true_eq_joseph ((α₂ : 𝕜) • A) C Q hP hR, le_iff, hconj α₁, hconj α₂]
    set K := P * Cᴴ * (C * P * Cᴴ + R)⁻¹
    set U := (1 - K * C) * P * (1 - K * C)ᴴ + K * R * Kᴴ
    have hU : U.PosSemidef :=
      (hP.mul_mul_conjTranspose_same _).add (hR.posSemidef.mul_mul_conjTranspose_same _)
    rw [show (((α₂ : 𝕜) • A) * U * ((α₂ : 𝕜) • Aᴴ) + Q) -
        (((α₁ : 𝕜) • A) * U * ((α₁ : 𝕜) • Aᴴ) + Q) =
        ((α₂ ^ 2 - α₁ ^ 2 : ℝ) : 𝕜) • (A * U * Aᴴ) by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, RCLike.ofReal_sub,
        RCLike.ofReal_pow, sub_smul]; abel]
    exact (hU.mul_mul_conjTranspose_same A).smul hsq

private lemma intermittentRiccati_smul_A_mono (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    {Q P₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (γ : ℕ → Bool) (k : ℕ) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) :
    intermittentRiccati ((α₁ : 𝕜) • A) C Q P₀ R γ k ≤
      intermittentRiccati ((α₂ : 𝕜) • A) C Q P₀ R γ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [intermittentRiccati_succ, intermittentRiccati_succ]
    exact (intermittentKalmanStep_smul_A_mono A C Q
        (posSemidef_intermittentRiccati _ C hP₀ hQ hR γ k) hR (γ k) hα₁ hα).trans
      (intermittentKalmanStep_mono_left ((α₂ : 𝕜) • A) C Q
        (posSemidef_intermittentRiccati _ C hP₀ hQ hR γ k) ih hR (γ k))

private lemma isExpectedRiccatiBounded_smul_A_of_le [DecidableEq n] (A : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) {p α₁ α₂ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hα₁ : 0 ≤ α₁)
    (hα : α₁ ≤ α₂) (hbdd : IsExpectedRiccatiBounded ((α₂ : 𝕜) • A) C 1 1 1 p) :
    IsExpectedRiccatiBounded ((α₁ : 𝕜) • A) C 1 1 1 p := by
  obtain ⟨M, hM_psd, hM⟩ := hbdd; refine ⟨M, hM_psd, fun k ↦ ?_⟩
  have hsum : (expectedIntermittentRiccati ((α₂ : 𝕜) • A) C 1 1 1 p k -
      expectedIntermittentRiccati ((α₁ : 𝕜) • A) C 1 1 1 p k).PosSemidef := by
    rw [expectedIntermittentRiccati_def, expectedIntermittentRiccati_def, ← Finset.sum_sub_distrib]
    refine posSemidef_sum Finset.univ fun σ _ ↦ ?_; rw [← smul_sub]
    exact (le_iff.mp (intermittentRiccati_smul_A_mono A C PosDef.one.posSemidef
      PosDef.one.posSemidef PosDef.one _ k hα₁ hα)).smul
      (ofReal_nonneg_rclike (bernoulliPrefixProb_nonneg hp σ))
  simpa only [sub_add_sub_cancel] using (hM k).add hsum

/-- Radial scaling monotonicity of `normalizedCriticalProb` whenever the upper-scale boundedness
set is nonempty. -/
theorem normalizedCriticalProb_smul_le_of_nonempty [DecidableEq n] (A : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂)
    (hne : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
      IsExpectedRiccatiBounded ((α₂ : 𝕜) • A) C 1 1 1 p}).Nonempty) :
    normalizedCriticalProb ((α₁ : 𝕜) • A) C ≤ normalizedCriticalProb ((α₂ : 𝕜) • A) C := by
  rw [← (theorem_independent ((α₁ : 𝕜) • A) C PosDef.one PosDef.one PosDef.one).1,
    ← (theorem_independent ((α₂ : 𝕜) • A) C PosDef.one PosDef.one PosDef.one).1]
  exact csInf_le_csInf ⟨0, fun _ hq ↦ hq.1.1⟩ hne fun p ⟨hp, hbdd⟩ ↦
    ⟨hp, isExpectedRiccatiBounded_smul_A_of_le A C hp hα₁ hα hbdd⟩

/-- Radial scaling monotonicity on the locus where the expected Riccati sequence is bounded at
some `p ∈ [0, 1]`. -/
theorem monotoneOn_normalizedCriticalProb_smul [DecidableEq n] (A : Matrix n n 𝕜)
    (C : Matrix m n 𝕜) :
    MonotoneOn (fun α : ℝ ↦ normalizedCriticalProb ((α : 𝕜) • A) C)
      {α : ℝ | 0 ≤ α ∧ ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
        IsExpectedRiccatiBounded ((α : 𝕜) • A) C 1 1 1 p}).Nonempty} :=
  fun _ h₁ _ h₂ hle ↦ normalizedCriticalProb_smul_le_of_nonempty A C h₁.1 hle h₂.2

/-- Radial scaling monotonicity on the complex-detectable locus `{α ≥ 0 | IsComplexDetectable
((α : ℂ) • A) C}`. -/
theorem monotoneOn_normalizedCriticalProb_smul_of_isComplexDetectable [DecidableEq n]
    (A : Matrix n n ℂ) (C : Matrix m n ℂ) :
    MonotoneOn (fun α : ℝ ↦ normalizedCriticalProb ((α : ℂ) • A) C)
      {α : ℝ | 0 ≤ α ∧ IsComplexDetectable ((α : ℂ) • A) C} :=
  fun _ h₁ _ h₂ hle ↦ normalizedCriticalProb_smul_le_of_nonempty A C h₁.1 hle
    ⟨1, ⟨by norm_num, by norm_num⟩, isExpectedRiccatiBounded_one_of_isComplexDetectable h₂.2⟩

end RadialMonotonicity

section EliminateStableModes
variable {n₁ n₂ m : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  [Fintype m] [DecidableEq m]

private lemma linearEstErrorCov_blockDiag_zeroPad (lam₁ : n₁ → ℂ) (lam₂ : n₂ → ℂ)
    (C₁ : Matrix m n₁ ℂ) (C₂ : Matrix m n₂ ℂ) (γ : ℕ → Bool) (k : ℕ)
    (L₁ : Fin k → Matrix n₁ m ℂ) :
    let A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ := diagonal (Sum.elim lam₁ lam₂)
    let C : Matrix m (n₁ ⊕ n₂) ℂ := Matrix.fromCols C₁ C₂
    let L : Fin k → Matrix (n₁ ⊕ n₂) m ℂ := fun j ↦ Matrix.fromRows (L₁ j) 0
    let S₀ : Matrix n₁ n₂ ℂ := -(∑ j : Fin k, if γ j.1 then L₁ j * C₂ * (diagonal lam₂) ^ j.1
      else 0)
    let Sw : Fin k → Matrix n₁ n₂ ℂ := fun s ↦ -(∑ j : Fin k, if γ j.1 ∧ s.1 < j.1 then
      L₁ j * C₂ * (diagonal lam₂) ^ (j.1 - 1 - s.1) else 0)
    let H₂ : Matrix n₂ n₂ ℂ := (diagonal lam₂) ^ k * ((diagonal lam₂) ^ k)ᴴ +
      ∑ s : Fin k, (diagonal lam₂) ^ (k - 1 - s.1) * ((diagonal lam₂) ^ (k - 1 - s.1))ᴴ
    let E₂ : Matrix n₁ n₁ ℂ := S₀ * S₀ᴴ + ∑ s : Fin k, Sw s * (Sw s)ᴴ
    RCLike.re (linearEstErrorCov A C 1 1 1 γ k L).trace ≤
      2 * RCLike.re (linearEstErrorCov (diagonal lam₁) C₁ 1 1 1 γ k L₁).trace +
        2 * RCLike.re E₂.trace + RCLike.re H₂.trace := by
  intro A C L S₀ Sw H₂ E₂
  set Φ₀_u := estInitCoeff (diagonal lam₁) C₁ γ k L₁
  set Φw_u := estProcCoeff (diagonal lam₁) C₁ γ k L₁
  have hpow : ∀ t : ℕ, A ^ t = Matrix.fromBlocks ((diagonal lam₁) ^ t) 0 0 ((diagonal lam₂) ^ t) :=
    fun t ↦ by
      have hA : A = Matrix.fromBlocks (diagonal lam₁) 0 0 (diagonal lam₂) :=
        (Matrix.fromBlocks_diagonal lam₁ lam₂).symm
      rw [hA, Matrix.fromBlocks_diagonal_pow]
  have hLCA : ∀ (j : Fin k) (t : ℕ), L j * C * A ^ t =
      Matrix.fromBlocks (L₁ j * C₁ * (diagonal lam₁) ^ t) (L₁ j * C₂ * (diagonal lam₂) ^ t) 0 0 :=
    fun j t ↦ by
      rw [hpow t]; dsimp only [L, C]
      rw [Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hΦ₀ : estInitCoeff A C γ k L =
      Matrix.fromBlocks Φ₀_u S₀ 0 ((diagonal lam₂) ^ k) := by
    rw [estInitCoeff_def, hpow k]
    ext (i | i) (j | j) <;>
      simp [Φ₀_u, S₀, estInitCoeff_def, hLCA, Matrix.sum_apply, Finset.sum_ite]
  have hΦw : ∀ s : Fin k, estProcCoeff A C γ k L s =
      Matrix.fromBlocks (Φw_u s) (Sw s) 0 ((diagonal lam₂) ^ (k - 1 - s.1)) := fun s ↦ by
    rw [estProcCoeff_def, hpow (k - 1 - s.1)]
    ext (i | i) (j | j) <;>
      simp [Φw_u, Sw, estProcCoeff_def, hLCA, Matrix.sum_apply, Finset.sum_ite]
  have htr_fb : ∀ (P₁ : Matrix n₁ n₁ ℂ) (P₂ : Matrix n₁ n₂ ℂ) (P₃ : Matrix n₂ n₁ ℂ)
      (P₄ : Matrix n₂ n₂ ℂ), (Matrix.fromBlocks P₁ P₂ P₃ P₄).trace = P₁.trace + P₄.trace :=
    fun _ _ _ _ ↦ by simp [Matrix.trace, Fintype.sum_sum_type]
  have htr_blk : ∀ (X : Matrix n₁ n₁ ℂ) (Y : Matrix n₁ n₂ ℂ) (Z : Matrix n₂ n₂ ℂ),
      (Matrix.fromBlocks X Y 0 Z * (Matrix.fromBlocks X Y 0 Z)ᴴ).trace =
        (X * Xᴴ).trace + (Y * Yᴴ).trace + (Z * Zᴴ).trace := fun X Y Z ↦ by
    rw [Matrix.fromBlocks_conjTranspose, conjTranspose_zero, Matrix.fromBlocks_multiply, htr_fb]
    simp only [Matrix.mul_zero, zero_add, Matrix.trace_add]
  have htr_L : ∀ j : Fin k, (if γ j.1 then L j * (L j)ᴴ else 0).trace =
      (if γ j.1 then L₁ j * (L₁ j)ᴴ else 0).trace := fun j ↦ by
    by_cases hγ : γ j.1
    · simp only [hγ, ↓reduceIte, L, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
        Matrix.fromRows_mul_fromCols, Matrix.zero_mul, htr_fb, Matrix.trace_zero, add_zero]
    · simp [hγ]
  have htr_eq : (linearEstErrorCov A C 1 1 1 γ k L).trace =
      (linearEstErrorCov (diagonal lam₁) C₁ 1 1 1 γ k L₁).trace + E₂.trace + H₂.trace := by
    rw [linearEstErrorCov_def, linearEstErrorCov_def, hΦ₀]
    simp only [Matrix.mul_one, Matrix.trace_add, Matrix.trace_sum, hΦw, htr_blk, htr_L,
      Finset.sum_add_distrib, E₂, H₂]
    dsimp only [Φ₀_u, Φw_u]; ring
  rw [htr_eq, map_add, map_add]
  have h1_nn : 0 ≤ RCLike.re (linearEstErrorCov (diagonal lam₁) C₁ 1 1 1 γ k L₁).trace := by
    have h := (posSemidef_linearEstErrorCov (diagonal lam₁) C₁ PosDef.one.posSemidef
      PosDef.one.posSemidef PosDef.one.posSemidef γ k L₁).trace_nonneg
    rw [RCLike.nonneg_iff] at h; exact h.1
  have hE_nn : 0 ≤ RCLike.re E₂.trace := by
    have hpsd : E₂.PosSemidef := (posSemidef_self_mul_conjTranspose S₀).add
      (posSemidef_sum Finset.univ fun s _ ↦ posSemidef_self_mul_conjTranspose (Sw s))
    have h := hpsd.trace_nonneg; rw [RCLike.nonneg_iff] at h; exact h.1
  linarith

private lemma re_trace_mul_conjTranspose_eq_sum_norm_sq {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (X : Matrix d₁ d₂ ℂ) :
    RCLike.re (X * Xᴴ).trace = ∑ i : d₁, ∑ j : d₂, ‖X i j‖ ^ 2 := by
  rw [Matrix.trace, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum, RCLike.star_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Complex.mul_conj, RCLike.re_to_complex, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma re_trace_sum_diagonal_pow_le {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₂] {k : ℕ} (F : Fin k → Matrix d₁ d₂ ℂ) (lam : d₂ → ℂ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hlam : ∀ i, ‖lam i‖ ≤ r) (P : Fin k → Prop) [DecidablePred P] (e : Fin k → ℕ)
    (he_inj : ∀ j₁ j₂ : Fin k, P j₁ → P j₂ → e j₁ = e j₂ → j₁ = j₂) :
    RCLike.re ((∑ j : Fin k, if P j then F j * (diagonal lam) ^ (e j) else 0) *
        (∑ j : Fin k, if P j then F j * (diagonal lam) ^ (e j) else 0)ᴴ).trace ≤
      (1 - r)⁻¹ * ∑ j : Fin k, if P j then r ^ (e j) * RCLike.re (F j * (F j)ᴴ).trace else 0 := by
  rw [re_trace_mul_conjTranspose_eq_sum_norm_sq]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : ∀ (s : Finset (Fin k)), (∀ j ∈ s, P j) →
      (∑ j ∈ s, r ^ (e j)) ≤ (1 - r)⁻¹ := fun s hs ↦ by
    have hinj : Set.InjOn e ↑s := fun j₁ hj₁ j₂ hj₂ heq ↦ he_inj j₁ j₂ (hs j₁ hj₁) (hs j₂ hj₂) heq
    have hsum_img : ∑ j ∈ s, r ^ (e j) = ∑ t ∈ s.image e, r ^ t :=
      (Finset.sum_image hinj).symm
    rw [hsum_img]
    let N : ℕ := (s.image e).sup id + 1
    have hsub : s.image e ⊆ Finset.range N := fun t ht ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht))
    calc ∑ t ∈ s.image e, r ^ t
        ≤ ∑ t ∈ Finset.range N, r ^ t := Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ pow_nonneg hr0 _
      _ ≤ (1 - r)⁻¹ := by
          rw [geom_sum_eq hr1.ne, ← neg_sub 1 (r ^ N), ← neg_sub 1 r, neg_div_neg_eq,
            div_le_iff₀ h1r, inv_mul_cancel₀ h1r.ne']
          linarith [pow_nonneg hr0 N]
  have hcs : ∀ (a : d₁) (b : d₂),
      ‖(∑ j : Fin k, if P j then F j * (diagonal lam) ^ (e j) else 0) a b‖ ^ 2 ≤
        (1 - r)⁻¹ * ∑ j : Fin k, if P j then r ^ (e j) * ‖F j a b‖ ^ 2 else 0 := fun a b ↦ by
    have hsum_ab : (∑ j : Fin k, if P j then F j * (diagonal lam) ^ (e j) else 0) a b =
        ∑ j ∈ Finset.univ.filter P, (F j * (diagonal lam) ^ (e j)) a b := by
      rw [Matrix.sum_apply, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hPj : P j <;> simp [hPj]
    have hnorm : ‖(∑ j : Fin k, if P j then F j * (diagonal lam) ^ (e j) else 0) a b‖ ≤
        ∑ j ∈ Finset.univ.filter P,
          Real.sqrt (r ^ (e j)) * (Real.sqrt (r ^ (e j)) * ‖F j a b‖) := by
      rw [hsum_ab]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [diagonal_pow, Matrix.mul_diagonal, Pi.pow_apply, norm_mul, norm_pow, ← mul_assoc,
        Real.mul_self_sqrt (pow_nonneg hr0 _), mul_comm (r ^ e j)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hlam b) _)
        (norm_nonneg _)
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter P)
        (fun j ↦ Real.sqrt (r ^ (e j))) (fun j ↦ Real.sqrt (r ^ (e j)) * ‖F j a b‖))
    have h1 : ∑ j ∈ Finset.univ.filter P, (Real.sqrt (r ^ (e j))) ^ 2 ≤ (1 - r)⁻¹ := by
      simpa only [Real.sq_sqrt (pow_nonneg hr0 _)] using
        hgeom (Finset.univ.filter P) fun j hj ↦ (Finset.mem_filter.mp hj).2
    have h2 : ∑ j ∈ Finset.univ.filter P, (Real.sqrt (r ^ (e j)) * ‖F j a b‖) ^ 2 =
        ∑ j : Fin k, if P j then r ^ (e j) * ‖F j a b‖ ^ 2 else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0 _)]
    rw [h2] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun j _ ↦ by
      split_ifs <;> positivity))
  calc ∑ a : d₁, ∑ b : d₂, ‖(∑ j : Fin k, if P j then F j * (diagonal lam) ^ (e j) else 0) a b‖ ^ 2
      ≤ ∑ a : d₁, ∑ b : d₂,
          (1 - r)⁻¹ * ∑ j : Fin k, if P j then r ^ (e j) * ‖F j a b‖ ^ 2 else 0 :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hcs a b
    _ = (1 - r)⁻¹ * ∑ j : Fin k, if P j then r ^ (e j) * RCLike.re (F j * (F j)ᴴ).trace else 0 := by
        simp_rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ (α := d₂))]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hPj : P j
        · simp only [hPj, ↓reduceIte, re_trace_mul_conjTranspose_eq_sum_norm_sq, Finset.mul_sum]
        · simp [hPj]

/-- **Eliminating strictly stable modes (boundedness)**: adjoining any strictly Schur-stable block
`diagonal lam₂` (`∀ i, ‖lam₂ i‖ < 1`) with arbitrary observation coupling `C₂` preserves expected
Riccati boundedness at every `p ∈ [0, 1]`. -/
theorem isExpectedRiccatiBounded_elim_stable (lam₁ : n₁ → ℂ) (lam₂ : n₂ → ℂ)
    (C₁ : Matrix m n₁ ℂ) (C₂ : Matrix m n₂ ℂ) (hstable : ∀ i : n₂, ‖lam₂ i‖ < 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hbdd : IsExpectedRiccatiBounded (diagonal lam₁) C₁ 1 1 1 p) :
    IsExpectedRiccatiBounded (diagonal (Sum.elim lam₁ lam₂)) (Matrix.fromCols C₁ C₂) 1 1 1 p := by
  let A : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ := diagonal (Sum.elim lam₁ lam₂)
  let C : Matrix m (n₁ ⊕ n₂) ℂ := Matrix.fromCols C₁ C₂
  have hr_ex : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i : n₂, ‖lam₂ i‖ ≤ r := by
    by_cases hne : (Finset.univ : Finset n₂).Nonempty
    · refine ⟨Finset.univ.sup' hne (fun i ↦ ‖lam₂ i‖), ?_, ?_, fun i ↦
        Finset.le_sup' (f := fun i : n₂ ↦ ‖lam₂ i‖) (Finset.mem_univ i)⟩
      · obtain ⟨i₀, hi₀⟩ := hne
        exact (norm_nonneg (lam₂ i₀)).trans (Finset.le_sup' (f := fun i : n₂ ↦ ‖lam₂ i‖) hi₀)
      · exact (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hstable i
    · exact ⟨0, le_rfl, zero_lt_one, fun i ↦ absurd ⟨i, Finset.mem_univ i⟩ hne⟩
  obtain ⟨r, hr0, hr1, hlam⟩ := hr_ex
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r2 : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith)
  let cC₂ : ℝ := RCLike.re (C₂ * C₂ᴴ).trace
  have hcC₂ : 0 ≤ cC₂ := by
    have h := (posSemidef_self_mul_conjTranspose C₂).trace_nonneg
    rw [RCLike.nonneg_iff] at h; exact h.1
  have hC₂_le : C₂ * C₂ᴴ ≤ (cC₂ : ℂ) • (1 : Matrix m m ℂ) :=
    posSemidef_le_re_trace_smul_one (posSemidef_self_mul_conjTranspose C₂)
  have hLC₂_tr : ∀ M : Matrix n₁ m ℂ,
      RCLike.re ((M * C₂) * (M * C₂)ᴴ).trace ≤ cC₂ * RCLike.re (M * Mᴴ).trace := fun M ↦ by
    have hdiff : ((cC₂ : ℂ) • (M * Mᴴ) - (M * C₂) * (M * C₂)ᴴ).PosSemidef := by
      rw [conjTranspose_mul, show (cC₂ : ℂ) • (M * Mᴴ) - M * C₂ * (C₂ᴴ * Mᴴ) =
          M * ((cC₂ : ℂ) • 1 - C₂ * C₂ᴴ) * Mᴴ by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]]
      exact (le_iff.mp hC₂_le).mul_mul_conjTranspose_same M
    have htr := hdiff.trace_nonneg
    rw [RCLike.nonneg_iff, Matrix.trace_sub, Matrix.trace_smul, map_sub, smul_eq_mul,
      RCLike.re_to_complex, Complex.re_ofReal_mul] at htr
    simp only [RCLike.re_to_complex] at htr ⊢; linarith [htr.1]
  obtain ⟨B₁, hB₁⟩ := (isExpectedRiccatiBounded_iff_trace_bdd PosDef.one.posSemidef
    PosDef.one.posSemidef PosDef.one hp).mp hbdd
  let d₂ : ℝ := (Fintype.card n₂ : ℝ)
  let B_tot : ℝ := (2 + 2 * (1 - r)⁻¹ * (1 + (1 - r)⁻¹) * cC₂) * B₁ + d₂ * (1 + (1 - r ^ 2)⁻¹)
  refine (isExpectedRiccatiBounded_iff_trace_bdd PosDef.one.posSemidef PosDef.one.posSemidef
    PosDef.one hp).mpr ⟨B_tot, fun k ↦ ?_⟩
  have hpath : ∀ γ : ℕ → Bool,
      RCLike.re (intermittentRiccati A C 1 1 1 γ k).trace ≤
        (2 + 2 * (1 - r)⁻¹ * (1 + (1 - r)⁻¹) * cC₂) *
          RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1 γ k).trace +
        d₂ * (1 + (1 - r ^ 2)⁻¹) := fun γ ↦ by
    let L₁ := kalmanOptimalGains (diagonal lam₁) C₁ 1 1 1 γ k
    let L : Fin k → Matrix (n₁ ⊕ n₂) m ℂ := fun j ↦ Matrix.fromRows (L₁ j) 0
    have hopt := intermittentRiccati_le_linearEstErrorCov A C PosDef.one.posSemidef
      PosDef.one.posSemidef PosDef.one γ k L
    have htr_opt : RCLike.re (intermittentRiccati A C 1 1 1 γ k).trace ≤
        RCLike.re (linearEstErrorCov A C 1 1 1 γ k L).trace := by
      have h := (le_iff.mp hopt).trace_nonneg
      rw [RCLike.nonneg_iff, Matrix.trace_sub, map_sub] at h; linarith [h.1]
    have hblk := linearEstErrorCov_blockDiag_zeroPad lam₁ lam₂ C₁ C₂ γ k L₁
    have hL₁_eq : linearEstErrorCov (diagonal lam₁) C₁ 1 1 1 γ k L₁ =
        intermittentRiccati (diagonal lam₁) C₁ 1 1 1 γ k :=
      linearEstErrorCov_kalmanOptimalGains (diagonal lam₁) C₁ PosDef.one.posSemidef
        PosDef.one.posSemidef PosDef.one γ k
    have hL₁_tr_sum : (∑ j : Fin k, if γ j.1 then RCLike.re (L₁ j * (L₁ j)ᴴ).trace else 0) ≤
        RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1 γ k).trace := by
      rw [← hL₁_eq, linearEstErrorCov_def, Matrix.trace_add, Matrix.trace_add, map_add, map_add]
      have h1 : 0 ≤ RCLike.re (estInitCoeff (diagonal lam₁) C₁ γ k L₁ * (1 : Matrix n₁ n₁ ℂ) *
          (estInitCoeff (diagonal lam₁) C₁ γ k L₁)ᴴ).trace := by
        have h := (PosDef.one.posSemidef.mul_mul_conjTranspose_same
          (estInitCoeff (diagonal lam₁) C₁ γ k L₁)).trace_nonneg
        rw [RCLike.nonneg_iff] at h; exact h.1
      have h2 : 0 ≤ RCLike.re (∑ s : Fin k, estProcCoeff (diagonal lam₁) C₁ γ k L₁ s *
          (1 : Matrix n₁ n₁ ℂ) * (estProcCoeff (diagonal lam₁) C₁ γ k L₁ s)ᴴ).trace := by
        have h := (posSemidef_sum Finset.univ fun s _ ↦
          PosDef.one.posSemidef.mul_mul_conjTranspose_same
            (estProcCoeff (diagonal lam₁) C₁ γ k L₁ s)).trace_nonneg
        rw [RCLike.nonneg_iff] at h; exact h.1
      have h3 : RCLike.re (∑ j : Fin k, if γ j.1 then L₁ j * (1 : Matrix m m ℂ) * (L₁ j)ᴴ
            else 0).trace =
          ∑ j : Fin k, if γ j.1 then RCLike.re (L₁ j * (L₁ j)ᴴ).trace else 0 := by
        rw [Matrix.trace_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by by_cases hγ : γ j.1 <;> simp [hγ]
      linarith
    -- Bound S₀*S₀ᴴ and ∑_s Sw(s)*Sw(s)ᴴ
    set S₀ : Matrix n₁ n₂ ℂ := -(∑ j : Fin k, if γ j.1 then L₁ j * C₂ * (diagonal lam₂) ^ j.1
      else 0)
    set Sw : Fin k → Matrix n₁ n₂ ℂ := fun s ↦ -(∑ j : Fin k, if γ j.1 ∧ s.1 < j.1 then
      L₁ j * C₂ * (diagonal lam₂) ^ (j.1 - 1 - s.1) else 0)
    have hS₀_bd : RCLike.re (S₀ * S₀ᴴ).trace ≤
        (1 - r)⁻¹ * cC₂ * RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1 γ k).trace := by
      have hneg : S₀ * S₀ᴴ = (∑ j : Fin k, if γ j.1 then L₁ j * C₂ * (diagonal lam₂) ^ j.1 else 0) *
          (∑ j : Fin k, if γ j.1 then L₁ j * C₂ * (diagonal lam₂) ^ j.1 else 0)ᴴ := by
        simp [S₀]
      rw [hneg]
      have h1 := re_trace_sum_diagonal_pow_le (fun j ↦ L₁ j * C₂) lam₂ hr0 hr1 hlam
        (fun j ↦ γ j.1 = true) (fun j ↦ j.1) (fun j₁ j₂ _ _ h ↦ Fin.ext h)
      refine h1.trans ?_
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1r.le)
      calc (∑ j : Fin k, if γ j.1 then r ^ j.1 * RCLike.re (L₁ j * C₂ * (L₁ j * C₂)ᴴ).trace else 0)
          ≤ ∑ j : Fin k, if γ j.1 then cC₂ * RCLike.re (L₁ j * (L₁ j)ᴴ).trace else 0 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_; by_cases hγ : γ j.1
            · simp only [hγ, ↓reduceIte]
              have hnn : 0 ≤ RCLike.re (L₁ j * C₂ * (L₁ j * C₂)ᴴ).trace := by
                have h := (posSemidef_self_mul_conjTranspose (L₁ j * C₂)).trace_nonneg
                rw [RCLike.nonneg_iff] at h; exact h.1
              exact (mul_le_of_le_one_left hnn (pow_le_one₀ hr0 hr1.le)).trans (hLC₂_tr (L₁ j))
            · simp [hγ]
        _ = cC₂ * ∑ j : Fin k, if γ j.1 then RCLike.re (L₁ j * (L₁ j)ᴴ).trace else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
              by_cases hγ : γ j.1 <;> simp [hγ]
        _ ≤ cC₂ * RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1 γ k).trace :=
            mul_le_mul_of_nonneg_left hL₁_tr_sum hcC₂
    have hSw_bd : RCLike.re (∑ s : Fin k, Sw s * (Sw s)ᴴ).trace ≤
        (1 - r)⁻¹ * (1 - r)⁻¹ * cC₂ *
          RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1 γ k).trace := by
      rw [Matrix.trace_sum, map_sum]
      have hSw_s : ∀ s : Fin k, RCLike.re (Sw s * (Sw s)ᴴ).trace ≤
          (1 - r)⁻¹ * ∑ j : Fin k, if γ j.1 ∧ s.1 < j.1 then
            r ^ (j.1 - 1 - s.1) * (cC₂ * RCLike.re (L₁ j * (L₁ j)ᴴ).trace) else 0 := fun s ↦ by
        have hneg : Sw s * (Sw s)ᴴ =
            (∑ j : Fin k, if γ j.1 ∧ s.1 < j.1 then
              L₁ j * C₂ * (diagonal lam₂) ^ (j.1 - 1 - s.1) else 0) *
            (∑ j : Fin k, if γ j.1 ∧ s.1 < j.1 then
              L₁ j * C₂ * (diagonal lam₂) ^ (j.1 - 1 - s.1) else 0)ᴴ := by simp [Sw]
        rw [hneg]
        refine (re_trace_sum_diagonal_pow_le (fun j ↦ L₁ j * C₂) lam₂ hr0 hr1 hlam
          (fun j ↦ γ j.1 = true ∧ s.1 < j.1) (fun j ↦ j.1 - 1 - s.1)
          (fun j₁ j₂ h₁ h₂ heq ↦ by ext; omega)).trans ?_
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (inv_nonneg.mpr h1r.le)
        split_ifs
        · exact mul_le_mul_of_nonneg_left (hLC₂_tr (L₁ j)) (pow_nonneg hr0 _)
        · exact le_rfl
      have hswap : (∑ s : Fin k, ∑ j : Fin k, if γ j.1 ∧ s.1 < j.1 then
            r ^ (j.1 - 1 - s.1) * (cC₂ * RCLike.re (L₁ j * (L₁ j)ᴴ).trace) else 0) ≤
          (1 - r)⁻¹ * cC₂ * RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1 γ k).trace := by
        rw [Finset.sum_comm]
        have hinner : ∀ j : Fin k, (∑ s : Fin k, if γ j.1 ∧ s.1 < j.1 then
              r ^ (j.1 - 1 - s.1) * (cC₂ * RCLike.re (L₁ j * (L₁ j)ᴴ).trace) else 0) ≤
            (1 - r)⁻¹ * cC₂ * (if γ j.1 then RCLike.re (L₁ j * (L₁ j)ᴴ).trace else 0) := fun j ↦ by
          by_cases hγ : γ j.1
          · simp only [hγ, true_and, ↓reduceIte]
            rw [show (∑ s : Fin k, if s.1 < j.1 then
                r ^ (j.1 - 1 - s.1) * (cC₂ * RCLike.re (L₁ j * (L₁ j)ᴴ).trace) else 0) =
                (∑ s : Fin k, if s.1 < j.1 then r ^ (j.1 - 1 - s.1) else 0) *
                  (cC₂ * RCLike.re (L₁ j * (L₁ j)ᴴ).trace) by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ by
                split_ifs <;> simp]
            have hgeo : (∑ s : Fin k, if s.1 < j.1 then r ^ (j.1 - 1 - s.1) else 0) ≤
                (1 - r)⁻¹ := by
              rw [← Finset.sum_filter]
              let f : Fin k → ℕ := fun s ↦ j.1 - 1 - s.1
              have hinj : Set.InjOn f ↑(Finset.univ.filter fun s : Fin k ↦ s.1 < j.1) :=
                fun s₁ hs₁ s₂ hs₂ heq ↦ by
                  rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
                  dsimp only [f] at heq; ext; omega
              have himg_sub : (Finset.univ.filter fun s : Fin k ↦ s.1 < j.1).image f ⊆
                  Finset.range j.1 := fun t ht ↦ by
                rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
                rw [Finset.mem_filter] at hs; rw [Finset.mem_range]; dsimp only [f]; omega
              calc ∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ s.1 < j.1), r ^ f s
                  = ∑ t ∈ (Finset.univ.filter (fun s : Fin k ↦ s.1 < j.1)).image f, r ^ t :=
                    (Finset.sum_image hinj).symm
                _ ≤ ∑ t ∈ Finset.range j.1, r ^ t :=
                    Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ pow_nonneg hr0 _)
                _ ≤ (1 - r)⁻¹ := by
                    rw [geom_sum_eq hr1.ne, ← neg_sub 1 (r ^ j.1), ← neg_sub 1 r, neg_div_neg_eq,
                      div_le_iff₀ h1r, inv_mul_cancel₀ h1r.ne']; linarith [pow_nonneg hr0 j.1]
            have hLnn : 0 ≤ RCLike.re (L₁ j * (L₁ j)ᴴ).trace := by
              have h := (posSemidef_self_mul_conjTranspose (L₁ j)).trace_nonneg
              rw [RCLike.nonneg_iff] at h; exact h.1
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hgeo (mul_nonneg hcC₂ hLnn)
          · simp [hγ]
        calc (∑ j : Fin k, ∑ s : Fin k, if γ j.1 ∧ s.1 < j.1 then
              r ^ (j.1 - 1 - s.1) * (cC₂ * RCLike.re (L₁ j * (L₁ j)ᴴ).trace) else 0)
            ≤ ∑ j : Fin k, (1 - r)⁻¹ * cC₂ *
                (if γ j.1 then RCLike.re (L₁ j * (L₁ j)ᴴ).trace else 0) :=
              Finset.sum_le_sum fun j _ ↦ hinner j
          _ = (1 - r)⁻¹ * cC₂ * ∑ j : Fin k, if γ j.1 then RCLike.re (L₁ j * (L₁ j)ᴴ).trace
                else 0 := (Finset.mul_sum ..).symm
          _ ≤ (1 - r)⁻¹ * cC₂ *
                RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1 γ k).trace :=
              mul_le_mul_of_nonneg_left hL₁_tr_sum (mul_nonneg (inv_nonneg.mpr h1r.le) hcC₂)
      calc (∑ s : Fin k, RCLike.re (Sw s * (Sw s)ᴴ).trace)
          ≤ (1 - r)⁻¹ * ∑ s : Fin k, ∑ j : Fin k, if γ j.1 ∧ s.1 < j.1 then
              r ^ (j.1 - 1 - s.1) * (cC₂ * RCLike.re (L₁ j * (L₁ j)ᴴ).trace) else 0 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun s _ ↦ hSw_s s
        _ ≤ (1 - r)⁻¹ * ((1 - r)⁻¹ * cC₂ *
              RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1 γ k).trace) :=
            mul_le_mul_of_nonneg_left hswap (inv_nonneg.mpr h1r.le)
        _ = (1 - r)⁻¹ * (1 - r)⁻¹ * cC₂ *
              RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1 γ k).trace := by ring
    -- Bound H₂
    have hpow_diag : ∀ t : ℕ, RCLike.re ((diagonal lam₂) ^ t * ((diagonal lam₂) ^ t)ᴴ).trace ≤
        d₂ * (r ^ 2) ^ t := fun t ↦ by
      rw [re_trace_mul_conjTranspose_eq_sum_norm_sq, diagonal_pow]
      calc ∑ i : n₂, ∑ j : n₂, ‖diagonal (fun a ↦ lam₂ a ^ t) i j‖ ^ 2
          = ∑ i : n₂, ‖lam₂ i‖ ^ (2 * t) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [diagonal_apply_ne _ (Ne.symm hji)])
              (fun h ↦ absurd (Finset.mem_univ i) h)]
            simp [← pow_mul, mul_comm t 2]
        _ ≤ ∑ _ : n₂, (r ^ 2) ^ t := Finset.sum_le_sum fun i _ ↦ by
            rw [pow_mul]; exact pow_le_pow_left₀ (by positivity)
              (pow_le_pow_left₀ (norm_nonneg _) (hlam i) 2) t
        _ = d₂ * (r ^ 2) ^ t := by simp [d₂]
    have hH₂_bd : RCLike.re (((diagonal lam₂) ^ k * ((diagonal lam₂) ^ k)ᴴ) +
        ∑ s : Fin k, (diagonal lam₂) ^ (k - 1 - s.1) * ((diagonal lam₂) ^ (k - 1 - s.1))ᴴ).trace ≤
        d₂ * (1 + (1 - r ^ 2)⁻¹) := by
      rw [Matrix.trace_add, map_add, Matrix.trace_sum, map_sum, mul_add, mul_one]
      refine add_le_add ((hpow_diag k).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (pow_le_one₀ (sq_nonneg r) (by nlinarith)))) ?_
      calc ∑ s : Fin k, RCLike.re ((diagonal lam₂) ^ (k - 1 - s.1) *
              ((diagonal lam₂) ^ (k - 1 - s.1))ᴴ).trace
          ≤ d₂ * ∑ s : Fin k, (r ^ 2) ^ (k - 1 - s.1) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun s _ ↦ hpow_diag _
        _ = d₂ * ∑ t ∈ Finset.range k, (r ^ 2) ^ t := by
            congr 1; cases k with | zero => simp | succ k' =>
              refine Finset.sum_nbij' (fun t : Fin (k' + 1) ↦ k' - t.1)
                (fun t ↦ ⟨k' - t, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) ?_ ?_ ?_ ?_ ?_
              · intro a _; have := a.2; simp only [Finset.mem_range]; omega
              · intro _ _; exact Finset.mem_univ _
              · intro a _; ext; dsimp only; have := a.2; omega
              · intro t ht; rw [Finset.mem_range] at ht; simp only; omega
              · intro _ _; simp
        _ ≤ d₂ * (1 - r ^ 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [geom_sum_eq (show r ^ 2 ≠ 1 by nlinarith), ← neg_sub 1 ((r ^ 2) ^ k),
              ← neg_sub 1 (r ^ 2), neg_div_neg_eq, div_le_iff₀ h1r2, inv_mul_cancel₀ h1r2.ne']
            linarith [pow_nonneg (sq_nonneg r) k]
    rw [hL₁_eq] at hblk
    have hE₂_bd : RCLike.re (S₀ * S₀ᴴ + ∑ s : Fin k, Sw s * (Sw s)ᴴ).trace ≤
        (1 - r)⁻¹ * (1 + (1 - r)⁻¹) * cC₂ *
          RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1 γ k).trace := by
      rw [Matrix.trace_add, map_add]; linarith [hS₀_bd, hSw_bd]
    calc RCLike.re (intermittentRiccati A C 1 1 1 γ k).trace
        ≤ RCLike.re (linearEstErrorCov A C 1 1 1 γ k L).trace := htr_opt
      _ ≤ 2 * RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1 γ k).trace +
            2 * RCLike.re (S₀ * S₀ᴴ + ∑ s : Fin k, Sw s * (Sw s)ᴴ).trace +
            RCLike.re ((diagonal lam₂) ^ k * ((diagonal lam₂) ^ k)ᴴ +
              ∑ s : Fin k, (diagonal lam₂) ^ (k - 1 - s.1) *
                ((diagonal lam₂) ^ (k - 1 - s.1))ᴴ).trace := hblk
      _ ≤ (2 + 2 * (1 - r)⁻¹ * (1 + (1 - r)⁻¹) * cC₂) *
            RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1 γ k).trace +
            d₂ * (1 + (1 - r ^ 2)⁻¹) := by linarith [hE₂_bd, hH₂_bd]
  have htr_exp_A : RCLike.re (expectedIntermittentRiccati A C 1 1 1 p k).trace =
      ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ * RCLike.re (intermittentRiccati A C 1 1 1
        (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k).trace := by
    rw [expectedIntermittentRiccati_def, Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.trace_smul, smul_eq_mul, RCLike.re_to_complex, RCLike.re_to_complex]
    exact Complex.re_ofReal_mul _ _
  have htr_exp_1 : RCLike.re (expectedIntermittentRiccati (diagonal lam₁) C₁ 1 1 1 p k).trace =
      ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ *
        RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1
          (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k).trace := by
    rw [expectedIntermittentRiccati_def, Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.trace_smul, smul_eq_mul, RCLike.re_to_complex, RCLike.re_to_complex]
    exact Complex.re_ofReal_mul _ _
  change RCLike.re (expectedIntermittentRiccati A C 1 1 1 p k).trace ≤ B_tot
  rw [htr_exp_A]
  have hconst_nn : 0 ≤ 2 + 2 * (1 - r)⁻¹ * (1 + (1 - r)⁻¹) * cC₂ := by positivity
  calc ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ *
          RCLike.re (intermittentRiccati A C 1 1 1
            (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k).trace
      ≤ ∑ σ : Fin k → Bool, bernoulliPrefixProb p σ *
          ((2 + 2 * (1 - r)⁻¹ * (1 + (1 - r)⁻¹) * cC₂) *
            RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1
              (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k).trace +
            d₂ * (1 + (1 - r ^ 2)⁻¹)) :=
        Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hpath _)
          (bernoulliPrefixProb_nonneg hp σ)
    _ = (2 + 2 * (1 - r)⁻¹ * (1 + (1 - r)⁻¹) * cC₂) *
          RCLike.re (expectedIntermittentRiccati (diagonal lam₁) C₁ 1 1 1 p k).trace +
        d₂ * (1 + (1 - r ^ 2)⁻¹) := by
        rw [htr_exp_1]
        have hstep : ∀ σ : Fin k → Bool,
            bernoulliPrefixProb p σ *
              ((2 + 2 * (1 - r)⁻¹ * (1 + (1 - r)⁻¹) * cC₂) *
                RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1
                  (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k).trace +
                d₂ * (1 + (1 - r ^ 2)⁻¹)) =
            (2 + 2 * (1 - r)⁻¹ * (1 + (1 - r)⁻¹) * cC₂) *
              (bernoulliPrefixProb p σ * RCLike.re (intermittentRiccati (diagonal lam₁) C₁ 1 1 1
                (fun i ↦ if h : i < k then σ ⟨i, h⟩ else false) k).trace) +
            bernoulliPrefixProb p σ * (d₂ * (1 + (1 - r ^ 2)⁻¹)) := fun σ ↦ by ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          sum_bernoulliPrefixProb, one_mul]
    _ ≤ B_tot := add_le_add_left (mul_le_mul_of_nonneg_left (hB₁ k) hconst_nn) _

/-- **Eliminating strictly stable modes (critical probability equality, nonempty-locus form)**:
adjoining any strictly Schur-stable block `diagonal lam₂` (`∀ i, ‖lam₂ i‖ < 1`) leaves
`normalizedCriticalProb` unchanged whenever `(diagonal lam₁, C₁)` has a nonempty boundedness set
on `[0, 1]`. -/
theorem normalizedCriticalProb_elim_stable_of_nonempty (lam₁ : n₁ → ℂ) (lam₂ : n₂ → ℂ)
    (C₁ : Matrix m n₁ ℂ) (C₂ : Matrix m n₂ ℂ) (hstable : ∀ i : n₂, ‖lam₂ i‖ < 1)
    (hne₁ : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
      IsExpectedRiccatiBounded (diagonal lam₁) C₁ 1 1 1 p}).Nonempty) :
    normalizedCriticalProb (diagonal (Sum.elim lam₁ lam₂)) (Matrix.fromCols C₁ C₂) =
      normalizedCriticalProb (diagonal lam₁) C₁ := by
  obtain ⟨p₀, hp₀, hbdd₀⟩ := hne₁
  have hne_full : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsExpectedRiccatiBounded
      (diagonal (Sum.elim lam₁ lam₂)) (Matrix.fromCols C₁ C₂) 1 1 1 p}).Nonempty :=
    ⟨p₀, hp₀, isExpectedRiccatiBounded_elim_stable lam₁ lam₂ C₁ C₂ hstable hp₀ hbdd₀⟩
  apply le_antisymm
  · rw [← (theorem_independent (diagonal (Sum.elim lam₁ lam₂)) (Matrix.fromCols C₁ C₂)
        PosDef.one PosDef.one PosDef.one).1,
      ← (theorem_independent (diagonal lam₁) C₁ PosDef.one PosDef.one PosDef.one).1]
    exact csInf_le_csInf ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨p₀, hp₀, hbdd₀⟩ fun p ⟨hp, hbdd⟩ ↦
      ⟨hp, isExpectedRiccatiBounded_elim_stable lam₁ lam₂ C₁ C₂ hstable hp hbdd⟩
  · let ℐ : Finset (n₁ ⊕ n₂) := Finset.univ.image Sum.inl
    let e : ℐ ≃ n₁ :=
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
          | Sum.inl i, _ => i
          | Sum.inr _, hx => False.elim (by simp [ℐ] at hx)
        invFun := fun i ↦ ⟨Sum.inl i, Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i)⟩
        left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl i => rfl | inr j => simp [ℐ] at hx
        right_inv := fun _ ↦ rfl }
    have hA_eq : (blockMatrix (diagonal (Sum.elim lam₁ lam₂)) ℐ) =
        (diagonal lam₁).submatrix e e := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      cases x with
      | inr _ => simp [ℐ] at hx
      | inl i => cases y with
        | inr _ => simp [ℐ] at hy
        | inl j => by_cases hij : i = j <;> simp [blockMatrix_apply, e, hij]
    have hC_eq : blockObs (Matrix.fromCols C₁ C₂) ℐ = C₁.submatrix id e := by
      ext r ⟨x, hx⟩; cases x with | inr _ => simp [ℐ] at hx | inl i => simp [blockObs_apply, e]
    calc normalizedCriticalProb (diagonal lam₁) C₁
        = normalizedCriticalProb ((diagonal lam₁).submatrix e e) (C₁.submatrix id e) :=
          (normalizedCriticalProb_submatrix_equiv e (diagonal lam₁) C₁).symm
      _ = normalizedCriticalProb (blockMatrix (diagonal (Sum.elim lam₁ lam₂)) ℐ)
            (blockObs (Matrix.fromCols C₁ C₂) ℐ) := by rw [hA_eq, hC_eq]
      _ ≤ normalizedCriticalProb (diagonal (Sum.elim lam₁ lam₂)) (Matrix.fromCols C₁ C₂) :=
          normalizedCriticalProb_block_le_of_nonempty _ _ ℐ hne_full

/-- **Eliminating strictly stable modes (critical probability equality)**: adjoining any strictly
Schur-stable block `diagonal lam₂` (`∀ i, ‖lam₂ i‖ < 1`) leaves `normalizedCriticalProb` unchanged
whenever `(diagonal lam₁, C₁)` is complex-detectable. -/
theorem normalizedCriticalProb_elim_stable (lam₁ : n₁ → ℂ) (lam₂ : n₂ → ℂ)
    (C₁ : Matrix m n₁ ℂ) (C₂ : Matrix m n₂ ℂ) (hstable : ∀ i : n₂, ‖lam₂ i‖ < 1)
    (hdet : IsComplexDetectable (diagonal lam₁) C₁) :
    normalizedCriticalProb (diagonal (Sum.elim lam₁ lam₂)) (Matrix.fromCols C₁ C₂) =
      normalizedCriticalProb (diagonal lam₁) C₁ :=
  normalizedCriticalProb_elim_stable_of_nonempty lam₁ lam₂ C₁ C₂ hstable
    ⟨1, ⟨by norm_num, by norm_num⟩, isExpectedRiccatiBounded_one_of_isComplexDetectable hdet⟩

end EliminateStableModes

section RelaxationTheorem

private lemma isObservable_smul_complex {n m : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {C : Matrix m n ℂ} (hobs : IsObservable A C) {c : ℂ} (hc : c ≠ 0) :
    IsObservable (c • A) C := by
  rw [isObservable_iff_forall_eq_zero] at hobs ⊢
  intro x hx
  refine hobs x fun k ↦ ?_
  have hck := hx k
  rw [smul_pow, Matrix.mul_smul, smul_mulVec] at hck
  exact (smul_eq_zero.mp hck).resolve_left (pow_ne_zero k hc)

/-- For a complex-detectable diagonal system `(diagonal lam, C)`, any principal submatrix on a
block `ℐ` of unstable/critically stable eigenvalues (`∀ i ∈ ℐ, 1 ≤ ‖lam i‖`) is observable. -/
theorem isObservable_block_of_isComplexDetectable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {lam : n → ℂ} {C : Matrix m n ℂ} (hdet : IsComplexDetectable (diagonal lam) C)
    {ℐ : Finset n} (hℐ : ∀ i ∈ ℐ, 1 ≤ ‖lam i‖) :
    IsObservable (blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) := by
  rw [isObservable_iff_pbh]
  intro μ v hv hAv
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hμ_eq : μ = lam i₀.1 := by
    have hrow := congrFun hAv i₀
    simp only [blockMatrix_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hrow
    exact (mul_right_cancel₀ hi₀ hrow).symm
  let vext : n → ℂ := fun j ↦ if hj : j ∈ ℐ then v ⟨j, hj⟩ else 0
  have hvext_ne : vext ≠ 0 := fun h0 ↦ hi₀ (by
    have h := congrFun h0 i₀.1
    simpa [vext, i₀.2] using h)
  have hAvext : diagonal lam *ᵥ vext = μ • vext := by
    ext j; by_cases hj : j ∈ ℐ
    · have hrow := congrFun hAv ⟨j, hj⟩
      simp only [blockMatrix_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hrow
      simpa [vext, hj, mulVec_diagonal] using hrow
    · simp [vext, hj, mulVec_diagonal]
  have hCvext : C *ᵥ vext = blockObs C ℐ *ᵥ v := by
    ext r; simp only [Matrix.mulVec, dotProduct, blockObs_apply]
    rw [← Finset.sum_subset (Finset.subset_univ ℐ) fun j _ hj ↦ by simp [vext, hj]]
    rw [← Finset.sum_coe_sort ℐ]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [vext, j.2]
  rw [← hCvext]
  exact hdet.mulVec_ne_zero_of_eigenvector hvext_ne hAvext (hμ_eq ▸ hℐ i₀.1 i₀.2)

private lemma equiv_sumCompl_diag_obs {n m : Type*} [Fintype n] [DecidableEq n] (lam : n → ℂ)
    (C : Matrix m n ℂ) (ℐ : Finset n) :
    let e : ℐ ⊕ (ℐᶜ : Finset n) ≃ n :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i ↦ if hi : i ∈ ℐ then Sum.inl ⟨i, hi⟩
          else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
        left_inv := fun x ↦ by
          cases x with
          | inl a => simp [a.2]
          | inr b => simp [Finset.mem_compl.mp b.2]
        right_inv := fun i ↦ by by_cases hi : i ∈ ℐ <;> simp [hi] }
    (diagonal lam).submatrix e e = diagonal (Sum.elim (fun i : ℐ ↦ lam i.1)
      (fun j : (ℐᶜ : Finset n) ↦ lam j.1)) ∧
    C.submatrix id e = Matrix.fromCols (blockObs C ℐ) (blockObs C ℐᶜ) := by
  intro e; constructor
  · ext (a | b) (c | d)
    · by_cases hac : a = c
      · subst hac; simp [e]
      · simp [e, hac, Subtype.val_injective.ne hac]
    · have hne : a.1 ≠ d.1 := fun heq ↦ (Finset.mem_compl.mp d.2) (heq ▸ a.2)
      simp [e, hne]
    · have hne : b.1 ≠ c.1 := fun heq ↦ (Finset.mem_compl.mp b.2) (heq.symm ▸ c.2)
      simp [e, hne]
    · by_cases hbd : b = d
      · subst hbd; simp [e]
      · simp [e, hbd, Subtype.val_injective.ne hbd]
  · ext r (a | b) <;> simp [e, blockObs_apply]

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Spectral relaxation**: for a complex-detectable diagonal system `(diagonal lam, C)`,
splitting into the unstable and critically stable subsystem `ℐ = {i | 1 ≤ ‖lam i‖}` and the
strictly stable complement gives `normalizedCriticalProb (diagonal lam) C =
normalizedCriticalProb A₁₂ C₁₂`, the radial scaling
`g α = normalizedCriticalProb ((α : ℂ) • blockMatrix (diagonal lam) ℐ) (blockObs C ℐ)` is
monotone on `[1, ∞)`, has a right limit `lim_{α → 1⁺} g α = sInf (g '' Set.Ioi 1)`, and satisfies
`normalizedCriticalProb (diagonal lam) C ≤ sInf (g '' Set.Ioi 1)`. -/
theorem theorem_relaxation (lam : n → ℂ) (C : Matrix m n ℂ)
    (hdet : IsComplexDetectable (diagonal lam) C) :
    let ℐ : Finset n := Finset.univ.filter fun i ↦ 1 ≤ ‖lam i‖
    let A₁₂ : Matrix ℐ ℐ ℂ := blockMatrix (diagonal lam) ℐ
    let C₁₂ : Matrix m ℐ ℂ := blockObs C ℐ
    let g : ℝ → ℝ := fun α ↦ normalizedCriticalProb ((α : ℂ) • A₁₂) C₁₂
    normalizedCriticalProb (diagonal lam) C = normalizedCriticalProb A₁₂ C₁₂ ∧
    MonotoneOn g (Set.Ici (1 : ℝ)) ∧
    Tendsto g (𝓝[>] (1 : ℝ)) (𝓝 (sInf (g '' Set.Ioi 1))) ∧
    normalizedCriticalProb (diagonal lam) C ≤ sInf (g '' Set.Ioi 1) := by
  intro ℐ A₁₂ C₁₂ g
  have hobs : IsObservable A₁₂ C₁₂ := isObservable_block_of_isComplexDetectable hdet fun i hi ↦ by
    simp only [ℐ, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
  have hobs_smul : ∀ α : ℝ, 1 ≤ α → IsObservable ((α : ℂ) • A₁₂) C₁₂ := fun α hα ↦
    isObservable_smul_complex hobs (by exact_mod_cast (zero_lt_one.trans_le hα).ne')
  have hbdd1 : ∀ α : ℝ, 1 ≤ α → IsExpectedRiccatiBounded ((α : ℂ) • A₁₂) C₁₂ 1 1 1 1 :=
    fun α hα ↦ isExpectedRiccatiBounded_one_of_isObservable (hobs_smul α hα)
  have heq_fc : normalizedCriticalProb (diagonal lam) C = normalizedCriticalProb A₁₂ C₁₂ := by
    let e : ℐ ⊕ (ℐᶜ : Finset n) ≃ n :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i ↦ if hi : i ∈ ℐ then Sum.inl ⟨i, hi⟩
          else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
        left_inv := fun x ↦ by
          cases x with
          | inl a => simp [a.2]
          | inr b => simp [Finset.mem_compl.mp b.2]
        right_inv := fun i ↦ by by_cases hi : i ∈ ℐ <;> simp [hi] }
    have hsplit := equiv_sumCompl_diag_obs lam C ℐ
    have hstable : ∀ j : (ℐᶜ : Finset n), ‖lam j.1‖ < 1 := fun j ↦ by
      have hj := Finset.mem_compl.mp j.2
      simpa only [ℐ, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hj
    have hne₁ : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
        IsExpectedRiccatiBounded A₁₂ C₁₂ 1 1 1 p}).Nonempty :=
      ⟨1, ⟨by norm_num, by norm_num⟩, isExpectedRiccatiBounded_one_of_isObservable hobs⟩
    have hA₁₂_eq : A₁₂ = diagonal (fun i : ℐ ↦ lam i.1) := blockMatrix_diagonal lam ℐ
    calc normalizedCriticalProb (diagonal lam) C
        = normalizedCriticalProb ((diagonal lam).submatrix e e) (C.submatrix id e) :=
          (normalizedCriticalProb_submatrix_equiv e (diagonal lam) C).symm
      _ = normalizedCriticalProb (diagonal (Sum.elim (fun i : ℐ ↦ lam i.1)
            (fun j : (ℐᶜ : Finset n) ↦ lam j.1)))
            (Matrix.fromCols C₁₂ (blockObs C ℐᶜ)) := by rw [hsplit.1, hsplit.2]
      _ = normalizedCriticalProb A₁₂ C₁₂ := by
          rw [hA₁₂_eq]
          exact normalizedCriticalProb_elim_stable_of_nonempty _ _ C₁₂ (blockObs C ℐᶜ)
            hstable (by simpa only [← hA₁₂_eq] using hne₁)
  have hmono : MonotoneOn g (Set.Ici (1 : ℝ)) := fun α₁ hα₁ α₂ hα₂ hle ↦
    normalizedCriticalProb_smul_le_of_nonempty A₁₂ C₁₂ (zero_le_one.trans hα₁) hle
      ⟨1, ⟨by norm_num, by norm_num⟩, hbdd1 α₂ hα₂⟩
  have hmono_Ioi : MonotoneOn g (Set.Ioi (1 : ℝ)) := hmono.mono Set.Ioi_subset_Ici_self
  have hbdd_below : BddBelow (g '' Set.Ioi 1) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact criticalArrivalProb_nonneg _ _ _ _ _⟩
  have hle_sInf : normalizedCriticalProb (diagonal lam) C ≤ sInf (g '' Set.Ioi 1) := by
    rw [heq_fc]
    refine le_csInf ((Set.nonempty_Ioi (a := (1 : ℝ))).image g) ?_
    rintro _ ⟨α, hα, rfl⟩
    have hg1 : normalizedCriticalProb A₁₂ C₁₂ = g 1 := by simp [g]
    rw [hg1]; exact hmono le_rfl hα.le hα.le
  exact ⟨heq_fc, hmono, hmono_Ioi.tendsto_nhdsGT hbdd_below, hle_sInf⟩

/-- **Spectral relaxation in explicit three-block form**: for diagonal blocks `lam₁` (unstable),
`lam₂` (critically stable), `lam₃` (stable) with complex detectability,
`f_c(A, C) ≤ lim_{α → 1⁺} f_c(α • diag(A₁, A₂), [C₁, C₂])`. -/
theorem theorem_relaxation_diag_blocks {n₁ n₂ n₃ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype n₃] [DecidableEq n₃]
    (lam₁ : n₁ → ℂ) (lam₂ : n₂ → ℂ) (lam₃ : n₃ → ℂ)
    (C₁ : Matrix m n₁ ℂ) (C₂ : Matrix m n₂ ℂ) (C₃ : Matrix m n₃ ℂ)
    (hdet : IsComplexDetectable (diagonal (Sum.elim (Sum.elim lam₁ lam₂) lam₃))
      (Matrix.fromCols (Matrix.fromCols C₁ C₂) C₃))
    (h₁ : ∀ i : n₁, 1 < ‖lam₁ i‖) (h₂ : ∀ i : n₂, ‖lam₂ i‖ = 1) (h₃ : ∀ i : n₃, ‖lam₃ i‖ < 1) :
    let A₁₂ := diagonal (Sum.elim lam₁ lam₂)
    let C₁₂ := Matrix.fromCols C₁ C₂
    let g : ℝ → ℝ := fun α ↦ normalizedCriticalProb ((α : ℂ) • A₁₂) C₁₂
    MonotoneOn g (Set.Ici (1 : ℝ)) ∧
    Tendsto g (𝓝[>] (1 : ℝ)) (𝓝 (sInf (g '' Set.Ioi 1))) ∧
    normalizedCriticalProb (diagonal (Sum.elim (Sum.elim lam₁ lam₂) lam₃))
      (Matrix.fromCols (Matrix.fromCols C₁ C₂) C₃) ≤ sInf (g '' Set.Ioi 1) := by
  intro A₁₂ C₁₂ g
  let lam := Sum.elim (Sum.elim lam₁ lam₂) lam₃
  let C := Matrix.fromCols (Matrix.fromCols C₁ C₂) C₃
  let ℐ : Finset ((n₁ ⊕ n₂) ⊕ n₃) := Finset.univ.filter fun i ↦ 1 ≤ ‖lam i‖
  have hℐ_eq : ℐ = Finset.univ.image Sum.inl := by
    ext x; rcases x with (i | j) | k
    · simp [ℐ, lam, (h₁ i).le]
    · simp [ℐ, lam, h₂ j]
    · simp [ℐ, lam, not_le.mpr (h₃ k)]
  let e : ℐ ≃ (n₁ ⊕ n₂) :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | Sum.inl p, _ => p
        | Sum.inr _, hx => False.elim (by simp [hℐ_eq] at hx)
      invFun := fun p ↦ ⟨Sum.inl p, by simp [hℐ_eq]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl _ => rfl | inr _ => simp [hℐ_eq] at hx
      right_inv := fun _ ↦ rfl }
  have hA_eq : blockMatrix (diagonal lam) ℐ = A₁₂.submatrix e e := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rcases x with p | _
    · rcases y with q | _
      · by_cases hpq : p = q
        · subst hpq; simp [A₁₂, lam, e]
        · simp [A₁₂, lam, e, hpq]
      · simp [hℐ_eq] at hy
    · simp [hℐ_eq] at hx
  have hC_eq : blockObs C ℐ = C₁₂.submatrix id e := by
    ext r ⟨x, hx⟩; cases x with | inl p => simp [C, C₁₂, e] | inr _ => simp [hℐ_eq] at hx
  have hg_eq : ∀ α : ℝ, g α = normalizedCriticalProb
      ((α : ℂ) • blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) := fun α ↦ by
    dsimp only [g]
    have hsm : ((α : ℂ) • A₁₂).submatrix e e = (α : ℂ) • blockMatrix (diagonal lam) ℐ := by
      rw [hA_eq]; ext a b; simp
    rw [← normalizedCriticalProb_submatrix_equiv e ((α : ℂ) • A₁₂) C₁₂, hsm, hC_eq]
  have hrel := theorem_relaxation lam C hdet
  have hg_fun : g = fun α : ℝ ↦ normalizedCriticalProb
      ((α : ℂ) • blockMatrix (diagonal lam) ℐ) (blockObs C ℐ) := funext hg_eq
  rw [hg_fun]
  exact ⟨hrel.2.1, hrel.2.2.1, hrel.2.2.2⟩

end RelaxationTheorem

end SpectralRelaxation

end Papers.arxiv_1005_2442
