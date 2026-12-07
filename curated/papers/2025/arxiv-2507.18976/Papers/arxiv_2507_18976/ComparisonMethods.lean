module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costanza Conti, Sergio López-Ureña,
   Dionisio F. Yáñez, "Weighted least squares subdivision schemes for noisy data on triangular
   meshes", arXiv:2507.18976, https://arxiv.org/abs/2507.18976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18976.WLS
public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import Mathlib.Algebra.Order.Star.Real

/-!
# Scattered Data Comparison Methods and 3D Surface Local-Frame Subdivision

This module formalizes the scattered-data comparison methods of Section 6.1, the discrete error
metrics of Section 6.2, and the local-frame 3D surface subdivision step of Section 6.3 from
Conti, López-Ureña, and Yáñez, *Weighted least squares subdivision schemes for noisy data on
triangular meshes* (`arXiv:2507.18976`), under standard Lean axioms.

## Main declarations

* **Moving least squares / local linear regression**: `Papers.arxiv_2507_18976.mlsWeight`,
  `Papers.arxiv_2507_18976.mlsObjective`, `Papers.arxiv_2507_18976.mlsApprox`,
  `Papers.arxiv_2507_18976.mlsApprox_isMinimizer`,
  `Papers.arxiv_2507_18976.mlsApprox_affine_reproduction`.
* **Generalized Shepard method**: `Papers.arxiv_2507_18976.shepardObjective`,
  `Papers.arxiv_2507_18976.shepardApprox`,
  `Papers.arxiv_2507_18976.shepardApprox_eq_argmin_const`,
  `Papers.arxiv_2507_18976.shepardApprox_const_reproduction`.
* **Least squares radial basis functions (RBF)**: `Papers.arxiv_2507_18976.rbfBasis`,
  `Papers.arxiv_2507_18976.rbfCollocMatrix`, `Papers.arxiv_2507_18976.rbfEval`,
  `Papers.arxiv_2507_18976.rbfLeastSquaresObj`,
  `Papers.arxiv_2507_18976.rbfLeastSquaresObj_iff_isLeastSquaresSol`,
  `Papers.arxiv_2507_18976.existsUnique_rbfLeastSquares_of_fullRank`.
* **Least squares tensor-product B-splines (TPBS)**: `Papers.arxiv_2507_18976.tpbsBasis`,
  `Papers.arxiv_2507_18976.tpbsCollocMatrix`, `Papers.arxiv_2507_18976.tpbsEval`,
  `Papers.arxiv_2507_18976.tpbsLeastSquaresObj`,
  `Papers.arxiv_2507_18976.tpbsLeastSquaresObj_iff_isLeastSquaresSol`,
  `Papers.arxiv_2507_18976.existsUnique_tpbsLeastSquares_of_fullRank`.
* **Error metrics**: `Papers.arxiv_2507_18976.errL2`, `Papers.arxiv_2507_18976.errLInf`,
  `Papers.arxiv_2507_18976.errL2_nonneg`, `Papers.arxiv_2507_18976.errLInf_nonneg`,
  `Papers.arxiv_2507_18976.errL2_le_errLInf`.
* **3D local-frame surface subdivision**: `Papers.arxiv_2507_18976.R3`,
  `Papers.arxiv_2507_18976.LocalFrame3D`, `Papers.arxiv_2507_18976.stdLocalFrame3D`,
  `Papers.arxiv_2507_18976.tiltedLocalFrame3D`, `Papers.arxiv_2507_18976.localCoords3D`,
  `Papers.arxiv_2507_18976.fromLocalCoords3D`, `Papers.arxiv_2507_18976.surfaceStencil3D`,
  `Papers.arxiv_2507_18976.surfaceSubdivStep`,
  `Papers.arxiv_2507_18976.surfaceSubdivStep_plane_reproduction`.

## Source correspondence

* Section 6.1, Moving Least Squares / LLR (`\eqref{def:LLR}`): `mlsWeight`,
  `mlsObjective`, `mlsApprox`, `mlsApprox_isMinimizer`, `mlsApprox_affine_reproduction`.
* Section 6.1, Generalized Shepard method (`\eqref{shepardgen}`): `shepardObjective`,
  `shepardApprox`, `shepardApprox_eq_argmin_const`, `shepardApprox_const_reproduction`.
* Section 6.1, Least squares RBF method (`\eqref{rbfapprox}`): `rbfBasis`, `rbfCollocMatrix`,
  `rbfEval`, `rbfLeastSquaresObj`, `rbfLeastSquaresObj_iff_isLeastSquaresSol`,
  `existsUnique_rbfLeastSquares_of_fullRank`.
* Section 6.1, Least squares Tensor-Product B-Splines (`\eqref{splineapprox}`): `tpbsBasis`,
  `tpbsCollocMatrix`, `tpbsEval`, `tpbsLeastSquaresObj`,
  `tpbsLeastSquaresObj_iff_isLeastSquaresSol`, `existsUnique_tpbsLeastSquares_of_fullRank`.
* Section 6.2, Error metrics $E_2$ and $E_\infty$: `errL2`, `errLInf`,
  `errL2_nonneg`, `errLInf_nonneg`, `errL2_le_errLInf`.
* Section 6.3, 3D local reference frames and surface
  subdivision: `R3`, `LocalFrame3D`, `localCoords3D`, `fromLocalCoords3D`, `surfaceStencil3D`,
  `surfaceSubdivStep`, `surfaceSubdivStep_plane_reproduction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_18976

open scoped BigOperators Matrix

/-! ### Section 6.1: Moving Least Squares (LLR) -/

/-- Compactly supported radial MLS weight evaluated at normalized distance `dist vHat v / L`,
truncated to `0` when `dist vHat v / L > 1`. -/
noncomputable def mlsWeight (W : ℝ → ℝ) (L : ℝ) (vHat v : R2) : ℝ :=
  if dist vHat v / L ≤ 1 then W (dist vHat v / L) else 0

/-- Definitional unfolding of `mlsWeight`. -/
theorem mlsWeight_def (W : ℝ → ℝ) (L : ℝ) (vHat v : R2) :
    mlsWeight W L vHat v = if dist vHat v / L ≤ 1 then W (dist vHat v / L) else 0 := rfl

/-- When `W` vanishes on `(1, ∞)`, `mlsWeight` agrees directly with `W (dist vHat v / L)`. -/
theorem mlsWeight_eq_apply_of_vanish {W : ℝ → ℝ} (hW : ∀ t, 1 < t → W t = 0) (L : ℝ)
    (vHat v : R2) : mlsWeight W L vHat v = W (dist vHat v / L) := by
  rw [mlsWeight_def]
  split_ifs with h
  · rfl
  · exact (hW _ (lt_of_not_ge h)).symm

/-- Outside the normalized unit ball `dist vHat v / L > 1`, `mlsWeight` vanishes. -/
theorem mlsWeight_eq_zero_of_gt (W : ℝ → ℝ) {L : ℝ} {vHat v : R2}
    (h : 1 < dist vHat v / L) : mlsWeight W L vHat v = 0 := by
  simp [mlsWeight_def, not_le_of_gt h]

/-- Nonnegativity of `mlsWeight` whenever `W` is nonnegative on `[0, 1]`. -/
theorem mlsWeight_nonneg {W : ℝ → ℝ} (hW : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ W t) {L : ℝ}
    (hL : 0 ≤ L) (vHat v : R2) : 0 ≤ mlsWeight W L vHat v := by
  rw [mlsWeight_def]
  split_ifs with h
  · exact hW _ ⟨div_nonneg dist_nonneg hL, h⟩
  · exact le_rfl

/-- Local linear regression (MLS) weighted least squares objective at target point `vHat`. -/
noncomputable def mlsObjective {ι : Type*} (s : Finset ι) (v : ι → R2) (W : ℝ → ℝ) (L : ℝ)
    (z : ι → ℝ) (vHat : R2) (a : Fin 3 → ℝ) : ℝ :=
  wlsObjective s v (fun i ↦ W (dist vHat (v i) / L)) z a

/-- Definitional unfolding of `mlsObjective` in terms of `wlsObjective`. -/
theorem mlsObjective_def {ι : Type*} (s : Finset ι) (v : ι → R2) (W : ℝ → ℝ) (L : ℝ)
    (z : ι → ℝ) (vHat : R2) (a : Fin 3 → ℝ) :
    mlsObjective s v W L z vHat a =
      wlsObjective s v (fun i ↦ W (dist vHat (v i) / L)) z a := rfl

/-- Explicit sum representation of `mlsObjective`. -/
theorem mlsObjective_eq_sum {ι : Type*} (s : Finset ι) (v : ι → R2) (W : ℝ → ℝ) (L : ℝ)
    (z : ι → ℝ) (vHat : R2) (a : Fin 3 → ℝ) :
    mlsObjective s v W L z vHat a =
      ∑ i ∈ s, W (dist vHat (v i) / L) * (affinePolyEval a (v i) - z i) ^ 2 := by
  rw [mlsObjective_def, wlsObjective_def]

/-- When `W` vanishes on `(1, ∞)`, `mlsObjective` agrees with `wlsObjective` weighted by
`mlsWeight`. -/
theorem mlsObjective_eq_wlsObjective_mlsWeight {ι : Type*} (s : Finset ι) (v : ι → R2)
    {W : ℝ → ℝ} (hW : ∀ t, 1 < t → W t = 0) (L : ℝ) (z : ι → ℝ) (vHat : R2) (a : Fin 3 → ℝ) :
    mlsObjective s v W L z vHat a =
      wlsObjective s v (fun i ↦ mlsWeight W L vHat (v i)) z a := by
  have hwt : (fun i ↦ W (dist vHat (v i) / L)) = fun i ↦ mlsWeight W L vHat (v i) :=
    funext fun i ↦ (mlsWeight_eq_apply_of_vanish hW L vHat (v i)).symm
  rw [mlsObjective_def, hwt]

/-- Nonnegativity of `mlsObjective` when all radial weights on `s` are nonnegative. -/
theorem mlsObjective_nonneg {ι : Type*} {s : Finset ι} {v : ι → R2} {W : ℝ → ℝ} {L : ℝ}
    {z : ι → ℝ} {vHat : R2} (hw : ∀ i ∈ s, 0 ≤ W (dist vHat (v i) / L)) (a : Fin 3 → ℝ) :
    0 ≤ mlsObjective s v W L z vHat a :=
  wlsObjective_nonneg hw a

/-- Moving least squares (local linear regression) degree-$1$ approximation at `vHat`. -/
noncomputable def mlsApprox {ι : Type*} (s : Finset ι) (v : ι → R2) (W : ℝ → ℝ) (L : ℝ)
    (z : ι → ℝ) (vHat : R2) : ℝ :=
  wlsEval s v (fun i ↦ W (dist vHat (v i) / L)) z vHat

/-- Definitional unfolding of `mlsApprox`. -/
theorem mlsApprox_def {ι : Type*} (s : Finset ι) (v : ι → R2) (W : ℝ → ℝ) (L : ℝ)
    (z : ι → ℝ) (vHat : R2) :
    mlsApprox s v W L z vHat = wlsEval s v (fun i ↦ W (dist vHat (v i) / L)) z vHat := rfl

/-- When `W` vanishes on `(1, ∞)`, `mlsApprox` agrees with `wlsEval` weighted by `mlsWeight`. -/
theorem mlsApprox_eq_wlsEval_mlsWeight {ι : Type*} (s : Finset ι) (v : ι → R2) {W : ℝ → ℝ}
    (hW : ∀ t, 1 < t → W t = 0) (L : ℝ) (z : ι → ℝ) (vHat : R2) :
    mlsApprox s v W L z vHat =
      wlsEval s v (fun i ↦ mlsWeight W L vHat (v i)) z vHat := by
  have hwt : (fun i ↦ W (dist vHat (v i) / L)) = fun i ↦ mlsWeight W L vHat (v i) :=
    funext fun i ↦ (mlsWeight_eq_apply_of_vanish hW L vHat (v i)).symm
  rw [mlsApprox_def, hwt]

/-- Any minimizer `a` of `mlsObjective` evaluates to `mlsApprox` at `vHat`, under nonnegative
weights and nonsingular normal matrix. -/
theorem mlsApprox_eq_affinePoly_of_isMinimizer {ι : Type*} {s : Finset ι} {v : ι → R2}
    {W : ℝ → ℝ} {L : ℝ} {z : ι → ℝ} {vHat : R2}
    (hw : ∀ i ∈ s, 0 ≤ W (dist vHat (v i) / L))
    (hdet : (normalMatrix s v (fun i ↦ W (dist vHat (v i) / L))).det ≠ 0)
    {a : Fin 3 → ℝ}
    (ha : ∀ b : Fin 3 → ℝ, mlsObjective s v W L z vHat a ≤ mlsObjective s v W L z vHat b) :
    mlsApprox s v W L z vHat = affinePolyEval a vHat :=
  (wlsEval_eq_affinePoly_of_isMinimizer hw hdet ha vHat).symm

/-- Existence and uniqueness of a degree-$1$ polynomial minimizer `p` of `mlsObjective`, whose
evaluation at `vHat` equals `mlsApprox`. -/
theorem mlsApprox_isMinimizer {ι : Type*} {s : Finset ι} {v : ι → R2} {W : ℝ → ℝ} {L : ℝ}
    {z : ι → ℝ} {vHat : R2}
    (hw : ∀ i ∈ s, 0 ≤ W (dist vHat (v i) / L))
    (hdet : (normalMatrix s v (fun i ↦ W (dist vHat (v i) / L))).det ≠ 0) :
    ∃! p : Fin 3 → ℝ,
      (∀ q : Fin 3 → ℝ, mlsObjective s v W L z vHat p ≤ mlsObjective s v W L z vHat q) ∧
        mlsApprox s v W L z vHat = affinePolyEval p vHat := by
  obtain ⟨p, hpmin, hpuniq⟩ :=
    existsUnique_isMinimizer_wlsObjective (z := z) hw hdet
  refine ⟨p, ⟨hpmin, (wlsEval_eq_affinePoly_of_isMinimizer hw hdet hpmin vHat).symm⟩, ?_⟩
  rintro q ⟨hqmin, _⟩
  exact hpuniq q hqmin

/-- Affine polynomial reproduction for `mlsApprox`: if `z` samples an affine polynomial `p` on
`s`, the weights are nonnegative, and the normal matrix is nonsingular, then `mlsApprox`
reproduces `affinePolyEval p vHat`. -/
theorem mlsApprox_affine_reproduction {ι : Type*} {s : Finset ι} {v : ι → R2} {W : ℝ → ℝ}
    {L : ℝ} {z : ι → ℝ} {vHat : R2}
    (hw : ∀ i ∈ s, 0 ≤ W (dist vHat (v i) / L))
    (hdet : (normalMatrix s v (fun i ↦ W (dist vHat (v i) / L))).det ≠ 0)
    (p : Fin 3 → ℝ) (hz : ∀ i ∈ s, z i = affinePolyEval p (v i)) :
    mlsApprox s v W L z vHat = affinePolyEval p vHat :=
  wlsEval_affine_reproduction hw hdet p hz vHat

/-- Non-vacuity witness for `mlsApprox`: on three non-collinear planar vertices with positive hat
weights `W(t) = 1 - t` and `L = 2`, the normal matrix is nonsingular and `mlsApprox` reproduces
the affine polynomial `1 + 2 x + 3 y` at `(1 / 3, 1 / 3)`. -/
theorem exists_mlsApprox_witness :
    let v : Fin 3 → R2 := ![mkR2 0 0, mkR2 1 0, mkR2 0 1]
    let W : ℝ → ℝ := fun t ↦ 1 - t
    let L : ℝ := 2
    let vHat : R2 := mkR2 (1 / 3) (1 / 3)
    let p : Fin 3 → ℝ := ![1, 2, 3]
    let z : Fin 3 → ℝ := fun i ↦ affinePolyEval p (v i)
    (∀ i, 0 < W (dist vHat (v i) / L)) ∧
      (normalMatrix Finset.univ v (fun i ↦ W (dist vHat (v i) / L))).det ≠ 0 ∧
      mlsApprox Finset.univ v W L z vHat = affinePolyEval p vHat := by
  intro v W L vHat p z
  have hw : ∀ i : Fin 3, 0 < W (dist vHat (v i) / L) := by
    intro i
    have hsq : dist vHat (v i) ^ 2 < 4 := by
      fin_cases i <;>
        · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
          simp [v, vHat, Real.dist_eq]
          norm_num
    have hlt : dist vHat (v i) < 2 := by
      nlinarith [dist_nonneg (x := vHat) (y := v i)]
    have hdiv : dist vHat (v i) / L < 1 := (div_lt_one (by norm_num [L])).mpr hlt
    dsimp [W]
    linarith
  have hnc : ∃ a ∈ (Finset.univ : Finset (Fin 3)), ∃ b ∈ (Finset.univ : Finset (Fin 3)),
      ∃ c ∈ (Finset.univ : Finset (Fin 3)), det3Pts (v a) (v b) (v c) ≠ 0 := by
    refine ⟨0, Finset.mem_univ 0, 1, Finset.mem_univ 1, 2, Finset.mem_univ 2, ?_⟩
    rw [det3Pts_eq]
    simp [v]
  have hdet : (normalMatrix Finset.univ v (fun i ↦ W (dist vHat (v i) / L))).det ≠ 0 :=
    (det_normalMatrix_pos_of_noncollinear (fun i _ ↦ hw i) hnc).ne'
  exact ⟨hw, hdet, mlsApprox_affine_reproduction (fun i _ ↦ (hw i).le) hdet p fun _ _ ↦ rfl⟩

/-! ### Section 6.1: Generalized Shepard Method -/

/-- Constant-polynomial weighted least squares objective for the generalized Shepard method. -/
noncomputable def shepardObjective {ι : Type*} (s : Finset ι) (v : ι → R2) (W : ℝ → ℝ) (L : ℝ)
    (z : ι → ℝ) (vHat : R2) (c : ℝ) : ℝ :=
  ∑ i ∈ s, W (dist vHat (v i) / L) * (c - z i) ^ 2

/-- Definitional unfolding of `shepardObjective`. -/
theorem shepardObjective_def {ι : Type*} (s : Finset ι) (v : ι → R2) (W : ℝ → ℝ) (L : ℝ)
    (z : ι → ℝ) (vHat : R2) (c : ℝ) :
    shepardObjective s v W L z vHat c =
      ∑ i ∈ s, W (dist vHat (v i) / L) * (c - z i) ^ 2 := rfl

/-- Nonnegativity of `shepardObjective` when all radial weights on `s` are nonnegative. -/
theorem shepardObjective_nonneg {ι : Type*} {s : Finset ι} {v : ι → R2} {W : ℝ → ℝ} {L : ℝ}
    {z : ι → ℝ} {vHat : R2} (hw : ∀ i ∈ s, 0 ≤ W (dist vHat (v i) / L)) (c : ℝ) :
    0 ≤ shepardObjective s v W L z vHat c :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)

/-- Generalized Shepard approximation `p_0(vHat)` as the weighted average of the data values. -/
noncomputable def shepardApprox {ι : Type*} (s : Finset ι) (v : ι → R2) (W : ℝ → ℝ) (L : ℝ)
    (z : ι → ℝ) (vHat : R2) : ℝ :=
  (∑ i ∈ s, z i * W (dist vHat (v i) / L)) / (∑ j ∈ s, W (dist vHat (v j) / L))

/-- Definitional unfolding of `shepardApprox`. -/
theorem shepardApprox_def {ι : Type*} (s : Finset ι) (v : ι → R2) (W : ℝ → ℝ) (L : ℝ)
    (z : ι → ℝ) (vHat : R2) :
    shepardApprox s v W L z vHat =
      (∑ i ∈ s, z i * W (dist vHat (v i) / L)) / (∑ j ∈ s, W (dist vHat (v j) / L)) := rfl

/-- Variational characterization of the generalized Shepard approximation: when the weights on
`s` have positive sum, `c` minimizes the constant-polynomial weighted least squares objective if
and only if `c = shepardApprox s v W L z vHat`. -/
theorem shepardApprox_eq_argmin_const {ι : Type*} {s : Finset ι} {v : ι → R2} {W : ℝ → ℝ}
    {L : ℝ} {z : ι → ℝ} {vHat : R2}
    (hsum : 0 < ∑ j ∈ s, W (dist vHat (v j) / L)) (c : ℝ) :
    (∀ b : ℝ,
      ∑ i ∈ s, W (dist vHat (v i) / L) * (c - z i) ^ 2 ≤
        ∑ i ∈ s, W (dist vHat (v i) / L) * (b - z i) ^ 2) ↔
      c = shepardApprox s v W L z vHat := by
  let w : ι → ℝ := fun i ↦ W (dist vHat (v i) / L)
  let S : ℝ := ∑ j ∈ s, w j
  let c₀ : ℝ := shepardApprox s v W L z vHat
  have hS_ne : S ≠ 0 := ne_of_gt hsum
  have hfirst : ∑ i ∈ s, w i * (c₀ - z i) = 0 := by
    have hsplit : ∑ i ∈ s, w i * (c₀ - z i) =
        c₀ * (∑ i ∈ s, w i) - ∑ i ∈ s, z i * w i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring
    rw [hsplit]
    have hc₀ : c₀ * S = ∑ i ∈ s, z i * w i := by
      dsimp [c₀, shepardApprox, S, w]
      exact div_mul_cancel₀ _ hS_ne
    change c₀ * S - ∑ i ∈ s, z i * w i = 0
    linarith
  have hquad : ∀ x : ℝ,
      (∑ i ∈ s, w i * (x - z i) ^ 2) =
        (∑ i ∈ s, w i * (c₀ - z i) ^ 2) + S * (x - c₀) ^ 2 := by
    intro x
    have hexp : ∑ i ∈ s, w i * (x - z i) ^ 2 =
        (∑ i ∈ s, w i * (c₀ - z i) ^ 2) +
          2 * (x - c₀) * (∑ i ∈ s, w i * (c₀ - z i)) +
          (∑ i ∈ s, w i) * (x - c₀) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hexp, hfirst, mul_zero, add_zero]
  constructor
  · intro hmin
    have hle := hmin c₀
    change (∑ i ∈ s, w i * (c - z i) ^ 2) ≤ (∑ i ∈ s, w i * (c₀ - z i) ^ 2) at hle
    rw [hquad c] at hle
    have hnonpos : S * (c - c₀) ^ 2 ≤ 0 := by linarith
    have hnonneg : 0 ≤ S * (c - c₀) ^ 2 := mul_nonneg hsum.le (sq_nonneg _)
    have hzero : S * (c - c₀) ^ 2 = 0 := le_antisymm hnonpos hnonneg
    rcases mul_eq_zero.mp hzero with hS0 | hsq0
    · exact absurd hS0 hS_ne
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro rfl b
    have hnn : 0 ≤ S * (b - c₀) ^ 2 := mul_nonneg hsum.le (sq_nonneg _)
    change (∑ i ∈ s, w i * (c₀ - z i) ^ 2) ≤ ∑ i ∈ s, w i * (b - z i) ^ 2
    rw [hquad b]
    linarith

/-- Specialization of `shepardApprox_eq_argmin_const` when weights are nonnegative on `s` and at
least one stencil point has strictly positive weight. -/
theorem shepardApprox_eq_argmin_const_of_exists_pos {ι : Type*} {s : Finset ι} {v : ι → R2}
    {W : ℝ → ℝ} {L : ℝ} {z : ι → ℝ} {vHat : R2}
    (hw : ∀ i ∈ s, 0 ≤ W (dist vHat (v i) / L))
    (hpos : ∃ i ∈ s, 0 < W (dist vHat (v i) / L)) (c : ℝ) :
    (∀ b : ℝ,
      ∑ i ∈ s, W (dist vHat (v i) / L) * (c - z i) ^ 2 ≤
        ∑ i ∈ s, W (dist vHat (v i) / L) * (b - z i) ^ 2) ↔
      c = shepardApprox s v W L z vHat :=
  shepardApprox_eq_argmin_const (Finset.sum_pos' hw hpos) c

/-- Convexity range enclosure for `shepardApprox`: under nonnegative weights with positive sum, if
every value `z i` on `s` lies in `[a, b]`, then `shepardApprox s v W L z vHat ∈ [a, b]`. -/
theorem shepardApprox_mem_Icc {ι : Type*} {s : Finset ι} {v : ι → R2} {W : ℝ → ℝ} {L : ℝ}
    {z : ι → ℝ} {vHat : R2} (hw : ∀ i ∈ s, 0 ≤ W (dist vHat (v i) / L))
    (hsum : 0 < ∑ j ∈ s, W (dist vHat (v j) / L)) {a b : ℝ}
    (hz : ∀ i ∈ s, z i ∈ Set.Icc a b) :
    shepardApprox s v W L z vHat ∈ Set.Icc a b := by
  have hlo : a * ∑ j ∈ s, W (dist vHat (v j) / L) ≤
      ∑ i ∈ s, z i * W (dist vHat (v i) / L) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hz i hi).1 (hw i hi)
  have hhi : ∑ i ∈ s, z i * W (dist vHat (v i) / L) ≤
      b * ∑ j ∈ s, W (dist vHat (v j) / L) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hz i hi).2 (hw i hi)
  rw [shepardApprox_def]
  exact ⟨(le_div_iff₀ hsum).mpr hlo, (div_le_iff₀ hsum).mpr hhi⟩

/-- Constant reproduction for `shepardApprox`: whenever `z` is constant on `s` and the total
weight is nonzero, `shepardApprox` reproduces the constant value. -/
theorem shepardApprox_const_reproduction {ι : Type*} {s : Finset ι} {v : ι → R2} {W : ℝ → ℝ}
    {L : ℝ} {z : ι → ℝ} {vHat : R2}
    (hsum : ∑ j ∈ s, W (dist vHat (v j) / L) ≠ 0) (c₀ : ℝ)
    (hz : ∀ i ∈ s, z i = c₀) :
    shepardApprox s v W L z vHat = c₀ := by
  rw [shepardApprox_def]
  have hnum : (∑ i ∈ s, z i * W (dist vHat (v i) / L)) =
      c₀ * ∑ j ∈ s, W (dist vHat (v j) / L) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hz i hi]
  rw [hnum, mul_div_cancel_right₀ c₀ hsum]

/-! ### Shared Collocation Least Squares Bridge -/

private lemma basisColloc_norm_sq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : ι → R2 → ℝ) (v : Fin n → R2) (z : Fin n → ℝ) (c : ι → ℝ) :
    let A : Matrix (Fin n) ι ℝ := Matrix.of fun i j ↦ Φ j (v i)
    ‖A.toEuclideanLin (WithLp.toLp 2 c) - WithLp.toLp 2 z‖ ^ 2 =
      ∑ i : Fin n, ((∑ j : ι, c j * Φ j (v i)) - z i) ^ 2 := by
  intro A
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (A.toEuclideanLin (WithLp.toLp 2 c) - WithLp.toLp 2 z) i =
      (∑ j : ι, c j * Φ j (v i)) - z i := by
    rw [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hcoord, Real.norm_eq_abs, sq_abs]

private lemma basisColloc_leastSquares_iff {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : ι → R2 → ℝ) (v : Fin n → R2) (z : Fin n → ℝ) (c : ι → ℝ) :
    let A : Matrix (Fin n) ι ℝ := Matrix.of fun i j ↦ Φ j (v i)
    (∀ d : ι → ℝ,
      ∑ i : Fin n, ((∑ j : ι, c j * Φ j (v i)) - z i) ^ 2 ≤
        ∑ i : Fin n, ((∑ j : ι, d j * Φ j (v i)) - z i) ^ 2) ↔
      A.IsLeastSquaresSol (WithLp.toLp 2 z) (WithLp.toLp 2 c) := by
  intro A
  rw [Matrix.isLeastSquaresSol_iff]
  constructor
  · intro hmin y
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hy : y = WithLp.toLp 2 y.ofLp := rfl
    rw [hy, basisColloc_norm_sq, basisColloc_norm_sq]
    exact hmin y.ofLp
  · intro hmin d
    have hle := hmin (WithLp.toLp 2 d)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    simpa only [← basisColloc_norm_sq] using hsq

private lemma matrix_conjTranspose_eq_transpose_real {m ι : Type*} (A : Matrix m ι ℝ) :
    Aᴴ = Aᵀ := by
  ext i j
  simp

private lemma basisColloc_existsUnique_of_ker_bot {n : ℕ} {ι : Type*} [Fintype ι]
    (Φ : ι → R2 → ℝ) (v : Fin n → R2) (z : Fin n → ℝ)
    (hfull : LinearMap.ker (Matrix.of fun i : Fin n ↦ fun j : ι ↦ Φ j (v i)).mulVecLin = ⊥) :
    let A : Matrix (Fin n) ι ℝ := Matrix.of fun i j ↦ Φ j (v i)
    ∃! c : ι → ℝ,
      (∀ d : ι → ℝ,
        ∑ i : Fin n, ((∑ j : ι, c j * Φ j (v i)) - z i) ^ 2 ≤
          ∑ i : Fin n, ((∑ j : ι, d j * Φ j (v i)) - z i) ^ 2) ∧
        (Aᵀ * A) *ᵥ c = Aᵀ *ᵥ z := by
  classical
  intro A
  have hinj : Function.Injective A.mulVec := by
    intro c₁ c₂ h
    have hker : c₁ - c₂ ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, h, sub_self]
    rw [hfull, Submodule.mem_bot] at hker
    exact sub_eq_zero.mp hker
  let c₀ : ι → ℝ := A.pinv *ᵥ z
  have hsol₀ : A.IsLeastSquaresSol (WithLp.toLp 2 z) (WithLp.toLp 2 c₀) := by
    have hpinv := Matrix.isLeastSquaresSol_pinv A (WithLp.toLp 2 z)
    have heq : A.pinv.toEuclideanLin (WithLp.toLp 2 z) = WithLp.toLp 2 c₀ := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rwa [heq] at hpinv
  have hmin₀ : ∀ d : ι → ℝ,
      ∑ i : Fin n, ((∑ j : ι, c₀ j * Φ j (v i)) - z i) ^ 2 ≤
        ∑ i : Fin n, ((∑ j : ι, d j * Φ j (v i)) - z i) ^ 2 :=
    (basisColloc_leastSquares_iff Φ v z c₀).mpr hsol₀
  have hnorm₀ : (Aᵀ * A) *ᵥ c₀ = Aᵀ *ᵥ z := by
    have hn := Matrix.isLeastSquaresSol_iff_normal_mulVec.mp hsol₀
    simpa only [matrix_conjTranspose_eq_transpose_real] using hn
  refine ⟨c₀, ⟨hmin₀, hnorm₀⟩, ?_⟩
  rintro c₁ ⟨hmin₁, _⟩
  have hsol₁ := (basisColloc_leastSquares_iff Φ v z c₁).mp hmin₁
  have hlin₁ := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hsol₁
  have hlin₀ := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hsol₀
  have hlin : A.toEuclideanLin (WithLp.toLp 2 c₁) = A.toEuclideanLin (WithLp.toLp 2 c₀) :=
    hlin₁.trans hlin₀.symm
  have hmul : A *ᵥ c₁ = A *ᵥ c₀ := by
    have hval := congrArg WithLp.ofLp hlin
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hval
  exact hinj hmul

/-! ### Section 6.1: Least Squares Radial Basis Functions (RBF) -/

/-- Radial basis function centered at `w j` with bandwidth `L`. -/
noncomputable def rbfBasis {M : ℕ} (W : ℝ → ℝ) (L : ℝ) (w : Fin M → R2) (j : Fin M)
    (x : R2) : ℝ :=
  W (dist x (w j) / L)

/-- Definitional unfolding of `rbfBasis`. -/
theorem rbfBasis_def {M : ℕ} (W : ℝ → ℝ) (L : ℝ) (w : Fin M → R2) (j : Fin M) (x : R2) :
    rbfBasis W L w j x = W (dist x (w j) / L) := rfl

/-- Collocation matrix `A_{ij} = \Phi_j(v_i)` of the RBF least squares problem. -/
noncomputable def rbfCollocMatrix {n M : ℕ} (W : ℝ → ℝ) (L : ℝ) (v : Fin n → R2)
    (w : Fin M → R2) : Matrix (Fin n) (Fin M) ℝ :=
  Matrix.of fun i j ↦ rbfBasis W L w j (v i)

/-- Definitional unfolding of `rbfCollocMatrix`. -/
theorem rbfCollocMatrix_def {n M : ℕ} (W : ℝ → ℝ) (L : ℝ) (v : Fin n → R2) (w : Fin M → R2) :
    rbfCollocMatrix W L v w = Matrix.of fun i j ↦ rbfBasis W L w j (v i) := rfl

/-- Entrywise evaluation of `rbfCollocMatrix`. -/
@[simp, grind =]
theorem rbfCollocMatrix_apply {n M : ℕ} (W : ℝ → ℝ) (L : ℝ) (v : Fin n → R2) (w : Fin M → R2)
    (i : Fin n) (j : Fin M) :
    rbfCollocMatrix W L v w i j = rbfBasis W L w j (v i) := rfl

/-- Linear combination of radial basis functions `∑ j, c j * \Phi_j(x)`. -/
noncomputable def rbfEval {M : ℕ} (W : ℝ → ℝ) (L : ℝ) (w : Fin M → R2) (c : Fin M → ℝ)
    (x : R2) : ℝ :=
  ∑ j : Fin M, c j * rbfBasis W L w j x

/-- Definitional unfolding of `rbfEval`. -/
theorem rbfEval_def {M : ℕ} (W : ℝ → ℝ) (L : ℝ) (w : Fin M → R2) (c : Fin M → ℝ) (x : R2) :
    rbfEval W L w c x = ∑ j : Fin M, c j * rbfBasis W L w j x := rfl

/-- Least squares objective for fitting an RBF expansion at data points `v` to values `z`. -/
noncomputable def rbfLeastSquaresObj {n M : ℕ} (W : ℝ → ℝ) (L : ℝ) (v : Fin n → R2)
    (w : Fin M → R2) (z : Fin n → ℝ) (c : Fin M → ℝ) : ℝ :=
  ∑ i : Fin n, (rbfEval W L w c (v i) - z i) ^ 2

/-- Definitional unfolding of `rbfLeastSquaresObj`. -/
theorem rbfLeastSquaresObj_def {n M : ℕ} (W : ℝ → ℝ) (L : ℝ) (v : Fin n → R2)
    (w : Fin M → R2) (z : Fin n → ℝ) (c : Fin M → ℝ) :
    rbfLeastSquaresObj W L v w z c = ∑ i : Fin n, (rbfEval W L w c (v i) - z i) ^ 2 := rfl

/-- Nonnegativity of `rbfLeastSquaresObj`. -/
theorem rbfLeastSquaresObj_nonneg {n M : ℕ} (W : ℝ → ℝ) (L : ℝ) (v : Fin n → R2)
    (w : Fin M → R2) (z : Fin n → ℝ) (c : Fin M → ℝ) :
    0 ≤ rbfLeastSquaresObj W L v w z c :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Equivalence between minimizing `rbfLeastSquaresObj` and `Matrix.IsLeastSquaresSol` for the
RBF collocation matrix. -/
theorem rbfLeastSquaresObj_iff_isLeastSquaresSol {n M : ℕ} (W : ℝ → ℝ) (L : ℝ)
    (v : Fin n → R2) (w : Fin M → R2) (z : Fin n → ℝ) (c : Fin M → ℝ) :
    (∀ d : Fin M → ℝ, rbfLeastSquaresObj W L v w z c ≤ rbfLeastSquaresObj W L v w z d) ↔
      (rbfCollocMatrix W L v w).IsLeastSquaresSol (WithLp.toLp 2 z) (WithLp.toLp 2 c) := by
  simpa only [rbfLeastSquaresObj_def, rbfEval_def, rbfCollocMatrix_def] using
    basisColloc_leastSquares_iff (rbfBasis W L w) v z c

/-- Equivalence between minimizing `rbfLeastSquaresObj` and solving the RBF normal equations
`(Aᵀ * A) *ᵥ c = Aᵀ *ᵥ z`. -/
theorem rbfLeastSquaresObj_iff_normal_mulVec {n M : ℕ} (W : ℝ → ℝ) (L : ℝ)
    (v : Fin n → R2) (w : Fin M → R2) (z : Fin n → ℝ) (c : Fin M → ℝ) :
    let A := rbfCollocMatrix W L v w
    (∀ d : Fin M → ℝ, rbfLeastSquaresObj W L v w z c ≤ rbfLeastSquaresObj W L v w z d) ↔
      (Aᵀ * A) *ᵥ c = Aᵀ *ᵥ z := by
  intro A
  rw [rbfLeastSquaresObj_iff_isLeastSquaresSol, Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp only [matrix_conjTranspose_eq_transpose_real]
  rfl

/-- Existence and uniqueness of the RBF least squares minimizer solving the normal equations
`(Aᵀ * A) *ᵥ c = Aᵀ *ᵥ z` whenever the collocation matrix has full column rank (`ker A = ⊥`). -/
theorem existsUnique_rbfLeastSquares_of_fullRank {n M : ℕ} (W : ℝ → ℝ) (L : ℝ)
    (v : Fin n → R2) (w : Fin M → R2) (z : Fin n → ℝ)
    (hfull : LinearMap.ker (rbfCollocMatrix W L v w).mulVecLin = ⊥) :
    let A := rbfCollocMatrix W L v w
    ∃! c : Fin M → ℝ,
      (∀ d : Fin M → ℝ, rbfLeastSquaresObj W L v w z c ≤ rbfLeastSquaresObj W L v w z d) ∧
        (Aᵀ * A) *ᵥ c = Aᵀ *ᵥ z := by
  simpa only [rbfLeastSquaresObj_def, rbfEval_def, rbfCollocMatrix_def] using
    basisColloc_existsUnique_of_ker_bot (rbfBasis W L w) v z hfull

/-- Non-vacuity witness for `existsUnique_rbfLeastSquares_of_fullRank` with two centers
`(0, 0), (1, 0)` and truncated hat RBF `W(t) = max (1 - t) 0` at `L = 1`. -/
theorem exists_rbfLeastSquares_witness (z : Fin 2 → ℝ) :
    let W : ℝ → ℝ := fun t ↦ max (1 - t) 0
    let w : Fin 2 → R2 := ![mkR2 0 0, mkR2 1 0]
    LinearMap.ker (rbfCollocMatrix W 1 w w).mulVecLin = ⊥ ∧
      ∃! c : Fin 2 → ℝ,
        (∀ d : Fin 2 → ℝ,
          rbfLeastSquaresObj W 1 w w z c ≤ rbfLeastSquaresObj W 1 w w z d) := by
  intro W w
  have hcol : rbfCollocMatrix W 1 w w = 1 := by
    have hd01 : dist (mkR2 0 0) (mkR2 1 0) = 1 := by
      have hsq : dist (mkR2 0 0) (mkR2 1 0) ^ 2 = 1 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp [Real.dist_eq]
      nlinarith [dist_nonneg (x := mkR2 0 0) (y := mkR2 1 0)]
    have hd10 : dist (mkR2 1 0) (mkR2 0 0) = 1 := by
      rw [dist_comm, hd01]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rbfCollocMatrix_apply, rbfBasis_def, w, W, hd01, hd10]
  have hker : LinearMap.ker (rbfCollocMatrix W 1 w w).mulVecLin = ⊥ := by
    rw [hcol, LinearMap.ker_eq_bot']
    intro c hc
    simpa [Matrix.mulVecLin_apply] using hc
  refine ⟨hker, ?_⟩
  obtain ⟨c, ⟨hc, _⟩, hcuniq⟩ := existsUnique_rbfLeastSquares_of_fullRank W 1 w w z hker
  exact ⟨c, hc, fun d hd ↦ hcuniq d ⟨hd, (rbfLeastSquaresObj_iff_normal_mulVec W 1 w w z d).mp hd⟩⟩

/-! ### Section 6.1: Least Squares Tensor-Product B-Splines (TPBS) -/

/-- Bivariate tensor-product B-spline basis function of degree `deg` over knot sequences
`kx, ky` and multi-index `idx : Fin Mx × Fin My`. -/
noncomputable def tpbsBasis {Mx My : ℕ} (kx ky : ℕ → ℝ) (deg : ℕ) (idx : Fin Mx × Fin My)
    (x : R2) : ℝ :=
  BSpline.tensorBasis (fun i t ↦ BSpline.basis kx deg i t)
    (fun j t ↦ BSpline.basis ky deg j t) (idx.1, idx.2) (x 0, x 1)

/-- Definitional unfolding of `tpbsBasis`. -/
theorem tpbsBasis_def {Mx My : ℕ} (kx ky : ℕ → ℝ) (deg : ℕ) (idx : Fin Mx × Fin My)
    (x : R2) :
    tpbsBasis kx ky deg idx x =
      BSpline.tensorBasis (fun i t ↦ BSpline.basis kx deg i t)
        (fun j t ↦ BSpline.basis ky deg j t) (idx.1, idx.2) (x 0, x 1) := rfl

/-- Product evaluation formula for `tpbsBasis`. -/
@[simp, grind =]
theorem tpbsBasis_apply {Mx My : ℕ} (kx ky : ℕ → ℝ) (deg : ℕ) (idx : Fin Mx × Fin My)
    (x : R2) :
    tpbsBasis kx ky deg idx x =
      BSpline.basis kx deg idx.1 (x 0) * BSpline.basis ky deg idx.2 (x 1) := by
  rw [tpbsBasis_def, BSpline.tensorBasis_apply]

/-- Nonnegativity of `tpbsBasis` for monotone knot sequences `kx, ky`. -/
theorem tpbsBasis_nonneg {Mx My : ℕ} {kx ky : ℕ → ℝ} (hkx : Monotone kx) (hky : Monotone ky)
    (deg : ℕ) (idx : Fin Mx × Fin My) (x : R2) : 0 ≤ tpbsBasis kx ky deg idx x := by
  rw [tpbsBasis_def]
  exact BSpline.tensorBasis_nonneg (fun _ ↦ BSpline.basis_nonneg hkx _ _ _)
    (fun _ ↦ BSpline.basis_nonneg hky _ _ _) (idx.1, idx.2)

/-- Partition of unity for `tpbsBasis` over `Fin (nx + 1) × Fin (ny + 1)` on the parameter
rectangle `[kx deg, kx (nx + 1)) × [ky deg, ky (ny + 1))`. -/
theorem sum_tpbsBasis_eq_one {nx ny deg : ℕ} {kx ky : ℕ → ℝ} (hkx : Monotone kx)
    (hky : Monotone ky) (hx_deg : deg ≤ nx) (hy_deg : deg ≤ ny) {x : R2}
    (hx0 : x 0 ∈ Set.Ico (kx deg) (kx (nx + 1)))
    (hx1 : x 1 ∈ Set.Ico (ky deg) (ky (ny + 1))) :
    ∑ idx : Fin (nx + 1) × Fin (ny + 1), tpbsBasis kx ky deg idx x = 1 := by
  simp_rw [tpbsBasis_def]
  exact BSpline.sum_tensorBasis_eq_one
    (BSpline.sum_basis_fin_eq_one hkx hx_deg hx0)
    (BSpline.sum_basis_fin_eq_one hky hy_deg hx1)

/-- Collocation matrix of tensor-product B-spline evaluations at points `v`. -/
noncomputable def tpbsCollocMatrix {n : ℕ} (kx ky : ℕ → ℝ) (deg Mx My : ℕ)
    (v : Fin n → R2) : Matrix (Fin n) (Fin Mx × Fin My) ℝ :=
  Matrix.of fun i idx ↦ tpbsBasis kx ky deg idx (v i)

/-- Definitional unfolding of `tpbsCollocMatrix`. -/
theorem tpbsCollocMatrix_def {n : ℕ} (kx ky : ℕ → ℝ) (deg Mx My : ℕ) (v : Fin n → R2) :
    tpbsCollocMatrix kx ky deg Mx My v =
      Matrix.of fun i idx ↦ tpbsBasis kx ky deg idx (v i) := rfl

/-- Entrywise evaluation of `tpbsCollocMatrix`. -/
@[simp, grind =]
theorem tpbsCollocMatrix_apply {n : ℕ} (kx ky : ℕ → ℝ) (deg Mx My : ℕ) (v : Fin n → R2)
    (i : Fin n) (idx : Fin Mx × Fin My) :
    tpbsCollocMatrix kx ky deg Mx My v i idx = tpbsBasis kx ky deg idx (v i) := rfl

/-- Evaluation of a tensor-product B-spline expansion at `x : R2`. -/
noncomputable def tpbsEval {Mx My : ℕ} (kx ky : ℕ → ℝ) (deg : ℕ)
    (c : Fin Mx × Fin My → ℝ) (x : R2) : ℝ :=
  ∑ idx : Fin Mx × Fin My, c idx * tpbsBasis kx ky deg idx x

/-- Definitional unfolding of `tpbsEval`. -/
theorem tpbsEval_def {Mx My : ℕ} (kx ky : ℕ → ℝ) (deg : ℕ) (c : Fin Mx × Fin My → ℝ)
    (x : R2) :
    tpbsEval kx ky deg c x = ∑ idx : Fin Mx × Fin My, c idx * tpbsBasis kx ky deg idx x := rfl

/-- Least squares objective for tensor-product B-spline fitting at points `v` to data `z`. -/
noncomputable def tpbsLeastSquaresObj {n Mx My : ℕ} (kx ky : ℕ → ℝ) (deg : ℕ)
    (v : Fin n → R2) (z : Fin n → ℝ) (c : Fin Mx × Fin My → ℝ) : ℝ :=
  ∑ i : Fin n, (tpbsEval kx ky deg c (v i) - z i) ^ 2

/-- Definitional unfolding of `tpbsLeastSquaresObj`. -/
theorem tpbsLeastSquaresObj_def {n Mx My : ℕ} (kx ky : ℕ → ℝ) (deg : ℕ) (v : Fin n → R2)
    (z : Fin n → ℝ) (c : Fin Mx × Fin My → ℝ) :
    tpbsLeastSquaresObj kx ky deg v z c =
      ∑ i : Fin n, (tpbsEval kx ky deg c (v i) - z i) ^ 2 := rfl

/-- Nonnegativity of `tpbsLeastSquaresObj`. -/
theorem tpbsLeastSquaresObj_nonneg {n Mx My : ℕ} (kx ky : ℕ → ℝ) (deg : ℕ) (v : Fin n → R2)
    (z : Fin n → ℝ) (c : Fin Mx × Fin My → ℝ) :
    0 ≤ tpbsLeastSquaresObj kx ky deg v z c :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Equivalence between minimizing `tpbsLeastSquaresObj` and `Matrix.IsLeastSquaresSol` for the
tensor-product B-spline collocation matrix. -/
theorem tpbsLeastSquaresObj_iff_isLeastSquaresSol {n Mx My : ℕ} (kx ky : ℕ → ℝ) (deg : ℕ)
    (v : Fin n → R2) (z : Fin n → ℝ) (c : Fin Mx × Fin My → ℝ) :
    (∀ d : Fin Mx × Fin My → ℝ,
      tpbsLeastSquaresObj kx ky deg v z c ≤ tpbsLeastSquaresObj kx ky deg v z d) ↔
      (tpbsCollocMatrix kx ky deg Mx My v).IsLeastSquaresSol
        (WithLp.toLp 2 z) (WithLp.toLp 2 c) := by
  simpa only [tpbsLeastSquaresObj_def, tpbsEval_def, tpbsCollocMatrix_def] using
    basisColloc_leastSquares_iff (tpbsBasis (Mx := Mx) (My := My) kx ky deg) v z c

/-- Equivalence between minimizing `tpbsLeastSquaresObj` and solving the TPBS normal equations
`(Aᵀ * A) *ᵥ c = Aᵀ *ᵥ z`. -/
theorem tpbsLeastSquaresObj_iff_normal_mulVec {n Mx My : ℕ} (kx ky : ℕ → ℝ) (deg : ℕ)
    (v : Fin n → R2) (z : Fin n → ℝ) (c : Fin Mx × Fin My → ℝ) :
    let A := tpbsCollocMatrix kx ky deg Mx My v
    (∀ d : Fin Mx × Fin My → ℝ,
      tpbsLeastSquaresObj kx ky deg v z c ≤ tpbsLeastSquaresObj kx ky deg v z d) ↔
      (Aᵀ * A) *ᵥ c = Aᵀ *ᵥ z := by
  intro A
  rw [tpbsLeastSquaresObj_iff_isLeastSquaresSol, Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp only [matrix_conjTranspose_eq_transpose_real]
  rfl

/-- Existence and uniqueness of the TPBS least squares minimizer solving the normal equations
`(Aᵀ * A) *ᵥ c = Aᵀ *ᵥ z` whenever the collocation matrix has full column rank (`ker A = ⊥`). -/
theorem existsUnique_tpbsLeastSquares_of_fullRank {n Mx My : ℕ} (kx ky : ℕ → ℝ) (deg : ℕ)
    (v : Fin n → R2) (z : Fin n → ℝ)
    (hfull : LinearMap.ker (tpbsCollocMatrix kx ky deg Mx My v).mulVecLin = ⊥) :
    let A := tpbsCollocMatrix kx ky deg Mx My v
    ∃! c : Fin Mx × Fin My → ℝ,
      (∀ d : Fin Mx × Fin My → ℝ,
        tpbsLeastSquaresObj kx ky deg v z c ≤ tpbsLeastSquaresObj kx ky deg v z d) ∧
        (Aᵀ * A) *ᵥ c = Aᵀ *ᵥ z := by
  simpa only [tpbsLeastSquaresObj_def, tpbsEval_def, tpbsCollocMatrix_def] using
    basisColloc_existsUnique_of_ker_bot (tpbsBasis (Mx := Mx) (My := My) kx ky deg) v z hfull

/-- Non-vacuity witness for `existsUnique_tpbsLeastSquares_of_fullRank` using a `2 × 2` degree-`0`
tensor-product B-spline grid on `[0, 2) × [0, 2)` evaluated at the four cell centers. -/
theorem exists_tpbsLeastSquares_witness (z : Fin 4 → ℝ) :
    let k : ℕ → ℝ := fun m ↦ (m : ℝ)
    let v : Fin 4 → R2 :=
      ![mkR2 (1 / 2) (1 / 2), mkR2 (1 / 2) (3 / 2), mkR2 (3 / 2) (1 / 2), mkR2 (3 / 2) (3 / 2)]
    LinearMap.ker (tpbsCollocMatrix k k 0 2 2 v).mulVecLin = ⊥ ∧
      ∃! c : Fin 2 × Fin 2 → ℝ,
        (∀ d : Fin 2 × Fin 2 → ℝ,
          tpbsLeastSquaresObj k k 0 v z c ≤ tpbsLeastSquaresObj k k 0 v z d) := by
  intro k v
  have hker : LinearMap.ker (tpbsCollocMatrix k k 0 2 2 v).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h00 : c (0, 0) = 0 := by
      have h := congrFun hc 0
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h
      simp only [Fin.sum_univ_two, tpbsCollocMatrix_apply, tpbsBasis_apply,
        BSpline.basis_zero_apply, k, v, Matrix.cons_val_zero, mkR2_apply_zero, mkR2_apply_one,
        Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Pi.zero_apply] at h
      norm_num at h
      exact h
    have h01 : c (0, 1) = 0 := by
      have h := congrFun hc 1
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h
      simp only [Fin.sum_univ_two, tpbsCollocMatrix_apply, tpbsBasis_apply,
        BSpline.basis_zero_apply, k, v, Matrix.cons_val_one, Matrix.cons_val_zero,
        mkR2_apply_zero, mkR2_apply_one, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        Pi.zero_apply] at h
      norm_num at h
      exact h
    have h10 : c (1, 0) = 0 := by
      have h := congrFun hc 2
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h
      simp only [Fin.sum_univ_two, tpbsCollocMatrix_apply, tpbsBasis_apply,
        BSpline.basis_zero_apply, k, v, Matrix.cons_val, mkR2_apply_zero, mkR2_apply_one,
        Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Pi.zero_apply] at h
      norm_num at h
      exact h
    have h11 : c (1, 1) = 0 := by
      have h := congrFun hc 3
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h
      simp only [Fin.sum_univ_two, tpbsCollocMatrix_apply, tpbsBasis_apply,
        BSpline.basis_zero_apply, k, v, Matrix.cons_val, mkR2_apply_zero, mkR2_apply_one,
        Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Pi.zero_apply] at h
      norm_num at h
      exact h
    ext idx
    rcases idx with ⟨ix, iy⟩
    fin_cases ix <;> fin_cases iy
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  refine ⟨hker, ?_⟩
  obtain ⟨c, ⟨hc, _⟩, hcuniq⟩ := existsUnique_tpbsLeastSquares_of_fullRank k k 0 v z hker
  exact ⟨c, hc, fun d hd ↦ hcuniq d ⟨hd, (tpbsLeastSquaresObj_iff_normal_mulVec k k 0 v z d).mp hd⟩⟩

/-! ### Section 6.2: Discrete $E_2$ and $E_\infty$ Error Metrics -/

/-- Root-mean-square error metric $E_2$ over a finite evaluation set `s`. -/
noncomputable def errL2 {ι : Type*} (s : Finset ι) (zEst zExact : ι → ℝ) : ℝ :=
  Real.sqrt ((1 / (s.card : ℝ)) * ∑ i ∈ s, (zEst i - zExact i) ^ 2)

/-- Definitional unfolding of `errL2`. -/
theorem errL2_def {ι : Type*} (s : Finset ι) (zEst zExact : ι → ℝ) :
    errL2 s zEst zExact = Real.sqrt ((1 / (s.card : ℝ)) * ∑ i ∈ s, (zEst i - zExact i) ^ 2) :=
  rfl

/-- Uniform (maximum absolute) error metric $E_\infty$ over a finite evaluation set `s`, returning
`0` on the empty set. -/
noncomputable def errLInf {ι : Type*} (s : Finset ι) (zEst zExact : ι → ℝ) : ℝ :=
  if h : s.Nonempty then s.sup' h (fun i ↦ |zEst i - zExact i|) else 0

/-- Definitional unfolding of `errLInf`. -/
theorem errLInf_def {ι : Type*} (s : Finset ι) (zEst zExact : ι → ℝ) :
    errLInf s zEst zExact = if h : s.Nonempty then s.sup' h (fun i ↦ |zEst i - zExact i|) else 0 :=
  rfl

/-- `errLInf` vanishes on the empty evaluation set. -/
@[simp, grind =]
theorem errLInf_empty {ι : Type*} (zEst zExact : ι → ℝ) :
    errLInf (∅ : Finset ι) zEst zExact = 0 := by
  rw [errLInf_def, dite_eq_right_iff]
  intro h
  exact absurd h Finset.not_nonempty_empty

/-- Simplification of `errLInf` on a nonempty evaluation set. -/
theorem errLInf_of_nonempty {ι : Type*} {s : Finset ι} (h : s.Nonempty) (zEst zExact : ι → ℝ) :
    errLInf s zEst zExact = s.sup' h (fun i ↦ |zEst i - zExact i|) := by
  rw [errLInf_def]
  split_ifs
  rfl

/-- Nonnegativity of `errL2`. -/
theorem errL2_nonneg {ι : Type*} (s : Finset ι) (zEst zExact : ι → ℝ) :
    0 ≤ errL2 s zEst zExact :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `errLInf`. -/
theorem errLInf_nonneg {ι : Type*} (s : Finset ι) (zEst zExact : ι → ℝ) :
    0 ≤ errLInf s zEst zExact := by
  rw [errLInf_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |zEst j - zExact j|) hi)
  · exact le_rfl

/-- Every pointwise absolute residual on `s` is bounded by `errLInf`. -/
theorem abs_sub_le_errLInf {ι : Type*} {s : Finset ι} (zEst zExact : ι → ℝ) {i : ι}
    (hi : i ∈ s) : |zEst i - zExact i| ≤ errLInf s zEst zExact := by
  rw [errLInf_of_nonempty ⟨i, hi⟩]
  exact Finset.le_sup' (fun j ↦ |zEst j - zExact j|) hi

/-- `errL2` vanishes when estimated and exact values coincide on `s`. -/
@[simp]
theorem errL2_self {ι : Type*} (s : Finset ι) (z : ι → ℝ) : errL2 s z z = 0 := by
  simp [errL2_def]

/-- `errLInf` vanishes when estimated and exact values coincide on `s`. -/
@[simp]
theorem errLInf_self {ι : Type*} (s : Finset ι) (z : ι → ℝ) : errLInf s z z = 0 := by
  by_cases h : s.Nonempty
  · rw [errLInf_of_nonempty h]
    refine le_antisymm (Finset.sup'_le h _ fun i _ ↦ by simp) ?_
    obtain ⟨i, hi⟩ := h
    exact (abs_nonneg (z i - z i)).trans (Finset.le_sup' (fun j ↦ |z j - z j|) hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, errLInf_empty]

/-- Universal comparison inequality $E_2 \le E_\infty$ for discrete evaluation sets. -/
theorem errL2_le_errLInf {ι : Type*} (s : Finset ι) (zEst zExact : ι → ℝ) :
    errL2 s zEst zExact ≤ errLInf s zEst zExact := by
  by_cases hs : s.Nonempty
  · have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hsum : ∑ i ∈ s, (zEst i - zExact i) ^ 2 ≤
        (s.card : ℝ) * (errLInf s zEst zExact) ^ 2 := by
      calc ∑ i ∈ s, (zEst i - zExact i) ^ 2
          = ∑ i ∈ s, |zEst i - zExact i| ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
        _ ≤ ∑ _ ∈ s, (errLInf s zEst zExact) ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_errLInf zEst zExact hi) 2
        _ = (s.card : ℝ) * (errLInf s zEst zExact) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have havg : (1 / (s.card : ℝ)) * ∑ i ∈ s, (zEst i - zExact i) ^ 2 ≤
        (errLInf s zEst zExact) ^ 2 := by
      calc (1 / (s.card : ℝ)) * ∑ i ∈ s, (zEst i - zExact i) ^ 2
          ≤ (1 / (s.card : ℝ)) * ((s.card : ℝ) * (errLInf s zEst zExact) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (errLInf s zEst zExact) ^ 2 := by
            field_simp [hcard.ne']
    rw [errL2_def]
    calc Real.sqrt ((1 / (s.card : ℝ)) * ∑ i ∈ s, (zEst i - zExact i) ^ 2)
        ≤ Real.sqrt ((errLInf s zEst zExact) ^ 2) := Real.sqrt_le_sqrt havg
      _ = errLInf s zEst zExact := Real.sqrt_sq (errLInf_nonneg s zEst zExact)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [errL2_def]

/-! ### Section 6.3: 3D Noisy Geometric Data and Local-Frame Surface Subdivision -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a point in `R3` from Cartesian coordinates `(x, y, z)`. -/
def mkR3 (x y z : ℝ) : R3 := WithLp.toLp 2 ![x, y, z]

/-- Definitional unfolding of `mkR3`. -/
theorem mkR3_def (x y z : ℝ) : mkR3 x y z = WithLp.toLp 2 ![x, y, z] := rfl

/-- First coordinate of `mkR3 x y z`. -/
@[simp, grind =]
theorem mkR3_apply_zero (x y z : ℝ) : mkR3 x y z 0 = x := rfl

/-- Second coordinate of `mkR3 x y z`. -/
@[simp, grind =]
theorem mkR3_apply_one (x y z : ℝ) : mkR3 x y z 1 = y := rfl

/-- Third coordinate of `mkR3 x y z`. -/
@[simp, grind =]
theorem mkR3_apply_two (x y z : ℝ) : mkR3 x y z 2 = z := rfl

/-- Addition of `mkR3` points acts coordinatewise. -/
@[simp, grind =]
theorem mkR3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkR3 x₁ y₁ z₁ + mkR3 x₂ y₂ z₂ = mkR3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i
  fin_cases i <;> simp

/-- Subtraction of `mkR3` points acts coordinatewise. -/
@[simp, grind =]
theorem mkR3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkR3 x₁ y₁ z₁ - mkR3 x₂ y₂ z₂ = mkR3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> simp

/-- Scalar multiplication of `mkR3` acts coordinatewise. -/
@[simp, grind =]
theorem mkR3_smul (c x y z : ℝ) : c • mkR3 x y z = mkR3 (c * x) (c * y) (c * z) := by
  ext i
  fin_cases i <;> simp

/-- Cross product $u \times v$ in $\mathbb{R}^3$. -/
def cross3 (u v : R3) : R3 :=
  mkR3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

/-- Definitional unfolding of `cross3`. -/
theorem cross3_def (u v : R3) :
    cross3 u v =
      mkR3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0) := rfl

/-- The cross product `cross3 u v` is orthogonal to `u`. -/
theorem inner_left_cross3 (u v : R3) : inner ℝ u (cross3 u v) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [cross3_def]
  ring

/-- The cross product `cross3 u v` is orthogonal to `v`. -/
theorem inner_right_cross3 (u v : R3) : inner ℝ v (cross3 u v) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [cross3_def]
  ring

/-- Local 3D reference system $\mathcal{R}_\ell = \{O_\ell, \{b^1_\ell, b^2_\ell, b^3_\ell\}\}$
with origin `origin : R3` and invertible basis matrix `[b1, b2, b3]`. -/
@[ext]
structure LocalFrame3D where
  /-- Origin $O_\ell \in \mathbb{R}^3$ of the local reference system. -/
  origin : R3
  /-- First local basis vector $b^1_\ell \in \mathbb{R}^3$. -/
  b1 : R3
  /-- Second local basis vector $b^2_\ell \in \mathbb{R}^3$. -/
  b2 : R3
  /-- Third local basis vector $b^3_\ell \in \mathbb{R}^3$. -/
  b3 : R3
  /-- Nonvanishing determinant of the $3 \times 3$ basis matrix `[b1, b2, b3]`. -/
  det_ne_zero :
    Matrix.det
      (Matrix.of
        ![ ![b1 0, b2 0, b3 0],
           ![b1 1, b2 1, b3 1],
           ![b1 2, b2 2, b3 2] ]) ≠ 0

/-- The $3 \times 3$ change-of-basis matrix with columns `F.b1`, `F.b2`, `F.b3`. -/
def LocalFrame3D.basisMatrix (F : LocalFrame3D) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![ ![F.b1 0, F.b2 0, F.b3 0],
       ![F.b1 1, F.b2 1, F.b3 1],
       ![F.b1 2, F.b2 2, F.b3 2] ]

/-- Definitional unfolding of `LocalFrame3D.basisMatrix`. -/
theorem LocalFrame3D.basisMatrix_def (F : LocalFrame3D) :
    F.basisMatrix =
      Matrix.of
        ![ ![F.b1 0, F.b2 0, F.b3 0],
           ![F.b1 1, F.b2 1, F.b3 1],
           ![F.b1 2, F.b2 2, F.b3 2] ] := rfl

/-- The basis matrix of any `LocalFrame3D` has nonzero determinant. -/
theorem LocalFrame3D.basisMatrix_det_ne_zero (F : LocalFrame3D) : F.basisMatrix.det ≠ 0 :=
  F.det_ne_zero

private lemma basisMatrix_cross3_det (u v : R3) :
    Matrix.det
      (Matrix.of
        ![ ![u 0, v 0, (cross3 u v) 0],
           ![u 1, v 1, (cross3 u v) 1],
           ![u 2, v 2, (cross3 u v) 2] ]) =
      (cross3 u v) 0 ^ 2 + (cross3 u v) 1 ^ 2 + (cross3 u v) 2 ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [cross3_def]
  ring

/-- Construct a `LocalFrame3D` from an origin `O` and two non-collinear tangent vectors
`b1, b2` by setting `b3 = cross3 b1 b2`. -/
def LocalFrame3D.ofCross (O b1 b2 : R3) (hcross : cross3 b1 b2 ≠ 0) : LocalFrame3D where
  origin := O
  b1 := b1
  b2 := b2
  b3 := cross3 b1 b2
  det_ne_zero := by
    rw [basisMatrix_cross3_det]
    intro hsum
    change (cross3 b1 b2) 0 ^ 2 + (cross3 b1 b2) 1 ^ 2 + (cross3 b1 b2) 2 ^ 2 = 0 at hsum
    apply hcross
    have h0 : (cross3 b1 b2) 0 = 0 := by
      nlinarith [sq_nonneg ((cross3 b1 b2) 1), sq_nonneg ((cross3 b1 b2) 2)]
    have h1 : (cross3 b1 b2) 1 = 0 := by
      nlinarith [sq_nonneg ((cross3 b1 b2) 0), sq_nonneg ((cross3 b1 b2) 2)]
    have h2 : (cross3 b1 b2) 2 = 0 := by
      nlinarith [sq_nonneg ((cross3 b1 b2) 0), sq_nonneg ((cross3 b1 b2) 1)]
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- The three basis vectors of a `LocalFrame3D` are linearly independent in `R3`. -/
theorem LocalFrame3D.linearIndependent (F : LocalFrame3D) :
    LinearIndependent ℝ ![F.b1, F.b2, F.b3] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hMc : F.basisMatrix *ᵥ c = 0 := by
    ext r
    have hr := congrArg (fun p : R3 ↦ p r) hc
    rw [Fin.sum_univ_three] at hr
    fin_cases r <;>
      · simp only [LocalFrame3D.basisMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Pi.zero_apply, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.reduceFinMk, Fin.mk_one, Fin.isValue] at hr ⊢
        rw [← hr]
        ring
  have hc0 : c = 0 := by
    by_contra hne
    exact F.basisMatrix_det_ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hMc⟩)
  exact congrFun hc0 i

/-- Standard Cartesian frame at the origin of $\mathbb{R}^3$. -/
def stdLocalFrame3D : LocalFrame3D where
  origin := mkR3 0 0 0
  b1 := mkR3 1 0 0
  b2 := mkR3 0 1 0
  b3 := mkR3 0 0 1
  det_ne_zero := by
    rw [Matrix.det_fin_three]
    norm_num

/-- Non-orthogonal tilted tangent-plane frame witness in $\mathbb{R}^3$ with origin `(1, 0, 2)`,
`b1 = (1, 0, -1)`, `b2 = (0, 1, 0)`, and `b3 = b1 × b2 = (1, 0, 1)`. -/
def tiltedLocalFrame3D : LocalFrame3D :=
  LocalFrame3D.ofCross (mkR3 1 0 2) (mkR3 1 0 (-1)) (mkR3 0 1 0) (by
    intro h
    have h0 := congrArg (fun p : R3 ↦ p 0) h
    simp [cross3_def] at h0)

/-- Local coordinates `(u, h) : R2 × ℝ` of `p : R3` relative to `F : LocalFrame3D`, satisfying
`p = F.origin + u 0 • F.b1 + u 1 • F.b2 + h • F.b3`. -/
noncomputable def localCoords3D (F : LocalFrame3D) (p : R3) : R2 × ℝ :=
  let c := F.basisMatrix⁻¹ *ᵥ (p - F.origin).ofLp
  (mkR2 (c 0) (c 1), c 2)

/-- Definitional unfolding of `localCoords3D`. -/
theorem localCoords3D_def (F : LocalFrame3D) (p : R3) :
    localCoords3D F p =
      let c := F.basisMatrix⁻¹ *ᵥ (p - F.origin).ofLp
      (mkR2 (c 0) (c 1), c 2) := rfl

/-- Reconstruct a point in `R3` from local coordinates `(u, h) : R2 × ℝ` in frame `F`. -/
def fromLocalCoords3D (F : LocalFrame3D) (u : R2) (h : ℝ) : R3 :=
  F.origin + u 0 • F.b1 + u 1 • F.b2 + h • F.b3

/-- Definitional unfolding of `fromLocalCoords3D`. -/
theorem fromLocalCoords3D_def (F : LocalFrame3D) (u : R2) (h : ℝ) :
    fromLocalCoords3D F u h = F.origin + u 0 • F.b1 + u 1 • F.b2 + h • F.b3 := rfl

private lemma basisMatrix_mulVec_eq_linearComb (F : LocalFrame3D) (c : Fin 3 → ℝ) :
    WithLp.toLp 2 (F.basisMatrix *ᵥ c) = c 0 • F.b1 + c 1 • F.b2 + c 2 • F.b3 := by
  ext r
  fin_cases r
  · simp [LocalFrame3D.basisMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [LocalFrame3D.basisMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [LocalFrame3D.basisMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- Round-trip identity: lifting `localCoords3D F p` back to `R3` recovers `p`. -/
theorem fromLocalCoords3D_localCoords3D (F : LocalFrame3D) (p : R3) :
    fromLocalCoords3D F (localCoords3D F p).1 (localCoords3D F p).2 = p := by
  let c : Fin 3 → ℝ := F.basisMatrix⁻¹ *ᵥ (p - F.origin).ofLp
  have hmul : F.basisMatrix *ᵥ c = (p - F.origin).ofLp := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr F.basisMatrix_det_ne_zero),
      Matrix.one_mulVec]
  have hlin : c 0 • F.b1 + c 1 • F.b2 + c 2 • F.b3 = p - F.origin := by
    rw [← basisMatrix_mulVec_eq_linearComb, hmul]
  rw [fromLocalCoords3D_def, localCoords3D_def]
  change F.origin + (mkR2 (c 0) (c 1)) 0 • F.b1 + (mkR2 (c 0) (c 1)) 1 • F.b2 + c 2 • F.b3 = p
  rw [mkR2_apply_zero, mkR2_apply_one, add_assoc, add_assoc, ← add_assoc (c 0 • F.b1), hlin,
    add_sub_cancel]

/-- Inverse round-trip identity: taking local coordinates of `fromLocalCoords3D F u h` recovers
`(u, h)`. -/
theorem localCoords3D_fromLocalCoords3D (F : LocalFrame3D) (u : R2) (h : ℝ) :
    localCoords3D F (fromLocalCoords3D F u h) = (u, h) := by
  let c : Fin 3 → ℝ := ![u 0, u 1, h]
  have hsub : (fromLocalCoords3D F u h - F.origin).ofLp = F.basisMatrix *ᵥ c := by
    have hvec : fromLocalCoords3D F u h - F.origin = c 0 • F.b1 + c 1 • F.b2 + c 2 • F.b3 := by
      rw [fromLocalCoords3D_def]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      abel
    rw [hvec, ← basisMatrix_mulVec_eq_linearComb]
  have hinv : F.basisMatrix⁻¹ *ᵥ (fromLocalCoords3D F u h - F.origin).ofLp = c := by
    rw [hsub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr F.basisMatrix_det_ne_zero),
      Matrix.one_mulVec]
  rw [localCoords3D_def]
  dsimp only
  rw [hinv]
  refine Prod.ext ?_ (by simp [c])
  ext i
  fin_cases i <;> simp [c]

/-- Three-dimensional $L$-ball stencil around target estimate `zHat : R3`. -/
noncomputable def surfaceStencil3D (V : Finset R3) (L : ℝ) (zHat : R3) : Finset R3 :=
  V.filter (fun p ↦ dist zHat p < L)

/-- Definitional unfolding of `surfaceStencil3D`. -/
theorem surfaceStencil3D_def (V : Finset R3) (L : ℝ) (zHat : R3) :
    surfaceStencil3D V L zHat = V.filter (fun p ↦ dist zHat p < L) := rfl

/-- Membership characterization for `surfaceStencil3D`. -/
@[simp, grind =]
theorem mem_surfaceStencil3D {V : Finset R3} {L : ℝ} {zHat p : R3} :
    p ∈ surfaceStencil3D V L zHat ↔ p ∈ V ∧ dist zHat p < L :=
  Finset.mem_filter

/-- Every vertex in `surfaceStencil3D V L zHat` lies strictly within distance `L` of `zHat`. -/
theorem dist_lt_of_mem_surfaceStencil3D {V : Finset R3} {L : ℝ} {zHat p : R3}
    (hp : p ∈ surfaceStencil3D V L zHat) : dist zHat p < L :=
  (mem_surfaceStencil3D.mp hp).2

/-- One step of the local-frame 3D weighted least squares subdivision rule at target `zHat`,
computing the WLS degree-$1$ approximation of the third local coordinate over the projected 2D
local coordinates in `surfaceStencil3D V L zHat` and lifting back to `R3`. -/
noncomputable def surfaceSubdivStep (V : Finset R3) (W : ℝ → ℝ) (L : ℝ) (F : LocalFrame3D)
    (zHat : R3) : R3 :=
  let stencil := surfaceStencil3D V L zHat
  let vHat := (localCoords3D F zHat).1
  let hHat := wlsEval stencil (fun p ↦ (localCoords3D F p).1)
    (fun p ↦ W (dist zHat p / L)) (fun p ↦ (localCoords3D F p).2) vHat
  fromLocalCoords3D F vHat hHat

/-- Definitional unfolding of `surfaceSubdivStep`. -/
theorem surfaceSubdivStep_def (V : Finset R3) (W : ℝ → ℝ) (L : ℝ) (F : LocalFrame3D)
    (zHat : R3) :
    surfaceSubdivStep V W L F zHat =
      fromLocalCoords3D F (localCoords3D F zHat).1
        (wlsEval (surfaceStencil3D V L zHat) (fun p ↦ (localCoords3D F p).1)
          (fun p ↦ W (dist zHat p / L)) (fun p ↦ (localCoords3D F p).2)
          (localCoords3D F zHat).1) := rfl

/-- Exact affine-plane reproduction for `surfaceSubdivStep`: if all stencil vertices lie on an
affine plane `{p | inner ℝ (p - p0) n = 0}` transversal to `F.b3` (`inner ℝ F.b3 n ≠ 0`),
weights are positive on the stencil, and the projected 2D coordinates contain three non-collinear
points, then the subdivided vertex lies on the same affine plane. -/
theorem surfaceSubdivStep_plane_reproduction {V : Finset R3} {W : ℝ → ℝ} {L : ℝ}
    {F : LocalFrame3D} {zHat p0 n : R3}
    (hn : inner ℝ F.b3 n ≠ 0)
    (hplane : ∀ p ∈ surfaceStencil3D V L zHat, inner ℝ (p - p0) n = 0)
    (hw : ∀ p ∈ surfaceStencil3D V L zHat, 0 < W (dist zHat p / L))
    (hnc : ∃ a ∈ surfaceStencil3D V L zHat, ∃ b ∈ surfaceStencil3D V L zHat,
      ∃ c ∈ surfaceStencil3D V L zHat,
        ¬Collinear ℝ
          ({(localCoords3D F a).1, (localCoords3D F b).1, (localCoords3D F c).1} : Set R2)) :
    inner ℝ (surfaceSubdivStep V W L F zHat - p0) n = 0 := by
  let S := surfaceStencil3D V L zHat
  set d : ℝ := inner ℝ F.b3 n
  have hd : d ≠ 0 := hn
  let q : Fin 3 → ℝ :=
    ![-(inner ℝ (F.origin - p0) n) / d, -(inner ℝ F.b1 n) / d, -(inner ℝ F.b2 n) / d]
  have hinner_lift : ∀ (u : R2) (h : ℝ),
      inner ℝ (fromLocalCoords3D F u h - p0) n =
        inner ℝ (F.origin - p0) n + u 0 * inner ℝ F.b1 n +
          u 1 * inner ℝ F.b2 n + h * d := by
    intro u h
    have hdecomp : fromLocalCoords3D F u h - p0 =
        (F.origin - p0) + u 0 • F.b1 + u 1 • F.b2 + h • F.b3 := by
      rw [fromLocalCoords3D_def]
      abel
    rw [hdecomp, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have hz_aff : ∀ p ∈ S, (localCoords3D F p).2 = affinePolyEval q ((localCoords3D F p).1) := by
    intro p hp
    have hp_plane := hplane p hp
    have hrec : fromLocalCoords3D F (localCoords3D F p).1 (localCoords3D F p).2 = p :=
      fromLocalCoords3D_localCoords3D F p
    rw [← hrec, hinner_lift] at hp_plane
    rw [affinePolyEval_def]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hd]
    linarith
  have hdet_pos : 0 < (normalMatrix S (fun p ↦ (localCoords3D F p).1)
      (fun p ↦ W (dist zHat p / L))).det :=
    det_normalMatrix_pos_of_not_collinear hw hnc
  have hw_nonneg : ∀ p ∈ S, 0 ≤ W (dist zHat p / L) := fun p hp ↦ (hw p hp).le
  have hrepro := wlsEval_affine_reproduction hw_nonneg hdet_pos.ne' q hz_aff
    (localCoords3D F zHat).1
  rw [surfaceSubdivStep_def, hinner_lift]
  change inner ℝ (F.origin - p0) n + (localCoords3D F zHat).1 0 * inner ℝ F.b1 n +
    (localCoords3D F zHat).1 1 * inner ℝ F.b2 n +
    wlsEval S (fun p ↦ (localCoords3D F p).1) (fun p ↦ W (dist zHat p / L))
      (fun p ↦ (localCoords3D F p).2) (localCoords3D F zHat).1 * d = 0
  rw [hrepro, affinePolyEval_def]
  simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hd]
  linarith

/-- Corollary of `surfaceSubdivStep_plane_reproduction` when `0 < L` and `W` is strictly positive
on `[0, 1)`. -/
theorem surfaceSubdivStep_plane_reproduction_of_Ico {V : Finset R3} {W : ℝ → ℝ} {L : ℝ}
    {F : LocalFrame3D} {zHat p0 n : R3}
    (hL : 0 < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    (hn : inner ℝ F.b3 n ≠ 0)
    (hplane : ∀ p ∈ surfaceStencil3D V L zHat, inner ℝ (p - p0) n = 0)
    (hnc : ∃ a ∈ surfaceStencil3D V L zHat, ∃ b ∈ surfaceStencil3D V L zHat,
      ∃ c ∈ surfaceStencil3D V L zHat,
        ¬Collinear ℝ
          ({(localCoords3D F a).1, (localCoords3D F b).1, (localCoords3D F c).1} : Set R2)) :
    inner ℝ (surfaceSubdivStep V W L F zHat - p0) n = 0 := by
  refine surfaceSubdivStep_plane_reproduction hn hplane (fun p hp ↦ hW _ ?_) hnc
  exact ⟨div_nonneg dist_nonneg hL.le, (div_lt_one hL).mpr (dist_lt_of_mem_surfaceStencil3D hp)⟩

/-- When the target point `zHat` itself lies on the affine plane of the stencil points,
`surfaceSubdivStep` reproduces `zHat` exactly. -/
theorem surfaceSubdivStep_eq_self_of_mem_plane {V : Finset R3} {W : ℝ → ℝ} {L : ℝ}
    {F : LocalFrame3D} {zHat p0 n : R3}
    (hn : inner ℝ F.b3 n ≠ 0)
    (hzHat : inner ℝ (zHat - p0) n = 0)
    (hplane : ∀ p ∈ surfaceStencil3D V L zHat, inner ℝ (p - p0) n = 0)
    (hw : ∀ p ∈ surfaceStencil3D V L zHat, 0 < W (dist zHat p / L))
    (hnc : ∃ a ∈ surfaceStencil3D V L zHat, ∃ b ∈ surfaceStencil3D V L zHat,
      ∃ c ∈ surfaceStencil3D V L zHat,
        ¬Collinear ℝ
          ({(localCoords3D F a).1, (localCoords3D F b).1, (localCoords3D F c).1} : Set R2)) :
    surfaceSubdivStep V W L F zHat = zHat := by
  have hstep := surfaceSubdivStep_plane_reproduction hn hplane hw hnc
  set hHat := wlsEval (surfaceStencil3D V L zHat) (fun p ↦ (localCoords3D F p).1)
    (fun p ↦ W (dist zHat p / L)) (fun p ↦ (localCoords3D F p).2) (localCoords3D F zHat).1
  have hdiff_eq : surfaceSubdivStep V W L F zHat - zHat =
      (hHat - (localCoords3D F zHat).2) • F.b3 := by
    rw [surfaceSubdivStep_def]
    conv_lhs => rhs; rw [← fromLocalCoords3D_localCoords3D F zHat]
    simp only [fromLocalCoords3D_def]
    rw [sub_smul]
    abel
  have hinner0 : inner ℝ (surfaceSubdivStep V W L F zHat - zHat) n = 0 := by
    have hsplit : surfaceSubdivStep V W L F zHat - zHat =
        (surfaceSubdivStep V W L F zHat - p0) - (zHat - p0) := by abel
    rw [hsplit, inner_sub_left, hstep, hzHat, sub_zero]
  rw [hdiff_eq, real_inner_smul_left] at hinner0
  have hcoeff0 : hHat - (localCoords3D F zHat).2 = 0 :=
    (mul_eq_zero.mp hinner0).resolve_right hn
  rw [sub_eq_zero.mp hcoeff0, sub_self, zero_smul] at hdiff_eq
  exact sub_eq_zero.mp hdiff_eq

/-- Concrete non-vacuity witness on `tiltedLocalFrame3D`: three non-collinear vertices on the
tilted plane `x + y + z = 3` and an off-plane noisy target `zHat = (1, 0, 3)` satisfy all
hypotheses of `surfaceSubdivStep_plane_reproduction` with `W(t) = 1 - t` and `L = 3`, placing the
subdivided vertex back onto `x + y + z = 3`. -/
theorem exists_surfaceSubdivStep_tilted_witness :
    let p0 : R3 := mkR3 1 0 2
    let p1 : R3 := mkR3 2 0 1
    let p2 : R3 := mkR3 1 1 1
    let V : Finset R3 := {p0, p1, p2}
    let W : ℝ → ℝ := fun t ↦ 1 - t
    let L : ℝ := 3
    let F : LocalFrame3D := tiltedLocalFrame3D
    let zHat : R3 := mkR3 1 0 3
    let n : R3 := mkR3 1 1 1
    inner ℝ F.b3 n ≠ 0 ∧
      (∀ p ∈ surfaceStencil3D V L zHat, inner ℝ (p - p0) n = 0) ∧
      (∀ p ∈ surfaceStencil3D V L zHat, 0 < W (dist zHat p / L)) ∧
      (∃ a ∈ surfaceStencil3D V L zHat, ∃ b ∈ surfaceStencil3D V L zHat,
        ∃ c ∈ surfaceStencil3D V L zHat,
          ¬Collinear ℝ
            ({(localCoords3D F a).1, (localCoords3D F b).1, (localCoords3D F c).1} : Set R2)) ∧
      inner ℝ (surfaceSubdivStep V W L F zHat - p0) n = 0 := by
  intro p0 p1 p2 V W L F zHat n
  have hn : inner ℝ F.b3 n ≠ 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [F, tiltedLocalFrame3D, LocalFrame3D.ofCross, cross3_def, n]
  have hdist0 : dist zHat p0 < L := by
    have hsq : dist zHat p0 ^ 2 = 1 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp [zHat, p0, Real.dist_eq]
      norm_num
    nlinarith [dist_nonneg (x := zHat) (y := p0)]
  have hdist1 : dist zHat p1 < L := by
    have hsq : dist zHat p1 ^ 2 = 5 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp [zHat, p1, Real.dist_eq]
      norm_num
    nlinarith [dist_nonneg (x := zHat) (y := p1)]
  have hdist2 : dist zHat p2 < L := by
    have hsq : dist zHat p2 ^ 2 = 5 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp [zHat, p2, Real.dist_eq]
      norm_num
    nlinarith [dist_nonneg (x := zHat) (y := p2)]
  have hp0S : p0 ∈ surfaceStencil3D V L zHat :=
    mem_surfaceStencil3D.mpr ⟨by simp [V], hdist0⟩
  have hp1S : p1 ∈ surfaceStencil3D V L zHat :=
    mem_surfaceStencil3D.mpr ⟨by simp [V], hdist1⟩
  have hp2S : p2 ∈ surfaceStencil3D V L zHat :=
    mem_surfaceStencil3D.mpr ⟨by simp [V], hdist2⟩
  have hplane : ∀ p ∈ surfaceStencil3D V L zHat, inner ℝ (p - p0) n = 0 := by
    intro p hp
    have hpV := (mem_surfaceStencil3D.mp hp).1
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hpV
    rcases hpV with rfl | rfl | rfl
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [p0, n]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [p0, p1, n]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [p0, p2, n]; norm_num
  have hw : ∀ p ∈ surfaceStencil3D V L zHat, 0 < W (dist zHat p / L) := by
    intro p hp
    have hlt := dist_lt_of_mem_surfaceStencil3D hp
    have hdiv : dist zHat p / L < 1 := (div_lt_one (by norm_num [L])).mpr hlt
    dsimp [W]
    linarith
  have hc0 : (localCoords3D F p0).1 = mkR2 0 0 := by
    have h := congrArg Prod.fst (localCoords3D_fromLocalCoords3D F (mkR2 0 0) 0)
    have hpt : fromLocalCoords3D F (mkR2 0 0) 0 = p0 := by
      ext i
      fin_cases i <;> simp [fromLocalCoords3D_def, F, tiltedLocalFrame3D,
        LocalFrame3D.ofCross, p0]
    rwa [hpt] at h
  have hc1 : (localCoords3D F p1).1 = mkR2 1 0 := by
    have h := congrArg Prod.fst (localCoords3D_fromLocalCoords3D F (mkR2 1 0) 0)
    have hpt : fromLocalCoords3D F (mkR2 1 0) 0 = p1 := by
      ext i
      fin_cases i <;> simp [fromLocalCoords3D_def, F, tiltedLocalFrame3D,
        LocalFrame3D.ofCross, p1] <;> norm_num
    rwa [hpt] at h
  have hc2 : (localCoords3D F p2).1 = mkR2 (1 / 2) 1 := by
    have h := congrArg Prod.fst (localCoords3D_fromLocalCoords3D F (mkR2 (1 / 2) 1) (-(1 / 2)))
    have hpt : fromLocalCoords3D F (mkR2 (1 / 2) 1) (-(1 / 2)) = p2 := by
      ext i
      fin_cases i <;> simp [fromLocalCoords3D_def, F, tiltedLocalFrame3D,
        LocalFrame3D.ofCross, cross3_def, p2]; norm_num
    rwa [hpt] at h
  have hnc : ∃ a ∈ surfaceStencil3D V L zHat, ∃ b ∈ surfaceStencil3D V L zHat,
      ∃ c ∈ surfaceStencil3D V L zHat,
        ¬Collinear ℝ
          ({(localCoords3D F a).1, (localCoords3D F b).1, (localCoords3D F c).1} : Set R2) := by
    refine ⟨p0, hp0S, p1, hp1S, p2, hp2S, ?_⟩
    rw [hc0, hc1, hc2, not_collinear_iff_det3Pts_ne_zero, det3Pts_eq]
    simp
  exact ⟨hn, hplane, hw, hnc, surfaceSubdivStep_plane_reproduction hn hplane hw hnc⟩

end Papers.arxiv_2507_18976
