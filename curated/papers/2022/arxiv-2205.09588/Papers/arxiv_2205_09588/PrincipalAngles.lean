module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itay Evron, Edward Moroshko, Rachel Ward,
   Nati Srebro, Daniel Soudry, "How catastrophic can catastrophic forgetting be in linear
   regression?", arXiv:2205.09588 (v1), https://arxiv.org/abs/2205.09588. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09588.ForgettingDynamics
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
public import PaperLib.Statistics.Semiparametric.AlternatingProjection

/-!
# Principal Angles Between Tasks, Knyazev–Argentati Symmetry, and Kayalar–Weinert Identity

This module formalizes Appendix A.1 (`90b_principal.tex`) and the Friedrichs-angle /
Kayalar–Weinert identity from Section 5 (`05_alternating.tex`) of `arXiv:2205.09588v1`.

## Main declarations

* `Papers.arxiv_2205_09588.taskPrincipalCosines`,
  `Papers.arxiv_2205_09588.taskPrincipalAngle`,
  `Papers.arxiv_2205_09588.taskPrincipalCosines_eq_sSup`: principal cosines and principal angles
  between two regression tasks, and the Björck–Golub recursive variational characterization.
* `Papers.arxiv_2205_09588.principalCosines_orthogonal_ncard_eq`,
  `Papers.arxiv_2205_09588.nonzero_principalAngles_rowSpace_eq_nullSpace`: finite-dimensional
  Knyazev–Argentati orthogonal-complement symmetry (`clm:same_angles`) and affine invariance of
  task solution spaces.
* `Papers.arxiv_2205_09588.norm_id_sub_starProjection_comp_pow_sq`,
  `Papers.arxiv_2205_09588.norm_id_sub_nullProj_comp_pow_sq`: exact principal-angle formula for
  `‖(I - P₁) (P₂ P₁)^n‖²` (`lem:principal_form`).
* `Papers.arxiv_2205_09588.friedrichsDualCosine_eq_sSup_principalCosines_lt_one`,
  `Papers.arxiv_2205_09588.norm_comp_starProjection_pow_sub_inf_sq`,
  `Papers.arxiv_2205_09588.exists_unit_norm_comp_starProjection_pow_sub_inf_eq`:
  finite-dimensional Friedrichs-angle characterization and exact Kayalar–Weinert alternating-
  projection norm identity.

## Source correspondence

* `90b_principal.tex`: Definition (lines 8–45), `clm:same_angles`,
  `lem:principal_form`.
* `05_alternating.tex`: Section `sec:two_tasks` (lines 53–165),
  Kayalar–Weinert Theorem 2 identity.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_09588

open Module
open scoped InnerProductSpace

/-! ### Principal cosines, principal angles, and Björck–Golub characterization -/

section TaskPrincipalAngles

/-- The principal cosines between two regression tasks, defined as the principal cosines
`task₁.rowSpace.principalCosines task₂.rowSpace` of their data row spaces. -/
noncomputable def taskPrincipalCosines {d : ℕ} (task₁ task₂ : RegressionTask d) : ℕ →₀ ℝ :=
  task₁.rowSpace.principalCosines task₂.rowSpace

theorem taskPrincipalCosines_def {d : ℕ} (task₁ task₂ : RegressionTask d) :
    taskPrincipalCosines task₁ task₂ = task₁.rowSpace.principalCosines task₂.rowSpace := by rfl

/-- The `i`-th principal angle `θ_i = arccos (cos θ_i)` between two regression tasks, lying in
`[0, π / 2]` in nondecreasing order. -/
noncomputable def taskPrincipalAngle {d : ℕ} (task₁ task₂ : RegressionTask d) (i : ℕ) : ℝ :=
  Real.arccos (taskPrincipalCosines task₁ task₂ i)

theorem taskPrincipalAngle_def {d : ℕ} (task₁ task₂ : RegressionTask d) (i : ℕ) :
    taskPrincipalAngle task₁ task₂ i = Real.arccos (taskPrincipalCosines task₁ task₂ i) := by rfl

end TaskPrincipalAngles

section TaskPrincipalAnglesProperties

/-- Principal cosines between two tasks are nonnegative. -/
theorem taskPrincipalCosines_nonneg {d : ℕ} (task₁ task₂ : RegressionTask d) (i : ℕ) :
    0 ≤ taskPrincipalCosines task₁ task₂ i :=
  Submodule.principalCosines_nonneg task₁.rowSpace task₂.rowSpace i

/-- Principal cosines between two tasks are at most `1`. -/
theorem taskPrincipalCosines_le_one {d : ℕ} (task₁ task₂ : RegressionTask d) (i : ℕ) :
    taskPrincipalCosines task₁ task₂ i ≤ 1 :=
  Submodule.principalCosines_le_one task₁.rowSpace task₂.rowSpace i

/-- Principal cosines between two tasks are nonincreasing in the index `i`. -/
theorem taskPrincipalCosines_antitone {d : ℕ} (task₁ task₂ : RegressionTask d) :
    Antitone (taskPrincipalCosines task₁ task₂) :=
  Submodule.principalCosines_antitone task₁.rowSpace task₂.rowSpace

/-- Principal cosines between two tasks are symmetric in the two task arguments. -/
theorem taskPrincipalCosines_comm {d : ℕ} (task₁ task₂ : RegressionTask d) :
    taskPrincipalCosines task₁ task₂ = taskPrincipalCosines task₂ task₁ :=
  Submodule.principalCosines_comm task₁.rowSpace task₂.rowSpace

/-- Task principal cosines vanish from `min task₁.rank task₂.rank` onward. -/
theorem taskPrincipalCosines_of_min_rank_le {d : ℕ} (task₁ task₂ : RegressionTask d)
    {i : ℕ} (hi : min task₁.rank task₂.rank ≤ i) :
    taskPrincipalCosines task₁ task₂ i = 0 := by
  rcases min_le_iff.mp hi with h1 | h2
  · exact Submodule.principalCosines_of_finrank_le task₁.rowSpace task₂.rowSpace
      (by rwa [← task₁.rank_eq_finrank_rowSpace])
  · rw [taskPrincipalCosines_comm]
    exact Submodule.principalCosines_of_finrank_le task₂.rowSpace task₁.rowSpace
      (by rwa [← task₂.rank_eq_finrank_rowSpace])

/-- Task principal angles `arccos (taskPrincipalCosines task₁ task₂ i)` are nondecreasing
(`Monotone`) in `i`, whereas `Submodule.principalAngles` (`arcsin (principalSines)`) from
`TauCeti` is nonincreasing (`Antitone`) in `i`. -/
theorem taskPrincipalAngle_monotone {d : ℕ} (task₁ task₂ : RegressionTask d) :
    Monotone (taskPrincipalAngle task₁ task₂) := fun _ _ hij ↦
  Real.arccos_le_arccos (taskPrincipalCosines_antitone task₁ task₂ hij)

/-- Task principal angles are nonnegative. -/
theorem taskPrincipalAngle_nonneg {d : ℕ} (task₁ task₂ : RegressionTask d) (i : ℕ) :
    0 ≤ taskPrincipalAngle task₁ task₂ i :=
  Real.arccos_nonneg _

/-- Task principal angles are at most `π / 2`. -/
theorem taskPrincipalAngle_le_pi_div_two {d : ℕ} (task₁ task₂ : RegressionTask d) (i : ℕ) :
    taskPrincipalAngle task₁ task₂ i ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (taskPrincipalCosines_nonneg task₁ task₂ i)

/-- The cosine of the `i`-th task principal angle is the `i`-th task principal cosine. -/
@[simp]
theorem cos_taskPrincipalAngle {d : ℕ} (task₁ task₂ : RegressionTask d) (i : ℕ) :
    Real.cos (taskPrincipalAngle task₁ task₂ i) = taskPrincipalCosines task₁ task₂ i :=
  Real.cos_arccos (by linarith [taskPrincipalCosines_nonneg task₁ task₂ i])
    (taskPrincipalCosines_le_one task₁ task₂ i)

/-- Task principal angles are symmetric in the two task arguments. -/
theorem taskPrincipalAngle_comm {d : ℕ} (task₁ task₂ : RegressionTask d) (i : ℕ) :
    taskPrincipalAngle task₁ task₂ i = taskPrincipalAngle task₂ task₁ i := by
  rw [taskPrincipalAngle_def, taskPrincipalAngle_def, taskPrincipalCosines_comm]

end TaskPrincipalAnglesProperties

/-! ### Björck–Golub recursive variational characterization -/

section BjorckGolubCharacterization

private theorem starProjection_comp_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : Submodule ℝ E) :
    K.starProjection ∘L K.starProjection = K.starProjection := by
  rw [← ContinuousLinearMap.mul_def, K.isIdempotentElem_starProjection.eq]

private theorem adjoint_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : Submodule ℝ E) :
    K.starProjection.adjoint = K.starProjection :=
  isSelfAdjoint_iff.mp (isSelfAdjoint_starProjection K)

/-- **Björck–Golub recursive variational characterization** of principal cosines and principal
vectors between two finite-dimensional subspaces `U, V ≤ E`. -/
theorem exists_principalVectors_eq_sSup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U V : Submodule ℝ E) :
    ∃ (u v : Fin (min (finrank ℝ U) (finrank ℝ V)) → E),
      (∀ j, u j ∈ U) ∧ (∀ j, v j ∈ V) ∧ Orthonormal ℝ u ∧ Orthonormal ℝ v ∧
        (∀ i : Fin (min (finrank ℝ U) (finrank ℝ V)),
          |⟪u i, v i⟫_ℝ| = U.principalCosines V i ∧
          U.principalCosines V i =
            sSup {r : ℝ | ∃ x ∈ U, ∃ y ∈ V, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
              (∀ j : Fin (min (finrank ℝ U) (finrank ℝ V)),
                (j : ℕ) < i → ⟪x, u j⟫_ℝ = 0 ∧ ⟪y, v j⟫_ℝ = 0) ∧
              r = |⟪x, y⟫_ℝ|}) := by
  let S_V : U →L[ℝ] V :=
    (V.starProjection.codRestrict V V.starProjection_apply_mem) ∘L U.subtypeL
  let S : U →ₗ[ℝ] V := (S_V : U →ₗ[ℝ] V)
  have hnorm_eq : ∀ x : U, ‖S x‖ = ‖(V.starProjection ∘L U.subtypeL : U →L[ℝ] E) x‖ :=
    fun _ ↦ rfl
  have hsv_eq : S.singularValues = U.principalCosines V := by
    have h1 := LinearMap.singularValues_eq_of_norm_apply_eq hnorm_eq
    have h2 := V.principalCosines_range_eq_singularValues (X := U.subtypeL) U.subtypeₗᵢ.isometry
    have hrange : U.subtypeL.range = U := by ext y; simp
    rw [hrange] at h2
    exact h1.trans h2.symm
  let u_sub : OrthonormalBasis (Fin (finrank ℝ U)) ℝ U := S.rightSingularBasis
  obtain ⟨wV, hwV⟩ := S.exists_orthonormalBasis_apply_eq_leftSingularVector
  let m := min (finrank ℝ U) (finrank ℝ V)
  let idxU : Fin m → Fin (finrank ℝ U) := fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩
  let idxV : Fin m → Fin (finrank ℝ V) := fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 (min_le_right _ _)⟩
  let u : Fin m → E := fun k ↦ (u_sub (idxU k) : E)
  let v : Fin m → E := fun k ↦ (wV (idxV k) : E)
  have hu_mem : ∀ j, u j ∈ U := fun j ↦ (u_sub (idxU j)).2
  have hv_mem : ∀ j, v j ∈ V := fun j ↦ (wV (idxV j)).2
  have hu_orth : Orthonormal ℝ u := by
    refine orthonormal_iff_ite.mpr fun j k ↦ ?_
    change ⟪u_sub (idxU j), u_sub (idxU k)⟫_ℝ = if j = k then 1 else 0
    rw [orthonormal_iff_ite.mp u_sub.orthonormal]
    simp [idxU, Fin.ext_iff]
  have hv_orth : Orthonormal ℝ v := by
    refine orthonormal_iff_ite.mpr fun j k ↦ ?_
    change ⟪wV (idxV j), wV (idxV k)⟫_ℝ = if j = k then 1 else 0
    rw [orthonormal_iff_ite.mp wV.orthonormal]
    simp [idxV, Fin.ext_iff]
  have hinner_eq : ∀ i : Fin m, ⟪u i, v i⟫_ℝ = U.principalCosines V i := by
    intro i
    have hproj : ⟪u i, v i⟫_ℝ = ⟪S (u_sub (idxU i)), wV (idxV i)⟫_ℝ := by
      calc ⟪u i, v i⟫_ℝ = ⟪u i, V.starProjection (v i)⟫_ℝ := by
            rw [V.starProjection_eq_self_iff.mpr (hv_mem i)]
        _ = ⟪V.starProjection (u i), v i⟫_ℝ :=
            (V.inner_starProjection_left_eq_right (u i) (v i)).symm
        _ = ⟪S (u_sub (idxU i)), wV (idxV i)⟫_ℝ := rfl
    rw [hproj, show S (u_sub (idxU i)) = S.singularValues (idxU i) • S.leftSingularVector (idxU i)
      from by simpa [u_sub] using S.apply_rightSingularBasis (idxU i)]
    rw [real_inner_smul_left]
    by_cases hσ : S.singularValues (idxU i) = 0
    · rw [hσ, zero_mul, ← hsv_eq]
      exact hσ.symm
    · have hw_eq : wV (idxV i) = S.leftSingularVector (idxU i) := hwV (idxU i) (idxV i) rfl hσ
      rw [hw_eq, orthonormal_iff_ite.mp S.orthonormal_leftSingularVector ⟨idxU i, hσ⟩ ⟨idxU i, hσ⟩]
      simp only [ite_true, mul_one, ← hsv_eq]
      rfl
  refine ⟨u, v, hu_mem, hv_mem, hu_orth, hv_orth, fun i ↦ ?_⟩
  have habs_eq : |⟪u i, v i⟫_ℝ| = U.principalCosines V i := by
    rw [hinner_eq i, abs_of_nonneg (U.principalCosines_nonneg V i)]
  refine ⟨habs_eq, ?_⟩
  let Aset : Set ℝ :=
    {r : ℝ | ∃ x ∈ U, ∃ y ∈ V, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      (∀ j : Fin m, (j : ℕ) < i → ⟪x, u j⟫_ℝ = 0 ∧ ⟪y, v j⟫_ℝ = 0) ∧
      r = |⟪x, y⟫_ℝ|}
  have hmem : U.principalCosines V i ∈ Aset := by
    refine ⟨u i, hu_mem i, v i, hv_mem i, hu_orth.1 i, hv_orth.1 i, fun j hj ↦ ?_, habs_eq.symm⟩
    have hne : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
    exact ⟨(orthonormal_iff_ite.mp hu_orth i j).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hne),
      (orthonormal_iff_ite.mp hv_orth i j).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hne)⟩
  have hbdd : BddAbove Aset := ⟨1, by
    rintro _ ⟨x, -, y, -, hx, hy, -, rfl⟩
    exact (abs_real_inner_le_norm x y).trans (by rw [hx, hy, mul_one])⟩
  refine le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨_, hmem⟩ ?_)
  rintro _ ⟨x, hxU, y, hyV, hx1, hy1, horth, rfl⟩
  let x' : U := ⟨x, hxU⟩
  have hspan : x' ∈ u_sub.spanIndices {k : Fin (finrank ℝ U) | (i : ℕ) ≤ (k : ℕ)} := by
    rw [u_sub.mem_spanIndices_iff]
    intro k hk
    have hk_lt : (k : ℕ) < i := not_le.mp hk
    have hkm : (k : ℕ) < m := lt_trans hk_lt i.2
    have h0 : ⟪x, u ⟨k, hkm⟩⟫_ℝ = 0 := (horth ⟨k, hkm⟩ hk_lt).1
    have hu_eq : u ⟨k, hkm⟩ = (u_sub k : E) := congrArg (fun j ↦ (u_sub j : E)) (Fin.ext rfl)
    rw [OrthonormalBasis.repr_apply_apply]
    change ⟪(u_sub k : E), x⟫_ℝ = 0
    rwa [real_inner_comm, ← hu_eq]
  have hSV_le : ‖S x'‖ ≤ U.principalCosines V i := by
    have h1 := S.norm_apply_le_singularValues_mul_norm hspan
    rwa [hsv_eq, show ‖x'‖ = 1 from hx1, mul_one] at h1
  have hinner_proj : ⟪x, y⟫_ℝ = ⟪(S x' : E), y⟫_ℝ := by
    calc ⟪x, y⟫_ℝ = ⟪x, V.starProjection y⟫_ℝ := by rw [V.starProjection_eq_self_iff.mpr hyV]
      _ = ⟪V.starProjection x, y⟫_ℝ := (V.inner_starProjection_left_eq_right x y).symm
      _ = ⟪(S x' : E), y⟫_ℝ := rfl
  calc |⟪x, y⟫_ℝ| = |⟪(S x' : E), y⟫_ℝ| := by rw [hinner_proj]
    _ ≤ ‖(S x' : E)‖ * ‖y‖ := abs_real_inner_le_norm _ _
    _ = ‖S x'‖ := by rw [hy1, mul_one]; rfl
    _ ≤ U.principalCosines V i := hSV_le

/-- **Björck–Golub variational characterization** specialized to the row spaces of two
regression tasks. -/
theorem taskPrincipalCosines_eq_sSup {d : ℕ} (task₁ task₂ : RegressionTask d) :
    ∃ (u v : Fin (min task₁.rank task₂.rank) → EuclideanSpace ℝ (Fin d)),
      (∀ j, u j ∈ task₁.rowSpace) ∧ (∀ j, v j ∈ task₂.rowSpace) ∧
        Orthonormal ℝ u ∧ Orthonormal ℝ v ∧
        (∀ i : Fin (min task₁.rank task₂.rank),
          |⟪u i, v i⟫_ℝ| = taskPrincipalCosines task₁ task₂ i ∧
          taskPrincipalCosines task₁ task₂ i =
            sSup {r : ℝ | ∃ x ∈ task₁.rowSpace, ∃ y ∈ task₂.rowSpace,
              ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
              (∀ j : Fin (min task₁.rank task₂.rank),
                (j : ℕ) < i → ⟪x, u j⟫_ℝ = 0 ∧ ⟪y, v j⟫_ℝ = 0) ∧
              r = |⟪x, y⟫_ℝ|}) := by
  have hmin : min task₁.rank task₂.rank =
      min (finrank ℝ task₁.rowSpace) (finrank ℝ task₂.rowSpace) := by
    rw [task₁.rank_eq_finrank_rowSpace, task₂.rank_eq_finrank_rowSpace]
  obtain ⟨u, v, hu, hv, huo, hvo, hprop⟩ :=
    exists_principalVectors_eq_sSup task₁.rowSpace task₂.rowSpace
  let e : Fin (min task₁.rank task₂.rank) ≃
      Fin (min (finrank ℝ task₁.rowSpace) (finrank ℝ task₂.rowSpace)) := finCongr hmin
  refine ⟨u ∘ e, v ∘ e, fun j ↦ hu (e j), fun j ↦ hv (e j),
    huo.comp e e.injective, hvo.comp e e.injective, fun i ↦ ?_⟩
  rcases hprop (e i) with ⟨habs, hsup⟩
  refine ⟨by simpa [e, taskPrincipalCosines_def] using habs, ?_⟩
  have hval : (i : ℕ) = ((e i : Fin _) : ℕ) := rfl
  rw [taskPrincipalCosines_def, hval, hsup]
  congr 1
  ext r
  constructor <;> rintro ⟨x, hx, y, hy, hx1, hy1, horth, rfl⟩ <;>
    refine ⟨x, hx, y, hy, hx1, hy1, fun j hj ↦ ?_, rfl⟩
  · simpa [e] using horth (e j) (by simpa [e] using hj)
  · simpa [e] using horth (e.symm j) (by simpa [e] using hj)

end BjorckGolubCharacterization

/-! ### Knyazev–Argentati orthogonal symmetry (`clm:same_angles`) -/

section KnyazevArgentatiSymmetry

private theorem adjoint_comp_cosThetaMap_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A B : Submodule ℝ E) (x : E) :
    (LinearMap.adjoint (A.cosThetaMap B : E →ₗ[ℝ] E) ∘ₗ (A.cosThetaMap B : E →ₗ[ℝ] E)) x =
      A.starProjection (B.starProjection (A.starProjection x)) := by
  rw [Submodule.cosThetaMap_def, ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_apply,
    LinearMap.adjoint_comp, B.starProjection_isSymmetric.adjoint_eq,
    A.starProjection_isSymmetric.adjoint_eq]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [B.starProjection_eq_self_iff.mpr (B.starProjection_apply_mem _)]

private theorem adjoint_comp_sinThetaMap_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A B : Submodule ℝ E) (x : E) :
    (LinearMap.adjoint (A.sinThetaMap B : E →ₗ[ℝ] E) ∘ₗ (A.sinThetaMap B : E →ₗ[ℝ] E)) x =
      A.starProjection x - A.starProjection (B.starProjection (A.starProjection x)) := by
  rw [Submodule.sinThetaMap_def, ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_apply,
    LinearMap.adjoint_comp, Bᗮ.starProjection_isSymmetric.adjoint_eq,
    A.starProjection_isSymmetric.adjoint_eq]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [Bᗮ.starProjection_eq_self_iff.mpr (Bᗮ.starProjection_apply_mem _),
    Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply, map_sub,
    A.starProjection_eq_self_iff.mpr (A.starProjection_apply_mem _)]

private theorem eigenspace_cosThetaMap_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A B : Submodule ℝ E)
    {μ : ℝ} (hμ : μ ≠ 0) :
    Module.End.eigenspace
        (LinearMap.adjoint (A.cosThetaMap B : E →ₗ[ℝ] E) ∘ₗ (A.cosThetaMap B : E →ₗ[ℝ] E)) μ =
      Module.End.eigenspace
        ((A.starProjection : E →ₗ[ℝ] E) ∘ₗ (B.starProjection : E →ₗ[ℝ] E)) μ := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    adjoint_comp_cosThetaMap_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  constructor
  · intro h
    have hA : A.starProjection x = x := by
      refine smul_right_injective E hμ ?_
      calc μ • A.starProjection x = A.starProjection (μ • x) := (map_smul _ _ _).symm
        _ = A.starProjection (A.starProjection (B.starProjection (A.starProjection x))) := by rw [h]
        _ = A.starProjection (B.starProjection (A.starProjection x)) :=
            A.starProjection_eq_self_iff.mpr (A.starProjection_apply_mem _)
        _ = μ • x := h
    rwa [hA] at h
  · intro h
    have hxA : x ∈ A := by
      rw [← inv_smul_smul₀ hμ x, ← h]
      exact A.smul_mem _ (A.starProjection_apply_mem _)
    rwa [A.starProjection_eq_self_iff.mpr hxA]

private theorem eigenspace_sinThetaMap_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A B : Submodule ℝ E)
    {μ : ℝ} (hμ₀ : μ ≠ 0) (hμ₁ : μ ≠ 1) :
    Module.End.eigenspace
        (LinearMap.adjoint (A.sinThetaMap B : E →ₗ[ℝ] E) ∘ₗ (A.sinThetaMap B : E →ₗ[ℝ] E)) μ =
      Module.End.eigenspace
        ((A.starProjection : E →ₗ[ℝ] E) ∘ₗ (B.starProjection : E →ₗ[ℝ] E)) (1 - μ) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    adjoint_comp_sinThetaMap_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  constructor
  · intro h
    have hA : A.starProjection x = x := by
      refine smul_right_injective E hμ₀ ?_
      have hP (y : E) : A.starProjection (A.starProjection y) = A.starProjection y :=
        A.starProjection_eq_self_iff.mpr (A.starProjection_apply_mem y)
      calc μ • A.starProjection x = A.starProjection (μ • x) := (map_smul _ _ _).symm
        _ = A.starProjection (A.starProjection x -
              A.starProjection (B.starProjection (A.starProjection x))) := by rw [h]
        _ = A.starProjection x - A.starProjection (B.starProjection (A.starProjection x)) := by
            rw [map_sub, hP, hP]
        _ = μ • x := h
    rw [hA] at h
    rw [sub_smul, one_smul, ← h, sub_sub_cancel]
  · intro h
    have hxA : x ∈ A := by
      rw [← inv_smul_smul₀ (sub_ne_zero.mpr hμ₁.symm) x, ← h]
      exact A.smul_mem _ (A.starProjection_apply_mem _)
    rw [A.starProjection_eq_self_iff.mpr hxA, h, sub_smul, one_smul, sub_sub_cancel]

/-- For `s ∈ (0, 1)`, the multiplicity of `s` as a principal cosine equals the multiplicity of
`√(1 - s²)` as a principal sine. -/
theorem ncard_ofPred_principalCosines_eq_principalSines {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A B : Submodule ℝ E)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    {i : ℕ | A.principalCosines B i = s}.ncard =
      {i : ℕ | A.principalSines B i = Real.sqrt (1 - s ^ 2)}.ncard := by
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have h1s : 0 < 1 - s ^ 2 := by nlinarith
  have ht0 : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1s
  have ht_sq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1s.le
  have hne0 : (1 - s ^ 2 : ℝ) ≠ 0 := h1s.ne'
  have hne1 : (1 - s ^ 2 : ℝ) ≠ 1 := by nlinarith
  have hsp :
      Module.End.eigenspace
          (LinearMap.adjoint (A.cosThetaMap B : E →ₗ[ℝ] E) ∘ₗ (A.cosThetaMap B : E →ₗ[ℝ] E))
          (s ^ 2) =
        Module.End.eigenspace
          (LinearMap.adjoint (A.sinThetaMap B : E →ₗ[ℝ] E) ∘ₗ (A.sinThetaMap B : E →ₗ[ℝ] E))
          (1 - s ^ 2) := by
    rw [eigenspace_cosThetaMap_eq A B (pow_pos hs0 2).ne',
      eigenspace_sinThetaMap_eq A B hne0 hne1, sub_sub_cancel]
  rw [Submodule.principalCosines_def, Submodule.principalSines_def,
    LinearMap.ncard_ofPred_singularValues_eq _ hs0,
    LinearMap.ncard_ofPred_singularValues_eq _ ht0]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [ht_sq]
  exact congrArg (fun M : Submodule ℝ E ↦ finrank ℝ M) hsp

/-- **Knyazev–Argentati orthogonal symmetry**: for any `s ∈ (0, 1)`, the multiplicity of `s`
among the principal cosines of `(U, V)` equals its multiplicity among the principal cosines of
`(Uᗮ, Vᗮ)`. -/
theorem principalCosines_orthogonal_ncard_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U V : Submodule ℝ E)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    {i : ℕ | U.principalCosines V i = s}.ncard =
      {i : ℕ | Uᗮ.principalCosines Vᗮ i = s}.ncard := by
  let t := Real.sqrt (1 - s ^ 2)
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_pos.mpr h1s, ?_⟩
    rw [Real.sqrt_lt' one_pos]
    nlinarith [hs.1]
  have hsq : Real.sqrt (1 - t ^ 2) = s := by
    have ht_sq : t ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1s.le
    rw [ht_sq, sub_sub_cancel, Real.sqrt_sq hs.1.le]
  have hsin_cos : ∀ A B : Submodule ℝ E, A.principalSines B = A.principalCosines Bᗮ := fun A B ↦ by
    rw [Submodule.principalSines_def, Submodule.sinThetaMap_def,
      Submodule.principalCosines_def, Submodule.cosThetaMap_def]
  calc {i : ℕ | U.principalCosines V i = s}.ncard
      = {i : ℕ | U.principalSines V i = t}.ncard :=
        ncard_ofPred_principalCosines_eq_principalSines U V hs
    _ = {i : ℕ | U.principalCosines Vᗮ i = t}.ncard := by rw [hsin_cos U V]
    _ = {i : ℕ | Vᗮ.principalCosines U i = t}.ncard := by rw [Submodule.principalCosines_comm U Vᗮ]
    _ = {i : ℕ | Vᗮ.principalSines U i = Real.sqrt (1 - t ^ 2)}.ncard :=
        ncard_ofPred_principalCosines_eq_principalSines Vᗮ U ht
    _ = {i : ℕ | Vᗮ.principalCosines Uᗮ i = s}.ncard := by rw [hsin_cos Vᗮ U, hsq]
    _ = {i : ℕ | Uᗮ.principalCosines Vᗮ i = s}.ncard := by
        rw [Submodule.principalCosines_comm Vᗮ Uᗮ]

private theorem finrank_range_cosThetaMap_add_inf_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A B : Submodule ℝ E) :
    finrank ℝ (LinearMap.range (A.cosThetaMap B : E →ₗ[ℝ] E)) + finrank ℝ ↥(A ⊓ Bᗮ) =
      finrank ℝ A := by
  let f : A →ₗ[ℝ] E := (B.starProjection : E →ₗ[ℝ] E) ∘ₗ A.subtype
  have hrange : LinearMap.range (A.cosThetaMap B : E →ₗ[ℝ] E) = LinearMap.range f := by
    ext y
    simp only [LinearMap.mem_range, Submodule.cosThetaMap_def, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe, f, Submodule.coe_subtype]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨A.starProjection x, A.starProjection_apply_mem x⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, by rw [A.starProjection_eq_self_iff.mpr hx]⟩
  let eKer : LinearMap.ker f ≃ₗ[ℝ] ↥(A ⊓ Bᗮ) :=
    { toFun := fun ⟨⟨x, hxA⟩, hxker⟩ ↦ ⟨x, hxA, (B.starProjection_apply_eq_zero_iff).mp hxker⟩
      invFun := fun ⟨x, hxA, hxB⟩ ↦ ⟨⟨x, hxA⟩, (B.starProjection_apply_eq_zero_iff).mpr hxB⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : finrank ℝ (LinearMap.ker f) = finrank ℝ ↥(A ⊓ Bᗮ) := eKer.finrank_eq
  rw [hrange, ← hker]
  exact LinearMap.finrank_range_add_finrank_ker f

private theorem finrank_range_cosThetaMap_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A B : Submodule ℝ E) :
    finrank ℝ (LinearMap.range (A.cosThetaMap B : E →ₗ[ℝ] E)) =
      finrank ℝ (LinearMap.range (B.cosThetaMap A : E →ₗ[ℝ] E)) := by
  let T : E →ₗ[ℝ] E := (A.cosThetaMap B : E →ₗ[ℝ] E)
  have hadj : LinearMap.adjoint T = (B.cosThetaMap A : E →ₗ[ℝ] E) := by
    dsimp [T]
    rw [Submodule.cosThetaMap_def, Submodule.cosThetaMap_def,
      ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.adjoint_comp, B.starProjection_isSymmetric.adjoint_eq,
      A.starProjection_isSymmetric.adjoint_eq]
  have hle : ∀ L : E →ₗ[ℝ] E,
      finrank ℝ (LinearMap.range L) ≤ finrank ℝ (LinearMap.range L.adjoint) := fun L ↦ by
    have h1 : (LinearMap.range L)ᗮ = LinearMap.ker L.adjoint := by
      ext x
      simp only [Submodule.mem_orthogonal, LinearMap.mem_range, forall_exists_index,
        forall_apply_eq_imp_iff, LinearMap.mem_ker]
      constructor
      · intro hx
        refine ext_inner_right ℝ fun y ↦ ?_
        rw [LinearMap.adjoint_inner_left, real_inner_comm, hx y, inner_zero_left]
      · intro hx y
        rw [← LinearMap.adjoint_inner_right, hx, inner_zero_right]
    have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range L)
    have h3 := LinearMap.finrank_range_add_finrank_ker L.adjoint
    rw [h1] at h2
    omega
  have h2 := hle (LinearMap.adjoint T)
  rw [LinearMap.adjoint_adjoint] at h2
  rw [← hadj]
  exact le_antisymm (hle T) h2

private theorem fin_zero_ncard_principalCosines {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A B : Submodule ℝ E) :
    {i : Fin (min (finrank ℝ A) (finrank ℝ B)) | A.principalCosines B i = 0}.ncard =
      min (finrank ℝ A) (finrank ℝ B) -
        finrank ℝ (LinearMap.range (A.cosThetaMap B : E →ₗ[ℝ] E)) := by
  have hr_le : finrank ℝ (LinearMap.range (A.cosThetaMap B : E →ₗ[ℝ] E)) ≤
      min (finrank ℝ A) (finrank ℝ B) := by
    rw [Submodule.cosThetaMap_def, ContinuousLinearMap.toLinearMap_comp]
    refine le_min
      (Submodule.finrank_range_comp_starProjection_le (U := A) (B.starProjection : E →ₗ[ℝ] E))
      (Submodule.finrank_mono ?_)
    rintro y ⟨x, rfl⟩
    exact B.starProjection_apply_mem _
  set m := min (finrank ℝ A) (finrank ℝ B)
  set r := finrank ℝ (LinearMap.range (A.cosThetaMap B : E →ₗ[ℝ] E))
  have hset : {i : Fin m | A.principalCosines B i = 0} =
      ((Finset.univ.filter fun i : Fin m ↦ r ≤ (i : ℕ) : Finset (Fin m)) : Set (Fin m)) := by
    ext i
    simp [Submodule.principalCosines_def, LinearMap.singularValues_eq_zero_iff_le_finrank_range, r]
  rw [hset, Set.ncard_coe_finset]
  have hcard_lt : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < r).card = r := by
    let emb : Fin r ↪ Fin m :=
      ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 hr_le⟩,
        fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)⟩
    have hinj : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < r) =
        (Finset.univ : Finset (Fin r)).map emb := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [hinj, Finset.card_map, Finset.card_fin]
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ r ≤ (i : ℕ)) =
      Finset.univ \ (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < r) := by
    ext i; simp [not_lt]
  rw [hfilt]
  have hle_univ := Finset.card_sdiff_add_card_eq_card
    (Finset.filter_subset (fun i : Fin m ↦ (i : ℕ) < r) Finset.univ)
  rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at hle_univ
  omega

/-- On the canonical principal-angle index range `Fin (min (finrank ℝ U) (finrank ℝ V))`, the
multiplicity of `0` principal cosine (i.e. principal angle `π / 2`) is invariant under orthogonal
complementation. -/
theorem principalCosines_fin_zero_ncard_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U V : Submodule ℝ E) :
    {i : Fin (min (finrank ℝ U) (finrank ℝ V)) | U.principalCosines V i = 0}.ncard =
      {i : Fin (min (finrank ℝ Uᗮ) (finrank ℝ Vᗮ)) | Uᗮ.principalCosines Vᗮ i = 0}.ncard := by
  rw [fin_zero_ncard_principalCosines U V, fin_zero_ncard_principalCosines Uᗮ Vᗮ]
  have hU := Submodule.finrank_add_finrank_orthogonal U
  have hV := Submodule.finrank_add_finrank_orthogonal V
  have h1 := finrank_range_cosThetaMap_add_inf_orthogonal U V
  have h2 := finrank_range_cosThetaMap_add_inf_orthogonal V U
  have h3 := finrank_range_cosThetaMap_add_inf_orthogonal Uᗮ Vᗮ
  have hcomm := finrank_range_cosThetaMap_comm U V
  have hinf : finrank ℝ ↥(Uᗮ ⊓ Vᗮᗮ) = finrank ℝ ↥(V ⊓ Uᗮ) := by
    rw [Submodule.orthogonal_orthogonal, inf_comm]
  omega

/-- **Knyazev–Argentati symmetry** for regression tasks: for every `s ∈ (0, 1)`, the
multiplicity of `s` among `taskPrincipalCosines task₁ task₂` equals its multiplicity among
`task₁.nullSpace.principalCosines task₂.nullSpace`. -/
theorem taskPrincipalCosines_nullSpace_ncard_eq {d : ℕ} (task₁ task₂ : RegressionTask d)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    {i : ℕ | taskPrincipalCosines task₁ task₂ i = s}.ncard =
      {i : ℕ | task₁.nullSpace.principalCosines task₂.nullSpace i = s}.ncard := by
  rw [taskPrincipalCosines_def, task₁.rowSpace_eq_nullSpace_orthogonal,
    task₂.rowSpace_eq_nullSpace_orthogonal]
  exact (principalCosines_orthogonal_ncard_eq task₁.nullSpace task₂.nullSpace hs).symm

private theorem finite_principalCosines_eq_of_pos (f : ℕ →₀ ℝ) {s : ℝ} (hs : 0 < s) :
    {i : ℕ | f i = s}.Finite :=
  f.support.finite_toSet.subset fun _ hi ↦ Finsupp.mem_support_iff.mpr (hi ▸ hs.ne')

/-- For every `s ∈ (0, 1)`, `s` occurs as a task principal cosine if and only if `s` occurs as a
principal cosine of the task null spaces. -/
theorem mem_range_taskPrincipalCosines_iff_nullSpace {d : ℕ} (task₁ task₂ : RegressionTask d)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    s ∈ Set.range ⇑(taskPrincipalCosines task₁ task₂) ↔
      s ∈ Set.range ⇑(task₁.nullSpace.principalCosines task₂.nullSpace) := by
  have hfin₁ := finite_principalCosines_eq_of_pos (taskPrincipalCosines task₁ task₂) hs.1
  have hfin₂ := finite_principalCosines_eq_of_pos
    (task₁.nullSpace.principalCosines task₂.nullSpace) hs.1
  have h1 : s ∈ Set.range ⇑(taskPrincipalCosines task₁ task₂) ↔
      0 < {i : ℕ | taskPrincipalCosines task₁ task₂ i = s}.ncard := (Set.ncard_pos hfin₁).symm
  have h2 : s ∈ Set.range ⇑(task₁.nullSpace.principalCosines task₂.nullSpace) ↔
      0 < {i : ℕ | task₁.nullSpace.principalCosines task₂.nullSpace i = s}.ncard :=
    (Set.ncard_pos hfin₂).symm
  rw [h1, h2, taskPrincipalCosines_nullSpace_ncard_eq task₁ task₂ hs]

private theorem ncard_fin_arccos_eq (f : ℕ →₀ ℝ) {m : ℕ} (hm : ∀ i, m ≤ i → f i = 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    {i : Fin m | Real.arccos (f i) = θ}.ncard = {i : ℕ | f i = Real.cos θ}.ncard := by
  have hs : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hθpi : θ ≤ Real.pi := hθ.2.le.trans (by linarith [Real.pi_pos])
  have harc : ∀ c : ℝ, Real.arccos c = θ ↔ c = Real.cos θ := fun c ↦
    ⟨fun h ↦ by
      have hc1 : -1 ≤ c := by
        by_contra hc; rw [Real.arccos_eq_pi.mpr (by linarith)] at h; linarith [Real.pi_pos, hθ.2]
      have hc2 : c ≤ 1 := by
        by_contra hc; rw [Real.arccos_eq_zero.mpr (by linarith)] at h; exact hθ.1.ne h
      rw [← h, Real.cos_arccos hc1 hc2],
    fun h ↦ by rw [h, Real.arccos_cos hθ.1.le hθpi]⟩
  have hset : {i : ℕ | f i = Real.cos θ} = Fin.val '' {i : Fin m | Real.arccos (f i) = θ} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_image, harc]
    exact ⟨fun hi ↦ ⟨⟨i, by by_contra hge; linarith [hm i (not_lt.mp hge)]⟩, hi, rfl⟩,
      fun ⟨_, hj, hji⟩ ↦ hji ▸ hj⟩
  rw [hset, Set.ncard_image_of_injective _ Fin.val_injective]

/-- **Knyazev–Argentati equality of nonzero principal angles (`clm:same_angles`)**: for every
`θ ∈ (0, π / 2]`, the multiplicity of `θ` among the task principal angles equals its multiplicity
among the principal angles between `task₁.nullSpace` and `task₂.nullSpace`. -/
theorem nonzero_principalAngles_rowSpace_eq_nullSpace {d : ℕ} (task₁ task₂ : RegressionTask d)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    {i : Fin (min task₁.rank task₂.rank) | taskPrincipalAngle task₁ task₂ i = θ}.ncard =
      {i : Fin (min (finrank ℝ task₁.nullSpace) (finrank ℝ task₂.nullSpace)) |
        Real.arccos (task₁.nullSpace.principalCosines task₂.nullSpace i) = θ}.ncard := by
  have hθ0 : 0 ≤ θ := hθ.1.le
  have hθpi : θ ≤ Real.pi := hθ.2.trans (by linarith [Real.pi_pos])
  rcases eq_or_lt_of_le hθ.2 with rfl | hθlt
  · have hmin : min task₁.rank task₂.rank =
        min (finrank ℝ task₁.rowSpace) (finrank ℝ task₂.rowSpace) := by
      rw [task₁.rank_eq_finrank_rowSpace, task₂.rank_eq_finrank_rowSpace]
    let e : Fin (min task₁.rank task₂.rank) ≃
        Fin (min (finrank ℝ task₁.rowSpace) (finrank ℝ task₂.rowSpace)) := finCongr hmin
    have hset1 : {i : Fin (min task₁.rank task₂.rank) | taskPrincipalAngle task₁ task₂ i =
          Real.pi / 2} =
        e.symm '' {i : Fin (min (finrank ℝ task₁.rowSpace) (finrank ℝ task₂.rowSpace)) |
          task₁.rowSpace.principalCosines task₂.rowSpace i = 0} := by
      ext i
      simp [taskPrincipalAngle_def, taskPrincipalCosines_def, Real.arccos_eq_pi_div_two, e]
    have hset2 : {i : Fin (min (finrank ℝ task₁.nullSpace) (finrank ℝ task₂.nullSpace)) |
          Real.arccos (task₁.nullSpace.principalCosines task₂.nullSpace i) = Real.pi / 2} =
        {i : Fin (min (finrank ℝ task₁.nullSpace) (finrank ℝ task₂.nullSpace)) |
          task₁.nullSpace.principalCosines task₂.nullSpace i = 0} := by
      ext i
      simp [Real.arccos_eq_pi_div_two]
    rw [hset1, Set.ncard_image_of_injective _ e.symm.injective, hset2,
      task₁.rowSpace_eq_nullSpace_orthogonal, task₂.rowSpace_eq_nullSpace_orthogonal]
    exact (principalCosines_fin_zero_ncard_eq task₁.nullSpace task₂.nullSpace).symm
  · have hθIoo : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨hθ.1, hθlt⟩
    have hs : Real.cos θ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθlt⟩, by
        simpa using Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ0, hθpi⟩ hθ.1⟩
    have h1 := ncard_fin_arccos_eq (taskPrincipalCosines task₁ task₂)
      (fun _ hi ↦ taskPrincipalCosines_of_min_rank_le task₁ task₂ hi) hθIoo
    have h2 := ncard_fin_arccos_eq (task₁.nullSpace.principalCosines task₂.nullSpace)
      (fun _ hi ↦ by
        rcases min_le_iff.mp hi with hle | hle
        · exact Submodule.principalCosines_of_finrank_le _ _ hle
        · rw [Submodule.principalCosines_comm]
          exact Submodule.principalCosines_of_finrank_le _ _ hle) hθIoo
    simp only [taskPrincipalAngle_def]
    rw [h1, h2, taskPrincipalCosines_nullSpace_ncard_eq task₁ task₂ hs]

/-- Every realizable task solution set is the underlying set of an `AffineSubspace` with
direction `task.nullSpace`. -/
theorem exists_affineSubspace_solutionSet {d : ℕ} (task : RegressionTask d)
    (hne : task.solutionSet.Nonempty) :
    ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (A : Set (EuclideanSpace ℝ (Fin d))) = task.solutionSet ∧ A.direction = task.nullSpace := by
  rcases hne with ⟨w₀, hw₀⟩
  rw [RegressionTask.mem_solutionSet_iff] at hw₀
  refine ⟨AffineSubspace.mk' w₀ task.nullSpace, ?_, AffineSubspace.direction_mk' w₀ _⟩
  ext w
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    RegressionTask.mem_nullSpace_iff, RegressionTask.mem_solutionSet_iff, map_sub, hw₀, sub_eq_zero]

/-- Any `AffineSubspace` whose carrier equals a nonempty `task.solutionSet` has direction equal
to `task.nullSpace`. -/
theorem direction_eq_nullSpace_of_coe_eq_solutionSet {d : ℕ} (task : RegressionTask d)
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hA : (A : Set (EuclideanSpace ℝ (Fin d))) = task.solutionSet)
    (hne : task.solutionSet.Nonempty) :
    A.direction = task.nullSpace := by
  rcases hne with ⟨w₀, hw₀⟩
  have hw₀A : w₀ ∈ A := by
    change w₀ ∈ (A : Set (EuclideanSpace ℝ (Fin d)))
    rwa [hA]
  rw [RegressionTask.mem_solutionSet_iff] at hw₀
  ext z
  rw [← AffineSubspace.vadd_mem_iff_mem_direction z hw₀A]
  change z +ᵥ w₀ ∈ (A : Set (EuclideanSpace ℝ (Fin d))) ↔ z ∈ task.nullSpace
  rw [hA, vadd_eq_add, RegressionTask.mem_solutionSet_iff, RegressionTask.mem_nullSpace_iff,
    map_add, hw₀, add_eq_right]

/-- Affine invariance of nonzero principal angles (`clm:same_angles` part 3): for every
`θ ∈ (0, π / 2]`, the task principal angles match the principal angles between the direction
subspaces of the affine solution sets. -/
theorem taskPrincipalAngles_solutionSet_dir_ncard_eq {d : ℕ} (task₁ task₂ : RegressionTask d)
    (A₁ A₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hA₁ : (A₁ : Set (EuclideanSpace ℝ (Fin d))) = task₁.solutionSet)
    (hA₂ : (A₂ : Set (EuclideanSpace ℝ (Fin d))) = task₂.solutionSet)
    (hne₁ : task₁.solutionSet.Nonempty) (hne₂ : task₂.solutionSet.Nonempty)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    {i : Fin (min task₁.rank task₂.rank) | taskPrincipalAngle task₁ task₂ i = θ}.ncard =
      {i : Fin (min (finrank ℝ A₁.direction) (finrank ℝ A₂.direction)) |
        Real.arccos (A₁.direction.principalCosines A₂.direction i) = θ}.ncard := by
  have hd₁ : A₁.direction = task₁.nullSpace :=
    direction_eq_nullSpace_of_coe_eq_solutionSet task₁ A₁ hA₁ hne₁
  have hd₂ : A₂.direction = task₂.nullSpace :=
    direction_eq_nullSpace_of_coe_eq_solutionSet task₂ A₂ hA₂ hne₂
  rw [nonzero_principalAngles_rowSpace_eq_nullSpace task₁ task₂ hθ]
  have hmin : min (finrank ℝ A₁.direction) (finrank ℝ A₂.direction) =
      min (finrank ℝ task₁.nullSpace) (finrank ℝ task₂.nullSpace) := by rw [hd₁, hd₂]
  let e : Fin (min (finrank ℝ A₁.direction) (finrank ℝ A₂.direction)) ≃
      Fin (min (finrank ℝ task₁.nullSpace) (finrank ℝ task₂.nullSpace)) := finCongr hmin
  have hset : {i : Fin (min (finrank ℝ A₁.direction) (finrank ℝ A₂.direction)) |
        Real.arccos (A₁.direction.principalCosines A₂.direction i) = θ} =
      e.symm '' {i : Fin (min (finrank ℝ task₁.nullSpace) (finrank ℝ task₂.nullSpace)) |
        Real.arccos (task₁.nullSpace.principalCosines task₂.nullSpace i) = θ} := by
    ext i
    simp [hd₁, hd₂, e]
  rw [hset, Set.ncard_image_of_injective _ e.symm.injective]

end KnyazevArgentatiSymmetry

/-! ### Principal-angle formula for `‖(I - P₁) (P₂ P₁)^n‖²` (`lem:principal_form`) -/

section PrincipalAngleForm

private theorem gram_pow_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P₁ P₂ : E →L[ℝ] E} (hP₁ : P₁ * P₁ = P₁) {k : ℕ} (hk : 1 ≤ k) :
    (P₁ * P₂ * P₁) ^ k = P₁ * (P₂ * P₁) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp [mul_assoc]
  | succ k hk ih =>
    rw [pow_succ', ih, pow_succ']
    calc (P₁ * P₂ * P₁) * (P₁ * (P₂ * P₁) ^ k)
        = P₁ * P₂ * (P₁ * P₁) * (P₂ * P₁) ^ k := by simp only [mul_assoc]
      _ = P₁ * ((P₂ * P₁) * (P₂ * P₁) ^ k) := by rw [hP₁]; simp only [mul_assoc]

private theorem adj_gram_pow_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P₁ P₂ : E →L[ℝ] E} (hP₁ : P₁ * P₁ = P₁) {k : ℕ} (hk : 1 ≤ k) :
    (P₁ * P₂) * (P₁ * P₂ * P₁) ^ k * (P₂ * P₁) = (P₁ * P₂ * P₁) ^ (k + 2) := by
  rw [gram_pow_eq hP₁ hk, gram_pow_eq hP₁ (by omega : 1 ≤ k + 2)]
  calc (P₁ * P₂) * (P₁ * (P₂ * P₁) ^ k) * (P₂ * P₁)
      = P₁ * ((P₂ * P₁) * (P₂ * P₁) ^ k * (P₂ * P₁)) := by simp only [mul_assoc]
    _ = P₁ * (P₂ * P₁) ^ (k + 2) := by rw [← pow_succ', ← pow_succ]

private theorem adjoint_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f g : E →L[ℝ] E) : (f * g).adjoint = g.adjoint * f.adjoint := by
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]

private theorem adjoint_comp_sub_mul_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {P₁ P₂ : E →L[ℝ] E}
    (hP₁ : P₁ * P₁ = P₁) (hP₂ : P₂ * P₂ = P₂)
    (hP₁_adj : P₁.adjoint = P₁) (hP₂_adj : P₂.adjoint = P₂) {n : ℕ} (hn : 1 ≤ n) :
    ((1 - P₁) * (P₂ * P₁) ^ n).adjoint * ((1 - P₁) * (P₂ * P₁) ^ n) =
      (P₁ * P₂ * P₁) ^ (2 * n - 1) - (P₁ * P₂ * P₁) ^ (2 * n) := by
  have h1_adj : (1 - P₁).adjoint = 1 - P₁ := by
    change (ContinuousLinearMap.id ℝ E - P₁).adjoint = ContinuousLinearMap.id ℝ E - P₁
    rw [map_sub, ContinuousLinearMap.adjoint_id, hP₁_adj]
  have hidem1 : (1 - P₁) * (1 - P₁) = 1 - P₁ := by
    calc (1 - P₁) * (1 - P₁)
        = (1 - P₁) * 1 - (1 - P₁) * P₁ := by rw [mul_sub]
      _ = 1 - P₁ - (P₁ - P₁ * P₁) := by rw [mul_one, sub_mul, one_mul]
      _ = 1 - P₁ := by rw [hP₁, sub_self, sub_zero]
  have hMadj : (P₂ * P₁).adjoint = P₁ * P₂ := by rw [adjoint_mul_eq, hP₁_adj, hP₂_adj]
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show 2 * 1 - 1 = 1 by decide, pow_one, pow_one, show 2 * 1 = 2 by decide,
      adjoint_mul_eq, h1_adj, hMadj]
    calc ((P₁ * P₂) * (1 - P₁)) * ((1 - P₁) * (P₂ * P₁))
        = (P₁ * P₂) * ((1 - P₁) * (1 - P₁)) * (P₂ * P₁) := by simp only [mul_assoc]
      _ = (P₁ * P₂) * (1 - P₁) * (P₂ * P₁) := by rw [hidem1]
      _ = P₁ * (P₂ * (P₂ * P₁)) - P₁ * (P₂ * (P₁ * (P₂ * P₁))) := by
          simp only [mul_sub, sub_mul, mul_one, mul_assoc]
      _ = (P₁ * P₂ * P₁) - (P₁ * P₂ * P₁) ^ 2 := by
          have hA : P₁ * (P₂ * (P₂ * P₁)) = P₁ * P₂ * P₁ := by
            rw [← mul_assoc P₂ P₂ P₁, hP₂, ← mul_assoc]
          have hB : (P₁ * P₂ * P₁) ^ 2 = P₁ * (P₂ * (P₁ * (P₂ * P₁))) := by
            rw [sq]
            simp only [mul_assoc]
            rw [← mul_assoc P₁ P₁ (P₂ * P₁), hP₁]
          rw [hA, hB]
  | succ k hk ih =>
    have hT : (1 - P₁) * (P₂ * P₁) ^ (k + 1) = ((1 - P₁) * (P₂ * P₁) ^ k) * (P₂ * P₁) := by
      rw [pow_succ, mul_assoc]
    rw [hT, adjoint_mul_eq, hMadj]
    calc ((P₁ * P₂) * ((1 - P₁) * (P₂ * P₁) ^ k).adjoint) *
          (((1 - P₁) * (P₂ * P₁) ^ k) * (P₂ * P₁))
        = (P₁ * P₂) * (((1 - P₁) * (P₂ * P₁) ^ k).adjoint *
            ((1 - P₁) * (P₂ * P₁) ^ k)) * (P₂ * P₁) := by simp only [mul_assoc]
      _ = (P₁ * P₂) * ((P₁ * P₂ * P₁) ^ (2 * k - 1) - (P₁ * P₂ * P₁) ^ (2 * k)) *
            (P₂ * P₁) := by rw [ih]
      _ = (P₁ * P₂) * (P₁ * P₂ * P₁) ^ (2 * k - 1) * (P₂ * P₁) -
            (P₁ * P₂) * (P₁ * P₂ * P₁) ^ (2 * k) * (P₂ * P₁) := by
          simp only [mul_sub, sub_mul]
      _ = (P₁ * P₂ * P₁) ^ (2 * k - 1 + 2) - (P₁ * P₂ * P₁) ^ (2 * k + 2) := by
          rw [adj_gram_pow_comp hP₁ (by omega), adj_gram_pow_comp hP₁ (by omega)]
      _ = (P₁ * P₂ * P₁) ^ (2 * (k + 1) - 1) - (P₁ * P₂ * P₁) ^ (2 * (k + 1)) := by
          rw [show 2 * k - 1 + 2 = 2 * (k + 1) - 1 by omega,
            show 2 * k + 2 = 2 * (k + 1) by omega]

private theorem adjoint_comp_mul_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {P₁ P₂ : E →L[ℝ] E} (hP₁ : P₁ * P₁ = P₁) (hP₂ : P₂ * P₂ = P₂)
    (hP₁_adj : P₁.adjoint = P₁) (hP₂_adj : P₂.adjoint = P₂) {n : ℕ} (hn : 1 ≤ n) :
    ((P₂ * P₁) ^ n).adjoint * ((P₂ * P₁) ^ n) = (P₁ * P₂ * P₁) ^ (2 * n - 1) := by
  have hMadj : (P₂ * P₁).adjoint = P₁ * P₂ := by rw [adjoint_mul_eq, hP₁_adj, hP₂_adj]
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show 2 * 1 - 1 = 1 by decide, pow_one, pow_one, hMadj, mul_assoc,
      ← mul_assoc P₂ P₂ P₁, hP₂, ← mul_assoc]
  | succ k hk ih =>
    rw [pow_succ, adjoint_mul_eq, hMadj]
    calc ((P₁ * P₂) * ((P₂ * P₁) ^ k).adjoint) * (((P₂ * P₁) ^ k) * (P₂ * P₁))
        = (P₁ * P₂) * (((P₂ * P₁) ^ k).adjoint * (P₂ * P₁) ^ k) * (P₂ * P₁) := by
          simp only [mul_assoc]
      _ = (P₁ * P₂) * (P₁ * P₂ * P₁) ^ (2 * k - 1) * (P₂ * P₁) := by rw [ih]
      _ = (P₁ * P₂ * P₁) ^ (2 * (k + 1) - 1) := by
          rw [adj_gram_pow_comp hP₁ (by omega), show 2 * k - 1 + 2 = 2 * (k + 1) - 1 by omega]

private theorem cosThetaMap_adjoint_comp_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K₁ K₂ : Submodule ℝ E) :
    (K₁.cosThetaMap K₂).adjoint ∘L K₁.cosThetaMap K₂ =
      K₁.starProjection * K₂.starProjection * K₁.starProjection := by
  rw [Submodule.cosThetaMap_def, ContinuousLinearMap.adjoint_comp, adjoint_starProjection,
    adjoint_starProjection, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc K₂.starProjection K₂.starProjection,
    starProjection_comp_starProjection K₂]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

private theorem pow_gram_rightSingularBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (i : Fin (finrank ℝ E)) (m : ℕ) :
    ((A.adjoint ∘L A) ^ m) ((A : E →ₗ[ℝ] E).rightSingularBasis i) =
      (((A : E →ₗ[ℝ] E).singularValues i ^ 2) ^ m) •
        ((A : E →ₗ[ℝ] E).rightSingularBasis i) := by
  have h1 : (A.adjoint ∘L A) ((A : E →ₗ[ℝ] E).rightSingularBasis i) =
      ((A : E →ₗ[ℝ] E).singularValues i ^ 2) • (A : E →ₗ[ℝ] E).rightSingularBasis i := by
    have hlin := LinearMap.adjoint_comp_self_rightSingularBasis (A : E →ₗ[ℝ] E) i
    simp only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.adjoint_toLinearMap] at hlin
    exact hlin
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ _ m, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      h1, map_smul, ih, smul_smul, pow_succ _ m]
    congr 1; ring

private theorem norm_sq_apply_eq_sum_of_adjoint_comp_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →L[ℝ] E}
    (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) {f : ℕ → ℝ}
    (hbasis : ∀ i : Fin (finrank ℝ E), (T.adjoint ∘L T) (b i) = f i • b i) (x : E) :
    ‖T x‖ ^ 2 = ∑ i : Fin (finrank ℝ E), f i * ⟪b i, x⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.comp_apply]
  have hexp : (T.adjoint ∘L T) x = ∑ i : Fin (finrank ℝ E), (⟪b i, x⟫_ℝ * f i) • b i := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hbasis i, smul_smul]
  rw [hexp, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm x (b i)]
  ring

private theorem opNorm_sq_le_of_sum_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) {f : ℕ → ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hnorm : ∀ x : E, ‖T x‖ ^ 2 = ∑ i : Fin (finrank ℝ E), f i * ⟪b i, x⟫_ℝ ^ 2)
    (hle : ∀ i : Fin (finrank ℝ E), f i ≤ M) :
    ‖T‖ ^ 2 ≤ M := by
  have hT_le : ‖T‖ ≤ Real.sqrt M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖T x‖ ^ 2 ≤ M * ‖x‖ ^ 2 := by
      rw [hnorm x]
      calc ∑ i : Fin (finrank ℝ E), f i * ⟪b i, x⟫_ℝ ^ 2
          ≤ ∑ i : Fin (finrank ℝ E), M * ⟪b i, x⟫_ℝ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)
        _ = M * ∑ i : Fin (finrank ℝ E), ⟪b i, x⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = M * ‖x‖ ^ 2 := by
            congr 1
            have hp := b.sum_inner_mul_inner x x
            simp only [real_inner_comm x, ← sq, real_inner_self_eq_norm_sq] at hp
            rw [← hp]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
    have hsq' : ‖T x‖ ^ 2 ≤ (Real.sqrt M * ‖x‖) ^ 2 := by rwa [mul_pow, Real.sq_sqrt hM]
    exact (abs_le_of_sq_le_sq' hsq' (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).2
  calc ‖T‖ ^ 2 ≤ Real.sqrt M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hT_le 2
    _ = M := Real.sq_sqrt hM

/-- **Principal-angle formula (`lem:principal_form`)** for orthogonal projections onto subspaces
`K₁, K₂ ≤ E` and `1 ≤ n`: `‖(I - P₁) (P₂ P₁)^n‖²` equals the maximum of
`(cos² θ_i)^{2n - 1} (1 - cos² θ_i)`. -/
theorem norm_id_sub_starProjection_comp_pow_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K₁ K₂ : Submodule ℝ E)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖(ContinuousLinearMap.id ℝ E - K₁.starProjection) ∘L
        (K₂.starProjection ∘L K₁.starProjection) ^ n‖ ^ 2 =
      sSup (Set.range fun i : ℕ ↦
        (K₁.principalCosines K₂ i ^ 2) ^ (2 * n - 1) * (1 - K₁.principalCosines K₂ i ^ 2)) := by
  let T := (ContinuousLinearMap.id ℝ E - K₁.starProjection) ∘L
    (K₂.starProjection ∘L K₁.starProjection) ^ n
  let A := K₁.cosThetaMap K₂
  let b := (A : E →ₗ[ℝ] E).rightSingularBasis
  let g : ℕ → ℝ := fun i ↦
    (K₁.principalCosines K₂ i ^ 2) ^ (2 * n - 1) * (1 - K₁.principalCosines K₂ i ^ 2)
  have hP₁ : K₁.starProjection * K₁.starProjection = K₁.starProjection :=
    K₁.isIdempotentElem_starProjection.eq
  have hP₂ : K₂.starProjection * K₂.starProjection = K₂.starProjection :=
    K₂.isIdempotentElem_starProjection.eq
  have hTT : T.adjoint ∘L T =
      (A.adjoint ∘L A) ^ (2 * n - 1) - (A.adjoint ∘L A) ^ (2 * n) := by
    rw [← ContinuousLinearMap.mul_def]
    have hsub := adjoint_comp_sub_mul_pow hP₁ hP₂
      (adjoint_starProjection K₁) (adjoint_starProjection K₂) hn
    rwa [cosThetaMap_adjoint_comp_self K₁ K₂]
  have hTT_basis : ∀ i : Fin (finrank ℝ E), (T.adjoint ∘L T) (b i) = g i • b i := fun i ↦ by
    rw [hTT, sub_apply, pow_gram_rightSingularBasis A i (2 * n - 1),
      pow_gram_rightSingularBasis A i (2 * n), ← sub_smul]
    congr 1
    dsimp [g, A]
    rw [Submodule.principalCosines_def]
    have h2n : ((K₁.cosThetaMap K₂ : E →ₗ[ℝ] E).singularValues i ^ 2) ^ (2 * n) =
        ((K₁.cosThetaMap K₂ : E →ₗ[ℝ] E).singularValues i ^ 2) ^ (2 * n - 1) *
          ((K₁.cosThetaMap K₂ : E →ₗ[ℝ] E).singularValues i ^ 2) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ 2 * n)
      rw [hk, Nat.add_sub_cancel, pow_succ]
    rw [h2n]
    ring
  have hnorm_vec := norm_sq_apply_eq_sum_of_adjoint_comp_self b hTT_basis
  have hg_nn : ∀ i : ℕ, 0 ≤ g i := fun i ↦
    mul_nonneg (pow_nonneg (sq_nonneg _) _)
      (sub_nonneg.mpr (pow_le_one₀ (K₁.principalCosines_nonneg K₂ i)
        (K₁.principalCosines_le_one K₂ i)))
  have hg_bdd : BddAbove (Set.range g) := ⟨1, by
    rintro _ ⟨i, rfl⟩
    have hsq1 : K₁.principalCosines K₂ i ^ 2 ≤ 1 :=
      pow_le_one₀ (K₁.principalCosines_nonneg K₂ i) (K₁.principalCosines_le_one K₂ i)
    have hp1 : (K₁.principalCosines K₂ i ^ 2) ^ (2 * n - 1) ≤ 1 :=
      pow_le_one₀ (sq_nonneg _) hsq1
    nlinarith [pow_nonneg (sq_nonneg (K₁.principalCosines K₂ i)) (2 * n - 1)]⟩
  have hS_nn : 0 ≤ sSup (Set.range g) := le_trans (hg_nn 0) (le_csSup hg_bdd ⟨0, rfl⟩)
  refine le_antisymm (opNorm_sq_le_of_sum_le b hS_nn hnorm_vec fun i ↦ le_csSup hg_bdd ⟨i, rfl⟩) ?_
  refine csSup_le ⟨g 0, 0, rfl⟩ ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi : i < finrank ℝ E
  · let j : Fin (finrank ℝ E) := ⟨i, hi⟩
    have hnorm_bj : ‖T (b j)‖ ^ 2 = g i := by
      rw [hnorm_vec (b j)]
      have hinner : ∀ k : Fin (finrank ℝ E), ⟪b k, b j⟫_ℝ = if k = j then 1 else 0 :=
        fun k ↦ orthonormal_iff_ite.mp b.orthonormal k j
      simp [hinner, j]
    have hle := T.le_opNorm (b j)
    rw [b.norm_eq_one j, mul_one] at hle
    calc g i = ‖T (b j)‖ ^ 2 := hnorm_bj.symm
      _ ≤ ‖T‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  · have hzero : K₁.principalCosines K₂ i = 0 := Submodule.principalCosines_of_finrank_le K₁ K₂
      ((Submodule.finrank_le K₁).trans (not_lt.mp hi))
    have hne : 2 * n - 1 ≠ 0 := by omega
    have hg0 : g i = 0 := by simp [g, hzero, zero_pow hne]
    change g i ≤ ‖T‖ ^ 2
    rw [hg0]
    exact sq_nonneg _

/-- **Principal-angle formula (`lem:principal_form`)** in terms of regression task null
projections and `taskPrincipalCosines`. -/
theorem norm_id_sub_nullProj_comp_pow_sq {d : ℕ} (task₁ task₂ : RegressionTask d)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task₁.nullProj) ∘L
        (task₂.nullProj ∘L task₁.nullProj) ^ n‖ ^ 2 =
      sSup (Set.range fun i : ℕ ↦
        (taskPrincipalCosines task₁ task₂ i ^ 2) ^ (2 * n - 1) *
          (1 - taskPrincipalCosines task₁ task₂ i ^ 2)) := by
  rw [task₁.nullProj_eq_starProjection, task₂.nullProj_eq_starProjection,
    norm_id_sub_starProjection_comp_pow_sq task₁.nullSpace task₂.nullSpace hn]
  congr 1
  have hf0 : ((0 : ℝ) ^ 2) ^ (2 * n - 1) * (1 - (0 : ℝ) ^ 2) = 0 := by
    simp [zero_pow (by omega : 2 * n - 1 ≠ 0)]
  have hf1 : ((1 : ℝ) ^ 2) ^ (2 * n - 1) * (1 - (1 : ℝ) ^ 2) = 0 := by simp
  have hzero_null : task₁.nullSpace.principalCosines task₂.nullSpace d = 0 :=
    Submodule.principalCosines_of_finrank_le _ _
      (by simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le task₁.nullSpace)
  have hzero_task : taskPrincipalCosines task₁ task₂ d = 0 :=
    taskPrincipalCosines_of_min_rank_le task₁ task₂ (min_le_of_left_le task₁.rank_le_dim)
  ext r
  constructor
  · rintro ⟨i, rfl⟩
    rcases eq_or_lt_of_le
        (Submodule.principalCosines_nonneg task₁.nullSpace task₂.nullSpace i) with h0 | hpos
    · exact ⟨d, by dsimp only; rw [← h0, hf0, hzero_task, hf0]⟩
    · rcases eq_or_lt_of_le
          (Submodule.principalCosines_le_one task₁.nullSpace task₂.nullSpace i) with h1 | hlt
      · exact ⟨d, by dsimp only; rw [h1, hf1, hzero_task, hf0]⟩
      · obtain ⟨j, hj⟩ :=
          (mem_range_taskPrincipalCosines_iff_nullSpace task₁ task₂ ⟨hpos, hlt⟩).mpr ⟨i, rfl⟩
        exact ⟨j, by dsimp only; rw [hj]⟩
  · rintro ⟨i, rfl⟩
    rcases eq_or_lt_of_le (taskPrincipalCosines_nonneg task₁ task₂ i) with h0 | hpos
    · exact ⟨d, by dsimp only; rw [← h0, hf0, hzero_null, hf0]⟩
    · rcases eq_or_lt_of_le (taskPrincipalCosines_le_one task₁ task₂ i) with h1 | hlt
      · exact ⟨d, by dsimp only; rw [h1, hf1, hzero_null, hf0]⟩
      · obtain ⟨j, hj⟩ :=
          (mem_range_taskPrincipalCosines_iff_nullSpace task₁ task₂ ⟨hpos, hlt⟩).mp ⟨i, rfl⟩
        exact ⟨j, by dsimp only; rw [hj]⟩

end PrincipalAngleForm

/-! ### Finite-dimensional Friedrichs angle and Kayalar–Weinert identity -/

section FriedrichsAndKayalarWeinert

private theorem starProjection_eq_inf_add_inf_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M K : Submodule ℝ E} (hMK : M ≤ K) :
    K.starProjection = M.starProjection + (K ⊓ Mᗮ).starProjection := by
  ext x
  let p := M.starProjection x + (K ⊓ Mᗮ).starProjection x
  have hp_mem : p ∈ K :=
    K.add_mem (hMK (M.starProjection_apply_mem x)) ((K ⊓ Mᗮ).starProjection_apply_mem x).1
  have hxp_orth : x - p ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hyK
    have hyM : M.starProjection y ∈ M := M.starProjection_apply_mem y
    have hyU : y - M.starProjection y ∈ K ⊓ Mᗮ :=
      ⟨K.sub_mem hyK (hMK hyM), M.sub_starProjection_mem_orthogonal y⟩
    have h1 := (Submodule.mem_orthogonal M _).mp (M.sub_starProjection_mem_orthogonal x) _ hyM
    have h2 := (Submodule.mem_orthogonal M _).mp ((K ⊓ Mᗮ).starProjection_apply_mem x).2 _ hyM
    have h3 := (Submodule.mem_orthogonal (K ⊓ Mᗮ) _).mp
      ((K ⊓ Mᗮ).sub_starProjection_mem_orthogonal x) _ hyU
    have h4 : ⟪y - M.starProjection y, M.starProjection x⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal M _).mp hyU.2 _ (M.starProjection_apply_mem x)
    have hs1 : x - p = (x - M.starProjection x) - (K ⊓ Mᗮ).starProjection x := by dsimp [p]; abel
    have hs2 : x - p = (x - (K ⊓ Mᗮ).starProjection x) - M.starProjection x := by dsimp [p]; abel
    rw [show y = M.starProjection y + (y - M.starProjection y) from (add_sub_cancel _ _).symm,
      inner_add_left,
      show ⟪M.starProjection y, x - p⟫_ℝ = 0 by rw [hs1, inner_sub_right, h1, h2, sub_zero],
      show ⟪y - M.starProjection y, x - p⟫_ℝ = 0 by rw [hs2, inner_sub_right, h3, h4, sub_zero],
      add_zero]
  have hproj_sum := congrArg K.starProjection (sub_add_cancel x p)
  rw [map_add, (K.starProjection_apply_eq_zero_iff).mpr hxp_orth,
    K.starProjection_eq_self_iff.mpr hp_mem, zero_add] at hproj_sum
  exact hproj_sum.symm

private theorem isOrtho_inf_compl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M K : Submodule ℝ E) :
    M ⟂ (K ⊓ Mᗮ) :=
  (Submodule.isOrtho_iff_le.mpr inf_le_right).symm

private theorem comp_starProjection_eq_inf_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K₁ K₂ : Submodule ℝ E) :
    K₂.starProjection * K₁.starProjection =
      (K₁ ⊓ K₂).starProjection +
        (K₂ ⊓ (K₁ ⊓ K₂)ᗮ).starProjection * (K₁ ⊓ (K₁ ⊓ K₂)ᗮ).starProjection := by
  let M := K₁ ⊓ K₂
  have h1 : M.starProjection * (K₁ ⊓ Mᗮ).starProjection = 0 :=
    (isOrtho_inf_compl M K₁).starProjection_comp_starProjection
  have h2 : (K₂ ⊓ Mᗮ).starProjection * M.starProjection = 0 :=
    (isOrtho_inf_compl M K₂).symm.starProjection_comp_starProjection
  have hM : M.starProjection * M.starProjection = M.starProjection :=
    M.isIdempotentElem_starProjection.eq
  rw [starProjection_eq_inf_add_inf_orthogonal (inf_le_left : M ≤ K₁),
    starProjection_eq_inf_add_inf_orthogonal (inf_le_right : M ≤ K₂),
    mul_add, add_mul, add_mul, hM, h1, h2, add_zero, zero_add]

private theorem comp_starProjection_pow_sub_inf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K₁ K₂ : Submodule ℝ E)
    {n : ℕ} (hn : 1 ≤ n) :
    (K₂.starProjection ∘L K₁.starProjection) ^ n - (K₁ ⊓ K₂).starProjection =
      ((K₂ ⊓ (K₁ ⊓ K₂)ᗮ).starProjection ∘L (K₁ ⊓ (K₁ ⊓ K₂)ᗮ).starProjection) ^ n := by
  let M := K₁ ⊓ K₂
  let B := (K₂ ⊓ Mᗮ).starProjection * (K₁ ⊓ Mᗮ).starProjection
  have hMB : M.starProjection * B = 0 := by
    have h0 : M.starProjection * (K₂ ⊓ Mᗮ).starProjection = 0 :=
      (isOrtho_inf_compl M K₂).starProjection_comp_starProjection
    rw [← mul_assoc, h0, zero_mul]
  have hBM : B * M.starProjection = 0 := by
    have h0 : (K₁ ⊓ Mᗮ).starProjection * M.starProjection = 0 :=
      (isOrtho_inf_compl M K₁).symm.starProjection_comp_starProjection
    rw [mul_assoc, h0, mul_zero]
  have hM : M.starProjection * M.starProjection = M.starProjection :=
    M.isIdempotentElem_starProjection.eq
  have hpow : (K₂.starProjection * K₁.starProjection) ^ n = M.starProjection + B ^ n ∧
      M.starProjection * B ^ n = 0 ∧ B ^ n * M.starProjection = 0 := by
    induction n, hn using Nat.le_induction with
    | base => simpa [pow_one] using ⟨comp_starProjection_eq_inf_add K₁ K₂, hMB, hBM⟩
    | succ k hk ih =>
      rcases ih with ⟨ih1, ih2, ih3⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [pow_succ', ih1, comp_starProjection_eq_inf_add K₁ K₂, add_mul, mul_add, mul_add,
          hM, ih2, hBM, add_zero, zero_add, ← pow_succ']
      · rw [pow_succ, ← mul_assoc, ih2, zero_mul]
      · rw [pow_succ', mul_assoc, ih3, mul_zero]
  simp only [← ContinuousLinearMap.mul_def]
  rw [hpow.1, add_sub_cancel_left]

private theorem cosThetaMap_gram_eq_inf_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K₁ K₂ : Submodule ℝ E) :
    (K₁.cosThetaMap K₂).adjoint ∘L K₁.cosThetaMap K₂ =
      (K₁ ⊓ K₂).starProjection +
        ((K₁ ⊓ (K₁ ⊓ K₂)ᗮ).cosThetaMap (K₂ ⊓ (K₁ ⊓ K₂)ᗮ)).adjoint ∘L
          (K₁ ⊓ (K₁ ⊓ K₂)ᗮ).cosThetaMap (K₂ ⊓ (K₁ ⊓ K₂)ᗮ) := by
  set M := K₁ ⊓ K₂
  set U₁ := K₁ ⊓ Mᗮ
  set U₂ := K₂ ⊓ Mᗮ
  rw [cosThetaMap_adjoint_comp_self K₁ K₂, cosThetaMap_adjoint_comp_self U₁ U₂,
    starProjection_eq_inf_add_inf_orthogonal (inf_le_left : M ≤ K₁),
    starProjection_eq_inf_add_inf_orthogonal (inf_le_right : M ≤ K₂)]
  have h1 : M.starProjection * U₂.starProjection = 0 :=
    (isOrtho_inf_compl M K₂).starProjection_comp_starProjection
  have h2 : U₂.starProjection * M.starProjection = 0 :=
    (isOrtho_inf_compl M K₂).symm.starProjection_comp_starProjection
  have h3 : M.starProjection * U₁.starProjection = 0 :=
    (isOrtho_inf_compl M K₁).starProjection_comp_starProjection
  have h4 : U₁.starProjection * M.starProjection = 0 :=
    (isOrtho_inf_compl M K₁).symm.starProjection_comp_starProjection
  have hM : M.starProjection * M.starProjection = M.starProjection :=
    M.isIdempotentElem_starProjection.eq
  have hL : (M.starProjection + U₁.starProjection) * (M.starProjection + U₂.starProjection) =
      M.starProjection + U₁.starProjection * U₂.starProjection := by
    rw [add_mul, mul_add, mul_add, hM, h1, h4, add_zero, zero_add]
  rw [hL, add_mul, mul_add, mul_add, hM, h3, add_zero, mul_assoc U₁.starProjection, h2,
    mul_zero, zero_add]

private theorem principalCosines_inf_compl_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K₁ K₂ : Submodule ℝ E) (i : ℕ) :
    (K₁ ⊓ (K₁ ⊓ K₂)ᗮ).principalCosines (K₂ ⊓ (K₁ ⊓ K₂)ᗮ) i < 1 := by
  let M := K₁ ⊓ K₂
  let U₁ := K₁ ⊓ Mᗮ
  let U₂ := K₂ ⊓ Mᗮ
  refine lt_of_le_of_ne (U₁.principalCosines_le_one U₂ i) fun h1 ↦ ?_
  have h0_val : U₁.principalCosines U₂ 0 = 1 :=
    le_antisymm (U₁.principalCosines_le_one U₂ 0)
      (h1 ▸ U₁.principalCosines_antitone U₂ (Nat.zero_le i))
  have hmin_pos : 0 < min (finrank ℝ U₁) (finrank ℝ U₂) := by
    by_contra hle
    rcases (by omega : finrank ℝ U₁ = 0 ∨ finrank ℝ U₂ = 0) with hU₁ | hU₂
    · have h0 := Submodule.principalCosines_of_finrank_le U₁ U₂ hU₁.le
      linarith [h0_val]
    · have h0 := Submodule.principalCosines_of_finrank_le U₂ U₁ hU₂.le
      rw [Submodule.principalCosines_comm] at h0
      linarith [h0_val]
  obtain ⟨u, v, hu, hv, huo, hvo, hprop⟩ := exists_principalVectors_eq_sSup U₁ U₂
  have hinner : |⟪u ⟨0, hmin_pos⟩, v ⟨0, hmin_pos⟩⟫_ℝ| = 1 := by
    simpa [h0_val] using (hprop ⟨0, hmin_pos⟩).1
  let u₀ := u ⟨0, hmin_pos⟩
  let v₀ := v ⟨0, hmin_pos⟩
  have hu₀ : ‖u₀‖ = 1 := huo.1 ⟨0, hmin_pos⟩
  have hv₀ : ‖v₀‖ = 1 := hvo.1 ⟨0, hmin_pos⟩
  have hu₀_mem : u₀ ∈ U₁ := hu ⟨0, hmin_pos⟩
  have hv₀_mem : v₀ ∈ U₂ := hv ⟨0, hmin_pos⟩
  have hdisj : U₁ ⊓ U₂ = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx₁, hx₂⟩
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal M _).mp hx₁.2 x ⟨hx₁.1, hx₂.1⟩)
  rcases abs_eq zero_le_one |>.mp hinner with hpos | hneg
  · have hsq : ‖u₀ - v₀‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu₀, hv₀, hpos]; ring
    have heq : u₀ = v₀ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hmem : u₀ ∈ U₁ ⊓ U₂ := ⟨hu₀_mem, heq ▸ hv₀_mem⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    rw [hmem, norm_zero] at hu₀
    norm_num at hu₀
  · have hsq : ‖u₀ + v₀‖ ^ 2 = 0 := by rw [norm_add_sq_real, hu₀, hv₀, hneg]; ring
    have heq : u₀ = -v₀ := eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hmem : u₀ ∈ U₁ ⊓ U₂ := ⟨hu₀_mem, heq ▸ U₂.neg_mem hv₀_mem⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    rw [hmem, norm_zero] at hu₀
    norm_num at hu₀

private theorem principalCosines_ncard_eq_inf_compl {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K₁ K₂ : Submodule ℝ E)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    {i : ℕ | K₁.principalCosines K₂ i = s}.ncard =
      {i : ℕ | (K₁ ⊓ (K₁ ⊓ K₂)ᗮ).principalCosines (K₂ ⊓ (K₁ ⊓ K₂)ᗮ) i = s}.ncard := by
  let M := K₁ ⊓ K₂
  let U₁ := K₁ ⊓ Mᗮ
  let U₂ := K₂ ⊓ Mᗮ
  have hs0 : s ^ 2 ≠ 0 := (pow_pos hs.1 2).ne'
  have hs1 : s ^ 2 ≠ 1 := by nlinarith [hs.1, hs.2]
  have heig :
      Module.End.eigenspace
          (LinearMap.adjoint (K₁.cosThetaMap K₂ : E →ₗ[ℝ] E) ∘ₗ (K₁.cosThetaMap K₂ : E →ₗ[ℝ] E))
          (s ^ 2) =
        Module.End.eigenspace
          (LinearMap.adjoint (U₁.cosThetaMap U₂ : E →ₗ[ℝ] E) ∘ₗ (U₁.cosThetaMap U₂ : E →ₗ[ℝ] E))
          (s ^ 2) := by
    ext x
    simp only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.adjoint_toLinearMap,
      ← ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.coe_coe,
      cosThetaMap_gram_eq_inf_add K₁ K₂, add_apply]
    constructor
    · intro h
      have hM : M.starProjection x = 0 := by
        refine smul_right_injective E (sub_ne_zero.mpr hs1) ?_
        have hU_mem : ((U₁.cosThetaMap U₂).adjoint ∘L U₁.cosThetaMap U₂) x ∈ Mᗮ := by
          rw [cosThetaMap_adjoint_comp_self U₁ U₂, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          exact (U₁.starProjection_apply_mem _).2
        have hMU : M.starProjection (((U₁.cosThetaMap U₂).adjoint ∘L U₁.cosThetaMap U₂) x) = 0 :=
          (M.starProjection_apply_eq_zero_iff).mpr hU_mem
        have h1 : M.starProjection (M.starProjection x +
            ((U₁.cosThetaMap U₂).adjoint ∘L U₁.cosThetaMap U₂) x) =
            M.starProjection (s ^ 2 • x) := congrArg M.starProjection h
        rw [map_add, M.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem x), hMU,
          add_zero, map_smul] at h1
        dsimp only
        rw [sub_smul, one_smul, ← h1, sub_self, smul_zero]
      rwa [hM, zero_add] at h
    · intro h
      have hU_mem : x ∈ U₁ := by
        rw [← inv_smul_smul₀ hs0 x, ← h, cosThetaMap_adjoint_comp_self U₁ U₂,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        exact U₁.smul_mem _ (U₁.starProjection_apply_mem _)
      have hM : M.starProjection x = 0 := (M.starProjection_apply_eq_zero_iff).mpr hU_mem.2
      rw [hM, zero_add, h]
  rw [Submodule.principalCosines_def, Submodule.principalCosines_def,
    LinearMap.ncard_ofPred_singularValues_eq _ hs.1,
    LinearMap.ncard_ofPred_singularValues_eq _ hs.1]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact congrArg (fun N : Submodule ℝ E ↦ finrank ℝ N) heig

private theorem friedrichsDualCosine_eq_principalCosines_inf_compl_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K₁ K₂ : Submodule ℝ E) :
    K₁ᗮ.friedrichsDualCosine K₂ᗮ =
      (K₁ ⊓ (K₁ ⊓ K₂)ᗮ).principalCosines (K₂ ⊓ (K₁ ⊓ K₂)ᗮ) 0 := by
  let M := K₁ ⊓ K₂
  let U₁ := K₁ ⊓ Mᗮ
  let U₂ := K₂ ⊓ Mᗮ
  have hcos_op : U₁.principalCosines U₂ 0 = ‖U₁.cosThetaMap U₂‖ := by
    rw [Submodule.principalCosines_def,
      ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
      ContinuousLinearMap.singularValue_zero, coe_nnNorm]
  have hset_eq : {r : ℝ | ∃ u₁ ∈ K₁ᗮᗮ ⊓ (K₁ᗮᗮ ⊓ K₂ᗮᗮ)ᗮ, ∃ u₂ ∈ K₂ᗮᗮ ⊓ (K₁ᗮᗮ ⊓ K₂ᗮᗮ)ᗮ,
        ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ r = |⟪u₁, u₂⟫_ℝ|} =
      {r : ℝ | ∃ u₁ ∈ U₁, ∃ u₂ ∈ U₂, ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ r = |⟪u₁, u₂⟫_ℝ|} := by
    simp only [Submodule.orthogonal_orthogonal]
    rfl
  rw [Submodule.friedrichsDualCosine_def, hset_eq]
  have hne : {r : ℝ | ∃ u₁ ∈ U₁, ∃ u₂ ∈ U₂, ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ r = |⟪u₁, u₂⟫_ℝ|}.Nonempty :=
    ⟨0, 0, zero_mem _, 0, zero_mem _, by simp, by simp, by simp⟩
  have hle_c0 : ∀ r ∈ {r : ℝ | ∃ u₁ ∈ U₁, ∃ u₂ ∈ U₂, ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ r = |⟪u₁, u₂⟫_ℝ|},
      r ≤ U₁.principalCosines U₂ 0 := by
    rintro _ ⟨u₁, hu₁, u₂, hu₂, hn₁, hn₂, rfl⟩
    have h1 : ⟪u₁, u₂⟫_ℝ = ⟪(U₁.cosThetaMap U₂) u₁, u₂⟫_ℝ := by
      rw [Submodule.cosThetaMap_apply, U₁.starProjection_eq_self_iff.mpr hu₁,
        U₂.inner_starProjection_left_eq_right u₁ u₂, U₂.starProjection_eq_self_iff.mpr hu₂]
    rw [h1, hcos_op]
    have h_op : ‖(U₁.cosThetaMap U₂) u₁‖ ≤ ‖U₁.cosThetaMap U₂‖ :=
      ((U₁.cosThetaMap U₂).le_opNorm u₁).trans (mul_le_of_le_one_right (norm_nonneg _) hn₁)
    exact (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul h_op hn₂ (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  have hbdd : BddAbove {r : ℝ | ∃ u₁ ∈ U₁, ∃ u₂ ∈ U₂, ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ r = |⟪u₁, u₂⟫_ℝ|} :=
    ⟨U₁.principalCosines U₂ 0, hle_c0⟩
  refine le_antisymm (csSup_le hne hle_c0) ?_
  rcases eq_or_lt_of_le (U₁.principalCosines_nonneg U₂ 0) with h0 | hpos
  · rw [← h0]
    exact le_csSup hbdd ⟨0, zero_mem _, 0, zero_mem _, by simp, by simp, by simp⟩
  · have hmin_pos : 0 < min (finrank ℝ U₁) (finrank ℝ U₂) := by
      by_contra hle
      rcases min_le_iff.mp (not_lt.mp hle) with hU | hU
      · linarith [Submodule.principalCosines_of_finrank_le U₁ U₂ hU]
      · have h0 := Submodule.principalCosines_of_finrank_le U₂ U₁ hU
        rw [Submodule.principalCosines_comm] at h0; linarith
    obtain ⟨u, v, hu, hv, huo, hvo, hprop⟩ := exists_principalVectors_eq_sSup U₁ U₂
    exact le_csSup hbdd ⟨u ⟨0, hmin_pos⟩, hu ⟨0, hmin_pos⟩, v ⟨0, hmin_pos⟩, hv ⟨0, hmin_pos⟩,
      (huo.1 ⟨0, hmin_pos⟩).le, (hvo.1 ⟨0, hmin_pos⟩).le, (hprop ⟨0, hmin_pos⟩).1.symm⟩

/-- **Finite-dimensional Friedrichs cosine characterization**: `K₁ᗮ.friedrichsDualCosine K₂ᗮ`
equals the supremum of all principal cosines of `(K₁, K₂)` strictly below `1` (or `0` when all
principal cosines lie in `{0, 1}`). -/
theorem friedrichsDualCosine_eq_sSup_principalCosines_lt_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K₁ K₂ : Submodule ℝ E) :
    K₁ᗮ.friedrichsDualCosine K₂ᗮ =
      sSup (insert (0 : ℝ) {c : ℝ | ∃ i : ℕ, K₁.principalCosines K₂ i = c ∧ c < 1}) := by
  let M := K₁ ⊓ K₂
  let U₁ := K₁ ⊓ Mᗮ
  let U₂ := K₂ ⊓ Mᗮ
  rw [friedrichsDualCosine_eq_principalCosines_inf_compl_zero K₁ K₂]
  set cF := U₁.principalCosines U₂ 0
  let S : Set ℝ := insert (0 : ℝ) {c : ℝ | ∃ i : ℕ, K₁.principalCosines K₂ i = c ∧ c < 1}
  have hS_ne : S.Nonempty := ⟨0, Set.mem_insert _ _⟩
  have hS_bdd : BddAbove S := ⟨1, by
    rintro c (rfl | ⟨i, rfl, hc⟩)
    · exact zero_le_one
    · exact hc.le⟩
  have hcF_lt : cF < 1 := principalCosines_inf_compl_lt_one K₁ K₂ 0
  have hupper : ∀ c ∈ S, c ≤ cF := by
    rintro c (rfl | ⟨i, rfl, hc⟩)
    · exact U₁.principalCosines_nonneg U₂ 0
    · rcases eq_or_lt_of_le (K₁.principalCosines_nonneg K₂ i) with h0 | hpos
      · rw [← h0]; exact U₁.principalCosines_nonneg U₂ 0
      · have hfin := finite_principalCosines_eq_of_pos (U₁.principalCosines U₂) hpos
        have hfinK := finite_principalCosines_eq_of_pos (K₁.principalCosines K₂) hpos
        have hpos_card : 0 <
            {j : ℕ | U₁.principalCosines U₂ j = K₁.principalCosines K₂ i}.ncard := by
          rw [← principalCosines_ncard_eq_inf_compl K₁ K₂ ⟨hpos, hc⟩]
          exact (Set.ncard_pos hfinK).mpr ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := (Set.ncard_pos hfin).mp hpos_card
        rw [← hj]
        exact U₁.principalCosines_antitone U₂ (Nat.zero_le j)
  refine le_antisymm ?_ (csSup_le hS_ne hupper)
  rcases eq_or_lt_of_le (U₁.principalCosines_nonneg U₂ 0) with h0 | hpos
  · change cF ≤ sSup S
    dsimp [cF]
    rw [← h0]
    exact le_csSup hS_bdd (Set.mem_insert _ _)
  · have hfinK := finite_principalCosines_eq_of_pos (K₁.principalCosines K₂) hpos
    have hfinU := finite_principalCosines_eq_of_pos (U₁.principalCosines U₂) hpos
    have hpos_card : 0 < {i : ℕ | K₁.principalCosines K₂ i = cF}.ncard := by
      rw [principalCosines_ncard_eq_inf_compl K₁ K₂ ⟨hpos, hcF_lt⟩]
      exact (Set.ncard_pos hfinU).mpr ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := (Set.ncard_pos hfinK).mp hpos_card
    exact le_csSup hS_bdd (Set.mem_insert_of_mem _ ⟨i, hi, hcF_lt⟩)

/-- Friedrichs dual cosine between task row spaces expressed via `taskPrincipalCosines`. -/
theorem taskRowSpace_friedrichsDualCosine_eq {d : ℕ} (task₁ task₂ : RegressionTask d) :
    task₁.rowSpace.friedrichsDualCosine task₂.rowSpace =
      sSup (insert (0 : ℝ) {c : ℝ | ∃ i : ℕ, taskPrincipalCosines task₁ task₂ i = c ∧ c < 1}) := by
  rw [task₁.rowSpace_eq_nullSpace_orthogonal, task₂.rowSpace_eq_nullSpace_orthogonal,
    friedrichsDualCosine_eq_sSup_principalCosines_lt_one]
  congr 1
  ext c
  constructor
  · rintro (rfl | ⟨i, rfl, hc⟩)
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le (task₁.nullSpace.principalCosines_nonneg task₂.nullSpace i) with
          h0 | hpos
      · exact Or.inl h0.symm
      · obtain ⟨j, hj⟩ := (mem_range_taskPrincipalCosines_iff_nullSpace task₁ task₂
          ⟨hpos, hc⟩).mpr ⟨i, rfl⟩
        exact Or.inr ⟨j, hj, hc⟩
  · rintro (rfl | ⟨i, rfl, hc⟩)
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le (taskPrincipalCosines_nonneg task₁ task₂ i) with h0 | hpos
      · exact Or.inl h0.symm
      · obtain ⟨j, hj⟩ := (mem_range_taskPrincipalCosines_iff_nullSpace task₁ task₂
          ⟨hpos, hc⟩).mp ⟨i, rfl⟩
        exact Or.inr ⟨j, hj, hc⟩

/-- Friedrichs dual cosine between task row spaces expressed via the null-space principal
cosines. -/
theorem taskRowSpace_friedrichsDualCosine_eq_nullSpace {d : ℕ} (task₁ task₂ : RegressionTask d) :
    task₁.rowSpace.friedrichsDualCosine task₂.rowSpace =
      sSup (insert (0 : ℝ)
        {c : ℝ | ∃ i : ℕ, task₁.nullSpace.principalCosines task₂.nullSpace i = c ∧ c < 1}) := by
  rw [task₁.rowSpace_eq_nullSpace_orthogonal, task₂.rowSpace_eq_nullSpace_orthogonal]
  exact friedrichsDualCosine_eq_sSup_principalCosines_lt_one task₁.nullSpace task₂.nullSpace

/-- **Kayalar–Weinert alternating-projection norm identity**: in finite dimension, for every
`1 ≤ n`, `‖(P₂ P₁)^n - P_{K₁ ⊓ K₂}‖² = c_F^{2(2n - 1)}`, where `c_F = K₁ᗮ.friedrichsDualCosine K₂ᗮ`.
-/
theorem norm_comp_starProjection_pow_sub_inf_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K₁ K₂ : Submodule ℝ E)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖(K₂.starProjection ∘L K₁.starProjection) ^ n - (K₁ ⊓ K₂).starProjection‖ ^ 2 =
      (K₁ᗮ.friedrichsDualCosine K₂ᗮ ^ 2) ^ (2 * n - 1) := by
  let M := K₁ ⊓ K₂
  let U₁ := K₁ ⊓ Mᗮ
  let U₂ := K₂ ⊓ Mᗮ
  let T := (U₂.starProjection ∘L U₁.starProjection) ^ n
  let A := U₁.cosThetaMap U₂
  let b := (A : E →ₗ[ℝ] E).rightSingularBasis
  let g : ℕ → ℝ := fun i ↦ (U₁.principalCosines U₂ i ^ 2) ^ (2 * n - 1)
  rw [comp_starProjection_pow_sub_inf K₁ K₂ hn,
    friedrichsDualCosine_eq_principalCosines_inf_compl_zero K₁ K₂]
  change ‖T‖ ^ 2 = g 0
  have hTT : T.adjoint ∘L T = (A.adjoint ∘L A) ^ (2 * n - 1) := by
    rw [← ContinuousLinearMap.mul_def]
    have hsub := adjoint_comp_mul_pow U₁.isIdempotentElem_starProjection.eq
      U₂.isIdempotentElem_starProjection.eq (adjoint_starProjection U₁)
      (adjoint_starProjection U₂) hn
    rwa [cosThetaMap_adjoint_comp_self U₁ U₂]
  have hTT_basis : ∀ i : Fin (finrank ℝ E), (T.adjoint ∘L T) (b i) = g i • b i := fun i ↦ by
    rw [hTT, pow_gram_rightSingularBasis A i (2 * n - 1)]
    dsimp [g, A]
    rw [Submodule.principalCosines_def]
  have hnorm_vec := norm_sq_apply_eq_sum_of_adjoint_comp_self b hTT_basis
  have hle : ∀ i : Fin (finrank ℝ E), g i ≤ g 0 := fun i ↦
    pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (U₁.principalCosines_nonneg U₂ i)
        (U₁.principalCosines_antitone U₂ (Nat.zero_le i)) 2) (2 * n - 1)
  refine le_antisymm (opNorm_sq_le_of_sum_le b (pow_nonneg (sq_nonneg _) _) hnorm_vec hle) ?_
  by_cases hE : 0 < finrank ℝ E
  · let j0 : Fin (finrank ℝ E) := ⟨0, hE⟩
    have hnorm_b0 : ‖T (b j0)‖ ^ 2 = g 0 := by
      rw [hnorm_vec (b j0)]
      have hinner : ∀ k : Fin (finrank ℝ E), ⟪b k, b j0⟫_ℝ = if k = j0 then 1 else 0 :=
        fun k ↦ orthonormal_iff_ite.mp b.orthonormal k j0
      simp [hinner, j0]
    have hle_op := T.le_opNorm (b j0)
    rw [b.norm_eq_one j0, mul_one] at hle_op
    exact hnorm_b0 ▸ pow_le_pow_left₀ (norm_nonneg _) hle_op 2
  · have hzero : U₁.principalCosines U₂ 0 = 0 :=
      Submodule.principalCosines_of_finrank_le U₁ U₂
        ((Submodule.finrank_le U₁).trans (Nat.eq_zero_of_not_pos hE).le)
    have hg0 : g 0 = 0 := by simp [g, hzero, zero_pow (by omega : 2 * n - 1 ≠ 0)]
    rw [hg0]
    exact sq_nonneg _

/-- Exact unit-norm attainment vector in `(K₁ ⊓ K₂)ᗮ` saturating the Kayalar–Weinert alternating-
projection norm identity whenever `(K₁ ⊓ K₂)ᗮ ≠ ⊥`. -/
theorem exists_unit_norm_comp_starProjection_pow_sub_inf_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K₁ K₂ : Submodule ℝ E)
    (hne : (K₁ ⊓ K₂)ᗮ ≠ ⊥) {n : ℕ} (hn : 1 ≤ n) :
    ∃ w ∈ (K₁ ⊓ K₂)ᗮ, ‖w‖ = 1 ∧
      ‖((K₂.starProjection ∘L K₁.starProjection) ^ n) w‖ ^ 2 =
        (K₁ᗮ.friedrichsDualCosine K₂ᗮ ^ 2) ^ (2 * n - 1) := by
  let M := K₁ ⊓ K₂
  let U₁ := K₁ ⊓ Mᗮ
  let U₂ := K₂ ⊓ Mᗮ
  let T := (U₂.starProjection ∘L U₁.starProjection) ^ n
  let A := U₁.cosThetaMap U₂
  let b := (A : E →ₗ[ℝ] E).rightSingularBasis
  have hcF_eq : K₁ᗮ.friedrichsDualCosine K₂ᗮ = U₁.principalCosines U₂ 0 :=
    friedrichsDualCosine_eq_principalCosines_inf_compl_zero K₁ K₂
  have hT_sub : (K₂.starProjection ∘L K₁.starProjection) ^ n - M.starProjection = T :=
    comp_starProjection_pow_sub_inf K₁ K₂ hn
  rcases eq_or_lt_of_le (U₁.principalCosines_nonneg U₂ 0) with h0 | hpos
  · obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let w := ‖x‖⁻¹ • x
    have hw_mem : w ∈ Mᗮ := Mᗮ.smul_mem _ hxM
    have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have hT0 : T = 0 := by
      have hsq : ‖T‖ ^ 2 = 0 := by
        rw [← hT_sub, norm_comp_starProjection_pow_sub_inf_sq K₁ K₂ hn, hcF_eq, ← h0]
        simp [zero_pow (by omega : 2 * n - 1 ≠ 0)]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hw_apply : ((K₂.starProjection ∘L K₁.starProjection) ^ n) w = 0 := by
      have hM0 : M.starProjection w = 0 := (M.starProjection_apply_eq_zero_iff).mpr hw_mem
      have hsub : ((K₂.starProjection ∘L K₁.starProjection) ^ n) w - M.starProjection w = 0 := by
        rw [← sub_apply, hT_sub, hT0, zero_apply]
      rwa [hM0, sub_zero] at hsub
    refine ⟨w, hw_mem, hw_norm, ?_⟩
    rw [hw_apply, norm_zero, zero_pow two_ne_zero, hcF_eq, ← h0]
    simp [zero_pow (by omega : 2 * n - 1 ≠ 0)]
  · have hE_pos : 0 < finrank ℝ E :=
      lt_of_lt_of_le (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne))
        (Submodule.finrank_le Mᗮ)
    let j0 : Fin (finrank ℝ E) := ⟨0, hE_pos⟩
    let w := b j0
    have hGram_b0 : (A.adjoint ∘L A) w = (U₁.principalCosines U₂ 0 ^ 2) • w := by
      simpa [A, Submodule.principalCosines_def, j0] using pow_gram_rightSingularBasis A j0 1
    have hw_mem_U₁ : w ∈ U₁ := by
      have hsq0 : U₁.principalCosines U₂ 0 ^ 2 ≠ 0 := (pow_pos hpos 2).ne'
      rw [← inv_smul_smul₀ hsq0 w, ← hGram_b0, cosThetaMap_adjoint_comp_self U₁ U₂,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact U₁.smul_mem _ (U₁.starProjection_apply_mem _)
    have hw_mem : w ∈ Mᗮ := hw_mem_U₁.2
    have hw_norm : ‖w‖ = 1 := b.norm_eq_one j0
    have hM0 : M.starProjection w = 0 := (M.starProjection_apply_eq_zero_iff).mpr hw_mem
    have hTT : T.adjoint ∘L T = (A.adjoint ∘L A) ^ (2 * n - 1) := by
      rw [← ContinuousLinearMap.mul_def]
      have hsub := adjoint_comp_mul_pow U₁.isIdempotentElem_starProjection.eq
        U₂.isIdempotentElem_starProjection.eq (adjoint_starProjection U₁)
        (adjoint_starProjection U₂) hn
      rwa [cosThetaMap_adjoint_comp_self U₁ U₂]
    have hw_pow : ‖((K₂.starProjection ∘L K₁.starProjection) ^ n) w‖ ^ 2 =
        (U₁.principalCosines U₂ 0 ^ 2) ^ (2 * n - 1) := by
      rw [← sub_zero (((K₂.starProjection ∘L K₁.starProjection) ^ n) w), ← hM0, ← sub_apply,
        hT_sub, ← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply, hTT, pow_gram_rightSingularBasis A j0 (2 * n - 1),
        Submodule.principalCosines_def, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hw_norm, one_pow, mul_one]
    exact ⟨w, hw_mem, hw_norm, by rwa [hcF_eq]⟩

/-- Exact attainment vector in `(K₁ ⊓ K₂)ᗮ` saturating the Kayalar–Weinert alternating-projection
norm identity, with `‖w‖ = 1` whenever `(K₁ ⊓ K₂)ᗮ ≠ ⊥` and `w = 0` when `(K₁ ⊓ K₂)ᗮ = ⊥`. -/
theorem exists_norm_comp_starProjection_pow_sub_inf_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K₁ K₂ : Submodule ℝ E)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ w ∈ (K₁ ⊓ K₂)ᗮ, ‖w‖ ≤ 1 ∧ ((K₁ ⊓ K₂)ᗮ ≠ ⊥ → ‖w‖ = 1) ∧
      ‖((K₂.starProjection ∘L K₁.starProjection) ^ n) w‖ ^ 2 =
        (K₁ᗮ.friedrichsDualCosine K₂ᗮ ^ 2) ^ (2 * n - 1) := by
  by_cases hne : (K₁ ⊓ K₂)ᗮ ≠ ⊥
  · obtain ⟨w, hw_mem, hw_norm, hw_pow⟩ :=
      exists_unit_norm_comp_starProjection_pow_sub_inf_eq K₁ K₂ hne hn
    exact ⟨w, hw_mem, hw_norm.le, fun _ ↦ hw_norm, hw_pow⟩
  · have hbot : (K₁ ⊓ K₂)ᗮ = ⊥ := not_ne_iff.mp hne
    have hcF0 : K₁ᗮ.friedrichsDualCosine K₂ᗮ = 0 := by
      rw [friedrichsDualCosine_eq_principalCosines_inf_compl_zero K₁ K₂, hbot, inf_bot_eq,
        inf_bot_eq]
      exact Submodule.principalCosines_of_finrank_le (⊥ : Submodule ℝ E) ⊥ (i := 0) (by simp)
    refine ⟨0, zero_mem _, by simp, fun h ↦ absurd h hne, ?_⟩
    rw [map_zero, norm_zero, zero_pow two_ne_zero, hcF0, zero_pow two_ne_zero,
      zero_pow (by omega : 2 * n - 1 ≠ 0)]

end FriedrichsAndKayalarWeinert

end Papers.arxiv_2205_09588
