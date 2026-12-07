module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Massucco, Davide Murari,
   Carola-Bibiane Schönlieb, "Deep Network Trainability via Persistent Subspace Orthogonality",
   arXiv:2508.02882 (v1), https://arxiv.org/abs/2508.02882. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02882.ExactArchitectures
public import Papers.arxiv_2508_02882.LimitLayers
public import Papers.arxiv_2508_02882.PersistentSubspace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Formalization Notes Counterexamples

Compiling genuine-carrier counterexamples under all standing assumptions for the literal
discrepancies identified in `arXiv:2508.02882v1`
(`mainArxiv_new.tex`), proved strictly under standard Lean axioms.

## Main declarations

* Lemma `\ref{lemma:char_orth_field}`:
  `not_isPiecewiseRigidMap_of_isPiecewiseAffineMap_scale`.
* Theorem `\ref{thm:char_RtoR_fields}`:
  `exists_focusMap_ae_orthogonal_not_mem_orthogonalGroup`,
  `exists_focusMap_ae_orthogonal_sign_flipped`,
  `exists_focusMap_ae_orthogonal_affine_unequal`,
  `exists_fixed_partition_focusMap_ae_orthogonal_not_twoSlope`.
* Corollary `\ref{co:corollary}` & Appendix `\ref{app:proofCorollary}`:
  `exists_rotatedFocusMap_ae_orthogonal_sign_flipped`,
  `exists_rotatedFocusMap_ae_orthogonal_affine_unequal`,
  `exists_rotatedFocusMap_ne_ortho_comp_focusMap_of_nonzero_shift`.
* Theorem `\ref{thm:density}`:
  `not_forall_mem_approx_paramFocusLayer_on_closedBox`,
  `exists_compact_connected_no_admissiblePartition`.
* Lemma `\ref{lemma:maxMin}`:
  `exists_twoSlopePiecewiseAffine_not_finite_maxMin`.
* Equation `\eqref{eq:limit_jac}` & Theorem `\ref{thm:dynIsometry}`:
  `jacobianMatrix_reluLimitLayer_ne_posSign_formula`,
  `exists_not_mem_orthogonalGroup_reluLimitLayer_singularValue_gt`,
  `exists_boundary_reluLimitLayer_singularValue_gt`.
* Approach 1 (`\label{app1}`) & Approach 2 (`\label{app2}`):
  `not_pso_sharedReLUNet_fin_two_on_activeDomain`,
  `exists_splitOrthogonalLayer_coordBlockEmbed_abs_ne_swapped_blockPad`.

## Source correspondence

* `mainArxiv_new.tex` (`arXiv:2508.02882v1`):
  `\label{lemma:char_orth_field}`, `\label{thm:char_RtoR_fields}`, `\label{co:corollary}`,
  `\label{app:proofCorollary}`, `\label{thm:density}`, `\label{lemma:maxMin}`,
  `\eqref{eq:limit_jac}`, `\label{thm:dynIsometry}`, `\label{app1}`, and `\label{app2}`.

## Formalization notes

See `README.md#formalization-notes` for full mathematical discussion.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2508_02882

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Mat " n:arg => Matrix (Fin n) (Fin n) ℝ

private lemma neg_one_mem_orthogonalGroup (n : ℕ) :
    (-1 : Mat n) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg, Matrix.transpose_one,
    neg_mul_neg, mul_one]

private lemma one_mem_orthogonalGroup (n : ℕ) :
    (1 : Mat n) ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  Submonoid.one_mem _

private lemma rot90_mem_orthogonalGroup :
    (Matrix.of ![![(0 : ℝ), -1], ![1, 0]] : Mat 2) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma rot90_ne_one : (Matrix.of ![![(0 : ℝ), -1], ![1, 0]] : Mat 2) ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01

private lemma rot90_ne_neg_one : (Matrix.of ![![(0 : ℝ), -1], ![1, 0]] : Mat 2) ≠ -1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01

private lemma diagSign_mem_orthogonalGroup :
    Matrix.diagonal ![(1 : ℝ), -1] ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma volume_ball_pos {n : ℕ} {x : Euc n} {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.ball x r) :=
  Metric.measure_ball_pos volume x hr

private lemma connectedComponentIn_univ {α : Type*} [TopologicalSpace α] [PreconnectedSpace α]
    (x : α) : connectedComponentIn Set.univ x = Set.univ :=
  Subset.antisymm (subset_univ _)
    (isPreconnected_univ.subset_connectedComponentIn (mem_univ x) Subset.rfl)

private lemma relu_mem_twoSlopePiecewiseAffine : Real.relu ∈ TwoSlopePiecewiseAffine 0 1 := by
  rw [← reluStair_fin_one_zero]
  exact reluStair_mem_twoSlopePiecewiseAffine (Subsingleton.strictMono _)

private lemma relu_isScalarPiecewiseC1 : IsScalarPiecewiseC1 Real.relu :=
  (isScalarPiecewiseAffine_iff.mp
    (mem_twoSlopePiecewiseAffine_iff.mp relu_mem_twoSlopePiecewiseAffine).2.1).1

private lemma not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ Real.relu 0 := fun hd ↦ by
  have hL : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.relu (0 + t) - Real.relu 0))
      (𝓝[<] 0) (𝓝 (deriv Real.relu 0)) :=
    hd.hasDerivAt.tendsto_slope_zero_left
  have hR : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.relu (0 + t) - Real.relu 0))
      (𝓝[>] 0) (𝓝 (deriv Real.relu 0)) :=
    hd.hasDerivAt.tendsto_slope_zero_right
  have hL0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[<] 0) (𝓝 (deriv Real.relu 0)) :=
    hL.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht ↦ by
      rw [zero_add, Real.relu_zero, sub_zero, Real.relu_of_nonpos ht.out.le, mul_zero]))
  have hR1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 (deriv Real.relu 0)) :=
    hR.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht ↦ by
      rw [zero_add, Real.relu_zero, sub_zero, Real.relu_of_nonneg ht.out.le,
        inv_mul_cancel₀ ht.out.ne']))
  have h0 := tendsto_nhds_unique hL0 tendsto_const_nhds
  have h1 := tendsto_nhds_unique hR1 tendsto_const_nhds
  linarith

private lemma isScalarPiecewiseC1_linear (γ : ℝ) : IsScalarPiecewiseC1 (fun t : ℝ ↦ γ * t) := by
  rw [isScalarPiecewiseC1_iff]
  let K : ℝ≥0 := ⟨|γ|, abs_nonneg _⟩
  have hLip : LipschitzWith K (fun t : ℝ ↦ γ * t) := LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    change |γ * s - γ * t| ≤ |γ| * |s - t|
    rw [← mul_sub, abs_mul]
  have hfd : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ γ * s) t :=
    fun t ↦ differentiableAt_id.const_mul γ
  have hnd : scalarNonDiffSet (fun s : ℝ ↦ γ * s) = ∅ := by
    ext t
    rw [mem_scalarNonDiffSet_iff, mem_empty_iff_false, iff_false, not_not]
    exact hfd t
  refine ⟨⟨K, hLip⟩, by rw [hnd]; exact isClosed_empty, fun _ _ ↦ ?_, fun C _ ↦ ?_⟩
  · exact (contDiffOn_id.const_smul γ).congr fun s _ ↦ rfl
  · refine Set.Finite.subset (Set.finite_singleton Set.univ) ?_
    rintro S ⟨⟨t, _, rfl⟩, _⟩
    rw [hnd, compl_empty, connectedComponentIn_univ, mem_singleton_iff]

/-! ### 1. Lemma `\ref{lemma:char_orth_field}`: Piecewise Affine vs Piecewise Rigid -/

/-- Counterexample to the literal converse of Lemma `\ref{lemma:char_orth_field}`:
`F x = 2 • x` on `Set.univ` (`n = 2`) is piecewise affine on the single-cell admissible partition
`{Set.univ}` of `ℝ²`, yet its Jacobian `2 • I₂` is nowhere orthogonal. -/
theorem not_isPiecewiseRigidMap_of_isPiecewiseAffineMap_scale :
    let Ωs : Fin 1 → Set (Euc 2) := fun _ ↦ Set.univ
    let F : Euc 2 → Euc 2 := fun x ↦ (2 : ℝ) • x
    IsAdmissiblePartition Set.univ Ωs ∧
      IsPiecewiseAffineMap F (Ωs 0) ∧
      ¬ ∀ᵐ x : Euc 2, EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  intro Ωs F
  have hpart := isAdmissiblePartition_univ_fin_one 2
  have hLip : LipschitzOnWith 2 F Set.univ :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      rfl).lipschitzOnWith
  have hdiff : ∀ x : Euc 2,
      HasFDerivAt F ((2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) x := fun x ↦
    ((hasFDerivAt_id x).const_smul (2 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun _ ↦ rfl)
  have hnd : nonDiffSetOn F Set.univ = ∅ := by
    ext x
    simp only [mem_nonDiffSetOn_iff, mem_univ, true_and, mem_empty_iff_false, iff_false, not_not]
    exact (hdiff x).differentiableAt.differentiableWithinAt
  have hcomp : ∀ x : Euc 2,
      connectedComponentIn (Set.univ \ nonDiffSetOn F Set.univ) x = Set.univ := fun x ↦ by
    rw [hnd, sdiff_empty, connectedComponentIn_univ]
  have hc1 : IsPiecewiseC1Map F (Ωs 0) := by
    rw [isPiecewiseC1Map_iff]
    refine ⟨⟨2, hLip⟩, ?_, ?_, ?_⟩
    · rw [hnd, preimage_empty]
      exact isClosed_empty
    · intro x _
      rw [hcomp x]
      exact contDiffOn_id.const_smul (2 : ℝ)
    · intro K _ _
      refine Set.Finite.subset (Set.finite_singleton Set.univ) ?_
      rintro C ⟨⟨x, _, rfl⟩, _⟩
      rw [hcomp x, mem_singleton_iff]
  have haff : IsPiecewiseAffineMap F (Ωs 0) := by
    rw [isPiecewiseAffineMap_iff]
    refine ⟨hc1, fun x _ ↦ ⟨(2 : ℝ) • 1, 0, fun y _ ↦ ?_⟩⟩
    ext i
    simp [F]
  have hnot : ¬ ∀ᵐ x : Euc 2,
      EuclideanSpace.jacobianMatrix F x ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    intro hae
    have hm : ∀ x : Euc 2, EuclideanSpace.jacobianMatrix F x = (2 : ℝ) • 1 := fun x ↦
      (hdiff x).jacobianMatrix_eq fun v ↦ by
        ext i
        simp [Matrix.smul_mulVec, Matrix.one_mulVec]
    have hnot_mem : ∀ z : Euc 2,
        EuclideanSpace.jacobianMatrix F z ∉ Matrix.orthogonalGroup (Fin 2) ℝ := fun z hM ↦ by
      rw [hm z, Matrix.mem_orthogonalGroup_iff] at hM
      have h00 := congrFun (congrFun hM 0) 0
      simp [Matrix.transpose_smul] at h00
      norm_num at h00
    obtain ⟨z, hz⟩ := hae.exists
    exact hnot_mem z hz
  exact ⟨hpart, haff, hnot⟩

/-! ### 2. Theorem `\ref{thm:char_RtoR_fields}`: Scaling, Sign-Flipped, Affine & Partition -/

/-- Counterexample (0) to literal Theorem `\ref{thm:char_RtoR_fields}` without `A, B ∈ O(n)`:
with `A = 2 • 1 ∉ O(2)`, `B = (1/2) • 1 ∉ O(2)`, `b = 0`, `ℓ = ![1]`, `c = ![0]`, `d = ![-2]`,
and non-affine `σ = ![Real.relu]`, positive homogeneity makes `focusMap Ωs A B b ℓ c d σ` equal to
`focusMap Ωs 1 1 b ℓ c d σ`, so its Jacobian is orthogonal a.e. for every admissible partition
even though `A ∉ O(2)` and `B ∉ O(2)`. -/
theorem exists_focusMap_ae_orthogonal_not_mem_orthogonalGroup :
    let A : Mat 2 := (2 : ℝ) • 1
    let B : Mat 2 := (1 / 2 : ℝ) • 1
    let b : Euc 2 := 0
    let ℓ : Fin 1 → ℝ := ![1]
    let c : Fin 1 → ℝ := ![0]
    let d : Fin 1 → ℝ := ![-2]
    let σ : Fin 1 → ℝ → ℝ := ![Real.relu]
    A ∉ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      B ∉ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (∀ i, d i ≠ 0) ∧
      (∀ i, IsScalarPiecewiseC1 (σ i)) ∧
      (∃ i₀ : Fin 1, ℓ i₀ ≠ 0 ∧ ¬ ∃ γ μ : ℝ, ∀ t, σ i₀ t = γ * t + μ) ∧
      (∀ Ωs : Fin 1 → Set (Euc 2), IsAdmissiblePartition Set.univ Ωs →
        ∀ᵐ x : Euc 2, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
          Matrix.orthogonalGroup (Fin 2) ℝ) := by
  intro A B b ℓ c d σ
  have hnotA : A ∉ Matrix.orthogonalGroup (Fin 2) ℝ := fun h ↦ by
    rw [Matrix.mem_orthogonalGroup_iff] at h
    have h00 := congrFun (congrFun h 0) 0
    simp [A, Matrix.transpose_smul] at h00; norm_num at h00
  have hnotB : B ∉ Matrix.orthogonalGroup (Fin 2) ℝ := fun h ↦ by
    rw [Matrix.mem_orthogonalGroup_iff] at h
    have h00 := congrFun (congrFun h 0) 0
    simp [B, Matrix.transpose_smul] at h00; norm_num at h00
  have hd : ∀ i : Fin 1, d i ≠ 0 := fun i ↦ by fin_cases i; norm_num [d]
  have hσ : ∀ i : Fin 1, IsScalarPiecewiseC1 (σ i) := fun i ↦ by
    fin_cases i; exact relu_isScalarPiecewiseC1
  have hnonaff : ∃ i₀ : Fin 1, ℓ i₀ ≠ 0 ∧ ¬ ∃ γ μ : ℝ, ∀ t, σ i₀ t = γ * t + μ := by
    refine ⟨0, by simp [ℓ], ?_⟩
    rintro ⟨γ, μ, haff⟩
    have h0 := haff 0; have hm1 := haff (-1); have hp1 := haff 1
    simp only [σ, Matrix.cons_val_zero, Real.relu_zero, mul_zero, zero_add] at h0
    rw [show σ 0 (-1) = 0 from Real.relu_of_nonpos (by norm_num)] at hm1
    rw [show σ 0 1 = 1 from Real.relu_of_nonneg (by norm_num)] at hp1
    linarith
  have hrelu_half : ∀ s : ℝ, Real.relu (2⁻¹ * s) = 2⁻¹ * Real.relu s := fun s ↦ by
    rcases le_total 0 s with hs | hs
    · rw [Real.relu_of_nonneg (by positivity), Real.relu_of_nonneg hs]
    · rw [Real.relu_of_nonpos (by linarith), Real.relu_of_nonpos hs, mul_zero]
  have hEq : ∀ Ωs : Fin 1 → Set (Euc 2),
      focusMap Ωs A B b ℓ c d σ = focusMap Ωs 1 1 b ℓ c d σ := fun Ωs ↦ by
    funext x; rw [focusMap_apply, focusMap_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    congr 1; funext z; ext r
    rw [pieceLayer_apply, pieceLayer_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
      add_right_inj, mul_eq_mul_left_iff]
    left
    have hL : (Aᵀ.toEuclideanLin (entrywiseMap (σ 0) (B.toEuclideanLin z + b))) r =
        2 * Real.relu (2⁻¹ * z r) := by
      simp [A, B, b, σ, Matrix.transpose_smul]
    have hR : ((1 : Mat 2)ᵀ.toEuclideanLin (entrywiseMap (σ 0)
        ((1 : Mat 2).toEuclideanLin z + b))) r = Real.relu (z r) := by
      simp [b, σ]
    rw [hL, hR, hrelu_half]; ring
  have hL : ∀ i : Fin 1, σ i ∈ TwoSlopePiecewiseAffine ((1 - ℓ i) / d i) (-(1 + ℓ i) / d i) :=
    fun i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      have h0 : ((1 - ℓ 0) / d 0 : ℝ) = 0 := by norm_num [ℓ, d]
      have h1 : (-(1 + ℓ 0) / d 0 : ℝ) = 1 := by norm_num [ℓ, d]
      rw [h0, h1]; simpa [σ] using relu_mem_twoSlopePiecewiseAffine
  refine ⟨hnotA, hnotB, hd, hσ, hnonaff, fun Ωs hpart ↦ ?_⟩
  rw [hEq Ωs]
  exact ae_jacobianMatrix_focusMap_orthogonal_of_case_two hpart b c (one_mem_orthogonalGroup 2)
    rfl hd hL

/-- Counterexample (a) to literal Theorem `\ref{thm:char_RtoR_fields}`:
with `A = -1` and `B = 1` in `O(2)`, `ℓ = ![1]`, `d = ![2]`, `σ = ![Real.relu]`,
`focusMap` has orthogonal Jacobian a.e. for every admissible partition `Ωs`, yet neither
`ℓ 0 = 0` (case (i)) nor `A = B` (case (ii)) holds. -/
theorem exists_focusMap_ae_orthogonal_sign_flipped :
    let A : Mat 2 := -1
    let B : Mat 2 := 1
    let b : Euc 2 := 0
    let ℓ : Fin 1 → ℝ := ![1]
    let c : Fin 1 → ℝ := ![0]
    let d : Fin 1 → ℝ := ![2]
    let σ : Fin 1 → ℝ → ℝ := ![Real.relu]
    A ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      B ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (∀ i, d i ≠ 0) ∧
      (∀ i, IsScalarPiecewiseC1 (σ i)) ∧
      (∀ Ωs : Fin 1 → Set (Euc 2), IsAdmissiblePartition Set.univ Ωs →
        ∀ᵐ x : Euc 2, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
          Matrix.orthogonalGroup (Fin 2) ℝ) ∧
      ℓ 0 ≠ 0 ∧ A ≠ B := by
  intro A B b ℓ c d σ
  have hA := neg_one_mem_orthogonalGroup 2
  have hB := one_mem_orthogonalGroup 2
  have hd : ∀ i : Fin 1, d i ≠ 0 := fun i ↦ by fin_cases i; norm_num [d]
  have hσ : ∀ i : Fin 1, IsScalarPiecewiseC1 (σ i) := fun i ↦ by
    fin_cases i; exact relu_isScalarPiecewiseC1
  have hL : ∀ i : Fin 1, σ i ∈ TwoSlopePiecewiseAffine ((ℓ i - 1) / d i) ((ℓ i + 1) / d i) :=
    fun i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have h0 : ((ℓ 0 - 1) / d 0 : ℝ) = 0 := by norm_num [ℓ, d]
      have h1 : ((ℓ 0 + 1) / d 0 : ℝ) = 1 := by norm_num [ℓ, d]
      rw [h0, h1]
      simpa [σ] using relu_mem_twoSlopePiecewiseAffine
  have hall : ∀ Ωs : Fin 1 → Set (Euc 2), IsAdmissiblePartition Set.univ Ωs →
      ∀ᵐ x : Euc 2, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
        Matrix.orthogonalGroup (Fin 2) ℝ := fun Ωs hpart ↦
    ae_jacobianMatrix_focusMap_orthogonal_of_case_two_neg hpart b c hB rfl hd hL
  have hne : A ≠ B := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [A, B] at h00
    linarith
  exact ⟨hA, hB, hd, hσ, hall, by simp [ℓ], hne⟩

/-- Counterexample (b) to literal Theorem `\ref{thm:char_RtoR_fields}`:
for affine activation `σ(t) = (√3 / 2) * t` (non-zero slope), `B = 1`, `A = rot(π/2) ≠ ±B`,
`ℓ = ![1/2]`, `d = ![1]`, `focusMap` has orthogonal Jacobian a.e. for all admissible partitions,
even though `ℓ 0 ≠ 0`, `A ≠ B`, and `A ≠ -B`. -/
theorem exists_focusMap_ae_orthogonal_affine_unequal :
    let A : Mat 2 := Matrix.of ![![0, -1], ![1, 0]]
    let B : Mat 2 := 1
    let b : Euc 2 := 0
    let ℓ : Fin 1 → ℝ := ![1 / 2]
    let c : Fin 1 → ℝ := ![0]
    let d : Fin 1 → ℝ := ![1]
    let σ : Fin 1 → ℝ → ℝ := ![fun t ↦ (Real.sqrt 3 / 2) * t]
    A ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      B ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (∀ i, d i ≠ 0) ∧
      (∀ i, IsScalarPiecewiseC1 (σ i)) ∧
      (∀ Ωs : Fin 1 → Set (Euc 2), IsAdmissiblePartition Set.univ Ωs →
        ∀ᵐ x : Euc 2, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
          Matrix.orthogonalGroup (Fin 2) ℝ) ∧
      ℓ 0 ≠ 0 ∧ A ≠ B ∧ A ≠ -B := by
  intro A B b ℓ c d σ
  have hA := rot90_mem_orthogonalGroup
  have hB := one_mem_orthogonalGroup 2
  have hd : ∀ i : Fin 1, d i ≠ 0 := fun i ↦ by fin_cases i; norm_num [d]
  have hσ_aff : ∀ i : Fin 1, ∀ t, σ i t = (Real.sqrt 3 / 2) * t + 0 := fun i t ↦ by
    fin_cases i; simp [σ]
  have hσ : ∀ i : Fin 1, IsScalarPiecewiseC1 (σ i) := fun i ↦ by
    fin_cases i; exact isScalarPiecewiseC1_linear (Real.sqrt 3 / 2)
  have hM : ∀ i : Fin 1,
      ℓ i • (1 : Mat 2) + (d i * (Real.sqrt 3 / 2)) • (Aᵀ * B) ∈
        Matrix.orthogonalGroup (Fin 2) ℝ := fun i ↦ by
    fin_cases i
    rw [Matrix.mem_orthogonalGroup_iff]
    ext r s
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases r <;> fin_cases s <;>
      simp [A, B, ℓ, d, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;>
      ring_nf <;> linarith [hsq3]
  have hall : ∀ Ωs : Fin 1 → Set (Euc 2), IsAdmissiblePartition Set.univ Ωs →
      ∀ᵐ x : Euc 2, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
        Matrix.orthogonalGroup (Fin 2) ℝ := fun Ωs hpart ↦
    ae_jacobianMatrix_focusMap_orthogonal_of_affine_activation hpart b c
      (fun i ↦ ⟨Real.sqrt 3 / 2, 0, hσ_aff i, hM i⟩)
  exact ⟨hA, hB, hd, hσ, hall, by norm_num [ℓ], rot90_ne_one, rot90_ne_neg_one⟩

/-- Counterexample (c) to literal Theorem `\ref{thm:char_RtoR_fields}` on a fixed partition:
in `n = 1` with the admissible half-line partition `Ω₁ = (-∞, 0)`, `Ω₂ = (0, ∞)`, taking
`A = B = 1`, `b = 0`, `ℓ = 0`, `d = 1`, `σ₁(t) = if t ≤ 0 then t else 5 * t`, `σ₂(t) = t` gives a
piecewise $C^1$ Lipschitz map `F` whose Jacobian is orthogonal a.e., yet `σ₁` does not have slopes
in `{-1, 1}` (nor is `σ₁` globally affine). -/
theorem exists_fixed_partition_focusMap_ae_orthogonal_not_twoSlope :
    let Ωs : Fin 2 → Set (Euc 1) := ![{x | x 0 < 0}, {x | 0 < x 0}]
    let A : Mat 1 := 1
    let B : Mat 1 := 1
    let b : Euc 1 := 0
    let ℓ : Fin 2 → ℝ := ![0, 0]
    let c : Fin 2 → ℝ := ![0, 0]
    let d : Fin 2 → ℝ := ![1, 1]
    let σ₀ : ℝ → ℝ := fun t ↦ if t ≤ 0 then t else 5 * t
    let σ : Fin 2 → ℝ → ℝ := ![σ₀, id]
    IsAdmissiblePartition Set.univ Ωs ∧
      (∀ i, IsScalarPiecewiseC1 (σ i)) ∧
      (∀ᵐ x : Euc 1, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
        Matrix.orthogonalGroup (Fin 1) ℝ) ∧
      σ 0 ∉ TwoSlopePiecewiseAffine (-1) 1 ∧
      ¬ (∃ γ μ : ℝ, ∀ t, σ 0 t = γ * t + μ) := by
  intro Ωs A B b ℓ c d σ₀ σ
  let a : Euc 1 := EuclideanSpace.single 0 1
  have ha : a ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : Euc 1 ↦ z 0) h
    simp [a] at h0
  have hpart_raw := isAdmissiblePartition_halfspaces ha
  have hΩeq : ![({z : Euc 1 | ⟪a, z⟫_ℝ < 0} : Set (Euc 1)),
      ({z : Euc 1 | 0 < ⟪a, z⟫_ℝ} : Set (Euc 1))] = Ωs := by
    ext i x
    have hax : ⟪a, x⟫_ℝ = x 0 := by simp [a, PiLp.inner_apply, RCLike.inner_apply]
    fin_cases i <;> simp [Ωs, hax]
  have hpart : IsAdmissiblePartition Set.univ Ωs := hΩeq ▸ hpart_raw
  have hσ0_c1 : IsScalarPiecewiseC1 σ₀ := by
    rw [isScalarPiecewiseC1_iff]
    have hLip : LipschitzWith 5 σ₀ := LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
      dsimp only [σ₀]
      by_cases hs : s ≤ 0 <;> by_cases ht : t ≤ 0
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
        linarith [abs_nonneg (s - t)]
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim, ite_eq_right_iff.mpr fun h ↦ (ht h).elim,
          abs_le]
        have hst := le_abs_self (s - t)
        have hts := neg_le_abs (s - t)
        constructor <;> linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim, ite_eq_left_iff.mpr fun h ↦ (h ht).elim,
          abs_le]
        have hst := le_abs_self (s - t)
        have hts := neg_le_abs (s - t)
        constructor <;> linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim, ite_eq_right_iff.mpr fun h ↦ (ht h).elim,
          ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hdiff_lt : ∀ t < (0 : ℝ), HasDerivAt σ₀ 1 t := fun t ht ↦ by
      have hev : σ₀ =ᶠ[𝓝 t] id := Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun s hs ↦ by
        simp [σ₀, hs.le]
      exact (hasDerivAt_id t).congr_of_eventuallyEq hev
    have hdiff_gt : ∀ t : ℝ, 0 < t → HasDerivAt σ₀ 5 t := fun t ht ↦ by
      have hev : σ₀ =ᶠ[𝓝 t] (fun s ↦ 5 * s) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by simp [σ₀, hs.not_ge]
      have hd : HasDerivAt (fun s : ℝ ↦ 5 * s) 5 t := by
        simpa using (hasDerivAt_id t).const_mul (5 : ℝ)
      exact hd.congr_of_eventuallyEq hev
    have hnd0 : ¬ DifferentiableAt ℝ σ₀ 0 := fun hd ↦ by
      have hL : Tendsto (fun t : ℝ ↦ t⁻¹ * (σ₀ (0 + t) - σ₀ 0)) (𝓝[<] 0) (𝓝 (deriv σ₀ 0)) :=
        hd.hasDerivAt.tendsto_slope_zero_left
      have hR : Tendsto (fun t : ℝ ↦ t⁻¹ * (σ₀ (0 + t) - σ₀ 0)) (𝓝[>] 0) (𝓝 (deriv σ₀ 0)) :=
        hd.hasDerivAt.tendsto_slope_zero_right
      have hL1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[<] 0) (𝓝 (deriv σ₀ 0)) :=
        hL.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht ↦ by
          rw [zero_add]
          simp only [σ₀, le_refl, ↓reduceIte, sub_zero, ht.out.le]
          exact inv_mul_cancel₀ ht.out.ne))
      have hR5 : Tendsto (fun _ : ℝ ↦ (5 : ℝ)) (𝓝[>] 0) (𝓝 (deriv σ₀ 0)) :=
        hR.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht ↦ by
          rw [zero_add]
          simp only [σ₀, le_refl, ↓reduceIte, sub_zero, ht.out.not_ge]
          rw [mul_left_comm, inv_mul_cancel₀ ht.out.ne', mul_one]))
      have h1 := tendsto_nhds_unique hL1 tendsto_const_nhds
      have h5 := tendsto_nhds_unique hR5 tendsto_const_nhds
      linarith
    have hnd : scalarNonDiffSet σ₀ = {0} := by
      ext t
      rw [mem_scalarNonDiffSet_iff, mem_singleton_iff]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · simp [(hdiff_lt t ht).differentiableAt, ht.ne]
      · simp [hnd0]
      · simp [(hdiff_gt t ht).differentiableAt, ht.ne']
    refine ⟨⟨5, hLip⟩, by rw [hnd]; exact isClosed_singleton, fun t ht ↦ ?_, fun K _ ↦ ?_⟩
    · rw [hnd] at ht
      have hconn := isPreconnected_connectedComponentIn (F := ({0} : Set ℝ)ᶜ) (x := t)
      have ht_mem : t ∈ connectedComponentIn ({0} : Set ℝ)ᶜ t := mem_connectedComponentIn ht
      have h0_not : (0 : ℝ) ∉ connectedComponentIn ({0} : Set ℝ)ᶜ t := fun h0 ↦ by
        have := connectedComponentIn_subset ({0} : Set ℝ)ᶜ t h0; simp at this
      rcases lt_or_gt_of_ne (by simpa using ht) with hlt | hgt
      · have hsub : connectedComponentIn (scalarNonDiffSet σ₀)ᶜ t ⊆ Iio 0 := by
          rw [hnd]
          intro y hy
          by_contra hy0
          exact h0_not (hconn.Icc_subset ht_mem hy ⟨hlt.le, not_lt.mp hy0⟩)
        exact contDiffOn_id.congr fun s hs ↦ by
          have hs0 := hsub hs; simp [σ₀, hs0.le]
      · have hsub : connectedComponentIn (scalarNonDiffSet σ₀)ᶜ t ⊆ Ioi 0 := by
          rw [hnd]
          intro y hy
          by_contra hy0
          exact h0_not (hconn.Icc_subset hy ht_mem ⟨not_lt.mp hy0, hgt.le⟩)
        exact (contDiffOn_id.const_smul (5 : ℝ)).congr fun s hs ↦ by
          have hs0 := hsub hs
          change σ₀ s = 5 * s
          simp [σ₀, hs0.not_ge]
    · have hfin :
          (connectedComponentIn (scalarNonDiffSet σ₀)ᶜ '' (scalarNonDiffSet σ₀)ᶜ).Finite := by
        rw [hnd]
        refine Set.Finite.subset
          ((Set.finite_singleton (connectedComponentIn ({0} : Set ℝ)ᶜ 1)).insert
            (connectedComponentIn ({0} : Set ℝ)ᶜ (-1))) ?_
        rintro C ⟨t, ht, rfl⟩
        rcases lt_or_gt_of_ne (by simpa using ht) with hlt | hgt
        · left
          have h1 := isPreconnected_Iio.subset_connectedComponentIn (x := t) (mem_Iio.mpr hlt)
            (fun y (hy : y ∈ Iio (0 : ℝ)) ↦ Set.mem_compl_singleton_iff.mpr (mem_Iio.mp hy).ne)
          exact connectedComponentIn_eq (h1 (show (-1 : ℝ) < 0 by norm_num))
        · right
          have h1 := isPreconnected_Ioi.subset_connectedComponentIn (x := t) (mem_Ioi.mpr hgt)
            (fun y (hy : y ∈ Ioi (0 : ℝ)) ↦ Set.mem_compl_singleton_iff.mpr (mem_Ioi.mp hy).ne')
          exact connectedComponentIn_eq (h1 (show (0 : ℝ) < 1 by norm_num))
      exact hfin.subset fun _ h ↦ h.1
  have hσ : ∀ i : Fin 2, IsScalarPiecewiseC1 (σ i) := fun i ↦ by
    fin_cases i
    · exact hσ0_c1
    · have hid : (fun t : ℝ ↦ (1 : ℝ) * t) = id := by ext t; simp
      change IsScalarPiecewiseC1 id
      rw [← hid]
      exact isScalarPiecewiseC1_linear 1
  have hae : ∀ᵐ x : Euc 1, EuclideanSpace.jacobianMatrix (focusMap Ωs A B b ℓ c d σ) x ∈
      Matrix.orthogonalGroup (Fin 1) ℝ := by
    have hcomp : ∀ x ∈ (⋃ i, Ωs i), focusMap Ωs A B b ℓ c d σ x = x := fun x hx ↦ by
      rw [mem_iUnion] at hx
      obtain ⟨i, hxi⟩ := hx
      rw [focusMap_apply, Finset.sum_eq_single i]
      · rw [indicator_of_mem hxi, pieceLayer_apply]
        fin_cases i
        · ext k; fin_cases k
          have hxle : x 0 ≤ 0 := (show x 0 < 0 from hxi).le
          simp [A, B, b, ℓ, c, d, σ, σ₀, hxle]
        · ext k; fin_cases k
          simp [A, B, b, ℓ, c, d, σ]
      · intro j _ hji
        exact indicator_of_notMem
          (Set.disjoint_left.mp ((isAdmissiblePartition_iff.mp hpart).2.2.1 hji.symm) hxi) _
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hopen : IsOpen (⋃ i, Ωs i) :=
      isOpen_iUnion fun i ↦ ((isAdmissiblePartition_iff.mp hpart).2.2.2.1 i).2.1
    have hnull : ∀ᵐ x : Euc 1, x ∈ ⋃ i, Ωs i := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hpart.volume_diff_iUnion_eq_zero
      exact ⟨mem_univ x, hx⟩
    filter_upwards [hnull] with x hx
    have hev : focusMap Ωs A B b ℓ c d σ =ᶠ[𝓝 x] id :=
      eventuallyEq_of_mem (hopen.mem_nhds hx) hcomp
    have hfd : HasFDerivAt (focusMap Ωs A B b ℓ c d σ) (ContinuousLinearMap.id ℝ (Euc 1)) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq hev
    rw [hfd.jacobianMatrix_eq (M := 1) fun v ↦ by ext k; simp [Matrix.one_mulVec]]
    exact one_mem_orthogonalGroup 1
  have hnot_twoslope : σ 0 ∉ TwoSlopePiecewiseAffine (-1) 1 := by
    intro hmem
    have hderiv := (mem_twoSlopePiecewiseAffine_iff.mp hmem).1
    have h5ae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        deriv σ₀ t ∈ ({-1, 1} : Set ℝ) ∧ t ∈ Ioi (0 : ℝ) :=
      (ae_restrict_of_ae hderiv).and (ae_restrict_mem measurableSet_Ioi)
    have hpos_ioi : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioo 1 2) := by
      rw [Measure.restrict_apply isOpen_Ioo.measurableSet,
        inter_eq_left.mpr (fun s hs ↦ zero_lt_one.trans (mem_Ioo.mp hs).1), Real.volume_Ioo]
      norm_num
    have hzero_ioi : (volume.restrict (Ioi (0 : ℝ))) (Ioo 1 2) = 0 := by
      rw [ae_iff] at h5ae
      refine measure_mono_null ?_ h5ae
      intro t ht
      change ¬ (deriv σ₀ t ∈ ({-1, 1} : Set ℝ) ∧ t ∈ Ioi (0 : ℝ))
      rintro ⟨h_in, ht0⟩
      have hhev : σ₀ =ᶠ[𝓝 t] fun s ↦ 5 * s :=
        eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht0) fun s hs ↦ by
          simp [σ₀, (mem_Ioi.mp hs).not_ge]
      have hd5 : deriv σ₀ t = 5 :=
        (((hasDerivAt_id t).const_mul 5).congr_of_eventuallyEq hhev).deriv.trans (by ring)
      rw [hd5] at h_in
      rcases h_in with h | h <;> norm_num at h
    exact hpos_ioi.ne' hzero_ioi
  have hnot_aff : ¬ ∃ γ μ : ℝ, ∀ t, σ 0 t = γ * t + μ := by
    rintro ⟨γ, μ, haff⟩
    have h0 := haff 0; have hm1 := haff (-1); have hp1 := haff 1
    simp only [σ, Matrix.cons_val_zero, σ₀, le_refl, ↓reduceIte, mul_zero, zero_add] at h0
    simp only [σ, Matrix.cons_val_zero, σ₀, show (-1 : ℝ) ≤ 0 by norm_num, ↓reduceIte] at hm1
    simp only [σ, Matrix.cons_val_zero, σ₀, show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte] at hp1
    linarith
  exact ⟨hpart, hσ, hae, hnot_twoslope, hnot_aff⟩

/-! ### 3. Corollary `\ref{co:corollary}` & Appendix `\ref{app:proofCorollary}` -/

/-- Counterexample (a) to literal Corollary `\ref{co:corollary}`:
`O = 1`, `B = 1`, `A = -1 = -(B * Oᵀ)`, `ℓ = ![1]`, `d = ![2]`, `σ = ![Real.relu]` satisfies
every hypothesis of Corollary `\ref{co:corollary}` and has orthogonal Jacobian a.e. across all
admissible partitions, yet `A ≠ B * Oᵀ`. -/
theorem exists_rotatedFocusMap_ae_orthogonal_sign_flipped :
    let O : Mat 2 := 1
    let A : Mat 2 := -1
    let B : Mat 2 := 1
    let b : Euc 2 := 0
    let ℓ : Fin 1 → ℝ := ![1]
    let c : Fin 1 → ℝ := ![0]
    let d : Fin 1 → ℝ := ![2]
    let σ : Fin 1 → ℝ → ℝ := ![Real.relu]
    O ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      A ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      B ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (∀ i, ℓ i ≠ 0) ∧
      (∀ i, d i ≠ 0) ∧
      (∀ i, IsScalarPiecewiseC1 (σ i)) ∧
      (∀ Ωs : Fin 1 → Set (Euc 2), IsAdmissiblePartition Set.univ Ωs →
        ∀ᵐ x : Euc 2, EuclideanSpace.jacobianMatrix (rotatedFocusMap Ωs O A B b ℓ c d σ) x ∈
          Matrix.orthogonalGroup (Fin 2) ℝ) ∧
      A ≠ B * Oᵀ := by
  intro O A B b ℓ c d σ
  have hO := one_mem_orthogonalGroup 2
  have hA := neg_one_mem_orthogonalGroup 2
  have hB := one_mem_orthogonalGroup 2
  have hℓ : ∀ i : Fin 1, ℓ i ≠ 0 := fun i ↦ by fin_cases i; norm_num [ℓ]
  have hd : ∀ i : Fin 1, d i ≠ 0 := fun i ↦ by fin_cases i; norm_num [d]
  have hσ : ∀ i : Fin 1, IsScalarPiecewiseC1 (σ i) := fun i ↦ by
    fin_cases i; exact relu_isScalarPiecewiseC1
  have hall : ∀ Ωs : Fin 1 → Set (Euc 2), IsAdmissiblePartition Set.univ Ωs →
      ∀ᵐ x : Euc 2, EuclideanSpace.jacobianMatrix (rotatedFocusMap Ωs O A B b ℓ c d σ) x ∈
        Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [forall_partition_ae_jacobianMatrix_rotatedFocusMap_orthogonal_iff (by omega) b c hO hA hB
      hd hσ]
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    right; right; left
    have hAeq : A = -(B * Oᵀ) := by simp [A, B, O]
    have h0 : ((ℓ 0 - 1) / d 0 : ℝ) = 0 := by norm_num [ℓ, d]
    have h1 : ((ℓ 0 + 1) / d 0 : ℝ) = 1 := by norm_num [ℓ, d]
    refine ⟨hAeq, ?_⟩
    rw [h0, h1]
    simpa [σ] using relu_mem_twoSlopePiecewiseAffine
  have hne : A ≠ B * Oᵀ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [A, B, O] at h00
    linarith
  exact ⟨hO, hA, hB, hℓ, hd, hσ, hall, hne⟩

/-- Counterexample (b) to literal Corollary `\ref{co:corollary}`:
with `O = 1`, `B = 1`, `A = rot(π/2) ≠ ±(B * Oᵀ)`, `ℓ = ![1/2]`, `d = ![1]`, and affine
`σ(t) = (√3/2) * t`, `rotatedFocusMap` has orthogonal Jacobian a.e. across all partitions. -/
theorem exists_rotatedFocusMap_ae_orthogonal_affine_unequal :
    let O : Mat 2 := 1
    let A : Mat 2 := Matrix.of ![![0, -1], ![1, 0]]
    let B : Mat 2 := 1
    let b : Euc 2 := 0
    let ℓ : Fin 1 → ℝ := ![1 / 2]
    let c : Fin 1 → ℝ := ![0]
    let d : Fin 1 → ℝ := ![1]
    let σ : Fin 1 → ℝ → ℝ := ![fun t ↦ (Real.sqrt 3 / 2) * t]
    O ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      A ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      B ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (∀ i, ℓ i ≠ 0) ∧
      (∀ i, d i ≠ 0) ∧
      (∀ i, IsScalarPiecewiseC1 (σ i)) ∧
      (∀ Ωs : Fin 1 → Set (Euc 2), IsAdmissiblePartition Set.univ Ωs →
        ∀ᵐ x : Euc 2, EuclideanSpace.jacobianMatrix (rotatedFocusMap Ωs O A B b ℓ c d σ) x ∈
          Matrix.orthogonalGroup (Fin 2) ℝ) ∧
      A ≠ B * Oᵀ ∧ A ≠ -(B * Oᵀ) := by
  intro O A B b ℓ c d σ
  obtain ⟨hA, hB, hd, hσ, hall_f, hℓ0, hne1, hne2⟩ := exists_focusMap_ae_orthogonal_affine_unequal
  have hO := one_mem_orthogonalGroup 2
  have hEq : ∀ Ωs : Fin 1 → Set (Euc 2),
      rotatedFocusMap Ωs O A B b ℓ c d σ = focusMap Ωs A B b ℓ c d σ := fun Ωs ↦ by
    funext x
    rw [rotatedFocusMap_apply, focusMap_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    funext z
    have hOz : O.toEuclideanLin z = z := by ext r; simp [O]
    rw [pieceLayer_apply, hOz]
  refine ⟨hO, hA, hB, fun i ↦ by fin_cases i; exact hℓ0, hd, hσ, ?_, ?_, ?_⟩
  · intro Ωs hpart; rw [hEq Ωs]; exact hall_f Ωs hpart
  · simpa [B, O] using hne1
  · simpa [B, O] using hne2

/-- Counterexample to the literal factorization `G(x) = O F(x)` in Corollary `\ref{co:corollary}`
and Appendix `\ref{app:proofCorollary}`: for `O = diag(1, -1)` (`O 1₂ ≠ 1₂`) and `c = ![1]`,
`rotatedFocusMap` shifts by `cᵢ 1₂ = (1, 1)`, whereas `O` applied to `focusMap` shifts by
`O (cᵢ 1₂) = (1, -1)`. -/
theorem exists_rotatedFocusMap_ne_ortho_comp_focusMap_of_nonzero_shift :
    let Ωs : Fin 1 → Set (Euc 2) := fun _ ↦ Set.univ
    let O : Mat 2 := Matrix.diagonal ![1, -1]
    let B : Mat 2 := 1
    let A : Mat 2 := B * Oᵀ
    let b : Euc 2 := 0
    let ℓ : Fin 1 → ℝ := ![1]
    let c : Fin 1 → ℝ := ![1]
    let d : Fin 1 → ℝ := ![-2]
    let σ : Fin 1 → ℝ → ℝ := ![Real.relu]
    IsAdmissiblePartition Set.univ Ωs ∧
      O ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      A ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      B ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      A = B * Oᵀ ∧
      (∀ i, σ i ∈ TwoSlopePiecewiseAffine ((1 - ℓ i) / d i) (-(1 + ℓ i) / d i)) ∧
      rotatedFocusMap Ωs O A B b ℓ c d σ 0 ≠
        O.toEuclideanLin (focusMap Ωs B B b ℓ c d σ 0) := by
  intro Ωs O B A b ℓ c d σ
  have hO := diagSign_mem_orthogonalGroup
  have hB := one_mem_orthogonalGroup 2
  have hA : A ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp only [A, B, one_mul, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hO
  have hne : rotatedFocusMap Ωs O A B b ℓ c d σ 0 ≠
      O.toEuclideanLin (focusMap Ωs B B b ℓ c d σ 0) := by
    intro h
    have h1 := congrArg (fun z : Euc 2 ↦ z 1) h
    simp [Ωs, O, A, B, b, ℓ, c, d, σ, focusMap_apply, rotatedFocusMap_apply,
      Matrix.mulVec_diagonal] at h1
    norm_num at h1
  refine ⟨isAdmissiblePartition_univ_fin_one 2, hO, hA, hB, rfl, fun i ↦ ?_, hne⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have h0 : ((1 - ℓ 0) / d 0 : ℝ) = 0 := by norm_num [ℓ, d]
  have h1 : (-(1 + ℓ 0) / d 0 : ℝ) = 1 := by norm_num [ℓ, d]
  rw [h0, h1]
  simpa [σ] using relu_mem_twoSlopePiecewiseAffine

/-! ### 4. Theorem `\ref{thm:density}`: Boundary Complement and Empty-Interior Domains -/

/-- Counterexample (a) to literal Theorem `\ref{thm:density}`:
on the nondegenerate compact connected box `Ω = [0, 1] ⊂ ℝ¹`, with `B = 1`, `b = 0`, `m = 0`,
`q = 1`, `ε = 1 / 2`, every admissible partition `{Ω_i} ∈ P(Ω)` omits at least one boundary point
`x₀ ∈ Ω \ ⋃ i, Ω_i`, at which `piecewiseConstSum Ωs qs x₀ = 0`, causing
`‖F_Ω(x₀; m, q) - F_Ω(x₀; m̃, q̃)‖_∞ = 1 ≥ ε`. -/
theorem not_forall_mem_approx_paramFocusLayer_on_closedBox :
    let Ω : Set (Euc 1) := closedBox (![0] : Fin 1 → ℝ) ![1]
    let B : Mat 1 := 1
    let b : Euc 1 := 0
    let S : TwoSlopeMaxMinForm := TwoSlopeMaxMinForm.maxTwoSlopes
    let m : Euc 1 → ℝ := fun _ ↦ 0
    let q : Euc 1 → ℝ := fun _ ↦ 1
    let ε : ℝ := 1 / 2
    IsCompact Ω ∧ IsConnected Ω ∧
      B ∈ Matrix.orthogonalGroup (Fin 1) ℝ ∧
      0 < ε ∧ ContinuousOn m Ω ∧ ContinuousOn q Ω ∧
      ∀ (N : ℕ) (Ωs : Fin N → Set (Euc 1)) (ms qs : Fin N → ℝ),
        IsAdmissiblePartition Ω Ωs →
        ¬ ∀ x ∈ Ω, supNorm (paramFocusLayer Ω B b S m q x -
          paramFocusLayer Ω B b S (piecewiseConstSum Ωs ms) (piecewiseConstSum Ωs qs) x) < ε := by
  intro Ω B b S m q ε
  obtain ⟨hΩ_cpt, hΩ_conn, _⟩ :=
    admitsFineAdmissiblePartitions_closedBox (lo := (![0] : Fin 1 → ℝ)) (hi := ![1])
      (fun r ↦ by fin_cases r; norm_num)
  refine ⟨hΩ_cpt, hΩ_conn, one_mem_orthogonalGroup 1, by norm_num, continuousOn_const,
    continuousOn_const, fun N Ωs ms qs hpart hall ↦ ?_⟩
  have hsub : ⋃ i, Ωs i ⊆ Ω :=
    iUnion_subset fun i ↦ ((isAdmissiblePartition_iff.mp hpart).2.2.2.1 i).1
  have hopen : IsOpen (⋃ i, Ωs i) :=
    isOpen_iUnion fun i ↦ ((isAdmissiblePartition_iff.mp hpart).2.2.2.1 i).2.1
  have hne_univ : (⋃ i, Ωs i) ≠ Set.univ := fun hu ↦ by
    have hcb : (Set.univ : Set (Euc 1)) ⊆ Ω := hu ▸ hsub
    have h2 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))) ∈ Ω := hcb (mem_univ _)
    rw [mem_closedBox_iff] at h2
    have hle := (h2 0).2
    norm_num at hle
  have hne_empty : (⋃ i, Ωs i) ≠ ∅ := fun he ↦ by
    have hclo := (isAdmissiblePartition_iff.mp hpart).2.2.2.2.1
    have hi_empty : ∀ i, Ωs i = ∅ := fun i ↦
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        have hxU : x ∈ ⋃ j, Ωs j := mem_iUnion.mpr ⟨i, hx⟩
        rw [he] at hxU
        exact hxU
    have hΩe : Ω = ∅ := by simp [hclo, hi_empty]
    have h0 : (0 : Euc 1) ∈ Ω := by rw [mem_closedBox_iff]; intro r; fin_cases r; norm_num
    rw [hΩe] at h0; exact h0
  obtain ⟨x₀, hx₀_diff⟩ : (Ω \ ⋃ i, Ωs i).Nonempty := by
    by_contra hnone
    have hsub2 : Ω ⊆ ⋃ i, Ωs i := fun x hx ↦ by
      by_contra hnot
      exact hnone ⟨x, hx, hnot⟩
    have hEq : (⋃ i, Ωs i) = Ω := Subset.antisymm hsub hsub2
    have hclopen : IsClopen (⋃ i, Ωs i) := ⟨hEq ▸ hΩ_cpt.isClosed, hopen⟩
    rcases isClopen_iff.mp hclopen with he | hu
    · exact hne_empty he
    · exact hne_univ hu
  obtain ⟨hx₀Ω, hx₀U⟩ := hx₀_diff
  have hnoti : ∀ i : Fin N, x₀ ∉ Ωs i := fun i hi ↦ hx₀U (mem_iUnion.mpr ⟨i, hi⟩)
  have hm0 : piecewiseConstSum Ωs ms x₀ = 0 := by
    rw [piecewiseConstSum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hnoti i) _
  have hq0 : piecewiseConstSum Ωs qs x₀ = 0 := by
    rw [piecewiseConstSum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hnoti i) _
  have hlt := hall x₀ hx₀Ω
  have hdiff_eq : paramFocusLayer Ω B b S m q x₀ -
      paramFocusLayer Ω B b S (piecewiseConstSum Ωs ms) (piecewiseConstSum Ωs qs) x₀ =
      onesVec 1 := by
    rw [paramFocusLayer_apply, paramFocusLayer_apply, indicator_of_mem hx₀Ω,
      indicator_of_mem hx₀Ω, hm0, hq0]
    ext k
    simp [m, q, S]
  rw [hdiff_eq] at hlt
  have h1le : (1 : ℝ) ≤ supNorm (onesVec 1) := by
    have h := abs_apply_le_supNorm (onesVec 1) 0
    simpa using h
  have hlt_half : supNorm (onesVec 1) < 1 / 2 := hlt
  linarith

/-- Counterexample (b) to literal Theorem `\ref{thm:density}`:
the compact connected line segment `[0, 1] × {0} ⊂ ℝ²` has empty interior and therefore admits no
admissible partition `IsAdmissiblePartition Ω Ωs` for any `N : ℕ`. -/
theorem exists_compact_connected_no_admissiblePartition :
    ∃ Ω : Set (Euc 2), IsCompact Ω ∧ IsConnected Ω ∧ Ω.Nonempty ∧
      ∀ (N : ℕ) (Ωs : Fin N → Set (Euc 2)), ¬ IsAdmissiblePartition Ω Ωs := by
  let eh := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  let φ : ℝ → Euc 2 := fun t ↦ eh.symm ![t, 0]
  have hφ_cont : Continuous φ :=
    eh.symm.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_id
      · exact continuous_const)
  let Ω : Set (Euc 2) := φ '' Icc 0 1
  have hΩ_cpt : IsCompact Ω := isCompact_Icc.image hφ_cont
  have hΩ_conn : IsConnected Ω := (isConnected_Icc zero_le_one).image φ hφ_cont.continuousOn
  have hΩ_ne : Ω.Nonempty := ⟨φ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  refine ⟨Ω, hΩ_cpt, hΩ_conn, hΩ_ne, fun N Ωs hpart ↦ ?_⟩
  have hp := isAdmissiblePartition_iff.mp hpart
  have hi_empty : ∀ i : Fin N, Ωs i = ∅ := fun i ↦ by
    have hsub := (hp.2.2.2.1 i).1
    have hopen := (hp.2.2.2.1 i).2.1
    by_contra hne
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    let y : Euc 2 := x + (r / 2) • EuclideanSpace.single 1 1
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr), EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
      linarith
    obtain ⟨ty, _, hty⟩ := hsub (hball hy_ball)
    obtain ⟨tx, _, htx⟩ := hsub hx
    have hy1 : y 1 = 0 := by rw [← hty]; simp [φ, eh]
    have hx1 : x 1 = 0 := by rw [← htx]; simp [φ, eh]
    have hstep : y 1 = x 1 + r / 2 := by simp [y]
    linarith
  have hΩe : Ω = ∅ := by
    rw [hp.2.2.2.2.1]
    simp [hi_empty]
  obtain ⟨z, hz⟩ := hΩ_ne
  rw [hΩe] at hz
  exact hz

/-! ### 5. Lemma `\ref{lemma:maxMin}`: Locally Finite vs Globally Finite Max-Min -/

private noncomputable def triWave (x : ℝ) : ℝ := min (x - ↑⌊x⌋) (↑⌊x⌋ + 1 - x)

private lemma triWave_nonneg (x : ℝ) : 0 ≤ triWave x :=
  le_min (sub_nonneg.mpr (Int.floor_le x)) (sub_nonneg.mpr (Int.lt_floor_add_one x).le)

private lemma triWave_eq_at_int (k : ℤ) : triWave k = 0 := by
  simp [triWave]

private lemma triWave_eq_half (k : ℤ) : triWave (k + 1 / 2) = 1 / 2 := by
  have hfl : ⌊(k : ℝ) + 1 / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  dsimp only [triWave]
  rw [hfl]
  norm_num

private lemma abs_triWave_sub_le_of_le {x y : ℝ} (hxy : x ≤ y) :
    |triWave x - triWave y| ≤ y - x := by
  by_cases hfl : ⌊x⌋ = ⌊y⌋
  · dsimp only [triWave]
    rw [hfl]
    exact (abs_min_sub_min_le_max _ _ _ _).trans <| max_le
      (by rw [show x - ↑⌊y⌋ - (y - ↑⌊y⌋) = x - y by ring, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hxy)])
      (by rw [show ↑⌊y⌋ + 1 - x - (↑⌊y⌋ + 1 - y) = y - x by ring,
        abs_of_nonneg (sub_nonneg.mpr hxy)])
  · have hlt : ⌊x⌋ + 1 ≤ ⌊y⌋ := Int.add_one_le_iff.mpr
      (lt_of_le_of_ne (Int.floor_mono hxy) hfl)
    have hfl_le : (↑⌊x⌋ : ℝ) + 1 ≤ ↑⌊y⌋ := by exact_mod_cast hlt
    have h1 : triWave x ≤ ↑⌊x⌋ + 1 - x := min_le_right _ _
    have h2 : triWave y ≤ y - ↑⌊y⌋ := min_le_left _ _
    have hnx := triWave_nonneg x
    have hny := triWave_nonneg y
    rw [abs_le]
    constructor <;> linarith

private lemma lipschitzWith_triWave : LipschitzWith 1 triWave := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact abs_triWave_sub_le_of_le hxy
  · rw [abs_sub_comm (triWave x) (triWave y), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact abs_triWave_sub_le_of_le hyx

private lemma triWave_hasDerivAt_even (k : ℤ) {t : ℝ} (h1 : (k : ℝ) < t) (h2 : t < k + 1 / 2) :
    HasDerivAt triWave 1 t ∧ (triWave =ᶠ[𝓝 t] fun s ↦ s - k) := by
  have hev : triWave =ᶠ[𝓝 t] fun s ↦ s - k := by
    refine eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨h1, h2⟩) fun s ⟨hs1, hs2⟩ ↦ ?_
    have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨hs1.le, by linarith⟩
    dsimp only [triWave]; rw [hfl]; exact min_eq_left (by linarith)
  exact ⟨((hasDerivAt_id t).sub_const (k : ℝ)).congr_of_eventuallyEq hev, hev⟩

private lemma triWave_hasDerivAt_odd (k : ℤ) {t : ℝ} (h1 : (k : ℝ) + 1 / 2 < t) (h2 : t < k + 1) :
    HasDerivAt triWave (-1) t ∧ (triWave =ᶠ[𝓝 t] fun s ↦ k + 1 - s) := by
  have hev : triWave =ᶠ[𝓝 t] fun s ↦ k + 1 - s := by
    refine eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨h1, h2⟩) fun s ⟨hs1, hs2⟩ ↦ ?_
    have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, hs2⟩
    dsimp only [triWave]; rw [hfl]; exact min_eq_right (by linarith)
  have hd0 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) + 1 - s) (0 - 1) t :=
    ((hasDerivAt_const t ((k : ℝ) + 1)).sub (hasDerivAt_id t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [zero_sub] at hd0
  exact ⟨hd0.congr_of_eventuallyEq hev, hev⟩

private lemma triWave_not_diff_int (k : ℤ) : ¬ DifferentiableAt ℝ triWave k := fun hd ↦ by
  have hL : Tendsto (fun t : ℝ ↦ t⁻¹ * (triWave (k + t) - triWave k))
      (𝓝[<] 0) (𝓝 (deriv triWave k)) := hd.hasDerivAt.tendsto_slope_zero_left
  have hR : Tendsto (fun t : ℝ ↦ t⁻¹ * (triWave (k + t) - triWave k))
      (𝓝[>] 0) (𝓝 (deriv triWave k)) := hd.hasDerivAt.tendsto_slope_zero_right
  have hL1 : Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) (𝓝[<] 0) (𝓝 (deriv triWave k)) := by
    refine hL.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 / 2 : ℝ) < 0 by norm_num)] with t ht
    have hfl : ⌊(k : ℝ) + t⌋ = k - 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
    have htri : triWave (k + t) = -t := by
      dsimp only [triWave]; rw [hfl]; push_cast
      exact (min_eq_right (by linarith [ht.1])).trans (by ring)
    rw [triWave_eq_at_int, sub_zero, htri]
    have hne : t ≠ 0 := ht.2.ne
    field_simp
  have hR1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 (deriv triWave k)) := by
    refine hR.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have hfl : ⌊(k : ℝ) + t⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htri : triWave (k + t) = t := by
      dsimp only [triWave]; rw [hfl]; exact (min_eq_left (by linarith [ht.2])).trans (by ring)
    rw [triWave_eq_at_int, sub_zero, htri, inv_mul_cancel₀ ht.1.ne']
  have h1 := tendsto_nhds_unique hL1 tendsto_const_nhds
  have h2 := tendsto_nhds_unique hR1 tendsto_const_nhds
  linarith

private lemma triWave_not_diff_half (k : ℤ) :
    ¬ DifferentiableAt ℝ triWave (k + 1 / 2) := fun hd ↦ by
  have hL : Tendsto (fun t : ℝ ↦ t⁻¹ * (triWave (k + 1 / 2 + t) - triWave (k + 1 / 2)))
      (𝓝[<] 0) (𝓝 (deriv triWave (k + 1 / 2))) := hd.hasDerivAt.tendsto_slope_zero_left
  have hR : Tendsto (fun t : ℝ ↦ t⁻¹ * (triWave (k + 1 / 2 + t) - triWave (k + 1 / 2)))
      (𝓝[>] 0) (𝓝 (deriv triWave (k + 1 / 2))) := hd.hasDerivAt.tendsto_slope_zero_right
  have hL1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[<] 0) (𝓝 (deriv triWave (k + 1 / 2))) := by
    refine hL.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 / 2 : ℝ) < 0 by norm_num)] with t ht
    have hfl : ⌊(k : ℝ) + 1 / 2 + t⌋ = k :=
      Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htri : triWave (k + 1 / 2 + t) = 1 / 2 + t := by
      dsimp only [triWave]; rw [hfl]; exact (min_eq_left (by linarith [ht.2])).trans (by ring)
    rw [triWave_eq_half, htri, show 1 / 2 + t - 1 / 2 = t by ring, inv_mul_cancel₀ ht.2.ne]
  have hR1 : Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) (𝓝[>] 0) (𝓝 (deriv triWave (k + 1 / 2))) := by
    refine hR.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have hfl : ⌊(k : ℝ) + 1 / 2 + t⌋ = k :=
      Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htri : triWave (k + 1 / 2 + t) = 1 / 2 - t := by
      dsimp only [triWave]; rw [hfl]; exact (min_eq_right (by linarith [ht.1])).trans (by ring)
    rw [triWave_eq_half, htri, show 1 / 2 - t - 1 / 2 = -t by ring]
    have hne : t ≠ 0 := ht.1.ne'
    field_simp
  have h1 := tendsto_nhds_unique hL1 tendsto_const_nhds
  have h2 := tendsto_nhds_unique hR1 tendsto_const_nhds
  linarith

private lemma scalarNonDiffSet_triWave :
    scalarNonDiffSet triWave = {t : ℝ | ∃ m : ℤ, 2 * t = m} := by
  ext t
  rw [mem_scalarNonDiffSet_iff]
  constructor
  · intro hnt
    by_contra hnot
    simp only [mem_ofPred_eq, not_exists] at hnot
    let k : ℤ := ⌊t⌋
    have hk1 : (k : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) fun heq ↦
      hnot (2 * k) (by push_cast; linarith)
    have hk2 : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
    rcases lt_or_gt_of_ne (show t ≠ k + 1 / 2 from fun heq ↦
        hnot (2 * k + 1) (by push_cast; linarith)) with hlt | hgt
    · exact hnt (triWave_hasDerivAt_even k hk1 hlt).1.differentiableAt
    · exact hnt (triWave_hasDerivAt_odd k hgt hk2).1.differentiableAt
  · rintro ⟨m, hm⟩
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have htk : t = k := by push_cast at hm; linarith
      rw [htk]; exact triWave_not_diff_int k
    · have htk : t = k + 1 / 2 := by push_cast at hm; linarith
      rw [htk]; exact triWave_not_diff_half k

private lemma connectedComponentIn_triWave {t : ℝ} (ht : t ∈ (scalarNonDiffSet triWave)ᶜ) :
    connectedComponentIn (scalarNonDiffSet triWave)ᶜ t =
      Ioo ((⌊2 * t⌋ : ℝ) / 2) (((⌊2 * t⌋ : ℝ) + 1) / 2) := by
  have hnd := scalarNonDiffSet_triWave
  have hnot : ¬ ∃ m : ℤ, 2 * t = m := by simpa [hnd] using ht
  let m : ℤ := ⌊2 * t⌋
  have hm1 : (m : ℝ) / 2 < t := by
    have := lt_of_le_of_ne (Int.floor_le (2 * t)) fun heq ↦ hnot ⟨m, heq.symm⟩
    linarith
  have hm2 : t < ((m : ℝ) + 1) / 2 := by linarith [Int.lt_floor_add_one (2 * t)]
  refine Subset.antisymm ?_ (isPreconnected_Ioo.subset_connectedComponentIn ⟨hm1, hm2⟩ ?_)
  · intro y hy
    have hconn := isPreconnected_connectedComponentIn (F := (scalarNonDiffSet triWave)ᶜ) (x := t)
    have ht_mem : t ∈ connectedComponentIn (scalarNonDiffSet triWave)ᶜ t :=
      mem_connectedComponentIn ht
    constructor
    · by_contra hle
      push Not at hle
      have hm_mem := hconn.Icc_subset hy ht_mem ⟨hle, hm1.le⟩
      have hm_sub := connectedComponentIn_subset (scalarNonDiffSet triWave)ᶜ t hm_mem
      exact hm_sub (by rw [hnd]; exact ⟨m, by ring⟩)
    · by_contra hge
      push Not at hge
      have hm_mem := hconn.Icc_subset ht_mem hy ⟨hm2.le, hge⟩
      have hm_sub := connectedComponentIn_subset (scalarNonDiffSet triWave)ᶜ t hm_mem
      exact hm_sub (by rw [hnd]; exact ⟨m + 1, by push_cast; ring⟩)
  · intro z ⟨hz1, hz2⟩
    rw [mem_compl_iff, hnd]
    rintro ⟨r, hr⟩
    have hr1 : m < r := by exact_mod_cast (by linarith : (m : ℝ) < r)
    have hr2 : r < m + 1 := by exact_mod_cast (by linarith : (r : ℝ) < m + 1)
    omega

private lemma isClosed_intRange : IsClosed (Set.range ((↑) : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hx_not : ∀ m : ℤ, x ≠ m := fun m h ↦ hx ⟨m, h.symm⟩
  have h1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx_not ⌊x⌋).symm
  have h2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  let r : ℝ := min (x - ⌊x⌋) (⌊x⌋ + 1 - x)
  refine ⟨r, lt_min (sub_pos.mpr h1) (sub_pos.mpr h2), fun y hy ⟨m, hm⟩ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hyb := abs_lt.mp hy
  have hr1 : r ≤ x - ⌊x⌋ := min_le_left _ _
  have hr2 : r ≤ ⌊x⌋ + 1 - x := min_le_right _ _
  have hm1 : ⌊x⌋ < m := by exact_mod_cast (by linarith [hyb.1] : (⌊x⌋ : ℝ) < m)
  have hm2 : m < ⌊x⌋ + 1 := by exact_mod_cast (by linarith [hyb.2] : (m : ℝ) < ⌊x⌋ + 1)
  omega

private lemma triWave_isScalarPiecewiseAffine : IsScalarPiecewiseAffine triWave := by
  have hnd_closed : IsClosed (scalarNonDiffSet triWave) := by
    rw [scalarNonDiffSet_triWave]
    have heq : {t : ℝ | ∃ m : ℤ, 2 * t = m} = (fun t : ℝ ↦ 2 * t) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
      ext t; simp [eq_comm]
    rw [heq]
    exact isClosed_intRange.preimage (continuous_const_mul 2)
  have hpieces : ∀ t ∈ (scalarNonDiffSet triWave)ᶜ,
      ∃ a b : ℝ, ∀ s ∈ connectedComponentIn (scalarNonDiffSet triWave)ᶜ t,
        triWave s = a * s + b := fun t ht ↦ by
    rw [connectedComponentIn_triWave ht]
    rcases Int.even_or_odd ⌊2 * t⌋ with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨1, -(k : ℝ), fun s ⟨hs1, hs2⟩ ↦ ?_⟩
      have hk' : (⌊2 * t⌋ : ℝ) = 2 * k := by exact_mod_cast (by omega : ⌊2 * t⌋ = 2 * k)
      rw [hk'] at hs1 hs2
      have h1 : (k : ℝ) < s := by linarith
      have h2 : s < k + 1 / 2 := by linarith
      exact ((triWave_hasDerivAt_even k h1 h2).2.self_of_nhds).trans (by ring)
    · refine ⟨-1, (k : ℝ) + 1, fun s ⟨hs1, hs2⟩ ↦ ?_⟩
      have hk' : (⌊2 * t⌋ : ℝ) = 2 * k + 1 := by exact_mod_cast hk
      rw [hk'] at hs1 hs2
      have h1 : (k : ℝ) + 1 / 2 < s := by linarith
      have h2 : s < k + 1 := by linarith
      exact ((triWave_hasDerivAt_odd k h1 h2).2.self_of_nhds).trans (by ring)
  rw [isScalarPiecewiseAffine_iff, isScalarPiecewiseC1_iff]
  refine ⟨⟨⟨1, lipschitzWith_triWave⟩, hnd_closed, fun t ht ↦ ?_, fun K hK ↦ ?_⟩, hpieces⟩
  · obtain ⟨a, b, hab⟩ := hpieces t ht
    exact ((contDiffOn_id.const_smul a).add (contDiffOn_const (c := b))).congr fun s hs ↦
      hab s hs
  · obtain ⟨M, hM⟩ := hK.isBounded.subset_ball (0 : ℝ)
    let S : Finset ℤ := Finset.Icc ⌊-2 * M - 2⌋ ⌈2 * M + 2⌉
    have hsub : {C ∈ connectedComponentIn (scalarNonDiffSet triWave)ᶜ ''
          (scalarNonDiffSet triWave)ᶜ | (C ∩ K).Nonempty} ⊆
        (fun m : ℤ ↦ Ioo ((m : ℝ) / 2) (((m : ℝ) + 1) / 2)) '' (S : Set ℤ) := by
      rintro C ⟨⟨t, ht, rfl⟩, x, hxC, hxK⟩
      rw [connectedComponentIn_triWave ht] at hxC ⊢
      have hxM : |x| < M := by simpa [Metric.mem_ball, dist_zero_right] using hM hxK
      have hxb := abs_lt.mp hxM
      refine ⟨⌊2 * t⌋, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), rfl⟩
      · have hle : -2 * M - 2 ≤ (⌊2 * t⌋ : ℝ) := by linarith [hxC.2, hxb.1]
        exact (Int.floor_le (-2 * M - 2)) |> fun hf ↦ by exact_mod_cast hf.trans hle
      · have hle : (⌊2 * t⌋ : ℝ) ≤ 2 * M + 2 := by linarith [hxC.1, hxb.2]
        exact (Int.le_ceil (2 * M + 2)) |> fun hc ↦ by exact_mod_cast hle.trans hc
    exact (S.finite_toSet.image _).subset hsub

private lemma inf'_eq_of_eventually_total {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (R : ℝ)
    (htot : ∀ i ∈ s, ∀ j ∈ s, (∀ x > R, f i x ≤ f j x) ∨ (∀ x > R, f j x ≤ f i x)) :
    ∃ i₀ ∈ s, ∀ x > R, s.inf' hs (fun j ↦ f j x) = f i₀ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨i₀, hi₀t, hi₀⟩ := ih ht fun i hi j hj ↦
        htot i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      rcases htot a (Finset.mem_insert_self a t) i₀ (Finset.mem_insert_of_mem hi₀t) with hle | hle
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx ↦ ?_⟩
        rw [Finset.inf'_insert (H := ht), hi₀ x hx, inf_eq_left.mpr (hle x hx)]
      · refine ⟨i₀, Finset.mem_insert_of_mem hi₀t, fun x hx ↦ ?_⟩
        rw [Finset.inf'_insert (H := ht), hi₀ x hx, inf_eq_right.mpr (hle x hx)]
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun x _ ↦ Finset.inf'_singleton _⟩

private lemma sup'_eq_of_eventually_total {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (R : ℝ)
    (htot : ∀ i ∈ s, ∀ j ∈ s, (∀ x > R, f i x ≤ f j x) ∨ (∀ x > R, f j x ≤ f i x)) :
    ∃ i₀ ∈ s, ∀ x > R, s.sup' hs (fun j ↦ f j x) = f i₀ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨i₀, hi₀t, hi₀⟩ := ih ht fun i hi j hj ↦
        htot i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      rcases htot a (Finset.mem_insert_self a t) i₀ (Finset.mem_insert_of_mem hi₀t) with hle | hle
      · refine ⟨i₀, Finset.mem_insert_of_mem hi₀t, fun x hx ↦ ?_⟩
        rw [Finset.sup'_insert (H := ht), hi₀ x hx, sup_eq_right.mpr (hle x hx)]
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx ↦ ?_⟩
        rw [Finset.sup'_insert (H := ht), hi₀ x hx, sup_eq_left.mpr (hle x hx)]
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun x _ ↦ Finset.sup'_singleton _⟩

/-- Counterexample to unguarded Lemma `\ref{lemma:maxMin}` (global finite max-min representability
under the paper's locally finite piecewise-affine definition): `triWave` is globally `1`-Lipschitz,
continuous, and belongs to `TwoSlopePiecewiseAffine (-1) 1`, yet admits no finite max-min
representation by affine functionals across `ℝ`. -/
theorem exists_twoSlopePiecewiseAffine_not_finite_maxMin :
    ∃ σ : ℝ → ℝ, σ ∈ TwoSlopePiecewiseAffine (-1) 1 ∧
      ¬ ∃ (k : ℕ) (hk : 0 < k) (ℓ : Fin k → ℕ) (hℓ : ∀ i, 0 < ℓ i)
        (a b : ∀ i : Fin k, Fin (ℓ i) → ℝ), ∀ x : ℝ,
          σ x = (Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
            fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ a i j * x + b i j := by
  have hmem : triWave ∈ TwoSlopePiecewiseAffine (-1) 1 := by
    rw [mem_twoSlopePiecewiseAffine_iff]
    refine ⟨?_, triWave_isScalarPiecewiseAffine, lipschitzWith_triWave.continuous⟩
    have hae : ∀ᵐ t : ℝ, t ∉ {s : ℝ | ∃ m : ℤ, 2 * s = m} := by
      rw [ae_iff]
      have hcnt : ({s : ℝ | ∃ m : ℤ, 2 * s = m}).Countable :=
        (Set.countable_range (fun m : ℤ ↦ (m : ℝ) / 2)).mono fun s hs ↦ by
          rcases hs with ⟨m, hm⟩
          exact ⟨m, by linarith⟩
      simpa using hcnt.measure_zero volume
    filter_upwards [hae] with t ht
    simp only [not_exists] at ht
    let k : ℤ := ⌊t⌋
    have hk1 : (k : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) fun heq ↦
      ht (2 * k) (by push_cast; linarith)
    have hk2 : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
    rcases lt_or_gt_of_ne (show t ≠ k + 1 / 2 from fun heq ↦
        ht (2 * k + 1) (by push_cast; linarith)) with hlt | hgt
    · rw [(triWave_hasDerivAt_even k hk1 hlt).1.deriv]; exact Or.inr rfl
    · rw [(triWave_hasDerivAt_odd k hgt hk2).1.deriv]; simp
  refine ⟨triWave, hmem, ?_⟩
  rintro ⟨k, hk, ℓ, hℓ, a, b, hrep⟩
  let S : Finset (Σ i : Fin k, Fin (ℓ i)) := Finset.univ
  have hSne : S.Nonempty := ⟨⟨⟨0, hk⟩, ⟨0, hℓ ⟨0, hk⟩⟩⟩, Finset.mem_univ _⟩
  let fpair : (Σ i : Fin k, Fin (ℓ i)) → (Σ i : Fin k, Fin (ℓ i)) → ℝ := fun p q ↦
    if a p.1 p.2 = a q.1 q.2 then 0 else |b q.1 q.2 - b p.1 p.2| / |a p.1 p.2 - a q.1 q.2| + 1
  let g : (Σ i : Fin k, Fin (ℓ i)) → ℝ := fun p ↦ S.sup' hSne (fpair p)
  let R : ℝ := S.sup' hSne g
  have hord : ∀ p q : Σ i : Fin k, Fin (ℓ i),
      (∀ x > R, a p.1 p.2 * x + b p.1 p.2 ≤ a q.1 q.2 * x + b q.1 q.2) ∨
      (∀ x > R, a q.1 q.2 * x + b q.1 q.2 ≤ a p.1 p.2 * x + b p.1 p.2) := by
    intro p q
    by_cases ha : a p.1 p.2 = a q.1 q.2
    · by_cases hb : b p.1 p.2 ≤ b q.1 q.2
      · left; intro x _; rw [ha]; linarith
      · right; intro x _; rw [ha]; linarith
    · have hbd : |b q.1 q.2 - b p.1 p.2| / |a p.1 p.2 - a q.1 q.2| + 1 ≤ R := by
        have hq : fpair p q ≤ g p := S.le_sup' (fpair p) (Finset.mem_univ q)
        dsimp only [fpair] at hq
        rw [ite_eq_right_iff.mpr fun h ↦ (ha h).elim] at hq
        exact hq.trans (S.le_sup' g (Finset.mem_univ p))
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · left; intro x hx
        have hdiv : (b p.1 p.2 - b q.1 q.2) / (a q.1 q.2 - a p.1 p.2) ≤
            |b q.1 q.2 - b p.1 p.2| / |a p.1 p.2 - a q.1 q.2| := by
          rw [abs_sub_comm (a p.1 p.2) (a q.1 q.2), abs_of_pos (sub_pos.mpr hlt),
            abs_sub_comm (b q.1 q.2) (b p.1 p.2)]
          exact div_le_div_of_nonneg_right (le_abs_self _) (sub_pos.mpr hlt).le
        have hlt_x : (b p.1 p.2 - b q.1 q.2) / (a q.1 q.2 - a p.1 p.2) < x := by linarith
        nlinarith [(div_lt_iff₀ (sub_pos.mpr hlt)).mp hlt_x]
      · right; intro x hx
        have hdiv : (b q.1 q.2 - b p.1 p.2) / (a p.1 p.2 - a q.1 q.2) ≤
            |b q.1 q.2 - b p.1 p.2| / |a p.1 p.2 - a q.1 q.2| := by
          rw [abs_of_pos (sub_pos.mpr hgt)]
          exact div_le_div_of_nonneg_right (le_abs_self _) (sub_pos.mpr hgt).le
        have hlt_x : (b q.1 q.2 - b p.1 p.2) / (a p.1 p.2 - a q.1 q.2) < x := by linarith
        nlinarith [(div_lt_iff₀ (sub_pos.mpr hgt)).mp hlt_x]
  have hchoose_j : ∀ i : Fin k, ∃ j₀ : Fin (ℓ i), ∀ x > R,
      (Finset.univ : Finset (Fin (ℓ i))).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩)
        (fun j ↦ a i j * x + b i j) = a i j₀ * x + b i j₀ := fun i ↦ by
    obtain ⟨j₀, -, hj₀⟩ := inf'_eq_of_eventually_total Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) (fun j x ↦ a i j * x + b i j) R
      (fun j₁ _ j₂ _ ↦ hord ⟨i, j₁⟩ ⟨i, j₂⟩)
    exact ⟨j₀, hj₀⟩
  choose j_fn hj_fn using hchoose_j
  obtain ⟨i₀, -, hi₀⟩ := sup'_eq_of_eventually_total Finset.univ
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
    (fun i x ↦ a i (j_fn i) * x + b i (j_fn i)) R
    (fun i₁ _ i₂ _ ↦ hord ⟨i₁, j_fn i₁⟩ ⟨i₂, j_fn i₂⟩)
  have hlin : ∀ x > R, triWave x = a i₀ (j_fn i₀) * x + b i₀ (j_fn i₀) := fun x hx ↦ by
    rw [hrep x]
    have hcongr : ((Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ a i j * x + b i j) =
        (Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          fun i ↦ a i (j_fn i) * x + b i (j_fn i) :=
      Finset.sup'_congr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) rfl fun i _ ↦ hj_fn i x hx
    rw [hcongr, hi₀ x hx]
  let n : ℤ := max 0 ⌈R + 1⌉
  have hnR : R < n := by
    have : R + 1 ≤ ⌈R + 1⌉ := Int.le_ceil _
    have : (⌈R + 1⌉ : ℝ) ≤ n := by exact_mod_cast le_max_right 0 ⌈R + 1⌉
    linarith
  have h0 := hlin n hnR
  have h1 := hlin (n + 1 / 2) (by linarith)
  have h2 := hlin (n + 1) (by linarith)
  rw [triWave_eq_at_int] at h0
  rw [triWave_eq_half] at h1
  rw [show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; ring, triWave_eq_at_int] at h2
  push_cast at h2
  linarith

/-! ### 6. Equation `\eqref{eq:limit_jac}` & Theorem `\ref{thm:dynIsometry}` -/

/-- Counterexample to the sign inside `ReLU'` in `\eqref{eq:limit_jac}`:
taking `B = 1`, `b = 0`, `m = 0`, `q = 0`, `x = onesVec 2`, the true Jacobian of
`reluLimitLayer B b m q` at `x` is `+1`, whereas the formula with `ReLU'(Bx + b)` gives `-1`. -/
theorem jacobianMatrix_reluLimitLayer_ne_posSign_formula :
    let B : Mat 2 := 1
    let b : Euc 2 := 0
    let m : Euc 2 → ℝ := fun _ ↦ 0
    let q : Euc 2 → ℝ := fun _ ↦ 0
    let x : Euc 2 := onesVec 2
    DifferentiableAt ℝ (reluLimitLayer B b m q) x ∧
      EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x ≠
        Matrix.vecMulVec (onesVec 2).ofLp (gradient q x).ofLp -
          Matrix.vecMulVec (Bᵀ.toEuclideanLin b).ofLp (gradient m x).ofLp +
          (1 - (2 : ℝ) • (Bᵀ * Matrix.diagonal
            (fun i ↦ if 0 < (B.toEuclideanLin x + b) i then (1 : ℝ) else 0) * B)) := by
  intro B b m q x
  have hne : ∀ i : Fin 2, (-B.toEuclideanLin x - b) i ≠ 0 := fun i ↦ by simp [B, b, x]
  obtain ⟨hdiff, hJ⟩ := jacobianMatrix_reluLimitLayer B b (differentiableAt_const 0)
    (differentiableAt_const 0) hne
  refine ⟨hdiff, ?_⟩
  rw [hJ]
  have hm0 : gradient m x = 0 := by simp [m, gradient]
  have hq0 : gradient q x = 0 := by simp [q, gradient]
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  simp [B, b, x, hm0, hq0] at h00

/-- Counterexample showing `B ∈ O(n)` is indispensable in Theorem `\ref{thm:dynIsometry}`:
for `n = 2`, `Ω = Set.univ`, `B = 2 • 1 ∉ O(2)`, `b = 0`, `m = 0`, `q = 0`, `ε = 1 / 2`, all
stated hypotheses of Theorem `\ref{thm:dynIsometry}` hold, yet at `x = -onesVec 2` the Jacobian of
`reluLimitLayer B b m q` is `-7 • 1`, with singular value `7 ∉ [1/2, 3/2]`. -/
theorem exists_not_mem_orthogonalGroup_reluLimitLayer_singularValue_gt :
    let Ω : Set (Euc 2) := Set.univ
    let B : Mat 2 := (2 : ℝ) • 1
    let b : Euc 2 := 0
    let m : Euc 2 → ℝ := fun _ ↦ 0
    let q : Euc 2 → ℝ := fun _ ↦ 0
    let ε : ℝ := 1 / 2
    let x : Euc 2 := -onesVec 2
    Convex ℝ Ω ∧ IsConnected Ω ∧
      LipschitzOnWith 0 m Ω ∧ LipschitzOnWith 0 q Ω ∧
      0 < ε ∧ (0 : ℝ) * ‖b‖ ≤ ε / 2 ∧ (0 : ℝ) ≤ ε / (2 * Real.sqrt 2) ∧
      B ∉ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      DifferentiableAt ℝ (reluLimitLayer B b m q) x ∧
      (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).singularValue 0 ∉
        Icc (1 - ε) (1 + ε) := by
  intro Ω B b m q ε x
  have hnotB : B ∉ Matrix.orthogonalGroup (Fin 2) ℝ := fun hB ↦ by
    rw [Matrix.mem_orthogonalGroup_iff] at hB
    have h00 := congrFun (congrFun hB 0) 0
    simp [B, Matrix.transpose_smul] at h00
    norm_num at h00
  have hne : ∀ i : Fin 2, (-B.toEuclideanLin x - b) i ≠ 0 := fun i ↦ by simp [B, b, x]
  obtain ⟨hdiff, hJ⟩ := jacobianMatrix_reluLimitLayer B b (differentiableAt_const 0)
    (differentiableAt_const 0) hne
  have hm0 : gradient (fun _ : Euc 2 ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  have hpos : ∀ r : Fin 2, 0 < (-B.toEuclideanLin x - b) r := fun r ↦ by simp [B, b, x]
  have hJ_eq : EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x =
      (-7 : ℝ) • (1 : Mat 2) := by
    dsimp only [m, q]
    rw [hJ, hm0]
    have hdiag : (Matrix.diagonal fun i : Fin 2 ↦
        if 0 < (-B.toEuclideanLin x - b) i then (1 : ℝ) else 0) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
          ite_eq_left_iff.mpr fun h ↦ (h (hpos i)).elim]
      · simp [hij]
    rw [hdiag]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.transpose_smul] <;> norm_num
  have hsv : (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).singularValue 0 = 7 := by
    rw [hJ_eq, Matrix.singularValue_zero_eq_spectralNorm, Matrix.spectralNorm_def]
    have hclm : LinearMap.toContinuousLinearMap ((-7 : ℝ) • (1 : Mat 2)).toEuclideanLin =
        (-7 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2) := by
      ext v i; simp
    rw [hclm, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num),
      ContinuousLinearMap.norm_id, mul_one]
  have hlip0 : LipschitzOnWith 0 (fun _ : Euc 2 ↦ (0 : ℝ)) Ω :=
    (LipschitzWith.const 0).lipschitzOnWith
  refine ⟨convex_univ, isConnected_univ, hlip0, hlip0,
    by norm_num, by norm_num [ε], by dsimp only [ε]; positivity, hnotB, hdiff, ?_⟩
  rw [hsv]
  norm_num [ε]

/-- Counterexample showing `x ∈ interior Ω` (rather than ambient differentiability on a convex
lower-dimensional set `Ω`) is indispensable in Theorem `\ref{thm:dynIsometry}`:
for `Ω = {x : Euc 2 | x 1 = 0}`, `B = 1 ∈ O(2)`, `b = onesVec 2`, `m x = 10 * x 1`, `q = 0`,
`ε = 1 / 2`, `m` and `q` are `0`-Lipschitz on `Ω`, yet at `x = 0 ∈ Ω` `reluLimitLayer` is
differentiable in `ℝ²` with Jacobian spectral norm `≥ 10 > 3/2`. -/
theorem exists_boundary_reluLimitLayer_singularValue_gt :
    let Ω : Set (Euc 2) := {x : Euc 2 | x 1 = 0}
    let B : Mat 2 := 1
    let b : Euc 2 := onesVec 2
    let m : Euc 2 → ℝ := fun x ↦ 10 * x 1
    let q : Euc 2 → ℝ := fun _ ↦ 0
    let ε : ℝ := 1 / 2
    let x : Euc 2 := 0
    B ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Convex ℝ Ω ∧ IsConnected Ω ∧ x ∈ Ω ∧
      LipschitzOnWith 0 m Ω ∧ LipschitzOnWith 0 q Ω ∧
      0 < ε ∧ (0 : ℝ) * ‖b‖ ≤ ε / 2 ∧ (0 : ℝ) ≤ ε / (2 * Real.sqrt 2) ∧
      DifferentiableAt ℝ (reluLimitLayer B b m q) x ∧
      (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).singularValue 0 ∉
        Icc (1 - ε) (1 + ε) := by
  intro Ω B b m q ε x
  let p₁ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hΩ_eq : Ω = (p₁.toLinearMap.ker : Set (Euc 2)) := by
    ext z; simp [Ω, p₁]
  have hΩ_conv : Convex ℝ Ω := hΩ_eq ▸ p₁.toLinearMap.ker.convex
  have hΩ_conn : IsConnected Ω := ⟨⟨0, by simp [Ω]⟩, hΩ_conv.isPreconnected⟩
  have hm_lip : LipschitzOnWith 0 m Ω := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    have hu1 : u 1 = 0 := hu
    have hv1 : v 1 = 0 := hv
    simp [m, hu1, hv1]
  have hm_fd : HasFDerivAt m ((10 : ℝ) • p₁) x :=
    (p₁.hasFDerivAt.const_smul (10 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hm_grad : gradient m x = (10 : ℝ) • EuclideanSpace.single 1 1 := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    convert hm_fd using 1
    ext v
    simp [p₁, InnerProductSpace.toDual_apply_apply, EuclideanSpace.single,
      PiLp.inner_apply, RCLike.inner_apply]
  have hne : ∀ i : Fin 2, (-B.toEuclideanLin x - b) i ≠ 0 := fun i ↦ by simp [B, b, x]
  obtain ⟨hdiff, hJ⟩ := jacobianMatrix_reluLimitLayer B b hm_fd.differentiableAt
    (differentiableAt_const 0) hne
  have hq0 : gradient (fun _ : Euc 2 ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  have hJv : (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).toEuclideanLin
      (EuclideanSpace.single 1 1) 0 = -10 := by
    dsimp only [q]
    rw [hJ, hq0, hm_grad]
    have hdiag0 : (Matrix.diagonal fun i : Fin 2 ↦
        if 0 < (-B.toEuclideanLin x - b) i then (1 : ℝ) else 0) = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [B, b, x]
      · simp [hij]
    rw [hdiag0]
    simp [B, b, Matrix.mulVec_apply, Matrix.vecMulVec_apply, EuclideanSpace.single]
  have hsv_ge :
      10 ≤ (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).singularValue 0 := by
    rw [Matrix.singularValue_zero_eq_spectralNorm]
    let e₁ : Euc 2 := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single]
    have hbound := Matrix.norm_toEuclideanLin_le_spectralNorm
      (EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x) e₁
    rw [he₁, mul_one] at hbound
    have h0le : |((EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).toEuclideanLin e₁) 0| ≤
        ‖(EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).toEuclideanLin e₁‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
        ((EuclideanSpace.jacobianMatrix (reluLimitLayer B b m q) x).toEuclideanLin e₁) 0
    rw [hJv] at h0le
    norm_num at h0le
    exact h0le.trans hbound
  refine ⟨one_mem_orthogonalGroup 2, hΩ_conv, hΩ_conn, by simp [Ω, x], hm_lip,
    (LipschitzWith.const 0).lipschitzOnWith, by norm_num, by norm_num [ε],
    by dsimp only [ε]; positivity, hdiff, ?_⟩
  intro hmem
  dsimp only [ε] at hmem
  linarith [hmem.2, hsv_ge]

/-! ### 7. Approach 1 (`\label{app1}`): ReLU Collapse Onto Hyperplane for `α = 0, L ≥ 2` -/

/-- Counterexample to unguarded Approach 1 (`\label{app1}`) at `α = 0` (`ReLU`) and `L = 2`:
for `n = 2` and `Q = 1 ∈ O(2)`, `sharedLeakyNet 2 0 1` fails `HasPersistentSubspaceOrthogonalityOn`
on `leakyReluActiveDomain 1 0`, because states in `{x | 0 < x 0 ∧ x 1 < 0}` (positive measure in
`leakyReluActiveDomain 1 0`) map after layer 1 into `{x₁ = 0}`, where layer 2 (`ReLU`) is not
differentiable. -/
theorem not_pso_sharedReLUNet_fin_two_on_activeDomain :
    (1 : Mat 2) ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      ¬ HasPersistentSubspaceOrthogonalityOn (sharedLeakyNet 2 0 (1 : Mat 2))
        (leakyReluActiveDomain (1 : Mat 2) 0) := by
  refine ⟨one_mem_orthogonalGroup 2, fun hpso ↦ ?_⟩
  obtain ⟨_, V, hV_ae, _⟩ := hasPersistentSubspaceOrthogonalityOn_iff.mp hpso
  let p₀ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let U : Set (Euc 2) := {x : Euc 2 | 0 < x 0 ∧ x 1 < 0}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const p₀.continuous).inter (isOpen_lt p₁.continuous continuous_const)
  have hU_sub : U ⊆ leakyReluActiveDomain (1 : Mat 2) 0 := fun x hx ↦ by
    rw [mem_leakyReluActiveDomain_iff]
    exact ⟨0, by simpa using hx.1⟩
  have hU_ne : U.Nonempty := ⟨WithLp.toLp 2 ![1, -1], by norm_num [U], by norm_num [U]⟩
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  have hpos_vol : 0 < (volume.restrict (leakyReluActiveDomain (1 : Mat 2) 0)) U := by
    rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr hU_sub]
    exact (volume_ball_pos hr).trans_le (measure_mono hball)
  have hlayer1 := hV_ae 1
  have hmemU : ∀ᵐ x ∂(volume.restrict (leakyReluActiveDomain (1 : Mat 2) 0)), x ∉ U := by
    filter_upwards [hlayer1] with x hx hU_x
    have hdiff : DifferentiableAt ℝ (sharedLeakyNet 2 0 (1 : Mat 2) 1)
        (layerIter (sharedLeakyNet 2 0 (1 : Mat 2)) x (1 : Fin 2).castSucc) := hx.1
    have hiter1 : layerIter (sharedLeakyNet 2 0 (1 : Mat 2)) x (1 : Fin 2).castSucc =
        entrywiseMap Real.relu x := by
      have hc : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
      have hc0 : (0 : Fin 2).castSucc = 0 := rfl
      rw [hc, layerIter_succ, hc0, layerIter_zero, sharedLeakyNet_apply, feedforwardBlock_apply,
        add_zero]
      ext i
      simp
    have hfn : sharedLeakyNet 2 0 (1 : Mat 2) 1 = entrywiseMap Real.relu := by
      ext z i
      simp [sharedLeakyNet_apply, feedforwardBlock_apply]
    rw [hiter1, hfn] at hdiff
    have hcoord1 : ((entrywiseMap Real.relu x) 1) = 0 := by
      rw [entrywiseMap_apply, Real.relu_of_nonpos hU_x.2.le]
    have hcomp1 : DifferentiableAt ℝ
        (fun t : ℝ ↦ p₁ (entrywiseMap Real.relu (entrywiseMap Real.relu x +
          t • EuclideanSpace.single 1 1))) 0 := by
      have hcurve : DifferentiableAt ℝ (fun t : ℝ ↦ entrywiseMap Real.relu x +
          t • EuclideanSpace.single 1 (1 : ℝ)) 0 :=
        (differentiableAt_id.smul_const (EuclideanSpace.single 1 (1 : ℝ))).const_add
          (entrywiseMap Real.relu x)
      have hmid : DifferentiableAt ℝ
          (fun t : ℝ ↦ entrywiseMap Real.relu (entrywiseMap Real.relu x +
            t • EuclideanSpace.single 1 1)) 0 :=
        DifferentiableAt.comp (g := entrywiseMap Real.relu) 0 (by simpa using hdiff) hcurve
      exact p₁.differentiableAt.comp 0 hmid
    have hrelu_eq : (fun t : ℝ ↦ p₁ (entrywiseMap Real.relu (entrywiseMap Real.relu x +
        t • EuclideanSpace.single 1 1))) = Real.relu := by
      ext t
      change (entrywiseMap Real.relu (entrywiseMap Real.relu x +
        t • EuclideanSpace.single 1 1)) 1 = Real.relu t
      rw [entrywiseMap_apply, PiLp.add_apply, hcoord1, zero_add, PiLp.smul_apply, smul_eq_mul]
      simp [EuclideanSpace.single]
    rw [hrelu_eq] at hcomp1
    exact not_differentiableAt_relu_zero hcomp1
  have hzero_vol : (volume.restrict (leakyReluActiveDomain (1 : Mat 2) 0)) U = 0 := by
    rw [ae_iff] at hmemU
    exact measure_mono_null (fun z hz ↦ by simp [hz]) hmemU
  exact hpos_vol.ne' hzero_vol

/-! ### 8. Approach 2 (`\label{app2}`, line 526): Swapped `A_ℓ, B_ℓ` and Missing Transpose -/

/-- Counterexample to the literal block-matrix display at `mainArxiv_new.tex:526`:
for `n = 3, m = 2` (`k = 1`), `A = 1 ∈ O(2)`, `B = rot(π/2) ∈ O(2)`, `b = 0`, and
`x = e₁ = (0, 1, 0)`, `splitOrthogonalLayer (coordBlockEmbed 3 2) (absFeedforwardLayer A B b) x`
has 0th coordinate `+1`, whereas `(blockPad B) (|(blockPad A) x + vecPad b|)` has 0th coordinate
`-1`. -/
theorem exists_splitOrthogonalLayer_coordBlockEmbed_abs_ne_swapped_blockPad :
    let A : Mat 2 := 1
    let B : Mat 2 := Matrix.of ![![0, -1], ![1, 0]]
    let b : Euc 2 := 0
    let x : Euc 3 := EuclideanSpace.single 1 1
    2 ≤ 3 ∧
      A ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      B ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      splitOrthogonalLayer (coordBlockEmbed 3 2) (absFeedforwardLayer A B b) x ≠
        (blockPad (n := 3) B).toEuclideanLin
          (entrywiseMap abs ((blockPad (n := 3) A).toEuclideanLin x + vecPad b)) := by
  intro A B b x
  refine ⟨by omega, one_mem_orthogonalGroup 2, rot90_mem_orthogonalGroup, fun h ↦ ?_⟩
  rw [splitOrthogonalLayer_coordBlockEmbed_abs (by omega : 2 ≤ 3) A B b x] at h
  have h0 := congrArg (fun z : Euc 3 ↦ z 0) h
  simp [A, B, b, x, EuclideanSpace.single, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
  norm_num at h0

end Papers.arxiv_2508_02882
