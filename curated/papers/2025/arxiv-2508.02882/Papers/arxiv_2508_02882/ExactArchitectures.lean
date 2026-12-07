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

public import Papers.arxiv_2508_02882.ExactOrthogonality
public import Mathlib.Basic.Real.Sign

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rotated Skip-Connection Layers and Concrete Orthogonal Architectures

Characterization of partition-gated neural layers with rotated skip connections
(`rotatedFocusMap`) and verification of the three concrete architectural families (`reluStair`,
`modifiedResNetLayer`, `genAbsActivation`, `modifiedFeedforwardLayer`, and half-space sign-gated
`discontinuousSkipLayer`) for Alex Massucco, Davide Murari, and Carola-Bibiane Schönlieb, *Deep
Network Trainability via Persistent Subspace Orthogonality* (`arXiv:2508.02882v1`), proved under
standard Lean axioms.

## Main declarations

* Rotated skip layers: `rotatedFocusMap_eq_ortho_comp_focusMap`,
  `forall_partition_ae_jacobianMatrix_rotatedFocusMap_orthogonal_iff`,
  `forall_partition_ae_jacobianMatrix_rotatedFocusMap_orthogonal_iff_of_nonAffine`.
* Concrete activations & layers: `reluStair_fin_one_zero`, `reluStair_fin_two_eq_hardTanh_add_one`,
  `reluStair_mem_twoSlopePiecewiseAffine`, `ae_jacobianMatrix_modifiedResNetLayer_orthogonal`,
  `genAbsActivation_fin_one_zero`, `genAbsActivation_mem_twoSlopePiecewiseAffine`,
  `ae_jacobianMatrix_modifiedFeedforwardLayer_orthogonal`,
  `residualBlock_zero_neg_two_eq_modifiedResNetLayer`,
  `ae_jacobianMatrix_residualBlock_zero_neg_two_orthogonal`,
  `exists_threeKnot_architectures_ae_orthogonal`, `isAdmissiblePartition_halfspaces`,
  `discontinuousSkipLayer_eq_sign_smul`, `ae_jacobianMatrix_discontinuousSkipLayer_orthogonal`.
* Conditional finite-breakpoint skip-term refinement: `exists_admissibleRefinement_convex_inter`,
  `exists_admissiblePartition_entrywise_affine_of_finiteBreakpoints`,
  `exists_admissibleRefinement_focusMap_of_finiteBreakpoints_fin_one`.

## Source correspondence

* `mainArxiv_new.tex` (`arXiv:2508.02882v1`):
  `\label{co:corollary}`, `\label{app:proofCorollary}`, `\eqref{eq:ReLUk}`, `\eqref{eq:stair}`
  (including the $k = 2$ $\mathrm{HardTanh}$ representation at line 328), `\eqref{eq:generalAbs}`
  (note that for `k = 1` and `knots = ![0]`,
  `genAbsActivation ![0] x = x - 2 * reluStair ![0] x = -|x| ∈ TwoSlopePiecewiseAffine (-1) 1`),
  the discontinuous skip-connection paragraph preceding Subsection 3.1, and the conditional
  finite-breakpoint refinement complementing the Remark following `\label{thm:char_RtoR_fields}`
  (lines 303–305).

## Formalization notes

* `\label{co:corollary}` & `\label{app:proofCorollary}`: as in `\label{thm:char_RtoR_fields}`,
  orthogonality of `rotatedFocusMap` across all admissible partitions also admits sign-flipped
  tying `A = -(B * Oᵀ)` and globally affine pieces; in the factorization display `G_{\Omega_i}(x)
  = O(\ell_i x + O^\top (c_i 1_n) + d_i B^\top \sigma_i(Bx + b))`, pulling `O` out of `c_i 1_n`
  rotates the constant vector shift by `Oᵀ` (which vanishes when `c = 0`); formalized sharply in
  `rotatedFocusMap_eq_ortho_comp_focusMap`,
  `forall_partition_ae_jacobianMatrix_rotatedFocusMap_orthogonal_iff`, and
  `forall_partition_ae_jacobianMatrix_rotatedFocusMap_orthogonal_iff_of_nonAffine`.
* Remark (`mainArxiv_new.tex`, lines 303–305): general piecewise $C^1$ or locally finite piecewise
  affine skips `g_i` need not refine finitely to scalar affine skips (counterexamples in
  `SkipRefinementErrata.lean`); under finite-breakpoint piecewise-affine skips, multidimensional
  refinement yields diagonal-affine cells
  (`exists_admissiblePartition_entrywise_affine_of_finiteBreakpoints`) and 1D refinement reduces
  to `focusMap` (`exists_admissibleRefinement_focusMap_of_finiteBreakpoints_fin_one`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2508_02882

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Mat " n:arg => Matrix (Fin n) (Fin n) ℝ

/-! ### 1. Rotated Skip-Connection Layers (`rotatedFocusMap`) -/

private lemma isAdmissiblePartition_image_linearIsometryEquiv {n N : ℕ}
    (L : Euc n ≃ₗᵢ[ℝ] Euc n) {Ωs : Fin N → Set (Euc n)}
    (hpart : IsAdmissiblePartition Set.univ Ωs) :
    IsAdmissiblePartition Set.univ (fun i ↦ L '' Ωs i) := by
  have hp := isAdmissiblePartition_iff.mp hpart
  have hcoe : (L.toHomeomorph : Euc n → Euc n) = L := L.coe_toHomeomorph
  rw [isAdmissiblePartition_iff]
  refine ⟨isClosed_univ, isConnected_univ, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun z ⟨u, hu, hzu⟩ ⟨v, hv, hzv⟩ ↦
      Set.disjoint_left.mp (hp.2.2.1 hij) hu (L.injective (hzu.trans hzv.symm) ▸ hv)
  · intro i
    exact ⟨subset_univ _, hcoe ▸ L.toHomeomorph.isOpenMap _ (hp.2.2.2.1 i).2.1,
      (hp.2.2.2.1 i).2.2.image L L.continuous.continuousOn⟩
  · ext y
    simp only [mem_univ, mem_iUnion, true_iff]
    have hx : L.symm y ∈ (⋃ i, closure (Ωs i)) := by rw [← hp.2.2.2.2.1]; trivial
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    refine ⟨i, ?_⟩
    have hcl : closure (L '' Ωs i) = L '' closure (Ωs i) := by
      simpa only [hcoe] using (L.toHomeomorph.image_closure (Ωs i)).symm
    rw [hcl]
    exact ⟨L.symm y, hxi, L.apply_symm_apply y⟩
  · intro i
    have hli := hasLipschitzZeroMeasureBoundary_iff.mp (hp.2.2.2.2.2 i)
    rw [hasLipschitzZeroMeasureBoundary_iff]
    refine ⟨fun hn ↦ (hli.1 hn).image L.toAffineIsometryEquiv, ?_⟩
    have hfr : frontier (closure (L '' Ωs i)) = L '' frontier (closure (Ωs i)) := by
      have hcl : closure (L '' Ωs i) = L '' closure (Ωs i) := by
        simpa only [hcoe] using (L.toHomeomorph.image_closure (Ωs i)).symm
      have hfr0 : frontier (L '' closure (Ωs i)) = L '' frontier (closure (Ωs i)) := by
        simpa only [hcoe] using (L.toHomeomorph.image_frontier (closure (Ωs i))).symm
      rw [hcl, hfr0]
    have himg : L '' frontier (closure (Ωs i)) = L.symm ⁻¹' frontier (closure (Ωs i)) := by
      ext z
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ by simpa [← hxz] using hx,
        fun hz ↦ ⟨L.symm z, hz, L.apply_symm_apply z⟩⟩
    rw [hfr, himg,
      ← Measure.map_apply L.symm.continuous.measurable isClosed_frontier.measurableSet,
      L.symm.measurePreserving.map_eq]
    exact hli.2

private lemma rotatedFocusMap_eq_focusMap_comp_ortho {n N : ℕ} {Ωs : Fin N → Set (Euc n)}
    {O A B : Mat n} (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) (b : Euc n)
    (ℓ c d : Fin N → ℝ) (σ : Fin N → ℝ → ℝ) (x : Euc n) :
    let L := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨O, hO⟩
    rotatedFocusMap Ωs O A B b ℓ c d σ x =
      focusMap (fun i ↦ L '' Ωs i) A (B * Oᵀ) b ℓ c d σ (L x) := by
  intro L
  have hOO : Oᵀ * O = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
  have hLx : ∀ z : Euc n, L z = O.toEuclideanLin z := fun z ↦ by
    ext k; simp [L, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  have hBOx : ∀ z : Euc n, (B * Oᵀ).toEuclideanLin (L z) = B.toEuclideanLin z := fun z ↦ by
    rw [hLx z]
    change WithLp.toLp 2 ((B * Oᵀ) *ᵥ (O *ᵥ z.ofLp)) = WithLp.toLp 2 (B *ᵥ z.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hOO, Matrix.mul_one]
  rw [rotatedFocusMap_apply, focusMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : L x ∈ L '' Ωs i ↔ x ∈ Ωs i :=
    ⟨fun ⟨u, hu, hux⟩ ↦ L.injective hux ▸ hu, fun hx ↦ ⟨x, hx, rfl⟩⟩
  by_cases hxi : x ∈ Ωs i
  · rw [indicator_of_mem hxi, indicator_of_mem (hmem.mpr hxi), pieceLayer_apply, hBOx x, hLx x]
  · rw [indicator_of_notMem hxi, indicator_of_notMem (mt hmem.mp hxi)]

/-- Orthogonal factorization of `rotatedFocusMap` when `A = B * Oᵀ`: for `O ∈ O(n)`,
`rotatedFocusMap` equals `O` applied to `focusMap` with cell shifts `Oᵀ (c i • onesVec n)`
(so when `c = 0` it equals `O.toEuclideanLin (focusMap Ωs B B b ℓ 0 d σ x)`). -/
theorem rotatedFocusMap_eq_ortho_comp_focusMap {n N : ℕ} (Ωs : Fin N → Set (Euc n))
    {O A B : Mat n} (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hA : A = B * Oᵀ)
    (b : Euc n) (ℓ c d : Fin N → ℝ) (σ : Fin N → ℝ → ℝ) (x : Euc n) :
    rotatedFocusMap Ωs O A B b ℓ c d σ x =
      O.toEuclideanLin (∑ i, (Ωs i).indicator (fun z ↦ ℓ i • z +
        Oᵀ.toEuclideanLin (c i • onesVec n) +
        d i • Bᵀ.toEuclideanLin (entrywiseMap (σ i) (B.toEuclideanLin z + b))) x) := by
  have hOO1 : O * Oᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
  have hAT : Aᵀ = O * Bᵀ := by rw [hA, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hmul : ∀ w : Euc n, Aᵀ.toEuclideanLin w = O.toEuclideanLin (Bᵀ.toEuclideanLin w) :=
    fun w ↦ by
      rw [hAT]
      change WithLp.toLp 2 ((O * Bᵀ) *ᵥ w.ofLp) = WithLp.toLp 2 (O *ᵥ (Bᵀ *ᵥ w.ofLp))
      rw [Matrix.mulVec_mulVec]
  have hO_inv : ∀ w : Euc n, O.toEuclideanLin (Oᵀ.toEuclideanLin w) = w := fun w ↦ by
    change WithLp.toLp 2 (O *ᵥ (Oᵀ *ᵥ w.ofLp)) = w
    rw [Matrix.mulVec_mulVec, hOO1, Matrix.one_mulVec]
  rw [rotatedFocusMap_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x ∈ Ωs i
  · simp only [indicator_of_mem hxi, map_add, map_smul, hO_inv, hmul]
  · simp [indicator_of_notMem hxi]

/-- Complete necessary and sufficient characterization of `rotatedFocusMap` having orthogonal
Jacobian almost everywhere across all admissible partitions of `ℝⁿ` (`1 ≤ n`), for
`O, A, B ∈ O(n)`, `d i ≠ 0`, and scalar piecewise $C^1$ activations `σ i`. -/
theorem forall_partition_ae_jacobianMatrix_rotatedFocusMap_orthogonal_iff {n N : ℕ}
    (hn : 1 ≤ n) {O A B : Mat n} (b : Euc n) {ℓ : Fin N → ℝ} (c : Fin N → ℝ) {d : Fin N → ℝ}
    {σ : Fin N → ℝ → ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hd : ∀ i, d i ≠ 0) (hσ : ∀ i, IsScalarPiecewiseC1 (σ i)) :
    (∀ Ωs : Fin N → Set (Euc n), IsAdmissiblePartition Set.univ Ωs →
      ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (rotatedFocusMap Ωs O A B b ℓ c d σ) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ) ↔
    ∀ i : Fin N,
      (ℓ i = 0 ∧ σ i ∈ TwoSlopePiecewiseAffine (-1 / d i) (1 / d i)) ∨
      (A = B * Oᵀ ∧ σ i ∈ TwoSlopePiecewiseAffine ((1 - ℓ i) / d i) (-(1 + ℓ i) / d i)) ∨
      (A = -(B * Oᵀ) ∧ σ i ∈ TwoSlopePiecewiseAffine ((ℓ i - 1) / d i) ((ℓ i + 1) / d i)) ∨
      (∃ γ μ : ℝ, (∀ t, σ i t = γ * t + μ) ∧
        ℓ i • (1 : Mat n) + (d i * γ) • (Aᵀ * (B * Oᵀ)) ∈ Matrix.orthogonalGroup (Fin n) ℝ) := by
  let L := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨O, hO⟩
  have hOO1 : O * Oᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
  have hOO2 : Oᵀ * O = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
  have hBO_orth : B * Oᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hBB1 : B * Bᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
    calc (B * Oᵀ) * (B * Oᵀ)ᵀ = B * ((Oᵀ * O) * Bᵀ) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hOO2, Matrix.one_mul, hBB1]
  have hmul_orth_iff : ∀ M : Mat n,
      M * O ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ M ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    fun M ↦ by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      have hlhs : (M * O) * (M * O)ᵀ = M * Mᵀ := by
        calc (M * O) * (M * O)ᵀ = M * (O * Oᵀ) * Mᵀ := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = M * Mᵀ := by rw [hOO1, Matrix.mul_one]
      rw [hlhs]
  have hchain_ae : ∀ (Ωs : Fin N → Set (Euc n)) (hpart : IsAdmissiblePartition Set.univ Ωs),
      (∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (rotatedFocusMap Ωs O A B b ℓ c d σ) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ) ↔
      (∀ᵐ y : Euc n, EuclideanSpace.jacobianMatrix
        (focusMap (fun i ↦ L '' Ωs i) A (B * Oᵀ) b ℓ c d σ) y ∈
        Matrix.orthogonalGroup (Fin n) ℝ) := fun Ωs hpart ↦ by
    set F := focusMap (fun i ↦ L '' Ωs i) A (B * Oᵀ) b ℓ c d σ
    have hG_eq : rotatedFocusMap Ωs O A B b ℓ c d σ = F ∘ L :=
      funext fun x ↦ rotatedFocusMap_eq_focusMap_comp_ortho hO b ℓ c d σ x
    have hF_diff_ae : ∀ᵐ y : Euc n, DifferentiableAt ℝ F y := by
      have hp' :=
        isAdmissiblePartition_iff.mp (isAdmissiblePartition_image_linearIsometryEquiv L hpart)
      have hnull : ∀ᵐ y : Euc n, y ∉ (Set.univ : Set (Euc n)) \ ⋃ i, L '' Ωs i := by
        rw [ae_iff]
        convert
          (isAdmissiblePartition_image_linearIsometryEquiv L hpart).volume_diff_iUnion_eq_zero
          using 2
        ext z; simp
      have hpiece_diff : ∀ i : Fin N, ∀ᵐ y : Euc n,
          DifferentiableAt ℝ (pieceLayer A (B * Oᵀ) b (ℓ i) (c i) (d i) (σ i)) y := fun i ↦ by
        obtain ⟨K, hLip⟩ := (isScalarPiecewiseC1_iff.mp (hσ i)).1
        have hLip_entry : LipschitzWith K (entrywiseMap (n := n) (σ i)) :=
          lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
            rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
              ← Real.sqrt_sq (NNReal.coe_nonneg K), ← Real.sqrt_mul (sq_nonneg (K : ℝ))]
            refine Real.sqrt_le_sqrt ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj : dist (entrywiseMap (σ i) u j) (entrywiseMap (σ i) v j) ≤
                (K : ℝ) * dist (u j) (v j) := by
              simpa only [entrywiseMap_apply] using hLip.dist_le_mul (u j) (v j)
            calc dist (entrywiseMap (σ i) u j) (entrywiseMap (σ i) v j) ^ 2
                ≤ ((K : ℝ) * dist (u j) (v j)) ^ 2 := pow_le_pow_left₀ dist_nonneg hj 2
              _ = (K : ℝ) ^ 2 * dist (u j) (v j) ^ 2 := by ring
        have hLip_aff : LipschitzWith ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B * Oᵀ)‖₊
            (fun y : Euc n ↦ (B * Oᵀ).toEuclideanLin y + b) := by
          have hadd_b : LipschitzWith 1 (fun z : Euc n ↦ z + b) :=
            LipschitzWith.mk_one fun z₁ z₂ ↦ by simp [dist_eq_norm]
          have hfn : (fun y : Euc n ↦ (B * Oᵀ).toEuclideanLin y + b) =
              (fun z : Euc n ↦ z + b) ∘ Matrix.toEuclideanCLM (𝕜 := ℝ) (B * Oᵀ) := by
            ext y k; rw [Function.comp_apply, Matrix.toEuclideanCLM_apply]
          rw [hfn]
          simpa using hadd_b.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (B * Oᵀ)).lipschitzWith
        have hLip_AT : LipschitzWith ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ‖₊
            (fun z : Euc n ↦ Aᵀ.toEuclideanLin z) := by
          have hfn : (fun z : Euc n ↦ Aᵀ.toEuclideanLin z) =
              Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
            ext z k; rw [Matrix.toEuclideanCLM_apply]
          rw [hfn]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ).lipschitzWith
        have hLip_smul1 : LipschitzWith ‖ℓ i‖₊ (fun y : Euc n ↦ ℓ i • y) :=
          lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
            simp [dist_eq_norm, ← smul_sub, norm_smul]
        let K_in : ℝ≥0 := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ‖₊ *
          (K * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B * Oᵀ)‖₊)
        have hcomp_inner : LipschitzWith K_in
            (fun y : Euc n ↦ Aᵀ.toEuclideanLin
              (entrywiseMap (σ i) ((B * Oᵀ).toEuclideanLin y + b))) :=
          hLip_AT.comp (hLip_entry.comp hLip_aff)
        have hLip_smul2 : LipschitzWith (‖d i‖₊ * K_in)
            (fun y : Euc n ↦ d i • Aᵀ.toEuclideanLin
              (entrywiseMap (σ i) ((B * Oᵀ).toEuclideanLin y + b))) :=
          lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
            have hcu := hcomp_inner.dist_le_mul u v
            rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, NNReal.coe_mul,
              coe_nnNorm, Real.norm_eq_abs, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (by simpa only [dist_eq_norm] using hcu) (abs_nonneg _)
        have hKp := (hLip_smul1.add (LipschitzWith.const (c i • onesVec n))).add hLip_smul2
        rw [← pieceLayer_def] at hKp
        exact LipschitzWith.ae_differentiableAt hKp
      filter_upwards [ae_all_iff.mpr hpiece_diff, hnull] with y hy hnot
      obtain ⟨i, hyi⟩ := mem_iUnion.mp (by by_contra h; exact hnot ⟨trivial, h⟩)
      have hev : F =ᶠ[𝓝 y] pieceLayer A (B * Oᵀ) b (ℓ i) (c i) (d i) (σ i) := by
        filter_upwards [((hp'.2.2.2.1 i).2.1).mem_nhds hyi] with z hz
        dsimp only [F]
        rw [focusMap_apply, Finset.sum_eq_single i]
        · exact indicator_of_mem hz _
        · intro j _ hji
          exact indicator_of_notMem (Disjoint.notMem_of_mem_left (hp'.2.2.1 hji.symm) hz) _
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      exact (hy i).congr_of_eventuallyEq hev
    have hJ_comp : ∀ x : Euc n, DifferentiableAt ℝ F (L x) →
        EuclideanSpace.jacobianMatrix (F ∘ L) x = EuclideanSpace.jacobianMatrix F (L x) * O := by
      intro x hFd
      have hL_fderiv : HasFDerivAt L (Matrix.toEuclideanCLM (𝕜 := ℝ) O) x := by
        have hfn : (L : Euc n → Euc n) = Matrix.toEuclideanCLM (𝕜 := ℝ) O := by
          ext z k
          simp [L, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanCLM_apply]
        rw [hfn]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) O).hasFDerivAt
      have hcomp := hFd.hasFDerivAt.comp x hL_fderiv
      refine hcomp.jacobianMatrix_eq fun v ↦ ?_
      rw [ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply,
        ← EuclideanSpace.toEuclideanLin_jacobianMatrix F (L x)]
      change WithLp.toLp 2 (EuclideanSpace.jacobianMatrix F (L x) *ᵥ (O *ᵥ v.ofLp)) =
        WithLp.toLp 2 ((EuclideanSpace.jacobianMatrix F (L x) * O) *ᵥ v.ofLp)
      rw [Matrix.mulVec_mulVec]
    rw [hG_eq]
    constructor
    · intro hG
      have hGL : ∀ᵐ y : Euc n,
          EuclideanSpace.jacobianMatrix (F ∘ L) (L.symm y) ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
        L.symm.measurePreserving.quasiMeasurePreserving.ae hG
      filter_upwards [hGL, hF_diff_ae] with y hy hFd
      have hLy : L (L.symm y) = y := L.apply_symm_apply y
      rw [hJ_comp (L.symm y) (by rwa [hLy]), hLy, hmul_orth_iff] at hy
      exact hy
    · intro hF
      filter_upwards [L.measurePreserving.quasiMeasurePreserving.ae hF,
        L.measurePreserving.quasiMeasurePreserving.ae hF_diff_ae] with x hx hFd
      rw [hJ_comp x hFd, hmul_orth_iff]
      exact hx
  rw [← forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff hn b c hA hBO_orth hd hσ]
  constructor
  · intro hall Ωs' hpart'
    have hpre := isAdmissiblePartition_image_linearIsometryEquiv L.symm hpart'
    have himg_eq : (fun i ↦ L '' (L.symm '' Ωs' i)) = Ωs' := by
      ext i y; simp [L.apply_symm_apply]
    have h1 := (hchain_ae (fun i ↦ L.symm '' Ωs' i) hpre).mp (hall _ hpre)
    rwa [himg_eq] at h1
  · intro hall Ωs hpart
    exact (hchain_ae Ωs hpart).mpr
      (hall _ (isAdmissiblePartition_image_linearIsometryEquiv L hpart))

/-- Non-affine skip-connection corollary for `rotatedFocusMap`: when at least one cell has
`ℓ i₀ ≠ 0` and non-affine `σ i₀`, orthogonal Jacobian a.e. across all admissible partitions holds
if and only if either `A = B * Oᵀ` with `σ i ∈ L((1 - ℓ_i)/d_i, -(1 + ℓ_i)/d_i)` for all `i`, or
`A = -(B * Oᵀ)` with `σ i ∈ L((ℓ_i - 1)/d_i, (ℓ_i + 1)/d_i)` for all `i`. -/
theorem forall_partition_ae_jacobianMatrix_rotatedFocusMap_orthogonal_iff_of_nonAffine
    {n N : ℕ} (hn : 1 ≤ n) {O A B : Mat n} (b : Euc n) {ℓ : Fin N → ℝ} (c : Fin N → ℝ)
    {d : Fin N → ℝ} {σ : Fin N → ℝ → ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hd : ∀ i, d i ≠ 0) (hσ : ∀ i, IsScalarPiecewiseC1 (σ i))
    (hnonaff : ∃ i₀ : Fin N, ℓ i₀ ≠ 0 ∧ ¬ ∃ γ μ : ℝ, ∀ t, σ i₀ t = γ * t + μ) :
    (∀ Ωs : Fin N → Set (Euc n), IsAdmissiblePartition Set.univ Ωs →
      ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (rotatedFocusMap Ωs O A B b ℓ c d σ) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ) ↔
    (A = B * Oᵀ ∧ ∀ i, σ i ∈ TwoSlopePiecewiseAffine ((1 - ℓ i) / d i) (-(1 + ℓ i) / d i)) ∨
    (A = -(B * Oᵀ) ∧ ∀ i, σ i ∈ TwoSlopePiecewiseAffine ((ℓ i - 1) / d i) ((ℓ i + 1) / d i)) := by
  have hOO2 : Oᵀ * O = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
  have hBO_orth : B * Oᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hBB1 : B * Bᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
    calc (B * Oᵀ) * (B * Oᵀ)ᵀ = B * ((Oᵀ * O) * Bᵀ) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hOO2, Matrix.one_mul, hBB1]
  rw [forall_partition_ae_jacobianMatrix_rotatedFocusMap_orthogonal_iff hn b c hO hA hB hd hσ,
    ← forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff hn b c hA hBO_orth hd hσ,
    forall_partition_ae_jacobianMatrix_focusMap_orthogonal_iff_of_nonAffine hn b c hA hBO_orth
      hd hσ hnonaff]

/-! ### 2. Alternating ReLU Staircase, Modified ResNet, and Generalized Sawtooth Feedforward -/

/-- For a single knot at `0`, `reluStair ![0]` coincides with `Real.relu`. -/
theorem reluStair_fin_one_zero : reluStair ![0] = Real.relu := by
  ext x; simp [reluStair_apply]

private lemma alternating_ones_sum_mem (m : ℕ) :
    (∑ j ∈ Finset.range m, (-1 : ℝ) ^ j) ∈ ({0, 1} : Set ℝ) := by
  have heven : ∀ q : ℕ, ∑ j ∈ Finset.range (2 * q), (-1 : ℝ) ^ j = 0 := by
    intro q; induction q with
    | zero => simp
    | succ q ihq =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihq]
      have h1 : (-1 : ℝ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_succ, h1]; ring
      linarith
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rw [heven q]; exact Or.inl rfl
  · rw [Finset.sum_range_succ, heven q]
    have h1 : (-1 : ℝ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
    rw [h1, zero_add]; exact Or.inr (mem_singleton_iff.mpr rfl)

private lemma reluStair_eq_affine_on_interval {k : ℕ} {knots : Fin k → ℝ}
    (hmono : StrictMono knots) (U : Set ℝ)
    (hU : ∀ i : Fin k, (∀ s ∈ U, s < knots i) ∨ (∀ s ∈ U, knots i < s)) :
    ∃ a ∈ ({0, 1} : Set ℝ), ∃ c : ℝ, ∀ s ∈ U, reluStair knots s = a * s + c := by
  by_cases hUne : U.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hUne
    let S : Finset (Fin k) := Finset.univ.filter fun i ↦ knots i < s₀
    have hS_iff : ∀ (i : Fin k) (s : ℝ), s ∈ U → (i ∈ S ↔ knots i < s) := fun i s hs ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hU i with hlt | hgt
      · exact ⟨fun h ↦ (lt_asymm h (hlt s₀ hs₀)).elim, fun h ↦ (lt_asymm h (hlt s hs)).elim⟩
      · exact ⟨fun _ ↦ hgt s hs, fun _ ↦ hgt s₀ hs₀⟩
    have hS_down : ∀ (i j : Fin k), j ∈ S → i.1 ≤ j.1 → i ∈ S := fun i j hj hij ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hmono.monotone hij).trans_lt hj
    have hS_eq : ∃ m ≤ k, ∀ i : Fin k, i ∈ S ↔ i.1 < m := by
      by_cases hSemp : S.Nonempty
      · let j_max := S.max' hSemp
        refine ⟨j_max.1 + 1, j_max.2, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ hS_down i j_max
          (Finset.max'_mem S hSemp) (Nat.lt_succ_iff.mp hi)⟩⟩
        exact Nat.lt_succ_iff.mpr (Fin.le_def.mp (Finset.le_max' S i hi))
      · refine ⟨0, Nat.zero_le k, fun i ↦ ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty.mp hSemp]; simp
    obtain ⟨m, hmk, hmS⟩ := hS_eq
    have ha_eq : (∑ i ∈ S, (-1 : ℝ) ^ (i : ℕ)) = ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j := by
      refine Finset.sum_bij (fun (i : Fin k) _ ↦ i.1)
        (fun i hi ↦ Finset.mem_range.mpr ((hmS i).mp hi))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hmk⟩,
          (hmS _).mpr (Finset.mem_range.mp hj), rfl⟩)
        (fun _ _ ↦ rfl)
    refine ⟨∑ j ∈ Finset.range m, (-1 : ℝ) ^ j, alternating_ones_sum_mem m,
      -(∑ i ∈ S, (-1 : ℝ) ^ (i : ℕ) * knots i), fun s hs ↦ ?_⟩
    rw [reluStair_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ S)]
    have hfilter_S : Finset.univ.filter (fun i ↦ i ∈ S) = S := by ext i; simp
    rw [hfilter_S]
    have hsum1 : ∑ i ∈ S, (-1 : ℝ) ^ (i : ℕ) * Real.relu (s - knots i) =
        (∑ i ∈ S, (-1 : ℝ) ^ (i : ℕ)) * s - ∑ i ∈ S, (-1 : ℝ) ^ (i : ℕ) * knots i := by
      trans ∑ i ∈ S, ((-1 : ℝ) ^ (i : ℕ) * s - (-1 : ℝ) ^ (i : ℕ) * knots i)
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hpos : 0 ≤ s - knots i := sub_nonneg.mpr ((hS_iff i s hs).mp hi).le
        rw [Real.relu_of_nonneg hpos]; ring
      · rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum2 : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S),
        (-1 : ℝ) ^ (i : ℕ) * Real.relu (s - knots i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hneg : s - knots i ≤ 0 := by
        rcases hU i with hlt | hgt
        · exact sub_nonpos.mpr (hlt s hs).le
        · exact (hi ((hS_iff i s hs).mpr (hgt s hs))).elim
      rw [Real.relu_of_nonpos hneg, mul_zero]
    rw [hsum1, hsum2, add_zero, ha_eq]; ring
  · exact ⟨0, Or.inl rfl, 0, fun s hs ↦ (hUne ⟨s, hs⟩).elim⟩

private lemma reluStair_lipschitz {k : ℕ} (knots : Fin k → ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (reluStair knots) := by
  have hrelu_lip : LipschitzWith 1 Real.relu := by
    rw [funext Real.relu_def]; exact LipschitzWith.id.const_max 0
  have hterm : ∀ i : Fin k,
      LipschitzWith 1 (fun x : ℝ ↦ (-1 : ℝ) ^ (i : ℕ) * Real.relu (x - knots i)) := fun i ↦
    LipschitzWith.mk_one fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul]
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right] using
        hrelu_lip.dist_le_mul (x - knots i) (y - knots i)
  have hind : ∀ s : Finset (Fin k), ∃ L_s : ℝ≥0,
      LipschitzWith L_s (fun x : ℝ ↦ ∑ i ∈ s, (-1 : ℝ) ^ (i : ℕ) * Real.relu (x - knots i)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨0, ?_⟩
      simpa only [Finset.sum_empty] using LipschitzWith.const (0 : ℝ)
    | cons a s has ih =>
      obtain ⟨L_s, hL_s⟩ := ih
      refine ⟨1 + L_s, ?_⟩
      have hfn : (fun x : ℝ ↦ ∑ i ∈ Finset.cons a s has,
          (-1 : ℝ) ^ (i : ℕ) * Real.relu (x - knots i)) =
          fun x ↦ (-1 : ℝ) ^ (a : ℕ) * Real.relu (x - knots a) +
            ∑ i ∈ s, (-1 : ℝ) ^ (i : ℕ) * Real.relu (x - knots i) :=
        funext fun x ↦ Finset.sum_cons has
      rw [hfn]
      exact (hterm a).add hL_s
  obtain ⟨L_u, hL_u⟩ := hind Finset.univ
  exact ⟨L_u, by simpa only [reluStair_def] using hL_u⟩

/-- For strictly increasing `knots`, the alternating ReLU staircase `reluStair knots` belongs to
`TwoSlopePiecewiseAffine 0 1` (`\mathcal{L}(0, 1)`). -/
theorem reluStair_mem_twoSlopePiecewiseAffine {k : ℕ} {knots : Fin k → ℝ}
    (hmono : StrictMono knots) :
    reluStair knots ∈ TwoSlopePiecewiseAffine 0 1 := by
  let Kset : Set ℝ := Set.range knots
  have hK_fin : Kset.Finite := Set.finite_range knots
  have hK_closed : IsClosed Kset := hK_fin.isClosed
  have hcomp_interval : ∀ U : Set ℝ, IsPreconnected U → Disjoint U Kset →
      ∀ i : Fin k, (∀ s ∈ U, s < knots i) ∨ (∀ s ∈ U, knots i < s) := by
    intro U hUp hdisj i
    by_contra hboth; push Not at hboth
    obtain ⟨⟨s₁, hs₁, hge⟩, ⟨s₂, hs₂, hle⟩⟩ := hboth
    have hs₁_ne : s₁ ≠ knots i := fun heq ↦ Set.disjoint_left.mp hdisj hs₁ ⟨i, heq.symm⟩
    have hs₂_ne : s₂ ≠ knots i := fun heq ↦ Set.disjoint_left.mp hdisj hs₂ ⟨i, heq.symm⟩
    have hgt : knots i < s₁ := lt_of_le_of_ne hge hs₁_ne.symm
    have hlt : s₂ < knots i := lt_of_le_of_ne hle hs₂_ne
    obtain ⟨w, hwU, hw1, hw2⟩ := hUp (Iio (knots i)) (Ioi (knots i)) isOpen_Iio isOpen_Ioi
      (fun z hz ↦ by
        have hzne : z ≠ knots i := fun heq ↦ Set.disjoint_left.mp hdisj hz ⟨i, heq.symm⟩
        exact lt_or_gt_of_ne hzne)
      ⟨s₂, hs₂, hlt⟩ ⟨s₁, hs₁, hgt⟩
    exact lt_asymm hw1 hw2
  have hdiff_outside : ∀ t ∉ Kset,
      ∃ a ∈ ({0, 1} : Set ℝ), ∃ c : ℝ,
        (∀ᶠ s in 𝓝 t, reluStair knots s = a * s + c) ∧
        HasDerivAt (reluStair knots) a t := by
    intro t ht
    let U := connectedComponentIn Ksetᶜ t
    have hUo : IsOpen U := hK_closed.isOpen_compl.connectedComponentIn
    have hUc : IsConnected U := isConnected_connectedComponentIn_iff.mpr ht
    have hdisj : Disjoint U Kset :=
      Set.disjoint_left.mpr fun s hsU hsK ↦ (connectedComponentIn_subset _ _ hsU) hsK
    obtain ⟨a, ha, c, hac⟩ :=
      reluStair_eq_affine_on_interval hmono U (hcomp_interval U hUc.2 hdisj)
    have hev : reluStair knots =ᶠ[𝓝 t] fun s ↦ a * s + c :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds (mem_connectedComponentIn ht), hac⟩
    have hda : HasDerivAt (fun s : ℝ ↦ a * s + c) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).add_const c
    exact ⟨a, ha, c, hev, hda.congr_of_eventuallyEq hev⟩
  have hnonDiff_sub : scalarNonDiffSet (reluStair knots) ⊆ Kset := fun t ht ↦ by
    by_contra htK
    obtain ⟨a, _, _, _, hda⟩ := hdiff_outside t htK
    exact (mem_scalarNonDiffSet_iff.mp ht) hda.differentiableAt
  have hnonDiff_eq : scalarNonDiffSet (reluStair knots) = Kset := by
    refine Subset.antisymm hnonDiff_sub ?_
    rintro _ ⟨i, rfl⟩
    rw [mem_scalarNonDiffSet_iff]
    intro hdiff_i
    have hother_diff : DifferentiableAt ℝ
        (fun x ↦ ∑ j ∈ Finset.univ.erase i, (-1 : ℝ) ^ (j : ℕ) * Real.relu (x - knots j))
        (knots i) := by
      refine DifferentiableAt.fun_sum fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      rcases lt_or_gt_of_ne (hmono.injective.ne hji) with hlt | hgt
      · have hev : (fun x ↦ (-1 : ℝ) ^ (j : ℕ) * Real.relu (x - knots j)) =ᶠ[𝓝 (knots i)]
            fun x ↦ (-1 : ℝ) ^ (j : ℕ) * (x - knots j) := by
          filter_upwards [isOpen_Ioi.mem_nhds hlt] with x hx
          rw [Real.relu_of_nonneg (sub_nonneg.mpr (le_of_lt hx))]
        exact (((differentiableAt_id.sub_const (knots j)).const_mul _)).congr_of_eventuallyEq hev
      · have hev : (fun x ↦ (-1 : ℝ) ^ (j : ℕ) * Real.relu (x - knots j)) =ᶠ[𝓝 (knots i)]
            fun _ ↦ 0 := by
          filter_upwards [isOpen_Iio.mem_nhds hgt] with x hx
          rw [Real.relu_of_nonpos (sub_nonpos.mpr (le_of_lt hx)), mul_zero]
        exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
    have hterm_diff : DifferentiableAt ℝ
        (fun x ↦ (-1 : ℝ) ^ (i : ℕ) * Real.relu (x - knots i)) (knots i) := by
      have hsub := hdiff_i.sub hother_diff
      refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp
      rw [reluStair_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have hrelu_diff : DifferentiableAt ℝ (fun x ↦ Real.relu (x - knots i)) (knots i) := by
      have hmul := hterm_diff.const_mul ((-1 : ℝ) ^ (i : ℕ))
      refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp
      have hsq : ((-1 : ℝ) ^ (i : ℕ)) * ((-1 : ℝ) ^ (i : ℕ)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc Real.relu (x - knots i)
          = ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) * Real.relu (x - knots i) := by
            rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (i : ℕ) * Real.relu (x - knots i)) := by ring
    have hright : HasDerivWithinAt (fun x ↦ Real.relu (x - knots i)) 1 (Ici (knots i))
        (knots i) := by
      have h1 : HasDerivWithinAt (fun x : ℝ ↦ x - knots i) 1 (Ici (knots i)) (knots i) :=
        (hasDerivAt_id (knots i)).sub_const (knots i) |>.hasDerivWithinAt
      refine h1.congr (fun x hx ↦ ?_) (by simp)
      exact Real.relu_of_nonneg (sub_nonneg.mpr hx)
    have hleft : HasDerivWithinAt (fun x ↦ Real.relu (x - knots i)) 0 (Iic (knots i))
        (knots i) := by
      have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Iic (knots i)) (knots i) :=
        hasDerivWithinAt_const (knots i) (Iic (knots i)) 0
      refine h0.congr (fun x hx ↦ ?_) (by simp)
      exact Real.relu_of_nonpos (sub_nonpos.mpr hx)
    have heq1 : deriv (fun x ↦ Real.relu (x - knots i)) (knots i) = 1 :=
      (uniqueDiffWithinAt_Ici (knots i)).eq_deriv _ hrelu_diff.hasDerivAt.hasDerivWithinAt hright
    have heq0 : deriv (fun x ↦ Real.relu (x - knots i)) (knots i) = 0 :=
      (uniqueDiffWithinAt_Iic (knots i)).eq_deriv _ hrelu_diff.hasDerivAt.hasDerivWithinAt hleft
    linarith
  obtain ⟨L_k, hLk⟩ := reluStair_lipschitz knots
  have hpc1 : IsScalarPiecewiseC1 (reluStair knots) := by
    rw [isScalarPiecewiseC1_iff, hnonDiff_eq]
    refine ⟨⟨L_k, hLk⟩, hK_closed, fun t ht ↦ ?_, fun K _ ↦ ?_⟩
    · set U := connectedComponentIn Ksetᶜ t
      have hUc : IsConnected U := isConnected_connectedComponentIn_iff.mpr ht
      have hdisj : Disjoint U Kset :=
        Set.disjoint_left.mpr fun s hsU hsK ↦ (connectedComponentIn_subset _ _ hsU) hsK
      obtain ⟨a, _, c, hac⟩ :=
        reluStair_eq_affine_on_interval hmono U (hcomp_interval U hUc.2 hdisj)
      exact ((contDiff_id.const_smul a).add contDiff_const).contDiffOn.congr fun s hs ↦ by
        simpa [smul_eq_mul] using hac s hs
    · refine Set.Finite.subset ?_ (fun C hC ↦ hC.1)
      classical
      let signProfile : Set ℝ → (Fin k → Bool) := fun C i ↦ decide (∃ s ∈ C, knots i < s)
      have hinj_prof : Set.InjOn signProfile (connectedComponentIn Ksetᶜ '' Ksetᶜ) := by
        rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hprof
        set U₁ := connectedComponentIn Ksetᶜ t₁
        set U₂ := connectedComponentIn Ksetᶜ t₂
        have hU1c : IsConnected U₁ := isConnected_connectedComponentIn_iff.mpr ht₁
        have hU2c : IsConnected U₂ := isConnected_connectedComponentIn_iff.mpr ht₂
        have hdisj1 : Disjoint U₁ Kset :=
          Set.disjoint_left.mpr fun s hsU hsK ↦ (connectedComponentIn_subset _ _ hsU) hsK
        have hdisj2 : Disjoint U₂ Kset :=
          Set.disjoint_left.mpr fun s hsU hsK ↦ (connectedComponentIn_subset _ _ hsU) hsK
        have hU12_conn : IsPreconnected (Icc (min t₁ t₂) (max t₁ t₂)) := isPreconnected_Icc
        have hsub_compl : Icc (min t₁ t₂) (max t₁ t₂) ⊆ Ksetᶜ := by
          intro z ⟨hz1, hz2⟩ ⟨i, hzi⟩
          subst hzi
          have hi1 := hcomp_interval U₁ hU1c.2 hdisj1 i
          have hi2 := hcomp_interval U₂ hU2c.2 hdisj2 i
          have hpi : (∃ s ∈ U₁, knots i < s) ↔ (∃ s ∈ U₂, knots i < s) :=
            decide_eq_decide.mp (congrFun hprof i)
          rcases hi1 with hlt1 | hgt1
          · have hfalse1 : ¬ ∃ s ∈ U₁, knots i < s := by
              rintro ⟨s, hs, hks⟩; exact lt_asymm hks (hlt1 s hs)
            have hfalse2 : ¬ ∃ s ∈ U₂, knots i < s := mt hpi.mpr hfalse1
            rcases hi2 with hlt2 | hgt2
            · have hmax : max t₁ t₂ < knots i :=
                max_lt (hlt1 t₁ (mem_connectedComponentIn ht₁))
                  (hlt2 t₂ (mem_connectedComponentIn ht₂))
              linarith
            · exact hfalse2
                ⟨t₂, mem_connectedComponentIn ht₂, hgt2 t₂ (mem_connectedComponentIn ht₂)⟩
          · have htrue1 : ∃ s ∈ U₁, knots i < s :=
              ⟨t₁, mem_connectedComponentIn ht₁, hgt1 t₁ (mem_connectedComponentIn ht₁)⟩
            obtain ⟨s₂, hs₂, hks₂⟩ := hpi.mp htrue1
            rcases hi2 with hlt2 | hgt2
            · exact lt_asymm hks₂ (hlt2 s₂ hs₂)
            · have hmin : knots i < min t₁ t₂ :=
                lt_min (hgt1 t₁ (mem_connectedComponentIn ht₁))
                  (hgt2 t₂ (mem_connectedComponentIn ht₂))
              linarith
        have ht1_mem : t₁ ∈ Icc (min t₁ t₂) (max t₁ t₂) := ⟨min_le_left _ _, le_max_left _ _⟩
        have ht2_mem : t₂ ∈ Icc (min t₁ t₂) (max t₁ t₂) := ⟨min_le_right _ _, le_max_right _ _⟩
        have ht2_in_U1 : t₂ ∈ connectedComponentIn Ksetᶜ t₁ :=
          hU12_conn.subset_connectedComponentIn ht1_mem hsub_compl ht2_mem
        exact connectedComponentIn_eq ht2_in_U1
      exact Set.Finite.of_injOn (fun C _ ↦ Set.mem_univ _) hinj_prof Set.finite_univ
  have hae_K : ∀ᵐ t : ℝ, t ∉ Kset := by
    rw [ae_iff]; simpa using hK_fin.measure_zero volume
  have hae_slope : ∀ᵐ t : ℝ, deriv (reluStair knots) t ∈ ({0, 1} : Set ℝ) := by
    filter_upwards [hae_K] with t ht
    obtain ⟨a, ha, _, _, hda⟩ := hdiff_outside t ht
    rwa [hda.deriv]
  rw [mem_twoSlopePiecewiseAffine_iff]
  refine ⟨hae_slope, isScalarPiecewiseAffine_iff.mpr ⟨hpc1, fun t ht ↦ ?_⟩, hLk.continuous⟩
  rw [hnonDiff_eq] at ht ⊢
  set U := connectedComponentIn Ksetᶜ t
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.mpr ht
  have hdisj : Disjoint U Kset :=
    Set.disjoint_left.mpr fun s hsU hsK ↦ (connectedComponentIn_subset _ _ hsU) hsK
  obtain ⟨a, _, c, hac⟩ :=
    reluStair_eq_affine_on_interval hmono U (hcomp_interval U hUc.2 hdisj)
  exact ⟨a, c, hac⟩

/-- For orthogonal `B ∈ O(n)` and strictly increasing `knots`, `modifiedResNetLayer B b knots` has
orthogonal Jacobian almost everywhere on `ℝⁿ`. -/
theorem ae_jacobianMatrix_modifiedResNetLayer_orthogonal {n k : ℕ} {B : Mat n} (b : Euc n)
    {knots : Fin k → ℝ} (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hmono : StrictMono knots) :
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (modifiedResNetLayer B b knots) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  have heq : modifiedResNetLayer B b knots =
      focusMap (fun _ : Fin 1 ↦ Set.univ) B B b (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -2)
        (fun _ ↦ reluStair knots) := by
    ext x j; simp [modifiedResNetLayer_apply, focusMap_apply, pieceLayer_apply, sub_eq_add_neg]
  rw [heq]
  refine ae_jacobianMatrix_focusMap_orthogonal_of_case_two (isAdmissiblePartition_univ_fin_one n)
    b (fun _ ↦ 0) hB rfl (fun _ ↦ by norm_num) fun _ ↦ ?_
  have h1 : ((1 : ℝ) - 1) / (-2) = 0 := by norm_num
  have h2 : -((1 : ℝ) + 1) / (-2) = 1 := by norm_num
  rw [h1, h2]
  exact reluStair_mem_twoSlopePiecewiseAffine hmono

/-- For a single knot at `0`, `genAbsActivation ![0] x = -|x|`. -/
theorem genAbsActivation_fin_one_zero (x : ℝ) : genAbsActivation ![0] x = -|x| := by
  rw [genAbsActivation_apply, reluStair_fin_one_zero]
  rcases le_total 0 x with hx | hx
  · rw [Real.relu_of_nonneg hx, abs_of_nonneg hx]; ring
  · rw [Real.relu_of_nonpos hx, abs_of_nonpos hx]; ring

/-- For strictly increasing `knots`, `genAbsActivation knots` belongs to
`TwoSlopePiecewiseAffine (-1) 1` (`\mathcal{L}(-1, 1)`). -/
theorem genAbsActivation_mem_twoSlopePiecewiseAffine {k : ℕ} {knots : Fin k → ℝ}
    (hmono : StrictMono knots) :
    genAbsActivation knots ∈ TwoSlopePiecewiseAffine (-1) 1 := by
  have hst := mem_twoSlopePiecewiseAffine_iff.mp (reluStair_mem_twoSlopePiecewiseAffine hmono)
  have hspa := isScalarPiecewiseAffine_iff.mp hst.2.1
  have hspc1 := isScalarPiecewiseC1_iff.mp hspa.1
  obtain ⟨L_k, hLk⟩ := hspc1.1
  have hnonDiff_eq : scalarNonDiffSet (genAbsActivation knots) =
      scalarNonDiffSet (reluStair knots) := by
    ext t; simp only [mem_scalarNonDiffSet_iff, not_iff_not]
    constructor
    · intro hd
      have hsub := differentiableAt_id.sub hd
      refine (hsub.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp; rw [genAbsActivation_apply]; ring
    · intro hd
      rw [genAbsActivation_def]
      exact differentiableAt_id.sub (hd.const_mul 2)
  have hLip_gen : LipschitzWith (1 + 2 * L_k) (genAbsActivation knots) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      rw [genAbsActivation_apply, genAbsActivation_apply, Real.dist_eq, Real.dist_eq]
      have hk := hLk.dist_le_mul x y
      rw [Real.dist_eq, Real.dist_eq] at hk
      push_cast
      have htri : |(x - 2 * reluStair knots x) - (y - 2 * reluStair knots y)| ≤
          |x - y| + 2 * |reluStair knots x - reluStair knots y| := by
        calc |(x - 2 * reluStair knots x) - (y - 2 * reluStair knots y)|
            = |(x - y) + (-2) * (reluStair knots x - reluStair knots y)| := by ring_nf
          _ ≤ |x - y| + |(-2) * (reluStair knots x - reluStair knots y)| := abs_add_le _ _
          _ = |x - y| + 2 * |reluStair knots x - reluStair knots y| := by
            rw [abs_mul]; norm_num
      linarith
  have hpc1_gen : IsScalarPiecewiseC1 (genAbsActivation knots) := by
    rw [isScalarPiecewiseC1_iff, hnonDiff_eq]
    refine ⟨⟨1 + 2 * L_k, hLip_gen⟩, hspc1.2.1, fun t ht ↦ ?_, hspc1.2.2.2⟩
    rw [genAbsActivation_def]
    exact contDiffOn_id.sub ((hspc1.2.2.1 t ht).const_smul (2 : ℝ))
  have hae_diff : ∀ᵐ t : ℝ, DifferentiableAt ℝ (reluStair knots) t :=
    LipschitzWith.ae_differentiableAt hLk
  have hae_slope : ∀ᵐ t : ℝ, deriv (genAbsActivation knots) t ∈ ({-1, 1} : Set ℝ) := by
    filter_upwards [hst.1, hae_diff] with t hslope hdiff
    have hder : HasDerivAt (genAbsActivation knots) (1 - 2 * deriv (reluStair knots) t) t := by
      rw [genAbsActivation_def]
      exact (hasDerivAt_id t).sub (hdiff.hasDerivAt.const_mul 2)
    rw [hder.deriv]
    rcases hslope with h0 | h1
    · rw [h0]; exact Or.inr (mem_singleton_iff.mpr (by norm_num))
    · rw [mem_singleton_iff.mp h1]; exact Or.inl (by norm_num)
  rw [mem_twoSlopePiecewiseAffine_iff]
  refine ⟨hae_slope, isScalarPiecewiseAffine_iff.mpr ⟨hpc1_gen, fun t ht ↦ ?_⟩,
    hLip_gen.continuous⟩
  rw [hnonDiff_eq] at ht ⊢
  obtain ⟨a, c, hac⟩ := hspa.2 t ht
  refine ⟨1 - 2 * a, -2 * c, fun s hs ↦ ?_⟩
  rw [genAbsActivation_apply, hac s hs]; ring

/-- For orthogonal `A, B ∈ O(n)` and strictly increasing `knots`,
`modifiedFeedforwardLayer A B b knots` has orthogonal Jacobian almost everywhere on `ℝⁿ`. -/
theorem ae_jacobianMatrix_modifiedFeedforwardLayer_orthogonal {n k : ℕ} {A B : Mat n} (b : Euc n)
    {knots : Fin k → ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hmono : StrictMono knots) :
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (modifiedFeedforwardLayer A B b knots) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  have heq : modifiedFeedforwardLayer A B b knots =
      focusMap (fun _ : Fin 1 ↦ Set.univ) A B b (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)
        (fun _ ↦ genAbsActivation knots) := by
    ext x j; simp [modifiedFeedforwardLayer_apply, focusMap_apply, pieceLayer_apply]
  rw [heq]
  refine ae_jacobianMatrix_focusMap_orthogonal_of_case_one (isAdmissiblePartition_univ_fin_one n)
    b (fun _ ↦ 0) hA hB (fun _ ↦ one_ne_zero) (fun _ ↦ rfl) fun _ ↦ ?_
  simpa using genAbsActivation_mem_twoSlopePiecewiseAffine hmono

/-- Dynamical-isometry residual initialization `(\ref{eq:type_B}\text{-iii})`
(`mainArxiv_new.tex:223`): setting `α = 0` (`ReLU`) and `A = -2 • B` in `residualBlock`
coincides with `modifiedResNetLayer B b ![0]`. -/
theorem residualBlock_zero_neg_two_eq_modifiedResNetLayer {n : ℕ} (B : Mat n) (b : Euc n) :
    residualBlock 0 ((-2 : ℝ) • B) B b = modifiedResNetLayer B b ![0] := by
  have h0 : leakyRelu 0 = Real.relu := funext leakyRelu_zero_left
  ext x j
  simp [h0, residualBlock_apply, feedforwardBlock_apply, modifiedResNetLayer_apply,
    reluStair_fin_one_zero, Matrix.transpose_smul]
  ring

/-- For `B ∈ O(n)`, `residualBlock 0 ((-2 : ℝ) • B) B b` has orthogonal Jacobian almost
everywhere on `ℝⁿ` (`mainArxiv_new.tex:223`). -/
theorem ae_jacobianMatrix_residualBlock_zero_neg_two_orthogonal {n : ℕ} {B : Mat n}
    (b : Euc n) (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (residualBlock 0 ((-2 : ℝ) • B) B b) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [residualBlock_zero_neg_two_eq_modifiedResNetLayer]
  exact ae_jacobianMatrix_modifiedResNetLayer_orthogonal b hB (Subsingleton.strictMono ![0])

/-- Concrete 3-knot witness (`x₁ = -1, x₂ = 0, x₃ = 1.5`, Figures `\ref{fig:ReLUk}` and
`\ref{fig:absk}`, `mainArxiv_new.tex:328–352`): `knots = ![-1, 0, 1.5]` is strictly
increasing, `reluStair knots ∈ TwoSlopePiecewiseAffine 0 1`,
`genAbsActivation knots ∈ TwoSlopePiecewiseAffine (-1) 1`, and for all `A, B ∈ O(n)` both
`modifiedResNetLayer B b knots` and `modifiedFeedforwardLayer A B b knots` have orthogonal
Jacobians almost everywhere. -/
theorem exists_threeKnot_architectures_ae_orthogonal {n : ℕ} {A B : Mat n} (b : Euc n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    let knots : Fin 3 → ℝ := ![-1, 0, 1.5]
    StrictMono knots ∧
      reluStair knots ∈ TwoSlopePiecewiseAffine 0 1 ∧
      genAbsActivation knots ∈ TwoSlopePiecewiseAffine (-1) 1 ∧
      (∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (modifiedResNetLayer B b knots) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ) ∧
      (∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (modifiedFeedforwardLayer A B b knots) x ∈
        Matrix.orthogonalGroup (Fin n) ℝ) := by
  dsimp only
  have hmono : StrictMono (![-1, 0, 1.5] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> norm_num
  exact ⟨hmono, reluStair_mem_twoSlopePiecewiseAffine hmono,
    genAbsActivation_mem_twoSlopePiecewiseAffine hmono,
    ae_jacobianMatrix_modifiedResNetLayer_orthogonal b hB hmono,
    ae_jacobianMatrix_modifiedFeedforwardLayer_orthogonal b hA hB hmono⟩

/-! ### 3. Half-Space Admissible Partition and Discontinuous Skip Layer -/

private noncomputable def halfspaceSplitIsometry {n : ℕ} (hn : 1 ≤ n) :
    Euc n ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Euc (n - 1)) where
  toFun x := WithLp.toLp 2 (x ⟨0, hn⟩,
    WithLp.toLp 2 fun j : Fin (n - 1) ↦ x ⟨j.1 + 1, by omega⟩)
  invFun p := WithLp.toLp 2 fun i : Fin n ↦
    if hi : i.1 = 0 then p.fst else p.snd ⟨i.1 - 1, by omega⟩
  left_inv x := by
    ext i; dsimp; split_ifs with hi
    · exact congrArg x (Fin.ext hi.symm)
    · exact congrArg x (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)))
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by ext j; simp)
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext rfl (by ext j; rfl)
  map_smul' r x := WithLp.ofLp_injective 2 <| Prod.ext rfl (by ext j; rfl)
  norm_map' x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; rfl

/-- For any nonzero vector `a : Euc n`, the open complementary half-spaces `{z | ⟪a, z⟫_ℝ < 0}`
and `{z | 0 < ⟪a, z⟫_ℝ}` form an admissible partition of `ℝⁿ`. -/
theorem isAdmissiblePartition_halfspaces {n : ℕ} {a : Euc n} (ha : a ≠ 0) :
    IsAdmissiblePartition Set.univ
      ![({z : Euc n | ⟪a, z⟫_ℝ < 0} : Set (Euc n)),
        ({z : Euc n | 0 < ⟪a, z⟫_ℝ} : Set (Euc n))] := by
  have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hinner_a : ⟪a, a⟫_ℝ = ‖a‖ ^ 2 := real_inner_self_eq_norm_sq a
  have hcont_in : Continuous (fun z : Euc n ↦ ⟪a, z⟫_ℝ) := continuous_const.inner continuous_id
  let Ω₁ : Set (Euc n) := {z | ⟪a, z⟫_ℝ < 0}
  let Ω₂ : Set (Euc n) := {z | 0 < ⟪a, z⟫_ℝ}
  have hopen1 : IsOpen Ω₁ := isOpen_lt hcont_in continuous_const
  have hopen2 : IsOpen Ω₂ := isOpen_lt continuous_const hcont_in
  have hconv1 : Convex ℝ Ω₁ := fun x hx y hy u v hu hv huv ↦ by
    change ⟪a, u • x + v • y⟫_ℝ < 0
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      subst hv1; linarith [(show ⟪a, y⟫_ℝ < 0 from hy)]
    · nlinarith [(show ⟪a, x⟫_ℝ < 0 from hx), (show ⟪a, y⟫_ℝ < 0 from hy)]
  have hconv2 : Convex ℝ Ω₂ := fun x hx y hy u v hu hv huv ↦ by
    change 0 < ⟪a, u • x + v • y⟫_ℝ
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      subst hv1; linarith [(show 0 < ⟪a, y⟫_ℝ from hy)]
    · nlinarith [(show 0 < ⟪a, x⟫_ℝ from hx), (show 0 < ⟪a, y⟫_ℝ from hy)]
  have hne1 : Ω₁.Nonempty :=
    ⟨-a, by change ⟪a, -a⟫_ℝ < 0; rw [inner_neg_right, hinner_a]; linarith⟩
  have hne2 : Ω₂.Nonempty := ⟨a, by change 0 < ⟪a, a⟫_ℝ; linarith⟩
  have hlzb : ∀ U : Set (Euc n), IsOpen U → Convex ℝ U → HasLipschitzZeroMeasureBoundary U :=
    fun U hUo hUc ↦ hasLipschitzZeroMeasureBoundary_iff.mpr
      ⟨fun hn ↦ hUc.isLipschitzDomain_of_affineIsometryEquiv hUo
        (halfspaceSplitIsometry hn).toAffineIsometryEquiv, hUc.closure.addHaar_frontier volume⟩
  have hdisj : Pairwise (fun i j : Fin 2 ↦ Disjoint (![Ω₁, Ω₂] i) (![Ω₁, Ω₂] j)) := by
    intro i j hij; rw [Set.disjoint_left]; intro z hzi hzj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hzi hzj
      exact lt_asymm (show ⟪a, z⟫_ℝ < 0 from hzi) (show 0 < ⟪a, z⟫_ℝ from hzj)
    · simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one] at hzi hzj
      exact lt_asymm (show ⟪a, z⟫_ℝ < 0 from hzj) (show 0 < ⟪a, z⟫_ℝ from hzi)
    · exact hij rfl
  have hcov : (Set.univ : Set (Euc n)) = ⋃ i : Fin 2, closure (![Ω₁, Ω₂] i) := by
    refine Subset.antisymm (fun x _ ↦ ?_) (subset_univ _)
    rcases lt_trichotomy ⟪a, x⟫_ℝ 0 with hlt | heq | hgt
    · exact mem_iUnion.mpr ⟨0, subset_closure hlt⟩
    · refine mem_iUnion.mpr ⟨1, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
      let t : ℝ := ε / (2 * ‖a‖)
      have ht : 0 < t := div_pos hε (mul_pos zero_lt_two (norm_pos_iff.mpr ha))
      refine ⟨x + t • a, ?_, ?_⟩
      · change 0 < ⟪a, x + t • a⟫_ℝ
        rw [inner_add_right, real_inner_smul_right, heq, zero_add, hinner_a]
        exact mul_pos ht ha_pos
      · rw [dist_eq_norm, show x - (x + t • a) = -(t • a) by abel, norm_neg, norm_smul,
          Real.norm_of_nonneg ht.le]
        have hcalc : t * ‖a‖ = ε / 2 := by
          dsimp [t]; field_simp [norm_ne_zero_iff.mpr ha]
        linarith
    · exact mem_iUnion.mpr ⟨1, subset_closure hgt⟩
  rw [isAdmissiblePartition_iff]
  refine ⟨isClosed_univ, isConnected_univ, hdisj, fun i ↦ ?_, hcov, fun i ↦ ?_⟩
  · fin_cases i
    · exact ⟨subset_univ _, hopen1, ⟨hne1, hconv1.isPreconnected⟩⟩
    · exact ⟨subset_univ _, hopen2, ⟨hne2, hconv2.isPreconnected⟩⟩
  · fin_cases i
    · exact hlzb Ω₁ hopen1 hconv1
    · exact hlzb Ω₂ hopen2 hconv2

/-- Pointwise sign-gating identity `discontinuousSkipLayer a B b knots x =
Real.sign ⟪a, x⟫_ℝ • modifiedResNetLayer B b knots x` for all `x ∈ ℝⁿ`. -/
theorem discontinuousSkipLayer_eq_sign_smul {n k : ℕ} (a : Euc n) (B : Mat n) (b : Euc n)
    (knots : Fin k → ℝ) (x : Euc n) :
    discontinuousSkipLayer a B b knots x =
      Real.sign ⟪a, x⟫_ℝ • modifiedResNetLayer B b knots x := by
  rw [discontinuousSkipLayer_apply]
  rcases lt_trichotomy ⟪a, x⟫_ℝ 0 with hlt | heq | hgt
  · have hnot : ¬ (0 < ⟪a, x⟫_ℝ) := not_lt.mpr hlt.le
    rw [indicator_of_mem hlt, indicator_of_notMem hnot, add_zero, Real.sign_of_neg hlt,
      neg_one_smul]
  · have hnot1 : ¬ (⟪a, x⟫_ℝ < 0) := by linarith
    have hnot2 : ¬ (0 < ⟪a, x⟫_ℝ) := by linarith
    rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2, add_zero, heq, Real.sign_zero,
      zero_smul]
  · have hnot : ¬ (⟪a, x⟫_ℝ < 0) := not_lt.mpr hgt.le
    rw [indicator_of_notMem hnot, indicator_of_mem hgt, zero_add, Real.sign_of_pos hgt, one_smul]

/-- For any nonzero vector `a : Euc n`, orthogonal `B ∈ O(n)`, and strictly increasing `knots`,
the half-space sign-gated `discontinuousSkipLayer a B b knots` has orthogonal Jacobian almost
everywhere on `ℝⁿ`. -/
theorem ae_jacobianMatrix_discontinuousSkipLayer_orthogonal {n k : ℕ} {a : Euc n} (ha : a ≠ 0)
    {B : Mat n} (b : Euc n) {knots : Fin k → ℝ} (hB : B ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hmono : StrictMono knots) :
    ∀ᵐ x : Euc n, EuclideanSpace.jacobianMatrix (discontinuousSkipLayer a B b knots) x ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  let Ω₁ : Set (Euc n) := {z | ⟪a, z⟫_ℝ < 0}
  let Ω₂ : Set (Euc n) := {z | 0 < ⟪a, z⟫_ℝ}
  have heq : discontinuousSkipLayer a B b knots =
      focusMap ![Ω₁, Ω₂] B B b ![-1, 1] ![0, 0] ![2, -2] ![reluStair knots, reluStair knots] := by
    ext x j
    rw [discontinuousSkipLayer_apply, focusMap_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine congrArg (fun v : Euc n ↦ v j) (congrArg₂ (· + ·) ?_ ?_)
    · refine congrArg (fun f ↦ Ω₁.indicator f x) (funext fun z ↦ ?_)
      rw [modifiedResNetLayer_apply, pieceLayer_apply]
      ext r; simp [sub_eq_add_neg]; ring
    · refine congrArg (fun f ↦ Ω₂.indicator f x) (funext fun z ↦ ?_)
      rw [modifiedResNetLayer_apply, pieceLayer_apply]
      ext r; simp [sub_eq_add_neg]
  rw [heq]
  refine ae_jacobianMatrix_focusMap_orthogonal_of_case_two (isAdmissiblePartition_halfspaces ha)
    b ![0, 0] hB rfl (fun i ↦ by fin_cases i <;> norm_num) fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have h1 : ((1 : ℝ) - -1) / 2 = 1 := by norm_num
    have h2 : -((1 : ℝ) + -1) / 2 = 0 := by norm_num
    have hcomm : TwoSlopePiecewiseAffine (1 : ℝ) 0 = TwoSlopePiecewiseAffine 0 1 := by
      ext g; simp only [mem_twoSlopePiecewiseAffine_iff, Set.pair_comm]
    rw [h1, h2, hcomm]
    exact reluStair_mem_twoSlopePiecewiseAffine hmono
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : ((1 : ℝ) - 1) / (-2) = 0 := by norm_num
    have h2 : -((1 : ℝ) + 1) / (-2) = 1 := by norm_num
    rw [h1, h2]
    exact reluStair_mem_twoSlopePiecewiseAffine hmono

/-! ### 4. HardTanh (`k = 2`) and Conditional Finite-Breakpoint Skip-Term Refinement -/

/-- For two knots `![-1, 1]`, `reluStair ![-1, 1] x - 1 = max (-1) (min 1 x)`
($\mathrm{HardTanh}$). -/
theorem reluStair_fin_two_eq_hardTanh_add_one (x : ℝ) :
    reluStair ![-1, 1] x - 1 = max (-1) (min 1 x) := by
  rw [reluStair_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, neg_one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.relu_def]
  rcases le_total x (-1) with h1 | h1
  · have h2 : x - 1 ≤ 0 := by linarith
    have h3 : x - -1 ≤ 0 := by linarith
    rw [max_eq_left h3, max_eq_left h2, min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rcases le_total x 1 with h2 | h2
    · have h3 : 0 ≤ x - -1 := by linarith
      have h4 : x - 1 ≤ 0 := by linarith
      rw [max_eq_right h3, max_eq_left h4, min_eq_right h2, max_eq_right h1]
      ring
    · have h3 : 0 ≤ x - -1 := by linarith
      have h4 : 0 ≤ x - 1 := by linarith
      rw [max_eq_right h3, max_eq_right h4, min_eq_left h2, max_eq_right (by norm_num)]
      ring

private lemma hasLipschitzZeroMeasureBoundary_of_open_convex {n : ℕ} {U : Set (Euc n)}
    (hUo : IsOpen U) (hUc : Convex ℝ U) : HasLipschitzZeroMeasureBoundary U :=
  hasLipschitzZeroMeasureBoundary_iff.mpr
    ⟨fun hn ↦ hUc.isLipschitzDomain_of_affineIsometryEquiv hUo
      (halfspaceSplitIsometry hn).toAffineIsometryEquiv, hUc.closure.addHaar_frontier volume⟩

private lemma dense_of_volume_compl_eq_zero {n : ℕ} {S : Set (Euc n)}
    (hS : volume Sᶜ = 0) : Dense S := fun x ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
  by_contra! hno
  have hsub : Metric.ball x ε ⊆ Sᶜ :=
    fun y hy hyS ↦ (Metric.mem_ball'.mp hy).not_ge (hno y hyS)
  exact (Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hε⟩).ne'
    (measure_mono_null hsub hS)

/-- Common refinement of two finite convex-cell admissible partitions `Ωs₁` and `Ωs₂` of `ℝⁿ`,
indexing all nonempty open intersections `Ωs₁ (idx₁ k) ∩ Ωs₂ (idx₂ k)`. -/
theorem exists_admissibleRefinement_convex_inter {n N₁ N₂ : ℕ}
    {Ωs₁ : Fin N₁ → Set (Euc n)} {Ωs₂ : Fin N₂ → Set (Euc n)}
    (hpart₁ : IsAdmissiblePartition Set.univ Ωs₁) (hconv₁ : ∀ i, Convex ℝ (Ωs₁ i))
    (hpart₂ : IsAdmissiblePartition Set.univ Ωs₂) (hconv₂ : ∀ j, Convex ℝ (Ωs₂ j)) :
    ∃ (N : ℕ) (Ωs' : Fin N → Set (Euc n)) (idx₁ : Fin N → Fin N₁) (idx₂ : Fin N → Fin N₂),
      IsAdmissiblePartition Set.univ Ωs' ∧
        (∀ k, Convex ℝ (Ωs' k)) ∧
        (∀ k, Ωs' k = Ωs₁ (idx₁ k) ∩ Ωs₂ (idx₂ k)) := by
  classical
  have hp₁ := isAdmissiblePartition_iff.mp hpart₁
  have hp₂ := isAdmissiblePartition_iff.mp hpart₂
  let P : Finset (Fin N₁ × Fin N₂) := Finset.univ.filter fun p ↦ (Ωs₁ p.1 ∩ Ωs₂ p.2).Nonempty
  let eqv : P ≃ Fin P.card := P.equivFin
  let idx₁ : Fin P.card → Fin N₁ := fun k ↦ (eqv.symm k).1.1
  let idx₂ : Fin P.card → Fin N₂ := fun k ↦ (eqv.symm k).1.2
  let Ωs' : Fin P.card → Set (Euc n) := fun k ↦ Ωs₁ (idx₁ k) ∩ Ωs₂ (idx₂ k)
  refine ⟨P.card, Ωs', idx₁, idx₂, ?_, fun k ↦ (hconv₁ _).inter (hconv₂ _), fun _ ↦ rfl⟩
  rw [isAdmissiblePartition_iff]
  refine ⟨isClosed_univ, isConnected_univ, ?_, fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · intro k₁ k₂ hk
    have hne : (eqv.symm k₁).1 ≠ (eqv.symm k₂).1 :=
      fun h ↦ hk (eqv.symm.injective (Subtype.ext h))
    by_cases h1 : idx₁ k₁ = idx₁ k₂
    · have h2 : idx₂ k₁ ≠ idx₂ k₂ := fun h2 ↦ hne (Prod.ext h1 h2)
      exact (hp₂.2.2.1 h2).mono inter_subset_right inter_subset_right
    · exact (hp₁.2.2.1 h1).mono inter_subset_left inter_subset_left
  · exact ⟨subset_univ _, (hp₁.2.2.2.1 _).2.1.inter (hp₂.2.2.2.1 _).2.1,
      ⟨(Finset.mem_filter.mp (eqv.symm k).2).2,
        ((hconv₁ _).inter (hconv₂ _)).isPreconnected⟩⟩
  · let U₁ : Set (Euc n) := ⋃ i, Ωs₁ i
    let U₂ : Set (Euc n) := ⋃ j, Ωs₂ j
    have hu1_null : volume U₁ᶜ = 0 := by
      have h := hpart₁.volume_diff_iUnion_eq_zero
      rwa [← compl_eq_univ_sdiff] at h
    have hu2_null : volume U₂ᶜ = 0 := by
      have h := hpart₂.volume_diff_iUnion_eq_zero
      rwa [← compl_eq_univ_sdiff] at h
    have hinter_null : volume (U₁ ∩ U₂)ᶜ = 0 := by
      rw [Set.compl_inter]; exact measure_union_null hu1_null hu2_null
    have hinter_eq : U₁ ∩ U₂ = ⋃ k, Ωs' k := by
      ext x; constructor
      · rintro ⟨hx₁, hx₂⟩
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hx₁
        obtain ⟨j, hxj⟩ := mem_iUnion.mp hx₂
        have hp_mem : (i, j) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxi, hxj⟩⟩
        exact mem_iUnion.mpr ⟨eqv ⟨(i, j), hp_mem⟩, by simp [Ωs', idx₁, idx₂, hxi, hxj]⟩
      · rintro ⟨_, ⟨k, rfl⟩, hxk⟩
        exact ⟨mem_iUnion.mpr ⟨idx₁ k, hxk.1⟩, mem_iUnion.mpr ⟨idx₂ k, hxk.2⟩⟩
    rw [← closure_iUnion_of_finite, ← hinter_eq,
      (dense_of_volume_compl_eq_zero hinter_null).closure_eq]
  · exact hasLipschitzZeroMeasureBoundary_of_open_convex
      ((hp₁.2.2.2.1 _).2.1.inter (hp₂.2.2.2.1 _).2.1) ((hconv₁ _).inter (hconv₂ _))

private lemma exists_scalarOpenIntervalPartition_avoiding (F : Finset ℝ) :
    ∃ (M : ℕ) (Is : Fin M → Set ℝ),
      0 < M ∧
        Pairwise (fun i j ↦ Disjoint (Is i) (Is j)) ∧
        (∀ i, IsOpen (Is i) ∧ Convex ℝ (Is i) ∧ (Is i).Nonempty ∧ Disjoint (Is i) (F : Set ℝ)) ∧
        (⋃ i, Is i = (F : Set ℝ)ᶜ) ∧
        (Set.univ = ⋃ i, closure (Is i)) := by
  let pts : Fin F.card ↪o ℝ := F.orderEmbOfFin rfl
  let Is : Fin (F.card + 1) → Set ℝ := fun m ↦
    ⋂ j : Fin F.card, if (j : ℕ) < (m : ℕ) then Ioi (pts j) else Iio (pts j)
  have hmem_iff : ∀ (m : Fin (F.card + 1)) (t : ℝ), t ∈ Is m ↔
      (∀ j : Fin F.card, (j : ℕ) < m → pts j < t) ∧
        (∀ j : Fin F.card, (m : ℕ) ≤ j → t < pts j) := fun m t ↦ by
    simp only [Is, mem_iInter]
    constructor
    · intro h; refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · simpa [hj] using h j
      · simpa [not_lt.mpr hj] using h j
    · intro h j; split_ifs with hj
      · exact h.1 j hj
      · exact h.2 j (not_lt.mp hj)
  have hdisj_pt : ∀ m : Fin (F.card + 1), Disjoint (Is m) (F : Set ℝ) := fun m ↦ by
    rw [Set.disjoint_left]; intro t ht htF
    have hrange : t ∈ Set.range pts := by rwa [Finset.range_orderEmbOfFin F rfl]
    obtain ⟨j, rfl⟩ := hrange
    rcases lt_or_ge (j : ℕ) m with hj | hj
    · exact lt_irrefl _ ((hmem_iff m (pts j)).mp ht |>.1 j hj)
    · exact lt_irrefl _ ((hmem_iff m (pts j)).mp ht |>.2 j hj)
  have hcov : ⋃ m : Fin (F.card + 1), Is m = (F : Set ℝ)ᶜ := by
    refine Subset.antisymm (iUnion_subset fun m t ht htF ↦ disjoint_left.mp (hdisj_pt m) ht htF)
      fun t htF ↦ ?_
    let S : Finset (Fin F.card) := Finset.univ.filter fun j : Fin F.card ↦ pts j < t
    let m : Fin (F.card + 1) :=
      ⟨S.card, Nat.lt_succ_of_le ((Finset.card_filter_le Finset.univ _).trans_eq
        (Fintype.card_fin F.card))⟩
    refine mem_iUnion.mpr ⟨m, (hmem_iff m t).mpr ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
    · by_contra! hle
      have hsub : S ⊆ Finset.univ.filter fun j' : Fin F.card ↦ (j' : ℕ) < (j : ℕ) := by
        intro j' hj'
        have hlt_pt : pts j' < pts j := ((Finset.mem_filter.mp hj').2).trans_le hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pts.lt_iff_lt.mp hlt_pt⟩
      have himg_card : (Finset.univ.filter fun j' : Fin F.card ↦ (j' : ℕ) < (j : ℕ)).card ≤
          (j : ℕ) := by
        have hinj : Function.Injective (Fin.val : Fin F.card → ℕ) := Fin.val_injective
        rw [← Finset.card_image_of_injective _ hinj]
        refine (Finset.card_le_card fun k hk ↦ ?_).trans_eq (Finset.card_range j)
        rcases Finset.mem_image.mp hk with ⟨j', hj', rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj').2
      have hcard := (Finset.card_le_card hsub).trans himg_card
      exact Nat.not_le_of_gt hj hcard
    · have hne : pts j ≠ t := fun heq ↦ htF (heq ▸ Finset.orderEmbOfFin_mem F rfl j)
      refine lt_of_le_of_ne ?_ hne.symm
      by_contra! hlt
      let f : Fin (j.1 + 1) → Fin F.card := fun r ↦ ⟨r.1, by omega⟩
      have hf_inj : Function.Injective f :=
        fun r₁ r₂ h ↦ Fin.ext (congrArg (Fin.val : Fin F.card → ℕ) h)
      have hsub : (Finset.univ : Finset (Fin (j.1 + 1))).image f ⊆ S := by
        intro j' hj'
        rcases Finset.mem_image.mp hj' with ⟨r, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (pts.monotone (Fin.le_def.mpr (by change r.1 ≤ j.1; omega))).trans_lt hlt⟩
      have hcard : j.1 + 1 ≤ S.card := by
        simpa [Finset.card_image_of_injective _ hf_inj] using Finset.card_le_card hsub
      exact Nat.not_le_of_gt hcard hj
  refine ⟨F.card + 1, Is, Nat.succ_pos _, ?_, fun m ↦ ⟨?_, ?_, ?_, hdisj_pt m⟩, hcov, ?_⟩
  · intro m₁ m₂ hm
    rw [Set.disjoint_left]; intro t ht₁ ht₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hm) with hlt | hgt
    · let j : Fin F.card := ⟨m₁.1, by omega⟩
      have h1 := (hmem_iff m₁ t).mp ht₁ |>.2 j le_rfl
      have h2 := (hmem_iff m₂ t).mp ht₂ |>.1 j hlt
      exact lt_irrefl t (h1.trans h2)
    · let j : Fin F.card := ⟨m₂.1, by omega⟩
      have h1 := (hmem_iff m₂ t).mp ht₂ |>.2 j le_rfl
      have h2 := (hmem_iff m₁ t).mp ht₁ |>.1 j hgt
      exact lt_irrefl t (h1.trans h2)
  · refine isOpen_iInter_of_finite fun j ↦ ?_
    split_ifs <;> [exact isOpen_Ioi; exact isOpen_Iio]
  · refine convex_iInter fun j ↦ ?_
    split_ifs <;> [exact convex_Ioi _; exact convex_Iio _]
  · by_cases hF0 : F.card = 0
    · refine ⟨0, (hmem_iff m 0).mpr ⟨fun j ↦ absurd j.2 (by omega),
        fun j ↦ absurd j.2 (by omega)⟩⟩
    · have hFpos : 0 < F.card := Nat.pos_of_ne_zero hF0
      by_cases hm0 : (m : ℕ) = 0
      · refine ⟨pts ⟨0, hFpos⟩ - 1, (hmem_iff m _).mpr ⟨fun j hj ↦ by omega, fun j _ ↦ ?_⟩⟩
        have hle : pts ⟨0, hFpos⟩ ≤ pts j := pts.monotone (Nat.zero_le _)
        linarith
      · by_cases hmk : (m : ℕ) = F.card
        · refine ⟨pts ⟨F.card - 1, Nat.sub_lt hFpos one_pos⟩ + 1, (hmem_iff m _).mpr
            ⟨fun j hj ↦ ?_, fun j hj ↦ by omega⟩⟩
          have hle : pts j ≤ pts ⟨F.card - 1, Nat.sub_lt hFpos one_pos⟩ :=
            pts.monotone (Fin.le_def.mpr (by change j.1 ≤ F.card - 1; omega))
          linarith
        · have hmlt : (m : ℕ) < F.card := by omega
          have hmpos : 0 < (m : ℕ) := Nat.pos_of_ne_zero hm0
          let j₁ : Fin F.card := ⟨m.1 - 1, by omega⟩
          let j₂ : Fin F.card := ⟨m.1, hmlt⟩
          have hpt_lt : pts j₁ < pts j₂ :=
            pts.strictMono (Fin.lt_def.mpr (by change m.1 - 1 < m.1; omega))
          refine ⟨(pts j₁ + pts j₂) / 2, (hmem_iff m _).mpr ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
          · have hle : pts j ≤ pts j₁ :=
              pts.monotone (Fin.le_def.mpr (by change j.1 ≤ m.1 - 1; omega))
            linarith
          · have hle : pts j₂ ≤ pts j :=
              pts.monotone (Fin.le_def.mpr (by change m.1 ≤ j.1; omega))
            linarith
  · rw [← closure_iUnion_of_finite, hcov]
    refine Subset.antisymm (fun t _ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_) (subset_univ _)
    have hinf : ¬ (Metric.ball t ε).Finite :=
      fun hfin ↦ (Set.Ioo_infinite (show t - ε < t + ε by linarith)).not_finite
        (hfin.subset fun y hy ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have hnot : ¬ (Metric.ball t ε ⊆ (F : Set ℝ)) := fun hsub ↦ hinf (F.finite_toSet.subset hsub)
    rw [not_subset] at hnot
    obtain ⟨y, hyb, hyF⟩ := hnot
    exact ⟨y, hyF, Metric.mem_ball'.mp hyb⟩

/-- If `g : ℝ → ℝ` is scalar piecewise affine with finitely many breakpoints
(`(scalarNonDiffSet g).Finite`), then for every `n : ℕ` there exists a finite convex-cell
admissible partition `Ωs : Fin M → Set (Euc n)` on each open cell of which `entrywiseMap g` is
affine with diagonal linear part. -/
theorem exists_admissiblePartition_entrywise_affine_of_finiteBreakpoints {n : ℕ}
    {g : ℝ → ℝ} (hg : IsScalarPiecewiseAffine g) (hfin : (scalarNonDiffSet g).Finite) :
    ∃ (M : ℕ) (Ωs : Fin M → Set (Euc n)),
      IsAdmissiblePartition Set.univ Ωs ∧
        (∀ j, Convex ℝ (Ωs j)) ∧
        ∀ j : Fin M, ∃ (a : Fin n → ℝ) (v : Euc n),
          ∀ x ∈ Ωs j, entrywiseMap g x = (Matrix.diagonal a).toEuclideanLin x + v := by
  classical
  obtain ⟨K, Is, -, hIs_disj, hIs_prop, -, hIs_cov⟩ :=
    exists_scalarOpenIntervalPartition_avoiding hfin.toFinset
  have hpiece : ∀ m : Fin K, ∃ a c : ℝ, ∀ s ∈ Is m, g s = a * s + c := fun m ↦ by
    obtain ⟨-, hconv, ⟨t, ht⟩, hdisj⟩ := hIs_prop m
    have hsub : Is m ⊆ (scalarNonDiffSet g)ᶜ := fun s hs hs_nd ↦
      Set.disjoint_left.mp hdisj hs (hfin.mem_toFinset.mpr hs_nd)
    have hcc := hconv.isPreconnected.subset_connectedComponentIn ht hsub
    obtain ⟨a, c, hac⟩ := (isScalarPiecewiseAffine_iff.mp hg).2 t (hsub ht)
    exact ⟨a, c, fun s hs ↦ hac s (hcc hs)⟩
  choose slope const hslope using hpiece
  choose pt hpt using fun m ↦ (hIs_prop m).2.2.1
  let eqv := Fintype.equivFin (Fin n → Fin K)
  let box : (Fin n → Fin K) → Set (Euc n) := fun φ ↦ {x : Euc n | ∀ r : Fin n, x r ∈ Is (φ r)}
  let Ωs : Fin (Fintype.card (Fin n → Fin K)) → Set (Euc n) := fun j ↦ box (eqv.symm j)
  have hbox_open : ∀ φ, IsOpen (box φ) := fun φ ↦ by
    have heq : box φ = ⋂ r : Fin n, (EuclideanSpace.proj r) ⁻¹' Is (φ r) := by ext x; simp [box]
    rw [heq]; exact isOpen_iInter_of_finite fun r ↦ (hIs_prop _).1.preimage
      (EuclideanSpace.proj r).continuous
  have hbox_conv : ∀ φ, Convex ℝ (box φ) := fun φ x hx y hy u v hu hv huv r ↦
    (hIs_prop _).2.1 (hx r) (hy r) hu hv huv
  refine ⟨Fintype.card (Fin n → Fin K), Ωs, ?_, fun j ↦ hbox_conv _, fun j ↦ ?_⟩
  · rw [isAdmissiblePartition_iff]
    refine ⟨isClosed_univ, isConnected_univ, ?_, fun j ↦ ?_, ?_, fun j ↦ ?_⟩
    · intro i j hij
      have hne : eqv.symm i ≠ eqv.symm j := eqv.symm.injective.ne hij
      obtain ⟨r, hr⟩ : ∃ r, eqv.symm i r ≠ eqv.symm j r := by
        by_contra! hall; exact hne (funext hall)
      exact Set.disjoint_left.mpr fun x hxi hxj ↦
        Set.disjoint_left.mp (hIs_disj hr) (hxi r) (hxj r)
    · exact ⟨subset_univ _, hbox_open _,
        ⟨⟨WithLp.toLp 2 fun r ↦ pt (eqv.symm j r), fun r ↦ hpt _⟩,
          (hbox_conv _).isPreconnected⟩⟩
    · let eh := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
      have hcl_eq : ∀ φ, closure (box φ) = {x : Euc n | ∀ r, x r ∈ closure (Is (φ r))} :=
        fun φ ↦ by
          have hpre : box φ = eh ⁻¹' Set.univ.pi (fun r ↦ Is (φ r)) := by ext x; simp [box, eh]
          rw [hpre, ← eh.preimage_closure, closure_pi_set]
          ext x; simp [eh]
      refine Subset.antisymm (fun x _ ↦ ?_) (subset_univ _)
      have hx_r : ∀ r : Fin n, ∃ m : Fin K, x r ∈ closure (Is m) := fun r ↦ by
        have hmem : x r ∈ ⋃ m : Fin K, closure (Is m) := by rw [← hIs_cov]; trivial
        exact mem_iUnion.mp hmem
      choose φ hφ using hx_r
      exact mem_iUnion.mpr ⟨eqv φ, by rw [show Ωs (eqv φ) = box φ by simp [Ωs], hcl_eq]; exact hφ⟩
    · exact hasLipschitzZeroMeasureBoundary_of_open_convex (hbox_open _) (hbox_conv _)
  · refine ⟨fun r ↦ slope (eqv.symm j r), WithLp.toLp 2 (fun r ↦ const (eqv.symm j r)),
      fun x hx ↦ ?_⟩
    ext r
    simp only [entrywiseMap_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    exact hslope (eqv.symm j r) (x r) (hx r)

private noncomputable def eucOneLinearIsometryEquiv : Euc 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 fun _ : Fin 1 ↦ t
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

private lemma convex_of_isConnected_fin_one {U : Set (Euc 1)} (hU : IsConnected U) :
    Convex ℝ U := by
  let e1 := eucOneLinearIsometryEquiv
  have hconv_im : Convex ℝ (e1 '' U) :=
    (hU.isPreconnected.image e1 e1.continuous.continuousOn).convex
  have him_eq : U = e1.symm '' (e1 '' U) := by
    ext x; exact ⟨fun hx ↦ ⟨e1 x, ⟨x, hx, rfl⟩, e1.symm_apply_apply x⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ by rw [← hyx, e1.symm_apply_apply]; exact hy⟩
  rw [him_eq]
  exact hconv_im.linear_image e1.symm.toLinearEquiv.toLinearMap

/-- Conditional 1D refinement rescuing the Remark following Theorem `\ref{thm:char_RtoR_fields}`
(`mainArxiv_new.tex:303–305`): in dimension `n = 1`, if every piecewise scalar skip term `g i`
is piecewise affine with finitely many breakpoints (`(scalarNonDiffSet (g i)).Finite`), then any
admissible partition `Ωs : Fin N → Set (Euc 1)` admits a finite convex-cell admissible refinement
`Ωs' : Fin N' → Set (Euc 1)` together with `idx : Fin N' → Fin N` and scalars
`ℓ' c' : Fin N' → ℝ` such that the piecewise `g_i`-skip layer agrees with
`focusMap Ωs' A B b ℓ' c' (d ∘ idx) (σ ∘ idx)` on `⋃ k, Ωs' k` and almost everywhere on `ℝ¹`. -/
theorem exists_admissibleRefinement_focusMap_of_finiteBreakpoints_fin_one {N : ℕ}
    {Ωs : Fin N → Set (Euc 1)} (hpart : IsAdmissiblePartition Set.univ Ωs)
    (A B : Mat 1) (b : Euc 1) (d : Fin N → ℝ) (g σ : Fin N → ℝ → ℝ)
    (hg : ∀ i : Fin N, IsScalarPiecewiseAffine (g i))
    (hfin : ∀ i : Fin N, (scalarNonDiffSet (g i)).Finite) :
    ∃ (N' : ℕ) (Ωs' : Fin N' → Set (Euc 1)) (idx : Fin N' → Fin N) (ℓ' c' : Fin N' → ℝ),
      IsAdmissiblePartition Set.univ Ωs' ∧
        (∀ k, Convex ℝ (Ωs' k)) ∧
        (∀ k, Ωs' k ⊆ Ωs (idx k)) ∧
        (∀ x ∈ ⋃ k, Ωs' k,
          (∑ i : Fin N, (Ωs i).indicator
            (fun z ↦ entrywiseMap (g i) z +
              d i • Aᵀ.toEuclideanLin (entrywiseMap (σ i) (B.toEuclideanLin z + b))) x) =
            focusMap Ωs' A B b ℓ' c' (d ∘ idx) (σ ∘ idx) x) ∧
        (∀ᵐ x : Euc 1,
          (∑ i : Fin N, (Ωs i).indicator
            (fun z ↦ entrywiseMap (g i) z +
              d i • Aᵀ.toEuclideanLin (entrywiseMap (σ i) (B.toEuclideanLin z + b))) x) =
            focusMap Ωs' A B b ℓ' c' (d ∘ idx) (σ ∘ idx) x) := by
  classical
  have hp := isAdmissiblePartition_iff.mp hpart
  let F : Finset ℝ := Finset.univ.biUnion fun i : Fin N ↦ (hfin i).toFinset
  obtain ⟨K, Is, -, hIs_disj, hIs_prop, -, hIs_cov⟩ :=
    exists_scalarOpenIntervalPartition_avoiding F
  let e1 := eucOneLinearIsometryEquiv
  let Ωs_g : Fin K → Set (Euc 1) := fun m ↦ e1.symm '' Is m
  have hconv_g : ∀ m, Convex ℝ (Ωs_g m) :=
    fun m ↦ (hIs_prop m).2.1.linear_image e1.symm.toLinearEquiv.toLinearMap
  have hopen_g : ∀ m, IsOpen (Ωs_g m) :=
    fun m ↦ e1.symm.toHomeomorph.isOpenMap _ (hIs_prop m).1
  have hpart_g : IsAdmissiblePartition Set.univ Ωs_g := by
    rw [isAdmissiblePartition_iff]
    refine ⟨isClosed_univ, isConnected_univ, ?_, fun m ↦ ?_, ?_, fun m ↦ ?_⟩
    · intro m₁ m₂ hm
      exact Set.disjoint_left.mpr fun x ⟨t₁, ht₁, hx₁⟩ ⟨t₂, ht₂, hx₂⟩ ↦
        Set.disjoint_left.mp (hIs_disj hm) ht₁ ((e1.symm.injective (hx₁.trans hx₂.symm)) ▸ ht₂)
    · refine ⟨subset_univ _, hopen_g m, ?_⟩
      obtain ⟨t, ht⟩ := (hIs_prop m).2.2.1
      exact ⟨⟨e1.symm t, t, ht, rfl⟩, (hconv_g m).isPreconnected⟩
    · refine Subset.antisymm (fun x _ ↦ ?_) (subset_univ _)
      have hx : e1 x ∈ ⋃ m : Fin K, closure (Is m) := by rw [← hIs_cov]; trivial
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      have hcl : closure (Ωs_g m) = e1.symm '' closure (Is m) :=
        (e1.symm.toHomeomorph.image_closure (Is m)).symm
      exact mem_iUnion.mpr ⟨m, by rw [hcl]; exact ⟨e1 x, hm, e1.symm_apply_apply x⟩⟩
    · exact hasLipschitzZeroMeasureBoundary_of_open_convex (hopen_g m) (hconv_g m)
  have hconv_Ωs : ∀ i, Convex ℝ (Ωs i) :=
    fun i ↦ convex_of_isConnected_fin_one (hp.2.2.2.1 i).2.2
  obtain ⟨N', Ωs', idx, idx₂, hpart', hconv', hcell_eq⟩ :=
    exists_admissibleRefinement_convex_inter hpart hconv_Ωs hpart_g hconv_g
  have hp' := isAdmissiblePartition_iff.mp hpart'
  have hpiece_k : ∀ k : Fin N', ∃ ℓ c : ℝ, ∀ t ∈ Is (idx₂ k), g (idx k) t = ℓ * t + c :=
    fun k ↦ by
      obtain ⟨-, hconv_m, ⟨t₀, ht₀⟩, hdisj_F⟩ := hIs_prop (idx₂ k)
      have hsub : Is (idx₂ k) ⊆ (scalarNonDiffSet (g (idx k)))ᶜ := fun t ht ht_nd ↦
        Set.disjoint_left.mp hdisj_F ht
          (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨idx k, Finset.mem_univ _,
            (hfin (idx k)).mem_toFinset.mpr ht_nd⟩))
      have hcc := hconv_m.isPreconnected.subset_connectedComponentIn ht₀ hsub
      obtain ⟨ℓ, c, hℓc⟩ := (isScalarPiecewiseAffine_iff.mp (hg (idx k))).2 t₀ (hsub ht₀)
      exact ⟨ℓ, c, fun t ht ↦ hℓc t (hcc ht)⟩
  choose ℓ' c' hℓ'c' using hpiece_k
  have hpt : ∀ x ∈ ⋃ k, Ωs' k,
      (∑ i : Fin N, (Ωs i).indicator
        (fun z ↦ entrywiseMap (g i) z +
          d i • Aᵀ.toEuclideanLin (entrywiseMap (σ i) (B.toEuclideanLin z + b))) x) =
        focusMap Ωs' A B b ℓ' c' (d ∘ idx) (σ ∘ idx) x := by
    intro x hx
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    have hxk_eq := hxk
    rw [hcell_eq k] at hxk_eq
    have hx_i : x ∈ Ωs (idx k) := hxk_eq.1
    have hx_m : x 0 ∈ Is (idx₂ k) := by
      rcases hxk_eq.2 with ⟨t, ht, hxt⟩
      have h0 : t = x 0 := congrArg (fun z : Euc 1 ↦ z 0) hxt
      rwa [← h0]
    rw [Finset.sum_eq_single (idx k)
        (fun j _ hji ↦ indicator_of_notMem (Disjoint.notMem_of_mem_left (hp.2.2.1 hji.symm) hx_i) _)
        (fun hi ↦ (hi (Finset.mem_univ _)).elim),
      indicator_of_mem hx_i, focusMap_apply, Finset.sum_eq_single k
        (fun j _ hjk ↦ indicator_of_notMem (Disjoint.notMem_of_mem_left (hp'.2.2.1 hjk.symm) hxk) _)
        (fun hk ↦ (hk (Finset.mem_univ k)).elim),
      indicator_of_mem hxk, pieceLayer_apply]
    have hskip : entrywiseMap (g (idx k)) x = ℓ' k • x + c' k • onesVec 1 := by
      ext r; fin_cases r
      simp [entrywiseMap_apply, onesVec_apply, hℓ'c' k (x 0) hx_m]
    change entrywiseMap (g (idx k)) x +
        d (idx k) • Aᵀ.toEuclideanLin (entrywiseMap (σ (idx k)) (B.toEuclideanLin x + b)) =
      ℓ' k • x + c' k • onesVec 1 +
        (d ∘ idx) k • Aᵀ.toEuclideanLin (entrywiseMap ((σ ∘ idx) k) (B.toEuclideanLin x + b))
    rw [hskip]; rfl
  refine ⟨N', Ωs', idx, ℓ', c', hpart', hconv', fun k ↦ (hcell_eq k).symm ▸ inter_subset_left,
    hpt, ?_⟩
  have hae : ∀ᵐ x : Euc 1, x ∈ ⋃ k, Ωs' k := by
    have hnull : ∀ᵐ x : Euc 1, x ∉ (Set.univ : Set (Euc 1)) \ ⋃ k, Ωs' k := by
      rw [ae_iff]; convert hpart'.volume_diff_iUnion_eq_zero using 2; ext y; simp
    exact hnull.mono fun x hx ↦ by by_contra h; exact hx ⟨trivial, h⟩
  exact hae.mono fun x hx ↦ hpt x hx

end Papers.arxiv_2508_02882
