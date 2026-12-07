module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Cowen-Breen, Alekh Agarwal,
   Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and Adam Fisch,
   "Multiple-Prediction-Powered Inference", arXiv:2603.27414 (v1),
   https://arxiv.org/abs/2603.27414v1. Original paper copyright (c) 2026 Charlie Cowen-Breen,
   Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and
   Adam Fisch, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27414.ContinuousObjective

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2603_27414.SingularPerturbation
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Joint Continuity of the Compactified Continuous Objective

Matrix perturbation estimates over arbitrary finite index types and joint continuity of
`allocMinVar`, `contObjReal`, and `contObjEReal` on `contFeasibleSet ℐ c B₀ ×ˢ {A | A.PosDef}`
for `arXiv:2603.27414v1`.

## Main declarations

* `Papers.arxiv_2603_27414.continuousOn_allocMinVar_nonneg`,
  `Papers.arxiv_2603_27414.continuousOn_allocMinVar`.
* `Papers.arxiv_2603_27414.continuousOn_contObjReal_nonneg`,
  `Papers.arxiv_2603_27414.continuousOn_contObjReal`.
* `Papers.arxiv_2603_27414.continuousOn_contObjEReal_nonneg`,
  `Papers.arxiv_2603_27414.continuousOn_contObjEReal`.

## Source correspondence

* `sections/appendix/proofs.tex`: `\label{lemma:Fcont}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27414

open Filter Matrix MeasureTheory Topology
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Matrix perturbation and joint continuity -/

section Continuity

private lemma continuousAt_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {a : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) : ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma l2_opNorm_submatrix_subtype_le {k : ℕ} (S : Finset (Fin k))
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef) :
    ‖M.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)‖ ≤ ‖M‖ := by
  classical
  refine l2_opNorm_le_of_posSemidef_quadForm_le (hM.submatrix Subtype.val) hM fun z ↦ ?_
  let zExt : Fin k → ℝ := fun i ↦ if hi : i ∈ S then z ⟨i, hi⟩ else 0
  refine ⟨zExt, le_of_eq ?_, le_of_eq ?_⟩
  · rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by dsimp only [zExt]; simp [hi],
      ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by dsimp only [zExt]; simp [hi]
  · change ∑ i : S, z i * (∑ j : S, M i.1 j.1 * z j) =
      ∑ i : Fin k, zExt i * (∑ j : Fin k, M i j * zExt j)
    have hsum : ∀ i : S, z i * (∑ j : S, M i.1 j.1 * z j) =
        zExt i.1 * ∑ j : Fin k, M i.1 j * zExt j := fun ⟨i, hi⟩ ↦ by
      simp only [zExt, hi, ↓reduceDIte]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
            simp only [hj, ↓reduceDIte, mul_zero],
        ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj]
    have hcoe : (∑ i : S, zExt i.1 * ∑ j : Fin k, M i.1 j * zExt j) =
        ∑ i ∈ S, zExt i * ∑ j : Fin k, M i j * zExt j :=
      Finset.sum_coe_sort S (fun i ↦ zExt i * ∑ j : Fin k, M i j * zExt j)
    rw [Finset.sum_congr rfl fun i _ ↦ hsum i, hcoe]
    exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by dsimp only [zExt]; simp [hi]

private lemma submatrix_equiv_l2_opNorm_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α ≃ β) (Q : Matrix α α ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) (Q.submatrix f.symm f.symm)‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let x' : EuclideanSpace ℝ α := WithLp.toLp 2 (fun i ↦ x.ofLp (f i))
  have hx'_norm : ‖x'‖ = ‖x‖ := by
    have hsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa only [x'] using f.sum_comp (fun j ↦ ‖x.ofLp j‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hy_norm : ‖toEuclideanCLM (𝕜 := ℝ) (Q.submatrix f.symm f.symm) x‖ =
      ‖toEuclideanCLM (𝕜 := ℝ) Q x'‖ := by
    have hsq : ‖toEuclideanCLM (𝕜 := ℝ) (Q.submatrix f.symm f.symm) x‖ ^ 2 =
        ‖toEuclideanCLM (𝕜 := ℝ) Q x'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← f.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      simp only [ofLp_toEuclideanCLM, mulVec, dotProduct, submatrix_apply, x',
        Equiv.symm_apply_apply]
      rw [← f.sum_comp]
      simp only [Equiv.symm_apply_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hy_norm, ← hx'_norm]
  exact ContinuousLinearMap.le_opNorm _ x'

private lemma l2_opNorm_submatrix_equiv_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {M : Matrix β β ℝ} (_hM : M.PosSemidef) :
    ‖M.submatrix e e‖ = ‖M‖ := by
  rw [cstar_norm_def, cstar_norm_def]
  have h1 : (M.submatrix e e) = M.submatrix e.symm.symm e.symm.symm := rfl
  rw [h1]
  refine le_antisymm (submatrix_equiv_l2_opNorm_le e.symm M) ?_
  have hrev := submatrix_equiv_l2_opNorm_le e (M.submatrix e.symm.symm e.symm.symm)
  have hsub : (M.submatrix e.symm.symm e.symm.symm).submatrix e.symm e.symm = M := by
    ext i j; simp
  rwa [hsub] at hrev

private lemma abs_quadForm_add_inv_sub_le_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Finset ι} {M Ξ : Matrix ι ι ℝ} (hM : M.PosSemidef) (hΞ : Ξ.PosSemidef)
    (hMΞ : (M + Ξ).PosDef)
    (hrange : Set.range M.mulVec = {x : ι → ℝ | ∀ i ∉ J, x i = 0})
    (hsmall : 2 * ‖Ξ‖ * ‖(M.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι))⁻¹‖ ≤ 1)
    {x : ι → ℝ} (hx : ∀ i ∉ J, x i = 0) :
    |x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x -
        (fun i : J ↦ x i.1) ⬝ᵥ
          (M.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι))⁻¹ *ᵥ
            (fun i : J ↦ x i.1)| ≤
      2 * ‖(M.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι))⁻¹‖ ^ 2 *
        ‖Ξ‖ * (∑ i : ι, (x i) ^ 2) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let J' : Finset (Fin (Fintype.card ι)) := J.image e
  let M' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := M.submatrix e.symm e.symm
  let Ξ' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := Ξ.submatrix e.symm e.symm
  let x' : Fin (Fintype.card ι) → ℝ := fun j ↦ x (e.symm j)
  have hM' : M'.PosSemidef := hM.submatrix e.symm
  have hΞ' : Ξ'.PosSemidef := hΞ.submatrix e.symm
  have hMΞ' : (M' + Ξ').PosDef := by
    have heq : M' + Ξ' = (M + Ξ).submatrix e.symm e.symm := by ext i j; rfl
    rw [heq]; exact hMΞ.submatrix e.symm.injective
  have hrange' : Set.range M'.mulVec = {y : Fin (Fintype.card ι) → ℝ | ∀ j ∉ J', y j = 0} := by
    ext y; simp only [Set.mem_range, Set.mem_ofPred_eq, J', Finset.mem_image]
    constructor
    · rintro ⟨z, rfl⟩ j hj
      have hmem : M *ᵥ (fun i ↦ z (e i)) ∈ Set.range M.mulVec := ⟨fun i ↦ z (e i), rfl⟩
      rw [hrange] at hmem
      have hnot : e.symm j ∉ J := fun h ↦ hj ⟨e.symm j, h, e.apply_symm_apply j⟩
      have hsum : (M' *ᵥ z) j = (M *ᵥ (fun i ↦ z (e i))) (e.symm j) := by
        simp only [M', mulVec, dotProduct, submatrix_apply]
        rw [← e.symm.sum_comp (fun u ↦ M (e.symm j) u * z (e u))]
        exact Finset.sum_congr rfl fun u _ ↦ by simp only [Equiv.apply_symm_apply]
      rw [hsum]
      exact hmem (e.symm j) hnot
    · intro hy
      have hy0 : (fun i ↦ y (e i)) ∈ Set.range M.mulVec := by
        rw [hrange]; intro i hi
        exact hy (e i) fun ⟨i', hi', hii'⟩ ↦ hi (e.injective hii' ▸ hi')
      obtain ⟨z, hz⟩ := hy0
      refine ⟨fun j ↦ z (e.symm j), ?_⟩
      ext j
      have hsum : (M' *ᵥ (fun j ↦ z (e.symm j))) j = (M *ᵥ z) (e.symm j) := by
        simp only [M', mulVec, dotProduct, submatrix_apply]
        rw [← e.symm.sum_comp (fun u ↦ M (e.symm j) u * z u)]
      rw [hsum]
      exact (congrFun hz (e.symm j)).trans (by simp only [Equiv.apply_symm_apply])
  let eJ : J' ≃ J :=
    ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, by
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩; simpa using hi⟩,
     fun ⟨i, hi⟩ ↦ ⟨e i, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩,
     fun ⟨j, _⟩ ↦ Subtype.ext (e.apply_symm_apply j),
     fun ⟨i, _⟩ ↦ Subtype.ext (e.symm_apply_apply i)⟩
  have hMJ_sub : M'.submatrix (Subtype.val : J' → Fin (Fintype.card ι)) Subtype.val =
      (M.submatrix (Subtype.val : J → ι) Subtype.val).submatrix eJ eJ := by
    ext ⟨j₁, _⟩ ⟨j₂, _⟩; rfl
  have hMJ_pd : (M.submatrix (Subtype.val : J → ι) Subtype.val).PosDef := by
    have hMJ'_pd : (M'.submatrix (Subtype.val : J' → Fin (Fintype.card ι)) Subtype.val).PosDef :=
      (zero_off_support_and_posDef_of_range_mulVec hM' hrange').2
    rw [hMJ_sub] at hMJ'_pd
    have hback := hMJ'_pd.submatrix eJ.symm.injective
    have heq : ((M.submatrix (Subtype.val : J → ι) Subtype.val).submatrix eJ eJ).submatrix
        eJ.symm eJ.symm = M.submatrix (Subtype.val : J → ι) Subtype.val := by ext a b; simp
    rwa [heq] at hback
  have hinv_eq : (M'.submatrix (Subtype.val : J' → Fin (Fintype.card ι)) Subtype.val)⁻¹ =
      (M.submatrix (Subtype.val : J → ι) Subtype.val)⁻¹.submatrix eJ eJ := by
    rw [hMJ_sub, inv_submatrix_equiv]
  have hnorm_MJinv :
      ‖(M'.submatrix (Subtype.val : J' → Fin (Fintype.card ι))
        (Subtype.val : J' → Fin (Fintype.card ι)))⁻¹‖ =
      ‖(M.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι))⁻¹‖ := by
    rw [hinv_eq]
    exact l2_opNorm_submatrix_equiv_eq eJ (posDef_inv_of_posDef hMJ_pd).posSemidef
  have hnorm_Ξ : ‖Ξ'‖ = ‖Ξ‖ := l2_opNorm_submatrix_equiv_eq e.symm hΞ
  have hx' : ∀ j ∉ J', x' j = 0 := fun j hj ↦
    hx (e.symm j) fun h ↦ hj (Finset.mem_image.mpr ⟨e.symm j, h, e.apply_symm_apply j⟩)
  have hres := abs_quadForm_add_inv_sub_le hM' hΞ' hMΞ' hrange'
    (by rwa [hnorm_Ξ, hnorm_MJinv]) hx'
  have hq1 : x' ⬝ᵥ (M' + Ξ')⁻¹ *ᵥ x' = x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x := by
    have hinv_add : (M' + Ξ')⁻¹ = ((M + Ξ)⁻¹).submatrix e.symm e.symm := by
      rw [show M' + Ξ' = (M + Ξ).submatrix e.symm e.symm by ext i j; rfl,
        inv_submatrix_equiv]
    rw [hinv_add]
    simp only [x', dotProduct, mulVec, submatrix_apply]
    rw [← e.symm.sum_comp (fun u ↦ x u * ∑ v, (M + Ξ)⁻¹ u v * x v)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← e.symm.sum_comp (fun v ↦ (M + Ξ)⁻¹ (e.symm i) v * x v)]
  have hq2 : (fun j : J' ↦ x' j.1) ⬝ᵥ
      (M'.submatrix (Subtype.val : J' → Fin (Fintype.card ι)) Subtype.val)⁻¹ *ᵥ
        (fun j : J' ↦ x' j.1) =
      (fun i : J ↦ x i.1) ⬝ᵥ
        (M.submatrix (Subtype.val : J → ι) Subtype.val)⁻¹ *ᵥ (fun i : J ↦ x i.1) := by
    rw [hinv_eq]
    simp only [x', dotProduct, mulVec, submatrix_apply, eJ, Equiv.coe_fn_mk]
    rw [← eJ.sum_comp (fun u : J ↦ x u.1 * ∑ v : J,
      (M.submatrix (Subtype.val : J → ι) Subtype.val)⁻¹ u v * x v.1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← eJ.sum_comp (fun v : J ↦
      (M.submatrix (Subtype.val : J → ι) Subtype.val)⁻¹ (eJ i) v * x v.1)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [eJ]
  have hsumx : ∑ j : Fin (Fintype.card ι), (x' j) ^ 2 = ∑ i : ι, (x i) ^ 2 :=
    e.symm.sum_comp (fun i ↦ (x i) ^ 2)
  rwa [hq1, hq2, hnorm_MJinv, hnorm_Ξ, hsumx] at hres

private lemma quadForm_add_inv_ge_compl_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Finset ι} {M Ξ : Matrix ι ι ℝ} (hM : M.PosSemidef) (hΞ : Ξ.PosSemidef)
    (hMΞ : (M + Ξ).PosDef)
    (hrange : Set.range M.mulVec = {x : ι → ℝ | ∀ i ∉ J, x i = 0})
    (hΞ_pos : 0 < ‖Ξ‖) (x : ι → ℝ) :
    (2 * ‖Ξ‖)⁻¹ * (∑ i ∈ Jᶜ, (x i) ^ 2) ≤ x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let J' : Finset (Fin (Fintype.card ι)) := J.image e
  let M' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := M.submatrix e.symm e.symm
  let Ξ' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := Ξ.submatrix e.symm e.symm
  let x' : Fin (Fintype.card ι) → ℝ := fun j ↦ x (e.symm j)
  have hM' : M'.PosSemidef := hM.submatrix e.symm
  have hΞ' : Ξ'.PosSemidef := hΞ.submatrix e.symm
  have hMΞ' : (M' + Ξ').PosDef := by
    have heq : M' + Ξ' = (M + Ξ).submatrix e.symm e.symm := by ext i j; rfl
    rw [heq]; exact hMΞ.submatrix e.symm.injective
  have hrange' : Set.range M'.mulVec = {y : Fin (Fintype.card ι) → ℝ | ∀ j ∉ J', y j = 0} := by
    ext y; simp only [Set.mem_range, Set.mem_ofPred_eq, J', Finset.mem_image]
    constructor
    · rintro ⟨z, rfl⟩ j hj
      have hmem : M *ᵥ (fun i ↦ z (e i)) ∈ Set.range M.mulVec := ⟨fun i ↦ z (e i), rfl⟩
      rw [hrange] at hmem
      have hnot : e.symm j ∉ J := fun h ↦ hj ⟨e.symm j, h, e.apply_symm_apply j⟩
      have hsum : (M' *ᵥ z) j = (M *ᵥ (fun i ↦ z (e i))) (e.symm j) := by
        simp only [M', mulVec, dotProduct, submatrix_apply]
        rw [← e.symm.sum_comp (fun u ↦ M (e.symm j) u * z (e u))]
        exact Finset.sum_congr rfl fun u _ ↦ by simp only [Equiv.apply_symm_apply]
      rw [hsum]
      exact hmem (e.symm j) hnot
    · intro hy
      have hy0 : (fun i ↦ y (e i)) ∈ Set.range M.mulVec := by
        rw [hrange]; intro i hi
        exact hy (e i) fun ⟨i', hi', hii'⟩ ↦ hi (e.injective hii' ▸ hi')
      obtain ⟨z, hz⟩ := hy0
      refine ⟨fun j ↦ z (e.symm j), ?_⟩
      ext j
      have hsum : (M' *ᵥ (fun j ↦ z (e.symm j))) j = (M *ᵥ z) (e.symm j) := by
        simp only [M', mulVec, dotProduct, submatrix_apply]
        rw [← e.symm.sum_comp (fun u ↦ M (e.symm j) u * z u)]
      rw [hsum]
      exact (congrFun hz (e.symm j)).trans (by simp only [Equiv.apply_symm_apply])
  have hnorm_Ξ : ‖Ξ'‖ = ‖Ξ‖ := l2_opNorm_submatrix_equiv_eq e.symm hΞ
  have hres := quadForm_add_inv_ge_compl hM' hΞ' hMΞ' hrange' (hnorm_Ξ ▸ hΞ_pos) x'
  have hq1 : x' ⬝ᵥ (M' + Ξ')⁻¹ *ᵥ x' = x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x := by
    have hinv_add : (M' + Ξ')⁻¹ = ((M + Ξ)⁻¹).submatrix e.symm e.symm := by
      rw [show M' + Ξ' = (M + Ξ).submatrix e.symm e.symm by ext i j; rfl,
        inv_submatrix_equiv]
    rw [hinv_add]
    simp only [x', dotProduct, mulVec, submatrix_apply]
    rw [← e.symm.sum_comp (fun u ↦ x u * ∑ v, (M + Ξ)⁻¹ u v * x v)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← e.symm.sum_comp (fun v ↦ (M + Ξ)⁻¹ (e.symm i) v * x v)]
  have hsum_compl : ∑ j ∈ J'ᶜ, (x' j) ^ 2 = ∑ i ∈ Jᶜ, (x i) ^ 2 := by
    have hJc : J'ᶜ = Jᶜ.image e := by
      ext j; simp only [Finset.mem_compl, Finset.mem_image, J']
      constructor
      · intro hj; exact ⟨e.symm j, fun h ↦ hj ⟨e.symm j, h, e.apply_symm_apply j⟩,
          e.apply_symm_apply j⟩
      · rintro ⟨i, hi, rfl⟩ ⟨i', hi', hii'⟩; exact hi (e.injective hii' ▸ hi')
    rw [hJc, Finset.sum_image (fun a _ b _ h ↦ e.injective h)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [x']
  rwa [hq1, hsum_compl, hnorm_Ξ] at hres

private lemma continuousAt_submatrixInvPad {k : ℕ} {A_star : Matrix (Fin k) (Fin k) ℝ}
    (hA_star : A_star.PosDef) (I : Finset (Fin k)) :
    ContinuousAt (fun A : Matrix (Fin k) (Fin k) ℝ ↦ submatrixInvPad A I) A_star := by
  have hdet : (principalSubmatrix A_star I).det ≠ 0 :=
    (posDef_principalSubmatrix hA_star I).det_pos.ne'
  have hsub_cont : Continuous (fun A : Matrix (Fin k) (Fin k) ℝ ↦ principalSubmatrix A I) := by
    simp_rw [principalSubmatrix_def]
    exact continuous_id.matrix_submatrix _ _
  have hinv_cont :
      ContinuousAt (fun A : Matrix (Fin k) (Fin k) ℝ ↦ (principalSubmatrix A I)⁻¹) A_star :=
    hsub_cont.continuousAt.matrix_inv hdet
  have heq : (fun A : Matrix (Fin k) (Fin k) ℝ ↦ submatrixInvPad A I) =
      fun A i j ↦ if hi : i ∈ I then
        if hj : j ∈ I then (principalSubmatrix A I)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 :=
    funext fun A ↦ by ext i j; simp [submatrixInvPad_def]
  rw [heq]
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  split_ifs with hi hj
  · exact ((continuous_apply ⟨j, hj⟩).comp (continuous_apply ⟨i, hi⟩)).continuousAt.comp hinv_cont
  · exact continuousAt_const
  · exact continuousAt_const

private lemma continuousWithinAt_allocMinVar_nonneg {k : ℕ} (ℐ : Finset (Finset (Fin k)))
    (a : Fin k → ℝ) {ν_star : Finset (Fin k) → ℝ}
    (hν_star : ∀ I ∈ ℐ, 0 ≤ ν_star I) (hcov_star : CoversSupportReal ℐ a ν_star)
    {A_star : Matrix (Fin k) (Fin k) ℝ} (hA_star : A_star.PosDef) :
    ContinuousWithinAt
      (fun p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ ↦ allocMinVar ℐ p.2 a p.1)
      ({ν | ∀ I ∈ ℐ, 0 ≤ ν I} ×ˢ {A | A.PosDef}) (ν_star, A_star) := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards with p
    simp [allocMinVar_def]
  set S₀ : Set ((Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ) :=
    {ν | ∀ I ∈ ℐ, 0 ≤ ν I} ×ˢ {A | A.PosDef}
  set ℐ_pos_star := ℐ.filter (fun I ↦ 0 < ν_star I)
  set I_pos_star := ℐ_pos_star.biUnion id
  let M_fn : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun p ↦ ∑ I ∈ ℐ_pos_star, p.1 I • submatrixInvPad p.2 I
  let Ξ_fn : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun p ↦ ∑ I ∈ ℐ \ ℐ_pos_star, p.1 I • submatrixInvPad p.2 I
  have hM_cont : ContinuousAt M_fn (ν_star, A_star) := by
    refine continuousAt_finset_sum ℐ_pos_star fun I _ ↦ ?_
    exact ((continuous_apply I).comp continuous_fst).continuousAt.smul
      (ContinuousAt.comp (g := fun A ↦ submatrixInvPad A I)
        (f := fun p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ ↦ p.2)
        (continuousAt_submatrixInvPad hA_star I) continuous_snd.continuousAt)
  have hΞ_cont : ContinuousAt Ξ_fn (ν_star, A_star) := by
    refine continuousAt_finset_sum (ℐ \ ℐ_pos_star) fun I _ ↦ ?_
    exact ((continuous_apply I).comp continuous_fst).continuousAt.smul
      (ContinuousAt.comp (g := fun A ↦ submatrixInvPad A I)
        (f := fun p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ ↦ p.2)
        (continuousAt_submatrixInvPad hA_star I) continuous_snd.continuousAt)
  have hΞ_zero : Ξ_fn (ν_star, A_star) = 0 := by
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hI
    have h0 : ν_star I = 0 := le_antisymm (hI.2 hI.1) (hν_star I hI.1)
    simp [h0]
  have hΞ_norm_tendsto : Tendsto (fun p ↦ ‖Ξ_fn p‖) (𝓝[S₀] (ν_star, A_star)) (𝓝 0) := by
    have h0 : Tendsto Ξ_fn (𝓝[S₀] (ν_star, A_star)) (𝓝 0) :=
      hΞ_zero ▸ hΞ_cont.continuousWithinAt
    exact tendsto_zero_iff_norm_tendsto_zero.mp h0
  have hMstar_coord : IsCoordSupportedPosDef I_pos_star (M_fn (ν_star, A_star)) := by
    refine isCoordSupportedPosDef_sum fun I hI ↦ ?_
    rw [← hermitianPseudoInverse_coordZeroPad_eq hA_star I]
    exact (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hA_star I).smul
      (Finset.mem_filter.mp hI).2
  obtain ⟨_, _, hMstar_sub_pd⟩ := (isCoordSupportedPosDef_def _ _).mp hMstar_coord
  have hdet_star :
      ((M_fn (ν_star, A_star)).submatrix (Subtype.val : I_pos_star → Fin k) Subtype.val).det ≠ 0 :=
    hMstar_sub_pd.det_pos.ne'
  let invM_sub : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ →
      Matrix I_pos_star I_pos_star ℝ := fun p ↦
    ((M_fn p).submatrix (Subtype.val : I_pos_star → Fin k) (Subtype.val : I_pos_star → Fin k))⁻¹
  have hinvM_cont : ContinuousAt invM_sub (ν_star, A_star) :=
    ((continuous_id.matrix_submatrix _ _).continuousAt.comp hM_cont).matrix_inv hdet_star
  let q_approx : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ → ℝ := fun p ↦
    (fun i : I_pos_star ↦ a i.1) ⬝ᵥ invM_sub p *ᵥ (fun i : I_pos_star ↦ a i.1)
  have hq_cont : ContinuousAt q_approx (ν_star, A_star) := by
    have hmul : ContinuousAt (fun p ↦ invM_sub p *ᵥ fun i : I_pos_star ↦ a i.1) (ν_star, A_star) :=
      (continuous_id.matrix_mulVec continuous_const).continuousAt.comp hinvM_cont
    exact (continuous_const.dotProduct continuous_id).continuousAt.comp hmul
  have hq_star : q_approx (ν_star, A_star) = allocMinVar ℐ A_star a ν_star := by
    have hM_eq : M_fn (ν_star, A_star) = infoMatrix ℐ A_star ν_star := by
      rw [infoMatrix_eq_sum_filter_pos ℐ A_star hν_star]
      exact Finset.sum_congr rfl fun I _ ↦ by
        rw [hermitianPseudoInverse_coordZeroPad_eq hA_star I]
    have hrange_star : Set.range (infoMatrix ℐ A_star ν_star).mulVec =
        {x : Fin k → ℝ | ∀ i ∉ I_pos_star, x i = 0} := by
      rw [← hM_eq]
      exact range_mulVec_sum_coordSupportedPosDef fun I hI ↦ by
        rw [← hermitianPseudoInverse_coordZeroPad_eq hA_star I]
        exact (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hA_star I).smul
          (Finset.mem_filter.mp hI).2
    have hquad := (quadForm_hermitianPseudoInverse_eq_submatrix_inv
      (posSemidef_infoMatrix ℐ hA_star.posSemidef hν_star) hrange_star).2 a
    rw [allocMinVar_def, hquad]
    simp only [q_approx, invM_sub, hM_eq]
  have hev_pos : ∀ᶠ p in 𝓝[S₀] (ν_star, A_star), ∀ I ∈ ℐ_pos_star, 0 < p.1 I := by
    rw [eventually_all_finset]
    intro I hI
    have hIpos : 0 < ν_star I := (Finset.mem_filter.mp hI).2
    have hcontI : ContinuousAt (fun p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ ↦ p.1 I)
        (ν_star, A_star) := ((continuous_apply I).comp continuous_fst).continuousAt
    exact hcontI.continuousWithinAt.eventually (isOpen_Ioi.mem_nhds hIpos)
  have hev_small : ∀ᶠ p in 𝓝[S₀] (ν_star, A_star),
      2 * ‖Ξ_fn p‖ * ‖invM_sub p‖ ≤ 1 := by
    have htend : Tendsto (fun p ↦ 2 * ‖Ξ_fn p‖ * ‖invM_sub p‖) (𝓝[S₀] (ν_star, A_star))
        (𝓝 (2 * 0 * ‖invM_sub (ν_star, A_star)‖)) :=
      ((tendsto_const_nhds.mul hΞ_norm_tendsto).mul
        (continuous_norm.continuousAt.comp hinvM_cont).continuousWithinAt)
    simp only [mul_zero, zero_mul] at htend
    exact htend.eventually (Iic_mem_nhds zero_lt_one)
  have hmem_S₀ : ∀ᶠ p in 𝓝[S₀] (ν_star, A_star), p ∈ S₀ := eventually_mem_nhdsWithin
  have herr_tendsto : Tendsto
      (fun p ↦ 2 * ‖invM_sub p‖ ^ 2 * ‖Ξ_fn p‖ * (∑ i : Fin k, (a i) ^ 2))
      (𝓝[S₀] (ν_star, A_star)) (𝓝 0) := by
    have hnorm_inv :
        ContinuousWithinAt (fun p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ ↦ ‖invM_sub p‖)
          S₀ (ν_star, A_star) :=
      (continuous_norm.continuousAt.comp hinvM_cont).continuousWithinAt
    have ht : Tendsto (fun p ↦ 2 * ‖invM_sub p‖ ^ 2 * ‖Ξ_fn p‖ * (∑ i : Fin k, (a i) ^ 2))
        (𝓝[S₀] (ν_star, A_star))
        (𝓝 (2 * ‖invM_sub (ν_star, A_star)‖ ^ 2 * 0 * (∑ i : Fin k, (a i) ^ 2))) :=
      (((tendsto_const_nhds.mul (hnorm_inv.pow 2)).mul hΞ_norm_tendsto).mul tendsto_const_nhds)
    simpa only [mul_zero, zero_mul] using ht
  have hev_bound : ∀ᶠ p in 𝓝[S₀] (ν_star, A_star),
      |allocMinVar ℐ p.2 a p.1 - q_approx p| ≤
        2 * ‖invM_sub p‖ ^ 2 * ‖Ξ_fn p‖ * (∑ i : Fin k, (a i) ^ 2) := by
    filter_upwards [hmem_S₀, hev_pos, hev_small] with p hpS hpos hsmall
    rcases p with ⟨ν, A⟩
    rcases hpS with ⟨hν, hA⟩
    change ∀ I ∈ ℐ, 0 ≤ ν I at hν
    change A.PosDef at hA
    set ℐ_ν := ℐ.filter (fun I ↦ 0 < ν I)
    set I_ν := ℐ_ν.biUnion id
    have hsub_ℐ : ℐ_pos_star ⊆ ℐ_ν := fun I hI ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hI).1, hpos I hI⟩
    have hsub_I : I_pos_star ⊆ I_ν :=
      Finset.biUnion_subset.mpr fun I hI ↦ Finset.subset_biUnion_of_mem id (hsub_ℐ hI)
    have hinfo_eq : infoMatrix ℐ A ν = M_fn (ν, A) + Ξ_fn (ν, A) := by
      rw [infoMatrix_def, ← Finset.sum_sdiff (Finset.filter_subset (fun I ↦ 0 < ν_star I) ℐ)]
      rw [add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun I _ ↦ ?_ <;>
        rw [hermitianPseudoInverse_coordZeroPad_eq hA I]
    have hinfo_coord : IsCoordSupportedPosDef I_ν (infoMatrix ℐ A ν) := by
      rw [infoMatrix_eq_sum_filter_pos ℐ A hν]
      exact isCoordSupportedPosDef_sum fun I hI ↦
        (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hA I).smul
          (Finset.mem_filter.mp hI).2
    have hinfo_range : Set.range (infoMatrix ℐ A ν).mulVec =
        {x : Fin k → ℝ | ∀ i ∉ I_ν, x i = 0} := by
      rw [infoMatrix_eq_sum_filter_pos ℐ A hν]
      exact range_mulVec_sum_coordSupportedPosDef fun I hI ↦
        (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hA I).smul
          (Finset.mem_filter.mp hI).2
    have hquad_info := (quadForm_hermitianPseudoInverse_eq_submatrix_inv
      (posSemidef_infoMatrix ℐ hA.posSemidef hν) hinfo_range).2 a
    rw [allocMinVar_def, hquad_info]
    let M_sub : Matrix I_ν I_ν ℝ :=
      (M_fn (ν, A)).submatrix (Subtype.val : I_ν → Fin k) (Subtype.val : I_ν → Fin k)
    let Ξ_sub : Matrix I_ν I_ν ℝ :=
      (Ξ_fn (ν, A)).submatrix (Subtype.val : I_ν → Fin k) (Subtype.val : I_ν → Fin k)
    let J_sub : Finset I_ν := Finset.univ.filter (fun i ↦ i.1 ∈ I_pos_star)
    have hM_coord : IsCoordSupportedPosDef I_pos_star (M_fn (ν, A)) := by
      refine isCoordSupportedPosDef_sum fun I hI ↦ ?_
      rw [← hermitianPseudoInverse_coordZeroPad_eq hA I]
      exact (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hA I).smul (hpos I hI)
    obtain ⟨hM_psd, hM_zero, hM_sub_pd⟩ := (isCoordSupportedPosDef_def _ _).mp hM_coord
    have hΞ_psd : (Ξ_fn (ν, A)).PosSemidef := by
      refine posSemidef_sum (ℐ \ ℐ_pos_star) fun I hI ↦ ?_
      rw [← hermitianPseudoInverse_coordZeroPad_eq hA I]
      exact (posSemidef_hermitianPseudoInverse (posSemidef_coordZeroPad hA.posSemidef I)).smul
        (hν I (Finset.mem_sdiff.mp hI).1)
    have hM_sub_psd : M_sub.PosSemidef := hM_psd.submatrix Subtype.val
    have hΞ_sub_psd : Ξ_sub.PosSemidef := hΞ_psd.submatrix Subtype.val
    have hadd_sub_pd : (M_sub + Ξ_sub).PosDef := by
      have heq : M_sub + Ξ_sub = (infoMatrix ℐ A ν).submatrix Subtype.val Subtype.val := by
        ext ⟨i, _⟩ ⟨j, _⟩; simp [M_sub, Ξ_sub, hinfo_eq]
      rw [heq]; exact ((isCoordSupportedPosDef_def _ _).mp hinfo_coord).2.2
    have hrange_sub : Set.range M_sub.mulVec = {y : I_ν → ℝ | ∀ i ∉ J_sub, y i = 0} := by
      have hM_range : Set.range (M_fn (ν, A)).mulVec =
          {x : Fin k → ℝ | ∀ i ∉ I_pos_star, x i = 0} := by
        refine range_mulVec_sum_coordSupportedPosDef fun I hI ↦ ?_
        rw [← hermitianPseudoInverse_coordZeroPad_eq hA I]
        exact (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hA I).smul (hpos I hI)
      ext y; simp only [Set.mem_range, Set.mem_ofPred_eq, J_sub, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, rfl⟩ ⟨i, hiν⟩ hi_not
        simp only [M_sub, mulVec, dotProduct, submatrix_apply]
        exact Finset.sum_eq_zero fun ⟨j, _⟩ _ ↦ by
          rw [hM_zero i j (Or.inl hi_not), zero_mul]
      · intro hy
        let yExt : Fin k → ℝ := fun i ↦ if hi : i ∈ I_ν then y ⟨i, hi⟩ else 0
        have hyExt : yExt ∈ Set.range (M_fn (ν, A)).mulVec := by
          rw [hM_range]; intro i hi
          by_cases hiν : i ∈ I_ν
          · simpa [yExt, hiν] using hy ⟨i, hiν⟩ hi
          · simp [yExt, hiν]
        obtain ⟨zExt, hzExt⟩ := hyExt
        refine ⟨fun j ↦ zExt j.1, ?_⟩
        ext ⟨i, hiν⟩
        have hi_eq := congrFun hzExt i
        simp only [yExt, hiν, ↓reduceDIte] at hi_eq
        simp only [M_sub, mulVec, dotProduct, submatrix_apply]
        rw [← hi_eq]
        change ∑ j : I_ν, M_fn (ν, A) i j.1 * zExt j.1 =
          ∑ j : Fin k, M_fn (ν, A) i j * zExt j
        rw [Finset.sum_coe_sort I_ν (fun j ↦ M_fn (ν, A) i j * zExt j)]
        refine Finset.sum_subset (Finset.subset_univ I_ν) fun j _ hj ↦ ?_
        have hj_not : j ∉ I_pos_star := fun h ↦ hj (hsub_I h)
        rw [hM_zero i j (Or.inr hj_not), zero_mul]
    let eJ : J_sub ≃ I_pos_star :=
      ⟨fun ⟨⟨i, _⟩, hJ⟩ ↦ ⟨i, (Finset.mem_filter.mp hJ).2⟩,
       fun ⟨i, hi⟩ ↦ ⟨⟨i, hsub_I hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩,
       fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have hMJ_eq : M_sub.submatrix (Subtype.val : J_sub → I_ν) Subtype.val =
        ((M_fn (ν, A)).submatrix (Subtype.val : I_pos_star → Fin k) Subtype.val).submatrix
          eJ eJ := by
      ext ⟨⟨i₁, _⟩, _⟩ ⟨⟨i₂, _⟩, _⟩; rfl
    have hMJ_inv_eq : (M_sub.submatrix (Subtype.val : J_sub → I_ν) Subtype.val)⁻¹ =
        (invM_sub (ν, A)).submatrix eJ eJ := by
      rw [hMJ_eq, inv_submatrix_equiv]
    have hnorm_MJinv :
        ‖(M_sub.submatrix (Subtype.val : J_sub → I_ν) (Subtype.val : J_sub → I_ν))⁻¹‖ =
        ‖invM_sub (ν, A)‖ := by
      rw [hMJ_inv_eq]
      exact l2_opNorm_submatrix_equiv_eq eJ (posDef_inv_of_posDef hM_sub_pd).posSemidef
    have hnorm_Ξ_le : ‖Ξ_sub‖ ≤ ‖Ξ_fn (ν, A)‖ := l2_opNorm_submatrix_subtype_le I_ν hΞ_psd
    have hsmall_sub : 2 * ‖Ξ_sub‖ *
        ‖(M_sub.submatrix (Subtype.val : J_sub → I_ν) (Subtype.val : J_sub → I_ν))⁻¹‖ ≤ 1 := by
      rw [hnorm_MJinv]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnorm_Ξ_le zero_le_two) (norm_nonneg _)).trans hsmall
    have ha_supp : ∀ i : I_ν, i ∉ J_sub → a i.1 = 0 := fun ⟨i, _⟩ hi_not ↦ by
      by_contra hai
      obtain ⟨I, hI, hp, hiI⟩ := (coversSupportReal_iff.mp hcov_star) i hai
      exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨I, Finset.mem_filter.mpr ⟨hI, hp⟩, hiI⟩⟩)
    have hbound := abs_quadForm_add_inv_sub_le_fintype hM_sub_psd hΞ_sub_psd hadd_sub_pd
      hrange_sub hsmall_sub ha_supp
    have hq_sub : (fun i : J_sub ↦ a i.1.1) ⬝ᵥ
        (M_sub.submatrix (Subtype.val : J_sub → I_ν) Subtype.val)⁻¹ *ᵥ
          (fun i : J_sub ↦ a i.1.1) = q_approx (ν, A) := by
      rw [hMJ_inv_eq]
      simp only [q_approx, dotProduct, mulVec, submatrix_apply, eJ, Equiv.coe_fn_mk]
      rw [← eJ.sum_comp (fun u : I_pos_star ↦ a u.1 * ∑ v : I_pos_star,
        invM_sub (ν, A) u v * a v.1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [← eJ.sum_comp (fun v : I_pos_star ↦ invM_sub (ν, A) (eJ i) v * a v.1)]
      rfl
    have hsum_a : ∑ i : I_ν, (a i.1) ^ 2 ≤ ∑ i : Fin k, (a i) ^ 2 := by
      rw [Finset.sum_coe_sort I_ν (fun i ↦ (a i) ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I_ν) fun _ _ _ ↦ sq_nonneg _
    have heq_sub : (M_sub + Ξ_sub) =
        (infoMatrix ℐ A ν).submatrix (Subtype.val : I_ν → Fin k) Subtype.val := by
      ext ⟨i, _⟩ ⟨j, _⟩; simp [M_sub, Ξ_sub, hinfo_eq]
    rw [heq_sub, hq_sub, hnorm_MJinv] at hbound
    refine hbound.trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left hnorm_Ξ_le (by positivity)) hsum_a
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hdiff_zero : Tendsto (fun p ↦ allocMinVar ℐ p.2 a p.1 - q_approx p)
      (𝓝[S₀] (ν_star, A_star)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_tendsto
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_bound
  have hq_tendsto : Tendsto q_approx (𝓝[S₀] (ν_star, A_star))
      (𝓝 (allocMinVar ℐ A_star a ν_star)) :=
    hq_star ▸ hq_cont.continuousWithinAt
  have hsum_tendsto := hdiff_zero.add hq_tendsto
  rw [ContinuousWithinAt]
  dsimp only
  rw [← zero_add (allocMinVar ℐ A_star a ν_star)]
  exact hsum_tendsto.congr fun p ↦ sub_add_cancel _ _

/-- Joint continuity of `allocMinVar` on nonnegative covering allocations and positive-definite
matrices. -/
theorem continuousOn_allocMinVar_nonneg {k : ℕ} (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ) :
    ContinuousOn
      (fun p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ ↦ allocMinVar ℐ p.2 a p.1)
      ({ν | (∀ I ∈ ℐ, 0 ≤ ν I) ∧ CoversSupportReal ℐ a ν} ×ˢ {A | A.PosDef}) := by
  rintro ⟨ν_star, A_star⟩ ⟨⟨hν_star, hcov_star⟩, hA_star⟩
  refine (continuousWithinAt_allocMinVar_nonneg ℐ a hν_star hcov_star hA_star).mono ?_
  rintro ⟨ν, A⟩ ⟨⟨hν, _⟩, hA⟩
  exact ⟨hν, hA⟩

/-- Joint continuity of `allocMinVar` on `contFeasibleSetCover × {A | A.PosDef}`. -/
theorem continuousOn_allocMinVar {k m : ℕ} (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B₀ : Fin m → ℝ) (a : Fin k → ℝ) :
    ContinuousOn
      (fun p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ ↦ allocMinVar ℐ p.2 a p.1)
      (contFeasibleSetCover ℐ c B₀ a ×ˢ {A | A.PosDef}) := by
  refine (continuousOn_allocMinVar_nonneg ℐ a).mono ?_
  rintro ⟨ν, A⟩ ⟨hν, hA⟩
  rw [mem_contFeasibleSetCover_iff, mem_contFeasibleSet_iff, satisfiesContBudget_iff] at hν
  exact ⟨⟨fun I hI ↦ hν.1.1.1 I hI, hν.2⟩, hA⟩

/-- Joint continuity of the compactified objective `contObjReal` on
`{ν | ∀ I ∈ ℐ, 0 ≤ ν I} ×ˢ {A | A.PosDef}`. -/
theorem continuousOn_contObjReal_nonneg {k : ℕ} (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ) :
    ContinuousOn
      (fun p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ ↦ contObjReal ℐ a p.1 p.2)
      ({ν | ∀ I ∈ ℐ, 0 ≤ ν I} ×ˢ {A | A.PosDef}) := by
  classical
  rintro ⟨ν_star, A_star⟩ ⟨hν_star, hA_star⟩
  set S₀ : Set ((Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ) :=
    {ν | ∀ I ∈ ℐ, 0 ≤ ν I} ×ˢ {A | A.PosDef}
  set ℐ_pos_star := ℐ.filter (fun I ↦ 0 < ν_star I)
  set I_pos_star := ℐ_pos_star.biUnion id
  by_cases hcov_star : CoversSupportReal ℐ a ν_star
  · have halloc := continuousWithinAt_allocMinVar_nonneg ℐ a hν_star hcov_star hA_star
    have hexp : Tendsto (fun p ↦ 1 - Real.exp (-allocMinVar ℐ p.2 a p.1))
        (𝓝[S₀] (ν_star, A_star)) (𝓝 (1 - Real.exp (-allocMinVar ℐ A_star a ν_star))) :=
      tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp halloc.neg)
    have hev_cov : ∀ᶠ p in 𝓝[S₀] (ν_star, A_star), CoversSupportReal ℐ a p.1 := by
      have hev_pos : ∀ᶠ p in 𝓝[S₀] (ν_star, A_star), ∀ I ∈ ℐ_pos_star, 0 < p.1 I := by
        rw [eventually_all_finset]
        intro I hI
        exact (((continuous_apply I).comp continuous_fst).continuousAt.continuousWithinAt)
          |>.eventually (isOpen_Ioi.mem_nhds (Finset.mem_filter.mp hI).2)
      filter_upwards [hev_pos] with p hp
      rw [coversSupportReal_iff]
      intro i hai
      obtain ⟨I, hI, hIpos, hiI⟩ := (coversSupportReal_iff.mp hcov_star) i hai
      exact ⟨I, hI, hp I (Finset.mem_filter.mpr ⟨hI, hIpos⟩), hiI⟩
    rw [ContinuousWithinAt, contObjReal_of_coversSupportReal hcov_star]
    refine hexp.congr' ?_
    filter_upwards [hev_cov] with p hp
    exact (contObjReal_of_coversSupportReal hp p.2).symm
  · rw [ContinuousWithinAt, contObjReal_of_not_coversSupportReal hcov_star, Metric.tendsto_nhds]
    intro ε hε
    have hcov_not := hcov_star
    rw [coversSupportReal_iff] at hcov_not
    push Not at hcov_not
    obtain ⟨i₀, ha_i₀, hi₀_not⟩ := hcov_not
    have hi₀_not_star : i₀ ∉ I_pos_star := by
      intro hi₀
      obtain ⟨I, hI, hiI⟩ := Finset.mem_biUnion.mp hi₀
      exact (hi₀_not I (Finset.mem_filter.mp hI).1 (Finset.mem_filter.mp hI).2) hiI
    let M_fn : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
      fun p ↦ ∑ I ∈ ℐ_pos_star, p.1 I • submatrixInvPad p.2 I
    let Ξ_fn : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
      fun p ↦ ∑ I ∈ ℐ \ ℐ_pos_star, p.1 I • submatrixInvPad p.2 I
    have hΞ_cont : ContinuousAt Ξ_fn (ν_star, A_star) := by
      refine continuousAt_finset_sum (ℐ \ ℐ_pos_star) fun I _ ↦ ?_
      exact ((continuous_apply I).comp continuous_fst).continuousAt.smul
        (ContinuousAt.comp (g := fun A ↦ submatrixInvPad A I)
          (f := fun p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ ↦ p.2)
          (continuousAt_submatrixInvPad hA_star I) continuous_snd.continuousAt)
    have hΞ_zero : Ξ_fn (ν_star, A_star) = 0 := by
      refine Finset.sum_eq_zero fun I hI ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hI
      have h0 : ν_star I = 0 := le_antisymm (hI.2 hI.1) (hν_star I hI.1)
      simp [h0]
    have hΞ_norm_tendsto : Tendsto (fun p ↦ ‖Ξ_fn p‖) (𝓝[S₀] (ν_star, A_star)) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (hΞ_zero ▸ hΞ_cont.continuousWithinAt)
    set R : ℝ := max 1 (-Real.log ε + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hexpR : Real.exp (-R) < ε := by
      have hlt : -R < Real.log ε := by linarith [le_max_right 1 (-Real.log ε + 1)]
      calc Real.exp (-R) < Real.exp (Real.log ε) := Real.exp_strictMono hlt
        _ = ε := Real.exp_log hε
    have ha_sq_pos : 0 < (a i₀) ^ 2 := sq_pos_of_ne_zero ha_i₀
    have hthresh_pos : 0 < (a i₀) ^ 2 / (2 * R) := by positivity
    have hev_norm : ∀ᶠ p in 𝓝[S₀] (ν_star, A_star), ‖Ξ_fn p‖ < (a i₀) ^ 2 / (2 * R) :=
      hΞ_norm_tendsto.eventually (Iio_mem_nhds hthresh_pos)
    have hev_pos : ∀ᶠ p in 𝓝[S₀] (ν_star, A_star), ∀ I ∈ ℐ_pos_star, 0 < p.1 I := by
      rw [eventually_all_finset]
      intro I hI
      exact (((continuous_apply I).comp continuous_fst).continuousAt.continuousWithinAt).eventually
        (isOpen_Ioi.mem_nhds (Finset.mem_filter.mp hI).2)
    filter_upwards [eventually_mem_nhdsWithin, hev_pos, hev_norm] with p hpS hpos hnorm
    rcases p with ⟨ν, A⟩
    rcases hpS with ⟨hν, hA⟩
    change ∀ I ∈ ℐ, 0 ≤ ν I at hν
    change A.PosDef at hA
    by_cases hcov : CoversSupportReal ℐ a ν
    · set ℐ_ν := ℐ.filter (fun I ↦ 0 < ν I)
      set I_ν := ℐ_ν.biUnion id
      have hsub_ℐ : ℐ_pos_star ⊆ ℐ_ν := fun I hI ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hI).1, hpos I hI⟩
      have hsub_I : I_pos_star ⊆ I_ν :=
        Finset.biUnion_subset.mpr fun I hI ↦ Finset.subset_biUnion_of_mem id (hsub_ℐ hI)
      have hinfo_eq : infoMatrix ℐ A ν = M_fn (ν, A) + Ξ_fn (ν, A) := by
        rw [infoMatrix_def, ← Finset.sum_sdiff (Finset.filter_subset (fun I ↦ 0 < ν_star I) ℐ),
          add_comm]
        congr 1 <;> refine Finset.sum_congr rfl fun I _ ↦ ?_ <;>
          rw [hermitianPseudoInverse_coordZeroPad_eq hA I]
      have hinfo_coord : IsCoordSupportedPosDef I_ν (infoMatrix ℐ A ν) := by
        rw [infoMatrix_eq_sum_filter_pos ℐ A hν]
        exact isCoordSupportedPosDef_sum fun I hI ↦
          (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hA I).smul
            (Finset.mem_filter.mp hI).2
      have hinfo_range : Set.range (infoMatrix ℐ A ν).mulVec =
          {x : Fin k → ℝ | ∀ i ∉ I_ν, x i = 0} := by
        rw [infoMatrix_eq_sum_filter_pos ℐ A hν]
        exact range_mulVec_sum_coordSupportedPosDef fun I hI ↦
          (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hA I).smul
            (Finset.mem_filter.mp hI).2
      have hquad_info := (quadForm_hermitianPseudoInverse_eq_submatrix_inv
        (posSemidef_infoMatrix ℐ hA.posSemidef hν) hinfo_range).2 a
      let M_sub : Matrix I_ν I_ν ℝ :=
        (M_fn (ν, A)).submatrix (Subtype.val : I_ν → Fin k) (Subtype.val : I_ν → Fin k)
      let Ξ_sub : Matrix I_ν I_ν ℝ :=
        (Ξ_fn (ν, A)).submatrix (Subtype.val : I_ν → Fin k) (Subtype.val : I_ν → Fin k)
      let J_sub : Finset I_ν := Finset.univ.filter (fun i ↦ i.1 ∈ I_pos_star)
      have hM_coord : IsCoordSupportedPosDef I_pos_star (M_fn (ν, A)) := by
        refine isCoordSupportedPosDef_sum fun I hI ↦ ?_
        rw [← hermitianPseudoInverse_coordZeroPad_eq hA I]
        exact (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hA I).smul (hpos I hI)
      obtain ⟨hM_psd, hM_zero, _⟩ := (isCoordSupportedPosDef_def _ _).mp hM_coord
      have hΞ_psd : (Ξ_fn (ν, A)).PosSemidef := by
        refine posSemidef_sum (ℐ \ ℐ_pos_star) fun I hI ↦ ?_
        rw [← hermitianPseudoInverse_coordZeroPad_eq hA I]
        exact (posSemidef_hermitianPseudoInverse (posSemidef_coordZeroPad hA.posSemidef I)).smul
          (hν I (Finset.mem_sdiff.mp hI).1)
      have hM_sub_psd : M_sub.PosSemidef := hM_psd.submatrix Subtype.val
      have hΞ_sub_psd : Ξ_sub.PosSemidef := hΞ_psd.submatrix Subtype.val
      have hadd_sub_pd : (M_sub + Ξ_sub).PosDef := by
        have heq : M_sub + Ξ_sub = (infoMatrix ℐ A ν).submatrix Subtype.val Subtype.val := by
          ext ⟨i, _⟩ ⟨j, _⟩; simp [M_sub, Ξ_sub, hinfo_eq]
        rw [heq]; exact ((isCoordSupportedPosDef_def _ _).mp hinfo_coord).2.2
      have hrange_sub : Set.range M_sub.mulVec = {y : I_ν → ℝ | ∀ i ∉ J_sub, y i = 0} := by
        have hM_range : Set.range (M_fn (ν, A)).mulVec =
            {x : Fin k → ℝ | ∀ i ∉ I_pos_star, x i = 0} := by
          refine range_mulVec_sum_coordSupportedPosDef fun I hI ↦ ?_
          rw [← hermitianPseudoInverse_coordZeroPad_eq hA I]
          exact (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hA I).smul (hpos I hI)
        ext y; simp only [Set.mem_range, Set.mem_ofPred_eq, J_sub, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨z, rfl⟩ ⟨i, _⟩ hi_not
          simp only [M_sub, mulVec, dotProduct, submatrix_apply]
          exact Finset.sum_eq_zero fun ⟨j, _⟩ _ ↦ by
            rw [hM_zero i j (Or.inl hi_not), zero_mul]
        · intro hy
          let yExt : Fin k → ℝ := fun i ↦ if hi : i ∈ I_ν then y ⟨i, hi⟩ else 0
          have hyExt : yExt ∈ Set.range (M_fn (ν, A)).mulVec := by
            rw [hM_range]; intro i hi
            by_cases hiν : i ∈ I_ν
            · simpa [yExt, hiν] using hy ⟨i, hiν⟩ hi
            · simp [yExt, hiν]
          obtain ⟨zExt, hzExt⟩ := hyExt
          refine ⟨fun j ↦ zExt j.1, ?_⟩
          ext ⟨i, hiν⟩
          have hi_eq := congrFun hzExt i
          simp only [yExt, hiν, ↓reduceDIte] at hi_eq
          simp only [M_sub, mulVec, dotProduct, submatrix_apply]
          rw [← hi_eq]
          change ∑ j : I_ν, M_fn (ν, A) i j.1 * zExt j.1 =
            ∑ j : Fin k, M_fn (ν, A) i j * zExt j
          rw [Finset.sum_coe_sort I_ν (fun j ↦ M_fn (ν, A) i j * zExt j)]
          refine Finset.sum_subset (Finset.subset_univ I_ν) fun j _ hj ↦ ?_
          have hj_not : j ∉ I_pos_star := fun h ↦ hj (hsub_I h)
          rw [hM_zero i j (Or.inr hj_not), zero_mul]
      obtain ⟨I₀, hI₀, hν₀_pos, hi₀I₀⟩ := (coversSupportReal_iff.mp hcov) i₀ ha_i₀
      have hi₀_in_Iν : i₀ ∈ I_ν :=
        Finset.mem_biUnion.mpr ⟨I₀, Finset.mem_filter.mpr ⟨hI₀, hν₀_pos⟩, hi₀I₀⟩
      have hI₀_sdiff : I₀ ∈ ℐ \ ℐ_pos_star :=
        Finset.mem_sdiff.mpr ⟨hI₀, fun h ↦ hi₀_not I₀ hI₀ (Finset.mem_filter.mp h).2 hi₀I₀⟩
      have hdiag_pos : 0 < Ξ_sub ⟨i₀, hi₀_in_Iν⟩ ⟨i₀, hi₀_in_Iν⟩ := by
        simp only [Ξ_sub, submatrix_apply, Ξ_fn]
        rw [Matrix.sum_apply]
        simp only [Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_pos' (fun I hI ↦ mul_nonneg (hν I (Finset.mem_sdiff.mp hI).1) ?_)
          ⟨I₀, hI₀_sdiff, mul_pos hν₀_pos ?_⟩
        · rw [← hermitianPseudoInverse_coordZeroPad_eq hA I]
          exact ((isCoordSupportedPosDef_def _ _).mp
            (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hA I)).1.diag_nonneg
        · simp only [submatrixInvPad_def, of_apply, hi₀I₀, ↓reduceDIte]
          exact (posDef_principalSubmatrix_inv hA I₀).diag_pos
      have hΞ_sub_ne : Ξ_sub ≠ 0 := fun h ↦ by simp [h] at hdiag_pos
      have hΞ_sub_pos : 0 < ‖Ξ_sub‖ := norm_pos_iff.mpr hΞ_sub_ne
      have hΞ_sub_le : ‖Ξ_sub‖ ≤ ‖Ξ_fn (ν, A)‖ := l2_opNorm_submatrix_subtype_le I_ν hΞ_psd
      have hlo := quadForm_add_inv_ge_compl_fintype hM_sub_psd hΞ_sub_psd hadd_sub_pd hrange_sub
        hΞ_sub_pos (fun i : I_ν ↦ a i.1)
      have heq_sub : M_sub + Ξ_sub =
          (infoMatrix ℐ A ν).submatrix (Subtype.val : I_ν → Fin k) Subtype.val := by
        ext ⟨i, _⟩ ⟨j, _⟩; simp [M_sub, Ξ_sub, hinfo_eq]
      rw [heq_sub, ← hquad_info, ← allocMinVar_def] at hlo
      have hi₀_compl : ⟨i₀, hi₀_in_Iν⟩ ∈ J_subᶜ := by
        simpa [J_sub] using hi₀_not_star
      have hterm_le : (a i₀) ^ 2 ≤ ∑ i ∈ J_subᶜ, (a i.1) ^ 2 :=
        Finset.single_le_sum (f := fun i : I_ν ↦ (a i.1) ^ 2) (fun _ _ ↦ sq_nonneg _) hi₀_compl
      have hR_lt : R < allocMinVar ℐ A a ν := by
        have h1 : R < (2 * ‖Ξ_sub‖)⁻¹ * (a i₀) ^ 2 := by
          have hmul : 2 * ‖Ξ_sub‖ * R < (a i₀) ^ 2 := by
            have hlt_sub : ‖Ξ_sub‖ < (a i₀) ^ 2 / (2 * R) := hΞ_sub_le.trans_lt hnorm
            calc 2 * ‖Ξ_sub‖ * R = (2 * R) * ‖Ξ_sub‖ := by ring
              _ < (2 * R) * ((a i₀) ^ 2 / (2 * R)) :=
                  mul_lt_mul_of_pos_left hlt_sub (by positivity)
              _ = (a i₀) ^ 2 := by field_simp
          rw [lt_inv_mul_iff₀ (by positivity)]
          linarith
        exact h1.trans_le ((mul_le_mul_of_nonneg_left hterm_le (by positivity)).trans hlo)
      rw [contObjReal_of_coversSupportReal hcov, Real.dist_eq]
      have hexp_lt : Real.exp (-allocMinVar ℐ A a ν) < ε :=
        (Real.exp_strictMono (neg_lt_neg hR_lt)).trans hexpR
      have hexp_pos : 0 < Real.exp (-allocMinVar ℐ A a ν) := Real.exp_pos _
      simpa [abs_of_pos hexp_pos] using hexp_lt
    · rw [contObjReal_of_not_coversSupportReal hcov, dist_self]
      exact hε

/-- Joint continuity of the compactified objective `contObjReal` on
`contFeasibleSet ℐ c B₀ ×ˢ {A | A.PosDef}`. -/
theorem continuousOn_contObjReal {k m : ℕ} (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B₀ : Fin m → ℝ) (a : Fin k → ℝ) :
    ContinuousOn
      (fun p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ ↦ contObjReal ℐ a p.1 p.2)
      (contFeasibleSet ℐ c B₀ ×ˢ {A | A.PosDef}) := by
  refine (continuousOn_contObjReal_nonneg ℐ a).mono ?_
  rintro ⟨ν, A⟩ ⟨hν, hA⟩
  rw [mem_contFeasibleSet_iff, satisfiesContBudget_iff] at hν
  exact ⟨hν.1.1, hA⟩

/-- Joint continuity of `contObjEReal` on `{ν | ∀ I ∈ ℐ, 0 ≤ ν I} ×ˢ {A | A.PosDef}`. -/
theorem continuousOn_contObjEReal_nonneg {k : ℕ} (ℐ : Finset (Finset (Fin k))) (a : Fin k → ℝ) :
    ContinuousOn
      (fun p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ ↦ contObjEReal ℐ a p.1 p.2)
      ({ν | ∀ I ∈ ℐ, 0 ≤ ν I} ×ˢ {A | A.PosDef}) := by
  let g : ℝ → EReal := fun y ↦ -(ENNReal.log (ENNReal.ofReal (1 - y)))
  have hg : Continuous g :=
    (continuous_neg.comp (ENNReal.continuous_log.comp
      (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id))))
  have hcomp : ContinuousOn (fun p ↦ g (contObjReal ℐ a p.1 p.2))
      ({ν | ∀ I ∈ ℐ, 0 ≤ ν I} ×ˢ {A | A.PosDef}) :=
    hg.comp_continuousOn (continuousOn_contObjReal_nonneg ℐ a)
  refine hcomp.congr ?_
  rintro ⟨ν, A⟩ ⟨hν, hA⟩
  change ∀ I ∈ ℐ, 0 ≤ ν I at hν
  change A.PosDef at hA
  dsimp only
  rw [contObjReal_eq_one_sub_exp_contObjEReal hν hA]
  have hle : EReal.exp (-contObjEReal ℐ a ν A) ≤ 1 := by
    by_cases hcov : CoversSupportReal ℐ a ν
    · rw [contObjEReal_of_coversSupportReal hν hA hcov, ← EReal.coe_neg, EReal.exp_coe,
        ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
      exact allocMinVar_nonneg ℐ hA.posSemidef a hν
    · rw [contObjEReal_of_not_coversSupportReal hν hA hcov]; simp
  have hne_top : EReal.exp (-contObjEReal ℐ a ν A) ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  simp only [g, sub_sub_cancel, ENNReal.ofReal_toReal hne_top, EReal.log_exp, neg_neg]

/-- Joint continuity of `contObjEReal` on `contFeasibleSet ℐ c B₀ ×ˢ {A | A.PosDef}`. -/
theorem continuousOn_contObjEReal {k m : ℕ} (ℐ : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → Fin m → ℝ) (B₀ : Fin m → ℝ) (a : Fin k → ℝ) :
    ContinuousOn
      (fun p : (Finset (Fin k) → ℝ) × Matrix (Fin k) (Fin k) ℝ ↦ contObjEReal ℐ a p.1 p.2)
      (contFeasibleSet ℐ c B₀ ×ˢ {A | A.PosDef}) := by
  refine (continuousOn_contObjEReal_nonneg ℐ a).mono ?_
  rintro ⟨ν, A⟩ ⟨hν, hA⟩
  rw [mem_contFeasibleSet_iff, satisfiesContBudget_iff] at hν
  exact ⟨hν.1.1, hA⟩

end Continuity

end Papers.arxiv_2603_27414
