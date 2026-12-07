module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
"DUST: A Framework for Data-Driven Density Steering", arXiv:2408.02777 (v1),
https://arxiv.org/abs/2408.02777v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02777.ApplicationsAndChanceConstraints

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Finite-Sample DUST Pipeline Non-Vacuity Witness (`arXiv:2408.02777`)

This module supplies an unconditional non-degenerate two-dimensional (`n = 2`, `m = 2`, `T = 5`,
`m + n < T`) joint-hypothesis witness theorem
`Papers.arxiv_2408_02777.exists_dust_pipeline_sample_probability_fin_two_witness` instantiating
all hypotheses and conclusions of `dust_pipeline_sample_probability` (Section 5.2, Section 6,
Section 9, and Appendix F of Joshua Pilipovsky and Panagiotis Tsiotras,
*"DUST: A Framework for Data-Driven Density Steering"*, `arXiv:2408.02777v1`).

## Main declarations

- `Papers.arxiv_2408_02777.exists_dust_pipeline_sample_probability_fin_two_witness`: explicit
  `Fin 2` witness with `m + n = 4 < 5 = T`, `D_ref.dataNullProj ≠ 0`, `A ≠ 0`, `B ≠ 0`,
  `Pξ.PosDef`, `δ_est = 1 / 2`, `HasLaw G (stdGaussianMatrix 2 5) P_data`, and almost-sure
  realization, noise-factorization, and row-projector invariance `(D ω).dataRowProj =
  D_ref.dataRowProj`.
-/

public section

namespace Papers.arxiv_2408_02777

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped MatrixOrder

private noncomputable def sampleRefA : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1

private noncomputable def sampleRefB : Matrix (Fin 2) (Fin 2) ℝ := 1

private noncomputable def sampleRefU : Fin 5 → Fin 2 → ℝ := fun k ↦
  if k = 0 then ![1, 0] else if k = 1 then ![0, 1] else 0

private noncomputable def sampleRefX : Fin 6 → Fin 2 → ℝ := fun k ↦
  if k.val = 2 then ![1, 0] else if k.val = 3 then ![0, 1] else 0

private noncomputable def sampleRefΞ : Fin 5 → Fin 2 → ℝ := fun k ↦
  sampleRefX k.succ - sampleRefA *ᵥ sampleRefX k.castSucc - sampleRefB *ᵥ sampleRefU k

private noncomputable def sampleRefD : TrajectoryDataset 2 2 5 :=
  ⟨sampleRefU, sampleRefX, sampleRefΞ⟩

private noncomputable def sampleRandX (ω : Matrix (Fin 2) (Fin 5) ℝ) : Fin 6 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => fun i ↦ ω i 4

private noncomputable def sampleRandU (ω : Matrix (Fin 2) (Fin 5) ℝ) : Fin 5 → Fin 2 → ℝ
  | 0 => ![0, 1] - sampleRefA *ᵥ ![1, 0] - (fun i ↦ ω i 0)
  | 1 => -(sampleRefA *ᵥ ![0, 1]) - (fun i ↦ ω i 1)
  | 2 => fun i ↦ -(ω i 2)
  | 3 => fun i ↦ -(ω i 3)
  | 4 => 0

private noncomputable def sampleRandD (ω : Matrix (Fin 2) (Fin 5) ℝ) :
    TrajectoryDataset 2 2 5 :=
  ⟨sampleRandU ω, sampleRandX ω, fun k i ↦ ω i k⟩

private lemma sampleRefD_pinv_and_proj :
    sampleRefD.HasPEData ∧
      sampleRefD.dataRowProj = Matrix.diagonal ![1, 1, 1, 1, 0] ∧
      sampleRefD.dataNullProj ≠ 0 := by
  have hSS : sampleRefD.Smat * sampleRefD.Smatᵀ = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [sampleRefD, TrajectoryDataset.Smat_def, sampleRefU, sampleRefX, Matrix.mul_apply,
        Fin.sum_univ_five]
  have hUnit : IsUnit (sampleRefD.Smat * sampleRefD.Smatᴴ) := by
    change IsUnit (sampleRefD.Smat * sampleRefD.Smatᵀ)
    rw [hSS]
    exact isUnit_one
  have hPE : sampleRefD.HasPEData := by
    rw [TrajectoryDataset.hasPEData_iff]
    simpa [Fintype.card_sum, Fintype.card_fin] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card sampleRefD.Smat).mp hUnit
  have hPinv : sampleRefD.Smat.pinv = sampleRefD.Smatᵀ := by
    have hInj : Function.Injective sampleRefD.Smat.vecMul :=
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective sampleRefD.Smat).mp hUnit
    rw [Matrix.pinv_eq_of_vecMul_injective hInj]
    change sampleRefD.Smatᵀ * (sampleRefD.Smat * sampleRefD.Smatᵀ)⁻¹ = sampleRefD.Smatᵀ
    rw [hSS, inv_one, Matrix.mul_one]
  have hProj : sampleRefD.dataRowProj = Matrix.diagonal ![1, 1, 1, 1, 0] := by
    rw [TrajectoryDataset.dataRowProj_def, hPinv]
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [sampleRefD, TrajectoryDataset.Smat_def, sampleRefU, sampleRefX, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]
  have hNull : sampleRefD.dataNullProj ≠ 0 := fun h ↦ by
    have h44 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M 4 4) h
    rw [TrajectoryDataset.dataNullProj_def, ← TrajectoryDataset.dataRowProj_def, hProj] at h44
    simp at h44
  exact ⟨hPE, hProj, hNull⟩

private lemma ae_det_subblock_ne_zero_stdGaussianMatrix :
    ∀ᵐ (ω : Matrix (Fin 2) (Fin 5) ℝ) ∂stdGaussianMatrix 2 5,
      ω 0 2 * ω 1 3 - ω 0 3 * ω 1 2 ≠ 0 := by
  let μ : Measure (Fin 2 × Fin 5 → ℝ) :=
    Measure.pi (fun _ : Fin 2 × Fin 5 ↦ gaussianReal (0 : ℝ) 1)
  let f : (Fin 2 × Fin 5 → ℝ) → ℝ := fun x ↦ x (0, 2) * x (1, 3) - x (0, 3) * x (1, 2)
  have hf_meas : Measurable f :=
    ((measurable_pi_apply (0, 2)).mul (measurable_pi_apply (1, 3))).sub
      ((measurable_pi_apply (0, 3)).mul (measurable_pi_apply (1, 2)))
  have hμ_null : μ (f ⁻¹' {0}) = 0 := by
    let p : Fin 2 × Fin 5 → Prop := (· ≠ (1, 3))
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 2 × Fin 5 ↦ ℝ) p
    let μ₁ : Measure ({i // p i} → ℝ) :=
      Measure.pi (fun _ : {i // p i} ↦ gaussianReal (0 : ℝ) 1)
    let μ₂ : Measure ({i // ¬ p i} → ℝ) :=
      Measure.pi (fun _ : {i // ¬ p i} ↦ gaussianReal (0 : ℝ) 1)
    have hmp := measurePreserving_piEquivPiSubtypeProd
      (μ := fun _ : Fin 2 × Fin 5 ↦ gaussianReal (0 : ℝ) 1) p
    have heq : (μ₁.prod μ₂) (e.symm ⁻¹' (f ⁻¹' {0})) = μ (f ⁻¹' {0}) := by
      rw [← hmp.map_eq, Measure.map_apply e.measurable
        (((measurableSet_singleton 0).preimage hf_meas).preimage e.symm.measurable)]
      have himg : ⇑e ⁻¹' (⇑e.symm ⁻¹' (f ⁻¹' {0})) = f ⁻¹' {0} := by
        ext x; simp
      rw [himg]
    rw [← heq, Measure.measure_prod_null]
    · have hgauss0 : (gaussianReal (0 : ℝ) 1) {0} = 0 := by
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
          withDensity_apply _ (measurableSet_singleton 0)]
        exact setLIntegral_measure_zero _ _ Real.volume_singleton
      have hae : ∀ᵐ x ∂μ₁, x ⟨(0, 2), by decide⟩ ≠ 0 := by
        rw [ae_iff]
        have hmp02 := measurePreserving_eval (fun _ : {i // p i} ↦ gaussianReal (0 : ℝ) 1)
          ⟨(0, 2), by decide⟩
        have hpre : {x : {i // p i} → ℝ | ¬ x ⟨(0, 2), by decide⟩ ≠ 0} =
            (fun x : {i // p i} → ℝ ↦ x ⟨(0, 2), by decide⟩) ⁻¹' {0} := by
          ext x; simp
        rw [hpre, hmp02.measure_preimage (measurableSet_singleton 0).nullMeasurableSet, hgauss0]
      filter_upwards [hae] with x hx02
      let c : ℝ := (x ⟨(0, 3), by decide⟩ * x ⟨(1, 2), by decide⟩) / x ⟨(0, 2), by decide⟩
      have hsub : {y : {i // ¬ p i} → ℝ | e.symm (x, y) ∈ f ⁻¹' {0}} ⊆
          {fun _ : {i // ¬ p i} ↦ c} := by
        intro y hy
        rw [Set.mem_singleton_iff]
        ext ⟨i, hi⟩
        have hi_eq : i = (1, 3) := by
          simpa [p] using hi
        subst hi_eq
        have hfx :
            x ⟨(0, 2), by decide⟩ * y ⟨(1, 3), hi⟩ -
              x ⟨(0, 3), by decide⟩ * x ⟨(1, 2), by decide⟩ = 0 := by
          simpa [f, e, p] using hy
        have hmul : x ⟨(0, 2), by decide⟩ * y ⟨(1, 3), hi⟩ =
            x ⟨(0, 3), by decide⟩ * x ⟨(1, 2), by decide⟩ := sub_eq_zero.mp hfx
        exact (eq_div_iff_mul_eq hx02).mpr (by rw [mul_comm]; exact hmul)
      have hgauss_sing : (gaussianReal (0 : ℝ) 1) {c} = 0 := by
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
          withDensity_apply _ (measurableSet_singleton c)]
        exact setLIntegral_measure_zero _ _ Real.volume_singleton
      have hμ2_sing : μ₂ {fun _ : {i // ¬ p i} ↦ c} = 0 := by
        rw [Measure.pi_singleton]
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨(1, 3), by simp [p]⟩) hgauss_sing
      exact measure_mono_null hsub hμ2_sing
    · exact ((measurableSet_singleton 0).preimage hf_meas).preimage e.symm.measurable
  have hmpE := measurePreserving_entry_stdGaussianMatrix 2 5
  have hP0 : (stdGaussianMatrix 2 5)
      {ω : Matrix (Fin 2) (Fin 5) ℝ | ω 0 2 * ω 1 3 - ω 0 3 * ω 1 2 = 0} = 0 := by
    have hpre :
        (fun M : Matrix (Fin 2) (Fin 5) ℝ ↦ fun q : Fin 2 × Fin 5 ↦ M q.1 q.2) ⁻¹'
          (f ⁻¹' {0}) =
        {ω : Matrix (Fin 2) (Fin 5) ℝ | ω 0 2 * ω 1 3 - ω 0 3 * ω 1 2 = 0} := by
      ext ω; simp [f]
    rw [← hpre, hmpE.measure_preimage
      (((measurableSet_singleton 0).preimage hf_meas).nullMeasurableSet), hμ_null]
  exact ae_iff.mpr (by simpa [Classical.not_not] using hP0)

/-- Unconditional non-degenerate `Fin 2` (`m + n < T`, `D_ref.dataNullProj ≠ 0`) joint-hypothesis
witness for `dust_pipeline_sample_probability`. -/
theorem exists_dust_pipeline_sample_probability_fin_two_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (Pξ : Matrix (Fin 2) (Fin 2) ℝ)
      (D_ref : TrajectoryDataset 2 2 5)
      (Ω_data : Type) (_ : MeasurableSpace Ω_data)
      (P_data : Measure Ω_data) (_ : IsProbabilityMeasure P_data)
      (G : Ω_data → Matrix (Fin 2) (Fin 5) ℝ)
      (D : Ω_data → TrajectoryDataset 2 2 5) (δ_est : ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ Pξ.PosDef ∧ D_ref.HasPEData ∧ D_ref.dataNullProj ≠ 0 ∧
        HasLaw G (stdGaussianMatrix 2 5) P_data ∧
        (∀ᵐ ω ∂P_data, (D ω).IsRealizationOf A B) ∧
        (∀ᵐ ω ∂P_data, (D ω).Ξ0T = CFC.sqrt Pξ * G ω) ∧
        (∀ᵐ ω ∂P_data, (D ω).dataRowProj = D_ref.dataRowProj) ∧
        δ_est ∈ Set.Ioo (0 : ℝ) 1 ∧
        let ρ := mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))
          ((chiSquaredMeasure (2 * (2 + 2) : ℕ)).quantile (1 - δ_est))
        0 < ρ ∧
        ENNReal.ofReal (1 - δ_est) ≤ P_data {ω | (D ω).noiseEstError ∈ spectralBall 2 5 ρ} := by
  let Ω_data := Matrix (Fin 2) (Fin 5) ℝ
  let P_data : Measure Ω_data := stdGaussianMatrix 2 5
  let G : Ω_data → Matrix (Fin 2) (Fin 5) ℝ := id
  have hG : HasLaw G (stdGaussianMatrix 2 5) P_data := ⟨aemeasurable_id, Measure.map_id⟩
  have hAne : sampleRefA ≠ 0 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [sampleRefA] at this
  have hBne : sampleRefB ≠ 0 := one_ne_zero
  have hreal : ∀ᵐ ω ∂P_data, (sampleRandD ω).IsRealizationOf sampleRefA sampleRefB :=
    Filter.Eventually.of_forall fun ω k ↦ by
      fin_cases k <;> ext i <;> fin_cases i <;>
        simp [sampleRandD, sampleRandU, sampleRandX, sampleRefA, sampleRefB,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;> ring
  have hΞ : ∀ᵐ ω ∂P_data, (sampleRandD ω).Ξ0T = CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) * G ω :=
    Filter.Eventually.of_forall fun ω ↦ by
      rw [CFC.sqrt_one, Matrix.one_mul]
      ext i k
      rfl
  have hproj : ∀ᵐ ω ∂P_data, (sampleRandD ω).dataRowProj = sampleRefD.dataRowProj := by
    filter_upwards [ae_det_subblock_ne_zero_stdGaussianMatrix] with ω hdet
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ -(ω i ⟨j.val + 2, by omega⟩)
    have hM_det : IsUnit M.det := IsUnit.mk0 M.det (by simpa [M, Matrix.det_fin_two] using hdet)
    have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det
    have hMM' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det
    let U₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ (sampleRandD ω).U0T i (j.castAdd 3)
    let e4 : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
      { toFun := fun k ↦
          if h : k.val < 2 then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - 2, by omega⟩
        invFun := Sum.elim (fun i ↦ i.castAdd 2) (fun j ↦ j.natAdd 2)
        left_inv := fun k ↦ by fin_cases k <;> rfl
        right_inv := fun x ↦ by
          rcases x with i | j
          · fin_cases i <;> rfl
          · fin_cases j <;> rfl }
    let e5 : Fin 5 ≃ Fin 4 ⊕ Fin 1 :=
      { toFun := fun k ↦ if h : k.val < 4 then Sum.inl ⟨k.val, h⟩ else Sum.inr 0
        invFun := Sum.elim Fin.castSucc (fun _ ↦ 4)
        left_inv := fun k ↦ by fin_cases k <;> rfl
        right_inv := fun x ↦ by
          rcases x with i | j
          · fin_cases i <;> rfl
          · fin_cases j; simp }
    let B₄ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks U₁ M 1 0
    let B₄inv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks 0 1 M⁻¹ (-(M⁻¹ * U₁))
    have hMMU : U₁ + M * (-(M⁻¹ * U₁)) = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, hMM, Matrix.one_mul, add_neg_cancel]
    have hB4_left : B₄ * B₄inv = 1 := by
      ext (i | i) (j | j)
      · have h := congrFun (congrFun hMM i) j
        simpa [B₄, B₄inv, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
      · have h := congrFun (congrFun hMMU i) j
        fin_cases i <;> fin_cases j <;>
          simp [B₄, B₄inv, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
            Matrix.one_apply] at h ⊢ <;> linarith
      · simp [B₄, B₄inv, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      · simp [B₄, B₄inv, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hB4_right : B₄inv * B₄ = 1 := by
      ext (i | i) (j | j)
      · simp [B₄, B₄inv, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      · simp [B₄, B₄inv, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      · simp [B₄, B₄inv, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      · have h := congrFun (congrFun hMM' i) j
        simpa [B₄, B₄inv, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
    let S₄ : Matrix (Fin 2 ⊕ Fin 2) (Fin 4) ℝ := B₄.submatrix id e4
    let S₄inv : Matrix (Fin 4) (Fin 2 ⊕ Fin 2) ℝ := B₄inv.submatrix e4 id
    have hS4_mul : S₄ * S₄inv = 1 := by
      ext i j
      simp only [S₄, S₄inv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      rw [e4.sum_comp (fun q ↦ B₄ i q * B₄inv q j)]
      simpa [Matrix.mul_apply] using congrFun (congrFun hB4_left i) j
    have hS4_mul' : S₄inv * S₄ = 1 := by
      ext i j
      have h := congrFun (congrFun hB4_right (e4 i)) (e4 j)
      simpa [S₄, S₄inv, Matrix.mul_apply, Matrix.one_apply, e4.injective.eq_iff] using h
    have hSmat_eq : (sampleRandD ω).Smat = (Matrix.fromCols S₄ 0).submatrix id e5 := by
      ext (i | i) k <;> fin_cases i <;> fin_cases k <;>
        simp [sampleRandD, sampleRandU, sampleRandX, S₄, B₄, U₁, M, e4, e5,
          Matrix.vecHead, Matrix.vecTail]
    let Q : Matrix (Fin 5) (Fin 2 ⊕ Fin 2) ℝ := (Matrix.fromRows S₄inv 0).submatrix e5 id
    have hSQ : (sampleRandD ω).Smat * Q = 1 := by
      rw [hSmat_eq]
      ext i j
      simp only [Q, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      rw [e5.sum_comp (fun q ↦ (Matrix.fromCols S₄ 0) i q * (Matrix.fromRows S₄inv 0) q j)]
      have hmul : Matrix.fromCols S₄ (0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 1) ℝ) *
          Matrix.fromRows S₄inv (0 : Matrix (Fin 1) (Fin 2 ⊕ Fin 2) ℝ) = 1 := by
        rw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, add_zero, hS4_mul]
      simpa [Matrix.mul_apply] using congrFun (congrFun hmul i) j
    have hQS : Q * (sampleRandD ω).Smat = Matrix.diagonal ![1, 1, 1, 1, 0] := by
      rw [hSmat_eq]
      ext k l
      have hblk : Matrix.fromRows S₄inv (0 : Matrix (Fin 1) (Fin 2 ⊕ Fin 2) ℝ) *
          Matrix.fromCols S₄ (0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 1) ℝ) =
          Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 0 := by
        rw [Matrix.fromRows_mul_fromCols, hS4_mul', Matrix.mul_zero, Matrix.zero_mul,
          Matrix.zero_mul]
      have hkl := congrFun (congrFun hblk (e5 k)) (e5 l)
      simp only [Q, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      rw [← Matrix.mul_apply, hkl]
      fin_cases k <;> fin_cases l <;> simp [e5]
    have hQSH : (Q * (sampleRandD ω).Smat).IsHermitian := by
      rw [hQS]
      ext i j
      simp [Matrix.diagonal_apply]
      split_ifs <;> simp_all
    have hSQH : ((sampleRandD ω).Smat * Q).IsHermitian := by
      rw [hSQ]; exact Matrix.isHermitian_one
    have hPinv : (sampleRandD ω).Smat.pinv = Q :=
      Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
        ⟨by rw [hSQ, Matrix.one_mul], by rw [Matrix.mul_assoc, hSQ, Matrix.mul_one], hSQH, hQSH⟩
    rw [TrajectoryDataset.dataRowProj_def, hPinv, hQS, sampleRefD_pinv_and_proj.2.1]
  obtain ⟨hρ_pos, hprob_le, _⟩ := dust_pipeline_sample_probability.{0, 0}
    (n := 2) (m := 2) (T := 5) (by norm_num)
    sampleRefD sampleRefD_pinv_and_proj.1 (Pξ := 1) Matrix.PosDef.one hG hreal hΞ hproj
    (δ_est := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨sampleRefA, sampleRefB, 1, sampleRefD, Ω_data, inferInstance, P_data, inferInstance,
    G, sampleRandD, 1 / 2, hAne, hBne, Matrix.PosDef.one, sampleRefD_pinv_and_proj.1,
    sampleRefD_pinv_and_proj.2.2, hG, hreal, hΞ, hproj, ⟨by norm_num, by norm_num⟩,
    hρ_pos, hprob_le⟩

end Papers.arxiv_2408_02777
