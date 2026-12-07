module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilin Mo and Bruno Sinopoli, "Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations", arXiv:1005.2442 (v1), https://arxiv.org/abs/1005.2442v1. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1005_2442.DegenerateOrderTwoAlg
public import Papers.arxiv_1005_2442.NonDegenerate

/-!
# Critical Arrival Probabilities for Unstable Second-Order Degenerate Systems

This module formalizes the Section VI characterization of the critical arrival probability for
unstable second-order degenerate Kalman filtering systems with intermittent observations in Yilin Mo
and Bruno Sinopoli, *Towards Finding the Critical Value for Kalman Filtering with Intermittent
Observations* (`arXiv:1005.2442v1`):

## Main declarations

All declarations live in `namespace Papers.arxiv_1005_2442`:

- **Rational-phase unstable degenerate systems**:
  `theorem_criticalvaluefordegsystem_diagonal`, `theorem_criticalvaluefordegsystem`,
  `theorem_criticalvaluefordegsystem_real`.
- **Irrational-phase unstable degenerate systems**:
  `theorem_criticalvaluefordegsystem2_diagonal`, `theorem_criticalvaluefordegsystem2`,
  `theorem_criticalvaluefordegsystem2_real`.

## Source correspondence

`journal2009kalman.tex`:
- Section VI (`\label{theorem:criticalvaluefordegsystem}`, `\eqref{eq:critvaluefor2degenerate}`,
  lines 928–937 & 948–1068): `theorem_criticalvaluefordegsystem_diagonal`,
  `theorem_criticalvaluefordegsystem`, `theorem_criticalvaluefordegsystem_real`.
- Section VI (`\label{theorem:criticalvaluefordegsystem2}`, `\eqref{eq:critvaluefor2degenerate2}`,
  lines 939–947 & 1070–1111): `theorem_criticalvaluefordegsystem2_diagonal`,
  `theorem_criticalvaluefordegsystem2`, `theorem_criticalvaluefordegsystem2_real`.

## Formalization Notes

See `Papers/arxiv_1005_2442/SecondOrderDichotomy.lean` and `README.md#formalization-notes` for
compiling counterexamples to the Section III and Section VI statement and proof discrepancies.
-/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder Topology

/-! ### 1. Measurability, Shift Invariance, and Congruence Transfer -/

section BridgeHelpers

private def mulLRCLM {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] (L R : Matrix n n 𝕜) :
    Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 where
  toFun M := L * M * R
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

private lemma intermittentRiccati_zero_succ_eq_self {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜) (γ : ℕ → Bool) (k : ℕ) :
    intermittentRiccati A C Q 0 R γ (k + 1) =
      intermittentRiccati A C Q Q R (fun i ↦ γ (i + 1)) k := by
  rw [show k + 1 = 1 + k by omega, intermittentRiccati_add, intermittentRiccati_succ,
    intermittentRiccati_zero, intermittentKalmanStep_zero_prior]
  exact intermittentRiccati_congr A C Q Q R fun i _ ↦ by rw [add_comm 1 i]

private lemma expectedIntermittentRiccati_zero_succ_eq_self {n m 𝕜 : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜) (p : ℝ) (k : ℕ) :
    expectedIntermittentRiccati A C Q 0 R p (k + 1) =
      expectedIntermittentRiccati A C Q Q R p k := by
  let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) := Fin.consEquiv (fun _ ↦ Bool)
  rw [expectedIntermittentRiccati_def, ← Fintype.sum_equiv e _
    (fun σ ↦ (bernoulliPrefixProb p σ : 𝕜) •
      intermittentRiccati A C Q 0 R (fun i ↦ if h : i < k + 1 then σ ⟨i, h⟩ else false)
        (k + 1)) (fun _ ↦ rfl),
    Fintype.sum_prod_type, expectedIntermittentRiccati_def]
  have hprob : ∀ b : Bool, ∀ τ : Fin k → Bool,
      bernoulliPrefixProb p (e (b, τ)) = (if b then p else 1 - p) * bernoulliPrefixProb p τ := by
    intro b τ
    simp only [e, Fin.consEquiv_apply, bernoulliPrefixProb_def, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
  have hric : ∀ b : Bool, ∀ τ : Fin k → Bool,
      intermittentRiccati A C Q 0 R
          (fun i ↦ if h : i < k + 1 then e (b, τ) ⟨i, h⟩ else false) (k + 1) =
        intermittentRiccati A C Q Q R (fun i ↦ if h : i < k then τ ⟨i, h⟩ else false) k := by
    intro b τ
    rw [intermittentRiccati_zero_succ_eq_self]
    refine intermittentRiccati_congr A C Q Q R fun i hi ↦ ?_
    have hi1 : i + 1 < k + 1 := by omega
    have hcast : (⟨i + 1, hi1⟩ : Fin (k + 1)) = (⟨i, hi⟩ : Fin k).succ := rfl
    simp only [hi, hi1, ↓reduceDIte, e, Fin.consEquiv_apply, hcast, Fin.cons_succ]
  simp_rw [hprob, hric, RCLike.ofReal_mul, ← smul_smul, ← Finset.smul_sum, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, ← add_smul, ← RCLike.ofReal_add, add_sub_cancel,
    RCLike.ofReal_one, one_smul]

private lemma isExpectedRiccatiBounded_of_zero_prior {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) {Q P₀ : Matrix n n 𝕜}
    {R : Matrix m m 𝕜} (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hbdd : IsExpectedRiccatiBounded A C Q P₀ R p) :
    IsExpectedRiccatiBounded A C Q Q R p := by
  obtain ⟨M, hM_psd, hM⟩ := hbdd
  refine ⟨M, hM_psd, fun k ↦ ?_⟩
  have hle : expectedIntermittentRiccati A C Q Q R p k ≤
      expectedIntermittentRiccati A C Q P₀ R p (k + 1) := by
    rw [← expectedIntermittentRiccati_zero_succ_eq_self]
    exact expectedIntermittentRiccati_mono A C PosSemidef.zero hP₀.nonneg hQ le_rfl hR le_rfl
      hp (k + 1)
  rw [le_iff] at hle
  simpa only [sub_add_sub_cancel] using (hM (k + 1)).add hle

private lemma measurable_phaseGramian {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ = 1) :
    Measurable (phaseGramian r z) := by
  rw [Matrix.measurable_iff]; intro a b
  have hlim : Tendsto (fun N (η : ℕ → Bool) ↦ (∑ i ∈ Finset.range N,
      if η i then (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) • phaseRankOne z i else 0) a b) atTop
      (𝓝 (fun η ↦ phaseGramian r z η a b)) := by
    rw [tendsto_pi_nhds]; intro η
    have hsum := (summable_phaseGramian_term hr hz η).hasSum.tendsto_sum_nat
    exact (continuous_apply_apply a b).continuousAt.tendsto.comp hsum
  refine measurable_of_tendsto_metrizable (fun N ↦ ?_) hlim
  simp only [Matrix.sum_apply]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hdiscr : Measurable (fun x : Bool ↦
      (if x = true then (((r ^ (2 * (i + 1)))⁻¹ : ℝ) : ℂ) • phaseRankOne z i else 0) a b) :=
    Measurable.of_discrete
  exact hdiscr.comp (measurable_pi_apply i)

private lemma measurable_matrix_inv_fin2 {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Matrix (Fin 2) (Fin 2) ℂ} (hf : Measurable f) :
    Measurable (fun ω ↦ (f ω)⁻¹) := by
  rw [Matrix.measurable_iff]; intro a b
  have hdet : Measurable (fun ω ↦ (f ω).det) := by
    simp_rw [Matrix.det_fin_two]
    have h00 := Matrix.measurable_iff.mp hf 0 0
    have h11 := Matrix.measurable_iff.mp hf 1 1
    have h01 := Matrix.measurable_iff.mp hf 0 1
    have h10 := Matrix.measurable_iff.mp hf 1 0
    exact (h00.mul h11).sub (h01.mul h10)
  have hadj : Measurable (fun ω ↦ (f ω).adjugate a b) := by
    fin_cases a <;> fin_cases b
    · simpa [Matrix.adjugate_fin_two] using Matrix.measurable_iff.mp hf 1 1
    · simpa [Matrix.adjugate_fin_two] using Matrix.measurable_iff.mp hf 0 1
    · simpa [Matrix.adjugate_fin_two] using Matrix.measurable_iff.mp hf 1 0
    · simpa [Matrix.adjugate_fin_two] using Matrix.measurable_iff.mp hf 0 0
  have hinv_eq : (fun ω ↦ (f ω)⁻¹ a b) = fun ω ↦ ((f ω).det)⁻¹ * (f ω).adjugate a b := by
    ext ω; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hinv_eq]; exact hdet.inv.mul hadj

private lemma posSemidef_fin2_norm_entry_le_re_trace {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.PosSemidef) (a b : Fin 2) : ‖M a b‖ ≤ Complex.re M.trace := by
  have h00 : 0 ≤ Complex.re (M 0 0) := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := 0))).1
  have h11 : 0 ≤ Complex.re (M 1 1) := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := 1))).1
  have h00_im : Complex.im (M 0 0) = 0 := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := 0))).2.symm
  have h11_im : Complex.im (M 1 1) = 0 := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := 1))).2.symm
  have htr : Complex.re M.trace = Complex.re (M 0 0) + Complex.re (M 1 1) := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have h00_le : ‖M 0 0‖ ≤ Complex.re M.trace := by
    have hM00 : M 0 0 = (Complex.re (M 0 0) : ℂ) := Complex.ext rfl (by simp [h00_im])
    rw [hM00, Complex.norm_real, Real.norm_of_nonneg h00, htr]; linarith
  have h11_le : ‖M 1 1‖ ≤ Complex.re M.trace := by
    have hM11 : M 1 1 = (Complex.re (M 1 1) : ℂ) := Complex.ext rfl (by simp [h11_im])
    rw [hM11, Complex.norm_real, Real.norm_of_nonneg h11, htr]; linarith
  have h10_eq : M 1 0 = star (M 0 1) := by
    simpa [conjTranspose_apply] using (congrFun (congrFun hM.isHermitian.eq 1) 0).symm
  have hdet_nn : 0 ≤ Complex.re M.det := by
    have hdet := hM.det_nonneg
    rw [Complex.nonneg_iff] at hdet; exact hdet.1
  have hdet_eq : Complex.re M.det =
      Complex.re (M 0 0) * Complex.re (M 1 1) - ‖M 0 1‖ ^ 2 := by
    have hM00 : M 0 0 = (Complex.re (M 0 0) : ℂ) := Complex.ext rfl (by simp [h00_im])
    have hM11 : M 1 1 = (Complex.re (M 1 1) : ℂ) := Complex.ext rfl (by simp [h11_im])
    rw [Matrix.det_fin_two, hM00, hM11, h10_eq, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
    simp only [Complex.ofReal_re]
  have h01_le : ‖M 0 1‖ ≤ Complex.re M.trace := by
    have hsq : ‖M 0 1‖ ^ 2 ≤ Complex.re (M 0 0) * Complex.re (M 1 1) := by linarith
    have h0_tr : Complex.re (M 0 0) ≤ Complex.re M.trace := by linarith
    have h1_tr : Complex.re (M 1 1) ≤ Complex.re M.trace := by linarith
    have hsq2 : ‖M 0 1‖ ^ 2 ≤ (Complex.re M.trace) ^ 2 := by nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by linarith) hsq2
  fin_cases a <;> fin_cases b
  · exact h00_le
  · exact h01_le
  · simpa [h10_eq, norm_star] using h01_le
  · exact h11_le

private lemma infiniteIntermittentGramian_eq_zeroIndexedShift {n m 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜]
    (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool) :
    infiniteIntermittentGramian A C γ = zeroIndexedInfiniteGramian A C (fun i ↦ γ (i + 1)) := by
  rw [infiniteIntermittentGramian_def, zeroIndexedInfiniteGramian_def]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : γ (i + 1) = true
  · simp [hi, infiniteGramianTerm_def, Matrix.mul_assoc]
  · simp [hi]

private lemma isInfiniteGramianInvIntegrable_iff_phaseGramian {m : Type*} [Fintype m]
    {lam : Fin 2 → ℂ} {C : Matrix m (Fin 2) ℂ}
    (hdet : IsComplexDetectable (diagonal lam) C) (hunst : 1 < ‖lam 0‖)
    (heq : ‖lam 0‖ = ‖lam 1‖) (hrank : C.rank < 2)
    {φ : ℝ} (hz_phase : lam 1 = lam 0 * Complex.exp (Complex.I * φ))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let r : ℝ := ‖lam 0‖
    let z : ℂ := Complex.exp (Complex.I * φ)
    let μ := bernoulliSeqMeasure p
    IsInfiniteGramianInvIntegrable (diagonal lam) C p ↔
      (∀ᵐ η ∂μ, (phaseGramian r z η).PosDef) ∧
      Integrable (fun η ↦ Complex.re ((phaseGramian r z η)⁻¹).trace) μ := by
  open scoped Matrix.Norms.Elementwise Papers.arxiv_1005_2442 in
  intro r z μ
  obtain ⟨_, _, D, hD_unit, hD_comm, hC_eq⟩ :=
    degenerate_fin2_gram_congruence hdet hunst.le heq hrank
  have hz : ‖z‖ = 1 := by
    dsimp only [z]; rw [mul_comm Complex.I (φ : ℂ)]; exact Complex.norm_exp_ofReal_mul_I φ
  let shift : (ℕ → Bool) → (ℕ → Bool) := fun γ i ↦ γ (i + 1)
  have hmp : MeasurePreserving shift μ μ := by
    dsimp only [μ, bernoulliSeqMeasure_def]; exact measurePreserving_shift_bernoulliBoolMeasure hp
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_bernoulliSeqMeasure hp
  have hG_eq : ∀ γ : ℕ → Bool,
      infiniteIntermittentGramian (diagonal lam) C γ = Dᴴ * phaseGramian r z (shift γ) * D :=
    fun γ ↦ by
      rw [infiniteIntermittentGramian_eq_zeroIndexedShift,
        zeroIndexedInfiniteGramian_eq_conj_phaseGramian hunst hz hz_phase hD_comm hC_eq]
  have hpd_conj : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (Dᴴ * M * D).PosDef ↔ M.PosDef := fun M ↦ by
    rw [← star_eq_conjTranspose]
    exact Matrix.IsUnit.posDef_star_left_conjugate_iff (x := M) hD_unit
  have hΞ_meas : Measurable (phaseGramian r z) := measurable_phaseGramian hunst hz
  have hΞ_inv_meas : Measurable (fun η ↦ (phaseGramian r z η)⁻¹) :=
    measurable_matrix_inv_fin2 hΞ_meas
  have hD_conj_meas : Measurable (fun η ↦ (Dᴴ * phaseGramian r z η * D)⁻¹) :=
    measurable_matrix_inv_fin2 ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const |>.measurable.comp hΞ_meas)
  have hset_meas : MeasurableSet {η : ℕ → Bool | (phaseGramian r z η).PosDef} := by
    have hdet_re_meas : Measurable (fun η ↦ Complex.re (phaseGramian r z η).det) := by
      refine Complex.continuous_re.measurable.comp ?_
      simp_rw [Matrix.det_fin_two]
      exact ((Matrix.measurable_iff.mp hΞ_meas 0 0).mul (Matrix.measurable_iff.mp hΞ_meas 1 1)).sub
        ((Matrix.measurable_iff.mp hΞ_meas 0 1).mul (Matrix.measurable_iff.mp hΞ_meas 1 0))
    have heq_set : {η : ℕ → Bool | (phaseGramian r z η).PosDef} =
        {η : ℕ → Bool | 0 < Complex.re (phaseGramian r z η).det} := by
      ext η; exact posDef_phaseGramian_iff hunst hz η
    rw [heq_set]; exact measurableSet_lt measurable_const hdet_re_meas
  have hae_pd_iff : (∀ᵐ γ ∂μ, (infiniteIntermittentGramian (diagonal lam) C γ).PosDef) ↔
      (∀ᵐ η ∂μ, (phaseGramian r z η).PosDef) := by
    have h1 : (∀ᵐ γ ∂μ, (infiniteIntermittentGramian (diagonal lam) C γ).PosDef) ↔
        ∀ᵐ γ ∂μ, shift γ ∈ {η : ℕ → Bool | (phaseGramian r z η).PosDef} :=
      eventually_congr (Eventually.of_forall fun γ ↦ by rw [hG_eq γ, hpd_conj]; rfl)
    rw [h1]
    nth_rw 2 [← hmp.map_eq]
    exact (ae_map_iff hmp.measurable.aemeasurable hset_meas).symm
  have hDdet := (Matrix.isUnit_iff_isUnit_det D).mp hD_unit
  have hDinv_h1 : Dᴴ * (D⁻¹)ᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using
      congrArg conjTranspose (nonsing_inv_mul D hDdet)
  have hDinv_h2 : (D⁻¹)ᴴ * Dᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using
      congrArg conjTranspose (mul_nonsing_inv D hDdet)
  have hD_inv_eq : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, M.PosDef →
      (Dᴴ * M * D)⁻¹ = D⁻¹ * M⁻¹ * (D⁻¹)ᴴ := fun {M} hM ↦ by
    refine Matrix.inv_eq_right_inv ?_
    have hMdet := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    calc (Dᴴ * M * D) * (D⁻¹ * M⁻¹ * (D⁻¹)ᴴ)
        = Dᴴ * (M * ((D * D⁻¹) * M⁻¹)) * (D⁻¹)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv D hDdet, Matrix.one_mul, mul_nonsing_inv M hMdet,
          Matrix.mul_one, hDinv_h1]
  have hmeas_2 : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have hbor_2 : BorelSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (BorelSpace (Fin 2 → Fin 2 → ℂ))
  constructor
  · rintro ⟨hae_pd, hint⟩
    have hae_ξ : ∀ᵐ η ∂μ, (phaseGramian r z η).PosDef := hae_pd_iff.mp hae_pd
    refine ⟨hae_ξ, ?_⟩
    have hint_D : Integrable (fun η ↦ (Dᴴ * phaseGramian r z η * D)⁻¹) μ := by
      have hcomp : Integrable (fun γ ↦ (Dᴴ * phaseGramian r z (shift γ) * D)⁻¹) μ :=
        hint.congr (Eventually.of_forall fun γ ↦ by dsimp only; rw [hG_eq γ])
      have hmap : Integrable (fun η ↦ (Dᴴ * phaseGramian r z η * D)⁻¹) (Measure.map shift μ) :=
        (integrable_map_measure hD_conj_meas.aestronglyMeasurable
          hmp.measurable.aemeasurable).mpr hcomp
      rwa [hmp.map_eq] at hmap
    have hint_ξ : Integrable (fun η ↦ (phaseGramian r z η)⁻¹) μ := by
      refine ((mulLRCLM D Dᴴ).integrable_comp hint_D).congr (hae_ξ.mono fun η hη ↦ ?_)
      change D * (Dᴴ * phaseGramian r z η * D)⁻¹ * Dᴴ = (phaseGramian r z η)⁻¹
      rw [hD_inv_eq hη]
      calc D * (D⁻¹ * (phaseGramian r z η)⁻¹ * (D⁻¹)ᴴ) * Dᴴ
          = (D * D⁻¹) * (phaseGramian r z η)⁻¹ * ((D⁻¹)ᴴ * Dᴴ) := by simp only [Matrix.mul_assoc]
        _ = (phaseGramian r z η)⁻¹ := by
            rw [mul_nonsing_inv D hDdet, hDinv_h2, Matrix.one_mul, Matrix.mul_one]
    exact Complex.reCLM.integrable_comp
      ((traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap.integrable_comp hint_ξ)
  · rintro ⟨hae_ξ, hint_tr⟩
    have hae_pd : ∀ᵐ γ ∂μ, (infiniteIntermittentGramian (diagonal lam) C γ).PosDef :=
      hae_pd_iff.mpr hae_ξ
    refine ⟨hae_pd, ?_⟩
    have hint_ξ : Integrable (fun η ↦ (phaseGramian r z η)⁻¹) μ := by
      refine Integrable.mono' hint_tr hΞ_inv_meas.aestronglyMeasurable ?_
      filter_upwards [hae_ξ] with η hη
      have hre_nn : 0 ≤ Complex.re ((phaseGramian r z η)⁻¹).trace := by
        have ht := hη.inv.posSemidef.trace_nonneg
        rw [Complex.nonneg_iff] at ht; exact ht.1
      rw [Matrix.norm_le_iff hre_nn]
      intro a b; exact posSemidef_fin2_norm_entry_le_re_trace hη.inv.posSemidef a b
    have hint_D : Integrable (fun η ↦ (Dᴴ * phaseGramian r z η * D)⁻¹) μ :=
      ((mulLRCLM D⁻¹ (D⁻¹)ᴴ).integrable_comp hint_ξ).congr
        (hae_ξ.mono fun η hη ↦ (hD_inv_eq hη).symm)
    have hint_shift : Integrable (fun γ ↦ (Dᴴ * phaseGramian r z (shift γ) * D)⁻¹) μ := by
      refine (integrable_map_measure hD_conj_meas.aestronglyMeasurable
        hmp.measurable.aemeasurable).mp ?_
      rwa [hmp.map_eq]
    exact hint_shift.congr (Eventually.of_forall fun γ ↦ by dsimp only; rw [hG_eq γ])

end BridgeHelpers

/-! ### 2. Rational Phase Critical Value -/

section RationalDegenerate

private lemma summable_pair_inv_pow_ite {r : ℝ} (hr : 1 < r) (P : ℕ → ℕ → Prop)
    [∀ i j, Decidable (P i j)] :
    Summable (fun p : ℕ × ℕ ↦
      if P p.1 p.2 then (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ else 0) := by
  have h1 : Summable (fun i : ℕ ↦ (r ^ (2 * (i + 1)))⁻¹) := by
    have hgeom : Summable (fun i : ℕ ↦ (r ^ 2)⁻¹ * ((r ^ 2)⁻¹) ^ i) :=
      (summable_geometric_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by nlinarith))).mul_left _
    exact hgeom.congr fun i ↦ by rw [← pow_succ', inv_pow, ← pow_mul]
  exact Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity)
    (fun p ↦ by split_ifs; exacts [le_rfl, by positivity])
    (summable_mul_of_summable_norm h1.norm h1.norm)

private lemma isInfiniteGramianInvIntegrable_deg_rat_iff {m : Type*} [Fintype m]
    {lam : Fin 2 → ℂ} {C : Matrix m (Fin 2) ℂ}
    (hdet : IsComplexDetectable (diagonal lam) C) (hunst : 1 < ‖lam 0‖)
    (heq : ‖lam 0‖ = ‖lam 1‖) (hrank : C.rank < 2)
    {φ : ℝ} (hphase : lam 1 = lam 0 * Complex.exp (Complex.I * φ))
    {p_num q : ℕ} (hp_pos : 0 < p_num) (hpq : p_num < q) (hcop : Nat.Coprime p_num q)
    (hφ_rat : φ / (2 * Real.pi) = (p_num : ℝ) / (q : ℝ))
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    IsInfiniteGramianInvIntegrable (diagonal lam) C p ↔
      1 - ‖lam 0‖ ^ (-((2 * (q : ℝ)) / ((q : ℝ) - 1))) < p := by
  have hq2 : 2 ≤ q := by omega
  let r : ℝ := ‖lam 0‖
  let z : ℂ := Complex.exp (Complex.I * φ)
  let μ := bernoulliSeqMeasure p
  let S : Set ℕ := {d : ℕ | ¬ q ∣ d}
  have hz : ‖z‖ = 1 := by
    dsimp only [z]; rw [mul_comm Complex.I (φ : ℂ)]; exact Complex.norm_exp_ofReal_mul_I φ
  have hS0 : 0 ∉ S := fun h ↦ h (dvd_zero q)
  have hSinf : S.Infinite := Set.infinite_iff_exists_gt.mpr fun N ↦ by
    refine ⟨N * q + 1, fun hdvd ↦ ?_, by nlinarith⟩
    have hmod : (N * q + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at hmod
    exact one_ne_zero hmod
  have hae_hits : ∀ᵐ η ∂μ, (∃ i : ℕ, η i = true) ∧
      (∃ j : ℕ, firstHit η < j ∧ j - firstHit η ∈ S ∧ η j = true) := by
    simpa [μ, bernoulliSeqMeasure_def] using ae_exists_secondFilteredHit hp hS0 hSinf
  let c_lo : ℝ := 2 - 2 * Real.cos (2 * Real.pi / (q : ℝ))
  have hc_lo_pos : 0 < c_lo :=
    (two_sub_two_re_exp_bounds_rat (by omega) hcop hφ_rat (d := 1)
      (Nat.not_dvd_of_pos_of_lt zero_lt_one (by omega))).1
  have hr2_gt1 : 1 < r ^ 2 := by nlinarith
  let C_r : ℝ := (1 - (r ^ 2)⁻¹)⁻¹
  have hCr_pos : 0 < C_r := inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr2_gt1))
  let K_lo : ℝ := 1 / (2 * C_r ^ 2)
  let K_hi : ℝ := 2 * C_r / c_lo
  have hK_lo_pos : 0 < K_lo := by positivity
  have hK_hi_pos : 0 < K_hi := by positivity
  have hpt : ∀ η : ℕ → Bool, (∃ i : ℕ, η i = true) →
      (∃ j : ℕ, firstHit η < j ∧ j - firstHit η ∈ S ∧ η j = true) →
      (phaseGramian r z η).PosDef ∧
      K_lo * (r ^ 2) ^ (secondFilteredHit S η + 1) ≤ Complex.re ((phaseGramian r z η)⁻¹).trace ∧
      Complex.re ((phaseGramian r z η)⁻¹).trace ≤ K_hi * (r ^ 2) ^ (secondFilteredHit S η + 1) := by
    intro η h1 h2
    let t₁ := firstHit η
    let t₂ := secondFilteredHit S η
    have htr_eq : Complex.re (phaseGramian r z η).trace =
        ∑' i : ℕ, if η i then 2 * (r ^ (2 * (i + 1)))⁻¹ else 0 := by
      rw [trace_phaseGramian hunst hz η, Complex.ofReal_re, ← tsum_mul_left]
      exact tsum_congr fun i ↦ by split_ifs <;> ring
    have htr_bds := two_mul_tsum_gamma_inv_pow_bounds hunst h1
    rw [← htr_eq] at htr_bds
    have hdet_summ : Summable (fun p : ℕ × ℕ ↦
        if p.1 < p.2 ∧ η p.1 = true ∧ η p.2 = true ∧ ¬ q ∣ (p.2 - p.1) then
          (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ else 0) :=
      summable_pair_inv_pow_ite hunst fun i j ↦ i < j ∧ η i = true ∧ η j = true ∧ ¬ q ∣ (j - i)
    have hdet_eq : Complex.re (phaseGramian r z η).det =
        ∑' i : ℕ, ∑' j : ℕ,
          if i < j ∧ η i = true ∧ η j = true ∧ ¬ q ∣ (j - i) then
            (r ^ (2 * (i + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ *
              (2 - 2 * Complex.re (z ^ (j - i)))
          else 0 := by
      rw [re_det_phaseGramian (r := r) hunst hz η]
      refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
      dsimp only [z]
      by_cases hcond : i < j ∧ η i = true ∧ η j = true
      · by_cases hd : q ∣ (j - i)
        · have h0 := (two_sub_two_re_exp_eq_zero_iff (by omega) hcop hφ_rat (j - i)).mpr hd
          simp only [hcond, hd, not_true_eq_false, and_false, ↓reduceIte, and_self, h0, mul_zero]
        · simp only [hcond, hd, not_false_eq_true, and_self, ↓reduceIte]
      · have hcond' : ¬ (i < j ∧ η i = true ∧ η j = true ∧ ¬ q ∣ (j - i)) :=
          fun h ↦ hcond ⟨h.1, h.2.1, h.2.2.1⟩
        simp only [hcond, hcond', ↓reduceIte]
    have hdet_c_summ : Summable (fun p : ℕ × ℕ ↦
        if p.1 < p.2 ∧ η p.1 = true ∧ η p.2 = true ∧ ¬ q ∣ (p.2 - p.1) then
          (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ *
            (2 - 2 * Complex.re (z ^ (p.2 - p.1)))
        else 0) := by
      refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) (hdet_summ.mul_left 4)
      · split_ifs with h
        · have hbd := two_sub_two_re_exp_bounds_rat (by omega) hcop hφ_rat h.2.2.2
          have hnn : 0 ≤ 2 - 2 * Complex.re (z ^ (p.2 - p.1)) := hc_lo_pos.le.trans hbd.2.1
          positivity
        · exact le_rfl
      · split_ifs with h
        · have hbd := two_sub_two_re_exp_bounds_rat (by omega) hcop hφ_rat h.2.2.2
          calc (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ *
                (2 - 2 * Complex.re (z ^ (p.2 - p.1)))
              ≤ (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ * 4 :=
                mul_le_mul_of_nonneg_left hbd.2.2 (by positivity)
            _ = 4 * ((r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹) := by ring
        · simp
    have hdet_sum_eq_pair : (∑' i : ℕ, ∑' j : ℕ,
        if i < j ∧ η i = true ∧ η j = true ∧ ¬ q ∣ (j - i) then
          (r ^ (2 * (i + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ else 0) =
        ∑' p : ℕ × ℕ,
          if p.1 < p.2 ∧ η p.1 = true ∧ η p.2 = true ∧ ¬ q ∣ (p.2 - p.1) then
            (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ else 0 :=
      (hdet_summ.tsum_prod).symm
    have hdet_re_eq_pair : Complex.re (phaseGramian r z η).det =
        ∑' p : ℕ × ℕ,
          if p.1 < p.2 ∧ η p.1 = true ∧ η p.2 = true ∧ ¬ q ∣ (p.2 - p.1) then
            (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ *
              (2 - 2 * Complex.re (z ^ (p.2 - p.1)))
          else 0 := by
      rw [hdet_eq, hdet_c_summ.tsum_prod]
    have hdet_lo_sum : c_lo * (∑' i : ℕ, ∑' j : ℕ,
        if i < j ∧ η i = true ∧ η j = true ∧ ¬ q ∣ (j - i) then
          (r ^ (2 * (i + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ else 0) ≤
        Complex.re (phaseGramian r z η).det := by
      rw [hdet_sum_eq_pair, hdet_re_eq_pair, ← tsum_mul_left]
      refine (hdet_summ.mul_left c_lo).tsum_le_tsum (fun p ↦ ?_) hdet_c_summ
      split_ifs with h
      · have hbd := two_sub_two_re_exp_bounds_rat (by omega) hcop hφ_rat h.2.2.2
        calc c_lo * ((r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹)
            = (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ * c_lo := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hbd.2.1 (by positivity)
      · simp
    have hdet_hi_sum : Complex.re (phaseGramian r z η).det ≤
        4 * ∑' i : ℕ, ∑' j : ℕ,
          if i < j ∧ η i = true ∧ η j = true ∧ ¬ q ∣ (j - i) then
            (r ^ (2 * (i + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ else 0 := by
      rw [hdet_sum_eq_pair, hdet_re_eq_pair, ← tsum_mul_left]
      refine hdet_c_summ.tsum_le_tsum (fun p ↦ ?_) (hdet_summ.mul_left 4)
      split_ifs with h
      · have hbd := two_sub_two_re_exp_bounds_rat (by omega) hcop hφ_rat h.2.2.2
        calc (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ *
              (2 - 2 * Complex.re (z ^ (p.2 - p.1)))
            ≤ (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ * 4 :=
              mul_le_mul_of_nonneg_left hbd.2.2 (by positivity)
          _ = _ := by ring
      · simp
    have hpair_lo := le_tsum_gamma_filtered_pair_sum hunst S h1 h2
    have hpair_hi := tsum_gamma_not_dvd_pair_sum_le hunst q η
    have hdet_lo : c_lo * ((r ^ (2 * (t₁ + 1)))⁻¹ * (r ^ (2 * (t₂ + 1)))⁻¹) ≤
        Complex.re (phaseGramian r z η).det :=
      (mul_le_mul_of_nonneg_left hpair_lo hc_lo_pos.le).trans hdet_lo_sum
    have hdet_hi : Complex.re (phaseGramian r z η).det ≤
        4 * C_r ^ 2 * ((r ^ (2 * (t₁ + 1)))⁻¹ * (r ^ (2 * (t₂ + 1)))⁻¹) :=
      hdet_hi_sum.trans (by
        have h := mul_le_mul_of_nonneg_left hpair_hi (by norm_num : (0 : ℝ) ≤ 4)
        simpa [C_r, S, mul_assoc] using h)
    have hdet_pos : 0 < Complex.re (phaseGramian r z η).det :=
      lt_of_lt_of_le (by positivity) hdet_lo
    have hpd : (phaseGramian r z η).PosDef := (posDef_phaseGramian_iff hunst hz η).mpr hdet_pos
    have htr_inv := (re_trace_inv_phaseGramian hunst hz hpd).2
    let u₁ : ℝ := (r ^ (2 * (t₁ + 1)))⁻¹
    let u₂ : ℝ := (r ^ (2 * (t₂ + 1)))⁻¹
    have hu1_pos : 0 < u₁ := by positivity
    have hu2_pos : 0 < u₂ := by positivity
    have hpow_eq : u₂⁻¹ = (r ^ 2) ^ (t₂ + 1) := by dsimp [u₂]; rw [inv_inv, pow_mul]
    have h_lo_bd : K_lo * (r ^ 2) ^ (t₂ + 1) ≤ Complex.re ((phaseGramian r z η)⁻¹).trace := by
      rw [htr_inv]
      calc K_lo * (r ^ 2) ^ (t₂ + 1)
          = (2 * u₁) / (4 * C_r ^ 2 * (u₁ * u₂)) := by
            rw [← hpow_eq]; dsimp only [K_lo]
            have h1 := hu1_pos.ne'; have h2 := hu2_pos.ne'; have h3 := hCr_pos.ne'
            field_simp [h1, h2, h3]; ring
        _ ≤ Complex.re (phaseGramian r z η).trace / Complex.re (phaseGramian r z η).det :=
            div_le_div₀ (by linarith [Complex.ofReal_re 0, htr_bds.1, hu1_pos]) htr_bds.1
              hdet_pos hdet_hi
    have h_hi_bd : Complex.re ((phaseGramian r z η)⁻¹).trace ≤ K_hi * (r ^ 2) ^ (t₂ + 1) := by
      rw [htr_inv]
      calc Complex.re (phaseGramian r z η).trace / Complex.re (phaseGramian r z η).det
          ≤ (2 * C_r * u₁) / (c_lo * (u₁ * u₂)) := by
            refine div_le_div₀ (by positivity) ?_
              (mul_pos hc_lo_pos (mul_pos hu1_pos hu2_pos)) hdet_lo
            simpa [C_r, u₁, div_eq_mul_inv, mul_assoc] using htr_bds.2
        _ = K_hi * (r ^ 2) ^ (t₂ + 1) := by
            rw [← hpow_eq]; dsimp only [K_hi]
            have h1 := hu1_pos.ne'; have h2 := hu2_pos.ne'; have h3 := hc_lo_pos.ne'
            field_simp [h1, h2, h3]
    exact ⟨hpd, h_lo_bd, h_hi_bd⟩
  have hae_pd : ∀ᵐ η ∂μ, (phaseGramian r z η).PosDef := hae_hits.mono fun η h ↦ (hpt η h.1 h.2).1
  have htr_meas : Measurable (fun η ↦ Complex.re ((phaseGramian r z η)⁻¹).trace) := by
    refine Complex.continuous_re.measurable.comp ?_
    simp_rw [Matrix.trace]
    have hinv_m := measurable_matrix_inv_fin2 (measurable_phaseGramian hunst hz)
    exact Finset.measurable_sum Finset.univ fun i _ ↦ Matrix.measurable_iff.mp hinv_m i i
  have hpow_meas : Measurable (fun η ↦ (r ^ 2) ^ (secondFilteredHit S η + 1)) :=
    measurable_from_top.comp ((measurable_secondFilteredHit S).add_const 1)
  have hint_iff : Integrable (fun η ↦ Complex.re ((phaseGramian r z η)⁻¹).trace) μ ↔
      Integrable (fun η ↦ (r ^ 2) ^ (secondFilteredHit S η + 1)) μ := by
    constructor
    · intro hint_tr
      refine Integrable.mono' (hint_tr.const_mul K_lo⁻¹) hpow_meas.aestronglyMeasurable ?_
      filter_upwards [hae_hits] with η ⟨h1, h2⟩
      obtain ⟨_, h_lo, _⟩ := hpt η h1 h2
      rw [Real.norm_of_nonneg (by positivity)]
      exact (le_inv_mul_iff₀ hK_lo_pos).mpr h_lo
    · intro hint_pow
      refine Integrable.mono' (hint_pow.const_mul K_hi) htr_meas.aestronglyMeasurable ?_
      filter_upwards [hae_hits] with η ⟨h1, h2⟩
      obtain ⟨hpd, _, h_hi⟩ := hpt η h1 h2
      have hre_nn : 0 ≤ Complex.re ((phaseGramian r z η)⁻¹).trace := by
        have ht := hpd.inv.posSemidef.trace_nonneg
        rw [Complex.nonneg_iff] at ht; exact ht.1
      rw [Real.norm_of_nonneg hre_nn]
      exact h_hi
  rw [(isInfiniteGramianInvIntegrable_iff_phaseGramian hdet hunst heq hrank hphase
    ⟨hp.1.le, hp.2⟩).trans (and_iff_right hae_pd), hint_iff]
  change Integrable (fun γ ↦ (r ^ 2) ^ (secondFilteredHit S γ + 1))
      (Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))) ↔ _
  rw [integrable_pow_secondFilteredHit_iff hp hS0 hSinf (by positivity : 0 < r ^ 2)]
  have hsum_eq : Summable (fun d : S ↦
      p * (1 - p) ^ ((Finset.range d.1).filter (· ∈ S)).card * (r ^ 2) ^ d.1) ↔
      1 - r ^ (-((2 * (q : ℝ)) / ((q : ℝ) - 1))) < p := by
    dsimp only [r, S]; exact summable_rat_phase_gap_series_of_rpow_iff hq2 hunst hp
  have h1p_iff : (1 - p) * r ^ 2 < 1 ↔ 1 - r ^ (-2 : ℝ) < p := by
    have hr_pos : 0 < r := by linarith
    have hpow : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
      rw [Real.rpow_neg hr_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow, ← lt_div_iff₀ (by positivity : 0 < r ^ 2), div_eq_mul_inv, one_mul, sub_lt_comm]
  rw [hsum_eq, h1p_iff]
  exact and_iff_right_of_imp fun hlt ↦ (one_sub_inv_sq_lt_one_sub_rpow_rat hq2 hunst).trans hlt

private lemma isExpectedRiccatiBounded_deg_rat_iff {m : Type*} [Fintype m] [DecidableEq m]
    {lam : Fin 2 → ℂ} {C : Matrix m (Fin 2) ℂ}
    (hdet : IsComplexDetectable (diagonal lam) C) (hunst : 1 < ‖lam 0‖)
    (heq : ‖lam 0‖ = ‖lam 1‖) (hrank : C.rank < 2)
    {φ : ℝ} (hphase : lam 1 = lam 0 * Complex.exp (Complex.I * φ))
    {p_num q : ℕ} (hp_pos : 0 < p_num) (hpq : p_num < q) (hcop : Nat.Coprime p_num q)
    (hφ_rat : φ / (2 * Real.pi) = (p_num : ℝ) / (q : ℝ))
    {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ}
    (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsExpectedRiccatiBounded (diagonal lam) C Q S₀ R p ↔
      1 - ‖lam 0‖ ^ (-((2 * (q : ℝ)) / ((q : ℝ) - 1))) < p := by
  have hunst_all : ∀ i : Fin 2, 1 < ‖lam i‖ := fun i ↦ by fin_cases i <;> dsimp <;> linarith
  have hq2 : 2 ≤ q := by omega
  have hr_pos : 0 < ‖lam 0‖ := zero_lt_one.trans hunst
  have hpc_pos : 0 < 1 - ‖lam 0‖ ^ (-((2 * (q : ℝ)) / ((q : ℝ) - 1))) := by
    have hexp_neg : -((2 * (q : ℝ)) / ((q : ℝ) - 1)) < 0 := by
      have : (0 : ℝ) < (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        linarith
      rw [neg_lt_zero]; positivity
    linarith [Real.rpow_lt_one_of_one_lt_of_neg hunst hexp_neg]
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos'
  · refine iff_of_false ?_ (by linarith)
    let v : Fin 2 → ℂ := Pi.single 0 1
    have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
    have hAv : (diagonal lam)ᴴ *ᵥ v = star (lam 0) • v := by
      ext j; rw [diagonal_conjTranspose, mulVec_diagonal]; fin_cases j <;> simp [v]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 - ‖lam 0‖⁻¹ ^ 2) := by
      refine ⟨le_rfl, ?_⟩
      have h1 : ‖lam 0‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hunst
      nlinarith [inv_nonneg.mpr hr_pos.le]
    exact not_isExpectedRiccatiBounded_of_le_one_sub_inv_norm_sq (diagonal lam) C
      hS₀.posSemidef hQ.posSemidef hR hAv hunst (hQ.re_dotProduct_pos hv_ne) h0_mem
  · have hp_Ioc : p ∈ Set.Ioc (0 : ℝ) 1 := ⟨hp_pos', hp.2⟩
    have hiff := isInfiniteGramianInvIntegrable_deg_rat_iff hdet hunst heq hrank hphase
      hp_pos hpq hcop hφ_rat hp_Ioc
    have hunif := (theorem_uniformbound_diagonal hunst_all C hQ hS₀ hR hp).1
    rw [← hiff, ← hunif]
    refine ⟨fun ⟨M, _, hM⟩ ↦ ⟨M, hM⟩, fun ⟨M, hM⟩ ↦ ⟨M, ?_, hM⟩⟩
    exact add_sub_cancel S₀ M ▸ hS₀.posSemidef.add (le_iff.mp (by simpa using hM 0))

private lemma rank_mul_unit_lt_two {m : Type*} {C : Matrix m (Fin 2) ℂ}
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV_unit : IsUnit V) (hrank : C.rank < 2) :
    (C * V).rank < 2 := by
  by_contra! hge
  have hle2 : (C * V).rank ≤ 2 := by simpa using rank_le_card_width (C * V)
  have hCV_obs : IsOneStepObservable (C * V) := by
    rw [isOneStepObservable_iff_rank_eq_card]; simp; omega
  have hC_obs := (isOneStepObservable_mul_unit_iff C hV_unit).mp hCV_obs
  rw [isOneStepObservable_iff_rank_eq_card] at hC_obs; simp at hC_obs; omega

private lemma rank_map_ofReal_lt_two {m : Type*} {C : Matrix m (Fin 2) ℝ} (hrank : C.rank < 2) :
    (C.map Complex.ofRealHom).rank < 2 := by
  by_contra! hge
  have hle2 : (C.map Complex.ofRealHom).rank ≤ 2 := by
    simpa using rank_le_card_width (C.map Complex.ofRealHom)
  have hobsℂ : IsOneStepObservable (C.map Complex.ofRealHom) := by
    rw [isOneStepObservable_iff_rank_eq_card]; simp; omega
  have hobsℝ := (isOneStepObservable_map_ofReal_iff C).mp hobsℂ
  rw [isOneStepObservable_iff_rank_eq_card] at hobsℝ; simp at hobsℝ; omega

private lemma criticalArrivalProb_conj_transfer {m : Type*} [Fintype m] [DecidableEq m]
    (A V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℂ) (C : Matrix m (Fin 2) ℂ)
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A * V = diagonal lam)
    {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ}
    (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef) {p_c : ℝ}
    (hthm : criticalArrivalProb (diagonal lam) (C * V) 1 1 1 = p_c ∧
      (∀ p ∈ Set.Ioc p_c 1, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
        IsExpectedRiccatiBounded (diagonal lam) (C * V) 1 P₀ 1 p) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) p_c, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
        ¬ IsExpectedRiccatiBounded (diagonal lam) (C * V) 1 P₀ 1 p)) :
    criticalArrivalProb A C Q S₀ R = p_c ∧
    (∀ p ∈ Set.Ioc p_c 1, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      IsExpectedRiccatiBounded A C Q P₀ R p) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) p_c, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      ¬ IsExpectedRiccatiBounded A C Q P₀ R p) := by
  have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hV
  have hpc_eq : criticalArrivalProb A C Q S₀ R = p_c := by
    rw [(theorem_independent A C hQ hS₀ hR).1,
      ← normalizedCriticalProb_conj A C hV_unit, hdiag, normalizedCriticalProb_def]
    exact hthm.1
  have hQ_conj : (V⁻¹ * Q * (V⁻¹)ᴴ).PosDef :=
    hQ.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit (isUnit_nonsing_inv_iff.mpr hV_unit))
  have hVV : Vᴴ * (V⁻¹)ᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using
      congrArg conjTranspose (nonsing_inv_mul V hV)
  have hVinv_conj : V⁻¹ * (V * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Vᴴ) * (V⁻¹)ᴴ = 1 := by
    calc V⁻¹ * (V * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Vᴴ) * (V⁻¹)ᴴ
        = (V⁻¹ * V) * (1 : Matrix (Fin 2) (Fin 2) ℂ) * (Vᴴ * (V⁻¹)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul V hV, hVV, Matrix.one_mul, Matrix.mul_one]
  have hbdd : ∀ p ∈ Set.Ioc p_c 1, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      IsExpectedRiccatiBounded A C Q P₀ R p := fun p hp P₀ hP₀ ↦ by
    have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := by
      have h0 : 0 ≤ p_c := hpc_eq ▸ criticalArrivalProb_nonneg A C Q S₀ R
      exact ⟨h0.trans hp.1.le, hp.2⟩
    have h1_diag : IsExpectedRiccatiBounded (diagonal lam) (C * V)
        (V⁻¹ * Q * (V⁻¹)ᴴ) (V⁻¹ * (V * 1 * Vᴴ) * (V⁻¹)ᴴ) R p := by
      rw [hVinv_conj]
      exact (isExpectedRiccatiBounded_iff_normalized (diagonal lam) (C * V) hQ_conj
        PosDef.one hR hp_Icc).mpr ((isExpectedRiccatiBounded_iff_normalized (diagonal lam) (C * V)
          PosDef.one PosDef.one PosDef.one hp_Icc).mp (hthm.2.1 p hp 1 PosDef.one.posSemidef))
    rw [← hdiag] at h1_diag
    have h1 := (isExpectedRiccatiBounded_conj A C Q (V * 1 * Vᴴ) R hV_unit p).mp h1_diag
    have hS_pd : (V * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Vᴴ).PosDef := by
      simpa only [conjTranspose_conjTranspose, Matrix.mul_one] using
        PosDef.conjTranspose_mul_self Vᴴ (mulVec_injective_iff_isUnit.mpr (by
          simpa only [← star_eq_conjTranspose] using hV_unit.star))
    exact (isExpectedRiccatiBounded_forall_posSemidef_iff_normalized A C hQ hR hp_Icc).mpr
      ((isExpectedRiccatiBounded_iff_normalized A C hQ hS_pd hR hp_Icc).mp h1) P₀ hP₀
  have hdiv : ∀ p ∈ Set.Icc (0 : ℝ) p_c, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      ¬ IsExpectedRiccatiBounded A C Q P₀ R p := fun p hp P₀ hP₀ hbddP ↦ by
    have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by
      rw [← hpc_eq]; exact criticalArrivalProb_le_one A C Q S₀ R)⟩
    have hbdd_1 := (isExpectedRiccatiBounded_forall_posSemidef_iff_normalized A C hQ hR hp_Icc).mpr
      ((isExpectedRiccatiBounded_iff_normalized A C hQ hQ hR hp_Icc).mp
        (isExpectedRiccatiBounded_of_zero_prior A C hP₀ hQ.posSemidef hR hp_Icc hbddP))
      (V * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Vᴴ)
      (PosDef.one.posSemidef.mul_mul_conjTranspose_same V)
    have hbdd_diag := (isExpectedRiccatiBounded_conj A C Q (V * 1 * Vᴴ) R hV_unit p).mpr hbdd_1
    rw [hdiag, hVinv_conj] at hbdd_diag
    have hbdd_norm := (isExpectedRiccatiBounded_iff_normalized (diagonal lam) (C * V) hQ_conj
      PosDef.one hR hp_Icc).mp hbdd_diag
    exact hthm.2.2 p hp 1 PosDef.one.posSemidef hbdd_norm
  exact ⟨hpc_eq, hbdd, hdiv⟩

/-- **Second-order unstable degenerate critical probability, rational phase (`diagonal` form)**:
for an unstable second-order complex-detectable degenerate diagonal system `(diagonal lam, C)` with
`1 < ‖lam 0‖ = ‖lam 1‖`, `C.rank < 2`, `lam 1 = lam 0 * exp (I * φ)`, and `φ / (2π) = p_num / q` in
lowest terms (`0 < p_num < q`), the critical arrival probability is
`p_c = 1 - ‖lam 0‖ ^ (-2q / (q - 1))`, with expected Riccati boundedness on `(p_c, 1]` and
divergence on `[0, p_c]` for every initial `P₀ ≥ 0`. -/
theorem theorem_criticalvaluefordegsystem_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (lam : Fin 2 → ℂ) (C : Matrix m (Fin 2) ℂ)
    (hdet : IsComplexDetectable (diagonal lam) C) (hunst : 1 < ‖lam 0‖)
    (heq : ‖lam 0‖ = ‖lam 1‖) (hrank : C.rank < 2)
    {φ : ℝ} (hphase : lam 1 = lam 0 * Complex.exp (Complex.I * φ))
    {p_num q : ℕ} (hp_pos : 0 < p_num) (hpq : p_num < q) (hcop : Nat.Coprime p_num q)
    (hφ_rat : φ / (2 * Real.pi) = (p_num : ℝ) / (q : ℝ))
    {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ}
    (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef) :
    let p_c : ℝ := 1 - ‖lam 0‖ ^ (-((2 * (q : ℝ)) / ((q : ℝ) - 1)))
    criticalArrivalProb (diagonal lam) C Q S₀ R = p_c ∧
    (∀ p ∈ Set.Ioc p_c 1, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      IsExpectedRiccatiBounded (diagonal lam) C Q P₀ R p) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) p_c, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      ¬ IsExpectedRiccatiBounded (diagonal lam) C Q P₀ R p) := by
  intro p_c
  have hq2 : 2 ≤ q := by omega
  have hr_pos : 0 < ‖lam 0‖ := zero_lt_one.trans hunst
  have hpc_pos : 0 < p_c := by
    have hexp_neg : -((2 * (q : ℝ)) / ((q : ℝ) - 1)) < 0 := by
      have : (0 : ℝ) < (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        linarith
      rw [neg_lt_zero]; positivity
    dsimp only [p_c]; linarith [Real.rpow_lt_one_of_one_lt_of_neg hunst hexp_neg]
  have hpc_lt1 : p_c < 1 := by
    dsimp only [p_c]
    linarith [Real.rpow_pos_of_pos hr_pos (-((2 * (q : ℝ)) / ((q : ℝ) - 1)))]
  have hbdd : ∀ p ∈ Set.Ioc p_c 1, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      IsExpectedRiccatiBounded (diagonal lam) C Q P₀ R p := fun p hp P₀ hP₀ ↦ by
    have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hpc_pos.le.trans hp.1.le, hp.2⟩
    have hbdd_S0 : IsExpectedRiccatiBounded (diagonal lam) C Q S₀ R p :=
      (isExpectedRiccatiBounded_deg_rat_iff hdet hunst heq hrank hphase hp_pos hpq hcop
        hφ_rat hQ hS₀ hR hp_Icc).mpr hp.1
    exact (isExpectedRiccatiBounded_forall_posSemidef_iff_normalized (diagonal lam) C hQ hR
      hp_Icc).mpr ((isExpectedRiccatiBounded_iff_normalized (diagonal lam) C hQ hS₀ hR
        hp_Icc).mp hbdd_S0) P₀ hP₀
  have hdiv : ∀ p ∈ Set.Icc (0 : ℝ) p_c, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      ¬ IsExpectedRiccatiBounded (diagonal lam) C Q P₀ R p := fun p hp P₀ hP₀ hbddP ↦ by
    have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans hpc_lt1.le⟩
    have hbddQ : IsExpectedRiccatiBounded (diagonal lam) C Q Q R p :=
      isExpectedRiccatiBounded_of_zero_prior (diagonal lam) C hP₀ hQ.posSemidef hR hp_Icc hbddP
    have hgt := (isExpectedRiccatiBounded_deg_rat_iff hdet hunst heq hrank hphase hp_pos
      hpq hcop hφ_rat hQ hQ hR hp_Icc).mp hbddQ
    linarith [hp.2]
  have hpc_eq : criticalArrivalProb (diagonal lam) C Q S₀ R = p_c := by
    have hne : ({p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
        IsExpectedRiccatiBounded (diagonal lam) C Q S₀ R p}).Nonempty :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, hbdd 1 ⟨hpc_lt1, le_rfl⟩ S₀ hS₀.posSemidef⟩
    apply le_antisymm
    · by_contra! hlt
      let p' : ℝ := (p_c + criticalArrivalProb (diagonal lam) C Q S₀ R) / 2
      have hle1 := criticalArrivalProb_le_one (diagonal lam) C Q S₀ R
      have hp'_mem : p' ∈ Set.Ioc p_c 1 := ⟨by dsimp [p']; linarith, by dsimp [p']; linarith⟩
      have hcs : criticalArrivalProb (diagonal lam) C Q S₀ R ≤ p' := by
        rw [criticalArrivalProb_def]
        exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩
          ⟨⟨hpc_pos.le.trans hp'_mem.1.le, hp'_mem.2⟩, hbdd p' hp'_mem S₀ hS₀.posSemidef⟩
      dsimp only [p'] at hcs; linarith
    · rw [criticalArrivalProb_def]
      refine le_csInf hne fun p hp ↦ ?_
      by_contra! hlt
      exact hdiv p ⟨hp.1.1, hlt.le⟩ S₀ hS₀.posSemidef hp.2
  exact ⟨hpc_eq, hbdd, hdiv⟩

/-- **Second-order unstable degenerate critical probability, rational phase (complex
diagonalizable form)**: for `A, C` over `ℂ` with `V⁻¹ * A * V = diagonal lam`,
`1 < ‖lam 0‖ = ‖lam 1‖`, `C.rank < 2`, and `lam 1 = lam 0 * exp (I * φ)` with
`φ / (2π) = p_num / q`, `criticalArrivalProb A C Q S₀ R = 1 - ‖lam 0‖ ^ (-2q / (q - 1))`, with
boundedness on `(p_c, 1]` and divergence on `[0, p_c]` for all `P₀ ≥ 0`. -/
theorem theorem_criticalvaluefordegsystem {m : Type*} [Fintype m] [DecidableEq m]
    (A V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℂ) (C : Matrix m (Fin 2) ℂ)
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A * V = diagonal lam)
    (hdet : IsComplexDetectable A C) (hunst : 1 < ‖lam 0‖) (heq : ‖lam 0‖ = ‖lam 1‖)
    (hrank : C.rank < 2) {φ : ℝ} (hphase : lam 1 = lam 0 * Complex.exp (Complex.I * φ))
    {p_num q : ℕ} (hp_pos : 0 < p_num) (hpq : p_num < q) (hcop : Nat.Coprime p_num q)
    (hφ_rat : φ / (2 * Real.pi) = (p_num : ℝ) / (q : ℝ))
    {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ}
    (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef) :
    let p_c : ℝ := 1 - ‖lam 0‖ ^ (-((2 * (q : ℝ)) / ((q : ℝ) - 1)))
    criticalArrivalProb A C Q S₀ R = p_c ∧
    (∀ p ∈ Set.Ioc p_c 1, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      IsExpectedRiccatiBounded A C Q P₀ R p) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) p_c, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      ¬ IsExpectedRiccatiBounded A C Q P₀ R p) :=
  criticalArrivalProb_conj_transfer A V lam C hV hdiag hQ hS₀ hR
    (theorem_criticalvaluefordegsystem_diagonal lam (C * V)
      ((isComplexDiagonalizable_isComplexDetectable_iff hV hdiag C).2.mp hdet)
      hunst heq (rank_mul_unit_lt_two ((Matrix.isUnit_iff_isUnit_det V).mpr hV) hrank)
      hphase hp_pos hpq hcop hφ_rat PosDef.one PosDef.one PosDef.one)

/-- **Real second-order unstable degenerate critical probability, rational phase**: for real
detectable `(A, C)` with complex diagonalization `V⁻¹ * A.map ofRealHom * V = diagonal lam`,
`1 < ‖lam 0‖ = ‖lam 1‖`, `C.rank < 2`, `lam 1 = lam 0 * exp (I * φ)`, and `φ / (2π) = p_num / q`,
`criticalArrivalProb A C Q S₀ R = 1 - ‖lam 0‖ ^ (-2q / (q - 1))`. -/
theorem theorem_criticalvaluefordegsystem_real {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix m (Fin 2) ℝ)
    (V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℂ)
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A.map Complex.ofRealHom * V = diagonal lam)
    (hdet : IsDetectable A C) (hunst : 1 < ‖lam 0‖) (heq : ‖lam 0‖ = ‖lam 1‖)
    (hrank : C.rank < 2) {φ : ℝ} (hphase : lam 1 = lam 0 * Complex.exp (Complex.I * φ))
    {p_num q : ℕ} (hp_pos : 0 < p_num) (hpq : p_num < q) (hcop : Nat.Coprime p_num q)
    (hφ_rat : φ / (2 * Real.pi) = (p_num : ℝ) / (q : ℝ))
    {Q S₀ : Matrix (Fin 2) (Fin 2) ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef) :
    criticalArrivalProb A C Q S₀ R = 1 - ‖lam 0‖ ^ (-((2 * (q : ℝ)) / ((q : ℝ) - 1))) := by
  have hthm := theorem_criticalvaluefordegsystem (A.map Complex.ofRealHom) V lam
    (C.map Complex.ofRealHom) hV hdiag (isDetectable_isComplexDetectable hdet) hunst heq
    (rank_map_ofReal_lt_two hrank) hphase hp_pos hpq hcop hφ_rat
    (posDef_map_ofReal hQ) (posDef_map_ofReal hS₀) (posDef_map_ofReal hR)
  rw [← criticalArrivalProb_map_ofReal A C hQ.posSemidef hS₀.posSemidef hR]
  exact hthm.1

end RationalDegenerate

/-! ### 3. Irrational Phase Critical Value -/

section IrrationalDegenerate

private lemma isInfiniteGramianInvIntegrable_deg_irr_of_gt {m : Type*} [Fintype m]
    {lam : Fin 2 → ℂ} {C : Matrix m (Fin 2) ℂ}
    (hdet : IsComplexDetectable (diagonal lam) C) (hunst : 1 < ‖lam 0‖)
    (heq : ‖lam 0‖ = ‖lam 1‖) (hrank : C.rank < 2)
    {φ : ℝ} (hphase : lam 1 = lam 0 * Complex.exp (Complex.I * φ))
    (hirr : Irrational (φ / (2 * Real.pi)))
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hgt : 1 - ‖lam 0‖⁻¹ ^ 2 < p) :
    IsInfiniteGramianInvIntegrable (diagonal lam) C p := by
  let r : ℝ := ‖lam 0‖
  let z : ℂ := Complex.exp (Complex.I * φ)
  let μ := bernoulliSeqMeasure p
  have hz : ‖z‖ = 1 := by
    dsimp only [z]; rw [mul_comm Complex.I (φ : ℂ)]; exact Complex.norm_exp_ofReal_mul_I φ
  have hr2_gt1 : 1 < r ^ 2 := by nlinarith
  have hgt_w : 1 - (r ^ 2)⁻¹ < p := by simpa [r, inv_pow] using hgt
  obtain ⟨ε, hε_pos, hT0, hTinf, hT_summ⟩ :=
    summable_irrational_phase_gap_series hirr hr2_gt1 hp hgt_w
  let T : Set ℕ := {l : ℕ | 1 ≤ l ∧ ε < 2 - 2 * Complex.re (z ^ l)}
  have hint_pow : Integrable (fun η : ℕ → Bool ↦ (r ^ 2) ^ (secondFilteredHit T η + 1)) μ := by
    change Integrable (fun η : ℕ → Bool ↦ (r ^ 2) ^ (secondFilteredHit T η + 1))
      (Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p)))
    rw [integrable_pow_secondFilteredHit_iff hp hT0 hTinf (by positivity : 0 < r ^ 2)]
    have h1p_lt : (1 - p) * r ^ 2 < 1 := by
      have : 1 - p < (r ^ 2)⁻¹ := by linarith
      calc (1 - p) * r ^ 2 < (r ^ 2)⁻¹ * r ^ 2 := mul_lt_mul_of_pos_right this (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    exact ⟨h1p_lt, hT_summ⟩
  have hae_hits : ∀ᵐ η ∂μ, (∃ i : ℕ, η i = true) ∧
      (∃ j : ℕ, firstHit η < j ∧ j - firstHit η ∈ T ∧ η j = true) := by
    dsimp only [T, z, μ, bernoulliSeqMeasure_def]; exact ae_exists_secondFilteredHit hp hT0 hTinf
  let C_r : ℝ := (1 - (r ^ 2)⁻¹)⁻¹
  have hCr_pos : 0 < C_r := inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr2_gt1))
  let K_hi : ℝ := 2 * C_r / ε
  have hK_hi_pos : 0 < K_hi := by positivity
  have hpt : ∀ η : ℕ → Bool, (∃ i : ℕ, η i = true) →
      (∃ j : ℕ, firstHit η < j ∧ j - firstHit η ∈ T ∧ η j = true) →
      (phaseGramian r z η).PosDef ∧
      Complex.re ((phaseGramian r z η)⁻¹).trace ≤ K_hi * (r ^ 2) ^ (secondFilteredHit T η + 1) := by
    intro η h1 h2
    let t₁ := firstHit η
    let t₂ := secondFilteredHit T η
    have htr_eq : Complex.re (phaseGramian r z η).trace =
        ∑' i : ℕ, if η i then 2 * (r ^ (2 * (i + 1)))⁻¹ else 0 := by
      rw [trace_phaseGramian hunst hz η, Complex.ofReal_re, ← tsum_mul_left]
      exact tsum_congr fun i ↦ by split_ifs <;> ring
    have htr_bds := two_mul_tsum_gamma_inv_pow_bounds hunst h1
    rw [← htr_eq] at htr_bds
    have hdet_T_summ : Summable (fun p : ℕ × ℕ ↦
        if p.1 < p.2 ∧ η p.1 = true ∧ η p.2 = true ∧ p.2 - p.1 ∈ T then
          (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ else 0) :=
      summable_pair_inv_pow_ite hunst fun i j ↦ i < j ∧ η i = true ∧ η j = true ∧ j - i ∈ T
    have hdet_full_summ : Summable (fun p : ℕ × ℕ ↦
        if p.1 < p.2 ∧ η p.1 = true ∧ η p.2 = true then
          (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ *
            (2 - 2 * Complex.re (z ^ (p.2 - p.1)))
        else 0) := by
      refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
        ((summable_pair_inv_pow_ite hunst fun i j ↦ i < j ∧ η i = true ∧ η j = true).mul_left 4)
      · split_ifs with h
        · have hre : Complex.re (z ^ (p.2 - p.1)) ≤ 1 :=
            (Complex.re_le_norm _).trans_eq (by simp [hz])
          have hnn : 0 ≤ 2 - 2 * Complex.re (z ^ (p.2 - p.1)) := by linarith
          positivity
        · exact le_rfl
      · split_ifs with h
        · have hre : -1 ≤ Complex.re (z ^ (p.2 - p.1)) := by
            have := Complex.abs_re_le_norm (z ^ (p.2 - p.1))
            simp only [norm_pow, hz, one_pow] at this; exact (abs_le.mp this).1
          have hle4 : 2 - 2 * Complex.re (z ^ (p.2 - p.1)) ≤ 4 := by linarith
          calc (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ *
                (2 - 2 * Complex.re (z ^ (p.2 - p.1)))
              ≤ (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ * 4 :=
                mul_le_mul_of_nonneg_left hle4 (by positivity)
            _ = 4 * ((r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹) := by ring
        · simp
    have hdet_lo_sum : ε * (∑' i : ℕ, ∑' j : ℕ,
        if i < j ∧ η i = true ∧ η j = true ∧ j - i ∈ T then
          (r ^ (2 * (i + 1)))⁻¹ * (r ^ (2 * (j + 1)))⁻¹ else 0) ≤
        Complex.re (phaseGramian r z η).det := by
      rw [re_det_phaseGramian (r := r) hunst hz η, hdet_T_summ.tsum_prod.symm,
        hdet_full_summ.tsum_prod.symm, ← tsum_mul_left]
      refine (hdet_T_summ.mul_left ε).tsum_le_tsum (fun p ↦ ?_) hdet_full_summ
      by_cases hT : p.1 < p.2 ∧ η p.1 = true ∧ η p.2 = true ∧ p.2 - p.1 ∈ T
      · simp only [hT]
        have hgap := hT.2.2.2.2
        calc ε * ((r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹)
            = (r ^ (2 * (p.1 + 1)))⁻¹ * (r ^ (2 * (p.2 + 1)))⁻¹ * ε := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hgap.le (by positivity)
      · simp only [hT, ↓reduceIte, mul_zero]
        split_ifs with hF
        · have hre : Complex.re (z ^ (p.2 - p.1)) ≤ 1 :=
            (Complex.re_le_norm _).trans_eq (by simp [hz])
          have hnn : 0 ≤ 2 - 2 * Complex.re (z ^ (p.2 - p.1)) := by linarith
          positivity
        · exact le_rfl
    have hpair_lo := le_tsum_gamma_filtered_pair_sum hunst T h1 h2
    have hdet_lo : ε * ((r ^ (2 * (t₁ + 1)))⁻¹ * (r ^ (2 * (t₂ + 1)))⁻¹) ≤
        Complex.re (phaseGramian r z η).det :=
      (mul_le_mul_of_nonneg_left hpair_lo hε_pos.le).trans hdet_lo_sum
    have hdet_pos : 0 < Complex.re (phaseGramian r z η).det :=
      lt_of_lt_of_le (by positivity) hdet_lo
    have hpd : (phaseGramian r z η).PosDef := (posDef_phaseGramian_iff hunst hz η).mpr hdet_pos
    have htr_inv := (re_trace_inv_phaseGramian hunst hz hpd).2
    let u₁ : ℝ := (r ^ (2 * (t₁ + 1)))⁻¹
    let u₂ : ℝ := (r ^ (2 * (t₂ + 1)))⁻¹
    have hu1_pos : 0 < u₁ := by positivity
    have hu2_pos : 0 < u₂ := by positivity
    have hpow_eq : u₂⁻¹ = (r ^ 2) ^ (t₂ + 1) := by dsimp [u₂]; rw [inv_inv, pow_mul]
    have h_hi_bd : Complex.re ((phaseGramian r z η)⁻¹).trace ≤ K_hi * (r ^ 2) ^ (t₂ + 1) := by
      rw [htr_inv]
      calc Complex.re (phaseGramian r z η).trace / Complex.re (phaseGramian r z η).det
          ≤ (2 * C_r * u₁) / (ε * (u₁ * u₂)) := by
            refine div_le_div₀ (by positivity) ?_
              (mul_pos hε_pos (mul_pos hu1_pos hu2_pos)) hdet_lo
            simpa [C_r, u₁, div_eq_mul_inv, mul_assoc] using htr_bds.2
        _ = K_hi * (r ^ 2) ^ (t₂ + 1) := by
            rw [← hpow_eq]; dsimp only [K_hi]
            have h1 := hu1_pos.ne'; have h2 := hu2_pos.ne'; have h3 := hε_pos.ne'
            field_simp [h1, h2, h3]
    exact ⟨hpd, h_hi_bd⟩
  have hae_pd : ∀ᵐ η ∂μ, (phaseGramian r z η).PosDef := hae_hits.mono fun η h ↦ (hpt η h.1 h.2).1
  have htr_meas : Measurable (fun η ↦ Complex.re ((phaseGramian r z η)⁻¹).trace) := by
    refine Complex.continuous_re.measurable.comp ?_
    simp_rw [Matrix.trace]
    have hinv_m := measurable_matrix_inv_fin2 (measurable_phaseGramian hunst hz)
    exact Finset.measurable_sum Finset.univ fun i _ ↦ Matrix.measurable_iff.mp hinv_m i i
  have hint_tr : Integrable (fun η ↦ Complex.re ((phaseGramian r z η)⁻¹).trace) μ := by
    refine Integrable.mono' (hint_pow.const_mul K_hi) htr_meas.aestronglyMeasurable ?_
    filter_upwards [hae_hits] with η ⟨h1, h2⟩
    obtain ⟨hpd, h_hi⟩ := hpt η h1 h2
    have hre_nn : 0 ≤ Complex.re ((phaseGramian r z η)⁻¹).trace := by
      have ht := hpd.inv.posSemidef.trace_nonneg
      rw [Complex.nonneg_iff] at ht; exact ht.1
    rw [Real.norm_of_nonneg hre_nn]; exact h_hi
  exact (isInfiniteGramianInvIntegrable_iff_phaseGramian hdet hunst heq hrank hphase
    ⟨hp.1.le, hp.2⟩).mpr ⟨hae_pd, hint_tr⟩

/-- **Second-order unstable degenerate critical probability, irrational phase (`diagonal` form)**:
for an unstable second-order complex-detectable degenerate diagonal system `(diagonal lam, C)` with
`1 < ‖lam 0‖ = ‖lam 1‖`, `C.rank < 2`, `lam 1 = lam 0 * exp (I * φ)`, and `Irrational (φ / (2π))`,
`criticalArrivalProb (diagonal lam) C Q S₀ R = 1 - ‖lam 0‖⁻¹ ^ 2`, with expected Riccati
boundedness on `(p_c, 1]` and divergence on `[0, p_c]` for every `P₀ ≥ 0`. -/
theorem theorem_criticalvaluefordegsystem2_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (lam : Fin 2 → ℂ) (C : Matrix m (Fin 2) ℂ)
    (hdet : IsComplexDetectable (diagonal lam) C) (hunst : 1 < ‖lam 0‖)
    (heq : ‖lam 0‖ = ‖lam 1‖) (hrank : C.rank < 2)
    {φ : ℝ} (hphase : lam 1 = lam 0 * Complex.exp (Complex.I * φ))
    (hirr : Irrational (φ / (2 * Real.pi)))
    {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ}
    (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef) :
    let p_c : ℝ := 1 - ‖lam 0‖⁻¹ ^ 2
    criticalArrivalProb (diagonal lam) C Q S₀ R = p_c ∧
    (∀ p ∈ Set.Ioc p_c 1, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      IsExpectedRiccatiBounded (diagonal lam) C Q P₀ R p) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) p_c, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      ¬ IsExpectedRiccatiBounded (diagonal lam) C Q P₀ R p) := by
  intro p_c
  have hunst_all : ∀ i : Fin 2, 1 < ‖lam i‖ := fun i ↦ by fin_cases i <;> dsimp <;> linarith
  have hr_pos : 0 < ‖lam 0‖ := zero_lt_one.trans hunst
  have hpc_pos : 0 < p_c := by
    have h1 : ‖lam 0‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hunst
    dsimp only [p_c]; nlinarith [inv_nonneg.mpr hr_pos.le]
  have hpc_lt1 : p_c < 1 := by
    have h1 : 0 < ‖lam 0‖⁻¹ ^ 2 := pow_pos (inv_pos.mpr hr_pos) 2
    dsimp only [p_c]; linarith
  have hbdd : ∀ p ∈ Set.Ioc p_c 1, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      IsExpectedRiccatiBounded (diagonal lam) C Q P₀ R p := fun p hp P₀ hP₀ ↦ by
    have hp_Ioc : p ∈ Set.Ioc (0 : ℝ) 1 := ⟨hpc_pos.trans hp.1, hp.2⟩
    have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_Ioc.1.le, hp_Ioc.2⟩
    have hint := isInfiniteGramianInvIntegrable_deg_irr_of_gt hdet hunst heq hrank hphase hirr
      hp_Ioc hp.1
    obtain ⟨M, hM⟩ := (theorem_uniformbound_diagonal hunst_all C hQ hS₀ hR hp_Icc).1.mpr hint
    have hM_psd : M.PosSemidef :=
      add_sub_cancel S₀ M ▸ hS₀.posSemidef.add (le_iff.mp (by simpa using hM 0))
    exact (isExpectedRiccatiBounded_forall_posSemidef_iff_normalized (diagonal lam) C hQ hR
      hp_Icc).mpr ((isExpectedRiccatiBounded_iff_normalized (diagonal lam) C hQ hS₀ hR
        hp_Icc).mp ⟨M, hM_psd, hM⟩) P₀ hP₀
  have hdiv : ∀ p ∈ Set.Icc (0 : ℝ) p_c, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      ¬ IsExpectedRiccatiBounded (diagonal lam) C Q P₀ R p := fun p hp P₀ hP₀ ↦ by
    let v : Fin 2 → ℂ := Pi.single 0 1
    have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
    have hAv : (diagonal lam)ᴴ *ᵥ v = star (lam 0) • v := by
      ext j; rw [diagonal_conjTranspose, mulVec_diagonal]; fin_cases j <;> simp [v]
    exact not_isExpectedRiccatiBounded_of_le_one_sub_inv_norm_sq (diagonal lam) C hP₀
      hQ.posSemidef hR hAv hunst (hQ.re_dotProduct_pos hv_ne) hp
  have hpc_eq : criticalArrivalProb (diagonal lam) C Q S₀ R = p_c := by
    have hspec : lam 0 ∈ spectrum ℂ (diagonal lam) := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
      intro hu
      have hdet0 : (lam 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) - diagonal lam).det = 0 := by
        rw [show lam 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) - diagonal lam =
            diagonal (fun i ↦ lam 0 - lam i) by
          ext a b; by_cases hab : a = b <;> simp [hab], det_diagonal]
        exact Finset.prod_eq_zero (Finset.mem_univ 0) (sub_self _)
      exact (hdet0 ▸ hu).ne_zero rfl
    have hlb := sinopoli_lower_bound_complex (diagonal lam) C hQ hS₀.posSemidef hR hdet hspec hunst
    refine le_antisymm ?_ hlb
    by_contra! hlt
    let p' : ℝ := (p_c + criticalArrivalProb (diagonal lam) C Q S₀ R) / 2
    have hle1 := criticalArrivalProb_le_one (diagonal lam) C Q S₀ R
    have hp'_mem : p' ∈ Set.Ioc p_c 1 := ⟨by dsimp [p']; linarith, by dsimp [p']; linarith⟩
    have hcs : criticalArrivalProb (diagonal lam) C Q S₀ R ≤ p' := by
      rw [criticalArrivalProb_def]
      exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩
        ⟨⟨hpc_pos.le.trans hp'_mem.1.le, hp'_mem.2⟩, hbdd p' hp'_mem S₀ hS₀.posSemidef⟩
    dsimp only [p'] at hcs; linarith
  exact ⟨hpc_eq, hbdd, hdiv⟩

/-- **Second-order unstable degenerate critical probability, irrational phase (complex
diagonalizable form)**: for `A, C` over `ℂ` with `V⁻¹ * A * V = diagonal lam`,
`1 < ‖lam 0‖ = ‖lam 1‖`, `C.rank < 2`, `lam 1 = lam 0 * exp (I * φ)`, and `Irrational (φ / (2π))`,
`criticalArrivalProb A C Q S₀ R = 1 - ‖lam 0‖⁻¹ ^ 2`, with boundedness on `(p_c, 1]` and
divergence on `[0, p_c]` for all `P₀ ≥ 0`. -/
theorem theorem_criticalvaluefordegsystem2 {m : Type*} [Fintype m] [DecidableEq m]
    (A V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℂ) (C : Matrix m (Fin 2) ℂ)
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A * V = diagonal lam)
    (hdet : IsComplexDetectable A C) (hunst : 1 < ‖lam 0‖) (heq : ‖lam 0‖ = ‖lam 1‖)
    (hrank : C.rank < 2) {φ : ℝ} (hphase : lam 1 = lam 0 * Complex.exp (Complex.I * φ))
    (hirr : Irrational (φ / (2 * Real.pi)))
    {Q S₀ : Matrix (Fin 2) (Fin 2) ℂ} {R : Matrix m m ℂ}
    (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef) :
    let p_c : ℝ := 1 - ‖lam 0‖⁻¹ ^ 2
    criticalArrivalProb A C Q S₀ R = p_c ∧
    (∀ p ∈ Set.Ioc p_c 1, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      IsExpectedRiccatiBounded A C Q P₀ R p) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) p_c, ∀ P₀ : Matrix (Fin 2) (Fin 2) ℂ, P₀.PosSemidef →
      ¬ IsExpectedRiccatiBounded A C Q P₀ R p) :=
  criticalArrivalProb_conj_transfer A V lam C hV hdiag hQ hS₀ hR
    (theorem_criticalvaluefordegsystem2_diagonal lam (C * V)
      ((isComplexDiagonalizable_isComplexDetectable_iff hV hdiag C).2.mp hdet)
      hunst heq (rank_mul_unit_lt_two ((Matrix.isUnit_iff_isUnit_det V).mpr hV) hrank)
      hphase hirr PosDef.one PosDef.one PosDef.one)

/-- **Real second-order unstable degenerate critical probability, irrational phase**: for real
detectable `(A, C)` with complex diagonalization `V⁻¹ * A.map ofRealHom * V = diagonal lam`,
`1 < ‖lam 0‖ = ‖lam 1‖`, `C.rank < 2`, `lam 1 = lam 0 * exp (I * φ)`, and `Irrational (φ / (2π))`,
`criticalArrivalProb A C Q S₀ R = 1 - ‖lam 0‖⁻¹ ^ 2`. -/
theorem theorem_criticalvaluefordegsystem2_real {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix m (Fin 2) ℝ)
    (V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℂ)
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A.map Complex.ofRealHom * V = diagonal lam)
    (hdet : IsDetectable A C) (hunst : 1 < ‖lam 0‖) (heq : ‖lam 0‖ = ‖lam 1‖)
    (hrank : C.rank < 2) {φ : ℝ} (hphase : lam 1 = lam 0 * Complex.exp (Complex.I * φ))
    (hirr : Irrational (φ / (2 * Real.pi)))
    {Q S₀ : Matrix (Fin 2) (Fin 2) ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef) :
    criticalArrivalProb A C Q S₀ R = 1 - ‖lam 0‖⁻¹ ^ 2 := by
  have hthm := theorem_criticalvaluefordegsystem2 (A.map Complex.ofRealHom) V lam
    (C.map Complex.ofRealHom) hV hdiag (isDetectable_isComplexDetectable hdet) hunst heq
    (rank_map_ofReal_lt_two hrank) hphase hirr
    (posDef_map_ofReal hQ) (posDef_map_ofReal hS₀) (posDef_map_ofReal hR)
  rw [← criticalArrivalProb_map_ofReal A C hQ.posSemidef hS₀.posSemidef hR]
  exact hthm.1

end IrrationalDegenerate

end Papers.arxiv_1005_2442
