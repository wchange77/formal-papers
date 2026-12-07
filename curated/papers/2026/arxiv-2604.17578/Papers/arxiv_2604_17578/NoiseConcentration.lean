module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangzu Peng, Uday Kiran Reddy Tadipatri,
   Ziqing Xu, Eric Eaton, René Vidal, "Recovery Guarantees for Continual Learning of Dependent
   Tasks: Memory, Data-Dependent Regularization, and Data-Dependent Weights", arXiv:2604.17578
   (v1), https://arxiv.org/abs/2604.17578. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17578.Defs

import Papers.arxiv_2604_17578.HighDimStats
import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional Sub-Gaussian Noise Cross-Term Concentration

Formalizes pointwise and uniform concentration inequalities for the empirical noise cross-terms
`MTerm` (`lemma:fixed_Mf`, `prop:final_e_2_n`) and `MtTerm` (`lemma:fixed_Mf_t`, `prop:Mf_t`).

## Main declarations

- `prob_MTerm_ge_le`: pointwise tail bound for `MTerm` (`lemma:fixed_Mf`).
- `prob_exists_MTerm_gt_le`: uniform high-probability bound for `MTerm` over `functionClass`
  (`prop:final_e_2_n`).
- `prob_sum_MtTerm_ge_le`, `prob_sum_MtTerm_coeff_ge_le`: pointwise tail bounds for weighted sums
  of `MtTerm` (`lemma:fixed_Mf_t`).
- `prob_exists_tuple_sum_MtTerm_div_m_gt_le`, `prob_exists_tuple_sum_MtTerm_gt_le`: uniform
  high-probability bounds over `T`-tuples in `functionClass` (`prop:Mf_t`).

## Source correspondence

Formalizes `lemma:fixed_Mf`, `prop:final_e_2_n`, `lemma:fixed_Mf_t`, and `prop:Mf_t` in Appendices
B.2 and C.1 of `CL_AISTATS_2026.tex` (arXiv:2604.17578v1).

## Formalization notes

See `Papers/arxiv_2604_17578/README.md` (`## Formalization Notes`) for `M.card` (instead of `m`)
in `prop:final_e_2_n` and the failure-probability complement and `m / n_t` discretization prefactor
in `prop:Mf_t`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_17578

/-! ## 1. General Conditional Sub-Gaussian Linear-Quadratic MGF Bound -/

section CoreMGF

/-- General conditional sub-Gaussian linear-quadratic MGF bound: if `αMap q` and `βMap q` are
measurable functions of `x₁` satisfying `(ν^2 / 2) * ‖αMap q z‖^2 ≤ βMap q z` for all `q ∈ S` and
`z`, then `∫⁻ ω, ofReal (exp (∑_{q ∈ S} (⟨v_q(ω), αMap q (x₁_{q.2}(ω))⟩ - βMap q (...)))) ∂μ ≤ 1`.
-/
private lemma lintegral_exp_condSubgaussian_quad_le_one {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {d_x d_y T m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)} {σ ν : ℝ}
    (hdm : IsDataModel μ g x₁ v σ ν)
    (S : Finset (Fin T × Fin m))
    (αMap : Fin T × Fin m → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (βMap : Fin T × Fin m → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (hα_meas : ∀ q ∈ S, Measurable (αMap q))
    (hβ_meas : ∀ q ∈ S, Measurable (βMap q))
    (hquad : ∀ q ∈ S, ∀ z, (ν ^ 2 / 2) * ‖αMap q z‖ ^ 2 ≤ βMap q z) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ q ∈ S,
      (inner ℝ (v q.1 q.2 ω) (αMap q (x₁ q.2 ω)) - βMap q (x₁ q.2 ω)))) ∂μ ≤ 1 := by
  let hm := inputSigmaAlg_le hdm.x₁_meas
  let κ := condExpKernel μ (inputSigmaAlg x₁)
  let H : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (∑ q ∈ S,
    (inner ℝ (v q.1 q.2 ω) (αMap q (x₁ q.2 ω)) - βMap q (x₁ q.2 ω))))
  have hH_meas : Measurable H := by
    refine Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp ?_)
    refine Finset.measurable_fun_sum S fun q hq ↦ ?_
    exact (continuous_inner.measurable.comp
      ((hdm.v_meas q.1 q.2).prodMk ((hα_meas q hq).comp (hdm.x₁_meas q.2)))).sub
      ((hβ_meas q hq).comp (hdm.x₁_meas q.2))
  have hx₁_mem2 : ∀ i : Fin m, MemLp (x₁ i) 2 μ := fun i ↦ by
    have hsub := hdm.x₁_subG i
    rw [isSubGaussianCoordVec_def] at hsub
    rw [memLp_two_iff_integrable_sq_norm (hdm.x₁_meas i).aestronglyMeasurable,
      show (fun ω ↦ ‖x₁ i ω‖ ^ 2) = fun ω ↦ ∑ j : Fin d_x, (x₁ i ω j) ^ 2 by
        ext ω; rw [EuclideanSpace.real_norm_sq_eq]]
    exact integrable_finsetSum _ fun j _ ↦ ((hsub.2.2 j).memLp 2).integrable_sq
  have hx₁_const : ∀ i : Fin m, ∀ᵐ ω' ∂μ, ∀ᵐ ω ∂(κ ω'), x₁ i ω = x₁ i ω' := fun i ↦
    ae_ae_eq_const_condExpKernel hm (hx₁_mem2 i)
      (measurable_input_of_inputSigmaAlg x₁ i).stronglyMeasurable.aestronglyMeasurable
  have hv_subG_all : ∀ p : Fin T × Fin m × Fin d_y,
      ∀ᵐ ω' ∂μ, HasSubgaussianMGF (fun ω ↦ v p.1 p.2.1 ω p.2.2) (Real.toNNReal (ν ^ 2)) (κ ω') :=
    fun p ↦ by
      refine ae_of_ae_trim hm ?_
      have hk : Kernel.HasSubgaussianMGF (fun ω ↦ v p.1 p.2.1 ω p.2.2)
          (Real.toNNReal (ν ^ 2)) κ (μ.trim hm) := hdm.v_cond_subG p.1 p.2.1 p.2.2
      filter_upwards [hk.ae_forall_integrable_exp_mul, hk.mgf_le] with ω' hint hmgf
      exact ⟨hint, hmgf⟩
  have hfiber_le : ∀ᵐ ω' ∂μ, ∫⁻ ω, H ω ∂(κ ω') ≤ 1 := by
    filter_upwards [ae_all_iff.mpr hx₁_const, ae_of_ae_trim hm hdm.v_cond_indep,
      ae_all_iff.mpr hv_subG_all] with ω' hx_eq hindep hv_subG
    let u : Fin T × Fin m → EuclideanSpace ℝ (Fin d_y) := fun q ↦ αMap q (x₁ q.2 ω')
    let b : Fin T × Fin m → ℝ := fun q ↦ βMap q (x₁ q.2 ω')
    let P_idx : Finset (Fin T × Fin m × Fin d_y) :=
      S.biUnion fun q ↦ Finset.univ.image fun j : Fin d_y ↦ (q.1, q.2, j)
    let Y : Fin T × Fin m × Fin d_y → Ω → ℝ :=
      fun p ω ↦ u (p.1, p.2.1) p.2.2 * v p.1 p.2.1 ω p.2.2
    let cY : Fin T × Fin m × Fin d_y → ℝ≥0 :=
      fun p ↦ ⟨(u (p.1, p.2.1) p.2.2) ^ 2, sq_nonneg _⟩ * Real.toNNReal (ν ^ 2)
    have hY_indep : iIndepFun Y (κ ω') :=
      hindep.comp (fun p z ↦ u (p.1, p.2.1) p.2.2 * z)
        (fun _ ↦ measurable_const.mul measurable_id)
    have hY_subG : ∀ p ∈ P_idx, HasSubgaussianMGF (Y p) (cY p) (κ ω') := fun p _ ↦
      (hv_subG p).const_mul (u (p.1, p.2.1) p.2.2)
    have hsum_subG := HasSubgaussianMGF.sum_of_iIndepFun hY_indep hY_subG
    have hsum_Y_eq : ∀ ω, ∑ p ∈ P_idx, Y p ω = ∑ q ∈ S, inner ℝ (v q.1 q.2 ω) (u q) := fun ω ↦ by
      dsimp [P_idx]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2)]
        simp only [Y, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨j₂, _, heq⟩
        exact hne (Prod.ext (Prod.ext_iff.mp heq).1.symm
          (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1.symm)
    have hsum_cY_eq : ((∑ p ∈ P_idx, cY p : ℝ≥0) : ℝ) = ∑ q ∈ S, ν ^ 2 * ‖u q‖ ^ 2 := by
      dsimp [P_idx]
      rw [NNReal.coe_sum, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2)]
        have h1 : ∀ x : Fin d_y, ((cY (q.1, q.2, x) : ℝ≥0) : ℝ) = ν ^ 2 * (u q x) ^ 2 := fun x ↦ by
          change (u (q.1, q.2) x) ^ 2 * (Real.toNNReal (ν ^ 2) : ℝ) = ν ^ 2 * (u q x) ^ 2
          rw [Real.coe_toNNReal _ (sq_nonneg ν), Prod.mk.eta, mul_comm]
        simp_rw [h1, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
        exact hne (Prod.ext (Prod.ext_iff.mp heq).1.symm
          (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1.symm)
    have hmgf1 := hsum_subG.mgf_le 1
    have hint1 := hsum_subG.integrable_exp_mul 1
    simp only [one_mul, one_pow, mul_one] at hmgf1 hint1
    rw [mgf] at hmgf1
    simp only [one_mul] at hmgf1
    simp_rw [hsum_Y_eq] at hmgf1 hint1
    rw [hsum_cY_eq] at hmgf1
    have hint_shifted : Integrable (fun ω ↦ Real.exp (∑ q ∈ S,
        (inner ℝ (v q.1 q.2 ω) (u q) - b q))) (κ ω') := by
      have heq : (fun ω ↦ Real.exp (∑ q ∈ S, (inner ℝ (v q.1 q.2 ω) (u q) - b q))) =
          fun ω ↦ Real.exp (-∑ q ∈ S, b q) * Real.exp (∑ q ∈ S, inner ℝ (v q.1 q.2 ω) (u q)) := by
        ext ω
        rw [← Real.exp_add]
        congr 1
        rw [Finset.sum_sub_distrib]; ring
      rw [heq]
      exact hint1.const_mul _
    have hshifted_le : ∫ ω, Real.exp (∑ q ∈ S, (inner ℝ (v q.1 q.2 ω) (u q) - b q)) ∂(κ ω') ≤ 1 :=
      calc ∫ ω, Real.exp (∑ q ∈ S, (inner ℝ (v q.1 q.2 ω) (u q) - b q)) ∂(κ ω')
          = Real.exp (-∑ q ∈ S, b q) *
              ∫ ω, Real.exp (∑ q ∈ S, inner ℝ (v q.1 q.2 ω) (u q)) ∂(κ ω') := by
            rw [← integral_const_mul]
            refine integral_congr_ae (.of_forall fun ω ↦ ?_)
            dsimp only
            rw [← Real.exp_add]; congr 1; rw [Finset.sum_sub_distrib]; ring
        _ ≤ Real.exp (-∑ q ∈ S, b q) * Real.exp ((∑ q ∈ S, ν ^ 2 * ‖u q‖ ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left hmgf1 (Real.exp_pos _).le
        _ ≤ 1 := by
            rw [← Real.exp_add, Real.exp_le_one_iff]
            have hsum_quad : (∑ q ∈ S, ν ^ 2 * ‖u q‖ ^ 2) / 2 ≤ ∑ q ∈ S, b q := by
              rw [Finset.sum_div]
              exact Finset.sum_le_sum fun q hq ↦ by
                have h := hquad q hq (x₁ q.2 ω')
                dsimp [u, b]; linarith
            linarith
    have hH_ae : H =ᵐ[κ ω'] fun ω ↦
        ENNReal.ofReal (Real.exp (∑ q ∈ S, (inner ℝ (v q.1 q.2 ω) (u q) - b q))) := by
      filter_upwards [ae_all_iff.mpr hx_eq] with ω hω
      dsimp [H, u, b]
      congr 2
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hω q.2]
    rw [lintegral_congr_ae hH_ae,
      ← ofReal_integral_eq_lintegral_ofReal hint_shifted (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hshifted_le
  have hdisint : ∫⁻ ω, H ω ∂μ = ∫⁻ ω', (∫⁻ ω, H ω ∂(κ ω')) ∂μ := by
    have hcomp := condExpKernel_comp_trim (μ := μ) hm
    conv_lhs => rw [← hcomp]
    rw [Measure.lintegral_bind κ.aemeasurable hH_meas.aemeasurable,
      lintegral_trim hm hH_meas.lintegral_kernel]
  rw [hdisint]
  calc ∫⁻ ω', (∫⁻ ω, H ω ∂(κ ω')) ∂μ
      ≤ ∫⁻ _ω', (1 : ℝ≥0∞) ∂μ := lintegral_mono_ae hfiber_le
    _ = 1 := by simp

/-- Exponential tail consequence of `lintegral_exp_condSubgaussian_quad_le_one`. -/
private lemma prob_ge_le_exp_of_lintegral_exp_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} {a u : ℝ}
    (hZ_meas : Measurable Z) (ha : 0 < a)
    (hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Z ω)) ∂μ ≤ 1) :
    μ.real {ω | u ≤ Z ω} ≤ Real.exp (-u * a) := by
  have hf_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (a * Z ω))) μ :=
    (Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp
      (hZ_meas.const_mul a))).aemeasurable
  have hsub : {ω | u ≤ Z ω} ⊆
      {ω | ENNReal.ofReal (Real.exp (a * u)) ≤ ENNReal.ofReal (Real.exp (a * Z ω))} :=
    fun ω (hω : u ≤ Z ω) ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ha.le))
  have hmarkov := (mul_meas_ge_le_lintegral₀ hf_meas (ENNReal.ofReal (Real.exp (a * u)))).trans
    hlint
  have hpos : 0 < Real.exp (a * u) := Real.exp_pos _
  have hreal : Real.exp (a * u) * μ.real {ω | u ≤ Z ω} ≤ 1 := by
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hmarkov
    rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le] at h1
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos.le).trans h1
  calc μ.real {ω | u ≤ Z ω}
      = Real.exp (-u * a) * (Real.exp (a * u) * μ.real {ω | u ≤ Z ω}) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp (-u * a) * 1 := mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le
    _ = Real.exp (-u * a) := mul_one _

end CoreMGF

/-! ## 2. Pointwise and Uniform `MTerm` Concentration (`lemma:fixed_Mf`, `prop:final_e_2_n`) -/

section MTermConcentration

/-- Pointwise upper-tail concentration of `MTerm` (`lemma:fixed_Mf`). -/
lemma prob_MTerm_ge_le {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y T m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hw_cnt : ∀ t, 0 < w t → 0 < taskSampleCount M t)
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    (hf_meas : ∀ t, Measurable (directDiff f fStar g t))
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)} {σ ν u : ℝ}
    (hdm : IsDataModel μ g x₁ v σ ν) (hu : 0 < u) :
    μ.real {ω | u ≤ MTerm M w g fStar f x₁ v ω} ≤
      Real.exp (-u * ((T : ℝ) / (8 * ν ^ 2)) * nEff M w) := by
  by_cases hne : (posWeightTasks w).Nonempty
  · obtain ⟨t₀, ht₀_mem⟩ := hne
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le t₀.1) t₀.2)
    have hnEff_pos : 0 < nEff M w := nEff_pos ⟨t₀, ht₀_mem⟩ hw_cnt
    rcases eq_or_lt_of_le hdm.nu_nonneg with hν0 | hν_pos
    · symm at hν0; subst hν0
      let hm := inputSigmaAlg_le hdm.x₁_meas
      let κ := condExpKernel μ (inputSigmaAlg x₁)
      have hv0 : ∀ p : Fin T × Fin m × Fin d_y, (fun ω ↦ v p.1 p.2.1 ω p.2.2) =ᵐ[μ] 0 := fun p ↦ by
        have hk : Kernel.HasSubgaussianMGF (fun ω ↦ v p.1 p.2.1 ω p.2.2)
            (Real.toNNReal (0 ^ 2)) κ (μ.trim hm) := hdm.v_cond_subG p.1 p.2.1 p.2.2
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Real.toNNReal_zero] at hk
        exact condExpKernel_comp_trim (μ := μ) hm ▸ hk.ae_eq_zero_of_hasSubgaussianMGF_zero'
      have hM_nonpos : ∀ᵐ ω ∂μ, MTerm M w g fStar f x₁ v ω ≤ 0 := by
        filter_upwards [ae_all_iff.mpr hv0] with ω hω
        rw [MTerm_def]
        refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hT_pos.le)
          (Finset.sum_nonpos fun q _ ↦ ?_)
        have hvq : v q.1 q.2 ω = 0 := by ext j; exact hω (q.1, q.2, j)
        rw [hvq, inner_zero_left, mul_zero, zero_sub, mul_neg]
        exact neg_nonpos.mpr (mul_nonneg (div_nonneg (hw q.1) (Nat.cast_nonneg _)) (sq_nonneg _))
      have hmeas0 : μ {ω | u ≤ MTerm M w g fStar f x₁ v ω} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hM_nonpos] with ω hω
        exact not_le.mpr (lt_of_le_of_lt hω hu)
      simp [Measure.real, hmeas0]
    · let a : ℝ := ((T : ℝ) / (8 * ν ^ 2)) * nEff M w
      have ha_pos : 0 < a := by positivity
      let γ : Fin T → ℝ := fun t ↦ a * w t / ((T : ℝ) * (taskSampleCount M t : ℝ))
      let αMap : Fin T × Fin m → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y) :=
        fun q z ↦ (4 * γ q.1) • directDiff f fStar g q.1 z
      let βMap : Fin T × Fin m → EuclideanSpace ℝ (Fin d_x) → ℝ :=
        fun q z ↦ γ q.1 * ‖directDiff f fStar g q.1 z‖ ^ 2
      have hα_meas : ∀ q ∈ M, Measurable (αMap q) := fun q _ ↦
        (hf_meas q.1).const_smul (4 * γ q.1)
      have hβ_meas : ∀ q ∈ M, Measurable (βMap q) := fun q _ ↦
        measurable_const.mul ((hf_meas q.1).norm.pow_const 2)
      have hquad : ∀ q ∈ M, ∀ z, (ν ^ 2 / 2) * ‖αMap q z‖ ^ 2 ≤ βMap q z := fun q _ z ↦ by
        dsimp [αMap, βMap]
        by_cases hwt : 0 < w q.1
        · have hnt_pos : (0 : ℝ) < taskSampleCount M q.1 := Nat.cast_pos.mpr (hw_cnt q.1 hwt)
          have hγ_nn : 0 ≤ γ q.1 := by dsimp [γ]; positivity
          have hγ_le : γ q.1 ≤ 1 / (8 * ν ^ 2) := by
            dsimp [γ, a]
            have hle := nEff_le M hwt
            have hmul := (le_div_iff₀ hwt).mp hle
            rw [div_le_div_iff₀ (mul_pos hT_pos hnt_pos) (by positivity)]
            calc (T : ℝ) / (8 * ν ^ 2) * nEff M w * w q.1 * (8 * ν ^ 2)
                = (T : ℝ) * (nEff M w * w q.1) := by field_simp [hν_pos.ne']
              _ ≤ 1 * ((T : ℝ) * (taskSampleCount M q.1 : ℝ)) := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left hmul hT_pos.le
          rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
          have h1 : (ν ^ 2 / 2) * ((4 * γ q.1) ^ 2 * ‖directDiff f fStar g q.1 z‖ ^ 2) =
              (8 * ν ^ 2 * γ q.1) * (γ q.1 * ‖directDiff f fStar g q.1 z‖ ^ 2) := by ring
          rw [h1]
          have h8 : 8 * ν ^ 2 * γ q.1 ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hγ_le (by positivity : 0 ≤ 8 * ν ^ 2)
            rwa [mul_one_div_cancel (by positivity)] at this
          exact mul_le_of_le_one_left (mul_nonneg hγ_nn (sq_nonneg _)) h8
        · have hw0 : w q.1 = 0 := le_antisymm (not_lt.mp hwt) (hw q.1)
          have hγ0 : γ q.1 = 0 := by dsimp [γ]; simp [hw0]
          simp [hγ0]
      have hlint := lintegral_exp_condSubgaussian_quad_le_one hdm M αMap βMap hα_meas hβ_meas hquad
      have heq_aM : ∀ ω, a * MTerm M w g fStar f x₁ v ω =
          ∑ q ∈ M, (inner ℝ (v q.1 q.2 ω) (αMap q (x₁ q.2 ω)) - βMap q (x₁ q.2 ω)) := fun ω ↦ by
        rw [MTerm_def, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp [αMap, βMap, γ]
        rw [real_inner_smul_right]
        ring
      simp_rw [← heq_aM] at hlint
      have hM_meas : Measurable (MTerm M w g fStar f x₁ v) := by
        have heq : MTerm M w g fStar f x₁ v = fun ω ↦ (1 / (T : ℝ)) * ∑ q ∈ M,
            (w q.1 / (taskSampleCount M q.1 : ℝ)) *
              (4 * inner ℝ (v q.1 q.2 ω) (directDiff f fStar g q.1 (x₁ q.2 ω)) -
                ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) := funext fun ω ↦ MTerm_def ..
        rw [heq]
        refine measurable_const.mul (Finset.measurable_fun_sum M fun q _ ↦ measurable_const.mul ?_)
        exact (measurable_const.mul (continuous_inner.measurable.comp
          ((hdm.v_meas q.1 q.2).prodMk ((hf_meas q.1).comp (hdm.x₁_meas q.2))))).sub
          (((hf_meas q.1).comp (hdm.x₁_meas q.2)).norm.pow_const 2)
      simpa [a, mul_assoc] using prob_ge_le_exp_of_lintegral_exp_le_one hM_meas ha_pos hlint
  · have hw0 : ∀ t, w t = 0 := fun t ↦ le_antisymm
      (not_lt.mp fun hlt ↦ hne ⟨t, (mem_posWeightTasks w t).mpr hlt⟩) (hw t)
    have hM0 : ∀ ω, MTerm M w g fStar f x₁ v ω = 0 := fun ω ↦ by simp [MTerm_def, hw0]
    have hempty : {ω | u ≤ MTerm M w g fStar f x₁ v ω} = ∅ := by
      ext ω; simp [hM0 ω, not_le_of_gt hu]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le

/-- Uniform high-probability upper bound on `MTerm` across `functionClass Θ fParam`
(repaired `prop:final_e_2_n`). -/
lemma prob_exists_MTerm_gt_le {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hw_cnt : ∀ t, 0 < w t → 0 < taskSampleCount M t)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν r_x r_v ε u : ℝ} {K_G : ℝ → ℝ}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)}
    (hdm : IsDataModel μ g x₁ v σ ν)
    (hf_meas : ∀ f ∈ functionClass Θ fParam, ∀ t, Measurable (directDiff f fStar g t))
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G)
    (hr_x : 2 * σ < r_x) (hr_v : 2 * ν * Real.sqrt (d_y : ℝ) < r_v)
    (hε : 0 ≤ ε) (hu : 0 < u)
    {N_F : Finset (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    (hNF_sub : (N_F : Set _) ⊆ functionClass Θ fParam)
    (hNF_net : ∀ f ∈ functionClass Θ fParam, ∃ f' ∈ N_F, normF (f - f') ≤ ε) :
    μ.real {ω | ∃ f ∈ functionClass Θ fParam,
        wAvg T w * K_G r_x * ε * (1 + 4 * r_v) + u / 2 < MTerm M w g fStar f x₁ v ω} ≤
      (N_F.card : ℝ) * Real.exp (-u * ((T : ℝ) / (16 * ν ^ 2)) * nEff M w) +
        (m : ℝ) * Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2)) +
        (M.card : ℝ) * Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) := by
  let F := functionClass Θ fParam
  have hr_x_nn : 0 ≤ r_x := lt_of_le_of_lt (by linarith [hdm.sigma_nonneg]) hr_x |>.le
  have hr_v_nn : 0 ≤ r_v := lt_of_le_of_lt
    (mul_nonneg (mul_nonneg (by norm_num) hdm.nu_nonneg) (Real.sqrt_nonneg _)) hr_v |>.le
  let E_net : Set Ω := {ω | ∃ f' ∈ N_F, u / 2 ≤ MTerm M w g fStar f' x₁ v ω}
  let E_x : Set Ω := {ω | ∃ i : Fin m, r_x < ‖x₁ i ω‖}
  let E_v : Set Ω := {ω | ∃ q ∈ M, r_v < ‖v q.1 q.2 ω‖}
  have hsub : {ω | ∃ f ∈ F, wAvg T w * K_G r_x * ε * (1 + 4 * r_v) + u / 2 <
      MTerm M w g fStar f x₁ v ω} ⊆ (E_net ∪ E_x) ∪ E_v := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or, E_net, E_x, E_v, Set.mem_ofPred, not_exists, not_and,
      not_le, not_lt] at hnot
    obtain ⟨⟨hM_lt, hx_le⟩, hv_le⟩ := hnot
    rcases hω with ⟨f, hf, hM_gt⟩
    obtain ⟨f', hf'_mem, hff'⟩ := hNF_net f hf
    have hf'_in_F : f' ∈ F := hNF_sub (Finset.mem_coe.mpr hf'_mem)
    have hdiff_le : MTerm M w g fStar f x₁ v ω - MTerm M w g fStar f' x₁ v ω ≤
        wAvg T w * K_G r_x * ε * (1 + 4 * r_v) := by
      rw [MTerm_def, MTerm_def, ← mul_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ q ∈ M,
          (w q.1 / (taskSampleCount M q.1 : ℝ)) *
              (4 * inner ℝ (v q.1 q.2 ω) (directDiff f fStar g q.1 (x₁ q.2 ω)) -
                ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) -
            (w q.1 / (taskSampleCount M q.1 : ℝ)) *
              (4 * inner ℝ (v q.1 q.2 ω) (directDiff f' fStar g q.1 (x₁ q.2 ω)) -
                ‖directDiff f' fStar g q.1 (x₁ q.2 ω)‖ ^ 2) ≤
          (w q.1 / (taskSampleCount M q.1 : ℝ)) * (K_G r_x * ε * (1 + 4 * r_v)) := fun q hq ↦ by
        rw [← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw q.1) (Nat.cast_nonneg _))
        have h_in : inner ℝ (v q.1 q.2 ω) (directDiff f fStar g q.1 (x₁ q.2 ω)) -
            inner ℝ (v q.1 q.2 ω) (directDiff f' fStar g q.1 (x₁ q.2 ω)) ≤
            r_v * (K_G r_x * ε) := by
          rw [← inner_sub_right]
          calc inner ℝ (v q.1 q.2 ω)
                (directDiff f fStar g q.1 (x₁ q.2 ω) - directDiff f' fStar g q.1 (x₁ q.2 ω))
              ≤ ‖v q.1 q.2 ω‖ *
                  ‖directDiff f fStar g q.1 (x₁ q.2 ω) - directDiff f' fStar g q.1 (x₁ q.2 ω)‖ :=
                real_inner_le_norm _ _
            _ ≤ r_v * (K_G r_x * ε) := mul_le_mul (hv_le q hq)
                ((hlip.directDiff_lipschitz_f r_x hr_x_nn f hf f' hf'_in_F q.1 _
                  (hx_le q.2)).trans
                  (mul_le_mul_of_nonneg_left hff' (hlip.K_G_nonneg r_x hr_x_nn)))
                (norm_nonneg _) hr_v_nn
        have h_sq : ‖directDiff f' fStar g q.1 (x₁ q.2 ω)‖ ^ 2 -
            ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2 ≤ K_G r_x * ε :=
          (le_abs_self _).trans (by
            rw [abs_sub_comm]
            exact (hlip.directDiff_sq_lipschitz_f r_x hr_x_nn f hf f' hf'_in_F q.1 _
              (hx_le q.2)).trans (mul_le_mul_of_nonneg_left hff' (hlip.K_G_nonneg r_x hr_x_nn)))
        linarith
      calc (1 / (T : ℝ)) * ∑ q ∈ M, ((w q.1 / (taskSampleCount M q.1 : ℝ)) *
              (4 * inner ℝ (v q.1 q.2 ω) (directDiff f fStar g q.1 (x₁ q.2 ω)) -
                ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) -
            (w q.1 / (taskSampleCount M q.1 : ℝ)) *
              (4 * inner ℝ (v q.1 q.2 ω) (directDiff f' fStar g q.1 (x₁ q.2 ω)) -
                ‖directDiff f' fStar g q.1 (x₁ q.2 ω)‖ ^ 2))
          ≤ (1 / (T : ℝ)) * ∑ q ∈ M,
              (w q.1 / (taskSampleCount M q.1 : ℝ)) * (K_G r_x * ε * (1 + 4 * r_v)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
              (one_div_nonneg.mpr (Nat.cast_nonneg T))
        _ ≤ wAvg T w * K_G r_x * ε * (1 + 4 * r_v) := by
            rw [sum_mem_eq_sum_rowSet M
              (fun t _ ↦ (w t / (taskSampleCount M t : ℝ)) * (K_G r_x * ε * (1 + 4 * r_v))),
              wAvg_def]
            have hC_nn : 0 ≤ K_G r_x * ε * (1 + 4 * r_v) :=
              mul_nonneg (mul_nonneg (hlip.K_G_nonneg r_x hr_x_nn) hε) (by positivity)
            have hrow : ∑ t : Fin T, ∑ _i ∈ rowSet M t,
                (w t / (taskSampleCount M t : ℝ)) * (K_G r_x * ε * (1 + 4 * r_v)) ≤
                ∑ t : Fin T, w t * (K_G r_x * ε * (1 + 4 * r_v)) := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              rw [Finset.sum_const, ← taskSampleCount_def, nsmul_eq_mul]
              by_cases hnt : taskSampleCount M t = 0
              · rw [hnt, Nat.cast_zero, zero_mul]
                exact mul_nonneg (hw t) hC_nn
              · rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hnt)]
            calc (1 / (T : ℝ)) * ∑ t : Fin T, ∑ _i ∈ rowSet M t,
                  (w t / (taskSampleCount M t : ℝ)) * (K_G r_x * ε * (1 + 4 * r_v))
                ≤ (1 / (T : ℝ)) * ∑ t : Fin T, w t * (K_G r_x * ε * (1 + 4 * r_v)) :=
                  mul_le_mul_of_nonneg_left hrow (one_div_nonneg.mpr (Nat.cast_nonneg T))
              _ = (∑ t : Fin T, w t) / (T : ℝ) * K_G r_x * ε * (1 + 4 * r_v) := by
                  rw [← Finset.sum_mul]; ring
    linarith [hM_lt f' hf'_mem]
  have hE_net : μ.real E_net ≤
      (N_F.card : ℝ) * Real.exp (-u * ((T : ℝ) / (16 * ν ^ 2)) * nEff M w) := by
    have heq : E_net = ⋃ f' ∈ N_F, {ω | u / 2 ≤ MTerm M w g fStar f' x₁ v ω} := by
      ext ω; simp [E_net]
    rw [heq]
    calc μ.real (⋃ f' ∈ N_F, {ω | u / 2 ≤ MTerm M w g fStar f' x₁ v ω})
        ≤ ∑ f' ∈ N_F, μ.real {ω | u / 2 ≤ MTerm M w g fStar f' x₁ v ω} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _f' ∈ N_F, Real.exp (-u * ((T : ℝ) / (16 * ν ^ 2)) * nEff M w) := by
          refine Finset.sum_le_sum fun f' hf' ↦ ?_
          have hb := prob_MTerm_ge_le M hw hw_cnt
            (hf_meas f' (hNF_sub (Finset.mem_coe.mpr hf'))) hdm (half_pos hu)
          rwa [show -(u / 2) * ((T : ℝ) / (8 * ν ^ 2)) * nEff M w =
            -u * ((T : ℝ) / (16 * ν ^ 2)) * nEff M w by ring] at hb
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add hE_net (prob_exists_norm_gt_le hdm.sigma_nonneg hr_x hdm.x₁_subG)))
        (prob_exists_mem_condNoise_norm_gt_le M hdm hr_v)))

end MTermConcentration

/-! ## 3. Pointwise and Uniform `MtTerm` Concentration (`lemma:fixed_Mf_t`, `prop:Mf_t`) -/

section MtTermConcentration

/-- Pointwise tail bound for `∑ t, (c t / T) * MtTerm s g fStar (fTuple t) x₁ v t ω` with general
nonnegative coefficients `c : Fin T → ℝ` and `1 < s` (`lemma:fixed_Mf_t`). -/
lemma prob_sum_MtTerm_coeff_ge_le {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y T m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : Fin T → ℝ} (hc : ∀ t, 0 ≤ c t) {cMaxInv : ℝ} (hc_inv_pos : 0 < cMaxInv)
    (hc_bound : ∀ t, c t * cMaxInv ≤ 1)
    {s : ℝ} (hs : 1 < s)
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fTuple : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    (hf_meas : ∀ t, Measurable (directDiff (fTuple t) fStar g t))
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)} {σ ν u : ℝ}
    (hdm : IsDataModel μ g x₁ v σ ν) (hu : 0 < u) :
    μ.real {ω | u ≤ ∑ t : Fin T, (c t / (T : ℝ)) * MtTerm s g fStar (fTuple t) x₁ v t ω} ≤
      Real.exp (-u * ((T : ℝ) * (s - 1) / (2 * ν ^ 2 * s ^ 2)) * cMaxInv) := by
  by_cases hT : T = 0
  · subst hT
    have hempty : {ω : Ω | u ≤ ∑ t : Fin 0, (c t / ((0 : ℕ) : ℝ)) *
        MtTerm s g fStar (fTuple t) x₁ v t ω} = ∅ := by
      ext ω; simp [not_le_of_gt hu]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    rcases eq_or_lt_of_le hdm.nu_nonneg with hν0 | hν_pos
    · symm at hν0; subst hν0
      let hm := inputSigmaAlg_le hdm.x₁_meas
      let κ := condExpKernel μ (inputSigmaAlg x₁)
      have hv0 : ∀ p : Fin T × Fin m × Fin d_y, (fun ω ↦ v p.1 p.2.1 ω p.2.2) =ᵐ[μ] 0 := fun p ↦ by
        have hk : Kernel.HasSubgaussianMGF (fun ω ↦ v p.1 p.2.1 ω p.2.2)
            (Real.toNNReal (0 ^ 2)) κ (μ.trim hm) := hdm.v_cond_subG p.1 p.2.1 p.2.2
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Real.toNNReal_zero] at hk
        exact condExpKernel_comp_trim (μ := μ) hm ▸ hk.ae_eq_zero_of_hasSubgaussianMGF_zero'
      have hM_nonpos : ∀ᵐ ω ∂μ,
          ∑ t : Fin T, (c t / (T : ℝ)) * MtTerm s g fStar (fTuple t) x₁ v t ω ≤ 0 := by
        filter_upwards [ae_all_iff.mpr hv0] with ω hω
        refine Finset.sum_nonpos fun t _ ↦ mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (hc t) hT_pos.le) ?_
        rw [MtTerm_def]
        refine Finset.sum_nonpos fun i _ ↦ ?_
        have hvi : v t i ω = 0 := by ext j; exact hω (t, i, j)
        rw [hvi, inner_zero_left, mul_zero, zero_sub]
        exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg _))
      have hmeas0 : μ {ω | u ≤ ∑ t : Fin T, (c t / (T : ℝ)) *
          MtTerm s g fStar (fTuple t) x₁ v t ω} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hM_nonpos] with ω hω
        exact not_le.mpr (lt_of_le_of_lt hω hu)
      simp [Measure.real, hmeas0]
    · have hs_pos : 0 < s := by linarith
      have hs1_pos : 0 < s - 1 := sub_pos.mpr hs
      let a : ℝ := ((T : ℝ) * (s - 1) / (2 * ν ^ 2 * s ^ 2)) * cMaxInv
      have ha_pos : 0 < a := by positivity
      let γ : Fin T → ℝ := fun t ↦ a * (c t / (T : ℝ))
      let αMap : Fin T × Fin m → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y) :=
        fun q z ↦ (2 * s * γ q.1) • directDiff (fTuple q.1) fStar g q.1 z
      let βMap : Fin T × Fin m → EuclideanSpace ℝ (Fin d_x) → ℝ :=
        fun q z ↦ (s - 1) * γ q.1 * ‖directDiff (fTuple q.1) fStar g q.1 z‖ ^ 2
      have hα_meas : ∀ q ∈ (Finset.univ : Finset (Fin T × Fin m)), Measurable (αMap q) :=
        fun q _ ↦ (hf_meas q.1).const_smul (2 * s * γ q.1)
      have hβ_meas : ∀ q ∈ (Finset.univ : Finset (Fin T × Fin m)), Measurable (βMap q) :=
        fun q _ ↦ measurable_const.mul ((hf_meas q.1).norm.pow_const 2)
      have hquad : ∀ q ∈ (Finset.univ : Finset (Fin T × Fin m)), ∀ z,
          (ν ^ 2 / 2) * ‖αMap q z‖ ^ 2 ≤ βMap q z := fun q _ z ↦ by
        dsimp [αMap, βMap]
        have hγ_nn : 0 ≤ γ q.1 := by
          dsimp [γ]; exact mul_nonneg ha_pos.le (div_nonneg (hc q.1) hT_pos.le)
        have hγ_le : γ q.1 ≤ (s - 1) / (2 * ν ^ 2 * s ^ 2) := by
          dsimp [γ, a]
          have h1 : (T : ℝ) * (s - 1) / (2 * ν ^ 2 * s ^ 2) * cMaxInv * (c q.1 / (T : ℝ)) =
              ((s - 1) / (2 * ν ^ 2 * s ^ 2)) * (c q.1 * cMaxInv) := by
            field_simp [hT_pos.ne', hν_pos.ne', hs_pos.ne']
          rw [h1]
          exact mul_le_of_le_one_right (by positivity) (hc_bound q.1)
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        have hrew : (ν ^ 2 / 2) *
            ((2 * s * γ q.1) ^ 2 * ‖directDiff (fTuple q.1) fStar g q.1 z‖ ^ 2) =
            (2 * ν ^ 2 * s ^ 2 * γ q.1) *
              (γ q.1 * ‖directDiff (fTuple q.1) fStar g q.1 z‖ ^ 2) := by ring
        rw [hrew]
        have h2 : 2 * ν ^ 2 * s ^ 2 * γ q.1 ≤ s - 1 := by
          have := mul_le_mul_of_nonneg_left hγ_le (by positivity : 0 ≤ 2 * ν ^ 2 * s ^ 2)
          rwa [mul_div_cancel₀ _ (by positivity)] at this
        calc (2 * ν ^ 2 * s ^ 2 * γ q.1) * (γ q.1 * ‖directDiff (fTuple q.1) fStar g q.1 z‖ ^ 2)
            ≤ (s - 1) * (γ q.1 * ‖directDiff (fTuple q.1) fStar g q.1 z‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h2 (mul_nonneg hγ_nn (sq_nonneg _))
          _ = (s - 1) * γ q.1 * ‖directDiff (fTuple q.1) fStar g q.1 z‖ ^ 2 := by ring
      have hlint := lintegral_exp_condSubgaussian_quad_le_one hdm Finset.univ αMap βMap
        hα_meas hβ_meas hquad
      let Z : Ω → ℝ := fun ω ↦ ∑ t : Fin T, (c t / (T : ℝ)) * MtTerm s g fStar (fTuple t) x₁ v t ω
      have heq_aZ : ∀ ω, a * Z ω = ∑ q : Fin T × Fin m,
          (inner ℝ (v q.1 q.2 ω) (αMap q (x₁ q.2 ω)) - βMap q (x₁ q.2 ω)) := fun ω ↦ by
        dsimp [Z]
        rw [Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [MtTerm_def, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [αMap, βMap, γ]
        rw [real_inner_smul_right]; ring
      simp_rw [← heq_aZ] at hlint
      have hZ_meas : Measurable Z := by
        refine Finset.measurable_fun_sum Finset.univ fun t _ ↦ measurable_const.mul ?_
        have heq : MtTerm s g fStar (fTuple t) x₁ v t = fun ω ↦ ∑ i : Fin m,
            (2 * s * inner ℝ (v t i ω) (directDiff (fTuple t) fStar g t (x₁ i ω)) -
              (s - 1) * ‖directDiff (fTuple t) fStar g t (x₁ i ω)‖ ^ 2) :=
          funext fun ω ↦ MtTerm_def ..
        rw [heq]
        refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
        exact (measurable_const.mul (continuous_inner.measurable.comp
          ((hdm.v_meas t i).prodMk ((hf_meas t).comp (hdm.x₁_meas i))))).sub
          (measurable_const.mul (((hf_meas t).comp (hdm.x₁_meas i)).norm.pow_const 2))
      simpa [Z, a, mul_assoc] using prob_ge_le_exp_of_lintegral_exp_le_one hZ_meas ha_pos hlint

/-- Pointwise concentration of `∑ t, (s^(2*(T-1-t)) * β_t / (T * n_t)) * MtTerm s ...`
(`lemma:fixed_Mf_t` in literal `n_t` denominator form). -/
lemma prob_sum_MtTerm_ge_le {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y T m : ℕ} (hT : 0 < T) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {β : Fin T → ℝ} (hβ : ∀ t, 0 < β t)
    (hcnt : ∀ t, 0 < taskSampleCount M t) {s : ℝ} (hs : 1 < s)
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fTuple : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    (hf_meas : ∀ t, Measurable (directDiff (fTuple t) fStar g t))
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)} {σ ν u : ℝ}
    (hdm : IsDataModel μ g x₁ v σ ν) (hu : 0 < u) :
    let wS : Fin T → ℝ := fun t ↦ s ^ (2 * (T - 1 - t.1)) * β t
    μ.real {ω | u ≤ ∑ t : Fin T, (wS t / ((T : ℝ) * (taskSampleCount M t : ℝ))) *
        MtTerm s g fStar (fTuple t) x₁ v t ω} ≤
      Real.exp (-u * ((T : ℝ) * (s - 1) / (2 * ν ^ 2 * s ^ 2)) * nEff M wS) := by
  intro wS
  have hs_pos : 0 < s := by linarith
  have hwS_pos : ∀ t, 0 < wS t := fun t ↦ mul_pos (pow_pos hs_pos _) (hβ t)
  have hne : (posWeightTasks wS).Nonempty := ⟨⟨0, hT⟩, (mem_posWeightTasks wS _).mpr (hwS_pos _)⟩
  have hnEff_pos : 0 < nEff M wS := nEff_pos hne fun t _ ↦ hcnt t
  let c : Fin T → ℝ := fun t ↦ wS t / (taskSampleCount M t : ℝ)
  have hc_nn : ∀ t, 0 ≤ c t := fun t ↦ div_nonneg (hwS_pos t).le (Nat.cast_nonneg _)
  have hc_bound : ∀ t, c t * nEff M wS ≤ 1 := fun t ↦ by
    dsimp [c]
    have hnt : (0 : ℝ) < taskSampleCount M t := Nat.cast_pos.mpr (hcnt t)
    have hle := nEff_le M (hwS_pos t)
    rw [div_mul_eq_mul_div, div_le_one hnt, mul_comm]
    exact (le_div_iff₀ (hwS_pos t)).mp hle
  have heq : ∀ ω, (∑ t : Fin T, (wS t / ((T : ℝ) * (taskSampleCount M t : ℝ))) *
      MtTerm s g fStar (fTuple t) x₁ v t ω) =
      ∑ t : Fin T, (c t / (T : ℝ)) * MtTerm s g fStar (fTuple t) x₁ v t ω := fun ω ↦
    Finset.sum_congr rfl fun t _ ↦ by dsimp [c]; ring
  simp_rw [heq]
  exact prob_sum_MtTerm_coeff_ge_le hc_nn hnEff_pos hc_bound hs hf_meas hdm hu

/-- Uniform high-probability upper bound over `T`-tuples `fTuple : Fin T → functionClass Θ fParam`
for `∑ t, (γ t / (T * m)) * MtTerm 2 g fStar (fTuple t) x₁ v t ω` (`prop:Mf_t` in the exact
`1 / m`-scaled form invoked by `theorem:regularization-full` via `β_t' / n_t = β_t / m`). -/
lemma prob_exists_tuple_sum_MtTerm_div_m_gt_le {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {d_x d_y p T m : ℕ} (hT : 0 < T) (hm_pos : 0 < m)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : Fin T → ℝ} (hγ : ∀ t, 0 < γ t)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν r_x r_v ε u : ℝ} {K_G : ℝ → ℝ}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)}
    (hdm : IsDataModel μ g x₁ v σ ν)
    (hf_meas : ∀ f ∈ functionClass Θ fParam, ∀ t, Measurable (directDiff f fStar g t))
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G)
    (hr_x : 2 * σ < r_x) (hr_v : 2 * ν * Real.sqrt (d_y : ℝ) < r_v) (hu : 0 < u)
    {N_F : Finset (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    (hNF_sub : (N_F : Set _) ⊆ functionClass Θ fParam)
    (hNF_net : ∀ f ∈ functionClass Θ fParam, ∃ f' ∈ N_F, normF (f - f') ≤ ε) :
    let mEff : ℝ := Finset.univ.inf' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun t ↦ (m : ℝ) / γ t)
    μ.real {ω | ∃ fTuple : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y),
        (∀ t, fTuple t ∈ functionClass Θ fParam) ∧
        wAvg T γ * K_G r_x * ε * (1 + 4 * r_v) + u / 2 <
          ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) * MtTerm 2 g fStar (fTuple t) x₁ v t ω} ≤
      (N_F.card : ℝ) ^ T * Real.exp (-u * ((T : ℝ) / (16 * ν ^ 2)) * mEff) +
        (m : ℝ) * Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2)) +
        ((T * m : ℕ) : ℝ) *
          Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) := by
  classical
  intro mEff
  let F := functionClass Θ fParam
  have hm_real_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmEff_pos : 0 < mEff :=
    (Finset.lt_inf'_iff ⟨⟨0, hT⟩, Finset.mem_univ _⟩).mpr fun t _ ↦ div_pos hm_real_pos (hγ t)
  have hr_x_nn : 0 ≤ r_x := lt_of_le_of_lt (by linarith [hdm.sigma_nonneg]) hr_x |>.le
  have hr_v_nn : 0 ≤ r_v := lt_of_le_of_lt
    (mul_nonneg (mul_nonneg (by norm_num) hdm.nu_nonneg) (Real.sqrt_nonneg _)) hr_v |>.le
  let N_T : Finset (Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) :=
    Fintype.piFinset fun _ : Fin T ↦ N_F
  let E_net : Set Ω := {ω | ∃ f' ∈ N_T,
    u / 2 ≤ ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) * MtTerm 2 g fStar (f' t) x₁ v t ω}
  let E_x : Set Ω := {ω | ∃ i : Fin m, r_x < ‖x₁ i ω‖}
  let E_v : Set Ω := {ω | ∃ (t : Fin T) (i : Fin m), r_v < ‖v t i ω‖}
  have hsub : {ω | ∃ fTuple : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y),
      (∀ t, fTuple t ∈ F) ∧
      wAvg T γ * K_G r_x * ε * (1 + 4 * r_v) + u / 2 <
        ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) * MtTerm 2 g fStar (fTuple t) x₁ v t ω} ⊆
      (E_net ∪ E_x) ∪ E_v := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or, E_net, E_x, E_v, Set.mem_ofPred, not_exists, not_and,
      not_le, not_lt] at hnot
    obtain ⟨⟨hM_lt, hx_le⟩, hv_le⟩ := hnot
    rcases hω with ⟨fTuple, hfTuple, hM_gt⟩
    have hex_net : ∀ t : Fin T, ∃ f' ∈ N_F, normF (fTuple t - f') ≤ ε :=
      fun t ↦ hNF_net (fTuple t) (hfTuple t)
    choose f' hf'_mem hff' using hex_net
    have hf'_in_NT : f' ∈ N_T := Fintype.mem_piFinset.mpr hf'_mem
    have hf'_in_F : ∀ t, f' t ∈ F := fun t ↦ hNF_sub (Finset.mem_coe.mpr (hf'_mem t))
    have hdiff_le : (∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
          MtTerm 2 g fStar (fTuple t) x₁ v t ω) -
        (∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
          MtTerm 2 g fStar (f' t) x₁ v t ω) ≤
        wAvg T γ * K_G r_x * ε * (1 + 4 * r_v) := by
      rw [← Finset.sum_sub_distrib]
      have htask : ∀ t : Fin T,
          (γ t / ((T : ℝ) * (m : ℝ))) * MtTerm 2 g fStar (fTuple t) x₁ v t ω -
            (γ t / ((T : ℝ) * (m : ℝ))) * MtTerm 2 g fStar (f' t) x₁ v t ω ≤
          (γ t / (T : ℝ)) * (K_G r_x * ε * (1 + 4 * r_v)) := fun t ↦ by
        rw [← mul_sub, MtTerm_def, MtTerm_def, ← Finset.sum_sub_distrib]
        have hsample : ∀ i : Fin m,
            (2 * 2 * inner ℝ (v t i ω) (directDiff (fTuple t) fStar g t (x₁ i ω)) -
                (2 - 1) * ‖directDiff (fTuple t) fStar g t (x₁ i ω)‖ ^ 2) -
              (2 * 2 * inner ℝ (v t i ω) (directDiff (f' t) fStar g t (x₁ i ω)) -
                (2 - 1) * ‖directDiff (f' t) fStar g t (x₁ i ω)‖ ^ 2) ≤
            K_G r_x * ε * (1 + 4 * r_v) := fun i ↦ by
          have h_in : inner ℝ (v t i ω) (directDiff (fTuple t) fStar g t (x₁ i ω)) -
              inner ℝ (v t i ω) (directDiff (f' t) fStar g t (x₁ i ω)) ≤
              r_v * (K_G r_x * ε) := by
            rw [← inner_sub_right]
            exact (real_inner_le_norm _ _).trans (mul_le_mul (hv_le t i)
              ((hlip.directDiff_lipschitz_f r_x hr_x_nn (fTuple t) (hfTuple t) (f' t)
                (hf'_in_F t) t _ (hx_le i)).trans
                (mul_le_mul_of_nonneg_left (hff' t) (hlip.K_G_nonneg r_x hr_x_nn)))
              (norm_nonneg _) hr_v_nn)
          have h_sq : ‖directDiff (f' t) fStar g t (x₁ i ω)‖ ^ 2 -
              ‖directDiff (fTuple t) fStar g t (x₁ i ω)‖ ^ 2 ≤ K_G r_x * ε :=
            (le_abs_self _).trans (by
              rw [abs_sub_comm]
              exact (hlip.directDiff_sq_lipschitz_f r_x hr_x_nn (fTuple t) (hfTuple t) (f' t)
                (hf'_in_F t) t _ (hx_le i)).trans
                (mul_le_mul_of_nonneg_left (hff' t) (hlip.K_G_nonneg r_x hr_x_nn)))
          linarith
        calc (γ t / ((T : ℝ) * (m : ℝ))) * ∑ i : Fin m,
              ((2 * 2 * inner ℝ (v t i ω) (directDiff (fTuple t) fStar g t (x₁ i ω)) -
                  (2 - 1) * ‖directDiff (fTuple t) fStar g t (x₁ i ω)‖ ^ 2) -
                (2 * 2 * inner ℝ (v t i ω) (directDiff (f' t) fStar g t (x₁ i ω)) -
                  (2 - 1) * ‖directDiff (f' t) fStar g t (x₁ i ω)‖ ^ 2))
            ≤ (γ t / ((T : ℝ) * (m : ℝ))) * ∑ _i : Fin m, (K_G r_x * ε * (1 + 4 * r_v)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsample i)
                (div_nonneg (hγ t).le (by positivity))
          _ = (γ t / (T : ℝ)) * (K_G r_x * ε * (1 + 4 * r_v)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              field_simp [hm_real_pos.ne']
      calc ∑ t : Fin T, ((γ t / ((T : ℝ) * (m : ℝ))) * MtTerm 2 g fStar (fTuple t) x₁ v t ω -
              (γ t / ((T : ℝ) * (m : ℝ))) * MtTerm 2 g fStar (f' t) x₁ v t ω)
          ≤ ∑ t : Fin T, (γ t / (T : ℝ)) * (K_G r_x * ε * (1 + 4 * r_v)) :=
            Finset.sum_le_sum fun t _ ↦ htask t
        _ = wAvg T γ * K_G r_x * ε * (1 + 4 * r_v) := by
            rw [← Finset.sum_mul, ← Finset.sum_div, wAvg_def]; ring
    linarith [hM_lt f' hf'_in_NT]
  have hE_net : μ.real E_net ≤
      (N_F.card : ℝ) ^ T * Real.exp (-u * ((T : ℝ) / (16 * ν ^ 2)) * mEff) := by
    have heq : E_net = ⋃ f' ∈ N_T,
        {ω | u / 2 ≤ ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
          MtTerm 2 g fStar (f' t) x₁ v t ω} := by ext ω; simp [E_net]
    rw [heq]
    let c : Fin T → ℝ := fun t ↦ γ t / (m : ℝ)
    have hc_nn : ∀ t, 0 ≤ c t := fun t ↦ div_nonneg (hγ t).le hm_real_pos.le
    have hc_bound : ∀ t, c t * mEff ≤ 1 := fun t ↦ by
      dsimp [c, mEff]
      have hle : Finset.univ.inf' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun s ↦ (m : ℝ) / γ s) ≤
          (m : ℝ) / γ t := Finset.inf'_le _ (Finset.mem_univ t)
      rw [div_mul_eq_mul_div, div_le_one hm_real_pos, mul_comm]
      exact (le_div_iff₀ (hγ t)).mp hle
    have hcard : (N_T.card : ℝ) = (N_F.card : ℝ) ^ T := by
      simp [N_T]
    calc μ.real (⋃ f' ∈ N_T, {ω | u / 2 ≤ ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
            MtTerm 2 g fStar (f' t) x₁ v t ω})
        ≤ ∑ f' ∈ N_T, μ.real {ω | u / 2 ≤ ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
            MtTerm 2 g fStar (f' t) x₁ v t ω} := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _f' ∈ N_T, Real.exp (-u * ((T : ℝ) / (16 * ν ^ 2)) * mEff) := by
          refine Finset.sum_le_sum fun f' hf' ↦ ?_
          have hf'_meas : ∀ t, Measurable (directDiff (f' t) fStar g t) := fun t ↦
            hf_meas (f' t) (hNF_sub (Finset.mem_coe.mpr (Fintype.mem_piFinset.mp hf' t))) t
          have hrew : ∀ ω, (∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
              MtTerm 2 g fStar (f' t) x₁ v t ω) =
              ∑ t : Fin T, (c t / (T : ℝ)) * MtTerm 2 g fStar (f' t) x₁ v t ω := fun ω ↦
            Finset.sum_congr rfl fun t _ ↦ by dsimp [c]; ring
          simp_rw [hrew]
          have hb := prob_sum_MtTerm_coeff_ge_le hc_nn hmEff_pos hc_bound
            (by norm_num : (1 : ℝ) < 2) hf'_meas hdm (half_pos hu)
          rwa [show -(u / 2) * ((T : ℝ) * (2 - 1) / (2 * ν ^ 2 * 2 ^ 2)) * mEff =
            -u * ((T : ℝ) / (16 * ν ^ 2)) * mEff by ring] at hb
      _ = (N_F.card : ℝ) ^ T * Real.exp (-u * ((T : ℝ) / (16 * ν ^ 2)) * mEff) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add hE_net (prob_exists_norm_gt_le hdm.sigma_nonneg hr_x hdm.x₁_subG)))
        (prob_exists_all_condNoise_norm_gt_le hdm hr_v)))

/-- General `w_t / (T * n_t)` specialization of `prob_exists_tuple_sum_MtTerm_div_m_gt_le`
(`prop:Mf_t` with `γ_t = m * w_t / n_t`, showing the exact `m / n_t` discretization prefactor). -/
lemma prob_exists_tuple_sum_MtTerm_gt_le {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {d_x d_y p T m : ℕ} (hT : 0 < T) (hm_pos : 0 < m)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {β : Fin T → ℝ} (hβ : ∀ t, 0 < β t)
    (hcnt : ∀ t, 0 < taskSampleCount M t)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν r_x r_v ε u : ℝ} {K_G : ℝ → ℝ}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)}
    (hdm : IsDataModel μ g x₁ v σ ν)
    (hf_meas : ∀ f ∈ functionClass Θ fParam, ∀ t, Measurable (directDiff f fStar g t))
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G)
    (hr_x : 2 * σ < r_x) (hr_v : 2 * ν * Real.sqrt (d_y : ℝ) < r_v) (hu : 0 < u)
    {N_F : Finset (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    (hNF_sub : (N_F : Set _) ⊆ functionClass Θ fParam)
    (hNF_net : ∀ f ∈ functionClass Θ fParam, ∃ f' ∈ N_F, normF (f - f') ≤ ε) :
    let w : Fin T → ℝ := fun t ↦ (4 : ℝ) ^ (T - 1 - t.1) * β t
    let γ : Fin T → ℝ := fun t ↦ (m : ℝ) * w t / (taskSampleCount M t : ℝ)
    μ.real {ω | ∃ fTuple : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y),
        (∀ t, fTuple t ∈ functionClass Θ fParam) ∧
        wAvg T γ * K_G r_x * ε * (1 + 4 * r_v) + u / 2 <
          ∑ t : Fin T, (w t / ((T : ℝ) * (taskSampleCount M t : ℝ))) *
            MtTerm 2 g fStar (fTuple t) x₁ v t ω} ≤
      (N_F.card : ℝ) ^ T * Real.exp (-u * ((T : ℝ) / (16 * ν ^ 2)) * nEff M w) +
        (m : ℝ) * Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2)) +
        ((T * m : ℕ) : ℝ) *
          Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) := by
  intro w γ
  have hm_real_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hw_pos : ∀ t, 0 < w t := fun t ↦ mul_pos (by positivity) (hβ t)
  have hγ_pos : ∀ t, 0 < γ t := fun t ↦
    div_pos (mul_pos hm_real_pos (hw_pos t)) (Nat.cast_pos.mpr (hcnt t))
  have hrew_sum : ∀ (fTuple : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) ω,
      (∑ t : Fin T, (w t / ((T : ℝ) * (taskSampleCount M t : ℝ))) *
        MtTerm 2 g fStar (fTuple t) x₁ v t ω) =
      ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
        MtTerm 2 g fStar (fTuple t) x₁ v t ω := fun fTuple ω ↦
    Finset.sum_congr rfl fun t _ ↦ by
      dsimp [γ]
      have hnt : (taskSampleCount M t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hcnt t).ne'
      field_simp [hm_real_pos.ne', hnt]
  have hmEff_eq : (Finset.univ.inf' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ fun t ↦ (m : ℝ) / γ t) =
      nEff M w := by
    have hne : (posWeightTasks w).Nonempty := ⟨⟨0, hT⟩, (mem_posWeightTasks w _).mpr (hw_pos _)⟩
    simp only [nEff_def, hne, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' hne _ fun t _ ↦ ?_
      refine (Finset.inf'_le _ (Finset.mem_univ t)).trans_eq ?_
      dsimp [γ]
      have hnt : (taskSampleCount M t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hcnt t).ne'
      field_simp [hm_real_pos.ne', (hw_pos t).ne', hnt]
    · refine Finset.le_inf' _ _ fun t _ ↦ ?_
      refine (Finset.inf'_le _ ((mem_posWeightTasks w t).mpr (hw_pos t))).trans_eq ?_
      dsimp [γ]
      have hnt : (taskSampleCount M t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hcnt t).ne'
      field_simp [hm_real_pos.ne', (hw_pos t).ne', hnt]
  have hset : {ω | ∃ fTuple : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y),
        (∀ t, fTuple t ∈ functionClass Θ fParam) ∧
        wAvg T γ * K_G r_x * ε * (1 + 4 * r_v) + u / 2 <
          ∑ t : Fin T, (w t / ((T : ℝ) * (taskSampleCount M t : ℝ))) *
            MtTerm 2 g fStar (fTuple t) x₁ v t ω} =
      {ω | ∃ fTuple : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y),
        (∀ t, fTuple t ∈ functionClass Θ fParam) ∧
        wAvg T γ * K_G r_x * ε * (1 + 4 * r_v) + u / 2 <
          ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
            MtTerm 2 g fStar (fTuple t) x₁ v t ω} := by
    ext ω; simp only [Set.mem_ofPred, hrew_sum]
  rw [hset, ← hmEff_eq]
  exact prob_exists_tuple_sum_MtTerm_div_m_gt_le hT hm_pos hγ_pos hdm hf_meas hlip hr_x hr_v hu
    hNF_sub hNF_net

end MtTermConcentration

end Papers.arxiv_2604_17578
