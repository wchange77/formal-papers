module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Giuseppe Caire, Sławomir
   Stańczak, "Robust mmWave/sub-THz multi-connectivity using minimal coordination and coarse
   synchronization", arXiv:2308.02324 (v1), https://arxiv.org/abs/2308.02324. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02324.Capacity
public import Papers.arxiv_2308_02324.NonCoherentRates

import PaperLib.Probability.Concentration.Hoeffding
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Phase Diversity, Cyclic Delay Diversity, and Space-Time Coding

Formalization of phase diversity for non-coherent joint transmission (NCJT), cyclic delay
diversity (CDD), two-transmitter Alamouti coding, two-transmitter selection, and non-coherent
joint Alamouti (NCJA) with phase diversity under standard Lean axioms: `phaseDivEffChannel`,
`phaseDivInstRate`, `phaseDivInstRate_tail_le`, `phaseDivInstRate_tendstoInProbability`
(`prop:lln`), `rBar_le_log`, `rBar_one_eq`, `rBar_lt_log`, `rBarOut` (`rBarOut_eq_max`,
`rBarOut_ge_txSelection`, `rBarOut_le_outageCapacity`), `phaseDiv_ergodicRate_eq_ncjt`,
`cddPhase`, `cdd_ergodicRate_eq_ncjt`, `alamoutiTwoEffRate`, `twoTxSelInstRate`,
`twoTxSelErgodicRate`, `txSelection_lt_twoTxSel`, `ncjaInstRate`, `ncjaEffRateWithoutPhaseDiv`,
`ncjaBar`, `ncja_ergodicRate_eq`, `ncja_tendstoInProbability`, `firstHalf`, `secondHalf`.
-/

public section

namespace Papers.arxiv_2308_02324

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder ENNReal ProbabilityTheory Topology unitInterval

/-! ### Private product-measure, phase-invariance, and conditional Hoeffding helpers -/

private lemma isProbMap {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → α} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf .univ, Set.preimage_univ, measure_univ]⟩
private lemma pi_ber_iIndep (L : ℕ) (p_B : unitInterval) :
    iIndepFun (fun l (b : Fin L → Bool) ↦ b l)
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) :=
  iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
private lemma pi_ber_hasLaw (L : ℕ) (p_B : unitInterval) (l : Fin L) :
    HasLaw (fun b : Fin L → Bool ↦ b l) Ber(false, true, p_B)
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) :=
  (measurePreserving_eval (fun _ : Fin L ↦ Ber(false, true, p_B)) l).hasLaw
private lemma measurable_sum_cexp_pi {ι : Type*} [Fintype ι] :
    Measurable fun t : ι → ℝ ↦ ∑ l : ι, Complex.exp (Complex.I * t l) :=
  Finset.measurable_sum _ fun l _ ↦ Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply l)))
private lemma norm_sum_cexp_le_card {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    ‖∑ l : ι, Complex.exp (Complex.I * t l)‖ ≤ (Fintype.card ι : ℝ) :=
  (norm_sum_le _ _).trans (by simp [Complex.norm_exp_I_mul_ofReal])
private lemma norm_sum_cexp_fin_le (k : ℕ) (t : Fin k → ℝ) :
    ‖∑ l : Fin k, Complex.exp (Complex.I * t l)‖ ≤ (k : ℝ) := by
  simpa only [Fintype.card_fin] using norm_sum_cexp_le_card t
private lemma norm_sum_channelCoeff_fin_le {L : ℕ} (b : Fin L → Bool) (t : Fin L → ℝ) :
    ‖∑ l : Fin L, channelCoeff (b l) (t l)‖ ≤ (L : ℝ) :=
  (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun l _ ↦
    show ‖channelCoeff (b l) (t l)‖ ≤ 1 from by
      cases b l <;> simp [channelCoeff_apply, Complex.norm_exp_I_mul_ofReal]).trans (by simp)
private lemma integrable_log_add_norm_sq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f₁ : α → ℂ}
    {f₂ : β → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {M P : ℝ} (hP : 0 ≤ P)
    (h₁ : ∀ x, ‖f₁ x‖ ≤ M) (h₂ : ∀ y, ‖f₂ y‖ ≤ M) :
    Integrable (fun p : α × β ↦ Real.log (1 + (‖f₁ p.1‖ ^ 2 + ‖f₂ p.2‖ ^ 2) * P)) (μ.prod ν) :=
  Integrable.of_mem_Icc 0 (Real.log (1 + 2 * M ^ 2 * P)) ((Real.measurable_log.comp
    (measurable_const.add ((((continuous_norm.measurable.comp (hf₁.comp
      measurable_fst)).pow_const 2).add ((continuous_norm.measurable.comp
      (hf₂.comp measurable_snd)).pow_const 2)).mul measurable_const))).aemeasurable)
    (Filter.Eventually.of_forall fun p ↦ ⟨Real.log_nonneg (le_add_of_nonneg_right (by positivity)),
      Real.log_le_log (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        ((add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h₁ p.1) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (h₂ p.2) 2)).trans_eq (two_mul _).symm) hP))⟩)
private def transposeMeasurableEquiv (ι : Type*) (K : ℕ) : (ι × Fin K → ℝ) ≃ᵐ (Fin K → ι → ℝ)
  where
  toFun f k i := f (i, k); invFun g p := g p.2 p.1; left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
    measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
private lemma hasLaw_columns_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {ι : Type*} [Fintype ι] {K : ℕ} {φ : ι → Fin K → Ω → ℝ}
    (hφ_ind : iIndepFun (fun p : ι × Fin K ↦ fun ω ↦ φ p.1 p.2 ω) Pr)
    (hφ_law : ∀ i k, HasLaw (φ i k) phaseMeasure Pr) :
    HasLaw (fun ω (k : Fin K) (i : ι) ↦ φ i k ω)
      (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : ι ↦ phaseMeasure) Pr := by
  have : IsProbabilityMeasure Pr := hφ_ind.isProbabilityMeasure
  let e := transposeMeasurableEquiv ι K
  refine (MeasurePreserving.symm e.symm ⟨e.symm.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    ).hasLaw.comp (hφ_ind.hasLaw_pi fun p : ι × Fin K ↦ hφ_law p.1 p.2)
  have hpre : e.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k : Fin K ↦ Set.univ.pi fun i : ι ↦ s (i, k) := by
    ext g; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Prod.forall]
    exact forall_comm
  rw [e.symm.map_apply, hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]; exact Finset.prod_comm
private lemma map_cexp_shift_pi {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ phaseMeasure).map (fun u i ↦ Complex.exp (Complex.I * (t i + u i))) =
      (Measure.pi fun _ : ι ↦ phaseMeasure).map (fun u i ↦ Complex.exp (Complex.I * u i)) := by
  have hlaw (s : ι → ℝ) : HasLaw (fun u i ↦ Complex.exp (Complex.I * (s i + u i)))
      (Measure.pi fun _ : ι ↦ phaseMeasure.map fun x : ℝ ↦ Complex.exp (Complex.I * x))
      (Measure.pi fun _ : ι ↦ phaseMeasure) :=
    ((iIndepFun_pi (μ := fun _ : ι ↦ phaseMeasure) fun _ ↦ measurable_id.aemeasurable).comp
      (fun i x ↦ Complex.exp (Complex.I * (s i + x))) fun _ ↦
      Continuous.measurable (by fun_prop)).hasLaw_pi fun i ↦ by
        have h := (HasLaw.mk (Continuous.measurable (f := fun x : ℝ ↦
          Complex.exp (Complex.I * (s i + x))) (by fun_prop)).aemeasurable rfl).fun_comp
          (measurePreserving_eval (fun _ : ι ↦ phaseMeasure) i).hasLaw
        rwa [show phaseMeasure.map (fun x : ℝ ↦ Complex.exp (Complex.I * (s i + x))) =
          phaseMeasure.map (fun x : ℝ ↦ Complex.exp (Complex.I * x)) from by
            simpa [add_comm] using map_phaseShift_cexp_phaseMeasure (s i)] at h
  have hz : (fun (u : ι → ℝ) i ↦ Complex.exp (Complex.I * ((0 : ℝ) + u i))) =
      fun u i ↦ Complex.exp (Complex.I * u i) := by funext u i; simp
  rw [(hlaw t).map_eq, ← hz, (hlaw fun _ ↦ 0).map_eq]
private lemma integral_empiricalMean_eq_conditional {Ω α γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace γ] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {ν : Measure γ} [IsProbabilityMeasure ν] {K : ℕ} (hK : 1 ≤ K) {X : Ω → α}
    (hX : AEMeasurable X Pr) {Z : Ω → Fin K → γ}
    (hZ : HasLaw Z (Measure.pi fun _ : Fin K ↦ ν) Pr) (hXZ : IndepFun X Z Pr) {f : α → γ → ℝ}
    (hf_meas : Measurable fun p : α × γ ↦ f p.1 p.2) {B : ℝ}
    (hf_mem : ∀ a y, f a y ∈ Set.Icc 0 B) {m : α → ℝ} (hm_eq : ∀ a, ∫ y, f a y ∂ν = m a) :
    ∫ ω, (K : ℝ)⁻¹ * ∑ k : Fin K, f (X ω) (Z ω k) ∂Pr = ∫ ω, m (X ω) ∂Pr := by
  have := isProbMap hX
  have hprod : Integrable (fun p : α × γ ↦ f p.1 p.2) ((Pr.map X).prod ν) :=
    Integrable.of_mem_Icc 0 B hf_meas.aemeasurable (Filter.Eventually.of_forall fun _ ↦ hf_mem _ _)
  have hk_eq (k : Fin K) : ∫ ω, f (X ω) (Z ω k) ∂Pr = ∫ a, m a ∂(Pr.map X) := by
    have hpair : HasLaw (fun ω ↦ (X ω, Z ω k)) ((Pr.map X).prod ν) Pr :=
      (indepFun_iff_hasLaw_prodMk_prod ⟨hX, rfl⟩ ((measurePreserving_eval (fun _ : Fin K ↦ ν)
        k).hasLaw.comp hZ)).mp (hXZ.comp measurable_id (measurable_pi_apply k))
    rw [← integral_map hpair.aemeasurable hf_meas.aestronglyMeasurable, hpair.map_eq,
      integral_prod _ hprod]; exact integral_congr_ae (Filter.Eventually.of_forall hm_eq)
  have hint (k : Fin K) : Integrable (fun ω ↦ f (X ω) (Z ω k)) Pr := Integrable.of_mem_Icc 0 B
    (hf_meas.comp_aemeasurable (hX.prodMk ((measurable_pi_apply k).comp_aemeasurable
      hZ.aemeasurable))) (Filter.Eventually.of_forall fun _ ↦ hf_mem _ _)
  have hm_aesm : AEStronglyMeasurable m (Pr.map X) :=
    (funext fun a ↦ (hm_eq a).symm : m = fun a ↦ ∫ y, f a y ∂ν) ▸
      hprod.integral_prod_left.aestronglyMeasurable
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hint k]
  simp_rw [hk_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega)), integral_map hX hm_aesm]
private lemma prob_empiricalMean_abs_sub_ge_le {Ω α γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace γ] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {ν : Measure γ} [IsProbabilityMeasure ν] {K : ℕ} (hK : 1 ≤ K) {X : Ω → α}
    (hX : AEMeasurable X Pr) {Z : Ω → Fin K → γ}
    (hZ : HasLaw Z (Measure.pi fun _ : Fin K ↦ ν) Pr) (hXZ : IndepFun X Z Pr) {f : α → γ → ℝ}
    (hf_meas : Measurable fun p : α × γ ↦ f p.1 p.2) {B : ℝ} (hB : 0 ≤ B)
    (hf_mem : ∀ a y, f a y ∈ Set.Icc 0 B) {m : α → ℝ} (hm_meas : Measurable m)
    (hm_eq : ∀ a, ∫ y, f a y ∂ν = m a) {ε : ℝ} (hε : 0 ≤ ε) :
    Pr.real {ω | ε ≤ |((K : ℝ)⁻¹ * ∑ k : Fin K, f (X ω) (Z ω k)) - m (X ω)|} ≤
      2 * Real.exp (-2 * (K : ℝ) * ε ^ 2 / B ^ 2) := by
  have := isProbMap hX; let νK : Measure (Fin K → γ) := Measure.pi fun _ : Fin K ↦ ν
  have hpair := (indepFun_iff_hasLaw_prodMk_prod ⟨hX, rfl⟩ hZ).mp hXZ
  let E : Set (α × (Fin K → γ)) := {p | ε ≤ |((K : ℝ)⁻¹ * ∑ k : Fin K, f p.1 (p.2 k)) - m p.1|}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp
      ((Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦ hf_meas.comp
        (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))) _).sub
        (hm_meas.comp measurable_fst)))
  have h_ind_int : Integrable (E.indicator (1 : α × (Fin K → γ) → ℝ)) ((Pr.map X).prod νK) :=
    Integrable.of_bound (measurable_one.indicator hE_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by by_cases hp : p ∈ E <;> simp [hp])
  have h_slice (a : α) : ∫ z, (E.indicator 1) (a, z) ∂νK = νK.real (Prod.mk a ⁻¹' E) := by
    rw [← integral_indicator_one (hE_meas.preimage measurable_prodMk_left)]; rfl
  have hslice_le (a : α) :
      νK.real (Prod.mk a ⁻¹' E) ≤ 2 * Real.exp (-2 * (K : ℝ) * ε ^ 2 / B ^ 2) := by
    let W : Fin K → (Fin K → γ) → ℝ := fun k z ↦ f a (z k)
    have hW_mean (k : Fin K) : ∫ z, W k z ∂νK = m a := by
      have hev := (measurePreserving_eval (fun _ : Fin K ↦ ν) k).hasLaw
      exact (integral_map (μ := νK) hev.aemeasurable (f := fun y ↦ f a y)
        (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm.trans
        (by rw [hev.map_eq, hm_eq a])
    rw [show Prod.mk a ⁻¹' E =
        {z : Fin K → γ | ε ≤ |(K : ℝ)⁻¹ * ∑ k : Fin K, (W k z - ∫ z', W k z' ∂νK)|} from by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, W, hW_mean,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]; rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]]
    simpa [sub_zero] using hoeffding_empiricalMean_abs_ge_le
      ((iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp (fun _ y ↦ f a y)
        fun _ ↦ hf_meas.comp (measurable_const.prodMk measurable_id))
      (fun k ↦ ((hf_meas.comp (measurable_const.prodMk measurable_id)).comp
        (measurable_pi_apply k)).aemeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun z ↦ hf_mem a (z k)) hB hε
  rw [show {ω | ε ≤ |((K : ℝ)⁻¹ * ∑ k : Fin K, f (X ω) (Z ω k)) - m (X ω)|} =
      (fun ω ↦ (X ω, Z ω)) ⁻¹' E from rfl, Measure.real,
    ← Measure.map_apply_of_aemeasurable hpair.aemeasurable hE_meas, hpair.map_eq]
  change ((Pr.map X).prod νK).real E ≤ _
  rw [← integral_indicator_one hE_meas, integral_prod _ h_ind_int]; simp_rw [h_slice]
  exact (integral_mono (h_ind_int.integral_prod_left.congr (Filter.Eventually.of_forall h_slice))
    (integrable_const _) hslice_le).trans (by simp)
private lemma tendsto_prob_tail_of_le {Ω : ℕ → Type*} [∀ K, MeasurableSpace (Ω K)]
    {Pr : ∀ K, Measure (Ω K)} {S : ∀ K, Set (Ω K)} {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hzero : B = 0 → ∀ K ω, ω ∉ S K)
    (htail : 0 < B → ∀ K, (Pr K).real (S K) ≤ 2 * Real.exp (-2 * (K : ℝ) * ε ^ 2 / B ^ 2)) :
    Filter.Tendsto (fun K ↦ (Pr K).real (S K)) Filter.atTop (𝓝 0) := by
  rcases hB.eq_or_lt with rfl | hB_pos
  · simp [fun K ↦ Set.eq_empty_of_forall_notMem (hzero rfl K)]
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (htail hB_pos) ?_
    rw [show (fun K : ℕ ↦ 2 * Real.exp (-2 * (K : ℝ) * ε ^ 2 / B ^ 2)) =
        fun K : ℕ ↦ 2 * Real.exp (-((2 * ε ^ 2 / B ^ 2) * (K : ℝ))) from funext fun K ↦ by
          congr 2; ring]
    simpa using (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)))).const_mul 2
private lemma integral_ncjt_shift_phaseMeasure {M : ℕ} (b : Fin M → Bool) (t : Fin M → ℝ)
    {g : ℂ → ℝ} (hg : Measurable g) {B : ℝ} (hbd : ∀ z, ‖z‖ ≤ (M : ℝ) → |g z| ≤ B) :
    ∫ u : Fin M → ℝ, g (∑ l : Fin M, channelCoeff (b l) (t l + u l))
        ∂(Measure.pi fun _ : Fin M ↦ phaseMeasure) =
      ∫ v : Fin (activeCount b) → ℝ, g (∑ l : Fin (activeCount b), Complex.exp (Complex.I * v l))
        ∂(Measure.pi fun _ : Fin (activeCount b) ↦ phaseMeasure) := by
  let F : (Fin M → ℂ) → ℝ := fun z ↦ g (∑ l : Fin M, (if b l then (1 : ℂ) else 0) * z l)
  have hF : Measurable F :=
    hg.comp (Finset.measurable_sum _ fun l _ ↦ measurable_const.mul (measurable_pi_apply l))
  have hcexp (s : Fin M → ℝ) :
      Measurable fun (u : Fin M → ℝ) (l : Fin M) ↦ Complex.exp (Complex.I * (s l + u l)) :=
    measurable_pi_iff.mpr fun l ↦ Complex.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_const.add (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply l))))
  have hg0 : Measurable fun (u : Fin M → ℝ) (l : Fin M) ↦ Complex.exp (Complex.I * u l) := by
    simpa only [Complex.ofReal_zero, zero_add] using hcexp (fun _ ↦ 0)
  rw [show (fun u : Fin M → ℝ ↦ g (∑ l : Fin M, channelCoeff (b l) (t l + u l))) =
        fun u : Fin M → ℝ ↦ F (fun l ↦ Complex.exp (Complex.I * (t l + u l))) from by
        funext u; simp [F, channelCoeff_apply],
    ← integral_map (hcexp t).aemeasurable hF.aestronglyMeasurable, map_cexp_shift_pi t,
    integral_map hg0.aemeasurable hF.aestronglyMeasurable,
    show (fun u : Fin M → ℝ ↦ F (fun l ↦ Complex.exp (Complex.I * u l))) =
      fun u : Fin M → ℝ ↦ g (ncjtEffChannel b u)
      from by funext u; simp [F, ncjtEffChannel_apply, channelCoeff_apply]]
  let p : Fin M → Prop := fun l ↦ b l = true
  let G : ({l : Fin M // p l} → ℝ) × ({l : Fin M // ¬p l} → ℝ) → ℝ := fun q ↦
    g (∑ l : {l : Fin M // p l}, Complex.exp (Complex.I * q.1 l))
  have hcomp : (fun u : Fin M → ℝ ↦ g (ncjtEffChannel b u)) =
      fun u ↦ G (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M ↦ ℝ) p u) := by
    funext u; dsimp [G]; congr 1
    have hz : ∑ l : {l : Fin M // ¬p l}, channelCoeff (b l) (u l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [channelCoeff_apply, Bool.eq_false_iff.mpr l.2]
    rw [ncjtEffChannel_apply, ← Fintype.sum_subtype_add_sum_subtype p
      fun l ↦ channelCoeff (b l) (u l), hz, add_zero]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [show b l.1 = true from l.2]
  have hG_int : Integrable G ((Measure.pi fun _ : {l : Fin M // p l} ↦ phaseMeasure).prod
      (Measure.pi fun _ : {l : Fin M // ¬p l} ↦ phaseMeasure)) := Integrable.of_bound
    (hg.comp (measurable_sum_cexp_pi.comp measurable_fst)).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun q ↦ hbd _ ((norm_sum_cexp_le_card q.1).trans
      (by exact_mod_cast (by simpa using Fintype.card_subtype_le p :
        Fintype.card {l : Fin M // p l} ≤ M))))
  rw [hcomp,
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin M ↦ phaseMeasure) p).integral_comp',
    integral_prod G hG_int]
  simp_rw [show ∀ u₁, (∫ u₂ : {l : Fin M // ¬p l} → ℝ, G (u₁, u₂)
      ∂(Measure.pi fun _ : {l : Fin M // ¬p l} ↦ phaseMeasure)) = G (u₁, 0) from fun _ ↦ by
    dsimp [G]; rw [integral_const, probReal_univ, one_smul]]
  let equiv := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype, activeCount_apply, Finset.card_filter] :
    Fintype.card {l : Fin M // p l} = activeCount b)).symm
  let ψ := MeasurableEquiv.piCongrLeft (fun _ : {l : Fin M // p l} ↦ ℝ) equiv
  rw [← (measurePreserving_piCongrLeft (fun _ ↦ phaseMeasure) equiv).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_); dsimp only [G]; congr 1
  rw [← equiv.sum_comp fun l ↦ Complex.exp (Complex.I * ψ v l)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [ψ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-! ### Phase diversity grid channel and concentration (`prop:lln`) -/

/-- Effective small-scale fading coefficient at slot `k` under phase diversity `φ`. -/
noncomputable def phaseDivEffChannel {L K : ℕ} (b : Fin L → Bool) (t : Fin L → ℝ)
    (φ : Fin L → Fin K → ℝ) (k : Fin K) : ℂ := ∑ l : Fin L, channelCoeff (b l) (t l + φ l k)

/-- Definitional characterization of `phaseDivEffChannel`. -/
theorem phaseDivEffChannel_def {L K : ℕ} :
    (phaseDivEffChannel : (Fin L → Bool) → (Fin L → ℝ) → (Fin L → Fin K → ℝ) → Fin K → ℂ) =
      fun b t φ k ↦ ∑ l : Fin L, channelCoeff (b l) (t l + φ l k) := by rfl

/-- Evaluation formula for `phaseDivEffChannel`. -/
@[simp] theorem phaseDivEffChannel_apply {L K : ℕ} (b : Fin L → Bool) (t : Fin L → ℝ)
    (φ : Fin L → Fin K → ℝ) (k : Fin K) :
    phaseDivEffChannel b t φ k = ∑ l : Fin L, channelCoeff (b l) (t l + φ l k) := by rfl

/-- Deterministic norm bound `‖phaseDivEffChannel b t φ k‖ ≤ L`. -/
theorem norm_phaseDivEffChannel_le {L K : ℕ} (b : Fin L → Bool) (t : Fin L → ℝ)
    (φ : Fin L → Fin K → ℝ) (k : Fin K) : ‖phaseDivEffChannel b t φ k‖ ≤ (L : ℝ) :=
  norm_sum_channelCoeff_fin_le b (fun l ↦ t l + φ l k)

/-- Instantaneous averaged rate achieved by phase diversity across `K` frames. -/
noncomputable def phaseDivInstRate {L K : ℕ} (P : ℝ) (b : Fin L → Bool) (t : Fin L → ℝ)
    (φ : Fin L → Fin K → ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, Real.log (1 + ‖phaseDivEffChannel b t φ k‖ ^ 2 * P)

/-- Definitional characterization of `phaseDivInstRate`. -/
theorem phaseDivInstRate_def {L K : ℕ} (P : ℝ) :
    (phaseDivInstRate P : (Fin L → Bool) → (Fin L → ℝ) → (Fin L → Fin K → ℝ) → ℝ) = fun b t φ ↦
      (K : ℝ)⁻¹ * ∑ k : Fin K, Real.log (1 + ‖phaseDivEffChannel b t φ k‖ ^ 2 * P) := by rfl

/-- Evaluation formula for `phaseDivInstRate`. -/
@[simp] theorem phaseDivInstRate_apply {L K : ℕ} (P : ℝ) (b : Fin L → Bool) (t : Fin L → ℝ)
    (φ : Fin L → Fin K → ℝ) : phaseDivInstRate P b t φ =
    (K : ℝ)⁻¹ * ∑ k : Fin K, Real.log (1 + ‖phaseDivEffChannel b t φ k‖ ^ 2 * P) := by rfl

/-- Nonnegativity of `phaseDivInstRate` when `0 ≤ P`. -/
theorem phaseDivInstRate_nonneg {L K : ℕ} {P : ℝ} (hP : 0 ≤ P) (b : Fin L → Bool)
    (t : Fin L → ℝ) (φ : Fin L → Fin K → ℝ) : 0 ≤ phaseDivInstRate P b t φ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
    Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

/-- Deterministic upper bound `phaseDivInstRate P b t φ ≤ log (1 + L² P)` for `0 ≤ P`. -/
theorem phaseDivInstRate_le_bound {L K : ℕ} {P : ℝ} (hP : 0 ≤ P) (b : Fin L → Bool)
    (t : Fin L → ℝ) (φ : Fin L → Fin K → ℝ) :
    phaseDivInstRate P b t φ ≤ Real.log (1 + (L : ℝ) ^ 2 * P) := by
  rw [phaseDivInstRate_apply]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simpa using Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ show
        Real.log (1 + ‖phaseDivEffChannel b t φ k‖ ^ 2 * P) ≤ Real.log (1 + (L : ℝ) ^ 2 * P) from
        Real.log_le_log (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_phaseDivEffChannel_le b t φ k) 2) hP)))
      (inv_nonneg.mpr hK_pos.le)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hK_pos.ne']

/-- Conditional phase invariance: averaging a single frame over i.i.d. uniform phase shifts yields
`rBar (activeCount b) P` for every fixed `(b, t)`. -/
theorem integral_phaseDiv_slice_phaseMeasure {L : ℕ} (b : Fin L → Bool) (t : Fin L → ℝ)
    {P : ℝ} (hP : 0 ≤ P) :
    ∫ u : Fin L → ℝ, Real.log (1 + ‖∑ l : Fin L, channelCoeff (b l) (t l + u l)‖ ^ 2 * P)
        ∂(Measure.pi fun _ : Fin L ↦ phaseMeasure) = rBar (activeCount b) P := by
  refine (integral_ncjt_shift_phaseMeasure b t
    (Real.measurable_log.comp (measurable_const.add
      ((continuous_norm.measurable.pow_const 2).mul measurable_const)))
    (B := Real.log (1 + (L : ℝ) ^ 2 * P)) fun z hz ↦ ?_).trans (rBar_apply _ _).symm
  change |Real.log (1 + ‖z‖ ^ 2 * P)| ≤ Real.log (1 + (L : ℝ) ^ 2 * P)
  rw [abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
  exact Real.log_le_log (by positivity) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) hP))

private lemma measurable_phaseDiv_slice_fn {L : ℕ} (P : ℝ) :
    Measurable fun p : ((Fin L → Bool) × (Fin L → ℝ)) × (Fin L → ℝ) ↦
      Real.log (1 + ‖∑ l : Fin L, channelCoeff (p.1.1 l) (p.1.2 l + p.2 l)‖ ^ 2 * P) :=
  Real.measurable_log.comp (measurable_const.add ((continuous_norm.measurable.comp
    (Finset.measurable_sum _ fun l _ ↦ measurable_channelCoeff.comp
      (((measurable_pi_apply l).comp (measurable_fst.comp measurable_fst)).prodMk
        (((measurable_pi_apply l).comp (measurable_snd.comp measurable_fst)).add
          ((measurable_pi_apply l).comp measurable_snd))))).pow_const 2 |>.mul measurable_const))
private lemma phaseDiv_slice_mem_Icc {L : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (a : (Fin L → Bool) × (Fin L → ℝ)) (u : Fin L → ℝ) :
    Real.log (1 + ‖∑ l : Fin L, channelCoeff (a.1 l) (a.2 l + u l)‖ ^ 2 * P) ∈
      Set.Icc 0 (Real.log (1 + (L : ℝ) ^ 2 * P)) :=
  ⟨Real.log_nonneg (le_add_of_nonneg_right (by positivity)), Real.log_le_log (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_channelCoeff_fin_le a.1 _) 2) hP))⟩

/-- Quantitative Hoeffding concentration bound for `phaseDivInstRate` conditioned on `(β, θ)`. -/
theorem phaseDivInstRate_tail_le {L K : ℕ} {P : ℝ} (hP : 0 ≤ P) {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} {β : Fin L → Ω → Bool} {θ : Fin L → Ω → ℝ} {φ : Fin L → Fin K → Ω → ℝ}
    (hφ_ind : iIndepFun (fun p : Fin L × Fin K ↦ fun ω ↦ φ p.1 p.2 ω) Pr)
    (hφ_law : ∀ l k, HasLaw (φ l k) phaseMeasure Pr)
    (h_ind : IndepFun (fun ω ↦ (fun l ↦ β l ω, fun l ↦ θ l ω)) (fun ω l k ↦ φ l k ω) Pr)
    (hβθ_meas : AEMeasurable (fun ω ↦ (fun l ↦ β l ω, fun l ↦ θ l ω)) Pr) {ε : ℝ}
    (hε : 0 ≤ ε) :
    Pr.real {ω | ε ≤ |phaseDivInstRate P (fun l ↦ β l ω) (fun l ↦ θ l ω)
        (fun l k ↦ φ l k ω) - rBar (activeCount (fun l ↦ β l ω)) P|} ≤
      2 * Real.exp (-2 * (K : ℝ) * ε ^ 2 / (Real.log (1 + (L : ℝ) ^ 2 * P)) ^ 2) := by
  have : IsProbabilityMeasure Pr := hφ_ind.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simpa using measureReal_le_one.trans (by norm_num)
  · exact prob_empiricalMean_abs_sub_ge_le hK hβθ_meas (hasLaw_columns_of_iIndepFun hφ_ind hφ_law)
      (h_ind.comp measurable_id (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun l ↦
        (measurable_pi_apply k).comp (measurable_pi_apply l)))
      (measurable_phaseDiv_slice_fn P) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
      (phaseDiv_slice_mem_Icc hP) ((Measurable.of_discrete (f := fun b : Fin L → Bool ↦
        rBar (activeCount b) P)).comp measurable_fst)
      (fun a ↦ integral_phaseDiv_slice_phaseMeasure a.1 a.2 hP) hε

/-- Convergence in probability of the phase-diversity instantaneous rate to `rBar α P` as `K → ∞`
(`prop:lln`). -/
theorem phaseDivInstRate_tendstoInProbability {L : ℕ} {P : ℝ} (hP : 0 ≤ P) {Ω : ℕ → Type*}
    [∀ K, MeasurableSpace (Ω K)] {Pr : ∀ K, Measure (Ω K)} {β : ∀ K, Fin L → Ω K → Bool}
    {θ : ∀ K, Fin L → Ω K → ℝ} {φ : ∀ K, Fin L → Fin K → Ω K → ℝ}
    (hφ_ind : ∀ K, iIndepFun (fun p : Fin L × Fin K ↦ fun ω ↦ φ K p.1 p.2 ω) (Pr K))
    (hφ_law : ∀ K l k, HasLaw (φ K l k) phaseMeasure (Pr K))
    (h_ind : ∀ K, IndepFun (fun ω ↦ (fun l ↦ β K l ω, fun l ↦ θ K l ω))
      (fun ω l k ↦ φ K l k ω) (Pr K))
    (hβθ_meas : ∀ K, AEMeasurable (fun ω ↦ (fun l ↦ β K l ω, fun l ↦ θ K l ω)) (Pr K))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun K ↦ (Pr K).real {ω | ε ≤ |phaseDivInstRate P (fun l ↦ β K l ω)
        (fun l ↦ θ K l ω) (fun l k ↦ φ K l k ω) - rBar (activeCount (fun l ↦ β K l ω)) P|})
      Filter.atTop (𝓝 0) :=
  tendsto_prob_tail_of_le (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) hε
    (fun _ K ω hω ↦ by
      have hLP : L = 0 ∨ P = 0 := by
        by_contra h; push Not at h; exact absurd (Real.log_pos (lt_add_of_pos_right 1 (mul_pos
          (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.1)))
          (lt_of_le_of_ne hP (Ne.symm h.2))))) (by linarith)
      simp only [Set.mem_ofPred_eq] at hω; rcases hLP with rfl | rfl
      · have hc : activeCount (fun l ↦ β K l ω) = 0 := by simp [activeCount_apply]
        rw [hc, rBar_zero] at hω; simp [phaseDivInstRate_apply] at hω; linarith
      · simp [phaseDivInstRate_apply, rBar_apply] at hω; linarith)
    (fun _ K ↦ phaseDivInstRate_tail_le hP (hφ_ind K) (hφ_law K) (h_ind K) (hβθ_meas K) hε.le)

/-! ### Jensen penalty, phase diversity outage rate, ergodic invariance, and CDD -/

private lemma jensen_setup_rBar (i : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    let μ := Measure.pi fun _ : Fin i ↦ phaseMeasure
    let X : (Fin i → ℝ) → ℝ := fun t ↦ 1 + ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * P
    Integrable X μ ∧ Integrable (Real.log ∘ X) μ ∧ (∀ t, 1 ≤ X t) ∧
      ∫ t, X t ∂μ = 1 + (i : ℝ) * P := by
  let μ := Measure.pi fun _ : Fin i ↦ phaseMeasure
  let X : (Fin i → ℝ) → ℝ := fun t ↦ 1 + ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * P
  have hXm : Measurable X := measurable_const.add
    (((continuous_norm.measurable.comp measurable_sum_cexp_pi).pow_const 2).mul measurable_const)
  have hsq (t : Fin i → ℝ) : ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 ≤ (i : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_cexp_fin_le i t) 2
  have hmem (t) : X t ∈ Set.Icc (1 : ℝ) (1 + (i : ℝ) ^ 2 * P) :=
    ⟨le_add_of_nonneg_right (by positivity),
     add_le_add le_rfl (mul_le_mul_of_nonneg_right (hsq t) hP)⟩
  refine ⟨Integrable.of_mem_Icc 1 _ hXm.aemeasurable (Filter.Eventually.of_forall hmem),
    Integrable.of_mem_Icc 0 (Real.log (1 + (i : ℝ) ^ 2 * P)) (Real.measurable_log.comp
      hXm).aemeasurable (Filter.Eventually.of_forall fun t ↦ ⟨Real.log_nonneg (hmem t).1,
        Real.log_le_log (by linarith [(hmem t).1]) (hmem t).2⟩), fun t ↦ (hmem t).1, ?_⟩
  have hquad : ∫ t : Fin i → ℝ, ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 ∂μ = (i : ℝ) := by
    let b : Fin i → Bool := fun _ ↦ true; let A : Matrix (Fin i) (Fin i) ℂ := ncjtCovMatrix i 1
    have hq (t : Fin i → ℝ) : (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re =
        ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 := by
      have hlog : Real.log (1 + (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re) =
          Real.log (1 + ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2) := by
        simpa [instCapacityRate_apply, A, ncjtEffChannel_apply, b, channelCoeff_apply] using
          instCapacityRate_ncjtCovMatrix 1 b t
      have hnn : 0 ≤ (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re := by
        simpa using (posSemidef_ncjtCovMatrix i zero_le_one).re_dotProduct_nonneg (channelVec b t)
      linarith [Real.log_injOn_pos (show 0 < 1 + (star (channelVec b t) ⬝ᵥ
        (A *ᵥ channelVec b t)).re by linarith)
        (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)) hlog]
    simp_rw [← hq]; rw [integral_re_quadForm_channelVec b A]; simp [b, A]
  have hsq_int : Integrable (fun t : Fin i → ℝ ↦
      ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2) μ := Integrable.of_mem_Icc 0 ((i : ℝ) ^ 2)
    ((continuous_norm.measurable.comp measurable_sum_cexp_pi).pow_const 2).aemeasurable
    (Filter.Eventually.of_forall fun t ↦ ⟨sq_nonneg _, hsq t⟩)
  dsimp [X]; rw [integral_add (integrable_const 1) (hsq_int.mul_const P), integral_const,
    probReal_univ, one_smul, integral_mul_const, hquad]

/-- Jensen penalty upper bound `rBar i P ≤ log (1 + i P)` for `0 ≤ P`. -/
theorem rBar_le_log (i : ℕ) {P : ℝ} (hP : 0 ≤ P) : rBar i P ≤ Real.log (1 + (i : ℝ) * P) := by
  obtain ⟨hX_int, hlog_int, hX_ge, hX_mean⟩ := jensen_setup_rBar i hP; rw [rBar_apply]
  exact ((strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ici_subset_Ioi.mpr one_pos)
    (convex_Ici 1)).le_map_integral (Real.continuousOn_log.mono fun _ hx ↦
      ne_of_gt (lt_of_lt_of_le one_pos hx)) isClosed_Ici (Filter.Eventually.of_forall hX_ge)
    hX_int hlog_int).trans_eq (by rw [hX_mean])

/-- Equality `rBar 1 P = log (1 + P)` when one transmitter is active. -/
theorem rBar_one_eq (P : ℝ) : rBar 1 P = Real.log (1 + P) := rBar_one P

/-- Strict Jensen penalty `rBar i P < log (1 + i P)` whenever `2 ≤ i` and `0 < P`. -/
theorem rBar_lt_log {i : ℕ} (hi : 2 ≤ i) {P : ℝ} (hP : 0 < P) :
    rBar i P < Real.log (1 + (i : ℝ) * P) := by
  let μ := Measure.pi fun _ : Fin i ↦ phaseMeasure
  let X : (Fin i → ℝ) → ℝ := fun t ↦ 1 + ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * P
  obtain ⟨hX_int, hlog_int, hX_ge, hX_mean⟩ := jensen_setup_rBar i hP.le
  have hstrict := (strictConcaveOn_log_Ioi.subset (Set.Ici_subset_Ioi.mpr one_pos)
    (convex_Ici 1)).ae_eq_const_or_lt_map_average (Real.continuousOn_log.mono fun _ hx ↦
      ne_of_gt (lt_of_lt_of_le one_pos hx)) isClosed_Ici (Filter.Eventually.of_forall hX_ge)
    hX_int hlog_int
  simp only [average_eq_integral, hX_mean] at hstrict
  rcases hstrict with hae | hlt
  · exfalso
    have hI : 0 < phaseMeasure (Set.Ioc 0 (Real.pi / 6)) := by
      rw [phaseMeasure_def, TauCeti.Probability.uniformMeasure_apply, Set.inter_eq_left.mpr
        (Set.Ioc_subset_Ioc_right (by linarith [Real.pi_pos])), Real.volume_Ioc, sub_zero, sub_zero]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hU : 0 < μ (Set.univ.pi fun _ ↦ Set.Ioc 0 (Real.pi / 6)) := by
      dsimp [μ]; rw [Measure.pi_pi]
      exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hI.ne')
    refine hU.ne' (measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hae))
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioc] at ht
    have hre : (i : ℝ) * (Real.sqrt 3 / 2) ≤ (∑ l : Fin i, Complex.exp (Complex.I * t l)).re := by
      rw [show (i : ℝ) * (Real.sqrt 3 / 2) = ∑ _l : Fin i, Real.sqrt 3 / 2 by simp, Complex.re_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [show (Complex.exp (Complex.I * t l)).re = Real.cos (t l) from by
        simp [mul_comm Complex.I, Complex.exp_mul_I, Complex.cos_ofReal_re,
          Complex.sin_ofReal_re], ← Real.cos_pi_div_six]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (ht l).1.le
        (by linarith [(ht l).2, Real.pi_pos]) (ht l).2
    have hsq_ge := pow_le_pow_left₀ (by positivity) (hre.trans (Complex.re_le_norm _)) 2
    have hi_real : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hquad : (i : ℝ) < ((i : ℝ) * (Real.sqrt 3 / 2)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
    exact (show 1 + (i : ℝ) * P < X t from by
      dsimp [X]; linarith [mul_lt_mul_of_pos_right (lt_of_lt_of_le hquad hsq_ge) hP]).ne'
  · rw [rBar_apply]; exact hlt

/-- Asymptotic phase-diversity outage rate `sup_{r} r * Pr(rBar α P ≥ r)`. -/
noncomputable def rBarOut (L : ℕ) (p_B : unitInterval) (P : ℝ) : ℝ := outageRate
  (fun b : Fin L → Bool ↦ rBar (activeCount b) P) (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B))

/-- Definitional characterization of `rBarOut`. -/
theorem rBarOut_def : rBarOut = fun (L : ℕ) (p_B : unitInterval) (P : ℝ) ↦ outageRate
    (fun b : Fin L → Bool ↦ rBar (activeCount b) P)
    (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl

/-- Evaluation formula for `rBarOut`. -/
@[simp] theorem rBarOut_apply (L : ℕ) (p_B : unitInterval) (P : ℝ) : rBarOut L p_B P = outageRate
    (fun b : Fin L → Bool ↦ rBar (activeCount b) P)
    (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl

/-- Nonnegativity of `rBarOut`. -/
theorem rBarOut_nonneg (L : ℕ) (p_B : unitInterval) (P : ℝ) : 0 ≤ rBarOut L p_B P :=
  outageRate_nonneg _ _

/-- For `L = 0` transmitters, `rBarOut 0 p_B P = 0`. -/
theorem rBarOut_zero (p_B : unitInterval) (P : ℝ) : rBarOut 0 p_B P = 0 :=
  outageRate_comp_activeCount_zero (g := fun k : ℕ ↦ rBar k P)
    (rBar_zero P) (fun b ↦ Nat.le_zero.mp (activeCount_le b))

/-- Expression of `rBarOut` as the outage rate on any abstract probability space carrying
independent `Ber(false, true, p_B)` blockages. -/
theorem rBarOut_eq_outageRate {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {β : Fin L → Ω → Bool} (hβ_ind : iIndepFun β Pr)
    (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) (P : ℝ) :
    rBarOut L p_B P = outageRate (fun ω ↦ rBar (activeCount (fun l ↦ β l ω)) P) Pr := by
  have : IsProbabilityMeasure Pr := hβ_ind.isProbabilityMeasure
  have hPi := hβ_ind.hasLaw_pi hβ_law; rw [rBarOut_apply, outageRate_apply, outageRate_apply]
  refine congrArg iSup (funext fun r ↦ ?_); congr 1
  rw [show {ω | r ≤ rBar (activeCount (fun l ↦ β l ω)) P} =
      (fun ω l ↦ β l ω) ⁻¹' {b : Fin L → Bool | r ≤ rBar (activeCount b) P} from rfl,
    Measure.real, Measure.real, ← hPi.map_eq,
    Measure.map_apply_of_aemeasurable hPi.aemeasurable .of_discrete]

/-- Closed-form maximum formula `max_{i ∈ {1, ..., L}} Pr(α ≥ i) rBar i P` for `1 ≤ L`. -/
theorem rBarOut_eq_max {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {P : ℝ} {β : Fin L → Ω → Bool} (hL : 1 ≤ L) (hP : 0 ≤ P)
    (hβ_ind : iIndepFun β Pr) (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) :
    rBarOut L p_B P = (Finset.Icc 1 L).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
      (fun i ↦ Pr.real {ω | i ≤ activeCount (fun l ↦ β l ω)} * rBar i P) := by
  have : IsProbabilityMeasure Pr := hβ_ind.isProbabilityMeasure
  rw [rBarOut_eq_outageRate hβ_ind hβ_law P, outageRate_comp_activeCount hL (rBar_mono hP)
    (rBar_zero P) fun _ ↦ activeCount_le _]; congr 1; funext i; exact mul_comm _ _

/-- Asymptotic phase-diversity outage rate meets or exceeds transmitter selection
`(1 - p_B^L) log (1 + P)` when `1 ≤ L` and `0 ≤ P`. -/
theorem rBarOut_ge_txSelection {L : ℕ} {p_B : unitInterval} {P : ℝ} (hL : 1 ≤ L) (hP : 0 ≤ P) :
    (1 - (p_B : ℝ) ^ L) * Real.log (1 + P) ≤ rBarOut L p_B P := by
  rw [rBarOut_eq_max hL hP (pi_ber_iIndep L p_B) (pi_ber_hasLaw L p_B), ← rBar_one_eq P,
    ← prob_activeCount_pos (pi_ber_iIndep L p_B) (pi_ber_hasLaw L p_B)]
  exact Finset.le_sup' (fun i ↦ (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real
    {b : Fin L → Bool | i ≤ activeCount b} * rBar i P) (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)

/-- Asymptotic phase-diversity outage rate never exceeds `outageCapacity` for `0 ≤ P`. -/
theorem rBarOut_le_outageCapacity (L : ℕ) (p_B : unitInterval) {P : ℝ} (hP : 0 ≤ P) :
    rBarOut L p_B P ≤ outageCapacity L p_B P := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [rBarOut_zero, outageCapacity_zero]
  · rw [rBarOut_eq_max hL hP (pi_ber_iIndep L p_B) (pi_ber_hasLaw L p_B),
      outageCapacity_eq_max hL hP (pi_ber_iIndep L p_B) (pi_ber_hasLaw L p_B)]
    exact Finset.sup'_le _ _ fun i hi ↦
      (mul_le_mul_of_nonneg_left (rBar_le_log i hP) measureReal_nonneg).trans
        (Finset.le_sup' (fun j ↦ (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real
          {b : Fin L → Bool | j ≤ activeCount b} * Real.log (1 + (j : ℝ) * P)) hi)

/-- Asymptotic phase-diversity outage rate never exceeds the NCJT ergodic rate for `0 ≤ P`. -/
theorem rBarOut_le_ncjtErgodicRate (L : ℕ) (p_B : unitInterval) {P : ℝ} (hP : 0 ≤ P) :
    rBarOut L p_B P ≤ ncjtErgodicRate L p_B P := by
  rw [rBarOut_apply,
    ncjtErgodicRate_eq_integral_activeCount hP (pi_ber_iIndep L p_B) (pi_ber_hasLaw L p_B)]
  exact outageRate_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ rBar_nonneg hP) Integrable.of_finite

/-- Ergodic rate invariance: adding i.i.d. uniform phase diversity does not alter the NCJT
ergodic rate whenever `1 ≤ K` and `0 ≤ P`. -/
theorem phaseDiv_ergodicRate_eq_ncjt {L K : ℕ} {p_B : unitInterval} {P : ℝ} (hK : 1 ≤ K)
    (hP : 0 ≤ P) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {β : Fin L → Ω → Bool}
    {θ : Fin L → Ω → ℝ} {φ : Fin L → Fin K → Ω → ℝ} (hβ_ind : iIndepFun β Pr)
    (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) (hθ_meas : ∀ l, AEMeasurable (θ l) Pr)
    (hφ_ind : iIndepFun (fun p : Fin L × Fin K ↦ fun ω ↦ φ p.1 p.2 ω) Pr)
    (hφ_law : ∀ l k, HasLaw (φ l k) phaseMeasure Pr)
    (h_ind : IndepFun (fun ω ↦ (fun l ↦ β l ω, fun l ↦ θ l ω)) (fun ω l k ↦ φ l k ω) Pr) :
    ∫ ω, phaseDivInstRate P (fun l ↦ β l ω) (fun l ↦ θ l ω) (fun l k ↦ φ l k ω) ∂Pr =
      ncjtErgodicRate L p_B P := by
  have : IsProbabilityMeasure Pr := hβ_ind.isProbabilityMeasure
  simpa [phaseDivInstRate_apply, phaseDivEffChannel_apply] using
    (integral_empiricalMean_eq_conditional hK ((hβ_ind.hasLaw_pi hβ_law).aemeasurable.prodMk
      (aemeasurable_pi_iff.mpr hθ_meas)) (hasLaw_columns_of_iIndepFun hφ_ind hφ_law)
      (h_ind.comp measurable_id (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun l ↦
        (measurable_pi_apply k).comp (measurable_pi_apply l)))
      (measurable_phaseDiv_slice_fn P) (phaseDiv_slice_mem_Icc hP)
      (fun a ↦ integral_phaseDiv_slice_phaseMeasure a.1 a.2 hP)).trans
      (ncjtErgodicRate_eq_integral_activeCount hP hβ_ind hβ_law).symm

/-- Deterministic cyclic delay diversity (CDD) phase perturbation `2π k d_l / K`. -/
noncomputable def cddPhase {L K : ℕ} (d : Fin L → ℕ) (l : Fin L) (k : Fin K) : ℝ :=
  2 * Real.pi * (k : ℝ) * (d l : ℝ) / (K : ℝ)

/-- Definitional characterization of `cddPhase`. -/
theorem cddPhase_def {L K : ℕ} (d : Fin L → ℕ) : (cddPhase (K := K) d) =
    fun (l : Fin L) (k : Fin K) ↦ 2 * Real.pi * (k : ℝ) * (d l : ℝ) / (K : ℝ) := by rfl

/-- Evaluation formula for `cddPhase`. -/
@[simp] theorem cddPhase_apply {L K : ℕ} (d : Fin L → ℕ) (l : Fin L) (k : Fin K) :
    cddPhase d l k = 2 * Real.pi * (k : ℝ) * (d l : ℝ) / (K : ℝ) := by rfl

/-- Ergodic rate invariance for cyclic delay diversity (CDD): for any deterministic delays
`d : Fin L → ℕ`, the CDD scheme achieves the same ergodic rate `ncjtErgodicRate L p_B P`
whenever `1 ≤ K` and `0 ≤ P`. -/
theorem cdd_ergodicRate_eq_ncjt {L K : ℕ} {p_B : unitInterval} {P : ℝ} (d : Fin L → ℕ)
    (hK : 1 ≤ K) (hP : 0 ≤ P) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {β : Fin L → Ω → Bool} {θ : Fin L → Ω → ℝ} (hβ_ind : iIndepFun β Pr)
    (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) (hθ_ind : iIndepFun θ Pr)
    (hθ_law : ∀ l, HasLaw (θ l) phaseMeasure Pr)
    (hβθ_ind : IndepFun (fun ω l ↦ β l ω) (fun ω l ↦ θ l ω) Pr) :
    ∫ ω, phaseDivInstRate P (fun l ↦ β l ω) (fun l ↦ θ l ω) (cddPhase (K := K) d) ∂Pr =
      ncjtErgodicRate L p_B P := by
  have : IsProbabilityMeasure Pr := hβ_ind.isProbabilityMeasure
  let F : (Fin L → Bool) → (Fin L → ℝ) → ℝ := fun b t ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
    Real.log (1 + ‖∑ l : Fin L, channelCoeff (b l) (cddPhase (K := K) d l k + t l)‖ ^ 2 * P)
  have hF_eq (b t) : F b t = phaseDivInstRate P b t (cddPhase (K := K) d) := by
    simp only [F, phaseDivInstRate_apply, phaseDivEffChannel_apply]; congr 2; ext k
    exact congrArg (fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2 * P))
      (Finset.sum_congr rfl fun l _ ↦ by rw [add_comm])
  have hk_meas (k : Fin K) : Measurable fun p : (Fin L → Bool) × (Fin L → ℝ) ↦ Real.log
      (1 + ‖∑ l : Fin L, channelCoeff (p.1 l) (cddPhase (K := K) d l k + p.2 l)‖ ^ 2 * P) :=
    Real.measurable_log.comp (measurable_const.add ((continuous_norm.measurable.comp
      (Finset.measurable_sum _ fun l _ ↦ measurable_channelCoeff.comp
        (((measurable_pi_apply l).comp measurable_fst).prodMk (measurable_const.add
          ((measurable_pi_apply l).comp measurable_snd))))).pow_const 2 |>.mul measurable_const))
  have hF_int : Integrable (fun p : (Fin L → Bool) × (Fin L → ℝ) ↦ F p.1 p.2)
      (modelMeasure L p_B) := Integrable.of_mem_Icc 0 (Real.log (1 + (L : ℝ) ^ 2 * P))
    (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hk_meas k)).aemeasurable
    (Filter.Eventually.of_forall fun p ↦ ⟨(hF_eq p.1 p.2).symm ▸ phaseDivInstRate_nonneg hP _ _ _,
      (hF_eq p.1 p.2).symm ▸ phaseDivInstRate_le_bound hP _ _ _⟩)
  rw [show (fun ω ↦ phaseDivInstRate P (fun l ↦ β l ω) (fun l ↦ θ l ω) (cddPhase (K := K) d)) =
      fun ω ↦ F (fun l ↦ β l ω) (fun l ↦ θ l ω) from funext fun ω ↦ (hF_eq _ _).symm,
    integral_prod_blockage_phase hβ_ind hβ_law hθ_ind hθ_law hβθ_ind hF_int]
  simp_rw [show ∀ b : Fin L → Bool, ∫ t : Fin L → ℝ, F b t
      ∂(Measure.pi fun _ : Fin L ↦ phaseMeasure) = rBar (activeCount b) P from fun b ↦ by
    have hk_int (k : Fin K) : Integrable (fun t : Fin L → ℝ ↦ Real.log (1 +
        ‖∑ l : Fin L, channelCoeff (b l) (cddPhase (K := K) d l k + t l)‖ ^ 2 * P))
        (Measure.pi fun _ : Fin L ↦ phaseMeasure) := Integrable.of_mem_Icc 0
      (Real.log (1 + (L : ℝ) ^ 2 * P)) ((hk_meas k).comp measurable_prodMk_left).aemeasurable
      (Filter.Eventually.of_forall fun t ↦
        phaseDiv_slice_mem_Icc hP (b, fun l ↦ cddPhase (K := K) d l k) t)
    dsimp [F]; rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hk_int k]
    simp_rw [fun k ↦ integral_phaseDiv_slice_phaseMeasure b (fun l ↦ cddPhase (K := K) d l k) hP]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]]
  have hrhs := integral_prod_blockage_phase hβ_ind hβ_law hθ_ind hθ_law hβθ_ind
    (f := fun b (_ : Fin L → ℝ) ↦ rBar (activeCount b) P)
    (Integrable.of_mem_Icc 0 (rBar L P) ((Measurable.of_discrete (f := fun b : Fin L → Bool ↦
      rBar (activeCount b) P)).comp measurable_fst).aemeasurable
      (Filter.Eventually.of_forall fun p ↦ ⟨rBar_nonneg hP, rBar_mono hP (activeCount_le p.1)⟩))
  simp only [integral_const, probReal_univ, one_smul] at hrhs
  rw [← hrhs, ncjtErgodicRate_eq_integral_activeCount hP hβ_ind hβ_law]

/-! ### Space-time coding: Alamouti (`L = 2`) and two-transmitter selection -/

/-- Effective SISO rate `log (1 + α P)` achieved by Alamouti coding with `L = 2`. -/
noncomputable def alamoutiTwoEffRate (b : Fin 2 → Bool) (P : ℝ) : ℝ :=
  Real.log (1 + (activeCount b : ℝ) * P)

/-- Definitional characterization of `alamoutiTwoEffRate`. -/
theorem alamoutiTwoEffRate_def : alamoutiTwoEffRate = fun (b : Fin 2 → Bool) (P : ℝ) ↦
    Real.log (1 + (activeCount b : ℝ) * P) := by rfl

/-- Evaluation formula for `alamoutiTwoEffRate`. -/
@[simp] theorem alamoutiTwoEffRate_apply (b : Fin 2 → Bool) (P : ℝ) :
    alamoutiTwoEffRate b P = Real.log (1 + (activeCount b : ℝ) * P) := by rfl

/-- For `L = 2`, Alamouti space-time block coding achieves `ergodicCapacity 2 p_B P`. -/
theorem alamoutiTwo_ergodicRate_eq_capacity {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {β : Fin 2 → Ω → Bool} (hβ_ind : iIndepFun β Pr)
    (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) (P : ℝ) :
    ∫ ω, alamoutiTwoEffRate (fun l ↦ β l ω) P ∂Pr = ergodicCapacity 2 p_B P := by
  simp_rw [alamoutiTwoEffRate_apply]; exact (ergodicCapacity_eq_integral hβ_ind hβ_law P).symm

/-- For `L = 2`, Alamouti space-time block coding achieves `outageCapacity 2 p_B P`. -/
theorem alamoutiTwo_outageRate_eq_outageCapacity {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {β : Fin 2 → Ω → Bool} (hβ_ind : iIndepFun β Pr)
    (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) (P : ℝ) :
    outageRate (fun ω ↦ alamoutiTwoEffRate (fun l ↦ β l ω) P) Pr = outageCapacity 2 p_B P := by
  simp_rw [alamoutiTwoEffRate_apply]; exact (outageCapacity_eq_outageRate hβ_ind hβ_law P).symm

/-- Instantaneous rate `log (1 + min(2, α) P)` achieved by two-transmitter selection. -/
noncomputable def twoTxSelInstRate {L : ℕ} (b : Fin L → Bool) (P : ℝ) : ℝ :=
  Real.log (1 + (min 2 (activeCount b) : ℕ) * P)

/-- Definitional characterization of `twoTxSelInstRate`. -/
theorem twoTxSelInstRate_def {L : ℕ} : (twoTxSelInstRate (L := L)) =
    fun b P ↦ Real.log (1 + (min 2 (activeCount b) : ℕ) * P) := by rfl

/-- Evaluation formula for `twoTxSelInstRate`. -/
@[simp] theorem twoTxSelInstRate_apply {L : ℕ} (b : Fin L → Bool) (P : ℝ) :
    twoTxSelInstRate b P = Real.log (1 + (min 2 (activeCount b) : ℕ) * P) := by rfl

/-- Ergodic rate of two-transmitter selection with Alamouti space-time coding. -/
noncomputable def twoTxSelErgodicRate (L : ℕ) (p_B : unitInterval) (P : ℝ) : ℝ :=
  ∫ b : Fin L → Bool, twoTxSelInstRate b P ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B))

/-- Definitional characterization of `twoTxSelErgodicRate`. -/
theorem twoTxSelErgodicRate_def : twoTxSelErgodicRate = fun (L : ℕ) (p_B : unitInterval) (P : ℝ) ↦
    ∫ b : Fin L → Bool, twoTxSelInstRate b P
      ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl

/-- Evaluation formula for `twoTxSelErgodicRate`. -/
@[simp] theorem twoTxSelErgodicRate_apply (L : ℕ) (p_B : unitInterval) (P : ℝ) :
    twoTxSelErgodicRate L p_B P = ∫ b : Fin L → Bool, twoTxSelInstRate b P
      ∂(Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) := by rfl

/-- Representation of `twoTxSelErgodicRate` as an expectation on an abstract space. -/
theorem twoTxSelErgodicRate_eq_integral {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {β : Fin L → Ω → Bool} (hβ_ind : iIndepFun β Pr)
    (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) (P : ℝ) :
    twoTxSelErgodicRate L p_B P = ∫ ω, twoTxSelInstRate (fun l ↦ β l ω) P ∂Pr := by
  have : IsProbabilityMeasure Pr := hβ_ind.isProbabilityMeasure
  have hPi := hβ_ind.hasLaw_pi hβ_law; rw [twoTxSelErgodicRate_apply, ← hPi.map_eq,
    integral_map hPi.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- Closed-form ergodic rate `Pr(α ≥ 2) log (1 + 2 P) + Pr(α = 1) log (1 + P)` of
two-transmitter selection. -/
theorem twoTxSelErgodicRate_eq {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {p_B : unitInterval} {β : Fin L → Ω → Bool} (hβ_ind : iIndepFun β Pr)
    (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) (P : ℝ) :
    twoTxSelErgodicRate L p_B P =
      Pr.real {ω | 2 ≤ activeCount (fun l ↦ β l ω)} * Real.log (1 + 2 * P) +
        Pr.real {ω | activeCount (fun l ↦ β l ω) = 1} * Real.log (1 + P) := by
  have : IsProbabilityMeasure Pr := hβ_ind.isProbabilityMeasure
  have hBin := hasLaw_activeCount_binomial hβ_ind hβ_law
  let S2 : Set Ω := {ω | 2 ≤ activeCount (fun l ↦ β l ω)}
  let S1 : Set Ω := {ω | activeCount (fun l ↦ β l ω) = 1}
  have hS2 : NullMeasurableSet S2 Pr :=
    hBin.aemeasurable.nullMeasurableSet_preimage (s := {n : ℕ | 2 ≤ n}) .of_discrete
  have hS1 : NullMeasurableSet S1 Pr :=
    hBin.aemeasurable.nullMeasurableSet_preimage (s := {1}) .of_discrete
  have hfn : (fun ω ↦ twoTxSelInstRate (fun l ↦ β l ω) P) = fun ω ↦
      S2.indicator (fun _ ↦ Real.log (1 + 2 * P)) ω +
        S1.indicator (fun _ ↦ Real.log (1 + P)) ω := funext fun ω ↦ by
    rw [twoTxSelInstRate_apply]; set a := activeCount (fun l ↦ β l ω)
    rcases le_or_gt 2 a with ha2 | ha1
    · simp [Nat.min_eq_left ha2, show ω ∈ S2 from ha2, show ω ∉ S1 from by dsimp [S1]; omega]
    · rcases Nat.eq_zero_or_pos a with ha0 | _
      · simp [ha0, show ω ∉ S2 from by dsimp [S2]; omega, show ω ∉ S1 from by dsimp [S1]; omega]
      · simp [show a = 1 by omega, show ω ∉ S2 from by dsimp [S2]; omega,
          show ω ∈ S1 from by dsimp [S1]; omega]
  rw [twoTxSelErgodicRate_eq_integral hβ_ind hβ_law P, hfn,
    integral_add ((integrable_indicator_iff₀ hS2).mpr integrableOn_const)
      ((integrable_indicator_iff₀ hS1).mpr integrableOn_const),
    integral_indicator₀ hS2, integral_indicator₀ hS1, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul]

private lemma twoTxSel_prob_partition (L : ℕ) (p_B : unitInterval) :
    (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b | 2 ≤ activeCount b} +
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b | activeCount b = 1} =
      1 - (p_B : ℝ) ^ L := by
  have hdisj : Disjoint {b : Fin L → Bool | 2 ≤ activeCount b}
      {b : Fin L → Bool | activeCount b = 1} := Set.disjoint_iff.mpr fun _ hb ↦ by
    have h2 : 2 ≤ activeCount _ := hb.1; have h1 : activeCount _ = 1 := hb.2; omega
  have hunion : {b : Fin L → Bool | 2 ≤ activeCount b} ∪
      {b : Fin L → Bool | activeCount b = 1} = {b : Fin L → Bool | 1 ≤ activeCount b} := by
    ext b; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
  exact (measureReal_union hdisj .of_discrete).symm.trans <| by
    rw [hunion, prob_activeCount_pos (pi_ber_iIndep L p_B) (pi_ber_hasLaw L p_B)]

/-- Two-transmitter selection always achieves at least single-transmitter selection
`(1 - p_B^L) log (1 + P)` for all `L : ℕ` and `0 ≤ P`. -/
theorem txSelection_le_twoTxSel {L : ℕ} {p_B : unitInterval} {P : ℝ} (hP : 0 ≤ P) :
    (1 - (p_B : ℝ) ^ L) * Real.log (1 + P) ≤ twoTxSelErgodicRate L p_B P := by
  rw [twoTxSelErgodicRate_eq (pi_ber_iIndep L p_B) (pi_ber_hasLaw L p_B) P]
  have hlog : Real.log (1 + P) ≤ Real.log (1 + 2 * P) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [← twoTxSel_prob_partition L p_B, add_mul]
  linarith [mul_le_mul_of_nonneg_left hlog (measureReal_nonneg : 0 ≤
    (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b | 2 ≤ activeCount fun l ↦ b l})]

/-- Strict superiority `(1 - p_B^L) log (1 + P) < twoTxSelErgodicRate L p_B P` whenever
`2 ≤ L`, `0 < P`, and `p_B < 1`. -/
theorem txSelection_lt_twoTxSel {L : ℕ} {p_B : unitInterval} {P : ℝ} (hL : 2 ≤ L) (hP : 0 < P)
    (hpB : (p_B : ℝ) < 1) :
    (1 - (p_B : ℝ) ^ L) * Real.log (1 + P) < twoTxSelErgodicRate L p_B P := by
  rw [twoTxSelErgodicRate_eq (pi_ber_iIndep L p_B) (pi_ber_hasLaw L p_B) P]
  have hpos_ge2 : 0 < (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real
      {b | 2 ≤ activeCount fun l ↦ b l} := by
    have hsub : ({(fun _ : Fin L ↦ true)} : Set (Fin L → Bool)) ⊆
        {b | 2 ≤ activeCount fun l ↦ b l} :=
      fun b hb ↦ by rw [Set.mem_singleton_iff.mp hb]; simpa [activeCount_apply] using hL
    have hsing : (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real
        ({(fun _ : Fin L ↦ true)} : Set (Fin L → Bool)) = (1 - (p_B : ℝ)) ^ L := by
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]; simp
    have hmono : (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real
        ({(fun _ : Fin L ↦ true)} : Set (Fin L → Bool)) ≤
        (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real
          {b | 2 ≤ activeCount fun l ↦ b l} := measureReal_mono hsub
    rw [hsing] at hmono
    exact lt_of_lt_of_le (pow_pos (sub_pos.mpr hpB) L) hmono
  have hlog : Real.log (1 + P) < Real.log (1 + 2 * P) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hpos_ge2' : 0 < (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real
      {b | 2 ≤ activeCount b} := hpos_ge2
  rw [← twoTxSel_prob_partition L p_B, add_mul]
  linarith [mul_lt_mul_of_pos_left hlog hpos_ge2']

/-- Two-transmitter selection never exceeds `ergodicCapacity L p_B P` for `0 ≤ P`. -/
theorem twoTxSelErgodicRate_le_ergodicCapacity (L : ℕ) (p_B : unitInterval) {P : ℝ} (hP : 0 ≤ P) :
    twoTxSelErgodicRate L p_B P ≤ ergodicCapacity L p_B P := by
  rw [twoTxSelErgodicRate_apply, ergodicCapacity_apply]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun b ↦ ?_
  rw [twoTxSelInstRate_apply]
  exact Real.log_le_log (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.min_le_right 2 (activeCount b)) hP))

/-! ### Non-coherent joint Alamouti (NCJA) with phase diversity -/

/-- Instantaneous rate of NCJA with phase diversity across two clusters of `M` transmitters. -/
noncomputable def ncjaInstRate {M K : ℕ} (P : ℝ) (b₁ b₂ : Fin M → Bool) (t₁ t₂ : Fin M → ℝ)
    (φ₁ φ₂ : Fin M → Fin K → ℝ) : ℝ := (K : ℝ)⁻¹ * ∑ k : Fin K, Real.log (1 +
  (‖phaseDivEffChannel b₁ t₁ φ₁ k‖ ^ 2 + ‖phaseDivEffChannel b₂ t₂ φ₂ k‖ ^ 2) * P)

/-- Definitional characterization of `ncjaInstRate`. -/
theorem ncjaInstRate_def {M K : ℕ} (P : ℝ) : (ncjaInstRate (M := M) (K := K) P) =
    fun b₁ b₂ t₁ t₂ φ₁ φ₂ ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Real.log (1 +
      (‖phaseDivEffChannel b₁ t₁ φ₁ k‖ ^ 2 + ‖phaseDivEffChannel b₂ t₂ φ₂ k‖ ^ 2) * P) := by rfl

/-- Evaluation formula for `ncjaInstRate`. -/
@[simp] theorem ncjaInstRate_apply {M K : ℕ} (P : ℝ) (b₁ b₂ : Fin M → Bool) (t₁ t₂ : Fin M → ℝ)
    (φ₁ φ₂ : Fin M → Fin K → ℝ) : ncjaInstRate P b₁ b₂ t₁ t₂ φ₁ φ₂ = (K : ℝ)⁻¹ * ∑ k : Fin K,
    Real.log (1 + (‖phaseDivEffChannel b₁ t₁ φ₁ k‖ ^ 2 +
      ‖phaseDivEffChannel b₂ t₂ φ₂ k‖ ^ 2) * P) := by rfl

/-- Effective NCJA rate without phase diversity for two clusters of `M` transmitters. -/
noncomputable def ncjaEffRateWithoutPhaseDiv {M : ℕ} (P : ℝ) (b₁ b₂ : Fin M → Bool)
    (t₁ t₂ : Fin M → ℝ) : ℝ :=
  Real.log (1 + (‖ncjtEffChannel b₁ t₁‖ ^ 2 + ‖ncjtEffChannel b₂ t₂‖ ^ 2) * P)

/-- Definitional characterization of `ncjaEffRateWithoutPhaseDiv`. -/
theorem ncjaEffRateWithoutPhaseDiv_def {M : ℕ} (P : ℝ) :
    (ncjaEffRateWithoutPhaseDiv (M := M) P) = fun b₁ b₂ t₁ t₂ ↦
      Real.log (1 + (‖ncjtEffChannel b₁ t₁‖ ^ 2 + ‖ncjtEffChannel b₂ t₂‖ ^ 2) * P) := by rfl

/-- Evaluation formula for `ncjaEffRateWithoutPhaseDiv`. -/
@[simp] theorem ncjaEffRateWithoutPhaseDiv_apply {M : ℕ} (P : ℝ) (b₁ b₂ : Fin M → Bool)
    (t₁ t₂ : Fin M → ℝ) : ncjaEffRateWithoutPhaseDiv P b₁ b₂ t₁ t₂ =
    Real.log (1 + (‖ncjtEffChannel b₁ t₁‖ ^ 2 + ‖ncjtEffChannel b₂ t₂‖ ^ 2) * P) := by rfl

/-- Phase-averaged NCJA limit `ncjaBar i₁ i₂ P` conditioned on `(i₁, i₂)` active transmitters. -/
noncomputable def ncjaBar (i₁ i₂ : ℕ) (P : ℝ) : ℝ := ∫ p : (Fin i₁ → ℝ) × (Fin i₂ → ℝ),
  Real.log (1 + (‖∑ l : Fin i₁, Complex.exp (Complex.I * p.1 l)‖ ^ 2 +
    ‖∑ l : Fin i₂, Complex.exp (Complex.I * p.2 l)‖ ^ 2) * P)
    ∂((Measure.pi fun _ : Fin i₁ ↦ phaseMeasure).prod (Measure.pi fun _ : Fin i₂ ↦ phaseMeasure))

/-- Definitional characterization of `ncjaBar`. -/
theorem ncjaBar_def : ncjaBar = fun (i₁ i₂ : ℕ) (P : ℝ) ↦ ∫ p : (Fin i₁ → ℝ) × (Fin i₂ → ℝ),
    Real.log (1 + (‖∑ l : Fin i₁, Complex.exp (Complex.I * p.1 l)‖ ^ 2 +
      ‖∑ l : Fin i₂, Complex.exp (Complex.I * p.2 l)‖ ^ 2) * P)
      ∂((Measure.pi fun _ : Fin i₁ ↦ phaseMeasure).prod
        (Measure.pi fun _ : Fin i₂ ↦ phaseMeasure)) := by rfl

/-- Evaluation formula for `ncjaBar`. -/
@[simp] theorem ncjaBar_apply (i₁ i₂ : ℕ) (P : ℝ) : ncjaBar i₁ i₂ P =
    ∫ p : (Fin i₁ → ℝ) × (Fin i₂ → ℝ), Real.log (1 +
      (‖∑ l : Fin i₁, Complex.exp (Complex.I * p.1 l)‖ ^ 2 +
        ‖∑ l : Fin i₂, Complex.exp (Complex.I * p.2 l)‖ ^ 2) * P)
      ∂((Measure.pi fun _ : Fin i₁ ↦ phaseMeasure).prod
        (Measure.pi fun _ : Fin i₂ ↦ phaseMeasure)) := by rfl

/-- Nonnegativity of `ncjaBar` for `0 ≤ P`. -/
theorem ncjaBar_nonneg {i₁ i₂ : ℕ} {P : ℝ} (hP : 0 ≤ P) : 0 ≤ ncjaBar i₁ i₂ P :=
  (ncjaBar_apply i₁ i₂ P).symm ▸ integral_nonneg fun _ ↦
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))

private lemma measurable_sum_shift_channelCoeff {M : ℕ} (b : Fin M → Bool) (t : Fin M → ℝ) :
    Measurable fun u : Fin M → ℝ ↦ ∑ l : Fin M, channelCoeff (b l) (t l + u l) :=
  Finset.measurable_sum _ fun l _ ↦ measurable_channelCoeff.comp
    (measurable_const.prodMk (measurable_const.add (measurable_pi_apply l)))
private lemma integral_ncjt_shift_add_norm {M : ℕ} (b : Fin M → Bool) (t : Fin M → ℝ)
    {P c : ℝ} (hc : 0 ≤ c) (hc_le : c ≤ (M : ℝ) ^ 2) (hP : 0 ≤ P) :
    ∫ u : Fin M → ℝ, Real.log (1 + (c + ‖∑ l, channelCoeff (b l) (t l + u l)‖ ^ 2) * P)
        ∂(Measure.pi fun _ : Fin M ↦ phaseMeasure) = ∫ v : Fin (activeCount b) → ℝ,
      Real.log (1 + (c + ‖∑ l : Fin (activeCount b), Complex.exp (Complex.I * v l)‖ ^ 2) * P)
        ∂(Measure.pi fun _ : Fin (activeCount b) ↦ phaseMeasure) :=
  integral_ncjt_shift_phaseMeasure b t (Real.measurable_log.comp (measurable_const.add
    ((measurable_const.add (continuous_norm.measurable.pow_const 2)).mul measurable_const)))
    (B := Real.log (1 + 2 * (M : ℝ) ^ 2 * P)) fun z hz ↦ by
      change |Real.log (1 + (_ + ‖z‖ ^ 2) * P)| ≤ Real.log (1 + 2 * (M : ℝ) ^ 2 * P)
      rw [abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
      have : ‖z‖ ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr
      exact Real.log_le_log (by positivity) (by nlinarith)
private lemma integral_ncjt_shift_norm_add {M : ℕ} (b : Fin M → Bool) (t : Fin M → ℝ)
    {P c : ℝ} (hc : 0 ≤ c) (hc_le : c ≤ (M : ℝ) ^ 2) (hP : 0 ≤ P) :
    ∫ u : Fin M → ℝ, Real.log (1 + (‖∑ l, channelCoeff (b l) (t l + u l)‖ ^ 2 + c) * P)
        ∂(Measure.pi fun _ : Fin M ↦ phaseMeasure) = ∫ v : Fin (activeCount b) → ℝ,
      Real.log (1 + (‖∑ l : Fin (activeCount b), Complex.exp (Complex.I * v l)‖ ^ 2 + c) * P)
        ∂(Measure.pi fun _ : Fin (activeCount b) ↦ phaseMeasure) := by
  simp_rw [add_comm _ c]; exact integral_ncjt_shift_add_norm b t hc hc_le hP

/-- Conditional phase invariance for NCJA: integrating over i.i.d. uniform phase shifts reduces
the two-cluster effective rate to `ncjaBar (activeCount b₁) (activeCount b₂) P`. -/
theorem integral_ncjaEffRate_phaseMeasure {M : ℕ} (b₁ b₂ : Fin M → Bool) (t₁ t₂ : Fin M → ℝ)
    {P : ℝ} (hP : 0 ≤ P) :
    ∫ p : (Fin M → ℝ) × (Fin M → ℝ),
        ncjaEffRateWithoutPhaseDiv P b₁ b₂ (fun l ↦ t₁ l + p.1 l) (fun l ↦ t₂ l + p.2 l)
        ∂((Measure.pi fun _ : Fin M ↦ phaseMeasure).prod
          (Measure.pi fun _ : Fin M ↦ phaseMeasure)) =
      ncjaBar (activeCount b₁) (activeCount b₂) P := by
  let μM := Measure.pi fun _ : Fin M ↦ phaseMeasure
  have hmid := integrable_log_add_norm_sq (μ := μM)
    (ν := Measure.pi fun _ : Fin (activeCount b₂) ↦ phaseMeasure) (M := (M : ℝ))
    (measurable_sum_shift_channelCoeff b₁ t₁) measurable_sum_cexp_pi hP
    (fun _ ↦ norm_sum_channelCoeff_fin_le b₁ _)
    (fun y ↦ (norm_sum_cexp_fin_le _ y).trans (by exact_mod_cast activeCount_le b₂))
  simp_rw [ncjaEffRateWithoutPhaseDiv_apply, ncjtEffChannel_apply]
  rw [integral_prod _ (integrable_log_add_norm_sq (μ := μM) (ν := μM) (M := (M : ℝ))
    (measurable_sum_shift_channelCoeff b₁ t₁) (measurable_sum_shift_channelCoeff b₂ t₂) hP
    (fun _ ↦ norm_sum_channelCoeff_fin_le b₁ _) (fun _ ↦ norm_sum_channelCoeff_fin_le b₂ _))]
  dsimp only
  rw [integral_congr_ae (Filter.Eventually.of_forall fun u₁ ↦ integral_ncjt_shift_add_norm b₂ t₂
      (sq_nonneg _) (by have := norm_sum_channelCoeff_fin_le b₁ (fun l ↦ t₁ l + u₁ l); gcongr) hP),
    ← integral_prod _ hmid, integral_prod_symm _ hmid]
  dsimp only
  rw [integral_congr_ae (Filter.Eventually.of_forall fun v₂ ↦ integral_ncjt_shift_norm_add b₁ t₁
      (sq_nonneg _) (by
        have := norm_sum_cexp_fin_le _ v₂; have : ((activeCount b₂ : ℕ) : ℝ) ≤ M := by
          exact_mod_cast activeCount_le b₂
        nlinarith [norm_nonneg (∑ l : Fin (activeCount b₂), Complex.exp (Complex.I * v₂ l))]) hP),
    ← integral_prod_symm _ (integrable_log_add_norm_sq
      (μ := Measure.pi fun _ : Fin (activeCount b₁) ↦ phaseMeasure)
      (ν := Measure.pi fun _ : Fin (activeCount b₂) ↦ phaseMeasure) (M := (M : ℝ))
      measurable_sum_cexp_pi measurable_sum_cexp_pi hP
      (fun x ↦ (norm_sum_cexp_fin_le _ x).trans (by exact_mod_cast activeCount_le b₁))
      (fun y ↦ (norm_sum_cexp_fin_le _ y).trans (by exact_mod_cast activeCount_le b₂)))]
  rfl

private lemma measurable_ncja_slice_fn {M : ℕ} (P : ℝ) :
    Measurable fun p : (((Fin M → Bool) × (Fin M → Bool)) × ((Fin M → ℝ) × (Fin M → ℝ))) ×
        ((Fin M → ℝ) × (Fin M → ℝ)) ↦
      Real.log (1 + (‖∑ l : Fin M, channelCoeff (p.1.1.1 l) (p.1.2.1 l + p.2.1 l)‖ ^ 2 +
        ‖∑ l : Fin M, channelCoeff (p.1.1.2 l) (p.1.2.2 l + p.2.2 l)‖ ^ 2) * P) :=
  Real.measurable_log.comp (measurable_const.add (Measurable.mul
    (((continuous_norm.measurable.comp (Finset.measurable_sum _ fun l _ ↦
      measurable_channelCoeff.comp (((measurable_pi_apply l).comp (measurable_fst.comp
        (measurable_fst.comp measurable_fst))).prodMk (((measurable_pi_apply l).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).add
        ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)))))).pow_const 2).add
      ((continuous_norm.measurable.comp (Finset.measurable_sum _ fun l _ ↦
      measurable_channelCoeff.comp (((measurable_pi_apply l).comp (measurable_snd.comp
        (measurable_fst.comp measurable_fst))).prodMk (((measurable_pi_apply l).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst))).add
        ((measurable_pi_apply l).comp
          (measurable_snd.comp measurable_snd)))))).pow_const 2)) measurable_const))
private lemma hasLaw_ncja_columns {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {M K : ℕ}
    {φ₁ φ₂ : Fin M → Fin K → Ω → ℝ}
    (hφ_ind : iIndepFun (fun p : (Fin M ⊕ Fin M) × Fin K ↦ fun ω ↦ Sum.elim φ₁ φ₂ p.1 p.2 ω) Pr)
    (hφ₁ : ∀ l k, HasLaw (φ₁ l k) phaseMeasure Pr)
    (hφ₂ : ∀ l k, HasLaw (φ₂ l k) phaseMeasure Pr) :
    HasLaw (fun ω (k : Fin K) ↦ (fun l ↦ φ₁ l k ω, fun l ↦ φ₂ l k ω))
      (Measure.pi fun _ : Fin K ↦ (Measure.pi fun _ : Fin M ↦ phaseMeasure).prod
        (Measure.pi fun _ : Fin M ↦ phaseMeasure)) Pr :=
  (measurePreserving_pi _ _ fun _ ↦
    measurePreserving_sumPiEquivProdPi (fun _ : Fin M ⊕ Fin M ↦ phaseMeasure)).hasLaw.comp
    (hasLaw_columns_of_iIndepFun hφ_ind fun s k ↦ by
      cases s with | inl l => exact hφ₁ l k | inr l => exact hφ₂ l k)
private lemma ncja_slice_mem_Icc {M : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (a : ((Fin M → Bool) × (Fin M → Bool)) × ((Fin M → ℝ) × (Fin M → ℝ)))
    (u : (Fin M → ℝ) × (Fin M → ℝ)) :
    Real.log (1 + (‖∑ l : Fin M, channelCoeff (a.1.1 l) (a.2.1 l + u.1 l)‖ ^ 2 +
        ‖∑ l : Fin M, channelCoeff (a.1.2 l) (a.2.2 l + u.2 l)‖ ^ 2) * P) ∈
      Set.Icc 0 (Real.log (1 + 2 * (M : ℝ) ^ 2 * P)) := by
  refine ⟨Real.log_nonneg (le_add_of_nonneg_right (by positivity)), ?_⟩
  have h1 : ‖∑ l : Fin M, channelCoeff (a.1.1 l) (a.2.1 l + u.1 l)‖ ^ 2 ≤ (M : ℝ) ^ 2 := by
    have := norm_sum_channelCoeff_fin_le a.1.1 (fun l ↦ a.2.1 l + u.1 l); gcongr
  have h2 : ‖∑ l : Fin M, channelCoeff (a.1.2 l) (a.2.2 l + u.2 l)‖ ^ 2 ≤ (M : ℝ) ^ 2 := by
    have := norm_sum_channelCoeff_fin_le a.1.2 (fun l ↦ a.2.2 l + u.2 l); gcongr
  exact Real.log_le_log (by positivity) (by nlinarith)
private lemma measurable_ncja_swap {M K : ℕ} :
    Measurable (fun (p : (Fin M → Fin K → ℝ) × (Fin M → Fin K → ℝ)) k ↦
      (fun l ↦ p.1 l k, fun l ↦ p.2 l k)) :=
  measurable_pi_iff.mpr fun k ↦ (measurable_pi_iff.mpr fun l ↦
    ((measurable_pi_apply k).comp (measurable_pi_apply l)).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun l ↦
      ((measurable_pi_apply k).comp (measurable_pi_apply l)).comp measurable_snd)
private lemma ncja_cond_eq {M : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (a : ((Fin M → Bool) × (Fin M → Bool)) × ((Fin M → ℝ) × (Fin M → ℝ))) :
    ∫ u : (Fin M → ℝ) × (Fin M → ℝ), Real.log (1 + (‖∑ l : Fin M,
        channelCoeff (a.1.1 l) (a.2.1 l + u.1 l)‖ ^ 2 + ‖∑ l : Fin M,
        channelCoeff (a.1.2 l) (a.2.2 l + u.2 l)‖ ^ 2) * P)
      ∂((Measure.pi fun _ : Fin M ↦ phaseMeasure).prod
        (Measure.pi fun _ : Fin M ↦ phaseMeasure)) =
      ncjaBar (activeCount a.1.1) (activeCount a.1.2) P := by
  simpa [ncjaEffRateWithoutPhaseDiv_apply, ncjtEffChannel_apply] using
    integral_ncjaEffRate_phaseMeasure a.1.1 a.1.2 a.2.1 a.2.2 hP

/-- Ergodic rate invariance for NCJA with phase diversity: when `1 ≤ K` and `0 ≤ P`, the
expected NCJA rate with phase diversity equals the expected NCJA rate without phase diversity. -/
theorem ncja_ergodicRate_eq {M K : ℕ} {P : ℝ} (hK : 1 ≤ K) (hP : 0 ≤ P) {Ω : Type*}
    [MeasurableSpace Ω] {Pr : Measure Ω} {β₁ β₂ : Fin M → Ω → Bool} {θ₁ θ₂ : Fin M → Ω → ℝ}
    {φ₁ φ₂ : Fin M → Fin K → Ω → ℝ} (hβ₁ : ∀ l, AEMeasurable (β₁ l) Pr)
    (hβ₂ : ∀ l, AEMeasurable (β₂ l) Pr) (hθ_ind : iIndepFun (Sum.elim θ₁ θ₂) Pr)
    (hθ₁ : ∀ l, HasLaw (θ₁ l) phaseMeasure Pr) (hθ₂ : ∀ l, HasLaw (θ₂ l) phaseMeasure Pr)
    (hβθ : IndepFun (fun ω ↦ (fun l ↦ β₁ l ω, fun l ↦ β₂ l ω))
      (fun ω ↦ (fun l ↦ θ₁ l ω, fun l ↦ θ₂ l ω)) Pr)
    (hφ_ind : iIndepFun (fun p : (Fin M ⊕ Fin M) × Fin K ↦ fun ω ↦ Sum.elim φ₁ φ₂ p.1 p.2 ω) Pr)
    (hφ₁ : ∀ l k, HasLaw (φ₁ l k) phaseMeasure Pr) (hφ₂ : ∀ l k, HasLaw (φ₂ l k) phaseMeasure Pr)
    (h_ind : IndepFun
      (fun ω ↦ ((fun l ↦ β₁ l ω, fun l ↦ β₂ l ω), (fun l ↦ θ₁ l ω, fun l ↦ θ₂ l ω)))
      (fun ω ↦ (fun l k ↦ φ₁ l k ω, fun l k ↦ φ₂ l k ω)) Pr) :
    ∫ ω, ncjaInstRate P (fun l ↦ β₁ l ω) (fun l ↦ β₂ l ω) (fun l ↦ θ₁ l ω) (fun l ↦ θ₂ l ω)
        (fun l k ↦ φ₁ l k ω) (fun l k ↦ φ₂ l k ω) ∂Pr =
      ∫ ω, ncjaEffRateWithoutPhaseDiv P (fun l ↦ β₁ l ω) (fun l ↦ β₂ l ω)
        (fun l ↦ θ₁ l ω) (fun l ↦ θ₂ l ω) ∂Pr := by
  have : IsProbabilityMeasure Pr := hθ_ind.isProbabilityMeasure
  let μM := Measure.pi fun _ : Fin M ↦ phaseMeasure
  let X₁ : Ω → (Fin M → Bool) × (Fin M → Bool) := fun ω ↦ (fun l ↦ β₁ l ω, fun l ↦ β₂ l ω)
  let X₂ : Ω → (Fin M → ℝ) × (Fin M → ℝ) := fun ω ↦ (fun l ↦ θ₁ l ω, fun l ↦ θ₂ l ω)
  have hX₁ : AEMeasurable X₁ Pr :=
    (aemeasurable_pi_iff.mpr hβ₁).prodMk (aemeasurable_pi_iff.mpr hβ₂)
  have hX₂ : HasLaw X₂ (μM.prod μM) Pr :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin M ⊕ Fin M ↦ phaseMeasure)).hasLaw.comp
      (hθ_ind.hasLaw_pi (μ := fun _ : Fin M ⊕ Fin M ↦ phaseMeasure) fun s ↦ by
        cases s with | inl l => exact hθ₁ l | inr l => exact hθ₂ l)
  have hlhs : ∫ ω, ncjaInstRate P (fun l ↦ β₁ l ω) (fun l ↦ β₂ l ω) (fun l ↦ θ₁ l ω)
      (fun l ↦ θ₂ l ω) (fun l k ↦ φ₁ l k ω) (fun l k ↦ φ₂ l k ω) ∂Pr =
      ∫ ω, ncjaBar (activeCount (X₁ ω).1) (activeCount (X₁ ω).2) P ∂Pr := by
    simpa [ncjaInstRate_apply, phaseDivEffChannel_apply, X₁, X₂] using
      integral_empiricalMean_eq_conditional hK (hX₁.prodMk hX₂.aemeasurable)
        (hasLaw_ncja_columns hφ_ind hφ₁ hφ₂) (h_ind.comp measurable_id measurable_ncja_swap)
        (measurable_ncja_slice_fn P) (ncja_slice_mem_Icc hP) (ncja_cond_eq hP)
  have hrhs : ∫ ω, ncjaEffRateWithoutPhaseDiv P (fun l ↦ β₁ l ω) (fun l ↦ β₂ l ω)
      (fun l ↦ θ₁ l ω) (fun l ↦ θ₂ l ω) ∂Pr =
      ∫ ω, ncjaBar (activeCount (X₁ ω).1) (activeCount (X₁ ω).2) P ∂Pr := by
    have := isProbMap hX₁
    have hpair := (indepFun_iff_hasLaw_prodMk_prod ⟨hX₁, rfl⟩ hX₂).mp hβθ
    let g : ((Fin M → Bool) × (Fin M → Bool)) × ((Fin M → ℝ) × (Fin M → ℝ)) → ℝ := fun q ↦
      Real.log (1 + (‖∑ l : Fin M, channelCoeff (q.1.1 l) (q.2.1 l)‖ ^ 2 +
        ‖∑ l : Fin M, channelCoeff (q.1.2 l) (q.2.2 l)‖ ^ 2) * P)
    have hg_meas : Measurable g := Real.measurable_log.comp (measurable_const.add (Measurable.mul
      (((continuous_norm.measurable.comp (Finset.measurable_sum _ fun l _ ↦
        measurable_channelCoeff.comp (((measurable_pi_apply l).comp (measurable_fst.comp
          measurable_fst)).prodMk ((measurable_pi_apply l).comp
            (measurable_fst.comp measurable_snd))))).pow_const 2).add
        ((continuous_norm.measurable.comp (Finset.measurable_sum _ fun l _ ↦
        measurable_channelCoeff.comp (((measurable_pi_apply l).comp (measurable_snd.comp
          measurable_fst)).prodMk ((measurable_pi_apply l).comp
            (measurable_snd.comp measurable_snd))))).pow_const 2)) measurable_const))
    have hg_int : Integrable g ((Pr.map X₁).prod (μM.prod μM)) := Integrable.of_mem_Icc 0
      (Real.log (1 + 2 * (M : ℝ) ^ 2 * P)) hg_meas.aemeasurable
      (Filter.Eventually.of_forall fun q ↦ by
        have h := ncja_slice_mem_Icc hP (q.1, fun _ ↦ 0, fun _ ↦ 0) q.2
        simp_rw [zero_add] at h; exact h)
    rw [show (fun ω ↦ ncjaEffRateWithoutPhaseDiv P (fun l ↦ β₁ l ω) (fun l ↦ β₂ l ω)
        (fun l ↦ θ₁ l ω) (fun l ↦ θ₂ l ω)) = fun ω ↦ g (X₁ ω, X₂ ω) from by
          funext ω; simp [g, ncjaEffRateWithoutPhaseDiv_apply, ncjtEffChannel_apply, X₁, X₂],
      ← integral_map hpair.aemeasurable hg_meas.aestronglyMeasurable, hpair.map_eq,
      integral_prod _ hg_int, ← integral_map hX₁ (Measurable.of_discrete (f := fun b :
        (Fin M → Bool) × (Fin M → Bool) ↦
        ncjaBar (activeCount b.1) (activeCount b.2) P)).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
    have heq0 := integral_ncjaEffRate_phaseMeasure b.1 b.2 (fun _ ↦ 0) (fun _ ↦ 0) hP
    simp_rw [ncjaEffRateWithoutPhaseDiv_apply, ncjtEffChannel_apply, zero_add] at heq0; exact heq0
  rw [hlhs, hrhs]

/-- Quantitative Hoeffding concentration bound for `ncjaInstRate` conditioned on `(β, θ)`. -/
theorem ncjaInstRate_tail_le {M K : ℕ} {P : ℝ} (hP : 0 ≤ P) {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} {β₁ β₂ : Fin M → Ω → Bool} {θ₁ θ₂ : Fin M → Ω → ℝ}
    {φ₁ φ₂ : Fin M → Fin K → Ω → ℝ}
    (hφ_ind : iIndepFun (fun p : (Fin M ⊕ Fin M) × Fin K ↦ fun ω ↦ Sum.elim φ₁ φ₂ p.1 p.2 ω) Pr)
    (hφ₁_law : ∀ l k, HasLaw (φ₁ l k) phaseMeasure Pr)
    (hφ₂_law : ∀ l k, HasLaw (φ₂ l k) phaseMeasure Pr) (h_ind : IndepFun
      (fun ω ↦ ((fun l ↦ β₁ l ω, fun l ↦ β₂ l ω), (fun l ↦ θ₁ l ω, fun l ↦ θ₂ l ω)))
      (fun ω ↦ (fun l k ↦ φ₁ l k ω, fun l k ↦ φ₂ l k ω)) Pr) (hβθ_meas : AEMeasurable
      (fun ω ↦ ((fun l ↦ β₁ l ω, fun l ↦ β₂ l ω), (fun l ↦ θ₁ l ω, fun l ↦ θ₂ l ω))) Pr)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Pr.real {ω | ε ≤ |ncjaInstRate P (fun l ↦ β₁ l ω) (fun l ↦ β₂ l ω) (fun l ↦ θ₁ l ω)
        (fun l ↦ θ₂ l ω) (fun l k ↦ φ₁ l k ω) (fun l k ↦ φ₂ l k ω) -
        ncjaBar (activeCount (fun l ↦ β₁ l ω)) (activeCount (fun l ↦ β₂ l ω)) P|} ≤
      2 * Real.exp (-2 * (K : ℝ) * ε ^ 2 / (Real.log (1 + 2 * (M : ℝ) ^ 2 * P)) ^ 2) := by
  have : IsProbabilityMeasure Pr := hφ_ind.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simpa using measureReal_le_one.trans (by norm_num)
  · exact prob_empiricalMean_abs_sub_ge_le hK hβθ_meas
      (hasLaw_ncja_columns hφ_ind hφ₁_law hφ₂_law) (h_ind.comp measurable_id measurable_ncja_swap)
      (measurable_ncja_slice_fn P) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
      (ncja_slice_mem_Icc hP) ((Measurable.of_discrete (f := fun b :
        (Fin M → Bool) × (Fin M → Bool) ↦ ncjaBar (activeCount b.1) (activeCount b.2) P)).comp
        measurable_fst) (ncja_cond_eq hP) hε

/-- Convergence in probability of the NCJA instantaneous rate to `ncjaBar α₁ α₂ P` as `K → ∞`. -/
theorem ncja_tendstoInProbability {M : ℕ} {P : ℝ} (hP : 0 ≤ P) {Ω : ℕ → Type*}
    [∀ K, MeasurableSpace (Ω K)] {Pr : ∀ K, Measure (Ω K)} {β₁ β₂ : ∀ K, Fin M → Ω K → Bool}
    {θ₁ θ₂ : ∀ K, Fin M → Ω K → ℝ} {φ₁ φ₂ : ∀ K, Fin M → Fin K → Ω K → ℝ}
    (hφ_ind : ∀ K, iIndepFun (fun p : (Fin M ⊕ Fin M) × Fin K ↦
      fun ω ↦ Sum.elim (φ₁ K) (φ₂ K) p.1 p.2 ω) (Pr K))
    (hφ₁_law : ∀ K l k, HasLaw (φ₁ K l k) phaseMeasure (Pr K))
    (hφ₂_law : ∀ K l k, HasLaw (φ₂ K l k) phaseMeasure (Pr K)) (h_ind : ∀ K, IndepFun
      (fun ω ↦ ((fun l ↦ β₁ K l ω, fun l ↦ β₂ K l ω), (fun l ↦ θ₁ K l ω, fun l ↦ θ₂ K l ω)))
      (fun ω ↦ (fun l k ↦ φ₁ K l k ω, fun l k ↦ φ₂ K l k ω)) (Pr K)) (hβθ_meas : ∀ K, AEMeasurable
      (fun ω ↦ ((fun l ↦ β₁ K l ω, fun l ↦ β₂ K l ω), (fun l ↦ θ₁ K l ω, fun l ↦ θ₂ K l ω)))
      (Pr K)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun K ↦ (Pr K).real {ω | ε ≤ |ncjaInstRate P (fun l ↦ β₁ K l ω)
        (fun l ↦ β₂ K l ω) (fun l ↦ θ₁ K l ω) (fun l ↦ θ₂ K l ω)
        (fun l k ↦ φ₁ K l k ω) (fun l k ↦ φ₂ K l k ω) -
        ncjaBar (activeCount (fun l ↦ β₁ K l ω)) (activeCount (fun l ↦ β₂ K l ω)) P|})
      Filter.atTop (𝓝 0) :=
  tendsto_prob_tail_of_le (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) hε
    (fun h0 K ω hω ↦ by
      have hMP : M = 0 ∨ P = 0 := by
        by_contra h; push Not at h; exact absurd (Real.log_pos (lt_add_of_pos_right 1 (mul_pos
          (mul_pos two_pos (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.1))))
          (lt_of_le_of_ne hP (Ne.symm h.2))))) (by linarith)
      simp only [Set.mem_ofPred_eq] at hω; rcases hMP with rfl | rfl
      · have h0' : ∀ f : Fin 0 → Bool, activeCount f = 0 := fun _ ↦ by simp [activeCount_apply]
        rw [h0', h0'] at hω; simp [ncjaInstRate_apply, ncjaBar_apply] at hω; linarith
      · simp [ncjaInstRate_apply, ncjaBar_apply] at hω; linarith)
    (fun _ K ↦ ncjaInstRate_tail_le hP (hφ_ind K) (hφ₁_law K) (hφ₂_law K)
      (h_ind K) (hβθ_meas K) hε.le)

/-! ### Specialization to `L = 2 * M` splitting `Fin (2 * M)` into two halves -/

/-- First `M` coordinates of a vector indexed by `Fin (2 * M)`. -/
def firstHalf {M : ℕ} {α : Type*} (v : Fin (2 * M) → α) : Fin M → α := fun l ↦ v ⟨l.1, by omega⟩

/-- Definitional characterization of `firstHalf`. -/
theorem firstHalf_def {M : ℕ} {α : Type*} :
    (firstHalf : (Fin (2 * M) → α) → Fin M → α) = fun v l ↦ v ⟨l.1, by omega⟩ := by rfl

/-- Evaluation formula for `firstHalf`. -/
@[simp] theorem firstHalf_apply {M : ℕ} {α : Type*} (v : Fin (2 * M) → α) (l : Fin M) :
    firstHalf v l = v ⟨l.1, by omega⟩ := by rfl

/-- Second `M` coordinates of a vector indexed by `Fin (2 * M)`. -/
def secondHalf {M : ℕ} {α : Type*} (v : Fin (2 * M) → α) : Fin M → α :=
  fun l ↦ v ⟨M + l.1, by omega⟩

/-- Definitional characterization of `secondHalf`. -/
theorem secondHalf_def {M : ℕ} {α : Type*} :
    (secondHalf : (Fin (2 * M) → α) → Fin M → α) = fun v l ↦ v ⟨M + l.1, by omega⟩ := by rfl

/-- Evaluation formula for `secondHalf`. -/
@[simp] theorem secondHalf_apply {M : ℕ} {α : Type*} (v : Fin (2 * M) → α) (l : Fin M) :
    secondHalf v l = v ⟨M + l.1, by omega⟩ := by rfl

private def splitFinTwoMul (M : ℕ) : Fin M ⊕ Fin M ≃ Fin (2 * M) where
  toFun := Sum.elim (fun l ↦ ⟨l.1, by omega⟩) (fun l ↦ ⟨M + l.1, by omega⟩)
  invFun l := if h : l.1 < M then Sum.inl ⟨l.1, h⟩ else Sum.inr ⟨l.1 - M, by omega⟩
  left_inv s := by cases s with | inl l => simp | inr l => simp [show ¬(M + l.1 < M) by omega]
  right_inv l := by dsimp; split_ifs with h <;> first | rfl | (ext; dsimp; omega)
private lemma split_pair_measurable {M : ℕ} {α : Type*} [MeasurableSpace α] :
    Measurable fun v : Fin (2 * M) → α ↦ (firstHalf v, secondHalf v) :=
  (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply (⟨l.1, by omega⟩ : Fin (2 * M))).prodMk
    (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply (⟨M + l.1, by omega⟩ : Fin (2 * M)))
private lemma iIndepFun_split_two_mul {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {M K : ℕ} {φ : Fin (2 * M) → Fin K → Ω → ℝ}
    (hφ : iIndepFun (fun p : Fin (2 * M) × Fin K ↦ fun ω ↦ φ p.1 p.2 ω) Pr) :
    iIndepFun (fun p : (Fin M ⊕ Fin M) × Fin K ↦ fun ω ↦ Sum.elim
      (fun l k ω ↦ φ ⟨l.1, by omega⟩ k ω) (fun l k ω ↦ φ ⟨M + l.1, by omega⟩ k ω) p.1 p.2 ω)
      Pr := by
  convert hφ.precomp ((splitFinTwoMul M).prodCongr (Equiv.refl (Fin K))).injective using 1
  funext ⟨s, k⟩ ω; cases s <;> rfl

/-- Specialization of `ncja_ergodicRate_eq` to `L = 2 * M` transmitters partitioned via
`firstHalf` and `secondHalf`. -/
theorem ncja_ergodicRate_eq_two_mul {M K : ℕ} {P : ℝ} (hK : 1 ≤ K) (hP : 0 ≤ P) {Ω : Type*}
    [MeasurableSpace Ω] {Pr : Measure Ω} {β : Fin (2 * M) → Ω → Bool} {θ : Fin (2 * M) → Ω → ℝ}
    {φ : Fin (2 * M) → Fin K → Ω → ℝ} (hβ_meas : ∀ l, AEMeasurable (β l) Pr)
    (hθ_ind : iIndepFun θ Pr) (hθ_law : ∀ l, HasLaw (θ l) phaseMeasure Pr)
    (hβθ_ind : IndepFun (fun ω l ↦ β l ω) (fun ω l ↦ θ l ω) Pr)
    (hφ_ind : iIndepFun (fun p : Fin (2 * M) × Fin K ↦ fun ω ↦ φ p.1 p.2 ω) Pr)
    (hφ_law : ∀ l k, HasLaw (φ l k) phaseMeasure Pr)
    (h_ind : IndepFun (fun ω ↦ (fun l ↦ β l ω, fun l ↦ θ l ω)) (fun ω l k ↦ φ l k ω) Pr) :
    ∫ ω, ncjaInstRate P (firstHalf fun l ↦ β l ω) (secondHalf fun l ↦ β l ω)
        (firstHalf fun l ↦ θ l ω) (secondHalf fun l ↦ θ l ω)
        (firstHalf fun l k ↦ φ l k ω) (secondHalf fun l k ↦ φ l k ω) ∂Pr =
      ∫ ω, ncjaEffRateWithoutPhaseDiv P (firstHalf fun l ↦ β l ω) (secondHalf fun l ↦ β l ω)
        (firstHalf fun l ↦ θ l ω) (secondHalf fun l ↦ θ l ω) ∂Pr := by
  have hθ_sum : iIndepFun (Sum.elim (fun (l : Fin M) ω ↦ θ ⟨l.1, by omega⟩ ω)
      (fun (l : Fin M) ω ↦ θ ⟨M + l.1, by omega⟩ ω)) Pr := by
    convert hθ_ind.precomp (splitFinTwoMul M).injective using 1; funext s ω; cases s <;> rfl
  exact ncja_ergodicRate_eq (M := M) hK hP (fun l ↦ hβ_meas ⟨l.1, by omega⟩)
    (fun l ↦ hβ_meas ⟨M + l.1, by omega⟩) hθ_sum (fun l ↦ hθ_law ⟨l.1, by omega⟩)
    (fun l ↦ hθ_law ⟨M + l.1, by omega⟩) (hβθ_ind.comp split_pair_measurable split_pair_measurable)
    (iIndepFun_split_two_mul hφ_ind) (fun l k ↦ hφ_law ⟨l.1, by omega⟩ k)
    (fun l k ↦ hφ_law ⟨M + l.1, by omega⟩ k)
    (h_ind.comp (split_pair_measurable.prodMap split_pair_measurable) split_pair_measurable)

/-- Specialization of `ncja_tendstoInProbability` to `L = 2 * M` transmitters partitioned via
`firstHalf` and `secondHalf`. -/
theorem ncja_tendstoInProbability_two_mul {M : ℕ} {P : ℝ} (hP : 0 ≤ P) {Ω : ℕ → Type*}
    [∀ K, MeasurableSpace (Ω K)] {Pr : ∀ K, Measure (Ω K)} {β : ∀ K, Fin (2 * M) → Ω K → Bool}
    {θ : ∀ K, Fin (2 * M) → Ω K → ℝ} {φ : ∀ K, Fin (2 * M) → Fin K → Ω K → ℝ}
    (hφ_ind : ∀ K, iIndepFun (fun p : Fin (2 * M) × Fin K ↦ fun ω ↦ φ K p.1 p.2 ω) (Pr K))
    (hφ_law : ∀ K l k, HasLaw (φ K l k) phaseMeasure (Pr K)) (h_ind : ∀ K,
      IndepFun (fun ω ↦ (fun l ↦ β K l ω, fun l ↦ θ K l ω)) (fun ω l k ↦ φ K l k ω) (Pr K))
    (hβθ_meas : ∀ K, AEMeasurable (fun ω ↦ (fun l ↦ β K l ω, fun l ↦ θ K l ω)) (Pr K))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun K ↦ (Pr K).real {ω | ε ≤ |ncjaInstRate P
        (firstHalf fun l ↦ β K l ω) (secondHalf fun l ↦ β K l ω)
        (firstHalf fun l ↦ θ K l ω) (secondHalf fun l ↦ θ K l ω)
        (firstHalf fun l k ↦ φ K l k ω) (secondHalf fun l k ↦ φ K l k ω) -
        ncjaBar (activeCount (firstHalf fun l ↦ β K l ω))
          (activeCount (secondHalf fun l ↦ β K l ω)) P|}) Filter.atTop (𝓝 0) :=
  ncja_tendstoInProbability (M := M) hP (fun K ↦ iIndepFun_split_two_mul (hφ_ind K))
    (fun K l k ↦ hφ_law K ⟨l.1, by omega⟩ k) (fun K l k ↦ hφ_law K ⟨M + l.1, by omega⟩ k)
    (fun K ↦ (h_ind K).comp (split_pair_measurable.prodMap split_pair_measurable)
      split_pair_measurable)
    (fun K ↦ (split_pair_measurable.prodMap split_pair_measurable).comp_aemeasurable
      (hβθ_meas K)) hε

/-- Joint non-vacuity witness for the phase-diversity and `L = 2 * 1` NCJA theorems on the
canonical product probability space `(modelMeasure 2 (1/2)).prod (phaseMeasure^(2 × 2))`. -/
theorem phaseDiv_and_ncja_nonvacuity_productMeasure :
    let pB : unitInterval := ⟨1 / 2, by norm_num⟩
    let Ω := ((Fin 2 → Bool) × (Fin 2 → ℝ)) × (Fin 2 × Fin 2 → ℝ)
    let Pr : Measure Ω := (modelMeasure 2 pB).prod (Measure.pi fun _ : Fin 2 × Fin 2 ↦ phaseMeasure)
    (∫ ω : Ω, phaseDivInstRate 1 (fun l ↦ ω.1.1 l) (fun l ↦ ω.1.2 l)
        (fun l k ↦ ω.2 (l, k)) ∂Pr = ncjtErgodicRate 2 pB 1) ∧
      (Pr.real {ω : Ω | (1 / 2 : ℝ) ≤ |phaseDivInstRate 1 (fun l ↦ ω.1.1 l)
          (fun l ↦ ω.1.2 l) (fun l k ↦ ω.2 (l, k)) -
          rBar (activeCount (fun l ↦ ω.1.1 l)) 1|} ≤
        2 * Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 /
          (Real.log (1 + (2 : ℝ) ^ 2 * 1)) ^ 2)) ∧
      (∫ ω : Ω, ncjaInstRate 1 (firstHalf (M := 1) fun l ↦ ω.1.1 l)
          (secondHalf (M := 1) fun l ↦ ω.1.1 l) (firstHalf (M := 1) fun l ↦ ω.1.2 l)
          (secondHalf (M := 1) fun l ↦ ω.1.2 l) (firstHalf (M := 1) fun l k ↦ ω.2 (l, k))
          (secondHalf (M := 1) fun l k ↦ ω.2 (l, k)) ∂Pr =
        ∫ ω : Ω, ncjaEffRateWithoutPhaseDiv 1 (firstHalf (M := 1) fun l ↦ ω.1.1 l)
          (secondHalf (M := 1) fun l ↦ ω.1.1 l) (firstHalf (M := 1) fun l ↦ ω.1.2 l)
          (secondHalf (M := 1) fun l ↦ ω.1.2 l) ∂Pr) := by
  intro pB Ω Pr
  let β : Fin 2 → Ω → Bool := fun l ω ↦ ω.1.1 l
  let θ : Fin 2 → Ω → ℝ := fun l ω ↦ ω.1.2 l
  let φ : Fin 2 → Fin 2 → Ω → ℝ := fun l k ω ↦ ω.2 (l, k)
  have hβ_law (l : Fin 2) : HasLaw (β l) Ber(false, true, pB) Pr :=
    (hasLaw_blockage_modelMeasure 2 pB l).comp measurePreserving_fst.hasLaw
  have hθ_law (l : Fin 2) : HasLaw (θ l) phaseMeasure Pr :=
    (hasLaw_phase_modelMeasure 2 pB l).comp measurePreserving_fst.hasLaw
  have hβ_pi : HasLaw (fun ω l ↦ β l ω)
      (Measure.pi fun _ : Fin 2 ↦ Ber(false, true, pB)) Pr := by
    have h1 : MeasurePreserving (Prod.fst : (Fin 2 → Bool) × (Fin 2 → ℝ) → Fin 2 → Bool)
        (modelMeasure 2 pB) (Measure.pi fun _ : Fin 2 ↦ Ber(false, true, pB)) := by
      rw [modelMeasure_def]; exact measurePreserving_fst
    exact (h1.comp measurePreserving_fst).hasLaw
  have hθ_pi : HasLaw (fun ω l ↦ θ l ω) (Measure.pi fun _ : Fin 2 ↦ phaseMeasure) Pr := by
    have h1 : MeasurePreserving (Prod.snd : (Fin 2 → Bool) × (Fin 2 → ℝ) → Fin 2 → ℝ)
        (modelMeasure 2 pB) (Measure.pi fun _ : Fin 2 ↦ phaseMeasure) := by
      rw [modelMeasure_def]; exact measurePreserving_snd
    exact (h1.comp measurePreserving_fst).hasLaw
  have hβ_ind : iIndepFun β Pr := (iIndepFun_iff_hasLaw_pi_pi hβ_law).mpr hβ_pi
  have hθ_ind : iIndepFun θ Pr := (iIndepFun_iff_hasLaw_pi_pi hθ_law).mpr hθ_pi
  have hφ_law (l k : Fin 2) : HasLaw (φ l k) phaseMeasure Pr :=
    ((measurePreserving_eval (fun _ : Fin 2 × Fin 2 ↦ phaseMeasure) (l, k)).comp
      measurePreserving_snd).hasLaw
  have hφ_ind : iIndepFun (fun (p : Fin 2 × Fin 2) ω ↦ φ p.1 p.2 ω) Pr :=
    (iIndepFun_iff_hasLaw_pi_pi (fun (p : Fin 2 × Fin 2) ↦ hφ_law p.1 p.2)).mpr
      measurePreserving_snd.hasLaw
  have hβθ_ind : IndepFun (fun ω l ↦ β l ω) (fun ω l ↦ θ l ω) Pr :=
    (indepFun_iff_hasLaw_prodMk_prod hβ_pi hθ_pi).mpr <| by
      rw [← modelMeasure_def]; exact measurePreserving_fst.hasLaw
  have h_ind_raw : IndepFun (Prod.fst : Ω → (Fin 2 → Bool) × (Fin 2 → ℝ)) Prod.snd Pr :=
    (indepFun_iff_hasLaw_prodMk_prod measurePreserving_fst.hasLaw
      measurePreserving_snd.hasLaw).mpr (MeasurePreserving.id _).hasLaw
  have h_ind := h_ind_raw.comp measurable_id (measurable_pi_iff.mpr fun l ↦
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (l, k))
  exact ⟨phaseDiv_ergodicRate_eq_ncjt (K := 2) (by omega) zero_le_one hβ_ind hβ_law
      (fun l ↦ (hθ_law l).aemeasurable) hφ_ind hφ_law h_ind,
    phaseDivInstRate_tail_le (K := 2) zero_le_one hφ_ind hφ_law h_ind
      measurable_fst.aemeasurable (by norm_num),
    ncja_ergodicRate_eq_two_mul (M := 1) (K := 2) (by omega) zero_le_one
      (fun l ↦ (hβ_law l).aemeasurable) hθ_ind hθ_law hβθ_ind hφ_ind hφ_law h_ind⟩

end Papers.arxiv_2308_02324

