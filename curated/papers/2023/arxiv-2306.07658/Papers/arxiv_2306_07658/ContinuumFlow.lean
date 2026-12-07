module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Convergence to consensus results for Hegselmann-Krause type models with attractive-lacking
   interaction", arXiv:2306.07658v1, https://arxiv.org/abs/2306.07658, DOI:
   https://doi.org/10.3934/mcrf.2024029. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07658.MeanField
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Continuum Hegselmann-Krause Continuity Equation and Transport Flow

Weak-to-strong `IsContinuityEquation` bridge, a priori compact-support preservation, and global
Lagrangian characteristic transport flow representation for Section 4 of Continelli and Pignotti,
*Convergence to consensus results for Hegselmann-Krause type models with attractive-lacking
interaction* (`arXiv:2306.07658v1`).

## Main declarations

* `Papers.«arxiv-2306.07658».isContinuityEquation_of_isContinuumHKSol`: converts a global weak
  continuum solution (`IsContinuumHKSol`) on `[0, A]` to a time-clamped
  `TauCeti.IsContinuityEquation`.
* `Papers.«arxiv-2306.07658».apriori_support_subset_closedBall`: smooth exponential barrier bound
  showing that bounded initial history supports stay inside a uniform closed ball on `[0, A]`.
* `Papers.«arxiv-2306.07658».exists_flow_of_isContinuumHKSol`: global characteristic transport flow
  `Φ s t` pushing forward `(μ s)` to `(μ t)` and solving `∂_r Φ(s, r, x₀) = hkVelocity ...`
  along `supp(μ s)`.

## Source correspondence

* Section 4 (`\eqref{kinetic}`, `\eqref{F}`, `\eqref{weak_solution}`) in
  `main.tex` (`arXiv:2306.07658v1`).

## Implementation notes

* In `\eqref{weak_solution}`, `\tau(t)` is a notational slip for the constant delay `\tau`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2306_07658

section ContinuityEquationAndFlow

private lemma continuousOn_Ici_neg_delay {E : Type*} [TopologicalSpace E] {τ : ℝ}
    (hτ : 0 ≤ τ) {g μ : ℝ → E} (hg : ContinuousOn g (Icc (-τ) 0))
    (hinit : ∀ s ∈ Icc (-τ) 0, μ s = g s) (hpos : ContinuousOn μ (Ici 0)) :
    ContinuousOn μ (Ici (-τ)) := by
  have hleft : ContinuousOn μ (Icc (-τ) 0) := hg.congr fun s hs ↦ hinit s hs
  have hunion := hleft.union_of_isClosed hpos isClosed_Icc isClosed_Ici
  have heq : Icc (-τ) 0 ∪ Ici (0 : ℝ) = Ici (-τ) := by
    ext t
    simp only [mem_union, mem_Icc, mem_Ici]
    exact ⟨fun ht ↦ ht.elim (fun h ↦ h.1) (fun h ↦ by linarith),
      fun ht ↦ (le_total t 0).imp (fun h ↦ ⟨ht, h⟩) fun h ↦ h⟩
  rwa [heq] at hunion

private lemma delayed_first_moment_bddOn {d : ℕ} {τ A : ℝ} (hA : 0 ≤ A)
    {μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hμ_neg : ContinuousOn μ (Ici (-τ))) :
    let tA : ℝ → ℝ := fun t ↦ (Set.projIcc 0 A hA t : ℝ)
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ t : ℝ,
      ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ∂(μ (tA t - τ)).toProbabilityMeasure.toMeasure ≤ B₁ := by
  intro tA
  let E := EuclideanSpace ℝ (Fin d)
  let mfn : ℝ → ℝ := fun t ↦
    ∫ y : E, dist y (0 : E) ^ (1 : ℝ≥0∞).toReal ∂(μ (t - τ)).toProbabilityMeasure.toMeasure
  have hm_cont : ContinuousOn mfn (Icc 0 A) :=
    (TauCeti.WassersteinSpace.continuous_integral_dist_rpow (0 : E)).comp_continuousOn
      (hμ_neg.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ by simp only [mem_Ici]; linarith [ht.1])
  obtain ⟨t₁, _, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hA⟩ hm_cont
  refine ⟨mfn t₁, integral_nonneg fun _ ↦ by positivity, fun t ↦ ?_⟩
  have hle : mfn (tA t) ≤ mfn t₁ := ht₁_max (Subtype.coe_prop _)
  simpa only [mfn, ENNReal.toReal_one, Real.rpow_one, dist_zero_right] using hle

private lemma norm_le_japaneseBracket {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) :=
  (Real.sqrt_sq (norm_nonneg x)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one))

private lemma japaneseBracket_le_add_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (1 + ‖x‖ ^ 2) ≤ ‖x‖ + 1 :=
  (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x])).trans_eq (Real.sqrt_sq (by positivity))

private lemma contDiff_japaneseBracket {d : ℕ} :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (1 + ‖x‖ ^ 2)) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ ↦ by positivity

private lemma hasFDerivAt_japaneseBracket {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (1 + ‖y‖ ^ 2))
      ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x h1
  refine h2.congr_fderiv ?_
  ext w
  rw [smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hsqrt : Real.sqrt (1 + ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp

private lemma norm_fderiv_japaneseBracket_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (1 + ‖y‖ ^ 2)) x‖ ≤ 1 := by
  rw [(hasFDerivAt_japaneseBracket x).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), innerSL_apply_apply]
  have hsqrt : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  calc (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ * ‖⟪x, w⟫‖
    _ ≤ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ * (‖x‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm x w))
          (inv_nonneg.2 hsqrt.le)
    _ = (‖x‖ / Real.sqrt (1 + ‖x‖ ^ 2)) * ‖w‖ := by ring
    _ ≤ 1 * ‖w‖ :=
        mul_le_mul_of_nonneg_right ((div_le_one hsqrt).2 (norm_le_japaneseBracket x))
          (norm_nonneg w)

/-- A global weak continuum Hegselmann-Krause solution on `[0, A]` gives a strong-form
`TauCeti.IsContinuityEquation` for time clamped onto `[0, A]`. -/
theorem isContinuityEquation_of_isContinuumHKSol {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hμ : IsContinuumHKSol τ ψ α g μ) {A : ℝ} (hA : 0 ≤ A) :
    let tA : ℝ → ℝ := fun t ↦ (Set.projIcc 0 A hA t : ℝ)
    TauCeti.IsContinuityEquation
      (fun t ↦ (μ (tA t)).toProbabilityMeasure.toMeasure)
      (fun t x ↦ hkVelocity ψ α (μ (tA t - τ)).toProbabilityMeasure.toMeasure (tA t) x) 0 A := by
  intro tA
  let E := EuclideanSpace ℝ (Fin d)
  let K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hψ_pos hψ_bdd
  have hμ_neg := continuousOn_Ici_neg_delay hτ hg_cont hμ.1 hμ.2.1
  have htA_cont : Continuous tA := continuous_subtype_val.comp continuous_projIcc
  have htA_mem (t : ℝ) : tA t ∈ Icc 0 A := Subtype.coe_prop _
  have hμ_tA_cont : Continuous fun t ↦ μ (tA t) :=
    hμ.2.1.comp_continuous htA_cont fun t ↦ (htA_mem t).1
  have hμ_delay_cont : Continuous fun t ↦ μ (tA t - τ) :=
    hμ_neg.comp_continuous (htA_cont.sub continuous_const) fun t ↦ by
      simp only [mem_Ici]; linarith [(htA_mem t).1]
  have hmeas_μ : Measurable fun t ↦ (μ (tA t)).toProbabilityMeasure.toMeasure :=
    (Continuous.measurable_probabilityMeasure
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp hμ_tA_cont)).subtype_val
  let αc : ℝ → ℝ := fun t ↦ α (tA t)
  have hαc_cont : Continuous αc :=
    hWF.continuousOn.comp_continuous htA_cont fun t ↦ (htA_mem t).1
  have hv_cont : Continuous (Function.uncurry
      (fun t x ↦ hkVelocity ψ α (μ (tA t - τ)).toProbabilityMeasure.toMeasure (tA t) x)) := by
    have hcomp := (hkVelocity_continuous hψ_pos hψ_bdd hψ_lip hαc_cont).comp
      ((hμ_delay_cont.comp continuous_fst).prodMk (continuous_fst.prodMk continuous_snd))
    refine hcomp.congr ?_
    rintro ⟨t, x⟩
    simp only [Function.uncurry_apply_pair, Function.comp_apply, hkVelocity_def, αc]
  obtain ⟨B₁, hB₁, hdelay_le⟩ := delayed_first_moment_bddOn hA hμ_neg
  obtain ⟨B₂, hB₂, hcurr_le⟩ : ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ t : ℝ,
      ∫ x : E, ‖x‖ ∂(μ (tA t)).toProbabilityMeasure.toMeasure ≤ B₂ := by
    let mfn : ℝ → ℝ := fun t ↦
      ∫ x : E, dist x (0 : E) ^ (1 : ℝ≥0∞).toReal ∂(μ t).toProbabilityMeasure.toMeasure
    have hm_cont : ContinuousOn mfn (Icc 0 A) :=
      (TauCeti.WassersteinSpace.continuous_integral_dist_rpow (0 : E)).comp_continuousOn
        (hμ.2.1.mono fun t ht ↦ ht.1)
    obtain ⟨t₁, _, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hA⟩ hm_cont
    refine ⟨mfn t₁, integral_nonneg fun _ ↦ by positivity, fun t ↦ ?_⟩
    have hle : mfn (tA t) ≤ mfn t₁ := ht₁_max (htA_mem t)
    simpa only [mfn, ENNReal.toReal_one, Real.rpow_one, dist_zero_right] using hle
  refine ⟨hmeas_μ, hv_cont.measurable, ?_, ?_, fun φ hφ hφc hφs ↦ ?_⟩
  · have hm_eq : ∫⁻ t in Ioo 0 A, (μ (tA t)).toProbabilityMeasure.toMeasure univ =
        ∫⁻ _ in Ioo 0 A, (1 : ℝ≥0∞) := lintegral_congr fun _ ↦ measure_univ
    rw [hm_eq, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.one_lt_top measure_Ioo_lt_top
  · let v_raw : ℝ → E → E :=
      fun t x ↦ hkVelocity ψ α (μ (tA t - τ)).toProbabilityMeasure.toMeasure (tA t) x
    have hpt (t : ℝ) (x : E) : ‖v_raw t x‖ ≤ K * (B₁ + ‖x‖) :=
      (hkVelocity_norm_le hψ_pos hψ_bdd (tA t)
        ⟨hWF.nonneg (htA_mem t).1, hWF.le_one (htA_mem t).1⟩ (μ (tA t - τ)) x).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hdelay_le t) le_rfl) hK.le)
    have hslice (t : ℝ) : ∫⁻ x : E, ‖v_raw t x‖ₑ ∂(μ (tA t)).toProbabilityMeasure.toMeasure ≤
        ENNReal.ofReal (K * (B₁ + B₂)) := by
      let νt := (μ (tA t)).toProbabilityMeasure.toMeasure
      have hint_x : Integrable (fun x : E ↦ ‖x‖) νt := by
        simpa [dist_zero_right] using (μ (tA t)).integrable_dist_rpow 0
      have hint_dom : Integrable (fun x : E ↦ K * (B₁ + ‖x‖)) νt := by
        simpa only [Pi.add_apply] using
          Integrable.const_mul (Integrable.add (integrable_const B₁) hint_x) K
      have hint_v : Integrable (fun x : E ↦ ‖v_raw t x‖) νt :=
        hint_dom.mono'
          ((hv_cont.comp (continuous_const.prodMk continuous_id)).norm.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hpt t x)
      have heq_int : ∫⁻ x : E, ‖v_raw t x‖ₑ ∂νt = ENNReal.ofReal (∫ x : E, ‖v_raw t x‖ ∂νt) := by
        rw [show (fun x : E ↦ ‖v_raw t x‖ₑ) = fun x ↦ ENNReal.ofReal ‖v_raw t x‖ from
          funext fun y ↦ (ofReal_norm (v_raw t y)).symm,
          ← ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all _ fun _ ↦ norm_nonneg _)]
      rw [heq_int]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∫ x : E, ‖v_raw t x‖ ∂νt
        _ ≤ ∫ x : E, K * (B₁ + ‖x‖) ∂νt := integral_mono hint_v hint_dom (hpt t)
        _ = K * (B₁ + ∫ x : E, ‖x‖ ∂νt) := by
            rw [integral_const_mul, integral_add (integrable_const B₁) hint_x,
              integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
        _ ≤ K * (B₁ + B₂) := mul_le_mul_of_nonneg_left (add_le_add le_rfl (hcurr_le t)) hK.le
    calc ∫⁻ t in Ioo 0 A, ∫⁻ x : E, ‖v_raw t x‖ₑ ∂(μ (tA t)).toProbabilityMeasure.toMeasure
      _ ≤ ∫⁻ _ in Ioo 0 A, ENNReal.ofReal (K * (B₁ + B₂)) :=
          setLIntegral_mono' measurableSet_Ioo fun t _ ↦ hslice t
      _ = ENNReal.ofReal (K * (B₁ + B₂)) * (volume (Ioo 0 A)) := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
  · have hweak := hμ.2.2 (A + 1) (by linarith) φ hφ hφc (hφs.trans (prod_mono
      (Ioo_subset_Iio_self.trans (Iio_subset_Iio (by linarith))) subset_rfl))
    have hzero_bd : ∫ x : E, φ (0, x) ∂(g 0).toProbabilityMeasure.toMeasure = 0 :=
      integral_eq_zero_of_ae (ae_of_all _ fun x ↦ image_eq_zero_of_notMem_tsupport fun hx ↦
        absurd (hφs hx).1.1 (not_lt.2 le_rfl))
    rw [hzero_bd, add_zero] at hweak
    dsimp only at hweak
    have hsub : Ioo 0 A ⊆ Ioo 0 (A + 1) := Ioo_subset_Ioo_right (by linarith)
    have hzero_out : ∀ t ∈ Ioo 0 (A + 1) \ Ioo 0 A,
        (∫ x : EuclideanSpace ℝ (Fin d), fderiv ℝ φ (t, x) (1, hkVelocity ψ α
          (μ (t - τ)).toProbabilityMeasure.toMeasure t x)
            ∂(μ t).toProbabilityMeasure.toMeasure) = 0 := fun t ht ↦
      integral_eq_zero_of_ae (ae_of_all _ fun x ↦ by
        dsimp only
        rw [fderiv_of_notMem_tsupport ℝ fun hx ↦ ht.2 (hφs hx).1, zero_apply]
        rfl)
    have hweak_sub : ∫ t in Ioo 0 A, ∫ x : EuclideanSpace ℝ (Fin d), fderiv ℝ φ (t, x)
        (1, hkVelocity ψ α (μ (t - τ)).toProbabilityMeasure.toMeasure t x)
          ∂(μ t).toProbabilityMeasure.toMeasure = 0 :=
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub hzero_out).symm.trans
        hweak
    refine (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans hweak_sub
    have hteq : tA t = t := congrArg Subtype.val (Set.projIcc_of_mem hA (Ioo_subset_Icc_self ht))
    simp only [hteq]

private lemma smooth_bump_integral_props {A : ℝ} (hA : 0 ≤ A) :
    let η : ℝ → ℝ := fun t ↦
      Real.smoothTransition (t + 1) * (1 - Real.smoothTransition (t - A))
    let σ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, η s
    ContDiff ℝ 1 η ∧ ContDiff ℝ 1 σ ∧ (∀ t, 0 ≤ η t) ∧ (∀ t, η t ≤ 1) ∧
      (∀ t, HasDerivAt σ (η t) t) ∧ (∀ t ∈ Icc 0 A, η t = 1) ∧ (∀ t ∈ Icc 0 A, σ t = t) ∧
      (∀ t, -1 ≤ σ t ∧ σ t ≤ A + 1) := by
  intro η σ
  have hη_cd : ContDiff ℝ 1 η :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hη_nn (t : ℝ) : 0 ≤ η t :=
    mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 (Real.smoothTransition.le_one _))
  have hη_le1 (t : ℝ) : η t ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.smoothTransition.le_one _)).trans (sub_le_self 1 (Real.smoothTransition.nonneg _))
  have hη_one (t : ℝ) (ht : t ∈ Icc 0 A) : η t = 1 := by
    simp [η, Real.smoothTransition.one_of_one_le (by linarith [ht.1] : 1 ≤ t + 1),
      Real.smoothTransition.zero_of_nonpos (by linarith [ht.2] : t - A ≤ 0)]
  have hη_zero_l (t : ℝ) (ht : t ≤ -1) : η t = 0 := by
    simp [η, Real.smoothTransition.zero_of_nonpos (by linarith : t + 1 ≤ 0)]
  have hη_zero_r (t : ℝ) (ht : A + 1 ≤ t) : η t = 0 := by
    simp [η, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - A)]
  have hσ_deriv (t : ℝ) : HasDerivAt σ (η t) t :=
    (hη_cd.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hσ_cd : ContDiff ℝ 1 σ :=
    contDiff_one_iff_deriv.2 ⟨fun t ↦ (hσ_deriv t).differentiableAt, by
      rw [show deriv σ = η from funext fun t ↦ (hσ_deriv t).deriv]
      exact hη_cd.continuous⟩
  have hσ_on (t : ℝ) (ht : t ∈ Icc 0 A) : σ t = t := by
    calc σ t
      _ = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht.1] at hs; exact hη_one s ⟨hs.1, hs.2.trans ht.2⟩
      _ = t := by simp
  have hσ_bnds (t : ℝ) : -1 ≤ σ t ∧ σ t ≤ A + 1 := by
    have hη_int (a b : ℝ) : IntervalIntegrable η volume a b :=
      hη_cd.continuous.intervalIntegrable a b
    rcases le_total 0 t with ht | ht
    · have hpos : 0 ≤ σ t := intervalIntegral.integral_nonneg ht fun s _ ↦ hη_nn s
      refine ⟨by linarith, ?_⟩
      rcases le_or_gt t (A + 1) with ht1 | ht1
      · calc ∫ s in (0 : ℝ)..t, η s
          _ ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
              intervalIntegral.integral_mono_on ht (hη_int 0 t) intervalIntegrable_const
                fun s _ ↦ hη_le1 s
          _ = t := by simp
          _ ≤ A + 1 := ht1
      · have hzero : ∫ s in (A + 1)..t, η s = 0 :=
          (intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le ht1.le] at hs; exact hη_zero_r s hs.1).trans
            intervalIntegral.integral_zero
        calc ∫ s in (0 : ℝ)..t, η s
          _ = (∫ s in (0 : ℝ)..(A + 1), η s) + ∫ s in (A + 1)..t, η s :=
              (intervalIntegral.integral_add_adjacent_intervals (hη_int 0 (A + 1))
                (hη_int (A + 1) t)).symm
          _ = ∫ s in (0 : ℝ)..(A + 1), η s := by rw [hzero, add_zero]
          _ ≤ ∫ _ in (0 : ℝ)..(A + 1), (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by linarith) (hη_int 0 (A + 1))
                intervalIntegrable_const fun s _ ↦ hη_le1 s
          _ = A + 1 := by simp
    · have hnonneg : 0 ≤ ∫ s in t..0, η s := intervalIntegral.integral_nonneg ht fun s _ ↦ hη_nn s
      have hsymm : σ t = -∫ s in t..0, η s := intervalIntegral.integral_symm _ _
      refine ⟨?_, by linarith⟩
      rw [hsymm, neg_le_neg_iff]
      rcases le_or_gt (-1) t with ht1 | ht1
      · calc ∫ s in t..0, η s
          _ ≤ ∫ _ in t..0, (1 : ℝ) :=
              intervalIntegral.integral_mono_on ht (hη_int t 0) intervalIntegrable_const
                fun s _ ↦ hη_le1 s
          _ = -t := by simp
          _ ≤ 1 := by linarith
      · have hzero : ∫ s in t..(-1), η s = 0 :=
          (intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le ht1.le] at hs; exact hη_zero_l s hs.2).trans
            intervalIntegral.integral_zero
        calc ∫ s in t..0, η s
          _ = (∫ s in t..(-1), η s) + ∫ s in (-1 : ℝ)..0, η s :=
              (intervalIntegral.integral_add_adjacent_intervals (hη_int t (-1))
                (hη_int (-1) 0)).symm
          _ = ∫ s in (-1 : ℝ)..0, η s := by rw [hzero, zero_add]
          _ ≤ ∫ _ in (-1 : ℝ)..0, (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by norm_num) (hη_int (-1) 0)
                intervalIntegrable_const fun s _ ↦ hη_le1 s
          _ = 1 := by simp
  exact ⟨hη_cd, hσ_cd, hη_nn, hη_le1, hσ_deriv, hη_one, hσ_on, hσ_bnds⟩

private lemma barrier_fderiv_bound {d : ℕ} {A K B₁ C_R M_st : ℝ} (hK : 0 < K) (hC_R : 0 < C_R)
    (hM_st : ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M_st) (hM_st_nn : 0 ≤ M_st)
    {η σ : ℝ → ℝ} (hσ_cd : ContDiff ℝ 1 σ) (hη_nn : ∀ t, 0 ≤ η t) (hη_le1 : ∀ t, η t ≤ 1)
    (hσ_deriv : ∀ t, HasDerivAt σ (η t) t) (hσ_bnds : ∀ t, -1 ≤ σ t ∧ σ t ≤ A + 1) :
    let E := EuclideanSpace ℝ (Fin d)
    let R : ℝ → ℝ := fun t ↦ C_R * Real.exp (K * σ t) - B₁ - 1
    let u : ℝ × E → ℝ := fun q ↦
      Real.smoothTransition (Real.sqrt (1 + ‖q.2‖ ^ 2) - R q.1)
    let M_R : ℝ := K * C_R * Real.exp (K * (A + 1))
    ContDiff ℝ 1 u ∧
    (∀ (t : ℝ) (x : E) (dt : ℝ) (dx : E),
      fderiv ℝ u (t, x) (dt, dx) =
        deriv Real.smoothTransition (Real.sqrt (1 + ‖x‖ ^ 2) - R t) *
          (fderiv ℝ (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ 2)) x dx -
            K * (R t + B₁ + 1) * η t * dt)) ∧
    (∀ q : ℝ × E, ‖fderiv ℝ u q‖ ≤ M_st * (1 + M_R)) := by
  intro E R u M_R
  have hM_R_nn : 0 ≤ M_R := by positivity
  have hR_cd : ContDiff ℝ 1 R :=
    ((contDiff_const.mul (hσ_cd.const_smul K).exp).sub contDiff_const).sub contDiff_const
  have hu_cd : ContDiff ℝ 1 u :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_japaneseBracket.comp contDiff_snd).sub (hR_cd.comp contDiff_fst))
  have hR_deriv (t : ℝ) : HasDerivAt R (K * (R t + B₁ + 1) * η t) t := by
    have he := ((hσ_deriv t).const_mul K).exp
    convert ((he.const_mul C_R).sub_const B₁).sub_const 1 using 1
    dsimp only [R]; ring
  have hu_fderiv_apply (t : ℝ) (x : E) (dt : ℝ) (dx : E) :
      fderiv ℝ u (t, x) (dt, dx) =
        deriv Real.smoothTransition (Real.sqrt (1 + ‖x‖ ^ 2) - R t) *
          (fderiv ℝ (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ 2)) x dx -
            K * (R t + B₁ + 1) * η t * dt) := by
    let J : E → ℝ := fun y ↦ Real.sqrt (1 + ‖y‖ ^ 2)
    have hJ0 : HasFDerivAt J (fderiv ℝ J x) x :=
      (contDiff_japaneseBracket.differentiable one_ne_zero x).hasFDerivAt
    have hJ : HasFDerivAt (fun q : ℝ × E ↦ J q.2)
        ((fderiv ℝ J x).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x) :=
      HasFDerivAt.comp (g := J) (f := @Prod.snd ℝ E) (t, x) hJ0 hasFDerivAt_snd
    have hRt : HasFDerivAt (fun q : ℝ × E ↦ R q.1)
        ((K * (R t + B₁ + 1) * η t) • (ContinuousLinearMap.fst ℝ ℝ E)) (t, x) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := R) (f := @Prod.fst ℝ E) (t, x) (hR_deriv t) hasFDerivAt_fst
    have hu_deriv : HasFDerivAt u
        (deriv Real.smoothTransition (J x - R t) •
          ((fderiv ℝ J x).comp (ContinuousLinearMap.snd ℝ ℝ E) -
            (K * (R t + B₁ + 1) * η t) • ContinuousLinearMap.fst ℝ ℝ E)) (t, x) :=
      (hJ.sub hRt).smoothTransition
    rw [hu_deriv.fderiv]
    simp only [FunLike.coe_smul, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', Pi.smul_apply, smul_eq_mul, J]
  refine ⟨hu_cd, hu_fderiv_apply, fun q ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM_st_nn (by positivity)) fun w ↦ ?_
  rw [show w = (w.1, w.2) from rfl, hu_fderiv_apply q.1 q.2 w.1 w.2, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hd_st : |deriv Real.smoothTransition (Real.sqrt (1 + ‖q.2‖ ^ 2) - R q.1)| ≤ M_st := by
    simpa only [Real.norm_eq_abs] using hM_st _
  have hJ_w : |fderiv ℝ (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ 2)) q.2 w.2| ≤ ‖w‖ := by
    simpa only [Real.norm_eq_abs, one_mul] using
      (fderiv ℝ _ q.2).le_of_opNorm_le_of_le (norm_fderiv_japaneseBracket_le q.2) (norm_snd_le w)
  have hRt_le : |K * (R q.1 + B₁ + 1) * η q.1| ≤ M_R := by
    have hR_val : R q.1 + B₁ + 1 = C_R * Real.exp (K * σ q.1) := by dsimp only [R]; ring
    rw [hR_val, abs_mul, abs_mul, abs_of_pos hK, abs_of_pos (mul_pos hC_R (Real.exp_pos _)),
      abs_of_nonneg (hη_nn q.1)]
    calc K * (C_R * Real.exp (K * σ q.1)) * η q.1
      _ ≤ K * (C_R * Real.exp (K * (A + 1))) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hσ_bnds q.1).2 hK.le)) hC_R.le)
            hK.le) (hη_le1 q.1) (hη_nn q.1) (by positivity)
      _ = M_R := by dsimp only [M_R]; ring
  have hw1 : |w.1| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le w
  have hsub : |fderiv ℝ (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ 2)) q.2 w.2 -
      K * (R q.1 + B₁ + 1) * η q.1 * w.1| ≤ (1 + M_R) * ‖w‖ := by
    calc |fderiv ℝ (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ 2)) q.2 w.2 -
          K * (R q.1 + B₁ + 1) * η q.1 * w.1|
      _ ≤ |fderiv ℝ (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ 2)) q.2 w.2| +
            |K * (R q.1 + B₁ + 1) * η q.1| * |w.1| := by rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ‖w‖ + M_R * ‖w‖ := add_le_add hJ_w (mul_le_mul hRt_le hw1 (abs_nonneg _) hM_R_nn)
      _ = (1 + M_R) * ‖w‖ := by ring
  calc |deriv Real.smoothTransition (Real.sqrt (1 + ‖q.2‖ ^ 2) - R q.1)| *
        |fderiv ℝ (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ 2)) q.2 w.2 -
          K * (R q.1 + B₁ + 1) * η q.1 * w.1|
    _ ≤ M_st * ((1 + M_R) * ‖w‖) := mul_le_mul hd_st hsub (abs_nonneg _) hM_st_nn
    _ = M_st * (1 + M_R) * ‖w‖ := by ring

/-- Auxiliary smooth time-domain exponential barrier bound showing that compact support on
`[-\tau, 0]` forces `(μ t).support` to remain in a closed ball on `[0, A]`. -/
theorem apriori_support_subset_closedBall {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ R_bnd : ℝ, 0 ≤ R_bnd ∧
      ∀ t ∈ Icc 0 A, (μ t).toProbabilityMeasure.toMeasure.support ⊆ closedBall 0 R_bnd := by
  let E := EuclideanSpace ℝ (Fin d)
  let K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hψ_pos hψ_bdd
  let tA : ℝ → ℝ := fun t ↦ (Set.projIcc 0 A hA t : ℝ)
  have htA_mem (t : ℝ) : tA t ∈ Icc 0 A := Subtype.coe_prop _
  let v_raw : ℝ → E → E :=
    fun t x ↦ hkVelocity ψ α (μ (tA t - τ)).toProbabilityMeasure.toMeasure (tA t) x
  have hceq := isContinuityEquation_of_isContinuumHKSol hτ hψ_pos hψ_bdd hψ_lip hWF hg_cont hμ hA
  have hμ_neg := continuousOn_Ici_neg_delay hτ hg_cont hμ.1 hμ.2.1
  obtain ⟨B₁, hB₁, hdelay_le⟩ := delayed_first_moment_bddOn hA hμ_neg
  let M₀ := initHistorySupportRadius (fun s ↦ (g s).toProbabilityMeasure) τ
  have hM₀ : 0 ≤ M₀ := initHistorySupportRadius_nonneg _ τ
  let η : ℝ → ℝ := fun t ↦ Real.smoothTransition (t + 1) * (1 - Real.smoothTransition (t - A))
  let σ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, η s
  obtain ⟨_, hσ_cd, hη_nn, hη_le1, hσ_deriv, hη_one, hσ_on, hσ_bnds⟩ :=
    smooth_bump_integral_props hA
  let C_R : ℝ := M₀ + B₁ + 3
  have hC_R : 0 < C_R := by positivity
  let R : ℝ → ℝ := fun t ↦ C_R * Real.exp (K * σ t) - B₁ - 1
  let J : E → ℝ := fun x ↦ Real.sqrt (1 + ‖x‖ ^ 2)
  let u : ℝ × E → ℝ := fun q ↦ Real.smoothTransition (J q.2 - R q.1)
  have hu_nn (q : ℝ × E) : 0 ≤ u q := Real.smoothTransition.nonneg _
  have huM (q : ℝ × E) : ‖u q‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hu_nn q)]; exact Real.smoothTransition.le_one _
  obtain ⟨M_st, hM_st⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hM_st_nn : 0 ≤ M_st := (norm_nonneg _).trans (hM_st 0)
  obtain ⟨hu_cd, hu_fderiv_apply, hDu⟩ :=
    barrier_fderiv_bound (d := d) hK hC_R hM_st hM_st_nn hσ_cd hη_nn hη_le1 hσ_deriv hσ_bnds
  let ν : ℝ → FiniteMeasure E := fun t ↦ (μ (tA t)).toProbabilityMeasure.toFiniteMeasure
  have hν_cont : ContinuousOn ν (Icc 0 A) :=
    (ProbabilityMeasure.toFiniteMeasure_continuous.comp
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp
        (hμ.2.1.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          fun t ↦ (htA_mem t).1))).continuousOn
  have hneq_deriv : ∀ r ∈ Icc 0 A, ∀ x : E, fderiv ℝ u (r, x) (1, v_raw r x) ≤ 0 :=
    fun r hr x ↦ by
      have hηr : (r + 1).smoothTransition * (1 - (r - A).smoothTransition) = 1 := hη_one r hr
      rw [hu_fderiv_apply r x 1 (v_raw r x), mul_one, hηr, mul_one]
      rcases lt_or_ge (J x - R r) 0 with hlt | hge
      · rw [Real.smoothTransition.deriv_of_neg hlt, zero_mul]
      · rcases lt_or_ge 1 (J x - R r) with hgt | hle
        · rw [Real.smoothTransition.deriv_of_one_lt hgt, zero_mul]
        · refine mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg ?_
          have hxr : ‖x‖ ≤ R r + 1 := (norm_le_japaneseBracket x).trans (by linarith)
          have hαr : α (tA r) ∈ Icc 0 1 := ⟨hWF.nonneg (htA_mem r).1, hWF.le_one (htA_mem r).1⟩
          have hv_bnd : ‖v_raw r x‖ ≤ K * (R r + B₁ + 1) :=
            (hkVelocity_norm_le hψ_pos hψ_bdd (tA r) hαr (μ (tA r - τ)) x).trans
              (mul_le_mul_of_nonneg_left (by linarith [hdelay_le r]) hK.le)
          have hJf : fderiv ℝ J x (v_raw r x) ≤ ‖v_raw r x‖ :=
            (le_abs_self _).trans <| by
              simpa only [Real.norm_eq_abs, one_mul] using
                (fderiv ℝ J x).le_of_opNorm_le_of_le (norm_fderiv_japaneseBracket_le x) le_rfl
          linarith
  have htA_eq (r : ℝ) (hr : r ∈ Icc 0 A) : tA r = r :=
    congrArg Subtype.val (Set.projIcc_of_mem hA hr)
  have hu_init : ∫ x : E, u (0, x) ∂(ν 0 : Measure E) = 0 := by
    have hμ0 : μ (tA 0) = g 0 := by
      rw [htA_eq 0 (left_mem_Icc.2 hA)]
      exact hμ.1 0 ⟨neg_nonpos.2 hτ, le_rfl⟩
    have hzero : ∀ᵐ x ∂(ν 0 : Measure E), u (0, x) = 0 := by
      filter_upwards [(ν 0 : Measure E).support_mem_ae] with x hx
      have hx_g0 : x ∈ (g 0).toProbabilityMeasure.toMeasure.support := by
        simpa only [ν, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hμ0] using hx
      have hnx : ‖x‖ ≤ M₀ :=
        norm_le_initHistorySupportRadius hg_supp ⟨neg_nonpos.2 hτ, le_rfl⟩ hx_g0
      have hJ : J x ≤ M₀ + 1 := (japaneseBracket_le_add_one x).trans (by linarith)
      have hR0 : R 0 = M₀ + 2 := by
        have hs0 : σ 0 = 0 := by simp [σ]
        dsimp only [R, C_R]
        rw [hs0, mul_zero, Real.exp_zero, mul_one]; ring
      simp only [u, Real.smoothTransition.zero_of_nonpos (by linarith : J x - R 0 ≤ 0)]
    exact integral_eq_zero_of_ae hzero
  let R_bnd : ℝ := C_R * Real.exp (K * A) - B₁
  have hR_bnd_nn : 0 ≤ R_bnd := by
    have : B₁ + 3 ≤ C_R * Real.exp (K * A) := calc
      B₁ + 3 ≤ C_R * 1 := by dsimp only [C_R]; linarith
      _ ≤ C_R * Real.exp (K * A) := mul_le_mul_of_nonneg_left
          (Real.one_le_exp (mul_nonneg hK.le hA)) hC_R.le
    dsimp only [R_bnd]; linarith
  have hceq_ν : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v_raw 0 A := by
    simpa only [ν, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using hceq
  refine ⟨R_bnd, hR_bnd_nn, fun t ht ↦ ?_⟩
  have hbound := ((MeasureTheory.isContinuityEquationWithSource_zero_iff).2
    hceq_ν).intervalIntegral_integral_fderiv_eq_sub hν_cont hu_cd huM hDu
    (left_mem_Icc.2 hA) ht
  change (∫ r in (0 : ℝ)..t, ∫ x : E, fderiv ℝ u (r, x) (1, v_raw r x) ∂(ν r : Measure E)) +
      ∫ r in (0 : ℝ)..t, ∫ x : E, u (r, x) ∂((0 : ℝ → Measure E) r) =
    (∫ x : E, u (t, x) ∂(ν t : Measure E)) - ∫ x : E, u (0, x) ∂(ν 0 : Measure E) at hbound
  simp only [Pi.zero_apply, integral_zero_measure, intervalIntegral.integral_zero, add_zero,
    hu_init, sub_zero] at hbound
  have hint_le : ∫ r in (0 : ℝ)..t, ∫ x : E, fderiv ℝ u (r, x) (1, v_raw r x)
      ∂(ν r : Measure E) ≤ 0 :=
    neg_nonneg.1 <| by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg ht.1 fun r hr ↦
        neg_nonneg.2 (integral_nonpos fun x ↦ hneq_deriv r ⟨hr.1, hr.2.trans ht.2⟩ x)
  have hu_t_zero : ∫ x : E, u (t, x) ∂(ν t : Measure E) = 0 :=
    le_antisymm (hbound ▸ hint_le) (integral_nonneg fun x ↦ hu_nn (t, x))
  have hμt_eq : (ν t : Measure E) = (μ t).toProbabilityMeasure.toMeasure := by
    simp only [ν, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, htA_eq t ht]
  rw [hμt_eq] at hu_t_zero
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra hgt
  push Not at hgt
  have hRt : R t ≤ R_bnd - 1 := by
    have hexp : Real.exp (K * t) ≤ Real.exp (K * A) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK.le)
    have hσt : σ t = t := hσ_on t ht
    have hRt_val : R t = C_R * Real.exp (K * t) - B₁ - 1 := by
      change C_R * Real.exp (K * σ t) - B₁ - 1 = _; rw [hσt]
    rw [hRt_val]
    dsimp only [R_bnd]
    nlinarith [hC_R]
  have hux : u (t, x) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [norm_le_japaneseBracket x])
  let U : Set E := (fun y ↦ u (t, y)) ⁻¹' Ioi (1 / 2)
  have hU_open : IsOpen U := isOpen_Ioi.preimage (hu_cd.continuous.comp (Continuous.prodMk_right t))
  have hU_pos : 0 < (μ t).toProbabilityMeasure.toMeasure U :=
    (Measure.mem_support_iff_forall x).1 hx U
      (hU_open.mem_nhds (by change (1 / 2 : ℝ) < u (t, x); linarith))
  have hU_real_pos : 0 < ((μ t).toProbabilityMeasure.toMeasure).real U :=
    ENNReal.toReal_pos hU_pos.ne' (measure_ne_top _ _)
  have hint_u : Integrable (fun y : E ↦ u (t, y)) (μ t).toProbabilityMeasure.toMeasure :=
    (integrable_const (1 : ℝ)).mono'
      (hu_cd.continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ huM (t, y))
  have hge_half : (1 / 2 : ℝ) * ((μ t).toProbabilityMeasure.toMeasure).real U ≤
      ∫ y : E, u (t, y) ∂(μ t).toProbabilityMeasure.toMeasure := calc
    (1 / 2 : ℝ) * ((μ t).toProbabilityMeasure.toMeasure).real U
      = ∫ _ in U, (1 / 2 : ℝ) ∂(μ t).toProbabilityMeasure.toMeasure := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ y in U, u (t, y) ∂(μ t).toProbabilityMeasure.toMeasure :=
          setIntegral_mono_on (integrable_const _) hint_u.integrableOn hU_open.measurableSet
            fun _ hy ↦ hy.le
    _ ≤ ∫ y : E, u (t, y) ∂(μ t).toProbabilityMeasure.toMeasure :=
          setIntegral_le_integral hint_u (ae_of_all _ fun y ↦ hu_nn (t, y))
  linarith

private lemma radialCutoff_props {d : ℕ} (R_bnd : ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let χ_v : E → ℝ := fun x ↦
      1 - Real.smoothTransition (Real.sqrt (1 + ‖x‖ ^ 2) - (R_bnd + 1))
    ∃ M_st : ℝ, 0 ≤ M_st ∧ ContDiff ℝ 1 χ_v ∧ (∀ x, 0 ≤ χ_v x) ∧ (∀ x, χ_v x ≤ 1) ∧
      (∀ x ∈ closedBall (0 : E) R_bnd, χ_v x = 1) ∧
      (∀ x : E, R_bnd + 2 ≤ ‖x‖ → χ_v x = 0) ∧
      (∀ x y : E, |χ_v x - χ_v y| ≤ M_st * ‖x - y‖) := by
  intro E χ_v
  obtain ⟨M_st, hM_st⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hM_st_nn : 0 ≤ M_st := (norm_nonneg _).trans (hM_st 0)
  have hχ_v_cd : ContDiff ℝ 1 χ_v := contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_japaneseBracket.sub contDiff_const))
  refine ⟨M_st, hM_st_nn, hχ_v_cd, fun x ↦ sub_nonneg.2 (Real.smoothTransition.le_one _),
    fun x ↦ sub_le_self 1 (Real.smoothTransition.nonneg _), fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x y ↦ ?_⟩
  · have hx' : ‖x‖ ≤ R_bnd := mem_closedBall_zero_iff.1 hx
    simp [χ_v, Real.smoothTransition.zero_of_nonpos
      (by linarith [japaneseBracket_le_add_one x] : Real.sqrt (1 + ‖x‖ ^ 2) - (R_bnd + 1) ≤ 0)]
  · simp [χ_v, Real.smoothTransition.one_of_one_le
      (by linarith [norm_le_japaneseBracket x] : 1 ≤ Real.sqrt (1 + ‖x‖ ^ 2) - (R_bnd + 1))]
  · have hDu (z : E) : ‖fderiv ℝ χ_v z‖ ≤ M_st := by
      have hd :=
        ((hasFDerivAt_japaneseBracket z).sub_const (R_bnd + 1)).smoothTransition.const_sub 1
      rw [hd.fderiv]
      refine (norm_neg _).le.trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      calc |deriv Real.smoothTransition (Real.sqrt (1 + ‖z‖ ^ 2) - (R_bnd + 1))| *
            ‖(Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • innerSL ℝ z‖
        _ ≤ M_st * 1 := mul_le_mul (by simpa [Real.norm_eq_abs] using hM_st _)
            (by rw [← (hasFDerivAt_japaneseBracket z).fderiv]
                exact norm_fderiv_japaneseBracket_le z)
            (norm_nonneg _) hM_st_nn
        _ = M_st := mul_one _
    have hlip := lipschitzWith_of_nnNorm_fderiv_le (hχ_v_cd.differentiable one_ne_zero)
      (C := ⟨M_st, hM_st_nn⟩) fun z ↦ NNReal.coe_le_coe.1 (hDu z)
    have hdist : dist (χ_v x) (χ_v y) ≤ M_st * dist x y := (hlip.dist_le_mul x y).trans_eq rfl
    rw [Real.dist_eq, dist_eq_norm] at hdist
    exact hdist

private lemma v_cut_lipschitzWith {d : ℕ} {τ A R_bnd B₁ M_st L : ℝ} (hA : 0 ≤ A)
    (hR_bnd : 0 ≤ R_bnd) (hB₁ : 0 ≤ B₁) (hM_st_nn : 0 ≤ M_st)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hL : ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hdelay_le : ∀ t, ∫ y : EuclideanSpace ℝ (Fin d),
      ‖y‖ ∂(μ ((Set.projIcc 0 A hA t : ℝ) - τ)).toProbabilityMeasure.toMeasure ≤ B₁)
    {χ_v : EuclideanSpace ℝ (Fin d) → ℝ} (hχ_v_nn : ∀ x, 0 ≤ χ_v x) (hχ_v_le1 : ∀ x, χ_v x ≤ 1)
    (hχ_v_zero : ∀ x, R_bnd + 2 ≤ ‖x‖ → χ_v x = 0)
    (hχ_v_lip : ∀ x y, |χ_v x - χ_v y| ≤ M_st * ‖x - y‖) :
    let K := influenceSupNorm ψ
    let R₀ := R_bnd + 2
    let L_cut := M_st * (K * (B₁ + R₀)) + (max L 0 * (B₁ + R₀) + K)
    ∀ t : ℝ, LipschitzWith ⟨L_cut, by
      have hK : 0 ≤ K := (influenceSupNorm_pos hψ_pos hψ_bdd).le
      positivity⟩ fun x ↦ χ_v x • hkVelocity ψ α
        (μ ((Set.projIcc 0 A hA t : ℝ) - τ)).toProbabilityMeasure.toMeasure
        (Set.projIcc 0 A hA t : ℝ) x := by
  intro K R₀ L_cut t
  let E := EuclideanSpace ℝ (Fin d)
  let tA : ℝ → ℝ := fun r ↦ (Set.projIcc 0 A hA r : ℝ)
  have htA_mem (r : ℝ) : tA r ∈ Icc 0 A := Subtype.coe_prop _
  let v_raw : ℝ → E → E :=
    fun r x ↦ hkVelocity ψ α (μ (tA r - τ)).toProbabilityMeasure.toMeasure (tA r) x
  let v_cut : ℝ → E → E := fun r x ↦ χ_v x • v_raw r x
  have hK : 0 < K := influenceSupNorm_pos hψ_pos hψ_bdd
  have hL_ball_nn : 0 ≤ max L 0 * (B₁ + R₀) + K := by positivity
  have hL_cut_nn : 0 ≤ L_cut := by dsimp only [L_cut]; positivity
  have hv_raw_bnd {x : E} (hx : ‖x‖ ≤ R₀) : ‖v_raw t x‖ ≤ K * (B₁ + R₀) :=
    (hkVelocity_norm_le hψ_pos hψ_bdd (tA t)
      ⟨hWF.nonneg (htA_mem t).1, hWF.le_one (htA_mem t).1⟩ (μ (tA t - τ)) x).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hdelay_le t) hx) hK.le)
  have hsplit (a b : E) (ha : ‖a‖ ≤ R₀) : ‖v_cut t a - v_cut t b‖ ≤ L_cut * ‖a - b‖ := by
    have ha_bnd := hv_raw_bnd ha
    by_cases hb : ‖b‖ ≤ R₀
    · have heq : v_cut t a - v_cut t b =
          (χ_v a - χ_v b) • v_raw t a + χ_v b • (v_raw t a - v_raw t b) := by
        dsimp only [v_cut]; rw [sub_smul (χ_v a) (χ_v b), smul_sub (χ_v b)]; abel
      have hdiff : ‖v_raw t a - v_raw t b‖ ≤ (max L 0 * (B₁ + R₀) + K) * ‖a - b‖ := by
        have h1 := hkVelocity_lipschitzOn_closedBall hψ_pos hψ_bdd hL α (μ (tA t - τ)) (tA t) R₀ b
          (mem_closedBall_zero_iff.2 ha)
        have hα_abs : |α (tA t)| ≤ 1 := abs_le.2
          ⟨by linarith [hWF.nonneg (htA_mem t).1], hWF.le_one (htA_mem t).1⟩
        have h2 : |α (tA t)| * (max L 0 * ((∫ y : E,
            ‖y‖ ∂(μ (tA t - τ)).toProbabilityMeasure.toMeasure) + R₀) + K) ≤
            max L 0 * (B₁ + R₀) + K := calc
          |α (tA t)| * (max L 0 * ((∫ y : E,
              ‖y‖ ∂(μ (tA t - τ)).toProbabilityMeasure.toMeasure) + R₀) + K)
            ≤ 1 * (max L 0 * (B₁ + R₀) + K) := mul_le_mul hα_abs
                (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hdelay_le t) le_rfl)
                  (le_max_right L 0)) le_rfl) (by positivity) zero_le_one
          _ = max L 0 * (B₁ + R₀) + K := one_mul _
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      rw [heq]
      have hp1 : ‖(χ_v a - χ_v b) • v_raw t a‖ ≤ M_st * (K * (B₁ + R₀)) * ‖a - b‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hχ_v_lip a b) ha_bnd (norm_nonneg _)
          (mul_nonneg hM_st_nn (norm_nonneg _))).trans_eq (by ring)
      have hp2 : ‖χ_v b • (v_raw t a - v_raw t b)‖ ≤ (max L 0 * (B₁ + R₀) + K) * ‖a - b‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hχ_v_nn b)]
        exact (mul_le_mul (hχ_v_le1 b) hdiff (norm_nonneg _) zero_le_one).trans_eq (by ring)
      exact (norm_add_le _ _).trans (by dsimp only [L_cut]; linarith)
    · push Not at hb
      have heq : v_cut t a - v_cut t b = (χ_v a - χ_v b) • v_raw t a := by
        simp only [v_cut, hχ_v_zero b hb.le, zero_smul, sub_zero]
      rw [heq, norm_smul, Real.norm_eq_abs]
      have h1 := mul_le_mul (hχ_v_lip a b) ha_bnd (norm_nonneg _)
        (mul_nonneg hM_st_nn (norm_nonneg _))
      have hpos : 0 ≤ (max L 0 * (B₁ + R₀) + K) * ‖a - b‖ := by positivity
      dsimp only [L_cut]; linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖v_cut t x - v_cut t y‖ ≤ L_cut * ‖x - y‖
  rcases le_or_gt ‖x‖ R₀ with hx | hx
  · exact hsplit x y hx
  · rcases le_or_gt ‖y‖ R₀ with hy | hy
    · simpa only [norm_sub_rev] using hsplit y x hy
    · dsimp only [v_cut]
      rw [hχ_v_zero x hx.le, hχ_v_zero y hy.le]
      simp only [zero_smul, sub_self, norm_zero]
      exact mul_nonneg hL_cut_nn (norm_nonneg _)

/-- Global characteristic transport flow representation on `[0, A]` for a weak `1`-Wasserstein
solution of `\eqref{kinetic}` with compactly supported continuous initial datum on `[-\tau, 0]`. -/
theorem exists_flow_of_isContinuumHKSol {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} {T : ℝ} {tseq : ℕ → ℝ} {αbar : ℝ} (hWF : IsWFWeight α T tseq αbar)
    {g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hg_cont : ContinuousOn g (Icc (-τ) 0))
    (hg_supp : HasBoundedHistorySupport (fun s ↦ (g s).toProbabilityMeasure) τ)
    (hμ : IsContinuumHKSol τ ψ α g μ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ s x, Φ s s x = x) ∧
      (∀ r s t x, Φ s t (Φ r s x) = Φ r t x) ∧
      (∀ s t, Continuous (Φ s t)) ∧
      (∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 A,
        (μ t).toProbabilityMeasure.toMeasure =
          (μ s).toProbabilityMeasure.toMeasure.map (Φ s t)) ∧
      (∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 A,
        (μ t).toProbabilityMeasure.toMeasure.support =
          Φ s t '' (μ s).toProbabilityMeasure.toMeasure.support) ∧
      (∀ s ∈ Icc 0 A, ∀ x₀ ∈ (μ s).toProbabilityMeasure.toMeasure.support, ∀ r ∈ Icc 0 A,
        HasDerivAt (fun u ↦ Φ s u x₀)
          (hkVelocity ψ α (μ (r - τ)).toProbabilityMeasure.toMeasure r (Φ s r x₀)) r) := by
  let E := EuclideanSpace ℝ (Fin d)
  let K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hψ_pos hψ_bdd
  obtain ⟨L, hL⟩ := hψ_lip
  obtain ⟨R_bnd, hR_bnd, hsupp⟩ :=
    apriori_support_subset_closedBall hτ hψ_pos hψ_bdd ⟨L, hL⟩ hWF hg_cont hg_supp hμ hA
  let tA : ℝ → ℝ := fun t ↦ (Set.projIcc 0 A hA t : ℝ)
  have htA_mem (t : ℝ) : tA t ∈ Icc 0 A := Subtype.coe_prop _
  have htA_eq (u : ℝ) (hu : u ∈ Icc 0 A) : tA u = u :=
    congrArg Subtype.val (Set.projIcc_of_mem hA hu)
  have htA_cont : Continuous tA := continuous_subtype_val.comp continuous_projIcc
  have hμ_neg := continuousOn_Ici_neg_delay hτ hg_cont hμ.1 hμ.2.1
  have hμ_tA_cont : Continuous fun t ↦ μ (tA t) :=
    hμ.2.1.comp_continuous htA_cont fun t ↦ (htA_mem t).1
  have hμ_delay_cont : Continuous fun t ↦ μ (tA t - τ) :=
    hμ_neg.comp_continuous (htA_cont.sub continuous_const) fun t ↦ by
      simp only [mem_Ici]; linarith [(htA_mem t).1]
  obtain ⟨B₁, hB₁, hdelay_le⟩ := delayed_first_moment_bddOn hA hμ_neg
  let αc : ℝ → ℝ := fun t ↦ α (tA t)
  have hαc_cont : Continuous αc :=
    hWF.continuousOn.comp_continuous htA_cont fun t ↦ (htA_mem t).1
  let v_raw : ℝ → E → E :=
    fun t x ↦ hkVelocity ψ α (μ (tA t - τ)).toProbabilityMeasure.toMeasure (tA t) x
  have hv_raw_cont : Continuous (Function.uncurry v_raw) := by
    refine ((hkVelocity_continuous hψ_pos hψ_bdd ⟨L, hL⟩ hαc_cont).comp
      ((hμ_delay_cont.comp continuous_fst).prodMk (continuous_fst.prodMk continuous_snd))).congr
      fun ⟨_, _⟩ ↦ rfl
  let χ_v : E → ℝ := fun x ↦ 1 - Real.smoothTransition (Real.sqrt (1 + ‖x‖ ^ 2) - (R_bnd + 1))
  obtain ⟨M_st, hM_st_nn, hχ_v_cd, hχ_v_nn, hχ_v_le1, hχ_v_one, hχ_v_zero, hχ_v_lip⟩ :=
    radialCutoff_props (d := d) R_bnd
  let v_cut : ℝ → E → E := fun t x ↦ χ_v x • v_raw t x
  have hv_cut_cont : Continuous (Function.uncurry v_cut) :=
    ((hχ_v_cd.continuous.comp continuous_snd).smul hv_raw_cont).congr fun _ ↦ rfl
  have hv_cut_lip := v_cut_lipschitzWith hA hR_bnd hB₁ hM_st_nn hψ_pos hψ_bdd hL hWF hdelay_le
    hχ_v_nn hχ_v_le1 hχ_v_zero hχ_v_lip
  have hv_cut_bdd : ∃ M, ∀ t : ℝ, ‖v_cut t 0‖ ≤ M := by
    refine ⟨K * (B₁ + (R_bnd + 2)), fun t ↦ ?_⟩
    rw [show v_cut t 0 = χ_v 0 • v_raw t 0 from rfl, norm_smul, Real.norm_of_nonneg (hχ_v_nn 0)]
    have hv0 : ‖v_raw t 0‖ ≤ K * (B₁ + (R_bnd + 2)) :=
      (hkVelocity_norm_le hψ_pos hψ_bdd (tA t)
        ⟨hWF.nonneg (htA_mem t).1, hWF.le_one (htA_mem t).1⟩ (μ (tA t - τ)) 0).trans
        (mul_le_mul_of_nonneg_left (by simp only [norm_zero, add_zero]; linarith [hdelay_le t])
          hK.le)
    calc χ_v 0 * ‖v_raw t 0‖
      _ ≤ 1 * (K * (B₁ + (R_bnd + 2))) :=
          mul_le_mul (hχ_v_le1 0) hv0 (norm_nonneg _) zero_le_one
      _ = K * (B₁ + (R_bnd + 2)) := one_mul _
  let Φ := ODE.nonautonomousFlow v_cut hv_cut_cont hv_cut_lip hv_cut_bdd
  have hceq_raw :=
    isContinuityEquation_of_isContinuumHKSol hτ hψ_pos hψ_bdd ⟨L, hL⟩ hWF hg_cont hμ hA
  let ν : ℝ → FiniteMeasure E := fun t ↦ (μ (tA t)).toProbabilityMeasure.toFiniteMeasure
  have hceq_raw' : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v_raw 0 A := by
    simpa only [ν, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using hceq_raw
  have hceq_cut : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v_cut 0 A := by
    refine hceq_raw'.congr hv_cut_cont.measurable (Eventually.of_forall fun t ht ↦ ?_)
    have ht_icc : t ∈ Icc 0 A := Ioo_subset_Icc_self ht
    have hteq : tA t = t := htA_eq t ht_icc
    have hmem : ∀ᵐ x ∂(ν t : Measure E), x ∈ (μ t).toProbabilityMeasure.toMeasure.support := by
      have hs := (μ t).toProbabilityMeasure.toMeasure.support_mem_ae
      change ∀ᵐ x ∂(μ t).toProbabilityMeasure.toMeasure,
        x ∈ (μ t).toProbabilityMeasure.toMeasure.support at hs
      simpa only [ν, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hteq] using hs
    filter_upwards [hmem] with x hx
    have h1 : χ_v x = 1 := hχ_v_one x (hsupp t ht_icc hx)
    dsimp only [v_cut, v_raw]
    rw [hteq, h1, one_smul]
  have hν_cont : ContinuousOn ν (Icc 0 A) :=
    (ProbabilityMeasure.toFiniteMeasure_continuous.comp
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp hμ_tA_cont)).continuousOn
  have hmap0 : ∀ t ∈ Icc 0 A,
      (μ t).toProbabilityMeasure.toMeasure = (μ 0).toProbabilityMeasure.toMeasure.map (Φ 0 t) :=
    fun t ht ↦ by
      have heq := MeasureTheory.eq_map_flow_of_isContinuityEquation hv_cut_cont hv_cut_lip
        (fun s x ↦ ODE.nonautonomousFlow_self v_cut hv_cut_cont hv_cut_lip hv_cut_bdd s x)
        (fun s x r ↦ ODE.hasDerivAt_nonautonomousFlow v_cut hv_cut_cont hv_cut_lip hv_cut_bdd s r x)
        hceq_cut hν_cont ht
      simpa only [ν, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        htA_eq 0 (left_mem_Icc.2 hA), htA_eq t ht] using heq
  have hmap_st : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 A,
      (μ t).toProbabilityMeasure.toMeasure =
        (μ s).toProbabilityMeasure.toMeasure.map (Φ s t) := fun s hs t ht ↦ by
    have hΦ_st :=
      (ODE.lipschitzWith_nonautonomousFlow v_cut hv_cut_cont hv_cut_lip hv_cut_bdd s t).continuous
    have hΦ_0s :=
      (ODE.lipschitzWith_nonautonomousFlow v_cut hv_cut_cont hv_cut_lip hv_cut_bdd 0 s).continuous
    have hfun : Φ 0 t = Φ s t ∘ Φ 0 s := funext fun x ↦
      (ODE.nonautonomousFlow_trans v_cut hv_cut_cont hv_cut_lip hv_cut_bdd 0 s t x).symm
    rw [hmap0 t ht, hmap0 s hs, Measure.map_map hΦ_st.measurable hΦ_0s.measurable, ← hfun]
  have hsupp_st : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 A,
      (μ t).toProbabilityMeasure.toMeasure.support =
        Φ s t '' (μ s).toProbabilityMeasure.toMeasure.support := fun s hs t ht ↦ by
    let e := ODE.nonautonomousFlowHomeomorph v_cut hv_cut_cont hv_cut_lip hv_cut_bdd s t
    change _ = e '' _; rw [hmap_st s hs t ht]
    exact Measure.support_map_homeomorph _ e
  refine ⟨Φ,
    fun s x ↦ ODE.nonautonomousFlow_self v_cut hv_cut_cont hv_cut_lip hv_cut_bdd s x,
    fun r s t x ↦ ODE.nonautonomousFlow_trans v_cut hv_cut_cont hv_cut_lip hv_cut_bdd r s t x,
    fun s t ↦
      (ODE.lipschitzWith_nonautonomousFlow v_cut hv_cut_cont hv_cut_lip hv_cut_bdd s t).continuous,
    hmap_st, hsupp_st, fun s hs x₀ hx₀ r hr ↦ ?_⟩
  have hmem_supp : Φ s r x₀ ∈ (μ r).toProbabilityMeasure.toMeasure.support := by
    rw [hsupp_st s hs r hr]; exact ⟨x₀, hx₀, rfl⟩
  have hχ_eq : χ_v (Φ s r x₀) = 1 := hχ_v_one _ (hsupp r hr hmem_supp)
  have hr_eq : tA r = r := htA_eq r hr
  have hd := ODE.hasDerivAt_nonautonomousFlow v_cut hv_cut_cont hv_cut_lip hv_cut_bdd s r x₀
  change HasDerivAt (fun u ↦ Φ s u x₀) (v_cut r (Φ s r x₀)) r at hd
  refine hd.congr_deriv ?_
  dsimp only [v_cut, v_raw]
  rw [hr_eq, hχ_eq, one_smul]

end ContinuityEquationAndFlow

end Papers.arxiv_2306_07658
