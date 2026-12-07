module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Jung, Georgy Noarov, Ramya
   Ramalingam, Aaron Roth, "Batch Multivalid Conformal Prediction", arXiv:2209.15145 (v1),
   https://arxiv.org/abs/2209.15145. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2209_15145.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pinball Loss Derivatives, Shifted Score CDF Envelopes, and Patch Progress Lemmas

This module formalizes the pinball loss progress and anti-progress inequalities, conditional
kernel bridges, expected pinball derivative formula, Lipschitz shifted score CDF envelope area
bounds, and region-patching pinball risk improvement from *Batch Multivalid Conformal Prediction*
(`arXiv:2209.15145v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_15145.integrable_pinballLoss`,
  `Papers.arxiv_2209_15145.integrable_fst_of_mem_Icc`,
  `Papers.arxiv_2209_15145.pinballRisk_patchModel_sub_eq`: integrability of pinball loss and
  exact conditional risk decomposition of $\mathrm{Patch}(f, B, \Delta)$.
* `Papers.arxiv_2209_15145.compProd_real_prod_univ`,
  `Papers.arxiv_2209_15145.cond_compProd_univ_eq`,
  `Papers.arxiv_2209_15145.isLipschitzShiftedScore_compProd`,
  `Papers.arxiv_2209_15145.exists_shift_quantile_compProd`: conditioning `μ𝒳 ⊗ₘ κ𝒮` on
  `B ×ˢ Set.univ`, $\rho$-Lipschitzness of joint shifted score CDFs, continuity, and existence of
  marginal quantile-consistent shifts.
* `Papers.arxiv_2209_15145.expected_pinballLoss_deriv`,
  `Papers.arxiv_2209_15145.hasDerivAt_expected_pinballLoss`,
  `Papers.arxiv_2209_15145.pinballRisk_add_const_sub_eq`: conditional derivative formula for
  expected pinball loss and fundamental integral identity for constant threshold shifts.
* `Papers.arxiv_2209_15145.upperLipschitzCDFEnvelope`,
  `Papers.arxiv_2209_15145.lowerLipschitzCDFEnvelope`,
  `Papers.arxiv_2209_15145.shiftedScoreCDF_integral_bounds`: upper and lower $\rho$-Lipschitz
  CDF envelopes and local area bounds.
* `Papers.arxiv_2209_15145.pinballRisk_shift_bounds`,
  `Papers.arxiv_2209_15145.pinballRisk_perturb_of_consistent_le`: progress and anti-progress
  bounds for global threshold shifts.
* `Papers.arxiv_2209_15145.pinballRisk_patchModel_le`,
  `Papers.arxiv_2209_15145.pinballRisk_patchModel_le_of_isMinOn`: pinball risk reduction from
  patching a miscalibrated region $B \subseteq \mathcal{X}$.

## Source correspondence

* Algorithmic Preliminaries (`main.tex`, lines 405--439):
  `lem:pinball-loss-change` (`pinballRisk_shift_bounds`, `pinballRisk_perturb_of_consistent_le`)
  and `lem:patch-pinball-loss-change` (`pinballRisk_patchModel_le`,
  `pinballRisk_patchModel_le_of_isMinOn`).
* Missing Details from Algorithmic Preliminaries (`main.tex`, lines 800--938) and
  `fig:lipschitz-distr-area-bound` (`tikz_multivalid_new.tex`):
  `lem:expected-pinball-derivative` (`expected_pinballLoss_deriv`,
  `hasDerivAt_expected_pinballLoss`), `pinballRisk_add_const_sub_eq`,
  `upperLipschitzCDFEnvelope`, `lowerLipschitzCDFEnvelope`, and `shiftedScoreCDF_integral_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_15145

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-! ### Integrability, risk bounds, and conditioning bridges -/

section IntegrabilityAndRiskBounds

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma pinballLoss_eq_max_sub (q τ s : ℝ) :
    ProbabilityTheory.pinballLoss q s τ = max 0 (τ - s) - q * (τ - s) := by
  rw [ProbabilityTheory.pinballLoss_apply, sub_eq_add_neg, ← max_neg_neg, neg_zero, neg_sub]
  ring

/-- Piecewise linear magnitude bound $|L_q(\tau, s)| \le (|q| + |1 - q|)(|\tau| + |s|)$ valid for
all $q, \tau, s \in \mathbb{R}$. -/
theorem abs_pinballLoss_le (q τ s : ℝ) :
    |ProbabilityTheory.pinballLoss q s τ| ≤ (|q| + |1 - q|) * (|τ| + |s|) := by
  have hsub : |τ - s| ≤ |τ| + |s| := (abs_sub τ s).trans (by linarith [abs_neg s])
  have hsub' : |s - τ| ≤ |τ| + |s| := by rw [abs_sub_comm]; exact hsub
  rw [ProbabilityTheory.pinballLoss_eq_ite]
  split_ifs with hlt
  · rw [abs_mul, mul_comm |1 - q|]
    calc |τ - s| * |1 - q|
        ≤ (|τ| + |s|) * |1 - q| := mul_le_mul_of_nonneg_right hsub (abs_nonneg _)
      _ ≤ (|τ| + |s|) * (|q| + |1 - q|) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)
      _ = (|q| + |1 - q|) * (|τ| + |s|) := mul_comm _ _
  · rw [abs_mul, mul_comm |q|]
    calc |s - τ| * |q|
        ≤ (|τ| + |s|) * |q| := mul_le_mul_of_nonneg_right hsub' (abs_nonneg q)
      _ ≤ (|τ| + |s|) * (|q| + |1 - q|) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
      _ = (|q| + |1 - q|) * (|τ| + |s|) := mul_comm _ _

/-- If $(x, s) \mapsto f(x)$ and $(x, s) \mapsto s$ are integrable under $\mathcal{S}$, then
$(x, s) \mapsto L_q(f(x), s)$ is integrable under $\mathcal{S}$. -/
theorem integrable_pinballLoss {𝒮 : Measure (𝒳 × ℝ)} (q : ℝ) {f : 𝒳 → ℝ}
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) 𝒮)
    (hs_int : Integrable Prod.snd 𝒮) :
    Integrable (fun p : 𝒳 × ℝ ↦ ProbabilityTheory.pinballLoss q p.2 (f p.1)) 𝒮 := by
  have hmeas : AEStronglyMeasurable
      (fun p : 𝒳 × ℝ ↦ ProbabilityTheory.pinballLoss q p.2 (f p.1)) 𝒮 :=
    (continuous_pinballLoss_pair q).comp_aestronglyMeasurable
      (hf_int.aestronglyMeasurable.prodMk hs_int.aestronglyMeasurable)
  have hdom : Integrable (fun p : 𝒳 × ℝ ↦ (|q| + |1 - q|) * (‖f p.1‖ + ‖p.2‖)) 𝒮 :=
    (hf_int.norm.add hs_int.norm).const_mul (|q| + |1 - q|)
  refine hdom.mono' hmeas (Eventually.of_forall fun p ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_pinballLoss_le q (f p.1) p.2

/-- A measurable predictor $f : \mathcal{X} \to [a, b]$ induces an integrable feature projection
$(x, s) \mapsto f(x)$ under any finite measure $\mathcal{S}$. -/
theorem integrable_fst_of_mem_Icc {𝒮 : Measure (𝒳 × ℝ)} [IsFiniteMeasure 𝒮]
    {f : 𝒳 → ℝ} {a b : ℝ} (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc a b) :
    Integrable (fun p : 𝒳 × ℝ ↦ f p.1) 𝒮 :=
  Integrable.of_mem_Icc a b (hf.comp measurable_fst).aemeasurable
    (Eventually.of_forall fun p ↦ hf_mem p.1)

/-- If scores lie in $[0, 1]$ almost surely under a finite measure $\mathcal{S}$, then the score
coordinate `Prod.snd` is integrable under $\mathcal{S}$. -/
theorem integrable_snd_of_supp_Icc {𝒮 : Measure (𝒳 × ℝ)} [IsFiniteMeasure 𝒮]
    (hsupp : 𝒮 (Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ) = 0) :
    Integrable Prod.snd 𝒮 := by
  have hae : ∀ᵐ p ∂𝒮, p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) hsupp
    exact ⟨trivial, hp⟩
  exact Integrable.of_mem_Icc 0 1 measurable_snd.aemeasurable hae

/-- Expected pinball loss $PB^{\mathcal{S}}_q(f)$ is nonnegative whenever $q \in [0, 1]$. -/
theorem pinballRisk_nonneg (𝒮 : Measure (𝒳 × ℝ)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : 𝒳 → ℝ) :
    0 ≤ pinballRisk 𝒮 q f := by
  rw [pinballRisk_def]
  exact integral_nonneg fun p ↦ ProbabilityTheory.pinballLoss_nonneg ⟨hq0, hq1⟩ p.2 (f p.1)

/-- Expected pinball loss $PB^{\mathcal{S}}_q(f)$ is at most $1$ under a probability measure
$\mathcal{S}$ supported on $\mathcal{X} \times [0, 1]$ when $q \in [0, 1]$ and
$f : \mathcal{X} \to [0, 1]$. -/
theorem pinballRisk_le_one {𝒮 : Measure (𝒳 × ℝ)} [IsProbabilityMeasure 𝒮]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : 𝒳 → ℝ}
    (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hsupp : 𝒮 (Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ) = 0) :
    pinballRisk 𝒮 q f ≤ 1 := by
  rw [pinballRisk_def]
  by_cases hint : Integrable (fun p : 𝒳 × ℝ ↦ ProbabilityTheory.pinballLoss q p.2 (f p.1)) 𝒮
  · have hae : ∀ᵐ p ∂𝒮, ProbabilityTheory.pinballLoss q p.2 (f p.1) ≤ 1 := by
      have hs : ∀ᵐ p ∂𝒮, p.2 ∈ Set.Icc (0 : ℝ) 1 := by
        rw [ae_iff]
        exact measure_mono_null (fun _ hp ↦ Set.mem_prod.mpr ⟨trivial, hp⟩) hsupp
      filter_upwards [hs] with p hp
      exact pinballLoss_le_one hq0 hq1 (hf_mem p.1).1 (hf_mem p.1).2 hp.1 hp.2
    calc ∫ p, ProbabilityTheory.pinballLoss q p.2 (f p.1) ∂𝒮
        ≤ ∫ _, (1 : ℝ) ∂𝒮 := integral_mono_ae hint (integrable_const 1) hae
      _ = 1 := by simp
  · rw [integral_undef hint]
    exact zero_le_one

/-- Exact conditional risk decomposition of $\mathrm{Patch}(f, B, \Delta)$:
$PB^{\mathcal{S}}_q(\mathrm{Patch}(f, B, \Delta)) - PB^{\mathcal{S}}_q(f) =
\mathcal{S}(x \in B) \cdot (PB^{\mathcal{S}|B}_q(f + \Delta) - PB^{\mathcal{S}|B}_q(f))$. -/
theorem pinballRisk_patchModel_sub_eq {𝒮 : Measure (𝒳 × ℝ)} [IsFiniteMeasure 𝒮]
    (q : ℝ) {f : 𝒳 → ℝ} {B : Set 𝒳} (hB : MeasurableSet B) (Δ : ℝ)
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) 𝒮)
    (hs_int : Integrable Prod.snd 𝒮) :
    pinballRisk 𝒮 q (patchModel f B Δ) - pinballRisk 𝒮 q f =
      𝒮.real (B ×ˢ Set.univ) *
        (pinballRisk (𝒮[|B ×ˢ Set.univ]) q (fun x ↦ f x + Δ) -
          pinballRisk (𝒮[|B ×ˢ Set.univ]) q f) := by
  let B_univ : Set (𝒳 × ℝ) := B ×ˢ Set.univ
  have hBu : MeasurableSet B_univ := hB.prod MeasurableSet.univ
  have hind_int : Integrable (fun p : 𝒳 × ℝ ↦ B.indicator (fun _ ↦ Δ) p.1) 𝒮 := by
    have hm : Measurable (fun p : 𝒳 × ℝ ↦ B.indicator (fun _ ↦ Δ) p.1) :=
      (measurable_const.indicator hB).comp measurable_fst
    refine Integrable.of_bound hm.aestronglyMeasurable |Δ| (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p.1 ∈ B <;> simp [hp]
  have hpatch_int : Integrable (fun p : 𝒳 × ℝ ↦ patchModel f B Δ p.1) 𝒮 :=
    (hf_int.add hind_int).congr (Eventually.of_forall fun p ↦ (patchModel_apply f B Δ p.1).symm)
  have hshift_int : Integrable (fun p : 𝒳 × ℝ ↦ (fun x ↦ f x + Δ) p.1) 𝒮 :=
    (hf_int.add (integrable_const Δ)).congr (Eventually.of_forall fun _ ↦ rfl)
  have hL_patch := integrable_pinballLoss q hpatch_int hs_int
  have hL_f := integrable_pinballLoss q hf_int hs_int
  have hL_shift := integrable_pinballLoss q (f := fun x ↦ f x + Δ) hshift_int hs_int
  rw [pinballRisk_def, pinballRisk_def, ← integral_sub hL_patch hL_f]
  have heq_ind : (fun p : 𝒳 × ℝ ↦ ProbabilityTheory.pinballLoss q p.2 (patchModel f B Δ p.1) -
        ProbabilityTheory.pinballLoss q p.2 (f p.1)) =
      B_univ.indicator (fun p : 𝒳 × ℝ ↦ ProbabilityTheory.pinballLoss q p.2 (f p.1 + Δ) -
        ProbabilityTheory.pinballLoss q p.2 (f p.1)) := by
    ext ⟨x, s⟩
    by_cases hx : x ∈ B <;> simp [B_univ, hx]
  rw [heq_ind, integral_indicator hBu]
  by_cases h0 : 𝒮 B_univ = 0
  · dsimp only [B_univ] at h0 ⊢
    simp [Measure.restrict_eq_zero.mpr h0, Measure.real, h0]
  · have hinv_ne_top : (𝒮 B_univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr h0
    have hL_shift_c :
        Integrable (fun p : 𝒳 × ℝ ↦ ProbabilityTheory.pinballLoss q p.2 (f p.1 + Δ))
          (𝒮[|B_univ]) :=
      hL_shift.restrict.smul_measure hinv_ne_top
    have hL_f_c :
        Integrable (fun p : 𝒳 × ℝ ↦ ProbabilityTheory.pinballLoss q p.2 (f p.1)) (𝒮[|B_univ]) :=
      hL_f.restrict.smul_measure hinv_ne_top
    rw [pinballRisk_def, pinballRisk_def, ← integral_sub hL_shift_c hL_f_c]
    change ∫ p in B_univ,
        (ProbabilityTheory.pinballLoss q p.2 (f p.1 + Δ) -
          ProbabilityTheory.pinballLoss q p.2 (f p.1)) ∂𝒮 =
      𝒮.real B_univ * ∫ p,
        (ProbabilityTheory.pinballLoss q p.2 (f p.1 + Δ) -
          ProbabilityTheory.pinballLoss q p.2 (f p.1)) ∂((𝒮 B_univ)⁻¹ • 𝒮.restrict B_univ)
    rw [integral_smul_measure, smul_eq_mul, ← mul_assoc, Measure.real, ENNReal.toReal_inv,
      mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top 𝒮 B_univ⟩), one_mul]

end IntegrabilityAndRiskBounds

/-! ### Product-kernel conditioning, Lipschitz shifted CDFs, and shift quantiles -/

section KernelConditioningAndQuantiles

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Under a Markov score kernel $\kappa_{\mathcal{S}}$, the joint event $B \times \mathbb{R}$ has
measure $\mu_{\mathcal{X}}(B)$. -/
theorem compProd_prod_univ (μ𝒳 : Measure 𝒳) [SFinite μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] {B : Set 𝒳} (hB : MeasurableSet B) :
    (μ𝒳 ⊗ₘ κ𝒮) (B ×ˢ (Set.univ : Set ℝ)) = μ𝒳 B := by
  rw [Measure.compProd_apply_prod hB MeasurableSet.univ]
  simp

/-- Real-valued probability of $B \times \mathbb{R}$ under $\mu_{\mathcal{X}} \otimes_m \kappa$. -/
theorem compProd_real_prod_univ (μ𝒳 : Measure 𝒳) [SFinite μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] {B : Set 𝒳} (hB : MeasurableSet B) :
    (μ𝒳 ⊗ₘ κ𝒮).real (B ×ˢ (Set.univ : Set ℝ)) = μ𝒳.real B := by
  simp [Measure.real, compProd_prod_univ μ𝒳 κ𝒮 hB]

/-- Conditioning $\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}}$ on $B \times \mathbb{R}$
commutes with composition-product:
$(\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}})[|B \times \mathbb{R}] =
(\mu_{\mathcal{X}}[|B]) \otimes_m \kappa_{\mathcal{S}}$. -/
theorem cond_compProd_univ_eq (μ𝒳 : Measure 𝒳) [IsFiniteMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] {B : Set 𝒳} (hB : MeasurableSet B) :
    (μ𝒳 ⊗ₘ κ𝒮)[|B ×ˢ (Set.univ : Set ℝ)] = (μ𝒳[|B]) ⊗ₘ κ𝒮 := by
  have hBu : MeasurableSet (B ×ˢ (Set.univ : Set ℝ)) := hB.prod MeasurableSet.univ
  have hm_prod := compProd_prod_univ μ𝒳 κ𝒮 hB
  by_cases h0 : μ𝒳 B = 0
  · have h0' : (μ𝒳 ⊗ₘ κ𝒮) (B ×ˢ (Set.univ : Set ℝ)) = 0 := hm_prod.trans h0
    rw [cond_eq_zero_of_meas_eq_zero h0', cond_eq_zero_of_meas_eq_zero h0,
      Measure.compProd_zero_left]
  · let _ : IsProbabilityMeasure (μ𝒳[|B]) := cond_isProbabilityMeasure h0
    ext E hE
    rw [ProbabilityTheory.cond_apply hBu, hm_prod, Measure.compProd_apply (hBu.inter hE),
      Measure.compProd_apply hE]
    change (μ𝒳 B)⁻¹ * ∫⁻ x, κ𝒮 x (Prod.mk x ⁻¹' ((B ×ˢ Set.univ) ∩ E)) ∂μ𝒳 =
      ∫⁻ x, κ𝒮 x (Prod.mk x ⁻¹' E) ∂((μ𝒳 B)⁻¹ • μ𝒳.restrict B)
    rw [lintegral_smul_measure, ← lintegral_indicator hB]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B
    · have hpre : Prod.mk x ⁻¹' ((B ×ˢ (Set.univ : Set ℝ)) ∩ E) = Prod.mk x ⁻¹' E := by
        ext s; simp [hx]
      simp [hx, hpre]
    · have hpre : Prod.mk x ⁻¹' ((B ×ˢ (Set.univ : Set ℝ)) ∩ E) = ∅ := by
        ext s; simp [hx]
      simp [hx, hpre]

/-- Under a continuous unit-interval score kernel $\kappa_{\mathcal{S}}$, scores lie in $[0, 1]$
almost surely under $\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}}$. -/
theorem supp_Icc_compProd (μ𝒳 : Measure 𝒳) [SFinite μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsSFiniteKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮) :
    (μ𝒳 ⊗ₘ κ𝒮) (Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
  rw [Measure.compProd_apply_prod MeasurableSet.univ measurableSet_Icc.compl]
  simp [hcont.supp_Icc]

private lemma compProd_real_le_eq_integral (μ𝒳 : Measure 𝒳) [IsFiniteMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] {g : 𝒳 → ℝ} (hg : Measurable g) :
    (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ g p.1} =
      ∫ x, (κ𝒮 x).real (Set.Iic (g x)) ∂μ𝒳 := by
  have hE : MeasurableSet {p : 𝒳 × ℝ | p.2 ≤ g p.1} :=
    measurableSet_le measurable_snd (hg.comp measurable_fst)
  have hm : Measurable (fun x : 𝒳 ↦ κ𝒮 x (Prod.mk x ⁻¹' {p : 𝒳 × ℝ | p.2 ≤ g p.1})) :=
    Kernel.measurable_kernel_prodMk_left hE
  rw [Measure.real, Measure.compProd_apply hE,
    ← integral_toReal hm.aemeasurable (Eventually.of_forall fun x ↦ measure_lt_top (κ𝒮 x) _)]
  rfl

private lemma integrable_condCDF_compProd (μ𝒳 : Measure 𝒳) [IsFiniteMeasure μ𝒳]
    (κ𝒮 : Kernel 𝒳 ℝ) [IsMarkovKernel κ𝒮] {g : 𝒳 → ℝ} (hg : Measurable g) :
    Integrable (fun x : 𝒳 ↦ (κ𝒮 x).real (Set.Iic (g x))) μ𝒳 := by
  have hE : MeasurableSet {p : 𝒳 × ℝ | p.2 ≤ g p.1} :=
    measurableSet_le measurable_snd (hg.comp measurable_fst)
  have hm : Measurable (fun x : 𝒳 ↦ (κ𝒮 x).real (Set.Iic (g x))) :=
    ENNReal.measurable_toReal.comp (Kernel.measurable_kernel_prodMk_left hE)
  refine Integrable.of_mem_Icc 0 1 hm.aemeasurable (Eventually.of_forall fun x ↦ ?_)
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Any $\rho$-Lipschitz continuous $[0, 1]$ score kernel over a probability space satisfies
$1 \le \rho$. -/
theorem one_le_of_isLipschitzScoreKernel (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ) :
    1 ≤ ρ := by
  have hne : (Set.univ : Set 𝒳).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have h1 : μ𝒳 Set.univ = 1 := measure_univ
    rw [hemp, measure_empty] at h1
    exact zero_ne_one h1
  rcases hne with ⟨x, _⟩
  let _ : NullSingletonClass (κ𝒮 x) := hcont.nullSingleton x
  exact one_le_of_isLipschitzCondScore (hcont.supp_Icc x) (isLipschitzScoreKernel_iff.mp hL x)

/-- Integrating $\rho$-Lipschitz conditional score CDFs over $x \sim \mu_{\mathcal{X}}$ yields
$\rho$-Lipschitz shifted score CDFs on $\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}}$. -/
theorem isLipschitzShiftedScore_compProd (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ) :
    IsLipschitzShiftedScore (μ𝒳 ⊗ₘ κ𝒮) ρ := by
  rw [isLipschitzShiftedScore_iff]
  intro f hf τ τ' hτ
  have hfτ : Measurable (fun x ↦ f x + τ) := hf.add_const τ
  have hfτ' : Measurable (fun x ↦ f x + τ') := hf.add_const τ'
  rw [compProd_real_le_eq_integral μ𝒳 κ𝒮 hfτ', compProd_real_le_eq_integral μ𝒳 κ𝒮 hfτ,
    ← integral_sub (integrable_condCDF_compProd μ𝒳 κ𝒮 hfτ')
      (integrable_condCDF_compProd μ𝒳 κ𝒮 hfτ)]
  calc ∫ x, ((κ𝒮 x).real (Set.Iic (f x + τ')) - (κ𝒮 x).real (Set.Iic (f x + τ))) ∂μ𝒳
      ≤ ∫ _, (ρ * (τ' - τ)) ∂μ𝒳 := by
        refine integral_mono_ae
          ((integrable_condCDF_compProd μ𝒳 κ𝒮 hfτ').sub (integrable_condCDF_compProd μ𝒳 κ𝒮 hfτ))
          (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
        let _ : NullSingletonClass (κ𝒮 x) := hcont.nullSingleton x
        simpa [add_sub_add_left_eq_sub] using isLipschitzCondScore_all_real (hcont.supp_Icc x)
          (isLipschitzScoreKernel_iff.mp hL x) (a := f x + τ) (b := f x + τ') (by linarith)
    _ = ρ * (τ' - τ) := by simp

/-- Graph fibers $\{(x, s) \mid s = g(x)\}$ have measure zero under
$\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}}$ when $\kappa_{\mathcal{S}}$ has atomless
conditional distributions. -/
theorem nullSingleton_fiber_compProd (μ𝒳 : Measure 𝒳) [SFinite μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsSFiniteKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {g : 𝒳 → ℝ} (hg : Measurable g) :
    (μ𝒳 ⊗ₘ κ𝒮) {p : 𝒳 × ℝ | p.2 = g p.1} = 0 := by
  have hE : MeasurableSet {p : 𝒳 × ℝ | p.2 = g p.1} :=
    measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)
  rw [Measure.compProd_apply hE]
  have hzero : ∀ x : 𝒳, κ𝒮 x (Prod.mk x ⁻¹' {p : 𝒳 × ℝ | p.2 = g p.1}) = 0 := by
    intro x
    let _ : NullSingletonClass (κ𝒮 x) := hcont.nullSingleton x
    have hpre : Prod.mk x ⁻¹' {p : 𝒳 × ℝ | p.2 = g p.1} = {g x} := rfl
    rw [hpre]
    exact measure_singleton (g x)
  simp_rw [hzero]
  simp

/-- Strict and weak sublevel score probabilities coincide under an atomless score kernel. -/
theorem compProd_real_lt_eq_le (μ𝒳 : Measure 𝒳) [IsFiniteMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {g : 𝒳 → ℝ} (hg : Measurable g) :
    (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 < g p.1} =
      (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ g p.1} := by
  have hunion : {p : 𝒳 × ℝ | p.2 ≤ g p.1} =
      {p : 𝒳 × ℝ | p.2 < g p.1} ∪ {p : 𝒳 × ℝ | p.2 = g p.1} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_iff_lt_or_eq
  have hmeas_eq : (μ𝒳 ⊗ₘ κ𝒮) {p : 𝒳 × ℝ | p.2 < g p.1} =
      (μ𝒳 ⊗ₘ κ𝒮) {p : 𝒳 × ℝ | p.2 ≤ g p.1} := by
    rw [hunion]
    refine le_antisymm (measure_mono Set.subset_union_left) ?_
    exact (measure_union_le _ _).trans (by rw [nullSingleton_fiber_compProd μ𝒳 hcont hg, add_zero])
  simp [Measure.real, hmeas_eq]

/-- Two-sided Lipschitz inequality $|H(\tau') - H(\tau)| \le \rho |\tau' - \tau|$ for a joint
distribution $\mathcal{S}$ satisfying `IsLipschitzShiftedScore 𝒮 ρ`. -/
theorem abs_shiftedScoreCDF_sub_le {𝒮 : Measure (𝒳 × ℝ)} [IsFiniteMeasure 𝒮]
    {ρ : ℝ} (hL : IsLipschitzShiftedScore 𝒮 ρ) {f : 𝒳 → ℝ} (hf : Measurable f)
    (τ τ' : ℝ) :
    |𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ'} - 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}| ≤
      ρ * |τ' - τ| := by
  rcases le_total τ τ' with hle | hle
  · have hmono : 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ} ≤
        𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ'} :=
      measureReal_mono (fun p hp ↦ by dsimp at hp ⊢; linarith) (measure_ne_top 𝒮 _)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact isLipschitzShiftedScore_iff.mp hL hf hle
  · have hmono : 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ'} ≤
        𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ} :=
      measureReal_mono (fun p hp ↦ by dsimp at hp ⊢; linarith) (measure_ne_top 𝒮 _)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact isLipschitzShiftedScore_iff.mp hL hf hle

/-- Continuity of the shifted score CDF $\tau \mapsto \mathcal{S}(s \le f(x) + \tau)$ for any
finite measure $\mathcal{S}$ with $\rho$-Lipschitz shifted score CDF. -/
theorem continuous_shiftedScoreCDF_of_isLipschitzShiftedScore
    {𝒮 : Measure (𝒳 × ℝ)} [IsFiniteMeasure 𝒮]
    {ρ : ℝ} (hL : IsLipschitzShiftedScore 𝒮 ρ) {f : 𝒳 → ℝ} (hf : Measurable f) :
    Continuous (fun τ : ℝ ↦ 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}) := by
  rw [Metric.continuous_iff]
  intro τ ε hε
  have hρ0 : 0 ≤ ρ := by
    have h1 := abs_shiftedScoreCDF_sub_le hL hf 0 1
    have h0 := abs_nonneg (𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + 1} -
      𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + 0})
    have hsub : |(1 : ℝ) - 0| = 1 := by norm_num
    rw [hsub, mul_one] at h1
    exact h0.trans h1
  refine ⟨ε / (ρ + 1), div_pos hε (by linarith), fun τ' hτ' ↦ ?_⟩
  rw [Real.dist_eq] at hτ' ⊢
  calc |𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ'} - 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}|
      ≤ ρ * |τ' - τ| := abs_shiftedScoreCDF_sub_le hL hf τ τ'
    _ ≤ (ρ + 1) * |τ' - τ| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (ρ + 1) * (ε / (ρ + 1)) :=
        mul_lt_mul_of_pos_left hτ' (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Continuity of the shifted score CDF
$\tau \mapsto (\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}})(s \le f(x) + \tau)$ under any
continuous unit-interval score kernel $\kappa_{\mathcal{S}}$ (without requiring Lipschitzness). -/
theorem continuous_shiftedScoreCDF (μ𝒳 : Measure 𝒳) [IsFiniteMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {f : 𝒳 → ℝ} (hf : Measurable f) :
    Continuous (fun τ : ℝ ↦ (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}) := by
  have heq : (fun τ : ℝ ↦ (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}) =
      fun τ : ℝ ↦ ∫ x, (κ𝒮 x).real (Set.Iic (f x + τ)) ∂μ𝒳 := by
    ext τ
    exact compProd_real_le_eq_integral μ𝒳 κ𝒮 (hf.add_const τ)
  rw [heq, continuous_iff_continuousAt]
  intro τ₀
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun τ ↦
      (integrable_condCDF_compProd μ𝒳 κ𝒮 (hf.add_const τ)).aestronglyMeasurable)
    ⟨1, Eventually.of_forall fun τ ↦ Eventually.of_forall fun x ↦ ?_⟩
    (Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  · let _ : NullSingletonClass (κ𝒮 x) := hcont.nullSingleton x
    have hc : Continuous (fun τ : ℝ ↦ (κ𝒮 x).real (Set.Iic (f x + τ))) := by
      have hcdf_eq : (fun τ : ℝ ↦ (κ𝒮 x).real (Set.Iic (f x + τ))) =
          fun τ : ℝ ↦ ProbabilityTheory.cdf (κ𝒮 x) (f x + τ) := by
        ext τ
        exact (ProbabilityTheory.cdf_eq_real (κ𝒮 x) (f x + τ)).symm
      rw [hcdf_eq]
      exact (Measure.continuous_cdf_of_noAtoms (κ𝒮 x)).comp (by fun_prop)
    exact hc.continuousAt

private lemma tendsto_shiftedScoreCDF_atBot (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {f : 𝒳 → ℝ} (hf : Measurable f) :
    Tendsto (fun τ : ℝ ↦ (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}) atBot (𝓝 0) := by
  have heq : (fun τ : ℝ ↦ (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}) =
      fun τ : ℝ ↦ ∫ x, (κ𝒮 x).real (Set.Iic (f x + τ)) ∂μ𝒳 := by
    ext τ
    exact compProd_real_le_eq_integral μ𝒳 κ𝒮 (hf.add_const τ)
  have h0 : (0 : ℝ) = ∫ _ : 𝒳, (0 : ℝ) ∂μ𝒳 := by simp
  rw [heq, h0]
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun τ ↦
      (integrable_condCDF_compProd μ𝒳 κ𝒮 (hf.add_const τ)).aestronglyMeasurable)
    ⟨1, Eventually.of_forall fun τ ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩
    (Eventually.of_forall fun x ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-f x)] with τ hτ
  let _ : NullSingletonClass (κ𝒮 x) := hcont.nullSingleton x
  exact (unit_score_Iic_of_le_zero (hcont.supp_Icc x) (by linarith)).symm

private lemma tendsto_shiftedScoreCDF_atTop (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {f : 𝒳 → ℝ} (hf : Measurable f) :
    Tendsto (fun τ : ℝ ↦ (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}) atTop (𝓝 1) := by
  have heq : (fun τ : ℝ ↦ (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}) =
      fun τ : ℝ ↦ ∫ x, (κ𝒮 x).real (Set.Iic (f x + τ)) ∂μ𝒳 := by
    ext τ
    exact compProd_real_le_eq_integral μ𝒳 κ𝒮 (hf.add_const τ)
  have h1 : (1 : ℝ) = ∫ _ : 𝒳, (1 : ℝ) ∂μ𝒳 := by simp
  rw [heq, h1]
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun τ ↦
      (integrable_condCDF_compProd μ𝒳 κ𝒮 (hf.add_const τ)).aestronglyMeasurable)
    ⟨1, Eventually.of_forall fun τ ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩
    (Eventually.of_forall fun x ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 - f x)] with τ hτ
  exact (unit_score_Iic_of_one_le (hcont.supp_Icc x) (by linarith)).symm

/-- For any bounded measurable predictor $f : \mathcal{X} \to [a, b]$ and $q \in [0, 1]$ under a
continuous $[0, 1]$ score kernel, there exists a shift $\Delta \in [-b, 1 - a]$ making $f + \Delta$
marginally $q$-quantile consistent. -/
theorem exists_shift_quantile_compProd (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : 𝒳 → ℝ} (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc a b) :
    ∃ Δ ∈ Set.Icc (-b) (1 - a),
      IsMarginalQuantileConsistent (μ𝒳 ⊗ₘ κ𝒮) q (fun x ↦ f x + Δ) := by
  have hne : (Set.univ : Set 𝒳).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have h1 : μ𝒳 Set.univ = 1 := measure_univ
    rw [hemp, measure_empty] at h1
    exact zero_ne_one h1
  rcases hne with ⟨x₀, _⟩
  have hab : -b ≤ 1 - a := by linarith [(hf_mem x₀).1, (hf_mem x₀).2]
  let H : ℝ → ℝ := fun τ ↦ (μ𝒳 ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}
  have hH_lo : H (-b) = 0 := by
    dsimp [H]
    rw [compProd_real_le_eq_integral μ𝒳 κ𝒮 (hf.add_const (-b))]
    have h0 : ∀ x : 𝒳, (κ𝒮 x).real (Set.Iic (f x + -b)) = 0 := fun x ↦ by
      let _ : NullSingletonClass (κ𝒮 x) := hcont.nullSingleton x
      exact unit_score_Iic_of_le_zero (hcont.supp_Icc x) (by linarith [(hf_mem x).2])
    simp [h0]
  have hH_hi : H (1 - a) = 1 := by
    dsimp [H]
    rw [compProd_real_le_eq_integral μ𝒳 κ𝒮 (hf.add_const (1 - a))]
    have h1 : ∀ x : 𝒳, (κ𝒮 x).real (Set.Iic (f x + (1 - a))) = 1 := fun x ↦
      unit_score_Iic_of_one_le (hcont.supp_Icc x) (by linarith [(hf_mem x).1])
    simp [h1]
  have hmem : q ∈ Set.Icc (H (-b)) (H (1 - a)) := by
    rw [hH_lo, hH_hi]; exact ⟨hq0, hq1⟩
  rcases intermediate_value_Icc hab (continuous_shiftedScoreCDF μ𝒳 hcont hf).continuousOn hmem with
    ⟨Δ, hΔ_mem, hΔ_eq⟩
  exact ⟨Δ, hΔ_mem, isMarginalQuantileConsistent_iff.mpr hΔ_eq⟩

/-- Unit-interval specialization: for measurable $f : \mathcal{X} \to [0, 1]$ and $q \in [0, 1]$,
there exists $\Delta \in [-1, 1]$ making $f + \Delta$ marginally $q$-quantile consistent. -/
theorem exists_shift_quantile_compProd_unit (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : 𝒳 → ℝ} (hf : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ Δ ∈ Set.Icc (-1 : ℝ) 1,
      IsMarginalQuantileConsistent (μ𝒳 ⊗ₘ κ𝒮) q (fun x ↦ f x + Δ) := by
  simpa using exists_shift_quantile_compProd μ𝒳 hcont hq0 hq1 hf hf_mem

/-- Constant-predictor specialization: for any $q \in [0, 1]$, there exists a constant threshold
$v' \in [0, 1]$ that is a marginal $q$-quantile of
$\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}}$. -/
theorem exists_const_quantile_compProd (μ𝒳 : Measure 𝒳) [IsProbabilityMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ v' ∈ Set.Icc (0 : ℝ) 1,
      IsMarginalQuantileConsistent (μ𝒳 ⊗ₘ κ𝒮) q (fun _ ↦ v') := by
  rcases exists_shift_quantile_compProd μ𝒳 hcont hq0 hq1
      (f := fun _ : 𝒳 ↦ (0 : ℝ)) measurable_const (fun _ ↦ ⟨le_rfl, le_rfl⟩) with
    ⟨v', hv', hcons⟩
  refine ⟨v', ?_, ?_⟩
  · simpa using hv'
  · simpa using hcons

/-- Conditional $\rho$-Lipschitz shifted score CDF on $(\mu_{\mathcal{X}} \otimes_m \kappa)[|B]$
for any measurable positive-probability feature region $B$. -/
theorem isLipschitzShiftedScore_cond_compProd (μ𝒳 : Measure 𝒳) [IsFiniteMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ)
    {B : Set 𝒳} (hB : MeasurableSet B) (hB0 : μ𝒳 B ≠ 0) :
    IsLipschitzShiftedScore ((μ𝒳 ⊗ₘ κ𝒮)[|B ×ˢ Set.univ]) ρ := by
  rw [cond_compProd_univ_eq μ𝒳 κ𝒮 hB]
  let _ : IsProbabilityMeasure (μ𝒳[|B]) := cond_isProbabilityMeasure hB0
  exact isLipschitzShiftedScore_compProd (μ𝒳[|B]) hcont hL

/-- Existence of a conditional quantile-consistent shift $\Delta \in [-b, 1 - a]$ on
$(\mu_{\mathcal{X}} \otimes_m \kappa_{\mathcal{S}})[|B \times \mathbb{R}]$ whenever $f$ takes
values in $[a, b]$ on $B$. -/
theorem exists_shift_quantile_cond_compProd (μ𝒳 : Measure 𝒳) [IsFiniteMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {B : Set 𝒳} (hB : MeasurableSet B) (hB0 : μ𝒳 B ≠ 0)
    {f : 𝒳 → ℝ} (hf : Measurable f) (hf_mem : ∀ x ∈ B, f x ∈ Set.Icc a b) :
    ∃ Δ ∈ Set.Icc (-b) (1 - a),
      IsMarginalQuantileConsistent ((μ𝒳 ⊗ₘ κ𝒮)[|B ×ˢ Set.univ]) q (fun x ↦ f x + Δ) := by
  classical
  have hB_ne : B.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    exact hB0 (hemp ▸ measure_empty)
  rcases hB_ne with ⟨x₀, hx₀⟩
  let g : 𝒳 → ℝ := fun x ↦ if x ∈ B then f x else a
  have hg_meas : Measurable g := Measurable.ite hB hf measurable_const
  have hg_mem : ∀ x : 𝒳, g x ∈ Set.Icc a b := by
    intro x
    by_cases hx : x ∈ B
    · simpa [g, hx] using hf_mem x hx
    · simp only [g, hx, ↓reduceIte, Set.mem_Icc, le_rfl, true_and]
      exact (hf_mem x₀ hx₀).1.trans (hf_mem x₀ hx₀).2
  let _ : IsProbabilityMeasure (μ𝒳[|B]) := cond_isProbabilityMeasure hB0
  rcases exists_shift_quantile_compProd (μ𝒳[|B]) hcont hq0 hq1 hg_meas hg_mem with
    ⟨Δ, hΔ_mem, hΔ_cons⟩
  refine ⟨Δ, hΔ_mem, ?_⟩
  rw [cond_compProd_univ_eq μ𝒳 κ𝒮 hB, isMarginalQuantileConsistent_iff]
  rw [isMarginalQuantileConsistent_iff] at hΔ_cons
  rw [compProd_real_le_eq_integral (μ𝒳[|B]) κ𝒮 (hf.add_const Δ)]
  rw [compProd_real_le_eq_integral (μ𝒳[|B]) κ𝒮 (hg_meas.add_const Δ)] at hΔ_cons
  rw [← hΔ_cons]
  refine integral_congr_ae ?_
  filter_upwards [ae_cond_mem hB] with x hx
  simp [g, hx]

end KernelConditioningAndQuantiles

/-! ### Conditional pinball derivative and fundamental shift integral identity -/

section DerivativeAndShiftIntegral

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma hasDerivAt_pinballLoss_shift {q u τ s : ℝ} (hne : s ≠ u + τ) :
    HasDerivAt (fun t : ℝ ↦ ProbabilityTheory.pinballLoss q s (u + t))
      ((Set.Iic (u + τ)).indicator (fun _ ↦ (1 : ℝ)) s - q) τ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : s ≤ u + τ := hlt.le
    rw [Set.indicator_of_mem hle]
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 - q) * (u + t - s)) (1 - q) τ := by
      simpa using (((hasDerivAt_id τ).const_add u).sub_const s).const_mul (1 - q)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (sub_lt_iff_lt_add'.mpr hlt)] with t ht
    have hst : s < u + t := by linarith [Set.mem_Ioi.mp ht]
    rw [ProbabilityTheory.pinballLoss_eq_ite, ite_eq_left hst]
  · have hnle : s ∉ Set.Iic (u + τ) := not_le.mpr hgt
    rw [Set.indicator_of_notMem hnle, zero_sub]
    have hlin : HasDerivAt (fun t : ℝ ↦ q * (s - (u + t))) (-q) τ := by
      simpa using ((hasDerivAt_const τ s).sub ((hasDerivAt_id τ).const_add u)).const_mul q
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (lt_sub_iff_add_lt'.mpr hgt)] with t ht
    have hst : ¬ s < u + t := not_lt.mpr (by linarith [Set.mem_Iio.mp ht])
    rw [ProbabilityTheory.pinballLoss_eq_ite, ite_eq_right hst]

/-- Conditional expected pinball derivative identity: under an atomless probability measure $\nu$
on $\mathbb{R}$, $\mathbb{E}_{s \sim \nu}[\frac{d}{d\tau} L_q(u + \tau, s)] =
\nu((-\infty, u + \tau]) - q$. -/
theorem expected_pinballLoss_deriv (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (q u τ : ℝ) :
    ∫ s, deriv (fun t : ℝ ↦ ProbabilityTheory.pinballLoss q s (u + t)) τ ∂ν =
      ν.real (Set.Iic (u + τ)) - q := by
  have hae : ∀ᵐ s ∂ν, deriv (fun t : ℝ ↦ ProbabilityTheory.pinballLoss q s (u + t)) τ =
      (Set.Iic (u + τ)).indicator (fun _ ↦ (1 : ℝ)) s - q := by
    have hno : ∀ᵐ s ∂ν, s ≠ u + τ := by
      rw [ae_iff]; simp
    filter_upwards [hno] with s hs using (hasDerivAt_pinballLoss_shift hs).deriv
  have hint_ind : Integrable (fun s : ℝ ↦ (Set.Iic (u + τ)).indicator (fun _ ↦ (1 : ℝ)) s) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  rw [integral_congr_ae hae, integral_sub hint_ind (integrable_const q),
    integral_indicator measurableSet_Iic]
  simp [Measure.real]

/-- Differentiation under the expectation: for an atomless probability measure $\nu$ on
$\mathbb{R}$ with integrable identity, $t \mapsto \int L_q(u + t, s)\,d\nu(s)$ has derivative
$\nu((-\infty, u + \tau]) - q$ at $\tau$. -/
theorem hasDerivAt_expected_pinballLoss (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (q : ℝ) (hs_int : Integrable id ν) (u τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ s, ProbabilityTheory.pinballLoss q s (u + t) ∂ν)
      (ν.real (Set.Iic (u + τ)) - q) τ := by
  let F : ℝ → ℝ → ℝ := fun t s ↦ ProbabilityTheory.pinballLoss q s (u + t)
  let F' : ℝ → ℝ := fun s ↦ (Set.Iic (u + τ)).indicator (fun _ ↦ (1 : ℝ)) s - q
  have hF_meas : ∀ t ∈ (Set.univ : Set ℝ), AEStronglyMeasurable (F t) ν := fun t _ ↦
    ((continuous_pinballLoss_pair q).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (F τ) ν := by
    have hmeas : AEStronglyMeasurable (F τ) ν := hF_meas τ trivial
    have hdom : Integrable (fun s : ℝ ↦ (|q| + |1 - q|) * (|u + τ| + ‖s‖)) ν :=
      ((integrable_const |u + τ|).add hs_int.norm).const_mul (|q| + |1 - q|)
    exact hdom.mono' hmeas (Eventually.of_forall fun s ↦ by
      simpa only [F, Real.norm_eq_abs] using abs_pinballLoss_le q (u + τ) s)
  have hF'_int : Integrable F' ν :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).sub (integrable_const q)
  have h_lip : ∀ᵐ s ∂ν, LipschitzOnWith (Real.nnabs (1 + |q|)) (F · s) Set.univ := by
    refine Eventually.of_forall fun s ↦ LipschitzWith.lipschitzOnWith ?_
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [Real.coe_nnabs, abs_of_nonneg (by positivity), Real.dist_eq, Real.dist_eq]
    dsimp [F]
    rw [pinballLoss_eq_max_sub, pinballLoss_eq_max_sub]
    have hmax : |max 0 (u + t₁ - s) - max 0 (u + t₂ - s)| ≤ |t₁ - t₂| := by
      have h1 : max 0 (u + t₁ - s) - max 0 (u + t₂ - s) ≤ |t₁ - t₂| := by
        rcases le_total 0 (u + t₁ - s) with hc | hc
        · rw [max_eq_right hc]
          have := le_max_right 0 (u + t₂ - s)
          have := le_abs_self (t₁ - t₂)
          linarith
        · rw [max_eq_left hc]
          have := le_max_left 0 (u + t₂ - s)
          have := abs_nonneg (t₁ - t₂)
          linarith
      have h2 : max 0 (u + t₂ - s) - max 0 (u + t₁ - s) ≤ |t₁ - t₂| := by
        rcases le_total 0 (u + t₂ - s) with hc | hc
        · rw [max_eq_right hc]
          have := le_max_right 0 (u + t₁ - s)
          have := neg_le_abs (t₁ - t₂)
          linarith
        · rw [max_eq_left hc]
          have := le_max_left 0 (u + t₁ - s)
          have := abs_nonneg (t₁ - t₂)
          linarith
      exact abs_sub_le_iff.mpr ⟨h1, h2⟩
    have hlin : |q * (u + t₁ - s) - q * (u + t₂ - s)| = |q| * |t₁ - t₂| := by
      rw [show q * (u + t₁ - s) - q * (u + t₂ - s) = q * (t₁ - t₂) by ring, abs_mul]
    calc |(max 0 (u + t₁ - s) - q * (u + t₁ - s)) -
          (max 0 (u + t₂ - s) - q * (u + t₂ - s))|
        = |(max 0 (u + t₁ - s) - max 0 (u + t₂ - s)) -
            (q * (u + t₁ - s) - q * (u + t₂ - s))| := by ring_nf
      _ ≤ |max 0 (u + t₁ - s) - max 0 (u + t₂ - s)| +
            |q * (u + t₁ - s) - q * (u + t₂ - s)| := abs_sub _ _
      _ ≤ |t₁ - t₂| + |q| * |t₁ - t₂| := add_le_add hmax (le_of_eq hlin)
      _ = (1 + |q|) * |t₁ - t₂| := by ring
  have h_diff : ∀ᵐ s ∂ν, HasDerivAt (F · s) (F' s) τ := by
    have hno : ∀ᵐ s ∂ν, s ≠ u + τ := by
      rw [ae_iff]; simp
    filter_upwards [hno] with s hs using hasDerivAt_pinballLoss_shift hs
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_lip (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun t ↦ hF_meas t trivial) hF_int hF'_int.aestronglyMeasurable
    h_lip (integrable_const (1 + |q|)) h_diff).2
  have hint_eq : ∫ s, F' s ∂ν = ν.real (Set.Iic (u + τ)) - q := by
    dsimp [F']
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) (integrable_const q),
      integral_indicator measurableSet_Iic]
    simp [Measure.real]
  rwa [hint_eq] at hmain

private lemma intervalIntegral_step_of_le {a b c : ℝ} (hab : a ≤ b) :
    (∫ τ in a..b, if c ≤ τ then (1 : ℝ) else 0) = max 0 (b - c) - max 0 (a - c) := by
  have hint_step : ∀ x y : ℝ, IntervalIntegrable (fun τ : ℝ ↦ if c ≤ τ then (1 : ℝ) else 0)
      volume x y := by
    intro x y
    refine Monotone.intervalIntegrable fun t₁ t₂ ht ↦ ?_
    by_cases h1 : c ≤ t₁
    · simp [h1, h1.trans ht]
    · by_cases h2 : c ≤ t₂ <;> simp [h1, h2]
  by_cases hbc : b ≤ c
  · rw [intervalIntegral.integral_of_le hab, max_eq_left (by linarith),
      max_eq_left (by linarith), sub_self]
    have hae : ∀ᵐ τ ∂volume.restrict (Set.Ioc a b), (if c ≤ τ then (1 : ℝ) else 0) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hno : ∀ᵐ τ : ℝ, τ ≠ c := by rw [ae_iff]; simp
      filter_upwards [hno] with τ hne hmem
      have hlt : τ < c := lt_of_le_of_ne (hmem.2.trans hbc) hne
      simp [not_le.mpr hlt]
    rw [integral_congr_ae hae, integral_zero]
  · push Not at hbc
    by_cases hca : c ≤ a
    · rw [intervalIntegral.integral_of_le hab, max_eq_right (by linarith),
        max_eq_right (by linarith)]
      have hae : ∀ᵐ τ ∂volume.restrict (Set.Ioc a b), (if c ≤ τ then (1 : ℝ) else 0) = 1 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun τ hmem ↦ ?_
        have hle : c ≤ τ := hca.trans hmem.1.le
        simp [hle]
      rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul,
        mul_one]
      ring
    · push Not at hca
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_step a c) (hint_step c b)]
      have h1 : (∫ τ in a..c, if c ≤ τ then (1 : ℝ) else 0) = 0 := by
        rw [intervalIntegral.integral_of_le hca.le]
        have hae : ∀ᵐ τ ∂volume.restrict (Set.Ioc a c), (if c ≤ τ then (1 : ℝ) else 0) = 0 := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have hno : ∀ᵐ τ : ℝ, τ ≠ c := by rw [ae_iff]; simp
          filter_upwards [hno] with τ hne hmem
          simp [not_le.mpr (lt_of_le_of_ne hmem.2 hne)]
        rw [integral_congr_ae hae, integral_zero]
      have h2 : (∫ τ in c..b, if c ≤ τ then (1 : ℝ) else 0) = b - c := by
        rw [intervalIntegral.integral_of_le hbc.le]
        have hae : ∀ᵐ τ ∂volume.restrict (Set.Ioc c b), (if c ≤ τ then (1 : ℝ) else 0) = 1 := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact Eventually.of_forall fun τ hmem ↦ by simp [hmem.1.le]
        rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Ioc_of_le hbc.le,
          smul_eq_mul, mul_one]
      rw [h1, h2, zero_add, max_eq_right (by linarith), max_eq_left (by linarith), sub_zero]

private lemma pinballLoss_add_sub_eq_intervalIntegral (q u Δ s : ℝ) :
    ProbabilityTheory.pinballLoss q s (u + Δ) - ProbabilityTheory.pinballLoss q s u =
      ∫ τ in (0 : ℝ)..Δ, (if s ≤ u + τ then 1 - q else -q) := by
  have hstep : ∀ a b : ℝ, (∫ τ in a..b, if s - u ≤ τ then (1 : ℝ) else 0) =
      max 0 (b - (s - u)) - max 0 (a - (s - u)) := by
    intro a b
    rcases le_total a b with hab | hba
    · exact intervalIntegral_step_of_le hab
    · rw [intervalIntegral.integral_symm b a, intervalIntegral_step_of_le hba]; ring
  have heq : (fun τ : ℝ ↦ if s ≤ u + τ then 1 - q else -q) =
      fun τ : ℝ ↦ (if s - u ≤ τ then (1 : ℝ) else 0) - q := by
    ext τ
    have hiff : s ≤ u + τ ↔ s - u ≤ τ := by constructor <;> intro h <;> linarith
    by_cases h : s - u ≤ τ <;> simp [hiff, h]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ if s - u ≤ τ then (1 : ℝ) else 0) volume 0 Δ := by
    refine Monotone.intervalIntegrable fun t₁ t₂ ht ↦ ?_
    by_cases h1 : s - u ≤ t₁
    · simp [h1, h1.trans ht]
    · by_cases h2 : s - u ≤ t₂ <;> simp [h1, h2]
  rw [heq, intervalIntegral.integral_sub hint intervalIntegrable_const, hstep 0 Δ,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    pinballLoss_eq_max_sub, pinballLoss_eq_max_sub]
  have h1 : u + Δ - s = Δ - (s - u) := by ring
  have h2 : u - s = 0 - (s - u) := by ring
  rw [h1, h2]
  ring

/-- Fundamental shift integral identity for expected pinball loss: for any probability measure
$\mathcal{S}$ on $\mathcal{X} \times \mathbb{R}$, measurable predictor $f$ with integrable
$f(x)$ and $s$, and any $q, \Delta \in \mathbb{R}$,
$PB^{\mathcal{S}}_q(f + \Delta) - PB^{\mathcal{S}}_q(f) =
\int_0^\Delta \mathcal{S}(s \le f(x) + \tau)\,d\tau - \Delta q$. -/
theorem pinballRisk_add_const_sub_eq {𝒮 : Measure (𝒳 × ℝ)} [IsProbabilityMeasure 𝒮]
    (q : ℝ) {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) 𝒮)
    (hs_int : Integrable Prod.snd 𝒮) (Δ : ℝ) :
    pinballRisk 𝒮 q (fun x ↦ f x + Δ) - pinballRisk 𝒮 q f =
      (∫ τ in (0 : ℝ)..Δ, 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}) - Δ * q := by
  have hshift_int : Integrable (fun p : 𝒳 × ℝ ↦ (fun x ↦ f x + Δ) p.1) 𝒮 :=
    (hf_int.add (integrable_const Δ)).congr (Eventually.of_forall fun _ ↦ rfl)
  have hL_shift := integrable_pinballLoss q (f := fun x ↦ f x + Δ) hshift_int hs_int
  have hL_f := integrable_pinballLoss q hf_int hs_int
  rw [pinballRisk_def, pinballRisk_def, ← integral_sub hL_shift hL_f]
  simp_rw [pinballLoss_add_sub_eq_intervalIntegral]
  let G : ℝ → 𝒳 × ℝ → ℝ := fun τ p ↦ if p.2 ≤ f p.1 + τ then 1 - q else -q
  have hG_meas : Measurable (Function.uncurry G) := by
    have hset : MeasurableSet {z : ℝ × (𝒳 × ℝ) | z.2.2 ≤ f z.2.1 + z.1} :=
      measurableSet_le (measurable_snd.comp measurable_snd)
        ((hf.comp (measurable_fst.comp measurable_snd)).add measurable_fst)
    exact Measurable.ite hset measurable_const measurable_const
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict (Set.uIoc (0 : ℝ) Δ)).prod 𝒮) := by
    let _ : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) Δ)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    refine Integrable.of_bound hG_meas.aestronglyMeasurable (|1 - q| + |q|)
      (Eventually.of_forall fun z ↦ ?_)
    dsimp [Function.uncurry, G]
    split_ifs
    · exact le_add_of_nonneg_right (abs_nonneg q)
    · rw [abs_neg]; exact le_add_of_nonneg_left (abs_nonneg _)
  rw [(MeasureTheory.intervalIntegral_integral_swap hG_int).symm]
  have hinner : ∀ τ : ℝ, (∫ p, G τ p ∂𝒮) = 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ} - q := by
    intro τ
    have hE : MeasurableSet {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ} :=
      measurableSet_le measurable_snd ((hf.comp measurable_fst).add measurable_const)
    have hrew : G τ = fun p : 𝒳 × ℝ ↦
        ({p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}).indicator (fun _ ↦ (1 : ℝ)) p - q := by
      ext p; dsimp [G]; by_cases hp : p.2 ≤ f p.1 + τ <;> simp [hp]
    rw [hrew, integral_sub ((integrable_const (1 : ℝ)).indicator hE) (integrable_const q),
      integral_indicator hE]
    simp [Measure.real]
  simp_rw [hinner]
  have hH_mono : Monotone (fun τ : ℝ ↦ 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}) :=
    fun _ _ hle ↦ measureReal_mono (fun p hp ↦ by dsimp at hp ⊢; linarith) (measure_ne_top 𝒮 _)
  rw [intervalIntegral.integral_sub hH_mono.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- Reflection identity $\int_0^\Delta H_{\mathcal{S}, f}(\tau)\,d\tau =
-\int_0^{-\Delta} H_{\mathcal{S}, f + \Delta}(\tau)\,d\tau$ sweeping the shifted score CDF
backward from $f + \Delta$ to $f$. -/
theorem shiftedScoreCDF_integral_neg (𝒮 : Measure (𝒳 × ℝ)) (f : 𝒳 → ℝ) (Δ : ℝ) :
    (∫ τ in (0 : ℝ)..Δ, 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}) =
      -(∫ τ in (0 : ℝ)..(-Δ), 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ (f p.1 + Δ) + τ}) := by
  have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := -Δ)
    (fun u : ℝ ↦ 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + u}) Δ
  simp only [zero_add, neg_add_cancel] at hcomp
  have hcongr : (∫ τ in (0 : ℝ)..(-Δ), 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + (τ + Δ)}) =
      ∫ τ in (0 : ℝ)..(-Δ), 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ (f p.1 + Δ) + τ} := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    congr 1; ext p; simp [add_assoc, add_comm Δ τ]
  rw [← hcongr, hcomp, intervalIntegral.integral_symm]

end DerivativeAndShiftIntegral

/-! ### Lipschitz shifted CDF envelopes and area bounds -/

section LipschitzCDFEnvelopes

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Upper $\rho$-Lipschitz shifted CDF envelope $\min(H(\Delta), H(0) + \rho \tau)$ (dashed blue
curve in the local area bound geometry). -/
noncomputable def upperLipschitzCDFEnvelope (H0 HΔ ρ τ : ℝ) : ℝ :=
  min HΔ (H0 + ρ * τ)

theorem upperLipschitzCDFEnvelope_def (H0 HΔ ρ τ : ℝ) :
    upperLipschitzCDFEnvelope H0 HΔ ρ τ = min HΔ (H0 + ρ * τ) := by
  rfl

/-- Lower $\rho$-Lipschitz shifted CDF envelope $\max(H(0), H(\Delta) - \rho(\Delta - \tau))$
(solid purple curve in the local area bound geometry). -/
noncomputable def lowerLipschitzCDFEnvelope (H0 HΔ ρ Δ τ : ℝ) : ℝ :=
  max H0 (HΔ - ρ * (Δ - τ))

theorem lowerLipschitzCDFEnvelope_def (H0 HΔ ρ Δ τ : ℝ) :
    lowerLipschitzCDFEnvelope H0 HΔ ρ Δ τ = max H0 (HΔ - ρ * (Δ - τ)) := by
  rfl

/-- Pointwise sandwiching of the shifted score CDF between `lowerLipschitzCDFEnvelope` and
`upperLipschitzCDFEnvelope` on $[0, \Delta]$. -/
theorem lower_and_upperLipschitzCDFEnvelope_bounds {𝒮 : Measure (𝒳 × ℝ)} [IsFiniteMeasure 𝒮]
    {ρ : ℝ} (hL : IsLipschitzShiftedScore 𝒮 ρ) {f : 𝒳 → ℝ} (hf : Measurable f)
    {Δ τ : ℝ} (hτ0 : 0 ≤ τ) (hτΔ : τ ≤ Δ) :
    let H := fun t : ℝ ↦ 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + t}
    lowerLipschitzCDFEnvelope (H 0) (H Δ) ρ Δ τ ≤ H τ ∧
      H τ ≤ upperLipschitzCDFEnvelope (H 0) (H Δ) ρ τ := by
  intro H
  have hH0_le : H 0 ≤ H τ :=
    measureReal_mono (fun p hp ↦ by dsimp at hp ⊢; linarith) (measure_ne_top 𝒮 _)
  have hHτ_le : H τ ≤ H Δ :=
    measureReal_mono (fun p hp ↦ by dsimp at hp ⊢; linarith) (measure_ne_top 𝒮 _)
  have hlip1 : H τ - H 0 ≤ ρ * (τ - 0) := isLipschitzShiftedScore_iff.mp hL hf hτ0
  have hlip2 : H Δ - H τ ≤ ρ * (Δ - τ) := isLipschitzShiftedScore_iff.mp hL hf hτΔ
  rw [lowerLipschitzCDFEnvelope_def, upperLipschitzCDFEnvelope_def]
  exact ⟨max_le hH0_le (by linarith), le_min hHτ_le (by linarith)⟩

/-- Exact area under `upperLipschitzCDFEnvelope` over $[0, \Delta]$: rectangle area
$H(\Delta)\Delta$ minus upper-left triangle area $(H(\Delta) - H(0))^2 / (2\rho)$. -/
theorem integral_upperLipschitzCDFEnvelope {H0 HΔ ρ Δ : ℝ} (hρ : 0 < ρ)
    (hmono : H0 ≤ HΔ) (hlip : HΔ - H0 ≤ ρ * Δ) :
    (∫ τ in (0 : ℝ)..Δ, upperLipschitzCDFEnvelope H0 HΔ ρ τ) =
      HΔ * Δ - (HΔ - H0) ^ 2 / (2 * ρ) := by
  let t₁ : ℝ := (HΔ - H0) / ρ
  have ht₁0 : 0 ≤ t₁ := div_nonneg (sub_nonneg.mpr hmono) hρ.le
  have ht₁Δ : t₁ ≤ Δ := (div_le_iff₀ hρ).mpr (by linarith)
  have hcont : Continuous (upperLipschitzCDFEnvelope H0 HΔ ρ) := by
    rw [funext (upperLipschitzCDFEnvelope_def H0 HΔ ρ)]; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 t₁) (hcont.intervalIntegrable t₁ Δ)]
  have hleft : (∫ τ in (0 : ℝ)..t₁, upperLipschitzCDFEnvelope H0 HΔ ρ τ) =
      H0 * t₁ + ρ * t₁ ^ 2 / 2 := by
    have hcongr : (∫ τ in (0 : ℝ)..t₁, upperLipschitzCDFEnvelope H0 HΔ ρ τ) =
        ∫ τ in (0 : ℝ)..t₁, (H0 + ρ * τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le ht₁0] at hτ
      have hle : H0 + ρ * τ ≤ HΔ := by
        calc H0 + ρ * τ ≤ H0 + ρ * t₁ := by nlinarith [hτ.2]
          _ = HΔ := by dsimp [t₁]; field_simp; ring
      rw [upperLipschitzCDFEnvelope_def, min_eq_right hle]
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ ↦ H0 * τ + ρ * τ ^ 2 / 2)
      (f' := fun τ : ℝ ↦ H0 + ρ * τ) (a := 0) (b := t₁)
      (fun τ _ ↦ by
        have hd1 := (hasDerivAt_id τ).const_mul H0
        have hd2 := (((hasDerivAt_id τ).mul (hasDerivAt_id τ)).const_mul ρ).div_const 2
        convert hd1.add hd2 using 1
        · ext x; dsimp; ring
        · dsimp; ring)
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 t₁)
    linarith [show H0 * (0 : ℝ) + ρ * (0 : ℝ) ^ 2 / 2 = 0 by ring]
  have hright : (∫ τ in t₁..Δ, upperLipschitzCDFEnvelope H0 HΔ ρ τ) = HΔ * (Δ - t₁) := by
    have hcongr : (∫ τ in t₁..Δ, upperLipschitzCDFEnvelope H0 HΔ ρ τ) =
        ∫ _ in t₁..Δ, HΔ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le ht₁Δ] at hτ
      have hge : HΔ ≤ H0 + ρ * τ := by
        calc HΔ = H0 + ρ * t₁ := by dsimp [t₁]; field_simp; ring
          _ ≤ H0 + ρ * τ := by nlinarith [hτ.1]
      rw [upperLipschitzCDFEnvelope_def, min_eq_left hge]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hleft, hright]
  dsimp [t₁]
  field_simp
  ring

/-- Exact area under `lowerLipschitzCDFEnvelope` over $[0, \Delta]$: rectangle area $H(0)\Delta$
plus lower-right triangle area $(H(\Delta) - H(0))^2 / (2\rho)$. -/
theorem integral_lowerLipschitzCDFEnvelope {H0 HΔ ρ Δ : ℝ} (hρ : 0 < ρ)
    (hmono : H0 ≤ HΔ) (hlip : HΔ - H0 ≤ ρ * Δ) :
    (∫ τ in (0 : ℝ)..Δ, lowerLipschitzCDFEnvelope H0 HΔ ρ Δ τ) =
      H0 * Δ + (HΔ - H0) ^ 2 / (2 * ρ) := by
  let t₂ : ℝ := Δ - (HΔ - H0) / ρ
  have ht₂0 : 0 ≤ t₂ := sub_nonneg.mpr ((div_le_iff₀ hρ).mpr (by linarith))
  have ht₂Δ : t₂ ≤ Δ := sub_le_self Δ (div_nonneg (sub_nonneg.mpr hmono) hρ.le)
  have hcont : Continuous (lowerLipschitzCDFEnvelope H0 HΔ ρ Δ) := by
    rw [funext (lowerLipschitzCDFEnvelope_def H0 HΔ ρ Δ)]; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 t₂) (hcont.intervalIntegrable t₂ Δ)]
  have hleft : (∫ τ in (0 : ℝ)..t₂, lowerLipschitzCDFEnvelope H0 HΔ ρ Δ τ) = H0 * t₂ := by
    have hcongr : (∫ τ in (0 : ℝ)..t₂, lowerLipschitzCDFEnvelope H0 HΔ ρ Δ τ) =
        ∫ _ in (0 : ℝ)..t₂, H0 := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le ht₂0] at hτ
      have hle : HΔ - ρ * (Δ - τ) ≤ H0 := by
        calc HΔ - ρ * (Δ - τ) ≤ HΔ - ρ * (Δ - t₂) := by nlinarith [hτ.2]
          _ = H0 := by dsimp [t₂]; field_simp; ring
      rw [lowerLipschitzCDFEnvelope_def, max_eq_left hle]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hright : (∫ τ in t₂..Δ, lowerLipschitzCDFEnvelope H0 HΔ ρ Δ τ) =
      HΔ * (Δ - t₂) - ρ * (Δ - t₂) ^ 2 / 2 := by
    have hcongr : (∫ τ in t₂..Δ, lowerLipschitzCDFEnvelope H0 HΔ ρ Δ τ) =
        ∫ τ in t₂..Δ, (HΔ - ρ * (Δ - τ)) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le ht₂Δ] at hτ
      have hge : H0 ≤ HΔ - ρ * (Δ - τ) := by
        calc H0 = HΔ - ρ * (Δ - t₂) := by dsimp [t₂]; field_simp; ring
          _ ≤ HΔ - ρ * (Δ - τ) := by nlinarith [hτ.1]
      rw [lowerLipschitzCDFEnvelope_def, max_eq_right hge]
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ ↦ HΔ * τ + ρ * (Δ - τ) ^ 2 / 2)
      (f' := fun τ : ℝ ↦ HΔ - ρ * (Δ - τ)) (a := t₂) (b := Δ)
      (fun τ _ ↦ by
        have hd1 := (hasDerivAt_id τ).const_mul HΔ
        have hsub := (hasDerivAt_const τ Δ).sub (hasDerivAt_id τ)
        have hd2 := ((hsub.mul hsub).const_mul ρ).div_const 2
        convert hd1.add hd2 using 1
        · ext x; dsimp; ring
        · dsimp; ring)
      ((continuous_const.sub
        (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable t₂ Δ)
    linarith [show HΔ * Δ + ρ * (Δ - Δ) ^ 2 / 2 - (HΔ * t₂ + ρ * (Δ - t₂) ^ 2 / 2) =
      HΔ * (Δ - t₂) - ρ * (Δ - t₂) ^ 2 / 2 by ring]
  rw [hleft, hright]
  dsimp [t₂]
  field_simp
  ring

/-- Upper and lower area bounds on $\int_0^\Delta H_{\mathcal{S}, f}(\tau)\,d\tau$ for any
finite measure $\mathcal{S}$ with $\rho$-Lipschitz shifted score CDF ($\rho > 0$) and
$\Delta \ge 0$. -/
theorem shiftedScoreCDF_integral_bounds {𝒮 : Measure (𝒳 × ℝ)} [IsFiniteMeasure 𝒮]
    {ρ : ℝ} (hρ : 0 < ρ) (hL : IsLipschitzShiftedScore 𝒮 ρ)
    {f : 𝒳 → ℝ} (hf : Measurable f) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    let H := fun τ : ℝ ↦ 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}
    H 0 * Δ + (H Δ - H 0) ^ 2 / (2 * ρ) ≤ ∫ τ in (0 : ℝ)..Δ, H τ ∧
      (∫ τ in (0 : ℝ)..Δ, H τ) ≤ H Δ * Δ - (H Δ - H 0) ^ 2 / (2 * ρ) := by
  intro H
  have hmono_fun : Monotone H := fun _ _ hle ↦
    measureReal_mono (fun p hp ↦ by dsimp [H] at hp ⊢; linarith) (measure_ne_top 𝒮 _)
  have hmono : H 0 ≤ H Δ := hmono_fun hΔ
  have hlip : H Δ - H 0 ≤ ρ * Δ := by
    simpa only [H, sub_zero] using isLipschitzShiftedScore_iff.mp hL hf hΔ
  have hcont_lo : Continuous (lowerLipschitzCDFEnvelope (H 0) (H Δ) ρ Δ) := by
    rw [funext (lowerLipschitzCDFEnvelope_def (H 0) (H Δ) ρ Δ)]; fun_prop
  have hcont_hi : Continuous (upperLipschitzCDFEnvelope (H 0) (H Δ) ρ) := by
    rw [funext (upperLipschitzCDFEnvelope_def (H 0) (H Δ) ρ)]; fun_prop
  constructor
  · rw [← integral_lowerLipschitzCDFEnvelope hρ hmono hlip]
    exact intervalIntegral.integral_mono_on hΔ (hcont_lo.intervalIntegrable 0 Δ)
      hmono_fun.intervalIntegrable fun τ hτ ↦
        (lower_and_upperLipschitzCDFEnvelope_bounds hL hf hτ.1 hτ.2).1
  · rw [← integral_upperLipschitzCDFEnvelope hρ hmono hlip]
    exact intervalIntegral.integral_mono_on hΔ hmono_fun.intervalIntegrable
      (hcont_hi.intervalIntegrable 0 Δ) fun τ hτ ↦
        (lower_and_upperLipschitzCDFEnvelope_bounds hL hf hτ.1 hτ.2).2

end LipschitzCDFEnvelopes

/-! ### Progress, anti-progress, and region-patching pinball risk bounds -/

section ProgressAndPatchBounds

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Progress and anti-progress bounds for constant threshold shifts: if $\mathcal{S}$ has
$\rho$-Lipschitz shifted score CDF ($\rho > 0$), $f$ has marginal $q$-quantile consistency error
$\alpha$, and $f + \Delta$ is marginally $q$-quantile consistent, then
$-\alpha |\Delta| + \frac{\alpha^2}{2\rho} \le PB^{\mathcal{S}}_q(f + \Delta) -
PB^{\mathcal{S}}_q(f) \le -\frac{\alpha^2}{2\rho}$. -/
theorem pinballRisk_shift_bounds {𝒮 : Measure (𝒳 × ℝ)} [IsProbabilityMeasure 𝒮]
    {ρ : ℝ} (hρ : 0 < ρ) (hL : IsLipschitzShiftedScore 𝒮 ρ)
    {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) 𝒮)
    (hs_int : Integrable Prod.snd 𝒮)
    {q α Δ : ℝ} (hα : HasMarginalQuantileError 𝒮 q f α)
    (hcons : IsMarginalQuantileConsistent 𝒮 q (fun x ↦ f x + Δ)) :
    -α * |Δ| + α ^ 2 / (2 * ρ) ≤
        pinballRisk 𝒮 q (fun x ↦ f x + Δ) - pinballRisk 𝒮 q f ∧
      pinballRisk 𝒮 q (fun x ↦ f x + Δ) - pinballRisk 𝒮 q f ≤ -α ^ 2 / (2 * ρ) := by
  let H : ℝ → ℝ := fun τ ↦ 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + τ}
  have hH0_eq : H 0 = 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1} := by simp [H]
  have hHΔ_eq : H Δ = q := isMarginalQuantileConsistent_iff.mp hcons
  have hα_eq : |H 0 - q| = α := by
    rw [hH0_eq]; exact hasMarginalQuantileError_iff.mp hα
  rcases le_or_gt 0 Δ with hΔ | hΔ
  · have hmono : H 0 ≤ H Δ :=
      measureReal_mono (fun p hp ↦ by dsimp [H] at hp ⊢; linarith) (measure_ne_top 𝒮 _)
    have hH0_val : H 0 = q - α := by
      have hle : H 0 - q ≤ 0 := by linarith [hHΔ_eq]
      rw [abs_of_nonpos hle] at hα_eq
      linarith
    obtain ⟨hlo, hhi⟩ := shiftedScoreCDF_integral_bounds hρ hL hf hΔ
    change H 0 * Δ + (H Δ - H 0) ^ 2 / (2 * ρ) ≤ _ at hlo
    change _ ≤ H Δ * Δ - (H Δ - H 0) ^ 2 / (2 * ρ) at hhi
    rw [hH0_val, hHΔ_eq, show q - (q - α) = α by ring] at hlo hhi
    dsimp only [H] at hlo hhi
    rw [pinballRisk_add_const_sub_eq q hf hf_int hs_int Δ, abs_of_nonneg hΔ, neg_div]
    have hring1 : (q - α) * Δ = Δ * q - α * Δ := by ring
    have hring2 : q * Δ = Δ * q := by ring
    constructor <;> linarith
  · let Δ' : ℝ := -Δ
    have hΔ'0 : 0 ≤ Δ' := by dsimp [Δ']; linarith
    let f' : 𝒳 → ℝ := fun x ↦ f x + Δ
    have hf'_meas : Measurable f' := hf.add_const Δ
    have hf'_int : Integrable (fun p : 𝒳 × ℝ ↦ f' p.1) 𝒮 :=
      (hf_int.add (integrable_const Δ)).congr (Eventually.of_forall fun _ ↦ rfl)
    have hf'_shift : (fun x : 𝒳 ↦ f' x + Δ') = f := by
      ext x; dsimp [f', Δ']; ring
    have hmono : H Δ ≤ H 0 :=
      measureReal_mono (fun p hp ↦ by dsimp [H] at hp ⊢; linarith) (measure_ne_top 𝒮 _)
    have hH0_val : H 0 = q + α := by
      have hge : 0 ≤ H 0 - q := by linarith [hHΔ_eq]
      rw [abs_of_nonneg hge] at hα_eq
      linarith
    have hrev := pinballRisk_add_const_sub_eq q hf'_meas hf'_int hs_int Δ'
    rw [hf'_shift] at hrev
    obtain ⟨hlo, hhi⟩ := shiftedScoreCDF_integral_bounds hρ hL hf'_meas hΔ'0
    have hH'0 : 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f' p.1 + 0} = q := by
      simpa [f'] using hHΔ_eq
    have hH'Δ' : 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f' p.1 + Δ'} = q + α := by
      have heq : {p : 𝒳 × ℝ | p.2 ≤ f' p.1 + Δ'} = {p : 𝒳 × ℝ | p.2 ≤ f p.1 + 0} := by
        ext p; dsimp [f', Δ']; constructor <;> intro h <;> linarith
      rw [heq]
      exact hH0_val
    dsimp only at hlo hhi
    rw [hH'0, hH'Δ', show q + α - q = α by ring] at hlo hhi
    rw [abs_of_neg hΔ]
    change -α * Δ' + α ^ 2 / (2 * ρ) ≤ pinballRisk 𝒮 q f' - pinballRisk 𝒮 q f ∧
      pinballRisk 𝒮 q f' - pinballRisk 𝒮 q f ≤ -α ^ 2 / (2 * ρ)
    rw [neg_div]
    have hring1 : q * Δ' = Δ' * q := by ring
    have hring2 : (q + α) * Δ' = Δ' * q + α * Δ' := by ring
    constructor <;> linarith

/-- Perturbing a marginally $q$-quantile consistent predictor $f^*$ by any constant $\delta \in
\mathbb{R}$ changes its marginal $q$-quantile error by at most $\rho |\delta|$. -/
theorem marginalQuantileError_add_const_le {𝒮 : Measure (𝒳 × ℝ)} [IsFiniteMeasure 𝒮]
    {ρ : ℝ} (hL : IsLipschitzShiftedScore 𝒮 ρ) {fStar : 𝒳 → ℝ} (hf : Measurable fStar)
    {q : ℝ} (hcons : IsMarginalQuantileConsistent 𝒮 q fStar) (δ : ℝ) :
    marginalQuantileError 𝒮 q (fun x ↦ fStar x + δ) ≤ ρ * |δ| := by
  rw [marginalQuantileError_def, ← isMarginalQuantileConsistent_iff.mp hcons]
  simpa using abs_shiftedScoreCDF_sub_le hL hf 0 δ

/-- Anti-progress perturbation bound: if $f^*$ is marginally $q$-quantile consistent under a
$\rho$-Lipschitz shifted score distribution ($\rho > 0$), then for every $\delta \in \mathbb{R}$,
$PB^{\mathcal{S}}_q(f^* + \delta) - PB^{\mathcal{S}}_q(f^*) \le \frac{\rho \delta^2}{2}$. -/
theorem pinballRisk_perturb_of_consistent_le {𝒮 : Measure (𝒳 × ℝ)} [IsProbabilityMeasure 𝒮]
    {ρ : ℝ} (hρ : 0 < ρ) (hL : IsLipschitzShiftedScore 𝒮 ρ)
    {fStar : 𝒳 → ℝ} (hf : Measurable fStar)
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ fStar p.1) 𝒮)
    (hs_int : Integrable Prod.snd 𝒮)
    {q : ℝ} (hcons : IsMarginalQuantileConsistent 𝒮 q fStar) (δ : ℝ) :
    pinballRisk 𝒮 q (fun x ↦ fStar x + δ) - pinballRisk 𝒮 q fStar ≤ ρ * δ ^ 2 / 2 := by
  let g : 𝒳 → ℝ := fun x ↦ fStar x + δ
  let e : ℝ := marginalQuantileError 𝒮 q g
  have hg_meas : Measurable g := hf.add_const δ
  have hg_int : Integrable (fun p : 𝒳 × ℝ ↦ g p.1) 𝒮 :=
    (hf_int.add (integrable_const δ)).congr (Eventually.of_forall fun _ ↦ rfl)
  have hg_back : (fun x : 𝒳 ↦ g x + (-δ)) = fStar := by ext x; dsimp [g]; ring
  have hcons_back : IsMarginalQuantileConsistent 𝒮 q (fun x ↦ g x + (-δ)) := by
    rwa [hg_back]
  have herr : HasMarginalQuantileError 𝒮 q g e :=
    hasMarginalQuantileError_iff.mpr (marginalQuantileError_def 𝒮 q g).symm
  have hlo := (pinballRisk_shift_bounds hρ hL hg_meas hg_int hs_int herr hcons_back).1
  rw [hg_back, abs_neg] at hlo
  have hsq : 0 ≤ (ρ * |δ| - e) ^ 2 / (2 * ρ) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : ρ * δ ^ 2 / 2 - (e * |δ| - e ^ 2 / (2 * ρ)) =
      (ρ * |δ| - e) ^ 2 / (2 * ρ) := by
    have habs_sq : |δ| ^ 2 = δ ^ 2 := sq_abs δ
    field_simp
    nlinarith [habs_sq]
  linarith

/-- Region-patching progress inequality (general conditional consistency form): if $B$ has
weighted squared conditional quantile error at least $\alpha$ and, when $\mathcal{S}(x \in B) \ne
0$, $\mathcal{S}|B$ has $\rho$-Lipschitz shifted score CDF and $f + \Delta$ is marginally
$q$-quantile consistent on $\mathcal{S}|B$, then
$PB^{\mathcal{S}}_q(\mathrm{Patch}(f, B, \Delta)) \le
PB^{\mathcal{S}}_q(f) - \frac{\alpha}{2\rho}$. -/
theorem pinballRisk_patchModel_le {𝒮 : Measure (𝒳 × ℝ)} [IsProbabilityMeasure 𝒮]
    {B : Set 𝒳} (hB : MeasurableSet B)
    {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) 𝒮)
    (hs_int : Integrable Prod.snd 𝒮)
    {q α ρ Δ : ℝ} (hρ : 0 < ρ)
    (hα : α ≤ 𝒮.real (B ×ˢ Set.univ) *
      ((𝒮[|B ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1} - q) ^ 2)
    (hL : 𝒮 (B ×ˢ Set.univ) ≠ 0 → IsLipschitzShiftedScore (𝒮[|B ×ˢ Set.univ]) ρ)
    (hcons : 𝒮 (B ×ˢ Set.univ) ≠ 0 →
      IsMarginalQuantileConsistent (𝒮[|B ×ˢ Set.univ]) q (fun x ↦ f x + Δ)) :
    pinballRisk 𝒮 q (patchModel f B Δ) ≤ pinballRisk 𝒮 q f - α / (2 * ρ) := by
  have hsub := pinballRisk_patchModel_sub_eq q hB Δ hf_int hs_int
  let B_univ : Set (𝒳 × ℝ) := B ×ˢ Set.univ
  by_cases h0 : 𝒮 B_univ = 0
  · dsimp only [B_univ] at h0
    have hreal0 : 𝒮.real (B ×ˢ Set.univ) = 0 := by simp [Measure.real, h0]
    have hα_le0 : α ≤ 0 := by
      calc α ≤ 𝒮.real (B ×ˢ Set.univ) *
            ((𝒮[|B ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1} - q) ^ 2 := hα
        _ = 0 := by rw [hreal0, zero_mul]
    have hdiv_nonpos : α / (2 * ρ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hα_le0 (by positivity)
    rw [hreal0, zero_mul] at hsub
    linarith
  · let _ : IsProbabilityMeasure (𝒮[|B_univ]) := cond_isProbabilityMeasure h0
    have hinv_ne_top : (𝒮 B_univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr h0
    have hf_int_c : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) (𝒮[|B_univ]) :=
      hf_int.restrict.smul_measure hinv_ne_top
    have hs_int_c : Integrable Prod.snd (𝒮[|B_univ]) :=
      hs_int.restrict.smul_measure hinv_ne_top
    let e : ℝ := marginalQuantileError (𝒮[|B_univ]) q f
    have he_sq : e ^ 2 = ((𝒮[|B_univ]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1} - q) ^ 2 := by
      dsimp [e]; rw [marginalQuantileError_def, sq_abs]
    have herr : HasMarginalQuantileError (𝒮[|B_univ]) q f e :=
      hasMarginalQuantileError_iff.mpr (marginalQuantileError_def (𝒮[|B_univ]) q f).symm
    have hbound := (pinballRisk_shift_bounds hρ (hL h0) hf hf_int_c hs_int_c herr (hcons h0)).2
    have hpB_nonneg : 0 ≤ 𝒮.real B_univ := measureReal_nonneg
    have hmul : 𝒮.real B_univ *
        (pinballRisk (𝒮[|B_univ]) q (fun x ↦ f x + Δ) - pinballRisk (𝒮[|B_univ]) q f) ≤
        -((𝒮.real B_univ * e ^ 2) / (2 * ρ)) := by
      calc 𝒮.real B_univ *
            (pinballRisk (𝒮[|B_univ]) q (fun x ↦ f x + Δ) - pinballRisk (𝒮[|B_univ]) q f)
          ≤ 𝒮.real B_univ * (-e ^ 2 / (2 * ρ)) :=
            mul_le_mul_of_nonneg_left hbound hpB_nonneg
        _ = -((𝒮.real B_univ * e ^ 2) / (2 * ρ)) := by ring
    have hα_div : α / (2 * ρ) ≤ (𝒮.real B_univ * e ^ 2) / (2 * ρ) := by
      rw [he_sq]
      exact div_le_div_of_nonneg_right hα (by positivity)
    dsimp only [B_univ] at hmul hα_div
    linarith

/-- Region-patching progress inequality (exact `IsMinOn` argmin form on $\mu_{\mathcal{X}}
\otimes_m \kappa_{\mathcal{S}}$): if $\kappa_{\mathcal{S}}$ is a continuous $\rho$-Lipschitz
$[0, 1]$ score kernel, $q \in [0, 1]$, $B$ has weighted squared conditional quantile error at
least $\alpha$, and $\Delta \in \mathrm{argmin}_{\Delta' \in \mathbb{R}}
|\Pr[s \le f(x) + \Delta' \mid x \in B] - q|$, then
$PB_q(\mathrm{Patch}(f, B, \Delta)) \le PB_q(f) - \frac{\alpha}{2\rho}$. -/
theorem pinballRisk_patchModel_le_of_isMinOn
    {μ𝒳 : Measure 𝒳} [IsProbabilityMeasure μ𝒳]
    {κ𝒮 : Kernel 𝒳 ℝ} [IsMarkovKernel κ𝒮] (hcont : IsContinuousUnitScoreKernel κ𝒮)
    {ρ : ℝ} (hL : IsLipschitzScoreKernel κ𝒮 ρ)
    {B : Set 𝒳} (hB : MeasurableSet B)
    {f : 𝒳 → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1) (μ𝒳 ⊗ₘ κ𝒮))
    {q α Δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hα : α ≤ (μ𝒳 ⊗ₘ κ𝒮).real (B ×ˢ Set.univ) *
      (((μ𝒳 ⊗ₘ κ𝒮)[|B ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1} - q) ^ 2)
    (hmin : IsMinOn
      (fun Δ' : ℝ ↦
        |((μ𝒳 ⊗ₘ κ𝒮)[|B ×ˢ Set.univ]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + Δ'} - q|)
      Set.univ Δ) :
    pinballRisk (μ𝒳 ⊗ₘ κ𝒮) q (patchModel f B Δ) ≤
      pinballRisk (μ𝒳 ⊗ₘ κ𝒮) q f - α / (2 * ρ) := by
  have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (one_le_of_isLipschitzScoreKernel μ𝒳 hcont hL)
  have hs_int : Integrable Prod.snd (μ𝒳 ⊗ₘ κ𝒮) :=
    integrable_snd_of_supp_Icc (supp_Icc_compProd μ𝒳 hcont)
  refine pinballRisk_patchModel_le hB hf hf_int hs_int hρ hα (fun h0 ↦ ?_) (fun h0 ↦ ?_)
  · have hB0 : μ𝒳 B ≠ 0 := by rwa [← compProd_prod_univ μ𝒳 κ𝒮 hB]
    exact isLipschitzShiftedScore_cond_compProd μ𝒳 hcont hL hB hB0
  · have hB0 : μ𝒳 B ≠ 0 := by rwa [← compProd_prod_univ μ𝒳 κ𝒮 hB]
    let _ : IsProbabilityMeasure (μ𝒳[|B]) := cond_isProbabilityMeasure hB0
    have hcond_eq := cond_compProd_univ_eq μ𝒳 κ𝒮 hB
    rw [hcond_eq, isMarginalQuantileConsistent_iff]
    let H : ℝ → ℝ := fun t ↦ ((μ𝒳[|B]) ⊗ₘ κ𝒮).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 + t}
    have hmin' : ∀ t : ℝ, |H Δ - q| ≤ |H t - q| := by
      intro t
      have ht := hmin (Set.mem_univ t)
      dsimp only at ht
      rwa [hcond_eq] at ht
    have hbot : Tendsto H atBot (𝓝 0) :=
      tendsto_shiftedScoreCDF_atBot (μ𝒳[|B]) hcont hf
    have htop : Tendsto H atTop (𝓝 1) :=
      tendsto_shiftedScoreCDF_atTop (μ𝒳[|B]) hcont hf
    have hcontH : Continuous H :=
      continuous_shiftedScoreCDF (μ𝒳[|B]) hcont hf
    suffices hle0 : |H Δ - q| ≤ 0 from sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
    rcases eq_or_lt_of_le hq0 with rfl | hq0_lt
    · have htend : Tendsto (fun t : ℝ ↦ |H t - 0|) atBot (𝓝 |(0 : ℝ) - 0|) :=
        (hbot.sub tendsto_const_nhds).abs
      rw [sub_self, abs_zero] at htend
      exact ge_of_tendsto' htend hmin'
    · rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
      · have htend : Tendsto (fun t : ℝ ↦ |H t - 1|) atTop (𝓝 |(1 : ℝ) - 1|) :=
          (htop.sub tendsto_const_nhds).abs
        rw [sub_self, abs_zero] at htend
        exact ge_of_tendsto' htend hmin'
      · rcases (eventually_atBot.mp (hbot.eventually (gt_mem_nhds hq0_lt))) with ⟨a, ha⟩
        rcases (eventually_atTop.mp (htop.eventually (lt_mem_nhds hq1_lt))) with ⟨M, hM⟩
        let b : ℝ := max a M
        have hab : a ≤ b := le_max_left a M
        have hHa : H a ≤ q := (ha a le_rfl).le
        have hHb : q ≤ H b := (hM b (le_max_right a M)).le
        rcases intermediate_value_Icc hab hcontH.continuousOn ⟨hHa, hHb⟩ with ⟨t₀, _, ht₀⟩
        have := hmin' t₀
        rwa [ht₀, sub_self, abs_zero] at this

end ProgressAndPatchBounds

end Papers.arxiv_2209_15145
