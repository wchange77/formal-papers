module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengwei Tian, Ravi Tandon, "Inference
   Privacy: Properties and Mechanisms", arXiv:2411.18746 (v1), https://arxiv.org/abs/2411.18746.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianMechanism
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2411_18746.LaplaceMechanism
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# The Gauss-Output Mechanism and Theorem 2 for Inference Privacy

This module formalizes Definition 4 (the Gauss-Output mechanism), Theorem 2, and Appendix F of
Fengwei Tian and Ravi Tandon, *Inference Privacy: Properties and
Mechanisms* (`arXiv:2411.18746v1`):

1. **Appendix F Gaussian privacy-loss decomposition (equations (41)–(55))**:
   - `stdGaussianDensityReal`: the isotropic standard Gaussian density
     $(2\pi)^{-d/2} \exp(-\Vert z\Vert_2^2 / 2)$ on a finite-dimensional real inner product space.
   - `stdGaussian_log_density_ratio_eq` and `stdGaussianDensityReal_eq_exp_mul`: the exact
     Appendix F log-likelihood ratio identity (equation (49), lines 835–839)
     $-\frac{1}{2}(\Vert z\Vert_2^2 - \Vert z + d\Vert_2^2) =
     \frac{\Vert d\Vert_2^2}{2} + \langle z, d\rangle$.
   - `stdGaussian_map_inner_right` and `stdGaussian_map_inner_right_eq_map_mul`: under
     $Z \sim \mathrm{stdGaussian}\,E$, the inner product $\langle Z, d\rangle$ has distribution
     $\mathcal{N}(0, \Vert d\Vert_2^2)$ (line 840).
   - `stdGaussian_measureReal_privacyLoss_gt`: for $d \neq 0$, the tail probability that the
     privacy loss $\frac{\Vert d\Vert_2^2}{2} + \langle Z, d\rangle$ exceeds $\varepsilon$ equals
     $\mathrm{gaussianQ}\bigl(\frac{\varepsilon}{\Vert d\Vert_2} - \frac{\Vert d\Vert_2}{2}\bigr)$
     (equations (50)–(51)).
   - `isApproxIndistinguishable_stdGaussian_map_sub` and
     `isApproxIndistinguishable_map_add_smul_stdGaussian`: $(\varepsilon, \delta)$
     indistinguishability of shifted Gaussian distributions $u + \sigma Z$ and $v + \sigma Z$.
2. **Definition 4 & Theorem 2: Gauss-Output Mechanism**:
   - `gaussOutputVariance`, `gaussOutputScale`:
     $\sigma^2 = 2 \ln\bigl(\frac{1.25}{\delta}\bigr) \frac{(\alpha \mu_C)^2}{\varepsilon^2}$ and
     $\sigma = \sqrt{2 \ln\bigl(\frac{1.25}{\delta}\bigr)} \frac{\alpha \mu_C}{\varepsilon}$.
   - `gaussianEuclideanMeasure`, `gaussianPiMeasure`, `gaussOutputMechanism`,
     `gaussOutputPiMechanism`: Definition 4 (equation (10)) on `EuclideanSpace ℝ ι₂` and on
     coordinate spaces `ι₂ → ℝ`, together with their equivalence with `multivariateGaussian` and
     product `Measure.pi (fun i ↦ gaussianReal ...)`.
   - **Theorem 2**:
     - `isApproxInferencePrivate_gaussOutputScale_of_gaussianQ_le` and
       `isApproxInferencePrivate_gaussOutputScale_of_two_mul_gaussianQ_le`: Theorem 2 for arbitrary
       noise scale $\sigma > 0$ satisfying the one-sided or two-sided Gaussian tail bound (equations
       (52)–(55)).
     - `gaussianQ_gaussOutputScale_le_delta`, `gaussianQ_gaussOutputScale_le_delta_of_le_one`,
       `isApproxInferencePrivate_gaussOutputMechanism`, and
       `isApproxInferencePrivate_gaussOutputPiMechanism`: Theorem 2 for the Dwork–Roth variance
       calibration $\sigma^2 = 2 \ln(1.25 / \delta) (\alpha \mu_C)^2 / \varepsilon^2$ on the full
       classical Dwork–Roth regime $\varepsilon \in (0, 1]$, $\delta \in (0, 1)$ (via
       `InformationTheory.gaussianQ_sub_le_of_kappa_sq`).

## Main declarations

- `Papers.arxiv_2411_18746.stdGaussianDensityReal`,
  `Papers.arxiv_2411_18746.stdGaussian_log_density_ratio_eq`,
  `Papers.arxiv_2411_18746.stdGaussian_map_inner_right`,
  `Papers.arxiv_2411_18746.stdGaussian_measureReal_privacyLoss_gt`:
  Appendix F Gaussian log-likelihood ratio and privacy-loss tail formulas.
- `Papers.arxiv_2411_18746.isApproxIndistinguishable_map_add_smul_stdGaussian`:
  $(\varepsilon, \delta)$-indistinguishability of shifted isotropic Gaussian measures.
- `Papers.arxiv_2411_18746.gaussOutputVariance`,
  `Papers.arxiv_2411_18746.gaussOutputScale`,
  `Papers.arxiv_2411_18746.gaussOutputMechanism`,
  `Papers.arxiv_2411_18746.gaussOutputPiMechanism`:
  Definition 4 (Gauss-Output mechanism).
- `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussOutputScale_of_gaussianQ_le`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussOutputScale_of_two_mul_gaussianQ_le`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussOutputMechanism`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussOutputPiMechanism`:
  Theorem 2 and Appendix F proof of $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy for the
  Gauss-Output mechanism.

## Source correspondence

From `main.tex` (`arXiv:2411.18746v1`), Section IV and Appendix F:

- Definition 4 (lines 374–380, equation (10)): `Papers.arxiv_2411_18746.gaussOutputVariance`,
  `Papers.arxiv_2411_18746.gaussOutputScale`,
  `Papers.arxiv_2411_18746.gaussOutputMechanism`,
  `Papers.arxiv_2411_18746.gaussOutputPiMechanism`,
  `Papers.arxiv_2411_18746.gaussOutputMechanism_eq_multivariateGaussian`,
  `Papers.arxiv_2411_18746.gaussOutputMechanism_eq_map_pi`.
- Theorem 2 & Appendix `\label{Gauss-Output}` (lines 384–386, 785–871, equations (41)–(55)):
  `Papers.arxiv_2411_18746.stdGaussian_log_density_ratio_eq`,
  `Papers.arxiv_2411_18746.stdGaussian_map_inner_right`,
  `Papers.arxiv_2411_18746.stdGaussian_measureReal_privacyLoss_gt`,
  `Papers.arxiv_2411_18746.isApproxIndistinguishable_map_add_smul_stdGaussian`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussOutputScale_of_gaussianQ_le`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussOutputScale_of_two_mul_gaussianQ_le`,
  `Papers.arxiv_2411_18746.gaussianQ_gaussOutputScale_le_delta`,
  `Papers.arxiv_2411_18746.gaussianQ_gaussOutputScale_le_delta_of_le_one`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussOutputMechanism`,
  `Papers.arxiv_2411_18746.isApproxInferencePrivate_gaussOutputPiMechanism`.

## Formalization Notes

Definition 4 and Theorem 2 use the classical Dwork–Roth Gaussian mechanism variance
$\sigma^2 = 2 \ln(1.25 / \delta) (\alpha \mu_C)^2 / \varepsilon^2$ without stating the
small-$\varepsilon$ hypothesis $\varepsilon \in (0, 1]$ (with $\delta \in (0, 1)$). Both the
general tail-calibrated guarantee (for any $\sigma > 0$) and the sharp Dwork–Roth guarantee under
$\varepsilon \in (0, 1]$, $\delta \in (0, 1)$ are proved here, while the counterexample for
unbounded $\varepsilon > 1$ is formalized in `Papers.arxiv_2411_18746.GaussianInput` and
documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2411_18746

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Appendix F Gaussian Log-Likelihood Ratio and Privacy-Loss Distribution -/

section GaussianPrivacyLoss

/-- The isotropic standard Gaussian density
$\phi_E(z) = (2\pi)^{-\dim(E)/2} \exp(-\Vert z\Vert_2^2 / 2)$ on a real inner product space $E$. -/
noncomputable def stdGaussianDensityReal (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : E) : ℝ :=
  (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unfolding formula for `stdGaussianDensityReal`. -/
lemma stdGaussianDensityReal_def (z : E) :
    stdGaussianDensityReal E z =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2) := rfl

/-- Positivity of `stdGaussianDensityReal`. -/
lemma stdGaussianDensityReal_pos (z : E) :
    0 < stdGaussianDensityReal E z := by
  rw [stdGaussianDensityReal_def]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- Nonnegativity of `stdGaussianDensityReal`. -/
lemma stdGaussianDensityReal_nonneg (z : E) :
    0 ≤ stdGaussianDensityReal E z :=
  (stdGaussianDensityReal_pos z).le

/-- Measurability of `stdGaussianDensityReal`. -/
lemma measurable_stdGaussianDensityReal [MeasurableSpace E]
    [BorelSpace E] : Measurable (stdGaussianDensityReal E) := by
  unfold stdGaussianDensityReal
  fun_prop

/-- Appendix F quadratic log-likelihood ratio identity (equation (49), lines 837–839):
$-\frac{1}{2}(\Vert z\Vert^2 - \Vert z + d\Vert^2) =
\frac{\Vert d\Vert^2}{2} + \langle z, d\rangle$. -/
theorem stdGaussian_log_density_ratio_eq (z d : E) :
    -(1 / (2 : ℝ)) * (‖z‖ ^ 2 - ‖z + d‖ ^ 2) = ‖d‖ ^ 2 / 2 + ⟪z, d⟫ := by
  have hsq : ‖z + d‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, d⟫ + ‖d‖ ^ 2 := by
    simpa [sq] using norm_add_sq_real z d
  rw [hsq]
  ring

/-- Pointwise factorization of the standard Gaussian density under a shift $d \in E$
(Appendix F, lines 835–839):
$\phi_E(z) = \exp\bigl(\frac{\Vert d\Vert^2}{2} + \langle z, d\rangle\bigr) \phi_E(z + d)$. -/
theorem stdGaussianDensityReal_eq_exp_mul (z d : E) :
    stdGaussianDensityReal E z =
      Real.exp (‖d‖ ^ 2 / 2 + ⟪z, d⟫) * stdGaussianDensityReal E (z + d) := by
  rw [stdGaussianDensityReal_def, stdGaussianDensityReal_def]
  have hexp : -‖z‖ ^ 2 / 2 = (‖d‖ ^ 2 / 2 + ⟪z, d⟫) + (-‖z + d‖ ^ 2 / 2) := by
    have h := stdGaussian_log_density_ratio_eq z d
    linarith
  rw [hexp, Real.exp_add]
  ring

/-- The region $E_1(d, \varepsilon) = \{z \in E \mid \frac{\Vert d\Vert^2}{2} + \langle z, d\rangle
\le \varepsilon\}$ where the one-sided privacy loss is at most $\varepsilon$ (Appendix F, equations
(45)–(47)). -/
def gaussianGoodSet (d : E) (ε : ℝ) : Set E :=
  {z : E | ‖d‖ ^ 2 / 2 + ⟪z, d⟫ ≤ ε}

/-- The tail region $E_2(d, \varepsilon) = \{z \in E \mid \frac{\Vert d\Vert^2}{2} +
\langle z, d\rangle > \varepsilon\}$ where the privacy loss exceeds $\varepsilon$ (Appendix F,
equation (48) and line 831). -/
def gaussianBadSet (d : E) (ε : ℝ) : Set E :=
  {z : E | ε < ‖d‖ ^ 2 / 2 + ⟪z, d⟫}

/-- `gaussianBadSet d ε` is the complement of `gaussianGoodSet d ε`. -/
lemma gaussianBadSet_eq_compl (d : E) (ε : ℝ) :
    gaussianBadSet d ε = (gaussianGoodSet d ε)ᶜ := by
  ext z
  simp [gaussianBadSet, gaussianGoodSet, not_le]

/-- Measurability of `gaussianGoodSet d ε`. -/
lemma measurableSet_gaussianGoodSet [MeasurableSpace E] [BorelSpace E] (d : E) (ε : ℝ) :
    MeasurableSet (gaussianGoodSet d ε) := by
  have hcont : Continuous (fun z : E ↦ ‖d‖ ^ 2 / 2 + ⟪z, d⟫) :=
    continuous_const.add (continuous_id.inner continuous_const)
  exact isClosed_le hcont continuous_const |>.measurableSet

/-- Measurability of `gaussianBadSet d ε`. -/
lemma measurableSet_gaussianBadSet [MeasurableSpace E] [BorelSpace E] (d : E) (ε : ℝ) :
    MeasurableSet (gaussianBadSet d ε) := by
  rw [gaussianBadSet_eq_compl]
  exact (measurableSet_gaussianGoodSet d ε).compl

/-- Under $Z \sim \mathrm{stdGaussian}\,E$, the inner product $\langle Z, d\rangle$ is distributed
as $\mathcal{N}(0, \Vert d\Vert_2^2)$ (Appendix F, line 840). -/
theorem stdGaussian_map_inner_right [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (d : E) :
    (stdGaussian E).map (fun z : E ↦ ⟪z, d⟫) =
      gaussianReal 0 (Real.toNNReal (‖d‖ ^ 2)) := by
  have hfun : (fun z : E ↦ ⟪z, d⟫) = ⇑(innerSL ℝ d) := by
    ext z
    simp [real_inner_comm]
  rw [hfun, IsGaussian.map_eq_gaussianReal (innerSL ℝ d),
    integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm]

/-- Under $Z \sim \mathrm{stdGaussian}\,E$, $\langle Z, d\rangle$ has the same law as
$\Vert d\Vert_2 W$ for $W \sim \mathcal{N}(0, 1)$ (Appendix F, lines 841–843). -/
theorem stdGaussian_map_inner_right_eq_map_mul [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (d : E) :
    (stdGaussian E).map (fun z : E ↦ ⟪z, d⟫) =
      (gaussianReal 0 1).map (‖d‖ * ·) := by
  rw [stdGaussian_map_inner_right, gaussianReal_map_const_mul]
  simp only [mul_zero, mul_one]
  congr 1
  ext
  simp [Real.coe_toNNReal _ (sq_nonneg ‖d‖)]

/-- Appendix F privacy-loss tail probability identity (equations (50)–(51), lines 841–847): for
$d \neq 0$, the probability under $Z \sim \mathrm{stdGaussian}\,E$ that
$\frac{\Vert d\Vert_2^2}{2} + \langle Z, d\rangle > \varepsilon$ is
$\mathrm{gaussianQ}\bigl(\frac{\varepsilon}{\Vert d\Vert_2} - \frac{\Vert d\Vert_2}{2}\bigr)$. -/
theorem stdGaussian_measureReal_privacyLoss_gt [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {d : E} (hd : d ≠ 0) (ε : ℝ) :
    (stdGaussian E).real (gaussianBadSet d ε) =
      gaussianQ (ε / ‖d‖ - ‖d‖ / 2) := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hpre : gaussianBadSet d ε =
      (fun z : E ↦ ⟪z, d⟫) ⁻¹' Set.Ioi (ε - ‖d‖ ^ 2 / 2) := by
    ext z
    change ε < ‖d‖ ^ 2 / 2 + ⟪z, d⟫ ↔ ε - ‖d‖ ^ 2 / 2 < ⟪z, d⟫
    constructor <;> intro h <;> linarith
  have hmeas_inner : Measurable (fun z : E ↦ ⟪z, d⟫) :=
    (continuous_id.inner continuous_const).measurable
  rw [hpre, Measure.real_def, ← Measure.map_apply hmeas_inner measurableSet_Ioi,
    stdGaussian_map_inner_right_eq_map_mul,
    Measure.map_apply (measurable_const_mul ‖d‖) measurableSet_Ioi,
    ← Measure.real_def, gaussianQ_eq_measureReal_Ioi]
  congr 1
  ext w
  simp only [Set.mem_preimage, Set.mem_Ioi]
  rw [← div_lt_iff₀' hd_pos]
  have hdiv : (ε - ‖d‖ ^ 2 / 2) / ‖d‖ = ε / ‖d‖ - ‖d‖ / 2 := by
    field_simp [hd_pos.ne']
  rw [hdiv]

/-- The tail probability of `gaussianBadSet d ε` under `stdGaussian E` is invariant under
$d \mapsto -d$. -/
theorem stdGaussian_measureReal_gaussianBadSet_neg [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (d : E) (ε : ℝ) :
    (stdGaussian E).real (gaussianBadSet (-d) ε) =
      (stdGaussian E).real (gaussianBadSet d ε) := by
  have hpre : ∀ v : E, gaussianBadSet v ε =
      (fun z : E ↦ ⟪z, v⟫) ⁻¹' Set.Ioi (ε - ‖v‖ ^ 2 / 2) := by
    intro v
    ext z
    change ε < ‖v‖ ^ 2 / 2 + ⟪z, v⟫ ↔ ε - ‖v‖ ^ 2 / 2 < ⟪z, v⟫
    constructor <;> intro h <;> linarith
  have hmeas_inner : ∀ v : E, Measurable (fun z : E ↦ ⟪z, v⟫) :=
    fun _ ↦ (continuous_id.inner continuous_const).measurable
  rw [hpre (-d), hpre d, Measure.real_def, Measure.real_def,
    ← Measure.map_apply (hmeas_inner (-d)) measurableSet_Ioi,
    ← Measure.map_apply (hmeas_inner d) measurableSet_Ioi,
    stdGaussian_map_inner_right (-d), stdGaussian_map_inner_right d, norm_neg]

/-- When $\Vert d\Vert_2 \le \Delta$ and $\varepsilon \ge 0$, the privacy-loss tail probability is
bounded above by $\mathrm{gaussianQ}\bigl(\frac{\varepsilon}{\Delta} - \frac{\Delta}{2}\bigr)$
(Appendix F, equations (52)–(53), lines 849–855). -/
theorem stdGaussian_measureReal_privacyLoss_gt_le [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {d : E} {Δ ε : ℝ}
    (hdΔ : ‖d‖ ≤ Δ) (hε : 0 ≤ ε) :
    (stdGaussian E).real (gaussianBadSet d ε) ≤
      gaussianQ (ε / Δ - Δ / 2) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hempty : gaussianBadSet (0 : E) ε = ∅ := by
      ext z
      change ε < ‖(0 : E)‖ ^ 2 / 2 + ⟪z, (0 : E)⟫ ↔ False
      simp [hε]
    rw [hempty, measureReal_empty]
    exact gaussianQ_nonneg _
  · rw [stdGaussian_measureReal_privacyLoss_gt hd0 ε]
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    apply antitone_gaussianQ
    have h1 : ε / Δ ≤ ε / ‖d‖ := div_le_div_of_nonneg_left hε hd_pos hdΔ
    have h2 : ‖d‖ / 2 ≤ Δ / 2 := div_le_div_of_nonneg_right hdΔ (by positivity)
    linarith

/-- One-sided Appendix F density-partition inequality (equations (45)–(48) and (55), lines 824–827
and 863–868): for any shift $d \in E$, $\varepsilon \in \mathbb{R}$, and measurable $S \subseteq E$,
$(\mathrm{stdGaussian}\,E).\mathrm{real}\,S \le e^\varepsilon
((\mathrm{stdGaussian}\,E).\mathrm{map}\,(\cdot - d)).\mathrm{real}\,S +
(\mathrm{stdGaussian}\,E).\mathrm{real}\,(\mathrm{gaussianBadSet}\,d\,\varepsilon)$. -/
theorem stdGaussian_measureReal_le_map_sub [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (d : E) (ε : ℝ) {S : Set E} (hS : MeasurableSet S) :
    (stdGaussian E).real S ≤
      Real.exp ε * ((stdGaussian E).map (· - d)).real S +
        (stdGaussian E).real (gaussianBadSet d ε) := by
  have hS1 : MeasurableSet (S ∩ gaussianGoodSet d ε) :=
    hS.inter (measurableSet_gaussianGoodSet d ε)
  have hpart : (stdGaussian E).real S ≤
      (stdGaussian E).real (S ∩ gaussianGoodSet d ε) +
        (stdGaussian E).real (S ∩ gaussianBadSet d ε) := by
    have hsub : S ⊆ (S ∩ gaussianGoodSet d ε) ∪ (S ∩ gaussianBadSet d ε) := by
      intro z hz
      by_cases hgood : z ∈ gaussianGoodSet d ε
      · exact Or.inl ⟨hz, hgood⟩
      · rw [← Set.mem_compl_iff, ← gaussianBadSet_eq_compl] at hgood
        exact Or.inr ⟨hz, hgood⟩
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hbad : (stdGaussian E).real (S ∩ gaussianBadSet d ε) ≤
      (stdGaussian E).real (gaussianBadSet d ε) :=
    measureReal_mono Set.inter_subset_right
  have hgood_bound : (stdGaussian E).real (S ∩ gaussianGoodSet d ε) ≤
      Real.exp ε * ((stdGaussian E).map (· - d)).real S := by
    have hstd : stdGaussian E =
        (volume : Measure E).withDensity
          (fun z ↦ ENNReal.ofReal (stdGaussianDensityReal E z)) := by
      simpa [stdGaussianDensityReal_def] using
        TauCeti.Probability.stdGaussian_eq_withDensity_norm E
    have hshift : (stdGaussian E).map (· - d) =
        (volume : Measure E).withDensity
          (fun z ↦ ENNReal.ofReal (stdGaussianDensityReal E (z + d))) := by
      have hsub_eq : (fun z : E ↦ z - d) = (fun z : E ↦ z + (-d)) := by
        ext z; abel
      rw [hsub_eq, hstd, Measure.map_add_right_withDensity]
      congr 1; ext z; simp [sub_neg_eq_add]
    have hmeas_shift :
        Measurable (fun z : E ↦ ENNReal.ofReal (stdGaussianDensityReal E (z + d))) :=
      (measurable_stdGaussianDensityReal.comp (measurable_id.add_const d)).ennreal_ofReal
    have hineq_enn : (stdGaussian E) (S ∩ gaussianGoodSet d ε) ≤
        ENNReal.ofReal (Real.exp ε) *
          ((stdGaussian E).map (· - d)) (S ∩ gaussianGoodSet d ε) := by
      rw [hshift, hstd, withDensity_apply _ hS1, withDensity_apply _ hS1,
        ← lintegral_const_mul _ hmeas_shift]
      refine setLIntegral_mono (hmeas_shift.const_mul _) fun z hz ↦ ?_
      rw [stdGaussianDensityReal_eq_exp_mul z d,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      gcongr
      exact hz.2
    have hfin : ((stdGaussian E).map (· - d)) (S ∩ gaussianGoodSet d ε) ≠ ⊤ :=
      measure_ne_top _ _
    have hreal : (stdGaussian E).real (S ∩ gaussianGoodSet d ε) ≤
        Real.exp ε * ((stdGaussian E).map (· - d)).real (S ∩ gaussianGoodSet d ε) := by
      rw [Measure.real_def, Measure.real_def,
        ← ENNReal.toReal_ofReal (Real.exp_pos ε).le, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hineq_enn
    exact hreal.trans
      (mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) (Real.exp_pos ε).le)
  linarith

/-- Core Appendix F density-partition theorem (equations (45)–(48) and (55), lines 824–827 and
863–868): for any shift $d \in E$ and $\varepsilon \in \mathbb{R}$, $\mathrm{stdGaussian}\,E$ and
$(\mathrm{stdGaussian}\,E).\mathrm{map}\,(\cdot - d)$ are
$\bigl(\varepsilon, (\mathrm{stdGaussian}\,E).\mathrm{real}\,
(\mathrm{gaussianBadSet}\,d\,\varepsilon)\bigr)$
approximately indistinguishable. -/
theorem isApproxIndistinguishable_stdGaussian_map_sub [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (d : E) (ε : ℝ) :
    IsApproxIndistinguishable ε ((stdGaussian E).real (gaussianBadSet d ε))
      (stdGaussian E) ((stdGaussian E).map (· - d)) := by
  have _ : IsProbabilityMeasure ((stdGaussian E).map (· - d)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [isApproxIndistinguishable_iff_forall]
  intro S hS
  rw [approxIndistinguishableReal_iff]
  refine ⟨stdGaussian_measureReal_le_map_sub d ε hS, ?_⟩
  have hmeas_sub : Measurable (fun z : E ↦ z - d) := by fun_prop
  have hmeas_add : Measurable (fun z : E ↦ z - (-d)) := by fun_prop
  have hrev := stdGaussian_measureReal_le_map_sub (-d) ε (hS.preimage hmeas_sub)
  rw [stdGaussian_measureReal_gaussianBadSet_neg] at hrev
  have h1 : (stdGaussian E).real ((· - d) ⁻¹' S) =
      ((stdGaussian E).map (· - d)).real S := by
    rw [Measure.real_def, Measure.real_def, Measure.map_apply hmeas_sub hS]
  have h2 : ((stdGaussian E).map (· - (-d))).real ((· - d) ⁻¹' S) =
      (stdGaussian E).real S := by
    have hmap : ((stdGaussian E).map (· - (-d))).map (· - d) = stdGaussian E := by
      rw [Measure.map_map hmeas_sub hmeas_add]
      have hid : ((fun z : E ↦ z - d) ∘ (fun z : E ↦ z - (-d))) = id := by
        ext z; simp
      rw [hid, Measure.map_id]
    rw [Measure.real_def, ← Measure.map_apply hmeas_sub hS, hmap, ← Measure.real_def]
  rwa [h1, h2] at hrev

/-- Shifted isotropic Gaussian indistinguishability theorem (Appendix F, lines 801–870): for any
$u, v \in E$ with $\Vert u - v\Vert_2 \le \Delta$ ($\Delta > 0$), noise scale $\sigma > 0$,
$\varepsilon \ge 0$, and $\delta \ge \mathrm{gaussianQ}\bigl(\frac{\sigma \varepsilon}{\Delta} -
\frac{\Delta}{2\sigma}\bigr)$, the shifted Gaussian distributions $u + \sigma Z$ and $v + \sigma Z$
($Z \sim \mathrm{stdGaussian}\,E$) satisfy `IsApproxIndistinguishable ε δ`. -/
theorem isApproxIndistinguishable_map_add_smul_stdGaussian [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {u v : E} {Δ σ ε δ : ℝ} (hΔ : 0 < Δ) (hσ : 0 < σ) (hε : 0 ≤ ε)
    (huv : ‖u - v‖ ≤ Δ)
    (hδ : gaussianQ (σ * ε / Δ - Δ / (2 * σ)) ≤ δ) :
    IsApproxIndistinguishable ε δ
      ((stdGaussian E).map (fun z ↦ u + σ • z))
      ((stdGaussian E).map (fun z ↦ v + σ • z)) := by
  let d : E := σ⁻¹ • (u - v)
  have hd_norm : ‖d‖ = ‖u - v‖ / σ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ), div_eq_inv_mul]
  have hd_le : ‖d‖ ≤ Δ / σ := by
    rw [hd_norm]
    exact div_le_div_of_nonneg_right huv hσ.le
  have hbase : IsApproxIndistinguishable ε ((stdGaussian E).real (gaussianBadSet d ε))
      (stdGaussian E) ((stdGaussian E).map (· - d)) :=
    isApproxIndistinguishable_stdGaussian_map_sub d ε
  have htail : (stdGaussian E).real (gaussianBadSet d ε) ≤ δ := by
    have h1 := stdGaussian_measureReal_privacyLoss_gt_le hd_le hε
    have hrew : ε / (Δ / σ) - (Δ / σ) / 2 = σ * ε / Δ - Δ / (2 * σ) := by
      field_simp [hσ.ne', hΔ.ne']
    rw [hrew] at h1
    exact h1.trans hδ
  have hmono := hbase.mono le_rfl htail
  have hmeas : Measurable (fun z : E ↦ u + σ • z) := by fun_prop
  have hmap := hmono.map hmeas
  have hcomp : ((stdGaussian E).map (· - d)).map (fun z : E ↦ u + σ • z) =
      (stdGaussian E).map (fun z ↦ v + σ • z) := by
    rw [Measure.map_map hmeas (by fun_prop)]
    congr 1
    ext z
    simp only [Function.comp_apply, d, smul_sub, smul_inv_smul₀ hσ.ne']
    abel
  rwa [hcomp] at hmap

end GaussianPrivacyLoss

/-! ### Definition 4 & Theorem 2: The Gauss-Output Mechanism -/

section GaussOutputMechanism

variable {ι₁ ι₂ : Type*} [Fintype ι₂]

/-- Coordinatewise noise variance
$\sigma^2 = 2 \ln\bigl(\frac{1.25}{\delta}\bigr) \frac{(\alpha \mu_C)^2}{\varepsilon^2}$ of the
Gauss-Output mechanism (Definition 4, line 379 and Appendix F, line 792). -/
noncomputable def gaussOutputVariance (μ_C α ε δ : ℝ) : ℝ :=
  2 * Real.log (1.25 / δ) * (α * μ_C) ^ 2 / ε ^ 2

/-- Unfolding formula for `gaussOutputVariance`. -/
lemma gaussOutputVariance_def (μ_C α ε δ : ℝ) :
    gaussOutputVariance μ_C α ε δ =
      2 * Real.log (1.25 / δ) * (α * μ_C) ^ 2 / ε ^ 2 := rfl

/-- Coordinatewise standard deviation
$\sigma = \sqrt{2 \ln\bigl(\frac{1.25}{\delta}\bigr)} \frac{\alpha \mu_C}{\varepsilon}$ of the
Gauss-Output mechanism (Appendix F, line 861). -/
noncomputable def gaussOutputScale (μ_C α ε δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (1.25 / δ)) * (α * μ_C) / ε

/-- Unfolding formula for `gaussOutputScale`. -/
lemma gaussOutputScale_def (μ_C α ε δ : ℝ) :
    gaussOutputScale μ_C α ε δ =
      Real.sqrt (2 * Real.log (1.25 / δ)) * (α * μ_C) / ε := rfl

/-- Positivity of `gaussOutputScale` when $\mu_C, \alpha, \varepsilon > 0$ and
$0 < \delta < 1.25$. -/
lemma gaussOutputScale_pos {μ_C α ε δ : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1.25) :
    0 < gaussOutputScale μ_C α ε δ := by
  rw [gaussOutputScale_def]
  have hlog : 0 < Real.log (1.25 / δ) :=
    Real.log_pos ((one_lt_div hδ₀).mpr hδ₁)
  positivity

/-- When $0 < \delta \le 1.25$, the square of `gaussOutputScale` equals `gaussOutputVariance`. -/
theorem gaussOutputScale_sq {μ_C α ε δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1.25) :
    gaussOutputScale μ_C α ε δ ^ 2 = gaussOutputVariance μ_C α ε δ := by
  rw [gaussOutputScale_def, gaussOutputVariance_def, div_pow, mul_pow]
  have hlog : 0 ≤ 2 * Real.log (1.25 / δ) :=
    mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div hδ₀).mpr hδ₁))
  rw [Real.sq_sqrt hlog]

/-- Isotropic Gaussian distribution $\mathcal{N}(u, \sigma^2 I)$ on `EuclideanSpace ℝ ι₂`, defined
as the law of $u + \sigma Z$ for $Z \sim \mathrm{stdGaussian}\,(\mathrm{EuclideanSpace}\,\mathbb{R}
\,\iota_2)$. -/
noncomputable def gaussianEuclideanMeasure (u : EuclideanSpace ℝ ι₂) (σ : ℝ) :
    Measure (EuclideanSpace ℝ ι₂) :=
  (stdGaussian (EuclideanSpace ℝ ι₂)).map (fun z ↦ u + σ • z)

/-- Unfolding formula for `gaussianEuclideanMeasure`. -/
lemma gaussianEuclideanMeasure_def (u : EuclideanSpace ℝ ι₂) (σ : ℝ) :
    gaussianEuclideanMeasure u σ =
      (stdGaussian (EuclideanSpace ℝ ι₂)).map (fun z ↦ u + σ • z) := rfl

/-- Product Gaussian distribution $\prod_{i \in \iota_2} \mathcal{N}(u_i, \sigma^2)$ on
$\iota_2 \to \mathbb{R}$. -/
noncomputable def gaussianPiMeasure (u : ι₂ → ℝ) (σ : ℝ) : Measure (ι₂ → ℝ) :=
  Measure.pi fun i : ι₂ ↦ gaussianReal (u i) (Real.toNNReal (σ ^ 2))

/-- Unfolding formula for `gaussianPiMeasure`. -/
lemma gaussianPiMeasure_def (u : ι₂ → ℝ) (σ : ℝ) :
    gaussianPiMeasure u σ =
      Measure.pi fun i : ι₂ ↦ gaussianReal (u i) (Real.toNNReal (σ ^ 2)) := rfl

/-- Every `gaussianEuclideanMeasure u σ` is a probability measure. -/
instance isProbabilityMeasure_gaussianEuclideanMeasure (u : EuclideanSpace ℝ ι₂) (σ : ℝ) :
    IsProbabilityMeasure (gaussianEuclideanMeasure u σ) := by
  rw [gaussianEuclideanMeasure_def]
  have hmeas : Measurable (fun z : EuclideanSpace ℝ ι₂ ↦ u + σ • z) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Every `gaussianPiMeasure u σ` is a probability measure. -/
instance isProbabilityMeasure_gaussianPiMeasure (u : ι₂ → ℝ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianPiMeasure u σ) := by
  rw [gaussianPiMeasure_def]
  infer_instance

/-- Equivalence between `gaussianEuclideanMeasure u σ` and Mathlib's
`multivariateGaussian u (σ ^ 2 • 1)`. -/
theorem gaussianEuclideanMeasure_eq_multivariateGaussian [DecidableEq ι₂]
    (u : EuclideanSpace ℝ ι₂) (σ : ℝ) :
    gaussianEuclideanMeasure u σ =
      multivariateGaussian u ((σ ^ 2) • (1 : Matrix ι₂ ι₂ ℝ)) := by
  rw [gaussianEuclideanMeasure_def, ← multivariateGaussian_zero_one,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one u σ]
  simp

/-- Equivalence between `gaussianEuclideanMeasure u σ` and the pushforward of the i.i.d. coordinate
Gaussian measure `gaussianPiMeasure u σ` under `WithLp.toLp 2` (Definition 4, lines 377–379). -/
theorem gaussianEuclideanMeasure_eq_map_gaussianPiMeasure
    (u : EuclideanSpace ℝ ι₂) (σ : ℝ) :
    gaussianEuclideanMeasure u σ =
      (gaussianPiMeasure (WithLp.ofLp u) σ).map (WithLp.toLp 2) := by
  classical
  rw [gaussianEuclideanMeasure_def, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 (ι₂ → ℝ))]
  have hpi : (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).map
      (fun z : ι₂ → ℝ ↦ fun i : ι₂ ↦ u i + σ * z i) =
      gaussianPiMeasure (WithLp.ofLp u) σ := by
    have h := MeasureTheory.Measure.pi_map_pi
      (μ := fun _ : ι₂ ↦ gaussianReal 0 1)
      (f := fun i : ι₂ ↦ fun x : ℝ ↦ u i + σ * x)
      (fun _ ↦ (by fun_prop : Measurable fun x : ℝ ↦ _ + _ * x).aemeasurable)
    rw [h, gaussianPiMeasure_def]
    congr 1
    ext i : 1
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    congr 1
    ext
    simp [Real.coe_toNNReal _ (sq_nonneg σ)]
  rw [← hpi, Measure.map_map (WithLp.measurable_toLp 2 (ι₂ → ℝ)) (by fun_prop)]
  rfl

/-- Pushing `gaussianEuclideanMeasure u σ` to coordinates via `WithLp.ofLp` recovers
`gaussianPiMeasure (WithLp.ofLp u) σ`. -/
theorem gaussianEuclideanMeasure_map_ofLp (u : EuclideanSpace ℝ ι₂) (σ : ℝ) :
    (gaussianEuclideanMeasure u σ).map WithLp.ofLp =
      gaussianPiMeasure (WithLp.ofLp u) σ := by
  rw [gaussianEuclideanMeasure_eq_map_gaussianPiMeasure,
    Measure.map_map (WithLp.measurable_ofLp 2 (ι₂ → ℝ))
      (WithLp.measurable_toLp 2 (ι₂ → ℝ))]
  exact Measure.map_id

/-- **Definition 4 (Gauss-Output Mechanism on $\ell_2$ Euclidean space, lines 374–380, equation
(10))**:
given any pre-trained model $C : \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota_1 \to
\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota_2$, `gaussOutputMechanism C μ_C α ε δ x` releases
$C(x) + Z_2$ where $Z_2$ has i.i.d. $\mathcal{N}(0, \sigma^2)$ entries with
$\sigma^2 = 2 \ln(1.25 / \delta) (\alpha \mu_C)^2 / \varepsilon^2$. -/
noncomputable def gaussOutputMechanism
    (C : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂) (μ_C α ε δ : ℝ)
    (x : EuclideanSpace ℝ ι₁) : Measure (EuclideanSpace ℝ ι₂) :=
  gaussianEuclideanMeasure (C x) (gaussOutputScale μ_C α ε δ)

/-- Unfolding formula for `gaussOutputMechanism`. -/
lemma gaussOutputMechanism_def
    (C : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂) (μ_C α ε δ : ℝ)
    (x : EuclideanSpace ℝ ι₁) :
    gaussOutputMechanism C μ_C α ε δ x =
      gaussianEuclideanMeasure (C x) (gaussOutputScale μ_C α ε δ) := rfl

/-- Every output distribution of `gaussOutputMechanism` is a probability measure. -/
instance isProbabilityMeasure_gaussOutputMechanism
    (C : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂) (μ_C α ε δ : ℝ)
    (x : EuclideanSpace ℝ ι₁) :
    IsProbabilityMeasure (gaussOutputMechanism C μ_C α ε δ x) := by
  rw [gaussOutputMechanism_def]
  infer_instance

/-- **Definition 4 (Gauss-Output Mechanism on coordinate space $\iota_2 \to \mathbb{R}$)**:
coordinatewise product Gaussian representation of the Gauss-Output mechanism. -/
noncomputable def gaussOutputPiMechanism
    (C : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂) (μ_C α ε δ : ℝ)
    (x : EuclideanSpace ℝ ι₁) : Measure (ι₂ → ℝ) :=
  gaussianPiMeasure (WithLp.ofLp (C x)) (gaussOutputScale μ_C α ε δ)

/-- Unfolding formula for `gaussOutputPiMechanism`. -/
lemma gaussOutputPiMechanism_def
    (C : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂) (μ_C α ε δ : ℝ)
    (x : EuclideanSpace ℝ ι₁) :
    gaussOutputPiMechanism C μ_C α ε δ x =
      gaussianPiMeasure (WithLp.ofLp (C x)) (gaussOutputScale μ_C α ε δ) := rfl

/-- When $0 < \delta \le 1.25$, `gaussOutputMechanism` is identically
`multivariateGaussian (C x) (gaussOutputVariance μ_C α ε δ • 1)`. -/
theorem gaussOutputMechanism_eq_multivariateGaussian [DecidableEq ι₂]
    (C : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂) {μ_C α ε δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1.25) (x : EuclideanSpace ℝ ι₁) :
    gaussOutputMechanism C μ_C α ε δ x =
      multivariateGaussian (C x)
        (gaussOutputVariance μ_C α ε δ • (1 : Matrix ι₂ ι₂ ℝ)) := by
  rw [gaussOutputMechanism_def, gaussianEuclideanMeasure_eq_multivariateGaussian,
    gaussOutputScale_sq hδ₀ hδ₁]

/-- Equivalence between `gaussOutputMechanism` and the pushforward of `gaussOutputPiMechanism`
under `WithLp.toLp 2`. -/
theorem gaussOutputMechanism_eq_map_pi
    (C : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂) (μ_C α ε δ : ℝ)
    (x : EuclideanSpace ℝ ι₁) :
    gaussOutputMechanism C μ_C α ε δ x =
      (gaussOutputPiMechanism C μ_C α ε δ x).map (WithLp.toLp 2) :=
  gaussianEuclideanMeasure_eq_map_gaussianPiMeasure (C x) (gaussOutputScale μ_C α ε δ)

/-- **Theorem 2 for general noise scale $\sigma > 0$ (one-sided Gaussian tail bound, Appendix F)**:
if $C : \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota_1 \to
\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota_2$ has $\ell_2$ global Lipschitz constant $\mu_C > 0$,
$\alpha, \sigma > 0$, $\varepsilon \ge 0$, and
$\mathrm{gaussianQ}\bigl(\frac{\sigma \varepsilon}{\alpha \mu_C} -
\frac{\alpha \mu_C}{2\sigma}\bigr) \le \delta$, then the Gaussian output perturbation mechanism
$x \mapsto C(x) + \sigma Z$ satisfies $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy. -/
theorem isApproxInferencePrivate_gaussOutputScale_of_gaussianQ_le [Fintype ι₁]
    {C : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂} {μ_C α σ ε δ : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hC : IsGlobalLpLipschitz C μ_C)
    (hδ : gaussianQ (σ * ε / (α * μ_C) - (α * μ_C) / (2 * σ)) ≤ δ) :
    IsApproxInferencePrivate
      (fun x ↦ gaussianEuclideanMeasure (C x) σ) ε δ α := by
  intro x_a x_b hdist
  have hlip : ‖C x_a - C x_b‖ ≤ α * μ_C :=
    hC.norm_sub_le_mul_of_dist_le hμ.le hdist
  exact isApproxIndistinguishable_map_add_smul_stdGaussian
    (mul_pos hα hμ) hσ hε hlip hδ

/-- **Theorem 2 for general noise scale $\sigma > 0$ (two-sided Gaussian tail bound, Appendix F
equations (53)–(55))**:
if $2\,\mathrm{gaussianQ}\bigl(\frac{\sigma \varepsilon}{\alpha \mu_C} -
\frac{\alpha \mu_C}{2\sigma}\bigr) \le \delta$, then $x \mapsto C(x) + \sigma Z$ satisfies
$\{(\varepsilon, \delta), \alpha\}$ Inference Privacy. -/
theorem isApproxInferencePrivate_gaussOutputScale_of_two_mul_gaussianQ_le [Fintype ι₁]
    {C : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂} {μ_C α σ ε δ : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hC : IsGlobalLpLipschitz C μ_C)
    (hδ : 2 * gaussianQ (σ * ε / (α * μ_C) - (α * μ_C) / (2 * σ)) ≤ δ) :
    IsApproxInferencePrivate
      (fun x ↦ gaussianEuclideanMeasure (C x) σ) ε δ α := by
  refine isApproxInferencePrivate_gaussOutputScale_of_gaussianQ_le hμ hα hσ hε hC ?_
  have hq : 0 ≤ gaussianQ (σ * ε / (α * μ_C) - (α * μ_C) / (2 * σ)) :=
    gaussianQ_nonneg _
  linarith

/-- Dwork–Roth Gaussian tail bound for `gaussOutputScale`: when $\mu_C, \alpha, \varepsilon > 0$,
$0 < \delta < 1.25$, $\varepsilon \le 2 \ln(5 / 2)$, and $\varepsilon \le 4 \ln(1.25 / \delta)$,
setting $\sigma = \mathrm{gaussOutputScale}\,\mu_C\,\alpha\,\varepsilon\,\delta$ satisfies
$\mathrm{gaussianQ}\bigl(\frac{\sigma \varepsilon}{\alpha \mu_C} -
\frac{\alpha \mu_C}{2\sigma}\bigr) \le \delta$. -/
theorem gaussianQ_gaussOutputScale_le_delta {μ_C α ε δ : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1.25)
    (hε_top : ε ≤ 2 * Real.log (5 / 2))
    (hε_log : ε ≤ 4 * Real.log (1.25 / δ)) :
    gaussianQ
      (gaussOutputScale μ_C α ε δ * ε / (α * μ_C) -
        (α * μ_C) / (2 * gaussOutputScale μ_C α ε δ)) ≤ δ := by
  let c : ℝ := Real.sqrt (2 * Real.log (1.25 / δ))
  have hlog_pos : 0 < Real.log (1.25 / δ) :=
    Real.log_pos ((one_lt_div hδ₀).mpr hδ₁)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 2 * Real.log (1.25 / δ) :=
    Real.sq_sqrt (by positivity)
  have hΔ_pos : 0 < α * μ_C := mul_pos hα hμ
  have hσ_eq : gaussOutputScale μ_C α ε δ = c * (α * μ_C) / ε := rfl
  have hthresh : gaussOutputScale μ_C α ε δ * ε / (α * μ_C) -
      (α * μ_C) / (2 * gaussOutputScale μ_C α ε δ) = c - ε / (2 * c) := by
    rw [hσ_eq]
    field_simp [hΔ_pos.ne', hε.ne', hc_pos.ne']
  rw [hthresh]
  have ht_nonneg : 0 ≤ c - ε / (2 * c) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    calc
      ε ≤ 4 * Real.log (1.25 / δ) := hε_log
      _ = c * (2 * c) := by
        calc
          4 * Real.log (1.25 / δ) = 2 * (2 * Real.log (1.25 / δ)) := by ring
          _ = 2 * c ^ 2 := by rw [hc_sq]
          _ = c * (2 * c) := by ring
  have hmills := gaussianQ_le_half_mul_exp_neg_sq_div_two ht_nonneg
  have hexp_le : -(c - ε / (2 * c)) ^ 2 / 2 ≤ -Real.log (1.25 / δ) + ε / 2 := by
    have hsq : (c - ε / (2 * c)) ^ 2 = c ^ 2 - ε + (ε / (2 * c)) ^ 2 := by
      field_simp [hc_pos.ne']
      ring
    have hnonneg : 0 ≤ (ε / (2 * c)) ^ 2 := sq_nonneg _
    rw [hsq, hc_sq]
    linarith
  calc
    gaussianQ (c - ε / (2 * c))
        ≤ (1 / 2) * Real.exp (-(c - ε / (2 * c)) ^ 2 / 2) := hmills
    _ ≤ (1 / 2) * Real.exp (-Real.log (1.25 / δ) + ε / 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    _ = (1 / 2) * ((1.25 / δ)⁻¹ * Real.exp (ε / 2)) := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ₀)]
    _ = δ * ((2 / 5) * Real.exp (ε / 2)) := by
      rw [inv_div]
      ring
    _ ≤ δ * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ hδ₀.le
      have hexp2 : Real.exp (ε / 2) ≤ 5 / 2 := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 5 / 2)]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
    _ = δ := mul_one δ

/-- In the full classical Dwork–Roth differential-privacy regime $\varepsilon \in (0, 1]$ and
$\delta \in (0, 1)$, setting
$\sigma = \mathrm{gaussOutputScale}\,\mu_C\,\alpha\,\varepsilon\,\delta$ satisfies
$\mathrm{gaussianQ}\bigl(\frac{\sigma \varepsilon}{\alpha \mu_C} -
\frac{\alpha \mu_C}{2\sigma}\bigr) \le \delta$ (via
`InformationTheory.gaussianQ_sub_le_of_kappa_sq`). -/
theorem gaussianQ_gaussOutputScale_le_delta_of_le_one {μ_C α ε δ : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    gaussianQ
      (gaussOutputScale μ_C α ε δ * ε / (α * μ_C) -
        (α * μ_C) / (2 * gaussOutputScale μ_C α ε δ)) ≤ δ := by
  let κ : ℝ := Real.sqrt (2 * Real.log (1.25 / δ))
  have hlog_pos : 0 < Real.log (1.25 / δ) :=
    Real.log_pos ((one_lt_div hδ₀).mpr (hδ₁.trans (by norm_num)))
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  have hκ_sq : κ ^ 2 = 2 * Real.log (1.25 / δ) := Real.sq_sqrt (by positivity)
  have hΔ_pos : 0 < α * μ_C := mul_pos hα hμ
  have hthresh : gaussOutputScale μ_C α ε δ * ε / (α * μ_C) -
      (α * μ_C) / (2 * gaussOutputScale μ_C α ε δ) = ε / (ε / κ) - (ε / κ) / 2 := by
    rw [gaussOutputScale_def]
    change κ * (α * μ_C) / ε * ε / (α * μ_C) -
        (α * μ_C) / (2 * (κ * (α * μ_C) / ε)) = ε / (ε / κ) - (ε / κ) / 2
    field_simp [hΔ_pos.ne', hε₀.ne', hκ_pos.ne']
  rw [hthresh]
  exact gaussianQ_sub_le_of_kappa_sq hε₁ hδ₀ hδ₁ hκ_pos (le_of_eq hκ_sq.symm)
    (div_pos hε₀ hκ_pos) le_rfl

/-- **Theorem 2 (Gauss-Output Mechanism satisfies $\{(\varepsilon, \delta), \alpha\}$ Inference
Privacy, lines 384–386 & Appendix F)**:
for any $\ell_2$ $\mu_C$-Lipschitz model
$C : \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota_1 \to
\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota_2$ with $\mu_C, \alpha > 0$,
$\varepsilon \in (0, 1]$, and $\delta \in (0, 1)$, `gaussOutputMechanism C μ_C α ε δ`
satisfies $\{(\varepsilon, \delta), \alpha\}$ Inference Privacy. -/
theorem isApproxInferencePrivate_gaussOutputMechanism [Fintype ι₁]
    {C : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂} {μ_C α ε δ : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hC : IsGlobalLpLipschitz C μ_C) :
    IsApproxInferencePrivate (gaussOutputMechanism C μ_C α ε δ) ε δ α :=
  isApproxInferencePrivate_gaussOutputScale_of_gaussianQ_le hμ hα
    (gaussOutputScale_pos hμ hα hε₀ hδ₀ (hδ₁.trans (by norm_num)))
    hε₀.le hC
    (gaussianQ_gaussOutputScale_le_delta_of_le_one hμ hα hε₀ hε₁ hδ₀ hδ₁)

/-- **Theorem 2 on coordinate space $\iota_2 \to \mathbb{R}$**:
under the hypotheses of `isApproxInferencePrivate_gaussOutputMechanism`,
`gaussOutputPiMechanism C μ_C α ε δ` satisfies $\{(\varepsilon, \delta), \alpha\}$ Inference
Privacy. -/
theorem isApproxInferencePrivate_gaussOutputPiMechanism [Fintype ι₁]
    {C : EuclideanSpace ℝ ι₁ → EuclideanSpace ℝ ι₂} {μ_C α ε δ : ℝ}
    (hμ : 0 < μ_C) (hα : 0 < α) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hC : IsGlobalLpLipschitz C μ_C) :
    IsApproxInferencePrivate (gaussOutputPiMechanism C μ_C α ε δ) ε δ α := by
  have h := (isApproxInferencePrivate_gaussOutputMechanism hμ hα hε₀ hε₁ hδ₀ hδ₁ hC).map
    (WithLp.measurable_ofLp 2 (ι₂ → ℝ))
  have heq : (fun x ↦ (gaussOutputMechanism C μ_C α ε δ x).map WithLp.ofLp) =
      gaussOutputPiMechanism C μ_C α ε δ := by
    ext x : 1
    exact gaussianEuclideanMeasure_map_ofLp (C x) (gaussOutputScale μ_C α ε δ)
  rwa [heq] at h

end GaussOutputMechanism

end Papers.arxiv_2411_18746
