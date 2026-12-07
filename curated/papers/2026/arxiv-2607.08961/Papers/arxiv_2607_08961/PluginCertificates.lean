module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berkay Anahtarci, "NL-PAC: Specification
   Ambiguity and Certified Minimax Risk Floors in LLM-Mediated Supervision", arXiv:2607.08961
   (v1), https://arxiv.org/abs/2607.08961v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08961.ExposedCertificates

import PaperLib.Probability.Coupling.MaximalCoupling

/-!
# Sampled-Decoding Certificates, Margin Necessity, and Moderation Instantiation for NL-PAC

This module formalizes sampled-decoding plug-in certificates, the necessity of a positive
threshold margin, confidence-budget splitting, and concrete non-degenerate domain instantiations:

1. **Sampled-decoding carriers and plug-in radius**: `kernelScore`, `sampleKernel`,
   `empDecodingProb`, `pluginAdmissibleSet`, `IsMarginSafe`, `marginMass` ($\kappa(\xi)$),
   `pluginDepthTerm` ($2Ce^{-2r\xi^2}$), `pluginErrorMass` ($q_r(\xi)$), `pluginOverlapRadius`
   ($\varepsilon_{N,r}(\xi)$), `pluginOverlapStat` ($\widehat D^\star_{\mathrm{plug}}$),
   `pluginMultiplicityStat` ($\widehat V^\star_{\mathrm{plug}}$), and `pluginJointCertificate`
   ($C_{\mathrm{joint}}^{\mathrm{plug}}$).
2. **Plug-in master statistic and depth prescription**:
   `prob_pluginAdmissibleSet_ne_admissibleSet_le`, `abs_integral_plugin_sub_exact_le`,
   `plugin_dstar_certificate`, `pluginDepthTerm_le_marginMass_of_le_r`, and
   `pluginDepthTerm_le_of_le_r`.
3. **Threshold-margin necessity & split-budget audit**: `margin_necessity_tv_bound`,
   `margin_necessity_risk_floor`, `plugin_end_to_end_split_certificate`,
   `plugin_vstar_certificate`, and `plugin_vstar_split_certificate`.
4. **Content moderation example & ternary non-vacuity check**: concrete formalization of
   `\label{ex:moderation}` (`ModerationComment`, `ToxicityLabel`, `moderationProb`,
   `literalModerationRule`, `pragmaticModerationRule`, `moderationScoreKernel`, `moderationOracle`)
   plus a 3-label model verifying strict improvement of `jointExactValueCertificate` and joint
   intended-domain non-vacuity of the main certificate hypotheses.

## Main declarations

- `Papers.arxiv_2607_08961.kernelScore`, `Papers.arxiv_2607_08961.sampleKernel`,
  `Papers.arxiv_2607_08961.empDecodingProb`, `Papers.arxiv_2607_08961.pluginAdmissibleSet`,
  `Papers.arxiv_2607_08961.marginMass`, `Papers.arxiv_2607_08961.pluginOverlapRadius`,
  `Papers.arxiv_2607_08961.pluginOverlapStat`,
  `Papers.arxiv_2607_08961.pluginMultiplicityStat`,
  `Papers.arxiv_2607_08961.pluginJointCertificate`.
- `Papers.arxiv_2607_08961.plugin_dstar_certificate`,
  `Papers.arxiv_2607_08961.pluginDepthTerm_le_marginMass_of_le_r`,
  `Papers.arxiv_2607_08961.pluginDepthTerm_le_of_le_r`.
- `Papers.arxiv_2607_08961.margin_necessity_tv_bound`,
  `Papers.arxiv_2607_08961.margin_necessity_risk_floor`,
  `Papers.arxiv_2607_08961.plugin_end_to_end_split_certificate`,
  `Papers.arxiv_2607_08961.plugin_vstar_certificate`,
  `Papers.arxiv_2607_08961.plugin_vstar_split_certificate`.
- `Papers.arxiv_2607_08961.moderation_example_joint_certificate`,
  `Papers.arxiv_2607_08961.ternary_strict_vstar_improvement`.

## Source correspondence

Corresponds to Section 2.1, Section 4.3,
Section 4.4, Section 4.5, and Appendix B.3 of
`arXiv:2607.08961v1`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_08961

variable {X Y Tok S_NL J_NL : Type*}

private lemma probReal_le_one_plug {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} : μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma measurableSet_finite_pi {r : ℕ} [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [Finite Y] (s : Set (Fin r → Y)) : MeasurableSet s := by
  classical
  have hs : s = ⋃ v ∈ s.toFinite.toFinset, ({v} : Set (Fin r → Y)) := by
    ext x; simp
  rw [hs]
  exact Finset.measurableSet_biUnion _ fun v _ ↦ MeasurableSet.singleton v

/-! ### Sampled-decoding channel, plug-in sets, and audit statistics -/

section SampledDecodingDefs

/-- Label probability map $(y, x) \mapsto \pi(y \mid x)$ extracted from a Markov decoding kernel
$\pi_{\mathrm{ker}} : \mathcal{X} \to \Delta(\mathcal{Y})$. -/
noncomputable def kernelScore [MeasurableSpace X] [MeasurableSpace Y] (πKer : Kernel X Y)
    (y : Y) (x : X) : ℝ :=
  (πKer x).real {y}

/-- Definitional unfolding of `kernelScore`. -/
lemma kernelScore_def [MeasurableSpace X] [MeasurableSpace Y] (πKer : Kernel X Y)
    (y : Y) (x : X) : kernelScore πKer y x = (πKer x).real {y} := by unfold kernelScore; rfl

/-- Any Markov decoding kernel induces an `IsAdmissibilityMeasurable` score function. -/
lemma isAdmissibilityMeasurable_kernelScore [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] (πKer : Kernel X Y) :
    IsAdmissibilityMeasurable (kernelScore πKer) := fun y ↦ by
  rw [show kernelScore πKer y = fun x ↦ (πKer x).real {y} from
    funext fun x ↦ kernelScore_def πKer y x]
  exact (πKer.measurable_coe (MeasurableSet.singleton y)).ennreal_toReal

/-- Consistency with `admissibilityScore` when `πKer` pulls back `decodedLabelKernel` along
`prompt fNL`. -/
lemma kernelScore_comap_decodedLabelKernel [MeasurableSpace Tok] [MeasurableSpace X]
    [MeasurableSpace Y] (llm : Kernel (List Tok) (List Tok)) (verbalizer : Kernel (List Tok) Y)
    (prompt : S_NL → X → List Tok) (fNL : S_NL) (hprompt : Measurable (prompt fNL)) :
    kernelScore ((decodedLabelKernel llm verbalizer).comap (prompt fNL) hprompt) =
      admissibilityScore llm verbalizer prompt fNL := by
  ext y x; simp [kernelScore_def, admissibilityScore_def]

/-- $r$-fold i.i.d. decoding kernel $x \mapsto \pi_{\mathrm{ker}}(\cdot \mid x)^{\otimes r}$ on
$\mathrm{Fin}\, r \to \mathcal{Y}$. -/
noncomputable def sampleKernel [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Fintype Y] (πKer : Kernel X Y) [IsMarkovKernel πKer]
    (r : ℕ) : Kernel X (Fin r → Y) where
  toFun x := Measure.pi (fun _ : Fin r ↦ πKer x)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    let sFin : Finset (Fin r → Y) := s.toFinite.toFinset
    have hdisj : (sFin : Set (Fin r → Y)).PairwiseDisjoint (fun v ↦ ({v} : Set (Fin r → Y))) :=
      fun u _ v _ huv ↦ Set.disjoint_singleton.mpr huv
    have hunion : (⋃ v ∈ sFin, ({v} : Set (Fin r → Y))) = s := by ext x; simp [sFin]
    have heq : (fun x : X ↦ Measure.pi (fun _ : Fin r ↦ πKer x) s) =
        fun x ↦ ∑ v ∈ sFin, ∏ t : Fin r, πKer x {v t} := by
      ext x
      rw [← hunion, measure_biUnion_finset hdisj (fun v _ ↦ MeasurableSet.singleton v)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hrect :
          ({v} : Set (Fin r → Y)) = Set.pi Set.univ (fun t : Fin r ↦ ({v t} : Set Y)) := by
        ext w; simp [funext_iff]
      rw [hrect, Measure.pi_pi]
    rw [heq]
    exact Finset.measurable_sum sFin fun v _ ↦ Finset.measurable_prod Finset.univ fun t _ ↦
      πKer.measurable_coe (MeasurableSet.singleton (v t))

/-- Definitional unfolding of `sampleKernel`. -/
lemma sampleKernel_apply [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [Fintype Y] (πKer : Kernel X Y) [IsMarkovKernel πKer] (r : ℕ) (x : X) :
    sampleKernel πKer r x = Measure.pi (fun _ : Fin r ↦ πKer x) := by unfold sampleKernel; rfl

instance instIsMarkovKernelSampleKernel [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Fintype Y] (πKer : Kernel X Y) [IsMarkovKernel πKer]
    (r : ℕ) : IsMarkovKernel (sampleKernel πKer r) where
  isProbabilityMeasure x := by
    rw [sampleKernel_apply]; infer_instance

/-- Empirical decoding probability
$\widehat\pi(y) := \frac{1}{r} \sum_{t=1}^r \mathbf{1}\{y_t = y\}$
from $r$ i.i.d. label draws. -/
noncomputable def empDecodingProb {r : ℕ} (y : Y) (ys : Fin r → Y) : ℝ := by
  classical exact empMean (fun u : Y ↦ if u = y then (1 : ℝ) else 0) ys

/-- Definitional unfolding of `empDecodingProb`. -/
lemma empDecodingProb_def {r : ℕ} (y : Y) (ys : Fin r → Y) :
    empDecodingProb y ys = by
      classical exact empMean (fun u : Y ↦ if u = y then (1 : ℝ) else 0) ys := by
  unfold empDecodingProb; rfl

/-- $r$-sample plug-in admissible set $\widehat A_\tau(y_{1:r}) :=
\{y \in \mathcal{Y} : \widehat\pi(y) \ge \tau\}$. -/
noncomputable def pluginAdmissibleSet {r : ℕ} [Fintype Y] (τ : ℝ) (ys : Fin r → Y) : Finset Y :=
  Finset.univ.filter (fun y ↦ τ ≤ empDecodingProb y ys)

/-- Definitional unfolding of `pluginAdmissibleSet`. -/
lemma pluginAdmissibleSet_def {r : ℕ} [Fintype Y] (τ : ℝ) (ys : Fin r → Y) :
    pluginAdmissibleSet τ ys = Finset.univ.filter (fun y ↦ τ ≤ empDecodingProb y ys) := by
  unfold pluginAdmissibleSet; rfl

/-- Membership characterization for `pluginAdmissibleSet`. -/
@[simp, grind =]
lemma mem_pluginAdmissibleSet {r : ℕ} [Fintype Y] {τ : ℝ} {ys : Fin r → Y} {y : Y} :
    y ∈ pluginAdmissibleSet τ ys ↔ τ ≤ empDecodingProb y ys := by
  simp [pluginAdmissibleSet_def]

private lemma measurable_pluginAdmissibleSet_comp [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Fintype Y] (τ : ℝ) (r : ℕ) (F : Finset Y → ℝ) :
    Measurable (fun p : X × (Fin r → Y) ↦ F (pluginAdmissibleSet τ p.2)) := by
  classical
  have heq : (fun p : X × (Fin r → Y) ↦ F (pluginAdmissibleSet τ p.2)) = fun p ↦
      ∑ A : Finset Y,
        (Set.univ ×ˢ {ys : Fin r → Y | pluginAdmissibleSet τ ys = A}).indicator
          (fun _ ↦ F A) p := by
    ext p; rw [Finset.sum_eq_single (pluginAdmissibleSet τ p.2)]
    · simp
    · intro A _ hA
      have hn : p ∉ (Set.univ ×ˢ {ys : Fin r → Y | pluginAdmissibleSet τ ys = A}) :=
        fun hmem ↦ hA hmem.2.symm
      exact Set.indicator_of_notMem hn _
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  exact heq ▸ Finset.measurable_sum Finset.univ fun A _ ↦
    measurable_const.indicator (.prod .univ (measurableSet_finite_pi _))

private lemma integral_overlapIndicator_kernelScore [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Fintype Y] (P : Measure X) (πKer : Kernel X Y) (τ : ℝ) :
    ∫ x, (fun A : Finset Y ↦ if 2 ≤ A.card then (1 : ℝ) else 0)
        (admissibleSet (kernelScore πKer) τ x) ∂P =
      overlapMass P (kernelScore πKer) τ := by
  have hBm : MeasurableSet {x : X | 2 ≤ (admissibleSet (kernelScore πKer) τ x).card} :=
    measurableSet_admissibleSet_prop (isAdmissibilityMeasurable_kernelScore πKer) τ (2 ≤ ·.card)
  have heq : (fun x ↦ if 2 ≤ (admissibleSet (kernelScore πKer) τ x).card then (1 : ℝ) else 0) =
      {x : X | 2 ≤ (admissibleSet (kernelScore πKer) τ x).card}.indicator (1 : X → ℝ) := by
    ext x; by_cases hx : 2 ≤ (admissibleSet (kernelScore πKer) τ x).card <;> simp [hx]
  rw [show (fun x ↦ (fun A : Finset Y ↦ if 2 ≤ A.card then (1 : ℝ) else 0)
      (admissibleSet (kernelScore πKer) τ x)) =
      fun x ↦ if 2 ≤ (admissibleSet (kernelScore πKer) τ x).card then (1 : ℝ) else 0 from rfl,
    heq, integral_indicator_one hBm, overlapMass_def]

/-- An input $x \in \mathcal{X}$ is $\xi$-safe when every label probability stays strictly further
than $\xi$ from the threshold $\tau$: $|\pi(y, x) - \tau| > \xi$ for all $y \in \mathcal{Y}$. -/
def IsMarginSafe (π : Y → X → ℝ) (τ ξ : ℝ) (x : X) : Prop :=
  ∀ y : Y, ξ < |π y x - τ|

private lemma pluginAdmissibleSet_eq_of_abs_le {r : ℕ} [Fintype Y] {π : Y → X → ℝ}
    {τ ξ : ℝ} {x : X} (hsafe : IsMarginSafe π τ ξ x) {ys : Fin r → Y}
    (hclose : ∀ y : Y, |empDecodingProb y ys - π y x| ≤ ξ) :
    pluginAdmissibleSet τ ys = admissibleSet π τ x := by
  ext y
  rw [mem_pluginAdmissibleSet, mem_admissibleSet]
  have hy_safe := hsafe y
  have hy_close := hclose y
  rcases le_or_gt τ (π y x) with hge | hlt
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hy_safe
    have hlow := (abs_sub_le_iff.mp hy_close).2
    exact iff_of_true (by linarith) hge
  · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hy_safe
    have hup := (abs_sub_le_iff.mp hy_close).1
    exact iff_of_false (by linarith) (not_le.mpr hlt)

/-- Threshold-margin mass $\kappa(\xi) := \Pr_{x \sim P}[\exists y \in \mathcal{Y} :
|\pi(y, x) - \tau| \le \xi]$. -/
noncomputable def marginMass [MeasurableSpace X] (P : Measure X) (π : Y → X → ℝ)
    (τ ξ : ℝ) : ℝ :=
  P.real {x : X | ∃ y : Y, |π y x - τ| ≤ ξ}

/-- Definitional unfolding of `marginMass`. -/
lemma marginMass_def [MeasurableSpace X] (P : Measure X) (π : Y → X → ℝ) (τ ξ : ℝ) :
    marginMass P π τ ξ = P.real {x : X | ∃ y : Y, |π y x - τ| ≤ ξ} := by
  unfold marginMass; rfl

/-- Threshold-margin mass is nonnegative. -/
lemma marginMass_nonneg [MeasurableSpace X] (P : Measure X) (π : Y → X → ℝ) (τ ξ : ℝ) :
    0 ≤ marginMass P π τ ξ := measureReal_nonneg

/-- Finite-depth decoding error term $2|\mathcal{Y}| e^{-2 r \xi^2}$. -/
noncomputable def pluginDepthTerm (Y : Type*) [Fintype Y] (r : ℕ) (ξ : ℝ) : ℝ :=
  2 * (Fintype.card Y : ℝ) * Real.exp (-2 * (r : ℝ) * ξ ^ 2)

/-- Definitional unfolding of `pluginDepthTerm`. -/
lemma pluginDepthTerm_def (Y : Type*) [Fintype Y] (r : ℕ) (ξ : ℝ) :
    pluginDepthTerm Y r ξ = 2 * (Fintype.card Y : ℝ) * Real.exp (-2 * (r : ℝ) * ξ ^ 2) := by
  unfold pluginDepthTerm; rfl

/-- **Depth prescription for any budget $b > 0$ (`\label{cor:plugin_dstar}` Step 3)**:
choosing $r \ge \frac{\log(2|\mathcal{Y}|/b)}{2\xi^2}$ bounds the depth term by $b$. -/
theorem pluginDepthTerm_le_of_le_r (Y : Type*) [Fintype Y] {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 < b)
    {r : ℕ} (hr : Real.log (2 * (Fintype.card Y : ℝ) / b) / (2 * ξ ^ 2) ≤ (r : ℝ)) :
    pluginDepthTerm Y r ξ ≤ b := by
  have hexp : -2 * (r : ℝ) * ξ ^ 2 ≤ -Real.log (2 * (Fintype.card Y : ℝ) / b) := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * ξ ^ 2)).mp hr
    linarith
  have h2C : 0 ≤ 2 * (Fintype.card Y : ℝ) := by positivity
  rw [pluginDepthTerm_def]
  calc 2 * (Fintype.card Y : ℝ) * Real.exp (-2 * (r : ℝ) * ξ ^ 2)
    _ ≤ 2 * (Fintype.card Y : ℝ) * Real.exp (-Real.log (2 * (Fintype.card Y : ℝ) / b)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) h2C
    _ ≤ b := by
        by_cases hY : Fintype.card Y = 0
        · simp [hY, hb.le]
        · have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hY)
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          field_simp [hYpos.ne']; exact le_rfl

/-- Total plug-in admissibility misclassification error $q_r(\xi) := \kappa(\xi) +
2|\mathcal{Y}| e^{-2 r \xi^2}$. -/
noncomputable def pluginErrorMass (Y : Type*) [Fintype Y] [MeasurableSpace X] (P : Measure X)
    (π : Y → X → ℝ) (τ ξ : ℝ) (r : ℕ) : ℝ :=
  marginMass P π τ ξ + pluginDepthTerm Y r ξ

/-- Definitional unfolding of `pluginErrorMass`. -/
lemma pluginErrorMass_def (Y : Type*) [Fintype Y] [MeasurableSpace X] (P : Measure X)
    (π : Y → X → ℝ) (τ ξ : ℝ) (r : ℕ) :
    pluginErrorMass Y P π τ ξ r = marginMass P π τ ξ + pluginDepthTerm Y r ξ := by
  unfold pluginErrorMass; rfl

/-- Enlarged plug-in overlap radius $\varepsilon_{N,r}(\xi) := \sqrt{\frac{\log(2/\delta)}{2N}}
+ \kappa(\xi) + 2|\mathcal{Y}| e^{-2 r \xi^2}$. -/
noncomputable def pluginOverlapRadius (Y : Type*) [Fintype Y] [MeasurableSpace X] (P : Measure X)
    (π : Y → X → ℝ) (τ ξ δ : ℝ) (N r : ℕ) : ℝ :=
  hoeffdingRadius δ N + pluginErrorMass Y P π τ ξ r

/-- Definitional unfolding of `pluginOverlapRadius`. -/
lemma pluginOverlapRadius_def (Y : Type*) [Fintype Y] [MeasurableSpace X] (P : Measure X)
    (π : Y → X → ℝ) (τ ξ δ : ℝ) (N r : ℕ) :
    pluginOverlapRadius Y P π τ ξ δ N r =
      hoeffdingRadius δ N + marginMass P π τ ξ + pluginDepthTerm Y r ξ := by
  unfold pluginOverlapRadius pluginErrorMass; ring

/-- Plug-in overlap statistic $\widehat D^\star_{\mathrm{plug}} := \frac{1}{N} \sum_{i=1}^N
\mathbf{1}\{|\widehat A_\tau(y_{i,1:r})| \ge 2\}$. -/
noncomputable def pluginOverlapStat {r : ℕ} [Fintype Y] {N : ℕ} (τ : ℝ)
    (z : Fin N → X × (Fin r → Y)) : ℝ :=
  empMean (fun p : X × (Fin r → Y) ↦ if 2 ≤ (pluginAdmissibleSet τ p.2).card then (1 : ℝ) else 0) z

/-- Definitional unfolding of `pluginOverlapStat`. -/
lemma pluginOverlapStat_def {r : ℕ} [Fintype Y] {N : ℕ} (τ : ℝ)
    (z : Fin N → X × (Fin r → Y)) : pluginOverlapStat τ z =
      empMean (fun p : X × (Fin r → Y) ↦
        if 2 ≤ (pluginAdmissibleSet τ p.2).card then (1 : ℝ) else 0) z := by
  unfold pluginOverlapStat; rfl

/-- Plug-in multiplicity statistic $\widehat V^\star_{\mathrm{plug}} := \frac{1}{N} \sum_{i=1}^N
\phi(\widehat A_\tau(y_{i,1:r}))$. -/
noncomputable def pluginMultiplicityStat {r : ℕ} [Fintype Y] {N : ℕ} (τ : ℝ)
    (z : Fin N → X × (Fin r → Y)) : ℝ :=
  empMean (fun p : X × (Fin r → Y) ↦ multiplicityScore (pluginAdmissibleSet τ p.2)) z

/-- Definitional unfolding of `pluginMultiplicityStat`. -/
lemma pluginMultiplicityStat_def {r : ℕ} [Fintype Y] {N : ℕ} (τ : ℝ)
    (z : Fin N → X × (Fin r → Y)) : pluginMultiplicityStat τ z =
      empMean (fun p : X × (Fin r → Y) ↦ multiplicityScore (pluginAdmissibleSet τ p.2)) z := by
  unfold pluginMultiplicityStat; rfl

/-- Joint plug-in certificate
$C_{\mathrm{joint}}^{\mathrm{plug}} := \max\{(\widehat V^\star_{\mathrm{plug}}
- (1 - 1/C)(\varepsilon + q))_+,\ \frac{1}{2}(\widehat D^\star_{\mathrm{plug}} - \varepsilon -
q)_+\}$. -/
noncomputable def pluginJointCertificate (Y : Type*) [Fintype Y]
    (vHat dHat eps q : ℝ) : ℝ :=
  max (max (vHat - (1 - 1 / (Fintype.card Y : ℝ)) * (eps + q)) 0)
    ((1 / 2 : ℝ) * max (dHat - eps - q) 0)

/-- Definitional unfolding of `pluginJointCertificate`. -/
lemma pluginJointCertificate_def (Y : Type*) [Fintype Y] (vHat dHat eps q : ℝ) :
    pluginJointCertificate Y vHat dHat eps q =
      max (max (vHat - (1 - 1 / (Fintype.card Y : ℝ)) * (eps + q)) 0)
        ((1 / 2 : ℝ) * max (dHat - eps - q) 0) := by
  unfold pluginJointCertificate; rfl

end SampledDecodingDefs

/-! ### Plug-in master statistic, depth prescription, and exact-value certificate -/

section PluginCertificates

variable [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]

private lemma sampleKernel_plugin_ne_le (πKer : Kernel X Y) [IsMarkovKernel πKer] {r : ℕ}
    (hr : 0 < r) (τ : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) {x : X}
    (hsafe : IsMarginSafe (kernelScore πKer) τ ξ x) :
    (sampleKernel πKer r x).real {ys : Fin r → Y |
      pluginAdmissibleSet τ ys ≠ admissibleSet (kernelScore πKer) τ x} ≤
      pluginDepthTerm Y r ξ := by
  classical
  let E : Set (Fin r → Y) :=
    {ys : Fin r → Y | pluginAdmissibleSet τ ys ≠ admissibleSet (kernelScore πKer) τ x}
  let Fy : Y → Set (Fin r → Y) :=
    fun y ↦ {ys : Fin r → Y | ξ < |empDecodingProb y ys - kernelScore πKer y x|}
  have hsub : E ⊆ ⋃ y ∈ (Finset.univ : Finset Y), Fy y := by
    intro ys hys
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, not_exists, Fy,
      mem_ofPred_eq, not_lt] at hnot
    exact hys (pluginAdmissibleSet_eq_of_abs_le hsafe hnot)
  have hFy_le : ∀ y : Y, (sampleKernel πKer r x).real (Fy y) ≤
      2 * Real.exp (-2 * (r : ℝ) * ξ ^ 2) := fun y ↦ by
    let g : Y → ℝ := fun u ↦ if u = y then 1 else 0
    have hgm : Measurable g := Measurable.of_discrete
    have hgb : ∀ u, g u ∈ Set.Icc 0 (1 : ℝ) := fun u ↦ by dsimp [g]; split_ifs <;> norm_num
    have hint : ∫ u, g u ∂(πKer x) = kernelScore πKer y x := by
      have heq : g = ({y} : Set Y).indicator (1 : Y → ℝ) := by
        ext u; by_cases hu : u = y <;> simp [g, hu]
      rw [heq, integral_indicator_one (MeasurableSet.singleton y), kernelScore_def]
    have hup := iid_hoeffding_upper_lt_mem_Icc (πKer x) hr zero_le_one hξ hgm hgb
    have hlo := iid_hoeffding_lower_lt_mem_Icc (πKer x) hr zero_le_one hξ hgm hgb
    rw [one_mul, hint] at hup hlo
    have hFy_sub : Fy y ⊆
        {ys : Fin r → Y | kernelScore πKer y x + ξ < empMean g ys} ∪
        {ys : Fin r → Y | empMean g ys < kernelScore πKer y x - ξ} := by
      intro ys hys
      simp only [Fy, mem_ofPred_eq, empDecodingProb_def] at hys
      simp only [mem_union, mem_ofPred_eq]
      rcases lt_abs.mp hys with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rw [sampleKernel_apply]
    exact (measureReal_mono hFy_sub).trans
      ((measureReal_union_le _ _).trans (by linarith))
  calc (sampleKernel πKer r x).real E
    _ ≤ (sampleKernel πKer r x).real (⋃ y ∈ (Finset.univ : Finset Y), Fy y) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ y ∈ (Finset.univ : Finset Y), (sampleKernel πKer r x).real (Fy y) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ (Finset.univ : Finset Y), (2 * Real.exp (-2 * (r : ℝ) * ξ ^ 2)) :=
        Finset.sum_le_sum fun y _ ↦ hFy_le y
    _ = pluginDepthTerm Y r ξ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pluginDepthTerm_def]; ring

private lemma measurableSet_plugin_ne_admissibleSet (πKer : Kernel X Y) (τ : ℝ) (r : ℕ) :
    MeasurableSet {p : X × (Fin r → Y) |
      pluginAdmissibleSet τ p.2 ≠ admissibleSet (kernelScore πKer) τ p.1} := by
  classical
  have heq : {p : X × (Fin r → Y) |
      pluginAdmissibleSet τ p.2 ≠ admissibleSet (kernelScore πKer) τ p.1} =
      ⋃ A : Finset Y, ({x : X | admissibleSet (kernelScore πKer) τ x = A} ×ˢ
        {ys : Fin r → Y | pluginAdmissibleSet τ ys ≠ A}) := by
    ext ⟨x, ys⟩; simp [ne_comm]
  rw [heq]
  exact MeasurableSet.iUnion fun A ↦
    (measurableSet_admissibleSet_prop (isAdmissibilityMeasurable_kernelScore πKer) τ (· = A)).prod
      (measurableSet_finite_pi _)

/-- **Per-input plus joint-draw admissibility error (`\label{cor:plugin_dstar}` Step 1)**:
under $(X, Y_{1:r}) \sim P \otimes \pi_{\mathrm{ker}}^{\otimes r}$, the plug-in admissible set
differs from $A_\tau(X)$ with probability at most $q_r(\xi) = \kappa(\xi) +
2|\mathcal{Y}| e^{-2 r \xi^2}$. -/
theorem prob_pluginAdmissibleSet_ne_admissibleSet_le (P : Measure X) [IsProbabilityMeasure P]
    (πKer : Kernel X Y) [IsMarkovKernel πKer] {r : ℕ} (hr : 0 < r) (τ : ℝ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (P ⊗ₘ sampleKernel πKer r).real {p : X × (Fin r → Y) |
      pluginAdmissibleSet τ p.2 ≠ admissibleSet (kernelScore πKer) τ p.1} ≤
      pluginErrorMass Y P (kernelScore πKer) τ ξ r := by
  classical
  let μ := P ⊗ₘ sampleKernel πKer r
  let Unsafe : Set X := {x : X | ∃ y : Y, |kernelScore πKer y x - τ| ≤ ξ}
  let Err : Set (X × (Fin r → Y)) :=
    {p : X × (Fin r → Y) | pluginAdmissibleSet τ p.2 ≠ admissibleSet (kernelScore πKer) τ p.1}
  have hπm := isAdmissibilityMeasurable_kernelScore πKer
  have hUnsafe_m : MeasurableSet Unsafe := by
    have heq : Unsafe = ⋃ y : Y, {x : X | |kernelScore πKer y x - τ| ≤ ξ} := by
      ext x; simp [Unsafe]
    rw [heq]
    exact MeasurableSet.iUnion fun y ↦
      measurableSet_le (continuous_abs.measurable.comp ((hπm y).sub_const τ)) measurable_const
  have hErr_m : MeasurableSet Err := measurableSet_plugin_ne_admissibleSet πKer τ r
  let SafeErr : Set (X × (Fin r → Y)) := Err ∩ (Unsafeᶜ ×ˢ Set.univ)
  have hSafeErr_m : MeasurableSet SafeErr := hErr_m.inter (hUnsafe_m.compl.prod .univ)
  have hsub : Err ⊆ (Unsafe ×ˢ Set.univ) ∪ SafeErr := by
    intro p hp
    by_cases hx : p.1 ∈ Unsafe
    · exact Or.inl ⟨hx, trivial⟩
    · exact Or.inr ⟨hp, ⟨hx, trivial⟩⟩
  have hUnsafe_val : μ.real (Unsafe ×ˢ Set.univ) = marginMass P (kernelScore πKer) τ ξ := by
    rw [Measure.real_def, Measure.compProd_apply (hUnsafe_m.prod .univ)]
    have hpt : ∀ x : X, sampleKernel πKer r x (Prod.mk x ⁻¹' (Unsafe ×ˢ Set.univ)) =
        Unsafe.indicator 1 x := fun x ↦ by
      by_cases hx : x ∈ Unsafe
      · have hpre : Prod.mk x ⁻¹' (Unsafe ×ˢ Set.univ) = (Set.univ : Set (Fin r → Y)) := by
          ext _; simp [hx]
        rw [hpre, measure_univ, Set.indicator_of_mem hx, Pi.one_apply]
      · have hpre : Prod.mk x ⁻¹' (Unsafe ×ˢ Set.univ) = (∅ : Set (Fin r → Y)) := by
          ext _; simp [hx]
        rw [hpre, measure_empty, Set.indicator_of_notMem hx]
    simp_rw [hpt, lintegral_indicator_one hUnsafe_m, ← Measure.real_def, marginMass_def]
    rfl
  let fiberErr : X → ℝ := fun x ↦
    if x ∈ Unsafe then 0 else (sampleKernel πKer r x).real
      {ys : Fin r → Y | pluginAdmissibleSet τ ys ≠ admissibleSet (kernelScore πKer) τ x}
  have hfiber_le : ∀ x : X, fiberErr x ≤ pluginDepthTerm Y r ξ := fun x ↦ by
    dsimp [fiberErr]
    split_ifs with hx
    · unfold pluginDepthTerm; positivity
    · refine sampleKernel_plugin_ne_le πKer hr τ hξ fun y ↦ ?_
      by_contra hnot; rw [not_lt] at hnot; exact hx ⟨y, hnot⟩
  have hSafeErr_val : μ.real SafeErr ≤ pluginDepthTerm Y r ξ := by
    rw [Measure.real_def, Measure.compProd_apply hSafeErr_m]
    let g : X → ℝ≥0∞ := fun x ↦ sampleKernel πKer r x (Prod.mk x ⁻¹' SafeErr)
    have hgm : Measurable g := Kernel.measurable_kernel_prodMk_left hSafeErr_m
    have hlt : ∀ᵐ x ∂P, g x < ∞ := ae_of_all P fun x ↦ measure_lt_top _ _
    have hg_eq : (fun x ↦ (g x).toReal) = fiberErr := by
      ext x; dsimp [g, fiberErr]
      by_cases hx : x ∈ Unsafe
      · have hpre : Prod.mk x ⁻¹' SafeErr = ∅ := by ext ys; simp [SafeErr, hx]
        simp only [hx, ↓reduceIte, hpre, measure_empty, ENNReal.toReal_zero]
      · have hpre : Prod.mk x ⁻¹' SafeErr = {ys : Fin r → Y |
            pluginAdmissibleSet τ ys ≠ admissibleSet (kernelScore πKer) τ x} := by
          ext ys; simp [SafeErr, Err, hx]
        simp only [hx, ↓reduceIte, hpre, Measure.real_def]
    have hint_g : Integrable (fun x ↦ (g x).toReal) P := by
      refine Integrable.of_bound hgm.ennreal_toReal.aestronglyMeasurable 1 ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))).trans_eq
        (by simp)
    have htoReal : (∫⁻ x, g x ∂P).toReal = ∫ x, fiberErr x ∂P := by
      rw [← integral_toReal hgm.aemeasurable hlt, hg_eq]
    rw [htoReal]
    exact (integral_mono (hg_eq ▸ hint_g) (integrable_const _) hfiber_le).trans_eq (by simp)
  rw [pluginErrorMass_def]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (by linarith [hUnsafe_val, hSafeErr_val])

/-- **Plug-in expectation bias transfer**: for any $[0, M]$-valued functional $F : \mathcal{P}(
\mathcal{Y}) \to \mathbb{R}$, replacing $A_\tau(X)$ by $\widehat A_\tau(Y_{1:r})$ shifts the
expected value by at most $M \cdot q_r(\xi)$. -/
theorem abs_integral_plugin_sub_exact_le (P : Measure X) [IsProbabilityMeasure P]
    (πKer : Kernel X Y) [IsMarkovKernel πKer] {r : ℕ} (hr : 0 < r) (τ : ℝ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) {M : ℝ} (hM : 0 ≤ M) (F : Finset Y → ℝ)
    (hF : ∀ A : Finset Y, F A ∈ Set.Icc 0 M) :
    |∫ p, F (pluginAdmissibleSet τ p.2) ∂(P ⊗ₘ sampleKernel πKer r) -
      ∫ x, F (admissibleSet (kernelScore πKer) τ x) ∂P| ≤
      M * pluginErrorMass Y P (kernelScore πKer) τ ξ r := by
  classical
  let μ := P ⊗ₘ sampleKernel πKer r
  let fPlug : X × (Fin r → Y) → ℝ := fun p ↦ F (pluginAdmissibleSet τ p.2)
  let fExactX : X → ℝ := fun x ↦ F (admissibleSet (kernelScore πKer) τ x)
  let fExact : X × (Fin r → Y) → ℝ := fun p ↦ fExactX p.1
  have hπm := isAdmissibilityMeasurable_kernelScore πKer
  have hfPlug_m : Measurable fPlug := measurable_pluginAdmissibleSet_comp τ r F
  have hfExactX_m : Measurable fExactX := by
    have heq : fExactX = fun x ↦ ∑ A : Finset Y,
        {x' : X | admissibleSet (kernelScore πKer) τ x' = A}.indicator (fun _ ↦ F A) x := by
      ext x; rw [Finset.sum_eq_single (admissibleSet (kernelScore πKer) τ x)]
      · simp [fExactX]
      · intro A _ hA
        have hn : x ∉ {x' : X | admissibleSet (kernelScore πKer) τ x' = A} :=
          fun hx ↦ hA hx.symm
        exact Set.indicator_of_notMem hn _
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    exact heq ▸ Finset.measurable_sum Finset.univ fun A _ ↦
      measurable_const.indicator (measurableSet_admissibleSet_prop hπm τ (· = A))
  have hfExact_m : Measurable fExact := hfExactX_m.comp measurable_fst
  have hfPlug_int : Integrable fPlug μ := Integrable.of_bound hfPlug_m.aestronglyMeasurable M
    (ae_of_all μ fun p ↦ (Real.norm_of_nonneg (hF _).1).symm ▸ (hF _).2)
  have hfExact_int : Integrable fExact μ := Integrable.of_bound hfExact_m.aestronglyMeasurable M
    (ae_of_all μ fun p ↦ (Real.norm_of_nonneg (hF _).1).symm ▸ (hF _).2)
  have hfst : μ.fst = P := by dsimp only [μ]; exact Measure.fst_compProd P (sampleKernel πKer r)
  have hint_exact : ∫ x, fExactX x ∂P = ∫ p, fExact p ∂μ := by
    conv_lhs => rw [← hfst, Measure.fst]
    exact integral_map measurable_fst.aemeasurable hfExactX_m.aestronglyMeasurable
  let Err : Set (X × (Fin r → Y)) :=
    {p : X × (Fin r → Y) | pluginAdmissibleSet τ p.2 ≠ admissibleSet (kernelScore πKer) τ p.1}
  have hErr_m : MeasurableSet Err := measurableSet_plugin_ne_admissibleSet πKer τ r
  have hint_err : Integrable (Err.indicator (fun _ ↦ M)) μ :=
    (integrable_const M).indicator hErr_m
  have hpt : ∀ p : X × (Fin r → Y), |fPlug p - fExact p| ≤ Err.indicator (fun _ ↦ M) p := by
    intro p
    by_cases hp : p ∈ Err
    · rw [Set.indicator_of_mem hp]
      have h1 := hF (pluginAdmissibleSet τ p.2)
      have h2 := hF (admissibleSet (kernelScore πKer) τ p.1)
      exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    · have heq : pluginAdmissibleSet τ p.2 = admissibleSet (kernelScore πKer) τ p.1 := by
        by_contra hne; exact hp hne
      rw [Set.indicator_of_notMem hp,
        show fPlug p = fExact p by simp [fPlug, fExact, fExactX, heq], sub_self, abs_zero]
  calc |∫ p, fPlug p ∂μ - ∫ x, fExactX x ∂P|
    _ = |∫ p, (fPlug p - fExact p) ∂μ| := by
        rw [hint_exact, ← integral_sub hfPlug_int hfExact_int]
    _ ≤ ∫ p, |fPlug p - fExact p| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ p, Err.indicator (fun _ ↦ M) p ∂μ :=
        integral_mono (hfPlug_int.sub hfExact_int).abs hint_err hpt
    _ = M * μ.real Err := by
        rw [integral_indicator hErr_m, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ M * pluginErrorMass Y P (kernelScore πKer) τ ξ r :=
        mul_le_mul_of_nonneg_left (prob_pluginAdmissibleSet_ne_admissibleSet_le P πKer hr τ hξ) hM

/-- **Plug-in master statistic under a threshold margin**:
with probability at least $1 - \delta$ over $N$ i.i.d. audit inputs paired with $r$ i.i.d.
decoding draws per input, $|\widehat D^\star_{\mathrm{plug}} - D^\star_\tau| \le
\varepsilon_{N,r}(\xi)$ and $\mathrm{diam}_{\tau,\zeta}(P)$ lies in the enlarged two-sided
confidence band. -/
theorem plugin_dstar_certificate [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    (πKer : Kernel X Y) [IsMarkovKernel πKer] (τ : ℝ) (hne : IsAdmissibleNonemptyAE P
    (kernelScore πKer) τ) {ζ : ℝ} (hζ : 0 < ζ) {ξ : ℝ} (hξ : 0 ≤ ξ) {r : ℕ} (hr : 0 < r)
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let μ := P ⊗ₘ sampleKernel πKer r
    let rad := pluginOverlapRadius Y P (kernelScore πKer) τ ξ δ N r
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {z : Fin N → X × (Fin r → Y) |
        |pluginOverlapStat τ z - overlapMass P (kernelScore πKer) τ| ≤ rad ∧
        admissibilityDiameter P (kernelScore πKer) τ ζ ∈ Set.Icc
          (max (pluginOverlapStat τ z - rad) 0)
          (min 1 (pluginOverlapStat τ z + rad + 2 * ζ))} := by
  intro μ rad
  classical
  let g : X × (Fin r → Y) → ℝ :=
    fun p ↦ if 2 ≤ (pluginAdmissibleSet τ p.2).card then 1 else 0
  have hgm : Measurable g :=
    measurable_pluginAdmissibleSet_comp τ r (fun A ↦ if 2 ≤ A.card then 1 else 0)
  have hgb : ∀ p, g p ∈ Set.Icc 0 (1 : ℝ) := fun p ↦ by dsimp [g]; split_ifs <;> norm_num
  have hhoeff := iid_hoeffding_abs_le_radius μ hN hδ0 hδ1 zero_le_one hgm hgb
  rw [one_mul] at hhoeff
  let F : Finset Y → ℝ := fun A ↦ if 2 ≤ A.card then 1 else 0
  have hF : ∀ A : Finset Y, F A ∈ Set.Icc 0 (1 : ℝ) := fun A ↦ by
    dsimp [F]; split_ifs <;> norm_num
  have hbias := abs_integral_plugin_sub_exact_le P πKer hr τ hξ zero_le_one F hF
  rw [one_mul, integral_overlapIndicator_kernelScore P πKer τ] at hbias
  refine hhoeff.trans (measureReal_mono fun z hz ↦ ?_)
  have h1 : |pluginOverlapStat τ z - ∫ p, g p ∂μ| ≤ hoeffdingRadius δ N := by
    simpa only [pluginOverlapStat_def, Set.mem_ofPred_eq] using hz
  have htri : |pluginOverlapStat τ z - overlapMass P (kernelScore πKer) τ| ≤ rad := by
    have hsplit : pluginOverlapStat τ z - overlapMass P (kernelScore πKer) τ =
        (pluginOverlapStat τ z - ∫ p, g p ∂μ) +
          (∫ p, g p ∂μ - overlapMass P (kernelScore πKer) τ) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add h1 hbias)
  have hbr := admissibilityDiameter_bracket P (isAdmissibilityMeasurable_kernelScore πKer) hne hζ
  refine ⟨htri, max_le ?_ (overlapMass_nonneg _ _ _ |>.trans hbr.1),
      le_min (admissibilityDiameter_le_one _ _ _ _) ?_⟩
  · linarith [(abs_sub_le_iff.mp htri).1, hbr.1]
  · linarith [(abs_sub_le_iff.mp htri).2, hbr.2]

omit [MeasurableSpace Y] [DiscreteMeasurableSpace Y] in
/-- **Depth prescription when $\kappa(\xi) > 0$ (`\label{cor:plugin_dstar}` Step 3)**:
choosing $r \ge \frac{\log(2|\mathcal{Y}|/\kappa(\xi))}{2\xi^2}$ bounds the depth term by
$\kappa(\xi)$, so $\varepsilon_{N,r}(\xi) \le \varepsilon_N + 2\kappa(\xi)$. -/
theorem pluginDepthTerm_le_marginMass_of_le_r (P : Measure X) (π : Y → X → ℝ) (τ : ℝ)
    (δ : ℝ) (N : ℕ) {ξ : ℝ} (hξ : 0 < ξ) {r : ℕ}
    (hκ : 0 < marginMass P π τ ξ)
    (hr : Real.log (2 * (Fintype.card Y : ℝ) / marginMass P π τ ξ) / (2 * ξ ^ 2) ≤ (r : ℝ)) :
    pluginDepthTerm Y r ξ ≤ marginMass P π τ ξ ∧
      pluginOverlapRadius Y P π τ ξ δ N r ≤ hoeffdingRadius δ N + 2 * marginMass P π τ ξ := by
  have hexp :
      -2 * (r : ℝ) * ξ ^ 2 ≤ -Real.log (2 * (Fintype.card Y : ℝ) / marginMass P π τ ξ) := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * ξ ^ 2)).mp hr
    linarith
  have h2C : 0 ≤ 2 * (Fintype.card Y : ℝ) := by positivity
  have hle : pluginDepthTerm Y r ξ ≤ marginMass P π τ ξ := by
    rw [pluginDepthTerm_def]
    calc 2 * (Fintype.card Y : ℝ) * Real.exp (-2 * (r : ℝ) * ξ ^ 2)
      _ ≤ 2 * (Fintype.card Y : ℝ) *
            Real.exp (-Real.log (2 * (Fintype.card Y : ℝ) / marginMass P π τ ξ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) h2C
      _ ≤ marginMass P π τ ξ := by
          by_cases hY : Fintype.card Y = 0
          · simp [hY, hκ.le]
          · have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hY)
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
            field_simp [hYpos.ne']; exact le_rfl
  refine ⟨hle, ?_⟩
  rw [pluginOverlapRadius_def]
  linarith

/-- **Plug-in exact-value certificate**:
with probability at least $1 - \delta$ over $N$ i.i.d. audit inputs and $r$ i.i.d. decoding draws
per input, $V^\star_\tau \ge C_{\mathrm{joint}}^{\mathrm{plug}}$ and under target blindness on
$\mathsf{Sel}_\tau$, $R_m(\mathcal{F}_{\tau,\zeta}) \ge C_{\mathrm{joint}}^{\mathrm{plug}}$ for
every $m \in \mathbb{N}$. -/
theorem plugin_vstar_certificate [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    (oneLaw : (X → Y) → Measure (X × Y)) [∀ f, IsProbabilityMeasure (oneLaw f)]
    (πKer : Kernel X Y) [IsMarkovKernel πKer] {τ : ℝ}
    (hne : IsAdmissibleNonemptyAE P (kernelScore πKer) τ) {ζ : ℝ} (hζ : 0 < ζ)
    (hblind : IsTargetBlindOn oneLaw (admissibleCore P (kernelScore πKer) τ))
    {ξ : ℝ} (hξ : 0 ≤ ξ) {r : ℕ} (hr : 0 < r) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let μ := P ⊗ₘ sampleKernel πKer r
    let q := pluginErrorMass Y P (kernelScore πKer) τ ξ r
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {z : Fin N → X × (Fin r → Y) |
        let Cplug := pluginJointCertificate Y (pluginMultiplicityStat τ z)
          (pluginOverlapStat τ z) (hoeffdingRadius δ N) q
        Cplug ≤ exactBlindValue P (kernelScore πKer) τ ∧
          ∀ m : ℕ, Cplug ≤ minimaxSampleRisk P oneLaw
            (admissibilityClass P (kernelScore πKer) τ ζ) m} := by
  intro μ q
  classical
  let bV : ℝ := 1 - 1 / (Fintype.card Y : ℝ)
  have hbV0 : 0 ≤ bV := by
    have hC : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
    exact sub_nonneg.mpr (div_le_one_of_le₀ hC (by positivity))
  have hη0 : 0 < δ / 2 := by linarith
  have hη1 : δ / 2 ≤ 1 := by linarith
  have hrad : Real.sqrt (Real.log (1 / (δ / 2)) / (2 * (N : ℝ))) = hoeffdingRadius δ N := by
    rw [one_div_div, hoeffdingRadius_def]
  let gV : X × (Fin r → Y) → ℝ := fun p ↦ multiplicityScore (pluginAdmissibleSet τ p.2)
  have hgVm : Measurable gV := measurable_pluginAdmissibleSet_comp τ r multiplicityScore
  have hgVb : ∀ p, gV p ∈ Set.Icc 0 bV := fun p ↦ multiplicityScore_mem_Icc _
  have hfailV := iid_hoeffding_one_sided_fail_le μ hN hη0 hη1 hbV0 hgVm hgVb
  rw [hrad] at hfailV
  let gD : X × (Fin r → Y) → ℝ :=
    fun p ↦ if 2 ≤ (pluginAdmissibleSet τ p.2).card then 1 else 0
  have hgDm : Measurable gD :=
    measurable_pluginAdmissibleSet_comp τ r (fun A ↦ if 2 ≤ A.card then 1 else 0)
  have hgDb : ∀ p, gD p ∈ Set.Icc 0 (1 : ℝ) := fun p ↦ by dsimp [gD]; split_ifs <;> norm_num
  have hfailD := iid_hoeffding_one_sided_fail_le μ hN hη0 hη1 zero_le_one hgDm hgDb
  rw [one_mul, hrad] at hfailD
  let FV : Set (Fin N → X × (Fin r → Y)) :=
    {z | ∫ p, gV p ∂μ + bV * hoeffdingRadius δ N < pluginMultiplicityStat τ z}
  let FD : Set (Fin N → X × (Fin r → Y)) :=
    {z | ∫ p, gD p ∂μ + hoeffdingRadius δ N < pluginOverlapStat τ z}
  have hFVm : MeasurableSet FV := measurableSet_lt measurable_const (measurable_empMean hgVm)
  have hFDm : MeasurableSet FD := measurableSet_lt measurable_const (measurable_empMean hgDm)
  have hunion_le : (Measure.pi fun _ : Fin N ↦ μ).real (FV ∪ FD) ≤ δ := by
    have hV' : (Measure.pi fun _ : Fin N ↦ μ).real FV ≤ δ / 2 := by
      simpa only [FV, pluginMultiplicityStat_def] using hfailV
    have hD' : (Measure.pi fun _ : Fin N ↦ μ).real FD ≤ δ / 2 := by
      simpa only [FD, pluginOverlapStat_def] using hfailD
    exact (measureReal_union_le FV FD).trans (by linarith)
  have hadd := measureReal_add_measureReal_compl (hFVm.union hFDm)
    (μ := Measure.pi fun _ : Fin N ↦ μ)
  rw [probReal_univ] at hadd
  have hgood_ge : 1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real (FV ∪ FD)ᶜ := by linarith
  have hbiasV := abs_integral_plugin_sub_exact_le P πKer hr τ hξ hbV0 multiplicityScore
    multiplicityScore_mem_Icc
  rw [← exactBlindValue_eq_integral_multiplicityScore] at hbiasV
  let FD_fn : Finset Y → ℝ := fun A ↦ if 2 ≤ A.card then 1 else 0
  have hbiasD := abs_integral_plugin_sub_exact_le P πKer hr τ hξ zero_le_one FD_fn
    (fun A ↦ by dsimp [FD_fn]; split_ifs <;> norm_num)
  rw [one_mul, integral_overlapIndicator_kernelScore P πKer τ] at hbiasD
  refine hgood_ge.trans (measureReal_mono fun z hz ↦ ?_)
  have hV_not : pluginMultiplicityStat τ z ≤ ∫ p, gV p ∂μ + bV * hoeffdingRadius δ N := by
    by_contra hlt; exact hz (Or.inl (lt_of_not_ge hlt))
  have hD_not : pluginOverlapStat τ z ≤ ∫ p, gD p ∂μ + hoeffdingRadius δ N := by
    by_contra hlt; exact hz (Or.inr (lt_of_not_ge hlt))
  have hEV_le : ∫ p, gV p ∂μ ≤ exactBlindValue P (kernelScore πKer) τ + bV * q := by
    have h1 := (abs_sub_le_iff.mp hbiasV).1; linarith
  have hED_le : ∫ p, gD p ∂μ ≤ overlapMass P (kernelScore πKer) τ + q := by
    have h1 := (abs_sub_le_iff.mp hbiasD).1; linarith
  have hV_branch : max (pluginMultiplicityStat τ z - bV * (hoeffdingRadius δ N + q)) 0 ≤
      exactBlindValue P (kernelScore πKer) τ :=
    max_le (by linarith) (exactBlindValue_nonneg _ _ _)
  have hD_branch : (1 / 2 : ℝ) * max (pluginOverlapStat τ z - hoeffdingRadius δ N - q) 0 ≤
      exactBlindValue P (kernelScore πKer) τ := by
    have hD_low : max (pluginOverlapStat τ z - hoeffdingRadius δ N - q) 0 ≤
        overlapMass P (kernelScore πKer) τ :=
      max_le (by linarith) (overlapMass_nonneg _ _ _)
    have hsand := (exactBlindValue_bounds P (isAdmissibilityMeasurable_kernelScore πKer) τ).1
    linarith
  have hC_le : pluginJointCertificate Y (pluginMultiplicityStat τ z) (pluginOverlapStat τ z)
      (hoeffdingRadius δ N) q ≤ exactBlindValue P (kernelScore πKer) τ := by
    rw [pluginJointCertificate_def]; exact max_le hV_branch hD_branch
  exact ⟨hC_le, fun m ↦ hC_le.trans (minimaxSampleRisk_admissibilityClass_bracket P oneLaw
    (isAdmissibilityMeasurable_kernelScore πKer) hne hζ hblind m).1⟩

end PluginCertificates

/-! ### Confidence-budget splitting and necessity of a threshold margin -/

section SplitBudgetAndMarginNecessity

variable [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]

private lemma prod_measureReal_prod_ge {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) [IsProbabilityMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    {E₁ : Set α} {E₂ : Set β} (hE₁m : MeasurableSet E₁) (hE₂m : MeasurableSet E₂)
    {δ₁ δ₂ : ℝ} (h₁ : 1 - δ₁ ≤ μ₁.real E₁) (h₂ : 1 - δ₂ ≤ μ₂.real E₂) :
    1 - (δ₁ + δ₂) ≤ (μ₁.prod μ₂).real (E₁ ×ˢ E₂) := by
  have hcomp_prod : (E₁ ×ˢ E₂)ᶜ = (E₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ E₂ᶜ) := by
    ext ⟨w, z⟩; simp [imp_iff_not_or]
  have hadd := measureReal_add_measureReal_compl (hE₁m.prod hE₂m) (μ := μ₁.prod μ₂)
  rw [probReal_univ] at hadd
  have hfail₁ : μ₁.real E₁ᶜ ≤ δ₁ := by
    have h := measureReal_add_measureReal_compl hE₁m (μ := μ₁)
    rw [probReal_univ] at h; linarith
  have hfail₂ : μ₂.real E₂ᶜ ≤ δ₂ := by
    have h := measureReal_add_measureReal_compl hE₂m (μ := μ₂)
    rw [probReal_univ] at h; linarith
  have hfail_prod : (μ₁.prod μ₂).real (E₁ ×ˢ E₂)ᶜ ≤ δ₁ + δ₂ := by
    rw [hcomp_prod]
    refine (measureReal_union_le _ _).trans ?_
    have ha : (μ₁.prod μ₂).real (E₁ᶜ ×ˢ Set.univ) = μ₁.real E₁ᶜ := by
      simp [Measure.real_def, Measure.prod_prod]
    have hb : (μ₁.prod μ₂).real (Set.univ ×ˢ E₂ᶜ) = μ₂.real E₂ᶜ := by
      simp [Measure.real_def, Measure.prod_prod]
    linarith
  linarith

/-- **Split-budget sampled-decoding end-to-end certificate**: when an independent margin split
$(\Omega_\kappa, \mu_\kappa)$
certifies $\kappa(\xi) \le \kappa_U(w)$ with probability at least $1 - \delta_1$, and the $N$-input
sampled-decoding audit runs at confidence $\delta_2$, then with probability at least
$1 - (\delta_1 + \delta_2)$ over the product measure
$\mu_\kappa \otimes (P \otimes \pi_{\mathrm{ker}}^{\otimes r})^{\otimes N}$,
the reported plug-in floor lower-bounds $R_m(\mathcal{F}_{\tau,\zeta})$ uniformly in $m$. -/
theorem plugin_end_to_end_split_certificate [Nonempty Y] (P : Measure X)
    [IsProbabilityMeasure P] (oneLaw : (X → Y) → Measure (X × Y))
    [∀ f, IsProbabilityMeasure (oneLaw f)] (πKer : Kernel X Y) [IsMarkovKernel πKer]
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P (kernelScore πKer) τ) {ζ : ℝ} (hζ : 0 < ζ)
    (hblind : IsTargetBlindOn oneLaw (admissibleCore P (kernelScore πKer) τ))
    {ξ : ℝ} (hξ : 0 ≤ ξ) {r : ℕ} (hr : 0 < r) {N : ℕ} (hN : 0 < N)
    {W : Type*} [MeasurableSpace W] (μκ : Measure W) [IsProbabilityMeasure μκ]
    {κU : W → ℝ} (hκU_m : Measurable κU) {δ₁ δ₂ : ℝ}
    (hκ_cert : 1 - δ₁ ≤ μκ.real {w : W | marginMass P (kernelScore πKer) τ ξ ≤ κU w})
    (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1) :
    let μ := P ⊗ₘ sampleKernel πKer r
    1 - (δ₁ + δ₂) ≤ (μκ.prod (Measure.pi fun _ : Fin N ↦ μ)).real
      {p : W × (Fin N → X × (Fin r → Y)) |
        let eps := hoeffdingRadius δ₂ N + κU p.1 + pluginDepthTerm Y r ξ
        let floor := max (pluginOverlapStat τ p.2 - eps) 0 / 2
        ∀ m : ℕ, floor ≤ minimaxSampleRisk P oneLaw
          (admissibilityClass P (kernelScore πKer) τ ζ) m} := by
  intro μ
  classical
  let μN := Measure.pi fun _ : Fin N ↦ μ
  let E₁ : Set W := {w : W | marginMass P (kernelScore πKer) τ ξ ≤ κU w}
  let E₂ : Set (Fin N → X × (Fin r → Y)) :=
    {z | |pluginOverlapStat τ z - overlapMass P (kernelScore πKer) τ| ≤
      pluginOverlapRadius Y P (kernelScore πKer) τ ξ δ₂ N r}
  have hE₁m : MeasurableSet E₁ := measurableSet_le measurable_const hκU_m
  have hE₂m : MeasurableSet E₂ :=
    measurableSet_le (continuous_abs.measurable.comp
      ((measurable_empMean (measurable_pluginAdmissibleSet_comp (X := X) τ r
        fun A ↦ if 2 ≤ A.card then 1 else 0)).sub_const _)) measurable_const
  have hE₂_ge : 1 - δ₂ ≤ μN.real E₂ :=
    (plugin_dstar_certificate P πKer τ hne hζ hξ hr hN hδ₂0 hδ₂1).trans
      (measureReal_mono fun _ hz ↦ hz.1)
  have hprod_ge := prod_measureReal_prod_ge μκ μN hE₁m hE₂m hκ_cert hE₂_ge
  refine hprod_ge.trans (measureReal_mono fun ⟨w, z⟩ ⟨hw, hz⟩ m ↦ ?_)
  have hw' : marginMass P (kernelScore πKer) τ ξ ≤ κU w := Set.mem_ofPred_eq.mp hw
  have hz' : |pluginOverlapStat τ z - overlapMass P (kernelScore πKer) τ| ≤
      pluginOverlapRadius Y P (kernelScore πKer) τ ξ δ₂ N r := Set.mem_ofPred_eq.mp hz
  have hD_ge : pluginOverlapStat τ z -
      (hoeffdingRadius δ₂ N + κU w + pluginDepthTerm Y r ξ) ≤
      overlapMass P (kernelScore πKer) τ := by
    have h1 := (abs_sub_le_iff.mp hz').1
    rw [pluginOverlapRadius_def] at h1
    linarith
  have hfl : max (pluginOverlapStat τ z -
      (hoeffdingRadius δ₂ N + κU w + pluginDepthTerm Y r ξ)) 0 / 2 ≤
      overlapMass P (kernelScore πKer) τ / 2 :=
    div_le_div_of_nonneg_right (max_le hD_ge (overlapMass_nonneg _ _ _)) zero_le_two
  have hsand := (exactBlindValue_bounds P (isAdmissibilityMeasurable_kernelScore πKer) τ).1
  have hmin := (minimaxSampleRisk_admissibilityClass_bracket P oneLaw
    (isAdmissibilityMeasurable_kernelScore πKer) hne hζ hblind m).1
  linarith

/-- **Split-budget sampled-decoding exact-value certificate**: when an independent margin split
$(\Omega_\kappa,
\mu_\kappa)$ certifies $\kappa(\xi) \le \kappa_U(w)$ with probability at least $1 - \delta_1$, and
the $N$-input sampled-decoding audit runs at confidence $\delta_2$, then with probability at least
$1 - (\delta_1 + \delta_2)$ over the product measure, the joint plug-in certificate evaluated at
$q_U = \kappa_U(w) + 2|\mathcal{Y}|e^{-2r\xi^2}$ lower-bounds $V^\star_\tau$ and
$R_m(\mathcal{F}_{\tau,\zeta})$ uniformly in $m$. -/
theorem plugin_vstar_split_certificate [Nonempty Y] (P : Measure X)
    [IsProbabilityMeasure P] (oneLaw : (X → Y) → Measure (X × Y))
    [∀ f, IsProbabilityMeasure (oneLaw f)] (πKer : Kernel X Y) [IsMarkovKernel πKer]
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P (kernelScore πKer) τ) {ζ : ℝ} (hζ : 0 < ζ)
    (hblind : IsTargetBlindOn oneLaw (admissibleCore P (kernelScore πKer) τ))
    {ξ : ℝ} (hξ : 0 ≤ ξ) {r : ℕ} (hr : 0 < r) {N : ℕ} (hN : 0 < N)
    {W : Type*} [MeasurableSpace W] (μκ : Measure W) [IsProbabilityMeasure μκ]
    {κU : W → ℝ} (hκU_m : Measurable κU) {δ₁ δ₂ : ℝ}
    (hκ_cert : 1 - δ₁ ≤ μκ.real {w : W | marginMass P (kernelScore πKer) τ ξ ≤ κU w})
    (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1) :
    let μ := P ⊗ₘ sampleKernel πKer r
    1 - (δ₁ + δ₂) ≤ (μκ.prod (Measure.pi fun _ : Fin N ↦ μ)).real
      {p : W × (Fin N → X × (Fin r → Y)) |
        let qU := κU p.1 + pluginDepthTerm Y r ξ
        let Cplug := pluginJointCertificate Y (pluginMultiplicityStat τ p.2)
          (pluginOverlapStat τ p.2) (hoeffdingRadius δ₂ N) qU
        Cplug ≤ exactBlindValue P (kernelScore πKer) τ ∧
          ∀ m : ℕ, Cplug ≤ minimaxSampleRisk P oneLaw
            (admissibilityClass P (kernelScore πKer) τ ζ) m} := by
  intro μ
  classical
  let μN := Measure.pi fun _ : Fin N ↦ μ
  let q := pluginErrorMass Y P (kernelScore πKer) τ ξ r
  let eps := hoeffdingRadius δ₂ N
  let E₁ : Set W := {w : W | marginMass P (kernelScore πKer) τ ξ ≤ κU w}
  let E₂ : Set (Fin N → X × (Fin r → Y)) :=
    {z | pluginJointCertificate Y (pluginMultiplicityStat τ z) (pluginOverlapStat τ z) eps q ≤
      exactBlindValue P (kernelScore πKer) τ}
  have hE₁m : MeasurableSet E₁ := measurableSet_le measurable_const hκU_m
  have hE₂m : MeasurableSet E₂ := by
    let gV : X × (Fin r → Y) → ℝ := fun p ↦ multiplicityScore (pluginAdmissibleSet τ p.2)
    have hgVm : Measurable gV := measurable_pluginAdmissibleSet_comp τ r multiplicityScore
    let gD : X × (Fin r → Y) → ℝ :=
      fun p ↦ if 2 ≤ (pluginAdmissibleSet τ p.2).card then 1 else 0
    have hgDm : Measurable gD :=
      measurable_pluginAdmissibleSet_comp τ r (fun A ↦ if 2 ≤ A.card then 1 else 0)
    have hm_cert : Measurable (fun z : Fin N → X × (Fin r → Y) ↦
        pluginJointCertificate Y (pluginMultiplicityStat τ z) (pluginOverlapStat τ z) eps q) := by
      simp only [pluginJointCertificate_def, pluginMultiplicityStat_def, pluginOverlapStat_def]
      exact (((measurable_empMean hgVm).sub_const _).max measurable_const).max
        ((((measurable_empMean hgDm).sub_const _).sub_const _).max measurable_const
          |>.const_mul _)
    exact measurableSet_le hm_cert measurable_const
  have hE₂_ge : 1 - δ₂ ≤ μN.real E₂ :=
    (plugin_vstar_certificate P oneLaw πKer hne hζ hblind hξ hr hN hδ₂0 hδ₂1).trans
      (measureReal_mono fun _ hz ↦ hz.1)
  have hprod_ge := prod_measureReal_prod_ge μκ μN hE₁m hE₂m hκ_cert hE₂_ge
  refine hprod_ge.trans (measureReal_mono fun ⟨w, z⟩ ⟨hw, hz⟩ ↦ ?_)
  have hw' : marginMass P (kernelScore πKer) τ ξ ≤ κU w := Set.mem_ofPred_eq.mp hw
  have hz' : pluginJointCertificate Y (pluginMultiplicityStat τ z) (pluginOverlapStat τ z)
      eps q ≤ exactBlindValue P (kernelScore πKer) τ := Set.mem_ofPred_eq.mp hz
  have hq_le : q ≤ κU w + pluginDepthTerm Y r ξ := by
    dsimp [q]; rw [pluginErrorMass_def]; linarith
  have hbV0 : 0 ≤ 1 - 1 / (Fintype.card Y : ℝ) := by
    have hC : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
    exact sub_nonneg.mpr (div_le_one_of_le₀ hC (by positivity))
  have hC_mono : pluginJointCertificate Y (pluginMultiplicityStat τ z) (pluginOverlapStat τ z)
      eps (κU w + pluginDepthTerm Y r ξ) ≤
      pluginJointCertificate Y (pluginMultiplicityStat τ z) (pluginOverlapStat τ z) eps q := by
    simp only [pluginJointCertificate_def]
    refine max_le_max (max_le_max ?_ le_rfl)
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (by norm_num))
    nlinarith
  have hC_le := hC_mono.trans hz'
  exact ⟨hC_le, fun m ↦ hC_le.trans (minimaxSampleRisk_admissibilityClass_bracket P oneLaw
    (isAdmissibilityMeasurable_kernelScore πKer) hne hζ hblind m).1⟩

/-- Two-point Bernoulli measure on `Bool` assigning probability `p` to `true` and `1 - p` to
`false`. -/
noncomputable def bernoulliBool (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true

/-- Definitional unfolding of `bernoulliBool`. -/
lemma bernoulliBool_def (p : ℝ) : bernoulliBool p =
    ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true := by
  unfold bernoulliBool; rfl

/-- `bernoulliBool p` is a probability measure whenever $p \in [0, 1]$. -/
lemma isProbabilityMeasure_bernoulliBool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBool p) where
  measure_univ := by
    simp only [bernoulliBool_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

/-- **Necessity of a threshold margin (`\label{rem:plugin_margin}` — TV bound)**:
for any threshold $\tau \in (0, 1/2]$, any margin $\xi \in (0, \tau)$, and any finite decoding
depth $r \in \mathbb{N}$, two binary distributions placing probabilities $\tau$ and $\tau - \xi$
on `true` (so one admits both labels and the other admits only `false`) satisfy
$1 - \mathrm{TV}(P_1^{\otimes r}, P_2^{\otimes r}) \ge (1 - \xi/\tau)^r \ge 1 - r\xi/\tau$. -/
theorem margin_necessity_tv_bound {τ ξ : ℝ} (hξ0 : 0 < ξ) (hξτ : ξ < τ)
    (hτhalf : τ ≤ 1 / 2) (r : ℕ) :
    let μ₁ := bernoulliBool τ
    let μ₂ := bernoulliBool (τ - ξ)
    (1 - ξ / τ) ^ r ≤ 1 - probTvDist (Measure.pi fun _ : Fin r ↦ μ₁)
        (Measure.pi fun _ : Fin r ↦ μ₂) ∧
      1 - (r : ℝ) * (ξ / τ) ≤ 1 - probTvDist (Measure.pi fun _ : Fin r ↦ μ₁)
        (Measure.pi fun _ : Fin r ↦ μ₂) := by
  intro μ₁ μ₂
  have hτ0 : 0 < τ := hξ0.trans hξτ
  have hτ1 : τ ≤ 1 := hτhalf.trans (by norm_num)
  have hτξ0 : 0 ≤ τ - ξ := sub_nonneg.mpr hξτ.le
  have hτξ1 : τ - ξ ≤ 1 := by linarith
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_bernoulliBool hτ0.le hτ1
  have : IsProbabilityMeasure μ₂ := isProbabilityMeasure_bernoulliBool hτξ0 hτξ1
  let Q₁ : Measure (Fin r → Bool) := Measure.pi fun _ : Fin r ↦ μ₁
  let Q₂ : Measure (Fin r → Bool) := Measure.pi fun _ : Fin r ↦ μ₂
  let c : ℝ := 1 - ξ / τ
  have hc0 : 0 ≤ c := sub_nonneg.mpr ((div_le_one hτ0).mpr hξτ.le)
  have hc1 : c ≤ 1 := sub_le_self 1 (div_nonneg hξ0.le hτ0.le)
  have hc_pow0 : 0 ≤ c ^ r := pow_nonneg hc0 r
  have hc_pow1 : c ^ r ≤ 1 := pow_le_one₀ hc0 hc1
  have hcoord : ∀ b : Bool, ENNReal.ofReal c * μ₁ {b} ≤ μ₂ {b} := fun b ↦ by
    cases b
    · have hle : μ₁ {false} ≤ μ₂ {false} := by
        simp only [μ₁, μ₂, bernoulliBool_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _),
          Measure.dirac_apply' _ (MeasurableSet.singleton _), Set.mem_singleton_iff,
          Bool.true_eq_false, Set.indicator_of_notMem, not_false_eq_true, mul_zero,
          add_zero, mul_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hc1)).trans hle
    · have heq : ENNReal.ofReal c * μ₁ {true} = μ₂ {true} := by
        simp only [μ₁, μ₂, bernoulliBool_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _),
          Measure.dirac_apply' _ (MeasurableSet.singleton _), Set.mem_singleton_iff,
          Bool.false_eq_true, Set.indicator_of_notMem, not_false_eq_true, mul_zero,
          zero_add, mul_one]
        rw [← ENNReal.ofReal_mul hc0]
        congr 1; dsimp [c]; field_simp [hτ0.ne']
      exact heq.le
  have hle_Q₁ : ENNReal.ofReal (c ^ r) • Q₁ ≤ Q₁ := Measure.le_iff.mpr fun s _ ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hc_pow1)
  have hle_Q₂ : ENNReal.ofReal (c ^ r) • Q₁ ≤ Q₂ := Measure.le_iff.mpr fun s _ ↦ by
    let sFin : Finset (Fin r → Bool) := s.toFinite.toFinset
    have hdisj :
        (sFin : Set (Fin r → Bool)).PairwiseDisjoint (fun v ↦ ({v} : Set (Fin r → Bool))) :=
      fun u _ v _ huv ↦ Set.disjoint_singleton.mpr huv
    have hunion : (⋃ v ∈ sFin, ({v} : Set (Fin r → Bool))) = s := by ext x; simp [sFin]
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← hunion,
      measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.singleton _),
      measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.singleton _), Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hrect : ({v} : Set (Fin r → Bool)) = Set.pi Set.univ fun t : Fin r ↦ {v t} := by
      ext w; simp [funext_iff]
    rw [hrect, Measure.pi_pi, Measure.pi_pi]
    have hpow : ENNReal.ofReal (c ^ r) = ∏ _t : Fin r, ENNReal.ofReal c := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hc0]
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun t _ ↦ hcoord (v t)
  have hinf_lt : (Q₁ ⊓ Q₂) Set.univ < ⊤ :=
    lt_of_le_of_lt ((inf_le_left : Q₁ ⊓ Q₂ ≤ Q₁) Set.univ) (measure_lt_top Q₁ Set.univ)
  have hinf_ge : (ENNReal.ofReal (c ^ r) • Q₁).real Set.univ ≤ (Q₁ ⊓ Q₂).real Set.univ :=
    ENNReal.toReal_mono hinf_lt.ne ((le_inf hle_Q₁ hle_Q₂) Set.univ)
  have htv := two_mul_inf_real_univ_add_tvDist (μ := Q₁) (ν := Q₂)
  rw [probReal_univ (μ := Q₁), probReal_univ (μ := Q₂)] at htv
  have htv_eq : (Q₁ ⊓ Q₂).real Set.univ = 1 - probTvDist Q₁ Q₂ := by
    rw [probTvDist_def]; linarith
  have hsmul_univ : (ENNReal.ofReal (c ^ r) • Q₁).real Set.univ = c ^ r := by
    rw [Measure.real_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.toReal_ofReal hc_pow0]
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(ξ / τ) by
    linarith [(div_le_one hτ0).mpr hξτ.le]) r
  have hbern' : 1 - (r : ℝ) * (ξ / τ) ≤ c ^ r := by
    dsimp [c]
    rw [show 1 - ξ / τ = 1 + -(ξ / τ) from sub_eq_add_neg _ _]
    linarith [hbern]
  have hmain : c ^ r ≤ 1 - probTvDist Q₁ Q₂ := by linarith [hinf_ge, htv_eq, hsmul_univ]
  exact ⟨hmain, hbern'.trans hmain⟩

/-- **Necessity of a threshold margin (`\label{rem:plugin_margin}` — decision error floor)**:
no finite-depth plug-in rule $\hat\phi : \mathrm{Fin}\, r \to \mathrm{Bool} \to \mathrm{Bool}$
uniformly distinguishes admissible sets $\{true, false\}$ vs $\{false\}$ when label probabilities
lie within $\xi$ of $\tau$: worst-case failure probability is at least
$\frac{1}{2}(1 - \xi/\tau)^r \ge \frac{1}{2}(1 - r\xi/\tau)$. -/
theorem margin_necessity_risk_floor {τ ξ : ℝ} (hξ0 : 0 < ξ) (hξτ : ξ < τ)
    (hτhalf : τ ≤ 1 / 2) (r : ℕ) (φ : (Fin r → Bool) → Bool) :
    let μ₁ := bernoulliBool τ
    let μ₂ := bernoulliBool (τ - ξ)
    let Q₁ : Measure (Fin r → Bool) := Measure.pi fun _ : Fin r ↦ μ₁
    let Q₂ : Measure (Fin r → Bool) := Measure.pi fun _ : Fin r ↦ μ₂
    (1 / 2 : ℝ) * (1 - (r : ℝ) * (ξ / τ)) ≤
      max (Q₁.real {ys : Fin r → Bool | φ ys ≠ true})
          (Q₂.real {ys : Fin r → Bool | φ ys ≠ false}) := by
  intro μ₁ μ₂ Q₁ Q₂
  have hτ0 : 0 < τ := hξ0.trans hξτ
  have hτ1 : τ ≤ 1 := hτhalf.trans (by norm_num)
  have hτξ0 : 0 ≤ τ - ξ := sub_nonneg.mpr hξτ.le
  have hτξ1 : τ - ξ ≤ 1 := by linarith
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_bernoulliBool hτ0.le hτ1
  have : IsProbabilityMeasure μ₂ := isProbabilityMeasure_bernoulliBool hτξ0 hτξ1
  have htv := two_mul_inf_real_univ_add_tvDist (μ := Q₁) (ν := Q₂)
  rw [probReal_univ (μ := Q₁), probReal_univ (μ := Q₂)] at htv
  have hinf_eq : (Q₁ ⊓ Q₂).real Set.univ = 1 - probTvDist Q₁ Q₂ := by
    rw [probTvDist_def]; linarith
  have hsum_ge : (Q₁ ⊓ Q₂).real Set.univ ≤
      Q₁.real {ys : Fin r → Bool | φ ys ≠ true} +
        Q₂.real {ys : Fin r → Bool | φ ys ≠ false} := by
    let μ : Measure (Fin r → Bool) := Q₁ ⊓ Q₂
    have hμ₁ : μ ≤ Q₁ := inf_le_left
    have hμ₂ : μ ≤ Q₂ := inf_le_right
    have hcover : {ys : Fin r → Bool | φ ys ≠ true} ∪ {ys : Fin r → Bool | φ ys ≠ false} =
        Set.univ := by
      ext ys; cases h : φ ys <;> simp
    have hle1 : μ.real Set.univ ≤
        μ.real {ys | φ ys ≠ true} + μ.real {ys | φ ys ≠ false} := by
      rw [← hcover]; exact measureReal_union_le _ _
    have hle2 : μ.real {ys | φ ys ≠ true} ≤ Q₁.real {ys | φ ys ≠ true} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hμ₁ _)
    have hle3 : μ.real {ys | φ ys ≠ false} ≤ Q₂.real {ys | φ ys ≠ false} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hμ₂ _)
    linarith
  have hbound := (margin_necessity_tv_bound hξ0 hξτ hτhalf r).2
  linarith [le_max_left (Q₁.real {ys | φ ys ≠ true}) (Q₂.real {ys | φ ys ≠ false}),
    le_max_right (Q₁.real {ys | φ ys ≠ true}) (Q₂.real {ys | φ ys ≠ false})]

end SplitBudgetAndMarginNecessity

/-! ### Content moderation instantiation and ternary non-vacuity check -/

section ModerationExample

/-- Comments in the content-moderation illustration: explicit lexical
insults, clearly safe comments, and sarcastic personal attacks (such as ``That was a brilliant
move, genius''). -/
inductive ModerationComment : Type
  | explicitInsult
  | clearSafe
  | sarcasticAttack
  deriving DecidableEq

instance instNonemptyModerationComment : Nonempty ModerationComment := ⟨.explicitInsult⟩

instance instFintypeModerationComment : Fintype ModerationComment :=
  Fintype.ofEquiv (Fin 3)
    { toFun := ![.explicitInsult, .clearSafe, .sarcasticAttack]
      invFun := fun
        | .explicitInsult => 0
        | .clearSafe => 1
        | .sarcasticAttack => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance instMeasurableSpaceModerationComment : MeasurableSpace ModerationComment := ⊤
instance instDiscreteMeasurableSpaceModerationComment :
    DiscreteMeasurableSpace ModerationComment := ⟨fun _ ↦ trivial⟩

/-- Binary moderation labels $\mathcal{Y} = \{\mathrm{safe}, \mathrm{toxic}\}$ ordered by
$\mathrm{safe} < \mathrm{toxic}$. -/
inductive ToxicityLabel : Type
  | safe
  | toxic
  deriving DecidableEq

instance instNonemptyToxicityLabel : Nonempty ToxicityLabel := ⟨.safe⟩

instance instFintypeToxicityLabel : Fintype ToxicityLabel :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .toxic else .safe
      invFun := fun
        | .safe => false
        | .toxic => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun y ↦ by cases y <;> rfl }

instance instLinearOrderToxicityLabel : LinearOrder ToxicityLabel :=
  LinearOrder.lift' (fun
    | .safe => (false : Bool)
    | .toxic => true) fun a b h ↦ by cases a <;> cases b <;> simp_all

instance instMeasurableSpaceToxicityLabel : MeasurableSpace ToxicityLabel := ⊤
instance instDiscreteMeasurableSpaceToxicityLabel : DiscreteMeasurableSpace ToxicityLabel :=
  ⟨fun _ ↦ trivial⟩

/-- Deployment comment distribution putting mass $2/5$ on sarcastic borderline comments, $3/10$ on
explicit insults, and $3/10$ on clear safe comments. -/
noncomputable def moderationProb : Measure ModerationComment :=
  ENNReal.ofReal (3 / 10 : ℝ) • Measure.dirac .explicitInsult +
    ENNReal.ofReal (3 / 10 : ℝ) • Measure.dirac .clearSafe +
    ENNReal.ofReal (2 / 5 : ℝ) • Measure.dirac .sarcasticAttack

instance instIsProbabilityMeasureModerationProb : IsProbabilityMeasure moderationProb where
  measure_univ := by
    simp only [moderationProb, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Operative target reading (ii): only literal lexical insults are toxic
(`sarcasticAttack ↦ safe`). -/
def literalModerationRule : ModerationComment → ToxicityLabel
  | .explicitInsult => .toxic
  | .clearSafe => .safe
  | .sarcasticAttack => .safe

/-- Alternative reading (i): pragmatic personal attacks including sarcasm are toxic. -/
def pragmaticModerationRule : ModerationComment → ToxicityLabel
  | .explicitInsult => .toxic
  | .clearSafe => .safe
  | .sarcasticAttack => .toxic

/-- Model decoding probability kernel assigning equal probability $1/2$ to both labels on sarcastic
borderline comments and full probability $1$ to the unique label on clear comments. -/
noncomputable def moderationScoreKernel : Kernel ModerationComment ToxicityLabel where
  toFun
    | .explicitInsult => Measure.dirac .toxic
    | .clearSafe => Measure.dirac .safe
    | .sarcasticAttack =>
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac .safe +
          ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac .toxic
  measurable' := Measurable.of_discrete

instance instIsMarkovKernelModerationScoreKernel :
    IsMarkovKernel moderationScoreKernel where
  isProbabilityMeasure x := by
    cases x <;> dsimp [moderationScoreKernel] <;> try infer_instance
    exact ⟨by
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

/-- Fixed-description justification oracle mapping sarcastic comments deterministically to the
pragmatic justification (coded as `Bool.true` for pragmatic/insult, `Bool.false` for safe). -/
noncomputable def moderationOracle : Kernel (Unit × ModerationComment) Bool where
  toFun p := match p.2 with
    | .explicitInsult => Measure.dirac true
    | .clearSafe => Measure.dirac false
    | .sarcasticAttack => Measure.dirac true
  measurable' := Measurable.of_discrete

instance instIsMarkovKernelModerationOracle : IsMarkovKernel moderationOracle where
  isProbabilityMeasure p := by
    rcases p with ⟨_, _ | _ | _⟩ <;> dsimp [moderationOracle] <;> infer_instance

/-- Deterministic justification decoder mapping a justification boolean to `ToxicityLabel`. -/
def moderationDecoder (p : Bool × ModerationComment) : ToxicityLabel :=
  if p.1 then .toxic else .safe

/-- **Joint verification of the content-moderation model**:
all hypotheses of the main theorems hold jointly on a non-degenerate model with
$D^\star_{1/5} = 2/5$, $V^\star_{1/5} = 1/5$, oracle error $\epsilon_g = 2/5$ against the literal
target, sample-independent minimax risk $R_m(\mathsf{Sel}_{1/5}) = 1/5$, and a positive
finite-sample certificate at $N = 100$, $\delta = 1/10$. -/
theorem moderation_example_joint_certificate :
    let π := kernelScore moderationScoreKernel
    IsAdmissibilityMeasurable π ∧
      IsAdmissibleNonemptyAE moderationProb π (1 / 5) ∧
      overlapMass moderationProb π (1 / 5) = 2 / 5 ∧
      exactBlindValue moderationProb π (1 / 5) = 1 / 5 ∧
      literalModerationRule ∈ admissibleCore moderationProb π (1 / 5) ∧
      pragmaticModerationRule ∈ admissibleCore moderationProb π (1 / 5) ∧
      disagreement moderationProb literalModerationRule pragmaticModerationRule = 2 / 5 ∧
      oracleError moderationProb moderationOracle moderationDecoder () literalModerationRule =
        2 / 5 ∧
      (∀ m : ℕ, minimaxSampleRisk moderationProb
        (fun _ ↦ oneExampleLaw moderationProb moderationOracle
          (Measurable.of_discrete (f := moderationDecoder)) ())
        (admissibleCore moderationProb π (1 / 5)) m = 1 / 5) ∧
      (1 - (1 / 10 : ℝ) ≤ (Measure.pi fun _ : Fin 100 ↦ moderationProb).real
        {z : Fin 100 → ModerationComment |
          let floor := max (empOverlapStat π (1 / 5) z - hoeffdingRadius (1 / 10) 100) 0 / 2
          ∀ m : ℕ, floor ≤ minimaxSampleRisk moderationProb
            (fun _ ↦ oneExampleLaw moderationProb moderationOracle
              (Measurable.of_discrete (f := moderationDecoder)) ())
            (admissibilityClass moderationProb π (1 / 5) (1 / 10)) m}) := by
  intro π
  have hπ : IsAdmissibilityMeasurable π := isAdmissibilityMeasurable_kernelScore _
  have hscore_explicit_safe : π .safe .explicitInsult = 0 := by
    simp [π, kernelScore_def, moderationScoreKernel]
  have hscore_explicit_toxic : π .toxic .explicitInsult = 1 := by
    simp [π, kernelScore_def, moderationScoreKernel]
  have hscore_clear_safe : π .safe .clearSafe = 1 := by
    simp [π, kernelScore_def, moderationScoreKernel]
  have hscore_clear_toxic : π .toxic .clearSafe = 0 := by
    simp [π, kernelScore_def, moderationScoreKernel]
  have hscore_sarc_safe : π .safe .sarcasticAttack = 1 / 2 := by
    simp [π, kernelScore_def, moderationScoreKernel, Measure.real_def]
  have hscore_sarc_toxic : π .toxic .sarcasticAttack = 1 / 2 := by
    simp [π, kernelScore_def, moderationScoreKernel, Measure.real_def]
  have hne : IsAdmissibleNonemptyAE moderationProb π (1 / 5) :=
    ae_of_all moderationProb fun x ↦ by
      cases x
      · exact ⟨.toxic, mem_admissibleSet.mpr (by rw [hscore_explicit_toxic]; norm_num)⟩
      · exact ⟨.safe, mem_admissibleSet.mpr (by rw [hscore_clear_safe]; norm_num)⟩
      · exact ⟨.safe, mem_admissibleSet.mpr (by rw [hscore_sarc_safe]; norm_num)⟩
  have hA_explicit : admissibleSet π (1 / 5) .explicitInsult = {.toxic} := by
    ext y; cases y <;> simp [hscore_explicit_safe, hscore_explicit_toxic]; norm_num
  have hA_clear : admissibleSet π (1 / 5) .clearSafe = {.safe} := by
    ext y; cases y <;> simp [hscore_clear_safe, hscore_clear_toxic]; norm_num
  have hA_sarc : admissibleSet π (1 / 5) .sarcasticAttack = {.safe, .toxic} := by
    ext y; cases y <;> simp [hscore_sarc_safe, hscore_sarc_toxic] <;> norm_num
  have hP_sarc : moderationProb.real {.sarcasticAttack} = 2 / 5 := by
    simp [moderationProb, Measure.real_def, Measure.dirac_apply']; norm_num
  have hB_eq : {x : ModerationComment | 2 ≤ (admissibleSet π (1 / 5) x).card} =
      {.sarcasticAttack} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    cases x
    · rw [hA_explicit]; simp
    · rw [hA_clear]; simp
    · rw [hA_sarc]; simp
  have hD : overlapMass moderationProb π (1 / 5) = 2 / 5 := by
    rw [overlapMass_def, hB_eq, hP_sarc]
  have hV : exactBlindValue moderationProb π (1 / 5) = 1 / 5 := by
    have hk : ∀ x : ModerationComment, admissibleMultiplicity π (1 / 5) x ≤ 2 := fun x ↦ by
      rw [admissibleMultiplicity_def]
      cases x
      · rw [hA_explicit]; simp
      · rw [hA_clear]; simp
      · rw [hA_sarc]; simp
    have hV_eq := (exactBlindValue_eq_half_overlapMass_iff moderationProb hπ (1 / 5)).mpr
      (ae_of_all moderationProb hk)
    rw [hV_eq, hD]; norm_num
  have hlit : literalModerationRule ∈ admissibleCore moderationProb π (1 / 5) := by
    refine ⟨Measurable.of_discrete, ae_of_all moderationProb fun x ↦ ?_⟩
    cases x <;> simp only [mem_admissibleSet, literalModerationRule]
    · rw [hscore_explicit_toxic]; norm_num
    · rw [hscore_clear_safe]; norm_num
    · rw [hscore_sarc_safe]; norm_num
  have hprag : pragmaticModerationRule ∈ admissibleCore moderationProb π (1 / 5) := by
    refine ⟨Measurable.of_discrete, ae_of_all moderationProb fun x ↦ ?_⟩
    cases x <;> simp only [mem_admissibleSet, pragmaticModerationRule]
    · rw [hscore_explicit_toxic]; norm_num
    · rw [hscore_clear_safe]; norm_num
    · rw [hscore_sarc_toxic]; norm_num
  have hdis_set : {x : ModerationComment |
      literalModerationRule x ≠ pragmaticModerationRule x} = {.sarcasticAttack} := by
    ext x; cases x <;> simp [literalModerationRule, pragmaticModerationRule]
  have hdis :
      disagreement moderationProb literalModerationRule pragmaticModerationRule = 2 / 5 := by
    rw [disagreement_def, hdis_set, hP_sarc]
  have herr_oracle :
      oracleError moderationProb moderationOracle moderationDecoder () literalModerationRule =
        2 / 5 := by
    rw [oracleError_eq_oneExampleLaw moderationProb moderationOracle
        (Measurable.of_discrete (f := moderationDecoder)) ()
        (Measurable.of_discrete (f := literalModerationRule)),
      oneExampleLaw_def, Measure.real_def, Measure.compProd_apply (MeasurableSet.of_discrete)]
    have hpt : ∀ x : ModerationComment,
        observedLabelKernel moderationOracle
            (Measurable.of_discrete (f := moderationDecoder)) () x
          (Prod.mk x ⁻¹' {q : ModerationComment × ToxicityLabel |
            q.2 ≠ literalModerationRule q.1}) =
        ({.sarcasticAttack} : Set ModerationComment).indicator 1 x := fun x ↦ by
      cases x <;>
        simp [observedLabelKernel_apply, moderationOracle, moderationDecoder,
          literalModerationRule, Measure.map_dirac, Measure.dirac_apply']
    simp_rw [hpt, lintegral_indicator_one (MeasurableSet.singleton _), ← Measure.real_def, hP_sarc]
  have hmin : ∀ m : ℕ, minimaxSampleRisk moderationProb
      (fun _ ↦ oneExampleLaw moderationProb moderationOracle
        (Measurable.of_discrete (f := moderationDecoder)) ())
      (admissibleCore moderationProb π (1 / 5)) m = 1 / 5 := fun m ↦ by
    have h := (deployed_exact_minimax moderationProb
      (fun _ ↦ oneExampleLaw moderationProb moderationOracle
        (Measurable.of_discrete (f := moderationDecoder)) ())
      hπ hne (isTargetBlindOn_iff.mpr fun _ _ _ _ ↦ rfl) m).1
    rwa [hV] at h
  have hend := end_to_end_certificate_oracle moderationProb moderationOracle
    (Measurable.of_discrete (f := moderationDecoder)) () hπ hne
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : 0 < 100)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1)
  refine ⟨hπ, hne, hD, hV, hlit, hprag, hdis, herr_oracle, hmin, ?_⟩
  exact hend.trans (measureReal_mono fun z hz m ↦ (hz.1 m).1)

/-- 3-label Markov kernel putting uniform mass $1/3$ on all three labels on `0 : Fin 2` and point
mass on label `0` on `1 : Fin 2`, exercising the $k = 3$ branch of `jointExactValueCertificate`. -/
noncomputable def ternaryScoreKernel : Kernel (Fin 2) (Fin 3) where
  toFun
    | 0 => ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac 1 +
        ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac 2
    | 1 => Measure.dirac 0
  measurable' := Measurable.of_discrete

instance instIsMarkovKernelTernaryScoreKernel : IsMarkovKernel ternaryScoreKernel where
  isProbabilityMeasure x := by
    fin_cases x
    · exact ⟨by
        have hsum :
            ((ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (0 : Fin 3) +
              ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac 1 +
              ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac 2 : Measure (Fin 3)) Set.univ) = 1 := by
          simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
        exact hsum⟩
    · change IsProbabilityMeasure (Measure.dirac (0 : Fin 3)); infer_instance

/-- Uniform base distribution on `Fin 2` for the 3-label non-vacuity check. -/
noncomputable def ternaryBaseMeasure : Measure (Fin 2) :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1

instance instIsProbabilityMeasureTernaryBaseMeasure :
    IsProbabilityMeasure ternaryBaseMeasure where
  measure_univ := by
    simp only [ternaryBaseMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- **3-label non-vacuity check**: in a 3-class model where $P(k(X) = 3) = 1/2$, we have
$\frac{1}{2} D^\star_{1/5} = 1/4 < V^\star_{1/5} = 1/3$, and `jointExactValueCertificate`
strictly beats the overlap branch on empirical data witnessing a
$\widehat V^\star - \frac{1}{2}\widehat D^\star$ gap. -/
theorem ternary_strict_vstar_improvement :
    let P := ternaryBaseMeasure
    let π := kernelScore ternaryScoreKernel
    overlapMass P π (1 / 5) = 1 / 2 ∧
      exactBlindValue P π (1 / 5) = 1 / 3 ∧
      (1 / 2 : ℝ) * overlapMass P π (1 / 5) < exactBlindValue P π (1 / 5) ∧
      (1 / 2 : ℝ) * max (1 / 2 - (1 / 10 : ℝ)) 0 <
        jointExactValueCertificate (Fin 3) (1 / 3) (1 / 2) (1 / 10) := by
  intro P π
  have h0 : ∀ y : Fin 3, π y 0 = 1 / 3 := fun y ↦ by
    fin_cases y <;> simp [π, kernelScore_def, ternaryScoreKernel, Measure.real_def]
  have h10 : π 0 1 = 1 := by simp [π, kernelScore_def, ternaryScoreKernel]
  have h11 : π 1 1 = 0 := by simp [π, kernelScore_def, ternaryScoreKernel]
  have h12 : π 2 1 = 0 := by simp [π, kernelScore_def, ternaryScoreKernel]
  have hA0 : admissibleSet π (1 / 5) 0 = Finset.univ := by
    ext y; simp [mem_admissibleSet, h0 y]; norm_num
  have hA1 : admissibleSet π (1 / 5) 1 = {0} := by
    ext y; fin_cases y <;> simp [h10, h11, h12]; norm_num
  have hB : {x : Fin 2 | 2 ≤ (admissibleSet π (1 / 5) x).card} = {0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    fin_cases x
    · change 2 ≤ (admissibleSet π (1 / 5) 0).card ↔ (0 : Fin 2) = 0; rw [hA0]; simp
    · change 2 ≤ (admissibleSet π (1 / 5) 1).card ↔ (1 : Fin 2) = 0; rw [hA1]; simp
  have hP0 : P.real {0} = 1 / 2 := by
    simp [P, ternaryBaseMeasure, Measure.real_def, Measure.dirac_apply']
  have hP1 : P.real {1} = 1 / 2 := by
    simp [P, ternaryBaseMeasure, Measure.real_def, Measure.dirac_apply']
  have hD : overlapMass P π (1 / 5) = 1 / 2 := by rw [overlapMass_def, hB, hP0]
  have hV : exactBlindValue P π (1 / 5) = 1 / 3 := by
    rw [exactBlindValue_eq_integral_multiplicityScore, integral_fintype Integrable.of_finite,
      Fin.sum_univ_two, hA0, hA1]
    simp only [multiplicityScore_def, Finset.univ_nonempty, ite_true, Finset.card_univ,
      Fintype.card_fin, Finset.singleton_nonempty, Finset.card_singleton, smul_eq_mul]
    rw [hP0, hP1]
    norm_num
  refine ⟨hD, hV, by linarith, ?_⟩
  rw [jointExactValueCertificate_def]
  norm_num [Fintype.card_fin]

end ModerationExample

end Papers.arxiv_2607_08961

end
