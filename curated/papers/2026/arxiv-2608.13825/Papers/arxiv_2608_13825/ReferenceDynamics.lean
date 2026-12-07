module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Díaz-Infante Velasco, Yofre H.
   García Gómez, Jesús Adolfo Minjárez-Sosa, "Recursive Filtering and Stochastic Control under
   Finite Partition-Based Observations", arXiv:2608.13825 (v1), https://arxiv.org/abs/2608.13825.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2608_13825.Model

/-!
# Saturated Reference Dynamics, Trapezoidal Transition Kernel, and Explicit Filter

This module formalizes the illustrative saturated controlled reference model on $\mathcal{X} =
[0, 1]$ with control set $\mathcal{U} = \{-1, 0, 1\}$, the trapezoidal convolution density of
independent centered uniform perturbations, the mixed atomic-and-absolutely-continuous Markov
transition kernel, the four-class observable partition with atomic boundary classes and dominating
measures, and the closed-form predictive and conditional filter formulas under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2608_13825.RefState`, `Papers.arxiv_2608_13825.refLeb`,
  `Papers.arxiv_2608_13825.RefAction`, `Papers.arxiv_2608_13825.refSat`,
  `Papers.arxiv_2608_13825.refG`: state space $[0, 1]$, Lebesgue measure, action space
  $\{-1, 0, 1\}$, saturation map $\mathsf{S}$, and controlled state transition.
* `Papers.arxiv_2608_13825.unifSymmMeasure`, `Papers.arxiv_2608_13825.unifConvDensity`,
  `Papers.arxiv_2608_13825.map_add_unifSymmMeasure`, `Papers.arxiv_2608_13825.refNoiseDensity`:
  symmetric uniform law, trapezoidal convolution density, and exact convolution law theorem.
* `Papers.arxiv_2608_13825.refNoiseCDF`, `Papers.arxiv_2608_13825.refLowerAtom`,
  `Papers.arxiv_2608_13825.refUpperAtom`, `Papers.arxiv_2608_13825.refInteriorDensity`,
  `Papers.arxiv_2608_13825.stateKernel_refG_eq`: boundary atoms $q_0, q_1$, interior transition
  density $q(y \mid x, u)$, and transition kernel decomposition.
* `Papers.arxiv_2608_13825.refPartition`, `Papers.arxiv_2608_13825.refDomMeasure`,
  `Papers.arxiv_2608_13825.refBeta0`, `Papers.arxiv_2608_13825.refBeta1`,
  `Papers.arxiv_2608_13825.refPredInteriorDensity`,
  `Papers.arxiv_2608_13825.refPredictiveMeasure`, `Papers.arxiv_2608_13825.refObsProb`:
  four-class observable partition, dominating measures, predictive measure, observation
  probabilities, and explicit class-dependent conditional filter updates.

## Source correspondence

* Section 8.1 (,
  , `arXiv:2608.13825v1`) & Appendix E:
  `RefState`, `RefAction`, `refSat`, `refG`, `unifSymmMeasure`, `unifConvDensity`,
  `map_add_unifSymmMeasure`, `refNoiseDensity`, `stateKernel_refG_eq`.
* Section 8.2: `refThreshold`, `refPartition`, `refDomMeasure`.
* Section 8.3 (,
  , –
  ): `refBeta0`, `refBeta1`,
  `refPredInteriorDensity`, `refPredictiveMeasure_eq`, `refObsProb_zero`–`refObsProb_three`,
  `sum_refObsProb_eq_one`, `refFilter_lower_atom`, `refFilter_upper_atom`,
  `refFilter_lower_interior`, `refFilter_upper_interior`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Carriers, saturation map, and model parameters -/

/-- Compact hidden state space $\mathcal{X} = [0, 1]$ of the saturated reference model. -/
abbrev RefState : Type := Set.Icc (0 : ℝ) 1

/-- Lower boundary state $0 \in [0, 1]$. -/
def refZero : RefState := ⟨0, ⟨le_rfl, zero_le_one⟩⟩

/-- Upper boundary state $1 \in [0, 1]$. -/
def refOne : RefState := ⟨1, ⟨zero_le_one, le_rfl⟩⟩

@[simp] theorem coe_refZero : (refZero : ℝ) = 0 := rfl
@[simp] theorem coe_refOne : (refOne : ℝ) = 1 := rfl

theorem refZero_ne_refOne : refZero ≠ refOne := fun h ↦ zero_ne_one (congrArg Subtype.val h)

/-- Standard Borel space structure on the compact interval $[0, 1]$. -/
scoped instance instStandardBorelSpaceRefState : StandardBorelSpace RefState :=
  measurableSet_Icc.standardBorel

/-- Canonical Lebesgue probability measure on $\mathcal{X} = [0, 1]$ induced via `Measure.comap`. -/
noncomputable def refLeb : Measure RefState := Measure.comap Subtype.val volume

theorem refLeb_def : refLeb = Measure.comap Subtype.val volume := rfl

theorem measurableEmbedding_refState_val : MeasurableEmbedding (Subtype.val : RefState → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

theorem refLeb_apply (S : Set RefState) : refLeb S = volume (Subtype.val '' S) :=
  comap_subtype_coe_apply measurableSet_Icc volume S

theorem map_val_refLeb :
    refLeb.map (Subtype.val : RefState → ℝ) = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  map_comap_subtype_coe measurableSet_Icc volume

/-- The canonical Lebesgue measure on $[0, 1]$ is a probability measure. -/
instance instIsProbabilityMeasureRefLeb : IsProbabilityMeasure refLeb where
  measure_univ := by rw [refLeb_apply, Subtype.coe_image_univ, Real.volume_Icc]; norm_num

theorem refLeb_singleton_eq_zero (x : RefState) : refLeb {x} = 0 := by
  rw [refLeb_apply, Set.image_singleton, Real.volume_singleton]

/-- Singletons in $[0, 1]$ have zero `refLeb` measure. -/
instance instNullSingletonClassRefLeb : NullSingletonClass refLeb := ⟨refLeb_singleton_eq_zero⟩

/-- Finite set $\{-1, 0, 1\} \subset \mathbb{R}$ of reference control actions. -/
noncomputable abbrev RefActionFinset : Finset ℝ := {-1, 0, 1}

/-- Finite control action space $\mathcal{U} = \{-1, 0, 1\}$. -/
abbrev RefAction : Type := (RefActionFinset : Set ℝ)

/-- Control action $-1 \in \mathcal{U}$. -/
def refActNegOne : RefAction := ⟨-1, by simp [RefActionFinset]⟩

/-- Control action $0 \in \mathcal{U}$. -/
def refActZero : RefAction := ⟨0, by simp [RefActionFinset]⟩

/-- Control action $1 \in \mathcal{U}$. -/
def refActPosOne : RefAction := ⟨1, by simp [RefActionFinset]⟩

@[simp] theorem coe_refActNegOne : (refActNegOne : ℝ) = -1 := rfl
@[simp] theorem coe_refActZero : (refActZero : ℝ) = 0 := rfl
@[simp] theorem coe_refActPosOne : (refActPosOne : ℝ) = 1 := rfl

/-- Compact topological space structure on the finite control space $\mathcal{U}$. -/
scoped instance instCompactSpaceRefAction : CompactSpace RefAction :=
  isCompact_iff_compactSpace.mp RefActionFinset.finite_toSet.isCompact

/-- Discrete topology on the finite control space $\mathcal{U} \subset \mathbb{R}$. -/
scoped instance instDiscreteTopologyRefAction : DiscreteTopology RefAction :=
  discreteTopology_iff_forall_isOpen.mpr fun s ↦ isClosed_compl_iff.mp sᶜ.toFinite.isClosed

/-- Standard Borel space structure on $\mathcal{U} = \{-1, 0, 1\}$. -/
scoped instance instStandardBorelSpaceRefAction : StandardBorelSpace RefAction :=
  RefActionFinset.measurableSet.standardBorel

/-- Saturation map $\mathsf{S}(z) = \min\{1, \max\{0, z\}\}$ projecting $\mathbb{R}$ onto $[0, 1]$.
-/
noncomputable def refSat (z : ℝ) : RefState :=
  ⟨min 1 (max 0 z), ⟨le_min zero_le_one (le_max_left 0 z), min_le_left 1 (max 0 z)⟩⟩

@[simp] theorem coe_refSat (z : ℝ) : (refSat z : ℝ) = min 1 (max 0 z) := rfl

@[fun_prop]
theorem continuous_refSat : Continuous refSat :=
  Continuous.subtype_mk (continuous_const.min (continuous_const.max continuous_id)) _

@[fun_prop]
theorem measurable_refSat : Measurable refSat := continuous_refSat.measurable

theorem coe_refSat_eq_zero_iff {z : ℝ} : (refSat z : ℝ) = 0 ↔ z ≤ 0 := by
  rw [coe_refSat]
  rcases max_cases (0 : ℝ) z with ⟨h0, hz⟩ | ⟨h0, hz⟩ <;>
    rcases min_cases (1 : ℝ) (max 0 z) with ⟨h1, hm⟩ | ⟨h1, hm⟩ <;>
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

@[simp]
theorem refSat_eq_refZero_iff {z : ℝ} : refSat z = refZero ↔ z ≤ 0 := by
  rw [Subtype.ext_iff, coe_refZero, coe_refSat_eq_zero_iff]

theorem coe_refSat_eq_one_iff {z : ℝ} : (refSat z : ℝ) = 1 ↔ 1 ≤ z := by
  rw [coe_refSat]
  rcases max_cases (0 : ℝ) z with ⟨h0, hz⟩ | ⟨h0, hz⟩ <;>
    rcases min_cases (1 : ℝ) (max 0 z) with ⟨h1, hm⟩ | ⟨h1, hm⟩ <;>
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

@[simp]
theorem refSat_eq_refOne_iff {z : ℝ} : refSat z = refOne ↔ 1 ≤ z := by
  rw [Subtype.ext_iff, coe_refOne, coe_refSat_eq_one_iff]

theorem coe_refSat_of_mem_Ioo {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : (refSat z : ℝ) = z := by
  rw [coe_refSat, max_eq_right h0.le, min_eq_right h1.le]

theorem coe_refSat_of_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : (refSat z : ℝ) = z := by
  rw [coe_refSat, max_eq_right hz.1, min_eq_right hz.2]

@[simp]
theorem refSat_coe (x : RefState) : refSat (x : ℝ) = x :=
  Subtype.ext (coe_refSat_of_mem_Icc x.2)

/-- Autoregressive state coefficient $a = 0.85$. -/
noncomputable def refA : ℝ := 85 / 100

/-- Control gain coefficient $b = 0.12$. -/
noncomputable def refB : ℝ := 12 / 100

/-- Half-width $h_\eta = 0.04$ of the first uniform perturbation $\eta_t$. -/
noncomputable def refHη : ℝ := 4 / 100

/-- Half-width $h_\varepsilon = 0.02$ of the second uniform perturbation $\varepsilon_t$. -/
noncomputable def refHε : ℝ := 2 / 100

/-- Unsaturated conditional mean $m(x, u) = a x + b u$. -/
noncomputable def refMean (x : RefState) (u : RefAction) : ℝ := refA * (x : ℝ) + refB * (u : ℝ)

@[simp]
theorem refMean_apply (x : RefState) (u : RefAction) :
    refMean x u = refA * (x : ℝ) + refB * (u : ℝ) := rfl

@[fun_prop]
theorem continuous_refMean : Continuous fun xu : RefState × RefAction ↦ refMean xu.1 xu.2 :=
  (continuous_const.mul continuous_fst.subtype_val).add
    (continuous_const.mul continuous_snd.subtype_val)

/-- Saturated one-step transition function $G(x, u, e, v) = \mathsf{S}(a x + b u + e + v)$. -/
noncomputable def refG (p : RefState × RefAction × ℝ × ℝ) : RefState :=
  refSat (refMean p.1 p.2.1 + p.2.2.1 + p.2.2.2)

@[simp]
theorem refG_apply (p : RefState × RefAction × ℝ × ℝ) :
    refG p = refSat (refMean p.1 p.2.1 + p.2.2.1 + p.2.2.2) := rfl

@[fun_prop]
theorem continuous_refG : Continuous refG :=
  continuous_refSat.comp (((continuous_refMean.comp
    (continuous_fst.prodMk continuous_snd.fst)).add continuous_snd.snd.fst).add
    continuous_snd.snd.snd)

@[fun_prop]
theorem measurable_refG : Measurable refG := continuous_refG.measurable

/-! ### Symmetric uniform laws and trapezoidal convolution density -/

/-- Centered uniform measure $\mathrm{Unif}[-h, h]$ on $\mathbb{R}$ with Lebesgue density
$(2 h)^{-1} \mathbf{1}_{[-h, h]}$. -/
noncomputable def unifSymmMeasure (h : ℝ) : Measure ℝ :=
  volume.withDensity ((Set.Icc (-h) h).indicator fun _ ↦ ENNReal.ofReal (1 / (2 * h)))

theorem unifSymmMeasure_def (h : ℝ) :
    unifSymmMeasure h =
      volume.withDensity ((Set.Icc (-h) h).indicator fun _ ↦ ENNReal.ofReal (1 / (2 * h))) := rfl

theorem isProbabilityMeasure_unifSymmMeasure {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (unifSymmMeasure h) where
  measure_univ := by
    rw [unifSymmMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    have hmul : 1 / (2 * h) * (h - -h) = 1 := by field_simp; ring
    rw [hmul, ENNReal.ofReal_one]

/-- Law $\nu_\eta = \mathrm{Unif}[-0.04, 0.04]$ of the state perturbation $\eta_t$. -/
noncomputable def refNoiseEta : Measure ℝ := unifSymmMeasure refHη

/-- Law $\nu_\varepsilon = \mathrm{Unif}[-0.02, 0.02]$ of the state perturbation $\varepsilon_t$. -/
noncomputable def refNoiseEps : Measure ℝ := unifSymmMeasure refHε

/-- `refNoiseEta` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureRefNoiseEta : IsProbabilityMeasure refNoiseEta :=
  isProbabilityMeasure_unifSymmMeasure (by norm_num [refHη])

/-- `refNoiseEps` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureRefNoiseEps : IsProbabilityMeasure refNoiseEps :=
  isProbabilityMeasure_unifSymmMeasure (by norm_num [refHε])

/-- Trapezoidal probability density $f_W$ of $W = \eta + \varepsilon$ for independent uniform
laws on $[-h_\eta, h_\eta]$ and $[-h_\varepsilon, h_\varepsilon]$ with $0 < h_\varepsilon \le
h_\eta$. -/
noncomputable def unifConvDensity (hη hε w : ℝ) : ℝ :=
  if hη + hε < |w| then 0
  else if hη - hε < |w| then (hη + hε - |w|) / (4 * hη * hε)
  else 1 / (2 * hη)

theorem unifConvDensity_of_gt {hη hε w : ℝ} (hw : hη + hε < |w|) :
    unifConvDensity hη hε w = 0 := by
  rw [unifConvDensity]; split_ifs; rfl

theorem unifConvDensity_of_mem_Ioc {hη hε w : ℝ} (h1 : hη - hε < |w|) (h2 : |w| ≤ hη + hε) :
    unifConvDensity hη hε w = (hη + hε - |w|) / (4 * hη * hε) := by
  rw [unifConvDensity]; split_ifs <;> first | rfl | linarith

theorem unifConvDensity_of_le {hη hε w : ℝ} (hε0 : 0 ≤ hε) (hw : |w| ≤ hη - hε) :
    unifConvDensity hη hε w = 1 / (2 * hη) := by
  rw [unifConvDensity]; split_ifs <;> first | rfl | linarith

theorem unifConvDensity_eq_overlap {hη hε : ℝ} (hε0 : 0 < hε) (hεη : hε ≤ hη) (w : ℝ) :
    unifConvDensity hη hε w =
      max 0 (min hη (w + hε) - max (-hη) (w - hε)) / (4 * hη * hε) := by
  have hη0 : 0 < hη := lt_of_lt_of_le hε0 hεη
  by_cases hw_outer : hη + hε < |w|
  · rw [unifConvDensity_of_gt hw_outer]
    have hle : min hη (w + hε) - max (-hη) (w - hε) ≤ 0 := by
      rcases lt_or_gt_of_ne (fun h : w = 0 ↦ by simp [h] at hw_outer; linarith) with hw | hw
      · rw [abs_of_neg hw] at hw_outer
        linarith [min_le_right hη (w + hε), le_max_left (-hη) (w - hε)]
      · rw [abs_of_pos hw] at hw_outer
        linarith [min_le_left hη (w + hε), le_max_right (-hη) (w - hε)]
    rw [max_eq_left hle, zero_div]
  · push Not at hw_outer
    by_cases hw_mid : hη - hε < |w|
    · rw [unifConvDensity_of_mem_Ioc hw_mid hw_outer]; congr 1
      rcases le_or_gt 0 w with hw0 | hw0
      · rw [abs_of_nonneg hw0] at hw_mid hw_outer ⊢
        have hmin : min hη (w + hε) = hη := min_eq_left (by linarith)
        have hmax : max (-hη) (w - hε) = w - hε := max_eq_right (by linarith)
        rw [hmin, hmax, max_eq_right (by linarith)]; ring
      · rw [abs_of_neg hw0] at hw_mid hw_outer ⊢
        have hmin : min hη (w + hε) = w + hε := min_eq_right (by linarith)
        have hmax : max (-hη) (w - hε) = -hη := max_eq_left (by linarith)
        rw [hmin, hmax, max_eq_right (by linarith)]; ring
    · push Not at hw_mid
      have hwb := abs_le.mp hw_mid
      have hmin : min hη (w + hε) = w + hε := min_eq_right (by linarith)
      have hmax : max (-hη) (w - hε) = w - hε := max_eq_right (by linarith)
      have hdiff : w + hε - (w - hε) = 2 * hε := by ring
      rw [unifConvDensity_of_le hε0.le hw_mid, hmin, hmax, hdiff, max_eq_right (by positivity)]
      field_simp; ring

theorem continuous_unifConvDensity {hη hε : ℝ} (hε0 : 0 < hε) (hεη : hε ≤ hη) :
    Continuous (unifConvDensity hη hε) := by
  rw [funext (unifConvDensity_eq_overlap hε0 hεη)]
  exact (continuous_const.max ((continuous_const.min (continuous_id.add continuous_const)).sub
    (continuous_const.max (continuous_id.sub continuous_const)))).div_const _

theorem unifConvDensity_nonneg {hη hε : ℝ} (hε0 : 0 < hε) (hεη : hε ≤ hη) (w : ℝ) :
    0 ≤ unifConvDensity hη hε w := by
  have hη0 : 0 < hη := lt_of_lt_of_le hε0 hεη
  rw [unifConvDensity_eq_overlap hε0 hεη w]
  exact div_nonneg (le_max_left _ _) (by positivity)

private lemma indicator_unif_prod_eq {hη hε : ℝ} (hε0 : 0 < hε) (hεη : hε ≤ hη) (w e : ℝ) :
    ((Set.Icc (-hη) hη).indicator (fun _ ↦ ENNReal.ofReal (1 / (2 * hη))) e) *
        ((Set.Icc (-hε) hε).indicator (fun _ ↦ ENNReal.ofReal (1 / (2 * hε))) (w - e)) =
      (Set.Icc (max (-hη) (w - hε)) (min hη (w + hε))).indicator
        (fun _ ↦ ENNReal.ofReal (1 / (4 * hη * hε))) e := by
  have hη0 : 0 < hη := lt_of_lt_of_le hε0 hεη
  have hmem : (e ∈ Set.Icc (-hη) hη ∧ w - e ∈ Set.Icc (-hε) hε) ↔
      e ∈ Set.Icc (max (-hη) (w - hε)) (min hη (w + hε)) := by
    simp only [Set.mem_Icc, max_le_iff, le_min_iff]
    exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ⟨⟨a, by linarith⟩, ⟨b, by linarith⟩⟩,
      fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ⟨⟨a, c⟩, ⟨by linarith, by linarith⟩⟩⟩
  by_cases hI : e ∈ Set.Icc (max (-hη) (w - hε)) (min hη (w + hε))
  · obtain ⟨h1, h2⟩ := hmem.mpr hI
    rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem hI,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring
  · rw [indicator_of_notMem hI]
    by_cases h1 : e ∈ Set.Icc (-hη) hη
    · rw [indicator_of_notMem (fun h2 ↦ hI (hmem.mp ⟨h1, h2⟩)), mul_zero]
    · rw [indicator_of_notMem h1, zero_mul]

/-- Exact convolution law theorem: for $0 < h_\varepsilon \le h_\eta$, the pushforward of
$\mathrm{Unif}[-h_\eta, h_\eta] \otimes \mathrm{Unif}[-h_\varepsilon, h_\varepsilon]$ under
$(e, v) \mapsto e + v$ has Lebesgue density `unifConvDensity hη hε`. -/
theorem map_add_unifSymmMeasure {hη hε : ℝ} (hε0 : 0 < hε) (hεη : hε ≤ hη) :
    ((unifSymmMeasure hη).prod (unifSymmMeasure hε)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (unifConvDensity hη hε w)) := by
  have hη0 : 0 < hη := lt_of_lt_of_le hε0 hεη
  have _ : IsProbabilityMeasure (unifSymmMeasure hη) := isProbabilityMeasure_unifSymmMeasure hη0
  have _ : IsProbabilityMeasure (unifSymmMeasure hε) := isProbabilityMeasure_unifSymmMeasure hε0
  let f₁ : ℝ → ℝ≥0∞ := (Set.Icc (-hη) hη).indicator fun _ ↦ ENNReal.ofReal (1 / (2 * hη))
  let f₂ : ℝ → ℝ≥0∞ := (Set.Icc (-hε) hε).indicator fun _ ↦ ENNReal.ofReal (1 / (2 * hε))
  have hf₁ : Measurable f₁ := measurable_const.indicator measurableSet_Icc
  have hf₂ : Measurable f₂ := measurable_const.indicator measurableSet_Icc
  have hadd : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  ext S hS
  rw [Measure.map_apply hadd hS, withDensity_apply _ hS, ← lintegral_indicator_one (hadd hS)]
  have hind : ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' S).indicator (1 : ℝ × ℝ → ℝ≥0∞) =
      fun p : ℝ × ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2) := rfl
  rw [hind, lintegral_prod (fun p : ℝ × ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2))
    (measurable_const.indicator (hadd hS)).aemeasurable]
  have hinner : ∀ e : ℝ,
      ∫⁻ v, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (e + v) ∂unifSymmMeasure hε =
        ∫⁻ w, f₂ (w - e) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) w ∂volume := fun e ↦ by
    have hme : Measurable fun v : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (e + v) :=
      (measurable_const.indicator hS).comp (measurable_const.add measurable_id)
    rw [unifSymmMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hf₂ hme]
    have hg : Measurable fun w : ℝ ↦ f₂ (w - e) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) w :=
      (hf₂.comp (measurable_id.sub measurable_const)).mul (measurable_const.indicator hS)
    simpa only [Pi.mul_apply, add_sub_cancel_left] using
      (measurePreserving_add_left volume e).lintegral_comp hg
  simp_rw [hinner]
  have hOuterMeas : Measurable fun e : ℝ ↦
      ∫⁻ w, f₂ (w - e) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) w ∂volume :=
    ((hf₂.comp (measurable_snd.sub measurable_fst)).mul
      ((measurable_const.indicator hS).comp measurable_snd)).lintegral_prod_right'
  rw [unifSymmMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hf₁ hOuterMeas]
  have hpull : ∀ e : ℝ,
      (f₁ * fun e ↦ ∫⁻ w, f₂ (w - e) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) w ∂volume) e =
        ∫⁻ w, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) w * (f₁ e * f₂ (w - e)) ∂volume := fun e ↦ by
    dsimp only [Pi.mul_apply]
    have hmw : Measurable fun w : ℝ ↦ f₂ (w - e) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) w :=
      (hf₂.comp (measurable_id.sub measurable_const)).mul (measurable_const.indicator hS)
    rw [← lintegral_const_mul (f₁ e) hmw]; congr 1 with w; ring
  simp_rw [hpull]
  have hJoint : Measurable fun p : ℝ × ℝ ↦
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * (f₁ p.1 * f₂ (p.2 - p.1)) :=
    ((measurable_const.indicator hS).comp measurable_snd).mul
      ((hf₁.comp measurable_fst).mul (hf₂.comp (measurable_snd.sub measurable_fst)))
  rw [lintegral_lintegral_swap hJoint.aemeasurable]
  have hEval : ∀ w : ℝ,
      ∫⁻ e, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) w * (f₁ e * f₂ (w - e)) ∂volume =
        S.indicator (fun w ↦ ENNReal.ofReal (unifConvDensity hη hε w)) w := fun w ↦ by
    have hme : Measurable fun e : ℝ ↦ f₁ e * f₂ (w - e) :=
      hf₁.mul (hf₂.comp (measurable_const.sub measurable_id))
    rw [lintegral_const_mul _ hme]
    simp_rw [f₁, f₂, indicator_unif_prod_eq hε0 hεη w]
    rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Icc]
    have hlen : ENNReal.ofReal (1 / (4 * hη * hε)) *
        ENNReal.ofReal (min hη (w + hε) - max (-hη) (w - hε)) =
        ENNReal.ofReal (unifConvDensity hη hε w) := by
      rw [unifConvDensity_eq_overlap hε0 hεη w]
      by_cases hpos : 0 ≤ min hη (w + hε) - max (-hη) (w - hε)
      · rw [max_eq_right hpos, ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
      · push Not at hpos
        rw [max_eq_left hpos.le, ENNReal.ofReal_of_nonpos hpos.le, mul_zero, zero_div,
          ENNReal.ofReal_zero]
    rw [hlen]; by_cases hwS : w ∈ S <;> simp [hwS]
  simp_rw [hEval]; rw [lintegral_indicator hS]

private lemma lintegral_unifConvDensity_eq_one {hη hε : ℝ} (hε0 : 0 < hε) (hεη : hε ≤ hη) :
    ∫⁻ w, ENNReal.ofReal (unifConvDensity hη hε w) ∂volume = 1 := by
  have _ : IsProbabilityMeasure (unifSymmMeasure hη) :=
    isProbabilityMeasure_unifSymmMeasure (lt_of_lt_of_le hε0 hεη)
  have _ : IsProbabilityMeasure (unifSymmMeasure hε) := isProbabilityMeasure_unifSymmMeasure hε0
  have hadd : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  have huniv := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) (map_add_unifSymmMeasure hε0 hεη)
  rw [Measure.map_apply hadd MeasurableSet.univ, Set.preimage_univ, measure_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  exact huniv.symm

theorem integrable_unifConvDensity {hη hε : ℝ} (hε0 : 0 < hε) (hεη : hε ≤ hη) :
    Integrable (unifConvDensity hη hε) volume := by
  refine ⟨(continuous_unifConvDensity hε0 hεη).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (unifConvDensity_nonneg hε0 hεη)),
    lintegral_unifConvDensity_eq_one hε0 hεη]
  exact ENNReal.one_lt_top

theorem integral_unifConvDensity_eq_one {hη hε : ℝ} (hε0 : 0 < hε) (hεη : hε ≤ hη) :
    ∫ w, unifConvDensity hη hε w = 1 := by
  have huniv := lintegral_unifConvDensity_eq_one hε0 hεη
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_unifConvDensity hε0 hεη)
    (Filter.Eventually.of_forall (unifConvDensity_nonneg hε0 hεη))] at huniv
  have hnn : 0 ≤ ∫ w, unifConvDensity hη hε w :=
    integral_nonneg (unifConvDensity_nonneg hε0 hεη)
  simpa [ENNReal.toReal_ofReal hnn] using congrArg ENNReal.toReal huniv

/-- Trapezoidal density $f_W$ of the combined perturbation $W_t = \eta_t + \varepsilon_t$ on
$[-0.06, 0.06]$. -/
noncomputable def refNoiseDensity (w : ℝ) : ℝ := unifConvDensity refHη refHε w

theorem refNoiseDensity_eq_piecewise (w : ℝ) :
    refNoiseDensity w =
      if 6 / 100 < |w| then 0
      else if 2 / 100 < |w| then (6 / 100 - |w|) / (32 / 10000)
      else 25 / 2 := by
  simp only [refNoiseDensity, unifConvDensity, refHη, refHε]; norm_num

@[fun_prop]
theorem continuous_refNoiseDensity : Continuous refNoiseDensity :=
  continuous_unifConvDensity (by norm_num [refHε]) (by norm_num [refHη, refHε])

theorem refNoiseDensity_nonneg (w : ℝ) : 0 ≤ refNoiseDensity w :=
  unifConvDensity_nonneg (by norm_num [refHε]) (by norm_num [refHη, refHε]) w

theorem refNoiseDensity_le (w : ℝ) : refNoiseDensity w ≤ 25 / 2 := by
  rw [refNoiseDensity_eq_piecewise]; split_ifs <;> linarith

theorem refNoiseDensity_eq_zero_of_gt {w : ℝ} (hw : 6 / 100 < |w|) : refNoiseDensity w = 0 := by
  rw [refNoiseDensity_eq_piecewise]; split_ifs; rfl

theorem integrable_refNoiseDensity : Integrable refNoiseDensity volume :=
  integrable_unifConvDensity (by norm_num [refHε]) (by norm_num [refHη, refHε])

theorem integral_refNoiseDensity_eq_one : ∫ w, refNoiseDensity w = 1 :=
  integral_unifConvDensity_eq_one (by norm_num [refHε]) (by norm_num [refHη, refHε])

theorem map_add_refNoiseEta_refNoiseEps :
    (refNoiseEta.prod refNoiseEps).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (refNoiseDensity w)) :=
  map_add_unifSymmMeasure (by norm_num [refHε]) (by norm_num [refHη, refHε])

/-! ### Noise cumulative distribution, boundary atoms, and transition kernel decomposition -/

/-- Cumulative distribution function $F_W(z) = \int_{(-\infty, z]} f_W(w) \, dw$. -/
noncomputable def refNoiseCDF (z : ℝ) : ℝ := ∫ w in Set.Iic z, refNoiseDensity w

theorem refNoiseCDF_eq_intervalIntegral (z : ℝ) :
    refNoiseCDF z = ∫ w in (-1 : ℝ)..z, refNoiseDensity w := by
  have hzero : ∀ w ≤ (-1 : ℝ), refNoiseDensity w = 0 := fun w hw ↦
    refNoiseDensity_eq_zero_of_gt (by rw [abs_of_neg (by linarith)]; linarith)
  have hIic : ∫ w in Set.Iic (-1 : ℝ), refNoiseDensity w = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ hzero w hw
  rcases le_or_gt (-1 : ℝ) z with hz | hz
  · have hdisj : Disjoint (Set.Iic (-1 : ℝ)) (Set.Ioc (-1 : ℝ) z) :=
      Set.disjoint_left.mpr fun _ hw1 hw2 ↦ not_lt_of_ge hw1 hw2.1
    rw [refNoiseCDF, intervalIntegral.integral_of_le hz, ← Iic_union_Ioc_eq_Iic hz,
      setIntegral_union hdisj measurableSet_Ioc integrable_refNoiseDensity.integrableOn
        integrable_refNoiseDensity.integrableOn, hIic, zero_add]
  · rw [refNoiseCDF, setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ hzero w (le_trans hw hz.le),
      intervalIntegral.integral_of_ge hz.le, setIntegral_eq_zero_of_forall_eq_zero
        (fun w (hw : w ∈ Set.Ioc z (-1 : ℝ)) ↦ hzero w hw.2), neg_zero]

@[fun_prop]
theorem continuous_refNoiseCDF : Continuous refNoiseCDF := by
  rw [funext refNoiseCDF_eq_intervalIntegral]
  exact intervalIntegral.continuous_primitive
    (fun a b ↦ continuous_refNoiseDensity.intervalIntegrable a b) (-1)

theorem refNoiseCDF_nonneg (z : ℝ) : 0 ≤ refNoiseCDF z :=
  setIntegral_nonneg measurableSet_Iic fun w _ ↦ refNoiseDensity_nonneg w

theorem one_sub_refNoiseCDF_eq_setIntegral_Ici (z : ℝ) :
    1 - refNoiseCDF z = ∫ w in Set.Ici z, refNoiseDensity w := by
  have hsum := integral_add_compl (s := Set.Iic z) measurableSet_Iic integrable_refNoiseDensity
  rw [integral_refNoiseDensity_eq_one, compl_Iic, setIntegral_congr_set Ioi_ae_eq_Ici] at hsum
  dsimp [refNoiseCDF]; linarith

theorem refNoiseCDF_le_one (z : ℝ) : refNoiseCDF z ≤ 1 := by
  have hnn : 0 ≤ ∫ w in Set.Ici z, refNoiseDensity w :=
    setIntegral_nonneg measurableSet_Ici fun w _ ↦ refNoiseDensity_nonneg w
  linarith [one_sub_refNoiseCDF_eq_setIntegral_Ici z]

/-- Lower boundary atom probability $q_0(x, u) = F_W(-m(x, u))$ at $y = 0$. -/
noncomputable def refLowerAtom (x : RefState) (u : RefAction) : ℝ := refNoiseCDF (-refMean x u)

/-- Upper boundary atom probability $q_1(x, u) = 1 - F_W(1 - m(x, u))$ at $y = 1$. -/
noncomputable def refUpperAtom (x : RefState) (u : RefAction) : ℝ :=
  1 - refNoiseCDF (1 - refMean x u)

/-- Interior transition density $q(y \mid x, u) = f_W(y - m(x, u))$ on $(0, 1)$. -/
noncomputable def refInteriorDensity (y : RefState) (x : RefState) (u : RefAction) : ℝ :=
  refNoiseDensity ((y : ℝ) - refMean x u)

@[fun_prop]
theorem continuous_refLowerAtom :
    Continuous fun xu : RefState × RefAction ↦ refLowerAtom xu.1 xu.2 :=
  continuous_refNoiseCDF.comp continuous_refMean.neg

@[fun_prop]
theorem continuous_refUpperAtom :
    Continuous fun xu : RefState × RefAction ↦ refUpperAtom xu.1 xu.2 :=
  continuous_const.sub (continuous_refNoiseCDF.comp (continuous_const.sub continuous_refMean))

@[fun_prop]
theorem continuous_refInteriorDensity :
    Continuous fun yxu : RefState × RefState × RefAction ↦
      refInteriorDensity yxu.1 yxu.2.1 yxu.2.2 :=
  continuous_refNoiseDensity.comp
    (continuous_fst.subtype_val.sub (continuous_refMean.comp continuous_snd))

theorem refLowerAtom_nonneg (x : RefState) (u : RefAction) : 0 ≤ refLowerAtom x u :=
  refNoiseCDF_nonneg _

theorem refUpperAtom_nonneg (x : RefState) (u : RefAction) : 0 ≤ refUpperAtom x u :=
  sub_nonneg.mpr (refNoiseCDF_le_one _)

theorem refInteriorDensity_nonneg (y : RefState) (x : RefState) (u : RefAction) :
    0 ≤ refInteriorDensity y x u := refNoiseDensity_nonneg _

private noncomputable def mixedRefMeasure (a₀ a₁ : ℝ) (g : RefState → ℝ) : Measure RefState :=
  ENNReal.ofReal a₀ • Measure.dirac refZero +
    (refLeb.restrict {y : RefState | (0 : ℝ) < y.1 ∧ y.1 < 1}).withDensity
      (fun y ↦ ENNReal.ofReal (g y)) +
    ENNReal.ofReal a₁ • Measure.dirac refOne

private lemma withDensity_openInterior_singleton (g : RefState → ℝ) (x : RefState) :
    ((refLeb.restrict {y : RefState | (0 : ℝ) < y.1 ∧ y.1 < 1}).withDensity
      (fun y ↦ ENNReal.ofReal (g y))) {x} = 0 := by
  rw [withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_restrict (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _
    (measure_mono_null Set.inter_subset_left (refLeb_singleton_eq_zero x))

private lemma mixedRefMeasure_singleton_zero (a₀ a₁ : ℝ) (g : RefState → ℝ) :
    mixedRefMeasure a₀ a₁ g {refZero} = ENNReal.ofReal a₀ := by
  rw [mixedRefMeasure, add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    withDensity_openInterior_singleton, Measure.dirac_apply' _ (measurableSet_singleton refZero),
    Measure.dirac_apply' _ (measurableSet_singleton refZero),
    Set.indicator_of_mem (Set.mem_singleton refZero),
    Set.indicator_of_notMem (Ne.symm refZero_ne_refOne)]
  simp

private lemma mixedRefMeasure_singleton_one (a₀ a₁ : ℝ) (g : RefState → ℝ) :
    mixedRefMeasure a₀ a₁ g {refOne} = ENNReal.ofReal a₁ := by
  rw [mixedRefMeasure, add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    withDensity_openInterior_singleton, Measure.dirac_apply' _ (measurableSet_singleton refOne),
    Measure.dirac_apply' _ (measurableSet_singleton refOne),
    Set.indicator_of_notMem refZero_ne_refOne, Set.indicator_of_mem (Set.mem_singleton refOne)]
  simp

private lemma mixedRefMeasure_apply_of_subset (a₀ a₁ : ℝ) (g : RefState → ℝ) {S : Set RefState}
    (hS : MeasurableSet S) (hsub : S ⊆ {y : RefState | (0 : ℝ) < y.1 ∧ y.1 < 1}) :
    mixedRefMeasure a₀ a₁ g S = ∫⁻ y in S, ENNReal.ofReal (g y) ∂refLeb := by
  have h0 : refZero ∉ S := fun h ↦ (lt_irrefl (0 : ℝ)) (hsub h).1
  have h1 : refOne ∉ S := fun h ↦ (lt_irrefl (1 : ℝ)) (hsub h).2
  rw [mixedRefMeasure, add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS, Set.indicator_of_notMem h0,
    Set.indicator_of_notMem h1, mul_zero, mul_zero, zero_add, add_zero, withDensity_apply _ hS,
    Measure.restrict_restrict hS, Set.inter_eq_self_of_subset_left hsub]

/-- Exact controlled state-transition kernel decomposition for the saturated reference model:
$Q(dy \mid x, u) = q_0(x, u) \delta_0(dy) + q(y \mid x, u) \mathbf{1}_{(0, 1)}(y) \, dy +
q_1(x, u) \delta_1(dy)$. -/
theorem stateKernel_refG_eq (x : RefState) (u : RefAction) :
    stateKernel refG measurable_refG refNoiseEta refNoiseEps (x, u) =
      ENNReal.ofReal (refLowerAtom x u) • Measure.dirac refZero +
        (refLeb.restrict {y : RefState | (0 : ℝ) < y.1 ∧ y.1 < 1}).withDensity
          (fun y ↦ ENNReal.ofReal (refInteriorDensity y x u)) +
        ENNReal.ofReal (refUpperAtom x u) • Measure.dirac refOne := by
  let m := refMean x u
  let νW : Measure ℝ := volume.withDensity fun w ↦ ENNReal.ofReal (refNoiseDensity w)
  have hadd : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  have hsat : Measurable fun w : ℝ ↦ refSat (m + w) :=
    measurable_refSat.comp (measurable_const.add measurable_id)
  have hmap : stateKernel refG measurable_refG refNoiseEta refNoiseEps (x, u) =
      νW.map (fun w ↦ refSat (m + w)) := by
    rw [stateKernel_apply_eq_map]
    have hcomp : (fun ev : ℝ × ℝ ↦ refG (x, u, ev.1, ev.2)) =
        (fun w ↦ refSat (m + w)) ∘ (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
      ext ev; simp [refG, m, add_assoc]
    rw [hcomp, ← Measure.map_map hsat hadd, map_add_refNoiseEta_refNoiseEps]
  rw [hmap]
  ext S hS
  rw [Measure.map_apply hsat hS]
  let E : Set ℝ := (fun w ↦ refSat (m + w)) ⁻¹' S
  have hE : MeasurableSet E := hsat hS
  let A₀ : Set ℝ := Set.Iic (-m)
  let A₁ : Set ℝ := Set.Ioo (-m) (1 - m)
  let A₂ : Set ℝ := Set.Ici (1 - m)
  have hpart : E = (E ∩ A₀) ∪ (E ∩ A₁) ∪ (E ∩ A₂) := by
    ext w
    simp only [Set.mem_union, Set.mem_inter_iff, A₀, A₁, A₂, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun hw ↦ (le_or_gt w (-m)).elim (fun h0 ↦ Or.inl (Or.inl ⟨hw, h0⟩))
      (fun h0 ↦ (lt_or_ge w (1 - m)).elim (fun h1 ↦ Or.inl (Or.inr ⟨hw, h0, h1⟩))
        (fun h1 ↦ Or.inr ⟨hw, h1⟩)),
      by rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw⟩
  have hdisj01 : Disjoint (E ∩ A₀) (E ∩ A₁) :=
    Disjoint.mono inter_subset_right inter_subset_right
      (Set.disjoint_left.mpr fun _ hw0 hw1 ↦ not_lt_of_ge hw0 hw1.1)
  have hdisj012 : Disjoint ((E ∩ A₀) ∪ (E ∩ A₁)) (E ∩ A₂) := by
    rw [disjoint_union_left]
    exact ⟨Disjoint.mono inter_subset_right inter_subset_right
        (Set.disjoint_left.mpr fun _ hw0 hw2 ↦ by
          simp only [A₀, A₂, Set.mem_Iic, Set.mem_Ici] at hw0 hw2; linarith),
      Disjoint.mono inter_subset_right inter_subset_right
        (Set.disjoint_left.mpr fun _ hw1 hw2 ↦ not_le_of_gt hw1.2 hw2)⟩
  have hsplit : νW E = νW (E ∩ A₀) + νW (E ∩ A₁) + νW (E ∩ A₂) := by
    conv_lhs => rw [hpart]
    rw [measure_union hdisj012 (hE.inter measurableSet_Ici),
      measure_union hdisj01 (hE.inter measurableSet_Ioo)]
  have hlow : νW (E ∩ A₀) = (ENNReal.ofReal (refLowerAtom x u) • Measure.dirac refZero) S := by
    by_cases h0S : refZero ∈ S
    · have hEA₀ : E ∩ A₀ = A₀ := Set.ext fun w ↦ ⟨fun h ↦ h.2, fun hw ↦ by
        change w ≤ -m at hw
        have hsat0 : refSat (m + w) = refZero := refSat_eq_refZero_iff.mpr (by linarith)
        exact ⟨show refSat (m + w) ∈ S by rwa [hsat0], hw⟩⟩
      rw [hEA₀, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, Set.indicator_of_mem h0S,
        Pi.one_apply, mul_one, withDensity_apply _ measurableSet_Iic,
        ← ofReal_integral_eq_lintegral_ofReal integrable_refNoiseDensity.integrableOn
          (Filter.Eventually.of_forall refNoiseDensity_nonneg)]
      rfl
    · have hEA₀ : E ∩ A₀ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw, hle⟩ ↦ by
        change w ≤ -m at hle
        have hsat0 : refSat (m + w) = refZero := refSat_eq_refZero_iff.mpr (by linarith)
        exact h0S (hsat0 ▸ hw)
      rw [hEA₀, measure_empty, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS,
        Set.indicator_of_notMem h0S, mul_zero]
  have hhigh : νW (E ∩ A₂) = (ENNReal.ofReal (refUpperAtom x u) • Measure.dirac refOne) S := by
    by_cases h1S : refOne ∈ S
    · have hEA₂ : E ∩ A₂ = A₂ := Set.ext fun w ↦ ⟨fun h ↦ h.2, fun hw ↦ by
        change 1 - m ≤ w at hw
        have hsat1 : refSat (m + w) = refOne := refSat_eq_refOne_iff.mpr (by linarith)
        exact ⟨show refSat (m + w) ∈ S by rwa [hsat1], hw⟩⟩
      rw [hEA₂, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, Set.indicator_of_mem h1S,
        Pi.one_apply, mul_one, withDensity_apply _ measurableSet_Ici,
        ← ofReal_integral_eq_lintegral_ofReal integrable_refNoiseDensity.integrableOn
          (Filter.Eventually.of_forall refNoiseDensity_nonneg),
        ← one_sub_refNoiseCDF_eq_setIntegral_Ici]
      rfl
    · have hEA₂ : E ∩ A₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw, hge⟩ ↦ by
        change 1 - m ≤ w at hge
        have hsat1 : refSat (m + w) = refOne := refSat_eq_refOne_iff.mpr (by linarith)
        exact h1S (hsat1 ▸ hw)
      rw [hEA₂, measure_empty, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS,
        Set.indicator_of_notMem h1S, mul_zero]
  have hmid : νW (E ∩ A₁) =
      ((refLeb.restrict {y : RefState | (0 : ℝ) < y.1 ∧ y.1 < 1}).withDensity
        (fun y ↦ ENNReal.ofReal (refInteriorDensity y x u))) S := by
    let U : Set RefState := {y : RefState | (0 : ℝ) < y.1 ∧ y.1 < 1}
    have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
    rw [withDensity_apply _ hS, Measure.restrict_restrict hS, ← lintegral_indicator (hS.inter hU)]
    let T : Set ℝ := Subtype.val '' (S ∩ U)
    have hT : MeasurableSet T :=
      measurableEmbedding_refState_val.measurableSet_image.mpr (hS.inter hU)
    let g : ℝ → ℝ≥0∞ := T.indicator fun z ↦ ENNReal.ofReal (refNoiseDensity (z - m))
    have hg : Measurable g :=
      (continuous_refNoiseDensity.measurable.comp
        (measurable_id.sub measurable_const)).ennreal_ofReal.indicator hT
    have hpull : (fun y : RefState ↦
        (S ∩ U).indicator (fun y ↦ ENNReal.ofReal (refInteriorDensity y x u)) y) =
        fun y : RefState ↦ g (y : ℝ) := funext fun y ↦ by
      by_cases hy : y ∈ S ∩ U
      · have hyT : (y : ℝ) ∈ T := ⟨y, hy, rfl⟩
        dsimp only [g, refInteriorDensity, m]
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hyT]
      · have hyT : (y : ℝ) ∉ T := fun ⟨y', hy', hv⟩ ↦ hy (Subtype.ext hv ▸ hy')
        simp [g, hy, hyT]
    have hT_sub : T ⊆ Set.Icc (0 : ℝ) 1 := fun _ ⟨y, _, h⟩ ↦ h ▸ y.2
    rw [hpull, ← lintegral_map hg measurable_subtype_coe, map_val_refLeb,
      lintegral_indicator hT, Measure.restrict_restrict hT,
      Set.inter_eq_self_of_subset_left hT_sub, ← lintegral_indicator hT,
      ← (measurePreserving_add_left volume m).lintegral_comp hg]
    have hshift : (fun w : ℝ ↦ g (m + w)) =
        (E ∩ A₁).indicator fun w ↦ ENNReal.ofReal (refNoiseDensity w) := funext fun w ↦ by
      have hiff : m + w ∈ T ↔ w ∈ E ∩ A₁ := ⟨fun ⟨y, ⟨hyS, hy0, hy1⟩, hy_eq⟩ ↦ by
          have hwE : w ∈ E := by
            change refSat (m + w) ∈ S; rw [← hy_eq, refSat_coe]; exact hyS
          exact ⟨hwE, by linarith, by linarith⟩,
        fun ⟨hwE, hw0, hw1⟩ ↦ by
          have hc := coe_refSat_of_mem_Ioo (z := m + w) (by linarith) (by linarith)
          exact ⟨refSat (m + w), ⟨hwE, by rw [hc]; linarith, by rw [hc]; linarith⟩, hc⟩⟩
      by_cases hw : w ∈ E ∩ A₁
      · rw [Set.indicator_of_mem hw]
        simpa [g, add_sub_cancel_left] using Set.indicator_of_mem (hiff.mpr hw)
          (fun z ↦ ENNReal.ofReal (refNoiseDensity (z - m)))
      · rw [Set.indicator_of_notMem hw]
        exact Set.indicator_of_notMem (mt hiff.mp hw) _
    rw [hshift, lintegral_indicator (hE.inter measurableSet_Ioo),
      withDensity_apply _ (hE.inter measurableSet_Ioo)]
  simp only [add_apply]
  rw [hsplit, hlow, hmid, hhigh]

theorem stateKernel_refG_singleton_zero (x : RefState) (u : RefAction) :
    stateKernel refG measurable_refG refNoiseEta refNoiseEps (x, u) {refZero} =
      ENNReal.ofReal (refLowerAtom x u) := by
  rw [stateKernel_refG_eq]; exact mixedRefMeasure_singleton_zero _ _ _

theorem stateKernel_refG_singleton_one (x : RefState) (u : RefAction) :
    stateKernel refG measurable_refG refNoiseEta refNoiseEps (x, u) {refOne} =
      ENNReal.ofReal (refUpperAtom x u) := by
  rw [stateKernel_refG_eq]; exact mixedRefMeasure_singleton_one _ _ _

/-! ### Four-class observable partition with atomic boundaries and dominating measures -/

/-- Interior observation threshold $\underline{x} = 0.35$. -/
noncomputable def refThreshold : ℝ := 35 / 100

/-- Interior threshold point $\underline{x} = 0.35$ as an element of $\mathcal{X} = [0, 1]$. -/
noncomputable def refThresholdState : RefState := ⟨refThreshold, by norm_num [refThreshold]⟩

/-- The four elementary partition cells $\{0\}$, $(0, 0.35]$, $(0.35, 1)$, and $\{1\}$. -/
def refCell : Fin 4 → Set RefState
  | 0 => {refZero}
  | 1 => {x : RefState | (0 : ℝ) < x.1 ∧ x.1 ≤ refThreshold}
  | 2 => {x : RefState | refThreshold < x.1 ∧ x.1 < 1}
  | 3 => {refOne}

theorem measurableSet_refCell (i : Fin 4) : MeasurableSet (refCell i) := by
  fin_cases i
  · exact measurableSet_singleton refZero
  · exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)
  · exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  · exact measurableSet_singleton refOne

theorem pairwiseDisjoint_refCell : Pairwise fun i j : Fin 4 ↦ Disjoint (refCell i) (refCell j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [refCell, Set.mem_singleton_iff, Set.mem_ofPred, Subtype.ext_iff, coe_refZero,
      coe_refOne, refThreshold] at hx₁ hx₂
    linarith

theorem iUnion_refCell_eq_univ : (⋃ i : Fin 4, refCell i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases eq_or_lt_of_le x.2.1 with h0 | h0
  · exact ⟨0, Subtype.ext h0.symm⟩
  · rcases le_or_gt x.1 refThreshold with hth | hth
    · exact ⟨1, h0, hth⟩
    · exact (lt_or_eq_of_le x.2.2).elim (fun h1 ↦ ⟨2, hth, h1⟩) (fun h1 ↦ ⟨3, Subtype.ext h1⟩)

/-- Four-class observable partition of $\mathcal{X} = [0, 1]$ with atomic boundary classes
$O_1 = \{0\}$, $O_4 = \{1\}$ and interior classes $O_2 = (0, 0.35]$, $O_3 = (0.35, 1)$. -/
def refPartition : ObservablePartition RefState 4 4 where
  cell := refCell
  measurableSet_cell := measurableSet_refCell
  pairwiseDisjoint := pairwiseDisjoint_refCell
  iUnion_eq_univ := iUnion_refCell_eq_univ
  classIndices j := {j}
  classIndices_nonempty j := Finset.singleton_nonempty j
  pairwiseDisjoint_classIndices _ _ hij := Finset.disjoint_singleton.mpr hij

theorem refPartition_obsClass_castSucc (j : Fin 4) :
    refPartition.obsClass j.castSucc = refCell j := by simp [refPartition]

@[simp] theorem refPartition_obsClass_zero : refPartition.obsClass 0 = {refZero} :=
  refPartition_obsClass_castSucc 0

@[simp] theorem refPartition_obsClass_one :
    refPartition.obsClass 1 = {x : RefState | (0 : ℝ) < x.1 ∧ x.1 ≤ refThreshold} :=
  refPartition_obsClass_castSucc 1

@[simp] theorem refPartition_obsClass_two :
    refPartition.obsClass 2 = {x : RefState | refThreshold < x.1 ∧ x.1 < 1} :=
  refPartition_obsClass_castSucc 2

@[simp] theorem refPartition_obsClass_three : refPartition.obsClass 3 = {refOne} :=
  refPartition_obsClass_castSucc 3

theorem refPartition_obsClass_last : refPartition.obsClass (Fin.last 4) = ∅ := by
  rw [refPartition.residualClass_eq_empty_iff]
  simp_rw [refPartition_obsClass_castSucc]
  exact iUnion_refCell_eq_univ

theorem refPartition_obsClass_nonempty (j : Fin 4) :
    (refPartition.obsClass j.castSucc).Nonempty := by
  rw [refPartition_obsClass_castSucc]
  fin_cases j
  · exact ⟨refZero, rfl⟩
  · exact ⟨refThresholdState, show (0 : ℝ) < refThreshold ∧ refThreshold ≤ refThreshold by
      norm_num [refThreshold]⟩
  · exact ⟨⟨1 / 2, by norm_num⟩, show refThreshold < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < 1 by
      norm_num [refThreshold]⟩
  · exact ⟨refOne, rfl⟩

/-- Classwise dominating measures $\lambda_1 = \delta_0$, $\lambda_2 = \mathrm{Leb}|_{O_2}$,
$\lambda_3 = \mathrm{Leb}|_{O_3}$, $\lambda_4 = \delta_1$ on $\mathcal{X} = [0, 1]$. -/
noncomputable def refDomMeasure : Fin 4 → Measure RefState
  | 0 => Measure.dirac refZero
  | 1 => refLeb.restrict (refPartition.obsClass 1)
  | 2 => refLeb.restrict (refPartition.obsClass 2)
  | 3 => Measure.dirac refOne

@[simp] theorem refDomMeasure_zero : refDomMeasure 0 = Measure.dirac refZero := rfl
@[simp] theorem refDomMeasure_one : refDomMeasure 1 = refLeb.restrict (refPartition.obsClass 1) :=
  rfl
@[simp] theorem refDomMeasure_two : refDomMeasure 2 = refLeb.restrict (refPartition.obsClass 2) :=
  rfl
@[simp] theorem refDomMeasure_three : refDomMeasure 3 = Measure.dirac refOne := rfl

/-- Each reference dominating measure $\lambda_j$ is a finite measure on $[0, 1]$. -/
instance instIsFiniteMeasureRefDomMeasure (j : Fin 4) : IsFiniteMeasure (refDomMeasure j) := by
  fin_cases j <;> dsimp [refDomMeasure] <;> infer_instance

/-- Each reference dominating measure $\lambda_j$ is $\sigma$-finite on $[0, 1]$. -/
instance instSigmaFiniteRefDomMeasure (j : Fin 4) : SigmaFinite (refDomMeasure j) := inferInstance

/-! ### Explicit predictive measure, observation probabilities, and conditional filter -/

private lemma integrable_of_continuous_refState {f : RefState → ℝ} (hf : Continuous f)
    (ν : Measure RefState) [IsFiniteMeasure ν] : Integrable f ν := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))

/-- Predictive lower boundary mass $\beta_0(\mu, u) = \int_{[0, 1]} q_0(x, u) \, \mu(dx)$. -/
noncomputable def refBeta0 (μ : ProbabilityMeasure RefState) (u : RefAction) : ℝ :=
  ∫ x, refLowerAtom x u ∂(μ : Measure RefState)

/-- Predictive upper boundary mass $\beta_1(\mu, u) = \int_{[0, 1]} q_1(x, u) \, \mu(dx)$. -/
noncomputable def refBeta1 (μ : ProbabilityMeasure RefState) (u : RefAction) : ℝ :=
  ∫ x, refUpperAtom x u ∂(μ : Measure RefState)

/-- Predictive interior density $\widehat{z}^-(y; u) = \int_{[0, 1]} q(y \mid x, u) \, \mu(dx)$. -/
noncomputable def refPredInteriorDensity (μ : ProbabilityMeasure RefState) (u : RefAction)
    (y : RefState) : ℝ :=
  ∫ x, refInteriorDensity y x u ∂(μ : Measure RefState)

theorem refBeta0_nonneg (μ : ProbabilityMeasure RefState) (u : RefAction) : 0 ≤ refBeta0 μ u :=
  integral_nonneg fun x ↦ refLowerAtom_nonneg x u

theorem refBeta1_nonneg (μ : ProbabilityMeasure RefState) (u : RefAction) : 0 ≤ refBeta1 μ u :=
  integral_nonneg fun x ↦ refUpperAtom_nonneg x u

theorem refPredInteriorDensity_nonneg (μ : ProbabilityMeasure RefState) (u : RefAction)
    (y : RefState) : 0 ≤ refPredInteriorDensity μ u y :=
  integral_nonneg fun x ↦ refInteriorDensity_nonneg y x u

@[fun_prop]
theorem continuous_refPredInteriorDensity (μ : ProbabilityMeasure RefState) (u : RefAction) :
    Continuous (refPredInteriorDensity μ u) :=
  continuous_of_dominated
    (fun _ ↦ (continuous_refInteriorDensity.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
    (bound := fun _ ↦ (25 : ℝ) / 2)
    (fun y ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (refInteriorDensity_nonneg y x u)]; exact refNoiseDensity_le _)
    (integrable_const _) (Filter.Eventually.of_forall fun _ ↦
      continuous_refInteriorDensity.comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const)))

/-- Bundled one-step predictive probability measure $\pi^- = \mathcal{L}_u \mu$ on $[0, 1]$. -/
noncomputable def refPredictiveMeasure (μ : ProbabilityMeasure RefState) (u : RefAction) :
    ProbabilityMeasure RefState :=
  ⟨(stateKernel refG measurable_refG refNoiseEta refNoiseEps).comap
      (fun x ↦ (x, u)) measurable_prodMk_right ∘ₘ (μ : Measure RefState), inferInstance⟩

@[simp]
theorem coe_refPredictiveMeasure (μ : ProbabilityMeasure RefState) (u : RefAction) :
    (refPredictiveMeasure μ u : Measure RefState) =
      (stateKernel refG measurable_refG refNoiseEta refNoiseEps).comap
        (fun x ↦ (x, u)) measurable_prodMk_right ∘ₘ (μ : Measure RefState) := rfl

/-- Explicit decomposition of the one-step predictive measure into boundary atoms and an
absolutely continuous interior component. -/
theorem refPredictiveMeasure_eq (μ : ProbabilityMeasure RefState) (u : RefAction) :
    ((stateKernel refG measurable_refG refNoiseEta refNoiseEps).comap
        (fun x ↦ (x, u)) measurable_prodMk_right ∘ₘ (μ : Measure RefState)) =
      ENNReal.ofReal (refBeta0 μ u) • Measure.dirac refZero +
        (refLeb.restrict {y : RefState | (0 : ℝ) < y.1 ∧ y.1 < 1}).withDensity
          (fun y ↦ ENNReal.ofReal (refPredInteriorDensity μ u y)) +
        ENNReal.ofReal (refBeta1 μ u) • Measure.dirac refOne := by
  let κ := (stateKernel refG measurable_refG refNoiseEta refNoiseEps).comap
    (fun x ↦ (x, u)) measurable_prodMk_right
  let ν : Measure RefState := (μ : Measure RefState)
  let U : Set RefState := {y : RefState | (0 : ℝ) < y.1 ∧ y.1 < 1}
  ext S hS
  rw [Measure.bind_apply hS κ.aemeasurable]
  simp_rw [κ, Kernel.comap_apply, stateKernel_refG_eq, add_apply]
  let f₀ : RefState → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (refLowerAtom x u) • Measure.dirac refZero) S
  let fM : RefState → ℝ≥0∞ := fun x ↦
    ((refLeb.restrict U).withDensity (fun y ↦ ENNReal.ofReal (refInteriorDensity y x u))) S
  let f₁ : RefState → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (refUpperAtom x u) • Measure.dirac refOne) S
  have hm0 : Measurable f₀ := by
    simp only [f₀, smul_apply, smul_eq_mul]
    exact (continuous_refLowerAtom.comp
      (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal.mul measurable_const
  have hJoint : Measurable fun xy : RefState × RefState ↦
      ENNReal.ofReal (refInteriorDensity xy.2 xy.1 u) :=
    (continuous_refInteriorDensity.comp
      (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))).measurable.ennreal_ofReal
  have hmM : Measurable fM := by
    simp_rw [fM, withDensity_apply _ hS]; exact hJoint.lintegral_prod_right'
  have hm0M : Measurable fun x ↦ f₀ x + fM x := hm0.add hmM
  change ∫⁻ x, (f₀ x + fM x) + f₁ x ∂ν = _
  rw [lintegral_add_left hm0M, lintegral_add_left hm0]
  have hInt0 : ∫⁻ x, f₀ x ∂ν = (ENNReal.ofReal (refBeta0 μ u) • Measure.dirac refZero) S := by
    have hc : Continuous fun x : RefState ↦ refLowerAtom x u :=
      continuous_refLowerAtom.comp (continuous_id.prodMk continuous_const)
    simp only [f₀, smul_apply, smul_eq_mul]
    rw [lintegral_mul_const _ hc.measurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_refState hc ν)
        (Filter.Eventually.of_forall fun x ↦ refLowerAtom_nonneg x u)]
    rfl
  have hInt1 : ∫⁻ x, f₁ x ∂ν = (ENNReal.ofReal (refBeta1 μ u) • Measure.dirac refOne) S := by
    have hc : Continuous fun x : RefState ↦ refUpperAtom x u :=
      continuous_refUpperAtom.comp (continuous_id.prodMk continuous_const)
    simp only [f₁, smul_apply, smul_eq_mul]
    rw [lintegral_mul_const _ hc.measurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_refState hc ν)
        (Filter.Eventually.of_forall fun x ↦ refUpperAtom_nonneg x u)]
    rfl
  have hIntM : ∫⁻ x, fM x ∂ν =
      ((refLeb.restrict U).withDensity
        (fun y ↦ ENNReal.ofReal (refPredInteriorDensity μ u y))) S := by
    simp_rw [fM, withDensity_apply _ hS]
    rw [lintegral_lintegral_swap hJoint.aemeasurable]
    congr 1 with y
    have hc : Continuous fun x : RefState ↦ refInteriorDensity y x u :=
      continuous_refInteriorDensity.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_refState hc ν)
      (Filter.Eventually.of_forall fun x ↦ refInteriorDensity_nonneg y x u)]
    rfl
  rw [hInt0, hIntM, hInt1]

theorem refPredictiveMeasure_singleton_threshold (μ : ProbabilityMeasure RefState)
    (u : RefAction) :
    (refPredictiveMeasure μ u : Measure RefState) {refThresholdState} = 0 := by
  have hsub : ({refThresholdState} : Set RefState) ⊆ {y | (0 : ℝ) < y.1 ∧ y.1 < 1} := by
    rintro y rfl
    exact show (0 : ℝ) < refThreshold ∧ refThreshold < 1 by norm_num [refThreshold]
  rw [coe_refPredictiveMeasure, refPredictiveMeasure_eq]
  exact (mixedRefMeasure_apply_of_subset _ _ _ (measurableSet_singleton _) hsub).trans
    (setLIntegral_measure_zero _ _ (refLeb_singleton_eq_zero refThresholdState))

/-- Predictive probability $\vartheta_k(\mu, u) = \pi^-(O_k)$ of observing class $k \in \{1, 2, 3,
4\}$ at the next step. -/
noncomputable def refObsProb (μ : ProbabilityMeasure RefState) (u : RefAction) (k : Fin 4) : ℝ :=
  (refPredictiveMeasure μ u : Measure RefState).real (refPartition.obsClass k.castSucc)

theorem refObsProb_nonneg (μ : ProbabilityMeasure RefState) (u : RefAction) (k : Fin 4) :
    0 ≤ refObsProb μ u k := ENNReal.toReal_nonneg

theorem refPredictiveMeasure_obsClass_eq_ofReal (μ : ProbabilityMeasure RefState)
    (u : RefAction) (k : Fin 4) :
    (refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass k.castSucc) =
      ENNReal.ofReal (refObsProb μ u k) := by
  rw [refObsProb, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem refPredictiveMeasure_obsClass_ne_zero_iff (μ : ProbabilityMeasure RefState)
    (u : RefAction) (k : Fin 4) :
    (refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass k.castSucc) ≠ 0 ↔
      0 < refObsProb μ u k := by
  rw [refPredictiveMeasure_obsClass_eq_ofReal, ne_eq, ENNReal.ofReal_eq_zero, not_le]

private lemma setIntegral_refLeb_eq_setIntegral_volume {S : Set RefState} (hS : MeasurableSet S)
    {f : RefState → ℝ} (hf : Continuous f) :
    ∫ y in S, f y ∂refLeb = ∫ z in Subtype.val '' S, f (refSat z) ∂volume := by
  have hT : MeasurableSet (Subtype.val '' S) :=
    measurableEmbedding_refState_val.measurableSet_image.mpr hS
  have hT_sub : Subtype.val '' S ⊆ Set.Icc (0 : ℝ) 1 := fun _ ⟨y, _, h⟩ ↦ h ▸ y.2
  let h : ℝ → ℝ := (Subtype.val '' S).indicator fun z ↦ f (refSat z)
  have hh : AEStronglyMeasurable h (refLeb.map Subtype.val) :=
    ((hf.comp continuous_refSat).aestronglyMeasurable).indicator hT
  have hpull : (fun y : RefState ↦ S.indicator f y) = fun y : RefState ↦ h (y : ℝ) := by
    ext y
    by_cases hy : y ∈ S
    · have hyT : (y : ℝ) ∈ Subtype.val '' S := ⟨y, hy, rfl⟩
      simp [h, hy, hyT]
    · have hyT : (y : ℝ) ∉ Subtype.val '' S := fun ⟨y', hy', hv⟩ ↦ hy (Subtype.ext hv ▸ hy')
      simp [h, hy, hyT]
  rw [← integral_indicator hS, hpull, ← integral_map measurable_subtype_coe.aemeasurable hh,
    map_val_refLeb, integral_indicator hT, Measure.restrict_restrict hT,
    Set.inter_eq_self_of_subset_left hT_sub]

/-- Observation probability of $O_1 = \{0\}$: $\vartheta_1(\mu, u) = \beta_0(\mu, u)$. -/
theorem refObsProb_zero (μ : ProbabilityMeasure RefState) (u : RefAction) :
    refObsProb μ u 0 = refBeta0 μ u := by
  rw [refObsProb, Measure.real, refPartition_obsClass_castSucc, refCell,
    coe_refPredictiveMeasure, refPredictiveMeasure_eq]
  exact (congrArg ENNReal.toReal (mixedRefMeasure_singleton_zero _ _ _)).trans
    (ENNReal.toReal_ofReal (refBeta0_nonneg μ u))

private lemma obsClass_one_subset_openInterior :
    refPartition.obsClass 1 ⊆ {y : RefState | (0 : ℝ) < y.1 ∧ y.1 < 1} := fun y hy ↦ by
  rw [refPartition_obsClass_one] at hy
  exact ⟨hy.1, lt_of_le_of_lt hy.2 (by norm_num [refThreshold])⟩

private lemma obsClass_two_subset_openInterior :
    refPartition.obsClass 2 ⊆ {y : RefState | (0 : ℝ) < y.1 ∧ y.1 < 1} := fun y hy ↦ by
  rw [refPartition_obsClass_two] at hy
  exact ⟨lt_trans (by norm_num [refThreshold]) hy.1, hy.2⟩

/-- Observation probability of $O_2 = (0, \underline{x}]$:
$\vartheta_2(\mu, u) = \int_0^{\underline{x}} \widehat{z}^-(y; u) \, dy$. -/
theorem refObsProb_one (μ : ProbabilityMeasure RefState) (u : RefAction) :
    refObsProb μ u 1 =
      ∫ y in (0 : ℝ)..refThreshold, refPredInteriorDensity μ u (refSat y) := by
  have hO2 : MeasurableSet (refPartition.obsClass 1) := refPartition.measurableSet_obsClass 1
  have hmeas : (refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass 1) =
      ENNReal.ofReal (∫ y in refPartition.obsClass 1, refPredInteriorDensity μ u y ∂refLeb) := by
    rw [coe_refPredictiveMeasure, refPredictiveMeasure_eq]
    exact (mixedRefMeasure_apply_of_subset _ _ _ hO2 obsClass_one_subset_openInterior).trans
      (ofReal_integral_eq_lintegral_ofReal
        (integrable_of_continuous_refState
          (continuous_refPredInteriorDensity μ u) refLeb).integrableOn
        (Filter.Eventually.of_forall (refPredInteriorDensity_nonneg μ u))).symm
  have himg : Subtype.val '' refPartition.obsClass 1 = Set.Ioc (0 : ℝ) refThreshold := by
    ext z; rw [refPartition_obsClass_one]
    exact ⟨fun ⟨_, h, hv⟩ ↦ hv ▸ h,
      fun ⟨h0, h1⟩ ↦ ⟨⟨z, ⟨h0.le, h1.trans (by norm_num [refThreshold])⟩⟩, ⟨h0, h1⟩, rfl⟩⟩
  change ((refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass 1)).toReal = _
  rw [hmeas, ENNReal.toReal_ofReal
      (setIntegral_nonneg hO2 fun y _ ↦ refPredInteriorDensity_nonneg μ u y),
    setIntegral_refLeb_eq_setIntegral_volume hO2 (continuous_refPredInteriorDensity μ u),
    himg, intervalIntegral.integral_of_le (by norm_num [refThreshold])]

/-- Observation probability of $O_3 = (\underline{x}, 1)$:
$\vartheta_3(\mu, u) = \int_{\underline{x}}^1 \widehat{z}^-(y; u) \, dy$. -/
theorem refObsProb_two (μ : ProbabilityMeasure RefState) (u : RefAction) :
    refObsProb μ u 2 =
      ∫ y in refThreshold..(1 : ℝ), refPredInteriorDensity μ u (refSat y) := by
  have hO3 : MeasurableSet (refPartition.obsClass 2) := refPartition.measurableSet_obsClass 2
  have hmeas : (refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass 2) =
      ENNReal.ofReal (∫ y in refPartition.obsClass 2, refPredInteriorDensity μ u y ∂refLeb) := by
    rw [coe_refPredictiveMeasure, refPredictiveMeasure_eq]
    exact (mixedRefMeasure_apply_of_subset _ _ _ hO3 obsClass_two_subset_openInterior).trans
      (ofReal_integral_eq_lintegral_ofReal
        (integrable_of_continuous_refState
          (continuous_refPredInteriorDensity μ u) refLeb).integrableOn
        (Filter.Eventually.of_forall (refPredInteriorDensity_nonneg μ u))).symm
  have himg : Subtype.val '' refPartition.obsClass 2 = Set.Ioo refThreshold (1 : ℝ) := by
    ext z; rw [refPartition_obsClass_two]
    exact ⟨fun ⟨_, h, hv⟩ ↦ hv ▸ h,
      fun ⟨h0, h1⟩ ↦ ⟨⟨z, ⟨(by norm_num [refThreshold] : (0 : ℝ) ≤ refThreshold).trans h0.le,
        h1.le⟩⟩, ⟨h0, h1⟩, rfl⟩⟩
  change ((refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass 2)).toReal = _
  rw [hmeas, ENNReal.toReal_ofReal
      (setIntegral_nonneg hO3 fun y _ ↦ refPredInteriorDensity_nonneg μ u y),
    setIntegral_refLeb_eq_setIntegral_volume hO3 (continuous_refPredInteriorDensity μ u),
    himg, setIntegral_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le (by norm_num [refThreshold])]

/-- Observation probability of $O_4 = \{1\}$: $\vartheta_4(\mu, u) = \beta_1(\mu, u)$. -/
theorem refObsProb_three (μ : ProbabilityMeasure RefState) (u : RefAction) :
    refObsProb μ u 3 = refBeta1 μ u := by
  rw [refObsProb, Measure.real, refPartition_obsClass_castSucc, refCell,
    coe_refPredictiveMeasure, refPredictiveMeasure_eq]
  exact (congrArg ENNReal.toReal (mixedRefMeasure_singleton_one _ _ _)).trans
    (ENNReal.toReal_ofReal (refBeta1_nonneg μ u))

/-- The four reference observation probabilities sum to $1$. -/
theorem sum_refObsProb_eq_one (μ : ProbabilityMeasure RefState) (u : RefAction) :
    ∑ k : Fin 4, refObsProb μ u k = 1 := by
  let π_pred := (refPredictiveMeasure μ u : Measure RefState)
  have hsum : ∑ k : Fin 4, π_pred (refCell k) = 1 := by
    simpa [refPartition, Set.univ_inter] using
      refPartition.sum_measure_inter_cell π_pred MeasurableSet.univ
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum fun k _ ↦ measure_ne_top π_pred _, ENNReal.toReal_one] at hreal
  simpa only [refObsProb, Measure.real, refPartition_obsClass_castSucc] using hreal

private lemma eq_dirac_of_measure_singleton_eq_one {x₀ : RefState} (ν : Measure RefState)
    [IsProbabilityMeasure ν] (h1 : ν {x₀} = 1) : ν = Measure.dirac x₀ := by
  ext S hS
  rw [Measure.dirac_apply' _ hS]
  by_cases hx : x₀ ∈ S
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    exact le_antisymm prob_le_one (h1 ▸ measure_mono (Set.singleton_subset_iff.mpr hx))
  · rw [Set.indicator_of_notMem hx]
    have hcompl : ν ({x₀}ᶜ : Set RefState) = 0 := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton x₀), h1, tsub_self]
    exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hx) hcompl

/-- Exact filter update on the lower atomic branch $Y_{t+1} = 1$ ($O_1 = \{0\}$). -/
theorem refFilter_lower_atom (μ : ProbabilityMeasure RefState) (u : RefAction)
    (h0 : (refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass 0) ≠ 0) :
    (condProbMeasure (refPredictiveMeasure μ u) (refPartition.obsClass 0) h0 : Measure RefState) =
      Measure.dirac refZero :=
  eq_dirac_of_measure_singleton_eq_one _
    (by simpa [refPartition_obsClass_zero] using
      condProbMeasure_self (refPredictiveMeasure μ u) (refPartition.obsClass 0) h0)

theorem refFilter_lower_atom_diracProba (μ : ProbabilityMeasure RefState) (u : RefAction)
    (h0 : (refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass 0) ≠ 0) :
    condProbMeasure (refPredictiveMeasure μ u) (refPartition.obsClass 0) h0 =
      diracProba refZero :=
  Subtype.ext (refFilter_lower_atom μ u h0)

/-- Exact filter update on the upper atomic branch $Y_{t+1} = 4$ ($O_4 = \{1\}$). -/
theorem refFilter_upper_atom (μ : ProbabilityMeasure RefState) (u : RefAction)
    (h3 : (refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass 3) ≠ 0) :
    (condProbMeasure (refPredictiveMeasure μ u) (refPartition.obsClass 3) h3 : Measure RefState) =
      Measure.dirac refOne :=
  eq_dirac_of_measure_singleton_eq_one _
    (by simpa [refPartition_obsClass_three] using
      condProbMeasure_self (refPredictiveMeasure μ u) (refPartition.obsClass 3) h3)

theorem refFilter_upper_atom_diracProba (μ : ProbabilityMeasure RefState) (u : RefAction)
    (h3 : (refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass 3) ≠ 0) :
    condProbMeasure (refPredictiveMeasure μ u) (refPartition.obsClass 3) h3 =
      diracProba refOne :=
  Subtype.ext (refFilter_upper_atom μ u h3)

private lemma condProbMeasure_interior_eq (μ : ProbabilityMeasure RefState) (u : RefAction)
    (k : Fin 4) (hsub : refPartition.obsClass k.castSucc ⊆ {y | (0 : ℝ) < y.1 ∧ y.1 < 1})
    (hk : (refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass k.castSucc) ≠ 0) :
    (condProbMeasure (refPredictiveMeasure μ u) (refPartition.obsClass k.castSucc) hk :
      Measure RefState) =
      refLeb.withDensity (fun y ↦ ENNReal.ofReal ((refPartition.obsClass k.castSucc).indicator
        (fun y ↦ refPredInteriorDensity μ u y / refObsProb μ u k) y)) := by
  let O := refPartition.obsClass k.castSucc
  have hO : MeasurableSet O := refPartition.measurableSet_obsClass k.castSucc
  have hpos : 0 < refObsProb μ u k := (refPredictiveMeasure_obsClass_ne_zero_iff μ u k).mp hk
  have hF : Measurable fun y : RefState ↦ ENNReal.ofReal (refPredInteriorDensity μ u y) :=
    (continuous_refPredInteriorDensity μ u).measurable.ennreal_ofReal
  ext S hS
  rw [condProbMeasure_toMeasure_apply _ _ hk hS, withDensity_apply _ hS,
    refPredictiveMeasure_obsClass_eq_ofReal μ u k]
  have hnum : (refPredictiveMeasure μ u : Measure RefState) (S ∩ O) =
      ∫⁻ y in S ∩ O, ENNReal.ofReal (refPredInteriorDensity μ u y) ∂refLeb := by
    rw [coe_refPredictiveMeasure, refPredictiveMeasure_eq]
    exact mixedRefMeasure_apply_of_subset _ _ _ (hS.inter hO) (Set.inter_subset_right.trans hsub)
  rw [hnum, ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hpos,
    ← lintegral_const_mul _ hF, Set.inter_comm S O, ← Measure.restrict_restrict hO,
    ← lintegral_indicator hO]
  congr 1 with y
  by_cases hy : y ∈ O
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]

/-- Exact filter update on the lower interior branch $Y_{t+1} = 2$ ($O_2 = (0, \underline{x}]$). -/
theorem refFilter_lower_interior (μ : ProbabilityMeasure RefState) (u : RefAction)
    (h1 : (refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass 1) ≠ 0) :
    (condProbMeasure (refPredictiveMeasure μ u) (refPartition.obsClass 1) h1 : Measure RefState) =
      refLeb.withDensity (fun y ↦ ENNReal.ofReal ((refPartition.obsClass 1).indicator
        (fun y ↦ refPredInteriorDensity μ u y /
          ∫ s in (0 : ℝ)..refThreshold, refPredInteriorDensity μ u (refSat s)) y)) := by
  rw [← refObsProb_one μ u]
  exact condProbMeasure_interior_eq μ u 1 obsClass_one_subset_openInterior h1

theorem refFilter_lower_interior_domMeasure (μ : ProbabilityMeasure RefState) (u : RefAction)
    (h1 : (refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass 1) ≠ 0) :
    (condProbMeasure (refPredictiveMeasure μ u) (refPartition.obsClass 1) h1 : Measure RefState) =
      (refDomMeasure 1).withDensity
        (fun y ↦ ENNReal.ofReal (refPredInteriorDensity μ u y / refObsProb μ u 1)) := by
  rw [refFilter_lower_interior μ u h1, refDomMeasure_one, ← refObsProb_one μ u,
    ← withDensity_indicator (refPartition.measurableSet_obsClass 1)]
  congr 1 with y
  by_cases hy : y ∈ refPartition.obsClass 1
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]

/-- Exact filter update on the upper interior branch $Y_{t+1} = 3$ ($O_3 = (\underline{x}, 1)$). -/
theorem refFilter_upper_interior (μ : ProbabilityMeasure RefState) (u : RefAction)
    (h2 : (refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass 2) ≠ 0) :
    (condProbMeasure (refPredictiveMeasure μ u) (refPartition.obsClass 2) h2 : Measure RefState) =
      refLeb.withDensity (fun y ↦ ENNReal.ofReal ((refPartition.obsClass 2).indicator
        (fun y ↦ refPredInteriorDensity μ u y /
          ∫ s in refThreshold..(1 : ℝ), refPredInteriorDensity μ u (refSat s)) y)) := by
  rw [← refObsProb_two μ u]
  exact condProbMeasure_interior_eq μ u 2 obsClass_two_subset_openInterior h2

theorem refFilter_upper_interior_domMeasure (μ : ProbabilityMeasure RefState) (u : RefAction)
    (h2 : (refPredictiveMeasure μ u : Measure RefState) (refPartition.obsClass 2) ≠ 0) :
    (condProbMeasure (refPredictiveMeasure μ u) (refPartition.obsClass 2) h2 : Measure RefState) =
      (refDomMeasure 2).withDensity
        (fun y ↦ ENNReal.ofReal (refPredInteriorDensity μ u y / refObsProb μ u 2)) := by
  rw [refFilter_upper_interior μ u h2, refDomMeasure_two, ← refObsProb_two μ u,
    ← withDensity_indicator (refPartition.measurableSet_obsClass 2)]
  congr 1 with y
  by_cases hy : y ∈ refPartition.obsClass 2
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]

end Papers.arxiv_2608_13825
