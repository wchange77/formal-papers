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

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2607_08961.MinimaxDefs

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Two-Point Blind-Channel Floors and Minimax Tightness for NL-PAC

Formalizes Section 3.1 and Appendix B.2 of NL-PAC (`arXiv:2607.08961v1`):
- **Two-point floor**: `semantic_floor_le_cam`, `semantic_floor_unresolved`, and oracle versions.
- **Diameter floor**: `diameter_floor`, `diameter_floor_oracle`, and strict pairwise non-attainment
  `disagreement_lt_overlapMass_add_two_mul`.
- **Two-point minimax tightness**: `twoPointMinimaxRisk`, `bayesTestOverlap`,
  `bayesTestOverlap_eq_integral_min_rnDeriv`, `twoPointMinimaxRisk_eq_mul_sSup_bayesTestOverlap`,
  `fairCoinLearner`, `twoPointMinimaxRisk_eq_half_of_eq`,
  `twoPointMinimaxRisk_eq_le_cam_of_isMaxOn_half`, and `twoPointMinimaxRisk_tv_sandwich`.
- **Localized unresolvedness**: `IsGammaApproxCorrect`, `oracleError_localized_unresolved`, and
  `isGammaApproxCorrect_localized_unresolved_iff`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_08961

private lemma measurableSet_ne_fun_discrete {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Finite Y] {f₁ f₂ : X → Y} (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) : MeasurableSet {x : X | f₁ x ≠ f₂ x} := by
  cases nonempty_fintype Y
  have hu : {x : X | f₁ x = f₂ x} = ⋃ y : Y, {x : X | f₁ x = y} ∩ {x : X | f₂ x = y} := by
    ext x; simp [eq_comm]
  have hEq : MeasurableSet {x : X | f₁ x = f₂ x} := hu ▸ MeasurableSet.iUnion fun y ↦
    (hf₁ (MeasurableSet.singleton y)).inter (hf₂ (MeasurableSet.singleton y))
  simpa [Set.compl_ofPred] using hEq.compl

private lemma inf_real_univ_eq_one_sub_probTvDist {S : Type*} [MeasurableSpace S]
    (Q₁ Q₂ : Measure S) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    (Q₁ ⊓ Q₂).real Set.univ = 1 - probTvDist Q₁ Q₂ := by
  have h := two_mul_inf_real_univ_add_tvDist (μ := Q₁) (ν := Q₂)
  rw [probReal_univ (μ := Q₁), probReal_univ (μ := Q₂)] at h; rw [probTvDist_def]; linarith

private lemma disagreement_mul_inf_le_add_integral_sampleRisk {S X Y : Type*} [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Finite Y] (P : Measure X)
    [IsProbabilityMeasure P] (M₁ M₂ : Measure S) [IsFiniteMeasure M₁] [IsFiniteMeasure M₂]
    (hatH : Kernel (S × X) Y) [IsMarkovKernel hatH] {f₁ f₂ : X → Y} (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) : disagreement P f₁ f₂ * (M₁ ⊓ M₂).real Set.univ ≤
      ∫ s, learnerSampleRisk P hatH f₁ s ∂M₁ + ∫ s, learnerSampleRisk P hatH f₂ s ∂M₂ := by
  let μ : Measure S := M₁ ⊓ M₂
  have hμ₁ : μ ≤ M₁ := inf_le_left; have hμ₂ : μ ≤ M₂ := inf_le_right
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le M₁ hμ₁
  have hint₁ := integrable_learnerSampleRisk P M₁ hatH hf₁
  have hint₂ := integrable_learnerSampleRisk P M₂ hatH hf₂
  have hsum : disagreement P f₁ f₂ * μ.real Set.univ ≤
      ∫ s, learnerSampleRisk P hatH f₁ s ∂μ + ∫ s, learnerSampleRisk P hatH f₂ s ∂μ := by
    rw [show disagreement P f₁ f₂ * μ.real Set.univ = ∫ _ : S, disagreement P f₁ f₂ ∂μ by
        rw [integral_const, smul_eq_mul, mul_comm],
      ← integral_add (hint₁.mono_measure hμ₁) (hint₂.mono_measure hμ₂)]
    refine integral_mono (integrable_const _)
      ((hint₁.mono_measure hμ₁).add (hint₂.mono_measure hμ₂)) fun s ↦ ?_
    rw [learnerSampleRisk_def, learnerSampleRisk_def]
    exact disagreement_le_add_classifierKernelRisk P (sliceKernel hatH s) hf₁ hf₂
  linarith [integral_mono_measure hμ₁ (ae_of_all M₁ (learnerSampleRisk_nonneg P hatH f₁)) hint₁,
    integral_mono_measure hμ₂ (ae_of_all M₂ (learnerSampleRisk_nonneg P hatH f₂)) hint₂]

/-! ### Two-point blind-channel floor -/

section TwoPointFloor
variable {S X Y S_NL J_NL : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
  [DiscreteMeasurableSpace Y] [Finite Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]

/-- Sample-space-polymorphic Le Cam lower bound for any sample probability laws $Q_1, Q_2$. -/
theorem learnerRisk_le_cam (P : Measure X) [IsProbabilityMeasure P] (Q₁ Q₂ : Measure S)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] (hatH : Kernel (S × X) Y)
    [IsMarkovKernel hatH] {f₁ f₂ : X → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    (disagreement P f₁ f₂ / 2) * (1 - probTvDist Q₁ Q₂) ≤
      max (learnerRisk P Q₁ hatH f₁) (learnerRisk P Q₂ hatH f₂) := by
  have h := disagreement_mul_inf_le_add_integral_sampleRisk P Q₁ Q₂ hatH hf₁ hf₂
  rw [inf_real_univ_eq_one_sub_probTvDist Q₁ Q₂, ← learnerRisk_def, ← learnerRisk_def] at h
  linarith [le_max_left (learnerRisk P Q₁ hatH f₁) (learnerRisk P Q₂ hatH f₂),
    le_max_right (learnerRisk P Q₁ hatH f₁) (learnerRisk P Q₂ hatH f₂)]

/-- **Two-point blind-channel floor, Part (a) (Le Cam bound)**. -/
theorem semantic_floor_le_cam (P : Measure X) [IsProbabilityMeasure P]
    (P₁ P₂ : Measure (X × Y)) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (m : ℕ)
    (hatH : Kernel ((Fin m → X × Y) × X) Y) [IsMarkovKernel hatH] {f₁ f₂ : X → Y}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    (disagreement P f₁ f₂ / 2) *
        (1 - probTvDist (Measure.pi fun _ : Fin m ↦ P₁) (Measure.pi fun _ : Fin m ↦ P₂)) ≤
      max (learnerRisk P (Measure.pi fun _ : Fin m ↦ P₁) hatH f₁)
        (learnerRisk P (Measure.pi fun _ : Fin m ↦ P₂) hatH f₂) :=
  learnerRisk_le_cam P (Measure.pi fun _ : Fin m ↦ P₁) (Measure.pi fun _ : Fin m ↦ P₂) hatH hf₁ hf₂

/-- Oracle-channel specialization of `semantic_floor_le_cam` for oracles $g_1, g_2$. -/
theorem semantic_floor_oracle_le_cam (P : Measure X) [IsProbabilityMeasure P]
    (g₁ g₂ : Kernel (S_NL × X) J_NL) [IsMarkovKernel g₁] [IsMarkovKernel g₂] {ρ : J_NL × X → Y}
    (hρ : Measurable ρ) (fNL : S_NL) (m : ℕ) (hatH : Kernel ((Fin m → X × Y) × X) Y)
    [IsMarkovKernel hatH] {f₁ f₂ : X → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    (disagreement P f₁ f₂ / 2) *
        (1 - probTvDist (oracleSampleLaw P g₁ hρ fNL m) (oracleSampleLaw P g₂ hρ fNL m)) ≤
      max (learnerRisk P (oracleSampleLaw P g₁ hρ fNL m) hatH f₁)
        (learnerRisk P (oracleSampleLaw P g₂ hρ fNL m) hatH f₂) :=
  learnerRisk_le_cam P (oracleSampleLaw P g₁ hρ fNL m) (oracleSampleLaw P g₂ hρ fNL m) hatH hf₁ hf₂

/-- Equal-law two-point floor: when $Q_1 = Q_2$, worst-case risk is at least $d_P(f_1, f_2) / 2$. -/
theorem disagreement_div_two_le_max_learnerRisk (P : Measure X) [IsProbabilityMeasure P]
    {Q₁ Q₂ : Measure S} [IsProbabilityMeasure Q₁] (hQ : Q₁ = Q₂) (hatH : Kernel (S × X) Y)
    [IsMarkovKernel hatH] {f₁ f₂ : X → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    disagreement P f₁ f₂ / 2 ≤ max (learnerRisk P Q₁ hatH f₁) (learnerRisk P Q₂ hatH f₂) := by
  subst hQ; simpa using learnerRisk_le_cam P Q₁ Q₁ hatH hf₁ hf₂

/-- **Two-point blind-channel floor, Part (b) (equal one-example laws)**. -/
theorem semantic_floor_unresolved (P : Measure X) [IsProbabilityMeasure P]
    {P₁ P₂ : Measure (X × Y)} [IsProbabilityMeasure P₁] (hP : P₁ = P₂) (m : ℕ)
    (hatH : Kernel ((Fin m → X × Y) × X) Y) [IsMarkovKernel hatH] {f₁ f₂ : X → Y}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) : disagreement P f₁ f₂ / 2 ≤
      max (learnerRisk P (Measure.pi fun _ : Fin m ↦ P₁) hatH f₁)
        (learnerRisk P (Measure.pi fun _ : Fin m ↦ P₂) hatH f₂) := by
  subst hP; exact disagreement_div_two_le_max_learnerRisk P rfl hatH hf₁ hf₂

/-- **Two-point floor, Part (b) (oracle unresolvedness)**. -/
theorem semantic_floor_oracle_unresolved (P : Measure X) [IsProbabilityMeasure P]
    (g₁ g₂ : Kernel (S_NL × X) J_NL) [IsMarkovKernel g₁] [IsMarkovKernel g₂] {ρ : J_NL × X → Y}
    (hρ : Measurable ρ) (fNL : S_NL) {f₁ f₂ : X → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hae : ∀ᵐ x ∂P, observedLabelKernel g₁ hρ fNL x = observedLabelKernel g₂ hρ fNL x) :
    oneExampleLaw P g₁ hρ fNL = oneExampleLaw P g₂ hρ fNL ∧
      (∀ m : ℕ, oracleSampleLaw P g₁ hρ fNL m = oracleSampleLaw P g₂ hρ fNL m) ∧
      ∀ (m : ℕ) (hatH : Kernel ((Fin m → X × Y) × X) Y), IsMarkovKernel hatH →
        disagreement P f₁ f₂ / 2 ≤
          max (learnerRisk P (oracleSampleLaw P g₁ hρ fNL m) hatH f₁)
            (learnerRisk P (oracleSampleLaw P g₂ hρ fNL m) hatH f₂) := by
  have hsample := fun m ↦ eq_oracleSampleLaw_of_ae_eq P g₁ g₂ hρ fNL m hae
  exact ⟨eq_oneExampleLaw_of_ae_eq P g₁ g₂ hρ fNL hae, hsample, fun m hatH _ ↦
    disagreement_div_two_le_max_learnerRisk P (hsample m) hatH hf₁ hf₂⟩

/-- Fixed-description base-channel specialization of the unresolved two-point floor. -/
theorem semantic_floor_oracle_fixed (P : Measure X) [IsProbabilityMeasure P]
    (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g] {ρ : J_NL × X → Y} (hρ : Measurable ρ)
    (fNL : S_NL) (m : ℕ) (hatH : Kernel ((Fin m → X × Y) × X) Y) [IsMarkovKernel hatH]
    {f₁ f₂ : X → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) : disagreement P f₁ f₂ / 2 ≤
      max (learnerRisk P (oracleSampleLaw P g hρ fNL m) hatH f₁)
        (learnerRisk P (oracleSampleLaw P g hρ fNL m) hatH f₂) :=
  disagreement_div_two_le_max_learnerRisk P rfl hatH hf₁ hf₂
end TwoPointFloor

/-! ### Diameter floor for the base channel -/

section DiameterFloor
variable {X Y S_NL J_NL : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [DiscreteMeasurableSpace Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL]

/-- For any measurable target family $\mathcal{G}$, $V_{\mathrm{blind}}(\mathcal{G}) \ge
\mathrm{diam}_P(\mathcal{G}) / 2$. -/
theorem classDiameter_div_two_le_blindMinimaxValue [Finite Y] [Nonempty Y] (P : Measure X)
    [IsProbabilityMeasure P] {G : Set (X → Y)} (hG : ∀ f ∈ G, Measurable f) :
    classDiameter P G / 2 ≤ blindMinimaxValue P G := by
  refine le_blindMinimaxValue P G fun κ _ ↦ ?_
  have h2 : classDiameter P G ≤ 2 * sSup ((fun f : X → Y ↦ classifierKernelRisk P κ f) '' G) := by
    refine classDiameter_le P (mul_nonneg zero_le_two
      (Real.sSup_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ classifierKernelRisk_nonneg P κ f))
      fun f₁ hf₁ f₂ hf₂ ↦ ?_
    have hbdd := bddAbove_classifierKernelRisk_image P κ hG
    linarith [le_csSup hbdd ⟨f₁, hf₁, rfl⟩, le_csSup hbdd ⟨f₂, hf₂, rfl⟩,
      disagreement_le_add_classifierKernelRisk P κ (hG f₁ hf₁) (hG f₂ hf₂)]
  linarith

/-- For any target-blind measurable family $\mathcal{G}$, $R_m(\mathcal{G}) \ge
\mathrm{diam}_P(\mathcal{G}) / 2$ for every $m \in \mathbb{N}$. -/
theorem classDiameter_div_two_le_minimaxSampleRisk [Finite Y] [Nonempty Y] (P : Measure X)
    [IsProbabilityMeasure P] (oneLaw : (X → Y) → Measure (X × Y))
    [∀ f, IsProbabilityMeasure (oneLaw f)] {G : Set (X → Y)} (hG : ∀ f ∈ G, Measurable f)
    (hblind : IsTargetBlindOn oneLaw G) (m : ℕ) :
    classDiameter P G / 2 ≤ minimaxSampleRisk P oneLaw G m :=
  (minimaxSampleRisk_eq_blindMinimaxValue P oneLaw hG hblind m).symm ▸
    classDiameter_div_two_le_blindMinimaxValue P hG

/-- **Diameter floor for a target-blind channel**. -/
theorem diameter_floor [Fintype Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    (oneLaw : (X → Y) → Measure (X × Y)) [∀ f, IsProbabilityMeasure (oneLaw f)] (π : Y → X → ℝ)
    (τ ζ : ℝ) (hblind : IsTargetBlindOn oneLaw (admissibilityClass P π τ ζ)) (m : ℕ) :
    admissibilityDiameter P π τ ζ / 2 ≤
      minimaxSampleRisk P oneLaw (admissibilityClass P π τ ζ) m := by
  rw [admissibilityDiameter_def]
  exact classDiameter_div_two_le_minimaxSampleRisk P oneLaw
    (fun _ hf ↦ (mem_admissibilityClass_iff.mp hf).1) hblind m

/-- **Diameter floor for the fixed-description base channel**. -/
theorem diameter_floor_oracle [Fintype Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g] {ρ : J_NL × X → Y} (hρ : Measurable ρ)
    (fNL : S_NL) (π : Y → X → ℝ) (τ ζ : ℝ) (m : ℕ) : admissibilityDiameter P π τ ζ / 2 ≤
      minimaxSampleRisk P (fun _ ↦ oneExampleLaw P g hρ fNL) (admissibilityClass P π τ ζ) m :=
  diameter_floor P (fun _ ↦ oneExampleLaw P g hρ fNL) π τ ζ
    (isTargetBlindOn_iff.mpr fun _ _ _ _ ↦ rfl) m

/-- **Strict pairwise non-attainment of the upper diameter bracket**: every pair
$u, v \in \mathcal{F}_{\tau,\zeta}$ satisfies $d_P(u, v) < D^\star_\tau + 2\zeta$. -/
theorem disagreement_lt_overlapMass_add_two_mul [Fintype Y] [Nonempty Y] (P : Measure X)
    [IsProbabilityMeasure P] {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) {τ : ℝ}
    (hne : IsAdmissibleNonemptyAE P π τ) {ζ : ℝ} {u v : X → Y}
    (hu : u ∈ admissibilityClass P π τ ζ) (hv : v ∈ admissibilityClass P π τ ζ) :
    disagreement P u v < overlapMass P π τ + 2 * ζ := by
  obtain ⟨u₀, hu₀, du⟩ := exists_admissibleCore_disagreement_lt P hπ hne hu
  obtain ⟨v₀, hv₀, dv⟩ := exists_admissibleCore_disagreement_lt P hπ hne hv
  have huv₀ := (classDiameter_admissibleCore_eq P hπ hne) ▸ disagreement_le_classDiameter P hu₀ hv₀
  have htri₂ := disagreement_comm P v₀ v ▸ disagreement_triangle P u₀ v₀ v
  linarith [disagreement_triangle P u u₀ v]
end DiameterFloor

/-! ### Exact two-point minimax value and tightness -/

section TwoPointTightness
section TwoPointDefs
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Two-point minimax mediated risk $\inf_{\hat h} \max_{j \in \{1, 2\}}
\mathbb{E}_{S \sim P_j^{\otimes m}}[d_P(\hat h(S), f_j)]$ over all Markov randomized learners. -/
noncomputable def twoPointMinimaxRisk (P : Measure X) (P₁ P₂ : Measure (X × Y))
    (f₁ f₂ : X → Y) (m : ℕ) : ℝ :=
  sInf ((fun κ : {κ : Kernel ((Fin m → X × Y) × X) Y // IsMarkovKernel κ} ↦
    max (learnerRisk P (Measure.pi fun _ : Fin m ↦ P₁) κ.1 f₁)
      (learnerRisk P (Measure.pi fun _ : Fin m ↦ P₂) κ.1 f₂)) '' Set.univ)

/-- Definitional unfolding of `twoPointMinimaxRisk`. -/
lemma twoPointMinimaxRisk_def (P : Measure X) (P₁ P₂ : Measure (X × Y)) (f₁ f₂ : X → Y) (m : ℕ) :
    twoPointMinimaxRisk P P₁ P₂ f₁ f₂ m =
      sInf ((fun κ : {κ : Kernel ((Fin m → X × Y) × X) Y // IsMarkovKernel κ} ↦
        max (learnerRisk P (Measure.pi fun _ : Fin m ↦ P₁) κ.1 f₁)
          (learnerRisk P (Measure.pi fun _ : Fin m ↦ P₂) κ.1 f₂)) '' Set.univ) := by
  unfold twoPointMinimaxRisk; rfl

/-- Agreement between `twoPointMinimaxRisk` and `minimaxSampleRisk` over $\{f_1, f_2\}$. -/
theorem twoPointMinimaxRisk_eq_minimaxSampleRisk (P : Measure X) (P₁ P₂ : Measure (X × Y))
    (f₁ f₂ : X → Y) (m : ℕ) (oneLaw : (X → Y) → Measure (X × Y)) (h₁ : oneLaw f₁ = P₁)
    (h₂ : oneLaw f₂ = P₂) : twoPointMinimaxRisk P P₁ P₂ f₁ f₂ m =
      minimaxSampleRisk P oneLaw {f₁, f₂} m := by
  rw [twoPointMinimaxRisk_def, minimaxSampleRisk_def]; congr 1; ext r
  simp only [mem_image, mem_univ, true_and]; refine exists_congr fun κ ↦ ?_
  rw [image_pair, h₁, h₂, csSup_pair]

/-- Piecewise two-point specialization of `twoPointMinimaxRisk_eq_minimaxSampleRisk`. -/
theorem twoPointMinimaxRisk_eq_minimaxSampleRisk_ite (P : Measure X) (P₁ P₂ : Measure (X × Y))
    (f₁ f₂ : X → Y) (h : f₁ ≠ f₂ ∨ P₁ = P₂) (m : ℕ) : twoPointMinimaxRisk P P₁ P₂ f₁ f₂ m =
      minimaxSampleRisk P (fun f ↦ @ite _ (f = f₁) (Classical.propDecidable _) P₁ P₂) {f₁, f₂} m :=
  twoPointMinimaxRisk_eq_minimaxSampleRisk P P₁ P₂ f₁ f₂ m _ (ite_eq_left rfl)
    (h.elim (fun hne ↦ ite_eq_right hne.symm) fun heq ↦ by split_ifs <;> [exact heq; rfl])
end TwoPointDefs

section BayesOverlap
variable {S : Type*} [MeasurableSpace S]

/-- Least-favorable-prior Bayes test overlap $\int \min(q\,\mathrm{d}Q_1, (1 - q)\,\mathrm{d}Q_2)$,
defined via the measure lattice meet $((q \cdot Q_1) \sqcap ((1 - q) \cdot Q_2))(S)$. -/
noncomputable def bayesTestOverlap (Q₁ Q₂ : Measure S) (q : ℝ) : ℝ :=
  ((ENNReal.ofReal q • Q₁) ⊓ (ENNReal.ofReal (1 - q) • Q₂)).real Set.univ

/-- Definitional unfolding of `bayesTestOverlap`. -/
lemma bayesTestOverlap_def (Q₁ Q₂ : Measure S) (q : ℝ) : bayesTestOverlap Q₁ Q₂ q =
    ((ENNReal.ofReal q • Q₁) ⊓ (ENNReal.ofReal (1 - q) • Q₂)).real Set.univ := by
  unfold bayesTestOverlap; rfl

/-- Nonnegativity of `bayesTestOverlap`. -/
lemma bayesTestOverlap_nonneg (Q₁ Q₂ : Measure S) (q : ℝ) : 0 ≤ bayesTestOverlap Q₁ Q₂ q :=
  measureReal_nonneg

private lemma weighted_inf_real_univ_eq_integral (Q₁ Q₂ : Measure S) [IsFiniteMeasure Q₁]
    [IsFiniteMeasure Q₂] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((ENNReal.ofReal a • Q₁) ⊓ (ENNReal.ofReal b • Q₂)).real Set.univ =
      ∫ s, min (a * (Q₁.rnDeriv (Q₁ + Q₂) s).toReal)
        (b * (Q₂.rnDeriv (Q₁ + Q₂) s).toReal) ∂(Q₁ + Q₂) := by
  let μ : Measure S := Q₁ + Q₂
  have hsmul : ∀ (c : ℝ) (Q : Measure S) [IsFiniteMeasure Q], Q ≪ μ →
      ENNReal.ofReal c • Q = μ.withDensity (fun s ↦ ENNReal.ofReal c * Q.rnDeriv μ s) :=
    fun c Q _ hQ ↦ by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq Q μ hQ]
      ext A hA; rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ hA, withDensity_apply _ hA,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let w₁ : S → ℝ≥0∞ := fun s ↦ ENNReal.ofReal a * Q₁.rnDeriv μ s
  let w₂ : S → ℝ≥0∞ := fun s ↦ ENNReal.ofReal b * Q₂.rnDeriv μ s
  have hw₁ : Measurable w₁ := measurable_const.mul (Measure.measurable_rnDeriv Q₁ μ)
  have hw₂ : Measurable w₂ := measurable_const.mul (Measure.measurable_rnDeriv Q₂ μ)
  have hinf : μ.withDensity w₁ ⊓ μ.withDensity w₂ = μ.withDensity (fun s ↦ min (w₁ s) (w₂ s)) := by
    refine le_antisymm (Measure.le_iff.mpr fun A hA ↦ ?_)
      (le_inf (withDensity_mono (ae_of_all μ fun s ↦ min_le_left _ _))
        (withDensity_mono (ae_of_all μ fun s ↦ min_le_right _ _)))
    let E : Set S := {s : S | w₁ s ≤ w₂ s}; have hE : MeasurableSet E := measurableSet_le hw₁ hw₂
    have hdisj : Disjoint (A ∩ E) (A \ E) := disjoint_sdiff_self_right.mono_left inter_subset_right
    rw [← Set.inter_union_sdiff A E, measure_union hdisj (hA.diff hE),
      measure_union hdisj (hA.diff hE), withDensity_apply _ (hA.inter hE),
      withDensity_apply _ (hA.diff hE)]
    refine add_le_add ((Measure.measure_mono_left inf_le_left _).trans_eq ?_)
      ((Measure.measure_mono_left inf_le_right _).trans_eq ?_) <;>
      [rw [withDensity_apply _ (hA.inter hE)]; rw [withDensity_apply _ (hA.diff hE)]] <;>
      exact setLIntegral_congr_fun (by first | exact hA.inter hE | exact hA.diff hE)
        fun s hs ↦ by first | exact (min_eq_left hs.2).symm |
          exact (min_eq_right (le_of_not_ge hs.2)).symm
  rw [hsmul a Q₁ (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)),
    hsmul b Q₂ (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)),
    hinf, Measure.real_def, withDensity_apply _ .univ, setLIntegral_univ]
  have hlt : ∀ᵐ s ∂μ, min (w₁ s) (w₂ s) < ∞ := by
    filter_upwards [Measure.rnDeriv_lt_top Q₁ μ] with s hs
    exact (min_le_left _ _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs)
  rw [← integral_toReal (hw₁.min hw₂).aemeasurable hlt]; refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top Q₁ μ, Measure.rnDeriv_lt_top Q₂ μ] with s hs₁ hs₂
  rw [show w₁ s = ENNReal.ofReal (a * (Q₁.rnDeriv μ s).toReal) by
      dsimp [w₁]; rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal hs₁.ne],
    show w₂ s = ENNReal.ofReal (b * (Q₂.rnDeriv μ s).toReal) by
      dsimp [w₂]; rw [ENNReal.ofReal_mul hb, ENNReal.ofReal_toReal hs₂.ne]]
  rcases le_total (a * (Q₁.rnDeriv μ s).toReal) (b * (Q₂.rnDeriv μ s).toReal) with hle | hle
  · rw [min_eq_left hle, min_eq_left (ENNReal.ofReal_le_ofReal hle),
      ENNReal.toReal_ofReal (mul_nonneg ha ENNReal.toReal_nonneg)]
  · rw [min_eq_right hle, min_eq_right (ENNReal.ofReal_le_ofReal hle),
      ENNReal.toReal_ofReal (mul_nonneg hb ENNReal.toReal_nonneg)]

/-- **Radon–Nikodym integral representation of `bayesTestOverlap`**. -/
theorem bayesTestOverlap_eq_integral_min_rnDeriv (Q₁ Q₂ : Measure S) [IsFiniteMeasure Q₁]
    [IsFiniteMeasure Q₂] {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : bayesTestOverlap Q₁ Q₂ q =
      ∫ s, min (q * (Q₁.rnDeriv (Q₁ + Q₂) s).toReal)
        ((1 - q) * (Q₂.rnDeriv (Q₁ + Q₂) s).toReal) ∂(Q₁ + Q₂) :=
  weighted_inf_real_univ_eq_integral Q₁ Q₂ hq.1 (sub_nonneg.mpr hq.2)

/-- At uniform prior $q = 1 / 2$, `bayesTestOverlap` equals $\frac{1}{2}(1 - \mathrm{TV}(Q_1,Q_2))$.
-/
theorem bayesTestOverlap_half (Q₁ Q₂ : Measure S)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    bayesTestOverlap Q₁ Q₂ (1 / 2) = (1 / 2 : ℝ) * (1 - probTvDist Q₁ Q₂) := by
  have h1 : (Q₁ ⊓ Q₂).real Set.univ =
      ∫ s, min (Q₁.rnDeriv (Q₁ + Q₂) s).toReal (Q₂.rnDeriv (Q₁ + Q₂) s).toReal ∂(Q₁ + Q₂) := by
    simpa [ENNReal.ofReal_one, one_smul, one_mul] using
      weighted_inf_real_univ_eq_integral Q₁ Q₂ zero_le_one zero_le_one
  rw [bayesTestOverlap_eq_integral_min_rnDeriv Q₁ Q₂ ⟨by norm_num, by norm_num⟩,
    ← inf_real_univ_eq_one_sub_probTvDist Q₁ Q₂, h1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); dsimp only
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_min_of_nonneg _ _ (by norm_num)]

private lemma bayesTestOverlap_le_one_sub_probTvDist (Q₁ Q₂ : Measure S)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    bayesTestOverlap Q₁ Q₂ q ≤ 1 - probTvDist Q₁ Q₂ := by
  have hle : (ENNReal.ofReal q • Q₁) ⊓ (ENNReal.ofReal (1 - q) • Q₂) ≤ Q₁ ⊓ Q₂ :=
    inf_le_inf (Measure.le_iff.mpr fun A _ ↦ by
        rw [_root_.smul_apply, smul_eq_mul]
        exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hq.2))
      (Measure.le_iff.mpr fun A _ ↦ by
        rw [_root_.smul_apply, smul_eq_mul]
        exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr (by linarith [hq.1])))
  have : IsFiniteMeasure (Q₁ ⊓ Q₂) := isFiniteMeasure_of_le Q₁ (inf_le_left : Q₁ ⊓ Q₂ ≤ Q₁)
  rw [bayesTestOverlap_def, ← inf_real_univ_eq_one_sub_probTvDist Q₁ Q₂]
  exact ENNReal.toReal_mono (measure_ne_top (Q₁ ⊓ Q₂) _) (hle Set.univ)

private lemma bddAbove_bayesTestOverlap_Icc (Q₁ Q₂ : Measure S)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] :
    BddAbove (bayesTestOverlap Q₁ Q₂ '' Set.Icc (0 : ℝ) 1) :=
  ⟨1 - probTvDist Q₁ Q₂, fun _ ⟨_, hq, hqe⟩ ↦ hqe ▸ bayesTestOverlap_le_one_sub_probTvDist Q₁ Q₂ hq⟩

private lemma le_sSup_bayesTestOverlap_of_forall_test (Q₁ Q₂ : Measure S)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] {v : ℝ}
    (hv : ∀ φ : S → ℝ, Measurable φ → (∀ s, φ s ∈ Set.Icc (0 : ℝ) 1) →
      v ≤ max (∫ s, φ s ∂Q₁) (∫ s, (1 - φ s) ∂Q₂)) :
    v ≤ sSup (bayesTestOverlap Q₁ Q₂ '' Set.Icc (0 : ℝ) 1) := by
  by_cases hv0 : v ≤ 0
  · exact hv0.trans (Real.sSup_nonneg fun _ ⟨q, _, hq⟩ ↦ hq ▸ bayesTestOverlap_nonneg Q₁ Q₂ q)
  push Not at hv0
  have hint : ∀ (Q : Measure S) [IsProbabilityMeasure Q] (ψ : S → ℝ), Measurable ψ →
      (∀ s, ψ s ∈ Set.Icc (0 : ℝ) 1) → Integrable ψ Q := fun Q _ ψ hψ hψb ↦
    Integrable.of_bound hψ.aestronglyMeasurable 1 (ae_of_all Q fun s ↦
      (Real.norm_of_nonneg (hψb s).1).symm ▸ (hψb s).2)
  have h1b : ∀ {ψ : S → ℝ}, (∀ s, ψ s ∈ Set.Icc (0 : ℝ) 1) → ∀ s, 1 - ψ s ∈ Set.Icc (0 : ℝ) 1 :=
    fun hb s ↦ ⟨sub_nonneg.mpr (hb s).2, by linarith [(hb s).1]⟩
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ φ : S → ℝ, Measurable φ ∧
    (∀ s, φ s ∈ Set.Icc (0 : ℝ) 1) ∧ ∫ s, φ s ∂Q₁ ≤ p.1 ∧ ∫ s, (1 - φ s) ∂Q₂ ≤ p.2}
  have hK_conv : Convex ℝ K := by
    rintro ⟨x₁, y₁⟩ ⟨φ₁, hφ₁m, hφ₁b, hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨φ₂, hφ₂m, hφ₂b, hx₂, hy₂⟩ a b ha hb _
    refine ⟨fun s ↦ a * φ₁ s + b * φ₂ s, (hφ₁m.const_mul a).add (hφ₂m.const_mul b),
      fun s ↦ ⟨by nlinarith [(hφ₁b s).1, (hφ₂b s).1], by nlinarith [(hφ₁b s).2, (hφ₂b s).2]⟩,
      ?_, ?_⟩
    · have hI := integral_add ((hint Q₁ φ₁ hφ₁m hφ₁b).const_mul a)
        ((hint Q₁ φ₂ hφ₂m hφ₂b).const_mul b)
      simp only [integral_const_mul, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hI ⊢; nlinarith
    · rw [show (fun s ↦ 1 - (a * φ₁ s + b * φ₂ s)) = fun s ↦ a * (1 - φ₁ s) + b * (1 - φ₂ s) by
          ext s; linarith, integral_add ((hint Q₂ _ (hφ₁m.const_sub 1) (h1b hφ₁b)).const_mul a)
          ((hint Q₂ _ (hφ₂m.const_sub 1) (h1b hφ₂b)).const_mul b),
        integral_const_mul, integral_const_mul]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  have hdisj : Disjoint (Set.Iio v ×ˢ Set.Iio v) K := Set.disjoint_left.mpr
    fun ⟨x, y⟩ ⟨hx, hy⟩ ⟨φ, hφm, hφb, h1, h2⟩ ↦
      ((hv φ hφm hφb).trans_lt (max_lt (h1.trans_lt hx) (h2.trans_lt hy))).false
  obtain ⟨f, u, hfU, hfK⟩ := geometric_hahn_banach_open
    ((convex_Iio v).prod (convex_Iio v)) (isOpen_Iio.prod isOpen_Iio) hK_conv hdisj
  let a : ℝ := f (1, 0); let b : ℝ := f (0, 1)
  have hf_eq : ∀ x y : ℝ, f (x, y) = a * x + b * y := fun x y ↦ by
    have hp : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by ext <;> simp
    rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp [a, b]; ring
  have hu_pos : 0 < u := by simpa [hf_eq] using hfU (0, 0) ⟨hv0, hv0⟩
  have hK0 : ∀ t : ℝ, 0 ≤ t → (t, 1) ∈ K := fun t ht ↦
    ⟨0, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp [ht], by simp⟩
  have hlin_nn : ∀ {c : ℝ} (d : ℝ), (∀ t : ℝ, 0 ≤ t → u ≤ c * t + d) → 0 ≤ c := fun d hc ↦ by
    by_contra hc'; push Not at hc'
    have h := hc (|d| / (-_)) (div_nonneg (abs_nonneg d) (neg_nonneg.mpr hc'.le))
    rw [div_neg, mul_neg, mul_div_cancel₀ _ hc'.ne] at h; linarith [le_abs_self d]
  have ha_nn : 0 ≤ a := hlin_nn b fun t ht ↦ by simpa [hf_eq] using hfK (t, 1) (hK0 t ht)
  have hb_nn : 0 ≤ b := hlin_nn a fun t ht ↦ by
    have h := hfK (1, t) ⟨1, measurable_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩, by simp, by simp [ht]⟩
    rw [hf_eq] at h; linarith
  have hab_pos : 0 < a + b := by have h := hfK (1, 1) (hK0 1 zero_le_one); rw [hf_eq] at h; linarith
  have hv_le : v * (a + b) ≤ u := by
    by_contra hlt; push Not at hlt; let t := (v + u / (a + b)) / 2
    have ht_lt : t < v := by rw [div_lt_iff₀ two_pos]; linarith [(div_lt_iff₀ hab_pos).mpr hlt]
    have h := hfU (t, t) ⟨ht_lt, ht_lt⟩; rw [hf_eq] at h
    have ht_eq : a * t + b * t = (v * (a + b) + u) / 2 := by dsimp [t]; field_simp [hab_pos.ne']
    linarith
  let q : ℝ := a / (a + b)
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha_nn hab_pos.le, (div_le_one hab_pos).mpr (by linarith)⟩
  have h1q : 1 - q = b / (a + b) := by dsimp [q]; field_simp [hab_pos.ne']; ring
  let μ : Measure S := Q₁ + Q₂
  have hQ₁ : Q₁ ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hQ₂ : Q₂ ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let E : Set S := {s : S | q * (Q₁.rnDeriv μ s).toReal ≤ (1 - q) * (Q₂.rnDeriv μ s).toReal}
  let φ : S → ℝ := E.indicator 1
  have hφm : Measurable φ := measurable_const.indicator (measurableSet_le
    (measurable_const.mul (Measure.measurable_rnDeriv Q₁ μ).ennreal_toReal)
    (measurable_const.mul (Measure.measurable_rnDeriv Q₂ μ).ennreal_toReal))
  have hφb : ∀ s, φ s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ by by_cases hs : s ∈ E <;> simp [φ, hs]
  have hu_le := hfK (∫ s, φ s ∂Q₁, ∫ s, (1 - φ s) ∂Q₂) ⟨φ, hφm, hφb, le_rfl, le_rfl⟩
  rw [hf_eq] at hu_le
  have hv_q : v ≤ q * ∫ s, φ s ∂Q₁ + (1 - q) * ∫ s, (1 - φ s) ∂Q₂ := by
    have hmul : (q * ∫ s, φ s ∂Q₁ + (1 - q) * ∫ s, (1 - φ s) ∂Q₂) * (a + b) =
        a * ∫ s, φ s ∂Q₁ + b * ∫ s, (1 - φ s) ∂Q₂ := by
      rw [h1q]; dsimp [q]; field_simp [hab_pos.ne']
    exact le_of_mul_le_mul_right ((hv_le.trans hu_le).trans_eq hmul.symm) hab_pos
  have hoverlap : q * ∫ s, φ s ∂Q₁ + (1 - q) * ∫ s, (1 - φ s) ∂Q₂ = bayesTestOverlap Q₁ Q₂ q := by
    have hp₁ := (integrable_toReal_rnDeriv_mul_iff hQ₁).mpr (hint Q₁ φ hφm hφb)
    have hp₂ := (integrable_toReal_rnDeriv_mul_iff hQ₂).mpr (hint Q₂ _ (hφm.const_sub 1) (h1b hφb))
    rw [bayesTestOverlap_eq_integral_min_rnDeriv Q₁ Q₂ hq_mem, ← integral_toReal_rnDeriv_mul hQ₁,
      ← integral_toReal_rnDeriv_mul hQ₂, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hp₁.const_mul _) (hp₂.const_mul _)]
    refine integral_congr_ae (ae_of_all μ fun s ↦ ?_); dsimp only
    by_cases hs : s ∈ E
    · simp only [φ, Set.indicator_of_mem hs, Pi.one_apply, mul_one, sub_self, mul_zero, add_zero]
      exact (min_eq_left hs).symm
    · simp only [φ, Set.indicator_of_notMem hs, mul_zero, sub_zero, mul_one, zero_add]
      exact (min_eq_right (le_of_not_ge hs)).symm
  exact (hv_q.trans_eq hoverlap).trans
    (le_csSup (bddAbove_bayesTestOverlap_Icc Q₁ Q₂) ⟨q, hq_mem, rfl⟩)
end BayesOverlap

private noncomputable def mixDiracKernel {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (w : Z → ℝ) (hw : Measurable w) {g₁ g₂ : Z → Y} (hg₁ : Measurable g₁)
    (hg₂ : Measurable g₂) : Kernel Z Y where
  toFun z := ENNReal.ofReal (1 - w z) • Measure.dirac (g₁ z) +
    ENNReal.ofReal (w z) • Measure.dirac (g₂ z)
  measurable' := Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    have heq : (fun z : Z ↦ (ENNReal.ofReal (1 - w z) • Measure.dirac (g₁ z) +
          ENNReal.ofReal (w z) • Measure.dirac (g₂ z)) A) = fun z : Z ↦ ENNReal.ofReal (1 - w z) *
        ((g₁ ⁻¹' A).indicator 1 z) + ENNReal.ofReal (w z) * ((g₂ ⁻¹' A).indicator 1 z) := by
      ext z; rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul, _root_.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]; rfl
    rw [heq]; exact (((hw.const_sub 1).ennreal_ofReal).mul
      (measurable_const.indicator (hg₁ hA))).add ((hw.ennreal_ofReal).mul
      (measurable_const.indicator (hg₂ hA)))

section TwoActionHelpers
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]

private noncomputable def twoActionLearner (φ : S → ℝ) (hφ : Measurable φ) {f₁ f₂ : X → Y}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) : Kernel (S × X) Y :=
  mixDiracKernel (fun p : S × X ↦ φ p.1) (hφ.comp measurable_fst)
    (hf₁.comp measurable_snd) (hf₂.comp measurable_snd)

private lemma isMarkovKernel_twoActionLearner (φ : S → ℝ) (hφ : Measurable φ)
    (hφ_icc : ∀ s, φ s ∈ Set.Icc (0 : ℝ) 1) {f₁ f₂ : X → Y} (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) : IsMarkovKernel (twoActionLearner φ hφ hf₁ hf₂) where
  isProbabilityMeasure p := ⟨by
    change (ENNReal.ofReal (1 - φ p.1) • Measure.dirac (f₁ p.2) +
      ENNReal.ofReal (φ p.1) • Measure.dirac (f₂ p.2)) Set.univ = 1
    rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ .univ, Measure.dirac_apply' _ .univ]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hφ_icc p.1).2) (hφ_icc p.1).1,
      sub_add_cancel, ENNReal.ofReal_one]⟩

private lemma learnerRisk_twoActionLearner_left [DiscreteMeasurableSpace Y] [Finite Y]
    (P : Measure X) (Q : Measure S) (φ : S → ℝ)
    (hφ : Measurable φ) (hφ_icc : ∀ s, φ s ∈ Set.Icc (0 : ℝ) 1) {f₁ f₂ : X → Y}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    learnerRisk P Q (twoActionLearner φ hφ hf₁ hf₂) f₁ = disagreement P f₁ f₂ * ∫ s, φ s ∂Q := by
  have hNe : MeasurableSet {x : X | f₁ x ≠ f₂ x} := measurableSet_ne_fun_discrete hf₁ hf₂
  have hsample : ∀ s : S, learnerSampleRisk P (twoActionLearner φ hφ hf₁ hf₂) f₁ s =
      φ s * disagreement P f₁ f₂ := fun s ↦ by
    rw [learnerSampleRisk_def, classifierKernelRisk_def, disagreement_def,
      ← integral_indicator_one hNe, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all P fun x ↦ ?_); dsimp only
    rw [sliceKernel_apply, Measure.real_def]
    change ((ENNReal.ofReal (1 - φ s) • Measure.dirac (f₁ x) +
      ENNReal.ofReal (φ s) • Measure.dirac (f₂ x)) {y : Y | y ≠ f₁ x}).toReal =
      φ s * {x' : X | f₁ x' ≠ f₂ x'}.indicator 1 x
    rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      indicator_of_notMem (fun h : f₁ x ≠ f₁ x ↦ h rfl), mul_zero, zero_add]
    by_cases hx : f₁ x ≠ f₂ x
    · rw [indicator_of_mem (hx.symm : f₂ x ∈ {y : Y | y ≠ f₁ x}),
        indicator_of_mem (hx : x ∈ {x' : X | f₁ x' ≠ f₂ x'}),
        Pi.one_apply, Pi.one_apply, mul_one, mul_one, ENNReal.toReal_ofReal (hφ_icc s).1]
    · push Not at hx; rw [indicator_of_notMem (fun h : f₂ x ≠ f₁ x ↦ h hx.symm),
        indicator_of_notMem (fun h : f₁ x ≠ f₂ x ↦ h hx), mul_zero, mul_zero, ENNReal.toReal_zero]
  rw [learnerRisk_def]; simp_rw [hsample, mul_comm _ (disagreement P f₁ f₂), integral_const_mul]

private lemma learnerRisk_twoActionLearner_right [DiscreteMeasurableSpace Y] [Finite Y]
    (P : Measure X) (Q : Measure S) (φ : S → ℝ)
    (hφ : Measurable φ) (hφ_icc : ∀ s, φ s ∈ Set.Icc (0 : ℝ) 1) {f₁ f₂ : X → Y}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) : learnerRisk P Q
      (twoActionLearner φ hφ hf₁ hf₂) f₂ = disagreement P f₁ f₂ * ∫ s, (1 - φ s) ∂Q := by
  have hswap : twoActionLearner φ hφ hf₁ hf₂ =
      twoActionLearner (fun s ↦ 1 - φ s) (hφ.const_sub 1) hf₂ hf₁ := by
    ext p A hA; dsimp [twoActionLearner, mixDiracKernel]; rw [sub_sub_cancel, add_comm]
  rw [hswap, learnerRisk_twoActionLearner_left P Q _ (hφ.const_sub 1)
    (fun s ↦ ⟨sub_nonneg.mpr (hφ_icc s).2, by linarith [(hφ_icc s).1]⟩) hf₂ hf₁,
    disagreement_comm P f₂ f₁]

private lemma bddBelow_twoPoint_image (P : Measure X) (Q₁ Q₂ : Measure S) (f₁ f₂ : X → Y) :
    BddBelow ((fun κ : {κ : Kernel (S × X) Y // IsMarkovKernel κ} ↦
      max (learnerRisk P Q₁ κ.1 f₁) (learnerRisk P Q₂ κ.1 f₂)) '' Set.univ) :=
  ⟨0, fun _ ⟨κ, _, hκ⟩ ↦ hκ ▸ (learnerRisk_nonneg P Q₁ κ.1 f₁).trans (le_max_left _ _)⟩
end TwoActionHelpers

section TightnessResults
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Data-independent randomized classifier flipping a fair coin between $f_1(x)$ and $f_2(x)$. -/
noncomputable def fairCoinClassifier {f₁ f₂ : X → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Kernel X Y where
  toFun x := ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (f₁ x) +
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (f₂ x)
  measurable' := (show (fun x : X ↦ ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (f₁ x) +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (f₂ x)) =
      mixDiracKernel (fun _ : X ↦ (1 / 2 : ℝ)) measurable_const hf₁ hf₂ by
    ext x A hA; dsimp [mixDiracKernel]; norm_num) ▸
    (mixDiracKernel (fun _ : X ↦ (1 / 2 : ℝ)) measurable_const hf₁ hf₂).measurable

/-- Evaluation of `fairCoinClassifier` at an input $x \in \mathcal{X}$. -/
@[simp, grind =] lemma fairCoinClassifier_apply {f₁ f₂ : X → Y} (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) (x : X) : fairCoinClassifier hf₁ hf₂ x =
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (f₁ x) +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (f₂ x) := by unfold fairCoinClassifier; rfl

instance instIsMarkovKernelFairCoinClassifier {f₁ f₂ : X → Y} (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) : IsMarkovKernel (fairCoinClassifier hf₁ hf₂) where
  isProbabilityMeasure x := ⟨by
    rw [fairCoinClassifier_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ .univ, Measure.dirac_apply' _ .univ]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

/-- Data-independent learner returning $f_1$ or $f_2$ with equal probability $1 / 2$. -/
noncomputable def fairCoinLearner {S : Type*} [MeasurableSpace S] {f₁ f₂ : X → Y}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) : Kernel (S × X) Y :=
  dataFreeLearner (fairCoinClassifier hf₁ hf₂)

/-- Definitional unfolding of `fairCoinLearner`. -/
lemma fairCoinLearner_def {S : Type*} [MeasurableSpace S] {f₁ f₂ : X → Y} (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) : fairCoinLearner (S := S) hf₁ hf₂ =
    dataFreeLearner (fairCoinClassifier hf₁ hf₂) := by unfold fairCoinLearner; rfl

instance instIsMarkovKernelFairCoinLearner {S : Type*} [MeasurableSpace S] {f₁ f₂ : X → Y}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    IsMarkovKernel (fairCoinLearner (S := S) hf₁ hf₂) := by rw [fairCoinLearner_def]; infer_instance

variable [DiscreteMeasurableSpace Y] [Finite Y]

/-- Under any sample probability law $Q$, `fairCoinLearner` has exact mediated risk
$d_P(f_1, f_2) / 2$ against both $f_1$ and $f_2$. -/
theorem learnerRisk_fairCoinLearner {S : Type*} [MeasurableSpace S] (P : Measure X)
    (Q : Measure S) [IsProbabilityMeasure Q] {f₁ f₂ : X → Y}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    learnerRisk P Q (fairCoinLearner hf₁ hf₂) f₁ = disagreement P f₁ f₂ / 2 ∧
      learnerRisk P Q (fairCoinLearner hf₁ hf₂) f₂ = disagreement P f₁ f₂ / 2 := by
  have heq : fairCoinLearner (S := S) hf₁ hf₂ =
      twoActionLearner (fun _ : S ↦ (1 / 2 : ℝ)) measurable_const hf₁ hf₂ := by
    ext p A hA; rw [fairCoinLearner_def, dataFreeLearner_apply, fairCoinClassifier_apply]
    dsimp [twoActionLearner, mixDiracKernel]; norm_num
  have hicc : ∀ _s : S, (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  rw [heq, learnerRisk_twoActionLearner_left P Q _ measurable_const hicc hf₁ hf₂,
    learnerRisk_twoActionLearner_right P Q _ measurable_const hicc hf₁ hf₂]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; exact ⟨by ring, by ring⟩

/-- **Exact minimax value of the two-point floor**. -/
theorem twoPointMinimaxRisk_eq_mul_sSup_bayesTestOverlap (P : Measure X) [IsProbabilityMeasure P]
    (P₁ P₂ : Measure (X × Y)) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f₁ f₂ : X → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (m : ℕ) :
    twoPointMinimaxRisk P P₁ P₂ f₁ f₂ m = disagreement P f₁ f₂ *
      sSup (bayesTestOverlap (Measure.pi fun _ : Fin m ↦ P₁)
        (Measure.pi fun _ : Fin m ↦ P₂) '' Set.Icc 0 1) := by
  let Q₁ : Measure (Fin m → X × Y) := Measure.pi fun _ : Fin m ↦ P₁
  let Q₂ : Measure (Fin m → X × Y) := Measure.pi fun _ : Fin m ↦ P₂
  have hle_test : ∀ (φ : (Fin m → X × Y) → ℝ) (hφ : Measurable φ),
      (∀ s, φ s ∈ Set.Icc (0 : ℝ) 1) → twoPointMinimaxRisk P P₁ P₂ f₁ f₂ m ≤
        disagreement P f₁ f₂ * max (∫ s, φ s ∂Q₁) (∫ s, (1 - φ s) ∂Q₂) := fun φ hφ hφb ↦ by
    rw [twoPointMinimaxRisk_def]
    refine (csInf_le (bddBelow_twoPoint_image P Q₁ Q₂ f₁ f₂)
      ⟨⟨twoActionLearner φ hφ hf₁ hf₂, isMarkovKernel_twoActionLearner φ hφ hφb hf₁ hf₂⟩,
        mem_univ _, rfl⟩).trans_eq ?_; dsimp only
    rw [learnerRisk_twoActionLearner_left P Q₁ φ hφ hφb hf₁ hf₂,
      learnerRisk_twoActionLearner_right P Q₂ φ hφ hφb hf₁ hf₂,
      mul_max_of_nonneg _ _ (disagreement_nonneg P f₁ f₂)]
  refine le_antisymm ?_ ?_
  · by_cases hD : disagreement P f₁ f₂ = 0
    · have h0 := hle_test 0 measurable_const fun _ ↦ ⟨le_rfl, zero_le_one⟩
      rw [hD, zero_mul] at h0 ⊢; exact h0
    · have hD_pos := lt_of_le_of_ne (disagreement_nonneg P f₁ f₂) (Ne.symm hD)
      rw [← div_le_iff₀' hD_pos]; exact le_sSup_bayesTestOverlap_of_forall_test Q₁ Q₂
        fun φ hφ hφb ↦ (div_le_iff₀' hD_pos).mpr (hle_test φ hφ hφb)
  · rw [twoPointMinimaxRisk_def]
    refine le_csInf ⟨_, ⟨⟨fairCoinLearner hf₁ hf₂, inferInstance⟩, mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨⟨hatH, _⟩, _, rfl⟩
    have hsmul_fin : ∀ (c : ℝ) (Q : Measure (Fin m → X × Y)) [IsFiniteMeasure Q],
        IsFiniteMeasure (ENNReal.ofReal c • Q) := fun c Q _ ↦ ⟨by
      rw [_root_.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Q _)⟩
    have hq_le : ∀ q ∈ Set.Icc (0 : ℝ) 1, disagreement P f₁ f₂ * bayesTestOverlap Q₁ Q₂ q ≤
        max (learnerRisk P Q₁ hatH f₁) (learnerRisk P Q₂ hatH f₂) := fun q hq ↦ by
      have := hsmul_fin q Q₁; have := hsmul_fin (1 - q) Q₂
      have h := disagreement_mul_inf_le_add_integral_sampleRisk P
        (ENNReal.ofReal q • Q₁) (ENNReal.ofReal (1 - q) • Q₂) hatH hf₁ hf₂
      rw [← bayesTestOverlap_def, integral_smul_measure, integral_smul_measure, smul_eq_mul,
        smul_eq_mul, ENNReal.toReal_ofReal hq.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2),
        ← learnerRisk_def, ← learnerRisk_def] at h
      nlinarith [le_max_left (learnerRisk P Q₁ hatH f₁) (learnerRisk P Q₂ hatH f₂),
        le_max_right (learnerRisk P Q₁ hatH f₁) (learnerRisk P Q₂ hatH f₂), hq.1, hq.2]
    by_cases hD : disagreement P f₁ f₂ = 0
    · rw [hD, zero_mul]; exact (learnerRisk_nonneg P Q₁ hatH f₁).trans (le_max_left _ _)
    · have hD_pos := lt_of_le_of_ne (disagreement_nonneg P f₁ f₂) (Ne.symm hD)
      rw [← le_div_iff₀' hD_pos]
      refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
      rintro _ ⟨q, hq, rfl⟩; exact (le_div_iff₀' hD_pos).mpr (hq_le q hq)

/-- **Total-variation sandwich for the two-point floor (Corollary B.1(c))**. -/
theorem twoPointMinimaxRisk_tv_sandwich (P : Measure X) [IsProbabilityMeasure P]
    (P₁ P₂ : Measure (X × Y)) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f₁ f₂ : X → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (m : ℕ) :
    (disagreement P f₁ f₂ / 2) *
        (1 - probTvDist (Measure.pi fun _ : Fin m ↦ P₁) (Measure.pi fun _ : Fin m ↦ P₂)) ≤
      twoPointMinimaxRisk P P₁ P₂ f₁ f₂ m ∧
      twoPointMinimaxRisk P P₁ P₂ f₁ f₂ m ≤
        disagreement P f₁ f₂ *
          (1 - probTvDist (Measure.pi fun _ : Fin m ↦ P₁) (Measure.pi fun _ : Fin m ↦ P₂)) := by
  let Q₁ : Measure (Fin m → X × Y) := Measure.pi fun _ : Fin m ↦ P₁
  let Q₂ : Measure (Fin m → X × Y) := Measure.pi fun _ : Fin m ↦ P₂
  have hsup_le : sSup (bayesTestOverlap Q₁ Q₂ '' Set.Icc 0 1) ≤ 1 - probTvDist Q₁ Q₂ :=
    csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
      fun _ ⟨_, hq, hqe⟩ ↦ hqe ▸ bayesTestOverlap_le_one_sub_probTvDist Q₁ Q₂ hq
  have hhalf_le : bayesTestOverlap Q₁ Q₂ (1 / 2) ≤ sSup (bayesTestOverlap Q₁ Q₂ '' Set.Icc 0 1) :=
    le_csSup (bddAbove_bayesTestOverlap_Icc Q₁ Q₂) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  rw [twoPointMinimaxRisk_eq_mul_sSup_bayesTestOverlap P P₁ P₂ hf₁ hf₂ m]
  refine ⟨?_, mul_le_mul_of_nonneg_left hsup_le (disagreement_nonneg P f₁ f₂)⟩
  have hmul := mul_le_mul_of_nonneg_left hhalf_le (disagreement_nonneg P f₁ f₂)
  rw [bayesTestOverlap_half Q₁ Q₂] at hmul; linarith

/-- **Blind tightness of the two-point floor (Corollary B.1(a))**. -/
theorem twoPointMinimaxRisk_eq_half_of_eq (P : Measure X) [IsProbabilityMeasure P]
    {P₁ P₂ : Measure (X × Y)} [IsProbabilityMeasure P₁] (hP : P₁ = P₂)
    {f₁ f₂ : X → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (m : ℕ) :
    twoPointMinimaxRisk P P₁ P₂ f₁ f₂ m = disagreement P f₁ f₂ / 2 ∧
      max (learnerRisk P (Measure.pi fun _ : Fin m ↦ P₁) (fairCoinLearner hf₁ hf₂) f₁)
        (learnerRisk P (Measure.pi fun _ : Fin m ↦ P₂) (fairCoinLearner hf₁ hf₂) f₂) =
        disagreement P f₁ f₂ / 2 := by
  subst hP; let Q : Measure (Fin m → X × Y) := Measure.pi fun _ : Fin m ↦ P₁
  have hfair := learnerRisk_fairCoinLearner P Q hf₁ hf₂
  have hmax_eq : max (learnerRisk P Q (fairCoinLearner hf₁ hf₂) f₁)
      (learnerRisk P Q (fairCoinLearner hf₁ hf₂) f₂) = disagreement P f₁ f₂ / 2 := by
    rw [hfair.1, hfair.2, max_self]
  refine ⟨le_antisymm ?_ (by simpa using (twoPointMinimaxRisk_tv_sandwich P P₁ P₁ hf₁ hf₂ m).1),
    hmax_eq⟩
  rw [twoPointMinimaxRisk_def]
  exact (csInf_le (bddBelow_twoPoint_image P Q Q f₁ f₂)
    ⟨⟨fairCoinLearner hf₁ hf₂, inferInstance⟩, mem_univ _, rfl⟩).trans_eq hmax_eq

/-- Oracle-channel specialization of `twoPointMinimaxRisk_eq_half_of_eq`. -/
theorem twoPointMinimaxRisk_oracle_unresolved {S_NL J_NL : Type*} [MeasurableSpace S_NL]
    [MeasurableSpace J_NL] (P : Measure X) [IsProbabilityMeasure P] (g₁ g₂ : Kernel (S_NL × X) J_NL)
    [IsMarkovKernel g₁] [IsMarkovKernel g₂] {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL)
    {f₁ f₂ : X → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hae : ∀ᵐ x ∂P, observedLabelKernel g₁ hρ fNL x = observedLabelKernel g₂ hρ fNL x) (m : ℕ) :
    twoPointMinimaxRisk P (oneExampleLaw P g₁ hρ fNL) (oneExampleLaw P g₂ hρ fNL) f₁ f₂ m =
      disagreement P f₁ f₂ / 2 :=
  (twoPointMinimaxRisk_eq_half_of_eq P (eq_oneExampleLaw_of_ae_eq P g₁ g₂ hρ fNL hae) hf₁ hf₂ m).1

/-- **Symmetric tightness of the two-point floor (Corollary B.1(b))**. -/
theorem twoPointMinimaxRisk_eq_le_cam_of_isMaxOn_half (P : Measure X) [IsProbabilityMeasure P]
    (P₁ P₂ : Measure (X × Y)) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f₁ f₂ : X → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (m : ℕ)
    (hmax : IsMaxOn (bayesTestOverlap (Measure.pi fun _ : Fin m ↦ P₁)
      (Measure.pi fun _ : Fin m ↦ P₂)) (Set.Icc 0 1) (1 / 2)) :
    twoPointMinimaxRisk P P₁ P₂ f₁ f₂ m = (disagreement P f₁ f₂ / 2) *
      (1 - probTvDist (Measure.pi fun _ : Fin m ↦ P₁) (Measure.pi fun _ : Fin m ↦ P₂)) := by
  let Q₁ : Measure (Fin m → X × Y) := Measure.pi fun _ : Fin m ↦ P₁
  let Q₂ : Measure (Fin m → X × Y) := Measure.pi fun _ : Fin m ↦ P₂
  have hsup : sSup (bayesTestOverlap Q₁ Q₂ '' Set.Icc 0 1) = bayesTestOverlap Q₁ Q₂ (1 / 2) :=
    le_antisymm
      (csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨_, hq, hqe⟩ ↦ hqe ▸ hmax hq)
      (le_csSup (bddAbove_bayesTestOverlap_Icc Q₁ Q₂) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
  rw [twoPointMinimaxRisk_eq_mul_sSup_bayesTestOverlap P P₁ P₂ hf₁ hf₂ m, hsup,
    bayesTestOverlap_half Q₁ Q₂]; ring
end TightnessResults
end TwoPointTightness

/-! ### Average oracle accuracy vs. localized unresolvedness -/

section LocalizedUnresolvedness
variable {X Y S_NL J_NL : Type*} [MeasurableSpace X] [MeasurableSpace S_NL] [MeasurableSpace J_NL]

/-- An oracle is $\gamma$-approximately correct against target $f$ when
$\epsilon_g \le 1 - 1 / |\mathcal{Y}| - \gamma$. -/
def IsGammaApproxCorrect [Fintype Y] (P : Measure X) (g : Kernel (S_NL × X) J_NL)
    (ρ : J_NL × X → Y) (fNL : S_NL) (f : X → Y) (γ : ℝ) : Prop :=
  oracleError P g ρ fNL f ≤ 1 - 1 / (Fintype.card Y : ℝ) - γ

/-- Definitional unfolding of `IsGammaApproxCorrect`. -/
lemma isGammaApproxCorrect_def [Fintype Y] (P : Measure X) (g : Kernel (S_NL × X) J_NL)
    (ρ : J_NL × X → Y) (fNL : S_NL) (f : X → Y) (γ : ℝ) : IsGammaApproxCorrect P g ρ fNL f γ =
      (oracleError P g ρ fNL f ≤ 1 - 1 / (Fintype.card Y : ℝ) - γ) := by
  unfold IsGammaApproxCorrect; rfl

/-- Equivalence characterization of `IsGammaApproxCorrect`. -/
@[simp, grind =] lemma isGammaApproxCorrect_iff [Fintype Y] {P : Measure X}
    {g : Kernel (S_NL × X) J_NL} {ρ : J_NL × X → Y} {fNL : S_NL} {f : X → Y} {γ : ℝ} :
    IsGammaApproxCorrect P g ρ fNL f γ ↔
      oracleError P g ρ fNL f ≤ 1 - 1 / (Fintype.card Y : ℝ) - γ := by rw [isGammaApproxCorrect_def]

/-- Binary-label characterization of `IsGammaApproxCorrect` ($|\mathcal{Y}| = 2$). -/
lemma isGammaApproxCorrect_iff_binary [Fintype Y] (hY : Fintype.card Y = 2) (P : Measure X)
    (g : Kernel (S_NL × X) J_NL) (ρ : J_NL × X → Y) (fNL : S_NL) (f : X → Y) (γ : ℝ) :
    IsGammaApproxCorrect P g ρ fNL f γ ↔ oracleError P g ρ fNL f ≤ 1 / 2 - γ := by
  rw [isGammaApproxCorrect_iff, hY]; norm_num

variable [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

/-- Representation of `oracleError` as the input-averaged risk of `observedLabelKernel`. -/
theorem oracleError_eq_classifierKernelRisk [Finite Y] (P : Measure X) [IsProbabilityMeasure P]
    (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g] {ρ : J_NL × X → Y} (hρ : Measurable ρ)
    (fNL : S_NL) {f : X → Y} (hf : Measurable f) :
    oracleError P g ρ fNL f = classifierKernelRisk P (observedLabelKernel g hρ fNL) f := by
  have hset : MeasurableSet {q : X × Y | q.2 ≠ f q.1} :=
    measurableSet_ne_fun_discrete measurable_snd (hf.comp measurable_fst)
  rw [oracleError_eq_oneExampleLaw P g hρ fNL hf, oneExampleLaw_def, Measure.real_def,
    Measure.compProd_apply hset, classifierKernelRisk_def,
    ← integral_toReal (Kernel.measurable_kernel_prodMk_left hset).aemeasurable
      (ae_of_all P fun x ↦ measure_lt_top (observedLabelKernel g hρ fNL x) _)]
  rfl

/-- **Localized-unresolvedness decomposition (Remark B.2)**. -/
theorem oracleError_localized_unresolved [Finite Y] (P : Measure X) [IsProbabilityMeasure P]
    (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g] {ρ : J_NL × X → Y} (hρ : Measurable ρ)
    (fNL : S_NL) {f₁ f₂ : X → Y} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hB : ∀ x ∈ {x : X | f₁ x ≠ f₂ x},
      (observedLabelKernel g hρ fNL x).real {y : Y | y ≠ f₁ x} = 1 / 2)
    {εOff : ℝ} (hOff : ∫ x in {x : X | f₁ x ≠ f₂ x}ᶜ,
      (observedLabelKernel g hρ fNL x).real {y : Y | y ≠ f₁ x} ∂P =
      (1 - disagreement P f₁ f₂) * εOff) :
    oracleError P g ρ fNL f₁ = disagreement P f₁ f₂ / 2 + (1 - disagreement P f₁ f₂) * εOff := by
  cases nonempty_fintype Y; let B : Set X := {x : X | f₁ x ≠ f₂ x}
  have hBm : MeasurableSet B := measurableSet_ne_fun_discrete hf₁ hf₂
  let err : X → ℝ := fun x ↦ (observedLabelKernel g hρ fNL x).real {y : Y | y ≠ f₁ x}
  have herr_m : Measurable err := by
    rw [show err = fun x ↦ ∑ y : Y, ({x' : X | f₁ x' = y}).indicator
        (fun x' ↦ (observedLabelKernel g hρ fNL x').real ({y}ᶜ)) x by
      ext x; rw [Finset.sum_eq_single (f₁ x)]
      · rw [Set.indicator_of_mem (rfl : x ∈ {x' : X | f₁ x' = f₁ x})]; rfl
      · intro y _ hy
        rw [Set.indicator_of_notMem (show x ∉ {x' : X | f₁ x' = y} from fun h ↦ hy h.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h]
    exact Finset.measurable_sum Finset.univ fun y _ ↦
      (((observedLabelKernel g hρ fNL).measurable_coe (MeasurableSet.singleton y).compl
        ).ennreal_toReal).indicator (hf₁ (MeasurableSet.singleton y))
  have herr_int : Integrable err P := Integrable.of_bound herr_m.aestronglyMeasurable 1
    (ae_of_all P fun x ↦ (Real.norm_of_nonneg measureReal_nonneg).symm ▸
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  rw [oracleError_eq_classifierKernelRisk P g hρ fNL hf₁, classifierKernelRisk_def,
    ← integral_add_compl hBm herr_int]
  have hOn : ∫ x in B, err x ∂P = disagreement P f₁ f₂ / 2 := by
    rw [setIntegral_congr_fun hBm fun x hx ↦ hB x hx, setIntegral_const, smul_eq_mul,
      disagreement_def]; change P.real B * (1 / 2) = P.real B / 2; ring
  change ∫ x in B, err x ∂P + ∫ x in Bᶜ, err x ∂P = _; rw [hOn, hOff]

/-- **Binary $\gamma$-approximate correctness under localized unresolvedness (Remark B.2)**. -/
theorem isGammaApproxCorrect_localized_unresolved_iff [Fintype Y] (hY : Fintype.card Y = 2)
    (P : Measure X) [IsProbabilityMeasure P] (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) {f₁ f₂ : X → Y} (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) (hB : ∀ x ∈ {x : X | f₁ x ≠ f₂ x},
      (observedLabelKernel g hρ fNL x).real {y : Y | y ≠ f₁ x} = 1 / 2)
    {εOff : ℝ} (hOff : ∫ x in {x : X | f₁ x ≠ f₂ x}ᶜ,
      (observedLabelKernel g hρ fNL x).real {y : Y | y ≠ f₁ x} ∂P =
      (1 - disagreement P f₁ f₂) * εOff) (γ : ℝ) :
    IsGammaApproxCorrect P g ρ fNL f₁ γ ↔
      disagreement P f₁ f₂ / 2 + (1 - disagreement P f₁ f₂) * εOff ≤ 1 / 2 - γ := by
  rw [isGammaApproxCorrect_iff_binary hY,
    oracleError_localized_unresolved P g hρ fNL hf₁ hf₂ hB hOff]
end LocalizedUnresolvedness
end Papers.arxiv_2607_08961
end
