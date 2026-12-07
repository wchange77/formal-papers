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

public import Papers.arxiv_2607_08961.ExactMinimax
public import Papers.arxiv_2607_08961.SemanticFloor

/-!
# Exposed-Probability Finite-Sample Certificates for NL-PAC

This module formalizes the finite-sample blind-channel certificates when exact model decoding
probabilities (and hence the admissible sets $A_\tau(x)$) are directly observed:

1. **Empirical audit statistics and joint certificate**: `empOverlapStat` ($\widehat D^\star$),
   `empMultiplicityStat` ($\widehat V^\star$), `empDisagreeStat` ($\widehat D_{ab}$),
   `certifiedDisagreeFloor` ($D_{L,ab}$), and `jointExactValueCertificate` ($C_{\mathrm{joint}}$).
2. **Master ambiguity statistic & zero-overlap regime**: two-sided Hoeffding bound and
   simultaneous diameter confidence band (`master_statistic`, `master_statistic_oracle`), plus the
   zero-overlap characterization (`zero_overlap_regime`,
   `pairwise_obstruction_le_of_master_statistic`).
3. **Pairwise, finite-family, and end-to-end certificates**: `floor_certificate_population`,
   `floor_certificate_empirical`, `finite_candidate_floor`, `end_to_end_certificate`,
   `end_to_end_certificate_oracle`, and `deployed_interval_empirical`.
4. **Exact minimax-value certificate**: `vstar_certificate` certifying $V^\star_\tau \ge
   C_{\mathrm{joint}}$ and $R_m(\mathcal{F}_{\tau,\zeta}) \ge C_{\mathrm{joint}}$, with branch
   comparison lemmas.

## Main declarations

- `Papers.arxiv_2607_08961.empOverlapStat`, `Papers.arxiv_2607_08961.empMultiplicityStat`,
  `Papers.arxiv_2607_08961.empDisagreeStat`, `Papers.arxiv_2607_08961.certifiedDisagreeFloor`,
  `Papers.arxiv_2607_08961.jointExactValueCertificate`.
- `Papers.arxiv_2607_08961.master_statistic`,
  `Papers.arxiv_2607_08961.master_statistic_oracle`,
  `Papers.arxiv_2607_08961.zero_overlap_regime`.
- `Papers.arxiv_2607_08961.floor_certificate_population`,
  `Papers.arxiv_2607_08961.floor_certificate_empirical`,
  `Papers.arxiv_2607_08961.finite_candidate_floor`.
- `Papers.arxiv_2607_08961.end_to_end_certificate`,
  `Papers.arxiv_2607_08961.end_to_end_certificate_oracle`,
  `Papers.arxiv_2607_08961.deployed_interval_population`,
  `Papers.arxiv_2607_08961.deployed_interval_empirical`,
  `Papers.arxiv_2607_08961.vstar_certificate`,
  `Papers.arxiv_2607_08961.half_overlapFloor_lt_vstarBranch_iff`.

## Source correspondence

Corresponds to Section 4.1, Section 4.2, Section 4.4, Section 4.5, Appendix B.2, and Appendix
B.4 of `arXiv:2607.08961v1`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_08961

variable {X Y S_NL J_NL : Type*}

private lemma probReal_le_one_exp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} : μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma measurableSet_ne_pair_discrete [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Finite Y] {f₁ f₂ : X → Y} (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) : MeasurableSet {x : X | f₁ x ≠ f₂ x} := by
  cases nonempty_fintype Y
  have hu : {x : X | f₁ x = f₂ x} = ⋃ y : Y, {x : X | f₁ x = y} ∩ {x : X | f₂ x = y} := by
    ext x; simp [eq_comm]
  have hEq : MeasurableSet {x : X | f₁ x = f₂ x} := hu ▸ MeasurableSet.iUnion fun y ↦
    (hf₁ (MeasurableSet.singleton y)).inter (hf₂ (MeasurableSet.singleton y))
  simpa [Set.compl_ofPred] using hEq.compl

private lemma half_posPart_sub_dist_le (D Dhat eps : ℝ) (hD0 : 0 ≤ D)
    (habs : |Dhat - D| ≤ eps) : |max (Dhat - eps) 0 / 2 - D / 2| ≤ eps := by
  have heps : 0 ≤ eps := (abs_nonneg _).trans habs
  have h1 : D - eps ≤ Dhat := (abs_sub_le_iff.mp habs).2 |> fun h ↦ by linarith
  have h2 : Dhat ≤ D + eps := (abs_sub_le_iff.mp habs).1 |> fun h ↦ by linarith
  rw [abs_le]
  rcases le_total (Dhat - eps) 0 with hle | hge
  · rw [max_eq_right hle, zero_div, zero_sub]
    constructor <;> linarith
  · rw [max_eq_left hge]
    constructor <;> linarith

/-! ### Empirical audit statistics and joint exact-value certificate -/

section AuditStatistics

/-- Empirical admissible-overlap statistic
$\widehat D^\star := \frac{1}{N} \sum_{i=1}^N \mathbf{1}\{|A_\tau(z_i)| \ge 2\}$. -/
noncomputable def empOverlapStat [Fintype Y] {N : ℕ} (π : Y → X → ℝ) (τ : ℝ)
    (z : Fin N → X) : ℝ :=
  empMean (fun x : X ↦ if 2 ≤ (admissibleSet π τ x).card then (1 : ℝ) else 0) z

/-- Definitional unfolding of `empOverlapStat`. -/
lemma empOverlapStat_def [Fintype Y] {N : ℕ} (π : Y → X → ℝ) (τ : ℝ) (z : Fin N → X) :
    empOverlapStat π τ z =
      empMean (fun x : X ↦ if 2 ≤ (admissibleSet π τ x).card then (1 : ℝ) else 0) z := by
  unfold empOverlapStat; rfl

/-- Measurability of `empOverlapStat` under `IsAdmissibilityMeasurable π`. -/
lemma measurable_empOverlapStat [MeasurableSpace X] [Fintype Y] {N : ℕ}
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ) :
    Measurable (empOverlapStat (N := N) π τ) := by
  classical
  have hm : Measurable (fun x : X ↦ if 2 ≤ (admissibleSet π τ x).card then (1 : ℝ) else 0) := by
    have heq : (fun x : X ↦ if 2 ≤ (admissibleSet π τ x).card then (1 : ℝ) else 0) =
        {x : X | 2 ≤ (admissibleSet π τ x).card}.indicator (1 : X → ℝ) := by
      ext x; by_cases hx : 2 ≤ (admissibleSet π τ x).card <;> simp [hx]
    rw [heq]
    exact measurable_const.indicator (measurableSet_admissibleSet_prop hπ τ fun A ↦ 2 ≤ A.card)
  exact measurable_empMean hm

/-- Empirical admissible-multiplicity statistic
$\widehat V^\star := \frac{1}{N} \sum_{i=1}^N \phi(A_\tau(z_i))$. -/
noncomputable def empMultiplicityStat [Fintype Y] {N : ℕ} (π : Y → X → ℝ) (τ : ℝ)
    (z : Fin N → X) : ℝ :=
  empMean (fun x : X ↦ multiplicityScore (admissibleSet π τ x)) z

/-- Definitional unfolding of `empMultiplicityStat`. -/
lemma empMultiplicityStat_def [Fintype Y] {N : ℕ} (π : Y → X → ℝ) (τ : ℝ) (z : Fin N → X) :
    empMultiplicityStat π τ z =
      empMean (fun x : X ↦ multiplicityScore (admissibleSet π τ x)) z := by
  unfold empMultiplicityStat; rfl

/-- Measurability of `empMultiplicityStat` under `IsAdmissibilityMeasurable π`. -/
lemma measurable_empMultiplicityStat [MeasurableSpace X] [Fintype Y] {N : ℕ}
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ) :
    Measurable (empMultiplicityStat (N := N) π τ) :=
  measurable_empMean (measurable_multiplicityScore_admissibleSet hπ τ)

/-- Empirical pairwise disagreement statistic
$\widehat D_{ab} := \frac{1}{N} \sum_{i=1}^N \mathbf{1}\{f_a(z_i) \neq f_b(z_i)\}$. -/
noncomputable def empDisagreeStat {N : ℕ} (f₁ f₂ : X → Y) (z : Fin N → X) : ℝ :=
  empMean (fun x : X ↦ @ite ℝ (f₁ x ≠ f₂ x) (Classical.propDecidable _) 1 0) z

/-- Definitional unfolding of `empDisagreeStat`. -/
lemma empDisagreeStat_def {N : ℕ} (f₁ f₂ : X → Y) (z : Fin N → X) : empDisagreeStat f₁ f₂ z =
    empMean (fun x : X ↦ @ite ℝ (f₁ x ≠ f₂ x) (Classical.propDecidable _) 1 0) z := by
  unfold empDisagreeStat; rfl

/-- Measurability of `empDisagreeStat` for measurable labelings. -/
lemma measurable_empDisagreeStat [MeasurableSpace X] [MeasurableSpace Y]
    [DiscreteMeasurableSpace Y] [Finite Y] {N : ℕ} {f₁ f₂ : X → Y}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (empDisagreeStat (N := N) f₁ f₂) := by
  classical
  have hm : Measurable (fun x : X ↦ @ite ℝ (f₁ x ≠ f₂ x) (Classical.propDecidable _) 1 0) := by
    have heq : (fun x : X ↦ @ite ℝ (f₁ x ≠ f₂ x) (Classical.propDecidable _) 1 0) =
        {x : X | f₁ x ≠ f₂ x}.indicator (1 : X → ℝ) := by
      ext x; by_cases hx : f₁ x ≠ f₂ x <;> simp [hx]
    rw [heq]; exact measurable_const.indicator (measurableSet_ne_pair_discrete hf₁ hf₂)
  exact measurable_empMean hm

/-- Positive-part empirical lower bound $D_{L,ab} := (\widehat D_{ab} - r)_+$. -/
noncomputable def certifiedDisagreeFloor (dHat r : ℝ) : ℝ := max (dHat - r) 0

/-- Definitional unfolding of `certifiedDisagreeFloor`. -/
lemma certifiedDisagreeFloor_def (dHat r : ℝ) :
    certifiedDisagreeFloor dHat r = max (dHat - r) 0 := by unfold certifiedDisagreeFloor; rfl

/-- `certifiedDisagreeFloor` is nonnegative. -/
lemma certifiedDisagreeFloor_nonneg (dHat r : ℝ) : 0 ≤ certifiedDisagreeFloor dHat r :=
  le_max_right _ _

/-- Joint exact-value certificate
$C_{\mathrm{joint}} := \max\{(\widehat V^\star - (1 - 1/C)\varepsilon_N)_+,
\frac{1}{2}(\widehat D^\star - \varepsilon_N)_+\}$ with $C = |\mathcal{Y}|$. -/
noncomputable def jointExactValueCertificate (Y : Type*) [Fintype Y]
    (vHat dHat eps : ℝ) : ℝ :=
  max (max (vHat - (1 - 1 / (Fintype.card Y : ℝ)) * eps) 0)
    ((1 / 2 : ℝ) * max (dHat - eps) 0)

/-- Definitional unfolding of `jointExactValueCertificate`. -/
lemma jointExactValueCertificate_def (Y : Type*) [Fintype Y] (vHat dHat eps : ℝ) :
    jointExactValueCertificate Y vHat dHat eps =
      max (max (vHat - (1 - 1 / (Fintype.card Y : ℝ)) * eps) 0)
        ((1 / 2 : ℝ) * max (dHat - eps) 0) := by
  unfold jointExactValueCertificate; rfl

/-- `jointExactValueCertificate` is nonnegative. -/
lemma jointExactValueCertificate_nonneg (Y : Type*) [Fintype Y] (vHat dHat eps : ℝ) :
    0 ≤ jointExactValueCertificate Y vHat dHat eps := by
  rw [jointExactValueCertificate_def]
  exact (le_max_right _ _).trans (le_max_left _ _)

/-- The overlap-floor branch never exceeds `jointExactValueCertificate`. -/
theorem half_overlapFloor_le_jointExactValueCertificate (Y : Type*) [Fintype Y]
    (vHat dHat eps : ℝ) :
    (1 / 2 : ℝ) * max (dHat - eps) 0 ≤ jointExactValueCertificate Y vHat dHat eps := by
  rw [jointExactValueCertificate_def]; exact le_max_right _ _

/-- Unclipped branch comparison: when neither branch is clipped at zero, the multiplicity branch
strictly improves on the overlap branch iff
$\widehat V^\star - \frac{1}{2}\widehat D^\star > (\frac{1}{2} - \frac{1}{C})\varepsilon_N$. -/
theorem half_overlapFloor_lt_vstarBranch_iff (Y : Type*) [Fintype Y]
    {vHat dHat eps : ℝ} (hv : 0 ≤ vHat - (1 - 1 / (Fintype.card Y : ℝ)) * eps)
    (hd : 0 ≤ dHat - eps) :
    (1 / 2 : ℝ) * max (dHat - eps) 0 <
        max (vHat - (1 - 1 / (Fintype.card Y : ℝ)) * eps) 0 ↔
      (1 / 2 - 1 / (Fintype.card Y : ℝ)) * eps < vHat - (1 / 2 : ℝ) * dHat := by
  rw [max_eq_left hv, max_eq_left hd]; constructor <;> intro h <;> linarith

end AuditStatistics

/-! ### Master ambiguity statistic and zero-overlap regime -/

section MasterStatistic

variable [MeasurableSpace X] [Fintype Y]

/-- Two-sided Hoeffding concentration for the empirical overlap mass $\widehat D^\star$:
$\Pr[|\widehat D^\star - D^\star_\tau| \le \varepsilon_N] \ge 1 - \delta$. -/
theorem master_statistic_hoeffding (P : Measure X) [IsProbabilityMeasure P]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z : Fin N → X | |empOverlapStat π τ z - overlapMass P π τ| ≤ hoeffdingRadius δ N} := by
  classical
  let g : X → ℝ := fun x ↦ if 2 ≤ (admissibleSet π τ x).card then 1 else 0
  have hBm : MeasurableSet {x : X | 2 ≤ (admissibleSet π τ x).card} :=
    measurableSet_admissibleSet_prop hπ τ fun A ↦ 2 ≤ A.card
  have hg_eq : g = {x : X | 2 ≤ (admissibleSet π τ x).card}.indicator (1 : X → ℝ) := by
    ext x; by_cases hx : 2 ≤ (admissibleSet π τ x).card <;> simp [g, hx]
  have hgm : Measurable g := hg_eq ▸ measurable_const.indicator hBm
  have hgb : ∀ x, g x ∈ Set.Icc 0 (1 : ℝ) := fun x ↦ by
    dsimp [g]; split_ifs <;> norm_num
  have hint : ∫ x, g x ∂P = overlapMass P π τ := by
    rw [hg_eq, integral_indicator_one hBm, overlapMass_def]
  have hhoeff := iid_hoeffding_abs_le_radius P hN hδ0 hδ1 zero_le_one hgm hgb
  simpa only [one_mul, hint, empOverlapStat_def] using hhoeff

/-- **Master ambiguity statistic**: on a single event of
probability at least $1 - \delta$, $\widehat D^\star$ lies within $\varepsilon_N$ of $D^\star_\tau$,
the model-admissible diameter lies in
$[(\widehat D^\star - \varepsilon_N)_+, \min\{1, \widehat D^\star + \varepsilon_N + 2\zeta\}]$,
and under target-blind supervision half the lower endpoint is a uniform-in-$m$ minimax floor
witnessed by the maximal-spread pair. -/
theorem master_statistic [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [LinearOrder Y]
    [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P] (oneLaw : (X → Y) → Measure (X × Y))
    [∀ f, IsProbabilityMeasure (oneLaw f)] {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ) {ζ : ℝ} (hζ : 0 < ζ)
    (hblind : IsTargetBlindOn oneLaw {maximalSpreadPlus π τ, maximalSpreadMinus π τ})
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z : Fin N → X |
        |empOverlapStat π τ z - overlapMass P π τ| ≤ hoeffdingRadius δ N ∧
        admissibilityDiameter P π τ ζ ∈ Set.Icc
          (max (empOverlapStat π τ z - hoeffdingRadius δ N) 0)
          (min 1 (empOverlapStat π τ z + hoeffdingRadius δ N + 2 * ζ)) ∧
        ∀ (m : ℕ) (hatH : Kernel ((Fin m → X × Y) × X) Y), IsMarkovKernel hatH →
          max (empOverlapStat π τ z - hoeffdingRadius δ N) 0 / 2 ≤
            twoPointMinimaxRisk P (oneLaw (maximalSpreadPlus π τ))
              (oneLaw (maximalSpreadMinus π τ))
              (maximalSpreadPlus π τ) (maximalSpreadMinus π τ) m ∧
          max (empOverlapStat π τ z - hoeffdingRadius δ N) 0 / 2 ≤
            max (learnerRisk P (Measure.pi fun _ ↦ oneLaw (maximalSpreadPlus π τ)) hatH
                  (maximalSpreadPlus π τ))
                (learnerRisk P (Measure.pi fun _ ↦ oneLaw (maximalSpreadMinus π τ)) hatH
                  (maximalSpreadMinus π τ))} := by
  refine (master_statistic_hoeffding P hπ τ hN hδ0 hδ1).trans (measureReal_mono fun z hz ↦ ?_)
  have habs : |empOverlapStat π τ z - overlapMass P π τ| ≤ hoeffdingRadius δ N :=
    Set.mem_ofPred_eq.mp hz
  have hlow : empOverlapStat π τ z - hoeffdingRadius δ N ≤ overlapMass P π τ :=
    by linarith [(abs_sub_le_iff.mp habs).1]
  have hup : overlapMass P π τ ≤ empOverlapStat π τ z + hoeffdingRadius δ N :=
    by linarith [(abs_sub_le_iff.mp habs).2]
  have hbr := admissibilityDiameter_bracket P hπ hne hζ
  have hmax_le : max (empOverlapStat π τ z - hoeffdingRadius δ N) 0 ≤ overlapMass P π τ :=
    max_le hlow (overlapMass_nonneg P π τ)
  have hdiam_Icc : admissibilityDiameter P π τ ζ ∈ Set.Icc
      (max (empOverlapStat π τ z - hoeffdingRadius δ N) 0)
      (min 1 (empOverlapStat π τ z + hoeffdingRadius δ N + 2 * ζ)) :=
    ⟨hmax_le.trans hbr.1, le_min (admissibilityDiameter_le_one P π τ ζ) (by linarith [hbr.2])⟩
  have heqLaw : oneLaw (maximalSpreadPlus π τ) = oneLaw (maximalSpreadMinus π τ) :=
    (isTargetBlindOn_iff.mp hblind) _ (Set.mem_insert _ _) _ (Set.mem_insert_of_mem _ rfl)
  have hmp := measurable_maximalSpreadPlus hπ τ
  have hmm := measurable_maximalSpreadMinus hπ τ
  have hdisj : overlapMass P π τ =
      disagreement P (maximalSpreadPlus π τ) (maximalSpreadMinus π τ) :=
    (disagreement_maximalSpread_eq P π τ).2.symm
  refine ⟨habs, hdiam_Icc, fun m hatH _ ↦ ⟨?_, ?_⟩⟩
  · rw [twoPointMinimaxRisk_eq_half_of_eq P heqLaw hmp hmm m |>.1, ← hdisj]
    exact div_le_div_of_nonneg_right hmax_le zero_le_two
  · have hQ : (Measure.pi fun _ : Fin m ↦ oneLaw (maximalSpreadPlus π τ)) =
        (Measure.pi fun _ : Fin m ↦ oneLaw (maximalSpreadMinus π τ)) := by rw [heqLaw]
    have hfloor := disagreement_div_two_le_max_learnerRisk P hQ hatH hmp hmm
    rw [← hdisj] at hfloor
    exact (div_le_div_of_nonneg_right hmax_le zero_le_two).trans hfloor

/-- Fixed-description base-channel specialization of `master_statistic`. -/
theorem master_statistic_oracle [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [LinearOrder Y]
    [Nonempty Y] [MeasurableSpace S_NL] [MeasurableSpace J_NL] (P : Measure X)
    [IsProbabilityMeasure P] (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g]
    {ρ : J_NL × X → Y} (hρ : Measurable ρ) (fNL : S_NL) {π : Y → X → ℝ}
    (hπ : IsAdmissibilityMeasurable π) {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ)
    {ζ : ℝ} (hζ : 0 < ζ) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z : Fin N → X |
        |empOverlapStat π τ z - overlapMass P π τ| ≤ hoeffdingRadius δ N ∧
        admissibilityDiameter P π τ ζ ∈ Set.Icc
          (max (empOverlapStat π τ z - hoeffdingRadius δ N) 0)
          (min 1 (empOverlapStat π τ z + hoeffdingRadius δ N + 2 * ζ)) ∧
        ∀ (m : ℕ) (hatH : Kernel ((Fin m → X × Y) × X) Y), IsMarkovKernel hatH →
          max (empOverlapStat π τ z - hoeffdingRadius δ N) 0 / 2 ≤
            twoPointMinimaxRisk P (oneExampleLaw P g hρ fNL) (oneExampleLaw P g hρ fNL)
              (maximalSpreadPlus π τ) (maximalSpreadMinus π τ) m ∧
          max (empOverlapStat π τ z - hoeffdingRadius δ N) 0 / 2 ≤
            max (learnerRisk P (oracleSampleLaw P g hρ fNL m) hatH (maximalSpreadPlus π τ))
                (learnerRisk P (oracleSampleLaw P g hρ fNL m) hatH (maximalSpreadMinus π τ))} :=
  master_statistic P (fun _ ↦ oneExampleLaw P g hρ fNL) hπ hne hζ
    (isTargetBlindOn_iff.mpr fun _ _ _ _ ↦ rfl) hN hδ0 hδ1

/-- **Zero-overlap regime**: characterization of $D^\star_\tau = 0$
and $D^\star_\tau > 0$ at resolution $2\zeta$. -/
theorem zero_overlap_regime [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Nonempty Y]
    (P : Measure X) [IsProbabilityMeasure P] {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ) {ζ : ℝ} (hζ : 0 < ζ) :
    (overlapMass P π τ = 0 →
      classDiameter P (admissibleCore P π τ) = 0 ∧ admissibilityDiameter P π τ ζ ≤ 2 * ζ) ∧
    (2 * ζ < admissibilityDiameter P π τ ζ →
      0 < admissibilityDiameter P π τ ζ - 2 * ζ ∧
        admissibilityDiameter P π τ ζ - 2 * ζ ≤ overlapMass P π τ) := by
  have hcore := classDiameter_admissibleCore_eq P hπ hne
  have hbr := admissibilityDiameter_bracket P hπ hne hζ
  exact ⟨fun h0 ↦ ⟨hcore.trans h0, by linarith [hbr.2]⟩,
    fun hgt ↦ ⟨by linarith, by linarith [hbr.2]⟩⟩

/-- Simultaneous finite-sample upper bound on every pairwise $D/2$ obstruction in
$\mathcal{F}_{\tau,\zeta}$: with probability at least $1 - \delta$,
every $f_1, f_2 \in \mathcal{F}_{\tau,\zeta}$ satisfies
$d_P(f_1, f_2)/2 \le \zeta + \frac{1}{2}(\widehat D^\star + \varepsilon_N)$. -/
theorem pairwise_obstruction_le_of_master_statistic [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P] {π : Y → X → ℝ}
    (hπ : IsAdmissibilityMeasurable π) {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ)
    {ζ : ℝ} (hζ : 0 < ζ) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z : Fin N → X | ∀ f₁ ∈ admissibilityClass P π τ ζ, ∀ f₂ ∈ admissibilityClass P π τ ζ,
        disagreement P f₁ f₂ / 2 ≤ ζ + (empOverlapStat π τ z + hoeffdingRadius δ N) / 2} := by
  refine (master_statistic_hoeffding P hπ τ hN hδ0 hδ1).trans (measureReal_mono fun z hz ↦ ?_)
  have habs : |empOverlapStat π τ z - overlapMass P π τ| ≤ hoeffdingRadius δ N :=
    Set.mem_ofPred_eq.mp hz
  have hup : overlapMass P π τ ≤ empOverlapStat π τ z + hoeffdingRadius δ N := by
    linarith [(abs_sub_le_iff.mp habs).2]
  have hbr := (admissibilityDiameter_bracket P hπ hne hζ).2
  intro f₁ hf₁ f₂ hf₂
  have hdis := disagreement_le_classDiameter P hf₁ hf₂
  rw [← admissibilityDiameter_def] at hdis
  linarith

end MasterStatistic

/-! ### Pairwise, finite-family, and end-to-end overlap certificates -/

section PairwiseAndEndToEndCertificates

variable [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

/-- **Population pairwise blind-channel floor (`\label{thm:floor_certificate}` (a))**: when the
supervision channel is target-blind on a measurable pair
$\{f_1, f_2\}$, the worst-case learner risk is at least $d_P(f_1, f_2)/2$ uniformly in $m$. -/
theorem floor_certificate_population [Finite Y] (P : Measure X)
    [IsProbabilityMeasure P] (oneLaw : (X → Y) → Measure (X × Y))
    [∀ f, IsProbabilityMeasure (oneLaw f)] {f₁ f₂ : X → Y} (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) (hblind : oneLaw f₁ = oneLaw f₂) (m : ℕ) :
    (∀ (hatH : Kernel ((Fin m → X × Y) × X) Y), IsMarkovKernel hatH →
      disagreement P f₁ f₂ / 2 ≤
        max (learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw f₁) hatH f₁)
            (learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw f₂) hatH f₂)) ∧
    disagreement P f₁ f₂ / 2 ≤ minimaxSampleRisk P oneLaw {f₁, f₂} m := by
  refine ⟨fun hatH _ ↦ disagreement_div_two_le_max_learnerRisk P
      (by simp only [hblind]) hatH hf₁ hf₂, ?_⟩
  rw [← twoPointMinimaxRisk_eq_minimaxSampleRisk P (oneLaw f₁) (oneLaw f₂) f₁ f₂ m oneLaw rfl rfl,
    (twoPointMinimaxRisk_eq_half_of_eq P hblind hf₁ hf₂ m).1]

/-- **Empirical pairwise blind-channel floor (`\label{thm:floor_certificate}` (b))**: with
probability at least $1 - \delta$ over an independent $N$-sample from $P$,
$D_{L,12} \le d_P(f_1, f_2)$ and every learner incurs worst-case risk at least $D_{L,12}/2$ for
every $m$. -/
theorem floor_certificate_empirical [Finite Y] (P : Measure X)
    [IsProbabilityMeasure P] (oneLaw : (X → Y) → Measure (X × Y))
    [∀ f, IsProbabilityMeasure (oneLaw f)] {f₁ f₂ : X → Y} (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) (hblind : oneLaw f₁ = oneLaw f₂) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z : Fin N → X |
        certifiedDisagreeFloor (empDisagreeStat f₁ f₂ z) (hoeffdingRadius δ N) ≤
          disagreement P f₁ f₂ ∧
        ∀ (m : ℕ) (hatH : Kernel ((Fin m → X × Y) × X) Y), IsMarkovKernel hatH →
          certifiedDisagreeFloor (empDisagreeStat f₁ f₂ z) (hoeffdingRadius δ N) / 2 ≤
            max (learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw f₁) hatH f₁)
                (learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw f₂) hatH f₂)} := by
  classical
  let g : X → ℝ := fun x ↦ @ite ℝ (f₁ x ≠ f₂ x) (Classical.propDecidable _) 1 0
  have hNe : MeasurableSet {x : X | f₁ x ≠ f₂ x} := measurableSet_ne_pair_discrete hf₁ hf₂
  have hg_eq : g = {x : X | f₁ x ≠ f₂ x}.indicator (1 : X → ℝ) := by
    ext x; by_cases hx : f₁ x ≠ f₂ x <;> simp [g, hx]
  have hgm : Measurable g := hg_eq ▸ measurable_const.indicator hNe
  have hgb : ∀ x, g x ∈ Set.Icc 0 (1 : ℝ) := fun x ↦ by
    dsimp [g]; split_ifs <;> norm_num
  have hint : ∫ x, g x ∂P = disagreement P f₁ f₂ := by
    rw [hg_eq, integral_indicator_one hNe, disagreement_def]
  have hfail := iid_hoeffding_one_sided_fail_le P hN (by linarith : 0 < δ / 2)
    (by linarith : δ / 2 ≤ 1) zero_le_one hgm hgb
  have hrad : Real.sqrt (Real.log (1 / (δ / 2)) / (2 * (N : ℝ))) = hoeffdingRadius δ N := by
    rw [one_div_div, hoeffdingRadius_def]
  rw [one_mul, hint, hrad] at hfail
  let F : Set (Fin N → X) :=
    {z : Fin N → X | disagreement P f₁ f₂ + hoeffdingRadius δ N < empDisagreeStat f₁ f₂ z}
  have hFm : MeasurableSet F :=
    measurableSet_lt measurable_const (measurable_empDisagreeStat hf₁ hf₂)
  have hcomp_eq : Fᶜ = {z : Fin N → X |
      empDisagreeStat f₁ f₂ z - hoeffdingRadius δ N ≤ disagreement P f₁ f₂} := by
    ext z; simp only [F, mem_compl_iff, mem_ofPred_eq, not_lt]; constructor <;> intro h <;> linarith
  have hadd := measureReal_add_measureReal_compl hFm (μ := Measure.pi fun _ : Fin N ↦ P)
  rw [probReal_univ, hcomp_eq] at hadd
  have hle_good : 1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z : Fin N → X | empDisagreeStat f₁ f₂ z - hoeffdingRadius δ N ≤ disagreement P f₁ f₂} := by
    have hfail' : (Measure.pi fun _ : Fin N ↦ P).real F ≤ δ / 2 := by
      simpa only [F, empDisagreeStat_def] using hfail
    linarith
  refine hle_good.trans (measureReal_mono fun z hz ↦ ?_)
  have hfl : certifiedDisagreeFloor (empDisagreeStat f₁ f₂ z) (hoeffdingRadius δ N) ≤
      disagreement P f₁ f₂ := by
    rw [certifiedDisagreeFloor_def]
    exact max_le hz (disagreement_nonneg P f₁ f₂)
  refine ⟨hfl, fun m hatH hM ↦ ?_⟩
  exact (div_le_div_of_nonneg_right hfl zero_le_two).trans
    ((floor_certificate_population P oneLaw hf₁ hf₂ hblind m).1 hatH hM)

/-- **Blind finite-family floor**: over a finite target-blind
family $\{f^{(1)}, \dots, f^{(K)}\}$ ($K \ge 2$), with probability at least $1 - \delta$ all
$\binom{K}{2}$ pairwise certified lower bounds $D_{L,ab}$ simultaneously bound $d_P(f^{(a)},
f^{(b)})$ and $D_{L,ab}/2$ lower-bounds the minimax risk for every $m$. -/
theorem finite_candidate_floor [Finite Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    (oneLaw : (X → Y) → Measure (X × Y)) [∀ f, IsProbabilityMeasure (oneLaw f)]
    {K : ℕ} (hK : 2 ≤ K) (f : Fin K → X → Y) (hf : ∀ k : Fin K, Measurable (f k))
    (hblind : IsTargetBlindOn oneLaw (Set.range f)) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let r : ℝ := Real.sqrt (Real.log (2 * ((Nat.choose K 2 : ℕ) : ℝ) / δ) / (2 * (N : ℝ)))
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z : Fin N → X |
        (∀ a b : Fin K, a < b →
          certifiedDisagreeFloor (empDisagreeStat (f a) (f b) z) r ≤
            disagreement P (f a) (f b)) ∧
        ∀ (m : ℕ),
          (∀ a b : Fin K, a < b →
            certifiedDisagreeFloor (empDisagreeStat (f a) (f b) z) r / 2 ≤
              minimaxSampleRisk P oneLaw (Set.range f) m) ∧
          (∀ (hatH : Kernel ((Fin m → X × Y) × X) Y), IsMarkovKernel hatH →
            ∀ a b : Fin K, a < b →
              certifiedDisagreeFloor (empDisagreeStat (f a) (f b) z) r / 2 ≤
                sSup ((fun k : Fin K ↦
                  learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw (f k)) hatH (f k)) ''
                  Set.univ))} := by
  intro r
  classical
  let M : ℕ := Nat.choose K 2
  have hM_pos : 0 < M := Nat.choose_pos hK
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let pairs : Finset (Fin K × Fin K) := Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2)
  have hpairs_card : pairs.card = M := by
    have hbij : pairs.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin K))).card := by
      refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
      · intro p hp q hq heq
        have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin K)) := by
          rw [← heq]; exact Finset.mem_insert_self p.1 {p.2}
        have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin K)) := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
        rcases Finset.mem_insert.mp h1 with hp1 | hp1 <;>
          rcases Finset.mem_insert.mp h2 with hp2 | hp2
        · exfalso; rw [hp1, hp2] at hp_lt; exact lt_irrefl _ hp_lt
        · exact Prod.ext hp1 (Finset.mem_singleton.mp hp2)
        · have h1q := Finset.mem_singleton.mp hp1
          exfalso; rw [h1q, hp2] at hp_lt; exact (lt_asymm hp_lt hq_lt).elim
        · have h1q := Finset.mem_singleton.mp hp1
          have h2q := Finset.mem_singleton.mp hp2
          exfalso; rw [h1q, h2q] at hp_lt; exact lt_irrefl _ hp_lt
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let η : ℝ := δ / (2 * (M : ℝ))
  have hη0 : 0 < η := div_pos hδ0 (by positivity)
  have hη1 : η ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    nlinarith
  have hrad_eq : Real.sqrt (Real.log (1 / η) / (2 * (N : ℝ))) = r := by
    dsimp only [η, r, M]
    rw [one_div_div]
  let failPair : Fin K × Fin K → Set (Fin N → X) := fun p ↦
    {z : Fin N → X | disagreement P (f p.1) (f p.2) + r < empDisagreeStat (f p.1) (f p.2) z}
  have hfailPair_meas : ∀ p, MeasurableSet (failPair p) := fun p ↦
    measurableSet_lt measurable_const (measurable_empDisagreeStat (hf p.1) (hf p.2))
  have hfailPair_le : ∀ p ∈ pairs, (Measure.pi fun _ : Fin N ↦ P).real (failPair p) ≤ η := by
    intro p _
    let g : X → ℝ := fun x ↦ @ite ℝ (f p.1 x ≠ f p.2 x) (Classical.propDecidable _) 1 0
    have hNe : MeasurableSet {x : X | f p.1 x ≠ f p.2 x} :=
      measurableSet_ne_pair_discrete (hf p.1) (hf p.2)
    have hg_eq : g = {x : X | f p.1 x ≠ f p.2 x}.indicator (1 : X → ℝ) := by
      ext x; by_cases hx : f p.1 x ≠ f p.2 x <;> simp [g, hx]
    have hgm : Measurable g := hg_eq ▸ measurable_const.indicator hNe
    have hgb : ∀ x, g x ∈ Set.Icc 0 (1 : ℝ) := fun x ↦ by
      dsimp [g]; split_ifs <;> norm_num
    have hint : ∫ x, g x ∂P = disagreement P (f p.1) (f p.2) := by
      rw [hg_eq, integral_indicator_one hNe, disagreement_def]
    have hhoeff := iid_hoeffding_one_sided_fail_le P hN hη0 hη1 zero_le_one hgm hgb
    rw [one_mul, hint, hrad_eq] at hhoeff
    simpa only [failPair, empDisagreeStat_def] using hhoeff
  let failUnion : Set (Fin N → X) := ⋃ p ∈ pairs, failPair p
  have hfailUnion_meas : MeasurableSet failUnion :=
    Finset.measurableSet_biUnion pairs fun p _ ↦ hfailPair_meas p
  have hfailUnion_le : (Measure.pi fun _ : Fin N ↦ P).real failUnion ≤ δ / 2 := by
    calc (Measure.pi fun _ : Fin N ↦ P).real failUnion
      _ ≤ ∑ p ∈ pairs, (Measure.pi fun _ : Fin N ↦ P).real (failPair p) :=
          measureReal_biUnion_finset_le pairs failPair
      _ ≤ ∑ _p ∈ pairs, η := Finset.sum_le_sum hfailPair_le
      _ = (pairs.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = δ / 2 := by rw [hpairs_card]; dsimp only [η]; field_simp [hM_real.ne']
  have hadd := measureReal_add_measureReal_compl hfailUnion_meas (μ := Measure.pi fun _ : Fin N ↦ P)
  rw [probReal_univ] at hadd
  have hgood_ge : 1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real failUnionᶜ := by linarith
  refine hgood_ge.trans (measureReal_mono fun z hz ↦ ?_)
  have hpair_le : ∀ a b : Fin K, a < b →
      certifiedDisagreeFloor (empDisagreeStat (f a) (f b) z) r ≤
        disagreement P (f a) (f b) := by
    intro a b hab
    have hz_not : z ∉ failPair (a, b) := fun hmem ↦
      hz (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩) hmem)
    simp only [failPair, mem_ofPred_eq, not_lt] at hz_not
    rw [certifiedDisagreeFloor_def]
    exact max_le (by linarith) (disagreement_nonneg P (f a) (f b))
  refine ⟨hpair_le, fun m ↦ ⟨fun a b hab ↦ ?_, fun hatH hM a b hab ↦ ?_⟩⟩
  · have hsub : ({f a, f b} : Set (X → Y)) ⊆ Set.range f := by
      rintro g (rfl | rfl) <;> [exact ⟨a, rfl⟩; exact ⟨b, rfl⟩]
    have hblind_ab : oneLaw (f a) = oneLaw (f b) :=
      (isTargetBlindOn_iff.mp hblind) (f a) ⟨a, rfl⟩ (f b) ⟨b, rfl⟩
    have hmono := minimaxSampleRisk_mono P oneLaw hsub (fun _ ⟨k, hk⟩ ↦ hk ▸ hf k) m
    have hpop := (floor_certificate_population P oneLaw (hf a) (hf b) hblind_ab m).2
    exact ((div_le_div_of_nonneg_right (hpair_le a b hab) zero_le_two).trans hpop).trans hmono
  · have hblind_ab : oneLaw (f a) = oneLaw (f b) :=
      (isTargetBlindOn_iff.mp hblind) (f a) ⟨a, rfl⟩ (f b) ⟨b, rfl⟩
    have hpop := (floor_certificate_population P oneLaw (hf a) (hf b) hblind_ab m).1 hatH hM
    have hbdd : BddAbove ((fun k : Fin K ↦
        learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw (f k)) hatH (f k)) '' Set.univ) :=
      ⟨1, fun _ ⟨k, _, hk⟩ ↦ hk ▸ learnerRisk_le_one P _ hatH (hf k)⟩
    have hle_sup : max (learnerRisk P (Measure.pi fun _ ↦ oneLaw (f a)) hatH (f a))
        (learnerRisk P (Measure.pi fun _ ↦ oneLaw (f b)) hatH (f b)) ≤
        sSup ((fun k : Fin K ↦
          learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw (f k)) hatH (f k)) '' Set.univ) :=
      max_le (le_csSup hbdd ⟨a, Set.mem_univ _, rfl⟩) (le_csSup hbdd ⟨b, Set.mem_univ _, rfl⟩)
    exact ((div_le_div_of_nonneg_right (hpair_le a b hab) zero_le_two).trans hpop).trans hle_sup

/-- Specialization of `finite_candidate_floor` to a finite family inside
$\mathcal{F}_{\tau,\zeta}(f_{\mathrm{NL}})$. -/
theorem finite_candidate_floor_admissibilityClass [Fintype Y] [Nonempty Y] (P : Measure X)
    [IsProbabilityMeasure P] (oneLaw : (X → Y) → Measure (X × Y))
    [∀ f, IsProbabilityMeasure (oneLaw f)] (π : Y → X → ℝ) (τ ζ : ℝ) {K : ℕ} (hK : 2 ≤ K)
    (f : Fin K → X → Y) (hf : ∀ k : Fin K, f k ∈ admissibilityClass P π τ ζ)
    (hblind : IsTargetBlindOn oneLaw (Set.range f)) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let r : ℝ := Real.sqrt (Real.log (2 * ((Nat.choose K 2 : ℕ) : ℝ) / δ) / (2 * (N : ℝ)))
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z : Fin N → X | ∀ (m : ℕ) (a b : Fin K), a < b →
        certifiedDisagreeFloor (empDisagreeStat (f a) (f b) z) r / 2 ≤
          minimaxSampleRisk P oneLaw (Set.range f) m} := by
  intro r
  have h := finite_candidate_floor P oneLaw hK f
    (fun k ↦ (mem_admissibilityClass_iff.mp (hf k)).1) hblind hN hδ0 hδ1
  exact h.trans (measureReal_mono fun z hz m a b hab ↦ (hz.2 m).1 a b hab)

/-- **Certificate from empirical overlap**: under target blindness on
$\mathcal{F}_{\tau,\zeta}$, with probability at least $1 - \delta$ over $N$ i.i.d. audit inputs,
simultaneously for all $m \in \mathbb{N}$:
(a) every learner incurs worst-case risk over $\mathcal{F}_{\tau,\zeta}$ at least
$\frac{1}{2}(\widehat D^\star - \varepsilon_N)_+$, and
(b) the reported floor lies within $\varepsilon_N$ of $\frac{1}{2} D^\star_\tau$ and within
$\zeta + \varepsilon_N$ of $\frac{1}{2}\mathrm{diam}_{\tau,\zeta}$ and every pairwise $D/2$
obstruction in $\mathcal{F}_{\tau,\zeta}$. -/
theorem end_to_end_certificate [Fintype Y] [Nonempty Y] (P : Measure X) [IsProbabilityMeasure P]
    (oneLaw : (X → Y) → Measure (X × Y)) [∀ f, IsProbabilityMeasure (oneLaw f)]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) {τ : ℝ}
    (hne : IsAdmissibleNonemptyAE P π τ) {ζ : ℝ} (hζ : 0 < ζ)
    (hblind : IsTargetBlindOn oneLaw (admissibilityClass P π τ ζ))
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z : Fin N → X |
        let floor := max (empOverlapStat π τ z - hoeffdingRadius δ N) 0 / 2
        (∀ (m : ℕ),
          floor ≤ minimaxSampleRisk P oneLaw (admissibilityClass P π τ ζ) m ∧
          ∀ (hatH : Kernel ((Fin m → X × Y) × X) Y), IsMarkovKernel hatH →
            floor ≤ sSup ((fun f : X → Y ↦
              learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw f) hatH f) ''
              admissibilityClass P π τ ζ)) ∧
        |floor - overlapMass P π τ / 2| ≤ hoeffdingRadius δ N ∧
        (admissibilityDiameter P π τ ζ - 2 * ζ) / 2 ≤ overlapMass P π τ / 2 ∧
        0 ≤ admissibilityDiameter P π τ ζ / 2 - floor ∧
        admissibilityDiameter P π τ ζ / 2 - floor ≤ ζ + hoeffdingRadius δ N ∧
        ∀ f₁ ∈ admissibilityClass P π τ ζ, ∀ f₂ ∈ admissibilityClass P π τ ζ,
          disagreement P f₁ f₂ / 2 - floor ≤ ζ + hoeffdingRadius δ N} := by
  let linY : LinearOrder Y := LinearOrder.lift' (Fintype.equivFin Y) (Fintype.equivFin Y).injective
  have hmCore := maximalSpread_mem_core P hπ hne
  have hpMem : maximalSpreadPlus π τ ∈ admissibilityClass P π τ ζ :=
    admissibleCore_subset_admissibilityClass P hπ τ hζ hmCore.1
  have hmMem : maximalSpreadMinus π τ ∈ admissibilityClass P π τ ζ :=
    admissibleCore_subset_admissibilityClass P hπ τ hζ hmCore.2
  have hblind_pair : IsTargetBlindOn oneLaw {maximalSpreadPlus π τ, maximalSpreadMinus π τ} :=
    hblind.mono (fun _ h ↦ h.elim (fun h1 ↦ h1 ▸ hpMem) (fun h2 ↦ h2 ▸ hmMem))
  have hmaster := master_statistic P oneLaw hπ hne hζ hblind_pair hN hδ0 hδ1
  refine hmaster.trans (measureReal_mono fun z hz ↦ ?_)
  obtain ⟨habs, _, hminimax⟩ := hz
  dsimp only
  have hbr := admissibilityDiameter_bracket P hπ hne hζ
  have hlow_D : max (empOverlapStat π τ z - hoeffdingRadius δ N) 0 ≤ overlapMass P π τ :=
    max_le (by linarith [(abs_sub_le_iff.mp habs).1]) (overlapMass_nonneg P π τ)
  have hfloor_le_D : max (empOverlapStat π τ z - hoeffdingRadius δ N) 0 / 2 ≤
      overlapMass P π τ / 2 := div_le_div_of_nonneg_right hlow_D zero_le_two
  refine ⟨fun m ↦ ⟨?_, fun hatH hM ↦ ?_⟩, ?_, by linarith [hbr.2], by linarith [hbr.1],
      ?_, fun f₁ hf₁ f₂ hf₂ ↦ ?_⟩
  · have hsub : ({maximalSpreadPlus π τ, maximalSpreadMinus π τ} : Set (X → Y)) ⊆
        admissibilityClass P π τ ζ := fun _ h ↦ h.elim (fun e ↦ e ▸ hpMem) (fun e ↦ e ▸ hmMem)
    have hmono := minimaxSampleRisk_mono P oneLaw hsub
      (fun _ hf ↦ (mem_admissibilityClass_iff.mp hf).1) m
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hle := (hminimax m (Kernel.const _ (Measure.dirac y₀)) inferInstance).1
    rw [twoPointMinimaxRisk_eq_minimaxSampleRisk P (oneLaw (maximalSpreadPlus π τ))
      (oneLaw (maximalSpreadMinus π τ)) _ _ m oneLaw rfl rfl] at hle
    exact hle.trans hmono
  · have hle := (hminimax m hatH hM).2
    have hbdd := bddAbove_learnerRisk_image P (fun f ↦ Measure.pi fun _ : Fin m ↦ oneLaw f)
      hatH (fun _ (hf : _ ∈ admissibilityClass P π τ ζ) ↦ (mem_admissibilityClass_iff.mp hf).1)
    have hsup : max (learnerRisk P (Measure.pi fun _ ↦ oneLaw (maximalSpreadPlus π τ)) hatH
          (maximalSpreadPlus π τ))
        (learnerRisk P (Measure.pi fun _ ↦ oneLaw (maximalSpreadMinus π τ)) hatH
          (maximalSpreadMinus π τ)) ≤
        sSup ((fun f : X → Y ↦
          learnerRisk P (Measure.pi fun _ : Fin m ↦ oneLaw f) hatH f) ''
          admissibilityClass P π τ ζ) :=
      max_le (le_csSup hbdd ⟨_, hpMem, rfl⟩) (le_csSup hbdd ⟨_, hmMem, rfl⟩)
    exact hle.trans hsup
  · exact half_posPart_sub_dist_le (overlapMass P π τ) (empOverlapStat π τ z)
      (hoeffdingRadius δ N) (overlapMass_nonneg P π τ) habs
  · have hdiff := (abs_le.mp (half_posPart_sub_dist_le (overlapMass P π τ)
      (empOverlapStat π τ z) (hoeffdingRadius δ N) (overlapMass_nonneg P π τ) habs)).1
    linarith [hbr.2]
  · have hdiff := (abs_le.mp (half_posPart_sub_dist_le (overlapMass P π τ)
      (empOverlapStat π τ z) (hoeffdingRadius δ N) (overlapMass_nonneg P π τ) habs)).1
    have hdis := disagreement_le_classDiameter P hf₁ hf₂
    rw [← admissibilityDiameter_def] at hdis
    linarith [hbr.2]

/-- Fixed-description base-channel specialization of `end_to_end_certificate`. -/
theorem end_to_end_certificate_oracle [Fintype Y] [Nonempty Y] [MeasurableSpace S_NL]
    [MeasurableSpace J_NL] (P : Measure X) [IsProbabilityMeasure P]
    (g : Kernel (S_NL × X) J_NL) [IsMarkovKernel g] {ρ : J_NL × X → Y} (hρ : Measurable ρ)
    (fNL : S_NL) {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) {τ : ℝ}
    (hne : IsAdmissibleNonemptyAE P π τ) {ζ : ℝ} (hζ : 0 < ζ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z : Fin N → X |
        let floor := max (empOverlapStat π τ z - hoeffdingRadius δ N) 0 / 2
        (∀ (m : ℕ),
          floor ≤ minimaxSampleRisk P (fun _ ↦ oneExampleLaw P g hρ fNL)
            (admissibilityClass P π τ ζ) m ∧
          ∀ (hatH : Kernel ((Fin m → X × Y) × X) Y), IsMarkovKernel hatH →
            floor ≤ sSup ((fun f : X → Y ↦
              learnerRisk P (oracleSampleLaw P g hρ fNL m) hatH f) ''
              admissibilityClass P π τ ζ)) ∧
        |floor - overlapMass P π τ / 2| ≤ hoeffdingRadius δ N ∧
        (admissibilityDiameter P π τ ζ - 2 * ζ) / 2 ≤ overlapMass P π τ / 2 ∧
        0 ≤ admissibilityDiameter P π τ ζ / 2 - floor ∧
        admissibilityDiameter P π τ ζ / 2 - floor ≤ ζ + hoeffdingRadius δ N ∧
        ∀ f₁ ∈ admissibilityClass P π τ ζ, ∀ f₂ ∈ admissibilityClass P π τ ζ,
          disagreement P f₁ f₂ / 2 - floor ≤ ζ + hoeffdingRadius δ N} := by
  have h := end_to_end_certificate P (fun _ ↦ oneExampleLaw P g hρ fNL) hπ hne hζ
    (isTargetBlindOn_iff.mpr fun _ _ _ _ ↦ rfl) hN hδ0 hδ1
  simpa only [oracleSampleLaw_def] using h

/-- **Population two-sided interval for a finite family containing the maximal-spread pair**:
$V_{\mathrm{blind}}(\mathcal{F}_K) = R_m(\mathcal{F}_K)$
is independent of $m$ and lies in $[\frac{1}{2} D^\star_\tau, D^\star_\tau + 2\zeta]$. -/
theorem deployed_interval_population [LinearOrder Y] [Fintype Y] [Nonempty Y] (P : Measure X)
    [IsProbabilityMeasure P] (oneLaw : (X → Y) → Measure (X × Y))
    [∀ f, IsProbabilityMeasure (oneLaw f)] {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ) {ζ : ℝ} (hζ : 0 < ζ)
    (FK : Finset (X → Y)) (hFK_sub : (FK : Set (X → Y)) ⊆ admissibilityClass P π τ ζ)
    (hpFK : maximalSpreadPlus π τ ∈ FK) (hmFK : maximalSpreadMinus π τ ∈ FK)
    (hblind : IsTargetBlindOn oneLaw (FK : Set (X → Y))) (m : ℕ) :
    minimaxSampleRisk P oneLaw (FK : Set (X → Y)) m = blindMinimaxValue P (FK : Set (X → Y)) ∧
      overlapMass P π τ / 2 ≤ blindMinimaxValue P (FK : Set (X → Y)) ∧
      blindMinimaxValue P (FK : Set (X → Y)) ≤ overlapMass P π τ + 2 * ζ := by
  have hFKm : ∀ f ∈ (FK : Set (X → Y)), Measurable f :=
    fun _ hf ↦ (mem_admissibilityClass_iff.mp (hFK_sub hf)).1
  have hD_le : overlapMass P π τ ≤ classDiameter P (FK : Set (X → Y)) := by
    rw [← (disagreement_maximalSpread_eq P π τ).2]
    exact disagreement_le_classDiameter P hpFK hmFK
  have hD_up : classDiameter P (FK : Set (X → Y)) ≤ overlapMass P π τ + 2 * ζ :=
    (classDiameter_mono P hFK_sub).trans
      (admissibilityDiameter_def P π τ ζ ▸ (admissibilityDiameter_bracket P hπ hne hζ).2)
  have hlow : classDiameter P (FK : Set (X → Y)) / 2 ≤ blindMinimaxValue P (FK : Set (X → Y)) :=
    classDiameter_div_two_le_blindMinimaxValue P hFKm
  have hup : blindMinimaxValue P (FK : Set (X → Y)) ≤ classDiameter P (FK : Set (X → Y)) := by
    have hpMeas : Measurable (maximalSpreadPlus π τ) := hFKm _ hpFK
    refine (blindMinimaxValue_le_of_classifier P (FK : Set (X → Y))
      (Kernel.deterministic (maximalSpreadPlus π τ) hpMeas)).trans ?_
    refine Real.sSup_le ?_ (classDiameter_nonneg P (FK : Set (X → Y)))
    rintro _ ⟨f, hf, rfl⟩; dsimp only
    rw [classifierKernelRisk_deterministic P hpMeas (hFKm f hf)]
    exact disagreement_le_classDiameter P hpFK hf
  exact ⟨minimaxSampleRisk_eq_blindMinimaxValue P oneLaw hFKm hblind m,
    (div_le_div_of_nonneg_right hD_le zero_le_two).trans hlow, hup.trans hD_up⟩

/-- **Empirical two-sided interval for the blind-channel value**:
with probability at least $1 - \delta$, $V_{\mathrm{blind}}(\mathcal{F}_K) = R_m(\mathcal{F}_K)$
lies in $[\frac{1}{2}(\widehat D^\star - \varepsilon_N)_+, \widehat D^\star + \varepsilon_N +
2\zeta]$ for every $m$. -/
theorem deployed_interval_empirical [LinearOrder Y] [Fintype Y] [Nonempty Y] (P : Measure X)
    [IsProbabilityMeasure P] (oneLaw : (X → Y) → Measure (X × Y))
    [∀ f, IsProbabilityMeasure (oneLaw f)] {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ) {ζ : ℝ} (hζ : 0 < ζ)
    (FK : Finset (X → Y)) (hFK_sub : (FK : Set (X → Y)) ⊆ admissibilityClass P π τ ζ)
    (hpFK : maximalSpreadPlus π τ ∈ FK) (hmFK : maximalSpreadMinus π τ ∈ FK)
    (hblind : IsTargetBlindOn oneLaw (FK : Set (X → Y)))
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z : Fin N → X | ∀ m : ℕ,
        max (empOverlapStat π τ z - hoeffdingRadius δ N) 0 / 2 ≤
          minimaxSampleRisk P oneLaw (FK : Set (X → Y)) m ∧
        minimaxSampleRisk P oneLaw (FK : Set (X → Y)) m ≤
          empOverlapStat π τ z + hoeffdingRadius δ N + 2 * ζ} := by
  refine (master_statistic_hoeffding P hπ τ hN hδ0 hδ1).trans (measureReal_mono fun z hz m ↦ ?_)
  have habs : |empOverlapStat π τ z - overlapMass P π τ| ≤ hoeffdingRadius δ N :=
    Set.mem_ofPred_eq.mp hz
  obtain ⟨hm_eq, hlow, hup⟩ :=
    deployed_interval_population P oneLaw hπ hne hζ FK hFK_sub hpFK hmFK hblind m
  rw [hm_eq]
  have hD_low : max (empOverlapStat π τ z - hoeffdingRadius δ N) 0 ≤ overlapMass P π τ :=
    max_le (by linarith [(abs_sub_le_iff.mp habs).1]) (overlapMass_nonneg P π τ)
  have hD_up : overlapMass P π τ ≤ empOverlapStat π τ z + hoeffdingRadius δ N := by
    linarith [(abs_sub_le_iff.mp habs).2]
  exact ⟨(div_le_div_of_nonneg_right hD_low zero_le_two).trans hlow, by linarith⟩

end PairwiseAndEndToEndCertificates

/-! ### Exact minimax-value certificate under exposed probabilities -/

section VStarCertificate

variable [MeasurableSpace X] [Fintype Y] [Nonempty Y]

/-- **Standalone certificate for the exact blind-channel value**:
with probability at least $1 - \delta$ over $N$ i.i.d. audit inputs,
$V^\star_\tau \ge C_{\mathrm{joint}}$ and, under target blindness on $\mathsf{Sel}_\tau$,
$R_m(\mathcal{F}_{\tau,\zeta}) \ge C_{\mathrm{joint}}$ for every $m \in \mathbb{N}$. -/
theorem vstar_certificate [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (oneLaw : (X → Y) → Measure (X × Y))
    [∀ f, IsProbabilityMeasure (oneLaw f)] {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π)
    {τ : ℝ} (hne : IsAdmissibleNonemptyAE P π τ) {ζ : ℝ} (hζ : 0 < ζ)
    (hblind : IsTargetBlindOn oneLaw (admissibleCore P π τ))
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {z : Fin N → X |
        let Cjoint := jointExactValueCertificate Y (empMultiplicityStat π τ z)
          (empOverlapStat π τ z) (hoeffdingRadius δ N)
        Cjoint ≤ exactBlindValue P π τ ∧
          ∀ m : ℕ, Cjoint ≤ minimaxSampleRisk P oneLaw (admissibilityClass P π τ ζ) m} := by
  classical
  let bV : ℝ := 1 - 1 / (Fintype.card Y : ℝ)
  have hbV0 : 0 ≤ bV := by
    have hC : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
    exact sub_nonneg.mpr (div_le_one_of_le₀ hC (by positivity))
  have hη0 : 0 < δ / 2 := by linarith
  have hη1 : δ / 2 ≤ 1 := by linarith
  have hrad : Real.sqrt (Real.log (1 / (δ / 2)) / (2 * (N : ℝ))) = hoeffdingRadius δ N := by
    rw [one_div_div, hoeffdingRadius_def]
  have hfailV := iid_hoeffding_one_sided_fail_le P hN hη0 hη1 hbV0
    (measurable_multiplicityScore_admissibleSet hπ τ)
    (fun x ↦ multiplicityScore_mem_Icc (admissibleSet π τ x))
  rw [← exactBlindValue_eq_integral_multiplicityScore, hrad] at hfailV
  let gD : X → ℝ := fun x ↦ if 2 ≤ (admissibleSet π τ x).card then 1 else 0
  have hBm : MeasurableSet {x : X | 2 ≤ (admissibleSet π τ x).card} :=
    measurableSet_admissibleSet_prop hπ τ fun A ↦ 2 ≤ A.card
  have hgD_eq : gD = {x : X | 2 ≤ (admissibleSet π τ x).card}.indicator (1 : X → ℝ) := by
    ext x; by_cases hx : 2 ≤ (admissibleSet π τ x).card <;> simp [gD, hx]
  have hgDm : Measurable gD := hgD_eq ▸ measurable_const.indicator hBm
  have hgDb : ∀ x, gD x ∈ Set.Icc 0 (1 : ℝ) := fun x ↦ by
    dsimp [gD]; split_ifs <;> norm_num
  have hintD : ∫ x, gD x ∂P = overlapMass P π τ := by
    rw [hgD_eq, integral_indicator_one hBm, overlapMass_def]
  have hfailD := iid_hoeffding_one_sided_fail_le P hN hη0 hη1 zero_le_one hgDm hgDb
  rw [one_mul, hintD, hrad] at hfailD
  let FV : Set (Fin N → X) :=
    {z : Fin N → X | exactBlindValue P π τ + bV * hoeffdingRadius δ N < empMultiplicityStat π τ z}
  let FD : Set (Fin N → X) :=
    {z : Fin N → X | overlapMass P π τ + hoeffdingRadius δ N < empOverlapStat π τ z}
  have hFVm : MeasurableSet FV :=
    measurableSet_lt measurable_const (measurable_empMultiplicityStat hπ τ)
  have hFDm : MeasurableSet FD :=
    measurableSet_lt measurable_const (measurable_empOverlapStat hπ τ)
  have hunion_le : (Measure.pi fun _ : Fin N ↦ P).real (FV ∪ FD) ≤ δ := by
    have hV' : (Measure.pi fun _ : Fin N ↦ P).real FV ≤ δ / 2 := by
      simpa only [FV, empMultiplicityStat_def] using hfailV
    have hD' : (Measure.pi fun _ : Fin N ↦ P).real FD ≤ δ / 2 := by
      simpa only [FD, empOverlapStat_def] using hfailD
    exact (measureReal_union_le FV FD).trans (by linarith)
  have hadd := measureReal_add_measureReal_compl (hFVm.union hFDm)
    (μ := Measure.pi fun _ : Fin N ↦ P)
  rw [probReal_univ] at hadd
  have hgood_ge : 1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real (FV ∪ FD)ᶜ := by linarith
  refine hgood_ge.trans (measureReal_mono fun z hz ↦ ?_)
  have hV_not : ¬ (exactBlindValue P π τ + bV * hoeffdingRadius δ N < empMultiplicityStat π τ z) :=
    fun hmem ↦ hz (Or.inl hmem)
  have hD_not : ¬ (overlapMass P π τ + hoeffdingRadius δ N < empOverlapStat π τ z) :=
    fun hmem ↦ hz (Or.inr hmem)
  rw [not_lt] at hV_not hD_not
  have hV_branch : max (empMultiplicityStat π τ z - bV * hoeffdingRadius δ N) 0 ≤
      exactBlindValue P π τ :=
    max_le (by linarith) (exactBlindValue_nonneg P π τ)
  have hD_branch : (1 / 2 : ℝ) * max (empOverlapStat π τ z - hoeffdingRadius δ N) 0 ≤
      exactBlindValue P π τ := by
    have hD_low : max (empOverlapStat π τ z - hoeffdingRadius δ N) 0 ≤ overlapMass P π τ :=
      max_le (by linarith) (overlapMass_nonneg P π τ)
    have hsand := (exactBlindValue_bounds P hπ τ).1
    linarith
  have hC_le : jointExactValueCertificate Y (empMultiplicityStat π τ z) (empOverlapStat π τ z)
      (hoeffdingRadius δ N) ≤ exactBlindValue P π τ := by
    rw [jointExactValueCertificate_def]
    exact max_le hV_branch hD_branch
  exact ⟨hC_le, fun m ↦ hC_le.trans
    (minimaxSampleRisk_admissibilityClass_bracket P oneLaw hπ hne hζ hblind m).1⟩

end VStarCertificate

end Papers.arxiv_2607_08961

end
