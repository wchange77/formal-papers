module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjie Fan, Matteo Sesia, "Interpretable
   Multivariate Conformal Prediction with Fast Transductive Standardization", arXiv:2512.15383
   (v1), https://arxiv.org/abs/2512.15383v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.Samuelson
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Papers.arxiv_2512_15383.Defs
public import TauCeti.Probability.Exchangeability.Family

/-!
# Residual Assumptions, Standardization Statistics, and Auxiliary Variance Lemmas

Standing score assumptions (`ScoreAssumption`), verification on independent identically distributed
samples, coordinatewise standardization maps, population/calibration/transductive-oracle/placeholder
location and scale statistics, and auxiliary one-point variance update and Samuelson z-score
lemmas for `arXiv:2512.15383v1` under standard Lean axioms.

## Main declarations

- `ScoreAssumption`, `ScoreAssumption.integrable`, `ScoreAssumption.evariance_lt_top`,
  `ScoreAssumption.pos_ae`, `scoreAssumption_of_iid`: standing moment, atomlessness, non-negativity,
  and distinctness hypotheses on multivariate residuals and automatic verification for i.i.d. data.
- `stdMaxScore`, `popMean`, `popStd`, `affineThreshold`, `popOraclePredSet`, `calibMean`,
  `calibStd`, `calibUnbiasedStd`, `plugInPredSet`, `dataSplitPredSet`, `oracleMean`, `oracleStd`,
  `oracleScore`, `oracleQuantile`, `oraclePredSet`, `placeholderMean`, `placeholderStd`:
  standardization maps and empirical/population location-scale estimators.
- `unbiasedSampleStdDev_snoc_sq_eq`, `placeholderStd_sq_eq`, `placeholderStd_le_of_abs_sub_le`,
  `placeholderStd_mono_ae`, `abs_zscore_le_ae`, `abs_zscore_lt_ae`: auxiliary variance update,
  monotonicity, and bounded/strictly-bounded standardized deviation lemmas.

## Source correspondence

- `body.tex:120-125`: `ScoreAssumption`, `ScoreAssumption.pos_ae`,
  `scoreAssumption_of_iid`.
- `body.tex:184-255`:
  `stdMaxScore`, `popMean`, `popStd`, `popOraclePredSet`, `plugInPredSet`, `dataSplitPredSet`,
  `oracleMean`, `oracleStd`, `oracleScore`, `oracleQuantile`, `oraclePredSet`, `calibMean`,
  `calibStd`.
- `body.tex:337-344`: `placeholderMean`, `placeholderStd`,
  `placeholderMean_eval_last`, `placeholderStd_eval_last`.
- `supplementary.tex:45-86`: `plugInPredSet`,
  `dataSplitPredSet`.
- `supplementary.tex:190-210`: `unbiasedSampleStdDev_snoc_sq_eq`,
  `placeholderStd_sq_eq`.
- `supplementary.tex:212-231`: `placeholderStd_le_of_abs_sub_le`,
  `placeholderStd_mono_ae`.
- `supplementary.tex:234-257`: `abs_zscore_le_ae`, `abs_zscore_lt_ae`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2512_15383

/-! ### Standing Residual Assumptions and I.I.D. Sufficiency -/

section Assumptions

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-- Standing score assumptions on multivariate residuals $E^1, \dots, E^{n+1}$: measurability,
atomless marginal distributions (`NullSingletonClass`), almost-sure non-negativity, finite first
and second moments (`MemLp 2`), positive finite population variance, and almost-sure pairwise
distinctness across samples along each output coordinate. -/
structure ScoreAssumption (P : Measure Ω) (E : Fin (n + 1) → Ω → Fin d → ℝ) : Prop where
  /-- Measurability of each residual vector $E^i : \Omega \to \mathbb{R}^d$. -/
  measurable_res : ∀ i, Measurable (E i)
  /-- Marginal law of each coordinate $E^i_j$ has no point masses. -/
  noPointMass : ∀ i j, NullSingletonClass (P.map (fun ω ↦ E i ω j))
  /-- Almost-sure non-negativity $E^i_j \ge 0$. -/
  nonneg_ae : ∀ i j, ∀ᵐ ω ∂P, 0 ≤ E i ω j
  /-- Square-integrability ensuring finite expectation and finite second moment. -/
  memLp_two : ∀ i j, MemLp (fun ω ↦ E i ω j) 2 P
  /-- Strictly positive population variance $0 < \mathrm{Var}[E^i_j]$. -/
  variance_pos : ∀ i j, 0 < ProbabilityTheory.variance (fun ω ↦ E i ω j) P
  /-- Almost-sure pairwise distinctness of $(E^1_j, \dots, E^{n+1}_j)$ for every $j$. -/
  distinct_ae : ∀ j, ∀ᵐ ω ∂P, Pairwise fun i₁ i₂ : Fin (n + 1) ↦ E i₁ ω j ≠ E i₂ ω j

theorem ScoreAssumption.measurable_coord {P : Measure Ω} {E : Fin (n + 1) → Ω → Fin d → ℝ}
    (h : ScoreAssumption P E) (i : Fin (n + 1)) (j : Fin d) :
    Measurable (fun ω ↦ E i ω j) :=
  (measurable_pi_apply j).comp (h.measurable_res i)

/-- Finite first moment (`Integrable`) of every coordinate residual under `ScoreAssumption`. -/
theorem ScoreAssumption.integrable {P : Measure Ω} [IsFiniteMeasure P]
    {E : Fin (n + 1) → Ω → Fin d → ℝ} (h : ScoreAssumption P E)
    (i : Fin (n + 1)) (j : Fin d) :
    Integrable (fun ω ↦ E i ω j) P :=
  (h.memLp_two i j).integrable one_le_two

/-- Finite extended variance (`evariance < ∞`) under `ScoreAssumption`. -/
theorem ScoreAssumption.evariance_lt_top {P : Measure Ω} [IsFiniteMeasure P]
    {E : Fin (n + 1) → Ω → Fin d → ℝ} (h : ScoreAssumption P E)
    (i : Fin (n + 1)) (j : Fin d) :
    ProbabilityTheory.evariance (fun ω ↦ E i ω j) P < ∞ :=
  ProbabilityTheory.evariance_lt_top (h.memLp_two i j)

/-- Under `ScoreAssumption`, non-negativity and absence of point mass at $0$ imply $E^i_j > 0$
almost surely. -/
theorem ScoreAssumption.pos_ae {P : Measure Ω} {E : Fin (n + 1) → Ω → Fin d → ℝ}
    (h : ScoreAssumption P E) (i : Fin (n + 1)) (j : Fin d) :
    ∀ᵐ ω ∂P, 0 < E i ω j := by
  have hmeas := h.measurable_coord i j
  have hno := h.noPointMass i j
  have hzero : P {ω | E i ω j = 0} = 0 := by
    have hpre : {ω | E i ω j = 0} = (fun ω ↦ E i ω j) ⁻¹' ({0} : Set ℝ) := rfl
    rw [hpre, ← Measure.map_apply hmeas (measurableSet_singleton 0)]
    exact measure_singleton 0
  have hne_ae : ∀ᵐ ω ∂P, E i ω j ≠ 0 := by
    rw [ae_iff]
    convert hzero using 2
    ext ω; simp
  filter_upwards [h.nonneg_ae i j, hne_ae] with ω hge hne
  exact lt_of_le_of_ne hge hne.symm

/-- Simultaneous almost-sure positivity and calibration/test distinctness across all coordinates. -/
theorem ScoreAssumption.all_pos_and_distinct_ae {P : Measure Ω}
    {E : Fin (n + 1) → Ω → Fin d → ℝ} (h : ScoreAssumption P E) :
    ∀ᵐ ω ∂P, (∀ i j, 0 < E i ω j) ∧
      (∀ j, Pairwise fun i₁ i₂ : Fin (n + 1) ↦ E i₁ ω j ≠ E i₂ ω j) := by
  have hpos : ∀ᵐ ω ∂P, ∀ i j, 0 < E i ω j :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ h.pos_ae i j
  have hdist : ∀ᵐ ω ∂P, ∀ j, Pairwise fun i₁ i₂ : Fin (n + 1) ↦ E i₁ ω j ≠ E i₂ ω j :=
    Filter.eventually_all.mpr h.distinct_ae
  filter_upwards [hpos, hdist] with ω h1 h2 using ⟨h1, h2⟩

/-- Independent identically distributed residual vectors whose single-observation marginal
satisfies atomlessness, non-negativity, square-integrability, and positive variance automatically
satisfy both `TauCeti.Probability.ExchangeableFamily P E` and `ScoreAssumption P E`. -/
theorem scoreAssumption_of_iid {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Fin (n + 1) → Ω → Fin d → ℝ}
    (hmeas : ∀ i, Measurable (E i))
    (hindep : ProbabilityTheory.iIndepFun E P)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (E i) (E 0) P P)
    (hno : ∀ j, NullSingletonClass (P.map (fun ω ↦ E 0 ω j)))
    (hnonneg : ∀ j, ∀ᵐ ω ∂P, 0 ≤ E 0 ω j)
    (hL2 : ∀ j, MemLp (fun ω ↦ E 0 ω j) 2 P)
    (hvar : ∀ j, 0 < ProbabilityTheory.variance (fun ω ↦ E 0 ω j) P) :
    TauCeti.Probability.ExchangeableFamily P E ∧ ScoreAssumption P E := by
  have hmap_eq : ∀ i, P.map (E i) = P.map (E 0) := fun i ↦ (hident i).map_eq
  have hident_coord : ∀ i j,
      ProbabilityTheory.IdentDistrib (fun ω ↦ E i ω j) (fun ω ↦ E 0 ω j) P P :=
    fun i j ↦ (hident i).comp (measurable_pi_apply j)
  have hexch : TauCeti.Probability.ExchangeableFamily P E := by
    refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
    have hk_ind : ProbabilityTheory.iIndepFun (fun a ↦ E (k a)) P :=
      hindep.precomp hk
    have hl_ind : ProbabilityTheory.iIndepFun (fun a ↦ E (l a)) P :=
      hindep.precomp hl
    rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def,
      (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
        fun a ↦ (hmeas (k a)).aemeasurable).mp hk_ind,
      (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
        fun a ↦ (hmeas (l a)).aemeasurable).mp hl_ind]
    congr 1; ext a : 1
    rw [hmap_eq (k a), hmap_eq (l a)]
  refine ⟨hexch, hmeas, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [(hident_coord i j).map_eq]
    exact hno j
  · intro i j
    have hm0 : Measurable (fun ω ↦ E 0 ω j) := (measurable_pi_apply j).comp (hmeas 0)
    have hmi : Measurable (fun ω ↦ E i ω j) := (measurable_pi_apply j).comp (hmeas i)
    have hmap := (hident_coord i j).map_eq
    have h0 : (P.map (fun ω ↦ E 0 ω j)) (Set.Iio (0 : ℝ)) = 0 := by
      rw [Measure.map_apply hm0 measurableSet_Iio]
      have hae := hnonneg j
      rw [ae_iff] at hae
      convert hae using 2
      ext ω; simp
    have hi : P {ω | E i ω j < 0} = 0 := by
      have hpre : {ω | E i ω j < 0} = (fun ω ↦ E i ω j) ⁻¹' Set.Iio (0 : ℝ) := rfl
      rw [hpre, ← Measure.map_apply hmi measurableSet_Iio, hmap, h0]
    rw [ae_iff]; simpa [not_le] using hi
  · intro i j
    exact (hident_coord i j).symm.memLp_snd (hL2 j)
  · intro i j
    rw [(hident_coord i j).variance_eq]
    exact hvar j
  · intro j
    have hpairs : ∀ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ → ∀ᵐ ω ∂P, E i₁ ω j ≠ E i₂ ω j := by
      intro i₁ i₂ hne
      have hind_pair : ProbabilityTheory.IndepFun (fun ω ↦ E i₁ ω j) (fun ω ↦ E i₂ ω j) P :=
        (hindep.indepFun hne).comp (measurable_pi_apply j) (measurable_pi_apply j)
      have hm₁ : Measurable (fun ω ↦ E i₁ ω j) := (measurable_pi_apply j).comp (hmeas i₁)
      have hm₂ : Measurable (fun ω ↦ E i₂ ω j) := (measurable_pi_apply j).comp (hmeas i₂)
      have hprod := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        hm₁.aemeasurable hm₂.aemeasurable).mp hind_pair
      have hno₂ : NullSingletonClass (P.map (fun ω ↦ E i₂ ω j)) := by
        rw [(hident_coord i₂ j).map_eq]; exact hno j
      have : IsProbabilityMeasure (P.map (fun ω ↦ E i₂ ω j)) :=
        ⟨by rw [Measure.map_apply hm₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      have hzero : P {ω | E i₁ ω j = E i₂ ω j} = 0 := by
        have hpre : {ω | E i₁ ω j = E i₂ ω j} =
            (fun ω ↦ (E i₁ ω j, E i₂ ω j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
        rw [hpre, ← Measure.map_apply (hm₁.prodMk hm₂) hdiag_meas, hprod,
          Measure.prod_apply hdiag_meas]
        have hslice : ∀ x : ℝ, (P.map (fun ω ↦ E i₂ ω j))
            (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
          have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = ({x} : Set ℝ) := by
            ext y; simp [eq_comm]
          rw [this]
          exact measure_singleton x
        simp_rw [hslice]
        simp
      rw [ae_iff]
      convert hzero using 2
      ext ω; simp
    have hall : ∀ᵐ ω ∂P, ∀ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ → E i₁ ω j ≠ E i₂ ω j :=
      Filter.eventually_all.mpr fun i₁ ↦ Filter.eventually_all.mpr fun i₂ ↦
        if hne : i₁ = i₂ then Filter.Eventually.of_forall fun _ h ↦ (h hne).elim
        else (hpairs i₁ i₂ hne).mono fun _ h _ ↦ h
    exact hall.mono fun _ h i₁ i₂ hne ↦ h i₁ i₂ hne

end Assumptions

/-! ### Standardization Maps and Population, Calibration, Oracle, and Placeholder Statistics -/

section StandardizationStats

variable {Ω X : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-- Standardized coordinatewise maximum score
$\Phi(t; \mu, \sigma) := \max_{1 \le j \le d} (t_j - \mu_j) / \sigma_j$. -/
noncomputable def stdMaxScore [NeZero d] (μ σ t : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ (t j - μ j) / σ j

theorem stdMaxScore_def [NeZero d] (μ σ t : Fin d → ℝ) :
    stdMaxScore μ σ t =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ (t j - μ j) / σ j := by rfl

@[simp, grind =]
theorem stdMaxScore_le_iff [NeZero d] {μ σ t : Fin d → ℝ} {c : ℝ} :
    stdMaxScore μ σ t ≤ c ↔ ∀ j, (t j - μ j) / σ j ≤ c := by
  rw [stdMaxScore_def, Finset.sup'_le_iff]
  simp

theorem measurable_stdMaxScore [NeZero d] (μ σ : Fin d → ℝ) :
    Measurable (stdMaxScore μ σ) := by
  have heq : stdMaxScore μ σ =
      (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty
        (fun j (t : Fin d → ℝ) ↦ (t j - μ j) / σ j) := by
    ext t
    simp [stdMaxScore_def]
  rw [heq]
  exact (Finset.univ : Finset (Fin d)).measurable_sup' Finset.univ_nonempty fun j _ ↦ by
    fun_prop

/-- Population oracle location parameter $\mu^*_j = \mathbb{E}[E_j(X, Y)]$. -/
noncomputable def popMean (P : Measure Ω) (eObs : Ω → Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ ∫ ω, eObs ω j ∂P

theorem popMean_def (P : Measure Ω) (eObs : Ω → Fin d → ℝ) :
    popMean P eObs = fun j ↦ ∫ ω, eObs ω j ∂P := by rfl

@[simp, grind =]
theorem popMean_apply (P : Measure Ω) (eObs : Ω → Fin d → ℝ) (j : Fin d) :
    popMean P eObs j = ∫ ω, eObs ω j ∂P := by rfl

/-- Population oracle scale parameter $\sigma^*_j = \sqrt{\mathrm{Var}[E_j(X, Y)]}$. -/
noncomputable def popStd (P : Measure Ω) (eObs : Ω → Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ √(ProbabilityTheory.variance (fun ω ↦ eObs ω j) P)

theorem popStd_def (P : Measure Ω) (eObs : Ω → Fin d → ℝ) :
    popStd P eObs = fun j ↦ √(ProbabilityTheory.variance (fun ω ↦ eObs ω j) P) := by rfl

@[simp, grind =]
theorem popStd_apply (P : Measure Ω) (eObs : Ω → Fin d → ℝ) (j : Fin d) :
    popStd P eObs j = √(ProbabilityTheory.variance (fun ω ↦ eObs ω j) P) := by rfl

/-- Threshold transform $q \cdot \sigma_j + \mu_j$ on `EReal` for $\sigma_j > 0$, mapping
$\top \mapsto \top$ and $\bot \mapsto \bot$. -/
noncomputable def affineThreshold (μ σ : Fin d → ℝ) (q : EReal) : Fin d → EReal :=
  fun j ↦ match q with
    | ⊥ => ⊥
    | ⊤ => ⊤
    | (c : ℝ) => ((c * σ j + μ j : ℝ) : EReal)

theorem affineThreshold_def (μ σ : Fin d → ℝ) (q : EReal) :
    affineThreshold μ σ q = fun j ↦ match q with
      | ⊥ => ⊥
      | ⊤ => ⊤
      | (c : ℝ) => ((c * σ j + μ j : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem affineThreshold_top (μ σ : Fin d → ℝ) (j : Fin d) :
    affineThreshold μ σ ⊤ j = ⊤ := by rfl

@[simp, grind =]
theorem affineThreshold_bot (μ σ : Fin d → ℝ) (j : Fin d) :
    affineThreshold μ σ ⊥ j = ⊥ := by rfl

@[simp, grind =]
theorem affineThreshold_coe (μ σ : Fin d → ℝ) (c : ℝ) (j : Fin d) :
    affineThreshold μ σ (c : EReal) j = ((c * σ j + μ j : ℝ) : EReal) := by rfl

/-- Equivalence between scalar standardized score bound and coordinatewise `affineThreshold`
bound whenever $\sigma_j > 0$ for all $j$. -/
theorem stdMaxScore_le_quantile_iff_le_affineThreshold [NeZero d]
    {μ σ t : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {q : EReal} (hq_ne_bot : q ≠ ⊥) :
    ((stdMaxScore μ σ t : EReal) ≤ q) ↔ ∀ j, (t j : EReal) ≤ affineThreshold μ σ q j := by
  induction q using EReal.rec with
  | bot => exact (hq_ne_bot rfl).elim
  | coe c =>
    simp only [EReal.coe_le_coe_iff, stdMaxScore_le_iff, affineThreshold_coe]
    refine forall_congr' fun j ↦ ?_
    rw [div_le_iff₀ (hσ j), sub_le_iff_le_add]
  | top =>
    simp

/-- Ideal population-oracle prediction set $C^{\mathrm{pop}}(x)$. -/
noncomputable def popOraclePredSet [NeZero d] (P : Measure Ω)
    (EFn : X → (Fin d → ℝ) → (Fin d → ℝ)) (eObs : Ω → Fin d → ℝ)
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) : Set (Fin d → ℝ) :=
  let μ := popMean P eObs
  let σ := popStd P eObs
  let q := conformalQuantile α (fun i ↦ stdMaxScore μ σ (eCal i))
  thresholdPredSet EFn (affineThreshold μ σ q) x

theorem popOraclePredSet_def [NeZero d] (P : Measure Ω)
    (EFn : X → (Fin d → ℝ) → (Fin d → ℝ)) (eObs : Ω → Fin d → ℝ)
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) :
    popOraclePredSet P EFn eObs eCal α x =
      thresholdPredSet EFn
        (affineThreshold (popMean P eObs) (popStd P eObs)
          (conformalQuantile α
            (fun i ↦ stdMaxScore (popMean P eObs) (popStd P eObs) (eCal i)))) x := by rfl

/-- Calibration empirical mean $\hat{\mu}_j = \frac{1}{n} \sum_{i=1}^n E^i_j$ built on
`ProbabilityTheory.sampleMean`. -/
noncomputable def calibMean (eCal : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ ProbabilityTheory.sampleMean (fun i ↦ eCal i j)

theorem calibMean_def (eCal : Fin n → Fin d → ℝ) :
    calibMean eCal = fun j ↦ ProbabilityTheory.sampleMean (fun i ↦ eCal i j) := by rfl

@[simp, grind =]
theorem calibMean_apply (eCal : Fin n → Fin d → ℝ) (j : Fin d) :
    calibMean eCal j = ProbabilityTheory.sampleMean (fun i ↦ eCal i j) := by rfl

/-- Calibration empirical standard deviation $\hat{\sigma}_j = \sqrt{\frac{1}{n} \sum_{i=1}^n
(E^i_j - \hat{\mu}_j)^2}$ built on `ProbabilityTheory.sampleStdDev`. -/
noncomputable def calibStd (eCal : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ ProbabilityTheory.sampleStdDev (fun i ↦ eCal i j)

theorem calibStd_def (eCal : Fin n → Fin d → ℝ) :
    calibStd eCal = fun j ↦ ProbabilityTheory.sampleStdDev (fun i ↦ eCal i j) := by rfl

@[simp, grind =]
theorem calibStd_apply (eCal : Fin n → Fin d → ℝ) (j : Fin d) :
    calibStd eCal j = ProbabilityTheory.sampleStdDev (fun i ↦ eCal i j) := by rfl

/-- Bessel-corrected calibration standard deviation $\hat{\sigma}^{\mathrm{pi}}_j$ used in the
heuristic plug-in and data-splitting baselines. -/
noncomputable def calibUnbiasedStd (eCal : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ eCal i j)

theorem calibUnbiasedStd_def (eCal : Fin n → Fin d → ℝ) :
    calibUnbiasedStd eCal =
      fun j ↦ ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ eCal i j) := by rfl

@[simp, grind =]
theorem calibUnbiasedStd_apply (eCal : Fin n → Fin d → ℝ) (j : Fin d) :
    calibUnbiasedStd eCal j = ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ eCal i j) := by rfl

/-- Heuristic plug-in standardized prediction set $\hat{C}^{\mathrm{pi}}(x)$. -/
noncomputable def plugInPredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) : Set (Fin d → ℝ) :=
  let μ := calibMean eCal
  let σ := calibUnbiasedStd eCal
  let q := conformalQuantile α (fun i ↦ stdMaxScore μ σ (eCal i))
  thresholdPredSet EFn (affineThreshold μ σ q) x

theorem plugInPredSet_def [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) :
    plugInPredSet EFn eCal α x =
      thresholdPredSet EFn
        (affineThreshold (calibMean eCal) (calibUnbiasedStd eCal)
          (conformalQuantile α
            (fun i ↦ stdMaxScore (calibMean eCal) (calibUnbiasedStd eCal) (eCal i)))) x := by rfl

/-- Data-splitting standardized prediction set $\hat{C}^{\mathrm{ds}}(x)$ estimating $(\mu, \sigma)$
on `eSplit₁ : Fin n₁ → Fin d → ℝ` and calibrating conformal quantiles on
`eSplit₂ : Fin n₂ → Fin d → ℝ`. -/
noncomputable def dataSplitPredSet [NeZero d] {n₁ n₂ : ℕ}
    (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eSplit₁ : Fin n₁ → Fin d → ℝ) (eSplit₂ : Fin n₂ → Fin d → ℝ)
    (α : ℝ) (x : X) : Set (Fin d → ℝ) :=
  let μ := calibMean eSplit₁
  let σ := calibUnbiasedStd eSplit₁
  let q := conformalQuantile α (fun i ↦ stdMaxScore μ σ (eSplit₂ i))
  thresholdPredSet EFn (affineThreshold μ σ q) x

theorem dataSplitPredSet_def [NeZero d] {n₁ n₂ : ℕ}
    (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eSplit₁ : Fin n₁ → Fin d → ℝ) (eSplit₂ : Fin n₂ → Fin d → ℝ)
    (α : ℝ) (x : X) :
    dataSplitPredSet EFn eSplit₁ eSplit₂ α x =
      thresholdPredSet EFn
        (affineThreshold (calibMean eSplit₁) (calibUnbiasedStd eSplit₁)
          (conformalQuantile α
            (fun i ↦ stdMaxScore (calibMean eSplit₁) (calibUnbiasedStd eSplit₁)
              (eSplit₂ i)))) x := by rfl

/-- Transductive oracle empirical mean $\hat{\mu}^{\mathrm{oracle}}_j = \frac{1}{n+1}
\sum_{i=1}^{n+1} E^i_j$. -/
noncomputable def oracleMean (eFull : Fin (n + 1) → Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ ProbabilityTheory.sampleMean (fun i ↦ eFull i j)

theorem oracleMean_def (eFull : Fin (n + 1) → Fin d → ℝ) :
    oracleMean eFull = fun j ↦ ProbabilityTheory.sampleMean (fun i ↦ eFull i j) := by rfl

@[simp, grind =]
theorem oracleMean_apply (eFull : Fin (n + 1) → Fin d → ℝ) (j : Fin d) :
    oracleMean eFull j = ProbabilityTheory.sampleMean (fun i ↦ eFull i j) := by rfl

/-- Transductive oracle empirical standard deviation $\hat{\sigma}^{\mathrm{oracle}}_j =
\sqrt{\frac{1}{n} \sum_{i=1}^{n+1} (E^i_j - \hat{\mu}^{\mathrm{oracle}}_j)^2}$ built on
`ProbabilityTheory.unbiasedSampleStdDev`. -/
noncomputable def oracleStd (eFull : Fin (n + 1) → Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ eFull i j)

theorem oracleStd_def (eFull : Fin (n + 1) → Fin d → ℝ) :
    oracleStd eFull = fun j ↦ ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ eFull i j) := by rfl

@[simp, grind =]
theorem oracleStd_apply (eFull : Fin (n + 1) → Fin d → ℝ) (j : Fin d) :
    oracleStd eFull j = ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ eFull i j) := by rfl

/-- Transductive oracle standardized non-conformity score $S^i_{\mathrm{oracle}} =
\Phi(E^i; \hat{\mu}^{\mathrm{oracle}}, \hat{\sigma}^{\mathrm{oracle}})$. -/
noncomputable def oracleScore [NeZero d] (eFull : Fin (n + 1) → Fin d → ℝ)
    (i : Fin (n + 1)) : ℝ :=
  stdMaxScore (oracleMean eFull) (oracleStd eFull) (eFull i)

theorem oracleScore_def [NeZero d] (eFull : Fin (n + 1) → Fin d → ℝ) (i : Fin (n + 1)) :
    oracleScore eFull i = stdMaxScore (oracleMean eFull) (oracleStd eFull) (eFull i) := by rfl

/-- Transductive oracle $(1 - \alpha)$ quantile $\hat{Q}^{\mathrm{oracle}}_{1-\alpha} =
\hat{Q}_{1-\alpha}(S^1_{\mathrm{oracle}}, \dots, S^n_{\mathrm{oracle}})$. -/
noncomputable def oracleQuantile [NeZero d] (α : ℝ) (eFull : Fin (n + 1) → Fin d → ℝ) : EReal :=
  conformalQuantile α (fun i : Fin n ↦ oracleScore eFull i.castSucc)

theorem oracleQuantile_def [NeZero d] (α : ℝ) (eFull : Fin (n + 1) → Fin d → ℝ) :
    oracleQuantile α eFull =
      conformalQuantile α (fun i : Fin n ↦ oracleScore eFull i.castSucc) := by rfl

/-- Transductive oracle hyper-rectangular prediction set $\hat{C}^{\mathrm{oracle}}(x)$. -/
noncomputable def oraclePredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eFull : Fin (n + 1) → Fin d → ℝ) (α : ℝ) (x : X) : Set (Fin d → ℝ) :=
  thresholdPredSet EFn
    (affineThreshold (oracleMean eFull) (oracleStd eFull) (oracleQuantile α eFull)) x

theorem oraclePredSet_def [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eFull : Fin (n + 1) → Fin d → ℝ) (α : ℝ) (x : X) :
    oraclePredSet EFn eFull α x =
      thresholdPredSet EFn
        (affineThreshold (oracleMean eFull) (oracleStd eFull) (oracleQuantile α eFull)) x := by rfl

@[simp, grind =]
theorem mem_oraclePredSet_iff [NeZero d] {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)}
    {eFull : Fin (n + 1) → Fin d → ℝ} {α : ℝ} {x : X} {y : Fin d → ℝ} :
    y ∈ oraclePredSet EFn eFull α x ↔
      ∀ j, 0 ≤ EFn x y j ∧
        (EFn x y j : EReal) ≤
          affineThreshold (oracleMean eFull) (oracleStd eFull) (oracleQuantile α eFull) j := by
  rw [oraclePredSet_def, mem_thresholdPredSet_iff]

/-- Placeholder augmented mean $\hat{\mu}_j(z) = \frac{1}{n+1}(\sum_{i=1}^n E^i_j + z)$ when a
candidate scalar residual $z$ is appended to coordinate $j$. -/
noncomputable def placeholderMean (eCal : Fin n → Fin d → ℝ) (j : Fin d) (z : ℝ) : ℝ :=
  ProbabilityTheory.sampleMean (Fin.snoc (fun i ↦ eCal i j) z)

theorem placeholderMean_def (eCal : Fin n → Fin d → ℝ) (j : Fin d) (z : ℝ) :
    placeholderMean eCal j z =
      ProbabilityTheory.sampleMean (Fin.snoc (fun i ↦ eCal i j) z) := by rfl

@[simp, grind =]
theorem placeholderMean_eq_sum (eCal : Fin n → Fin d → ℝ) (j : Fin d) (z : ℝ) :
    placeholderMean eCal j z = ((∑ i : Fin n, eCal i j) + z) / ((n : ℝ) + 1) := by
  rw [placeholderMean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin,
    Fin.sum_univ_castSucc]
  simp [Nat.cast_add, Nat.cast_one]

theorem placeholderMean_eq_calibMean (hn : 0 < n) (eCal : Fin n → Fin d → ℝ) (j : Fin d) (z : ℝ) :
    placeholderMean eCal j z = ((n : ℝ) * calibMean eCal j + z) / ((n : ℝ) + 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [placeholderMean_eq_sum, calibMean_apply, ProbabilityTheory.sampleMean_apply,
    Fintype.card_fin, mul_div_cancel₀ _ hn_ne]

/-- Placeholder augmented standard deviation
$\hat{\sigma}_j(z) = \sqrt{\frac{1}{n}(\sum_{i=1}^n (E^i_j - \hat{\mu}_j(z))^2 +
(z - \hat{\mu}_j(z))^2)}$ built on `ProbabilityTheory.unbiasedSampleStdDev`. -/
noncomputable def placeholderStd (eCal : Fin n → Fin d → ℝ) (j : Fin d) (z : ℝ) : ℝ :=
  ProbabilityTheory.unbiasedSampleStdDev (Fin.snoc (fun i ↦ eCal i j) z)

theorem placeholderStd_def (eCal : Fin n → Fin d → ℝ) (j : Fin d) (z : ℝ) :
    placeholderStd eCal j z =
      ProbabilityTheory.unbiasedSampleStdDev (Fin.snoc (fun i ↦ eCal i j) z) := by rfl

/-- Evaluating `placeholderMean` at the true test residual $E^{n+1}_j$ recovers `oracleMean`. -/
theorem placeholderMean_eval_last (eFull : Fin (n + 1) → Fin d → ℝ) (j : Fin d) :
    placeholderMean (fun i : Fin n ↦ eFull i.castSucc) j (eFull (Fin.last n) j) =
      oracleMean eFull j := by
  rw [placeholderMean_def, oracleMean_apply]
  congr 1
  ext k
  refine Fin.lastCases (by simp) (fun i ↦ by simp) k

/-- Evaluating `placeholderStd` at the true test residual $E^{n+1}_j$ recovers `oracleStd`. -/
theorem placeholderStd_eval_last (eFull : Fin (n + 1) → Fin d → ℝ) (j : Fin d) :
    placeholderStd (fun i : Fin n ↦ eFull i.castSucc) j (eFull (Fin.last n) j) =
      oracleStd eFull j := by
  rw [placeholderStd_def, oracleStd_apply]
  congr 1
  ext k
  refine Fin.lastCases (by simp) (fun i ↦ by simp) k

/-- Permutation invariance of `oracleMean` across all $n + 1$ observations. -/
@[simp, grind =]
theorem oracleMean_comp_perm (eFull : Fin (n + 1) → Fin d → ℝ) (π : Equiv.Perm (Fin (n + 1))) :
    oracleMean (eFull ∘ π) = oracleMean eFull := by
  ext j
  simpa [oracleMean_apply, Function.comp_def] using
    ProbabilityTheory.sampleMean_comp_equiv π (fun i ↦ eFull i j)

/-- Permutation invariance of `oracleStd` across all $n + 1$ observations. -/
@[simp, grind =]
theorem oracleStd_comp_perm (eFull : Fin (n + 1) → Fin d → ℝ) (π : Equiv.Perm (Fin (n + 1))) :
    oracleStd (eFull ∘ π) = oracleStd eFull := by
  ext j
  simpa [oracleStd_apply, Function.comp_def] using
    ProbabilityTheory.unbiasedSampleStdDev_comp_equiv π (fun i ↦ eFull i j)

/-- Non-negativity of `calibMean` for non-negative calibration residuals. -/
theorem calibMean_nonneg {eCal : Fin n → Fin d → ℝ} (h : ∀ i j, 0 ≤ eCal i j) (j : Fin d) :
    0 ≤ calibMean eCal j := by
  rw [calibMean_apply, ProbabilityTheory.sampleMean_apply]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ h i j) (Nat.cast_nonneg _)

/-- Strict positivity of `calibMean` when $n > 0$ and calibration residuals are positive. -/
theorem calibMean_pos {eCal : Fin n → Fin d → ℝ} (hn : 0 < n) (h : ∀ i j, 0 < eCal i j)
    (j : Fin d) :
    0 < calibMean eCal j := by
  rw [calibMean_apply, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
  have hsum : 0 < ∑ i : Fin n, eCal i j :=
    Finset.sum_pos (fun i _ ↦ h i j) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  exact div_pos hsum (Nat.cast_pos.mpr hn)

/-- Non-negativity of `calibStd`. -/
theorem calibStd_nonneg (eCal : Fin n → Fin d → ℝ) (j : Fin d) :
    0 ≤ calibStd eCal j := by
  rw [calibStd_apply]
  exact ProbabilityTheory.sampleStdDev_nonneg _

/-- Strict positivity of `calibStd` when $n > 1$ and calibration residuals are pairwise distinct. -/
theorem calibStd_pos_of_distinct {eCal : Fin n → Fin d → ℝ} (hn : 1 < n) {j : Fin d}
    (hdist : Pairwise fun i₁ i₂ : Fin n ↦ eCal i₁ j ≠ eCal i₂ j) :
    0 < calibStd eCal j := by
  rw [calibStd_apply, ProbabilityTheory.sampleStdDev_pos_iff]
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hdist ?_⟩
  simp

/-- Strict positivity of `oracleStd` when $n > 0$ and full residuals are pairwise distinct. -/
theorem oracleStd_pos_of_distinct {eFull : Fin (n + 1) → Fin d → ℝ} (hn : 0 < n) {j : Fin d}
    (hdist : Pairwise fun i₁ i₂ : Fin (n + 1) ↦ eFull i₁ j ≠ eFull i₂ j) :
    0 < oracleStd eFull j := by
  rw [oracleStd_apply, ProbabilityTheory.unbiasedSampleStdDev_pos_iff]
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hdist ?_⟩
  simp

end StandardizationStats

/-! ### Auxiliary Variance Update and Standardized Deviation Lemmas -/

section AuxiliaryLemmas

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-- One-point sample variance update identity: for $n \ge 1$, appending $z \in \mathbb{R}$ to
$x = (x^1, \dots, x^n)$ yields
$\hat{\sigma}^2(z) = \frac{(z - \bar{x}^n)^2}{n + 1} + \frac{1}{n} \sum_{i=1}^n (x^i -
\bar{x}^n)^2$. -/
theorem unbiasedSampleStdDev_snoc_sq_eq (hn : 0 < n) (x : Fin n → ℝ) (z : ℝ) :
    ProbabilityTheory.unbiasedSampleStdDev (Fin.snoc x z) ^ 2 =
      (z - ProbabilityTheory.sampleMean x) ^ 2 / ((n : ℝ) + 1) +
        (∑ i : Fin n, (x i - ProbabilityTheory.sampleMean x) ^ 2) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [ProbabilityTheory.unbiasedSampleStdDev_sq, ProbabilityTheory.unbiasedSampleVariance_def,
    Fintype.card_fin]
  have hcard : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hcard]
  let xExt : Fin (n + 1) → ℝ := Fin.snoc x z
  let μn := ProbabilityTheory.sampleMean x
  let μn1 := ProbabilityTheory.sampleMean xExt
  have hsum_x : ∑ i : Fin n, x i = (n : ℝ) * μn := by
    change ∑ i : Fin n, x i = (n : ℝ) * ((∑ i : Fin n, x i) / (Fintype.card (Fin n) : ℝ))
    rw [Fintype.card_fin, mul_div_cancel₀ _ hn_ne]
  have hμn1 : μn1 = ((n : ℝ) * μn + z) / ((n : ℝ) + 1) := by
    change (∑ k : Fin (n + 1), xExt k) / (Fintype.card (Fin (n + 1)) : ℝ) =
      ((n : ℝ) * μn + z) / ((n : ℝ) + 1)
    rw [Fintype.card_fin, Fin.sum_univ_castSucc]
    simp [xExt, hsum_x, Nat.cast_add, Nat.cast_one]
  have hsum_center : ∑ i : Fin n, (x i - μn) = 0 := by
    simpa [μn] using ProbabilityTheory.sum_centerVec x
  have hsplit : ∑ k : Fin (n + 1), (xExt k - μn1) ^ 2 =
      (∑ i : Fin n, (x i - μn) ^ 2) + (n : ℝ) * (μn - μn1) ^ 2 + (z - μn1) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp only [xExt, Fin.snoc_castSucc, Fin.snoc_last]
    have hexp : ∑ i : Fin n, (x i - μn1) ^ 2 =
        (∑ i : Fin n, (x i - μn) ^ 2) + 2 * (μn - μn1) * (∑ i : Fin n, (x i - μn)) +
          (n : ℝ) * (μn - μn1) ^ 2 := by
      have hterm : ∀ i : Fin n, (x i - μn1) ^ 2 =
          (x i - μn) ^ 2 + 2 * (μn - μn1) * (x i - μn) + (μn - μn1) ^ 2 := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hsum_center, mul_zero, add_zero]
  change (∑ k : Fin (n + 1), (xExt k - μn1) ^ 2) / (n : ℝ) =
    (z - μn) ^ 2 / ((n : ℝ) + 1) + (∑ i : Fin n, (x i - μn) ^ 2) / (n : ℝ)
  rw [hsplit, hμn1]
  field_simp [hn_ne, hn1_ne]
  ring

/-- Coordinatewise `placeholderStd` form of the one-point sample variance update identity:
$\hat{\sigma}_j(z)^2 = \frac{(z - \hat{\mu}_j)^2}{n + 1} + \hat{\sigma}_j^2$. -/
theorem placeholderStd_sq_eq (hn : 0 < n) (eCal : Fin n → Fin d → ℝ) (j : Fin d) (z : ℝ) :
    placeholderStd eCal j z ^ 2 =
      (z - calibMean eCal j) ^ 2 / ((n : ℝ) + 1) + calibStd eCal j ^ 2 := by
  rw [placeholderStd_def, unbiasedSampleStdDev_snoc_sq_eq hn, calibMean_apply, calibStd_apply,
    ProbabilityTheory.sampleStdDev_sq, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_def, Fintype.card_fin]

/-- Explicit closed form $\hat{\sigma}_j(z) = \sqrt{\frac{(z - \hat{\mu}_j)^2}{n + 1} +
\hat{\sigma}_j^2}$ for $n \ge 1$. -/
theorem placeholderStd_eq_sqrt (hn : 0 < n) (eCal : Fin n → Fin d → ℝ) (j : Fin d) (z : ℝ) :
    placeholderStd eCal j z =
      √((z - calibMean eCal j) ^ 2 / ((n : ℝ) + 1) + calibStd eCal j ^ 2) := by
  have hnonneg : 0 ≤ placeholderStd eCal j z := by
    rw [placeholderStd_def]; exact ProbabilityTheory.unbiasedSampleStdDev_nonneg _
  rw [← Real.sqrt_sq hnonneg, placeholderStd_sq_eq hn]

/-- Deterministic monotonicity of the augmented sample standard deviation with respect to distance
from the calibration mean $|z - \bar{x}^n|$. -/
theorem placeholderStd_le_of_abs_sub_le (hn : 0 < n) (x : Fin n → ℝ) {z z' : ℝ}
    (h : |z - ProbabilityTheory.sampleMean x| ≤ |z' - ProbabilityTheory.sampleMean x|) :
    ProbabilityTheory.unbiasedSampleStdDev (Fin.snoc x z) ≤
      ProbabilityTheory.unbiasedSampleStdDev (Fin.snoc x z') := by
  have hsq : (z - ProbabilityTheory.sampleMean x) ^ 2 ≤
      (z' - ProbabilityTheory.sampleMean x) ^ 2 := by
    rw [← sq_abs (z - _), ← sq_abs (z' - _)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hn1_nonneg : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hstd_sq : ProbabilityTheory.unbiasedSampleStdDev (Fin.snoc x z) ^ 2 ≤
      ProbabilityTheory.unbiasedSampleStdDev (Fin.snoc x z') ^ 2 := by
    rw [unbiasedSampleStdDev_snoc_sq_eq hn x z, unbiasedSampleStdDev_snoc_sq_eq hn x z']
    linarith [div_le_div_of_nonneg_right hsq hn1_nonneg]
  exact le_of_sq_le_sq hstd_sq (ProbabilityTheory.unbiasedSampleStdDev_nonneg _)

/-- Almost-sure monotonicity of the augmented sample standard deviation when
$|X^{n+1} - \bar{X}^n| \le |\tilde{X}^{n+1} - \bar{X}^n|$ almost surely. -/
theorem placeholderStd_mono_ae {P : Measure Ω} (hn : 0 < n)
    (XCal : Fin n → Ω → ℝ) (XNew XNew' : Ω → ℝ)
    (h : ∀ᵐ ω ∂P, |XNew ω - ProbabilityTheory.sampleMean (fun i ↦ XCal i ω)| ≤
      |XNew' ω - ProbabilityTheory.sampleMean (fun i ↦ XCal i ω)|) :
    ∀ᵐ ω ∂P, ProbabilityTheory.unbiasedSampleStdDev (Fin.snoc (fun i ↦ XCal i ω) (XNew ω)) ≤
      ProbabilityTheory.unbiasedSampleStdDev (Fin.snoc (fun i ↦ XCal i ω) (XNew' ω)) :=
  h.mono fun _ hω ↦ placeholderStd_le_of_abs_sub_le hn _ hω

/-- Almost-sure Bessel Samuelson z-score bound: for $X^1, \dots, X^{n+1}$,
$|(X^i - \bar{X}^{n+1}) / \bar{S}^{n+1}| \le n / \sqrt{n + 1}$ almost surely. -/
theorem abs_zscore_le_ae (P : Measure Ω) (XFull : Fin (n + 1) → Ω → ℝ) (i : Fin (n + 1)) :
    ∀ᵐ ω ∂P,
      |(XFull i ω - ProbabilityTheory.sampleMean (fun k ↦ XFull k ω)) /
          ProbabilityTheory.unbiasedSampleStdDev (fun k ↦ XFull k ω)| ≤
        (n : ℝ) / √((n : ℝ) + 1) := by
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  have h := ProbabilityTheory.abs_centerVec_div_unbiasedSampleStdDev_le (fun k ↦ XFull k ω) i
  simpa [ProbabilityTheory.centerVec_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using h

/-- Strict almost-sure Bessel Samuelson z-score bound: when $n > 1$ and $X^1, \dots, X^{n+1}$ are
almost surely pairwise distinct, $|(X^i - \bar{X}^{n+1}) / \bar{S}^{n+1}| < n / \sqrt{n + 1}$
almost surely for every $i \in [n + 1]$. -/
theorem abs_zscore_lt_ae {P : Measure Ω} (hn : 1 < n) (XFull : Fin (n + 1) → Ω → ℝ)
    (hdist : ∀ᵐ ω ∂P, Pairwise fun i₁ i₂ : Fin (n + 1) ↦ XFull i₁ ω ≠ XFull i₂ ω)
    (i : Fin (n + 1)) :
    ∀ᵐ ω ∂P,
      |(XFull i ω - ProbabilityTheory.sampleMean (fun k ↦ XFull k ω)) /
          ProbabilityTheory.unbiasedSampleStdDev (fun k ↦ XFull k ω)| <
        (n : ℝ) / √((n : ℝ) + 1) := by
  filter_upwards [hdist] with ω hω
  let x : Fin (n + 1) → ℝ := fun k ↦ XFull k ω
  have hle : |ProbabilityTheory.centerVec x i / ProbabilityTheory.unbiasedSampleStdDev x| ≤
      (n : ℝ) / √((n : ℝ) + 1) := by
    simpa [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      ProbabilityTheory.abs_centerVec_div_unbiasedSampleStdDev_le x i
  have hvar_pos : 0 < ProbabilityTheory.unbiasedSampleVariance x := by
    rw [ProbabilityTheory.unbiasedSampleVariance_pos_iff]
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hω (by simp [Fin.ext_iff])⟩
  have hne : |ProbabilityTheory.centerVec x i / ProbabilityTheory.unbiasedSampleStdDev x| ≠
      (n : ℝ) / √((n : ℝ) + 1) := by
    intro heq
    have heq' : |ProbabilityTheory.centerVec x i / ProbabilityTheory.unbiasedSampleStdDev x| =
        ((Fintype.card (Fin (n + 1)) - 1 : ℕ) : ℝ) / √(Fintype.card (Fin (n + 1)) : ℝ) := by
      simpa [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using heq
    have hconst := (ProbabilityTheory.abs_centerVec_div_unbiasedSampleStdDev_eq_iff hvar_pos i).mp
      heq'
    let a : Fin (n + 1) := ⟨if (i : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩
    let b : Fin (n + 1) := ⟨if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then 2 else 1, by split_ifs <;> omega⟩
    have ha : a ≠ i := by
      intro h; have hv := congrArg Fin.val h; dsimp [a] at hv; split_ifs at hv <;> omega
    have hb : b ≠ i := by
      intro h; have hv := congrArg Fin.val h; dsimp [b] at hv; split_ifs at hv <;> omega
    have hab : a ≠ b := by
      intro h; have hv := congrArg Fin.val h; dsimp [a, b] at hv; split_ifs at hv <;> omega
    exact hω hab (hconst a b ha hb)
  simpa [x, ProbabilityTheory.centerVec_apply] using lt_of_le_of_ne hle hne

end AuxiliaryLemmas

end Papers.arxiv_2512_15383
