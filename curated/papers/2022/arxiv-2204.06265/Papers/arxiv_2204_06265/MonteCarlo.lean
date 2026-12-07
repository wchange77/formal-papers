module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Aspeel, Amaury Gouverneur, Raphaël M. Jungers, and Benoit Macq, "Optimal Intermittent
Particle Filter", arXiv:2204.06265 (v1), https://arxiv.org/abs/2204.06265, DOI
https://doi.org/10.1109/TSP.2022.3179877. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.MonteCarlo.SampleAverage
public import Papers.arxiv_2204_06265.DynamicProgramming

/-!
# Monte Carlo Objective Estimation (`arXiv:2204.06265`)

Formalization of Section 2.3.2 of Aspeel,
Gouverneur, Jungers, and Macq (`arXiv:2204.06265v1`): tower-property identities rewriting the
conditional and unconditional expected filtering error variance as expected squared trajectory
errors, together with the Sample Average Approximation (SAA) bridge via
`ProbabilityTheory.saaIndexedObjective` and `ProbabilityTheory.saaOptimalValue` establishing
unbiasedness, $1/K$ variance scaling, Mak–Morton–Wood downward optimization bias, and
Chebyshev sample-complexity bounds.

## Main declarations

- **Tower-property identities**: `Papers.arxiv_2204_06265.condExp_sum_filterErrorVar_eq`,
  `integral_sum_filterErrorVar_eq`, `onlineCandidateCost_ae_eq_condExp_trajectorySquaredError`,
  `offlineScheduleCost_eq_integral_trajectorySquaredError`.
- **Monte Carlo estimator and admissible domain**: `trajectorySquaredError`,
  `trajectorySquaredError_def`, `trajectorySquaredError_apply`, `trajectorySquaredError_nonneg`,
  `mcScenarioCost`, `mcScenarioCost_def`, `mcScenarioCost_apply`, `mcScheduleCostEstimator`,
  `mcScheduleCostEstimator_def`, `mcScheduleCostEstimator_eq`, `admissibleScheduleFinset`,
  `mem_admissibleScheduleFinset_iff`, `admissibleScheduleFinset_nonempty`,
  `card_admissibleScheduleFinset`, `mcOptimalValue`, `mcOptimalValue_def`.
- **SAA statistical guarantees**: `integral_mcScheduleCostEstimator_eq`,
  `variance_mcScheduleCostEstimator_eq`, `integral_mcOptimalValue_le_inf'_integral`,
  `integral_mcOptimalValue_admissible_le_inf'_integral`, `measureReal_abs_mcOptimalValue_sub_gt_le`,
  `measureReal_abs_mcOptimalValue_admissible_sub_gt_le`.

## Source correspondence

- `main.tex` (`arXiv:2204.06265v1`), Section 2.3.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_06265

open Filter MeasureTheory ProbabilityTheory

open scoped ENNReal

/-! ### Monte Carlo objective estimation and tower-property identity -/

section MonteCarlo

private lemma le_prevTime_of_mem : ∀ {ts : List ℕ}, ts.Pairwise (· < ·) →
    ∀ s ∈ ts, s ≤ prevTime ts
  | [], _, _, hs => by simp at hs
  | [a], _, s, hs => by rw [List.mem_singleton.mp hs]; simp [prevTime_def]
  | a :: b :: t, hpw, s, hs => by
    have htail := le_prevTime_of_mem (List.pairwise_cons.mp hpw).2
    have hlast : prevTime (a :: b :: t) = prevTime (b :: t) := by simp [prevTime_def]
    rw [hlast]
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact ((List.pairwise_cons.mp hpw).1 b (by simp)).le.trans (htail b (by simp))
    · exact htail s hs'

private lemma obsSigma_le_causalObsSigma_of_le {Ω Y : Type*} [MeasurableSpace Y]
    (y : ℕ → Ω → Y) {ts ext : List ℕ} (hts : ts.Pairwise (· < ·)) {t : ℕ}
    (hle : prevTime ts ≤ t) : obsSigma y ts ≤ causalObsSigma y (ts ++ ext) t := by
  rw [obsSigma_def, causalObsSigma_def]; refine iSup₂_le fun s hs ↦ ?_
  rw [List.mem_toFinset] at hs
  exact le_iSup₂ (f := fun u _ ↦ MeasurableSpace.comap (fun ω ↦ y u ω) inferInstance) s
    (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_append_left ext hs),
      (le_prevTime_of_mem hts s hs).trans hle⟩)

private lemma condExp_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (m : MeasurableSpace Ω)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hfun]
    filter_upwards [condExp_add ha_int hs_int m,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with ω hadd hsum
    simp only [Pi.add_apply] at hadd; rw [hadd, hsum, Finset.sum_insert ha]

/-- Tower-property simplification of future expected mean square error conditioned on `y(ts)`. -/
theorem condExp_sum_filterErrorVar_eq {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] (y : ℕ → Ω → Y) (z : ℕ → Ω → Z) {T : ℕ}
    {ts ext : List ℕ} (hts : ts.Pairwise (· < ·))
    (hy : ∀ s ∈ ts ++ ext, s ≤ T → Measurable (y s))
    (hz : ∀ t ∈ Finset.Icc (prevTime ts) T, MemLp (z t) 2 μ) :
    μ[fun ω ↦ ∑ t ∈ Finset.Icc (prevTime ts) T, filterErrorVar μ y z t (ts ++ ext) ω |
        obsSigma y ts] =ᵐ[μ]
      μ[fun ω ↦ ∑ t ∈ Finset.Icc (prevTime ts) T,
          ‖z t ω - filterEstimate μ y z t (ts ++ ext) ω‖ ^ 2 | obsSigma y ts] := by
  have hL := condExp_finsetSum (Finset.Icc (prevTime ts) T)
    (fun t ω ↦ filterErrorVar μ y z t (ts ++ ext) ω) (obsSigma y ts)
    (fun t _ ↦ integrable_filterErrorVar μ y z t (ts ++ ext))
  have hR := condExp_finsetSum (Finset.Icc (prevTime ts) T)
    (fun t ω ↦ ‖z t ω - filterEstimate μ y z t (ts ++ ext) ω‖ ^ 2) (obsSigma y ts)
    (fun t ht ↦ integrable_sq_sub_filterEstimate (hz t ht))
  have hterm : ∀ t ∈ Finset.Icc (prevTime ts) T,
      μ[filterErrorVar μ y z t (ts ++ ext) | obsSigma y ts] =ᵐ[μ]
        μ[fun ω ↦ ‖z t ω - filterEstimate μ y z t (ts ++ ext) ω‖ ^ 2 | obsSigma y ts] := by
    intro t ht; rw [Finset.mem_Icc] at ht; rw [filterErrorVar_def]
    exact condExp_condExp_of_le (obsSigma_le_causalObsSigma_of_le y hts ht.1)
      (causalObsSigma_le fun s hs hst ↦ hy s hs (hst.trans ht.2))
  have hsum :
      (fun ω ↦ ∑ t ∈ Finset.Icc (prevTime ts) T,
          μ[filterErrorVar μ y z t (ts ++ ext) | obsSigma y ts] ω) =ᵐ[μ]
        (fun ω ↦ ∑ t ∈ Finset.Icc (prevTime ts) T,
          μ[fun ω ↦ ‖z t ω - filterEstimate μ y z t (ts ++ ext) ω‖ ^ 2 | obsSigma y ts] ω) := by
    filter_upwards [(Filter.eventually_all_finset (Finset.Icc (prevTime ts) T)).mpr hterm] with
      ω hω
    exact Finset.sum_congr rfl hω
  exact hL.trans (hsum.trans hR.symm)

/-- Unconditional expectation of summed conditional error variance equals expected squared error. -/
theorem integral_sum_filterErrorVar_eq {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] (y : ℕ → Ω → Y) (z : ℕ → Ω → Z) (T : ℕ)
    (sch : List ℕ) (hy : ∀ s ∈ sch, s ≤ T → Measurable (y s))
    (hz : ∀ t ∈ Finset.Icc 0 T, MemLp (z t) 2 μ) :
    ∫ ω, ∑ t ∈ Finset.Icc 0 T, filterErrorVar μ y z t sch ω ∂μ =
      ∫ ω, ∑ t ∈ Finset.Icc 0 T, ‖z t ω - filterEstimate μ y z t sch ω‖ ^ 2 ∂μ := by
  rw [integral_finsetSum _ (fun t _ ↦ integrable_filterErrorVar μ y z t sch),
    integral_finsetSum _ (fun t ht ↦ integrable_sq_sub_filterEstimate (hz t ht))]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  exact integral_filterErrorVar (fun s hs hst ↦ hy s hs (hst.trans (Finset.mem_Icc.mp ht).2))

/-- Cumulative squared trajectory error $\sum_{t = t_0}^T \|z(t) - \hat{z}(t)\|^2$. -/
def trajectorySquaredError {Z : Type*} [NormedAddCommGroup Z] (z zHat : ℕ → Z) (t0 T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc t0 T, ‖z t - zHat t‖ ^ 2

/-- Definitional unfolding of `trajectorySquaredError`. -/
lemma trajectorySquaredError_def {Z : Type*} [NormedAddCommGroup Z] (z zHat : ℕ → Z)
    (t0 T : ℕ) :
    trajectorySquaredError z zHat t0 T = ∑ t ∈ Finset.Icc t0 T, ‖z t - zHat t‖ ^ 2 := rfl

/-- Pointwise formula for `trajectorySquaredError`. -/
@[simp, grind =] lemma trajectorySquaredError_apply {Z : Type*} [NormedAddCommGroup Z]
    (z zHat : ℕ → Z) (t0 T : ℕ) :
    trajectorySquaredError z zHat t0 T = ∑ t ∈ Finset.Icc t0 T, ‖z t - zHat t‖ ^ 2 := rfl

/-- Nonnegativity of `trajectorySquaredError`. -/
theorem trajectorySquaredError_nonneg {Z : Type*} [NormedAddCommGroup Z] (z zHat : ℕ → Z)
    (t0 T : ℕ) : 0 ≤ trajectorySquaredError z zHat t0 T :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Scenario integrand for `saaIndexedObjective` evaluating schedule `sch` on a sampled draw. -/
def mcScenarioCost {Z : Type*} [NormedAddCommGroup Z] (t0 T : ℕ) (sch : List ℕ)
    (sample : (ℕ → Z) × (List ℕ → ℕ → Z)) : ℝ :=
  trajectorySquaredError sample.1 (sample.2 sch) t0 T

/-- Definitional unfolding of `mcScenarioCost`. -/
lemma mcScenarioCost_def {Z : Type*} [NormedAddCommGroup Z] (t0 T : ℕ) (sch : List ℕ)
    (sample : (ℕ → Z) × (List ℕ → ℕ → Z)) :
    mcScenarioCost t0 T sch sample = trajectorySquaredError sample.1 (sample.2 sch) t0 T := rfl

/-- Pointwise evaluation of `mcScenarioCost`. -/
@[simp, grind =] lemma mcScenarioCost_apply {Z : Type*} [NormedAddCommGroup Z] (t0 T : ℕ)
    (sch : List ℕ) (sample : (ℕ → Z) × (List ℕ → ℕ → Z)) :
    mcScenarioCost t0 T sch sample = ∑ t ∈ Finset.Icc t0 T, ‖sample.1 t - sample.2 sch t‖ ^ 2 :=
  rfl

/-- Monte Carlo objective estimator over `K` draws via `ProbabilityTheory.saaIndexedObjective`. -/
noncomputable def mcScheduleCostEstimator {Z : Type*} [NormedAddCommGroup Z] {K : ℕ}
    (t0 T : ℕ) (zDraws : Fin K → ℕ → Z) (zHatDraws : List ℕ → Fin K → ℕ → Z)
    (sch : List ℕ) : ℝ :=
  saaIndexedObjective (mcScenarioCost t0 T) (fun k ↦ (zDraws k, fun s t ↦ zHatDraws s k t)) sch

/-- Definitional bridge from `mcScheduleCostEstimator` to `saaIndexedObjective`. -/
lemma mcScheduleCostEstimator_def {Z : Type*} [NormedAddCommGroup Z] {K : ℕ} (t0 T : ℕ)
    (zDraws : Fin K → ℕ → Z) (zHatDraws : List ℕ → Fin K → ℕ → Z) (sch : List ℕ) :
    mcScheduleCostEstimator t0 T zDraws zHatDraws sch =
      saaIndexedObjective (mcScenarioCost t0 T) (fun k ↦ (zDraws k, fun s t ↦ zHatDraws s k t))
        sch := rfl

/-- Explicit empirical-average formula for `mcScheduleCostEstimator`. -/
theorem mcScheduleCostEstimator_eq {Z : Type*} [NormedAddCommGroup Z] {K : ℕ} (t0 T : ℕ)
    (zDraws : Fin K → ℕ → Z) (zHatDraws : List ℕ → Fin K → ℕ → Z) (sch : List ℕ) :
    mcScheduleCostEstimator t0 T zDraws zHatDraws sch =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.Icc t0 T, ‖zDraws k t - zHatDraws sch k t‖ ^ 2 := by
  rw [mcScheduleCostEstimator_def, saaIndexedObjective_apply, Fintype.card_fin]
  simp only [mcScenarioCost_apply]

/-- Finset of all admissible measurement schedules of length `N` in `{0, ..., T}`. -/
def admissibleScheduleFinset (T N : ℕ) : Finset (List ℕ) :=
  (continuationsList T N []).toFinset

/-- Membership in `admissibleScheduleFinset T N` characterizes `IsAdmissibleSchedule T N`. -/
@[simp, grind =] lemma mem_admissibleScheduleFinset_iff (T N : ℕ) (sch : List ℕ) :
    sch ∈ admissibleScheduleFinset T N ↔ IsAdmissibleSchedule T N sch := by
  rw [admissibleScheduleFinset, List.mem_toFinset, mem_continuationsList_nil_iff]

/-- Whenever `N ≤ T + 1`, `admissibleScheduleFinset T N` is nonempty. -/
theorem admissibleScheduleFinset_nonempty {T N : ℕ} (hN : N ≤ T + 1) :
    (admissibleScheduleFinset T N).Nonempty := by
  obtain ⟨sch, hmem⟩ :=
    List.exists_mem_of_ne_nil _ (continuationsList_ne_nil (isExtendablePrefix_nil hN))
  exact ⟨sch, by simpa [admissibleScheduleFinset] using hmem⟩

/-- The cardinality of `admissibleScheduleFinset T N` equals `Nat.choose (T + 1) N`. -/
theorem card_admissibleScheduleFinset (T N : ℕ) :
    (admissibleScheduleFinset T N).card = Nat.choose (T + 1) N := by
  rw [admissibleScheduleFinset, List.toFinset_card_of_nodup (continuationsList_nodup T N []),
    continuationsList_length_nil]

/-- Minimum of `mcScheduleCostEstimator` over `D`, via `ProbabilityTheory.saaOptimalValue`. -/
noncomputable def mcOptimalValue {Z : Type*} [NormedAddCommGroup Z] {K : ℕ}
    (D : Finset (List ℕ)) (hD : D.Nonempty) (t0 T : ℕ) (zDraws : Fin K → ℕ → Z)
    (zHatDraws : List ℕ → Fin K → ℕ → Z) : ℝ :=
  saaOptimalValue D hD (mcScenarioCost t0 T) (fun k ↦ (zDraws k, fun s t ↦ zHatDraws s k t))

/-- Definitional bridge from `mcOptimalValue` to `saaOptimalValue`. -/
lemma mcOptimalValue_def {Z : Type*} [NormedAddCommGroup Z] {K : ℕ} (D : Finset (List ℕ))
    (hD : D.Nonempty) (t0 T : ℕ) (zDraws : Fin K → ℕ → Z)
    (zHatDraws : List ℕ → Fin K → ℕ → Z) :
    mcOptimalValue D hD t0 T zDraws zHatDraws =
      saaOptimalValue D hD (mcScenarioCost t0 T) (fun k ↦ (zDraws k, fun s t ↦ zHatDraws s k t)) :=
  rfl

/-- Unbiasedness of `mcScheduleCostEstimator` via `integral_saaIndexedObjective_eq`. -/
theorem integral_mcScheduleCostEstimator_eq {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup Z] {K : ℕ} [NeZero K] {t0 T : ℕ} {zDraws : Fin K → Ω → ℕ → Z}
    {zHatDraws : List ℕ → Fin K → Ω → ℕ → Z} {cost : List ℕ → ℝ} {sch : List ℕ}
    (hint : ∀ k : Fin K,
      Integrable (fun ω ↦ trajectorySquaredError (zDraws k ω) (zHatDraws sch k ω) t0 T) μ)
    (hmean : ∀ k : Fin K,
      ∫ ω, trajectorySquaredError (zDraws k ω) (zHatDraws sch k ω) t0 T ∂μ = cost sch) :
    ∫ ω, mcScheduleCostEstimator t0 T (fun k ↦ zDraws k ω) (fun s k ↦ zHatDraws s k ω) sch ∂μ =
      cost sch :=
  integral_saaIndexedObjective_eq (F := mcScenarioCost t0 T)
    (ξ := fun k ω ↦ (zDraws k ω, fun s t ↦ zHatDraws s k ω t)) hint hmean

/-- Variance scaling $\sigma^2 / K$ of `mcScheduleCostEstimator` under pairwise independent
$L^2(\mu)$ draws, via `variance_saaIndexedObjective_eq`. -/
theorem variance_mcScheduleCostEstimator_eq {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup Z] {K : ℕ} [NeZero K] {t0 T : ℕ} {zDraws : Fin K → Ω → ℕ → Z}
    {zHatDraws : List ℕ → Fin K → Ω → ℕ → Z} {sch : List ℕ} {σSq : ℝ}
    (hL2 : ∀ k : Fin K,
      MemLp (fun ω ↦ trajectorySquaredError (zDraws k ω) (zHatDraws sch k ω) t0 T) 2 μ)
    (hindep : Pairwise fun i j ↦
      (fun ω ↦ trajectorySquaredError (zDraws i ω) (zHatDraws sch i ω) t0 T) ⟂ᵢ[μ]
        (fun ω ↦ trajectorySquaredError (zDraws j ω) (zHatDraws sch j ω) t0 T))
    (hvar : ∀ k : Fin K,
      variance (fun ω ↦ trajectorySquaredError (zDraws k ω) (zHatDraws sch k ω) t0 T) μ = σSq) :
    variance (fun ω ↦
        mcScheduleCostEstimator t0 T (fun k ↦ zDraws k ω) (fun s k ↦ zHatDraws s k ω) sch) μ =
      σSq / K := by
  simp only [mcScheduleCostEstimator_def]
  simpa only [Fintype.card_fin] using
    variance_saaIndexedObjective_eq (F := mcScenarioCost t0 T)
      (ξ := fun k ω ↦ (zDraws k ω, fun s t ↦ zHatDraws s k ω t)) hL2 hindep hvar

/-- Mak–Morton–Wood downward optimization bias of `mcOptimalValue` over a nonempty domain `D`,
via `integral_saaOptimalValue_le_inf'_integral`. -/
theorem integral_mcOptimalValue_le_inf'_integral {Ω Z : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup Z] {K : ℕ} {D : Finset (List ℕ)} (hD : D.Nonempty)
    {t0 T : ℕ} {zDraws : Fin K → Ω → ℕ → Z} {zHatDraws : List ℕ → Fin K → Ω → ℕ → Z}
    (hint : ∀ sch ∈ D, ∀ k : Fin K,
      Integrable (fun ω ↦ trajectorySquaredError (zDraws k ω) (zHatDraws sch k ω) t0 T) μ) :
    ∫ ω, mcOptimalValue D hD t0 T (fun k ↦ zDraws k ω) (fun s k ↦ zHatDraws s k ω) ∂μ ≤
      D.inf' hD (fun sch ↦
        ∫ ω, mcScheduleCostEstimator t0 T (fun k ↦ zDraws k ω) (fun s k ↦ zHatDraws s k ω)
          sch ∂μ) :=
  integral_saaOptimalValue_le_inf'_integral hD (F := mcScenarioCost t0 T)
    (ξ := fun k ω ↦ (zDraws k ω, fun s t ↦ zHatDraws s k ω t)) hint

/-- Downward optimization bias of `mcOptimalValue` over all admissible schedules when
`N ≤ T + 1`. -/
theorem integral_mcOptimalValue_admissible_le_inf'_integral {Ω Z : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup Z] {K T N : ℕ} (hN : N ≤ T + 1) {t0 : ℕ}
    {zDraws : Fin K → Ω → ℕ → Z} {zHatDraws : List ℕ → Fin K → Ω → ℕ → Z}
    (hint : ∀ sch, IsAdmissibleSchedule T N sch → ∀ k : Fin K,
      Integrable (fun ω ↦ trajectorySquaredError (zDraws k ω) (zHatDraws sch k ω) t0 T) μ) :
    ∫ ω, mcOptimalValue (admissibleScheduleFinset T N) (admissibleScheduleFinset_nonempty hN)
        t0 T (fun k ↦ zDraws k ω) (fun s k ↦ zHatDraws s k ω) ∂μ ≤
      (admissibleScheduleFinset T N).inf' (admissibleScheduleFinset_nonempty hN) (fun sch ↦
        ∫ ω, mcScheduleCostEstimator t0 T (fun k ↦ zDraws k ω) (fun s k ↦ zHatDraws s k ω)
          sch ∂μ) :=
  integral_mcOptimalValue_le_inf'_integral (admissibleScheduleFinset_nonempty hN)
    fun sch hsch ↦ hint sch ((mem_admissibleScheduleFinset_iff T N sch).mp hsch)

/-- Chebyshev finite-decision tail bound for `mcOptimalValue` over `D`, via
`measureReal_abs_saaOptimalValue_sub_gt_le`. -/
theorem measureReal_abs_mcOptimalValue_sub_gt_le {Ω Z : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup Z] {K : ℕ} [NeZero K]
    {D : Finset (List ℕ)} (hD : D.Nonempty) {t0 T : ℕ}
    {zDraws : Fin K → Ω → ℕ → Z} {zHatDraws : List ℕ → Fin K → Ω → ℕ → Z}
    {cost : List ℕ → ℝ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hL2 : ∀ sch ∈ D, ∀ k : Fin K,
      MemLp (fun ω ↦ trajectorySquaredError (zDraws k ω) (zHatDraws sch k ω) t0 T) 2 μ)
    (hindep : ∀ sch ∈ D, Pairwise fun i j ↦
      (fun ω ↦ trajectorySquaredError (zDraws i ω) (zHatDraws sch i ω) t0 T) ⟂ᵢ[μ]
        (fun ω ↦ trajectorySquaredError (zDraws j ω) (zHatDraws sch j ω) t0 T))
    (hmean : ∀ sch ∈ D, ∀ k : Fin K,
      ∫ ω, trajectorySquaredError (zDraws k ω) (zHatDraws sch k ω) t0 T ∂μ = cost sch)
    (hvar : ∀ sch ∈ D, ∀ k : Fin K,
      variance (fun ω ↦ trajectorySquaredError (zDraws k ω) (zHatDraws sch k ω) t0 T) μ ≤ σSq)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < |mcOptimalValue D hD t0 T (fun k ↦ zDraws k ω)
        (fun s k ↦ zHatDraws s k ω) - D.inf' hD cost|} ≤
      (D.card : ℝ) * σSq / ((K : ℝ) * ε ^ 2) := by
  simp only [mcOptimalValue_def]
  simpa only [Fintype.card_fin] using
    measureReal_abs_saaOptimalValue_sub_gt_le hD (F := mcScenarioCost t0 T)
      (ξ := fun k ω ↦ (zDraws k ω, fun s t ↦ zHatDraws s k ω t))
      hσ hL2 hindep hmean hvar hε

/-- Chebyshev sample-complexity tail bound specialized to `admissibleScheduleFinset T N`, where
`D.card = Nat.choose (T + 1) N`. -/
theorem measureReal_abs_mcOptimalValue_admissible_sub_gt_le {Ω Z : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup Z] {K T N : ℕ} [NeZero K]
    (hN : N ≤ T + 1) {t0 : ℕ} {zDraws : Fin K → Ω → ℕ → Z}
    {zHatDraws : List ℕ → Fin K → Ω → ℕ → Z} {cost : List ℕ → ℝ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hL2 : ∀ sch, IsAdmissibleSchedule T N sch → ∀ k : Fin K,
      MemLp (fun ω ↦ trajectorySquaredError (zDraws k ω) (zHatDraws sch k ω) t0 T) 2 μ)
    (hindep : ∀ sch, IsAdmissibleSchedule T N sch → Pairwise fun i j ↦
      (fun ω ↦ trajectorySquaredError (zDraws i ω) (zHatDraws sch i ω) t0 T) ⟂ᵢ[μ]
        (fun ω ↦ trajectorySquaredError (zDraws j ω) (zHatDraws sch j ω) t0 T))
    (hmean : ∀ sch, IsAdmissibleSchedule T N sch → ∀ k : Fin K,
      ∫ ω, trajectorySquaredError (zDraws k ω) (zHatDraws sch k ω) t0 T ∂μ = cost sch)
    (hvar : ∀ sch, IsAdmissibleSchedule T N sch → ∀ k : Fin K,
      variance (fun ω ↦ trajectorySquaredError (zDraws k ω) (zHatDraws sch k ω) t0 T) μ ≤ σSq)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < |mcOptimalValue (admissibleScheduleFinset T N)
        (admissibleScheduleFinset_nonempty hN) t0 T (fun k ↦ zDraws k ω)
        (fun s k ↦ zHatDraws s k ω) -
        (admissibleScheduleFinset T N).inf' (admissibleScheduleFinset_nonempty hN) cost|} ≤
      (Nat.choose (T + 1) N : ℝ) * σSq / ((K : ℝ) * ε ^ 2) := by
  have hbound := measureReal_abs_mcOptimalValue_sub_gt_le
    (admissibleScheduleFinset_nonempty hN) hσ
    (fun sch hsch ↦ hL2 sch ((mem_admissibleScheduleFinset_iff T N sch).mp hsch))
    (fun sch hsch ↦ hindep sch ((mem_admissibleScheduleFinset_iff T N sch).mp hsch))
    (fun sch hsch ↦ hmean sch ((mem_admissibleScheduleFinset_iff T N sch).mp hsch))
    (fun sch hsch ↦ hvar sch ((mem_admissibleScheduleFinset_iff T N sch).mp hsch)) hε
  rwa [card_admissibleScheduleFinset] at hbound

/-- Explicit bridge equating `onlineCandidateCost` to the conditional expectation of
`trajectorySquaredError` along the intermittent filter estimate. -/
theorem onlineCandidateCost_ae_eq_condExp_trajectorySquaredError {Ω Y Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] {μ : Measure Ω} [IsFiniteMeasure μ] (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T : ℕ} {ts ext : List ℕ} (hts : ts.Pairwise (· < ·))
    (hy : ∀ s ∈ ts ++ ext, s ≤ T → Measurable (y s))
    (hz : ∀ t ∈ Finset.Icc (prevTime ts) T, MemLp (z t) 2 μ) :
    onlineCandidateCost μ y z T ts ext =ᵐ[μ]
      μ[fun ω ↦ trajectorySquaredError (fun t ↦ z t ω)
          (fun t ↦ filterEstimate μ y z t (ts ++ ext) ω) (prevTime ts) T | obsSigma y ts] := by
  rw [onlineCandidateCost_def]
  exact condExp_sum_filterErrorVar_eq y z hts hy hz

/-- Explicit bridge equating `offlineScheduleCost` to the expected `trajectorySquaredError` along
the intermittent filter estimate. -/
theorem offlineScheduleCost_eq_integral_trajectorySquaredError {Ω Y Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] {μ : Measure Ω} [IsFiniteMeasure μ] (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T : ℕ) (sch : List ℕ) (hy : ∀ s ∈ sch, s ≤ T → Measurable (y s))
    (hz : ∀ t ∈ Finset.Icc 0 T, MemLp (z t) 2 μ) :
    offlineScheduleCost μ y z T sch =
      ∫ ω, trajectorySquaredError (fun t ↦ z t ω)
        (fun t ↦ filterEstimate μ y z t sch ω) 0 T ∂μ := by
  rw [offlineScheduleCost_def]
  exact integral_sum_filterErrorVar_eq y z T sch hy hz

end MonteCarlo

end Papers.arxiv_2204_06265
