module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Ahadi, Kamran Paynabar, "Certifying
   Distributionally Robust Decisions from Projection Observations", arXiv:2610.34493 (v1),
   https://arxiv.org/abs/2610.34493v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2610_34493.CertificateRule
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Distributions.Binomial.StochasticOrder

/-!
# Joint Moment Ellipsoid Pivot Statistic, Order-Statistic Calibration, and Coverage

Formalization of the first half of Proposition 3 and Appendix A.6 in Ahadi and Paynabar,
*Certifying Distributionally Robust Decisions from
Projection Observations* (`arXiv:2610.34493v1`, <https://arxiv.org/abs/2610.34493v1>):

1. **Pivot statistic `T_j`**:
   `jointPivotStat`, `jointPivotLaw`, `hasLaw_jointPivotStat`, and
   `hasLaw_jointPivotStat_of_iIndepFun`.
2. **Order-statistic calibration**:
   using `TauCeti.orderStatistic`, `order_stat_calibration_prob`.
3. **Chi-square quantile tails and simultaneous joint-region coverage**:
   `chiSquaredMeasure_quantile_pos`, `measureReal_lt_chiSquaredMeasure_quantile_le`,
   `measureReal_chiSquaredMeasure_quantile_lt_le`, `jointNormalizedSqErr_le_pivotStat`,
   `jointConfidenceSet_coverage`, and `proposition_three_joint_coverage`.

## Main declarations

- `Papers.arxiv_2610_34493.jointPivotStat`, `Papers.arxiv_2610_34493.jointPivotLaw`,
  `Papers.arxiv_2610_34493.hasLaw_jointPivotStat`,
  `Papers.arxiv_2610_34493.hasLaw_jointPivotStat_of_iIndepFun`.
- `Papers.arxiv_2610_34493.order_stat_calibration_prob`.
- `Papers.arxiv_2610_34493.chiSquaredMeasure_quantile_pos`,
  `Papers.arxiv_2610_34493.measureReal_lt_chiSquaredMeasure_quantile_le`,
  `Papers.arxiv_2610_34493.measureReal_chiSquaredMeasure_quantile_lt_le`,
  `Papers.arxiv_2610_34493.jointNormalizedSqErr_le_pivotStat`,
  `Papers.arxiv_2610_34493.jointConfidenceSet_coverage`,
  `Papers.arxiv_2610_34493.proposition_three_joint_coverage`.

## Source correspondence

`main.tex` (`arXiv:2610.34493v1`):

- Section 6 (`\label{prop:joint-coverage}`, lines 484–503) and Appendix A.6 (`\label{app:proof6}`,
  lines 886–899): pivot law, order-statistic calibration, chi-square tails, and simultaneous
  joint ellipsoid coverage.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology unitInterval

namespace Papers.arxiv_2610_34493

/-! ### 1. Pivot Statistic, Order-Statistic Calibration, and Joint Coverage -/

section PivotAndOrderStat

private lemma isProbabilityMeasure_map_of_ae {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → Ω'}
    (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) where
  measure_univ := by
    rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma probReal_compl' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) :
    P.real sᶜ = 1 - P.real s := by
  rw [Measure.real_def, Measure.real_def, prob_compl_eq_one_sub hs,
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]

private lemma one_sub_le_of_measureReal_compl_le' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Set Ω} {δ : ℝ} (hGc : P.real Gᶜ ≤ δ) :
    1 - δ ≤ P.real G := by
  have huniv : P.real Set.univ ≤ P.real G + P.real Gᶜ := by
    have hsub : Set.univ ⊆ G ∪ Gᶜ := fun x _ ↦ em (x ∈ G)
    exact (measureReal_mono hsub).trans (measureReal_union_le G Gᶜ)
  rw [probReal_univ] at huniv
  linarith

/-- Pivot statistic `T_j = ∑_{q ∈ S} [Z_q² + (H_q - ν_q)² / (2 ν_q)]`. -/
def jointPivotStat {Q : Type*} (S : Finset Q) (ν Z H : S → ℝ) : ℝ :=
  ∑ q : S, (Z q ^ 2 + (H q - ν q) ^ 2 / (2 * ν q))

theorem jointPivotStat_def {Q : Type*} (S : Finset Q) (ν Z H : S → ℝ) :
    jointPivotStat S ν Z H = ∑ q : S, (Z q ^ 2 + (H q - ν q) ^ 2 / (2 * ν q)) := by
  rfl

@[simp, grind =]
theorem jointPivotStat_apply {Q : Type*} (S : Finset Q) (ν Z H : S → ℝ) :
    jointPivotStat S ν Z H = ∑ q : S, (Z q ^ 2 + (H q - ν q) ^ 2 / (2 * ν q)) := by
  rfl

theorem jointPivotStat_nonneg {Q : Type*} (S : Finset Q) {ν : S → ℝ} (hν : ∀ q : S, 0 ≤ ν q)
    (Z H : S → ℝ) :
    0 ≤ jointPivotStat S ν Z H := by
  rw [jointPivotStat_def]
  refine Finset.sum_nonneg fun q _ ↦ ?_
  have hq := hν q
  positivity

theorem measurable_jointPivotStat {Q Ω : Type*} [MeasurableSpace Ω] (S : Finset Q) (ν : S → ℝ)
    {Z H : S → Ω → ℝ} (hZ : ∀ q : S, Measurable (Z q)) (hH : ∀ q : S, Measurable (H q)) :
    Measurable fun ω ↦ jointPivotStat S ν (fun q ↦ Z q ω) (fun q ↦ H q ω) := by
  simp only [jointPivotStat_def]
  refine Finset.measurable_sum Finset.univ fun q _ ↦ ?_
  exact ((hZ q).pow_const 2).add (((hH q).sub measurable_const).pow_const 2 |>.div_const _)

/-- Canonical reference law of `jointPivotStat S ν Z H` under independent
`Z_q ~ N(0, 1)` and `H_q ~ χ²_{ν_q}`. -/
def jointPivotLaw {Q : Type*} (S : Finset Q) (ν : S → ℝ) : Measure ℝ :=
  (Measure.pi fun q : S ↦ (gaussianReal 0 1).prod (chiSquaredMeasure (ν q))).map
    fun u : S → ℝ × ℝ ↦ jointPivotStat S ν (fun q ↦ (u q).1) (fun q ↦ (u q).2)

theorem jointPivotLaw_def {Q : Type*} (S : Finset Q) (ν : S → ℝ) :
    jointPivotLaw S ν =
      (Measure.pi fun q : S ↦ (gaussianReal 0 1).prod (chiSquaredMeasure (ν q))).map
        fun u : S → ℝ × ℝ ↦ jointPivotStat S ν (fun q ↦ (u q).1) (fun q ↦ (u q).2) := by
  rfl

private lemma measurable_jointPivotStat_pi {Q : Type*} (S : Finset Q) (ν : S → ℝ) :
    Measurable fun u : S → ℝ × ℝ ↦
      jointPivotStat S ν (fun q ↦ (u q).1) (fun q ↦ (u q).2) :=
  measurable_jointPivotStat S ν
    (fun q ↦ measurable_fst.comp (measurable_pi_apply q))
    (fun q ↦ measurable_snd.comp (measurable_pi_apply q))

theorem isProbabilityMeasure_jointPivotLaw {Q : Type*} (S : Finset Q) {ν : S → ℝ}
    (hν : ∀ q : S, 0 ≤ ν q) :
    IsProbabilityMeasure (jointPivotLaw S ν) := by
  have : ∀ q : S, IsProbabilityMeasure (chiSquaredMeasure (ν q)) :=
    fun q ↦ isProbabilityMeasure_chiSquaredMeasure (hν q)
  rw [jointPivotLaw_def]
  exact isProbabilityMeasure_map_of_ae (measurable_jointPivotStat_pi S ν).aemeasurable

/-- Any mutually independent family of `(Z_q, H_q)` with `Z_q ~ N(0, 1)`, `H_q ~ χ²_{ν_q}`, and
`IndepFun Z_q H_q P` yields `jointPivotStat S ν Z H ~ jointPivotLaw S ν`. -/
theorem hasLaw_jointPivotStat {Q Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : Finset Q) {ν : S → ℝ} {Z H : S → Ω → ℝ}
    (hZ : ∀ q : S, HasLaw (Z q) (gaussianReal 0 1) P)
    (hH : ∀ q : S, HasLaw (H q) (chiSquaredMeasure (ν q)) P)
    (hind_pair : ∀ q : S, IndepFun (Z q) (H q) P)
    (hind_across : iIndepFun (fun q : S ↦ fun ω ↦ (Z q ω, H q ω)) P) :
    HasLaw (fun ω ↦ jointPivotStat S ν (fun q ↦ Z q ω) (fun q ↦ H q ω))
      (jointPivotLaw S ν) P := by
  have hae_pair : AEMeasurable (fun ω (q : S) ↦ (Z q ω, H q ω)) P :=
    AEMeasurable.of_eval fun q ↦ (hZ q).aemeasurable.prodMk (hH q).aemeasurable
  refine ⟨(measurable_jointPivotStat_pi S ν).aemeasurable.comp_aemeasurable hae_pair, ?_⟩
  have hpi : P.map (fun ω (q : S) ↦ (Z q ω, H q ω)) =
      Measure.pi fun q : S ↦ (gaussianReal 0 1).prod (chiSquaredMeasure (ν q)) := by
    rw [hind_across.map_fun_eq_pi_map
      (fun q ↦ (hZ q).aemeasurable.prodMk (hH q).aemeasurable)]
    congr 1
    ext q
    rw [(hind_pair q).map_prod_eq_prod_map_map (hZ q).aemeasurable (hH q).aemeasurable,
      (hZ q).map_eq, (hH q).map_eq]
  rw [jointPivotLaw_def, ← hpi,
    AEMeasurable.map_map_of_aemeasurable (measurable_jointPivotStat_pi S ν).aemeasurable hae_pair]
  rfl

private lemma iIndepFun_streams_of_sigma {Q Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset Q) {n : S → ℕ} {Y : ∀ q : S, Fin (n q) → Ω → ℝ}
    (hY_ae : ∀ (q : S) (i : Fin (n q)), AEMeasurable (Y q i) P)
    (hind_all : iIndepFun (fun p : Σ q : S, Fin (n q) ↦ Y p.1 p.2) P) :
    iIndepFun (fun q : S ↦ fun ω (i : Fin (n q)) ↦ Y q i ω) P := by
  have : IsProbabilityMeasure P := hind_all.isProbabilityMeasure
  have hae_stream : ∀ q : S, AEMeasurable (fun ω (i : Fin (n q)) ↦ Y q i ω) P :=
    fun q ↦ AEMeasurable.of_eval fun i ↦ hY_ae q i
  have hae_outer : AEMeasurable (fun ω (q : S) (i : Fin (n q)) ↦ Y q i ω) P :=
    AEMeasurable.of_eval hae_stream
  rw [iIndepFun_iff_map_fun_eq_pi_map hae_stream]
  let e : ((q : S) → Fin (n q) → ℝ) ≃ᵐ ((p : Σ q : S, Fin (n q)) → ℝ) :=
    (MeasurableEquiv.piCurry fun (_ : S) (_ : Fin _) ↦ ℝ).symm
  refine e.measurableEmbedding.map_injective ?_
  have h1 : (P.map fun ω (q : S) (i : Fin (n q)) ↦ Y q i ω).map e =
      Measure.pi fun p : Σ q : S, Fin (n q) ↦ P.map (Y p.1 p.2) := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hae_outer]
    have hcomp : e ∘ (fun ω (q : S) (i : Fin (n q)) ↦ Y q i ω) =
        fun ω (p : Σ q : S, Fin (n q)) ↦ Y p.1 p.2 ω := rfl
    have hind_eq := hind_all.map_fun_eq_pi_map (fun p : Σ q : S, Fin (n q) ↦ hY_ae p.1 p.2)
    simpa only [hcomp] using hind_eq
  have h2 : (Measure.pi fun q : S ↦ P.map fun ω (i : Fin (n q)) ↦ Y q i ω).map e =
      Measure.pi fun p : Σ q : S, Fin (n q) ↦ P.map (Y p.1 p.2) := by
    have hq_pi : ∀ q : S,
        (P.map fun ω (i : Fin (n q)) ↦ Y q i ω) = Measure.pi fun i : Fin (n q) ↦ P.map (Y q i) := by
      intro q
      have hind_q : iIndepFun (Y q) P :=
        hind_all.precomp (g := fun i : Fin (n q) ↦ (⟨q, i⟩ : Σ q' : S, Fin (n q')))
          fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
      exact hind_q.map_fun_eq_pi_map (fun i ↦ hY_ae q i)
    simp_rw [hq_pi]
    have : ∀ q : S, IsProbabilityMeasure (Measure.pi fun i : Fin (n q) ↦ P.map (Y q i)) := by
      intro q
      have : ∀ i : Fin (n q), IsProbabilityMeasure (P.map (Y q i)) :=
        fun i ↦ isProbabilityMeasure_map_of_ae (hY_ae q i)
      infer_instance
    have : ∀ p : Σ q : S, Fin (n q), IsProbabilityMeasure (P.map (Y p.1 p.2)) :=
      fun p ↦ isProbabilityMeasure_map_of_ae (hY_ae p.1 p.2)
    refine (Measure.pi_eq fun r hr ↦ ?_).symm
    rw [Measure.map_apply e.measurable (.univ_pi hr)]
    have hpre : e ⁻¹' Set.univ.pi r =
        Set.univ.pi fun q : S ↦ Set.univ.pi fun i : Fin (n q) ↦ r ⟨q, i⟩ := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi, e, MeasurableEquiv.piCurry_symm_apply,
        Sigma.forall]
      rfl
    rw [hpre, Measure.pi_pi, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [Measure.pi_pi]
  rw [h1, h2]

/-- Under independent Gaussian observation streams across `q ∈ S` (`n_q ≥ 2`, `v_q★ > 0`), the
standardized sample-mean and sample-variance pivot statistic has law `jointPivotLaw S ν`. -/
theorem hasLaw_jointPivotStat_of_iIndepFun {M : ℕ} {Q Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    {n : S → ℕ} (hn : ∀ q : S, 2 ≤ n q)
    {Y : ∀ q : S, Fin (n q) → Ω → ℝ}
    (hind_all : iIndepFun (fun p : Σ q : S, Fin (n q) ↦ Y p.1 p.2) P)
    (hY : ∀ (q : S) (i : Fin (n q)), HasLaw (Y q i) (queryLaw φQ θstar.1 θstar.2 q.1) P)
    (hv : ∀ q : S, 0 < queryVar φQ θstar.2 q.1) :
    HasLaw
      (fun ω ↦ jointPivotStat S (fun q ↦ (n q : ℝ) - 1)
        (fun q ↦ (sampleMean (fun i : Fin (n q) ↦ Y q i ω) - queryMean φQ θstar.1 q.1) /
          Real.sqrt (queryVar φQ θstar.2 q.1 / (n q : ℝ)))
        (fun q ↦ ((n q : ℝ) - 1) *
          (sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω) / ((n q : ℝ) - 1)) /
          queryVar φQ θstar.2 q.1))
      (jointPivotLaw S (fun q ↦ (n q : ℝ) - 1)) P := by
  have : IsProbabilityMeasure P := hind_all.isProbabilityMeasure
  let m : S → ℝ := fun q ↦ queryMean φQ θstar.1 q.1
  let v : S → ℝ := fun q ↦ queryVar φQ θstar.2 q.1
  let ν : S → ℝ := fun q ↦ (n q : ℝ) - 1
  have hν_pos : ∀ q : S, 0 < ν q := fun q ↦ by
    have : (2 : ℝ) ≤ n q := by exact_mod_cast hn q
    dsimp [ν]
    linarith
  have hn_pos : ∀ q : S, (0 : ℝ) < n q := fun q ↦ by
    have : (2 : ℝ) ≤ n q := by exact_mod_cast hn q
    linarith
  have hchi_prob : ∀ q : S, IsProbabilityMeasure (chiSquaredMeasure (ν q)) :=
    fun q ↦ isProbabilityMeasure_chiSquaredMeasure (hν_pos q).le
  have hcochran : ∀ q : S,
      HasLaw
        (fun ω ↦ (sampleMean (fun i : Fin (n q) ↦ Y q i ω),
          sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω) / v q))
        ((gaussianReal (m q) ⟨v q / (n q : ℝ), div_nonneg (hv q).le (hn_pos q).le⟩).prod
          (chiSquaredMeasure (ν q))) P := by
    intro q
    let sd : ℝ := Real.sqrt (v q)
    have hsd : 0 < sd := Real.sqrt_pos.mpr (hv q)
    have hsd_sq : sd ^ 2 = v q := Real.sq_sqrt (hv q).le
    have hnn : (v q).toNNReal = ⟨sd ^ 2, sq_nonneg sd⟩ := by
      ext
      rw [Real.coe_toNNReal (v q) (hv q).le]
      exact hsd_sq.symm
    have hYq : ∀ i : Fin (n q), HasLaw (Y q i) (gaussianReal (m q) ⟨sd ^ 2, sq_nonneg sd⟩) P := by
      intro i
      have hi := hY q i
      rw [queryLaw_def, projLaw_def, ← queryMean_def, ← queryVar_def] at hi
      dsimp only [m, v]
      rwa [hnn] at hi
    have hind_q : iIndepFun (Y q) P :=
      hind_all.precomp (g := fun i : Fin (n q) ↦ (⟨q, i⟩ : Σ q' : S, Fin (n q')))
        fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    have h0 := hasLaw_sampleMean_sampleSumSqDev_of_iIndepFun_fin
      (by have := hn q; omega : 0 < n q) hsd hind_q hYq
    have hvn : (⟨sd ^ 2 / (n q : ℝ), div_nonneg (sq_nonneg sd) (hn_pos q).le⟩ : ℝ≥0) =
        ⟨v q / (n q : ℝ), div_nonneg (hv q).le (hn_pos q).le⟩ := by
      ext
      simp [hsd_sq]
    simpa only [hvn, hsd_sq, ν] using h0
  let Z : S → Ω → ℝ := fun q ω ↦
    (sampleMean (fun i : Fin (n q) ↦ Y q i ω) - m q) / Real.sqrt (v q / (n q : ℝ))
  let H : S → Ω → ℝ := fun q ω ↦ sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω) / v q
  have hH_eq : (fun ω ↦ jointPivotStat S ν
      (fun q ↦ (sampleMean (fun i : Fin (n q) ↦ Y q i ω) - m q) /
        Real.sqrt (v q / (n q : ℝ)))
      (fun q ↦ ν q * (sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω) / ν q) / v q)) =
      fun ω ↦ jointPivotStat S ν (fun q ↦ Z q ω) (fun q ↦ H q ω) := by
    ext ω
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hcancel : ν q * (sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω) / ν q) =
        sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω) :=
      mul_div_cancel₀ _ (hν_pos q).ne'
    simp only [Z, H, hcancel]
  rw [hH_eq]
  have hpair_law : ∀ q : S,
      HasLaw (fun ω ↦ (Z q ω, H q ω)) ((gaussianReal 0 1).prod (chiSquaredMeasure (ν q))) P := by
    intro q
    let sm : ℝ := Real.sqrt (v q / (n q : ℝ))
    have hvn_pos : 0 < v q / (n q : ℝ) := div_pos (hv q) (hn_pos q)
    have hsm_pos : 0 < sm := Real.sqrt_pos.mpr hvn_pos
    have hsm_sq : sm ^ 2 = v q / (n q : ℝ) := Real.sq_sqrt hvn_pos.le
    let f_q : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((p.1 - m q) / sm, p.2)
    have hf_meas : Measurable f_q :=
      ((measurable_fst.sub measurable_const).div_const sm).prodMk measurable_snd
    let v_nn : ℝ≥0 := ⟨v q / (n q : ℝ), hvn_pos.le⟩
    have hf_law : HasLaw f_q ((gaussianReal 0 1).prod (chiSquaredMeasure (ν q)))
        ((gaussianReal (m q) v_nn).prod (chiSquaredMeasure (ν q))) := by
      refine ⟨hf_meas.aemeasurable, ?_⟩
      have hf1 : Measurable fun x : ℝ ↦ (x - m q) / sm := by fun_prop
      have hmap_prod := Measure.map_prod_map
        (gaussianReal (m q) v_nn) (chiSquaredMeasure (ν q))
        hf1 measurable_id
      rw [Measure.map_id] at hmap_prod
      have hgauss : ((gaussianReal (m q) v_nn).map
          fun x ↦ (x - m q) / sm) = gaussianReal 0 1 := by
        have h1 : (fun x : ℝ ↦ (x - m q) / sm) =
            (fun y : ℝ ↦ sm⁻¹ * y) ∘ (fun x : ℝ ↦ x - m q) := by
          ext x
          simp [div_eq_inv_mul]
        have hsub : Measure.map (fun x : ℝ ↦ x - m q) (gaussianReal (m q) v_nn) =
            gaussianReal 0 v_nn := by
          simpa using gaussianReal_map_sub_const (m q) (μ := m q) (v := v_nn)
        have hmul : Measure.map (fun y : ℝ ↦ sm⁻¹ * y) (gaussianReal 0 v_nn) =
            gaussianReal 0 1 := by
          have h0 := gaussianReal_map_const_mul sm⁻¹ (μ := 0) (v := v_nn)
          rw [mul_zero] at h0
          refine h0.trans (congrArg (gaussianReal 0) ?_)
          ext
          change sm⁻¹ ^ 2 * (v q / (n q : ℝ)) = 1
          rw [inv_pow, hsm_sq]
          field_simp [hvn_pos.ne']
          exact div_self (mul_ne_zero (hv q).ne' (hn_pos q).ne')
        rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hsub, hmul]
      have hprod_fun : Prod.map (fun x : ℝ ↦ (x - m q) / sm) id = f_q := rfl
      rw [hprod_fun, hgauss] at hmap_prod
      exact hmap_prod.symm
    exact hf_law.comp (hcochran q)
  have hZ : ∀ q : S, HasLaw (Z q) (gaussianReal 0 1) P := by
    intro q
    have hfst : HasLaw Prod.fst
        (((gaussianReal 0 1).prod (chiSquaredMeasure (ν q))).fst)
        ((gaussianReal 0 1).prod (chiSquaredMeasure (ν q))) := ⟨by fun_prop, rfl⟩
    have hcomp := hfst.comp (hpair_law q)
    rwa [Measure.fst_prod] at hcomp
  have hH : ∀ q : S, HasLaw (H q) (chiSquaredMeasure (ν q)) P := by
    intro q
    have hsnd : HasLaw Prod.snd
        (((gaussianReal 0 1).prod (chiSquaredMeasure (ν q))).snd)
        ((gaussianReal 0 1).prod (chiSquaredMeasure (ν q))) := ⟨by fun_prop, rfl⟩
    have hcomp := hsnd.comp (hpair_law q)
    rwa [Measure.snd_prod] at hcomp
  have hind_pair : ∀ q : S, IndepFun (Z q) (H q) P := by
    intro q
    rw [indepFun_iff_map_prod_eq_prod_map_map (hZ q).aemeasurable (hH q).aemeasurable,
      (hpair_law q).map_eq, (hZ q).map_eq, (hH q).map_eq]
  have hind_streams := iIndepFun_streams_of_sigma S (fun q i ↦ (hY q i).aemeasurable) hind_all
  have hind_across : iIndepFun (fun q : S ↦ fun ω ↦ (Z q ω, H q ω)) P := by
    let g_q : ∀ q : S, (Fin (n q) → ℝ) → ℝ × ℝ := fun q y ↦
      ((sampleMean y - m q) / Real.sqrt (v q / (n q : ℝ)), sampleSumSqDev y / v q)
    have hg_meas : ∀ q : S, Measurable (g_q q) := fun q ↦ by
      have hsm_meas : Measurable (sampleMean : (Fin (n q) → ℝ) → ℝ) :=
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _
      exact ((hsm_meas.sub measurable_const).div_const _).prodMk
        (measurable_sampleSumSqDev.div_const _)
    exact hind_streams.comp g_q hg_meas
  exact hasLaw_jointPivotStat S hZ hH hind_pair hind_across

private lemma binomial_real_Ici_eq_one_sub_cdf (B : ℕ) (p : I) (k : ℕ) :
    (Bin(ℝ, B, p)).real (Set.Ici (k : ℝ)) = 1 - cdf Bin(ℝ, B, p) ((k : ℝ) - 1) := by
  have : IsProbabilityMeasure (Bin(ℝ, B, p)) :=
    isProbabilityMeasure_map_of_ae measurable_from_top.aemeasurable
  have hm_iic : MeasurableSet ((Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic ((k : ℝ) - 1)) :=
    measurableSet_Iic.preimage measurable_from_top
  have h1_sub : 1 - (Bin(B, p) ((Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic ((k : ℝ) - 1))).toReal =
      (Bin(B, p) (((Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic ((k : ℝ) - 1))ᶜ)).toReal := by
    rw [prob_compl_eq_one_sub hm_iic, ENNReal.toReal_sub_of_le prob_le_one (by simp),
      ENNReal.toReal_one]
  rw [cdf_eq_real, Measure.real_def, Measure.real_def,
    Measure.map_apply measurable_from_top measurableSet_Ici,
    Measure.map_apply measurable_from_top measurableSet_Iic, h1_sub]
  congr 2
  ext m : 1
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_compl_iff, Set.mem_Iic, not_le]
  constructor
  · intro hkm
    linarith
  · intro hm1
    have hlt : (k : ℝ) < (m : ℝ) + 1 := by linarith
    have hlt' : k < m + 1 := by exact_mod_cast hlt
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt')

/-- **Order-statistic calibration tail bound**: if `c_j` is the `(k_j.1 + 1)`-th order statistic
of `B` i.i.d. copies
of `T_j` and `P(Bin(B, 1 - δ_p / J) ≥ k_j.1 + 1) ≤ δ_c / J`, then
`P_cal{P_T(T_j > c_j) > δ_p / J} ≤ δ_c / J`. -/
theorem order_stat_calibration_prob {Ω_T Ω_cal : Type*} [MeasurableSpace Ω_T]
    [MeasurableSpace Ω_cal] {P_T : Measure Ω_T} [IsProbabilityMeasure P_T]
    {P_cal : Measure Ω_cal} [IsProbabilityMeasure P_cal]
    {T_j : Ω_T → ℝ} (hT_meas : Measurable T_j)
    {B : ℕ} {T_cal : Fin B → Ω_cal → ℝ}
    (hind_cal : iIndepFun T_cal P_cal)
    (hT_cal : ∀ b : Fin B, HasLaw (T_cal b) (P_T.map T_j) P_cal)
    (k_j : Fin B) {δ_p δ_c : ℝ} {J : ℕ}
    (hδp_nonneg : 0 ≤ δ_p / (J : ℝ)) (hδp_le : δ_p / (J : ℝ) ≤ 1)
    (hbin : (Bin(ℝ, B, ⟨1 - δ_p / (J : ℝ),
        ⟨sub_nonneg.mpr hδp_le, sub_le_self 1 hδp_nonneg⟩⟩)).real
      (Set.Ici ((k_j.1 : ℝ) + 1)) ≤ δ_c / (J : ℝ)) :
    P_cal.real {ω_cal | δ_p / (J : ℝ) <
      P_T.real {ω | TauCeti.orderStatistic k_j (fun b ↦ T_cal b ω_cal) < T_j ω}} ≤
      δ_c / (J : ℝ) := by
  let p_target : I := ⟨1 - δ_p / (J : ℝ), ⟨sub_nonneg.mpr hδp_le, sub_le_self 1 hδp_nonneg⟩⟩
  let BadCal : Set Ω_cal := {ω_cal | δ_p / (J : ℝ) <
    P_T.real {ω | TauCeti.orderStatistic k_j (fun b ↦ T_cal b ω_cal) < T_j ω}}
  let Q_good : Set ℚ := {q : ℚ | P_T.real {ω | T_j ω ≤ (q : ℝ)} ≤ 1 - δ_p / (J : ℝ)}
  let E_rat : ℚ → Set Ω_cal := fun q ↦
    {ω_cal | k_j.1 + 1 ≤ (Finset.univ.filter fun b : Fin B ↦ T_cal b ω_cal ≤ (q : ℝ)).card}
  have hsub_union : BadCal ⊆ ⋃ q ∈ Q_good, E_rat q := by
    intro ω_cal hω
    dsimp [BadCal] at hω
    let c := TauCeti.orderStatistic k_j (fun b ↦ T_cal b ω_cal)
    have hcompl : {ω | c < T_j ω} = {ω | T_j ω ≤ c}ᶜ := by
      ext ω
      simp [not_le]
    change δ_p / (J : ℝ) < P_T.real {ω | c < T_j ω} at hω
    rw [hcompl, probReal_compl' (measurableSet_le hT_meas measurable_const)] at hω
    have hlt_pt : P_T.real {ω | T_j ω ≤ c} < 1 - δ_p / (J : ℝ) := by linarith
    let shell : ℕ → Set Ω_T := fun m ↦ {ω | T_j ω ≤ c + 1 / ((m : ℝ) + 1)}
    have hinter : (⋂ m : ℕ, shell m) = {ω | T_j ω ≤ c} := by
      ext ω
      simp only [shell, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun hall ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
        fun hle m ↦ hle.trans (le_add_of_nonneg_right (one_div_nonneg.mpr (by positivity)))⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : 1 / ((m : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hm_pos]
        have h1' : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
        rw [mul_comm] at h1'
        nlinarith
      exact (hall m).trans (by linarith)
    have hlim := tendsto_measure_iInter_atTop (s := shell) (μ := P_T)
      (fun m : ℕ ↦ (measurableSet_le hT_meas measurable_const).nullMeasurableSet)
      (fun m n hmn ω hω ↦ by
        dsimp [shell] at hω ⊢
        have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hmn'
        linarith)
      ⟨0, measure_ne_top P_T _⟩
    rw [hinter] at hlim
    have hlim_real : Filter.Tendsto (fun m : ℕ ↦ P_T.real (shell m)) Filter.atTop
        (𝓝 (P_T.real {ω | T_j ω ≤ c})) :=
      (ENNReal.continuousAt_toReal (measure_ne_top P_T _)).tendsto.comp hlim
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hlim_real.eventually_lt_const hlt_pt)
    have hstep_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := one_div_pos.mpr (by positivity)
    obtain ⟨q, hcq, hqm⟩ := exists_rat_btwn (by linarith : c < c + 1 / ((m : ℝ) + 1))
    have hq_good : q ∈ Q_good := by
      dsimp [Q_good]
      have hsub : {ω | T_j ω ≤ (q : ℝ)} ⊆ shell m := fun ω hω ↦ hω.trans hqm.le
      exact (measureReal_mono hsub).trans (hm m le_rfl).le
    have hq_mem : ω_cal ∈ E_rat q := by
      dsimp [E_rat]
      exact (TauCeti.orderStatistic_le_iff k_j (fun b ↦ T_cal b ω_cal) (q : ℝ)).mp hcq.le
    exact Set.mem_biUnion hq_good hq_mem
  have hE_bound : ∀ q ∈ Q_good, P_cal.real (E_rat q) ≤ δ_c / (J : ℝ) := by
    intro q hq
    dsimp [Q_good] at hq
    let pq_real : ℝ := P_T.real {ω | T_j ω ≤ (q : ℝ)}
    have hpq0 : 0 ≤ pq_real := measureReal_nonneg
    have hpq1 : pq_real ≤ 1 := hq.trans (sub_le_self 1 hδp_nonneg)
    let pq : I := ⟨pq_real, ⟨hpq0, hpq1⟩⟩
    have hpq_le : pq ≤ p_target := hq
    let ind_b : Fin B → Ω_cal → ℕ := fun b ω_cal ↦ if T_cal b ω_cal ≤ (q : ℝ) then 1 else 0
    have hind_ind : iIndepFun ind_b P_cal := by
      refine hind_cal.comp (fun _ x ↦ if x ≤ (q : ℝ) then (1 : ℕ) else 0) fun _ ↦ ?_
      exact Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const
    have hbern : ∀ b : Fin B, HasLaw (ind_b b) Ber((1 : ℕ), 0, pq) P_cal := by
      intro b
      let step : ℝ → ℕ := fun x ↦ if x ≤ (q : ℝ) then (1 : ℕ) else 0
      have hstep_meas : Measurable step :=
        Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const
      refine ⟨hstep_meas.aemeasurable.comp_aemeasurable (hT_cal b).aemeasurable, ?_⟩
      change Measure.map (step ∘ T_cal b) P_cal = Ber((1 : ℕ), 0, pq)
      rw [← AEMeasurable.map_map_of_aemeasurable hstep_meas.aemeasurable (hT_cal b).aemeasurable,
        (hT_cal b).map_eq, Measure.map_map hstep_meas hT_meas]
      have hpre1 : ((step ∘ T_j) ⁻¹' {1}) = {ω | T_j ω ≤ (q : ℝ)} := by
        ext ω
        simp [step]
      have hpre0 : ((step ∘ T_j) ⁻¹' {0}) = {ω | T_j ω ≤ (q : ℝ)}ᶜ := by
        ext ω
        simp [step]
      have h1 : P_T ((step ∘ T_j) ⁻¹' {1}) = ENNReal.ofReal (pq : ℝ) := by
        rw [hpre1]
        change P_T {ω | T_j ω ≤ (q : ℝ)} = ENNReal.ofReal (P_T.real {ω | T_j ω ≤ (q : ℝ)})
        rw [Measure.real_def]
        exact (ENNReal.ofReal_toReal (measure_ne_top P_T _)).symm
      have h0 : P_T ((step ∘ T_j) ⁻¹' {0}) = ENNReal.ofReal (1 - (pq : ℝ)) := by
        rw [hpre0, prob_compl_eq_one_sub (measurableSet_le hT_meas measurable_const),
          ENNReal.ofReal_sub 1 hpq0, ENNReal.ofReal_one]
        congr 1
        change P_T {ω | T_j ω ≤ (q : ℝ)} = ENNReal.ofReal (P_T.real {ω | T_j ω ≤ (q : ℝ)})
        rw [Measure.real_def]
        exact (ENNReal.ofReal_toReal (measure_ne_top P_T _)).symm
      refine Measure.ext_of_singleton fun m ↦ ?_
      rw [Measure.map_apply (hstep_meas.comp hT_meas) (measurableSet_singleton m),
        bernoulliMeasure_apply pq (measurableSet_singleton m)]
      cases m with
      | zero =>
          simp only [Set.mem_singleton_iff, one_ne_zero, ↓reduceIte, h0]
          rw [← ENNReal.ofReal_coe_nnreal]
          congr 1
      | succ m =>
          cases m with
          | zero =>
              simp only [Set.mem_singleton_iff, ↓reduceIte, h1]
              rw [← ENNReal.ofReal_coe_nnreal]
              congr 1
          | succ m =>
              have hemp : ((step ∘ T_j) ⁻¹' {m + 2}) = ∅ := by
                ext ω
                simp only [Function.comp_apply, Set.mem_preimage, Set.mem_singleton_iff,
                  Set.mem_empty_iff_false, iff_false, step]
                split_ifs <;> simp
              simp [hemp]
    have hbin_law := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind_ind hbern
    rw [Fintype.card_fin] at hbin_law
    have hcard_eq : (fun ω_cal ↦ ((Finset.univ.filter fun b : Fin B ↦
        T_cal b ω_cal ≤ (q : ℝ)).card : ℝ)) =
        (Nat.cast : ℕ → ℝ) ∘ (fun ω_cal ↦ ∑ b : Fin B, ind_b b ω_cal) := by
      ext ω_cal
      simp only [Function.comp_apply, Nat.cast_sum]
      rw [Finset.card_filter]
      simp [ind_b]
    have hbin_real : HasLaw (fun ω_cal ↦ ((Finset.univ.filter fun b : Fin B ↦
        T_cal b ω_cal ≤ (q : ℝ)).card : ℝ)) Bin(ℝ, B, pq) P_cal := by
      rw [hcard_eq]
      exact (hasLaw_map measurable_from_top.aemeasurable).comp hbin_law
    have hE_eq : E_rat q = (fun ω_cal ↦ ((Finset.univ.filter fun b : Fin B ↦
        T_cal b ω_cal ≤ (q : ℝ)).card : ℝ)) ⁻¹' Set.Ici ((k_j.1 : ℝ) + 1) := by
      ext ω_cal
      simp only [E_rat, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, ← Nat.cast_succ,
        Nat.cast_le]
    have hbin' : 1 - cdf Bin(ℝ, B, p_target) (((k_j.1 + 1 : ℕ) : ℝ) - 1) ≤ δ_c / (J : ℝ) := by
      rw [← binomial_real_Ici_eq_one_sub_cdf, Nat.cast_succ]
      exact hbin
    rw [hE_eq, Measure.real_def,
      ← Measure.map_apply_of_aemeasurable hbin_real.aemeasurable measurableSet_Ici,
      hbin_real.map_eq, ← Measure.real_def, ← Nat.cast_succ, binomial_real_Ici_eq_one_sub_cdf]
    have hcdf := cdf_map_cast_binomial_le_of_le_prob B hpq_le (((k_j.1 + 1 : ℕ) : ℝ) - 1)
    linarith
  change P_cal.real BadCal ≤ δ_c / (J : ℝ)
  by_cases hQ_empty : Q_good = ∅
  · have hemp : BadCal = ∅ := Set.eq_empty_of_subset (by simpa [hQ_empty] using hsub_union) rfl
    rw [hemp, measureReal_empty]
    have hnonneg :
        (0 : ℝ) ≤ (Bin(ℝ, B, p_target)).real (Set.Ici ((k_j.1 : ℝ) + 1)) :=
      measureReal_nonneg
    exact hnonneg.trans hbin
  · obtain ⟨q₀, hq₀⟩ := Set.nonempty_iff_ne_empty.mpr hQ_empty
    have hQ_count : Q_good.Countable := Set.to_countable Q_good
    obtain ⟨u, hu_range⟩ := hQ_count.exists_eq_range ⟨q₀, hq₀⟩
    let u_max : ℕ → ℚ := Nat.rec (u 0) fun n prev ↦ max prev (u (n + 1))
    have hu_max_mem : ∀ n : ℕ, u_max n ∈ Q_good := by
      intro n
      induction n with
      | zero =>
          have : u 0 ∈ Set.range u := ⟨0, rfl⟩
          rwa [← hu_range] at this
      | succ n ih =>
          dsimp [u_max]
          rcases le_total (u_max n) (u (n + 1)) with hle | hle
          · rw [max_eq_right hle]
            have : u (n + 1) ∈ Set.range u := ⟨n + 1, rfl⟩
            rwa [← hu_range] at this
          · rw [max_eq_left hle]
            exact ih
    have hu_max_mono : Monotone u_max := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      dsimp [u_max]
      exact le_max_left _ _
    have hu_le_max : ∀ n : ℕ, u n ≤ u_max n := by
      intro n
      cases n with
      | zero => exact le_rfl
      | succ n =>
          dsimp [u_max]
          exact le_max_right _ _
    have hsub_nat : BadCal ⊆ ⋃ n : ℕ, E_rat (u_max n) := by
      intro ω hω
      obtain ⟨q, hqQ, hqE⟩ := Set.mem_iUnion₂.mp (hsub_union hω)
      rw [hu_range] at hqQ
      obtain ⟨n, rfl⟩ := hqQ
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      dsimp [E_rat] at hqE ⊢
      refine hqE.trans (Finset.card_le_card fun b hb ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb.trans (Rat.cast_le.mpr (hu_le_max n))
    have hE_mono : Monotone (fun n ↦ E_rat (u_max n)) := by
      intro m n hmn ω hω
      dsimp [E_rat] at hω ⊢
      refine hω.trans (Finset.card_le_card fun b hb ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb.trans (Rat.cast_le.mpr (hu_max_mono hmn))
    have hlim_cal := tendsto_measure_iUnion_atTop hE_mono (μ := P_cal)
    have hlim_cal_real : Filter.Tendsto (fun n : ℕ ↦ P_cal.real (E_rat (u_max n))) Filter.atTop
        (𝓝 (P_cal.real (⋃ n : ℕ, E_rat (u_max n)))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top P_cal _)).tendsto.comp hlim_cal
    have hunion_le : P_cal.real (⋃ n : ℕ, E_rat (u_max n)) ≤ δ_c / (J : ℝ) :=
      le_of_tendsto' hlim_cal_real fun n ↦ hE_bound (u_max n) (hu_max_mem n)
    exact (measureReal_mono hsub_nat).trans hunion_le

/-- Positivity of every interior chi-square quantile (`0 < k`, `0 < a < 1`). -/
theorem chiSquaredMeasure_quantile_pos {k a : ℝ} (hk : 0 < k) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < (chiSquaredMeasure k).quantile a := by
  have : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  by_contra hle
  have hle' : (chiSquaredMeasure k).quantile a ≤ 0 := not_lt.mp hle
  have hcdf_le : cdf (chiSquaredMeasure k) ((chiSquaredMeasure k).quantile a) ≤
      cdf (chiSquaredMeasure k) 0 :=
    monotone_cdf (chiSquaredMeasure k) hle'
  have hcdf0 : cdf (chiSquaredMeasure k) 0 = 0 := by
    rw [cdf_eq_real, Measure.real_def]
    have hae := ae_iff.mp (ae_pos_chiSquaredMeasure hk)
    have hset : (Set.Iic (0 : ℝ)) = {x : ℝ | ¬ 0 < x} := by
      ext x
      simp
    rw [hset, hae, ENNReal.toReal_zero]
  have hle_cdf := Measure.le_cdf_quantile (chiSquaredMeasure k) ha1
  linarith

/-- Lower chi-square quantile tail bound:
`P{H < χ²_{k, a}} ≤ a`. -/
theorem measureReal_lt_chiSquaredMeasure_quantile_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : Ω → ℝ} {k a : ℝ} (hk : 0 < k) (ha0 : 0 < a)
    (hH : HasLaw H (chiSquaredMeasure k) P) :
    P.real {ω | H ω < (chiSquaredMeasure k).quantile a} ≤ a := by
  have : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  have hset : {ω | H ω < (chiSquaredMeasure k).quantile a} =
      H ⁻¹' Set.Iio ((chiSquaredMeasure k).quantile a) := rfl
  rw [hset, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable hH.aemeasurable measurableSet_Iio,
    hH.map_eq, ← Measure.real_def]
  exact Measure.measureReal_Iio_quantile_le (chiSquaredMeasure k) ha0

/-- Upper chi-square quantile tail bound:
`P{χ²_{k, 1 - a} < H} ≤ a`. -/
theorem measureReal_chiSquaredMeasure_quantile_lt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : Ω → ℝ} {k a : ℝ} (hk : 0 < k) (ha0 : 0 < a) (ha1 : a < 1)
    (hH : HasLaw H (chiSquaredMeasure k) P) :
    P.real {ω | (chiSquaredMeasure k).quantile (1 - a) < H ω} ≤ a := by
  have : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  have hset : {ω | (chiSquaredMeasure k).quantile (1 - a) < H ω} =
      H ⁻¹' Set.Ioi ((chiSquaredMeasure k).quantile (1 - a)) := rfl
  rw [hset, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable hH.aemeasurable measurableSet_Ioi,
    hH.map_eq, ← Measure.real_def]
  have hcompl : (Set.Ioi ((chiSquaredMeasure k).quantile (1 - a))) =
      (Set.Iic ((chiSquaredMeasure k).quantile (1 - a)))ᶜ := by
    ext x
    simp
  rw [hcompl, probReal_compl' measurableSet_Iic, ← cdf_eq_real,
    Measure.cdf_quantile' (chiSquaredMeasure k) (by linarith) (by linarith)
      (chiSquaredMeasure_singleton hk _)]
  ring_nf
  exact le_rfl

private lemma le_jointVarUpper_of_quantile_le {ν sSq v q_lo : ℝ} (hq : 0 < q_lo) (hv : 0 < v)
    (hH : q_lo ≤ ν * sSq / v) :
    v ≤ jointVarUpper ν sSq q_lo := by
  rw [jointVarUpper_def, le_div_iff₀ hq]
  have h1 : q_lo * v ≤ ν * sSq := (le_div_iff₀ hv).mp hH
  linarith

private lemma jointVarUpper_le_mul_of_le_quantile {ν sSq v q_lo q_hi : ℝ}
    (hq : 0 < q_lo) (hv : 0 < v) (hH : ν * sSq / v ≤ q_hi) :
    jointVarUpper ν sSq q_lo ≤ (q_hi / q_lo) * v := by
  rw [jointVarUpper_def, div_le_iff₀ hq]
  calc ν * sSq = (ν * sSq / v) * v := (div_mul_cancel₀ _ hv.ne').symm
    _ ≤ q_hi * v := mul_le_mul_of_nonneg_right hH hv.le
    _ = (q_hi / q_lo) * v * q_lo := by field_simp [hq.ne']

/-- Replacing `v_q★` by larger variance upper bounds `U_q ≥ v_q★` bounds the normalized squared
moment error at `θ★` from above by `jointPivotStat`. -/
theorem jointNormalizedSqErr_le_pivotStat {M : ℕ} {Q : Type*}
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    (θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)
    (ybar sSq U : S → ℝ) (n : S → ℕ) (hn : ∀ q : S, 2 ≤ n q)
    (hv : ∀ q : S, 0 < queryVar φQ θstar.2 q.1)
    (hU : ∀ q : S, queryVar φQ θstar.2 q.1 ≤ U q) :
    jointNormalizedSqErr φQ S ybar sSq U n θstar ≤
      jointPivotStat S (fun q ↦ (n q : ℝ) - 1)
        (fun q ↦ (ybar q - queryMean φQ θstar.1 q.1) /
          Real.sqrt (queryVar φQ θstar.2 q.1 / (n q : ℝ)))
        (fun q ↦ ((n q : ℝ) - 1) * sSq q / queryVar φQ θstar.2 q.1) := by
  rw [jointNormalizedSqErr_def, jointPivotStat_def, Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun q _ ↦ ?_) (Finset.sum_le_sum fun q _ ↦ ?_)
  · have hn_pos : (0 : ℝ) < n q := by
      have : (2 : ℝ) ≤ n q := by exact_mod_cast hn q
      linarith
    have hv_pos := hv q
    have hU_pos : 0 < U q := hv_pos.trans_le (hU q)
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show queryMean φQ θstar.1 q.1 - ybar q = -(ybar q - queryMean φQ θstar.1 q.1) by ring,
      neg_sq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (div_le_div_of_nonneg_right (hU q) hn_pos.le)
  · set ν : ℝ := (n q : ℝ) - 1
    have hν_pos : 0 < ν := by
      have : (2 : ℝ) ≤ n q := by exact_mod_cast hn q
      dsimp [ν]
      linarith
    have hv_pos := hv q
    have hU_pos : 0 < U q := hv_pos.trans_le (hU q)
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity),
      show queryVar φQ θstar.2 q.1 - sSq q = -(sSq q - queryVar φQ θstar.2 q.1) by ring,
      neg_sq]
    have hrew : (ν * sSq q / queryVar φQ θstar.2 q.1 - ν) ^ 2 / (2 * ν) =
        (sSq q - queryVar φQ θstar.2 q.1) ^ 2 / (queryVar φQ θstar.2 q.1 ^ 2 * (2 / ν)) := by
      field_simp [hv_pos.ne', hν_pos.ne']
    rw [hrew]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
      rw [abs_of_pos hv_pos, abs_of_pos hU_pos]
      exact hU q)) (by positivity)

private lemma prod_pivot_exceed_le {Ω_cal Ω_data : Type*} [MeasurableSpace Ω_cal]
    [MeasurableSpace Ω_data] {P_cal : Measure Ω_cal} [IsProbabilityMeasure P_cal]
    {P_data : Measure Ω_data} [IsProbabilityMeasure P_data]
    {T_data : Ω_data → ℝ} (hT_data : AEMeasurable T_data P_data)
    {B : ℕ} {T_cal : Fin B → Ω_cal → ℝ}
    (hind_cal : iIndepFun T_cal P_cal)
    (hT_cal : ∀ b : Fin B, HasLaw (T_cal b) (P_data.map T_data) P_cal)
    (k_j : Fin B) {δ_p δ_c : ℝ} {J : ℕ}
    (hδp_nonneg : 0 ≤ δ_p / (J : ℝ)) (hδp_le : δ_p / (J : ℝ) ≤ 1)
    (hbin : (Bin(ℝ, B, ⟨1 - δ_p / (J : ℝ),
        ⟨sub_nonneg.mpr hδp_le, sub_le_self 1 hδp_nonneg⟩⟩)).real
      (Set.Ici ((k_j.1 : ℝ) + 1)) ≤ δ_c / (J : ℝ)) :
    (P_cal.prod P_data).real {ω : Ω_cal × Ω_data |
      TauCeti.orderStatistic k_j (fun b : Fin B ↦ T_cal b ω.1) < T_data ω.2} ≤
      δ_p / (J : ℝ) + δ_c / (J : ℝ) := by
  let T_cal' : Fin B → Ω_cal → ℝ := fun b ↦ (hT_cal b).aemeasurable.mk (T_cal b)
  let T_data' : Ω_data → ℝ := hT_data.mk T_data
  have hT_cal'_meas : ∀ b : Fin B, Measurable (T_cal' b) :=
    fun b ↦ (hT_cal b).aemeasurable.measurable_mk
  have hT_data'_meas : Measurable T_data' := hT_data.measurable_mk
  have hmap_data_eq : P_data.map T_data' = P_data.map T_data :=
    (Measure.map_congr hT_data.ae_eq_mk).symm
  have hind_cal' : iIndepFun T_cal' P_cal :=
    hind_cal.congr fun b ↦ (hT_cal b).aemeasurable.ae_eq_mk
  have hT_cal' : ∀ b : Fin B, HasLaw (T_cal' b) (P_data.map T_data') P_cal := by
    intro b
    refine ⟨(hT_cal'_meas b).aemeasurable, ?_⟩
    rw [hmap_data_eq, ← Measure.map_congr (hT_cal b).aemeasurable.ae_eq_mk, (hT_cal b).map_eq]
  have hcal_bound := order_stat_calibration_prob hT_data'_meas hind_cal' hT_cal' k_j
    hδp_nonneg hδp_le hbin
  let E' : Set (Ω_cal × Ω_data) := {ω : Ω_cal × Ω_data |
    TauCeti.orderStatistic k_j (fun b : Fin B ↦ T_cal' b ω.1) < T_data' ω.2}
  let E : Set (Ω_cal × Ω_data) := {ω : Ω_cal × Ω_data |
    TauCeti.orderStatistic k_j (fun b : Fin B ↦ T_cal b ω.1) < T_data ω.2}
  have hE'_meas : MeasurableSet E' := by
    have hstat_meas :
        Measurable fun ω : Ω_cal × Ω_data ↦
          TauCeti.orderStatistic k_j (fun b : Fin B ↦ T_cal' b ω.1) :=
      (TauCeti.measurable_orderStatistic k_j).comp
        (measurable_pi_iff.mpr fun b ↦ (hT_cal'_meas b).comp measurable_fst)
    exact measurableSet_lt hstat_meas (hT_data'_meas.comp measurable_snd)
  have hae_eq : E =ᵐ[P_cal.prod P_data] E' := by
    have h1 : ∀ᵐ ω : Ω_cal × Ω_data ∂P_cal.prod P_data,
        ∀ b : Fin B, T_cal b ω.1 = T_cal' b ω.1 := by
      rw [ae_all_iff]
      intro b
      exact QuasiMeasurePreserving.ae measurePreserving_fst.quasiMeasurePreserving
        (hT_cal b).aemeasurable.ae_eq_mk
    have h2 : ∀ᵐ ω : Ω_cal × Ω_data ∂P_cal.prod P_data, T_data ω.2 = T_data' ω.2 :=
      QuasiMeasurePreserving.ae measurePreserving_snd.quasiMeasurePreserving
        hT_data.ae_eq_mk
    filter_upwards [h1, h2] with ω hb hd
    simp only [E, E', Set.mem_ofPred_eq]
    have hfun : (fun b : Fin B ↦ T_cal b ω.1) = (fun b : Fin B ↦ T_cal' b ω.1) := funext hb
    rw [hfun, hd]
  rw [measureReal_congr hae_eq, Measure.real_def, Measure.prod_apply hE'_meas]
  let G_cal : Set Ω_cal := {ω_cal | P_data.real
    {ω | TauCeti.orderStatistic k_j (fun b : Fin B ↦ T_cal' b ω_cal) < T_data' ω} ≤
      δ_p / (J : ℝ)}
  have hpt_le : ∀ ω_cal : Ω_cal,
      P_data (Prod.mk ω_cal ⁻¹' E') ≤
        ENNReal.ofReal (δ_p / (J : ℝ)) + G_calᶜ.indicator 1 ω_cal := by
    intro ω_cal
    by_cases hmem : ω_cal ∈ G_cal
    · have hnot : ω_cal ∉ G_calᶜ := not_not.mpr hmem
      rw [Set.indicator_of_notMem hnot, add_zero]
      dsimp [G_cal] at hmem
      rw [Measure.real_def] at hmem
      have h1 : ENNReal.ofReal (P_data (Prod.mk ω_cal ⁻¹' E')).toReal ≤
          ENNReal.ofReal (δ_p / (J : ℝ)) := ENNReal.ofReal_le_ofReal hmem
      rwa [ENNReal.ofReal_toReal (measure_ne_top P_data _)] at h1
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      exact prob_le_one.trans (le_add_of_nonneg_left zero_le)
  have hlint : ∫⁻ ω_cal, P_data (Prod.mk ω_cal ⁻¹' E') ∂P_cal ≤
      ENNReal.ofReal (δ_p / (J : ℝ)) + ENNReal.ofReal (δ_c / (J : ℝ)) := by
    calc ∫⁻ ω_cal, P_data (Prod.mk ω_cal ⁻¹' E') ∂P_cal
        ≤ ∫⁻ ω_cal, (ENNReal.ofReal (δ_p / (J : ℝ)) + G_calᶜ.indicator 1 ω_cal) ∂P_cal :=
            lintegral_mono hpt_le
      _ = ENNReal.ofReal (δ_p / (J : ℝ)) + ∫⁻ ω_cal, G_calᶜ.indicator 1 ω_cal ∂P_cal := by
            rw [lintegral_add_left' measurable_const.aemeasurable, lintegral_const,
              measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (δ_p / (J : ℝ)) + P_cal G_calᶜ := by
            gcongr
            exact (lintegral_indicator_const_le G_calᶜ 1).trans_eq (one_mul _)
      _ ≤ ENNReal.ofReal (δ_p / (J : ℝ)) + ENNReal.ofReal (δ_c / (J : ℝ)) := by
            gcongr
            have hcal' : P_cal.real G_calᶜ ≤ δ_c / (J : ℝ) := by
              have hcompl_eq : G_calᶜ = {ω_cal | δ_p / (J : ℝ) < P_data.real
                  {ω | TauCeti.orderStatistic k_j (fun b ↦ T_cal' b ω_cal) < T_data' ω}} := by
                ext ω_cal
                simp [G_cal, not_le]
              rw [hcompl_eq]
              exact hcal_bound
            rw [Measure.real_def] at hcal'
            have h1 := ENNReal.ofReal_le_ofReal hcal'
            rwa [ENNReal.ofReal_toReal (measure_ne_top P_cal _)] at h1
  calc (∫⁻ ω_cal, P_data (Prod.mk ω_cal ⁻¹' E') ∂P_cal).toReal
      ≤ (ENNReal.ofReal (δ_p / (J : ℝ)) + ENNReal.ofReal (δ_c / (J : ℝ))).toReal :=
          ENNReal.toReal_mono (by simp) hlint
    _ = δ_p / (J : ℝ) + δ_c / (J : ℝ) := by
          rw [ENNReal.toReal_add (by simp) (by simp),
            ENNReal.toReal_ofReal hδp_nonneg, ENNReal.toReal_ofReal (by
              have : (0 : ℝ) ≤ (Bin(ℝ, B, ⟨1 - δ_p / (J : ℝ),
                  ⟨sub_nonneg.mpr hδp_le, sub_le_self 1 hδp_nonneg⟩⟩)).real
                    (Set.Ici ((k_j.1 : ℝ) + 1)) :=
                measureReal_nonneg
              exact this.trans hbin)]

/-- Single-checkpoint bad-event probability bound for `C_j^{joint}` and the chi-square variance
envelope `v_q★ ≤ U_q ≤ ρ_q v_q★`. -/
theorem single_checkpoint_joint_bad_le {M B J : ℕ} {Q Ω_cal Ω_data : Type*}
    [MeasurableSpace Ω_cal] [MeasurableSpace Ω_data]
    {P_cal : Measure Ω_cal} [IsProbabilityMeasure P_cal]
    {P_data : Measure Ω_data} [IsProbabilityMeasure P_data]
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ)
    {n : S → ℕ} (hn : ∀ q : S, 2 ≤ n q)
    {Y : ∀ q : S, Fin (n q) → Ω_data → ℝ}
    (hind_data : iIndepFun (fun p : Σ q : S, Fin (n q) ↦ Y p.1 p.2) P_data)
    (hY_data : ∀ (q : S) (i : Fin (n q)), HasLaw (Y q i) (queryLaw φQ θstar.1 θstar.2 q.1) P_data)
    (hv : ∀ q : S, 0 < queryVar φQ θstar.2 q.1)
    {T_cal : Fin B → Ω_cal → ℝ}
    (hind_cal : iIndepFun T_cal P_cal)
    (hT_cal : ∀ b : Fin B, HasLaw (T_cal b) (jointPivotLaw S (fun q ↦ (n q : ℝ) - 1)) P_cal)
    (k_j : Fin B) {a δ_p δ_c : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hδp_nonneg : 0 ≤ δ_p / (J : ℝ)) (hδp_le : δ_p / (J : ℝ) ≤ 1)
    (hbin : (Bin(ℝ, B, ⟨1 - δ_p / (J : ℝ),
        ⟨sub_nonneg.mpr hδp_le, sub_le_self 1 hδp_nonneg⟩⟩)).real
      (Set.Ici ((k_j.1 : ℝ) + 1)) ≤ δ_c / (J : ℝ))
    (eligible : Prop) :
    (P_cal.prod P_data).real {ω : Ω_cal × Ω_data |
      let ybar := fun q : S ↦ sampleMean (fun i : Fin (n q) ↦ Y q i ω.2)
      let sSq := fun q : S ↦ sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω.2) / ((n q : ℝ) - 1)
      let ν := fun q : S ↦ (n q : ℝ) - 1
      let U := fun q : S ↦ jointVarUpper (ν q) (sSq q) ((chiSquaredMeasure (ν q)).quantile a)
      let c_j := TauCeti.orderStatistic k_j (fun b : Fin B ↦ T_cal b ω.1)
      let ρ := fun q : S ↦
        (chiSquaredMeasure (ν q)).quantile (1 - a) / (chiSquaredMeasure (ν q)).quantile a
      ¬ (θstar ∈ jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible ∧
        ∀ q : S, queryVar φQ θstar.2 q.1 ≤ U q ∧ U q ≤ ρ q * queryVar φQ θstar.2 q.1)} ≤
      2 * (S.card : ℝ) * a + δ_p / (J : ℝ) + δ_c / (J : ℝ) := by
  let ν : S → ℝ := fun q ↦ (n q : ℝ) - 1
  have hν_pos : ∀ q : S, 0 < ν q := fun q ↦ by
    have : (2 : ℝ) ≤ n q := by exact_mod_cast hn q
    dsimp [ν]
    linarith
  have hq_lo_pos : ∀ q : S, 0 < (chiSquaredMeasure (ν q)).quantile a :=
    fun q ↦ chiSquaredMeasure_quantile_pos (hν_pos q) ha0 ha1
  let Z_data : S → Ω_data → ℝ := fun q ω₂ ↦
    (sampleMean (fun i : Fin (n q) ↦ Y q i ω₂) - queryMean φQ θstar.1 q.1) /
      Real.sqrt (queryVar φQ θstar.2 q.1 / (n q : ℝ))
  let H_data : S → Ω_data → ℝ := fun q ω₂ ↦
    ν q * (sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω₂) / ν q) / queryVar φQ θstar.2 q.1
  let T_data : Ω_data → ℝ := fun ω₂ ↦ jointPivotStat S ν (fun q ↦ Z_data q ω₂) (fun q ↦ H_data q ω₂)
  have hT_data_law : HasLaw T_data (jointPivotLaw S ν) P_data :=
    hasLaw_jointPivotStat_of_iIndepFun φQ S θstar hn hind_data hY_data hv
  have hH_law : ∀ q : S, HasLaw (H_data q) (chiSquaredMeasure (ν q)) P_data := by
    intro q
    let sd : ℝ := Real.sqrt (queryVar φQ θstar.2 q.1)
    have hsd : 0 < sd := Real.sqrt_pos.mpr (hv q)
    have hsd_sq : sd ^ 2 = queryVar φQ θstar.2 q.1 := Real.sq_sqrt (hv q).le
    have hnn : (queryVar φQ θstar.2 q.1).toNNReal = ⟨sd ^ 2, sq_nonneg sd⟩ := by
      ext
      rw [Real.coe_toNNReal _ (hv q).le]
      exact hsd_sq.symm
    have hYq : ∀ i : Fin (n q),
        HasLaw (Y q i) (gaussianReal (queryMean φQ θstar.1 q.1) ⟨sd ^ 2, sq_nonneg sd⟩) P_data := by
      intro i
      have hi := hY_data q i
      rw [queryLaw_def, projLaw_def, ← queryMean_def, ← queryVar_def] at hi
      rwa [hnn] at hi
    have hind_q : iIndepFun (Y q) P_data :=
      hind_data.precomp (g := fun i : Fin (n q) ↦ (⟨q, i⟩ : Σ q' : S, Fin (n q')))
        fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    have hcochran := hasLaw_sampleMean_sampleSumSqDev_of_iIndepFun_fin
      (by have := hn q; omega : 0 < n q) hsd hind_q hYq
    have : IsProbabilityMeasure (chiSquaredMeasure (ν q)) :=
      isProbabilityMeasure_chiSquaredMeasure (hν_pos q).le
    have : IsProbabilityMeasure
        (gaussianReal (queryMean φQ θstar.1 q.1) ⟨sd ^ 2 / (n q : ℝ), by positivity⟩) :=
      instIsProbabilityMeasureGaussianReal _ _
    have hsnd : HasLaw Prod.snd
        (((gaussianReal (queryMean φQ θstar.1 q.1) ⟨sd ^ 2 / (n q : ℝ), by positivity⟩).prod
          (chiSquaredMeasure (ν q))).snd)
        ((gaussianReal (queryMean φQ θstar.1 q.1) ⟨sd ^ 2 / (n q : ℝ), by positivity⟩).prod
          (chiSquaredMeasure (ν q))) := ⟨by fun_prop, rfl⟩
    have hchi := hsnd.comp hcochran
    rw [Measure.snd_prod] at hchi
    have hHeq : (fun ω₂ ↦ sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω₂) / sd ^ 2) = H_data q := by
      ext ω₂
      dsimp [H_data]
      rw [mul_div_cancel₀ _ (hν_pos q).ne', hsd_sq]
    simpa only [Function.comp_def, hHeq] using hchi
  let E_lo : S → Set (Ω_cal × Ω_data) := fun q ↦
    {ω | H_data q ω.2 < (chiSquaredMeasure (ν q)).quantile a}
  let E_hi : S → Set (Ω_cal × Ω_data) := fun q ↦
    {ω | (chiSquaredMeasure (ν q)).quantile (1 - a) < H_data q ω.2}
  let E_piv : Set (Ω_cal × Ω_data) :=
    {ω | TauCeti.orderStatistic k_j (fun b : Fin B ↦ T_cal b ω.1) < T_data ω.2}
  have hE_lo_le : ∀ q : S, (P_cal.prod P_data).real (E_lo q) ≤ a := by
    intro q
    let H' := (hH_law q).aemeasurable.mk (H_data q)
    have hae_prod : E_lo q =ᵐ[P_cal.prod P_data]
        Prod.snd ⁻¹' {ω₂ | H' ω₂ < (chiSquaredMeasure (ν q)).quantile a} := by
      have hae2 := QuasiMeasurePreserving.ae
        (measurePreserving_snd (μ := P_cal) (ν := P_data)).quasiMeasurePreserving
        (hH_law q).aemeasurable.ae_eq_mk
      filter_upwards [hae2] with ω hω
      simp [E_lo, H', hω]
    have hae_data : {ω₂ | H' ω₂ < (chiSquaredMeasure (ν q)).quantile a} =ᵐ[P_data]
        {ω₂ | H_data q ω₂ < (chiSquaredMeasure (ν q)).quantile a} := by
      filter_upwards [(hH_law q).aemeasurable.ae_eq_mk] with ω₂ hω₂
      simp [H', hω₂]
    rw [measureReal_congr hae_prod, Measure.real_def,
      ← Measure.map_apply measurable_snd
        (measurableSet_lt (hH_law q).aemeasurable.measurable_mk measurable_const),
      Measure.map_snd_prod, measure_univ, one_smul, ← Measure.real_def,
      measureReal_congr hae_data]
    exact measureReal_lt_chiSquaredMeasure_quantile_le (hν_pos q) ha0 (hH_law q)
  have hE_hi_le : ∀ q : S, (P_cal.prod P_data).real (E_hi q) ≤ a := by
    intro q
    let H' := (hH_law q).aemeasurable.mk (H_data q)
    have hae_prod : E_hi q =ᵐ[P_cal.prod P_data]
        Prod.snd ⁻¹' {ω₂ | (chiSquaredMeasure (ν q)).quantile (1 - a) < H' ω₂} := by
      have hae2 := QuasiMeasurePreserving.ae
        (measurePreserving_snd (μ := P_cal) (ν := P_data)).quasiMeasurePreserving
        (hH_law q).aemeasurable.ae_eq_mk
      filter_upwards [hae2] with ω hω
      simp [E_hi, H', hω]
    have hae_data : {ω₂ | (chiSquaredMeasure (ν q)).quantile (1 - a) < H' ω₂} =ᵐ[P_data]
        {ω₂ | (chiSquaredMeasure (ν q)).quantile (1 - a) < H_data q ω₂} := by
      filter_upwards [(hH_law q).aemeasurable.ae_eq_mk] with ω₂ hω₂
      simp [H', hω₂]
    rw [measureReal_congr hae_prod, Measure.real_def,
      ← Measure.map_apply measurable_snd
        (measurableSet_lt measurable_const (hH_law q).aemeasurable.measurable_mk),
      Measure.map_snd_prod, measure_univ, one_smul, ← Measure.real_def,
      measureReal_congr hae_data]
    exact measureReal_chiSquaredMeasure_quantile_lt_le (hν_pos q) ha0 ha1 (hH_law q)
  have hE_piv_le : (P_cal.prod P_data).real E_piv ≤ δ_p / (J : ℝ) + δ_c / (J : ℝ) :=
    prod_pivot_exceed_le hT_data_law.aemeasurable hind_cal
      (fun b ↦ by simpa only [hT_data_law.map_eq] using hT_cal b) k_j hδp_nonneg hδp_le hbin
  refine (measureReal_mono (s₂ := (⋃ q : S, E_lo q) ∪ (⋃ q : S, E_hi q) ∪ E_piv) ?_).trans ?_
  · intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨⟨hnot_lo, hnot_hi⟩, hnot_piv⟩ := hnot
    have hH_ge : ∀ q : S, (chiSquaredMeasure (ν q)).quantile a ≤ H_data q ω.2 :=
      fun q ↦ not_lt.mp (hnot_lo q)
    have hH_le : ∀ q : S, H_data q ω.2 ≤ (chiSquaredMeasure (ν q)).quantile (1 - a) :=
      fun q ↦ not_lt.mp (hnot_hi q)
    have hT_le : T_data ω.2 ≤ TauCeti.orderStatistic k_j (fun b : Fin B ↦ T_cal b ω.1) :=
      not_lt.mp hnot_piv
    have hU_bounds : ∀ q : S,
        queryVar φQ θstar.2 q.1 ≤
          jointVarUpper (ν q)
            (sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω.2) / ((n q : ℝ) - 1))
            ((chiSquaredMeasure (ν q)).quantile a) ∧
        jointVarUpper (ν q)
            (sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω.2) / ((n q : ℝ) - 1))
            ((chiSquaredMeasure (ν q)).quantile a) ≤
          ((chiSquaredMeasure (ν q)).quantile (1 - a) / (chiSquaredMeasure (ν q)).quantile a) *
            queryVar φQ θstar.2 q.1 := by
      intro q
      refine ⟨le_jointVarUpper_of_quantile_le (hq_lo_pos q) (hv q) (hH_ge q),
        jointVarUpper_le_mul_of_le_quantile (hq_lo_pos q) (hv q) (hH_le q)⟩
    have herr_le : jointNormalizedSqErr φQ S
        (fun q : S ↦ sampleMean (fun i : Fin (n q) ↦ Y q i ω.2))
        (fun q : S ↦ sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω.2) / ((n q : ℝ) - 1))
        (fun q : S ↦ jointVarUpper (ν q)
          (sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω.2) / ((n q : ℝ) - 1))
          ((chiSquaredMeasure (ν q)).quantile a))
        n θstar ≤ TauCeti.orderStatistic k_j (fun b : Fin B ↦ T_cal b ω.1) :=
      (jointNormalizedSqErr_le_pivotStat φQ S θstar _ _ _ n hn hv
        (fun q ↦ (hU_bounds q).1)).trans hT_le
    have hmem_joint : θstar ∈ jointConfidenceSet φQ S Θ
        (fun q : S ↦ sampleMean (fun i : Fin (n q) ↦ Y q i ω.2))
        (fun q : S ↦ sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω.2) / ((n q : ℝ) - 1))
        (fun q : S ↦ jointVarUpper (ν q)
          (sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω.2) / ((n q : ℝ) - 1))
          ((chiSquaredMeasure (ν q)).quantile a))
        n (TauCeti.orderStatistic k_j (fun b : Fin B ↦ T_cal b ω.1)) eligible := by
      by_cases helig : eligible
      · exact (mem_jointConfidenceSet_of_eligible _ _ _ _ _ _ _ _ helig _).mpr ⟨hθstar, herr_le⟩
      · rw [jointConfidenceSet_def,
          (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ False.elim (helig h)]
        exact hθstar
    exact hω ⟨hmem_joint, hU_bounds⟩
  · calc (P_cal.prod P_data).real ((⋃ q : S, E_lo q) ∪ (⋃ q : S, E_hi q) ∪ E_piv)
        ≤ (P_cal.prod P_data).real ((⋃ q : S, E_lo q) ∪ (⋃ q : S, E_hi q)) +
            (P_cal.prod P_data).real E_piv := measureReal_union_le _ _
      _ ≤ (P_cal.prod P_data).real (⋃ q : S, E_lo q) +
            (P_cal.prod P_data).real (⋃ q : S, E_hi q) +
            (P_cal.prod P_data).real E_piv := by
            gcongr
            exact measureReal_union_le _ _
      _ ≤ (∑ q : S, (P_cal.prod P_data).real (E_lo q)) +
            (∑ q : S, (P_cal.prod P_data).real (E_hi q)) +
            (δ_p / (J : ℝ) + δ_c / (J : ℝ)) := by
            gcongr
            · exact measureReal_iUnion_fintype_le E_lo
            · exact measureReal_iUnion_fintype_le E_hi
      _ ≤ (∑ _q : S, a) + (∑ _q : S, a) + (δ_p / (J : ℝ) + δ_c / (J : ℝ)) := by
            gcongr with q _ q _
            · exact hE_lo_le q
            · exact hE_hi_le q
      _ = 2 * (S.card : ℝ) * a + δ_p / (J : ℝ) + δ_c / (J : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
            ring

/-- **Single-checkpoint joint confidence ellipsoid coverage**: at checkpoint `j`, the joint
moment ellipsoid `C_j^{joint}` fails to
cover `θ★ ∈ Θ` with probability at most `2 * |S| * a + δ_p / J + δ_c / J` over calibration and
data. -/
theorem jointConfidenceSet_coverage {M B J : ℕ} {Q Ω_cal Ω_data : Type*}
    [MeasurableSpace Ω_cal] [MeasurableSpace Ω_data]
    {P_cal : Measure Ω_cal} [IsProbabilityMeasure P_cal]
    {P_data : Measure Ω_data} [IsProbabilityMeasure P_data]
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ)
    {n : S → ℕ} (hn : ∀ q : S, 2 ≤ n q)
    {Y : ∀ q : S, Fin (n q) → Ω_data → ℝ}
    (hind_data : iIndepFun (fun p : Σ q : S, Fin (n q) ↦ Y p.1 p.2) P_data)
    (hY_data : ∀ (q : S) (i : Fin (n q)), HasLaw (Y q i) (queryLaw φQ θstar.1 θstar.2 q.1) P_data)
    (hv : ∀ q : S, 0 < queryVar φQ θstar.2 q.1)
    {T_cal : Fin B → Ω_cal → ℝ}
    (hind_cal : iIndepFun T_cal P_cal)
    (hT_cal : ∀ b : Fin B, HasLaw (T_cal b) (jointPivotLaw S (fun q ↦ (n q : ℝ) - 1)) P_cal)
    (k_j : Fin B) {a δ_p δ_c : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hδp_nonneg : 0 ≤ δ_p / (J : ℝ)) (hδp_le : δ_p / (J : ℝ) ≤ 1)
    (hbin : (Bin(ℝ, B, ⟨1 - δ_p / (J : ℝ),
        ⟨sub_nonneg.mpr hδp_le, sub_le_self 1 hδp_nonneg⟩⟩)).real
      (Set.Ici ((k_j.1 : ℝ) + 1)) ≤ δ_c / (J : ℝ))
    (eligible : Prop) :
    (P_cal.prod P_data).real {ω : Ω_cal × Ω_data |
      let ybar := fun q : S ↦ sampleMean (fun i : Fin (n q) ↦ Y q i ω.2)
      let sSq := fun q : S ↦ sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω.2) / ((n q : ℝ) - 1)
      let U := fun q : S ↦
        jointVarUpper ((n q : ℝ) - 1) (sSq q) ((chiSquaredMeasure ((n q : ℝ) - 1)).quantile a)
      let c_j := TauCeti.orderStatistic k_j (fun b : Fin B ↦ T_cal b ω.1)
      θstar ∉ jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible} ≤
      2 * (S.card : ℝ) * a + δ_p / (J : ℝ) + δ_c / (J : ℝ) := by
  have hsub : {ω : Ω_cal × Ω_data |
      let ybar := fun q : S ↦ sampleMean (fun i : Fin (n q) ↦ Y q i ω.2)
      let sSq := fun q : S ↦ sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω.2) / ((n q : ℝ) - 1)
      let U := fun q : S ↦
        jointVarUpper ((n q : ℝ) - 1) (sSq q) ((chiSquaredMeasure ((n q : ℝ) - 1)).quantile a)
      let c_j := TauCeti.orderStatistic k_j (fun b : Fin B ↦ T_cal b ω.1)
      θstar ∉ jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible} ⊆
      {ω : Ω_cal × Ω_data |
      let ybar := fun q : S ↦ sampleMean (fun i : Fin (n q) ↦ Y q i ω.2)
      let sSq := fun q : S ↦ sampleSumSqDev (fun i : Fin (n q) ↦ Y q i ω.2) / ((n q : ℝ) - 1)
      let ν := fun q : S ↦ (n q : ℝ) - 1
      let U := fun q : S ↦ jointVarUpper (ν q) (sSq q) ((chiSquaredMeasure (ν q)).quantile a)
      let c_j := TauCeti.orderStatistic k_j (fun b : Fin B ↦ T_cal b ω.1)
      let ρ := fun q : S ↦
        (chiSquaredMeasure (ν q)).quantile (1 - a) / (chiSquaredMeasure (ν q)).quantile a
      ¬ (θstar ∈ jointConfidenceSet φQ S Θ ybar sSq U n c_j eligible ∧
        ∀ q : S, queryVar φQ θstar.2 q.1 ≤ U q ∧ U q ≤ ρ q * queryVar φQ θstar.2 q.1)} := by
    intro ω hω hgood
    exact hω hgood.1
  exact (measureReal_mono hsub).trans
    (single_checkpoint_joint_bad_le φQ S hθstar hn hind_data hY_data hv
      hind_cal hT_cal k_j ha0 ha1 hδp_nonneg hδp_le hbin eligible)

/-- **Proposition 3, Part 1 (Simultaneous joint-region coverage across all `J` checkpoints)**:
with `δ = δ_s + δ_p + δ_c` and
`a = δ_s / (2 |S| J)`, the calibrated joint confidence ellipsoids `C_j^{joint}` simultaneously
cover `θ★ ∈ Θ` at all `j : Fin J` with probability at least `1 - δ` over calibration and data. -/
theorem proposition_three_joint_coverage {M J : ℕ} {Q Ω_cal Ω_data : Type*}
    [MeasurableSpace Ω_cal] [MeasurableSpace Ω_data]
    {P_cal : Measure Ω_cal} [IsProbabilityMeasure P_cal]
    {P_data : Measure Ω_data} [IsProbabilityMeasure P_data]
    (φQ : Q → EuclideanSpace ℝ (Fin M)) (S : Finset Q)
    {Θ : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    {θstar : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ} (hθstar : θstar ∈ Θ)
    {n : Fin J → S → ℕ} (hn : ∀ (j : Fin J) (q : S), 2 ≤ n j q)
    {Y : ∀ (j : Fin J) (q : S), Fin (n j q) → Ω_data → ℝ}
    (hind_data : ∀ j : Fin J, iIndepFun (fun p : Σ q : S, Fin (n j q) ↦ Y j p.1 p.2) P_data)
    (hY_data : ∀ (j : Fin J) (q : S) (i : Fin (n j q)),
      HasLaw (Y j q i) (queryLaw φQ θstar.1 θstar.2 q.1) P_data)
    (hv : ∀ q : S, 0 < queryVar φQ θstar.2 q.1)
    {B : Fin J → ℕ} {T_cal : ∀ j : Fin J, Fin (B j) → Ω_cal → ℝ}
    (hind_cal : ∀ j : Fin J, iIndepFun (T_cal j) P_cal)
    (hT_cal : ∀ (j : Fin J) (b : Fin (B j)),
      HasLaw (T_cal j b) (jointPivotLaw S (fun q ↦ (n j q : ℝ) - 1)) P_cal)
    (k_j : ∀ j : Fin J, Fin (B j))
    {δ_s δ_p δ_c : ℝ} (hS : 0 < S.card) (hJ : 0 < J)
    (hδs_pos : 0 < δ_s) (hδs_lt : δ_s < 2 * (S.card : ℝ) * (J : ℝ))
    (hδp_nonneg : 0 ≤ δ_p / (J : ℝ)) (hδp_le : δ_p / (J : ℝ) ≤ 1)
    (hbin : ∀ j : Fin J, (Bin(ℝ, B j, ⟨1 - δ_p / (J : ℝ),
        ⟨sub_nonneg.mpr hδp_le, sub_le_self 1 hδp_nonneg⟩⟩)).real
      (Set.Ici (((k_j j).1 : ℝ) + 1)) ≤ δ_c / (J : ℝ))
    (eligible : Fin J → Prop) :
    let a := δ_s / (2 * (S.card : ℝ) * (J : ℝ))
    1 - (δ_s + δ_p + δ_c) ≤
      (P_cal.prod P_data).real {ω : Ω_cal × Ω_data | ∀ j : Fin J,
        let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω.2)
        let sSq := fun q : S ↦
          sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω.2) / ((n j q : ℝ) - 1)
        let U := fun q : S ↦
          jointVarUpper ((n j q : ℝ) - 1) (sSq q)
            ((chiSquaredMeasure ((n j q : ℝ) - 1)).quantile a)
        let c_j := TauCeti.orderStatistic (k_j j) (fun b : Fin (B j) ↦ T_cal j b ω.1)
        θstar ∈ jointConfidenceSet φQ S Θ ybar sSq U (n j) c_j (eligible j)} := by
  intro a
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by
    dsimp [a]
    rw [div_lt_one (by positivity)]
    exact hδs_lt
  refine one_sub_le_of_measureReal_compl_le' ?_
  let BadJ : Fin J → Set (Ω_cal × Ω_data) := fun j ↦ {ω : Ω_cal × Ω_data |
    let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω.2)
    let sSq := fun q : S ↦
      sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω.2) / ((n j q : ℝ) - 1)
    let U := fun q : S ↦
      jointVarUpper ((n j q : ℝ) - 1) (sSq q) ((chiSquaredMeasure ((n j q : ℝ) - 1)).quantile a)
    let c_j := TauCeti.orderStatistic (k_j j) (fun b : Fin (B j) ↦ T_cal j b ω.1)
    θstar ∉ jointConfidenceSet φQ S Θ ybar sSq U (n j) c_j (eligible j)}
  have hsub : {ω : Ω_cal × Ω_data | ∀ j : Fin J,
      let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω.2)
      let sSq := fun q : S ↦
        sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω.2) / ((n j q : ℝ) - 1)
      let U := fun q : S ↦
        jointVarUpper ((n j q : ℝ) - 1) (sSq q) ((chiSquaredMeasure ((n j q : ℝ) - 1)).quantile a)
      let c_j := TauCeti.orderStatistic (k_j j) (fun b : Fin (B j) ↦ T_cal j b ω.1)
      θstar ∈ jointConfidenceSet φQ S Θ ybar sSq U (n j) c_j (eligible j)}ᶜ ⊆
      ⋃ j : Fin J, BadJ j := by
    intro ω hω
    change ¬∀ j : Fin J, _ at hω
    push Not at hω
    obtain ⟨j, hj⟩ := hω
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  calc (P_cal.prod P_data).real {ω : Ω_cal × Ω_data | ∀ j : Fin J, _}ᶜ
      ≤ (P_cal.prod P_data).real (⋃ j : Fin J, BadJ j) := measureReal_mono hsub
    _ ≤ ∑ j : Fin J, (P_cal.prod P_data).real (BadJ j) := measureReal_iUnion_fintype_le BadJ
    _ ≤ ∑ _j : Fin J, (2 * (S.card : ℝ) * a + δ_p / (J : ℝ) + δ_c / (J : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ jointConfidenceSet_coverage φQ S hθstar (hn j)
            (hind_data j) (hY_data j) hv (hind_cal j) (hT_cal j) (k_j j)
            ha0 ha1 hδp_nonneg hδp_le (hbin j) (eligible j)
    _ = (J : ℝ) * (2 * (S.card : ℝ) * a + δ_p / (J : ℝ) + δ_c / (J : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = δ_s + δ_p + δ_c := by
          dsimp [a]
          field_simp [hS_pos.ne', hJ_pos.ne']

end PivotAndOrderStat

/-! ### 2. Concrete Non-Vacuity Witness -/

section ConcreteNonVacuityWitness

/-- Concrete `Fin 2` witness verifying joint consistency of `jointPivotStat`, `jointPivotLaw`,
`TauCeti.orderStatistic`, `jointNormalizedSqErr_le_pivotStat`, the `Bin(3, 1/2)` calibration
condition (`δ_s = 1/8`, `δ_p = 1/2`, `δ_c = 1/4`), and `proposition_three_joint_coverage` on
a non-degenerate product Gaussian space. -/
theorem jointRegionCoverage_fin_two_witness :
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Finset (Fin 2) := Finset.univ
    let n : Fin 1 → S → ℕ := fun _ _ ↦ 3
    let P_data : Measure ((p : Σ _ : S, Fin 3) → ℝ) :=
      Measure.pi fun p ↦ queryLaw φ μ S₀ p.1.1
    let P_cal : Measure (Fin 3 → ℝ) :=
      Measure.pi fun _ ↦ jointPivotLaw S (fun q ↦ (n 0 q : ℝ) - 1)
    let Y : Fin 1 → ∀ q : S, Fin (n 0 q) → ((p : Σ _ : S, Fin 3) → ℝ) → ℝ :=
      fun _ q i ω ↦ ω ⟨q, i⟩
    let T_cal : Fin 1 → Fin 3 → (Fin 3 → ℝ) → ℝ := fun _ b ω ↦ ω b
    let k_j : Fin 1 → Fin 3 := fun _ ↦ 2
    let p_target : I := ⟨1 - (1 / 2 : ℝ) / ((1 : ℕ) : ℝ), ⟨by norm_num, by norm_num⟩⟩
    let a : ℝ := (1 / 8 : ℝ) / (2 * (S.card : ℝ) * ((1 : ℕ) : ℝ))
    TauCeti.orderStatistic (2 : Fin 3) ![1, 3, 2] ≤ (3 : ℝ) ∧
      jointNormalizedSqErr φ S (fun q ↦ queryMean φ μ q.1) (fun q ↦ queryVar φ S₀ q.1)
        (fun _ ↦ 2) (n 0) (μ, S₀) ≤
        jointPivotStat S (fun q ↦ (n 0 q : ℝ) - 1) (fun _ ↦ 0) (fun _ ↦ 2) ∧
      (Bin(ℝ, 3, p_target)).real (Set.Ici (((k_j 0).1 : ℝ) + 1)) ≤
        (1 / 4 : ℝ) / ((1 : ℕ) : ℝ) ∧
      1 - ((1 / 8 : ℝ) + 1 / 2 + 1 / 4) ≤
        (P_cal.prod P_data).real {ω : (Fin 3 → ℝ) × ((p : Σ _ : S, Fin 3) → ℝ) | ∀ j : Fin 1,
          let ybar := fun q : S ↦ sampleMean (fun i : Fin (n j q) ↦ Y j q i ω.2)
          let sSq := fun q : S ↦
            sampleSumSqDev (fun i : Fin (n j q) ↦ Y j q i ω.2) / ((n j q : ℝ) - 1)
          let U := fun q : S ↦
            jointVarUpper ((n j q : ℝ) - 1) (sSq q)
              ((chiSquaredMeasure ((n j q : ℝ) - 1)).quantile a)
          let c_j := TauCeti.orderStatistic (k_j j) (fun b : Fin 3 ↦ T_cal j b ω.1)
          (μ, S₀) ∈ jointConfidenceSet φ S Set.univ ybar sSq U (n j) c_j True} := by
  intro φ μ S₀ S n P_data P_cal Y T_cal k_j p_target a
  have hstat : TauCeti.orderStatistic (2 : Fin 3) ![1, 3, 2] ≤ (3 : ℝ) := by
    rw [TauCeti.orderStatistic_le_iff]
    have hfilt : (Finset.univ.filter fun b : Fin 3 ↦ (![1, 3, 2] : Fin 3 → ℝ) b ≤ 3) =
        Finset.univ := by
      ext b
      fin_cases b <;> norm_num
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hv_one : ∀ q : S, queryVar φ S₀ q.1 = 1 := by
    rintro ⟨q, _⟩
    fin_cases q <;> simp [queryVar_apply, φ, S₀]
  have hv_pos : ∀ q : S, 0 < queryVar φ S₀ q.1 := fun q ↦ by rw [hv_one q]; norm_num
  have herr_le := jointNormalizedSqErr_le_pivotStat φ S (μ, S₀)
    (fun q ↦ queryMean φ μ q.1) (fun q ↦ queryVar φ S₀ q.1) (fun _ ↦ 2) (n 0)
    (fun _ ↦ by dsimp [n]; norm_num) hv_pos (fun q ↦ by rw [hv_one q]; norm_num)
  have herr_le' : jointNormalizedSqErr φ S (fun q ↦ queryMean φ μ q.1)
      (fun q ↦ queryVar φ S₀ q.1) (fun _ ↦ 2) (n 0) (μ, S₀) ≤
      jointPivotStat S (fun q ↦ (n 0 q : ℝ) - 1) (fun _ ↦ 0) (fun _ ↦ 2) := by
    refine herr_le.trans (le_of_eq ?_)
    simp only [jointPivotStat_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hv_one q]
    dsimp [n]
    norm_num
  have hbin : (Bin(ℝ, 3, p_target)).real (Set.Ici (((k_j 0).1 : ℝ) + 1)) ≤
      (1 / 4 : ℝ) / ((1 : ℕ) : ℝ) := by
    have h3 : (((k_j 0).1 : ℝ) + 1) = (3 : ℝ) := by dsimp [k_j]; norm_num
    rw [h3]
    have hae0 : ∀ᵐ k ∂Bin(3, p_target), k ≤ 3 :=
      ae_le_of_hasLaw_binomial ⟨aemeasurable_id, Measure.map_id⟩
    have hae : ∀ᵐ x ∂Bin(ℝ, 3, p_target), x ≤ (3 : ℝ) := by
      refine (ae_map_iff measurable_from_top.aemeasurable
        (measurableSet_le measurable_id measurable_const)).mpr ?_
      exact hae0.mono fun k hk ↦ Nat.cast_le.mpr hk
    have hsub_ae : (Set.Ici (3 : ℝ)) ≤ᵐ[Bin(ℝ, 3, p_target)] ({(3 : ℝ)} : Set ℝ) :=
      hae.mono fun x hx hge ↦ le_antisymm hx hge
    have hreal_mono :
        (Bin(ℝ, 3, p_target)).real (Set.Ici (3 : ℝ)) ≤
          (Bin(ℝ, 3, p_target)).real {(3 : ℝ)} := by
      rw [Measure.real_def, Measure.real_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
    calc (Bin(ℝ, 3, p_target)).real (Set.Ici (3 : ℝ))
        ≤ (Bin(ℝ, 3, p_target)).real {(3 : ℝ)} := hreal_mono
      _ = (p_target : ℝ) ^ 3 := map_cast_binomial_real_self 3 p_target
      _ ≤ (1 / 4 : ℝ) / ((1 : ℕ) : ℝ) := by
          have hp : (p_target : ℝ) = 1 / 2 := by dsimp [p_target]; norm_num
          rw [hp]
          norm_num
  have : ∀ p : Σ _ : S, Fin 3, IsProbabilityMeasure (queryLaw φ μ S₀ p.1.1) :=
    fun _ ↦ inferInstance
  have : IsProbabilityMeasure (jointPivotLaw S (fun q : S ↦ (n 0 q : ℝ) - 1)) :=
    isProbabilityMeasure_jointPivotLaw S (fun _ ↦ by dsimp [n]; norm_num)
  have hind_data : ∀ j : Fin 1,
      iIndepFun (fun p : Σ q : S, Fin (n j q) ↦ Y j p.1 p.2) P_data := by
    intro j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact iIndepFun_pi (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hY_data : ∀ (j : Fin 1) (q : S) (i : Fin (n j q)),
      HasLaw (Y j q i) (queryLaw φ μ S₀ q.1) P_data := by
    intro j q i
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact ⟨(measurable_pi_apply (Sigma.mk q i : Σ _ : S, Fin 3)).aemeasurable,
      (measurePreserving_eval (μ := fun p : Σ _ : S, Fin 3 ↦ queryLaw φ μ S₀ p.1.1)
        (Sigma.mk q i)).map_eq⟩
  have hind_cal : ∀ j : Fin 1, iIndepFun (T_cal j) P_cal :=
    fun _ ↦ iIndepFun_pi (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hT_cal : ∀ (j : Fin 1) (b : Fin 3),
      HasLaw (T_cal j b) (jointPivotLaw S (fun q ↦ (n j q : ℝ) - 1)) P_cal := by
    intro j b
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact ⟨(measurable_pi_apply b).aemeasurable,
      (measurePreserving_eval
        (μ := fun _ : Fin 3 ↦ jointPivotLaw S (fun q ↦ (n 0 q : ℝ) - 1)) b).map_eq⟩
  have hcov := proposition_three_joint_coverage φ S (Set.mem_univ (μ, S₀))
    (n := n) (fun _ _ ↦ by dsimp [n]; norm_num) hind_data hY_data hv_pos
    hind_cal hT_cal k_j (δ_s := 1 / 8) (δ_p := 1 / 2) (δ_c := 1 / 4)
    Finset.univ_nonempty.card_pos zero_lt_one (by norm_num)
    (by simp [S]; norm_num) (by norm_num) (by norm_num)
    (fun j ↦ by
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact hbin)
    (fun _ ↦ True)
  refine ⟨hstat, herr_le', hbin, ?_⟩
  exact hcov

end ConcreteNonVacuityWitness

end Papers.arxiv_2610_34493
