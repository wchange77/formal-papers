module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajmadan Lakshmanan, Alois Pichler, "Soft
   Quantization using Entropic Regularization", arXiv:2309.04428,
   https://arxiv.org/abs/2309.04428. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04428.Quantization
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic

import TauCeti.Probability.Moments.Covariance

/-!
# Measure Centers and Dirac Quantization Costs

Formalization of Definition 4.2 (center of a measure) and the exact quantization cost of a Dirac
target measure from *Soft Quantization using Entropic Regularization* (`arXiv:2309.04428v1`).

## Main declarations

* `Papers.arxiv_2309_04428.IsMeasureCenter`,
  `Papers.arxiv_2309_04428.integrable_dist_rpow_of_integrable`,
  `Papers.arxiv_2309_04428.isMeasureCenter_iff_integral_le`,
  `Papers.arxiv_2309_04428.exists_isMeasureCenter`,
  `Papers.arxiv_2309_04428.isMeasureCenter_two_iff_integral_eq_inner`,
  `Papers.arxiv_2309_04428.isMeasureCenter_two_iff_integral_eq`,
  `Papers.arxiv_2309_04428.isMeasureCenter_two_iff_integral_eq_real`: Fréchet centers and
  quadratic mean identification.
* `Papers.arxiv_2309_04428.isCoupling_dirac_right_eq_prod`,
  `Papers.arxiv_2309_04428.fixedMarginalQuantCost_dirac_right`,
  `Papers.arxiv_2309_04428.freeMarginalQuantCost_dirac_right`: couplings with a Dirac marginal
  and fixed/free-marginal entropic quantization costs against `Measure.dirac a`.

## Source correspondence

* Section 4.3 (Definition 4.2): `IsMeasureCenter`, `integrable_dist_rpow_of_integrable`,
  `isMeasureCenter_iff_integral_le`, `exists_isMeasureCenter`,
  `isMeasureCenter_two_iff_integral_eq_inner`, `isMeasureCenter_two_iff_integral_eq`,
  `isMeasureCenter_two_iff_integral_eq_real`, `isCoupling_dirac_right_eq_prod`,
  `fixedMarginalQuantCost_dirac_right`, `freeMarginalQuantCost_dirac_right`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2309_04428

private lemma eq_dirac_of_compl_zero {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {Q : Measure X} [IsProbabilityMeasure Q] {a : X} (h0 : Q ({a}ᶜ : Set X) = 0) :
    Q = Measure.dirac a := by
  have ha1 : Q {a} = 1 := by
    have h := measure_add_measure_compl (μ := Q) (measurableSet_singleton a)
    rwa [h0, add_zero, measure_univ] at h
  ext s hs; by_cases ha : a ∈ s
  · rw [Measure.dirac_apply_of_mem ha]
    exact le_antisymm prob_le_one (ha1 ▸ measure_mono (Set.singleton_subset_iff.mpr ha))
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem ha]
    exact nonpos_iff_eq_zero.mp ((measure_mono (Set.subset_compl_singleton_iff.mpr ha)).trans_eq h0)

/-! ### Section 1: Measure Centers -/

section MeasureCenters

/-- A point `a : X` is an `r`-center of a measure `P` when it is an `(ENNReal.ofReal r)`-Fréchet
barycenter of `P`. -/
def IsMeasureCenter {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P : Measure X) (r : ℝ) (a : X) : Prop :=
  TauCeti.IsFrechetBarycenter (ENNReal.ofReal r) P a

/-- Definitional expansion of `IsMeasureCenter`. -/
theorem isMeasureCenter_def {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P : Measure X) (r : ℝ) (a : X) :
    IsMeasureCenter P r a = TauCeti.IsFrechetBarycenter (ENNReal.ofReal r) P a := rfl

/-- Characterization of `IsMeasureCenter`. -/
@[simp, grind =]
theorem isMeasureCenter_iff {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (P : Measure X) (r : ℝ) (a : X) :
    IsMeasureCenter P r a ↔ TauCeti.IsFrechetBarycenter (ENNReal.ofReal r) P a := Iff.rfl

/-- If `ξ ↦ dist x₀ ξ ^ r` is `P`-integrable (`1 ≤ r`) on a finite measure space, then
`ξ ↦ dist x ξ ^ r` is `P`-integrable for every base point `x : X`. -/
theorem integrable_dist_rpow_of_integrable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : Measure X} [IsFiniteMeasure P] {r : ℝ} (hr : 1 ≤ r)
    {x₀ : X} (h₀ : Integrable (fun ξ ↦ dist x₀ ξ ^ r) P) (x : X) :
    Integrable (fun ξ ↦ dist x ξ ^ r) P := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  refine (((integrable_const (dist x x₀ ^ r)).add h₀).const_mul (2 ^ r)).mono'
    ((continuous_const.dist continuous_id).measurable.pow_const r).aestronglyMeasurable
    (ae_of_all P fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
  have htri : dist x ξ ≤ 2 * max (dist x x₀) (dist x₀ ξ) := by
    linarith [dist_triangle x x₀ ξ, le_max_left (dist x x₀) (dist x₀ ξ),
      le_max_right (dist x x₀) (dist x₀ ξ)]
  calc dist x ξ ^ r ≤ (2 * max (dist x x₀) (dist x₀ ξ)) ^ r :=
        Real.rpow_le_rpow dist_nonneg htri hr0
    _ = 2 ^ r * max (dist x x₀) (dist x₀ ξ) ^ r :=
        Real.mul_rpow (by positivity) (le_max_of_le_left dist_nonneg)
    _ ≤ 2 ^ r * (dist x x₀ ^ r + dist x₀ ξ ^ r) := by
        gcongr; rcases le_total (dist x x₀) (dist x₀ ξ) with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg dist_nonneg _)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg dist_nonneg _)

private lemma frechetPower_eq_ofReal_integral {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    {r : ℝ} (hr : 1 ≤ r) {x₀ : X} (h₀ : Integrable (fun ξ ↦ dist x₀ ξ ^ r) P) (x : X) :
    TauCeti.frechetPower (ENNReal.ofReal r) P x = ENNReal.ofReal (∫ ξ, dist x ξ ^ r ∂P) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [TauCeti.frechetPower_def, ENNReal.toReal_ofReal hr0,
    ofReal_integral_eq_lintegral_ofReal (integrable_dist_rpow_of_integrable hr h₀ x)
      (ae_of_all P fun _ ↦ Real.rpow_nonneg dist_nonneg _)]
  exact lintegral_congr fun ξ ↦ by rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr0]

private lemma frechetRadius_ne_top_of_integrable {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    {r : ℝ} (hr : 1 ≤ r) {x₀ : X} (h₀ : Integrable (fun ξ ↦ dist x₀ ξ ^ r) P) (x : X) :
    TauCeti.frechetRadius (ENNReal.ofReal r) P x ≠ ⊤ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr; intro htop
  have hm : AEMeasurable (fun y : X ↦ edist x y) P :=
    ((continuous_const (y := x)).edist continuous_id).measurable.aemeasurable
  have hpow := TauCeti.frechetRadius_rpow_eq_frechetPower
    (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top hm
  rw [htop, ENNReal.toReal_ofReal hr_pos.le, ENNReal.top_rpow_of_pos hr_pos,
    frechetPower_eq_ofReal_integral hr h₀ x] at hpow
  exact ENNReal.ofReal_ne_top hpow.symm

/-- For a probability measure `P` with finite `r`-th moment (`1 ≤ r`), `IsMeasureCenter P r a`
holds if and only if `a` minimizes `x ↦ ∫ ξ, dist x ξ ^ r ∂P`. -/
theorem isMeasureCenter_iff_integral_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {r : ℝ} (hr : 1 ≤ r)
    {x₀ : X} (h₀ : Integrable (fun ξ ↦ dist x₀ ξ ^ r) P) (a : X) :
    IsMeasureCenter P r a ↔ ∀ x, ∫ ξ, dist a ξ ^ r ∂P ≤ ∫ ξ, dist x ξ ^ r ∂P := by
  rw [isMeasureCenter_iff, TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hr)).ne' ENNReal.ofReal_ne_top
    fun z ↦ ((continuous_const (y := z)).edist continuous_id).measurable.aemeasurable]
  simp_rw [frechetPower_eq_ofReal_integral hr h₀]
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨frechetRadius_ne_top_of_integrable hr h₀ a,
    fun x ↦ ENNReal.ofReal_le_ofReal (h x)⟩⟩
  have hx := h.2 x
  rwa [ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _)] at hx

/-- On a proper metric space, any probability measure with finite `r`-th moment (`1 ≤ r`) admits
at least one measure center. -/
theorem exists_isMeasureCenter {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    {r : ℝ} (hr : 1 ≤ r) {x₀ : X} (h₀ : Integrable (fun ξ ↦ dist x₀ ξ ^ r) P) :
    ∃ a : X, IsMeasureCenter P r a :=
  TauCeti.exists_isFrechetBarycenter
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr) P
    (frechetRadius_ne_top_of_integrable hr h₀ x₀)

/-- On a complete real inner product space, a point `a` is a quadratic (`r = 2`) center of a
square-integrable probability measure `P` if and only if `a = ∫ ξ, ξ ∂P`. -/
theorem isMeasureCenter_two_iff_integral_eq_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] (hP : MemLp id 2 P) (a : E) :
    IsMeasureCenter P 2 a ↔ a = ∫ ξ, ξ ∂P := by
  have hint_id : Integrable (fun ξ : E ↦ ξ) P := hP.integrable one_le_two
  have hint_sq0 : Integrable (fun ξ : E ↦ dist (0 : E) ξ ^ (2 : ℝ)) P :=
    ((memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).mp hP).congr
      (ae_of_all P fun ξ ↦ by simp only [id_eq]; rw [dist_zero_left, Real.rpow_two])
  set m : E := ∫ ξ, ξ ∂P
  have hm_int : Integrable (fun ξ : E ↦ ξ - m) P := hint_id.sub (integrable_const m)
  have hmsq : Integrable (fun ξ : E ↦ ‖ξ - m‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hP.sub (memLp_const m)).aestronglyMeasurable).mp
      (hP.sub (memLp_const m))
  have hzero : ∫ ξ, (ξ - m) ∂P = 0 := by
    rw [integral_sub hint_id (integrable_const m), integral_const, probReal_univ, one_smul,
      sub_self]
  have hdecomp : ∀ x : E, ∫ ξ, dist x ξ ^ (2 : ℝ) ∂P = ∫ ξ, ‖ξ - m‖ ^ 2 ∂P + ‖m - x‖ ^ 2 := by
    intro x
    have hlin : Integrable (fun ξ : E ↦ 2 * ⟪ξ - m, m - x⟫_ℝ) P :=
      (hm_int.inner_const (m - x)).const_mul 2
    have hlin_zero : ∫ ξ, 2 * ⟪ξ - m, m - x⟫_ℝ ∂P = 0 := by
      rw [integral_const_mul, show (fun ξ : E ↦ ⟪ξ - m, m - x⟫_ℝ) =
          fun ξ ↦ ⟪m - x, ξ - m⟫_ℝ from funext fun ξ ↦ real_inner_comm _ _,
        integral_inner hm_int, hzero, inner_zero_right, mul_zero]
    have hsum1 : Integrable (fun ξ : E ↦ ‖ξ - m‖ ^ 2 + 2 * ⟪ξ - m, m - x⟫_ℝ) P :=
      hmsq.add hlin
    rw [show (fun ξ : E ↦ dist x ξ ^ (2 : ℝ)) =
        fun ξ ↦ (‖ξ - m‖ ^ 2 + 2 * ⟪ξ - m, m - x⟫_ℝ) + ‖m - x‖ ^ 2 from funext fun ξ ↦ by
          rw [dist_comm, dist_eq_norm, Real.rpow_two, ← norm_add_sq_real, sub_add_sub_cancel],
      integral_add hsum1 (integrable_const _), integral_add hmsq hlin, hlin_zero,
      integral_const, probReal_univ, smul_eq_mul, one_mul, add_zero]
  rw [isMeasureCenter_iff_integral_le (by norm_num) hint_sq0 a]; simp_rw [hdecomp]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · have hle := h m; rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at hle
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith) (sq_nonneg _))))).symm
  · subst h; rw [sub_self, norm_zero, zero_pow two_ne_zero]; linarith [sq_nonneg ‖m - x‖]

/-- On `EuclideanSpace ℝ (Fin d)`, `IsMeasureCenter P 2 a` holds iff `a = ∫ ξ, ξ ∂P`. -/
theorem isMeasureCenter_two_iff_integral_eq {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (a : EuclideanSpace ℝ (Fin d)) :
    IsMeasureCenter P 2 a ↔ a = ∫ ξ, ξ ∂P := by
  have hint_sq0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ dist (0 : _) ξ ^ (2 : ℝ)) P :=
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hP).congr
      (ae_of_all P fun ξ ↦ by simp only [id_eq]; rw [dist_zero_left, Real.rpow_two])
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ ξ, dist x ξ ^ (2 : ℝ) ∂P =
        ‖∫ ξ, ξ ∂P - x‖ ^ 2 + Matrix.trace (TauCeti.covMatrix P) := fun x ↦ by
    rw [show (fun ξ : EuclideanSpace ℝ (Fin d) ↦ dist x ξ ^ (2 : ℝ)) = fun ξ ↦ ‖ξ - x‖ ^ 2 from
      funext fun ξ ↦ by rw [dist_comm, dist_eq_norm, Real.rpow_two]]
    exact TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix P hP x
  rw [isMeasureCenter_iff_integral_le (by norm_num) hint_sq0 a]; simp_rw [hnorm]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · have hle := h (∫ ξ, ξ ∂P); rw [sub_self, norm_zero, zero_pow two_ne_zero] at hle
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith) (sq_nonneg _))))).symm
  · subst h; rw [sub_self, norm_zero, zero_pow two_ne_zero]; linarith [sq_nonneg ‖∫ ξ, ξ ∂P - x‖]

/-- On `ℝ`, `IsMeasureCenter P 2 a` holds iff `a = ∫ ξ, ξ ∂P`. -/
theorem isMeasureCenter_two_iff_integral_eq_real {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (a : ℝ) : IsMeasureCenter P 2 a ↔ a = ∫ ξ, ξ ∂P :=
  isMeasureCenter_two_iff_integral_eq_inner hP a

end MeasureCenters

/-! ### Section 2: Couplings with a Dirac Marginal and Fixed-Dirac Cost -/

section DiracCoupling

/-- Every coupling of a finite measure `P` with a Dirac measure `Measure.dirac a` equals the
product measure `P.prod (Measure.dirac a)`. -/
theorem isCoupling_dirac_right_eq_prod {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsFiniteMeasure P] {a : X} {π : Measure (X × X)}
    (hπ : TauCeti.IsCoupling π P (Measure.dirac a)) : π = P.prod (Measure.dirac a) := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  by_cases ha : a ∈ t
  · have hcompl : π (s ×ˢ tᶜ) = 0 := measure_mono_null (fun z hz ↦ hz.2)
      (by rw [← Measure.snd_apply ht.compl, hπ.snd_eq, Measure.dirac_apply' _ ht.compl]; simp [ha])
    have hunion : s ×ˢ Set.univ = s ×ˢ t ∪ s ×ˢ tᶜ := by
      ext z; simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_union, Set.mem_compl_iff]
      tauto
    have hfst : π (s ×ˢ Set.univ) = P s := by
      rw [show s ×ˢ (Set.univ : Set X) = Prod.fst ⁻¹' s from by ext; simp,
        ← Measure.fst_apply hs, hπ.fst_eq]
    rw [← hfst, hunion, measure_union
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ s ×ˢ t) (h2 : _ ∈ s ×ˢ tᶜ) ↦ h2.2 h1.2)
      (hs.prod ht.compl), hcompl, add_zero, Measure.dirac_apply_of_mem ha, mul_one]
  · have hzero : π (s ×ˢ t) = 0 := measure_mono_null (fun z hz ↦ hz.2)
      (by rw [← Measure.snd_apply ht, hπ.snd_eq, Measure.dirac_apply' _ ht]; simp [ha])
    rw [hzero, Measure.dirac_apply' _ ht]; simp [ha]

/-- For a probability measure `P`, `0 ≤ lam`, and any `a : X`, the fixed-marginal entropic
quantization cost against `Measure.dirac a` equals `∫⁻ ξ, edist ξ a ^ r ∂P`. -/
theorem fixedMarginalQuantCost_dirac_right {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (a : X) {lam : ℝ} (hlam : 0 ≤ lam) (r : ℝ) :
    fixedMarginalQuantCost P (Measure.dirac a) lam r = ∫⁻ ξ, edist ξ a ^ r ∂P := by
  rw [fixedMarginalQuantCost_eq_iInf P (Measure.dirac a) hlam r]
  have hval : ∫⁻ z, edist z.1 z.2 ^ r ∂(P.prod (Measure.dirac a)) = ∫⁻ ξ, edist ξ a ^ r ∂P := by
    let Z : Set X := {y : X | edist y a = 0}
    have hZ_meas : MeasurableSet Z :=
      (isClosed_eq (continuous_id.edist continuous_const) continuous_const).measurableSet
    have hae : ∀ᵐ z : X × X ∂(P.prod (Measure.dirac a)), z.2 ∈ Z := by
      rw [ae_iff]; refine measure_mono_null
        (fun z (hz : z.2 ∈ Zᶜ) ↦ Set.mem_prod.mpr ⟨Set.mem_univ _, hz⟩) ?_
      rw [Measure.prod_prod, Measure.dirac_apply' _ hZ_meas.compl]; simp [Z]
    have hcongr : (fun z : X × X ↦ edist z.1 z.2 ^ r) =ᵐ[P.prod (Measure.dirac a)]
        fun z ↦ edist z.1 a ^ r := by
      filter_upwards [hae] with z hz
      have hdz : edist z.2 a = 0 := hz
      have h1 := (edist_triangle z.1 a z.2).trans_eq (by rw [edist_comm a z.2, hdz, add_zero])
      have h2 := (edist_triangle z.1 z.2 a).trans_eq (by rw [hdz, add_zero])
      rw [le_antisymm h1 h2]
    rw [lintegral_congr_ae hcongr, ← lintegral_map (f := fun ξ : X ↦ edist ξ a ^ r)
      ((continuous_id.edist continuous_const).measurable.pow_const r) measurable_fst]
    change _ = ∫⁻ ξ, edist ξ a ^ r ∂P; rw [← Measure.fst, Measure.fst_prod]
  refine le_antisymm ?_ (le_iInf₂ fun π hπ ↦ ?_)
  · exact (iInf₂_le (P.prod (Measure.dirac a))
      (TauCeti.isCoupling_prod P (Measure.dirac a))).trans_eq
      (by rw [InformationTheory.klDiv_self, mul_zero, add_zero, hval])
  · rw [isCoupling_dirac_right_eq_prod hπ, InformationTheory.klDiv_self, mul_zero, add_zero, hval]

/-- When `0 < lam` and `X` has measurable singletons, the free-marginal cost against
`Measure.dirac a` coincides with the fixed-marginal Dirac cost. -/
theorem freeMarginalQuantCost_dirac_right {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSingletonClass X] (P : Measure X)
    [IsProbabilityMeasure P] (a : X) {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    freeMarginalQuantCost P (Measure.dirac a) lam r =
      fixedMarginalQuantCost P (Measure.dirac a) lam r := by
  refine le_antisymm (freeMarginalQuantCost_le_fixedMarginalQuantCost P _ lam r) ?_
  rw [fixedMarginalQuantCost_dirac_right P a hlam.le r]
  refine le_freeMarginalQuantCost fun π hπ ↦ ?_
  have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, hπ, measure_univ]⟩
  by_cases hkl : InformationTheory.klDiv π (P.prod (Measure.dirac a)) = ⊤
  · rw [hkl, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam).ne', add_top]; exact le_top
  · have hsnd := rem_328 P (Measure.dirac a) hkl
    have hsnd_dirac : π.snd = Measure.dirac a := eq_dirac_of_compl_zero
      (hsnd (s := {a}ᶜ) (by rw [Measure.dirac_apply' _ (measurableSet_singleton a).compl]; simp))
    rw [isCoupling_dirac_right_eq_prod ⟨hπ, hsnd_dirac⟩, InformationTheory.klDiv_self,
      mul_zero, add_zero, ← fixedMarginalQuantCost_dirac_right P a hlam.le r]
    exact (fixedMarginalQuantCost_le (TauCeti.isCoupling_prod P (Measure.dirac a)) _ _).trans_eq
      (by rw [InformationTheory.klDiv_self, mul_zero, add_zero])

end DiracCoupling

end Papers.arxiv_2309_04428
