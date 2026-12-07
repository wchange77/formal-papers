module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Maria Gottschling, Jakob Gawlikowski,
   Michele Caprio, "Deterministic Bounds on Accuracy and Stability of Metric-Space Regression
   and Classification", arXiv:2610.22564 (v1), https://arxiv.org/abs/2610.22564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2610_22564.DistributionalBounds
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Concentration and Consistency of the Ideal Conditional-Sampling Estimator

Formalizes the finite-sample Hoeffding concentration bound and convergence in probability for the
ideal two-stage conditional-sampling `U`-statistic estimator `\widehat{\kappa}_{K, N_K}^p` of the
distributional analogue average kernel size `\mathrm{Kersize}(\mathcal{D}_\mu, p)^p`, together with
canonical sample-space inhabitation and a concrete binary classification witness jointly
instantiating the generalization-gap and concentration propositions under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_22564.vMax_nonneg`, `Papers.arxiv_2610_22564.dist_rpow_le_vMax`,
  `Papers.arxiv_2610_22564.vMax_pos_of_nontrivial`: nonnegativity, pairwise upper bound, and
  positivity on nontrivial target spaces of `v_{\max} = \sup_{y, y' \in \mathcal{Y}}
  d_{\mathcal{Y}}(y, y')^p`.
- `Papers.arxiv_2610_22564.anchorUStat`, `Papers.arxiv_2610_22564.singleReplicateKernel`,
  `Papers.arxiv_2610_22564.idealTwoStageSample_map_eq_pi`: anchor-level order-two `U`-statistic
  `U_k` and product-measure factorization across anchors under the ideal two-stage design.
- `Papers.arxiv_2610_22564.iIndepFun_anchorUStat`,
  `Papers.arxiv_2610_22564.integral_anchorUStat`: mutual independence and unbiasedness
  `\mathbb{E}[U_k] = \mathrm{Kersize}(\mathcal{D}_\mu, p)^p`.
- `Papers.arxiv_2610_22564.concentration_ideal_estimator`,
  `Papers.arxiv_2610_22564.tendstoInMeasure_ideal_estimator`: finite-sample Hoeffding
  concentration and convergence in probability as `K \to \infty` for any `N_K \ge 2`.
- `Papers.arxiv_2610_22564.exists_idealTwoStageSample_seq`,
  `Papers.arxiv_2610_22564.exists_joint_generalization_and_concentration_model`: canonical
  infinite-product sample-space inhabitation and joint binary classification witness.

## Source correspondence

- `arXiv:2610.22564v1`, `arxiv_draft.tex`:
  - Proposition `\label{thm:convavgalgnon}`: `vMax_nonneg`, `dist_rpow_le_vMax`,
    `vMax_pos_of_nontrivial`, `anchorUStat`, `idealTwoStageSample_map_eq_pi`,
    `iIndepFun_anchorUStat`, `integral_anchorUStat`, `concentration_ideal_estimator`,
    `tendstoInMeasure_ideal_estimator`, `exists_idealTwoStageSample_seq`,
    `exists_joint_generalization_and_concentration_model`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22564

open scoped ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Metric Set

/-! ### Bounded target diameter `v_{\max}` and off-diagonal pair counting -/

section TargetDiameter

/-- The bounded target `p`-diameter `v_{\max}` is nonnegative. -/
theorem vMax_nonneg (Y : Type*) [MetricSpace Y] (p : ℝ) : 0 ≤ vMax Y p := by
  rw [vMax_def]
  exact ENNReal.toReal_nonneg

/-- When `vEMax Y p < ⊤`, every pairwise `p`-th power distance is bounded by `vMax Y p`. -/
theorem dist_rpow_le_vMax {Y : Type*} [MetricSpace Y] {p : ℝ}
    (hv : vEMax Y p < ⊤) (y y' : Y) : dist y y' ^ p ≤ vMax Y p := by
  have hle : ENNReal.ofReal (dist y y' ^ p) ≤ vEMax Y p := by
    rw [vEMax_def]
    exact le_iSup (fun q : Y × Y ↦ ENNReal.ofReal (dist q.1 q.2 ^ p)) (y, y')
  have hnn : 0 ≤ dist y y' ^ p := Real.rpow_nonneg dist_nonneg p
  have hto := ENNReal.toReal_mono hv.ne hle
  rwa [ENNReal.toReal_ofReal hnn, ← vMax_def] at hto

/-- If `vEMax Y p < ⊤` and `vMax Y p = 0`, then `dist y y' ^ p = 0` for all `y, y' : Y`. -/
theorem dist_rpow_eq_zero_of_vMax_eq_zero {Y : Type*} [MetricSpace Y] {p : ℝ}
    (hv : vEMax Y p < ⊤) (hv0 : vMax Y p = 0) (y y' : Y) : dist y y' ^ p = 0 :=
  le_antisymm ((dist_rpow_le_vMax hv y y').trans_eq hv0) (Real.rpow_nonneg dist_nonneg p)

/-- On any nontrivial metric space `Y` with `vEMax Y p < ⊤`, `0 < vMax Y p`. -/
theorem vMax_pos_of_nontrivial {Y : Type*} [MetricSpace Y] [Nontrivial Y] {p : ℝ}
    (hv : vEMax Y p < ⊤) : 0 < vMax Y p := by
  obtain ⟨y, y', hyy'⟩ := exists_pair_ne Y
  exact (Real.rpow_pos_of_pos (dist_pos.mpr hyy') p).trans_le (dist_rpow_le_vMax hv y y')

/-- Distributional `p`-th power kernel size is bounded above by `vEMax Y p`. -/
theorem distKernelESizePow_le_vEMax {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    [MetricSpace Y] {M₂ : Set X} [MeasurableSpace M₂] [OpensMeasurableSpace M₂]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → M₂} (hX : Measurable X_rv)
    (Y_rv : Ω → Y) (p : ℝ) :
    distKernelESizePow P X_rv Y_rv p ≤ vEMax Y p := by
  have _ : IsProbabilityMeasure (P.map (quotientInputRV X_rv)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quotientInputRV hX).aemeasurable).mpr
      inferInstance
  rw [distKernelESizePow_def]
  calc
    ∫⁻ xbar, ∫⁻ yy : Y × Y, ENNReal.ofReal (dist yy.1 yy.2 ^ p)
        ∂((condTargetKernel P X_rv Y_rv xbar).prod (condTargetKernel P X_rv Y_rv xbar))
        ∂(P.map (quotientInputRV X_rv))
        ≤ ∫⁻ _xbar, vEMax Y p ∂(P.map (quotientInputRV X_rv)) := by
      refine lintegral_mono fun xbar ↦ ?_
      calc
        ∫⁻ yy : Y × Y, ENNReal.ofReal (dist yy.1 yy.2 ^ p)
            ∂((condTargetKernel P X_rv Y_rv xbar).prod (condTargetKernel P X_rv Y_rv xbar))
            ≤ ∫⁻ _yy : Y × Y, vEMax Y p
                ∂((condTargetKernel P X_rv Y_rv xbar).prod
                  (condTargetKernel P X_rv Y_rv xbar)) := by
          refine lintegral_mono fun yy ↦ ?_
          rw [vEMax_def]
          exact le_iSup (fun q : Y × Y ↦ ENNReal.ofReal (dist q.1 q.2 ^ p)) yy
        _ = vEMax Y p := by rw [lintegral_const, measure_univ, mul_one]
    _ = vEMax Y p := by rw [lintegral_const, measure_univ, mul_one]

private lemma two_mul_card_strictUpperPairs (N : ℕ) :
    2 * (((Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 < q.2)).card : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) := by
  set S_lt := (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 < q.2)
  set S_gt := (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.2 < q.1)
  set S_eq := (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 = q.2)
  have hcard_swap : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun q _ ↦ q.swap) ?_ ?_ ?_
    · intro q hq
      simpa [S_lt, S_gt] using hq
    · intro q₁ _ q₂ _ h
      exact Prod.swap_injective h
    · intro q hq
      exact ⟨q.swap, by simpa [S_lt, S_gt] using hq, Prod.swap_swap q⟩
  have hcard_eq : S_eq.card = N := by
    have hbij : S_eq.card = (Finset.univ : Finset (Fin N)).card := by
      refine (Finset.card_bij (fun i _ ↦ (i, i)) ?_ ?_ ?_).symm
      · intro i _
        simp [S_eq]
      · intro i₁ _ i₂ _ h
        exact (Prod.mk.inj h).1
      · intro q hq
        have heq : q.1 = q.2 := (Finset.mem_filter.mp hq).2
        exact ⟨q.1, Finset.mem_univ q.1, Prod.ext rfl heq⟩
    simpa using hbij
  have hdisj₁ : Disjoint S_lt S_gt :=
    Finset.disjoint_filter.mpr fun q _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj₂ : Disjoint (S_lt ∪ S_gt) S_eq := by
    refine Finset.disjoint_left.mpr fun q hq heq ↦ ?_
    have hq_eq : q.1 = q.2 := (Finset.mem_filter.mp heq).2
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact ((Finset.mem_filter.mp h1).2).ne hq_eq
    · exact ((Finset.mem_filter.mp h2).2).ne hq_eq.symm
  have hunion : (S_lt ∪ S_gt) ∪ S_eq = Finset.univ := by
    ext q
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hnat : 2 * S_lt.card + N = N * N := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁,
      ← hcard_swap, hcard_eq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    omega
  have hreal : (2 : ℝ) * (S_lt.card : ℝ) + (N : ℝ) = (N : ℝ) * (N : ℝ) := by
    exact_mod_cast hnat
  linarith

private lemma pairWeight_nonneg (N : ℕ) : 0 ≤ 2 / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpos
    have hden : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
    exact div_nonneg zero_le_two hden

private lemma pairWeight_mul_card_eq_one {N : ℕ} (hN : 2 ≤ N) :
    (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
      (((Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 < q.2)).card : ℝ) = 1 := by
  have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hcard := two_mul_card_strictUpperPairs N
  rw [div_mul_eq_mul_div, hcard, div_self hden_pos.ne']

end TargetDiameter

/-! ### Anchor-level order-two `U`-statistic and two-stage product factorization -/

section TwoStageFactorization

/-- Anchor-level order-two `U`-statistic
`U_k = \frac{2}{N_K(N_K - 1)} \sum_{1 \le n < n' \le N_K} d_Y(Y_{k,n}, Y_{k,n'})^p`. -/
noncomputable def anchorUStat {Ω' Y : Type*} [MetricSpace Y] {K N_K : ℕ}
    (Y_rep : Fin K → Fin N_K → Ω' → Y) (p : ℝ) (k : Fin K) (ω' : Ω') : ℝ :=
  (2 / ((N_K : ℝ) * ((N_K : ℝ) - 1))) *
    ∑ q ∈ (Finset.univ : Finset (Fin N_K × Fin N_K)).filter (fun q ↦ q.1 < q.2),
      dist (Y_rep k q.1 ω') (Y_rep k q.2 ω') ^ p

@[simp]
theorem anchorUStat_apply {Ω' Y : Type*} [MetricSpace Y] {K N_K : ℕ}
    (Y_rep : Fin K → Fin N_K → Ω' → Y) (p : ℝ) (k : Fin K) (ω' : Ω') :
    anchorUStat Y_rep p k ω' =
      (2 / ((N_K : ℝ) * ((N_K : ℝ) - 1))) *
        ∑ q ∈ (Finset.univ : Finset (Fin N_K × Fin N_K)).filter (fun q ↦ q.1 < q.2),
          dist (Y_rep k q.1 ω') (Y_rep k q.2 ω') ^ p := by
  rfl

/-- The empirical estimator `\widehat{\kappa}_{K, N_K}^p` is the sample average of the anchor
`U`-statistics `U_1, \dots, U_K`. -/
theorem idealKernelEstimatorPow_eq_avg_anchorUStat {Ω' Y : Type*} [MetricSpace Y] {K N_K : ℕ}
    (Y_rep : Fin K → Fin N_K → Ω' → Y) (p : ℝ) (ω' : Ω') :
    idealKernelEstimatorPow Y_rep p ω' = (1 / (K : ℝ)) * ∑ k : Fin K, anchorUStat Y_rep p k ω' := by
  rw [idealKernelEstimatorPow_apply]
  rfl

/-- Measurability of the anchor-level `U`-statistic `U_k`. -/
theorem measurable_anchorUStat {Ω' Y : Type*} [MeasurableSpace Ω'] [MetricSpace Y]
    [MeasurableSpace Y] {K N_K : ℕ} {Y_rep : Fin K → Fin N_K → Ω' → Y} {p : ℝ} {k : Fin K}
    (hdist_meas : Measurable fun q : Y × Y ↦ dist q.1 q.2 ^ p)
    (hY_rep : ∀ n : Fin N_K, Measurable (Y_rep k n)) :
    Measurable (anchorUStat Y_rep p k) := by
  unfold anchorUStat
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum _ fun q _ ↦ hdist_meas.comp ((hY_rep q.1).prodMk (hY_rep q.2))

/-- Pointwise nonnegativity `0 ≤ U_k`. -/
theorem anchorUStat_nonneg {Ω' Y : Type*} [MetricSpace Y] {K N_K : ℕ}
    (Y_rep : Fin K → Fin N_K → Ω' → Y) (p : ℝ) (k : Fin K) (ω' : Ω') :
    0 ≤ anchorUStat Y_rep p k ω' := by
  rw [anchorUStat_apply]
  exact mul_nonneg (pairWeight_nonneg N_K)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)

/-- Pointwise upper bound `U_k ≤ vMax Y p` when `2 ≤ N_K` and `vEMax Y p < ⊤`. -/
theorem anchorUStat_le_vMax {Ω' Y : Type*} [MetricSpace Y] {K N_K : ℕ}
    (Y_rep : Fin K → Fin N_K → Ω' → Y) {p : ℝ} (hN : 2 ≤ N_K) (hv : vEMax Y p < ⊤)
    (k : Fin K) (ω' : Ω') :
    anchorUStat Y_rep p k ω' ≤ vMax Y p := by
  rw [anchorUStat_apply]
  set S_lt := (Finset.univ : Finset (Fin N_K × Fin N_K)).filter (fun q ↦ q.1 < q.2)
  have hsum_le :
      ∑ q ∈ S_lt, dist (Y_rep k q.1 ω') (Y_rep k q.2 ω') ^ p ≤ (S_lt.card : ℝ) * vMax Y p := by
    calc
      ∑ q ∈ S_lt, dist (Y_rep k q.1 ω') (Y_rep k q.2 ω') ^ p
          ≤ ∑ _q ∈ S_lt, vMax Y p :=
        Finset.sum_le_sum fun q _ ↦ dist_rpow_le_vMax hv _ _
      _ = (S_lt.card : ℝ) * vMax Y p := by rw [Finset.sum_const, nsmul_eq_mul]
  calc
    (2 / ((N_K : ℝ) * ((N_K : ℝ) - 1))) *
        ∑ q ∈ S_lt, dist (Y_rep k q.1 ω') (Y_rep k q.2 ω') ^ p
        ≤ (2 / ((N_K : ℝ) * ((N_K : ℝ) - 1))) * ((S_lt.card : ℝ) * vMax Y p) :=
      mul_le_mul_of_nonneg_left hsum_le (pairWeight_nonneg N_K)
    _ = ((2 / ((N_K : ℝ) * ((N_K : ℝ) - 1))) * (S_lt.card : ℝ)) * vMax Y p := by ring
    _ = vMax Y p := by rw [pairWeight_mul_card_eq_one hN, one_mul]

/-- Single-anchor Markov kernel mapping `\bar{x} \in \overline{\mathcal{M}}_2` to the `N_K`-fold
product conditional law `\mu_{\bar{x}}^{\otimes N_K}`. -/
noncomputable def singleReplicateKernel {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (X_rv : Ω → M₂) (Y_rv : Ω → Y)
    (N_K : ℕ) : Kernel (QuotientInput M₂) (Fin N_K → Y) where
  toFun xbar := Measure.pi fun _ : Fin N_K ↦ condTargetKernel P X_rv Y_rv xbar
  measurable' := by
    let κ₁ : Kernel (QuotientInput M₂) (Fin N_K → Y) :=
      ((replicateKernel P X_rv Y_rv 1 N_K).comap (fun xbar (_ : Fin 1) ↦ xbar)
        (Measurable.of_eval fun _ ↦ measurable_id)).map (Function.eval (0 : Fin 1))
    convert κ₁.measurable using 1
    ext xbar : 1
    dsimp only [κ₁]
    rw [Kernel.map_apply _ (measurable_pi_apply (0 : Fin 1)), Kernel.comap_apply,
      replicateKernel_apply]
    exact ((measurePreserving_eval
      (fun _ : Fin 1 ↦ Measure.pi fun _ : Fin N_K ↦ condTargetKernel P X_rv Y_rv xbar)
      (0 : Fin 1)).map_eq).symm

@[simp]
theorem singleReplicateKernel_apply {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (X_rv : Ω → M₂) (Y_rv : Ω → Y)
    (N_K : ℕ) (xbar : QuotientInput M₂) :
    singleReplicateKernel P X_rv Y_rv N_K xbar =
      Measure.pi fun _ : Fin N_K ↦ condTargetKernel P X_rv Y_rv xbar := by
  rfl

instance instIsMarkovKernelSingleReplicateKernel {Ω X Y : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] {M₂ : Set X}
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (X_rv : Ω → M₂) (Y_rv : Ω → Y) (N_K : ℕ) :
    IsMarkovKernel (singleReplicateKernel P X_rv Y_rv N_K) where
  isProbabilityMeasure xbar := by
    rw [singleReplicateKernel_apply]
    infer_instance

/-- Under `IsIdealTwoStageSample`, the anchor-replicate pairs `(\overline{X}_k, Y_k)_{k=1}^K` are
i.i.d. across `k` with marginal law `\mu_{\overline{X}} \otimes \mu_{\bar{x}}^{\otimes N_K}`. -/
theorem idealTwoStageSample_map_eq_pi {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace X] {M₂ : Set X} [MeasurableSpace M₂] [OpensMeasurableSpace M₂]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {X_rv : Ω → M₂} {Y_rv : Ω → Y}
    {P' : Measure Ω'} {K N_K : ℕ}
    {Xbar_anc : Fin K → Ω' → QuotientInput M₂} {Y_rep : Fin K → Fin N_K → Ω' → Y}
    (hX : Measurable X_rv)
    (hSample : IsIdealTwoStageSample P X_rv Y_rv P' Xbar_anc Y_rep) :
    P'.map (fun ω' k ↦ (Xbar_anc k ω', fun n ↦ Y_rep k n ω')) =
      Measure.pi fun _ : Fin K ↦
        (P.map (quotientInputRV X_rv)) ⊗ₘ singleReplicateKernel P X_rv Y_rv N_K := by
  obtain ⟨hX_anc, hY_rep, hanc_law, hjoint_law⟩ := isIdealTwoStageSample_iff.mp hSample
  set μX := P.map (quotientInputRV X_rv)
  have _ : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quotientInputRV hX).aemeasurable).mpr
      inferInstance
  set κ₁ := singleReplicateKernel P X_rv Y_rv N_K
  let e : ((Fin K → QuotientInput M₂) × (Fin K → Fin N_K → Y)) →
      (Fin K → QuotientInput M₂ × (Fin N_K → Y)) := fun p k ↦ (p.1 k, p.2 k)
  have he_meas : Measurable e :=
    Measurable.of_eval fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
  have hpair_meas :
      Measurable fun ω' : Ω' ↦ (fun k ↦ Xbar_anc k ω', fun k n ↦ Y_rep k n ω') :=
    (Measurable.of_eval hX_anc).prodMk
      (Measurable.of_eval fun k ↦ Measurable.of_eval fun n ↦ hY_rep k n)
  have hpush :
      P'.map (fun ω' k ↦ (Xbar_anc k ω', fun n ↦ Y_rep k n ω')) =
        ((Measure.pi fun _ : Fin K ↦ μX) ⊗ₘ replicateKernel P X_rv Y_rv K N_K).map e := by
    have hcomp :
        (fun ω' k ↦ (Xbar_anc k ω', fun n ↦ Y_rep k n ω')) =
          e ∘ fun ω' ↦ (fun k ↦ Xbar_anc k ω', fun k n ↦ Y_rep k n ω') := by
      ext ω' k <;> rfl
    rw [hcomp, ← Measure.map_map he_meas hpair_meas, hjoint_law, hanc_law]
  rw [hpush]
  let C : Fin K → Set (Set (QuotientInput M₂ × (Fin N_K → Y))) := fun _ ↦
    Set.image2 (· ×ˢ ·) {s : Set (QuotientInput M₂) | MeasurableSet s}
      {t : Set (Fin N_K → Y) | MeasurableSet t}
  refine (Measure.pi_eq_generateFrom (C := C) (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod)
    (fun _ ↦
      { set := fun _ ↦ Set.univ
        set_mem := fun _ ↦
          Set.mem_image2.mpr ⟨Set.univ, by simp, Set.univ, by simp, Set.univ_prod_univ⟩
        finite := fun _ ↦ measure_lt_top _ _
        spanning := Set.iUnion_const Set.univ }) ?_).symm
  intro s hs
  choose A hA B hB hs_eq using fun k ↦ Set.mem_image2.mp (hs k)
  have hs_meas : ∀ k : Fin K, MeasurableSet (s k) := fun k ↦ by
    rw [← hs_eq k]
    exact (hA k).prod (hB k)
  rw [Measure.map_apply he_meas (MeasurableSet.univ_pi hs_meas)]
  have hpre : e ⁻¹' Set.pi Set.univ s = Set.pi Set.univ A ×ˢ Set.pi Set.univ B := by
    ext p
    simp only [e, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro hp
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · have hk := hp k; rw [← hs_eq k] at hk; exact hk.1
      · have hk := hp k; rw [← hs_eq k] at hk; exact hk.2
    · rintro ⟨hp1, hp2⟩ k
      rw [← hs_eq k]
      exact ⟨hp1 k, hp2 k⟩
  rw [hpre, Measure.compProd_apply ((MeasurableSet.univ_pi hA).prod (MeasurableSet.univ_pi hB))]
  have hker_eq : ∀ xbar : Fin K → QuotientInput M₂,
      replicateKernel P X_rv Y_rv K N_K xbar
          (Prod.mk xbar ⁻¹' (Set.pi Set.univ A ×ˢ Set.pi Set.univ B)) =
        ∏ k : Fin K, (A k).indicator (fun z ↦ κ₁ z (B k)) (xbar k) := by
    intro xbar
    by_cases hx : xbar ∈ Set.pi Set.univ A
    · have hslice :
          Prod.mk xbar ⁻¹' (Set.pi Set.univ A ×ˢ Set.pi Set.univ B) = Set.pi Set.univ B := by
        ext y; simp [hx]
      rw [hslice, replicateKernel_apply, Measure.pi_pi]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hxk : xbar k ∈ A k := hx k (Set.mem_univ k)
      rw [Set.indicator_of_mem hxk, singleReplicateKernel_apply]
    · have hslice : Prod.mk xbar ⁻¹' (Set.pi Set.univ A ×ˢ Set.pi Set.univ B) = ∅ := by
        ext y; simp [hx]
      rw [hslice, measure_empty]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨k₀, hk₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)).symm
  simp_rw [hker_eq]
  rw [TauCeti.lintegral_fintype_prod_eq_prod _
    (fun k ↦ (κ₁.measurable_coe (hB k)).indicator (hA k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← hs_eq k, Measure.compProd_apply ((hA k).prod (hB k))]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ A k
  · have : Prod.mk z ⁻¹' (A k ×ˢ B k) = B k := by ext y; simp [hz]
    simp [hz, this]
  · have : Prod.mk z ⁻¹' (A k ×ˢ B k) = ∅ := by ext y; simp [hz]
    simp [hz, this]

private lemma idealTwoStageSample_single_map {Ω Ω' X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [PseudoMetricSpace X] {M₂ : Set X} [MeasurableSpace M₂]
    [OpensMeasurableSpace M₂] [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {X_rv : Ω → M₂} {Y_rv : Ω → Y}
    {P' : Measure Ω'} {K N_K : ℕ}
    {Xbar_anc : Fin K → Ω' → QuotientInput M₂} {Y_rep : Fin K → Fin N_K → Ω' → Y}
    (hX : Measurable X_rv)
    (hSample : IsIdealTwoStageSample P X_rv Y_rv P' Xbar_anc Y_rep) (k : Fin K) :
    P'.map (fun ω' ↦ (Xbar_anc k ω', fun n ↦ Y_rep k n ω')) =
      (P.map (quotientInputRV X_rv)) ⊗ₘ singleReplicateKernel P X_rv Y_rv N_K := by
  obtain ⟨hX_anc, hY_rep, _, _⟩ := isIdealTwoStageSample_iff.mp hSample
  have _ : IsProbabilityMeasure (P.map (quotientInputRV X_rv)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quotientInputRV hX).aemeasurable).mpr
      inferInstance
  have hmeas_all :
      Measurable fun ω' : Ω' ↦ fun j : Fin K ↦ (Xbar_anc j ω', fun n ↦ Y_rep j n ω') :=
    Measurable.of_eval fun j ↦
      (hX_anc j).prodMk (Measurable.of_eval fun n ↦ hY_rep j n)
  have hcomp :
      (fun ω' : Ω' ↦ (Xbar_anc k ω', fun n ↦ Y_rep k n ω')) =
        Function.eval k ∘ fun ω' j ↦ (Xbar_anc j ω', fun n ↦ Y_rep j n ω') := by
    ext ω' <;> rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply k) hmeas_all,
    idealTwoStageSample_map_eq_pi hX hSample]
  exact (measurePreserving_eval
    (fun _ : Fin K ↦ (P.map (quotientInputRV X_rv)) ⊗ₘ singleReplicateKernel P X_rv Y_rv N_K)
    k).map_eq

private noncomputable def pairTupleUStat {α Y : Type*} [MetricSpace Y] {N_K : ℕ}
    (p : ℝ) (z : α × (Fin N_K → Y)) : ℝ :=
  (2 / ((N_K : ℝ) * ((N_K : ℝ) - 1))) *
    ∑ q ∈ (Finset.univ : Finset (Fin N_K × Fin N_K)).filter (fun q ↦ q.1 < q.2),
      dist (z.2 q.1) (z.2 q.2) ^ p

private lemma measurable_pairTupleUStat (α Y : Type*) [MeasurableSpace α] [MetricSpace Y]
    [MeasurableSpace Y] (N_K : ℕ) {p : ℝ}
    (hdist_meas : Measurable fun q : Y × Y ↦ dist q.1 q.2 ^ p) :
    Measurable (pairTupleUStat (α := α) (Y := Y) (N_K := N_K) p) := by
  unfold pairTupleUStat
  refine (Finset.measurable_sum _ fun q _ ↦ ?_).const_mul _
  have hproj : Measurable fun z : α × (Fin N_K → Y) ↦ (z.2 q.1, z.2 q.2) :=
    ((measurable_pi_apply q.1).comp measurable_snd).prodMk
      ((measurable_pi_apply q.2).comp measurable_snd)
  exact hdist_meas.comp hproj

private lemma anchorUStat_eq_pairTupleUStat {Ω' α Y : Type*} [MetricSpace Y] {K N_K : ℕ}
    (Xbar_anc : Fin K → Ω' → α) (Y_rep : Fin K → Fin N_K → Ω' → Y)
    (p : ℝ) (k : Fin K) (ω' : Ω') :
    anchorUStat Y_rep p k ω' = pairTupleUStat p (Xbar_anc k ω', fun n ↦ Y_rep k n ω') := by
  rw [anchorUStat_apply, pairTupleUStat]

/-- Mutual independence of the anchor `U`-statistics `(U_1, \dots, U_K)` under `P'`. -/
theorem iIndepFun_anchorUStat {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace X] {M₂ : Set X} [MeasurableSpace M₂] [OpensMeasurableSpace M₂]
    [MetricSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {X_rv : Ω → M₂} {Y_rv : Ω → Y}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {K N_K : ℕ}
    {Xbar_anc : Fin K → Ω' → QuotientInput M₂} {Y_rep : Fin K → Fin N_K → Ω' → Y} {p : ℝ}
    (hdist_meas : Measurable fun q : Y × Y ↦ dist q.1 q.2 ^ p)
    (hX : Measurable X_rv)
    (hSample : IsIdealTwoStageSample P X_rv Y_rv P' Xbar_anc Y_rep) :
    iIndepFun (fun k ω' ↦ anchorUStat Y_rep p k ω') P' := by
  obtain ⟨hX_anc, hY_rep, _, _⟩ := isIdealTwoStageSample_iff.mp hSample
  have _ : IsProbabilityMeasure (P.map (quotientInputRV X_rv)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quotientInputRV hX).aemeasurable).mpr
      inferInstance
  let μ_single : Measure (QuotientInput M₂ × (Fin N_K → Y)) :=
    (P.map (quotientInputRV X_rv)) ⊗ₘ singleReplicateKernel P X_rv Y_rv N_K
  have hg_meas : Measurable (pairTupleUStat (α := QuotientInput M₂) (Y := Y) (N_K := N_K) p) :=
    measurable_pairTupleUStat (QuotientInput M₂) Y N_K hdist_meas
  have _ : IsProbabilityMeasure
      (μ_single.map (pairTupleUStat (α := QuotientInput M₂) (Y := Y) (N_K := N_K) p)) :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
  have hU_meas : ∀ k : Fin K, Measurable (anchorUStat Y_rep p k) := fun k ↦
    measurable_anchorUStat hdist_meas (hY_rep k)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hU_meas k).aemeasurable)]
  have hmeas_all :
      Measurable fun ω' : Ω' ↦ fun k : Fin K ↦ (Xbar_anc k ω', fun n ↦ Y_rep k n ω') :=
    Measurable.of_eval fun k ↦
      (hX_anc k).prodMk (Measurable.of_eval fun n ↦ hY_rep k n)
  have hmap_fn_meas :
      Measurable fun z : Fin K → QuotientInput M₂ × (Fin N_K → Y) ↦
        fun k ↦ pairTupleUStat p (z k) :=
    Measurable.of_eval fun k ↦ hg_meas.comp (measurable_pi_apply k)
  have hcomp_all :
      (fun ω' : Ω' ↦ fun k : Fin K ↦ anchorUStat Y_rep p k ω') =
        (fun z : Fin K → QuotientInput M₂ × (Fin N_K → Y) ↦ fun k ↦ pairTupleUStat p (z k)) ∘
          fun ω' k ↦ (Xbar_anc k ω', fun n ↦ Y_rep k n ω') := by
    ext ω' k
    exact anchorUStat_eq_pairTupleUStat Xbar_anc Y_rep p k ω'
  rw [hcomp_all, ← Measure.map_map hmap_fn_meas hmeas_all,
    idealTwoStageSample_map_eq_pi hX hSample,
    Measure.pi_map_pi (μ := fun _ : Fin K ↦ μ_single)
      (f := fun _ ↦ pairTupleUStat (α := QuotientInput M₂) (Y := Y) (N_K := N_K) p)
      (fun _ ↦ hg_meas.aemeasurable)]
  congr with k
  have hmeas_k : Measurable fun ω' : Ω' ↦ (Xbar_anc k ω', fun n ↦ Y_rep k n ω') :=
    (hX_anc k).prodMk (Measurable.of_eval fun n ↦ hY_rep k n)
  have hcomp_k :
      anchorUStat Y_rep p k =
        pairTupleUStat p ∘ fun ω' ↦ (Xbar_anc k ω', fun n ↦ Y_rep k n ω') := by
    ext ω'
    exact anchorUStat_eq_pairTupleUStat Xbar_anc Y_rep p k ω'
  rw [hcomp_k, ← Measure.map_map hg_meas hmeas_k, idealTwoStageSample_single_map hX hSample k]

/-- Extended-real unbiasedness `\mathbb{E}[U_k] = \mathrm{Kersize}(\mathcal{D}_\mu, p)^p` of each
anchor order-two `U`-statistic when `2 ≤ N_K`. -/
theorem lintegral_anchorUStat {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace X] {M₂ : Set X} [MeasurableSpace M₂] [OpensMeasurableSpace M₂]
    [MetricSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {X_rv : Ω → M₂} {Y_rv : Ω → Y}
    {P' : Measure Ω'} {K N_K : ℕ}
    {Xbar_anc : Fin K → Ω' → QuotientInput M₂} {Y_rep : Fin K → Fin N_K → Ω' → Y} {p : ℝ}
    (hN : 2 ≤ N_K) (hdist_meas : Measurable fun q : Y × Y ↦ dist q.1 q.2 ^ p)
    (hX : Measurable X_rv)
    (hSample : IsIdealTwoStageSample P X_rv Y_rv P' Xbar_anc Y_rep) (k : Fin K) :
    ∫⁻ ω', ENNReal.ofReal (anchorUStat Y_rep p k ω') ∂P' = distKernelESizePow P X_rv Y_rv p := by
  obtain ⟨hX_anc, hY_rep, _, _⟩ := isIdealTwoStageSample_iff.mp hSample
  have _ : IsProbabilityMeasure (P.map (quotientInputRV X_rv)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quotientInputRV hX).aemeasurable).mpr
      inferInstance
  have hg_meas :
      Measurable fun z : QuotientInput M₂ × (Fin N_K → Y) ↦
        ENNReal.ofReal (pairTupleUStat p z) :=
    (measurable_pairTupleUStat (QuotientInput M₂) Y N_K hdist_meas).ennreal_ofReal
  have hmeas_k : Measurable fun ω' : Ω' ↦ (Xbar_anc k ω', fun n ↦ Y_rep k n ω') :=
    (hX_anc k).prodMk (Measurable.of_eval fun n ↦ hY_rep k n)
  have hpt : ∀ ω' : Ω',
      ENNReal.ofReal (anchorUStat Y_rep p k ω') =
        ENNReal.ofReal (pairTupleUStat p (Xbar_anc k ω', fun n ↦ Y_rep k n ω')) := fun ω' ↦
    congrArg ENNReal.ofReal (anchorUStat_eq_pairTupleUStat Xbar_anc Y_rep p k ω')
  simp_rw [hpt]
  rw [← lintegral_map hg_meas hmeas_k, idealTwoStageSample_single_map hX hSample k,
    Measure.lintegral_compProd hg_meas, distKernelESizePow_def]
  refine lintegral_congr fun xbar ↦ ?_
  rw [singleReplicateKernel_apply]
  set S_lt := (Finset.univ : Finset (Fin N_K × Fin N_K)).filter (fun q ↦ q.1 < q.2)
  set c : ℝ := 2 / ((N_K : ℝ) * ((N_K : ℝ) - 1))
  have hfiber_pt : ∀ yvec : Fin N_K → Y,
      ENNReal.ofReal (pairTupleUStat p (xbar, yvec)) =
        ENNReal.ofReal c * ∑ q ∈ S_lt, ENNReal.ofReal (dist (yvec q.1) (yvec q.2) ^ p) :=
    fun yvec ↦ by
      rw [pairTupleUStat, ENNReal.ofReal_mul (pairWeight_nonneg N_K),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p]
  simp_rw [hfiber_pt]
  have hsum_meas : ∀ q ∈ S_lt,
      Measurable fun yvec : Fin N_K → Y ↦ ENNReal.ofReal (dist (yvec q.1) (yvec q.2) ^ p) := by
    intro q _
    have hproj : Measurable fun yvec : Fin N_K → Y ↦ (yvec q.1, yvec q.2) :=
      (measurable_pi_apply q.1).prodMk (measurable_pi_apply q.2)
    exact (hdist_meas.comp hproj).ennreal_ofReal
  rw [lintegral_const_mul _ (Finset.measurable_sum _ hsum_meas), lintegral_finsetSum _ hsum_meas]
  have hpair_int : ∀ q ∈ S_lt,
      ∫⁻ yvec : Fin N_K → Y, ENNReal.ofReal (dist (yvec q.1) (yvec q.2) ^ p)
          ∂(Measure.pi fun _ : Fin N_K ↦ condTargetKernel P X_rv Y_rv xbar) =
        ∫⁻ yy : Y × Y, ENNReal.ofReal (dist yy.1 yy.2 ^ p)
          ∂((condTargetKernel P X_rv Y_rv xbar).prod (condTargetKernel P X_rv Y_rv xbar)) := by
    intro q hq
    have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2.ne
    rw [← Measure.infinitePi_eq_pi,
      ← Measure.infinitePi_map_eval_prod
        (P := fun _ : Fin N_K ↦ condTargetKernel P X_rv Y_rv xbar) hne,
      lintegral_map hdist_meas.ennreal_ofReal
        ((measurable_pi_apply q.1).prodMk (measurable_pi_apply q.2))]
  rw [Finset.sum_congr rfl hpair_int, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hcard_one : ENNReal.ofReal c * (S_lt.card : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (pairWeight_nonneg N_K),
      pairWeight_mul_card_eq_one hN, ENNReal.ofReal_one]
  rw [hcard_one, one_mul]

/-- Bochner-integral unbiasedness `\mathbb{E}[U_k] = \mathrm{Kersize}(\mathcal{D}_\mu, p)^p` when
`2 ≤ N_K` and `1 ≤ p`. -/
theorem integral_anchorUStat {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace X] {M₂ : Set X} [MeasurableSpace M₂] [OpensMeasurableSpace M₂]
    [MetricSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {X_rv : Ω → M₂} {Y_rv : Ω → Y}
    {P' : Measure Ω'} {K N_K : ℕ}
    {Xbar_anc : Fin K → Ω' → QuotientInput M₂} {Y_rep : Fin K → Fin N_K → Ω' → Y} {p : ℝ}
    (hN : 2 ≤ N_K) (hp : 1 ≤ p) (hdist_meas : Measurable fun q : Y × Y ↦ dist q.1 q.2 ^ p)
    (hX : Measurable X_rv)
    (hSample : IsIdealTwoStageSample P X_rv Y_rv P' Xbar_anc Y_rep) (k : Fin K) :
    ∫ ω', anchorUStat Y_rep p k ω' ∂P' = distKernelSize P X_rv Y_rv p ^ p := by
  obtain ⟨_, hY_rep, _, _⟩ := isIdealTwoStageSample_iff.mp hSample
  have hU_meas : Measurable (anchorUStat Y_rep p k) := measurable_anchorUStat hdist_meas (hY_rep k)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (anchorUStat_nonneg Y_rep p k)) hU_meas.aestronglyMeasurable,
    lintegral_anchorUStat hN hdist_meas hX hSample k, distKernelSize_def,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel (by linarith : p ≠ 0),
    Real.rpow_one]

end TwoStageFactorization

/-! ### Finite-sample Hoeffding concentration and consistency in probability -/

section HoeffdingConcentration

private lemma iIndepFun_postcomp {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {K : ℕ} {Z : Fin K → Ω' → ℝ} (hZ_meas : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P') (φ : Fin K → ℝ → ℝ) (hφ : ∀ k, Measurable (φ k)) :
    iIndepFun (fun k ω' ↦ φ k (Z k ω')) P' := by
  have hcomp_meas : ∀ k : Fin K, Measurable fun ω' ↦ φ k (Z k ω') := fun k ↦
    (hφ k).comp (hZ_meas k)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hcomp_meas k).aemeasurable)]
  have hmapZ := (iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hZ_meas k).aemeasurable)).mp hindep
  have _ : ∀ k : Fin K, IsProbabilityMeasure ((P'.map (Z k)).map (φ k)) := fun k ↦ by
    have _ : IsProbabilityMeasure (P'.map (Z k)) :=
      (Measure.isProbabilityMeasure_map_iff (hZ_meas k).aemeasurable).mpr inferInstance
    exact (Measure.isProbabilityMeasure_map_iff (hφ k).aemeasurable).mpr inferInstance
  have hm1 : Measurable fun z : Fin K → ℝ ↦ fun k ↦ φ k (z k) :=
    Measurable.of_eval fun k ↦ (hφ k).comp (measurable_pi_apply k)
  have hm2 : Measurable fun ω' : Ω' ↦ fun k : Fin K ↦ Z k ω' :=
    Measurable.of_eval hZ_meas
  have hcomp_all :
      (fun ω' : Ω' ↦ fun k : Fin K ↦ φ k (Z k ω')) =
        (fun z : Fin K → ℝ ↦ fun k ↦ φ k (z k)) ∘ fun ω' k ↦ Z k ω' := by
    ext ω' k
    rfl
  rw [hcomp_all, ← Measure.map_map hm1 hm2, hmapZ,
    Measure.pi_map_pi (μ := fun k : Fin K ↦ P'.map (Z k)) (f := φ)
      (fun k ↦ (hφ k).aemeasurable)]
  congr 1
  ext k : 1
  rw [Measure.map_map (hφ k) (hZ_meas k)]
  rfl

private lemma hoeffding_upper_tail_Icc {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {K : ℕ} (hK : 1 ≤ K) {V δ : ℝ} (hV : 0 < V) (hδ : 0 ≤ δ)
    {Z : Fin K → Ω' → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P')
    (hbdd : ∀ k ω', Z k ω' ∈ Set.Icc 0 V) :
    P'.real {ω' | (K : ℝ) * δ ≤ ∑ k : Fin K, (Z k ω' - ∫ ω'', Z k ω'' ∂P')} ≤
      Real.exp (-(2 * (K : ℝ) * δ ^ 2) / V ^ 2) := by
  have hW_indep : iIndepFun (fun k ω' ↦ Z k ω' - ∫ ω'', Z k ω'' ∂P') P' :=
    iIndepFun_postcomp hZ_meas hindep (fun k r ↦ r - ∫ ω'', Z k ω'' ∂P')
      (fun _ ↦ measurable_id.sub measurable_const)
  have hsubG : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasSubgaussianMGF (fun ω' ↦ Z k ω' - ∫ ω'', Z k ω'' ∂P') ((‖V - 0‖₊ / 2) ^ 2) P' :=
    fun k _ ↦
      hasSubgaussianMGF_of_mem_Icc (hZ_meas k).aemeasurable (Filter.Eventually.of_forall (hbdd k))
  have hK_pos : 0 < (K : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hK))
  have hbound :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hW_indep hsubG
      (ε := (K : ℝ) * δ) (mul_nonneg hK_pos.le hδ)
  refine hbound.trans_eq ?_
  congr 1
  have hnorm : ‖V - 0‖ = V := by
    rw [sub_zero, Real.norm_of_nonneg hV.le]
  push_cast
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hnorm]
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hV_ne : V ≠ 0 := hV.ne'
  field_simp

/-- **Finite-sample Hoeffding concentration**: under the standard Borel quotient and law
assumptions, if `1 ≤ K`, `2 ≤ N_K`, `1 ≤ p`, `vEMax Y p < ⊤`, and `(Xbar_anc, Y_rep)` is an
ideal two-stage conditional sample, then for every `0 < δ`,
`P'.real {ω' | δ ≤ |idealKernelEstimatorPow Y_rep p ω' - distKernelSize P X_rv Y_rv p ^ p|} ≤
2 * Real.exp (-(2 * K * δ ^ 2) / vMax Y p ^ 2)`. -/
theorem concentration_ideal_estimator {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace X] {M₂ : Set X} [MeasurableSpace M₂] [OpensMeasurableSpace M₂]
    [MetricSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {X_rv : Ω → M₂} {Y_rv : Ω → Y}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {K N_K : ℕ}
    {Xbar_anc : Fin K → Ω' → QuotientInput M₂} {Y_rep : Fin K → Fin N_K → Ω' → Y}
    {p δ : ℝ} (hK : 1 ≤ K) (hN : 2 ≤ N_K) (hp : 1 ≤ p)
    (hdist_meas : Measurable fun q : Y × Y ↦ dist q.1 q.2 ^ p)
    (hX : Measurable X_rv) (hv : vEMax Y p < ⊤)
    (hSample : IsIdealTwoStageSample P X_rv Y_rv P' Xbar_anc Y_rep) (hδ : 0 < δ) :
    P'.real {ω' | δ ≤ |idealKernelEstimatorPow Y_rep p ω' - distKernelSize P X_rv Y_rv p ^ p|} ≤
      2 * Real.exp (-(2 * (K : ℝ) * δ ^ 2) / vMax Y p ^ 2) := by
  rcases eq_or_lt_of_le (vMax_nonneg Y p) with hv0 | hV_pos
  · have hzero : ∀ y y' : Y, dist y y' ^ p = 0 := dist_rpow_eq_zero_of_vMax_eq_zero hv hv0.symm
    have hest_zero : ∀ ω' : Ω', idealKernelEstimatorPow Y_rep p ω' = 0 := fun ω' ↦ by
      rw [idealKernelEstimatorPow_apply]
      simp [hzero]
    have hker_zero : distKernelSize P X_rv Y_rv p ^ p = 0 := by
      have hp_ne : p ≠ 0 := by linarith
      have hepow : distKernelESizePow P X_rv Y_rv p = 0 := by
        rw [distKernelESizePow_def]
        simp [hzero]
      rw [distKernelSize_def, hepow, ENNReal.toReal_zero, Real.zero_rpow (one_div_ne_zero hp_ne),
        Real.zero_rpow hp_ne]
    have hempty :
        {ω' : Ω' | δ ≤ |idealKernelEstimatorPow Y_rep p ω' - distKernelSize P X_rv Y_rv p ^ p|} =
          ∅ := by
      ext ω'
      simp [hest_zero ω', hker_zero, not_le_of_gt hδ]
    rw [hempty, measureReal_empty]
    positivity
  · obtain ⟨_, hY_rep, _, _⟩ := isIdealTwoStageSample_iff.mp hSample
    set V := vMax Y p
    set μ := distKernelSize P X_rv Y_rv p ^ p
    have hK_pos : 0 < (K : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hK))
    have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
    have hU_meas : ∀ k : Fin K, Measurable (anchorUStat Y_rep p k) := fun k ↦
      measurable_anchorUStat hdist_meas (hY_rep k)
    have hU_indep : iIndepFun (fun k ω' ↦ anchorUStat Y_rep p k ω') P' :=
      iIndepFun_anchorUStat hdist_meas hX hSample
    have hU_bdd : ∀ k ω', anchorUStat Y_rep p k ω' ∈ Set.Icc 0 V := fun k ω' ↦
      ⟨anchorUStat_nonneg Y_rep p k ω', anchorUStat_le_vMax Y_rep hN hv k ω'⟩
    have hU_int_eq : ∀ k : Fin K, ∫ ω', anchorUStat Y_rep p k ω' ∂P' = μ :=
      integral_anchorUStat hN hp hdist_meas hX hSample
    have hset_union :
        {ω' : Ω' | δ ≤ |idealKernelEstimatorPow Y_rep p ω' - μ|} =
          {ω' : Ω' | δ ≤ idealKernelEstimatorPow Y_rep p ω' - μ} ∪
            {ω' : Ω' | δ ≤ μ - idealKernelEstimatorPow Y_rep p ω'} := by
      ext ω'
      simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs, neg_sub]
    have hupper_set :
        {ω' : Ω' | δ ≤ idealKernelEstimatorPow Y_rep p ω' - μ} =
          {ω' : Ω' |
            (K : ℝ) * δ ≤
              ∑ k : Fin K, (anchorUStat Y_rep p k ω' - ∫ ω'', anchorUStat Y_rep p k ω'' ∂P')} := by
      ext ω'
      simp only [Set.mem_ofPred_eq, hU_int_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        idealKernelEstimatorPow_eq_avg_anchorUStat]
      constructor
      · intro h
        have hm := mul_le_mul_of_nonneg_left h hK_pos.le
        calc
          (K : ℝ) * δ ≤ (K : ℝ) * ((1 / (K : ℝ)) * ∑ k : Fin K, anchorUStat Y_rep p k ω' - μ) := hm
          _ = (∑ k : Fin K, anchorUStat Y_rep p k ω') - (K : ℝ) * μ := by field_simp
      · intro h
        have hdiv := (le_div_iff₀' hK_pos).mpr h
        calc
          δ ≤ ((∑ k : Fin K, anchorUStat Y_rep p k ω') - (K : ℝ) * μ) / (K : ℝ) := hdiv
          _ = (1 / (K : ℝ)) * (∑ k : Fin K, anchorUStat Y_rep p k ω') - μ := by field_simp
    have hupper :
        P'.real {ω' : Ω' | δ ≤ idealKernelEstimatorPow Y_rep p ω' - μ} ≤
          Real.exp (-(2 * (K : ℝ) * δ ^ 2) / V ^ 2) := by
      rw [hupper_set]
      exact hoeffding_upper_tail_Icc hK hV_pos hδ.le hU_meas hU_indep hU_bdd
    let Z₂ : Fin K → Ω' → ℝ := fun k ω' ↦ V - anchorUStat Y_rep p k ω'
    have hZ₂_meas : ∀ k : Fin K, Measurable (Z₂ k) := fun k ↦ measurable_const.sub (hU_meas k)
    have hZ₂_indep : iIndepFun Z₂ P' :=
      iIndepFun_postcomp hU_meas hU_indep (fun _ r ↦ V - r)
        (fun _ ↦ measurable_const.sub measurable_id)
    have hZ₂_bdd : ∀ k ω', Z₂ k ω' ∈ Set.Icc 0 V := fun k ω' ↦ by
      have ⟨h0, h1⟩ := hU_bdd k ω'
      exact ⟨sub_nonneg.mpr h1, sub_le_self V h0⟩
    have hZ₂_int_eq : ∀ k : Fin K, ∫ ω', Z₂ k ω' ∂P' = V - μ := fun k ↦ by
      have hU_integrable : Integrable (anchorUStat Y_rep p k) P' :=
        Integrable.of_mem_Icc 0 V (hU_meas k).aemeasurable (Filter.Eventually.of_forall (hU_bdd k))
      dsimp only [Z₂]
      rw [integral_sub (integrable_const V) hU_integrable, integral_const, probReal_univ, one_smul,
        hU_int_eq k]
    have hlower_set :
        {ω' : Ω' | δ ≤ μ - idealKernelEstimatorPow Y_rep p ω'} =
          {ω' : Ω' | (K : ℝ) * δ ≤ ∑ k : Fin K, (Z₂ k ω' - ∫ ω'', Z₂ k ω'' ∂P')} := by
      ext ω'
      have hterm : ∀ k : Fin K, Z₂ k ω' - ∫ ω'', Z₂ k ω'' ∂P' = μ - anchorUStat Y_rep p k ω' :=
        fun k ↦ by
          rw [hZ₂_int_eq k]
          dsimp only [Z₂]
          ring
      simp only [Set.mem_ofPred_eq]
      simp_rw [hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, idealKernelEstimatorPow_eq_avg_anchorUStat]
      constructor
      · intro h
        have hm := mul_le_mul_of_nonneg_left h hK_pos.le
        calc
          (K : ℝ) * δ ≤ (K : ℝ) * (μ - (1 / (K : ℝ)) * ∑ k : Fin K, anchorUStat Y_rep p k ω') := hm
          _ = (K : ℝ) * μ - ∑ k : Fin K, anchorUStat Y_rep p k ω' := by field_simp
      · intro h
        have hdiv := (le_div_iff₀' hK_pos).mpr h
        calc
          δ ≤ ((K : ℝ) * μ - ∑ k : Fin K, anchorUStat Y_rep p k ω') / (K : ℝ) := hdiv
          _ = μ - (1 / (K : ℝ)) * ∑ k : Fin K, anchorUStat Y_rep p k ω' := by field_simp
    have hlower :
        P'.real {ω' : Ω' | δ ≤ μ - idealKernelEstimatorPow Y_rep p ω'} ≤
          Real.exp (-(2 * (K : ℝ) * δ ^ 2) / V ^ 2) := by
      rw [hlower_set]
      exact hoeffding_upper_tail_Icc hK hV_pos hδ.le hZ₂_meas hZ₂_indep hZ₂_bdd
    rw [hset_union]
    calc
      P'.real
          ({ω' : Ω' | δ ≤ idealKernelEstimatorPow Y_rep p ω' - μ} ∪
            {ω' : Ω' | δ ≤ μ - idealKernelEstimatorPow Y_rep p ω'})
          ≤ P'.real {ω' : Ω' | δ ≤ idealKernelEstimatorPow Y_rep p ω' - μ} +
              P'.real {ω' : Ω' | δ ≤ μ - idealKernelEstimatorPow Y_rep p ω'} :=
        measureReal_union_le _ _
      _ ≤ Real.exp (-(2 * (K : ℝ) * δ ^ 2) / V ^ 2) +
            Real.exp (-(2 * (K : ℝ) * δ ^ 2) / V ^ 2) :=
        add_le_add hupper hlower
      _ = 2 * Real.exp (-(2 * (K : ℝ) * δ ^ 2) / V ^ 2) := (two_mul _).symm

/-- **Convergence in probability as `K → ∞`**: for any replicate-count sequence `N_seq : ℕ → ℕ`
satisfying `2 ≤ N_seq K` for all `1 ≤ K` and any family of ideal two-stage samples
`(Xbar_seq K, Y_seq K)`, the empirical estimator `\widehat{\kappa}_{K, N_K}^p` converges in
`P'`-probability (`TendstoInMeasure`) to `\mathrm{Kersize}(\mathcal{D}_\mu, p)^p` as `K → ∞`. -/
theorem tendstoInMeasure_ideal_estimator {Ω Ω' X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [PseudoMetricSpace X] {M₂ : Set X} [MeasurableSpace M₂]
    [OpensMeasurableSpace M₂] [MetricSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {X_rv : Ω → M₂} {Y_rv : Ω → Y}
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N_seq : ℕ → ℕ} {Xbar_seq : ∀ K : ℕ, Fin K → Ω' → QuotientInput M₂}
    {Y_seq : ∀ K : ℕ, Fin K → Fin (N_seq K) → Ω' → Y} {p : ℝ}
    (hN_seq : ∀ K, 1 ≤ K → 2 ≤ N_seq K) (hp : 1 ≤ p)
    (hdist_meas : Measurable fun q : Y × Y ↦ dist q.1 q.2 ^ p)
    (hX : Measurable X_rv) (hv : vEMax Y p < ⊤)
    (hSample : ∀ K, 1 ≤ K → IsIdealTwoStageSample P X_rv Y_rv P' (Xbar_seq K) (Y_seq K)) :
    TendstoInMeasure P' (fun K ω' ↦ idealKernelEstimatorPow (Y_seq K) p ω') Filter.atTop
      (fun _ ↦ distKernelSize P X_rv Y_rv p ^ p) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simp_rw [Real.norm_eq_abs]
  rcases eq_or_lt_of_le (vMax_nonneg Y p) with hv0 | hV_pos
  · have hzero : ∀ y y' : Y, dist y y' ^ p = 0 := dist_rpow_eq_zero_of_vMax_eq_zero hv hv0.symm
    have hker_zero : distKernelSize P X_rv Y_rv p ^ p = 0 := by
      have hp_ne : p ≠ 0 := by linarith
      have hepow : distKernelESizePow P X_rv Y_rv p = 0 := by
        rw [distKernelESizePow_def]
        simp [hzero]
      rw [distKernelSize_def, hepow, ENNReal.toReal_zero, Real.zero_rpow (one_div_ne_zero hp_ne),
        Real.zero_rpow hp_ne]
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun K ↦ ?_)
    have hest_zero : ∀ ω' : Ω', idealKernelEstimatorPow (Y_seq K) p ω' = 0 := fun ω' ↦ by
      rw [idealKernelEstimatorPow_apply]
      simp [hzero]
    have hempty :
        {ω' : Ω' |
            ε ≤ |idealKernelEstimatorPow (Y_seq K) p ω' - distKernelSize P X_rv Y_rv p ^ p|} =
          ∅ := by
      ext ω'
      simp [hest_zero ω', hker_zero, not_le_of_gt hε]
    dsimp only
    rw [hempty, measureReal_empty]
  · set c := 2 * ε ^ 2 / vMax Y p ^ 2
    have hc_pos : 0 < c := by positivity
    have hexp_tendsto :
        Filter.Tendsto (fun K : ℕ ↦ 2 * Real.exp (-(2 * (K : ℝ) * ε ^ 2) / vMax Y p ^ 2))
          Filter.atTop (nhds 0) := by
      have hlin :
          Filter.Tendsto (fun K : ℕ ↦ -(c * (K : ℝ))) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop)
      have hexp0 :
          Filter.Tendsto (fun K : ℕ ↦ 2 * Real.exp (-(c * (K : ℝ)))) Filter.atTop (nhds 0) := by
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul 2
      refine hexp0.congr fun K ↦ ?_
      congr 2
      dsimp only [c]
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tendsto
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.eventually_atTop.mpr ⟨1, fun K hK ↦
        concentration_ideal_estimator hK (hN_seq K hK) hp hdist_meas hX hv (hSample K hK) hε⟩)

end HoeffdingConcentration

/-! ### Canonical sample-space inhabitation and joint binary classification witness -/

section NonVacuity

universe uX uY

/-- For any data-generating law `(Ω, P, X_rv, Y_rv)` and any replicate-count sequence `N_seq`,
there exists a canonical probability space `(Ω', P')` carrying random arrays `(Xbar_seq K, Y_seq K)`
that simultaneously satisfy `IsIdealTwoStageSample` for every `K : ℕ`. -/
theorem exists_idealTwoStageSample_seq {Ω : Type*} {X : Type uX} {Y : Type uY}
    [MeasurableSpace Ω] [PseudoMetricSpace X] {M₂ : Set X} [MeasurableSpace M₂]
    [OpensMeasurableSpace M₂] [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → M₂} (hX : Measurable X_rv)
    (Y_rv : Ω → Y) (N_seq : ℕ → ℕ) :
    ∃ (Ω' : Type (max uX uY)) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (_ : IsProbabilityMeasure P')
      (Xbar_seq : ∀ K : ℕ, Fin K → Ω' → QuotientInput M₂)
      (Y_seq : ∀ K : ℕ, Fin K → Fin (N_seq K) → Ω' → Y),
      ∀ K : ℕ, IsIdealTwoStageSample P X_rv Y_rv P' (Xbar_seq K) (Y_seq K) := by
  have _ : IsProbabilityMeasure (P.map (quotientInputRV X_rv)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quotientInputRV hX).aemeasurable).mpr
      inferInstance
  let StageSpace : ℕ → Type (max uX uY) := fun K ↦
    (Fin K → QuotientInput M₂) × (Fin K → Fin (N_seq K) → Y)
  let stageMeasure : ∀ K : ℕ, Measure (StageSpace K) := fun K ↦
    (Measure.pi fun _ : Fin K ↦ P.map (quotientInputRV X_rv)) ⊗ₘ
      replicateKernel P X_rv Y_rv K (N_seq K)
  refine ⟨∀ K : ℕ, StageSpace K, inferInstance, Measure.infinitePi stageMeasure, inferInstance,
    fun K k ω' ↦ (ω' K).1 k, fun K k n ω' ↦ (ω' K).2 k n, fun K ↦ ?_⟩
  rw [isIdealTwoStageSample_iff]
  have heval :
      (Measure.infinitePi stageMeasure).map (fun ω' : ∀ J : ℕ, StageSpace J ↦ ω' K) =
        stageMeasure K :=
    Measure.infinitePi_map_eval stageMeasure K
  have hfst :
      (Measure.infinitePi stageMeasure).map
          (fun (ω' : ∀ J : ℕ, StageSpace J) (k : Fin K) ↦ (ω' K).1 k) =
        Measure.pi fun _ : Fin K ↦ P.map (quotientInputRV X_rv) := by
    have hcomp :
        (fun (ω' : ∀ J : ℕ, StageSpace J) (k : Fin K) ↦ (ω' K).1 k) =
          Prod.fst ∘ fun ω' : ∀ J : ℕ, StageSpace J ↦ ω' K := by
      ext ω' k
      rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply K), heval]
    exact Measure.fst_compProd (Measure.pi fun _ : Fin K ↦ P.map (quotientInputRV X_rv))
      (replicateKernel P X_rv Y_rv K (N_seq K))
  refine ⟨fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp (measurable_pi_apply K)),
    fun k n ↦
      (measurable_pi_apply n).comp
        ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply K))),
    hfst, ?_⟩
  rw [hfst]
  exact heval

/-- Concrete multi-input binary classification model on `M₂ = Set.univ : Set ℝ` and
`OneHotTarget 2` with separated input values `0 ≠ 1`, multi-point training dataset `D_M`,
non-constant measurable quotient classifier `φbar` achieving `empiricalAccuracy = 1`, and
symmetric Bernoulli conditional noise (`distKernelSize = 1 / 2`, `vMax = 1`, `genAccuracy = 1 / 2`)
jointly instantiating the generalization-gap and concentration propositions.
-/
theorem exists_joint_generalization_and_concentration_model :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (X_rv : Bool × Bool → (Set.univ : Set ℝ)) (Y_rv : Bool × Bool → OneHotTarget 2)
      (D_M : Multiset (Prod (Set.univ : Set (OneHotTarget 2)) (Set.univ : Set ℝ)))
      (φbar : QuotientInput (Set.univ : Set ℝ) → OneHotTarget 2)
      (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (Xbar_seq : ∀ K : ℕ, Fin K → Ω' → QuotientInput (Set.univ : Set ℝ))
      (Y_seq : ∀ K : ℕ, Fin K → Fin 2 → Ω' → OneHotTarget 2),
      0 < dist (X_rv (false, false)) (X_rv (true, false)) ∧
      2 ≤ D_M.card ∧
      distKernelSize P X_rv Y_rv 1 = 1 / 2 ∧
      vMax (OneHotTarget 2) 1 = 1 ∧
      0 < (1 / 2 : ℝ) * distKernelSize P X_rv Y_rv 1 - (1 / 8 : ℝ) ∧
      (1 / 2 : ℝ) * distKernelSize P X_rv Y_rv 1 - (1 / 8 : ℝ) ≤
        empiricalAccuracy D_M (singletonPred (φbar ∘ quotientInputMap (Set.univ : Set ℝ))) -
          genAccuracy P X_rv Y_rv φbar ∧
      (∀ K : ℕ, IsIdealTwoStageSample P X_rv Y_rv P' (Xbar_seq K) (Y_seq K)) ∧
      (∀ K : ℕ, 1 ≤ K → ∀ δ : ℝ, 0 < δ →
        P'.real
            {ω' |
              δ ≤ |idealKernelEstimatorPow (Y_seq K) 1 ω' -
                distKernelSize P X_rv Y_rv 1 ^ (1 : ℝ)|} ≤
          2 * Real.exp (-(2 * (K : ℝ) * δ ^ 2) / vMax (OneHotTarget 2) 1 ^ 2)) ∧
      TendstoInMeasure P' (fun K ω' ↦ idealKernelEstimatorPow (Y_seq K) 1 ω') Filter.atTop
        (fun _ ↦ distKernelSize P X_rv Y_rv 1 ^ (1 : ℝ)) := by
  let M₂ : Set ℝ := Set.univ
  have _ : Nonempty (OneHotTarget 2) := ⟨⟨0⟩⟩
  let x₀ : M₂ := ⟨0, Set.mem_univ 0⟩
  let x₁ : M₂ := ⟨1, Set.mem_univ 1⟩
  let xbar₀ : QuotientInput M₂ := quotientInputMap M₂ x₀
  let xbar₁ : QuotientInput M₂ := quotientInputMap M₂ x₁
  have hdist_x : dist x₀ x₁ = 1 := by
    change dist (0 : ℝ) 1 = 1
    norm_num
  have hdist_xbar : dist xbar₀ xbar₁ = 1 := by
    rw [dist_quotientInputMap, hdist_x]
  let P_ber : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP_ber : IsProbabilityMeasure P_ber := by
    refine ⟨?_⟩
    simp only [P_ber, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  let P : Measure (Bool × Bool) := P_ber.prod P_ber
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let fX : Bool → M₂ := fun b ↦ if b then x₁ else x₀
  let fY : Bool → OneHotTarget 2 := fun b ↦ if b then ⟨1⟩ else ⟨0⟩
  let X_rv : Bool × Bool → M₂ := fun ω ↦ fX ω.1
  let Y_rv : Bool × Bool → OneHotTarget 2 := fun ω ↦ fY ω.2
  have hfX_meas : Measurable fX := measurable_of_countable fX
  have hfY_meas : Measurable fY := measurable_of_countable fY
  have hX_meas : Measurable X_rv := hfX_meas.comp measurable_fst
  have hY_meas : Measurable Y_rv := hfY_meas.comp measurable_snd
  have hXbar_meas : Measurable (quotientInputRV X_rv) := measurable_quotientInputRV hX_meas
  let μY : Measure (OneHotTarget 2) := P_ber.map fY
  have _ : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff hfY_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map (quotientInputRV X_rv)) :=
    (Measure.isProbabilityMeasure_map_iff hXbar_meas.aemeasurable).mpr inferInstance
  have hmap_Xbar : P.map (quotientInputRV X_rv) = P_ber.map (quotientInputMap M₂ ∘ fX) := by
    have hcomp : quotientInputRV X_rv = (quotientInputMap M₂ ∘ fX) ∘ Prod.fst := by
      ext ω; simp [X_rv]
    rw [hcomp, ← Measure.map_map ((measurable_quotientInputMap M₂).comp hfX_meas) measurable_fst,
      (measurePreserving_fst (μ := P_ber) (ν := P_ber)).map_eq]
  have hcompProd_const :
      P.map (fun ω ↦ (quotientInputRV X_rv ω, Y_rv ω)) =
        (P.map (quotientInputRV X_rv)) ⊗ₘ Kernel.const (QuotientInput M₂) μY := by
    rw [Measure.compProd_const, hmap_Xbar]
    have hpmap :
        (fun ω : Bool × Bool ↦ (quotientInputRV X_rv ω, Y_rv ω)) =
          Prod.map (quotientInputMap M₂ ∘ fX) fY := by
      ext ω <;> simp [X_rv, Y_rv]
    rw [hpmap, Measure.map_prod_map P_ber P_ber
      ((measurable_quotientInputMap M₂).comp hfX_meas) hfY_meas]
  have hker_ae :
      condTargetKernel P X_rv Y_rv =ᵐ[P.map (quotientInputRV X_rv)]
        Kernel.const (QuotientInput M₂) μY := by
    rw [condTargetKernel_eq_condDistrib]
    exact condDistrib_ae_eq_of_measure_eq_compProd hXbar_meas.aemeasurable hY_meas.aemeasurable
      hcompProd_const
  have hdist01 : dist (⟨0⟩ : OneHotTarget 2) ⟨1⟩ = 1 := by simp [OneHotTarget.dist_eq]
  have hdist10 : dist (⟨1⟩ : OneHotTarget 2) ⟨0⟩ = 1 := by simp [OneHotTarget.dist_eq]
  have hkersize : distKernelSize P X_rv Y_rv 1 = 1 / 2 := by
    have hdist_meas1 :
        Measurable fun q : OneHotTarget 2 × OneHotTarget 2 ↦
          ENNReal.ofReal (dist q.1 q.2 ^ (1 : ℝ)) :=
      (continuous_of_discreteTopology :
        Continuous fun q : OneHotTarget 2 × OneHotTarget 2 ↦
          ENNReal.ofReal (dist q.1 q.2 ^ (1 : ℝ))).measurable
    have hepow : distKernelESizePow P X_rv Y_rv 1 = 1 / 2 := by
      rw [distKernelESizePow_def]
      have hae : ∀ᵐ xbar ∂P.map (quotientInputRV X_rv),
          (∫⁻ yy : OneHotTarget 2 × OneHotTarget 2,
              ENNReal.ofReal (dist yy.1 yy.2 ^ (1 : ℝ))
              ∂((condTargetKernel P X_rv Y_rv xbar).prod (condTargetKernel P X_rv Y_rv xbar))) =
            ∫⁻ yy : OneHotTarget 2 × OneHotTarget 2,
              ENNReal.ofReal (dist yy.1 yy.2 ^ (1 : ℝ)) ∂(μY.prod μY) := by
        filter_upwards [hker_ae] with xbar hxbar
        rw [hxbar, Kernel.const_apply]
      rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one,
        lintegral_prod _ hdist_meas1.aemeasurable]
      have dinner : ∀ y₁ : OneHotTarget 2,
          ∫⁻ y₂ : OneHotTarget 2, ENNReal.ofReal (dist y₁ y₂ ^ (1 : ℝ)) ∂μY =
            (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (dist y₁ ⟨0⟩) +
              (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (dist y₁ ⟨1⟩) := fun y₁ ↦ by
        have hm : Measurable fun y₂ : OneHotTarget 2 ↦ ENNReal.ofReal (dist y₁ y₂ ^ (1 : ℝ)) :=
          hdist_meas1.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_map hm hfY_meas]
        simp [P_ber, fY, Real.rpow_one]
      simp_rw [dinner]
      have hm_outer : Measurable fun y₁ : OneHotTarget 2 ↦
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (dist y₁ ⟨0⟩) +
            (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (dist y₁ ⟨1⟩) :=
        (continuous_of_discreteTopology : Continuous _).measurable
      rw [lintegral_map hm_outer hfY_meas]
      simp [P_ber, fY, hdist01, hdist10, ← mul_add, ENNReal.inv_two_add_inv_two]
    rw [distKernelSize_def, hepow, div_self one_ne_zero, Real.rpow_one]
    norm_num
  have hvemax : vEMax (OneHotTarget 2) 1 = 1 := by
    apply le_antisymm
    · rw [vEMax_def]
      refine iSup_le fun q ↦ ?_
      rw [Real.rpow_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (OneHotTarget.dist_le_one q.1 q.2)
    · rw [vEMax_def]
      calc
        (1 : ℝ≥0∞) = ENNReal.ofReal (dist (⟨0⟩ : OneHotTarget 2) ⟨1⟩ ^ (1 : ℝ)) := by
          rw [hdist01, Real.one_rpow, ENNReal.ofReal_one]
        _ ≤ ⨆ q : OneHotTarget 2 × OneHotTarget 2, ENNReal.ofReal (dist q.1 q.2 ^ (1 : ℝ)) :=
          le_iSup (fun q : OneHotTarget 2 × OneHotTarget 2 ↦
            ENNReal.ofReal (dist q.1 q.2 ^ (1 : ℝ))) (⟨0⟩, ⟨1⟩)
  have hvmax : vMax (OneHotTarget 2) 1 = 1 := by
    rw [vMax_def, hvemax, ENNReal.toReal_one]
  let y₀ : (Set.univ : Set (OneHotTarget 2)) := ⟨⟨0⟩, Set.mem_univ _⟩
  let y₁ : (Set.univ : Set (OneHotTarget 2)) := ⟨⟨1⟩, Set.mem_univ _⟩
  let D_M : Multiset (Prod (Set.univ : Set (OneHotTarget 2)) M₂) :=
    (y₀, x₀) ::ₘ {(y₁, x₁)}
  let φbar : QuotientInput M₂ → OneHotTarget 2 := fun z ↦
    @ite _ (z ∈ Metric.ball xbar₁ (1 / 2)) (Classical.propDecidable _) ⟨1⟩ ⟨0⟩
  have hφbar_meas : Measurable φbar :=
    Measurable.ite Metric.isOpen_ball.measurableSet measurable_const measurable_const
  have hφbar₀ : φbar (quotientInputMap M₂ x₀) = ⟨0⟩ := by
    have hnot : xbar₀ ∉ Metric.ball xbar₁ (1 / 2) := by
      rw [Metric.mem_ball, not_lt, hdist_xbar]
      norm_num
    change φbar xbar₀ = ⟨0⟩
    dsimp only [φbar]
    split_ifs
    rfl
  have hφbar₁ : φbar (quotientInputMap M₂ x₁) = ⟨1⟩ := by
    have hmem : xbar₁ ∈ Metric.ball xbar₁ (1 / 2) := Metric.mem_ball_self (by norm_num)
    change φbar xbar₁ = ⟨1⟩
    dsimp only [φbar]
    split_ifs
    rfl
  have hemp : 1 - (1 / 8 : ℝ) ≤
      empiricalAccuracy D_M (singletonPred (φbar ∘ quotientInputMap M₂)) := by
    rw [empiricalAccuracy_def]
    simp only [D_M, Multiset.card_cons, Multiset.card_singleton, Multiset.map_cons,
      Multiset.map_singleton, Function.comp_apply, singletonPred_apply, hφbar₀, hφbar₁, y₀, y₁,
      Metric.hausdorffDist_self_zero, Multiset.sum_cons, Multiset.sum_singleton, add_zero, mul_zero,
      sub_zero]
    linarith
  have hε_lt : (1 / 8 : ℝ) < (1 / 2 : ℝ) * distKernelSize P X_rv Y_rv 1 := by
    rw [hkersize]
    norm_num
  have hgap := classification_generalization_gap P D_M hX_meas hY_meas hφbar_meas rfl hε_lt hemp
  obtain ⟨Ω', mΩ', P', hP'_prob, Xbar_seq, Y_seq, hSample_seq⟩ :=
    exists_idealTwoStageSample_seq P hX_meas Y_rv (fun _ ↦ 2)
  have hdist_rpow_meas :
      Measurable fun q : OneHotTarget 2 × OneHotTarget 2 ↦ dist q.1 q.2 ^ (1 : ℝ) :=
    (continuous_of_discreteTopology :
      Continuous fun q : OneHotTarget 2 × OneHotTarget 2 ↦ dist q.1 q.2 ^ (1 : ℝ)).measurable
  have hv_lt : vEMax (OneHotTarget 2) 1 < ⊤ := by
    rw [hvemax]
    exact ENNReal.one_lt_top
  refine ⟨P, hP_prob, X_rv, Y_rv, D_M, φbar, Ω', mΩ', P', hP'_prob, Xbar_seq, Y_seq,
    ?_, ?_, hkersize, hvmax, hgap.1, hgap.2, hSample_seq, ?_, ?_⟩
  · simp [X_rv, fX, hdist_x]
  · simp [D_M]
  · intro K hK δ hδ
    exact concentration_ideal_estimator hK le_rfl le_rfl hdist_rpow_meas hX_meas hv_lt
      (hSample_seq K) hδ
  · exact tendstoInMeasure_ideal_estimator (fun _ _ ↦ le_rfl) le_rfl hdist_rpow_meas hX_meas hv_lt
      (fun K _ ↦ hSample_seq K)

end NonVacuity

end Papers.arxiv_2610_22564
