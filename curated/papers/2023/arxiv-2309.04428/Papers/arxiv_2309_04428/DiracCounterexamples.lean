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

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2309_04428.MeasureCenter

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Counterexamples to Dropped-Marginal Entropy and Unconditional Dirac Optimality

Formalization of explicit counterexamples to two statements in *Soft Quantization using Entropic
Regularization* (`arXiv:2309.04428v1`):

1. **Dropped-marginal discrete entropy objective (Section 3.3, Eq. (3.16))**:
   dropping the second-marginal entropy term while allowing the second marginal to vary produces
   an inequivalent problem (`eq_Wasserstein_2_counterexample`).
2. **Unconditional large-regularization Dirac optimality (Theorem 1.1)**:
   both for $r = 1$ on a symmetric two-point measure (`thm_198_r1_discrete_counterexample`) and
   for $r = 2$ on $\mathrm{Exp}(1)$ (`thm_198_r2_expMeasure_counterexample`), there exists no
   $\lambda_0 > 0$ above which $\delta_a$ minimizes the soft-quantization cost.

## Main declarations

* `Papers.arxiv_2309_04428.eq_Wasserstein_2_counterexample`: dropped-marginal discrete entropy
  counterexample.
* `Papers.arxiv_2309_04428.thm_198_r1_discrete_counterexample`,
  `Papers.arxiv_2309_04428.isMeasureCenter_two_expMeasure_one`,
  `Papers.arxiv_2309_04428.fixedMarginalQuantCost_expMeasure_one_dirac`,
  `Papers.arxiv_2309_04428.thm_198_r2_expMeasure_counterexample`: refutations of unconditional
  Dirac optimality at $r = 1$ and $r = 2$.

## Source correspondence

* Section 3.3 (Eq. (3.16)): `eq_Wasserstein_2_counterexample`.
* Sections 1, 4.3, and 5 (Theorem 1.1, `Exp(1)`): `thm_198_r1_discrete_counterexample`,
  `isMeasureCenter_two_expMeasure_one`, `fixedMarginalQuantCost_expMeasure_one_dirac`,
  `thm_198_r2_expMeasure_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_04428

private lemma integrable_half_dirac_add {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x y : X) (f : X → ℝ) :
    Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac x + (2 : ℝ≥0∞)⁻¹ • Measure.dirac y) :=
  ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)).add_measure
    ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero))

private lemma integral_half_dirac_add {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x y : X) (f : X → ℝ) :
    ∫ ξ, f ξ ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac x + (2 : ℝ≥0∞)⁻¹ • Measure.dirac y) =
      (2 : ℝ)⁻¹ * f x + (2 : ℝ)⁻¹ * f y := by
  rw [integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero))
      ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]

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

/-! ### Section 1: Discrete Entropy Counterexample (Section 3.3, Eq. (3.16)) -/

section DiscreteEntropyCounterexample

/-- On `X := ↥({(0 : ℝ), (1 : ℝ)} : Finset ℝ)` with `P = δ_0`, `m = 2`, `lam = 10`, `r = 2`, the
unique soft-quantization optimum is `δ_0` (with cost `0`), whereas the dropped-marginal discrete
entropy objective `∫ dist² dπ - 10 * H(π)` from Section 3.3, Eq. (3.16) is strictly smaller on
the mixture plan `δ_0 × ((1/2) δ_0 + (1/2) δ_1)`. -/
theorem eq_Wasserstein_2_counterexample :
    let X := ↥({(0 : ℝ), (1 : ℝ)} : Finset ℝ)
    let x₀ : X := ⟨0, by simp⟩; let x₁ : X := ⟨1, by simp⟩
    let P : Measure X := Measure.dirac x₀
    let π_mix : Measure (X × X) :=
      P.prod ((2 : ℝ≥0∞)⁻¹ • Measure.dirac x₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₁)
    fixedMarginalQuantCost P (Measure.dirac x₀) 10 2 = 0 ∧
      softQuantValue P 2 10 2 = 0 ∧
      (∀ (Q : Measure X) [IsProbabilityMeasure Q],
        Q ≠ Measure.dirac x₀ → 0 < fixedMarginalQuantCost P Q 10 2) ∧
      π_mix.fst = P ∧ IsFinSupportedProb 2 π_mix.snd ∧
      ∫ z, dist z.1 z.2 ^ 2 ∂π_mix - 10 * InformationTheory.shannonEntropyReal π_mix =
        (2 : ℝ)⁻¹ - 10 * Real.log 2 ∧
      (2 : ℝ)⁻¹ - 10 * Real.log 2 < 0 ∧
      ∫ z, dist z.1 z.2 ^ 2 ∂(P.prod (Measure.dirac x₀)) -
        10 * InformationTheory.shannonEntropyReal (P.prod (Measure.dirac x₀)) = 0 ∧
      ∫ z, dist z.1 z.2 ^ 2 ∂π_mix - 10 * InformationTheory.shannonEntropyReal π_mix <
        ∫ z, dist z.1 z.2 ^ 2 ∂(P.prod (Measure.dirac x₀)) -
          10 * InformationTheory.shannonEntropyReal (P.prod (Measure.dirac x₀)) := by
  intro X x₀ x₁ P π_mix
  have hx01 : x₀ ≠ x₁ := fun h ↦ zero_ne_one (congrArg Subtype.val h)
  have hx_cases : ∀ x : X, x = x₀ ∨ x = x₁ := fun x ↦ (Finset.mem_insert.mp x.2).elim
    (fun h ↦ Or.inl (Subtype.ext h)) fun h ↦ Or.inr (Subtype.ext (Finset.mem_singleton.mp h))
  have hdist01 : dist x₀ x₁ = 1 := by rw [Subtype.dist_eq, Real.dist_eq]; norm_num [x₀, x₁]
  have hedist01 : edist x₀ x₁ = 1 := by rw [edist_dist, hdist01, ENNReal.ofReal_one]
  have hdirac_cost : fixedMarginalQuantCost P (Measure.dirac x₀) 10 2 = 0 := by
    rw [fixedMarginalQuantCost_dirac_right P x₀ (by norm_num) 2]; dsimp only [P]
    rw [lintegral_dirac' (f := fun ξ : X ↦ edist ξ x₀ ^ (2 : ℝ)) x₀
      ((continuous_id.edist continuous_const).measurable.pow_const _)]; simp
  have hsoft_zero : softQuantValue P 2 10 2 = 0 := le_antisymm
    ((softQuantValue_le (isFinSupportedProb_dirac (by decide) x₀) 10 2).trans_eq hdirac_cost) bot_le
  have hstrict_Q : ∀ (Q : Measure X) [IsProbabilityMeasure Q],
      Q ≠ Measure.dirac x₀ → 0 < fixedMarginalQuantCost P Q 10 2 := by
    intro Q _ hQ_ne
    have hq1_pos : 0 < Q {x₁} := by
      by_contra! hzero
      exact hQ_ne (eq_dirac_of_compl_zero (nonpos_iff_eq_zero.mp ((measure_mono fun x hx ↦
        (hx_cases x).resolve_left (Set.mem_compl_singleton_iff.mp hx)).trans
        (nonpos_iff_eq_zero.mp hzero).le)))
    refine lt_of_lt_of_le hq1_pos (TauCeti.transportCost_le_entropicTransportCost.trans' ?_)
    rw [TauCeti.transportCost_def]; refine le_iInf₂ fun π hπ ↦ ?_
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hnull : π (Prod.fst ⁻¹' ({x₀}ᶜ : Set X)) = 0 := by
      rw [← Measure.fst_apply (measurableSet_singleton x₀).compl, hπ.fst_eq,
        Measure.dirac_apply' _ (measurableSet_singleton x₀).compl]; simp
    have hsub : Prod.snd ⁻¹' ({x₁} : Set X) ⊆ {(x₀, x₁)} ∪ Prod.fst ⁻¹' ({x₀}ᶜ : Set X) := by
      rintro ⟨a, b⟩ hab; simp only [Set.mem_preimage, Set.mem_singleton_iff] at hab
      by_cases ha : a = x₀ <;> simp [ha, hab]
    calc Q {x₁} = π (Prod.snd ⁻¹' {x₁}) := by
            rw [← hπ.snd_eq, Measure.snd_apply (measurableSet_singleton x₁)]
      _ ≤ π {(x₀, x₁)} + π (Prod.fst ⁻¹' ({x₀}ᶜ : Set X)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = ∫⁻ _ in {(x₀, x₁)}, (1 : ℝ≥0∞) ∂π := by rw [hnull, add_zero, setLIntegral_const, one_mul]
      _ ≤ ∫⁻ z in {(x₀, x₁)}, edist z.1 z.2 ^ (2 : ℝ) ∂π :=
          setLIntegral_mono' (measurableSet_singleton (x₀, x₁)) fun z hz ↦ by
            rw [Set.mem_singleton_iff.mp hz, hedist01, ENNReal.one_rpow]
      _ ≤ ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π := setLIntegral_le_lintegral _ _
  let Q_mix : Measure X := (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₁
  have hQ_mix_prob : IsProbabilityMeasure Q_mix := ⟨by
    simp only [Q_mix, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hπ_prob : IsProbabilityMeasure π_mix := by
    change IsProbabilityMeasure (P.prod Q_mix); infer_instance
  have hint_mix : ∫ z, dist z.1 z.2 ^ 2 ∂π_mix = (2 : ℝ)⁻¹ := by
    change ∫ z, dist z.1 z.2 ^ 2 ∂(P.prod Q_mix) = (2 : ℝ)⁻¹
    rw [integral_prod _ Integrable.of_finite]
    simp_rw [show ∀ x : X, ∫ y : X, dist x y ^ 2 ∂Q_mix =
      (2 : ℝ)⁻¹ * dist x x₀ ^ 2 + (2 : ℝ)⁻¹ * dist x x₁ ^ 2 from
      fun x ↦ integral_half_dirac_add x₀ x₁ (fun y ↦ dist x y ^ 2)]
    rw [integral_dirac]; simp [hdist01]
  have hent_mix : InformationTheory.shannonEntropyReal π_mix = Real.log 2 := by
    rw [InformationTheory.shannonEntropyReal_def, Fintype.sum_prod_type]
    have hsum : ∀ f : X → ℝ, ∑ x : X, f x = f x₀ + f x₁ := fun f ↦ by
      rw [show (Finset.univ : Finset X) = {x₀, x₁} from by ext x; simpa using hx_cases x,
        Finset.sum_pair hx01]
    simp_rw [hsum, show ∀ a b : X, π_mix.real {(a, b)} = P.real {a} * Q_mix.real {b} from
      fun a b ↦ by
        rw [show ({(a, b)} : Set (X × X)) = {a} ×ˢ {b} from by ext ⟨u, v⟩; simp [Prod.ext_iff]]
        change (P.prod Q_mix).real ({a} ×ˢ {b}) = _
        rw [Measure.real, Measure.real, Measure.real, Measure.prod_prod, ENNReal.toReal_mul],
      show P.real {x₀} = 1 by simp [P], show P.real {x₁} = 0 by simp [P, hx01.symm],
      show Q_mix.real {x₀} = (2 : ℝ)⁻¹ by simp [Q_mix, Measure.real, hx01],
      show Q_mix.real {x₁} = (2 : ℝ)⁻¹ by simp [Q_mix, Measure.real, hx01.symm]]
    simp only [one_mul, zero_mul, Real.negMulLog, Real.log_inv]; ring
  have hval_mix :
      ∫ z, dist z.1 z.2 ^ 2 ∂π_mix - 10 * InformationTheory.shannonEntropyReal π_mix =
        (2 : ℝ)⁻¹ - 10 * Real.log 2 := by rw [hint_mix, hent_mix]
  have hdirac_obj :
      ∫ z, dist z.1 z.2 ^ 2 ∂(P.prod (Measure.dirac x₀)) -
        10 * InformationTheory.shannonEntropyReal (P.prod (Measure.dirac x₀)) = 0 := by
    rw [Measure.dirac_prod_dirac, integral_dirac, dist_self, zero_pow two_ne_zero,
      InformationTheory.shannonEntropyReal_dirac, mul_zero, sub_zero]
  refine ⟨hdirac_cost, hsoft_zero, hstrict_Q, Measure.fst_prod, ?_, hval_mix,
    by linarith [Real.log_two_gt_d9], hdirac_obj, by linarith [Real.log_two_gt_d9]⟩
  rw [Measure.snd_prod]; exact ⟨hQ_mix_prob, {x₀, x₁}, Finset.card_le_two, by simp⟩

end DiscreteEntropyCounterexample

/-! ### Section 2: Refutation of Unconditional Large-Lambda Dirac Optimality -/

section RefutationTheorem198

/-- Counterexample A (`r = 1`, compact two-point measure on `ℝ`): for
`P = (1/2) δ_{-1} + (1/2) δ_1`, `0` is a `1`-center with Dirac cost `1`, while `Q = P` has
strictly smaller fixed- and free-marginal quantization cost for every `lam > 0`. -/
theorem thm_198_r1_discrete_counterexample :
    let P : Measure ℝ :=
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)
    IsProbabilityMeasure P ∧ IsMeasureCenter P 1 0 ∧ IsFinSupportedProb 2 P ∧
      (∀ (lam : ℝ), 0 ≤ lam →
        (∀ a : ℝ, 1 ≤ fixedMarginalQuantCost P (Measure.dirac a) lam 1) ∧
          fixedMarginalQuantCost P (Measure.dirac 0) lam 1 = 1) ∧
      (∀ (lam : ℝ), 0 < lam →
        (optimalGibbsPlan P P lam 1).snd = P ∧
          fixedMarginalQuantCost P P lam 1 = freeMarginalQuantCost P P lam 1 ∧
          fixedMarginalQuantCost P P lam 1 =
            ENNReal.ofReal (-lam * Real.log ((1 + Real.exp (-2 / lam)) / 2)) ∧
          softQuantValue P 2 lam 1 ≤ fixedMarginalQuantCost P P lam 1 ∧
          fixedMarginalQuantCost P P lam 1 < fixedMarginalQuantCost P (Measure.dirac 0) lam 1 ∧
          ∀ a : ℝ,
            fixedMarginalQuantCost P P lam 1 < fixedMarginalQuantCost P (Measure.dirac a) lam 1) ∧
      (¬ ∃ lam₀ > 0, ∀ lam > lam₀, ∀ Q : Measure ℝ, IsFinSupportedProb 2 Q →
        fixedMarginalQuantCost P (Measure.dirac 0) lam 1 ≤ fixedMarginalQuantCost P Q lam 1) ∧
      (¬ ∃ lam₀ > 0, ∀ lam > lam₀, ∀ Q : Measure ℝ, IsFinSupportedProb 2 Q →
        freeMarginalQuantCost P (Measure.dirac 0) lam 1 ≤ freeMarginalQuantCost P Q lam 1) := by
  intro P; let p : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹; let y : Fin 2 → ℝ := ![-1, 1]
  have hp0 : ∀ j, 0 ≤ p j := fun _ ↦ by norm_num
  have hp1 : ∑ j, p j = 1 := by simp [p]
  have hP_eq : P = ∑ j : Fin 2, ENNReal.ofReal (p j) • Measure.dirac (y j) := by
    rw [Fin.sum_univ_two, show ENNReal.ofReal (2 : ℝ)⁻¹ = (2 : ℝ≥0∞)⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]; simp [P, y]
  have : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hP_supp : IsFinSupportedProb 2 P := hP_eq ▸ isFinSupportedProb_finSumDirac hp0 hp1 y
  have hcenter : IsMeasureCenter P 1 0 := by
    rw [isMeasureCenter_iff_integral_le le_rfl
      (integrable_half_dirac_add (-1) 1 (fun ξ : ℝ ↦ dist (0 : ℝ) ξ ^ (1 : ℝ))) 0]
    intro x; simp only [integral_half_dirac_add, Real.rpow_one, Real.dist_eq, zero_sub, abs_neg,
      abs_one, abs_sub_comm x]
    linarith [abs_sub (1 - x) (-1 - x), show |((1 : ℝ) - x) - ((-1 : ℝ) - x)| = 2 by norm_num]
  have hdirac_bounds : ∀ (lam : ℝ), 0 ≤ lam →
      (∀ a : ℝ, 1 ≤ fixedMarginalQuantCost P (Measure.dirac a) lam 1) ∧
        fixedMarginalQuantCost P (Measure.dirac 0) lam 1 = 1 := by
    intro lam hlam
    have heval : ∀ a : ℝ, fixedMarginalQuantCost P (Measure.dirac a) lam 1 =
        (2 : ℝ≥0∞)⁻¹ * edist (-1 : ℝ) a + (2 : ℝ≥0∞)⁻¹ * edist (1 : ℝ) a := fun a ↦ by
      rw [fixedMarginalQuantCost_dirac_right P a hlam 1]
      simp only [ENNReal.rpow_one, P, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
        lintegral_dirac' (f := fun ξ : ℝ ↦ edist ξ a) _
          (continuous_id.edist continuous_const).measurable]
    refine ⟨fun a ↦ ?_, by rw [heval 0]; simp [edist_dist, ENNReal.inv_two_add_inv_two]⟩
    rw [heval a, ← mul_add]
    have htri : (2 : ℝ≥0∞) ≤ edist (-1 : ℝ) a + edist (1 : ℝ) a := by
      rw [← show edist (-1 : ℝ) (1 : ℝ) = 2 by rw [edist_dist, Real.dist_eq]; norm_num,
        edist_comm (1 : ℝ) a]; exact edist_triangle (-1 : ℝ) a 1
    exact ((ENNReal.inv_mul_cancel two_ne_zero (by simp)).symm.le).trans
      (mul_le_mul_of_nonneg_left htri (by simp : (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹))
  have hstrict : ∀ (lam : ℝ), 0 < lam →
      (optimalGibbsPlan P P lam 1).snd = P ∧
        fixedMarginalQuantCost P P lam 1 = freeMarginalQuantCost P P lam 1 ∧
        fixedMarginalQuantCost P P lam 1 =
          ENNReal.ofReal (-lam * Real.log ((1 + Real.exp (-2 / lam)) / 2)) ∧
        softQuantValue P 2 lam 1 ≤ fixedMarginalQuantCost P P lam 1 ∧
        fixedMarginalQuantCost P P lam 1 < fixedMarginalQuantCost P (Measure.dirac 0) lam 1 ∧
        ∀ a : ℝ,
          fixedMarginalQuantCost P P lam 1 < fixedMarginalQuantCost P (Measure.dirac a) lam 1 := by
    intro lam hlam
    have hws_neg1 : ∀ j : Fin 2,
        weightedSoftmin p lam (fun k ↦ dist (-1 : ℝ) (y k) ^ (1 : ℝ)) j =
          if j = 0 then 2 / (1 + Real.exp (-2 / lam))
          else 2 * Real.exp (-2 / lam) / (1 + Real.exp (-2 / lam)) := fun j ↦ by
      rw [weightedSoftmin_apply, Fin.sum_univ_two]
      simp only [p, y, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one, dist_self,
        neg_zero, zero_div, Real.exp_zero, mul_one, Real.dist_eq]
      rw [show |(-1 : ℝ) - 1| = 2 by norm_num]
      fin_cases j
      · simp; field_simp
      · simp; field_simp; ring_nf
    have hws_pos1 : ∀ j : Fin 2,
        weightedSoftmin p lam (fun k ↦ dist (1 : ℝ) (y k) ^ (1 : ℝ)) j =
          if j = 0 then 2 * Real.exp (-2 / lam) / (1 + Real.exp (-2 / lam))
          else 2 / (1 + Real.exp (-2 / lam)) := fun j ↦ by
      rw [weightedSoftmin_apply, Fin.sum_univ_two]
      simp only [p, y, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one, dist_self,
        neg_zero, zero_div, Real.exp_zero, mul_one, Real.dist_eq]
      rw [show |(1 : ℝ) - (-1 : ℝ)| = 2 by norm_num]
      fin_cases j
      · simp; norm_num; field_simp; ring
      · simp; field_simp; ring
    have hopt_w : ∀ j : Fin 2, optimalWeights P p y lam 1 j = 1 := fun j ↦ by
      rw [optimalWeights_def, integral_half_dirac_add, hws_neg1 j, hws_pos1 j]
      have hpos : 0 < 1 + Real.exp (-2 / lam) := by positivity
      fin_cases j
      · simp; field_simp
      · simp; field_simp; ring
    have hsnd_eq : (optimalGibbsPlan P P lam 1).snd = P := by
      conv_lhs => arg 1; arg 2; rw [hP_eq]
      rw [snd_optimalGibbsPlan_finSumDirac P hp0 hp1 y hlam 1]; simp_rw [hopt_w, mul_one]
      exact hP_eq.symm
    have h444 := prop_444_optimalGibbsPlan P P hlam zero_le_one; rw [hsnd_eq] at h444
    have hcost_eq : fixedMarginalQuantCost P P lam 1 = freeMarginalQuantCost P P lam 1 :=
      le_antisymm h444 (freeMarginalQuantCost_le_fixedMarginalQuantCost P P lam 1)
    have hsmin_form : (fun ξ : ℝ ↦ smoothMinReal P lam (fun η ↦ dist ξ η ^ (1 : ℝ))) =
        fun ξ ↦ -lam * Real.log ((2 : ℝ)⁻¹ * Real.exp (-|ξ - (-1)| / lam) +
          (2 : ℝ)⁻¹ * Real.exp (-|ξ - 1| / lam)) := funext fun ξ ↦ by
      rw [hP_eq, smoothMinReal_finSumDirac hp0 y lam 1 ξ, weightedSmoothMin_def, Fin.sum_univ_two]
      simp [p, y, Real.dist_eq]
    have hval_eval : fixedMarginalQuantCost P P lam 1 =
        ENNReal.ofReal (-lam * Real.log ((1 + Real.exp (-2 / lam)) / 2)) := by
      rw [hcost_eq, (prop_Best_1 P P hlam zero_le_one).1]
      simp_rw [congrFun hsmin_form]
      have hmeas : Measurable fun ξ : ℝ ↦
          ENNReal.ofReal (-lam * Real.log ((2 : ℝ)⁻¹ * Real.exp (-|ξ - (-1)| / lam) +
            (2 : ℝ)⁻¹ * Real.exp (-|ξ - 1| / lam))) := by fun_prop
      simp only [P, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hmeas,
        smul_eq_mul]
      norm_num; rw [show 1 / 2 + 1 / 2 * Real.exp (-2 / lam) =
          (1 + Real.exp (-2 / lam)) / 2 by ring,
        show 1 / 2 * Real.exp (-2 / lam) + 1 / 2 = (1 + Real.exp (-2 / lam)) / 2 by ring,
        ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    have hval_lt_one : fixedMarginalQuantCost P P lam 1 < 1 := by
      rw [hval_eval, ENNReal.ofReal_lt_one]
      have hne1 : Real.exp (-1 / lam) ≠ 1 := fun h ↦ by
        have := Real.exp_injective (h.trans Real.exp_zero.symm)
        linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hlam]
      have hsq : 0 < (1 - Real.exp (-1 / lam)) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne1.symm)
      have hexp2 : Real.exp (-2 / lam) = Real.exp (-1 / lam) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hlt_log : -1 / lam < Real.log ((1 + Real.exp (-2 / lam)) / 2) := by
        rw [← Real.log_exp (-1 / lam)]
        exact Real.log_lt_log (Real.exp_pos _) (by rw [hexp2]; linarith)
      have hmul := mul_lt_mul_of_neg_left hlt_log (neg_lt_zero.mpr hlam)
      rwa [show -lam * (-1 / lam) = 1 by field_simp [hlam.ne']] at hmul
    refine ⟨hsnd_eq, hcost_eq, hval_eval, softQuantValue_le hP_supp lam 1,
      hval_lt_one.trans_eq (hdirac_bounds lam hlam.le).2.symm,
      fun a ↦ hval_lt_one.trans_le ((hdirac_bounds lam hlam.le).1 a)⟩
  refine ⟨hP_eq ▸ isProbabilityMeasure_finSumDirac hp0 hp1 y, hcenter, hP_supp, hdirac_bounds,
    hstrict, ?_, ?_⟩
  · rintro ⟨lam₀, _, h⟩
    exact (hstrict (lam₀ + 1) (by linarith)).2.2.2.2.1.not_ge (h (lam₀ + 1) (by linarith) P hP_supp)
  · rintro ⟨lam₀, _, h⟩; have hlam : 0 < lam₀ + 1 := by linarith
    have hle := h (lam₀ + 1) (by linarith) P hP_supp
    rw [← (hstrict (lam₀ + 1) hlam).2.1, freeMarginalQuantCost_dirac_right P 0 hlam 1] at hle
    exact (hstrict (lam₀ + 1) hlam).2.2.2.2.1.not_ge hle

/-- Quadratic measure center of `Exp(1)` is `1`. -/
theorem isMeasureCenter_two_expMeasure_one :
    IsMeasureCenter (ProbabilityTheory.expMeasure (1 : ℝ)) 2 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rw [isMeasureCenter_two_iff_integral_eq_real (TauCeti.Probability.memLp_id_expMeasure one_pos)]
  simp

private lemma integral_sub_sq_expMeasure_one (a : ℝ) :
    ∫ ξ, (ξ - a) ^ 2 ∂(ProbabilityTheory.expMeasure (1 : ℝ)) = 1 + (1 - a) ^ 2 := by
  let P := ProbabilityTheory.expMeasure (1 : ℝ)
  have : IsProbabilityMeasure P := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hpow2 := TauCeti.Probability.integrable_pow_expMeasure one_pos 2
  have hpow1 : Integrable (fun ξ : ℝ ↦ ξ) P :=
    (TauCeti.Probability.integrable_pow_expMeasure one_pos 1).congr (ae_of_all P fun x ↦ pow_one x)
  have hsub1 : Integrable (fun ξ : ℝ ↦ ξ ^ 2 - (2 * a) * ξ) P := hpow2.sub (hpow1.const_mul (2 * a))
  rw [show (fun ξ : ℝ ↦ (ξ - a) ^ 2) = fun ξ ↦ (ξ ^ 2 - (2 * a) * ξ) + a ^ 2 from
      funext fun ξ ↦ by ring,
    integral_add hsub1 (integrable_const (a ^ 2)),
    integral_sub hpow2 (hpow1.const_mul (2 * a)), integral_const_mul,
    TauCeti.Probability.integral_sq_expMeasure one_pos, show ∫ x, x ∂P = 1 by simp [P],
    integral_const, probReal_univ, smul_eq_mul]; ring

/-- Fixed-Dirac entropic quantization cost against `Exp(1)` equals `1 + (1 - a) ^ 2`. -/
theorem fixedMarginalQuantCost_expMeasure_one_dirac {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) :
    fixedMarginalQuantCost (ProbabilityTheory.expMeasure (1 : ℝ)) (Measure.dirac a) lam 2 =
      ENNReal.ofReal (1 + (1 - a) ^ 2) := by
  let P := ProbabilityTheory.expMeasure (1 : ℝ)
  have : IsProbabilityMeasure P := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hint : Integrable (fun ξ : ℝ ↦ (ξ - a) ^ 2) P :=
    ((memLp_two_iff_integrable_sq_norm
      ((TauCeti.Probability.memLp_id_expMeasure one_pos).sub
        (memLp_const a)).aestronglyMeasurable).mp
      ((TauCeti.Probability.memLp_id_expMeasure one_pos).sub (memLp_const a))).congr
      (ae_of_all P fun _ ↦ by simp)
  rw [fixedMarginalQuantCost_dirac_right P a hlam 2, ← integral_sub_sq_expMeasure_one a,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all P fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun ξ ↦ by
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, sq_abs]

private lemma setIntegral_Ioi_expMeasure_one_affine (R c₁ c₀ : ℝ) (hR : 0 ≤ R) :
    ∫ ξ in Set.Ioi R, (c₁ * (ξ - R) + c₀) ∂(ProbabilityTheory.expMeasure (1 : ℝ)) =
      Real.exp (-R) * (c₁ + c₀) := by
  let P := ProbabilityTheory.expMeasure (1 : ℝ)
  have : IsProbabilityMeasure P := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hP_real : P.real (Set.Ioi R) = Real.exp (-R) := by
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure one_pos R, ite_eq_left hR, one_mul]
  have hint_map : ∫ ξ, (c₁ * (ξ - R) + c₀) ∂(ProbabilityTheory.cond P (Set.Ioi R)) =
      ∫ u, (c₁ * u + c₀) ∂P := by
    change ∫ ξ, (c₁ * (ξ - R) + c₀) ∂(ProbabilityTheory.cond P (Set.Ioi R)) =
      ∫ u, (c₁ * u + c₀) ∂(ProbabilityTheory.expMeasure 1)
    rw [← TauCeti.Probability.map_sub_cond_expMeasure one_pos hR,
      integral_map (by fun_prop) (by fun_prop)]
  have hμ_int : ∫ ξ, (c₁ * (ξ - R) + c₀) ∂(ProbabilityTheory.cond P (Set.Ioi R)) =
      (Real.exp (-R))⁻¹ * ∫ ξ in Set.Ioi R, (c₁ * (ξ - R) + c₀) ∂P := by
    change ∫ ξ, (c₁ * (ξ - R) + c₀) ∂((P (Set.Ioi R))⁻¹ • P.restrict (Set.Ioi R)) = _
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hP_real, smul_eq_mul]
  have hP_eval : ∫ u, (c₁ * u + c₀) ∂P = c₁ + c₀ := by
    have hpow1 : Integrable (fun u : ℝ ↦ u) P :=
      (TauCeti.Probability.integrable_pow_expMeasure one_pos 1).congr
        (ae_of_all P fun x ↦ pow_one x)
    rw [integral_add (hpow1.const_mul c₁) (integrable_const c₀), integral_const_mul,
      show ∫ u, u ∂P = 1 by simp [P], integral_const, probReal_univ, smul_eq_mul]; ring
  rw [← hP_eval, ← hint_map, hμ_int, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- Counterexample B (`r = 2`, `Exp(1)` from Section 5): `1` is the quadratic center of `Exp(1)`
with Dirac cost `1`, while for every `lam > 0` the explicit two-point mixture `(1 - eps) δ_1 +
eps δ_R` with `R = 2 * lam + 5`, `eps = exp(-2 * R)` achieves strictly smaller free-marginal cost
than `1`, and its Gibbs update `Qstar` achieves strictly smaller fixed-marginal cost than `δ_1`. -/
theorem thm_198_r2_expMeasure_counterexample :
    let P := ProbabilityTheory.expMeasure (1 : ℝ)
    IsMeasureCenter P 2 1 ∧
      (∀ (lam : ℝ), 0 ≤ lam → ∀ a : ℝ,
        fixedMarginalQuantCost P (Measure.dirac a) lam 2 = ENNReal.ofReal (1 + (1 - a) ^ 2) ∧
          fixedMarginalQuantCost P (Measure.dirac 1) lam 2 ≤
            fixedMarginalQuantCost P (Measure.dirac a) lam 2) ∧
      (∀ (lam : ℝ), 0 < lam →
        let R : ℝ := 2 * lam + 5; let eps : ℝ := Real.exp (-2 * R)
        let Q : Measure ℝ :=
          ENNReal.ofReal (1 - eps) • Measure.dirac 1 + ENNReal.ofReal eps • Measure.dirac R
        let Qstar : Measure ℝ := (optimalGibbsPlan P Q lam 2).snd
        IsFinSupportedProb 2 Q ∧ freeMarginalQuantCost P Q lam 2 < 1 ∧
          IsFinSupportedProb 2 Qstar ∧
          softQuantValue P 2 lam 2 ≤ fixedMarginalQuantCost P Qstar lam 2 ∧
          fixedMarginalQuantCost P Qstar lam 2 ≤ freeMarginalQuantCost P Q lam 2 ∧
          freeMarginalQuantCost P Q lam 2 < fixedMarginalQuantCost P (Measure.dirac 1) lam 2) ∧
      (¬ ∃ lam₀ > 0, ∀ lam > lam₀, ∀ Q : Measure ℝ, IsFinSupportedProb 2 Q →
        fixedMarginalQuantCost P (Measure.dirac 1) lam 2 ≤ fixedMarginalQuantCost P Q lam 2) := by
  intro P
  have : IsProbabilityMeasure P := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hdirac_all : ∀ (lam : ℝ), 0 ≤ lam → ∀ a : ℝ,
      fixedMarginalQuantCost P (Measure.dirac a) lam 2 = ENNReal.ofReal (1 + (1 - a) ^ 2) ∧
        fixedMarginalQuantCost P (Measure.dirac 1) lam 2 ≤
          fixedMarginalQuantCost P (Measure.dirac a) lam 2 := fun lam hlam a ↦
    ⟨fixedMarginalQuantCost_expMeasure_one_dirac hlam a, by
      rw [fixedMarginalQuantCost_expMeasure_one_dirac hlam 1,
        fixedMarginalQuantCost_expMeasure_one_dirac hlam a]
      exact ENNReal.ofReal_le_ofReal (by simp [sq_nonneg])⟩
  have hstrict : ∀ (lam : ℝ), 0 < lam →
      let R : ℝ := 2 * lam + 5; let eps : ℝ := Real.exp (-2 * R)
      let Q : Measure ℝ :=
        ENNReal.ofReal (1 - eps) • Measure.dirac 1 + ENNReal.ofReal eps • Measure.dirac R
      let Qstar : Measure ℝ := (optimalGibbsPlan P Q lam 2).snd
      IsFinSupportedProb 2 Q ∧ freeMarginalQuantCost P Q lam 2 < 1 ∧
        IsFinSupportedProb 2 Qstar ∧
        softQuantValue P 2 lam 2 ≤ fixedMarginalQuantCost P Qstar lam 2 ∧
        fixedMarginalQuantCost P Qstar lam 2 ≤ freeMarginalQuantCost P Q lam 2 ∧
        freeMarginalQuantCost P Q lam 2 < fixedMarginalQuantCost P (Measure.dirac 1) lam 2 := by
    intro lam hlam R eps Q Qstar
    have h1eps_pos : 0 < 1 - eps := sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (by dsimp only [R]; linarith))
    let p : Fin 2 → ℝ := ![1 - eps, eps]; let y : Fin 2 → ℝ := ![1, R]
    have hp0 : ∀ j, 0 ≤ p j := fun j ↦ by
      fin_cases j
      · exact h1eps_pos.le
      · exact (Real.exp_pos _).le
    have hp1 : ∑ j, p j = 1 := by simp [Fin.sum_univ_two, p]
    have hQ_eq : Q = ∑ j : Fin 2, ENNReal.ofReal (p j) • Measure.dirac (y j) := by
      rw [Fin.sum_univ_two]; simp [Q, p, y]
    have hQ_prob : IsProbabilityMeasure Q := hQ_eq ▸ isProbabilityMeasure_finSumDirac hp0 hp1 y
    have hQstar_supp : IsFinSupportedProb 2 Qstar := by
      dsimp only [Qstar]; rw [hQ_eq, snd_optimalGibbsPlan_finSumDirac P hp0 hp1 y hlam 2]
      exact isFinSupportedProb_finSumDirac
        (fun j ↦ mul_nonneg (hp0 j) (optimalWeights_nonneg P hp0 y lam 2 j))
        (sum_mul_optimalWeights_eq_one P hp0 hp1 y lam 2) y
    let smin : ℝ → ℝ := fun ξ ↦ smoothMinReal Q lam (fun η ↦ dist ξ η ^ (2 : ℝ))
    have hsmin_eq : smin = fun ξ ↦ -lam * Real.log
        ((1 - eps) * Real.exp (-(ξ - 1) ^ 2 / lam) + eps * Real.exp (-(ξ - R) ^ 2 / lam)) :=
      funext fun ξ ↦ by
        dsimp only [smin]
        rw [hQ_eq, smoothMinReal_finSumDirac hp0 y lam 2 ξ, weightedSmoothMin_def, Fin.sum_univ_two]
        simp [p, y, Real.dist_eq]
    have hsmin_nonneg : ∀ ξ, 0 ≤ smin ξ := fun ξ ↦ by
      rw [hsmin_eq]
      have h1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (ξ - 1))) hlam.le)
      have h2 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (ξ - R))) hlam.le)
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlam.le)
        (Real.log_nonpos (by positivity) (by nlinarith [Real.exp_pos (-2 * R)]))
    have hsmin_branch : ∀ c₀ a₀ : ℝ, 0 < c₀ →
        (∀ ξ, c₀ * Real.exp (-(ξ - a₀) ^ 2 / lam) ≤
          (1 - eps) * Real.exp (-(ξ - 1) ^ 2 / lam) + eps * Real.exp (-(ξ - R) ^ 2 / lam)) →
        ∀ ξ, smin ξ ≤ (ξ - a₀) ^ 2 - lam * Real.log c₀ := fun c₀ a₀ hc₀ hle ξ ↦ by
      rw [hsmin_eq]
      have hlog := Real.log_le_log (by positivity) (hle ξ)
      rw [Real.log_mul hc₀.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hlam.le)
      rwa [show -lam * (Real.log c₀ + -(ξ - a₀) ^ 2 / lam) =
        (ξ - a₀) ^ 2 - lam * Real.log c₀ by field_simp; ring] at hmul
    have hsmin_le_left : ∀ ξ, smin ξ ≤ (ξ - 1) ^ 2 - lam * Real.log (1 - eps) :=
      hsmin_branch (1 - eps) 1 h1eps_pos fun _ ↦ le_add_of_nonneg_right (by positivity)
    have hsmin_le_right : ∀ ξ, smin ξ ≤ (ξ - R) ^ 2 + 2 * lam * R := fun ξ ↦ by
      have h := hsmin_branch eps R (Real.exp_pos _)
        (fun _ ↦ le_add_of_nonneg_left (by positivity)) ξ
      simp only [eps, Real.log_exp] at h; linarith
    have hint_sq1 : Integrable (fun ξ : ℝ ↦ (ξ - 1) ^ 2) P :=
      (TauCeti.Probability.memLp_id_expMeasure one_pos).sub (memLp_const 1) |>.integrable_sq
    have hint_smin : Integrable smin P :=
      (hint_sq1.sub (integrable_const (lam * Real.log (1 - eps)))).mono'
        (by rw [hsmin_eq]; fun_prop : Measurable smin).aestronglyMeasurable
        (ae_of_all P fun ξ ↦ by rw [Real.norm_of_nonneg (hsmin_nonneg ξ)]; exact hsmin_le_left ξ)
    let diff : ℝ → ℝ := fun ξ ↦ (ξ - R) ^ 2 + 2 * lam * R - (ξ - 1) ^ 2
    let h_bound : ℝ → ℝ := fun ξ ↦
      ((ξ - 1) ^ 2 + (-lam * Real.log (1 - eps))) + (Set.Ioi R).indicator diff ξ
    have hdiff_affine : ∀ ξ, diff ξ = (-2 * (R - 1)) * (ξ - R) + (2 * lam * R - (R - 1) ^ 2) :=
      fun ξ ↦ by dsimp only [diff]; ring
    have hsmin_le_h : ∀ ξ, smin ξ ≤ h_bound ξ := fun ξ ↦ by
      have hpen_nn : 0 ≤ -lam * Real.log (1 - eps) :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlam.le)
          (Real.log_nonpos h1eps_pos.le (by linarith [Real.exp_pos (-2 * R)]))
      dsimp only [h_bound]; by_cases hξ : ξ ∈ Set.Ioi R
      · rw [Set.indicator_of_mem hξ]; linarith [hsmin_le_right ξ]
      · rw [Set.indicator_of_notMem hξ, add_zero]; linarith [hsmin_le_left ξ]
    have hint_ind : Integrable ((Set.Ioi R).indicator diff) P :=
      ((((((TauCeti.Probability.integrable_pow_expMeasure one_pos 1).congr
        (ae_of_all P fun x ↦ pow_one x)).sub (integrable_const R)).const_mul _).add
        (integrable_const _)).congr (ae_of_all P fun ξ ↦ (hdiff_affine ξ).symm)).indicator
        measurableSet_Ioi
    have hlog_pen : -lam * Real.log (1 - eps) ≤ 2 * lam * eps := by
      have heps_half : eps < (2 : ℝ)⁻¹ := by
        have h2 : (2 : ℝ) < Real.exp (2 * R) := by
          linarith [Real.add_one_le_exp (2 * R), show 5 < R by dsimp only [R]; linarith]
        rw [show eps = (Real.exp (2 * R))⁻¹ by dsimp [eps]; rw [← Real.exp_neg]; congr 1; ring]
        exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact h2)
      have hinv_le : (1 - eps)⁻¹ ≤ Real.exp (2 * eps) :=
        (by rw [inv_le_iff_one_le_mul₀ h1eps_pos]
            nlinarith [Real.exp_pos (-2 * R)] : (1 - eps)⁻¹ ≤ 1 + 2 * eps).trans
          (by linarith [Real.add_one_le_exp (2 * eps)])
      have hlog_le : -Real.log (1 - eps) ≤ 2 * eps := by
        rw [← Real.log_inv]
        exact (Real.log_le_log (inv_pos.mpr h1eps_pos) hinv_le).trans_eq (Real.log_exp _)
      nlinarith
    have hint_smin_lt : ∫ ξ, smin ξ ∂P < 1 := by
      have hint_ind_val : ∫ ξ, (Set.Ioi R).indicator diff ξ ∂P =
          -(10 * lam + 24) * Real.exp (-R) := by
        rw [integral_indicator measurableSet_Ioi,
          setIntegral_congr_fun measurableSet_Ioi (fun ξ _ ↦ hdiff_affine ξ),
          setIntegral_Ioi_expMeasure_one_affine R (-2 * (R - 1))
            (2 * lam * R - (R - 1) ^ 2) (by dsimp only [R]; linarith),
          show -2 * (R - 1) + (2 * lam * R - (R - 1) ^ 2) = -(10 * lam + 24) by dsimp [R]; ring]
        ring
      have hint_sq1_c : Integrable (fun ξ : ℝ ↦ (ξ - 1) ^ 2 + (-lam * Real.log (1 - eps))) P :=
        hint_sq1.add (integrable_const _)
      have hle1 : ∫ ξ, smin ξ ∂P ≤ ∫ ξ, h_bound ξ ∂P :=
        integral_mono hint_smin (hint_sq1_c.add hint_ind : Integrable h_bound P) hsmin_le_h
      have hle2 : ∫ ξ, h_bound ξ ∂P =
          1 + (-lam * Real.log (1 - eps)) - (10 * lam + 24) * Real.exp (-R) := by
        dsimp only [h_bound]
        rw [integral_add hint_sq1_c hint_ind, integral_add hint_sq1 (integrable_const _),
          integral_sub_sq_expMeasure_one 1, integral_const, probReal_univ, smul_eq_mul, one_mul,
          hint_ind_val]; ring
      have hcompare : 2 * lam * eps < (10 * lam + 24) * Real.exp (-R) :=
        (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by dsimp [R]; linarith))
          (by positivity)).trans (mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _))
      linarith
    have hfree_lt : freeMarginalQuantCost P Q lam 2 < 1 := by
      rw [(prop_Best_1 P Q hlam zero_le_two).1,
        ← ofReal_integral_eq_lintegral_ofReal hint_smin (ae_of_all P hsmin_nonneg),
        ENNReal.ofReal_lt_one]; exact hint_smin_lt
    refine ⟨hQ_eq ▸ isFinSupportedProb_finSumDirac hp0 hp1 y, hfree_lt, hQstar_supp,
      softQuantValue_le hQstar_supp lam 2, prop_444_optimalGibbsPlan P Q hlam zero_le_two,
      hfree_lt.trans_eq (by rw [(hdirac_all lam hlam.le 1).1]; norm_num)⟩
  refine ⟨isMeasureCenter_two_expMeasure_one, hdirac_all, hstrict, ?_⟩
  rintro ⟨lam₀, _, h⟩
  obtain ⟨_, _, hQstar_supp, _, hle_free, hlt_dirac⟩ := hstrict (lam₀ + 1) (by linarith)
  exact (hle_free.trans_lt hlt_dirac).not_ge (h (lam₀ + 1) (by linarith) _ hQstar_supp)

end RefutationTheorem198

end Papers.arxiv_2309_04428
