module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olaf Yunus Laitinen Imanov, Rana Irem
   Turhan, Isgandar Jafarli, "When Does Cheap Physics Help? Gated Multi-Fidelity
   Physics-Informed Networks with Provable Sample Savings and Conformal Guarantees",
   arXiv:2602.01176 (v1), https://arxiv.org/abs/2602.01176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2602_01176.Defs

/-!
# Validation Model Selection Guarantee

Formalization of Proposition 4.3 of `arXiv:2602.01176`. For $J$ candidate
models evaluated on $n_v$ independent validation points with bounded loss values in $[0, B]$,
choosing the empirical validation minimizer $\hat j \in \arg\min_j \hat R_j$ achieves true risk
within $B \sqrt{2 \log(2J / \eta) / n_v}$ of the best candidate $\min_j R(\hat u_j)$ with
probability at least $1 - \eta$.

## Main theorems

- `Papers.arxiv_2602_01176.measureReal_empiricalRisk_sub_ge_le`: one-sided Hoeffding tail bound
  $\mathbb{P}(\hat R - R \ge t) \le \exp(-2 n_v t^2 / B^2)$ for bounded independent validation
  losses in $[0, B]$.
- `Papers.arxiv_2602_01176.measureReal_abs_empiricalRisk_sub_ge_le`: two-sided Hoeffding
  deviation bound $\mathbb{P}(|\hat R - R| > t) \le 2 \exp(-2 n_v t^2 / B^2)$.
- `Papers.arxiv_2602_01176.prop_select`: finite-sample validation selection excess-risk bound
  $\mathbb{P}\big(R(\hat u_{\hat j}) \le \min_j R(\hat u_j) +
  B \sqrt{2 \log(2J / \eta) / n_v}\big) \ge 1 - \eta$.
- `Papers.arxiv_2602_01176.prop_select_models`: direct model-selection corollary for candidate
  models $\hat u_1, \dots, \hat u_J : X \to Y$ evaluated via a measurable loss on $n_v$
  independent validation samples in $X \times Y$.
-/

public section

namespace Papers.arxiv_2602_01176

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal NNReal

section HoeffdingDeviation

/-- One-sided Hoeffding tail bound for the empirical validation risk
$\hat R = \frac{1}{n_v} \sum_{i=1}^{n_v} \ell_i$ of $n_v$ independent validation losses
taking values almost surely in $[0, B]$ with common expectation $R$. -/
theorem measureReal_empiricalRisk_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {n_v : ℕ} (hn_v : 0 < n_v) {B : ℝ} (hB : 0 < B)
    (loss : Fin n_v → Ω → ℝ) (h_meas : ∀ i, AEMeasurable (loss i) P)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, loss i ω ∈ Set.Icc 0 B)
    (h_indep : iIndepFun loss P)
    (R : ℝ) (h_mean : ∀ i, ∫ ω, loss i ω ∂P = R)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ empiricalRisk (fun i ↦ loss i ω) - R} ≤
      Real.exp (-2 * (n_v : ℝ) * t ^ 2 / B ^ 2) := by
  have hn_pos : 0 < (n_v : ℝ) := Nat.cast_pos.mpr hn_v
  have hn_ne : (n_v : ℝ) ≠ 0 := hn_pos.ne'
  have hB_ne : B ≠ 0 := hB.ne'
  let X : Fin n_v → Ω → ℝ := fun i ω ↦ loss i ω - R
  let c : ℝ≥0 := (‖B - 0‖₊ / 2) ^ 2
  have hc_real : (c : ℝ) = (B / 2) ^ 2 := by
    dsimp [c]
    simp [abs_of_pos hB]
  have hX_indep : iIndepFun X P :=
    h_indep.comp₀ (fun _ x ↦ x - R) h_meas (fun _ ↦ by fun_prop)
  have hX_subG : ∀ i ∈ (Finset.univ : Finset (Fin n_v)), HasSubgaussianMGF (X i) c P := by
    intro i _
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (h_meas i) (h_bound i)
    simpa [X, c, h_mean i] using hsg
  have hevent :
      {ω | t ≤ empiricalRisk (fun i ↦ loss i ω) - R} =
        {ω | (n_v : ℝ) * t ≤ ∑ i ∈ Finset.univ, X i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, empiricalRisk_def, X, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h hn_pos.le
      calc
        (n_v : ℝ) * t
          ≤ (n_v : ℝ) * ((1 / (n_v : ℝ)) * ∑ i : Fin n_v, loss i ω - R) := hmul
        _ = ∑ i : Fin n_v, loss i ω - (n_v : ℝ) * R := by field_simp
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn_pos.le)
      calc
        t = (n_v : ℝ)⁻¹ * ((n_v : ℝ) * t) := by field_simp
        _ ≤ (n_v : ℝ)⁻¹ * (∑ i : Fin n_v, loss i ω - (n_v : ℝ) * R) := hmul
        _ = (1 / (n_v : ℝ)) * ∑ i : Fin n_v, loss i ω - R := by field_simp
  have hhoeff :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_indep
      (s := Finset.univ) (c := fun _ ↦ c) hX_subG (ε := (n_v : ℝ) * t) (by positivity)
  have hexp_eq :
      -((n_v : ℝ) * t) ^ 2 / (2 * ∑ _i ∈ (Finset.univ : Finset (Fin n_v)), (c : ℝ)) =
        -2 * (n_v : ℝ) * t ^ 2 / B ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc_real]
    field_simp
  rw [hevent]
  refine hhoeff.trans_eq ?_
  simp only [NNReal.coe_sum, hexp_eq]

/-- Two-sided Hoeffding concentration bound for the empirical validation risk
$\hat R = \frac{1}{n_v} \sum_{i=1}^{n_v} \ell_i$ of $n_v$ independent validation losses
taking values almost surely in $[0, B]$ with common expectation $R$. -/
theorem measureReal_abs_empiricalRisk_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {n_v : ℕ} (hn_v : 0 < n_v) {B : ℝ} (hB : 0 < B)
    (loss : Fin n_v → Ω → ℝ) (h_meas : ∀ i, AEMeasurable (loss i) P)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, loss i ω ∈ Set.Icc 0 B)
    (h_indep : iIndepFun loss P)
    (R : ℝ) (h_mean : ∀ i, ∫ ω, loss i ω ∂P = R)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |empiricalRisk (fun i ↦ loss i ω) - R|} ≤
      2 * Real.exp (-2 * (n_v : ℝ) * t ^ 2 / B ^ 2) := by
  have hn_pos : 0 < (n_v : ℝ) := Nat.cast_pos.mpr hn_v
  have hn_ne : (n_v : ℝ) ≠ 0 := hn_pos.ne'
  have hupper :
      P.real {ω | t ≤ empiricalRisk (fun i ↦ loss i ω) - R} ≤
        Real.exp (-2 * (n_v : ℝ) * t ^ 2 / B ^ 2) :=
    measureReal_empiricalRisk_sub_ge_le P hn_v hB loss h_meas h_bound h_indep R h_mean ht
  let loss' : Fin n_v → Ω → ℝ := fun i ω ↦ B - loss i ω
  have h_meas' : ∀ i, AEMeasurable (loss' i) P := fun i ↦ (h_meas i).const_sub B
  have h_bound' : ∀ i, ∀ᵐ ω ∂P, loss' i ω ∈ Set.Icc 0 B := by
    intro i
    filter_upwards [h_bound i] with ω hω
    exact ⟨by linarith [hω.2], by linarith [hω.1]⟩
  have h_indep' : iIndepFun loss' P :=
    h_indep.comp₀ (fun _ x ↦ B - x) h_meas (fun _ ↦ by fun_prop)
  have h_mean' : ∀ i, ∫ ω, loss' i ω ∂P = B - R := by
    intro i
    have hint : Integrable (loss i) P := Integrable.of_mem_Icc 0 B (h_meas i) (h_bound i)
    dsimp [loss']
    rw [integral_sub (integrable_const B) hint, integral_const, h_mean i]
    simp
  have hlower_raw :
      P.real {ω | t ≤ empiricalRisk (fun i ↦ loss' i ω) - (B - R)} ≤
        Real.exp (-2 * (n_v : ℝ) * t ^ 2 / B ^ 2) :=
    measureReal_empiricalRisk_sub_ge_le P hn_v hB loss' h_meas' h_bound' h_indep' (B - R)
      h_mean' ht
  have hlower_eq :
      {ω | t ≤ empiricalRisk (fun i ↦ loss' i ω) - (B - R)} =
        {ω | t ≤ R - empiricalRisk (fun i ↦ loss i ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, empiricalRisk_def, loss', Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiff :
        (1 / (n_v : ℝ)) * ((n_v : ℝ) * B - ∑ i : Fin n_v, loss i ω) - (B - R) =
          R - (1 / (n_v : ℝ)) * ∑ i : Fin n_v, loss i ω := by
      field_simp
      ring
    rw [hdiff]
  have hlower :
      P.real {ω | t ≤ R - empiricalRisk (fun i ↦ loss i ω)} ≤
        Real.exp (-2 * (n_v : ℝ) * t ^ 2 / B ^ 2) := by
    rwa [← hlower_eq]
  have hsub :
      {ω | t < |empiricalRisk (fun i ↦ loss i ω) - R|} ⊆
        {ω | t ≤ empiricalRisk (fun i ↦ loss i ω) - R} ∪
          {ω | t ≤ R - empiricalRisk (fun i ↦ loss i ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω.le with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  calc
    P.real {ω | t < |empiricalRisk (fun i ↦ loss i ω) - R|}
      ≤ P.real ({ω | t ≤ empiricalRisk (fun i ↦ loss i ω) - R} ∪
          {ω | t ≤ R - empiricalRisk (fun i ↦ loss i ω)}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ empiricalRisk (fun i ↦ loss i ω) - R} +
          P.real {ω | t ≤ R - empiricalRisk (fun i ↦ loss i ω)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (n_v : ℝ) * t ^ 2 / B ^ 2) +
          Real.exp (-2 * (n_v : ℝ) * t ^ 2 / B ^ 2) :=
        add_le_add hupper hlower
    _ = 2 * Real.exp (-2 * (n_v : ℝ) * t ^ 2 / B ^ 2) := by ring

end HoeffdingDeviation

section PropositionSelect

/-- **Selection is safe.**
Let $\hat u_1, \dots, \hat u_J$ be $J \ge 1$ candidate models evaluated on $n_v > 0$ independent
validation points with loss values almost surely in $[0, B]$ ($B \ge 0$) and expected risks
$R(\hat u_j) = \mathbb{E}[L_{j,i}]$. For any empirical risk minimizer
$\hat j(\omega) \in \arg\min_{j} \hat R_j(\omega)$ and confidence parameter $\eta \in (0, 1]$,
with probability at least $1 - \eta$,
$$R(\hat u_{\hat j}) \le \min_{1 \le j \le J} R(\hat u_j) +
B \sqrt{\frac{2 \log(2J / \eta)}{n_v}}.$$ -/
theorem prop_select {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {J n_v : ℕ} (hJ : 1 ≤ J) (hn_v : 0 < n_v)
    {B eta : ℝ} (hB : 0 ≤ B) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (L : Fin J → Fin n_v → Ω → ℝ) (R : Fin J → ℝ)
    (h_indep : ∀ j, iIndepFun (fun i ↦ L j i) P)
    (h_meas : ∀ j i, Measurable (L j i))
    (h_bound : ∀ j i, ∀ᵐ ω ∂P, L j i ω ∈ Set.Icc 0 B)
    (h_mean : ∀ j i, ∫ ω, L j i ω ∂P = R j)
    (j_hat : Ω → Fin J)
    (h_min : ∀ ω j, empiricalRisk (fun i ↦ L (j_hat ω) i ω) ≤ empiricalRisk (fun i ↦ L j i ω)) :
    1 - eta ≤
      P.real {ω | R (j_hat ω) ≤
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ R +
          selectionSlack J B eta n_v} := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hR_zero : ∀ j : Fin J, R j = 0 := by
      intro j
      let i0 : Fin n_v := ⟨0, hn_v⟩
      have hae0 : L j i0 =ᵐ[P] 0 := by
        filter_upwards [h_bound j i0] with ω hω
        exact le_antisymm hω.2 hω.1
      rw [← h_mean j i0, integral_congr_ae hae0]
      simp
    have huniv :
        {ω | R (j_hat ω) ≤
          Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ R +
            selectionSlack J 0 eta n_v} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, selectionSlack_def, zero_mul, add_zero]
      rw [hR_zero (j_hat ω)]
      refine Finset.le_inf' _ _ fun j _ ↦ ?_
      rw [hR_zero j]
    rw [huniv, probReal_univ]
    linarith
  · have hJ_pos : 0 < (J : ℝ) := Nat.cast_pos.mpr (by omega)
    have hJ_ne : (J : ℝ) ≠ 0 := hJ_pos.ne'
    have hJ_ge_one : (1 : ℝ) ≤ (J : ℝ) := Nat.one_le_cast.mpr hJ
    have hn_pos : 0 < (n_v : ℝ) := Nat.cast_pos.mpr hn_v
    have hn_ne : (n_v : ℝ) ≠ 0 := hn_pos.ne'
    have hB_ne : B ≠ 0 := hB_pos.ne'
    have harg_ge_two : 2 ≤ 2 * (J : ℝ) / eta := by
      rw [le_div_iff₀ heta0]
      nlinarith
    have harg_pos : 0 < 2 * (J : ℝ) / eta := by linarith
    have hlog_nonneg : 0 ≤ Real.log (2 * (J : ℝ) / eta) := Real.log_nonneg (by linarith)
    let u : ℝ := Real.log (2 * (J : ℝ) / eta) / (2 * (n_v : ℝ))
    have hu_nonneg : 0 ≤ u := div_nonneg hlog_nonneg (by positivity)
    let t : ℝ := B * Real.sqrt u
    have ht_nonneg : 0 ≤ t := mul_nonneg hB_pos.le (Real.sqrt_nonneg _)
    have htwo_t : 2 * t = selectionSlack J B eta n_v := by
      rw [selectionSlack_def]
      have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have harg_eq : 4 * u = 2 * Real.log (2 * (J : ℝ) / eta) / (n_v : ℝ) := by
        dsimp [u]
        field_simp
        ring
      calc
        2 * t = B * (Real.sqrt 4 * Real.sqrt u) := by
          dsimp [t]
          rw [← hsqrt4]
          ring
        _ = B * Real.sqrt (4 * u) := by
          rw [← Real.sqrt_mul (by norm_num)]
        _ = B * Real.sqrt (2 * Real.log (2 * (J : ℝ) / eta) / (n_v : ℝ)) := by
          rw [harg_eq]
    have hexp_bound : 2 * Real.exp (-2 * (n_v : ℝ) * t ^ 2 / B ^ 2) = eta / (J : ℝ) := by
      have ht_sq : t ^ 2 = B ^ 2 * u := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt hu_nonneg]
      have hexp_arg : -2 * (n_v : ℝ) * t ^ 2 / B ^ 2 = -Real.log (2 * (J : ℝ) / eta) := by
        rw [ht_sq]
        dsimp [u]
        field_simp
      rw [hexp_arg, Real.exp_neg, Real.exp_log harg_pos]
      field_simp
    let bad : Fin J → Set Ω :=
      fun j ↦ {ω | t < |empiricalRisk (fun i ↦ L j i ω) - R j|}
    let good : Set Ω :=
      {ω | ∀ j : Fin J, |empiricalRisk (fun i ↦ L j i ω) - R j| ≤ t}
    have hbad_le : ∀ j : Fin J, P.real (bad j) ≤ eta / (J : ℝ) := by
      intro j
      exact (measureReal_abs_empiricalRisk_sub_ge_le P hn_v hB_pos
        (fun i ↦ L j i) (fun i ↦ (h_meas j i).aemeasurable)
        (fun i ↦ h_bound j i) (h_indep j) (R j) (fun i ↦ h_mean j i) ht_nonneg).trans_eq
        hexp_bound
    have hcompl_eq : goodᶜ = ⋃ j : Fin J, bad j := by
      ext ω
      simp [good, bad]
    have hcompl_le : P.real goodᶜ ≤ eta := by
      rw [hcompl_eq]
      calc
        P.real (⋃ j : Fin J, bad j)
          ≤ ∑ j : Fin J, P.real (bad j) := measureReal_iUnion_fintype_le bad
        _ ≤ ∑ _j : Fin J, (eta / (J : ℝ)) := Finset.sum_le_sum fun j _ ↦ hbad_le j
        _ = (J : ℝ) * (eta / (J : ℝ)) := by
          simp [nsmul_eq_mul]
        _ = eta := by field_simp
    have hgood_meas : MeasurableSet good := by
      have heq :
          good = ⋂ j : Fin J, {ω | |empiricalRisk (fun i ↦ L j i ω) - R j| ≤ t} := by
        ext ω
        simp [good]
      rw [heq]
      refine MeasurableSet.iInter fun j ↦ ?_
      have h_emp_meas : Measurable (fun ω ↦ empiricalRisk (fun i ↦ L j i ω)) := by
        simp only [empiricalRisk_def]
        exact measurable_const.mul
          (Finset.measurable_fun_sum Finset.univ fun i _ ↦ h_meas j i)
      exact measurableSet_le (continuous_abs.measurable.comp (h_emp_meas.sub measurable_const))
        measurable_const
    have hgood_sub :
        good ⊆ {ω | R (j_hat ω) ≤
          Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ R +
            selectionSlack J B eta n_v} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq]
      have hle_all : ∀ j : Fin J, R (j_hat ω) - selectionSlack J B eta n_v ≤ R j := by
        intro j
        have h1 : R (j_hat ω) - empiricalRisk (fun i ↦ L (j_hat ω) i ω) ≤ t :=
          (abs_sub_le_iff.mp (hω (j_hat ω))).2
        have h2 : empiricalRisk (fun i ↦ L (j_hat ω) i ω) ≤ empiricalRisk (fun i ↦ L j i ω) :=
          h_min ω j
        have h3 : empiricalRisk (fun i ↦ L j i ω) - R j ≤ t :=
          (abs_sub_le_iff.mp (hω j)).1
        linarith
      have hinf := Finset.le_inf' (s := Finset.univ)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (f := R) fun j _ ↦ hle_all j
      linarith
    have hgood_prob : 1 - eta ≤ P.real good := by
      have hcompl := probReal_compl_eq_one_sub (μ := P) hgood_meas
      linarith
    exact hgood_prob.trans (measureReal_mono hgood_sub)

/-- Direct model-selection corollary for $J \ge 1$ fitted candidate models
$\hat u_1, \dots, \hat u_J : X \to Y$ evaluated via a measurable loss on $n_v > 0$ independent
validation points $(X_i, Y_i)$ whose loss values lie almost surely in $[0, B]$.
Any empirical validation-risk minimizer $\hat j$ satisfies
$R(\hat u_{\hat j}) \le \min_j R(\hat u_j) + B \sqrt{2 \log(2J / \eta) / n_v}$
with probability at least $1 - \eta$. -/
theorem prop_select_models {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    {J n_v : ℕ} (hJ : 1 ≤ J) (hn_v : 0 < n_v)
    {B eta : ℝ} (hB : 0 ≤ B) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (u : Fin J → X → Y) (loss : Y → Y → ℝ)
    (z_val : Fin n_v → Ω → X × Y) (R : Fin J → ℝ)
    (hu : ∀ j, Measurable (u j))
    (hloss : Measurable (Function.uncurry loss))
    (hz_meas : ∀ i, Measurable (z_val i))
    (hz_indep : iIndepFun z_val P)
    (h_bound : ∀ j i, ∀ᵐ ω ∂P, loss (u j (z_val i ω).1) (z_val i ω).2 ∈ Set.Icc 0 B)
    (h_mean : ∀ j i, ∫ ω, loss (u j (z_val i ω).1) (z_val i ω).2 ∂P = R j)
    (j_hat : Ω → Fin J)
    (h_min : ∀ ω j,
      empiricalRisk (fun i ↦ loss (u (j_hat ω) (z_val i ω).1) (z_val i ω).2) ≤
        empiricalRisk (fun i ↦ loss (u j (z_val i ω).1) (z_val i ω).2)) :
    1 - eta ≤
      P.real {ω | R (j_hat ω) ≤
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ R +
          selectionSlack J B eta n_v} := by
  let g : Fin J → X × Y → ℝ := fun j p ↦ loss (u j p.1) p.2
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦
    hloss.comp (((hu j).comp measurable_fst).prodMk measurable_snd)
  let L : Fin J → Fin n_v → Ω → ℝ := fun j i ω ↦ g j (z_val i ω)
  have hL_indep : ∀ j, iIndepFun (fun i ↦ L j i) P := fun j ↦
    hz_indep.comp (fun _ ↦ g j) (fun _ ↦ hg_meas j)
  have hL_meas : ∀ j i, Measurable (L j i) := fun j i ↦
    (hg_meas j).comp (hz_meas i)
  exact prop_select P hJ hn_v hB heta0 heta1 L R hL_indep hL_meas h_bound h_mean j_hat h_min

end PropositionSelect

end Papers.arxiv_2602_01176
