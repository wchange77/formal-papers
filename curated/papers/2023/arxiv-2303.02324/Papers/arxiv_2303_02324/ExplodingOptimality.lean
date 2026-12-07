module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Brucks, Taposh Banerjee, Rahul Mishra,
   "Modeling and Quickest Detection of a Rapidly Approaching Object", arXiv:2303.02324 (v1),
   https://arxiv.org/abs/2303.02324v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02324.CantelliSLLN
public import Papers.arxiv_2303_02324.ChangePointLowerBound
public import Papers.arxiv_2303_02324.ChangePointUpperBound
public import Papers.arxiv_2303_02324.ExplodingFalseAlarm
public import Papers.arxiv_2303_02324.ExplodingStochasticDominance

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ConditionalExpectation

/-!
# Asymptotic Optimality of the EX-CUSUM Algorithm (Section 5.5)

Formalization of Section 5.5 of Brucks, Banerjee, and Mishra (`arXiv:2303.02324v1`), bridging
the exploding change-point model to the change-point-dependent likelihood framework and proving
asymptotic minimax optimality of EX-CUSUM for both Lorden's and Pollak's formulations:

- `IsExplodingChangePointModel.isChangePointLikelihoodModel`: bridge from
  `IsExplodingChangePointModel` to `IsChangePointLikelihoodModel` with `L i k ω =
  f (i - k) (X i ω) / g (X i ω)`.
- `thm_exCusum_asymptotic_optimality` and `thm_exCusum_asymptotic_optimality_of_density`:
  finite-ARL guarantee `E_∞[τ_{ec}(log γ)] ≥ γ`, upper bound `≤ ((1 + ε) log γ) / I`, and
  asymptotic minimax optimality against all stopping times with `E_∞[τ] ≥ γ` under both Lorden's
  and Pollak's criteria.

## Main declarations

- `Papers.arxiv_2303_02324.IsExplodingChangePointModel.isChangePointLikelihoodModel`
- `Papers.arxiv_2303_02324.thm_exCusum_asymptotic_optimality`
- `Papers.arxiv_2303_02324.thm_exCusum_asymptotic_optimality_of_density`

## Source correspondence

- `SQA_exploding_qcd.tex` Section 5.5 (lines 581–593): asymptotic optimality of EX-CUSUM.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_02324

section Theorem5_7

private lemma measurable_of_obsFiltration_fin {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n ≥ 1, Measurable (X n)) (n : ℕ) {B : Set Ω}
    (hB : MeasurableSet[obsFiltration X hX_meas n] B) :
    ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧
      (fun ω (j : Fin n) ↦ X (1 + j.1) ω) ⁻¹' S = B := by
  have hm_le : obsFiltration X hX_meas n ≤
      MeasurableSpace.comap (fun ω (j : Fin n) ↦ X (1 + j.1) ω) inferInstance := by
    rw [obsFiltration_apply]
    refine iSup_le fun r ↦ iSup_le fun hr ↦ ?_
    obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
    rw [show X r = (fun v : Fin n → ℝ ↦ v ⟨r - 1, by omega⟩) ∘
        (fun ω (j : Fin n) ↦ X (1 + j.1) ω) by
      ext ω; simp [Nat.add_sub_cancel' hr1], ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  exact hm_le B hB

private lemma setLIntegral_prod_measure_pi {n : ℕ} {ρ : Fin n → Measure ℝ}
    [∀ j, IsProbabilityMeasure (ρ j)] {q : Fin n → ℝ → ℝ}
    (hq_nn : ∀ j x, 0 ≤ q j x) (hq_int : ∀ j, Integrable (q j) (ρ j))
    (s : Fin n → Set ℝ) (hs : ∀ j, MeasurableSet (s j)) :
    (Measure.pi ρ).withDensity (fun v ↦ ENNReal.ofReal (∏ j : Fin n, q j (v j)))
        (Set.univ.pi s) =
      ∏ j : Fin n, ((ρ j).withDensity (fun x ↦ ENNReal.ofReal (q j x))) (s j) := by
  have hprod_ind : (Set.univ.pi s).indicator (fun v : Fin n → ℝ ↦ ∏ j : Fin n, q j (v j)) =
      fun v ↦ ∏ j : Fin n, (s j).indicator (q j) (v j) := by
    ext v
    by_cases hv : v ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hv]
      exact Finset.prod_congr rfl fun j _ ↦ (Set.indicator_of_mem (hv j (mem_univ j)) _).symm
    · rw [Set.indicator_of_notMem hv]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hv
      obtain ⟨j₀, hj₀⟩ := hv
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm
  have h_int : Integrable (fun v : Fin n → ℝ ↦ ∏ j : Fin n, (s j).indicator (q j) (v j))
      (Measure.pi ρ) :=
    Integrable.fin_nat_prod fun j ↦ (hq_int j).indicator (hs j)
  have h_nn : 0 ≤ fun v : Fin n → ℝ ↦ ∏ j : Fin n, (s j).indicator (q j) (v j) := fun v ↦
    Finset.prod_nonneg fun j _ ↦ Set.indicator_nonneg (fun x _ ↦ hq_nn j x) (v j)
  have h_lhs : (Measure.pi ρ).withDensity
      (fun v ↦ ENNReal.ofReal (∏ j : Fin n, q j (v j))) (Set.univ.pi s) =
      ENNReal.ofReal
        (∫ v : Fin n → ℝ, ∏ j : Fin n, (s j).indicator (q j) (v j) ∂Measure.pi ρ) := by
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ofReal_integral_eq_lintegral_ofReal h_int (Eventually.of_forall h_nn),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    congr 1 with v
    have hv_eq := congrFun hprod_ind v
    by_cases hv : v ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hv, ← hv_eq, Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem hv, ← hv_eq, Set.indicator_of_notMem hv, ENNReal.ofReal_zero]
  have h_fub : ∫ v : Fin n → ℝ, ∏ j : Fin n, (s j).indicator (q j) (v j) ∂Measure.pi ρ =
      ∏ j : Fin n, ∫ x : ℝ, (s j).indicator (q j) x ∂(ρ j) :=
    integral_fin_nat_prod_eq_prod (fun j x ↦ (s j).indicator (q j) x)
  rw [h_lhs, h_fub, ENNReal.ofReal_prod_of_nonneg fun j _ ↦
    integral_nonneg fun x ↦ Set.indicator_nonneg (fun y _ ↦ hq_nn j y) x]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [withDensity_apply _ (hs j),
    ofReal_integral_eq_lintegral_ofReal ((hq_int j).indicator (hs j))
      (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun y _ ↦ hq_nn j y) x),
    ← lintegral_indicator (hs j)]
  congr 1 with x
  by_cases hx : x ∈ s j <;> simp [hx]

/-- Every exploding change-point model induces a change-point-dependent likelihood model
on `obsFiltration X hmodel.measurable_X` with one-step likelihood ratios
`L i k ω = f (i - k) (X i ω) / g (X i ω)`. -/
theorem IsExplodingChangePointModel.isChangePointLikelihoodModel {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hmodel : IsExplodingChangePointModel P_inf P_nu μ X g f) :
    IsChangePointLikelihoodModel P_inf P_nu (obsFiltration X hmodel.measurable_X)
      (fun i k ω ↦ f (i - k) (X i ω) / g (X i ω)) := by
  obtain ⟨hP_inf, hP_nu_prob, hX_meas, hmlr0, hmlr_f, hinf_ind, hinf_law,
    hnu_ind, hpre, hpost⟩ := isExplodingChangePointModel_iff.mp hmodel
  let ℱ := obsFiltration X hmodel.measurable_X
  let L : ℕ → ℕ → Ω → ℝ := fun i k ω ↦ f (i - k) (X i ω) / g (X i ω)
  have hmlr_all : ∀ m : ℕ, MLRDominates μ g (f m) := hmodel.mlr_g_f
  have hg_meas : Measurable g := hmlr0.measurable_left
  have hg_pos : ∀ x, 0 < g x := hmlr0.pos_left
  have hf_meas : ∀ m, Measurable (f m) := fun m ↦ (hmlr_f m).measurable_left
  have hf_pos : ∀ m x, 0 < f m x := fun m x ↦ (hmlr_f m).pos_left x
  have hL_meas : ∀ k ≥ 1, ∀ i ≥ k, StronglyMeasurable[ℱ i] (L i k) := fun k hk i hi ↦ by
    have hXi : Measurable[ℱ i] (X i) :=
      measurable_obsFiltration_of_mem_Icc hmodel.measurable_X (hk.trans hi) le_rfl
    let _ : MeasurableSpace Ω := ℱ i
    exact (((hf_meas (i - k)).comp hXi).div (hg_meas.comp hXi)).stronglyMeasurable
  have hL_pos : ∀ k ≥ 1, ∀ i ≥ k, ∀ ω, 0 < L i k ω :=
    fun k _ i _ ω ↦ div_pos (hf_pos _ _) (hg_pos _)
  have hpre_law : ∀ ν ≥ 1, ∀ n < ν, ∀ A, MeasurableSet[ℱ n] A → P_nu ν A = P_inf A := by
    intro ν hν n hn A hA
    obtain ⟨S, hS, rfl⟩ := measurable_of_obsFiltration_fin hmodel.measurable_X n hA
    let _ : IsProbabilityMeasure (P_nu ν) := hP_nu_prob ν hν
    let Φ : Ω → (Fin n → ℝ) := fun ω (j : Fin n) ↦ X (1 + j.1) ω
    have hΦ_meas : Measurable Φ := measurable_pi_iff.2 fun j ↦ hX_meas (1 + j.1) (by omega)
    have hmap_eq : (P_nu ν).map Φ = P_inf.map Φ := by
      rw [map_block_eq_pi hX_meas (hnu_ind ν hν) le_rfl n,
        map_block_eq_pi hX_meas hinf_ind le_rfl n]
      congr 2 with j
      rw [hpre ν hν (1 + j.1) (by omega) (by omega), hinf_law (1 + j.1) (by omega)]
    rw [← Measure.map_apply hΦ_meas hS, ← Measure.map_apply hΦ_meas hS, hmap_eq]
  have hcom_law : ∀ ν ≥ 1, ∀ n ≥ ν, ∀ A, MeasurableSet[ℱ n] A →
      P_nu ν A = ∫⁻ ω in A, ENNReal.ofReal (∏ i ∈ Finset.Icc ν n, L i ν ω) ∂P_inf := by
    intro ν hν n hn A hA
    obtain ⟨S, hS, rfl⟩ := measurable_of_obsFiltration_fin hmodel.measurable_X n hA
    let _ : IsProbabilityMeasure (P_nu ν) := hP_nu_prob ν hν
    let Φ : Ω → (Fin n → ℝ) := fun ω (j : Fin n) ↦ X (1 + j.1) ω
    have hΦ_meas : Measurable Φ := measurable_pi_iff.2 fun j ↦ hX_meas (1 + j.1) (by omega)
    let ρ : Fin n → Measure ℝ := fun j ↦ P_inf.map (X (1 + j.1))
    have hρ_prob : ∀ j : Fin n, IsProbabilityMeasure (ρ j) := fun j ↦
      (Measure.isProbabilityMeasure_map_iff (hX_meas (1 + j.1) (by omega)).aemeasurable).2
        inferInstance
    let q : Fin n → ℝ → ℝ := fun j x ↦
      if ν ≤ j.1 + 1 then f (j.1 + 1 - ν) x / g x else 1
    have hq_meas : ∀ j, Measurable (q j) := fun j ↦ by
      dsimp only [q]; split_ifs
      · exact (hf_meas _).div hg_meas
      · exact measurable_const
    have hq_nn : ∀ j x, 0 ≤ q j x := fun j x ↦ by
      dsimp only [q]; split_ifs
      · exact div_nonneg (hf_pos _ _).le (hg_pos _).le
      · exact zero_le_one
    have hq_int : ∀ j, Integrable (q j) (ρ j) := fun j ↦ by
      dsimp only [q]; split_ifs with hle
      · have hint := (integrable_and_integral_likelihood_eq_one hX_meas hinf_law
          (hmlr_all (j.1 + 1 - ν)) (1 + j.1) (by omega)).1
        exact (integrable_map_measure ((hf_meas _).div hg_meas).aestronglyMeasurable
          (hX_meas (1 + j.1) (by omega)).aemeasurable).mpr hint
      · exact integrable_const 1
    have hρ_wd : ∀ j : Fin n,
        (ρ j).withDensity (fun x ↦ ENNReal.ofReal (q j x)) = (P_nu ν).map (X (1 + j.1)) := by
      intro j
      dsimp only [ρ, q]; split_ifs with hle
      · rw [hinf_law (1 + j.1) (by omega), hpost ν hν (1 + j.1) (by omega) (by omega),
          ← withDensity_mul _ hg_meas.ennreal_ofReal
            (show Measurable (fun x ↦ ENNReal.ofReal (f (j.1 + 1 - ν) x / g x)) from
              ((hf_meas _).div hg_meas).ennreal_ofReal)]
        congr 1; ext x
        rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hg_pos x).le, mul_div_cancel₀ _ (hg_pos x).ne',
          show 1 + j.1 - ν = j.1 + 1 - ν by omega]
      · rw [ENNReal.ofReal_one, show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one,
          hinf_law (1 + j.1) (by omega), hpre ν hν (1 + j.1) (by omega) (by omega)]
    have hmap_eq : (P_nu ν).map Φ =
        (P_inf.map Φ).withDensity (fun v ↦ ENNReal.ofReal (∏ j : Fin n, q j (v j))) := by
      rw [map_block_eq_pi hX_meas (hnu_ind ν hν) le_rfl n,
        map_block_eq_pi hX_meas hinf_ind le_rfl n]
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [setLIntegral_prod_measure_pi hq_nn hq_int s hs]
      exact Finset.prod_congr rfl fun j _ ↦ (hρ_wd j).symm ▸ rfl
    have hprod_meas : Measurable (fun v : Fin n → ℝ ↦
        ENNReal.ofReal (∏ j : Fin n, q j (v j))) :=
      (Finset.measurable_fun_prod _ fun j _ ↦
        (hq_meas j).comp (measurable_pi_apply j)).ennreal_ofReal
    have hprod_eq (ω : Ω) : (∏ j : Fin n, q j (Φ ω j)) = ∏ i ∈ Finset.Icc ν n, L i ν ω := by
      have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
        (fun j ↦ ν ≤ j.1 + 1) (fun j ↦ q j (Φ ω j))
      have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ ν ≤ j.1 + 1), q j (Φ ω j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          dsimp only [q]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hj).2
      rw [← hsplit, h1, mul_one]
      refine Finset.prod_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        exact Finset.mem_Icc.mpr ⟨hj', by omega⟩
      · intro j₁ _ j₂ _ h; ext; omega
      · intro i hi
        obtain ⟨hiν, hin⟩ := Finset.mem_Icc.mp hi
        refine ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only; omega
        · dsimp only; omega
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        dsimp only [q, Φ, L]
        rw [show (if ν ≤ j.1 + 1 then f (j.1 + 1 - ν) (X (1 + j.1) ω) / g (X (1 + j.1) ω)
          else 1) = f (j.1 + 1 - ν) (X (1 + j.1) ω) / g (X (1 + j.1) ω) from
          ite_eq_left_iff.mpr fun h ↦ absurd hj' h, show 1 + j.1 = j.1 + 1 by omega]
    rw [← Measure.map_apply hΦ_meas hS, hmap_eq, withDensity_apply _ hS,
      ← lintegral_indicator hS, lintegral_map (hprod_meas.indicator hS) hΦ_meas,
      ← lintegral_indicator (hΦ_meas hS)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : Φ ω ∈ S <;> simp [Set.mem_preimage, hω, hprod_eq ω]
  have hL_int : ∀ k ≥ 1, ∀ i ≥ k, Integrable (L i k) P_inf := fun k hk i hi ↦
    (integrable_and_integral_likelihood_eq_one hX_meas hinf_law (hmlr_all (i - k)) i
      (hk.trans hi)).1
  have hL_cond : ∀ k ≥ 1, ∀ i ≥ k, P_inf[L i k | ℱ (i - 1)] =ᵐ[P_inf] 1 := by
    intro k hk i hi
    have hmean : ∫ ω, L i k ω ∂P_inf = 1 :=
      (integrable_and_integral_likelihood_eq_one hX_meas hinf_law (hmlr_all (i - k)) i
        (hk.trans hi)).2
    have hblock := indepFun_obsFiltration_block hX_meas hinf_ind (by omega : i - 1 < i) (L := 1)
    let φ₁ : (Fin 1 → ℝ) → ℝ := fun v ↦ f (i - k) (v 0) / g (v 0)
    have hφ₁ : Measurable φ₁ :=
      ((hf_meas (i - k)).comp (measurable_pi_apply 0)).div (hg_meas.comp (measurable_pi_apply 0))
    have hL_eq : L i k = φ₁ ∘ fun ω (_ : Fin 1) ↦ X i ω := by
      ext ω; simp [φ₁, L]
    have hblock' : IndepFun (fun ω (j : Finset.range (i - 1)) ↦ X (j.1 + 1) ω) (L i k) P_inf := by
      rw [hL_eq]
      exact (hblock.congr (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun ω ↦ by ext j; fin_cases j; simp)).comp measurable_id hφ₁
    have hm_sub : ℱ (i - 1) ≤
        MeasurableSpace.comap (fun ω (j : Finset.range (i - 1)) ↦ X (j.1 + 1) ω) inferInstance := by
      rw [obsFiltration_apply]
      refine iSup_le fun r ↦ iSup_le fun hr ↦ ?_
      obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
      rw [show X r = (fun v : Finset.range (i - 1) → ℝ ↦
            v ⟨r - 1, Finset.mem_range.mpr (by omega)⟩) ∘
          (fun ω (j : Finset.range (i - 1)) ↦ X (j.1 + 1) ω) by
        ext ω; simp [Nat.sub_add_cancel hr1], ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    have hindep : Indep (MeasurableSpace.comap (L i k) inferInstance) (ℱ (i - 1)) P_inf :=
      indep_of_indep_of_le ((IndepFun_iff_Indep _ _ _).1 hblock'.symm) le_rfl hm_sub
    have hL_le : MeasurableSpace.comap (L i k) inferInstance ≤ ‹MeasurableSpace Ω› :=
      ((hL_meas k hk i hi).mono (ℱ.le i)).measurable.comap_le
    have hce := condExp_indep_eq hL_le (ℱ.le (i - 1)) (comap_measurable (L i k)).stronglyMeasurable
      hindep
    filter_upwards [hce] with ω hω
    simpa [hmean] using hω
  have hL_prod_int : ∀ k ≥ 1, ∀ i > k,
      Integrable (fun ω ↦ ∏ j ∈ Finset.Icc k (i - 1), L j k ω) P_inf := by
    intro k hk i hi
    have hmeas_prod : Measurable (fun ω ↦ ∏ j ∈ Finset.Icc k (i - 1), L j k ω) :=
      Finset.measurable_fun_prod _ fun j hj ↦
        ((hL_meas k hk j (Finset.mem_Icc.mp hj).1).mono (ℱ.le j)).measurable
    have hlint := hcom_law k hk (i - 1) (by omega) Set.univ MeasurableSet.univ
    have h1 : P_nu k Set.univ = 1 := @measure_univ _ _ _ (hP_nu_prob k hk)
    rw [h1, setLIntegral_univ] at hlint
    refine ⟨hmeas_prod.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ Finset.prod_nonneg fun j hj ↦
        (hL_pos k hk j (Finset.mem_Icc.mp hj).1 ω).le)).mpr ?_⟩
    rw [← hlint]
    exact ENNReal.one_lt_top
  rw [isChangePointLikelihoodModel_iff]
  exact ⟨hP_inf, hP_nu_prob, hL_meas, hL_pos, hpre_law, hcom_law, hL_int, hL_cond, hL_prod_int⟩

/-- **Theorem 5.7** (Asymptotic Optimality of EX-CUSUM): under fourth-moment integrability,
uniformly bounded fourth central moments, and Cesàro convergence of `D(f_{k-1} ‖ g)` to
`I > 0`, the EX-CUSUM procedure `τ_{ec}(log γ)` satisfies `E_∞[τ_{ec}(log γ)] ≥ γ` and achieves
the universal `(log γ) / I` asymptotic lower bound in both Lorden's and Pollak's minimax
change-point formulations. -/
theorem thm_exCusum_asymptotic_optimality {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hmodel : IsExplodingChangePointModel P_inf P_nu μ X g f)
    {C : ℝ}
    (hmem : ∀ k ≥ 1, MemLp (fun ω ↦ Real.log (f (k - 1) (X k ω) / g (X k ω))) 4 (P_nu 1))
    (hbound : ∀ k ≥ 1,
      ∫ ω, (Real.log (f (k - 1) (X k ω) / g (X k ω)) -
        InformationTheory.densityKLDiv μ (f (k - 1)) g) ^ 4 ∂P_nu 1 ≤ C)
    {I : ℝ} (hI_pos : 0 < I)
    (hkl_conv : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
      ∑ k ∈ Finset.Icc 1 n, InformationTheory.densityKLDiv μ (f (k - 1)) g) atTop (nhds I)) :
    let ℱ := obsFiltration X hmodel.measurable_X
    let τ_ec := fun γ : ℝ ↦ exCusumStoppingTime g f X (Real.log γ)
    (∀ γ : ℝ, IsStoppingTime ℱ (τ_ec γ) ∧ ENNReal.ofReal γ ≤ arlFalseAlarm P_inf (τ_ec γ)) ∧
    (∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀,
      pollakWorstCaseDelay P_nu (τ_ec γ) ≤ lordenWorstCaseDelay P_nu ℱ (τ_ec γ) ∧
      lordenWorstCaseDelay P_nu ℱ (τ_ec γ) ≤ ENNReal.ofReal ((1 + ε) * Real.log γ / I) ∧
      pollakWorstCaseDelay P_nu (τ_ec γ) ≤ ENNReal.ofReal ((1 + ε) * Real.log γ / I)) ∧
    (∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀, ∀ τ : Ω → WithTop ℕ,
      IsStoppingTime ℱ τ → ENNReal.ofReal γ ≤ arlFalseAlarm P_inf τ →
        ENNReal.ofReal ((1 - ε) * Real.log γ / I) ≤ pollakWorstCaseDelay P_nu τ ∧
        ENNReal.ofReal ((1 - ε) * Real.log γ / I) ≤ lordenWorstCaseDelay P_nu ℱ τ ∧
        pollakWorstCaseDelay P_nu (τ_ec γ) ≤
          ENNReal.ofReal (1 + ε) * pollakWorstCaseDelay P_nu τ ∧
        lordenWorstCaseDelay P_nu ℱ (τ_ec γ) ≤
          ENNReal.ofReal (1 + ε) * lordenWorstCaseDelay P_nu ℱ τ) := by
  intro ℱ τ_ec
  have has_conv := thm_KLDiverConv hmodel hmem hbound hkl_conv
  have hg_meas : Measurable g := hmodel.mlr_g_f0.measurable_left
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ (hmodel.mlr_succ k).measurable_left
  have hstop : ∀ γ : ℝ, IsStoppingTime ℱ (τ_ec γ) := fun γ ↦
    isStoppingTime_exCusumStoppingTime hg_meas hf_meas hmodel.measurable_X (Real.log γ)
  have hfar : ∀ γ : ℝ, ENNReal.ofReal γ ≤ arlFalseAlarm P_inf (τ_ec γ) := thm_FAR hmodel
  have hcp := hmodel.isChangePointLikelihoodModel
  have hlb : condLowerBoundCond P_nu ℱ
      (fun i k ω ↦ Real.log (f (i - k) (X i ω) / g (X i ω))) I := by
    rw [condLowerBoundCond_def]
    exact fun δ hδ ↦ thm_simplecondLB hmodel hI_pos has_conv hδ
  have hub : condUpperBoundCond P_nu ℱ
      (fun i k ω ↦ Real.log (f (i - k) (X i ω) / g (X i ω))) I := by
    rw [condUpperBoundCond_def]
    exact fun δ hδ ↦ thm_simplecondUB hmodel has_conv hδ
  have hup_all : ∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀,
      pollakWorstCaseDelay P_nu (τ_ec γ) ≤ lordenWorstCaseDelay P_nu ℱ (τ_ec γ) ∧
      lordenWorstCaseDelay P_nu ℱ (τ_ec γ) ≤ ENNReal.ofReal ((1 + ε) * Real.log γ / I) ∧
      pollakWorstCaseDelay P_nu (τ_ec γ) ≤ ENNReal.ofReal ((1 + ε) * Real.log γ / I) := by
    intro ε hε
    obtain ⟨γ₀, hγ₀, hbd⟩ := thm_modifiedconds_part3_strict hcp hI_pos hub ε hε
    refine ⟨γ₀, hγ₀, fun γ hγ ↦ ?_⟩
    have hτ_eq : τ_ec γ = fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | 1 ≤ n ∧ Real.log γ < modGenCusumStat
          (fun i k ω' ↦ Real.log (f (i - k) (X i ω') / g (X i ω'))) n ω}) :=
      funext (exCusumStoppingTime_eq_strict_modGen g f X (Real.log γ))
    have hple : pollakWorstCaseDelay P_nu (τ_ec γ) ≤ lordenWorstCaseDelay P_nu ℱ (τ_ec γ) :=
      pollakWorstCaseDelay_le_lordenWorstCaseDelay (hstop γ)
    have hlord : lordenWorstCaseDelay P_nu ℱ (τ_ec γ) ≤
        ENNReal.ofReal ((1 + ε) * Real.log γ / I) := hτ_eq ▸ hbd γ hγ
    exact ⟨hple, hlord, hple.trans hlord⟩
  refine ⟨fun γ ↦ ⟨hstop γ, hfar γ⟩, hup_all, fun ε hε ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, hlow_bd⟩ := thm_modifiedconds_part1 hcp hI_pos hlb ε hε
  let ε' : ℝ := ε / (2 + ε)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  have hratio : 1 + ε' = (1 + ε) * (1 - ε') := by
    dsimp only [ε']; field_simp; ring
  obtain ⟨γ₂, hγ₂, hup_bd⟩ := hup_all ε' hε'
  obtain ⟨γ₃, hγ₃, hlow_bd'⟩ := thm_modifiedconds_part1 hcp hI_pos hlb ε' hε'
  refine ⟨max γ₁ (max γ₂ γ₃), lt_of_lt_of_le hγ₁ (le_max_left _ _), fun γ hγ τ hτ hτ_far ↦ ?_⟩
  have hγ1 : γ₁ ≤ γ := (le_max_left _ _).trans hγ
  have hγ2 : γ₂ ≤ γ := ((le_max_left _ _).trans (le_max_right _ _)).trans hγ
  have hγ3 : γ₃ ≤ γ := ((le_max_right _ _).trans (le_max_right _ _)).trans hγ
  obtain ⟨hlp, hll⟩ := hlow_bd γ hγ1 τ hτ hτ_far
  obtain ⟨hlp', hll'⟩ := hlow_bd' γ hγ3 τ hτ hτ_far
  obtain ⟨_, hlord_up, hpoll_up⟩ := hup_bd γ hγ2
  have hprod_eq : ENNReal.ofReal ((1 + ε') * Real.log γ / I) =
      ENNReal.ofReal (1 + ε) * ENNReal.ofReal ((1 - ε') * Real.log γ / I) := by
    rw [← ENNReal.ofReal_mul (by linarith), show (1 + ε) * ((1 - ε') * Real.log γ / I) =
      (1 + ε') * Real.log γ / I by rw [hratio]; ring]
  refine ⟨hlp, hll, ?_, ?_⟩
  · exact hpoll_up.trans (hprod_eq ▸ mul_le_mul_of_nonneg_left hlp' zero_le)
  · exact hlord_up.trans (hprod_eq ▸ mul_le_mul_of_nonneg_left hll' zero_le)

/-- **Theorem 5.7 (density-moment formulation)** (Asymptotic Optimality of EX-CUSUM): states the
fourth-moment integrability and uniform fourth central moment bound directly under the post-change
densities `f k` (`X_{k+1} ~ f k`). -/
theorem thm_exCusum_asymptotic_optimality_of_density {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hmodel : IsExplodingChangePointModel P_inf P_nu μ X g f)
    {C : ℝ}
    (hmem : ∀ k : ℕ, Integrable (fun x ↦ (Real.log (f k x / g x)) ^ 4)
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f k x))))
    (hbound : ∀ k : ℕ, ∫ x, (Real.log (f k x / g x) -
      InformationTheory.densityKLDiv μ (f k) g) ^ 4
      ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f k x))) ≤ C)
    {I : ℝ} (hI_pos : 0 < I)
    (hkl_conv : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
      ∑ k ∈ Finset.Icc 1 n, InformationTheory.densityKLDiv μ (f (k - 1)) g) atTop (nhds I)) :
    let ℱ := obsFiltration X hmodel.measurable_X
    let τ_ec := fun γ : ℝ ↦ exCusumStoppingTime g f X (Real.log γ)
    (∀ γ : ℝ, IsStoppingTime ℱ (τ_ec γ) ∧ ENNReal.ofReal γ ≤ arlFalseAlarm P_inf (τ_ec γ)) ∧
    (∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀,
      pollakWorstCaseDelay P_nu (τ_ec γ) ≤ lordenWorstCaseDelay P_nu ℱ (τ_ec γ) ∧
      lordenWorstCaseDelay P_nu ℱ (τ_ec γ) ≤ ENNReal.ofReal ((1 + ε) * Real.log γ / I) ∧
      pollakWorstCaseDelay P_nu (τ_ec γ) ≤ ENNReal.ofReal ((1 + ε) * Real.log γ / I)) ∧
    (∀ ε > 0, ∃ γ₀ > 1, ∀ γ ≥ γ₀, ∀ τ : Ω → WithTop ℕ,
      IsStoppingTime ℱ τ → ENNReal.ofReal γ ≤ arlFalseAlarm P_inf τ →
        ENNReal.ofReal ((1 - ε) * Real.log γ / I) ≤ pollakWorstCaseDelay P_nu τ ∧
        ENNReal.ofReal ((1 - ε) * Real.log γ / I) ≤ lordenWorstCaseDelay P_nu ℱ τ ∧
        pollakWorstCaseDelay P_nu (τ_ec γ) ≤
          ENNReal.ofReal (1 + ε) * pollakWorstCaseDelay P_nu τ ∧
        lordenWorstCaseDelay P_nu ℱ (τ_ec γ) ≤
          ENNReal.ofReal (1 + ε) * lordenWorstCaseDelay P_nu ℱ τ) := by
  have hmlr_all : ∀ k : ℕ, MLRDominates μ g (f k) := hmodel.mlr_g_f
  obtain ⟨_, hP_nu_prob, hX_meas, hmlr0, _, _, _, _, _, hpost⟩ :=
    isExplodingChangePointModel_iff.mp hmodel
  have hg_meas : Measurable g := hmlr0.measurable_left
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ (hmlr_all k).measurable_right
  have hmem' : ∀ k ≥ 1,
      MemLp (fun ω ↦ Real.log (f (k - 1) (X k ω) / g (X k ω))) 4 (P_nu 1) := by
    intro k hk
    have hq_meas : Measurable (fun x ↦ Real.log (f (k - 1) x / g x)) :=
      Real.measurable_log.comp ((hf_meas (k - 1)).div hg_meas)
    have hpow_int : Integrable (fun ω ↦ (Real.log (f (k - 1) (X k ω) / g (X k ω))) ^ 4)
        (P_nu 1) := by
      refine (integrable_map_measure (hq_meas.pow_const 4).aestronglyMeasurable
        (hX_meas k hk).aemeasurable).mp ?_
      rw [hpost 1 le_rfl k hk hk]
      exact hmem (k - 1)
    refine (integrable_norm_rpow_iff (hq_meas.comp (hX_meas k hk)).aestronglyMeasurable
      (by norm_num) (by norm_num)).mp ?_
    refine hpow_int.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, ENNReal.toReal_ofNat,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (Even.pow_abs (by decide : Even 4) _).symm
  have hbound' : ∀ k ≥ 1,
      ∫ ω, (Real.log (f (k - 1) (X k ω) / g (X k ω)) -
        InformationTheory.densityKLDiv μ (f (k - 1)) g) ^ 4 ∂P_nu 1 ≤ C := by
    intro k hk
    have hq_meas : Measurable (fun x ↦ (Real.log (f (k - 1) x / g x) -
        InformationTheory.densityKLDiv μ (f (k - 1)) g) ^ 4) :=
      ((Real.measurable_log.comp ((hf_meas (k - 1)).div hg_meas)).sub measurable_const).pow_const 4
    rw [← integral_map (hX_meas k hk).aemeasurable hq_meas.aestronglyMeasurable,
      hpost 1 le_rfl k hk hk]
    exact hbound (k - 1)
  exact thm_exCusum_asymptotic_optimality hmodel hmem' hbound' hI_pos hkl_conv

end Theorem5_7

end Papers.arxiv_2303_02324
