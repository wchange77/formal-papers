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

public import Papers.arxiv_2303_02324.Algorithms
public import Papers.arxiv_2303_02324.ExplodingStochasticDominance

import PaperLib.Statistics.Sequential.Ville
import Mathlib.Probability.Independence.Integration

/-!
# False-Alarm Control for EX-CUSUM (Section 5.2, Theorem 5.2)

Formalization of Section 5.2, Theorem 5.2 of Brucks, Banerjee, and Mishra
(`arXiv:2303.02324v1`): setting the EX-CUSUM threshold `A = log γ` ensures `E_∞[τ_{ec}(log γ)] ≥ γ`
via the exploding Shiryaev–Roberts supermartingale `R_n - n` and optional stopping.

## Main declarations

- `Papers.arxiv_2303_02324.integrable_and_integral_likelihood_eq_one`
- `Papers.arxiv_2303_02324.thm_FAR`

## Source correspondence

- `SQA_exploding_qcd.tex` Section 5.2 (lines 411–461): Theorem 5.2.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_02324

section Theorem5_2

private lemma integrable_finset_sum_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (∑ i ∈ s, f i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i) ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_def,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Under `P_inf` with `X_j ~ g` and `MLRDominates μ g h`, the likelihood ratio
`ω ↦ h (X j ω) / g (X j ω)` is `P_inf`-integrable with mean `1`. -/
theorem integrable_and_integral_likelihood_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g h : ℝ → ℝ} (hX_meas : ∀ n ≥ 1, Measurable (X n))
    (hX_law : ∀ n ≥ 1, P_inf.map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (hmlr : MLRDominates μ g h) (j : ℕ) (hj : 1 ≤ j) :
    Integrable (fun ω ↦ h (X j ω) / g (X j ω)) P_inf ∧
      ∫ ω, h (X j ω) / g (X j ω) ∂P_inf = 1 := by
  have : SigmaFinite μ := hmlr.sigmaFinite
  have hh_int : Integrable h μ := hmlr.integrable_right
  obtain ⟨hg_meas, hh_meas, hg_pos, _, _, hh_one, _⟩ := mlrDominates_iff.mp hmlr
  have hmeas_q : Measurable (fun x ↦ h x / g x) := hh_meas.div hg_meas
  have hmul_eq : (fun x ↦ h x / g x * (ENNReal.ofReal (g x)).toReal) = h := by
    ext x; rw [ENNReal.toReal_ofReal (hg_pos x).le, div_mul_cancel₀ _ (hg_pos x).ne']
  have hint_wd : Integrable (fun x ↦ h x / g x) (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
    rw [integrable_withDensity_iff hg_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), hmul_eq]; exact hh_int
  refine ⟨?_, ?_⟩
  · rw [← hX_law j hj] at hint_wd
    exact (integrable_map_measure hmeas_q.aestronglyMeasurable
      (hX_meas j hj).aemeasurable).1 hint_wd
  · rw [← integral_map (hX_meas j hj).aemeasurable hmeas_q.aestronglyMeasurable, hX_law j hj,
      integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hsmul : (fun x ↦ (ENNReal.ofReal (g x)).toReal • (h x / g x)) = h := by
      ext x; rw [smul_eq_mul, mul_comm]; exact congrFun hmul_eq x
    rw [hsmul, hh_one]

private lemma measurable_exShiryaevRobertsProcess {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} (hg : Measurable g) (hf : ∀ k, Measurable (f k))
    {X : ℕ → Ω → ℝ} (hX : ∀ n ≥ 1, Measurable (X n)) (n : ℕ) :
    Measurable[obsFiltration X hX n] (exShiryaevRobertsProcess g f X n) := by
  cases n with
  | zero =>
    rw [show exShiryaevRobertsProcess g f X 0 = fun _ ↦ (0 : ℝ) from
      funext (exShiryaevRobertsProcess_zero g f X)]
    let _ : MeasurableSpace Ω := obsFiltration X hX 0; exact measurable_const
  | succ m =>
    rw [show exShiryaevRobertsProcess g f X (m + 1) = fun ω ↦ ∑ k ∈ Finset.Icc 1 (m + 1),
        ∏ i ∈ Finset.Icc k (m + 1), f (i - k) (X i ω) / g (X i ω) from
      funext (exShiryaevRobertsProcess_succ g f X m)]
    have hXi_all : ∀ k ∈ Finset.Icc 1 (m + 1), ∀ i ∈ Finset.Icc k (m + 1),
        Measurable[obsFiltration X hX (m + 1)] (X i) := fun k hk i hi ↦
      measurable_obsFiltration_of_mem_Icc hX
        ((Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hi).1) (Finset.mem_Icc.mp hi).2
    let _ : MeasurableSpace Ω := obsFiltration X hX (m + 1)
    refine Finset.measurable_fun_sum _ fun k hk ↦ Finset.measurable_fun_prod _ fun i hi ↦ ?_
    have hXi : Measurable (X i) := hXi_all k hk i hi
    exact ((hf (i - k)).comp hXi).div (hg.comp hXi)

private lemma supermartingale_exShiryaevRoberts_sub_nat {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} [IsProbabilityMeasure P_inf] {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hX_meas : ∀ n ≥ 1, Measurable (X n))
    (hX_indep : iIndepFun (fun k : ℕ ↦ X (k + 1)) P_inf)
    (hX_law : ∀ n ≥ 1, P_inf.map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (hmlr0 : MLRDominates μ g (f 0)) (hmlr_f : ∀ n : ℕ, MLRDominates μ (f n) (f (n + 1))) :
    (∀ n, Integrable (exShiryaevRobertsProcess g f X n) P_inf) ∧
      Supermartingale (fun n ω ↦ exShiryaevRobertsProcess g f X n ω - (n : ℝ))
        (obsFiltration X hX_meas) P_inf := by
  have hmlr_all : ∀ k : ℕ, MLRDominates μ g (f k) := fun k ↦ by
    induction k with | zero => exact hmlr0 | succ k ih => exact ih.trans (hmlr_f k)
  have hg_meas : Measurable g := hmlr0.measurable_left
  have hg_pos : ∀ x, 0 < g x := hmlr0.pos_left
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ (hmlr_all k).measurable_right
  have hf_nn : ∀ k x, 0 ≤ f k x := fun k x ↦ (hmlr_all k).nonneg_right x
  have hlik := fun m j hj ↦
    integrable_and_integral_likelihood_eq_one hX_meas hX_law (hmlr_all m) j hj
  have hind_prod_fn : ∀ (n : ℕ) (g₀ : (Finset.range n → ℝ) → ℝ), Measurable g₀ →
      ∀ m : ℕ, IndepFun (g₀ ∘ fun ω (i : Finset.range n) ↦ X (i.1 + 1) ω)
        (fun ω ↦ f m (X (n + 1) ω) / g (X (n + 1) ω)) P_inf := fun n g₀ hg₀ m ↦ by
    have hblock := indepFun_obsFiltration_block hX_meas hX_indep (Nat.lt_succ_self n) (L := 1)
    rw [show (fun ω (j : Fin 1) ↦ X (n + 1 + j.1) ω) = fun ω (_ : Fin 1) ↦ X (n + 1) ω by
      ext ω j; fin_cases j; simp] at hblock
    exact hblock.comp hg₀ (((hf_meas m).div hg_meas).comp (measurable_pi_apply 0))
  let prodFn : ∀ (n k : ℕ), k ∈ Finset.Icc 1 n → (Finset.range n → ℝ) → ℝ := fun n k hk v ↦
    ∏ i ∈ (Finset.Icc k n).attach,
      have hin : i.1 ≤ n := (Finset.mem_Icc.mp i.2).2
      have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp i.2).1
      f (i.1 - k) (v ⟨i.1 - 1, Finset.mem_range.mpr (by omega)⟩) /
        g (v ⟨i.1 - 1, Finset.mem_range.mpr (by omega)⟩)
  have hprodFn_meas : ∀ n k (hk : k ∈ Finset.Icc 1 n), Measurable (prodFn n k hk) := fun n k hk ↦
    Finset.measurable_fun_prod _ fun i _ ↦
      ((hf_meas (i.1 - k)).comp (measurable_pi_apply _)).div
        (hg_meas.comp (measurable_pi_apply _))
  have hprod_eq : ∀ n k (hk : k ∈ Finset.Icc 1 n) ω,
      (∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) =
      (prodFn n k hk ∘ fun ω (i : Finset.range n) ↦ X (i.1 + 1) ω) ω := fun n k hk ω ↦ by
    rw [← Finset.prod_attach (Finset.Icc k n)]; dsimp only [prodFn, Function.comp_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Nat.sub_add_cancel ((Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp i.2).1)]
  have hprod_meas : ∀ n k, k ∈ Finset.Icc 1 n →
      Measurable (fun ω ↦ ∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) := fun n k hk ↦ by
    rw [show (fun ω ↦ ∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) =
      prodFn n k hk ∘ fun ω (i : Finset.range n) ↦ X (i.1 + 1) ω from funext (hprod_eq n k hk)]
    exact (hprodFn_meas n k hk).comp
      (measurable_pi_iff.2 fun i ↦ hX_meas (i.1 + 1) (Nat.succ_pos _))
  have hsucc_pt : ∀ n ω, exShiryaevRobertsProcess g f X (n + 1) ω =
      f 0 (X (n + 1) ω) / g (X (n + 1) ω) +
        ∑ k ∈ Finset.Icc 1 n, (∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) *
          (f (n + 1 - k) (X (n + 1) ω) / g (X (n + 1) ω)) := fun n ω ↦ by
    rw [exShiryaevRobertsProcess_succ, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
      Finset.Icc_self, Finset.prod_singleton, Nat.sub_self, add_comm]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.prod_Icc_succ_top (Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2)]
  have hterm_of_int : ∀ n, Integrable (exShiryaevRobertsProcess g f X n) P_inf →
      ∀ k ∈ Finset.Icc 1 n, Integrable (fun ω ↦
        (∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) *
          (f (n + 1 - k) (X (n + 1) ω) / g (X (n + 1) ω))) P_inf := fun n hn k hk ↦ by
    have hpi : Integrable (fun ω ↦ ∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) P_inf := by
      cases n with | zero => simp at hk | succ m =>
        refine hn.mono' (hprod_meas (m + 1) k hk).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ div_nonneg (hf_nn _ _) (hg_pos _).le)]
        rw [exShiryaevRobertsProcess_succ]
        exact Finset.single_le_sum
          (f := fun j ↦ ∏ i ∈ Finset.Icc j (m + 1), f (i - j) (X i ω) / g (X i ω))
          (fun j _ ↦ Finset.prod_nonneg fun i _ ↦ div_nonneg (hf_nn _ _) (hg_pos _).le) hk
    have hind_k : IndepFun (fun ω ↦ ∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω))
        (fun ω ↦ f (n + 1 - k) (X (n + 1) ω) / g (X (n + 1) ω)) P_inf := by
      rw [show (fun ω ↦ ∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) =
        prodFn n k hk ∘ fun ω (i : Finset.range n) ↦ X (i.1 + 1) ω from funext (hprod_eq n k hk)]
      exact hind_prod_fn n (prodFn n k hk) (hprodFn_meas n k hk) (n + 1 - k)
    exact hind_k.integrable_mul hpi (hlik (n + 1 - k) (n + 1) (Nat.succ_pos n)).1
  have hR_int : ∀ n, Integrable (exShiryaevRobertsProcess g f X n) P_inf := fun n ↦ by
    induction n with
    | zero =>
      rw [show exShiryaevRobertsProcess g f X 0 = fun _ ↦ (0 : ℝ) from
        funext (exShiryaevRobertsProcess_zero g f X)]
      exact integrable_zero _ _ _
    | succ n ih =>
      rw [show exShiryaevRobertsProcess g f X (n + 1) =
        (fun ω ↦ f 0 (X (n + 1) ω) / g (X (n + 1) ω)) + ∑ k ∈ Finset.Icc 1 n, fun ω ↦
          (∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) *
            (f (n + 1 - k) (X (n + 1) ω) / g (X (n + 1) ω)) from by ext ω; rw [hsucc_pt]; simp]
      exact (hlik 0 (n + 1) (Nat.succ_pos n)).1.add
        (integrable_finset_sum_aux _ (hterm_of_int n ih))
  refine ⟨hR_int, supermartingale_of_setIntegral_succ_le
    (fun n ↦ (measurable_exShiryaevRobertsProcess hg_meas hf_meas hX_meas n).stronglyMeasurable.sub
      (@stronglyMeasurable_const _ _ (obsFiltration X hX_meas n) _ _))
    (fun n ↦ (hR_int n).sub (integrable_const _)) fun n s hs ↦ ?_⟩
  have hs_meas : MeasurableSet s := (obsFiltration X hX_meas).le n s hs
  obtain ⟨Ss, hSs, rfl⟩ := measurable_of_obsFiltration hX_meas n hs
  let Φ : Ω → (Finset.range n → ℝ) := fun ω (i : Finset.range n) ↦ X (i.1 + 1) ω
  have hterm0 : ∫ ω in Φ ⁻¹' Ss, f 0 (X (n + 1) ω) / g (X (n + 1) ω) ∂P_inf =
      ∫ _ in Φ ⁻¹' Ss, (1 : ℝ) ∂P_inf := by
    have hind0 := hind_prod_fn n (Ss.indicator (1 : (Finset.range n → ℝ) → ℝ))
      (measurable_const.indicator hSs) 0
    rw [← integral_indicator hs_meas]
    have hmul_eq : (Φ ⁻¹' Ss).indicator (fun ω ↦ f 0 (X (n + 1) ω) / g (X (n + 1) ω)) =
        (Ss.indicator (1 : (Finset.range n → ℝ) → ℝ) ∘ Φ) *
          (fun ω ↦ f 0 (X (n + 1) ω) / g (X (n + 1) ω)) := by
      ext ω; by_cases hω : Φ ω ∈ Ss <;> simp [Φ, indicator, hω]
    have h1_ind : (Ss.indicator (1 : (Finset.range n → ℝ) → ℝ) ∘ Φ) =
        (Φ ⁻¹' Ss).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases hω : Φ ω ∈ Ss <;> simp [Φ, indicator, hω]
    rw [hmul_eq, hind0.integral_mul_eq_mul_integral
      ((measurable_const.indicator hSs).comp
        (measurable_pi_iff.2 fun i ↦ hX_meas (i.1 + 1) (Nat.succ_pos _))).aestronglyMeasurable
      (hlik 0 (n + 1) (Nat.succ_pos n)).1.aestronglyMeasurable,
      (hlik 0 (n + 1) (Nat.succ_pos n)).2, mul_one, h1_ind, integral_indicator hs_meas]
    dsimp only [Φ]; rfl
  have hterms : ∑ k ∈ Finset.Icc 1 n, ∫ ω in Φ ⁻¹' Ss,
      (∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) *
        (f (n + 1 - k) (X (n + 1) ω) / g (X (n + 1) ω)) ∂P_inf =
      ∫ ω in Φ ⁻¹' Ss, exShiryaevRobertsProcess g f X n ω ∂P_inf := by
    have hcongr : ∀ k ∈ Finset.Icc 1 n, ∫ ω in Φ ⁻¹' Ss,
        (∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) *
          (f (n + 1 - k) (X (n + 1) ω) / g (X (n + 1) ω)) ∂P_inf =
        ∫ ω in Φ ⁻¹' Ss, (∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) ∂P_inf := by
      intro k hk; let g_k : (Finset.range n → ℝ) → ℝ := Ss.indicator (prodFn n k hk)
      have hgk_meas : Measurable g_k := (hprodFn_meas n k hk).indicator hSs
      have hind_k := hind_prod_fn n g_k hgk_meas (n + 1 - k)
      rw [← integral_indicator hs_meas, ← integral_indicator hs_meas]
      have hmul_eq : (Φ ⁻¹' Ss).indicator
          (fun ω ↦ (∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) *
            (f (n + 1 - k) (X (n + 1) ω) / g (X (n + 1) ω))) =
          (g_k ∘ Φ) * (fun ω ↦ f (n + 1 - k) (X (n + 1) ω) / g (X (n + 1) ω)) := by
        ext ω; by_cases hω : Φ ω ∈ Ss <;> simp [g_k, Φ, indicator, hprod_eq n k hk ω, hω]
      have hrhs_eq : (g_k ∘ Φ) =
          (Φ ⁻¹' Ss).indicator (fun ω ↦ ∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) := by
        ext ω; by_cases hω : Φ ω ∈ Ss <;> simp [g_k, Φ, indicator, hprod_eq n k hk ω, hω]
      rw [hmul_eq, hind_k.integral_mul_eq_mul_integral
        (hgk_meas.comp
          (measurable_pi_iff.2 fun i ↦ hX_meas (i.1 + 1) (Nat.succ_pos _))).aestronglyMeasurable
        (hlik (n + 1 - k) (n + 1) (Nat.succ_pos n)).1.aestronglyMeasurable,
        (hlik (n + 1 - k) (n + 1) (Nat.succ_pos n)).2, mul_one, hrhs_eq]
    rw [Finset.sum_congr rfl hcongr]
    cases n with | zero => simp | succ m =>
      rw [show exShiryaevRobertsProcess g f X (m + 1) = ∑ k ∈ Finset.Icc 1 (m + 1), fun ω ↦
          ∏ i ∈ Finset.Icc k (m + 1), f (i - k) (X i ω) / g (X i ω) by
        ext ω; simp [exShiryaevRobertsProcess_succ], integral_finset_sum_aux]
      intro k hk
      refine (hR_int (m + 1)).integrableOn.mono'
        (hprod_meas (m + 1) k hk).aestronglyMeasurable.restrict
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ div_nonneg (hf_nn _ _) (hg_pos _).le)]
      rw [exShiryaevRobertsProcess_succ]
      exact Finset.single_le_sum
        (f := fun j ↦ ∏ i ∈ Finset.Icc j (m + 1), f (i - j) (X i ω) / g (X i ω))
        (fun j _ ↦ Finset.prod_nonneg fun i _ ↦ div_nonneg (hf_nn _ _) (hg_pos _).le) hk
  have hsucc_eq : ∫ ω in Φ ⁻¹' Ss, exShiryaevRobertsProcess g f X (n + 1) ω ∂P_inf =
      ∫ ω in Φ ⁻¹' Ss, (1 + exShiryaevRobertsProcess g f X n ω) ∂P_inf := by
    simp_rw [hsucc_pt n, show ∀ ω, (∑ k ∈ Finset.Icc 1 n,
        (∏ i ∈ Finset.Icc k n, f (i - k) (X i ω) / g (X i ω)) *
          (f (n + 1 - k) (X (n + 1) ω) / g (X (n + 1) ω))) =
        (∑ k ∈ Finset.Icc 1 n, fun ω' ↦
          (∏ i ∈ Finset.Icc k n, f (i - k) (X i ω') / g (X i ω')) *
            (f (n + 1 - k) (X (n + 1) ω') / g (X (n + 1) ω'))) ω from fun _ ↦ by simp]
    rw [integral_add (hlik 0 (n + 1) (Nat.succ_pos n)).1.integrableOn
      (integrable_finset_sum_aux _ (hterm_of_int n (hR_int n))).integrableOn,
      integral_finset_sum_aux _ fun k hk ↦ (hterm_of_int n (hR_int n) k hk).integrableOn,
      hterm0, hterms,
      integral_add (f := fun _ ↦ (1 : ℝ)) (g := exShiryaevRobertsProcess g f X n)
        (integrable_const (1 : ℝ)).integrableOn (hR_int n).integrableOn]
  simp_rw [show ∀ ω, exShiryaevRobertsProcess g f X n ω - (n : ℝ) =
      (1 + exShiryaevRobertsProcess g f X n ω) - (((n + 1 : ℕ) : ℝ)) from
    fun ω ↦ by push_cast; ring]
  rw [integral_sub (f := exShiryaevRobertsProcess g f X (n + 1)) (g := fun _ ↦ ((n + 1 : ℕ) : ℝ))
      (hR_int (n + 1)).integrableOn (integrable_const _).integrableOn,
    integral_sub (f := fun ω ↦ 1 + exShiryaevRobertsProcess g f X n ω)
      (g := fun _ ↦ ((n + 1 : ℕ) : ℝ))
      ((integrable_const (1 : ℝ)).add (hR_int n)).integrableOn (integrable_const _).integrableOn,
    hsucc_eq]

private lemma ofReal_le_lintegral_exShiryaevRobertsStoppingTime {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} [IsProbabilityMeasure P_inf] {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hX_meas : ∀ n ≥ 1, Measurable (X n))
    (hX_indep : iIndepFun (fun k : ℕ ↦ X (k + 1)) P_inf)
    (hX_law : ∀ n ≥ 1, P_inf.map (X n) = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (hmlr0 : MLRDominates μ g (f 0)) (hmlr_f : ∀ n : ℕ, MLRDominates μ (f n) (f (n + 1)))
    (γ : ℝ) :
    ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (exShiryaevRobertsStoppingTime g f X γ ω) ∂P_inf := by
  let τ := exShiryaevRobertsStoppingTime g f X γ
  by_cases htop : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_inf = ⊤
  · simp [τ, htop]
  · have hg_meas : Measurable g := hmlr0.measurable_left
    have hg_pos : ∀ x, 0 < g x := hmlr0.pos_left
    have hf_meas : ∀ k, Measurable (f k) := fun k ↦ (hmlr_f k).measurable_left
    have hf_nn : ∀ k x, 0 ≤ f k x := fun k x ↦ ((hmlr_f k).pos_left x).le
    have hτ : IsStoppingTime (obsFiltration X hX_meas) τ := fun n ↦ by
      have heq : {ω | τ ω ≤ (n : WithTop ℕ)} =
          ⋃ m ∈ Finset.Icc 1 n, {ω | γ < exShiryaevRobertsProcess g f X m ω} := by
        ext ω; rw [mem_ofPred_eq]; dsimp only [τ]; rw [exShiryaevRobertsStoppingTime_le_iff]; simp
      change MeasurableSet[obsFiltration X hX_meas n] {ω | τ ω ≤ (n : WithTop ℕ)}
      rw [heq]; refine Finset.measurableSet_biUnion _ fun m hm ↦ ?_
      exact (obsFiltration X hX_meas).mono (Finset.mem_Icc.mp hm).2 _
        ((measurable_exShiryaevRobertsProcess hg_meas hf_meas hX_meas m) measurableSet_Ioi)
    obtain ⟨hR_int, hD⟩ :=
      supermartingale_exShiryaevRoberts_sub_nat hX_meas hX_indep hX_law hmlr0 hmlr_f
    let τN (N : ℕ) (ω : Ω) := min (τ ω) (WithTop.some N)
    have hRN_int (N : ℕ) :
        Integrable (stoppedValue (exShiryaevRobertsProcess g f X) (τN N)) P_inf :=
      integrable_stoppedValue ℕ (hτ.min_const N) hR_int (fun _ ↦ min_le_right _ _)
    have hR_nn : ∀ n ω, 0 ≤ exShiryaevRobertsProcess g f X n ω := fun n ω ↦ by
      cases n with
      | zero => rw [exShiryaevRobertsProcess_zero]
      | succ m =>
        rw [exShiryaevRobertsProcess_succ]
        exact Finset.sum_nonneg fun k _ ↦
          Finset.prod_nonneg fun i _ ↦ div_nonneg (hf_nn _ _) (hg_pos _).le
    have hstep (N : ℕ) : ∫⁻ ω, ENNReal.ofReal
        (stoppedValue (exShiryaevRobertsProcess g f X) (τN N) ω) ∂P_inf ≤
        ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_inf := by
      have hopt := hD.expected_stoppedValue_le (hτ.min_const N) (fun _ ↦ min_le_right _ _)
      have hut_int : Integrable (fun ω ↦ (((τN N ω).untopA : ℕ) : ℝ)) P_inf := by
        have hm : Measurable (fun ω ↦ (((τN N ω).untopA : ℕ) : ℝ)) :=
          (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp
            ((hτ.min_const N).measurable')
        refine Integrable.of_bound hm.aestronglyMeasurable (N : ℝ) (Eventually.of_forall fun ω ↦ ?_)
        have hle : (τN N ω).untopA ≤ N :=
          (WithTop.untopA_le_iff (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := N))
            (min_le_right _ _))).mpr (min_le_right _ _)
        exact (Real.norm_of_nonneg (Nat.cast_nonneg _)).trans_le (Nat.cast_le.mpr hle)
      have hopt' : ∫ ω, (stoppedValue (exShiryaevRobertsProcess g f X) (τN N) ω -
          (((τN N ω).untopA : ℕ) : ℝ)) ∂P_inf ≤ 0 := by simpa [stoppedValue, τN] using hopt
      rw [integral_sub (hRN_int N) hut_int] at hopt'
      rw [← ofReal_integral_eq_lintegral_ofReal (hRN_int N)
        (Eventually.of_forall fun _ ↦ hR_nn _ _)]
      refine (ENNReal.ofReal_le_ofReal (by linarith)).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal hut_int
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      refine lintegral_mono fun ω ↦ ?_
      have hne : τN N ω ≠ ⊤ :=
        ne_top_of_le_ne_top (WithTop.coe_ne_top (a := N)) (min_le_right _ _)
      have hmin_le : τN N ω ≤ τ ω := min_le_left _ _
      cases hτw : τ ω with
      | top =>
        rw [show ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ from ENat.toENNReal_top]
        exact le_top
      | coe m =>
        have hle_m : (τN N ω).untopA ≤ m :=
          (WithTop.untopA_le_iff hne).mpr (hmin_le.trans_eq hτw)
        rw [ENNReal.ofReal_natCast,
          show ENat.toENNReal (WithTop.some m : WithTop ℕ) = (m : ℝ≥0∞) from ENat.toENNReal_coe m,
          Nat.cast_le]
        exact hle_m
    have hae_B : ∀ᵐ ω ∂P_inf, ENNReal.ofReal γ ≤ Filter.liminf (fun N : ℕ ↦
        ENNReal.ofReal (stoppedValue (exShiryaevRobertsProcess g f X) (τN N) ω)) atTop := by
      filter_upwards [ae_lt_top (f := fun ω ↦ ENat.toENNReal (τ ω))
        ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ.measurable')
        htop] with ω hlt
      have hω : τ ω ≠ ⊤ := fun hτtop ↦
        hlt.ne ((congrArg ENat.toENNReal hτtop).trans ENat.toENNReal_top)
      have hemp : {m : ℕ | 1 ≤ m ∧ γ < exShiryaevRobertsProcess g f X m ω}.Nonempty := by
        by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
        refine hω (exShiryaevRobertsStoppingTime_eq_top_iff.mpr fun m hm ↦ ?_)
        by_contra hlt'
        exact Set.eq_empty_iff_forall_notMem.mp hne m ⟨hm, not_le.mp hlt'⟩
      have hmem := Nat.sInf_mem hemp
      set k := sInf {m : ℕ | 1 ≤ m ∧ γ < exShiryaevRobertsProcess g f X m ω}
      have hk : τ ω = (k : WithTop ℕ) := by
        dsimp only [τ]; rw [exShiryaevRobertsStoppingTime_def]
        refine le_antisymm (sInf_le (Set.mem_image_of_mem Nat.cast hmem)) (le_sInf ?_)
        rintro _ ⟨m, hm, hmk⟩; subst hmk; exact WithTop.coe_le_coe.mpr (Nat.sInf_le hm)
      have hev : ∀ᶠ N : ℕ in atTop,
          ENNReal.ofReal (stoppedValue (exShiryaevRobertsProcess g f X) (τN N) ω) =
            ENNReal.ofReal (exShiryaevRobertsProcess g f X k ω) := by
        filter_upwards [eventually_ge_atTop k] with N hN
        have hmin : τN N ω = (k : WithTop ℕ) := by
          change min (τ ω) (WithTop.some N) = (k : WithTop ℕ)
          rw [hk]; exact min_eq_left (WithTop.coe_le_coe.mpr hN)
        dsimp only [stoppedValue]; rw [hmin]; rfl
      rw [Filter.liminf_congr hev, Filter.liminf_const]; exact ENNReal.ofReal_le_ofReal hmem.2.le
    calc ENNReal.ofReal γ = ∫⁻ _, ENNReal.ofReal γ ∂P_inf := by simp
      _ ≤ Filter.liminf (fun N : ℕ ↦ ∫⁻ ω, ENNReal.ofReal
            (stoppedValue (exShiryaevRobertsProcess g f X) (τN N) ω) ∂P_inf) atTop :=
          (lintegral_mono_ae hae_B).trans
            (lintegral_liminf_le' fun N ↦ (hRN_int N).aemeasurable.ennreal_ofReal)
      _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_inf :=
          (Filter.liminf_le_liminf (Eventually.of_forall hstep)).trans_eq (Filter.liminf_const _)

/-- **Theorem 5.2**: threshold `A = Real.log γ` guarantees
`ENNReal.ofReal γ ≤ E_∞[τ_{ec}]`. -/
theorem thm_FAR {Ω : Type*} [MeasurableSpace Ω]
    {P_inf : Measure Ω} {P_nu : ℕ → Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hmodel : IsExplodingChangePointModel P_inf P_nu μ X g f) (γ : ℝ) :
    ENNReal.ofReal γ ≤ arlFalseAlarm P_inf (exCusumStoppingTime g f X (Real.log γ)) := by
  obtain ⟨hP_inf_prob, _, hX_meas, hmlr0, hmlr_f, hX_indep, hX_law, _, _, _⟩ :=
    isExplodingChangePointModel_iff.mp hmodel
  by_cases hγ : γ ≤ 1
  · calc ENNReal.ofReal γ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hγ
      _ = 1 := ENNReal.ofReal_one
      _ = ∫⁻ _, (1 : ℝ≥0∞) ∂P_inf := by simp
      _ ≤ arlFalseAlarm P_inf (exCusumStoppingTime g f X (Real.log γ)) := by
        rw [arlFalseAlarm_def]
        refine lintegral_mono fun ω ↦ ?_
        have h1 : (1 : WithTop ℕ) ≤ exCusumStoppingTime g f X (Real.log γ) ω :=
          one_le_exCusumStoppingTime g f X (Real.log γ) ω
        exact ENat.toENNReal_one.symm.trans_le (ENat.toENNReal_mono h1)
  · push Not at hγ
    have hg_pos : ∀ x, 0 < g x := hmlr0.pos_left
    have hf_pos : ∀ k x, 0 < f k x := fun k x ↦ (hmlr_f k).pos_left x
    have hsr := ofReal_le_lintegral_exShiryaevRobertsStoppingTime
      hX_meas hX_indep hX_law hmlr0 hmlr_f γ
    rw [arlFalseAlarm_def]
    refine hsr.trans (lintegral_mono fun ω ↦ ENat.toENNReal_mono ?_)
    have hdom := exShiryaevRobertsStoppingTime_le_exCusumStoppingTime
      (X := X) hg_pos hf_pos (Real.log γ) ω
    rwa [Real.exp_log (zero_lt_one.trans hγ)] at hdom

end Theorem5_2

end Papers.arxiv_2303_02324
