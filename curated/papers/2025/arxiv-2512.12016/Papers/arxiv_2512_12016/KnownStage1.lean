module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Kamiar Asgari, Michael
   J. Neely, "Bandit-Based Rate Adaptation for a Single-Server Queue", arXiv:2512.12016 (v2),
   https://arxiv.org/abs/2512.12016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12016.UCB1Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2512_12016.Concentration
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# Auxiliary-Queue Regret Coupling and Logarithmic Horizon Bound for Known Slack

Formalizes Section IV and Appendix E.1 of Mevan Wijewardena, Kamiar Asgari, and Michael J. Neely,
*Bandit-Based Rate Adaptation for a Single-Server Queue* (`arXiv:2512.12016v2`):
* `\label{lem:Q2sum}` (`main.tex:1580-1633`) -> `armPolicyQueue_sub_auxQueue_le`
* `\label{lem:sum2Delta}` (`main.tex:1640-1656`) -> `sum_posPart_sub_armMean_le`
* `\label{lem:bounding-Q-tilde}` (`main.tex:1659-1696`) -> `auxQueue_time_avg_le`
* `\label{Lemma:initialbound-main-lemma}` (`main.tex:1698-1754`) ->
  `armPolicyQueue_time_avg_le_of_pullCount`
* Predictable concentration (`main.tex:1795-1809`, `2032-2058`) -> `indepFun_ucb1Arm_slot`,
  `ucb1_empMean_sub_armMean_tail_le`, `ucb1_armMean_sub_empMean_tail_le`
* `\label{lem:UCB1}` (`main.tex:1794-1802`) -> `ucb1_expected_pullCount_le`
* `\label{thm:log(H)}` (`main.tex:697-714`, `1810-1873`) -> `ucb1Queue_stage1_bound`,
  `ucb1Queue_stage1_opt_bound`
-/
public section
namespace Papers.arxiv_2512_12016
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

private lemma selectMaxArm_congr {d : ℕ} {s₁ s₂ : ℕ → ℝ} (h : ∀ k ∈ Icc 1 d, s₁ k = s₂ k) :
    selectMaxArm d s₁ = selectMaxArm d s₂ := by
  have hm := @measurable_selectMaxArm Bool ⊥ d (fun k b ↦ if b then s₁ k else s₂ k) fun k hk ↦
    (show (fun b : Bool ↦ if b then s₁ k else s₂ k) = fun _ ↦ s₁ k by
      ext b; cases b <;> simp [h k hk]) ▸ @measurable_const ℝ Bool _ ⊥ (s₁ k)
  rcases MeasurableSpace.measurableSet_bot_iff.mp (hm (measurableSet_singleton (selectMaxArm d s₂)))
    with hemp | huniv
  · exact (Set.eq_empty_iff_forall_notMem.mp hemp false rfl).elim
  · exact Set.eq_univ_iff_forall.mp huniv true
private lemma ucb1Arm_congr {Ω₁ Ω₂ : Type*} {d : ℕ} {S₁ : ℕ → ℕ → Ω₁ → ℝ}
    {S₂ : ℕ → ℕ → Ω₂ → ℝ} {t : ℕ} (ht : 1 ≤ t) {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hS : ∀ k ∈ Icc 1 d, ∀ τ ∈ Icc 1 (t - 1), S₁ k τ ω₁ = S₂ k τ ω₂) :
    ucb1Arm d S₁ t ω₁ = ucb1Arm d S₂ t ω₂ := by
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ d
    · rw [ucb1Arm_of_le S₁ ht hle, ucb1Arm_of_le S₂ ht hle]
    · have hgt : d + 1 ≤ n := by omega
      have hprev : ∀ τ ∈ Icc 1 (n - 1), ucb1Arm d S₁ τ ω₁ = ucb1Arm d S₂ τ ω₂ := fun τ hτ ↦ by
        obtain ⟨hτ1, hτ2⟩ := mem_Icc.mp hτ
        exact ih τ (by omega) hτ1 fun k hk s hs ↦
          hS k hk s (mem_Icc.mpr ⟨(mem_Icc.mp hs).1, by obtain ⟨_, hs2⟩ := mem_Icc.mp hs; omega⟩)
      rw [ucb1Arm_of_gt S₁ hgt, ucb1Arm_of_gt S₂ hgt]; refine selectMaxArm_congr fun k hk ↦ ?_
      have hN : ucb1PullCount d S₁ k (n - 1) ω₁ = ucb1PullCount d S₂ k (n - 1) ω₂ := by
        rw [ucb1PullCount_eq_sum, ucb1PullCount_eq_sum]
        exact Finset.sum_congr rfl fun τ hτ ↦ by rw [hprev τ hτ]
      have hN_ne : (ucb1PullCount d S₂ k (n - 1) ω₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
        (by have := ucb1PullCount_pos_of_ge S₂ hk (by omega : d ≤ n - 1) ω₂; omega)
      have hM : ucb1EmpMean d S₁ k (n - 1) ω₁ = ucb1EmpMean d S₂ k (n - 1) ω₂ :=
        mul_right_cancel₀ hN_ne (by
          rw [ucb1EmpMean_mul_pullCount d S₂ k (n - 1) ω₂, ← hN,
            ucb1EmpMean_mul_pullCount d S₁ k (n - 1) ω₁]
          exact Finset.sum_congr rfl fun τ hτ ↦ by rw [hprev τ hτ, hS k hk τ hτ])
      simp only [ucb1Index_def, hN, hM]
private lemma ucb1PullCount_le {Ω : Type*} (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (k u : ℕ) (ω : Ω) :
    ucb1PullCount d S k u ω ≤ u := by
  rw [ucb1PullCount_eq_sum]
  exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq
    (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one])
private lemma ucb1PullCount_le_threshold_add_sum {Ω : Type*} {d k ℓ : ℕ} (S : ℕ → ℕ → Ω → ℝ)
    (hk : k ∈ Icc 1 d) (hℓ : 1 ≤ ℓ) {H : ℕ} (hH : d ≤ H) (ω : Ω) : ucb1PullCount d S k H ω ≤
      ℓ + ∑ t ∈ Icc (d + 1) H,
        if ucb1Arm d S t ω = k ∧ ℓ ≤ ucb1PullCount d S k (t - 1) ω then 1 else 0 := by
  induction H, hH using Nat.le_induction with
  | base =>
    have : ucb1PullCount d S k d ω = 1 := by
      rw [ucb1PullCount_eq_sum, Finset.sum_congr rfl fun τ hτ ↦
        show (if ucb1Arm d S τ ω = k then 1 else 0) = if τ = k then 1 else 0 by
          rw [ucb1Arm_of_le S (mem_Icc.mp hτ).1 (mem_Icc.mp hτ).2 ω],
        Finset.sum_ite_eq' (Icc 1 d) k]; simp [hk]
    simp [this, hℓ]
  | succ m hm ih =>
    rw [ucb1PullCount_succ, Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
    by_cases harm : ucb1Arm d S (m + 1) ω = k
    · by_cases hge : ℓ ≤ ucb1PullCount d S k m ω <;>
        simp only [harm, hge, and_self, and_false, ↓reduceIte] <;> omega
    · simp only [harm, false_and, ↓reduceIte, add_zero]; exact ih
private lemma sum_Icc_log_le {H : ℕ} (hH : 1 ≤ H) :
    (∑ t ∈ Icc 1 (H - 1), Real.log (t : ℝ)) ≤ (H : ℝ) * Real.log (H : ℝ) - (H : ℝ) + 1 := by
  induction H, hH using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm_eq : m - 1 + 1 = m := by omega
    have htop : ∑ t ∈ Icc 1 m, Real.log (t : ℝ) =
        (∑ t ∈ Icc 1 (m - 1), Real.log (t : ℝ)) + Real.log (m : ℝ) := by
      conv_lhs => rw [← hm_eq]; rw [Finset.sum_Icc_succ_top (by omega), hm_eq]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hm1_pos.le
    rw [show ((m : ℝ) + 1) * ((m : ℝ) / ((m : ℝ) + 1) - 1) = -1 by field_simp; ring] at hmul
    simp only [Nat.add_sub_cancel, htop]; push_cast; linarith
section Stage1
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pathwise coupling between `Q(t)` and the auxiliary queue `Q̃(t)` for every slot `t ≥ 2`. -/
theorem armPolicyQueue_sub_auxQueue_le (P : Measure Ω) (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ)
    (K : ℕ → Ω → ℕ) (μTilde : ℝ) {t : ℕ} (ht : 2 ≤ t) (ω : Ω) :
    armPolicyQueue A S K t ω - auxQueue P A S K μTilde t ω ≤
      ∑ τ ∈ Icc 1 (t - 1), posPart (μTilde - armMean P S (K τ ω)) := by
  suffices hall : ∀ n, 1 ≤ n → armPolicyQueue A S K n ω - auxQueue P A S K μTilde n ω ≤
      ∑ τ ∈ Icc 1 (n - 1), posPart (μTilde - armMean P S (K τ ω)) from hall t (by omega)
  intro n hn; induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm_eq : m - 1 + 1 = m := by omega
    have hsum : ∑ τ ∈ Icc 1 m, posPart (μTilde - armMean P S (K τ ω)) =
        (∑ τ ∈ Icc 1 (m - 1), posPart (μTilde - armMean P S (K τ ω))) +
          posPart (μTilde - armMean P S (K m ω)) := by
      conv_lhs => rw [← hm_eq]; rw [Finset.sum_Icc_succ_top (by omega), hm_eq]
    simp only [Nat.add_sub_cancel, hsum, armPolicyQueue_succ A S K hm ω,
      auxQueue_succ P A S K μTilde hm ω]
    rcases le_total (armPolicyQueue A S K m ω + A m ω - S (K m ω) m ω) 0 with h0 | hpos
    · rw [posPart_eq_zero h0]; linarith [posPart_nonneg (auxQueue P A S K μTilde m ω + A m ω -
        auxService P S μTilde (K m ω) m ω), Finset.sum_nonneg fun τ (_ : τ ∈ Icc 1 (m - 1)) ↦
        posPart_nonneg (μTilde - armMean P S (K τ ω)),
        posPart_nonneg (μTilde - armMean P S (K m ω))]
    · rw [posPart_eq_self hpos]; linarith [le_posPart (auxQueue P A S K μTilde m ω + A m ω -
        auxService P S μTilde (K m ω) m ω), auxService_def P S μTilde (K m ω) m ω,
        le_posPart (μTilde - armMean P S (K m ω))]

/-- Decomposition of `∑_{τ=1}^t [μ̃ - μ_{K(τ)}]_+` over suboptimal arms with `Δ_k ≥ Δ̃`. -/
theorem sum_posPart_sub_armMean_le (P : Measure Ω) (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (K : ℕ → Ω → ℕ)
    {μTilde : ℝ} (hμ : μTilde ≤ optArmMean P d S) {t : ℕ} (_ht : 1 ≤ t) {ω : Ω}
    (hK : ∀ τ ∈ Icc 1 t, K τ ω ∈ Icc 1 d) :
    ∑ τ ∈ Icc 1 t, posPart (μTilde - armMean P S (K τ ω)) ≤
      ∑ k ∈ (Icc 1 d).filter (fun k ↦ auxGap P d S μTilde ≤ armGap P d S k),
        armGap P d S k * (∑ τ ∈ Icc 1 t, if K τ ω = k then (1 : ℝ) else 0) := by
  have hdecomp : ∑ τ ∈ Icc 1 t, posPart (μTilde - armMean P S (K τ ω)) = ∑ k ∈ Icc 1 d,
      posPart (μTilde - armMean P S k) * (∑ τ ∈ Icc 1 t, if K τ ω = k then (1 : ℝ) else 0) := by
    rw [show ∑ τ ∈ Icc 1 t, posPart (μTilde - armMean P S (K τ ω)) = ∑ k ∈ Icc 1 d, ∑ τ ∈ Icc 1 t,
      if K τ ω = k then posPart (μTilde - armMean P S k) else 0 by
        rw [← Finset.sum_comm]; exact Finset.sum_congr rfl fun τ hτ ↦ by
          rw [Finset.sum_ite_eq (Icc 1 d) (K τ ω)]; simp [hK τ hτ]]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hdrop : ∑ k ∈ (Icc 1 d).filter (fun k ↦ ¬ auxGap P d S μTilde ≤ armGap P d S k),
      posPart (μTilde - armMean P S k) * (∑ τ ∈ Icc 1 t, if K τ ω = k then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hnot := (Finset.mem_filter.mp hk).2
      rw [auxGap_def, armGap_def] at hnot; rw [posPart_eq_zero (by linarith), zero_mul]
  rw [hdecomp, ← Finset.sum_filter_add_sum_filter_not (Icc 1 d)
    (fun k ↦ auxGap P d S μTilde ≤ armGap P d S k), hdrop, add_zero]
  refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have hfilt := (Finset.mem_filter.mp hk).2
  rw [auxGap_def, armGap_def] at hfilt; rw [posPart_eq_self (by linarith), armGap_def]; linarith
variable {P : Measure Ω}
private lemma integrable_bdd (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ} (a b : ℝ)
    (hf : Measurable f) (hbdd : ∀ ω, a ≤ f ω ∧ f ω ≤ b) : Integrable f P :=
  Integrable.of_mem_Icc a b hf.aemeasurable (Filter.Eventually.of_forall hbdd)
private lemma integral_add_fn {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    (∫ ω, f ω + g ω ∂P) = (∫ ω, f ω ∂P) + ∫ ω, g ω ∂P := integral_add hf hg
private lemma integral_sub_fn {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    (∫ ω, f ω - g ω ∂P) = (∫ ω, f ω ∂P) - ∫ ω, g ω ∂P := integral_sub hf hg
private lemma integral_mono_add {f g₁ g₂ : Ω → ℝ} (hf : Integrable f P) (hg₁ : Integrable g₁ P)
    (hg₂ : Integrable g₂ P) (hle : ∀ ω, f ω ≤ g₁ ω + g₂ ω) :
    (∫ ω, f ω ∂P) ≤ (∫ ω, g₁ ω ∂P) + ∫ ω, g₂ ω ∂P :=
  (integral_mono hf (hg₁.add hg₂) hle).trans_eq (integral_add hg₁ hg₂)
private lemma indep_integral_mul_fn {f g : Ω → ℝ} (h : IndepFun f g P) (hf : Measurable f)
    (hg : Measurable g) : (∫ ω, f ω * g ω ∂P) = (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P :=
  h.integral_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable
private lemma prob_mono [IsProbabilityMeasure P] {E F : Set Ω} (h : E ⊆ F) :
    P.real E ≤ P.real F := measureReal_mono h (measure_ne_top P F)
private lemma integral_ite_one [IsProbabilityMeasure P] {p : Ω → Prop} [DecidablePred p]
    (hp : MeasurableSet {ω | p ω}) : Integrable (fun ω ↦ if p ω then (1 : ℝ) else 0) P ∧
      (∫ ω, (if p ω then (1 : ℝ) else 0) ∂P) = P.real {ω | p ω} := by
  have heq : (fun ω ↦ if p ω then (1 : ℝ) else 0) = Set.indicator {ω | p ω} (fun _ ↦ 1) := by
    ext ω; by_cases h : p ω <;> [rw [Set.indicator_of_mem h]; rw [Set.indicator_of_notMem h]] <;>
      simp [h]
  rw [heq]; exact ⟨(integrable_const (1 : ℝ)).indicator hp,
    by rw [integral_indicator_const _ hp, smul_eq_mul, mul_one]⟩
private lemma integral_finset_sum_fn {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    exact ⟨heq ▸ ha_int.add hs_int,
      by rw [heq, integral_add_fn ha_int hs_int, Finset.sum_insert ha, hs_eq]⟩
private lemma bandit_means_mem_Icc [IsProbabilityMeasure P] {d : ℕ} {A : ℕ → Ω → ℝ}
    {S : ℕ → ℕ → Ω → ℝ} (hb : IsIIDDiscreteBanditQueue P d A S) :
    optArmMean P d S ∈ Set.Icc (0 : ℝ) 1 ∧ arrivalRate P A ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨kStar, hkStar, heq⟩ := exists_eq_optArmMean P hb.arms_pos S
  refine ⟨heq ▸ armMean_mem_Icc hb hkStar, ?_⟩; rw [arrivalRate_def]
  have hint := integrable_bdd P 0 1 (hb.measurable_arrival 1 le_rfl) (hb.arrival_mem_Icc 1 le_rfl)
  exact ⟨integral_nonneg fun ω ↦ (hb.arrival_mem_Icc 1 le_rfl ω).1, (integral_mono hint
    (integrable_const (1 : ℝ)) fun ω ↦ (hb.arrival_mem_Icc 1 le_rfl ω).2).trans_eq (by simp)⟩
private lemma measurable_selected_service {d : ℕ} {f : ℕ → Ω → ℝ} {K : Ω → ℕ}
    (hK_mem : ∀ ω, K ω ∈ Icc 1 d) (hK_meas : Measurable K)
    (hf_meas : ∀ k ∈ Icc 1 d, Measurable (f k)) : Measurable (fun ω ↦ f (K ω) ω) :=
  (show (fun ω ↦ f (K ω) ω) = fun ω ↦ ∑ k ∈ Icc 1 d, if K ω = k then f k ω else 0 by
    ext ω; rw [Finset.sum_ite_eq (Icc 1 d) (K ω)]; simp [hK_mem ω]) ▸
    Finset.measurable_sum _ fun k hk ↦
      Measurable.ite (hK_meas (measurableSet_singleton k)) (hf_meas k hk) measurable_const
private lemma abs_arrival_sub_auxService_le_two [IsProbabilityMeasure P] {d : ℕ}
    {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} (hb : IsIIDDiscreteBanditQueue P d A S) {μTilde : ℝ}
    (hμ : μTilde ∈ Set.Icc (arrivalRate P A) (optArmMean P d S))
    {k t : ℕ} (hk : k ∈ Icc 1 d) (ht : 1 ≤ t) (ω : Ω) :
    |A t ω - auxService P S μTilde k t ω| ≤ 2 := by
  rw [auxService_def, abs_le]; obtain ⟨hopt, harr⟩ := bandit_means_mem_Icc hb
  constructor <;> linarith [(hb.arrival_mem_Icc t ht ω).1, (hb.arrival_mem_Icc t ht ω).2,
    (hb.service_mem_Icc k hk t ht ω).1, (hb.service_mem_Icc k hk t ht ω).2,
    (armMean_mem_Icc hb hk).1, (armMean_mem_Icc hb hk).2, harr.1, hopt.2, hμ.1, hμ.2]
private lemma auxQueue_le_two_mul [IsProbabilityMeasure P] {d : ℕ} {A : ℕ → Ω → ℝ}
    {S : ℕ → ℕ → Ω → ℝ} (hb : IsIIDDiscreteBanditQueue P d A S) {K : ℕ → Ω → ℕ}
    (hK_mem : ∀ t, 1 ≤ t → ∀ ω, K t ω ∈ Icc 1 d) {μTilde : ℝ}
    (hμ : μTilde ∈ Set.Icc (arrivalRate P A) (optArmMean P d S)) (t : ℕ) (ω : Ω) :
    auxQueue P A S K μTilde t ω ≤ 2 * (t : ℝ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht; · simp [auxQueue_def]
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [auxQueue_succ P A S K μTilde hm ω, posPart_apply]
    have habs := abs_le.mp (abs_arrival_sub_auxService_le_two hb hμ (hK_mem m hm ω) hm ω)
    push_cast; apply max_le <;> linarith
private lemma measurable_auxQueue_of_policy {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {K : ℕ → Ω → ℕ}
    (hK_mem : ∀ t, 1 ≤ t → ∀ ω, K t ω ∈ Icc 1 d) (hK_meas : ∀ t, 1 ≤ t → Measurable (K t))
    (μTilde : ℝ) (t : ℕ) : Measurable (auxQueue P A S K μTilde t) := by
  rw [auxQueue_def]
  refine measurable_discreteQueueBacklog t (fun s hs _ ↦ hb.measurable_arrival s hs)
    fun s hs _ ↦ measurable_selected_service (f := fun k ω ↦ auxService P S μTilde k s ω)
      (hK_mem s hs) (hK_meas s hs) fun k hk ↦ ?_
  have := hb.measurable_service k hk s hs; simp only [auxService_def]; fun_prop
end Stage1
private lemma indepFun_of_comap {Ω α β γ : Type*} [mΩ : MeasurableSpace Ω]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    {P : Measure Ω} {hist : Ω → α} {cur : Ω → β} (f : Ω → γ) (hind : IndepFun hist cur P)
    (hf : ∀ [m : MeasurableSpace Ω], @Measurable Ω α m mα hist → @Measurable Ω γ m mγ f) :
    IndepFun f cur P := by
  rw [IndepFun_iff_Indep] at hind ⊢
  exact indep_of_indep_of_le_left hind
    (@hf (MeasurableSpace.comap hist mα) (Measurable.of_comap_le le_rfl)).comap_le
private lemma measurable_shiftedQueue_of_hist {Ω : Type*} [MeasurableSpace Ω] {d k t : ℕ}
    (ht : 1 ≤ t) (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (K : ℕ → Ω → ℕ) (c : ℕ → ℝ) (μTilde : ℝ)
    (hK_mem : ∀ s, 1 ≤ s → ∀ ω, K s ω ∈ Icc 1 d)
    (hself : Measurable fun ω ↦ (fun s : Icc 1 (t - 1) ↦ (A s.1 ω, fun j : Icc 1 d ↦ S j.1 s.1 ω),
      fun s : Icc 1 t ↦ K s.1 ω)) :
    Measurable (fun ω ↦ if K t ω = k then discreteQueueBacklog A
      (fun s ω' ↦ S (K s ω') s ω' - c (K s ω') + μTilde) t ω else 0) := by
  have hK_m : ∀ s, 1 ≤ s → s ≤ t → Measurable (K s) := fun s hs1 hs2 ↦
    (measurable_pi_apply (⟨s, mem_Icc.mpr ⟨hs1, hs2⟩⟩ : Icc 1 t)).comp (measurable_snd.comp hself)
  refine Measurable.ite (hK_m t ht le_rfl (measurableSet_singleton k))
    (measurable_discreteQueueBacklog t (fun s hs hlt ↦ measurable_fst.comp ((measurable_pi_apply
      (⟨s, mem_Icc.mpr ⟨hs, by omega⟩⟩ : Icc 1 (t - 1))).comp (measurable_fst.comp hself)))
      fun s hs hlt ↦ measurable_selected_service (f := fun j ω' ↦ S j s ω' - c j + μTilde)
        (hK_mem s hs) (hK_m s hs hlt.le) fun j hj ↦ ?_) measurable_const
  have hSj : Measurable (S j s) := (measurable_pi_apply (⟨j, hj⟩ : Icc 1 d)).comp
    (measurable_snd.comp ((measurable_pi_apply
      (⟨s, mem_Icc.mpr ⟨hs, by omega⟩⟩ : Icc 1 (t - 1))).comp (measurable_fst.comp hself)))
  fun_prop
section BanditBounds
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Time-average Lyapunov drift bound `(1 / H) ∑_{t=1}^H 𝔼[Q̃(t)] ≤ 2 / (ω - Δ̃)` for `Q̃(t)`. -/
theorem auxQueue_time_avg_le {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {K : ℕ → Ω → ℕ}
    (hK_mem : ∀ t, 1 ≤ t → ∀ ω, K t ω ∈ Icc 1 d) (hK_meas : ∀ t, 1 ≤ t → Measurable (K t))
    (hK_indep : ∀ t, 1 ≤ t → IndepFun (fun ω ↦ (fun s : Icc 1 (t - 1) ↦
      (A s.1 ω, fun k : Icc 1 d ↦ S k.1 s.1 ω), fun s : Icc 1 t ↦ K s.1 ω))
      (fun ω ↦ (A t ω, fun k : Icc 1 d ↦ S k.1 t ω)) P)
    {μTilde : ℝ} (hμ : μTilde ∈ Set.Icc (arrivalRate P A) (optArmMean P d S))
    (hgap_pos : 0 < discreteSlack P d A S - auxGap P d S μTilde) {H : ℕ} (hH : 1 ≤ H) :
    (∑ t ∈ Icc 1 H, ∫ ω, auxQueue P A S K μTilde t ω ∂P) / (H : ℝ) ≤
      2 / (discreteSlack P d A S - auxGap P d S μTilde) := by
  have hQ_nn : ∀ t ω, 0 ≤ auxQueue P A S K μTilde t ω := fun t ω ↦ by
    rw [auxQueue_def]; exact discreteQueueBacklog_nonneg _ _ t ω
  have hQ_meas := measurable_auxQueue_of_policy hb hK_mem hK_meas μTilde
  have hQ_sq_int : ∀ t, Integrable (fun ω ↦ (auxQueue P A S K μTilde t ω) ^ 2) P := fun t ↦
    integrable_bdd P 0 ((2 * (t : ℝ)) ^ 2) ((hQ_meas t).pow_const 2) fun ω ↦
      ⟨sq_nonneg _, pow_le_pow_left₀ (hQ_nn t ω) (auxQueue_le_two_mul hb hK_mem hμ t ω) 2⟩
  have hdrift : ∀ t, 1 ≤ t → (∫ ω, (auxQueue P A S K μTilde (t + 1) ω) ^ 2 ∂P) -
      (∫ ω, (auxQueue P A S K μTilde t ω) ^ 2 ∂P) ≤ 4 - 2 *
        (discreteSlack P d A S - auxGap P d S μTilde) * (∫ ω, auxQueue P A S K μTilde t ω ∂P) :=
    fun t ht ↦ by
      let Qk : ℕ → Ω → ℝ := fun k ω ↦ if K t ω = k then auxQueue P A S K μTilde t ω else 0
      let Dk : ℕ → Ω → ℝ := fun k ω ↦ A t ω - auxService P S μTilde k t ω
      have hQk_meas : ∀ k, Measurable (Qk k) := fun k ↦
        Measurable.ite ((hK_meas t ht) (measurableSet_singleton k)) (hQ_meas t) measurable_const
      have hDk_meas : ∀ k ∈ Icc 1 d, Measurable (Dk k) := fun k hk ↦ by
        have := hb.measurable_arrival t ht; have := hb.measurable_service k hk t ht
        simp only [Dk, auxService_def]; fun_prop
      have hQk_int : ∀ k, Integrable (Qk k) P := fun k ↦ integrable_bdd P 0 (2 * (t : ℝ))
        (hQk_meas k) fun ω ↦ by
          dsimp only [Qk]; split_ifs
          · exact ⟨hQ_nn t ω, auxQueue_le_two_mul hb hK_mem hμ t ω⟩
          · exact ⟨le_rfl, by positivity⟩
      have hQD_int : ∀ k ∈ Icc 1 d, Integrable (fun ω ↦ Qk k ω * Dk k ω) P := fun k hk ↦
        integrable_bdd P (-(4 * (t : ℝ))) (4 * (t : ℝ)) ((hQk_meas k).mul (hDk_meas k hk))
          fun ω ↦ by
            dsimp only [Qk, Dk]
            have habs := abs_le.mp (abs_arrival_sub_auxService_le_two hb hμ hk ht ω)
            have hQ2 := auxQueue_le_two_mul hb hK_mem hμ t ω
            split_ifs <;> constructor <;> nlinarith [hQ_nn t ω]
      obtain ⟨hQD_sum_int, hQD_sum_eq⟩ := integral_finset_sum_fn (P := P) (Icc 1 d) hQD_int
      have hmono := integral_mono_add (g₁ := fun ω ↦ (auxQueue P A S K μTilde t ω) ^ 2 + 4)
        (hQ_sq_int (t + 1)) ((hQ_sq_int t).add (integrable_const (4 : ℝ)))
        (hQD_sum_int.const_mul 2) fun ω ↦ by
          have hstep := auxQueue_def P A S K μTilde ▸ sq_discreteQueueBacklog_succ_le A
            (fun s ω' ↦ auxService P S μTilde (K s ω') s ω') ht ω
          have hsum_eq : (∑ k ∈ Icc 1 d, Qk k ω * Dk k ω) =
              auxQueue P A S K μTilde t ω * (A t ω - auxService P S μTilde (K t ω) t ω) := by
            dsimp only [Qk, Dk]; simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq (Icc 1 d) (K t ω)]
            simp [hK_mem t ht ω]
          have habs := abs_le.mp (abs_arrival_sub_auxService_le_two hb hμ (hK_mem t ht ω) ht ω)
          rw [hsum_eq]; nlinarith
      rw [integral_add_fn (hQ_sq_int t) (integrable_const (4 : ℝ)), integral_const, probReal_univ,
        one_smul, integral_const_mul, hQD_sum_eq] at hmono
      let cMean : ℕ → ℝ := armMean P S
      have hterm_eval : ∀ k ∈ Icc 1 d, ∫ ω, Qk k ω * Dk k ω ∂P =
          (∫ ω, Qk k ω ∂P) * (-(discreteSlack P d A S - auxGap P d S μTilde)) := fun k hk ↦ by
        have hind_Q : IndepFun (Qk k) (fun ω ↦ (A t ω, fun j : Icc 1 d ↦ S j.1 t ω)) P := by
          rw [show Qk k = fun ω ↦ if K t ω = k then discreteQueueBacklog A
            (fun s ω' ↦ S (K s ω') s ω' - cMean (K s ω') + μTilde) t ω else 0 by
              ext ω; simp only [Qk, cMean, auxQueue_def, auxService_def]]
          exact indepFun_of_comap _ (hK_indep t ht) fun hself ↦
            measurable_shiftedQueue_of_hist ht A S K cMean μTilde hK_mem hself
        have hind : IndepFun (Qk k) (Dk k) P := (hind_Q.comp measurable_id (show Measurable
          (fun p : ℝ × (Icc 1 d → ℝ) ↦ p.1 - (p.2 ⟨k, hk⟩ - armMean P S k + μTilde)) by
            fun_prop)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
          (Filter.Eventually.of_forall fun ω ↦ by
            dsimp [Dk, Function.comp_apply]; rw [auxService_def])
        rw [indep_integral_mul_fn hind (hQk_meas k) (hDk_meas k hk)]; congr 1
        have hintA := integrable_bdd P 0 1 (hb.measurable_arrival t ht) (hb.arrival_mem_Icc t ht)
        have hintS := integrable_bdd P 0 1 (hb.measurable_service k hk t ht)
          (hb.service_mem_Icc k hk t ht)
        simp_rw [show ∀ ω, Dk k ω = (A t ω - S k t ω) + (armMean P S k - μTilde) from
          fun ω ↦ by dsimp only [Dk]; rw [auxService_def]; ring]
        rw [integral_add_fn (f := fun ω ↦ A t ω - S k t ω) (hintA.sub hintS) (integrable_const _),
          integral_sub_fn hintA hintS, integral_const, probReal_univ, one_smul,
          (hb.identDistrib_arrival t ht).integral_eq,
          (hb.identDistrib_service k hk t ht).integral_eq, ← arrivalRate_def, ← armMean_def,
          discreteSlack_def, auxGap_def]; ring
      have hsum_Q : (fun ω ↦ ∑ k ∈ Icc 1 d, Qk k ω) = auxQueue P A S K μTilde t := by
        ext ω; dsimp only [Qk]; rw [Finset.sum_ite_eq (Icc 1 d) (K t ω)]; simp [hK_mem t ht ω]
      rw [Finset.sum_congr rfl hterm_eval, ← Finset.sum_mul,
        ← (integral_finset_sum_fn (P := P) (Icc 1 d) fun k _ ↦ hQk_int k).2, hsum_Q] at hmono
      linarith
  have htel : (∫ ω, (auxQueue P A S K μTilde (H + 1) ω) ^ 2 ∂P) ≤ 4 * (H : ℝ) -
      2 * (discreteSlack P d A S - auxGap P d S μTilde) *
        ∑ t ∈ Icc 1 H, ∫ ω, auxQueue P A S K μTilde t ω ∂P := by
    induction H, hH using Nat.le_induction with
    | base =>
      simp only [Icc_self, sum_singleton, Nat.cast_one, mul_one]
      linarith [hdrift 1 le_rfl, show (∫ ω, (auxQueue P A S K μTilde 1 ω) ^ 2 ∂P) = 0 by simp]
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]; push_cast; linarith [hdrift (m + 1) (by omega)]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (H : ℝ)) hgap_pos]
  linarith [show 0 ≤ ∫ ω, (auxQueue P A S K μTilde (H + 1) ω) ^ 2 ∂P from
    integral_nonneg fun _ ↦ sq_nonneg _]

/-- General causal-bandit reduction bounding time-average expected queue length for `H ≥ 2`. -/
theorem armPolicyQueue_time_avg_le_of_pullCount {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {K : ℕ → Ω → ℕ}
    (hK_mem : ∀ t, 1 ≤ t → ∀ ω, K t ω ∈ Icc 1 d) (hK_meas : ∀ t, 1 ≤ t → Measurable (K t))
    (hK_indep : ∀ t, 1 ≤ t → IndepFun (fun ω ↦ (fun s : Icc 1 (t - 1) ↦
      (A s.1 ω, fun k : Icc 1 d ↦ S k.1 s.1 ω), fun s : Icc 1 t ↦ K s.1 ω))
      (fun ω ↦ (A t ω, fun k : Icc 1 d ↦ S k.1 t ω)) P)
    {μTilde : ℝ} (hμ : μTilde ∈ Set.Icc (arrivalRate P A) (optArmMean P d S))
    (hgap_pos : 0 < discreteSlack P d A S - auxGap P d S μTilde) {H : ℕ} (hH : 2 ≤ H) :
    (∑ t ∈ Icc 1 H, ∫ ω, armPolicyQueue A S K t ω ∂P) / (H : ℝ) ≤
      2 / (discreteSlack P d A S - auxGap P d S μTilde) +
        (∑ k ∈ (Icc 1 d).filter (fun k ↦ auxGap P d S μTilde ≤ armGap P d S k), armGap P d S k *
          ∑ t ∈ Icc 1 (H - 1), ∫ ω, (∑ τ ∈ Icc 1 t, if K τ ω = k then (1 : ℝ) else 0) ∂P) /
          (H : ℝ) := by
  have hQ_int : ∀ t, 1 ≤ t → Integrable (armPolicyQueue A S K t) P := fun t ht ↦ by
    rw [armPolicyQueue_def]
    exact integrable_bdd P 0 ((t : ℝ) - 1) (measurable_discreteQueueBacklog t
      (fun s hs _ ↦ hb.measurable_arrival s hs) fun s hs _ ↦ measurable_selected_service
        (f := fun k ω ↦ S k s ω) (hK_mem s hs) (hK_meas s hs) fun k hk ↦
          hb.measurable_service k hk s hs) fun ω ↦ ⟨discreteQueueBacklog_nonneg _ _ t ω,
      discreteQueueBacklog_le_sub_one (fun s hs ω' ↦ (hb.arrival_mem_Icc s hs ω').2)
        (fun s hs ω' ↦ (hb.service_mem_Icc _ (hK_mem s hs ω') s hs ω').1) ht ω⟩
  have hQtilde_int : ∀ t, Integrable (auxQueue P A S K μTilde t) P := fun t ↦
    integrable_bdd P 0 (2 * (t : ℝ)) (measurable_auxQueue_of_policy hb hK_mem hK_meas μTilde t)
      fun ω ↦ ⟨by rw [auxQueue_def]; exact discreteQueueBacklog_nonneg _ _ t ω,
        auxQueue_le_two_mul hb hK_mem hμ t ω⟩
  let Cnt : ℕ → ℕ → Ω → ℝ := fun k t ω ↦ ∑ τ ∈ Icc 1 t, if K τ ω = k then (1 : ℝ) else 0
  have hcnt_int : ∀ k t, Integrable (Cnt k t) P := fun k t ↦
    integrable_bdd P 0 (t : ℝ) (Finset.measurable_sum _ fun τ hτ ↦
      Measurable.ite ((hK_meas τ (mem_Icc.mp hτ).1) (measurableSet_singleton k))
        measurable_const measurable_const) fun ω ↦
      ⟨Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num,
        (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> norm_num).trans_eq
          (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one])⟩
  let F := (Icc 1 d).filter (fun k ↦ auxGap P d S μTilde ≤ armGap P d S k)
  have hstep_int : ∀ t ∈ Icc 2 H, ∫ ω, armPolicyQueue A S K t ω ∂P ≤
      (∫ ω, auxQueue P A S K μTilde t ω ∂P) +
        ∑ k ∈ F, armGap P d S k * ∫ ω, Cnt k (t - 1) ω ∂P := fun t ht ↦ by
    obtain ⟨ht2, _⟩ := mem_Icc.mp ht
    obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_fn (P := P) F fun k _ ↦
      (hcnt_int k (t - 1)).const_mul (armGap P d S k)
    exact ((integral_mono_add (hQ_int t (by omega)) (hQtilde_int t) hsum_int fun ω ↦ by
      linarith [armPolicyQueue_sub_auxQueue_le P A S K μTilde ht2 ω,
        sum_posPart_sub_armMean_le P d S K hμ.2 (t := t - 1) (by omega)
          (fun τ hτ ↦ hK_mem τ (mem_Icc.mp hτ).1 ω)]).trans_eq (congrArg _ hsum_eq)).trans_eq
      (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _))
  have hIcc : Icc 1 H = insert 1 (Icc 2 H) := by ext x; simp only [mem_Icc, mem_insert]; omega
  have hsum_Q : ∑ t ∈ Icc 1 H, ∫ ω, armPolicyQueue A S K t ω ∂P ≤
      (∑ t ∈ Icc 1 H, ∫ ω, auxQueue P A S K μTilde t ω ∂P) +
        ∑ k ∈ F, armGap P d S k * ∑ t ∈ Icc 1 (H - 1), ∫ ω, Cnt k t ω ∂P := by
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [armPolicyQueue_one, auxQueue_one, integral_zero, zero_add]
    refine (Finset.sum_le_sum hstep_int).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
    refine Finset.sum_bij (fun t _ ↦ t - 1) (fun t ht ↦ ?_) (fun a ha b hb _ ↦ ?_)
      (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
    · obtain ⟨_, _⟩ := mem_Icc.mp ht; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨_, _⟩ := mem_Icc.mp ha; obtain ⟨_, _⟩ := mem_Icc.mp hb; omega
    · obtain ⟨_, _⟩ := mem_Icc.mp hb; exact ⟨b + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hdiv := div_le_div_of_nonneg_right hsum_Q (by positivity : (0 : ℝ) ≤ (H : ℝ))
  rw [add_div] at hdiv; exact hdiv.trans (add_le_add_left
    (auxQueue_time_avg_le hb hK_mem hK_meas hK_indep hμ hgap_pos (by omega)) _)
end BanditBounds
private lemma measurable_ucb1Arm_of_service {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 1 ≤ d) {S : ℕ → ℕ → Ω → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hS : ∀ k ∈ Icc 1 d, ∀ τ ∈ Icc 1 (t - 1), Measurable (S k τ)) : Measurable (ucb1Arm d S t) := by
  by_cases hle : t ≤ d
  · exact (show ucb1Arm d S t = fun _ ↦ t by ext ω; exact ucb1Arm_of_le S ht hle ω) ▸
      measurable_const
  · obtain ⟨hN, hM⟩ := measurable_ucb1PullCount_and_empMean hd (t - 1) hS
    have hIdx : ∀ k ∈ Icc 1 d, Measurable (ucb1Index d S k t) := fun k _ ↦
      (show ucb1Index d S k t = fun ω ↦ ucb1EmpMean d S k (t - 1) ω +
        Real.sqrt (2 * Real.log (t : ℝ) / (ucb1PullCount d S k (t - 1) ω : ℝ)) by
          ext ω; exact ucb1Index_def d S k t ω) ▸
        (hM k).add ((measurable_from_nat (f := fun a : ℕ ↦
          Real.sqrt (2 * Real.log (t : ℝ) / (a : ℝ)))).comp (hN k))
    exact (show ucb1Arm d S t = fun ω ↦ selectMaxArm d fun k ↦ ucb1Index d S k t ω by
      ext ω; exact ucb1Arm_of_gt S (by omega) ω) ▸ measurable_selectMaxArm d hIdx
private lemma measurable_past_ucb1_of_hist {Ω : Type*} [MeasurableSpace Ω] {d t : ℕ} (hd : 1 ≤ d)
    (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ)
    (hself : Measurable fun ω (s : Icc 1 (t - 1)) ↦ (A s.1 ω, fun k : Icc 1 d ↦ S k.1 s.1 ω)) :
    Measurable (fun ω ↦ (fun s : Icc 1 (t - 1) ↦ (A s.1 ω, fun k : Icc 1 d ↦ S k.1 s.1 ω),
      fun s : Icc 1 t ↦ ucb1Arm d S s.1 ω)) :=
  hself.prodMk (measurable_pi_iff.mpr fun s ↦ by
    obtain ⟨hs1, hs2⟩ := mem_Icc.mp s.2
    exact measurable_ucb1Arm_of_service hd hs1 fun k hk τ hτ ↦
      (measurable_pi_apply (⟨k, hk⟩ : Icc 1 d)).comp (measurable_snd.comp
        ((measurable_pi_apply (⟨τ, mem_Icc.mpr ⟨(mem_Icc.mp hτ).1,
          by obtain ⟨_, hτ2⟩ := mem_Icc.mp hτ; omega⟩⟩ : Icc 1 (t - 1))).comp hself)))
private lemma indepFun_past_and_cur_slot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {t : ℕ} (ht : 1 ≤ t) :
    IndepFun (fun ω (s : Icc 1 (t - 1)) ↦ (A s.1 ω, fun k : Icc 1 d ↦ S k.1 s.1 ω))
      (fun ω ↦ (A t ω, fun k : Icc 1 d ↦ S k.1 t ω)) P := by
  let pastSet : Finset {n : ℕ // 1 ≤ n} := (Icc 1 (t - 1)).attach.map
    ⟨fun s ↦ ⟨s.1, (mem_Icc.mp s.2).1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hdisj : Disjoint pastSet {⟨t, ht⟩} := by
    rw [Finset.disjoint_singleton_right]; intro hmem
    simp only [pastSet, Finset.mem_map, Finset.mem_attach, true_and] at hmem
    obtain ⟨⟨s, hs⟩, heq⟩ := hmem; obtain ⟨_, hs2⟩ := mem_Icc.mp hs
    have : s = t := congrArg Subtype.val heq; omega
  have hind := hb.iIndepFun_slots.indepFun_finset pastSet {⟨t, ht⟩} hdisj fun n ↦
    (hb.measurable_arrival n.1 n.2).prodMk
      (measurable_pi_iff.mpr fun k ↦ hb.measurable_service k.1 k.2 n.1 n.2)
  exact (hind.comp (φ := fun z (s : Icc 1 (t - 1)) ↦ z ⟨⟨s.1, (mem_Icc.mp s.2).1⟩, by
      simp only [pastSet, Finset.mem_map, Finset.mem_attach, true_and]; exact ⟨s, rfl⟩⟩)
    (ψ := fun w ↦ w ⟨⟨t, ht⟩, Finset.mem_singleton_self _⟩)
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) (measurable_pi_apply _)).congr
    (Filter.Eventually.of_forall fun _ ↦ rfl) (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Under the i.i.d. discrete queueing bandit model, the UCB1 arm selections up to slot `t` and
past observations up to slot `t - 1` are independent of the slot-`t` arrival and service tuple. -/
theorem indepFun_ucb1Arm_slot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {t : ℕ} (ht : 1 ≤ t) :
    IndepFun (fun ω ↦ (fun s : Icc 1 (t - 1) ↦ (A s.1 ω, fun k : Icc 1 d ↦ S k.1 s.1 ω),
      fun s : Icc 1 t ↦ ucb1Arm d S s.1 ω)) (fun ω ↦ (A t ω, fun k : Icc 1 d ↦ S k.1 t ω)) P := by
  have hd := hb.arms_pos
  exact indepFun_of_comap _ (indepFun_past_and_cur_slot hb ht)
    fun hself ↦ measurable_past_ucb1_of_hist hd A S hself
private def histService {d m : ℕ} (j τ : ℕ) (z : Icc 1 m → Icc 1 d → Set.Icc (0 : ℝ) 1) : ℝ :=
  if hj : j ∈ Icc 1 d then if hτ : τ ∈ Icc 1 m then (z ⟨τ, hτ⟩ ⟨j, hj⟩).1 else 0 else 0
section UCB1Bounds
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
private lemma ucb1_signed_empMean_tail_le {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {k t : ℕ} (hk : k ∈ Icc 1 d) (ht : d + 1 ≤ t)
    (bUpper : Bool) : P.real {ω | Real.sqrt (2 * Real.log (t : ℝ) /
      (ucb1PullCount d S k (t - 1) ω : ℝ)) ≤ (if bUpper then 1 else -1) *
        (ucb1EmpMean d S k (t - 1) ω - armMean P S k)} ≤ 1 / (t : ℝ) ^ 3 := by
  have hd := hb.arms_pos; let u : ℕ := t - 1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨max 0 (min x 1), ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩
  have hclamp_m : Measurable clamp :=
    (measurable_const.max (measurable_id.min measurable_const)).subtype_mk
  let Z : ℕ → Ω → (Icc 1 d → Set.Icc (0 : ℝ) 1) := fun τ ω j ↦ clamp (S j.1 τ ω)
  have hZ_val : ∀ j (hj : j ∈ Icc 1 d) {τ} (hτ : 1 ≤ τ) ω, (Z τ ω ⟨j, hj⟩).1 = S j τ ω :=
    fun j hj _ hτ ω ↦ (max_eq_right ((hb.service_mem_Icc j hj _ hτ ω).1.trans_eq
      (min_eq_left (hb.service_mem_Icc j hj _ hτ ω).2).symm)).trans
      (min_eq_left (hb.service_mem_Icc j hj _ hτ ω).2)
  have hZ_meas : ∀ τ ∈ Icc 1 u, Measurable (Z τ) := fun τ hτ ↦ measurable_pi_iff.mpr fun j ↦
    hclamp_m.comp (hb.measurable_service j.1 j.2 τ (mem_Icc.mp hτ).1)
  have hpre : iIndepFun (fun τ : Icc 1 u ↦ fun ω ↦ (A τ.1 ω, fun k : Icc 1 d ↦ S k.1 τ.1 ω)) P :=
    iIndepFun.precomp (g := fun τ : Icc 1 u ↦ (⟨τ.1, (mem_Icc.mp τ.2).1⟩ : {n : ℕ // 1 ≤ n}))
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) hb.iIndepFun_slots
  have hZ_indep : iIndepFun (fun τ : Icc 1 u ↦ Z τ.1) P :=
    hpre.comp (fun _ p j ↦ clamp (p.2 j)) fun _ ↦
      measurable_pi_iff.mpr fun j ↦ hclamp_m.comp ((measurable_pi_apply j).comp measurable_snd)
  let f : (Icc 1 d → Set.Icc (0 : ℝ) 1) → ℝ := fun z ↦ (z ⟨k, hk⟩).1
  have hf_meas : Measurable f :=
    measurable_subtype_coe.comp (measurable_pi_apply (⟨k, hk⟩ : Icc 1 d))
  have hμ : ∀ τ ∈ Icc 1 u, ∫ ω, f (Z τ ω) ∂P = armMean P S k := fun τ hτ ↦ by
    simp_rw [show ∀ ω, f (Z τ ω) = S k τ ω from fun ω ↦ hZ_val k hk (mem_Icc.mp hτ).1 ω]
    exact (hb.identDistrib_service k hk τ (mem_Icc.mp hτ).1).integral_eq.trans
      (armMean_def P S k).symm
  let pred : ∀ m : ℕ, (Icc 1 m → Icc 1 d → Set.Icc (0 : ℝ) 1) → Bool := fun m z ↦
    decide (ucb1Arm d (histService (d := d) (m := m)) (m + 1) z = k)
  have hpred_meas : ∀ m < u, Measurable (pred m) := fun m _ ↦ by
    have hArm := measurable_ucb1Arm_of_service hd (S := histService (d := d) (m := m))
      (by omega : 1 ≤ m + 1) fun j hj τ hτ ↦ by
        have hτ' : τ ∈ Icc 1 m := by simpa using hτ
        exact (show histService (d := d) (m := m) j τ = fun z ↦ (z ⟨τ, hτ'⟩ ⟨j, hj⟩).1 by
          ext z; simp [histService, hj, hτ']) ▸ measurable_subtype_coe.comp
          ((measurable_pi_apply (⟨j, hj⟩ : Icc 1 d)).comp
            (measurable_pi_apply (⟨τ, hτ'⟩ : Icc 1 m)))
    exact (show pred m = fun z ↦ if ucb1Arm d (histService (d := d) (m := m)) (m + 1) z = k
      then true else false by ext z; simp [pred]) ▸
      Measurable.ite (hArm (measurableSet_singleton k)) measurable_const measurable_const
  have hpred_eq : ∀ τ ∈ Icc 1 u, ∀ ω,
      (pred (τ - 1) (fun i ↦ Z i.1 ω) = true) ↔ ucb1Arm d S τ ω = k := fun τ hτ ω ↦ by
    obtain ⟨hτ1, _⟩ := mem_Icc.mp hτ; dsimp only [pred]; rw [decide_eq_true_iff]
    rw [show τ - 1 + 1 = τ by omega, ucb1Arm_congr hτ1 fun j hj s hs ↦ by
      simp only [histService, hj, hs, ↓reduceDIte]; exact hZ_val j hj (mem_Icc.mp hs).1 ω]
  let s : ℝ := if bUpper then 1 else -1
  let An : ℕ → Set Ω := fun n ↦ {ω | ucb1PullCount d S k u ω = n ∧
    (n : ℝ) * Real.sqrt (2 * Real.log (t : ℝ) / (n : ℝ)) ≤ ∑ τ ∈ Icc 1 u,
      if ucb1Arm d S τ ω = k then s * (S k τ ω - armMean P S k) else 0}
  have hsub : {ω | Real.sqrt (2 * Real.log (t : ℝ) / (ucb1PullCount d S k u ω : ℝ)) ≤
      s * (ucb1EmpMean d S k u ω - armMean P S k)} ⊆ ⋃ n ∈ Icc 1 u, An n := fun ω hω ↦ by
    refine Set.mem_iUnion₂.mpr ⟨ucb1PullCount d S k u ω,
      mem_Icc.mpr ⟨ucb1PullCount_pos_of_ge S hk (by omega) ω, ucb1PullCount_le d S k u ω⟩, rfl, ?_⟩
    have h2 : (ucb1PullCount d S k u ω : ℝ) =
        ∑ τ ∈ Icc 1 u, if ucb1Arm d S τ ω = k then (1 : ℝ) else 0 := by
      exact_mod_cast ucb1PullCount_eq_sum d S k u ω
    refine (mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg (ucb1PullCount d S k u ω))).trans_eq ?_
    rw [show (ucb1PullCount d S k u ω : ℝ) * (s * (ucb1EmpMean d S k u ω - armMean P S k)) =
      s * (ucb1EmpMean d S k u ω * (ucb1PullCount d S k u ω : ℝ)) -
        (s * armMean P S k) * (ucb1PullCount d S k u ω : ℝ) by ring,
      ucb1EmpMean_mul_pullCount d S k u ω, h2, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hcnt_eq : ∀ ω, (∑ τ ∈ Icc 1 u, if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then 1 else 0) =
      ucb1PullCount d S k u ω := fun ω ↦ by
    rw [ucb1PullCount_eq_sum]; exact Finset.sum_congr rfl fun τ hτ ↦ by simp only [hpred_eq τ hτ ω]
  have hAn_le : ∀ n ∈ Icc 1 u, P.real (An n) ≤ 1 / (t : ℝ) ^ 4 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    let c : ℝ := Real.sqrt (2 * Real.log (t : ℝ) / (n : ℝ))
    have hexp : Real.exp (-2 * (n : ℝ) * c ^ 2) = 1 / (t : ℝ) ^ 4 := by
      dsimp only [c]; rw [Real.sq_sqrt (by positivity),
        show -2 * (n : ℝ) * (2 * Real.log (t : ℝ) / (n : ℝ)) = -Real.log ((t : ℝ) ^ 4) by
          rw [Real.log_pow]; push_cast; field_simp; ring,
        Real.exp_neg, Real.exp_log (by positivity), one_div]
    cases bUpper
    · exact (prob_mono (P := P) (E := An n) (F := {ω | (∑ τ ∈ Icc 1 u,
        if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then 1 else 0) = n ∧ (n : ℝ) * c ≤ ∑ τ ∈ Icc 1 u,
          if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then armMean P S k - f (Z τ ω) else 0})
        fun ω hω ↦ ⟨(hcnt_eq ω).trans hω.1, hω.2.trans_eq (Finset.sum_congr rfl fun τ hτ ↦ by
          simp only [hpred_eq τ hτ ω, f, hZ_val k hk (mem_Icc.mp hτ).1 ω, s, Bool.false_eq_true,
            ↓reduceIte]; split_ifs <;> ring)⟩).trans (hexp ▸
        measureReal_predictable_pull_le_le hZ_meas hZ_indep hf_meas (fun z ↦ (z _).2) hμ
          hpred_meas n (c := c) (Real.sqrt_nonneg _))
    · exact (prob_mono (P := P) (E := An n) (F := {ω | (∑ τ ∈ Icc 1 u,
        if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then 1 else 0) = n ∧ (n : ℝ) * c ≤ ∑ τ ∈ Icc 1 u,
          if pred (τ - 1) (fun i ↦ Z i.1 ω) = true then f (Z τ ω) - armMean P S k else 0})
        fun ω hω ↦ ⟨(hcnt_eq ω).trans hω.1, hω.2.trans_eq (Finset.sum_congr rfl fun τ hτ ↦ by
          simp only [hpred_eq τ hτ ω, f, hZ_val k hk (mem_Icc.mp hτ).1 ω, s, ↓reduceIte]
          split_ifs <;> ring)⟩).trans (hexp ▸
        measureReal_predictable_pull_ge_le hZ_meas hZ_indep hf_meas (fun z ↦ (z _).2) hμ
          hpred_meas n (c := c) (Real.sqrt_nonneg _))
  refine ((prob_mono (P := P) hsub).trans ((measureReal_biUnion_finset_le (Icc 1 u) An).trans
    (Finset.sum_le_sum hAn_le))).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, show u + 1 - 1 = u by omega, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show (u : ℝ) ≤ (t : ℝ) by exact_mod_cast Nat.sub_le t 1)
    (by positivity)).trans_eq (by field_simp)
/-- Upper-tail concentration `ℙ(μ̄_k(t - 1) - μ_k ≥ √(2 log t / N_k(t - 1))) ≤ 1 / t^3`. -/
theorem ucb1_empMean_sub_armMean_tail_le {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {k t : ℕ} (hk : k ∈ Icc 1 d) (ht : d + 1 ≤ t) :
    P.real {ω | Real.sqrt (2 * Real.log (t : ℝ) / (ucb1PullCount d S k (t - 1) ω : ℝ)) ≤
      ucb1EmpMean d S k (t - 1) ω - armMean P S k} ≤ 1 / (t : ℝ) ^ 3 := by
  simpa using ucb1_signed_empMean_tail_le hb hk ht true
/-- Lower-tail concentration `ℙ(μ_k - μ̄_k(t - 1) ≥ √(2 log t / N_k(t - 1))) ≤ 1 / t^3`. -/
theorem ucb1_armMean_sub_empMean_tail_le {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {k t : ℕ} (hk : k ∈ Icc 1 d) (ht : d + 1 ≤ t) :
    P.real {ω | Real.sqrt (2 * Real.log (t : ℝ) / (ucb1PullCount d S k (t - 1) ω : ℝ)) ≤
      armMean P S k - ucb1EmpMean d S k (t - 1) ω} ≤ 1 / (t : ℝ) ^ 3 := by
  simpa only [Bool.false_eq_true, ↓reduceIte, show ∀ ω, (-1 : ℝ) *
    (ucb1EmpMean d S k (t - 1) ω - armMean P S k) = armMean P S k - ucb1EmpMean d S k (t - 1) ω
    from fun _ ↦ by ring] using ucb1_signed_empMean_tail_le hb hk ht false
/-- Expected pull-count bound `𝔼[N_k(H)] ≤ 8 log H / Δ_k^2 + (1 + π^2 / 3)` under UCB1. -/
theorem ucb1_expected_pullCount_le {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {k H : ℕ} (hk : k ∈ Icc 1 d)
    (hgap : 0 < armGap P d S k) (hH : 1 ≤ H) : ∫ ω, (ucb1PullCount d S k H ω : ℝ) ∂P ≤
      8 * Real.log (H : ℝ) / (armGap P d S k) ^ 2 + (1 + Real.pi ^ 2 / 3) := by
  obtain ⟨hNH, _⟩ := measurable_ucb1PullCount_and_empMean hb.arms_pos H
    fun j hj τ hτ ↦ hb.measurable_service j hj τ (mem_Icc.mp hτ).1
  have hN_int : Integrable (fun ω ↦ (ucb1PullCount d S k H ω : ℝ)) P := integrable_bdd P 0 (H : ℝ)
    ((measurable_of_countable _).comp (hNH k)) fun ω ↦
      ⟨Nat.cast_nonneg _, by exact_mod_cast ucb1PullCount_le d S k H ω⟩
  by_cases hHd : H ≤ d
  · have hle_one : ∀ ω, (ucb1PullCount d S k H ω : ℝ) ≤ 1 := fun ω ↦ by
      have : ucb1PullCount d S k H ω ≤ 1 := by
        rw [ucb1PullCount_eq_sum, Finset.sum_congr rfl fun τ hτ ↦
          show (if ucb1Arm d S τ ω = k then 1 else 0) = if τ = k then 1 else 0 by
            rw [ucb1Arm_of_le S (mem_Icc.mp hτ).1 ((mem_Icc.mp hτ).2.trans hHd) ω],
          Finset.sum_ite_eq' (Icc 1 H) k]; split_ifs <;> omega
      exact_mod_cast this
    have hint1 : ∫ ω, (ucb1PullCount d S k H ω : ℝ) ∂P ≤ 1 :=
      (integral_mono hN_int (integrable_const (1 : ℝ)) hle_one).trans_eq (by simp)
    have := Real.log_nonneg (by exact_mod_cast hH : (1 : ℝ) ≤ H)
    linarith [show 0 ≤ 8 * Real.log (H : ℝ) / (armGap P d S k) ^ 2 by positivity,
      show 0 ≤ Real.pi ^ 2 / 3 by positivity]
  · have hd_lt : d < H := by omega
    have hlog_pos : 0 < Real.log (H : ℝ) :=
      Real.log_pos (by have := hb.arms_pos; exact_mod_cast (by omega : 2 ≤ H))
    let ℓ : ℕ := Nat.ceil (8 * Real.log (H : ℝ) / (armGap P d S k) ^ 2)
    have hquot_pos : 0 < 8 * Real.log (H : ℝ) / (armGap P d S k) ^ 2 := by positivity
    have hℓ_ge : 8 * Real.log (H : ℝ) / (armGap P d S k) ^ 2 ≤ (ℓ : ℝ) := Nat.le_ceil _
    have hℓ_lt := Nat.ceil_lt_add_one hquot_pos.le
    let bp : ℕ → Ω → Prop := fun t ω ↦ ucb1Arm d S t ω = k ∧ ℓ ≤ ucb1PullCount d S k (t - 1) ω
    have hBt_meas : ∀ t ∈ Icc (d + 1) H, MeasurableSet {ω | bp t ω} := fun t ht ↦ by
      obtain ⟨ht1, _⟩ := mem_Icc.mp ht
      obtain ⟨hN, _⟩ := measurable_ucb1PullCount_and_empMean hb.arms_pos (t - 1)
        fun j hj τ hτ ↦ hb.measurable_service j hj τ (mem_Icc.mp hτ).1
      exact ((measurable_ucb1Arm_of_service hb.arms_pos (by omega : 1 ≤ t)
        fun j hj τ hτ ↦ hb.measurable_service j hj τ (mem_Icc.mp hτ).1)
        (measurableSet_singleton k)).inter (measurableSet_le measurable_const (hN k))
    obtain ⟨hbp_int, hbp_eq⟩ := integral_finset_sum_fn (P := P) (Icc (d + 1) H) fun t ht ↦
      (integral_ite_one (hBt_meas t ht)).1
    have hint_le := integral_mono_add hN_int (integrable_const (ℓ : ℝ)) hbp_int fun ω ↦ by
      refine (Nat.cast_le.mpr (ucb1PullCount_le_threshold_add_sum S hk
        (Nat.ceil_pos.mpr hquot_pos) hd_lt.le ω)).trans_eq ?_; push_cast; rfl
    rw [integral_const, probReal_univ, one_smul, hbp_eq,
      Finset.sum_congr rfl fun t ht ↦ (integral_ite_one (hBt_meas t ht)).2] at hint_le
    have hBt_prob : ∀ t ∈ Icc (d + 1) H, P.real {ω | bp t ω} ≤ 2 * ((1 : ℝ) / (t : ℝ) ^ 2) :=
      fun t ht ↦ by
        obtain ⟨ht_ge, ht_le⟩ := mem_Icc.mp ht
        obtain ⟨kStar, hkStar, hkStar_eq⟩ := exists_eq_optArmMean P hb.arms_pos S
        let E1 : Set Ω := {ω | Real.sqrt (2 * Real.log (t : ℝ) /
          (ucb1PullCount d S kStar (t - 1) ω : ℝ)) ≤
            armMean P S kStar - ucb1EmpMean d S kStar (t - 1) ω}
        let E2 : Set Ω := {ω | Real.sqrt (2 * Real.log (t : ℝ) /
          (ucb1PullCount d S k (t - 1) ω : ℝ)) ≤ ucb1EmpMean d S k (t - 1) ω - armMean P S k}
        have hBt_sub : {ω | bp t ω} ⊆ E1 ∪ E2 := fun ω ⟨harm, hcnt_ge⟩ ↦ by
          by_contra hnot; rw [Set.mem_union, not_or] at hnot; obtain ⟨h1, h2⟩ := hnot
          change ¬ (_ ≤ armMean P S kStar - ucb1EmpMean d S kStar (t - 1) ω) at h1
          change ¬ (_ ≤ ucb1EmpMean d S k (t - 1) ω - armMean P S k) at h2
          have h1' := lt_of_not_ge h1; have h2' := lt_of_not_ge h2
          have hidx := le_ucb1Index_ucb1Arm hb.arms_pos S ht_ge hkStar ω
          rw [harm, ucb1Index_def, ucb1Index_def] at hidx
          have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
          have hlog_t_le := Real.log_le_log ht_pos (Nat.cast_le.mpr ht_le)
          have hN_ge : 8 * Real.log (H : ℝ) / (armGap P d S k) ^ 2 ≤
              (ucb1PullCount d S k (t - 1) ω : ℝ) := hℓ_ge.trans (by exact_mod_cast hcnt_ge)
          have hN_pos := lt_of_lt_of_le hquot_pos hN_ge
          have hlog_nn := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t) : (1 : ℝ) ≤ t)
          have hdiv_le : 4 * (2 * Real.log (t : ℝ) / (ucb1PullCount d S k (t - 1) ω : ℝ)) ≤
              (armGap P d S k) ^ 2 := by
            rw [mul_div_assoc', div_le_iff₀ hN_pos]
            nlinarith [(div_le_iff₀ (sq_pos_of_pos hgap)).mp hN_ge]
          have hbon_le : 2 * Real.sqrt (2 * Real.log (t : ℝ) /
              (ucb1PullCount d S k (t - 1) ω : ℝ)) ≤ armGap P d S k := by
            nlinarith [Real.sq_sqrt (show 0 ≤ 2 * Real.log (t : ℝ) /
              (ucb1PullCount d S k (t - 1) ω : ℝ) by positivity), Real.sqrt_nonneg
              (2 * Real.log (t : ℝ) / (ucb1PullCount d S k (t - 1) ω : ℝ))]
          rw [armGap_def, ← hkStar_eq] at hbon_le; linarith
        have hunion := ((prob_mono (P := P) hBt_sub).trans (measureReal_union_le E1 E2)).trans
          (add_le_add (ucb1_armMean_sub_empMean_tail_le hb hkStar ht_ge)
            (ucb1_empMean_sub_armMean_tail_le hb hk ht_ge))
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
        linarith [div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (t : ℝ) ^ 2)
          (by nlinarith : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3)]
    have hzeta := sum_le_hasSum (Icc (d + 1) H) (fun _ _ ↦ by positivity) hasSum_zeta_two
    have hsum_ind : ∑ t ∈ Icc (d + 1) H, P.real {ω | bp t ω} ≤ Real.pi ^ 2 / 3 :=
      (Finset.sum_le_sum hBt_prob).trans ((Finset.mul_sum _ _ _).symm.le.trans
        ((mul_le_mul_of_nonneg_left hzeta (by norm_num)).trans_eq (by ring)))
    linarith
/-- Parametric logarithmic-horizon queue backlog bound under UCB1 for `Δ̃ ∈ (0, ω)` and `H ≥ 1`. -/
theorem ucb1Queue_stage1_bound {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {ΔTilde : ℝ} (hΔ0 : 0 < ΔTilde)
    (hΔω : ΔTilde < discreteSlack P d A S) {H : ℕ} (hH : 1 ≤ H) :
    (∑ t ∈ Icc 1 H, ∫ ω, ucb1Queue d A S t ω ∂P) / (H : ℝ) ≤
      2 / (discreteSlack P d A S - ΔTilde) + 8 * (d : ℝ) * Real.log (H : ℝ) / ΔTilde := by
  rcases eq_or_lt_of_le hH with rfl | hH_gt
  · simp only [Icc_self, sum_singleton, ucb1Queue_one, integral_zero, Nat.cast_one, div_one,
      Real.log_one, mul_zero, zero_div, add_zero]; have := sub_pos.mpr hΔω; positivity
  · let μTilde : ℝ := optArmMean P d S - ΔTilde
    have haux_eq : auxGap P d S μTilde = ΔTilde := by rw [auxGap_def]; dsimp only [μTilde]; ring
    have hμ_mem : μTilde ∈ Set.Icc (arrivalRate P A) (optArmMean P d S) :=
      ⟨by dsimp [μTilde]; rw [discreteSlack_def] at hΔω; linarith, by dsimp [μTilde]; linarith⟩
    have hred := armPolicyQueue_time_avg_le_of_pullCount hb
      (fun t ht ω ↦ ucb1Arm_mem_Icc hb.arms_pos S ht ω) (fun t ht ↦ measurable_ucb1Arm_of_service
        hb.arms_pos ht fun j hj τ hτ ↦ hb.measurable_service j hj τ (mem_Icc.mp hτ).1)
      (fun t ht ↦ indepFun_ucb1Arm_slot hb ht) hμ_mem (by rw [haux_eq]; exact sub_pos.mpr hΔω) hH_gt
    rw [← ucb1Queue_def, haux_eq] at hred; refine hred.trans (add_le_add_right ?_ _)
    let F := (Icc 1 d).filter (fun k ↦ ΔTilde ≤ armGap P d S k)
    obtain ⟨hopt, harr⟩ := bandit_means_mem_Icc hb
    have hΔ_lt_one : ΔTilde < 1 :=
      lt_of_lt_of_le hΔω (by rw [discreteSlack_def]; linarith [hopt.2, harr.1])
    have hconst_neg : 1 + Real.pi ^ 2 / 3 - 8 / ΔTilde ≤ 0 := by
      have : 8 < 8 / ΔTilde := by rw [lt_div_iff₀ hΔ0]; linarith
      nlinarith [Real.pi_le_four, Real.pi_pos]
    have hk_bound : ∀ k ∈ F, armGap P d S k * (∑ t ∈ Icc 1 (H - 1),
        ∫ ω, (∑ τ ∈ Icc 1 t, if ucb1Arm d S τ ω = k then (1 : ℝ) else 0) ∂P) ≤
        8 * (H : ℝ) * Real.log (H : ℝ) / ΔTilde := fun k hkF ↦ by
      obtain ⟨hk_Icc, hk_ge⟩ := Finset.mem_filter.mp hkF
      have hgap_k : 0 < armGap P d S k := lt_of_lt_of_le hΔ0 hk_ge
      have hgap_le_one : armGap P d S k ≤ 1 := by
        rw [armGap_def]; linarith [hopt.2, (armMean_mem_Icc hb hk_Icc).1]
      have ht_bound : ∀ t ∈ Icc 1 (H - 1), armGap P d S k *
          (∫ ω, (∑ τ ∈ Icc 1 t, if ucb1Arm d S τ ω = k then (1 : ℝ) else 0) ∂P) ≤
          (1 + Real.pi ^ 2 / 3) + 8 * Real.log (t : ℝ) / ΔTilde := fun t ht ↦ by
        obtain ⟨ht1, _⟩ := mem_Icc.mp ht
        rw [show (fun ω ↦ ∑ τ ∈ Icc 1 t, if ucb1Arm d S τ ω = k then (1 : ℝ) else 0) =
          fun ω ↦ (ucb1PullCount d S k t ω : ℝ) by
            ext ω; exact_mod_cast (ucb1PullCount_eq_sum d S k t ω).symm]
        have hmul := mul_le_mul_of_nonneg_left (ucb1_expected_pullCount_le hb hk_Icc hgap_k ht1)
          hgap_k.le
        have := hgap_k.ne'; rw [show armGap P d S k *
          (8 * Real.log (t : ℝ) / (armGap P d S k) ^ 2 + (1 + Real.pi ^ 2 / 3)) =
          8 * Real.log (t : ℝ) / armGap P d S k + (1 + Real.pi ^ 2 / 3) * armGap P d S k by
            field_simp] at hmul
        have := Real.log_nonneg (by exact_mod_cast ht1 : (1 : ℝ) ≤ t)
        linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * Real.log (t : ℝ)) hΔ0 hk_ge,
          mul_le_of_le_one_right (by positivity : 0 ≤ 1 + Real.pi ^ 2 / 3) hgap_le_one]
      rw [Finset.mul_sum]; refine (Finset.sum_le_sum ht_bound).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show H - 1 + 1 - 1 = H - 1 by omega, nsmul_eq_mul,
        show ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 by rw [Nat.cast_sub hH, Nat.cast_one],
        show ∑ x ∈ Icc 1 (H - 1), 8 * Real.log (x : ℝ) / ΔTilde =
          (8 / ΔTilde) * ∑ x ∈ Icc 1 (H - 1), Real.log (x : ℝ) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      nlinarith [mul_le_mul_of_nonneg_left (sum_Icc_log_le hH) (show 0 ≤ 8 / ΔTilde by positivity),
        show (8 / ΔTilde) * ((H : ℝ) * Real.log (H : ℝ) - (H : ℝ) + 1) =
          8 * (H : ℝ) * Real.log (H : ℝ) / ΔTilde - ((H : ℝ) - 1) * (8 / ΔTilde) by ring]
    have hF_card : (F.card : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp) : F.card ≤ d)
    have := Real.log_nonneg (by exact_mod_cast hH : (1 : ℝ) ≤ H)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (H : ℝ))]
    refine (Finset.sum_le_sum hk_bound).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hF_card (by positivity)).trans_eq (by ring)
/-- Optimized logarithmic-horizon queue backlog bound under UCB1 for `ω > 0` and `H ≥ 1`. -/
theorem ucb1Queue_stage1_opt_bound {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) (hω : 0 < discreteSlack P d A S) {H : ℕ} (hH : 1 ≤ H) :
    (∑ t ∈ Icc 1 H, ∫ ω, ucb1Queue d A S t ω ∂P) / (H : ℝ) ≤
      2 / discreteSlack P d A S * (1 + 2 * Real.sqrt ((d : ℝ) * Real.log (H : ℝ))) ^ 2 ∧
    2 / discreteSlack P d A S * (1 + 2 * Real.sqrt ((d : ℝ) * Real.log (H : ℝ))) ^ 2 ≤
      4 / discreteSlack P d A S * (1 + 4 * (d : ℝ) * Real.log (H : ℝ)) := by
  let u : ℝ := 2 * Real.sqrt ((d : ℝ) * Real.log (H : ℝ))
  have hlog_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH)
  have hu_sq : u ^ 2 = 4 * (d : ℝ) * Real.log (H : ℝ) := by
    dsimp only [u]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hH with rfl | hH_gt
    · simp only [Icc_self, sum_singleton, ucb1Queue_one, integral_zero, Nat.cast_one, div_one]
      positivity
    · have := Real.log_pos (by exact_mod_cast hH_gt : (1 : ℝ) < H)
      have : (0 : ℝ) < (d : ℝ) := by have := hb.arms_pos; positivity
      have hu_pos : 0 < u := by dsimp only [u]; positivity
      let ΔTilde : ℝ := discreteSlack P d A S * u / (1 + u)
      have hΔω : ΔTilde < discreteSlack P d A S := by
        dsimp only [ΔTilde]; rw [div_lt_iff₀ (by positivity)]; nlinarith
      refine (ucb1Queue_stage1_bound hb (by dsimp only [ΔTilde]; positivity) hΔω hH).trans_eq ?_
      dsimp only [ΔTilde]; rw [show 8 * (d : ℝ) * Real.log (H : ℝ) = 2 * u ^ 2 by linarith [hu_sq]]
      have := hω.ne'; have := hu_pos.ne'; have : 1 + u ≠ 0 := by positivity
      field_simp; ring
  · have hquad : (1 + u) ^ 2 ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (1 - u)]
    rw [hu_sq] at hquad; exact (mul_le_mul_of_nonneg_left hquad (by positivity)).trans_eq (by ring)
end UCB1Bounds
end Papers.arxiv_2512_12016
