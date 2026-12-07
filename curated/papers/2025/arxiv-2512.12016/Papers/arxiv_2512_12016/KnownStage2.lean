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

public import Papers.arxiv_2512_12016.KnownStage1
public import Papers.arxiv_2512_12016.AnalyticLemmas
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Quadratic Lyapunov Drift and Known-Slack Queue Bounds under UCB1

Formalizes Section IV and Appendices E.2–E.3 of Mevan Wijewardena, Kamiar Asgari, and Michael J.
Neely, *Bandit-Based Rate Adaptation for a Single-Server Queue* (`arXiv:2512.12016v2`):
* `\label{lem:drift-t<kappa}` (`main.tex:1878-1913`) -> `ucb1Queue_drift_le_of_le_arms`
* `\label{lem:drift-t>kappa}` (`main.tex:1916-2061`) -> `ucb1Queue_drift_le_of_gt_arms`
* `\label{lem:H2-sum}` (`main.tex:2066-2156`) -> `stage2Bonus`, `sum_stage2_bonus_sq_le`
* `\label{thm:stage2}` (`main.tex:716-732`, `2160-2265`) -> `ucb1Queue_stage2_bound`
* `\label{thm:main_known}` (`main.tex:748-758`, `2266-2478`) -> `ucb1Queue_known_slack_bound`
-/
public section
namespace Papers.arxiv_2512_12016
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

private lemma integrable_bdd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (a b : ℝ) (hf : Measurable f)
    (hbdd : ∀ ω, a ≤ f ω ∧ f ω ≤ b) : Integrable f P :=
  Integrable.of_mem_Icc a b hf.aemeasurable (Filter.Eventually.of_forall hbdd)
private lemma integral_finset_sum_fn {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    have ha_i := hf a (mem_insert_self a s)
    have he : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun _ ↦ sum_insert ha
    exact ⟨he ▸ ha_i.add h1, by rw [he, integral_add ha_i h1, sum_insert ha, h2]⟩
private lemma indepFun_of_comap {Ω α β γ : Type*} [mΩ : MeasurableSpace Ω] [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ] {P : Measure Ω} {hist : Ω → α} {cur : Ω → β}
    (f : Ω → γ) (hind : IndepFun hist cur P)
    (hf : ∀ [m : MeasurableSpace Ω], @Measurable Ω α m mα hist → @Measurable Ω γ m mγ f) :
    IndepFun f cur P := by
  rw [IndepFun_iff_Indep] at hind ⊢; exact indep_of_indep_of_le_left hind
    (@hf (MeasurableSpace.comap hist mα) (Measurable.of_comap_le le_rfl)).comap_le
private lemma measurable_selected {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {f : ℕ → Ω → ℝ}
    {K : Ω → ℕ} (hK_mem : ∀ ω, K ω ∈ Icc 1 d) (hK_meas : Measurable K)
    (hf_meas : ∀ k ∈ Icc 1 d, Measurable (f k)) : Measurable (fun ω ↦ f (K ω) ω) :=
  (show (fun ω ↦ f (K ω) ω) = fun ω ↦ ∑ k ∈ Icc 1 d, if K ω = k then f k ω else 0 by
    ext ω; rw [sum_ite_eq (Icc 1 d) (K ω)]; simp [hK_mem ω]) ▸ Finset.measurable_sum _ fun k hk ↦
      Measurable.ite (hK_meas (measurableSet_singleton k)) (hf_meas k hk) measurable_const
private lemma measurable_ucb1Arm_of_bandit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} (hb : IsIIDDiscreteBanditQueue P d A S) {t : ℕ}
    (ht : 1 ≤ t) : Measurable (ucb1Arm d S t) := by
  by_cases hle : t ≤ d
  · exact (funext fun ω ↦ ucb1Arm_of_le S ht hle ω) ▸ measurable_const
  · obtain ⟨hN, hM⟩ := measurable_ucb1PullCount_and_empMean hb.arms_pos (t - 1)
      fun k hk τ hτ ↦ hb.measurable_service k hk τ (mem_Icc.mp hτ).1
    exact (show ucb1Arm d S t = fun ω ↦ selectMaxArm d fun k ↦ ucb1Index d S k t ω by
      ext ω; exact ucb1Arm_of_gt S (by omega) ω) ▸ measurable_selectMaxArm d fun k _ ↦
        (funext fun ω ↦ ucb1Index_def d S k t ω) ▸ (hM k).add ((measurable_from_nat
          (f := fun a : ℕ ↦ Real.sqrt (2 * Real.log (t : ℝ) / (a : ℝ)))).comp (hN k))
private lemma measurable_ucb1Queue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} (hb : IsIIDDiscreteBanditQueue P d A S) (t : ℕ) :
    Measurable (ucb1Queue d A S t) :=
  ucb1Queue_def d A S ▸ armPolicyQueue_def A S (ucb1Arm d S) ▸ measurable_discreteQueueBacklog t
    (fun s hs _ ↦ hb.measurable_arrival s hs) fun s hs _ ↦ measurable_selected
      (ucb1Arm_mem_Icc hb.arms_pos S hs) (measurable_ucb1Arm_of_bandit hb hs)
      fun k hk ↦ hb.measurable_service k hk s hs
private lemma ucb1Queue_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} (hb : IsIIDDiscreteBanditQueue P d A S) {t : ℕ}
    (ht : 1 ≤ t) (ω : Ω) : 0 ≤ ucb1Queue d A S t ω ∧ ucb1Queue d A S t ω ≤ (t : ℝ) :=
  ucb1Queue_def d A S ▸ armPolicyQueue_def A S (ucb1Arm d S) ▸
    ⟨discreteQueueBacklog_nonneg _ _ t ω, (discreteQueueBacklog_le_sub_one
      (fun s hs ω' ↦ (hb.arrival_mem_Icc s hs ω').2) (fun s hs ω' ↦ (hb.service_mem_Icc _
        (ucb1Arm_mem_Icc hb.arms_pos S hs ω') s hs ω').1) ht ω).trans (by linarith)⟩
private lemma measurable_and_bdd_ucb1Bonus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} (hb : IsIIDDiscreteBanditQueue P d A S) {t : ℕ}
    (ht : d + 1 ≤ t) : Measurable (fun ω ↦ Real.sqrt (2 * Real.log (t : ℝ) /
      (ucb1PullCount d S (ucb1Arm d S t ω) (t - 1) ω : ℝ))) ∧ ∀ ω, 0 ≤ Real.sqrt (2 * Real.log
        (t : ℝ) / (ucb1PullCount d S (ucb1Arm d S t ω) (t - 1) ω : ℝ)) ∧ Real.sqrt (2 * Real.log
        (t : ℝ) / (ucb1PullCount d S (ucb1Arm d S t ω) (t - 1) ω : ℝ)) ≤
        Real.sqrt (2 * Real.log (t : ℝ)) := by
  have ht1 : 1 ≤ t := by omega
  obtain ⟨hN_m, _⟩ := measurable_ucb1PullCount_and_empMean hb.arms_pos (t - 1)
    fun k hk τ hτ ↦ hb.measurable_service k hk τ (mem_Icc.mp hτ).1
  refine ⟨measurable_selected (f := fun k ω ↦ Real.sqrt (2 * Real.log (t : ℝ) / (ucb1PullCount d S
      k (t - 1) ω : ℝ))) (ucb1Arm_mem_Icc hb.arms_pos S ht1) (measurable_ucb1Arm_of_bandit hb ht1)
      (fun k _ ↦ (measurable_from_nat (f := fun a : ℕ ↦ Real.sqrt (2 * Real.log (t : ℝ) /
        (a : ℝ)))).comp (hN_m k)), fun ω ↦ ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (div_le_self
    (mul_nonneg zero_le_two (Real.log_nonneg (by exact_mod_cast ht1))) (Nat.one_le_cast.mpr
      (ucb1PullCount_pos_of_ge S (ucb1Arm_mem_Icc hb.arms_pos S ht1 ω) (by omega) ω)))⟩⟩
section DriftLemmas
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
private lemma bandit_means_mem_Icc {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) :
    optArmMean P d S ∈ Set.Icc (0 : ℝ) 1 ∧ arrivalRate P A ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨kStar, hkStar, heq⟩ := exists_eq_optArmMean P hb.arms_pos S
  have hint := integrable_bdd P 0 1 (hb.measurable_arrival 1 le_rfl) (hb.arrival_mem_Icc 1 le_rfl)
  exact ⟨heq ▸ armMean_mem_Icc hb hkStar, arrivalRate_def P A ▸
    ⟨integral_nonneg fun ω ↦ (hb.arrival_mem_Icc 1 le_rfl ω).1, (integral_mono hint
      (integrable_const (1 : ℝ)) fun ω ↦ (hb.arrival_mem_Icc 1 le_rfl ω).2).trans_eq (by simp)⟩⟩
private lemma ucb1Queue_sq_drift_le {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {t : ℕ} (ht : 1 ≤ t) :
    1 / 2 * (∫ ω, (ucb1Queue d A S (t + 1) ω) ^ 2 ∂P) -
        1 / 2 * (∫ ω, (ucb1Queue d A S t ω) ^ 2 ∂P) ≤
      1 / 2 + ∫ ω, ucb1Queue d A S t ω * (arrivalRate P A - armMean P S (ucb1Arm d S t ω)) ∂P := by
  have hQ_sq_int : ∀ n, 1 ≤ n → Integrable (fun ω ↦ (ucb1Queue d A S n ω) ^ 2) P := fun n hn ↦
    integrable_bdd P 0 ((n : ℝ) ^ 2) ((measurable_ucb1Queue hb n).pow_const 2) fun ω ↦
      ⟨sq_nonneg _, pow_le_pow_left₀ (ucb1Queue_mem_Icc hb hn ω).1 (ucb1Queue_mem_Icc hb hn ω).2 2⟩
  let Qk : ℕ → Ω → ℝ := fun k ω ↦ if ucb1Arm d S t ω = k then ucb1Queue d A S t ω else 0
  let Dk : ℕ → Ω → ℝ := fun k ω ↦ A t ω - S k t ω
  have hQk_m : ∀ k, Measurable (Qk k) := fun k ↦ Measurable.ite
    ((measurable_ucb1Arm_of_bandit hb ht) (measurableSet_singleton k))
    (measurable_ucb1Queue hb t) measurable_const
  have hDk_m : ∀ k ∈ Icc 1 d, Measurable (Dk k) := fun k hk ↦
    (hb.measurable_arrival t ht).sub (hb.measurable_service k hk t ht)
  have hQk_int : ∀ k, Integrable (Qk k) P := fun k ↦ integrable_bdd P 0 (t : ℝ) (hQk_m k) fun ω ↦
    by dsimp only [Qk]; split_ifs; exacts [ucb1Queue_mem_Icc hb ht ω, ⟨le_rfl, by positivity⟩]
  have hQD_int : ∀ k ∈ Icc 1 d, Integrable (fun ω ↦ Qk k ω * Dk k ω) P := fun k hk ↦
    integrable_bdd P (-(t : ℝ)) (t : ℝ) ((hQk_m k).mul (hDk_m k hk)) fun ω ↦ by
      have hA := hb.arrival_mem_Icc t ht ω; have hS := hb.service_mem_Icc k hk t ht ω
      have hQ := ucb1Queue_mem_Icc hb ht ω; dsimp only [Qk, Dk]
      split_ifs <;> constructor <;> nlinarith [hA.1, hA.2, hS.1, hS.2, hQ.1, hQ.2]
  obtain ⟨hQD_sum_int, hQD_sum_eq⟩ := integral_finset_sum_fn (P := P) (Icc 1 d) hQD_int
  have hmono := (integral_mono (hQ_sq_int (t + 1) (by omega))
    (((hQ_sq_int t ht).add (integrable_const (1 : ℝ))).add (hQD_sum_int.const_mul 2)) fun ω ↦ by
      have hstep := ucb1Queue_def d A S ▸ armPolicyQueue_def A S (ucb1Arm d S) ▸
        sq_discreteQueueBacklog_succ_le A (fun s ω' ↦ S (ucb1Arm d S s ω') s ω') ht ω
      have hsum_eq : (∑ k ∈ Icc 1 d, Qk k ω * Dk k ω) =
          ucb1Queue d A S t ω * (A t ω - S (ucb1Arm d S t ω) t ω) := by
        dsimp only [Qk, Dk]; simp_rw [ite_mul, zero_mul, sum_ite_eq (Icc 1 d) (ucb1Arm d S t ω)]
        simp [ucb1Arm_mem_Icc hb.arms_pos S ht ω]
      have hA := hb.arrival_mem_Icc t ht ω
      have hS := hb.service_mem_Icc _ (ucb1Arm_mem_Icc hb.arms_pos S ht ω) t ht ω
      change (ucb1Queue d A S (t + 1) ω) ^ 2 ≤ (ucb1Queue d A S t ω) ^ 2 + 1 +
        2 * ∑ k ∈ Icc 1 d, Qk k ω * Dk k ω
      rw [hsum_eq]; nlinarith [hA.1, hA.2, hS.1, hS.2]).trans_eq (integral_add
        ((hQ_sq_int t ht).add (integrable_const (1 : ℝ))) (hQD_sum_int.const_mul 2))
  change (∫ ω, (ucb1Queue d A S (t + 1) ω) ^ 2 ∂P) ≤ (∫ ω, (ucb1Queue d A S t ω) ^ 2 + 1 ∂P) +
    ∫ ω, 2 * ∑ k ∈ Icc 1 d, Qk k ω * Dk k ω ∂P at hmono
  rw [integral_add (hQ_sq_int t ht) (integrable_const (1 : ℝ)), integral_const, probReal_univ,
    one_smul, integral_const_mul, hQD_sum_eq] at hmono
  have hd_pos := hb.arms_pos
  have hterm_eval : ∀ k ∈ Icc 1 d, ∫ ω, Qk k ω * Dk k ω ∂P =
      ∫ ω, Qk k ω * (arrivalRate P A - armMean P S k) ∂P := fun k hk ↦ by
    have hind_Q : IndepFun (Qk k) (fun ω ↦ (A t ω, fun j : Icc 1 d ↦ S j.1 t ω)) P :=
      (show Qk k = fun ω ↦ if ucb1Arm d S t ω = k then discreteQueueBacklog A
          (fun s ω' ↦ S (ucb1Arm d S s ω') s ω') t ω else 0 by
        ext ω; simp only [Qk, ucb1Queue_def, armPolicyQueue_def]) ▸
      indepFun_of_comap _ (indepFun_ucb1Arm_slot hb ht) fun hself ↦
        let hK_m : ∀ s, 1 ≤ s → s ≤ t → Measurable (ucb1Arm d S s) := fun s hs1 hs2 ↦
          (measurable_pi_apply (⟨s, mem_Icc.mpr ⟨hs1, hs2⟩⟩ : Icc 1 t)).comp
            (measurable_snd.comp hself)
        Measurable.ite (hK_m t ht le_rfl (measurableSet_singleton k))
          (measurable_discreteQueueBacklog t (fun s hs _ ↦ measurable_fst.comp
            ((measurable_pi_apply (⟨s, mem_Icc.mpr ⟨hs, by omega⟩⟩ : Icc 1 (t - 1))).comp
              (measurable_fst.comp hself)))
            fun s hs hlt ↦ measurable_selected (f := fun j ω' ↦ S j s ω')
              (ucb1Arm_mem_Icc hd_pos S hs) (hK_m s hs hlt.le) fun j hj ↦ (measurable_pi_apply
                (⟨j, hj⟩ : Icc 1 d)).comp (measurable_snd.comp ((measurable_pi_apply
                  (⟨s, mem_Icc.mpr ⟨hs, by omega⟩⟩ : Icc 1 (t - 1))).comp
                    (measurable_fst.comp hself)))) measurable_const
    have hind : IndepFun (Qk k) (Dk k) P := (hind_Q.comp measurable_id (show Measurable
      (fun p : ℝ × (Icc 1 d → ℝ) ↦ p.1 - p.2 ⟨k, hk⟩) by fun_prop)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl) (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [show (∫ ω, Qk k ω * Dk k ω ∂P) = (∫ ω, Qk k ω ∂P) * ∫ ω, Dk k ω ∂P from
        hind.integral_mul_eq_mul_integral (hQk_m k).aestronglyMeasurable
          (hDk_m k hk).aestronglyMeasurable, integral_mul_const]; congr 1
    rw [integral_sub (integrable_bdd P 0 1 (hb.measurable_arrival t ht) (hb.arrival_mem_Icc t ht))
      (integrable_bdd P 0 1 (hb.measurable_service k hk t ht) (hb.service_mem_Icc k hk t ht)),
      (hb.identDistrib_arrival t ht).integral_eq, (hb.identDistrib_service k hk t ht).integral_eq,
      ← arrivalRate_def, ← armMean_def]
  obtain ⟨_, hQm_eq⟩ := integral_finset_sum_fn (P := P) (Icc 1 d) fun k _ ↦
    (hQk_int k).mul_const (arrivalRate P A - armMean P S k)
  rw [sum_congr rfl hterm_eval, ← hQm_eq, show (fun ω ↦ ∑ k ∈ Icc 1 d, Qk k ω *
    (arrivalRate P A - armMean P S k)) = fun ω ↦ ucb1Queue d A S t ω * (arrivalRate P A -
      armMean P S (ucb1Arm d S t ω)) by ext ω; dsimp only [Qk]; simp_rw [ite_mul, zero_mul,
        sum_ite_eq (Icc 1 d) (ucb1Arm d S t ω)]; simp [ucb1Arm_mem_Icc hd_pos S ht ω]] at hmono
  linarith
/-- Single-slot quadratic Lyapunov drift bound during initial arm exploration `1 ≤ t ≤ d`. -/
theorem ucb1Queue_drift_le_of_le_arms {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {t : ℕ} (ht : t ∈ Icc 1 d) :
    1 / 2 * (∫ ω, (ucb1Queue d A S (t + 1) ω) ^ 2 ∂P) -
        1 / 2 * (∫ ω, (ucb1Queue d A S t ω) ^ 2 ∂P) ≤
      1 / 2 - discreteSlack P d A S * (∫ ω, ucb1Queue d A S t ω ∂P) +
        ∫ ω, ucb1Queue d A S t ω * (optArmMean P d S - armMean P S t) ∂P := by
  obtain ⟨ht1, htd⟩ := mem_Icc.mp ht; have hbase := ucb1Queue_sq_drift_le hb ht1
  have hQ_int := integrable_bdd P 0 (t : ℝ) (measurable_ucb1Queue hb t) (ucb1Queue_mem_Icc hb ht1)
  have heq : (fun ω ↦ ucb1Queue d A S t ω * (arrivalRate P A - armMean P S (ucb1Arm d S t ω))) =
      fun ω ↦ -discreteSlack P d A S * ucb1Queue d A S t ω +
        ucb1Queue d A S t ω * (optArmMean P d S - armMean P S t) := by
    ext ω; rw [ucb1Arm_of_le S ht1 htd ω, discreteSlack_def]; ring
  rw [heq, integral_add (hQ_int.const_mul _) (hQ_int.mul_const _), integral_const_mul] at hbase
  linarith
private lemma prob_compl_ucb1GoodEvent_le {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {t : ℕ} (ht : d + 1 ≤ t) :
    P.real (ucb1GoodEvent P d S t)ᶜ ≤ 2 * (d : ℝ) / (t : ℝ) ^ 3 := by
  let Eup : ℕ → Set Ω := fun k ↦ {ω | Real.sqrt (2 * Real.log (t : ℝ) /
    (ucb1PullCount d S k (t - 1) ω : ℝ)) ≤ ucb1EmpMean d S k (t - 1) ω - armMean P S k}
  let Elow : ℕ → Set Ω := fun k ↦ {ω | Real.sqrt (2 * Real.log (t : ℝ) /
    (ucb1PullCount d S k (t - 1) ω : ℝ)) ≤ armMean P S k - ucb1EmpMean d S k (t - 1) ω}
  have hsub : (ucb1GoodEvent P d S t)ᶜ ⊆ ⋃ k ∈ Icc 1 d, (Eup k ∪ Elow k) := fun ω hbad ↦ by
    by_contra hnot; apply hbad; rw [mem_ucb1GoodEvent_iff]; intro k hk
    have hk_not : ω ∉ Eup k ∪ Elow k := fun hmem ↦ hnot (Set.mem_iUnion₂.mpr ⟨k, hk, hmem⟩)
    rw [Set.mem_union, not_or] at hk_not; rw [ucb1Index_def]
    constructor <;> linarith [lt_of_not_ge (show ¬ (Real.sqrt _ ≤ ucb1EmpMean d S k (t - 1) ω -
      armMean P S k) from hk_not.1), lt_of_not_ge (show ¬ (Real.sqrt _ ≤ armMean P S k -
        ucb1EmpMean d S k (t - 1) ω) from hk_not.2)]
  refine ((measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le
    (Icc 1 d) fun k ↦ Eup k ∪ Elow k).trans (sum_le_sum fun k hk ↦ (measureReal_union_le
      (Eup k) (Elow k)).trans (add_le_add (ucb1_empMean_sub_armMean_tail_le hb hk ht)
        (ucb1_armMean_sub_empMean_tail_le hb hk ht))))).trans_eq ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
/-- Single-slot quadratic Lyapunov drift bound for post-initialization slots `t ≥ d + 1`. -/
theorem ucb1Queue_drift_le_of_gt_arms {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {t : ℕ} (ht : d + 1 ≤ t) :
    1 / 2 * (∫ ω, (ucb1Queue d A S (t + 1) ω) ^ 2 ∂P) -
        1 / 2 * (∫ ω, (ucb1Queue d A S t ω) ^ 2 ∂P) ≤
      1 / 2 - discreteSlack P d A S * (∫ ω, ucb1Queue d A S t ω ∂P) + 4 * (d : ℝ) / (t : ℝ) ^ 2 +
        2 * ∫ ω, ucb1Queue d A S t ω * Real.sqrt (2 * Real.log (t : ℝ) /
          (ucb1PullCount d S (ucb1Arm d S t ω) (t - 1) ω : ℝ)) ∂P := by
  classical
  have ht1 : 1 ≤ t := by omega
  have hQ_m := measurable_ucb1Queue hb t
  have hQ_int := integrable_bdd P 0 (t : ℝ) hQ_m (ucb1Queue_mem_Icc hb ht1)
  obtain ⟨hbon_m, hbon_b⟩ := measurable_and_bdd_ucb1Bonus hb ht
  let bon : Ω → ℝ := fun ω ↦ Real.sqrt (2 * Real.log (t : ℝ) /
    (ucb1PullCount d S (ucb1Arm d S t ω) (t - 1) ω : ℝ))
  have hQB_int : Integrable (fun ω ↦ ucb1Queue d A S t ω * bon ω) P :=
    integrable_bdd P 0 ((t : ℝ) * Real.sqrt (2 * Real.log (t : ℝ))) (hQ_m.mul hbon_m) fun ω ↦
      ⟨mul_nonneg (ucb1Queue_mem_Icc hb ht1 ω).1 (hbon_b ω).1,
        mul_le_mul (ucb1Queue_mem_Icc hb ht1 ω).2 (hbon_b ω).2 (hbon_b ω).1 (by positivity)⟩
  have hQm_int : Integrable (fun ω ↦ ucb1Queue d A S t ω *
      (arrivalRate P A - armMean P S (ucb1Arm d S t ω))) P :=
    integrable_bdd P (-(t : ℝ)) (t : ℝ) (hQ_m.mul (measurable_selected
      (f := fun k _ ↦ arrivalRate P A - armMean P S k) (ucb1Arm_mem_Icc hb.arms_pos S ht1)
      (measurable_ucb1Arm_of_bandit hb ht1) fun _ _ ↦ measurable_const)) fun ω ↦ by
      obtain ⟨_, harr⟩ := bandit_means_mem_Icc hb; have hQ := ucb1Queue_mem_Icc hb ht1 ω
      have hμk := armMean_mem_Icc hb (ucb1Arm_mem_Icc hb.arms_pos S ht1 ω)
      constructor <;> nlinarith [harr.1, harr.2, hμk.1, hμk.2, hQ.1, hQ.2]
  let bad := (ucb1GoodEvent P d S t)ᶜ
  have hbad_m : MeasurableSet bad := (measurableSet_ucb1GoodEvent P hb.arms_pos t
    fun k hk τ hτ ↦ hb.measurable_service k hk τ (mem_Icc.mp hτ).1).compl
  obtain ⟨kStar, hkStar, hkStar_eq⟩ := exists_eq_optArmMean P hb.arms_pos S
  have hf1 : Integrable (fun ω ↦ -discreteSlack P d A S * ucb1Queue d A S t ω) P :=
    hQ_int.const_mul (-discreteSlack P d A S)
  have hf2 : Integrable (fun ω ↦ 2 * (t : ℝ) * bad.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    ((integrable_const (1 : ℝ)).indicator hbad_m).const_mul (2 * (t : ℝ))
  have hf3 : Integrable (fun ω ↦ 2 * (ucb1Queue d A S t ω * bon ω)) P := hQB_int.const_mul 2
  have hmono := (integral_mono hQm_int ((hf1.add hf2).add hf3) fun ω ↦ by
    dsimp only [Pi.add_apply]
    have hQ := ucb1Queue_mem_Icc hb ht1 ω; have hK_mem := ucb1Arm_mem_Icc hb.arms_pos S ht1 ω
    by_cases hgood : ω ∈ ucb1GoodEvent P d S t
    · rw [Set.indicator_of_notMem (fun hc : ω ∈ bad ↦ hc hgood), mul_zero, add_zero]
      have hg := (mem_ucb1GoodEvent_iff P d S t ω).mp hgood
      have hdr : arrivalRate P A - armMean P S (ucb1Arm d S t ω) ≤
          -discreteSlack P d A S + 2 * bon ω := by
        dsimp only [bon]; rw [discreteSlack_def, ← hkStar_eq]
        linarith [(hg _ hK_mem).1, (hg kStar hkStar).2,
          le_ucb1Index_ucb1Arm hb.arms_pos S ht hkStar ω]
      nlinarith [mul_le_mul_of_nonneg_left hdr hQ.1]
    · rw [Set.indicator_of_mem (hgood : ω ∈ bad), mul_one, discreteSlack_def]
      nlinarith [(bandit_means_mem_Icc hb).1.2, (armMean_mem_Icc hb hK_mem).1, (hbon_b ω).1,
        hQ.1, hQ.2]).trans_eq
    ((integral_add (hf1.add hf2) hf3).trans (congrArg (· + _) (integral_add hf1 hf2)))
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_indicator_const _ hbad_m, smul_eq_mul, mul_one] at hmono
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hprob_mul : 2 * (t : ℝ) * P.real bad ≤ 4 * (d : ℝ) / (t : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (prob_compl_ucb1GoodEvent_le hb ht) (by positivity)).trans_eq
      (by field_simp; ring)
  linarith [ucb1Queue_sq_drift_le hb ht1]
end DriftLemmas
/-- Per-slot confidence-width term `h(t)` in the quadratic Lyapunov drift decomposition under UCB1:
`μ* - μ_t` for `1 ≤ t ≤ d`, and `2 √(2 log t / N_{K(t)}(t - 1))` for `t ≥ d + 1`. -/
noncomputable def stage2Bonus {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d : ℕ)
    (S : ℕ → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  if t = 0 then 0 else if t ≤ d then optArmMean P d S - armMean P S t
  else 2 * Real.sqrt (2 * Real.log (t : ℝ) / (ucb1PullCount d S (ucb1Arm d S t ω) (t - 1) ω : ℝ))
lemma stage2Bonus_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (S : ℕ → ℕ → Ω → ℝ) {t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ d) (ω : Ω) :
    stage2Bonus P d S t ω = optArmMean P d S - armMean P S t := by
  simp [stage2Bonus, show t ≠ 0 by omega, htd]
lemma stage2Bonus_of_gt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (S : ℕ → ℕ → Ω → ℝ) {t : ℕ} (ht : d + 1 ≤ t) (ω : Ω) : stage2Bonus P d S t ω =
      2 * Real.sqrt (2 * Real.log (t : ℝ) /
        (ucb1PullCount d S (ucb1Arm d S t ω) (t - 1) ω : ℝ)) := by
  simp [stage2Bonus, show t ≠ 0 by omega, show ¬ t ≤ d by omega]
private lemma harmonic_sum_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Icc 1 n, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [sum_Icc_succ_top (by omega)]; have hm : (0 : ℝ) < (m : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm (by positivity : (0 : ℝ) < (m : ℝ) + 1))
    rw [Real.log_div hm.ne' (by positivity),
      show (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) by field_simp; ring] at hlog
    push_cast; linarith
private lemma sum_inv_sq_Icc_le {d H : ℕ} (hd : 1 ≤ d) :
    ∑ t ∈ Icc (d + 1) H, (1 : ℝ) / (t : ℝ) ^ 2 ≤ 1 / (d : ℝ) := by
  have h1 : ∀ x : ℝ, 0 < x → 1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := fun x hx ↦ by
    rw [show 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) by field_simp; ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  by_cases hle : H ≤ d
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  · suffices htel : ∀ n, d + 1 ≤ n → ∑ t ∈ Icc (d + 1) n, (1 : ℝ) / (t : ℝ) ^ 2 ≤
        1 / (d : ℝ) - 1 / (n : ℝ) from (htel H (by omega)).trans (sub_le_self _ (by positivity))
    intro n hn; induction n, hn using Nat.le_induction with
    | base => rw [Icc_self, sum_singleton]; push_cast; exact h1 (d : ℝ) (by positivity)
    | succ m _ ih => rw [sum_Icc_succ_top (by omega)]; push_cast
                     linarith [h1 (m : ℝ) (by exact_mod_cast (by omega : 0 < m))]
private lemma integral_rpow_three_fourths_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_int : Integrable Z P)
    (hZ34_int : Integrable (fun ω ↦ (Z ω) ^ ((3 : ℝ) / 4)) P) :
    (∫ ω, (Z ω) ^ ((3 : ℝ) / 4) ∂P) ≤ (∫ ω, Z ω ∂P) ^ ((3 : ℝ) / 4) := by
  have hM : ∀ {M : ℝ}, 0 < M → (∫ ω, (Z ω) ^ ((3 : ℝ) / 4) ∂P) ≤
      3 / 4 * M ^ (-(1 : ℝ) / 4) * (∫ ω, Z ω ∂P) + 1 / 4 * M ^ ((3 : ℝ) / 4) := fun {M} hM ↦ by
    have hpt : ∀ ω, (Z ω) ^ ((3 : ℝ) / 4) ≤ 3 / 4 * M ^ (-(1 : ℝ) / 4) * Z ω +
        1 / 4 * M ^ ((3 : ℝ) / 4) := fun ω ↦ by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 3 / 4) (w₂ := 1 / 4)
        (p₁ := Z ω / M) (p₂ := 1) (by norm_num) (by norm_num) (div_nonneg (hZ_nn ω) hM.le)
        zero_le_one (by norm_num)
      rw [Real.one_rpow, mul_one, Real.div_rpow (hZ_nn ω) hM.le,
        div_le_iff₀ (Real.rpow_pos_of_pos hM _)] at hgm
      exact hgm.trans_eq (by rw [show M ^ ((3 : ℝ) / 4) = M ^ (-(1 : ℝ) / 4) * M by
        rw [← Real.rpow_add_one hM.ne']; norm_num]; field_simp [hM.ne'])
    have hmono := (integral_mono hZ34_int ((hZ_int.const_mul _).add (integrable_const _))
      hpt).trans_eq (integral_add (hZ_int.const_mul _) (integrable_const _))
    rwa [integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
  rcases eq_or_lt_of_le (integral_nonneg hZ_nn : 0 ≤ ∫ ω, Z ω ∂P) with hIZ0 | hIZ_pos
  · rw [← hIZ0, Real.zero_rpow (by norm_num)]; by_contra hpos; push Not at hpos
    have ht := hM (Real.rpow_pos_of_pos hpos ((4 : ℝ) / 3))
    rw [← hIZ0, mul_zero, zero_add, ← Real.rpow_mul hpos.le,
      show (4 : ℝ) / 3 * (3 / 4) = 1 by norm_num, Real.rpow_one] at ht; linarith
  · exact (hM hIZ_pos).trans_eq (by rw [mul_assoc, ← Real.rpow_add_one hIZ_pos.ne',
      show -(1 : ℝ) / 4 + 1 = 3 / 4 by norm_num]; ring)
private lemma stage2_envelope_constants_le :
    (48 + 106272 * 8 * (31 / 2 : ℝ) ^ 4) / Real.exp (31 / 2) ≤ 9105 ∧
      106272 * 8 * (9 / 2 : ℝ) ^ 4 / Real.exp (31 / 2) ≤ 99 ∧ 2 / Real.exp 3 + 496 + 432 ≤ 1767 ∧
      2 / Real.exp 3 + 3035 / Real.exp (3 / 2) + 99 * 11 ≤ 1767 := by
  have he1 : (27182818 : ℝ) / 10000000 ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 11
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h; norm_num at h; linarith
  have heh : (1648721 : ℝ) / 1000000 ≤ Real.exp (1 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 8
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h; norm_num at h; linarith
  let e155 : ℝ := (27182818 / 10000000 : ℝ) ^ 15 * (1648721 / 1000000)
  have hx155 : e155 ≤ Real.exp (31 / 2) :=
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) he1 15) heh (by norm_num) (by positivity)).trans_eq
      (by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num)
  have hx3 : (27182818 / 10000000 : ℝ) ^ 3 ≤ Real.exp 3 :=
    (pow_le_pow_left₀ (by norm_num) he1 3).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  have hx15 : (27182818 / 10000000 : ℝ) * (1648721 / 1000000) ≤ Real.exp (3 / 2) :=
    (mul_le_mul he1 heh (by norm_num) (by positivity)).trans_eq (by rw [← Real.exp_add]; norm_num)
  refine ⟨div_le_of_le_mul₀ (Real.exp_pos _).le (by norm_num) ((by norm_num : _ ≤ 9105 * e155).trans
      (mul_le_mul_of_nonneg_left hx155 (by norm_num))), div_le_of_le_mul₀ (Real.exp_pos _).le
      (by norm_num) ((by norm_num : _ ≤ 99 * e155).trans (mul_le_mul_of_nonneg_left hx155
        (by norm_num))),
    by linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hx3],
    by linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hx3,
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3035) (by norm_num) hx15]⟩
private lemma sum_Icc_sq_le_cube_div_three (n : ℕ) :
    ∑ j ∈ range n, (j : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
  induction n with | zero => simp | succ m ih =>
    rw [sum_range_succ]; push_cast; nlinarith [show (0 : ℝ) ≤ (m : ℝ) from by simp]
/-- Pathwise quadratic sum bound `∑_{t=1}^H h(t)^2 ≤ d (1/3 + 8 (1 + log H) log H)` on the
uniform rate grid. -/
theorem sum_stage2_bonus_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d H : ℕ} {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C)
    (hd : 1 ≤ d) (hH : 1 ≤ H) (ω : Ω) :
    ∑ t ∈ Icc 1 H, (stage2Bonus P d (gridArmService d C) t ω) ^ 2 ≤
      (d : ℝ) * (1 / 3 + 8 * (1 + Real.log (H : ℝ)) * Real.log (H : ℝ)) := by
  let S := gridArmService d C; have hb := isIIDDiscreteBanditQueue_gridArmService hch hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsplit : ∑ t ∈ Icc 1 H, (stage2Bonus P d S t ω) ^ 2 ≤ ∑ t ∈ Icc 1 d,
      (stage2Bonus P d S t ω) ^ 2 + ∑ t ∈ Icc (d + 1) H, (stage2Bonus P d S t ω) ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (fun t ht ↦ by
      have := mem_Icc.mp ht; rw [mem_union, mem_Icc, mem_Icc]; omega)
      fun _ _ _ ↦ sq_nonneg _).trans_eq (sum_union (disjoint_left.mpr fun _ h1 h2 ↦ by
        have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega))
  have hpart1 : ∑ t ∈ Icc 1 d, (stage2Bonus P d S t ω) ^ 2 ≤ (d : ℝ) / 3 := by
    obtain ⟨kStar, hkStar, hkStar_eq⟩ := exists_eq_optArmMean P hd S
    obtain ⟨_, hkd⟩ := mem_Icc.mp hkStar
    rw [sum_congr rfl fun t ht ↦ congrArg (· ^ 2) (stage2Bonus_of_le P S (mem_Icc.mp ht).1
      (mem_Icc.mp ht).2 ω), show Icc 1 d = Icc 1 kStar ∪ Icc (kStar + 1) d from by
      ext t; simp only [mem_union, mem_Icc]; omega, sum_union (disjoint_left.mpr fun _ h1 h2 ↦ by
      have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega)]
    have hcase1 : ∑ t ∈ Icc 1 kStar, (optArmMean P d S - armMean P S t) ^ 2 ≤
        (kStar : ℝ) ^ 3 / (3 * (d : ℝ) ^ 2) := by
      have hbij : ∑ t ∈ Icc 1 kStar, ((kStar : ℝ) - (t : ℝ)) ^ 2 = ∑ j ∈ range kStar, (j : ℝ) ^ 2 :=
        sum_bij (fun t _ ↦ kStar - t) (fun _ ht ↦ mem_range.mpr (by have := mem_Icc.mp ht; omega))
          (fun _ ha _ hb _ ↦ by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
          (fun j hj ↦ ⟨kStar - j, mem_Icc.mpr ⟨by have := mem_range.mp hj; omega, by omega⟩,
            by have := mem_range.mp hj; omega⟩) fun _ ht ↦ by rw [Nat.cast_sub (mem_Icc.mp ht).2]
      have hsub : ∑ t ∈ Icc 1 kStar, (optArmMean P d S - armMean P S t) ^ 2 ≤
          (∑ t ∈ Icc 1 kStar, ((kStar : ℝ) - (t : ℝ)) ^ 2) / (d : ℝ) ^ 2 := by
        rw [sum_div]; refine sum_le_sum fun t ht ↦ ?_; obtain ⟨ht1, htk⟩ := mem_Icc.mp ht
        have hlip : optArmMean P d S - armMean P S t ≤ ((kStar : ℝ) - (t : ℝ)) / (d : ℝ) := by
          rw [← hkStar_eq, armMean_gridArmService hch d kStar, armMean_gridArmService hch d t,
            sub_div]
          exact meanService_sub_le P C (by positivity) (div_le_div_of_nonneg_right
            (by exact_mod_cast htk) hd_pos.le) ((div_le_one hd_pos).mpr (by exact_mod_cast hkd))
        exact (pow_le_pow_left₀ (sub_nonneg.mpr (le_optArmMean P hd S
          (mem_Icc.mpr ⟨ht1, htk.trans hkd⟩))) hlip 2).trans_eq (div_pow _ _ 2)
      refine hsub.trans ?_; rw [hbij, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sum_Icc_sq_le_cube_div_three kStar]
    have hcase2 : ∑ t ∈ Icc (kStar + 1) d, (optArmMean P d S - armMean P S t) ^ 2 ≤
        ((d : ℝ) - (kStar : ℝ)) * (kStar : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
      have hμ_le : optArmMean P d S ≤ (kStar : ℝ) / (d : ℝ) := hkStar_eq ▸
        (armMean_gridArmService hch d kStar).symm ▸ meanService_le_self P C (by positivity)
      refine (sum_le_sum (g := fun _ ↦ ((kStar : ℝ) / (d : ℝ)) ^ 2) fun t ht ↦ ?_).trans_eq
        (by rw [sum_const, Nat.card_Icc, show d + 1 - (kStar + 1) = d - kStar by omega,
          nsmul_eq_mul, Nat.cast_sub hkd, div_pow, mul_div_assoc])
      have hmem : t ∈ Icc 1 d := mem_Icc.mpr ⟨by have := mem_Icc.mp ht; omega, (mem_Icc.mp ht).2⟩
      exact pow_le_pow_left₀ (sub_nonneg.mpr (le_optArmMean P hd S hmem))
        (by linarith [(armMean_mem_Icc hb hmem).1]) 2
    have hcomb : (kStar : ℝ) ^ 3 / (3 * (d : ℝ) ^ 2) + ((d : ℝ) - (kStar : ℝ)) * (kStar : ℝ) ^ 2 /
        (d : ℝ) ^ 2 ≤ (d : ℝ) / 3 := by
      rw [← sub_nonneg, show (d : ℝ) / 3 - ((kStar : ℝ) ^ 3 / (3 * (d : ℝ) ^ 2) + ((d : ℝ) -
        (kStar : ℝ)) * (kStar : ℝ) ^ 2 / (d : ℝ) ^ 2) = ((d : ℝ) - (kStar : ℝ)) ^ 2 *
        (2 * (kStar : ℝ) + (d : ℝ)) / (3 * (d : ℝ) ^ 2) by field_simp; ring]; positivity
    linarith
  have hpart2 : ∑ t ∈ Icc (d + 1) H, (stage2Bonus P d S t ω) ^ 2 ≤
      8 * (d : ℝ) * (1 + Real.log (H : ℝ)) * Real.log (H : ℝ) := by
    have hinv_sum : ∑ t ∈ Icc (d + 1) H,
        (1 : ℝ) / (ucb1PullCount d S (ucb1Arm d S t ω) (t - 1) ω : ℝ) ≤
        (d : ℝ) * (1 + Real.log (H : ℝ)) := by
      rw [show ∑ t ∈ Icc (d + 1) H, (1 : ℝ) / (ucb1PullCount d S (ucb1Arm d S t ω) (t - 1) ω : ℝ)
        = ∑ k ∈ Icc 1 d, ∑ t ∈ (Icc (d + 1) H).filter (fun t ↦ ucb1Arm d S t ω = k),
          (1 : ℝ) / (ucb1PullCount d S k (t - 1) ω : ℝ) by
        simp_rw [sum_filter]; rw [← sum_comm]; refine sum_congr rfl fun t ht ↦ ?_
        have hK := ucb1Arm_mem_Icc hd S (t := t) (by have := mem_Icc.mp ht; omega) ω
        rw [sum_ite_eq (Icc 1 d) (ucb1Arm d S t ω)]; simp [hK]]
      refine (sum_le_sum fun k hk ↦ ?_).trans_eq (by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
      let Tk := (Icc (d + 1) H).filter (fun t ↦ ucb1Arm d S t ω = k)
      have hlt_pc : ∀ a ∈ Tk, ∀ b ∈ Tk, a < b →
          ucb1PullCount d S k (a - 1) ω < ucb1PullCount d S k (b - 1) ω := fun a ha b _ hab ↦ by
        obtain ⟨haI, haK⟩ := mem_filter.mp ha; obtain ⟨_, _⟩ := mem_Icc.mp haI
        have hs := ucb1PullCount_succ d S k (a - 1) ω
        simp only [show a - 1 + 1 = a by omega, haK, ↓reduceIte] at hs
        have hmono : ∀ u, a ≤ u → ucb1PullCount d S k a ω ≤ ucb1PullCount d S k u ω := fun u hu ↦ by
          induction u, hu using Nat.le_induction with
          | base => exact le_rfl | succ _ _ ih => rw [ucb1PullCount_succ]; omega
        have := hmono (b - 1) (by omega); omega
      have hinj : Set.InjOn (fun t ↦ ucb1PullCount d S k (t - 1) ω) Tk := fun t₁ ht₁ t₂ ht₂ heq ↦ by
        rcases lt_trichotomy t₁ t₂ with h | rfl | h
        exacts [absurd heq (hlt_pc t₁ ht₁ t₂ ht₂ h).ne, rfl,
          absurd heq.symm (hlt_pc t₂ ht₂ t₁ ht₁ h).ne]
      have himg : Tk.image (fun t ↦ ucb1PullCount d S k (t - 1) ω) ⊆ Icc 1 H := fun m hm ↦ by
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hm; have := mem_Icc.mp (mem_filter.mp ht).1
        have hle_u : ucb1PullCount d S k (t - 1) ω ≤ t - 1 := (ucb1PullCount_eq_sum d S k
          (t - 1) ω).symm ▸ (sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq
            (by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one])
        exact mem_Icc.mpr ⟨ucb1PullCount_pos_of_ge S hk (by omega) ω, hle_u.trans (by omega)⟩
      exact ((sum_image (f := fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) hinj).symm.le.trans
        (sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity)).trans
        (harmonic_sum_le_one_add_log hH)
    refine (sum_le_sum (g := fun t ↦ 8 * Real.log (H : ℝ) *
      (1 / (ucb1PullCount d S (ucb1Arm d S t ω) (t - 1) ω : ℝ))) fun t ht ↦ ?_).trans
      ((mul_sum _ _ _).symm.le.trans ((mul_le_mul_of_nonneg_left hinv_sum
        (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hH)))).trans_eq (by ring)))
    obtain ⟨ht_ge, ht_le⟩ := mem_Icc.mp ht
    have hlog_le := Real.log_le_log (by exact_mod_cast (by omega : 0 < t) : (0 : ℝ) < (t : ℝ))
      (by exact_mod_cast ht_le : (t : ℝ) ≤ (H : ℝ))
    rw [stage2Bonus_of_gt P S ht_ge ω, mul_pow, Real.sq_sqrt (by
      have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t) : (1 : ℝ) ≤ t); positivity),
      show (2 : ℝ) ^ 2 * (2 * Real.log (t : ℝ) / (ucb1PullCount d S (ucb1Arm d S t ω) (t - 1) ω :
        ℝ)) = 8 * Real.log (t : ℝ) * (1 / (ucb1PullCount d S (ucb1Arm d S t ω) (t - 1) ω : ℝ))
      by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
      (by positivity)
  linarith
private lemma known_slack_regime_finish {avg B1 B2 ε : ℝ} (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (havg_max : avg ≤ max B1 B2) (hc_sm1 : 2 / Real.exp 3 + 496 + 432 ≤ 1767)
    (hc_sm2 : 2 / Real.exp 3 + 3035 / Real.exp (3 / 2) + 99 * 11 ≤ 1767)
    (hB1 : B1 = 6 / ε + 1488 / ε ^ 2 + 432 * Real.log (1 / ε) / ε ^ 2)
    (hB2 : B2 = 6 / ε + 9105 / ε ^ ((3 : ℝ) / 2) + 99 * (Real.log (1 / ε)) ^ 4 /
      ε ^ ((3 : ℝ) / 2)) :
    avg ≤ if ε ≤ Real.exp (-3) then 1767 * Real.log (1 / ε) / ε ^ 2 else 12378 / ε ^ 2 := by
  let L := Real.log (1 / ε); have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hε_pos).mpr
    hε_le_one)
  have h99 : 99 * L ^ 4 / ε ^ ((3 : ℝ) / 2) ≤ 1089 * L / ε ^ 2 :=
    (mul_div_assoc 99 (L ^ 4) _).symm ▸ (mul_le_mul_of_nonneg_left
      (log_inv_pow_four_div_rpow_le hε_pos hε_le_one) (by norm_num)).trans_eq (by ring)
  rw [hB1, hB2] at havg_max; change avg ≤ max (6 / ε + 1488 / ε ^ 2 + 432 * L / ε ^ 2)
    (6 / ε + 9105 / ε ^ ((3 : ℝ) / 2) + 99 * L ^ 4 / ε ^ ((3 : ℝ) / 2)) at havg_max
  split_ifs with hsmall
  · have hε_inv3 : ε ≤ 1 / Real.exp 3 := by rwa [Real.exp_neg, inv_eq_one_div] at hsmall
    have hL_ge3 : 3 ≤ L := by
      dsimp only [L]; rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3)
        ((le_div_iff₀ hε_pos).mpr (by linarith [(le_div_iff₀ (Real.exp_pos 3)).mp hε_inv3]))
    have h6 : 6 / ε ≤ (2 / Real.exp 3) * L / ε ^ 2 := by
      rw [show 6 / ε = 6 * ε / ε ^ 2 by have := hε_pos.ne'; field_simp]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hε_inv3 (by norm_num)).trans
        ((show (6 : ℝ) * (1 / Real.exp 3) = (2 / Real.exp 3) * 3 by ring).le.trans
          (mul_le_mul_of_nonneg_left hL_ge3 (by positivity)))) (sq_nonneg ε)
    have h9105 : 9105 / ε ^ ((3 : ℝ) / 2) ≤ (3035 / Real.exp (3 / 2)) * L / ε ^ 2 := by
      have hsqrt : ε ^ ((1 : ℝ) / 2) ≤ 1 / Real.exp (3 / 2) := (Real.rpow_le_rpow hε_pos.le hsmall
        (by norm_num)).trans_eq (by rw [← Real.exp_mul, show (-3 : ℝ) * (1 / 2) = -(3 / 2) by
          norm_num, Real.exp_neg, inv_eq_one_div])
      have hsp : 9105 / ε ^ ((3 : ℝ) / 2) = 9105 * ε ^ ((1 : ℝ) / 2) / ε ^ 2 := by
        rw [show ε ^ 2 = ε ^ ((3 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2) by
          rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε_pos]; norm_num]
        have := (Real.rpow_pos_of_pos hε_pos ((1 : ℝ) / 2)).ne'; field_simp
      rw [hsp]; exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hsqrt
        (by norm_num)).trans ((show (9105 : ℝ) * (1 / Real.exp (3 / 2)) = (3035 / Real.exp (3 / 2))
          * 3 by ring).le.trans (mul_le_mul_of_nonneg_left hL_ge3 (by positivity)))) (sq_nonneg ε)
    exact havg_max.trans (max_le (((add_le_add (add_le_add h6 (div_le_div_of_nonneg_right (show
        1488 ≤ 496 * L by linarith) (sq_nonneg ε))) le_rfl).trans_eq (by ring)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_sm1 hL_nn) (sq_nonneg ε)))
      (((add_le_add (add_le_add h6 h9105) h99).trans_eq (by ring)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_sm2 hL_nn) (sq_nonneg ε))))
  · push Not at hsmall
    have hL_le3 : L ≤ 3 := by
      dsimp only [L]; rw [← Real.log_exp 3]
      exact Real.log_le_log (div_pos zero_lt_one hε_pos) ((div_le_iff₀ hε_pos).mpr (by
        have h := mul_le_mul_of_nonneg_left hsmall.le (Real.exp_pos 3).le
        rw [← Real.exp_add, show (3 : ℝ) + -3 = 0 by norm_num, Real.exp_zero] at h; linarith))
    have h6 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (by positivity)
      (by nlinarith : ε ^ 2 ≤ ε)
    have h9105 : 9105 / ε ^ ((3 : ℝ) / 2) ≤ 9105 / ε ^ 2 := div_le_div_of_nonneg_left
      (by norm_num) (by positivity)
      (Real.rpow_two ε ▸ Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le_one (by norm_num))
    exact havg_max.trans (max_le (((add_le_add (add_le_add h6 le_rfl) (div_le_div_of_nonneg_right
        (show 432 * L ≤ 1296 by linarith) (sq_nonneg ε))).trans_eq (by ring)).trans
        (div_le_div_of_nonneg_right (by norm_num : (2790 : ℝ) ≤ 12378) (sq_nonneg ε)))
      ((add_le_add (add_le_add h6 h9105) (h99.trans (div_le_div_of_nonneg_right
        (show 1089 * L ≤ 3267 by linarith) (sq_nonneg ε)))).trans_eq (by ring)))
/-- Horizon-uniform Lyapunov drift bound on the time-average expected queue length under UCB1 on
the `d`-point uniform rate grid for `ω > 0` and `H ≥ 1`. -/
theorem ucb1Queue_stage2_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d H : ℕ} {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C)
    (hd : 1 ≤ d) (hω : 0 < discreteSlack P d A (gridArmService d C)) (hH : 1 ≤ H) :
    (∑ t ∈ Icc 1 H, ∫ ω, ucb1Queue d A (gridArmService d C) t ω ∂P) / (H : ℝ) ≤
      4 / discreteSlack P d A (gridArmService d C) +
      32 / ((H : ℝ) * discreteSlack P d A (gridArmService d C)) +
      16 * (d : ℝ) ^ 2 / ((H : ℝ) * (discreteSlack P d A (gridArmService d C)) ^ 4) *
        (1 / 3 + 8 * (1 + Real.log (H : ℝ)) * Real.log (H : ℝ)) ^ 2 := by
  let S := gridArmService d C; have hb := isIIDDiscreteBanditQueue_gridArmService hch hd
  let Q := ucb1Queue d A S; let ωsl := discreteSlack P d A S; let h := stage2Bonus P d S
  have hQ_int : ∀ t, 1 ≤ t → Integrable (Q t) P := fun t ht ↦
    integrable_bdd P 0 (t : ℝ) (measurable_ucb1Queue hb t) (ucb1Queue_mem_Icc hb ht)
  have hQh_int : ∀ t, 1 ≤ t → Integrable (fun ω ↦ Q t ω * h t ω) P := fun t ht ↦ by
    by_cases hle : t ≤ d
    · exact (funext fun ω ↦ congrArg (Q t ω * ·) (stage2Bonus_of_le P S ht hle ω)) ▸
        (hQ_int t ht).mul_const _
    · have hgt : d + 1 ≤ t := by omega
      obtain ⟨hbm, hbb⟩ := measurable_and_bdd_ucb1Bonus hb hgt
      refine integrable_bdd P 0 ((t : ℝ) * (2 * Real.sqrt (2 * Real.log (t : ℝ))))
        ((measurable_ucb1Queue hb t).mul ((show h t = fun ω ↦ 2 * Real.sqrt (2 * Real.log (t : ℝ) /
          (ucb1PullCount d S (ucb1Arm d S t ω) (t - 1) ω : ℝ)) by
            ext ω; exact stage2Bonus_of_gt P S hgt ω) ▸ measurable_const.mul hbm)) fun ω ↦ ?_
      dsimp only [h]; rw [stage2Bonus_of_gt P S hgt ω]
      exact ⟨mul_nonneg (ucb1Queue_mem_Icc hb ht ω).1 (by positivity), mul_le_mul
        (ucb1Queue_mem_Icc hb ht ω).2 (mul_le_mul_of_nonneg_left (hbb ω).2 (by norm_num))
        (by positivity) (by positivity)⟩
  let err : ℕ → ℝ := fun t ↦ if t ≤ d then 0 else 4 * (d : ℝ) / (t : ℝ) ^ 2
  have hslot : ∀ t, 1 ≤ t → 1 / 2 * (∫ ω, (Q (t + 1) ω) ^ 2 ∂P) - 1 / 2 * (∫ ω, (Q t ω) ^ 2 ∂P) ≤
      1 / 2 - ωsl * (∫ ω, Q t ω ∂P) + (∫ ω, Q t ω * h t ω ∂P) + err t := fun t ht ↦ by
    by_cases hle : t ≤ d
    · dsimp only [err]; simp only [hle, ↓reduceIte, add_zero]
      rw [funext fun ω ↦ congrArg (Q t ω * ·) (stage2Bonus_of_le P S ht hle ω)]
      exact ucb1Queue_drift_le_of_le_arms hb (mem_Icc.mpr ⟨ht, hle⟩)
    · have hgt : d + 1 ≤ t := by omega
      dsimp only [err]; simp only [hle, ↓reduceIte]
      have heq : 2 * (∫ ω, Q t ω * Real.sqrt (2 * Real.log (t : ℝ) / (ucb1PullCount d S
            (ucb1Arm d S t ω) (t - 1) ω : ℝ)) ∂P) = ∫ ω, Q t ω * h t ω ∂P :=
        (integral_const_mul _ _).symm.trans (congrArg (integral P) (funext fun ω ↦ by
          dsimp only [h]; rw [stage2Bonus_of_gt P S hgt ω]; ring))
      linarith [ucb1Queue_drift_le_of_gt_arms hb hgt]
  have htel : 1 / 2 * (∫ ω, (Q (H + 1) ω) ^ 2 ∂P) ≤ (H : ℝ) / 2 -
      ωsl * (∑ t ∈ Icc 1 H, ∫ ω, Q t ω ∂P) + (∑ t ∈ Icc 1 H, ∫ ω, Q t ω * h t ω ∂P) +
        ∑ t ∈ Icc 1 H, err t := by
    induction H, hH using Nat.le_induction with
    | base => simp only [Icc_self, sum_singleton, Nat.cast_one]
              linarith [hslot 1 le_rfl, show (∫ ω, (Q 1 ω) ^ 2 ∂P) = 0 by simp [Q]]
    | succ m _ ih => simp only [sum_Icc_succ_top (by omega : 1 ≤ m + 1)]; push_cast
                     linarith [hslot (m + 1) (by omega)]
  have herr : ∑ t ∈ Icc 1 H, err t ≤ 4 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    rw [show ∑ t ∈ Icc 1 H, err t = 4 * (d : ℝ) * ∑ t ∈ Icc (d + 1) H, (1 : ℝ) / (t : ℝ) ^ 2 by
      rw [mul_sum, show Icc (d + 1) H = (Icc 1 H).filter (fun t ↦ ¬ t ≤ d) by
        ext t; simp only [mem_filter, mem_Icc]; omega, sum_filter]
      exact sum_congr rfl fun t _ ↦ by dsimp only [err]; split_ifs <;> ring]
    exact (mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le hd) (by positivity)).trans_eq (by
      field_simp)
  let B : ℝ := 1 / 3 + 8 * (1 + Real.log (H : ℝ)) * Real.log (H : ℝ)
  have hB_nn : 0 ≤ B := by
    have := Real.log_nonneg (by exact_mod_cast hH : (1 : ℝ) ≤ H); dsimp only [B]; positivity
  let Z : Ω → ℝ := fun ω ↦ ∑ t ∈ Icc 1 H, Q t ω
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦
    sum_nonneg fun t ht ↦ (ucb1Queue_mem_Icc hb (mem_Icc.mp ht).1 ω).1
  obtain ⟨hZ_int, hZ_eq⟩ := integral_finset_sum_fn (P := P) (Icc 1 H)
    fun t ht ↦ hQ_int t (mem_Icc.mp ht).1
  have hZ34_int : Integrable (fun ω ↦ (Z ω) ^ ((3 : ℝ) / 4)) P := integrable_bdd P 0
    (((H : ℝ) ^ 2) ^ ((3 : ℝ) / 4)) ((Real.continuous_rpow_const (by norm_num)).measurable.comp
      (Finset.measurable_sum _ fun t _ ↦ measurable_ucb1Queue hb t)) fun ω ↦
    ⟨Real.rpow_nonneg (hZ_nn ω) _, Real.rpow_le_rpow (hZ_nn ω) ((sum_le_sum (g := fun _ ↦ (H : ℝ))
      fun t ht ↦ (ucb1Queue_mem_Icc hb (mem_Icc.mp ht).1 ω).2.trans (by
        exact_mod_cast (mem_Icc.mp ht).2)).trans_eq
      (by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring)) (by norm_num)⟩
  obtain ⟨hQh_sum_int, hQh_sum_eq⟩ := integral_finset_sum_fn (P := P) (Icc 1 H)
    fun t ht ↦ hQh_int t (mem_Icc.mp ht).1
  have hQh_bound : (∑ t ∈ Icc 1 H, ∫ ω, Q t ω * h t ω ∂P) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (d : ℝ) * Real.sqrt B) * (∑ t ∈ Icc 1 H, ∫ ω, Q t ω ∂P) ^ ((3 : ℝ) / 4) := by
    rw [← hQh_sum_eq, ← hZ_eq]
    refine ((integral_mono hQh_sum_int (hZ34_int.const_mul _) fun ω ↦ ?_).trans_eq
      (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left
        (integral_rpow_three_fourths_le hZ_nn hZ_int hZ34_int) (by positivity))
    have hq_pow := rpow_sum_rpow_le_of_step_le_one hH (x := fun t ↦ Q t ω) (p := 2) le_rfl
      (fun t ht ↦ (ucb1Queue_mem_Icc hb (mem_Icc.mp ht).1 ω).1) (ucb1Queue_one d A S ω)
      fun i hi _ ↦ by
        rw [abs_sub_comm]; dsimp only [Q]; rw [ucb1Queue_def, armPolicyQueue_def]
        exact discreteQueueBacklog_step_diff_le_one hb.arrival_mem_Icc
          (fun s hs ω' ↦ hb.service_mem_Icc _ (ucb1Arm_mem_Icc hd S hs ω') s hs ω') hi ω
    rw [← Real.sqrt_eq_rpow] at hq_pow
    simp only [Real.rpow_two, show ((2 : ℝ) - 1) / (2 * 2) = 1 / 4 by norm_num,
      show ((2 : ℝ) + 1) / (2 * 2) = 3 / 4 by norm_num] at hq_pow
    exact ((Real.sum_mul_le_sqrt_mul_sqrt (Icc 1 H) (fun t ↦ Q t ω) (fun t ↦ h t ω)).trans
      (mul_le_mul hq_pow ((Real.sqrt_le_sqrt (sum_stage2_bonus_sq_le hch hd hH ω)).trans_eq
        (Real.sqrt_mul (Nat.cast_nonneg d) B)) (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
          (Real.rpow_nonneg (hZ_nn ω) _)))).trans_eq (by dsimp only [Z]; ring)
  let Ssum := ∑ t ∈ Icc 1 H, ∫ ω, Q t ω ∂P; have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  let Y := Ssum / (H : ℝ); have hY_nn : 0 ≤ Y := div_nonneg (sum_nonneg fun t ht ↦
    integral_nonneg fun ω ↦ (ucb1Queue_mem_Icc hb (mem_Icc.mp ht).1 ω).1) hH_pos.le
  let X := Y ^ ((1 : ℝ) / 4); have hX_nn : 0 ≤ X := Real.rpow_nonneg hY_nn _
  have hX4 : X ^ (4 : ℝ) = Y := by dsimp only [X]; rw [← Real.rpow_mul hY_nn]; norm_num
  let a := 1 / (2 * ωsl) + 4 / ((H : ℝ) * ωsl)
  let b := (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (d : ℝ) / ((H : ℝ) ^ ((1 : ℝ) / 4) * ωsl) *
    Real.sqrt B
  have hboot : X ^ (4 : ℝ) ≤ a + b * X ^ ((4 : ℝ) - 1) := by
    have hX3 : Ssum ^ ((3 : ℝ) / 4) / (H : ℝ) =
        (1 / (H : ℝ) ^ ((1 : ℝ) / 4)) * X ^ ((4 : ℝ) - 1) := by
      rw [show X ^ ((4 : ℝ) - 1) = Y ^ ((3 : ℝ) / 4) by
          dsimp only [X]; rw [← Real.rpow_mul hY_nn]; norm_num,
        (div_mul_cancel₀ Ssum hH_pos.ne').symm, Real.mul_rpow hY_nn hH_pos.le, mul_div_assoc,
        show (H : ℝ) ^ ((3 : ℝ) / 4) / (H : ℝ) = 1 / (H : ℝ) ^ ((1 : ℝ) / 4) by
          rw [div_eq_div_iff hH_pos.ne' (Real.rpow_pos_of_pos hH_pos _).ne', one_mul,
            ← Real.rpow_add hH_pos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one],
        mul_comm]
    have hlin : ωsl * Ssum ≤ (H : ℝ) / 2 + 4 + ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (d : ℝ) *
        Real.sqrt B) * Ssum ^ ((3 : ℝ) / 4) := by
      linarith [show 0 ≤ 1 / 2 * ∫ ω, (Q (H + 1) ω) ^ 2 ∂P by positivity]
    have hω_ne : ωsl ≠ 0 := hω.ne'; have hH_ne := hH_pos.ne'
    exact (show ωsl * Ssum / ((H : ℝ) * ωsl) = X ^ (4 : ℝ) by rw [hX4]; dsimp only [Y]; field_simp)
      ▸ (show ((H : ℝ) / 2 + 4 + ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (d : ℝ) * Real.sqrt B) *
        Ssum ^ ((3 : ℝ) / 4)) / ((H : ℝ) * ωsl) = a + b * X ^ ((4 : ℝ) - 1) by
          rw [show ((H : ℝ) / 2 + 4 + ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (d : ℝ) * Real.sqrt B) *
            Ssum ^ ((3 : ℝ) / 4)) / ((H : ℝ) * ωsl) = a + ((2 : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt (d : ℝ) * Real.sqrt B / ωsl) * (Ssum ^ ((3 : ℝ) / 4) / (H : ℝ)) by
              dsimp only [a]; field_simp, hX3]; dsimp only [b]; field_simp) ▸
      div_le_div_of_nonneg_right hlin (mul_pos hH_pos hω).le
  have hr := rpow_le_of_rpow_le_add_mul (a := a) (b := b) (X := X) (d := 4)
    (by dsimp only [a]; positivity) (by dsimp only [b]; positivity) hX_nn (by norm_num) hboot
  have hb4 : b ^ (4 : ℝ) = 2 * (d : ℝ) ^ 2 / ((H : ℝ) * ωsl ^ 4) * B ^ 2 := by
    have hr4 : ∀ {x : ℝ}, 0 ≤ x → (x ^ ((1 : ℝ) / 4)) ^ 4 = x := fun hx ↦ by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hx]; norm_num
    have hs4 : ∀ {x : ℝ}, 0 ≤ x → (Real.sqrt x) ^ 4 = x ^ 2 := fun hx ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hx]
    rw [Real.rpow_ofNat]; dsimp only [b]; rw [mul_pow, div_pow, mul_pow, mul_pow, hr4 zero_le_two,
      hs4 (by positivity), hr4 hH_pos.le, hs4 hB_nn]
  have h23 : (2 : ℝ) ^ ((4 : ℝ) - 1) = 8 := by
    rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  exact (show Y ≤ 8 * a + 8 * b ^ (4 : ℝ) by simpa [hX4, h23] using hr.1.trans hr.2).trans_eq
    (by rw [hb4]; dsimp only [a, Y, Ssum, Q, ωsl, B]; ring)
private lemma log_stage2_nSt {ε : ℝ} (hε : 0 < ε) :
    Real.log (Real.exp (31 / 2) * ε ^ (-(9 : ℝ) / 2)) = 31 / 2 + 9 / 2 * Real.log (1 / ε) := by
  rw [show ε ^ (-(9 : ℝ) / 2) = (1 / ε) ^ ((9 : ℝ) / 2) by
      rw [one_div, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]; norm_num,
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (div_pos zero_lt_one hε) _).ne',
    Real.log_exp, Real.log_rpow (div_pos zero_lt_one hε)]
private lemma stage2_large_horizon_tail {d H : ℕ} {ε ωsl : ℝ} (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hd_le4 : (d : ℝ) ≤ 4 / ε) (hω_ge : 2 / 3 * ε ≤ ωsl)
    (hH_gt : Real.exp (31 / 2) * ε ^ (-(9 : ℝ) / 2) < (H : ℝ)) :
    32 / ((H : ℝ) * ωsl) + 16 * (d : ℝ) ^ 2 / ((H : ℝ) * ωsl ^ 4) *
        (1 / 3 + 8 * (1 + Real.log (H : ℝ)) * Real.log (H : ℝ)) ^ 2 ≤
      9105 / ε ^ ((3 : ℝ) / 2) + 99 * (Real.log (1 / ε)) ^ 4 / ε ^ ((3 : ℝ) / 2) := by
  let L := Real.log (1 / ε); let nSt := Real.exp (31 / 2) * ε ^ (-(9 : ℝ) / 2)
  have hlog_nSt : Real.log nSt = 31 / 2 + 9 / 2 * L := log_stage2_nSt hε_pos
  obtain ⟨hc1, hc2, _, _⟩ := stage2_envelope_constants_le
  have hnSt_exp8 : Real.exp 8 ≤ nSt := (Real.exp_le_exp.mpr (by norm_num : (8 : ℝ) ≤ 31 / 2)).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le ((Real.one_rpow _).symm.trans_le
      (Real.rpow_le_rpow_of_nonpos hε_pos hε_le_one (by norm_num))))
  have hH_exp8 : Real.exp 8 ≤ (H : ℝ) := hnSt_exp8.trans hH_gt.le
  have hterm2 : 32 / ((H : ℝ) * ωsl) ≤ (48 / Real.exp (31 / 2)) / ε ^ ((3 : ℝ) / 2) := by
    have h72 : 1 ≤ ε ^ (-(7 : ℝ) / 2) := (Real.one_rpow _).symm.trans_le
      (Real.rpow_le_rpow_of_nonpos hε_pos hε_le_one (by norm_num))
    have hHω : 2 / 3 * Real.exp (31 / 2) ≤ (H : ℝ) * ωsl := by
      have hm := mul_le_mul_of_nonneg_left h72 (by positivity : 0 ≤ 2 / 3 * Real.exp (31 / 2))
      have hp : ε ^ (-(9 : ℝ) / 2) * ε = ε ^ (-(7 : ℝ) / 2) := by
        rw [← Real.rpow_add_one hε_pos.ne']; norm_num
      have hns : 2 / 3 * Real.exp (31 / 2) * ε ^ (-(7 : ℝ) / 2) = nSt * (2 / 3 * ε) := by
        dsimp only [nSt]; rw [← hp]; ring
      exact ((by ring : 2 / 3 * Real.exp (31 / 2) = 2 / 3 * Real.exp (31 / 2) * 1).le.trans
        (hm.trans_eq hns)).trans (mul_le_mul hH_gt.le hω_ge (by positivity) (by positivity))
    exact ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hHω).trans_eq
      (by have := (Real.exp_pos (31 / 2)).ne'; field_simp; ring)).trans (le_div_self
        (by positivity) (Real.rpow_pos_of_pos hε_pos _) (Real.rpow_le_one hε_pos.le hε_le_one
          (by norm_num)))
  have hf_le := (stage2_log_poly_le hH_exp8).trans
    (strictAntiOn_eightyTwo_log_pow_four_div.antitoneOn hnSt_exp8 hH_exp8 hH_gt.le)
  have hcoeff : 16 * (d : ℝ) ^ 2 / ωsl ^ 4 * 82 ≤ 106272 / ε ^ 6 := by
    have hdiv := div_le_div₀ (by positivity : 0 ≤ (4 / ε) ^ 2)
      (pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le4 2) (by positivity : 0 < (2 / 3 * ε) ^ 4)
      (pow_le_pow_left₀ (by positivity) hω_ge 4); have := hε_pos.ne'
    exact ((by ring : 16 * (d : ℝ) ^ 2 / ωsl ^ 4 * 82 = 16 * ((d : ℝ) ^ 2 / ωsl ^ 4) * 82).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num))
        (by norm_num))).trans_eq (by rw [div_pow, mul_pow]; field_simp; ring)
  have hpow4 : (Real.log nSt) ^ 4 ≤ 8 * ((31 / 2 : ℝ) ^ 4 + (9 / 2 : ℝ) ^ 4 * L ^ 4) := by
    rw [hlog_nSt]; have hsq := pow_le_pow_left₀ (sq_nonneg _) (by
      nlinarith [sq_nonneg ((31 / 2 : ℝ) - 9 / 2 * L)] :
        (31 / 2 + 9 / 2 * L) ^ 2 ≤ 2 * ((31 / 2 : ℝ) ^ 2 + (9 / 2 * L) ^ 2)) 2
    rw [← pow_mul, mul_pow] at hsq
    nlinarith [sq_nonneg ((31 / 2 : ℝ) ^ 2 - (9 / 2 * L) ^ 2),
      show (9 / 2 * L) ^ 4 = (9 / 2 : ℝ) ^ 4 * L ^ 4 by ring]
  have hterm3 : 16 * (d : ℝ) ^ 2 / ((H : ℝ) * ωsl ^ 4) *
      (1 / 3 + 8 * (1 + Real.log (H : ℝ)) * Real.log (H : ℝ)) ^ 2 ≤
      (106272 * 8 * (31 / 2 : ℝ) ^ 4 / Real.exp (31 / 2)) / ε ^ ((3 : ℝ) / 2) +
        (106272 * 8 * (9 / 2 : ℝ) ^ 4 / Real.exp (31 / 2)) * L ^ 4 / ε ^ ((3 : ℝ) / 2) := by
    have h6 : ε ^ 6 * ε ^ (-(9 : ℝ) / 2) = ε ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast ε 6, ← Real.rpow_add hε_pos]; norm_num
    have hm1 : 16 * (d : ℝ) ^ 2 / ωsl ^ 4 * ((1 / 3 + 8 * (1 + Real.log (H : ℝ)) * Real.log (H :
        ℝ)) ^ 2 / (H : ℝ)) ≤ (106272 / ε ^ 6) * ((Real.log nSt) ^ 4 / nSt) :=
      ((mul_le_mul_of_nonneg_left hf_le (by positivity)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hcoeff (by positivity))
    have heq0 : 16 * (d : ℝ) ^ 2 / ((H : ℝ) * ωsl ^ 4) * (1 / 3 + 8 * (1 + Real.log (H : ℝ)) *
          Real.log (H : ℝ)) ^ 2 = 16 * (d : ℝ) ^ 2 / ωsl ^ 4 * ((1 / 3 + 8 * (1 + Real.log (H :
          ℝ)) * Real.log (H : ℝ)) ^ 2 / (H : ℝ)) := by ring
    have heq1 : (106272 / ε ^ 6) * ((Real.log nSt) ^ 4 / nSt) = (106272 / Real.exp (31 / 2)) *
        (Real.log nSt) ^ 4 / ε ^ ((3 : ℝ) / 2) := by
      dsimp only [nSt]; rw [div_mul_div_comm, show ε ^ 6 * (Real.exp (31 / 2) *
        ε ^ (-(9 : ℝ) / 2)) = Real.exp (31 / 2) * (ε ^ 6 * ε ^ (-(9 : ℝ) / 2)) by ring, h6]; ring
    have heq2 : (106272 / Real.exp (31 / 2)) * (8 * ((31 / 2 : ℝ) ^ 4 + (9 / 2 : ℝ) ^ 4 * L ^ 4))
          / ε ^ ((3 : ℝ) / 2) = (106272 * 8 * (31 / 2 : ℝ) ^ 4 / Real.exp (31 / 2)) / ε ^
          ((3 : ℝ) / 2) + (106272 * 8 * (9 / 2 : ℝ) ^ 4 / Real.exp (31 / 2)) * L ^ 4 /
          ε ^ ((3 : ℝ) / 2) := by ring
    exact ((heq0 ▸ hm1).trans_eq heq1).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow4 (by positivity)) (by positivity)).trans_eq heq2)
  exact ((add_le_add hterm2 hterm3).trans_eq (by ring)).trans (add_le_add
    (div_le_div_of_nonneg_right hc1 (Real.rpow_nonneg hε_pos.le _)) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc2 (pow_nonneg (Real.log_nonneg ((one_le_div hε_pos).mpr
        hε_le_one)) 4)) (Real.rpow_nonneg hε_pos.le _)))
/-- Main known-slack UCB1 theorem: running UCB1 on the uniform grid of size `d = ⌈3 / ε⌉` achieves
`O(log(1 / ε) / ε^2)` time-average expected queue backlog uniformly over all horizons `H ≥ 1`. -/
theorem ucb1Queue_known_slack_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d H : ℕ} {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    (hd : d = Nat.ceil (3 / ε)) (hH : 1 ≤ H) :
    (∑ t ∈ Icc 1 H, ∫ ω, ucb1Queue d A (gridArmService d C) t ω ∂P) / (H : ℝ) ≤
      if ε ≤ Real.exp (-3) then 1767 * Real.log (1 / ε) / ε ^ 2 else 12378 / ε ^ 2 := by
  obtain ⟨hε_pos, _⟩ := (hasCapacitySlack_iff P A C ε).mp hsl
  have hε_le_one : ε ≤ 1 := slack_le_one hch hsl
  have hd_ge3 : 3 / ε ≤ (d : ℝ) := hd ▸ Nat.le_ceil _
  have hd_pos_nat : 1 ≤ d := hd ▸ Nat.ceil_pos.mpr (by positivity)
  have hd_le4 : (d : ℝ) ≤ 4 / ε := by
    linarith [hd ▸ Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 / ε),
      (one_le_div hε_pos).mpr hε_le_one, show 3 / ε + 1 / ε = 4 / ε by ring]
  let S := gridArmService d C; have hb := isIIDDiscreteBanditQueue_gridArmService hch hd_pos_nat
  let ωsl := discreteSlack P d A S
  have hω_ge : 2 / 3 * ε ≤ ωsl := by
    obtain ⟨kStar, hkStar, _, _⟩ := exists_grid_rate_pos_slack hch hsl (γ := 3) (by norm_num) hd_ge3
    have := (armMean_gridArmService hch d kStar).symm.trans_le (le_optArmMean P hd_pos_nat S hkStar)
    dsimp only [ωsl]; rw [discreteSlack_def]; linarith
  have hω_pos : 0 < ωsl := lt_of_lt_of_le (by positivity) hω_ge
  let L : ℝ := Real.log (1 / ε); let nSt : ℝ := Real.exp (31 / 2) * ε ^ (-(9 : ℝ) / 2)
  have hlog_nSt : Real.log nSt = 31 / 2 + 9 / 2 * L := log_stage2_nSt hε_pos
  obtain ⟨_, _, hc_sm1, hc_sm2⟩ := stage2_envelope_constants_le
  refine known_slack_regime_finish hε_pos hε_le_one (B1 := 6 / ε + 1488 / ε ^ 2 + 432 * L /
    ε ^ 2) (B2 := 6 / ε + 9105 / ε ^ ((3 : ℝ) / 2) + 99 * L ^ 4 / ε ^ ((3 : ℝ) / 2)) ?_ hc_sm1
    hc_sm2 rfl rfl
  have h4ω : 4 / ωsl ≤ 6 / ε := (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    hω_ge).trans_eq (by have := hε_pos.ne'; field_simp; ring)
  by_cases hH_le : (H : ℝ) ≤ nSt
  · refine le_max_of_le_left ?_
    have hst := ucb1Queue_stage1_opt_bound hb hω_pos hH; have hst1 := hst.1.trans hst.2
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hd_le4 (by norm_num : (0 : ℝ) ≤ 4))
      ((Real.log_le_log (by positivity) hH_le).trans_eq hlog_nSt)
      (Real.log_nonneg (by exact_mod_cast hH)) (by positivity)
    exact (hst1.trans (mul_le_mul h4ω (show 1 + 4 * (d : ℝ) * Real.log (H : ℝ) ≤
      1 + 4 * (4 / ε) * (31 / 2 + 9 / 2 * L) by linarith) (by positivity)
      (by positivity))).trans_eq (by have := hε_pos.ne'; field_simp; ring)
  · push Not at hH_le
    exact le_max_of_le_right (by linarith [ucb1Queue_stage2_bound hch hd_pos_nat hω_pos hH,
        stage2_large_horizon_tail hε_pos hε_le_one hd_le4 hω_ge hH_le])
end Papers.arxiv_2512_12016
