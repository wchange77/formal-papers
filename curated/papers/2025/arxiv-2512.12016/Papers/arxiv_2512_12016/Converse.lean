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

public import Papers.arxiv_2512_12016.Defs
public import Papers.arxiv_2512_12016.AnalyticLemmas
public import Papers.arxiv_2512_12016.ConverseEnv
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Converse Lower Bound for Slotted Rate Adaptation under Binary Feedback

This module formalizes deterministic and randomized binary-feedback rate-selection policies, the
discrete Pinsker and KL chain-rule pull-count shift bound, the cumulative mean-service bound, and
the `Ω(1 / ε^2)` converse lower bound of Section III and Appendix D from Mevan Wijewardena, Kamiar
Asgari, and Michael J. Neely, *Bandit-Based Rate Adaptation for a Single-Server Queue*
(`arXiv:2512.12016v2`).

## Main declarations

* `Papers.«arxiv-2512.12016».DeterministicFeedbackPolicy`, `policyHistory`, `policyRate`,
  `intervalPullCount`, `converse_pullCount_diff_le`, `converse_sum_meanService_le`.
* `Papers.«arxiv-2512.12016».converseHorizon`, `exists_converse_env_deterministic_lower_bound`,
  `RandomizedFeedbackPolicy`, `randomizedPolicyRate`, `isIIDQueueChannel_randomized`,
  `hasCapacitySlack_randomized`, `exists_converse_env_randomized_lower_bound`.

## Source correspondence

* Policies & pull counts (`main.tex:1356-1376`) -> `DeterministicFeedbackPolicy`, `policyHistory`,
  `policyRate`, `intervalPullCount`, `RandomizedFeedbackPolicy`
* Lemma `\label{lemma:l_b_lem1}` & `\label{eqn:to_est}` (`main.tex:1410-1471`) ->
  `converse_pullCount_diff_le`
* Lemma `\label{lemma:service_bound}` (`main.tex:1473-1486`) -> `converse_sum_meanService_le`
* Theorem `\label{thm:lower bound}` (`main.tex:664-672`, `1488-1539`) -> `converseHorizon`,
  `exists_converse_env_deterministic_lower_bound`, `exists_converse_env_randomized_lower_bound`
-/

public section
namespace Papers.arxiv_2512_12016
open MeasureTheory ProbabilityTheory Finset

/-! ### Admissible deterministic binary-feedback policies and interval pull counts -/

/-- Deterministic binary-feedback rate-selection policy `f^1, f^2, ...` where at slot `τ ≥ 1`,
`chooseRate τ h a ∈ [0, 1]` selects the attempted rate from the binary history
`h : Icc 1 (τ - 1) → Bool × Bool` of past `(arrival, ACK/NACK)` pairs and current arrival `a`. -/
structure DeterministicFeedbackPolicy where
  /-- Rate selection rule at slot `τ` given past binary history and current binary arrival. -/
  chooseRate : (τ : ℕ) → (Icc 1 (τ - 1) → Bool × Bool) → Bool → ℝ
  /-- Every chosen rate lies in `[0, 1]`. -/
  chooseRate_mem_Icc : ∀ τ h a, chooseRate τ h a ∈ Set.Icc (0 : ℝ) 1

private noncomputable def isOne (x : ℝ) : Bool := by classical exact decide (x = 1)
private noncomputable def isLe (x y : ℝ) : Bool := by classical exact decide (x ≤ y)
private lemma isOne_converseArrival (t : ℕ) (ω : ConverseSampleSpace) :
    isOne (converseArrival t ω) = (ω t).1 := by
  unfold isOne; rw [converseArrival_apply]; cases (ω t).1 <;> simp
private lemma measurable_isOne {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (fun ω ↦ isOne (f ω)) := by
  classical rw [show (fun ω ↦ isOne (f ω)) = fun ω ↦ if f ω = 1 then true else false by
    ext ω; unfold isOne; by_cases h : f ω = 1 <;> simp [h]]
  exact Measurable.ite (hf (measurableSet_singleton 1)) measurable_const measurable_const
private lemma measurable_isLe {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω ↦ isLe (f ω) (g ω)) := by
  classical rw [show (fun ω ↦ isLe (f ω) (g ω)) = fun ω ↦ if f ω ≤ g ω then true else false by
    ext ω; unfold isLe; by_cases h : f ω ≤ g ω <;> simp [h]]
  exact Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const
private instance instSubsingletonHistoryZero {α : Type*} : Subsingleton (Icc 1 0 → α) :=
  ⟨fun _ _ ↦ funext fun s ↦ False.elim (by have := mem_Icc.mp s.2; omega)⟩
private def extendHistory {α : Type*} {n : ℕ} (h : Icc 1 n → α) (x : α) (s : Icc 1 (n + 1)) : α :=
  if hs : s.1 ≤ n then h ⟨s.1, mem_Icc.mpr ⟨(mem_Icc.mp s.2).1, hs⟩⟩ else x
private def restrictHistory {α : Type*} {m n : ℕ} (hmn : m ≤ n) (h : Icc 1 n → α)
    (s : Icc 1 m) : α :=
  h ⟨s.1, mem_Icc.mpr ⟨(mem_Icc.mp s.2).1, (mem_Icc.mp s.2).2.trans hmn⟩⟩
private lemma restrictHistory_extendHistory {α : Type*} {n : ℕ} (h : Icc 1 n → α) (x : α) :
    restrictHistory (Nat.le_succ n) (extendHistory h x) = h :=
  funext fun s ↦ by simp [restrictHistory, extendHistory, (mem_Icc.mp s.2).2]
private lemma extendHistory_last {α : Type*} {n : ℕ} (h : Icc 1 n → α) (x : α) :
    extendHistory h x ⟨n + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ = x := by simp [extendHistory]
private def equivHistorySucc (α : Type*) (n : ℕ) : (Icc 1 (n + 1) → α) ≃ (Icc 1 n → α) × α where
  toFun h' := (restrictHistory (Nat.le_succ n) h', h' ⟨n + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩)
  invFun p := extendHistory p.1 p.2
  left_inv h' := funext fun s ↦ by
    obtain ⟨hs1, hs2⟩ := mem_Icc.mp s.2; by_cases hle : s.1 ≤ n
    · simp [extendHistory, restrictHistory, hle]
    · have hs_eq : s = ⟨n + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ :=
        Subtype.ext (show s.1 = n + 1 by omega)
      rw [hs_eq]; simp [extendHistory]
  right_inv p := Prod.ext (restrictHistory_extendHistory p.1 p.2) (extendHistory_last p.1 p.2)

/-- Binary feedback history `ℋ(n) : Icc 1 n → Bool × Bool` recording `(A(s) = 1, V(s) ≤ C(s))`
for slots `s ∈ {1, ..., n}` under `pol`. -/
noncomputable def policyHistory {Ω : Type*} (pol : DeterministicFeedbackPolicy)
    (A C : ℕ → Ω → ℝ) : (n : ℕ) → Ω → (Icc 1 n → Bool × Bool)
  | 0, _ => fun s ↦ False.elim (by have := mem_Icc.mp s.2; omega)
  | n + 1, ω => let h := policyHistory pol A C n ω; let a := isOne (A (n + 1) ω)
      extendHistory h (a, isLe (pol.chooseRate (n + 1) h a) (C (n + 1) ω))

/-- Attempted rate process `V(τ)` induced by `pol` under arrivals `A` and capacities `C`
(`0` at slot `0`). -/
noncomputable def policyRate {Ω : Type*} (pol : DeterministicFeedbackPolicy)
    (A C : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n + 1, ω => pol.chooseRate (n + 1) (policyHistory pol A C n ω) (isOne (A (n + 1) ω))
@[simp] lemma policyRate_zero {Ω : Type*} (pol : DeterministicFeedbackPolicy)
    (A C : ℕ → Ω → ℝ) (ω : Ω) : policyRate pol A C 0 ω = 0 := by rfl
lemma policyRate_succ {Ω : Type*} (pol : DeterministicFeedbackPolicy)
    (A C : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : policyRate pol A C (n + 1) ω =
      pol.chooseRate (n + 1) (policyHistory pol A C n ω)
        (if A (n + 1) ω = 1 then true else false) := by
  classical
  unfold policyRate isOne; by_cases h : A (n + 1) ω = 1 <;> simp [h]
private lemma policyRate_succ_isOne {Ω : Type*} (pol : DeterministicFeedbackPolicy)
    (A C : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : policyRate pol A C (n + 1) ω =
      pol.chooseRate (n + 1) (policyHistory pol A C n ω) (isOne (A (n + 1) ω)) := by rfl
lemma policyRate_mem_Icc {Ω : Type*} (pol : DeterministicFeedbackPolicy)
    (A C : ℕ → Ω → ℝ) (τ : ℕ) (ω : Ω) : policyRate pol A C τ ω ∈ Set.Icc (0 : ℝ) 1 := by
  cases τ <;> [exact ⟨le_rfl, zero_le_one⟩; exact pol.chooseRate_mem_Icc _ _ _]
private lemma restrictHistory_policyHistory {Ω : Type*} (pol : DeterministicFeedbackPolicy)
    (A C : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    restrictHistory hmn (policyHistory pol A C n ω) = policyHistory pol A C m ω := by
  induction n, hmn using Nat.le_induction with
  | base => exact funext fun _ ↦ rfl
  | succ k hmk ih => exact funext fun s ↦ (congr_fun (restrictHistory_extendHistory
      (policyHistory pol A C k ω) _) ⟨s.1, mem_Icc.mpr ⟨(mem_Icc.mp s.2).1,
      (mem_Icc.mp s.2).2.trans hmk⟩⟩).trans (congr_fun ih s)
private lemma policyHistory_salvage {Ω : Type*} (pol : DeterministicFeedbackPolicy)
    (A C : ℕ → Ω → ℝ) {n : ℕ} (ω : Ω) (s : Icc 1 n) : policyHistory pol A C n ω s =
      (isOne (A s.1 ω), isLe (policyRate pol A C s.1 ω) (C s.1 ω)) := by
  induction n with
  | zero => have := mem_Icc.mp s.2; omega
  | succ k ih =>
    change extendHistory (policyHistory pol A C k ω) _ s = _; by_cases hs : s.1 ≤ k
    · simp only [extendHistory, hs, ↓reduceDIte]
      exact ih ⟨s.1, mem_Icc.mpr ⟨(mem_Icc.mp s.2).1, hs⟩⟩
    · simp [extendHistory, show s.1 = k + 1 by have := (mem_Icc.mp s.2).2; omega,
        policyRate_succ_isOne]
private lemma measurable_family_history_and_rate {Ω : Type*} [MeasurableSpace Ω]
    {pol : Ω → DeterministicFeedbackPolicy}
    (hpol : ∀ τ (h : Icc 1 (τ - 1) → Bool × Bool) (a : Bool),
      Measurable (fun ω ↦ (pol ω).chooseRate τ h a))
    {A C : ℕ → Ω → ℝ} (hA : ∀ t, 1 ≤ t → Measurable (A t)) (hC : ∀ t, 1 ≤ t → Measurable (C t))
    (n : ℕ) : Measurable (fun ω ↦ policyHistory (pol ω) A C n ω) ∧
      Measurable (fun ω ↦ policyRate (pol ω) A C n ω) := by
  induction n with
  | zero => exact ⟨measurable_of_subsingleton_codomain _, measurable_const⟩
  | succ k ih =>
    classical obtain ⟨hH, _⟩ := ih; have ha := measurable_isOne (hA (k + 1) (by omega))
    let X : Ω → (Icc 1 k → Bool × Bool) × Bool :=
      fun ω ↦ (policyHistory (pol ω) A C k ω, isOne (A (k + 1) ω))
    have hV : Measurable (fun ω ↦ policyRate (pol ω) A C (k + 1) ω) := by
      rw [show (fun ω ↦ policyRate (pol ω) A C (k + 1) ω) =
          fun ω ↦ ∑ p ∈ univ, if X ω = p then (pol ω).chooseRate (k + 1) p.1 p.2 else 0 by
        ext ω; rw [Finset.sum_ite_eq univ (X ω) (fun p ↦ (pol ω).chooseRate (k + 1) p.1 p.2)]
        simp [X, policyRate_succ_isOne]]
      exact Finset.measurable_sum _ fun p _ ↦ Measurable.ite
        ((hH.prodMk ha) (measurableSet_singleton p)) (hpol (k + 1) p.1 p.2) measurable_const
    exact ⟨(measurable_of_countable (fun q : (Icc 1 k → Bool × Bool) × (Bool × Bool) ↦
      extendHistory q.1 q.2)).comp (hH.prodMk (ha.prodMk
        (measurable_isLe hV (hC (k + 1) (by omega))))), hV⟩
lemma measurable_policyHistory {Ω : Type*} [MeasurableSpace Ω] (pol : DeterministicFeedbackPolicy)
    {A C : ℕ → Ω → ℝ} (hA : ∀ t, 1 ≤ t → Measurable (A t))
    (hC : ∀ t, 1 ≤ t → Measurable (C t)) (n : ℕ) : Measurable (policyHistory pol A C n) :=
  (measurable_family_history_and_rate (pol := fun _ ↦ pol) (fun _ _ _ ↦ measurable_const) hA hC n).1
lemma measurable_policyRate {Ω : Type*} [MeasurableSpace Ω] (pol : DeterministicFeedbackPolicy)
    {A C : ℕ → Ω → ℝ} (hA : ∀ t, 1 ≤ t → Measurable (A t))
    (hC : ∀ t, 1 ≤ t → Measurable (C t)) (τ : ℕ) : Measurable (policyRate pol A C τ) :=
  (measurable_family_history_and_rate (pol := fun _ ↦ pol) (fun _ _ _ ↦ measurable_const) hA hC τ).2

private noncomputable abbrev envHist (pol : DeterministicFeedbackPolicy) (n : ℕ) :=
  policyHistory pol converseArrival converseCapacity n
private noncomputable abbrev envRate (pol : DeterministicFeedbackPolicy) (τ : ℕ) :=
  policyRate pol converseArrival converseCapacity τ
private lemma measurable_converseHistory (pol : DeterministicFeedbackPolicy) (n : ℕ) :
    Measurable (envHist pol n) :=
  measurable_policyHistory pol (fun t _ ↦ measurable_converseArrival t)
    (fun t _ ↦ measurable_converseCapacity t) n
private lemma measurable_converseRate (pol : DeterministicFeedbackPolicy) (τ : ℕ) :
    Measurable (envRate pol τ) :=
  measurable_policyRate pol (fun t _ ↦ measurable_converseArrival t)
    (fun t _ ↦ measurable_converseCapacity t) τ
private lemma integrable_of_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (a b : ℝ) (hf : Measurable f) (hb : ∀ ω, f ω ∈ Set.Icc a b) : Integrable f μ :=
  Integrable.of_mem_Icc a b hf.aemeasurable (Filter.Eventually.of_forall hb)
private lemma measurableSet_preimage_converseInterval {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℝ) (k : ℕ) {f : Ω → ℝ} (hf : Measurable f) :
    MeasurableSet {ω | f ω ∈ converseInterval ε k} := by
  simp only [converseInterval_def]; exact measurableSet_Ioc.preimage hf

/-- Number of slots in `{1, ..., t}` in which the rate process `V` selects a rate in `ℐ_k`. -/
noncomputable def intervalPullCount {Ω : Type*} (ε : ℝ) (k : ℕ)
    (V : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ τ ∈ Icc 1 t, if V τ ω ∈ converseInterval ε k then 1 else 0
private noncomputable abbrev envPull (ε : ℝ) (k : ℕ) (pol : DeterministicFeedbackPolicy) :=
  intervalPullCount ε k (envRate pol)
@[simp] lemma intervalPullCount_zero {Ω : Type*} (ε : ℝ) (k : ℕ) (V : ℕ → Ω → ℝ) (ω : Ω) :
    intervalPullCount ε k V 0 ω = 0 := by simp [intervalPullCount]
lemma intervalPullCount_mem_Icc {Ω : Type*} (ε : ℝ) (k : ℕ) (V : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    intervalPullCount ε k V t ω ∈ Set.Icc (0 : ℝ) (t : ℝ) :=
  ⟨sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num,
    (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> norm_num).trans_eq
      (by simp [Nat.card_Icc])⟩
lemma measurable_intervalPullCount {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (k : ℕ)
    {V : ℕ → Ω → ℝ} (t : ℕ) (hV : ∀ τ ∈ Icc 1 t, Measurable (V τ)) :
    Measurable (intervalPullCount ε k V t) := Finset.measurable_sum _ fun τ hτ ↦
  Measurable.ite (measurableSet_preimage_converseInterval ε k (hV τ hτ))
    measurable_const measurable_const
lemma sum_intervalPullCount_le {Ω : Type*} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    (V : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ∑ k ∈ Icc 1 (converseEnvCount ε), intervalPullCount ε k V t ω ≤ (t : ℝ) := by
  unfold intervalPullCount; rw [sum_comm]
  refine (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun τ _ ↦ ?_).trans_eq (by simp [Nat.card_Icc])
  rw [sum_boole]; exact_mod_cast (card_le_one.mpr fun j hj k hk ↦ by
    rw [mem_filter] at hj hk; by_contra hne
    exact Set.disjoint_left.mp (pairwiseDisjoint_converseInterval hε0 hε1
      (Set.mem_Ici.mpr (mem_Icc.mp hj.1).1) (Set.mem_Ici.mpr (mem_Icc.mp hk.1).1) hne) hj.2 hk.2)

/-! ### Prefix factorization of the history PMF on `ConverseSampleSpace` -/

private def extendPrefix (n : ℕ) (p : Icc 1 n → Bool × ℝ) : ConverseSampleSpace :=
  fun t ↦ if ht : 1 ≤ t ∧ t ≤ n then p ⟨t, mem_Icc.mpr ht⟩ else (false, 0)
private noncomputable def prefixPolicyHistory (pol : DeterministicFeedbackPolicy) (n : ℕ)
    (p : Icc 1 n → Bool × ℝ) : Icc 1 n → Bool × Bool := envHist pol n (extendPrefix n p)
private lemma measurable_prefixPolicyHistory (pol : DeterministicFeedbackPolicy) (n : ℕ) :
    Measurable (prefixPolicyHistory pol n) :=
  (measurable_converseHistory pol n).comp <| measurable_pi_iff.mpr fun t ↦ by
    unfold extendPrefix; split_ifs with ht
    · exact measurable_pi_apply (⟨t, mem_Icc.mpr ht⟩ : Icc 1 n)
    · exact measurable_const
private lemma policyHistory_congr_slots {Ω₁ Ω₂ : Type*} (pol : DeterministicFeedbackPolicy)
    {A₁ C₁ : ℕ → Ω₁ → ℝ} {A₂ C₂ : ℕ → Ω₂ → ℝ} {n : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hA : ∀ t, 1 ≤ t → t ≤ n → A₁ t ω₁ = A₂ t ω₂)
    (hC : ∀ t, 1 ≤ t → t ≤ n → C₁ t ω₁ = C₂ t ω₂) :
    policyHistory pol A₁ C₁ n ω₁ = policyHistory pol A₂ C₂ n ω₂ := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    change extendHistory (policyHistory pol A₁ C₁ k ω₁) _ =
      extendHistory (policyHistory pol A₂ C₂ k ω₂) _
    rw [ih (fun t ht1 htk ↦ hA t ht1 (by omega)) (fun t ht1 htk ↦ hC t ht1 (by omega)),
      hA (k + 1) (by omega) le_rfl, hC (k + 1) (by omega) le_rfl]
private lemma policyHistory_eq_prefix (pol : DeterministicFeedbackPolicy) (n : ℕ)
    (ω : ConverseSampleSpace) : envHist pol n ω = prefixPolicyHistory pol n (conversePrefix n ω) :=
  policyHistory_congr_slots pol
    (fun t ht1 htn ↦ by simp [converseArrival_apply, extendPrefix, conversePrefix_apply, ht1, htn])
    (fun t ht1 htn ↦ by simp [converseCapacity_apply, extendPrefix, conversePrefix_apply, ht1, htn])
private noncomputable def historyPmf (pol : DeterministicFeedbackPolicy) (ε : ℝ) (i n : ℕ)
    (h : Icc 1 n → Bool × Bool) : ℝ := (converseEnvMeasure ε i).real {ω | envHist pol n ω = h}
private lemma historyPmf_nonneg (pol : DeterministicFeedbackPolicy) (ε : ℝ) (i n : ℕ)
    (h : Icc 1 n → Bool × Bool) : 0 ≤ historyPmf pol ε i n h := measureReal_nonneg
private noncomputable def bernoulliPmf (θ : ℝ) (b : Bool) : ℝ := if b then θ else 1 - θ
private lemma historyPmf_succ {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    (pol : DeterministicFeedbackPolicy) {i : ℕ} (hi : i ≤ converseEnvCount ε)
    (n : ℕ) (h : Icc 1 n → Bool × Bool) (a b : Bool) :
    historyPmf pol ε i (n + 1) (extendHistory h (a, b)) = historyPmf pol ε i n h * (1 / 2) *
      bernoulliPmf (converseTailProb ε i (pol.chooseRate (n + 1) h a)) b := by
  let S : Set (Icc 1 n → Bool × ℝ) := prefixPolicyHistory pol n ⁻¹' {h}
  have hS : MeasurableSet S := (measurable_prefixPolicyHistory pol n) (measurableSet_singleton h)
  have hb : {ω | envHist pol n ω = h} = {ω | conversePrefix n ω ∈ S} := by
    ext ω; simp [S, policyHistory_eq_prefix]
  let v := pol.chooseRate (n + 1) h a
  have hstep_iff : ∀ ω : ConverseSampleSpace, (envHist pol (n + 1) ω = extendHistory h (a, b)) ↔
      conversePrefix n ω ∈ S ∧ (ω (n + 1)).1 = a ∧ isLe v (converseCapacity (n + 1) ω) = b :=
    fun ω ↦ ⟨fun hω ↦ by
      have hp1 := (restrictHistory_policyHistory pol converseArrival converseCapacity
        (Nat.le_succ n) ω).symm.trans (congr_arg (restrictHistory (Nat.le_succ n)) hω)
      rw [restrictHistory_extendHistory] at hp1
      have hp_last := congr_fun hω ⟨n + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
      change extendHistory (envHist pol n ω) _ ⟨n + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ = _
        at hp_last
      rw [extendHistory_last, extendHistory_last, isOne_converseArrival, hp1,
        Prod.mk.injEq] at hp_last
      rcases hp_last with ⟨ha_eq, hb_eq⟩; rw [ha_eq] at hb_eq
      exact ⟨by simpa [S, policyHistory_eq_prefix] using hp1, ha_eq, hb_eq⟩,
    fun ⟨hSn, ha_eq, hb_eq⟩ ↦ by
      have hh : policyHistory pol converseArrival converseCapacity n ω = h := by
        simpa [S, policyHistory_eq_prefix] using hSn
      change extendHistory (policyHistory pol converseArrival converseCapacity n ω) _ = _
      rw [hh, isOne_converseArrival, ha_eq, hb_eq]⟩
  unfold historyPmf bernoulliPmf; cases b with
  | true =>
    rw [show {ω | envHist pol (n + 1) ω = extendHistory h (a, true)} =
        {ω | conversePrefix n ω ∈ S ∧ (ω (n + 1)).1 = a ∧ v ≤ converseCapacity (n + 1) ω} by
        ext ω; simp only [Set.mem_ofPred_eq, hstep_iff, isLe, decide_eq_true_iff],
      hb, converseEnvMeasure_prefix_step_le hε0 hε1 hi n hS a v]; simp only [↓reduceIte, v]
  | false =>
    rw [show {ω | envHist pol (n + 1) ω = extendHistory h (a, false)} =
        {ω | conversePrefix n ω ∈ S ∧ (ω (n + 1)).1 = a ∧ converseCapacity (n + 1) ω < v} by
        ext ω; simp only [Set.mem_ofPred_eq, hstep_iff, isLe, decide_eq_false_iff_not, not_le],
      hb, converseEnvMeasure_prefix_step_lt hε0 hε1 hi n hS a v]
    simp only [Bool.false_eq_true, ↓reduceIte, v]
private lemma integral_comp_fintype {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α}
    (hX : ∀ x : α, MeasurableSet {ω | X ω = x}) (g : α → ℝ) :
    ∫ ω, g (X ω) ∂P = ∑ x : α, P.real {ω | X ω = x} * g x := by
  classical
  simp_rw [show ∀ ω, g (X ω) = ∑ x : α, Set.indicator {ω' | X ω' = x} (fun _ ↦ g x) ω from
    fun _ ↦ by simp [Set.indicator]]
  rw [integral_finsetSum univ fun x _ ↦ (integrable_const (g x)).indicator (hX x)]
  exact sum_congr rfl fun x _ ↦ by rw [integral_indicator_const (g x) (hX x), smul_eq_mul]
private lemma integral_slot_converse {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    (pol : DeterministicFeedbackPolicy) {i : ℕ} (hi : i ≤ converseEnvCount ε) (n : ℕ)
    (Φ : (Icc 1 n → Bool × Bool) → Bool → Bool → ℝ) :
    (∫ ω, Φ (envHist pol n ω) (ω (n + 1)).1
        (isLe (envRate pol (n + 1) ω) (converseCapacity (n + 1) ω)) ∂converseEnvMeasure ε i) =
      ∑ h : (Icc 1 n → Bool × Bool), ∑ a : Bool, ∑ b : Bool, historyPmf pol ε i n h * (1 / 2) *
        bernoulliPmf (converseTailProb ε i (pol.chooseRate (n + 1) h a)) b * Φ h a b := by
  let g : (Icc 1 (n + 1) → Bool × Bool) → ℝ := fun H ↦
    let p := equivHistorySucc (Bool × Bool) n H; Φ p.1 p.2.1 p.2.2
  have heq : ∀ ω, Φ (envHist pol n ω) (ω (n + 1)).1
      (isLe (envRate pol (n + 1) ω) (converseCapacity (n + 1) ω)) = g (envHist pol (n + 1) ω) :=
    fun ω ↦ by
      change _ = Φ (restrictHistory (Nat.le_succ n) (envHist pol (n + 1) ω))
        (envHist pol (n + 1) ω ⟨n + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩).1
        (envHist pol (n + 1) ω ⟨n + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩).2
      dsimp only [envHist, envRate]
      rw [restrictHistory_policyHistory pol converseArrival converseCapacity (Nat.le_succ n) ω,
        policyHistory_salvage pol converseArrival converseCapacity ω
          ⟨n + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩, isOne_converseArrival]
  simp_rw [heq]; rw [integral_comp_fintype (converseEnvMeasure ε i)
      (fun H ↦ (measurable_converseHistory pol (n + 1)) (measurableSet_singleton H)) g,
    ← Equiv.sum_comp (equivHistorySucc (Bool × Bool) n).symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]; refine sum_congr rfl fun h _ ↦ sum_congr rfl fun a _ ↦
    sum_congr rfl fun b _ ↦ ?_
  change historyPmf pol ε i (n + 1) (extendHistory h (a, b)) *
    g ((equivHistorySucc (Bool × Bool) n).symm (h, a, b)) = _
  rw [historyPmf_succ hε0 hε1 pol hi n h a b]; dsimp only [g]; rw [Equiv.apply_symm_apply]

/-! ### Discrete Pinsker inequality, KL chain rule, and pull-count shift bound -/

private noncomputable def klTerm (u v : ℝ) : ℝ := if u = 0 then 0 else u * Real.log (u / v)
private lemma klTerm_zero_left (v : ℝ) : klTerm 0 v = 0 := by simp [klTerm]
private lemma klTerm_of_ne_zero {u : ℝ} (hu : u ≠ 0) (v : ℝ) :
    klTerm u v = u * Real.log (u / v) := by simp [klTerm, hu]
private lemma klTerm_self (u : ℝ) : klTerm u u = 0 := by by_cases hu : u = 0 <;> simp [klTerm, hu]
private noncomputable def discreteKL {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x, klTerm (p x) (q x)
private lemma pinsker_scalar_ineq {u : ℝ} (hu : 0 < u) :
    3 * (u - 1) ^ 2 ≤ (2 * u + 4) * (u * Real.log u - u + 1) := by
  let φ : ℝ → ℝ := fun x ↦ (2 * x + 4) * InformationTheory.klFun x - 3 * (x - 1) ^ 2
  let φ' : ℝ → ℝ := fun x ↦ (4 * x + 4) * Real.log x - 8 * (x - 1)
  have hφ_d : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (φ' x) x := fun x (hx : 0 < x) ↦
    (((((hasDerivAt_id' x).const_mul 2).add_const 4).mul (InformationTheory.hasDerivAt_klFun
      hx.ne')).sub ((((hasDerivAt_id' x).sub_const 1).pow 2).const_mul 3)).congr_deriv
      (by dsimp [φ']; rw [InformationTheory.klFun_apply]; ring)
  have hφ'_d : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt φ' (4 * Real.log x + 4 / x - 4) x :=
    fun x (hx : 0 < x) ↦ (((((hasDerivAt_id' x).const_mul 4).add_const 4).mul (Real.hasDerivAt_log
      hx.ne')).sub (((hasDerivAt_id' x).sub_const 1).const_mul 8)).congr_deriv
      (by have : x ≠ 0 := hx.ne'; field_simp; ring)
  have hφ'_mono : MonotoneOn φ' (Set.Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx ↦ (hφ'_d x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hφ'_d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      have hx0 : 0 < x := interior_subset hx
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
      rw [Real.log_inv, inv_eq_one_div] at hlog
      rw [(hφ'_d x hx0).deriv, show 4 / x = 4 * (1 / x) by ring]; linarith
  have hcont : ContinuousOn φ (Set.Ioi 0) := fun x hx ↦ (hφ_d x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (Set.Ioi 0) :=
    fun x hx ↦ (hφ_d x hx).differentiableAt.differentiableWithinAt
  have hφ_nn : 0 ≤ φ u := by
    rw [← show φ 1 = 0 by simp [φ, InformationTheory.klFun_one]]; rcases le_total u 1 with hu1 | hu1
    · exact antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) (hcont.mono Set.Ioc_subset_Ioi_self)
        (hdiff.mono (interior_subset.trans Set.Ioc_subset_Ioi_self)) (fun x hx ↦ by
          have hxm := interior_subset hx
          rw [(hφ_d x hxm.1).deriv, ← show φ' 1 = 0 by simp [φ']]
          exact hφ'_mono hxm.1 zero_lt_one hxm.2) ⟨hu, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1
    · have hsub : Set.Ici (1 : ℝ) ⊆ Set.Ioi 0 := Set.Ici_subset_Ioi.mpr zero_lt_one
      exact monotoneOn_of_deriv_nonneg (convex_Ici 1) (hcont.mono hsub)
        (hdiff.mono (interior_subset.trans hsub)) (fun x hx ↦ by
          have hx1 : 1 ≤ x := interior_subset hx
          rw [(hφ_d x (hsub hx1)).deriv, ← show φ' 1 = 0 by simp [φ']]
          exact hφ'_mono zero_lt_one (hsub hx1) hx1) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu1)
        hu1
  dsimp [φ] at hφ_nn; rw [InformationTheory.klFun_apply] at hφ_nn; linarith
private lemma discrete_pinsker {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hsum_p : ∑ x, p x = 1) (hsum_q : ∑ x, q x = 1)
    (hac : ∀ x, q x = 0 → p x = 0) : (∑ x, |p x - q x|) ^ 2 ≤ 2 * discreteKL p q := by
  have hterm_nn : ∀ x, 0 ≤ klTerm (p x) (q x) - p x + q x := fun x ↦ by
    rcases eq_or_lt_of_le (hp x) with hp0 | hp_pos
    · rw [← hp0, klTerm_zero_left]; linarith [hq x]
    · have hq_pos : 0 < q x := lt_of_le_of_ne (hq x) fun h0 ↦ hp_pos.ne' (hac x h0.symm)
      rw [← show q x * InformationTheory.klFun (p x / q x) = klTerm (p x) (q x) - p x + q x by
        rw [InformationTheory.klFun_apply, klTerm_of_ne_zero hp_pos.ne']
        have : q x ≠ 0 := hq_pos.ne'; field_simp; ring]
      exact mul_nonneg hq_pos.le (InformationTheory.klFun_nonneg (div_nonneg hp_pos.le hq_pos.le))
  have hpoint : ∀ x, |p x - q x| ≤
      Real.sqrt ((2 * p x + 4 * q x) / 3) * Real.sqrt (klTerm (p x) (q x) - p x + q x) := fun x ↦ by
    rw [← Real.sqrt_mul (by linarith [hp x, hq x]), ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_; rcases eq_or_lt_of_le (hp x) with hp0 | hp_pos
    · rw [← hp0, klTerm_zero_left]; nlinarith [hq x]
    · have hq_pos : 0 < q x := lt_of_le_of_ne (hq x) fun h0 ↦ hp_pos.ne' (hac x h0.symm)
      have hsc := mul_le_mul_of_nonneg_left (pinsker_scalar_ineq (div_pos hp_pos hq_pos))
        (sq_nonneg (q x))
      have h1 : q x ^ 2 * (3 * (p x / q x - 1) ^ 2) = 3 * (p x - q x) ^ 2 := by
        have : q x ≠ 0 := hq_pos.ne'; field_simp
      have h2 : q x ^ 2 * ((2 * (p x / q x) + 4) * (p x / q x * Real.log (p x / q x) -
          p x / q x + 1)) = (2 * p x + 4 * q x) * (klTerm (p x) (q x) - p x + q x) := by
        rw [klTerm_of_ne_zero hp_pos.ne']; have : q x ≠ 0 := hq_pos.ne'; field_simp
      linarith
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ abs_nonneg _)
    (sum_le_sum fun x _ ↦ hpoint x) 2).trans ((sum_mul_sq_le_sq_mul_sq univ _ _).trans_eq ?_)
  rw [show ∑ x, (Real.sqrt ((2 * p x + 4 * q x) / 3)) ^ 2 = 2 by
      simp_rw [show ∀ x, (Real.sqrt ((2 * p x + 4 * q x) / 3)) ^ 2 = (2 : ℝ) / 3 * p x +
        4 / 3 * q x from fun x ↦ by rw [Real.sq_sqrt (by linarith [hp x, hq x])]; ring,
        sum_add_distrib, ← mul_sum, hsum_p, hsum_q]; norm_num,
    show ∑ x, (Real.sqrt (klTerm (p x) (q x) - p x + q x)) ^ 2 = discreteKL p q by
      simp_rw [show ∀ x, (Real.sqrt (klTerm (p x) (q x) - p x + q x)) ^ 2 =
        klTerm (p x) (q x) - p x + q x from fun x ↦ Real.sq_sqrt (hterm_nn x),
        sum_add_distrib, sum_sub_distrib, hsum_p, hsum_q]; unfold discreteKL; ring]
private lemma bernoulliPmf_converse_ac {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) (v : ℝ) (b : Bool)
    (h0 : bernoulliPmf (converseTailProb ε k v) b = 0) :
    bernoulliPmf (converseTailProb ε 0 v) b = 0 := by
  by_cases hv : v ∈ converseInterval ε k
  · obtain ⟨_, _, _⟩ := converseTailProb_bounds_of_mem hε0 hε1 hk hv
    cases b <;> simp only [bernoulliPmf, ↓reduceIte, Bool.false_eq_true] at h0 <;> linarith
  · have hk1 := (mem_Icc.mp hk).1; rwa [converseTailProb_eq_zero_of_notMem (by omega) hv] at h0
private lemma bernoulliKL_converse_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) (v : ℝ) :
    (∑ b : Bool, klTerm (bernoulliPmf (converseTailProb ε 0 v) b)
        (bernoulliPmf (converseTailProb ε k v) b)) ≤
      if v ∈ converseInterval ε k then 56 * ε ^ 2 else 0 := by
  by_cases hv : v ∈ converseInterval ε k
  · simp only [hv, ↓reduceIte]
    obtain ⟨h0p, _, _⟩ := converseTailProb_bounds_of_mem hε0 hε1 hk hv
    rw [show (∑ b : Bool, klTerm (bernoulliPmf (converseTailProb ε 0 v) b)
          (bernoulliPmf (converseTailProb ε k v) b)) =
        InformationTheory.binaryKLDiv (converseTailProb ε 0 v) (converseTailProb ε k v) by
      rw [Fintype.sum_bool, InformationTheory.binaryKLDiv_def]
      simp only [bernoulliPmf, ↓reduceIte, Bool.false_eq_true, klTerm_of_ne_zero h0p.ne',
        klTerm_of_ne_zero (by linarith : 1 - converseTailProb ε 0 v ≠ 0)]]
    exact binaryKLDiv_converseTailProb_le hε0 hε1 hk hv
  · have hk1 := (mem_Icc.mp hk).1; simp only [hv, ↓reduceIte]
    rw [converseTailProb_eq_zero_of_notMem (by omega) hv, Fintype.sum_bool, klTerm_self,
      klTerm_self, add_zero]
private lemma historyPmf_ac {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    (pol : DeterministicFeedbackPolicy) {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) :
    ∀ (n : ℕ) (h : Icc 1 n → Bool × Bool),
      historyPmf pol ε k n h = 0 → historyPmf pol ε 0 n h = 0 := by
  obtain ⟨_, hk2⟩ := mem_Icc.mp hk; intro n; induction n with
  | zero =>
    intro h h0; unfold historyPmf at h0
    rw [Set.eq_univ_of_forall (s := {ω | envHist pol 0 ω = h})
        fun _ ↦ Subsingleton.elim _ _, probReal_univ] at h0
    norm_num at h0
  | succ m ih =>
    intro h' h0; obtain ⟨⟨h, a, b⟩, rfl⟩ := (equivHistorySucc (Bool × Bool) m).symm.surjective h'
    change historyPmf pol ε k (m + 1) (extendHistory h (a, b)) = 0 at h0
    change historyPmf pol ε 0 (m + 1) (extendHistory h (a, b)) = 0
    rw [historyPmf_succ hε0 hε1 pol hk2 m h a b] at h0
    rw [historyPmf_succ hε0 hε1 pol (Nat.zero_le _) m h a b]
    rcases mul_eq_zero.mp h0 with hprev | hbern
    · rw [ih h (by linarith)]; ring
    · rw [bernoulliPmf_converse_ac hε0 hε1 hk _ b hbern, mul_zero]
private lemma klTerm_chain {p0 pk : ℝ} {u w : Bool → ℝ} (hp0 : 0 ≤ p0) (hpk : 0 ≤ pk)
    (hu : ∀ b, 0 ≤ u b) (hw : ∀ b, 0 ≤ w b) (hus : u true + u false = 1)
    (hac0 : pk = 0 → p0 = 0) (hac : ∀ b, w b = 0 → u b = 0) :
    (∑ b : Bool, klTerm (p0 * (1 / 2) * u b) (pk * (1 / 2) * w b)) =
      (1 / 2) * klTerm p0 pk + p0 * (1 / 2) * ∑ b : Bool, klTerm (u b) (w b) := by
  rcases eq_or_lt_of_le hp0 with hp0_z | hp0_p
  · rw [← hp0_z]; simp [klTerm_zero_left]
  · have hpk_p : 0 < pk := lt_of_le_of_ne hpk fun hz ↦ hp0_p.ne' (hac0 hz.symm)
    have hb : ∀ b : Bool, klTerm (p0 * (1 / 2) * u b) (pk * (1 / 2) * w b) =
        (1 / 2) * u b * klTerm p0 pk + p0 * (1 / 2) * klTerm (u b) (w b) := fun b ↦ by
      rcases eq_or_lt_of_le (hu b) with hub_z | hub_p
      · rw [← hub_z]; simp [klTerm_zero_left]
      · have hwb_p : 0 < w b := lt_of_le_of_ne (hw b) fun hz ↦ hub_p.ne' (hac b hz.symm)
        rw [klTerm_of_ne_zero (by positivity), klTerm_of_ne_zero hp0_p.ne',
          klTerm_of_ne_zero hub_p.ne', show (p0 * (1 / 2) * u b) / (pk * (1 / 2) * w b) =
            (p0 / pk) * (u b / w b) by field_simp,
          Real.log_mul (div_pos hp0_p hpk_p).ne' (div_pos hub_p hwb_p).ne']; ring
    rw [Fintype.sum_bool, Fintype.sum_bool, hb true, hb false]
    linear_combination ((1 : ℝ) / 2 * klTerm p0 pk) * hus
private lemma discreteKL_historyPmf_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    (pol : DeterministicFeedbackPolicy) {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) (T : ℕ) :
    discreteKL (historyPmf pol ε 0 T) (historyPmf pol ε k T) ≤
      56 * ε ^ 2 * ∫ ω, envPull ε k pol T ω ∂converseEnvMeasure ε 0 := by
  obtain ⟨_, hk2⟩ := mem_Icc.mp hk; induction T with
  | zero =>
    have huniv : ∀ i (h : Icc 1 0 → Bool × Bool), historyPmf pol ε i 0 h = 1 := fun i h ↦ by
      unfold historyPmf
      rw [Set.eq_univ_of_forall (s := {ω | envHist pol 0 ω = h}) fun _ ↦ Subsingleton.elim _ _,
        probReal_univ]
    unfold discreteKL; simp [huniv, klTerm_self]
  | succ n ih =>
    have hstep_kl : discreteKL (historyPmf pol ε 0 (n + 1)) (historyPmf pol ε k (n + 1)) =
        discreteKL (historyPmf pol ε 0 n) (historyPmf pol ε k n) +
          ∑ h : (Icc 1 n → Bool × Bool), ∑ a : Bool, historyPmf pol ε 0 n h * (1 / 2) *
            ∑ b : Bool, klTerm (bernoulliPmf (converseTailProb ε 0 (pol.chooseRate (n + 1) h a)) b)
              (bernoulliPmf (converseTailProb ε k (pol.chooseRate (n + 1) h a)) b) := by
      unfold discreteKL; rw [← Equiv.sum_comp (equivHistorySucc (Bool × Bool) n).symm,
        Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hterm : ∀ (h : Icc 1 n → Bool × Bool) (a : Bool),
          (∑ b : Bool, klTerm (historyPmf pol ε 0 (n + 1) (extendHistory h (a, b)))
            (historyPmf pol ε k (n + 1) (extendHistory h (a, b)))) =
            (1 / 2) * klTerm (historyPmf pol ε 0 n h) (historyPmf pol ε k n h) +
              historyPmf pol ε 0 n h * (1 / 2) * ∑ b : Bool, klTerm
                (bernoulliPmf (converseTailProb ε 0 (pol.chooseRate (n + 1) h a)) b)
                (bernoulliPmf (converseTailProb ε k (pol.chooseRate (n + 1) h a)) b) := by
        intro h a; let v := pol.chooseRate (n + 1) h a
        simp_rw [historyPmf_succ hε0 hε1 pol (Nat.zero_le _) n h a,
          historyPmf_succ hε0 hε1 pol hk2 n h a]
        refine klTerm_chain (historyPmf_nonneg pol ε 0 n h) (historyPmf_nonneg pol ε k n h)
          (fun b ↦ ?_) (fun b ↦ ?_)
          (by simp only [bernoulliPmf, ↓reduceIte, Bool.false_eq_true]; ring)
          (historyPmf_ac hε0 hε1 pol hk n h) (bernoulliPmf_converse_ac hε0 hε1 hk v)
        · have hm := converseTailProb_mem_Icc hε0 hε1 (Nat.zero_le _) v
          cases b <;> simp only [bernoulliPmf, ↓reduceIte, Bool.false_eq_true] <;>
            linarith [hm.1, hm.2]
        · have hm := converseTailProb_mem_Icc hε0 hε1 hk2 v
          cases b <;> simp only [bernoulliPmf, ↓reduceIte, Bool.false_eq_true] <;>
            linarith [hm.1, hm.2]
      simp_rw [show ∀ h a b, (equivHistorySucc (Bool × Bool) n).symm (h, a, b) =
        extendHistory h (a, b) from fun _ _ _ ↦ rfl, hterm, sum_add_distrib,
        show ∀ h : Icc 1 n → Bool × Bool,
          (∑ _a : Bool, (1 / 2 : ℝ) * klTerm (historyPmf pol ε 0 n h) (historyPmf pol ε k n h)) =
            klTerm (historyPmf pol ε 0 n h) (historyPmf pol ε k n h)
          from fun _ ↦ by rw [Fintype.sum_bool]; ring]
    have hsplit_pull : (∫ ω, envPull ε k pol (n + 1) ω ∂converseEnvMeasure ε 0) =
        (∫ ω, envPull ε k pol n ω ∂converseEnvMeasure ε 0) +
        ∑ h : (Icc 1 n → Bool × Bool), ∑ a : Bool, historyPmf pol ε 0 n h * (1 / 2) *
          (if pol.chooseRate (n + 1) h a ∈ converseInterval ε k then 1 else 0) := by
      have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
        ext τ; simp only [mem_Icc, mem_insert]; omega
      simp_rw [show ∀ ω, envPull ε k pol (n + 1) ω = envPull ε k pol n ω +
          if envRate pol (n + 1) ω ∈ converseInterval ε k then 1 else 0 from fun _ ↦ by
        unfold envPull intervalPullCount; rw [hIcc, sum_insert (by simp), add_comm]]
      rw [integral_add
        (integrable_of_Icc 0 n (measurable_intervalPullCount ε k n fun τ _ ↦
          measurable_converseRate pol τ) (intervalPullCount_mem_Icc ε k _ n))
        (integrable_of_Icc 0 1 (Measurable.ite (measurableSet_preimage_converseInterval ε k
          (measurable_converseRate pol (n + 1))) measurable_const measurable_const)
          fun _ ↦ by split_ifs <;> simp)]
      congr 1; simp_rw [envRate, policyRate_succ_isOne, isOne_converseArrival]
      rw [integral_slot_converse hε0 hε1 pol (Nat.zero_le _) n
        (fun h a _ ↦ if pol.chooseRate (n + 1) h a ∈ converseInterval ε k then 1 else 0)]
      exact sum_congr rfl fun h _ ↦ sum_congr rfl fun a _ ↦ by
        rw [Fintype.sum_bool]; simp only [bernoulliPmf, ↓reduceIte, Bool.false_eq_true]; ring
    rw [hstep_kl, hsplit_pull, mul_add, Finset.mul_sum]
    refine add_le_add ih (sum_le_sum fun h _ ↦ ?_)
    rw [Finset.mul_sum]; refine sum_le_sum fun a _ ↦ ?_
    let v := pol.chooseRate (n + 1) h a
    calc historyPmf pol ε 0 n h * (1 / 2) * ∑ b : Bool, klTerm
          (bernoulliPmf (converseTailProb ε 0 v) b) (bernoulliPmf (converseTailProb ε k v) b)
        ≤ historyPmf pol ε 0 n h * (1 / 2) * (if v ∈ converseInterval ε k then 56 * ε ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left (bernoulliKL_converse_le hε0 hε1 hk v)
            (mul_nonneg (historyPmf_nonneg pol ε 0 n h) (by norm_num))
      _ = 56 * ε ^ 2 * (historyPmf pol ε 0 n h * (1 / 2) *
            if v ∈ converseInterval ε k then 1 else 0) := by
          by_cases hm : v ∈ converseInterval ε k <;> simp only [hm, ↓reduceIte] <;> ring

/-- Expected pull-count shift bound between environment `k ∈ {1, ..., K}` and environment `0`:
for any deterministic binary-feedback policy `pol` and any `t ≤ T`,
`𝔼^k[N_k(t)] ≤ 𝔼^0[N_k(t)] + 4 √7 ε t √(𝔼^0[N_k(T)])`. -/
theorem converse_pullCount_diff_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    (pol : DeterministicFeedbackPolicy) {T t : ℕ} (htT : t ≤ T)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) :
    (∫ ω, intervalPullCount ε k (policyRate pol converseArrival converseCapacity) t ω
        ∂converseEnvMeasure ε k) ≤
      (∫ ω, intervalPullCount ε k (policyRate pol converseArrival converseCapacity) t ω
          ∂converseEnvMeasure ε 0) +
        4 * Real.sqrt 7 * ε * (t : ℝ) *
          Real.sqrt (∫ ω, intervalPullCount ε k
            (policyRate pol converseArrival converseCapacity) T ω ∂converseEnvMeasure ε 0) := by
  let g : (Icc 1 T → Bool × Bool) → ℝ := fun H ↦ ∑ τ ∈ Icc 1 t,
    if hs : 1 ≤ τ ∧ τ ≤ T then if pol.chooseRate τ (restrictHistory (by omega : τ - 1 ≤ T) H)
      (H ⟨τ, mem_Icc.mpr hs⟩).1 ∈ converseInterval ε k then 1 else 0 else 0
  have hg_eq : ∀ ω, envPull ε k pol t ω = g (envHist pol T ω) := fun ω ↦ by
    unfold envPull intervalPullCount; dsimp only [g]; refine sum_congr rfl fun τ hτ ↦ ?_
    obtain ⟨hτ1, hτt⟩ := mem_Icc.mp hτ
    have hs : 1 ≤ τ ∧ τ ≤ T := ⟨hτ1, hτt.trans htT⟩; simp only [hs, and_self, ↓reduceDIte]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hτ1
    have hv_eq : envRate pol (m + 1) ω = pol.chooseRate (m + 1)
        (restrictHistory (by omega : m ≤ T) (envHist pol T ω))
        (envHist pol T ω ⟨m + 1, mem_Icc.mpr hs⟩).1 := by
      dsimp only [envRate, envHist]
      rw [policyRate_succ_isOne, restrictHistory_policyHistory pol converseArrival
        converseCapacity (by omega : m ≤ T) ω,
        policyHistory_salvage pol converseArrival converseCapacity ω ⟨m + 1, mem_Icc.mpr hs⟩]
    simp only [hv_eq]
  have hg_mem : ∀ H, g H ∈ Set.Icc (0 : ℝ) (t : ℝ) := fun H ↦
    ⟨sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num,
      (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> norm_num).trans_eq
        (by simp [Nat.card_Icc])⟩
  have hmeas_H : ∀ H, MeasurableSet {ω | envHist pol T ω = H} :=
    fun H ↦ (measurable_converseHistory pol T) (measurableSet_singleton H)
  have hint_eq : ∀ i, (∫ ω, envPull ε k pol t ω ∂converseEnvMeasure ε i) =
      ∑ H : (Icc 1 T → Bool × Bool), historyPmf pol ε i T H * g H := fun i ↦ by
    simp_rw [hg_eq]; exact integral_comp_fintype (converseEnvMeasure ε i) hmeas_H g
  have hpmf_sum : ∀ i, ∑ H : (Icc 1 T → Bool × Bool), historyPmf pol ε i T H = 1 := fun i ↦ by
    change ∑ H, (converseEnvMeasure ε i).real _ = 1
    simpa using (integral_comp_fintype (converseEnvMeasure ε i) hmeas_H (fun _ ↦ (1 : ℝ))).symm
  have hpinsker := discrete_pinsker (p := historyPmf pol ε 0 T) (q := historyPmf pol ε k T)
    (historyPmf_nonneg pol ε 0 T) (historyPmf_nonneg pol ε k T)
    (hpmf_sum 0) (hpmf_sum k) (historyPmf_ac hε0 hε1 pol hk T)
  have htv : (∫ ω, envPull ε k pol t ω ∂converseEnvMeasure ε k) -
      (∫ ω, envPull ε k pol t ω ∂converseEnvMeasure ε 0) ≤
      (t : ℝ) * ∑ H, |historyPmf pol ε 0 T H - historyPmf pol ε k T H| := by
    rw [hint_eq k, hint_eq 0, ← sum_sub_distrib, mul_sum]; refine sum_le_sum fun H _ ↦ ?_
    have hgH := hg_mem H
    have habs : historyPmf pol ε k T H - historyPmf pol ε 0 T H ≤
        |historyPmf pol ε 0 T H - historyPmf pol ε k T H| := by
      rw [abs_sub_comm]; exact le_abs_self _
    nlinarith [mul_le_mul_of_nonneg_right habs hgH.1, hgH.2,
      abs_nonneg (historyPmf pol ε 0 T H - historyPmf pol ε k T H)]
  have hkl := discreteKL_historyPmf_le hε0 hε1 pol hk T
  have hE0_nn : 0 ≤ ∫ ω, envPull ε k pol T ω ∂converseEnvMeasure ε 0 :=
    integral_nonneg fun ω ↦ (intervalPullCount_mem_Icc ε k _ T ω).1
  have hsum_abs_le : (∑ H, |historyPmf pol ε 0 T H - historyPmf pol ε k T H|) ≤
      4 * Real.sqrt 7 * ε * Real.sqrt (∫ ω, envPull ε k pol T ω ∂converseEnvMeasure ε 0) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hE0_nn]; linarith
  change (∫ ω, envPull ε k pol t ω ∂converseEnvMeasure ε k) ≤ _
  linarith [mul_le_mul_of_nonneg_left hsum_abs_le (Nat.cast_nonneg t)]

/-! ### Cumulative mean-service bound and queue drift telescoping -/

/-- Cumulative expected mean-service upper bound in environment `k ∈ {1, ..., K}`:
`∑_{τ=1}^t 𝔼^k[g_k(V(τ))] ≤ (1 / 2 - ε) t + 2 ε 𝔼^k[N_k(t)]`. -/
theorem converse_sum_meanService_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) {V : ℕ → ConverseSampleSpace → ℝ}
    (t : ℕ) (hV_meas : ∀ τ ∈ Icc 1 t, Measurable (V τ))
    (hV_mem : ∀ τ ∈ Icc 1 t, ∀ ω, V τ ω ∈ Set.Icc (0 : ℝ) 1) :
    (∑ τ ∈ Icc 1 t, ∫ ω, meanService (converseEnvMeasure ε k) converseCapacity (V τ ω)
        ∂converseEnvMeasure ε k) ≤
      (1 / 2 - ε) * (t : ℝ) +
        2 * ε * ∫ ω, intervalPullCount ε k V t ω ∂converseEnvMeasure ε k := by
  have hint_g : ∀ τ ∈ Icc 1 t, Integrable
      (fun ω ↦ meanService (converseEnvMeasure ε k) converseCapacity (V τ ω))
      (converseEnvMeasure ε k) := fun τ hτ ↦ integrable_of_Icc 0 1
    (measurable_meanService_converseEnvMeasure hε0 hε1 hk (hV_meas τ hτ) (hV_mem τ hτ))
    fun ω ↦ meanService_mem_Icc (converseEnvMeasure ε k) converseCapacity (hV_mem τ hτ ω)
  have hint_N := integrable_of_Icc (μ := converseEnvMeasure ε k) 0 t
    (measurable_intervalPullCount ε k t hV_meas) (intervalPullCount_mem_Icc ε k V t)
  rw [← integral_finsetSum (Icc 1 t) hint_g,
    show (1 / 2 - ε) * (t : ℝ) + 2 * ε * ∫ ω, intervalPullCount ε k V t ω ∂converseEnvMeasure ε k =
      ∫ ω, ((1 / 2 - ε) * (t : ℝ) + 2 * ε * intervalPullCount ε k V t ω) ∂converseEnvMeasure ε k by
        rw [integral_add (integrable_const _) (hint_N.const_mul _), integral_const,
          probReal_univ, smul_eq_mul, one_mul, integral_const_mul]]
  refine integral_mono (integrable_finsetSum (Icc 1 t) hint_g)
    ((integrable_const _).add (hint_N.const_mul _)) fun ω ↦ ?_
  rw [show (1 / 2 - ε) * (t : ℝ) = ∑ _τ ∈ Icc 1 t, (1 / 2 - ε) by simp [Nat.card_Icc]; ring,
    intervalPullCount, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun τ hτ ↦ ?_
  by_cases hm : V τ ω ∈ converseInterval ε k <;> simp only [hm, ↓reduceIte]
  · linarith [meanService_converseEnvMeasure_le hε0 hε1 hk (hV_mem τ hτ ω)]
  · linarith [meanService_converseEnvMeasure_le_of_notMem hε0 hε1 hk (hV_mem τ hτ ω) hm]
private lemma integral_channelService_policyRate {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    (pol : DeterministicFeedbackPolicy) {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε))
    {τ : ℕ} (hτ : 1 ≤ τ) :
    (∫ ω, channelService (envRate pol τ ω) (converseCapacity τ ω) ∂converseEnvMeasure ε k) =
      ∫ ω, meanService (converseEnvMeasure ε k) converseCapacity (envRate pol τ ω)
        ∂converseEnvMeasure ε k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hτ; obtain ⟨_, hk2⟩ := mem_Icc.mp hk
  have hlhs : ∀ ω, channelService (envRate pol (n + 1) ω) (converseCapacity (n + 1) ω) =
      if isLe (envRate pol (n + 1) ω) (converseCapacity (n + 1) ω)
        then pol.chooseRate (n + 1) (envHist pol n ω) (ω (n + 1)).1 else 0 := fun ω ↦ by
    classical rw [channelService_def]; unfold isLe
    by_cases hc : envRate pol (n + 1) ω ≤ converseCapacity (n + 1) ω <;>
      simp only [hc, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    rw [envRate, policyRate_succ_isOne, isOne_converseArrival]
  have hrhs : ∀ ω, meanService (converseEnvMeasure ε k) converseCapacity (envRate pol (n + 1) ω) =
      meanService (converseEnvMeasure ε k) converseCapacity
        (pol.chooseRate (n + 1) (envHist pol n ω) (ω (n + 1)).1) := fun ω ↦ by
    rw [envRate, policyRate_succ_isOne, isOne_converseArrival]
  simp_rw [hlhs, hrhs]; rw [integral_slot_converse hε0 hε1 pol hk2 n
      (fun h a b ↦ if b then pol.chooseRate (n + 1) h a else 0),
    integral_slot_converse hε0 hε1 pol hk2 n (fun h a _ ↦ meanService (converseEnvMeasure ε k)
      converseCapacity (pol.chooseRate (n + 1) h a))]
  refine sum_congr rfl fun h _ ↦ sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_bool, Fintype.sum_bool, meanService_def,
    measureReal_le_converseCapacity hε0 hε1 hk2 1]
  simp only [bernoulliPmf, ↓reduceIte, Bool.false_eq_true]; ring
private lemma sum_arrival_sub_service_le_queueBacklog {Ω : Type*} (A V C : ℕ → Ω → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    (∑ τ ∈ Icc 1 (t - 1), (A τ ω - channelService (V τ ω) (C τ ω))) ≤ queueBacklog A V C t ω := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show m + 1 - 1 = m by omega, show Icc 1 m = insert m (Icc 1 (m - 1)) by
        ext τ; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp [mem_Icc]; omega), queueBacklog_succ A V C hm ω]
    linarith [le_posPart (queueBacklog A V C m ω + A m ω - channelService (V m ω) (C m ω))]

/-! ### Converse horizon and lower bound for deterministic and randomized policies -/

private lemma measurable_queueBacklog {Ω : Type*} [MeasurableSpace Ω] {A V C : ℕ → Ω → ℝ} (t : ℕ)
    (hA : ∀ s, 1 ≤ s → Measurable (A s)) (hV : ∀ s, 1 ≤ s → Measurable (V s))
    (hC : ∀ s, 1 ≤ s → Measurable (C s)) : Measurable (queueBacklog A V C t) := by
  rw [queueBacklog_def]; exact measurable_discreteQueueBacklog t (fun s hs _ ↦ hA s hs)
    fun s hs _ ↦ measurable_channelService (hV s hs) (hC s hs)
private lemma sum_Icc_pred {n : ℕ} (hn : 1 ≤ n) :
    ∑ t ∈ Icc 1 n, ((t - 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
        ext s; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp), ih, show m + 1 - 1 = m by omega]; push_cast; ring
private lemma exists_mem_ge_of_avg_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {c : ℝ} {f : ι → ℝ} (h : c ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, f i) : ∃ i ∈ s, c ≤ f i := by
  by_contra hnone; push Not at hnone
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hmul := mul_le_mul_of_nonneg_left h hcard_pos.le
  rw [← mul_assoc, mul_one_div_cancel hcard_pos.ne', one_mul] at hmul
  linarith [show ∑ i ∈ s, f i < (s.card : ℝ) * c by simpa using sum_lt_sum_of_nonempty hs hnone]

/-- Converse time horizon `T = ⌈(1 / (160 √7 ε^(3/2)))^2 + 1⌉`. -/
noncomputable def converseHorizon (ε : ℝ) : ℕ :=
  Nat.ceil ((1 / (160 * Real.sqrt 7 * (ε * Real.sqrt ε))) ^ 2 + 1)
lemma one_le_converseHorizon (ε : ℝ) : 1 ≤ converseHorizon ε := Nat.ceil_pos.mpr (by positivity)
private lemma converse_horizon_num_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144) :
    6 * (10 : ℝ) ^ (-7 : ℝ) / ε ^ 2 ≤ 3 * ε * ((converseHorizon ε : ℝ) - 1) / 10 -
      24 * Real.sqrt 7 * (ε ^ 2 * Real.sqrt ε) *
        ((converseHorizon ε : ℝ) * Real.sqrt (converseHorizon ε : ℝ)) := by
  let T := converseHorizon ε; let A : ℝ := 1 / (160 * Real.sqrt 7 * (ε * Real.sqrt ε))
  have hA_pos : 0 < A := by positivity
  have hA_sq : A ^ 2 = 1 / (179200 * ε ^ 3) := by
    dsimp [A]; rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt hε0.le]; ring
  have hT_ge : A ^ 2 + 1 ≤ (T : ℝ) := Nat.le_ceil (A ^ 2 + 1)
  have hT_lt : (T : ℝ) < A ^ 2 + 2 := by
    change (⌈A ^ 2 + 1⌉₊ : ℝ) < A ^ 2 + 2
    linarith [Nat.ceil_lt_add_one (show 0 ≤ A ^ 2 + 1 by positivity)]
  have hA_sq_ge16 : 16 ≤ A ^ 2 := by
    rw [hA_sq, le_div_iff₀ (by positivity)]; linarith [pow_le_pow_left₀ hε0.le hε1 3]
  have hsqrtT_le : Real.sqrt (T : ℝ) ≤ (17 / 16) * A := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (17 / 16) * A)]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hT32_le : (T : ℝ) * Real.sqrt (T : ℝ) ≤ (153 / 128) * A ^ 3 :=
    (mul_le_mul (by linarith : (T : ℝ) ≤ (9 / 8) * A ^ 2) hsqrtT_le (Real.sqrt_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hcoeff_A : 24 * Real.sqrt 7 * (ε ^ 2 * Real.sqrt ε) * A = (3 / 20) * ε := by
    dsimp [A]; have : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε0).ne'; have : ε ≠ 0 := hε0.ne'; field_simp; ring
  have hneg_term : 24 * Real.sqrt 7 * (ε ^ 2 * Real.sqrt ε) * ((T : ℝ) * Real.sqrt (T : ℝ)) ≤
      (459 / 2560) * ε * A ^ 2 :=
    (mul_le_mul_of_nonneg_left hT32_le (by positivity)).trans_eq (by
      rw [show 24 * Real.sqrt 7 * (ε ^ 2 * Real.sqrt ε) * ((153 / 128) * A ^ 3) =
        (153 / 128) * (24 * Real.sqrt 7 * (ε ^ 2 * Real.sqrt ε) * A) * A ^ 2 by ring, hcoeff_A]
      ring)
  have hnum_lb : 6 * (10 : ℝ) ^ (-7 : ℝ) / ε ^ 2 ≤ (309 / 2560) * ε * A ^ 2 := by
    rw [show (10 : ℝ) ^ (-7 : ℝ) = 1 / 10000000 by
        rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]; norm_num,
      hA_sq, show (309 : ℝ) / 2560 * ε * (1 / (179200 * ε ^ 3)) = (309 / 458752000) / ε ^ 2 by
        have : ε ≠ 0 := hε0.ne'; field_simp; ring]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
  linarith [show (3 / 10) * ε * A ^ 2 ≤ 3 * ε * ((T : ℝ) - 1) / 10 by nlinarith]
private lemma converse_env_avg_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    (pol : DeterministicFeedbackPolicy) :
    6 * (10 : ℝ) ^ (-7 : ℝ) / ε ^ 2 ≤
      (1 / (converseEnvCount ε : ℝ)) * ∑ k ∈ Icc 1 (converseEnvCount ε),
        (1 / (converseHorizon ε : ℝ)) * ∑ t ∈ Icc 1 (converseHorizon ε),
          ∫ ω, queueBacklog converseArrival (envRate pol) converseCapacity t ω
            ∂converseEnvMeasure ε k := by
  let K := converseEnvCount ε; let T := converseHorizon ε
  obtain ⟨hK_inv, hK5⟩ := converseEnvCount_bounds hε0 hε1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hT1 : 1 ≤ T := one_le_converseHorizon ε; have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hQ_int : ∀ (i t : ℕ), 1 ≤ t → Integrable (queueBacklog converseArrival (envRate pol)
      converseCapacity t) (converseEnvMeasure ε i) := fun _ t ht ↦ integrable_of_Icc 0 (t - 1)
    (measurable_queueBacklog t (fun s _ ↦ measurable_converseArrival s)
      (fun s _ ↦ measurable_converseRate pol s) (fun s _ ↦ measurable_converseCapacity s))
    fun ω ↦ ⟨queueBacklog_nonneg _ _ _ t ω, queueBacklog_le_sub_one
      (fun s _ ω' ↦ (converseArrival_mem_Icc s ω').2)
      (fun s _ ω' ↦ (policyRate_mem_Icc pol _ _ s ω').1) ht ω⟩
  have hslot_lb : ∀ t ∈ Icc 1 T, ((t - 1 : ℕ) : ℝ) *
      (ε * (K : ℝ) - 2 * ε - 8 * Real.sqrt 7 * ε ^ 2 * Real.sqrt ((K : ℝ) * (T : ℝ))) ≤
        ∑ k ∈ Icc 1 K, ∫ ω, queueBacklog converseArrival (envRate pol) converseCapacity t ω
          ∂converseEnvMeasure ε k := by
    intro t ht; obtain ⟨ht1, htT⟩ := mem_Icc.mp ht
    have hper_k : ∀ k ∈ Icc 1 K,
        ε * ((t - 1 : ℕ) : ℝ) - 2 * ε * (∫ ω, envPull ε k pol (t - 1) ω ∂converseEnvMeasure ε 0) -
          8 * Real.sqrt 7 * ε ^ 2 * ((t - 1 : ℕ) : ℝ) *
            Real.sqrt (∫ ω, envPull ε k pol T ω ∂converseEnvMeasure ε 0) ≤
          ∫ ω, queueBacklog converseArrival (envRate pol) converseCapacity t ω
            ∂converseEnvMeasure ε k := fun k hk ↦ by
      have hint_A := fun τ ↦ integrable_of_Icc (μ := converseEnvMeasure ε k) 0 1
        (measurable_converseArrival τ) (converseArrival_mem_Icc τ)
      have hint_S := fun τ ↦ integrable_of_Icc (μ := converseEnvMeasure ε k) 0 1
        (measurable_channelService (measurable_converseRate pol τ) (measurable_converseCapacity τ))
        fun ω ↦ channelService_mem_Icc (policyRate_mem_Icc pol _ _ τ ω) _
      have hint_AS : ∀ τ ∈ Icc 1 (t - 1), Integrable
          (fun ω ↦ converseArrival τ ω - channelService (envRate pol τ ω) (converseCapacity τ ω))
          (converseEnvMeasure ε k) := fun τ _ ↦ (hint_A τ).sub (hint_S τ)
      have htel := integral_mono (integrable_finsetSum _ hint_AS) (hQ_int k t ht1)
        (sum_arrival_sub_service_le_queueBacklog converseArrival (envRate pol) converseCapacity ht1)
      have hterm_AS : ∀ τ ∈ Icc 1 (t - 1),
          (∫ ω, (converseArrival τ ω - channelService (envRate pol τ ω) (converseCapacity τ ω))
            ∂converseEnvMeasure ε k) =
          1 / 2 - ∫ ω, meanService (converseEnvMeasure ε k) converseCapacity (envRate pol τ ω)
            ∂converseEnvMeasure ε k := fun τ hτ ↦ by
        rw [integral_sub (hint_A τ) (hint_S τ),
          integral_arrival_eq (isIIDQueueChannel_converseEnvMeasure ε k) (mem_Icc.mp hτ).1,
          arrivalRate_converseEnvMeasure,
          integral_channelService_policyRate hε0 hε1 pol hk (mem_Icc.mp hτ).1]
      rw [integral_finsetSum _ hint_AS, sum_congr rfl hterm_AS, sum_sub_distrib,
        show ∑ _τ ∈ Icc 1 (t - 1), (1 / 2 : ℝ) = ((t - 1 : ℕ) : ℝ) / 2 by
          simp [Nat.card_Icc, div_eq_mul_inv]] at htel
      nlinarith [converse_sum_meanService_le hε0 hε1 hk (t - 1)
          (fun τ _ ↦ measurable_converseRate pol τ) (fun τ _ ω ↦ policyRate_mem_Icc pol _ _ τ ω),
        converse_pullCount_diff_le hε0 hε1 pol (by omega : t - 1 ≤ T) hk]
    have hsum_k := sum_le_sum hper_k
    simp only [sum_sub_distrib, sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega,
      nsmul_eq_mul, ← mul_sum] at hsum_k
    have hint_N0 : ∀ m, ∀ k ∈ Icc 1 K, Integrable (envPull ε k pol m) (converseEnvMeasure ε 0) :=
      fun m k _ ↦ integrable_of_Icc 0 m (measurable_intervalPullCount ε k m fun τ _ ↦
        measurable_converseRate pol τ) (intervalPullCount_mem_Icc ε k _ m)
    have hsum_N_le : ∀ m : ℕ,
        (∑ k ∈ Icc 1 K, ∫ ω, envPull ε k pol m ω ∂converseEnvMeasure ε 0) ≤ (m : ℝ) := fun m ↦ by
      rw [← integral_finsetSum (Icc 1 K) (hint_N0 m)]
      exact (integral_mono (integrable_finsetSum (Icc 1 K) (hint_N0 m)) (integrable_const _)
        (sum_intervalPullCount_le hε0 hε1 (envRate pol) m)).trans_eq (by simp)
    have hcs_sqrt : (∑ k ∈ Icc 1 K, Real.sqrt (∫ ω, envPull ε k pol T ω ∂converseEnvMeasure ε 0)) ≤
        Real.sqrt ((K : ℝ) * (T : ℝ)) := by
      have hsq : (∑ k ∈ Icc 1 K, (1 : ℝ) *
          Real.sqrt (∫ ω, envPull ε k pol T ω ∂converseEnvMeasure ε 0)) ^ 2 ≤ (K : ℝ) * (T : ℝ) :=
        (sum_mul_sq_le_sq_mul_sq (Icc 1 K) _ _).trans <| by
          rw [show ∑ _k ∈ Icc 1 K, (1 : ℝ) ^ 2 = (K : ℝ) by
            simp [Nat.card_Icc, show K + 1 - 1 = K by omega], sum_congr rfl fun k _ ↦ Real.sq_sqrt
              (integral_nonneg fun ω ↦ (intervalPullCount_mem_Icc ε k _ T ω).1)]
          exact mul_le_mul_of_nonneg_left (hsum_N_le T) hK_pos.le
      simp only [one_mul] at hsq
      rw [← Real.sqrt_sq (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt hsq
    linarith [mul_le_mul_of_nonneg_left (hsum_N_le (t - 1)) (by positivity : 0 ≤ 2 * ε),
      mul_le_mul_of_nonneg_left hcs_sqrt
        (by positivity : 0 ≤ 8 * Real.sqrt 7 * ε ^ 2 * ((t - 1 : ℕ) : ℝ))]
  have hsum_t := sum_le_sum hslot_lb; rw [← sum_mul, sum_Icc_pred hT1, sum_comm] at hsum_t
  have hK5_r : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK5
  have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have h6K : 1 ≤ 6 * Real.sqrt ε * Real.sqrt (K : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hε0.le, Real.sq_sqrt hK_pos.le]
    linarith [(div_le_iff₀ (by positivity : 0 < 36 * ε)).mp hK_inv]
  have hsqrtKT : Real.sqrt ((K : ℝ) * (T : ℝ)) ≤
      6 * Real.sqrt ε * (K : ℝ) * Real.sqrt (T : ℝ) := by
    have hK_sq : (K : ℝ) = Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) :=
      (Real.mul_self_sqrt hK_pos.le).symm
    rw [Real.sqrt_mul hK_pos.le]; exact (le_mul_of_one_le_left (by positivity) h6K).trans_eq
      (by linear_combination 6 * Real.sqrt ε * Real.sqrt (T : ℝ) * (-hK_sq))
  have hprod_lb : ((K : ℝ) * (T : ℝ)) * (6 * (10 : ℝ) ^ (-7 : ℝ) / ε ^ 2) ≤
      ∑ k ∈ Icc 1 K, ∑ t ∈ Icc 1 T,
        ∫ ω, queueBacklog converseArrival (envRate pol) converseCapacity t ω
          ∂converseEnvMeasure ε k := by
    linarith [mul_le_mul_of_nonneg_left (show 2 * ε ≤ (2 / 5) * ε * (K : ℝ) by nlinarith)
        (show 0 ≤ (T : ℝ) * ((T : ℝ) - 1) / 2 by positivity),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith : (T : ℝ) - 1 ≤ (T : ℝ))
        (Real.sqrt_nonneg ((K : ℝ) * (T : ℝ)))) (by positivity : 0 ≤ 4 * Real.sqrt 7 * ε ^ 2 * T),
      mul_le_mul_of_nonneg_left hsqrtKT (by positivity : 0 ≤ 4 * Real.sqrt 7 * ε ^ 2 * (T : ℝ) ^ 2),
      mul_le_mul_of_nonneg_left (converse_horizon_num_bound hε0 hε1)
        (mul_nonneg hK_pos.le hT_pos.le)]
  have hmul_inv := mul_le_mul_of_nonneg_left hprod_lb
    (inv_nonneg.mpr (mul_nonneg hK_pos.le hT_pos.le))
  rw [inv_mul_cancel_left₀ (mul_pos hK_pos hT_pos).ne'] at hmul_inv
  refine hmul_inv.trans_eq ?_; dsimp only [K, T] at hK_pos hT_pos ⊢
  have : (converseEnvCount ε : ℝ) ≠ 0 := hK_pos.ne'
  have : (converseHorizon ε : ℝ) ≠ 0 := hT_pos.ne'
  rw [← mul_sum, ← mul_assoc]; field_simp

/-- Converse theorem for deterministic binary-feedback policies: for every `0 < ε ≤ 1 / 144` and
every deterministic policy `pol`, there exist a converse environment `k' ∈ {1, ..., K}` (satisfying
both standing queue-channel and slack-`ε` assumptions) and a horizon `T ≥ 1` such that
`(1 / T) ∑_{t=1}^T 𝔼^{k'}[Q(t)] ≥ 6 × 10^(-7) / ε^2`. -/
theorem exists_converse_env_deterministic_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    (pol : DeterministicFeedbackPolicy) :
    ∃ k' ∈ Icc 1 (converseEnvCount ε), ∃ T : ℕ, 1 ≤ T ∧
      6 * (10 : ℝ) ^ (-7 : ℝ) / ε ^ 2 ≤
        (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T,
          ∫ ω, queueBacklog converseArrival
            (policyRate pol converseArrival converseCapacity) converseCapacity t ω
            ∂converseEnvMeasure ε k' := by
  have hK1 : 1 ≤ converseEnvCount ε := one_le_converseEnvCount hε0 hε1
  have hcard : ((Icc 1 (converseEnvCount ε)).card : ℝ) = (converseEnvCount ε : ℝ) := by
    simp [Nat.card_Icc, show converseEnvCount ε + 1 - 1 = converseEnvCount ε by omega]
  have havg := converse_env_avg_lower_bound hε0 hε1 pol; rw [← hcard] at havg
  obtain ⟨k', hk', hge⟩ := exists_mem_ge_of_avg_le (nonempty_Icc.mpr hK1) havg
  exact ⟨k', hk', converseHorizon ε, one_le_converseHorizon ε, hge⟩

/-! ### Extension to randomized binary-feedback policies via Fubini's theorem -/

/-- Randomized binary-feedback rate-selection policy driven by an external randomness source
`ξ : Ξ` (independent of arrivals and capacities under `ν.prod (converseEnvMeasure ε k)`), with
each slot's rate rule measurable in `ξ`. -/
structure RandomizedFeedbackPolicy (Ξ : Type*) [MeasurableSpace Ξ] where
  /-- Deterministic binary-feedback policy realized for a given draw `ξ : Ξ`. -/
  toDeterministic : Ξ → DeterministicFeedbackPolicy
  /-- Measurability of each slot's rate map with respect to the external randomness `ξ`. -/
  measurable_chooseRate :
    ∀ τ (h : Icc 1 (τ - 1) → Bool × Bool) (a : Bool),
      Measurable (fun ξ ↦ (toDeterministic ξ).chooseRate τ h a)

/-- Arrival process lifted to `Ξ × ConverseSampleSpace`. -/
def randomizedArrival {Ξ : Type*} (t : ℕ) (z : Ξ × ConverseSampleSpace) : ℝ := converseArrival t z.2
/-- Capacity process lifted to `Ξ × ConverseSampleSpace`. -/
def randomizedCapacity {Ξ : Type*} (t : ℕ) (z : Ξ × ConverseSampleSpace) : ℝ :=
  converseCapacity t z.2
/-- Attempted rate process `V_ξ(τ)` induced by a randomized policy `rpol` on
`Ξ × ConverseSampleSpace`. -/
noncomputable def randomizedPolicyRate {Ξ : Type*} [MeasurableSpace Ξ]
    (rpol : RandomizedFeedbackPolicy Ξ) (τ : ℕ) (z : Ξ × ConverseSampleSpace) : ℝ :=
  envRate (rpol.toDeterministic z.1) τ z.2
private lemma measurable_prodSnd {Ξ : Type*} [MeasurableSpace Ξ] :
    Measurable (Prod.snd : Ξ × ConverseSampleSpace → ConverseSampleSpace) := measurable_snd

/-- Every lifted randomized converse environment `(ν.prod (converseEnvMeasure ε i),
randomizedArrival, randomizedCapacity)` satisfies the standing i.i.d. queue-channel assumption. -/
theorem isIIDQueueChannel_randomized {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (ε : ℝ) (i : ℕ) :
    IsIIDQueueChannel (ν.prod (converseEnvMeasure ε i)) randomizedArrival randomizedCapacity := by
  have hch := isIIDQueueChannel_converseEnvMeasure ε i
  have hmp : MeasurePreserving (Prod.snd : Ξ × ConverseSampleSpace → ConverseSampleSpace)
      (ν.prod (converseEnvMeasure ε i)) (converseEnvMeasure ε i) := measurePreserving_snd
  have hid_snd : IdentDistrib (Prod.snd : Ξ × ConverseSampleSpace → ConverseSampleSpace) id
      (ν.prod (converseEnvMeasure ε i)) (converseEnvMeasure ε i) :=
    ⟨measurable_prodSnd.aemeasurable, aemeasurable_id, by rw [hmp.map_eq, Measure.map_id]⟩
  refine
    { measurable_arrival := fun t ht ↦ (hch.measurable_arrival t ht).comp measurable_prodSnd
      measurable_capacity := fun t ht ↦ (hch.measurable_capacity t ht).comp measurable_prodSnd
      arrival_mem_Icc := fun t ht z ↦ hch.arrival_mem_Icc t ht z.2
      capacity_mem_Icc := fun t ht z ↦ hch.capacity_mem_Icc t ht z.2
      indep_arrival_capacity := fun t ht ↦ indepFun_iff_measure_inter_preimage_eq_mul.mpr
        fun s₁ s₂ hs₁ hs₂ ↦ by
          change (ν.prod (converseEnvMeasure ε i))
              (Prod.snd ⁻¹' (converseArrival t ⁻¹' s₁ ∩ converseCapacity t ⁻¹' s₂)) =
            (ν.prod (converseEnvMeasure ε i)) (Prod.snd ⁻¹' (converseArrival t ⁻¹' s₁)) *
              (ν.prod (converseEnvMeasure ε i)) (Prod.snd ⁻¹' (converseCapacity t ⁻¹' s₂))
          rw [hmp.measure_preimage ((hs₁.preimage (hch.measurable_arrival t ht)).inter
              (hs₂.preimage (hch.measurable_capacity t ht))).nullMeasurableSet,
            hmp.measure_preimage (hs₁.preimage (hch.measurable_arrival t ht)).nullMeasurableSet,
            hmp.measure_preimage (hs₂.preimage (hch.measurable_capacity t ht)).nullMeasurableSet]
          exact indepFun_iff_measure_inter_preimage_eq_mul.mp
            (hch.indep_arrival_capacity t ht) s₁ s₂ hs₁ hs₂
      iIndepFun_slots := by
        refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets hsets ↦ ?_
        have hm_slot : ∀ t : {n : ℕ // 1 ≤ n},
            Measurable (fun ω ↦ (converseArrival t.1 ω, converseCapacity t.1 ω)) :=
          fun t ↦ (hch.measurable_arrival t.1 t.2).prodMk (hch.measurable_capacity t.1 t.2)
        have hm_bi : MeasurableSet (⋂ t ∈ S,
            (fun ω ↦ (converseArrival t.1 ω, converseCapacity t.1 ω)) ⁻¹' sets t) :=
          MeasurableSet.biInter S.countable_toSet fun t ht ↦ (hsets t ht).preimage (hm_slot t)
        have hpre : (⋂ t ∈ S, (fun z : Ξ × ConverseSampleSpace ↦
              (randomizedArrival t.1 z, randomizedCapacity t.1 z)) ⁻¹' sets t) =
            Prod.snd ⁻¹' (⋂ t ∈ S, (fun ω ↦ (converseArrival t.1 ω, converseCapacity t.1 ω)) ⁻¹'
              sets t) := by ext z; simp [randomizedArrival, randomizedCapacity]
        rw [hpre, hmp.measure_preimage hm_bi.nullMeasurableSet,
          iIndepFun_iff_measure_inter_preimage_eq_mul.mp hch.iIndepFun_slots S hsets]
        exact prod_congr rfl fun t ht ↦ (hmp.measure_preimage
          ((hsets t ht).preimage (hm_slot t)).nullMeasurableSet).symm
      identDistrib_arrival := fun t ht ↦ (hid_snd.comp (hch.measurable_arrival t ht)).trans
        ((hch.identDistrib_arrival t ht).trans
          (hid_snd.comp (hch.measurable_arrival 1 le_rfl)).symm)
      identDistrib_capacity := fun t ht ↦ (hid_snd.comp (hch.measurable_capacity t ht)).trans
        ((hch.identDistrib_capacity t ht).trans
          (hid_snd.comp (hch.measurable_capacity 1 le_rfl)).symm) }

/-- Every lifted randomized converse environment `k ∈ {1, ..., K}` (for `0 < ε ≤ 1 / 144`)
satisfies the standing capacity-slack assumption with slack `ε`. -/
theorem hasCapacitySlack_randomized {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    {k : ℕ} (hk : k ∈ Icc 1 (converseEnvCount ε)) :
    HasCapacitySlack (ν.prod (converseEnvMeasure ε k)) randomizedArrival randomizedCapacity ε := by
  have hmp : MeasurePreserving (Prod.snd : Ξ × ConverseSampleSpace → ConverseSampleSpace)
      (ν.prod (converseEnvMeasure ε k)) (converseEnvMeasure ε k) := measurePreserving_snd
  have hid : IdentDistrib (randomizedArrival 1) (converseArrival 1)
      (ν.prod (converseEnvMeasure ε k)) (converseEnvMeasure ε k) :=
    (IdentDistrib.mk measurable_prodSnd.aemeasurable aemeasurable_id
      (by rw [hmp.map_eq, Measure.map_id])).comp (measurable_converseArrival 1)
  have hms : ∀ r : ℝ, meanService (ν.prod (converseEnvMeasure ε k)) randomizedCapacity r =
      meanService (converseEnvMeasure ε k) converseCapacity r := fun r ↦ by
    rw [meanService_def, meanService_def, Measure.real, Measure.real,
      show {z : Ξ × ConverseSampleSpace | r ≤ randomizedCapacity 1 z} =
        Prod.snd ⁻¹' {ω | r ≤ converseCapacity 1 ω} from rfl,
      hmp.measure_preimage (measurableSet_le measurable_const
        (measurable_converseCapacity 1)).nullMeasurableSet]
  have harr : arrivalRate (ν.prod (converseEnvMeasure ε k)) randomizedArrival =
      arrivalRate (converseEnvMeasure ε k) converseArrival := by
    rw [arrivalRate_def, arrivalRate_def]; exact hid.integral_eq
  simpa only [hasCapacitySlack_iff, hms, harr] using
    (hasCapacitySlack_iff _ _ _ _).mp (hasCapacitySlack_converseEnvMeasure hε0 hε1 hk)
private lemma measurable_randomizedPolicyRate {Ξ : Type*} [MeasurableSpace Ξ]
    (rpol : RandomizedFeedbackPolicy Ξ) (τ : ℕ) : Measurable (randomizedPolicyRate rpol τ) := by
  have heq : randomizedPolicyRate rpol τ = fun z : Ξ × ConverseSampleSpace ↦
      policyRate (rpol.toDeterministic z.1) randomizedArrival randomizedCapacity τ z := by
    ext z; cases τ with
    | zero => rfl
    | succ k =>
      unfold randomizedPolicyRate envRate
      have hh := policyHistory_congr_slots (rpol.toDeterministic z.1)
        (A₁ := converseArrival) (C₁ := converseCapacity)
        (A₂ := randomizedArrival) (C₂ := randomizedCapacity)
        (n := k) (ω₁ := z.2) (ω₂ := z) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [policyRate_succ_isOne, policyRate_succ_isOne, hh]; rfl
  rw [heq]; exact (measurable_family_history_and_rate (pol := fun z ↦ rpol.toDeterministic z.1)
    (fun s h a ↦ (rpol.measurable_chooseRate s h a).comp
      (f := (Prod.fst : Ξ × ConverseSampleSpace → Ξ)) measurable_fst)
    (fun s _ ↦ (measurable_converseArrival s).comp measurable_prodSnd)
    (fun s _ ↦ (measurable_converseCapacity s).comp measurable_prodSnd) τ).2

/-- Converse theorem for randomized binary-feedback policies: for every `0 < ε ≤ 1 / 144`, every
auxiliary probability space `(Ξ, ν)`, and every randomized policy `rpol`, there exist a converse
environment `k' ∈ {1, ..., K}` and a horizon `T ≥ 1` such that under
`ν.prod (converseEnvMeasure ε k')`, `(1 / T) ∑_{t=1}^T 𝔼[Q(t)] ≥ 6 × 10^(-7) / ε^2`. -/
theorem exists_converse_env_randomized_lower_bound {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 144)
    (rpol : RandomizedFeedbackPolicy Ξ) :
    ∃ k' ∈ Icc 1 (converseEnvCount ε), ∃ T : ℕ, 1 ≤ T ∧
      6 * (10 : ℝ) ^ (-7 : ℝ) / ε ^ 2 ≤
        (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T,
          ∫ z, queueBacklog randomizedArrival (randomizedPolicyRate rpol) randomizedCapacity t z
            ∂(ν.prod (converseEnvMeasure ε k')) := by
  let K := converseEnvCount ε; let T := converseHorizon ε
  have hQ_int_prod : ∀ k t : ℕ, 1 ≤ t →
      Integrable (queueBacklog randomizedArrival (randomizedPolicyRate rpol) randomizedCapacity t)
        (ν.prod (converseEnvMeasure ε k)) := fun _ t ht ↦ integrable_of_Icc 0 (t - 1)
    (measurable_queueBacklog t (fun s _ ↦ (measurable_converseArrival s).comp measurable_prodSnd)
      (fun s _ ↦ measurable_randomizedPolicyRate rpol s)
      (fun s _ ↦ (measurable_converseCapacity s).comp measurable_prodSnd))
    fun z ↦ ⟨queueBacklog_nonneg _ _ _ t z, queueBacklog_le_sub_one
      (fun s _ z' ↦ (converseArrival_mem_Icc s z'.2).2)
      (fun s _ z' ↦ (policyRate_mem_Icc _ _ _ s z'.2).1) ht z⟩
  have hQ_eq : ∀ t : ℕ,
      queueBacklog randomizedArrival (randomizedPolicyRate rpol) randomizedCapacity t =
        fun z : Ξ × ConverseSampleSpace ↦ queueBacklog converseArrival
          (envRate (rpol.toDeterministic z.1)) converseCapacity t z.2 := fun t ↦ by
    ext ⟨ξ, ω⟩; dsimp only; induction t with
    | zero => simp only [queueBacklog_zero]
    | succ n ih => cases n with
      | zero => simp only [Nat.zero_add, queueBacklog_one]
      | succ m => rw [queueBacklog_succ randomizedArrival _ _ (Nat.succ_pos m),
          queueBacklog_succ converseArrival _ _ (Nat.succ_pos m), ih]; rfl
  have hfub : ∀ k ∈ Icc 1 K, ∀ t ∈ Icc 1 T,
      (∫ z, queueBacklog randomizedArrival (randomizedPolicyRate rpol) randomizedCapacity t z
          ∂(ν.prod (converseEnvMeasure ε k))) =
        ∫ ξ, (∫ ω, queueBacklog converseArrival (envRate (rpol.toDeterministic ξ))
          converseCapacity t ω ∂converseEnvMeasure ε k) ∂ν := fun k _ t ht ↦ by
    have hi := hQ_int_prod k t (mem_Icc.mp ht).1; rw [hQ_eq t] at hi ⊢; exact integral_prod _ hi
  have hint_xi : ∀ k ∈ Icc 1 K, ∀ t ∈ Icc 1 T,
      Integrable (fun ξ ↦ ∫ ω, queueBacklog converseArrival (envRate (rpol.toDeterministic ξ))
        converseCapacity t ω ∂converseEnvMeasure ε k) ν := fun k _ t ht ↦ by
    have hi := hQ_int_prod k t (mem_Icc.mp ht).1; rw [hQ_eq t] at hi; exact hi.integral_prod_left
  have hrew : (1 / (K : ℝ)) * ∑ k ∈ Icc 1 K, (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T,
        (∫ z, queueBacklog randomizedArrival (randomizedPolicyRate rpol) randomizedCapacity t z
          ∂(ν.prod (converseEnvMeasure ε k))) =
      ∫ ξ, ((1 / (K : ℝ)) * ∑ k ∈ Icc 1 K, (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T,
        ∫ ω, queueBacklog converseArrival (envRate (rpol.toDeterministic ξ))
          converseCapacity t ω ∂converseEnvMeasure ε k) ∂ν := by
    rw [integral_const_mul, integral_finsetSum (Icc 1 K) fun k hk ↦
      (integrable_finsetSum (Icc 1 T) (hint_xi k hk)).const_mul _]
    congr 1; refine sum_congr rfl fun k hk ↦ ?_
    rw [integral_const_mul, integral_finsetSum (Icc 1 T) (hint_xi k hk)]
    congr 1; exact sum_congr rfl (hfub k hk)
  have havg_rand : 6 * (10 : ℝ) ^ (-7 : ℝ) / ε ^ 2 ≤
      (1 / (K : ℝ)) * ∑ k ∈ Icc 1 K, (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T,
        ∫ z, queueBacklog randomizedArrival (randomizedPolicyRate rpol) randomizedCapacity t z
          ∂(ν.prod (converseEnvMeasure ε k)) := by
    rw [hrew, show 6 * (10 : ℝ) ^ (-7 : ℝ) / ε ^ 2 = ∫ _ξ, (6 * (10 : ℝ) ^ (-7 : ℝ) / ε ^ 2) ∂ν by
      simp]
    exact integral_mono (integrable_const _)
      ((integrable_finsetSum (Icc 1 K) fun k hk ↦
        (integrable_finsetSum (Icc 1 T) (hint_xi k hk)).const_mul _).const_mul _)
      fun ξ ↦ converse_env_avg_lower_bound hε0 hε1 (rpol.toDeterministic ξ)
  have hcard : ((Icc 1 K).card : ℝ) = (K : ℝ) := by
    simp [Nat.card_Icc, show K + 1 - 1 = K by omega]
  rw [← hcard] at havg_rand
  obtain ⟨k', hk', hge⟩ := exists_mem_ge_of_avg_le
    (nonempty_Icc.mpr (one_le_converseEnvCount hε0 hε1)) havg_rand
  exact ⟨k', hk', T, one_le_converseHorizon ε, hge⟩

end Papers.arxiv_2512_12016
