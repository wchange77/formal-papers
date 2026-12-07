module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, "Risk-Controlled Post-Processing of
Decision Policies", arXiv:2605.06479 (v1), https://arxiv.org/abs/2605.06479. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.Order.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Risk-Controlled Post-Processing of Decision Policies

This module defines the population oracle objects, extended threshold space, plug-in switching
policies, and bumped empirical risk calibration algorithm for Sunay Joshi, Tao Wang, Hamed Hassani,
and Edgar Dobriban, *"Risk-Controlled Post-Processing of Decision Policies"* (`arXiv:2605.06479v1`):

- **Population risk, canonical tie-broken fallback policy, and oracle score**
  (`\eqref{eq:zero-one-obj}`):
  - `Papers.«arxiv-2605.06479».condViolationRisk`: conditional violation risk
    $g(a, x) = \mathbb{P}(\ell(a, Y) \ge c \mid X = x)$ via `ProbabilityTheory.condDistrib`.
  - `Papers.«arxiv-2605.06479».baselineRisk`: baseline risk $g_0(x) = g(\pi_0(x), x)$.
  - `Papers.«arxiv-2605.06479».minCondRisk`: minimal conditional risk
    $g_*(x) = \inf_{a \in \mathcal{A}} g(a, x)$.
  - `Papers.«arxiv-2605.06479».oracleFallback`: deterministic oracle fallback policy $\pi_*(x)$
    tie-broken in favor of $\pi_0(x)$ whenever $\pi_0(x)$ minimizes $a \mapsto g(a, x)$.
  - `Papers.«arxiv-2605.06479».oracleScore`: oracle score $\Delta(x) = g_0(x) - g_*(x)$.
  - `Papers.«arxiv-2605.06479».violationRisk`, `Papers.«arxiv-2605.06479».agreementProb`,
    `Papers.«arxiv-2605.06479».IsFeasiblePolicy`,
    `Papers.«arxiv-2605.06479».populationOptimalValue`.
  - `Papers.«arxiv-2605.06479».oracleRiskCumul`, `Papers.«arxiv-2605.06479».oracleThreshold`,
    `Papers.«arxiv-2605.06479».oracleRiskCurve`.
- **Extended thresholds, plug-in switching policy, and calibration algorithm**:
  - `Papers.«arxiv-2605.06479».ExtThreshold`: extended threshold space
    $\overline{\mathcal{T}} = [0, 1] \cup \{\top\}$.
  - `Papers.«arxiv-2605.06479».pluginCondRisk`, `Papers.«arxiv-2605.06479».pluginFallback`,
    `Papers.«arxiv-2605.06479».pluginScore`.
  - `Papers.«arxiv-2605.06479».postProcessPolicy`, `Papers.«arxiv-2605.06479».violationLoss`.
  - `Papers.«arxiv-2605.06479».bumpedEmpRisk`, `Papers.«arxiv-2605.06479».empRisk`,
    `Papers.«arxiv-2605.06479».thresholdGrid`, `Papers.«arxiv-2605.06479».feasibleGrid`,
    `Papers.«arxiv-2605.06479».selectThreshold`, `Papers.«arxiv-2605.06479».emptyFeasible`.

## Main declarations

- `Papers.«arxiv-2605.06479».ExtThreshold`, `Papers.«arxiv-2605.06479».ExtThreshold.ofIcc`,
  `Papers.«arxiv-2605.06479».ExtThreshold.ofReal`, `Papers.«arxiv-2605.06479».ExtThreshold.zero`.
- `Papers.«arxiv-2605.06479».condViolationRisk`, `Papers.«arxiv-2605.06479».baselineRisk`,
  `Papers.«arxiv-2605.06479».minCondRisk`, `Papers.«arxiv-2605.06479».oracleFallback`,
  `Papers.«arxiv-2605.06479».oracleScore`, `Papers.«arxiv-2605.06479».populationOptimalValue`.
- `Papers.«arxiv-2605.06479».pluginCondRisk`, `Papers.«arxiv-2605.06479».pluginFallback`,
  `Papers.«arxiv-2605.06479».pluginScore`, `Papers.«arxiv-2605.06479».postProcessPolicy`,
  `Papers.«arxiv-2605.06479».violationLoss`.
- `Papers.«arxiv-2605.06479».bumpedEmpRisk`, `Papers.«arxiv-2605.06479».empRisk`,
  `Papers.«arxiv-2605.06479».thresholdGrid`, `Papers.«arxiv-2605.06479».feasibleGrid`,
  `Papers.«arxiv-2605.06479».selectThreshold`, `Papers.«arxiv-2605.06479».emptyFeasible`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06479v1`):

- Section 3 (`\ref{sec:population-oracle}`): `condViolationRisk`, `baselineRisk`,
  `minCondRisk`, `oracleFallback`, `oracleScore`, `violationRisk`, `agreementProb`,
  `IsFeasiblePolicy`, `populationOptimalValue`.
- Section 4 (`\ref{sec:finite-sample}`, `\ref{alg:crc-nonmono-conservative}`):
  `pluginCondRisk`, `pluginFallback`, `pluginScore`, `ExtThreshold`, `postProcessPolicy`,
  `violationLoss`, `bumpedEmpRisk`, `empRisk`, `thresholdGrid`, `feasibleGrid`,
  `selectThreshold`, `emptyFeasible`, `IsExactSafe`.
- Appendix C.8 (`\ref{app:tau-pop}`): `oracleRiskCumul`, `oracleThreshold`, `oracleRiskCurve`.
-/

@[expose] public section

namespace Papers.arxiv_2605_06479

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open scoped ENNReal NNReal Topology

section TieBrokenMinimizer

private theorem measurableSet_eq_real {𝒳 : Type*} [MeasurableSpace 𝒳]
    {f g : 𝒳 → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x = g x} := by
  have hpre : {x | f x = g x} = (fun x ↦ f x - g x) ⁻¹' {0} := by
    ext x
    simp [sub_eq_zero]
  rw [hpre]
  exact (Measurable.sub hf hg) (measurableSet_singleton 0)

/-- Finite minimum of a real-valued function on a nonempty finite action space. -/
def finMin {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] (h : 𝒜 → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty h

theorem finMin_def {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] (h : 𝒜 → ℝ) :
    finMin h = Finset.univ.inf' Finset.univ_nonempty h :=
  rfl

theorem finMin_le {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] (h : 𝒜 → ℝ) (a : 𝒜) :
    finMin h ≤ h a :=
  Finset.inf'_le h (Finset.mem_univ a)

theorem exists_eq_finMin {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] (h : 𝒜 → ℝ) :
    ∃ a : 𝒜, h a = finMin h := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h
  exact ⟨a, ha.symm⟩

private theorem exists_fin_eq_finMin {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] (h : 𝒜 → ℝ) :
    ∃ i : Fin (Fintype.card 𝒜), h ((Fintype.equivFin 𝒜).symm i) = finMin h := by
  obtain ⟨a, ha⟩ := exists_eq_finMin h
  refine ⟨Fintype.equivFin 𝒜 a, ?_⟩
  simpa using ha

/-- First index in `{0, ..., k - 1}` satisfying `P`, defaulting to `k` if none exists. -/
def findFirstNat (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let prev := findFirstNat P k
    if prev < k then prev else if P k then k else k + 1

private theorem findFirstNat_eq_of_forall_not (P : ℕ → Prop) [DecidablePred P] :
    ∀ k : ℕ, (∀ i < k, ¬ P i) → findFirstNat P k = k
  | 0, _ => rfl
  | k + 1, hk => by
    have hprev : findFirstNat P k = k :=
      findFirstNat_eq_of_forall_not P k (fun i hi ↦ hk i (hi.trans (Nat.lt_succ_self k)))
    change (if findFirstNat P k < k then findFirstNat P k else if P k then k else k + 1) = k + 1
    rw [hprev]
    have hnlt : ¬ k < k := Nat.lt_irrefl k
    have hnPk : ¬ P k := hk k (Nat.lt_succ_self k)
    simp only [hnlt, hnPk, ↓reduceIte]

private theorem findFirstNat_spec (P : ℕ → Prop) [DecidablePred P] :
    ∀ k : ℕ, (∃ i < k, P i) → findFirstNat P k < k ∧ P (findFirstNat P k)
  | 0, ⟨i, hi, _⟩ => (Nat.not_lt_zero i hi).elim
  | k + 1, ⟨i, hi, hPi⟩ => by
    change (if findFirstNat P k < k then findFirstNat P k else if P k then k else k + 1) < k + 1 ∧
      P (if findFirstNat P k < k then findFirstNat P k else if P k then k else k + 1)
    by_cases hex : ∃ j < k, P j
    · obtain ⟨hlt, hPprev⟩ := findFirstNat_spec P k hex
      simp only [hlt, ↓reduceIte]
      exact ⟨hlt.trans (Nat.lt_succ_self k), hPprev⟩
    · have hprev : findFirstNat P k = k :=
        findFirstNat_eq_of_forall_not P k (fun j hj hPj ↦ hex ⟨j, hj, hPj⟩)
      have hik : i = k := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik' | rfl
        · exact (hex ⟨i, hik', hPi⟩).elim
        · rfl
      have hPk : P k := hik ▸ hPi
      have hnlt : ¬ k < k := Nat.lt_irrefl k
      rw [hprev]
      simp only [hnlt, hPk, ↓reduceIte, Nat.lt_succ_self, and_self]

private theorem findFirstNat_congr (P Q : ℕ → Prop) [dP : DecidablePred P] [dQ : DecidablePred Q]
    (hPQ : ∀ i, P i ↔ Q i) :
    ∀ k : ℕ, @findFirstNat P dP k = @findFirstNat Q dQ k
  | 0 => rfl
  | k + 1 => by
    have ih := findFirstNat_congr P Q hPQ k
    change (if @findFirstNat P dP k < k then @findFirstNat P dP k else if P k then k else k + 1) =
      (if @findFirstNat Q dQ k < k then @findFirstNat Q dQ k else if Q k then k else k + 1)
    rw [ih]
    congr 1
    by_cases hPk : P k
    · have hQk : Q k := (hPQ k).mp hPk
      simp only [hPk, hQk, ↓reduceIte]
    · have hnQk : ¬ Q k := fun h ↦ hPk ((hPQ k).mpr h)
      simp only [hPk, hnQk, ↓reduceIte]

private theorem measurable_findFirstNat {𝒳 : Type*} [MeasurableSpace 𝒳]
    {f : ℕ → 𝒳 → ℝ} (hf : ∀ i, Measurable (f i)) {g : 𝒳 → ℝ} (hg : Measurable g) :
    ∀ k : ℕ, Measurable (fun x ↦ @findFirstNat (fun i ↦ f i x = g x)
      (Classical.decPred _) k)
  | 0 => measurable_const
  | k + 1 => by
    have ih := measurable_findFirstNat hf hg k
    change Measurable (fun x ↦
      if @findFirstNat (fun i ↦ f i x = g x) (Classical.decPred _) k < k then
        @findFirstNat (fun i ↦ f i x = g x) (Classical.decPred _) k
      else if f k x = g x then k else k + 1)
    have hlt_meas : MeasurableSet
        {x | @findFirstNat (fun i ↦ f i x = g x) (Classical.decPred _) k < k} :=
      ih measurableSet_Iio
    have heq_meas : MeasurableSet {x | f k x = g x} := measurableSet_eq_real (hf k) hg
    exact Measurable.ite hlt_meas ih (Measurable.ite heq_meas measurable_const measurable_const)

/-- Canonical deterministic minimizer of `h : 𝒜 → ℝ` on a finite nonempty type `𝒜`,
tie-broken in favor of `a₀` whenever `h a₀ = finMin h`. -/
def tieBrokenMinimizer {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] (h : 𝒜 → ℝ) (a₀ : 𝒜) : 𝒜 :=
  if h a₀ = finMin h then a₀
  else
    let e := Fintype.equivFin 𝒜
    let P : ℕ → Prop := fun i ↦ ∃ hi : i < Fintype.card 𝒜, h (e.symm ⟨i, hi⟩) = finMin h
    let idx := @findFirstNat P (Classical.decPred P) (Fintype.card 𝒜)
    e.symm ⟨min idx (Fintype.card 𝒜 - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt Fintype.card_ne_zero)⟩

theorem tieBrokenMinimizer_spec {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] (h : 𝒜 → ℝ) (a₀ : 𝒜) :
    h (tieBrokenMinimizer h a₀) = finMin h := by
  classical
  dsimp only [tieBrokenMinimizer]
  split_ifs with h0
  · exact h0
  · obtain ⟨i, hi⟩ := exists_fin_eq_finMin h
    let P : ℕ → Prop := fun j ↦
      ∃ hj : j < Fintype.card 𝒜, h ((Fintype.equivFin 𝒜).symm ⟨j, hj⟩) = finMin h
    have hPi : P i.1 := ⟨i.2, hi⟩
    obtain ⟨hlt, hp⟩ := @findFirstNat_spec P (Classical.decPred P) (Fintype.card 𝒜)
      ⟨i.1, i.2, hPi⟩
    have hmin : min (@findFirstNat P (Classical.decPred P) (Fintype.card 𝒜))
        (Fintype.card 𝒜 - 1) = @findFirstNat P (Classical.decPred P) (Fintype.card 𝒜) :=
      Nat.min_eq_left (Nat.le_sub_one_of_lt hlt)
    have hfin : (⟨min (@findFirstNat P (Classical.decPred P) (Fintype.card 𝒜))
        (Fintype.card 𝒜 - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt Fintype.card_ne_zero)⟩ :
        Fin (Fintype.card 𝒜)) =
        ⟨@findFirstNat P (Classical.decPred P) (Fintype.card 𝒜), hlt⟩ :=
      Fin.ext hmin
    rw [hfin]
    exact hp.2

theorem tieBrokenMinimizer_le {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] (h : 𝒜 → ℝ) (a₀ a : 𝒜) :
    h (tieBrokenMinimizer h a₀) ≤ h a := by
  rw [tieBrokenMinimizer_spec h a₀]
  exact finMin_le h a

@[simp]
theorem tieBrokenMinimizer_eq_baseline_iff {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    (h : 𝒜 → ℝ) (a₀ : 𝒜) :
    tieBrokenMinimizer h a₀ = a₀ ↔ h a₀ = finMin h := by
  constructor
  · intro heq
    have hs := tieBrokenMinimizer_spec h a₀
    rwa [heq] at hs
  · intro hmin
    simp only [tieBrokenMinimizer, hmin, ↓reduceIte]

theorem tieBrokenMinimizer_sub_finMin_eq_zero_iff {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    (h : 𝒜 → ℝ) (a₀ : 𝒜) :
    tieBrokenMinimizer h a₀ = a₀ ↔ h a₀ - finMin h = 0 := by
  rw [tieBrokenMinimizer_eq_baseline_iff, sub_eq_zero]

private theorem measurable_finset_inf' {𝒜 𝒳 : Type*} [MeasurableSpace 𝒳]
    (s : Finset 𝒜) (hs : s.Nonempty) {h : 𝒜 → 𝒳 → ℝ} (hh : ∀ a, Measurable (h a)) :
    Measurable (fun x ↦ s.inf' hs (fun a ↦ h a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl (Finset.nonempty_iff_ne_empty.mp hs)
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x ↦ (insert a t).inf' hs (fun b ↦ h b x)) =
          fun x ↦ min (h a x) (t.inf' ht (fun b ↦ h b x)) := by
        ext x
        exact Finset.inf'_insert ht (fun b ↦ h b x)
      rw [heq]
      exact Measurable.min (hh a) (ih ht)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hh a

theorem measurable_finMin {𝒜 𝒳 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒳]
    {h : 𝒜 → 𝒳 → ℝ} (hh : ∀ a, Measurable (h a)) :
    Measurable (fun x ↦ finMin (fun a ↦ h a x)) :=
  measurable_finset_inf' Finset.univ Finset.univ_nonempty hh

theorem measurable_tieBrokenMinimizer {𝒜 𝒳 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {h : 𝒜 → 𝒳 → ℝ} (hh : ∀ a, Measurable (h a))
    {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) :
    Measurable (fun x ↦ tieBrokenMinimizer (fun a ↦ h a x) (π₀ x)) := by
  classical
  have hm : Measurable (fun x ↦ finMin (fun a ↦ h a x)) := measurable_finMin hh
  have hbase : Measurable (fun x ↦ h (π₀ x) x) := by
    have h_eq : (fun x ↦ h (π₀ x) x) =
        fun x ↦ ∑ a : 𝒜, if π₀ x = a then h a x else 0 := by
      ext x
      simp
    rw [h_eq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      Measurable.ite (hπ₀ (measurableSet_singleton a)) (hh a) measurable_const
  let e := Fintype.equivFin 𝒜
  let f : ℕ → 𝒳 → ℝ := fun i x ↦
    if hi : i < Fintype.card 𝒜 then h (e.symm ⟨i, hi⟩) x else finMin (fun a ↦ h a x) + 1
  have hf : ∀ i, Measurable (f i) := fun i ↦ by
    by_cases hi : i < Fintype.card 𝒜
    · have heq : f i = h (e.symm ⟨i, hi⟩) := by
        ext x
        simp only [f, hi, ↓reduceDIte]
      rw [heq]
      exact hh _
    · have heq : f i = fun x ↦ finMin (fun a ↦ h a x) + 1 := by
        ext x
        simp only [f, hi, ↓reduceDIte]
      rw [heq]
      exact Measurable.add_const hm 1
  have hidx_meas := measurable_findFirstNat hf hm (Fintype.card 𝒜)
  have hP_eq : ∀ x i, (∃ hi : i < Fintype.card 𝒜, h (e.symm ⟨i, hi⟩) x =
      finMin (fun a ↦ h a x)) ↔ f i x = finMin (fun a ↦ h a x) := by
    intro x i
    by_cases hi : i < Fintype.card 𝒜
    · have hfx : f i x = h (e.symm ⟨i, hi⟩) x := by
        simp only [f, hi, ↓reduceDIte]
      rw [hfx]
      exact ⟨fun ⟨_, h'⟩ ↦ h', fun h' ↦ ⟨hi, h'⟩⟩
    · have hfx : f i x = finMin (fun a ↦ h a x) + 1 := by
        simp only [f, hi, ↓reduceDIte]
      rw [hfx]
      simp only [hi, IsEmpty.exists_iff, false_iff]
      linarith
  have h_eq : (fun x ↦ tieBrokenMinimizer (fun a ↦ h a x) (π₀ x)) =
      fun x ↦ if h (π₀ x) x = finMin (fun a ↦ h a x) then π₀ x else
        let idx := @findFirstNat (fun i ↦ f i x = finMin (fun a ↦ h a x))
          (Classical.decPred _) (Fintype.card 𝒜)
        e.symm ⟨min idx (Fintype.card 𝒜 - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt Fintype.card_ne_zero)⟩ := by
    ext x
    simp only [tieBrokenMinimizer, e]
    congr 1
    have hidx : @findFirstNat
        (fun i ↦ ∃ hi : i < Fintype.card 𝒜, h (e.symm ⟨i, hi⟩) x = finMin (fun a ↦ h a x))
        (Classical.decPred _) (Fintype.card 𝒜) =
        @findFirstNat (fun i ↦ f i x = finMin (fun a ↦ h a x))
          (Classical.decPred _) (Fintype.card 𝒜) :=
      findFirstNat_congr
        (fun i ↦ ∃ hi : i < Fintype.card 𝒜, h (e.symm ⟨i, hi⟩) x = finMin (fun a ↦ h a x))
        (fun i ↦ f i x = finMin (fun a ↦ h a x))
        (dP := Classical.decPred _) (dQ := Classical.decPred _)
        (hP_eq x) (Fintype.card 𝒜)
    exact congrArg e.symm (Fin.ext (congrArg (fun k ↦ min k (Fintype.card 𝒜 - 1)) hidx))
  rw [h_eq]
  refine Measurable.ite (measurableSet_eq_real hbase hm) hπ₀ ?_
  have hfun : Measurable (fun n : ℕ ↦ e.symm ⟨min n (Fintype.card 𝒜 - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt Fintype.card_ne_zero)⟩) :=
    Measurable.of_discrete
  exact Measurable.comp (g := fun n : ℕ ↦ e.symm ⟨min n (Fintype.card 𝒜 - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt Fintype.card_ne_zero)⟩)
    hfun hidx_meas

end TieBrokenMinimizer

section ExtendedThreshold

/-- Extended threshold space $\overline{\mathcal{T}} = [0, 1] \cup \{\top\}$ with top element
ordered above every threshold in $[0, 1]$. -/
abbrev ExtThreshold := WithTop (Set.Icc (0 : ℝ) 1)

namespace ExtThreshold

/-- Embed a point in $[0, 1]$ into $\overline{\mathcal{T}} = [0, 1] \cup \{\top\}$. -/
def ofIcc (t : Set.Icc (0 : ℝ) 1) : ExtThreshold :=
  (t : WithTop (Set.Icc (0 : ℝ) 1))

theorem ofIcc_def (t : Set.Icc (0 : ℝ) 1) :
    ofIcc t = (t : WithTop (Set.Icc (0 : ℝ) 1)) :=
  rfl

/-- Canonical coercion from a real number (clamped to $[0, 1]$) into $\overline{\mathcal{T}}$. -/
def ofReal (r : ℝ) : ExtThreshold :=
  ofIcc (Set.projIcc 0 1 zero_le_one r)

theorem ofReal_def (r : ℝ) :
    ofReal r = ofIcc (Set.projIcc 0 1 zero_le_one r) :=
  rfl

/-- The minimum threshold $0 \in \overline{\mathcal{T}}$. -/
def zero : ExtThreshold :=
  ofReal 0

theorem zero_def : zero = ofReal 0 :=
  rfl

@[simp]
theorem ofReal_lt_top (r : ℝ) : ofReal r < (⊤ : ExtThreshold) :=
  WithTop.coe_lt_top _

@[simp]
theorem ofIcc_lt_top (t : Set.Icc (0 : ℝ) 1) : ofIcc t < (⊤ : ExtThreshold) :=
  WithTop.coe_lt_top _

@[simp]
theorem zero_le (τ : ExtThreshold) : zero ≤ τ := by
  by_cases h : τ = ⊤
  · subst h
    exact le_top
  · obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.mp h
    simp only [zero, ofReal, ofIcc, WithTop.coe_le_coe, ← Subtype.coe_le_coe,
      Set.coe_projIcc]
    have h0 : max (0 : ℝ) (min 1 0) = 0 := by norm_num
    rw [h0]
    exact t.2.1

@[simp]
theorem not_ofReal_lt_zero (r : ℝ) : ¬ ofReal r < zero :=
  not_lt.mpr (zero_le (ofReal r))

@[simp]
theorem ofReal_lt_ofIcc_iff {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : Set.Icc (0 : ℝ) 1) :
    ofReal r < ofIcc t ↔ r < t.1 := by
  simp only [ofReal, ofIcc, WithTop.coe_lt_coe, ← Subtype.coe_lt_coe, Set.coe_projIcc,
    min_eq_right hr1, max_eq_right hr0]

@[simp]
theorem ofReal_lt_ofReal_iff {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ofReal r < ofReal s ↔ r < s := by
  rw [ofReal_def s, ofReal_lt_ofIcc_iff hr0 hr1]
  simp only [Set.coe_projIcc, min_eq_right hs1, max_eq_right hs0]

@[simp]
theorem ofReal_eq_ofReal_iff {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ofReal r = ofReal s ↔ r = s := by
  simp only [ofReal, ofIcc, WithTop.coe_eq_coe, ← Subtype.coe_inj, Set.coe_projIcc,
    min_eq_right hr1, max_eq_right hr0, min_eq_right hs1, max_eq_right hs0]

@[simp]
theorem ofReal_eq_zero_iff {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ofReal r = zero ↔ r = 0 :=
  ofReal_eq_ofReal_iff hr0 hr1 le_rfl zero_le_one

@[simp]
theorem ofReal_ne_top (r : ℝ) : ofReal r ≠ (⊤ : ExtThreshold) :=
  WithTop.coe_ne_top

theorem zero_ne_top : (zero : ExtThreshold) ≠ ⊤ :=
  ofReal_ne_top 0

theorem measurable_ofReal : Measurable ofReal := by
  have hsub : Measurable (fun r : ℝ ↦ Set.projIcc (0 : ℝ) 1 zero_le_one r) :=
    Measurable.subtype_mk
      (Measurable.max measurable_const (Measurable.min measurable_const measurable_id))
  exact (WithTop.continuous_coe (ι := Set.Icc (0 : ℝ) 1)).measurable.comp hsub

end ExtThreshold

end ExtendedThreshold

section PopulationDefinitions

/-- Conditional violation risk $g(a, x) := \mathbb{P}(\ell(a, Y) \ge c \mid X = x)$
defined via `ProbabilityTheory.condDistrib`. -/
def condViolationRisk {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (a : 𝒜) (x : 𝒳) : ℝ :=
  (condDistrib Y X P x).real {y | c ≤ ℓ a y}

theorem condViolationRisk_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (a : 𝒜) (x : 𝒳) :
    condViolationRisk P X Y ℓ c a x = (condDistrib Y X P x).real {y | c ≤ ℓ a y} :=
  rfl

/-- Conditional violation risk of the baseline policy $g_0(x) := g(\pi_0(x), x)$. -/
def baselineRisk {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) : ℝ :=
  condViolationRisk P X Y ℓ c (π₀ x) x

theorem baselineRisk_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    baselineRisk P X Y ℓ c π₀ x = condViolationRisk P X Y ℓ c (π₀ x) x :=
  rfl

/-- Minimal conditional violation risk $g_*(x) := \inf_{a \in \mathcal{A}} g(a, x)$. -/
def minCondRisk {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) : ℝ :=
  finMin (fun a ↦ condViolationRisk P X Y ℓ c a x)

theorem minCondRisk_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) :
    minCondRisk P X Y ℓ c x = finMin (fun a ↦ condViolationRisk P X Y ℓ c a x) :=
  rfl

/-- Oracle fallback policy $\pi_*(x) \in \arg\min_{a \in \mathcal{A}} g(a, x)$ tie-broken
in favor of $\pi_0(x)$ whenever $\pi_0(x)$ achieves the minimum conditional risk. -/
def oracleFallback {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) : 𝒜 :=
  tieBrokenMinimizer (fun a ↦ condViolationRisk P X Y ℓ c a x) (π₀ x)

theorem oracleFallback_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    oracleFallback P X Y ℓ c π₀ x =
      tieBrokenMinimizer (fun a ↦ condViolationRisk P X Y ℓ c a x) (π₀ x) :=
  rfl

/-- Oracle switching score $\Delta(x) := g_0(x) - g_*(x)$. -/
def oracleScore {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) : ℝ :=
  baselineRisk P X Y ℓ c π₀ x - minCondRisk P X Y ℓ c x

theorem oracleScore_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    oracleScore P X Y ℓ c π₀ x = baselineRisk P X Y ℓ c π₀ x - minCondRisk P X Y ℓ c x :=
  rfl

/-- Population violation risk $\mathbb{P}(\ell(\pi(X), Y) \ge c)$ of a policy $\pi$. -/
def violationRisk {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π : 𝒳 → 𝒜) : ℝ :=
  P.real {ω | c ≤ ℓ (π (X ω)) (Y ω)}

theorem violationRisk_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π : 𝒳 → 𝒜) :
    violationRisk P X Y ℓ c π = P.real {ω | c ≤ ℓ (π (X ω)) (Y ω)} :=
  rfl

/-- Population baseline agreement probability $\mathbb{P}(\pi(X) = \pi_0(X))$ of $\pi$. -/
def agreementProb {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (π₀ π : 𝒳 → 𝒜) : ℝ :=
  P.real {ω | π (X ω) = π₀ (X ω)}

theorem agreementProb_def {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (π₀ π : 𝒳 → 𝒜) :
    agreementProb P X π₀ π = P.real {ω | π (X ω) = π₀ (X ω)} :=
  rfl

/-- Population feasibility predicate: $\pi$ is measurable and satisfies
$\mathbb{P}(\ell(\pi(X), Y) \ge c) \le \varepsilon$. -/
def IsFeasiblePolicy {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ) (π : 𝒳 → 𝒜) : Prop :=
  Measurable π ∧ violationRisk P X Y ℓ c π ≤ ε

theorem isFeasiblePolicy_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ) (π : 𝒳 → 𝒜) :
    IsFeasiblePolicy P X Y ℓ c ε π ↔ Measurable π ∧ violationRisk P X Y ℓ c π ≤ ε :=
  Iff.rfl

/-- Optimal population agreement objective value $J^*$ over measurable feasible policies
(`IsFeasiblePolicy P X Y ℓ c ε`). -/
def populationOptimalValue {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ) (π₀ : 𝒳 → 𝒜) : ℝ :=
  sSup (agreementProb P X π₀ '' {π | IsFeasiblePolicy P X Y ℓ c ε π})

theorem populationOptimalValue_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c ε : ℝ) (π₀ : 𝒳 → 𝒜) :
    populationOptimalValue P X Y ℓ c ε π₀ =
      sSup (agreementProb P X π₀ '' {π | IsFeasiblePolicy P X Y ℓ c ε π}) :=
  rfl

/-- Cumulative oracle excess risk functional
$F(t) := \mathbb{E}[\Delta(X)\mathbf{1}\{\Delta(X) < t\}] + t\mathbb{P}(\Delta(X) = t)$. -/
def oracleRiskCumul {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Δ : 𝒳 → ℝ) (t : ℝ) : ℝ :=
  (∫ ω, (if Δ (X ω) < t then Δ (X ω) else 0) ∂P) + t * P.real {ω | Δ (X ω) = t}

theorem oracleRiskCumul_def {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Δ : 𝒳 → ℝ) (t : ℝ) :
    oracleRiskCumul P X Δ t =
      (∫ ω, (if Δ (X ω) < t then Δ (X ω) else 0) ∂P) + t * P.real {ω | Δ (X ω) = t} :=
  rfl

/-- Population threshold $\tau := \inf\{t \in [0, 1] : F(t) \ge B\}$. -/
def oracleThreshold {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Δ : 𝒳 → ℝ) (B : ℝ) : ℝ :=
  sInf {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ B ≤ oracleRiskCumul P X Δ t}

theorem oracleThreshold_def {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Δ : 𝒳 → ℝ) (B : ℝ) :
    oracleThreshold P X Δ B =
      sInf {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ B ≤ oracleRiskCumul P X Δ t} :=
  rfl

/-- Oracle safe-action risk curve
$R^*(\tau) := \mathbb{P}(\ell(\pi_0(X), Y) \ge c,\ \Delta(X) < \tau)$. -/
def oracleRiskCurve {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (Δ : 𝒳 → ℝ) (τ : ℝ) : ℝ :=
  P.real {ω | c ≤ ℓ (π₀ (X ω)) (Y ω) ∧ Δ (X ω) < τ}

theorem oracleRiskCurve_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (Δ : 𝒳 → ℝ) (τ : ℝ) :
    oracleRiskCurve P X Y ℓ c π₀ Δ τ =
      P.real {ω | c ≤ ℓ (π₀ (X ω)) (Y ω) ∧ Δ (X ω) < τ} :=
  rfl

/-- Positive part $(t)_+ := \max\{0, t\}$. -/
def posPart (t : ℝ) : ℝ :=
  max 0 t

theorem posPart_def (t : ℝ) : posPart t = max 0 t :=
  rfl

@[simp]
theorem posPart_nonneg (t : ℝ) : 0 ≤ posPart t :=
  le_max_left 0 t

@[simp]
theorem posPart_eq_zero_iff {t : ℝ} : posPart t = 0 ↔ t ≤ 0 :=
  max_eq_left_iff

theorem le_posPart (t : ℝ) : t ≤ posPart t :=
  le_max_right 0 t

end PopulationDefinitions

section PopulationProperties

theorem measurable_condViolationRisk {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ) (a : 𝒜) :
    Measurable (condViolationRisk P X Y ℓ c a) := by
  have hs : MeasurableSet {y : 𝒴 | c ≤ ℓ a y} := measurableSet_le measurable_const (hℓ a)
  change Measurable (fun x ↦ ((condDistrib Y X P x) {y | c ≤ ℓ a y}).toReal)
  exact Measurable.ennreal_toReal ((ProbabilityTheory.condDistrib Y X P).measurable_coe hs)

theorem condViolationRisk_nonneg {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (a : 𝒜) (x : 𝒳) :
    0 ≤ condViolationRisk P X Y ℓ c a x := by
  rw [condViolationRisk_def]
  exact measureReal_nonneg

theorem condViolationRisk_le_one {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (a : 𝒜) (x : 𝒳) :
    condViolationRisk P X Y ℓ c a x ≤ 1 := by
  rw [condViolationRisk_def]
  exact measureReal_le_one (μ := condDistrib Y X P x)

theorem measurable_baselineRisk {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    (π₀ : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) :
    Measurable (baselineRisk P X Y ℓ c π₀) := by
  classical
  have hfin : Fintype 𝒜 := Fintype.ofFinite 𝒜
  have heq : baselineRisk P X Y ℓ c π₀ =
      fun x ↦ ∑ a : 𝒜, if π₀ x = a then condViolationRisk P X Y ℓ c a x else 0 := by
    ext x
    simp [baselineRisk]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    Measurable.ite (hπ₀ (measurableSet_singleton a))
      (measurable_condViolationRisk P X Y ℓ hℓ c a) measurable_const

theorem baselineRisk_nonneg {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    0 ≤ baselineRisk P X Y ℓ c π₀ x :=
  condViolationRisk_nonneg P X Y ℓ c (π₀ x) x

theorem baselineRisk_le_one {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    baselineRisk P X Y ℓ c π₀ x ≤ 1 :=
  condViolationRisk_le_one P X Y ℓ c (π₀ x) x

theorem measurable_minCondRisk {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ) :
    Measurable (minCondRisk P X Y ℓ c) :=
  measurable_finMin (fun a ↦ measurable_condViolationRisk P X Y ℓ hℓ c a)

theorem minCondRisk_le {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (a : 𝒜) (x : 𝒳) :
    minCondRisk P X Y ℓ c x ≤ condViolationRisk P X Y ℓ c a x :=
  finMin_le _ a

theorem minCondRisk_nonneg {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) :
    0 ≤ minCondRisk P X Y ℓ c x := by
  obtain ⟨a, ha⟩ := exists_eq_finMin (fun b ↦ condViolationRisk P X Y ℓ c b x)
  rw [minCondRisk_def, ← ha]
  exact condViolationRisk_nonneg P X Y ℓ c a x

theorem minCondRisk_le_baselineRisk {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    minCondRisk P X Y ℓ c x ≤ baselineRisk P X Y ℓ c π₀ x :=
  minCondRisk_le P X Y ℓ c (π₀ x) x

theorem measurable_oracleFallback {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    (π₀ : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) :
    Measurable (oracleFallback P X Y ℓ c π₀) :=
  measurable_tieBrokenMinimizer (fun a ↦ measurable_condViolationRisk P X Y ℓ hℓ c a) hπ₀

@[simp, grind =]
theorem condViolationRisk_oracleFallback {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    condViolationRisk P X Y ℓ c (oracleFallback P X Y ℓ c π₀ x) x =
      minCondRisk P X Y ℓ c x :=
  tieBrokenMinimizer_spec (fun a ↦ condViolationRisk P X Y ℓ c a x) (π₀ x)

theorem condViolationRisk_oracleFallback_le {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (a : 𝒜) (x : 𝒳) :
    condViolationRisk P X Y ℓ c (oracleFallback P X Y ℓ c π₀ x) x ≤
      condViolationRisk P X Y ℓ c a x := by
  rw [condViolationRisk_oracleFallback]
  exact minCondRisk_le P X Y ℓ c a x

theorem measurable_oracleScore {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    (π₀ : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) :
    Measurable (oracleScore P X Y ℓ c π₀) :=
  Measurable.sub (measurable_baselineRisk P X Y ℓ hℓ c π₀ hπ₀)
    (measurable_minCondRisk P X Y ℓ hℓ c)

@[simp]
theorem oracleScore_nonneg {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    0 ≤ oracleScore P X Y ℓ c π₀ x :=
  sub_nonneg.mpr (minCondRisk_le_baselineRisk P X Y ℓ c π₀ x)

@[simp]
theorem oracleScore_le_one {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    oracleScore P X Y ℓ c π₀ x ≤ 1 := by
  have h1 := baselineRisk_le_one P X Y ℓ c π₀ x
  have h2 := minCondRisk_nonneg P X Y ℓ c x
  rw [oracleScore_def]
  linarith

@[simp]
theorem oracleFallback_eq_baseline_iff {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    oracleFallback P X Y ℓ c π₀ x = π₀ x ↔ oracleScore P X Y ℓ c π₀ x = 0 :=
  tieBrokenMinimizer_sub_finMin_eq_zero_iff
    (fun a ↦ condViolationRisk P X Y ℓ c a x) (π₀ x)

/-- Disintegration identity: $\mathbb{P}(\ell(\pi(X), Y) \ge c) = \mathbb{E}[g(\pi(X), X)]$. -/
theorem violationRisk_eq_integral {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    {π : 𝒳 → 𝒜} (hπ : Measurable π) :
    violationRisk P X Y ℓ c π =
      ∫ x, condViolationRisk P X Y ℓ c (π x) x ∂(P.map X) := by
  classical
  have hfin : Fintype 𝒜 := Fintype.ofFinite 𝒜
  have hcomp : Measurable (fun p : 𝒳 × 𝒴 ↦ ℓ (π p.1) p.2) := by
    have heq : (fun p : 𝒳 × 𝒴 ↦ ℓ (π p.1) p.2) =
        fun p : 𝒳 × 𝒴 ↦ ∑ a : 𝒜, if π p.1 = a then ℓ a p.2 else 0 := by
      ext p
      simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      Measurable.ite ((Measurable.comp hπ measurable_fst) (measurableSet_singleton a))
        (Measurable.comp (hℓ a) measurable_snd) measurable_const
  let S : Set (𝒳 × 𝒴) := {p | c ≤ ℓ (π p.1) p.2}
  have hmS : MeasurableSet S := measurableSet_le measurable_const hcomp
  let f : 𝒳 × 𝒴 → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hmS
  have hf_bdd : ∀ p, ‖f p‖ ≤ 1 := fun p ↦ by
    dsimp only [f, Set.indicator]
    split_ifs <;> norm_num
  have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) := Measurable.prodMk hX hY
  have hint : Integrable (fun ω ↦ f (X ω, Y ω)) P :=
    Integrable.of_bound (Measurable.comp hf_meas hXY_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ hf_bdd _)
  have h1 : violationRisk P X Y ℓ c π = ∫ ω, f (X ω, Y ω) ∂P := by
    rw [← integral_map hXY_meas.aemeasurable hf_meas.aestronglyMeasurable]
    change violationRisk P X Y ℓ c π = ∫ p : 𝒳 × 𝒴, S.indicator (fun _ ↦ (1 : ℝ)) p ∂_
    rw [integral_indicator hmS, setIntegral_const, smul_eq_mul, mul_one,
      violationRisk_def, Measure.real, Measure.real, Measure.map_apply hXY_meas hmS]
    rfl
  have hce : (∫ ω, f (X ω, Y ω) ∂P) =
      ∫ ω, (∫ y, f (X ω, y) ∂condDistrib Y X P (X ω)) ∂P := by
    rw [← integral_condExp hX.comap_le]
    exact integral_congr_ae
      (condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable
        hf_meas.stronglyMeasurable hint)
  have hinner : ∀ x, (∫ y, f (x, y) ∂condDistrib Y X P x) =
      condViolationRisk P X Y ℓ c (π x) x := by
    intro x
    have hs : MeasurableSet {y : 𝒴 | c ≤ ℓ (π x) y} :=
      measurableSet_le measurable_const (hℓ (π x))
    have hind_y : (fun y ↦ f (x, y)) =
        {y : 𝒴 | c ≤ ℓ (π x) y}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext y
      simp [f, S, Set.indicator]
    rw [hind_y, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
      ← condViolationRisk_def]
  have hints_meas : Measurable (fun x ↦ ∫ y, f (x, y) ∂condDistrib Y X P x) := by
    have heq : (fun x ↦ ∫ y, f (x, y) ∂condDistrib Y X P x) =
        fun x ↦ ∑ a : 𝒜, if π x = a then condViolationRisk P X Y ℓ c a x else 0 := by
      ext x
      rw [hinner x]
      simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      Measurable.ite (hπ (measurableSet_singleton a))
        (measurable_condViolationRisk P X Y ℓ hℓ c a) measurable_const
  rw [h1, hce, ← integral_map hX.aemeasurable hints_meas.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall hinner)

end PopulationProperties

section PluginAndSwitching

/-- Plug-in conditional violation risk estimate
$\hat{g}(a, x) := \sum_{y \in \mathcal{Y}} \mathbf{1}\{\ell(a, y) \ge c\}\,\hat{f}_y(x)$. -/
def pluginCondRisk {𝒳 𝒴 𝒜 : Type*} [Fintype 𝒴] (fHat : 𝒳 → 𝒴 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (a : 𝒜) (x : 𝒳) : ℝ :=
  ∑ y : 𝒴, if c ≤ ℓ a y then fHat x y else 0

theorem pluginCondRisk_def {𝒳 𝒴 𝒜 : Type*} [Fintype 𝒴] (fHat : 𝒳 → 𝒴 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (a : 𝒜) (x : 𝒳) :
    pluginCondRisk fHat ℓ c a x = ∑ y : 𝒴, if c ≤ ℓ a y then fHat x y else 0 :=
  rfl

/-- Plug-in fallback policy $\hat{\pi}_*(x) \in \arg\min_{a \in \mathcal{A}} \hat{g}(a, x)$
with ties broken in favor of $\pi_0(x)$. -/
def pluginFallback {𝒳 𝒴 𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [Fintype 𝒴]
    (fHat : 𝒳 → 𝒴 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) : 𝒜 :=
  tieBrokenMinimizer (fun a ↦ pluginCondRisk fHat ℓ c a x) (π₀ x)

theorem pluginFallback_def {𝒳 𝒴 𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [Fintype 𝒴]
    (fHat : 𝒳 → 𝒴 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    pluginFallback fHat ℓ c π₀ x =
      tieBrokenMinimizer (fun a ↦ pluginCondRisk fHat ℓ c a x) (π₀ x) :=
  rfl

/-- Plug-in switching score
$\hat{\Delta}(x) := \hat{g}(\pi_0(x), x) - \hat{g}(\hat{\pi}_*(x), x)$. -/
def pluginScore {𝒳 𝒴 𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [Fintype 𝒴]
    (fHat : 𝒳 → 𝒴 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) : ℝ :=
  pluginCondRisk fHat ℓ c (π₀ x) x - pluginCondRisk fHat ℓ c (pluginFallback fHat ℓ c π₀ x) x

theorem pluginScore_def {𝒳 𝒴 𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [Fintype 𝒴]
    (fHat : 𝒳 → 𝒴 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    pluginScore fHat ℓ c π₀ x =
      pluginCondRisk fHat ℓ c (π₀ x) x -
        pluginCondRisk fHat ℓ c (pluginFallback fHat ℓ c π₀ x) x :=
  rfl

@[simp]
theorem pluginScore_nonneg {𝒳 𝒴 𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [Fintype 𝒴]
    (fHat : 𝒳 → 𝒴 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    0 ≤ pluginScore fHat ℓ c π₀ x := by
  rw [pluginScore_def, sub_nonneg, pluginFallback_def]
  exact tieBrokenMinimizer_le (fun a ↦ pluginCondRisk fHat ℓ c a x) (π₀ x) (π₀ x)

theorem pluginScore_le_one {𝒳 𝒴 𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [Fintype 𝒴]
    (fHat : 𝒳 → 𝒴 → ℝ) (hf_nonneg : ∀ x y, 0 ≤ fHat x y)
    (hf_sum : ∀ x, ∑ y : 𝒴, fHat x y = 1) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    pluginScore fHat ℓ c π₀ x ≤ 1 := by
  have hle1 : pluginCondRisk fHat ℓ c (π₀ x) x ≤ 1 := by
    rw [pluginCondRisk_def, ← hf_sum x]
    exact Finset.sum_le_sum fun y _ ↦ by
      split_ifs
      · exact le_rfl
      · exact hf_nonneg x y
  have hge0 : 0 ≤ pluginCondRisk fHat ℓ c (pluginFallback fHat ℓ c π₀ x) x :=
    Finset.sum_nonneg fun y _ ↦ by
      split_ifs
      · exact hf_nonneg x y
      · exact le_rfl
  rw [pluginScore_def]
  linarith

theorem measurable_pluginCondRisk {𝒳 𝒴 𝒜 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒳]
    {fHat : 𝒳 → 𝒴 → ℝ} (hf : ∀ y, Measurable (fun x ↦ fHat x y))
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (a : 𝒜) :
    Measurable (pluginCondRisk fHat ℓ c a) := by
  classical
  have heq : pluginCondRisk fHat ℓ c a =
      fun x ↦ ∑ y : 𝒴, if c ≤ ℓ a y then fHat x y else 0 := by
    ext x
    rfl
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
  by_cases h : c ≤ ℓ a y
  · simp [h, hf y]
  · simp [h]

theorem measurable_pluginFallback {𝒳 𝒴 𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {fHat : 𝒳 → 𝒴 → ℝ} (hf : ∀ y, Measurable (fun x ↦ fHat x y))
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) :
    Measurable (pluginFallback fHat ℓ c π₀) :=
  measurable_tieBrokenMinimizer (fun a ↦ measurable_pluginCondRisk hf ℓ c a) hπ₀

theorem measurable_pluginScore {𝒳 𝒴 𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {fHat : 𝒳 → 𝒴 → ℝ} (hf : ∀ y, Measurable (fun x ↦ fHat x y))
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) :
    Measurable (pluginScore fHat ℓ c π₀) := by
  classical
  have hpi := measurable_pluginFallback hf ℓ c π₀ hπ₀
  have hbase : Measurable (fun x ↦ pluginCondRisk fHat ℓ c (π₀ x) x) := by
    have heq : (fun x ↦ pluginCondRisk fHat ℓ c (π₀ x) x) =
        fun x ↦ ∑ a : 𝒜, if π₀ x = a then pluginCondRisk fHat ℓ c a x else 0 := by
      ext x
      simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      Measurable.ite (hπ₀ (measurableSet_singleton a))
        (measurable_pluginCondRisk hf ℓ c a) measurable_const
  have hfb : Measurable (fun x ↦ pluginCondRisk fHat ℓ c (pluginFallback fHat ℓ c π₀ x) x) := by
    have heq : (fun x ↦ pluginCondRisk fHat ℓ c (pluginFallback fHat ℓ c π₀ x) x) =
        fun x ↦ ∑ a : 𝒜,
          if pluginFallback fHat ℓ c π₀ x = a then pluginCondRisk fHat ℓ c a x else 0 := by
      ext x
      simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      Measurable.ite (hpi (measurableSet_singleton a))
        (measurable_pluginCondRisk hf ℓ c a) measurable_const
  exact hbase.sub hfb

end PluginAndSwitching

section SwitchingAndLoss

/-- Post-processed switching policy $\hat{\pi}(x; \tau)$ returning $\pi_0(x)$ when
$\hat{\Delta}(x) < \tau$ and $\hat{\pi}_*(x)$ when $\hat{\Delta}(x) \ge \tau$. -/
def postProcessPolicy {𝒳 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (τ : ExtThreshold) (x : 𝒳) : 𝒜 :=
  if ExtThreshold.ofReal (ΔHat x) < τ then π₀ x else πHat x

theorem postProcessPolicy_def {𝒳 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (τ : ExtThreshold) (x : 𝒳) :
    postProcessPolicy π₀ πHat ΔHat τ x =
      if ExtThreshold.ofReal (ΔHat x) < τ then π₀ x else πHat x :=
  rfl

@[simp, grind =]
theorem postProcessPolicy_top {𝒳 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (x : 𝒳) :
    postProcessPolicy π₀ πHat ΔHat ⊤ x = π₀ x := by
  simp [postProcessPolicy]

@[simp, grind =]
theorem postProcessPolicy_zero {𝒳 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (x : 𝒳) :
    postProcessPolicy π₀ πHat ΔHat ExtThreshold.zero x = πHat x := by
  simp [postProcessPolicy]

theorem postProcessPolicy_of_lt {𝒳 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (τ : ExtThreshold) (x : 𝒳) (h : ExtThreshold.ofReal (ΔHat x) < τ) :
    postProcessPolicy π₀ πHat ΔHat τ x = π₀ x :=
  ite_eq_left_iff.mpr (fun h' ↦ absurd h h')

theorem postProcessPolicy_of_le {𝒳 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (τ : ExtThreshold) (x : 𝒳) (h : τ ≤ ExtThreshold.ofReal (ΔHat x)) :
    postProcessPolicy π₀ πHat ΔHat τ x = πHat x :=
  ite_eq_right_iff.mpr (fun h' ↦ absurd h' (not_lt.mpr h))

/-- Binary violation loss $L(x, y; \tau) := \mathbf{1}\{\ell(\hat{\pi}(x; \tau), y) \ge c\}$. -/
def violationLoss {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (τ : ExtThreshold) (x : 𝒳) (y : 𝒴) : ℝ :=
  if c ≤ ℓ (postProcessPolicy π₀ πHat ΔHat τ x) y then 1 else 0

theorem violationLoss_def {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (τ : ExtThreshold) (x : 𝒳) (y : 𝒴) :
    violationLoss π₀ πHat ΔHat ℓ c τ x y =
      if c ≤ ℓ (postProcessPolicy π₀ πHat ΔHat τ x) y then 1 else 0 :=
  rfl

@[simp]
theorem violationLoss_nonneg {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (τ : ExtThreshold) (x : 𝒳) (y : 𝒴) :
    0 ≤ violationLoss π₀ πHat ΔHat ℓ c τ x y := by
  rw [violationLoss_def]
  split_ifs <;> norm_num

@[simp]
theorem violationLoss_le_one {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (τ : ExtThreshold) (x : 𝒳) (y : 𝒴) :
    violationLoss π₀ πHat ΔHat ℓ c τ x y ≤ 1 := by
  rw [violationLoss_def]
  split_ifs <;> norm_num

@[simp]
theorem violationLoss_top {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) (y : 𝒴) :
    violationLoss π₀ πHat ΔHat ℓ c ⊤ x y = if c ≤ ℓ (π₀ x) y then 1 else 0 := by
  simp [violationLoss]

@[simp]
theorem violationLoss_zero {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (x : 𝒳) (y : 𝒴) :
    violationLoss π₀ πHat ΔHat ℓ c ExtThreshold.zero x y =
      if c ≤ ℓ (πHat x) y then 1 else 0 := by
  simp [violationLoss]

/-- Exact-safety condition: $\ell(\pi_{\mathrm{safe}}(x), y) < c$ for all $x \in \mathcal{X}$
and $y \in \mathcal{Y}$. -/
def IsExactSafe {𝒳 𝒴 𝒜 : Type*} (πSafe : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) : Prop :=
  ∀ x y, ℓ (πSafe x) y < c

theorem isExactSafe_def {𝒳 𝒴 𝒜 : Type*} (πSafe : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) :
    IsExactSafe πSafe ℓ c ↔ ∀ x y, ℓ (πSafe x) y < c :=
  Iff.rfl

theorem violationLoss_eq_of_isExactSafe {𝒳 𝒴 𝒜 : Type*} (π₀ πSafe : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (hsafe : IsExactSafe πSafe ℓ c)
    (τ : ExtThreshold) (x : 𝒳) (y : 𝒴) :
    violationLoss π₀ πSafe ΔHat ℓ c τ x y =
      if c ≤ ℓ (π₀ x) y ∧ ExtThreshold.ofReal (ΔHat x) < τ then 1 else 0 := by
  rw [violationLoss_def, postProcessPolicy_def]
  by_cases hlt : ExtThreshold.ofReal (ΔHat x) < τ
  · simp [hlt]
  · simp [hlt, not_le.mpr (hsafe x y)]

theorem violationLoss_monotone_of_isExactSafe {𝒳 𝒴 𝒜 : Type*} (π₀ πSafe : 𝒳 → 𝒜)
    (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (hsafe : IsExactSafe πSafe ℓ c) (x : 𝒳) (y : 𝒴) :
    Monotone (fun τ ↦ violationLoss π₀ πSafe ΔHat ℓ c τ x y) := by
  intro τ₁ τ₂ hτ
  change violationLoss π₀ πSafe ΔHat ℓ c τ₁ x y ≤ violationLoss π₀ πSafe ΔHat ℓ c τ₂ x y
  rw [violationLoss_eq_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe τ₁,
      violationLoss_eq_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe τ₂]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, lt_of_lt_of_le h1.2 hτ⟩ h2
  · exact zero_le_one
  · exact le_rfl

theorem violationLoss_zero_of_isExactSafe {𝒳 𝒴 𝒜 : Type*} (π₀ πSafe : 𝒳 → 𝒜)
    (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (hsafe : IsExactSafe πSafe ℓ c) (x : 𝒳) (y : 𝒴) :
    violationLoss π₀ πSafe ΔHat ℓ c ExtThreshold.zero x y = 0 := by
  simp [violationLoss_zero, not_le.mpr (hsafe x y)]

end SwitchingAndLoss

section CalibrationAlgorithm

/-- Bumped empirical risk function on a sample $(X_i, Y_i)_{i=1}^n$:
$\hat{R}_n^+(\tau) := \frac{1}{n + 1}\bigl(\sum_{i=1}^n L(X_i, Y_i; \tau) + 1\bigr)$. -/
def bumpedEmpRisk {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (τ : ExtThreshold) : ℝ :=
  ((∑ i : Fin n, violationLoss π₀ πHat ΔHat ℓ c τ (X i) (Y i)) + 1) / (n + 1 : ℝ)

theorem bumpedEmpRisk_def {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ)
    (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (τ : ExtThreshold) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c X Y τ =
      ((∑ i : Fin n, violationLoss π₀ πHat ΔHat ℓ c τ (X i) (Y i)) + 1) / (n + 1 : ℝ) :=
  rfl

/-- Unbumped empirical risk $\hat{R}_n(\tau) := \frac{1}{n}\sum_{i=1}^n L(X_i, Y_i; \tau)$. -/
def empRisk {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (τ : ExtThreshold) : ℝ :=
  (∑ i : Fin n, violationLoss π₀ πHat ΔHat ℓ c τ (X i) (Y i)) / (n : ℝ)

theorem empRisk_def {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ)
    (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (τ : ExtThreshold) :
    empRisk π₀ πHat ΔHat ℓ c X Y τ =
      (∑ i : Fin n, violationLoss π₀ πHat ΔHat ℓ c τ (X i) (Y i)) / (n : ℝ) :=
  rfl

theorem bumpedEmpRisk_eq_empRisk {𝒳 𝒴 𝒜 : Type*} {n : ℕ} (hn : 0 < n)
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (τ : ExtThreshold) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c X Y τ =
      (n : ℝ) / (n + 1 : ℝ) * empRisk π₀ πHat ΔHat ℓ c X Y τ + 1 / (n + 1 : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [bumpedEmpRisk_def, empRisk_def]
  field_simp

/-- Candidate threshold grid
$\mathcal{T}_n := \{0, \top\} \cup \{\hat{\Delta}(X_i) : i \in [n]\}$. -/
def thresholdGrid {𝒳 : Type*} (ΔHat : 𝒳 → ℝ) {n : ℕ} (X : Fin n → 𝒳) : Finset ExtThreshold :=
  insert ExtThreshold.zero
    (insert ⊤ (Finset.univ.image (fun i : Fin n ↦ ExtThreshold.ofReal (ΔHat (X i)))))

theorem thresholdGrid_def {𝒳 : Type*} (ΔHat : 𝒳 → ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    thresholdGrid ΔHat X =
      insert ExtThreshold.zero
        (insert ⊤ (Finset.univ.image (fun i : Fin n ↦ ExtThreshold.ofReal (ΔHat (X i))))) :=
  rfl

@[simp]
theorem zero_mem_thresholdGrid {𝒳 : Type*} (ΔHat : 𝒳 → ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    ExtThreshold.zero ∈ thresholdGrid ΔHat X :=
  Finset.mem_insert_self _ _

@[simp]
theorem top_mem_thresholdGrid {𝒳 : Type*} (ΔHat : 𝒳 → ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    (⊤ : ExtThreshold) ∈ thresholdGrid ΔHat X :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

@[simp]
theorem ofReal_mem_thresholdGrid {𝒳 : Type*} (ΔHat : 𝒳 → ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (i : Fin n) :
    ExtThreshold.ofReal (ΔHat (X i)) ∈ thresholdGrid ΔHat X :=
  Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- Feasible grid $\mathcal{F}_n := \{\tau \in \mathcal{T}_n : \hat{R}_n^+(\tau) \le \varepsilon\}$.
-/
def feasibleGrid {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ) : Finset ExtThreshold :=
  (thresholdGrid ΔHat X).filter (fun τ ↦ bumpedEmpRisk π₀ πHat ΔHat ℓ c X Y τ ≤ ε)

theorem feasibleGrid_def {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ)
    (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ) :
    feasibleGrid π₀ πHat ΔHat ℓ c X Y ε =
      (thresholdGrid ΔHat X).filter (fun τ ↦ bumpedEmpRisk π₀ πHat ΔHat ℓ c X Y τ ≤ ε) :=
  rfl

@[simp]
theorem mem_feasibleGrid_iff {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ)
    (τ : ExtThreshold) :
    τ ∈ feasibleGrid π₀ πHat ΔHat ℓ c X Y ε ↔
      τ ∈ thresholdGrid ΔHat X ∧ bumpedEmpRisk π₀ πHat ΔHat ℓ c X Y τ ≤ ε :=
  Finset.mem_filter

/-- Empty-feasible diagnostic flag: true iff $\mathcal{F}_n = \varnothing$. -/
def emptyFeasible {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ) : Bool :=
  decide (feasibleGrid π₀ πHat ΔHat ℓ c X Y ε = ∅)

theorem emptyFeasible_def {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ)
    (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ) :
    emptyFeasible π₀ πHat ΔHat ℓ c X Y ε = decide (feasibleGrid π₀ πHat ΔHat ℓ c X Y ε = ∅) :=
  rfl

@[simp]
theorem emptyFeasible_eq_true_iff {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ) :
    emptyFeasible π₀ πHat ΔHat ℓ c X Y ε = true ↔ feasibleGrid π₀ πHat ΔHat ℓ c X Y ε = ∅ :=
  decide_eq_true_iff

/-- Threshold selection map $\mathrm{Select}(D)$:
returns $\max \mathcal{F}_n$ when $\mathcal{F}_n \ne \varnothing$, and $0$ otherwise. -/
def selectThreshold {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ) : ExtThreshold :=
  if h : (feasibleGrid π₀ πHat ΔHat ℓ c X Y ε).Nonempty then
    (feasibleGrid π₀ πHat ΔHat ℓ c X Y ε).max' h
  else
    ExtThreshold.zero

theorem selectThreshold_def {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ)
    (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ) :
    selectThreshold π₀ πHat ΔHat ℓ c X Y ε =
      if h : (feasibleGrid π₀ πHat ΔHat ℓ c X Y ε).Nonempty then
        (feasibleGrid π₀ πHat ΔHat ℓ c X Y ε).max' h
      else
        ExtThreshold.zero :=
  rfl

@[simp]
theorem selectThreshold_mem_thresholdGrid {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ) :
    selectThreshold π₀ πHat ΔHat ℓ c X Y ε ∈ thresholdGrid ΔHat X := by
  dsimp only [selectThreshold]
  split_ifs with h
  · exact Finset.filter_subset _ _ (Finset.max'_mem _ h)
  · exact zero_mem_thresholdGrid ΔHat X

theorem bumpedEmpRisk_selectThreshold_le {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ)
    (h : (feasibleGrid π₀ πHat ΔHat ℓ c X Y ε).Nonempty) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c X Y (selectThreshold π₀ πHat ΔHat ℓ c X Y ε) ≤ ε := by
  dsimp only [selectThreshold]
  split_ifs
  exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2

theorem le_selectThreshold_of_mem_feasibleGrid {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ)
    {τ : ExtThreshold} (hτ : τ ∈ feasibleGrid π₀ πHat ΔHat ℓ c X Y ε) :
    τ ≤ selectThreshold π₀ πHat ΔHat ℓ c X Y ε := by
  have hne : (feasibleGrid π₀ πHat ΔHat ℓ c X Y ε).Nonempty := ⟨τ, hτ⟩
  dsimp only [selectThreshold]
  split_ifs
  exact Finset.le_max' _ τ hτ

theorem selectThreshold_lt_of_forall_infeasible {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜)
    (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ)
    {t : ExtThreshold} (ht : ExtThreshold.zero < t)
    (hinf : ∀ τ ∈ thresholdGrid ΔHat X, t ≤ τ → ε < bumpedEmpRisk π₀ πHat ΔHat ℓ c X Y τ) :
    selectThreshold π₀ πHat ΔHat ℓ c X Y ε < t := by
  dsimp only [selectThreshold]
  split_ifs with hne
  · refine (Finset.max'_lt_iff _ hne).mpr fun τ hτ ↦ ?_
    obtain ⟨hgrid, hle⟩ := Finset.mem_filter.mp hτ
    by_contra hnot
    exact absurd hle (not_le.mpr (hinf τ hgrid (not_lt.mp hnot)))
  · exact ht

theorem selectThreshold_eq_zero_of_emptyFeasible {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜)
    (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ)
    (hempty : emptyFeasible π₀ πHat ΔHat ℓ c X Y ε = true) :
    selectThreshold π₀ πHat ΔHat ℓ c X Y ε = ExtThreshold.zero := by
  rw [emptyFeasible_eq_true_iff] at hempty
  simp [selectThreshold_def, hempty]

theorem postProcessPolicy_selectThreshold_of_emptyFeasible {𝒳 𝒴 𝒜 : Type*}
    (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ)
    (hempty : emptyFeasible π₀ πHat ΔHat ℓ c X Y ε = true) (x : 𝒳) :
    postProcessPolicy π₀ πHat ΔHat (selectThreshold π₀ πHat ΔHat ℓ c X Y ε) x = πHat x := by
  rw [selectThreshold_eq_zero_of_emptyFeasible π₀ πHat ΔHat ℓ c X Y ε hempty,
    postProcessPolicy_zero]

@[simp]
theorem bumpedEmpRisk_comp_perm {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (σ : Equiv.Perm (Fin n)) (τ : ExtThreshold) :
    bumpedEmpRisk π₀ πHat ΔHat ℓ c (X ∘ σ) (Y ∘ σ) τ =
      bumpedEmpRisk π₀ πHat ΔHat ℓ c X Y τ := by
  simp only [bumpedEmpRisk_def, Function.comp_apply]
  congr 2
  exact Equiv.sum_comp σ (fun i ↦ violationLoss π₀ πHat ΔHat ℓ c τ (X i) (Y i))

@[simp]
theorem thresholdGrid_comp_perm {𝒳 : Type*} (ΔHat : 𝒳 → ℝ)
    {n : ℕ} (X : Fin n → 𝒳) (σ : Equiv.Perm (Fin n)) :
    thresholdGrid ΔHat (X ∘ σ) = thresholdGrid ΔHat X := by
  simp only [thresholdGrid_def]
  congr 2
  ext τ
  simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

@[simp]
theorem feasibleGrid_comp_perm {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    feasibleGrid π₀ πHat ΔHat ℓ c (X ∘ σ) (Y ∘ σ) ε =
      feasibleGrid π₀ πHat ΔHat ℓ c X Y ε := by
  ext τ
  simp only [feasibleGrid_def, Finset.mem_filter, thresholdGrid_comp_perm, bumpedEmpRisk_comp_perm]

@[simp]
theorem selectThreshold_comp_perm {𝒳 𝒴 𝒜 : Type*} (π₀ πHat : 𝒳 → 𝒜) (ΔHat : 𝒳 → ℝ)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → 𝒴) (ε : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    selectThreshold π₀ πHat ΔHat ℓ c (X ∘ σ) (Y ∘ σ) ε =
      selectThreshold π₀ πHat ΔHat ℓ c X Y ε := by
  simp only [selectThreshold_def, feasibleGrid_comp_perm]

theorem measurable_violationLoss_uncurry {𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜]
    {π₀ πHat : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (hπHat : Measurable πHat)
    {ΔHat : 𝒳 → ℝ} (hΔ : Measurable ΔHat)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ) (τ : ExtThreshold) :
    Measurable (Function.uncurry (violationLoss π₀ πHat ΔHat ℓ c τ)) := by
  classical
  have hfin : Fintype 𝒜 := Fintype.ofFinite 𝒜
  have hpi : Measurable (postProcessPolicy π₀ πHat ΔHat τ) :=
    Measurable.ite ((Measurable.comp ExtThreshold.measurable_ofReal hΔ) measurableSet_Iio)
      hπ₀ hπHat
  have hcomp : Measurable (fun p : 𝒳 × 𝒴 ↦ ℓ (postProcessPolicy π₀ πHat ΔHat τ p.1) p.2) := by
    have heq : (fun p : 𝒳 × 𝒴 ↦ ℓ (postProcessPolicy π₀ πHat ΔHat τ p.1) p.2) =
        fun p : 𝒳 × 𝒴 ↦ ∑ a : 𝒜,
          if postProcessPolicy π₀ πHat ΔHat τ p.1 = a then ℓ a p.2 else 0 := by
      ext p
      simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      Measurable.ite ((Measurable.comp hpi measurable_fst) (measurableSet_singleton a))
        (Measurable.comp (hℓ a) measurable_snd) measurable_const
  exact Measurable.ite (measurableSet_le measurable_const hcomp) measurable_const measurable_const

theorem measurable_violationLoss_apply {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜]
    {π₀ πHat : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (hπHat : Measurable πHat)
    {ΔHat : 𝒳 → ℝ} (hΔ : Measurable ΔHat)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ) (τ : ExtThreshold)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y) :
    Measurable (fun ω ↦ violationLoss π₀ πHat ΔHat ℓ c τ (X ω) (Y ω)) :=
  Measurable.comp (measurable_violationLoss_uncurry hπ₀ hπHat hΔ hℓ c τ)
    (Measurable.prodMk hX hY)

end CalibrationAlgorithm

end

end Papers.arxiv_2605_06479
