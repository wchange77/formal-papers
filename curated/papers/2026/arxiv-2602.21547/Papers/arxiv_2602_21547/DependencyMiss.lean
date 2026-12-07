module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchong Wu, Zihuan Xu, Wangze Ni, Peng
   Cheng, Lei Chen, Xuemin Lin, Heng Tao Shen, Kui Ren, "RAC: Relation-Aware Cache Replacement
   for Large Language Models", arXiv:2602.21547, https://arxiv.org/abs/2602.21547. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Order.Field
public import Papers.arxiv_2602_21547.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.OrderClosed

/-!
# Eviction-Induced Miss Increase and Proof of Theorem 1 (`thm:dep_miss`)

Formalizes Theorem 1 (`thm:dep_miss`, `main.tex:669-672`) and its complete proof in Appendix A.1
(`app:dep_proof:full`, `main.tex:1190-1234`) of Yuchong Wu et al., *"RAC: Relation-Aware Cache
Replacement for Large Language Models"* (`arXiv:2602.21547`,
`main.tex`).

## Main definitions

- `unavoidableMissCount` (`eq:deltaT_def`, `main.tex:1203-1208`):
  `Δ_T(q_k) = ∑_{t=1}^T 𝟙{Q_t ∈ N(q_k)}`, the number of unavoidable additional misses over
  horizon `T` attributable to evicting anchor query `q_k`.
- `unavoidableMissRate`: normalized horizon-`T` unavoidable miss increase `Δ_T(q_k) / T`.
- `horizonFreq`, `horizonFreqRate`: empirical query count `freq_T(q_j)` and empirical frequency
  `freq_T(q_j) / T` over horizon `1, ..., T`.
- `IsPrerequisiteMissIncrease` (`main.tex:1197-1221`): conservative prerequisite miss semantics
  charging `≥ 0` at every step and `≥ 1` additional miss whenever a dependent query `Q_t ∈ N(q_k)`
  is served while `q_k` is absent.

## Main results

- `unavoidableMissCount_eq_sum_indicator`: indicator-sum representation matching Eq. (2).
- `unavoidableMissCount_eq_depMass`, `unavoidableMissRate_eq_depMass`: exact double-counting
  identities `Δ_T(q_k) = dep_T(q_k)` and `Δ_T(q_k) / T = dep(freq_T / T, q_k)`.
- `cumulativeMissIncrease_ge_depMass`, `missRateIncrease_ge_depMass`: prerequisite-semantics
  lower bound (`main.tex:1223`).
- `tendsto_unavoidableMissRate_depMass`, `thm_dep_miss_longRun_lower_bound`,
  `thm_dep_miss_longRun_mono`, `thm_dep_miss_scaled_mono`: Theorem 1 (`thm:dep_miss`), proving
  long-run convergence of the unavoidable miss probability increase to `dep(p, q_k)`, its lower
  bound on any prerequisite-attributable long-run miss increase, and its monotonicity (and strict
  monotonicity) in `dep(q_k)`.
- `thm_dep_miss_nonvacuity_witness`: unconditional non-degenerate witness on a 4-query topic DAG
  with periodic request stream.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_21547

open Filter
open scoped Topology

section UnavoidableMissCore

/-- Equation (2) (`eq:deltaT_def`, `main.tex:1203-1208`): number of unavoidable additional misses
`Δ_T(q_k) = |{t ∈ {1, ..., T} : (q_k, Q_t) ∈ E}|` induced over horizon `T` by evicting `q_k`. -/
def unavoidableMissCount {Q : Type*} (E : Digraph Q) [DecidableRel E.Adj]
    (seq : ℕ → Q) (T : ℕ) (q : Q) : ℕ :=
  ((Finset.Icc 1 T).filter (fun t ↦ E.Adj q (seq t))).card

/-- Horizon-`T` unavoidable miss-rate increase `Δ_T(q_k) / T`. -/
noncomputable def unavoidableMissRate {Q : Type*} (E : Digraph Q) [DecidableRel E.Adj]
    (seq : ℕ → Q) (T : ℕ) (q : Q) : ℝ :=
  (unavoidableMissCount E seq T q : ℝ) / (T : ℝ)

/-- Empirical request count `freq_T(q_j) = |{t ∈ {1, ..., T} : Q_t = q_j}|` over horizon `T`. -/
def horizonFreq {Q : Type*} [DecidableEq Q] (seq : ℕ → Q) (T : ℕ) (q : Q) : ℕ :=
  ((Finset.Icc 1 T).filter (fun t ↦ seq t = q)).card

/-- Empirical request frequency `freq_T(q_j) / T` over horizon `T`. -/
noncomputable def horizonFreqRate {Q : Type*} [DecidableEq Q]
    (seq : ℕ → Q) (T : ℕ) (q : Q) : ℝ :=
  (horizonFreq seq T q : ℝ) / (T : ℝ)

/-- Conservative prerequisite miss semantics (`main.tex:1197-1221`): evicting anchor `q` yields a
nonnegative per-step additional miss cost `missInc t` that is at least `1` at every time step
`t ≥ 1` requesting a dependent query `Q_t ∈ N(q)`. -/
def IsPrerequisiteMissIncrease {Q : Type*} (E : Digraph Q) (seq : ℕ → Q) (q : Q)
    (missInc : ℕ → ℝ) : Prop :=
  (∀ t : ℕ, 1 ≤ t → 0 ≤ missInc t) ∧
    (∀ t : ℕ, 1 ≤ t → E.Adj q (seq t) → 1 ≤ missInc t)

/-- Cumulative prerequisite lower bound (`main.tex:1212-1224`): under prerequisite miss semantics,
the cumulative eviction-induced miss increase over horizon `T` is bounded below by `Δ_T(q_k)`. -/
theorem cumulativeMissIncrease_ge_unavoidableMissCount {Q : Type*} (E : Digraph Q)
    [DecidableRel E.Adj] {seq : ℕ → Q} {q : Q} {missInc : ℕ → ℝ}
    (hsem : IsPrerequisiteMissIncrease E seq q missInc) (T : ℕ) :
    (unavoidableMissCount E seq T q : ℝ) ≤ ∑ t ∈ Finset.Icc 1 T, missInc t := by
  have hind :
      (unavoidableMissCount E seq T q : ℝ) =
        ∑ t ∈ Finset.Icc 1 T, if E.Adj q (seq t) then (1 : ℝ) else 0 := by
    unfold unavoidableMissCount
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hind]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  split_ifs with hdep
  · exact hsem.2 t ht1 hdep
  · exact hsem.1 t ht1

end UnavoidableMissCore

section FiniteHorizon

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Indicator-sum formula for Eq. (2) (`eq:deltaT_def`, `main.tex:1205-1207`):
`Δ_T(q_k) = ∑_{t=1}^T 𝟙{Q_t ∈ N(q_k)}`. -/
theorem unavoidableMissCount_eq_sum_indicator (E : Digraph Q) [DecidableRel E.Adj]
    (seq : ℕ → Q) (T : ℕ) (q : Q) :
    (unavoidableMissCount E seq T q : ℝ) =
      ∑ t ∈ Finset.Icc 1 T, if seq t ∈ dependents E q then (1 : ℝ) else 0 := by
  unfold unavoidableMissCount
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext t
  simp [mem_dependents]

/-- Exact double-counting identity (`main.tex:1226-1233`): over horizon `T`, the unavoidable miss
count `Δ_T(q_k)` equals the downstream dependency mass
`dep_T(q_k) = ∑_{(q_k, q_j) ∈ E} freq_T(q_j)`. -/
theorem unavoidableMissCount_eq_depMass (E : Digraph Q) [DecidableRel E.Adj]
    (seq : ℕ → Q) (T : ℕ) (q : Q) :
    (unavoidableMissCount E seq T q : ℝ) =
      depMass E (fun j ↦ (horizonFreq seq T j : ℝ)) q := by
  rw [depMass_eq_sum, ← Nat.cast_sum]
  congr 1
  unfold unavoidableMissCount horizonFreq
  have hmaps :
      ∀ t ∈ (Finset.Icc 1 T).filter (fun t ↦ E.Adj q (seq t)), seq t ∈ dependents E q := by
    intro t ht
    rw [mem_dependents]
    exact (Finset.mem_filter.mp ht).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hadj : E.Adj q j := (mem_dependents E).mp hj
  congr 1
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨htIcc, _⟩, hseq⟩
    exact ⟨htIcc, hseq⟩
  · rintro ⟨htIcc, hseq⟩
    exact ⟨⟨htIcc, hseq ▸ hadj⟩, hseq⟩

/-- Normalized horizon-`T` identity: `Δ_T(q_k) / T = dep(freq_T / T, q_k)`. -/
theorem unavoidableMissRate_eq_depMass (E : Digraph Q) [DecidableRel E.Adj]
    (seq : ℕ → Q) (T : ℕ) (q : Q) :
    unavoidableMissRate E seq T q = depMass E (horizonFreqRate seq T) q := by
  unfold unavoidableMissRate horizonFreqRate
  rw [unavoidableMissCount_eq_depMass, depMass_eq_sum, depMass_eq_sum, Finset.sum_div]

/-- Cumulative prerequisite lower bound in terms of `dep_T(q_k)`:
`dep_T(q_k) ≤ ∑_{t=1}^T missInc(t)`. -/
theorem cumulativeMissIncrease_ge_depMass (E : Digraph Q) [DecidableRel E.Adj]
    {seq : ℕ → Q} {q : Q} {missInc : ℕ → ℝ}
    (hsem : IsPrerequisiteMissIncrease E seq q missInc) (T : ℕ) :
    depMass E (fun j ↦ (horizonFreq seq T j : ℝ)) q ≤ ∑ t ∈ Finset.Icc 1 T, missInc t := by
  rw [← unavoidableMissCount_eq_depMass]
  exact cumulativeMissIncrease_ge_unavoidableMissCount E hsem T

/-- Average miss-rate lower bound over horizon `T`:
`Δ_T(q_k) / T = dep(freq_T / T, q_k) ≤ (1 / T) ∑_{t=1}^T missInc(t)`. -/
theorem missRateIncrease_ge_depMass (E : Digraph Q) [DecidableRel E.Adj]
    {seq : ℕ → Q} {q : Q} {missInc : ℕ → ℝ}
    (hsem : IsPrerequisiteMissIncrease E seq q missInc) (T : ℕ) :
    depMass E (horizonFreqRate seq T) q ≤ (∑ t ∈ Finset.Icc 1 T, missInc t) / (T : ℝ) := by
  rw [← unavoidableMissRate_eq_depMass]
  unfold unavoidableMissRate
  exact div_le_div_of_nonneg_right
    (cumulativeMissIncrease_ge_unavoidableMissCount E hsem T) (Nat.cast_nonneg T)

/-- Finite-horizon monotonicity of unavoidable miss count in `dep_T(q_k)`. -/
theorem unavoidableMissCount_le_iff_depMass_le (E : Digraph Q) [DecidableRel E.Adj]
    (seq : ℕ → Q) (T : ℕ) (q₁ q₂ : Q) :
    unavoidableMissCount E seq T q₁ ≤ unavoidableMissCount E seq T q₂ ↔
      depMass E (fun j ↦ (horizonFreq seq T j : ℝ)) q₁ ≤
        depMass E (fun j ↦ (horizonFreq seq T j : ℝ)) q₂ := by
  rw [← unavoidableMissCount_eq_depMass, ← unavoidableMissCount_eq_depMass]
  exact Nat.cast_le.symm

/-- Finite-horizon monotonicity of unavoidable miss-rate increase `Δ_T(q_k) / T` in `dep_T(q_k)`
for any positive horizon `T > 0`. -/
theorem unavoidableMissRate_le_iff_depMass_le (E : Digraph Q) [DecidableRel E.Adj]
    (seq : ℕ → Q) {T : ℕ} (hT : 0 < T) (q₁ q₂ : Q) :
    unavoidableMissRate E seq T q₁ ≤ unavoidableMissRate E seq T q₂ ↔
      depMass E (fun j ↦ (horizonFreq seq T j : ℝ)) q₁ ≤
        depMass E (fun j ↦ (horizonFreq seq T j : ℝ)) q₂ := by
  unfold unavoidableMissRate
  rw [← unavoidableMissCount_eq_depMass, ← unavoidableMissCount_eq_depMass]
  exact div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hT)

end FiniteHorizon

/-! ### Long-Run Miss Probability: Theorem 1 (`thm:dep_miss`, `main.tex:669-672, 1212-1234`) -/

section LongRunTheorem

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **Theorem 1 (long-run convergence, `thm:dep_miss`, `main.tex:669-672, 1212-1234`)**: if the
in-topic request stream `{Q_t}` admits long-run empirical query frequencies `p : Q → ℝ`
(`freq_T(q_j) / T → p(q_j)` as `T → ∞`), then the unavoidable miss-probability increase
`Δ_T(q_k) / T` converges to the long-run downstream dependency mass `dep(p, q_k)`. -/
theorem tendsto_unavoidableMissRate_depMass (E : Digraph Q) [DecidableRel E.Adj]
    {seq : ℕ → Q} {p : Q → ℝ}
    (hfreq : ∀ j : Q, Tendsto (fun T ↦ horizonFreqRate seq T j) atTop (𝓝 (p j))) (q : Q) :
    Tendsto (fun T ↦ unavoidableMissRate E seq T q) atTop (𝓝 (depMass E p q)) := by
  have hfun :
      (fun T ↦ unavoidableMissRate E seq T q) =
        fun T ↦ ∑ j ∈ dependents E q, horizonFreqRate seq T j := by
    ext T
    rw [unavoidableMissRate_eq_depMass, depMass_eq_sum]
  rw [hfun, depMass_eq_sum]
  induction (dependents E q) using Finset.cons_induction with
  | empty =>
    simpa only [Finset.sum_empty] using tendsto_const_nhds
  | cons a s ha ih =>
    simpa only [Finset.sum_cons] using (hfreq a).add ih

/-- **Theorem 1 (long-run lower bound, `thm:dep_miss`)**: under prerequisite miss semantics, any
limiting long-run eviction-induced miss-probability increase `L` attributable to evicting `q_k` is
lower bounded by `dep(p, q_k)`. -/
theorem thm_dep_miss_longRun_lower_bound (E : Digraph Q) [DecidableRel E.Adj]
    {seq : ℕ → Q} {p : Q → ℝ} {q : Q} {missInc : ℕ → ℝ} {L : ℝ}
    (hfreq : ∀ j : Q, Tendsto (fun T ↦ horizonFreqRate seq T j) atTop (𝓝 (p j)))
    (hsem : IsPrerequisiteMissIncrease E seq q missInc)
    (hL : Tendsto (fun T ↦ (∑ t ∈ Finset.Icc 1 T, missInc t) / (T : ℝ)) atTop (𝓝 L)) :
    depMass E p q ≤ L := by
  refine le_of_tendsto_of_tendsto (tendsto_unavoidableMissRate_depMass E hfreq q) hL ?_
  refine Eventually.of_forall fun T ↦ ?_
  dsimp only
  rw [unavoidableMissRate_eq_depMass]
  exact missRateIncrease_ge_depMass E hsem T

/-- **Theorem 1 (monotonicity in `dep(q_k)`, `thm:dep_miss`, `main.tex:669-672, 1232-1234`)**:
within a topic, the long-run unavoidable miss-probability increase `L₁, L₂` induced by evicting
`q₁, q₂` is monotonically (and strictly) increasing in `dep(p, q)`:
`L₁ ≤ L₂ ↔ dep(p, q₁) ≤ dep(p, q₂)` and `L₁ < L₂ ↔ dep(p, q₁) < dep(p, q₂)`. -/
theorem thm_dep_miss_longRun_mono (E : Digraph Q) [DecidableRel E.Adj]
    {seq : ℕ → Q} {p : Q → ℝ} {q₁ q₂ : Q} {L₁ L₂ : ℝ}
    (hfreq : ∀ j : Q, Tendsto (fun T ↦ horizonFreqRate seq T j) atTop (𝓝 (p j)))
    (hL₁ : Tendsto (fun T ↦ unavoidableMissRate E seq T q₁) atTop (𝓝 L₁))
    (hL₂ : Tendsto (fun T ↦ unavoidableMissRate E seq T q₂) atTop (𝓝 L₂)) :
    (L₁ ≤ L₂ ↔ depMass E p q₁ ≤ depMass E p q₂) ∧
      (L₁ < L₂ ↔ depMass E p q₁ < depMass E p q₂) := by
  have heq₁ : L₁ = depMass E p q₁ :=
    tendsto_nhds_unique hL₁ (tendsto_unavoidableMissRate_depMass E hfreq q₁)
  have heq₂ : L₂ = depMass E p q₂ :=
    tendsto_nhds_unique hL₂ (tendsto_unavoidableMissRate_depMass E hfreq q₂)
  rw [heq₁, heq₂]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Theorem 1 (scaling invariance, `main.tex:1232-1234`)**: whenever the empirical online counts
`freq` are proportional to the long-run query probabilities `p` by a positive scaling factor
`c > 0` (`p j = c * freq j`), the long-run unavoidable miss-probability increase is strictly
monotonically increasing in the online statistic `dep(freq, q)`. -/
theorem thm_dep_miss_scaled_mono (E : Digraph Q) [DecidableRel E.Adj]
    {seq : ℕ → Q} {p freq : Q → ℝ} {c : ℝ} (hc : 0 < c)
    (hscale : ∀ j : Q, p j = c * freq j)
    (hfreq : ∀ j : Q, Tendsto (fun T ↦ horizonFreqRate seq T j) atTop (𝓝 (p j)))
    {q₁ q₂ : Q} {L₁ L₂ : ℝ}
    (hL₁ : Tendsto (fun T ↦ unavoidableMissRate E seq T q₁) atTop (𝓝 L₁))
    (hL₂ : Tendsto (fun T ↦ unavoidableMissRate E seq T q₂) atTop (𝓝 L₂)) :
    (L₁ ≤ L₂ ↔ depMass E freq q₁ ≤ depMass E freq q₂) ∧
      (L₁ < L₂ ↔ depMass E freq q₁ < depMass E freq q₂) := by
  have hmono := thm_dep_miss_longRun_mono E hfreq hL₁ hL₂
  have hp : p = fun j ↦ c * freq j := funext hscale
  rw [hp, depMass_smul, depMass_smul, mul_le_mul_iff_right₀ hc, mul_lt_mul_iff_right₀ hc] at hmono
  exact hmono

end LongRunTheorem

/-! ### Non-Degenerate Joint-Hypothesis Witness for Theorem 1 -/

section Witness

/-- Concrete 4-query topic dependency DAG on `Fin 4`: context anchor `0` supports `{1, 2, 3}`,
intermediate query `1` supports `{3}`, and `2, 3` are leaf queries. -/
def fourQueryTopicDAG : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 3)

/-- Decidable adjacency instance for `fourQueryTopicDAG`. -/
instance instDecidableFourQueryTopicDAG : DecidableRel fourQueryTopicDAG.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 3)))

/-- Periodic 4-step request stream cycling through all four queries of `fourQueryTopicDAG`. -/
def fourQueryStream (t : ℕ) : Fin 4 :=
  ⟨t % 4, Nat.mod_lt t (by norm_num)⟩

private lemma horizonFreq_fourQueryStream_eq (T : ℕ) (j : Fin 4) :
    horizonFreq fourQueryStream T j = (T + (4 - j.val) % 4) / 4 := by
  induction T with
  | zero =>
    unfold horizonFreq
    fin_cases j <;> simp
  | succ T ih =>
    have hstep :
        horizonFreq fourQueryStream (T + 1) j =
          horizonFreq fourQueryStream T j + if fourQueryStream (T + 1) = j then 1 else 0 := by
      unfold horizonFreq
      have hIcc : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : T + 1 ∉ Finset.Icc 1 T := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.filter_insert]
      split_ifs with heq
      · rw [Finset.card_insert_of_notMem (by simp [hnot])]
      · simp
    rw [hstep, ih]
    have hiff : fourQueryStream (T + 1) = j ↔ (T + 1) % 4 = j.val := by
      simp [fourQueryStream, Fin.ext_iff]
    rw [if_congr hiff rfl rfl]
    fin_cases j
    · dsimp; split_ifs <;> omega
    · dsimp; split_ifs <;> omega
    · dsimp; split_ifs <;> omega
    · dsimp; split_ifs <;> omega

private lemma tendsto_horizonFreqRate_fourQueryStream (j : Fin 4) :
    Tendsto (fun T ↦ horizonFreqRate fourQueryStream T j) atTop (𝓝 (1 / 4 : ℝ)) := by
  have hzero : Tendsto (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlo : Tendsto (fun T : ℕ ↦ (1 / 4 : ℝ) - 1 / (T : ℝ)) atTop (𝓝 (1 / 4 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  have hhi : Tendsto (fun T : ℕ ↦ (1 / 4 : ℝ) + 1 / (T : ℝ)) atTop (𝓝 (1 / 4 : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · refine (eventually_ge_atTop 1).mono fun T hT ↦ ?_
    unfold horizonFreqRate
    rw [horizonFreq_fourQueryStream_eq]
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hnat : T ≤ 4 * ((T + (4 - j.val) % 4) / 4) + 3 := by omega
    have hreal : (T : ℝ) ≤ 4 * (((T + (4 - j.val) % 4) / 4 : ℕ) : ℝ) + 3 := by
      exact_mod_cast hnat
    rw [le_div_iff₀ hTpos]
    have hmul : ((1 / 4 : ℝ) - 1 / (T : ℝ)) * (T : ℝ) = (T : ℝ) / 4 - 1 := by
      field_simp [hTpos.ne']
    linarith
  · refine (eventually_ge_atTop 1).mono fun T hT ↦ ?_
    unfold horizonFreqRate
    rw [horizonFreq_fourQueryStream_eq]
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hnat : 4 * ((T + (4 - j.val) % 4) / 4) ≤ T + 3 := by omega
    have hreal : 4 * (((T + (4 - j.val) % 4) / 4 : ℕ) : ℝ) ≤ (T : ℝ) + 3 := by
      exact_mod_cast hnat
    rw [div_le_iff₀ hTpos]
    have hmul : ((1 / 4 : ℝ) + 1 / (T : ℝ)) * (T : ℝ) = (T : ℝ) / 4 + 1 := by
      field_simp [hTpos.ne']
    linarith

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 1 (`thm:dep_miss`):
on the 4-query acyclic dependency DAG `fourQueryTopicDAG` with periodic stream `fourQueryStream`,
the limiting query frequencies are uniform `1 / 4`, the unavoidable long-run miss-probability
increases converge to `3 / 4` (for context anchor `0`), `1 / 4` (for intermediate anchor `1`), and
`0` (for leaf `2`), matching `depMass` and exhibiting strict monotonicity `1 / 4 < 3 / 4`. -/
theorem thm_dep_miss_nonvacuity_witness :
    Relation.Acyclic fourQueryTopicDAG.Adj ∧
      (∀ j : Fin 4,
        Tendsto (fun T ↦ horizonFreqRate fourQueryStream T j) atTop (𝓝 (1 / 4 : ℝ))) ∧
      Tendsto (fun T ↦ unavoidableMissRate fourQueryTopicDAG fourQueryStream T 0)
        atTop (𝓝 (3 / 4 : ℝ)) ∧
      Tendsto (fun T ↦ unavoidableMissRate fourQueryTopicDAG fourQueryStream T 1)
        atTop (𝓝 (1 / 4 : ℝ)) ∧
      Tendsto (fun T ↦ unavoidableMissRate fourQueryTopicDAG fourQueryStream T 2)
        atTop (𝓝 (0 : ℝ)) := by
  have htr : IsTimeRespecting (fun v : Fin 4 ↦ v.val) fourQueryTopicDAG := by
    rw [isTimeRespecting_iff]
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp [fourQueryTopicDAG] at huv ⊢
  have hfreq :
      ∀ j : Fin 4, Tendsto (fun T ↦ horizonFreqRate fourQueryStream T j) atTop (𝓝 (1 / 4 : ℝ)) :=
    tendsto_horizonFreqRate_fourQueryStream
  have hdep0 : depMass fourQueryTopicDAG (fun _ ↦ (1 / 4 : ℝ)) 0 = 3 / 4 := by
    rw [depMass_eq_sum]
    have hset : dependents fourQueryTopicDAG 0 = {1, 2, 3} := by
      ext v
      rw [mem_dependents]
      fin_cases v <;> simp [fourQueryTopicDAG]
    rw [hset]
    norm_num
  have hdep1 : depMass fourQueryTopicDAG (fun _ ↦ (1 / 4 : ℝ)) 1 = 1 / 4 := by
    rw [depMass_eq_sum]
    have hset : dependents fourQueryTopicDAG 1 = {3} := by
      ext v
      rw [mem_dependents]
      fin_cases v <;> simp [fourQueryTopicDAG]
    rw [hset]
    norm_num
  have hdep2 : depMass fourQueryTopicDAG (fun _ ↦ (1 / 4 : ℝ)) 2 = 0 := by
    rw [depMass_eq_sum]
    have hset : dependents fourQueryTopicDAG 2 = ∅ := by
      ext v
      rw [mem_dependents]
      fin_cases v <;> simp [fourQueryTopicDAG]
    rw [hset]
    norm_num
  refine ⟨htr.acyclic, hfreq, ?_, ?_, ?_⟩
  · simpa only [hdep0] using tendsto_unavoidableMissRate_depMass fourQueryTopicDAG hfreq 0
  · simpa only [hdep1] using tendsto_unavoidableMissRate_depMass fourQueryTopicDAG hfreq 1
  · simpa only [hdep2] using tendsto_unavoidableMissRate_depMass fourQueryTopicDAG hfreq 2

end Witness

end Papers.arxiv_2602_21547
