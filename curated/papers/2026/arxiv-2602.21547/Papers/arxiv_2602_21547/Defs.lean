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

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Relation-Aware Cache Replacement (RAC)

Formalizes the workload abstractions, relation-aware scoring signals, and cache-hit metrics from
Sections 2, 3, and 4 of Yuchong Wu et al., *"RAC: Relation-Aware Cache Replacement for Large
Language Models"* (`arXiv:2602.21547`, `main.tex`).

## Main definitions

- `episodeCollapse`, `episodeExpand` (`main.tex:465-469`): run-length collapse of a topic-label
  sequence into `(topic, episode length)` visits and its inverse expansion.
- `IsTimeRespecting` (`main.tex:472-474`): time-respecting intra-topic discourse dependency
  digraphs.
- `marginalQueryProb` (`main.tex:516-530`): topic-mixture marginal query probability
  `p(q) = ∑ s, π_s p(q | s)`.
- `topicHitTimes`, `topicalPrevalence` (`def:tp`, `main.tex:581-588`): Definition 1, exponentially
  decayed topical prevalence `TP_t(s) = ∑_{i ∈ H_t(s)} (1/2)^{α(t - i)}`.
- `dependents`, `depMass`, `tsi` (`def:tsi`, `main.tex:653-663`): Definition 2, downstream
  dependency mass `dep(q)` and Topic Structural Importance `TSI(q) = freq(q) + λ · dep(q)`.
- `relationValue` (Eq. (1), `main.tex:543-545`): unified relation-aware cache value
  `Value(q) = TP(Z(q)) · TSI(q)`.
- `semanticHit`, `hitCount`, `hitRatio`, `normalizedHitRatio` (`main.tex:483, 958-965`):
  threshold-based semantic hit criterion and normalized hit ratio `HR_norm = HR_algo / HR_full`.

## Main results

- `episodeExpand_episodeCollapse`, `episodeCollapse_pos`, `episodeCollapse_adj_ne`,
  `episodeCollapse_paper_example`: correctness of episode run-length collapse.
- `IsTimeRespecting.acyclic`: every time-respecting dependency digraph is acyclic.
- `marginalQueryProb_split_inTopic`, `sum_marginalQueryProb_eq_one`: in-topic decomposition and
  normalization of the topic mixture.
- `topicalPrevalence_succ`, `topicalPrevalence_zero_decay`, `topicalPrevalence_antitone_decay`,
  `topicalPrevalence_lt_geom_bound`: algebraic, monotonicity, and boundedness properties of `TP`.
- `relationValue_le_iff_of_same_topic`: within any active topic, `Value` preserves the `TSI`
  ordering.
- `hitCount_le_fullCache`, `normalizedHitRatio_le_one`: infinite-cache upper bound on hit ratio.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_21547

/-! ### 1. Topic Episodes and Run-Length Collapse (`main.tex:460-470`) -/

section Episodes

/-- Expand an episode-level sequence of `(topic, length)` pairs back into a flat topic-label
sequence. -/
def episodeExpand {S : Type*} : List (S × ℕ) → List S
  | [] => []
  | (s, n) :: tail => List.replicate n s ++ episodeExpand tail

/-- Expanding the empty episode list yields the empty topic sequence. -/
@[simp]
theorem episodeExpand_nil {S : Type*} : episodeExpand ([] : List (S × ℕ)) = [] := by rfl

/-- Expanding a cons episode repeats the topic label by its sojourn length. -/
@[simp]
theorem episodeExpand_cons {S : Type*} (s : S) (n : ℕ) (tail : List (S × ℕ)) :
    episodeExpand ((s, n) :: tail) = List.replicate n s ++ episodeExpand tail := by rfl

variable {S : Type*} [DecidableEq S]

/-- Collapse a sequence of topic labels into its episode-level sequence of `(topic, length)`
pairs (`main.tex:465-469`), merging maximal contiguous runs of identical topics. -/
def episodeCollapse : List S → List (S × ℕ)
  | [] => []
  | s :: rest =>
    match episodeCollapse rest with
    | (s', n) :: tail => if s = s' then (s', n + 1) :: tail else (s, 1) :: (s', n) :: tail
    | [] => [(s, 1)]

/-- Collapsing the empty topic sequence yields the empty episode list. -/
@[simp]
theorem episodeCollapse_nil : episodeCollapse ([] : List S) = [] := by rfl

/-- Every episode produced by `episodeCollapse` has positive sojourn length. -/
theorem episodeCollapse_pos :
    ∀ (zs : List S) (ep : S × ℕ), ep ∈ episodeCollapse zs → 0 < ep.2
  | [], _, h => by cases h
  | s :: rest, ep, h => by
    have ih := episodeCollapse_pos rest
    cases hrec : episodeCollapse rest with
    | nil =>
      simp only [episodeCollapse, hrec, List.mem_singleton] at h
      subst h
      exact Nat.zero_lt_one
    | cons hd tl =>
      rcases hd with ⟨s', n⟩
      simp only [episodeCollapse, hrec] at h
      by_cases hs : s = s'
      · simp only [hs, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | hmem
        · exact Nat.succ_pos n
        · exact ih ep (hrec ▸ List.mem_cons_of_mem _ hmem)
      · simp only [hs, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | hmem
        · exact Nat.zero_lt_one
        · exact ih ep (hrec ▸ List.mem_cons.mpr hmem)

/-- Consecutive episodes in `episodeCollapse zs` belong to distinct topics (transitions occur only
at episode boundaries, `main.tex:467`). -/
theorem episodeCollapse_adj_ne :
    ∀ zs : List S, (episodeCollapse zs).IsChain (fun a b ↦ a.1 ≠ b.1)
  | [] => List.IsChain.nil
  | s :: rest => by
    have ih := episodeCollapse_adj_ne rest
    cases hrec : episodeCollapse rest with
    | nil =>
      simp only [episodeCollapse, hrec]
      exact List.isChain_singleton _
    | cons hd tl =>
      rcases hd with ⟨s', n⟩
      rw [hrec] at ih
      simp only [episodeCollapse, hrec]
      by_cases hs : s = s'
      · simp only [hs, ↓reduceIte]
        cases ih with
        | singleton => exact List.isChain_singleton _
        | cons_cons hrel htail => exact List.IsChain.cons_cons hrel htail
      · simp only [hs, ↓reduceIte]
        exact List.IsChain.cons_cons hs ih

/-- Expanding the collapsed episode sequence recovers the original topic-label sequence. -/
theorem episodeExpand_episodeCollapse :
    ∀ zs : List S, episodeExpand (episodeCollapse zs) = zs
  | [] => rfl
  | s :: rest => by
    have ih := episodeExpand_episodeCollapse rest
    cases hrec : episodeCollapse rest with
    | nil =>
      rw [hrec, episodeExpand_nil] at ih
      simp only [episodeCollapse, hrec, episodeExpand_cons, episodeExpand_nil,
        List.replicate_one, List.append_nil]
      exact congrArg (s :: ·) ih
    | cons hd tl =>
      rcases hd with ⟨s', n⟩
      rw [hrec] at ih
      simp only [episodeCollapse, hrec]
      by_cases hs : s = s'
      · simp only [hs, ↓reduceIte, episodeExpand_cons, List.replicate_succ, List.cons_append]
        exact congrArg (s' :: ·) ih
      · simp only [hs, ↓reduceIte, episodeExpand_cons, List.replicate_one, List.singleton_append]
        exact congrArg (s :: ·) ih

/-- The sum of episode lengths equals the length of the underlying topic-label sequence. -/
theorem sum_episodeCollapse_lengths (zs : List S) :
    ((episodeCollapse zs).map Prod.snd).sum = zs.length := by
  have hlen : ∀ eps : List (S × ℕ), (episodeExpand eps).length = (eps.map Prod.snd).sum := by
    intro eps
    induction eps with
    | nil => rfl
    | cons ep tl ih =>
      rcases ep with ⟨s, n⟩
      simp only [episodeExpand_cons, List.length_append, List.length_replicate,
        List.map_cons, List.sum_cons, ih]
  rw [← hlen, episodeExpand_episodeCollapse]

/-- Concrete verification of the paper's episode-collapse example (`main.tex:465`):
`{A, A, B, B, B, A}` collapses to `(A, 2) -> (B, 3) -> (A, 1)`. -/
theorem episodeCollapse_paper_example :
    episodeCollapse ([0, 0, 1, 1, 1, 0] : List (Fin 2)) = [(0, 2), (1, 3), (0, 1)] := by
  rfl

end Episodes

/-! ### 2. Time-Respecting Intra-Topic Dependency DAGs (`main.tex:472-474`) -/

section DependencyDAG

/-- A directed graph `E` on queries with arrival timestamps `time` is *time-respecting* if every
dependency link `(u, v) ∈ E` satisfies `time u < time v` (`main.tex:473`). -/
def IsTimeRespecting {V : Type*} (time : V → ℕ) (E : Digraph V) : Prop :=
  ∀ ⦃u v : V⦄, E.Adj u v → time u < time v

/-- Characterization of `IsTimeRespecting`. -/
theorem isTimeRespecting_iff {V : Type*} {time : V → ℕ} {E : Digraph V} :
    IsTimeRespecting time E ↔ ∀ ⦃u v : V⦄, E.Adj u v → time u < time v := Iff.rfl

/-- Along any nonempty directed path in a time-respecting dependency digraph, timestamps strictly
increase. -/
theorem IsTimeRespecting.transGen_lt {V : Type*} {time : V → ℕ} {E : Digraph V}
    (hE : IsTimeRespecting time E) {u v : V} (hpath : Relation.TransGen E.Adj u v) :
    time u < time v := by
  induction hpath with
  | single huv => exact hE huv
  | tail _ hvw ih => exact lt_trans ih (hE hvw)

/-- Every time-respecting intra-topic dependency digraph is acyclic (`Relation.Acyclic`), i.e., a
directed acyclic graph (`main.tex:473-474`). -/
theorem IsTimeRespecting.acyclic {V : Type*} {time : V → ℕ} {E : Digraph V}
    (hE : IsTimeRespecting time E) : Relation.Acyclic E.Adj :=
  ⟨fun _ hcycle ↦ lt_irrefl _ (hE.transGen_lt hcycle)⟩

/-- A time-respecting dependency digraph has no self-loops. -/
theorem IsTimeRespecting.irrefl {V : Type*} {time : V → ℕ} {E : Digraph V}
    (hE : IsTimeRespecting time E) (v : V) : ¬ E.Adj v v :=
  fun hvv ↦ lt_irrefl _ (hE hvv)

end DependencyDAG

/-! ### 3. Topic Occupancy Mixture (`main.tex:515-531`) -/

section TopicMixture

/-- Marginal query probability `p(q) = ∑ s, π_s · p(q | s)` under topic occupancy probabilities
`occ` and conditional query probabilities `cond` (`main.tex:518-520`). -/
def marginalQueryProb {S Q : Type*} [Fintype S] (occ : S → ℝ) (cond : S → Q → ℝ) (q : Q) : ℝ :=
  ∑ s : S, occ s * cond s q

/-- Isolating the realized topic label `z` splits the marginal query probability into the in-topic
component `π_z p(q | z)` plus the off-topic sum `∑_{s ≠ z} π_s p(q | s)` (`main.tex:523-530`). -/
theorem marginalQueryProb_split_inTopic {S Q : Type*} [Fintype S] [DecidableEq S]
    (occ : S → ℝ) (cond : S → Q → ℝ) (z : S) (q : Q) :
    marginalQueryProb occ cond q =
      occ z * cond z q + ∑ s ∈ Finset.univ.erase z, occ s * cond s q := by
  unfold marginalQueryProb
  exact (Finset.add_sum_erase Finset.univ (fun s ↦ occ s * cond s q) (Finset.mem_univ z)).symm

/-- Nonnegativity of the marginal query probability when occupancy and conditional probabilities are
nonnegative. -/
theorem marginalQueryProb_nonneg {S Q : Type*} [Fintype S] {occ : S → ℝ} {cond : S → Q → ℝ}
    (hocc : ∀ s, 0 ≤ occ s) (hcond : ∀ s q, 0 ≤ cond s q) (q : Q) :
    0 ≤ marginalQueryProb occ cond q :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (hocc s) (hcond s q)

/-- The in-topic term `π_z p(q | z)` is a lower bound on the marginal probability `p(q)`. -/
theorem inTopic_le_marginalQueryProb {S Q : Type*} [Fintype S]
    {occ : S → ℝ} {cond : S → Q → ℝ} (hocc : ∀ s, 0 ≤ occ s) (hcond : ∀ s q, 0 ≤ cond s q)
    (z : S) (q : Q) :
    occ z * cond z q ≤ marginalQueryProb occ cond q := by
  classical
  rw [marginalQueryProb_split_inTopic occ cond z q]
  have hoff : 0 ≤ ∑ s ∈ Finset.univ.erase z, occ s * cond s q :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hocc s) (hcond s q)
  linarith

/-- If `occ` is a probability distribution over topics and each `cond s` is a probability
distribution over finite queries `Q`, then `marginalQueryProb occ cond` sums to `1`. -/
theorem sum_marginalQueryProb_eq_one {S Q : Type*} [Fintype S] [Fintype Q]
    {occ : S → ℝ} {cond : S → Q → ℝ}
    (hocc : ∑ s : S, occ s = 1) (hcond : ∀ s : S, ∑ q : Q, cond s q = 1) :
    ∑ q : Q, marginalQueryProb occ cond q = 1 := by
  unfold marginalQueryProb
  rw [Finset.sum_comm]
  calc
    ∑ s : S, ∑ q : Q, occ s * cond s q
        = ∑ s : S, occ s * ∑ q : Q, cond s q :=
          Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ s : S, occ s :=
          Finset.sum_congr rfl fun s _ ↦ by rw [hcond s, mul_one]
    _ = 1 := hocc

end TopicMixture

/-! ### 4. Definition 1: Topical Prevalence (`def:tp`, `main.tex:581-588`) -/

section TopicalPrevalence

variable {S : Type*} [DecidableEq S]

/-- Hit times `H_t(s) = {i ∈ {1, ..., t} : Z_i = s}` of topic `s` up to time `t`
(`def:tp`, `main.tex:583`). Time steps are 1-indexed (`t = 1, 2, ...`, `main.tex:461`), with
`t = 0` representing the initial empty history. -/
def topicHitTimes (Z : ℕ → S) (t : ℕ) (s : S) : Finset ℕ :=
  (Finset.Icc 1 t).filter (fun i ↦ Z i = s)

/-- Membership characterization for `topicHitTimes`. -/
theorem mem_topicHitTimes {Z : ℕ → S} {t i : ℕ} {s : S} :
    i ∈ topicHitTimes Z t s ↔ 1 ≤ i ∧ i ≤ t ∧ Z i = s := by
  simp only [topicHitTimes, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- At time `0` (before the first request), every topic has an empty hit-time set. -/
@[simp]
theorem topicHitTimes_zero (Z : ℕ → S) (s : S) : topicHitTimes Z 0 s = ∅ := by
  ext i
  simp only [mem_topicHitTimes, Finset.notMem_empty, iff_false]
  omega

/-- One-step update of the hit-time set `H_{t+1}(s)` from `H_t(s)`. -/
theorem topicHitTimes_succ (Z : ℕ → S) (t : ℕ) (s : S) :
    topicHitTimes Z (t + 1) s =
      if Z (t + 1) = s then insert (t + 1) (topicHitTimes Z t s) else topicHitTimes Z t s := by
  ext i
  split_ifs with hhit
  · simp only [mem_topicHitTimes, Finset.mem_insert]
    constructor
    · rintro ⟨h1, hle, hZ⟩
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, Nat.lt_succ_iff.mp hlt, hZ⟩
    · rintro (rfl | ⟨h1, hle, hZ⟩)
      · exact ⟨Nat.succ_pos t, le_rfl, hhit⟩
      · exact ⟨h1, Nat.le_succ_of_le hle, hZ⟩
  · simp only [mem_topicHitTimes]
    constructor
    · rintro ⟨h1, hle, hZ⟩
      refine ⟨h1, ?_, hZ⟩
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact absurd hZ hhit
      · exact Nat.lt_succ_iff.mp hlt
    · rintro ⟨h1, hle, hZ⟩
      exact ⟨h1, Nat.le_succ_of_le hle, hZ⟩

/-- Every element of `topicHitTimes Z t s` is at most `t`, so `t + 1` is never already present. -/
theorem succ_notMem_topicHitTimes (Z : ℕ → S) (t : ℕ) (s : S) :
    t + 1 ∉ topicHitTimes Z t s := by
  intro h
  have hle : t + 1 ≤ t := (mem_topicHitTimes.mp h).2.1
  omega

/-- **Definition 1** (`def:tp`, `main.tex:581-588`): Topical Prevalence of topic `s` at time `t`
with decay coefficient `α ≥ 0`:
`TP_t(s) = ∑_{i ∈ H_t(s)} (1 / 2) ^ (α * (t - i))`. -/
noncomputable def topicalPrevalence (Z : ℕ → S) (α : ℝ) (t : ℕ) (s : S) : ℝ :=
  ∑ i ∈ topicHitTimes Z t s, ((1 / 2 : ℝ) ^ (α * ((t : ℝ) - (i : ℝ))))

/-- At time `0`, topical prevalence vanishes for every topic. -/
@[simp]
theorem topicalPrevalence_zero (Z : ℕ → S) (α : ℝ) (s : S) :
    topicalPrevalence Z α 0 s = 0 := by
  simp [topicalPrevalence]

/-- Topical prevalence is always nonnegative. -/
theorem topicalPrevalence_nonneg (Z : ℕ → S) (α : ℝ) (t : ℕ) (s : S) :
    0 ≤ topicalPrevalence Z α t s :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _

/-- When `α = 0` (no exponential decay), `TP_t(s)` equals the raw hit count `|H_t(s)|`. -/
theorem topicalPrevalence_zero_decay (Z : ℕ → S) (t : ℕ) (s : S) :
    topicalPrevalence Z 0 t s = ((topicHitTimes Z t s).card : ℝ) := by
  simp [topicalPrevalence]

/-- For `α ≥ 0`, every summand is at most `1`, so `TP_t(s) ≤ |H_t(s)|`. -/
theorem topicalPrevalence_le_card_hitTimes (Z : ℕ → S) {α : ℝ} (hα : 0 ≤ α) (t : ℕ) (s : S) :
    topicalPrevalence Z α t s ≤ ((topicHitTimes Z t s).card : ℝ) := by
  unfold topicalPrevalence
  calc
    ∑ i ∈ topicHitTimes Z t s, ((1 / 2 : ℝ) ^ (α * ((t : ℝ) - (i : ℝ))))
        ≤ ∑ _i ∈ topicHitTimes Z t s, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hle : (i : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (mem_topicHitTimes.mp hi).2.1
          have hexp : 0 ≤ α * ((t : ℝ) - (i : ℝ)) := mul_nonneg hα (sub_nonneg.mpr hle)
          exact Real.rpow_le_one (by norm_num) (by norm_num) hexp
    _ = ((topicHitTimes Z t s).card : ℝ) := by simp

/-- Increasing the decay coefficient `α` monotonically decreases `TP_t(s)` (stronger discounting
of older hits). -/
theorem topicalPrevalence_antitone_decay (Z : ℕ → S) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (t : ℕ) (s : S) :
    topicalPrevalence Z α₂ t s ≤ topicalPrevalence Z α₁ t s := by
  unfold topicalPrevalence
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hle : (i : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (mem_topicHitTimes.mp hi).2.1
  have hexp : α₁ * ((t : ℝ) - (i : ℝ)) ≤ α₂ * ((t : ℝ) - (i : ℝ)) :=
    mul_le_mul_of_nonneg_right hα (sub_nonneg.mpr hle)
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp

/-- Whenever topic `s` has been hit at least once up to time `t`, `TP_t(s) > 0`. -/
theorem topicalPrevalence_pos_of_mem {Z : ℕ → S} {α : ℝ} {t i : ℕ} {s : S}
    (hi : i ∈ topicHitTimes Z t s) :
    0 < topicalPrevalence Z α t s := by
  unfold topicalPrevalence
  have hterm : 0 < ((1 / 2 : ℝ) ^ (α * ((t : ℝ) - (i : ℝ)))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hle :
      (1 / 2 : ℝ) ^ (α * ((t : ℝ) - (i : ℝ))) ≤
        ∑ j ∈ topicHitTimes Z t s, ((1 / 2 : ℝ) ^ (α * ((t : ℝ) - (j : ℝ)))) :=
    Finset.single_le_sum
      (f := fun j : ℕ ↦ (1 / 2 : ℝ) ^ (α * ((t : ℝ) - (j : ℝ))))
      (fun j _ ↦ Real.rpow_nonneg (by positivity) _) hi
  exact lt_of_lt_of_le hterm hle

/-- One-step recurrence for Topical Prevalence: advancing time by 1 multiplies `TP` by `(1/2)^α`
and adds `1` if and only if topic `s` is hit at step `t + 1`. -/
theorem topicalPrevalence_succ (Z : ℕ → S) (α : ℝ) (t : ℕ) (s : S) :
    topicalPrevalence Z α (t + 1) s =
      (1 / 2 : ℝ) ^ α * topicalPrevalence Z α t s + if Z (t + 1) = s then 1 else 0 := by
  unfold topicalPrevalence
  have hscale :
      ∑ i ∈ topicHitTimes Z t s, ((1 / 2 : ℝ) ^ (α * (((t + 1 : ℕ) : ℝ) - (i : ℝ)))) =
        (1 / 2 : ℝ) ^ α * ∑ i ∈ topicHitTimes Z t s, ((1 / 2 : ℝ) ^ (α * ((t : ℝ) - (i : ℝ)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : α * (((t + 1 : ℕ) : ℝ) - (i : ℝ)) = α + α * ((t : ℝ) - (i : ℝ)) := by
      push_cast
      ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [topicHitTimes_succ]
  split_ifs with hhit
  · rw [Finset.sum_insert (succ_notMem_topicHitTimes Z t s), sub_self, mul_zero,
      Real.rpow_zero, hscale, add_comm]
  · rw [hscale, add_zero]

/-- For positive decay `α > 0`, `TP_t(s)` is uniformly bounded by the geometric series ceiling
`(1 - (1 / 2) ^ α)⁻¹` for all times `t`. -/
theorem topicalPrevalence_lt_geom_bound (Z : ℕ → S) {α : ℝ} (hα : 0 < α) (t : ℕ) (s : S) :
    topicalPrevalence Z α t s < (1 - (1 / 2 : ℝ) ^ α)⁻¹ := by
  set r : ℝ := (1 / 2 : ℝ) ^ α
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) α
  have hr_lt : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  induction t with
  | zero =>
    rw [topicalPrevalence_zero]
    exact inv_pos.mpr h1mr_pos
  | succ t ih =>
    rw [topicalPrevalence_succ]
    have hind : (if Z (t + 1) = s then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hmul : r * topicalPrevalence Z α t s < r * (1 - r)⁻¹ :=
      mul_lt_mul_of_pos_left ih hr_pos
    have hid : r * (1 - r)⁻¹ + 1 = (1 - r)⁻¹ := by
      field_simp [h1mr_pos.ne']
      ring
    linarith

end TopicalPrevalence

/-! ### 5. Definition 2: Topic Structural Importance & Value (`def:tsi`, Eq. (1)) -/

section StructuralImportance

variable {Q : Type*} [Fintype Q]

/-- The set of one-hop downstream dependents `N(q) = {q' : (q, q') ∈ E}` of an anchor query `q`
(`main.tex:661, 1201`). -/
def dependents (E : Digraph Q) [DecidableRel E.Adj] (q : Q) : Finset Q :=
  Finset.univ.filter (fun j ↦ E.Adj q j)

/-- A query `j` belongs to `dependents E q` iff `(q, j)` is a dependency link in `E`. -/
@[simp]
theorem mem_dependents (E : Digraph Q) [DecidableRel E.Adj] {q j : Q} :
    j ∈ dependents E q ↔ E.Adj q j := by
  simp [dependents]

/-- **Definition 2** (`def:tsi`, `main.tex:660-662`): downstream hit/request mass
`dep(q) = ∑_{(q, q') ∈ E} freq(q')` induced by intra-topic dependency links `E`. -/
def depMass (E : Digraph Q) [DecidableRel E.Adj] (freq : Q → ℝ) (q : Q) : ℝ :=
  ∑ j ∈ dependents E q, freq j

/-- Expansion of `depMass` as a sum over one-hop dependents `dependents E q`. -/
theorem depMass_eq_sum (E : Digraph Q) [DecidableRel E.Adj] (freq : Q → ℝ) (q : Q) :
    depMass E freq q = ∑ j ∈ dependents E q, freq j := by rfl

/-- **Definition 2** (`def:tsi`, `main.tex:653-663`): Topic Structural Importance
`TSI(q) = freq(q) + λ · dep(q)`. -/
def tsi (E : Digraph Q) [DecidableRel E.Adj] (freq : Q → ℝ) (lam : ℝ) (q : Q) : ℝ :=
  freq q + lam * depMass E freq q

/-- Expansion of `tsi` as `freq q + lam * depMass E freq q`. -/
theorem tsi_eq_add_mul (E : Digraph Q) [DecidableRel E.Adj] (freq : Q → ℝ) (lam : ℝ) (q : Q) :
    tsi E freq lam q = freq q + lam * depMass E freq q := by rfl

/-- Downstream dependency mass is nonnegative whenever query frequencies are nonnegative. -/
theorem depMass_nonneg (E : Digraph Q) [DecidableRel E.Adj] {freq : Q → ℝ}
    (hfreq : ∀ j, 0 ≤ freq j) (q : Q) :
    0 ≤ depMass E freq q :=
  Finset.sum_nonneg fun j _ ↦ hfreq j

/-- Downstream dependency mass is monotone in the frequency vector. -/
theorem depMass_mono_freq (E : Digraph Q) [DecidableRel E.Adj] {f₁ f₂ : Q → ℝ}
    (hf : ∀ j, f₁ j ≤ f₂ j) (q : Q) :
    depMass E f₁ q ≤ depMass E f₂ q :=
  Finset.sum_le_sum fun j _ ↦ hf j

/-- Adding dependency links increases downstream dependency mass under nonnegative frequencies. -/
theorem depMass_mono_digraph {E₁ E₂ : Digraph Q} [DecidableRel E₁.Adj] [DecidableRel E₂.Adj]
    (hE : E₁ ≤ E₂) {freq : Q → ℝ} (hfreq : ∀ j, 0 ≤ freq j) (q : Q) :
    depMass E₁ freq q ≤ depMass E₂ freq q := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ hfreq j
  intro j hj
  rw [mem_dependents] at hj ⊢
  exact hE hj

/-- Downstream dependency mass scales homogeneously in the frequency vector. -/
theorem depMass_smul (E : Digraph Q) [DecidableRel E.Adj] (c : ℝ) (freq : Q → ℝ) (q : Q) :
    depMass E (fun j ↦ c * freq j) q = c * depMass E freq q := by
  unfold depMass
  rw [Finset.mul_sum]

/-- Downstream dependency mass is additive in the frequency vector. -/
theorem depMass_add (E : Digraph Q) [DecidableRel E.Adj] (f₁ f₂ : Q → ℝ) (q : Q) :
    depMass E (fun j ↦ f₁ j + f₂ j) q = depMass E f₁ q + depMass E f₂ q := by
  unfold depMass
  rw [Finset.sum_add_distrib]

/-- `TSI(q)` is nonnegative whenever query frequencies and weight `λ` are nonnegative. -/
theorem tsi_nonneg (E : Digraph Q) [DecidableRel E.Adj] {freq : Q → ℝ}
    (hfreq : ∀ j, 0 ≤ freq j) {lam : ℝ} (hlam : 0 ≤ lam) (q : Q) :
    0 ≤ tsi E freq lam q :=
  add_nonneg (hfreq q) (mul_nonneg hlam (depMass_nonneg E hfreq q))

/-- When `λ = 0`, `TSI(q)` reduces to raw frequency `freq(q)`. -/
@[simp]
theorem tsi_zero_weight (E : Digraph Q) [DecidableRel E.Adj] (freq : Q → ℝ) (q : Q) :
    tsi E freq 0 q = freq q := by
  simp [tsi]

/-- `TSI(q)` is monotone in the structural weight parameter `λ` under nonnegative frequencies. -/
theorem tsi_mono_lam (E : Digraph Q) [DecidableRel E.Adj] {freq : Q → ℝ}
    (hfreq : ∀ j, 0 ≤ freq j) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (q : Q) :
    tsi E freq lam₁ q ≤ tsi E freq lam₂ q := by
  unfold tsi
  gcongr
  exact depMass_nonneg E hfreq q

/-- `TSI` is monotone in both direct frequency and downstream dependency mass when `λ ≥ 0`. -/
theorem tsi_le_of_le_freq_le_dep (E : Digraph Q) [DecidableRel E.Adj] {freq : Q → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) {q₁ q₂ : Q}
    (hfreq : freq q₁ ≤ freq q₂) (hdep : depMass E freq q₁ ≤ depMass E freq q₂) :
    tsi E freq lam q₁ ≤ tsi E freq lam q₂ := by
  unfold tsi
  gcongr

end StructuralImportance

section RelationValue

/-- Equation (1) (`main.tex:543-545`): unified relation-aware cache value
`Value(q) = TP(Z(q)) · TSI(q)`. -/
def relationValue {S Q : Type*} (tp : S → ℝ) (tsiScore : Q → ℝ) (topicOf : Q → S) (q : Q) : ℝ :=
  tp (topicOf q) * tsiScore q

/-- Product formula for `relationValue`. -/
theorem relationValue_eq {S Q : Type*} (tp : S → ℝ) (tsiScore : Q → ℝ) (topicOf : Q → S) (q : Q) :
    relationValue tp tsiScore topicOf q = tp (topicOf q) * tsiScore q := by rfl

/-- The relation-aware value is nonnegative when both `TP` and `TSI` are nonnegative. -/
theorem relationValue_nonneg {S Q : Type*} {tp : S → ℝ} {tsiScore : Q → ℝ}
    (htp : ∀ s, 0 ≤ tp s) (htsi : ∀ q, 0 ≤ tsiScore q) (topicOf : Q → S) (q : Q) :
    0 ≤ relationValue tp tsiScore topicOf q :=
  mul_nonneg (htp (topicOf q)) (htsi q)

/-- Within the same active topic (`TP(s) > 0`), `Value(q) = TP(s) · TSI(q)` preserves the exact
ordering induced by `TSI(q)` (`main.tex:543-545`). -/
theorem relationValue_le_iff_of_same_topic {S Q : Type*} {tp : S → ℝ} {tsiScore : Q → ℝ}
    {topicOf : Q → S} {q₁ q₂ : Q}
    (htopic : topicOf q₁ = topicOf q₂) (htp : 0 < tp (topicOf q₁)) :
    relationValue tp tsiScore topicOf q₁ ≤ relationValue tp tsiScore topicOf q₂ ↔
      tsiScore q₁ ≤ tsiScore q₂ := by
  unfold relationValue
  rw [← htopic]
  exact mul_le_mul_iff_right₀ htp

end RelationValue

/-! ### 6. Semantic Hit Criterion and Normalized Hit Ratio (`main.tex:476-494, 958-965`) -/

section CacheMetrics

/-- Semantic equivalence cache hit criterion (`main.tex:483`): query `q` hits on resident cache
`C` if there exists an entry `e ∈ C` with `sim q e ≥ τ`. -/
def semanticHit {Q : Type*} (sim : Q → Q → ℝ) (τ : ℝ) (cache : Finset Q) (q : Q) : Prop :=
  ∃ e ∈ cache, τ ≤ sim q e

/-- Characterization of `semanticHit`. -/
theorem semanticHit_iff {Q : Type*} {sim : Q → Q → ℝ} {τ : ℝ} {cache : Finset Q} {q : Q} :
    semanticHit sim τ cache q ↔ ∃ e ∈ cache, τ ≤ sim q e := Iff.rfl

/-- Semantic hits are monotone with respect to cache inclusion. -/
theorem semanticHit_mono {Q : Type*} (sim : Q → Q → ℝ) (τ : ℝ) {c₁ c₂ : Finset Q}
    (hsub : c₁ ⊆ c₂) {q : Q} (hhit : semanticHit sim τ c₁ q) :
    semanticHit sim τ c₂ q :=
  let ⟨e, he, hsim⟩ := hhit
  ⟨e, hsub he, hsim⟩

/-- Total number of cache hits over 1-indexed request horizon `1, ..., T`. -/
def hitCount {Q : Type*} (isHit : Finset Q → Q → Prop) [∀ c q, Decidable (isHit c q)]
    (caches : ℕ → Finset Q) (req : ℕ → Q) (T : ℕ) : ℕ :=
  ((Finset.Icc 1 T).filter (fun t ↦ isHit (caches t) (req t))).card

/-- Hit ratio `HR(T) = hits(T) / T` over request horizon `1, ..., T`. -/
noncomputable def hitRatio {Q : Type*} (isHit : Finset Q → Q → Prop)
    [∀ c q, Decidable (isHit c q)] (caches : ℕ → Finset Q) (req : ℕ → Q) (T : ℕ) : ℝ :=
  (hitCount isHit caches req T : ℝ) / (T : ℝ)

/-- Normalized hit ratio `HR_norm = HR_algo / HR_full` (`main.tex:958-965`). -/
noncomputable def normalizedHitRatio (hrAlgo hrFull : ℝ) : ℝ :=
  hrAlgo / hrFull

/-- Any cache trajectory whose resident set at every step is a subset of the infinite-cache
trajectory achieves at most as many hits under any monotone hit predicate (`main.tex:960`). -/
theorem hitCount_le_fullCache {Q : Type*} {isHit : Finset Q → Q → Prop}
    [∀ c q, Decidable (isHit c q)]
    (hmono : ∀ ⦃c₁ c₂ q⦄, c₁ ⊆ c₂ → isHit c₁ q → isHit c₂ q)
    {caches fullCaches : ℕ → Finset Q} (hsub : ∀ t, caches t ⊆ fullCaches t)
    (req : ℕ → Q) (T : ℕ) :
    hitCount isHit caches req T ≤ hitCount isHit fullCaches req T := by
  unfold hitCount
  refine Finset.card_le_card fun t ht ↦ ?_
  simp only [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, hmono (hsub t) ht.2⟩

/-- Hit ratio lies in `[0, 1]`. -/
theorem hitRatio_le_one {Q : Type*} (isHit : Finset Q → Q → Prop)
    [∀ c q, Decidable (isHit c q)] (caches : ℕ → Finset Q) (req : ℕ → Q) (T : ℕ) :
    hitRatio isHit caches req T ≤ 1 := by
  unfold hitRatio hitCount
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hT)]
    have hcard :
        ((Finset.Icc 1 T).filter (fun t ↦ isHit (caches t) (req t))).card ≤
          (Finset.Icc 1 T).card :=
      Finset.card_filter_le _ _
    have hIcc : (Finset.Icc 1 T).card = T := by
      simp [Nat.card_Icc]
    exact_mod_cast hcard.trans_eq hIcc

/-- Under a monotone hit predicate and cache containment `caches t ⊆ fullCaches t`, the normalized
hit ratio satisfies `0 ≤ HR_norm ≤ 1` whenever the infinite-cache hit ratio is positive
(`main.tex:958-965`). -/
theorem normalizedHitRatio_le_one {Q : Type*} {isHit : Finset Q → Q → Prop}
    [∀ c q, Decidable (isHit c q)]
    (hmono : ∀ ⦃c₁ c₂ q⦄, c₁ ⊆ c₂ → isHit c₁ q → isHit c₂ q)
    {caches fullCaches : ℕ → Finset Q} (hsub : ∀ t, caches t ⊆ fullCaches t)
    (req : ℕ → Q) (T : ℕ)
    (hfull : 0 < hitRatio isHit fullCaches req T) :
    0 ≤ normalizedHitRatio (hitRatio isHit caches req T) (hitRatio isHit fullCaches req T) ∧
      normalizedHitRatio (hitRatio isHit caches req T) (hitRatio isHit fullCaches req T) ≤ 1 := by
  have halgo_nn : 0 ≤ hitRatio isHit caches req T :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hle : hitRatio isHit caches req T ≤ hitRatio isHit fullCaches req T := by
    unfold hitRatio
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hitCount_le_fullCache hmono hsub req T)) (Nat.cast_nonneg _)
  exact ⟨div_nonneg halgo_nn hfull.le, (div_le_one hfull).mpr hle⟩

end CacheMetrics

end Papers.arxiv_2602_21547
