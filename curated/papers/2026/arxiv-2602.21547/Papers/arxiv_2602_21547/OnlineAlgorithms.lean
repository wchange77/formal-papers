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

public import CslibFrontier.DataStructure.Paging.Basic
public import CslibFrontier.DataStructure.Paging.LRU
public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Papers.arxiv_2602_21547.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Maintenance Algorithms and Example 1 for RAC

Formalizes the online maintenance recurrences, algorithms, invariants, and motivating example
from Sections 1, 3, and Appendix B of Yuchong Wu et al., *"RAC: Relation-Aware Cache Replacement
for Large Language Models"* (`arXiv:2602.21547`, `main.tex`):

1. **Online Topical Prevalence Maintenance (Section 3.2, Algorithm 2 `alg:tp_mainflow`)**:
   closed-form decay identity between hits (`main.tex:596-601`), `O(1)` stateful update
   `TPOnlineState`, exact lazy-evaluation equivalence with Definition 1 (`def:tp`), and idle-time
   ranking invariance.
2. **Dependency Link Detection & Constant-Time `TSI` Update (Section 3.3, Algorithm 3
   `alg:tsi-update-lite`)**: link score `score(k, t) = (1 / (t - k)) · sim(q_k, q_t)`, branching
   and acyclicity of time-respecting one-parent links (via `Digraph.IsBranching` from
   `CslibFrontier`), and exact `O(1)` invariant maintenance for `dep` and `TSI`.
3. **Cache Eviction Loop & Representative Maintenance (Algorithm 1 `alg:tp_tsi_mainflow`,
   Algorithm 4 `alg:topic_retrieval`, Algorithm 5 `alg:topic_index_maint`, Appendix B)**:
   hard-capacity eviction preserving `|C| ≤ C`, gated Top-1 topic retrieval, within-topic
   verification equivalence, and anchor-based TSI-max representative maintenance with lazy
   refresh.
4. **Example 1 (`ex:core_branch_batch`, `main.tex:399-420`)**: formal comparison on
   `Cslib.DataStructure.Paging` (`CslibFrontier`) proving that at capacity `C = 6`, LRU incurs
   `24 / 24` misses (`0` hits) while an offline schedule retaining anchors `a_0` and `b_2`
   achieves the exact offline minimum of `22` misses (`2` hits).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_21547

/-! ### 1. Online `TP` Maintenance and Algorithm 2 (`main.tex:592-642`) -/

section OnlineTP

variable {S : Type*} [DecidableEq S]

/-- Closed-form decay identity between hits (`main.tex:596-601`): if topic `s` receives no hits
in `(t₀, t]`, then `TP_t(s) = (1/2)^{α(t - t₀)} · TP_{t₀}(s)`. -/
theorem topicalPrevalence_eq_decay_mul_of_no_hits (Z : ℕ → S) (α : ℝ) {t₀ t : ℕ}
    (hle : t₀ ≤ t) {s : S} (hno : ∀ i, t₀ < i → i ≤ t → Z i ≠ s) :
    topicalPrevalence Z α t s =
      (1 / 2 : ℝ) ^ (α * ((t : ℝ) - (t₀ : ℝ))) * topicalPrevalence Z α t₀ s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hno_prev : ∀ i, t₀ < i → i ≤ t₀ + d → Z i ≠ s :=
      fun i h1 h2 ↦ hno i h1 (Nat.le_succ_of_le h2)
    have hneq : Z (t₀ + d + 1) ≠ s := hno (t₀ + d + 1) (by omega) le_rfl
    have hstep := topicalPrevalence_succ Z α (t₀ + d) s
    simp only [hneq, ↓reduceIte, add_zero] at hstep
    rw [ih (Nat.le_add_right t₀ d) hno_prev] at hstep
    rw [← Nat.add_assoc, hstep, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 2
    push_cast
    ring

/-- Idle-time ranking invariance: if neither `s₁` nor `s₂` is hit during `(t₀, t]`, their relative
`TP` ordering is unchanged at time `t`. -/
theorem topicalPrevalence_le_iff_of_no_hits (Z : ℕ → S) (α : ℝ) {t₀ t : ℕ}
    (hle : t₀ ≤ t) {s₁ s₂ : S}
    (hno₁ : ∀ i, t₀ < i → i ≤ t → Z i ≠ s₁)
    (hno₂ : ∀ i, t₀ < i → i ≤ t → Z i ≠ s₂) :
    topicalPrevalence Z α t s₁ ≤ topicalPrevalence Z α t s₂ ↔
      topicalPrevalence Z α t₀ s₁ ≤ topicalPrevalence Z α t₀ s₂ := by
  rw [topicalPrevalence_eq_decay_mul_of_no_hits Z α hle hno₁,
    topicalPrevalence_eq_decay_mul_of_no_hits Z α hle hno₂]
  exact mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (by norm_num) _)

/-- Per-topic `O(1)` online state maintained by Algorithm 2 (`alg:tp_mainflow`, `main.tex:603-641`):
the most recent hit time `tLast s` (`0` if never hit) and stored value `tpLast s`. -/
@[ext]
structure TPOnlineState (S : Type*) where
  /-- Most recent hit time `t_last(s)`, with `0` denoting no prior hit. -/
  tLast : S → ℕ
  /-- Stored topical prevalence `TP_last(s)` immediately after time `t_last(s)`. -/
  tpLast : S → ℝ

/-- Initial empty online `TP` state before time step `1`. -/
def TPOnlineState.empty : TPOnlineState S where
  tLast := fun _ ↦ 0
  tpLast := fun _ ↦ 0

/-- Lazy on-demand evaluation of `TP_t(s)` from the cached state (`main.tex:598-601, 639`):
`(1/2)^{α(t - t_last(s))} · TP_last(s)`. -/
noncomputable def TPOnlineState.evalLazy (st : TPOnlineState S) (α : ℝ) (t : ℕ) (s : S) : ℝ :=
  (1 / 2 : ℝ) ^ (α * ((t : ℝ) - (st.tLast s : ℝ))) * st.tpLast s

/-- One-step `O(1)` update of Algorithm 2 (`main.tex:633-637`) upon routing time step `t` to topic
`z`: decays `tpLast z` from `tLast z` to `t`, adds `1`, and updates `tLast z ← t`. -/
noncomputable def TPOnlineState.step (st : TPOnlineState S) (α : ℝ) (t : ℕ) (z : S) :
    TPOnlineState S where
  tLast := fun s ↦ if s = z then t else st.tLast s
  tpLast := fun s ↦ if s = z then st.evalLazy α t z + 1 else st.tpLast s

/-- Running Algorithm 2 sequentially over time steps `1, ..., T`. -/
noncomputable def TPOnlineState.run (Z : ℕ → S) (α : ℝ) : ℕ → TPOnlineState S
  | 0 => TPOnlineState.empty
  | t + 1 => (TPOnlineState.run Z α t).step α (t + 1) (Z (t + 1))

/-- Full state invariant of Algorithm 2 after processing steps `1, ..., T`: for every topic `s`,
(1) `tLast s ≤ T`, (2) no hits to `s` occur in `(tLast s, T]`, (3) `tLast s = 0` iff `H_T(s) = ∅`
and otherwise `tLast s ∈ H_T(s)` (so `tLast s = max H_T(s)`), and (4) `tpLast s = TP_{tLast s}(s)`.
-/
theorem tpOnlineRun_invariant (Z : ℕ → S) (α : ℝ) (T : ℕ) (s : S) :
    let st := TPOnlineState.run Z α T
    st.tLast s ≤ T ∧
      (∀ i, st.tLast s < i → i ≤ T → Z i ≠ s) ∧
      (st.tLast s = 0 → topicHitTimes Z T s = ∅) ∧
      (st.tLast s ≠ 0 → st.tLast s ∈ topicHitTimes Z T s) ∧
      st.tpLast s = topicalPrevalence Z α (st.tLast s) s := by
  induction T with
  | zero =>
    refine ⟨le_rfl, fun i h1 h2 ↦ by omega, fun _ ↦ topicHitTimes_zero Z s,
      fun hne ↦ absurd rfl hne, ?_⟩
    simp [TPOnlineState.run, TPOnlineState.empty]
  | succ T ih =>
    rcases ih with ⟨hle, hno, hempty, hmem, htp⟩
    dsimp only [TPOnlineState.run, TPOnlineState.step]
    by_cases hhit : s = Z (T + 1)
    · subst hhit
      simp only [↓reduceIte]
      have hdecay :
          (TPOnlineState.run Z α T).evalLazy α (T + 1) (Z (T + 1)) =
            (1 / 2 : ℝ) ^ α * topicalPrevalence Z α T (Z (T + 1)) := by
        unfold TPOnlineState.evalLazy
        rw [htp, topicalPrevalence_eq_decay_mul_of_no_hits Z α hle hno,
          ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
        congr 2
        push_cast
        ring
      refine ⟨le_rfl, fun i h1 h2 ↦ by omega, fun h0 ↦ by omega, fun _ ↦ ?_, ?_⟩
      · exact mem_topicHitTimes.mpr ⟨Nat.succ_pos T, le_rfl, rfl⟩
      · rw [topicalPrevalence_succ, hdecay]
        simp
    · simp only [hhit, ↓reduceIte]
      have hneq : Z (T + 1) ≠ s := Ne.symm hhit
      refine ⟨Nat.le_succ_of_le hle, ?_, ?_, ?_, htp⟩
      · intro i h1 h2
        rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
        · exact hneq
        · exact hno i h1 (Nat.lt_succ_iff.mp hlt)
      · intro h0
        rw [topicHitTimes_succ]
        simp only [hneq, ↓reduceIte]
        exact hempty h0
      · intro hne
        rw [topicHitTimes_succ]
        simp only [hneq, ↓reduceIte]
        exact hmem hne

/-- Exactness of Algorithm 2 (`alg:tp_mainflow`, `main.tex:596-605, 639`): lazy evaluation from the
`O(1)` online state reproduces Definition 1 `TP_T(s)` identically for every topic `s` and time
`T`. -/
theorem tpOnlineRun_evalLazy_eq (Z : ℕ → S) (α : ℝ) (T : ℕ) (s : S) :
    (TPOnlineState.run Z α T).evalLazy α T s = topicalPrevalence Z α T s := by
  have ⟨hle, hno, _, _, htp⟩ := tpOnlineRun_invariant Z α T s
  unfold TPOnlineState.evalLazy
  rw [htp]
  exact (topicalPrevalence_eq_decay_mul_of_no_hits Z α hle hno).symm

end OnlineTP

/-! ### 2. Lightweight Dependency Detector & Algorithm 3 (`main.tex:682-742`) -/

section OnlineTSI

/-- Dependency link score `score(k, t) = (1 / (t - k)) · sim(q_k, q_t)` (`main.tex:699-700`). -/
noncomputable def linkScore {Q : Type*} (sim : Q → Q → ℝ) (k t : ℕ) (qk qt : Q) : ℝ :=
  (1 / ((t : ℝ) - (k : ℝ))) * sim qk qt

/-- For equal positive similarity, a more recent predecessor (`k₁ < k₂ < t`) receives a strictly
higher link score (`main.tex:699-703`). -/
theorem linkScore_strictMono_recency {Q : Type*} {sim : Q → Q → ℝ} {k₁ k₂ t : ℕ} {q₁ q₂ qt : Q}
    (hk₁₂ : k₁ < k₂) (hk₂t : k₂ < t) (hsim_eq : sim q₁ qt = sim q₂ qt) (hsim_pos : 0 < sim q₁ qt) :
    linkScore sim k₁ t q₁ qt < linkScore sim k₂ t q₂ qt := by
  unfold linkScore
  rw [hsim_eq]
  have hpos₂ : (0 : ℝ) < (t : ℝ) - (k₂ : ℝ) := by
    have : (k₂ : ℝ) < (t : ℝ) := Nat.cast_lt.mpr hk₂t
    linarith
  have hlt : (t : ℝ) - (k₂ : ℝ) < (t : ℝ) - (k₁ : ℝ) := by
    have : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk₁₂
    linarith
  have hinv : 1 / ((t : ℝ) - (k₁ : ℝ)) < 1 / ((t : ℝ) - (k₂ : ℝ)) :=
    one_div_lt_one_div_of_lt hpos₂ hlt
  exact mul_lt_mul_of_pos_right hinv (hsim_eq ▸ hsim_pos)

/-- For fixed predecessor timestamp `k < t`, link score is monotone in semantic similarity. -/
theorem linkScore_mono_sim {Q : Type*} {sim : Q → Q → ℝ} {k t : ℕ} {q₁ q₂ qt : Q}
    (hkt : k < t) (hsim : sim q₁ qt ≤ sim q₂ qt) :
    linkScore sim k t q₁ qt ≤ linkScore sim k t q₂ qt := by
  unfold linkScore
  have hpos : (0 : ℝ) < 1 / ((t : ℝ) - (k : ℝ)) := by
    have : (k : ℝ) < (t : ℝ) := Nat.cast_lt.mpr hkt
    exact one_div_pos.mpr (by linarith)
  exact mul_le_mul_of_nonneg_left hsim hpos.le

/-- Dependency digraph induced by a one-parent pointer map `par : Q → Option Q`: there is a
directed prerequisite link `(p, q)` iff `par q = some p` (`main.tex:683-686`). -/
def parentDigraph {Q : Type*} (par : Q → Option Q) : Digraph Q where
  Adj p q := par q = some p

/-- Decidable adjacency instance for `parentDigraph`. -/
instance instDecidableRelParentDigraph {Q : Type*} [DecidableEq Q] (par : Q → Option Q) :
    DecidableRel (parentDigraph par).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (par q = some p))

/-- Adjacency characterization of `parentDigraph`. -/
@[simp]
theorem parentDigraph_adj {Q : Type*} (par : Q → Option Q) (p q : Q) :
    (parentDigraph par).Adj p q ↔ par q = some p := by rfl

/-- Any time-respecting one-parent map (`par q = some p → time p < time q`, as guaranteed by the
look-back window `0 < t - k ≤ T` in `DetectParent`) induces a branching (`Digraph.IsBranching`)
and hence an acyclic dependency forest. -/
theorem parentDigraph_isBranching {Q : Type*} {time : Q → ℕ} {par : Q → Option Q}
    (htime : ∀ ⦃q p : Q⦄, par q = some p → time p < time q) :
    (parentDigraph par).IsBranching := by
  refine Digraph.IsBranching.of_rank (rk := time) ?_ ?_
  · intro u w huw
    exact htime huw
  · intro u₁ u₂ w h1 h2
    have h : some u₁ = some u₂ := h1.symm.trans h2
    exact Option.some.inj h

/-- Any time-respecting one-parent dependency map induces an acyclic digraph (`Relation.Acyclic`).
-/
theorem parentDigraph_acyclic {Q : Type*} {time : Q → ℕ} {par : Q → Option Q}
    (htime : ∀ ⦃q p : Q⦄, par q = some p → time p < time q) :
    Relation.Acyclic (parentDigraph par).Adj :=
  ⟨fun v ↦ (parentDigraph_isBranching htime).acyclic (v := v)⟩

/-- Online state maintained by Algorithm 3 (`alg:tsi-update-lite`, `main.tex:707-735`). -/
@[ext]
structure TSIOnlineState (Q : Type*) where
  /-- Hit/access frequency `freq(q)`. -/
  freq : Q → ℕ
  /-- Cached downstream dependency mass `dep(q)`. -/
  dep : Q → ℕ
  /-- Cached dependency parent pointer `par(q)`. -/
  par : Q → Option Q
  /-- Cached Topic Structural Importance `TSI(q)`. -/
  tsiScore : Q → ℝ

/-- Constant-time `TSI` update (`UpdateTSI`, Algorithm 3, `main.tex:714-734`) upon accessing `qt`
with resident cache `cache`, structural weight `lam`, and candidate parent `detected` (used only
when `st.par qt = none`). -/
def TSIOnlineState.update {Q : Type*} [DecidableEq Q] (st : TSIOnlineState Q) (cache : Finset Q)
    (lam : ℝ) (qt : Q) (detected : Option Q) : TSIOnlineState Q :=
  let freq' : Q → ℕ := fun x ↦ if x = qt then st.freq qt + 1 else st.freq x
  let isNew : Bool := st.par qt |>.isNone
  let qp : Option Q := match st.par qt with | some p => some p | none => detected
  let par' : Q → Option Q := fun x ↦ if x = qt then qp else st.par x
  let dep' : Q → ℕ :=
    match qp with
    | some p =>
      if p ∈ cache then
        fun x ↦ if x = p then st.dep p + (if isNew then freq' qt else 1) else st.dep x
      else st.dep
    | none => st.dep
  let tsi' : Q → ℝ := fun x ↦
    if x = qt then (freq' qt : ℝ) + lam * (dep' qt : ℝ)
    else match qp with
      | some p =>
        if p ∈ cache ∧ x = p then (freq' p : ℝ) + lam * (dep' p : ℝ) else st.tsiScore x
      | none => st.tsiScore x
  ⟨freq', dep', par', tsi'⟩

/-- Global consistency invariant for Algorithm 3: `dep u` equals the sum of `freq c` over all
children `c` whose parent pointer is `some u`, and `tsiScore u = freq u + lam · dep u`. -/
def TSIOnlineState.Invariant {Q : Type*} [Fintype Q] [DecidableEq Q] (st : TSIOnlineState Q)
    (lam : ℝ) : Prop :=
  (∀ u : Q, st.dep u = ∑ c ∈ Finset.univ.filter (fun c ↦ st.par c = some u), st.freq c) ∧
    (∀ u : Q, st.tsiScore u = (st.freq u : ℝ) + lam * (st.dep u : ℝ))

/-- When `st.Invariant lam` holds, the cached `dep` and `tsiScore` agree identically with
Definition 2 (`depMass` and `tsi`) on `parentDigraph st.par`. -/
theorem TSIOnlineState.invariant_matches_def2 {Q : Type*} [Fintype Q] [DecidableEq Q]
    {st : TSIOnlineState Q} {lam : ℝ} (hinv : st.Invariant lam) (u : Q) :
    (st.dep u : ℝ) = depMass (parentDigraph st.par) (fun c ↦ (st.freq c : ℝ)) u ∧
      st.tsiScore u = tsi (parentDigraph st.par) (fun c ↦ (st.freq c : ℝ)) lam u := by
  have hdep : (st.dep u : ℝ) = depMass (parentDigraph st.par) (fun c ↦ (st.freq c : ℝ)) u := by
    rw [hinv.1 u, Nat.cast_sum, depMass_eq_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext c
    simp [mem_dependents, parentDigraph_adj]
  refine ⟨hdep, ?_⟩
  rw [hinv.2 u, tsi_eq_add_mul, hdep]

/-- **Exactness of Algorithm 3 (`alg:tsi-update-lite`, `main.tex:707-735`)**: whenever the active
parent `p` of `qt` (if any) is resident (`p ∈ cache`) and distinct from `qt` (as guaranteed by
`k < t`), the `O(1)` update `TSIOnlineState.update` preserves `TSIOnlineState.Invariant` across all
queries in the topic. -/
theorem TSIOnlineState.update_preserves_invariant {Q : Type*} [Fintype Q] [DecidableEq Q]
    {st : TSIOnlineState Q} {cache : Finset Q} {lam : ℝ} {qt : Q} {detected : Option Q}
    (hinv : st.Invariant lam)
    (hpar_valid : ∀ p : Q,
      (match st.par qt with | some q => some q | none => detected) = some p →
        p ∈ cache ∧ p ≠ qt) :
    (st.update cache lam qt detected).Invariant lam := by
  rcases hinv with ⟨hdep_inv, htsi_inv⟩
  cases hpar_qt : st.par qt with
  | none =>
    cases hdet : detected with
    | none =>
      refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
      · have hfilt :
            Finset.univ.filter (fun c ↦ (if c = qt then (none : Option Q) else st.par c) = some u) =
              Finset.univ.filter (fun c ↦ st.par c = some u) := by
          ext c
          by_cases hc : c = qt
          · subst hc; simp [hpar_qt]
          · simp [hc]
        have hqt_notMem : qt ∉ Finset.univ.filter (fun c ↦ st.par c = some u) := by
          simp [hpar_qt]
        simp only [TSIOnlineState.update, hpar_qt, hfilt]
        rw [hdep_inv u]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hne : c ≠ qt := fun h ↦ hqt_notMem (h ▸ hc)
        simp [hne]
      · simp only [TSIOnlineState.update, hpar_qt]
        by_cases hu : u = qt
        · simp [hu]
        · simp [hu, htsi_inv u]
    | some p =>
      have ⟨hp_mem, hp_ne⟩ := hpar_valid p (by rw [hpar_qt, hdet])
      refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
      · simp only [TSIOnlineState.update, hpar_qt, Option.isNone_none, ↓reduceIte, hp_mem]
        by_cases hup : u = p
        · subst hup
          simp only [↓reduceIte]
          have hfilt :
              Finset.univ.filter
                  (fun c ↦ (if c = qt then some u else st.par c) = some u) =
                insert qt (Finset.univ.filter (fun c ↦ st.par c = some u)) := by
            ext c
            by_cases hc : c = qt
            · subst hc; simp
            · simp [hc]
          have hqt_notMem : qt ∉ Finset.univ.filter (fun c ↦ st.par c = some u) := by
            simp [hpar_qt]
          rw [hfilt, Finset.sum_insert hqt_notMem, hdep_inv u, add_comm]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hne : c ≠ qt := fun h ↦ hqt_notMem (h ▸ hc)
          simp [hne]
        · simp only [hup, ↓reduceIte]
          have hfilt :
              Finset.univ.filter
                  (fun c ↦ (if c = qt then some p else st.par c) = some u) =
                Finset.univ.filter (fun c ↦ st.par c = some u) := by
            ext c
            by_cases hc : c = qt
            · subst hc; simp [hpar_qt, Ne.symm hup]
            · simp [hc]
          have hqt_notMem : qt ∉ Finset.univ.filter (fun c ↦ st.par c = some u) := by
            simp [hpar_qt]
          rw [hfilt, hdep_inv u]
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hne : c ≠ qt := fun h ↦ hqt_notMem (h ▸ hc)
          simp [hne]
      · simp only [TSIOnlineState.update, hpar_qt, Option.isNone_none, ↓reduceIte, hp_mem]
        by_cases hu : u = qt
        · subst hu
          simp [hp_ne.symm]
        · by_cases hup : u = p
          · subst hup
            simp [hu]
          · simp [hu, hup, htsi_inv u]
  | some p =>
    have ⟨hp_mem, hp_ne⟩ := hpar_valid p (by simp [hpar_qt])
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · simp only [TSIOnlineState.update, hpar_qt, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte, hp_mem]
      have hfilt :
          Finset.univ.filter (fun c ↦ (if c = qt then some p else st.par c) = some u) =
            Finset.univ.filter (fun c ↦ st.par c = some u) := by
        ext c
        by_cases hc : c = qt
        · subst hc; simp [hpar_qt]
        · simp [hc]
      rw [hfilt]
      by_cases hup : u = p
      · subst hup
        simp only [↓reduceIte]
        have hqt_mem : qt ∈ Finset.univ.filter (fun c ↦ st.par c = some u) := by
          simp [hpar_qt]
        rw [hdep_inv u, ← Finset.add_sum_erase _ _ hqt_mem,
          ← Finset.add_sum_erase _ (fun c ↦ if c = qt then st.freq qt + 1 else st.freq c) hqt_mem]
        simp only [↓reduceIte]
        have hrest :
            ∑ c ∈ (Finset.univ.filter (fun c ↦ st.par c = some u)).erase qt,
                (if c = qt then st.freq qt + 1 else st.freq c) =
              ∑ c ∈ (Finset.univ.filter (fun c ↦ st.par c = some u)).erase qt, st.freq c := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          simp [Finset.ne_of_mem_erase hc]
        rw [hrest]
        omega
      · simp only [hup, ↓reduceIte]
        have hqt_notMem : qt ∉ Finset.univ.filter (fun c ↦ st.par c = some u) := by
          simp [hpar_qt, Ne.symm hup]
        rw [hdep_inv u]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hne : c ≠ qt := fun h ↦ hqt_notMem (h ▸ hc)
        simp [hne]
    · simp only [TSIOnlineState.update, hpar_qt, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte, hp_mem]
      by_cases hu : u = qt
      · subst hu
        simp [hp_ne.symm]
      · by_cases hup : u = p
        · subst hup
          simp [hu]
        · simp [hu, hup, htsi_inv u]

end OnlineTSI

/-! ### 3. Eviction Loop, Topic Retrieval, Verification & Anchors (Algs. 1, 4, 5) -/

section EvictionAndRouting

/-- Pick a minimum-value victim from a nonempty finite cache and remove it (`alg:tp_tsi_mainflow`,
`main.tex:567-569`). -/
noncomputable def evictMinOne {Q : Type*} [DecidableEq Q] (cache : Finset Q) (val : Q → ℝ) :
    Finset Q :=
  if hne : cache.Nonempty then
    cache.erase (Classical.choose (Finset.exists_min_image cache val hne))
  else cache

/-- Iteratively evict minimum-value entries until `|C| ≤ cap` (`alg:tp_tsi_mainflow`,
`main.tex:567-569`). -/
noncomputable def evictToCapacity {Q : Type*} [DecidableEq Q] (cache : Finset Q) (val : Q → ℝ)
    (cap : ℕ) : Finset Q :=
  if cache.card ≤ cap then cache
  else evictToCapacity (evictMinOne cache val) val cap
termination_by cache.card
decreasing_by
  have hne : cache.Nonempty := Finset.card_pos.mp (by omega)
  unfold evictMinOne
  simp only [hne, ↓reduceDIte]
  exact Finset.card_erase_lt_of_mem
    (Classical.choose_spec (Finset.exists_min_image cache val hne)).1

/-- `evictMinOne` removes a subset element. -/
theorem evictMinOne_subset {Q : Type*} [DecidableEq Q] (cache : Finset Q) (val : Q → ℝ) :
    evictMinOne cache val ⊆ cache := by
  unfold evictMinOne
  split_ifs
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.rfl

/-- Every entry evicted by `evictMinOne` attains the minimum value over `cache`. -/
theorem evictMinOne_victim_isMin {Q : Type*} [DecidableEq Q] {cache : Finset Q} (val : Q → ℝ)
    {v : Q} (hv : v ∈ cache) (hnot : v ∉ evictMinOne cache val) :
    ∀ x ∈ cache, val v ≤ val x := by
  have hne : cache.Nonempty := ⟨v, hv⟩
  unfold evictMinOne at hnot
  simp only [hne, ↓reduceDIte, Finset.mem_erase] at hnot
  have hveq : v = Classical.choose (Finset.exists_min_image cache val hne) := by
    by_contra hne_v
    exact hnot ⟨hne_v, hv⟩
  rw [hveq]
  exact (Classical.choose_spec (Finset.exists_min_image cache val hne)).2

/-- `evictToCapacity` returns a subset of the cache satisfying the hard capacity constraint
`|C| ≤ cap` (`main.tex:567-569`). -/
theorem evictToCapacity_spec {Q : Type*} [DecidableEq Q] (cache : Finset Q) (val : Q → ℝ)
    (cap : ℕ) :
    evictToCapacity cache val cap ⊆ cache ∧ (evictToCapacity cache val cap).card ≤ cap := by
  induction hn : cache.card using Nat.strong_induction_on generalizing cache with
  | ind n ih =>
    rw [evictToCapacity]
    split_ifs with hle
    · exact ⟨Finset.Subset.rfl, hle⟩
    · have hne : cache.Nonempty := Finset.card_pos.mp (by omega)
      have hcard_lt : (evictMinOne cache val).card < n := by
        rw [← hn]
        unfold evictMinOne
        simp only [hne, ↓reduceDIte]
        exact Finset.card_erase_lt_of_mem
          (Classical.choose_spec (Finset.exists_min_image cache val hne)).1
      have ⟨hsub, hcap⟩ := ih (evictMinOne cache val).card hcard_lt (evictMinOne cache val) rfl
      exact ⟨hsub.trans (evictMinOne_subset cache val), hcap⟩

/-- Single candidate update step for Algorithm 4 (`alg:topic_retrieval`, `main.tex:1314-1320`). -/
noncomputable def retrieveStep {S : Type*} (score : S → ℝ) (τ : ℝ)
    (best : Option S) (s : S) : Option S :=
  if τ ≤ score s then
    match best with
    | none => some s
    | some b => if score b < score s then some s else some b
  else best

/-- Algorithm 4 (`alg:topic_retrieval`, `main.tex:1304-1322`): gated Top-1 topic retrieval over a
shortlist `shortlist` of candidate topics with similarity threshold `τ`. -/
noncomputable def retrieveTopicAux {S : Type*} (score : S → ℝ) (τ : ℝ) :
    Option S → List S → Option S
  | best, [] => best
  | best, s :: rest => retrieveTopicAux score τ (retrieveStep score τ best s) rest

/-- Algorithm 4 (`alg:topic_retrieval`, `main.tex:1304-1322`): scan `shortlist` starting from
`none` and return the highest-scoring topic meeting `score s ≥ τ` (or `none`). -/
noncomputable def retrieveTopic {S : Type*} (score : S → ℝ) (τ : ℝ) (shortlist : List S) :
    Option S :=
  retrieveTopicAux score τ none shortlist

private lemma retrieveStep_none_iff {S : Type*} (score : S → ℝ) (τ : ℝ)
    (best : Option S) (s : S) :
    retrieveStep score τ best s = none ↔ best = none ∧ score s < τ := by
  unfold retrieveStep
  by_cases hs : τ ≤ score s
  · simp only [hs, ↓reduceIte]
    cases best with
    | none =>
      simp only [Option.some_ne_none, true_and, false_iff, not_lt]
      exact hs
    | some b =>
      by_cases hlt : score b < score s <;> simp [hlt]
  · have hlt : score s < τ := lt_of_not_ge hs
    simp [hs, hlt]

private lemma retrieveStep_spec {S : Type*} (score : S → ℝ) (τ : ℝ)
    (best : Option S) (s : S)
    (hbest : ∀ b, best = some b → τ ≤ score b) :
    (∀ b, retrieveStep score τ best s = some b → τ ≤ score b ∧ (best = some b ∨ b = s)) ∧
      (∀ b b', best = some b → retrieveStep score τ best s = some b' → score b ≤ score b') ∧
      (τ ≤ score s → ∃ b', retrieveStep score τ best s = some b' ∧ score s ≤ score b') := by
  unfold retrieveStep
  by_cases hs : τ ≤ score s
  · simp only [hs, ↓reduceIte]
    cases best with
    | none =>
      refine ⟨fun b hb ↦ ?_, fun _ _ h _ ↦ absurd h (by simp), fun _ ↦ ⟨s, rfl, le_rfl⟩⟩
      have heq : b = s := (Option.some.inj hb).symm
      exact ⟨heq ▸ hs, Or.inr heq⟩
    | some b₀ =>
      by_cases hlt : score b₀ < score s
      · simp only [hlt, ↓reduceIte]
        refine ⟨fun b hb ↦ ?_, fun b b' hb hb' ↦ ?_, fun _ ↦ ⟨s, rfl, le_rfl⟩⟩
        · have heq : b = s := (Option.some.inj hb).symm
          exact ⟨heq ▸ hs, Or.inr heq⟩
        · have h1 : b = b₀ := (Option.some.inj hb).symm
          have h2 : b' = s := (Option.some.inj hb').symm
          rw [h1, h2]
          exact hlt.le
      · simp only [hlt, ↓reduceIte]
        refine ⟨fun b hb ↦ ?_, fun b b' hb hb' ↦ ?_, fun _ ↦ ⟨b₀, rfl, le_of_not_gt hlt⟩⟩
        · have heq : b = b₀ := (Option.some.inj hb).symm
          subst heq
          exact ⟨hbest b rfl, Or.inl rfl⟩
        · have h1 : b = b₀ := (Option.some.inj hb).symm
          have h2 : b' = b₀ := (Option.some.inj hb').symm
          rw [h1, h2]
  · simp only [hs, ↓reduceIte]
    refine ⟨fun b hb ↦ ⟨hbest b hb, Or.inl hb⟩, fun b b' hb hb' ↦ ?_, fun h ↦ False.elim h⟩
    have heq : b = b' := Option.some.inj (hb.symm.trans hb')
    rw [heq]

private lemma retrieveTopicAux_none_iff {S : Type*} (score : S → ℝ) (τ : ℝ) :
    ∀ (best : Option S) (xs : List S),
      retrieveTopicAux score τ best xs = none ↔ best = none ∧ ∀ s ∈ xs, score s < τ
  | best, [] => by
    simp [retrieveTopicAux]
  | best, s :: rest => by
    simp only [retrieveTopicAux]
    rw [retrieveTopicAux_none_iff, retrieveStep_none_iff]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

private lemma retrieveTopicAux_some_spec {S : Type*} (score : S → ℝ) (τ : ℝ) :
    ∀ (best : Option S) (xs : List S) (z : S),
      (∀ b, best = some b → τ ≤ score b) →
      retrieveTopicAux score τ best xs = some z →
      (best = some z ∨ z ∈ xs) ∧
        τ ≤ score z ∧
        (∀ b, best = some b → score b ≤ score z) ∧
        (∀ s ∈ xs, τ ≤ score s → score s ≤ score z)
  | best, [], z, hbest, hres => by
    simp only [retrieveTopicAux] at hres
    refine ⟨Or.inl hres, hbest z hres, fun b hb ↦ ?_, fun _ hs ↦ by cases hs⟩
    have heq : b = z := Option.some.inj (hb.symm.trans hres)
    rw [heq]
  | best, s :: rest, z, hbest, hres => by
    simp only [retrieveTopicAux] at hres
    have ⟨hstep_tau, hstep_mono, hstep_s⟩ := retrieveStep_spec score τ best s hbest
    have ⟨hmem', hz_tau, hz_best', hz_rest⟩ :=
      retrieveTopicAux_some_spec score τ (retrieveStep score τ best s) rest z
        (fun b hb ↦ (hstep_tau b hb).1) hres
    refine ⟨?_, hz_tau, ?_, ?_⟩
    · rcases hmem' with hbz | hrest
      · rcases (hstep_tau z hbz).2 with horg | rfl
        · exact Or.inl horg
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem s hrest)
    · intro b hb
      cases hst : retrieveStep score τ best s with
      | none =>
        have hnone := (retrieveStep_none_iff score τ best s).mp hst
        exact False.elim (Option.some_ne_none b (hb.symm.trans hnone.1))
      | some b' =>
        exact le_trans (hstep_mono b b' hb hst) (hz_best' b' hst)
    · intro x hx hx_tau
      rcases List.mem_cons.mp hx with rfl | hrest
      · obtain ⟨b', hb', hle⟩ := hstep_s hx_tau
        exact le_trans hle (hz_best' b' hb')
      · exact hz_rest x hrest hx_tau

/-- Algorithm 4 returns `none` iff no shortlisted topic passes the similarity gate `τ`
(`main.tex:1396`). -/
theorem retrieveTopic_none_iff {S : Type*} (score : S → ℝ) (τ : ℝ) (shortlist : List S) :
    retrieveTopic score τ shortlist = none ↔ ∀ s ∈ shortlist, score s < τ := by
  unfold retrieveTopic
  simpa using retrieveTopicAux_none_iff score τ none shortlist

/-- Whenever Algorithm 4 returns `some z`, `z` belongs to the shortlist, passes the gate
`score z ≥ τ`, and maximizes `score` over all passing candidates (`main.tex:1394`). -/
theorem retrieveTopic_some_spec {S : Type*} (score : S → ℝ) (τ : ℝ) (shortlist : List S) {z : S}
    (hz : retrieveTopic score τ shortlist = some z) :
    z ∈ shortlist ∧ τ ≤ score z ∧ ∀ s ∈ shortlist, τ ≤ score s → score s ≤ score z := by
  have ⟨hmem, htau, _, hmax⟩ :=
    retrieveTopicAux_some_spec score τ none shortlist z (fun _ h ↦ by cases h) hz
  exact ⟨hmem.resolve_left (by simp), htau, hmax⟩

/-- Within-topic fine-stage verification (`main.tex:1401-1408`): a resident query `q_hit ∈ M`
maximizing `sim(φ(q_t), φ(q))` passes threshold `τ` iff `semanticHit` holds on `M`. -/
theorem verifyInTopic_iff_semanticHit {Q : Type*} (sim : Q → Q → ℝ) (τ : ℝ)
    {M : Finset Q} {qt qHit : Q} (hqHit_mem : qHit ∈ M)
    (hqHit_max : ∀ q ∈ M, sim qt q ≤ sim qt qHit) :
    τ ≤ sim qt qHit ↔ semanticHit sim τ M qt := by
  rw [semanticHit_iff]
  constructor
  · intro h
    exact ⟨qHit, hqHit_mem, h⟩
  · rintro ⟨q, hq_mem, hq_tau⟩
    exact le_trans hq_tau (hqHit_max q hq_mem)

/-- Per-topic representative state for Algorithm 5 (`alg:topic_index_maint`, `main.tex:1337-1379`).
-/
@[ext]
structure TopicAnchorState (Q Emb : Type*) where
  /-- Resident queries `M(s)` assigned to topic `s`. -/
  members : Finset Q
  /-- Cached anchor query `src(s)`, or `none` when invalidated / empty. -/
  anchor : Option Q
  /-- Stored representative embedding `r(s)` in the topic index (`none` if deleted from index). -/
  rep : Option Emb

/-- Anchor-based resident invariant (`main.tex:1381-1384`): whenever `anchor = some a`, `a` is
resident in `members`, `rep = some (emb a)`, and `a` maximizes `tsiScore` over `members`. -/
def TopicAnchorState.AnchorMaxInvariant {Q Emb : Type*} (st : TopicAnchorState Q Emb)
    (emb : Q → Emb) (tsiScore : Q → ℝ) : Prop :=
  (st.members = ∅ → st.anchor = none ∧ st.rep = none) ∧
    (∀ a : Q, st.anchor = some a →
      a ∈ st.members ∧ st.rep = some (emb a) ∧ ∀ x ∈ st.members, tsiScore x ≤ tsiScore a)

/-- `Refresh(s)` in Algorithm 5 (`main.tex:1347-1357`): deletes empty topics or lazily recomputes a
TSI-maximal anchor when invalidated. -/
noncomputable def TopicAnchorState.refresh {Q Emb : Type*} [DecidableEq Q]
    (st : TopicAnchorState Q Emb) (emb : Q → Emb) (tsiScore : Q → ℝ) : TopicAnchorState Q Emb :=
  if hne : st.members.Nonempty then
    match st.anchor with
    | some a =>
      if a ∈ st.members then st
      else
        let a' := Classical.choose (Finset.exists_max_image st.members tsiScore hne)
        ⟨st.members, some a', some (emb a')⟩
    | none =>
      let a' := Classical.choose (Finset.exists_max_image st.members tsiScore hne)
      ⟨st.members, some a', some (emb a')⟩
  else ⟨∅, none, none⟩

/-- `OnInsert(s, q)` in Algorithm 5 (`main.tex:1359-1367`). -/
noncomputable def TopicAnchorState.onInsert {Q Emb : Type*} [DecidableEq Q]
    (st : TopicAnchorState Q Emb) (emb : Q → Emb) (tsiScore : Q → ℝ) (q : Q) :
    TopicAnchorState Q Emb :=
  let M' := insert q st.members
  match st.anchor with
  | none => ⟨M', some q, some (emb q)⟩
  | some a =>
    if tsiScore a < tsiScore q then ⟨M', some q, some (emb q)⟩
    else ⟨M', some a, st.rep⟩

/-- `OnEvict(s, q)` in Algorithm 5 (`main.tex:1369-1378`): removes `q`, deletes the topic if empty,
and lazily invalidates `anchor` if `q` was the current anchor. -/
def TopicAnchorState.onEvict {Q Emb : Type*} [DecidableEq Q]
    (st : TopicAnchorState Q Emb) (q : Q) : TopicAnchorState Q Emb :=
  let M' := st.members.erase q
  if M' = ∅ then ⟨∅, none, none⟩
  else if st.anchor = some q then ⟨M', none, st.rep⟩
  else ⟨M', st.anchor, st.rep⟩

/-- `Refresh` restores `AnchorMaxInvariant` whenever any currently valid anchor is already
maximal (and unconditionally when `anchor` is invalidated or empty). -/
theorem TopicAnchorState.refresh_restores_invariant {Q Emb : Type*} [DecidableEq Q]
    {st : TopicAnchorState Q Emb} {emb : Q → Emb} {tsiScore : Q → ℝ}
    (hvalid : ∀ a : Q, st.anchor = some a → a ∈ st.members →
      st.rep = some (emb a) ∧ ∀ x ∈ st.members, tsiScore x ≤ tsiScore a) :
    (st.refresh emb tsiScore).AnchorMaxInvariant emb tsiScore := by
  unfold TopicAnchorState.refresh TopicAnchorState.AnchorMaxInvariant
  split_ifs with hne
  · cases hanc : st.anchor with
    | none =>
      set a' := Classical.choose (Finset.exists_max_image st.members tsiScore hne)
      have ha' := Classical.choose_spec (Finset.exists_max_image st.members tsiScore hne)
      refine ⟨fun hempty ↦ absurd hempty hne.ne_empty, fun a ha ↦ ?_⟩
      have heq : a = a' := (Option.some.inj ha).symm
      subst heq
      exact ⟨ha'.1, rfl, ha'.2⟩
    | some a₀ =>
      dsimp only
      by_cases hmem : a₀ ∈ st.members
      · simp only [hmem, ↓reduceIte]
        refine ⟨fun hempty ↦ absurd hempty hne.ne_empty, fun a ha ↦ ?_⟩
        have heq : a = a₀ := Option.some.inj (ha.symm.trans hanc)
        subst heq
        have ⟨hrep, hmax⟩ := hvalid a hanc hmem
        exact ⟨hmem, hrep, hmax⟩
      · simp only [hmem, ↓reduceIte]
        set a' := Classical.choose (Finset.exists_max_image st.members tsiScore hne)
        have ha' := Classical.choose_spec (Finset.exists_max_image st.members tsiScore hne)
        refine ⟨fun hempty ↦ absurd hempty hne.ne_empty, fun a ha ↦ ?_⟩
        have heq : a = a' := (Option.some.inj ha).symm
        subst heq
        exact ⟨ha'.1, rfl, ha'.2⟩
  · simp

/-- `OnInsert` preserves `AnchorMaxInvariant` when the topic is freshly populated (`members = ∅`)
or already has a valid anchor (`anchor ≠ none`). -/
theorem TopicAnchorState.onInsert_preserves_invariant {Q Emb : Type*} [DecidableEq Q]
    {st : TopicAnchorState Q Emb} {emb : Q → Emb} {tsiScore : Q → ℝ} (q : Q)
    (hinv : st.AnchorMaxInvariant emb tsiScore)
    (hfresh : st.members = ∅ ∨ st.anchor ≠ none) :
    (st.onInsert emb tsiScore q).AnchorMaxInvariant emb tsiScore := by
  unfold TopicAnchorState.onInsert TopicAnchorState.AnchorMaxInvariant
  cases hanc : st.anchor with
  | none =>
    have hempty : st.members = ∅ := hfresh.resolve_right (by simp [hanc])
    refine ⟨fun h ↦ absurd h (Finset.insert_ne_empty q st.members), fun a ha ↦ ?_⟩
    have heq : a = q := (Option.some.inj ha).symm
    subst heq
    refine ⟨Finset.mem_insert_self a _, rfl, fun x hx ↦ ?_⟩
    simp only [hempty, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
    rw [hx]
  | some a₀ =>
    have ⟨ha₀_mem, ha₀_rep, ha₀_max⟩ := hinv.2 a₀ hanc
    dsimp only
    split_ifs with hgt
    · refine ⟨fun h ↦ absurd h (Finset.insert_ne_empty q st.members), fun a ha ↦ ?_⟩
      have heq : a = q := (Option.some.inj ha).symm
      subst heq
      refine ⟨Finset.mem_insert_self a _, rfl, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxm
      · exact le_rfl
      · exact le_trans (ha₀_max x hxm) hgt.le
    · refine ⟨fun h ↦ absurd h (Finset.insert_ne_empty q st.members), fun a ha ↦ ?_⟩
      have heq : a = a₀ := (Option.some.inj ha).symm
      subst heq
      refine ⟨Finset.mem_insert_of_mem ha₀_mem, ha₀_rep, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxm
      · exact le_of_not_gt hgt
      · exact ha₀_max x hxm

/-- `OnEvict` preserves `AnchorMaxInvariant` (invalidating the anchor lazily when the evicted query
is the current anchor, and deleting the topic when empty). -/
theorem TopicAnchorState.onEvict_preserves_invariant {Q Emb : Type*} [DecidableEq Q]
    {st : TopicAnchorState Q Emb} {emb : Q → Emb} {tsiScore : Q → ℝ} (q : Q)
    (hinv : st.AnchorMaxInvariant emb tsiScore) :
    (st.onEvict q).AnchorMaxInvariant emb tsiScore := by
  unfold TopicAnchorState.onEvict TopicAnchorState.AnchorMaxInvariant
  dsimp only
  by_cases hempty : st.members.erase q = ∅
  · simp [hempty]
  · simp only [hempty, ↓reduceIte]
    by_cases hanc_eq : st.anchor = some q
    · simp only [hanc_eq, ↓reduceIte]
      exact ⟨fun h ↦ absurd h hempty, fun a ha ↦ by cases ha⟩
    · simp only [hanc_eq, ↓reduceIte]
      refine ⟨fun h ↦ absurd h hempty, fun a ha ↦ ?_⟩
      have ⟨ha_mem, ha_rep, ha_max⟩ := hinv.2 a ha
      have ha_ne : a ≠ q := fun h ↦ hanc_eq (h ▸ ha)
      refine ⟨Finset.mem_erase.mpr ⟨ha_ne, ha_mem⟩, ha_rep, fun x hx ↦ ?_⟩
      exact ha_max x (Finset.mem_of_mem_erase hx)

end EvictionAndRouting

/-! ### 4. Example 1 (`ex:core_branch_batch`, `main.tex:399-420`) -/

section ExampleOne

open Cslib.DataStructure.Paging

/-- The 24-request sequence from Example 1 (`ex:core_branch_batch`, Table 1, `main.tex:399-420`),
encoded over the 22 distinct items `Fin 22`:
- Batch 1 (`a_0`..`a_5`): `0, 1, 2, 3, 4, 5` (anchor `a_0 = 0`),
- Batch 2 (`b_0`..`b_5`): `6, 7, 8, 9, 10, 11` (anchor `b_2 = 8`),
- Batch 3 (`a_0, a_1*..a_5*`): `0, 12, 13, 14, 15, 16`,
- Batch 4 (`b_0*, b_1*, b_2, b_3*..b_5*`): `17, 18, 8, 19, 20, 21`. -/
def example1Trace : List (Fin 22) :=
  [0, 1, 2, 3, 4, 5,
   6, 7, 8, 9, 10, 11,
   0, 12, 13, 14, 15, 16,
   17, 18, 8, 19, 20, 21]

/-- **Example 1 (`ex:core_branch_batch`, `main.tex:409-412`)**: at cache capacity `C = 6`, LRU
suffers `24` misses on the `24`-request trace (`0` cache hits) because each batch of 6 requests
completely flushes the previous batch before `a_0` or `b_2` is reused. -/
theorem example1_lru_zero_hits :
    lruFaults 6 [] example1Trace = 24 ∧ example1Trace.length = 24 := by
  decide

/-- An explicit offline cache schedule at capacity `C = 6` that retains core anchors `a_0 = 0` and
`b_2 = 8` across topic switches (`main.tex:417-419`). -/
def example1OptSchedule : List (Finset (Fin 22)) :=
  [{0}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}, {0, 1, 2, 3, 4}, {0, 1, 2, 3, 4, 5},
   {0, 6, 2, 3, 4, 5}, {0, 6, 7, 3, 4, 5}, {0, 6, 7, 8, 4, 5},
   {0, 6, 7, 8, 9, 5}, {0, 6, 7, 8, 9, 10}, {0, 11, 7, 8, 9, 10},
   {0, 11, 7, 8, 9, 10}, {0, 12, 7, 8, 9, 10}, {0, 12, 13, 8, 9, 10},
   {0, 12, 13, 8, 14, 10}, {0, 12, 13, 8, 14, 15}, {0, 16, 13, 8, 14, 15},
   {0, 16, 17, 8, 14, 15}, {0, 16, 17, 8, 18, 15}, {0, 16, 17, 8, 18, 15},
   {0, 16, 17, 8, 18, 19}, {0, 20, 17, 8, 18, 19}, {0, 20, 21, 8, 18, 19}]

/-- **Example 1 (`ex:core_branch_batch`, `main.tex:417-419`)**: the offline schedule retaining core
context anchors `a_0` and `b_2` is valid for capacity `C = 6` and achieves `22` misses (`2` hits,
on the reuses of `a_0` and `b_2`). -/
theorem example1_offline_schedule_two_hits :
    (problem (Fin 22) 6).ValidSchedule ∅ example1Trace example1OptSchedule ∧
      (problem (Fin 22) 6).scheduleCost ∅ example1Trace example1OptSchedule = 22 := by
  constructor
  · simp only [Cslib.DataStructure.Online.Problem.ValidSchedule, problem, ValidStep,
      example1Trace, example1OptSchedule]
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩
  · decide

/-- Compulsory-miss lower bound for any valid paging schedule starting from an empty cache: the
total number of faults is at least the number of distinct requested pages not initially cached. -/
theorem paging_scheduleCost_ge_distinct {α : Type} [DecidableEq α] {k : ℕ}
    {s : Finset α} {reqs : List α} {states : List (Finset α)}
    (hv : (problem α k).ValidSchedule s reqs states) :
    (reqs.toFinset \ s).card ≤ (problem α k).scheduleCost s reqs states := by
  induction reqs generalizing s states with
  | nil =>
    cases states with
    | nil => simp
    | cons _ _ => exact False.elim hv
  | cons r rs ih =>
    cases states with
    | nil => exact False.elim hv
    | cons s' ss =>
      rcases hv with ⟨hstep, hv'⟩
      simp only [Cslib.DataStructure.Online.Problem.scheduleCost, List.toFinset_cons]
      by_cases hr : r ∈ s
      · have hs' : s' = s := validStep_hit_eq hstep hr
        change _ ≤ stepCost s r s' + (problem α k).scheduleCost s' rs ss
        rw [stepCost_of_mem hr, Nat.zero_add]
        have hsub : insert r rs.toFinset \ s ⊆ rs.toFinset \ s' := by
          rw [hs']
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
          rcases hx with ⟨rfl | hxr, hxns⟩
          · exact absurd hr hxns
          · exact ⟨hxr, hxns⟩
        exact (Finset.card_le_card hsub).trans (ih hv')
      · have hsub_step : s' ⊆ insert r s := validStep_miss_subset hstep hr
        change _ ≤ stepCost s r s' + (problem α k).scheduleCost s' rs ss
        rw [stepCost_of_notMem hr]
        have hsub : insert r rs.toFinset \ s ⊆ insert r (rs.toFinset \ s') := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
          rcases hx with ⟨rfl | hxr, hxns⟩
          · exact Or.inl rfl
          · by_cases hxr' : x = r
            · exact Or.inl hxr'
            · refine Or.inr ⟨hxr, fun hxs' ↦ ?_⟩
              have := Finset.mem_insert.mp (hsub_step hxs')
              exact this.elim hxr' hxns
        have hcard := Finset.card_le_card hsub
        have hle : (insert r (rs.toFinset \ s')).card ≤ 1 + (rs.toFinset \ s').card := by
          have := Finset.card_insert_le r (rs.toFinset \ s')
          omega
        have hrec := ih hv'
        omega

/-- Every valid capacity-6 schedule on `example1Trace` incurs at least `22` faults, so
`example1OptSchedule` achieves the exact offline optimum (`2` hits vs LRU's `0` hits). -/
theorem example1_offline_lower_bound {states : List (Finset (Fin 22))}
    (hv : (problem (Fin 22) 6).ValidSchedule ∅ example1Trace states) :
    22 ≤ (problem (Fin 22) 6).scheduleCost ∅ example1Trace states := by
  have h := paging_scheduleCost_ge_distinct hv
  have hcard : (example1Trace.toFinset \ (∅ : Finset (Fin 22))).card = 22 := by decide
  omega

end ExampleOne

end Papers.arxiv_2602_21547
