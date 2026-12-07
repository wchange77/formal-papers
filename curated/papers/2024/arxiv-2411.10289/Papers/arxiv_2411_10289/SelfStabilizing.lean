module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernadette Charron-Bost, Louis Penet de
   Monterno, "Clock Synchronization Is Almost Impossible with Bounded Memory", arXiv:2411.10289,
   https://arxiv.org/abs/2411.10289. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10289.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Self-Stabilizing Clock Synchronization Impossibility and Lower Bounds

This module formalizes Section 3 of Bernadette Charron-Bost and Louis Penet de Monterno,
*Clock Synchronization Is Almost Impossible with Bounded Memory* (`arXiv:2411.10289`).

## Main definitions

* `directedRing`, `bidirectionalRing`: static directed and bidirectional rings with self-loops.
* `uniRec`, `biTriple`: the second-order and coupled state recurrences used in Theorems 1–3.
* `twoStateSyncAlg`, `threeStateSyncAlg`: explicit self-stabilizing mod-2 synchronization
  algorithms for $\mathcal{C}^*_{\le 2}$ (with 2 states) and $\mathcal{C}^*_{\le 3}$ (with
  3 states), refuting the literal $|\mathcal{Q}| \ge n + 1$ state lower bound in Theorem 3.

## Main results

* `no_self_stabilizing_static_sync` (Theorem 1, `thm:no_self_stab`): no self-stabilizing
  bounded-memory algorithm solves mod-$P$ synchronization ($P > 1$) in $\mathcal{C}^*$.
* `no_self_stabilizing_static_sym_sync` (Theorem 2, `thm:lowerbounds`): the same impossibility
  holds in the subclass $\mathcal{C}^*_{\mathrm{sym}}$ of static strongly connected symmetric
  networks.
* `self_stabilizing_sync_time_ge` and `self_stabilizing_worst_case_time_ge` (Theorem 3,
  `thm:lowerboundSS`, runtime claim): any self-stabilizing algorithm solving mod-$P$
  synchronization in $\mathcal{C}^*_{\le n}$ has worst-case synchronization time at least $n - 2$.
* `not_forall_self_stabilizing_card_ge_n_add_one` (Theorem 3, `thm:lowerboundSS`, refutation of
  the literal state-count claim): explicit disproofs at $n = 2$ (`twoStateSyncAlg`) and $n = 3$
  (`threeStateSyncAlg`).
* `self_stabilizing_card_sq_ge` and `self_stabilizing_enatCard_sq_ge` (repaired Theorem 3 state
  bound): the paper's second-order recurrence proof yields $|\mathcal{Q}|^2 \ge n + 1$.
-/

public section

namespace Papers.arxiv_2411_10289

/-! ### Directed and bidirectional rings with self-loops -/

/-- The directed ring on `[L]` with a self-loop at every node and edges `i → (i + 1) mod L`. -/
def directedRing (L : ℕ) : Digraph (Fin L) where
  Adj u v := u = v ∨ (u.val + 1) % L = v.val

theorem directedRing_adj {L : ℕ} (u v : Fin L) :
    (directedRing L).Adj u v ↔ u = v ∨ (u.val + 1) % L = v.val := by rfl

theorem isReflexive_directedRing (L : ℕ) : IsReflexive (directedRing L) :=
  fun _ => Or.inl rfl

/-- The predecessor of node `i` in a ring of size `L > 0`. -/
def ringPred {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.val + L - 1) % L, Nat.mod_lt _ hL⟩

/-- The successor of node `i` in a ring of size `L > 0`. -/
def ringSucc {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩

theorem ringPred_val_of_pos {L : ℕ} (hL : 0 < L) {i : Fin L} (hi : 0 < i.val) :
    (ringPred hL i).val = i.val - 1 := by
  have h1 : i.val + L - 1 = (i.val - 1) + L := by omega
  simp only [ringPred, h1, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem ringPred_val_of_eq_zero {L : ℕ} (hL : 0 < L) {i : Fin L} (hi : i.val = 0) :
    (ringPred hL i).val = L - 1 := by
  simp only [ringPred, hi, Nat.zero_add]
  exact Nat.mod_eq_of_lt (by omega)

theorem ringSucc_val_of_lt {L : ℕ} (hL : 0 < L) {i : Fin L} (hi : i.val + 1 < L) :
    (ringSucc hL i).val = i.val + 1 := by
  simp only [ringSucc]
  exact Nat.mod_eq_of_lt hi

theorem ringSucc_val_of_eq_last {L : ℕ} (hL : 0 < L) {i : Fin L} (hi : i.val + 1 = L) :
    (ringSucc hL i).val = 0 := by
  simp [ringSucc, hi]

theorem ringPred_ne_self {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    ringPred (by omega) i ≠ i := by
  intro heq
  have hval := congrArg Fin.val heq
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · rw [ringPred_val_of_eq_zero _ hi] at hval
    omega
  · rw [ringPred_val_of_pos _ hi] at hval
    omega

theorem ringSucc_ne_self {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    ringSucc (by omega) i ≠ i := by
  intro heq
  have hval := congrArg Fin.val heq
  by_cases hi : i.val + 1 < L
  · rw [ringSucc_val_of_lt _ hi] at hval
    omega
  · have hil : i.val + 1 = L := by omega
    rw [ringSucc_val_of_eq_last _ hil] at hval
    omega

theorem ringPred_ne_ringSucc {L : ℕ} (hL : 3 ≤ L) (i : Fin L) :
    ringPred (by omega) i ≠ ringSucc (by omega) i := by
  intro heq
  have hval := congrArg Fin.val heq
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · rw [ringPred_val_of_eq_zero _ hi, ringSucc_val_of_lt _ (by omega)] at hval
    omega
  · by_cases hi' : i.val + 1 < L
    · rw [ringPred_val_of_pos _ hi, ringSucc_val_of_lt _ hi'] at hval
      omega
    · have hil : i.val + 1 = L := by omega
      rw [ringPred_val_of_pos _ hi, ringSucc_val_of_eq_last _ hil] at hval
      omega

private theorem directedRing_walk {L : ℕ} (hL : 0 < L) (u : Fin L) (k : ℕ) :
    Relation.ReflTransGen (directedRing L).Adj u ⟨(u.val + k) % L, Nat.mod_lt _ hL⟩ := by
  induction k with
  | zero =>
    have hu : (⟨(u.val + 0) % L, Nat.mod_lt _ hL⟩ : Fin L) = u :=
      Fin.ext (by simpa using Nat.mod_eq_of_lt u.isLt)
    rw [hu]
  | succ k ih =>
    refine ih.tail (Or.inr ?_)
    have hmod : ((u.val + k) % L + 1) % L = (u.val + (k + 1)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    exact hmod

theorem isStronglyConnected_directedRing {L : ℕ} (hL : 0 < L) :
    IsStronglyConnected (directedRing L) := by
  intro u v
  have hk : (u.val + (v.val + L - u.val)) % L = v.val := by
    have h1 : u.val + (v.val + L - u.val) = v.val + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  have hw := directedRing_walk hL u (v.val + L - u.val)
  have hfin : (⟨(u.val + (v.val + L - u.val)) % L, Nat.mod_lt _ hL⟩ : Fin L) = v := Fin.ext hk
  rwa [hfin] at hw

private theorem inNeighbors_directedRing {L : ℕ} (hL : 2 ≤ L) {t : ℕ} (ht : 1 ≤ t) (i : Fin L) :
    inNeighbors (DynamicGraph.ofStatic (directedRing L) (isReflexive_directedRing L))
      (StartSchedule.synchronous L) t i = {i, ringPred (by omega) i} := by
  ext j
  rw [mem_inNeighbors, effectiveGraph_adj]
  simp only [StartSchedule.synchronous_activationTime, DynamicGraph.ofStatic_graph,
    directedRing_adj, Finset.mem_insert, Finset.mem_singleton, ht, true_and]
  constructor
  · rintro (rfl | hadj)
    · exact Or.inl rfl
    · right
      apply Fin.ext
      rcases Nat.eq_zero_or_pos i.val with hi | hi
      · rw [ringPred_val_of_eq_zero _ hi]
        by_cases hj : j.val + 1 < L
        · rw [Nat.mod_eq_of_lt hj] at hadj
          omega
        · omega
      · rw [ringPred_val_of_pos _ hi]
        by_cases hj : j.val + 1 < L
        · rw [Nat.mod_eq_of_lt hj] at hadj
          omega
        · have hjL : j.val + 1 = L := by omega
          rw [hjL, Nat.mod_self] at hadj
          omega
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right
      rcases Nat.eq_zero_or_pos i.val with hi | hi
      · rw [ringPred_val_of_eq_zero _ hi, hi]
        have h1 : L - 1 + 1 = L := by omega
        simp [h1]
      · rw [ringPred_val_of_pos _ hi]
        have h1 : i.val - 1 + 1 = i.val := by omega
        rw [h1, Nat.mod_eq_of_lt i.isLt]

/-- The bidirectional ring on `[N]` with self-loops and edges `i ↔ (i + 1) mod N`. -/
def bidirectionalRing (N : ℕ) : Digraph (Fin N) where
  Adj u v := u = v ∨ (u.val + 1) % N = v.val ∨ (v.val + 1) % N = u.val

theorem bidirectionalRing_adj {N : ℕ} (u v : Fin N) :
    (bidirectionalRing N).Adj u v ↔
      u = v ∨ (u.val + 1) % N = v.val ∨ (v.val + 1) % N = u.val := by rfl

theorem isReflexive_bidirectionalRing (N : ℕ) : IsReflexive (bidirectionalRing N) :=
  fun _ => Or.inl rfl

theorem isSymmetric_bidirectionalRing (N : ℕ) : IsSymmetric (bidirectionalRing N) := by
  intro u v h
  rcases h with rfl | h1 | h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)

theorem isStronglyConnected_bidirectionalRing {N : ℕ} (hN : 0 < N) :
    IsStronglyConnected (bidirectionalRing N) := by
  intro u v
  induction isStronglyConnected_directedRing hN u v with
  | refl => exact .refl
  | tail _ hab ih =>
    refine ih.tail ?_
    rcases hab with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h1)

private theorem inNeighbors_bidirectionalRing {N : ℕ} (hN : 3 ≤ N) {t : ℕ} (ht : 1 ≤ t)
    (i : Fin N) :
    inNeighbors (DynamicGraph.ofStatic (bidirectionalRing N) (isReflexive_bidirectionalRing N))
      (StartSchedule.synchronous N) t i =
      {i, ringPred (by omega) i, ringSucc (by omega) i} := by
  ext j
  rw [mem_inNeighbors, effectiveGraph_adj]
  simp only [StartSchedule.synchronous_activationTime, DynamicGraph.ofStatic_graph,
    bidirectionalRing_adj, Finset.mem_insert, Finset.mem_singleton, ht, true_and]
  constructor
  · rintro (rfl | h1 | h2)
    · exact Or.inl rfl
    · right; left
      apply Fin.ext
      rcases Nat.eq_zero_or_pos i.val with hi | hi
      · rw [ringPred_val_of_eq_zero _ hi]
        by_cases hj : j.val + 1 < N
        · rw [Nat.mod_eq_of_lt hj] at h1; omega
        · omega
      · rw [ringPred_val_of_pos _ hi]
        by_cases hj : j.val + 1 < N
        · rw [Nat.mod_eq_of_lt hj] at h1; omega
        · have hjN : j.val + 1 = N := by omega
          rw [hjN, Nat.mod_self] at h1; omega
    · right; right
      exact Fin.ext h2.symm
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · right; left
      rcases Nat.eq_zero_or_pos i.val with hi | hi
      · rw [ringPred_val_of_eq_zero _ hi, hi]
        have h1 : N - 1 + 1 = N := by omega
        simp [h1]
      · rw [ringPred_val_of_pos _ hi]
        have h1 : i.val - 1 + 1 = i.val := by omega
        rw [h1, Nat.mod_eq_of_lt i.isLt]
    · right; right
      rfl

/-! ### Theorem 1: Impossibility for self-stabilizing algorithms on static networks -/

/-- The second-order state recurrence $(q^r)_{r \in \mathbb{N}}$ of Equation (1) in
`main.tex:386-388`: $q^{r+2} = \tau(q^{r+1}, \{\!\{\sigma(q^{r+1}), \sigma(q^r)\}\!\})$. -/
def uniRec {Q M : Type*} (alg : Algorithm Q M) (q₀ q₁ : Q) : ℕ → Q
  | 0 => q₀
  | 1 => q₁
  | r + 2 =>
      alg.trans (uniRec alg q₀ q₁ (r + 1))
        (NonemptyMultiset.pair (alg.send (uniRec alg q₀ q₁ (r + 1)))
          (alg.send (uniRec alg q₀ q₁ r)))

@[simp]
theorem uniRec_zero {Q M : Type*} (alg : Algorithm Q M) (q₀ q₁ : Q) :
    uniRec alg q₀ q₁ 0 = q₀ := by rfl

@[simp]
theorem uniRec_one {Q M : Type*} (alg : Algorithm Q M) (q₀ q₁ : Q) :
    uniRec alg q₀ q₁ 1 = q₁ := by rfl

@[simp]
theorem uniRec_succ_succ {Q M : Type*} (alg : Algorithm Q M) (q₀ q₁ : Q) (r : ℕ) :
    uniRec alg q₀ q₁ (r + 2) =
      alg.trans (uniRec alg q₀ q₁ (r + 1))
        (NonemptyMultiset.pair (alg.send (uniRec alg q₀ q₁ (r + 1)))
          (alg.send (uniRec alg q₀ q₁ r))) := by rfl

private theorem uniRec_periodic_of_pair_eq {Q M : Type*} (alg : Algorithm Q M) (q₀ q₁ : Q)
    {a L : ℕ} (h0 : uniRec alg q₀ q₁ (a + L) = uniRec alg q₀ q₁ a)
    (h1 : uniRec alg q₀ q₁ (a + 1 + L) = uniRec alg q₀ q₁ (a + 1)) :
    ∀ r ≥ a, uniRec alg q₀ q₁ (r + L) = uniRec alg q₀ q₁ r := by
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | k + 2 =>
      have hk0 : uniRec alg q₀ q₁ (a + k + L) = uniRec alg q₀ q₁ (a + k) := ih k (by omega)
      have hk1 : uniRec alg q₀ q₁ (a + (k + 1) + L) = uniRec alg q₀ q₁ (a + (k + 1)) :=
        ih (k + 1) (by omega)
      have heq1 : a + (k + 2) + L = (a + k + L) + 2 := by omega
      have heq2 : a + (k + 2) = (a + k) + 2 := by omega
      rw [heq1, heq2, uniRec_succ_succ, uniRec_succ_succ]
      have hsucc : a + k + L + 1 = a + (k + 1) + L := by omega
      have hsucc' : a + k + 1 = a + (k + 1) := by omega
      rw [hsucc, hsucc', hk0, hk1]

/-- Ultimate periodicity of the second-order recurrence `uniRec` in a finite state space `Q`, with
period bounded by `|Q|^2`. -/
theorem exists_period_uniRec {Q M : Type*} [Finite Q] (alg : Algorithm Q M) (q₀ q₁ : Q) :
    ∃ ℓ L : ℕ, 1 ≤ ℓ ∧ 1 ≤ L ∧ L ≤ (Nat.card Q) ^ 2 ∧
      ∀ r ≥ ℓ - 1, uniRec alg q₀ q₁ (r + L) = uniRec alg q₀ q₁ r := by
  have : Fintype Q := Fintype.ofFinite Q
  let f : Fin ((Fintype.card Q) ^ 2 + 1) → Q × Q :=
    fun k => (uniRec alg q₀ q₁ k.val, uniRec alg q₀ q₁ (k.val + 1))
  have hcard : Fintype.card (Q × Q) < Fintype.card (Fin ((Fintype.card Q) ^ 2 + 1)) := by
    simp [Fintype.card_prod, sq]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hneq : i.val ≠ j.val := fun h => hij (Fin.ext h)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hfeq.symm hneq.symm (by omega)
  have h0 : uniRec alg q₀ q₁ i.val = uniRec alg q₀ q₁ j.val := congrArg Prod.fst hfeq
  have h1 : uniRec alg q₀ q₁ (i.val + 1) = uniRec alg q₀ q₁ (j.val + 1) := congrArg Prod.snd hfeq
  refine ⟨i.val + 1, j.val - i.val, by omega, by omega, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    omega
  · refine uniRec_periodic_of_pair_eq alg q₀ q₁ ?_ ?_
    · simp only [Nat.add_sub_cancel]
      have hj : i.val + (j.val - i.val) = j.val := by omega
      rw [hj, h0]
    · simp only [Nat.add_sub_cancel]
      have hj : i.val + 1 + (j.val - i.val) = j.val + 1 := by omega
      rw [hj, h1]

private theorem exec_directedRing_eq_uniRec {Q M : Type*} (alg : Algorithm Q M) (q₀ q₁ : Q)
    {ℓ K : ℕ} (hℓ : 1 ≤ ℓ) (hK : 2 ≤ K)
    (hper : ∀ r ≥ ℓ - 1, uniRec alg q₀ q₁ (r + K) = uniRec alg q₀ q₁ r) :
    ∀ t : ℕ, ∀ i : Fin K,
      staticExec alg (directedRing K) (isReflexive_directedRing K)
        (fun j => uniRec alg q₀ q₁ (j.val + ℓ)) t i =
      uniRec alg q₀ q₁ (i.val + ℓ + t) := by
  intro t
  induction t with
  | zero =>
    intro i
    simp
  | succ t ih =>
    intro i
    rw [staticExec_succ]
    have hrec : receivedMsgs alg
        (DynamicGraph.ofStatic (directedRing K) (isReflexive_directedRing K))
        (StartSchedule.synchronous K) (t + 1)
        (staticExec alg (directedRing K) (isReflexive_directedRing K)
          (fun j => uniRec alg q₀ q₁ (j.val + ℓ)) t) i (by simp) =
      NonemptyMultiset.pair
        (alg.send (uniRec alg q₀ q₁ (i.val + ℓ + t)))
        (alg.send (uniRec alg q₀ q₁ (i.val + ℓ + t - 1))) := by
      rw [receivedMsgs_pair alg _ _ _ _ i (ringPred (by omega) i) (by simp)
        (ringPred_ne_self hK i).symm (inNeighbors_directedRing hK (by omega) i)]
      congr 1
      · rw [ih i]
      · rw [ih (ringPred (by omega) i)]
        congr 1
        rcases Nat.eq_zero_or_pos i.val with hi | hi
        · rw [ringPred_val_of_eq_zero _ hi, hi]
          have h1 : K - 1 + ℓ + t = (0 + ℓ + t - 1) + K := by omega
          rw [h1]
          exact hper (0 + ℓ + t - 1) (by omega)
        · rw [ringPred_val_of_pos _ hi]
          congr 1
          omega
    change alg.trans (staticExec alg (directedRing K) (isReflexive_directedRing K)
      (fun j => uniRec alg q₀ q₁ (j.val + ℓ)) t i) _ = _
    rw [hrec, ih i]
    have hstep : i.val + ℓ + (t + 1) = (i.val + ℓ + t - 1) + 2 := by omega
    have hstep' : i.val + ℓ + t = (i.val + ℓ + t - 1) + 1 := by omega
    rw [hstep, uniRec_succ_succ, ← hstep']

/-- **Theorem 1** (`thm:no_self_stab`, `main.tex:376-380`): For any period $P > 1$, no
self-stabilizing bounded-memory algorithm solves the mod-$P$ synchronization problem in the class
$\mathcal{C}^*$ of static strongly connected networks. -/
theorem no_self_stabilizing_static_sync {Q M : Type*} [Finite Q] {alg : Algorithm Q M} {P : ℕ}
    (hP : 1 < P) (hss : alg.IsSelfStabilizing) :
    ¬ SolvesStaticSync alg P := by
  intro hsolve
  obtain ⟨q₀, _⟩ := alg.initStates_nonempty
  obtain ⟨ℓ, L, hℓ, hL, _, hper⟩ := exists_period_uniRec alg q₀ q₀
  let K : ℕ := 2 * L
  have hK : 2 ≤ K := by omega
  have hperK : ∀ r ≥ ℓ - 1, uniRec alg q₀ q₀ (r + K) = uniRec alg q₀ q₀ r := by
    intro r hr
    have h1 : r + K = (r + L) + L := by omega
    rw [h1, hper (r + L) (by omega), hper r hr]
  let init : Fin K → Q := fun j => uniRec alg q₀ q₀ (j.val + ℓ)
  have hsync := hsolve K (by omega) (directedRing K) (isReflexive_directedRing K)
    (isStronglyConnected_directedRing (by omega)) init
    (fun j => alg.mem_initStates_of_isSelfStabilizing hss (init j))
  refine not_achievesSync_of_frequently_shifted hP
    (i := (⟨0, by omega⟩ : Fin K)) (j := (⟨1, by omega⟩ : Fin K)) (fun t₀ => ⟨t₀, le_rfl, ?_⟩)
    hsync
  rw [exec_directedRing_eq_uniRec alg q₀ q₀ hℓ hK hperK (t₀ + 1) ⟨0, by omega⟩,
    exec_directedRing_eq_uniRec alg q₀ q₀ hℓ hK hperK t₀ ⟨1, by omega⟩]
  congr 1
  dsimp only
  omega

/-! ### Theorem 2: Impossibility with bidirectional links -/

/-- Auxiliary coupled state triple `(p^r, q^r, q^{r+1})` generating the two sequences $(p^r)$ and
$(q^r)$ in the proof of Theorem 2 (`main.tex:517-520`). -/
def biTriple {Q M : Type*} (alg : Algorithm Q M) (p₀ q₀ q₁ : Q) : ℕ → Q × Q × Q
  | 0 => (p₀, q₀, q₁)
  | r + 1 =>
      let t := biTriple alg p₀ q₀ q₁ r
      let p' := alg.trans t.1
        (NonemptyMultiset.triple (alg.send t.2.1) (alg.send t.1) (alg.send t.2.2))
      let q'' := alg.trans t.2.2
        (NonemptyMultiset.triple (alg.send t.1) (alg.send t.2.2) (alg.send p'))
      (p', t.2.2, q'')

/-- The sequence $(p^r)_{r \in \mathbb{N}}$ of Theorem 2. -/
def biP {Q M : Type*} (alg : Algorithm Q M) (p₀ q₀ q₁ : Q) (r : ℕ) : Q :=
  (biTriple alg p₀ q₀ q₁ r).1

/-- The sequence $(q^r)_{r \in \mathbb{N}}$ of Theorem 2. -/
def biQ {Q M : Type*} (alg : Algorithm Q M) (p₀ q₀ q₁ : Q) (r : ℕ) : Q :=
  (biTriple alg p₀ q₀ q₁ r).2.1

private theorem biTriple_snd_snd {Q M : Type*} (alg : Algorithm Q M) (p₀ q₀ q₁ : Q) (r : ℕ) :
    (biTriple alg p₀ q₀ q₁ r).2.2 = biQ alg p₀ q₀ q₁ (r + 1) := by
  rfl

private theorem biP_succ {Q M : Type*} (alg : Algorithm Q M) (p₀ q₀ q₁ : Q) (r : ℕ) :
    biP alg p₀ q₀ q₁ (r + 1) =
      alg.trans (biP alg p₀ q₀ q₁ r)
        (NonemptyMultiset.triple
          (alg.send (biQ alg p₀ q₀ q₁ r))
          (alg.send (biP alg p₀ q₀ q₁ r))
          (alg.send (biQ alg p₀ q₀ q₁ (r + 1)))) := by
  rfl

private theorem biQ_succ_succ {Q M : Type*} (alg : Algorithm Q M) (p₀ q₀ q₁ : Q) (r : ℕ) :
    biQ alg p₀ q₀ q₁ (r + 2) =
      alg.trans (biQ alg p₀ q₀ q₁ (r + 1))
        (NonemptyMultiset.triple
          (alg.send (biP alg p₀ q₀ q₁ r))
          (alg.send (biQ alg p₀ q₀ q₁ (r + 1)))
          (alg.send (biP alg p₀ q₀ q₁ (r + 1)))) := by
  rfl

private theorem biTriple_periodic_of_eq {Q M : Type*} (alg : Algorithm Q M) (p₀ q₀ q₁ : Q)
    {a L : ℕ} (heq : biTriple alg p₀ q₀ q₁ (a + L) = biTriple alg p₀ q₀ q₁ a) :
    ∀ r ≥ a, biTriple alg p₀ q₀ q₁ (r + L) = biTriple alg p₀ q₀ q₁ r := by
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => simpa using heq
  | succ k ih =>
    have h1 : a + (k + 1) + L = (a + k + L) + 1 := by omega
    have h2 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1, h2]
    dsimp only [biTriple]
    rw [ih]

/-- Ultimate periodicity of the coupled sequences `(p^r, q^r)` in a finite state space. -/
theorem exists_period_biSeq {Q M : Type*} [Finite Q] (alg : Algorithm Q M) (p₀ q₀ q₁ : Q) :
    ∃ ℓ L : ℕ, 1 ≤ ℓ ∧ 1 ≤ L ∧
      ∀ r ≥ ℓ - 1,
        biP alg p₀ q₀ q₁ (r + L) = biP alg p₀ q₀ q₁ r ∧
        biQ alg p₀ q₀ q₁ (r + L) = biQ alg p₀ q₀ q₁ r := by
  have : Fintype Q := Fintype.ofFinite Q
  let f : Fin ((Fintype.card Q) ^ 3 + 1) → Q × Q × Q :=
    fun k => biTriple alg p₀ q₀ q₁ k.val
  have hcard : Fintype.card (Q × Q × Q) < Fintype.card (Fin ((Fintype.card Q) ^ 3 + 1)) := by
    simp [Fintype.card_prod]
    ring_nf
    omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hneq : i.val ≠ j.val := fun h => hij (Fin.ext h)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hfeq.symm hneq.symm (by omega)
  have hstep : biTriple alg p₀ q₀ q₁ (i.val + (j.val - i.val)) = biTriple alg p₀ q₀ q₁ i.val := by
    have hj : i.val + (j.val - i.val) = j.val := by omega
    rw [hj]
    exact hfeq.symm
  have hper := biTriple_periodic_of_eq alg p₀ q₀ q₁ hstep
  refine ⟨i.val + 1, j.val - i.val, by omega, by omega, fun r hr => ?_⟩
  have htr := hper r (by omega)
  exact ⟨congrArg Prod.fst htr, congrArg (fun x => x.2.1) htr⟩

private theorem multiset_triple_perm_mid {M : Type*} (a b c : M) :
    NonemptyMultiset.triple b a c = NonemptyMultiset.triple a b c := by
  ext
  simp only [NonemptyMultiset.triple_val, Multiset.insert_eq_cons]
  exact Multiset.cons_swap b a {c}

private theorem exec_bidirectionalRing_eq_biSeq {Q M : Type*} (alg : Algorithm Q M)
    (p₀ q₀ q₁ : Q) {ℓ K : ℕ} (hℓ : 1 ≤ ℓ) (hK : 2 ≤ K)
    (hper : ∀ r ≥ ℓ - 1,
      biP alg p₀ q₀ q₁ (r + K) = biP alg p₀ q₀ q₁ r ∧
      biQ alg p₀ q₀ q₁ (r + K) = biQ alg p₀ q₀ q₁ r) :
    ∀ t : ℕ, ∀ i : Fin (2 * K),
      staticExec alg (bidirectionalRing (2 * K)) (isReflexive_bidirectionalRing (2 * K))
        (fun j => if j.val % 2 = 0 then biQ alg p₀ q₀ q₁ (ℓ + j.val / 2)
                  else biP alg p₀ q₀ q₁ (ℓ + j.val / 2)) t i =
      if i.val % 2 = 0 then biQ alg p₀ q₀ q₁ (ℓ + i.val / 2 + t)
      else biP alg p₀ q₀ q₁ (ℓ + i.val / 2 + t) := by
  intro t
  induction t with
  | zero =>
    intro i
    simp
  | succ t ih =>
    intro i
    have h2K : 3 ≤ 2 * K := by omega
    rw [staticExec_succ]
    have hmsgs := receivedMsgs_triple alg
      (DynamicGraph.ofStatic (bidirectionalRing (2 * K)) (isReflexive_bidirectionalRing (2 * K)))
      (StartSchedule.synchronous (2 * K)) (t + 1)
      (staticExec alg (bidirectionalRing (2 * K)) (isReflexive_bidirectionalRing (2 * K))
        (fun j => if j.val % 2 = 0 then biQ alg p₀ q₀ q₁ (ℓ + j.val / 2)
                  else biP alg p₀ q₀ q₁ (ℓ + j.val / 2)) t)
      i (ringPred (by omega) i) (ringSucc (by omega) i) (by simp)
      (ringPred_ne_self (by omega) i).symm (ringSucc_ne_self (by omega) i).symm
      (ringPred_ne_ringSucc h2K i) (inNeighbors_bidirectionalRing h2K (by omega) i)
    change alg.trans (staticExec alg (bidirectionalRing (2 * K))
      (isReflexive_bidirectionalRing (2 * K))
      (fun j => if j.val % 2 = 0 then biQ alg p₀ q₀ q₁ (ℓ + j.val / 2)
                else biP alg p₀ q₀ q₁ (ℓ + j.val / 2)) t i) _ = _
    rw [hmsgs, ih i, ih (ringPred (by omega) i), ih (ringSucc (by omega) i)]
    by_cases heven : i.val % 2 = 0
    · -- Even node i = 2k: pred is odd (2k-1 mod 2K), succ is odd (2k+1)
      have hsucc_val : (ringSucc (by omega) i).val = i.val + 1 :=
        ringSucc_val_of_lt (by omega) (by omega)
      have hsucc_odd : (ringSucc (by omega) i).val % 2 ≠ 0 := by omega
      have hsucc_div : (ringSucc (by omega) i).val / 2 = i.val / 2 := by omega
      have hpred_eq :
          (if (ringPred (by omega) i).val % 2 = 0
            then biQ alg p₀ q₀ q₁ (ℓ + (ringPred (by omega) i).val / 2 + t)
            else biP alg p₀ q₀ q₁ (ℓ + (ringPred (by omega) i).val / 2 + t)) =
          biP alg p₀ q₀ q₁ (ℓ + i.val / 2 + t - 1) := by
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · have hpv := ringPred_val_of_eq_zero (L := 2 * K) (by omega) hi0
          have hpodd : (ringPred (by omega) i).val % 2 ≠ 0 := by omega
          have hpdiv : (ringPred (by omega) i).val / 2 = K - 1 := by omega
          simp only [hpodd, ↓reduceIte, hpdiv]
          have hidx : ℓ + (K - 1) + t = (ℓ + i.val / 2 + t - 1) + K := by omega
          rw [hidx]
          exact (hper (ℓ + i.val / 2 + t - 1) (by omega)).1
        · have hpv := ringPred_val_of_pos (by omega) hipos
          have hpodd : (ringPred (by omega) i).val % 2 ≠ 0 := by omega
          have hpdiv : (ringPred (by omega) i).val / 2 = i.val / 2 - 1 := by omega
          simp only [hpodd, ↓reduceIte, hpdiv]
          congr 1
          omega
      simp only [heven, hsucc_odd, ↓reduceIte, hsucc_div]
      rw [hpred_eq, multiset_triple_perm_mid]
      have hr : ℓ + i.val / 2 + (t + 1) = (ℓ + i.val / 2 + t - 1) + 2 := by omega
      have hr' : ℓ + i.val / 2 + t = (ℓ + i.val / 2 + t - 1) + 1 := by omega
      rw [hr, biQ_succ_succ, ← hr']
    · -- Odd node i = 2k + 1: pred is even (2k), succ is even (2k + 2 mod 2K)
      have hpred_val : (ringPred (by omega) i).val = i.val - 1 :=
        ringPred_val_of_pos (by omega) (by omega)
      have hpred_even : (ringPred (by omega) i).val % 2 = 0 := by omega
      have hpred_div : (ringPred (by omega) i).val / 2 = i.val / 2 := by omega
      have hsucc_eq :
          (if (ringSucc (by omega) i).val % 2 = 0
            then biQ alg p₀ q₀ q₁ (ℓ + (ringSucc (by omega) i).val / 2 + t)
            else biP alg p₀ q₀ q₁ (ℓ + (ringSucc (by omega) i).val / 2 + t)) =
          biQ alg p₀ q₀ q₁ (ℓ + i.val / 2 + t + 1) := by
        by_cases hlt : i.val + 1 < 2 * K
        · have hsv := ringSucc_val_of_lt (by omega) hlt
          have hseven : (ringSucc (by omega) i).val % 2 = 0 := by omega
          have hsdiv : (ringSucc (by omega) i).val / 2 = i.val / 2 + 1 := by omega
          simp only [hseven, ↓reduceIte, hsdiv]
          congr 1
          omega
        · have hil : i.val + 1 = 2 * K := by omega
          have hsv := ringSucc_val_of_eq_last (L := 2 * K) (by omega) hil
          have hseven : (ringSucc (by omega) i).val % 2 = 0 := by omega
          have hsdiv : (ringSucc (by omega) i).val / 2 = 0 := by omega
          simp only [hseven, ↓reduceIte, hsdiv]
          have hidx : ℓ + i.val / 2 + t + 1 = (ℓ + 0 + t) + K := by omega
          rw [hidx]
          exact ((hper (ℓ + 0 + t) (by omega)).2).symm
      simp only [heven, hpred_even, ↓reduceIte, hpred_div]
      rw [hsucc_eq, multiset_triple_perm_mid]
      have hr : ℓ + i.val / 2 + (t + 1) = (ℓ + i.val / 2 + t) + 1 := by omega
      rw [hr, biP_succ]

/-- **Theorem 2** (`thm:lowerbounds`, `main.tex:507-511`): For any period $P > 1$, no
self-stabilizing bounded-memory algorithm solves the mod-$P$ synchronization problem in the class
$\mathcal{C}^*_{\mathrm{sym}}$ of static strongly connected networks with bidirectional links. -/
theorem no_self_stabilizing_static_sym_sync {Q M : Type*} [Finite Q] {alg : Algorithm Q M} {P : ℕ}
    (hP : 1 < P) (hss : alg.IsSelfStabilizing) :
    ¬ SolvesStaticSymSync alg P := by
  intro hsolve
  obtain ⟨q₀, _⟩ := alg.initStates_nonempty
  obtain ⟨ℓ, L, hℓ, hL, hper⟩ := exists_period_biSeq alg q₀ q₀ q₀
  let K : ℕ := 2 * L
  have hK : 2 ≤ K := by omega
  have hperK : ∀ r ≥ ℓ - 1,
      biP alg q₀ q₀ q₀ (r + K) = biP alg q₀ q₀ q₀ r ∧
      biQ alg q₀ q₀ q₀ (r + K) = biQ alg q₀ q₀ q₀ r := by
    intro r hr
    have h1 : r + K = (r + L) + L := by omega
    rw [h1]
    exact ⟨(hper (r + L) (by omega)).1.trans (hper r hr).1,
      (hper (r + L) (by omega)).2.trans (hper r hr).2⟩
  let init : Fin (2 * K) → Q :=
    fun j => if j.val % 2 = 0 then biQ alg q₀ q₀ q₀ (ℓ + j.val / 2)
             else biP alg q₀ q₀ q₀ (ℓ + j.val / 2)
  have hsync := hsolve (2 * K) (by omega) (bidirectionalRing (2 * K))
    (isReflexive_bidirectionalRing (2 * K))
    (isStronglyConnected_bidirectionalRing (by omega))
    (isSymmetric_bidirectionalRing (2 * K))
    init (fun j => alg.mem_initStates_of_isSelfStabilizing hss (init j))
  refine not_achievesSync_of_frequently_shifted hP
    (i := (⟨0, by omega⟩ : Fin (2 * K))) (j := (⟨2, by omega⟩ : Fin (2 * K)))
    (fun t₀ => ⟨t₀, le_rfl, ?_⟩) hsync
  rw [exec_bidirectionalRing_eq_biSeq alg q₀ q₀ q₀ hℓ hK hperK (t₀ + 1) ⟨0, by omega⟩,
    exec_bidirectionalRing_eq_biSeq alg q₀ q₀ q₀ hℓ hK hperK t₀ ⟨2, by omega⟩]
  simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.add_zero, Nat.mod_self,
    Nat.div_self (by norm_num : 0 < 2)]
  congr 1
  omega

/-! ### Theorem 3: Lower bounds for self-stabilizing synchronization in $\mathcal{C}^*_{\le n}$ -/

private theorem exec_directedRing_prefix_eq_uniRec {Q M : Type*} (alg : Algorithm Q M) (q₀ : Q)
    {n : ℕ} (hn : 2 ≤ n) :
    ∀ t < n, ∀ i : Fin n, t ≤ i.val →
      staticExec alg (directedRing n) (isReflexive_directedRing n)
        (fun j => uniRec alg q₀ q₀ j.val) t i =
      uniRec alg q₀ q₀ (i.val + t) := by
  intro t
  induction t with
  | zero =>
    intro _ i _
    simp
  | succ t ih =>
    intro ht i hi
    rw [staticExec_succ]
    have hipos : 0 < i.val := by omega
    have hpred_val : (ringPred (by omega) i).val = i.val - 1 :=
      ringPred_val_of_pos (by omega) hipos
    have hmsgs : receivedMsgs alg
        (DynamicGraph.ofStatic (directedRing n) (isReflexive_directedRing n))
        (StartSchedule.synchronous n) (t + 1)
        (staticExec alg (directedRing n) (isReflexive_directedRing n)
          (fun j => uniRec alg q₀ q₀ j.val) t) i (by simp) =
      NonemptyMultiset.pair
        (alg.send (uniRec alg q₀ q₀ (i.val + t)))
        (alg.send (uniRec alg q₀ q₀ (i.val + t - 1))) := by
      rw [receivedMsgs_pair alg _ _ _ _ i (ringPred (by omega) i) (by simp)
        (ringPred_ne_self hn i).symm (inNeighbors_directedRing hn (by omega) i)]
      congr 1
      · rw [ih (by omega) i (by omega)]
      · rw [ih (by omega) (ringPred (by omega) i) (by rw [hpred_val]; omega), hpred_val]
        congr 2
        omega
    change alg.trans (staticExec alg (directedRing n) (isReflexive_directedRing n)
      (fun j => uniRec alg q₀ q₀ j.val) t i) _ = _
    rw [hmsgs, ih (by omega) i (by omega)]
    have hstep : i.val + (t + 1) = (i.val + t - 1) + 2 := by omega
    have hstep' : i.val + t = (i.val + t - 1) + 1 := by omega
    rw [hstep, uniRec_succ_succ, ← hstep']

/-- **Theorem 3, runtime claim** (`thm:lowerboundSS`, `main.tex:562-567, 583-601`): For any
positive integer $n$, period $P > 1$, and self-stabilizing algorithm `alg`, there exists a static
strongly connected network in $\mathcal{C}^*_{\le n}$ (specifically the directed ring of size $n$)
and an initial state such that synchronization cannot be achieved before round $n - 2$. -/
theorem self_stabilizing_sync_time_ge {Q M : Type*} {alg : Algorithm Q M} {P n : ℕ}
    (hP : 1 < P) (hn : 0 < n) (hss : alg.IsSelfStabilizing) :
    ∃ (G : Digraph (Fin n)) (hrefl : IsReflexive G),
      IsStronglyConnected G ∧
      ∃ init : Fin n → Q, (∀ i, init i ∈ alg.initStates) ∧
        ∀ t₀ : ℕ, SynchronizedFrom alg P (staticExec alg G hrefl init) t₀ → n - 2 ≤ t₀ := by
  obtain ⟨q₀, _⟩ := alg.initStates_nonempty
  refine ⟨directedRing n, isReflexive_directedRing n, isStronglyConnected_directedRing hn,
    fun j => uniRec alg q₀ q₀ j.val,
    fun j => alg.mem_initStates_of_isSelfStabilizing hss _, fun t₀ ht₀ => ?_⟩
  by_cases hn3 : n < 3
  · omega
  · by_contra hlt
    push Not at hlt
    have heq :
        staticExec alg (directedRing n) (isReflexive_directedRing n)
          (fun j => uniRec alg q₀ q₀ j.val) ((n - 3) + 1) ⟨n - 2, by omega⟩ =
        staticExec alg (directedRing n) (isReflexive_directedRing n)
          (fun j => uniRec alg q₀ q₀ j.val) (n - 3) ⟨n - 1, by omega⟩ := by
      have h1 : (n - 3) + 1 = n - 2 := by omega
      rw [h1,
        exec_directedRing_prefix_eq_uniRec alg q₀ (by omega) (n - 2) (by omega)
          ⟨n - 2, by omega⟩ (by dsimp; omega),
        exec_directedRing_prefix_eq_uniRec alg q₀ (by omega) (n - 3) (by omega)
          ⟨n - 1, by omega⟩ (by dsimp; omega)]
      congr 1
      dsimp only
      omega
    exact not_synchronizedFrom_of_shifted hP (by omega : t₀ ≤ n - 3) heq ht₀

/-- Corollary of Theorem 3 (runtime claim): any uniform worst-case synchronization time `T` for a
self-stabilizing algorithm on $\mathcal{C}^*_{\le n}$ satisfies `n - 2 ≤ T`. -/
theorem self_stabilizing_worst_case_time_ge {Q M : Type*} {alg : Algorithm Q M} {P n T : ℕ}
    (hP : 1 < P) (hn : 0 < n) (hss : alg.IsSelfStabilizing)
    (hT : ∀ (m : ℕ), 0 < m → m ≤ n → ∀ (G : Digraph (Fin m)) (hrefl : IsReflexive G),
      IsStronglyConnected G →
      ∀ (init : Fin m → Q), (∀ i, init i ∈ alg.initStates) →
        SynchronizedFrom alg P (staticExec alg G hrefl init) T) :
    n - 2 ≤ T := by
  obtain ⟨G, hrefl, hsc, init, hinit, hbound⟩ := self_stabilizing_sync_time_ge hP hn hss
  exact hbound T (hT n hn le_rfl G hrefl hsc init hinit)

/-! #### Repaired Theorem 3 state lower bound ($|\mathcal{Q}|^2 \ge n + 1$) -/

private theorem one_node_card_ge_two {Q M : Type*} [Finite Q] {alg : Algorithm Q M} {P : ℕ}
    (hP : 1 < P) (hss : alg.IsSelfStabilizing) (hsolve : SolvesStaticSyncLe alg P 1) :
    2 ≤ Nat.card Q := by
  by_contra hlt
  obtain ⟨q₀, _⟩ := alg.initStates_nonempty
  have hpos : 0 < Nat.card Q := Nat.card_pos_iff.mpr ⟨⟨q₀⟩, inferInstance⟩
  have hcard1 : Nat.card Q = 1 := by omega
  have hsub : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp hcard1).1
  have hsync := hsolve 1 (by omega) le_rfl (directedRing 1) (isReflexive_directedRing 1)
    (isStronglyConnected_directedRing (by omega)) (fun _ => q₀)
    (fun _ => alg.mem_initStates_of_isSelfStabilizing hss q₀)
  exact not_achievesSync_of_const hP (i := ⟨0, by omega⟩) (q := q₀)
    (fun t => Subsingleton.elim _ q₀) hsync

/-- **Repaired Theorem 3, state lower bound** (`thm:lowerboundSS`, `main.tex:562-581`): Because the
recurrence $(q^r)$ in the proof of Theorem 1 is second-order, its minimal period $L$ is bounded by
$|\mathcal{Q}|^2$ rather than $|\mathcal{Q}|$. Consequently, the paper's proof establishes
$|\mathcal{Q}|^2 \ge n + 1$ for any self-stabilizing algorithm solving mod-$P$ synchronization in
$\mathcal{C}^*_{\le n}$. -/
theorem self_stabilizing_card_sq_ge {Q M : Type*} [Finite Q] {alg : Algorithm Q M} {P n : ℕ}
    (hP : 1 < P) (hn : 0 < n) (hss : alg.IsSelfStabilizing)
    (hsolve : SolvesStaticSyncLe alg P n) :
    n + 1 ≤ (Nat.card Q) ^ 2 := by
  by_cases hn1 : n = 1
  · subst hn1
    have h2 : 2 ≤ Nat.card Q := one_node_card_ge_two hP hss hsolve
    nlinarith
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨q₀, _⟩ := alg.initStates_nonempty
    obtain ⟨ℓ, L, hℓ, hL, hLsq, hper⟩ := exists_period_uniRec alg q₀ q₀
    by_cases hL1 : L = 1
    · -- Period 1 gives a fixed point on the 2-node directed ring, contradicting hsolve.
      subst hL1
      have hfix : uniRec alg q₀ q₀ (ℓ + 1) = uniRec alg q₀ q₀ ℓ := hper ℓ (by omega)
      have hfix' : uniRec alg q₀ q₀ ℓ = uniRec alg q₀ q₀ (ℓ - 1) := by
        have := hper (ℓ - 1) le_rfl
        have hsub : ℓ - 1 + 1 = ℓ := by omega
        rwa [hsub] at this
      let q : Q := uniRec alg q₀ q₀ ℓ
      have hstep : alg.trans q (NonemptyMultiset.pair (alg.send q) (alg.send q)) = q := by
        have h2 : uniRec alg q₀ q₀ ((ℓ - 1) + 2) = uniRec alg q₀ q₀ (ℓ + 1) := by
          congr 1; omega
        have h1 : (ℓ - 1) + 1 = ℓ := by omega
        calc alg.trans q (NonemptyMultiset.pair (alg.send q) (alg.send q))
            = uniRec alg q₀ q₀ ((ℓ - 1) + 2) := by
                rw [uniRec_succ_succ, h1, ← hfix']
          _ = uniRec alg q₀ q₀ (ℓ + 1) := h2
          _ = q := hfix
      let init : Fin 2 → Q := fun _ => q
      have hconst : ∀ t : ℕ, ∀ i : Fin 2,
          staticExec alg (directedRing 2) (isReflexive_directedRing 2) init t i = q := by
        intro t
        induction t with
        | zero => intro i; exact staticExec_zero _ _ _ _ i
        | succ t ih =>
          intro i
          rw [staticExec_succ]
          have hmsgs : receivedMsgs alg
              (DynamicGraph.ofStatic (directedRing 2) (isReflexive_directedRing 2))
              (StartSchedule.synchronous 2) (t + 1)
              (staticExec alg (directedRing 2) (isReflexive_directedRing 2) init t) i (by simp) =
            NonemptyMultiset.pair (alg.send q) (alg.send q) := by
            rw [receivedMsgs_pair alg _ _ _ _ i (ringPred (by omega) i) (by simp)
              (ringPred_ne_self le_rfl i).symm (inNeighbors_directedRing le_rfl (by omega) i),
              ih i, ih (ringPred (by omega) i)]
          change alg.trans (staticExec alg (directedRing 2) (isReflexive_directedRing 2)
            init t i) _ = q
          rw [hmsgs, ih i, hstep]
      have hsync := hsolve 2 (by omega) hn2 (directedRing 2) (isReflexive_directedRing 2)
        (isStronglyConnected_directedRing (by omega)) init
        (fun _ => alg.mem_initStates_of_isSelfStabilizing hss q)
      exact False.elim (not_achievesSync_of_const hP (i := ⟨0, by omega⟩) (q := q)
        (fun t => hconst t ⟨0, by omega⟩) hsync)
    · -- Period L ≥ 2: if L ≤ n then the directed ring of size L is in C^*_{≤ n}.
      have hL2 : 2 ≤ L := by omega
      by_contra hlt
      have hLn : L ≤ n := by omega
      let init : Fin L → Q := fun j => uniRec alg q₀ q₀ (j.val + ℓ)
      have hsync := hsolve L (by omega) hLn (directedRing L) (isReflexive_directedRing L)
        (isStronglyConnected_directedRing (by omega)) init
        (fun j => alg.mem_initStates_of_isSelfStabilizing hss (init j))
      refine not_achievesSync_of_frequently_shifted hP
        (i := (⟨0, by omega⟩ : Fin L)) (j := (⟨1, by omega⟩ : Fin L))
        (fun t₀ => ⟨t₀, le_rfl, ?_⟩) hsync
      rw [exec_directedRing_eq_uniRec alg q₀ q₀ hℓ hL2 hper (t₀ + 1) ⟨0, by omega⟩,
        exec_directedRing_eq_uniRec alg q₀ q₀ hℓ hL2 hper t₀ ⟨1, by omega⟩]
      congr 1
      dsimp only
      omega

/-- Cardinality-generalized version of `self_stabilizing_card_sq_ge` using `ENat.card`, which
requires no `[Finite Q]` assumption. -/
theorem self_stabilizing_enatCard_sq_ge {Q M : Type*} {alg : Algorithm Q M} {P n : ℕ}
    (hP : 1 < P) (hn : 0 < n) (hss : alg.IsSelfStabilizing)
    (hsolve : SolvesStaticSyncLe alg P n) :
    ((n + 1 : ℕ) : ENat) ≤ (ENat.card Q) ^ 2 := by
  by_cases hfin : Finite Q
  · rw [ENat.card_eq_coe_natCard]
    exact_mod_cast self_stabilizing_card_sq_ge hP hn hss hsolve
  · have : Infinite Q := not_finite_iff_infinite.mp hfin
    rw [ENat.card_eq_top_of_infinite]
    simp

/-! #### Refutation of the literal $|\mathcal{Q}| \ge n + 1$ claim in Theorem 3 -/

/-- Explicit 2-state self-stabilizing algorithm for mod-2 synchronization on
$\mathcal{C}^*_{\le 2}$. On any incoming multiset containing both `0` and `1`, a node resets to
`0`; otherwise it toggles `0 ↔ 1`. -/
def twoStateSyncAlg : Algorithm (Fin 2) (Fin 2) where
  initStates := Set.univ
  initStates_nonempty := ⟨0, trivial⟩
  send := id
  trans q M :=
    if (0 : Fin 2) ∈ M.val ∧ (1 : Fin 2) ∈ M.val then 0
    else if q = 0 then 1 else 0
  clock q := (q.val : ℤ)

theorem twoStateSyncAlg_isSelfStabilizing : twoStateSyncAlg.IsSelfStabilizing := by rfl

private theorem twoStateSyncAlg_step_eq {m : ℕ} {G : Digraph (Fin m)} [DecidableRel G.Adj]
    (hrefl : IsReflexive G) (init : Fin m → Fin 2) (t : ℕ) (i : Fin m) :
    staticExec twoStateSyncAlg G hrefl init (t + 1) i =
      let s := staticExec twoStateSyncAlg G hrefl init t
      if (∃ u, G.Adj u i ∧ s u = 0) ∧ (∃ u, G.Adj u i ∧ s u = 1) then 0
      else if s i = 0 then 1 else 0 := by
  rw [staticExec_succ]
  have hmem : ∀ c : Fin 2,
      c ∈ (receivedMsgs twoStateSyncAlg (DynamicGraph.ofStatic G hrefl)
        (StartSchedule.synchronous m) (t + 1) (staticExec twoStateSyncAlg G hrefl init t)
        i (by simp)).val ↔
      ∃ u, G.Adj u i ∧ staticExec twoStateSyncAlg G hrefl init t u = c := by
    intro c
    rw [receivedMsgs_val, Multiset.mem_map]
    constructor
    · rintro ⟨u, hu, hcu⟩
      have hu' : u ∈ inNeighbors (DynamicGraph.ofStatic G hrefl) (StartSchedule.synchronous m)
          (t + 1) i := hu
      rw [mem_inNeighbors, effectiveGraph_adj, DynamicGraph.ofStatic_graph] at hu'
      exact ⟨u, hu'.2.2, hcu⟩
    · rintro ⟨u, hadj, hcu⟩
      refine ⟨u, ?_, hcu⟩
      change u ∈ inNeighbors (DynamicGraph.ofStatic G hrefl) (StartSchedule.synchronous m)
        (t + 1) i
      rw [mem_inNeighbors, effectiveGraph_adj, DynamicGraph.ofStatic_graph]
      exact ⟨by simp, by simp, hadj⟩
  change (if (0 : Fin 2) ∈ (receivedMsgs _ _ _ _ _ _ _).val ∧
      (1 : Fin 2) ∈ (receivedMsgs _ _ _ _ _ _ _).val then (0 : Fin 2)
    else if staticExec twoStateSyncAlg G hrefl init t i = 0 then 1 else 0) = _
  simp only [hmem]

private theorem twoStateSyncAlg_const_sync {m : ℕ} {G : Digraph (Fin m)} (hrefl : IsReflexive G)
    (init : Fin m → Fin 2) {t₀ : ℕ} {b : Fin 2}
    (hconst : ∀ i : Fin m, staticExec twoStateSyncAlg G hrefl init t₀ i = b) :
    SynchronizedFrom twoStateSyncAlg 2 (staticExec twoStateSyncAlg G hrefl init) t₀ := by
  classical
  have htoggle : ∀ k : ℕ, ∀ i : Fin m,
      staticExec twoStateSyncAlg G hrefl init (t₀ + k) i =
        if (b.val + k) % 2 = 0 then 0 else 1 := by
    intro k
    induction k with
    | zero =>
      intro i
      rw [Nat.add_zero, hconst i]
      fin_cases b <;> simp
    | succ k ih =>
      intro i
      rw [← Nat.add_assoc, twoStateSyncAlg_step_eq]
      by_cases hp : (b.val + k) % 2 = 0
      · have hno1 : ¬ ∃ u, G.Adj u i ∧
            staticExec twoStateSyncAlg G hrefl init (t₀ + k) u = 1 := by
          rintro ⟨u, _, hu⟩
          simp [ih u, hp] at hu
        have hnot : (b.val + (k + 1)) % 2 ≠ 0 := by omega
        simp [hno1, ih i, hp, hnot]
      · have hno0 : ¬ ∃ u, G.Adj u i ∧
            staticExec twoStateSyncAlg G hrefl init (t₀ + k) u = 0 := by
          rintro ⟨u, _, hu⟩
          simp [ih u, hp] at hu
        have hzero : (b.val + (k + 1)) % 2 = 0 := by omega
        simp [hno0, ih i, hp, hzero]
  refine ⟨(b.val : ℤ) - (t₀ : ℤ), fun t ht i => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [htoggle k i]
  change (twoStateSyncAlg.clock (if (b.val + k) % 2 = 0 then 0 else 1)) ≡
    ((t₀ + k : ℕ) : ℤ) + ((b.val : ℤ) - (t₀ : ℤ)) [ZMOD (2 : ℤ)]
  rw [Int.modEq_iff_dvd]
  split_ifs with h
  · change (2 : ℤ) ∣ (((t₀ + k : ℕ) : ℤ) + ((b.val : ℤ) - (t₀ : ℤ)) - 0)
    have h1 : (((t₀ + k : ℕ) : ℤ) + ((b.val : ℤ) - (t₀ : ℤ)) - 0) = ((b.val + k : ℕ) : ℤ) := by
      push_cast; ring
    rw [h1]
    exact Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h)
  · change (2 : ℤ) ∣ (((t₀ + k : ℕ) : ℤ) + ((b.val : ℤ) - (t₀ : ℤ)) - 1)
    have h1 : (b.val + k) % 2 = 1 := by omega
    have hpos : 1 ≤ b.val + k := by omega
    have h2 : (((t₀ + k : ℕ) : ℤ) + ((b.val : ℤ) - (t₀ : ℤ)) - 1) =
        ((b.val + k - 1 : ℕ) : ℤ) := by omega
    rw [h2]
    exact ⟨((b.val + k - 1) / 2 : ℕ), by omega⟩

/-- `twoStateSyncAlg` solves mod-2 synchronization on every static strongly connected network with
at most 2 nodes ($\mathcal{C}^*_{\le 2}$), using only 2 states ($2 < 2 + 1$). -/
theorem twoStateSyncAlg_solvesStaticSyncLe_two :
    SolvesStaticSyncLe twoStateSyncAlg 2 2 := by
  classical
  intro m hm hm2 G hrefl hsc init _
  have hcases : m = 1 ∨ m = 2 := by omega
  rcases hcases with rfl | rfl
  · refine ⟨0, twoStateSyncAlg_const_sync hrefl init (b := init 0) (fun i => ?_)⟩
    rw [staticExec_zero, Subsingleton.elim i 0]
  · -- On any 2-node strongly connected digraph, both cross-edges (0, 1) and (1, 0) exist.
    have hadj : ∀ u v : Fin 2, u ≠ v → G.Adj u v := by
      intro u v huv
      have haux : ∀ {a b : Fin 2}, Relation.ReflTransGen G.Adj a b → a ≠ b → G.Adj a b := by
        intro a b hw
        induction hw with
        | refl => intro hne; exact absurd rfl hne
        | @tail x y _ hxy ih =>
          intro hay
          by_cases hax : a = x
          · exact hax ▸ hxy
          · have hxy' : x = y := by fin_cases a <;> fin_cases x <;> fin_cases y <;> simp_all
            exact hxy' ▸ ih hax
      exact haux (hsc u v) huv
    have hadj01 : G.Adj 0 1 := hadj 0 1 (by decide)
    have hadj10 : G.Adj 1 0 := hadj 1 0 (by decide)
    by_cases heq : init 0 = init 1
    · refine ⟨0, twoStateSyncAlg_const_sync hrefl init (b := init 0) (fun i => ?_)⟩
      rw [staticExec_zero]
      fin_cases i
      · rfl
      · exact heq.symm
    · refine ⟨1, twoStateSyncAlg_const_sync hrefl init (b := 0) (fun i => ?_)⟩
      rw [twoStateSyncAlg_step_eq]
      have hboth : (∃ u : Fin 2, G.Adj u i ∧ init u = 0) ∧
          (∃ u : Fin 2, G.Adj u i ∧ init u = 1) := by
        have h01 : (init 0 = 0 ∧ init 1 = 1) ∨ (init 0 = 1 ∧ init 1 = 0) := by
          generalize h0 : init 0 = x
          generalize h1 : init 1 = y
          rw [h0, h1] at heq
          fin_cases x <;> fin_cases y <;> simp_all
        fin_cases i <;> rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact ⟨⟨0, hrefl 0, h0⟩, ⟨1, hadj10, h1⟩⟩
        · exact ⟨⟨1, hadj10, h1⟩, ⟨0, hrefl 0, h0⟩⟩
        · exact ⟨⟨0, hadj01, h0⟩, ⟨1, hrefl 1, h1⟩⟩
        · exact ⟨⟨1, hrefl 1, h1⟩, ⟨0, hadj01, h0⟩⟩
      simp [hboth]

/-- Explicit 3-state self-stabilizing algorithm for mod-2 synchronization on
$\mathcal{C}^*_{\le 3}$: states `0` (clock 0), `1` (clock 1), and `2` (reset state, clock 0). If
any received message is `2`, transition to `0`; else if both `0` and `1` are received, transition
to `2`; else toggle `0 ↔ 1`. -/
def threeStateSyncAlg : Algorithm (Fin 3) (Fin 3) where
  initStates := Set.univ
  initStates_nonempty := ⟨0, trivial⟩
  send := id
  trans _ M :=
    if (2 : Fin 3) ∈ M.val then 0
    else if (0 : Fin 3) ∈ M.val ∧ (1 : Fin 3) ∈ M.val then 2
    else if (0 : Fin 3) ∈ M.val then 1
    else 0
  clock q := if q = 1 then 1 else 0

theorem threeStateSyncAlg_isSelfStabilizing : threeStateSyncAlg.IsSelfStabilizing := by rfl

private theorem threeStateSyncAlg_step_eq {m : ℕ} {G : Digraph (Fin m)} [DecidableRel G.Adj]
    (hrefl : IsReflexive G) (init : Fin m → Fin 3) (t : ℕ) (i : Fin m) :
    staticExec threeStateSyncAlg G hrefl init (t + 1) i =
      let s := staticExec threeStateSyncAlg G hrefl init t
      if ∃ u, G.Adj u i ∧ s u = 2 then 0
      else if (∃ u, G.Adj u i ∧ s u = 0) ∧ (∃ u, G.Adj u i ∧ s u = 1) then 2
      else if ∃ u, G.Adj u i ∧ s u = 0 then 1
      else 0 := by
  rw [staticExec_succ]
  have hmem : ∀ c : Fin 3,
      c ∈ (receivedMsgs threeStateSyncAlg (DynamicGraph.ofStatic G hrefl)
        (StartSchedule.synchronous m) (t + 1) (staticExec threeStateSyncAlg G hrefl init t)
        i (by simp)).val ↔
      ∃ u, G.Adj u i ∧ staticExec threeStateSyncAlg G hrefl init t u = c := by
    intro c
    rw [receivedMsgs_val, Multiset.mem_map]
    constructor
    · rintro ⟨u, hu, hcu⟩
      have hu' : u ∈ inNeighbors (DynamicGraph.ofStatic G hrefl) (StartSchedule.synchronous m)
          (t + 1) i := hu
      rw [mem_inNeighbors, effectiveGraph_adj, DynamicGraph.ofStatic_graph] at hu'
      exact ⟨u, hu'.2.2, hcu⟩
    · rintro ⟨u, hadj, hcu⟩
      refine ⟨u, ?_, hcu⟩
      change u ∈ inNeighbors (DynamicGraph.ofStatic G hrefl) (StartSchedule.synchronous m)
        (t + 1) i
      rw [mem_inNeighbors, effectiveGraph_adj, DynamicGraph.ofStatic_graph]
      exact ⟨by simp, by simp, hadj⟩
  change (if (2 : Fin 3) ∈ (receivedMsgs _ _ _ _ _ _ _).val then (0 : Fin 3)
    else if (0 : Fin 3) ∈ (receivedMsgs _ _ _ _ _ _ _).val ∧
      (1 : Fin 3) ∈ (receivedMsgs _ _ _ _ _ _ _).val then 2
    else if (0 : Fin 3) ∈ (receivedMsgs _ _ _ _ _ _ _).val then 1 else 0) = _
  simp only [hmem]

private theorem threeStateSyncAlg_allZero_sync {m : ℕ} {G : Digraph (Fin m)}
    (hrefl : IsReflexive G) (init : Fin m → Fin 3) {t₀ : ℕ}
    (h0 : ∀ i : Fin m, staticExec threeStateSyncAlg G hrefl init t₀ i = 0) :
    SynchronizedFrom threeStateSyncAlg 2 (staticExec threeStateSyncAlg G hrefl init) t₀ := by
  classical
  have htoggle : ∀ k : ℕ, ∀ i : Fin m,
      staticExec threeStateSyncAlg G hrefl init (t₀ + k) i = if k % 2 = 0 then 0 else 1 := by
    intro k
    induction k with
    | zero =>
      intro i
      simpa using h0 i
    | succ k ih =>
      intro i
      rw [← Nat.add_assoc, threeStateSyncAlg_step_eq]
      by_cases hk : k % 2 = 0
      · have hno2 : ¬ ∃ u, G.Adj u i ∧
            staticExec threeStateSyncAlg G hrefl init (t₀ + k) u = 2 := by
          rintro ⟨u, _, hu⟩; simp [ih u, hk] at hu
        have hno1 : ¬ ∃ u, G.Adj u i ∧
            staticExec threeStateSyncAlg G hrefl init (t₀ + k) u = 1 := by
          rintro ⟨u, _, hu⟩; simp [ih u, hk] at hu
        have hex0 : ∃ u, G.Adj u i ∧
            staticExec threeStateSyncAlg G hrefl init (t₀ + k) u = 0 :=
          ⟨i, hrefl i, by simp [ih i, hk]⟩
        have hodd : (k + 1) % 2 ≠ 0 := by omega
        simp [hno2, hno1, hex0, hodd]
      · have hno2 : ¬ ∃ u, G.Adj u i ∧
            staticExec threeStateSyncAlg G hrefl init (t₀ + k) u = 2 := by
          rintro ⟨u, _, hu⟩; simp [ih u, hk] at hu
        have hno0 : ¬ ∃ u, G.Adj u i ∧
            staticExec threeStateSyncAlg G hrefl init (t₀ + k) u = 0 := by
          rintro ⟨u, _, hu⟩; simp [ih u, hk] at hu
        have hev : (k + 1) % 2 = 0 := by omega
        simp [hno2, hno0, hev]
  refine ⟨-(t₀ : ℤ), fun t ht i => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [htoggle k i, Int.modEq_iff_dvd]
  split_ifs with hk
  · change (2 : ℤ) ∣ (((t₀ + k : ℕ) : ℤ) + -(t₀ : ℤ) - 0)
    have h1 : (((t₀ + k : ℕ) : ℤ) + -(t₀ : ℤ) - 0) = (k : ℤ) := by push_cast; ring
    rw [h1]
    exact Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero hk)
  · change (2 : ℤ) ∣ (((t₀ + k : ℕ) : ℤ) + -(t₀ : ℤ) - 1)
    have hk1 : k % 2 = 1 := by omega
    have hpos : 1 ≤ k := by omega
    have h1 : (((t₀ + k : ℕ) : ℤ) + -(t₀ : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
    rw [h1]
    exact ⟨((k - 1) / 2 : ℕ), by omega⟩

private theorem exists_in_ne_of_sc {m : ℕ} (hm : 2 ≤ m) {G : Digraph (Fin m)}
    (hsc : IsStronglyConnected G) (v : Fin m) : ∃ u : Fin m, u ≠ v ∧ G.Adj u v := by
  have hex : ∃ w : Fin m, w ≠ v := by
    by_cases hv : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have hv1 := congrArg Fin.val h; dsimp at hv1; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have hv0 := congrArg Fin.val h; dsimp at hv0; omega⟩
  obtain ⟨w, hwv⟩ := hex
  have hwalk := hsc w v
  have haux : ∀ {a b : Fin m}, Relation.ReflTransGen G.Adj a b → a ≠ b →
      ∃ u, u ≠ b ∧ G.Adj u b := by
    intro a b h
    induction h with
    | refl => intro hne; exact absurd rfl hne
    | @tail x y hax hxy ih =>
      intro hay
      by_cases hxy' : x = y
      · subst hxy'; exact ih hay
      · exact ⟨x, hxy', hxy⟩
  exact haux hwalk hwv

private theorem exists_out_ne_of_sc {m : ℕ} (hm : 2 ≤ m) {G : Digraph (Fin m)}
    (hsc : IsStronglyConnected G) (u : Fin m) : ∃ v : Fin m, v ≠ u ∧ G.Adj u v := by
  have hex : ∃ w : Fin m, w ≠ u := by
    by_cases hu : u.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have hu1 := congrArg Fin.val h; dsimp at hu1; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have hu0 := congrArg Fin.val h; dsimp at hu0; omega⟩
  obtain ⟨w, hwu⟩ := hex
  have hwalk := hsc u w
  have haux : ∀ {a b : Fin m}, Relation.ReflTransGen G.Adj a b → a ≠ b →
      ∃ v, v ≠ a ∧ G.Adj a v := by
    intro a b h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro hne; exact absurd rfl hne
    | @head x y hxy hyb ih =>
      intro hxb
      by_cases hxy' : x = y
      · subst hxy'; exact ih hxb
      · exact ⟨y, Ne.symm hxy', hxy⟩
  exact haux hwalk hwu.symm

private theorem threeStateSyncAlg_fin3_allZero_of_two_twos {G : Digraph (Fin 3)}
    (hrefl : IsReflexive G) (hsc : IsStronglyConnected G) (init : Fin 3 → Fin 3) {t : ℕ}
    {a b : Fin 3} (hab : a ≠ b)
    (ha : staticExec threeStateSyncAlg G hrefl init t a = 2)
    (hb : staticExec threeStateSyncAlg G hrefl init t b = 2) :
    ∀ i : Fin 3, staticExec threeStateSyncAlg G hrefl init (t + 1) i = 0 := by
  classical
  intro i
  rw [threeStateSyncAlg_step_eq]
  have h2 : ∃ u, G.Adj u i ∧ staticExec threeStateSyncAlg G hrefl init t u = 2 := by
    by_cases hia : i = a
    · exact ⟨a, hia ▸ hrefl a, ha⟩
    · by_cases hib : i = b
      · exact ⟨b, hib ▸ hrefl b, hb⟩
      · obtain ⟨u, hui, hadj⟩ := exists_in_ne_of_sc (by omega) hsc i
        have hu : u = a ∨ u = b := by
          fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases u <;> simp_all
        rcases hu with rfl | rfl
        · exact ⟨u, hadj, ha⟩
        · exact ⟨u, hadj, hb⟩
  simp [h2]

private theorem threeStateSyncAlg_fin3_sync_of_no_twos {G : Digraph (Fin 3)}
    (hrefl : IsReflexive G) (hsc : IsStronglyConnected G) (init : Fin 3 → Fin 3) {t : ℕ}
    (hno2 : ∀ i : Fin 3, staticExec threeStateSyncAlg G hrefl init t i ≠ 2) :
    AchievesSync threeStateSyncAlg 2 (staticExec threeStateSyncAlg G hrefl init) := by
  classical
  let s := staticExec threeStateSyncAlg G hrefl init t
  by_cases h0 : ∀ i : Fin 3, s i = 0
  · exact ⟨t, threeStateSyncAlg_allZero_sync hrefl init h0⟩
  · by_cases h1 : ∀ i : Fin 3, s i = 1
    · refine ⟨t + 1, threeStateSyncAlg_allZero_sync hrefl init (fun i => ?_)⟩
      rw [threeStateSyncAlg_step_eq]
      have hno2' : ¬ ∃ u, G.Adj u i ∧ s u = 2 := by
        rintro ⟨u, _, hu⟩; exact hno2 u hu
      have hno0' : ¬ ∃ u, G.Adj u i ∧ s u = 0 := by
        rintro ⟨u, _, hu⟩; rw [h1 u] at hu; exact absurd hu (by decide)
      simp [s, hno2', hno0']
    · -- Both 0 and 1 appear among the 3 vertices; one color appears once and the other twice.
      have h01 : ∀ i : Fin 3, s i = 0 ∨ s i = 1 := by
        intro i
        have h : s i ≠ 2 := hno2 i
        generalize hsi : s i = x
        rw [hsi] at h
        fin_cases x <;> simp_all
      push Not at h0 h1
      obtain ⟨i₁, hi₁⟩ := h0
      obtain ⟨i₀, hi₀⟩ := h1
      have hsi₁ : s i₁ = 1 := (h01 i₁).resolve_left hi₁
      have hsi₀ : s i₀ = 0 := (h01 i₀).resolve_right hi₀
      have hne01 : i₀ ≠ i₁ := fun h => by rw [h, hsi₁] at hsi₀; exact absurd hsi₀ (by decide)
      -- Find the unique singleton vertex `w` whose state differs from both other vertices.
      have hsing : ∃ w : Fin 3, ∀ u : Fin 3, u ≠ w → s u ≠ s w := by
        obtain ⟨k, hki0, hki1⟩ : ∃ k : Fin 3, k ≠ i₀ ∧ k ≠ i₁ := by
          fin_cases i₀ <;> fin_cases i₁ <;>
            first | exact absurd rfl hne01 | exact ⟨0, by decide⟩ |
              exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
        rcases h01 k with hsk | hsk
        · refine ⟨i₁, fun u hu => ?_⟩
          have hu' : u = i₀ ∨ u = k := by
            fin_cases i₀ <;> fin_cases i₁ <;> fin_cases k <;> fin_cases u <;> simp_all
          rcases hu' with rfl | rfl <;> simp [hsi₀, hsi₁, hsk]
        · refine ⟨i₀, fun u hu => ?_⟩
          have hu' : u = i₁ ∨ u = k := by
            fin_cases i₀ <;> fin_cases i₁ <;> fin_cases k <;> fin_cases u <;> simp_all
          rcases hu' with rfl | rfl <;> simp [hsi₀, hsi₁, hsk]
      obtain ⟨w, hw⟩ := hsing
      -- Both `w` and an out-neighbor `v ≠ w` see both 0 and 1, so both jump to 2 at `t + 1`.
      obtain ⟨u, huw, huw_adj⟩ := exists_in_ne_of_sc (by omega) hsc w
      obtain ⟨v, hvw, hwv_adj⟩ := exists_out_ne_of_sc (by omega) hsc w
      have hsee : ∀ x : Fin 3, (∃ a, G.Adj a x ∧ s a = 0) ∧ (∃ a, G.Adj a x ∧ s a = 1) →
          staticExec threeStateSyncAlg G hrefl init (t + 1) x = 2 := by
        intro x hboth
        rw [threeStateSyncAlg_step_eq]
        have hno2' : ¬ ∃ a, G.Adj a x ∧ s a = 2 := by rintro ⟨a, _, ha⟩; exact hno2 a ha
        simp [s, hno2', hboth]
      have hw2 : staticExec threeStateSyncAlg G hrefl init (t + 1) w = 2 := by
        apply hsee
        rcases h01 w with hsw | hsw
        · exact ⟨⟨w, hrefl w, hsw⟩,
            ⟨u, huw_adj, (h01 u).resolve_left (by rw [← hsw]; exact hw u huw)⟩⟩
        · exact ⟨⟨u, huw_adj, (h01 u).resolve_right (by rw [← hsw]; exact hw u huw)⟩,
            ⟨w, hrefl w, hsw⟩⟩
      have hv2 : staticExec threeStateSyncAlg G hrefl init (t + 1) v = 2 := by
        apply hsee
        rcases h01 w with hsw | hsw
        · exact ⟨⟨w, hwv_adj, hsw⟩,
            ⟨v, hrefl v, (h01 v).resolve_left (by rw [← hsw]; exact hw v hvw)⟩⟩
        · exact ⟨⟨v, hrefl v, (h01 v).resolve_right (by rw [← hsw]; exact hw v hvw)⟩,
            ⟨w, hwv_adj, hsw⟩⟩
      exact ⟨t + 2, threeStateSyncAlg_allZero_sync hrefl init
        (threeStateSyncAlg_fin3_allZero_of_two_twos hrefl hsc init hvw.symm hw2 hv2)⟩

/-- `threeStateSyncAlg` solves mod-2 synchronization on every static strongly connected network with
at most 3 nodes ($\mathcal{C}^*_{\le 3}$), using only 3 states ($3 < 3 + 1$). -/
theorem threeStateSyncAlg_solvesStaticSyncLe_three :
    SolvesStaticSyncLe threeStateSyncAlg 2 3 := by
  classical
  intro m hm hm3 G hrefl hsc init _
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- m = 1: `0 → 1 → 0`, `1 → 0 → 1`, `2 → 0 → 1`.
    have h1 : staticExec threeStateSyncAlg G hrefl init 1 0 = 0 ∨
        staticExec threeStateSyncAlg G hrefl init 1 0 = 1 := by
      rw [threeStateSyncAlg_step_eq]
      simp only [staticExec_zero]
      generalize hi : init 0 = x
      fin_cases x
      · right
        have hno2 : ¬ ∃ u : Fin 1, G.Adj u 0 ∧ init u = 2 := by
          rintro ⟨u, _, hu⟩; rw [Subsingleton.elim u 0, hi] at hu; exact absurd hu (by decide)
        have hno1 : ¬ ∃ u : Fin 1, G.Adj u 0 ∧ init u = 1 := by
          rintro ⟨u, _, hu⟩; rw [Subsingleton.elim u 0, hi] at hu; exact absurd hu (by decide)
        have hex0 : ∃ u : Fin 1, G.Adj u 0 ∧ init u = 0 := ⟨0, hrefl 0, hi⟩
        simp [hno2, hno1, hex0]
      · left
        have hno2 : ¬ ∃ u : Fin 1, G.Adj u 0 ∧ init u = 2 := by
          rintro ⟨u, _, hu⟩; rw [Subsingleton.elim u 0, hi] at hu; exact absurd hu (by decide)
        have hno0 : ¬ ∃ u : Fin 1, G.Adj u 0 ∧ init u = 0 := by
          rintro ⟨u, _, hu⟩; rw [Subsingleton.elim u 0, hi] at hu; exact absurd hu (by decide)
        simp [hno2, hno0]
      · left
        have hex2 : ∃ u : Fin 1, G.Adj u 0 ∧ init u = 2 := ⟨0, hrefl 0, hi⟩
        simp [hex2]
    rcases h1 with h10 | h11
    · exact ⟨1, threeStateSyncAlg_allZero_sync hrefl init
        (fun i => by rw [Subsingleton.elim i 0]; exact h10)⟩
    · refine ⟨2, threeStateSyncAlg_allZero_sync hrefl init (fun i => ?_)⟩
      rw [Subsingleton.elim i 0, threeStateSyncAlg_step_eq]
      have hno2 : ¬ ∃ u : Fin 1, G.Adj u 0 ∧
          staticExec threeStateSyncAlg G hrefl init 1 u = 2 := by
        rintro ⟨u, _, hu⟩; rw [Subsingleton.elim u 0, h11] at hu; exact absurd hu (by decide)
      have hno0 : ¬ ∃ u : Fin 1, G.Adj u 0 ∧
          staticExec threeStateSyncAlg G hrefl init 1 u = 0 := by
        rintro ⟨u, _, hu⟩; rw [Subsingleton.elim u 0, h11] at hu; exact absurd hu (by decide)
      simp [hno2, hno0]
  · -- m = 2: both nodes see the same multiset, reaching the same state at t = 1 and 0 by t = 2.
    have hadj : ∀ u v : Fin 2, G.Adj u v := by
      intro u v
      by_cases huv : u = v
      · exact huv ▸ hrefl u
      · have haux : ∀ {a b : Fin 2}, Relation.ReflTransGen G.Adj a b → a ≠ b → G.Adj a b := by
          intro a b hw
          induction hw with
          | refl => intro hne; exact absurd rfl hne
          | @tail x y _ hxy ih =>
            intro hay
            by_cases hax : a = x
            · exact hax ▸ hxy
            · have hxy' : x = y := by fin_cases a <;> fin_cases x <;> fin_cases y <;> simp_all
              exact hxy' ▸ ih hax
        exact haux (hsc u v) huv
    have heq1 : staticExec threeStateSyncAlg G hrefl init 1 0 =
        staticExec threeStateSyncAlg G hrefl init 1 1 := by
      rw [threeStateSyncAlg_step_eq, threeStateSyncAlg_step_eq]
      have hsim : ∀ c : Fin 3, (∃ u : Fin 2, G.Adj u 0 ∧ init u = c) ↔
          (∃ u : Fin 2, G.Adj u 1 ∧ init u = c) := fun c =>
        ⟨fun ⟨u, _, hu⟩ => ⟨u, hadj u 1, hu⟩, fun ⟨u, _, hu⟩ => ⟨u, hadj u 0, hu⟩⟩
      have h0 : staticExec threeStateSyncAlg G hrefl init 0 = init :=
        funext (staticExec_zero threeStateSyncAlg G hrefl init)
      dsimp only
      rw [h0]
      by_cases h2' : ∃ u : Fin 2, G.Adj u 0 ∧ init u = 2
      · simp [h2', (hsim 2).mp h2']
      · by_cases h0' : ∃ u : Fin 2, G.Adj u 0 ∧ init u = 0
        · by_cases h1' : ∃ u : Fin 2, G.Adj u 0 ∧ init u = 1
          · simp [h2', h0', h1', mt (hsim 2).mpr h2', (hsim 0).mp h0', (hsim 1).mp h1']
          · simp [h2', h0', h1', mt (hsim 2).mpr h2', (hsim 0).mp h0', mt (hsim 1).mpr h1']
        · simp [h2', h0', mt (hsim 2).mpr h2', mt (hsim 0).mpr h0']
    have hcases1 : staticExec threeStateSyncAlg G hrefl init 1 0 = 0 ∨
        staticExec threeStateSyncAlg G hrefl init 1 0 = 1 ∨
        staticExec threeStateSyncAlg G hrefl init 1 0 = 2 := by
      generalize hx : staticExec threeStateSyncAlg G hrefl init 1 0 = x
      fin_cases x <;> simp
    rcases hcases1 with h0 | h1 | h2
    · refine ⟨1, threeStateSyncAlg_allZero_sync hrefl init (fun i => ?_)⟩
      fin_cases i
      · exact h0
      · exact heq1.symm.trans h0
    · refine ⟨2, threeStateSyncAlg_allZero_sync hrefl init (fun i => ?_)⟩
      rw [threeStateSyncAlg_step_eq]
      have hall : ∀ u : Fin 2, staticExec threeStateSyncAlg G hrefl init 1 u = 1 := by
        intro u
        fin_cases u
        · exact h1
        · exact heq1.symm.trans h1
      have hno2 : ¬ ∃ u, G.Adj u i ∧ staticExec threeStateSyncAlg G hrefl init 1 u = 2 := by
        rintro ⟨u, _, hu⟩; rw [hall u] at hu; exact absurd hu (by decide)
      have hno0 : ¬ ∃ u, G.Adj u i ∧ staticExec threeStateSyncAlg G hrefl init 1 u = 0 := by
        rintro ⟨u, _, hu⟩; rw [hall u] at hu; exact absurd hu (by decide)
      simp [hno2, hno0]
    · refine ⟨2, threeStateSyncAlg_allZero_sync hrefl init (fun i => ?_)⟩
      rw [threeStateSyncAlg_step_eq]
      have hex2 : ∃ u, G.Adj u i ∧ staticExec threeStateSyncAlg G hrefl init 1 u = 2 :=
        ⟨0, hadj 0 i, h2⟩
      simp [hex2]
  · -- m = 3: case split on whether any node starts in state 2.
    by_cases hno2 : ∀ i : Fin 3, init i ≠ 2
    · exact threeStateSyncAlg_fin3_sync_of_no_twos hrefl hsc init (t := 0)
        (fun i => by rw [staticExec_zero]; exact hno2 i)
    · push Not at hno2
      obtain ⟨a, ha⟩ := hno2
      by_cases htwo : ∃ b : Fin 3, b ≠ a ∧ init b = 2
      · obtain ⟨b, hba, hb⟩ := htwo
        exact ⟨1, threeStateSyncAlg_allZero_sync hrefl init
          (threeStateSyncAlg_fin3_allZero_of_two_twos hrefl hsc init hba.symm
            (by rw [staticExec_zero]; exact ha) (by rw [staticExec_zero]; exact hb))⟩
      · -- Exactly one `2` at `t = 0`: at `t = 1`, `a` and an out-neighbor `v ≠ a` become `0`.
        obtain ⟨v, hva, hav⟩ := exists_out_ne_of_sc (by omega) hsc a
        have ha1 : staticExec threeStateSyncAlg G hrefl init 1 a = 0 := by
          rw [threeStateSyncAlg_step_eq]
          simp [show ∃ u, G.Adj u a ∧ init u = 2 from ⟨a, hrefl a, ha⟩]
        have hv1 : staticExec threeStateSyncAlg G hrefl init 1 v = 0 := by
          rw [threeStateSyncAlg_step_eq]
          simp [show ∃ u, G.Adj u v ∧ init u = 2 from ⟨a, hav, ha⟩]
        by_cases hno2_1 : ∀ i : Fin 3, staticExec threeStateSyncAlg G hrefl init 1 i ≠ 2
        · exact threeStateSyncAlg_fin3_sync_of_no_twos hrefl hsc init (t := 1) hno2_1
        · -- At `t = 1`, the remaining third vertex `w` is `2`, while `a` and `v` are `0`.
          push Not at hno2_1
          obtain ⟨w, hw1⟩ := hno2_1
          have hwa : w ≠ a := fun h => by rw [h, ha1] at hw1; exact absurd hw1 (by decide)
          have hwv : w ≠ v := fun h => by rw [h, hv1] at hw1; exact absurd hw1 (by decide)
          have hother : ∀ u : Fin 3, u ≠ w →
              staticExec threeStateSyncAlg G hrefl init 1 u = 0 := by
            intro u huw
            have hu : u = a ∨ u = v := by
              fin_cases a <;> fin_cases v <;> fin_cases w <;> fin_cases u <;> simp_all
            rcases hu with rfl | rfl <;> assumption
          -- At `t = 2`, no vertex can become `2` (since no vertex is `1` at `t = 1`).
          have hno2_2 : ∀ i : Fin 3, staticExec threeStateSyncAlg G hrefl init 2 i ≠ 2 := by
            intro i
            rw [threeStateSyncAlg_step_eq]
            dsimp only
            have hno1 : ¬ ∃ u, G.Adj u i ∧
                staticExec threeStateSyncAlg G hrefl init 1 u = 1 := by
              rintro ⟨u, _, hu⟩
              by_cases huw : u = w
              · rw [huw, hw1] at hu; exact absurd hu (by decide)
              · rw [hother u huw] at hu; exact absurd hu (by decide)
            split_ifs <;> simp_all
          exact threeStateSyncAlg_fin3_sync_of_no_twos hrefl hsc init (t := 2) hno2_2

/-- Explicit refutation of the literal $|\mathcal{Q}| \ge n + 1$ state lower bound of Theorem 3 at
$n = 2$, $P = 2$: `twoStateSyncAlg` is self-stabilizing, solves mod-2 synchronization on
$\mathcal{C}^*_{\le 2}$, and has $|\mathcal{Q}| = 2 < 3 = n + 1$. -/
theorem not_self_stabilizing_card_ge_n_add_one_at_two :
    ∃ (alg : Algorithm (Fin 2) (Fin 2)),
      alg.IsSelfStabilizing ∧ SolvesStaticSyncLe alg 2 2 ∧ Nat.card (Fin 2) < 2 + 1 :=
  ⟨twoStateSyncAlg, twoStateSyncAlg_isSelfStabilizing, twoStateSyncAlg_solvesStaticSyncLe_two,
    by simp⟩

/-- Explicit refutation of the literal $|\mathcal{Q}| \ge n + 1$ state lower bound of Theorem 3 at
$n = 3$, $P = 2$: `threeStateSyncAlg` is self-stabilizing, solves mod-2 synchronization on
$\mathcal{C}^*_{\le 3}$, and has $|\mathcal{Q}| = 3 < 4 = n + 1$. -/
theorem not_self_stabilizing_card_ge_n_add_one_at_three :
    ∃ (alg : Algorithm (Fin 3) (Fin 3)),
      alg.IsSelfStabilizing ∧ SolvesStaticSyncLe alg 2 3 ∧ Nat.card (Fin 3) < 3 + 1 :=
  ⟨threeStateSyncAlg, threeStateSyncAlg_isSelfStabilizing,
    threeStateSyncAlg_solvesStaticSyncLe_three, by simp⟩

/-- Negation of the literal universal state-count claim of Theorem 3 (`thm:lowerboundSS`,
`main.tex:562-567`). -/
theorem not_forall_self_stabilizing_card_ge_n_add_one :
    ¬ (∀ (n P : ℕ), 0 < n → 1 < P →
      ∀ (Q M : Type) [Finite Q] (alg : Algorithm Q M),
        alg.IsSelfStabilizing → SolvesStaticSyncLe alg P n → n + 1 ≤ Nat.card Q) := by
  intro hall
  have h := hall 3 2 (by omega) (by omega) (Fin 3) (Fin 3) threeStateSyncAlg
    threeStateSyncAlg_isSelfStabilizing threeStateSyncAlg_solvesStaticSyncLe_three
  simp at h

end Papers.arxiv_2411_10289
