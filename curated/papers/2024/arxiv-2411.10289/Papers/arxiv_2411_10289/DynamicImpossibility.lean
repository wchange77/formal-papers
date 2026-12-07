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
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Impossibility of Bounded-Memory Clock Synchronization in Dynamic Networks

This module formalizes Section 4.1 of Bernadette Charron-Bost and Louis Penet de Monterno,
*Clock Synchronization Is Almost Impossible with Bounded Memory* (`arXiv:2411.10289`).

## Main definitions

* `adversarialDynamicGraph`: the $4L$-periodic dynamic network on `[2L]` with dynamic diameter at
  most $6L$ (`main.tex:728-751`).
* `adversarialStartSchedule`: the diffusive start schedule $t_i = \langle i \rangle_L + 2$.
* `dynHead`, `dynState`: the state family $(q_k^r)_{k, r \in \mathbb{N}}$ of `main.tex:983-991`.

## Main results

* `first_order_recurrence_periodic` (Lemma 1, `lem:ultimperiod`, `main.tex:712-715`): every
  sequence defined by a first-order recurrence in a finite set $X$ is $|X|^!$-periodic from index
  $|X|^! - 1$.
* `hasDynamicDiameterBound_adversarialDynamicGraph`: the adversarial dynamic graph has dynamic
  diameter at most $6L$.
* `isDiffusiveStart_adversarial`: the schedule $t_i = \langle i \rangle_L + 2$ is diffusive on
  `adversarialDynamicGraph L`.
* `adversarial_exec_states` (Lemma 2, `lem:states`, `main.tex:997-1006`): exact characterization of
  $s_i(2kL)$ for every positive integer $k$ and every node $i \in [2L]$.
* `no_dynamic_diffusive_sync` and `no_dynamic_sync` (Theorem 4, `thm:no_dynamic_algo`,
  `main.tex:692-695`): for any period $P > 1$, no bounded-memory algorithm solves mod-$P$
  synchronization in the class of dynamic networks with finite dynamic diameter, even under
  diffusive starts.
* `lcmUpto_card_gt_half`: any finite-state algorithm solving mod-$P$ synchronization in
  $\mathcal{C}_{\le n}$ (even under diffusive starts) satisfies $2 |Q|^! > n$.
-/

public section

namespace Papers.arxiv_2411_10289

/-! ### Lemma 1: Ultimate periodicity of first-order recurrences -/

private theorem iterate_periodic_of_eq {X : Type*} (f : X → X) (x : ℕ → X)
    (hrec : ∀ t : ℕ, x (t + 1) = f (x t)) {a K : ℕ} (heq : x (a + K) = x a) :
    ∀ t ≥ a, x (t + K) = x t := by
  intro t ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => simpa using heq
  | succ d ih =>
    have h1 : a + (d + 1) + K = (a + d + K) + 1 := by omega
    have h2 : a + (d + 1) = (a + d) + 1 := by omega
    rw [h1, h2, hrec, hrec, ih]

private theorem periodic_mul {X : Type*} (x : ℕ → X) {a K : ℕ}
    (hper : ∀ t ≥ a, x (t + K) = x t) (p : ℕ) :
    ∀ t ≥ a, x (t + p * K) = x t := by
  induction p with
  | zero =>
    intro t _
    simp
  | succ p ih =>
    intro t ht
    have h1 : t + (p + 1) * K = (t + p * K) + K := by ring
    rw [h1, hper (t + p * K) (by omega), ih t ht]

private theorem dvd_lcmUpto {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ Nat.lcmUpto n :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

theorem self_le_lcmUpto (n : ℕ) : n ≤ Nat.lcmUpto n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · exact Nat.le_of_dvd (Nat.lcmUpto_pos n) (dvd_lcmUpto hn le_rfl)

/-- **Lemma 1** (`lem:ultimperiod`, `main.tex:712-715`): Every sequence defined by a first-order
recurrence in a finite set $X$ is $|X|^!$-periodic from the index $|X|^! - 1$. -/
theorem first_order_recurrence_periodic {X : Type*} [Finite X] (f : X → X) (x : ℕ → X)
    (hrec : ∀ t : ℕ, x (t + 1) = f (x t)) :
    ∀ t ≥ Nat.lcmUpto (Nat.card X) - 1,
      x (t + Nat.lcmUpto (Nat.card X)) = x t := by
  have : Fintype X := Fintype.ofFinite X
  let m : ℕ := Fintype.card X
  have hm_eq : Nat.card X = m := Nat.card_eq_fintype_card
  rw [hm_eq]
  let g : Fin (m + 1) → X := fun k => x k.val
  have hcard : Fintype.card X < Fintype.card (Fin (m + 1)) := by simp [m]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hneq : i.val ≠ j.val := fun h => hij (Fin.ext h)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hfeq.symm hneq.symm (by omega)
  let K : ℕ := j.val - i.val
  have hK1 : 1 ≤ K := by omega
  have hKm : K ≤ m := by omega
  have hbase : x (i.val + K) = x i.val := by
    have hj : i.val + K = j.val := by omega
    rw [hj]
    exact hfeq.symm
  have hperK : ∀ t ≥ i.val, x (t + K) = x t := iterate_periodic_of_eq f x hrec hbase
  obtain ⟨p, hp⟩ := dvd_lcmUpto hK1 hKm
  have hle : m ≤ Nat.lcmUpto m := self_le_lcmUpto m
  intro t ht
  have hit : i.val ≤ t := by omega
  rw [hp, Nat.mul_comm]
  exact periodic_mul x hperK p t hit

/-! ### Adversarial dynamic graph and diffusive start schedule -/

/-- The underlying $4L$-periodic dynamic network $\mathbb{G}$ on `[2L]` from `main.tex:728-751`:
in blocks $[4kL+1, (4k+1)L]$, nodes $\{0, \dots, L-1\}$ send to $L + \langle t-1 \rangle_L$;
in blocks $[(4k+2)L+1, (4k+3)L]$, nodes $\{L, \dots, 2L-1\}$ send to $\langle t-1 \rangle_L$;
in all other blocks, only self-loops are present. -/
def adversarialDynamicGraph (L : ℕ) : DynamicGraph (2 * L) where
  graph t :=
    { Adj := fun i j =>
        i = j ∨
        (((t - 1) / L) % 4 = 0 ∧ i.val < L ∧ j.val = L + (t - 1) % L) ∨
        (((t - 1) / L) % 4 = 2 ∧ L ≤ i.val ∧ j.val = (t - 1) % L) }
  selfLoop _ _ _ := Or.inl rfl

theorem adversarialDynamicGraph_adj (L t : ℕ) (i j : Fin (2 * L)) :
    ((adversarialDynamicGraph L).graph t).Adj i j ↔
      i = j ∨
      (((t - 1) / L) % 4 = 0 ∧ i.val < L ∧ j.val = L + (t - 1) % L) ∨
      (((t - 1) / L) % 4 = 2 ∧ L ≤ i.val ∧ j.val = (t - 1) % L) := by rfl

/-- `adversarialDynamicGraph L` is $4L$-periodic for all rounds $t \ge 1$. -/
theorem adversarialDynamicGraph_periodic {L : ℕ} (hL : 0 < L) {t : ℕ} (ht : 1 ≤ t) :
    (adversarialDynamicGraph L).graph (t + 4 * L) = (adversarialDynamicGraph L).graph t := by
  ext i j
  rw [adversarialDynamicGraph_adj, adversarialDynamicGraph_adj]
  have h1 : t + 4 * L - 1 = (t - 1) + 4 * L := by omega
  have hdiv : ((t - 1) + 4 * L) / L = (t - 1) / L + 4 := by
    rw [show 4 * L = L * 4 by ring, Nat.add_mul_div_left _ _ hL]
  have hmod : ((t - 1) + 4 * L) % L = (t - 1) % L := by
    rw [show 4 * L = L * 4 by ring, Nat.add_mul_mod_self_left]
  rw [h1, hdiv, hmod, Nat.add_mod_right]

private theorem intervalProd_adv_AB {L : ℕ} (hL : 0 < L) {s d m : ℕ} (hs : 1 ≤ s)
    (hlo : s ≤ 4 * (m * L) + 1) (hhi : 4 * (m * L) + L ≤ s + d - 1)
    {i j : Fin (2 * L)} (hi : i.val < L) (hj : L ≤ j.val) :
    (intervalProd (adversarialDynamicGraph L).graph s d).Adj i j := by
  let B : ℕ := m * L
  have hlo' : s ≤ 4 * B + 1 := hlo
  have hhi' : 4 * B + L ≤ s + d - 1 := hhi
  let r : ℕ := 4 * B + (j.val - L) + 1 - s
  have hr : r < d := by omega
  refine intervalProd_step (adversarialDynamicGraph L).graph
    (adversarialDynamicGraph L).selfLoop hs hr ?_
  rw [adversarialDynamicGraph_adj]
  right; left
  have hsr : s + r - 1 = L * (4 * m) + (j.val - L) := by
    have h1 : s + r - 1 = 4 * B + (j.val - L) := by omega
    have h2 : 4 * B = L * (4 * m) := by dsimp [B]; ring
    omega
  have hjlt : j.val - L < L := by omega
  have hdiv : (s + r - 1) / L = 4 * m := by
    rw [hsr, Nat.mul_add_div hL, Nat.div_eq_of_lt hjlt, Nat.add_zero]
  have hmod : (s + r - 1) % L = j.val - L := by
    rw [hsr, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
  refine ⟨by rw [hdiv]; omega, hi, by rw [hmod]; omega⟩

private theorem intervalProd_adv_BA {L : ℕ} (hL : 0 < L) {s d m : ℕ} (hs : 1 ≤ s)
    (hlo : s ≤ 4 * (m * L) + 2 * L + 1) (hhi : 4 * (m * L) + 3 * L ≤ s + d - 1)
    {i j : Fin (2 * L)} (hi : L ≤ i.val) (hj : j.val < L) :
    (intervalProd (adversarialDynamicGraph L).graph s d).Adj i j := by
  let B : ℕ := m * L
  have hlo' : s ≤ 4 * B + 2 * L + 1 := hlo
  have hhi' : 4 * B + 3 * L ≤ s + d - 1 := hhi
  let r : ℕ := 4 * B + 2 * L + j.val + 1 - s
  have hr : r < d := by omega
  refine intervalProd_step (adversarialDynamicGraph L).graph
    (adversarialDynamicGraph L).selfLoop hs hr ?_
  rw [adversarialDynamicGraph_adj]
  right; right
  have hsr : s + r - 1 = L * (4 * m + 2) + j.val := by
    have h1 : s + r - 1 = 4 * B + 2 * L + j.val := by omega
    have h2 : 4 * B + 2 * L = L * (4 * m + 2) := by dsimp [B]; ring
    omega
  have hdiv : (s + r - 1) / L = 4 * m + 2 := by
    rw [hsr, Nat.mul_add_div hL, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (s + r - 1) % L = j.val := by
    rw [hsr, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  refine ⟨by rw [hdiv]; omega, hi, hmod.symm⟩

/-- The dynamic diameter of `adversarialDynamicGraph L` is at most $6L$ (`main.tex:751`). -/
theorem hasDynamicDiameterBound_adversarialDynamicGraph {L : ℕ} (hL : 0 < L) :
    HasDynamicDiameterBound (adversarialDynamicGraph L) (6 * L) := by
  refine ⟨by omega, fun t i j => ?_⟩
  let m : ℕ := t / (4 * L)
  let rem : ℕ := t % (4 * L)
  let B : ℕ := m * L
  have hB1 : 4 * ((m + 1) * L) = 4 * B + 4 * L := by dsimp [B]; ring
  have hB2 : 4 * ((m + 2) * L) = 4 * B + 8 * L := by dsimp [B]; ring
  have ht_eq : t = 4 * B + rem := by
    have hdm := Nat.div_add_mod t (4 * L)
    have hmul : 4 * L * m = 4 * B := by dsimp [B]; ring
    change 4 * L * m + rem = t at hdm
    omega
  have hrem_lt : rem < 4 * L := Nat.mod_lt t (by omega)
  by_cases hq0 : rem < L
  · -- Quarter 0: t ∈ [4mL, (4m+1)L - 1]
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    · have hsplit : 6 * L = 1 + (6 * L - 1) := by omega
      rw [hsplit, intervalProd_add_adj, digraphComp_adj]
      refine ⟨⟨L + rem, by omega⟩, ?_, ?_⟩
      · rw [intervalProd_one_adj, adversarialDynamicGraph_adj]
        right; left
        have ht1 : t = L * (4 * m) + rem := by
          have hmul : 4 * B = L * (4 * m) := by dsimp [B]; ring
          omega
        have hdiv : t / L = 4 * m := by
          rw [ht1, Nat.mul_add_div hL, Nat.div_eq_of_lt hq0, Nat.add_zero]
        have hmod : t % L = rem := by
          rw [ht1, Nat.mul_add_mod, Nat.mod_eq_of_lt hq0]
        simp only [Nat.add_sub_cancel]
        exact ⟨by rw [hdiv]; omega, hi, by rw [hmod]⟩
      · exact intervalProd_adv_BA hL (m := m) (by omega) (by change _ ≤ 4 * B + 2 * L + 1; omega)
          (by change 4 * B + 3 * L ≤ _; omega) (by dsimp; omega) hj
    · exact intervalProd_adv_AB hL (m := m + 1) (by omega) (by rw [hB1]; omega)
        (by rw [hB1]; omega) hi (by omega)
    · exact intervalProd_adv_BA hL (m := m) (by omega) (by change _ ≤ 4 * B + 2 * L + 1; omega)
        (by change 4 * B + 3 * L ≤ _; omega) (by omega) hj
    · have hsplit : 6 * L = 3 * L + 3 * L := by omega
      rw [hsplit, intervalProd_add_adj, digraphComp_adj]
      exact ⟨⟨0, by omega⟩,
        intervalProd_adv_BA hL (m := m) (by omega) (by change _ ≤ 4 * B + 2 * L + 1; omega)
          (by change 4 * B + 3 * L ≤ _; omega) (by omega) (by dsimp; omega),
        intervalProd_adv_AB hL (m := m + 1) (by omega) (by rw [hB1]; omega)
          (by rw [hB1]; omega) (by dsimp; omega) (by omega)⟩
  · by_cases hq1 : rem < 2 * L
    · -- Quarter 1: t ∈ [(4m+1)L, (4m+2)L - 1]
      by_cases hi : i.val < L <;> by_cases hj : j.val < L
      · have hsplit : 6 * L = 4 * L + 2 * L := by omega
        rw [hsplit, intervalProd_add_adj, digraphComp_adj]
        exact ⟨⟨L, by omega⟩,
          intervalProd_adv_AB hL (m := m + 1) (by omega) (by rw [hB1]; omega)
            (by rw [hB1]; omega) hi (by dsimp; omega),
          intervalProd_adv_BA hL (m := m + 1) (by omega) (by rw [hB1]; omega)
            (by rw [hB1]; omega) (by dsimp; omega) hj⟩
      · exact intervalProd_adv_AB hL (m := m + 1) (by omega) (by rw [hB1]; omega)
          (by rw [hB1]; omega) hi (by omega)
      · exact intervalProd_adv_BA hL (m := m) (by omega) (by change _ ≤ 4 * B + 2 * L + 1; omega)
          (by change 4 * B + 3 * L ≤ _; omega) (by omega) hj
      · have hsplit : 6 * L = 2 * L + 4 * L := by omega
        rw [hsplit, intervalProd_add_adj, digraphComp_adj]
        exact ⟨⟨0, by omega⟩,
          intervalProd_adv_BA hL (m := m) (by omega) (by change _ ≤ 4 * B + 2 * L + 1; omega)
            (by change 4 * B + 3 * L ≤ _; omega) (by omega) (by dsimp; omega),
          intervalProd_adv_AB hL (m := m + 1) (by omega) (by rw [hB1]; omega)
            (by rw [hB1]; omega) (by dsimp; omega) (by omega)⟩
    · by_cases hq2 : rem < 3 * L
      · -- Quarter 2: t ∈ [(4m+2)L, (4m+3)L - 1]
        by_cases hi : i.val < L <;> by_cases hj : j.val < L
        · have hsplit : 6 * L = 3 * L + 3 * L := by omega
          rw [hsplit, intervalProd_add_adj, digraphComp_adj]
          exact ⟨⟨L, by omega⟩,
            intervalProd_adv_AB hL (m := m + 1) (by omega) (by rw [hB1]; omega)
              (by rw [hB1]; omega) hi (by dsimp; omega),
            intervalProd_adv_BA hL (m := m + 1) (by omega) (by rw [hB1]; omega)
              (by rw [hB1]; omega) (by dsimp; omega) hj⟩
        · exact intervalProd_adv_AB hL (m := m + 1) (by omega) (by rw [hB1]; omega)
            (by rw [hB1]; omega) hi (by omega)
        · exact intervalProd_adv_BA hL (m := m + 1) (by omega) (by rw [hB1]; omega)
            (by rw [hB1]; omega) (by omega) hj
        · have hsplit : 6 * L = 1 + (6 * L - 1) := by omega
          rw [hsplit, intervalProd_add_adj, digraphComp_adj]
          refine ⟨⟨rem - 2 * L, by omega⟩, ?_, ?_⟩
          · rw [intervalProd_one_adj, adversarialDynamicGraph_adj]
            right; right
            have ht1 : t = L * (4 * m + 2) + (rem - 2 * L) := by
              have hmul : 4 * B + 2 * L = L * (4 * m + 2) := by dsimp [B]; ring
              omega
            have hrem' : rem - 2 * L < L := by omega
            have hdiv : t / L = 4 * m + 2 := by
              rw [ht1, Nat.mul_add_div hL, Nat.div_eq_of_lt hrem', Nat.add_zero]
            have hmod : t % L = rem - 2 * L := by
              rw [ht1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem']
            simp only [Nat.add_sub_cancel]
            exact ⟨by rw [hdiv]; omega, by omega, by rw [hmod]⟩
          · exact intervalProd_adv_AB hL (m := m + 1) (by omega) (by rw [hB1]; omega)
              (by rw [hB1]; omega) (by dsimp; omega) (by omega)
      · -- Quarter 3: t ∈ [(4m+3)L, (4m+4)L - 1]
        by_cases hi : i.val < L <;> by_cases hj : j.val < L
        · have hsplit : 6 * L = 2 * L + 4 * L := by omega
          rw [hsplit, intervalProd_add_adj, digraphComp_adj]
          exact ⟨⟨L, by omega⟩,
            intervalProd_adv_AB hL (m := m + 1) (by omega) (by rw [hB1]; omega)
              (by rw [hB1]; omega) hi (by dsimp; omega),
            intervalProd_adv_BA hL (m := m + 1) (by omega) (by rw [hB1]; omega)
              (by rw [hB1]; omega) (by dsimp; omega) hj⟩
        · exact intervalProd_adv_AB hL (m := m + 1) (by omega) (by rw [hB1]; omega)
            (by rw [hB1]; omega) hi (by omega)
        · exact intervalProd_adv_BA hL (m := m + 1) (by omega) (by rw [hB1]; omega)
            (by rw [hB1]; omega) (by omega) hj
        · have hsplit : 6 * L = 4 * L + 2 * L := by omega
          rw [hsplit, intervalProd_add_adj, digraphComp_adj]
          exact ⟨⟨0, by omega⟩,
            intervalProd_adv_BA hL (m := m + 1) (by omega) (by rw [hB1]; omega)
              (by rw [hB1]; omega) (by omega) (by dsimp; omega),
            intervalProd_adv_AB hL (m := m + 2) (by omega) (by rw [hB2]; omega)
              (by rw [hB2]; omega) (by dsimp; omega) (by omega)⟩

/-- The diffusive start schedule $t_i = \langle i \rangle_L + 2$ from `main.tex:742`. -/
def adversarialStartSchedule (L : ℕ) : StartSchedule (2 * L) where
  activationTime i := i.val % L + 2
  pos _ := by omega

theorem adversarialStartSchedule_activationTime (L : ℕ) (i : Fin (2 * L)) :
    (adversarialStartSchedule L).activationTime i = i.val % L + 2 := by rfl

/-- `adversarialStartSchedule L` satisfies the diffusive start condition on
`adversarialDynamicGraph L`. -/
theorem isDiffusiveStart_adversarial {L : ℕ} (hL : 0 < L) :
    IsDiffusiveStart (adversarialDynamicGraph L) (adversarialStartSchedule L) := by
  intro t ht i j hadj hi
  rw [adversarialStartSchedule_activationTime] at hi ⊢
  by_cases htL : L + 1 ≤ t
  · have hjlt : j.val % L < L := Nat.mod_lt _ hL
    omega
  · rw [adversarialDynamicGraph_adj] at hadj
    rcases hadj with rfl | ⟨_, _, hj⟩ | ⟨hmod2, _, _⟩
    · omega
    · have hjmod : j.val % L = (t - 1) % L := by
        rw [hj, Nat.add_mod_left, Nat.mod_mod]
      have htmod : (t - 1) % L = t - 1 := Nat.mod_eq_of_lt (by omega)
      omega
    · have hdiv0 : (t - 1) / L = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0] at hmod2
      omega

/-- The effective communication graph of `(adversarialDynamicGraph L, adversarialStartSchedule L)`
matches `main.tex:733-740` verbatim. -/
theorem effectiveGraph_adversarial_adj (L t : ℕ) (i j : Fin (2 * L)) :
    (effectiveGraph (adversarialDynamicGraph L) (adversarialStartSchedule L) t).Adj i j ↔
      2 + max (i.val % L) (j.val % L) ≤ t ∧
      (i = j ∨
        (((t - 1) / L) % 4 = 0 ∧ i.val < L ∧ j.val = L + (t - 1) % L) ∨
        (((t - 1) / L) % 4 = 2 ∧ L ≤ i.val ∧ j.val = (t - 1) % L)) := by
  rw [effectiveGraph_adj, adversarialStartSchedule_activationTime,
    adversarialStartSchedule_activationTime, adversarialDynamicGraph_adj]
  constructor
  · rintro ⟨hi, hj, h⟩
    exact ⟨by omega, h⟩
  · rintro ⟨hmax, h⟩
    exact ⟨by omega, by omega, h⟩

/-! ### State family $(q_k^r)_{k, r \in \mathbb{N}}$ and Lemma 2 (`lem:states`) -/

/-- One isolated-node transition step: $q \mapsto \tau(q, \{\!\{\sigma(q)\}\!\})$. -/
def isoStep {Q M : Type*} (alg : Algorithm Q M) (q : Q) : Q :=
  alg.trans q (NonemptyMultiset.singleton (alg.send q))

/-- The non-empty multiset
$\{\!\{ \sigma(q_{\text{self}}), \sigma(q_s^L), \sigma(q_s^{L+1}), \dots, \sigma(q_s^{2L-1}) \}\!\}$
used in recurrence rule (b) of `main.tex:986-988`. -/
def groupRecvMsgs {Q M : Type*} (alg : Algorithm Q M) (L : ℕ) (qSelf qHead : Q) :
    NonemptyMultiset M where
  val := alg.send qSelf ::ₘ
    ((Finset.univ : Finset (Fin L)).val.map
      (fun m => alg.send ((isoStep alg)^[L + m.val] qHead)))
  ne_zero := by simp

@[simp]
theorem groupRecvMsgs_val {Q M : Type*} (alg : Algorithm Q M) (L : ℕ) (qSelf qHead : Q) :
    (groupRecvMsgs alg L qSelf qHead).val =
      alg.send qSelf ::ₘ
        ((Finset.univ : Finset (Fin L)).val.map
          (fun m => alg.send ((isoStep alg)^[L + m.val] qHead))) := by rfl

/-- The base state sequence $q_k^0$ defined by rules (a) and (b) of `main.tex:983-991`. -/
def dynHead {Q M : Type*} (alg : Algorithm Q M) (q₀ : Q) (L : ℕ) : ℕ → Q
  | 0 => q₀
  | 1 => q₀
  | k + 2 =>
      let qSelf := (isoStep alg)^[2 * L - 1] (dynHead alg q₀ L k)
      alg.trans qSelf (groupRecvMsgs alg L qSelf (dynHead alg q₀ L (k + 1)))

/-- The full state family $q_k^r$ of `main.tex:983-991`: $q_k^r = \text{isoStep}^r(q_k^0)$. -/
def dynState {Q M : Type*} (alg : Algorithm Q M) (q₀ : Q) (L : ℕ) (k r : ℕ) : Q :=
  (isoStep alg)^[r] (dynHead alg q₀ L k)

theorem dynState_zero_zero {Q M : Type*} (alg : Algorithm Q M) (q₀ : Q) (L : ℕ) :
    dynState alg q₀ L 0 0 = q₀ := by rfl

theorem dynState_one {Q M : Type*} (alg : Algorithm Q M) (q₀ : Q) (L r : ℕ) :
    dynState alg q₀ L 1 r = dynState alg q₀ L 0 r := by rfl

theorem dynState_succ_succ_zero {Q M : Type*} (alg : Algorithm Q M) (q₀ : Q) (L k : ℕ) :
    dynState alg q₀ L (k + 2) 0 =
      alg.trans (dynState alg q₀ L k (2 * L - 1))
        (groupRecvMsgs alg L (dynState alg q₀ L k (2 * L - 1)) (dynHead alg q₀ L (k + 1))) := by
  rfl

theorem dynState_succ {Q M : Type*} (alg : Algorithm Q M) (q₀ : Q) (L k r : ℕ) :
    dynState alg q₀ L k (r + 1) = isoStep alg (dynState alg q₀ L k r) :=
  Function.iterate_succ_apply' (isoStep alg) r (dynHead alg q₀ L k)

theorem dynState_periodic {Q M : Type*} [Finite Q] (alg : Algorithm Q M) (q₀ : Q) (k : ℕ) :
    ∀ r ≥ Nat.lcmUpto (Nat.card Q) - 1,
      dynState alg q₀ (Nat.lcmUpto (Nat.card Q)) k (r + Nat.lcmUpto (Nat.card Q)) =
        dynState alg q₀ (Nat.lcmUpto (Nat.card Q)) k r :=
  first_order_recurrence_periodic (isoStep alg) (dynState alg q₀ (Nat.lcmUpto (Nat.card Q)) k)
    (fun r => dynState_succ alg q₀ (Nat.lcmUpto (Nat.card Q)) k r)

private theorem dynState_periodic_mul {Q M : Type*} [Finite Q] (alg : Algorithm Q M) (q₀ : Q)
    (k c : ℕ) :
    let L := Nat.lcmUpto (Nat.card Q)
    ∀ r ≥ L - 1, dynState alg q₀ L k (r + c * L) = dynState alg q₀ L k r :=
  periodic_mul (dynState alg q₀ (Nat.lcmUpto (Nat.card Q)) k) (dynState_periodic alg q₀ k) c

private theorem dynState_mod_eq {Q M : Type*} [Finite Q] (alg : Algorithm Q M) (q₀ : Q)
    (k a : ℕ) :
    let L := Nat.lcmUpto (Nat.card Q)
    dynState alg q₀ L k (L + a) = dynState alg q₀ L k (L + a % L) := by
  intro L
  have hL : 0 < L := Nat.lcmUpto_pos _
  have hdiv : L + a = (L + a % L) + (a / L) * L := by
    have := Nat.div_add_mod a L
    linarith
  rw [hdiv]
  exact dynState_periodic_mul alg q₀ k (a / L) (L + a % L) (by omega)

/-! #### Neighbor characterizations in the adversarial execution -/

private theorem inNeighbors_adv_singleton {L : ℕ} {t : ℕ} {i : Fin (2 * L)}
    (hact : (adversarialStartSchedule L).activationTime i ≤ t)
    (hnoA : (((t - 1) / L) % 4 = 0 → i.val = L + (t - 1) % L → False))
    (hnoB : (((t - 1) / L) % 4 = 2 → i.val = (t - 1) % L → False)) :
    inNeighbors (adversarialDynamicGraph L) (adversarialStartSchedule L) t i = {i} := by
  ext u
  rw [mem_inNeighbors, effectiveGraph_adj, adversarialDynamicGraph_adj, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, rfl | ⟨h0, _, hi⟩ | ⟨h2, _, hi⟩⟩
    · rfl
    · exact False.elim (hnoA h0 hi)
    · exact False.elim (hnoB h2 hi)
  · rintro rfl
    exact ⟨hact, hact, Or.inl rfl⟩

private theorem exec_adv_iso_step {Q M : Type*} {L : ℕ} (alg : Algorithm Q M) (q₀ : Q)
    {t : ℕ} {i : Fin (2 * L)}
    (hact : (adversarialStartSchedule L).activationTime i ≤ t + 1)
    (hsingle : inNeighbors (adversarialDynamicGraph L) (adversarialStartSchedule L) (t + 1) i =
      {i}) :
    exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀) (t + 1) i =
      isoStep alg
        (exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀) t i) := by
  rw [exec_succ_active alg _ _ _ t i hact, receivedMsgs_singleton alg _ _ _ _ i hact hsingle]
  rfl

private theorem exec_adv_iso_run {Q M : Type*} {L : ℕ} (alg : Algorithm Q M) (q₀ : Q)
    (t₀ d : ℕ) (i : Fin (2 * L))
    (hact : ∀ r < d, (adversarialStartSchedule L).activationTime i ≤ t₀ + r + 1)
    (hsingle : ∀ r < d,
      inNeighbors (adversarialDynamicGraph L) (adversarialStartSchedule L) (t₀ + r + 1) i = {i}) :
    exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀) (t₀ + d) i =
      (isoStep alg)^[d]
        (exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀) t₀ i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, exec_adv_iso_step alg q₀ (hact d (by omega)) (hsingle d (by omega)),
      ih (fun r hr => hact r (by omega)) (fun r hr => hsingle r (by omega)),
      Function.iterate_succ_apply']

private theorem inNeighbors_adv_groupA {L : ℕ} (hL : 0 < L) {t : ℕ} (ht : L + 1 ≤ t)
    (h0 : ((t - 1) / L) % 4 = 0) {i : Fin (2 * L)} (hi : i.val = L + (t - 1) % L) :
    inNeighbors (adversarialDynamicGraph L) (adversarialStartSchedule L) t i =
      insert i (Finset.univ.filter (fun u : Fin (2 * L) => u.val < L)) := by
  ext u
  rw [mem_inNeighbors, effectiveGraph_adj, adversarialDynamicGraph_adj,
    Finset.mem_insert, Finset.mem_filter]
  have hact_all : ∀ x : Fin (2 * L), (adversarialStartSchedule L).activationTime x ≤ t := by
    intro x
    rw [adversarialStartSchedule_activationTime]
    have := Nat.mod_lt x.val hL
    omega
  constructor
  · rintro ⟨_, _, rfl | ⟨_, hu, _⟩ | ⟨h2, _, _⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Finset.mem_univ u, hu⟩
    · omega
  · rintro (rfl | ⟨_, hu⟩)
    · exact ⟨hact_all u, hact_all u, Or.inl rfl⟩
    · exact ⟨hact_all u, hact_all i, Or.inr (Or.inl ⟨h0, hu, hi⟩)⟩

private theorem inNeighbors_adv_groupB {L : ℕ} (hL : 0 < L) {t : ℕ} (ht : L + 1 ≤ t)
    (h2 : ((t - 1) / L) % 4 = 2) {i : Fin (2 * L)} (hi : i.val = (t - 1) % L) :
    inNeighbors (adversarialDynamicGraph L) (adversarialStartSchedule L) t i =
      insert i (Finset.univ.filter (fun u : Fin (2 * L) => L ≤ u.val)) := by
  ext u
  rw [mem_inNeighbors, effectiveGraph_adj, adversarialDynamicGraph_adj,
    Finset.mem_insert, Finset.mem_filter]
  have hact_all : ∀ x : Fin (2 * L), (adversarialStartSchedule L).activationTime x ≤ t := by
    intro x
    rw [adversarialStartSchedule_activationTime]
    have := Nat.mod_lt x.val hL
    omega
  constructor
  · rintro ⟨_, _, rfl | ⟨h0, _, _⟩ | ⟨_, hu, _⟩⟩
    · exact Or.inl rfl
    · omega
    · exact Or.inr ⟨Finset.mem_univ u, hu⟩
  · rintro (rfl | ⟨_, hu⟩)
    · exact ⟨hact_all u, hact_all u, Or.inl rfl⟩
    · exact ⟨hact_all u, hact_all i, Or.inr (Or.inr ⟨h2, hu, hi⟩)⟩

private theorem eq_zero_of_add_mod_eq {L x y : ℕ} (hx : x < L) (hy : y < L)
    (h : (x + y) % L = x) : y = 0 := by
  by_cases hsum : x + y < L
  · rw [Nat.mod_eq_of_lt hsum] at h; omega
  · have hsub : (x + y) % L = x + y - L := by
      have h1 : x + y = (x + y - L) + L := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at h; omega

private theorem multiset_map_shift_equiv {α : Type*} {L : ℕ} (hL : 0 < L) (r : ℕ) (g : Fin L → α) :
    (Finset.univ : Finset (Fin L)).val.map
      (fun m => g ⟨(L - 1 - m.val + r) % L, Nat.mod_lt _ hL⟩) =
    (Finset.univ : Finset (Fin L)).val.map g := by
  let φ : Fin L → Fin L := fun m => ⟨(L - 1 - m.val + r) % L, Nat.mod_lt _ hL⟩
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hval : (L - 1 - a.val + r) % L = (L - 1 - b.val + r) % L := congrArg Fin.val hab
    apply Fin.ext
    by_cases hle : a.val ≤ b.val
    · have hdiff : L - 1 - a.val + r = (L - 1 - b.val + r) + (b.val - a.val) := by omega
      have h1 : ((L - 1 - b.val + r) % L + (b.val - a.val)) % L = (L - 1 - b.val + r) % L := by
        rw [Nat.mod_add_mod, ← hdiff, hval]
      have hzero := eq_zero_of_add_mod_eq (Nat.mod_lt _ hL) (by omega : b.val - a.val < L) h1
      omega
    · have hdiff : L - 1 - b.val + r = (L - 1 - a.val + r) + (a.val - b.val) := by omega
      have h1 : ((L - 1 - a.val + r) % L + (a.val - b.val)) % L = (L - 1 - a.val + r) % L := by
        rw [Nat.mod_add_mod, ← hdiff, hval]
      have hzero := eq_zero_of_add_mod_eq (Nat.mod_lt _ hL) (by omega : a.val - b.val < L) h1
      omega
  have hφ_bij : Function.Bijective φ := Finite.injective_iff_bijective.mp hφ_inj
  let e : Fin L ≃ Fin L := Equiv.ofBijective φ hφ_bij
  have hcomp : (fun m => g (φ m)) = g ∘ e := rfl
  rw [hcomp, ← Multiset.map_map]
  congr 1
  have hfin : Finset.univ.map e.toEmbedding = (Finset.univ : Finset (Fin L)) := by
    ext x
    simp
  exact congrArg Finset.val hfin

private def embedGroupA (L : ℕ) : Fin L ↪ Fin (2 * L) where
  toFun m := ⟨m.val, by omega⟩
  inj' a b h := by
    have hv : a.val = b.val := congrArg (Fin.val : Fin (2 * L) → ℕ) h
    exact Fin.ext hv

private def embedGroupB (L : ℕ) : Fin L ↪ Fin (2 * L) where
  toFun m := ⟨L + m.val, by omega⟩
  inj' a b h := by
    have hv : L + a.val = L + b.val := congrArg Fin.val h
    exact Fin.ext (by omega)

private theorem embedGroupA_val (L : ℕ) (m : Fin L) : (embedGroupA L m).val = m.val := rfl

private theorem embedGroupB_val (L : ℕ) (m : Fin L) : (embedGroupB L m).val = L + m.val := rfl

private theorem filter_lt_eq_map {L : ℕ} :
    Finset.univ.filter (fun u : Fin (2 * L) => u.val < L) =
      (Finset.univ : Finset (Fin L)).map (embedGroupA L) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hu
    exact ⟨⟨u.val, hu⟩, Fin.ext rfl⟩
  · rintro ⟨m, rfl⟩
    rw [embedGroupA_val]
    exact m.isLt

private theorem filter_ge_eq_map {L : ℕ} :
    Finset.univ.filter (fun u : Fin (2 * L) => L ≤ u.val) =
      (Finset.univ : Finset (Fin L)).map (embedGroupB L) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hu
    refine ⟨⟨u.val - L, by omega⟩, Fin.ext ?_⟩
    rw [embedGroupB_val]
    dsimp only
    omega
  · rintro ⟨m, rfl⟩
    rw [embedGroupB_val]
    omega

/-- **Lemma 2** (`lem:states`, `main.tex:997-1006`): In the execution of `alg` on
`(adversarialDynamicGraph L, adversarialStartSchedule L)` where $L = |\mathcal{Q}|^!$ and all nodes
start in $q_0$, for every positive integer $k$ and every node $i \in [2L]$,
$s_i(2kL) = q_{k + \lambda}^{2L - 1 - \langle i \rangle_L}$, where $\lambda = -1$ if
$(i \ge L) \mathbin{\mathrm{xor}} (k\text{ is odd})$ and $\lambda = 0$ otherwise. -/
theorem adversarial_exec_states {Q M : Type*} [Finite Q] (alg : Algorithm Q M) (q₀ : Q) :
    let L := Nat.lcmUpto (Nat.card Q)
    ∀ k : ℕ, 1 ≤ k → ∀ i : Fin (2 * L),
      exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
        (2 * k * L) i =
      dynState alg q₀ L (if xor (decide (L ≤ i.val)) (decide (k % 2 = 1)) then k - 1 else k)
        (2 * L - 1 - i.val % L) := by
  intro L
  have hL : 0 < L := Nat.lcmUpto_pos _
  let s := exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · -- Base case: k = 1 (round 2L)
      intro i
      have hrem : i.val % L < L := Nat.mod_lt _ hL
      have hpass : exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
          (i.val % L + 1) i = q₀ :=
        exec_eq_init_of_lt_activationTime alg _ _ _ (by
          rw [adversarialStartSchedule_activationTime]; omega)
      have hrun := exec_adv_iso_run alg q₀ (i.val % L + 1) (2 * L - 1 - i.val % L) i
        (fun r hr => by rw [adversarialStartSchedule_activationTime]; omega)
        (fun r hr => by
          refine inNeighbors_adv_singleton (by rw [adversarialStartSchedule_activationTime]; omega)
            ?_ ?_
          · intro h0 hi
            by_cases hlt : i.val % L + 1 + r + 1 ≤ L
            · have hmod : (i.val % L + 1 + r + 1 - 1) % L = i.val % L + 1 + r :=
                Nat.mod_eq_of_lt (by omega)
              have hi' := congrArg (· % L) hi
              rw [Nat.add_mod_left, Nat.mod_mod, hmod] at hi'
              omega
            · have hdiv : (i.val % L + 1 + r + 1 - 1) / L = 1 := by
                have h2 : i.val % L + 1 + r + 1 - 1 = L * 1 + (i.val % L + 1 + r - L) := by omega
                rw [h2, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega)]
              rw [hdiv] at h0
              omega
          · intro h2 _
            let q := (i.val % L + 1 + r + 1 - 1) / L
            have hq : q ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr (by omega))
            change q % 4 = 2 at h2
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with hq' | hq' <;>
              rw [hq'] at h2 <;> omega)
      have hsum : i.val % L + 1 + (2 * L - 1 - i.val % L) = 2 * 1 * L := by omega
      rw [hsum, hpass] at hrun
      change exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
        (2 * 1 * L) i = _
      rw [hrun]
      by_cases hi : L ≤ i.val
      · simp only [hi, decide_true, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
        rw [dynState_one]
        rfl
      · simp only [hi, decide_false, decide_true, Bool.xor_true, Bool.not_false,
          ↓reduceIte, Nat.sub_self]
        rfl
    · -- Inductive step: k ≥ 1 → k + 1 (rounds 2kL + 1 .. 2(k + 1)L)
      have hih := ih hkpos
      have hkL : L ≤ k * L := Nat.le_mul_of_pos_left L hkpos
      have h2kL_eq : 2 * k * L = 2 * (k * L) := by ring
      -- Helper: any round t in [2kL + 1, 2(k+1)L] has all nodes active.
      have hact_all : ∀ t ≥ 2 * k * L + 1, ∀ x : Fin (2 * L),
          (adversarialStartSchedule L).activationTime x ≤ t := by
        intro t ht x
        rw [adversarialStartSchedule_activationTime]
        have := Nat.mod_lt x.val hL
        omega
      by_cases hkodd : k % 2 = 1
      · -- Odd k: group B (≥ L) is isolated for all 2L rounds; group A (< L) receives from B.
        have hB_run : ∀ d ≤ 2 * L, ∀ u : Fin (2 * L), L ≤ u.val →
            s (2 * k * L + d) u = dynState alg q₀ L k (2 * L - 1 - u.val % L + d) := by
          intro d hd u hu
          have hrun := exec_adv_iso_run alg q₀ (2 * k * L) d u
            (fun r hr => hact_all _ (by omega) u)
            (fun r hr => by
              refine inNeighbors_adv_singleton (hact_all _ (by omega) u) ?_ ?_
              · intro h0 _
                have hdiv : (2 * k * L + r + 1 - 1) / L = 2 * k + r / L := by
                  have h1 : 2 * k * L + r + 1 - 1 = L * (2 * k) + r := by ring_nf; omega
                  rw [h1, Nat.mul_add_div hL]
                let q := r / L
                have hq : q ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr (by omega))
                rw [hdiv] at h0
                change (2 * k + q) % 4 = 0 at h0
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with hq' | hq' <;>
                  rw [hq'] at h0 <;> omega
              · intro _ hu'
                have := Nat.mod_lt (2 * k * L + r + 1 - 1) hL
                omega)
          have hbase : exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L)
              (fun _ => q₀) (2 * k * L) u = dynState alg q₀ L k (2 * L - 1 - u.val % L) := by
            have := hih u
            simpa [hu, hkodd] using this
          change exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
            (2 * k * L + d) u = _
          rw [hrun, hbase]
          unfold dynState
          rw [← Function.iterate_add_apply, Nat.add_comm]
        intro i
        have hk1even : (k + 1) % 2 ≠ 1 := by omega
        by_cases hi : L ≤ i.val
        · -- i ∈ group B: stays in loop k, advances by 2L, periodic back to 2L - 1 - i%L.
          simp only [hi, decide_true, hk1even, decide_false, Bool.xor_false, ↓reduceIte,
            Nat.add_sub_cancel]
          have h2L : 2 * (k + 1) * L = 2 * k * L + 2 * L := by ring
          rw [h2L]
          change s (2 * k * L + 2 * L) i = _
          rw [hB_run (2 * L) le_rfl i hi]
          have hrem : i.val % L < L := Nat.mod_lt _ hL
          have hadd : 2 * L - 1 - i.val % L + 2 * L = (2 * L - 1 - i.val % L) + 2 * L := rfl
          rw [hadd]
          exact dynState_periodic_mul alg q₀ k 2 (2 * L - 1 - i.val % L) (by omega)
        · -- i ∈ group A (i.val < L): isolated for i rounds, receives from B at round 2kL+i+1,
          -- then isolated for 2L - 1 - i rounds.
          have hilt : i.val < L := by omega
          have himod : i.val % L = i.val := Nat.mod_eq_of_lt hilt
          simp only [hi, decide_false, hk1even, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
          -- Phase 1: rounds 2kL + 1 .. 2kL + i (isolated)
          have hphase1 : s (2 * k * L + i.val) i = dynState alg q₀ L (k - 1) (2 * L - 1) := by
            have hrun := exec_adv_iso_run alg q₀ (2 * k * L) i.val i
              (fun r hr => hact_all _ (by omega) i)
              (fun r hr => by
                refine inNeighbors_adv_singleton (hact_all _ (by omega) i) ?_ ?_
                · intro _ hi'; omega
                · intro _ hi'
                  have h1 : 2 * k * L + r + 1 - 1 = L * (2 * k) + r := by ring_nf; omega
                  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hi'
                  omega)
            have hbase : exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L)
                (fun _ => q₀) (2 * k * L) i =
                dynState alg q₀ L (k - 1) (2 * L - 1 - i.val) := by
              have := hih i
              simpa [hi, hkodd, himod] using this
            change exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
              (2 * k * L + i.val) i = _
            rw [hrun, hbase]
            unfold dynState
            rw [← Function.iterate_add_apply, Nat.add_comm]
            congr 1
            omega
          -- Phase 2: round 2kL + i + 1 (receives from self and all of group B)
          have hphase2 : s (2 * k * L + i.val + 1) i = dynHead alg q₀ L (k + 1) := by
            change exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
              (2 * k * L + i.val + 1) i = _
            rw [exec_succ_active alg _ _ _ (2 * k * L + i.val) i (hact_all _ (by omega) i)]
            have hdiv2 : ((2 * k * L + i.val + 1 - 1) / L) % 4 = 2 := by
              have h1 : 2 * k * L + i.val + 1 - 1 = L * (2 * k) + i.val := by ring_nf; omega
              rw [h1, Nat.mul_add_div hL, Nat.div_eq_of_lt hilt, Nat.add_zero]
              omega
            have hmod_i : i.val = (2 * k * L + i.val + 1 - 1) % L := by
              have h1 : 2 * k * L + i.val + 1 - 1 = L * (2 * k) + i.val := by ring_nf; omega
              rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hilt]
            have hnbrs := inNeighbors_adv_groupB hL (by omega) hdiv2 hmod_i
            have hnotmem : i ∉ Finset.univ.filter (fun u : Fin (2 * L) => L ≤ u.val) := by
              simp [hi]
            have hmsgs : receivedMsgs alg (adversarialDynamicGraph L) (adversarialStartSchedule L)
                (2 * k * L + i.val + 1) (s (2 * k * L + i.val)) i (hact_all _ (by omega) i) =
              groupRecvMsgs alg L (dynState alg q₀ L (k - 1) (2 * L - 1))
                (dynHead alg q₀ L k) := by
              ext
              rw [receivedMsgs_eq_of_inNeighbors_eq alg _ _ _ _ _ _ hnbrs,
                Finset.insert_val_of_notMem hnotmem, Multiset.map_cons, hphase1,
                groupRecvMsgs_val]
              congr 1
              rw [filter_ge_eq_map, Finset.map_val, Multiset.map_map]
              have hfun :
                  (fun m : Fin L => alg.send (s (2 * k * L + i.val) ⟨L + m.val, by omega⟩)) =
                  (fun m : Fin L => alg.send ((isoStep alg)^[L +
                    (L - 1 - m.val + i.val) % L] (dynHead alg q₀ L k))) := by
                funext m
                rw [hB_run i.val (by omega) ⟨L + m.val, by omega⟩ (by dsimp; omega)]
                have hmmod : (L + m.val) % L = m.val := by
                  rw [Nat.add_mod_left, Nat.mod_eq_of_lt m.isLt]
                dsimp only
                rw [hmmod]
                have hexp : 2 * L - 1 - m.val + i.val = L + (L - 1 - m.val + i.val) := by omega
                rw [hexp, dynState_mod_eq alg q₀ k (L - 1 - m.val + i.val)]
                rfl
              rw [show (fun x => alg.send (s (2 * k * L + i.val) x)) ∘ (embedGroupB L) =
                (fun m : Fin L => alg.send (s (2 * k * L + i.val) ⟨L + m.val, by omega⟩)) from rfl,
                hfun]
              exact multiset_map_shift_equiv hL i.val
                (fun m : Fin L => alg.send ((isoStep alg)^[L + m.val] (dynHead alg q₀ L k)))
            change alg.trans (s (2 * k * L + i.val) i) _ = _
            rw [hmsgs, hphase1]
            have hk_eq : k + 1 = (k - 1) + 2 := by omega
            have hk_eq' : (k - 1) + 1 = k := by omega
            rw [hk_eq]
            change alg.trans (dynState alg q₀ L (k - 1) (2 * L - 1))
              (groupRecvMsgs alg L (dynState alg q₀ L (k - 1) (2 * L - 1))
                (dynHead alg q₀ L k)) = dynState alg q₀ L ((k - 1) + 2) 0
            rw [dynState_succ_succ_zero, hk_eq']
          -- Phase 3: rounds 2kL + i + 2 .. 2(k + 1)L (isolated for 2L - 1 - i rounds)
          have hrun3 := exec_adv_iso_run alg q₀ (2 * k * L + i.val + 1) (2 * L - 1 - i.val) i
            (fun r hr => hact_all _ (by omega) i)
            (fun r hr => by
              refine inNeighbors_adv_singleton (hact_all _ (by omega) i) ?_ ?_
              · intro h0 _
                have h1 : 2 * k * L + i.val + 1 + r + 1 - 1 =
                    L * (2 * k) + (i.val + 1 + r) := by ring_nf; omega
                let q := (i.val + 1 + r) / L
                have hq : q ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr (by omega))
                rw [h1, Nat.mul_add_div hL] at h0
                change (2 * k + q) % 4 = 0 at h0
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with hq' | hq' <;>
                  rw [hq'] at h0 <;> omega
              · intro h2 hi'
                have h1 : 2 * k * L + i.val + 1 + r + 1 - 1 =
                    L * (2 * k) + (i.val + 1 + r) := by ring_nf; omega
                by_cases hltL : i.val + 1 + r < L
                · rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hltL] at hi'
                  omega
                · have hdiv1 : (i.val + 1 + r) / L = 1 := by
                    have hsub : i.val + 1 + r = L * 1 + (i.val + 1 + r - L) := by omega
                    rw [hsub, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega)]
                  rw [h1, Nat.mul_add_div hL, hdiv1] at h2
                  omega)
          have hsum3 : 2 * k * L + i.val + 1 + (2 * L - 1 - i.val) = 2 * (k + 1) * L := by
            ring_nf; omega
          rw [hsum3] at hrun3
          change exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
            (2 * (k + 1) * L) i = _
          rw [hrun3]
          change (isoStep alg)^[2 * L - 1 - i.val] (s (2 * k * L + i.val + 1) i) = _
          rw [hphase2, himod]
          rfl
      · -- Even k (≥ 2): group A (< L) is isolated for 2L rounds; group B receives from A.
        have hkeven : k % 2 = 0 := by omega
        have hk1odd : (k + 1) % 2 = 1 := by omega
        have hA_run : ∀ d ≤ 2 * L, ∀ u : Fin (2 * L), u.val < L →
            s (2 * k * L + d) u = dynState alg q₀ L k (2 * L - 1 - u.val % L + d) := by
          intro d hd u hu
          have hrun := exec_adv_iso_run alg q₀ (2 * k * L) d u
            (fun r hr => hact_all _ (by omega) u)
            (fun r hr => by
              refine inNeighbors_adv_singleton (hact_all _ (by omega) u) ?_ ?_
              · intro _ hu'; omega
              · intro h2 _
                have h1 : 2 * k * L + r + 1 - 1 = L * (2 * k) + r := by ring_nf; omega
                let q := r / L
                have hq : q ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr (by omega))
                rw [h1, Nat.mul_add_div hL] at h2
                change (2 * k + q) % 4 = 2 at h2
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with hq' | hq' <;>
                  rw [hq'] at h2 <;> omega)
          have hbase : exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L)
              (fun _ => q₀) (2 * k * L) u = dynState alg q₀ L k (2 * L - 1 - u.val % L) := by
            have := hih u
            have hnot : ¬ L ≤ u.val := by omega
            simpa [hnot, hkodd] using this
          change exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
            (2 * k * L + d) u = _
          rw [hrun, hbase]
          unfold dynState
          rw [← Function.iterate_add_apply, Nat.add_comm]
        intro i
        by_cases hi : L ≤ i.val
        · -- i ∈ group B (i.val ≥ L): write r₀ = i.val - L = i.val % L.
          let r₀ : ℕ := i.val - L
          have hr₀lt : r₀ < L := by omega
          have himod : i.val % L = r₀ := by
            have h1 : i.val = L + r₀ := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hr₀lt]
          simp only [hi, decide_true, hk1odd, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
          -- Phase 1: isolated for r₀ rounds
          have hphase1 : s (2 * k * L + r₀) i = dynState alg q₀ L (k - 1) (2 * L - 1) := by
            have hrun := exec_adv_iso_run alg q₀ (2 * k * L) r₀ i
              (fun r hr => hact_all _ (by omega) i)
              (fun r hr => by
                refine inNeighbors_adv_singleton (hact_all _ (by omega) i) ?_ ?_
                · intro _ hi'
                  have h1 : 2 * k * L + r + 1 - 1 = L * (2 * k) + r := by ring_nf; omega
                  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hi'
                  omega
                · intro _ hi'
                  have := Nat.mod_lt (2 * k * L + r + 1 - 1) hL
                  omega)
            have hbase : exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L)
                (fun _ => q₀) (2 * k * L) i =
                dynState alg q₀ L (k - 1) (2 * L - 1 - r₀) := by
              have := hih i
              simpa [hi, hkodd, himod] using this
            change exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
              (2 * k * L + r₀) i = _
            rw [hrun, hbase]
            unfold dynState
            rw [← Function.iterate_add_apply, Nat.add_comm]
            congr 1
            omega
          -- Phase 2: round 2kL + r₀ + 1 (receives from self and all of group A)
          have hphase2 : s (2 * k * L + r₀ + 1) i = dynHead alg q₀ L (k + 1) := by
            change exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
              (2 * k * L + r₀ + 1) i = _
            rw [exec_succ_active alg _ _ _ (2 * k * L + r₀) i (hact_all _ (by omega) i)]
            have hdiv0 : ((2 * k * L + r₀ + 1 - 1) / L) % 4 = 0 := by
              have h1 : 2 * k * L + r₀ + 1 - 1 = L * (2 * k) + r₀ := by ring_nf; omega
              rw [h1, Nat.mul_add_div hL, Nat.div_eq_of_lt hr₀lt, Nat.add_zero]
              omega
            have hmod_i : i.val = L + (2 * k * L + r₀ + 1 - 1) % L := by
              have h1 : 2 * k * L + r₀ + 1 - 1 = L * (2 * k) + r₀ := by ring_nf; omega
              rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀lt]
              omega
            have hnbrs := inNeighbors_adv_groupA hL (by omega) hdiv0 hmod_i
            have hnotmem : i ∉ Finset.univ.filter (fun u : Fin (2 * L) => u.val < L) := by
              simp [show ¬ i.val < L by omega]
            have hmsgs : receivedMsgs alg (adversarialDynamicGraph L) (adversarialStartSchedule L)
                (2 * k * L + r₀ + 1) (s (2 * k * L + r₀)) i (hact_all _ (by omega) i) =
              groupRecvMsgs alg L (dynState alg q₀ L (k - 1) (2 * L - 1))
                (dynHead alg q₀ L k) := by
              ext
              rw [receivedMsgs_eq_of_inNeighbors_eq alg _ _ _ _ _ _ hnbrs,
                Finset.insert_val_of_notMem hnotmem, Multiset.map_cons, hphase1,
                groupRecvMsgs_val]
              congr 1
              rw [filter_lt_eq_map, Finset.map_val, Multiset.map_map]
              have hfun : (fun m : Fin L => alg.send (s (2 * k * L + r₀) ⟨m.val, by omega⟩)) =
                  (fun m : Fin L => alg.send ((isoStep alg)^[L +
                    (L - 1 - m.val + r₀) % L] (dynHead alg q₀ L k))) := by
                funext m
                rw [hA_run r₀ (by omega) ⟨m.val, by omega⟩ m.isLt]
                have hmmod : m.val % L = m.val := Nat.mod_eq_of_lt m.isLt
                dsimp only
                rw [hmmod]
                have hexp : 2 * L - 1 - m.val + r₀ = L + (L - 1 - m.val + r₀) := by omega
                rw [hexp, dynState_mod_eq alg q₀ k (L - 1 - m.val + r₀)]
                rfl
              rw [show (fun x => alg.send (s (2 * k * L + r₀) x)) ∘ (embedGroupA L) =
                (fun m : Fin L => alg.send (s (2 * k * L + r₀) ⟨m.val, by omega⟩)) from rfl,
                hfun]
              exact multiset_map_shift_equiv hL r₀
                (fun m : Fin L => alg.send ((isoStep alg)^[L + m.val] (dynHead alg q₀ L k)))
            change alg.trans (s (2 * k * L + r₀) i) _ = _
            rw [hmsgs, hphase1]
            have hk_eq : k + 1 = (k - 1) + 2 := by omega
            have hk_eq' : (k - 1) + 1 = k := by omega
            rw [hk_eq]
            change alg.trans (dynState alg q₀ L (k - 1) (2 * L - 1))
              (groupRecvMsgs alg L (dynState alg q₀ L (k - 1) (2 * L - 1))
                (dynHead alg q₀ L k)) = dynState alg q₀ L ((k - 1) + 2) 0
            rw [dynState_succ_succ_zero, hk_eq']
          -- Phase 3: isolated for 2L - 1 - r₀ rounds
          have hrun3 := exec_adv_iso_run alg q₀ (2 * k * L + r₀ + 1) (2 * L - 1 - r₀) i
            (fun r hr => hact_all _ (by omega) i)
            (fun r hr => by
              refine inNeighbors_adv_singleton (hact_all _ (by omega) i) ?_ ?_
              · intro h0 hi'
                have h1 : 2 * k * L + r₀ + 1 + r + 1 - 1 =
                    L * (2 * k) + (r₀ + 1 + r) := by ring_nf; omega
                by_cases hltL : r₀ + 1 + r < L
                · rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hltL] at hi'
                  omega
                · have hdiv1 : (r₀ + 1 + r) / L = 1 := by
                    have hsub : r₀ + 1 + r = L * 1 + (r₀ + 1 + r - L) := by omega
                    rw [hsub, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega)]
                  rw [h1, Nat.mul_add_div hL, hdiv1] at h0
                  omega
              · intro h2 _
                have h1 : 2 * k * L + r₀ + 1 + r + 1 - 1 =
                    L * (2 * k) + (r₀ + 1 + r) := by ring_nf; omega
                let q := (r₀ + 1 + r) / L
                have hq : q ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr (by omega))
                rw [h1, Nat.mul_add_div hL] at h2
                change (2 * k + q) % 4 = 2 at h2
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with hq' | hq' <;>
                  rw [hq'] at h2 <;> omega)
          have hsum3 : 2 * k * L + r₀ + 1 + (2 * L - 1 - r₀) = 2 * (k + 1) * L := by
            ring_nf; omega
          rw [hsum3] at hrun3
          change exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
            (2 * (k + 1) * L) i = _
          rw [hrun3]
          change (isoStep alg)^[2 * L - 1 - r₀] (s (2 * k * L + r₀ + 1) i) = _
          rw [hphase2, himod]
          rfl
        · -- i ∈ group A (i.val < L): stays in loop k, periodic back to 2L - 1 - i%L.
          simp only [hi, decide_false, hk1odd, decide_true, Bool.xor_true, Bool.not_false,
            ↓reduceIte, Nat.add_sub_cancel]
          have h2L : 2 * (k + 1) * L = 2 * k * L + 2 * L := by ring
          rw [h2L]
          change s (2 * k * L + 2 * L) i = _
          rw [hA_run (2 * L) le_rfl i (by omega)]
          have hrem : i.val % L < L := Nat.mod_lt _ hL
          have hadd : 2 * L - 1 - i.val % L + 2 * L = (2 * L - 1 - i.val % L) + 2 * L := rfl
          rw [hadd]
          exact dynState_periodic_mul alg q₀ k 2 (2 * L - 1 - i.val % L) (by omega)

/-! ### Theorem 4: Impossibility in dynamic networks with finite dynamic diameter -/

/-- The adversarial execution on $2 |\mathcal{Q}|^!$ nodes fails to synchronize mod $P > 1$. -/
theorem not_achievesSync_adversarial {Q M : Type*} [Finite Q] {alg : Algorithm Q M} {P : ℕ}
    (hP : 1 < P) {q₀ : Q} :
    let L := Nat.lcmUpto (Nat.card Q)
    ¬ AchievesSync alg P
        (exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)) := by
  intro L
  have hL : 0 < L := Nat.lcmUpto_pos _
  by_cases hL1 : L = 1
  · -- When L = 1, |Q| = 1, so Q is a subsingleton and every execution is constant.
    have hcard_le : Nat.card Q ≤ 1 := by
      have := self_le_lcmUpto (Nat.card Q)
      omega
    have hcard_pos : 0 < Nat.card Q := Nat.card_pos_iff.mpr ⟨⟨q₀⟩, inferInstance⟩
    have hsub : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp (by omega)).1
    exact not_achievesSync_of_const hP (i := ⟨0, by omega⟩) (q := q₀)
      (fun t => Subsingleton.elim _ q₀)
  · -- When L ≥ 2, Lemma 2 yields s_1(4kL + 1) = q_{2k}^{2L - 1} = s_0(4kL) for every k ≥ 1.
    have hL2 : 2 ≤ L := by omega
    refine not_achievesSync_of_frequently_shifted hP
      (i := (⟨1, by omega⟩ : Fin (2 * L))) (j := (⟨0, by omega⟩ : Fin (2 * L))) ?_
    intro t₀
    let k : ℕ := t₀ + 1
    have hk_ge : t₀ ≤ 4 * k * L := by
      have h2 : k ≤ k * L := Nat.le_mul_of_pos_right k hL
      have hmul : 4 * k * L = 4 * (k * L) := by ring
      rw [hmul]
      dsimp only [k] at h2 ⊢
      omega
    refine ⟨4 * k * L, hk_ge, ?_⟩
    have h4k : 4 * k * L = 2 * (2 * k) * L := by ring
    have hs0 : exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
        (2 * (2 * k) * L) ⟨0, by omega⟩ = dynState alg q₀ L (2 * k) (2 * L - 1) := by
      have h := adversarial_exec_states alg q₀ (2 * k) (by omega) ⟨0, by omega⟩
      change exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
        (2 * (2 * k) * L) ⟨0, by omega⟩ =
        dynState alg q₀ L (if xor (decide (L ≤ 0)) (decide ((2 * k) % 2 = 1))
          then 2 * k - 1 else 2 * k) (2 * L - 1 - 0 % L) at h
      have h0lt : ¬ L ≤ 0 := by omega
      have h2keven : (2 * k) % 2 ≠ 1 := by omega
      simpa [h0lt, h2keven] using h
    have hs1 : exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
        (2 * (2 * k) * L) ⟨1, by omega⟩ = dynState alg q₀ L (2 * k) (2 * L - 1 - 1) := by
      have h := adversarial_exec_states alg q₀ (2 * k) (by omega) ⟨1, by omega⟩
      change exec alg (adversarialDynamicGraph L) (adversarialStartSchedule L) (fun _ => q₀)
        (2 * (2 * k) * L) ⟨1, by omega⟩ =
        dynState alg q₀ L (if xor (decide (L ≤ 1)) (decide ((2 * k) % 2 = 1))
          then 2 * k - 1 else 2 * k) (2 * L - 1 - 1 % L) at h
      have h1lt : ¬ L ≤ 1 := by omega
      have h2keven : (2 * k) % 2 ≠ 1 := by omega
      have h1mod : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
      simpa [h1lt, h2keven, h1mod] using h
    have hact1 : (adversarialStartSchedule L).activationTime ⟨1, by omega⟩ ≤ 4 * k * L + 1 := by
      rw [adversarialStartSchedule_activationTime]
      dsimp only
      rw [Nat.mod_eq_of_lt (by omega : 1 < L)]
      have hkl : 1 * 2 ≤ k * L := Nat.mul_le_mul (by dsimp [k]; omega) hL2
      have hmul : 4 * k * L = 4 * (k * L) := by ring
      rw [hmul]
      omega
    have hsingle1 : inNeighbors (adversarialDynamicGraph L) (adversarialStartSchedule L)
        (4 * k * L + 1) ⟨1, by omega⟩ = {⟨1, by omega⟩} := by
      refine inNeighbors_adv_singleton hact1 ?_ ?_
      · intro _ h1; dsimp at h1; omega
      · intro h2 _
        have h1 : 4 * k * L + 1 - 1 = L * (4 * k) + 0 := by ring_nf; omega
        rw [h1, Nat.mul_add_div hL, Nat.div_eq_of_lt hL, Nat.add_zero] at h2
        omega
    rw [exec_adv_iso_step alg q₀ hact1 hsingle1, h4k, hs1, hs0, ← dynState_succ]
    congr 1
    omega

/-- **Theorem 4** (`thm:no_dynamic_algo`, `main.tex:692-695`): For any period $P > 1$, no
bounded-memory algorithm solves the mod-$P$ synchronization problem in the class of dynamic
networks with finite dynamic diameter, even under diffusive starts. -/
theorem no_dynamic_diffusive_sync {Q M : Type*} [Finite Q] {alg : Algorithm Q M} {P : ℕ}
    (hP : 1 < P) :
    ¬ SolvesDynamicDiffusiveSync alg P := by
  intro hsolve
  obtain ⟨q₀, hq₀⟩ := alg.initStates_nonempty
  let L := Nat.lcmUpto (Nat.card Q)
  have hL : 0 < L := Nat.lcmUpto_pos _
  have hsync := hsolve (2 * L) (by omega)
    (adversarialDynamicGraph L) (adversarialStartSchedule L)
    ⟨6 * L, hasDynamicDiameterBound_adversarialDynamicGraph hL⟩
    (isDiffusiveStart_adversarial hL)
    (fun _ => q₀) (fun _ => hq₀)
  exact not_achievesSync_adversarial hP hsync

/-- Corollary of Theorem 4: no bounded-memory algorithm solves mod-$P$ synchronization ($P > 1$)
in the class $\mathcal{C}$ of dynamic networks with finite dynamic diameter under arbitrary
asynchronous starts. -/
theorem no_dynamic_sync {Q M : Type*} [Finite Q] {alg : Algorithm Q M} {P : ℕ} (hP : 1 < P) :
    ¬ SolvesDynamicSync alg P :=
  fun h => no_dynamic_diffusive_sync hP (solvesDynamicDiffusiveSync_of_solvesDynamicSync h)

/-- Quantitative consequence of the adversarial construction in Theorem 4 (used in Theorem 5,
`main.tex:1178`): any finite-state algorithm solving mod-$P$ synchronization ($P > 1$) in
$\mathcal{C}_{\le n}$ (even under diffusive starts) satisfies $n < 2 |\mathcal{Q}|^!$. -/
theorem lcmUpto_card_gt_half {Q M : Type*} [Finite Q] {alg : Algorithm Q M} {P n : ℕ}
    (hP : 1 < P) (hsolve : SolvesDynamicDiffusiveSyncLe alg P n) :
    n < 2 * Nat.lcmUpto (Nat.card Q) := by
  by_contra hle
  push Not at hle
  obtain ⟨q₀, hq₀⟩ := alg.initStates_nonempty
  let L := Nat.lcmUpto (Nat.card Q)
  have hL : 0 < L := Nat.lcmUpto_pos _
  have hsync := hsolve (2 * L) (by omega) hle
    (adversarialDynamicGraph L) (adversarialStartSchedule L)
    ⟨6 * L, hasDynamicDiameterBound_adversarialDynamicGraph hL⟩
    (isDiffusiveStart_adversarial hL)
    (fun _ => q₀) (fun _ => hq₀)
  exact not_achievesSync_adversarial hP hsync

end Papers.arxiv_2411_10289
