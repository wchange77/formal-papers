module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Simplified Tight Bounds
   for Monotone Minimal Perfect Hashing", arXiv:2403.07760, https://arxiv.org/abs/2403.07760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07760.BlindTrie

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part 2b): The BBPV $O(n \log\log\log u + \log\log u)$ Deterministic MMPHF

This module completes the unconditional (standard Lean axioms) proof of the
Belazzougui–Boldi–Pagh–Vigna (BBPV) MMPHF upper bound cited in Section 2 (`\label{sec:prelim}`,
line 106) of Dmitry Kosolobov's *Simplified Tight Bounds for Monotone Minimal Perfect Hashing*
(`arXiv:2403.07760`), assembling the compacted blind trie from `BlindTrie.lean`, the indexed
approximate-membership Bloom filter (`exists_bloomFilter_family_indexed`), and two static functions
(`exists_staticFunction_family`) into `exists_bbpv_mmphf`.
-/

public section

namespace Papers.arxiv_2403_07760

/-- Bounds `log₂ (4 * clog₂ (clog₂ u + 2))` by `5 * iterLog3 u` for all `u ≥ 2`. -/
theorem logb_four_mul_clog_clog_le {u : ℕ} (hu : 2 ≤ u) :
    Real.logb 2 ((4 * Nat.clog 2 (Nat.clog 2 u + 2) : ℕ) : ℝ) ≤ 5 * iterLog3 (u : ℝ) := by
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have hiter_ge1 : (1 : ℝ) ≤ iterLog3 (u : ℝ) := one_le_iterLog3 (u : ℝ)
  have hclog_pos : 1 ≤ Nat.clog 2 (Nat.clog 2 u + 2) :=
    Nat.clog_pos (by norm_num) (by omega)
  have h4t_pos : (0 : ℝ) < ((4 * Nat.clog 2 (Nat.clog 2 u + 2) : ℕ) : ℝ) := by
    have : 0 < 4 * Nat.clog 2 (Nat.clog 2 u + 2) := by omega
    exact_mod_cast this
  by_cases hu16 : 16 ≤ u
  · have hu16R : (16 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu16
    have hiter_eq := iterLog3_of_ge_sixteen hu16R
    have hlog1_ge4 : (4 : ℝ) ≤ Real.logb 2 (u : ℝ) := by
      have h := Real.logb_le_logb_of_le h2gt1 (by norm_num) hu16R
      have h16p : Real.logb 2 (16 : ℝ) = 4 := by
        have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [this, Real.logb_pow, Real.logb_self_eq_one h2gt1]; norm_num
      linarith
    have hlog2_ge2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (u : ℝ)) := by
      have h := Real.logb_le_logb_of_le h2gt1 (by norm_num) hlog1_ge4
      have h4p : Real.logb 2 (4 : ℝ) = 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.logb_pow, Real.logb_self_eq_one h2gt1]; norm_num
      linarith
    have hw_le : (Nat.clog 2 u : ℝ) ≤ Real.logb 2 (u : ℝ) + 1 :=
      nat_clog_le_logb_add_one (by omega)
    have hw2_le : ((Nat.clog 2 u + 2 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (u : ℝ) := by
      push_cast; linarith
    have ht_le : (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ) ≤
        Real.logb 2 ((Nat.clog 2 u + 2 : ℕ) : ℝ) + 1 :=
      nat_clog_le_logb_add_one (by omega)
    have hlog_w2 : Real.logb 2 ((Nat.clog 2 u + 2 : ℕ) : ℝ) ≤
        1 + Real.logb 2 (Real.logb 2 (u : ℝ)) := by
      calc
        Real.logb 2 ((Nat.clog 2 u + 2 : ℕ) : ℝ)
            ≤ Real.logb 2 (2 * Real.logb 2 (u : ℝ)) :=
              Real.logb_le_logb_of_le h2gt1 (by positivity) hw2_le
        _ = 1 + Real.logb 2 (Real.logb 2 (u : ℝ)) := by
              rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one h2gt1]
    have h4t_le : ((4 * Nat.clog 2 (Nat.clog 2 u + 2) : ℕ) : ℝ) ≤
        8 * Real.logb 2 (Real.logb 2 (u : ℝ)) := by
      push_cast; linarith
    have hlog4t : Real.logb 2 ((4 * Nat.clog 2 (Nat.clog 2 u + 2) : ℕ) : ℝ) ≤
        3 + Real.logb 2 (Real.logb 2 (Real.logb 2 (u : ℝ))) := by
      calc
        Real.logb 2 ((4 * Nat.clog 2 (Nat.clog 2 u + 2) : ℕ) : ℝ)
            ≤ Real.logb 2 (8 * Real.logb 2 (Real.logb 2 (u : ℝ))) :=
              Real.logb_le_logb_of_le h2gt1 h4t_pos h4t_le
        _ = Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) +
              Real.logb 2 (Real.logb 2 (Real.logb 2 (u : ℝ))) := by
              rw [← Real.logb_mul (by norm_num) (by linarith)]; norm_num
        _ = 3 + Real.logb 2 (Real.logb 2 (Real.logb 2 (u : ℝ))) := by
              rw [Real.logb_pow, Real.logb_self_eq_one h2gt1]; norm_num
    rw [hiter_eq] at hiter_ge1 ⊢
    linarith
  · have hwu_le : Nat.clog 2 u ≤ 4 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by omega)
    have hclog_le : Nat.clog 2 (Nat.clog 2 u + 2) ≤ 3 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by omega)
    have h4t_le : ((4 * Nat.clog 2 (Nat.clog 2 u + 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by
      have : 4 * Nat.clog 2 (Nat.clog 2 u + 2) ≤ 16 := by omega
      have hcast : ((4 * Nat.clog 2 (Nat.clog 2 u + 2) : ℕ) : ℝ) ≤ 16 := by exact_mod_cast this
      linarith
    have hlog_le4 : Real.logb 2 ((4 * Nat.clog 2 (Nat.clog 2 u + 2) : ℕ) : ℝ) ≤ 4 := by
      have h := Real.logb_le_logb_of_le h2gt1 h4t_pos h4t_le
      rwa [Real.logb_pow, Real.logb_self_eq_one h2gt1, mul_one] at h
    linarith

private lemma card_incSeq_le_pow (u n : ℕ) : Fintype.card (IncSeq u n) ≤ u ^ n := by
  have hinj : Fintype.card (IncSeq u n) ≤ Fintype.card (Fin n → Fin u) :=
    Fintype.card_le_of_injective (fun x : IncSeq u n => (x : Fin n → Fin u)) DFunLike.coe_injective
  simpa only [Fintype.card_fun, Fintype.card_fin] using hinj

private lemma bbpv_space_bound {u n w t k cardI cardTrie Nbloom Nmeta Nfall : ℕ}
    (hn2 : 2 ≤ n) (hnu : n < u) (hI_pos : 0 < cardI)
    (hw : w = Nat.clog 2 u) (ht : t = Nat.clog 2 (w + 2)) (hk : k = (n + t - 1) / t)
    (hcard_eq : cardI = cardTrie * Nbloom * Nmeta * Nfall)
    (htrie : cardTrie ≤ 2 ^ (2 * k) * (w + 1) ^ k)
    (hNbloom : Nbloom = 2 * (2 ^ (2 * t + 1)) ^ (2 * k) *
      (Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1))
    (hNmeta : Nmeta = (4 * t) ^ n * (Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1))
    (hNfall : Nfall = n ^ (n / (w + 2)) * (Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1)) :
    (Nat.clog 2 cardI : ℝ) ≤ 20 * (n : ℝ) * iterLog3 (u : ℝ) +
      8 * (t : ℝ) := by
  have hw2 : 2 ≤ w := by
    rw [hw]
    have hlt : 1 < Nat.clog 2 u :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr (by omega)
    omega
  have hu_le_2w : u ≤ 2 ^ w := by rw [hw]; exact Nat.le_pow_clog (by norm_num) u
  have ht2 : 2 ≤ t := by
    rw [ht]
    have hlt : 1 < Nat.clog 2 (w + 2) :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr (by omega)
    omega
  have hw2_le_2t : w + 2 ≤ 2 ^ t := by rw [ht]; exact Nat.le_pow_clog (by norm_num) (w + 2)
  have hk_pos : 1 ≤ k := by rw [hk]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hkt_le : k * t ≤ n + t - 1 := by
    rw [hk, mul_comm]; exact Nat.mul_div_le (n + t - 1) t
  have h2k_le : 2 * k ≤ n + 1 := by
    have hkm1 : (k - 1) * t ≤ n - 1 := by
      have : (k - 1) * t + t = k * t := by
        calc (k - 1) * t + t = (k - 1 + 1) * t := by ring
        _ = k * t := by rw [Nat.sub_add_cancel hk_pos]
      omega
    have hmul : (k - 1) * 2 ≤ (k - 1) * t := Nat.mul_le_mul_left (k - 1) ht2
    omega
  have hcard_trie : cardTrie ≤ 2 ^ (2 * n + t + 2) := by
    have hw1 : w + 1 ≤ 2 ^ t := by omega
    have hpow : (w + 1) ^ k ≤ 2 ^ (t * k) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hw1 k
    have hexp : 2 * k + t * k ≤ 2 * n + t + 2 := by
      have : t * k = k * t := mul_comm t k
      omega
    calc
      cardTrie ≤ 2 ^ (2 * k) * (w + 1) ^ k := htrie
      _ ≤ 2 ^ (2 * k) * 2 ^ (t * k) := Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (2 * k + t * k) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * n + t + 2) := Nat.pow_le_pow_right (by norm_num) hexp
  have hlogX_le : Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1 ≤ 2 ^ (n + t) := by
    have hcardX : Fintype.card (IncSeq u n) ≤ 2 ^ (n * w) := by
      calc
        Fintype.card (IncSeq u n) ≤ u ^ n := card_incSeq_le_pow u n
        _ ≤ (2 ^ w) ^ n := Nat.pow_le_pow_left hu_le_2w n
        _ = 2 ^ (n * w) := by rw [← pow_mul, mul_comm]
    have hclogX : Nat.clog 2 (Fintype.card (IncSeq u n) + 1) ≤ n * w + 1 := by
      refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
      rw [pow_succ']
      have hpos : 1 ≤ 2 ^ (n * w) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hnw : n * w + 2 ≤ n * (w + 2) := by
      have : n * (w + 2) = n * w + 2 * n := by ring
      omega
    have hn_le_2n : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
    calc
      Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1 ≤ n * w + 2 := by omega
      _ ≤ n * (w + 2) := hnw
      _ ≤ 2 ^ n * 2 ^ t := Nat.mul_le_mul hn_le_2n hw2_le_2t
      _ = 2 ^ (n + t) := (pow_add 2 n t).symm
  have hcard_bloom : Nbloom ≤ 2 ^ (6 * n + 5 * t + 3) := by
    have hexp : (2 * t + 1) * (2 * k) ≤ 5 * n + 4 * t + 2 := by
      have : (2 * t + 1) * (2 * k) = 4 * (k * t) + 2 * k := by ring
      omega
    have hVb : (2 ^ (2 * t + 1)) ^ (2 * k) ≤ 2 ^ (5 * n + 4 * t + 2) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) hexp
    rw [hNbloom]
    calc
      2 * (2 ^ (2 * t + 1)) ^ (2 * k) * (Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1)
          ≤ 2 * 2 ^ (5 * n + 4 * t + 2) * 2 ^ (n + t) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hVb) hlogX_le
      _ = 2 ^ (6 * n + 5 * t + 3) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
  have hcard_meta : Nmeta ≤ (4 * t) ^ n * 2 ^ (n + t) := by
    rw [hNmeta]; exact Nat.mul_le_mul_left _ hlogX_le
  have hcard_fall : Nfall ≤ 2 ^ (2 * n + t) := by
    have hpow : n ^ (n / (w + 2)) ≤ 2 ^ n := by
      have hn_le_2w2 : n ≤ 2 ^ (w + 2) := by
        have h1 : 2 ^ w ≤ 2 ^ (w + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      calc
        n ^ (n / (w + 2)) ≤ (2 ^ (w + 2)) ^ (n / (w + 2)) := Nat.pow_le_pow_left hn_le_2w2 _
        _ = 2 ^ ((w + 2) * (n / (w + 2))) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le n (w + 2))
    rw [hNfall]
    calc
      n ^ (n / (w + 2)) * (Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1)
          ≤ 2 ^ n * 2 ^ (n + t) := Nat.mul_le_mul hpow hlogX_le
      _ = 2 ^ (2 * n + t) := by rw [← pow_add]; congr 1; omega
  have hcard_I : cardI ≤ (4 * t) ^ n * 2 ^ (11 * n + 8 * t + 5) := by
    rw [hcard_eq]
    calc
      cardTrie * Nbloom * Nmeta * Nfall
          ≤ 2 ^ (2 * n + t + 2) * 2 ^ (6 * n + 5 * t + 3) *
              ((4 * t) ^ n * 2 ^ (n + t)) * 2 ^ (2 * n + t) := by
            refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hcard_trie hcard_bloom)
              hcard_meta) hcard_fall
      _ = (4 * t) ^ n * 2 ^ (11 * n + 8 * t + 5) := by
            have hpow_mul : 2 ^ (2 * n + t + 2) * 2 ^ (6 * n + 5 * t + 3) *
                2 ^ (n + t) * 2 ^ (2 * n + t) = 2 ^ (11 * n + 8 * t + 5) := by
              rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
            rw [← hpow_mul]; ring
  have hclog_I : (Nat.clog 2 cardI : ℝ) ≤ Real.logb 2 (cardI : ℝ) + 1 :=
    nat_clog_le_logb_add_one hI_pos
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have hlog_I : Real.logb 2 (cardI : ℝ) ≤
      (n : ℝ) * Real.logb 2 ((4 * t : ℕ) : ℝ) + (11 * n + 8 * t + 5 : ℝ) := by
    have hcast : (cardI : ℝ) ≤
        (((4 * t : ℕ) : ℝ) ^ n) * ((2 : ℝ) ^ (11 * n + 8 * t + 5)) := by
      exact_mod_cast hcard_I
    have h4t_pos : (0 : ℝ) < ((4 * t : ℕ) : ℝ) := by positivity
    calc
      Real.logb 2 (cardI : ℝ)
          ≤ Real.logb 2 ((((4 * t : ℕ) : ℝ) ^ n) * ((2 : ℝ) ^ (11 * n + 8 * t + 5))) :=
            Real.logb_le_logb_of_le h2gt1 (by positivity) hcast
      _ = Real.logb 2 (((4 * t : ℕ) : ℝ) ^ n) + Real.logb 2 ((2 : ℝ) ^ (11 * n + 8 * t + 5)) :=
            Real.logb_mul (by positivity) (by positivity)
      _ = (n : ℝ) * Real.logb 2 ((4 * t : ℕ) : ℝ) + ((11 * n + 8 * t + 5 : ℕ) : ℝ) := by
            rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h2gt1, mul_one]
      _ = (n : ℝ) * Real.logb 2 ((4 * t : ℕ) : ℝ) + (11 * n + 8 * t + 5 : ℝ) := by
            push_cast; ring
  have hlog_Vmeta : Real.logb 2 ((4 * t : ℕ) : ℝ) ≤ 5 * iterLog3 (u : ℝ) := by
    rw [ht, hw]
    exact logb_four_mul_clog_clog_le (by omega)
  have hiter_ge1 : (1 : ℝ) ≤ iterLog3 (u : ℝ) := one_le_iterLog3 (u : ℝ)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hmul_V : (n : ℝ) * Real.logb 2 ((4 * t : ℕ) : ℝ) ≤ (n : ℝ) * (5 * iterLog3 (u : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_Vmeta (Nat.cast_nonneg n)
  nlinarith

/-- **BBPV Deterministic MMPHF Upper Bound** (Belazzougui–Boldi–Pagh–Vigna, cited in Section 2,
line 106, proved unconditionally under standard Lean axioms): for every `1 ≤ n < u`, there exists a
deterministic MMPHF on `[0..u)` of size `n` using at most
`20 * n * iterLog3 u + 8 * Nat.clog 2 (Nat.clog 2 u + 2)` bits. -/
theorem exists_bbpv_mmphf {u n : ℕ} (hn : 1 ≤ n) (hnu : n < u) :
    ∃ S : ℕ,
      (S : ℝ) ≤ 20 * (n : ℝ) * iterLog3 (u : ℝ) +
          8 * (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ) ∧
      Nonempty (DeterministicMMPHF u n S) := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨0, ?_, ⟨{
      rank := fun _ _ => ⟨0, by omega⟩
      correct := fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.ext (by omega)⟩
    }⟩⟩
    have h1 : (1 : ℝ) ≤ iterLog3 (u : ℝ) := one_le_iterLog3 (u : ℝ)
    have h2 : (0 : ℝ) ≤ (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_zero, Nat.cast_one, mul_one]
    linarith
  have hn2 : 2 ≤ n := by omega
  have hu3 : 3 ≤ u := by omega
  let w : ℕ := Nat.clog 2 u
  have hw2 : 2 ≤ w := by
    dsimp only [w]
    have hlt : 1 < Nat.clog 2 u :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr (by omega)
    omega
  have hu_le_2w : u ≤ 2 ^ w := Nat.le_pow_clog (by norm_num) u
  let t : ℕ := Nat.clog 2 (w + 2)
  have ht2 : 2 ≤ t := by
    dsimp only [t]
    have hlt : 1 < Nat.clog 2 (w + 2) :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr (by omega)
    omega
  have hw2_le_2t : w + 2 ≤ 2 ^ t := Nat.le_pow_clog (by norm_num) (w + 2)
  let k : ℕ := (n + t - 1) / t
  have hk_pos : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hkt_ge : n ≤ k * t := by
    dsimp only [k]
    have hdm := Nat.div_add_mod (n + t - 1) t
    rw [mul_comm] at hdm
    have hml := Nat.mod_lt (n + t - 1) (by omega : 0 < t)
    omega
  have hkt_le : k * t ≤ n + t - 1 := by
    dsimp only [k]
    rw [mul_comm]
    exact Nat.mul_div_le (n + t - 1) t
  have hk_le_n : k ≤ n := by
    have hmul : n + t ≤ t * n := by nlinarith
    exact Nat.div_le_of_le_mul (by omega)
  -- Non-dependent bucket representatives `rep x j = (x (j * t)).val` for `j < k`.
  let rep (x : IncSeq u n) (j : ℕ) : ℕ :=
    if h : j * t < n then (x ⟨j * t, h⟩).val else 0
  have hjt_lt : ∀ j < k, j * t < n := fun j hj => by
    have h1 : (j + 1) * t ≤ k * t := Nat.mul_le_mul_right t hj
    have h2 : j * t + t = (j + 1) * t := by ring
    omega
  have hrep_eq : ∀ (x : IncSeq u n) (j : ℕ) (hj : j < k),
      rep x j = (x ⟨j * t, hjt_lt j hj⟩).val := fun x j hj => dite_eq_left (hjt_lt j hj)
  have hrep_mono : ∀ (x : IncSeq u n) (i j : ℕ), i < j → j < k → rep x i < rep x j :=
    fun x i j hij hjk => by
      rw [hrep_eq x i (lt_trans hij hjk), hrep_eq x j hjk]
      exact Fin.lt_def.mp
        (x.strictMono (Fin.mk_lt_mk.mpr (Nat.mul_lt_mul_of_pos_right hij (by omega))))
  have hrep_lt : ∀ (x : IncSeq u n) (j : ℕ), j < k → rep x j < 2 ^ w := fun x j hj => by
    rw [hrep_eq x j hj]
    exact lt_of_lt_of_le (x _).isLt hu_le_2w
  -- Canonical trie for `x`.
  let CanonTrie := {tr : BlindTrie // tr.IsCanonical w k}
  have _ : Fintype CanonTrie :=
    Fintype.ofInjective (canonicalTrieEncode (w := w) (k := k)) (canonicalTrieEncode_injective w k)
  let trieOf (x : IncSeq u n) : CanonTrie :=
    ⟨buildTrie w k (rep x), buildTrie_isCanonical w k hk_pos (rep x) (hrep_mono x) (hrep_lt x)⟩
  let pathOf (x : IncSeq u n) (i : Fin n) : List PathNode :=
    blindPath w (x i).val 0 (trieOf x).1
  let leafOf (x : IncSeq u n) (i : Fin n) : ℕ :=
    blindLeaf w (x i).val (trieOf x).1
  have hspec := fun (x : IncSeq u n) (i : Fin n) =>
    blindPath_buildTrie_spec w (x i).val (lt_of_lt_of_le (x i).isLt hu_le_2w) k hk_pos
      (rep x) (hrep_mono x) (hrep_lt x)
  have hexit_ex : ∀ (x : IncSeq u n) (i : Fin n),
      ∃ p ∈ pathOf x i,
        p.prefLen ≤ lcp w (x i).val (rep x (leafOf x i)) ∧
        lcp w (x i).val (rep x (leafOf x i)) < p.endDepth := by
    intro x i
    obtain ⟨p, hp, h1, h2, _⟩ := (hspec x i).2.2.1 _ (lcp_le _ _ _)
    exact ⟨p, hp, h1, h2⟩
  let exitNode (x : IncSeq u n) (i : Fin n) : PathNode := (hexit_ex x i).choose
  -- Encode prefix pairs into `Fin ((w + 1) * 2 ^ w)`.
  let ePref : Fin (w + 1) × Fin (2 ^ w) ≃ Fin ((w + 1) * 2 ^ w) := finProdFinEquiv
  let Hset (x : IncSeq u n) : Finset (Fin ((w + 1) * 2 ^ w)) :=
    (triePrefixesAux w k (rep x) 0 (trieOf x).1).image ePref
  let Qset (x : IncSeq u n) (i : Fin n) : Finset (Fin ((w + 1) * 2 ^ w)) :=
    (idealBinSearchNegQueries w (x i).val (pathOf x i)
      (exitNode x i).endDepth t 0 (w + 1)).image ePref
  have hH_card : ∀ x : IncSeq u n, (Hset x).card ≤ 2 * k := fun x => by
    calc
      (Hset x).card ≤ (triePrefixesAux w k (rep x) 0 (trieOf x).1).card := Finset.card_image_le
      _ ≤ 2 * (trieOf x).1.numLeaves - 1 := card_triePrefixesAux_le w k (rep x) 0 (trieOf x).1
      _ ≤ 2 * k := by rw [(trieOf x).2.numLeaves_eq]; omega
  have hdisj_HQ : ∀ (x : IncSeq u n) (i : Fin n), Disjoint (Hset x) (Qset x i) := by
    intro x i
    rw [Finset.disjoint_left]
    intro z hzH hzQ
    obtain ⟨q1, hq1H, rfl⟩ := Finset.mem_image.mp hzH
    obtain ⟨q2, hq2Q, hqeq⟩ := Finset.mem_image.mp hzQ
    have hq12 : q2 = q1 := ePref.injective hqeq
    subst hq12
    obtain ⟨j₀, hj₀k, hj₀⟩ := mem_triePrefixesAux_exists_key w k (rep x) (trieOf x).1 0 q2 hq1H
    obtain ⟨mid, p, hmid_ge, hfp, hq1_eq, hq2_eq⟩ :=
      mem_idealBinSearchNegQueries_spec w (x i).val (pathOf x i) (exitNode x i).endDepth
        t 0 (w + 1) q2 hq2Q
    obtain ⟨hp_mem, hp_lo, hp_hi⟩ := findPathNode_some hfp
    rcases hspec x i with ⟨_, hmax, _, hpAll, _, hdisjP⟩
    have hex_spec := (hexit_ex x i).choose_spec
    have hp_ge_end : (exitNode x i).endDepth ≤ p.prefLen := by
      by_cases heq : p = exitNode x i
      · subst heq; omega
      · rcases hdisjP p hp_mem (exitNode x i) hex_spec.1 heq with h1 | h2
        · have hlt_end := (hpAll p hp_mem).2.1
          have hex_lt := (hpAll (exitNode x i) hex_spec.1).2.1
          omega
        · exact h2
    have hL_lt_pref : lcp w (x i).val (rep x (leafOf x i)) < p.prefLen :=
      lt_of_lt_of_le hex_spec.2.2 hp_ge_end
    have hpre_eq : prefixOf w (x i).val p.prefLen = prefixOf w (rep x j₀) p.prefLen := by
      rw [← hq2_eq, hj₀, hq1_eq]
    have hp_w : p.prefLen ≤ w := (hpAll p hp_mem).1
    have ha : (x i).val < 2 ^ w := lt_of_lt_of_le (x i).isLt hu_le_2w
    have hbits_eq := (prefixOf_eq_iff hp_w ha (hrep_lt x j₀ hj₀k)).mp hpre_eq
    have hle_lcp : p.prefLen ≤ lcp w (x i).val (rep x j₀) := le_lcp_of_forall hp_w hbits_eq
    have hmax_j : lcp w (x i).val (rep x j₀) ≤ lcp w (x i).val (rep x (leafOf x i)) :=
      hmax j₀ hj₀k
    omega
  let Vbloom : ℕ := 2 ^ (2 * t + 1)
  have hVbloom : 0 < Vbloom := Nat.pow_pos (by norm_num)
  let Bfail : ℕ := n / (w + 2)
  have hQ_budget : ∀ x : IncSeq u n, 2 * (∑ i : Fin n, (Qset x i).card) ≤ (Bfail + 1) * Vbloom := by
    intro x
    have hsum_le : ∑ i : Fin n, (Qset x i).card ≤ n * t := by
      calc
        ∑ i : Fin n, (Qset x i).card
            ≤ ∑ _i : Fin n, t := Finset.sum_le_sum fun i _ =>
                le_trans Finset.card_image_le (card_idealBinSearchNegQueries_le _ _ _ _ _ _ _)
        _ = n * t := by simp
    have ht_le_2t : t ≤ 2 ^ t := le_of_lt Nat.lt_two_pow_self
    have hn_le : n ≤ (Bfail + 1) * (w + 2) := by
      dsimp only [Bfail]
      have hdm := Nat.div_add_mod n (w + 2)
      rw [mul_comm] at hdm
      have hml := Nat.mod_lt n (by omega : 0 < w + 2)
      nlinarith
    have hV_ge : 2 * (w + 2) * t ≤ Vbloom := by
      dsimp only [Vbloom]
      rw [pow_succ', show 2 * t = t + t by omega, pow_add]
      have h1 : (w + 2) * t ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul hw2_le_2t ht_le_2t
      nlinarith
    calc
      2 * (∑ i : Fin n, (Qset x i).card) ≤ 2 * (n * t) := Nat.mul_le_mul_left 2 hsum_le
      _ ≤ 2 * (((Bfail + 1) * (w + 2)) * t) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right t hn_le)
      _ = (Bfail + 1) * (2 * (w + 2) * t) := by ring
      _ ≤ (Bfail + 1) * Vbloom := Nat.mul_le_mul_left _ hV_ge
  obtain ⟨Fbloom, hFbloom⟩ :=
    exists_bloomFilter_family_indexed hVbloom Hset Qset hdisj_HQ hH_card hQ_budget
  let Nbloom := 2 * Vbloom ^ (2 * k) * (Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1)
  let bloomIdx (x : IncSeq u n) : Fin Nbloom := (hFbloom x).choose
  let failedIdx (x : IncSeq u n) : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n => ∃ y ∈ Qset x i, Fbloom (bloomIdx x) y = ⟨0, hVbloom⟩
  let failedKeys (x : IncSeq u n) : Finset (Fin u) := (failedIdx x).image x
  have hfailed_card : ∀ x : IncSeq u n, (failedKeys x).card ≤ Bfail := fun x =>
    le_trans Finset.card_image_le (hFbloom x).choose_spec.2
  -- Metadata static function: stores `(isFailed, dir, localRank) ∈ Fin (4 * t)` on all `n` keys.
  let Vmeta : ℕ := 4 * t
  have hVmeta : 0 < Vmeta := by omega
  let allKeys (x : IncSeq u n) : Finset (Fin u) := Finset.univ.image x
  have hallKeys_card : ∀ x : IncSeq u n, (allKeys x).card ≤ n := fun x => by
    rw [Finset.card_image_of_injective _ x.injective]; simp
  let metaVal (x : IncSeq u n) (a : Fin u) : Fin Vmeta :=
    if h : ∃ i : Fin n, x i = a then
      let i := h.choose
      let isFail : Bool := decide (i ∈ failedIdx x)
      let dir : Bool := decide (rep x (leafOf x i) ≤ (x i).val)
      let loc : ℕ := i.val % t
      ⟨(if isFail then 2 * t else 0) + (if dir then t else 0) + loc, by
        have hloc : loc < t := Nat.mod_lt _ (by omega)
        dsimp only [Vmeta]
        split_ifs <;> omega⟩
    else ⟨0, hVmeta⟩
  obtain ⟨Fmeta, hFmeta⟩ := exists_staticFunction_family hVmeta allKeys hallKeys_card metaVal
  let Nmeta := Vmeta ^ n * (Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1)
  -- Fallback static function: stores exact rank `i : Fin n` on `failedKeys x` (size `≤ Bfail`).
  have hVfall : 0 < n := by omega
  let fallVal (x : IncSeq u n) (a : Fin u) : Fin n :=
    if h : ∃ i : Fin n, x i = a then h.choose else ⟨0, hVfall⟩
  obtain ⟨Ffall, hFfall⟩ := exists_staticFunction_family hVfall failedKeys hfailed_card fallVal
  let Nfall := n ^ Bfail * (Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1)
  -- Combine all four components into a single finite index type `I`.
  let I := CanonTrie × Fin Nbloom × Fin Nmeta × Fin Nfall
  let decodeFn : I → Coloring u n := fun ⟨tr, ib, im, ifall⟩ a =>
    let mv := (Fmeta im a).val
    if decide (2 * t ≤ mv) then
      Ffall ifall a
    else
      let rem := mv % (2 * t)
      let dir := decide (t ≤ rem)
      let loc := rem % t
      let path := blindPath w a.val 0 tr.1
      let oracle : Fin (w + 1) × Fin (2 ^ w) → Bool := fun q =>
        decide (Fbloom ib (ePref q) = ⟨0, hVbloom⟩)
      let target := intervalBinSearchAux w a.val path oracle t 0 (w + 1)
      let b : ℕ :=
        match findPathNodeByEnd path target with
        | some p => if dir then p.rightIdx else p.leftIdx - 1
        | none => 0
      if hr : b * t + loc < n then ⟨b * t + loc, hr⟩ else ⟨0, hVfall⟩
  have hgood : ∀ x : IncSeq u n, ∃ idx : I, Encodes (decodeFn idx) x := by
    intro x
    let im := (hFmeta x).choose
    have him := (hFmeta x).choose_spec
    let ifall := (hFfall x).choose
    have hifall := (hFfall x).choose_spec
    refine ⟨(trieOf x, bloomIdx x, im, ifall), ?_⟩
    rw [encodes_iff]
    intro i
    dsimp only [decodeFn]
    have hxi_all : x i ∈ allKeys x := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hm_eq : Fmeta im (x i) = metaVal x (x i) := him (x i) hxi_all
    have hex_i : ∃ j : Fin n, x j = x i := ⟨i, rfl⟩
    have hch_i : hex_i.choose = i := x.injective hex_i.choose_spec
    have hm_val : (Fmeta im (x i)).val =
        (if decide (i ∈ failedIdx x) then 2 * t else 0) +
        (if decide (rep x (leafOf x i) ≤ (x i).val) then t else 0) + (i.val % t) := by
      rw [hm_eq]
      simp only [metaVal, hex_i, ↓reduceDIte, hch_i]
    have hloc_lt : i.val % t < t := Nat.mod_lt _ (by omega)
    by_cases hfail : i ∈ failedIdx x
    · have hisFail : decide (2 * t ≤ (Fmeta im (x i)).val) = true := by
        rw [hm_val]; simp only [hfail, decide_true, ↓reduceIte]; exact decide_eq_true (by omega)
      simp only [hisFail, ↓reduceIte]
      have hxi_fail : x i ∈ failedKeys x := Finset.mem_image.mpr ⟨i, hfail, rfl⟩
      rw [hifall (x i) hxi_fail]
      simp only [fallVal, hex_i, ↓reduceDIte, hch_i]
    · have hisFail : decide (2 * t ≤ (Fmeta im (x i)).val) = false := by
        rw [hm_val]; simp only [hfail, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact decide_eq_false (by split_ifs <;> omega)
      simp only [hisFail, Bool.false_eq_true, ↓reduceIte]
      let dirB := decide (rep x (leafOf x i) ≤ (x i).val)
      have hmv_lt : (Fmeta im (x i)).val < 2 * t := by
        rw [hm_val]; simp only [hfail, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        split_ifs <;> omega
      have hrem : (Fmeta im (x i)).val % (2 * t) = (if dirB then t else 0) + (i.val % t) := by
        rw [Nat.mod_eq_of_lt hmv_lt, hm_val]
        simp only [hfail, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, dirB]
      have hdir_rec : decide (t ≤ (Fmeta im (x i)).val % (2 * t)) = dirB := by
        rw [hrem]
        cases dirB with
        | true => simp only [↓reduceIte]; exact decide_eq_true (by omega)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          exact decide_eq_false (by omega)
      have hloc_rec : ((Fmeta im (x i)).val % (2 * t)) % t = i.val % t := by
        rw [hrem]
        cases dirB with
        | true =>
          simp only [↓reduceIte]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hloc_lt]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.mod_eq_of_lt hloc_lt]
      let oracle : Fin (w + 1) × Fin (2 ^ w) → Bool := fun q =>
        decide (Fbloom (bloomIdx x) (ePref q) = ⟨0, hVbloom⟩)
      have ha_lt : (x i).val < 2 ^ w := lt_of_lt_of_le (x i).isLt hu_le_2w
      rcases hspec x i with ⟨_, _, hcov, hpAll, huniq, hdisjP⟩
      have hex_spec := (hexit_ex x i).choose_spec
      have hfind_eq : ∀ mid ≤ w, ∀ p ∈ pathOf x i, p.prefLen ≤ mid → mid < p.endDepth →
          findPathNode (pathOf x i) mid = some p := fun mid _ p hp h1 h2 =>
        findPathNode_eq_some_of_unique hp h1 h2 fun q hq hq1 hq2 => by
          by_contra hne
          rcases hdisjP q hq p hp hne with hle | hle <;> omega
      have hcov_find : ∀ mid ≤ w, ∃ p, findPathNode (pathOf x i) mid = some p ∧ p.prefLen ≤ w := by
        intro mid hmw
        obtain ⟨p, hp, h1, h2, hpw⟩ := hcov mid hmw
        exact ⟨p, hfind_eq mid hmw p hp h1 h2, hpw⟩
      have hpos_oracle : ∀ mid ≤ w, mid < (exitNode x i).endDepth →
          ∀ p, findPathNode (pathOf x i) mid = some p → (h1 : p.prefLen ≤ w) →
            oracle (⟨p.prefLen, by omega⟩,
              ⟨prefixOf w (x i).val p.prefLen, lt_of_lt_of_le (prefixOf_lt h1 ha_lt)
                (Nat.pow_le_pow_right (by norm_num) h1)⟩) = true := by
        intro mid _ hmt p hfp h1
        obtain ⟨hp_mem, hp_lo, hp_hi⟩ := findPathNode_some hfp
        have hple_ex : p.prefLen ≤ (exitNode x i).prefLen := by
          by_cases heq : p = exitNode x i
          · rw [heq]
          · rcases hdisjP p hp_mem (exitNode x i) hex_spec.1 heq with hle | hle
            · have := (hpAll p hp_mem).2.1; omega
            · omega
        have hple_L : p.prefLen ≤ lcp w (x i).val (rep x (leafOf x i)) :=
          le_trans hple_ex hex_spec.2.1
        rcases hpAll p hp_mem with ⟨_, _, _, hpl, hpr, hrk, hbit_eq, hmemH, _, _⟩
        have hpre_eq : prefixOf w (x i).val p.prefLen = prefixOf w (rep x p.leftIdx) p.prefLen :=
          (prefixOf_eq_iff h1 ha_lt (hrep_lt x p.leftIdx (by omega))).mpr fun j hj =>
            (bitAt_eq_of_lt_lcp (lt_of_lt_of_le hj hple_L)).trans (hbit_eq j hj).symm
        have hpv_rep : prefixOf w (rep x p.leftIdx) p.prefLen < 2 ^ w :=
          lt_of_lt_of_le (prefixOf_lt h1 (hrep_lt x p.leftIdx (by omega)))
            (Nat.pow_le_pow_right (by norm_num) h1)
        have hq_in_H : ePref (⟨p.prefLen, by omega⟩,
            ⟨prefixOf w (x i).val p.prefLen, lt_of_lt_of_le (prefixOf_lt h1 ha_lt)
              (Nat.pow_le_pow_right (by norm_num) h1)⟩) ∈ Hset x := by
          refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
          convert hmemH h1 hpv_rep using 1
          exact Prod.ext rfl (Fin.ext hpre_eq)
        dsimp only [oracle]
        exact decide_eq_true ((hFbloom x).choose_spec.1 _ hq_in_H)
      have hneg_oracle : ∀ q ∈ idealBinSearchNegQueries w (x i).val (pathOf x i)
          (exitNode x i).endDepth t 0 (w + 1), oracle q = false := by
        intro q hq
        have heq_in_Q : ePref q ∈ Qset x i := Finset.mem_image.mpr ⟨q, hq, rfl⟩
        have hnot0 : Fbloom (bloomIdx x) (ePref q) ≠ ⟨0, hVbloom⟩ := fun h0 =>
          hfail (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ePref q, heq_in_Q, h0⟩)
        dsimp only [oracle]
        exact decide_eq_false hnot0
      have htarget : intervalBinSearchAux w (x i).val (pathOf x i)
          (fun q => decide (Fbloom (bloomIdx x) (ePref q) = ⟨0, hVbloom⟩)) t 0 (w + 1) =
          (exitNode x i).endDepth :=
        intervalBinSearchAux_eq w (x i).val ha_lt (pathOf x i) (exitNode x i).endDepth oracle
          hcov_find hpos_oracle t 0 (w + 1) (Nat.zero_le _) (hpAll _ hex_spec.1).2.2.1 le_rfl
          (by omega) hneg_oracle
      have hfind_end : findPathNodeByEnd (pathOf x i) (exitNode x i).endDepth =
          some (exitNode x i) :=
        findPathNodeByEnd_eq_some_of_unique hex_spec.1 fun q hq hqeq =>
          huniq q hq (exitNode x i) hex_spec.1 hqeq
      let b : ℕ := if dirB then (exitNode x i).rightIdx else (exitNode x i).leftIdx - 1
      have hb_eq : b = i.val / t := by
        have hbi_lt : i.val / t < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (lt_of_lt_of_le i.isLt hkt_ge)
        have hrep_le_a : rep x (i.val / t) ≤ (x i).val := by
          rw [hrep_eq x _ hbi_lt]
          have hdm := Nat.div_add_mod i.val t
          rw [mul_comm] at hdm
          exact Fin.le_def.mp (x.monotone (Fin.mk_le_mk.mpr (by omega)))
        have ha_lt_rep_succ : ∀ h : i.val / t + 1 < k, (x i).val < rep x (i.val / t + 1) := by
          intro h
          rw [hrep_eq x _ h]
          have hdm := Nat.div_add_mod i.val t
          rw [mul_comm] at hdm
          have hml := Nat.mod_lt i.val (by omega : 0 < t)
          exact Fin.lt_def.mp (x.strictMono (Fin.mk_lt_mk.mpr (by nlinarith)))
        rcases hpAll (exitNode x i) hex_spec.1 with ⟨_, _, _, hpl, hpr, hrk, _, _, hbd, hcmp⟩
        have hbd' := hbd hex_spec.2.1
        have hcmp' := hcmp hex_spec.2.1 hex_spec.2.2
        have hmono_le : ∀ a' b', a' ≤ b' → b' < k → rep x a' ≤ rep x b' := fun a' b' hab hbk => by
          rcases lt_or_eq_of_le hab with hlt' | rfl
          · exact le_of_lt (hrep_mono x a' b' hlt' hbk)
          · exact le_rfl
        cases hdir_val : dirB with
        | true =>
          have hle_a : rep x (leafOf x i) ≤ (x i).val := of_decide_eq_true hdir_val
          have hr_le : rep x (exitNode x i).rightIdx ≤ (x i).val := hcmp'.2 hle_a
          dsimp only [b]; rw [hdir_val]; simp only [↓reduceIte]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsucc_lt : (exitNode x i).rightIdx + 1 < k := by omega
            have ha_lt' := hbd'.2 hsucc_lt
            have hle_rep := hmono_le ((exitNode x i).rightIdx + 1) (i.val / t) (by omega) hbi_lt
            omega
          · have hsucc_lt : i.val / t + 1 < k := by omega
            have ha_lt' := ha_lt_rep_succ hsucc_lt
            have hle_rep := hmono_le (i.val / t + 1) (exitNode x i).rightIdx (by omega) hrk
            omega
        | false =>
          have hlt_a : (x i).val < rep x (leafOf x i) :=
            Nat.lt_of_not_ge (of_decide_eq_false hdir_val)
          have ha_lt_left : (x i).val < rep x (exitNode x i).leftIdx := hcmp'.1 hlt_a
          have hleft_pos : 0 < (exitNode x i).leftIdx := by
            by_contra h0
            have h0' : (exitNode x i).leftIdx = 0 := by omega
            have hrep0_le : rep x 0 ≤ (x i).val := by
              rw [hrep_eq x 0 hk_pos]
              exact Fin.le_def.mp (x.monotone (Fin.mk_le_mk.mpr (by omega)))
            rw [h0'] at ha_lt_left
            omega
          have hpred_lt_a : rep x ((exitNode x i).leftIdx - 1) < (x i).val := hbd'.1 hleft_pos
          dsimp only [b]; rw [hdir_val]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle_rep := hmono_le (exitNode x i).leftIdx (i.val / t) (by omega) hbi_lt
            omega
          · have hsucc_lt : i.val / t + 1 < k := by omega
            have ha_lt' := ha_lt_rep_succ hsucc_lt
            have hle_rep := hmono_le (i.val / t + 1) ((exitNode x i).leftIdx - 1) (by omega)
              (by omega)
            omega
      have hr_eq : b * t + i.val % t = i.val := by
        rw [hb_eq, mul_comm]
        exact Nat.div_add_mod i.val t
      simp only [hdir_rec, hloc_rec,
        show blindPath w (x i).val 0 (trieOf x).1 = pathOf x i from rfl,
        htarget, hfind_end]
      change (if hr : b * t + i.val % t < n then ⟨b * t + i.val % t, hr⟩ else ⟨0, hVfall⟩) = i
      rw [dite_eq_left (by rw [hr_eq]; exact i.isLt)]
      exact Fin.ext hr_eq
  have hIne : Nonempty I := by
    obtain ⟨idx, _⟩ := hgood (canonicalIncSeq (le_of_lt hnu))
    exact ⟨idx⟩
  let M := DeterministicMMPHF.ofIndexedFamily decodeFn
    (Nat.le_pow_clog (by norm_num : 1 < 2) (Fintype.card I)) hgood
  refine ⟨Nat.clog 2 (Fintype.card I), ?_, ⟨M⟩⟩
  have hinj_trie : Fintype.card CanonTrie ≤ 2 ^ (2 * k) * (w + 1) ^ k := by
    have hinj := Fintype.card_le_of_injective (canonicalTrieEncode (w := w) (k := k))
      (canonicalTrieEncode_injective w k)
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hinj
  have hcard_eq : Fintype.card I = Fintype.card CanonTrie * Nbloom * Nmeta * Nfall := by
    simp only [I, Fintype.card_prod, Fintype.card_fin]; ring
  exact bbpv_space_bound hn2 hnu Fintype.card_pos rfl rfl rfl hcard_eq hinj_trie rfl rfl rfl

end Papers.arxiv_2403_07760
