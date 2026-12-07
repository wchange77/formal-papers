module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Elina Robeva,
   "Multivariate Super-Resolution without Separation", arXiv:2210.09979,
   https://arxiv.org/abs/2210.09979. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09979.NoisyErrorBounds
public import PaperLib.Analysis.Approximation.TchebychevSystem.TStarSystem

import Papers.arxiv_2210_09979.Noiseless
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Away-From-Support Dual Certificates and Partition Bounds (`arXiv:2210.09979`)

Formalizes the combinatorial partition inequalities (`lem:6`, `lem:7`), repaired admissible
sequences and `lem:5` with literal odd-order/non-`T^*` counterexamples, and the repaired
away-from-support dual certificate construction (`prop:1`) from `T`-systems alone (bypassing the
vacuous `T^*` assumption on discontinuous step functions `F_{T'}`), together with the `d = 1`
case, literal `d = 1` and non-disjoint-box (`2ε ≥ sep`) counterexamples, and a shifted-Gaussian
non-vacuity witness.

## Main declarations

* `Papers.arxiv_2210_09979.lem_6`, `Papers.arxiv_2210_09979.lem_7_nat`,
  `Papers.arxiv_2210_09979.lem_7`: partition product lower bounds from Appendix E.
* `Papers.arxiv_2210_09979.lem_5_repaired`,
  `Papers.arxiv_2210_09979.def_admissible_sequence_literal_vacuity`,
  `Papers.arxiv_2210_09979.lem_5_literal_counterexample`,
  `Papers.arxiv_2210_09979.lem_5_non_tstar_counterexample`: repaired `T^*` interpolation,
  literal `K = 1` admissible-sequence vacuity, odd-`M` counterexample to literal `lem:5`, and
  sharpness of the `T^*` hypothesis.
* `Papers.arxiv_2210_09979.stepAway`, `Papers.arxiv_2210_09979.prop_1_tstar_vacuous`,
  `Papers.arxiv_2210_09979.prop_1_univariate`, `Papers.arxiv_2210_09979.prop_1_repaired`,
  `Papers.arxiv_2210_09979.prop_1_d1`,
  `Papers.arxiv_2210_09979.prop_1_literal_d1_counterexample`,
  `Papers.arxiv_2210_09979.prop_1_literal_sep_counterexample`,
  `Papers.arxiv_2210_09979.prop_1_nonvacuous_witness`: step function `F_{T'}` and
  away-from-support dual certificate `Q`.

## Source correspondence

* `main.tex` (`def:admissible_sequence`, `def:T*_system`, `eq_n::1`,
  `prop:1`, `lem:5`, `lem:6`, `lem:7`, Appendix E).

## Formalization Notes

* `def:admissible_sequence` (`main.tex:368`) and `lem:5` (`main.tex:627`): vacuous for `K = 1`
  under literal `≤ K` total limit points (including the singleton `t₀ ∈ T'`); literal `lem:5`
  omits `Even M`, positive orientation, separation of `T'`, continuity at `T'`, and upper
  boundedness on `[0, 1]`.
* `prop:1` (`main.tex:501-505`): the `T^*` condition for discontinuous `F_{T'}` fails on standard
  `T`-systems (e.g. monomials at `K = 1, M = 4`); `(d - 1) d^{K-2}` vanishes at `d = 1` and fails
  without `2ε < sep`. Proved directly from `lem:uni` (`T`-system alone) for `2K + 1 ≤ M`.
-/

public section

namespace Papers.arxiv_2210_09979

open Filter MeasureTheory Set Topology
open scoped BigOperators Matrix

/-! ### 1. Combinatorial Partition Inequalities (`lem:6`, `lem:7`) -/

section PartitionArithmetic

/-- Appendix E partition inequality (`lem:6`): for any partition `a_1 + ... + a_p = l` with
`1 ≤ l < d`, `p ≥ 1`, and `a_i ≥ 1`, we have `(d - l) * d^(p - 1) ≤ ∏ i, (d - a_i)`. -/
theorem lem_6 {d p l : ℕ} (hl_pos : 1 ≤ l) (hl_lt : l < d) (hp : 1 ≤ p)
    (a : Fin p → ℕ) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = l) :
    (d - l) * d ^ (p - 1) ≤ ∏ i : Fin p, (d - a i) := by
  induction l, hl_pos using Nat.le_induction generalizing p with
  | base =>
    have hp1 : p = 1 := by
      have hcard : p ≤ ∑ i : Fin p, a i := by
        calc p = ∑ _ : Fin p, 1 := by simp
          _ ≤ ∑ i : Fin p, a i := Finset.sum_le_sum fun i _ ↦ ha i
      omega
    subst hp1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      Finset.sum_singleton] at hsum ⊢
    rw [hsum]; simp
  | succ l hl_ge ih =>
    have ha_le : ∀ i : Fin p, a i ≤ l + 1 := fun i ↦
      hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    by_cases hex1 : ∃ i₀ : Fin p, a i₀ = 1
    · obtain ⟨i₀, hi₀⟩ := hex1
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      have hp'_pos : 1 ≤ p' := by
        by_contra h0; have hp0 : p' = 0 := by omega
        subst hp0
        rw [Fin.sum_univ_one] at hsum
        have hi0 : i₀ = 0 := Fin.ext (by have := i₀.isLt; omega)
        rw [hi0] at hi₀; omega
      let a' : Fin p' → ℕ := fun j ↦ a (i₀.succAbove j)
      have ha' : ∀ j, 1 ≤ a' j := fun j ↦ ha (i₀.succAbove j)
      have hsum' : ∑ j : Fin p', a' j = l := by
        have hs := Fin.sum_univ_succAbove a i₀
        change ∑ i : Fin (p' + 1), a i = a i₀ + ∑ j : Fin p', a' j at hs
        rw [hi₀, hsum] at hs; omega
      have hih := ih (by omega) hp'_pos a' ha' hsum'
      have hprod : ∏ i : Fin (p' + 1), (d - a i) = (d - 1) * ∏ j : Fin p', (d - a' j) := by
        rw [Fin.prod_univ_succAbove (fun i ↦ d - a i) i₀, hi₀]
      have hmul : (d - l) * (d - 1) * d ^ (p' - 1) ≤ ∏ i : Fin (p' + 1), (d - a i) := by
        rw [hprod]
        calc (d - l) * (d - 1) * d ^ (p' - 1)
            = (d - 1) * ((d - l) * d ^ (p' - 1)) := by ring
          _ ≤ (d - 1) * ∏ j : Fin p', (d - a' j) := Nat.mul_le_mul_left _ hih
      have hstep : (d - (l + 1)) * d ≤ (d - l) * (d - 1) := by
        zify [show l + 1 ≤ d by omega, show l ≤ d by omega, show 1 ≤ d by omega]
        nlinarith
      calc (d - (l + 1)) * d ^ (p' + 1 - 1)
          = (d - (l + 1)) * (d * d ^ (p' - 1)) := by
            rw [Nat.add_sub_cancel, ← pow_succ', Nat.sub_add_cancel hp'_pos]
        _ = (d - (l + 1)) * d * d ^ (p' - 1) := by ring
        _ ≤ (d - l) * (d - 1) * d ^ (p' - 1) := Nat.mul_le_mul_right _ hstep
        _ ≤ ∏ i : Fin (p' + 1), (d - a i) := hmul
    · have hge2 : ∀ i : Fin p, 2 ≤ a i := fun i ↦ by
        have := ha i; have hne : a i ≠ 1 := fun h ↦ hex1 ⟨i, h⟩; omega
      let i₀ : Fin p := ⟨0, hp⟩
      let a' : Fin p → ℕ := Function.update a i₀ (a i₀ - 1)
      have ha' : ∀ i, 1 ≤ a' i := fun i ↦ by
        dsimp [a']; by_cases h : i = i₀
        · subst h; have := hge2 i₀; simp; omega
        · simp [h, ha i]
      have hsum' : ∑ i : Fin p, a' i = l := by
        have hs1 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
        have hs2 := Finset.add_sum_erase Finset.univ a' (Finset.mem_univ i₀)
        have hrest : ∑ i ∈ Finset.univ.erase i₀, a' i = ∑ i ∈ Finset.univ.erase i₀, a i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ a
        rw [hrest] at hs2
        have hi0_ge := hge2 i₀
        have hi0_upd : a' i₀ = a i₀ - 1 := Function.update_self _ _ _
        omega
      have hih := ih (by omega) hp a' ha' hsum'
      let Prest : ℕ := ∏ i ∈ Finset.univ.erase i₀, (d - a i)
      have hP_le : Prest ≤ d ^ (p - 1) := by
        calc Prest ≤ ∏ _ ∈ Finset.univ.erase i₀, d :=
              Finset.prod_le_prod fun _ _ ↦ Nat.sub_le d _
          _ = d ^ (Finset.univ.erase i₀).card := Finset.prod_const _
          _ = d ^ (p - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      have hprod' : ∏ i : Fin p, (d - a' i) = (d - (a i₀ - 1)) * Prest := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ d - a' i) (Finset.mem_univ i₀)]
        dsimp only [a']; rw [Function.update_self]
        congr 1; exact Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hprod : ∏ i : Fin p, (d - a i) = (d - a i₀) * Prest := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ d - a i) (Finset.mem_univ i₀)]
      have h1 : (d - l) * d ^ (p - 1) ≤ (d - (a i₀ - 1)) * Prest := hprod' ▸ hih
      have hai₀_lt : a i₀ ≤ l + 1 := ha_le i₀
      rw [hprod]
      zify [show l + 1 ≤ d by omega, show l ≤ d by omega, show a i₀ ≤ d by omega,
        show a i₀ - 1 ≤ d by omega, show 1 ≤ a i₀ by exact ha i₀] at h1 hP_le ⊢
      nlinarith

/-- Natural-number form of Appendix E inequality (`lem:7`): for any partition
`a_1 + ... + a_p = d` with `2 ≤ d`, `2 ≤ p`, and `1 ≤ a_i`, we have
`(d - 1) * d ^ (p - 2) ≤ ∏ i, (d - a_i)`. -/
theorem lem_7_nat {d p : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p)
    (a : Fin p → ℕ) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = d) :
    (d - 1) * d ^ (p - 2) ≤ ∏ i : Fin p, (d - a i) := by
  induction p, hp using Nat.le_induction with
  | base =>
    rw [Fin.sum_univ_two] at hsum
    rw [Fin.prod_univ_two, Nat.sub_self, pow_zero, mul_one]
    have ha0 := ha 0; have ha1 := ha 1
    zify [show 1 ≤ d by omega, show a 0 ≤ d by omega, show a 1 ≤ d by omega]
    nlinarith
  | succ p hp_ge ih =>
    let a' : Fin p → ℕ := fun j ↦ if j.1 = 0 then a 0 + a 1 else a j.succ
    have ha' : ∀ j : Fin p, 1 ≤ a' j := fun j ↦ by
      dsimp [a']; split_ifs with h0
      · have := ha 0; have := ha 1; omega
      · exact ha j.succ
    have hsum' : ∑ j : Fin p, a' j = d := by
      have hp_pos : 0 < p := by omega
      have h0_mem : (⟨0, hp_pos⟩ : Fin p) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ a' h0_mem]
      have htail : ∑ j ∈ Finset.univ.erase (⟨0, hp_pos⟩ : Fin p), a' j =
          ∑ j : Fin (p - 1), a ⟨j.1 + 2, by omega⟩ := by
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1 - 1, by omega⟩) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁.1 ≠ 0 := fun h ↦ by
            apply Finset.ne_of_mem_erase hj₁; exact Fin.ext h
          have h2 : j₂.1 ≠ 0 := fun h ↦ by
            apply Finset.ne_of_mem_erase hj₂; exact Fin.ext h
          exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        · intro k _; refine ⟨⟨k.1 + 1, by omega⟩, Finset.mem_erase.mpr
            ⟨fun h ↦ by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩,
            Fin.ext (by simp)⟩
        · intro j hj
          have hne : j.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
          have hidx : j.succ = ⟨j.1 - 1 + 2, by omega⟩ := Fin.ext (by simp; omega)
          dsimp [a']; rw [ite_eq_right hne, hidx]
      have horig : ∑ i : Fin (p + 1), a i =
          a 0 + a 1 + ∑ j : Fin (p - 1), a ⟨j.1 + 2, by omega⟩ := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, ← add_assoc]
        refine congrArg ((a 0 + a 1) + ·) ?_
        exact Finset.sum_congr rfl fun j _ ↦ congrArg a (Fin.ext (by simp))
      have ha'0 : a' ⟨0, hp_pos⟩ = a 0 + a 1 := by simp [a']
      rw [htail, ha'0, ← horig, hsum]
    have hih := ih a' ha' hsum'
    have hp_pos : 0 < p := by omega
    have h0_mem : (⟨0, hp_pos⟩ : Fin p) ∈ Finset.univ := Finset.mem_univ _
    have hprod' : ∏ j : Fin p, (d - a' j) =
        (d - (a 0 + a 1)) * ∏ j : Fin (p - 1), (d - a ⟨j.1 + 2, by omega⟩) := by
      have ha'0 : a' ⟨0, hp_pos⟩ = a 0 + a 1 := by simp [a']
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ d - a' j) h0_mem, ha'0]
      congr 1
      refine Finset.prod_bij (fun j _ ↦ ⟨j.1 - 1, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hj₁ (Fin.ext h)
        have h2 : j₂.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hj₂ (Fin.ext h)
        exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      · intro k _; refine ⟨⟨k.1 + 1, by omega⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩,
          Fin.ext (by simp)⟩
      · intro j hj
        have hne : j.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
        have hidx : j.succ = ⟨j.1 - 1 + 2, by omega⟩ := Fin.ext (by simp; omega)
        dsimp [a']; rw [ite_eq_right hne, hidx]
    have hprod : ∏ i : Fin (p + 1), (d - a i) =
        (d - a 0) * (d - a 1) * ∏ j : Fin (p - 1), (d - a ⟨j.1 + 2, by omega⟩) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc, Fin.succ_zero_eq_one]
      refine congrArg (((d - a 0) * (d - a 1)) * ·) ?_
      exact Finset.prod_congr rfl fun j _ ↦ congrArg (fun k ↦ d - a k) (Fin.ext (by simp))
    have ha01_le : a 0 + a 1 ≤ d := by
      have hs := hsum
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one] at hs
      omega
    have hmerge : d * (d - (a 0 + a 1)) ≤ (d - a 0) * (d - a 1) := by
      zify [ha01_le, show a 0 ≤ d by omega, show a 1 ≤ d by omega]
      nlinarith
    calc (d - 1) * d ^ (p + 1 - 2)
        = (d - 1) * (d * d ^ (p - 2)) := by
          rw [show p + 1 - 2 = (p - 2) + 1 by omega, pow_succ']
      _ = d * ((d - 1) * d ^ (p - 2)) := by ring
      _ ≤ d * ∏ j : Fin p, (d - a' j) := Nat.mul_le_mul_left _ hih
      _ = d * (d - (a 0 + a 1)) * ∏ j : Fin (p - 1), (d - a ⟨j.1 + 2, by omega⟩) := by
          rw [hprod']; ring
      _ ≤ (d - a 0) * (d - a 1) * ∏ j : Fin (p - 1), (d - a ⟨j.1 + 2, by omega⟩) :=
          Nat.mul_le_mul_right _ hmerge
      _ = ∏ i : Fin (p + 1), (d - a i) := hprod.symm

/-- Real-exponent form of Appendix E inequality (`lem:7`): for `2 ≤ d`, `2 ≤ p`, `K : ℕ`, and any
positive partition `a_1 + ... + a_p = d`,
`(d - 1) * d^(K - 2) ≤ (∏ i, (d - a_i)) * d^(K - p)`. -/
theorem lem_7 {d p : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p) (K : ℕ)
    (a : Fin p → ℕ) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = d) :
    ((d : ℝ) - 1) * (d : ℝ) ^ ((K : ℤ) - 2) ≤
      (∏ i : Fin p, ((d : ℝ) - (a i : ℝ))) * (d : ℝ) ^ ((K : ℤ) - (p : ℤ)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hnat : ((d - 1 : ℕ) : ℝ) * ((d ^ (p - 2) : ℕ) : ℝ) ≤
      ((∏ i : Fin p, (d - a i) : ℕ) : ℝ) := by exact_mod_cast lem_7_nat hd hp a ha hsum
  have ha_le : ∀ i, a i ≤ d := fun i ↦
    hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hcast_l : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hcast_r : ((∏ i : Fin p, (d - a i) : ℕ) : ℝ) = ∏ i : Fin p, ((d : ℝ) - (a i : ℝ)) := by
    rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (ha_le i)]
  have hpow : ((d ^ (p - 2) : ℕ) : ℝ) = (d : ℝ) ^ ((p : ℤ) - 2) := by
    rw [Nat.cast_pow, ← zpow_natCast]; congr 1; omega
  rw [hcast_l, hcast_r, hpow] at hnat
  have hmul := mul_le_mul_of_nonneg_right hnat (zpow_nonneg hd_pos.le ((K : ℤ) - p))
  have hexp : (d : ℝ) ^ ((p : ℤ) - 2) * (d : ℝ) ^ ((K : ℤ) - p) = (d : ℝ) ^ ((K : ℤ) - 2) := by
    rw [← zpow_add₀ hd_pos.ne']; congr 1; ring
  calc ((d : ℝ) - 1) * (d : ℝ) ^ ((K : ℤ) - 2)
      = (((d : ℝ) - 1) * (d : ℝ) ^ ((p : ℤ) - 2)) * (d : ℝ) ^ ((K : ℤ) - p) := by
        rw [mul_assoc, hexp]
    _ ≤ (∏ i : Fin p, ((d : ℝ) - (a i : ℝ))) * (d : ℝ) ^ ((K : ℤ) - (p : ℤ)) := hmul

end PartitionArithmetic

/-! ### 2. Repaired `lem:5` and Admissible Sequence / Parity Counterexamples -/

section AdmissibleAndLemma5

/-- Repaired `lem:5` (`apx:E`): majorization and support interpolation for a `T^*_{K,ε}`-system on
`[0, 1]` with even `M ≥ 2K + 2`, positively oriented `T`-system `φ`, `ε`-separated `T'`, and `F'`
bounded above on `[0, 1]` and continuous at points of `T'`. -/
theorem lem_5_repaired {K M : ℕ} {ε : ℝ} {F' : ℝ → ℝ} {φ : Fin M → ℝ → ℝ}
    (hM_ge : 2 * K + 2 ≤ M) (hM_even : Even M) (hε : 0 < ε)
    (hφ : Real.IsPosTchebychevSystemOn φ (Set.Icc 0 1)) {T' : Finset ℝ} (hTK : T'.card ≤ K)
    (hTsep : Real.IsEpsSeparated T' 0 1 ε) (hFcont : ∀ t ∈ T', ContinuousAt F' t)
    (hFbdd : BddAbove (F' '' Set.Icc 0 1))
    (hstar : T' = ∅ ∨ Real.IsTStarSystemOn K M 0 1 ε F' φ) :
    ∃ c : Fin M → ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, F' x ≤ ∑ m, c m * φ m x) ∧
        ∀ t ∈ T', (∑ m, c m * φ m t) = F' t :=
  Real.IsTStarSystemOn.exists_ge_eq_on hM_ge hM_even zero_lt_one hε hφ hTK hTsep hFcont hFbdd hstar

/-- Literal `def:admissible_sequence` (`main.tex:368`) requires all `M - 1` interior limits
(including the singleton limit `t₀`) to belong to an `ε`-separated finite set `T'` of cardinality at
most `K`, with `t₀` appearing only once among the `M - 1` interior nodes and every remaining
element of `T'` having even multiplicity. At `K = 1, M = 4`, no such tuple can exist. -/
theorem def_admissible_sequence_literal_vacuity (ε : ℝ) :
    ¬ ∃ (τ : ℕ → Fin 5 → ℝ) (T' : Finset ℝ) (l : Fin 5) (t₀ : ℝ) (lam : Fin 5 → ℝ),
      (∀ n, τ n 0 = 0 ∧ τ n 4 = 1 ∧ StrictMono (τ n)) ∧
      Real.IsEpsSeparated T' 0 1 ε ∧ T'.card ≤ 1 ∧ 0 < l.1 ∧ l.1 < 4 ∧
      t₀ ∈ T' ∧ lam l = t₀ ∧ (∀ k : Fin 5, 0 < k.1 → k.1 < 4 → k ≠ l → lam k ∈ T') ∧
      (∀ k : Fin 5, 0 < k.1 → k.1 < 4 → k ≠ l → lam k ≠ t₀) ∧
      (∀ t ∈ T', t ≠ t₀ → ∃ m : ℕ, 0 < m ∧
        (Finset.univ.filter fun k : Fin 5 ↦ 0 < k.1 ∧ k.1 < 4 ∧ k ≠ l ∧ lam k = t).card =
          2 * m) := by
  rintro ⟨_, T', l, t₀, lam, _, _, hcard, hl0, hl4, ht₀, _, hmem, hne, _⟩
  let k₀ : Fin 5 := if l = 1 then 2 else 1
  have hk₀_0 : 0 < k₀.1 := by dsimp [k₀]; split_ifs <;> decide
  have hk₀_4 : k₀.1 < 4 := by dsimp [k₀]; split_ifs <;> decide
  have hk₀_ne : k₀ ≠ l := by
    dsimp [k₀]; split_ifs with h1
    · rw [h1]; decide
    · exact Ne.symm h1
  have hk₀_mem : lam k₀ ∈ T' := hmem k₀ hk₀_0 hk₀_4 hk₀_ne
  have hk₀_ne_t₀ : lam k₀ ≠ t₀ := hne k₀ hk₀_0 hk₀_4 hk₀_ne
  have h2 : 2 ≤ T'.card := Finset.one_lt_card.mpr ⟨t₀, ht₀, lam k₀, hk₀_mem, hk₀_ne_t₀.symm⟩
  omega

private lemma differentiable_ge_abs_sub_half_absurd {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf_diff : DifferentiableAt ℝ f (1 / 2))
    (hf_ge : ∀ t ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ), |t - 1 / 2| ≤ f t)
    (hf0 : f (1 / 2) = 0) : False := by
  have hslope : Tendsto (slope f (1 / 2)) (𝓝[≠] (1 / 2)) (𝓝 (deriv f (1 / 2))) :=
    hasDerivAt_iff_tendsto_slope.mp hf_diff.hasDerivAt
  have hR_tend : Tendsto (slope f (1 / 2)) (𝓝[>] (1 / 2)) (𝓝 (deriv f (1 / 2))) :=
    hslope.mono_left (nhdsWithin_mono (1 / 2) fun _ ht ↦ ne_of_gt ht)
  have hR_ev : ∀ᶠ t in 𝓝[>] (1 / 2), (1 : ℝ) ≤ slope f (1 / 2) t := by
    refine eventually_nhdsWithin_iff.mpr
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (1 / 2 : ℝ) hδ)
        fun t ht (hgt : 1 / 2 < t) ↦ ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
    have hle := hf_ge t ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [abs_of_pos (sub_pos.mpr hgt)] at hle
    rw [slope_def_field, hf0, sub_zero]
    exact (one_le_div (sub_pos.mpr hgt)).mpr hle
  have hL_tend : Tendsto (slope f (1 / 2)) (𝓝[<] (1 / 2)) (𝓝 (deriv f (1 / 2))) :=
    hslope.mono_left (nhdsWithin_mono (1 / 2) fun _ ht ↦ ne_of_lt ht)
  have hL_ev : ∀ᶠ t in 𝓝[<] (1 / 2), slope f (1 / 2) t ≤ -1 := by
    refine eventually_nhdsWithin_iff.mpr
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (1 / 2 : ℝ) hδ)
        fun t ht (hlt : t < 1 / 2) ↦ ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
    have hle := hf_ge t ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [abs_of_neg (sub_neg.mpr hlt)] at hle
    rw [slope_def_field, hf0, sub_zero, div_le_iff_of_neg (sub_neg.mpr hlt)]
    linarith
  have h1 : (1 : ℝ) ≤ deriv f (1 / 2) := ge_of_tendsto hR_tend hR_ev
  have h2 : deriv f (1 / 2) ≤ -1 := le_of_tendsto hL_tend hL_ev
  linarith

private lemma polynomial_not_ge_abs_sub_half {M : ℕ} (b : Fin M → ℝ)
    (hq_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - 1 / 2| ≤ ∑ m : Fin M, b m * x ^ (m : ℕ))
    (hq0 : (∑ m : Fin M, b m * (1 / 2 : ℝ) ^ (m : ℕ)) = 0) : False := by
  let q : ℝ → ℝ := fun x ↦ ∑ m : Fin M, b m * x ^ (m : ℕ)
  have hdiff : DifferentiableAt ℝ q (1 / 2) := by
    dsimp [q]; fun_prop
  refine differentiable_ge_abs_sub_half_absurd (δ := 1 / 4) (by norm_num) hdiff (fun t ht ↦ ?_) hq0
  exact hq_ge t ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Counterexample showing that literal `lem:5` (`main.tex:627`, which assumes only `M ≥ 2K + 2`
without `Even M`) fails at `K = 1, M = 5` on monomials `(1, t, ..., t^4)` and `F'(t) = |t - 1/2|`:
`(F', φ)` vacuously satisfies `Real.IsTStarSystemOn 1 5` because no `(1, ε)`-admissible sequence
exists for odd `M`, yet no degree-`4` polynomial majorizes `|t - 1/2|` on `[0, 1]` while vanishing
at `1/2`. -/
theorem lem_5_literal_counterexample :
    ∃ (φ : Fin 5 → ℝ → ℝ) (F' : ℝ → ℝ) (T' : Finset ℝ) (ε : ℝ),
      2 * 1 + 2 ≤ 5 ∧ 0 < ε ∧ Real.IsPosTchebychevSystemOn φ (Set.Icc 0 1) ∧
      T'.card ≤ 1 ∧ Real.IsEpsSeparated T' 0 1 ε ∧
      (∀ t ∈ T', ContinuousAt F' t) ∧ BddAbove (F' '' Set.Icc 0 1) ∧
      Real.IsTStarSystemOn 1 5 0 1 ε F' φ ∧
      ¬ ∃ b : Fin 5 → ℝ,
        (∀ x ∈ Set.Icc (0 : ℝ) 1, F' x ≤ ∑ m : Fin 5, b m * φ m x) ∧
          ∀ t ∈ T', (∑ m : Fin 5, b m * φ m t) = F' t := by
  let φ : Fin 5 → ℝ → ℝ := fun m t ↦ t ^ (m : ℕ)
  let F' : ℝ → ℝ := fun t ↦ |t - 1 / 2|
  let T' : Finset ℝ := {1 / 2}
  let ε : ℝ := 1 / 8
  have hsep : Real.IsEpsSeparated T' 0 1 ε := Real.isEpsSeparated_iff.mpr
    ⟨fun t ht ↦ by rw [Finset.mem_singleton.mp ht]; norm_num [ε],
      fun s hs t ht hne ↦ absurd ((Finset.mem_singleton.mp hs).trans
        (Finset.mem_singleton.mp ht).symm) hne⟩
  have hbdd : BddAbove (F' '' Set.Icc 0 1) := ⟨1, by
    rintro _ ⟨t, ht, rfl⟩
    simp only [F']
    exact abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  have hstar : Real.IsTStarSystemOn 1 5 0 1 ε F' φ := by
    rw [Real.isTStarSystemOn_iff]
    intro τ S' l t₀ lam hw
    rcases Real.isAdmissibleWitness_iff.mp hw with
      ⟨_, _, hcard, hl0, hl5, _, _, hlam_mem, _, _, hmult⟩
    exfalso
    let U : Finset (Fin 6) := Finset.univ.filter fun k ↦ 0 < k.1 ∧ k.1 < 5 ∧ k ≠ l
    have hU3 : U.card = 3 := by
      have h4 : (Finset.univ.filter fun k : Fin 6 ↦ 0 < k.1 ∧ k.1 < 5).card = 4 := by decide
      have hl_mem : l ∈ Finset.univ.filter (fun k : Fin 6 ↦ 0 < k.1 ∧ k.1 < 5) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl0, hl5⟩
      have heq : U = (Finset.univ.filter fun k : Fin 6 ↦ 0 < k.1 ∧ k.1 < 5).erase l := by
        ext k; simp [U, Finset.mem_erase, and_comm, and_left_comm, and_assoc]
      rw [heq, Finset.card_erase_of_mem hl_mem, h4]
    have hk1 : ∃ k : Fin 6, k ∈ U := Finset.card_pos.mp (by omega)
    obtain ⟨k₁, hk₁⟩ := hk1
    have hkf := Finset.mem_filter.mp hk₁
    have ht₁ : lam k₁ ∈ S' := hlam_mem k₁ hkf.2.1 hkf.2.2.1 hkf.2.2.2
    have hS_eq : S' = {lam k₁} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ht₁, fun t ht ↦ by
      by_contra hne
      have h2 := Finset.one_lt_card.mpr ⟨lam k₁, ht₁, t, ht, Ne.symm hne⟩
      omega⟩
    have hU_eq : U = Finset.univ.filter fun k : Fin 6 ↦
        0 < k.1 ∧ k.1 < 5 ∧ k ≠ l ∧ lam k = lam k₁ := by
      ext k; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hk0, hk5, hkl⟩ ↦ ⟨hk0, hk5, hkl, ?_⟩, fun ⟨hk0, hk5, hkl, _⟩ ↦ ⟨hk0, hk5, hkl⟩⟩
      exact Finset.mem_singleton.mp (hS_eq ▸ hlam_mem k hk0 hk5 hkl)
    obtain ⟨m, _, hm⟩ := hmult (lam k₁) ht₁
    rw [← hU_eq, hU3] at hm
    omega
  refine ⟨φ, F', T', ε, by decide, by norm_num [ε],
    Real.isPosTchebychevSystemOn_monomial 5 (Set.Icc 0 1), by simp [T'], hsep,
    fun _ _ ↦ (continuous_id.sub continuous_const).abs.continuousAt, hbdd, hstar, ?_⟩
  rintro ⟨b, hge, heq⟩
  exact polynomial_not_ge_abs_sub_half b hge (by simpa [φ, F'] using heq (1 / 2) (by simp [T']))

/-- Sharpness of the `T^*` condition in `lem_5_repaired` at even `M = 4, K = 1`: with monomials
`φ m t = t^m`, `T' = {1/2}`, and `F'(t) = |t - 1/2|`, all `T`-system, separation, continuity, and
boundedness hypotheses hold, yet no polynomial majorizes `F'` on `[0, 1]` while matching `F'` on
`T'` (so `{F'} ∪ φ` is not a `T^*_{1, ε}`-system). -/
theorem lem_5_non_tstar_counterexample :
    ∃ (φ : Fin 4 → ℝ → ℝ) (F' : ℝ → ℝ) (T' : Finset ℝ) (ε : ℝ),
      2 * 1 + 2 ≤ 4 ∧ Even 4 ∧ 0 < ε ∧ Real.IsPosTchebychevSystemOn φ (Set.Icc 0 1) ∧
      T'.card ≤ 1 ∧ Real.IsEpsSeparated T' 0 1 ε ∧
      (∀ t ∈ T', ContinuousAt F' t) ∧ BddAbove (F' '' Set.Icc 0 1) ∧
      ¬ Real.IsTStarSystemOn 1 4 0 1 ε F' φ ∧
      ¬ ∃ b : Fin 4 → ℝ,
        (∀ x ∈ Set.Icc (0 : ℝ) 1, F' x ≤ ∑ m : Fin 4, b m * φ m x) ∧
          ∀ t ∈ T', (∑ m : Fin 4, b m * φ m t) = F' t := by
  let φ : Fin 4 → ℝ → ℝ := fun m t ↦ t ^ (m : ℕ)
  let F' : ℝ → ℝ := fun t ↦ |t - 1 / 2|
  let T' : Finset ℝ := {1 / 2}
  let ε : ℝ := 1 / 8
  have hpos := Real.isPosTchebychevSystemOn_monomial 4 (Set.Icc 0 1)
  have hsep : Real.IsEpsSeparated T' 0 1 ε := Real.isEpsSeparated_iff.mpr
    ⟨fun t ht ↦ by rw [Finset.mem_singleton.mp ht]; norm_num [ε],
      fun s hs t ht hne ↦ absurd ((Finset.mem_singleton.mp hs).trans
        (Finset.mem_singleton.mp ht).symm) hne⟩
  have hcont : ∀ t ∈ T', ContinuousAt F' t := fun _ _ ↦
    (continuous_id.sub continuous_const).abs.continuousAt
  have hbdd : BddAbove (F' '' Set.Icc 0 1) := ⟨1, by
    rintro _ ⟨t, ht, rfl⟩; simp only [F']
    exact abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  have hno_b : ¬ ∃ b : Fin 4 → ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, F' x ≤ ∑ m : Fin 4, b m * φ m x) ∧
        ∀ t ∈ T', (∑ m : Fin 4, b m * φ m t) = F' t := by
    rintro ⟨b, hge, heq⟩
    exact polynomial_not_ge_abs_sub_half b hge (by simpa [φ, F'] using heq (1 / 2) (by simp [T']))
  refine ⟨φ, F', T', ε, by decide, ⟨2, rfl⟩, by norm_num [ε], hpos, by simp [T'], hsep, hcont,
    hbdd, fun hstar ↦ hno_b ?_, hno_b⟩
  exact lem_5_repaired (by decide) ⟨2, rfl⟩ (by norm_num [ε]) hpos (by simp [T']) hsep hcont hbdd
    (Or.inr hstar)

end AdmissibleAndLemma5

/-! ### 3. Step Function `F_{T'}`, Vacuity of `T^*` for `F_{T'}`, and Repaired `prop:1` -/

section AwayFromSupportDualCertificate

/-- Indicator step function `F_{T'}` (`eq_n::1`, `main.tex:420-425`): `0` when `|t - t'| ≤ ε` for
some `t' ∈ T'`, and `1` elsewhere. -/
@[expose]
noncomputable def stepAway (T' : Finset ℝ) (ε t : ℝ) : ℝ :=
  Set.indicator {x : ℝ | ∀ t' ∈ T', ε < |x - t'|} (fun _ ↦ 1) t

/-- Definitional characterization of `stepAway`. -/
theorem stepAway_def (T' : Finset ℝ) (ε t : ℝ) :
    stepAway T' ε t = Set.indicator {x : ℝ | ∀ t' ∈ T', ε < |x - t'|} (fun _ ↦ 1) t := rfl

/-- Evaluation of `stepAway` on `{t | ∃ t' ∈ T', |t - t'| ≤ ε}` is `0`. -/
@[simp]
theorem stepAway_eq_zero_of_mem {T' : Finset ℝ} {ε t : ℝ} (h : ∃ t' ∈ T', |t - t'| ≤ ε) :
    stepAway T' ε t = 0 := by
  rw [stepAway_def, Set.indicator_of_notMem]
  intro hlt
  obtain ⟨t', ht', hle⟩ := h
  linarith [hlt t' ht']

/-- Evaluation of `stepAway` strictly outside the `ε`-neighborhood of `T'` is `1`. -/
@[simp]
theorem stepAway_eq_one_of_forall_lt {T' : Finset ℝ} {ε t : ℝ} (h : ∀ t' ∈ T', ε < |t - t'|) :
    stepAway T' ε t = 1 := by
  rw [stepAway_def, Set.indicator_of_mem h]

/-- Nonnegativity of `stepAway`. -/
theorem stepAway_nonneg (T' : Finset ℝ) (ε t : ℝ) : 0 ≤ stepAway T' ε t := by
  rw [stepAway_def, Set.indicator_apply]; split_ifs <;> norm_num

/-- Upper bound `stepAway ≤ 1`. -/
theorem stepAway_le_one (T' : Finset ℝ) (ε t : ℝ) : stepAway T' ε t ≤ 1 := by
  rw [stepAway_def, Set.indicator_apply]; split_ifs <;> norm_num

/-- Vacuity of the `T^*` hypothesis in `prop:1`: for `K = 1, M = 4, ε = 1 / 8`, `T' = {1 / 2}`,
and the positively oriented monomial `T`-system `φ m t = t ^ m`, `{stepAway T' ε} ∪ φ` fails to
be a `T^*_{1, ε}`-system (`det B_n = 0` along an admissible sequence whose nodes stay outside
`[1/2 - ε, 1/2 + ε]`). -/
theorem prop_1_tstar_vacuous :
    ∃ (φ : Fin 4 → ℝ → ℝ) (T' : Finset ℝ) (ε : ℝ),
      Real.IsPosTchebychevSystemOn φ (Set.Icc 0 1) ∧
      0 < ε ∧ Real.IsEpsSeparated T' 0 1 ε ∧ T'.card ≤ 1 ∧
      ¬ Real.IsTStarSystemOn 1 4 0 1 ε (stepAway T' ε) φ := by
  let φ : Fin 4 → ℝ → ℝ := fun m t ↦ t ^ (m : ℕ)
  let T' : Finset ℝ := {1 / 2}
  let ε : ℝ := 1 / 8
  have hsep_T' : Real.IsEpsSeparated T' 0 1 ε := Real.isEpsSeparated_iff.mpr
    ⟨fun t ht ↦ by rw [Finset.mem_singleton.mp ht]; norm_num [ε],
      fun s hs t ht hne ↦ absurd ((Finset.mem_singleton.mp hs).trans
        (Finset.mem_singleton.mp ht).symm) hne⟩
  refine ⟨φ, T', ε, Real.isPosTchebychevSystemOn_monomial 4 (Set.Icc 0 1), by norm_num [ε],
    hsep_T', by simp [T'], fun hstar ↦ ?_⟩
  let τ : ℕ → Fin 5 → ℝ := fun n ↦
    ![0, 1 / 4 - 1 / (16 * ((n : ℝ) + 1)), 1 / 4 + 1 / (16 * ((n : ℝ) + 1)), 3 / 4, 1]
  let S' : Finset ℝ := {1 / 4}
  let l : Fin 5 := 3
  let t₀ : ℝ := 3 / 4
  let lam : Fin 5 → ℝ := ![0, 1 / 4, 1 / 4, 3 / 4, 1]
  have hsep_S' : Real.IsEpsSeparated S' 0 1 ε := Real.isEpsSeparated_iff.mpr
    ⟨fun t ht ↦ by rw [Finset.mem_singleton.mp ht]; norm_num [ε],
      fun s hs t ht hne ↦ absurd ((Finset.mem_singleton.mp hs).trans
        (Finset.mem_singleton.mp ht).symm) hne⟩
  have hw : Real.IsAdmissibleWitness 1 4 0 1 ε τ S' l t₀ lam := by
    refine Real.isAdmissibleWitness_iff.mpr ⟨fun n ↦ ⟨rfl, rfl, ?_⟩, hsep_S', by simp [S'],
      by decide, by decide, by norm_num [t₀], by norm_num [S', t₀], ?_, ?_, ?_, ?_⟩
    · have hd0 : (0 : ℝ) < 1 / (16 * ((n : ℝ) + 1)) := by positivity
      have hd_le : 1 / (16 * ((n : ℝ) + 1)) ≤ 1 / 16 := by
        gcongr; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only at hij <;>
        first | exact absurd hij (by decide) | (dsimp [τ]; linarith)
    · intro k hk0 hk4 hkl
      fin_cases k <;> simp only at hk0 hk4 hkl <;>
        first | omega | exact absurd rfl hkl | simp [lam, S']
    · simp [τ, l, t₀]
    · have htend_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (16 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 16 : ℝ)
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
      intro k hk0 hk4 hkl
      fin_cases k <;> simp only at hk0 hk4 hkl
      · omega
      · simpa [τ, lam] using tendsto_const_nhds.sub htend_inv
      · simpa [τ, lam] using tendsto_const_nhds.add htend_inv
      · exact absurd rfl hkl
      · omega
    · intro t ht
      rw [Finset.mem_singleton.mp ht]
      refine ⟨1, zero_lt_one, ?_⟩
      have hfilt : (Finset.univ.filter fun k : Fin 5 ↦
          0 < k.1 ∧ k.1 < 4 ∧ k ≠ l ∧ lam k = 1 / 4) = {1, 2} := by
        ext k; fin_cases k <;> simp [l, lam]
      rw [hfilt, Finset.card_pair (by decide)]
  obtain ⟨hpos, _, _⟩ := (Real.isTStarSystemOn_iff.mp hstar) τ S' l t₀ lam hw
  obtain ⟨n, hn⟩ := hpos.exists
  have hcol : ∀ j : Fin 5, stepAway T' ε (τ n j) = φ 0 (τ n j) := fun j ↦ by
    have hd0 : (0 : ℝ) < 1 / (16 * ((n : ℝ) + 1)) := by positivity
    have hd_le : 1 / (16 * ((n : ℝ) + 1)) ≤ 1 / 16 := by
      gcongr; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hgt : ∀ t' ∈ T', ε < |τ n j - t'| := fun t' ht' ↦ by
      rw [Finset.mem_singleton.mp ht']
      fin_cases j <;> dsimp [τ, ε]
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [stepAway_eq_one_of_forall_lt hgt]; simp [φ]
  have hdet0 : (Matrix.of fun j m : Fin 5 ↦
      (Fin.cons (stepAway T' ε) φ : Fin 5 → ℝ → ℝ) m (τ n j)).det = 0 :=
    Matrix.det_zero_of_column_eq (i := 0) (j := 1) (by decide) fun j ↦ by
      simp [hcol j]
  linarith

/-- Univariate away-from-support `T`-system polynomial: for a continuous `T`-system `φ` on `[0, 1]`
with `2 * T'.card + 1 ≤ M`, `T' ⊆ (0, 1)`, and `ε > 0`, there exists `b` whose polynomial `q` is
nonnegative on `[0, 1]`, vanishes on `[0, 1]` precisely on `T'`, satisfies `q ≥ 1` whenever
`∀ t' ∈ T', ε ≤ |t - t'|`, and majorizes `stepAway T' ε` on `[0, 1]`. -/
theorem prop_1_univariate {M : ℕ} {φ : Fin M → ℝ → ℝ}
    (hφ : Real.IsTchebychevSystemOn φ (Set.Icc 0 1)) (T' : Finset ℝ)
    (hT' : ∀ t ∈ T', t ∈ Set.Ioo (0 : ℝ) 1) (hM : 2 * T'.card + 1 ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Fin M → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ m : Fin M, b m * φ m t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((∑ m : Fin M, b m * φ m t) = 0 ↔ t ∈ T')) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ t' ∈ T', ε ≤ |t - t'|) →
        1 ≤ ∑ m : Fin M, b m * φ m t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, stepAway T' ε t ≤ ∑ m : Fin M, b m * φ m t) := by
  obtain ⟨b₀, hb₀_nn, hb₀_zero⟩ := lem_uni hφ T' hT' hM
  let q₀ : ℝ → ℝ := fun t ↦ ∑ m : Fin M, b₀ m * φ m t
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ ⋂ t' ∈ T', {t : ℝ | ε ≤ |t - t'|}
  have hS_mem : ∀ t : ℝ, t ∈ S ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ t' ∈ T', ε ≤ |t - t'| := by
    intro t; simp [S]
  by_cases hSne : S.Nonempty
  · have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_biInter fun _ _ ↦
        isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
    have hS_compact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
    have hq₀_cont : ContinuousOn q₀ (Set.Icc 0 1) := by
      refine continuousOn_finsetSum Finset.univ fun m _ ↦ ?_
      exact continuousOn_const.mul ((Real.isTchebychevSystemOn_iff.mp hφ).1 m)
    obtain ⟨t_min, ht_min_S, ht_min⟩ :=
      hS_compact.exists_isMinOn hSne (hq₀_cont.mono Set.inter_subset_left)
    have ht_min_Icc : t_min ∈ Set.Icc (0 : ℝ) 1 := (hS_mem t_min).mp ht_min_S |>.1
    have ht_min_not : t_min ∉ T' := fun ht ↦ by
      have hle := ((hS_mem t_min).mp ht_min_S).2 t_min ht
      rw [sub_self, abs_zero] at hle; linarith
    have hq_min_pos : 0 < q₀ t_min :=
      lt_of_le_of_ne (hb₀_nn t_min ht_min_Icc)
        fun h ↦ ht_min_not ((hb₀_zero t_min ht_min_Icc).mp h.symm)
    let b : Fin M → ℝ := fun m ↦ (q₀ t_min)⁻¹ * b₀ m
    have hq_eq : ∀ t : ℝ, (∑ m : Fin M, b m * φ m t) = (q₀ t_min)⁻¹ * q₀ t := fun t ↦ by
      simp [b, q₀, mul_assoc, Finset.mul_sum]
    have hge_S : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ t' ∈ T', ε ≤ |t - t'|) →
        1 ≤ ∑ m : Fin M, b m * φ m t := fun t ht hfar ↦ by
      rw [hq_eq t, ← inv_mul_cancel₀ hq_min_pos.ne']
      exact mul_le_mul_of_nonneg_left (ht_min ((hS_mem t).mpr ⟨ht, hfar⟩))
        (inv_nonneg.mpr hq_min_pos.le)
    refine ⟨b, fun t ht ↦ ?_, fun t ht ↦ ?_, hge_S, fun t ht ↦ ?_⟩
    · rw [hq_eq t]; exact mul_nonneg (inv_nonneg.mpr hq_min_pos.le) (hb₀_nn t ht)
    · rw [hq_eq t, mul_eq_zero, inv_eq_zero, or_iff_right hq_min_pos.ne']
      exact hb₀_zero t ht
    · by_cases hfar : ∀ t' ∈ T', ε < |t - t'|
      · rw [stepAway_eq_one_of_forall_lt hfar]
        exact hge_S t ht fun t' ht' ↦ (hfar t' ht').le
      · push Not at hfar
        rw [stepAway_eq_zero_of_mem hfar]
        rw [hq_eq t]; exact mul_nonneg (inv_nonneg.mpr hq_min_pos.le) (hb₀_nn t ht)
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    refine ⟨b₀, hb₀_nn, hb₀_zero, fun t ht hfar ↦ ?_, fun t ht ↦ ?_⟩
    · have hmem : t ∈ S := (hS_mem t).mpr ⟨ht, hfar⟩
      rw [hSne] at hmem; exact hmem.elim
    · have hnot : ∃ t' ∈ T', |t - t'| ≤ ε := by
        by_contra hlt; push Not at hlt
        have hmem : t ∈ S := (hS_mem t).mpr ⟨ht, fun t' ht' ↦ (hlt t' ht').le⟩
        rw [hSne] at hmem; exact hmem.elim
      rw [stepAway_eq_zero_of_mem hnot]; exact hb₀_nn t ht

/-- Repaired away-from-support dual certificate (`prop:1`) for `d ≥ 2`, `2K + 1 ≤ M`,
continuous `T`-system factors `ψ i`, and strictly disjoint boxes `2ε < sep`, without any `T^*`
assumption. Achieves `gBar = (d - 1) * d^(K - 2)`. -/
theorem prop_1_repaired {d M K : ℕ} (hd : 2 ≤ d) {ψ : Fin d → Fin M → ℝ → ℝ}
    (hψ : ∀ i, Real.IsTchebychevSystemOn (ψ i) (Set.Icc 0 1)) (hM : 2 * K + 1 ≤ M)
    {θ : Fin K → CubePoint d} {ε sep : ℝ} (hε : 0 < ε)
    (hsep : IsEpsSeparatedTuple θ sep) (hsep_lt : 2 * ε < sep) :
    ∃ b : TensorSpace d M,
      IsDualCertQ ψ θ ε (((d : ℝ) - 1) * (d : ℝ) ^ ((K : ℤ) - 2)) b := by
  classical
  have hsep_pos : 0 < sep := by linarith
  let T_set : (Fin K → Fin d) → Fin d → Finset ℝ := fun π i ↦
    (Finset.univ.filter fun k ↦ π k = i).image (fun k ↦ θ k i)
  have hT_Ioo : ∀ π i, ∀ t ∈ T_set π i, t ∈ Set.Ioo (0 : ℝ) 1 := by
    intro π i t ht
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    exact hsep.coord_mem_Ioo hsep_pos k i
  have hT_card : ∀ π i, 2 * (T_set π i).card + 1 ≤ M := fun π i ↦ by
    have hc : (T_set π i).card ≤ K :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
    omega
  have hex_c : ∀ (π : Fin K → Fin d) (i : Fin d), ∃ c : Fin M → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ m : Fin M, c m * ψ i m t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((∑ m : Fin M, c m * ψ i m t) = 0 ↔ t ∈ T_set π i)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ t' ∈ T_set π i, ε ≤ |t - t'|) →
        1 ≤ ∑ m : Fin M, c m * ψ i m t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, stepAway (T_set π i) ε t ≤ ∑ m : Fin M, c m * ψ i m t) :=
    fun π i ↦ prop_1_univariate (hψ i) (T_set π i) (hT_Ioo π i) (hT_card π i) hε
  choose c hc_nn hc_zero hc_ge _ using hex_c
  let b : TensorSpace d M := ∑ π : Fin K → Fin d, tensorProdCoeffs (c π)
  have hb_eval : ∀ η : CubePoint d, tensorPoly ψ b η =
      ∑ π : Fin K → Fin d, ∏ i : Fin d, ∑ m : Fin M, c π i m * ψ i m (η i) := fun η ↦ by
    rw [tensorPoly_sum]
    exact Finset.sum_congr rfl fun π _ ↦ tensorPoly_tensorProdCoeffs ψ (c π) η
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hgBar_pos : 0 < ((d : ℝ) - 1) * (d : ℝ) ^ ((K : ℤ) - 2) :=
    mul_pos (by exact_mod_cast (by omega : 0 < (d : ℤ) - 1)) (zpow_pos hd_pos _)
  refine ⟨b, isDualCertQ_iff.mpr ⟨hgBar_pos, fun η hη ↦ ?_, fun η hη ↦ ?_, fun k ↦ ?_⟩⟩
  · rw [hb_eval η]
    exact Finset.sum_nonneg fun π _ ↦ Finset.prod_nonneg fun i _ ↦
      hc_nn π i (η i) (mem_cubeSet.mp hη i)
  · have hη_cube := hη.1
    have hη_away := hη.2
    let goodCoords : Fin K → Finset (Fin d) := fun k ↦
      Finset.univ.filter fun i ↦ ε < |η i - θ k i|
    let badCoords : Fin K → Finset (Fin d) := fun k ↦
      Finset.univ.filter fun i ↦ |η i - θ k i| ≤ ε
    let goodParts : Finset (Fin K → Fin d) := Fintype.piFinset goodCoords
    have hgood_nonempty : ∀ k : Fin K, 1 ≤ (goodCoords k).card := fun k ↦ by
      refine Finset.card_pos.mpr ?_
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hη_away; refine mem_supportNeighborhood.mpr ⟨k, mem_atomBox.mpr ⟨hη_cube, fun i ↦ ?_⟩⟩
      by_contra hgt; push Not at hgt
      have hi : i ∈ goodCoords k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      rw [hemp] at hi; exact Finset.notMem_empty _ hi
    have hbad_compl : ∀ k : Fin K, (goodCoords k).card + (badCoords k).card = d := fun k ↦ by
      have hdisj : Disjoint (goodCoords k) (badCoords k) :=
        Finset.disjoint_left.mpr fun i hg hb ↦ by
          have h1 := (Finset.mem_filter.mp hg).2; have h2 := (Finset.mem_filter.mp hb).2
          linarith
      have hunion : goodCoords k ∪ badCoords k = Finset.univ := by
        ext i; simp only [goodCoords, badCoords, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]; exact lt_or_ge _ _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hbad_disj : Pairwise fun k₁ k₂ : Fin K ↦ Disjoint (badCoords k₁) (badCoords k₂) := by
      intro k₁ k₂ hne
      refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
      have hb1 := (Finset.mem_filter.mp h1).2; have hb2 := (Finset.mem_filter.mp h2).2
      have hsep_k := hsep.sep_coord hne i
      have htri : |θ k₁ i - θ k₂ i| ≤ |η i - θ k₁ i| + |η i - θ k₂ i| := by
        rw [abs_sub_comm (η i) (θ k₁ i)]; exact abs_sub_le (θ k₁ i) (η i) (θ k₂ i)
      linarith
    let a : Fin K → ℕ := fun k ↦ (badCoords k).card
    have hbad_sum : ∑ k : Fin K, a k ≤ d := by
      rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ hbad_disj hne)]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    have ha_lt : ∀ k : Fin K, a k < d := fun k ↦ by
      dsimp [a]; have h1 := hgood_nonempty k; have h2 := hbad_compl k; omega
    have hterm_ge : ∀ π ∈ goodParts, 1 ≤ ∏ i : Fin d, ∑ m : Fin M, c π i m * ψ i m (η i) := by
      intro π hπ
      rw [Fintype.mem_piFinset] at hπ
      have hfac : ∀ i : Fin d, 1 ≤ ∑ m : Fin M, c π i m * ψ i m (η i) := fun i ↦ by
        refine hc_ge π i (η i) (mem_cubeSet.mp hη_cube i) fun t' ht' ↦ ?_
        obtain ⟨k, hk_filt, rfl⟩ := Finset.mem_image.mp ht'
        have hpi : π k = i := (Finset.mem_filter.mp hk_filt).2
        have hmem_g : i ∈ goodCoords k := by rw [← hpi]; exact hπ k
        have hgt : ε < |η i - θ k i| := (Finset.mem_filter.mp hmem_g).2
        exact hgt.le
      have hprod_le : ∀ s : Finset (Fin d),
          1 ≤ ∏ i ∈ s, ∑ m : Fin M, c π i m * ψ i m (η i) := fun s ↦
        Finset.induction_on s (by simp) fun i s hi ihs ↦ by
          rw [Finset.prod_insert hi]
          exact one_le_mul_of_one_le_of_one_le (hfac i) ihs
      exact hprod_le Finset.univ
    have hpoly_ge : (goodParts.card : ℝ) ≤ tensorPoly ψ b η := by
      rw [hb_eval η]
      calc (goodParts.card : ℝ)
          = ∑ _ ∈ goodParts, (1 : ℝ) := by simp
        _ ≤ ∑ π ∈ goodParts, ∏ i : Fin d, ∑ m : Fin M, c π i m * ψ i m (η i) :=
            Finset.sum_le_sum fun π hπ ↦ hterm_ge π hπ
        _ ≤ ∑ π : Fin K → Fin d, ∏ i : Fin d, ∑ m : Fin M, c π i m * ψ i m (η i) :=
            Finset.sum_le_univ_sum_of_nonneg fun π ↦ Finset.prod_nonneg fun i _ ↦
              hc_nn π i (η i) (mem_cubeSet.mp hη_cube i)
    have hcard_eq : (goodParts.card : ℝ) = ∏ k : Fin K, ((d : ℝ) - (a k : ℝ)) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hgc : (goodCoords k).card = d - a k := by dsimp [a]; have h2 := hbad_compl k; omega
      rw [hgc, Nat.cast_sub (ha_lt k).le]
    let S : Finset (Fin K) := Finset.univ.filter fun k ↦ 1 ≤ a k
    let p : ℕ := S.card
    let l : ℕ := ∑ k ∈ S, a k
    have hp_le_K : p ≤ K := (Finset.card_le_univ S).trans_eq (Fintype.card_fin K)
    have ha0 : ∀ k ∉ S, a k = 0 := fun k hk ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk; omega
    have hl_eq : l = ∑ k : Fin K, a k := by
      dsimp [l]; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ 1 ≤ a k) a]
      have hz : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ 1 ≤ a k), a k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk; omega
      rw [hz, add_zero]
    have hl_le : l ≤ d := hl_eq ▸ hbad_sum
    have hprod_split : (∏ k : Fin K, ((d : ℝ) - (a k : ℝ))) =
        (∏ k ∈ S, ((d : ℝ) - (a k : ℝ))) * (d : ℝ) ^ ((K : ℤ) - (p : ℤ)) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
      congr 1
      have hconst : ∏ k ∈ Finset.univ \ S, ((d : ℝ) - (a k : ℝ)) =
          ∏ _ ∈ Finset.univ \ S, (d : ℝ) := Finset.prod_congr rfl fun k hk ↦ by
        rw [ha0 k (Finset.mem_sdiff.mp hk).2, Nat.cast_zero, sub_zero]
      rw [hconst, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, ← zpow_natCast]
      congr 1; dsimp [p]; omega
    have hdm1_le : ((d : ℝ) - 1) * (d : ℝ) ^ ((K : ℤ) - 2) ≤ (d : ℝ) ^ ((K : ℤ) - 1) := by
      have h1 : (d : ℝ) - 1 ≤ d := by linarith
      calc ((d : ℝ) - 1) * (d : ℝ) ^ ((K : ℤ) - 2)
          ≤ (d : ℝ) * (d : ℝ) ^ ((K : ℤ) - 2) :=
            mul_le_mul_of_nonneg_right h1 (zpow_nonneg hd_pos.le _)
        _ = (d : ℝ) ^ ((K : ℤ) - 1) := by
          rw [← zpow_one_add₀ hd_pos.ne']; congr 1; ring
    have hmain : ((d : ℝ) - 1) * (d : ℝ) ^ ((K : ℤ) - 2) ≤ ∏ k : Fin K, ((d : ℝ) - (a k : ℝ)) := by
      rw [hprod_split]
      by_cases hp0 : p = 0
      · have hS0 : S = ∅ := Finset.card_eq_zero.mp hp0
        rw [hS0, Finset.prod_empty, one_mul, hp0, Nat.cast_zero, sub_zero]
        have hexp : (d : ℝ) ^ ((K : ℤ) - 1) ≤ (d : ℝ) ^ (K : ℤ) :=
          zpow_le_zpow_right₀ (by exact_mod_cast (by omega : 1 ≤ d)) (by omega)
        exact hdm1_le.trans hexp
      · by_cases hp1 : p = 1
        · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hp1
          rw [hk₀, Finset.prod_singleton, hp1, Nat.cast_one]
          have hge1 : (1 : ℝ) ≤ (d : ℝ) - (a k₀ : ℝ) := by
            have := ha_lt k₀; exact_mod_cast (by omega : 1 ≤ (d : ℤ) - a k₀)
          calc ((d : ℝ) - 1) * (d : ℝ) ^ ((K : ℤ) - 2)
              ≤ (d : ℝ) ^ ((K : ℤ) - 1) := hdm1_le
            _ = 1 * (d : ℝ) ^ ((K : ℤ) - 1) := (one_mul _).symm
            _ ≤ ((d : ℝ) - (a k₀ : ℝ)) * (d : ℝ) ^ ((K : ℤ) - 1) :=
                mul_le_mul_of_nonneg_right hge1 (zpow_nonneg hd_pos.le _)
        · have hp2 : 2 ≤ p := by omega
          let e : S ≃ Fin p := S.equivFin
          let a' : Fin p → ℕ := fun j ↦ a (e.symm j).1
          have ha' : ∀ j : Fin p, 1 ≤ a' j := fun j ↦
            (Finset.mem_filter.mp (e.symm j).2).2
          have hsum' : ∑ j : Fin p, a' j = l := by
            calc ∑ j : Fin p, a' j = ∑ k : S, a k.1 := Fintype.sum_equiv e.symm a' _ fun _ ↦ rfl
              _ = ∑ k ∈ S, a k := Finset.sum_coe_sort S a
          have hprod' : (∏ j : Fin p, ((d : ℝ) - (a' j : ℝ))) = ∏ k ∈ S, ((d : ℝ) - (a k : ℝ)) := by
            calc ∏ j : Fin p, ((d : ℝ) - (a' j : ℝ)) = ∏ k : S, ((d : ℝ) - (a k.1 : ℝ)) :=
                  Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
              _ = ∏ k ∈ S, ((d : ℝ) - (a k : ℝ)) :=
                  Finset.prod_coe_sort S fun k ↦ (d : ℝ) - (a k : ℝ)
          rw [← hprod']
          by_cases hl_eq_d : l = d
          · exact lem_7 hd hp2 K a' ha' (hl_eq_d ▸ hsum')
          · have hl_pos : 1 ≤ l := by
              have h0 := ha' ⟨0, by omega⟩
              calc 1 ≤ a' ⟨0, by omega⟩ := h0
                _ ≤ ∑ j : Fin p, a' j :=
                    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
                _ = l := hsum'
            have hl_lt : l < d := lt_of_le_of_ne hl_le hl_eq_d
            have hlem6 : ((d : ℝ) - (l : ℝ)) * (d : ℝ) ^ (p - 1) ≤
                ∏ j : Fin p, ((d : ℝ) - (a' j : ℝ)) := by
              have hnat := lem_6 hl_pos hl_lt (by omega : 1 ≤ p) a' ha' hsum'
              have hcast : (((d - l) * d ^ (p - 1) : ℕ) : ℝ) =
                  ((d : ℝ) - (l : ℝ)) * (d : ℝ) ^ (p - 1) := by
                rw [Nat.cast_mul, Nat.cast_sub hl_lt.le, Nat.cast_pow]
              have hcast_r : ((∏ j : Fin p, (d - a' j) : ℕ) : ℝ) =
                  ∏ j : Fin p, ((d : ℝ) - (a' j : ℝ)) := by
                rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
                have haj : a' j ≤ d :=
                  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
                    (hsum'.symm ▸ hl_lt.le)
                rw [Nat.cast_sub haj]
              rw [← hcast, ← hcast_r]; exact_mod_cast hnat
            have hdl_ge1 : (1 : ℝ) ≤ (d : ℝ) - (l : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ (d : ℤ) - l)
            have hpow_eq : (d : ℝ) ^ (p - 1) * (d : ℝ) ^ ((K : ℤ) - (p : ℤ)) =
                (d : ℝ) ^ ((K : ℤ) - 1) := by
              rw [← zpow_natCast, ← zpow_add₀ hd_pos.ne']
              congr 1; omega
            calc ((d : ℝ) - 1) * (d : ℝ) ^ ((K : ℤ) - 2)
                ≤ (d : ℝ) ^ ((K : ℤ) - 1) := hdm1_le
              _ ≤ ((d : ℝ) - (l : ℝ)) * (d : ℝ) ^ ((K : ℤ) - 1) :=
                  le_mul_of_one_le_left (zpow_nonneg hd_pos.le _) hdl_ge1
              _ = (((d : ℝ) - (l : ℝ)) * (d : ℝ) ^ (p - 1)) * (d : ℝ) ^ ((K : ℤ) - (p : ℤ)) := by
                  rw [mul_assoc, hpow_eq]
              _ ≤ (∏ j : Fin p, ((d : ℝ) - (a' j : ℝ))) * (d : ℝ) ^ ((K : ℤ) - (p : ℤ)) :=
                  mul_le_mul_of_nonneg_right hlem6 (zpow_nonneg hd_pos.le _)
    exact hmain.trans (hcard_eq ▸ hpoly_ge)
  · rw [hb_eval (θ k)]
    refine Finset.sum_eq_zero fun π _ ↦ Finset.prod_eq_zero (Finset.mem_univ (π k)) ?_
    rw [hc_zero π (π k) (θ k (π k)) (hsep.coord_mem_Icc hsep_pos.le k (π k))]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩, rfl⟩

/-- Away-from-support dual certificate (`prop:1`) in dimension `d = 1` with `gBar = 1` and
`2 * K + 1 ≤ M`, directly from a continuous `T`-system `ψ 0` on `[0, 1]`. -/
theorem prop_1_d1 {M K : ℕ} {ψ : Fin 1 → Fin M → ℝ → ℝ}
    (hψ : ∀ i, Real.IsTchebychevSystemOn (ψ i) (Set.Icc 0 1)) (hM : 2 * K + 1 ≤ M)
    {θ : Fin K → CubePoint 1} {ε : ℝ} (hε : 0 < ε) (hθ : ∀ k, θ k ∈ cubeInterior 1) :
    ∃ b : TensorSpace 1 M, IsDualCertQ ψ θ ε 1 b := by
  classical
  let T' : Finset ℝ := Finset.univ.image fun k : Fin K ↦ θ k 0
  have hT_Ioo : ∀ t ∈ T', t ∈ Set.Ioo (0 : ℝ) 1 := fun t ht ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    exact mem_cubeInterior.mp (hθ k) 0
  have hT_card : 2 * T'.card + 1 ≤ M := by
    have hc : T'.card ≤ K := Finset.card_image_le.trans (by simp)
    omega
  obtain ⟨c, hc_nn, hc_zero, hc_ge, _⟩ := prop_1_univariate (hψ 0) T' hT_Ioo hT_card hε
  let b : TensorSpace 1 M := tensorProdCoeffs fun _ ↦ c
  have hb_eval : ∀ η : CubePoint 1, tensorPoly ψ b η = ∑ m : Fin M, c m * ψ 0 m (η 0) :=
    fun η ↦ by rw [tensorPoly_tensorProdCoeffs, Fin.prod_univ_one]
  refine ⟨b, isDualCertQ_iff.mpr ⟨zero_lt_one, fun η hη ↦ ?_, fun η hη ↦ ?_, fun k ↦ ?_⟩⟩
  · rw [hb_eval η]; exact hc_nn (η 0) (mem_cubeSet.mp hη 0)
  · rw [hb_eval η]
    refine hc_ge (η 0) (mem_cubeSet.mp hη.1 0) fun t' ht' ↦ ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht'
    by_contra hle; push Not at hle
    apply hη.2; refine mem_supportNeighborhood.mpr ⟨k, mem_atomBox.mpr ⟨hη.1, fun i ↦ ?_⟩⟩
    rw [Fin.eq_zero i]; exact hle.le
  · rw [hb_eval (θ k), hc_zero (θ k 0) (mem_cubeSet.mp (cubeInterior_subset_cubeSet 1 (hθ k)) 0)]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)

/-- Counterexample showing that `prop:1`'s formula `gBar = (d - 1) * d^(K - 2)` vanishes identically
at `d = 1`, violating `0 < gBar` required by `lem:3` and `IsDualCertQ`. -/
theorem prop_1_literal_d1_counterexample {M K : ℕ} (ψ : Fin 1 → Fin M → ℝ → ℝ)
    (θ : Fin K → CubePoint 1) (ε : ℝ) :
    (((1 : ℕ) : ℝ) - 1) * ((1 : ℕ) : ℝ) ^ ((K : ℤ) - 2) = 0 ∧
      ¬ ∃ b : TensorSpace 1 M,
        IsDualCertQ ψ θ ε ((((1 : ℕ) : ℝ) - 1) * ((1 : ℕ) : ℝ) ^ ((K : ℤ) - 2)) b := by
  have hz : (((1 : ℕ) : ℝ) - 1) * ((1 : ℕ) : ℝ) ^ ((K : ℤ) - 2) = 0 := by norm_num
  refine ⟨hz, ?_⟩
  rintro ⟨b, hb⟩
  linarith [(isDualCertQ_iff.mp hb).1]

private lemma sep_counterexample_qA_ge (t : ℝ) :
    stepAway {3 / 8} (1 / 3) t ≤
      (8 * t - 3) ^ 2 * (2 * t - 1) ^ 2 + (8 * t - 3) ^ 2 / 1024 := by
  by_cases h : |t - 3 / 8| ≤ 1 / 3
  · rw [stepAway_eq_zero_of_mem ⟨3 / 8, Finset.mem_singleton_self _, h⟩]
    positivity
  · have hlt : 1 / 3 < |t - 3 / 8| := lt_of_not_ge h
    rw [stepAway_eq_one_of_forall_lt fun t' ht' ↦ (Finset.mem_singleton.mp ht').symm ▸ hlt]
    have hprod : 1 ≤ (8 * t - 3) ^ 2 * (2 * t - 1) ^ 2 := by
      rcases lt_abs.mp hlt with h1 | h1
      · have ha : (8 / 3 : ℝ) < 8 * t - 3 := by linarith
        have hb : (5 / 12 : ℝ) < 2 * t - 1 := by linarith
        have ha_sq : (64 / 9 : ℝ) ≤ (8 * t - 3) ^ 2 := by nlinarith
        have hb_sq : (25 / 144 : ℝ) ≤ (2 * t - 1) ^ 2 := by nlinarith
        nlinarith
      · have ha : (8 / 3 : ℝ) < 3 - 8 * t := by linarith
        have hb : (5 / 12 : ℝ) < 1 - 2 * t := by linarith
        have hsq : (8 * t - 3) ^ 2 * (2 * t - 1) ^ 2 = (3 - 8 * t) ^ 2 * (1 - 2 * t) ^ 2 := by ring
        rw [hsq]
        have ha_sq : (64 / 9 : ℝ) ≤ (3 - 8 * t) ^ 2 := by nlinarith
        have hb_sq : (25 / 144 : ℝ) ≤ (1 - 2 * t) ^ 2 := by nlinarith
        nlinarith
    linarith [show (0 : ℝ) ≤ (8 * t - 3) ^ 2 / 1024 by positivity]

private lemma sep_counterexample_qB_ge (t : ℝ) :
    stepAway {5 / 8} (1 / 3) t ≤
      (8 * t - 5) ^ 2 * (2 * t - 1) ^ 2 + (8 * t - 5) ^ 2 / 1024 := by
  by_cases h : |t - 5 / 8| ≤ 1 / 3
  · rw [stepAway_eq_zero_of_mem ⟨5 / 8, Finset.mem_singleton_self _, h⟩]
    positivity
  · have hlt : 1 / 3 < |t - 5 / 8| := lt_of_not_ge h
    rw [stepAway_eq_one_of_forall_lt fun t' ht' ↦ (Finset.mem_singleton.mp ht').symm ▸ hlt]
    have hprod : 1 ≤ (8 * t - 5) ^ 2 * (2 * t - 1) ^ 2 := by
      rcases lt_abs.mp hlt with h1 | h1
      · have ha : (8 / 3 : ℝ) < 8 * t - 5 := by linarith
        have hb : (5 / 12 : ℝ) < 2 * t - 1 := by linarith
        have ha_sq : (64 / 9 : ℝ) ≤ (8 * t - 5) ^ 2 := by nlinarith
        have hb_sq : (25 / 144 : ℝ) ≤ (2 * t - 1) ^ 2 := by nlinarith
        nlinarith
      · have ha : (8 / 3 : ℝ) < 5 - 8 * t := by linarith
        have hb : (5 / 12 : ℝ) < 1 - 2 * t := by linarith
        have hsq : (8 * t - 5) ^ 2 * (2 * t - 1) ^ 2 = (5 - 8 * t) ^ 2 * (1 - 2 * t) ^ 2 := by ring
        rw [hsq]
        have ha_sq : (64 / 9 : ℝ) ≤ (5 - 8 * t) ^ 2 := by nlinarith
        have hb_sq : (25 / 144 : ℝ) ≤ (1 - 2 * t) ^ 2 := by nlinarith
        nlinarith
    linarith [show (0 : ℝ) ≤ (8 * t - 5) ^ 2 / 1024 by positivity]

private lemma sep_counterexample_qAB_ge (t : ℝ) :
    stepAway {3 / 8, 5 / 8} (1 / 3) t ≤ (1296 / 49) * (t - 3 / 8) ^ 2 * (t - 5 / 8) ^ 2 := by
  by_cases h : ∃ t' ∈ ({3 / 8, 5 / 8} : Finset ℝ), |t - t'| ≤ 1 / 3
  · rw [stepAway_eq_zero_of_mem h]; positivity
  · push Not at h
    rw [stepAway_eq_one_of_forall_lt h]
    have h1 := h (3 / 8) (by simp)
    have h2 := h (5 / 8) (by simp)
    rcases lt_abs.mp h1 with ha | ha <;> rcases lt_abs.mp h2 with hb | hb
    · have hta : (7 / 12 : ℝ) < t - 3 / 8 := by linarith
      have htb : (1 / 3 : ℝ) < t - 5 / 8 := by linarith
      have ha_sq : (49 / 144 : ℝ) ≤ (t - 3 / 8) ^ 2 := by nlinarith
      have hb_sq : (1 / 9 : ℝ) ≤ (t - 5 / 8) ^ 2 := by nlinarith
      have hsq : (49 / 1296 : ℝ) ≤ (t - 3 / 8) ^ 2 * (t - 5 / 8) ^ 2 := by nlinarith
      linarith
    · exfalso; linarith
    · exfalso; linarith
    · have hta : (1 / 3 : ℝ) < 3 / 8 - t := by linarith
      have htb : (7 / 12 : ℝ) < 5 / 8 - t := by linarith
      have ha_sq : (1 / 9 : ℝ) ≤ (3 / 8 - t) ^ 2 := by nlinarith
      have hb_sq : (49 / 144 : ℝ) ≤ (5 / 8 - t) ^ 2 := by nlinarith
      have hsq : (49 / 1296 : ℝ) ≤ (t - 3 / 8) ^ 2 * (t - 5 / 8) ^ 2 := by
        have heq : (t - 3 / 8) ^ 2 * (t - 5 / 8) ^ 2 = (3 / 8 - t) ^ 2 * (5 / 8 - t) ^ 2 := by ring
        rw [heq]; nlinarith
      linarith

/-- Counterexample showing that without `2 * ε < sep`, `prop:1`'s partition construction in `apx:E`
can fail `IsDualCertQ` with `gBar = (d - 1) * d^(K - 2)`: at `d = 3, K = 2, M = 6`, `sep = 1/4`,
`ε = 1/3`, and monomials `t ^ m`, univariate polynomials `q_{π, i}` majorizing `stepAway` and
vanishing precisely on `T_set π i` yield a partition sum `< (3 - 1) * 3^0 = 2` at an exterior
point `η ∈ cubeSet 3 \ supportNeighborhood θ ε`. -/
theorem prop_1_literal_sep_counterexample :
    ∃ (ψ : Fin 3 → Fin 6 → ℝ → ℝ) (θ : Fin 2 → CubePoint 3) (ε sep : ℝ)
      (c : (Fin 2 → Fin 3) → Fin 3 → Fin 6 → ℝ) (η : CubePoint 3),
      (∀ i, Real.IsPosTchebychevSystemOn (ψ i) (Set.Icc 0 1)) ∧
      0 < ε ∧ IsEpsSeparatedTuple θ sep ∧ sep ≤ 2 * ε ∧
      (∀ (π : Fin 2 → Fin 3) (i : Fin 3) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        let T' := (Finset.univ.filter fun k ↦ π k = i).image fun k ↦ θ k i
        stepAway T' ε t ≤ (∑ m : Fin 6, c π i m * ψ i m t) ∧
          ((∑ m : Fin 6, c π i m * ψ i m t) = 0 ↔ t ∈ T')) ∧
      η ∈ cubeSet 3 \ supportNeighborhood θ ε ∧
      tensorPoly ψ (∑ π : Fin 2 → Fin 3, tensorProdCoeffs (c π)) η <
        (((3 : ℕ) : ℝ) - 1) * ((3 : ℕ) : ℝ) ^ ((2 : ℤ) - 2) := by
  let ψ : Fin 3 → Fin 6 → ℝ → ℝ := fun _ m t ↦ t ^ (m : ℕ)
  let θ : Fin 2 → CubePoint 3 := fun k ↦
    if k = 0 then mkCubePoint ![3 / 8, 3 / 8, 3 / 8] else mkCubePoint ![5 / 8, 5 / 8, 5 / 8]
  let ε : ℝ := 1 / 3
  let sep : ℝ := 1 / 4
  let cEmpty : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
  let cA : Fin 6 → ℝ := ![9 + 9 / 1024, -84 - 3 / 64, 292 + 1 / 16, -448, 256, 0]
  let cB : Fin 6 → ℝ := ![25 + 25 / 1024, -180 - 5 / 64, 484 + 1 / 16, -576, 256, 0]
  let cAB : Fin 6 → ℝ := ![18225 / 12544, -1215 / 98, 3807 / 98, -2592 / 49, 1296 / 49, 0]
  let c : (Fin 2 → Fin 3) → Fin 3 → Fin 6 → ℝ := fun π i ↦
    if π 0 = i then (if π 1 = i then cAB else cA) else (if π 1 = i then cB else cEmpty)
  let η : CubePoint 3 := mkCubePoint ![1 / 2, 1 / 2, 1 / 48]
  have hqEmpty : ∀ t : ℝ, (∑ m : Fin 6, cEmpty m * t ^ (m : ℕ)) = 1 := fun t ↦ by
    simp [cEmpty, Fin.sum_univ_six]
  have hqA : ∀ t : ℝ, (∑ m : Fin 6, cA m * t ^ (m : ℕ)) =
      (8 * t - 3) ^ 2 * (2 * t - 1) ^ 2 + (8 * t - 3) ^ 2 / 1024 := fun t ↦ by
    simp [cA, Fin.sum_univ_six]; ring
  have hqB : ∀ t : ℝ, (∑ m : Fin 6, cB m * t ^ (m : ℕ)) =
      (8 * t - 5) ^ 2 * (2 * t - 1) ^ 2 + (8 * t - 5) ^ 2 / 1024 := fun t ↦ by
    simp [cB, Fin.sum_univ_six]; ring
  have hqAB : ∀ t : ℝ, (∑ m : Fin 6, cAB m * t ^ (m : ℕ)) =
      (1296 / 49) * (t - 3 / 8) ^ 2 * (t - 5 / 8) ^ 2 := fun t ↦ by
    simp [cAB, Fin.sum_univ_six]; ring
  have hsep : IsEpsSeparatedTuple θ sep := isEpsSeparatedTuple_iff.mpr
    ⟨fun k i ↦ by fin_cases k <;> fin_cases i <;> simp [θ, sep] <;> norm_num,
      fun k l hkl i ↦ by fin_cases k <;> fin_cases l <;>
        first | exact absurd rfl hkl | (fin_cases i <;> simp [θ, sep] <;> norm_num)⟩
  have hη_mem : η ∈ cubeSet 3 \ supportNeighborhood θ ε := by
    refine ⟨mem_cubeSet.mpr fun i ↦ by fin_cases i <;> simp [η] <;> norm_num, fun hmem ↦ ?_⟩
    obtain ⟨k, hk⟩ := mem_supportNeighborhood.mp hmem
    have h2 := (mem_atomBox.mp hk).2 2
    fin_cases k <;> simp [η, θ, ε] at h2 <;> norm_num at h2
  refine ⟨ψ, θ, ε, sep, c, η, fun _ ↦ Real.isPosTchebychevSystemOn_monomial 6 (Set.Icc 0 1),
    by norm_num [ε], hsep, by norm_num [ε, sep], fun π i t _ ↦ ?_, hη_mem, ?_⟩
  · dsimp only
    by_cases h0 : π 0 = i <;> by_cases h1 : π 1 = i
    · have hT : ((Finset.univ.filter fun k : Fin 2 ↦ π k = i).image fun k ↦ θ k i) =
          {3 / 8, 5 / 8} := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨k, _, rfl⟩; fin_cases k <;> fin_cases i <;> simp [θ]
        · rintro (rfl | rfl)
          · exact ⟨0, h0, by fin_cases i <;> simp [θ]⟩
          · exact ⟨1, h1, by fin_cases i <;> simp [θ]⟩
      rw [hT]; simp only [c, ψ, h0, h1, ↓reduceIte, hqAB]
      refine ⟨sep_counterexample_qAB_ge t, ?_⟩
      simp only [mul_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false, false_or,
        sq_eq_zero_iff, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton]
    · have hT : ((Finset.univ.filter fun k : Fin 2 ↦ π k = i).image fun k ↦ θ k i) =
          {3 / 8} := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨k, hk, rfl⟩; fin_cases k <;> [fin_cases i <;> simp [θ]; exact absurd hk h1]
        · rintro rfl; exact ⟨0, h0, by fin_cases i <;> simp [θ]⟩
      rw [hT]; simp only [c, ψ, h0, h1, ↓reduceIte, hqA]
      refine ⟨sep_counterexample_qA_ge t, ?_⟩
      constructor
      · intro hz
        have hsq : (8 * t - 3) ^ 2 * ((2 * t - 1) ^ 2 + 1 / 1024) = 0 := by linarith
        rw [mul_eq_zero] at hsq
        rcases hsq with ha | hb
        · simp only [sq_eq_zero_iff] at ha; simp; linarith
        · linarith [sq_nonneg (2 * t - 1)]
      · intro ht; rw [Finset.mem_singleton.mp ht]; norm_num
    · have hT : ((Finset.univ.filter fun k : Fin 2 ↦ π k = i).image fun k ↦ θ k i) =
          {5 / 8} := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨k, hk, rfl⟩; fin_cases k <;> [exact absurd hk h0; fin_cases i <;> simp [θ]]
        · rintro rfl; exact ⟨1, h1, by fin_cases i <;> simp [θ]⟩
      rw [hT]; simp only [c, ψ, h0, h1, ↓reduceIte, hqB]
      refine ⟨sep_counterexample_qB_ge t, ?_⟩
      constructor
      · intro hz
        have hsq : (8 * t - 5) ^ 2 * ((2 * t - 1) ^ 2 + 1 / 1024) = 0 := by linarith
        rw [mul_eq_zero] at hsq
        rcases hsq with ha | hb
        · simp only [sq_eq_zero_iff] at ha; simp; linarith
        · linarith [sq_nonneg (2 * t - 1)]
      · intro ht; rw [Finset.mem_singleton.mp ht]; norm_num
    · have hT : ((Finset.univ.filter fun k : Fin 2 ↦ π k = i).image fun k ↦ θ k i) = ∅ := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_exists, not_and]
        intro k hk _; fin_cases k <;> contradiction
      rw [hT]; simp only [c, ψ, h0, h1, ↓reduceIte, hqEmpty]
      exact ⟨stepAway_le_one ∅ ε t, by simp⟩
  · let e : Fin 3 × Fin 3 ≃ (Fin 2 → Fin 3) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun π ↦ (π 0, π 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun π ↦ funext fun k ↦ by fin_cases k <;> rfl }
    have hsum_π : tensorPoly ψ (∑ π : Fin 2 → Fin 3, tensorProdCoeffs (c π)) η =
        ∑ a : Fin 3, ∑ b : Fin 3,
          ∏ i : Fin 3, ∑ m : Fin 6, c ![a, b] i m * (η i) ^ (m : ℕ) := by
      rw [tensorPoly_sum,
        ← Fintype.sum_equiv e (fun p ↦ tensorPoly ψ (tensorProdCoeffs (c ![p.1, p.2])) η)
          (fun π ↦ tensorPoly ψ (tensorProdCoeffs (c π)) η) fun _ ↦ rfl,
        Fintype.sum_prod_type]
      simp_rw [tensorPoly_tensorProdCoeffs]; rfl
    rw [hsum_π]
    simp only [Fin.sum_univ_three, Fin.prod_univ_three, c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, η, mkCubePoint_apply, Fin.isValue]
    simp only [Fin.reduceEq, ↓reduceIte, hqEmpty, hqA, hqB, hqAB]
    norm_num

/-- Concrete non-vacuity witness for `prop_1_repaired` at `d = 2, K = 2, M = 6` using shifted
Gaussians on a uniform grid and strictly disjoint `ε`-boxes (`2ε < sep`). -/
theorem prop_1_nonvacuous_witness :
    ∃ (ψ : Fin 2 → Fin 6 → ℝ → ℝ) (θ : Fin 2 → CubePoint 2) (ε sep : ℝ)
      (b : TensorSpace 2 6),
      (∀ i, Real.IsTchebychevSystemOn (ψ i) (Set.Icc 0 1)) ∧
      2 * 2 + 2 ≤ 6 ∧ 0 < ε ∧ IsEpsSeparatedTuple θ sep ∧ 2 * ε < sep ∧
      IsDualCertQ ψ θ ε ((((2 : ℕ) : ℝ) - 1) * ((2 : ℕ) : ℝ) ^ ((2 : ℤ) - 2)) b := by
  let grid : Fin 2 → Fin 6 → ℝ := fun _ m ↦ (m : ℝ) / 5
  let ψ : Fin 2 → Fin 6 → ℝ → ℝ :=
    shiftedPsf (fun _ x ↦ Real.exp (-1 * x ^ 2)) grid
  let θ : Fin 2 → CubePoint 2 := ![mkCubePoint ![1 / 4, 1 / 4], mkCubePoint ![3 / 4, 3 / 4]]
  let ε : ℝ := 1 / 10
  let sep : ℝ := 1 / 4
  have hψ : ∀ i, Real.IsTchebychevSystemOn (ψ i) (Set.Icc 0 1) := fun i ↦ by
    have hgrid : StrictMono (grid i) := fun j k hjk ↦
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hjk) (by norm_num)
    have hgauss :=
      (Real.isPosTchebychevSystemOn_gaussian zero_lt_one hgrid (Set.Icc 0 1)).isTchebychevSystemOn
    have hψ_eq : ψ i = fun m t ↦ Real.exp (-1 * (t - grid i m) ^ 2) := by
      ext m t; simp only [ψ, shiftedPsf_apply]; congr 1; ring
    rwa [hψ_eq]
  have hsep : IsEpsSeparatedTuple θ sep := isEpsSeparatedTuple_iff.mpr
    ⟨fun k i ↦ by fin_cases k <;> fin_cases i <;> simp [θ, sep] <;> norm_num,
      fun k l hkl i ↦ by fin_cases k <;> fin_cases l <;>
        first | exact absurd rfl hkl | (fin_cases i <;> simp [θ, sep] <;> norm_num)⟩
  obtain ⟨b, hb⟩ := prop_1_repaired (by decide : 2 ≤ 2) hψ (by decide)
    (ε := ε) (sep := sep) (by norm_num [ε]) hsep (by norm_num [ε, sep])
  exact ⟨ψ, θ, ε, sep, b, hψ, by decide, by norm_num [ε], hsep, by norm_num [ε, sep], hb⟩

end AwayFromSupportDualCertificate

end Papers.arxiv_2210_09979
