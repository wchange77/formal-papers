module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyu Li, Xin Sun, Tianwei Hou, Anna Li,
   Yuanwei Liu, Arumugam Nallanathan, "Rate Maximization for Multi-Waveguide PASS: A
   Hierarchical User Scheduling and Joint Optimization Framework", arXiv:2605.29627 (v1),
   https://arxiv.org/abs/2605.29627v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bipartite Assignment Relaxation & Rounding Algorithms

This module formalizes the bipartite user-scheduling relaxation and iterative rounding algorithms
from Section III-B of Li, Sun, Hou, Li, Liu, and Nallanathan (*Rate Maximization for
Multi-Waveguide PASS: A Hierarchical User Scheduling and Joint Optimization Framework*,
`arXiv:2605.29627v1`).

## Main declarations

- `IsBinaryBipartiteAssign`, `IsRelaxedBipartiteAssign`: binary and continuous relaxed bipartite
  assignment feasibility predicates (unit row sums and uniform column sums `T`).
- `IsBinarySlotAssign`, `IsRelaxedSlotAssign`: binary and continuous relaxed in-slot user
  selection feasibility predicates (unit row sums across `T` time slots and slot capacities `M`).
- `isRelaxedBipartiteAssign_of_binary`: every binary assignment is relaxed-feasible.
- `pairingObj`, `pairingObj_relaxation_le`: the linear waveguide-user pairing objective and the
  lower-bound property of its continuous relaxation.
- `canonicalBipartiteAssign`, `isBinaryBipartiteAssign_canonical`,
  `exists_binaryBipartiteAssign_of_mul`: explicit construction and existence of feasible binary
  bipartite assignments whenever `K = T * M` with `0 < M`.
- `zeroResetStep`, `zeroResetCounterexampleW0`, `erratum5_zeroReset_cycle_counterexample`:
  explicit `6 × 3` relaxed-feasible counterexample (`T = 2`) showing that resetting removed entries
  to `0` enters a fixed point after two steps with user `0` unassigned.
- `bipartiteRound`, `isBinaryBipartiteAssign_bipartiteRound`,
  `bipartiteRound_terminates_within_steps`: boolean-masked iterative bipartite rounding and its
  pigeonhole proof of termination within `K * M` steps at an exact feasible binary assignment.
- `waveguidePairingAlg`, `isBinaryBipartiteAssign_waveguidePairingAlg`, `inSlotSelectionAlg`,
  `isBinaryBipartiteAssign_inSlotSelectionAlg`, `isBinarySlotAssign_inSlotSelectionAlg`,
  `bipartiteRound_eq_of_binary`, `inSlotSelectionAlg_eq_of_binary`: instantiations and binary
  fixed-point properties for waveguide-user pairing and in-slot user selection.

## Source correspondence (`arXiv:2605.29627v1`)

- Constraints `C4`, `C5a`, `C5b` in eq. `(27)` and `C4'`, `C5a'`, `C5b'` in eq. `(29)`:
  `IsBinaryBipartiteAssign` and `IsRelaxedBipartiteAssign`.
- Constraints `C4`, `C6a`, `C6b` in eq. `(27)` and `\overline{C4}`, `C6a'`, `C6b'` in eq. `(34)`:
  `IsBinarySlotAssign` and `IsRelaxedSlotAssign`.
- Problem `(28)`–`(30)`: `pairingObj` and `pairingObj_relaxation_le`.
- Algorithm 1: `waveguidePairingAlg`.
- Algorithm 2: `inSlotSelectionAlg`.

## Formalization Notes

In Algorithms 1 and 2 of `arXiv:2605.29627v1`, when an overloaded column removes excess users by
resetting both `δ_{k,m} := 0` and `δ'_{k,m} := 0`, unvisited zero entries in `δ'` are
indistinguishable from removed entries. On the `6 × 3` relaxed-feasible matrix
`zeroResetCounterexampleW0` (with `T = 2` and first row `(1/2, 1/2, 0)`), the zero-reset loop
reaches a fixed point after two iterations with user `0` unassigned (`∑ m, δ 0 m = 0 ≠ 1`), as
proved in `erratum5_zeroReset_cycle_counterexample`. Tracking removed `(user, column)` pairs via
an explicit boolean mask (`bipartiteRound`) resolves this issue and guarantees termination in at
most `K * M` iterations at a feasible binary assignment (`isBinaryBipartiteAssign_bipartiteRound`).
-/

@[expose] public section

namespace Papers.arxiv_2605_29627

/-! ### Feasibility Predicates & Continuous Relaxation -/

/-- Binary bipartite assignment feasibility predicate: every entry lies in `{0, 1}`, every row
sums to `1`, and every column sums to `T`. -/
def IsBinaryBipartiteAssign (K M T : ℕ) (δ : Fin K → Fin M → ℝ) : Prop :=
  (∀ k m, δ k m = 0 ∨ δ k m = 1) ∧ (∀ k, ∑ m, δ k m = 1) ∧ (∀ m, ∑ k, δ k m = T)

/-- Definitional characterization of `IsBinaryBipartiteAssign`. -/
theorem isBinaryBipartiteAssign_def (K M T : ℕ) (δ : Fin K → Fin M → ℝ) :
    IsBinaryBipartiteAssign K M T δ ↔
      (∀ k m, δ k m = 0 ∨ δ k m = 1) ∧ (∀ k, ∑ m, δ k m = 1) ∧ (∀ m, ∑ k, δ k m = T) :=
  Iff.rfl

/-- Continuous relaxed bipartite assignment feasibility predicate: every entry lies in `[0, 1]`,
every row sums to `1`, and every column sums to `T`. -/
def IsRelaxedBipartiteAssign (K M T : ℕ) (δ' : Fin K → Fin M → ℝ) : Prop :=
  (∀ k m, 0 ≤ δ' k m ∧ δ' k m ≤ 1) ∧ (∀ k, ∑ m, δ' k m = 1) ∧ (∀ m, ∑ k, δ' k m = T)

/-- Definitional characterization of `IsRelaxedBipartiteAssign`. -/
theorem isRelaxedBipartiteAssign_def (K M T : ℕ) (δ' : Fin K → Fin M → ℝ) :
    IsRelaxedBipartiteAssign K M T δ' ↔
      (∀ k m, 0 ≤ δ' k m ∧ δ' k m ≤ 1) ∧ (∀ k, ∑ m, δ' k m = 1) ∧ (∀ m, ∑ k, δ' k m = T) :=
  Iff.rfl

/-- Binary in-slot user selection feasibility predicate: every entry lies in `{0, 1}`, each of
the `T` time slots serves `M` users, and each of the `K` users occupies `1` time slot. -/
def IsBinarySlotAssign (K M T : ℕ) (δ : Fin K → Fin T → ℝ) : Prop :=
  (∀ k t, δ k t = 0 ∨ δ k t = 1) ∧ (∀ t, ∑ k, δ k t = M) ∧ (∀ k, ∑ t, δ k t = 1)

/-- Equivalence between binary in-slot user selection feasibility and `IsBinaryBipartiteAssign`
with transposed column/capacity roles. -/
@[simp, grind =]
theorem isBinarySlotAssign_iff_bipartite (K M T : ℕ) (δ : Fin K → Fin T → ℝ) :
    IsBinarySlotAssign K M T δ ↔ IsBinaryBipartiteAssign K T M δ := by
  simp only [IsBinarySlotAssign, IsBinaryBipartiteAssign]; tauto

/-- Continuous relaxed in-slot user selection feasibility predicate: every entry lies in
`[0, 1]`, each of the `T` time slots has total weight `M`, and each user has total weight `1`. -/
def IsRelaxedSlotAssign (K M T : ℕ) (δ' : Fin K → Fin T → ℝ) : Prop :=
  (∀ k t, 0 ≤ δ' k t ∧ δ' k t ≤ 1) ∧ (∀ t, ∑ k, δ' k t = M) ∧ (∀ k, ∑ t, δ' k t = 1)

/-- Equivalence between continuous relaxed in-slot user selection feasibility and
`IsRelaxedBipartiteAssign` with transposed column/capacity roles. -/
@[simp, grind =]
theorem isRelaxedSlotAssign_iff_bipartite (K M T : ℕ) (δ' : Fin K → Fin T → ℝ) :
    IsRelaxedSlotAssign K M T δ' ↔ IsRelaxedBipartiteAssign K T M δ' := by
  simp only [IsRelaxedSlotAssign, IsRelaxedBipartiteAssign]; tauto

/-- Every binary bipartite assignment satisfies the continuous relaxed bipartite assignment
constraints. -/
theorem isRelaxedBipartiteAssign_of_binary {K M T : ℕ} {δ : Fin K → Fin M → ℝ}
    (hδ : IsBinaryBipartiteAssign K M T δ) : IsRelaxedBipartiteAssign K M T δ := by
  refine ⟨fun k m => ?_, hδ.2.1, hδ.2.2⟩
  rcases hδ.1 k m with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num

/-- Linear waveguide-user pairing objective `∑ k, ∑ m, δ k m * dSq k m`. -/
def pairingObj {K M : ℕ} (dSq δ : Fin K → Fin M → ℝ) : ℝ :=
  ∑ k, ∑ m, δ k m * dSq k m

/-- Evaluation lemma for `pairingObj`. -/
@[simp, grind =]
theorem pairingObj_apply {K M : ℕ} (dSq δ : Fin K → Fin M → ℝ) :
    pairingObj dSq δ = ∑ k, ∑ m, δ k m * dSq k m := rfl

/-- Any minimizer `δ'` of `pairingObj dSq` over continuous relaxed bipartite assignments achieves an
objective value no larger than any feasible binary bipartite assignment `δ`. -/
theorem pairingObj_relaxation_le {K M T : ℕ} (dSq : Fin K → Fin M → ℝ)
    {δ' : Fin K → Fin M → ℝ}
    (hmin : ∀ η, IsRelaxedBipartiteAssign K M T η → pairingObj dSq δ' ≤ pairingObj dSq η)
    {δ : Fin K → Fin M → ℝ} (hδ : IsBinaryBipartiteAssign K M T δ) :
    pairingObj dSq δ' ≤ pairingObj dSq δ :=
  hmin δ (isRelaxedBipartiteAssign_of_binary hδ)

/-- Canonical explicit binary bipartite assignment for `T * M` users and `M` columns, assigning
user `k` to column `k % M`. -/
def canonicalBipartiteAssign (T M : ℕ) (k : Fin (T * M)) (m : Fin M) : ℝ :=
  if k.val % M = m.val then 1 else 0

/-- Entrywise evaluation of `canonicalBipartiteAssign`. -/
@[simp, grind =]
theorem canonicalBipartiteAssign_apply (T M : ℕ) (k : Fin (T * M)) (m : Fin M) :
    canonicalBipartiteAssign T M k m = if k.val % M = m.val then 1 else 0 := rfl

private def mulFinEquiv (T M : ℕ) (hM : 0 < M) : Fin T × Fin M ≃ Fin (T * M) where
  toFun p :=
    ⟨p.1.val * M + p.2.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _)
      ((by ring : p.1.val * M + M = (p.1.val + 1) * M) ▸ Nat.mul_le_mul_right M p.1.isLt)⟩
  invFun k :=
    (⟨k.val / M, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (mul_comm T M))⟩,
     ⟨k.val % M, Nat.mod_lt k.val hM⟩)
  left_inv p := by
    ext
    · simp only; rw [mul_comm p.1.val M, Nat.mul_add_div hM, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · simp only; rw [mul_comm p.1.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by ext; exact Nat.div_add_mod' k.val M

/-- Whenever `0 < M`, `canonicalBipartiteAssign T M` is a feasible binary bipartite assignment for
`T * M` users and `M` columns with column sums equal to `T`. -/
theorem isBinaryBipartiteAssign_canonical (T M : ℕ) (hM : 0 < M) :
    IsBinaryBipartiteAssign (T * M) M T (canonicalBipartiteAssign T M) := by
  refine ⟨fun k m => by simp only [canonicalBipartiteAssign_apply]; split_ifs <;> simp, ?_, ?_⟩
  · intro k
    let m₀ : Fin M := ⟨k.val % M, Nat.mod_lt k.val hM⟩
    have hcongr : ∀ m : Fin M,
        canonicalBipartiteAssign T M k m = if m = m₀ then (1 : ℝ) else 0 := by
      intro m; simp only [canonicalBipartiteAssign_apply, Fin.ext_iff, m₀]
      split_ifs with h1 h2 h2
      · rfl
      · exact False.elim (h2 h1.symm)
      · exact False.elim (h1 h2.symm)
      · rfl
    simp_rw [hcongr]; simp
  · intro m
    have heq :
        (∑ k : Fin (T * M), canonicalBipartiteAssign T M k m) =
          ∑ p : Fin T × Fin M, if p.2 = m then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv (mulFinEquiv T M hM).symm _ _ (fun k => ?_)
      simp [canonicalBipartiteAssign_apply, mulFinEquiv, Fin.ext_iff]
    rw [heq, Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl (fun _ _ => Fintype.sum_ite_eq' m (fun _ => (1 : ℝ))),
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

/-- Existence of a feasible binary bipartite assignment whenever `K = T * M` and `0 < M`. -/
theorem exists_binaryBipartiteAssign_of_mul {K M T : ℕ} (hK : K = T * M) (hM : 0 < M) :
    ∃ δ : Fin K → Fin M → ℝ, IsBinaryBipartiteAssign K M T δ := by
  subst hK; exact ⟨canonicalBipartiteAssign T M, isBinaryBipartiteAssign_canonical T M hM⟩

/-! ### Strict Total Order Rank & Column Selection Primitives -/

/-- Number of elements in `s` strictly preceding `x` under relation `r`. -/
def orderRank {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (s : Finset α) (x : α) : ℕ :=
  (s.filter (fun y => r y x)).card

private lemma orderRank_congr_dec {α : Type*} (r : α → α → Prop)
    (d₁ d₂ : DecidableRel r) (s : Finset α) (x : α) :
    @orderRank α r d₁ s x = @orderRank α r d₂ s x := by
  simp only [orderRank]
  congr 1; ext y; simp only [Finset.mem_filter]

private lemma orderRank_lt_of_rel {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (hirrefl : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    {s : Finset α} {x y : α} (hx : x ∈ s) (hxy : r x y) :
    orderRank r s x < orderRank r s y := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, fun h => hirrefl x (Finset.mem_filter.mp h).2⟩)
  intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, htrans z x y hz.2 hxy⟩

private lemma orderRank_injOn {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (hirrefl : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (htrich : ∀ a b, r a b ∨ a = b ∨ r b a) (s : Finset α) :
    Set.InjOn (orderRank r s) ↑s := by
  intro x hx y hy hxy
  rcases htrich x y with hlt | rfl | hgt
  · exact False.elim (Nat.lt_irrefl _ (hxy ▸ orderRank_lt_of_rel r hirrefl htrans hx hlt))
  · rfl
  · exact False.elim (Nat.lt_irrefl _ (hxy ▸ orderRank_lt_of_rel r hirrefl htrans hy hgt))

private lemma orderRank_lt_card {α : Type*} (r : α → α → Prop)
    [DecidableRel r] (hirrefl : ∀ a, ¬ r a a) {s : Finset α} {x : α} (hx : x ∈ s) :
    orderRank r s x < s.card := by
  classical
  have hle : orderRank r s x ≤ (s.erase x).card := Finset.card_le_card fun y hy => by
    rw [Finset.mem_filter] at hy
    exact Finset.mem_erase.mpr ⟨fun h => hirrefl y (h ▸ hy.2), hy.1⟩
  rw [Finset.card_erase_of_mem hx] at hle
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

private lemma card_filter_orderRank_lt {α : Type*} (r : α → α → Prop)
    [DecidableRel r] (hirrefl : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (htrich : ∀ a b, r a b ∨ a = b ∨ r b a) (s : Finset α) (T : ℕ) :
    (s.filter (fun x => orderRank r s x < T)).card = min s.card T := by
  classical
  have hinj := orderRank_injOn r hirrefl htrans htrich s
  have himg_eq : s.image (orderRank r s) = Finset.range s.card := by
    refine Finset.eq_of_subset_of_card_le (fun n hn => ?_)
      (by rw [Finset.card_image_of_injOn hinj, Finset.card_range])
    rw [Finset.mem_image] at hn; rcases hn with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (orderRank_lt_card r hirrefl hx)
  have hfilt_img :
      (s.filter (fun x => orderRank r s x < T)).image (orderRank r s) =
        Finset.range (min s.card T) := by
    ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Nat.lt_min]
    refine ⟨by rintro ⟨x, ⟨hx, hlt⟩, rfl⟩; exact ⟨orderRank_lt_card r hirrefl hx, hlt⟩, ?_⟩
    rintro ⟨hn1, hn2⟩
    have hn_mem : n ∈ s.image (orderRank r s) := himg_eq ▸ Finset.mem_range.mpr hn1
    rw [Finset.mem_image] at hn_mem; rcases hn_mem with ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx, hn2⟩, rfl⟩
  rw [← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ s)), hfilt_img,
    Finset.card_range]

private lemma exists_min_of_strictTotalOrder {α : Type*} (r : α → α → Prop)
    (hirrefl : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (htrich : ∀ a b, r a b ∨ a = b ∨ r b a) (s : Finset α) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, x ≠ m → r m x := by
  classical
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image s (orderRank r s) hs
  refine ⟨m, hm, fun x hx hne => ?_⟩
  rcases htrich m x with hmx | rfl | hxm
  · exact hmx
  · exact False.elim (hne rfl)
  · have hlt := orderRank_lt_of_rel r hirrefl htrans hx hxm; have hle := hmin x hx; omega

/-- Strict preference relation on columns for a single user: non-eliminated columns precede
eliminated ones, and ties in elimination status are broken by larger weight `w m` and then
smaller column index `m.val`. -/
def colBetter {M : ℕ} (w : Fin M → ℝ) (elimRow : Fin M → Bool) (a b : Fin M) : Prop :=
  (elimRow a = false ∧ elimRow b = true) ∨
    (elimRow a = elimRow b ∧ (w b < w a ∨ (w a = w b ∧ a.val < b.val)))

private lemma colBetter_irrefl {M : ℕ} (w : Fin M → ℝ) (elimRow : Fin M → Bool) (a : Fin M) :
    ¬ colBetter w elimRow a a := by
  rintro (⟨h1, h2⟩ | ⟨_, hlt | ⟨_, hnat⟩⟩)
  · rw [h1] at h2; exact Bool.noConfusion h2
  · exact lt_irrefl _ hlt
  · exact Nat.lt_irrefl _ hnat

private lemma colBetter_trans {M : ℕ} (w : Fin M → ℝ) (elimRow : Fin M → Bool)
    {a b c : Fin M} (hab : colBetter w elimRow a b) (hbc : colBetter w elimRow b c) :
    colBetter w elimRow a c := by
  rcases hab with ⟨ha, hb⟩ | ⟨hab_eq, hab_w⟩
  · rcases hbc with ⟨hb', _⟩ | ⟨hbc_eq, _⟩
    · rw [hb] at hb'; exact Bool.noConfusion hb'
    · exact Or.inl ⟨ha, hbc_eq ▸ hb⟩
  · rcases hbc with ⟨hb, hc⟩ | ⟨hbc_eq, hbc_w⟩
    · exact Or.inl ⟨hab_eq ▸ hb, hc⟩
    · refine Or.inr ⟨hab_eq.trans hbc_eq, ?_⟩
      rcases hab_w with hba | ⟨hba_eq, hba_nat⟩ <;> rcases hbc_w with hcb | ⟨hcb_eq, hcb_nat⟩
      · exact Or.inl (lt_trans hcb hba)
      · exact Or.inl (hcb_eq ▸ hba)
      · exact Or.inl (hba_eq ▸ hcb)
      · exact Or.inr ⟨hba_eq.trans hcb_eq, Nat.lt_trans hba_nat hcb_nat⟩

private lemma colBetter_trich {M : ℕ} (w : Fin M → ℝ) (elimRow : Fin M → Bool) (a b : Fin M) :
    colBetter w elimRow a b ∨ a = b ∨ colBetter w elimRow b a := by
  cases ha : elimRow a <;> cases hb : elimRow b
  case false.true => exact Or.inl (Or.inl ⟨ha, hb⟩)
  case true.false => exact Or.inr (Or.inr (Or.inl ⟨hb, ha⟩))
  all_goals
    rcases lt_trichotomy (w a) (w b) with hlt | heq | hgt
    · exact Or.inr (Or.inr (Or.inr ⟨hb.trans ha.symm, Or.inl hlt⟩))
    · rcases Nat.lt_trichotomy a.val b.val with hnat | hnateq | hnatgt
      · exact Or.inl (Or.inr ⟨ha.trans hb.symm, Or.inr ⟨heq, hnat⟩⟩)
      · exact Or.inr (Or.inl (Fin.ext hnateq))
      · exact Or.inr (Or.inr (Or.inr ⟨hb.trans ha.symm, Or.inr ⟨heq.symm, hnatgt⟩⟩))
    · exact Or.inl (Or.inr ⟨ha.trans hb.symm, Or.inl hgt⟩)

/-- Strict priority order on users for column `m`: larger weight `W k m` precedes smaller
weight, breaking ties by smaller user index `k.val`. -/
def userBetter {K M : ℕ} (W : Fin K → Fin M → ℝ) (m : Fin M) (j k : Fin K) : Prop :=
  W k m < W j m ∨ (W j m = W k m ∧ j.val < k.val)

private lemma userBetter_irrefl {K M : ℕ} (W : Fin K → Fin M → ℝ) (m : Fin M) (j : Fin K) :
    ¬ userBetter W m j j := by
  rintro (hlt | ⟨_, hnat⟩); exacts [lt_irrefl _ hlt, Nat.lt_irrefl _ hnat]

private lemma userBetter_trans {K M : ℕ} (W : Fin K → Fin M → ℝ) (m : Fin M)
    {a b c : Fin K} (hab : userBetter W m a b) (hbc : userBetter W m b c) :
    userBetter W m a c := by
  rcases hab with hba | ⟨hba_eq, hba_nat⟩ <;> rcases hbc with hcb | ⟨hcb_eq, hcb_nat⟩
  · exact Or.inl (lt_trans hcb hba)
  · exact Or.inl (hcb_eq ▸ hba)
  · exact Or.inl (hba_eq ▸ hcb)
  · exact Or.inr ⟨hba_eq.trans hcb_eq, Nat.lt_trans hba_nat hcb_nat⟩

private lemma userBetter_trich {K M : ℕ} (W : Fin K → Fin M → ℝ) (m : Fin M) (a b : Fin K) :
    userBetter W m a b ∨ a = b ∨ userBetter W m b a := by
  rcases lt_trichotomy (W a m) (W b m) with hlt | heq | hgt
  · exact Or.inr (Or.inr (Or.inl hlt))
  · rcases Nat.lt_trichotomy a.val b.val with hnat | hnateq | hnatgt
    · exact Or.inl (Or.inr ⟨heq, hnat⟩)
    · exact Or.inr (Or.inl (Fin.ext hnateq))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hnatgt⟩))
  · exact Or.inl (Or.inl hgt)

/-- Column selection rule for a single user: among non-eliminated columns (`elimRow m = false`),
picks the column maximizing `w m`, breaking ties by smallest column index. -/
@[no_expose] noncomputable def bipartiteBestCol {M : ℕ} (hM : 0 < M) (w : Fin M → ℝ)
    (elimRow : Fin M → Bool) : Fin M :=
  Classical.choose
    (exists_min_of_strictTotalOrder (colBetter w elimRow)
      (colBetter_irrefl w elimRow) (fun _ _ _ => colBetter_trans w elimRow)
      (colBetter_trich w elimRow) Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩)

private lemma bipartiteBestCol_spec {M : ℕ} (hM : 0 < M) (w : Fin M → ℝ)
    (elimRow : Fin M → Bool) :
    ∀ m : Fin M, m ≠ bipartiteBestCol hM w elimRow →
      colBetter w elimRow (bipartiteBestCol hM w elimRow) m := fun m hm =>
  (Classical.choose_spec (exists_min_of_strictTotalOrder (colBetter w elimRow)
    (colBetter_irrefl w elimRow) (fun _ _ _ => colBetter_trans w elimRow)
    (colBetter_trich w elimRow) Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩)).2
    m (Finset.mem_univ m) hm

private lemma bipartiteBestCol_eq_iff {M : ℕ} (hM : 0 < M) (w : Fin M → ℝ)
    (elimRow : Fin M → Bool) (m₀ : Fin M) :
    bipartiteBestCol hM w elimRow = m₀ ↔
      ∀ m : Fin M, m ≠ m₀ → colBetter w elimRow m₀ m := by
  refine ⟨fun h => h ▸ bipartiteBestCol_spec hM w elimRow, fun h => ?_⟩
  by_contra hne
  exact colBetter_irrefl w elimRow _ (colBetter_trans w elimRow
    (bipartiteBestCol_spec hM w elimRow m₀ (Ne.symm hne)) (h _ hne))

private lemma elim_bipartiteBestCol_eq_false {M : ℕ} (hM : 0 < M) (w : Fin M → ℝ)
    (elimRow : Fin M → Bool) (havail : ∃ m₀, elimRow m₀ = false) :
    elimRow (bipartiteBestCol hM w elimRow) = false := by
  obtain ⟨m₀, hm₀⟩ := havail
  by_contra htrue
  have htrue' : elimRow (bipartiteBestCol hM w elimRow) = true := Bool.eq_true_of_not_eq_false htrue
  have hne : m₀ ≠ bipartiteBestCol hM w elimRow := by
    rintro rfl; rw [hm₀] at htrue'; exact Bool.noConfusion htrue'
  rcases bipartiteBestCol_spec hM w elimRow m₀ hne with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [htrue'] at h1; exact Bool.noConfusion h1
  · rw [htrue', hm₀] at h1; exact Bool.noConfusion h1

private lemma bipartiteBestCol_eq_of_le {M : ℕ} (hM : 0 < M) (w : Fin M → ℝ)
    {elim₁ elim₂ : Fin M → Bool} (hle : ∀ m, elim₁ m = true → elim₂ m = true)
    (hkeep : elim₂ (bipartiteBestCol hM w elim₁) = false) :
    bipartiteBestCol hM w elim₂ = bipartiteBestCol hM w elim₁ := by
  set m₁ := bipartiteBestCol hM w elim₁
  have hm₁_false : elim₁ m₁ = false := by
    by_contra hne
    have h1 := hle m₁ (Bool.eq_true_of_not_eq_false hne)
    rw [hkeep] at h1; exact Bool.noConfusion h1
  refine (bipartiteBestCol_eq_iff hM w elim₂ m₁).mpr fun m hm => ?_
  rcases bipartiteBestCol_spec hM w elim₁ m hm with ⟨_, hm_true⟩ | ⟨heq₁, hw⟩
  · exact Or.inl ⟨hkeep, hle m hm_true⟩
  · have hm_false : elim₁ m = false := heq₁ ▸ hm₁_false
    cases hm₂ : elim₂ m
    · exact Or.inr ⟨hkeep.trans hm₂.symm, hw⟩
    · exact Or.inl ⟨hkeep, hm₂⟩

/-! ### Zero-Reset Cycle Counterexample -/

/-- Explicit `6 × 3` relaxed-feasible assignment matrix (`T = 2`) with first row
`(1/2, 1/2, 0)` on which resetting removed entries to `0` enters a fixed point after two steps
with user `0` unassigned. -/
noncomputable def zeroResetCounterexampleW0 : Fin 6 → Fin 3 → ℝ :=
  Matrix.of fun k m =>
    match k.val, m.val with
    | 0, 0 | 0, 1 => 1 / 2
    | 1, 0 | 2, 0 => 3 / 4
    | 3, 1 | 4, 1 => 3 / 4
    | 1, 2 | 2, 2 | 3, 2 | 4, 2 => 1 / 4
    | 5, 2 => 1
    | _, _ => 0

/-- Entrywise evaluation of `zeroResetCounterexampleW0`. -/
@[simp, grind =]
theorem zeroResetCounterexampleW0_apply (k : Fin 6) (m : Fin 3) :
    zeroResetCounterexampleW0 k m =
      match k.val, m.val with
      | 0, 0 | 0, 1 => 1 / 2
      | 1, 0 | 2, 0 => 3 / 4
      | 3, 1 | 4, 1 => 3 / 4
      | 1, 2 | 2, 2 | 3, 2 | 4, 2 => 1 / 4
      | 5, 2 => 1
      | _, _ => 0 := rfl

/-- Single iteration of the zero-reset rounding loop: each user `k` selects the column maximizing
`W k m` (breaking ties by smallest index) and sets `δ k m* = 1`, after which each column `m`
exceeding capacity `T` removes its lowest-priority paired users by resetting both `δ k m` and
`W k m` to `0`. -/
noncomputable def zeroResetStep {K M : ℕ} (T : ℕ)
    (state : (Fin K → Fin M → ℝ) × (Fin K → Fin M → ℝ)) :
    (Fin K → Fin M → ℝ) × (Fin K → Fin M → ℝ) := by
  classical
  exact if hM : 0 < M then
    let mStar : Fin K → Fin M := fun k => bipartiteBestCol hM (state.1 k) (fun _ => false)
    let δMid : Fin K → Fin M → ℝ := fun k m => if m = mStar k then 1 else state.2 k m
    let paired : Fin M → Finset (Fin K) := fun m => Finset.univ.filter (fun k => δMid k m = 1)
    let isRemoved : Fin K → Fin M → Prop := fun k m =>
      (paired m).card > T ∧ k ∈ paired m ∧ ¬ (orderRank (userBetter state.1 m) (paired m) k < T)
    (fun k m => if isRemoved k m then 0 else state.1 k m,
     fun k m => if isRemoved k m then 0 else δMid k m)
  else state

private lemma isRelaxed_zeroResetCounterexampleW0 :
    IsRelaxedBipartiteAssign 6 3 2 zeroResetCounterexampleW0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k m
    fin_cases k <;> fin_cases m <;> simp only [zeroResetCounterexampleW0_apply] <;> norm_num
  · intro k
    fin_cases k <;> simp only [Fin.sum_univ_three, zeroResetCounterexampleW0_apply] <;> norm_num
  · intro m
    fin_cases m <;> simp only [Fin.sum_univ_six, zeroResetCounterexampleW0_apply] <;> norm_num

private noncomputable def zeroResetW1 : Fin 6 → Fin 3 → ℝ :=
  fun k m => if k = 0 ∧ m = 0 then 0 else zeroResetCounterexampleW0 k m

private noncomputable def zeroResetW2 : Fin 6 → Fin 3 → ℝ :=
  fun k m => if k = 0 ∧ (m = 0 ∨ m = 1) then 0 else zeroResetCounterexampleW0 k m

private noncomputable def zeroResetDelta1 : Fin 6 → Fin 3 → ℝ :=
  fun k m =>
    if (k = 1 ∧ m = 0) ∨ (k = 2 ∧ m = 0) ∨ (k = 3 ∧ m = 1) ∨ (k = 4 ∧ m = 1) ∨
        (k = 5 ∧ m = 2) then 1 else 0

private lemma bestCol_W0_eq :
    ∀ k : Fin 6, bipartiteBestCol (by decide : 0 < 3) (zeroResetCounterexampleW0 k)
      (fun _ => false) =
      match k.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 2 := fun k =>
  (bipartiteBestCol_eq_iff (by decide : 0 < 3) _ (fun _ => false) _).mpr fun m hm => by
    fin_cases k <;> fin_cases m <;> simp at hm ⊢ <;>
      simp only [colBetter, zeroResetCounterexampleW0_apply] <;> norm_num

private lemma bestCol_W1_eq :
    ∀ k : Fin 6, bipartiteBestCol (by decide : 0 < 3) (zeroResetW1 k) (fun _ => false) =
      match k.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 2 := fun k =>
  (bipartiteBestCol_eq_iff (by decide : 0 < 3) _ (fun _ => false) _).mpr fun m hm => by
    fin_cases k <;> fin_cases m <;> simp at hm ⊢ <;>
      simp only [colBetter, zeroResetW1, zeroResetCounterexampleW0_apply] <;> norm_num

private lemma bestCol_W2_eq :
    ∀ k : Fin 6, bipartiteBestCol (by decide : 0 < 3) (zeroResetW2 k) (fun _ => false) =
      match k.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 2 := fun k =>
  (bipartiteBestCol_eq_iff (by decide : 0 < 3) _ (fun _ => false) _).mpr fun m hm => by
    fin_cases k <;> fin_cases m <;> simp at hm ⊢ <;>
      simp only [colBetter, zeroResetW2, zeroResetCounterexampleW0_apply] <;> norm_num

private lemma ite_eq_of_iff {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : α) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases hP : P
  · have hQ : Q := h.mp hP; simp [hP, hQ]
  · have hQ : ¬ Q := fun hq => hP (h.mpr hq); simp [hP, hQ]

private lemma zeroResetStep_eq_of_spec {K M : ℕ} (hM : 0 < M) (T : ℕ)
    (W δ : Fin K → Fin M → ℝ) (mStar : Fin K → Fin M)
    (hmStar : ∀ k, bipartiteBestCol hM (W k) (fun _ => false) = mStar k)
    (remPred : Fin K → Fin M → Bool)
    (hrem : ∀ k m,
      ((Finset.univ.filter (fun k' =>
          (if m = mStar k' then (1 : ℝ) else δ k' m) = 1)).card > T ∧
        k ∈ Finset.univ.filter (fun k' =>
          (if m = mStar k' then (1 : ℝ) else δ k' m) = 1) ∧
        ¬ (@orderRank _ (userBetter W m) (Classical.decRel _)
          (Finset.univ.filter (fun k' =>
            (if m = mStar k' then (1 : ℝ) else δ k' m) = 1)) k < T)) ↔
        remPred k m = true) :
    zeroResetStep T (W, δ) =
      (fun k m => if remPred k m = true then 0 else W k m,
       fun k m => if remPred k m = true then 0 else
         if m = mStar k then 1 else δ k m) := by
  classical
  simp only [zeroResetStep, dite_eq_left hM]; simp_rw [hmStar]
  have hcond : ∀ k m,
      ((Finset.univ.filter (fun k' =>
          (if m = mStar k' then (1 : ℝ) else δ k' m) = 1)).card > T ∧
        k ∈ Finset.univ.filter (fun k' =>
          (if m = mStar k' then (1 : ℝ) else δ k' m) = 1) ∧
        ¬ (orderRank (userBetter W m)
          (Finset.univ.filter (fun k' =>
            (if m = mStar k' then (1 : ℝ) else δ k' m) = 1)) k < T)) ↔
        remPred k m = true := fun k m => by convert hrem k m using 3
  ext k m
  · exact ite_eq_of_iff (hcond k m) 0 (W k m)
  · exact ite_eq_of_iff (hcond k m) 0 (if m = mStar k then 1 else δ k m)

private lemma orderRank_fin6_eq (W : Fin 6 → Fin 3 → ℝ) (m : Fin 3)
    (s t : Finset (Fin 6)) (k : Fin 6) (r : ℕ)
    (h : ∀ j : Fin 6, (j ∈ s ∧ userBetter W m j k) ↔ j ∈ t) (hr : t.card = r) :
    @orderRank _ (userBetter W m) (Classical.decRel _) s k = r := by
  classical
  have hfilt : s.filter (fun j => userBetter W m j k) = t := by
    ext j; simpa only [Finset.mem_filter] using h j
  rw [← hr, ← hfilt, orderRank]

private lemma zeroResetStep2_fin6 (W δ w1 d1 : Fin 6 → Fin 3 → ℝ) (mStar : Fin 6 → Fin 3)
    (hmStar : ∀ k, bipartiteBestCol (by decide : 0 < 3) (W k) (fun _ => false) = mStar k)
    (pairedTarget : Fin 3 → Finset (Fin 6))
    (hp : ∀ m : Fin 3, ∀ k : Fin 6,
      (if m = mStar k then (1 : ℝ) else δ k m) = 1 ↔ k ∈ pairedTarget m)
    (remPred : Fin 6 → Fin 3 → Bool)
    (hrem : ∀ m : Fin 3, ∀ k : Fin 6,
      ((pairedTarget m).card > 2 ∧ k ∈ pairedTarget m ∧
        ¬ (@orderRank _ (userBetter W m) (Classical.decRel _) (pairedTarget m) k < 2)) ↔
        remPred k m = true)
    (hw : ∀ k : Fin 6, ∀ m : Fin 3, (if remPred k m = true then 0 else W k m) = w1 k m)
    (hd : ∀ k : Fin 6, ∀ m : Fin 3,
      (if remPred k m = true then 0 else if m = mStar k then 1 else δ k m) = d1 k m) :
    zeroResetStep 2 (W, δ) = (w1, d1) := by
  classical
  rw [zeroResetStep_eq_of_spec (by decide : 0 < 3) 2 W δ mStar hmStar remPred fun k m => by
    have hf : Finset.univ.filter (fun k' =>
        (if m = mStar k' then (1 : ℝ) else δ k' m) = 1) = pairedTarget m := by
      ext x; simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hp m x
    rw [hf]; convert hrem m k using 3]
  ext k m <;> [exact hw k m; exact hd k m]

private lemma zeroResetStep_step1 :
    zeroResetStep 2 (zeroResetCounterexampleW0, (0 : Fin 6 → Fin 3 → ℝ)) =
      (zeroResetW1, zeroResetDelta1) := by
  classical
  let mStar : Fin 6 → Fin 3 :=
    fun k => match k.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 2
  let pT : Fin 3 → Finset (Fin 6) :=
    fun m => match m.val with | 0 => {0, 1, 2} | 1 => {3, 4} | _ => {5}
  have hr0 := orderRank_fin6_eq zeroResetCounterexampleW0 0 {0, 1, 2} {1, 2} 0 2 (fun j => by
    fin_cases j <;> simp [userBetter, zeroResetCounterexampleW0_apply] <;> norm_num) rfl
  have hr1 := orderRank_fin6_eq zeroResetCounterexampleW0 0 {0, 1, 2} ∅ 1 0 (fun j => by
    fin_cases j <;> simp [userBetter, zeroResetCounterexampleW0_apply]; norm_num) rfl
  have hr2 := orderRank_fin6_eq zeroResetCounterexampleW0 0 {0, 1, 2} {1} 2 1 (fun j => by
    fin_cases j <;> simp [userBetter, zeroResetCounterexampleW0_apply]; norm_num) rfl
  exact zeroResetStep2_fin6 zeroResetCounterexampleW0 0 zeroResetW1 zeroResetDelta1 mStar
    bestCol_W0_eq pT (fun m k => by fin_cases m <;> fin_cases k <;> simp [pT, mStar])
    (fun k m => decide (k = 0 ∧ m = 0))
    (fun m k => by fin_cases m <;> fin_cases k <;> simp [pT, hr0, hr1, hr2])
    (fun k m => by fin_cases k <;> fin_cases m <;> simp [zeroResetW1])
    (fun k m => by fin_cases k <;> fin_cases m <;> simp [mStar, zeroResetDelta1])

private lemma zeroResetStep_step2 :
    zeroResetStep 2 (zeroResetW1, zeroResetDelta1) = (zeroResetW2, zeroResetDelta1) := by
  classical
  let mStar : Fin 6 → Fin 3 :=
    fun k => match k.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 2
  let pT : Fin 3 → Finset (Fin 6) :=
    fun m => match m.val with | 0 => {1, 2} | 1 => {0, 3, 4} | _ => {5}
  have hr0 := orderRank_fin6_eq zeroResetW1 1 {0, 3, 4} {3, 4} 0 2 (fun j => by
    fin_cases j <;> simp [userBetter, zeroResetW1, zeroResetCounterexampleW0_apply] <;> norm_num)
    rfl
  have hr3 := orderRank_fin6_eq zeroResetW1 1 {0, 3, 4} ∅ 3 0 (fun j => by
    fin_cases j <;> simp [userBetter, zeroResetW1, zeroResetCounterexampleW0_apply]; norm_num) rfl
  have hr4 := orderRank_fin6_eq zeroResetW1 1 {0, 3, 4} {3} 4 1 (fun j => by
    fin_cases j <;> simp [userBetter, zeroResetW1, zeroResetCounterexampleW0_apply]; norm_num) rfl
  exact zeroResetStep2_fin6 zeroResetW1 zeroResetDelta1 zeroResetW2 zeroResetDelta1 mStar
    bestCol_W1_eq pT
    (fun m k => by fin_cases m <;> fin_cases k <;> simp [pT, mStar, zeroResetDelta1])
    (fun k m => decide (k = 0 ∧ m = 1))
    (fun m k => by fin_cases m <;> fin_cases k <;> simp [pT, hr0, hr3, hr4])
    (fun k m => by fin_cases k <;> fin_cases m <;> simp [zeroResetW1, zeroResetW2])
    (fun k m => by fin_cases k <;> fin_cases m <;> simp [mStar, zeroResetDelta1])

private lemma zeroResetStep_step3 :
    zeroResetStep 2 (zeroResetW2, zeroResetDelta1) = (zeroResetW2, zeroResetDelta1) := by
  classical
  let mStar : Fin 6 → Fin 3 :=
    fun k => match k.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 2
  let pT : Fin 3 → Finset (Fin 6) :=
    fun m => match m.val with | 0 => {0, 1, 2} | 1 => {3, 4} | _ => {5}
  have hr0 := orderRank_fin6_eq zeroResetW2 0 {0, 1, 2} {1, 2} 0 2 (fun j => by
    fin_cases j <;> simp [userBetter, zeroResetW2, zeroResetCounterexampleW0_apply]) rfl
  have hr1 := orderRank_fin6_eq zeroResetW2 0 {0, 1, 2} ∅ 1 0 (fun j => by
    fin_cases j <;> simp [userBetter, zeroResetW2, zeroResetCounterexampleW0_apply]; norm_num) rfl
  have hr2 := orderRank_fin6_eq zeroResetW2 0 {0, 1, 2} {1} 2 1 (fun j => by
    fin_cases j <;> simp [userBetter, zeroResetW2, zeroResetCounterexampleW0_apply]; norm_num) rfl
  exact zeroResetStep2_fin6 zeroResetW2 zeroResetDelta1 zeroResetW2 zeroResetDelta1 mStar
    bestCol_W2_eq pT
    (fun m k => by fin_cases m <;> fin_cases k <;> simp [pT, mStar, zeroResetDelta1])
    (fun k m => decide (k = 0 ∧ m = 0))
    (fun m k => by fin_cases m <;> fin_cases k <;> simp [pT, hr0, hr1, hr2])
    (fun k m => by fin_cases k <;> fin_cases m <;> simp [zeroResetW2])
    (fun k m => by fin_cases k <;> fin_cases m <;> simp [mStar, zeroResetDelta1])

/-- Counterexample showing that resetting removed entries to `0` fails on relaxed matrices with
zero entries: on `zeroResetCounterexampleW0` (`6 × 3`, `T = 2`), two iterations of `zeroResetStep`
reach a fixed point whose binary matrix leaves user `0` unassigned (`∑ m, δ 0 m = 0 ≠ 1`), so no
iterate ever yields a feasible binary assignment. -/
theorem erratum5_zeroReset_cycle_counterexample :
    ∃ W₀ : Fin 6 → Fin 3 → ℝ,
      IsRelaxedBipartiteAssign 6 3 2 W₀ ∧
      (let s₂ := (zeroResetStep 2)^[2] (W₀, (0 : Fin 6 → Fin 3 → ℝ))
       zeroResetStep 2 s₂ = s₂ ∧
       ∑ m, s₂.2 0 m = 0 ∧
       ∀ n, ¬ IsBinaryBipartiteAssign 6 3 2
         ((zeroResetStep 2)^[n] (W₀, (0 : Fin 6 → Fin 3 → ℝ))).2) := by
  refine ⟨zeroResetCounterexampleW0, isRelaxed_zeroResetCounterexampleW0, ?_⟩
  have hs1 : (zeroResetStep 2)^[1] (zeroResetCounterexampleW0, (0 : Fin 6 → Fin 3 → ℝ)) =
      (zeroResetW1, zeroResetDelta1) := by
    simpa [Function.iterate_one] using zeroResetStep_step1
  have hs2 : (zeroResetStep 2)^[2] (zeroResetCounterexampleW0, (0 : Fin 6 → Fin 3 → ℝ)) =
      (zeroResetW2, zeroResetDelta1) := by
    rw [Function.iterate_succ_apply', hs1]; exact zeroResetStep_step2
  have hge2 : ∀ n, 2 ≤ n →
      (zeroResetStep 2)^[n] (zeroResetCounterexampleW0, (0 : Fin 6 → Fin 3 → ℝ)) =
        (zeroResetW2, zeroResetDelta1) := by
    intro n hn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction d with
    | zero => simpa using hs2
    | succ d ih =>
      rw [Nat.add_comm d 1, Nat.add_assoc, Function.iterate_add_apply, ih (by omega)]
      simpa [Function.iterate_one] using zeroResetStep_step3
  have hrow0 : ∑ m : Fin 3, zeroResetDelta1 0 m = 0 := by simp [zeroResetDelta1]
  refine ⟨hs2 ▸ zeroResetStep_step3, hs2 ▸ hrow0, fun n hbin => ?_⟩
  rcases n with _ | _ | n
  · have h0 := hbin.2.1 0; simp at h0
  · rw [hs1] at hbin; have h0 := hbin.2.1 0; rw [hrow0] at h0; exact zero_ne_one h0
  · rw [hge2 (n + 2) (by omega)] at hbin
    have h0 := hbin.2.1 0; rw [hrow0] at h0; exact zero_ne_one h0

/-! ### Boolean-Masked Iterative Bipartite Rounding -/

/-- Set of users currently selecting column `m` given the elimination mask `elim`. -/
noncomputable def bipartiteColUsers {K M : ℕ} (hM : 0 < M) (W : Fin K → Fin M → ℝ)
    (elim : Fin K → Fin M → Bool) (m : Fin M) : Finset (Fin K) :=
  Finset.univ.filter (fun k => bipartiteBestCol hM (W k) (elim k) = m)

/-- Single boolean-masked elimination step: for every column `m` whose current user count exceeds
`T`, marks `elim k m := true` for all users in `bipartiteColUsers hM W elim m` outside the top
`T` under `(W k m, Down k.val)`. -/
noncomputable def bipartiteStep {K M : ℕ} (hM : 0 < M) (T : ℕ) (W : Fin K → Fin M → ℝ)
    (elim : Fin K → Fin M → Bool) (k : Fin K) (m : Fin M) : Bool := by
  classical
  let S := bipartiteColUsers hM W elim m
  exact if S.card > T ∧ k ∈ S ∧ ¬ (orderRank (userBetter W m) S k < T) then true else elim k m

/-- Fuel-bounded recursion helper for `bipartiteRound`. -/
noncomputable def bipartiteRoundAux (K M T : ℕ) (hM : 0 < M) (W : Fin K → Fin M → ℝ) :
    ℕ → (Fin K → Fin M → Bool) → Fin K → Fin M → ℝ
  | 0, elim => fun k m => if bipartiteBestCol hM (W k) (elim k) = m then 1 else 0
  | fuel + 1, elim => by
      classical
      exact
        if ∀ m, (bipartiteColUsers hM W elim m).card ≤ T then
          fun k m => if bipartiteBestCol hM (W k) (elim k) = m then 1 else 0
        else
          bipartiteRoundAux K M T hM W fuel (bipartiteStep hM T W elim)

/-- Boolean-masked iterative bipartite rounding algorithm: starting from `elim = fun _ _ => false`,
repeatedly assigns each user to its highest-weight non-eliminated column and eliminates excess
lowest-priority users on overloaded columns until every column has at most `T` users. -/
noncomputable def bipartiteRound (K M T : ℕ) (W : Fin K → Fin M → ℝ) : Fin K → Fin M → ℝ :=
  if hM : 0 < M then bipartiteRoundAux K M T hM W (K * M) (fun _ _ => false) else fun _ _ => 0

private lemma sum_card_bipartiteColUsers {K M : ℕ} (hM : 0 < M)
    (W : Fin K → Fin M → ℝ) (elim : Fin K → Fin M → Bool) :
    ∑ m : Fin M, (bipartiteColUsers hM W elim m).card = K :=
  (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm.trans
    (Finset.card_fin K)

private lemma bipartiteStep_mono {K M : ℕ} (hM : 0 < M) (T : ℕ) (W : Fin K → Fin M → ℝ)
    (elim : Fin K → Fin M → Bool) {k : Fin K} {m : Fin M} (h : elim k m = true) :
    bipartiteStep hM T W elim k m = true := by
  classical
  simp only [bipartiteStep]
  split_ifs <;> simp [h]

private lemma bipartiteStep_eq_true_of_eq_false {K M : ℕ} (hM : 0 < M) (T : ℕ)
    (W : Fin K → Fin M → ℝ) (elim : Fin K → Fin M → Bool) {k : Fin K} {m : Fin M}
    (hf : elim k m = false) (ht : bipartiteStep hM T W elim k m = true) :
    (bipartiteColUsers hM W elim m).card > T ∧ k ∈ bipartiteColUsers hM W elim m := by
  classical
  simp only [bipartiteStep] at ht
  split_ifs at ht with hcond
  · exact ⟨hcond.1, hcond.2.1⟩
  · exact absurd (hf.symm.trans ht) Bool.false_ne_true

private lemma bipartiteStep_eq_false_of_ne {K M : ℕ} (hM : 0 < M) (T : ℕ)
    (W : Fin K → Fin M → ℝ) (elim : Fin K → Fin M → Bool) {k : Fin K} {m : Fin M}
    (hf : elim k m = false) (hne : bipartiteBestCol hM (W k) (elim k) ≠ m) :
    bipartiteStep hM T W elim k m = false := by
  classical
  simp only [bipartiteStep]
  split_ifs with hcond <;> [exact False.elim (hne (Finset.mem_filter.mp hcond.2.1).2); exact hf]

private lemma bipartiteStep_eq_false_of_card_le {K M : ℕ} (hM : 0 < M) (T : ℕ)
    (W : Fin K → Fin M → ℝ) (elim : Fin K → Fin M → Bool) {k : Fin K} {m : Fin M}
    (hle : ¬ (bipartiteColUsers hM W elim m).card > T) (hf : elim k m = false) :
    bipartiteStep hM T W elim k m = false := by
  classical
  simp only [bipartiteStep]
  split_ifs with hcond <;> [exact False.elim (hle hcond.1); exact hf]

private lemma bipartiteStep_kept_eq_false {K M : ℕ} (hM : 0 < M) (T : ℕ)
    (W : Fin K → Fin M → ℝ) (elim : Fin K → Fin M → Bool) {k : Fin K}
    (havail : ∃ m₀, elim k m₀ = false) {m : Fin M}
    (hmem : k ∈ bipartiteColUsers hM W elim m)
    (hlt : @orderRank _ (userBetter W m) (Classical.decRel _)
      (bipartiteColUsers hM W elim m) k < T) :
    bipartiteStep hM T W elim k m = false := by
  classical
  have hbest : bipartiteBestCol hM (W k) (elim k) = m := (Finset.mem_filter.mp hmem).2
  have hfalse : elim k m = false := hbest ▸ elim_bipartiteBestCol_eq_false hM (W k) (elim k) havail
  simp only [bipartiteStep]
  split_ifs with hcond
  · exact False.elim (hcond.2.2
      (by rwa [orderRank_congr_dec (userBetter W m) _ (Classical.decRel _)]))
  · exact hfalse

private lemma kept_card_eq_of_gt {K M : ℕ} (hM : 0 < M) (T : ℕ) (W : Fin K → Fin M → ℝ)
    (elim : Fin K → Fin M → Bool) {m : Fin M}
    (hgt : T < (bipartiteColUsers hM W elim m).card) :
    ((bipartiteColUsers hM W elim m).filter (fun k =>
      @orderRank _ (userBetter W m) (Classical.decRel _)
        (bipartiteColUsers hM W elim m) k < T)).card = T := by
  rw [@card_filter_orderRank_lt _ (userBetter W m) (Classical.decRel _)
    (userBetter_irrefl W m) (fun _ _ _ => userBetter_trans W m) (userBetter_trich W m) _ T,
    min_eq_right (Nat.le_of_lt hgt)]

private lemma bestCol_bipartiteStep_eq {K M : ℕ} (hM : 0 < M) (T : ℕ)
    (W : Fin K → Fin M → ℝ) (elim : Fin K → Fin M → Bool) {k : Fin K} {m : Fin M}
    (hbest : bipartiteBestCol hM (W k) (elim k) = m)
    (hkeep : bipartiteStep hM T W elim k m = false) :
    bipartiteBestCol hM (W k) (bipartiteStep hM T W elim k) = m :=
  hbest ▸ bipartiteBestCol_eq_of_le hM (W k)
    (fun _ hm' => bipartiteStep_mono hM T W elim hm') (hbest ▸ hkeep)

private def ValidMask {K M : ℕ} (hM : 0 < M) (T : ℕ) (W : Fin K → Fin M → ℝ)
    (elim : Fin K → Fin M → Bool) : Prop :=
  (∀ k, ∃ m, elim k m = false) ∧
  (∀ m, (∃ k, elim k m = true) → T ≤ (bipartiteColUsers hM W elim m).card)

private lemma validMask_bipartiteStep {K M T : ℕ} (hK : K = T * M) (hM : 0 < M)
    (W : Fin K → Fin M → ℝ) {elim : Fin K → Fin M → Bool}
    (hvalid : ValidMask hM T W elim) :
    ValidMask hM T W (bipartiteStep hM T W elim) := by
  classical
  set elim' := bipartiteStep hM T W elim
  have hpart2 : ∀ m, (∃ k, elim' k m = true) → T ≤ (bipartiteColUsers hM W elim' m).card := by
    intro m ⟨k₀, hk₀⟩; set S := bipartiteColUsers hM W elim m
    by_cases hcard : S.card > T
    · set kept := S.filter (fun k => orderRank (userBetter W m) S k < T)
      have hkept_card : kept.card = T := by convert kept_card_eq_of_gt hM T W elim hcard
      refine hkept_card ▸ Finset.card_le_card fun k hk => ?_
      rw [Finset.mem_filter] at hk
      have hbest : bipartiteBestCol hM (W k) (elim k) = m := (Finset.mem_filter.mp hk.1).2
      have hk2 : @orderRank _ (userBetter W m) (Classical.decRel _) S k < T := by convert hk.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, bestCol_bipartiteStep_eq hM T W elim hbest
        (bipartiteStep_kept_eq_false hM T W elim (hvalid.1 k) hk.1 hk2)⟩
    · have hk₀_old : elim k₀ m = true := by
        by_contra hnf
        have hf := bipartiteStep_eq_false_of_card_le hM T W elim hcard
          (Bool.eq_false_of_not_eq_true hnf)
        exact Bool.noConfusion (hf.symm.trans hk₀)
      refine le_trans (hvalid.2 m ⟨k₀, hk₀_old⟩) (Finset.card_le_card fun k hk => ?_)
      have hbest : bipartiteBestCol hM (W k) (elim k) = m := (Finset.mem_filter.mp hk).2
      have hfalse : elim k m = false :=
        hbest ▸ elim_bipartiteBestCol_eq_false hM (W k) (elim k) (hvalid.1 k)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, bestCol_bipartiteStep_eq hM T W elim hbest
        (bipartiteStep_eq_false_of_card_le hM T W elim hcard hfalse)⟩
  refine ⟨?_, hpart2⟩
  intro k₀; by_contra! hall
  set m₀ := bipartiteBestCol hM (W k₀) (elim k₀)
  have hm₀_gt : (bipartiteColUsers hM W elim m₀).card > T :=
    (bipartiteStep_eq_true_of_eq_false hM T W elim
      (elim_bipartiteBestCol_eq_false hM (W k₀) (elim k₀) (hvalid.1 k₀))
      (Bool.eq_true_of_not_eq_false (hall m₀))).1
  have hother_ge : ∀ m ∈ Finset.univ.erase m₀, T ≤ (bipartiteColUsers hM W elim m).card := by
    intro m hm; refine hvalid.2 m ⟨k₀, ?_⟩; by_contra hnf
    exact absurd (bipartiteStep_eq_false_of_ne hM T W elim
      (Bool.eq_false_of_not_eq_true hnf) (Finset.mem_erase.mp hm).1.symm) (hall m)
  have hsum_eq : ∑ m : Fin M, (bipartiteColUsers hM W elim m).card = T * M :=
    (sum_card_bipartiteColUsers hM W elim).trans hK
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun m => (bipartiteColUsers hM W elim m).card) (Finset.mem_univ m₀)
  have hsum_erase :
      (M - 1) * T ≤ ∑ m ∈ Finset.univ.erase m₀, (bipartiteColUsers hM W elim m).card := by
    have hconst : ∑ _m ∈ Finset.univ.erase m₀, T = (M - 1) * T := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ m₀), smul_eq_mul]
    exact hconst ▸ Finset.sum_le_sum hother_ge
  have hmul_eq : (M - 1) * T + T = T * M := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hM, Nat.mul_comm]
  omega

private def remMaskCount {K M : ℕ} (elim : Fin K → Fin M → Bool) : ℕ :=
  (Finset.univ.filter (fun p : Fin K × Fin M => elim p.1 p.2 = false)).card

private lemma remMaskCount_bipartiteStep_lt {K M T : ℕ} (hM : 0 < M)
    (W : Fin K → Fin M → ℝ) {elim : Fin K → Fin M → Bool}
    (hvalid : ValidMask hM T W elim)
    (hnot : ¬ ∀ m, (bipartiteColUsers hM W elim m).card ≤ T) :
    remMaskCount (bipartiteStep hM T W elim) < remMaskCount elim := by
  classical
  push Not at hnot; obtain ⟨m₁, hm₁⟩ := hnot
  set S := bipartiteColUsers hM W elim m₁
  set kept := S.filter (fun k => orderRank (userBetter W m₁) S k < T)
  have hkept_card : kept.card = T := by convert kept_card_eq_of_gt hM T W elim hm₁
  have hex : ∃ k₁ ∈ S, k₁ ∉ kept := by
    by_contra! hsub; have hle : S.card ≤ kept.card := Finset.card_le_card hsub; omega
  obtain ⟨k₁, hk₁S, hk₁_not⟩ := hex
  have hbest : bipartiteBestCol hM (W k₁) (elim k₁) = m₁ := (Finset.mem_filter.mp hk₁S).2
  have hk₁_false : elim k₁ m₁ = false :=
    hbest ▸ elim_bipartiteBestCol_eq_false hM (W k₁) (elim k₁) (hvalid.1 k₁)
  have hk₁_true : bipartiteStep hM T W elim k₁ m₁ = true := by
    have hnot_lt : ¬ (@orderRank _ (userBetter W m₁) (Classical.decRel _) S k₁ < T) := by
      intro hlt; apply hk₁_not; refine Finset.mem_filter.mpr ⟨hk₁S, ?_⟩
      rwa [orderRank_congr_dec (userBetter W m₁) _ (Classical.decRel _)]
    simp only [bipartiteStep]; split_ifs with hcond
    · rfl
    · exact False.elim (hcond ⟨hm₁, hk₁S, hnot_lt⟩)
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
  · intro p hp; rw [Finset.mem_filter] at hp ⊢; refine ⟨hp.1, ?_⟩
    by_contra hnf
    have ht := bipartiteStep_mono hM T W elim (Bool.eq_true_of_not_eq_false hnf)
    exact Bool.noConfusion (hp.2.symm.trans ht)
  · refine ⟨(k₁, m₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁_false⟩, ?_⟩
    rw [Finset.mem_filter]; intro hbad; exact Bool.noConfusion (hk₁_true.symm.trans hbad.2)

private lemma term_of_remMaskCount_eq_zero {K M T : ℕ} (hM : 0 < M)
    (W : Fin K → Fin M → ℝ) {elim : Fin K → Fin M → Bool}
    (hvalid : ValidMask hM T W elim) (hzero : remMaskCount elim = 0) :
    ∀ m, (bipartiteColUsers hM W elim m).card ≤ T := by
  intro m; rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · have hemp : bipartiteColUsers hM W elim m = ∅ :=
      Finset.eq_empty_of_forall_notMem (fun k => Fin.elim0 k)
    rw [hemp, Finset.card_empty]; exact Nat.zero_le T
  · obtain ⟨m₀, hm₀⟩ := hvalid.1 ⟨0, hKpos⟩
    have hpos : 0 < remMaskCount elim := Finset.card_pos.mpr
      ⟨(⟨0, hKpos⟩, m₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩⟩
    omega

private lemma isBinary_of_colUsers_le {K M T : ℕ} (hK : K = T * M) (hM : 0 < M)
    (W : Fin K → Fin M → ℝ) (elim : Fin K → Fin M → Bool)
    (hterm : ∀ m, (bipartiteColUsers hM W elim m).card ≤ T) :
    IsBinaryBipartiteAssign K M T
      (fun k m => if bipartiteBestCol hM (W k) (elim k) = m then 1 else 0) := by
  refine ⟨fun k m => by dsimp only; split_ifs <;> simp, fun k => by dsimp only; simp, fun m => ?_⟩
  have hcard_eq := (Finset.sum_eq_sum_iff_of_le (fun m' _ => hterm m')).mp (by
    rw [sum_card_bipartiteColUsers hM W elim, hK, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, mul_comm])
  rw [show (∑ k : Fin K, if bipartiteBestCol hM (W k) (elim k) = m then (1 : ℝ) else 0) =
      ((bipartiteColUsers hM W elim m).card : ℝ) from by rw [Finset.sum_boole]; rfl,
    hcard_eq m (Finset.mem_univ m)]

private lemma isBinary_bipartiteRoundAux {K M T : ℕ} (hK : K = T * M) (hM : 0 < M)
    (W : Fin K → Fin M → ℝ) :
    ∀ fuel elim, ValidMask hM T W elim → remMaskCount elim ≤ fuel →
      IsBinaryBipartiteAssign K M T (bipartiteRoundAux K M T hM W fuel elim)
  | 0, elim, hvalid, hrem => by
    simpa [bipartiteRoundAux] using isBinary_of_colUsers_le hK hM W elim
      (term_of_remMaskCount_eq_zero hM W hvalid (Nat.le_zero.mp hrem))
  | fuel + 1, elim, hvalid, hrem => by
    classical
    simp only [bipartiteRoundAux]; split_ifs with hterm
    · exact isBinary_of_colUsers_le hK hM W elim hterm
    · exact isBinary_bipartiteRoundAux hK hM W fuel (bipartiteStep hM T W elim)
        (validMask_bipartiteStep hK hM W hvalid)
        (Nat.le_of_lt_succ (lt_of_lt_of_le (remMaskCount_bipartiteStep_lt hM W hvalid hterm) hrem))

/-- For any `K = T * M` with `0 < M` and any weight matrix `W : Fin K → Fin M → ℝ`, the
boolean-masked rounding algorithm `bipartiteRound K M T W` produces a feasible binary bipartite
assignment. -/
theorem isBinaryBipartiteAssign_bipartiteRound {K M T : ℕ} (hK : K = T * M) (hM : 0 < M)
    (W : Fin K → Fin M → ℝ) :
    IsBinaryBipartiteAssign K M T (bipartiteRound K M T W) := by
  simp only [bipartiteRound, dite_eq_left hM]
  exact isBinary_bipartiteRoundAux hK hM W (K * M) (fun _ _ => false)
    ⟨fun _ => ⟨⟨0, hM⟩, rfl⟩, fun _ ⟨_, hk⟩ => Bool.noConfusion hk⟩
    ((Finset.card_filter_le _ _).trans_eq (by simp))

private lemma exists_term_step_bipartiteAux {K M T : ℕ} (hK : K = T * M) (hM : 0 < M)
    (W : Fin K → Fin M → ℝ) :
    ∀ fuel elim, ValidMask hM T W elim → remMaskCount elim ≤ fuel →
      ∃ n ≤ fuel,
        (∀ m, (bipartiteColUsers hM W ((bipartiteStep hM T W)^[n] elim) m).card ≤ T) ∧
        bipartiteRoundAux K M T hM W fuel elim =
          fun k m => if bipartiteBestCol hM (W k)
            (((bipartiteStep hM T W)^[n] elim) k) = m then 1 else 0
  | 0, elim, hvalid, hrem =>
    ⟨0, le_rfl, term_of_remMaskCount_eq_zero hM W hvalid (Nat.le_zero.mp hrem), rfl⟩
  | fuel + 1, elim, hvalid, hrem => by
    classical
    simp only [bipartiteRoundAux]; split_ifs with hterm
    · exact ⟨0, Nat.zero_le _, hterm, rfl⟩
    · obtain ⟨n, hn_le, hterm_n, heq_n⟩ := exists_term_step_bipartiteAux hK hM W fuel
        (bipartiteStep hM T W elim) (validMask_bipartiteStep hK hM W hvalid)
        (Nat.le_of_lt_succ (lt_of_lt_of_le (remMaskCount_bipartiteStep_lt hM W hvalid hterm) hrem))
      refine ⟨n + 1, Nat.succ_le_succ hn_le, ?_, ?_⟩
      · simpa only [Function.iterate_succ_apply] using hterm_n
      · simp only [Function.iterate_succ_apply]; rw [heq_n]; ext k m
        by_cases h : bipartiteBestCol hM (W k)
          (((bipartiteStep hM T W)^[n] (bipartiteStep hM T W elim)) k) = m <;> simp [h]

/-- Explicit termination bound for `bipartiteRound`: whenever `K = T * M` with `0 < M`, the
boolean-masked iteration reaches a state with `(bipartiteColUsers hM W elim m).card ≤ T` for all
columns `m` in at most `K * M` steps, and `bipartiteRound K M T W` equals the resulting binary
assignment. -/
theorem bipartiteRound_terminates_within_steps {K M T : ℕ} (hK : K = T * M) (hM : 0 < M)
    (W : Fin K → Fin M → ℝ) : ∃ n ≤ K * M,
      (∀ m, (bipartiteColUsers hM W
        ((bipartiteStep hM T W)^[n] (fun _ _ => false)) m).card ≤ T) ∧
      bipartiteRound K M T W = fun k m =>
        if bipartiteBestCol hM (W k)
          (((bipartiteStep hM T W)^[n] (fun _ _ => false)) k) = m then 1 else 0 := by
  simp only [bipartiteRound, dite_eq_left hM]
  exact exists_term_step_bipartiteAux hK hM W (K * M) (fun _ _ => false)
    ⟨fun _ => ⟨⟨0, hM⟩, rfl⟩, fun _ ⟨_, hk⟩ => Bool.noConfusion hk⟩
    ((Finset.card_filter_le _ _).trans_eq (by simp))

/-! ### Waveguide-User Pairing & In-Slot User Selection Algorithms -/

/-- Waveguide-user pairing rounding algorithm: maps a continuous relaxed pairing matrix
`δ' : Fin K → Fin M → ℝ` to a binary waveguide-user assignment via `bipartiteRound`. -/
noncomputable def waveguidePairingAlg (K M T : ℕ) (δ' : Fin K → Fin M → ℝ) :
    Fin K → Fin M → ℝ := bipartiteRound K M T δ'

/-- Definitional simplification for `waveguidePairingAlg`. -/
@[simp, grind =]
theorem waveguidePairingAlg_eq (K M T : ℕ) (δ' : Fin K → Fin M → ℝ) :
    waveguidePairingAlg K M T δ' = bipartiteRound K M T δ' := rfl

/-- Whenever `K = T * M` with `0 < M`, `waveguidePairingAlg K M T δ'` produces a feasible binary
waveguide-user assignment. -/
theorem isBinaryBipartiteAssign_waveguidePairingAlg {K M T : ℕ} (hK : K = T * M) (hM : 0 < M)
    (δ' : Fin K → Fin M → ℝ) : IsBinaryBipartiteAssign K M T (waveguidePairingAlg K M T δ') :=
  isBinaryBipartiteAssign_bipartiteRound hK hM δ'

/-- In-slot user selection rounding algorithm: maps a continuous relaxed slot-selection matrix
`δ' : Fin K → Fin T → ℝ` to a binary assignment of `K` users across `T` time slots of capacity
`M`. -/
noncomputable def inSlotSelectionAlg (K M T : ℕ) (δ' : Fin K → Fin T → ℝ) :
    Fin K → Fin T → ℝ := bipartiteRound K T M δ'

/-- Definitional simplification for `inSlotSelectionAlg`. -/
@[simp, grind =]
theorem inSlotSelectionAlg_eq (K M T : ℕ) (δ' : Fin K → Fin T → ℝ) :
    inSlotSelectionAlg K M T δ' = bipartiteRound K T M δ' := rfl

/-- Whenever `K = T * M` with `0 < T`, `inSlotSelectionAlg K M T δ'` produces a feasible binary
bipartite assignment with `T` columns and column capacity `M`. -/
theorem isBinaryBipartiteAssign_inSlotSelectionAlg {K M T : ℕ} (hK : K = T * M) (hT : 0 < T)
    (δ' : Fin K → Fin T → ℝ) : IsBinaryBipartiteAssign K T M (inSlotSelectionAlg K M T δ') :=
  isBinaryBipartiteAssign_bipartiteRound (hK.trans (mul_comm T M)) hT δ'

/-- Whenever `K = T * M` with `0 < T`, `inSlotSelectionAlg K M T δ'` satisfies the binary
in-slot user selection constraints. -/
theorem isBinarySlotAssign_inSlotSelectionAlg {K M T : ℕ} (hK : K = T * M) (hT : 0 < T)
    (δ' : Fin K → Fin T → ℝ) : IsBinarySlotAssign K M T (inSlotSelectionAlg K M T δ') :=
  (isBinarySlotAssign_iff_bipartite K M T _).mpr
    (isBinaryBipartiteAssign_inSlotSelectionAlg hK hT δ')

/-- Fixed-point property of `bipartiteRound`: any feasible binary assignment `δ` is already
column-balanced at step 0 and is left unchanged by `bipartiteRound K M T`. -/
theorem bipartiteRound_eq_of_binary {K M T : ℕ} (hM : 0 < M) {δ : Fin K → Fin M → ℝ}
    (hδ : IsBinaryBipartiteAssign K M T δ) :
    bipartiteRound K M T δ = δ := by
  have hδ' := (isBinaryBipartiteAssign_def K M T δ).mp hδ
  have hrow_ex : ∀ k : Fin K, ∃ m : Fin M, δ k m = 1 := fun k => by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ m, δ k m = 0 := fun m => (hδ'.1 k m).resolve_right (hnone m)
    have hsum0 : (∑ m : Fin M, δ k m) = 0 := Finset.sum_eq_zero fun m _ => hzero m
    linarith [hδ'.2.1 k]
  have hrow_uniq : ∀ (k : Fin K) (m₁ m₂ : Fin M), δ k m₁ = 1 → δ k m₂ = 1 → m₁ = m₂ := by
    intro k m₁ m₂ h1 h2
    by_contra hne
    have hnn : ∀ m, 0 ≤ δ k m := fun m => by rcases hδ'.1 k m with h | h <;> linarith
    linarith [Finset.add_le_sum (fun m _ => hnn m) (Finset.mem_univ m₁) (Finset.mem_univ m₂) hne,
      hδ'.2.1 k]
  have hbest_eq : ∀ (k : Fin K) (m : Fin M),
      bipartiteBestCol hM (δ k) (fun _ => false) = m ↔ δ k m = 1 := fun k m => by
    constructor
    · intro hbm
      obtain ⟨m₀, hm₀⟩ := hrow_ex k
      have hm_eq : bipartiteBestCol hM (δ k) (fun _ => false) = m₀ := by
        rw [bipartiteBestCol_eq_iff]
        intro j hj
        have hj0 : δ k j = 0 := (hδ'.1 k j).resolve_right fun h1 => hj (hrow_uniq k j m₀ h1 hm₀)
        exact Or.inr ⟨rfl, Or.inl (by linarith)⟩
      rw [← hbm, hm_eq]
      exact hm₀
    · intro hm1
      rw [bipartiteBestCol_eq_iff]
      intro j hj
      have hj0 : δ k j = 0 := (hδ'.1 k j).resolve_right fun h1 => hj (hrow_uniq k j m h1 hm1)
      exact Or.inr ⟨rfl, Or.inl (by linarith)⟩
  have hcard : ∀ m : Fin M, (bipartiteColUsers hM δ (fun _ _ => false) m).card = T := fun m => by
    have hsum : (∑ k : Fin K, δ k m) =
        ((bipartiteColUsers hM δ (fun _ _ => false) m).card : ℝ) := by
      have hcongr : ∀ k : Fin K,
          δ k m = if k ∈ bipartiteColUsers hM δ (fun _ _ => false) m then (1 : ℝ) else 0 := by
        intro k
        simp only [bipartiteColUsers, Finset.mem_filter, Finset.mem_univ, true_and, hbest_eq]
        rcases hδ'.1 k m with h0 | h1
        · simp [h0]
        · simp [h1]
      simp_rw [hcongr]
      simp
    have hcast : ((bipartiteColUsers hM δ (fun _ _ => false) m).card : ℝ) = (T : ℝ) := by
      linarith [hδ'.2.2 m]
    exact Nat.cast_injective hcast
  have hbal : ∀ m : Fin M, (bipartiteColUsers hM δ (fun _ _ => false) m).card ≤ T :=
    fun m => (hcard m).le
  have hstep0 : bipartiteStep hM T δ (fun _ _ => false) = fun _ _ => false := by
    ext k m
    exact bipartiteStep_eq_false_of_card_le hM T δ (fun _ _ => false)
      (not_lt.mpr (hbal m)) rfl
  have hiter : ∀ r, (bipartiteStep hM T δ)^[r] (fun _ _ => false) = fun _ _ => false := fun r => by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, hstep0]
  have hK : K = T * M := by
    have hsum_rows : (∑ k : Fin K, ∑ m : Fin M, δ k m) = (K : ℝ) := by
      simp_rw [hδ'.2.1]; simp
    have hsum_cols : (∑ k : Fin K, ∑ m : Fin M, δ k m) = ((T * M : ℕ) : ℝ) := by
      rw [Finset.sum_comm]
      simp_rw [hδ'.2.2]
      simp [mul_comm]
    exact Nat.cast_injective (hsum_rows.symm.trans hsum_cols)
  obtain ⟨n, _, _, hround⟩ := bipartiteRound_terminates_within_steps hK hM δ
  ext k m
  rw [congrFun (congrFun hround k) m, hiter n]
  by_cases hbm : bipartiteBestCol hM (δ k) (fun _ => false) = m
  · simp [hbm, ((hbest_eq k m).mp hbm).symm]
  · have hne1 : δ k m ≠ 1 := fun h1 => hbm ((hbest_eq k m).mpr h1)
    simp [hbm, ((hδ'.1 k m).resolve_right hne1).symm]

/-- Fixed-point property of `inSlotSelectionAlg`: any feasible binary slot assignment is left
unchanged by `inSlotSelectionAlg`. -/
theorem inSlotSelectionAlg_eq_of_binary {K M T : ℕ} (hT : 0 < T) {δ : Fin K → Fin T → ℝ}
    (hδ : IsBinarySlotAssign K M T δ) :
    inSlotSelectionAlg K M T δ = δ :=
  bipartiteRound_eq_of_binary hT ((isBinarySlotAssign_iff_bipartite K M T δ).mp hδ)

end Papers.arxiv_2605_29627
