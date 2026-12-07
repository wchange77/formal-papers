module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, "On Streaming Codes for
Simultaneously Correcting Burst and Random Erasures", arXiv:2405.06621 (v1),
https://arxiv.org/abs/2405.06621v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.StreamingCode.DiagonalEmbedding

import Mathlib.Data.ZMod.Basic

/-!
# Two-Burst and Burst-Plus-Random Erasure Block-Code Predicates (`arXiv:2405.06621`)

Core definitions and foundational properties for Section II-A and Section IV Remark 1 of Shobhit
Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, *On Streaming Codes for Simultaneously
Correcting Burst and Random Erasures*, `extended_v1.tex`
(`arXiv:2405.06621v1`, lines 216, 220–223, and 407–410).

## Main declarations

* `Papers.arxiv_2405_06621.ceilDiv`, `Papers.arxiv_2405_06621.burstSet`,
  `Papers.arxiv_2405_06621.cyclicBurstSet`.
* `Papers.arxiv_2405_06621.IsTwoBurstPattern`,
  `Papers.arxiv_2405_06621.IsTwoBurstRecoverable`,
  `Papers.arxiv_2405_06621.IsCyclicTwoBurstPattern`,
  `Papers.arxiv_2405_06621.IsCyclicTwoBurstRecoverable`,
  `Papers.arxiv_2405_06621.IsOneOrOtherCyclicTwoBurstPattern`,
  `Papers.arxiv_2405_06621.IsOneOrOtherCyclicTwoBurstRecoverable`,
  `Papers.arxiv_2405_06621.IsBurstPlusRandomPattern`,
  `Papers.arxiv_2405_06621.IsBurstPlusRandomRecoverable`,
  `Papers.arxiv_2405_06621.isTwoBurstRecoverable_iff_isBurstPlusRandomRecoverable`,
  `Papers.arxiv_2405_06621.finrank_le_sub_of_isTwoBurstRecoverable`.

## Source correspondence

* `extended_v1.tex` (`arXiv:2405.06621v1`):
  * Section II-A (lines 216, 220–223): `ceilDiv`, `burstSet`, `IsTwoBurstPattern`,
    `IsTwoBurstRecoverable`, `IsBurstPlusRandomPattern`, `IsBurstPlusRandomRecoverable`,
    `isTwoBurstRecoverable_iff_isBurstPlusRandomRecoverable`.
  * Section IV Remark 1 (lines 407–410): `cyclicBurstSet`, `IsCyclicTwoBurstPattern`,
    `IsCyclicTwoBurstRecoverable`, `IsOneOrOtherCyclicTwoBurstPattern`,
    `IsOneOrOtherCyclicTwoBurstRecoverable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_06621

open PaperLib.InformationTheory
open scoped Matrix

/-! ### 1. Notation and two-burst / burst-plus-random recoverability -/

section NotationAndBursts

/-- Ceiling division `(n + m - 1) / m` modeling `⌈n / m⌉` on natural numbers. -/
def ceilDiv (n m : ℕ) : ℕ :=
  (n + m - 1) / m

/-- Explicit unfolding equation for `ceilDiv`. -/
theorem ceilDiv_def (n m : ℕ) : ceilDiv n m = (n + m - 1) / m := rfl

@[simp]
theorem ceilDiv_zero_left (m : ℕ) : ceilDiv 0 m = 0 := by
  cases m with
  | zero => simp [ceilDiv_def]
  | succ m =>
    rw [ceilDiv_def, zero_add, Nat.add_sub_cancel]
    exact Nat.div_eq_of_lt (Nat.lt_succ_self m)

@[simp]
theorem ceilDiv_one_right (n : ℕ) : ceilDiv n 1 = n := by
  simp [ceilDiv_def]

/-- For `0 < n`, `ceilDiv n n = 1`. -/
theorem ceilDiv_self {n : ℕ} (hn : 0 < n) : ceilDiv n n = 1 := by
  rw [ceilDiv_def]
  have hlt : n + n - 1 < 2 * n := by omega
  have hle : n ≤ n + n - 1 := by omega
  have hdiv : (n + n - 1) / n = 1 := by
    have h1 : 1 ≤ (n + n - 1) / n := (Nat.le_div_iff_mul_le hn).mpr (by simpa using hle)
    have h2 : (n + n - 1) / n < 2 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    omega
  exact hdiv

/-- Every coordinate `c < n` has block index `c / m < ceilDiv n m` when `0 < m`. -/
theorem lt_ceilDiv_of_lt {c n m : ℕ} (hc : c < n) (hm : 0 < m) : c / m < ceilDiv n m := by
  rw [ceilDiv_def]
  have hle : c + m ≤ n + m - 1 := by omega
  have hdiv : (c + m) / m ≤ (n + m - 1) / m := Nat.div_le_div_right hle
  rw [Nat.add_div_right c hm] at hdiv
  omega

/-- Lower bound `n ≤ m * ceilDiv n m` when `0 < m`. -/
theorem le_mul_ceilDiv {n m : ℕ} (hm : 0 < m) : n ≤ m * ceilDiv n m := by
  rw [ceilDiv_def]
  have h := Nat.lt_div_mul_add hm (a := n + m - 1)
  rw [Nat.mul_comm]
  omega

/-- Upper bound `m * ceilDiv n m < n + m` when `0 < m`. -/
theorem mul_ceilDiv_lt_add {n m : ℕ} (hm : 0 < m) : m * ceilDiv n m < n + m := by
  rw [ceilDiv_def]
  have h := Nat.div_mul_le_self (n + m - 1) m
  rw [Nat.mul_comm]
  omega

/-- Positivity of `ceilDiv n m` when `0 < n` and `0 < m`. -/
theorem ceilDiv_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : 0 < ceilDiv n m := by
  simpa using lt_ceilDiv_of_lt hn hm

/-- When `b < n ≤ 2 * b`, `ceilDiv n b = 2`. -/
theorem ceilDiv_eq_two {n b : ℕ} (h1 : b < n) (h2 : n ≤ 2 * b) : ceilDiv n b = 2 := by
  have hb : 0 < b := by omega
  have hle : 2 ≤ ceilDiv n b := by
    have hlt := lt_ceilDiv_of_lt h1 hb
    rw [Nat.div_self hb] at hlt
    exact hlt
  have hlt : ceilDiv n b < 3 := by
    rw [ceilDiv_def]
    exact (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
  omega

/-- When `2 * b < n ≤ 3 * b`, `ceilDiv n b = 3`. -/
theorem ceilDiv_eq_three {n b : ℕ} (h1 : 2 * b < n) (h2 : n ≤ 3 * b) : ceilDiv n b = 3 := by
  have hb : 0 < b := by omega
  have hle : 3 ≤ ceilDiv n b := by
    have hlt := lt_ceilDiv_of_lt h1 hb
    have hdiv : (2 * b) / b = 2 := Nat.mul_div_left 2 hb
    rw [hdiv] at hlt
    exact hlt
  have hlt : ceilDiv n b < 4 := by
    rw [ceilDiv_def]
    exact (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
  omega

/-- Concrete ceiling-division value `ceilDiv 8 3 = 3`. -/
@[simp]
theorem ceilDiv_eight_three : ceilDiv 8 3 = 3 := by
  decide

/-- Identity `(n - (b + 1)) / b = ceilDiv n b - 2` for `1 ≤ b` and `b + 1 ≤ n`. -/
theorem sub_div_eq_ceilDiv_sub {n b : ℕ} (hb : 1 ≤ b) (hbn : b + 1 ≤ n) :
    (n - (b + 1)) / b = ceilDiv n b - 2 := by
  rw [ceilDiv_def]
  have heq : n + b - 1 = (n - (b + 1)) + 2 * b := by omega
  rw [heq, Nat.add_mul_div_right _ _ hb, Nat.add_sub_cancel]

/-- Contiguous burst erasure pattern of length at most `b` starting at `i₀` inside `Fin n`. -/
def burstSet (n i₀ b : ℕ) : Set (Fin n) :=
  {i : Fin n | i₀ ≤ i.1 ∧ i.1 < i₀ + b}

/-- Explicit unfolding equation for `burstSet`. -/
theorem burstSet_def (n i₀ b : ℕ) :
    burstSet n i₀ b = {i : Fin n | i₀ ≤ i.1 ∧ i.1 < i₀ + b} := rfl

@[simp, grind =]
theorem mem_burstSet_iff {n i₀ b : ℕ} {i : Fin n} :
    i ∈ burstSet n i₀ b ↔ i₀ ≤ i.1 ∧ i.1 < i₀ + b := Iff.rfl

@[simp]
theorem burstSet_zero_length (n i₀ : ℕ) : burstSet n i₀ 0 = ∅ := by
  ext i
  simp only [mem_burstSet_iff, add_zero, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun h ↦ h

/-- Single-element burst set when `i₀ < n`. -/
theorem burstSet_one_eq_singleton {n i₀ : ℕ} (h : i₀ < n) :
    burstSet n i₀ 1 = {⟨i₀, h⟩} := by
  ext i
  simp only [mem_burstSet_iff, Set.mem_singleton_iff, Fin.ext_iff]
  omega

/-- A length-`1` burst contains at most one coordinate. -/
theorem ncard_burstSet_one_le (n i₀ : ℕ) : (burstSet n i₀ 1).ncard ≤ 1 := by
  by_cases h : i₀ < n
  · rw [burstSet_one_eq_singleton h, Set.ncard_singleton]
  · have hempty : burstSet n i₀ 1 = ∅ := by
      ext i
      simp only [mem_burstSet_iff, Set.mem_empty_iff_false, iff_false]
      have := i.2
      omega
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le 1

/-- Residue modulo `b` is injective on any contiguous burst of length at most `b`. -/
theorem injOn_mod_burstSet {n i₀ b : ℕ} :
    Set.InjOn (fun c : Fin n ↦ c.1 % b) (burstSet n i₀ b) := by
  intro x hx y hy hmod
  simp only [mem_burstSet_iff] at hx hy
  apply Fin.ext
  by_cases hxy : x.1 ≤ y.1
  · have hlt : y.1 - x.1 < b := by omega
    have hdvd : b ∣ y.1 - x.1 := (Nat.modEq_iff_dvd' hxy).mp hmod
    have h0 : y.1 - x.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · have hyx : y.1 ≤ x.1 := by omega
    have hlt : x.1 - y.1 < b := by omega
    have hdvd : b ∣ x.1 - y.1 := (Nat.modEq_iff_dvd' hyx).mp hmod.symm
    have h0 : x.1 - y.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega

/-- Cyclic (wrap-around) burst erasure pattern of length at most `b` starting at `i₀` inside
`Fin n`. -/
def cyclicBurstSet (n i₀ b : ℕ) : Set (Fin n) :=
  {i : Fin n | ∃ t < b, i.1 = (i₀ + t) % n}

/-- Explicit unfolding equation for `cyclicBurstSet`. -/
theorem cyclicBurstSet_def (n i₀ b : ℕ) :
    cyclicBurstSet n i₀ b = {i : Fin n | ∃ t < b, i.1 = (i₀ + t) % n} := rfl

@[simp, grind =]
theorem mem_cyclicBurstSet_iff {n i₀ b : ℕ} {i : Fin n} :
    i ∈ cyclicBurstSet n i₀ b ↔ ∃ t < b, i.1 = (i₀ + t) % n := Iff.rfl

@[simp]
theorem cyclicBurstSet_zero_length (n i₀ : ℕ) : cyclicBurstSet n i₀ 0 = ∅ := by
  ext i
  simp

/-- Every non-cyclic burst is contained in the corresponding cyclic burst. -/
theorem burstSet_subset_cyclicBurstSet (n i₀ b : ℕ) :
    burstSet n i₀ b ⊆ cyclicBurstSet n i₀ b := by
  intro i hi
  simp only [mem_burstSet_iff] at hi
  refine ⟨i.1 - i₀, by omega, ?_⟩
  have hadd : i₀ + (i.1 - i₀) = i.1 := by omega
  rw [hadd, Nat.mod_eq_of_lt i.2]

/-- When `b ∣ n`, residue modulo `b` is injective on any cyclic burst of length at most `b`. -/
theorem injOn_mod_cyclicBurstSet {n i₀ b : ℕ} (hbn : b ∣ n) :
    Set.InjOn (fun c : Fin n ↦ c.1 % b) (cyclicBurstSet n i₀ b) := by
  intro x hx y hy hmod
  obtain ⟨t₁, ht₁, hx_eq⟩ := hx
  obtain ⟨t₂, ht₂, hy_eq⟩ := hy
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le t₁) ht₁
  have hmx : x.1 % b = (i₀ + t₁) % b := by rw [hx_eq, Nat.mod_mod_of_dvd _ hbn]
  have hmy : y.1 % b = (i₀ + t₂) % b := by rw [hy_eq, Nat.mod_mod_of_dvd _ hbn]
  have hmod' : (i₀ + t₁) % b = (i₀ + t₂) % b := hmx.symm.trans (hmod.trans hmy)
  have ht_eq : t₁ = t₂ := by
    have hz : ((i₀ + t₁ : ℕ) : ZMod b) = ((i₀ + t₂ : ℕ) : ZMod b) :=
      (ZMod.natCast_eq_natCast_iff' (i₀ + t₁) (i₀ + t₂) b).mpr hmod'
    push_cast at hz
    have ht_cast : (t₁ : ZMod b) = (t₂ : ZMod b) := add_left_cancel hz
    have ht_mod := (ZMod.natCast_eq_natCast_iff' t₁ t₂ b).mp ht_cast
    rwa [Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] at ht_mod
  exact Fin.ext (hx_eq.trans (ht_eq ▸ hy_eq.symm))

/-- An erasure set `E` is a `(b₁, b₂)` two-burst pattern if it is covered by a burst of length at
most `b₁` and a burst of length at most `b₂`. -/
def IsTwoBurstPattern (n b₁ b₂ : ℕ) (E : Set (Fin n)) : Prop :=
  ∃ i₁ i₂ : ℕ, E ⊆ burstSet n i₁ b₁ ∪ burstSet n i₂ b₂

/-- Explicit unfolding equation for `IsTwoBurstPattern`. -/
theorem isTwoBurstPattern_def (n b₁ b₂ : ℕ) (E : Set (Fin n)) :
    IsTwoBurstPattern n b₁ b₂ E =
      ∃ i₁ i₂ : ℕ, E ⊆ burstSet n i₁ b₁ ∪ burstSet n i₂ b₂ := rfl

/-- A linear block code `C` is a `(b₁, b₂)`-code if it recovers from every `(b₁, b₂)` two-burst
erasure pattern. -/
def IsTwoBurstRecoverable {F : Type*} [Field F] {n : ℕ} (b₁ b₂ : ℕ)
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  ∀ E : Set (Fin n), IsTwoBurstPattern n b₁ b₂ E → IsSubsetRecoverableFromCompl C E

/-- Explicit unfolding equation for `IsTwoBurstRecoverable`. -/
theorem isTwoBurstRecoverable_def {F : Type*} [Field F] {n : ℕ} (b₁ b₂ : ℕ)
    (C : TauCeti.LinearCode F (Fin n)) :
    IsTwoBurstRecoverable b₁ b₂ C =
      ∀ E : Set (Fin n), IsTwoBurstPattern n b₁ b₂ E → IsSubsetRecoverableFromCompl C E := rfl

/-- Antitonicity of `IsTwoBurstRecoverable` under subcode inclusion `C' ≤ C`. -/
theorem IsTwoBurstRecoverable.anti_code {F : Type*} [Field F] {n b₁ b₂ : ℕ}
    {C' C : TauCeti.LinearCode F (Fin n)} (h : IsTwoBurstRecoverable b₁ b₂ C) (hle : C' ≤ C) :
    IsTwoBurstRecoverable b₁ b₂ C' := by
  intro E hE
  rw [isSubsetRecoverableFromCompl_def]
  intro j hj
  have hEj := h E hE
  rw [isSubsetRecoverableFromCompl_def] at hEj
  exact (hEj j hj).anti_code hle

/-- Every two-burst pattern recoverable by `H.checkedBy` indexes linearly independent columns of
`H`. -/
theorem IsTwoBurstRecoverable.linearIndepOn_col {F ρ : Type*} [Field F] {n b₁ b₂ : ℕ}
    {H : Matrix ρ (Fin n) F} (h : IsTwoBurstRecoverable b₁ b₂ H.checkedBy)
    {E : Set (Fin n)} (hE : IsTwoBurstPattern n b₁ b₂ E) :
    LinearIndepOn F H.col E :=
  isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col.mp (h E hE)

/-- A cyclic `(b₁, b₂)` two-burst pattern allows both bursts to wrap around modulo `n`. -/
def IsCyclicTwoBurstPattern (n b₁ b₂ : ℕ) (E : Set (Fin n)) : Prop :=
  ∃ i₁ i₂ : ℕ, E ⊆ cyclicBurstSet n i₁ b₁ ∪ cyclicBurstSet n i₂ b₂

/-- Explicit unfolding equation for `IsCyclicTwoBurstPattern`. -/
theorem isCyclicTwoBurstPattern_def (n b₁ b₂ : ℕ) (E : Set (Fin n)) :
    IsCyclicTwoBurstPattern n b₁ b₂ E =
      ∃ i₁ i₂ : ℕ, E ⊆ cyclicBurstSet n i₁ b₁ ∪ cyclicBurstSet n i₂ b₂ := rfl

/-- Cyclic `(b₁, b₂)` two-burst recoverability of a linear block code `C`. -/
def IsCyclicTwoBurstRecoverable {F : Type*} [Field F] {n : ℕ} (b₁ b₂ : ℕ)
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  ∀ E : Set (Fin n), IsCyclicTwoBurstPattern n b₁ b₂ E → IsSubsetRecoverableFromCompl C E

/-- Explicit unfolding equation for `IsCyclicTwoBurstRecoverable`. -/
theorem isCyclicTwoBurstRecoverable_def {F : Type*} [Field F] {n : ℕ} (b₁ b₂ : ℕ)
    (C : TauCeti.LinearCode F (Fin n)) :
    IsCyclicTwoBurstRecoverable b₁ b₂ C =
      ∀ E : Set (Fin n), IsCyclicTwoBurstPattern n b₁ b₂ E →
        IsSubsetRecoverableFromCompl C E := rfl

/-- Cyclic two-burst recoverability implies ordinary two-burst recoverability. -/
theorem IsCyclicTwoBurstRecoverable.to_isTwoBurstRecoverable {F : Type*} [Field F]
    {n b₁ b₂ : ℕ} {C : TauCeti.LinearCode F (Fin n)}
    (h : IsCyclicTwoBurstRecoverable b₁ b₂ C) : IsTwoBurstRecoverable b₁ b₂ C := by
  rintro E ⟨i₁, i₂, hsub⟩
  exact h E ⟨i₁, i₂, hsub.trans (Set.union_subset_union
    (burstSet_subset_cyclicBurstSet n i₁ b₁) (burstSet_subset_cyclicBurstSet n i₂ b₂))⟩

/-- A one-or-other cyclic `(b₁, b₂)` two-burst pattern allows either the length-`b₁` burst to wrap
around modulo `n` (with the length-`b₂` burst contiguous) or the length-`b₂` burst to wrap around
modulo `n` (with the length-`b₁` burst contiguous), matching Remark 1 (lines 407–410). -/
def IsOneOrOtherCyclicTwoBurstPattern (n b₁ b₂ : ℕ) (E : Set (Fin n)) : Prop :=
  (∃ i₁ i₂ : ℕ, E ⊆ cyclicBurstSet n i₁ b₁ ∪ burstSet n i₂ b₂) ∨
    (∃ i₁ i₂ : ℕ, E ⊆ burstSet n i₁ b₁ ∪ cyclicBurstSet n i₂ b₂)

/-- Explicit unfolding equation for `IsOneOrOtherCyclicTwoBurstPattern`. -/
theorem isOneOrOtherCyclicTwoBurstPattern_def (n b₁ b₂ : ℕ) (E : Set (Fin n)) :
    IsOneOrOtherCyclicTwoBurstPattern n b₁ b₂ E =
      ((∃ i₁ i₂ : ℕ, E ⊆ cyclicBurstSet n i₁ b₁ ∪ burstSet n i₂ b₂) ∨
        (∃ i₁ i₂ : ℕ, E ⊆ burstSet n i₁ b₁ ∪ cyclicBurstSet n i₂ b₂)) := rfl

/-- Recoverability from all one-or-other cyclic `(b₁, b₂)` two-burst patterns. -/
def IsOneOrOtherCyclicTwoBurstRecoverable {F : Type*} [Field F] {n : ℕ} (b₁ b₂ : ℕ)
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  ∀ E : Set (Fin n), IsOneOrOtherCyclicTwoBurstPattern n b₁ b₂ E →
    IsSubsetRecoverableFromCompl C E

/-- Explicit unfolding equation for `IsOneOrOtherCyclicTwoBurstRecoverable`. -/
theorem isOneOrOtherCyclicTwoBurstRecoverable_def {F : Type*} [Field F] {n : ℕ} (b₁ b₂ : ℕ)
    (C : TauCeti.LinearCode F (Fin n)) :
    IsOneOrOtherCyclicTwoBurstRecoverable b₁ b₂ C =
      ∀ E : Set (Fin n), IsOneOrOtherCyclicTwoBurstPattern n b₁ b₂ E →
        IsSubsetRecoverableFromCompl C E := rfl

/-- Cyclic two-burst recoverability implies one-or-other cyclic two-burst recoverability. -/
theorem IsCyclicTwoBurstRecoverable.to_isOneOrOtherCyclicTwoBurstRecoverable {F : Type*} [Field F]
    {n b₁ b₂ : ℕ} {C : TauCeti.LinearCode F (Fin n)}
    (h : IsCyclicTwoBurstRecoverable b₁ b₂ C) : IsOneOrOtherCyclicTwoBurstRecoverable b₁ b₂ C := by
  intro E hE
  refine h E ?_
  rcases hE with ⟨i₁, i₂, hsub⟩ | ⟨i₁, i₂, hsub⟩
  · exact ⟨i₁, i₂, hsub.trans (Set.union_subset_union_right _
      (burstSet_subset_cyclicBurstSet n i₂ b₂))⟩
  · exact ⟨i₁, i₂, hsub.trans (Set.union_subset_union_left _
      (burstSet_subset_cyclicBurstSet n i₁ b₁))⟩

/-- One-or-other cyclic two-burst recoverability implies ordinary two-burst recoverability. -/
theorem IsOneOrOtherCyclicTwoBurstRecoverable.to_isTwoBurstRecoverable {F : Type*} [Field F]
    {n b₁ b₂ : ℕ} {C : TauCeti.LinearCode F (Fin n)}
    (h : IsOneOrOtherCyclicTwoBurstRecoverable b₁ b₂ C) : IsTwoBurstRecoverable b₁ b₂ C := by
  rintro E ⟨i₁, i₂, hsub⟩
  exact h E (Or.inl ⟨i₁, i₂, hsub.trans (Set.union_subset_union_left _
    (burstSet_subset_cyclicBurstSet n i₁ b₁))⟩)

/-- A burst-plus-random `(b, e)` erasure pattern consists of a burst of length at most `b`
together with at most `e` arbitrary additional erasures. -/
def IsBurstPlusRandomPattern (n b e : ℕ) (E : Set (Fin n)) : Prop :=
  ∃ i₀ : ℕ, (E \ burstSet n i₀ b).ncard ≤ e

/-- Explicit unfolding equation for `IsBurstPlusRandomPattern`. -/
theorem isBurstPlusRandomPattern_def (n b e : ℕ) (E : Set (Fin n)) :
    IsBurstPlusRandomPattern n b e E = ∃ i₀ : ℕ, (E \ burstSet n i₀ b).ncard ≤ e := rfl

/-- A linear block code `C` is `(b, e)` burst-plus-random recoverable if it recovers from every
`(b, e)` burst-plus-random erasure pattern. -/
def IsBurstPlusRandomRecoverable {F : Type*} [Field F] {n : ℕ} (b e : ℕ)
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  ∀ E : Set (Fin n), IsBurstPlusRandomPattern n b e E → IsSubsetRecoverableFromCompl C E

/-- Explicit unfolding equation for `IsBurstPlusRandomRecoverable`. -/
theorem isBurstPlusRandomRecoverable_def {F : Type*} [Field F] {n : ℕ} (b e : ℕ)
    (C : TauCeti.LinearCode F (Fin n)) :
    IsBurstPlusRandomRecoverable b e C =
      ∀ E : Set (Fin n), IsBurstPlusRandomPattern n b e E → IsSubsetRecoverableFromCompl C E := rfl

/-- A `(b, 1)` two-burst pattern is the same as a `(b, 1)` burst-plus-random pattern. -/
theorem isTwoBurstPattern_iff_isBurstPlusRandomPattern_one (n b : ℕ) (E : Set (Fin n)) :
    IsTwoBurstPattern n b 1 E ↔ IsBurstPlusRandomPattern n b 1 E := by
  constructor
  · rintro ⟨i₁, i₂, hsub⟩
    refine ⟨i₁, ?_⟩
    have hdiff : E \ burstSet n i₁ b ⊆ burstSet n i₂ 1 := by
      intro x ⟨hxE, hx1⟩
      exact (hsub hxE).resolve_left hx1
    exact (Set.ncard_le_ncard hdiff (Set.toFinite _)).trans (ncard_burstSet_one_le n i₂)
  · rintro ⟨i₀, hcard⟩
    rcases (Set.ncard_le_one_iff_eq (Set.toFinite (E \ burstSet n i₀ b))).mp hcard with
      hempty | ⟨x, hx⟩
    · refine ⟨i₀, n, fun y hy ↦ ?_⟩
      by_cases hy0 : y ∈ burstSet n i₀ b
      · exact Or.inl hy0
      · exfalso
        have hy_diff : y ∈ E \ burstSet n i₀ b := ⟨hy, hy0⟩
        rw [hempty] at hy_diff
        exact hy_diff
    · refine ⟨i₀, x.1, fun y hy ↦ ?_⟩
      by_cases hy0 : y ∈ burstSet n i₀ b
      · exact Or.inl hy0
      · have hy_eq : y = x := by
          have hy_diff : y ∈ E \ burstSet n i₀ b := ⟨hy, hy0⟩
          rwa [hx, Set.mem_singleton_iff] at hy_diff
        exact Or.inr (by rw [hy_eq, burstSet_one_eq_singleton x.2]; exact Set.mem_singleton x)

/-- Equivalence between `(b, 1)` two-burst recoverability and `(b, 1)` burst-plus-random
recoverability. -/
theorem isTwoBurstRecoverable_iff_isBurstPlusRandomRecoverable {F : Type*} [Field F]
    {n b : ℕ} (C : TauCeti.LinearCode F (Fin n)) :
    IsTwoBurstRecoverable b 1 C ↔ IsBurstPlusRandomRecoverable b 1 C := by
  simp only [isTwoBurstRecoverable_def, isBurstPlusRandomRecoverable_def,
    isTwoBurstPattern_iff_isBurstPlusRandomPattern_one]

/-- Any `(b₁, b₂)`-code of length `n ≥ b₁ + b₂` has dimension at most `n - (b₁ + b₂)`. -/
theorem finrank_le_sub_of_isTwoBurstRecoverable {F : Type*} [Field F] {n b₁ b₂ : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (h : IsTwoBurstRecoverable b₁ b₂ C) (hle : b₁ + b₂ ≤ n) :
    Module.finrank F C ≤ n - (b₁ + b₂) := by
  let E : Set (Fin n) := {i : Fin n | i.1 < b₁ + b₂}
  have hpat : IsTwoBurstPattern n b₁ b₂ E := by
    refine ⟨0, b₁, fun i hi ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, E] at hi
    by_cases hi1 : i.1 < b₁
    · exact Or.inl ⟨Nat.zero_le _, by simpa using hi1⟩
    · exact Or.inr ⟨by omega, hi⟩
  have hrec : IsSubsetRecoverableFromCompl C E := h E hpat
  let proj : C →ₗ[F] (Fin (n - (b₁ + b₂)) → F) :=
    { toFun := fun c i ↦ c.1 ⟨b₁ + b₂ + i.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective proj := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    apply Subtype.ext
    refine hrec.eq_zero c.2 fun i hi ↦ ?_
    have hi_ge : b₁ + b₂ ≤ i.1 := by simpa [E] using hi
    have hidx : (⟨b₁ + b₂ + (i.1 - (b₁ + b₂)), by have := i.2; omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp only; omega)
    have hval := congr_fun hc ⟨i.1 - (b₁ + b₂), by have := i.2; omega⟩
    simpa [proj, hidx] using hval
  have hfin := LinearMap.finrank_range_of_inj hinj
  calc Module.finrank F C = Module.finrank F (LinearMap.range proj) := hfin.symm
    _ ≤ Module.finrank F (Fin (n - (b₁ + b₂)) → F) := Submodule.finrank_le _
    _ = n - (b₁ + b₂) := by simp

end NotationAndBursts

end Papers.arxiv_2405_06621
