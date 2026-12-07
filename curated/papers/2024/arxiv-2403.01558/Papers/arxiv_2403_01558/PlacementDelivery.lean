module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Lampiris, Giuseppe Caire,
   "Adapt or Wait: Quality Adaptation for Cache-aided Channels", arXiv:2403.01558 (v1),
   https://arxiv.org/abs/2403.01558. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01558.Defs
public import Mathlib.Data.Finset.Powerset

public section

namespace Papers.arxiv_2403_01558

open Finset

/-!
# Placement, Multicast Delivery, and Load Identities

This module formalizes the Maddah-Ali–Niesen uncoded prefetching placement, scalable multicast
XOR coding and lossless decoding, sub-signal assignment and user coverage, and the exact
combinatorial sub-signal and cumulative information load identities from:

- Eleftherios Lampiris and Giuseppe Caire, *Adapt or Wait: Quality Adaptation for Cache-aided
  Channels*, `arXiv:2403.01558v1` (Section IV-A and Appendix C, Equations (15)–(20) and (28)–(33)).
-/

/-! ## MAN Uncoded Cache Placement (Section IV-A, Equation (15)) -/

/-- Set of all `t`-element user subsets `τ ⊆ [K]` indexing subfiles `W^n_τ` of each file
(Section IV-A, line 472). -/
@[expose, nolint defsWithUnderscore] def subfileIndices (K t : ℕ) : Finset (Finset (Fin K)) :=
  Finset.powersetCard t (Finset.univ : Finset (Fin K))

theorem subfileIndices_def (K t : ℕ) :
    subfileIndices K t = Finset.powersetCard t (Finset.univ : Finset (Fin K)) := rfl

@[simp]
theorem mem_subfileIndices {K t : ℕ} {τ : Finset (Fin K)} :
    τ ∈ subfileIndices K t ↔ τ.card = t := by
  simp [subfileIndices_def]

/-- Total number of subfiles per file equals `choose K t` (Section IV-A, line 472). -/
theorem card_subfileIndices (K t : ℕ) :
    (subfileIndices K t).card = Nat.choose K t := by
  rw [subfileIndices_def, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Subfile index tuples `τ` cached at user `k : Fin K`, corresponding to `Z_k` in Equation (15). -/
@[expose, nolint defsWithUnderscore] def userCache (K t : ℕ) (k : Fin K) :
    Finset (Finset (Fin K)) :=
  (subfileIndices K t).filter (fun τ => k ∈ τ)

theorem userCache_def (K t : ℕ) (k : Fin K) :
    userCache K t k = (subfileIndices K t).filter (fun τ => k ∈ τ) := rfl

@[simp]
theorem mem_userCache {K t : ℕ} {k : Fin K} {τ : Finset (Fin K)} :
    τ ∈ userCache K t k ↔ τ.card = t ∧ k ∈ τ := by
  simp [userCache_def]

/-- Each user caches `choose (K - 1) (t - 1)` subfiles per library file when `1 ≤ t ≤ K`
(Section IV-A, Equation (15)). -/
theorem card_userCache {K t : ℕ} (ht1 : 1 ≤ t) (htK : t ≤ K) (k : Fin K) :
    (userCache K t k).card = Nat.choose (K - 1) (t - 1) := by
  have hK1 : 1 ≤ K := le_trans ht1 htK
  have hbij :
      (Finset.powersetCard (t - 1) ((Finset.univ : Finset (Fin K)).erase k)).card =
        (userCache K t k).card := by
    refine Finset.card_bij (fun τ _ => insert k τ) ?_ ?_ ?_
    · intro τ hτ
      rw [Finset.mem_powersetCard] at hτ
      have hkτ : k ∉ τ := fun hk => (Finset.notMem_erase k Finset.univ) (hτ.1 hk)
      rw [mem_userCache, Finset.card_insert_of_notMem hkτ, hτ.2]
      exact ⟨by omega, Finset.mem_insert_self k τ⟩
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      rw [Finset.mem_powersetCard] at hτ₁ hτ₂
      have hk₁ : k ∉ τ₁ := fun hk => (Finset.notMem_erase k Finset.univ) (hτ₁.1 hk)
      have hk₂ : k ∉ τ₂ := fun hk => (Finset.notMem_erase k Finset.univ) (hτ₂.1 hk)
      have her := congrArg (fun s : Finset (Fin K) => s.erase k) heq
      simpa [Finset.erase_insert hk₁, Finset.erase_insert hk₂] using her
    · intro τ hτ
      rw [mem_userCache] at hτ
      refine ⟨τ.erase k, ?_, Finset.insert_erase hτ.2⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem hτ.2, hτ.1]
  have her_card : ((Finset.univ : Finset (Fin K)).erase k).card + 1 = K := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_add_cancel hK1
  rw [← hbij, Finset.card_powersetCard, Nat.eq_sub_of_add_eq her_card]

/-- When `t = 0` (uncached setting), every user caches `0` subfiles (`userCache K 0 k = ∅`). -/
theorem card_userCache_zero {K : ℕ} (k : Fin K) :
    (userCache K 0 k).card = 0 := by
  have hemp : userCache K 0 k = ∅ := by
    ext τ
    simp only [mem_userCache, Finset.notMem_empty, iff_false, not_and]
    intro hcard hk
    rw [Finset.card_eq_zero.mp hcard] at hk
    exact Finset.notMem_empty k hk
  rw [hemp, Finset.card_empty]

/-! ## Scalable Bitstrings and Lossless Multicast XOR Decoding (Section IV-A, Equation (16)) -/

/-- Bitstring of length `F` representing a scalable subfile layer `W^{n, q_m}_τ`
(Section II, line 295, and Section IV-A, line 500). -/
@[expose, nolint defsWithUnderscore] def SubfileBits (F : ℕ) : Type :=
  Fin F → Bool

theorem SubfileBits_def (F : ℕ) : SubfileBits F = (Fin F → Bool) := rfl

/-- Bitwise XOR `⊕` on `F`-bit subfile segments (Section IV-A, line 479). -/
@[expose, nolint defsWithUnderscore] def xorBits {F : ℕ} (a b : SubfileBits F) : SubfileBits F :=
  fun i => Bool.xor (a i) (b i)

theorem xorBits_def {F : ℕ} (a b : SubfileBits F) :
    xorBits a b = fun i => Bool.xor (a i) (b i) := rfl

@[simp]
theorem xorBits_apply {F : ℕ} (a b : SubfileBits F) (i : Fin F) :
    xorBits a b i = Bool.xor (a i) (b i) := rfl

theorem xorBits_comm {F : ℕ} (a b : SubfileBits F) :
    xorBits a b = xorBits b a := by
  funext i
  exact Bool.xor_comm (a i) (b i)

theorem xorBits_assoc {F : ℕ} (a b c : SubfileBits F) :
    xorBits (xorBits a b) c = xorBits a (xorBits b c) := by
  funext i
  exact Bool.xor_assoc (a i) (b i) (c i)

private theorem xorBits_zero {F : ℕ} (a : SubfileBits F) :
    xorBits a (fun _ => false) = a := by
  funext i
  exact Bool.xor_false (a i)

private theorem zero_xorBits {F : ℕ} (a : SubfileBits F) :
    xorBits (fun _ => false) a = a := by
  funext i
  exact Bool.false_xor (a i)

private theorem xorBits_self {F : ℕ} (a : SubfileBits F) :
    xorBits a a = fun _ => false := by
  funext i
  exact Bool.xor_self (a i)

@[simp]
theorem xorBits_cancel_left {F : ℕ} (a b : SubfileBits F) :
    xorBits a (xorBits a b) = b := by
  rw [← xorBits_assoc, xorBits_self, zero_xorBits]

@[simp]
theorem xorBits_cancel_right {F : ℕ} (a b : SubfileBits F) :
    xorBits (xorBits a b) b = a := by
  rw [xorBits_assoc, xorBits_self, xorBits_zero]

/-- Finite-set bitwise XOR fold `⨁_{x ∈ s} f x` over a `Finset`. -/
@[expose, nolint defsWithUnderscore] def xorFinset {α : Type*} {F : ℕ} (s : Finset α)
    (f : α → SubfileBits F) : SubfileBits F :=
  Finset.fold (op := @xorBits F) (hc := ⟨xorBits_comm⟩) (ha := ⟨xorBits_assoc⟩)
    (fun _ => false) f s

theorem xorFinset_def {α : Type*} {F : ℕ} (s : Finset α) (f : α → SubfileBits F) :
    xorFinset s f =
      Finset.fold (op := @xorBits F) (hc := ⟨xorBits_comm⟩) (ha := ⟨xorBits_assoc⟩)
        (fun _ => false) f s := rfl

private theorem xorFinset_empty {α : Type*} {F : ℕ} (f : α → SubfileBits F) :
    xorFinset (∅ : Finset α) f = fun _ => false := by
  rw [xorFinset_def]
  exact Finset.fold_empty (op := @xorBits F) (hc := ⟨xorBits_comm⟩) (ha := ⟨xorBits_assoc⟩)

theorem xorFinset_insert {α : Type*} [DecidableEq α] {F : ℕ} {a : α} {s : Finset α}
    (ha : a ∉ s) (f : α → SubfileBits F) :
    xorFinset (insert a s) f = xorBits (f a) (xorFinset s f) := by
  rw [xorFinset_def, xorFinset_def]
  exact Finset.fold_insert (op := @xorBits F) (hc := ⟨xorBits_comm⟩)
    (ha := ⟨xorBits_assoc⟩) ha

theorem xorFinset_erase {α : Type*} [DecidableEq α] {F : ℕ} {a : α} {s : Finset α}
    (ha : a ∈ s) (f : α → SubfileBits F) :
    xorFinset s f = xorBits (f a) (xorFinset (s.erase a) f) := by
  conv_lhs => rw [← Finset.insert_erase ha]
  exact xorFinset_insert (Finset.notMem_erase a s) f

/-- Multicast XOR message `X_σ^{q_m} = ⨁_{k ∈ σ} W^{d_k, q_m}_{σ \ {k}}` formed for user
subset `σ` at quality layer `m` (Section IV-A, Equation (16) and line 503). -/
@[expose, nolint defsWithUnderscore] def multicastMsg {K N F : ℕ}
    (W : Fin N → Fin K → Finset (Fin K) → SubfileBits F)
    (d : Fin K → Fin N) (m : Fin K) (σ : Finset (Fin K)) : SubfileBits F :=
  xorFinset σ (fun k => W (d k) m (σ.erase k))

theorem multicastMsg_def {K N F : ℕ}
    (W : Fin N → Fin K → Finset (Fin K) → SubfileBits F)
    (d : Fin K → Fin N) (m : Fin K) (σ : Finset (Fin K)) :
    multicastMsg W d m σ = xorFinset σ (fun k => W (d k) m (σ.erase k)) := rfl

/-- Every interfering term `σ \ {j}` (`j ∈ σ \ {k}`) in `X_σ^{q_m}` belongs to user `k`'s
cache `userCache K t k` whenever `|σ| = t + 1` and `k ∈ σ`. -/
theorem cached_subfile_for_multicast {K t : ℕ} {σ : Finset (Fin K)}
    (hσ : σ ∈ Finset.powersetCard (t + 1) Finset.univ) {k j : Fin K}
    (hk : k ∈ σ) (hj : j ∈ σ.erase k) :
    σ.erase j ∈ userCache K t k := by
  rw [Finset.mem_powersetCard] at hσ
  rw [Finset.mem_erase] at hj
  rw [mem_userCache, Finset.card_erase_of_mem hj.2, hσ.2]
  exact ⟨by omega, Finset.mem_erase.mpr ⟨Ne.symm hj.1, hk⟩⟩

/-- Lossless multicast XOR decoding: for every user `k ∈ σ`, XORing `multicastMsg W d m σ`
with the cached subfiles `{W (d j) m (σ.erase j) | j ∈ σ.erase k}` recovers the desired
subfile `W (d k) m (σ.erase k)` (Section IV-A, Equation (16)). -/
theorem multicastMsg_decode {K N F : ℕ}
    (W : Fin N → Fin K → Finset (Fin K) → SubfileBits F)
    (d : Fin K → Fin N) (m : Fin K) {σ : Finset (Fin K)} {k : Fin K} (hk : k ∈ σ) :
    xorBits (multicastMsg W d m σ)
      (xorFinset (σ.erase k) (fun j => W (d j) m (σ.erase j))) =
      W (d k) m (σ.erase k) := by
  rw [multicastMsg_def, xorFinset_erase hk]
  exact xorBits_cancel_right _ _

/-! ## Sub-Signal Assignment and User Coverage (Section IV-A, Lines 506–531) -/

/-- Superposition sub-signal `x_n` (`n : Fin K`) carrying multicast message `X_σ^{q_m}`:
selects the earliest user `n ∈ σ` needing quality layer `m` (`m ≤ n`), or `none` if no user
in `σ` requires layer `m` (Section IV-A, lines 509–525). -/
@[expose, nolint defsWithUnderscore] def assignedSubsignal {K : ℕ} (σ : Finset (Fin K))
    (m : Fin K) : Option (Fin K) :=
  let S := σ.filter (fun k => m ≤ k)
  if h : S.Nonempty then some (S.min' h) else none

theorem assignedSubsignal_def {K : ℕ} (σ : Finset (Fin K)) (m : Fin K) :
    assignedSubsignal σ m =
      (let S := σ.filter (fun k => m ≤ k)
       if h : S.Nonempty then some (S.min' h) else none) := rfl

/-- Characterization of `assignedSubsignal σ m = some n`: `n` is the minimum element of `σ`
with `m ≤ n`. -/
theorem assignedSubsignal_spec {K : ℕ} (σ : Finset (Fin K)) (m n : Fin K) :
    assignedSubsignal σ m = some n ↔
      n ∈ σ ∧ m ≤ n ∧ ∀ k ∈ σ, m ≤ k → n ≤ k := by
  rw [assignedSubsignal_def]
  dsimp only
  constructor
  · intro h
    split_ifs at h with hne
    injection h with hmin
    subst hmin
    have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    refine ⟨hmem.1, hmem.2, fun k hk hmk => ?_⟩
    exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨hk, hmk⟩)
  · rintro ⟨hn, hmn, hmin⟩
    have hne : (σ.filter (fun k => m ≤ k)).Nonempty :=
      ⟨n, Finset.mem_filter.mpr ⟨hn, hmn⟩⟩
    rw [dite_eq_left hne]
    congr 1
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le _ n (Finset.mem_filter.mpr ⟨hn, hmn⟩)
    · have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      exact hmin _ hmem.1 hmem.2

/-- Every user `k : Fin K`, missing subfile `τ ∈ subfileIndices K t` (`k ∉ τ`), and desired
quality layer `m ≤ k` is served by the multicast message for `σ = insert k τ` transmitted in
some sub-signal `n ≤ k` decodable by user `k` (Section IV-A, lines 510–513). -/
theorem multicast_coverage {K t : ℕ} (k : Fin K) {τ : Finset (Fin K)}
    (hτ : τ ∈ subfileIndices K t) (hkτ : k ∉ τ) {m : Fin K} (hmk : m ≤ k) :
    let σ := insert k τ
    σ ∈ Finset.powersetCard (t + 1) Finset.univ ∧
      k ∈ σ ∧ σ.erase k = τ ∧
      ∃ n : Fin K, n ≤ k ∧ assignedSubsignal σ m = some n := by
  dsimp only
  rw [mem_subfileIndices] at hτ
  have hσcard : (insert k τ).card = t + 1 := by
    rw [Finset.card_insert_of_notMem hkτ, hτ]
  have hσmem : insert k τ ∈ Finset.powersetCard (t + 1) Finset.univ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hσcard⟩
  refine ⟨hσmem, Finset.mem_insert_self k τ, Finset.erase_insert hkτ, ?_⟩
  let S := (insert k τ).filter (fun j => m ≤ j)
  have hne : S.Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_insert_self k τ, hmk⟩⟩
  refine ⟨S.min' hne, ?_, ?_⟩
  · exact Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_insert_self k τ, hmk⟩)
  · rw [assignedSubsignal_def]
    exact dite_eq_left hne

/-! ## Exact Sub-Signal Load Identity (Section IV-A, Eq. (17) & Appendix C, Eq. (28)) -/

/-- Number of `(t + 1)`-subsets `σ ⊆ [K]` assigned to sub-signal `n` at quality layer `m ≤ n`
equals `choose (K - (n + 1) + m) t`. -/
private theorem card_assigned_eq_choose {K t : ℕ} {n m : Fin K} (hmn : m ≤ n) :
    ((Finset.powersetCard (t + 1) (Finset.univ : Finset (Fin K))).filter
      (fun σ => assignedSubsignal σ m = some n)).card =
      Nat.choose (K - (n.1 + 1) + m.1) t := by
  let A : Finset (Fin K) := Finset.univ.filter (fun k => k < m ∨ n < k)
  have hA_eq : A = (Finset.univ : Finset (Fin K)) \ Finset.Icc m n := by
    ext k
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_Icc, not_and_or, not_le]
  have hIcc_card : (Finset.Icc m n).card = n.1 + 1 - m.1 := by
    have hbij : (Finset.Icc m n).card = (Finset.Icc m.1 n.1).card := by
      refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        exact ⟨Fin.val_le_of_le hk.1, Fin.val_le_of_le hk.2⟩
      · intro k₁ _ k₂ _ h
        exact Fin.ext h
      · intro x hx
        rw [Finset.mem_Icc] at hx
        refine ⟨⟨x, by omega⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Fin.mk_le_mk.mpr hx.1
        · exact Fin.mk_le_mk.mpr hx.2
    rw [hbij, Nat.card_Icc]
  have hA_card : A.card = K - (n.1 + 1) + m.1 := by
    rw [hA_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hIcc_card]
    have hmn' : m.1 ≤ n.1 := Fin.val_le_of_le hmn
    have hnK : n.1 < K := n.2
    omega
  have hbij :
      (Finset.powersetCard t A).card =
        ((Finset.powersetCard (t + 1) (Finset.univ : Finset (Fin K))).filter
          (fun σ => assignedSubsignal σ m = some n)).card := by
    refine Finset.card_bij (fun τ _ => insert n τ) ?_ ?_ ?_
    · intro τ hτ
      rw [Finset.mem_powersetCard] at hτ
      have hnτ : n ∉ τ := by
        intro hn
        have hmem := Finset.mem_filter.mp (hτ.1 hn)
        rcases hmem.2 with hlt | hgt
        · exact not_lt_of_ge hmn hlt
        · exact lt_irrefl n hgt
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hnτ, hτ.2]
      · rw [assignedSubsignal_spec]
        refine ⟨Finset.mem_insert_self n τ, hmn, fun k hk hmk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hkτ
        · exact le_rfl
        · have hmem := Finset.mem_filter.mp (hτ.1 hkτ)
          rcases hmem.2 with hlt | hgt
          · exact False.elim (not_lt_of_ge hmk hlt)
          · exact le_of_lt hgt
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      rw [Finset.mem_powersetCard] at hτ₁ hτ₂
      have hn₁ : n ∉ τ₁ := by
        intro hn
        rcases (Finset.mem_filter.mp (hτ₁.1 hn)).2 with hlt | hgt
        · exact not_lt_of_ge hmn hlt
        · exact lt_irrefl n hgt
      have hn₂ : n ∉ τ₂ := by
        intro hn
        rcases (Finset.mem_filter.mp (hτ₂.1 hn)).2 with hlt | hgt
        · exact not_lt_of_ge hmn hlt
        · exact lt_irrefl n hgt
      have her := congrArg (fun s : Finset (Fin K) => s.erase n) heq
      simpa [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using her
    · intro σ hσ
      rw [Finset.mem_filter, Finset.mem_powersetCard, assignedSubsignal_spec] at hσ
      rcases hσ with ⟨⟨_, hσcard⟩, hnσ, _, hmin⟩
      refine ⟨σ.erase n, ?_, Finset.insert_erase hnσ⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun k hk => ?_, ?_⟩
      · rw [Finset.mem_erase] at hk
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ k, ?_⟩
        by_cases hmk : m ≤ k
        · right
          exact lt_of_le_of_ne (hmin k hk.2 hmk) (Ne.symm hk.1)
        · left
          exact lt_of_not_ge hmk
      · rw [Finset.card_erase_of_mem hnσ, hσcard]
        omega
  rw [← hbij, Finset.card_powersetCard, hA_card]

/-- Pascal step helper for the Abel summation identity. -/
private theorem choose_add_sum_Ico {t : ℕ} (ht1 : 1 ≤ t) (C r : ℕ) :
    Nat.choose C t + ∑ i ∈ Finset.Ico 1 (r + 1), Nat.choose (C + i - 1) (t - 1) =
      Nat.choose (C + r) t := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1), ← add_assoc, ih]
    have hidx : C + (r + 1) - 1 = C + r := by omega
    rw [hidx]
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    have hadd : C + (r + 1) = (C + r) + 1 := by omega
    rw [hadd, Nat.choose_succ_succ (C + r) t']
    ring

/-- Abel summation by parts rewriting `∑_{m=0}^r q_m choose (C + m) t` into the
`subsignalLoad` form (Appendix C, Equation (28)). -/
private theorem sum_qualityLayer_mul_choose {K t : ℕ} (ht1 : 1 ≤ t) (Q : QualityProfile K)
    (C r : ℕ) (hr : r < K) :
    ∑ m ∈ Finset.range (r + 1),
      (if hm : m < K then qualityLayer Q ⟨m, hm⟩ * (Nat.choose (C + m) t : ℝ) else 0) =
        Q.Q ⟨r, hr⟩ * (Nat.choose C t : ℝ) +
          ∑ i ∈ Finset.Ico 1 (r + 1),
            (Q.Q ⟨r, hr⟩ - qualityAt Q (i - 1)) * (Nat.choose (C + i - 1) (t - 1) : ℝ) := by
  induction r with
  | zero =>
    rw [Finset.sum_range_one, dite_eq_left hr, qualityLayer_zero, Nat.add_zero]
    simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hr, qualityLayer_succ]
    conv_rhs => rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1), qualityAt_of_lt Q (by omega)]
    have hidx1 : C + (r + 1) - 1 = C + r := by omega
    have hidx2 : C + (r + 1) = (C + r) + 1 := by omega
    have hrK : r < K := by omega
    have hsub : (⟨r + 1 - 1, hrK⟩ : Fin K) = ⟨r, hrK⟩ := Fin.ext rfl
    rw [hidx1, hidx2, hsub]
    have hpas : (Nat.choose ((C + r) + 1) t : ℝ) =
        (Nat.choose (C + r) (t - 1) : ℝ) + (Nat.choose (C + r) t : ℝ) := by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      have hc := Nat.choose_succ_succ (C + r) t'
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) hc
      push_cast at hcast
      linarith
    have hstep := choose_add_sum_Ico ht1 C r
    have hstepR := congrArg (fun n : ℕ => (n : ℝ)) hstep
    push_cast at hstepR
    have hsplit : ∑ i ∈ Finset.Ico 1 (r + 1),
        (Q.Q ⟨r + 1, hr⟩ - qualityAt Q (i - 1)) * (Nat.choose (C + i - 1) (t - 1) : ℝ) =
      (∑ i ∈ Finset.Ico 1 (r + 1),
        (Q.Q ⟨r, by omega⟩ - qualityAt Q (i - 1)) * (Nat.choose (C + i - 1) (t - 1) : ℝ)) +
      (Q.Q ⟨r + 1, hr⟩ - Q.Q ⟨r, by omega⟩) *
        ∑ i ∈ Finset.Ico 1 (r + 1), (Nat.choose (C + i - 1) (t - 1) : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsplit, hpas]
    linear_combination -(Q.Q ⟨r + 1, hr⟩ - Q.Q ⟨r, by omega⟩) * hstepR

/-- Exact combinatorial sub-signal load identity: summing `qualityLayer Q m` over all
`(t + 1)`-subsets `σ` and quality layers `m` assigned to sub-signal `n` equals
`subsignalLoad K t Q n` (Section IV-A, Equation (17) and Appendix C, Equation (28)). -/
theorem sum_assigned_eq_subsignalLoad {K t : ℕ} (Q : QualityProfile K) (n : Fin K) :
    ∑ σ ∈ Finset.powersetCard (t + 1) (Finset.univ : Finset (Fin K)),
      ∑ m : Fin K, (if assignedSubsignal σ m = some n then qualityLayer Q m else 0) =
        subsignalLoad K t Q n := by
  rw [Finset.sum_comm]
  have hterm : ∀ m : Fin K,
      (∑ σ ∈ Finset.powersetCard (t + 1) (Finset.univ : Finset (Fin K)),
        if assignedSubsignal σ m = some n then qualityLayer Q m else 0) =
      if m ≤ n then qualityLayer Q m * (Nat.choose (K - (n.1 + 1) + m.1) t : ℝ) else 0 := by
    intro m
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    split_ifs with hmn
    · rw [card_assigned_eq_choose hmn, mul_comm]
    · have hemp : (Finset.powersetCard (t + 1) (Finset.univ : Finset (Fin K))).filter
          (fun σ => assignedSubsignal σ m = some n) = ∅ := by
        ext σ
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ h
        rw [assignedSubsignal_spec] at h
        exact hmn h.2.1
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
  simp_rw [hterm]
  have hfin : (∑ m : Fin K,
      if m ≤ n then qualityLayer Q m * (Nat.choose (K - (n.1 + 1) + m.1) t : ℝ) else 0) =
      ∑ m ∈ Finset.range (n.1 + 1),
        (if hm : m < K then
          qualityLayer Q ⟨m, hm⟩ * (Nat.choose (K - (n.1 + 1) + m) t : ℝ)
        else 0) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ => m.1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter] at hm
      exact Finset.mem_range.mpr (by omega)
    · intro m₁ _ m₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact Fin.mk_le_mk.mpr (by omega)
    · intro m _
      rw [dite_eq_left m.2]
  rw [hfin]
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, subsignalLoad_t_zero]
    exact sum_qualityLayer_eq Q n.1 n.2
  · rw [subsignalLoad_def]
    by_cases hn0 : n.1 = 0
    · have hK0 : 0 < K := by omega
      have hn_eq : n = ⟨0, hK0⟩ := Fin.ext hn0
      subst hn_eq
      simp [hK0]
    · have hn_pos : 0 < n.1 := Nat.pos_of_ne_zero hn0
      rw [dite_eq_left hn_pos, ite_eq_left (by omega : 1 ≤ t)]
      obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hsplit : n.1 + 1 = (p + 1) + 1 := by omega
      rw [hsplit, Finset.sum_range_succ, dite_eq_left (by omega : p + 1 < K)]
      have hlast_idx : (⟨p + 1, by omega⟩ : Fin K) = n := Fin.ext hp.symm
      have hlast_bin : K - ((p + 1) + 1) + (p + 1) = K - 1 := by omega
      rw [hlast_idx, hlast_bin]
      have habel := sum_qualityLayer_mul_choose ht1 Q (K - ((p + 1) + 1)) p (by omega)
      have hpm : n.1 - 1 = p := by omega
      have hidx_eq : ∀ i ∈ Finset.Ico 1 n.1,
          (Q.Q ⟨n.1 - 1, by omega⟩ - qualityAt Q (i - 1)) *
            (Nat.choose (K - ((p + 1) + 1) + i - 1) (t - 1) : ℝ) =
          (Q.Q ⟨p, by omega⟩ - qualityAt Q (i - 1)) *
            (Nat.choose (K - ((p + 1) + 1) + i - 1) (t - 1) : ℝ) := by
        intro i _
        congr 2
        exact congrArg Q.Q (Fin.ext hpm)
      rw [Finset.sum_congr rfl hidx_eq]
      have hico_eq : Finset.Ico 1 n.1 = Finset.Ico 1 (p + 1) := by rw [hp]
      rw [hico_eq]
      have hq_eq : Q.Q ⟨n.1 - 1, by omega⟩ = Q.Q ⟨p, by omega⟩ :=
        congrArg Q.Q (Fin.ext hpm)
      rw [hq_eq]
      linarith

/-! ## Cumulative Load Identity & Two-Type Simplification
(Appendix C, Eqs. (18)–(20) & (29)–(33)) -/

/-- Inductive step helper for `sum_subsignalLoad_eq_cumulLoad`. -/
private theorem sum_subsignalLoad_eq_cumulLoad_aux {K t : ℕ} (ht1 : 1 ≤ t)
    (Q : QualityProfile K) :
    ∀ (kv : ℕ) (hkK : kv < K),
      ∑ n ∈ Finset.range (kv + 1),
        (if hn : n < K then subsignalLoad K t Q ⟨n, hn⟩ else 0) =
          cumulLoad K t Q ⟨kv, hkK⟩ := by
  intro kv
  induction kv with
  | zero =>
    intro hkK
    rw [Finset.sum_range_one, dite_eq_left hkK, subsignalLoad_zero, cumulLoad_zero]
  | succ w ih =>
    intro hkK
    rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hkK]
    have hw_top : K - (w + 1 + 1) + (w + 1) = K - 1 := by omega
    have hw_prev : K - (w + 1) + w = K - 1 := by omega
    conv_rhs =>
      rw [cumulLoad_def, Finset.sum_range_succ, qualityAt_of_lt Q hkK, hw_top]
    conv_lhs =>
      rw [cumulLoad_def, Finset.sum_range_succ, qualityAt_of_lt Q (by omega : w < K), hw_prev]
    rw [subsignalLoad_def, dite_eq_left (by omega : 0 < w + 1), ite_eq_left ht1,
      qualityLayer_succ Q w hkK]
    have hsub1 : (w + 1) - 1 = w := by omega
    have hq_w : Q.Q ⟨(w + 1) - 1, by omega⟩ = Q.Q ⟨w, by omega⟩ :=
      congrArg Q.Q (Fin.ext hsub1)
    rw [hq_w]
    have hsum_j : ∑ j ∈ Finset.range w,
        qualityAt Q j * (Nat.choose (K - (w + 1) + j) t : ℝ) =
      (∑ j ∈ Finset.range w, qualityAt Q j * (Nat.choose (K - (w + 1 + 1) + j) t : ℝ)) +
      (∑ j ∈ Finset.range w, qualityAt Q j * (Nat.choose (K - (w + 1 + 1) + j) (t - 1) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hidx : K - (w + 1) + j = (K - (w + 1 + 1) + j) + 1 := by omega
      rw [hidx]
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      have hc := Nat.choose_succ_succ (K - (w + 1 + 1) + j) t'
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) hc
      push_cast at hcast
      linear_combination qualityAt Q j * hcast
    have hico_reindex : ∑ i ∈ Finset.Ico 1 (w + 1),
        (Q.Q ⟨w, by omega⟩ - qualityAt Q (i - 1)) *
          (Nat.choose (K - (w + 1 + 1) + i - 1) (t - 1) : ℝ) =
      (Q.Q ⟨w, by omega⟩ *
        ∑ j ∈ Finset.range w, (Nat.choose (K - (w + 1 + 1) + j) (t - 1) : ℝ)) -
      (∑ j ∈ Finset.range w, qualityAt Q j * (Nat.choose (K - (w + 1 + 1) + j) (t - 1) : ℝ)) := by
      have hbij : ∑ i ∈ Finset.Ico 1 (w + 1),
          (Q.Q ⟨w, by omega⟩ - qualityAt Q (i - 1)) *
            (Nat.choose (K - (w + 1 + 1) + i - 1) (t - 1) : ℝ) =
        ∑ j ∈ Finset.range w,
          (Q.Q ⟨w, by omega⟩ - qualityAt Q j) *
            (Nat.choose (K - (w + 1 + 1) + j) (t - 1) : ℝ) := by
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Ico] at hi
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ h
          rw [Finset.mem_Ico] at hi₁ hi₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          rw [Finset.mem_Ico] at hi
          have hidx : K - (w + 1 + 1) + i - 1 = K - (w + 1 + 1) + (i - 1) := by omega
          rw [hidx]
      rw [hbij, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hhs : ∑ j ∈ Finset.range w, Nat.choose (K - (w + 1 + 1) + j) (t - 1) =
        Nat.choose (K - 2) t - Nat.choose (K - (w + 1 + 1)) t := by
      cases w with
      | zero => simp
      | succ w' =>
        have hreidx : ∑ j ∈ Finset.range (w' + 1), Nat.choose (K - (w' + 1 + 1 + 1) + j) (t - 1) =
            ∑ r ∈ Finset.Ico (K - (w' + 1 + 1 + 1)) ((K - 3) + 1), Nat.choose r (t - 1) := by
          refine Finset.sum_bij (fun j _ => K - (w' + 1 + 1 + 1) + j) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_range] at hj
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro j₁ _ j₂ _ h
            omega
          · intro r hr
            rw [Finset.mem_Ico] at hr
            refine ⟨r - (K - (w' + 1 + 1 + 1)), Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _
            rfl
        rw [hreidx, hockeyStick_Ico (by omega : K - (w' + 1 + 1 + 1) ≤ (K - 3) + 1) (t - 1)]
        have ht_succ : (t - 1) + 1 = t := by omega
        have hk_succ : (K - 3) + 1 = K - 2 := by omega
        rw [ht_succ, hk_succ]
    have hhsR : (∑ j ∈ Finset.range w, (Nat.choose (K - (w + 1 + 1) + j) (t - 1) : ℝ)) =
        (Nat.choose (K - 2) t : ℝ) - (Nat.choose (K - (w + 1 + 1)) t : ℝ) := by
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) hhs
      have hle : Nat.choose (K - (w + 1 + 1)) t ≤ Nat.choose (K - 2) t :=
        Nat.choose_le_choose t (by omega)
      push_cast [Nat.cast_sub hle] at hcast
      exact hcast
    rw [hsum_j, hico_reindex, hhsR]
    have hmid : K - (w + 1 + 1) + w = K - 2 := by omega
    calc
      (∑ x ∈ range w, qualityAt Q x * (Nat.choose (K - (w + 1 + 1) + x) t : ℝ)) +
          (∑ x ∈ range w, qualityAt Q x * (Nat.choose (K - (w + 1 + 1) + x) (t - 1) : ℝ)) +
        Q.Q ⟨w, by omega⟩ * (Nat.choose (K - 1) t : ℝ) +
        ((Q.Q ⟨w + 1, hkK⟩ - Q.Q ⟨w, by omega⟩) * (Nat.choose (K - 1) t : ℝ) +
          (Q.Q ⟨w, by omega⟩ * (Nat.choose (K - (w + 1 + 1)) t : ℝ) +
            (Q.Q ⟨w, by omega⟩ *
              ((Nat.choose (K - 2) t : ℝ) - (Nat.choose (K - (w + 1 + 1)) t : ℝ)) -
              ∑ x ∈ range w, qualityAt Q x * (Nat.choose (K - (w + 1 + 1) + x) (t - 1) : ℝ))))
        = Q.Q ⟨w + 1, hkK⟩ * (Nat.choose (K - 1) t : ℝ) +
            ((∑ x ∈ range w, qualityAt Q x * (Nat.choose (K - (w + 1 + 1) + x) t : ℝ)) +
              qualityAt Q w * (Nat.choose (K - (w + 1 + 1) + w) t : ℝ)) := by
            rw [qualityAt_of_lt Q (by omega : w < K), hmid]
            ring
      _ = Q.Q ⟨w + 1, hkK⟩ * (Nat.choose (K - 1) t : ℝ) +
            ∑ x ∈ range (w + 1), qualityAt Q x * (Nat.choose (K - (w + 1 + 1) + x) t : ℝ) := by
            rw [Finset.sum_range_succ]
      _ = (∑ x ∈ range (w + 1), qualityAt Q x * (Nat.choose (K - (w + 1 + 1) + x) t : ℝ)) +
            Q.Q ⟨w + 1, hkK⟩ * (Nat.choose (K - 1) t : ℝ) :=
            add_comm _ _

/-- Exact cumulative information load identity: summing sub-signal loads `ℓ_0 + ... + ℓ_k`
recovers `cumulLoad K t Q k` (Section IV-A, Equations (18)–(19) and Appendix C,
Equations (29)–(33)). -/
theorem sum_subsignalLoad_eq_cumulLoad {K t : ℕ} (Q : QualityProfile K) (k : Fin K) :
    ∑ n ∈ Finset.range (k.1 + 1),
      (if hn : n < K then subsignalLoad K t Q ⟨n, hn⟩ else 0) =
        cumulLoad K t Q k := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · rw [cumulLoad_def]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hjK : j < K := by omega
    rw [dite_eq_left hjK, subsignalLoad_t_zero, qualityAt_of_lt Q hjK]
    simp
  · exact sum_subsignalLoad_eq_cumulLoad_aux ht1 Q k.1 k.2

/-- Two-type cumulative load simplification: when the first `w + 1` users all receive equal
quality `q`, `cumulLoad K t Q w` simplifies via the Hockey-stick identity to
`q * (choose K (t + 1) - choose (K - (w + 1)) (t + 1))` (Section IV-A, Equation (20)). -/
theorem cumulLoad_twoType {K t : ℕ} (Q : QualityProfile K) (w : Fin K) (q : ℝ)
    (hQ : ∀ j : Fin K, j ≤ w → Q.Q j = q) :
    cumulLoad K t Q w =
      q * ((Nat.choose K (t + 1) : ℝ) - (Nat.choose (K - (w.1 + 1)) (t + 1) : ℝ)) := by
  rw [cumulLoad_def]
  have hterm : ∀ j ∈ Finset.range (w.1 + 1),
      qualityAt Q j * (Nat.choose (K - (w.1 + 1) + j) t : ℝ) =
        q * (Nat.choose (K - (w.1 + 1) + j) t : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [qualityAt_of_lt Q (by omega), hQ ⟨j, by omega⟩ (Fin.mk_le_mk.mpr (by omega))]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hhs := hockeyStick_shifted (K := K) (w := w.1 + 1) (by omega) t
  have hcast := congrArg (fun n : ℕ => (n : ℝ)) hhs
  have hle : Nat.choose (K - (w.1 + 1)) (t + 1) ≤ Nat.choose K (t + 1) :=
    Nat.choose_le_choose (t + 1) (by omega)
  push_cast [Nat.cast_sub hle] at hcast
  exact hcast

end Papers.arxiv_2403_01558
