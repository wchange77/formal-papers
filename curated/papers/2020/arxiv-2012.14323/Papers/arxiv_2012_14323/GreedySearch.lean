module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Xie, Minquan Cheng, Yongbing Zhang,
   "Freshness-Optimal Caching for Information Updating Systems with Limited Cache Storage
   Capacity", arXiv:2012.14323 (v1), https://arxiv.org/abs/2012.14323v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2012_14323.Relaxation

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Permutation-and-Composition Cache Search

Formalizes the combinatorial decomposition of capacity-feasible file-to-relay assignments
`Fin n → Fin K` into file permutations `p : Equiv.Perm (Fin n)` and capacity-bounded weak integer
compositions `c : Fin K → ℕ` summing to `n`, bridges positive compositions to Mathlib's
`Composition n`, characterizes capacity feasibility via `n ≤ ∑ k, C k`, and proves attainment and
global optimality of `greedySearchValue` over all capacity-feasible cache schemes.

## Main declarations

- `Papers.arxiv_2012_14323.IsFeasibleComposition`,
  `isFeasibleComposition_of_composition`, `exists_composition_of_pos_isFeasibleComposition`,
  `exists_isFeasibleComposition_iff`: capacity-bounded weak compositions, bridge to Mathlib's
  `Composition`, and necessary-and-sufficient existence criterion `n ≤ ∑ k, C k`.
- `Papers.arxiv_2012_14323.compPrefixSum`, `relayOfPos`, `sliceAssign`,
  `sliceAssign_isCapacityFeasible_iff`, `exists_perm_comp_eq_assign`,
  `exists_isCapacityFeasible_iff`: prefix-sum interval slicing and surjectivity onto all
  capacity-feasible assignments.
- `Papers.arxiv_2012_14323.greedySearchValue`, `le_greedySearchValue`,
  `exists_maximizer_greedySearchValue`, `afocupObj_le_greedySearchValue_weighted`,
  `greedySearchValue_weighted_eq_optRelaxedAFOCUP`: global optimality, attainment, and upper bound
  over AFOCUP.
- `Papers.arxiv_2012_14323.greedySearchValue_weighted_mono_userRate`,
  `greedySearchValue_weighted_anti_serverRate`: monotonicity of the optimal search value in user
  and server update rates.

## Source correspondence

Source file: `Freshness-2020-12-25.tex` (`arXiv:2012.14323v1`):

- Section III.C Algorithm 2 & definitions of `PS`, `CS`, `CST`: `IsFeasibleComposition`,
  `isFeasibleComposition_of_composition`, `exists_composition_of_pos_isFeasibleComposition`,
  `sliceAssign`, `exists_perm_comp_eq_assign`, `greedySearchValue`, `le_greedySearchValue`,
  `exists_maximizer_greedySearchValue`, `afocupObj_le_greedySearchValue_weighted`,
  `greedySearchValue_weighted_eq_optRelaxedAFOCUP`.
- Section IV (Tables III–IV, Figs. 5–6) & Section V:
  `greedySearchValue_weighted_mono_userRate`, `greedySearchValue_weighted_anti_serverRate`.

## Formalization Notes

See `README.md#formalization-notes` (item 4) and
`erratum4_strict_positive_composition_excludes_optimal` in `Counterexamples.lean`:
`IsFeasibleComposition` allows zero parts `0 ≤ c k ≤ C k` so relays can be left empty when
optimal, and `greedySearchValue` retains the `1 / M` normalization factor of `afocupObj`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2012_14323

section Algorithm2

/-- Capacity-bounded weak integer compositions `c : Fin K → ℕ` summing to `n`
(`0 ≤ c k ≤ C k` and `∑ k, c k = n`). -/
def IsFeasibleComposition {K : ℕ} (C : Fin K → ℕ) (n : ℕ) (c : Fin K → ℕ) : Prop :=
  (∀ k : Fin K, c k ≤ C k) ∧ ∑ k : Fin K, c k = n

/-- Unfolding formula for `IsFeasibleComposition`. -/
theorem isFeasibleComposition_def {K : ℕ} (C : Fin K → ℕ) (n : ℕ) (c : Fin K → ℕ) :
    IsFeasibleComposition C n c = ((∀ k : Fin K, c k ≤ C k) ∧ ∑ k : Fin K, c k = n) := by rfl

@[simp, grind =]
lemma isFeasibleComposition_iff {K : ℕ} {C : Fin K → ℕ} {n : ℕ} {c : Fin K → ℕ} :
    IsFeasibleComposition C n c ↔ (∀ k : Fin K, c k ≤ C k) ∧ ∑ k : Fin K, c k = n := by rfl

/-- Every capacity-bounded `Composition n` of length `K` induces a strictly positive
`IsFeasibleComposition`. -/
theorem isFeasibleComposition_of_composition {K n : ℕ} {C : Fin K → ℕ}
    (comp : Composition n) (hlen : comp.length = K)
    (hcap : ∀ k : Fin K, comp.blocksFun (k.cast hlen.symm) ≤ C k) :
    IsFeasibleComposition C n (fun k : Fin K ↦ comp.blocksFun (k.cast hlen.symm)) ∧
      ∀ k : Fin K, 0 < comp.blocksFun (k.cast hlen.symm) := by
  refine ⟨isFeasibleComposition_iff.mpr ⟨hcap, ?_⟩, fun k ↦ comp.one_le_blocksFun _⟩
  subst hlen
  simp

/-- Every strictly positive `IsFeasibleComposition` arises from a canonical `Composition n` of
length `K` via `List.ofFn`. -/
theorem exists_composition_of_pos_isFeasibleComposition {K n : ℕ} {C : Fin K → ℕ}
    {c : Fin K → ℕ} (hpos : ∀ k : Fin K, 0 < c k) (hfeas : IsFeasibleComposition C n c) :
    ∃ comp : Composition n, comp.length = K ∧ comp.blocks = List.ofFn c := by
  rw [isFeasibleComposition_iff] at hfeas
  refine ⟨{
    blocks := List.ofFn c
    blocks_pos := fun {i} hi ↦ by
      rcases List.mem_ofFn.mp hi with ⟨k, rfl⟩
      exact hpos k
    blocks_sum := by
      rw [List.sum_ofFn]
      exact hfeas.2
  }, ?_, rfl⟩
  exact List.length_ofFn

/-- A capacity-bounded weak composition summing to `n` exists if and only if total relay capacity
is at least `n`. -/
theorem exists_isFeasibleComposition_iff {K : ℕ} (C : Fin K → ℕ) (n : ℕ) :
    (∃ c : Fin K → ℕ, IsFeasibleComposition C n c) ↔ n ≤ ∑ k : Fin K, C k := by
  constructor
  · rintro ⟨c, hc⟩
    rw [isFeasibleComposition_iff] at hc
    rw [← hc.2]
    exact Finset.sum_le_sum fun k _ ↦ hc.1 k
  · induction K generalizing n with
    | zero =>
      intro hn
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero] at hn
      subst hn
      exact ⟨Fin.elim0, isFeasibleComposition_iff.mpr ⟨fun k ↦ Fin.elim0 k, by simp⟩⟩
    | succ m ih =>
      intro hn
      rw [Fin.sum_univ_castSucc] at hn
      let lastVal : ℕ := min n (C (Fin.last m))
      let rem : ℕ := n - lastVal
      have hrem : rem ≤ ∑ i : Fin m, C i.castSucc := by omega
      obtain ⟨c', hc'⟩ := ih (fun i : Fin m ↦ C i.castSucc) rem hrem
      rw [isFeasibleComposition_iff] at hc'
      refine ⟨Fin.snoc c' lastVal, isFeasibleComposition_iff.mpr ⟨?_, ?_⟩⟩
      · intro k
        refine Fin.lastCases ?_ ?_ k
        · simp only [Fin.snoc_last]
          exact Nat.min_le_right n (C (Fin.last m))
        · intro i
          simp only [Fin.snoc_castSucc]
          exact hc'.1 i
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hc'.2]
        omega

/-- Prefix sum `∑_{j < m} c j` of a composition `c : Fin K → ℕ`. -/
@[expose]
def compPrefixSum {K : ℕ} (c : Fin K → ℕ) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 < m), c j

/-- `compPrefixSum c 0 = 0`. -/
@[simp]
theorem compPrefixSum_zero {K : ℕ} (c : Fin K → ℕ) : compPrefixSum c 0 = 0 := by
  simp [compPrefixSum]

/-- `compPrefixSum c K = ∑ j : Fin K, c j`. -/
theorem compPrefixSum_eq_sum {K : ℕ} (c : Fin K → ℕ) :
    compPrefixSum c K = ∑ j : Fin K, c j := by
  simp [compPrefixSum]

/-- Recurrence `compPrefixSum c (m + 1) = compPrefixSum c m + c ⟨m, hm⟩` for `m < K`. -/
theorem compPrefixSum_succ {K : ℕ} (c : Fin K → ℕ) {m : ℕ} (hm : m < K) :
    compPrefixSum c (m + 1) = compPrefixSum c m + c ⟨m, hm⟩ := by
  have hfilt :
      Finset.univ.filter (fun j : Fin K ↦ j.1 < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin K ↦ j.1 < m)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨m, hm⟩ : Fin K) ∉ Finset.univ.filter (fun j : Fin K ↦ j.1 < m) := by
    simp
  rw [compPrefixSum, hfilt, Finset.sum_insert hnotmem, add_comm, compPrefixSum]

/-- `compPrefixSum c` is monotone nondecreasing. -/
theorem compPrefixSum_mono {K : ℕ} (c : Fin K → ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    compPrefixSum c m₁ ≤ compPrefixSum c m₂ := by
  refine Finset.sum_le_sum_of_subset ?_
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

/-- Auxiliary cardinality bound ensuring `relayOfPos c pos < K` when `pos < ∑ j, c j`. -/
theorem relayOfPos_lt_K {K : ℕ} (c : Fin K → ℕ) {pos : ℕ}
    (hpos : pos < ∑ j : Fin K, c j) :
    (Finset.univ.filter (fun j : Fin K ↦ compPrefixSum c (j.1 + 1) ≤ pos)).card < K := by
  have hK : 0 < K := by
    by_contra hK0
    have hKeq : K = 0 := Nat.eq_zero_of_not_pos hK0
    subst hKeq
    simp at hpos
  let klast : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  have hnot : klast ∉ Finset.univ.filter (fun j : Fin K ↦ compPrefixSum c (j.1 + 1) ≤ pos) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, klast, Nat.sub_add_cancel hK,
      compPrefixSum_eq_sum]
    omega
  have hsub :
      Finset.univ.filter (fun j : Fin K ↦ compPrefixSum c (j.1 + 1) ≤ pos) ⊆
        Finset.univ.erase klast := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hj), Finset.mem_univ j⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ klast), Finset.card_univ, Fintype.card_fin]
    at hcard_le
  exact Nat.lt_of_le_of_lt hcard_le (Nat.sub_lt hK Nat.one_pos)

/-- Maps a 0-based position `pos < ∑ j, c j` to the unique relay `k : Fin K` whose prefix-sum
interval `[compPrefixSum c k, compPrefixSum c (k + 1))` contains `pos`. -/
@[expose]
def relayOfPos {K : ℕ} [NeZero K] (c : Fin K → ℕ) (pos : ℕ) : Fin K :=
  if hpos : pos < ∑ j : Fin K, c j then
    ⟨(Finset.univ.filter (fun j : Fin K ↦ compPrefixSum c (j.1 + 1) ≤ pos)).card,
     relayOfPos_lt_K c hpos⟩
  else 0

/-- Interval characterization of `relayOfPos c pos = k` for `pos < ∑ j, c j`. -/
theorem relayOfPos_eq_iff {K : ℕ} [NeZero K] (c : Fin K → ℕ) {pos : ℕ}
    (hpos : pos < ∑ j : Fin K, c j) (k : Fin K) :
    relayOfPos c pos = k ↔ compPrefixSum c k.1 ≤ pos ∧ pos < compPrefixSum c (k.1 + 1) := by
  let S := Finset.univ.filter (fun j : Fin K ↦ compPrefixSum c (j.1 + 1) ≤ pos)
  have hS_init : ∀ j : Fin K, j ∈ S ↔ j.1 < S.card := by
    have hdown : ∀ a b : Fin K, a ≤ b → b ∈ S → a ∈ S := by
      intro a b hab hb
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact le_trans (compPrefixSum_mono c (Nat.add_le_add_right hab 1)) hb
    intro j
    constructor
    · intro hj
      have hsub : Finset.univ.filter (fun a : Fin K ↦ a.1 ≤ j.1) ⊆ S := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact hdown a j ha hj
      have hcard := Finset.card_le_card hsub
      have hcard_init :
          (Finset.univ.filter (fun a : Fin K ↦ a.1 ≤ j.1)).card = j.1 + 1 := by
        have hbij :
            Finset.univ.filter (fun a : Fin K ↦ a.1 ≤ j.1) =
              (Finset.range (j.1 + 1)).attachFin (fun m hm ↦ by
                rw [Finset.mem_range] at hm; omega) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
            Finset.mem_range]
          omega
        rw [hbij, Finset.card_attachFin, Finset.card_range]
      omega
    · intro hjlt
      by_contra hjnot
      have hsub : S ⊆ Finset.univ.filter (fun a : Fin K ↦ a.1 < j.1) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hjnot (hdown j a (Nat.not_lt.mp hge) ha)
      have hcard := Finset.card_le_card hsub
      have hcard_lt :
          (Finset.univ.filter (fun a : Fin K ↦ a.1 < j.1)).card = j.1 := by
        have hbij :
            Finset.univ.filter (fun a : Fin K ↦ a.1 < j.1) =
              (Finset.range j.1).attachFin (fun m hm ↦ by
                rw [Finset.mem_range] at hm; omega) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
            Finset.mem_range]
        rw [hbij, Finset.card_attachFin, Finset.card_range]
      omega
  have hrel : (relayOfPos c pos).1 = S.card := by
    simp only [relayOfPos, hpos, ↓reduceDIte, S]
  constructor
  · rintro rfl
    have hnot_self : relayOfPos c pos ∉ S := by
      rw [hS_init]
      omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_self
    refine ⟨?_, hnot_self⟩
    rcases Nat.eq_zero_or_pos (relayOfPos c pos).1 with h0 | hpos_idx
    · rw [h0, compPrefixSum_zero]
      exact Nat.zero_le pos
    · have hlt : (relayOfPos c pos).1 - 1 < K := by omega
      let prev : Fin K := ⟨(relayOfPos c pos).1 - 1, hlt⟩
      have hprev_mem : prev ∈ S := by
        rw [hS_init]
        dsimp only [prev]
        omega
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, prev,
        Nat.sub_add_cancel hpos_idx] at hprev_mem
      exact hprev_mem
  · rintro ⟨hlo, hhi⟩
    ext
    rw [hrel]
    have hnot : k ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact hhi
    have hge : S.card ≤ k.1 := Nat.not_lt.mp ((hS_init k).not.mp hnot)
    have hle : k.1 ≤ S.card := by
      rcases Nat.eq_zero_or_pos k.1 with h0 | hkpos
      · omega
      · let prev : Fin K := ⟨k.1 - 1, by omega⟩
        have hprev : prev ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, prev,
            Nat.sub_add_cancel hkpos]
          exact hlo
        have hlt := (hS_init prev).mp hprev
        dsimp only [prev] at hlt
        omega
    exact le_antisymm hge hle

/-- File-to-relay assignment induced by a file permutation `p : Equiv.Perm (Fin n)` and a
composition `c : Fin K → ℕ`, placing the `c k` files at permutation positions
`[compPrefixSum c k, compPrefixSum c (k + 1))` into relay `k`. -/
@[expose]
def sliceAssign {n K : ℕ} [NeZero K] (p : Equiv.Perm (Fin n)) (c : Fin K → ℕ)
    (f : Fin n) : Fin K :=
  relayOfPos c (p.symm f).1

/-- Unfolding formula for `sliceAssign`. -/
theorem sliceAssign_def {n K : ℕ} [NeZero K] (p : Equiv.Perm (Fin n)) (c : Fin K → ℕ)
    (f : Fin n) :
    sliceAssign p c f = relayOfPos c (p.symm f).1 := by rfl

/-- The number of files assigned to relay `k` under `sliceAssign p c` equals `c k`. -/
theorem sliceAssign_card_eq {n K : ℕ} [NeZero K] (p : Equiv.Perm (Fin n))
    {c : Fin K → ℕ} (hc : ∑ k : Fin K, c k = n) (k : Fin K) :
    (Finset.univ.filter (fun f : Fin n ↦ sliceAssign p c f = k)).card = c k := by
  have hbij :
      (Finset.univ.filter (fun f : Fin n ↦ sliceAssign p c f = k)).card =
        (Finset.univ.filter (fun pos : Fin n ↦ relayOfPos c pos.1 = k)).card := by
    refine Finset.card_bij (fun f _ ↦ p.symm f) (fun f hf ↦ ?_)
      (fun f₁ _ f₂ _ h ↦ p.symm.injective h) (fun pos hpos ↦ ?_)
    · rw [Finset.mem_filter] at hf ⊢
      exact ⟨Finset.mem_univ _, hf.2⟩
    · rw [Finset.mem_filter] at hpos
      refine ⟨p pos, ?_, p.symm_apply_apply pos⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [sliceAssign_def, hpos.2]⟩
  rw [hbij]
  have hfilt :
      Finset.univ.filter (fun pos : Fin n ↦ relayOfPos c pos.1 = k) =
        (Finset.Ico (compPrefixSum c k.1) (compPrefixSum c (k.1 + 1))).attachFin
          (fun m hm ↦ by
            rw [Finset.mem_Ico] at hm
            have hle : compPrefixSum c (k.1 + 1) ≤ compPrefixSum c K :=
              compPrefixSum_mono c (Nat.succ_le_of_lt k.2)
            rw [compPrefixSum_eq_sum, hc] at hle
            omega) := by
    ext pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
      Finset.mem_Ico]
    exact relayOfPos_eq_iff c (hc ▸ pos.2) k
  rw [hfilt, Finset.card_attachFin, Nat.card_Ico, compPrefixSum_succ c k.2,
    Nat.add_sub_cancel_left]

/-- `sliceAssign p c` is capacity-feasible iff `c k ≤ N.relayCap k` for every relay `k`. -/
theorem sliceAssign_isCapacityFeasible_iff {n M K : ℕ} [NeZero K]
    (N : CacheNetwork (Fin K) (Fin M) (Fin n))
    (p : Equiv.Perm (Fin n)) {c : Fin K → ℕ} (hc : ∑ k : Fin K, c k = n) :
    N.IsCapacityFeasible (sliceAssign p c) ↔ ∀ k : Fin K, c k ≤ N.relayCap k := by
  rw [CacheNetwork.isCapacityFeasible_def]
  simp [sliceAssign_card_eq p hc]

/-- Surjectivity of `(p, c) ↦ sliceAssign p c`: every capacity-feasible assignment
`a : Fin n → Fin K` arises as `sliceAssign p c` for some permutation `p : Equiv.Perm (Fin n)`
and capacity-bounded composition `c` with `IsFeasibleComposition N.relayCap n c`. -/
theorem exists_perm_comp_eq_assign {n M K : ℕ} [NeZero K]
    (N : CacheNetwork (Fin K) (Fin M) (Fin n))
    {a : Fin n → Fin K} (hcap : N.IsCapacityFeasible a) :
    ∃ (p : Equiv.Perm (Fin n)) (c : Fin K → ℕ),
      IsFeasibleComposition N.relayCap n c ∧ sliceAssign p c = a := by
  let c : Fin K → ℕ := fun k ↦ (Finset.univ.filter (fun f : Fin n ↦ a f = k)).card
  have hc_sum : ∑ k : Fin K, c k = n := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := a) (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin K)))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [c] using hpart.symm
  let r : Fin n → Fin n → Prop :=
    fun f g ↦ (a f).1 < (a g).1 ∨ ((a f).1 = (a g).1 ∧ f.1 ≤ g.1)
  have hr_refl : Std.Refl r := ⟨fun _ ↦ Or.inr ⟨rfl, le_rfl⟩⟩
  have hr_trans : IsTrans (Fin n) r := ⟨fun _ _ _ h1 h2 ↦ by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩⟩
  have hr_antisymm : Std.Antisymm r := ⟨fun _ _ h1 h2 ↦ by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd (e2 ▸ h1) (lt_irrefl _)
    · exact absurd (e1 ▸ h2) (lt_irrefl _)
    · exact Fin.ext (le_antisymm l1 l2)⟩
  have hr_total : Std.Total r := ⟨fun x y ↦ by
    rcases lt_trichotomy (a x).1 (a y).1 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total x.1 y.1 with hl | hr
      · exact Or.inl (Or.inr ⟨heq, hl⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hr⟩)
    · exact Or.inr (Or.inl hgt)⟩
  let L : List (Fin n) := (Finset.univ : Finset (Fin n)).sort r
  have hnodup_L : L.Nodup := Finset.sort_nodup (r := r) (s := Finset.univ)
  have hsort_L : L.Pairwise (fun f g ↦ a f ≤ a g) :=
    (Finset.pairwise_sort Finset.univ r).imp fun h ↦ by
      rcases h with hlt | ⟨heq, _⟩
      · exact Fin.le_def.mpr hlt.le
      · exact Fin.le_def.mpr heq.le
  have hlen_L : L.length = n := by
    rw [Finset.length_sort, Finset.card_univ, Fintype.card_fin]
  let toFun : Fin n → Fin n := fun idx ↦ L.get (idx.cast hlen_L.symm)
  have hinj : Function.Injective toFun := by
    intro i₁ i₂ heq
    have hget := (List.nodup_iff_injective_get.mp hnodup_L) heq
    exact Fin.ext (by simpa using congr_arg Fin.val hget)
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, rfl⟩)
  have hp_apply : ∀ idx : Fin n, p idx = L.get (idx.cast hlen_L.symm) := fun _ ↦ rfl
  have hcnt_lt : ∀ k : Fin K,
      (Finset.univ.filter (fun idx : Fin n ↦ a (p idx) < k)).card = compPrefixSum c k.1 := by
    intro k
    have hbij :
        (Finset.univ.filter (fun idx : Fin n ↦ a (p idx) < k)).card =
          (Finset.univ.filter (fun f : Fin n ↦ a f < k)).card := by
      refine Finset.card_bij (fun idx _ ↦ p idx) (fun idx hi ↦ ?_)
        (fun i₁ _ i₂ _ h ↦ p.injective h) (fun f hf ↦ ?_)
      · rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, hi.2⟩
      · rw [Finset.mem_filter] at hf
        refine ⟨p.symm f, ?_, p.apply_symm_apply f⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa [p.apply_symm_apply] using hf.2⟩
    rw [hbij]
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := a) (s := Finset.univ.filter (fun f : Fin n ↦ a f < k))
      (t := Finset.univ.filter (fun j : Fin K ↦ j.1 < k.1))
      (fun f hf ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.lt_def] at hf ⊢
        exact hf)
    rw [hpart, compPrefixSum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h, Fin.lt_def]
      exact hj
  have hprefix_pos : ∀ idx : Fin n,
      compPrefixSum c (a (p idx)).1 ≤ idx.1 ∧ idx.1 < compPrefixSum c ((a (p idx)).1 + 1) := by
    intro idx
    let k := a (p idx)
    have hmono_idx : Monotone (fun i : Fin n ↦ a (p i)) := by
      intro i₁ i₂ hi
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact le_rfl
      · dsimp only
        rw [hp_apply i₁, hp_apply i₂]
        exact List.pairwise_iff_get.mp hsort_L (i₁.cast hlen_L.symm) (i₂.cast hlen_L.symm) hlt
    have hsub1 :
        Finset.univ.filter (fun i : Fin n ↦ a (p i) < k) ⊆
          Finset.univ.filter (fun i : Fin n ↦ i.1 < idx.1) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge
      have hle := hmono_idx (Fin.le_def.mpr (Nat.not_lt.mp hge))
      exact not_lt_of_ge hle hi
    have hcard1 :
        (Finset.univ.filter (fun i : Fin n ↦ i.1 < idx.1)).card = idx.1 := by
      have hbij :
          Finset.univ.filter (fun i : Fin n ↦ i.1 < idx.1) =
            (Finset.range idx.1).attachFin (fun m hm ↦ by
              rw [Finset.mem_range] at hm; omega) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
          Finset.mem_range]
      rw [hbij, Finset.card_attachFin, Finset.card_range]
    have hlo : compPrefixSum c k.1 ≤ idx.1 := by
      rw [← hcnt_lt k, ← hcard1]
      exact Finset.card_le_card hsub1
    have hhi : idx.1 < compPrefixSum c (k.1 + 1) := by
      rw [compPrefixSum_succ c k.2]
      have hsum_le :
          (Finset.univ.filter (fun i : Fin n ↦ a (p i) < k)).card +
            (Finset.univ.filter (fun i : Fin n ↦ a (p i) = k)).card =
            (Finset.univ.filter (fun i : Fin n ↦ a (p i) ≤ k)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact le_iff_lt_or_eq.symm
        · exact Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ ne_of_lt hlt heq
      have hcard_eq : (Finset.univ.filter (fun i : Fin n ↦ a (p i) = k)).card = c k := by
        refine Finset.card_bij (fun i _ ↦ p i) (fun i hi ↦ ?_)
          (fun i₁ _ i₂ _ h ↦ p.injective h) (fun f hf ↦ ?_)
        · rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, hi.2⟩
        · rw [Finset.mem_filter] at hf
          refine ⟨p.symm f, ?_, p.apply_symm_apply f⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simpa [p.apply_symm_apply] using hf.2⟩
      have hsub2 :
          Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ idx.1) ⊆
            Finset.univ.filter (fun i : Fin n ↦ a (p i) ≤ k) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hmono_idx (Fin.le_def.mpr hi)
      have hcard2 :
          (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ idx.1)).card = idx.1 + 1 := by
        have hbij :
            Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ idx.1) =
              (Finset.range (idx.1 + 1)).attachFin (fun m hm ↦ by
                rw [Finset.mem_range] at hm; omega) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
            Finset.mem_range]
          omega
        rw [hbij, Finset.card_attachFin, Finset.card_range]
      have hcard_le := Finset.card_le_card hsub2
      rw [hcard2, ← hsum_le, hcnt_lt k, hcard_eq] at hcard_le
      have hck : c ⟨k.1, k.2⟩ = c k := rfl
      rw [hck]
      omega
    exact ⟨hlo, hhi⟩
  refine ⟨p, c, isFeasibleComposition_iff.mpr ⟨fun k ↦ hcap k, hc_sum⟩, ?_⟩
  funext f
  have hpos_f : (p.symm f).1 < ∑ k : Fin K, c k := by
    rw [hc_sum]
    exact (p.symm f).2
  rw [sliceAssign_def, relayOfPos_eq_iff c hpos_f (a f)]
  have h1 := hprefix_pos (p.symm f)
  rwa [p.apply_symm_apply] at h1

/-- A capacity-feasible file-to-relay assignment exists if and only if `n ≤ ∑ k, N.relayCap k`. -/
theorem exists_isCapacityFeasible_iff {n M K : ℕ} [NeZero K]
    (N : CacheNetwork (Fin K) (Fin M) (Fin n)) :
    (∃ a : Fin n → Fin K, N.IsCapacityFeasible a) ↔ n ≤ ∑ k : Fin K, N.relayCap k := by
  rw [← exists_isFeasibleComposition_iff N.relayCap n]
  constructor
  · rintro ⟨a, hcap⟩
    obtain ⟨_, c, hc, _⟩ := exists_perm_comp_eq_assign N hcap
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    rw [isFeasibleComposition_iff] at hc
    exact ⟨sliceAssign (Equiv.refl (Fin n)) c,
      (sliceAssign_isCapacityFeasible_iff N (Equiv.refl (Fin n)) hc.2).mpr hc.1⟩

/-- Objective value returned by exhaustive search over permutations `p : Equiv.Perm (Fin n)` and
capacity-feasible compositions `c : Fin K → ℕ` under a given relay rate policy `ratePolicy`. -/
def greedySearchValue {n M K : ℕ} [NeZero K]
    (N : CacheNetwork (Fin K) (Fin M) (Fin n))
    (ratePolicy : (Fin n → Fin K) → Fin K → Fin n → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (p : Equiv.Perm (Fin n)) (c : Fin K → ℕ),
    IsFeasibleComposition N.relayCap n c ∧
    v = N.afocupObj (N.schemeOfAssign (sliceAssign p c)) (ratePolicy (sliceAssign p c))}

/-- Unfolding formula for `greedySearchValue`. -/
theorem greedySearchValue_def {n M K : ℕ} [NeZero K]
    (N : CacheNetwork (Fin K) (Fin M) (Fin n))
    (ratePolicy : (Fin n → Fin K) → Fin K → Fin n → ℝ) :
    greedySearchValue N ratePolicy =
      sSup {v : ℝ | ∃ (p : Equiv.Perm (Fin n)) (c : Fin K → ℕ),
        IsFeasibleComposition N.relayCap n c ∧
        v = N.afocupObj (N.schemeOfAssign (sliceAssign p c))
              (ratePolicy (sliceAssign p c))} := by rfl

private lemma finite_greedySearchSet {n M K : ℕ} [NeZero K]
    (N : CacheNetwork (Fin K) (Fin M) (Fin n))
    (ratePolicy : (Fin n → Fin K) → Fin K → Fin n → ℝ) :
    {v : ℝ | ∃ (p : Equiv.Perm (Fin n)) (c : Fin K → ℕ),
      IsFeasibleComposition N.relayCap n c ∧
      v = N.afocupObj (N.schemeOfAssign (sliceAssign p c))
            (ratePolicy (sliceAssign p c))}.Finite := by
  have hfin_c : {c : Fin K → ℕ | IsFeasibleComposition N.relayCap n c}.Finite :=
    (Set.Finite.pi fun k ↦ Set.finite_Iic (N.relayCap k)).subset fun _ hc k _ ↦
      (isFeasibleComposition_iff.mp hc).1 k
  have hfin_prod :
      ((Set.univ : Set (Equiv.Perm (Fin n))) ×ˢ
        {c : Fin K → ℕ | IsFeasibleComposition N.relayCap n c}).Finite :=
    Set.finite_univ.prod hfin_c
  let eval : Equiv.Perm (Fin n) × (Fin K → ℕ) → ℝ := fun q ↦
    N.afocupObj (N.schemeOfAssign (sliceAssign q.1 q.2)) (ratePolicy (sliceAssign q.1 q.2))
  refine (hfin_prod.image eval).subset ?_
  rintro v ⟨p', c', hc', rfl⟩
  exact ⟨(p', c'), ⟨Set.mem_univ p', hc'⟩, rfl⟩

/-- Global optimality over capacity-feasible assignments: for every capacity-feasible assignment
`a : Fin n → Fin K` and every relay rate policy `ratePolicy`, `greedySearchValue N ratePolicy` is
at least `N.afocupObj (N.schemeOfAssign a) (ratePolicy a)`. -/
theorem le_greedySearchValue {n M K : ℕ} [NeZero K]
    (N : CacheNetwork (Fin K) (Fin M) (Fin n))
    (ratePolicy : (Fin n → Fin K) → Fin K → Fin n → ℝ)
    {a : Fin n → Fin K} (hcap : N.IsCapacityFeasible a) :
    N.afocupObj (N.schemeOfAssign a) (ratePolicy a) ≤ greedySearchValue N ratePolicy := by
  obtain ⟨p, c, hcomp, hassign⟩ := exists_perm_comp_eq_assign N hcap
  rw [greedySearchValue_def]
  exact le_csSup (finite_greedySearchSet N ratePolicy).bddAbove
    ⟨p, c, hcomp, by rw [hassign]⟩

/-- Attainment of `greedySearchValue`: whenever total relay capacity is at least `n`, there exist
a permutation `p` and a feasible composition `c` whose induced capacity-feasible assignment
`sliceAssign p c` attains `greedySearchValue N ratePolicy`. -/
theorem exists_maximizer_greedySearchValue {n M K : ℕ} [NeZero K]
    (N : CacheNetwork (Fin K) (Fin M) (Fin n))
    (ratePolicy : (Fin n → Fin K) → Fin K → Fin n → ℝ)
    (hcap_sum : n ≤ ∑ k : Fin K, N.relayCap k) :
    ∃ (p : Equiv.Perm (Fin n)) (c : Fin K → ℕ),
      IsFeasibleComposition N.relayCap n c ∧
      N.IsCapacityFeasible (sliceAssign p c) ∧
      N.afocupObj (N.schemeOfAssign (sliceAssign p c)) (ratePolicy (sliceAssign p c)) =
        greedySearchValue N ratePolicy := by
  obtain ⟨c₀, hc₀⟩ := (exists_isFeasibleComposition_iff N.relayCap n).mpr hcap_sum
  let S := {v : ℝ | ∃ (p : Equiv.Perm (Fin n)) (c : Fin K → ℕ),
    IsFeasibleComposition N.relayCap n c ∧
    v = N.afocupObj (N.schemeOfAssign (sliceAssign p c)) (ratePolicy (sliceAssign p c))}
  have hfin : S.Finite := finite_greedySearchSet N ratePolicy
  have hne : S.Nonempty := ⟨_, Equiv.refl (Fin n), c₀, hc₀, rfl⟩
  have hmem : sSup S ∈ S := hfin.isCompact.sSup_mem hne
  rcases hmem with ⟨p, c, hc, heq⟩
  have hcap_slice : N.IsCapacityFeasible (sliceAssign p c) :=
    (sliceAssign_isCapacityFeasible_iff N p (isFeasibleComposition_iff.mp hc).2).mpr
      (isFeasibleComposition_iff.mp hc).1
  exact ⟨p, c, hc, hcap_slice, heq.symm⟩

/-- `greedySearchValue N (weightedRupaRates N)` equals `optRelaxedAFOCUP N`. -/
theorem greedySearchValue_weighted_eq_optRelaxedAFOCUP {n M K : ℕ} [NeZero K]
    (N : CacheNetwork (Fin K) (Fin M) (Fin n)) :
    greedySearchValue N (weightedRupaRates N) = optRelaxedAFOCUP N := by
  have hSetEq :
      {v : ℝ | ∃ (p : Equiv.Perm (Fin n)) (c : Fin K → ℕ),
        IsFeasibleComposition N.relayCap n c ∧
        v = N.afocupObj (N.schemeOfAssign (sliceAssign p c))
              (weightedRupaRates N (sliceAssign p c))} =
      relaxedAFOCUPValues N := by
    ext v
    rw [relaxedAFOCUPValues_def]
    constructor
    · rintro ⟨p, c, hc, rfl⟩
      rw [isFeasibleComposition_iff] at hc
      exact ⟨sliceAssign p c, (sliceAssign_isCapacityFeasible_iff N p hc.2).mpr hc.1, rfl⟩
    · rintro ⟨a, hcap, rfl⟩
      obtain ⟨p, c, hc, hassign⟩ := exists_perm_comp_eq_assign N hcap
      exact ⟨p, c, hc, by rw [hassign]⟩
  rw [greedySearchValue_def, optRelaxedAFOCUP_def, hSetEq]

/-- Combined global upper bound: every feasible integer solution `(x, lam)` of AFOCUP satisfies
`N.afocupObj x lam ≤ greedySearchValue N (weightedRupaRates N)`. -/
theorem afocupObj_le_greedySearchValue_weighted {n M K : ℕ} [NeZero K]
    (N : CacheNetwork (Fin K) (Fin M) (Fin n))
    {x : Fin K → Fin M → Fin n → ℝ} {lam : Fin K → Fin n → ℕ}
    (hfeas : N.IsAFOCUPFeasible x lam) :
    N.afocupObj x (fun k f ↦ (lam k f : ℝ)) ≤
      greedySearchValue N (weightedRupaRates N) := by
  obtain ⟨a, hcap, hx, _, hle⟩ := theorem1_weighted_upper_bound N hfeas
  calc
    N.afocupObj x (fun k f ↦ (lam k f : ℝ))
      ≤ N.afocupObj x (weightedRupaRates N a) := hle
    _ = N.afocupObj (N.schemeOfAssign a) (weightedRupaRates N a) := by rw [hx]
    _ ≤ greedySearchValue N (weightedRupaRates N) :=
        le_greedySearchValue N (weightedRupaRates N) hcap

/-- Monotonicity of `greedySearchValue N (weightedRupaRates N)` in user update rates. -/
theorem greedySearchValue_weighted_mono_userRate {n M K : ℕ} [NeZero K]
    (N₁ N₂ : CacheNetwork (Fin K) (Fin M) (Fin n))
    (howner : N₁.owner = N₂.owner) (hs : N₁.serverRate = N₂.serverRate)
    (hfp : N₁.fileProb = N₂.fileProb) (hrp : N₁.relayPref = N₂.relayPref)
    (hcap : N₁.relayCap = N₂.relayCap) (hbud : N₁.relayBudget = N₂.relayBudget)
    (hle : ∀ f, N₁.userRate f ≤ N₂.userRate f)
    (hcap_sum : n ≤ ∑ k : Fin K, N₁.relayCap k) :
    greedySearchValue N₁ (weightedRupaRates N₁) ≤
      greedySearchValue N₂ (weightedRupaRates N₂) := by
  obtain ⟨p, c, hc₁, _, hmax₁⟩ :=
    exists_maximizer_greedySearchValue N₁ (weightedRupaRates N₁) hcap_sum
  have hc₂ : IsFeasibleComposition N₂.relayCap n c := hcap ▸ hc₁
  have hcap₂ : N₂.IsCapacityFeasible (sliceAssign p c) :=
    (sliceAssign_isCapacityFeasible_iff N₂ p (isFeasibleComposition_iff.mp hc₂).2).mpr
      (isFeasibleComposition_iff.mp hc₂).1
  rw [← hmax₁]
  exact (weightedRupaObj_mono_userRate N₁ N₂ howner hs hfp hrp hbud hle (sliceAssign p c)).trans
    (le_greedySearchValue N₂ (weightedRupaRates N₂) hcap₂)

/-- Monotonicity (antitonicity) of `greedySearchValue N (weightedRupaRates N)` in server update
rates. -/
theorem greedySearchValue_weighted_anti_serverRate {n M K : ℕ} [NeZero K]
    (N₁ N₂ : CacheNetwork (Fin K) (Fin M) (Fin n))
    (howner : N₁.owner = N₂.owner) (hu : N₁.userRate = N₂.userRate)
    (hfp : N₁.fileProb = N₂.fileProb) (hrp : N₁.relayPref = N₂.relayPref)
    (hcap : N₁.relayCap = N₂.relayCap) (hbud : N₁.relayBudget = N₂.relayBudget)
    (hle : ∀ f, N₁.serverRate f ≤ N₂.serverRate f)
    (hcap_sum : n ≤ ∑ k : Fin K, N₂.relayCap k) :
    greedySearchValue N₂ (weightedRupaRates N₂) ≤
      greedySearchValue N₁ (weightedRupaRates N₁) := by
  obtain ⟨p, c, hc₂, _, hmax₂⟩ :=
    exists_maximizer_greedySearchValue N₂ (weightedRupaRates N₂) hcap_sum
  have hc₁ : IsFeasibleComposition N₁.relayCap n c := hcap.symm ▸ hc₂
  have hcap₁ : N₁.IsCapacityFeasible (sliceAssign p c) :=
    (sliceAssign_isCapacityFeasible_iff N₁ p (isFeasibleComposition_iff.mp hc₁).2).mpr
      (isFeasibleComposition_iff.mp hc₁).1
  rw [← hmax₂]
  exact (weightedRupaObj_anti_serverRate N₁ N₂ howner hu hfp hrp hbud hle (sliceAssign p c)).trans
    (le_greedySearchValue N₁ (weightedRupaRates N₁) hcap₁)

end Algorithm2

end Papers.arxiv_2012_14323
