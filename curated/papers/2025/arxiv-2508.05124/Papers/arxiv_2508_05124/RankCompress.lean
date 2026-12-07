module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Text Indexing and Pattern
   Matching with Ephemeral Edits", arXiv:2508.05124, https://arxiv.org/abs/2508.05124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05124.SignatureSort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Alphabet Rank Compression (`O(m log log m)` Expected General / `O(m)` Polynomial Alphabet)

Compresses an arbitrary integer array `xs : Array ℕ` of length `m` into consecutive ranks
`0..r-1` (`r ≤ m`) preserving strict order:

* `rankCompressGeneral`: uses `integerSortGeneral` in `O(m log log m)` expected steps for arbitrary
  `b`-bit integer alphabets.
* `rankCompressPoly`: uses `radixSortByKey` in deterministic `O(c * m)` worst-case steps when
  `σ ≤ (max m 2)^c`.
-/

public section

namespace Papers.arxiv_2508_05124

attribute [local instance] fintypeSeedGeneral

/-! ## Rank Compression (`O(m log log m)` Expected General / `O(m)` Polynomial Alphabet) -/

private def tagIndicesLoop (xs : Array ℕ) (i : ℕ) (acc : Array (ℕ × ℕ)) :
    CostM (Array (ℕ × ℕ)) :=
  if h : i < xs.size then
    (tagIndicesLoop xs (i + 1) (acc.push (xs[i]'h, i))).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by xs.size - i

private theorem tagIndicesLoop_spec (xs : Array ℕ) :
    ∀ i acc, i ≤ xs.size →
      let res := tagIndicesLoop xs i acc
      res.val.toList = acc.toList ++
        ((List.range (xs.size - i)).map fun d => (xs.getD (i + d) 0, i + d)) ∧
      res.cost ≤ 2 * (xs.size - i) + 1 := by
  intro i
  induction hrem : xs.size - i generalizing i with
  | zero =>
    intro acc hi
    have hieq : i = xs.size := by omega
    subst hieq
    unfold tagIndicesLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      List.range_zero, List.map_nil, List.append_nil]
    exact ⟨trivial, by omega⟩
  | succ rem ih =>
    intro acc hi
    have hi_lt : i < xs.size := by omega
    have hstep : tagIndicesLoop xs i acc =
        (tagIndicesLoop xs (i + 1) (acc.push (xs[i]'hi_lt, i))).bind fun out =>
          CostM.charge 2 out := by
      conv_lhs => unfold tagIndicesLoop
      simp only [hi_lt, ↓reduceDIte]
    obtain ⟨rlist, rcost⟩ := ih (i + 1) (by omega) (acc.push (xs[i]'hi_lt, i)) (by omega)
    dsimp only
    rw [hstep]
    simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
    refine ⟨?_, by omega⟩
    rw [rlist, Array.toList_push, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.append_assoc, List.singleton_append]
    have hget : xs.getD (i + 0) 0 = xs[i]'hi_lt := by
      rw [Nat.add_zero, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi_lt,
        Option.getD_some]
    rw [hget, Nat.add_zero]
    congr 1; congr 1
    refine List.map_congr_left fun d _ => ?_
    have hadd : i + (d + 1) = i + 1 + d := by omega
    simp [hadd]

private def assignRanksLoop (sorted : Array (ℕ × ℕ)) (i : ℕ)
    (ranks : Array ℕ) (alphabet : Array ℕ) : CostM (Array ℕ × Array ℕ) :=
  if h : i < sorted.size then
    let e := sorted[i]'h
    let alph' :=
      if ha : alphabet.size = 0 then
        alphabet.push e.1
      else if alphabet[alphabet.size - 1]'(by omega) = e.1 then
        alphabet
      else
        alphabet.push e.1
    let r := alph'.size - 1
    (assignRanksLoop sorted (i + 1) (ranks.setIfInBounds e.2 r) alph').bind fun out =>
      CostM.charge 5 out
  else
    CostM.charge 1 (ranks, alphabet)
termination_by sorted.size - i

private theorem assignRanksLoop_spec (sorted : Array (ℕ × ℕ)) (m : ℕ)
    (hpw : sorted.toList.Pairwise (fun a b => a.1 ≤ b.1))
    (hidx_lt : ∀ j (hj : j < sorted.size), (sorted[j]'hj).2 < m)
    (hidx_nd : (sorted.toList.map Prod.snd).Nodup) :
    ∀ i ranks alphabet, (hi : i ≤ sorted.size) → (hranks : ranks.size = m) →
      alphabet.toList.Pairwise (· < ·) →
      (∀ k (hk : k < alphabet.size), ∀ j (hj : j < sorted.size), i ≤ j →
        alphabet[k]'hk ≤ (sorted[j]'hj).1) →
      (∀ j (hj : j < i),
        let idx := (sorted[j]'(by omega)).2
        ∃ hr : ranks[idx]'(by have := hidx_lt j (by omega); omega) < alphabet.size,
          alphabet[ranks[idx]'(by have := hidx_lt j (by omega); omega)]'hr =
            (sorted[j]'(by omega)).1) →
      let res := assignRanksLoop sorted i ranks alphabet
      ∃ hsz : res.val.1.size = m,
        res.val.2.size ≤ alphabet.size + (sorted.size - i) ∧
        res.val.2.toList.Pairwise (· < ·) ∧
        (∀ j (hj : j < sorted.size),
          let idx := (sorted[j]'hj).2
          ∃ hr : res.val.1[idx]'(by have := hidx_lt j hj; omega) < res.val.2.size,
            res.val.2[res.val.1[idx]'(by have := hidx_lt j hj; omega)]'hr = (sorted[j]'hj).1) ∧
        res.cost ≤ 5 * (sorted.size - i) + 1 := by
  intro i
  induction hrem : sorted.size - i generalizing i with
  | zero =>
    intro ranks alphabet hi hsz hpw_a _ hprev
    have hieq : i = sorted.size := by omega
    subst hieq
    have h0 : assignRanksLoop sorted sorted.size ranks alphabet =
        CostM.charge 1 (ranks, alphabet) := by
      unfold assignRanksLoop; simp only [lt_irrefl, ↓reduceDIte]
    dsimp only
    simp only [h0, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, hpw_a, hprev, by omega⟩
  | succ rem ih =>
    intro ranks alphabet hi hsz hpw_a hle_rem hprev
    have hi_lt : i < sorted.size := by omega
    set e := sorted[i]'hi_lt
    set alph' :=
      if ha : alphabet.size = 0 then alphabet.push e.1
      else if alphabet[alphabet.size - 1]'(by omega) = e.1 then alphabet
      else alphabet.push e.1
    set r := alph'.size - 1
    have hstep : assignRanksLoop sorted i ranks alphabet =
        (assignRanksLoop sorted (i + 1) (ranks.setIfInBounds e.2 r) alph').bind fun out =>
          CostM.charge 5 out := by
      conv_lhs => unfold assignRanksLoop
      simp only [hi_lt, ↓reduceDIte]
      rfl
    have halph'_sz :
        alph'.size ≤ alphabet.size + 1 ∧ 0 < alph'.size ∧ alphabet.size ≤ alph'.size := by
      dsimp only [alph']; split_ifs
      · simp
      · omega
      · simp
    have halph'_info :
        (∀ k (hk : k < alphabet.size), alph'[k]'(by omega) = alphabet[k]'hk) ∧
        alph'[r]'(by dsimp only [r]; omega) = e.1 ∧
        alph'.toList.Pairwise (· < ·) := by
      dsimp only [alph', r]
      split_ifs with ha heq
      · have hnil : alphabet.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using ha)
        refine ⟨fun k hk => by omega, ?_, ?_⟩
        · have he : (alphabet.push e.1)[(alphabet.push e.1).size - 1]'(by simp) =
              (alphabet.push e.1)[alphabet.size]'(by simp) := by congr 1; simp
          rw [he, Array.getElem_push_eq]
        · rw [Array.toList_push, hnil, List.nil_append]; exact List.pairwise_singleton _ _
      · refine ⟨fun _ _ => rfl, heq, hpw_a⟩
      · refine ⟨fun k hk => Array.getElem_push_lt hk, ?_, ?_⟩
        · have : (alphabet.push e.1).size - 1 = alphabet.size := by simp
          have he : (alphabet.push e.1)[(alphabet.push e.1).size - 1]'(by simp) =
              (alphabet.push e.1)[alphabet.size]'(by simp) := by congr 1
          rw [he, Array.getElem_push_eq]
        · rw [Array.toList_push, List.pairwise_append]
          refine ⟨hpw_a, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
          rw [List.mem_singleton.mp hy]
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
          have hk' : k < alphabet.size := by simpa using hk
          rw [Array.getElem_toList]
          have hle_last : alphabet[k]'hk' ≤ alphabet[alphabet.size - 1]'(by omega) := by
            rcases eq_or_lt_of_le (show k ≤ alphabet.size - 1 by omega) with rfl | hlt_k
            · exact le_rfl
            · have hlt_a := List.pairwise_iff_getElem.mp hpw_a k (alphabet.size - 1)
                (by simpa using hk') (by simp; omega) hlt_k
              exact le_of_lt (by simpa [Array.getElem_toList] using hlt_a)
          have hlast_le := hle_rem (alphabet.size - 1) (by omega) i hi_lt le_rfl
          dsimp only [e] at heq ⊢
          omega
    have hle_rem' : ∀ k (hk : k < alph'.size), ∀ j (hj : j < sorted.size), i + 1 ≤ j →
        alph'[k]'hk ≤ (sorted[j]'hj).1 := by
      intro k hk j hj hge
      have hei_le_j : e.1 ≤ (sorted[j]'hj).1 := by
        have h := List.pairwise_iff_getElem.mp hpw i j (by simpa using hi_lt)
          (by simpa using hj) (by omega)
        simpa [e, Array.getElem_toList] using h
      rcases lt_or_ge k alphabet.size with hka | hka
      · rw [halph'_info.1 k hka]
        exact hle_rem k hka j hj (by omega)
      · have hkr : k = r := by dsimp only [r]; omega
        subst hkr; rw [halph'_info.2.1]; exact hei_le_j
    have hprev' : ∀ j (hj : j < i + 1),
        let idx := (sorted[j]'(by omega)).2
        ∃ hr : (ranks.setIfInBounds e.2 r)[idx]'(by
            have := hidx_lt j (by omega); rw [Array.size_setIfInBounds, hsz]; exact this) <
              alph'.size,
          alph'[(ranks.setIfInBounds e.2 r)[idx]'(by
            have := hidx_lt j (by omega); rw [Array.size_setIfInBounds, hsz]; exact this)]'hr =
            (sorted[j]'(by omega)).1 := by
      intro j hj
      by_cases hji : j = i
      · subst hji
        have hget : (ranks.setIfInBounds e.2 r)[e.2]'(by
            have := hidx_lt j hi_lt; rw [Array.size_setIfInBounds, hsz]; exact this) = r := by
          rw [Array.getElem_setIfInBounds_self]
        exact ⟨by dsimp only [e] at hget ⊢; rw [hget]; dsimp only [r]; omega,
          by dsimp only [e] at hget ⊢; simp only [hget]; exact halph'_info.2.1⟩
      · have hjlt : j < i := by omega
        have hne_idx : e.2 ≠ (sorted[j]'(by omega)).2 := by
          have h := List.pairwise_iff_getElem.mp hidx_nd j i
            (by simp; omega) (by simp; omega) hjlt
          exact Ne.symm (by simpa [e, Array.getElem_toList] using h)
        have hget : (ranks.setIfInBounds e.2 r)[(sorted[j]'(by omega)).2]'(by
            have := hidx_lt j (by omega); rw [Array.size_setIfInBounds, hsz]; exact this) =
            ranks[(sorted[j]'(by omega)).2]'(by have := hidx_lt j (by omega); omega) :=
          Array.getElem_setIfInBounds_ne (by have := hidx_lt j (by omega); simp; omega) hne_idx
        obtain ⟨hr0, heq0⟩ := hprev j hjlt
        refine ⟨by rw [hget]; omega, ?_⟩
        simp only [hget]
        rw [halph'_info.1 _ hr0, heq0]
    obtain ⟨rsz, ralph_le, rpw_a, rprev, rcost⟩ :=
      ih (i + 1) (by omega) (ranks.setIfInBounds e.2 r) alph' (by omega) (by simp [hsz])
        halph'_info.2.2 hle_rem' hprev'
    have hval_eq : (assignRanksLoop sorted i ranks alphabet).val =
        (assignRanksLoop sorted (i + 1) (ranks.setIfInBounds e.2 r) alph').val := by
      rw [hstep]; simp
    have hcost_eq : (assignRanksLoop sorted i ranks alphabet).cost =
        (assignRanksLoop sorted (i + 1) (ranks.setIfInBounds e.2 r) alph').cost + 5 := by
      rw [hstep]; simp
    dsimp only
    simp only [hval_eq, hcost_eq]
    exact ⟨rsz, by omega, rpw_a, rprev, by omega⟩

/-- General `O(m log log m)` expected-time rank compression of an array `xs : Array ℕ` with entries
`< 2 ^ b`. Returns `(ranks, alphabet)` where `alphabet` is strictly increasing of size `≤ xs.size`
and `alphabet[ranks[i]] = xs[i]` for all `i < xs.size`. -/
def rankCompressGeneral (b : ℕ) (xs : Array ℕ) (seed : SeedGeneral xs.size b) :
    CostM (Array ℕ × Array ℕ) :=
  (tagIndicesLoop xs 0 #[]).bind fun tagged =>
    (integerSortGeneral xs.size b seed tagged).bind fun sorted =>
      (CostM.replicate xs.size 0).bind fun initRanks =>
        (assignRanksLoop sorted 0 initRanks #[]).bind fun out => CostM.charge 2 out

private theorem tagIndicesLoop_fst_lt {xs : Array ℕ} {bound : ℕ}
    (hlt : ∀ i (hi : i < xs.size), xs[i]'hi < bound) :
    let tagged := (tagIndicesLoop xs 0 #[]).val
    tagged.size = xs.size ∧
    ∀ i (hi : i < tagged.size), (tagged[i]'hi).1 < bound := by
  obtain ⟨htag_list, _⟩ := tagIndicesLoop_spec xs 0 #[] (Nat.zero_le _)
  simp only [List.nil_append, Nat.sub_zero, Nat.zero_add] at htag_list
  set tagged := (tagIndicesLoop xs 0 #[]).val
  refine ⟨by rw [← Array.length_toList, htag_list, List.length_map, List.length_range], ?_⟩
  intro i hi
  have hmem : tagged[i]'hi ∈ tagged.toList := by
    rw [← Array.getElem_toList]; exact List.getElem_mem _
  rw [htag_list, List.mem_map] at hmem
  obtain ⟨j, hj, hjeq⟩ := hmem
  have hj' : j < xs.size := List.mem_range.mp hj
  rw [← hjeq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some]
  exact hlt j hj'

private theorem sorted_tagged_snd_props {xs : Array ℕ} {sorted : Array (ℕ × ℕ)}
    (hs_perm : sorted.toList.Perm (tagIndicesLoop xs 0 #[]).val.toList) :
    (∀ j (hj : j < sorted.size), (sorted[j]'hj).2 < xs.size) ∧
    (sorted.toList.map Prod.snd).Nodup := by
  obtain ⟨htag_list, _⟩ := tagIndicesLoop_spec xs 0 #[] (Nat.zero_le _)
  simp only [List.nil_append, Nat.sub_zero, Nat.zero_add] at htag_list
  refine ⟨fun j hj => ?_, ?_⟩
  · have hmem : sorted[j]'hj ∈ (tagIndicesLoop xs 0 #[]).val.toList :=
      hs_perm.subset (by rw [← Array.getElem_toList]; exact List.getElem_mem _)
    rw [htag_list, List.mem_map] at hmem
    obtain ⟨k, hk, hkeq⟩ := hmem
    rw [← hkeq]; exact List.mem_range.mp hk
  · have hp := (hs_perm.map Prod.snd).nodup_iff
    rw [hp, htag_list, List.map_map]
    have heq : (List.range xs.size).map (Prod.snd ∘ fun d => (xs.getD d 0, d)) =
        List.range xs.size := by simp only [Function.comp_def, List.map_id']
    rw [heq]; exact List.nodup_range

/-- Deterministic correctness of `rankCompressGeneral` for EVERY seed. -/
theorem rankCompressGeneral_correct (b : ℕ) (xs : Array ℕ) (seed : SeedGeneral xs.size b)
    (hlt : ∀ i (hi : i < xs.size), xs[i]'hi < 2 ^ b) :
    let res := rankCompressGeneral b xs seed
    ∃ hsz : res.val.1.size = xs.size,
      res.val.2.size ≤ xs.size ∧
      res.val.2.toList.Pairwise (· < ·) ∧
      ∀ i (hi : i < xs.size),
        ∃ hr : res.val.1[i]'(hsz.symm ▸ hi) < res.val.2.size,
          res.val.2[res.val.1[i]'(hsz.symm ▸ hi)]'hr = xs[i]'hi := by
  unfold rankCompressGeneral
  simp only [CostM.val_bind, CostM.val_charge, CostM.val_replicate]
  obtain ⟨htag_list, _⟩ := tagIndicesLoop_spec xs 0 #[] (Nat.zero_le _)
  simp only [List.nil_append, Nat.sub_zero, Nat.zero_add] at htag_list
  set tagged := (tagIndicesLoop xs 0 #[]).val
  obtain ⟨htag_sz, htag_lt⟩ := tagIndicesLoop_fst_lt hlt
  change tagged.size = xs.size at htag_sz
  obtain ⟨hs_sz, hs_perm, hs_pw⟩ :=
    integerSortGeneral_correct xs.size b seed tagged htag_sz htag_lt
  set sorted := (integerSortGeneral xs.size b seed tagged).val
  obtain ⟨hs_idx_lt, hs_idx_nd⟩ := sorted_tagged_snd_props hs_perm
  obtain ⟨hr_sz, ha_le, ha_pw, hr_spec, _⟩ :=
    assignRanksLoop_spec sorted xs.size hs_pw hs_idx_lt hs_idx_nd 0 (Array.replicate xs.size 0) #[]
      (Nat.zero_le _) Array.size_replicate List.Pairwise.nil (fun _ h => by simp at h)
      (fun _ h => by omega)
  refine ⟨hr_sz, by simpa [hs_sz] using ha_le, ha_pw, fun i hi => ?_⟩
  have hmem_t : (xs[i]'hi, i) ∈ tagged.toList := by
    rw [htag_list, List.mem_map]
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  have hmem_s : (xs[i]'hi, i) ∈ sorted.toList := hs_perm.mem_iff.mpr hmem_t
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem_s
  have hj' : j < sorted.size := by simpa using hj
  rw [Array.getElem_toList] at hjeq
  obtain ⟨hr, heq⟩ := hr_spec j hj'
  have h1 : (sorted[j]'hj').2 = i := congrArg Prod.snd hjeq
  have h2 : (sorted[j]'hj').1 = xs[i]'hi := congrArg Prod.fst hjeq
  have hget_eq :
      (assignRanksLoop sorted 0 (Array.replicate xs.size 0) #[]).val.1[i]'(hr_sz.symm ▸ hi) =
      (assignRanksLoop sorted 0 (Array.replicate xs.size 0) #[]).val.1[(sorted[j]'hj').2]'(by
        have := hs_idx_lt j hj'; omega) := by congr 1; exact h1.symm
  refine ⟨hget_eq.symm ▸ hr, ?_⟩
  rw [← h2]
  exact Eq.trans (by congr 1) heq

/-- Exact `ℕ` expected step cost of `rankCompressGeneral`: `O(m log log m)`. -/
theorem rankCompressGeneral_expected_cost (b : ℕ) (xs : Array ℕ)
    (hlt : ∀ i (hi : i < xs.size), xs[i]'hi < 2 ^ b) :
    (∑ seed : SeedGeneral xs.size b, (rankCompressGeneral b xs seed).cost) ≤
      (455 * xs.size * sortLogLog xs.size + 236) * Fintype.card (SeedGeneral xs.size b) := by
  obtain ⟨htag_list, htag_cost⟩ := tagIndicesLoop_spec xs 0 #[] (Nat.zero_le _)
  simp only [List.nil_append, Nat.sub_zero, Nat.zero_add] at htag_list htag_cost
  set tagged := (tagIndicesLoop xs 0 #[]).val
  obtain ⟨htag_sz, htag_lt⟩ := tagIndicesLoop_fst_lt hlt
  change tagged.size = xs.size at htag_sz
  have hper : ∀ seed : SeedGeneral xs.size b,
      (rankCompressGeneral b xs seed).cost ≤
        (integerSortGeneral xs.size b seed tagged).cost + 8 * xs.size + 5 := by
    intro seed
    obtain ⟨hs_sz, hs_perm, hs_pw⟩ :=
      integerSortGeneral_correct xs.size b seed tagged htag_sz htag_lt
    set sorted := (integerSortGeneral xs.size b seed tagged).val
    obtain ⟨hs_idx_lt, hs_idx_nd⟩ := sorted_tagged_snd_props hs_perm
    have ha_cost := (assignRanksLoop_spec sorted xs.size hs_pw hs_idx_lt hs_idx_nd 0
      (Array.replicate xs.size 0) #[] (Nat.zero_le _) Array.size_replicate List.Pairwise.nil
      (fun _ h => by simp at h) (fun _ h => by omega)).2.2.2.2
    unfold rankCompressGeneral
    simp only [CostM.cost_bind, CostM.cost_charge, CostM.val_replicate, CostM.cost_replicate]
    dsimp only [tagged, sorted] at htag_cost hs_sz ha_cost ⊢
    omega
  have his_exp := integerSortGeneral_expected_cost xs.size b tagged htag_sz htag_lt
  have hLL := one_le_sortLogLog xs.size
  calc ∑ seed : SeedGeneral xs.size b, (rankCompressGeneral b xs seed).cost
      ≤ ∑ seed : SeedGeneral xs.size b,
          ((integerSortGeneral xs.size b seed tagged).cost + (8 * xs.size + 5)) :=
        Finset.sum_le_sum fun s _ => hper s
    _ = (∑ seed : SeedGeneral xs.size b, (integerSortGeneral xs.size b seed tagged).cost) +
          (8 * xs.size + 5) * Fintype.card (SeedGeneral xs.size b) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    _ ≤ (450 * xs.size * sortLogLog xs.size + 230) * Fintype.card (SeedGeneral xs.size b) +
          (8 * xs.size + 5) * Fintype.card (SeedGeneral xs.size b) :=
        Nat.add_le_add_right his_exp _
    _ = (450 * xs.size * sortLogLog xs.size + 8 * xs.size + 235) *
          Fintype.card (SeedGeneral xs.size b) := by ring
    _ ≤ (455 * xs.size * sortLogLog xs.size + 236) * Fintype.card (SeedGeneral xs.size b) :=
        Nat.mul_le_mul_right _ (by nlinarith)

/-- Deterministic `O(c * m)` rank compression with explicit sorted alphabet table for polynomially
bounded alphabets `σ ≤ (max xs.size 2) ^ c` via `radixSortByKey`. -/
def rankCompressPolyAlph (c : ℕ) (xs : Array ℕ) : CostM (Array ℕ × Array ℕ) :=
  (tagIndicesLoop xs 0 #[]).bind fun tagged =>
    (radixSortByKey tagged Prod.fst (max xs.size 2) c).bind fun sorted =>
      (CostM.replicate xs.size 0).bind fun initRanks =>
        (assignRanksLoop sorted 0 initRanks #[]).bind fun out => CostM.charge 2 out

/-- Exact deterministic specification of `rankCompressPolyAlph`: `O(c * m)` worst-case steps. -/
theorem rankCompressPolyAlph_spec (c : ℕ) (xs : Array ℕ)
    (hlt : ∀ i (hi : i < xs.size), xs[i]'hi < (max xs.size 2) ^ c) :
    let res := rankCompressPolyAlph c xs
    ∃ hsz : res.val.1.size = xs.size,
      res.val.2.size ≤ xs.size ∧
      res.val.2.toList.Pairwise (· < ·) ∧
      (∀ i (hi : i < xs.size),
        ∃ hr : res.val.1[i]'(hsz.symm ▸ hi) < res.val.2.size,
          res.val.2[res.val.1[i]'(hsz.symm ▸ hi)]'hr = xs[i]'hi) ∧
      res.cost ≤ (14 * c + 8) * xs.size + 16 * c + 9 := by
  unfold rankCompressPolyAlph
  simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge,
    CostM.val_replicate, CostM.cost_replicate]
  obtain ⟨htag_list, htag_cost⟩ := tagIndicesLoop_spec xs 0 #[] (Nat.zero_le _)
  simp only [List.nil_append, Nat.sub_zero, Nat.zero_add] at htag_list htag_cost
  set tagged := (tagIndicesLoop xs 0 #[]).val
  obtain ⟨htag_sz, htag_lt⟩ := tagIndicesLoop_fst_lt hlt
  change tagged.size = xs.size at htag_sz
  obtain ⟨hs_sz, hs_cost, hs_perm, hs_pw⟩ :=
    radixSortByKey_spec tagged Prod.fst (max xs.size 2) c (by omega) htag_lt
  set sorted := (radixSortByKey tagged Prod.fst (max xs.size 2) c).val
  obtain ⟨hs_idx_lt, hs_idx_nd⟩ := sorted_tagged_snd_props hs_perm
  obtain ⟨hr_sz, ha_le, ha_pw, hr_spec, ha_cost⟩ :=
    assignRanksLoop_spec sorted xs.size hs_pw hs_idx_lt hs_idx_nd 0 (Array.replicate xs.size 0) #[]
      (Nat.zero_le _) Array.size_replicate List.Pairwise.nil (fun _ h => by simp at h)
      (fun _ h => by omega)
  refine ⟨hr_sz, by simpa [hs_sz, htag_sz] using ha_le, ha_pw, fun i hi => ?_, ?_⟩
  · have hmem_t : (xs[i]'hi, i) ∈ tagged.toList := by
      rw [htag_list, List.mem_map]
      refine ⟨i, List.mem_range.mpr hi, ?_⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    have hmem_s : (xs[i]'hi, i) ∈ sorted.toList := hs_perm.mem_iff.mpr hmem_t
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem_s
    have hj' : j < sorted.size := by simpa using hj
    rw [Array.getElem_toList] at hjeq
    obtain ⟨hr, heq⟩ := hr_spec j hj'
    have h1 : (sorted[j]'hj').2 = i := congrArg Prod.snd hjeq
    have h2 : (sorted[j]'hj').1 = xs[i]'hi := congrArg Prod.fst hjeq
    have hget_eq :
        (assignRanksLoop sorted 0 (Array.replicate xs.size 0) #[]).val.1[i]'(hr_sz.symm ▸ hi) =
        (assignRanksLoop sorted 0 (Array.replicate xs.size 0) #[]).val.1[(sorted[j]'hj').2]'(by
          have := hs_idx_lt j hj'; omega) := by congr 1; exact h1.symm
    refine ⟨hget_eq.symm ▸ hr, ?_⟩
    rw [← h2]
    exact Eq.trans (by congr 1) heq
  · have h1 : 10 * tagged.size + 4 * max xs.size 2 + 8 ≤ 14 * xs.size + 16 := by omega
    have h2 : c * (10 * tagged.size + 4 * max xs.size 2 + 8) ≤ c * (14 * xs.size + 16) :=
      Nat.mul_le_mul_left c h1
    have h3 : c * (14 * xs.size + 16) = 14 * c * xs.size + 16 * c := by ring
    have h4 : (14 * c + 8) * xs.size = 14 * c * xs.size + 8 * xs.size := by ring
    dsimp only [tagged, sorted] at h1 h2 h3 h4 htag_sz hs_sz hs_cost ha_cost htag_cost ⊢
    omega

end Papers.arxiv_2508_05124
