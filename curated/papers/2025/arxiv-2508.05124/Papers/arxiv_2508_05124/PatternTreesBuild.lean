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

public import Papers.arxiv_2508_05124.LaminarIntervals
import Mathlib.Tactic.Ring

/-!
# Pattern Suffix-Interval Trees (`TREE(P)` and `TREE_S(P)`)

Formalizes the Section 3 pattern data structures `TREE(P)` and `TREE_S(P)` (`1 ≤ |S| ≤ ε`) of
Pissis (`arXiv:2508.05124`):

* `buildPatternSALCPGeneral` / `buildPatternSALCPPoly`: computes `SA(P)` and `LCP(P)` in
  `O(m log log m)` expected steps for general `b`-bit integer alphabets (via `rankCompressGeneral`
  + `dc3SA` + `buildKasaiLCP`) or `O(c * m)` deterministic steps for polynomial alphabets
  `σ ≤ (max m 2)^c`.
* `buildPatternTreesDet`: constructs `TREE(P)` and all nonempty `TREE_S(P)` (`1 ≤ |S| ≤ min ε m`)
  via level-by-level `LCP(P)` grouping, `matchingStats stT P`, and linear-time laminar
  `disjointDecompose` in `O(ε * m)` additional deterministic steps.
* `PatternSuffixTrees`: stores one `O(ε * m)`-word FKS prefix trie (`FKSDict`) indexing all
  allocated `S` and an array of static `YFastTrie` predecessor structures (`O((ε + 1) * m)` total
  words), supporting `PatternSuffixTrees.queryLongestSuffix` in `O(log log n + |S|^2)` worst-case
  steps for every `S` with `|S| ≤ ε` and every `R : ℕ`.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Algorithms.Lean.SuffixArray


/-! ## Exact Target Sets & Level-by-Level `LCP(P)` Grouping -/

/-- Exact sorted list of suffix-start positions `j + |S|` in `P` for factor `S`, ordered by
`SA(P)`. For `S = []`, this is `saP.toList` (`TREE(P)`). -/
@[expose] def groupTargets (P saP : Array ℕ) (S : List ℕ) : List ℕ :=
  (saP.toList.filter fun j => decide (j + S.length < P.size ∧ S <+: P.toList.drop j)).map
    (· + S.length)

theorem groupTargets_eq_map_filter (P saP : Array ℕ) (S : List ℕ) :
    groupTargets P saP S =
      (saP.toList.filter fun j => decide (j + S.length < P.size ∧ S <+: P.toList.drop j)).map
        (· + S.length) := rfl

/-- Laminar interval list corresponding to `groupTargets P saP S` under `matchingStats stT P`. -/
@[expose] def groupIvs (ms : Array (Option (ℕ × ℕ))) (P saP : Array ℕ) (S : List ℕ) :
    List (ℕ × ℕ × ℕ) :=
  (groupTargets P saP S).filterMap fun i => (ms.getD i none).map fun p => (p.1, p.2, P.size - i)

theorem groupIvs_eq_filterMap (ms : Array (Option (ℕ × ℕ))) (P saP : Array ℕ) (S : List ℕ) :
    groupIvs ms P saP S =
      (groupTargets P saP S).filterMap fun i =>
        (ms.getD i none).map fun p => (p.1, p.2, P.size - i) := rfl

private theorem list_lex_append_left_cancel {s u v : List ℕ} (h : s ++ u < s ++ v) : u < v := by
  induction s with
  | nil => simpa using h
  | cons a rest ih =>
    simp only [List.cons_append] at h
    cases h with
    | rel hlt => exact absurd hlt (lt_irrefl a)
    | cons htail => exact ih htail

/-- Every target position in `groupTargets P saP S` is strictly less than `P.size`. -/
theorem groupTargets_lt {P saP : Array ℕ} (S : List ℕ) :
    ∀ i ∈ groupTargets P saP S, i < P.size := by
  intro i hi
  simp only [groupTargets, List.mem_map, List.mem_filter, decide_eq_true_eq] at hi
  obtain ⟨j, ⟨_, hlt, _⟩, rfl⟩ := hi
  exact hlt

/-- `groupTargets P saP S` is strictly sorted by suffix order `P.drop i₁ < P.drop i₂`. -/
theorem groupTargets_pairwise {P saP : Array ℕ}
    (hsaP : IsSuffixArray P.toList saP.toList) (S : List ℕ) :
    (groupTargets P saP S).Pairwise fun i₁ i₂ => P.toList.drop i₁ < P.toList.drop i₂ := by
  unfold groupTargets
  rw [List.pairwise_map]
  have hpw := hsaP.sorted.filter
    (fun j => decide (j + S.length < P.size ∧ S <+: P.toList.drop j))
  refine hpw.imp_of_mem fun {j₁ j₂} hj₁ hj₂ hlt => ?_
  simp only [List.mem_filter, decide_eq_true_eq] at hj₁ hj₂
  have h1 : P.toList.drop j₁ = S ++ P.toList.drop (j₁ + S.length) := by
    obtain ⟨r, hr⟩ := hj₁.2.2
    have hlen : (P.toList.drop j₁).drop S.length = r := by
      rw [← hr]; exact List.drop_left
    rw [← hr, ← hlen, List.drop_drop, Nat.add_comm]
  have h2 : P.toList.drop j₂ = S ++ P.toList.drop (j₂ + S.length) := by
    obtain ⟨r, hr⟩ := hj₂.2.2
    have hlen : (P.toList.drop j₂).drop S.length = r := by
      rw [← hr]; exact List.drop_left
    rw [← hr, ← hlen, List.drop_drop, Nat.add_comm]
  rw [h1, h2] at hlt
  exact list_lex_append_left_cancel hlt

private theorem list_take_lt_of_lt_ne {u v : List ℕ} {d : ℕ}
    (hlt : u < v) (hu : d ≤ u.length) (hv : d ≤ v.length) (hne : u.take d ≠ v.take d) :
    u.take d < v.take d := by
  induction d generalizing u v with
  | zero => exact absurd rfl hne
  | succ d ih =>
    cases u with
    | nil => simp at hu
    | cons a us =>
      cases v with
      | nil => simp at hv
      | cons b vs =>
        simp only [List.take_succ_cons] at hne ⊢
        cases hlt with
        | rel hab => exact List.Lex.rel hab
        | cons htail =>
          have hne' : us.take d ≠ vs.take d := fun h => hne (by rw [h])
          exact List.Lex.cons (ih htail (by simp at hu; omega) (by simp at hv; omega) hne')

private def collectLevelGroupsLoop (m d : ℕ) (saP lcpP : Array ℕ)
    (k : ℕ) (curGroup : Array ℕ) (groups : Array (Array ℕ)) (runLcp : ℕ) :
    CostM (Array (Array ℕ)) :=
  if h : k < m then
    let lcpk := lcpP.getD k 0
    if saP.getD k 0 + d < m then
      if curGroup.size > 0 ∧ min runLcp lcpk ≥ d then
        (collectLevelGroupsLoop m d saP lcpP (k + 1) (curGroup.push k) groups m).bind fun out =>
          CostM.charge 6 out
      else
        let groups' := if curGroup.size > 0 then groups.push curGroup else groups
        (collectLevelGroupsLoop m d saP lcpP (k + 1) #[k] groups' m).bind fun out =>
          CostM.charge 6 out
    else
      let runLcp' := if curGroup.size > 0 then min runLcp lcpk else runLcp
      (collectLevelGroupsLoop m d saP lcpP (k + 1) curGroup groups runLcp').bind fun out =>
        CostM.charge 4 out
  else
    let groups' := if curGroup.size > 0 then groups.push curGroup else groups
    CostM.charge 2 groups'
termination_by m - k

/-- Partition active `SA(P)` ranks `k < P.size` (`saP[k] + d < P.size`) into contiguous
same-`d`-prefix groups in `≤ 6 * P.size + 2` deterministic steps. -/
def collectLevelGroups (m d : ℕ) (saP lcpP : Array ℕ) : CostM (Array (Array ℕ)) :=
  collectLevelGroupsLoop m d saP lcpP 0 #[] #[] m

private def GroupInv (P saP lcpP : Array ℕ) (d k : ℕ)
    (curGroup : Array ℕ) (groups : Array (Array ℕ)) (runLcp : ℕ) : Prop :=
  let allGroups := if curGroup.size > 0 then groups.toList ++ [curGroup] else groups.toList
  (curGroup.size = 0 → groups.size = 0) ∧
  (∀ g ∈ allGroups, 0 < g.size ∧
    (∀ r ∈ g.toList, r < k ∧ saP.getD r 0 + d < P.size) ∧
    (∀ r ∈ g.toList, (P.toList.drop (saP.getD r 0)).take d =
      (P.toList.drop (saP.getD (g.getD 0 0) 0)).take d)) ∧
  allGroups.Pairwise (fun g₁ g₂ =>
    (P.toList.drop (saP.getD (g₁.getD 0 0) 0)).take d <
      (P.toList.drop (saP.getD (g₂.getD 0 0) 0)).take d) ∧
  (allGroups.map Array.toList).flatten =
    (List.range k).filter (fun r => decide (saP.getD r 0 + d < P.size)) ∧
  (∀ hpos : 0 < curGroup.size,
    let prev := curGroup[curGroup.size - 1]'(by omega)
    prev < k ∧
    (∀ t, prev < t → t < k → runLcp ≤ lcpP.getD t 0) ∧
    ((prev + 1 = k ∧ runLcp = P.size) ∨ ∃ t, prev < t ∧ t < k ∧ runLcp = lcpP.getD t 0))

private theorem lcp_min_eq_lcpLen {P saP lcpP : Array ℕ}
    (hsaP : IsSuffixArray P.toList saP.toList)
    (hlcp_list : lcpP.toList = lcpArray P.toList saP.toList)
    {prev k runLcp : ℕ} (hpk : prev < k) (hk : k < P.size)
    (hmin_le : ∀ t, prev < t → t < k → runLcp ≤ lcpP.getD t 0)
    (hmin_eq : (prev + 1 = k ∧ runLcp = P.size) ∨
      ∃ t, prev < t ∧ t < k ∧ runLcp = lcpP.getD t 0) :
    min runLcp (lcpP.getD k 0) =
      List.lcpLen (P.toList.drop (saP.getD prev 0)) (P.toList.drop (saP.getD k 0)) := by
  have hsa_sz : saP.size = P.size := by simpa using hsaP.length_eq
  have hlcp_sz : lcpP.size = P.size := by
    have := congrArg List.length hlcp_list
    simpa [length_lcpArray, hsaP.length_eq] using this
  have hget_sa : ∀ r (hr : r < P.size),
      saP.getD r 0 = saP.toList[r]'(by simpa [hsa_sz] using hr) := fun r hr => by
    rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by omega), Option.getD_some]
  have hget_lcp : ∀ r (hr : r < P.size),
      lcpP.getD r 0 = (lcpArray P.toList saP.toList)[r]'(by
        rw [length_lcpArray, hsaP.length_eq]; simpa using hr) := fun r hr => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      ← Array.getElem_toList]
    exact List.getElem_of_eq hlcp_list _
  obtain ⟨hall_ge, rMin, hrMin_lt, hrMin_gt, hrMin_le, hrMin_eq⟩ :=
    lcpLen_suffix_interval_min hsaP hpk (by simpa [hsa_sz] using hk)
  have hget_k : lcpP.getD k 0 ≤ P.size := by
    have hk_lcp : k < (lcpArray P.toList saP.toList).length := by
      rw [length_lcpArray, hsaP.length_eq]; simpa using hk
    rw [hget_lcp k hk, getElem_lcpArray_of_pos _ _ hk_lcp (by omega)]
    exact le_trans (List.le_lcpLen_iff.mp le_rfl).1 (by simp)
  rw [hget_sa prev (by omega), hget_sa k hk]
  apply Nat.le_antisymm
  · have hrMin_P : rMin < P.size := by simpa [hsa_sz] using hrMin_lt
    rw [← hrMin_eq, ← hget_lcp rMin hrMin_P]
    rcases eq_or_lt_of_le hrMin_le with rfl | hlt
    · exact Nat.min_le_right _ _
    · exact le_trans (Nat.min_le_left _ _) (hmin_le rMin hrMin_gt hlt)
  · rcases hmin_eq with ⟨_, rfl⟩ | ⟨t, ht1, ht2, rfl⟩
    · rw [Nat.min_eq_right hget_k, hget_lcp k hk]
      exact hall_ge k (by simpa [hsa_sz] using hk) hpk le_rfl
    · apply le_min
      · rw [hget_lcp t (by omega)]
        exact hall_ge t (by simpa [hsa_sz] using (show t < P.size by omega)) ht1 (by omega)
      · rw [hget_lcp k hk]
        exact hall_ge k (by simpa [hsa_sz] using hk) hpk le_rfl

private theorem collectLevelGroupsLoop_spec (P saP lcpP : Array ℕ) (d : ℕ)
    (hsaP : IsSuffixArray P.toList saP.toList)
    (hlcp_list : lcpP.toList = lcpArray P.toList saP.toList) :
    ∀ k curGroup groups runLcp, k ≤ P.size →
      GroupInv P saP lcpP d k curGroup groups runLcp →
      let res := collectLevelGroupsLoop P.size d saP lcpP k curGroup groups runLcp
      (∀ g ∈ res.val.toList, 0 < g.size ∧
        (∀ r ∈ g.toList, r < P.size ∧ saP.getD r 0 + d < P.size) ∧
        (∀ r ∈ g.toList, (P.toList.drop (saP.getD r 0)).take d =
          (P.toList.drop (saP.getD (g.getD 0 0) 0)).take d)) ∧
      res.val.toList.Pairwise (fun g₁ g₂ =>
        (P.toList.drop (saP.getD (g₁.getD 0 0) 0)).take d <
          (P.toList.drop (saP.getD (g₂.getD 0 0) 0)).take d) ∧
      (res.val.toList.map Array.toList).flatten =
        (List.range P.size).filter (fun r => decide (saP.getD r 0 + d < P.size)) ∧
      res.cost ≤ 6 * (P.size - k) + 2 := by
  have hsa_sz : saP.size = P.size := by simpa using hsaP.length_eq
  have hlcp_sz : lcpP.size = P.size := by
    have := congrArg List.length hlcp_list
    simpa [length_lcpArray, hsaP.length_eq] using this
  have hget_sa : ∀ r (hr : r < P.size),
      saP.getD r 0 = saP.toList[r]'(by simpa [hsa_sz] using hr) := fun r hr => by
    rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by omega), Option.getD_some]
  have hget_lcp_le : ∀ r (hr : r < P.size), lcpP.getD r 0 ≤ P.size := fun r hr => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      ← Array.getElem_toList, List.getElem_of_eq hlcp_list]
    cases r with
    | zero => rw [getElem_lcpArray_zero]; exact Nat.zero_le _
    | succ r' =>
      have hr_lcp : r' + 1 < (lcpArray P.toList saP.toList).length := by
        rw [length_lcpArray, hsaP.length_eq]; simpa using hr
      rw [getElem_lcpArray_of_pos _ _ hr_lcp (Nat.succ_pos _)]
      exact le_trans (List.le_lcpLen_iff.mp le_rfl).1 (by simp)
  intro k
  induction hrem : P.size - k generalizing k with
  | zero =>
    intro curGroup groups runLcp hk hinv
    have hkeq : k = P.size := by omega
    subst hkeq
    unfold collectLevelGroupsLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    obtain ⟨_, h1, h2, h3, _⟩ := hinv
    have hlist : (if curGroup.size > 0 then groups.push curGroup else groups).toList =
        if curGroup.size > 0 then groups.toList ++ [curGroup] else groups.toList := by
      split_ifs <;> simp
    rw [hlist]
    exact ⟨h1, h2, h3, by omega⟩
  | succ rem ih =>
    intro curGroup groups runLcp hk hinv
    have hklt : k < P.size := by omega
    obtain ⟨h0g, h1, h2, h3, h4⟩ := hinv
    have hrange_succ : List.range (k + 1) = List.range k ++ [k] := List.range_succ
    by_cases hact : saP.getD k 0 + d < P.size
    · by_cases hsame : curGroup.size > 0 ∧ min runLcp (lcpP.getD k 0) ≥ d
      · have hstep : collectLevelGroupsLoop P.size d saP lcpP k curGroup groups runLcp =
            (collectLevelGroupsLoop P.size d saP lcpP (k + 1) (curGroup.push k) groups P.size).bind
              fun out => CostM.charge 6 out := by
          conv_lhs => unfold collectLevelGroupsLoop
          simp only [hklt, ↓reduceDIte, hact, ↓reduceIte, hsame.1, hsame.2, and_self]
        dsimp only; rw [hstep]
        simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
        have hpos : 0 < curGroup.size := hsame.1
        obtain ⟨hprev_lt, hmin_le, hmin_eq⟩ := h4 hpos
        set prev := curGroup[curGroup.size - 1]'(by omega)
        have hlcp_eq := lcp_min_eq_lcpLen hsaP hlcp_list hprev_lt hklt hmin_le hmin_eq
        have hprev_mem : prev ∈ curGroup.toList := by
          dsimp only [prev]; rw [← Array.getElem_toList]; exact List.getElem_mem _
        have hcur_mem : curGroup ∈
            (if curGroup.size > 0 then groups.toList ++ [curGroup] else groups.toList) := by
          simp [hpos]
        obtain ⟨_, hcur_bnd, hcur_eq⟩ := h1 curGroup hcur_mem
        have htake_prev_k : (P.toList.drop (saP.getD prev 0)).take d =
            (P.toList.drop (saP.getD k 0)).take d := by
          have hge : d ≤ List.lcpLen (P.toList.drop (saP.getD prev 0))
              (P.toList.drop (saP.getD k 0)) := by rw [← hlcp_eq]; exact hsame.2
          exact (List.le_lcpLen_iff.mp hge).2.2
        have hget0 : (curGroup.push k).getD 0 0 = curGroup.getD 0 0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by simp), Array.getElem?_eq_getElem hpos,
            Array.getElem_push_lt hpos]
        have hinv' : GroupInv P saP lcpP d (k + 1) (curGroup.push k) groups P.size := by
          have hpos' : (curGroup.push k).size > 0 := by simp
          simp only [GroupInv, hpos', ↓reduceIte]
          simp only [hpos, ↓reduceIte] at h1 h2 h3
          refine ⟨fun hz => by simp at hz, ?_, ?_, ?_, ?_⟩
          · intro g hg
            rcases List.mem_append.mp hg with hgm | hgs
            · obtain ⟨ha, hb, hc⟩ := h1 g (List.mem_append_left _ hgm)
              exact ⟨ha, fun r hr => ⟨by have := (hb r hr).1; omega, (hb r hr).2⟩, hc⟩
            · rw [List.mem_singleton.mp hgs]
              refine ⟨by simp, fun r hr => ?_, fun r hr => ?_⟩
              · rw [Array.toList_push, List.mem_append] at hr
                rcases hr with hr1 | hr2
                · exact ⟨by have := (hcur_bnd r hr1).1; omega, (hcur_bnd r hr1).2⟩
                · rw [List.mem_singleton.mp hr2]; exact ⟨by omega, hact⟩
              · rw [hget0]
                rw [Array.toList_push, List.mem_append] at hr
                rcases hr with hr1 | hr2
                · exact hcur_eq r hr1
                · rw [List.mem_singleton.mp hr2, ← htake_prev_k]; exact hcur_eq prev hprev_mem
          · rw [List.pairwise_append] at h2 ⊢
            refine ⟨h2.1, List.pairwise_singleton _ _, fun g hg y hy => ?_⟩
            rw [List.mem_singleton.mp hy, hget0]
            exact h2.2.2 g hg curGroup (List.mem_singleton_self _)
          · simp only [hrange_succ, List.filter_append, List.filter_cons, hact, decide_true,
              ↓reduceIte, List.filter_nil, ← h3, List.map_append, List.map_singleton,
              List.flatten_append, List.flatten_singleton, Array.toList_push, List.append_assoc]
          · intro hp
            have hlast : (curGroup.push k)[(curGroup.push k).size - 1]'(by omega) = k := by
              have hidx : (curGroup.push k).size - 1 = curGroup.size := by simp
              simp only [hidx, Array.getElem_push_eq]
            rw [hlast]
            exact ⟨by omega, fun t ht1 ht2 => by omega, Or.inl ⟨rfl, trivial⟩⟩
        have hrem' : P.size - (k + 1) = rem := by rw [← Nat.sub_sub, hrem]; rfl
        obtain ⟨r1, r2, r3, r4⟩ := ih (k + 1) hrem' (curGroup.push k) groups P.size
          (by omega) hinv'
        exact ⟨r1, r2, r3, by omega⟩
      · set groups' := if curGroup.size > 0 then groups.push curGroup else groups
        have hstep : collectLevelGroupsLoop P.size d saP lcpP k curGroup groups runLcp =
            (collectLevelGroupsLoop P.size d saP lcpP (k + 1) #[k] groups' P.size).bind
              fun out => CostM.charge 6 out := by
          conv_lhs => unfold collectLevelGroupsLoop
          simp only [hklt, ↓reduceDIte, hact, ↓reduceIte, hsame, groups']
        dsimp only; rw [hstep]
        simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
        have hgp_list : groups'.toList =
            if curGroup.size > 0 then groups.toList ++ [curGroup] else groups.toList := by
          dsimp only [groups']; split_ifs <;> simp
        have hinv' : GroupInv P saP lcpP d (k + 1) #[k] groups' P.size := by
          have hpos' : (#[k] : Array ℕ).size > 0 := by simp
          simp only [GroupInv, hpos', ↓reduceIte, hgp_list]
          refine ⟨fun hz => by simp at hz, ?_, ?_, ?_, ?_⟩
          · intro g hg
            rcases List.mem_append.mp hg with hgm | hgs
            · obtain ⟨ha, hb, hc⟩ := h1 g hgm
              exact ⟨ha, fun r hr => ⟨by have := (hb r hr).1; omega, (hb r hr).2⟩, hc⟩
            · rw [List.mem_singleton.mp hgs]
              refine ⟨by simp, fun r hr => ?_, fun r hr => ?_⟩
              · simp only [List.mem_singleton] at hr; subst hr; exact ⟨by omega, hact⟩
              · simp only [List.mem_singleton] at hr; subst hr; rfl
          · rw [List.pairwise_append]
            refine ⟨h2, List.pairwise_singleton _ _, fun g hg y hy => ?_⟩
            rw [List.mem_singleton.mp hy]
            have hy0 : (#[k] : Array ℕ).getD 0 0 = k := by simp
            rw [hy0]
            by_cases hpos : 0 < curGroup.size
            · simp only [hpos, ↓reduceIte] at h1 h2 hg
              have hlcp_lt : min runLcp (lcpP.getD k 0) < d := by omega
              obtain ⟨hprev_lt, hmin_le, hmin_eq⟩ := h4 hpos
              set prev := curGroup[curGroup.size - 1]'(by omega)
              have hlcp_eq := lcp_min_eq_lcpLen hsaP hlcp_list hprev_lt hklt hmin_le hmin_eq
              have hprev_mem : prev ∈ curGroup.toList := by
                dsimp only [prev]; rw [← Array.getElem_toList]; exact List.getElem_mem _
              obtain ⟨_, hcur_bnd, hcur_eq⟩ := h1 curGroup (List.mem_append_right _ (by simp))
              have hprev_act : saP.getD prev 0 + d < P.size := (hcur_bnd prev hprev_mem).2
              have hne_take : (P.toList.drop (saP.getD prev 0)).take d ≠
                  (P.toList.drop (saP.getD k 0)).take d := by
                intro heq
                have hge : d ≤ List.lcpLen (P.toList.drop (saP.getD prev 0))
                    (P.toList.drop (saP.getD k 0)) :=
                  List.le_lcpLen_iff.mpr
                    ⟨by rw [List.length_drop, Array.length_toList]; omega,
                     by rw [List.length_drop, Array.length_toList]; omega, heq⟩
                omega
              have hdrop_lt : P.toList.drop (saP.getD prev 0) < P.toList.drop (saP.getD k 0) := by
                rw [hget_sa prev (by omega), hget_sa k hklt]
                exact hsaP.drop_lt_drop hprev_lt (by simpa [hsa_sz] using hklt)
              have hcur_lt_k : (P.toList.drop (saP.getD (curGroup.getD 0 0) 0)).take d <
                  (P.toList.drop (saP.getD k 0)).take d := by
                rw [← hcur_eq prev hprev_mem]
                exact list_take_lt_of_lt_ne hdrop_lt
                  (by rw [List.length_drop, Array.length_toList]; omega)
                  (by rw [List.length_drop, Array.length_toList]; omega) hne_take
              rcases List.mem_append.mp hg with hgm | hgs
              · exact lt_trans
                  ((List.pairwise_append.mp h2).2.2 g hgm curGroup (List.mem_singleton_self _))
                  hcur_lt_k
              · rw [List.mem_singleton.mp hgs]; exact hcur_lt_k
            · have hc0 : curGroup.size = 0 := by omega
              have hgs0 : groups.size = 0 := h0g hc0
              have hgnil : groups.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hgs0)
              simp only [hc0, gt_iff_lt, lt_irrefl, ↓reduceIte, hgnil] at hg
              cases hg
          · simp only [hrange_succ, List.filter_append, List.filter_cons, hact, decide_true,
              ↓reduceIte, List.filter_nil, ← h3, List.map_append, List.map_singleton,
              List.flatten_append, List.flatten_singleton]
          · intro _
            have h0 : (#[k] : Array ℕ)[(#[k] : Array ℕ).size - 1]'(by simp) = k := rfl
            rw [h0]
            exact ⟨by omega, fun t ht1 ht2 => by omega, Or.inl ⟨rfl, trivial⟩⟩
        obtain ⟨r1, r2, r3, r4⟩ := ih (k + 1) (by omega) #[k] groups' P.size (by omega) hinv'
        exact ⟨r1, r2, r3, by omega⟩
    · set runLcp' := if curGroup.size > 0 then min runLcp (lcpP.getD k 0) else runLcp
      have hstep : collectLevelGroupsLoop P.size d saP lcpP k curGroup groups runLcp =
          (collectLevelGroupsLoop P.size d saP lcpP (k + 1) curGroup groups runLcp').bind
            fun out => CostM.charge 4 out := by
        conv_lhs => unfold collectLevelGroupsLoop
        simp only [hklt, ↓reduceDIte, hact, ↓reduceIte, runLcp']
      dsimp only; rw [hstep]
      simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
      have hinv' : GroupInv P saP lcpP d (k + 1) curGroup groups runLcp' := by
        refine ⟨h0g, fun g hg => ?_, h2, ?_, ?_⟩
        · obtain ⟨ha, hb, hc⟩ := h1 g hg
          exact ⟨ha, fun r hr => ⟨by have := (hb r hr).1; omega, (hb r hr).2⟩, hc⟩
        · simp only [hrange_succ, List.filter_append, List.filter_cons, hact, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
          exact h3
        · intro hpos
          obtain ⟨hprev_lt, hmin_le, hmin_eq⟩ := h4 hpos
          dsimp only [runLcp']
          simp only [hpos, ↓reduceIte]
          refine ⟨by omega, fun t ht1 ht2 => ?_, ?_⟩
          · by_cases htk : t = k
            · subst htk; exact Nat.min_le_right _ _
            · exact le_trans (Nat.min_le_left _ _) (hmin_le t ht1 (by omega))
          · right
            rcases hmin_eq with ⟨_, rfl⟩ | ⟨t, ht1, ht2, rfl⟩
            · exact ⟨k, hprev_lt, by omega, Nat.min_eq_right (hget_lcp_le k hklt)⟩
            · rcases le_total (lcpP.getD t 0) (lcpP.getD k 0) with hle | hle
              · exact ⟨t, ht1, by omega, Nat.min_eq_left hle⟩
              · exact ⟨k, hprev_lt, by omega, Nat.min_eq_right hle⟩
      obtain ⟨r1, r2, r3, r4⟩ := ih (k + 1) (by omega) curGroup groups runLcp' (by omega) hinv'
      exact ⟨r1, r2, r3, by omega⟩

/-- Exact specification of `collectLevelGroups`. -/
theorem collectLevelGroups_spec (P saP lcpP : Array ℕ) (d : ℕ)
    (hsaP : IsSuffixArray P.toList saP.toList)
    (hlcp_list : lcpP.toList = lcpArray P.toList saP.toList) :
    let res := collectLevelGroups P.size d saP lcpP
    (∀ g ∈ res.val.toList, 0 < g.size ∧
      (∀ r ∈ g.toList, r < P.size ∧ saP.getD r 0 + d < P.size) ∧
      (∀ r ∈ g.toList, (P.toList.drop (saP.getD r 0)).take d =
        (P.toList.drop (saP.getD (g.getD 0 0) 0)).take d)) ∧
    res.val.toList.Pairwise (fun g₁ g₂ =>
      (P.toList.drop (saP.getD (g₁.getD 0 0) 0)).take d <
        (P.toList.drop (saP.getD (g₂.getD 0 0) 0)).take d) ∧
    (res.val.toList.map Array.toList).flatten =
      (List.range P.size).filter (fun r => decide (saP.getD r 0 + d < P.size)) ∧
    res.val.size ≤ P.size ∧
    (res.val.toList.map Array.size).sum ≤ P.size ∧
    res.cost ≤ 6 * P.size + 2 := by
  have hinv0 : GroupInv P saP lcpP d 0 #[] #[] P.size := by
    refine ⟨fun _ => rfl, fun g hg => ?_, ?_, ?_, fun h => by simp at h⟩
    · simp at hg
    · simp
    · simp
  unfold collectLevelGroups
  obtain ⟨h1, h2, h3, hcost⟩ :=
    collectLevelGroupsLoop_spec P saP lcpP d hsaP hlcp_list 0 #[] #[] P.size (Nat.zero_le _) hinv0
  simp only [Nat.sub_zero] at hcost
  set gs := (collectLevelGroupsLoop P.size d saP lcpP 0 #[] #[] P.size).val
  have hsum_eq : (gs.toList.map Array.size).sum = (gs.toList.map Array.toList).flatten.length := by
    rw [List.length_flatten, List.map_map]; rfl
  have hsum_le : (gs.toList.map Array.size).sum ≤ P.size := by
    rw [hsum_eq, h3]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hsz_le : gs.size ≤ (gs.toList.map Array.size).sum := by
    rw [← Array.length_toList]
    have hge1 : ∀ g ∈ gs.toList, 1 ≤ g.size := fun g hg => (h1 g hg).1
    generalize gs.toList = L at hge1 ⊢
    induction L with
    | nil => simp
    | cons g rest ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1g := hge1 g (List.mem_cons_self ..)
      have hih := ih (fun x hx => hge1 x (List.mem_cons_of_mem _ hx))
      omega
  exact ⟨h1, h2, h3, le_trans hsz_le hsum_le, hsum_le, hcost⟩

private theorem group_targets_eq_of_collect {P saP : Array ℕ} {d : ℕ}
    (hsaP : IsSuffixArray P.toList saP.toList)
    {gs : List (Array ℕ)}
    (h1 : ∀ g ∈ gs, 0 < g.size ∧
      (∀ r ∈ g.toList, r < P.size ∧ saP.getD r 0 + d < P.size) ∧
      (∀ r ∈ g.toList, (P.toList.drop (saP.getD r 0)).take d =
        (P.toList.drop (saP.getD (g.getD 0 0) 0)).take d))
    (h2 : gs.Pairwise (fun g₁ g₂ =>
      (P.toList.drop (saP.getD (g₁.getD 0 0) 0)).take d <
        (P.toList.drop (saP.getD (g₂.getD 0 0) 0)).take d))
    (h3 : (gs.map Array.toList).flatten =
      (List.range P.size).filter (fun r => decide (saP.getD r 0 + d < P.size)))
    {g : Array ℕ} (hg : g ∈ gs) :
    let S := (P.toList.drop (saP.getD (g.getD 0 0) 0)).take d
    g.toList.map (fun r => saP.getD r 0 + d) = groupTargets P saP S := by
  have hsa_sz : saP.size = P.size := by simpa using hsaP.length_eq
  set S := (P.toList.drop (saP.getD (g.getD 0 0) 0)).take d
  have hS_len : S.length = d := by
    have hg0 : g.getD 0 0 ∈ g.toList := by
      have hp := (h1 g hg).1
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp, Option.getD_some,
        ← Array.getElem_toList]
      exact List.getElem_mem _
    have hact := ((h1 g hg).2.1 _ hg0).2
    rw [List.length_take, List.length_drop, Array.length_toList]; omega
  -- Rewrite `saP.toList` as `(List.range P.size).map (fun r => saP.getD r 0)`.
  have hsa_range : saP.toList = (List.range P.size).map (fun r => saP.getD r 0) := by
    apply List.ext_getElem
    · simp [hsa_sz]
    · intro r hr1 hr2
      have hrP : r < P.size := by simpa [hsa_sz] using hr1
      simp only [List.getElem_map, List.getElem_range]
      rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega), Option.getD_some]
  -- Every group in `gs` has a distinct `d`-prefix, so filtering `(gs.map toList).flatten`
  -- by `S <+: P.drop (saP.getD r 0)` keeps ONLY `g.toList`.
  have hpref_iff : ∀ r, saP.getD r 0 + d < P.size →
      (S <+: P.toList.drop (saP.getD r 0) ↔ (P.toList.drop (saP.getD r 0)).take d = S) := by
    intro r hr
    constructor
    · intro hp
      obtain ⟨t, ht⟩ := hp
      rw [← ht]; conv_lhs => rw [← hS_len]; exact List.take_left
    · intro heq; rw [← heq]; exact List.take_prefix d _
  have hfilt_flat : ((gs.map Array.toList).flatten).filter
      (fun r => decide (S <+: P.toList.drop (saP.getD r 0))) = g.toList := by
    have hne_of_pw : ∀ {a b : Array ℕ},
        (P.toList.drop (saP.getD (a.getD 0 0) 0)).take d <
          (P.toList.drop (saP.getD (b.getD 0 0) 0)).take d →
        (P.toList.drop (saP.getD (a.getD 0 0) 0)).take d ≠
          (P.toList.drop (saP.getD (b.getD 0 0) 0)).take d :=
      fun h heq => lt_irrefl _ (heq ▸ h)
    have hgo : ∀ (L : List (Array ℕ)),
        (∀ x ∈ L, 0 < x.size ∧
          (∀ r ∈ x.toList, r < P.size ∧ saP.getD r 0 + d < P.size) ∧
          (∀ r ∈ x.toList, (P.toList.drop (saP.getD r 0)).take d =
            (P.toList.drop (saP.getD (x.getD 0 0) 0)).take d)) →
        L.Pairwise (fun g₁ g₂ =>
          (P.toList.drop (saP.getD (g₁.getD 0 0) 0)).take d <
            (P.toList.drop (saP.getD (g₂.getD 0 0) 0)).take d) →
        ((∀ x ∈ L, (P.toList.drop (saP.getD (x.getD 0 0) 0)).take d ≠ S) →
          ((L.map Array.toList).flatten).filter
            (fun r => decide (S <+: P.toList.drop (saP.getD r 0))) = []) ∧
        (g ∈ L → ((L.map Array.toList).flatten).filter
          (fun r => decide (S <+: P.toList.drop (saP.getD r 0))) = g.toList) := by
      intro L
      induction L with
      | nil => intro _ _; exact ⟨fun _ => rfl, fun h => (by cases h)⟩
      | cons x rest ih =>
        intro h1L h2L
        obtain ⟨hx_rel, hpw_r⟩ := List.pairwise_cons.mp h2L
        obtain ⟨hnone_r, hmem_r⟩ := ih (fun y hy => h1L y (List.mem_cons_of_mem _ hy)) hpw_r
        have hx1 := h1L x (List.mem_cons_self ..)
        simp only [List.map_cons, List.flatten_cons, List.filter_append]
        have hfilt_x_ne : (P.toList.drop (saP.getD (x.getD 0 0) 0)).take d ≠ S →
            x.toList.filter (fun r => decide (S <+: P.toList.drop (saP.getD r 0))) = [] := by
          intro hne
          rw [List.filter_eq_nil_iff]
          intro r hr
          simp only [decide_eq_true_eq]
          rw [hpref_iff r (hx1.2.1 r hr).2, hx1.2.2 r hr]
          exact hne
        have hfilt_x_eq : (P.toList.drop (saP.getD (x.getD 0 0) 0)).take d = S →
            x.toList.filter (fun r => decide (S <+: P.toList.drop (saP.getD r 0))) = x.toList := by
          intro heq
          rw [List.filter_eq_self]
          intro r hr
          simp only [decide_eq_true_eq]
          rw [hpref_iff r (hx1.2.1 r hr).2, hx1.2.2 r hr]
          exact heq
        refine ⟨fun hne => ?_, fun hgm => ?_⟩
        · rw [hfilt_x_ne (hne x (List.mem_cons_self ..)),
            hnone_r (fun y hy => hne y (List.mem_cons_of_mem _ hy)), List.nil_append]
        · rcases List.mem_cons.mp hgm with rfl | hgr
          · rw [hfilt_x_eq rfl, hnone_r (fun y hy => (hne_of_pw (hx_rel y hy)).symm),
              List.append_nil]
          · have hlt_xg := hx_rel g hgr
            rw [hfilt_x_ne (hne_of_pw hlt_xg), List.nil_append, hmem_r hgr]
    exact (hgo gs h1 h2).2 hg
  dsimp only
  unfold groupTargets
  rw [hS_len, hsa_range, List.filter_map, List.map_map, ← hfilt_flat, h3, List.filter_filter]
  congr 1
  refine List.filter_congr fun r _ => ?_
  by_cases h1r : saP.getD r 0 + d < P.size <;> simp [Bool.and_comm]

/-! ## Prefix Trie Edge Keys & Level Construction -/

/-- Packed FKS key `u * (σ + 1) + c` for a prefix-trie transition `(u, c)`. -/
@[expose] def ptEdgeKey (nodeCap σ u c : ℕ) (hu : u ≤ nodeCap) (hc : c < σ + 1) :
    Fin ((nodeCap + 1) * (σ + 1)) :=
  ⟨u * (σ + 1) + c, by
    have h1 : u * (σ + 1) ≤ nodeCap * (σ + 1) := Nat.mul_le_mul_right _ hu
    have h2 : (nodeCap + 1) * (σ + 1) = nodeCap * (σ + 1) + (σ + 1) := by ring
    omega⟩

private theorem ptEdgeKey_inj {nodeCap σ u₁ c₁ u₂ c₂ : ℕ}
    {hu₁ : u₁ ≤ nodeCap} {hc₁ : c₁ < σ + 1} {hu₂ : u₂ ≤ nodeCap} {hc₂ : c₂ < σ + 1}
    (h : ptEdgeKey nodeCap σ u₁ c₁ hu₁ hc₁ = ptEdgeKey nodeCap σ u₂ c₂ hu₂ hc₂) :
    u₁ = u₂ ∧ c₁ = c₂ := by
  have hv : u₁ * (σ + 1) + c₁ = u₂ * (σ + 1) + c₂ := congrArg Fin.val h
  have hq : u₁ = u₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (u₁ + 1) * (σ + 1) ≤ u₂ * (σ + 1) := Nat.mul_le_mul_right _ (by omega)
      have : (u₁ + 1) * (σ + 1) = u₁ * (σ + 1) + (σ + 1) := by ring
      omega
    · have : (u₂ + 1) * (σ + 1) ≤ u₁ * (σ + 1) := Nat.mul_le_mul_right _ (by omega)
      have : (u₂ + 1) * (σ + 1) = u₂ * (σ + 1) + (σ + 1) := by ring
      omega
  subst hq
  exact ⟨rfl, by omega⟩

private def collectGroupIvs (ms : Array (Option (ℕ × ℕ))) (P saP : Array ℕ)
    (d newId : ℕ) (g : Array ℕ) (t : ℕ) (nextPar : Array ℕ) (ivs : Array (ℕ × ℕ × ℕ)) :
    CostM (Array ℕ × Array (ℕ × ℕ × ℕ)) :=
  if h : t < g.size then
    let k := g[t]'h
    let j := saP.getD k 0
    let nextPar' := nextPar.setIfInBounds k newId
    let ivs' := match ms.getD (j + d) none with
      | some (lo, hi) => ivs.push (lo, hi, P.size - (j + d))
      | none => ivs
    (collectGroupIvs ms P saP d newId g (t + 1) nextPar' ivs').bind fun out => CostM.charge 5 out
  else
    CostM.charge 1 (nextPar, ivs)
termination_by g.size - t

private theorem collectGroupIvs_spec (ms : Array (Option (ℕ × ℕ))) (P saP : Array ℕ)
    (d newId : ℕ) (g : Array ℕ) :
    ∀ t nextPar ivs, t ≤ g.size →
      let res := collectGroupIvs ms P saP d newId g t nextPar ivs
      res.val.1.size = nextPar.size ∧
      (∀ r < nextPar.size,
        (r ∈ g.toList.drop t → res.val.1.getD r 0 = newId) ∧
        (r ∉ g.toList.drop t → res.val.1.getD r 0 = nextPar.getD r 0)) ∧
      res.val.2.toList = ivs.toList ++
        ((g.toList.drop t).map (fun k => saP.getD k 0 + d)).filterMap
          (fun i => (ms.getD i none).map fun p => (p.1, p.2, P.size - i)) ∧
      res.val.2.size ≤ ivs.size + (g.size - t) ∧
      res.cost ≤ 5 * (g.size - t) + 1 := by
  intro t
  induction hrem : g.size - t generalizing t with
  | zero =>
    intro nextPar ivs ht
    have hteq : t = g.size := by omega
    subst hteq
    unfold collectGroupIvs
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    refine ⟨trivial, fun r _ => ⟨fun h => ?_, fun _ => trivial⟩, ?_, by omega, by omega⟩
    · rw [List.drop_of_length_le (by simp)] at h; cases h
    · rw [List.drop_of_length_le (by simp)]; simp
  | succ rem ih =>
    intro nextPar ivs ht
    have htlt : t < g.size := by omega
    set k := g[t]'htlt
    set j := saP.getD k 0
    set nextPar' := nextPar.setIfInBounds k newId
    set ivs' := match ms.getD (j + d) none with
      | some (lo, hi) => ivs.push (lo, hi, P.size - (j + d))
      | none => ivs
    have hstep : collectGroupIvs ms P saP d newId g t nextPar ivs =
        (collectGroupIvs ms P saP d newId g (t + 1) nextPar' ivs').bind fun out =>
          CostM.charge 5 out := by
      conv_lhs => unfold collectGroupIvs
      simp only [htlt, ↓reduceDIte, k, j, nextPar', ivs']
    obtain ⟨hsz, hpar, hivs, hsz2, hcost⟩ :=
      ih (t + 1) (by omega) nextPar' ivs' (by omega)
    have hnp_sz : nextPar'.size = nextPar.size := Array.size_setIfInBounds
    have hdrop : g.toList.drop t = k :: g.toList.drop (t + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using htlt), Array.getElem_toList]
    have hivs'_list : ivs'.toList = ivs.toList ++
        ((ms.getD (j + d) none).map fun p => (p.1, p.2, P.size - (j + d))).toList := by
      dsimp only [ivs']
      cases ms.getD (j + d) none <;> simp
    have hivs'_sz : ivs'.size ≤ ivs.size + 1 := by
      dsimp only [ivs']
      cases ms.getD (j + d) none <;> simp
    dsimp only; rw [hstep]
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    refine ⟨by omega, fun r hr => ?_, ?_, by omega, by omega⟩
    · obtain ⟨hin, hout⟩ := hpar r (by omega)
      have hset_eq : nextPar'.getD r 0 = if r = k then newId else nextPar.getD r 0 := by
        dsimp only [nextPar']
        rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by rw [Array.size_setIfInBounds]; exact hr),
          Array.getElem?_eq_getElem hr, Option.getD_some, Option.getD_some]
        by_cases hrk : r = k
        · subst hrk; simp [Array.getElem_setIfInBounds_self]
        · simp only [hrk, ↓reduceIte]
          exact Array.getElem_setIfInBounds_ne hr (Ne.symm hrk)
      rw [hdrop, List.mem_cons]
      refine ⟨fun hmem => ?_, fun hnot => ?_⟩
      · by_cases hrt : r ∈ g.toList.drop (t + 1)
        · exact hin hrt
        · have hrk : r = k := hmem.resolve_right hrt
          rw [hout hrt, hset_eq]; simp only [hrk, ↓reduceIte]
      · have hrk : r ≠ k := fun h => hnot (Or.inl h)
        have hrt : r ∉ g.toList.drop (t + 1) := fun h => hnot (Or.inr h)
        rw [hout hrt, hset_eq]; simp only [hrk, ↓reduceIte]
    · rw [hivs, hivs'_list, hdrop, List.map_cons, List.filterMap_cons, List.append_assoc]
      cases ms.getD (j + d) none with
      | none => simp
      | some p => simp only [Option.map_some, Option.toList_some, List.singleton_append]; rfl

/-- Packed FKS prefix-trie edge list, per-node decomposed intervals, and parent node array. -/
abbrev LevelState (n σ nodeCap : ℕ) :=
  List (Fin ((nodeCap + 1) * (σ + 1)) × ℕ) × Array (Array (Fin n × (ℕ × ℕ))) × Array ℕ

/-- Process all level-`d` prefix groups, adding trie edges and laminar-decomposed interval arrays
in deterministic `O(P.size)` steps. -/
def processLevelGroups (n σ nodeCap : ℕ) (P saP : Array ℕ)
    (ms : Array (Option (ℕ × ℕ))) (d : ℕ) (groups : Array (Array ℕ))
    (parNode : Array ℕ) (gi : ℕ)
    (edges : List (Fin ((nodeCap + 1) * (σ + 1)) × ℕ))
    (groupItems : Array (Array (Fin n × (ℕ × ℕ)))) (nextPar : Array ℕ) :
    CostM (LevelState n σ nodeCap) :=
  if h : gi < groups.size then
    let g := groups[gi]'h
    let k0 := g.getD 0 0
    let j0 := saP.getD k0 0
    let pNode := parNode.getD k0 0
    let ch := P.getD (j0 + d - 1) 0
    let newId := groupItems.size
    let edges' :=
      if he : pNode ≤ nodeCap ∧ ch < σ + 1 then
        (ptEdgeKey nodeCap σ pNode ch he.1 he.2, newId) :: edges
      else edges
    (collectGroupIvs ms P saP d newId g 0 nextPar #[]).bind fun pi =>
      (disjointDecompose n pi.2).bind fun decomp =>
        (processLevelGroups n σ nodeCap P saP ms d groups parNode (gi + 1)
          edges' (groupItems.push decomp) pi.1).bind fun out => CostM.charge 8 out
  else
    CostM.charge 2 (edges, groupItems, nextPar)
termination_by groups.size - gi

/-- Level-`d` inductive invariant for prefix-trie edges, per-node laminar decompositions, and
parent pointers. -/
@[expose] def LevelInv (n σ nodeCap : ℕ)
    (P saP : Array ℕ) (ms : Array (Option (ℕ × ℕ))) (d : ℕ)
    (edges : List (Fin ((nodeCap + 1) * (σ + 1)) × ℕ))
    (groupItems : Array (Array (Fin n × (ℕ × ℕ)))) (parNode : Array ℕ) : Prop :=
  0 < groupItems.size ∧
  groupItems.size ≤ d * P.size + 1 ∧
  edges.length = groupItems.size - 1 ∧
  (edges.map Prod.fst).Nodup ∧
  (∀ e ∈ edges, e.1.val < groupItems.size * (σ + 1)) ∧
  parNode.size = P.size ∧
  (groupItems.toList.map Array.size).sum ≤ 2 * (d + 1) * P.size ∧
  ∃ nodeWord : ℕ → List ℕ,
    nodeWord 0 = [] ∧
    (∀ u < groupItems.size, (nodeWord u).length ≤ d ∧
      (nodeWord u = [] ∨ ∃ j, j + (nodeWord u).length < P.size ∧
        nodeWord u <+: P.toList.drop j)) ∧
    (∀ u₁ u₂, u₁ < groupItems.size → u₂ < groupItems.size →
      nodeWord u₁ = nodeWord u₂ → u₁ = u₂) ∧
    (∀ S : List ℕ, S.length ≤ d →
      (S = [] ∨ ∃ j, j + S.length < P.size ∧ S <+: P.toList.drop j) →
      ∃ u < groupItems.size, nodeWord u = S) ∧
    (∀ u < groupItems.size, ∀ (c : ℕ) (hc : c < σ + 1) (hu_cap : u ≤ nodeCap),
      match edges.lookup (ptEdgeKey nodeCap σ u c hu_cap hc) with
      | some v => v < groupItems.size ∧ nodeWord v = nodeWord u ++ [c]
      | none => ∀ v < groupItems.size, nodeWord v ≠ nodeWord u ++ [c]) ∧
    (∀ k < P.size, saP.getD k 0 + d < P.size →
      parNode.getD k 0 < groupItems.size ∧
      nodeWord (parNode.getD k 0) = (P.toList.drop (saP.getD k 0)).take d) ∧
    (∀ u (hu : u < groupItems.size),
      DisjointSorted n (outToIvs (groupItems[u]'hu)) ∧
      (∀ i j (hi : i < (groupItems[u]'hu).size) (hj : j < (groupItems[u]'hu).size),
        i < j → ((groupItems[u]'hu)[i]'hi).1 < ((groupItems[u]'hu)[j]'hj).1) ∧
      (∀ r, firstCovering (outToIvs (groupItems[u]'hu)) r =
        lastCovering (groupIvs ms P saP (nodeWord u)) r))

private theorem list_lookup_cons_key {α β : Type*} [BEq α]
    (k₁ k₂ : α) (v : β) (l : List (α × β)) :
    ((k₁, v) :: l).lookup k₂ = if k₂ == k₁ then some v else l.lookup k₂ := by
  cases h : (k₂ == k₁) <;> simp [List.lookup, h]

private theorem lookup_eq_none_of_forall_ne {α β : Type*} [BEq α] [LawfulBEq α]
    {k : α} {l : List (α × β)} (h : ∀ p ∈ l, p.1 ≠ k) : l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rw [list_lookup_cons_key]
    have hne : k ≠ p.1 := (h p (List.mem_cons_self ..)).symm
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

private theorem not_mem_map_fst_of_lookup_none {α β : Type*} [BEq α] [LawfulBEq α]
    {k : α} {l : List (α × β)} (h : l.lookup k = none) : k ∉ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [list_lookup_cons_key] at h
    by_cases heq : k = p.1
    · simp [heq] at h
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨heq, ih h⟩

/-- Exact level-`d` transition specification of `processLevelGroups` (`≤ 30 * P.size + 2` steps). -/
theorem processLevelGroups_spec {n σ nodeCap : ℕ}
    {T : Array ℕ} {stT : SuffixTree} {P saP lcpP : Array ℕ}
    (hTn : T.size = n) (hvalT : stT.Valid T σ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ)
    (hsaP : IsSuffixArray P.toList saP.toList)
    (hlcp_list : lcpP.toList = lcpArray P.toList saP.toList)
    (d : ℕ) (hd_pos : 1 ≤ d) (hcap : d * P.size + 1 ≤ nodeCap + 1)
    {edges0 : List (Fin ((nodeCap + 1) * (σ + 1)) × ℕ)}
    {groupItems0 : Array (Array (Fin n × (ℕ × ℕ)))} {parNode0 : Array ℕ}
    (hinv0 : LevelInv n σ nodeCap P saP (matchingStats stT P).val (d - 1)
      edges0 groupItems0 parNode0) :
    let groups := (collectLevelGroups P.size d saP lcpP).val
    let res := processLevelGroups n σ nodeCap P saP (matchingStats stT P).val d groups parNode0
      0 edges0 groupItems0 (Array.replicate P.size 0)
    LevelInv n σ nodeCap P saP (matchingStats stT P).val d
      res.val.1 res.val.2.1 res.val.2.2 ∧
    res.cost ≤ 30 * P.size + 2 := by
  set ms := (matchingStats stT P).val
  obtain ⟨hg1, hg2, hg3, hg_sz, hg_sum, _⟩ := collectLevelGroups_spec P saP lcpP d hsaP hlcp_list
  set groups := (collectLevelGroups P.size d saP lcpP).val
  obtain ⟨hpos0, hsz0, hed_len0, hed_nd0, hed_bnd0, hpar_sz0, hsum0, nodeWord0, hnw0_nil, hnw0_bnd,
    hnw0_inj, hnw0_cov, hnw0_ed, hpar0, hitems0⟩ := hinv0
  have hd_sub : d - 1 + 1 = d := by omega
  have hgroup_word : ∀ gi (hgi : gi < groups.size),
      let g := groups[gi]'hgi
      let S := (P.toList.drop (saP.getD (g.getD 0 0) 0)).take d
      S.length = d ∧
      S = (P.toList.drop (saP.getD (g.getD 0 0) 0)).take (d - 1) ++
        [P.getD (saP.getD (g.getD 0 0) 0 + d - 1) 0] ∧
      P.getD (saP.getD (g.getD 0 0) 0 + d - 1) 0 < σ := by
    intro gi hgi
    set g := groups[gi]'hgi
    have hgmem : g ∈ groups.toList := by
      dsimp only [g]; rw [← Array.getElem_toList]; exact List.getElem_mem _
    obtain ⟨hgp, hgbnd, _⟩ := hg1 g hgmem
    have hg0 : g.getD 0 0 ∈ g.toList := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hgp, Option.getD_some,
        ← Array.getElem_toList]
      exact List.getElem_mem _
    have hact := (hgbnd _ hg0).2
    set j0 := saP.getD (g.getD 0 0) 0
    have hlt_ch : j0 + d - 1 < P.size := by omega
    have hch_eq : P.getD (j0 + d - 1) 0 = P[j0 + d - 1]'hlt_ch := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt_ch, Option.getD_some]
    refine ⟨by rw [List.length_take, List.length_drop, Array.length_toList]; omega, ?_,
      by rw [hch_eq]; exact hPσ _ hlt_ch⟩
    conv_lhs => rw [← hd_sub]
    rw [List.take_succ_eq_append_getElem (by rw [List.length_drop, Array.length_toList]; omega),
      List.getElem_drop, Array.getElem_toList, hch_eq]
    congr 2; congr 1; omega
  -- Loop invariant over `gi ≤ groups.size`.
  let baseSz := groupItems0.size
  let grpWord : ℕ → List ℕ := fun idx =>
    if h : idx < groups.size then
      (P.toList.drop (saP.getD ((groups[idx]'h).getD 0 0) 0)).take d
    else []
  let nodeWord : ℕ → List ℕ := fun u =>
    if u < baseSz then nodeWord0 u else grpWord (u - baseSz)
  have hgrp_ne : ∀ idx₁ idx₂ (h1 : idx₁ < groups.size) (h2 : idx₂ < groups.size),
      idx₁ < idx₂ → grpWord idx₁ < grpWord idx₂ := by
    intro idx₁ idx₂ h1 h2 hlt
    simp only [grpWord, h1, h2, ↓reduceDIte]
    have := List.pairwise_iff_getElem.mp hg2 idx₁ idx₂ (by simpa using h1) (by simpa using h2) hlt
    simpa [Array.getElem_toList] using this
  have hloop : ∀ gi edges groupItems nextPar, (hgi : gi ≤ groups.size) →
      groupItems.size = baseSz + gi →
      edges.length = groupItems.size - 1 →
      (edges.map Prod.fst).Nodup →
      (∀ e ∈ edges, e.1.val < baseSz * (σ + 1)) →
      nextPar.size = P.size →
      (groupItems.toList.map Array.size).sum ≤
        (groupItems0.toList.map Array.size).sum +
          2 * ((groups.toList.take gi).map Array.size).sum →
      (∀ u < groupItems.size, ∀ (c : ℕ) (hc : c < σ + 1) (hu_cap : u ≤ nodeCap),
        match edges.lookup (ptEdgeKey nodeCap σ u c hu_cap hc) with
        | some v => v < groupItems.size ∧ nodeWord v = nodeWord u ++ [c]
        | none => ∀ v < groupItems.size, nodeWord v ≠ nodeWord u ++ [c]) →
      (∀ idx (hidx : idx < gi), ∀ r ∈ (groups[idx]'(by omega)).toList,
        nextPar.getD r 0 = baseSz + idx) →
      (∀ u (hu : u < groupItems.size),
        DisjointSorted n (outToIvs (groupItems[u]'hu)) ∧
        (∀ i j (hi : i < (groupItems[u]'hu).size) (hj : j < (groupItems[u]'hu).size),
          i < j → ((groupItems[u]'hu)[i]'hi).1 < ((groupItems[u]'hu)[j]'hj).1) ∧
        (∀ r, firstCovering (outToIvs (groupItems[u]'hu)) r =
          lastCovering (groupIvs ms P saP (nodeWord u)) r)) →
      let res := processLevelGroups n σ nodeCap P saP ms d groups parNode0 gi
        edges groupItems nextPar
      res.val.2.1.size = baseSz + groups.size ∧
      res.val.1.length = res.val.2.1.size - 1 ∧
      (res.val.1.map Prod.fst).Nodup ∧
      (∀ e ∈ res.val.1, e.1.val < baseSz * (σ + 1)) ∧
      res.val.2.2.size = P.size ∧
      (res.val.2.1.toList.map Array.size).sum ≤
        (groupItems0.toList.map Array.size).sum + 2 * (groups.toList.map Array.size).sum ∧
      (∀ u < res.val.2.1.size, ∀ (c : ℕ) (hc : c < σ + 1) (hu_cap : u ≤ nodeCap),
        match res.val.1.lookup (ptEdgeKey nodeCap σ u c hu_cap hc) with
        | some v => v < res.val.2.1.size ∧ nodeWord v = nodeWord u ++ [c]
        | none => ∀ v < res.val.2.1.size, nodeWord v ≠ nodeWord u ++ [c]) ∧
      (∀ idx (hidx : idx < groups.size), ∀ r ∈ (groups[idx]'hidx).toList,
        res.val.2.2.getD r 0 = baseSz + idx) ∧
      (∀ u (hu : u < res.val.2.1.size),
        DisjointSorted n (outToIvs (res.val.2.1[u]'hu)) ∧
        (∀ i j (hi : i < (res.val.2.1[u]'hu).size) (hj : j < (res.val.2.1[u]'hu).size),
          i < j → ((res.val.2.1[u]'hu)[i]'hi).1 < ((res.val.2.1[u]'hu)[j]'hj).1) ∧
        (∀ r, firstCovering (outToIvs (res.val.2.1[u]'hu)) r =
          lastCovering (groupIvs ms P saP (nodeWord u)) r)) ∧
      res.cost ≤ 17 * ((groups.toList.drop gi).map Array.size).sum +
        13 * (groups.size - gi) + 2 := by
    intro gi
    induction hrem : groups.size - gi generalizing gi with
    | zero =>
      intro edges groupItems nextPar hgi hsz hlen hnd hebnd hpsz hsum hed hnp hit
      have hgeq : gi = groups.size := by omega
      subst hgeq
      unfold processLevelGroups
      simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
        List.take_of_length_le (by simp : groups.toList.length ≤ groups.size),
        List.drop_of_length_le (by simp : groups.toList.length ≤ groups.size),
        List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero] at hsum ⊢
      exact ⟨hsz, hlen, hnd, hebnd, hpsz, hsum, hed, hnp, hit, by omega⟩
    | succ rem ih =>
      intro edges groupItems nextPar hgi hsz hlen hnd hebnd hpsz hsum hed hnp hit
      have hgilt : gi < groups.size := by omega
      set g := groups[gi]'hgilt
      set k0 := g.getD 0 0
      set j0 := saP.getD k0 0
      set pNode := parNode0.getD k0 0
      set ch := P.getD (j0 + d - 1) 0
      set newId := groupItems.size
      have hgmem : g ∈ groups.toList := by
        dsimp only [g]; rw [← Array.getElem_toList]; exact List.getElem_mem _
      obtain ⟨hg_pos, hg_bnd, hg_eq⟩ := hg1 g hgmem
      have hk0_mem : k0 ∈ g.toList := by
        dsimp only [k0]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hg_pos, Option.getD_some,
          ← Array.getElem_toList]
        exact List.getElem_mem _
      obtain ⟨hk0_lt, hk0_act⟩ := hg_bnd k0 hk0_mem
      obtain ⟨hpNode_lt, hpNode_word⟩ := hpar0 k0 hk0_lt (by omega)
      obtain ⟨hS_len, hS_split, hch_lt⟩ := hgroup_word gi hgilt
      have hpNode_cap : pNode ≤ nodeCap := by
        have h1 : (d - 1) * P.size + 1 ≤ d * P.size + 1 := by
          have := Nat.mul_le_mul_right P.size (Nat.sub_le d 1); omega
        omega
      have hch_cap : ch < σ + 1 := by dsimp only [ch, j0, k0, g]; omega
      have hcond : pNode ≤ nodeCap ∧ ch < σ + 1 := ⟨hpNode_cap, hch_cap⟩
      set key := ptEdgeKey nodeCap σ pNode ch hpNode_cap hch_cap
      set edges' := (key, newId) :: edges
      have hstep : processLevelGroups n σ nodeCap P saP ms d groups parNode0 gi
            edges groupItems nextPar =
          (collectGroupIvs ms P saP d newId g 0 nextPar #[]).bind fun pi =>
            (disjointDecompose n pi.2).bind fun decomp =>
              (processLevelGroups n σ nodeCap P saP ms d groups parNode0 (gi + 1)
                edges' (groupItems.push decomp) pi.1).bind fun out => CostM.charge 8 out := by
        conv_lhs => unfold processLevelGroups
        simp only [hgilt, ↓reduceDIte, hcond.1, hcond.2, and_self, g, k0, j0, pNode, ch, newId,
          edges', key]
      obtain ⟨hpi_sz, hpi_par, hpi_ivs, hpi_isz, hpi_cost⟩ :=
        collectGroupIvs_spec ms P saP d newId g 0 nextPar #[] (Nat.zero_le _)
      simp only [List.drop_zero, List.nil_append, Array.size_empty,
        Nat.zero_add, Nat.sub_zero] at hpi_par hpi_ivs hpi_isz hpi_cost
      set pi := (collectGroupIvs ms P saP d newId g 0 nextPar #[]).val
      have hnw_new : nodeWord newId = grpWord gi := by
        simp only [nodeWord, newId, hsz, show ¬(baseSz + gi < baseSz) by omega, ↓reduceIte,
          Nat.add_sub_cancel_left]
      have hnw_pNode : nodeWord pNode = nodeWord0 pNode := by
        dsimp only [nodeWord, baseSz, pNode]; simp only [hpNode_lt, ↓reduceIte]
      have hnw_new_eq : nodeWord newId = nodeWord pNode ++ [ch] := by
        rw [hnw_new, hnw_pNode, hpNode_word]
        simpa [grpWord, hgilt, g, k0, j0, ch] using hS_split
      have htarget_eq : g.toList.map (fun k => saP.getD k 0 + d) =
          groupTargets P saP (nodeWord newId) := by
        rw [hnw_new]; simp only [grpWord, hgilt, ↓reduceDIte]
        exact group_targets_eq_of_collect hsaP hg1 hg2 hg3 hgmem
      have hivs_eq : pi.2.toList = groupIvs ms P saP (nodeWord newId) := by
        rw [hpi_ivs, htarget_eq]; rfl
      have hlam_ivs : LaminarSorted n pi.2.toList := by
        rw [hivs_eq, ← hTn]
        exact (matchingStats_subseq_laminar hvalT (groupTargets_lt (nodeWord newId))
          (groupTargets_pairwise hsaP (nodeWord newId))).1
      obtain ⟨hd_sz, hd_cost, hd_disj, hd_sort, hd_cov⟩ := disjointDecompose_spec hlam_ivs
      set decomp := (disjointDecompose n pi.2).val
      -- Show `key` is NOT already in `edges.map Prod.fst` (so `edges'` is `Nodup`).
      have hkey_fresh : ∀ v < groupItems.size, nodeWord v ≠ nodeWord pNode ++ [ch] := by
        intro v hv heq
        rw [← hnw_new_eq, hnw_new] at heq
        by_cases hv0 : v < baseSz
        · simp only [nodeWord, hv0, ↓reduceIte] at heq
          have hlen_v := (hnw0_bnd v hv0).1
          have hlen_g : (grpWord gi).length = d := by simpa [grpWord, hgilt, g, k0] using hS_len
          rw [heq, hlen_g] at hlen_v; omega
        · simp only [nodeWord, hv0, ↓reduceIte] at heq
          have hv_lt : v - baseSz < gi := by omega
          have hlt := hgrp_ne (v - baseSz) gi (by omega) hgilt hv_lt
          exact lt_irrefl _ (heq ▸ hlt)
      have hkey_lookup_none : edges.lookup key = none := by
        have hspec := hed pNode (by omega) ch hch_cap hpNode_cap
        cases hl : edges.lookup key with
        | none => rfl
        | some v =>
          rw [hl] at hspec
          obtain ⟨hv, hveq⟩ := hspec
          exact absurd hveq (hkey_fresh v hv)
      have hkey_notin : key ∉ edges.map Prod.fst :=
        not_mem_map_fst_of_lookup_none hkey_lookup_none
      have hnd' : (edges'.map Prod.fst).Nodup := by
        simp only [edges', List.map_cons, List.nodup_cons]
        exact ⟨hkey_notin, hnd⟩
      have hsum' : ((groupItems.push decomp).toList.map Array.size).sum ≤
          (groupItems0.toList.map Array.size).sum +
            2 * ((groups.toList.take (gi + 1)).map Array.size).sum := by
        rw [Array.toList_push, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, List.take_succ_eq_append_getElem (by simpa using hgilt),
          Array.getElem_toList, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        dsimp only [pi, decomp, g] at hpi_isz hd_sz ⊢
        omega
      have hed' : ∀ u < (groupItems.push decomp).size, ∀ (c : ℕ) (hc : c < σ + 1)
          (hu_cap : u ≤ nodeCap),
          match edges'.lookup (ptEdgeKey nodeCap σ u c hu_cap hc) with
          | some v => v < (groupItems.push decomp).size ∧ nodeWord v = nodeWord u ++ [c]
          | none => ∀ v < (groupItems.push decomp).size, nodeWord v ≠ nodeWord u ++ [c] := by
        intro u hu c hc hu_cap
        dsimp only [edges']
        rw [list_lookup_cons_key]
        by_cases heq_k : ptEdgeKey nodeCap σ u c hu_cap hc = key
        · simp only [heq_k, beq_self_eq_true, ↓reduceIte]
          obtain ⟨rfl, rfl⟩ := ptEdgeKey_inj heq_k
          exact ⟨by simp [newId], hnw_new_eq⟩
        · simp only [beq_eq_false_iff_ne.mpr heq_k, Bool.false_eq_true, ↓reduceIte]
          by_cases hu_old : u < groupItems.size
          · have hspec := hed u hu_old c hc hu_cap
            cases hl : edges.lookup (ptEdgeKey nodeCap σ u c hu_cap hc) with
            | some v =>
              rw [hl] at hspec
              obtain ⟨hv, hveq⟩ := hspec
              exact ⟨by simp; omega, hveq⟩
            | none =>
              rw [hl] at hspec
              intro v hv hveq
              by_cases hv_old : v < groupItems.size
              · exact hspec v hv_old hveq
              · have hv_eq : v = newId := by simp [newId] at hv ⊢; omega
                subst hv_eq
                rw [hnw_new_eq] at hveq
                have hp_eq := List.append_inj_left' hveq (by simp)
                have hc_eq := List.append_inj_right' hveq (by simp)
                have hc_eq' : c = ch := (List.cons.inj hc_eq).1.symm
                have hu_eq : u = pNode := by
                  have h1 : (nodeWord u).length = d - 1 := by
                    rw [← hp_eq, hnw_pNode, hpNode_word, List.length_take, List.length_drop,
                      Array.length_toList]
                    omega
                  have hu0 : u < baseSz := by
                    by_contra hge
                    simp only [nodeWord, hge, ↓reduceIte] at h1
                    have hlen_u := (hgroup_word (u - baseSz) (by omega)).1
                    have : (grpWord (u - baseSz)).length = d := by
                      simpa [grpWord, show u - baseSz < groups.size by omega] using hlen_u
                    omega
                  dsimp only [baseSz] at hu0
                  dsimp only [nodeWord, baseSz, pNode] at hp_eq
                  simp only [hu0, hpNode_lt, ↓reduceIte] at hp_eq
                  exact hnw0_inj u pNode hu0 hpNode_lt hp_eq.symm
                exact heq_k (by subst hu_eq; subst hc_eq'; rfl)
          · -- `u = newId`, so `|nodeWord u| = d`, hence `|nodeWord u ++ [c]| = d + 1`.
            have hu_eq : u = newId := by simp [newId] at hu ⊢; omega
            subst hu_eq
            have hnone : edges.lookup (ptEdgeKey nodeCap σ newId c hu_cap hc) = none := by
              refine lookup_eq_none_of_forall_ne fun p hp heq => ?_
              have hk' := hebnd p hp
              rw [heq] at hk'
              dsimp only [ptEdgeKey] at hk'
              have hge : baseSz * (σ + 1) ≤ newId * (σ + 1) :=
                Nat.mul_le_mul_right (σ + 1) (by omega)
              omega
            rw [hnone]
            intro v hv hveq
            have hlen_rhs : (nodeWord newId ++ [c]).length = d + 1 := by
              rw [List.length_append, List.length_singleton, hnw_new]
              simpa [grpWord, hgilt, g, k0] using hS_len
            have hlen_v : (nodeWord v).length ≤ d := by
              by_cases hv0 : v < baseSz
              · simp only [nodeWord, hv0, ↓reduceIte]; have := (hnw0_bnd v hv0).1; omega
              · simp only [nodeWord, hv0, ↓reduceIte]
                have := (hgroup_word (v - baseSz) (by simp at hv; omega)).1
                have : (grpWord (v - baseSz)).length = d := by
                  simpa [grpWord, show v - baseSz < groups.size by simp at hv; omega]
                    using this
                omega
            rw [hveq] at hlen_v; omega
      have hnp' : ∀ idx (hidx : idx < gi + 1), ∀ r ∈ (groups[idx]'(by omega)).toList,
          pi.1.getD r 0 = baseSz + idx := by
        intro idx hidx r hr
        have hgidx_mem : groups[idx]'(by omega) ∈ groups.toList := by
          rw [← Array.getElem_toList]; exact List.getElem_mem _
        have hr_lt : r < P.size := ((hg1 _ hgidx_mem).2.1 r hr).1
        obtain ⟨hin, hout⟩ := hpi_par r (by omega)
        by_cases hidx_eq : idx = gi
        · subst hidx_eq; rw [hin hr]; omega
        · have hdisj : r ∉ g.toList := by
            intro hrg
            have heq1 := (hg1 (groups[idx]'(by omega)) hgidx_mem).2.2 r hr
            have heq2 := hg_eq r hrg
            have hlt := hgrp_ne idx gi (by omega) hgilt (by omega)
            simp only [grpWord, show idx < groups.size by omega, hgilt, ↓reduceDIte] at hlt
            exact lt_irrefl _ ((heq1.symm.trans heq2) ▸ hlt)
          rw [hout hdisj]; exact hnp idx (by omega) r hr
      have hit' : ∀ u (hu : u < (groupItems.push decomp).size),
          DisjointSorted n (outToIvs ((groupItems.push decomp)[u]'hu)) ∧
          (∀ i j (hi : i < ((groupItems.push decomp)[u]'hu).size)
            (hj : j < ((groupItems.push decomp)[u]'hu).size),
            i < j → (((groupItems.push decomp)[u]'hu)[i]'hi).1 <
              (((groupItems.push decomp)[u]'hu)[j]'hj).1) ∧
          (∀ r, firstCovering (outToIvs ((groupItems.push decomp)[u]'hu)) r =
            lastCovering (groupIvs ms P saP (nodeWord u)) r) := by
        intro u hu
        by_cases hu_old : u < groupItems.size
        · simp only [Array.getElem_push_lt hu_old]; exact hit u hu_old
        · have hueq : u = groupItems.size := by simp at hu; omega
          subst hueq
          simp only [Array.getElem_push_eq]
          refine ⟨hd_disj, hd_sort, fun r => ?_⟩
          rw [hd_cov r, hivs_eq]
      have hebnd' : ∀ e ∈ edges', e.1.val < baseSz * (σ + 1) := by
        intro e he
        rcases List.mem_cons.mp he with rfl | her
        · dsimp only [key, ptEdgeKey]
          have h1 : (pNode + 1) * (σ + 1) ≤ baseSz * (σ + 1) :=
            Nat.mul_le_mul_right (σ + 1) (by omega)
          have h2 : (pNode + 1) * (σ + 1) = pNode * (σ + 1) + (σ + 1) := by ring
          omega
        · exact hebnd e her
      obtain ⟨r1, r2, r3, r3b, r4, r5, r6, r7, r8, r9⟩ :=
        ih (gi + 1) (by omega) edges' (groupItems.push decomp) pi.1 (by omega) (by simp; omega)
          (by simp [edges', hlen]; omega) hnd' hebnd' (by omega) hsum' hed' hnp' hit'
      dsimp only; rw [hstep]
      simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
      refine ⟨r1, r2, r3, r3b, r4, r5, r6, r7, r8, ?_⟩
      have hdrop_eq : ((groups.toList.drop gi).map Array.size).sum =
          g.size + ((groups.toList.drop (gi + 1)).map Array.size).sum := by
        rw [List.drop_eq_getElem_cons (by simpa using hgilt), Array.getElem_toList,
          List.map_cons, List.sum_cons]
      rw [hdrop_eq]
      dsimp only [pi, decomp] at hpi_isz hpi_cost hd_cost r9 ⊢
      omega
  -- Instantiate `hloop` at `gi = 0`.
  have hloop0 := hloop 0 edges0 groupItems0 (Array.replicate P.size 0) (Nat.zero_le _) (by omega)
    hed_len0 hed_nd0 hed_bnd0 Array.size_replicate (by simp) (fun u hu c hc huc => by
      have hspec := hnw0_ed u hu c hc huc
      cases hl : edges0.lookup (ptEdgeKey nodeCap σ u c huc hc) with
      | some v =>
        rw [hl] at hspec; obtain ⟨hv, hveq⟩ := hspec
        exact ⟨hv, by simp [nodeWord, baseSz, hu, hv, hveq]⟩
      | none =>
        rw [hl] at hspec; intro v hv
        simp only [nodeWord, baseSz, hu, hv, ↓reduceIte]; exact hspec v hv)
    (fun _ h => by omega) (fun u hu => by
      have := hitems0 u hu; simp only [nodeWord, baseSz, hu, ↓reduceIte]; exact this)
  obtain ⟨hszF, hlenF, hndF, hebndF, hpszF, hsumF, hedF, hnpF, hitF, hcostF⟩ := hloop0
  simp only [List.drop_zero, Nat.sub_zero] at hcostF
  have hebndF' : ∀ e ∈ (processLevelGroups n σ nodeCap P saP ms d groups parNode0 0 edges0
      groupItems0 (Array.replicate P.size 0)).val.1,
      e.1.val < (processLevelGroups n σ nodeCap P saP ms d groups parNode0 0 edges0
        groupItems0 (Array.replicate P.size 0)).val.2.1.size * (σ + 1) := fun e he =>
    lt_of_lt_of_le (hebndF e he) (Nat.mul_le_mul_right _ (by omega))
  refine ⟨⟨by omega, ?_, hlenF, hndF, hebndF', hpszF, ?_, nodeWord, ?_, ?_, ?_, ?_, hedF, ?_,
    hitF⟩, by omega⟩
  · have hmul : d * P.size = (d - 1) * P.size + P.size := by
      conv_lhs => rw [← hd_sub]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hmul : 2 * (d + 1) * P.size = 2 * (d - 1 + 1) * P.size + 2 * P.size := by
      have : d + 1 = (d - 1 + 1) + 1 := by omega
      rw [this]; ring
    omega
  · simp [nodeWord, baseSz, hpos0, hnw0_nil]
  · intro u hu
    by_cases hu0 : u < baseSz
    · simp only [nodeWord, hu0, ↓reduceIte]
      obtain ⟨hl, hex⟩ := hnw0_bnd u hu0
      exact ⟨by omega, hex⟩
    · simp only [nodeWord, hu0, ↓reduceIte]
      have hidx : u - baseSz < groups.size := by omega
      obtain ⟨hlen, _, _⟩ := hgroup_word (u - baseSz) hidx
      simp only [grpWord, hidx, ↓reduceDIte]
      refine ⟨by omega, Or.inr ?_⟩
      set g := groups[u - baseSz]'hidx
      have hgmem : g ∈ groups.toList := by
        dsimp only [g]; rw [← Array.getElem_toList]; exact List.getElem_mem _
      have hg0 : g.getD 0 0 ∈ g.toList := by
        have hp := (hg1 g hgmem).1
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp, Option.getD_some,
          ← Array.getElem_toList]
        exact List.getElem_mem _
      have hact := ((hg1 g hgmem).2.1 _ hg0).2
      exact ⟨saP.getD (g.getD 0 0) 0, by omega, List.take_prefix d _⟩
  · intro u₁ u₂ hu₁ hu₂ heq
    by_cases h1 : u₁ < baseSz <;> by_cases h2 : u₂ < baseSz
    · simp only [nodeWord, h1, h2, ↓reduceIte] at heq
      exact hnw0_inj u₁ u₂ h1 h2 heq
    · simp only [nodeWord, h1, h2, ↓reduceIte] at heq
      have h1len := (hnw0_bnd u₁ h1).1
      have h2idx : u₂ - baseSz < groups.size := by omega
      have h2len : (grpWord (u₂ - baseSz)).length = d := by
        simpa [grpWord, h2idx] using (hgroup_word (u₂ - baseSz) h2idx).1
      rw [heq, h2len] at h1len; omega
    · simp only [nodeWord, h1, h2, ↓reduceIte] at heq
      have h2len := (hnw0_bnd u₂ h2).1
      have h1idx : u₁ - baseSz < groups.size := by omega
      have h1len : (grpWord (u₁ - baseSz)).length = d := by
        simpa [grpWord, h1idx] using (hgroup_word (u₁ - baseSz) h1idx).1
      rw [← heq, h1len] at h2len; omega
    · simp only [nodeWord, h1, h2, ↓reduceIte] at heq
      have h1idx : u₁ - baseSz < groups.size := by omega
      have h2idx : u₂ - baseSz < groups.size := by omega
      by_contra hne
      rcases lt_or_gt_of_ne (show u₁ - baseSz ≠ u₂ - baseSz by omega) with hlt | hgt
      · exact lt_irrefl _ (heq ▸ hgrp_ne _ _ h1idx h2idx hlt)
      · exact lt_irrefl _ (heq ▸ hgrp_ne _ _ h2idx h1idx hgt)
  · intro S hSlen hSocc
    by_cases hle : S.length ≤ d - 1
    · obtain ⟨u, hu, heq⟩ := hnw0_cov S hle hSocc
      exact ⟨u, by omega, by simp [nodeWord, baseSz, hu, heq]⟩
    · have hSeq : S.length = d := by omega
      rcases hSocc with rfl | ⟨j, hjlt, hSpref⟩
      · simp at hSeq; omega
      · have hjP : j < P.size := by omega
        have hmem_sa : j ∈ saP.toList := hsaP.perm.mem_iff.mpr (List.mem_range.mpr hjP)
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem_sa
        have hsa_sz : saP.size = P.size := by simpa using hsaP.length_eq
        have hkP : k < P.size := by simpa [hsa_sz] using hk
        have hgetk : saP.getD k 0 = j := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
            ← Array.getElem_toList]
          exact hkeq
        have hk_filt :
            k ∈ (List.range P.size).filter (fun r => decide (saP.getD r 0 + d < P.size)) :=
          List.mem_filter.mpr
            ⟨List.mem_range.mpr hkP, by rw [decide_eq_true_iff, hgetk, ← hSeq]; exact hjlt⟩
        rw [← hg3, List.mem_flatten] at hk_filt
        obtain ⟨l, hl_mem, hk_l⟩ := hk_filt
        rw [List.mem_map] at hl_mem
        obtain ⟨g, hg_mem, rfl⟩ := hl_mem
        obtain ⟨idx, hidx, hgeq⟩ := List.mem_iff_getElem.mp hg_mem
        have hidx' : idx < groups.size := by simpa using hidx
        rw [Array.getElem_toList] at hgeq
        refine ⟨baseSz + idx, by omega, ?_⟩
        simp only [nodeWord, show ¬(baseSz + idx < baseSz) by omega, ↓reduceIte,
          Nat.add_sub_cancel_left, grpWord, hidx', ↓reduceDIte]
        rw [hgeq, ← (hg1 g hg_mem).2.2 k hk_l, hgetk]
        obtain ⟨r, hr⟩ := hSpref
        rw [← hr]; conv_lhs => rw [← hSeq]; exact List.take_left
  · intro k hkP hact
    have hk_filt : k ∈ (List.range P.size).filter (fun r => decide (saP.getD r 0 + d < P.size)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hkP, by rw [decide_eq_true_iff]; exact hact⟩
    rw [← hg3, List.mem_flatten] at hk_filt
    obtain ⟨l, hl_mem, hk_l⟩ := hk_filt
    rw [List.mem_map] at hl_mem
    obtain ⟨g, hg_mem, rfl⟩ := hl_mem
    obtain ⟨idx, hidx, hgeq⟩ := List.mem_iff_getElem.mp hg_mem
    have hidx' : idx < groups.size := by simpa using hidx
    rw [Array.getElem_toList] at hgeq
    have hpar_eq := hnpF idx hidx' k (hgeq ▸ hk_l)
    refine ⟨by omega, ?_⟩
    rw [hpar_eq]
    simp only [nodeWord, show ¬(baseSz + idx < baseSz) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, grpWord, hidx', ↓reduceDIte, hgeq]
    exact ((hg1 g hg_mem).2.2 k hk_l).symm

end Papers.arxiv_2508_05124

