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

public import Papers.arxiv_2508_05124.PatternTreesBuild
public import Papers.arxiv_2508_05124.RankCompress
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# `PatternSuffixTrees`: `TREE(P)` and `TREE_S(P)` Indexing & `O(log log n + |S|^2)` Query

Assembles the full Section 3 pattern data structure `PatternSuffixTrees` (`TREE(P)` plus all
nonempty `TREE_S(P)` for `1 ≤ |S| ≤ ε`) from `PatternTreesBuild`:

* `buildPatternTreesFromSALCP`: runs `matchingStats`, level-0 laminar decomposition (`TREE(P)`),
  and levels `1 .. min ε m` in deterministic `O((ε + 1) * m)` steps.
* `PatternSuffixTrees` / `PatternSuffixTrees.Valid`: single FKS prefix trie (`FKSDict`) plus per-
  node static `YFastTrie` predecessor structures using `O((ε + 1) * m)` total words.
* `buildPatternTreesGeneral_lasVegas_spec` / `buildPatternTreesPoly_lasVegas_spec`: Las Vegas
  expected-time `O(m log log m + ε * m)` (general `b`-bit integer alphabet) and `O((c + ε) * m)`
  (polynomial alphabet `σ ≤ (max m 2)^c`) preprocessing theorems.
* `PatternSuffixTrees.queryLongestSuffix` & `queryLongestSuffix_spec`: computes exact
  `longestSuffixStartingAt P.toList (S ++ T.toList.drop R)` in worst-case `O(log log n + |S|^2)`
  steps (and `O(log log n)` when `S = []`).
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib
open Cslib.Algorithms.Lean.SuffixArray
open Cslib.DataStructure.Dictionary
open scoped ENNReal

attribute [local instance] fintypeSeedGeneral

/-! ## Pattern Suffix & LCP Arrays (`O(m log log m)` General / `O(c * m)` Polynomial) -/

private def shiftPlusOneLoop (xs : Array ℕ) (i : ℕ) (acc : Array ℕ) : CostM (Array ℕ) :=
  if h : i < xs.size then
    (shiftPlusOneLoop xs (i + 1) (acc.push (xs[i]'h + 1))).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by xs.size - i

private theorem shiftPlusOneLoop_spec (xs : Array ℕ) :
    ∀ i acc, i ≤ xs.size →
      let res := shiftPlusOneLoop xs i acc
      res.val.toList = acc.toList ++ (xs.toList.drop i).map (· + 1) ∧
      res.cost ≤ 2 * (xs.size - i) + 1 := by
  intro i
  induction hrem : xs.size - i generalizing i with
  | zero =>
    intro acc hi
    have hieq : i = xs.size := by omega
    subst hieq
    unfold shiftPlusOneLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      List.drop_of_length_le (by simp : xs.toList.length ≤ xs.size), List.map_nil, List.append_nil]
    exact ⟨trivial, by omega⟩
  | succ rem ih =>
    intro acc hi
    have hilt : i < xs.size := by omega
    have hstep : shiftPlusOneLoop xs i acc =
        (shiftPlusOneLoop xs (i + 1) (acc.push (xs[i]'hilt + 1))).bind fun out =>
          CostM.charge 2 out := by
      conv_lhs => unfold shiftPlusOneLoop
      simp only [hilt, ↓reduceDIte]
    obtain ⟨hlist, hcost⟩ := ih (i + 1) (by omega) (acc.push (xs[i]'hilt + 1)) (by omega)
    dsimp only
    rw [hstep]
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    refine ⟨?_, by omega⟩
    rw [hlist, Array.toList_push]
    conv_rhs =>
      rw [List.drop_eq_getElem_cons (by simpa using hilt), Array.getElem_toList, List.map_cons]
    rw [List.append_assoc, List.singleton_append]

private theorem isSuffixArray_of_rankCompress {P ranks ranks1 sa : Array ℕ} {alph : Array ℕ}
    (hsz : ranks.size = P.size)
    (hpw : alph.toList.Pairwise (· < ·))
    (hmap : ∀ i (hi : i < P.size),
      ∃ hr : ranks[i]'(hsz.symm ▸ hi) < alph.size,
        alph[ranks[i]'(hsz.symm ▸ hi)]'hr = P[i]'hi)
    (hr1 : ranks1.toList = ranks.toList.map (· + 1))
    (hsa1 : IsSuffixArray ranks1.toList sa.toList) :
    IsSuffixArray P.toList sa.toList := by
  have hlen : ranks1.toList.length = P.toList.length := by
    rw [hr1, List.length_map, Array.length_toList, Array.length_toList, hsz]
  refine (isSuffixArray_of_order_iso (w := P.toList) (w' := ranks1.toList) hlen ?_).mp hsa1
  intro i j hi hj
  have hiP : i < P.size := by simpa using hi
  have hjP : j < P.size := by simpa using hj
  obtain ⟨hri, heqi⟩ := hmap i hiP
  obtain ⟨hrj, heqj⟩ := hmap j hjP
  have hg1 : ranks1.toList[i]'(by omega) = ranks[i]'(hsz.symm ▸ hiP) + 1 := by
    have := List.getElem_of_eq hr1 (by omega : i < ranks1.toList.length)
    simpa [Array.getElem_toList] using this
  have hg2 : ranks1.toList[j]'(by omega) = ranks[j]'(hsz.symm ▸ hjP) + 1 := by
    have := List.getElem_of_eq hr1 (by omega : j < ranks1.toList.length)
    simpa [Array.getElem_toList] using this
  rw [hg1, hg2, Array.getElem_toList, Array.getElem_toList, ← heqi, ← heqj]
  have halt : ∀ a b (ha : a < alph.size) (hb : b < alph.size),
      alph[a]'ha < alph[b]'hb ↔ a < b := by
    intro a b ha hb
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hba
      · exact lt_irrefl _ hlt
      · have := List.pairwise_iff_getElem.mp hpw b a (by simpa using hb) (by simpa using ha) hba
        simp only [Array.getElem_toList] at this
        exact lt_asymm hlt this
    · intro hab
      have := List.pairwise_iff_getElem.mp hpw a b (by simpa using ha) (by simpa using hb) hab
      simpa [Array.getElem_toList] using this
  have haleq : ∀ a b (ha : a < alph.size) (hb : b < alph.size),
      alph[a]'ha = alph[b]'hb ↔ a = b := by
    intro a b ha hb
    constructor
    · intro heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact lt_irrefl _ (heq ▸ (halt a b ha hb).mpr h1)
      · exact lt_irrefl _ (heq ▸ (halt b a hb ha).mpr h2)
    · rintro rfl; rfl
  rw [halt _ _ hri hrj, haleq _ _ hri hrj]
  exact ⟨by omega, by omega⟩

private def saLcpFromRanks (P ranks : Array ℕ) : CostM (Array ℕ × Array ℕ) :=
  if P.size = 0 then
    CostM.charge 1 (#[], #[])
  else
    (shiftPlusOneLoop ranks 0 #[]).bind fun ranks1 =>
      (dc3SA ranks1 (P.size + 1)).bind fun saP =>
        (buildInverseSA saP).bind fun isaP =>
          (buildKasaiLCP P saP isaP).bind fun lcpP =>
            CostM.charge 2 (saP, lcpP)

private theorem saLcpFromRanks_spec (P ranks alph : Array ℕ)
    (hsz : ranks.size = P.size)
    (halph_le : alph.size ≤ P.size)
    (hpw : alph.toList.Pairwise (· < ·))
    (hmap : ∀ i (hi : i < P.size),
      ∃ hr : ranks[i]'(hsz.symm ▸ hi) < alph.size,
        alph[ranks[i]'(hsz.symm ▸ hi)]'hr = P[i]'hi) :
    let res := saLcpFromRanks P ranks
    IsSuffixArray P.toList res.val.1.toList ∧
    res.val.1.size = P.size ∧
    res.val.2.size = P.size ∧
    res.val.2.toList = lcpArray P.toList res.val.1.toList ∧
    res.cost ≤ 360 * P.size + 10010 := by
  unfold saLcpFromRanks
  by_cases h0 : P.size = 0
  · simp only [h0, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    have hnil : P.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    have hsa : IsSuffixArray P.toList (#[] : Array ℕ).toList := by
      rw [hnil, isSuffixArray_iff]; simp
    refine ⟨hsa, by simp, by simp, ?_, by omega⟩
    rw [hnil]
    exact (List.eq_nil_of_length_eq_zero (by rw [length_lcpArray]; simp)).symm
  · simp only [h0, ↓reduceIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    obtain ⟨hr1_list, hr1_cost⟩ := shiftPlusOneLoop_spec ranks 0 #[] (Nat.zero_le _)
    simp only [List.nil_append, List.drop_zero, Nat.sub_zero] at hr1_list hr1_cost
    set ranks1 := (shiftPlusOneLoop ranks 0 #[]).val
    have hr1_sz : ranks1.size = P.size := by
      rw [← Array.length_toList, hr1_list, List.length_map, Array.length_toList, hsz]
    have hr1_bnd : ∀ t (ht : t < ranks1.size),
        1 ≤ ranks1[t]'ht ∧ ranks1[t]'ht < P.size + 1 := by
      intro t ht
      have htP : t < P.size := by omega
      have hg : ranks1[t]'ht = ranks[t]'(hsz.symm ▸ htP) + 1 := by
        rw [← Array.getElem_toList]
        have := List.getElem_of_eq hr1_list (by simpa using ht : t < ranks1.toList.length)
        simpa [Array.getElem_toList] using this
      obtain ⟨hrt, _⟩ := hmap t htP
      omega
    obtain ⟨hsa1, hsa_cost⟩ :=
      dc3SA_spec ranks1.size ranks1 (P.size + 1) le_rfl hr1_bnd (by omega)
    set saP := (dc3SA ranks1 (P.size + 1)).val
    have hsaP : IsSuffixArray P.toList saP.toList :=
      isSuffixArray_of_rankCompress hsz hpw hmap hr1_list hsa1
    have hsaP_sz : saP.size = P.size := by simpa using hsaP.length_eq
    obtain ⟨hisa_sz, hisa_cost, hisa_sa, hsa_isa⟩ := buildInverseSA_spec hsaP
    obtain ⟨hlcp_sz, hlcp_list, hlcp_cost⟩ :=
      buildKasaiLCP_spec P saP (buildInverseSA saP).val hsaP (hisa_sz.trans hsaP_sz)
        (fun r hr => hisa_sa r (by omega))
        (fun i hi => by obtain ⟨h1, h2⟩ := hsa_isa i (by omega); exact ⟨by omega, h2⟩)
    refine ⟨hsaP, hsaP_sz, hlcp_sz, hlcp_list, ?_⟩
    rw [hr1_sz] at hsa_cost
    omega

/-- Compute `(SA(P), LCP(P))` in `O(m log log m)` expected steps for general `b`-bit integer
alphabets using `rankCompressGeneral`, `dc3SA`, and `buildKasaiLCP`. -/
def buildPatternSALCPGeneral (b : ℕ) (P : Array ℕ) (seed : SeedGeneral P.size b) :
    CostM (Array ℕ × Array ℕ) :=
  (rankCompressGeneral b P seed).bind fun rc => saLcpFromRanks P rc.1

/-- Deterministic correctness of `buildPatternSALCPGeneral` for every seed. -/
theorem buildPatternSALCPGeneral_correct (b : ℕ) (P : Array ℕ) (seed : SeedGeneral P.size b)
    (hlt : ∀ i (hi : i < P.size), P[i]'hi < 2 ^ b) :
    let res := buildPatternSALCPGeneral b P seed
    IsSuffixArray P.toList res.val.1.toList ∧
    res.val.1.size = P.size ∧
    res.val.2.size = P.size ∧
    res.val.2.toList = lcpArray P.toList res.val.1.toList := by
  unfold buildPatternSALCPGeneral
  simp only [CostM.val_bind]
  obtain ⟨hsz, halph, hpw, hmap⟩ := rankCompressGeneral_correct b P seed hlt
  obtain ⟨h1, h2, h3, h4, _⟩ := saLcpFromRanks_spec P _ _ hsz halph hpw hmap
  exact ⟨h1, h2, h3, h4⟩

/-- Expected-time `O(m log log m)` bound of `buildPatternSALCPGeneral` over uniform `seed`. -/
theorem buildPatternSALCPGeneral_expected_cost (b : ℕ) (P : Array ℕ)
    (hlt : ∀ i (hi : i < P.size), P[i]'hi < 2 ^ b) :
    (∑ seed : SeedGeneral P.size b, (buildPatternSALCPGeneral b P seed).cost) ≤
      (815 * P.size * sortLogLog P.size + 10246) * Fintype.card (SeedGeneral P.size b) := by
  have hrc_exp := rankCompressGeneral_expected_cost b P hlt
  have hper : ∀ seed : SeedGeneral P.size b,
      (buildPatternSALCPGeneral b P seed).cost ≤
        (rankCompressGeneral b P seed).cost + (360 * P.size + 10010) := by
    intro seed
    unfold buildPatternSALCPGeneral
    simp only [CostM.cost_bind]
    obtain ⟨hsz, halph, hpw, hmap⟩ := rankCompressGeneral_correct b P seed hlt
    have hsal := (saLcpFromRanks_spec P _ _ hsz halph hpw hmap).2.2.2.2
    omega
  have hll : 1 ≤ sortLogLog P.size := by have := one_le_sortLogLog P.size; omega
  calc (∑ seed : SeedGeneral P.size b, (buildPatternSALCPGeneral b P seed).cost)
      ≤ ∑ seed : SeedGeneral P.size b,
          ((rankCompressGeneral b P seed).cost + (360 * P.size + 10010)) :=
        Finset.sum_le_sum fun s _ => hper s
    _ = (∑ seed : SeedGeneral P.size b, (rankCompressGeneral b P seed).cost) +
          (360 * P.size + 10010) * Fintype.card (SeedGeneral P.size b) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    _ ≤ (455 * P.size * sortLogLog P.size + 236) * Fintype.card (SeedGeneral P.size b) +
          (360 * P.size + 10010) * Fintype.card (SeedGeneral P.size b) :=
        Nat.add_le_add_right hrc_exp _
    _ = (455 * P.size * sortLogLog P.size + 360 * P.size + 10246) *
          Fintype.card (SeedGeneral P.size b) := by ring
    _ ≤ (815 * P.size * sortLogLog P.size + 10246) * Fintype.card (SeedGeneral P.size b) :=
        Nat.mul_le_mul_right _ (by nlinarith)

/-- Compute `(SA(P), LCP(P))` in deterministic `O(c * m)` steps when `σ ≤ (max m 2)^c`. -/
def buildPatternSALCPPoly (c : ℕ) (P : Array ℕ) : CostM (Array ℕ × Array ℕ) :=
  (rankCompressPolyAlph c P).bind fun rc => saLcpFromRanks P rc.1

/-- Deterministic specification of `buildPatternSALCPPoly`. -/
theorem buildPatternSALCPPoly_spec (c : ℕ) (P : Array ℕ)
    (hlt : ∀ i (hi : i < P.size), P[i]'hi < (max P.size 2) ^ c) :
    let res := buildPatternSALCPPoly c P
    IsSuffixArray P.toList res.val.1.toList ∧
    res.val.1.size = P.size ∧
    res.val.2.size = P.size ∧
    res.val.2.toList = lcpArray P.toList res.val.1.toList ∧
    res.cost ≤ (14 * c + 368) * P.size + 16 * c + 10019 := by
  unfold buildPatternSALCPPoly
  simp only [CostM.val_bind, CostM.cost_bind]
  obtain ⟨hsz, halph, hpw, hmap, hrc_cost⟩ := rankCompressPolyAlph_spec c P hlt
  obtain ⟨h1, h2, h3, h4, h5⟩ := saLcpFromRanks_spec P _ _ hsz halph hpw hmap
  refine ⟨h1, h2, h3, h4, ?_⟩
  have hmul : (14 * c + 368) * P.size = (14 * c + 8) * P.size + 360 * P.size := by ring
  omega


/-! ## Root Group (`TREE(P)`) & Multi-Level Loop (`d = 1 .. min ε m`) -/

private def buildRootIvsLoop (m : ℕ) (saP : Array ℕ) (ms : Array (Option (ℕ × ℕ)))
    (k : ℕ) (acc : Array (ℕ × ℕ × ℕ)) : CostM (Array (ℕ × ℕ × ℕ)) :=
  if h : k < m then
    let j := saP.getD k 0
    let acc' := match ms.getD j none with
      | some (lo, hi) => acc.push (lo, hi, m - j)
      | none => acc
    (buildRootIvsLoop m saP ms (k + 1) acc').bind fun out => CostM.charge 4 out
  else
    CostM.charge 1 acc
termination_by m - k

private theorem buildRootIvsLoop_spec (P saP : Array ℕ) (ms : Array (Option (ℕ × ℕ)))
    (hsaP : IsSuffixArray P.toList saP.toList) :
    ∀ k acc, k ≤ P.size →
      let res := buildRootIvsLoop P.size saP ms k acc
      res.val.toList = acc.toList ++
        (saP.toList.drop k).filterMap (fun j =>
          (ms.getD j none).map fun p => (p.1, p.2, P.size - j)) ∧
      res.val.size ≤ acc.size + (P.size - k) ∧
      res.cost ≤ 4 * (P.size - k) + 1 := by
  have hsa_sz : saP.size = P.size := by simpa using hsaP.length_eq
  intro k
  induction hrem : P.size - k generalizing k with
  | zero =>
    intro acc hk
    have hkeq : k = P.size := by omega
    subst hkeq
    unfold buildRootIvsLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      List.drop_of_length_le (by simp [hsa_sz] : saP.toList.length ≤ P.size),
      List.filterMap_nil, List.append_nil]
    exact ⟨trivial, by omega, by omega⟩
  | succ rem ih =>
    intro acc hk
    have hklt : k < P.size := by omega
    set j := saP.getD k 0
    set acc' := match ms.getD j none with
      | some (lo, hi) => acc.push (lo, hi, P.size - j)
      | none => acc
    have hstep : buildRootIvsLoop P.size saP ms k acc =
        (buildRootIvsLoop P.size saP ms (k + 1) acc').bind fun out => CostM.charge 4 out := by
      conv_lhs => unfold buildRootIvsLoop
      simp only [hklt, ↓reduceDIte, j, acc']
    obtain ⟨hlist, hsz, hcost⟩ := ih (k + 1) (by omega) acc' (by omega)
    have hj_eq : j = saP.toList[k]'(by simpa [hsa_sz] using hklt) := by
      dsimp only [j]
      rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega), Option.getD_some]
    have hdrop : saP.toList.drop k = j :: saP.toList.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa [hsa_sz] using hklt), hj_eq]
    have hacc'_list : acc'.toList = acc.toList ++
        ((ms.getD j none).map fun p => (p.1, p.2, P.size - j)).toList := by
      dsimp only [acc']; cases ms.getD j none <;> simp
    have hacc'_sz : acc'.size ≤ acc.size + 1 := by
      dsimp only [acc']; cases ms.getD j none <;> simp
    dsimp only; rw [hstep]
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    refine ⟨?_, by omega, by omega⟩
    rw [hlist, hacc'_list, hdrop, List.filterMap_cons, List.append_assoc]
    cases ms.getD j none <;> simp

private def buildLevelsLoop (n σ nodeCap : ℕ) (P saP lcpP : Array ℕ)
    (ms : Array (Option (ℕ × ℕ))) (maxD d : ℕ)
    (edges : List (Fin ((nodeCap + 1) * (σ + 1)) × ℕ))
    (groupItems : Array (Array (Fin n × (ℕ × ℕ)))) (parNode : Array ℕ) :
    CostM (LevelState n σ nodeCap) :=
  if h : d ≤ maxD then
    (collectLevelGroups P.size d saP lcpP).bind fun groups =>
      (CostM.replicate P.size 0).bind fun initPar =>
        (processLevelGroups n σ nodeCap P saP ms d groups parNode 0
          edges groupItems initPar).bind fun st =>
          (buildLevelsLoop n σ nodeCap P saP lcpP ms maxD (d + 1) st.1 st.2.1 st.2.2).bind
            fun out => CostM.charge 3 out
  else
    CostM.charge 1 (edges, groupItems, parNode)
termination_by maxD + 1 - d

private theorem buildLevelsLoop_spec {n σ nodeCap : ℕ}
    {T : Array ℕ} {stT : SuffixTree} {P saP lcpP : Array ℕ}
    (hTn : T.size = n) (hvalT : stT.Valid T σ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ)
    (hsaP : IsSuffixArray P.toList saP.toList)
    (hlcp_list : lcpP.toList = lcpArray P.toList saP.toList)
    (maxD : ℕ) (hcap : maxD * P.size + 1 ≤ nodeCap + 1) :
    ∀ d edges groupItems parNode, 1 ≤ d → d ≤ maxD + 1 →
      LevelInv n σ nodeCap P saP (matchingStats stT P).val (d - 1)
        edges groupItems parNode →
      let res := buildLevelsLoop n σ nodeCap P saP lcpP (matchingStats stT P).val maxD d
        edges groupItems parNode
      LevelInv n σ nodeCap P saP (matchingStats stT P).val maxD
        res.val.1 res.val.2.1 res.val.2.2 ∧
      res.cost ≤ (37 * P.size + 8) * (maxD + 1 - d) + 1 := by
  intro d
  induction hrem : maxD + 1 - d generalizing d with
  | zero =>
    intro edges groupItems parNode hd1 hdle hinv
    have hdeq : d = maxD + 1 := by omega
    subst hdeq
    unfold buildLevelsLoop
    simp only [show ¬(maxD + 1 ≤ maxD) by omega, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      Nat.add_sub_cancel_right] at hinv ⊢
    exact ⟨hinv, by omega⟩
  | succ rem ih =>
    intro edges groupItems parNode hd1 hdle hinv
    have hd_le : d ≤ maxD := by omega
    have hstep : buildLevelsLoop n σ nodeCap P saP lcpP (matchingStats stT P).val maxD d
          edges groupItems parNode =
        (collectLevelGroups P.size d saP lcpP).bind fun groups =>
          (CostM.replicate P.size 0).bind fun initPar =>
            (processLevelGroups n σ nodeCap P saP (matchingStats stT P).val d groups parNode 0
              edges groupItems initPar).bind fun st =>
              (buildLevelsLoop n σ nodeCap P saP lcpP (matchingStats stT P).val maxD (d + 1)
                st.1 st.2.1 st.2.2).bind fun out => CostM.charge 3 out := by
      conv_lhs => unfold buildLevelsLoop
      simp only [hd_le, ↓reduceDIte]
    have hcap_d : d * P.size + 1 ≤ nodeCap + 1 := by
      have := Nat.mul_le_mul_right P.size hd_le; omega
    obtain ⟨_, _, _, _, _, hcg_cost⟩ := collectLevelGroups_spec P saP lcpP d hsaP hlcp_list
    obtain ⟨hinv1, hpg_cost⟩ :=
      processLevelGroups_spec hTn hvalT hPσ hsaP hlcp_list d hd1 hcap_d hinv
    set st := (processLevelGroups n σ nodeCap P saP (matchingStats stT P).val d
      (collectLevelGroups P.size d saP lcpP).val parNode 0 edges groupItems
      (Array.replicate P.size 0)).val
    obtain ⟨hinvF, hrec_cost⟩ := ih (d + 1) (by omega) st.1 st.2.1 st.2.2 (by omega) (by omega)
      (by simpa [Nat.add_sub_cancel] using hinv1)
    dsimp only; rw [hstep]
    simp only [CostM.val_replicate, CostM.cost_replicate, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    refine ⟨hinvF, ?_⟩
    have hmul : (37 * P.size + 8) * (rem + 1) = (37 * P.size + 8) * rem + (37 * P.size + 8) := by
      ring
    dsimp only [st] at hpg_cost hrec_cost ⊢
    omega

/-- Deterministic phase building the prefix-trie edge list and all laminar-decomposed interval
arrays (`TREE(P)` at index `0` and all nonempty `TREE_S(P)` for `1 ≤ |S| ≤ min ε m`) from
precomputed `(SA(P), LCP(P))` in `O((ε + 1) * m)` steps. -/
def buildPatternTreesFromSALCP (n σ ε : ℕ) (stT : SuffixTree) (P saP lcpP : Array ℕ) :
    CostM (LevelState n σ (ε * P.size + 1)) :=
  (matchingStats stT P).bind fun ms =>
    (buildRootIvsLoop P.size saP ms 0 #[]).bind fun rootIvs =>
      (disjointDecompose n rootIvs).bind fun tree0 =>
        (CostM.replicate P.size 0).bind fun par0 =>
          (buildLevelsLoop n σ (ε * P.size + 1) P saP lcpP ms (min ε P.size) 1
            [] #[tree0] par0).bind fun out => CostM.charge 3 out

/-- Exact deterministic specification of `buildPatternTreesFromSALCP`. -/
theorem buildPatternTreesFromSALCP_spec {n σ ε : ℕ}
    {T : Array ℕ} {stT : SuffixTree} {P saP lcpP : Array ℕ}
    (hTn : T.size = n) (hvalT : stT.Valid T σ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ)
    (hsaP : IsSuffixArray P.toList saP.toList)
    (hlcp_list : lcpP.toList = lcpArray P.toList saP.toList) :
    let res := buildPatternTreesFromSALCP n σ ε stT P saP lcpP
    LevelInv n σ (ε * P.size + 1) P saP (matchingStats stT P).val (min ε P.size)
      res.val.1 res.val.2.1 res.val.2.2 ∧
    res.cost ≤ 37 * ε * P.size + 93 * P.size + 15 := by
  unfold buildPatternTreesFromSALCP
  simp only [CostM.val_replicate, CostM.cost_replicate, CostM.val_bind, CostM.val_charge,
    CostM.cost_bind, CostM.cost_charge]
  obtain ⟨_, hms_cost, _⟩ := matchingStats_spec hvalT P
  set ms := (matchingStats stT P).val
  obtain ⟨hroot_list, hroot_sz, hroot_cost⟩ := buildRootIvsLoop_spec P saP ms hsaP 0 #[]
    (Nat.zero_le _)
  simp only [List.nil_append, List.drop_zero, Array.size_empty,
    Nat.zero_add, Nat.sub_zero] at hroot_list hroot_sz hroot_cost
  set rootIvs := (buildRootIvsLoop P.size saP ms 0 #[]).val
  have hgt_nil : groupTargets P saP [] = saP.toList := by
    rw [groupTargets_eq_map_filter]
    simp only [List.length_nil, Nat.add_zero, List.nil_prefix, and_true]
    have hfilt : saP.toList.filter (fun j => decide (j < P.size)) = saP.toList := by
      rw [List.filter_eq_self]
      intro j hj
      have := hsaP.perm.mem_iff.mp hj
      simp only [decide_eq_true_eq, List.mem_range, Array.length_toList] at this ⊢
      exact this
    rw [hfilt, List.map_id']
  have hroot_ivs_eq : rootIvs.toList = groupIvs ms P saP [] := by
    rw [groupIvs_eq_filterMap, hgt_nil, hroot_list]
  have hlam0 : LaminarSorted n rootIvs.toList := by
    rw [hroot_ivs_eq, ← hTn]
    exact (matchingStats_subseq_laminar hvalT (groupTargets_lt [])
      (groupTargets_pairwise hsaP [])).1
  obtain ⟨ht0_sz, ht0_cost, ht0_disj, ht0_sort, ht0_cov⟩ := disjointDecompose_spec hlam0
  set tree0 := (disjointDecompose n rootIvs).val
  have hinv0 : LevelInv n σ (ε * P.size + 1) P saP ms 0
      [] #[tree0] (Array.replicate P.size 0) := by
    refine ⟨by simp, by simp, rfl, List.nodup_nil, fun _ h => (by cases h),
      Array.size_replicate, by simp; omega, fun _ => [], rfl,
      fun u hu => ⟨by simp, Or.inl rfl⟩,
      fun u₁ u₂ hu₁ hu₂ _ => by simp at hu₁ hu₂; omega,
      fun S hSlen _ => ⟨0, by simp, (List.eq_nil_of_length_eq_zero (by omega)).symm⟩,
      fun u hu c hc _ => by simp,
      fun k hkP _ => ⟨by simp [Array.getD_eq_getD_getElem?, hkP], rfl⟩,
      fun u hu => ?_⟩
    have hueq : u = 0 := by simp at hu; omega
    subst hueq
    refine ⟨ht0_disj, ht0_sort, fun r => ?_⟩
    change firstCovering (outToIvs tree0) r = lastCovering (groupIvs ms P saP []) r
    rw [ht0_cov r, hroot_ivs_eq]
  have hcap : min ε P.size * P.size + 1 ≤ ε * P.size + 1 + 1 := by
    have := Nat.mul_le_mul_right P.size (Nat.min_le_left ε P.size); omega
  obtain ⟨hinvF, hloop_cost⟩ :=
    buildLevelsLoop_spec hTn hvalT hPσ hsaP hlcp_list (min ε P.size) hcap 1
      [] #[tree0] (Array.replicate P.size 0) le_rfl (by omega) hinv0
  refine ⟨hinvF, ?_⟩
  have hmin1 : min ε P.size ≤ ε := Nat.min_le_left ε P.size
  have hmin2 : min ε P.size ≤ P.size := Nat.min_le_right ε P.size
  have hmul1 : 37 * P.size * min ε P.size ≤ 37 * ε * P.size := by
    have e1 : 37 * P.size * min ε P.size = 37 * (min ε P.size * P.size) := by ring
    have e2 : 37 * ε * P.size = 37 * (ε * P.size) := by ring
    rw [e1, e2]
    exact Nat.mul_le_mul_left 37 (Nat.mul_le_mul_right P.size hmin1)
  have hmul2 : (37 * P.size + 8) * (min ε P.size + 1 - 1) =
      37 * P.size * min ε P.size + 8 * min ε P.size := by
    rw [Nat.add_sub_cancel]; ring
  rw [hmul2] at hloop_cost
  dsimp only [ms, rootIvs, tree0] at hroot_sz hroot_cost ht0_cost hloop_cost ⊢
  omega

/-! ## `PatternSuffixTrees` Data Structure, Validity, Las Vegas Construction & Existence -/

/-- Section 3 pattern suffix-interval tree family `TREE(P)` + `{TREE_S(P) : 1 ≤ |S| ≤ ε}`:
one FKS prefix trie (`FKSDict`) indexing all allocated factors `S` and an array of static
`YFastTrie` predecessor structures (`subTrees[0] = TREE(P)`). -/
structure PatternSuffixTrees (n σ : ℕ) where
  /-- Pattern array `P`. -/
  pat : Array ℕ
  /-- Maximum edit length `ε` supported by `TREE_S(P)`. -/
  maxEdit : ℕ
  /-- Upper bound `nodeCap = ε * P.size + 1` on prefix-trie node IDs. -/
  nodeCap : ℕ
  /-- Single FKS perfect hash dictionary mapping `(u, c)` to child node `v`. -/
  prefixTrie : FKSDict ((nodeCap + 1) * (σ + 1)) ℕ
  /-- Per-node static `y`-fast tries (`subTrees[0]` is `TREE(P)`). -/
  subTrees : Array (YFastTrie n (ℕ × ℕ))

/-- Word space of `PatternSuffixTrees` (`O((ε + 1) * m)` words). -/
@[expose] def PatternSuffixTrees.wordSpace {n σ : ℕ} (pt : PatternSuffixTrees n σ) : ℕ :=
  pt.pat.size + pt.prefixTrie.wordSpace +
    (pt.subTrees.toList.map YFastTrie.wordSpace).sum + pt.subTrees.size + 6

/-- Semantic validity invariant of `PatternSuffixTrees` for text `(T, stT)`, pattern `P`, and
edit bound `ε`. -/
@[expose] def PatternSuffixTrees.Valid {n σ : ℕ} (pt : PatternSuffixTrees n σ)
    (T : Array ℕ) (stT : SuffixTree) (P : Array ℕ) (ε : ℕ) : Prop :=
  T.size = n ∧
  stT.Valid T σ ∧
  (∀ i (hi : i < P.size), P[i]'hi < σ) ∧
  pt.pat = P ∧
  pt.maxEdit = ε ∧
  pt.nodeCap = ε * P.size + 1 ∧
  0 < pt.subTrees.size ∧
  pt.subTrees.size ≤ pt.nodeCap + 1 ∧
  pt.wordSpace ≤ 106 * ε * P.size + 82 * P.size + 29 ∧
  ∃ nodeWord : ℕ → List ℕ,
    nodeWord 0 = [] ∧
    (∀ u < pt.subTrees.size, (nodeWord u).length ≤ min ε P.size ∧
      (nodeWord u = [] ∨ ∃ j, j + (nodeWord u).length < P.size ∧
        nodeWord u <+: P.toList.drop j)) ∧
    (∀ u₁ u₂, u₁ < pt.subTrees.size → u₂ < pt.subTrees.size →
      nodeWord u₁ = nodeWord u₂ → u₁ = u₂) ∧
    (∀ S : List ℕ, S.length ≤ min ε P.size →
      (S = [] ∨ ∃ j, j + S.length < P.size ∧ S <+: P.toList.drop j) →
      ∃ u < pt.subTrees.size, nodeWord u = S) ∧
    (∀ u < pt.subTrees.size, ∀ (hu_cap : u ≤ pt.nodeCap) (c : ℕ) (hc : c < σ + 1),
      match (pt.prefixTrie.lookup (ptEdgeKey pt.nodeCap σ u c hu_cap hc)).val with
      | some v => v < pt.subTrees.size ∧ nodeWord v = nodeWord u ++ [c]
      | none => ∀ v < pt.subTrees.size, nodeWord v ≠ nodeWord u ++ [c]) ∧
    (∀ u (hu : u < pt.subTrees.size),
      ∃ items : Array (Fin n × (ℕ × ℕ)),
        (pt.subTrees[u]'hu).Valid items ∧
        DisjointSorted n (outToIvs items) ∧
        ∀ r, r < n →
          (∀ t, firstCovering (outToIvs items) r = some t ↔
            ∃ j, j + (nodeWord u).length < P.size ∧ nodeWord u <+: P.toList.drop j ∧
              P.size - (j + (nodeWord u).length) = t ∧
              P.toList.drop (j + (nodeWord u).length) <+: T.toList.drop (stT.sa.getD r 0) ∧
              ∀ j', j' + (nodeWord u).length < P.size → nodeWord u <+: P.toList.drop j' →
                P.toList.drop (j' + (nodeWord u).length) <+: T.toList.drop (stT.sa.getD r 0) →
                P.size - (j' + (nodeWord u).length) ≤ t) ∧
          (firstCovering (outToIvs items) r = none ↔
            ∀ j, j + (nodeWord u).length < P.size → nodeWord u <+: P.toList.drop j →
              ¬(P.toList.drop (j + (nodeWord u).length) <+: T.toList.drop (stT.sa.getD r 0))))

private theorem groupTargets_mem_iff {P saP : Array ℕ}
    (hsaP : IsSuffixArray P.toList saP.toList) (S : List ℕ) (i : ℕ) :
    i ∈ groupTargets P saP S ↔
      ∃ j, j + S.length = i ∧ j + S.length < P.size ∧ S <+: P.toList.drop j := by
  simp only [groupTargets_eq_map_filter, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨j, ⟨_, hlt, hp⟩, rfl⟩; exact ⟨j, rfl, hlt, hp⟩
  · rintro ⟨j, rfl, hlt, hp⟩
    refine ⟨j, ⟨hsaP.perm.mem_iff.mpr (List.mem_range.mpr (by simp; omega)), hlt, hp⟩, rfl⟩

private theorem find?_map_snd_eq_lookup {α β : Type*} [DecidableEq α] (k : α) :
    ∀ l : List (α × β),
      Option.map Prod.snd (l.find? fun kv => decide (kv.1 = k)) = l.lookup k
  | [] => rfl
  | (a, b) :: rest => by
    by_cases h : a = k
    · subst h; simp
    · have hne : (k == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp [List.find?, List.lookup, h, hne, find?_map_snd_eq_lookup k rest]

private theorem valid_of_levelInv {n σ ε : ℕ}
    {T : Array ℕ} {stT : SuffixTree} {P saP : Array ℕ}
    (hTn : T.size = n) (hvalT : stT.Valid T σ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ)
    (hsaP : IsSuffixArray P.toList saP.toList)
    {edges : List (Fin ((ε * P.size + 1 + 1) * (σ + 1)) × ℕ)}
    {groupItems : Array (Array (Fin n × (ℕ × ℕ)))} {parNode : Array ℕ}
    (hinv : LevelInv n σ (ε * P.size + 1) P saP (matchingStats stT P).val (min ε P.size)
      edges groupItems parNode)
    {prefixTrie : FKSDict ((ε * P.size + 1 + 1) * (σ + 1)) ℕ}
    (hpt_val : prefixTrie.Valid edges)
    {subTrees : Array (YFastTrie n (ℕ × ℕ))}
    (hst_sz : subTrees.size = groupItems.size)
    (hst_val : ∀ u (hu : u < groupItems.size),
      (subTrees[u]'(hst_sz.symm ▸ hu)).Valid (groupItems[u]'hu)) :
    (⟨P, ε, ε * P.size + 1, prefixTrie, subTrees⟩ : PatternSuffixTrees n σ).Valid T stT P ε := by
  obtain ⟨hpos, hsz, hed_len, _, _, _, hsum, nodeWord, hnw_nil, hnw_bnd, hnw_inj, hnw_cov,
    hnw_ed, _, hitems⟩ := hinv
  have hmin_le : min ε P.size ≤ ε := Nat.min_le_left ε P.size
  have hsz_cap : groupItems.size ≤ ε * P.size + 1 := by
    have := Nat.mul_le_mul_right P.size hmin_le; omega
  have hws_sub : (subTrees.toList.map YFastTrie.wordSpace).sum ≤
      40 * (groupItems.toList.map Array.size).sum + 12 * groupItems.size := by
    have hgo : ∀ k, k ≤ groupItems.size →
        ((subTrees.toList.take k).map YFastTrie.wordSpace).sum ≤
          40 * ((groupItems.toList.take k).map Array.size).sum + 12 * k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.take_succ_eq_append_getElem (by simpa [hst_sz] using hk),
          List.take_succ_eq_append_getElem (by simpa using hk),
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          Array.getElem_toList, Array.getElem_toList]
        have hv := (hst_val k hk).2.2.2
        have hih := ih (by omega)
        omega
    have hfin := hgo groupItems.size le_rfl
    rw [List.take_of_length_le (by simp [hst_sz]), List.take_of_length_le (by simp)] at hfin
    exact hfin
  have hws : (⟨P, ε, ε * P.size + 1, prefixTrie, subTrees⟩ : PatternSuffixTrees n σ).wordSpace ≤
      106 * ε * P.size + 82 * P.size + 29 := by
    unfold PatternSuffixTrees.wordSpace
    dsimp only
    have hpt_ws := hpt_val.2.2
    have hmul : 2 * (min ε P.size + 1) * P.size ≤ 2 * ε * P.size + 2 * P.size := by
      have h1 := Nat.mul_le_mul_right P.size hmin_le
      have e1 : 2 * (min ε P.size + 1) * P.size = 2 * (min ε P.size * P.size) + 2 * P.size := by
        ring
      have e2 : 2 * ε * P.size = 2 * (ε * P.size) := by ring
      omega
    have e106 : 106 * ε * P.size = 106 * (ε * P.size) := by ring
    have e2 : 2 * ε * P.size = 2 * (ε * P.size) := by ring
    rw [hst_sz]
    omega
  dsimp only [PatternSuffixTrees.Valid]
  refine ⟨hTn, hvalT, hPσ, rfl, rfl, rfl, by omega, by omega, hws, nodeWord, hnw_nil,
    fun u hu => hnw_bnd u (by omega), fun u₁ u₂ h1 h2 => hnw_inj u₁ u₂ (by omega) (by omega),
    fun S hS1 hS2 => by obtain ⟨u, hu, he⟩ := hnw_cov S hS1 hS2; exact ⟨u, by omega, he⟩,
    fun u hu hu_cap c hc => ?_, fun u hu => ?_⟩
  · have hu' : u < groupItems.size := by omega
    have hlk := hpt_val.2.1 (ptEdgeKey (ε * P.size + 1) σ u c hu_cap hc)
    rw [hlk, find?_map_snd_eq_lookup]
    have hspec := hnw_ed u hu' c hc hu_cap
    cases hres : edges.lookup (ptEdgeKey (ε * P.size + 1) σ u c hu_cap hc) with
    | some v =>
      rw [hres] at hspec; obtain ⟨hv, hveq⟩ := hspec; exact ⟨by omega, hveq⟩
    | none =>
      rw [hres] at hspec; intro v hv; exact hspec v (by omega)
  · have hu' : u < groupItems.size := by omega
    obtain ⟨hdisj, _, hcov⟩ := hitems u hu'
    refine ⟨groupItems[u]'hu', hst_val u hu', hdisj, fun r hr => ?_⟩
    have hlam := (matchingStats_subseq_laminar hvalT (groupTargets_lt (nodeWord u))
      (groupTargets_pairwise hsaP (nodeWord u))).2 r (by omega)
    obtain ⟨hsome, hnone⟩ := hlam
    refine ⟨fun t => ?_, ?_⟩
    · rw [hcov r, groupIvs_eq_filterMap, hsome t]
      constructor
      · rintro ⟨i, hi, rfl, hpi, hmax⟩
        obtain ⟨j, rfl, hlt, hpj⟩ := (groupTargets_mem_iff hsaP (nodeWord u) i).mp hi
        exact ⟨j, hlt, hpj, rfl, hpi, fun j' hj' hpj' hpt' =>
          hmax (j' + (nodeWord u).length)
            ((groupTargets_mem_iff hsaP (nodeWord u) _).mpr ⟨j', rfl, hj', hpj'⟩) hpt'⟩
      · rintro ⟨j, hlt, hpj, rfl, hpi, hmax⟩
        refine ⟨j + (nodeWord u).length,
          (groupTargets_mem_iff hsaP (nodeWord u) _).mpr ⟨j, rfl, hlt, hpj⟩, rfl, hpi,
          fun i' hi' hpi' => ?_⟩
        obtain ⟨j', rfl, hj', hpj'⟩ := (groupTargets_mem_iff hsaP (nodeWord u) i').mp hi'
        exact hmax j' hj' hpj' hpi'
    · rw [hcov r, groupIvs_eq_filterMap, hnone]
      constructor
      · intro hall j hlt hpj
        exact hall (j + (nodeWord u).length)
          ((groupTargets_mem_iff hsaP (nodeWord u) _).mpr ⟨j, rfl, hlt, hpj⟩)
      · intro hall i hi
        obtain ⟨j, rfl, hlt, hpj⟩ := (groupTargets_mem_iff hsaP (nodeWord u) i).mp hi
        exact hall j hlt hpj

private theorem sum_yFastTrie_lasVegas {n : ℕ}
    (groupItems : Array (Array (Fin n × (ℕ × ℕ)))) (fuel : ℕ)
    (hsort : ∀ u (hu : u < groupItems.size),
      ∀ i j (hi : i < (groupItems[u]'hu).size) (hj : j < (groupItems[u]'hu).size),
        i < j → ((groupItems[u]'hu)[i]'hi).1 < ((groupItems[u]'hu)[j]'hj).1) :
    let F := carterWegmanFamily ((yFastBits n + 1) * (n + 1))
    let totalItems := (groupItems.toList.map Array.size).sum
    (∑ u : Fin groupItems.size, (collectXFastEntries (groupItems[u.val]'u.isLt)).cost) ≤
      27 * totalItems + 4 * groupItems.size ∧
    (∑ u : Fin groupItems.size,
      OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.drawCost
        (PerfectHashing.build F fuel
          ((collectXFastEntries (groupItems[u.val]'u.isLt)).val.map Prod.fst))) ≤
      ((6 * totalItems + 4 * groupItems.size : ℕ) : ℝ≥0∞) ∧
    (∑ u : Fin groupItems.size,
      OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.evalCost
        (PerfectHashing.build F fuel
          ((collectXFastEntries (groupItems[u.val]'u.isLt)).val.map Prod.fst))) ≤
      ((12 * totalItems : ℕ) : ℝ≥0∞) := by
  have hsum_fin : (∑ u : Fin groupItems.size, (groupItems[u.val]'u.isLt).size) =
      (groupItems.toList.map Array.size).sum := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [Array.getElem_toList]
  refine ⟨?_, ?_, ?_⟩
  · calc (∑ u : Fin groupItems.size, (collectXFastEntries (groupItems[u.val]'u.isLt)).cost)
        ≤ ∑ u : Fin groupItems.size, (27 * (groupItems[u.val]'u.isLt).size + 4) :=
          Finset.sum_le_sum fun u _ => (buildYFastTrie_lasVegas_spec fuel _ (hsort u.val u.isLt)).1
      _ = 27 * (∑ u : Fin groupItems.size, (groupItems[u.val]'u.isLt).size) +
            4 * groupItems.size := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, Nat.mul_comm groupItems.size 4]
      _ = 27 * (groupItems.toList.map Array.size).sum + 4 * groupItems.size := by rw [hsum_fin]
  · calc (∑ u : Fin groupItems.size,
          OracleComp.expectedCost (PerfectHashing.answer _) PerfectHashing.drawCost
            (PerfectHashing.build _ fuel
              ((collectXFastEntries (groupItems[u.val]'u.isLt)).val.map Prod.fst)))
        ≤ ∑ u : Fin groupItems.size,
            (2 * ((3 * (groupItems[u.val]'u.isLt).size + 2 : ℕ) : ℝ≥0∞)) :=
          Finset.sum_le_sum fun u _ =>
            (buildYFastTrie_lasVegas_spec fuel _ (hsort u.val u.isLt)).2.1
      _ = ∑ u : Fin groupItems.size,
            (((6 * (groupItems[u.val]'u.isLt).size + 4 : ℕ) : ℝ≥0∞)) := by
          refine Finset.sum_congr rfl fun u _ => ?_; push_cast; ring
      _ = ((∑ u : Fin groupItems.size, (6 * (groupItems[u.val]'u.isLt).size + 4) : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_sum]
      _ = ((6 * (groupItems.toList.map Array.size).sum + 4 * groupItems.size : ℕ) : ℝ≥0∞) := by
          congr 1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, Nat.mul_comm groupItems.size 4, hsum_fin]
  · calc (∑ u : Fin groupItems.size,
          OracleComp.expectedCost (PerfectHashing.answer _) PerfectHashing.evalCost
            (PerfectHashing.build _ fuel
              ((collectXFastEntries (groupItems[u.val]'u.isLt)).val.map Prod.fst)))
        ≤ ∑ u : Fin groupItems.size, (12 * ((groupItems[u.val]'u.isLt).size : ℝ≥0∞)) :=
          Finset.sum_le_sum fun u _ =>
            (buildYFastTrie_lasVegas_spec fuel _ (hsort u.val u.isLt)).2.2.1
      _ = ((∑ u : Fin groupItems.size, 12 * (groupItems[u.val]'u.isLt).size : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun u _ => by push_cast; ring
      _ = ((12 * (groupItems.toList.map Array.size).sum : ℕ) : ℝ≥0∞) := by
          congr 1; rw [← Finset.mul_sum, hsum_fin]

/-- **Las Vegas General-Alphabet `PatternSuffixTrees` Construction** (`O(m log log m + ε * m)`
expected time, `O((ε + 1) * m)` space): for any `b`-bit integer alphabet (`σ ≤ 2^b`), builds
`(SA(P), LCP(P))` in `O(m log log m)` expected steps, constructs `TREE(P)` and all nonempty
`TREE_S(P)` (`1 ≤ |S| ≤ ε`) in `O((ε + 1) * m)` deterministic steps, and builds the prefix-trie
`FKSDict` plus all per-node `YFastTrie`s in `O((ε + 1) * m)` total expected draws and hash
evaluations. -/
theorem buildPatternTreesGeneral_lasVegas_spec {n σ ε b : ℕ}
    {T : Array ℕ} {stT : SuffixTree} (P : Array ℕ) (fuel : ℕ)
    (hTn : T.size = n) (hvalT : stT.Valid T σ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ)
    (hPb : ∀ i (hi : i < P.size), P[i]'hi < 2 ^ b) :
    (∑ seed : SeedGeneral P.size b, (buildPatternSALCPGeneral b P seed).cost) ≤
      (815 * P.size * sortLogLog P.size + 10246) * Fintype.card (SeedGeneral P.size b) ∧
    ∀ seed : SeedGeneral P.size b,
      let salcp := (buildPatternSALCPGeneral b P seed).val
      let det := buildPatternTreesFromSALCP n σ ε stT P salcp.1 salcp.2
      let edges := det.val.1
      let groupItems := det.val.2.1
      let Fp := carterWegmanFamily ((ε * P.size + 1 + 1) * (σ + 1))
      let Fy := carterWegmanFamily ((yFastBits n + 1) * (n + 1))
      det.cost ≤ 37 * ε * P.size + 93 * P.size + 15 ∧
      OracleComp.expectedCost (PerfectHashing.answer Fp) PerfectHashing.drawCost
        (PerfectHashing.build Fp fuel (edges.map Prod.fst)) ≤
        ((2 * ε * P.size + 4 : ℕ) : ℝ≥0∞) ∧
      OracleComp.expectedCost (PerfectHashing.answer Fp) PerfectHashing.evalCost
        (PerfectHashing.build Fp fuel (edges.map Prod.fst)) ≤
        ((4 * ε * P.size : ℕ) : ℝ≥0∞) ∧
      (∑ u : Fin groupItems.size, (collectXFastEntries (groupItems[u.val]'u.isLt)).cost) ≤
        58 * ε * P.size + 54 * P.size + 4 ∧
      (∑ u : Fin groupItems.size,
        OracleComp.expectedCost (PerfectHashing.answer Fy) PerfectHashing.drawCost
          (PerfectHashing.build Fy fuel
            ((collectXFastEntries (groupItems[u.val]'u.isLt)).val.map Prod.fst))) ≤
        ((16 * ε * P.size + 12 * P.size + 4 : ℕ) : ℝ≥0∞) ∧
      (∑ u : Fin groupItems.size,
        OracleComp.expectedCost (PerfectHashing.answer Fy) PerfectHashing.evalCost
          (PerfectHashing.build Fy fuel
            ((collectXFastEntries (groupItems[u.val]'u.isLt)).val.map Prod.fst))) ≤
        ((24 * ε * P.size + 24 * P.size : ℕ) : ℝ≥0∞) := by
  refine ⟨buildPatternSALCPGeneral_expected_cost b P hPb, fun seed => ?_⟩
  obtain ⟨hsaP, _, _, hlcpP⟩ := buildPatternSALCPGeneral_correct b P seed hPb
  obtain ⟨hinv, hdet_cost⟩ := buildPatternTreesFromSALCP_spec (ε := ε) hTn hvalT hPσ hsaP hlcpP
  obtain ⟨_, hsz, hed_len, hed_nd, _, _, hsum, _, _, _, _, _, _, _, hitems⟩ := hinv
  have hmin_le : min ε P.size ≤ ε := Nat.min_le_left ε P.size
  have hsz_le : (buildPatternTreesFromSALCP n σ ε stT P
      (buildPatternSALCPGeneral b P seed).val.1
      (buildPatternSALCPGeneral b P seed).val.2).val.2.1.size ≤ ε * P.size + 1 := by
    have := Nat.mul_le_mul_right P.size hmin_le; omega
  have hsum_le : ((buildPatternTreesFromSALCP n σ ε stT P
      (buildPatternSALCPGeneral b P seed).val.1
      (buildPatternSALCPGeneral b P seed).val.2).val.2.1.toList.map Array.size).sum ≤
      2 * ε * P.size + 2 * P.size := by
    have h1 := Nat.mul_le_mul_right P.size hmin_le
    have e1 : 2 * (min ε P.size + 1) * P.size = 2 * (min ε P.size * P.size) + 2 * P.size := by ring
    have e2 : 2 * ε * P.size = 2 * (ε * P.size) := by ring
    omega
  obtain ⟨hfp_draw, hfp_eval, _, _⟩ := buildFKSDict_lasVegas_spec fuel _ hed_nd
  obtain ⟨hy_col, hy_draw, hy_eval⟩ :=
    sum_yFastTrie_lasVegas _ fuel (fun u hu => (hitems u hu).2.1)
  have e2 : 2 * ε * P.size = 2 * (ε * P.size) := by ring
  have e4 : 4 * ε * P.size = 4 * (ε * P.size) := by ring
  have e16 : 16 * ε * P.size = 16 * (ε * P.size) := by ring
  have e24 : 24 * ε * P.size = 24 * (ε * P.size) := by ring
  have e58 : 58 * ε * P.size = 58 * (ε * P.size) := by ring
  refine ⟨hdet_cost, ?_, ?_, by omega, ?_, ?_⟩
  · refine le_trans hfp_draw ?_
    have hle : 2 * ((buildPatternTreesFromSALCP n σ ε stT P
        (buildPatternSALCPGeneral b P seed).val.1
        (buildPatternSALCPGeneral b P seed).val.2).val.1.length - 1 + 2) ≤ 2 * ε * P.size + 4 := by
      omega
    calc 2 * (((buildPatternTreesFromSALCP n σ ε stT P
            (buildPatternSALCPGeneral b P seed).val.1
            (buildPatternSALCPGeneral b P seed).val.2).val.1.length - 1 + 2 : ℕ) : ℝ≥0∞)
        = ((2 * ((buildPatternTreesFromSALCP n σ ε stT P
            (buildPatternSALCPGeneral b P seed).val.1
            (buildPatternSALCPGeneral b P seed).val.2).val.1.length - 1 + 2) : ℕ) : ℝ≥0∞) := by
          push_cast; ring
      _ ≤ ((2 * ε * P.size + 4 : ℕ) : ℝ≥0∞) := by exact_mod_cast hle
  · refine le_trans hfp_eval ?_
    have hle : 4 * (buildPatternTreesFromSALCP n σ ε stT P
        (buildPatternSALCPGeneral b P seed).val.1
        (buildPatternSALCPGeneral b P seed).val.2).val.1.length ≤ 4 * ε * P.size := by omega
    calc 4 * ((buildPatternTreesFromSALCP n σ ε stT P
            (buildPatternSALCPGeneral b P seed).val.1
            (buildPatternSALCPGeneral b P seed).val.2).val.1.length : ℝ≥0∞)
        = ((4 * (buildPatternTreesFromSALCP n σ ε stT P
            (buildPatternSALCPGeneral b P seed).val.1
            (buildPatternSALCPGeneral b P seed).val.2).val.1.length : ℕ) : ℝ≥0∞) := by
          push_cast; ring
      _ ≤ ((4 * ε * P.size : ℕ) : ℝ≥0∞) := by exact_mod_cast hle
  · refine le_trans hy_draw ?_
    exact_mod_cast (show 6 * _ + 4 * _ ≤ 16 * ε * P.size + 12 * P.size + 4 by omega)
  · refine le_trans hy_eval ?_
    exact_mod_cast (show 12 * _ ≤ 24 * ε * P.size + 24 * P.size by omega)

/-- **Las Vegas Polynomial-Alphabet `PatternSuffixTrees` Construction** (`O((c + ε) * m)` expected
time, `O((ε + 1) * m)` space) when `σ ≤ (max P.size 2) ^ c`. -/
theorem buildPatternTreesPoly_lasVegas_spec {n σ ε c : ℕ}
    {T : Array ℕ} {stT : SuffixTree} (P : Array ℕ) (fuel : ℕ)
    (hTn : T.size = n) (hvalT : stT.Valid T σ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ)
    (hσc : σ ≤ (max P.size 2) ^ c) :
    let salcpRes := buildPatternSALCPPoly c P
    let det := buildPatternTreesFromSALCP n σ ε stT P salcpRes.val.1 salcpRes.val.2
    let edges := det.val.1
    let groupItems := det.val.2.1
    let Fp := carterWegmanFamily ((ε * P.size + 1 + 1) * (σ + 1))
    let Fy := carterWegmanFamily ((yFastBits n + 1) * (n + 1))
    salcpRes.cost + det.cost ≤ (14 * c + 37 * ε + 461) * P.size + 16 * c + 10034 ∧
    OracleComp.expectedCost (PerfectHashing.answer Fp) PerfectHashing.drawCost
      (PerfectHashing.build Fp fuel (edges.map Prod.fst)) ≤
      ((2 * ε * P.size + 4 : ℕ) : ℝ≥0∞) ∧
    OracleComp.expectedCost (PerfectHashing.answer Fp) PerfectHashing.evalCost
      (PerfectHashing.build Fp fuel (edges.map Prod.fst)) ≤
      ((4 * ε * P.size : ℕ) : ℝ≥0∞) ∧
    (∑ u : Fin groupItems.size,
      OracleComp.expectedCost (PerfectHashing.answer Fy) PerfectHashing.drawCost
        (PerfectHashing.build Fy fuel
          ((collectXFastEntries (groupItems[u.val]'u.isLt)).val.map Prod.fst))) ≤
      ((16 * ε * P.size + 12 * P.size + 4 : ℕ) : ℝ≥0∞) ∧
    (∑ u : Fin groupItems.size,
      OracleComp.expectedCost (PerfectHashing.answer Fy) PerfectHashing.evalCost
        (PerfectHashing.build Fy fuel
          ((collectXFastEntries (groupItems[u.val]'u.isLt)).val.map Prod.fst))) ≤
      ((24 * ε * P.size + 24 * P.size : ℕ) : ℝ≥0∞) := by
  have hPc : ∀ i (hi : i < P.size), P[i]'hi < (max P.size 2) ^ c := fun i hi =>
    lt_of_lt_of_le (hPσ i hi) hσc
  obtain ⟨hsaP, _, _, hlcpP, hsal_cost⟩ := buildPatternSALCPPoly_spec c P hPc
  obtain ⟨hinv, hdet_cost⟩ := buildPatternTreesFromSALCP_spec (ε := ε) hTn hvalT hPσ hsaP hlcpP
  obtain ⟨_, hsz, hed_len, hed_nd, _, _, hsum, _, _, _, _, _, _, _, hitems⟩ := hinv
  have hmin_le : min ε P.size ≤ ε := Nat.min_le_left ε P.size
  have hsz_le : (buildPatternTreesFromSALCP n σ ε stT P
      (buildPatternSALCPPoly c P).val.1 (buildPatternSALCPPoly c P).val.2).val.2.1.size ≤
      ε * P.size + 1 := by
    have := Nat.mul_le_mul_right P.size hmin_le; omega
  have hsum_le : ((buildPatternTreesFromSALCP n σ ε stT P
      (buildPatternSALCPPoly c P).val.1
      (buildPatternSALCPPoly c P).val.2).val.2.1.toList.map Array.size).sum ≤
      2 * ε * P.size + 2 * P.size := by
    have h1 := Nat.mul_le_mul_right P.size hmin_le
    have e1 : 2 * (min ε P.size + 1) * P.size = 2 * (min ε P.size * P.size) + 2 * P.size := by ring
    have e2 : 2 * ε * P.size = 2 * (ε * P.size) := by ring
    omega
  obtain ⟨hfp_draw, hfp_eval, _, _⟩ := buildFKSDict_lasVegas_spec fuel _ hed_nd
  obtain ⟨_, hy_draw, hy_eval⟩ :=
    sum_yFastTrie_lasVegas _ fuel (fun u hu => (hitems u hu).2.1)
  have e2 : 2 * ε * P.size = 2 * (ε * P.size) := by ring
  have e4 : 4 * ε * P.size = 4 * (ε * P.size) := by ring
  have e16 : 16 * ε * P.size = 16 * (ε * P.size) := by ring
  have e24 : 24 * ε * P.size = 24 * (ε * P.size) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have heq : (14 * c + 37 * ε + 461) * P.size =
        (14 * c + 368) * P.size + 37 * ε * P.size + 93 * P.size := by ring
    omega
  · refine le_trans hfp_draw ?_
    have hle : 2 * ((buildPatternTreesFromSALCP n σ ε stT P
        (buildPatternSALCPPoly c P).val.1
        (buildPatternSALCPPoly c P).val.2).val.1.length - 1 + 2) ≤ 2 * ε * P.size + 4 := by omega
    calc 2 * (((buildPatternTreesFromSALCP n σ ε stT P
            (buildPatternSALCPPoly c P).val.1
            (buildPatternSALCPPoly c P).val.2).val.1.length - 1 + 2 : ℕ) : ℝ≥0∞)
        = ((2 * ((buildPatternTreesFromSALCP n σ ε stT P
            (buildPatternSALCPPoly c P).val.1
            (buildPatternSALCPPoly c P).val.2).val.1.length - 1 + 2) : ℕ) : ℝ≥0∞) := by
          push_cast; ring
      _ ≤ ((2 * ε * P.size + 4 : ℕ) : ℝ≥0∞) := by exact_mod_cast hle
  · refine le_trans hfp_eval ?_
    have hle : 4 * (buildPatternTreesFromSALCP n σ ε stT P
        (buildPatternSALCPPoly c P).val.1
        (buildPatternSALCPPoly c P).val.2).val.1.length ≤ 4 * ε * P.size := by omega
    calc 4 * ((buildPatternTreesFromSALCP n σ ε stT P
            (buildPatternSALCPPoly c P).val.1
            (buildPatternSALCPPoly c P).val.2).val.1.length : ℝ≥0∞)
        = ((4 * (buildPatternTreesFromSALCP n σ ε stT P
            (buildPatternSALCPPoly c P).val.1
            (buildPatternSALCPPoly c P).val.2).val.1.length : ℕ) : ℝ≥0∞) := by
          push_cast; ring
      _ ≤ ((4 * ε * P.size : ℕ) : ℝ≥0∞) := by exact_mod_cast hle
  · refine le_trans hy_draw ?_
    exact_mod_cast (show 6 * _ + 4 * _ ≤ 16 * ε * P.size + 12 * P.size + 4 by omega)
  · refine le_trans hy_eval ?_
    exact_mod_cast (show 12 * _ ≤ 24 * ε * P.size + 24 * P.size by omega)

/-- Existence of a valid `O((ε + 1) * m)`-word `PatternSuffixTrees` for any text `(T, stT)`,
pattern `P` over `[0, σ)`, and edit bound `ε`. -/
theorem exists_valid_patternSuffixTrees {n σ ε : ℕ}
    {T : Array ℕ} {stT : SuffixTree} (P : Array ℕ)
    (hTn : T.size = n) (hvalT : stT.Valid T σ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ) :
    ∃ pt : PatternSuffixTrees n σ, pt.Valid T stT P ε := by
  -- Use `buildPatternSALCPPoly` with `c = σ` (`σ ≤ 2^σ ≤ (max P.size 2)^σ`) for deterministic
  -- `(saP, lcpP)`.
  have hσ_le : σ ≤ (max P.size 2) ^ σ :=
    le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (le_max_right P.size 2) σ)
  have hPc : ∀ i (hi : i < P.size), P[i]'hi < (max P.size 2) ^ σ := fun i hi =>
    lt_of_lt_of_le (hPσ i hi) hσ_le
  obtain ⟨hsaP, _, _, hlcpP, _⟩ := buildPatternSALCPPoly_spec σ P hPc
  set salcp := (buildPatternSALCPPoly σ P).val
  have hinv := (buildPatternTreesFromSALCP_spec (ε := ε) hTn hvalT hPσ hsaP hlcpP).1
  set det := (buildPatternTreesFromSALCP n σ ε stT P salcp.1 salcp.2).val
  have hed_nd := hinv.2.2.2.1
  have hitems := hinv.2.2.2.2.2.2.2.choose_spec.2.2.2.2.2.2
  obtain ⟨prefixTrie, hpt_val⟩ := exists_valid_fksDict det.1 hed_nd
  have hsub_ex : ∀ u : Fin det.2.1.size,
      ∃ t : YFastTrie n (ℕ × ℕ), t.Valid (det.2.1[u.val]'u.isLt) := fun u =>
    exists_valid_yFastTrie (det.2.1[u.val]'u.isLt) (hitems u.val u.isLt).2.1
  choose f hf using hsub_ex
  set subTrees := Array.ofFn f
  have hst_sz : subTrees.size = det.2.1.size := Array.size_ofFn
  have hst_val : ∀ u (hu : u < det.2.1.size),
      (subTrees[u]'(hst_sz.symm ▸ hu)).Valid (det.2.1[u]'hu) := fun u hu => by
    simp only [subTrees, Array.getElem_ofFn]
    exact hf ⟨u, hu⟩
  exact ⟨⟨P, ε, ε * P.size + 1, prefixTrie, subTrees⟩,
    valid_of_levelInv hTn hvalT hPσ hsaP hinv hpt_val hst_sz hst_val⟩

/-! ## `O(log log n + |S|^2)` Longest-Suffix Query (`queryLongestSuffix`) -/

private def walkPrefixTrie {n σ : ℕ} (pt : PatternSuffixTrees n σ) (u : ℕ) :
    List ℕ → CostM (Option ℕ)
  | [] => CostM.charge 1 (some u)
  | c :: rest =>
    if hu : u ≤ pt.nodeCap then
      if hc : c < σ + 1 then
        (pt.prefixTrie.lookup (ptEdgeKey pt.nodeCap σ u c hu hc)).bind fun nxt =>
          match nxt with
          | none => CostM.charge 2 none
          | some v => (walkPrefixTrie pt v rest).bind fun res => CostM.charge 2 res
      else CostM.charge 2 none
    else CostM.charge 2 none

private theorem walkPrefixTrie_cost {n σ : ℕ} (pt : PatternSuffixTrees n σ) :
    ∀ (S : List ℕ) (u : ℕ), (walkPrefixTrie pt u S).cost ≤ 8 * S.length + 2 := by
  intro S
  induction S with
  | nil => intro u; simp [walkPrefixTrie]
  | cons c rest ih =>
    intro u
    unfold walkPrefixTrie
    split_ifs with hu hc
    · simp only [CostM.cost_bind]
      have hl := pt.prefixTrie.lookup_cost_le (ptEdgeKey pt.nodeCap σ u c hu hc)
      cases (pt.prefixTrie.lookup (ptEdgeKey pt.nodeCap σ u c hu hc)).val with
      | none => simp only [CostM.cost_charge, List.length_cons]; omega
      | some v =>
        simp only [CostM.cost_bind, CostM.cost_charge, List.length_cons]
        have := ih v; omega
    · simp only [CostM.cost_charge, List.length_cons]; omega
    · simp only [CostM.cost_charge, List.length_cons]; omega

/-- Query `longestSuffixStartingAt P.toList (S ++ T.toList.drop R)` using `TREE(P)` (`S = []`)
or `TREE_S(P)` (`1 ≤ |S| ≤ ε`) plus the `O(|S|^2)` suffix fallback when no suffix of `P` extends
past `S` into `T[R..]`. Runs in `O(log log n + |S|^2)` worst-case steps (`O(log log n)` when
`S = []`). -/
def PatternSuffixTrees.queryLongestSuffix {n σ : ℕ} (pt : PatternSuffixTrees n σ)
    (isaT : Array ℕ) (S : List ℕ) (R : ℕ) : CostM ℕ :=
  if _hR : R < n then
    let rNat := isaT.getD R 0
    if hr : rNat < n then
      (walkPrefixTrie pt 0 S).bind fun nodeOpt =>
        match nodeOpt with
        | none => (naiveLongestSuffix pt.pat S).bind fun ans => CostM.charge 2 ans
        | some u =>
          if hu : u < pt.subTrees.size then
            (queryIntervalTrie (pt.subTrees[u]'hu) ⟨rNat, hr⟩).bind fun hit =>
              match hit with
              | some t => CostM.charge 2 (S.length + t)
              | none =>
                match S with
                | [] => CostM.charge 2 0
                | _ :: _ => (naiveLongestSuffix pt.pat S).bind fun ans => CostM.charge 2 ans
          else CostM.charge 2 0
    else CostM.charge 2 0
  else
    match S with
    | [] => CostM.charge 2 0
    | _ :: _ => (naiveLongestSuffix pt.pat S).bind fun ans => CostM.charge 2 ans

/-- Exact correctness and worst-case `O(log log n + |S|^2)` step bound of
`PatternSuffixTrees.queryLongestSuffix` for every `S` with `|S| ≤ ε` and every `R : ℕ`. -/
theorem PatternSuffixTrees.queryLongestSuffix_spec {n σ : ℕ} {pt : PatternSuffixTrees n σ}
    {T : Array ℕ} {stT : SuffixTree} {P : Array ℕ} {ε : ℕ}
    (hval : pt.Valid T stT P ε) {S : List ℕ} (hS : S.length ≤ ε) (R : ℕ) :
    let res := pt.queryLongestSuffix stT.isa S R
    res.val = longestSuffixStartingAt P.toList (S ++ T.toList.drop R) ∧
    res.cost ≤ 14 * (Nat.log 2 (yFastBits n) + 1) +
      4 * S.length * S.length + 14 * S.length + 22 := by
  obtain ⟨hTn, hvalT, hPσ, hpat, hmaxE, hncap, hsz_pos, hsz_cap, _, nodeWord, hnw_nil, hnw_bnd,
    hnw_inj, hnw_cov, hnw_ed, hsub⟩ := hval
  have hsa_isa := hvalT.2.2.2.2.2.2.2.1
  -- Key helper: `walkPrefixTrie pt u W` finds the unique node spelling `nodeWord u ++ W` iff
  -- it exists.
  have hwalk : ∀ (W : List ℕ) (u : ℕ) (hu : u < pt.subTrees.size),
      match (walkPrefixTrie pt u W).val with
      | some v => ∃ hv : v < pt.subTrees.size, nodeWord v = nodeWord u ++ W
      | none => ∀ v < pt.subTrees.size, nodeWord v ≠ nodeWord u ++ W := by
    intro W
    induction W with
    | nil =>
      intro u hu
      simp only [walkPrefixTrie, CostM.val_charge, List.append_nil]
      exact ⟨hu, trivial⟩
    | cons c rest ih =>
      intro u hu
      unfold walkPrefixTrie
      have huc : u ≤ pt.nodeCap := by omega
      simp only [huc, ↓reduceDIte]
      by_cases hc : c < σ + 1
      · simp only [hc, ↓reduceDIte, CostM.val_bind]
        have hed := hnw_ed u hu huc c hc
        cases hlk : (pt.prefixTrie.lookup (ptEdgeKey pt.nodeCap σ u c huc hc)).val with
        | some v1 =>
          rw [hlk] at hed
          obtain ⟨hv1, hv1_eq⟩ := hed
          simp only [CostM.val_bind, CostM.val_charge]
          have hih := ih v1 hv1
          cases hw : (walkPrefixTrie pt v1 rest).val with
          | some v =>
            rw [hw] at hih
            obtain ⟨hv, hveq⟩ := hih
            exact ⟨hv, by rw [hveq, hv1_eq, List.append_assoc]; rfl⟩
          | none =>
            rw [hw] at hih
            intro v hv hveq
            exact hih v hv (by rw [hveq, hv1_eq, List.append_assoc]; rfl)
        | none =>
          rw [hlk] at hed
          simp only [CostM.val_charge]
          intro v hv hveq
          -- Since `nodeWord v = nodeWord u ++ (c :: rest)`, `nodeWord u ++ [c]` is a proper prefix
          -- of a suffix of `P` of length `≤ min ε P.size`, so a node `v1` must exist!
          obtain ⟨hvlen, hv_occ⟩ := hnw_bnd v hv
          rcases hv_occ with hnil | ⟨j, hjlt, hvpref⟩
          · rw [hveq] at hnil; simp at hnil
          · have hpref1 : nodeWord u ++ [c] <+: P.toList.drop j := by
              have hsubp : nodeWord u ++ [c] <+: nodeWord u ++ c :: rest := by
                refine ⟨rest, ?_⟩; simp [List.append_assoc]
              exact hsubp.trans (hveq ▸ hvpref)
            have hlen1 : (nodeWord u ++ [c]).length ≤ (nodeWord v).length := by
              rw [hveq]; simp
            obtain ⟨v1, hv1, hv1_eq⟩ := hnw_cov (nodeWord u ++ [c]) (by omega)
              (Or.inr ⟨j, by omega, hpref1⟩)
            exact hed v1 hv1 hv1_eq
      · simp only [hc, ↓reduceDIte, CostM.val_charge]
        intro v hv hveq
        obtain ⟨_, hv_occ⟩ := hnw_bnd v hv
        rcases hv_occ with hnil | ⟨j, hjlt, hvpref⟩
        · rw [hveq] at hnil; simp at hnil
        · have hc_mem : c ∈ P.toList.drop j := hvpref.subset (by rw [hveq]; simp)
          have hc_P : c ∈ P.toList := List.mem_of_mem_drop hc_mem
          obtain ⟨idx, hidx, hceq⟩ := List.mem_iff_getElem.mp hc_P
          have hlt := hPσ idx (by simpa using hidx)
          rw [Array.getElem_toList] at hceq
          omega
  -- Fallback helper: if NO `j` has `j + |S| < P.size ∧ S <+: P.drop j ∧
  -- P.drop (j + |S|) <+: T.drop R`, then `longestSuffixStartingAt P.toList (S ++ T.drop R) =
  -- longestSuffixStartingAt P.toList S`.
  have hfallback : (∀ j, j + S.length < P.size → S <+: P.toList.drop j →
      ¬(P.toList.drop (j + S.length) <+: T.toList.drop R)) →
      longestSuffixStartingAt P.toList S =
        longestSuffixStartingAt P.toList (S ++ T.toList.drop R) := by
    intro hno
    apply Nat.le_antisymm
    · exact le_longestSuffixStartingAt (longestSuffixStartingAt_le_length P.toList S)
        ((drop_longestSuffixStartingAt_isPrefix P.toList S).trans (List.prefix_append S _))
    · set ℓ := longestSuffixStartingAt P.toList (S ++ T.toList.drop R)
      have hℓ_le : ℓ ≤ P.toList.length := longestSuffixStartingAt_le_length P.toList _
      have hℓ_pref : P.toList.drop (P.toList.length - ℓ) <+: S ++ T.toList.drop R :=
        drop_longestSuffixStartingAt_isPrefix P.toList _
      by_cases hleS : ℓ ≤ S.length
      · refine le_longestSuffixStartingAt hℓ_le ?_
        obtain ⟨t, ht⟩ := hℓ_pref
        have hlen_d : (P.toList.drop (P.toList.length - ℓ)).length = ℓ := by
          rw [List.length_drop]; omega
        have heq_tk : S.take ℓ = P.toList.drop (P.toList.length - ℓ) := by
          have h1 := congrArg (List.take ℓ) ht
          rw [List.take_append_of_le_length hleS] at h1
          conv_lhs at h1 => arg 1; rw [← hlen_d]
          rw [List.take_left] at h1
          exact h1.symm
        rw [← heq_tk]; exact List.take_prefix ℓ S
      · exfalso
        set j := P.size - ℓ
        have hj_eq : P.toList.length - ℓ = j := by simp [j]
        have hjlt : j + S.length < P.size := by simp at hℓ_le; omega
        rw [hj_eq] at hℓ_pref
        obtain ⟨t, ht⟩ := hℓ_pref
        have hlen_dj : S.length ≤ (P.toList.drop j).length := by
          rw [List.length_drop, P.length_toList]; omega
        have hS_pref : S <+: P.toList.drop j := by
          have h1 := congrArg (List.take S.length) ht
          rw [List.take_append_of_le_length hlen_dj, List.take_left] at h1
          rw [← h1]; exact List.take_prefix S.length _
        have htail_pref : P.toList.drop (j + S.length) <+: T.toList.drop R := by
          have h1 := congrArg (List.drop S.length) ht
          rw [List.drop_append_of_le_length hlen_dj, List.drop_left, List.drop_drop] at h1
          exact ⟨t, h1⟩
        exact hno j hjlt hS_pref htail_pref
  have hnil_lsuf : longestSuffixStartingAt P.toList [] = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using longestSuffixStartingAt_le_right P.toList [])
  unfold PatternSuffixTrees.queryLongestSuffix
  by_cases hR : R < n
  · have hRT : R < T.size := by omega
    obtain ⟨hr_lt, hsar⟩ := hsa_isa R hRT
    have hrn : stT.isa.getD R 0 < n := by omega
    simp only [hR, hrn, ↓reduceDIte, CostM.val_bind, CostM.cost_bind]
    have hw_cost := walkPrefixTrie_cost pt S 0
    have hw_spec := hwalk S 0 hsz_pos
    rw [hnw_nil, List.nil_append] at hw_spec
    cases hwo : (walkPrefixTrie pt 0 S).val with
    | none =>
      rw [hwo] at hw_spec
      simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge, hpat]
      obtain ⟨hn_val, hn_cost⟩ := naiveLongestSuffix_spec P S
      refine ⟨hn_val.trans (hfallback fun j hjlt hSpref _ => ?_), by omega⟩
      have hSmin : S.length ≤ min ε P.size := by omega
      obtain ⟨v, hv, hveq⟩ := hnw_cov S hSmin (Or.inr ⟨j, hjlt, hSpref⟩)
      exact hw_spec v hv hveq
    | some u =>
      rw [hwo] at hw_spec
      obtain ⟨hu, hu_eq⟩ := hw_spec
      simp only [hu, ↓reduceDIte, CostM.val_bind, CostM.cost_bind]
      obtain ⟨items, hit_val, hit_disj, hit_spec⟩ := hsub u hu
      obtain ⟨hq_val, hq_cost⟩ := queryIntervalTrie_spec hit_val hit_disj ⟨stT.isa.getD R 0, hrn⟩
      obtain ⟨hsome, hnone⟩ := hit_spec (stT.isa.getD R 0) hrn
      rw [hsar, hu_eq] at hsome hnone
      cases hhit : (queryIntervalTrie (pt.subTrees[u]'hu) ⟨stT.isa.getD R 0, hrn⟩).val with
      | some t =>
        rw [hhit] at hq_val
        simp only [CostM.val_charge, CostM.cost_charge]
        obtain ⟨j, hjlt, hSpref, rfl, htail, hmax⟩ := (hsome t).mp hq_val.symm
        refine ⟨?_, by omega⟩
        rw [eq_longestSuffixStartingAt_iff]
        have hlen_eq : S.length + (P.size - (j + S.length)) = P.size - j := by omega
        rw [hlen_eq]
        refine ⟨by simp, ?_, fun k hk hpk => ?_⟩
        · have hj_sub : P.toList.length - (P.size - j) = j := by simp; omega
          rw [hj_sub]
          have hsplit : P.toList.drop j = S ++ P.toList.drop (j + S.length) := by
            obtain ⟨r, hr⟩ := hSpref
            have hdr : (P.toList.drop j).drop S.length = r := by rw [← hr]; exact List.drop_left
            rw [← hr, ← hdr, List.drop_drop, Nat.add_comm]
          rw [hsplit]
          obtain ⟨r, hr⟩ := htail
          exact ⟨r, by rw [List.append_assoc, hr]⟩
        · by_cases hkS : k ≤ S.length
          · omega
          · set j' := P.size - k
            have hkP : k ≤ P.size := by simpa using hk
            have hj'_sub : P.toList.length - k = j' := by simp [j']
            have hj'lt : j' + S.length < P.size := by omega
            rw [hj'_sub] at hpk
            obtain ⟨r, hr⟩ := hpk
            have hlen_dj' : S.length ≤ (P.toList.drop j').length := by
              rw [List.length_drop, P.length_toList]; omega
            have hSpref' : S <+: P.toList.drop j' := by
              have h1 := congrArg (List.take S.length) hr
              rw [List.take_append_of_le_length hlen_dj', List.take_left] at h1
              rw [← h1]; exact List.take_prefix S.length _
            have htail' : P.toList.drop (j' + S.length) <+: T.toList.drop R := by
              have h1 := congrArg (List.drop S.length) hr
              rw [List.drop_append_of_le_length hlen_dj', List.drop_left, List.drop_drop] at h1
              exact ⟨r, h1⟩
            have hle := hmax j' hj'lt hSpref' htail'
            omega
      | none =>
        rw [hhit] at hq_val
        have hno := hnone.mp hq_val.symm
        cases S with
        | nil =>
          simp only [CostM.val_charge, CostM.cost_charge, List.length_nil] at hw_cost ⊢
          exact ⟨(hnil_lsuf.symm.trans (hfallback hno)), by omega⟩
        | cons a as =>
          simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge, hpat]
          obtain ⟨hn_val, hn_cost⟩ := naiveLongestSuffix_spec P (a :: as)
          exact ⟨hn_val.trans (hfallback hno), by omega⟩
  · simp only [hR, ↓reduceDIte]
    have hdrop_nil : T.toList.drop R = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop_nil, List.append_nil]
    cases S with
    | nil =>
      simp only [CostM.val_charge, CostM.cost_charge, List.length_nil]
      exact ⟨hnil_lsuf.symm, by omega⟩
    | cons a as =>
      simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge, hpat]
      obtain ⟨hn_val, hn_cost⟩ := naiveLongestSuffix_spec P (a :: as)
      exact ⟨hn_val, by omega⟩

end Papers.arxiv_2508_05124
