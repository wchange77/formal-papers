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

public import Papers.arxiv_2508_05124.KasaiLCP

/-!
# Generalized Suffix Array `T # P $`, `LPref`/`LSuf` Arrays, and Observations 1 & 2

Constructs the combined string `W = shift2(T) ++ [1] ++ shift2(P) ++ [0]` together with its
suffix array and LCP array in deterministic `O((c + 1) * (n + m))` time, and runs an amortized
`O(n + m)` monotone-stack traversal (equivalent to the top-down marked-ancestor DFS on `ST(T # P)`)
to compute:

* `longestSuffixesAll T P c`: `LSuf[i] = longestSuffixStartingAt P T i` for all `i < |T|`.
* `longestPrefixesAll T P c`: `LPref[i] = longestPrefixEndingAt P T i` for all `i < |T|`.

Also formalizes **Observation 1** (`obs_del`, `main.tex:371–374`), a concrete disproof of the
literal statement of **Observation 2** (`obs_ins_literal_counterexample`, `main.tex:392–395`),
and the sharp repaired **Observation 2** (`obs_ins_repaired`).

## Main definitions

* `combinedTP`: sentinel-separated shifted concatenation `shift2(T) ++ [1] ++ shift2(P) ++ [0]`.
* `longestSuffixesAll`, `longestPrefixesAll`: deterministic `O((c + 1) * (n + m))` array builders.
* `IsMarkedNode`, `IsDeepestMarkedAncestor`: suffix-tree marked-ancestor predicates on `ST(T # P)`.

## Main results

* `longestSuffixesAll_spec`, `longestPrefixesAll_spec`: exactness and linear step/space bounds.
* `obs_del`: Observation 1 of `arXiv:2508.05124`.
* `obs_ins_literal_counterexample`: concrete counterexample to the literal wording of Observation 2.
* `obs_ins_repaired`: sharp repaired Observation 2 restricting to `c`-preceded marked nodes.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Shifted Sentinel-Separated String `W = shift2(T) ++ [1] ++ shift2(P) ++ [0]` -/

private def shift2Loop (arr : Array ℕ) (i : ℕ) (acc : Array ℕ) : CostM (Array ℕ) :=
  if h : i < arr.size then
    (shift2Loop arr (i + 1) (acc.push (arr[i]'h + 2))).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by arr.size - i

private theorem shift2Loop_spec (arr : Array ℕ) :
    ∀ i acc, i ≤ arr.size →
      let res := shift2Loop arr i acc
      res.val.toList = acc.toList ++ (arr.toList.drop i).map (· + 2) ∧
      res.cost ≤ 2 * (arr.size - i) + 1 := by
  intro i
  induction hrem : arr.size - i generalizing i with
  | zero =>
    intro acc hi
    have heq : i = arr.size := by omega
    subst heq
    rw [shift2Loop]
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      List.drop_eq_nil_of_le (show arr.toList.length ≤ arr.size by simp),
      List.map_nil, List.append_nil]
    exact ⟨trivial, by omega⟩
  | succ rem ih =>
    intro acc hi
    have hilt : i < arr.size := by omega
    rw [shift2Loop]
    simp only [hilt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    have hdrop : arr.toList.drop i = arr[i]'hilt :: arr.toList.drop (i + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simpa using hilt)]; rfl
    obtain ⟨hv, hc⟩ := ih (i + 1) (by omega) (acc.push (arr[i]'hilt + 2)) (by omega)
    refine ⟨?_, by omega⟩
    rw [hv, hdrop, List.map_cons, Array.toList_push, List.append_assoc, List.singleton_append]

/-- Build the shifted sentinel-separated concatenation `W = shift2(T) ++ [1] ++ shift2(P) ++ [0]`
in deterministic `O(T.size + P.size)` steps. -/
def buildCombinedTP (T P : Array ℕ) : CostM (Array ℕ) :=
  (shift2Loop T 0 #[]).bind fun w1 =>
    (shift2Loop P 0 (w1.push 1)).bind fun w2 =>
      CostM.charge 2 (w2.push 0)

/-- Pure list specification of the combined string `T # P $`. -/
@[expose] def combinedTPList (T P : List ℕ) : List ℕ :=
  T.map (· + 2) ++ [1] ++ P.map (· + 2) ++ [0]

theorem buildCombinedTP_spec (T P : Array ℕ) :
    let res := buildCombinedTP T P
    res.val.toList = combinedTPList T.toList P.toList ∧
    res.val.size = T.size + P.size + 2 ∧
    res.cost ≤ 2 * T.size + 2 * P.size + 4 := by
  unfold buildCombinedTP combinedTPList
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
  obtain ⟨hv1, hc1⟩ := shift2Loop_spec T 0 #[] (Nat.zero_le _)
  set w1 := (shift2Loop T 0 #[]).val
  obtain ⟨hv2, hc2⟩ := shift2Loop_spec P 0 (w1.push 1) (Nat.zero_le _)
  simp only [List.nil_append, List.drop_zero, Nat.sub_zero] at hv1 hc1 hv2 hc2
  have hlist : ((shift2Loop P 0 (w1.push 1)).val.push 0).toList =
      T.toList.map (· + 2) ++ [1] ++ P.toList.map (· + 2) ++ [0] := by
    rw [Array.toList_push, hv2, Array.toList_push, hv1]
  refine ⟨hlist, ?_, by omega⟩
  have hlen := congrArg List.length hlist
  simp only [Array.length_toList, List.length_append, List.length_map,
    List.length_singleton] at hlen
  omega

private theorem combinedTPList_drop_posP (T P : List ℕ) {k : ℕ} (hkm : k ≤ P.length) :
    (combinedTPList T P).drop (T.length + 1 + (P.length - k)) =
      (P.drop (P.length - k)).map (· + 2) ++ [0] := by
  unfold combinedTPList
  rw [List.append_assoc (T.map (· + 2) ++ [1]), List.drop_append]
  have hlen1 : (T.map (· + 2) ++ [1]).length = T.length + 1 := by simp
  rw [List.drop_eq_nil_of_le (by omega), List.nil_append, hlen1,
    show T.length + 1 + (P.length - k) - (T.length + 1) = P.length - k by omega,
    List.drop_append_of_le_length (by simp), List.map_drop]

private theorem combinedTPList_getElem_lt_last (T P : List ℕ) {idx : ℕ}
    (hidx : idx < T.length + P.length + 1) :
    1 ≤ (combinedTPList T P)[idx]'(by unfold combinedTPList; simp; omega) := by
  have hlenW : (combinedTPList T P).length = T.length + P.length + 2 := by
    unfold combinedTPList; simp; omega
  have hget : (combinedTPList T P)[idx]'(by omega) =
      ((T.map (· + 2) ++ [1]) ++ (P.map (· + 2) ++ [0]))[idx]'(by simp; omega) := by
    congr 1; unfold combinedTPList; simp [List.append_assoc]
  rw [hget]
  by_cases h1 : idx < T.length + 1
  · rw [List.getElem_append_left (by simp; omega)]
    by_cases h2 : idx < T.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_map]; omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp [show idx - T.length = 0 by omega]
  · rw [List.getElem_append_right (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_map]
    omega

private theorem combinedTPList_getElem_lt_bound (T P : List ℕ) (B : ℕ) (hB : 2 ≤ B)
    (hT : ∀ i (hi : i < T.length), T[i]'hi + 2 < B)
    (hP : ∀ i (hi : i < P.length), P[i]'hi + 2 < B)
    {idx : ℕ} (hidx : idx < (combinedTPList T P).length) :
    (combinedTPList T P)[idx]'hidx < B := by
  have hlenW : (combinedTPList T P).length = T.length + P.length + 2 := by
    unfold combinedTPList; simp; omega
  have hget : (combinedTPList T P)[idx]'hidx =
      ((T.map (· + 2) ++ [1]) ++ (P.map (· + 2) ++ [0]))[idx]'(by simp; omega) := by
    congr 1; unfold combinedTPList; simp [List.append_assoc]
  rw [hget]
  by_cases h1 : idx < T.length + 1
  · rw [List.getElem_append_left (by simp; omega)]
    by_cases h2 : idx < T.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_map]; exact hT idx h2
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, show idx - T.length = 0 by omega, List.getElem_singleton]
      omega
  · rw [List.getElem_append_right (by simp; omega)]
    by_cases h3 : idx - (T.length + 1) < P.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_map]
      have := hP (idx - (T.length + 1)) h3
      simpa [List.length_append, List.length_map] using this
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_map, List.length_singleton,
        show idx - (T.length + 1) - P.length = 0 by omega, List.getElem_singleton]
      omega

/-- Exact character-match characterization of `P[m-k..m) <+: T[i..n)` inside `W = T # P $`:
for `1 ≤ k ≤ |P|` and `i < |T|`, `P.drop (|P| - k) <+: T.drop i` holds iff the suffix of `W`
starting at `|T| + 1 + (|P| - k)` is lexicographically strictly smaller than `W.drop i` and has
LCP length at least `k` (in fact, exactly `k`). -/
theorem suffix_P_prefix_T_iff_lcp (T P : List ℕ) {i k : ℕ}
    (hi : i ≤ T.length) (hk1 : 1 ≤ k) (hkm : k ≤ P.length) :
    let W := combinedTPList T P
    let posP := T.length + 1 + (P.length - k)
    P.drop (P.length - k) <+: T.drop i ↔
      k ≤ List.lcpLen (W.drop posP) (W.drop i) := by
  intro W posP
  have hW_posP : W.drop posP = (P.drop (P.length - k)).map (· + 2) ++ [0] :=
    combinedTPList_drop_posP T P hkm
  have hW_i : W.drop i = (T.drop i).map (· + 2) ++ [1] ++ P.map (· + 2) ++ [0] := by
    unfold W combinedTPList
    rw [List.append_assoc, List.append_assoc,
      List.drop_append_of_le_length (by simp; omega), List.map_drop,
      ← List.append_assoc, ← List.append_assoc]
  rw [hW_posP, hW_i, List.le_lcpLen_iff]
  have hlenP : ((P.drop (P.length - k)).map (· + 2)).length = k := by
    simp only [List.length_map, List.length_drop]; omega
  constructor
  · rintro ⟨rest, hrest⟩
    have hlenT : k ≤ (T.drop i).length := by
      have := congrArg List.length hrest
      simp only [List.length_append, List.length_drop] at this ⊢
      omega
    refine ⟨by simp only [List.length_append, hlenP, List.length_singleton]; omega,
      by simp only [List.length_append, List.length_map, List.length_drop,
        List.length_singleton]; omega, ?_⟩
    rw [List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega),
      List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by simp only [List.length_map]; exact hlenT),
      ← hrest, List.map_append, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  · rintro ⟨_, _, htake⟩
    have htakeL : ((P.drop (P.length - k)).map (· + 2) ++ [0]).take k =
        (P.drop (P.length - k)).map (· + 2) := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [htakeL] at htake
    have hlenT : k ≤ (T.drop i).length := by
      by_contra hlt
      have hTlt : (T.drop i).length < k := by omega
      have hidx_len : (T.drop i).length < ((P.drop (P.length - k)).map (· + 2)).length := by omega
      have hchar := congrArg (fun l => l[(T.drop i).length]?) htake
      rw [List.getElem?_eq_getElem hidx_len, List.getElem?_take_of_lt hTlt] at hchar
      have hrhs :
          (((T.drop i).map (· + 2) ++ [1]) ++ (P.map (· + 2) ++ [0]))[(T.drop i).length]? =
            some 1 := by
        rw [List.getElem?_append_left (by simp),
          List.getElem?_append_right (by simp),
          List.length_map, Nat.sub_self, List.getElem?_cons_zero]
      rw [List.append_assoc ((T.drop i).map (· + 2) ++ [1])] at hchar
      rw [hrhs] at hchar
      have hval := Option.some.inj hchar
      rw [List.getElem_map] at hval
      omega
    have htakeR : ((T.drop i).map (· + 2) ++ [1] ++ P.map (· + 2) ++ [0]).take k =
        ((T.drop i).take k).map (· + 2) := by
      rw [List.append_assoc, List.append_assoc,
        List.take_append_of_le_length (by simp only [List.length_map]; exact hlenT), List.map_take]
    rw [htakeR] at htake
    have hmap_eq : P.drop (P.length - k) = (T.drop i).take k :=
      List.map_injective_iff.mpr (fun a b h => by omega) htake
    exact ⟨(T.drop i).drop k, by rw [hmap_eq, List.take_append_drop]⟩

/-- Strict suffix ordering between a `P`-suffix and any `W`-suffix matching it on all `k` letters:
because the unique sentinel `0` immediately follows `P[m-k..m)`, any `W`-suffix starting with
`shift2(P[m-k..m))` either equals `W.drop posP` or is strictly lexicographically larger. -/
theorem posP_lt_of_lcp_ge (T P : List ℕ) {pos k : ℕ}
    (hpos : pos < (combinedTPList T P).length) (hk1 : 1 ≤ k) (hkm : k ≤ P.length)
    (hne : pos ≠ T.length + 1 + (P.length - k))
    (hlcp : k ≤ List.lcpLen ((combinedTPList T P).drop (T.length + 1 + (P.length - k)))
      ((combinedTPList T P).drop pos)) :
    (combinedTPList T P).drop (T.length + 1 + (P.length - k)) <
      (combinedTPList T P).drop pos := by
  set W := combinedTPList T P
  set posP := T.length + 1 + (P.length - k)
  have hW_posP : W.drop posP = (P.drop (P.length - k)).map (· + 2) ++ [0] :=
    combinedTPList_drop_posP T P hkm
  have hlenP : ((P.drop (P.length - k)).map (· + 2)).length = k := by simp; omega
  have hlenW : W.length = T.length + P.length + 2 := by
    unfold W combinedTPList; simp; omega
  have htake := (List.le_lcpLen_iff.mp hlcp).2.2
  have hlen_pos : k ≤ (W.drop pos).length := (List.le_lcpLen_iff.mp hlcp).2.1
  have hW_pos_gt : k < (W.drop pos).length := by
    simp only [List.length_drop] at hlen_pos ⊢
    by_cases heq : pos + k = W.length
    · have hlast_pos : (W.drop pos).take k = ((P.drop (P.length - k)).map (· + 2)) := by
        rw [← htake, hW_posP, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      have hc := congrArg (fun l => l[k - 1]?) hlast_pos
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show pos + (k - 1) = W.length - 1 by omega] at hc
      have h0 : W[W.length - 1]? = some 0 := by
        unfold W combinedTPList
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [h0, List.getElem?_eq_getElem (by omega)] at hc
      have hv := Option.some.inj hc
      rw [List.getElem_map] at hv
      omega
    · omega
  have hsplit1 : W.drop posP = (W.drop posP).take k ++ [0] := by
    rw [hW_posP, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hsplit2 : W.drop pos = (W.drop pos).take k ++ (W.drop pos).drop k :=
    (List.take_append_drop k _).symm
  have hpos_k_lt : pos + k < W.length - 1 := by
    simp only [List.length_drop] at hW_pos_gt
    by_contra hge
    have heq : pos + k = W.length - 1 := by omega
    exact hne (by omega)
  have hch_pos : 1 ≤ W[pos + k]'(by omega) :=
    combinedTPList_getElem_lt_last T P (by omega)
  have hdrop_pos_k : (W.drop pos).drop k = W[pos + k]'(by omega) :: W.drop (pos + k + 1) := by
    rw [List.drop_drop, ← List.cons_getElem_drop_succ (h := by omega)]
  rw [hsplit1, hsplit2, htake, hdrop_pos_k]
  refine (List.lt_iff_lex_lt _ _).mpr ?_
  exact List.Lex.append_left (· < ·) (List.Lex.rel (by omega)) _

/-- Complementary bound: if `W.drop posP < W.drop pos` with `pos ≠ posP` and `k ≤ lcpLen`,
then `posP`'s suffix is strictly shorter than `W.drop pos` when `pos` is also a `P`-suffix. -/
theorem posP_len_lt_of_lcp_ge (T P : List ℕ) {k₁ k₂ : ℕ}
    (hk1m : k₁ ≤ P.length) (hk2m : k₂ ≤ P.length)
    (hne : k₁ ≠ k₂)
    (hlcp : k₁ ≤ List.lcpLen
      ((combinedTPList T P).drop (T.length + 1 + (P.length - k₁)))
      ((combinedTPList T P).drop (T.length + 1 + (P.length - k₂)))) :
    k₁ < k₂ := by
  have hle := List.lcpLen_le_length_right
    ((combinedTPList T P).drop (T.length + 1 + (P.length - k₁)))
    ((combinedTPList T P).drop (T.length + 1 + (P.length - k₂)))
  have hlen : ((combinedTPList T P).drop (T.length + 1 + (P.length - k₂))).length = k₂ + 1 := by
    unfold combinedTPList; simp; omega
  have hne_len : k₁ ≤ k₂ := by
    by_contra hgt
    have heq : k₁ = k₂ + 1 := by omega
    have htake := (List.le_lcpLen_iff.mp hlcp).2.2
    have hW1 := combinedTPList_drop_posP T P hk1m
    have hW2 := combinedTPList_drop_posP T P hk2m
    rw [hW1, hW2, List.take_append_of_le_length (by simp; omega),
      List.take_of_length_le (by simp; omega),
      List.take_of_length_le (by simp; omega)] at htake
    have hc := congrArg (fun l => l[k₂]?) htake
    rw [List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_append_right (by simp; omega)] at hc
    simp only [List.length_map, List.length_drop,
      show k₂ - (P.length - (P.length - k₂)) = 0 by omega,
      List.getElem?_cons_zero] at hc
    have hv := Option.some.inj hc
    rw [List.getElem_map] at hv
    omega
  omega

/-! ## Monotone-Stack Linear-Time `LSuf` & `LPref` Computation (`O(n + m)`) -/

private def popAbove : List ℕ → ℕ → CostM (List ℕ)
  | [], _ => CostM.charge 1 []
  | k :: rest, lcpVal =>
    if k > lcpVal then
      (popAbove rest lcpVal).bind fun out => CostM.charge 2 out
    else
      CostM.charge 1 (k :: rest)

private theorem popAbove_spec :
    ∀ (st : List ℕ) (L : ℕ), st.Pairwise (· > ·) →
      let res := popAbove st L
      res.val.Pairwise (· > ·) ∧
      (∀ k, k ∈ res.val ↔ k ∈ st ∧ k ≤ L) ∧
      res.val.length ≤ st.length ∧
      res.cost + 2 * res.val.length ≤ 2 * st.length + 1 := by
  intro st
  induction st with
  | nil =>
    intro L _
    simp [popAbove]
  | cons a rest ih =>
    intro L hpw
    rw [List.pairwise_cons] at hpw
    simp only [popAbove]
    by_cases hgt : a > L
    · simp only [hgt, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge, List.length_cons]
      obtain ⟨h1, h2, h3, h4⟩ := ih L hpw.2
      refine ⟨h1, fun k => ?_, by omega, by omega⟩
      rw [h2, List.mem_cons]
      constructor
      · rintro ⟨hr, hkL⟩; exact ⟨Or.inr hr, hkL⟩
      · rintro ⟨rfl | hr, hkL⟩
        · omega
        · exact ⟨hr, hkL⟩
    · simp only [hgt, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
      refine ⟨List.pairwise_cons.mpr hpw, fun k => ?_, le_rfl, by omega⟩
      constructor
      · intro hk
        refine ⟨hk, ?_⟩
        rcases List.mem_cons.mp hk with rfl | hr
        · omega
        · have := hpw.1 k hr; omega
      · exact And.left

private def scanLSufLoop (sa lcp : Array ℕ) (n m r : ℕ) (st : List ℕ)
    (lsuf : Array ℕ) : CostM (Array ℕ) :=
  if hr : r < sa.size then
    let L := lcp.getD r 0
    (popAbove st L).bind fun st1 =>
      let pos := sa[r]'hr
      let st2 := if n + 1 ≤ pos ∧ pos < n + 1 + m then (n + 1 + m - pos) :: st1 else st1
      let lsuf2 := if pos < n then lsuf.setIfInBounds pos (st2.headD 0) else lsuf
      (scanLSufLoop sa lcp n m (r + 1) st2 lsuf2).bind fun out => CostM.charge 4 out
  else
    CostM.charge 1 lsuf
termination_by sa.size - r

private theorem scanLSufLoop_spec (T P : Array ℕ) (sa lcp : Array ℕ)
    (hsa : IsSuffixArray (combinedTPList T.toList P.toList) sa.toList)
    (hlcp_sz : lcp.size = sa.size)
    (hlcp_list : lcp.toList = lcpArray (combinedTPList T.toList P.toList) sa.toList) :
    let W := combinedTPList T.toList P.toList
    let n := T.size
    let m := P.size
    ∀ r (st : List ℕ) (lsuf : Array ℕ), r ≤ sa.size → lsuf.size = n →
      st.Pairwise (· > ·) →
      (r > 0 → ∀ k, k ∈ st ↔
        1 ≤ k ∧ k ≤ m ∧
        k ≤ List.lcpLen (W.drop (n + 1 + (m - k))) (W.drop (sa.getD (r - 1) 0))) →
      (r = 0 → st = []) →
      (∀ t < r, sa.getD t 0 < n →
        lsuf.getD (sa.getD t 0) 0 =
          longestSuffixStartingAt P.toList (T.toList.drop (sa.getD t 0))) →
      let res := scanLSufLoop sa lcp n m r st lsuf
      res.val.size = n ∧
      res.cost ≤ 7 * (sa.size - r) + 2 * st.length + 1 ∧
      ∀ t < sa.size, sa.getD t 0 < n →
        res.val.getD (sa.getD t 0) 0 =
          longestSuffixStartingAt P.toList (T.toList.drop (sa.getD t 0)) := by
  intro W n m
  have hW_len : W.length = n + m + 2 := by unfold W combinedTPList; simp [n, m]; omega
  have hsa_sz : sa.size = n + m + 2 := by
    have := hsa.length_eq
    rw [Array.length_toList] at this
    exact this.trans hW_len
  have hsa_getD : ∀ t (ht : t < sa.size), sa.getD t 0 = sa[t]'ht := fun t ht => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
  have hlcp_getD : ∀ t (ht : t < sa.size),
      lcp.getD t 0 = (lcpArray W sa.toList)[t]'(by rw [length_lcpArray]; simpa using ht) := by
    intro t ht
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      ← Array.getElem_toList]
    congr 1
  have hstep_lcp : ∀ r (hr : r < sa.size) (k : ℕ), 1 ≤ k → k ≤ m →
      ((k ≤ List.lcpLen (W.drop (n + 1 + (m - k))) (W.drop (sa[r]'hr))) ↔
        (sa[r]'hr = n + 1 + (m - k) ∨
          (0 < r ∧
            k ≤ List.lcpLen (W.drop (n + 1 + (m - k))) (W.drop (sa.getD (r - 1) 0)) ∧
            k ≤ lcp.getD r 0))) := by
    intro r hr k hk1 hkm
    set posP := n + 1 + (m - k)
    have hposP_lt : posP < W.length := by omega
    obtain ⟨rP, hrP_lt, hrP_eq⟩ := hsa.exists_getElem_eq hposP_lt
    have hrP_lt' : rP < sa.size := by simpa using hrP_lt
    have hrP_eq' : sa[rP]'hrP_lt' = posP := by simpa [Array.getElem_toList] using hrP_eq
    have hpos_lt : sa[r]'hr < W.length := by
      have h := hsa.getElem_lt (r := r) (by simpa using hr)
      rw [Array.getElem_toList] at h
      exact h
    constructor
    · intro hlcp
      by_cases heq : sa[r]'hr = posP
      · exact Or.inl heq
      · right
        have hlt_drop : W.drop posP < W.drop (sa[r]'hr) :=
          posP_lt_of_lcp_ge T.toList P.toList hpos_lt hk1 hkm heq hlcp
        have hrP_lt_r : rP < r := by
          rw [hsa.lt_iff_drop_lt hrP_lt (by simpa using hr)]
          rw [Array.getElem_toList, Array.getElem_toList, hrP_eq']
          exact hlt_drop
        have hrpos : 0 < r := by omega
        obtain ⟨hall_ge, _⟩ := lcpLen_suffix_interval_min hsa hrP_lt_r (by simpa using hr)
        have hlcp_r : k ≤ lcp.getD r 0 := by
          rw [hlcp_getD r hr]
          have h1 := hall_ge r (by simpa using hr) hrP_lt_r le_rfl
          rw [Array.getElem_toList, Array.getElem_toList, hrP_eq'] at h1
          exact le_trans hlcp h1
        have hprev_lcp : k ≤ List.lcpLen (W.drop posP) (W.drop (sa.getD (r - 1) 0)) := by
          rw [hsa_getD (r - 1) (by omega)]
          by_cases hprev_eq : rP = r - 1
          · subst hprev_eq
            rw [hrP_eq', List.lcpLen_self, List.length_drop, hW_len]; omega
          · have hlt1 : W.drop posP ≤ W.drop (sa[r - 1]'(by omega)) := by
              rw [← hrP_eq']
              have h1 := hsa.drop_lt_drop (r := rP) (r' := r - 1) (by omega) (by simp; omega)
              rw [Array.getElem_toList, Array.getElem_toList] at h1
              exact le_of_lt h1
            have hlt2 : W.drop (sa[r - 1]'(by omega)) ≤ W.drop (sa[r]'hr) := by
              have h2 := hsa.drop_lt_drop (r := r - 1) (r' := r) (by omega) (by simpa using hr)
              rw [Array.getElem_toList, Array.getElem_toList] at h2
              exact le_of_lt h2
            exact le_trans hlcp (List.lcpLen_le_lcpLen_of_le_of_le_left hlt1 hlt2)
        exact ⟨hrpos, hprev_lcp, hlcp_r⟩
    · rintro (heq | ⟨hrpos, hprev_lcp, hlcp_r⟩)
      · rw [heq, List.lcpLen_self, List.length_drop, hW_len]; omega
      · rw [hlcp_getD r hr, getElem_lcpArray_of_pos W sa.toList
          (by rw [length_lcpArray]; simpa using hr) hrpos] at hlcp_r
        simp only [Array.getElem_toList] at hlcp_r
        rw [hsa_getD (r - 1) (by omega)] at hprev_lcp
        rw [List.le_lcpLen_iff] at hprev_lcp hlcp_r ⊢
        exact ⟨hprev_lcp.1, hlcp_r.2.1, hprev_lcp.2.2.trans hlcp_r.2.2⟩
  intro r
  induction hrem : sa.size - r generalizing r with
  | zero =>
    intro st lsuf hr hlsz _ _ _ hprev
    have heq : r = sa.size := by omega
    subst heq
    rw [scanLSufLoop]
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hlsz, by omega, hprev⟩
  | succ rem ih =>
    intro st lsuf hr hlsz hpw hst_pos hst_zero hprev
    have hrlt : r < sa.size := by omega
    rw [scanLSufLoop]
    simp only [hrlt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    obtain ⟨hst1_pw, hst1_mem, hst1_len, hst1_cost⟩ := popAbove_spec st (lcp.getD r 0) hpw
    set st1 := (popAbove st (lcp.getD r 0)).val
    set pos := sa[r]'hrlt
    set st2 := if n + 1 ≤ pos ∧ pos < n + 1 + m then (n + 1 + m - pos) :: st1 else st1
    set lsuf2 := if pos < n then lsuf.setIfInBounds pos (st2.headD 0) else lsuf
    have hst2_mem : ∀ k, k ∈ st2 ↔
        1 ≤ k ∧ k ≤ m ∧ k ≤ List.lcpLen (W.drop (n + 1 + (m - k))) (W.drop pos) := by
      intro k
      by_cases hP : n + 1 ≤ pos ∧ pos < n + 1 + m
      · simp only [st2, hP.1, hP.2, and_self, ↓reduceIte, List.mem_cons, hst1_mem]
        constructor
        · rintro (rfl | ⟨hk_st, hk_L⟩)
          · refine ⟨by omega, by omega, ?_⟩
            have heq : n + 1 + (m - (n + 1 + m - pos)) = pos := by omega
            rw [heq, List.lcpLen_self, List.length_drop, hW_len]; omega
          · rcases Nat.eq_zero_or_pos r with rfl | hrpos
            · rw [hst_zero rfl] at hk_st; cases hk_st
            · obtain ⟨hk1, hkm, hprev_lcp⟩ := (hst_pos hrpos k).mp hk_st
              exact ⟨hk1, hkm,
                (hstep_lcp r hrlt k hk1 hkm).mpr (Or.inr ⟨hrpos, hprev_lcp, hk_L⟩)⟩
        · rintro ⟨hk1, hkm, hlcp⟩
          rcases (hstep_lcp r hrlt k hk1 hkm).mp hlcp with heq | ⟨hrpos, hprev_lcp, hk_L⟩
          · left; omega
          · right; exact ⟨(hst_pos hrpos k).mpr ⟨hk1, hkm, hprev_lcp⟩, hk_L⟩
      · simp only [st2, hP, ↓reduceIte, hst1_mem]
        constructor
        · rintro ⟨hk_st, hk_L⟩
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · rw [hst_zero rfl] at hk_st; cases hk_st
          · obtain ⟨hk1, hkm, hprev_lcp⟩ := (hst_pos hrpos k).mp hk_st
            exact ⟨hk1, hkm,
              (hstep_lcp r hrlt k hk1 hkm).mpr (Or.inr ⟨hrpos, hprev_lcp, hk_L⟩)⟩
        · rintro ⟨hk1, hkm, hlcp⟩
          rcases (hstep_lcp r hrlt k hk1 hkm).mp hlcp with heq | ⟨hrpos, hprev_lcp, hk_L⟩
          · exfalso; exact hP ⟨by omega, by omega⟩
          · exact ⟨(hst_pos hrpos k).mpr ⟨hk1, hkm, hprev_lcp⟩, hk_L⟩
    have hst2_pw : st2.Pairwise (· > ·) := by
      by_cases hP : n + 1 ≤ pos ∧ pos < n + 1 + m
      · simp only [st2, hP.1, hP.2, and_self, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun k hk => ?_, hst1_pw⟩
        have hk_st := (hst1_mem k).mp hk
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · rw [hst_zero rfl] at hk_st; cases hk_st.1
        · obtain ⟨hk1, hkm, hprev_lcp⟩ := (hst_pos hrpos k).mp hk_st.1
          have hlcp := (hstep_lcp r hrlt k hk1 hkm).mpr (Or.inr ⟨hrpos, hprev_lcp, hk_st.2⟩)
          have hne_k : k ≠ n + 1 + m - pos := by
            intro heq
            have hposP : n + 1 + (m - k) = pos := by omega
            have hlt : W.drop pos < W.drop pos := by
              have hrP := (hst_pos hrpos k).mp hk_st.1
              have hne_prev : sa.getD (r - 1) 0 ≠ pos := by
                rw [hsa_getD (r - 1) (by omega)]
                intro heq2
                have hiff := hsa.getElem_eq_getElem_iff (r := r - 1) (r' := r)
                  (by simp; omega) (by simpa using hrlt)
                simp only [Array.getElem_toList] at hiff
                have := hiff.mp heq2; omega
              have hlt1 : W.drop pos < W.drop (sa.getD (r - 1) 0) := by
                rw [← hposP]
                exact posP_lt_of_lcp_ge T.toList P.toList
                  (by
                    rw [hsa_getD (r - 1) (by omega)]
                    have hlt_w := hsa.getElem_lt (r := r - 1) (by simp; omega)
                    rw [Array.getElem_toList] at hlt_w; exact hlt_w)
                  hk1 hkm (by simp only [Array.length_toList]; omega) hprev_lcp
              have hlt2 : W.drop (sa.getD (r - 1) 0) < W.drop pos := by
                rw [hsa_getD (r - 1) (by omega)]
                have h := hsa.drop_lt_drop (r := r - 1) (r' := r) (by omega) (by simpa using hrlt)
                rw [Array.getElem_toList, Array.getElem_toList] at h; exact h
              exact lt_trans hlt1 hlt2
            exact lt_irrefl _ hlt
          have hpos_eq : pos = n + 1 + (m - (n + 1 + m - pos)) := by omega
          have hlcp' : k ≤ List.lcpLen (W.drop (n + 1 + (m - k)))
              (W.drop (n + 1 + (m - (n + 1 + m - pos)))) := by
            rw [← hpos_eq]; exact hlcp
          exact posP_len_lt_of_lcp_ge T.toList P.toList hkm
            (by simp only [Array.length_toList]; omega) hne_k hlcp'
      · simp only [st2, hP, ↓reduceIte]; exact hst1_pw
    have hst2_len : st2.length ≤ st1.length + 1 := by
      dsimp only [st2]; split_ifs <;> simp
    have hlsuf2_sz : lsuf2.size = n := by
      dsimp only [lsuf2]; split_ifs
      · rw [Array.size_setIfInBounds, hlsz]
      · exact hlsz
    have hhead_eq : pos < n →
        st2.headD 0 = longestSuffixStartingAt P.toList (T.toList.drop pos) := by
      intro hpos_n
      have hmem_suf : ∀ k, k ∈ st2 ↔
          1 ≤ k ∧ k ≤ m ∧ P.toList.drop (m - k) <+: T.toList.drop pos := by
        intro k
        rw [hst2_mem k]
        refine and_congr_right fun hk1 => and_congr_right fun hkm => ?_
        exact (suffix_P_prefix_T_iff_lcp T.toList P.toList (by simp; omega) hk1 hkm).symm
      cases hst2 : st2 with
      | nil =>
        simp only [List.headD_nil]
        symm
        apply Nat.eq_zero_of_le_zero
        by_contra hgt
        have hpos_ls : 1 ≤ longestSuffixStartingAt P.toList (T.toList.drop pos) := by omega
        have hle := longestSuffixStartingAt_le_length P.toList (T.toList.drop pos)
        have hpref := drop_longestSuffixStartingAt_isPrefix P.toList (T.toList.drop pos)
        have hmem := (hmem_suf _).mpr ⟨hpos_ls, hle, hpref⟩
        rw [hst2] at hmem; cases hmem
      | cons hd tl =>
        simp only [List.headD_cons]
        have hhd_mem : hd ∈ st2 := by rw [hst2]; exact List.mem_cons_self
        obtain ⟨hhd1, hhdm, hhd_pref⟩ := (hmem_suf hd).mp hhd_mem
        have hle1 : hd ≤ longestSuffixStartingAt P.toList (T.toList.drop pos) :=
          le_longestSuffixStartingAt hhdm hhd_pref
        have hle2 : longestSuffixStartingAt P.toList (T.toList.drop pos) ≤ hd := by
          have hls_mem : longestSuffixStartingAt P.toList (T.toList.drop pos) ∈ st2 :=
            (hmem_suf _).mpr ⟨by omega,
              longestSuffixStartingAt_le_length P.toList (T.toList.drop pos),
              drop_longestSuffixStartingAt_isPrefix P.toList (T.toList.drop pos)⟩
          rw [hst2, List.mem_cons] at hls_mem
          rcases hls_mem with heq | htl
          · omega
          · rw [hst2, List.pairwise_cons] at hst2_pw
            have := hst2_pw.1 _ htl; omega
        exact Nat.le_antisymm hle1 hle2
    have hprev' : ∀ t < r + 1, sa.getD t 0 < n →
        lsuf2.getD (sa.getD t 0) 0 =
          longestSuffixStartingAt P.toList (T.toList.drop (sa.getD t 0)) := by
      intro t ht htn
      by_cases htr : t = r
      · subst htr
        have hget : sa.getD t 0 = pos := hsa_getD t hrlt
        rw [hget] at htn ⊢
        simp only [lsuf2, htn, ↓reduceIte]
        rw [array_getD_setIfInBounds lsuf pos (st2.headD 0) 0 (by omega) pos]
        simp only [↓reduceIte]
        exact hhead_eq htn
      · have htlt : t < r := by omega
        by_cases hpos_n : pos < n
        · simp only [lsuf2, hpos_n, ↓reduceIte]
          rw [array_getD_setIfInBounds lsuf pos (st2.headD 0) 0 (by omega) _]
          have hne : pos ≠ sa.getD t 0 := by
            rw [hsa_getD t (by omega)]
            intro heq
            have hiff := hsa.getElem_eq_getElem_iff (r := r) (r' := t)
              (by simpa using hrlt) (by simp; omega)
            simp only [Array.getElem_toList] at hiff
            have := hiff.mp heq; omega
          simp only [hne, ↓reduceIte]
          exact hprev t htlt htn
        · simp only [lsuf2, hpos_n, ↓reduceIte]
          exact hprev t htlt htn
    obtain ⟨h1, h2, h3⟩ := ih (r + 1) (by omega) st2 lsuf2 (by omega) hlsuf2_sz hst2_pw
      (fun _ k => by
        simp only [Nat.add_sub_cancel, hsa_getD r hrlt]
        exact hst2_mem k)
      (fun h => by omega) hprev'
    refine ⟨h1, ?_, h3⟩
    omega

/-- Compute the array `LSuf[0..|T|)` where `LSuf[i] = longestSuffixStartingAt P (T.drop i)` in
deterministic `O((c + 1) * (|T| + |P|))` steps and `O(|T| + |P|)` space. -/
def longestSuffixesAll (T P : Array ℕ) (c : ℕ) : CostM (Array ℕ) :=
  (buildCombinedTP T P).bind fun W =>
    (buildSuffixArray W (c + 1)).bind fun sa =>
      (buildInverseSA sa).bind fun isa =>
        (buildKasaiLCP W sa isa).bind fun lcp =>
          (CostM.replicate T.size 0).bind fun lsuf0 =>
            (scanLSufLoop sa lcp T.size P.size 0 [] lsuf0).bind fun out =>
              CostM.charge 4 out

/-- Specification of `longestSuffixesAll`: exact computation of `longestSuffixStartingAt` at every
position of `T` in deterministic `O((c + 1) * (|T| + |P|))` steps. -/
theorem longestSuffixesAll_spec (T P : Array ℕ) (c : ℕ)
    (hT : ∀ i (hi : i < T.size), T[i]'hi + 2 < (max (T.size + P.size + 2) 2) ^ (c + 1))
    (hP : ∀ i (hi : i < P.size), P[i]'hi + 2 < (max (T.size + P.size + 2) 2) ^ (c + 1)) :
    let res := longestSuffixesAll T P c
    res.val.size = T.size ∧
    (∀ i < T.size, res.val.getD i 0 = longestSuffixStartingAt P.toList (T.toList.drop i)) ∧
    res.cost ≤ (14 * c + 389) * (T.size + P.size + 2) + 12 * c + 10032 := by
  unfold longestSuffixesAll
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge,
    CostM.val_replicate, CostM.cost_replicate]
  obtain ⟨hW_list, hW_sz, hW_cost⟩ := buildCombinedTP_spec T P
  set W := (buildCombinedTP T P).val
  have hW_bound : ∀ i (hi : i < W.size), W[i]'hi < (max W.size 2) ^ (c + 1) := by
    intro i hi
    have hpow_pos : 2 ≤ (max W.size 2) ^ (c + 1) := by
      have h2 : 2 ≤ max W.size 2 := le_max_right _ _
      exact le_trans h2 (Nat.le_self_pow (by omega) _)
    have hget : W[i]'hi = (combinedTPList T.toList P.toList)[i]'(by
        rw [← hW_list]; simpa using hi) := by
      rw [← Array.getElem_toList]; congr 1
    rw [hget]
    exact combinedTPList_getElem_lt_bound T.toList P.toList ((max W.size 2) ^ (c + 1)) hpow_pos
      (fun j hj => by simpa [hW_sz, Array.getElem_toList] using hT j hj)
      (fun j hj => by simpa [hW_sz, Array.getElem_toList] using hP j hj)
      (by rw [← hW_list]; simpa using hi)
  obtain ⟨hsa, _, hsa_sz, hsa_cost⟩ := buildSuffixArray_spec W (c + 1) hW_bound
  set sa := (buildSuffixArray W (c + 1)).val
  obtain ⟨hisa_sz, hisa_cost, hisa_sa, hsa_isa⟩ := buildInverseSA_spec hsa
  set isa := (buildInverseSA sa).val
  rw [hsa_sz] at hisa_sz hisa_cost hisa_sa hsa_isa
  obtain ⟨hlcp_sz, hlcp_list, hlcp_cost⟩ :=
    buildKasaiLCP_spec W sa isa hsa hisa_sz hisa_sa hsa_isa
  set lcp := (buildKasaiLCP W sa isa).val
  have hsa' : IsSuffixArray (combinedTPList T.toList P.toList) sa.toList := by rwa [← hW_list]
  have hlcp_list' : lcp.toList = lcpArray (combinedTPList T.toList P.toList) sa.toList := by
    rwa [← hW_list]
  obtain ⟨hscan_sz, hscan_cost, hscan_val⟩ :=
    scanLSufLoop_spec T P sa lcp hsa' (by omega) hlcp_list' 0 [] (Array.replicate T.size 0)
      (Nat.zero_le _) Array.size_replicate List.Pairwise.nil
      (fun h => by omega) (fun _ => rfl) (fun _ h => by omega)
  simp only [Nat.sub_zero, List.length_nil] at hscan_cost
  refine ⟨hscan_sz, fun i hi => ?_, ?_⟩
  · have hiW : i < W.size := by omega
    obtain ⟨hr_lt, hsar⟩ := hsa_isa i hiW
    have h1 := hscan_val (isa.getD i 0) (by omega) (by rw [hsar]; exact hi)
    rwa [hsar] at h1
  · have hmul : (14 * (c + 1) + 347) * W.size =
        (14 * c + 361) * (T.size + P.size + 2) := by
      rw [hW_sz, show 14 * (c + 1) + 347 = 14 * c + 361 by omega]
    have hmul2 : (14 * c + 389) * (T.size + P.size + 2) =
        (14 * c + 361) * (T.size + P.size + 2) + 28 * (T.size + P.size + 2) := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    rw [hmul] at hsa_cost
    change (buildCombinedTP T P).cost +
      ((buildSuffixArray W (c + 1)).cost +
        ((buildInverseSA sa).cost +
          ((buildKasaiLCP W sa isa).cost +
            ((T.size + 1) + ((scanLSufLoop sa lcp T.size P.size 0 []
              (Array.replicate T.size 0)).cost + 4))))) ≤ _
    omega

/-- Reverse an array in deterministic `O(arr.size)` steps. -/
def reverseArrayCost {α : Type*} [Inhabited α] (arr : Array α) : CostM (Array α) :=
  go arr arr.size #[]
where
  go (a : Array α) (rem : ℕ) (acc : Array α) : CostM (Array α) :=
    match rem with
    | 0 => CostM.charge 1 acc
    | r + 1 => (go a r (acc.push (a.getD r default))).bind fun out => CostM.charge 2 out

private theorem reverseArrayCost_go_spec {α : Type*} [Inhabited α] (arr : Array α) :
    ∀ rem acc, rem ≤ arr.size →
      let res := reverseArrayCost.go arr rem acc
      res.val.toList = acc.toList ++ (arr.toList.take rem).reverse ∧
      res.cost ≤ 2 * rem + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro acc _
    simp [reverseArrayCost.go]
  | succ r ih =>
    intro acc hr
    simp only [reverseArrayCost.go, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    obtain ⟨hv, hc⟩ := ih (acc.push (arr.getD r default)) (by omega)
    refine ⟨?_, by omega⟩
    have htake : arr.toList.take (r + 1) = arr.toList.take r ++ [arr.getD r default] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some]
      congr 1
      rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hv, htake, List.reverse_append, List.reverse_singleton, Array.toList_push,
      List.append_assoc, List.singleton_append]

theorem reverseArrayCost_spec {α : Type*} [Inhabited α] (arr : Array α) :
    let res := reverseArrayCost arr
    res.val.toList = arr.toList.reverse ∧
    res.val.size = arr.size ∧
    res.cost ≤ 2 * arr.size + 1 := by
  unfold reverseArrayCost
  obtain ⟨hv, hc⟩ := reverseArrayCost_go_spec arr arr.size #[] le_rfl
  simp only [List.nil_append,
    List.take_of_length_le (show arr.toList.length ≤ arr.size by simp)] at hv
  refine ⟨hv, ?_, hc⟩
  have := congrArg List.length hv
  simpa using this

/-- Compute the array `LPref[0..|T|)` where `LPref[i] = longestPrefixEndingAt P (T.take (i + 1))`
by running `longestSuffixesAll` on `T.reverse` and `P.reverse`, in deterministic
`O((c + 1) * (|T| + |P|))` steps. -/
def longestPrefixesAll (T P : Array ℕ) (c : ℕ) : CostM (Array ℕ) :=
  (reverseArrayCost T).bind fun Trev =>
    (reverseArrayCost P).bind fun Prev =>
      (longestSuffixesAll Trev Prev c).bind fun lsufRev =>
        (reverseArrayCost lsufRev).bind fun lpref =>
          CostM.charge 2 lpref

/-- Exact specification of `longestPrefixesAll`:
`LPref[i] = longestPrefixEndingAt P (T.take (i + 1))` for all `i < T.size`, in deterministic
`O((c + 1) * (|T| + |P|))` steps. -/
theorem longestPrefixesAll_spec (T P : Array ℕ) (c : ℕ)
    (hT : ∀ i (hi : i < T.size), T[i]'hi + 2 < (max (T.size + P.size + 2) 2) ^ (c + 1))
    (hP : ∀ i (hi : i < P.size), P[i]'hi + 2 < (max (T.size + P.size + 2) 2) ^ (c + 1)) :
    let res := longestPrefixesAll T P c
    res.val.size = T.size ∧
    (∀ i < T.size, res.val.getD i 0 = longestPrefixEndingAt P.toList (T.toList.take (i + 1))) ∧
    res.cost ≤ (14 * c + 395) * (T.size + P.size + 2) + 12 * c + 10037 := by
  unfold longestPrefixesAll
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
  obtain ⟨hTr_list, hTr_sz, hTr_cost⟩ := reverseArrayCost_spec T
  set Trev := (reverseArrayCost T).val
  obtain ⟨hPr_list, hPr_sz, hPr_cost⟩ := reverseArrayCost_spec P
  set Prev := (reverseArrayCost P).val
  have hTr_bound : ∀ i (hi : i < Trev.size),
      Trev[i]'hi + 2 < (max (Trev.size + Prev.size + 2) 2) ^ (c + 1) := by
    intro i hi
    have h1 : Trev[i]'hi = T[T.size - 1 - i]'(by omega) :=
      calc Trev[i]'hi
        _ = Trev.toList[i]'(by simpa using hi) := by simp [Array.getElem_toList]
        _ = T.toList.reverse[i]'(by simp [hTr_sz] at hi ⊢; omega) := by congr 1
        _ = T.toList[T.toList.length - 1 - i]'(by simp; omega) := List.getElem_reverse _
        _ = T[T.size - 1 - i]'(by omega) := by simp [Array.getElem_toList]
    rw [h1, hTr_sz, hPr_sz]; exact hT (T.size - 1 - i) (by omega)
  have hPr_bound : ∀ i (hi : i < Prev.size),
      Prev[i]'hi + 2 < (max (Trev.size + Prev.size + 2) 2) ^ (c + 1) := by
    intro i hi
    have h1 : Prev[i]'hi = P[P.size - 1 - i]'(by omega) :=
      calc Prev[i]'hi
        _ = Prev.toList[i]'(by simpa using hi) := by simp [Array.getElem_toList]
        _ = P.toList.reverse[i]'(by simp [hPr_sz] at hi ⊢; omega) := by congr 1
        _ = P.toList[P.toList.length - 1 - i]'(by simp; omega) := List.getElem_reverse _
        _ = P[P.size - 1 - i]'(by omega) := by simp [Array.getElem_toList]
    rw [h1, hTr_sz, hPr_sz]; exact hP (P.size - 1 - i) (by omega)
  obtain ⟨hls_sz, hls_val, hls_cost⟩ := longestSuffixesAll_spec Trev Prev c hTr_bound hPr_bound
  set lsufRev := (longestSuffixesAll Trev Prev c).val
  obtain ⟨hlp_list, hlp_sz, hlp_cost⟩ := reverseArrayCost_spec lsufRev
  refine ⟨by omega, fun i hi => ?_, ?_⟩
  · have hget : (reverseArrayCost lsufRev).val.getD i 0 = lsufRev.getD (T.size - 1 - i) 0 := by
      have hi1 : i < (reverseArrayCost lsufRev).val.size := by omega
      have hi2 : T.size - 1 - i < lsufRev.size := by omega
      calc (reverseArrayCost lsufRev).val.getD i 0
        _ = (reverseArrayCost lsufRev).val[i]'hi1 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1, Option.getD_some]
        _ = (reverseArrayCost lsufRev).val.toList[i]'(by simpa using hi1) := by
            simp [Array.getElem_toList]
        _ = lsufRev.toList.reverse[i]'(by rw [← hlp_list]; simpa using hi1) := by congr 1
        _ = lsufRev.toList[lsufRev.toList.length - 1 - i]'(by simp; omega) :=
            List.getElem_reverse _
        _ = lsufRev[T.size - 1 - i]'hi2 := by
            rw [Array.getElem_toList]; congr 1; simp [hls_sz, hTr_sz]
        _ = lsufRev.getD (T.size - 1 - i) 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi2, Option.getD_some]
    rw [hget, hls_val (T.size - 1 - i) (by omega), hTr_list, hPr_list,
      longestSuffixStartingAt_eq_reverse]
    rw [List.reverse_reverse, List.reverse_drop, List.reverse_reverse, List.length_reverse]
    congr 2; simp; omega
  · rw [hTr_sz, hPr_sz] at hls_cost
    have hmul : (14 * c + 395) * (T.size + P.size + 2) =
        (14 * c + 389) * (T.size + P.size + 2) + 6 * (T.size + P.size + 2) := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    change (reverseArrayCost T).cost +
      ((reverseArrayCost P).cost +
        ((longestSuffixesAll Trev Prev c).cost +
          ((reverseArrayCost lsufRev).cost + 2))) ≤ _
    omega

/-! ## Observations 1 & 2 (`obs:del` and `obs:ins`, `main.tex:371–395`) -/

/-- A marked locus of depth `k` in `ST(T # P)` (representing the suffix `P[m - k .. m)` of `P`)
is an ancestor of the leaf for `T[q .. n)` iff `P[m - k .. m)` is a prefix of `T[q .. n)`. -/
@[expose] def IsMarkedAncestor (T P : List ℕ) (q k : ℕ) : Prop :=
  k ≤ P.length ∧ P.drop (P.length - k) <+: T.drop q

/-- Depth `d` is the deepest marked ancestor of leaf `T[q .. n)` in `ST(T # P)`. -/
@[expose] def IsDeepestMarkedAncestor (T P : List ℕ) (q d : ℕ) : Prop :=
  IsMarkedAncestor T P q d ∧ ∀ k, IsMarkedAncestor T P q k → k ≤ d

/-- **Observation 1 (`obs:del`, `main.tex:371–374`)**: for a deletion of `T[p]` (`0 ≤ p < |T|`),
the deepest marked ancestor of the leaf representing `T[p+1..n)` in `ST(T # P)` spells the
longest suffix of `P` starting at position `p + 1` of `T` (equivalently, position `p` of the
edited text `T' = T[0..p) ++ T[p+1..n)`). -/
theorem obs_del (T P : List ℕ) (p : ℕ) :
    IsDeepestMarkedAncestor T P (p + 1) (longestSuffixStartingAt P (T.drop (p + 1))) ∧
    ∀ d, IsDeepestMarkedAncestor T P (p + 1) d →
      d = longestSuffixStartingAt P (T.drop (p + 1)) := by
  have hdeep : IsDeepestMarkedAncestor T P (p + 1) (longestSuffixStartingAt P (T.drop (p + 1))) :=
    ⟨⟨longestSuffixStartingAt_le_length P (T.drop (p + 1)),
      drop_longestSuffixStartingAt_isPrefix P (T.drop (p + 1))⟩,
      fun k ⟨hkm, hpref⟩ => le_longestSuffixStartingAt hkm hpref⟩
  refine ⟨hdeep, fun d ⟨⟨hdm, hdpref⟩, hmax⟩ => ?_⟩
  exact Nat.le_antisymm (le_longestSuffixStartingAt hdm hdpref) (hmax _ hdeep.1)

/-- **Counterexample to the literal wording of Observation 2 (`obs:ins`, `main.tex:392–395`)**:
taking `T = "anana" = [0, 1, 0, 1, 0]`, `P = "banana" = [2, 0, 1, 0, 1, 0]`, insertion of
`c = 'n' = 1` before `T[0..5)` (`q = 0`):
* the deepest marked ancestor of `T[0..5)` in `ST(T # P)` has depth `5` (`"anana" = P[1..6)`),
  whose preceding letter in `P` is `P[0] = 2 ≠ 1 = c`;
* yet the longest suffix of `P` starting at position `0` of `c :: T = "nanana"` has length `4`
  (`"nana" = P[2..6)`), coming from the *strictly shallower* marked ancestor `"ana"` (depth `3`). -/
theorem obs_ins_literal_counterexample :
    let T : List ℕ := [0, 1, 0, 1, 0]
    let P : List ℕ := [2, 0, 1, 0, 1, 0]
    let c : ℕ := 1
    let dMax := longestSuffixStartingAt P (T.drop 0)
    IsDeepestMarkedAncestor T P 0 dMax ∧
    dMax = 5 ∧
    P.getD (P.length - 1 - dMax) 99 ≠ c ∧
    longestSuffixStartingAt P (c :: T) = 4 ∧
    IsMarkedAncestor T P 0 3 ∧
    P.getD (P.length - 1 - 3) 99 = c := by
  refine ⟨?_, by decide, by decide, by decide, ⟨by decide, ⟨[1, 0], rfl⟩⟩, by decide⟩
  exact ⟨⟨longestSuffixStartingAt_le_length _ _, drop_longestSuffixStartingAt_isPrefix _ _⟩,
    fun k ⟨hk, hp⟩ => le_longestSuffixStartingAt hk hp⟩

/-- `c`-compatible marked ancestor of leaf `T[q..n)` in `ST(T # P)`: a marked ancestor of depth
`k < |P|` whose preceding letter in `P` equals `c`, so prepending `c` yields the suffix
`P[|P| - (k + 1) .. |P|)` of length `k + 1`. -/
@[expose] def IsCompatMarkedAncestor (T P : List ℕ) (c q k : ℕ) : Prop :=
  ∃ hk : k < P.length, P[P.length - 1 - k]'(by omega) = c ∧ P.drop (P.length - k) <+: T.drop q

/-- **Repaired Observation 2 (`obs:ins`, `main.tex:392–395`)**: when inserting letter `c` before
`T[q..n)`, the longest suffix of `P` starting at `c` in `c :: T[q..n)` has length `k + 1` where
`k` is the maximum depth of a *`c`-compatible* marked ancestor of leaf `T[q..n)` in `ST(T # P)`
(and `0` if no `c`-compatible marked ancestor exists). -/
theorem obs_ins_repaired (T P : List ℕ) (c q : ℕ) :
    (∀ k, IsCompatMarkedAncestor T P c q k ↔
      k + 1 ≤ P.length ∧ P.drop (P.length - (k + 1)) <+: c :: T.drop q) ∧
    (longestSuffixStartingAt P (c :: T.drop q) = 0 ↔
      ∀ k, ¬IsCompatMarkedAncestor T P c q k) ∧
    (∀ d, (IsCompatMarkedAncestor T P c q d ∧
        ∀ k, IsCompatMarkedAncestor T P c q k → k ≤ d) →
      longestSuffixStartingAt P (c :: T.drop q) = d + 1) := by
  have hiff : ∀ k, IsCompatMarkedAncestor T P c q k ↔
      k + 1 ≤ P.length ∧ P.drop (P.length - (k + 1)) <+: c :: T.drop q := by
    intro k
    unfold IsCompatMarkedAncestor
    constructor
    · rintro ⟨hk, hch, hpref⟩
      refine ⟨by omega, ?_⟩
      have hdrop : P.drop (P.length - (k + 1)) =
          P[P.length - 1 - k]'(by omega) :: P.drop (P.length - k) := by
        have e1 : P.length - (k + 1) = P.length - 1 - k := by omega
        have e2 : P.length - 1 - k + 1 = P.length - k := by omega
        rw [e1, ← List.cons_getElem_drop_succ (h := by omega), e2]
      rw [hdrop, hch]
      exact List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
    · rintro ⟨hk1, hpref⟩
      have hdrop : P.drop (P.length - (k + 1)) =
          P[P.length - 1 - k]'(by omega) :: P.drop (P.length - k) := by
        have e1 : P.length - (k + 1) = P.length - 1 - k := by omega
        have e2 : P.length - 1 - k + 1 = P.length - k := by omega
        rw [e1, ← List.cons_getElem_drop_succ (h := by omega), e2]
      rw [hdrop, List.cons_prefix_cons] at hpref
      exact ⟨by omega, hpref.1, hpref.2⟩
  refine ⟨hiff, ?_, ?_⟩
  · constructor
    · intro h0 k hk
      obtain ⟨hk1, hpref⟩ := (hiff k).mp hk
      have := le_longestSuffixStartingAt hk1 hpref
      omega
    · intro hnone
      by_contra hne
      have hpos : 1 ≤ longestSuffixStartingAt P (c :: T.drop q) := by omega
      set k := longestSuffixStartingAt P (c :: T.drop q) - 1
      have hk_eq : k + 1 = longestSuffixStartingAt P (c :: T.drop q) := by omega
      have hle := longestSuffixStartingAt_le_length P (c :: T.drop q)
      have hpref := drop_longestSuffixStartingAt_isPrefix P (c :: T.drop q)
      have hcompat : IsCompatMarkedAncestor T P c q k :=
        (hiff k).mpr ⟨by omega, by rwa [hk_eq]⟩
      exact hnone k hcompat
  · intro d ⟨hd, hmax⟩
    obtain ⟨hd1, hdpref⟩ := (hiff d).mp hd
    have hle1 : d + 1 ≤ longestSuffixStartingAt P (c :: T.drop q) :=
      le_longestSuffixStartingAt hd1 hdpref
    have hle2 : longestSuffixStartingAt P (c :: T.drop q) ≤ d + 1 := by
      set k := longestSuffixStartingAt P (c :: T.drop q) - 1
      have hk_eq : k + 1 = longestSuffixStartingAt P (c :: T.drop q) := by omega
      have hle := longestSuffixStartingAt_le_length P (c :: T.drop q)
      have hpref := drop_longestSuffixStartingAt_isPrefix P (c :: T.drop q)
      have hcompat : IsCompatMarkedAncestor T P c q k :=
        (hiff k).mpr ⟨by omega, by rwa [hk_eq]⟩
      have := hmax k hcompat
      omega
    exact Nat.le_antisymm hle2 hle1

end Papers.arxiv_2508_05124
