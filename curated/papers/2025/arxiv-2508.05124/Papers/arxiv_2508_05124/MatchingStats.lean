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

public import Papers.arxiv_2508_05124.SuffixTree

/-!
# Worst-Case `O(m)` Matching Statistics on `SuffixTree`

Spells an arbitrary online pattern `P` of length `m` in `ST(T')` using suffix links and skip/count
(Section 3.2 of `arXiv:2508.05124`, Gusfield 1997) in worst-case `O(m)` (`≤ 67 * m + 2`)
deterministic RAM steps, producing for every suffix `P[i..m)` its exact suffix-array occurrence
interval `Option (ℕ × ℕ)` in `SA(T)`.

## Main definitions

* `shift1Char`: `O(1)` lookup of the `k`-th shifted letter of `shift1Sent T`.
* `matchingStats`: worst-case `O(m)` matching-statistics algorithm on a `SuffixTree`.

## Main results

* `matchingStats_spec`: for every `i < P.size`, `(matchingStats st P).val[i]` is `some (lo, hi)`
  iff `P[i..m)` occurs in `T`, with `lo ≤ hi < T.size` and
  `∀ r < T.size, P.toList.drop i <+: T.toList.drop (st.sa.getD r 0) ↔ lo ≤ r ∧ r ≤ hi`, running in
  `≤ 67 * P.size + 2` worst-case deterministic steps.
-/

public section

namespace Papers.arxiv_2508_05124

/-! ## `O(1)` Character Access & Matching-Statistics Algorithm -/

/-- `O(1)` access to the `k`-th letter of `shift1Sent T`: `T[k] + 1` for `k < T.size`, else `0`. -/
@[expose] def shift1Char (T : Array ℕ) (k : ℕ) : ℕ :=
  if h : k < T.size then T[k]'h + 1 else 0

theorem shift1Char_eq_getD (T : Array ℕ) (k : ℕ) :
    shift1Char T k = (shift1Sent T).getD k 0 := by
  unfold shift1Char
  by_cases hk : k < T.size
  · simp only [hk, ↓reduceDIte]
    rw [stArray_getD_eq_getElem (shift1Sent T) (by rw [shift1Sent_size]; omega),
      shift1Sent_getElem_lt T hk]
  · simp only [hk, ↓reduceDIte]
    by_cases hke : k = T.size
    · subst hke
      rw [stArray_getD_eq_getElem (shift1Sent T) (by rw [shift1Sent_size]; omega),
        shift1Sent_getElem_end T]
    · rw [Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_none (by rw [shift1Sent_size]; omega), Option.getD_none]

private def extendMatch (st : SuffixTree) (P : Array ℕ) (i u d : ℕ) : CostM (ℕ × ℕ) :=
  if hid : i + d < P.size then
    let nd := st.nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩
    if d = nd.strDepth then
      (st.goEdge u (P[i + d]'hid + 1)).bind fun res =>
        match res with
        | none => CostM.charge 2 (u, d)
        | some v =>
          let ch := st.nodes.getD v ⟨0, 0, 0, 0, 0, 0⟩
          if ch.strDepth = d + 1 then
            (extendMatch st P i v (d + 1)).bind fun out => CostM.charge 4 out
          else
            (extendMatch st P i u (d + 1)).bind fun out => CostM.charge 4 out
    else
      let c0 := P.getD (i + nd.strDepth) 0 + 1
      (st.goEdge u c0).bind fun res =>
        match res with
        | none => CostM.charge 2 (u, d)
        | some v =>
          let ch := st.nodes.getD v ⟨0, 0, 0, 0, 0, 0⟩
          let tc := shift1Char st.text (ch.repPos + d)
          if tc = P[i + d]'hid + 1 then
            if ch.strDepth = d + 1 then
              (extendMatch st P i v (d + 1)).bind fun out => CostM.charge 6 out
            else
              (extendMatch st P i u (d + 1)).bind fun out => CostM.charge 6 out
          else
            CostM.charge 4 (u, d)
  else
    CostM.charge 1 (u, d)
termination_by P.size - (i + d)

private def skipCount (st : SuffixTree) (P : Array ℕ) (i target u : ℕ) : CostM ℕ :=
  let nd := st.nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩
  if nd.strDepth < target then
    let c0 := P.getD (i + nd.strDepth) 0 + 1
    (st.goEdge u c0).bind fun res =>
      match res with
      | none => CostM.charge 2 u
      | some v =>
        let ch := st.nodes.getD v ⟨0, 0, 0, 0, 0, 0⟩
        if nd.strDepth < ch.strDepth ∧ ch.strDepth ≤ target then
          (skipCount st P i target v).bind fun out => CostM.charge 4 out
        else
          CostM.charge 3 u
  else
    CostM.charge 1 u
termination_by target - (st.nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).strDepth
decreasing_by
  simp only [nd, ch] at *
  omega

private def matchingStatsLoop (st : SuffixTree) (P : Array ℕ) (i u d : ℕ)
    (out : Array (Option (ℕ × ℕ))) : CostM (Array (Option (ℕ × ℕ))) :=
  if i < P.size then
    (extendMatch st P i u d).bind fun (u1, d1) =>
      let nd1 := st.nodes.getD u1 ⟨0, 0, 0, 0, 0, 0⟩
      let ivM : CostM (Option (ℕ × ℕ)) :=
        if i + d1 = P.size then
          if d1 = nd1.strDepth then
            CostM.charge 3 (some (nd1.saLo - 1, nd1.saHi - 1))
          else
            (st.goEdge u1 (P.getD (i + nd1.strDepth) 0 + 1)).bind fun res =>
              match res with
              | some v =>
                let ch := st.nodes.getD v ⟨0, 0, 0, 0, 0, 0⟩
                CostM.charge 4 (some (ch.saLo - 1, ch.saHi - 1))
              | none => CostM.charge 2 none
        else
          CostM.charge 2 none
      ivM.bind fun iv =>
        if d1 = 0 then
          (matchingStatsLoop st P (i + 1) 0 0 (out.push iv)).bind fun ans => CostM.charge 3 ans
        else
          let sl := nd1.slink
          (skipCount st P (i + 1) (d1 - 1) sl).bind fun u2 =>
            (matchingStatsLoop st P (i + 1) u2 (d1 - 1) (out.push iv)).bind fun ans =>
              CostM.charge 4 ans
  else
    CostM.charge 1 out
termination_by P.size - i

/-- Compute for every suffix `P[i..m)` its exact occurrence interval `Option (ℕ × ℕ)` in `SA(T)`
using suffix links and skip/count in worst-case `O(m)` deterministic steps. -/
def matchingStats (st : SuffixTree) (P : Array ℕ) : CostM (Array (Option (ℕ × ℕ))) :=
  matchingStatsLoop st P 0 0 0 #[]

/-! ## Correctness & `O(m)` Worst-Case Step Bound -/

/-- Matching-statistics locus invariant for state `(i, u, d)`. -/
private structure MSStateInv (st : SuffixTree) (T : Array ℕ) (P : Array ℕ)
    (i u d : ℕ) : Prop where
  u_lt : u < st.nodes.size
  u_internal : u = 0 ∨ (st.nodes[u]'u_lt).saLo < (st.nodes[u]'u_lt).saHi
  dep_le : (st.nodes[u]'u_lt).strDepth ≤ d
  end_le : i + d ≤ P.size
  str_eq : nodeStr T (st.nodes[u]'u_lt) =
    ((P.toList.drop i).take (st.nodes[u]'u_lt).strDepth).map (· + 1)
  occurs : ∃ r ≤ T.size,
    ((P.toList.drop i).take d).map (· + 1) <+:
      (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0)
  strict_edge : (st.nodes[u]'u_lt).strDepth < d →
    ∀ v, (st.goEdge u (P.getD (i + (st.nodes[u]'u_lt).strDepth) 0 + 1)).val = some v →
      ∃ hv : v < st.nodes.size, d < (st.nodes[v]'hv).strDepth

private theorem take_succ_map_shift {P : Array ℕ} {i k : ℕ} (hik : i + k < P.size) :
    ((P.toList.drop i).take (k + 1)).map (· + 1) =
      ((P.toList.drop i).take k).map (· + 1) ++ [P[i + k]'hik + 1] := by
  rw [List.take_succ_eq_append_getElem (by rw [List.length_drop, Array.length_toList]; omega),
    List.map_append, List.map_singleton, List.getElem_drop, Array.getElem_toList]

private theorem node_internal_of_last_pos {st : SuffixTree} {T : Array ℕ} {σ : ℕ}
    (hval : st.Valid T σ) {v : ℕ} (hv : v < st.nodes.size)
    (hne0 : v ≠ 0) {s : List ℕ} (hpre : nodeStr T (st.nodes[v]'hv) <+: s.map (· + 1)) :
    (st.nodes[v]'hv).saLo < (st.nodes[v]'hv).saHi := by
  have hnd := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv
  rcases lt_or_eq_of_le hnd.1 with hlt | heq
  · exact hlt
  · exfalso
    have hend := hnd.2.2.2.2.1 hne0 heq
    have hpos : 0 < (st.nodes[v]'hv).strDepth := by
      by_contra h0
      have hd0 : (st.nodes[v]'hv).strDepth = 0 := by omega
      have hrt := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hr0 : (st.nodes[v]'hv).repPos = T.size + 1 := by omega
      omega
    have hlen : (nodeStr T (st.nodes[v]'hv)).length = (st.nodes[v]'hv).strDepth := by
      simp only [nodeStr_eq_take_drop]; rw [List.length_take, List.length_drop, shift1Sent_toList]
      simp only [List.length_append, List.length_map, Array.length_toList, List.length_singleton]
      omega
    have hlast_zero :
        (nodeStr T (st.nodes[v]'hv))[(st.nodes[v]'hv).strDepth - 1]'(by omega) = 0 := by
      simp only [nodeStr_eq_take_drop]
      rw [List.getElem_take, List.getElem_drop, Array.getElem_toList]
      have hidx : (st.nodes[v]'hv).repPos + ((st.nodes[v]'hv).strDepth - 1) = T.size := by omega
      simp only [hidx, shift1Sent_getElem_end]
    obtain ⟨rest, hrest⟩ := hpre
    have hmem : 0 ∈ s.map (· + 1) := by
      rw [← hrest, List.mem_append]; left
      rw [← hlast_zero]; exact List.getElem_mem _
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
    omega

private theorem edge_interval_of_strict {st : SuffixTree} {T : Array ℕ} {σ : ℕ}
    (hval : st.Valid T σ) {P : Array ℕ} {i u d : ℕ}
    (hinv : MSStateInv st T P i u d)
    (hlt : (st.nodes[u]'hinv.u_lt).strDepth < d) :
    let du := (st.nodes[u]'hinv.u_lt).strDepth
    let c0 := P.getD (i + du) 0 + 1
    ∃ v, (st.goEdge u c0).val = some v ∧
      ∃ hv : v < st.nodes.size,
        d < (st.nodes[v]'hv).strDepth ∧
        ((P.toList.drop i).take d).map (· + 1) <+: nodeStr T (st.nodes[v]'hv) ∧
        ∀ r ≤ T.size,
          ((P.toList.drop i).take d).map (· + 1) <+:
            (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0) ↔
            (st.nodes[v]'hv).saLo ≤ r ∧ r ≤ (st.nodes[v]'hv).saHi := by
  set du := (st.nodes[u]'hinv.u_lt).strDepth
  set c0 := P.getD (i + du) 0 + 1
  have hidu : i + du < P.size := by have := hinv.end_le; omega
  have hc0_eq : c0 = P[i + du]'hidu + 1 := by
    dsimp only [c0]; rw [stArray_getD_eq_getElem P hidu]
  have hpre_u1 : nodeStr T (st.nodes[u]'hinv.u_lt) ++ [c0] <+:
      ((P.toList.drop i).take d).map (· + 1) := by
    rw [hinv.str_eq, hc0_eq, ← take_succ_map_shift hidu]
    have hmin : min (du + 1) d = du + 1 := Nat.min_eq_left (by omega)
    rw [← hmin, ← List.take_take]
    exact (List.take_prefix _ _).map _
  have hedge := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hinv.u_lt c0
  cases hgo : (st.goEdge u c0).val with
  | none =>
    rw [hgo] at hedge
    obtain ⟨r, hr, hocc⟩ := hinv.occurs
    exact False.elim (hedge r hr (hpre_u1.trans hocc))
  | some v =>
    rw [hgo] at hedge
    obtain ⟨hv, hdu_lt, hpre_ch, hiff_ch⟩ := hedge
    obtain ⟨_, hd_lt⟩ := hinv.strict_edge hlt v hgo
    obtain ⟨r0, hr0, hocc0⟩ := hinv.occurs
    have hr0_in := (hiff_ch r0 hr0).mp (hpre_u1.trans hocc0)
    have hch_occ := (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).2.2.2.2.2 r0 hr0 |>.mpr hr0_in
    have hlen_d : (((P.toList.drop i).take d).map (· + 1)).length = d := by
      rw [List.length_map, List.length_take, List.length_drop, Array.length_toList]
      have := hinv.end_le; omega
    have hlen_ch : (nodeStr T (st.nodes[v]'hv)).length = (st.nodes[v]'hv).strDepth := by
      simp only [nodeStr_eq_take_drop]; rw [List.length_take, List.length_drop, shift1Sent_toList]
      have := (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).2.2.2.1
      simp only [List.length_append, List.length_map, Array.length_toList, List.length_singleton]
      omega
    have hpre_d_ch : ((P.toList.drop i).take d).map (· + 1) <+: nodeStr T (st.nodes[v]'hv) := by
      obtain ⟨r1, hr1⟩ := hocc0
      obtain ⟨r2, hr2⟩ := hch_occ
      have htake1 : ((shift1Sent T).toList.drop ((shift1SA T st.sa).getD r0 0)).take d =
          ((P.toList.drop i).take d).map (· + 1) := by
        rw [← hr1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have htake2 : ((shift1Sent T).toList.drop ((shift1SA T st.sa).getD r0 0)).take d =
          (nodeStr T (st.nodes[v]'hv)).take d := by
        rw [← hr2, List.take_append_of_le_length (by omega)]
      rw [← htake1, htake2]
      exact List.take_prefix _ _
    refine ⟨v, hgo, hv, hd_lt, hpre_d_ch, fun r hr =>
      ⟨fun hp => (hiff_ch r hr).mp (hpre_u1.trans hp),
      fun hin => hpre_d_ch.trans
        ((hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).2.2.2.2.2 r hr |>.mpr hin)⟩⟩

private theorem extendMatch_spec {st : SuffixTree} {T : Array ℕ} {σ : ℕ}
    (hval : st.Valid T σ) (P : Array ℕ) (i : ℕ) :
    ∀ rem u d, P.size - (i + d) = rem → (hinv : MSStateInv st T P i u d) →
      let res := extendMatch st P i u d
      let u1 := res.val.1
      let d1 := res.val.2
      ∃ (hinv1 : MSStateInv st T P i u1 d1),
        d ≤ d1 ∧
        (st.nodes[u]'hinv.u_lt).strDepth ≤ (st.nodes[u1]'hinv1.u_lt).strDepth ∧
        res.cost ≤ 14 * (d1 - d) + 12 ∧
        (i + d1 < P.size →
          ∀ r ≤ T.size,
            ¬(((P.toList.drop i).take (d1 + 1)).map (· + 1) <+:
              (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0))) := by
  intro rem
  induction rem with
  | zero =>
    intro u d hrem hinv
    have hnot : ¬ i + d < P.size := by omega
    have hbody : extendMatch st P i u d = CostM.charge 1 (u, d) := by
      rw [extendMatch]; simp only [hnot, ↓reduceDIte]
    dsimp only; rw [hbody]; simp only [CostM.val_charge, CostM.cost_charge]
    exact ⟨hinv, le_rfl, le_rfl, by omega, fun h => absurd h hnot⟩
  | succ rem ih =>
    intro u d hrem hinv
    have hid : i + d < P.size := by omega
    suffices ∀ res, res = extendMatch st P i u d →
        ∃ (hinv1 : MSStateInv st T P i res.val.1 res.val.2),
          d ≤ res.val.2 ∧
          (st.nodes[u]'hinv.u_lt).strDepth ≤ (st.nodes[res.val.1]'hinv1.u_lt).strDepth ∧
          res.cost ≤ 14 * (res.val.2 - d) + 12 ∧
          (i + res.val.2 < P.size →
            ∀ r ≤ T.size,
              ¬(((P.toList.drop i).take (res.val.2 + 1)).map (· + 1) <+:
                (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0))) by
      exact this _ rfl
    intro res hres
    have hnd_get : st.nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩ = st.nodes[u]'hinv.u_lt :=
      stArray_getD_eq_getElem st.nodes hinv.u_lt ⟨0, 0, 0, 0, 0, 0⟩
    by_cases hdeq : d = (st.nodes[u]'hinv.u_lt).strDepth
    · set c := P[i + d]'hid + 1
      have hgo_cost := st.goEdge_cost_le u c
      have hedge := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hinv.u_lt c
      have hbody : extendMatch st P i u d =
          (st.goEdge u c).bind fun r =>
            match r with
            | none => CostM.charge 2 (u, d)
            | some v =>
              let ch := st.nodes.getD v ⟨0, 0, 0, 0, 0, 0⟩
              if ch.strDepth = d + 1 then
                (extendMatch st P i v (d + 1)).bind fun out => CostM.charge 4 out
              else
                (extendMatch st P i u (d + 1)).bind fun out => CostM.charge 4 out := by
        conv_lhs => unfold extendMatch
        simp only [hid, ↓reduceDIte]
        dsimp only [c]
        rw [hnd_get]; simp only [hdeq, ↓reduceIte]
      have htake_u : ((P.toList.drop i).take d).map (· + 1) =
          nodeStr T (st.nodes[u]'hinv.u_lt) := by
        rw [hinv.str_eq, ← hdeq]
      cases hgo : (st.goEdge u c).val with
      | none =>
        rw [hgo] at hedge
        have hstep : extendMatch st P i u d =
            ⟨(u, d), (st.goEdge u c).cost + 2⟩ := by
          rw [hbody]; apply CostM.ext <;>
            simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge, hgo]
        rw [hstep] at hres; subst hres
        refine ⟨hinv, le_rfl, le_rfl, by dsimp only; omega, fun _ r hr hp => ?_⟩
        rw [take_succ_map_shift hid, htake_u] at hp
        exact hedge r hr hp
      | some v =>
        rw [hgo] at hedge
        obtain ⟨hv, hdu_lt, hpre_ch, hiff_ch⟩ := hedge
        have hch_get : st.nodes.getD v ⟨0, 0, 0, 0, 0, 0⟩ = st.nodes[v]'hv :=
          stArray_getD_eq_getElem st.nodes hv ⟨0, 0, 0, 0, 0, 0⟩
        have hstr_u1 : nodeStr T (st.nodes[u]'hinv.u_lt) ++ [c] =
            ((P.toList.drop i).take (d + 1)).map (· + 1) := by
          rw [take_succ_map_shift hid, htake_u]
        have hch_v_lo : (st.nodes[v]'hv).saLo ≤ T.size :=
          le_trans (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).1
            (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).2.1
        have hocc_d1 : ∃ r ≤ T.size, ((P.toList.drop i).take (d + 1)).map (· + 1) <+:
            (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0) :=
          ⟨(st.nodes[v]'hv).saLo, hch_v_lo, hstr_u1 ▸
            (hiff_ch _ hch_v_lo).mpr ⟨le_rfl, (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).1⟩⟩
        by_cases hch_eq : (st.nodes[v]'hv).strDepth = d + 1
        · have hstep : extendMatch st P i u d =
              ⟨(extendMatch st P i v (d + 1)).val,
                (st.goEdge u c).cost + ((extendMatch st P i v (d + 1)).cost + 4)⟩ := by
            rw [hbody]; apply CostM.ext <;>
              simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge,
                hgo, hch_get, hch_eq, ↓reduceIte]
          rw [hstep] at hres; subst hres
          have hstr_v : nodeStr T (st.nodes[v]'hv) =
              ((P.toList.drop i).take (st.nodes[v]'hv).strDepth).map (· + 1) := by
            rw [hch_eq, ← hstr_u1]
            have hlen1 : (nodeStr T (st.nodes[u]'hinv.u_lt) ++ [c]).length = d + 1 := by
              rw [hstr_u1, List.length_map, List.length_take, List.length_drop, Array.length_toList]
              omega
            have hlen2 : (nodeStr T (st.nodes[v]'hv)).length = d + 1 := by
              simp only [nodeStr_eq_take_drop]
              rw [List.length_take, List.length_drop, shift1Sent_toList]
              have := (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).2.2.2.1
              simp only [List.length_append, List.length_map, Array.length_toList,
                List.length_singleton]; omega
            exact (hpre_ch.eq_of_length (by omega)).symm
          have hv_ne0 : v ≠ 0 := fun h0 => by
            subst h0
            have := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
            rw [stArray_getD_eq_getElem st.nodes hv] at this; omega
          have hv_int : (st.nodes[v]'hv).saLo < (st.nodes[v]'hv).saHi :=
            node_internal_of_last_pos hval hv hv_ne0 (by rw [hstr_v])
          have hinv' : MSStateInv st T P i v (d + 1) :=
            { u_lt := hv
              u_internal := Or.inr hv_int
              dep_le := le_of_eq hch_eq
              end_le := by omega
              str_eq := hstr_v
              occurs := hocc_d1
              strict_edge := fun h => by omega }
          obtain ⟨hinv1, hd1, hdep1, hc1, hmax1⟩ := ih v (d + 1) (by omega) hinv'
          dsimp only
          exact ⟨hinv1, by omega, by omega, by omega, hmax1⟩
        · have hstep : extendMatch st P i u d =
              ⟨(extendMatch st P i u (d + 1)).val,
                (st.goEdge u c).cost + ((extendMatch st P i u (d + 1)).cost + 4)⟩ := by
            rw [hbody]; apply CostM.ext <;>
              simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge,
                hgo, hch_get, hch_eq, ↓reduceIte]
          rw [hstep] at hres; subst hres
          have hinv' : MSStateInv st T P i u (d + 1) :=
            { u_lt := hinv.u_lt
              u_internal := hinv.u_internal
              dep_le := by omega
              end_le := by omega
              str_eq := hinv.str_eq
              occurs := hocc_d1
              strict_edge := fun _ v' hv' => by
                have hc_get : P.getD (i + (st.nodes[u]'hinv.u_lt).strDepth) 0 + 1 = c := by
                  rw [← hdeq, stArray_getD_eq_getElem P hid]
                rw [hc_get, hgo] at hv'
                have hveq : v' = v := Option.some.inj hv'.symm
                subst hveq; exact ⟨hv, by omega⟩ }
          obtain ⟨hinv1, hd1, hdep1, hc1, hmax1⟩ := ih u (d + 1) (by omega) hinv'
          dsimp only
          exact ⟨hinv1, by omega, hdep1, by omega, hmax1⟩
    · have hlt_du : (st.nodes[u]'hinv.u_lt).strDepth < d :=
        lt_of_le_of_ne hinv.dep_le (Ne.symm hdeq)
      obtain ⟨v, hgo, hv, hd_lt_v, hpre_d_ch, hiff_d⟩ := edge_interval_of_strict hval hinv hlt_du
      set c0 := P.getD (i + (st.nodes[u]'hinv.u_lt).strDepth) 0 + 1
      have hgo_cost := st.goEdge_cost_le u c0
      have hch_get : st.nodes.getD v ⟨0, 0, 0, 0, 0, 0⟩ = st.nodes[v]'hv :=
        stArray_getD_eq_getElem st.nodes hv ⟨0, 0, 0, 0, 0, 0⟩
      have hbody : extendMatch st P i u d =
          (st.goEdge u c0).bind fun r =>
            match r with
            | none => CostM.charge 2 (u, d)
            | some w =>
              let ch := st.nodes.getD w ⟨0, 0, 0, 0, 0, 0⟩
              let tc := shift1Char st.text (ch.repPos + d)
              if tc = P[i + d]'hid + 1 then
                if ch.strDepth = d + 1 then
                  (extendMatch st P i w (d + 1)).bind fun out => CostM.charge 6 out
                else
                  (extendMatch st P i u (d + 1)).bind fun out => CostM.charge 6 out
              else
                CostM.charge 4 (u, d) := by
        conv_lhs => unfold extendMatch
        simp only [hid, ↓reduceDIte]
        rw [hnd_get]; simp only [hdeq, ↓reduceIte]; rfl
      have htext_eq : st.text = T := hval.1
      have hv_bd := (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).2.2.2.1
      have htc_eq : shift1Char st.text ((st.nodes[v]'hv).repPos + d) =
          (nodeStr T (st.nodes[v]'hv))[d]'(by
            simp only [nodeStr_eq_take_drop]
            rw [List.length_take, List.length_drop, shift1Sent_toList]
            simp only [List.length_append, List.length_map, Array.length_toList,
              List.length_singleton]; omega) := by
        rw [htext_eq, shift1Char_eq_getD, stArray_getD_eq_getElem (shift1Sent T)
          (by rw [shift1Sent_size]; omega)]
        simp only [nodeStr_eq_take_drop]
        rw [List.getElem_take, List.getElem_drop, Array.getElem_toList]
      have hlen_d : (((P.toList.drop i).take d).map (· + 1)).length = d := by
        rw [List.length_map, List.length_take, List.length_drop, Array.length_toList]; omega
      have hlen_ch : (nodeStr T (st.nodes[v]'hv)).length = (st.nodes[v]'hv).strDepth := by
        simp only [nodeStr_eq_take_drop]; rw [List.length_take, List.length_drop, shift1Sent_toList]
        simp only [List.length_append, List.length_map, Array.length_toList,
          List.length_singleton]; omega
      by_cases hch_match : shift1Char st.text ((st.nodes[v]'hv).repPos + d) = P[i + d]'hid + 1
      · have hpre_d1_ch : ((P.toList.drop i).take (d + 1)).map (· + 1) <+:
            nodeStr T (st.nodes[v]'hv) := by
          rw [take_succ_map_shift hid]
          obtain ⟨rest, hrest⟩ := hpre_d_ch
          have htake_d : (nodeStr T (st.nodes[v]'hv)).take d =
              ((P.toList.drop i).take d).map (· + 1) := by
            rw [← hrest, List.take_append_of_le_length (by omega),
              List.take_of_length_le (by omega)]
          have htake_d1 : (nodeStr T (st.nodes[v]'hv)).take (d + 1) =
              ((P.toList.drop i).take d).map (· + 1) ++ [P[i + d]'hid + 1] := by
            rw [List.take_succ_eq_append_getElem (by omega), htake_d, ← htc_eq, hch_match]
          rw [← htake_d1]; exact List.take_prefix _ _
        have hv_lo_le : (st.nodes[v]'hv).saLo ≤ T.size :=
          le_trans (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).1
            (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).2.1
        have hocc_d1 : ∃ r ≤ T.size, ((P.toList.drop i).take (d + 1)).map (· + 1) <+:
            (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0) :=
          ⟨(st.nodes[v]'hv).saLo, hv_lo_le, hpre_d1_ch.trans
            ((hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).2.2.2.2.2 _ hv_lo_le |>.mpr
              ⟨le_rfl, (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).1⟩)⟩
        by_cases hv_eq : (st.nodes[v]'hv).strDepth = d + 1
        · have hstep : extendMatch st P i u d =
              ⟨(extendMatch st P i v (d + 1)).val,
                (st.goEdge u c0).cost + ((extendMatch st P i v (d + 1)).cost + 6)⟩ := by
            rw [hbody]; apply CostM.ext <;>
              simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge,
                hgo, hch_get, hch_match, hv_eq, ↓reduceIte]
          rw [hstep] at hres; subst hres
          have hstr_v : nodeStr T (st.nodes[v]'hv) =
              ((P.toList.drop i).take (st.nodes[v]'hv).strDepth).map (· + 1) := by
            rw [hv_eq]
            have hlen1 : (((P.toList.drop i).take (d + 1)).map (· + 1)).length = d + 1 := by
              rw [List.length_map, List.length_take, List.length_drop, Array.length_toList]; omega
            exact (hpre_d1_ch.eq_of_length (by omega)).symm
          have hv_ne0 : v ≠ 0 := fun h0 => by
            subst h0
            have := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
            rw [stArray_getD_eq_getElem st.nodes hv] at this; omega
          have hv_int : (st.nodes[v]'hv).saLo < (st.nodes[v]'hv).saHi :=
            node_internal_of_last_pos hval hv hv_ne0 (by rw [hstr_v])
          have hinv' : MSStateInv st T P i v (d + 1) :=
            { u_lt := hv
              u_internal := Or.inr hv_int
              dep_le := le_of_eq hv_eq
              end_le := by omega
              str_eq := hstr_v
              occurs := hocc_d1
              strict_edge := fun h => by omega }
          obtain ⟨hinv1, hd1, hdep1, hc1, hmax1⟩ := ih v (d + 1) (by omega) hinv'
          dsimp only
          exact ⟨hinv1, by omega, by omega, by omega, hmax1⟩
        · have hstep : extendMatch st P i u d =
              ⟨(extendMatch st P i u (d + 1)).val,
                (st.goEdge u c0).cost + ((extendMatch st P i u (d + 1)).cost + 6)⟩ := by
            rw [hbody]; apply CostM.ext <;>
              simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge,
                hgo, hch_get, hch_match, hv_eq, ↓reduceIte]
          rw [hstep] at hres; subst hres
          have hinv' : MSStateInv st T P i u (d + 1) :=
            { u_lt := hinv.u_lt
              u_internal := hinv.u_internal
              dep_le := by omega
              end_le := by omega
              str_eq := hinv.str_eq
              occurs := hocc_d1
              strict_edge := fun _ v' hv' => by
                rw [hgo] at hv'
                have hveq : v' = v := Option.some.inj hv'.symm
                subst hveq; exact ⟨hv, by omega⟩ }
          obtain ⟨hinv1, hd1, hdep1, hc1, hmax1⟩ := ih u (d + 1) (by omega) hinv'
          dsimp only
          exact ⟨hinv1, by omega, hdep1, by omega, hmax1⟩
      · have hstep : extendMatch st P i u d =
            ⟨(u, d), (st.goEdge u c0).cost + 4⟩ := by
          rw [hbody]; apply CostM.ext <;>
            simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge,
              hgo, hch_get, hch_match, ↓reduceIte]
        rw [hstep] at hres; subst hres
        refine ⟨hinv, le_rfl, le_rfl, by dsimp only; omega, fun _ r hr hp => ?_⟩
        rw [take_succ_map_shift hid] at hp
        have hr_in := (hiff_d r hr).mp ((List.prefix_append _ _).trans hp)
        have hch_r := (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).2.2.2.2.2 r hr |>.mpr hr_in
        obtain ⟨r1, hr1⟩ := hp
        obtain ⟨r2, hr2⟩ := hch_r
        have hget1 : ((shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0))[d]'(by
            rw [← hr1, List.length_append, List.length_append, hlen_d]; simp; omega) =
            P[i + d]'hid + 1 := by
          have : ((((P.toList.drop i).take d).map (· + 1) ++ [P[i + d]'hid + 1]) ++ r1)[d]'(by
              rw [List.length_append, List.length_append, hlen_d]; simp; omega) =
              P[i + d]'hid + 1 := by
            rw [List.getElem_append_left (by rw [List.length_append, hlen_d]; simp),
              List.getElem_append_right (by omega)]
            simp
          simpa only [hr1] using this
        have hget2 : ((shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0))[d]'(by
            rw [← hr2, List.length_append, hlen_ch]; omega) =
            (nodeStr T (st.nodes[v]'hv))[d]'(by omega) := by
          have : (nodeStr T (st.nodes[v]'hv) ++ r2)[d]'(by
              rw [List.length_append, hlen_ch]; omega) =
              (nodeStr T (st.nodes[v]'hv))[d]'(by omega) :=
            List.getElem_append_left (by omega)
          simpa only [hr2] using this
        rw [← htc_eq] at hget2
        exact hch_match (by rw [← hget2, hget1])

private theorem skipCount_spec {st : SuffixTree} {T : Array ℕ} {σ : ℕ}
    (hval : st.Valid T σ) (P : Array ℕ) (i target : ℕ) (hend : i + target ≤ P.size)
    (hocc : ∃ r ≤ T.size, ((P.toList.drop i).take target).map (· + 1) <+:
      (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0)) :
    ∀ dist u (hu : u < st.nodes.size),
      target - (st.nodes[u]'hu).strDepth = dist →
      (u = 0 ∨ (st.nodes[u]'hu).saLo < (st.nodes[u]'hu).saHi) →
      (st.nodes[u]'hu).strDepth ≤ target →
      nodeStr T (st.nodes[u]'hu) = ((P.toList.drop i).take (st.nodes[u]'hu).strDepth).map (· + 1) →
      let res := skipCount st P i target u
      ∃ (hinv : MSStateInv st T P i res.val target),
        (st.nodes[u]'hu).strDepth ≤ (st.nodes[res.val]'hinv.u_lt).strDepth ∧
        res.cost ≤
          12 * ((st.nodes[res.val]'hinv.u_lt).strDepth - (st.nodes[u]'hu).strDepth) + 11 := by
  intro dist
  induction dist using Nat.strong_induction_on with
  | ind dist ih =>
    intro u hu hdist hint hle hstr
    suffices ∀ res, res = skipCount st P i target u →
        ∃ (hinv : MSStateInv st T P i res.val target),
          (st.nodes[u]'hu).strDepth ≤ (st.nodes[res.val]'hinv.u_lt).strDepth ∧
          res.cost ≤
            12 * ((st.nodes[res.val]'hinv.u_lt).strDepth - (st.nodes[u]'hu).strDepth) + 11 by
      exact this _ rfl
    intro res hres
    have hnd_get : st.nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩ = st.nodes[u]'hu :=
      stArray_getD_eq_getElem st.nodes hu ⟨0, 0, 0, 0, 0, 0⟩
    by_cases hlt : (st.nodes[u]'hu).strDepth < target
    · set du := (st.nodes[u]'hu).strDepth
      set c0 := P.getD (i + du) 0 + 1
      have hgo_cost := st.goEdge_cost_le u c0
      have hidu : i + du < P.size := by omega
      have hc0_eq : c0 = P[i + du]'hidu + 1 := by
        dsimp only [c0]; rw [stArray_getD_eq_getElem P hidu]
      have hpre_u1 : nodeStr T (st.nodes[u]'hu) ++ [c0] <+:
          ((P.toList.drop i).take target).map (· + 1) := by
        rw [hstr, hc0_eq, ← take_succ_map_shift hidu]
        have hmin : min (du + 1) target = du + 1 := Nat.min_eq_left (by omega)
        rw [← hmin, ← List.take_take]
        exact (List.take_prefix _ _).map _
      have hedge := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu c0
      cases hgo : (st.goEdge u c0).val with
      | none =>
        rw [hgo] at hedge
        obtain ⟨r, hr, hr_occ⟩ := hocc
        exact False.elim (hedge r hr (hpre_u1.trans hr_occ))
      | some v =>
        rw [hgo] at hedge
        obtain ⟨hv, hdu_lt, hpre_ch, hiff_ch⟩ := hedge
        have hch_get : st.nodes.getD v ⟨0, 0, 0, 0, 0, 0⟩ = st.nodes[v]'hv :=
          stArray_getD_eq_getElem st.nodes hv ⟨0, 0, 0, 0, 0, 0⟩
        have hbody : skipCount st P i target u =
            (st.goEdge u c0).bind fun r =>
              match r with
              | none => CostM.charge 2 u
              | some w =>
                let ch := st.nodes.getD w ⟨0, 0, 0, 0, 0, 0⟩
                if du < ch.strDepth ∧ ch.strDepth ≤ target then
                  (skipCount st P i target w).bind fun out => CostM.charge 4 out
                else
                  CostM.charge 3 u := by
          conv_lhs => unfold skipCount
          have hlt' : (st.nodes[u]'hu).strDepth < target := hlt
          dsimp only; rw [hnd_get]; simp only [hlt', ↓reduceIte]; rfl
        by_cases hv_le : (st.nodes[v]'hv).strDepth ≤ target
        · have hstep : skipCount st P i target u =
              ⟨(skipCount st P i target v).val,
                (st.goEdge u c0).cost + ((skipCount st P i target v).cost + 4)⟩ := by
            rw [hbody]; apply CostM.ext <;>
              simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge,
                hgo, hch_get, du, hdu_lt, hv_le, and_self, ↓reduceIte]
          rw [hstep] at hres; subst hres
          obtain ⟨r0, hr0, hocc0⟩ := hocc
          have hr0_in := (hiff_ch r0 hr0).mp (hpre_u1.trans hocc0)
          have hch_occ :=
            (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).2.2.2.2.2 r0 hr0 |>.mpr hr0_in
          have hlen_ch : (nodeStr T (st.nodes[v]'hv)).length = (st.nodes[v]'hv).strDepth := by
            simp only [nodeStr_eq_take_drop]
            rw [List.length_take, List.length_drop, shift1Sent_toList]
            have := (hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv).2.2.2.1
            simp only [List.length_append, List.length_map, Array.length_toList,
              List.length_singleton]; omega
          have hstr_v : nodeStr T (st.nodes[v]'hv) =
              ((P.toList.drop i).take (st.nodes[v]'hv).strDepth).map (· + 1) := by
            obtain ⟨r1, hr1⟩ := hocc0
            obtain ⟨r2, hr2⟩ := hch_occ
            have ht1 : ((shift1Sent T).toList.drop ((shift1SA T st.sa).getD r0 0)).take
                (st.nodes[v]'hv).strDepth = nodeStr T (st.nodes[v]'hv) := by
              rw [← hr2, List.take_append_of_le_length (by omega), ← hlen_ch, List.take_length]
            have ht2 : ((shift1Sent T).toList.drop ((shift1SA T st.sa).getD r0 0)).take
                (st.nodes[v]'hv).strDepth =
                ((P.toList.drop i).take (st.nodes[v]'hv).strDepth).map (· + 1) := by
              have hlen_t : (((P.toList.drop i).take target).map (· + 1)).length = target := by
                rw [List.length_map, List.length_take, List.length_drop, Array.length_toList]; omega
              rw [← hr1, List.take_append_of_le_length (by omega), ← List.map_take,
                List.take_take, Nat.min_eq_left hv_le]
            rw [← ht1, ht2]
          have hv_ne0 : v ≠ 0 := fun h0 => by
            subst h0
            have := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
            rw [stArray_getD_eq_getElem st.nodes hv] at this; omega
          have hv_int : (st.nodes[v]'hv).saLo < (st.nodes[v]'hv).saHi :=
            node_internal_of_last_pos hval hv hv_ne0 (by rw [hstr_v])
          obtain ⟨hinv1, hdep1, hc1⟩ := ih (target - (st.nodes[v]'hv).strDepth) (by omega)
            v hv rfl (Or.inr hv_int) hv_le hstr_v
          dsimp only
          exact ⟨hinv1, by omega, by omega⟩
        · have hstep : skipCount st P i target u =
              ⟨u, (st.goEdge u c0).cost + 3⟩ := by
            rw [hbody]; apply CostM.ext <;>
              simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge,
                hgo, hch_get, hv_le, and_false, ↓reduceIte]
          rw [hstep] at hres; subst hres
          have hinv_u : MSStateInv st T P i u target :=
            { u_lt := hu
              u_internal := hint
              dep_le := hle
              end_le := hend
              str_eq := hstr
              occurs := hocc
              strict_edge := fun _ v' hv' => by
                rw [hgo] at hv'
                have hveq : v' = v := Option.some.inj hv'.symm
                subst hveq; exact ⟨hv, by omega⟩ }
          exact ⟨hinv_u, le_rfl, by dsimp only; omega⟩
    · have hbody : skipCount st P i target u = CostM.charge 1 u := by
        conv_lhs => unfold skipCount
        dsimp only; rw [hnd_get]; simp only [hlt, ↓reduceIte]
      rw [hbody] at hres; subst hres
      have hinv_u : MSStateInv st T P i u target :=
        { u_lt := hu
          u_internal := hint
          dep_le := hle
          end_le := hend
          str_eq := hstr
          occurs := hocc
          strict_edge := fun h => by omega }
      exact ⟨hinv_u, le_rfl, by simp⟩

private def extractIntervalM (st : SuffixTree) (P : Array ℕ) (i u1 d1 : ℕ) :
    CostM (Option (ℕ × ℕ)) :=
  let nd1 := st.nodes.getD u1 ⟨0, 0, 0, 0, 0, 0⟩
  if i + d1 = P.size then
    if d1 = nd1.strDepth then
      CostM.charge 3 (some (nd1.saLo - 1, nd1.saHi - 1))
    else
      (st.goEdge u1 (P.getD (i + nd1.strDepth) 0 + 1)).bind fun r =>
        match r with
        | some v =>
          let ch := st.nodes.getD v ⟨0, 0, 0, 0, 0, 0⟩
          CostM.charge 4 (some (ch.saLo - 1, ch.saHi - 1))
        | none => CostM.charge 2 none
  else
    CostM.charge 2 none

private theorem extractIntervalM_spec {st : SuffixTree} {T : Array ℕ} {σ : ℕ}
    (hval : st.Valid T σ) (P : Array ℕ) {i u1 d1 : ℕ} (hilt : i < P.size)
    (hinv1 : MSStateInv st T P i u1 d1)
    (hmax1 : i + d1 < P.size →
      ∀ r ≤ T.size,
        ¬(((P.toList.drop i).take (d1 + 1)).map (· + 1) <+:
          (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0))) :
    let ivM := extractIntervalM st P i u1 d1
    ivM.cost ≤ 12 ∧
    match ivM.val with
    | some (lo, hi) =>
      lo ≤ hi ∧ hi < T.size ∧
      ∀ r < T.size, P.toList.drop i <+: T.toList.drop (st.sa.getD r 0) ↔ lo ≤ r ∧ r ≤ hi
    | none => ∀ r < T.size, ¬(P.toList.drop i <+: T.toList.drop (st.sa.getD r 0)) := by
  have hsa := hval.2.2.2.1
  have hsa_sz : st.sa.size = T.size := hval.2.2.2.2.1
  have hsa'_succ : ∀ r < T.size, (shift1SA T st.sa).getD (r + 1) 0 = st.sa.getD r 0 := by
    intro r hr
    rw [stArray_getD_eq_getElem (shift1SA T st.sa) (by simp [shift1SA_eq_append, hsa_sz]; omega) 0]
    have hget : (shift1SA T st.sa)[r + 1]'(by simp [shift1SA_eq_append, hsa_sz]; omega) =
        st.sa[r]'(by omega) := by
      simp only [shift1SA_eq_append]; rw [Array.getElem_append_right (by simp)]; simp
    rw [hget, ← stArray_getD_eq_getElem st.sa (by omega) 0]
  have hsa_lt : ∀ r < T.size, st.sa.getD r 0 < T.size := by
    intro r hr
    rw [stArray_getD_eq_getElem st.sa (by omega)]
    have := hsa.getElem_lt (r := r) (by simpa [hsa_sz] using hr)
    rwa [Array.getElem_toList] at this
  have hnd1_get : st.nodes.getD u1 ⟨0, 0, 0, 0, 0, 0⟩ = st.nodes[u1]'hinv1.u_lt :=
    stArray_getD_eq_getElem st.nodes hinv1.u_lt ⟨0, 0, 0, 0, 0, 0⟩
  dsimp only [extractIntervalM]
  by_cases hfull : i + d1 = P.size
  · simp only [hfull, ↓reduceIte]
    have hdrop_eq : (P.toList.drop i).take d1 = P.toList.drop i :=
      List.take_of_length_le (by rw [List.length_drop, Array.length_toList]; omega)
    have hne_drop : P.toList.drop i ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hnot0 : ∀ (lo hi : ℕ), lo ≤ hi → hi ≤ T.size →
        (∀ r ≤ T.size, (P.toList.drop i).map (· + 1) <+:
          (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0) ↔ lo ≤ r ∧ r ≤ hi) →
        1 ≤ lo ∧ lo - 1 ≤ hi - 1 ∧ hi - 1 < T.size ∧
        ∀ r < T.size, P.toList.drop i <+: T.toList.drop (st.sa.getD r 0) ↔
          lo - 1 ≤ r ∧ r ≤ hi - 1 := by
      intro lo hi h1 h2 hiff
      have hlo_pos : 1 ≤ lo := by
        by_contra h0
        have hlo0 : lo = 0 := by omega
        have h0m := (hiff 0 (Nat.zero_le _)).mpr ⟨by omega, by omega⟩
        have hsa0 : (shift1SA T st.sa).getD 0 0 = T.size := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [shift1SA_eq_append]),
            Option.getD_some]; simp [shift1SA_eq_append]
        have htnil : T.toList.drop T.size = [] := List.drop_eq_nil_of_le (by simp)
        rw [hsa0, drop_shift1Sent T le_rfl, htnil] at h0m
        obtain ⟨c, rest, hcr⟩ := List.exists_cons_of_ne_nil hne_drop
        rw [hcr] at h0m; simp at h0m
      refine ⟨hlo_pos, by omega, by omega, fun r hr => ?_⟩
      rw [← isPrefix_shift1Sent_iff T (le_of_lt (hsa_lt r hr)), ← hsa'_succ r hr,
        hiff (r + 1) (by omega)]
      omega
    rw [hnd1_get]
    by_cases hdeq : d1 = (st.nodes[u1]'hinv1.u_lt).strDepth
    · simp only [hdeq, ↓reduceIte, CostM.cost_charge, CostM.val_charge]
      have hnd := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u1 hinv1.u_lt
      have hiff : ∀ r ≤ T.size, (P.toList.drop i).map (· + 1) <+:
          (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0) ↔
          (st.nodes[u1]'hinv1.u_lt).saLo ≤ r ∧ r ≤ (st.nodes[u1]'hinv1.u_lt).saHi := by
        intro r hr
        have hpeq : (P.toList.drop i).map (· + 1) = nodeStr T (st.nodes[u1]'hinv1.u_lt) := by
          rw [hinv1.str_eq, ← hdeq, hdrop_eq]
        rw [hpeq]; exact hnd.2.2.2.2.2 r hr
      obtain ⟨_, h1, h2, h3⟩ := hnot0 _ _ hnd.1 hnd.2.1 hiff
      exact ⟨by omega, h1, h2, h3⟩
    · simp only [hdeq, ↓reduceIte, CostM.cost_bind, CostM.val_bind]
      have hlt_du : (st.nodes[u1]'hinv1.u_lt).strDepth < d1 :=
        lt_of_le_of_ne hinv1.dep_le (Ne.symm hdeq)
      obtain ⟨v, hgo, hv, _, _, hiff_v⟩ := edge_interval_of_strict hval hinv1 hlt_du
      have hgo_cost := st.goEdge_cost_le u1
        (P.getD (i + (st.nodes[u1]'hinv1.u_lt).strDepth) 0 + 1)
      rw [hgo]; dsimp only
      rw [stArray_getD_eq_getElem st.nodes hv ⟨0, 0, 0, 0, 0, 0⟩]
      simp only [CostM.cost_charge, CostM.val_charge]
      have hnd := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv
      rw [hdrop_eq] at hiff_v
      obtain ⟨_, h1, h2, h3⟩ := hnot0 _ _ hnd.1 hnd.2.1 hiff_v
      exact ⟨by omega, h1, h2, h3⟩
  · simp only [hfull, ↓reduceIte, CostM.cost_charge, CostM.val_charge]
    refine ⟨by omega, fun r hr hpre => ?_⟩
    have hlt_end : i + d1 < P.size := by have := hinv1.end_le; omega
    have hp' : ((P.toList.drop i).take (d1 + 1)).map (· + 1) <+:
        (shift1Sent T).toList.drop ((shift1SA T st.sa).getD (r + 1) 0) := by
      rw [hsa'_succ r hr, isPrefix_shift1Sent_iff T (le_of_lt (hsa_lt r hr))]
      exact (List.take_prefix _ _).trans hpre
    exact hmax1 hlt_end (r + 1) (by omega) hp'

private theorem ms_occ_drop_one {st : SuffixTree} {T : Array ℕ} {σ : ℕ}
    (hval : st.Valid T σ) (P : Array ℕ) {i u1 d1 : ℕ} (hilt : i < P.size)
    (hd0 : d1 ≠ 0) (hinv1 : MSStateInv st T P i u1 d1) :
    ∃ r ≤ T.size, ((P.toList.drop (i + 1)).take (d1 - 1)).map (· + 1) <+:
      (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r 0) := by
  have hsa := hval.2.2.2.1
  have hsa_sz : st.sa.size = T.size := hval.2.2.2.2.1
  have hsa_isa := hval.2.2.2.2.2.2.2.1
  have hsa'_succ : ∀ r < T.size, (shift1SA T st.sa).getD (r + 1) 0 = st.sa.getD r 0 := by
    intro r hr
    rw [stArray_getD_eq_getElem (shift1SA T st.sa) (by simp [shift1SA_eq_append, hsa_sz]; omega) 0]
    have hget : (shift1SA T st.sa)[r + 1]'(by simp [shift1SA_eq_append, hsa_sz]; omega) =
        st.sa[r]'(by omega) := by
      simp only [shift1SA_eq_append]; rw [Array.getElem_append_right (by simp)]; simp
    rw [hget, ← stArray_getD_eq_getElem st.sa (by omega) 0]
  obtain ⟨r0, hr0, hocc0⟩ := hinv1.occurs
  have hlen_occ : (((P.toList.drop i).take d1).map (· + 1)).length = d1 := by
    rw [List.length_map, List.length_take, List.length_drop, Array.length_toList]
    have := hinv1.end_le; omega
  have hpos_sa : (shift1SA T st.sa).getD r0 0 + 1 ≤ T.size := by
    have hl := hocc0.length_le
    rw [hlen_occ, List.length_drop, shift1Sent_toList] at hl
    simp only [List.length_append, List.length_map, Array.length_toList,
      List.length_singleton] at hl
    have hne_end : (shift1SA T st.sa).getD r0 0 < T.size := by
      by_contra hge
      have heq_n : (shift1SA T st.sa).getD r0 0 = T.size := by
        have := sa'_getD_le_size hsa hr0; omega
      have htnil : T.toList.drop T.size = [] := List.drop_eq_nil_of_le (by simp)
      rw [heq_n, drop_shift1Sent T le_rfl, htnil] at hocc0
      have hcons : ((P.toList.drop i).take d1).map (· + 1) =
          (P[i]'hilt + 1) :: ((P.toList.drop (i + 1)).take (d1 - 1)).map (· + 1) := by
        have hd_i : P.toList.drop i = P[i]'hilt :: P.toList.drop (i + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simpa using hilt)]; rfl
        cases hd1c : d1 with | zero => omega | succ k => simp [hd_i]
      rw [hcons] at hocc0; simp at hocc0
    omega
  have htail_pre : ((P.toList.drop (i + 1)).take (d1 - 1)).map (· + 1) <+:
      (shift1Sent T).toList.drop ((shift1SA T st.sa).getD r0 0 + 1) := by
    have h1 := List.prefix_iff_eq_take.mp hocc0
    have hd_i : P.toList.drop i = P[i]'hilt :: P.toList.drop (i + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simpa using hilt)]; rfl
    have hcons : ((P.toList.drop i).take d1).map (· + 1) =
        (P[i]'hilt + 1) :: ((P.toList.drop (i + 1)).take (d1 - 1)).map (· + 1) := by
      cases hd1c : d1 with | zero => omega | succ k => simp [hd_i]
    have h2 := congrArg List.tail h1
    rw [hcons, List.tail_cons, ← List.drop_one, List.drop_take, List.drop_drop] at h2
    rw [h2]; exact List.take_prefix _ _
  rcases lt_or_eq_of_le hpos_sa with hlt_n | heq_n
  · obtain ⟨hr1_lt, hsr1⟩ := hsa_isa ((shift1SA T st.sa).getD r0 0 + 1) hlt_n
    refine ⟨st.isa.getD ((shift1SA T st.sa).getD r0 0 + 1) 0 + 1, by omega, ?_⟩
    rwa [hsa'_succ _ hr1_lt, hsr1]
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hsa0 : (shift1SA T st.sa).getD 0 0 = T.size := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [shift1SA_eq_append]),
        Option.getD_some]; simp [shift1SA_eq_append]
    rw [hsa0, ← heq_n]; exact htail_pre

private theorem matchingStatsLoop_spec {st : SuffixTree} {T : Array ℕ} {σ : ℕ}
    (hval : st.Valid T σ) (P : Array ℕ) :
    ∀ rem i u d (out : Array (Option (ℕ × ℕ))),
      P.size - i = rem → (hi : i ≤ P.size) → (hsz : out.size = i) →
      (hinv : MSStateInv st T P i u d) →
      (∀ k (hk : k < i),
        match out[k]'(by omega) with
        | some (lo, hi) =>
          lo ≤ hi ∧ hi < T.size ∧
          ∀ r < T.size, P.toList.drop k <+: T.toList.drop (st.sa.getD r 0) ↔ lo ≤ r ∧ r ≤ hi
        | none => ∀ r < T.size, ¬(P.toList.drop k <+: T.toList.drop (st.sa.getD r 0))) →
      let res := matchingStatsLoop st P i u d out
      ∃ hsz : res.val.size = P.size,
        res.cost ≤ 39 * (P.size - i) +
          14 * ((P.size - (i + d)) + (P.size - (i + (st.nodes[u]'hinv.u_lt).strDepth))) + 1 ∧
        ∀ k (hk : k < P.size),
          match res.val[k]'(hsz.symm ▸ hk) with
          | some (lo, hi) =>
            lo ≤ hi ∧ hi < T.size ∧
            ∀ r < T.size, P.toList.drop k <+: T.toList.drop (st.sa.getD r 0) ↔ lo ≤ r ∧ r ≤ hi
          | none => ∀ r < T.size, ¬(P.toList.drop k <+: T.toList.drop (st.sa.getD r 0)) := by
  intro rem
  induction rem with
  | zero =>
    intro i u d out hrem hi hsz hinv hprev
    have hieq : i = P.size := by omega
    subst hieq
    have hbody : matchingStatsLoop st P P.size u d out = CostM.charge 1 out := by
      rw [matchingStatsLoop]; simp
    dsimp only; rw [hbody]; simp only [CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, hprev⟩
  | succ rem ih =>
    intro i u d out hrem hi hsz hinv hprev
    have hilt : i < P.size := by omega
    suffices ∀ res, res = matchingStatsLoop st P i u d out →
        ∃ hsz' : res.val.size = P.size,
          res.cost ≤ 39 * (P.size - i) +
            14 * ((P.size - (i + d)) + (P.size - (i + (st.nodes[u]'hinv.u_lt).strDepth))) + 1 ∧
          ∀ k (hk : k < P.size),
            match res.val[k]'(hsz'.symm ▸ hk) with
            | some (lo, hi) =>
              lo ≤ hi ∧ hi < T.size ∧
              ∀ r < T.size, P.toList.drop k <+: T.toList.drop (st.sa.getD r 0) ↔ lo ≤ r ∧ r ≤ hi
            | none => ∀ r < T.size, ¬(P.toList.drop k <+: T.toList.drop (st.sa.getD r 0)) by
      exact this _ rfl
    intro res hres
    obtain ⟨hinv1, hd1_ge, hdep1_ge, hext_cost, hmax1⟩ :=
      extendMatch_spec hval P i (P.size - (i + d)) u d rfl hinv
    set ext := extendMatch st P i u d
    set u1 := ext.val.1
    set d1 := ext.val.2
    have hnd1_get : st.nodes.getD u1 ⟨0, 0, 0, 0, 0, 0⟩ = st.nodes[u1]'hinv1.u_lt :=
      stArray_getD_eq_getElem st.nodes hinv1.u_lt ⟨0, 0, 0, 0, 0, 0⟩
    have hiv_spec := extractIntervalM_spec hval P hilt hinv1 hmax1
    set ivM := extractIntervalM st P i u1 d1
    have hprev' : ∀ k (hk : k < i + 1),
        match (out.push ivM.val)[k]'(by simp [hsz]; omega) with
        | some (lo, hi) =>
          lo ≤ hi ∧ hi < T.size ∧
          ∀ r < T.size, P.toList.drop k <+: T.toList.drop (st.sa.getD r 0) ↔ lo ≤ r ∧ r ≤ hi
        | none => ∀ r < T.size, ¬(P.toList.drop k <+: T.toList.drop (st.sa.getD r 0)) := by
      intro k hk
      by_cases hki : k < i
      · rw [Array.getElem_push_lt (by omega)]; exact hprev k hki
      · have hkeq : k = i := by omega
        subst hkeq
        have hget : (out.push ivM.val)[k]'(by simp [hsz]) = ivM.val := by
          simpa [hsz] using Array.getElem_push_eq (xs := out) (x := ivM.val)
        rw [hget]; exact hiv_spec.2
    have hbody : matchingStatsLoop st P i u d out =
        ext.bind fun (u1', d1') =>
          (extractIntervalM st P i u1' d1').bind fun iv =>
            if d1' = 0 then
              (matchingStatsLoop st P (i + 1) 0 0 (out.push iv)).bind fun ans => CostM.charge 3 ans
            else
              let sl := (st.nodes.getD u1' ⟨0, 0, 0, 0, 0, 0⟩).slink
              (skipCount st P (i + 1) (d1' - 1) sl).bind fun u2 =>
                (matchingStatsLoop st P (i + 1) u2 (d1' - 1) (out.push iv)).bind fun ans =>
                  CostM.charge 4 ans := by
      conv_lhs => unfold matchingStatsLoop
      simp only [hilt, ↓reduceIte]; rfl
    by_cases hd0 : d1 = 0
    · have hstep : matchingStatsLoop st P i u d out =
          ⟨(matchingStatsLoop st P (i + 1) 0 0 (out.push ivM.val)).val,
            ext.cost + (ivM.cost +
              ((matchingStatsLoop st P (i + 1) 0 0 (out.push ivM.val)).cost + 3))⟩ := by
        rw [hbody]; apply CostM.ext <;>
          simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge,
            u1, d1, ivM, hd0, ↓reduceIte]
      rw [hstep] at hres; subst hres
      have hrt := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hpos := hval.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hrt_dep : (st.nodes[0]'hpos).strDepth = 0 := by
        rw [← stArray_getD_eq_getElem st.nodes hpos ⟨0, 0, 0, 0, 0, 0⟩]; exact hrt.1
      have hinv0 : MSStateInv st T P (i + 1) 0 0 :=
        { u_lt := hpos
          u_internal := Or.inl rfl
          dep_le := by omega
          end_le := by omega
          str_eq := by simp only [nodeStr_eq_take_drop]; rw [hrt_dep]; simp
          occurs := ⟨0, Nat.zero_le _, by simp⟩
          strict_edge := fun h => by omega }
      obtain ⟨hsz', hcost', hrec'⟩ := ih (i + 1) 0 0 (out.push ivM.val) (by omega) (by omega)
        (by simp [hsz]) hinv0 hprev'
      refine ⟨hsz', ?_, hrec'⟩
      have hdu_0 : (st.nodes[u]'hinv.u_lt).strDepth = 0 := by have := hinv.dep_le; omega
      have hiv_c := hiv_spec.1
      dsimp only
      rw [hrt_dep] at hcost'
      rw [hdu_0]
      omega
    · set sl := (st.nodes[u1]'hinv1.u_lt).slink
      have hstep : matchingStatsLoop st P i u d out =
          ⟨(matchingStatsLoop st P (i + 1) (skipCount st P (i + 1) (d1 - 1) sl).val (d1 - 1)
              (out.push ivM.val)).val,
            ext.cost + (ivM.cost + ((skipCount st P (i + 1) (d1 - 1) sl).cost +
              ((matchingStatsLoop st P (i + 1) (skipCount st P (i + 1) (d1 - 1) sl).val (d1 - 1)
                (out.push ivM.val)).cost + 4)))⟩ := by
        rw [hbody]; apply CostM.ext <;>
          simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge,
            u1, d1, ivM, hd0, hnd1_get, sl, ↓reduceIte]
      rw [hstep] at hres; subst hres
      obtain ⟨hsl_lt, hsl_int, hsl_dep, hsl_str⟩ :=
        hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u1 hinv1.u_lt hinv1.u_internal
      have hsl_dep' : (st.nodes[sl]'hsl_lt).strDepth = (st.nodes[u1]'hinv1.u_lt).strDepth - 1 :=
        hsl_dep
      have hstr_sl : nodeStr T (st.nodes[sl]'hsl_lt) =
          ((P.toList.drop (i + 1)).take (st.nodes[sl]'hsl_lt).strDepth).map (· + 1) := by
        rw [hsl_str, hinv1.str_eq, hsl_dep', ← List.map_tail, ← List.drop_one, List.drop_take,
          List.drop_drop, Nat.add_comm i 1]
      have hocc_sl := ms_occ_drop_one hval P hilt hd0 hinv1
      obtain ⟨hinv2, hdep2_ge, hsk_cost⟩ :=
        skipCount_spec hval P (i + 1) (d1 - 1) (by have := hinv1.end_le; omega) hocc_sl
          ((d1 - 1) - (st.nodes[sl]'hsl_lt).strDepth) sl hsl_lt rfl hsl_int
          (by have := hinv1.dep_le; omega) hstr_sl
      set u2 := (skipCount st P (i + 1) (d1 - 1) sl).val
      obtain ⟨hsz', hcost', hrec'⟩ := ih (i + 1) u2 (d1 - 1) (out.push ivM.val) (by omega)
        (by omega) (by simp [hsz]) hinv2 hprev'
      refine ⟨hsz', ?_, hrec'⟩
      have h1 := hinv.end_le
      have h2 := hinv1.end_le
      have h3 := hinv2.end_le
      have h4 := hinv.dep_le
      have h5 := hinv1.dep_le
      have h6 := hinv2.dep_le
      have hiv_c := hiv_spec.1
      dsimp only
      dsimp only [u2, sl, d1, u1, ext] at hd1_ge hdep1_ge hext_cost hsl_dep' hdep2_ge hsk_cost
      dsimp only [u2, sl, d1, u1, ext] at hcost' h1 h2 h3 h4 h5 h6 ⊢
      omega

/-- Exact specification of `matchingStats st P`: returns an array of size `P.size` giving, for
every suffix `P[i..m)`, its exact `SA(T)` occurrence interval `Option (ℕ × ℕ)` in worst-case
`≤ 67 * P.size + 2` deterministic steps. -/
theorem matchingStats_spec {st : SuffixTree} {T : Array ℕ} {σ : ℕ}
    (hval : st.Valid T σ) (P : Array ℕ) :
    let res := matchingStats st P
    ∃ hsz : res.val.size = P.size,
      res.cost ≤ 67 * P.size + 2 ∧
      ∀ i (hi : i < P.size),
        match res.val[i]'(hsz.symm ▸ hi) with
        | some (lo, hi') =>
          lo ≤ hi' ∧ hi' < T.size ∧
          ∀ r < T.size, P.toList.drop i <+: T.toList.drop (st.sa.getD r 0) ↔ lo ≤ r ∧ r ≤ hi'
        | none => ∀ r < T.size, ¬(P.toList.drop i <+: T.toList.drop (st.sa.getD r 0)) := by
  unfold matchingStats
  have hrt := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpos := hval.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrt_dep : (st.nodes[0]'hpos).strDepth = 0 := by
    rw [← stArray_getD_eq_getElem st.nodes hpos ⟨0, 0, 0, 0, 0, 0⟩]; exact hrt.1
  have hinv0 : MSStateInv st T P 0 0 0 :=
    { u_lt := hpos
      u_internal := Or.inl rfl
      dep_le := by omega
      end_le := Nat.zero_le _
      str_eq := by simp only [nodeStr_eq_take_drop]; rw [hrt_dep]; simp
      occurs := ⟨0, Nat.zero_le _, by simp⟩
      strict_edge := fun h => by omega }
  obtain ⟨hsz, hcost, hspec⟩ :=
    matchingStatsLoop_spec hval P P.size 0 0 0 #[] (Nat.sub_zero _) (Nat.zero_le _) rfl hinv0
      (fun _ h => by omega)
  rw [hrt_dep] at hcost
  simp only [Nat.sub_zero, Nat.add_zero] at hcost
  exact ⟨hsz, by omega, hspec⟩

end Papers.arxiv_2508_05124

