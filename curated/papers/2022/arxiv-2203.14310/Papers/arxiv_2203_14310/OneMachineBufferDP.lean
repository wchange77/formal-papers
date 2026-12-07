module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14310.OneMachineSwitch
public import Papers.arxiv_2203_14310.MinAVL
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Indirect Switching Oracle & Buffer Dynamic Programming (§2.4)

This module formalizes §2.4 of `arXiv:2203.14310`, combining the decremental greedy Euler-tour
tree `GreedyETT` on a decremental part `D` with a small buffer `B` of inserted intervals:

* `chainEval`: exact `(count, exit)` summary of `greedyChain (D ∪ B) I`.
* `SwitchOracle`: stores a static 2D range tree `RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)`
  over the `≤ 2 * |B|` same-layer Euler-tour rectangles `(depth, pre(I₁), post(I₂))`, a buffer
  `IntervalMinTree`, and an `AVLMap` DP table over `B`.
* `findDeepestSwitchWithCost`: binary search over depths `d' ∈ [1, greedyDepth (activeSet D) V]`
  via `RangeTree2D.rangeXGeYWithCost` finding the deepest switching ancestor in `O(log³ N)` visits.
* `evalFromActiveWithCost` & `buildSwitchOracleWithCost`: `O((|B| + 1) * log³ N)` construction of
  the 2D switch tree and bottom-up buffer DP in decreasing finish order.
* `evalPartWithCost`: `O(log³ N)` exact `(count, exit)` evaluation of `greedyChain (D ∪ B) I`
  from any starting interval `I`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

/-! ### Exact `greedyChain (D ∪ B)` Combinatorics -/

section ChainCombinatorics

variable {α : Type} [LinearOrder α]

/-- `greedyChain S I` is always nonempty. -/
theorem chain_ne_nil (S : Finset (Interval α)) (I : Interval α) :
    greedyChain S I ≠ [] := by
  intro h
  have hh := greedyChain_head? S I
  rw [h] at hh
  cases hh

/-- Exact `(count, exit)` summary of `greedyChain S I`: number of intervals taken and the last
interval reached inside `S`. -/
@[expose] def chainEval (S : Finset (Interval α)) (I : Interval α) : ℕ × Interval α :=
  ((greedyChain S I).length, (greedyChain S I).getLast (chain_ne_nil S I))

theorem chainEval_of_none {S : Finset (Interval α)} {I : Interval α}
    (h : leftmostCompatible S I = none) :
    chainEval S I = (1, I) := by
  simp only [chainEval, greedyChain_of_none h, List.length_singleton, List.getLast_singleton]

theorem chainEval_of_some {S : Finset (Interval α)} {I J : Interval α}
    (h : leftmostCompatible S I = some J) :
    chainEval S I = ((chainEval S J).1 + 1, (chainEval S J).2) := by
  have hne := chain_ne_nil S J
  simp only [chainEval, greedyChain_of_some h, List.length_cons, List.getLast_cons hne]

/-- Every element `U ∈ greedyChain S I` satisfies `I.finish ≤ U.finish`. -/
theorem finish_le_of_mem_greedyChain {S : Finset (Interval α)} {I U : Interval α}
    (hU : U ∈ greedyChain S I) : I.finish ≤ U.finish := by
  induction hd : greedyDepth S I using Nat.strongRecOn generalizing I with
  | ind n ih =>
    cases h : leftmostCompatible S I with
    | none =>
      rw [greedyChain_of_none h, List.mem_singleton] at hU
      subst hU; exact le_rfl
    | some J =>
      rw [greedyChain_of_some h, List.mem_cons] at hU
      rcases hU with rfl | hUJ
      · exact le_rfl
      · have hd_eq := greedyDepth_of_some h
        have hlt := leftmostCompatible_finish_lt h
        exact le_trans (le_of_lt hlt) (ih _ (by omega) hUJ rfl)

/-- If `R ∈ greedyChain S I` and `leftmostCompatible S R = none`, then `R` is the exit of
`greedyChain S I`. -/
theorem chainEval_snd_eq_of_mem_none {S : Finset (Interval α)} {I R : Interval α}
    (hR : R ∈ greedyChain S I) (hnone : leftmostCompatible S R = none) :
    (chainEval S I).2 = R := by
  induction hd : greedyDepth S I using Nat.strongRecOn generalizing I with
  | ind n ih =>
    cases h : leftmostCompatible S I with
    | none =>
      rw [greedyChain_of_none h, List.mem_singleton] at hR
      rw [chainEval_of_none h, hR]
    | some J =>
      rw [greedyChain_of_some h, List.mem_cons] at hR
      rcases hR with rfl | hRJ
      · rw [hnone] at h; cases h
      · have hd_eq := greedyDepth_of_some h
        rw [chainEval_of_some h]
        exact ih _ (by omega) hRJ rfl

/-- `leftmostCompatible (D ∪ B) I = optMin (leftmostCompatible D I) (leftmostCompatible B I)`. -/
theorem leftmostCompatible_union (D B : Finset (Interval α)) (I : Interval α) :
    leftmostCompatible (D ∪ B) I = optMin (leftmostCompatible D I) (leftmostCompatible B I) := by
  cases hD : leftmostCompatible D I with
  | none =>
    cases hB : leftmostCompatible B I with
    | none =>
      rw [optMin_none_left]
      rw [leftmostCompatible_eq_none_iff] at hD hB ⊢
      intro K hK
      rcases Finset.mem_union.mp hK with h1 | h2
      · exact hD K h1
      · exact hB K h2
    | some b =>
      rw [optMin_none_left]
      rw [leftmostCompatible_eq_some_iff]
      refine ⟨Finset.mem_union_right D (leftmostCompatible_mem hB),
        leftmostCompatible_start_ge hB, fun K hK hst => ?_⟩
      rcases Finset.mem_union.mp hK with h1 | h2
      · exact absurd hst (not_le_of_gt (leftmostCompatible_eq_none_iff.mp hD K h1))
      · exact leftmostCompatible_le hB h2 hst
  | some d =>
    cases hB : leftmostCompatible B I with
    | none =>
      rw [optMin_none_right]
      rw [leftmostCompatible_eq_some_iff]
      refine ⟨Finset.mem_union_left B (leftmostCompatible_mem hD),
        leftmostCompatible_start_ge hD, fun K hK hst => ?_⟩
      rcases Finset.mem_union.mp hK with h1 | h2
      · exact leftmostCompatible_le hD h1 hst
      · exact absurd hst (not_le_of_gt (leftmostCompatible_eq_none_iff.mp hB K h2))
    | some b =>
      rw [optMin_some_some]
      rw [leftmostCompatible_eq_some_iff]
      by_cases hdb : d ≤ b
      · rw [min_eq_left hdb]
        refine ⟨Finset.mem_union_left B (leftmostCompatible_mem hD),
          leftmostCompatible_start_ge hD, fun K hK hst => ?_⟩
        rcases Finset.mem_union.mp hK with h1 | h2
        · exact leftmostCompatible_le hD h1 hst
        · exact le_trans hdb (leftmostCompatible_le hB h2 hst)
      · have hbd : b ≤ d := le_of_not_ge hdb
        rw [min_eq_right hbd]
        refine ⟨Finset.mem_union_right D (leftmostCompatible_mem hB),
          leftmostCompatible_start_ge hB, fun K hK hst => ?_⟩
        rcases Finset.mem_union.mp hK with h1 | h2
        · exact le_trans hbd (leftmostCompatible_le hD h1 hst)
        · exact leftmostCompatible_le hB h2 hst

/-- If `U` directly wants to switch to some `b ∈ B`, then `LC(D ∪ B, U) = LC(B, U) = some b*`
for a buffer interval `b* ∈ B`. -/
theorem leftmostCompatible_union_of_switch {D B : Finset (Interval α)} {U : Interval α}
    (hsw : ∃ b ∈ B, DirectlyWantsToSwitch D U b) :
    ∃ b' ∈ B, leftmostCompatible B U = some b' ∧ leftmostCompatible (D ∪ B) U = some b' := by
  obtain ⟨b, hbB, hswb⟩ := hsw
  obtain ⟨_, hUfin, hltD⟩ := directlyWantsToSwitch_iff.mp hswb
  cases hB : leftmostCompatible B U with
  | none =>
    exact absurd hUfin (not_le_of_gt (leftmostCompatible_eq_none_iff.mp hB b hbB))
  | some b' =>
    have hb'B : b' ∈ B := leftmostCompatible_mem hB
    have hb'_le : b' ≤ b := leftmostCompatible_le hB hbB hUfin
    refine ⟨b', hb'B, rfl, ?_⟩
    rw [leftmostCompatible_union, hB]
    cases hD : leftmostCompatible D U with
    | none => rfl
    | some d =>
      have hb'_lt : b' < d := lt_of_le_of_lt hb'_le (hltD d hD)
      rw [optMin_some_some, min_eq_right (le_of_lt hb'_lt)]

/-- If `U ∈ activeSet D` does NOT directly want to switch to any `b ∈ B`, then
`LC(D ∪ B, U) = LC(activeSet D, U)`. -/
theorem leftmostCompatible_union_of_not_switch {D B : Finset (Interval α)} {U : Interval α}
    (hUA : U ∈ activeSet D) (hnosw : ∀ b ∈ B, ¬ DirectlyWantsToSwitch D U b) :
    leftmostCompatible (D ∪ B) U = leftmostCompatible (activeSet D) U := by
  rw [leftmostCompatible_union, leftmostCompatible_activeSet]
  cases hD : leftmostCompatible D U with
  | none =>
    cases hB : leftmostCompatible B U with
    | none => rfl
    | some b =>
      exfalso
      apply hnosw b (leftmostCompatible_mem hB)
      rw [directlyWantsToSwitch_iff]
      refine ⟨hUA, leftmostCompatible_start_ge hB, fun J hJ => ?_⟩
      rw [hD] at hJ; cases hJ
  | some d =>
    cases hB : leftmostCompatible B U with
    | none => rfl
    | some b =>
      have hdb : d ≤ b := by
        by_contra hgt
        apply hnosw b (leftmostCompatible_mem hB)
        rw [directlyWantsToSwitch_iff]
        refine ⟨hUA, leftmostCompatible_start_ge hB, fun J hJ => ?_⟩
        rw [hD] at hJ; cases hJ
        exact lt_of_not_ge hgt
      rw [optMin_some_some, min_eq_left hdb]

/-- When no ancestor of `V ∈ activeSet D` switches to `B`, `greedyChain (D ∪ B) V` equals
`greedyChain (activeSet D) V`. -/
theorem greedyChain_union_of_no_switch {D B : Finset (Interval α)} {V : Interval α}
    (hVA : V ∈ activeSet D)
    (hno : ∀ U ∈ greedyChain (activeSet D) V, ∀ b ∈ B, ¬ DirectlyWantsToSwitch D U b) :
    greedyChain (D ∪ B) V = greedyChain (activeSet D) V := by
  induction hd : greedyDepth (activeSet D) V using Nat.strongRecOn generalizing V with
  | ind n ih =>
    have hVmem : V ∈ greedyChain (activeSet D) V := by
      have hh := greedyChain_head? (activeSet D) V
      exact List.mem_of_head? hh
    have hlc_eq := leftmostCompatible_union_of_not_switch hVA (hno V hVmem)
    cases h : leftmostCompatible (activeSet D) V with
    | none =>
      rw [greedyChain_of_none (hlc_eq.trans h), greedyChain_of_none h]
    | some V' =>
      rw [greedyChain_of_some (hlc_eq.trans h), greedyChain_of_some h]
      congr 1
      have hd_eq := greedyDepth_of_some h
      have hV'A : V' ∈ activeSet D := leftmostCompatible_mem h
      have hno' : ∀ U ∈ greedyChain (activeSet D) V', ∀ b ∈ B, ¬ DirectlyWantsToSwitch D U b :=
        fun U hU => hno U (by rw [greedyChain_of_some h]; exact List.mem_cons_of_mem V hU)
      exact ih _ (by omega) hV'A hno' rfl

/-- When `U* ∈ greedyChain (activeSet D) V` is the deepest (earliest) ancestor of `V` that
directly wants to switch to `B`, `chainEval (D ∪ B) V` equals
`((d_V - d_max + 1) + cnt(b*), exit(b*))` where `b* = LC(B, U*)` and `V.finish ≤ b*.start`. -/
theorem chainEval_union_of_deepest_switch {D B : Finset (Interval α)} {V U' : Interval α}
    (hVA : V ∈ activeSet D)
    (hUch : U' ∈ greedyChain (activeSet D) V)
    (hUsw : ∃ b ∈ B, DirectlyWantsToSwitch D U' b)
    (hmax : ∀ U ∈ greedyChain (activeSet D) V,
      greedyDepth (activeSet D) U' < greedyDepth (activeSet D) U →
      ∀ b ∈ B, ¬ DirectlyWantsToSwitch D U b) :
    ∃ b' ∈ B,
      leftmostCompatible B U' = some b' ∧
      V.finish ≤ b'.start ∧
      chainEval (D ∪ B) V =
        ((greedyDepth (activeSet D) V - greedyDepth (activeSet D) U' + 1) +
            (chainEval (D ∪ B) b').1,
          (chainEval (D ∪ B) b').2) := by
  induction hd : greedyDepth (activeSet D) V using Nat.strongRecOn generalizing V with
  | ind n ih =>
    have hUleV : greedyDepth (activeSet D) U' ≤ greedyDepth (activeSet D) V :=
      greedyDepth_le_of_mem_greedyChain hUch
    rcases eq_or_lt_of_le hUleV with heq | hlt
    · -- `U' = V`
      have hUV : U' = V := by
        cases h : leftmostCompatible (activeSet D) V with
        | none =>
          rw [greedyChain_of_none h, List.mem_singleton] at hUch; exact hUch
        | some V' =>
          rw [greedyChain_of_some h, List.mem_cons] at hUch
          rcases hUch with rfl | hUV'
          · rfl
          · have h1 := greedyDepth_of_some h
            have h2 := greedyDepth_le_of_mem_greedyChain hUV'
            omega
      subst hUV
      obtain ⟨b', hb'B, hB, hDB⟩ := leftmostCompatible_union_of_switch hUsw
      refine ⟨b', hb'B, hB, leftmostCompatible_start_ge hB, ?_⟩
      rw [chainEval_of_some hDB]
      exact Prod.ext (by omega) rfl
    · -- `d(U') < d(V)`, so `V` does NOT switch and steps to `V' = LC(activeSet D, V)`
      have hVmem : V ∈ greedyChain (activeSet D) V := List.mem_of_head? (greedyChain_head? _ _)
      have hVnosw := hmax V hVmem hlt
      have hlc_eq := leftmostCompatible_union_of_not_switch hVA hVnosw
      cases h : leftmostCompatible (activeSet D) V with
      | none =>
        have h1 := greedyDepth_of_none h
        have h2 : 1 ≤ greedyDepth (activeSet D) U' := by
          rw [greedyDepth_eq_length]
          cases hc : greedyChain (activeSet D) U' with
          | nil => exact absurd hc (chain_ne_nil _ _)
          | cons _ _ => simp
        omega
      | some V' =>
        have hd_eq := greedyDepth_of_some h
        have hV'A : V' ∈ activeSet D := leftmostCompatible_mem h
        have hUch' : U' ∈ greedyChain (activeSet D) V' := by
          rw [greedyChain_of_some h, List.mem_cons] at hUch
          rcases hUch with rfl | hrest
          · omega
          · exact hrest
        have hmax' : ∀ U ∈ greedyChain (activeSet D) V',
            greedyDepth (activeSet D) U' < greedyDepth (activeSet D) U →
            ∀ b ∈ B, ¬ DirectlyWantsToSwitch D U b :=
          fun U hU => hmax U (by rw [greedyChain_of_some h]; exact List.mem_cons_of_mem V hU)
        obtain ⟨b', hb'B, hB, hV'fin, hev'⟩ := ih _ (by omega) hV'A hUch' hmax' rfl
        have hVfin : V.finish ≤ b'.start :=
          le_trans (le_of_lt (leftmostCompatible_finish_lt h)) hV'fin
        refine ⟨b', hb'B, hB, hVfin, ?_⟩
        rw [chainEval_of_some (hlc_eq.trans h), hev']
        exact Prod.ext (by dsimp only; omega) rfl

end ChainCombinatorics

/-! ### Helper Builders: `AVLMap` Sorting & `IntervalMinTree` Construction -/

section HelperBuilders

/-- Every valid `AVLMap` emits its `(key, val)` list in strictly increasing key order. -/
theorem AVLMap.toList_pairwise_lt {κ ν : Type} [LinearOrder κ] {m : AVLMap κ ν} (hv : m.Valid) :
    m.toList.Pairwise (fun p q => p.1 < q.1) := by
  induction m with
  | nil => simp [AVLMap.toList_nil]
  | node k v _ l r ihl ihr =>
    obtain ⟨⟨hol, hor, hl_lt, hr_gt⟩, ⟨_, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := hv
    have hvl : l.Valid := ⟨hol, hcl, hbl⟩
    have hvr : r.Valid := ⟨hor, hcr, hbr⟩
    rw [AVLMap.toList_node, List.pairwise_append]
    refine ⟨ihl hvl, List.pairwise_cons.mpr ⟨?_, ihr hvr⟩, ?_⟩
    · intro p hp
      exact hr_gt p.1 (AVLMap.mem_keys_iff_exists_toList.mpr ⟨p.2, hp⟩)
    · intro p hp q hq
      have hpk : p.1 < k := hl_lt p.1 (AVLMap.mem_keys_iff_exists_toList.mpr ⟨p.2, hp⟩)
      rw [List.mem_cons] at hq
      rcases hq with rfl | hqr
      · exact hpk
      · exact lt_trans hpk (hr_gt q.1 (AVLMap.mem_keys_iff_exists_toList.mpr ⟨q.2, hqr⟩))

/-- Insert a list of `(x, (y, v))` points into an `AVLMap` (for exact `O(k log k)` sorting). -/
@[expose] def insertPointsAVL {κ ν : Type} [LinearOrder κ] :
    List (κ × ν) → AVLMap κ ν → AVLMap κ ν × ℕ
  | [], m => (m, 0)
  | (k, v) :: rest, m =>
    let r1 := m.insertWithCost k v
    let r2 := insertPointsAVL rest r1.1
    (r2.1, r1.2 + r2.2)

/-- Specification and `O(k log k)` visit bound for `insertPointsAVL` on distinct keys. -/
theorem insertPointsAVL_spec {κ ν : Type} [LinearOrder κ] (pts : List (κ × ν)) {m : AVLMap κ ν}
    (hv : m.Valid) (hnd : (pts.map Prod.fst).Nodup)
    (hdisj : ∀ p ∈ pts, p.1 ∉ m.keys) :
    let res := insertPointsAVL pts m
    res.1.Valid ∧
    (∀ p, p ∈ res.1.toList ↔ p ∈ m.toList ∨ p ∈ pts) ∧
    res.1.toList.length = m.toList.length + pts.length ∧
    res.2 ≤ pts.length * (2 * Nat.log 2 (m.keys.card + pts.length + 1) + 1) := by
  induction pts generalizing m with
  | nil => simp [insertPointsAVL, hv]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hk_ntl, hnd_tl⟩ := hnd
    have hk_nm : k ∉ m.keys := hdisj (k, v) (List.mem_cons_self ..)
    have hr1_spec := AVLMap.insertWithCost_spec k v hv
    rcases hr1_def : m.insertWithCost k v with ⟨m1, c1⟩
    dsimp only at hr1_spec; rw [hr1_def] at hr1_spec; dsimp only at hr1_spec
    obtain ⟨hm1_v, hm1_keys, hm1_fk, hm1_oth, hc1⟩ := hr1_spec
    have hdisj_tl : ∀ p ∈ tl, p.1 ∉ m1.keys := fun p hp hm1p => by
      rw [hm1_keys, Finset.mem_insert] at hm1p
      rcases hm1p with heq | hm
      · exact hk_ntl (List.mem_map.mpr ⟨p, hp, heq⟩)
      · exact hdisj p (List.mem_cons_of_mem _ hp) hm
    have hih := ih hm1_v hnd_tl hdisj_tl
    rcases hr2_def : insertPointsAVL tl m1 with ⟨m2, c2⟩
    dsimp only at hih; rw [hr2_def] at hih; dsimp only at hih
    obtain ⟨hm2_v, hm2_mem, hm2_len, hc2⟩ := hih
    have hm1_toList_iff : ∀ p : κ × ν, p ∈ m1.toList ↔ p ∈ m.toList ∨ p = (k, v) := fun p => by
      rw [← (AVLMap.findWithCost_spec p.1 hm1_v).2.1 p.2]
      by_cases hp1 : p.1 = k
      · subst hp1
        rw [hm1_fk, Option.some.injEq]
        constructor
        · intro heq; right; exact Prod.ext rfl heq.symm
        · rintro (hm | heq)
          · exact absurd (AVLMap.mem_keys_iff_exists_toList.mpr ⟨p.2, hm⟩) hk_nm
          · exact (Prod.mk.inj heq).2.symm
      · rw [hm1_oth p.1 hp1, (AVLMap.findWithCost_spec p.1 hv).2.1 p.2]
        constructor
        · exact Or.inl
        · rintro (hm | heq)
          · exact hm
          · exact absurd (Prod.mk.inj heq).1 hp1
    have hnodup_list : ∀ (t : AVLMap κ ν), t.Valid → t.toList.length = t.keys.card := fun t ht => by
      have hpw := AVLMap.toList_pairwise_lt ht
      have hnd_keys : (t.toList.map Prod.fst).Nodup := by
        rw [List.nodup_iff_pairwise_ne]
        exact List.pairwise_map.mpr (hpw.imp fun h => ne_of_lt h)
      have htoFin : (t.toList.map Prod.fst).toFinset = t.keys := by
        ext x
        simp only [List.mem_toFinset, List.mem_map, AVLMap.mem_keys_iff_exists_toList]
        exact ⟨fun ⟨⟨_, y⟩, h1, h2⟩ => ⟨y, h2 ▸ h1⟩, fun ⟨y, h⟩ => ⟨(x, y), h, rfl⟩⟩
      rw [← htoFin, List.toFinset_card_of_nodup hnd_keys, List.length_map]
    have hm1_card : m1.keys.card = m.keys.card + 1 := by
      rw [hm1_keys, Finset.card_insert_of_notMem hk_nm]
    have hlen1 : m1.toList.length = m.toList.length + 1 := by
      rw [hnodup_list m1 hm1_v, hnodup_list m hv, hm1_card]
    have hres_eq : insertPointsAVL ((k, v) :: tl) m = (m2, c1 + c2) := by
      simp only [insertPointsAVL, hr1_def, hr2_def]
    dsimp only
    rw [hres_eq]
    dsimp only
    refine ⟨hm2_v, fun p => ?_, by rw [hm2_len, hlen1, List.length_cons]; omega, ?_⟩
    · rw [hm2_mem, hm1_toList_iff, List.mem_cons]
      tauto
    · have hh : m.cachedHeight ≤ 2 * Nat.log 2 (m.keys.card + 1) := hv.cachedHeight_le_two_mul_log
      have hlog1 : Nat.log 2 (m.keys.card + 1) ≤ Nat.log 2 (m.keys.card + (tl.length + 1) + 1) :=
        Nat.log_mono_right (by omega)
      have hc1' : c1 ≤ 2 * Nat.log 2 (m.keys.card + (tl.length + 1) + 1) + 1 := by omega
      have hcard_eq : m1.keys.card + tl.length + 1 = m.keys.card + (tl.length + 1) + 1 := by
        rw [hm1_card]; omega
      rw [hcard_eq] at hc2
      simp only [List.length_cons]
      nlinarith only [hc1', hc2]

/-- Build an `IntervalMinTree` from a list of intervals with explicit `O(k log k)` visit count. -/
@[expose] def buildIntervalMinTreeWithCost {α : Type} [LinearOrder α] :
    List (Interval α) → IntervalMinTree α × ℕ
  | [] => (IntervalMinTree.empty, 1)
  | I :: rest =>
    let r := buildIntervalMinTreeWithCost rest
    let h := r.1.cachedHeight
    (IntervalMinTree.insert I r.1, r.2 + h + 2)

/-- Specification and `O(k log k)` visit bound for `buildIntervalMinTreeWithCost`. -/
theorem buildIntervalMinTreeWithCost_spec {α : Type} [LinearOrder α] (l : List (Interval α)) :
    let res := buildIntervalMinTreeWithCost l
    res.1.Valid ∧
    res.1.intervalSet = l.toFinset ∧
    res.2 ≤ l.length * (2 * Nat.log 2 (l.length + 1) + 2) + 1 := by
  induction l with
  | nil =>
    simp [buildIntervalMinTreeWithCost, IntervalMinTree.valid_empty,
      IntervalMinTree.intervalSet_empty]
  | cons I rest ih =>
    obtain ⟨hv, hset, hc⟩ := ih
    simp only [buildIntervalMinTreeWithCost, List.toFinset_cons, List.length_cons]
    refine ⟨IntervalMinTree.valid_insert hv I, ?_, ?_⟩
    · rw [IntervalMinTree.intervalSet_insert, hset]
    · have hh : (buildIntervalMinTreeWithCost rest).1.cachedHeight ≤
          2 * Nat.log 2 ((buildIntervalMinTreeWithCost rest).1.intervalSet.card + 1) := by
        have h1 := hv.cachedHeight_le_two_mul_log
        rwa [IntervalMinTree.card_elements_eq] at h1
      have hcard : (buildIntervalMinTreeWithCost rest).1.intervalSet.card ≤ rest.length := by
        rw [hset]; exact List.toFinset_card_le rest
      have hlog1 : Nat.log 2 ((buildIntervalMinTreeWithCost rest).1.intervalSet.card + 1) ≤
          Nat.log 2 (rest.length + 1 + 1) := Nat.log_mono_right (by omega)
      have hlog2 : Nat.log 2 (rest.length + 1) ≤ Nat.log 2 (rest.length + 1 + 1) :=
        Nat.log_mono_right (by omega)
      have hc' : (buildIntervalMinTreeWithCost rest).2 ≤
          rest.length * (2 * Nat.log 2 (rest.length + 1 + 1) + 2) + 1 :=
        hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)
      nlinarith only [hh, hlog1, hc']

end HelperBuilders

/-! ### 2D Switch Tree Construction & Binary Search for Deepest Switch -/

section SwitchTreeSection

variable {α : Type} [LinearOrder α]

/-- Collect all `≤ 2 * bs.length` same-layer `SwitchRect`s for a list of buffer intervals `bs`. -/
@[expose] def collectSwitchRectsWithCost (g : GreedyETT α) :
    List (Interval α) → List SwitchRect × ℕ
  | [] => ([], 0)
  | b :: bs =>
    let r1 := directSwitchRangesWithCost b g
    let r2 := collectSwitchRectsWithCost g bs
    (r1.1 ++ r2.1, r1.2 + r2.2)

/-- Exact specification and `O(|bs| * log³ nextId)` bound for `collectSwitchRectsWithCost`. -/
theorem collectSwitchRectsWithCost_spec {D : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet D)) (bs : List (Interval α)) :
    let res := collectSwitchRectsWithCost g bs
    res.1.length ≤ 2 * bs.length ∧
    (∀ V ∈ activeSet D, ∀ preV d',
      (greedyFullTour (activeSet D))[preV]? = some (.enter V) →
      ((∃ r ∈ res.1, d' ≤ r.depth ∧ r.depth ≤ greedyDepth (activeSet D) V ∧
          r.preLo ≤ preV ∧ preV ≤ r.postHi) ↔
       ∃ b ∈ bs, ∃ U ∈ greedyChain (activeSet D) V,
         d' ≤ greedyDepth (activeSet D) U ∧ DirectlyWantsToSwitch D U b)) ∧
    res.2 ≤ bs.length * (150 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 3) := by
  induction bs with
  | nil => simp [collectSwitchRectsWithCost]
  | cons b bs ih =>
    obtain ⟨hlen1, hiff1, hc1⟩ := directSwitchRangesWithCost_spec hr b
    obtain ⟨hlen2, hiff2, hc2⟩ := ih
    simp only [collectSwitchRectsWithCost, List.length_append, List.length_cons]
    refine ⟨by omega, fun V hVA preV d' hpreV => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro ⟨r, h1 | h2, hcond⟩
        · obtain ⟨U, hUch, hUd, hUsw⟩ := (hiff1 V hVA preV d' hpreV).mp ⟨r, h1, hcond⟩
          exact ⟨b, Or.inl rfl, U, hUch, hUd, hUsw⟩
        · obtain ⟨b', hb', U, hUch, hUd, hUsw⟩ := (hiff2 V hVA preV d' hpreV).mp ⟨r, h2, hcond⟩
          exact ⟨b', Or.inr hb', U, hUch, hUd, hUsw⟩
      · rintro ⟨b', rfl | hb', U, hUch, hUd, hUsw⟩
        · obtain ⟨r, hr1, hcond⟩ := (hiff1 V hVA preV d' hpreV).mpr ⟨U, hUch, hUd, hUsw⟩
          exact ⟨r, Or.inl hr1, hcond⟩
        · obtain ⟨r, hr2, hcond⟩ := (hiff2 V hVA preV d' hpreV).mpr ⟨b', hb', U, hUch, hUd, hUsw⟩
          exact ⟨r, Or.inr hr2, hcond⟩
    · nlinarith only [hc1, hc2]

/-- Encode `rects` (length `k`) as distinct-`x` 2D points
`(r.depth * (k + 1) + idx, OrderDual.toDual r.preLo, OrderDual.toDual r.postHi)`. -/
@[expose] def encodeSwitchRects (rects : List SwitchRect) :
    List (ℕ × OrderDual ℕ × OrderDual ℕ) :=
  let k := rects.length
  rects.zipIdx.map fun ⟨r, idx⟩ =>
    (r.depth * (k + 1) + idx, OrderDual.toDual r.preLo, OrderDual.toDual r.postHi)

private theorem encodeSwitchRects_nodup_fst (rects : List SwitchRect) :
    ((encodeSwitchRects rects).map Prod.fst).Nodup := by
  unfold encodeSwitchRects
  rw [List.map_map, List.nodup_iff_injective_getElem]
  intro i j hij
  simp only [List.getElem_map, Function.comp_apply, List.getElem_zipIdx, zero_add] at hij
  have hi : i.1 < rects.length + 1 := by
    have h := i.2; simp only [List.length_map, List.length_zipIdx] at h; omega
  have hj : j.1 < rects.length + 1 := by
    have h := j.2; simp only [List.length_map, List.length_zipIdx] at h; omega
  have hmod := congrArg (· % (rects.length + 1)) hij
  simp only [Nat.mul_add_mod_self_right] at hmod
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
  exact Fin.ext hmod

/-- Build the static 2D switch range tree from buffer `B` and `GreedyETT` `g`. -/
@[expose] def buildSwitchTreeWithCost (B : Finset (Interval α)) (g : GreedyETT α) :
    (RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ) × ℕ) × ℕ :=
  let bufList := B.sort (· ≤ ·)
  let rc := collectSwitchRectsWithCost g bufList
  let k := rc.1.length
  let pts := encodeSwitchRects rc.1
  let sortedMap := insertPointsAVL pts .nil
  let rt := RangeTree2D.buildWithCost sortedMap.1.toList
  ((rt.1, k), rc.2 + sortedMap.2 + rt.2)

/-- Query whether `V` (at Euler-tour index `preV`, depth `dV`) has a switching ancestor at depth
`≥ d'` using `RangeTree2D.rangeXGeYWithCost` in `O(log² (numRects + 2))` visits. -/
@[expose] def hasSwitchAtDepthWithCost
    (rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)) (numRects preV dV d' : ℕ) : Bool × ℕ :=
  let q := rt.rangeXGeYWithCost (d' * (numRects + 1)) (dV * (numRects + 1) + numRects)
    (OrderDual.toDual preV)
  match q.1 with
  | none => (false, q.2)
  | some v => (decide (preV ≤ OrderDual.ofDual v), q.2)

/-- Representation invariant for a built 2D switch tree over `(D, B, g)`. -/
@[expose] def SwitchTreeRep (D B : Finset (Interval α))
    (rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)) (numRects : ℕ) : Prop :=
  rt.Valid ∧
  rt.toList.length = numRects ∧
  numRects ≤ 2 * B.card ∧
  rt.height ≤ Nat.log 2 numRects + 2 ∧
  (∀ V ∈ activeSet D, ∀ preV d',
    (greedyFullTour (activeSet D))[preV]? = some (.enter V) →
    ((hasSwitchAtDepthWithCost rt numRects preV (greedyDepth (activeSet D) V) d').1 = true ↔
     ∃ b ∈ B, ∃ U ∈ greedyChain (activeSet D) V,
       d' ≤ greedyDepth (activeSet D) U ∧ DirectlyWantsToSwitch D U b))

/-- Exact specification and `O((|B| + 1) * log³ N)` build cost for `buildSwitchTreeWithCost`. -/
theorem buildSwitchTreeWithCost_spec {D B : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet D)) :
    let res := buildSwitchTreeWithCost B g
    let L := Nat.log 2 (g.tour.nextId + 2 * B.card + 4) + 1
    SwitchTreeRep D B res.1.1 res.1.2 ∧
    res.2 ≤ 225 * (B.card + 1) * L ^ 3 := by
  set bufList := B.sort (· ≤ ·)
  have hrc_spec := collectSwitchRectsWithCost_spec hr bufList
  rcases hrc_def : collectSwitchRectsWithCost g bufList with ⟨rects, cRec⟩
  dsimp only at hrc_spec; rw [hrc_def] at hrc_spec; dsimp only at hrc_spec
  obtain ⟨hk_le, hrec_iff, hcRec⟩ := hrc_spec
  have hbuf_len : bufList.length = B.card := Finset.length_sort _
  have hmem_buf : ∀ b, b ∈ bufList ↔ b ∈ B := fun b => Finset.mem_sort _
  set k := rects.length
  set pts := encodeSwitchRects rects
  have hpts_len : pts.length = k := by simp [pts, encodeSwitchRects, k]
  have hnd_pts := encodeSwitchRects_nodup_fst rects
  have hmap_spec :=
    insertPointsAVL_spec pts AVLMap.valid_nil hnd_pts (fun _ _ => Finset.notMem_empty _)
  rcases hmap_def : insertPointsAVL pts .nil with ⟨sMap, cSort⟩
  dsimp only at hmap_spec; rw [hmap_def] at hmap_spec; dsimp only at hmap_spec
  obtain ⟨hsMap_v, hsMap_mem, hsMap_len, hcSort⟩ := hmap_spec
  simp only [AVLMap.toList_nil, List.not_mem_nil, false_or] at hsMap_mem
  simp only [AVLMap.toList_nil, List.length_nil, zero_add] at hsMap_len
  have hpw := AVLMap.toList_pairwise_lt hsMap_v
  rcases hrt_def : RangeTree2D.buildWithCost sMap.toList with ⟨rt, cRt⟩
  have hrt_eq : rt = RangeTree2D.build sMap.toList := by
    rw [RangeTree2D.build_eq_fst, hrt_def]
  have hcRt_eq : cRt = RangeTree2D.buildVisits sMap.toList := by
    rw [RangeTree2D.buildVisits_eq_snd, hrt_def]
  obtain ⟨hrt_v, hrt_tl, _, _⟩ := RangeTree2D.build_spec sMap.toList hpw
  have hrt_h := RangeTree2D.height_build_le sMap.toList
  have hrt_c := RangeTree2D.buildVisits_le sMap.toList hpw
  rw [← hrt_eq] at hrt_v hrt_tl hrt_h; rw [← hcRt_eq] at hrt_c
  have hlen_rt : rt.toList.length = k := by rw [hrt_tl, hsMap_len, hpts_len]
  have hres_eq : buildSwitchTreeWithCost B g = ((rt, k), cRec + cSort + cRt) := by
    simp only [buildSwitchTreeWithCost, bufList, hrc_def, k, pts, hmap_def, hrt_def]
  dsimp only; rw [hres_eq]; dsimp only
  refine ⟨⟨hrt_v, hlen_rt, by omega, by rwa [hsMap_len, hpts_len] at hrt_h, ?_⟩, ?_⟩
  · intro V hVA preV d' hpreV
    have hq_spec := RangeTree2D.rangeXGeYWithCost_spec
      (d' * (k + 1)) (greedyDepth (activeSet D) V * (k + 1) + k) (OrderDual.toDual preV) hrt_v
    have hfst : (hasSwitchAtDepthWithCost rt k preV (greedyDepth (activeSet D) V) d').1 =
        match (rt.rangeXGeYWithCost (d' * (k + 1)) (greedyDepth (activeSet D) V * (k + 1) + k)
            (OrderDual.toDual preV)).1 with
        | none => false
        | some v => decide (preV ≤ OrderDual.ofDual v) := by
      unfold hasSwitchAtDepthWithCost
      dsimp only
      cases (rt.rangeXGeYWithCost (d' * (k + 1)) (greedyDepth (activeSet D) V * (k + 1) + k)
        (OrderDual.toDual preV)).1 <;> rfl
    set flt := rt.toList.filter (fun p =>
      decide (d' * (k + 1) ≤ p.1 ∧ p.1 ≤ greedyDepth (activeSet D) V * (k + 1) + k ∧
        OrderDual.toDual preV ≤ p.2.1))
    have hbool_iff :
        (match (rt.rangeXGeYWithCost (d' * (k + 1)) (greedyDepth (activeSet D) V * (k + 1) + k)
            (OrderDual.toDual preV)).1 with
          | none => false
          | some v => decide (preV ≤ OrderDual.ofDual v)) = true ↔
        ∃ p ∈ flt, preV ≤ OrderDual.ofDual p.2.2 := by
      rw [hq_spec.1]
      cases hlm : listOptMin (flt.map (fun p => some p.2.2)) with
      | none =>
        simp only [Bool.false_eq_true, false_iff, not_exists]
        rintro p ⟨hp, _⟩
        have hnone := listOptMin_eq_none_iff.mp hlm (some p.2.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
        cases hnone
      | some v =>
        simp only [decide_eq_true_eq]
        obtain ⟨hmem, hmin⟩ := listOptMin_eq_some_iff.mp hlm
        constructor
        · intro hle
          rw [List.mem_map] at hmem; obtain ⟨p, hp, hpeq⟩ := hmem; cases hpeq; exact ⟨p, hp, hle⟩
        · rintro ⟨p, hp, hle⟩
          exact le_trans hle (hmin p.2.2 (List.mem_map.mpr ⟨p, hp, rfl⟩))
    rw [hfst, hbool_iff]
    -- Relate `∃ p ∈ flt, ...` with `∃ r ∈ rects, ...`
    have hflt_iff : (∃ p ∈ flt, preV ≤ OrderDual.ofDual p.2.2) ↔
        ∃ r ∈ rects, d' ≤ r.depth ∧ r.depth ≤ greedyDepth (activeSet D) V ∧
          r.preLo ≤ preV ∧ preV ≤ r.postHi := by
      constructor
      · rintro ⟨p, hp, hpost⟩
        rw [List.mem_filter] at hp
        obtain ⟨hpmem, hcond⟩ := hp
        simp only [decide_eq_true_eq] at hcond
        rw [hrt_tl, hsMap_mem] at hpmem
        simp only [pts, encodeSwitchRects, List.mem_map] at hpmem
        obtain ⟨⟨r, idx⟩, hzip, rfl⟩ := hpmem
        dsimp only at hcond hpost
        have hget := List.mem_zipIdx hzip
        have hidx_lt : idx < rects.length := by omega
        have hr_mem : r ∈ rects := by
          have heq : rects[idx] = r := by simpa using hget.2.2.symm
          exact heq ▸ List.getElem_mem hidx_lt
        have hd_lo : d' ≤ r.depth := by
          by_contra hlt
          have h2 : (r.depth + 1) * (k + 1) ≤ d' * (k + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h2
          dsimp only [k] at h2 hcond
          omega
        have hd_hi : r.depth ≤ greedyDepth (activeSet D) V := by
          by_contra hgt
          have h2 : (greedyDepth (activeSet D) V + 1) * (k + 1) ≤ r.depth * (k + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h2
          dsimp only [k] at h2 hcond
          omega
        exact ⟨r, hr_mem, hd_lo, hd_hi, hcond.2.2, hpost⟩
      · rintro ⟨r, hr_mem, hd_lo, hd_hi, hpre, hpost⟩
        obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hr_mem
        have hzip : (r, idx) ∈ rects.zipIdx := by
          have := List.getElem_mem (l := rects.zipIdx) (n := idx)
            (by rw [List.length_zipIdx]; exact hidx_lt)
          simpa [hget] using this
        let p : ℕ × OrderDual ℕ × OrderDual ℕ :=
          (r.depth * (k + 1) + idx, OrderDual.toDual r.preLo, OrderDual.toDual r.postHi)
        have hp_pts : p ∈ pts := List.mem_map.mpr ⟨(r, idx), hzip, rfl⟩
        have hp_rt : p ∈ rt.toList := by rw [hrt_tl, hsMap_mem]; exact hp_pts
        refine ⟨p, List.mem_filter.mpr ⟨hp_rt, decide_eq_true ⟨?_, ?_, hpre⟩⟩, hpost⟩
        · exact (Nat.mul_le_mul_right (k + 1) hd_lo).trans (Nat.le_add_right _ _)
        · exact Nat.add_le_add (Nat.mul_le_mul_right (k + 1) hd_hi) (by omega)
    rw [hflt_iff, hrec_iff V hVA preV d' hpreV]
    constructor
    · rintro ⟨b, hb, U, hU⟩; exact ⟨b, (hmem_buf b).mp hb, U, hU⟩
    · rintro ⟨b, hb, U, hU⟩; exact ⟨b, (hmem_buf b).mpr hb, U, hU⟩
  · -- Cost bound: `cRec + cSort + cRt ≤ 225 * (B.card + 1) * L ^ 3`
    set L := Nat.log 2 (g.tour.nextId + 2 * B.card + 4) + 1
    have hL1 : 1 ≤ L := by omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hLcu : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hLsq]
    have hlog_g : Nat.log 2 (g.tour.nextId + 2) + 1 ≤ L :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hcu_g : (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hlog_g 3
    have hcRec' : cRec ≤ B.card * (150 * L ^ 3) := by
      rw [hbuf_len] at hcRec
      exact hcRec.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 150 hcu_g))
    have hlog_k1 : Nat.log 2 (k + 1) + 1 ≤ L :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hlog_k : Nat.log 2 k + 1 ≤ L :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hcSort' : cSort ≤ 2 * B.card * (2 * L + 1) := by
      simp only [AVLMap.keys_nil, Finset.card_empty, zero_add, hpts_len] at hcSort
      exact hcSort.trans (Nat.mul_le_mul (by omega) (by omega))
    have hcRt' : cRt ≤ (L + 1) * (8 * B.card * (L + 3) + 2) := by
      rw [hsMap_len, hpts_len] at hrt_c
      exact hrt_c.trans (Nat.mul_le_mul (by omega) (by
        have h1 : 4 * k * (Nat.log 2 k + 4) ≤ 8 * B.card * (L + 3) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega))
    have hsort_bd : 2 * B.card * (2 * L + 1) ≤ 6 * B.card * L ^ 3 := by
      have h1 : 2 * L + 1 ≤ 3 * L ^ 3 := by nlinarith only [hL1, hLsq, hLcu]
      calc 2 * B.card * (2 * L + 1) ≤ 2 * B.card * (3 * L ^ 3) := Nat.mul_le_mul_left _ h1
        _ = 6 * B.card * L ^ 3 := by ring
    have hrt_bd : (L + 1) * (8 * B.card * (L + 3) + 2) ≤ 64 * (B.card + 1) * L ^ 3 := by
      have h1 : L + 1 ≤ 2 * L := by omega
      have h2 : L + 3 ≤ 4 * L := by omega
      have h3 : 8 * B.card * (L + 3) + 2 ≤ 32 * (B.card + 1) * L ^ 2 := by
        have hm := Nat.mul_le_mul_left (8 * B.card) h2
        have h4 : 32 * B.card * L ≤ 32 * B.card * L ^ 2 :=
          Nat.mul_le_mul_left (32 * B.card) hLsq
        have h5 : 2 ≤ 32 * L ^ 2 := by nlinarith only [hL1, hLsq]
        nlinarith only [hm, h4, h5]
      calc (L + 1) * (8 * B.card * (L + 3) + 2)
          ≤ (2 * L) * (32 * (B.card + 1) * L ^ 2) := Nat.mul_le_mul h1 h3
        _ = 64 * (B.card + 1) * L ^ 3 := by ring
    nlinarith only [hcRec', hcSort', hsort_bd, hcRt', hrt_bd]

/-- Visit bound for a single `hasSwitchAtDepthWithCost` query. -/
theorem hasSwitchAtDepthWithCost_cost {D B : Finset (Interval α)}
    {rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)} {numRects : ℕ}
    (hsr : SwitchTreeRep D B rt numRects) (preV dV d' : ℕ) :
    (hasSwitchAtDepthWithCost rt numRects preV dV d').2 ≤
      30 * (Nat.log 2 (numRects + 2) + 1) ^ 2 := by
  obtain ⟨hv, hlen, _, hh, _⟩ := hsr
  have hc := (RangeTree2D.rangeXGeYWithCost_spec (d' * (numRects + 1))
    (dV * (numRects + 1) + numRects) (OrderDual.toDual preV) hv).2
  unfold hasSwitchAtDepthWithCost
  have hcost_eq :
      (match (rt.rangeXGeYWithCost (d' * (numRects + 1)) (dV * (numRects + 1) + numRects)
          (OrderDual.toDual preV)).1 with
        | none => (false, (rt.rangeXGeYWithCost (d' * (numRects + 1))
            (dV * (numRects + 1) + numRects) (OrderDual.toDual preV)).2)
        | some v => (decide (preV ≤ OrderDual.ofDual v), (rt.rangeXGeYWithCost (d' * (numRects + 1))
            (dV * (numRects + 1) + numRects) (OrderDual.toDual preV)).2)).2 =
      (rt.rangeXGeYWithCost (d' * (numRects + 1)) (dV * (numRects + 1) + numRects)
        (OrderDual.toDual preV)).2 := by
    cases (rt.rangeXGeYWithCost (d' * (numRects + 1)) (dV * (numRects + 1) + numRects)
      (OrderDual.toDual preV)).1 <;> rfl
  rw [hcost_eq]
  rw [hlen] at hc
  have hlog : Nat.log 2 numRects ≤ Nat.log 2 (numRects + 2) := Nat.log_mono_right (by omega)
  set K := Nat.log 2 (numRects + 2) + 1
  have hK1 : 1 ≤ K := by omega
  have h1 : 2 * rt.height + 2 ≤ 6 * K := by omega
  have h2 : Nat.log 2 numRects + 5 ≤ 5 * K := by omega
  have hm := Nat.mul_le_mul h1 h2
  nlinarith only [hc, hm]

/-- Binary search helper finding max `d ∈ [lo, hi]` with `hasSwitchAtDepthWithCost ... d = true`. -/
@[expose] def bsearchSwitchAux
    (rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)) (numRects preV dV : ℕ) :
    ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo, 0)
  | fuel + 1, lo, hi =>
    if hi ≤ lo then (lo, 0)
    else
      let mid := (lo + hi + 1) / 2
      let q := hasSwitchAtDepthWithCost rt numRects preV dV mid
      if q.1 then
        let r := bsearchSwitchAux rt numRects preV dV fuel mid hi
        (r.1, q.2 + r.2)
      else
        let r := bsearchSwitchAux rt numRects preV dV fuel lo (mid - 1)
        (r.1, q.2 + r.2)

private theorem bsearchSwitchAux_spec
    (rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)) (numRects preV dV : ℕ)
    (P : ℕ → Prop)
    (hQ : ∀ d, (hasSwitchAtDepthWithCost rt numRects preV dV d).1 = true ↔ P d)
    (hanti : ∀ d₁ d₂, d₁ ≤ d₂ → P d₂ → P d₁)
    (C : ℕ) (hC : ∀ d, (hasSwitchAtDepthWithCost rt numRects preV dV d).2 ≤ C) :
    ∀ fuel lo hi, lo ≤ hi → hi - lo < 2 ^ fuel →
      P lo → (∀ d, hi < d → ¬ P d) →
      let r := bsearchSwitchAux rt numRects preV dV fuel lo hi
      lo ≤ r.1 ∧ r.1 ≤ hi ∧ P r.1 ∧ (∀ d, r.1 < d → ¬ P d) ∧ r.2 ≤ fuel * C := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle hspan hPlo hPhi
    have heq : lo = hi := by simp at hspan; omega
    subst heq
    simp only [bsearchSwitchAux, Nat.zero_mul]
    exact ⟨le_rfl, le_rfl, hPlo, hPhi, le_rfl⟩
  | succ fuel ih =>
    intro lo hi hle hspan hPlo hPhi
    simp only [bsearchSwitchAux]
    split_ifs with hge hqm
    · have heq : lo = hi := by omega
      subst heq
      exact ⟨le_rfl, le_rfl, hPlo, hPhi, Nat.zero_le _⟩
    · set mid := (lo + hi + 1) / 2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      have hcq := hC mid
      have hPmid : P mid := (hQ mid).mp hqm
      obtain ⟨h1, h2, h3, h4, hc⟩ := ih mid hi (by omega) (by omega) hPmid hPhi
      exact ⟨by omega, h2, h3, h4, by nlinarith only [hcq, hc]⟩
    · set mid := (lo + hi + 1) / 2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      have hcq := hC mid
      have hNPmid : ∀ d, mid - 1 < d → ¬ P d := fun d hd hPd =>
        hqm ((hQ mid).mpr (hanti mid d (by omega) hPd))
      obtain ⟨h1, h2, h3, h4, hc⟩ := ih lo (mid - 1) (by omega) (by omega) hPlo hNPmid
      exact ⟨h1, by omega, h3, h4, by nlinarith only [hcq, hc]⟩

/-- Find the deepest switching depth `dMax ∈ [1, dV]` for `V` (or `none` if no ancestor switches)
in `O(log dV * log² (numRects + 2))` visits. -/
@[expose] def findDeepestSwitchWithCost
    (rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)) (numRects preV dV : ℕ) : Option ℕ × ℕ :=
  let q1 := hasSwitchAtDepthWithCost rt numRects preV dV 1
  if q1.1 then
    let bs := bsearchSwitchAux rt numRects preV dV (Nat.log 2 dV + 1) 1 dV
    (some bs.1, q1.2 + bs.2)
  else
    (none, q1.2)

/-- Exact specification and `O(log dV * log² (numRects + 2))` visit bound for
`findDeepestSwitchWithCost`. -/
theorem findDeepestSwitchWithCost_spec {D B : Finset (Interval α)}
    {rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)} {numRects : ℕ}
    (hsr : SwitchTreeRep D B rt numRects) {V : Interval α} (hVA : V ∈ activeSet D)
    {preV : ℕ} (hpreV : (greedyFullTour (activeSet D))[preV]? = some (.enter V)) :
    let dV := greedyDepth (activeSet D) V
    let res := findDeepestSwitchWithCost rt numRects preV dV
    (res.1 = none →
      ∀ U ∈ greedyChain (activeSet D) V, ∀ b ∈ B, ¬ DirectlyWantsToSwitch D U b) ∧
    (∀ dMax, res.1 = some dMax →
      1 ≤ dMax ∧ dMax ≤ dV ∧
      (∃ U ∈ greedyChain (activeSet D) V,
        greedyDepth (activeSet D) U = dMax ∧ ∃ b ∈ B, DirectlyWantsToSwitch D U b) ∧
      (∀ U ∈ greedyChain (activeSet D) V,
        dMax < greedyDepth (activeSet D) U → ∀ b ∈ B, ¬ DirectlyWantsToSwitch D U b)) ∧
    res.2 ≤ (Nat.log 2 dV + 2) * (30 * (Nat.log 2 (numRects + 2) + 1) ^ 2) := by
  set dV := greedyDepth (activeSet D) V
  have hdV_pos : 1 ≤ dV := by
    dsimp only [dV]; rw [greedyDepth_eq_length]
    cases hc : greedyChain (activeSet D) V with
    | nil => exact absurd hc (chain_ne_nil _ _)
    | cons _ _ => simp
  let P : ℕ → Prop := fun d =>
    ∃ b ∈ B, ∃ U ∈ greedyChain (activeSet D) V,
      d ≤ greedyDepth (activeSet D) U ∧ DirectlyWantsToSwitch D U b
  have hQ : ∀ d, (hasSwitchAtDepthWithCost rt numRects preV dV d).1 = true ↔ P d :=
    fun d => hsr.2.2.2.2 V hVA preV d hpreV
  have hanti : ∀ d₁ d₂, d₁ ≤ d₂ → P d₂ → P d₁ := fun d₁ d₂ hle ⟨b, hb, U, hU, hUd, hsw⟩ =>
    ⟨b, hb, U, hU, le_trans hle hUd, hsw⟩
  have hPhi : ∀ d, dV < d → ¬ P d := fun d hd ⟨_, _, U, hU, hUd, _⟩ => by
    have := greedyDepth_le_of_mem_greedyChain hU
    omega
  have hC : ∀ d, (hasSwitchAtDepthWithCost rt numRects preV dV d).2 ≤
      30 * (Nat.log 2 (numRects + 2) + 1) ^ 2 :=
    fun d => hasSwitchAtDepthWithCost_cost hsr preV dV d
  have hspan : dV - 1 < 2 ^ (Nat.log 2 dV + 1) := by
    have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two dV
    omega
  unfold findDeepestSwitchWithCost
  dsimp only
  by_cases hq1 : (hasSwitchAtDepthWithCost rt numRects preV dV 1).1 = true
  · simp only [hq1, ↓reduceIte]
    have hP1 : P 1 := (hQ 1).mp hq1
    obtain ⟨hlo, hhi, hPmax, hNgt, hcbs⟩ :=
      bsearchSwitchAux_spec rt numRects preV dV P hQ hanti _ hC
        (Nat.log 2 dV + 1) 1 dV hdV_pos hspan hP1 hPhi
    refine ⟨fun h => (by cases h), fun dMax hdMax => ?_, ?_⟩
    · simp only [Option.some.injEq] at hdMax
      subst hdMax
      obtain ⟨b, hb, U, hUch, hUd_ge, hUsw⟩ := hPmax
      have hUd_eq : greedyDepth (activeSet D) U =
          (bsearchSwitchAux rt numRects preV dV (Nat.log 2 dV + 1) 1 dV).1 := by
        by_contra hne
        exact hNgt (greedyDepth (activeSet D) U) (by omega) ⟨b, hb, U, hUch, le_rfl, hUsw⟩
      refine ⟨hlo, hhi, ⟨U, hUch, hUd_eq, b, hb, hUsw⟩, fun U' hU'ch hgt b' hb' hsw' => ?_⟩
      exact hNgt (greedyDepth (activeSet D) U') hgt ⟨b', hb', U', hU'ch, le_rfl, hsw'⟩
    · have hc1 := hC 1; nlinarith only [hc1, hcbs]
  · have hq1f : (hasSwitchAtDepthWithCost rt numRects preV dV 1).1 = false :=
      Bool.eq_false_iff.mpr hq1
    simp only [hq1f, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun _ U hUch b hb hsw => ?_, fun _ h => (by cases h), ?_⟩
    · have hUd : 1 ≤ greedyDepth (activeSet D) U := by
        rw [greedyDepth_eq_length]
        cases hc : greedyChain (activeSet D) U with
        | nil => exact absurd hc (chain_ne_nil _ _)
        | cons _ _ => simp
      exact hq1 ((hQ 1).mpr ⟨b, hb, U, hUch, hUd, hsw⟩)
    · have hc1 := hC 1
      have hmul : 1 ≤ Nat.log 2 dV + 2 := by omega
      nlinarith only [hc1, hmul]

end SwitchTreeSection

/-! ### `SwitchOracle`, Buffer DP Sweep & `evalPartWithCost` -/

section BufferDP

/-- Exact §2.4 switching oracle & buffer DP state for a decremental part `D` with buffer `B`. -/
structure SwitchOracle (α : Type) [LinearOrder α] where
  /-- Static 2D range tree over the `≤ 2 * |B|` same-layer Euler-tour rectangles. -/
  rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)
  /-- Number of indexed switching rectangles (`rt.toList.length`). -/
  numRects : ℕ
  /-- Dynamic `IntervalMinTree` indexing the buffer `B`. -/
  bufTree : IntervalMinTree α
  /-- Exact `(count, exit)` DP map over `B` in `D ∪ B`. -/
  dpMap : AVLMap (Interval α) (ℕ × Interval α)

variable {α : Type} [LinearOrder α]

/-- Representation invariant for `SwitchOracle`. -/
@[expose] def SwitchOracle.Rep (D B : Finset (Interval α)) (o : SwitchOracle α) : Prop :=
  SwitchTreeRep D B o.rt o.numRects ∧
  o.bufTree.Valid ∧
  o.bufTree.intervalSet = B ∧
  o.dpMap.Valid ∧
  o.dpMap.keys = B ∧
  (∀ b ∈ B, (o.dpMap.findWithCost b).1 = some (chainEval (D ∪ B) b))

/-- Evaluate `chainEval (D ∪ B) V` for an active interval `V ∈ activeSet D` using `g`, the 2D
switch tree `(rt, numRects)`, `bufTree`, and a partial `dpMap` already containing every `b ∈ B`
with `V.finish ≤ b.start`, in `O(log³ N)` visits. -/
@[expose] def evalFromActiveWithCost (V : Interval α) (g : GreedyETT α)
    (rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)) (numRects : ℕ)
    (bufTree : IntervalMinTree α) (dpMap : AVLMap (Interval α) (ℕ × Interval α)) :
    (ℕ × Interval α) × ℕ :=
  let pp := g.prePostWithCost V
  let dep := g.depthWithCost V
  match pp.1, dep.1 with
  | some (preV, _), some dV =>
    let fsw := findDeepestSwitchWithCost rt numRects preV dV
    match fsw.1 with
    | none =>
      let ex := g.exitWithCost V
      ((dV, ex.1.getD V), pp.2 + dep.2 + fsw.2 + ex.2)
    | some dMax =>
      let anc := g.levelAncestorWithCost V dMax
      match anc.1 with
      | none => ((dV, V), pp.2 + dep.2 + fsw.2 + anc.2)
      | some U =>
        let qB := bufTree.queryLC U
        match qB.1 with
        | none => ((dV, V), pp.2 + dep.2 + fsw.2 + anc.2 + qB.2)
        | some b' =>
          let dp := dpMap.findWithCost b'
          match dp.1 with
          | none => ((dV, V), pp.2 + dep.2 + fsw.2 + anc.2 + qB.2 + dp.2)
          | some (cnt, ex) =>
            (((dV - dMax + 1) + cnt, ex), pp.2 + dep.2 + fsw.2 + anc.2 + qB.2 + dp.2)
  | _, _ => ((1, V), pp.2 + dep.2)

/-- Exact specification and `O(log³ N)` visit bound for `evalFromActiveWithCost`. -/
theorem evalFromActiveWithCost_spec {D B : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet D))
    {rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)} {numRects : ℕ}
    (hsr : SwitchTreeRep D B rt numRects)
    {bufTree : IntervalMinTree α} (hbv : bufTree.Valid) (hbs : bufTree.intervalSet = B)
    {dpMap : AVLMap (Interval α) (ℕ × Interval α)} (hdv : dpMap.Valid) (hdk : dpMap.keys ⊆ B)
    {V : Interval α} (hVA : V ∈ activeSet D)
    (hdp : ∀ b ∈ B, V.finish ≤ b.start → (dpMap.findWithCost b).1 = some (chainEval (D ∪ B) b)) :
    let res := evalFromActiveWithCost V g rt numRects bufTree dpMap
    let L := Nat.log 2 (g.tour.nextId + 2 * B.card + 4) + 1
    res.1 = chainEval (D ∪ B) V ∧
    res.2 ≤ 175 * L ^ 3 := by
  set L := Nat.log 2 (g.tour.nextId + 2 * B.card + 4) + 1
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hLcu : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hLsq]
  have hlog_g : Nat.log 2 (g.tour.nextId + 2) + 1 ≤ L :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hsq_g : (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hlog_g 2
  have hnum_le : numRects ≤ 2 * B.card := hsr.2.2.1
  have hlog_r : Nat.log 2 (numRects + 2) + 1 ≤ L :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hsq_r : (Nat.log 2 (numRects + 2) + 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hlog_r 2
  have hdV_le_nid : greedyDepth (activeSet D) V ≤ g.tour.nextId := by
    have h1 : greedyDepth (activeSet D) V ≤ (activeSet D).card := by
      have hnd := greedyChain_nodup (activeSet D) V
      have hsub : (greedyChain (activeSet D) V).toFinset ⊆ activeSet D := by
        intro X hX
        exact greedyChain_subset hVA X (List.mem_toFinset.mp hX)
      calc greedyDepth (activeSet D) V = (greedyChain (activeSet D) V).length := rfl
        _ = (greedyChain (activeSet D) V).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (activeSet D).card := Finset.card_le_card hsub
    exact h1.trans hr.card_le_nextId
  have hlog_dV : Nat.log 2 (greedyDepth (activeSet D) V) + 2 ≤ 2 * L := by
    have h1 : Nat.log 2 (greedyDepth (activeSet D) V) ≤
        Nat.log 2 (g.tour.nextId + 2 * B.card + 4) := Nat.log_mono_right (by omega)
    omega
  obtain ⟨preV, postV, hpp_eq, hpreV, _, _, hpp_c⟩ := g.prePostWithCost_spec hr hVA
  obtain ⟨hdep_eq, hdep_c⟩ := g.depthWithCost_spec hr hVA
  have hfsw_spec := findDeepestSwitchWithCost_spec hsr hVA hpreV
  rcases hfsw_def : findDeepestSwitchWithCost rt numRects preV (greedyDepth (activeSet D) V) with
    ⟨swOpt, cFsw⟩
  dsimp only at hfsw_spec
  rw [hfsw_def] at hfsw_spec
  dsimp only at hfsw_spec
  obtain ⟨hsw_none, hsw_some, hcFsw⟩ := hfsw_spec
  have hcFsw' : cFsw ≤ 60 * L ^ 3 := by
    have hm := Nat.mul_le_mul hlog_dV (Nat.mul_le_mul_left 30 hsq_r)
    calc cFsw ≤ (2 * L) * (30 * L ^ 2) := hcFsw.trans hm
      _ = 60 * L ^ 3 := by ring
  cases swOpt with
  | none =>
    have hno := hsw_none rfl
    obtain ⟨R, hRA, hex_eq, hRch, hRnone, hex_c⟩ := g.exitWithCost_spec hr hVA
    have hres_eq : evalFromActiveWithCost V g rt numRects bufTree dpMap =
        ((greedyDepth (activeSet D) V, R),
          (g.prePostWithCost V).2 + (g.depthWithCost V).2 + cFsw + (g.exitWithCost V).2) := by
      simp only [evalFromActiveWithCost, hpp_eq, hdep_eq, hfsw_def, hex_eq, Option.getD_some]
    dsimp only
    rw [hres_eq]
    dsimp only
    refine ⟨?_, ?_⟩
    · have hch := greedyChain_union_of_no_switch hVA hno
      have hsnd := chainEval_snd_eq_of_mem_none hRch hRnone
      exact Prod.ext (by simp only [chainEval, hch]; rfl)
        (by simp only [chainEval, hch]; exact hsnd.symm)
    · have h1 : (g.prePostWithCost V).2 ≤ 20 * L ^ 2 := hpp_c.trans (Nat.mul_le_mul_left 20 hsq_g)
      have h2 : (g.depthWithCost V).2 ≤ 12 * L ^ 2 := hdep_c.trans (Nat.mul_le_mul_left 12 hsq_g)
      have h3 : (g.exitWithCost V).2 ≤ 35 * L ^ 2 := hex_c.trans (Nat.mul_le_mul_left 35 hsq_g)
      nlinarith only [h1, h2, h3, hcFsw', hLcu]
  | some dMax =>
    obtain ⟨hd1, hdle, ⟨U0, hU0ch, hU0d, hU0sw⟩, hmax⟩ := hsw_some dMax rfl
    obtain ⟨Anc, hAncA, hanc_eq, hAnc_ch, hAnc_d, hanc_c⟩ :=
      g.levelAncestorWithCost_spec hr hVA hd1 hdle
    have hAnc_eq_U0 : Anc = U0 := by
      -- Two ancestors on `greedyChain` at the same depth are equal.
      have huniq : ∀ {A : Finset (Interval α)} {X Y Z : Interval α},
          Y ∈ greedyChain A X → Z ∈ greedyChain A X →
          greedyDepth A Y = greedyDepth A Z → Y = Z := by
        intro A X Y Z hY hZ hdeq
        induction hn : greedyDepth A X using Nat.strongRecOn generalizing X with
        | ind n ih =>
          cases h : leftmostCompatible A X with
          | none =>
            rw [greedyChain_of_none h, List.mem_singleton] at hY hZ
            exact hY.trans hZ.symm
          | some X' =>
            rw [greedyChain_of_some h, List.mem_cons] at hY hZ
            have hdX := greedyDepth_of_some h
            rcases hY with rfl | hY' <;> rcases hZ with rfl | hZ'
            · rfl
            · have := greedyDepth_le_of_mem_greedyChain hZ'; omega
            · have := greedyDepth_le_of_mem_greedyChain hY'; omega
            · exact ih _ (by omega) hY' hZ' rfl
      exact huniq hAnc_ch hU0ch (hAnc_d.trans hU0d.symm)
    subst hAnc_eq_U0
    have hdeep := chainEval_union_of_deepest_switch hVA hAnc_ch hU0sw (hAnc_d ▸ hmax)
    obtain ⟨b', hb'B, hB_lc, hVfin_b', hev_eq⟩ := hdeep
    have hqB_spec := IntervalMinTree.queryLC_spec Anc hbv
    rw [hbs, hB_lc] at hqB_spec
    have hdp_eq := hdp b' hb'B hVfin_b'
    have hdp_c := (AVLMap.findWithCost_spec b' hdv).2.2
    have hres_eq : evalFromActiveWithCost V g rt numRects bufTree dpMap =
        (((greedyDepth (activeSet D) V - dMax + 1) + (chainEval (D ∪ B) b').1,
            (chainEval (D ∪ B) b').2),
          (g.prePostWithCost V).2 + (g.depthWithCost V).2 + cFsw +
            (g.levelAncestorWithCost V dMax).2 + (bufTree.queryLC Anc).2 +
            (dpMap.findWithCost b').2) := by
      simp only [evalFromActiveWithCost, hpp_eq, hdep_eq, hfsw_def, hanc_eq, hqB_spec.1, hdp_eq]
    dsimp only
    rw [hres_eq]
    dsimp only
    refine ⟨by rw [hev_eq, hAnc_d], ?_⟩
    have h1 : (g.prePostWithCost V).2 ≤ 20 * L ^ 2 := hpp_c.trans (Nat.mul_le_mul_left 20 hsq_g)
    have h2 : (g.depthWithCost V).2 ≤ 12 * L ^ 2 := hdep_c.trans (Nat.mul_le_mul_left 12 hsq_g)
    have h3 : (g.levelAncestorWithCost V dMax).2 ≤ 35 * L ^ 2 :=
      hanc_c.trans (Nat.mul_le_mul_left 35 hsq_g)
    have hlog_B : Nat.log 2 (B.card + 1) + 1 ≤ L :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have h4 : (bufTree.queryLC Anc).2 ≤ 2 * L + 1 := by
      have := hqB_spec.2; omega
    have h5 : (dpMap.findWithCost b').2 ≤ 2 * L + 1 := by
      have hh := hdv.cachedHeight_le_two_mul_log
      have hkc : dpMap.keys.card ≤ B.card := Finset.card_le_card hdk
      have hlog_k : Nat.log 2 (dpMap.keys.card + 1) ≤ Nat.log 2 (B.card + 1) :=
        Nat.log_mono_right (by omega)
      omega
    nlinarith only [h1, h2, h3, h4, h5, hcFsw', hL1, hLsq, hLcu]

/-- Helper: evaluate one step `LC(D ∪ B, I)` using `g.front`, `bufTree`, `rt`, and `dpMap`. -/
@[expose] def evalViaLCWithCost (I : Interval α) (g : GreedyETT α)
    (rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)) (numRects : ℕ)
    (bufTree : IntervalMinTree α) (dpMap : AVLMap (Interval α) (ℕ × Interval α)) :
    (ℕ × Interval α) × ℕ :=
  let qD := avlFirstStartGeWithCost I.finish g.front
  let qB := bufTree.queryLC I
  match qD.1, qB.1 with
  | none, none => ((1, I), qD.2 + qB.2)
  | none, some b' =>
    let dp := dpMap.findWithCost b'
    match dp.1 with
    | some (cnt, ex) => ((cnt + 1, ex), qD.2 + qB.2 + dp.2)
    | none => ((1, I), qD.2 + qB.2 + dp.2)
  | some V, none =>
    let ev := evalFromActiveWithCost V g rt numRects bufTree dpMap
    ((ev.1.1 + 1, ev.1.2), qD.2 + qB.2 + ev.2)
  | some V, some b' =>
    if b' ≤ V then
      let dp := dpMap.findWithCost b'
      match dp.1 with
      | some (cnt, ex) => ((cnt + 1, ex), qD.2 + qB.2 + dp.2)
      | none => ((1, I), qD.2 + qB.2 + dp.2)
    else
      let ev := evalFromActiveWithCost V g rt numRects bufTree dpMap
      ((ev.1.1 + 1, ev.1.2), qD.2 + qB.2 + ev.2)

/-- Helper: `avlFirstStartGeWithCost I.finish g.front` equals `leftmostCompatible D I`. -/
theorem avlFirstStartGe_eq_leftmostCompatible {D : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet D)) (I : Interval α) :
    (avlFirstStartGeWithCost I.finish g.front).1 = leftmostCompatible D I := by
  rw [← leftmostCompatible_activeSet]
  have ⟨_, hfv, hfel, _, _, _, _, _⟩ := hr
  obtain ⟨hnone, hsome, _⟩ := avlFirstStartGeWithCost_spec hfv I.finish
  cases h : (avlFirstStartGeWithCost I.finish g.front).1 with
  | none =>
    symm
    rw [leftmostCompatible_eq_none_iff]
    intro K hKA
    exact hnone.mp h ⟨K⟩ (hfel ▸ Finset.mem_image.mpr ⟨K, hKA, rfl⟩)
  | some m =>
    symm
    obtain ⟨hm_el, hm_st, hm_min⟩ := hsome m h
    rw [hfel, Finset.mem_image] at hm_el
    obtain ⟨x, hxA, hxeq⟩ := hm_el
    cases hxeq
    rw [leftmostCompatible_eq_some_iff]
    refine ⟨hxA, hm_st, fun K hKA hKst => ?_⟩
    have hle := hm_min ⟨K⟩ (hfel ▸ Finset.mem_image.mpr ⟨K, hKA, rfl⟩) hKst
    rcases eq_or_lt_of_le hle with h1 | h1
    · cases h1; exact le_rfl
    · exact le_of_lt ((hr.order_iff hxA hKA).mpr h1)

/-- Exact specification and `O(log³ N)` bound for `evalViaLCWithCost`. -/
theorem evalViaLCWithCost_spec {D B : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet D))
    {rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)} {numRects : ℕ}
    (hsr : SwitchTreeRep D B rt numRects)
    {bufTree : IntervalMinTree α} (hbv : bufTree.Valid) (hbs : bufTree.intervalSet = B)
    {dpMap : AVLMap (Interval α) (ℕ × Interval α)} (hdv : dpMap.Valid) (hdk : dpMap.keys ⊆ B)
    (I : Interval α)
    (hdp : ∀ b ∈ B, I.finish ≤ b.start → (dpMap.findWithCost b).1 = some (chainEval (D ∪ B) b)) :
    let res := evalViaLCWithCost I g rt numRects bufTree dpMap
    let L := Nat.log 2 (g.tour.nextId + 2 * B.card + 4) + 1
    res.1 = chainEval (D ∪ B) I ∧
    res.2 ≤ 182 * L ^ 3 := by
  set L := Nat.log 2 (g.tour.nextId + 2 * B.card + 4) + 1
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hLcu : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hLsq]
  have hqD_eq := avlFirstStartGe_eq_leftmostCompatible hr I
  have hqD_c : (avlFirstStartGeWithCost I.finish g.front).2 ≤ 2 * L + 1 := by
    have h1 := (avlFirstStartGeWithCost_spec hr.2.1 I.finish).2.2
    have h2 := avl_cachedHeight_le_two_mul_log hr.2.1
    have h3 : g.front.elements.card ≤ g.tour.nextId := by
      rw [hr.2.2.1, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
      exact hr.card_le_nextId
    have h4 : Nat.log 2 (g.front.elements.card + 1) + 1 ≤ L :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    omega
  have hqB_spec := IntervalMinTree.queryLC_spec I hbv
  rw [hbs] at hqB_spec
  have hqB_c : (bufTree.queryLC I).2 ≤ 2 * L + 1 := by
    have hlog : Nat.log 2 (B.card + 1) + 1 ≤ L :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    omega
  have hdp_c_bound : ∀ x, (dpMap.findWithCost x).2 ≤ 2 * L + 1 := fun x => by
    have h1 := (AVLMap.findWithCost_spec x hdv).2.2
    have hh := hdv.cachedHeight_le_two_mul_log
    have hkc : dpMap.keys.card ≤ B.card := Finset.card_le_card hdk
    have hlog : Nat.log 2 (dpMap.keys.card + 1) + 1 ≤ L :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    omega
  have hlcU := leftmostCompatible_union D B I
  unfold evalViaLCWithCost
  dsimp only
  rw [hqD_eq, hqB_spec.1]
  cases hD : leftmostCompatible D I with
  | none =>
    cases hB : leftmostCompatible B I with
    | none =>
      rw [hD, hB] at hlcU
      refine ⟨(chainEval_of_none hlcU).symm, ?_⟩
      nlinarith only [hqD_c, hqB_c, hL1, hLsq, hLcu]
    | some b' =>
      rw [hD, hB] at hlcU
      have hb'B : b' ∈ B := leftmostCompatible_mem hB
      have hdp_b' := hdp b' hb'B (leftmostCompatible_start_ge hB)
      simp only [hdp_b']
      refine ⟨(chainEval_of_some hlcU).symm, ?_⟩
      have hc3 := hdp_c_bound b'
      nlinarith only [hqD_c, hqB_c, hc3, hL1, hLsq, hLcu]
  | some V =>
    have hVA : V ∈ activeSet D := mem_activeSet_iff.mpr (leftmostCompatible_isActive hD)
    have hIfinV : I.finish < V.finish := leftmostCompatible_finish_lt hD
    have hdpV : ∀ b ∈ B, V.finish ≤ b.start →
        (dpMap.findWithCost b).1 = some (chainEval (D ∪ B) b) :=
      fun b hb hVb => hdp b hb (le_trans (le_of_lt hIfinV) hVb)
    cases hB : leftmostCompatible B I with
    | none =>
      rw [hD, hB] at hlcU
      have hev_spec := evalFromActiveWithCost_spec hr hsr hbv hbs hdv hdk hVA hdpV
      rcases hev_def : evalFromActiveWithCost V g rt numRects bufTree dpMap with ⟨ev, cEv⟩
      dsimp only at hev_spec; rw [hev_def] at hev_spec; dsimp only at hev_spec
      dsimp only; rw [hev_def]; dsimp only
      have hcEv : cEv ≤ 175 * L ^ 3 := hev_spec.2
      refine ⟨by rw [chainEval_of_some hlcU, hev_spec.1], ?_⟩
      nlinarith only [hqD_c, hqB_c, hcEv, hL1, hLsq, hLcu]
    | some b' =>
      rw [hD, hB] at hlcU
      by_cases hbV : b' ≤ V
      · simp only [hbV, ↓reduceIte]
        have hlc' : leftmostCompatible (D ∪ B) I = some b' := by
          simpa [optMin_some_some, min_eq_right hbV] using hlcU
        have hdp_b' := hdp b' (leftmostCompatible_mem hB) (leftmostCompatible_start_ge hB)
        simp only [hdp_b']
        refine ⟨(chainEval_of_some hlc').symm, ?_⟩
        have hc3 := hdp_c_bound b'
        nlinarith only [hqD_c, hqB_c, hc3, hL1, hLsq, hLcu]
      · simp only [hbV, ↓reduceIte]
        have hlc' : leftmostCompatible (D ∪ B) I = some V := by
          simpa [optMin_some_some, min_eq_left (le_of_not_ge hbV)] using hlcU
        have hev_spec := evalFromActiveWithCost_spec hr hsr hbv hbs hdv hdk hVA hdpV
        rcases hev_def : evalFromActiveWithCost V g rt numRects bufTree dpMap with ⟨ev, cEv⟩
        dsimp only at hev_spec; rw [hev_def] at hev_spec; dsimp only at hev_spec
        dsimp only
        have hcEv : cEv ≤ 175 * L ^ 3 := hev_spec.2
        refine ⟨by rw [chainEval_of_some hlc', hev_spec.1], ?_⟩
        nlinarith only [hqD_c, hqB_c, hcEv, hL1, hLsq, hLcu]

/-- Sweep buffer intervals `rem` (in strictly decreasing `<` order) to populate `dpMap` with
exact `chainEval (D ∪ B) b` for every `b ∈ B`. -/
@[expose] def buildBufferDPAux (g : GreedyETT α)
    (rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)) (numRects : ℕ)
    (bufTree : IntervalMinTree α) :
    List (Interval α) → AVLMap (Interval α) (ℕ × Interval α) →
    AVLMap (Interval α) (ℕ × Interval α) × ℕ
  | [], m => (m, 0)
  | b :: rest, m =>
    let ev := evalViaLCWithCost b g rt numRects bufTree m
    let ins := m.insertWithCost b ev.1
    let r := buildBufferDPAux g rt numRects bufTree rest ins.1
    (r.1, ev.2 + ins.2 + r.2)

private theorem buildBufferDPAux_spec {D B : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet D))
    {rt : RangeTree2D ℕ (OrderDual ℕ) (OrderDual ℕ)} {numRects : ℕ}
    (hsr : SwitchTreeRep D B rt numRects)
    {bufTree : IntervalMinTree α} (hbv : bufTree.Valid) (hbs : bufTree.intervalSet = B) :
    ∀ (rem : List (Interval α)) (m : AVLMap (Interval α) (ℕ × Interval α)),
      m.Valid →
      m.keys ⊆ B →
      (∀ b ∈ rem, b ∈ B) →
      rem.Pairwise (fun x y => y < x) →
      (∀ b ∈ B, b ∉ rem → b ∈ m.keys) →
      (∀ b ∈ m.keys, (m.findWithCost b).1 = some (chainEval (D ∪ B) b)) →
      let res := buildBufferDPAux g rt numRects bufTree rem m
      let L := Nat.log 2 (g.tour.nextId + 2 * B.card + 4) + 1
      res.1.Valid ∧
      res.1.keys = B ∧
      (∀ b ∈ B, (res.1.findWithCost b).1 = some (chainEval (D ∪ B) b)) ∧
      res.2 ≤ rem.length * (186 * L ^ 3) := by
  intro rem
  induction rem with
  | nil =>
    intro m hmv hmk _ _ hcov hvals
    have hkeq : m.keys = B := Finset.Subset.antisymm hmk (fun b hb => hcov b hb (by simp))
    simp only [buildBufferDPAux, List.length_nil, Nat.zero_mul]
    exact ⟨hmv, hkeq, fun b hb => hvals b (hkeq ▸ hb), le_rfl⟩
  | cons b rest ih =>
    intro m hmv hmk hsub hpw hcov hvals
    rw [List.pairwise_cons] at hpw
    obtain ⟨hb_gt_rest, hpw_rest⟩ := hpw
    have hbB : b ∈ B := hsub b (List.mem_cons_self ..)
    have hdp_b : ∀ x ∈ B, b.finish ≤ x.start →
        (m.findWithCost x).1 = some (chainEval (D ∪ B) x) := by
      intro x hxB hbx
      have hbltx : b < x := Interval.lt_of_finish_lt (lt_of_le_of_lt hbx (Interval.lt x))
      have hx_nrem : x ∉ b :: rest := by
        rw [List.mem_cons]; rintro (rfl | hxr)
        · exact lt_irrefl _ hbltx
        · exact lt_asymm hbltx (hb_gt_rest x hxr)
      exact hvals x (hcov x hxB hx_nrem)
    have hev_spec := evalViaLCWithCost_spec hr hsr hbv hbs hmv hmk b hdp_b
    rcases hev_def : evalViaLCWithCost b g rt numRects bufTree m with ⟨ev, cEv⟩
    dsimp only at hev_spec; rw [hev_def] at hev_spec; dsimp only at hev_spec
    have hins_spec := AVLMap.insertWithCost_spec b ev hmv
    rcases hins_def : m.insertWithCost b ev with ⟨m1, cIns⟩
    dsimp only at hins_spec; rw [hins_def] at hins_spec; dsimp only at hins_spec
    obtain ⟨hm1_v, hm1_keys, hm1_fb, hm1_oth, hcIns⟩ := hins_spec
    have hm1_sub : m1.keys ⊆ B := by rw [hm1_keys]; exact Finset.insert_subset hbB hmk
    have hsub_rest : ∀ x ∈ rest, x ∈ B := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    have hcov_rest : ∀ x ∈ B, x ∉ rest → x ∈ m1.keys := fun x hxB hxn => by
      rw [hm1_keys, Finset.mem_insert]
      by_cases hxb : x = b
      · exact Or.inl hxb
      · exact Or.inr (hcov x hxB (by simp [hxb, hxn]))
    have hvals_rest : ∀ x ∈ m1.keys, (m1.findWithCost x).1 = some (chainEval (D ∪ B) x) := by
      intro x hx1
      rw [hm1_keys, Finset.mem_insert] at hx1
      rcases hx1 with rfl | hxm
      · rw [hm1_fb, hev_spec.1]
      · by_cases hxb : x = b
        · subst hxb; rw [hm1_fb, hev_spec.1]
        · rw [hm1_oth x hxb]; exact hvals x hxm
    have hih := ih m1 hm1_v hm1_sub hsub_rest hpw_rest hcov_rest hvals_rest
    rcases hr2_def : buildBufferDPAux g rt numRects bufTree rest m1 with ⟨m2, cRest⟩
    dsimp only at hih; rw [hr2_def] at hih; dsimp only at hih
    obtain ⟨hm2_v, hm2_keys, hm2_vals, hcRest⟩ := hih
    have hres_eq : buildBufferDPAux g rt numRects bufTree (b :: rest) m =
        (m2, cEv + cIns + cRest) := by
      simp only [buildBufferDPAux, hev_def, hins_def, hr2_def]
    dsimp only; rw [hres_eq]; dsimp only
    refine ⟨hm2_v, hm2_keys, hm2_vals, ?_⟩
    set L := Nat.log 2 (g.tour.nextId + 2 * B.card + 4) + 1
    have hL1 : 1 ≤ L := by omega
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hLcu : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hLsq]
    have hcEv' : cEv ≤ 182 * L ^ 3 := hev_spec.2
    have hcRest' : cRest ≤ rest.length * (186 * L ^ 3) := hcRest
    have hcIns' : cIns ≤ 2 * L + 1 := by
      have hh := hmv.cachedHeight_le_two_mul_log
      have hkc : m.keys.card ≤ B.card := Finset.card_le_card hmk
      have hlog : Nat.log 2 (m.keys.card + 1) + 1 ≤ L :=
        Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      omega
    simp only [List.length_cons]
    nlinarith only [hcEv', hcIns', hcRest', hL1, hLsq, hLcu]

/-- Build the full `SwitchOracle` for decremental `g : GreedyETT α` and buffer `B` in
`O((|B| + 1) * log³ N)` visits. -/
@[expose] def buildSwitchOracleWithCost (B : Finset (Interval α)) (g : GreedyETT α) :
    SwitchOracle α × ℕ :=
  let st := buildSwitchTreeWithCost B g
  let bufList := B.sort (· ≤ ·)
  let bt := buildIntervalMinTreeWithCost bufList
  let dp := buildBufferDPAux g st.1.1 st.1.2 bt.1 bufList.reverse .nil
  (⟨st.1.1, st.1.2, bt.1, dp.1⟩, st.2 + bt.2 + dp.2)

/-- Exact specification and `O((|B| + 1) * log³ N)` visit bound for `buildSwitchOracleWithCost`. -/
theorem buildSwitchOracleWithCost_spec {D B : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet D)) :
    let res := buildSwitchOracleWithCost B g
    let L := Nat.log 2 (g.tour.nextId + 2 * B.card + 4) + 1
    res.1.Rep D B ∧
    res.2 ≤ 420 * (B.card + 1) * L ^ 3 := by
  have hst_spec := buildSwitchTreeWithCost_spec (B := B) hr
  rcases hst_def : buildSwitchTreeWithCost B g with ⟨⟨rt, numRects⟩, cSt⟩
  dsimp only at hst_spec; rw [hst_def] at hst_spec; dsimp only at hst_spec
  obtain ⟨hsr, hcSt⟩ := hst_spec
  set bufList := B.sort (· ≤ ·)
  have hbt_spec := buildIntervalMinTreeWithCost_spec bufList
  rcases hbt_def : buildIntervalMinTreeWithCost bufList with ⟨bt, cBt⟩
  dsimp only at hbt_spec; rw [hbt_def] at hbt_spec; dsimp only at hbt_spec
  obtain ⟨hbt_v, hbt_set, hcBt⟩ := hbt_spec
  have hbuf_fin : bufList.toFinset = B := by ext x; simp [bufList]
  rw [hbuf_fin] at hbt_set
  have hbuf_len : bufList.length = B.card := Finset.length_sort _
  have hpw_asc : bufList.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort B (· ≤ ·)
    have hnd := Finset.sort_nodup B (· ≤ ·)
    exact (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hpw_rev : bufList.reverse.Pairwise (fun x y => y < x) :=
    List.pairwise_reverse.mpr hpw_asc
  have hsub_rev : ∀ b ∈ bufList.reverse, b ∈ B := fun b hb => by
    rw [List.mem_reverse] at hb; exact (Finset.mem_sort _).mp hb
  have hcov_rev : ∀ b ∈ B, b ∉ bufList.reverse →
      b ∈ (AVLMap.nil : AVLMap (Interval α) (ℕ × Interval α)).keys :=
    fun b hb hn => absurd (List.mem_reverse.mpr ((Finset.mem_sort _).mpr hb)) hn
  have hdp_spec := buildBufferDPAux_spec hr hsr hbt_v hbt_set bufList.reverse .nil
    AVLMap.valid_nil (Finset.empty_subset B) hsub_rev hpw_rev hcov_rev
    (fun _ h => absurd h (Finset.notMem_empty _))
  rcases hdp_def : buildBufferDPAux g rt numRects bt bufList.reverse .nil with ⟨dpMap, cDp⟩
  dsimp only at hdp_spec; rw [hdp_def] at hdp_spec; dsimp only at hdp_spec
  obtain ⟨hdp_v, hdp_keys, hdp_vals, hcDp⟩ := hdp_spec
  have hres_eq : buildSwitchOracleWithCost B g = (⟨rt, numRects, bt, dpMap⟩, cSt + cBt + cDp) := by
    simp only [buildSwitchOracleWithCost, hst_def, bufList, hbt_def, hdp_def]
  dsimp only; rw [hres_eq]; dsimp only
  refine ⟨⟨hsr, hbt_v, hbt_set, hdp_v, hdp_keys, hdp_vals⟩, ?_⟩
  set L := Nat.log 2 (g.tour.nextId + 2 * B.card + 4) + 1
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hLcu : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hLsq]
  have hcSt' : cSt ≤ 225 * (B.card + 1) * L ^ 3 := hcSt
  have hcDp' : cDp ≤ B.card * (186 * L ^ 3) := by rwa [List.length_reverse, hbuf_len] at hcDp
  have hlog_B : Nat.log 2 (B.card + 1) + 1 ≤ L :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hcBt' : cBt ≤ 4 * (B.card + 1) * L ^ 3 := by
    rw [hbuf_len] at hcBt
    have h1 : 2 * Nat.log 2 (B.card + 1) + 2 ≤ 2 * L := by omega
    have h2 : B.card * (2 * Nat.log 2 (B.card + 1) + 2) ≤ B.card * (2 * L) :=
      Nat.mul_le_mul_left _ h1
    have h3 : 2 * L ≤ 2 * L ^ 3 := by nlinarith only [hLsq, hLcu]
    have h4 : B.card * (2 * L) ≤ B.card * (2 * L ^ 3) := Nat.mul_le_mul_left _ h3
    nlinarith only [hcBt, h2, h4, hL1, hLsq, hLcu]
  nlinarith only [hcSt', hcBt', hcDp']

/-- Evaluate exact `chainEval (D ∪ B) I` for ANY starting interval `I` in `O(log³ N)` visits. -/
@[expose] def evalPartWithCost (I : Interval α) (g : GreedyETT α) (o : SwitchOracle α) :
    (ℕ × Interval α) × ℕ :=
  let fdp := o.dpMap.findWithCost I
  match fdp.1 with
  | some ans => (ans, fdp.2)
  | none =>
    let isAct := AVLTree.contains ⟨I⟩ g.front
    let cAct := AVLTree.searchVisits ⟨I⟩ g.front + 1
    if isAct then
      let ev := evalFromActiveWithCost I g o.rt o.numRects o.bufTree o.dpMap
      (ev.1, fdp.2 + cAct + ev.2)
    else
      let ev := evalViaLCWithCost I g o.rt o.numRects o.bufTree o.dpMap
      (ev.1, fdp.2 + cAct + ev.2)

/-- Exact specification and `O(log³ N)` visit bound for `evalPartWithCost`. -/
theorem evalPartWithCost_spec {D B : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet D)) {o : SwitchOracle α} (hor : o.Rep D B) (I : Interval α) :
    let res := evalPartWithCost I g o
    let L := Nat.log 2 (g.tour.nextId + 2 * B.card + 4) + 1
    res.1 = chainEval (D ∪ B) I ∧
    res.2 ≤ 190 * L ^ 3 := by
  obtain ⟨hsr, hbv, hbs, hdv, hdk, hvals⟩ := hor
  set L := Nat.log 2 (g.tour.nextId + 2 * B.card + 4) + 1
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hLcu : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hLsq]
  have hfdp_c : (o.dpMap.findWithCost I).2 ≤ 2 * L + 1 := by
    have h1 := (AVLMap.findWithCost_spec I hdv).2.2
    have hh := hdv.cachedHeight_le_two_mul_log
    rw [hdk] at hh
    have hlog : Nat.log 2 (B.card + 1) + 1 ≤ L :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    omega
  have hcAct : AVLTree.searchVisits ⟨I⟩ g.front + 1 ≤ 2 * L + 1 := by
    have h1 := AVLTree.searchVisits_le_cachedHeight hr.2.1.heightConsistent ⟨I⟩
    have h2 := avl_cachedHeight_le_two_mul_log hr.2.1
    have h3 : g.front.elements.card ≤ g.tour.nextId := by
      rw [hr.2.2.1, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
      exact hr.card_le_nextId
    have hlog : Nat.log 2 (g.front.elements.card + 1) + 1 ≤ L :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    omega
  have hdp_all : ∀ b ∈ B, I.finish ≤ b.start →
      (o.dpMap.findWithCost b).1 = some (chainEval (D ∪ B) b) :=
    fun b hb _ => hvals b hb
  unfold evalPartWithCost
  dsimp only
  cases hf : (o.dpMap.findWithCost I).1 with
  | some ans =>
    have hmem : I ∈ B := by
      have h1 : I ∈ o.dpMap.keys := by
        by_contra hn
        have := (AVLMap.findWithCost_spec I hdv).1.mpr hn
        rw [hf] at this; cases this
      rwa [hdk] at h1
    have heq := hvals I hmem
    rw [hf, Option.some.injEq] at heq
    exact ⟨heq, by nlinarith only [hfdp_c, hL1, hLsq, hLcu]⟩
  | none =>
    have hcont_iff : AVLTree.contains ⟨I⟩ g.front = true ↔ I ∈ activeSet D := by
      rw [AVLTree.contains_eq_true hr.2.1.1, hr.2.2.1, Finset.mem_image]
      exact ⟨fun ⟨J, hJA, hJeq⟩ => by cases hJeq; exact hJA, fun hIA => ⟨I, hIA, rfl⟩⟩
    by_cases hIA : I ∈ activeSet D
    · have ht : AVLTree.contains ⟨I⟩ g.front = true := hcont_iff.mpr hIA
      simp only [ht, ↓reduceIte]
      have hev_spec := evalFromActiveWithCost_spec hr hsr hbv hbs hdv (hdk ▸ Finset.Subset.rfl)
        hIA hdp_all
      have hcEv : (evalFromActiveWithCost I g o.rt o.numRects o.bufTree o.dpMap).2 ≤ 175 * L ^ 3 :=
        hev_spec.2
      exact ⟨hev_spec.1, by nlinarith only [hfdp_c, hcAct, hcEv, hL1, hLsq, hLcu]⟩
    · have hf' : AVLTree.contains ⟨I⟩ g.front = false :=
        Bool.eq_false_iff.mpr (fun h => hIA (hcont_iff.mp h))
      simp only [hf', Bool.false_eq_true, ↓reduceIte]
      have hev_spec := evalViaLCWithCost_spec hr hsr hbv hbs hdv (hdk ▸ Finset.Subset.rfl)
        I hdp_all
      have hcEv : (evalViaLCWithCost I g o.rt o.numRects o.bufTree o.dpMap).2 ≤ 182 * L ^ 3 :=
        hev_spec.2
      exact ⟨hev_spec.1, by nlinarith only [hfdp_c, hcAct, hcEv, hL1, hLsq, hLcu]⟩

/-- Building `SwitchOracle` with an empty buffer costs exactly `2` visits. -/
theorem buildSwitchOracleWithCost_empty (g : GreedyETT α) :
    (buildSwitchOracleWithCost (∅ : Finset (Interval α)) g).2 = 2 := by
  simp [buildSwitchOracleWithCost, buildSwitchTreeWithCost, collectSwitchRectsWithCost,
    encodeSwitchRects, insertPointsAVL, RangeTree2D.buildWithCost_nil,
    buildIntervalMinTreeWithCost, buildBufferDPAux]

end BufferDP

end Papers.arxiv_2203_14310
