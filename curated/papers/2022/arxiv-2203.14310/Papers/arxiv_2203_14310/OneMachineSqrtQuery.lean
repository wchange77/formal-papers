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

public import Papers.arxiv_2203_14310.OneMachineSqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Machine `O(√n log n)` Dynamic Interval Scheduling: Query & Epoch Rebuild

This module completes Appendix A (`thm:sqrtlog`, `main.tex:1251-1346`) on top of `OneMachineSqrt`:
* `sqrtDisQueryWithCost`: part-jumping DIS query computing exact `optIS S` in `O(√n log n)` visits.
* `rebuildEpochWithCost`: balanced `[B, 2B]` epoch reconstruction in `O(n log n)` visits.
* `sqrtDisInsertWithCost`, `sqrtDisDeleteWithCost`: local part updates with exact median splits,
  at-most-two adjacent underflow merges, and `[N/2, 2N]` epoch rebuilds.
* `sqrtDisImpl` and `theorem_sqrtlog`: `Cslib.DataStructure.StateTransitionImpl` and
  `Cslib.DataStructure.Amortized` certificate with per-operation amortized charge
  `O((√|S| + 1) * (log₂(|S| + 2) + 1))`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section QueryAndUpdates

variable {α : Type} [LinearOrder α]

/-! ### Elementary Log and Part-Count Helpers -/

theorem log2_two_mul_le (n : ℕ) :
    Nat.log 2 (2 * n + 4) ≤ Nat.log 2 (n + 2) + 1 := by
  have h1 : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)
  have h2 : 2 * n + 4 < 2 ^ (Nat.log 2 (n + 2) + 2) := by
    rw [Nat.pow_succ]; omega
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) h2)

theorem log2_four_mul_le (n : ℕ) :
    Nat.log 2 (4 * n + 8) ≤ Nat.log 2 (n + 2) + 2 := by
  have h1 := log2_two_mul_le (2 * n + 2)
  have h2 := log2_two_mul_le n
  have h3 : Nat.log 2 (2 * n + 2 + 2) = Nat.log 2 (2 * n + 4) := by rfl
  have h4 : 2 * (2 * n + 2) + 4 = 4 * n + 8 := by omega
  rw [h4, h3] at h1
  omega

theorem rep_seps_length_le {S : Finset (Interval α)} {c : SqrtDisState α}
    (hr : SqrtDisState.Rep S c) : c.seps.length ≤ 2 * S.card := by
  have hsum := hr.sum_parts_eq
  obtain ⟨_, _, _, _, _, _, _, hsz, _, _, hadj⟩ := hr
  have hB2 : 2 ≤ sqrtBlockSize c.epochN := le_max_left 2 _
  have hL1 : 1 ≤ sqrtBlockSize c.epochN / 2 := by omega
  let sizes := c.parts.toList.map (fun p => p.items.card)
  have hs_adj : ∀ i (hi : i + 1 < sizes.length),
      sqrtBlockSize c.epochN / 2 ≤ sizes[i] ∨ sqrtBlockSize c.epochN / 2 ≤ sizes[i + 1] := by
    intro i hi
    simp only [sizes, List.length_map, Array.length_toList] at hi
    simpa [sizes] using hadj i hi
  have hl := length_le_of_adjacent_ge hL1 sizes hs_adj
  simp only [sizes, List.length_map, Array.length_toList] at hl
  rw [hsum] at hl
  have hdiv : S.card / (sqrtBlockSize c.epochN / 2) ≤ S.card := Nat.div_le_self _ _
  omega

theorem rep_log_seps_le {S : Finset (Interval α)} {c : SqrtDisState α}
    (hr : SqrtDisState.Rep S c) :
    Nat.log 2 c.seps.length ≤ Nat.log 2 (S.card + 2) + 1 := by
  have h1 := rep_seps_length_le hr
  exact le_trans (Nat.log_mono_right (by omega)) (log2_two_mul_le S.card)

/-! ### Part-Jumping Query Correctness & `O(√n log n)` Bound -/

private theorem internalOfUpper_eq_filter_isInternal (seps : List (StartOrd α))
    (S : Finset (Interval α)) (j : Fin (seps.length + 1)) :
    internalOfUpper (seps[j.1]?) (S.filter (fun I => partIndex seps I = j)) =
      S.filter (IsInternalInPart seps j) := by
  ext I
  by_cases hj : j.1 < seps.length
  · simp [List.getElem?_eq_getElem hj, internalOfUpper_some, isInternalInPart_iff,
      Finset.mem_filter, and_assoc]
  · have hnone : seps[j.1]? = none := List.getElem?_eq_none (by omega)
    simp [hnone, internalOfUpper_none, isInternalInPart_iff, Finset.mem_filter]

/-- Bridge between local internal `chainSummary` and global `greedyChain`: for an internal interval
`I ∈ S` in part `j`, let `(r, e) = chainSummary P_int I`. Then `e` is internal in part `j`, has no
compatible internal interval in part `j`, and either `LC(S, e) = none` with
`(greedyChain S I).length = r`, or `LC(S, e) = some J` with
`(greedyChain S I).length = r + (greedyChain S J).length` and `J` is either external in part `j`
or lies in a strictly later part `> j`. -/
theorem greedyChain_internal_bridge {seps : List (StartOrd α)} (hsort : seps.Pairwise (· < ·))
    {S : Finset (Interval α)} {j : Fin (seps.length + 1)} {I : Interval α}
    (hIS : I ∈ S) (hIint : IsInternalInPart seps j I) :
    let P_int := S.filter (IsInternalInPart seps j)
    let r := (chainSummary P_int I).1
    let e := (chainSummary P_int I).2
    e ∈ S ∧ IsInternalInPart seps j e ∧
    (leftmostCompatible S e = none → (greedyChain S I).length = r) ∧
    (∀ J, leftmostCompatible S e = some J →
      (greedyChain S I).length = r + (greedyChain S J).length ∧
      (j.1 < (partIndex seps J).1 ∨ IsExternalInPart seps j J)) := by
  let P_int := S.filter (IsInternalInPart seps j)
  induction hlen : (greedyChain P_int I).length using Nat.strongRecOn generalizing I with
  | ind n ih =>
    cases hloc : leftmostCompatible P_int I with
    | none =>
      have hsum : chainSummary P_int I = (1, I) := chainSummary_of_none hloc
      have hno_int : ∀ K ∈ P_int, K.start < I.finish := leftmostCompatible_eq_none_iff.mp hloc
      dsimp only
      rw [hsum]
      refine ⟨hIS, hIint, ?_, ?_⟩
      · intro hnone
        rw [greedyChain_of_none hnone]; rfl
      · intro J hJ
        refine ⟨by rw [greedyChain_of_some hJ, List.length_cons]; omega, ?_⟩
        have hidx_le : j.1 ≤ (partIndex seps J).1 := by
          rw [← hIint.1]; exact partIndex_le_of_lc seps hJ
        rcases lt_or_eq_of_le hidx_le with hlt | heq
        · exact Or.inl hlt
        · right
          have hpartJ : partIndex seps J = j := Fin.ext heq.symm
          rcases isInternal_or_isExternal seps j hpartJ with hJint | hJext
          · have hJmem : J ∈ P_int := Finset.mem_filter.mpr ⟨leftmostCompatible_mem hJ, hJint⟩
            exact absurd (leftmostCompatible_start_ge hJ) (not_le_of_gt (hno_int J hJmem))
          · exact hJext
    | some K =>
      have hKmem : K ∈ P_int := leftmostCompatible_mem hloc
      have hKS : K ∈ S := (Finset.mem_filter.mp hKmem).1
      have hKint : IsInternalInPart seps j K := (Finset.mem_filter.mp hKmem).2
      have hIK : I.finish ≤ K.start := leftmostCompatible_start_ge hloc
      have hglob : leftmostCompatible S I = some K := by
        rw [lc_eq_lc_internal hsort hIint ⟨K, hKS, hKint, hIK⟩]; exact hloc
      have hlt_len : (greedyChain P_int K).length < n := by
        rw [← hlen, greedyChain_of_some hloc]; simp
      obtain ⟨heS, heInt, hnoneK, hsomeK⟩ := ih _ hlt_len hKS hKint rfl
      have hsum : chainSummary P_int I =
          ((chainSummary P_int K).1 + 1, (chainSummary P_int K).2) := chainSummary_of_some hloc
      dsimp only
      rw [hsum]
      dsimp only
      refine ⟨heS, heInt, ?_, ?_⟩
      · intro hnone
        rw [greedyChain_of_some hglob, List.length_cons, hnoneK hnone]
      · intro J hJ
        obtain ⟨hJlen, hJcase⟩ := hsomeK J hJ
        refine ⟨?_, hJcase⟩
        rw [greedyChain_of_some hglob, List.length_cons, hJlen]
        dsimp only [P_int]
        omega

/-- One part-jumping step from `I ∈ S`: either finishes the greedy chain (`none`) or advances to
some `J ∈ S` in a strictly later part `(partIndex c.seps I).1 < (partIndex c.seps J).1`.
Returns `((countAdded, next?), visits)`. -/
@[expose] def jumpStepWithCost (c : SqrtDisState α) (I : Interval α) :
    (ℕ × Option (Interval α)) × ℕ :=
  let rk := StaticMap.rankWithCost ⟨I⟩ c.sepMap
  let j := rk.1
  if hj : j < c.parts.size then
    let isInt : Bool := match c.seps[j]? with
      | none => true
      | some s => decide (I.finish < s.val.start)
    if isInt then
      let lk := AVLMap.findWithCost I (c.parts[j]'hj).dp
      let (r, e) := lk.1.getD (1, I)
      let lc1 := c.globalTree.queryLC e
      match lc1.1 with
      | none => ((r, none), rk.2 + lk.2 + lc1.2)
      | some J₁ =>
        let rk1 := StaticMap.rankWithCost ⟨J₁⟩ c.sepMap
        if j < rk1.1 then
          ((r, some J₁), rk.2 + lk.2 + lc1.2 + rk1.2)
        else
          let lc2 := c.globalTree.queryLC J₁
          match lc2.1 with
          | none => ((r + 1, none), rk.2 + lk.2 + lc1.2 + rk1.2 + lc2.2)
          | some J₂ =>
            let rk2 := StaticMap.rankWithCost ⟨J₂⟩ c.sepMap
            if j < rk2.1 then
              ((r + 1, some J₂), rk.2 + lk.2 + lc1.2 + rk1.2 + lc2.2 + rk2.2)
            else
              let lc3 := c.globalTree.queryLC J₂
              ((r + 2, lc3.1), rk.2 + lk.2 + lc1.2 + rk1.2 + lc2.2 + rk2.2 + lc3.2)
    else
      let lc1 := c.globalTree.queryLC I
      match lc1.1 with
      | none => ((1, none), rk.2 + lc1.2)
      | some J₁ =>
        let rk1 := StaticMap.rankWithCost ⟨J₁⟩ c.sepMap
        if j < rk1.1 then
          ((1, some J₁), rk.2 + lc1.2 + rk1.2)
        else
          let lc2 := c.globalTree.queryLC J₁
          ((2, lc2.1), rk.2 + lc1.2 + rk1.2 + lc2.2)
  else
    ((1, none), rk.2)

/-- Exact correctness and `O(log n)` visit bound of `jumpStepWithCost`. -/
theorem jumpStepWithCost_spec {S : Finset (Interval α)} {c : SqrtDisState α}
    (hr : SqrtDisState.Rep S c) {I : Interval α} (hIS : I ∈ S) :
    let res := jumpStepWithCost c I
    ((res.1.2 = none → res.1.1 = (greedyChain S I).length) ∧
     (∀ J, res.1.2 = some J →
       J ∈ S ∧
       (partIndex c.seps I).1 < (partIndex c.seps J).1 ∧
       (greedyChain S I).length = res.1.1 + (greedyChain S J).length)) ∧
    res.2 ≤ 12 * Nat.log 2 (S.card + 2) + 16 := by
  have hlog_seps := rep_log_seps_le hr
  obtain ⟨_, _, _, hgtv, hgtset, hsort, hsepm, hsz, hparts, _, _⟩ := hr
  obtain ⟨hrk_eq, hrk_cost⟩ := sepMap_rankWithCost_spec hsort hsepm ⟨I⟩
  let jFin : Fin (c.seps.length + 1) := partIndex c.seps I
  have hj_eq : (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1 = jFin.1 := hrk_eq
  have hj_lt : (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1 < c.parts.size := by
    rw [hj_eq, hsz]; exact jFin.2
  have hlog_S : Nat.log 2 (S.card + 1) ≤ Nat.log 2 (S.card + 2) := Nat.log_mono_right (by omega)
  unfold jumpStepWithCost
  simp only [hj_lt, ↓reduceDIte]
  let pCur := c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt
  have hp_spec : pCur.items = S.filter (fun K => partIndex c.seps K = jFin) ∧
      pCur.Valid (c.seps[jFin.1]?) := by
    simpa only [pCur, hj_eq] using hparts jFin (by rw [← hj_eq]; exact hj_lt)
  obtain ⟨hp_items, hp_intv, hp_intset, hp_dpv, hp_dpk, hp_dpf⟩ := hp_spec
  have hP_eq : internalOfUpper (c.seps[jFin.1]?) pCur.items =
      S.filter (IsInternalInPart c.seps jFin) := by
    rw [hp_items]; exact internalOfUpper_eq_filter_isInternal c.seps S jFin
  have hdp_cost_bnd : ∀ (x : Interval α),
      (AVLMap.findWithCost x pCur.dp).2 ≤ 2 * Nat.log 2 (S.card + 2) + 1 := by
    intro x
    have h1 := (AVLMap.findWithCost_spec x hp_dpv).2.2
    have h2 := hp_dpv.cachedHeight_le_two_mul_log
    have hcard_le : pCur.dp.keys.card ≤ S.card := by
      rw [hp_dpk, hP_eq]; exact Finset.card_filter_le _ _
    have hlog_dp : Nat.log 2 (pCur.dp.keys.card + 1) ≤ Nat.log 2 (S.card + 2) :=
      Nat.log_mono_right (by omega)
    omega
  have hlc_bnd : ∀ x, (c.globalTree.queryLC x).2 ≤ 2 * Nat.log 2 (S.card + 2) + 1 := fun x => by
    have h := (IntervalMinTree.queryLC_spec x hgtv).2
    rw [hgtset] at h; omega
  have hrk_bnd : ∀ x,
      (StaticMap.rankWithCost x c.sepMap).2 ≤ Nat.log 2 (S.card + 2) + 3 := fun x => by
    have h := (sepMap_rankWithCost_spec hsort hsepm x).2; omega
  have hisInt_iff : (match c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]? with
      | none => true
      | some s => decide (I.finish < s.val.start)) = true ↔ IsInternalInPart c.seps jFin I := by
    rw [hj_eq, isInternalInPart_iff]
    cases h : c.seps[jFin.1]? <;> simp [jFin]
  by_cases hIint_bool : (match c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]? with
      | none => true
      | some s => decide (I.finish < s.val.start)) = true
  · simp only [hIint_bool, ↓reduceIte]
    have hIint : IsInternalInPart c.seps jFin I := hisInt_iff.mp hIint_bool
    have hI_in_P : I ∈ S.filter (IsInternalInPart c.seps jFin) := Finset.mem_filter.mpr ⟨hIS, hIint⟩
    have hlk_eq : (AVLMap.findWithCost I pCur.dp).1 =
        some (chainSummary (S.filter (IsInternalInPart c.seps jFin)) I) := by
      have h := hp_dpf I (by rwa [hP_eq])
      simpa only [hP_eq] using h
    change (let lk := AVLMap.findWithCost I pCur.dp; _)
    rw [hlk_eq]
    dsimp only [Option.getD]
    let r := (chainSummary (S.filter (IsInternalInPart c.seps jFin)) I).1
    let e := (chainSummary (S.filter (IsInternalInPart c.seps jFin)) I).2
    obtain ⟨heS, heInt, hnone_e, hsome_e⟩ := greedyChain_internal_bridge hsort hIS hIint
    have hlc1_spec := IntervalMinTree.queryLC_spec e hgtv
    rw [hgtset] at hlc1_spec
    have hc_lk := hdp_cost_bnd I
    have hc_lc1 := hlc_bnd e
    have hc_rk := hrk_bnd ⟨I⟩
    cases hlc1 : (c.globalTree.queryLC e).1 with
    | none =>
      have hlc1' : leftmostCompatible S e = none := hlc1_spec.1.symm.trans hlc1
      dsimp only
      exact ⟨⟨fun _ => (hnone_e hlc1').symm, fun _ h => by cases h⟩, by
        linarith only [hc_rk, hc_lk, hc_lc1]⟩
    | some J₁ =>
      have hlc1' : leftmostCompatible S e = some J₁ := hlc1_spec.1.symm.trans hlc1
      have hJ₁S : J₁ ∈ S := leftmostCompatible_mem hlc1'
      obtain ⟨hJ₁len, hJ₁case⟩ := hsome_e J₁ hlc1'
      have hrk1_eq : (StaticMap.rankWithCost ⟨J₁⟩ c.sepMap).1 = (partIndex c.seps J₁).1 :=
        (sepMap_rankWithCost_spec hsort hsepm ⟨J₁⟩).1
      have hc_rk1 := hrk_bnd ⟨J₁⟩
      dsimp only
      split_ifs with hgt1
      · refine ⟨⟨(fun h => by cases h), ?_⟩, by linarith only [hc_rk, hc_lk, hc_lc1, hc_rk1]⟩
        intro J hJ; cases hJ
        exact ⟨hJ₁S, by rw [← hj_eq, ← hrk1_eq]; exact hgt1, hJ₁len⟩
      · have hJ₁ext : IsExternalInPart c.seps jFin J₁ := by
          rcases hJ₁case with hlt | hext
          · exact absurd (by rw [hj_eq, hrk1_eq]; exact hlt) hgt1
          · exact hext
        have hlc2_spec := IntervalMinTree.queryLC_spec J₁ hgtv
        rw [hgtset] at hlc2_spec
        have hc_lc2 := hlc_bnd J₁
        cases hlc2 : (c.globalTree.queryLC J₁).1 with
        | none =>
          have hlc2' : leftmostCompatible S J₁ = none := hlc2_spec.1.symm.trans hlc2
          dsimp only
          refine ⟨⟨fun _ => ?_, fun _ h => by cases h⟩,
            by linarith only [hc_rk, hc_lk, hc_lc1, hc_rk1, hc_lc2]⟩
          rw [hJ₁len, greedyChain_of_none hlc2']; simp
        | some J₂ =>
          have hlc2' : leftmostCompatible S J₁ = some J₂ := hlc2_spec.1.symm.trans hlc2
          have hJ₂S : J₂ ∈ S := leftmostCompatible_mem hlc2'
          have hJ₁chain : (greedyChain S J₁).length = 1 + (greedyChain S J₂).length := by
            rw [greedyChain_of_some hlc2', List.length_cons]; omega
          have hrk2_eq : (StaticMap.rankWithCost ⟨J₂⟩ c.sepMap).1 = (partIndex c.seps J₂).1 :=
            (sepMap_rankWithCost_spec hsort hsepm ⟨J₂⟩).1
          have hc_rk2 := hrk_bnd ⟨J₂⟩
          dsimp only
          split_ifs with hgt2
          · refine ⟨⟨(fun h => by cases h), ?_⟩,
              by linarith only [hc_rk, hc_lk, hc_lc1, hc_rk1, hc_lc2, hc_rk2]⟩
            intro J hJ; cases hJ
            refine ⟨hJ₂S, by rw [← hj_eq, ← hrk2_eq]; exact hgt2, ?_⟩
            dsimp only [r] at hJ₁len ⊢
            rw [hJ₁len, hJ₁chain]; omega
          · have hex2 := external_exits_in_two_lc hsort hJ₁ext hlc2'
            have hJ₂ext_and : IsExternalInPart c.seps jFin J₂ ∧
                ∀ J₃, leftmostCompatible S J₂ = some J₃ → jFin.1 < (partIndex c.seps J₃).1 := by
              rcases hex2 with hlt | hpair
              · exact absurd (by rw [hj_eq, hrk2_eq]; exact hlt) hgt2
              · exact hpair
            have hlc3_spec := IntervalMinTree.queryLC_spec J₂ hgtv
            rw [hgtset] at hlc3_spec
            have hc_lc3 := hlc_bnd J₂
            cases hlc3 : (c.globalTree.queryLC J₂).1 with
            | none =>
              have hlc3' : leftmostCompatible S J₂ = none := hlc3_spec.1.symm.trans hlc3
              dsimp only
              refine ⟨⟨fun _ => ?_, fun _ h => by cases h⟩,
                by linarith only [hc_rk, hc_lk, hc_lc1, hc_rk1, hc_lc2, hc_rk2, hc_lc3]⟩
              rw [hJ₁len, hJ₁chain, greedyChain_of_none hlc3']; simp
            | some J₃ =>
              have hlc3' : leftmostCompatible S J₂ = some J₃ := hlc3_spec.1.symm.trans hlc3
              have hJ₃S : J₃ ∈ S := leftmostCompatible_mem hlc3'
              have hJ₂chain : (greedyChain S J₂).length = 1 + (greedyChain S J₃).length := by
                rw [greedyChain_of_some hlc3', List.length_cons]; omega
              dsimp only
              refine ⟨⟨(fun h => by cases h), ?_⟩,
                by linarith only [hc_rk, hc_lk, hc_lc1, hc_rk1, hc_lc2, hc_rk2, hc_lc3]⟩
              intro J hJ; cases hJ
              refine ⟨hJ₃S, hJ₂ext_and.2 J₃ hlc3', ?_⟩
              rw [hJ₁len, hJ₁chain, hJ₂chain]; omega
  · have hIint_false : (match c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]? with
        | none => true
        | some s => decide (I.finish < s.val.start)) = false :=
      Bool.eq_false_iff.mpr hIint_bool
    simp only [hIint_false, Bool.false_eq_true, ↓reduceIte]
    have hIext : IsExternalInPart c.seps jFin I := by
      rcases isInternal_or_isExternal c.seps jFin rfl with h | h
      · exact absurd (hisInt_iff.mpr h) hIint_bool
      · exact h
    have hlc1_spec := IntervalMinTree.queryLC_spec I hgtv
    rw [hgtset] at hlc1_spec
    have hc_rk := hrk_bnd ⟨I⟩
    have hc_lc1 := hlc_bnd I
    cases hlc1 : (c.globalTree.queryLC I).1 with
    | none =>
      have hlc1' : leftmostCompatible S I = none := hlc1_spec.1.symm.trans hlc1
      dsimp only
      exact ⟨⟨fun _ => by simp [greedyChain_of_none hlc1'], fun _ h => by cases h⟩,
        by linarith only [hc_rk, hc_lc1]⟩
    | some J₁ =>
      have hlc1' : leftmostCompatible S I = some J₁ := hlc1_spec.1.symm.trans hlc1
      have hJ₁S : J₁ ∈ S := leftmostCompatible_mem hlc1'
      have hIchain : (greedyChain S I).length = 1 + (greedyChain S J₁).length := by
        rw [greedyChain_of_some hlc1', List.length_cons]; omega
      have hrk1_eq : (StaticMap.rankWithCost ⟨J₁⟩ c.sepMap).1 = (partIndex c.seps J₁).1 :=
        (sepMap_rankWithCost_spec hsort hsepm ⟨J₁⟩).1
      have hc_rk1 := hrk_bnd ⟨J₁⟩
      dsimp only
      split_ifs with hgt1
      · refine ⟨⟨(fun h => by cases h), ?_⟩, by linarith only [hc_rk, hc_lc1, hc_rk1]⟩
        intro J hJ; cases hJ
        exact ⟨hJ₁S, by rw [← hj_eq, ← hrk1_eq]; exact hgt1, hIchain⟩
      · have hex1 := external_exits_in_two_lc hsort hIext hlc1'
        have hJ₁ext_and : IsExternalInPart c.seps jFin J₁ ∧
            ∀ J₂, leftmostCompatible S J₁ = some J₂ → jFin.1 < (partIndex c.seps J₂).1 := by
          rcases hex1 with hlt | hpair
          · exact absurd (by rw [hj_eq, hrk1_eq]; exact hlt) hgt1
          · exact hpair
        have hlc2_spec := IntervalMinTree.queryLC_spec J₁ hgtv
        rw [hgtset] at hlc2_spec
        have hc_lc2 := hlc_bnd J₁
        cases hlc2 : (c.globalTree.queryLC J₁).1 with
        | none =>
          have hlc2' : leftmostCompatible S J₁ = none := hlc2_spec.1.symm.trans hlc2
          dsimp only
          refine ⟨⟨fun _ => ?_, fun _ h => by cases h⟩,
            by linarith only [hc_rk, hc_lc1, hc_rk1, hc_lc2]⟩
          rw [hIchain, greedyChain_of_none hlc2']; simp
        | some J₂ =>
          have hlc2' : leftmostCompatible S J₁ = some J₂ := hlc2_spec.1.symm.trans hlc2
          have hJ₂S : J₂ ∈ S := leftmostCompatible_mem hlc2'
          have hJ₁chain : (greedyChain S J₁).length = 1 + (greedyChain S J₂).length := by
            rw [greedyChain_of_some hlc2', List.length_cons]; omega
          dsimp only
          refine ⟨⟨(fun h => by cases h), ?_⟩,
            by linarith only [hc_rk, hc_lc1, hc_rk1, hc_lc2]⟩
          intro J hJ; cases hJ
          exact ⟨hJ₂S, hJ₁ext_and.2 J₂ hlc2', by omega⟩

/-- Iterate `jumpStepWithCost` across at most `fuel` parts, returning `(chainLength, visits)`. -/
@[expose] def jumpLoopWithCost : ℕ → SqrtDisState α → Interval α → ℕ × ℕ
  | 0, _, _ => (0, 1)
  | fuel + 1, c, I =>
    let st := jumpStepWithCost c I
    match st.1.2 with
    | none => (st.1.1, st.2)
    | some J =>
      let rest := jumpLoopWithCost fuel c J
      (st.1.1 + rest.1, st.2 + rest.2)

private theorem jumpLoopWithCost_spec {S : Finset (Interval α)} {c : SqrtDisState α}
    (hr : SqrtDisState.Rep S c) :
    ∀ (fuel : ℕ) (I : Interval α), I ∈ S → c.parts.size - (partIndex c.seps I).1 ≤ fuel →
      (jumpLoopWithCost fuel c I).1 = (greedyChain S I).length ∧
      (jumpLoopWithCost fuel c I).2 ≤
        (c.parts.size - (partIndex c.seps I).1) * (12 * Nat.log 2 (S.card + 2) + 16) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro I _ hle
    have hsz := hr.2.2.2.2.2.2.2.1
    have hlt := (partIndex c.seps I).2
    omega
  | succ fuel ih =>
    intro I hIS hle
    have hsz := hr.2.2.2.2.2.2.2.1
    have hlt := (partIndex c.seps I).2
    obtain ⟨⟨hnone, hsome⟩, hcost⟩ := jumpStepWithCost_spec hr hIS
    simp only [jumpLoopWithCost]
    cases hnext : (jumpStepWithCost c I).1.2 with
    | none =>
      refine ⟨hnone hnext, ?_⟩
      have hpos : 1 ≤ c.parts.size - (partIndex c.seps I).1 := by omega
      nlinarith only [hcost, hpos]
    | some J =>
      obtain ⟨hJS, hJgt, hJlen⟩ := hsome J hnext
      have hJle : c.parts.size - (partIndex c.seps J).1 ≤ fuel := by omega
      obtain ⟨hr_eq, hr_cost⟩ := ih J hJS hJle
      dsimp only
      refine ⟨by rw [hr_eq]; omega, ?_⟩
      have hstep : c.parts.size - (partIndex c.seps J).1 + 1 ≤
          c.parts.size - (partIndex c.seps I).1 := by omega
      nlinarith only [hcost, hr_cost, hstep]

/-- Executable `O(√n log n)` DIS query returning `(optIS S, visits)`. -/
@[expose] def sqrtDisQueryWithCost (c : SqrtDisState α) : ℕ × ℕ :=
  match c.globalTree.queryEarliest with
  | none => (0, 1)
  | some I =>
    let res := jumpLoopWithCost c.parts.size c I
    (res.1, res.2 + 1)

/-- Exact correctness (`= optIS S`) and `O(√n log n)` visit bound of `sqrtDisQueryWithCost`. -/
theorem sqrtDisQueryWithCost_spec {S : Finset (Interval α)} {c : SqrtDisState α}
    (hr : SqrtDisState.Rep S c) :
    (sqrtDisQueryWithCost c).1 = optIS S ∧
    (sqrtDisQueryWithCost c).2 ≤
      900 * (Nat.sqrt S.card + 1) * (Nat.log 2 (S.card + 2) + 1) := by
  have hparts_le := hr.parts_size_le
  have hgtv := hr.2.2.2.1
  have hgtset := hr.2.2.2.2.1
  have hearl : c.globalTree.queryEarliest = earliestInterval S := by
    rw [IntervalMinTree.queryEarliest_eq hgtv, hgtset]
  unfold sqrtDisQueryWithCost
  rw [hearl]
  cases h : earliestInterval S with
  | none =>
    dsimp only
    have h1 : 1 ≤ Nat.sqrt S.card + 1 := by omega
    have h2 : 1 ≤ Nat.log 2 (S.card + 2) + 1 := by omega
    refine ⟨?_, by nlinarith only [h1, h2]⟩
    rw [← greedyIS_eq_optIS, greedyIS_of_none h]; rfl
  | some I =>
    dsimp only
    have hIS : I ∈ S := earliestInterval_mem h
    obtain ⟨hl_eq, hl_cost⟩ := jumpLoopWithCost_spec hr c.parts.size I hIS (Nat.sub_le _ _)
    refine ⟨?_, ?_⟩
    · rw [← greedyIS_eq_optIS, greedyIS_of_some h]; exact hl_eq
    · have hsub : c.parts.size - (partIndex c.seps I).1 ≤ 50 * (Nat.sqrt S.card + 1) :=
        (Nat.sub_le _ _).trans hparts_le
      have h1 : 1 ≤ Nat.sqrt S.card + 1 := by omega
      have h2 : 1 ≤ Nat.log 2 (S.card + 2) + 1 := by omega
      nlinarith only [hl_cost, hsub, h1, h2]

/-! ### Balanced Epoch Reconstruction (`rebuildEpochWithCost`) -/

/-- Build an array of `SqrtPart`s from `S` and strictly sorted separators `seps`, returning
`(partsArray, totalVisits)`. -/
@[expose] def buildAllPartsAux (S : Finset (Interval α)) (seps : List (StartOrd α)) :
    List (Fin (seps.length + 1)) → List (SqrtPart α) × ℕ
  | [] => ([], 0)
  | j :: rest =>
    let pRes := SqrtPart.buildWithCost (seps[j.1]?) (S.filter (fun I => partIndex seps I = j))
    let rRes := buildAllPartsAux S seps rest
    (pRes.1 :: rRes.1, pRes.2 + rRes.2)

private theorem buildAllPartsAux_length (S : Finset (Interval α)) (seps : List (StartOrd α))
    (js : List (Fin (seps.length + 1))) :
    (buildAllPartsAux S seps js).1.length = js.length := by
  induction js with
  | nil => rfl
  | cons _ _ ih => simp [buildAllPartsAux, ih]

private theorem buildAllPartsAux_spec (S : Finset (Interval α)) (seps : List (StartOrd α))
    (js : List (Fin (seps.length + 1))) :
    let res := buildAllPartsAux S seps js
    (∀ i (hi : i < js.length),
      let j := js[i]'hi
      (res.1[i]'(by rw [buildAllPartsAux_length]; exact hi)).items =
        S.filter (fun I => partIndex seps I = j) ∧
      (res.1[i]'(by rw [buildAllPartsAux_length]; exact hi)).Valid (seps[j.1]?)) ∧
    res.2 ≤ (js.map (fun j => (S.filter (fun I => partIndex seps I = j)).card)).sum *
        (8 * Nat.log 2 (2 * S.card + 1) + 5) + 2 * js.length := by
  induction js with
  | nil => simp [buildAllPartsAux]
  | cons j rest ih =>
    obtain ⟨hget, hcost⟩ := ih
    obtain ⟨hp_it, hp_v, hp_c⟩ :=
      SqrtPart.buildWithCost_spec (seps[j.1]?) (S.filter (fun I => partIndex seps I = j))
    simp only [buildAllPartsAux, List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨hp_it, hp_v⟩
      | succ i => exact hget i (by omega)
    · have hcard_le : (S.filter (fun I => partIndex seps I = j)).card ≤ S.card :=
        Finset.card_filter_le _ _
      have hlog : Nat.log 2 (2 * (S.filter (fun I => partIndex seps I = j)).card + 1) ≤
          Nat.log 2 (2 * S.card + 1) := Nat.log_mono_right (by omega)
      have hmul : (S.filter (fun I => partIndex seps I = j)).card *
          (8 * Nat.log 2 (2 * (S.filter (fun I => partIndex seps I = j)).card + 1) + 5) ≤
          (S.filter (fun I => partIndex seps I = j)).card * (8 * Nat.log 2 (2 * S.card + 1) + 5) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith only [hp_c, hcost, hmul]

theorem sortedStartOrd_spec (S : Finset (Interval α)) :
    let sorted := (S.image StartOrd.mk).sort (· ≤ ·)
    sorted.length = S.card ∧
    sorted.Pairwise (· < ·) ∧
    (∀ x, x ∈ sorted ↔ x.val ∈ S) := by
  let sorted := (S.image StartOrd.mk).sort (· ≤ ·)
  have hlen : sorted.length = S.card := by
    rw [Finset.length_sort, Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
  have hpw_le : sorted.Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
  have hnd : sorted.Nodup := Finset.sort_nodup _ (· ≤ ·)
  have hpw_lt : sorted.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpw_le ⊢
    intro i j hi hj hij
    have hle := hpw_le i j hi hj hij
    have hne : sorted[i] ≠ sorted[j] := by
      intro heq
      have hfin := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      exact absurd (congrArg Fin.val hfin) (ne_of_lt hij)
    exact lt_of_le_of_ne hle hne
  refine ⟨hlen, hpw_lt, fun x => ?_⟩
  simp only [Finset.mem_sort, Finset.mem_image]
  exact ⟨fun ⟨I, hI, hIx⟩ => hIx ▸ hI, fun hx => ⟨x.val, hx, rfl⟩⟩

/-- Build strictly balanced epoch separators from `S` for block size `B ≥ 2`: `[]` if `|S| ≤ 2B`,
otherwise `(q - 1)` separators at indices `B, 2B, ..., (q - 1)B` where `q = |S| / B ≥ 2`, so every
resulting part has size in `[B, 2B]`. -/
@[expose] def buildEpochSeps (B : ℕ) (S : Finset (Interval α)) : List (StartOrd α) :=
  let sorted := (S.image StartOrd.mk).sort (· ≤ ·)
  if h : 2 * max 1 B < sorted.length then
    let M := max 1 B
    let q := sorted.length / M
    (List.finRange (q - 1)).map fun i =>
      sorted[(i.1 + 1) * M]'(by
        have hpos : 1 ≤ M := le_max_left 1 B
        have hle : (i.1 + 1) * M ≤ (q - 1) * M := Nat.mul_le_mul_right _ (by omega)
        have hq : q * M ≤ sorted.length := Nat.div_mul_le_self _ _
        have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have h1M : M ≤ q * M := Nat.le_mul_of_pos_left M (by omega)
        have hlt : (q - 1) * M < q * M := by rw [Nat.sub_mul, Nat.one_mul]; omega
        omega)
  else
    []

/-- When `|S| ≤ 2 * max 1 B`, `buildEpochSeps B S` returns `[]`. -/
theorem buildEpochSeps_of_not_gt {B : ℕ} {S : Finset (Interval α)}
    (h : ¬ 2 * max 1 B < ((S.image StartOrd.mk).sort (· ≤ ·)).length) :
    buildEpochSeps B S = [] := by
  unfold buildEpochSeps
  simp only [h, ↓reduceDIte]

/-- When `2 * max 1 B < |S|`, `buildEpochSeps B S` returns `q - 1` evenly spaced separators. -/
theorem buildEpochSeps_of_gt {B : ℕ} {S : Finset (Interval α)}
    (h : 2 * max 1 B < ((S.image StartOrd.mk).sort (· ≤ ·)).length) :
    let sorted := (S.image StartOrd.mk).sort (· ≤ ·)
    let M := max 1 B
    let q := sorted.length / M
    buildEpochSeps B S = (List.finRange (q - 1)).map fun i =>
      sorted[(i.1 + 1) * M]'(by
        have hpos : 1 ≤ M := le_max_left 1 B
        have hle : (i.1 + 1) * M ≤ (q - 1) * M := Nat.mul_le_mul_right _ (by omega)
        have hq : q * M ≤ sorted.length := Nat.div_mul_le_self _ _
        have hq2 : 2 ≤ q :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp only [sorted, M]; omega)
        have h1M : M ≤ q * M := Nat.le_mul_of_pos_left M (by omega)
        have hlt : (q - 1) * M < q * M := by rw [Nat.sub_mul, Nat.one_mul]; omega
        omega) := by
  unfold buildEpochSeps
  simp only [h, ↓reduceDIte]

private theorem buildEpochSeps_spec {B : ℕ} (hB : 2 ≤ B) (S : Finset (Interval α)) :
    let seps := buildEpochSeps B S
    seps.Pairwise (· < ·) ∧
    seps.length ≤ S.card ∧
    (∀ j : Fin (seps.length + 1),
      (S.filter (fun I => partIndex seps I = j)).card ≤ 2 * B) ∧
    (∀ i (hi : i + 1 < seps.length + 1),
      B / 2 ≤ (S.filter (fun I => partIndex seps I = ⟨i, by omega⟩)).card) := by
  suffices h : ∀ (seps : List (StartOrd α)), seps = buildEpochSeps B S →
      seps.Pairwise (· < ·) ∧
      seps.length ≤ S.card ∧
      (∀ j : Fin (seps.length + 1),
        (S.filter (fun I => partIndex seps I = j)).card ≤ 2 * B) ∧
      (∀ i (hi : i + 1 < seps.length + 1),
        B / 2 ≤ (S.filter (fun I => partIndex seps I = ⟨i, by omega⟩)).card) from h _ rfl
  intro seps hseps_def
  obtain ⟨hlen, hpw, hmem⟩ := sortedStartOrd_spec S
  let sorted := (S.image StartOrd.mk).sort (· ≤ ·)
  have hmaxB : max 1 B = B := max_eq_right (by omega)
  by_cases hbig : 2 * max 1 B < sorted.length
  · have hseps_eq : seps = (List.finRange (sorted.length / max 1 B - 1)).map fun i =>
        sorted[(i.1 + 1) * max 1 B]'(by
          have hpos : 1 ≤ max 1 B := le_max_left 1 B
          have hle : (i.1 + 1) * max 1 B ≤ (sorted.length / max 1 B - 1) * max 1 B :=
            Nat.mul_le_mul_right _ (by omega)
          have hq : (sorted.length / max 1 B) * max 1 B ≤ sorted.length := Nat.div_mul_le_self _ _
          have hq2 : 2 ≤ sorted.length / max 1 B :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have h1M : max 1 B ≤ (sorted.length / max 1 B) * max 1 B :=
            Nat.le_mul_of_pos_left _ (by omega)
          have hlt : (sorted.length / max 1 B - 1) * max 1 B <
              (sorted.length / max 1 B) * max 1 B := by
            rw [Nat.sub_mul, Nat.one_mul]; omega
          omega) := by
      rw [hseps_def]; unfold buildEpochSeps; simp only [sorted, hbig, ↓reduceDIte]
    let q := S.card / B
    have hq_eq : sorted.length / max 1 B = q := by rw [hlen, hmaxB]
    have hq2 : 2 ≤ q := by
      have : 2 * B ≤ S.card := by rw [hmaxB, hlen] at hbig; omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hseps_len : seps.length = q - 1 := by
      rw [hseps_eq, List.length_map, List.length_finRange, hq_eq]
    have hseps_get : ∀ (k : ℕ) (hk : k < seps.length),
        seps[k]'hk = sorted[(k + 1) * B]'(by
          have hq : q * B ≤ S.card := Nat.div_mul_le_self _ _
          have hk1 : k + 1 ≤ q - 1 := by omega
          have hmul : (k + 1) * B ≤ (q - 1) * B := Nat.mul_le_mul_right B hk1
          have h1B : B ≤ q * B := Nat.le_mul_of_pos_left B (by omega)
          have hlt : (q - 1) * B < q * B := by rw [Nat.sub_mul, Nat.one_mul]; omega
          have hlen' : sorted.length = S.card := hlen
          omega) := by
      intro k hk
      simp only [hseps_eq, List.getElem_map, List.getElem_finRange]
      congr 1
      simp [hmaxB]
    have hseps_pw : seps.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [hseps_get i hi, hseps_get j hj]
      exact List.pairwise_iff_getElem.mp hpw _ _ _ _
        (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    -- Exact cardinality of part `j`: image of slice `[j*B, hi(j))` of `sorted`!
    have hpart_card : ∀ j : Fin (seps.length + 1),
        (S.filter (fun I => partIndex seps I = j)).card =
          (if j.1 < seps.length then B else S.card - seps.length * B) := by
      intro j
      let lo := j.1 * B
      let hi := if j.1 < seps.length then (j.1 + 1) * B else S.card
      have hqB : q * B ≤ S.card := Nat.div_mul_le_self _ _
      have hlo_le_hi : lo ≤ hi := by
        simp only [lo, hi]
        split_ifs with hlt
        · exact Nat.mul_le_mul_right B (by omega)
        · have hj_eq : j.1 = q - 1 := by omega
          rw [hj_eq]; have : (q - 1) * B ≤ q * B := Nat.mul_le_mul_right B (by omega); omega
      have hhi_le : hi ≤ sorted.length := by
        simp only [hi]
        rw [hlen]
        split_ifs with hlt
        · have : j.1 + 1 ≤ q - 1 := by omega
          have : (j.1 + 1) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
          omega
        · omega
      have hset_eq : S.filter (fun I => partIndex seps I = j) =
          ((sorted.take hi).drop lo).toFinset.image StartOrd.val := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨hIS, hpart⟩
          have hxmem : StartOrd.mk I ∈ sorted := (hmem ⟨I⟩).mpr hIS
          obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hxmem
          have hsr : sepRank seps ⟨I⟩ = j.1 := congrArg Fin.val hpart
          have hbounds := (sepRank_eq_iff hseps_pw (by omega : j.1 ≤ seps.length)).mp hsr
          have hlo_idx : lo ≤ idx := by
            by_cases hj0 : 0 < j.1
            · have hge := hbounds.1 hj0
              rw [hseps_get (j.1 - 1) (by omega), ← hidx_eq] at hge
              have hsub : (j.1 - 1 + 1) * B = lo := by simp only [lo]; congr 1; omega
              by_contra hlt
              have hlt' : idx < (j.1 - 1 + 1) * B := by omega
              exact not_lt_of_ge hge (List.pairwise_iff_getElem.mp hpw idx _ hidx _ hlt')
            · have : j.1 = 0 := by omega
              simp [lo, this]
          have hidx_hi : idx < hi := by
            simp only [hi]
            split_ifs with hlt
            · have hlt_sep := hbounds.2 hlt
              rw [hseps_get j.1 hlt, ← hidx_eq] at hlt_sep
              by_contra hge
              have hge' : (j.1 + 1) * B ≤ idx := Nat.le_of_not_lt hge
              rcases eq_or_lt_of_le hge' with rfl | hgt
              · exact lt_irrefl _ hlt_sep
              · exact lt_asymm hlt_sep (List.pairwise_iff_getElem.mp hpw _ idx _ hidx hgt)
            · rw [← hlen]; exact hidx
          refine ⟨⟨I⟩, ?_, rfl⟩
          rw [List.mem_iff_getElem]
          refine ⟨idx - lo, by rw [List.length_drop, List.length_take]; omega, ?_⟩
          rw [List.getElem_drop, List.getElem_take]
          have : lo + (idx - lo) = idx := by omega
          simpa [this] using hidx_eq
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hx
          rw [List.length_drop, List.length_take] at hk
          have hidx : lo + k < hi := by omega
          have hidx_len : lo + k < sorted.length := by omega
          have hx_sorted : x = sorted[lo + k]'hidx_len := by
            rw [← hk_eq, List.getElem_drop, List.getElem_take]
          have hIS : x.val ∈ S := (hmem x).mp (hx_sorted ▸ List.getElem_mem hidx_len)
          refine ⟨hIS, Fin.ext ?_⟩
          change sepRank seps x = j.1
          rw [sepRank_eq_iff hseps_pw (by omega)]
          refine ⟨fun hj0 => ?_, fun hlt => ?_⟩
          · rw [hseps_get (j.1 - 1) (by omega), hx_sorted]
            have hle_idx : (j.1 - 1 + 1) * B ≤ lo + k := by
              have : (j.1 - 1 + 1) * B = lo := by simp only [lo]; congr 1; omega
              omega
            rcases eq_or_lt_of_le hle_idx with heq | hlt'
            · simp [heq]
            · exact le_of_lt (List.pairwise_iff_getElem.mp hpw _ _ _ _ hlt')
          · rw [hseps_get j.1 hlt, hx_sorted]
            have hlt_idx : lo + k < (j.1 + 1) * B := by
              simp only [hi, hlt, ↓reduceIte] at hidx; exact hidx
            exact List.pairwise_iff_getElem.mp hpw _ _ _ _ hlt_idx
      rw [hset_eq, Finset.card_image_of_injective _ (fun a b h => StartOrd.ext h)]
      have hnd_slice : ((sorted.take hi).drop lo).Nodup :=
        ((Finset.sort_nodup _ (· ≤ ·)).take).drop
      rw [List.toFinset_card_of_nodup hnd_slice, List.length_drop, List.length_take]
      have hmin : min hi sorted.length = hi := min_eq_left hhi_le
      rw [hmin]
      simp only [lo, hi]
      split_ifs with hlt
      · rw [Nat.add_mul, Nat.one_mul]; omega
      · have hj_eq : j.1 = seps.length := by omega
        rw [hj_eq]
    refine ⟨hseps_pw, ?_, ?_, ?_⟩
    · have hq_le : q ≤ S.card := Nat.div_le_self _ _
      omega
    · intro j
      rw [hpart_card j]
      split_ifs with hlt
      · omega
      · have hmod : S.card < (q + 1) * B := by
          rw [Nat.add_mul, Nat.one_mul]
          have := Nat.div_add_mod S.card B
          have := Nat.mod_lt S.card (by omega : 0 < B)
          have : q * B = B * (S.card / B) := Nat.mul_comm _ _
          omega
        have hsub : seps.length * B = (q - 1) * B := by rw [hseps_len]
        rw [hsub]
        have h1 : (q - 1) * B + 2 * B = (q + 1) * B := by
          have : q - 1 + 2 = q + 1 := by omega
          rw [← Nat.add_mul, this]
        omega
    · intro i hi
      rw [hpart_card ⟨i, by omega⟩]
      have hlt : i < seps.length := by omega
      simp only [hlt, ↓reduceIte]
      omega
  · have hseps_nil : seps = [] := by
      rw [hseps_def]; unfold buildEpochSeps; simp only [sorted, hbig, ↓reduceDIte]
    rw [hseps_nil]
    refine ⟨List.Pairwise.nil, Nat.zero_le _, ?_, ?_⟩
    · intro j
      rw [hmaxB, hlen] at hbig
      exact (Finset.card_filter_le S _).trans (by omega)
    · intro i hi; simp at hi

private theorem sum_finRange_map (n : ℕ) (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
      Fin.sum_univ_succ, ih (f ∘ Fin.succ)]; rfl

/-- Rebuild the entire epoch structure for `S` (given valid `globalTree` with `intervalSet = S`),
setting `epochN := max 1 S.card` and returning `(newState, visits)` in `O(|S| log |S|)` visits. -/
@[expose] def rebuildEpochWithCost (S : Finset (Interval α)) (globalTree : IntervalMinTree α) :
    SqrtDisState α × ℕ :=
  let epochN := max 1 S.card
  let B := sqrtBlockSize epochN
  let seps := buildEpochSeps B S
  let sepRes := buildSepMapWithCost seps
  let partsRes := buildAllPartsAux S seps (List.finRange (seps.length + 1))
  (⟨epochN, globalTree, seps, sepRes.1, partsRes.1.toArray⟩, sepRes.2 + partsRes.2)

/-- Full specification of `rebuildEpochWithCost`: produces a valid `SqrtDisState` representing `S`
with `epochN = max 1 S.card` in `O(|S| * (log₂(|S| + 2) + 1))` visits. -/
theorem rebuildEpochWithCost_spec {S : Finset (Interval α)} {gt : IntervalMinTree α}
    (hgtv : gt.Valid) (hgtset : gt.intervalSet = S) :
    let res := rebuildEpochWithCost S gt
    SqrtDisState.Rep S res.1 ∧
    res.1.epochN = max 1 S.card ∧
    res.2 ≤ S.card * (8 * Nat.log 2 (S.card + 2) + 18) + 8 := by
  let epochN := max 1 S.card
  let B := sqrtBlockSize epochN
  have hB2 : 2 ≤ B := le_max_left 2 _
  obtain ⟨hseps_pw, hseps_len, hcard_hi, hcard_lo⟩ := buildEpochSeps_spec hB2 S
  let seps := buildEpochSeps B S
  obtain ⟨hsepm, hsep_cost⟩ := buildSepMapWithCost_spec hseps_pw
  have hplen : (buildAllPartsAux S seps (List.finRange (seps.length + 1))).1.length =
      seps.length + 1 := by
    rw [buildAllPartsAux_length, List.length_finRange]
  obtain ⟨hpget, hpcost⟩ := buildAllPartsAux_spec S seps (List.finRange (seps.length + 1))
  have hsum_parts : ((List.finRange (seps.length + 1)).map
      (fun j => (S.filter (fun I => partIndex seps I = j)).card)).sum = S.card := by
    rw [sum_finRange_map]
    rw [← Finset.card_biUnion]
    · congr 1; ext I
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hI, _⟩ => hI, fun hI => ⟨partIndex seps I, hI, rfl⟩⟩
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro I h1 h2; rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hsum_parts, List.length_finRange] at hpcost
  have hres_eq : rebuildEpochWithCost S gt =
      (⟨epochN, gt, seps, (buildSepMapWithCost seps).1,
        (buildAllPartsAux S seps (List.finRange (seps.length + 1))).1.toArray⟩,
       (buildSepMapWithCost seps).2 +
         (buildAllPartsAux S seps (List.finRange (seps.length + 1))).2) := rfl
  dsimp only
  rw [hres_eq]
  refine ⟨?_, rfl, ?_⟩
  · refine ⟨le_max_left 1 S.card, fun h => by dsimp only [epochN] at h ⊢; omega,
      by dsimp only [epochN]; omega, hgtv, hgtset, hseps_pw, hsepm, ?_, ?_, ?_, ?_⟩
    · exact List.size_toArray.trans hplen
    · intro j hj
      have hj' : j.1 < (List.finRange (seps.length + 1)).length := by
        rw [List.length_finRange]; exact j.2
      have hfin : (List.finRange (seps.length + 1))[j.1]'hj' = j := Fin.ext (by simp)
      have hget := hpget j.1 hj'
      simpa only [List.getElem_toArray, hfin] using hget
    · intro i hi
      have hi' : i < seps.length + 1 := by
        have hsz : (buildAllPartsAux S seps (List.finRange (seps.length + 1))).1.toArray.size =
            seps.length + 1 := List.size_toArray.trans hplen
        have hi0 : i < (buildAllPartsAux S seps
            (List.finRange (seps.length + 1))).1.toArray.size := hi
        omega
      have hget := hpget i (by rw [List.length_finRange]; exact hi')
      rw [List.getElem_toArray, hget.1]
      have hfin : (List.finRange (seps.length + 1))[i]'(by rw [List.length_finRange]; exact hi') =
          ⟨i, hi'⟩ := Fin.ext (by simp)
      rw [hfin]
      exact hcard_hi ⟨i, hi'⟩
    · intro i hi
      have hi' : i + 1 < seps.length + 1 := by
        have hsz : (buildAllPartsAux S seps (List.finRange (seps.length + 1))).1.toArray.size =
            seps.length + 1 := List.size_toArray.trans hplen
        have hi0 : i + 1 < (buildAllPartsAux S seps
            (List.finRange (seps.length + 1))).1.toArray.size := hi
        omega
      left
      have hget := hpget i (by rw [List.length_finRange]; omega)
      rw [List.getElem_toArray, hget.1]
      have hfin : (List.finRange (seps.length + 1))[i]'(by rw [List.length_finRange]; omega) =
          ⟨i, by omega⟩ := Fin.ext (by simp)
      rw [hfin]
      exact hcard_lo i hi'
  · have hlog2 : Nat.log 2 (2 * S.card + 1) ≤ Nat.log 2 (S.card + 2) + 1 :=
      le_trans (Nat.log_mono_right (by omega)) (log2_two_mul_le S.card)
    have hmul : S.card * (8 * Nat.log 2 (2 * S.card + 1) + 5) ≤
        S.card * (8 * (Nat.log 2 (S.card + 2) + 1) + 5) :=
      Nat.mul_le_mul_left S.card (by omega)
    nlinarith only [hsep_cost, hpcost, hseps_len, hmul]


end QueryAndUpdates

end Papers.arxiv_2203_14310
