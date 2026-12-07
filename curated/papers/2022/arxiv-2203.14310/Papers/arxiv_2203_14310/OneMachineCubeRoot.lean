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

public import Papers.arxiv_2203_14310.OneMachineCubePart
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Machine `O(n^{1/3} log³ n)` Dynamic Interval Scheduling (§2.3–2.4, `theorem:n13`)

This module completes Section 2 (`theorem:n13`, `main.tex:223-225, 623-750`) on top of
`OneMachineCubePart` as an executable `Cslib.DataStructure.StateTransitionImpl` of `disSpec α 1`
together with a `Cslib.DataStructure.Amortized` certificate proving
`O((⌊|S|^{1/3}⌋ + 1) * (log₂(|S| + 2) + 1)³)` amortized visit cost per insert, delete, and query.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section CubeRootDisSection

/-- Global state of the `O(n^{1/3} log³ n)` 1-machine DIS structure (§2.3–2.4). -/
structure CubeRootDisState (α : Type) [LinearOrder α] where
  /-- Epoch reference size `E ≥ 1`. -/
  epochN : ℕ
  /-- Number of updates executed in the current epoch (`< cubeLim epochN`). -/
  opsInEpoch : ℕ
  /-- Global `IntervalMinTree` supporting `O(log n)` global `LC` and `earliestInterval`. -/
  globalTree : IntervalMinTree α
  /-- Strictly sorted `StartOrd α` separators partitioning `S` into `≤ cubeR epochN + 1` parts. -/
  seps : List (StartOrd α)
  /-- Balanced static index over `seps`. -/
  sepMap : StaticMap (StartOrd α) ℕ
  /-- Per-part `CubePart` structures. -/
  parts : Array (CubePart α)

variable {α : Type} [LinearOrder α]

/-- Core representation invariant allowing `opsInEpoch ≤ cubeLim epochN` (right before an optional
epoch rebuild). -/
@[expose] def CubeRootDisState.CoreRep (S : Finset (Interval α))
    (c : CubeRootDisState α) : Prop :=
  1 ≤ c.epochN ∧
  c.opsInEpoch ≤ cubeLim c.epochN ∧
  S.card ≤ c.epochN + c.opsInEpoch ∧
  (2 ≤ c.epochN → c.epochN ≤ S.card + c.opsInEpoch) ∧
  c.globalTree.Valid ∧
  c.globalTree.intervalSet = S ∧
  c.seps.Pairwise (· < ·) ∧
  SepMapValid c.seps c.sepMap ∧
  c.parts.size = c.seps.length + 1 ∧
  c.parts.size ≤ cubeR c.epochN + 1 ∧
  (∀ j : Fin (c.seps.length + 1), (hj : j.1 < c.parts.size) →
    (S.filter (fun I => partIndex c.seps I = j)).card ≤ 2 * cubeB c.epochN + c.opsInEpoch ∧
    (c.parts[j.1]'hj).Rep (c.seps[j.1]?) (cubeR c.epochN) (cubeB c.epochN)
      (S.filter (fun I => partIndex c.seps I = j)))

/-- Full steady-state invariant (`opsInEpoch < cubeLim epochN`). -/
@[expose] def CubeRootDisState.Rep (S : Finset (Interval α))
    (c : CubeRootDisState α) : Prop :=
  c.opsInEpoch < cubeLim c.epochN ∧ CubeRootDisState.CoreRep S c

/-- Initial empty state representing `∅`. -/
@[expose] noncomputable def CubeRootDisState.empty : CubeRootDisState α :=
  let p0 := (CubePart.buildWithCost (α := α) none ∅).1
  ⟨1, 0, IntervalMinTree.empty, [], (buildSepMapWithCost (α := α) []).1, #[p0]⟩

/-- Initial empty state satisfies `CubeRootDisState.Rep ∅`. -/
theorem CubeRootDisState.rep_empty : CubeRootDisState.Rep (∅ : Finset (Interval α))
    (CubeRootDisState.empty (α := α)) := by
  have hp0 := (CubePart.buildWithCost_spec (α := α) none (R := cubeR 1) (B := cubeB 1)
    (by have := two_le_cubeR (E := 1) le_rfl; omega) distinctEndpoints_empty (by simp)).1
  have hsep := (buildSepMapWithCost_spec (α := α) List.Pairwise.nil).1
  unfold CubeRootDisState.Rep CubeRootDisState.CoreRep CubeRootDisState.empty
  dsimp only
  refine ⟨one_le_cubeLim le_rfl, le_rfl, Nat.zero_le _, by simp, fun h => by omega,
    IntervalMinTree.valid_empty, IntervalMinTree.intervalSet_empty, List.Pairwise.nil, hsep, rfl,
    by simp, fun j hj => ?_⟩
  have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
  have hfe : (∅ : Finset (Interval α)).filter (fun I => partIndex [] I = j) = ∅ := by simp
  refine ⟨by simp, ?_⟩
  rw [hfe]
  simpa [hj0] using hp0

/-- Steady-state epoch size satisfies `c.epochN ≤ 2 * S.card + 1`. -/
theorem CubeRootDisState.Rep.epochN_le {S : Finset (Interval α)} {c : CubeRootDisState α}
    (hr : c.Rep S) : c.epochN ≤ 2 * S.card + 1 := by
  by_cases h2 : 2 ≤ c.epochN
  · have hlim : c.opsInEpoch < c.epochN / 2 := by
      have h1 := hr.1
      rw [cubeLim_eq] at h1
      have h2' : max 1 (c.epochN / 2) = c.epochN / 2 := max_eq_right (by omega)
      omega
    have hlo := hr.2.2.2.2.1 h2
    omega
  · have := hr.2.1; omega

/-! #### Part-Jumping Query (`cubeRootDisQueryWithCost`) in `O(n^{1/3} log³ n)` Worst-Case -/

/-- One part-jumping step in `CubeRootDisState`, calling `evalPartWithCost` (`O(log³ n)`) on the
current part when `I` is internal and stepping via `globalTree.queryLC` to exit part `j`. -/
@[expose] def cubeJumpStepWithCost (c : CubeRootDisState α) (I : Interval α) :
    (ℕ × Option (Interval α)) × ℕ :=
  let rk := StaticMap.rankWithCost ⟨I⟩ c.sepMap
  let j := rk.1
  if hj : j < c.parts.size then
    if isInternalFlag (c.seps[j]?) I then
      let p := c.parts[j]'hj
      let ev := evalPartWithCost I p.dec.ett p.oracle
      let (r, e) := ev.1
      let lc1 := c.globalTree.queryLC e
      match lc1.1 with
      | none => ((r, none), rk.2 + ev.2 + lc1.2)
      | some J₁ =>
        let rk1 := StaticMap.rankWithCost ⟨J₁⟩ c.sepMap
        if j < rk1.1 then
          ((r, some J₁), rk.2 + ev.2 + lc1.2 + rk1.2)
        else
          let lc2 := c.globalTree.queryLC J₁
          match lc2.1 with
          | none => ((r + 1, none), rk.2 + ev.2 + lc1.2 + rk1.2 + lc2.2)
          | some J₂ =>
            let rk2 := StaticMap.rankWithCost ⟨J₂⟩ c.sepMap
            if j < rk2.1 then
              ((r + 1, some J₂), rk.2 + ev.2 + lc1.2 + rk1.2 + lc2.2 + rk2.2)
            else
              let lc3 := c.globalTree.queryLC J₂
              ((r + 2, lc3.1), rk.2 + ev.2 + lc1.2 + rk1.2 + lc2.2 + rk2.2 + lc3.2)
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

private theorem internalOfUpper_eq_filter_isInternal' (seps : List (StartOrd α))
    (S : Finset (Interval α)) (j : Fin (seps.length + 1)) :
    internalOfUpper (seps[j.1]?) (S.filter (fun I => partIndex seps I = j)) =
      S.filter (IsInternalInPart seps j) := by
  ext I
  by_cases hj : j.1 < seps.length
  · simp [List.getElem?_eq_getElem hj, internalOfUpper_some, isInternalInPart_iff,
      Finset.mem_filter, and_assoc]
  · have hnone : seps[j.1]? = none := List.getElem?_eq_none (by omega)
    simp [hnone, internalOfUpper_none, isInternalInPart_iff, Finset.mem_filter]

/-- Exact specification and `O(log³ E)` bound for `cubeJumpStepWithCost`. -/
theorem cubeJumpStepWithCost_spec {S : Finset (Interval α)} {c : CubeRootDisState α}
    (hr : c.Rep S) {I : Interval α} (hIS : I ∈ S) :
    let res := cubeJumpStepWithCost c I
    ((res.1.2 = none → res.1.1 = (greedyChain S I).length) ∧
     (∀ J, res.1.2 = some J →
       J ∈ S ∧
       (partIndex c.seps I).1 < (partIndex c.seps J).1 ∧
       (greedyChain S I).length = res.1.1 + (greedyChain S J).length)) ∧
    res.2 ≤ 210 * (cubeLog c.epochN) ^ 3 := by
  obtain ⟨hops_lt, hE1, hops_le, hS_hi, _, hgtv, hgtset, hsort, hsepm, hsz, hpsz, hparts⟩ := hr
  set E := c.epochN
  set L := cubeLog E
  have hR2 : 2 ≤ cubeR E := two_le_cubeR hE1
  have hB_le : cubeB E ≤ 4 * E := cubeB_le_four_mul hE1
  have hL5 : 5 ≤ L := five_le_cubeLog hE1
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL5]
  have hLcu : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL5, hLsq]
  have hRL : cubeR E ≤ 4 * E := (cubeR_le_cubeB hE1).trans hB_le
  have hS_le_2E : S.card ≤ 2 * E := by
    have : cubeLim E ≤ max 1 (E / 2) := Nat.min_le_right _ _
    omega
  have hlog_S : Nat.log 2 (S.card + 1) + 1 ≤ L :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hlog_seps : Nat.log 2 c.seps.length + 1 ≤ L :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hlc_bnd : ∀ x, (c.globalTree.queryLC x).2 ≤ 2 * L + 1 := fun x => by
    have h := (IntervalMinTree.queryLC_spec x hgtv).2
    rw [hgtset] at h; omega
  have hrk_bnd : ∀ x, (StaticMap.rankWithCost x c.sepMap).2 ≤ L + 2 := fun x => by
    have h := (sepMap_rankWithCost_spec hsort hsepm x).2; omega
  obtain ⟨hrk_eq, _⟩ := sepMap_rankWithCost_spec hsort hsepm ⟨I⟩
  let jFin : Fin (c.seps.length + 1) := partIndex c.seps I
  have hj_eq : (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1 = jFin.1 := hrk_eq
  have hj_lt : (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1 < c.parts.size := by
    rw [hj_eq, hsz]; exact jFin.2
  unfold cubeJumpStepWithCost
  simp only [hj_lt, ↓reduceDIte]
  let pCur := c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt
  have hp_rep : pCur.Rep (c.seps[jFin.1]?) (cubeR E) (cubeB E)
      (S.filter (fun K => partIndex c.seps K = jFin)) := by
    simpa only [pCur, hj_eq] using (hparts jFin (by rw [← hj_eq]; exact hj_lt)).2
  have hP_eq : pCur.decSet ∪ pCur.buf = S.filter (IsInternalInPart c.seps jFin) := by
    rw [hp_rep.1]; exact internalOfUpper_eq_filter_isInternal' c.seps S jFin
  have hisInt_iff : isInternalFlag (c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]?) I = true ↔
      IsInternalInPart c.seps jFin I := by
    rw [hj_eq, isInternalInPart_iff]
    cases c.seps[jFin.1]? <;> simp [isInternalFlag_none, isInternalFlag_some, jFin]
  cases hflag : isInternalFlag (c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]?) I with
  | true =>
    simp only [↓reduceIte]
    have hIint : IsInternalInPart c.seps jFin I := hisInt_iff.mp hflag
    have hev_spec := evalPartWithCost_spec hp_rep.2.2.2.1.2.1 hp_rep.2.2.2.2.1 I
    have hnid_le : pCur.dec.ett.tour.nextId ≤ 2 * pCur.dec.active.initN := by
      have := hp_rep.2.2.2.1.2.2; omega
    have hinitN := hp_rep.2.2.2.2.2.2
    have hbuf_lt := hp_rep.2.2.2.2.2.1
    have hlog_ev : Nat.log 2 (pCur.dec.ett.tour.nextId + 2 * pCur.buf.card + 4) + 1 ≤ L := by
      have : pCur.dec.ett.tour.nextId + 2 * pCur.buf.card + 4 ≤ 32 * E + 16 := by omega
      exact Nat.add_le_add_right (Nat.log_mono_right this) 1
    have hc_ev : (evalPartWithCost I pCur.dec.ett pCur.oracle).2 ≤ 190 * L ^ 3 :=
      hev_spec.2.trans (Nat.mul_le_mul_left 190 (Nat.pow_le_pow_left hlog_ev 3))
    have hev_eq : (evalPartWithCost I pCur.dec.ett pCur.oracle).1 =
        chainSummary (S.filter (IsInternalInPart c.seps jFin)) I := by
      rw [hev_spec.1, hP_eq]; rfl
    set r := (evalPartWithCost I pCur.dec.ett pCur.oracle).1.1
    set e := (evalPartWithCost I pCur.dec.ett pCur.oracle).1.2
    have hr_eq : r = (chainSummary (S.filter (IsInternalInPart c.seps jFin)) I).1 := by
      rw [← hev_eq]
    have he_eq : e = (chainSummary (S.filter (IsInternalInPart c.seps jFin)) I).2 := by
      rw [← hev_eq]
    obtain ⟨heS, heInt, hnone_e, hsome_e⟩ := greedyChain_internal_bridge hsort hIS hIint
    rw [← he_eq] at heS heInt hnone_e hsome_e
    rw [← hr_eq] at hnone_e hsome_e
    have hlc1_spec := IntervalMinTree.queryLC_spec e hgtv
    rw [hgtset] at hlc1_spec
    have hc_rk := hrk_bnd ⟨I⟩
    have hc_lc1 := hlc_bnd e
    cases hlc1 : (c.globalTree.queryLC e).1 with
    | none =>
      have hlc1' : leftmostCompatible S e = none := hlc1_spec.1.symm.trans hlc1
      dsimp only
      exact ⟨⟨fun _ => (hnone_e hlc1').symm, fun _ h => (by cases h)⟩,
        by nlinarith only [hc_rk, hc_ev, hc_lc1, hL5, hLsq, hLcu]⟩
    | some J₁ =>
      have hlc1' : leftmostCompatible S e = some J₁ := hlc1_spec.1.symm.trans hlc1
      have hJ₁S : J₁ ∈ S := leftmostCompatible_mem hlc1'
      obtain ⟨hJ₁len, hJ₁case⟩ := hsome_e J₁ hlc1'
      have hrk1_eq : (StaticMap.rankWithCost ⟨J₁⟩ c.sepMap).1 = (partIndex c.seps J₁).1 :=
        (sepMap_rankWithCost_spec hsort hsepm ⟨J₁⟩).1
      have hc_rk1 := hrk_bnd ⟨J₁⟩
      dsimp only
      split_ifs with hgt1
      · refine ⟨⟨(fun h => by cases h), fun J hJ => ?_⟩,
          by nlinarith only [hc_rk, hc_ev, hc_lc1, hc_rk1, hL5, hLsq, hLcu]⟩
        cases hJ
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
          exact ⟨⟨fun _ => by rw [hJ₁len, greedyChain_of_none hlc2']; simp,
            fun _ h => (by cases h)⟩,
            by nlinarith only [hc_rk, hc_ev, hc_lc1, hc_rk1, hc_lc2, hL5, hLsq, hLcu]⟩
        | some J₂ =>
          have hlc2' : leftmostCompatible S J₁ = some J₂ := hlc2_spec.1.symm.trans hlc2
          have hJ₂S : J₂ ∈ S := leftmostCompatible_mem hlc2'
          have hJ₁ch : (greedyChain S J₁).length = 1 + (greedyChain S J₂).length := by
            rw [greedyChain_of_some hlc2', List.length_cons]; omega
          have hrk2_eq : (StaticMap.rankWithCost ⟨J₂⟩ c.sepMap).1 = (partIndex c.seps J₂).1 :=
            (sepMap_rankWithCost_spec hsort hsepm ⟨J₂⟩).1
          have hc_rk2 := hrk_bnd ⟨J₂⟩
          dsimp only
          split_ifs with hgt2
          · refine ⟨⟨(fun h => by cases h), fun J hJ => ?_⟩,
              by nlinarith only [hc_rk, hc_ev, hc_lc1, hc_rk1, hc_lc2, hc_rk2, hL5, hLsq, hLcu]⟩
            cases hJ
            exact ⟨hJ₂S, by rw [← hj_eq, ← hrk2_eq]; exact hgt2, by dsimp only; omega⟩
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
              exact ⟨⟨fun _ => by rw [hJ₁len, hJ₁ch, greedyChain_of_none hlc3']; simp,
                fun _ h => (by cases h)⟩,
                by nlinarith only [hc_rk, hc_ev, hc_lc1, hc_rk1, hc_lc2, hc_rk2, hc_lc3,
                  hL5, hLsq, hLcu]⟩
            | some J₃ =>
              have hlc3' : leftmostCompatible S J₂ = some J₃ := hlc3_spec.1.symm.trans hlc3
              have hJ₃S : J₃ ∈ S := leftmostCompatible_mem hlc3'
              have hJ₂ch : (greedyChain S J₂).length = 1 + (greedyChain S J₃).length := by
                rw [greedyChain_of_some hlc3', List.length_cons]; omega
              dsimp only
              refine ⟨⟨(fun h => by cases h), fun J hJ => ?_⟩,
                by nlinarith only [hc_rk, hc_ev, hc_lc1, hc_rk1, hc_lc2, hc_rk2, hc_lc3,
                  hL5, hLsq, hLcu]⟩
              cases hJ
              exact ⟨hJ₃S, hJ₂ext_and.2 J₃ hlc3', by omega⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hIext : IsExternalInPart c.seps jFin I := by
      rcases isInternal_or_isExternal c.seps jFin rfl with h | h
      · have h1 := hisInt_iff.mpr h; rw [hflag] at h1; cases h1
      · exact h
    have hlc1_spec := IntervalMinTree.queryLC_spec I hgtv
    rw [hgtset] at hlc1_spec
    have hc_rk := hrk_bnd ⟨I⟩
    have hc_lc1 := hlc_bnd I
    cases hlc1 : (c.globalTree.queryLC I).1 with
    | none =>
      have hlc1' : leftmostCompatible S I = none := hlc1_spec.1.symm.trans hlc1
      dsimp only
      exact ⟨⟨fun _ => by simp [greedyChain_of_none hlc1'], fun _ h => (by cases h)⟩,
        by nlinarith only [hc_rk, hc_lc1, hL5, hLsq, hLcu]⟩
    | some J₁ =>
      have hlc1' : leftmostCompatible S I = some J₁ := hlc1_spec.1.symm.trans hlc1
      have hJ₁S : J₁ ∈ S := leftmostCompatible_mem hlc1'
      have hIch : (greedyChain S I).length = 1 + (greedyChain S J₁).length := by
        rw [greedyChain_of_some hlc1', List.length_cons]; omega
      have hrk1_eq : (StaticMap.rankWithCost ⟨J₁⟩ c.sepMap).1 = (partIndex c.seps J₁).1 :=
        (sepMap_rankWithCost_spec hsort hsepm ⟨J₁⟩).1
      have hc_rk1 := hrk_bnd ⟨J₁⟩
      dsimp only
      split_ifs with hgt1
      · refine ⟨⟨(fun h => by cases h), fun J hJ => ?_⟩,
          by nlinarith only [hc_rk, hc_lc1, hc_rk1, hL5, hLsq, hLcu]⟩
        cases hJ
        exact ⟨hJ₁S, by rw [← hj_eq, ← hrk1_eq]; exact hgt1, hIch⟩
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
          exact ⟨⟨fun _ => by rw [hIch, greedyChain_of_none hlc2']; simp,
            fun _ h => (by cases h)⟩,
            by nlinarith only [hc_rk, hc_lc1, hc_rk1, hc_lc2, hL5, hLsq, hLcu]⟩
        | some J₂ =>
          have hlc2' : leftmostCompatible S J₁ = some J₂ := hlc2_spec.1.symm.trans hlc2
          have hJ₂S : J₂ ∈ S := leftmostCompatible_mem hlc2'
          have hJ₁ch : (greedyChain S J₁).length = 1 + (greedyChain S J₂).length := by
            rw [greedyChain_of_some hlc2', List.length_cons]; omega
          dsimp only
          refine ⟨⟨(fun h => by cases h), fun J hJ => ?_⟩,
            by nlinarith only [hc_rk, hc_lc1, hc_rk1, hc_lc2, hL5, hLsq, hLcu]⟩
          cases hJ
          exact ⟨hJ₂S, hJ₁ext_and.2 J₂ hlc2', by omega⟩

/-- Iterate `cubeJumpStepWithCost` across at most `fuel` parts. -/
@[expose] def cubeJumpLoopWithCost : ℕ → CubeRootDisState α → Interval α → ℕ × ℕ
  | 0, _, _ => (0, 1)
  | fuel + 1, c, I =>
    let st := cubeJumpStepWithCost c I
    match st.1.2 with
    | none => (st.1.1, st.2)
    | some J =>
      let rest := cubeJumpLoopWithCost fuel c J
      (st.1.1 + rest.1, st.2 + rest.2)

private theorem cubeJumpLoopWithCost_spec {S : Finset (Interval α)} {c : CubeRootDisState α}
    (hr : c.Rep S) :
    ∀ (fuel : ℕ) (I : Interval α), I ∈ S → c.parts.size - (partIndex c.seps I).1 ≤ fuel →
      (cubeJumpLoopWithCost fuel c I).1 = (greedyChain S I).length ∧
      (cubeJumpLoopWithCost fuel c I).2 ≤
        (c.parts.size - (partIndex c.seps I).1) * (210 * (cubeLog c.epochN) ^ 3) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro I _ hle
    have hsz := hr.2.2.2.2.2.2.2.2.2.1
    have hlt := (partIndex c.seps I).2
    omega
  | succ fuel ih =>
    intro I hIS hle
    have hsz := hr.2.2.2.2.2.2.2.2.2.1
    have hlt := (partIndex c.seps I).2
    obtain ⟨⟨hnone, hsome⟩, hcost⟩ := cubeJumpStepWithCost_spec hr hIS
    simp only [cubeJumpLoopWithCost]
    cases hnext : (cubeJumpStepWithCost c I).1.2 with
    | none =>
      refine ⟨hnone hnext, ?_⟩
      have hpos : 1 ≤ c.parts.size - (partIndex c.seps I).1 := by omega
      nlinarith only [hcost, hpos]
    | some J =>
      obtain ⟨hJS, hJgt, hJlen⟩ := hsome J hnext
      obtain ⟨hr_eq, hr_cost⟩ := ih J hJS (by omega)
      dsimp only
      refine ⟨by rw [hr_eq]; omega, ?_⟩
      have hstep : c.parts.size - (partIndex c.seps J).1 + 1 ≤
          c.parts.size - (partIndex c.seps I).1 := by omega
      nlinarith only [hcost, hr_cost, hstep]

/-- Executable `O(n^{1/3} log³ n)` DIS query returning `(optIS S, visits)`. -/
@[expose] def cubeRootDisQueryWithCost (c : CubeRootDisState α) : ℕ × ℕ :=
  match c.globalTree.queryEarliest with
  | none => (0, 1)
  | some I =>
    let res := cubeJumpLoopWithCost c.parts.size c I
    (res.1, res.2 + 1)

/-- Exact correctness (`= optIS S`) and `O(R(E) * log³ E)` worst-case bound of
`cubeRootDisQueryWithCost`. -/
theorem cubeRootDisQueryWithCost_spec {S : Finset (Interval α)} {c : CubeRootDisState α}
    (hr : c.Rep S) :
    (cubeRootDisQueryWithCost c).1 = optIS S ∧
    (cubeRootDisQueryWithCost c).2 ≤ 500 * cubeR c.epochN * (cubeLog c.epochN) ^ 3 := by
  have hE1 := hr.2.1
  have hR2 : 2 ≤ cubeR c.epochN := two_le_cubeR hE1
  have hL5 : 5 ≤ cubeLog c.epochN := five_le_cubeLog hE1
  have hLsq : cubeLog c.epochN ≤ (cubeLog c.epochN) ^ 2 := by nlinarith only [hL5]
  have hLcu : (cubeLog c.epochN) ^ 2 ≤ (cubeLog c.epochN) ^ 3 := by nlinarith only [hL5, hLsq]
  have hpsz : c.parts.size ≤ cubeR c.epochN + 1 := hr.2.2.2.2.2.2.2.2.2.2.1
  have hgtv := hr.2.2.2.2.2.1
  have hgtset := hr.2.2.2.2.2.2.1
  have hearl : c.globalTree.queryEarliest = earliestInterval S := by
    rw [IntervalMinTree.queryEarliest_eq hgtv, hgtset]
  unfold cubeRootDisQueryWithCost
  rw [hearl]
  cases h : earliestInterval S with
  | none =>
    dsimp only
    refine ⟨by rw [← greedyIS_eq_optIS, greedyIS_of_none h]; rfl,
      by nlinarith only [hR2, hL5, hLsq, hLcu]⟩
  | some I =>
    dsimp only
    have hIS : I ∈ S := earliestInterval_mem h
    obtain ⟨hl_eq, hl_cost⟩ := cubeJumpLoopWithCost_spec hr c.parts.size I hIS (Nat.sub_le _ _)
    refine ⟨by rw [← greedyIS_eq_optIS, greedyIS_of_some h]; exact hl_eq, ?_⟩
    have hsub : c.parts.size - (partIndex c.seps I).1 ≤ 2 * cubeR c.epochN := by omega
    have h1 := Nat.mul_le_mul_right (210 * (cubeLog c.epochN) ^ 3) hsub
    have hpos : 1 ≤ cubeR c.epochN * (cubeLog c.epochN) ^ 3 := by
      nlinarith only [hR2, hL5, hLsq, hLcu]
    nlinarith only [hl_cost, h1, hpos]

/-! #### Epoch Rebuild (`rebuildCubeEpochWithCost`) -/

/-- Exact separator properties for `buildEpochSeps` with block size `B ≥ 2`. -/
private theorem cubeBuildEpochSeps_spec {B : ℕ} (hB : 2 ≤ B) (S : Finset (Interval α)) :
    let seps := buildEpochSeps B S
    seps.Pairwise (· < ·) ∧
    seps.length ≤ S.card / B ∧
    (∀ j : Fin (seps.length + 1), (S.filter (fun I => partIndex seps I = j)).card ≤ 2 * B) := by
  suffices h : ∀ seps, seps = buildEpochSeps B S →
      seps.Pairwise (· < ·) ∧ seps.length ≤ S.card / B ∧
      (∀ j : Fin (seps.length + 1), (S.filter (fun I => partIndex seps I = j)).card ≤ 2 * B) from
    h _ rfl
  intro seps hseps_def
  obtain ⟨hlen, hpw, hmem⟩ := sortedStartOrd_spec S
  set sorted := (S.image StartOrd.mk).sort (· ≤ ·)
  have hlen' : sorted.length = S.card := hlen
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
              (sorted.length / max 1 B) * max 1 B := by rw [Nat.sub_mul, Nat.one_mul]; omega
          omega) := by
      rw [hseps_def]; exact buildEpochSeps_of_gt hbig
    let q := S.card / B
    have hq_eq : sorted.length / max 1 B = q := by rw [hlen, hmaxB]
    have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [hmaxB, hlen] at hbig; omega)
    have hseps_len : seps.length = q - 1 := by
      rw [hseps_eq, List.length_map, List.length_finRange, hq_eq]
    have hseps_get : ∀ (k : ℕ) (hk : k < seps.length),
        seps[k]'hk = sorted[(k + 1) * B]'(by
          have hq : q * B ≤ S.card := Nat.div_mul_le_self _ _
          have hmul : (k + 1) * B ≤ (q - 1) * B := Nat.mul_le_mul_right B (by omega)
          have h1B : B ≤ q * B := Nat.le_mul_of_pos_left B (by omega)
          have hlt : (q - 1) * B < q * B := by rw [Nat.sub_mul, Nat.one_mul]; omega
          omega) := by
      intro k hk
      simp only [hseps_eq, List.getElem_map, List.getElem_finRange]
      congr 1; simp [hmaxB]
    have hseps_pw : seps.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [hseps_get i hi, hseps_get j hj]
      exact List.pairwise_iff_getElem.mp hpw _ _ _ _
        (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    refine ⟨hseps_pw, by omega, fun j => ?_⟩
    let lo := j.1 * B
    let hi := if j.1 < seps.length then (j.1 + 1) * B else sorted.length
    have hlo_le_hi : lo ≤ hi := by
      simp only [lo, hi]; split_ifs with hlt
      · rw [Nat.add_mul, Nat.one_mul]; omega
      · have hq : q * B ≤ S.card := Nat.div_mul_le_self _ _
        have h1 : j.1 * B ≤ (q - 1) * B := Nat.mul_le_mul_right B (by omega)
        have h2 : (q - 1) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
        omega
    have hhi_le : hi ≤ sorted.length := by
      simp only [hi]; split_ifs with hlt
      · have hq : q * B ≤ S.card := Nat.div_mul_le_self _ _
        have h1 : (j.1 + 1) * B ≤ (q - 1) * B := Nat.mul_le_mul_right B (by omega)
        have h2 : (q - 1) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
        omega
      · exact le_rfl
    let slice := (sorted.take hi).drop lo
    have hsub : S.filter (fun I => partIndex seps I = j) ⊆ (slice.map StartOrd.val).toFinset := by
      intro I hI
      rw [Finset.mem_filter] at hI
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨⟨I⟩, ?_, rfl⟩
      have hxmem : StartOrd.mk I ∈ sorted := (hmem ⟨I⟩).mpr hI.1
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hxmem
      have hsr : sepRank seps ⟨I⟩ = j.1 := congrArg Fin.val hI.2
      obtain ⟨hlo_s, hhi_s⟩ := (sepRank_eq_iff hseps_pw (Nat.lt_succ_iff.mp j.2)).mp hsr
      have hlo_idx : lo ≤ idx := by
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · simp [lo, hj0]
        · have hsep := hlo_s hjpos
          rw [hseps_get (j.1 - 1) (by omega)] at hsep
          have hsub1 : j.1 - 1 + 1 = j.1 := by omega
          by_contra hlt
          have hlt' : sorted[idx]'hidx < sorted[(j.1 - 1 + 1) * B]'(by
              have hq : q * B ≤ S.card := Nat.div_mul_le_self _ _
              have hm : (j.1 - 1 + 1) * B ≤ (q - 1) * B := Nat.mul_le_mul_right B (by omega)
              have h1B : B ≤ q * B := Nat.le_mul_of_pos_left B (by omega)
              have h2 : (q - 1) * B < q * B := by rw [Nat.sub_mul, Nat.one_mul]; omega
              omega) :=
            List.pairwise_iff_getElem.mp hpw _ _ _ _ (by rw [hsub1]; omega)
          rw [hget] at hlt'
          exact not_lt_of_ge hsep hlt'
      have hhi_idx : idx < hi := by
        simp only [hi]; split_ifs with hlt
        · have hsep := hhi_s hlt
          rw [hseps_get j.1 hlt] at hsep
          by_contra hge
          have hle_s : sorted[(j.1 + 1) * B]'(by
              have hq : q * B ≤ S.card := Nat.div_mul_le_self _ _
              have hm : (j.1 + 1) * B ≤ (q - 1) * B := Nat.mul_le_mul_right B (by omega)
              have h2 : (q - 1) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
              omega) ≤ sorted[idx]'hidx := by
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt2
            · simp [heq]
            · exact le_of_lt (List.pairwise_iff_getElem.mp hpw _ _ _ _ hlt2)
          rw [hget] at hle_s
          exact not_lt_of_ge hle_s hsep
        · exact hidx
      rw [List.mem_iff_getElem]
      refine ⟨idx - lo, by simp [slice]; omega, ?_⟩
      simp [slice, List.getElem_drop, List.getElem_take, Nat.add_sub_cancel' hlo_idx, hget]
    have hcard_le : (S.filter (fun I => partIndex seps I = j)).card ≤ hi - lo :=
      (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by
        simp [slice, min_eq_left hhi_le]))
    simp only [lo, hi] at hcard_le
    split_ifs at hcard_le with hlt
    · rw [Nat.add_mul, Nat.one_mul] at hcard_le; omega
    · have hj_eq : j.1 = q - 1 := by omega
      have hmod : S.card < (q + 1) * B := by
        rw [Nat.add_mul, Nat.one_mul]
        have := Nat.div_add_mod S.card B
        have := Nat.mod_lt S.card (by omega : 0 < B)
        have : q * B = B * (S.card / B) := Nat.mul_comm _ _
        omega
      have h1 : (q - 1) * B + 2 * B = (q + 1) * B := by
        have : q - 1 + 2 = q + 1 := by omega
        rw [← Nat.add_mul, this]
      rw [hj_eq, hlen] at hcard_le
      omega
  · have hseps_nil : seps = [] := by
      rw [hseps_def]; exact buildEpochSeps_of_not_gt hbig
    rw [hseps_nil]
    refine ⟨List.Pairwise.nil, Nat.zero_le _, fun j => ?_⟩
    rw [hmaxB, hlen] at hbig
    exact (Finset.card_filter_le S _).trans (by omega)

/-- Build all fresh `CubePart`s for `seps` over `S`. -/
@[expose] noncomputable def buildAllCubePartsAux (S : Finset (Interval α))
    (seps : List (StartOrd α)) :
    List (Fin (seps.length + 1)) → List (CubePart α) × ℕ
  | [] => ([], 0)
  | j :: rest =>
    let pRes := CubePart.buildWithCost (seps[j.1]?) (S.filter (fun I => partIndex seps I = j))
    let rRes := buildAllCubePartsAux S seps rest
    (pRes.1 :: rRes.1, pRes.2 + rRes.2)

private theorem buildAllCubePartsAux_length (S : Finset (Interval α)) (seps : List (StartOrd α))
    (js : List (Fin (seps.length + 1))) :
    (buildAllCubePartsAux S seps js).1.length = js.length := by
  induction js with
  | nil => rfl
  | cons _ _ ih => simp [buildAllCubePartsAux, ih]

private theorem buildAllCubePartsAux_spec {S : Finset (Interval α)} (hd : DistinctEndpoints S)
    (seps : List (StartOrd α)) {E : ℕ} (hE : 1 ≤ E)
    (hpart_sz : ∀ j : Fin (seps.length + 1),
      (S.filter (fun I => partIndex seps I = j)).card ≤ 2 * cubeB E)
    (js : List (Fin (seps.length + 1))) :
    let res := buildAllCubePartsAux S seps js
    let L := cubeLog E
    (∀ i (hi : i < js.length),
      let j := js[i]'hi
      (res.1[i]'(by rw [buildAllCubePartsAux_length]; exact hi)).Rep
        (seps[j.1]?) (cubeR E) (cubeB E) (S.filter (fun I => partIndex seps I = j))) ∧
    (res.1.map (partPot E)).sum ≤
      3200 * L ^ 2 * (js.map (fun j => (S.filter (fun I => partIndex seps I = j)).card)).sum ∧
    res.2 ≤ 3100 * ((js.map (fun j => (S.filter (fun I => partIndex seps I = j)).card)).sum +
        js.length) * L ^ 2 + 2 * js.length := by
  induction js with
  | nil => simp [buildAllCubePartsAux]
  | cons j rest ih =>
    obtain ⟨hget, hpot_rest, hc_rest⟩ := ih
    set items := S.filter (fun I => partIndex seps I = j)
    have hsz : items.card ≤ 2 * cubeB E := hpart_sz j
    have hR1 : 1 ≤ cubeR E := by have := two_le_cubeR hE; omega
    have hB_le : cubeB E ≤ 4 * E := cubeB_le_four_mul hE
    have hp_spec := CubePart.buildWithCost_spec (seps[j.1]?) (items := items) (B := cubeB E) hR1
      (hd.subset (Finset.filter_subset _ _)) (by omega)
    rcases hp_def : CubePart.buildWithCost (seps[j.1]?) items with ⟨p, cP⟩
    dsimp only at hp_spec; rw [hp_def] at hp_spec; dsimp only at hp_spec
    obtain ⟨hp_rep, hp_buf, hp_sub, hcP⟩ := hp_spec
    rcases hr_def : buildAllCubePartsAux S seps rest with ⟨ps, cR⟩
    simp only [hr_def] at hget hpot_rest hc_rest
    have hres_eq : buildAllCubePartsAux S seps (j :: rest) = (p :: ps, cP + cR) := by
      simp only [buildAllCubePartsAux, items, hp_def, hr_def]
    simp only [hres_eq]
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · cases i with
      | zero => exact hp_rep
      | succ i => exact hget i (by simp at hi; omega)
    · have hpp : partPot E p ≤ 3200 * (cubeLog E) ^ 2 * items.card := by
        rw [partPot_eq]
        rw [hp_buf, Finset.card_empty, mul_zero, zero_add]
        have hle : p.decSet.card - (activeSet p.decSet).card ≤ items.card :=
          (Nat.sub_le _ _).trans (Finset.card_le_card hp_sub)
        exact Nat.mul_le_mul_left _ hle
      simp only [List.map_cons, List.sum_cons]
      nlinarith only [hpp, hpot_rest]
    · have hlog : Nat.log 2 (2 * items.card + 4) + 1 ≤ cubeLog E := by
        have : 2 * items.card + 4 ≤ 32 * E + 16 := by omega
        exact Nat.add_le_add_right (Nat.log_mono_right this) 1
      have hsq : (Nat.log 2 (2 * items.card + 4) + 1) ^ 2 ≤ (cubeLog E) ^ 2 :=
        Nat.pow_le_pow_left hlog 2
      have hcP' : cP ≤ 3100 * (items.card + 1) * (cubeLog E) ^ 2 + 2 :=
        hcP.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsq) 2)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith only [hcP', hc_rest]

/-- Rebuild the entire cube-root epoch for `S` with fresh `epochN := max 1 S.card`,
`opsInEpoch := 0`, and empty buffers in `O((|S| + 1) * log² |S|)` visits. -/
@[expose] noncomputable def rebuildCubeEpochWithCost (S : Finset (Interval α))
    (gt : IntervalMinTree α) : CubeRootDisState α × ℕ :=
  let E := max 1 S.card
  let seps := buildEpochSeps (cubeB E) S
  let sepRes := buildSepMapWithCost seps
  let partsRes := buildAllCubePartsAux S seps (List.finRange (seps.length + 1))
  let sortCost := S.card * (Nat.log 2 (S.card + 2) + 1)
  (⟨E, 0, gt, seps, sepRes.1, partsRes.1.toArray⟩, sortCost + sepRes.2 + partsRes.2)

/-- Potential function for `CubeRootDisState`. -/
@[expose] def cubeDisPotential (_ : Finset (Interval α)) (c : CubeRootDisState α) : ℕ :=
  500000 * cubeR c.epochN * (cubeLog c.epochN) ^ 2 * c.opsInEpoch +
    (c.parts.toList.map (partPot c.epochN)).sum

/-- Initial potential of `CubeRootDisState.empty` on `∅` is `0`. -/
theorem cubeDisPotential_empty :
    cubeDisPotential (∅ : Finset (Interval α)) CubeRootDisState.empty = 0 := by
  unfold cubeDisPotential CubeRootDisState.empty
  simp [partPot_buildWithCost_empty]

/-- Exact specification, build cost, and post-rebuild potential bound for
`rebuildCubeEpochWithCost`. -/
theorem rebuildCubeEpochWithCost_spec {S : Finset (Interval α)} (hd : DistinctEndpoints S)
    {gt : IntervalMinTree α} (hgtv : gt.Valid) (hgtset : gt.intervalSet = S) :
    let res := rebuildCubeEpochWithCost S gt
    let E' := max 1 S.card
    res.1.Rep S ∧
    res.1.epochN = E' ∧
    res.2 + cubeDisPotential S res.1 ≤ 10000 * (E' + 1) * (cubeLog E') ^ 2 := by
  set E' := max 1 S.card
  have hE1 : 1 ≤ E' := le_max_left 1 S.card
  have hS_le_E' : S.card ≤ E' := le_max_right 1 S.card
  have hR2 : 2 ≤ cubeR E' := two_le_cubeR hE1
  have hB4 : 4 ≤ cubeB E' := four_le_cubeB hE1
  have hL5 : 5 ≤ cubeLog E' := five_le_cubeLog hE1
  have hLsq : cubeLog E' ≤ (cubeLog E') ^ 2 := by nlinarith only [hL5]
  set seps := buildEpochSeps (cubeB E') S
  obtain ⟨hseps_pw, hseps_len, hpart_sz⟩ := cubeBuildEpochSeps_spec (by omega : 2 ≤ cubeB E') S
  have hseps_le_R : seps.length ≤ cubeR E' := by
    have hlt := lt_cubeR_mul_cubeB E'
    have hdiv : S.card / cubeB E' ≤ cubeR E' :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by
        have : (cubeR E').succ * cubeB E' = cubeR E' * cubeB E' + cubeB E' := by
          rw [Nat.succ_mul]
        omega))
    exact hseps_len.trans hdiv
  have hseps_le_S : seps.length ≤ S.card := hseps_len.trans (Nat.div_le_self _ _)
  have hsep_spec := buildSepMapWithCost_spec hseps_pw
  rcases hsep_def : buildSepMapWithCost seps with ⟨sepMap, cSep⟩
  rw [hsep_def] at hsep_spec; dsimp only at hsep_spec
  have hp_spec := buildAllCubePartsAux_spec hd seps hE1 hpart_sz (List.finRange (seps.length + 1))
  rcases hp_def : buildAllCubePartsAux S seps (List.finRange (seps.length + 1)) with ⟨partsList, cP⟩
  simp only [hp_def] at hp_spec
  obtain ⟨hp_get, hp_pot, hcP⟩ := hp_spec
  have hplen : partsList.length = seps.length + 1 := by
    have h1 := buildAllCubePartsAux_length S seps (List.finRange (seps.length + 1))
    rw [hp_def, List.length_finRange] at h1; exact h1
  have hsum_parts : ((List.finRange (seps.length + 1)).map
      (fun j => (S.filter (fun I => partIndex seps I = j)).card)).sum = S.card := by
    rw [← Fin.sum_univ_def, ← Finset.card_biUnion]
    · congr 1; ext I
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hI, _⟩ => hI, fun hI => ⟨partIndex seps I, hI, rfl⟩⟩
    · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro I h1 h2; rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  rw [hsum_parts] at hp_pot hcP
  rw [List.length_finRange] at hcP
  have hres_eq : rebuildCubeEpochWithCost S gt =
      (⟨E', 0, gt, seps, sepMap, partsList.toArray⟩,
        S.card * (Nat.log 2 (S.card + 2) + 1) + cSep + cP) := by
    simp only [rebuildCubeEpochWithCost, E', seps, hsep_def, hp_def]
  dsimp only; rw [hres_eq]; dsimp only
  refine ⟨?_, rfl, ?_⟩
  · unfold CubeRootDisState.Rep CubeRootDisState.CoreRep
    dsimp only
    refine ⟨one_le_cubeLim hE1, hE1, Nat.zero_le _, by omega, fun h2 => by omega, hgtv, hgtset,
      hseps_pw, hsep_spec.1, by simp [hplen], by simp [hplen]; omega, fun j hj => ?_⟩
    have hj_lt : j.1 < (List.finRange (seps.length + 1)).length := by
      rw [List.length_finRange]; exact j.2
    have h1 := hp_get j.1 hj_lt
    simp only [List.getElem_finRange] at h1
    refine ⟨(hpart_sz j).trans (Nat.le_add_right _ _), ?_⟩
    exact h1
  · unfold cubeDisPotential
    simp only [mul_zero, zero_add]
    have hlog_S : Nat.log 2 (S.card + 2) + 1 ≤ cubeLog E' :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hsort_bd : S.card * (Nat.log 2 (S.card + 2) + 1) ≤ E' * (cubeLog E') ^ 2 :=
      Nat.mul_le_mul hS_le_E' (hlog_S.trans hLsq)
    have hsep_bd : cSep ≤ 2 * E' + 1 := by
      have h1 : cSep ≤ 2 * seps.length + 1 := hsep_spec.2
      omega
    have hlen_bd : S.card + (seps.length + 1) ≤ 2 * E' + 1 := by omega
    have hcP' : cP ≤ 3100 * (2 * E' + 1) * (cubeLog E') ^ 2 + 2 * (E' + 1) := by
      have h1 := Nat.mul_le_mul_right ((cubeLog E') ^ 2) (Nat.mul_le_mul_left 3100 hlen_bd)
      omega
    have hpot' : (partsList.map (partPot E')).sum ≤ 3200 * (cubeLog E') ^ 2 * E' :=
      hp_pot.trans (Nat.mul_le_mul_left _ hS_le_E')
    nlinarith only [hsort_bd, hsep_bd, hcP', hpot', hE1, hL5, hLsq]

/-! #### Local Updates, Periodic Epoch Trigger, `cubeRootDisImpl` & `theorem_n13` -/

private theorem array_sum_set_eq {β : Type} (a : Array β) (j : ℕ) (hj : j < a.size) (x : β)
    (f : β → ℕ) :
    ((a.set j x hj).toList.map f).sum + f (a[j]'hj) =
      (a.toList.map f).sum + f x := by
  have hset : (a.set j x hj).toList = a.toList.set j x := Array.toList_set a j x hj
  rw [hset]
  have hlen : j < a.toList.length := hj
  have hget : a[j]'hj = a.toList[j]'hlen := rfl
  rw [hget]
  clear hj hset hget
  generalize a.toList = l at hlen ⊢
  induction l generalizing j with
  | nil => simp at hlen
  | cons hd tl ih =>
    cases j with
    | zero => simp; omega
    | succ j =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have h := ih j (by simp at hlen; omega)
      omega

/-- Trigger a full epoch rebuild whenever `c.opsInEpoch ≥ cubeLim c.epochN`. -/
@[expose] noncomputable def maybeRebuildCubeEpochWithCost (S' : Finset (Interval α))
    (c : CubeRootDisState α) : CubeRootDisState α × ℕ :=
  if cubeLim c.epochN ≤ c.opsInEpoch then
    rebuildCubeEpochWithCost S' c.globalTree
  else
    (c, 0)

/-- Amortized potential-drop specification for `maybeRebuildCubeEpochWithCost`. -/
theorem maybeRebuildCubeEpochWithCost_spec {S' : Finset (Interval α)} (hd' : DistinctEndpoints S')
    {c : CubeRootDisState α} (hcore : c.CoreRep S') :
    let res := maybeRebuildCubeEpochWithCost S' c
    res.1.Rep S' ∧
    res.2 + cubeDisPotential S' res.1 ≤ cubeDisPotential S' c := by
  unfold maybeRebuildCubeEpochWithCost
  by_cases htrig : cubeLim c.epochN ≤ c.opsInEpoch
  · simp only [htrig, ↓reduceIte]
    have hreb := rebuildCubeEpochWithCost_spec hd' hcore.2.2.2.2.1 hcore.2.2.2.2.2.1
    rcases hreb_def : rebuildCubeEpochWithCost S' c.globalTree with ⟨c', cReb⟩
    dsimp only at hreb; rw [hreb_def] at hreb; dsimp only at hreb
    obtain ⟨hrep', _, hbound⟩ := hreb
    refine ⟨hrep', ?_⟩
    set E := c.epochN
    set E' := max 1 S'.card
    have hE1 : 1 ≤ E := hcore.1
    have hS'_le : S'.card ≤ 2 * E := by
      have h1 : c.opsInEpoch ≤ cubeLim E := hcore.2.1
      have h2 : S'.card ≤ E + c.opsInEpoch := hcore.2.2.1
      have h3 : cubeLim E ≤ max 1 (E / 2) := Nat.min_le_right _ _
      omega
    have hE'_le : E' ≤ 3 * E := by omega
    have hE'1_le : E' + 1 ≤ 3 * E := by omega
    have hlog_le : cubeLog E' ≤ 2 * cubeLog E := cubeLog_next_le_two_mul hE1 hE'_le
    have hsq_le : (cubeLog E') ^ 2 ≤ 4 * (cubeLog E) ^ 2 := by
      have h1 := Nat.pow_le_pow_left hlog_le 2
      have h2 : (2 * cubeLog E) ^ 2 = 4 * (cubeLog E) ^ 2 := by ring
      omega
    have hspend : cReb + cubeDisPotential S' c' ≤ 120000 * E * (cubeLog E) ^ 2 := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 10000 hE'1_le) hsq_le
      calc cReb + cubeDisPotential S' c'
          ≤ 10000 * (E' + 1) * (cubeLog E') ^ 2 := hbound
        _ ≤ 10000 * (3 * E) * (4 * (cubeLog E) ^ 2) := h1
        _ = 120000 * E * (cubeLog E) ^ 2 := by ring
    have hE_le_RL := le_three_mul_cubeR_mul_cubeLim hE1
    have hbudget : 120000 * E * (cubeLog E) ^ 2 ≤
        500000 * cubeR E * (cubeLog E) ^ 2 * c.opsInEpoch := by
      have h1 : 120000 * E ≤ 360000 * cubeR E * cubeLim E := by
        have := Nat.mul_le_mul_left 120000 hE_le_RL; linarith only [this]
      have h2 : 360000 * cubeR E * cubeLim E ≤ 500000 * cubeR E * c.opsInEpoch := by
        have h3 := Nat.mul_le_mul_left (cubeR E) htrig
        nlinarith only [h3]
      have h4 := Nat.mul_le_mul_right ((cubeLog E) ^ 2) (h1.trans h2)
      calc 120000 * E * (cubeLog E) ^ 2
          ≤ (500000 * cubeR E * c.opsInEpoch) * (cubeLog E) ^ 2 := h4
        _ = 500000 * cubeR E * (cubeLog E) ^ 2 * c.opsInEpoch := by ring
    have hpot_ge : 500000 * cubeR E * (cubeLog E) ^ 2 * c.opsInEpoch ≤ cubeDisPotential S' c :=
      Nat.le_add_right _ _
    dsimp only; omega
  · simp only [htrig, ↓reduceIte, zero_add]
    exact ⟨⟨lt_of_not_ge htrig, hcore⟩, le_rfl⟩

/-- Local insert step (before optional epoch rebuild). -/
@[expose] noncomputable def cubeRootDisInsertLocalWithCost (c : CubeRootDisState α)
    (I : Interval α) : CubeRootDisState α × ℕ :=
  let gt' := c.globalTree.insert I
  let cGt := c.globalTree.cachedHeight + 2
  let rk := StaticMap.rankWithCost ⟨I⟩ c.sepMap
  let j := rk.1
  if hj : j < c.parts.size then
    let pRes := (c.parts[j]'hj).insertWithCost (c.seps[j]?) (cubeR c.epochN) I
    (⟨c.epochN, c.opsInEpoch + 1, gt', c.seps, c.sepMap, c.parts.set j pRes.1 hj⟩,
      cGt + rk.2 + pRes.2)
  else
    (⟨c.epochN, c.opsInEpoch + 1, gt', c.seps, c.sepMap, c.parts⟩, cGt + rk.2)

/-- Local delete step (before optional epoch rebuild). -/
@[expose] def cubeRootDisDeleteLocalWithCost (c : CubeRootDisState α) (I : Interval α) :
    CubeRootDisState α × ℕ :=
  let gt' := c.globalTree.erase I
  let cGt := c.globalTree.cachedHeight + 2
  let rk := StaticMap.rankWithCost ⟨I⟩ c.sepMap
  let j := rk.1
  if hj : j < c.parts.size then
    let pRes := (c.parts[j]'hj).deleteWithCost I
    (⟨c.epochN, c.opsInEpoch + 1, gt', c.seps, c.sepMap, c.parts.set j pRes.1 hj⟩,
      cGt + rk.2 + pRes.2)
  else
    (⟨c.epochN, c.opsInEpoch + 1, gt', c.seps, c.sepMap, c.parts⟩, cGt + rk.2)

/-- Exact specification & amortized bound for `cubeRootDisInsertLocalWithCost`. -/
theorem cubeRootDisInsertLocalWithCost_spec {S : Finset (Interval α)} {c : CubeRootDisState α}
    (hr : c.Rep S) (I : Interval α) (hd' : DistinctEndpoints (insert I S)) :
    let res := cubeRootDisInsertLocalWithCost c I
    res.1.CoreRep (insert I S) ∧
    res.2 + cubeDisPotential (insert I S) res.1 ≤
      550000 * cubeR c.epochN * (cubeLog c.epochN) ^ 3 + cubeDisPotential S c := by
  obtain ⟨hops_lt, hE1, hops_le, hS_hi, hS_lo, hgtv, hgtset, hsort, hsepm, hsz, hpsz, hparts⟩ := hr
  set E := c.epochN
  set L := cubeLog E
  have hR2 : 2 ≤ cubeR E := two_le_cubeR hE1
  have hL5 : 5 ≤ L := five_le_cubeLog hE1
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL5]
  have hLcu : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL5, hLsq]
  have hRL : cubeR E ≤ 4 * E := (cubeR_le_cubeB hE1).trans (cubeB_le_four_mul hE1)
  have hS_le_2E : S.card ≤ 2 * E := by
    have : cubeLim E ≤ max 1 (E / 2) := Nat.min_le_right _ _
    omega
  obtain ⟨hrk_eq, hrk_c⟩ := sepMap_rankWithCost_spec hsort hsepm ⟨I⟩
  set jIdx := (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1 with hjIdx_def
  let jFin : Fin (c.seps.length + 1) := partIndex c.seps I
  have hj_eq : jIdx = jFin.1 := hrk_eq
  have hj_lt : jIdx < c.parts.size := by rw [hj_eq, hsz]; exact jFin.2
  have hfilter_eq : (insert I S).filter (fun K => partIndex c.seps K = jFin) =
      insert I (S.filter (fun K => partIndex c.seps K = jFin)) := by
    simp [Finset.filter_insert, jFin]
  have hfilter_ne : ∀ k : Fin (c.seps.length + 1), k ≠ jFin →
      (insert I S).filter (fun K => partIndex c.seps K = k) =
        S.filter (fun K => partIndex c.seps K = k) := by
    intro k hne; simp [Finset.filter_insert, show partIndex c.seps I ≠ k from fun h => hne h.symm]
  have hpj_raw := hparts jFin (by rw [← hj_eq]; exact hj_lt)
  have hpj_rep : (c.parts[jIdx]'hj_lt).Rep (c.seps[jIdx]?) (cubeR E) (cubeB E)
      (S.filter (fun K => partIndex c.seps K = jFin)) := by
    have h1 := hpj_raw.2; simp only [← hj_eq] at h1; exact h1
  have hsz_j' : (insert I (S.filter (fun K => partIndex c.seps K = jFin))).card ≤ 3 * cubeB E := by
    have h1 : (insert I (S.filter (fun K => partIndex c.seps K = jFin))).card ≤
        (S.filter (fun K => partIndex c.seps K = jFin)).card + 1 := Finset.card_insert_le _ _
    have h2 : cubeLim E ≤ cubeB E := Nat.min_le_left _ _
    omega
  have hd_j' : DistinctEndpoints (insert I (S.filter (fun K => partIndex c.seps K = jFin))) :=
    hd'.subset (by rw [← hfilter_eq]; exact Finset.filter_subset _ _)
  have hp_spec :=
    (c.parts[jIdx]'hj_lt).insertWithCost_spec (c.seps[jIdx]?) hE1 hpj_rep I hd_j' hsz_j'
  rcases hp_def : (c.parts[jIdx]'hj_lt).insertWithCost (c.seps[jIdx]?) (cubeR E) I with ⟨p', cP⟩
  dsimp only at hp_spec; rw [hp_def] at hp_spec; dsimp only at hp_spec
  obtain ⟨hp'_rep, hpot_p⟩ := hp_spec
  have hres_eq : cubeRootDisInsertLocalWithCost c I =
      (⟨E, c.opsInEpoch + 1, c.globalTree.insert I, c.seps, c.sepMap, c.parts.set jIdx p' hj_lt⟩,
        (c.globalTree.cachedHeight + 2) + (StaticMap.rankWithCost ⟨I⟩ c.sepMap).2 + cP) := by
    unfold cubeRootDisInsertLocalWithCost
    dsimp only
    rw [← hjIdx_def]
    simp only [hj_lt, ↓reduceDIte, E, hp_def]
  dsimp only; rw [hres_eq]; dsimp only
  refine ⟨?_, ?_⟩
  · unfold CubeRootDisState.CoreRep
    dsimp only
    refine ⟨hE1, by omega, (Finset.card_insert_le I S).trans (by omega), fun h2 => by
        have := hS_lo h2
        have hcard : S.card ≤ (insert I S).card := Finset.card_le_card (Finset.subset_insert I S)
        omega,
      IntervalMinTree.valid_insert hgtv I, by rw [IntervalMinTree.intervalSet_insert, hgtset],
      hsort, hsepm, by simp [hsz], by simp [hpsz], fun k hk => ?_⟩
    by_cases hkj : k = jFin
    · subst hkj
      have hcard_k : ((insert I S).filter (fun K => partIndex c.seps K = jFin)).card ≤
          2 * cubeB E + (c.opsInEpoch + 1) := by
        rw [hfilter_eq]
        have := Finset.card_insert_le I (S.filter (fun K => partIndex c.seps K = jFin))
        have h2 := hpj_raw.1
        omega
      refine ⟨hcard_k, ?_⟩
      rw [hfilter_eq, Array.getElem_set]
      simp only [hj_eq, ↓reduceIte]
      simpa only [hj_eq] using hp'_rep
    · have hk_ne : jIdx ≠ k.1 := by rw [hj_eq]; exact fun h => hkj (Fin.ext h.symm)
      have hk_orig : k.1 < c.parts.size := by simpa using hk
      have hpk := hparts k hk_orig
      refine ⟨by rw [hfilter_ne k hkj]; exact hpk.1.trans (by omega), ?_⟩
      rw [hfilter_ne k hkj, Array.getElem_set]
      simp only [hk_ne, ↓reduceIte]
      exact hpk.2
  · have hsum_eq := array_sum_set_eq c.parts jIdx hj_lt p' (partPot E)
    have hgt_h : c.globalTree.cachedHeight + 2 ≤ 2 * L + 2 := by
      have h1 := hgtv.cachedHeight_le_two_mul_log
      rw [IntervalMinTree.card_elements_eq, hgtset] at h1
      have h2 : Nat.log 2 (S.card + 1) + 1 ≤ L :=
        Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      omega
    have hrk_le : (StaticMap.rankWithCost ⟨I⟩ c.sepMap).2 ≤ L + 2 := by
      have h1 : Nat.log 2 c.seps.length + 1 ≤ L :=
        Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      omega
    have hep_step : 500000 * cubeR E * L ^ 2 * (c.opsInEpoch + 1) =
        500000 * cubeR E * L ^ 2 * c.opsInEpoch + 500000 * cubeR E * L ^ 2 := by ring
    have h500 : 500000 * cubeR E * L ^ 2 ≤ 500000 * cubeR E * L ^ 3 :=
      Nat.mul_le_mul_left (500000 * cubeR E) hLcu
    unfold cubeDisPotential
    dsimp only [E, L] at hsum_eq hgt_h hrk_le hpot_p hep_step h500 ⊢
    nlinarith only [hsum_eq, hgt_h, hrk_le, hpot_p, hep_step, h500, hR2, hL5, hLsq, hLcu]

/-- Exact specification & amortized bound for `cubeRootDisDeleteLocalWithCost`. -/
theorem cubeRootDisDeleteLocalWithCost_spec {S : Finset (Interval α)} (hd : DistinctEndpoints S)
    {c : CubeRootDisState α} (hr : c.Rep S) (I : Interval α) :
    let res := cubeRootDisDeleteLocalWithCost c I
    res.1.CoreRep (S.erase I) ∧
    res.2 + cubeDisPotential (S.erase I) res.1 ≤
      520000 * cubeR c.epochN * (cubeLog c.epochN) ^ 3 + cubeDisPotential S c := by
  obtain ⟨hops_lt, hE1, hops_le, hS_hi, hS_lo, hgtv, hgtset, hsort, hsepm, hsz, hpsz, hparts⟩ := hr
  set E := c.epochN
  set L := cubeLog E
  have hR2 : 2 ≤ cubeR E := two_le_cubeR hE1
  have hL5 : 5 ≤ L := five_le_cubeLog hE1
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL5]
  have hLcu : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL5, hLsq]
  have hRL : cubeR E ≤ 4 * E := (cubeR_le_cubeB hE1).trans (cubeB_le_four_mul hE1)
  have hS_le_2E : S.card ≤ 2 * E := by
    have : cubeLim E ≤ max 1 (E / 2) := Nat.min_le_right _ _
    omega
  obtain ⟨hrk_eq, hrk_c⟩ := sepMap_rankWithCost_spec hsort hsepm ⟨I⟩
  set jIdx := (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1 with hjIdx_def
  let jFin : Fin (c.seps.length + 1) := partIndex c.seps I
  have hj_eq : jIdx = jFin.1 := hrk_eq
  have hj_lt : jIdx < c.parts.size := by rw [hj_eq, hsz]; exact jFin.2
  have hfilter_eq : (S.erase I).filter (fun K => partIndex c.seps K = jFin) =
      (S.filter (fun K => partIndex c.seps K = jFin)).erase I := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have hfilter_ne : ∀ k : Fin (c.seps.length + 1), k ≠ jFin →
      (S.erase I).filter (fun K => partIndex c.seps K = k) =
        S.filter (fun K => partIndex c.seps K = k) := by
    intro k hne; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hx⟩, hk⟩ => ⟨hx, hk⟩,
      fun ⟨hx, hk⟩ => ⟨⟨fun heq => hne (by rw [← hk, heq]), hx⟩, hk⟩⟩
  have hpj_raw := hparts jFin (by rw [← hj_eq]; exact hj_lt)
  have hpj_rep : (c.parts[jIdx]'hj_lt).Rep (c.seps[jIdx]?) (cubeR E) (cubeB E)
      (S.filter (fun K => partIndex c.seps K = jFin)) := by
    have h1 := hpj_raw.2; simp only [← hj_eq] at h1; exact h1
  have hd_j : DistinctEndpoints (S.filter (fun K => partIndex c.seps K = jFin)) :=
    hd.subset (Finset.filter_subset _ _)
  have hp_spec := (c.parts[jIdx]'hj_lt).deleteWithCost_spec (c.seps[jIdx]?) hE1 hd_j hpj_rep I
  rcases hp_def : (c.parts[jIdx]'hj_lt).deleteWithCost I with ⟨p', cP⟩
  dsimp only at hp_spec; rw [hp_def] at hp_spec; dsimp only at hp_spec
  obtain ⟨hp'_rep, hpot_p⟩ := hp_spec
  have hres_eq : cubeRootDisDeleteLocalWithCost c I =
      (⟨E, c.opsInEpoch + 1, c.globalTree.erase I, c.seps, c.sepMap, c.parts.set jIdx p' hj_lt⟩,
        (c.globalTree.cachedHeight + 2) + (StaticMap.rankWithCost ⟨I⟩ c.sepMap).2 + cP) := by
    unfold cubeRootDisDeleteLocalWithCost
    dsimp only
    rw [← hjIdx_def]
    simp only [hj_lt, ↓reduceDIte, E, hp_def]
  dsimp only; rw [hres_eq]; dsimp only
  refine ⟨?_, ?_⟩
  · unfold CubeRootDisState.CoreRep
    dsimp only
    refine ⟨hE1, by omega, Finset.card_erase_le.trans (by omega), fun h2 => by
        have := hS_lo h2
        have hcard : S.card ≤ (S.erase I).card + 1 := by
          by_cases hI : I ∈ S
          · rw [Finset.card_erase_add_one hI]
          · rw [Finset.erase_eq_of_notMem hI]; omega
        omega,
      IntervalMinTree.valid_erase hgtv I, by rw [IntervalMinTree.intervalSet_erase hgtv, hgtset],
      hsort, hsepm, by simp [hsz], by simp [hpsz], fun k hk => ?_⟩
    by_cases hkj : k = jFin
    · subst hkj
      refine ⟨by
        rw [hfilter_eq]; exact Finset.card_erase_le.trans (by have := hpj_raw.1; omega), ?_⟩
      rw [hfilter_eq, Array.getElem_set]
      simp only [hj_eq, ↓reduceIte]
      simpa only [hj_eq] using hp'_rep
    · have hk_ne : jIdx ≠ k.1 := by rw [hj_eq]; exact fun h => hkj (Fin.ext h.symm)
      have hk_orig : k.1 < c.parts.size := by simpa using hk
      have hpk := hparts k hk_orig
      refine ⟨by rw [hfilter_ne k hkj]; exact hpk.1.trans (by omega), ?_⟩
      rw [hfilter_ne k hkj, Array.getElem_set]
      simp only [hk_ne, ↓reduceIte]
      exact hpk.2
  · have hsum_eq := array_sum_set_eq c.parts jIdx hj_lt p' (partPot E)
    have hgt_h : c.globalTree.cachedHeight + 2 ≤ 2 * L + 2 := by
      have h1 := hgtv.cachedHeight_le_two_mul_log
      rw [IntervalMinTree.card_elements_eq, hgtset] at h1
      have h2 : Nat.log 2 (S.card + 1) + 1 ≤ L :=
        Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      omega
    have hrk_le : (StaticMap.rankWithCost ⟨I⟩ c.sepMap).2 ≤ L + 2 := by
      have h1 : Nat.log 2 c.seps.length + 1 ≤ L :=
        Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      omega
    have hep_step : 500000 * cubeR E * L ^ 2 * (c.opsInEpoch + 1) =
        500000 * cubeR E * L ^ 2 * c.opsInEpoch + 500000 * cubeR E * L ^ 2 := by ring
    have h500 : 500000 * cubeR E * L ^ 2 ≤ 500000 * cubeR E * L ^ 3 :=
      Nat.mul_le_mul_left (500000 * cubeR E) hLcu
    unfold cubeDisPotential
    dsimp only [E, L] at hsum_eq hgt_h hrk_le hpot_p hep_step h500 ⊢
    nlinarith only [hsum_eq, hgt_h, hrk_le, hpot_p, hep_step, h500, hR2, hL5, hLsq, hLcu]

/-- Full executable step function for the `O(n^{1/3} log³ n)` 1-machine DIS structure. -/
@[expose] noncomputable def cubeRootDisStep (c : CubeRootDisState α) :
    (o : DisOp α) → StepResult (CubeRootDisState α) ℕ o.Result
  | .insert I =>
    let loc := cubeRootDisInsertLocalWithCost c I
    let reb := maybeRebuildCubeEpochWithCost loc.1.globalTree.intervalSet loc.1
    ⟨reb.1, (), loc.2 + reb.2⟩
  | .delete I =>
    let loc := cubeRootDisDeleteLocalWithCost c I
    let reb := maybeRebuildCubeEpochWithCost loc.1.globalTree.intervalSet loc.1
    ⟨reb.1, (), loc.2 + reb.2⟩
  | .query =>
    let q := cubeRootDisQueryWithCost c
    ⟨c, q.1, q.2⟩

/-- Amortized per-operation charge: `O((n^{1/3} + 1) * (log₂(n + 2) + 1)³)`. -/
@[expose] def cubeDisCharge (S : Finset (Interval α)) (_ : DisOp α) : ℕ :=
  600000000 * (natCubeRoot S.card + 1) * (Nat.log 2 (S.card + 2) + 1) ^ 3

/-- Closed-form formula for `cubeDisCharge`. -/
theorem cubeDisCharge_eq (S : Finset (Interval α)) (o : DisOp α) :
    cubeDisCharge S o =
      600000000 * (natCubeRoot S.card + 1) * (Nat.log 2 (S.card + 2) + 1) ^ 3 := rfl

private theorem epoch_charge_le_cubeDisCharge {S : Finset (Interval α)} {c : CubeRootDisState α}
    (hr : c.Rep S) (o : DisOp α) :
    550000 * cubeR c.epochN * (cubeLog c.epochN) ^ 3 ≤ cubeDisCharge S o := by
  have hE := hr.epochN_le
  have hR := cubeR_le_three_mul hE
  have hL := cubeLog_le_seven_mul hE
  have hLcu : (cubeLog c.epochN) ^ 3 ≤ 343 * (Nat.log 2 (S.card + 2) + 1) ^ 3 := by
    have h1 := Nat.pow_le_pow_left hL 3
    have h2 : (7 * (Nat.log 2 (S.card + 2) + 1)) ^ 3 =
        343 * (Nat.log 2 (S.card + 2) + 1) ^ 3 := by ring
    omega
  have hm := Nat.mul_le_mul hR hLcu
  unfold cubeDisCharge
  calc 550000 * cubeR c.epochN * (cubeLog c.epochN) ^ 3
      = 550000 * (cubeR c.epochN * (cubeLog c.epochN) ^ 3) := by ring
    _ ≤ 550000 * (3 * (natCubeRoot S.card + 1) * (343 * (Nat.log 2 (S.card + 2) + 1) ^ 3)) :=
        Nat.mul_le_mul_left 550000 hm
    _ = 565950000 * (natCubeRoot S.card + 1) * (Nat.log 2 (S.card + 2) + 1) ^ 3 := by ring
    _ ≤ 600000000 * (natCubeRoot S.card + 1) * (Nat.log 2 (S.card + 2) + 1) ^ 3 := by
        have hpos : 0 ≤ (natCubeRoot S.card + 1) * (Nat.log 2 (S.card + 2) + 1) ^ 3 :=
          Nat.zero_le _
        nlinarith only [hpos]

/-- Executable `Cslib.DataStructure.StateTransitionImpl` of `disSpec α 1` for §2.3–2.4. -/
@[expose] noncomputable def cubeRootDisImpl :
    StateTransitionImpl (disSpec α 1) (Execution.ofStep (cubeRootDisStep (α := α))) :=
  StateTransitionImpl.ofStep (D := disSpec α 1) CubeRootDisState.Rep cubeRootDisStep
    fun {S c} o hr hv => by
      cases o with
      | insert I =>
        have hd' : DistinctEndpoints (insert I S) := hv
        have hloc := (cubeRootDisInsertLocalWithCost_spec hr I hd').1
        have hgt_eq : (cubeRootDisInsertLocalWithCost c I).1.globalTree.intervalSet = insert I S :=
          hloc.2.2.2.2.2.1
        have hreb := (maybeRebuildCubeEpochWithCost_spec hd' hloc).1
        refine ⟨rfl, ?_⟩
        change CubeRootDisState.Rep (insert I S)
          (maybeRebuildCubeEpochWithCost
            (cubeRootDisInsertLocalWithCost c I).1.globalTree.intervalSet
            (cubeRootDisInsertLocalWithCost c I).1).1
        rw [hgt_eq]
        exact hreb
      | delete I =>
        have hd : DistinctEndpoints S := hv
        have hloc := (cubeRootDisDeleteLocalWithCost_spec hd hr I).1
        have hgt_eq : (cubeRootDisDeleteLocalWithCost c I).1.globalTree.intervalSet = S.erase I :=
          hloc.2.2.2.2.2.1
        have hreb :=
          (maybeRebuildCubeEpochWithCost_spec (hd.subset (Finset.erase_subset _ _)) hloc).1
        refine ⟨rfl, ?_⟩
        change CubeRootDisState.Rep (S.erase I)
          (maybeRebuildCubeEpochWithCost
            (cubeRootDisDeleteLocalWithCost c I).1.globalTree.intervalSet
            (cubeRootDisDeleteLocalWithCost c I).1).1
        rw [hgt_eq]
        exact hreb
      | query =>
        obtain ⟨hq, _⟩ := cubeRootDisQueryWithCost_spec hr
        exact ⟨by simpa [cubeRootDisStep, disSpec_stepFn_query, optISPlus_one_eq_optIS] using hq,
          hr⟩

/-- **Theorem 2 (`theorem:n13`, `main.tex:223-225, 623-750`)**: The concrete structure
`cubeRootDisImpl` implements 1-machine Dynamic Interval Scheduling (`disSpec α 1`) with an
`Amortized` certificate whose per-operation charge is
`O((⌊|S|^{1/3}⌋ + 1) * (log₂(|S| + 2) + 1)³)` (covering `insert`, `delete`, and `query`). -/
theorem theorem_n13 :
    Amortized (cubeRootDisImpl (α := α)) id cubeDisPotential cubeDisCharge := by
  refine Amortized.ofFn fun {S c o a c' trace} hr hv he => ?_
  have hr' : CubeRootDisState.Rep S c := hr
  have he' : cubeRootDisStep c o = ⟨c', a, trace⟩ := he
  cases o with
  | insert I =>
    have hd' : DistinctEndpoints (insert I S) := hv
    obtain ⟨hloc, hloc_cost⟩ := cubeRootDisInsertLocalWithCost_spec hr' I hd'
    have hgt_eq : (cubeRootDisInsertLocalWithCost c I).1.globalTree.intervalSet = insert I S :=
      hloc.2.2.2.2.2.1
    have hreb := (maybeRebuildCubeEpochWithCost_spec hd' hloc).2
    simp only [cubeRootDisStep, hgt_eq, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((disSpec α 1).stepFn S (.insert I)).1 = insert I S := rfl
    rw [hstep]
    have hch := epoch_charge_le_cubeDisCharge hr' (.insert I)
    dsimp only [id]
    omega
  | delete I =>
    have hd : DistinctEndpoints S := hv
    obtain ⟨hloc, hloc_cost⟩ := cubeRootDisDeleteLocalWithCost_spec hd hr' I
    have hgt_eq : (cubeRootDisDeleteLocalWithCost c I).1.globalTree.intervalSet = S.erase I :=
      hloc.2.2.2.2.2.1
    have hreb := (maybeRebuildCubeEpochWithCost_spec (hd.subset (Finset.erase_subset _ _)) hloc).2
    simp only [cubeRootDisStep, hgt_eq, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((disSpec α 1).stepFn S (.delete I)).1 = S.erase I := rfl
    rw [hstep]
    have hch := epoch_charge_le_cubeDisCharge hr' (.delete I)
    have h520 : 520000 * cubeR c.epochN * (cubeLog c.epochN) ^ 3 ≤
        550000 * cubeR c.epochN * (cubeLog c.epochN) ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    dsimp only [id]
    omega
  | query =>
    obtain ⟨_, hq_cost⟩ := cubeRootDisQueryWithCost_spec hr'
    simp only [cubeRootDisStep, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((disSpec α 1).stepFn S .query).1 = S := rfl
    rw [hstep]
    have hch := epoch_charge_le_cubeDisCharge hr' .query
    have h500 : 500 * cubeR c.epochN * (cubeLog c.epochN) ^ 3 ≤
        550000 * cubeR c.epochN * (cubeLog c.epochN) ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    dsimp only [id]
    omega

/-- Adaptive-client corollary of `theorem_n13`: starting from `∅`, any valid adaptive client `p`
executes with exact answers and zero initial potential (`cubeDisPotential ∅ empty = 0`), so total
cost is bounded directly by `totalCost cubeDisCharge ∅ (clientHistory ∅ p)`. -/
theorem theorem_n13_client {β : Type} (p : (disSpec α 1).Client β)
    (hv : (disSpec α 1).ValidHistory ∅ ((disSpec α 1).clientHistory ∅ p)) :
    ∃ c' traces,
      Executes (Execution.ofStep (cubeRootDisStep (α := α))) p CubeRootDisState.empty
        ((disSpec α 1).clientResult ∅ p) c' traces ∧
      CubeRootDisState.Rep ((disSpec α 1).clientState ∅ p) c' ∧
      total id traces ≤
        (disSpec α 1).totalCost cubeDisCharge ∅ ((disSpec α 1).clientHistory ∅ p) := by
  obtain ⟨c', traces, hexec, hrep, hbound⟩ :=
    (theorem_n13 (α := α)).exists_executes p CubeRootDisState.rep_empty hv
  have hpot0 : cubeDisPotential (∅ : Finset (Interval α)) CubeRootDisState.empty = 0 := by
    unfold cubeDisPotential CubeRootDisState.empty
    simp [partPot_buildWithCost_empty]
  rw [hpot0, Nat.add_zero] at hbound
  exact ⟨c', traces, hexec, hrep, le_trans (Nat.le_add_right _ _) hbound⟩

end CubeRootDisSection

end Papers.arxiv_2203_14310
