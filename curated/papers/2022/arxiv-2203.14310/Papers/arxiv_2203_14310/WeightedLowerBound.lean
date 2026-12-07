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

public import CslibFrontier.DataStructure.StateTransition.Amortized
public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import Papers.arxiv_2203_14310.WeightedLowerBoundIntervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Lower Bound for Dynamic Weighted Interval Scheduling (Appendix B, Theorem 16)

This module builds on `WeightedLowerBoundIntervals` and `WeightedLowerBoundClique` to formalize
the explicit `dwisSpec.Client` reduction `layeredCycleDwisClient` / `cliqueToDwisClient`, the
unconditional amortized fine-grained reduction `dwis_sublinear_gives_subcubic_clique`, the
conditional lower bound `theorem_dwis_lower_bound` (`main.tex:1375-1437`), and the concrete
non-vacuity witness `linearQueryDwisImpl_satisfies_bound`.

## Main definitions

- `dwisInsertList`, `dwisDeleteList`, `layeredCycleLoop`, `layeredCycleDwisClient`.
- `dwisClientOverhead`, `cliqueToDwisClient`, `SatisfiesMinWeightCliqueBound`.
- `linearQueryDwisStep`, `linearQueryDwisImpl`.

## Main results

- `layeredCycleDwisClient_correct`, `layeredCycleDwisClient_cost_le`, `cliqueToDwisClient_correct`.
- `dwis_sublinear_gives_subcubic_clique`, `theorem_dwis_lower_bound`.
- `linearQueryDwisImpl_satisfies_bound`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section DwisReductionClient

/-- Insert a list of `(interval, weight)` pairs sequentially into `dwisSpec`. -/
@[expose] def dwisInsertList : List (Interval ℕ × ℕ) → dwisSpec.Client Unit
  | [] => PFunctor.FreeM.pure ()
  | (I, w) :: rest =>
    PFunctor.FreeM.liftBind (DwisOp.insert I w) (fun _ => dwisInsertList rest)

/-- Delete a list of intervals sequentially from `dwisSpec`. -/
@[expose] def dwisDeleteList : List (Interval ℕ) → dwisSpec.Client Unit
  | [] => PFunctor.FreeM.pure ()
  | I :: rest =>
    PFunctor.FreeM.liftBind (DwisOp.delete I) (fun _ => dwisDeleteList rest)

/-- Loop over a list of candidate start vertices `ss : List (Fin n₀)` in layer `0`, querying
`optWIS` for each `s` and returning the maximum `optWIS` value observed. -/
@[expose] def layeredCycleLoop {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) : List (Fin n₀) → ℕ → dwisSpec.Client ℕ
  | [], acc => PFunctor.FreeM.pure acc
  | s :: rest, acc =>
    let closePs := closeIntervalPairs hk H W s
    PFunctor.FreeM.liftBind (DwisOp.insert (anchorInterval s) (anchorWeight k W s)) fun _ =>
      dwisInsertList closePs >>= fun _ =>
        PFunctor.FreeM.liftBind DwisOp.query fun ans =>
          PFunctor.FreeM.liftBind (DwisOp.delete (anchorInterval s)) fun _ =>
            dwisDeleteList (closePs.map Prod.fst) >>= fun _ =>
              layeredCycleLoop hk H W rest (max acc ans)

/-- Explicit `dwisSpec.Client (Option ℕ)` solving Minimum Weight `k`-Cycle on a `k`-circle layered
graph `H` (`main.tex:1387-1437`). -/
@[expose] def layeredCycleDwisClient {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) : dwisSpec.Client (Option ℕ) :=
  dwisInsertList (baseIntervalPairs H W) >>= fun _ =>
    layeredCycleLoop hk H W (List.finRange n₀) 0 >>= fun best =>
      if cycleThreshold k n₀ W ≤ best then
        PFunctor.FreeM.pure (some (cycleThreshold k n₀ W + k * W - best))
      else
        PFunctor.FreeM.pure none

/-- Helper: `dwisSpec.runClient` on `dwisInsertList`. -/
private theorem dwisInsertList_spec (ps : List (Interval ℕ × ℕ)) (st : DwisState) :
    let st' := dwisSpec.clientState st (dwisInsertList ps)
    let hist := dwisSpec.clientHistory st (dwisInsertList ps)
    st'.intervals = st.intervals ∪ (ps.map Prod.fst).toFinset ∧
    (∀ I, I ∉ ps.map Prod.fst → st'.weight I = st.weight I) ∧
    ((ps.map Prod.fst).Nodup → ∀ p ∈ ps, st'.weight p.1 = p.2) ∧
    hist.length = ps.length ∧
    (∀ f : ℕ → ℕ, Monotone f →
      dwisSpec.totalCost (fun s _ => f s.intervals.card) st hist ≤
        ps.length * f (st.intervals.card + ps.length)) := by
  induction ps generalizing st with
  | nil =>
    simp [dwisInsertList, StateTransitionSpec.clientState, StateTransitionSpec.clientHistory]
  | cons p rest ih =>
    rcases p with ⟨I, w⟩
    have hstep : dwisSpec.stepFn st (DwisOp.insert I w) =
        (⟨insert I st.intervals, Function.update st.weight I w⟩, ()) := rfl
    set st1 : DwisState := ⟨insert I st.intervals, Function.update st.weight I w⟩
    have hst_eq : dwisSpec.clientState st (dwisInsertList ((I, w) :: rest)) =
        dwisSpec.clientState st1 (dwisInsertList rest) := by
      simp [dwisInsertList, StateTransitionSpec.clientState, hstep, st1]
    have hhist_eq : dwisSpec.clientHistory st (dwisInsertList ((I, w) :: rest)) =
        DwisOp.insert I w :: dwisSpec.clientHistory st1 (dwisInsertList rest) := by
      simp [dwisInsertList, StateTransitionSpec.clientHistory, hstep, st1]
    obtain ⟨hinv, hkeep, hset, hlen, hcost⟩ := ih st1
    rw [hst_eq, hhist_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hinv]; ext J
      simp only [st1, Finset.mem_union, Finset.mem_insert, List.map_cons, List.toFinset_cons]
      tauto
    · intro J hJ
      simp only [List.map_cons, List.mem_cons, not_or] at hJ
      rw [hkeep J hJ.2]
      simp [st1, Function.update_of_ne hJ.1]
    · intro hnd q hq
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hq with rfl | hqr
      · rw [hkeep I hnd.1]; simp [st1]
      · exact hset hnd.2 q hqr
    · simp [hlen]
    · intro f hf
      simp only [StateTransitionSpec.totalCost, List.length_cons, hstep]
      have hcard1 : st1.intervals.card ≤ st.intervals.card + 1 := Finset.card_insert_le _ _
      have hf0 : f st.intervals.card ≤ f (st.intervals.card + (rest.length + 1)) :=
        hf (by omega)
      have hf1 : f (st1.intervals.card + rest.length) ≤
          f (st.intervals.card + (rest.length + 1)) := hf (by omega)
      have hrest := le_trans (hcost f hf) (Nat.mul_le_mul_left rest.length hf1)
      change f st.intervals.card +
          dwisSpec.totalCost (fun s _ => f s.intervals.card) st1
            (dwisSpec.clientHistory st1 (dwisInsertList rest)) ≤ _
      have hmul : (rest.length + 1) * f (st.intervals.card + (rest.length + 1)) =
          f (st.intervals.card + (rest.length + 1)) +
          rest.length * f (st.intervals.card + (rest.length + 1)) := by ring
      omega

/-- Helper: `dwisSpec.runClient` on `dwisDeleteList`. -/
private theorem dwisDeleteList_spec (xs : List (Interval ℕ)) (st : DwisState) :
    let st' := dwisSpec.clientState st (dwisDeleteList xs)
    let hist := dwisSpec.clientHistory st (dwisDeleteList xs)
    st'.intervals = st.intervals \ xs.toFinset ∧
    st'.weight = st.weight ∧
    hist.length = xs.length ∧
    (∀ f : ℕ → ℕ, Monotone f →
      dwisSpec.totalCost (fun s _ => f s.intervals.card) st hist ≤
        xs.length * f st.intervals.card) := by
  induction xs generalizing st with
  | nil =>
    simp [dwisDeleteList, StateTransitionSpec.clientState, StateTransitionSpec.clientHistory]
  | cons I rest ih =>
    have hstep : dwisSpec.stepFn st (DwisOp.delete I) =
        (⟨st.intervals.erase I, st.weight⟩, ()) := rfl
    set st1 : DwisState := ⟨st.intervals.erase I, st.weight⟩
    have hst_eq : dwisSpec.clientState st (dwisDeleteList (I :: rest)) =
        dwisSpec.clientState st1 (dwisDeleteList rest) := by
      simp [dwisDeleteList, StateTransitionSpec.clientState, hstep, st1]
    have hhist_eq : dwisSpec.clientHistory st (dwisDeleteList (I :: rest)) =
        DwisOp.delete I :: dwisSpec.clientHistory st1 (dwisDeleteList rest) := by
      simp [dwisDeleteList, StateTransitionSpec.clientHistory, hstep, st1]
    obtain ⟨hinv, hwt, hlen, hcost⟩ := ih st1
    rw [hst_eq, hhist_eq]
    refine ⟨?_, hwt, by simp [hlen], ?_⟩
    · rw [hinv]; ext J
      simp only [st1, Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
      tauto
    · intro f hf
      simp only [StateTransitionSpec.totalCost, List.length_cons, hstep]
      have hcard1 : st1.intervals.card ≤ st.intervals.card := Finset.card_erase_le
      have hrest := le_trans (hcost f hf) (Nat.mul_le_mul_left rest.length (hf hcard1))
      change f st.intervals.card +
          dwisSpec.totalCost (fun s _ => f s.intervals.card) st1
            (dwisSpec.clientHistory st1 (dwisDeleteList rest)) ≤ _
      have hmul : (rest.length + 1) * f st.intervals.card =
          f st.intervals.card + rest.length * f st.intervals.card := by ring
      omega

/-- Helper: invariant and exact result of `layeredCycleLoop`. -/
private theorem layeredCycleLoop_spec {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) (ss : List (Fin n₀)) (acc : ℕ) (st : DwisState)
    (hst_int : st.intervals = ((baseIntervalPairs H W).map Prod.fst).toFinset)
    (hst_wt : ∀ p u v w, H.edge ⟨p.1, by omega⟩ u v = some w →
      st.weight (midInterval p u v) = midWeight k n₀ W p u v w) :
    let res := dwisSpec.clientResult st (layeredCycleLoop hk H W ss acc)
    let st' := dwisSpec.clientState st (layeredCycleLoop hk H W ss acc)
    let hist := dwisSpec.clientHistory st (layeredCycleLoop hk H W ss acc)
    st'.intervals = ((baseIntervalPairs H W).map Prod.fst).toFinset ∧
    (∀ p u v w, H.edge ⟨p.1, by omega⟩ u v = some w →
      st'.weight (midInterval p u v) = midWeight k n₀ W p u v w) ∧
    res = ss.foldl (fun a s =>
      max a (optWIS (layeredIntervalSet hk H W s) (canonicalLayeredWeightFn hk H W s))) acc ∧
    hist.length = (ss.map fun s => 2 * (closeIntervalPairs hk H W s).length + 3).sum ∧
    (∀ f : ℕ → ℕ, Monotone f →
      dwisSpec.totalCost (fun s _ => f s.intervals.card) st hist ≤
        (ss.map fun s => 2 * (closeIntervalPairs hk H W s).length + 3).sum *
          f (H.numEdges + 1)) := by
  induction ss generalizing acc st with
  | nil =>
    refine ⟨hst_int, hst_wt, rfl, ?_, ?_⟩
    · simp [layeredCycleLoop, StateTransitionSpec.clientHistory]
    · intro f _
      simp [layeredCycleLoop, StateTransitionSpec.clientHistory]
  | cons s rest ih =>
    set closePs := closeIntervalPairs hk H W s
    set st1 : DwisState := ⟨insert (anchorInterval s) st.intervals,
      Function.update st.weight (anchorInterval s) (anchorWeight k W s)⟩
    obtain ⟨hins_int, hins_keep, hins_set, hins_len, hins_cost⟩ := dwisInsertList_spec closePs st1
    set st2 := dwisSpec.clientState st1 (dwisInsertList closePs)
    set hist_ins := dwisSpec.clientHistory st1 (dwisInsertList closePs)
    set ans := optWIS st2.intervals st2.weight
    set st3 : DwisState := ⟨st2.intervals.erase (anchorInterval s), st2.weight⟩
    obtain ⟨hdel_int, hdel_wt, hdel_len, hdel_cost⟩ :=
      dwisDeleteList_spec (closePs.map Prod.fst) st3
    set st4 := dwisSpec.clientState st3 (dwisDeleteList (closePs.map Prod.fst))
    set hist_del := dwisSpec.clientHistory st3 (dwisDeleteList (closePs.map Prod.fst))
    have hst2_int : st2.intervals = layeredIntervalSet hk H W s := by
      rw [hins_int]; dsimp only [st1]; rw [hst_int, layeredIntervalSet_eq]; ext I
      simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hclose_not_anchor : anchorInterval s ∉ closePs.map Prod.fst := by
      intro hmem; rw [List.mem_map] at hmem
      obtain ⟨x, hx, hxI⟩ := hmem
      rw [mem_closeIntervalPairs_iff] at hx
      obtain ⟨u, w, _, rfl⟩ := hx
      exact anchorInterval_ne_closeInterval hk s u hxI.symm
    have hclose_not_mid : ∀ (p : Fin (k - 1)) (u v : Fin n₀),
        midInterval (k := k) p u v ∉ closePs.map Prod.fst := by
      intro p u v hmem; rw [List.mem_map] at hmem
      obtain ⟨x, hx, hxI⟩ := hmem
      rw [mem_closeIntervalPairs_iff] at hx
      obtain ⟨u', w', _, rfl⟩ := hx
      exact midInterval_ne_closeInterval hk p u v u' hxI.symm
    have hst2_wf : IsLayeredWeightFn hk H W s st2.weight := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hins_keep _ hclose_not_anchor]; simp [st1]
      · intro p u v w hw
        rw [hins_keep _ (hclose_not_mid p u v)]
        simp only [st1, Function.update_of_ne (anchorInterval_ne_midInterval s p u v).symm]
        exact hst_wt p u v w hw
      · intro u w hw
        have hmem : (closeInterval hk u, closeWeight k n₀ W hk u w) ∈ closePs :=
          (mem_closeIntervalPairs_iff hk H W s _).mpr ⟨u, w, hw, rfl⟩
        exact hins_set (nodup_map_fst_closeIntervalPairs hk H W s) _ hmem
    have hans_eq : ans =
      optWIS (layeredIntervalSet hk H W s) (canonicalLayeredWeightFn hk H W s) := by
      dsimp only [ans]; rw [hst2_int]
      exact optWIS_eq_of_isLayeredWeightFn hk H W s hst2_wf (canonicalLayeredWeightFn_spec hk H W s)
    have hst4_int : st4.intervals = ((baseIntervalPairs H W).map Prod.fst).toFinset := by
      rw [hdel_int]; dsimp only [st3]; rw [hst2_int, layeredIntervalSet_eq]; ext I
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_union,
        List.mem_toFinset]
      constructor
      · rintro ⟨⟨hne, hI⟩, hnot⟩
        rcases hI with rfl | hbase | hcl
        · exact absurd rfl hne
        · exact hbase
        · exact absurd hcl hnot
      · intro hbase
        have hbase' := hbase
        rw [List.mem_map] at hbase'
        obtain ⟨x, hx, hxI⟩ := hbase'
        rw [mem_baseIntervalPairs_iff] at hx
        obtain ⟨p, u, v, w, _, rfl⟩ := hx
        have hIeq : I = midInterval p u v := hxI.symm
        rw [hIeq]
        exact ⟨⟨(anchorInterval_ne_midInterval s p u v).symm, Or.inr (Or.inl (hIeq ▸ hbase))⟩,
          hclose_not_mid p u v⟩
    have hst4_wt : ∀ p u v w, H.edge ⟨p.1, by omega⟩ u v = some w →
        st4.weight (midInterval p u v) = midWeight k n₀ W p u v w := by
      rw [hdel_wt]; exact hst2_wf.2.1
    obtain ⟨hih_int, hih_wt, hih_res, hih_len, hih_cost⟩ :=
      ih (max acc ans) st4 hst4_int hst4_wt
    -- Relate `layeredCycleLoop hk H W (s :: rest) acc` to the 5 sequential blocks via
    -- `client_simps`.
    have hstep_ins_a : dwisSpec.stepFn st (DwisOp.insert (anchorInterval s) (anchorWeight k W s)) =
        (st1, ()) := rfl
    have hstep_q : dwisSpec.stepFn st2 DwisOp.query = (st2, ans) := rfl
    have hstep_del_a : dwisSpec.stepFn st2 (DwisOp.delete (anchorInterval s)) = (st3, ()) := rfl
    have hres_eq : dwisSpec.clientResult st (layeredCycleLoop hk H W (s :: rest) acc) =
        dwisSpec.clientResult st4 (layeredCycleLoop hk H W rest (max acc ans)) := by
      change dwisSpec.clientResult st1
          (dwisInsertList closePs >>= fun _ =>
            PFunctor.FreeM.liftBind DwisOp.query fun ans' =>
              PFunctor.FreeM.liftBind (DwisOp.delete (anchorInterval s)) fun _ =>
                dwisDeleteList (closePs.map Prod.fst) >>= fun _ =>
                  layeredCycleLoop hk H W rest (max acc ans')) = _
      rw [StateTransitionSpec.clientResult_bind]
      change dwisSpec.clientResult st3
          (dwisDeleteList (closePs.map Prod.fst) >>= fun _ =>
            layeredCycleLoop hk H W rest (max acc ans)) = _
      rw [StateTransitionSpec.clientResult_bind]
    have hst_eq : dwisSpec.clientState st (layeredCycleLoop hk H W (s :: rest) acc) =
        dwisSpec.clientState st4 (layeredCycleLoop hk H W rest (max acc ans)) := by
      change dwisSpec.clientState st1
          (dwisInsertList closePs >>= fun _ =>
            PFunctor.FreeM.liftBind DwisOp.query fun ans' =>
              PFunctor.FreeM.liftBind (DwisOp.delete (anchorInterval s)) fun _ =>
                dwisDeleteList (closePs.map Prod.fst) >>= fun _ =>
                  layeredCycleLoop hk H W rest (max acc ans')) = _
      rw [StateTransitionSpec.clientState_bind]
      change dwisSpec.clientState st3
          (dwisDeleteList (closePs.map Prod.fst) >>= fun _ =>
            layeredCycleLoop hk H W rest (max acc ans)) = _
      rw [StateTransitionSpec.clientState_bind]
    have hhist_eq : dwisSpec.clientHistory st (layeredCycleLoop hk H W (s :: rest) acc) =
        DwisOp.insert (anchorInterval s) (anchorWeight k W s) ::
          (hist_ins ++
            (DwisOp.query :: DwisOp.delete (anchorInterval s) ::
              (hist_del ++
                dwisSpec.clientHistory st4 (layeredCycleLoop hk H W rest (max acc ans))))) := by
      change DwisOp.insert (anchorInterval s) (anchorWeight k W s) ::
          dwisSpec.clientHistory st1
            (dwisInsertList closePs >>= fun _ =>
              PFunctor.FreeM.liftBind DwisOp.query fun ans' =>
                PFunctor.FreeM.liftBind (DwisOp.delete (anchorInterval s)) fun _ =>
                  dwisDeleteList (closePs.map Prod.fst) >>= fun _ =>
                    layeredCycleLoop hk H W rest (max acc ans')) = _
      rw [StateTransitionSpec.clientHistory_bind]
      congr 1; congr 1
      change DwisOp.query :: DwisOp.delete (anchorInterval s) ::
          dwisSpec.clientHistory st3
            (dwisDeleteList (closePs.map Prod.fst) >>= fun _ =>
              layeredCycleLoop hk H W rest (max acc ans)) = _
      rw [StateTransitionSpec.clientHistory_bind]
    rw [hst_eq, hres_eq, hhist_eq]
    refine ⟨hih_int, hih_wt, ?_, ?_, ?_⟩
    · rw [hih_res, hans_eq]; rfl
    · simp only [List.length_cons, List.length_append, hins_len, hdel_len, List.length_map,
        hih_len, List.map_cons, List.sum_cons]
      dsimp only [closePs]; omega
    · intro f hf
      have hedge_sum := base_add_sum_close_eq_numEdges hk H W
      have hclose_le_sum : closePs.length ≤ ∑ t : Fin n₀, (closeIntervalPairs hk H W t).length :=
        Finset.single_le_sum (f := fun t => (closeIntervalPairs hk H W t).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      have hbase_le : st.intervals.card ≤ (baseIntervalPairs H W).length := by
        rw [hst_int]
        exact le_trans (List.toFinset_card_le _) (by simp)
      have hst_card_le : st.intervals.card ≤ H.numEdges + 1 := by omega
      have hst1_card_le : st1.intervals.card + closePs.length ≤ H.numEdges + 1 := by
        have h1 : st1.intervals.card ≤ st.intervals.card + 1 := Finset.card_insert_le _ _
        omega
      have hst2_card_le : st2.intervals.card ≤ H.numEdges + 1 := by
        rw [hins_int]
        have h1 : (st1.intervals ∪ (closePs.map Prod.fst).toFinset).card ≤
            st1.intervals.card + (closePs.map Prod.fst).toFinset.card := Finset.card_union_le _ _
        have h2 : (closePs.map Prod.fst).toFinset.card ≤ closePs.length :=
          le_trans (List.toFinset_card_le _) (by simp)
        omega
      have hst3_card_le : st3.intervals.card ≤ H.numEdges + 1 :=
        le_trans Finset.card_erase_le hst2_card_le
      have hrun_ins : (dwisSpec.run st1 hist_ins).1 = st2 :=
        dwisSpec.run_runClient (dwisInsertList closePs) st1
      have hrun_del : (dwisSpec.run st3 hist_del).1 = st4 :=
        dwisSpec.run_runClient (dwisDeleteList (closePs.map Prod.fst)) st3
      simp only [StateTransitionSpec.totalCost, hstep_ins_a, StateTransitionSpec.totalCost_append,
        hrun_ins, hstep_q, hstep_del_a, hrun_del, List.map_cons, List.sum_cons]
      have hc0 : f st.intervals.card ≤ f (H.numEdges + 1) := hf hst_card_le
      have hc1 : dwisSpec.totalCost (fun s _ => f s.intervals.card) st1 hist_ins ≤
          closePs.length * f (H.numEdges + 1) :=
        le_trans (hins_cost f hf) (Nat.mul_le_mul_left _ (hf hst1_card_le))
      have hc2 : f st2.intervals.card ≤ f (H.numEdges + 1) := hf hst2_card_le
      have hc3 : f st3.intervals.card ≤ f (H.numEdges + 1) := hf hst3_card_le
      have hc4 : dwisSpec.totalCost (fun s _ => f s.intervals.card) st3 hist_del ≤
          closePs.length * f (H.numEdges + 1) := by
        have := le_trans (hdel_cost f hf) (Nat.mul_le_mul_left _ (hf hst3_card_le))
        simpa [List.length_map] using this
      have hc5 := hih_cost f hf
      have hmul :
          (2 * closePs.length + 3 +
            (rest.map fun s => 2 * (closeIntervalPairs hk H W s).length + 3).sum) *
            f (H.numEdges + 1) =
          f (H.numEdges + 1) + closePs.length * f (H.numEdges + 1) +
          (f (H.numEdges + 1) + (f (H.numEdges + 1) + (closePs.length * f (H.numEdges + 1) +
            (rest.map fun s => 2 * (closeIntervalPairs hk H W s).length + 3).sum *
              f (H.numEdges + 1)))) := by ring
      dsimp only [closePs] at hc0 hc1 hc2 hc3 hc4 hc5 hmul ⊢
      omega

/-- **Exact correctness of `layeredCycleDwisClient` (`main.tex:1387-1427`)**:
running `layeredCycleDwisClient hk H W` on `dwisSpec` starting from `emptyDwisState` returns
`minWeightLayeredCycle H` verbatim. -/
theorem layeredCycleDwisClient_correct {k n₀ W : ℕ} (hk : 2 ≤ k) (hn₀ : 1 ≤ n₀)
    {H : LayeredCircleGraph k n₀} (hW : H.edgeWeightBound W) :
    dwisSpec.clientResult emptyDwisState (layeredCycleDwisClient (by omega) H W) =
      minWeightLayeredCycle H := by
  have hk1 : 1 ≤ k := by omega
  set basePs := baseIntervalPairs H W
  obtain ⟨hbi_int, _, hbi_set, _, _⟩ := dwisInsertList_spec basePs emptyDwisState
  set stBase := dwisSpec.clientState emptyDwisState (dwisInsertList basePs)
  have hstBase_int : stBase.intervals = (basePs.map Prod.fst).toFinset := by
    rw [hbi_int, emptyDwisState_intervals]; simp
  have hstBase_wt : ∀ p u v w, H.edge ⟨p.1, by omega⟩ u v = some w →
      stBase.weight (midInterval p u v) = midWeight k n₀ W p u v w := by
    intro p u v w hw
    have hmem : (midInterval p u v, midWeight k n₀ W p u v w) ∈ basePs :=
      (mem_baseIntervalPairs_iff H W _).mpr ⟨p, u, v, w, hw, rfl⟩
    exact hbi_set (nodup_map_fst_baseIntervalPairs H W) _ hmem
  obtain ⟨_, _, hloop_res, _, _⟩ :=
    layeredCycleLoop_spec hk1 H W (List.finRange n₀) 0 stBase hstBase_int hstBase_wt
  set best := dwisSpec.clientResult stBase (layeredCycleLoop hk1 H W (List.finRange n₀) 0)
  have hres_eq : dwisSpec.clientResult emptyDwisState (layeredCycleDwisClient hk1 H W) =
      if cycleThreshold k n₀ W ≤ best then
        some (cycleThreshold k n₀ W + k * W - best)
      else none := by
    unfold layeredCycleDwisClient
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind]
    change dwisSpec.clientResult _
      (if cycleThreshold k n₀ W ≤ best then
        PFunctor.FreeM.pure (some (cycleThreshold k n₀ W + k * W - best))
      else PFunctor.FreeM.pure none) = _
    split_ifs <;> rfl
  rw [hres_eq]
  -- Characterize `best = foldl max 0 (finRange n₀)` as the maximum over all `s : Fin n₀`.
  let valOf : Fin n₀ → ℕ := fun s =>
    optWIS (layeredIntervalSet hk1 H W s) (canonicalLayeredWeightFn hk1 H W s)
  have hfold_spec : ∀ (L : List (Fin n₀)) (a : ℕ),
      a ≤ L.foldl (fun x s => max x (valOf s)) a ∧
      (∀ s ∈ L, valOf s ≤ L.foldl (fun x s => max x (valOf s)) a) ∧
      (L.foldl (fun x s => max x (valOf s)) a = a ∨
        ∃ s ∈ L, L.foldl (fun x s => max x (valOf s)) a = valOf s) := by
    intro L
    induction L with
    | nil => intro a; exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h), Or.inl rfl⟩
    | cons s rest ih =>
      intro a
      obtain ⟨h1, h2, h3⟩ := ih (max a (valOf s))
      refine ⟨le_trans (le_max_left _ _) h1, fun t ht => ?_, ?_⟩
      · rcases List.mem_cons.mp ht with rfl | htr
        · exact le_trans (le_max_right _ _) h1
        · exact h2 t htr
      · rcases h3 with heq | ⟨t, htr, heq⟩
        · rcases max_choice a (valOf s) with hm | hm
          · exact Or.inl (heq.trans hm)
          · exact Or.inr ⟨s, List.mem_cons_self .., heq.trans hm⟩
        · exact Or.inr ⟨t, List.mem_cons_of_mem s htr, heq⟩
  obtain ⟨_, hbest_ge, hbest_ex⟩ := hfold_spec (List.finRange n₀) 0
  have hbest_ge_all : ∀ s : Fin n₀, valOf s ≤ best := fun s => by
    rw [hloop_res]; exact hbest_ge s (List.mem_finRange s)
  have hbest_zero_or_ex : best = 0 ∨ ∃ s : Fin n₀, best = valOf s := by
    rw [hloop_res]
    rcases hbest_ex with h0 | ⟨s, _, hs⟩
    · exact Or.inl h0
    · exact Or.inr ⟨s, hs⟩
  have hthresh_pos : 0 < cycleThreshold k n₀ W := by
    rw [cycleThreshold_eq, cycleTotalLen_eq, cycleLenWeight_eq]
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  by_cases hge : cycleThreshold k n₀ W ≤ best
  · simp only [hge, ↓reduceIte]
    have hne0 : best ≠ 0 := by omega
    obtain ⟨sBest, hsBest⟩ := hbest_zero_or_ex.resolve_left hne0
    have hsBest_ge : cycleThreshold k n₀ W ≤ valOf sBest := hsBest ▸ hge
    obtain ⟨cBest, hcBest_v, hcBest_0, hcBest_le, hcBest_eq⟩ :=
      (optWIS_layeredInstance_spec hk hn₀ hW sBest
        (canonicalLayeredWeightFn_spec hk1 H W sBest)).2 hsBest_ge
    obtain ⟨minW, hminW_eq, hminW_le⟩ := minWeightLayeredCycle_le_of_cycle H hcBest_v
    obtain ⟨cMin, hcMin_v, hcMin_wt⟩ := exists_cycle_of_minWeightLayeredCycle_eq_some hminW_eq
    set sMin := cMin ⟨0, by omega⟩
    obtain ⟨hcMin_le, hcMin_opt⟩ :=
      (optWIS_layeredInstance_spec hk hn₀ hW sMin
        (canonicalLayeredWeightFn_spec hk1 H W sMin)).1 cMin hcMin_v rfl
    have hle1 : cycleThreshold k n₀ W + k * W - layeredCycleWeight H cMin ≤ best :=
      le_trans hcMin_opt (hbest_ge_all sMin)
    have hbest_eq : best = cycleThreshold k n₀ W + k * W - layeredCycleWeight H cBest :=
      hsBest.trans hcBest_eq
    rw [hminW_eq]; congr 1; omega
  · simp only [hge, ↓reduceIte]
    symm; rw [minWeightLayeredCycle_eq_none_iff]
    intro c hc
    set s0 := c ⟨0, by omega⟩
    obtain ⟨hc_le, hc_opt⟩ :=
      (optWIS_layeredInstance_spec hk hn₀ hW s0
        (canonicalLayeredWeightFn_spec hk1 H W s0)).1 c hc rfl
    have hle : cycleThreshold k n₀ W ≤ best :=
      le_trans (by omega) (le_trans hc_opt (hbest_ge_all s0))
    exact hge hle

/-- **Operation-count and monotone cost bound for `layeredCycleDwisClient` (`main.tex:1429-1433`)**:
the history length is at most `3 * H.numEdges + 3 * n₀`, and for any monotone per-operation cost
`f : ℕ → ℕ`, the total cost along the client's execution is at most
`(3 * H.numEdges + 3 * n₀) * f (H.numEdges + 1)`. -/
theorem layeredCycleDwisClient_cost_le {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) :
    let hist := dwisSpec.clientHistory emptyDwisState (layeredCycleDwisClient hk H W)
    hist.length ≤ 3 * H.numEdges + 3 * n₀ ∧
    (∀ f : ℕ → ℕ, Monotone f →
      dwisSpec.totalCost (fun s _ => f s.intervals.card) emptyDwisState hist ≤
        (3 * H.numEdges + 3 * n₀) * f (H.numEdges + 1)) := by
  set basePs := baseIntervalPairs H W
  obtain ⟨hbi_int, _, hbi_set, hbi_len, hbi_cost⟩ := dwisInsertList_spec basePs emptyDwisState
  set stBase := dwisSpec.clientState emptyDwisState (dwisInsertList basePs)
  set histBase := dwisSpec.clientHistory emptyDwisState (dwisInsertList basePs)
  have hstBase_int : stBase.intervals = (basePs.map Prod.fst).toFinset := by
    rw [hbi_int, emptyDwisState_intervals]; simp
  have hstBase_wt : ∀ p u v w, H.edge ⟨p.1, by omega⟩ u v = some w →
      stBase.weight (midInterval p u v) = midWeight k n₀ W p u v w := by
    intro p u v w hw
    exact hbi_set (nodup_map_fst_baseIntervalPairs H W) _
      ((mem_baseIntervalPairs_iff H W _).mpr ⟨p, u, v, w, hw, rfl⟩)
  obtain ⟨_, _, _, hloop_len, hloop_cost⟩ :=
    layeredCycleLoop_spec hk H W (List.finRange n₀) 0 stBase hstBase_int hstBase_wt
  set histLoop := dwisSpec.clientHistory stBase (layeredCycleLoop hk H W (List.finRange n₀) 0)
  have hhist_eq : dwisSpec.clientHistory emptyDwisState (layeredCycleDwisClient hk H W) =
      histBase ++ histLoop := by
    unfold layeredCycleDwisClient
    rw [StateTransitionSpec.clientHistory_bind, StateTransitionSpec.clientHistory_bind]
    have hnil : ∀ (st : DwisState) (b : ℕ),
        dwisSpec.clientHistory st
          (if cycleThreshold k n₀ W ≤ b then
            PFunctor.FreeM.pure (some (cycleThreshold k n₀ W + k * W - b))
          else PFunctor.FreeM.pure none) = [] := fun st b => by
      split_ifs <;> rfl
    rw [hnil, List.append_nil]
  have hsum_finRange :
      ((List.finRange n₀).map fun s => 2 * (closeIntervalPairs hk H W s).length + 3).sum =
      2 * (∑ s : Fin n₀, (closeIntervalPairs hk H W s).length) + 3 * n₀ := by
    have hmap : ∀ (g : Fin n₀ → ℕ), ((List.finRange n₀).map g).sum = ∑ s : Fin n₀, g s := by
      intro g
      rw [← List.sum_toFinset _ (List.nodup_finRange n₀)]
      have hto : (List.finRange n₀).toFinset = Finset.univ := by ext s; simp
      rw [hto]
    rw [hmap (fun s => 2 * (closeIntervalPairs hk H W s).length + 3),
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm n₀ 3]
  have hedge_sum := base_add_sum_close_eq_numEdges hk H W
  rw [hhist_eq]
  constructor
  · rw [List.length_append, hbi_len, hloop_len, hsum_finRange]
    dsimp only [basePs]; omega
  · intro f hf
    have hrunBase : (dwisSpec.run emptyDwisState histBase).1 = stBase :=
      dwisSpec.run_runClient (dwisInsertList basePs) emptyDwisState
    rw [StateTransitionSpec.totalCost_append, hrunBase]
    have h1 : dwisSpec.totalCost (fun s _ => f s.intervals.card) emptyDwisState histBase ≤
        basePs.length * f (H.numEdges + 1) := by
      have hc := hbi_cost f hf
      simp only [emptyDwisState_intervals, Finset.card_empty, Nat.zero_add] at hc
      exact le_trans hc (Nat.mul_le_mul_left _ (hf (by dsimp only [basePs]; omega)))
    have h2 := hloop_cost f hf
    rw [hsum_finRange] at h2
    have hlen_le : basePs.length + (2 * (∑ s : Fin n₀, (closeIntervalPairs hk H W s).length) +
        3 * n₀) ≤ 3 * H.numEdges + 3 * n₀ := by dsimp only [basePs]; omega
    have hmul : (basePs.length + (2 * (∑ s : Fin n₀, (closeIntervalPairs hk H W s).length) +
        3 * n₀)) * f (H.numEdges + 1) ≤ (3 * H.numEdges + 3 * n₀) * f (H.numEdges + 1) :=
      Nat.mul_le_mul_right _ hlen_le
    rw [add_mul] at hmul
    omega

/-- Explicit overhead of running `layeredCycleDwisClient` (processing the `≤ 3 * M + 3 * n₀`
operations). -/
@[expose] def dwisClientOverhead {k n₀ : ℕ} (H : LayeredCircleGraph k n₀) : ℕ :=
  3 * H.numEdges + 3 * n₀ + 1

/-- Composed `dwisSpec.Client (Option ℕ)` solving Minimum Weight `(2ℓ + 1)`-Clique on `G` by
running `layeredCycleDwisClient` on `cliqueToLayeredCycle ℓ hℓ G` (`main.tex:1375-1437`). -/
@[expose] def cliqueToDwisClient (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ} (W : ℕ)
    (G : WeightedCompleteGraph n) : dwisSpec.Client (Option ℕ) :=
  if _hn : 1 ≤ n then
    layeredCycleDwisClient (by omega) (cliqueToLayeredCycle ℓ hℓ G) (ℓ * W)
  else
    PFunctor.FreeM.pure none

theorem cliqueToDwisClient_correct {ℓ n W : ℕ} (hℓ : 1 ≤ ℓ) {G : WeightedCompleteGraph n}
    (hW : G.weightBound W) :
    dwisSpec.clientResult emptyDwisState (cliqueToDwisClient ℓ hℓ W G) =
      minWeightKClique (2 * ℓ + 1) G := by
  unfold cliqueToDwisClient
  split_ifs with hn
  · rw [layeredCycleDwisClient_correct (by omega) (Nat.one_le_pow ℓ n hn)
        (cliqueToLayeredCycle_weightBound hℓ hW).2,
      cliqueToLayeredCycle_minWeight]
  · simp only [StateTransitionSpec.clientResult, StateTransitionSpec.runClient]
    symm; rw [minWeightKClique_eq_none_iff]; omega

end DwisReductionClient

section ConditionalLowerBound

/-- **Unconditional Fine-Grained Reduction from Min-Weight `(2ℓ + 1)`-Clique to `dwisSpec`
(`main.tex:1375-1437`)**:
If ANY `StateTransitionImpl dwisSpec exec` achieves `O(n ^ (1 - ε))` amortized cost per operation
(with `ε > 0`, constant `C₀ ≥ 0`, and zero initial potential on `emptyDwisState`), then choosing
`ℓ = max 1 ⌈1 / min ε (1/2)⌉` yields an explicit `dwisSpec.Client` (`cliqueToDwisClient`) whose
execution on `impl` computes `minWeightKClique (2 * ℓ + 1) G` EXACTLY for every `n ≥ 1` and
weight-bounded `G : WeightedCompleteGraph n` in total cost
`cliqueBuildCost + dwisClientOverhead + total id traces ≤ B * n ^ (2 * ℓ + 1 - δ) + B` with
`δ > 0`. -/
theorem dwis_sublinear_gives_subcubic_clique {ε C₀ : ℝ} (hε : 0 < ε) (hC₀ : 0 ≤ C₀)
    {C : Type} {exec : Execution dwisSpec C ℕ}
    (impl : StateTransitionImpl dwisSpec exec) (init : C)
    (hinit : impl.rep emptyDwisState init)
    (pot : DwisState → C → ℕ) (hpot0 : pot emptyDwisState init = 0)
    (hAmort : Amortized impl id pot
      (fun st _ => Nat.ceil (C₀ * ((st.intervals.card + 1 : ℕ) : ℝ) ^ (1 - ε)))) :
    ∃ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (δ B : ℝ), 0 < δ ∧ 0 ≤ B ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n) (W : ℕ) (G : WeightedCompleteGraph n),
        G.weightBound W →
        ∃ res c' traces,
          Executes exec (cliqueToDwisClient ℓ hℓ W G) init res c' traces ∧
          res = minWeightKClique (2 * ℓ + 1) G ∧
          ((cliqueToLayeredCycleBuildCost ℓ n +
              dwisClientOverhead (cliqueToLayeredCycle ℓ hℓ G) +
              total id traces : ℕ) : ℝ) ≤
            B * (n : ℝ) ^ (((2 * ℓ + 1 : ℕ) : ℝ) - δ) + B := by
  set ε' := min ε (1 / 2 : ℝ)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  set ℓ : ℕ := max 1 (Nat.ceil (1 / ε'))
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hℓε' : (1 : ℝ) ≤ (ℓ : ℝ) * ε' := by
    have hceil : 1 / ε' ≤ (Nat.ceil (1 / ε') : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (1 / ε') : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_max_right 1 _
    have hmul := mul_le_mul_of_nonneg_right (hceil.trans hle) (le_of_lt hε'_pos)
    rwa [one_div_mul_cancel (ne_of_gt hε'_pos)] at hmul
  -- Notice `(ℓ + 1) * (2 - ε') = (2ℓ + 1) - (ℓ * ε' + ε' - 1) ≤ (2ℓ + 1) - ε'`!
  set δ := ε'
  have hδ_pos : 0 < δ := hε'_pos
  set k : ℝ := ((2 * ℓ + 1 : ℕ) : ℝ)
  have hk_ge1 : (1 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast (by omega : 1 ≤ 2 * ℓ + 1)
  set K_M : ℝ := k + 2
  have hKM_ge2 : (2 : ℝ) ≤ K_M := by dsimp only [K_M]; linarith
  set B : ℝ :=
    k * ((ℓ + 1 : ℕ) : ℝ) + (6 * k + 1) +
    6 * k * (C₀ * K_M + 1) + 1
  have hB_nonneg : 0 ≤ B := by positivity
  refine ⟨ℓ, hℓ, δ, B, hδ_pos, hB_nonneg, ?_⟩
  intro n hn1 W G hW
  have hvalid : dwisSpec.ValidHistory emptyDwisState
      (dwisSpec.clientHistory emptyDwisState (cliqueToDwisClient ℓ hℓ W G)) := by
    have hvalid_all : ∀ (st : DwisState) (ops : List DwisOp), dwisSpec.ValidHistory st ops := by
      intro st ops
      induction ops generalizing st with
      | nil => trivial
      | cons o os ih => exact ⟨trivial, ih _⟩
    exact hvalid_all _ _
  obtain ⟨c', traces, hexec, _, hbound⟩ :=
    hAmort.exists_executes (cliqueToDwisClient ℓ hℓ W G) hinit hvalid
  have hres_eq : dwisSpec.clientResult emptyDwisState (cliqueToDwisClient ℓ hℓ W G) =
      minWeightKClique (2 * ℓ + 1) G := cliqueToDwisClient_correct hℓ hW
  rw [hpot0, Nat.add_zero] at hbound
  have htot_le_tc : total id traces ≤
      dwisSpec.totalCost
        (fun st _ => Nat.ceil (C₀ * ((st.intervals.card + 1 : ℕ) : ℝ) ^ (1 - ε)))
        emptyDwisState
        (dwisSpec.clientHistory emptyDwisState (cliqueToDwisClient ℓ hℓ W G)) :=
    le_trans (Nat.le_add_right _ _) hbound
  refine ⟨dwisSpec.clientResult emptyDwisState (cliqueToDwisClient ℓ hℓ W G), c', traces,
    hexec, hres_eq, ?_⟩
  -- Bound the per-op charge by the monotone function `f m = ⌈C₀ * (m + 1) ^ (1 - ε')⌉₊`.
  let f : ℕ → ℕ := fun m => Nat.ceil (C₀ * ((m + 1 : ℕ) : ℝ) ^ (1 - ε'))
  have hf_mono : Monotone f := by
    intro a b hab
    dsimp only [f]
    refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ hC₀)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : a + 1 ≤ b + 1))
      (by linarith)
  have hcharge_le_f : ∀ st : DwisState,
      Nat.ceil (C₀ * ((st.intervals.card + 1 : ℕ) : ℝ) ^ (1 - ε)) ≤ f st.intervals.card := by
    intro st
    dsimp only [f]
    refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ hC₀)
    refine Real.rpow_le_rpow_of_exponent_le ?_ (by linarith)
    exact_mod_cast (by omega : 1 ≤ st.intervals.card + 1)
  have htc_mono : ∀ (st : DwisState) (ops : List DwisOp),
      dwisSpec.totalCost
        (fun s _ => Nat.ceil (C₀ * ((s.intervals.card + 1 : ℕ) : ℝ) ^ (1 - ε))) st ops ≤
      dwisSpec.totalCost (fun s _ => f s.intervals.card) st ops := by
    intro st ops
    induction ops generalizing st with
    | nil => simp [StateTransitionSpec.totalCost]
    | cons o os ih =>
      simp only [StateTransitionSpec.totalCost]
      exact Nat.add_le_add (hcharge_le_f st) (ih _)
  set H := cliqueToLayeredCycle ℓ hℓ G
  have hcli_eq : cliqueToDwisClient ℓ hℓ W G =
      layeredCycleDwisClient (by omega) H (ℓ * W) := by
    simp [cliqueToDwisClient, hn1, H]
  have htrace_nat : total id traces ≤ (3 * H.numEdges + 3 * n ^ ℓ) * f (H.numEdges + 1) := by
    refine le_trans htot_le_tc (le_trans (htc_mono _ _) ?_)
    rw [hcli_eq]
    exact (layeredCycleDwisClient_cost_le (by omega) H (ℓ * W)).2 f hf_mono
  -- Now bound each real term by a constant multiple of `(n : ℝ) ^ (k - δ)`!
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge1
  have hM_le_nat : H.numEdges ≤ (2 * ℓ + 1) * n ^ (ℓ + 1) := cliqueToLayeredCycle_numEdges_le ℓ hℓ G
  have hM_le : (H.numEdges : ℝ) ≤ k * (n : ℝ) ^ (ℓ + 1) := by
    dsimp only [H, k]; exact_mod_cast hM_le_nat
  have hnpow_le : (n : ℝ) ^ ℓ ≤ (n : ℝ) ^ (ℓ + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) hn_ge1
  have hn1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ (ℓ + 1) := one_le_pow₀ hn_ge1
  have hM1_le : ((H.numEdges + 2 : ℕ) : ℝ) ≤ K_M * (n : ℝ) ^ (ℓ + 1) := by
    have hcast : ((H.numEdges + 2 : ℕ) : ℝ) = (H.numEdges : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    dsimp only [K_M]
    nlinarith [hM_le, hn1_le_pow]
  have hf_le : (f (H.numEdges + 1) : ℝ) ≤
      (C₀ * K_M + 1) * (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 - ε')) := by
    dsimp only [f]
    have hceil_lt : (Nat.ceil (C₀ * (((H.numEdges + 1) + 1 : ℕ) : ℝ) ^ (1 - ε')) : ℝ) ≤
        C₀ * ((H.numEdges + 2 : ℕ) : ℝ) ^ (1 - ε') + 1 := by
      have hlt := Nat.ceil_lt_add_one (a := C₀ * (((H.numEdges + 1) + 1 : ℕ) : ℝ) ^ (1 - ε'))
        (by positivity)
      exact le_of_lt hlt
    have hrpow_le : ((H.numEdges + 2 : ℕ) : ℝ) ^ (1 - ε') ≤
        K_M * (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 - ε')) := by
      have h1 : ((H.numEdges + 2 : ℕ) : ℝ) ^ (1 - ε') ≤
          (K_M * (n : ℝ) ^ (ℓ + 1)) ^ (1 - ε') :=
        Real.rpow_le_rpow (by positivity) hM1_le (by linarith)
      rw [Real.mul_rpow (by positivity) (by positivity)] at h1
      have hKM_rpow : K_M ^ (1 - ε') ≤ K_M := by
        calc K_M ^ (1 - ε') ≤ K_M ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = K_M := Real.rpow_one K_M
      have hnr : ((n : ℝ) ^ (ℓ + 1)) ^ (1 - ε') =
          (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 - ε')) := by
        rw [← Real.rpow_natCast (n : ℝ) (ℓ + 1), ← Real.rpow_mul (le_of_lt hn_pos)]
      rw [hnr] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hKM_rpow (by positivity))
    have h1_le_nr : (1 : ℝ) ≤ (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 - ε')) :=
      Real.one_le_rpow hn_ge1 (by
        have hpos : (0 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by positivity
        nlinarith)
    have hC0_step := mul_le_mul_of_nonneg_left hrpow_le hC₀
    linarith
  have hexp_le : ((ℓ + 1 : ℕ) : ℝ) + ((ℓ + 1 : ℕ) : ℝ) * (1 - ε') ≤ k - δ := by
    push_cast [k, δ]
    nlinarith [hℓε']
  have hops_le : ((3 * H.numEdges + 3 * n ^ ℓ : ℕ) : ℝ) ≤ 6 * k * (n : ℝ) ^ (ℓ + 1) := by
    push_cast
    have h1 : (n : ℝ) ^ ℓ ≤ k * (n : ℝ) ^ (ℓ + 1) :=
      hnpow_le.trans (le_mul_of_one_le_left (by positivity) hk_ge1)
    linarith
  have htrace_real : (total id traces : ℝ) ≤
      6 * k * (C₀ * K_M + 1) * (n : ℝ) ^ (k - δ) := by
    have hnat_r : (total id traces : ℝ) ≤
        ((3 * H.numEdges + 3 * n ^ ℓ : ℕ) : ℝ) * (f (H.numEdges + 1) : ℝ) := by
      exact_mod_cast htrace_nat
    have hprod : ((3 * H.numEdges + 3 * n ^ ℓ : ℕ) : ℝ) * (f (H.numEdges + 1) : ℝ) ≤
        (6 * k * (n : ℝ) ^ (ℓ + 1)) *
          ((C₀ * K_M + 1) * (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 - ε'))) :=
      mul_le_mul hops_le hf_le (by positivity) (by positivity)
    have hcomb : (n : ℝ) ^ (ℓ + 1) * (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 - ε')) ≤
        (n : ℝ) ^ (k - δ) := by
      rw [← Real.rpow_natCast (n : ℝ) (ℓ + 1), ← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
    calc (total id traces : ℝ)
        ≤ (6 * k * (n : ℝ) ^ (ℓ + 1)) *
            ((C₀ * K_M + 1) * (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 - ε'))) := hnat_r.trans hprod
      _ = 6 * k * (C₀ * K_M + 1) *
            ((n : ℝ) ^ (ℓ + 1) * (n : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 - ε'))) := by ring
      _ ≤ 6 * k * (C₀ * K_M + 1) * (n : ℝ) ^ (k - δ) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hpow_l1_le : (n : ℝ) ^ (ℓ + 1) ≤ (n : ℝ) ^ (k - δ) := by
    rw [← Real.rpow_natCast (n : ℝ) (ℓ + 1)]
    refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
    push_cast [k, δ]
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have h1_le_kd : (1 : ℝ) ≤ (n : ℝ) ^ (k - δ) :=
    hn1_le_pow.trans hpow_l1_le
  have hbuild_real : (cliqueToLayeredCycleBuildCost ℓ n : ℝ) ≤
      k * ((ℓ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (k - δ) := by
    rw [cliqueToLayeredCycleBuildCost_eq]
    have heq : (((2 * ℓ + 1) * (ℓ + 1) * n ^ (ℓ + 1) : ℕ) : ℝ) =
        k * ((ℓ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (ℓ + 1) := by push_cast [k]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hpow_l1_le (by positivity)
  have hover_real : (dwisClientOverhead H : ℝ) ≤ (6 * k + 1) * (n : ℝ) ^ (k - δ) := by
    unfold dwisClientOverhead
    have heq : ((3 * H.numEdges + 3 * n ^ ℓ + 1 : ℕ) : ℝ) =
        ((3 * H.numEdges + 3 * n ^ ℓ : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [heq]
    have h1 : ((3 * H.numEdges + 3 * n ^ ℓ : ℕ) : ℝ) ≤ 6 * k * (n : ℝ) ^ (k - δ) :=
      hops_le.trans (mul_le_mul_of_nonneg_left hpow_l1_le (by positivity))
    linarith
  have hcast_sum : ((cliqueToLayeredCycleBuildCost ℓ n + dwisClientOverhead H +
      total id traces : ℕ) : ℝ) =
      (cliqueToLayeredCycleBuildCost ℓ n : ℝ) + (dwisClientOverhead H : ℝ) +
      (total id traces : ℝ) := by push_cast; ring
  rw [hcast_sum]
  have hB_expand : B * (n : ℝ) ^ (k - δ) =
      (k * ((ℓ + 1 : ℕ) : ℝ) + (6 * k + 1) + 6 * k * (C₀ * K_M + 1)) * (n : ℝ) ^ (k - δ) +
      (n : ℝ) ^ (k - δ) := by dsimp only [B]; ring
  linarith

/-- **Min Weight `(2ℓ + 1)`-Clique Hypothesis (conjecture predicate, `main.tex:1354-1359`)**
for an `Execution dwisSpec C ℕ` starting at `init`: there exists a weight-exponent constant `c > 1`
such that for every `ℓ ≥ 1`, `δ > 0`, and `B ≥ 0`, executing the reduction `cliqueToDwisClient` on
`exec` cannot solve Minimum Weight `(2ℓ + 1)`-Clique on all `n`-node graphs with edge weights in
`[1, n ^ (c * (2ℓ + 1))]` within total cost `B * n ^ (2ℓ + 1 - δ) + B`. -/
@[expose] def SatisfiesMinWeightCliqueBound {C : Type} (exec : Execution dwisSpec C ℕ)
    (init : C) : Prop :=
  ∃ c : ℕ, 1 < c ∧
    ∀ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (δ B : ℝ), 0 < δ → 0 ≤ B →
      ¬ ∀ (n : ℕ) (_hn : 1 ≤ n) (G : WeightedCompleteGraph n),
          G.weightBound (n ^ (c * (2 * ℓ + 1))) →
          ∃ res c' traces,
            Executes exec (cliqueToDwisClient ℓ hℓ (n ^ (c * (2 * ℓ + 1))) G) init
              res c' traces ∧
            res = minWeightKClique (2 * ℓ + 1) G ∧
            ((cliqueToLayeredCycleBuildCost ℓ n +
                dwisClientOverhead (cliqueToLayeredCycle ℓ hℓ G) +
                total id traces : ℕ) : ℝ) ≤
              B * (n : ℝ) ^ (((2 * ℓ + 1 : ℕ) : ℝ) - δ) + B

/-- **Theorem (`main.tex:1375-1379`)**: Under `SatisfiesMinWeightCliqueBound exec init` (the Min
Weight `(2ℓ + 1)`-Clique Hypothesis), for every `ε > 0`, `C₀ ≥ 0`, and potential `pot` with
`pot emptyDwisState init = 0`, no `StateTransitionImpl dwisSpec exec` can achieve `O(n ^ (1 - ε))`
amortized update and query cost for `DWIS`. -/
theorem theorem_dwis_lower_bound {C : Type} {exec : Execution dwisSpec C ℕ}
    (impl : StateTransitionImpl dwisSpec exec) (init : C)
    (hinit : impl.rep emptyDwisState init)
    (hHyp : SatisfiesMinWeightCliqueBound exec init) :
    ∀ (ε C₀ : ℝ), 0 < ε → 0 ≤ C₀ →
      ∀ (pot : DwisState → C → ℕ), pot emptyDwisState init = 0 →
        ¬ Amortized impl id pot
            (fun st _ => Nat.ceil (C₀ * ((st.intervals.card + 1 : ℕ) : ℝ) ^ (1 - ε))) := by
  intro ε C₀ hε hC₀ pot hpot0 hAmort
  obtain ⟨c, _, hc⟩ := hHyp
  obtain ⟨ℓ, hℓ, δ, B, hδ, hB, hsolve⟩ :=
    dwis_sublinear_gives_subcubic_clique hε hC₀ impl init hinit pot hpot0 hAmort
  exact hc ℓ hℓ δ B hδ hB fun n hn G hW => hsolve n hn (n ^ (c * (2 * ℓ + 1))) G hW

/-! ### Concrete Non-Vacuity Witness for `SatisfiesMinWeightCliqueBound` -/

/-- Step function for the standard `O(|S|)`-query static-DP `DWIS` implementation: updates take
cost `1` and each query takes cost `st.intervals.card + 1`. -/
@[expose] def linearQueryDwisStep (st : DwisState) : (o : DwisOp) → StepResult DwisState ℕ o.Result
  | .insert I w => ⟨(dwisStep st (.insert I w)).1, (), 1⟩
  | .delete I => ⟨(dwisStep st (.delete I)).1, (), 1⟩
  | .query => ⟨st, optWIS st.intervals st.weight, st.intervals.card + 1⟩

/-- Concrete `StateTransitionImpl dwisSpec` charging `O(|S|)` per query and `1` per update. -/
@[expose] def linearQueryDwisImpl :
    StateTransitionImpl dwisSpec (Execution.ofStep linearQueryDwisStep) :=
  StateTransitionImpl.ofStep (D := dwisSpec) Eq linearQueryDwisStep fun {st c} o hr _ => by
    subst hr
    cases o <;> exact ⟨rfl, rfl⟩

/-- Lower bound on `linearQueryDwisStep` execution cost across `layeredCycleLoop`. -/
private theorem linearQuery_loop_cost_ge {k n₀ : ℕ} (hk : 1 ≤ k) (H : LayeredCircleGraph k n₀)
    (W : ℕ) (ss : List (Fin n₀)) (acc : ℕ) (st : DwisState)
    (hst_int : st.intervals = ((baseIntervalPairs H W).map Prod.fst).toFinset)
    (hst_wt : ∀ p u v w, H.edge ⟨p.1, by omega⟩ u v = some w →
      st.weight (midInterval p u v) = midWeight k n₀ W p u v w) :
    let hist := dwisSpec.clientHistory st (layeredCycleLoop hk H W ss acc)
    ss.length * (baseIntervalPairs H W).length ≤
      dwisSpec.totalCost
        (fun s o => match o with | .query => s.intervals.card + 1 | _ => 1) st hist := by
  set costFn : DwisState → DwisOp → ℕ :=
    fun s o => match o with | .query => s.intervals.card + 1 | _ => 1
  have hbase_card : ((baseIntervalPairs H W).map Prod.fst).toFinset.card =
      (baseIntervalPairs H W).length := by
    rw [List.toFinset_card_of_nodup (nodup_map_fst_baseIntervalPairs H W), List.length_map]
  induction ss generalizing acc st with
  | nil => simp [layeredCycleLoop, StateTransitionSpec.clientHistory]
  | cons s rest ih =>
    set closePs := closeIntervalPairs hk H W s
    set st1 : DwisState := ⟨insert (anchorInterval s) st.intervals,
      Function.update st.weight (anchorInterval s) (anchorWeight k W s)⟩
    obtain ⟨hins_int, hins_keep, hins_set, _, _⟩ := dwisInsertList_spec closePs st1
    set st2 := dwisSpec.clientState st1 (dwisInsertList closePs)
    set hist_ins := dwisSpec.clientHistory st1 (dwisInsertList closePs)
    set ans := optWIS st2.intervals st2.weight
    set st3 : DwisState := ⟨st2.intervals.erase (anchorInterval s), st2.weight⟩
    obtain ⟨hdel_int, hdel_wt, _, _⟩ := dwisDeleteList_spec (closePs.map Prod.fst) st3
    set st4 := dwisSpec.clientState st3 (dwisDeleteList (closePs.map Prod.fst))
    set hist_del := dwisSpec.clientHistory st3 (dwisDeleteList (closePs.map Prod.fst))
    have hst2_int : st2.intervals = layeredIntervalSet hk H W s := by
      rw [hins_int]; dsimp only [st1]; rw [hst_int, layeredIntervalSet_eq]; ext I
      simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hclose_not_mid : ∀ (p : Fin (k - 1)) (u v : Fin n₀),
        midInterval (k := k) p u v ∉ closePs.map Prod.fst := by
      intro p u v hmem; rw [List.mem_map] at hmem
      obtain ⟨x, hx, hxI⟩ := hmem; rw [mem_closeIntervalPairs_iff] at hx
      obtain ⟨u', w', _, rfl⟩ := hx; exact midInterval_ne_closeInterval hk p u v u' hxI.symm
    have hst4_int : st4.intervals = ((baseIntervalPairs H W).map Prod.fst).toFinset := by
      rw [hdel_int]; dsimp only [st3]; rw [hst2_int, layeredIntervalSet_eq]; ext I
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_union,
        List.mem_toFinset]
      constructor
      · rintro ⟨⟨hne, hI⟩, hnot⟩
        rcases hI with rfl | hbase | hcl
        · exact absurd rfl hne
        · exact hbase
        · exact absurd hcl hnot
      · intro hbase
        have hbase' := hbase
        rw [List.mem_map] at hbase'
        obtain ⟨x, hx, hxI⟩ := hbase'
        rw [mem_baseIntervalPairs_iff] at hx
        obtain ⟨p, u, v, w, _, rfl⟩ := hx
        have hIeq : I = midInterval p u v := hxI.symm
        rw [hIeq]
        exact ⟨⟨(anchorInterval_ne_midInterval s p u v).symm, Or.inr (Or.inl (hIeq ▸ hbase))⟩,
          hclose_not_mid p u v⟩
    have hst4_wt : ∀ p u v w, H.edge ⟨p.1, by omega⟩ u v = some w →
        st4.weight (midInterval p u v) = midWeight k n₀ W p u v w := by
      rw [hdel_wt]
      intro p u v w hw
      rw [hins_keep _ (hclose_not_mid p u v)]
      simp only [st1, Function.update_of_ne (anchorInterval_ne_midInterval s p u v).symm]
      exact hst_wt p u v w hw
    have hih := ih (max acc ans) st4 hst4_int hst4_wt
    have hstep_ins_a : dwisSpec.stepFn st (DwisOp.insert (anchorInterval s) (anchorWeight k W s)) =
        (st1, ()) := rfl
    have hstep_q : dwisSpec.stepFn st2 DwisOp.query = (st2, ans) := rfl
    have hstep_del_a : dwisSpec.stepFn st2 (DwisOp.delete (anchorInterval s)) = (st3, ()) := rfl
    have hhist_eq : dwisSpec.clientHistory st (layeredCycleLoop hk H W (s :: rest) acc) =
        DwisOp.insert (anchorInterval s) (anchorWeight k W s) ::
          (hist_ins ++
            (DwisOp.query :: DwisOp.delete (anchorInterval s) ::
              (hist_del ++
                dwisSpec.clientHistory st4 (layeredCycleLoop hk H W rest (max acc ans))))) := by
      change DwisOp.insert (anchorInterval s) (anchorWeight k W s) ::
          dwisSpec.clientHistory st1
            (dwisInsertList closePs >>= fun _ =>
              PFunctor.FreeM.liftBind DwisOp.query fun ans' =>
                PFunctor.FreeM.liftBind (DwisOp.delete (anchorInterval s)) fun _ =>
                  dwisDeleteList (closePs.map Prod.fst) >>= fun _ =>
                    layeredCycleLoop hk H W rest (max acc ans')) = _
      rw [StateTransitionSpec.clientHistory_bind]
      congr 1; congr 1
      change DwisOp.query :: DwisOp.delete (anchorInterval s) ::
          dwisSpec.clientHistory st3
            (dwisDeleteList (closePs.map Prod.fst) >>= fun _ =>
              layeredCycleLoop hk H W rest (max acc ans)) = _
      rw [StateTransitionSpec.clientHistory_bind]
    have hrun_ins : (dwisSpec.run st1 hist_ins).1 = st2 :=
      dwisSpec.run_runClient (dwisInsertList closePs) st1
    have hrun_del : (dwisSpec.run st3 hist_del).1 = st4 :=
      dwisSpec.run_runClient (dwisDeleteList (closePs.map Prod.fst)) st3
    have hst2_ge : (baseIntervalPairs H W).length ≤ st2.intervals.card := by
      rw [← hbase_card, hst2_int]
      refine Finset.card_le_card fun I hI => ?_
      simp [layeredIntervalSet_eq, hI]
    dsimp only at hih ⊢
    rw [hhist_eq]
    simp only [StateTransitionSpec.totalCost, hstep_ins_a, StateTransitionSpec.totalCost_append,
      hrun_ins, hstep_q, hstep_del_a, hrun_del, List.length_cons]
    have hmul : (rest.length + 1) * (baseIntervalPairs H W).length =
        (baseIntervalPairs H W).length + rest.length * (baseIntervalPairs H W).length := by ring
    omega

/-- Helper: `total id traces` on `linearQueryDwisStep` equals `dwisSpec.totalCost` of the query
cost function. -/
private theorem linearQuery_exec_total_eq {β : Type} (p : dwisSpec.Client β)
    {st c' : DwisState} {res : β} {traces : List ℕ}
    (hexec : Executes (Execution.ofStep linearQueryDwisStep) p st res c' traces) :
    total id traces =
      dwisSpec.totalCost
        (fun s o => match o with | .query => s.intervals.card + 1 | _ => 1)
        st (dwisSpec.clientHistory st p) := by
  induction hexec with
  | pure a c =>
    simp [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient]
  | @call o k c a c₁ trace b c₂ traces ho hes ih =>
    simp only [Execution.ofStep] at ho
    cases o with
    | insert I w =>
      simp only [linearQueryDwisStep, StepResult.mk.injEq] at ho
      obtain ⟨rfl, _, rfl⟩ := ho
      cases a
      simp only [total_cons, id_eq, ih, StateTransitionSpec.clientHistory,
        StateTransitionSpec.runClient, StateTransitionSpec.totalCost]
    | delete I =>
      simp only [linearQueryDwisStep, StepResult.mk.injEq] at ho
      obtain ⟨rfl, _, rfl⟩ := ho
      cases a
      simp only [total_cons, id_eq, ih, StateTransitionSpec.clientHistory,
        StateTransitionSpec.runClient, StateTransitionSpec.totalCost]
    | query =>
      simp only [linearQueryDwisStep, StepResult.mk.injEq] at ho
      obtain ⟨rfl, rfl, rfl⟩ := ho
      simp only [total_cons, id_eq, ih, StateTransitionSpec.clientHistory,
        StateTransitionSpec.runClient, StateTransitionSpec.totalCost]
      rfl

/-- **Non-vacuity witness for `SatisfiesMinWeightCliqueBound` and `theorem_dwis_lower_bound`**:
the concrete `O(|S|)`-query implementation `linearQueryDwisImpl` unconditionally satisfies
`SatisfiesMinWeightCliqueBound (Execution.ofStep linearQueryDwisStep) emptyDwisState`. -/
theorem linearQueryDwisImpl_satisfies_bound :
    SatisfiesMinWeightCliqueBound (Execution.ofStep linearQueryDwisStep) emptyDwisState := by
  refine ⟨2, by omega, ?_⟩
  intro ℓ hℓ δ B hδ hB hall
  -- Choose `n` large enough that `n ≥ max (2 * ℓ) 2` and `(n : ℝ) ^ δ' > 2 * B + 1` where
  -- `δ' = min δ 1`.
  set δ' := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hδ'_le_1 : δ' ≤ 1 := min_le_right _ _
  have h2_gt1 : (1 : ℝ) < (2 : ℝ) ^ δ' := Real.one_lt_rpow one_lt_two hδ'_pos
  set a : ℝ := (2 : ℝ) ^ δ' - 1
  have ha_pos : 0 < a := sub_pos.mpr h2_gt1
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * B + 1) / a)
  have hm_bound : 2 * B + 1 < ((2 ^ m : ℕ) : ℝ) ^ δ' := by
    have h1 : 2 * B + 1 < 1 + (m : ℝ) * a := by
      have hmul := (div_lt_iff₀ ha_pos).mp hm
      linarith
    have hbern : 1 + (m : ℝ) * a ≤ (1 + a) ^ m := one_add_mul_le_pow (by linarith) m
    have hpow : (1 + a) ^ m = ((2 ^ m : ℕ) : ℝ) ^ δ' := by
      have h1a : 1 + a = (2 : ℝ) ^ δ' := by dsimp only [a]; ring
      rw [h1a, ← Real.rpow_natCast ((2 : ℝ) ^ δ') m, ← Real.rpow_mul (by norm_num),
        mul_comm δ' (m : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      push_cast; rfl
    linarith
  set n : ℕ := max (max (2 * ℓ) 2) (2 ^ m)
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ 2) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hn2ℓ : 2 * ℓ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn2m : 2 ^ m ≤ n := le_max_right _ _
  -- All-1s complete graph `G` satisfies `G.weightBound (n ^ (2 * (2 * ℓ + 1)))`.
  let G : WeightedCompleteGraph n := ⟨fun _ _ => 1, fun _ _ => rfl⟩
  have hW : G.weightBound (n ^ (2 * (2 * ℓ + 1))) := fun _ _ _ =>
    ⟨le_rfl, Nat.one_le_pow _ _ hn1⟩
  obtain ⟨_, c', traces, hexec, _, htime⟩ := hall n hn1 G hW
  -- Compute lower bound on `total id traces`.
  set W := n ^ (2 * (2 * ℓ + 1))
  set H := cliqueToLayeredCycle ℓ hℓ G
  have htot_eq := linearQuery_exec_total_eq (cliqueToDwisClient ℓ hℓ W G) hexec
  have hcli_eq : cliqueToDwisClient ℓ hℓ W G =
      layeredCycleDwisClient (by omega) H (ℓ * W) := by
    simp [cliqueToDwisClient, hn1, H]
  rw [hcli_eq] at htot_eq
  set basePs := baseIntervalPairs H (ℓ * W)
  obtain ⟨hbi_int, _, hbi_set, _, _⟩ := dwisInsertList_spec basePs emptyDwisState
  set stBase := dwisSpec.clientState emptyDwisState (dwisInsertList basePs)
  set histBase := dwisSpec.clientHistory emptyDwisState (dwisInsertList basePs)
  have hstBase_int : stBase.intervals = (basePs.map Prod.fst).toFinset := by
    rw [hbi_int, emptyDwisState_intervals]; simp
  have hstBase_wt : ∀ p u v w, H.edge ⟨p.1, by omega⟩ u v = some w →
      stBase.weight (midInterval p u v) = midWeight (2 * ℓ + 1) (n ^ ℓ) (ℓ * W) p u v w := by
    intro p u v w hw
    exact hbi_set (nodup_map_fst_baseIntervalPairs H (ℓ * W)) _
      ((mem_baseIntervalPairs_iff H (ℓ * W) _).mpr ⟨p, u, v, w, hw, rfl⟩)
  have hloop_lb := linearQuery_loop_cost_ge (by omega) H (ℓ * W) (List.finRange (n ^ ℓ)) 0
    stBase hstBase_int hstBase_wt
  have hhist_eq :
      dwisSpec.clientHistory emptyDwisState (layeredCycleDwisClient (by omega) H (ℓ * W)) =
      histBase ++ dwisSpec.clientHistory stBase
        (layeredCycleLoop (by omega) H (ℓ * W) (List.finRange (n ^ ℓ)) 0) := by
    unfold layeredCycleDwisClient
    rw [StateTransitionSpec.clientHistory_bind, StateTransitionSpec.clientHistory_bind]
    have hnil : ∀ (st : DwisState) (b : ℕ),
        dwisSpec.clientHistory st
          (if cycleThreshold (2 * ℓ + 1) (n ^ ℓ) (ℓ * W) ≤ b then
            PFunctor.FreeM.pure (some (cycleThreshold (2 * ℓ + 1) (n ^ ℓ) (ℓ * W) +
              (2 * ℓ + 1) * (ℓ * W) - b))
          else PFunctor.FreeM.pure none) = [] := fun st b => by
      split_ifs <;> rfl
    rw [hnil, List.append_nil]
  have hrunBase : (dwisSpec.run emptyDwisState histBase).1 = stBase :=
    dwisSpec.run_runClient (dwisInsertList basePs) emptyDwisState
  have htrace_ge_loop : n ^ ℓ * basePs.length ≤ total id traces := by
    rw [htot_eq, hhist_eq, StateTransitionSpec.totalCost_append, hrunBase]
    have hlen_fr : (List.finRange (n ^ ℓ)).length = n ^ ℓ := List.length_finRange
    rw [hlen_fr] at hloop_lb
    dsimp only [basePs] at hloop_lb ⊢
    omega
  -- Show `basePs.length = 2 * ℓ * n * (n - 1) ^ ℓ` (since `H.edge` is independent of layer `p`).
  have hbase_ge : 2 * ℓ * n * (n - 1) ^ ℓ ≤ basePs.length := by
    have hlayer_card : ∀ (p₁ p₂ : Fin (2 * ℓ + 1)),
        (H.edgeSet.filter (fun e => e.1 = p₁)).card =
        (H.edgeSet.filter (fun e => e.1 = p₂)).card := by
      intro p₁ p₂
      refine Finset.card_bij (fun e _ => (p₂, e.2.1, e.2.2)) ?_ ?_ ?_
      · intro ⟨p, u, v⟩ he
        rw [Finset.mem_filter, LayeredCircleGraph.mem_edgeSet_iff] at he ⊢
        exact ⟨he.1, rfl⟩
      · intro ⟨p, u₁, v₁⟩ h₁ ⟨p', u₂, v₂⟩ h₂ heq
        rw [Finset.mem_filter] at h₁ h₂
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (h₁.2.trans h₂.2.symm) (Prod.ext heq.2.1 heq.2.2)
      · intro ⟨p, u, v⟩ he
        rw [Finset.mem_filter, LayeredCircleGraph.mem_edgeSet_iff] at he
        refine ⟨(p₁, u, v), ?_, by simp [← he.2]⟩
        rw [Finset.mem_filter, LayeredCircleGraph.mem_edgeSet_iff]
        exact ⟨he.1, rfl⟩
    have htot_eq_sum : H.numEdges =
        ∑ p : Fin (2 * ℓ + 1), (H.edgeSet.filter (fun e => e.1 = p)).card := by
      rw [LayeredCircleGraph.numEdges_eq_card, ← Finset.card_biUnion]
      · congr 1; ext e; simp
      · intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro e h1 h2
        rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    have hlast_card : (2 * ℓ + 1) *
        (H.edgeSet.filter (fun e => e.1 = ⟨2 * ℓ, by omega⟩)).card =
        (2 * ℓ + 1) * (n * (n - 1) ^ ℓ) := by
      calc (2 * ℓ + 1) * (H.edgeSet.filter (fun e => e.1 = ⟨2 * ℓ, by omega⟩)).card
          = ∑ p : Fin (2 * ℓ + 1), (H.edgeSet.filter (fun e => e.1 = p)).card := by
            rw [Finset.sum_congr rfl fun p _ => hlayer_card p ⟨2 * ℓ, by omega⟩]
            simp
        _ = H.numEdges := htot_eq_sum.symm
        _ = (2 * ℓ + 1) * n * (n - 1) ^ ℓ := cliqueToLayeredCycle_numEdges ℓ hℓ G
        _ = (2 * ℓ + 1) * (n * (n - 1) ^ ℓ) := by ring
    have hlast_eq : (H.edgeSet.filter (fun e => e.1 = ⟨2 * ℓ, by omega⟩)).card =
        n * (n - 1) ^ ℓ := Nat.eq_of_mul_eq_mul_left (by omega) hlast_card
    have hbase_eq : basePs.length =
        (H.edgeSet.filter (fun e => e.1.1 < 2 * ℓ)).card :=
      baseIntervalPairs_length_eq_filter_lt H (ℓ * W)
    have hdisj : Disjoint (H.edgeSet.filter (fun e => e.1.1 < 2 * ℓ))
        (H.edgeSet.filter (fun e => e.1 = ⟨2 * ℓ, by omega⟩)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      have := congrArg Fin.val h2.2; dsimp only at this; omega
    have hpart : (H.edgeSet.filter (fun e => e.1.1 < 2 * ℓ)).card +
        (H.edgeSet.filter (fun e => e.1 = ⟨2 * ℓ, by omega⟩)).card = H.numEdges := by
      rw [← Finset.card_union_of_disjoint hdisj, LayeredCircleGraph.numEdges_eq_card]
      congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        have hp := e.1.2
        by_cases hlt : e.1.1 < 2 * ℓ
        · exact Or.inl ⟨he, hlt⟩
        · exact Or.inr ⟨he, Fin.ext (by dsimp only; omega)⟩
    have hnumE : H.numEdges = (2 * ℓ + 1) * n * (n - 1) ^ ℓ :=
      cliqueToLayeredCycle_numEdges ℓ hℓ G
    have hring : (2 * ℓ + 1) * n * (n - 1) ^ ℓ = 2 * ℓ * n * (n - 1) ^ ℓ + n * (n - 1) ^ ℓ := by
      ring
    omega
  -- Bernoulli: since `2 * ℓ ≤ n`, `((n - 1 : ℝ) / n) ^ ℓ ≥ 1 - ℓ / n ≥ 1 / 2`, so `2 * (n - 1)^ℓ ≥
  -- n^ℓ`.
  have hbern_n : (n : ℝ) ^ ℓ ≤ 2 * ((n - 1 : ℕ) : ℝ) ^ ℓ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have h1 : (1 : ℝ) - (ℓ : ℝ) / (n : ℝ) ≤ (1 + (-(1 / (n : ℝ)))) ^ ℓ := by
      have hge : (-2 : ℝ) ≤ -(1 / (n : ℝ)) := by
        have : (1 : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn1) (le_of_lt hn_pos)
        linarith
      have hb := one_add_mul_le_pow hge ℓ
      have hmul_eq : (ℓ : ℝ) * (-(1 / (n : ℝ))) = -((ℓ : ℝ) / (n : ℝ)) := by ring
      linarith
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (ℓ : ℝ) / (n : ℝ) := by
      have hle : (ℓ : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
        have : (2 * ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2ℓ
        linarith
      linarith
    have hfrac : 1 + (-(1 / (n : ℝ))) = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [hsub, sub_div, div_self (ne_of_gt hn_pos)]; ring
    rw [hfrac, div_pow] at h1
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ℓ := pow_pos hn_pos ℓ
    have hmul := (le_div_iff₀ hpow_pos).mp (hhalf.trans h1)
    linarith
  have htrace_ge_nk : (n : ℝ) ^ (2 * ℓ + 1) ≤ (total id traces : ℝ) := by
    have h1 : (n : ℝ) ^ ℓ * (2 * (ℓ : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ ℓ) ≤
        (total id traces : ℝ) := by
      have hnat : n ^ ℓ * (2 * ℓ * n * (n - 1) ^ ℓ) ≤ total id traces :=
        le_trans (Nat.mul_le_mul_left _ hbase_ge) htrace_ge_loop
      exact_mod_cast hnat
    have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hstep : (n : ℝ) ^ (2 * ℓ + 1) ≤
        (n : ℝ) ^ ℓ * (2 * (ℓ : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ ℓ) := by
      have hpow_eq : (n : ℝ) ^ (2 * ℓ + 1) = (n : ℝ) ^ ℓ * ((n : ℝ) * (n : ℝ) ^ ℓ) := by
        rw [show 2 * ℓ + 1 = ℓ + (ℓ + 1) by omega, pow_add, pow_succ']
      rw [hpow_eq]
      have hinner : (n : ℝ) * (n : ℝ) ^ ℓ ≤ (ℓ : ℝ) * ((n : ℝ) * (2 * ((n - 1 : ℕ) : ℝ) ^ ℓ)) := by
        have ha : (n : ℝ) * (n : ℝ) ^ ℓ ≤ (n : ℝ) * (2 * ((n - 1 : ℕ) : ℝ) ^ ℓ) :=
          mul_le_mul_of_nonneg_left hbern_n (by positivity)
        exact ha.trans (le_mul_of_one_le_left (by positivity) hℓ_ge1)
      have hr : (ℓ : ℝ) * ((n : ℝ) * (2 * ((n - 1 : ℕ) : ℝ) ^ ℓ)) =
          2 * (ℓ : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ ℓ := by ring
      rw [hr] at hinner
      exact mul_le_mul_of_nonneg_left hinner (by positivity)
    exact hstep.trans h1
  -- Contradict `htime`!
  set k : ℝ := ((2 * ℓ + 1 : ℕ) : ℝ)
  have hn_ge1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge1_r
  have h1_le_kd' : (1 : ℝ) ≤ (n : ℝ) ^ (k - δ') := by
    refine Real.one_le_rpow hn_ge1_r ?_
    push_cast [k]
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hkd_le : (n : ℝ) ^ (k - δ) ≤ (n : ℝ) ^ (k - δ') :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1_r (by linarith)
  have hnd'_gt : 2 * B + 1 < (n : ℝ) ^ δ' := by
    have hle : ((2 ^ m : ℕ) : ℝ) ^ δ' ≤ (n : ℝ) ^ δ' :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn2m) (le_of_lt hδ'_pos)
    linarith
  have hrhs_lt : B * (n : ℝ) ^ (k - δ) + B < (n : ℝ) ^ (2 * ℓ + 1) := by
    have h1 : B * (n : ℝ) ^ (k - δ) + B ≤ (2 * B + 1) * (n : ℝ) ^ (k - δ') := by
      have hB1 : B * (n : ℝ) ^ (k - δ) ≤ B * (n : ℝ) ^ (k - δ') :=
        mul_le_mul_of_nonneg_left hkd_le hB
      have hB2 : B ≤ B * (n : ℝ) ^ (k - δ') := le_mul_of_one_le_right hB h1_le_kd'
      nlinarith
    have h2 : (2 * B + 1) * (n : ℝ) ^ (k - δ') < (n : ℝ) ^ δ' * (n : ℝ) ^ (k - δ') :=
      mul_lt_mul_of_pos_right hnd'_gt (by positivity)
    have h3 : (n : ℝ) ^ δ' * (n : ℝ) ^ (k - δ') = (n : ℝ) ^ (2 * ℓ + 1) := by
      rw [← Real.rpow_add hn_pos_r, add_sub_cancel, Real.rpow_natCast]
    linarith
  have htrace_le_total : (total id traces : ℝ) ≤
      ((cliqueToLayeredCycleBuildCost ℓ n + dwisClientOverhead H + total id traces : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_add_left _ _)
  linarith

end ConditionalLowerBound

end Papers.arxiv_2203_14310

