module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Kelly, Barak A. Pearlmutter, Phil
   Maguire, "Concurrent Robin Hood Hashing", arXiv:1809.04339v2,
   https://arxiv.org/abs/1809.04339v2. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_04339.Progress
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Progress Lower Bounds, Starvation, and Blocking `K-CAS` Parameterization

This module complements `Progress.lean` by formalizing the negative progress results and
fixed-capacity bounds of Section 3.5 ("Progress", `main.tex:501-502`) and Section 4.3 ("Future
Work", `main.tex:577`) of Kelly, Pearlmutter, and Maguire's *Concurrent Robin Hood Hashing*.

## Main definitions

* `Papers.arxiv_1809_04339.BlockingKCasState`,
  `Papers.arxiv_1809_04339.blockingKCasStep`,
  `Papers.arxiv_1809_04339.blockingKCasRobinHoodSystem`: concurrent Robin Hood hash table
  parameterized by a blocking (lock-based) `K-CAS` primitive (`main.tex:502`).

## Main results

* `Papers.arxiv_1809_04339.robinHood_add_full_diverges`: concrete reachable full-table state in
  which `Add` of an absent key diverges in solo execution (`main.tex:577`).
* `Papers.arxiv_1809_04339.robinHood_not_isWaitFree`: concrete starvation witness under coarse
  sharded timestamps (`main.tex:502`), strictly separating lock-freedom from wait-freedom.
* `Papers.arxiv_1809_04339.blockingKCasRobinHood_not_isObstructionFree`: under blocking `K-CAS`,
  the hash table is blocking (`¬ IsObstructionFree`, `main.tex:502`).
-/

public section

namespace Papers.arxiv_1809_04339

open Cslib.Distributed.ConcurrentObjects

universe u

private theorem soloIter_add {P : Type u} (sys : ProgressSystem P) (s : sys.State) (p : P)
    (a b : ℕ) : sys.soloIter s p (a + b) = sys.soloIter (sys.soloIter s p a) p b := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [Nat.add_succ, ProgressSystem.soloIter_succ, ih]

/-! ### Full-Table Solo Divergence of `Add` (Section 4.3, Future Work) -/

/-- **Fixed-capacity divergence witness** (`main.tex:577`): without table resizing, when a table of
capacity `n = 2` is filled with keys `0` and `1` (under `K = Fin 3`), invoking `Add 2` reaches a
configuration from which `Add 2` diverges in solo execution. -/
theorem robinHood_add_full_diverges :
    let hash : Fin 3 → Fin 2 := fun k => ⟨k.val % 2, by omega⟩
    let shard : Fin 2 → Fin 2 := id
    let sys := robinHoodSystem (Fin 1) (Fin 3) (Fin 2) 2 hash shard
    ∃ s : RobinHoodState (Fin 1) (Fin 3) (Fin 2) 2,
      sys.Reachable s ∧
      sys.Active s 0 ∧
      ∀ k : ℕ, (sys.step (sys.soloIter s 0 k) 0).2 = false := by
  let hash : Fin 3 → Fin 2 := fun k => ⟨k.val % 2, by omega⟩
  let shard : Fin 2 → Fin 2 := id
  let sys := robinHoodSystem (Fin 1) (Fin 3) (Fin 2) 2 hash shard
  have hstep : ∀ {st st' : RobinHoodState (Fin 1) (Fin 3) (Fin 2) 2},
      sys.Reachable st → st.threads 0 ≠ .idle →
      (robinHoodStep hash shard st 0).1 = st' → sys.Reachable st' := fun hr ha he =>
    he ▸ hr.step (lbl := .exec 0 (robinHoodStep hash shard _ 0).2) ⟨ha, rfl⟩
  let mkSt (tab : Fin 2 → Option (Fin 3)) (ts : Fin 2 → ℕ)
      (ph : RobinHoodPhase (Fin 3) (Fin 2) 2)
      (h : History (Fin 1) (fun _ : Unit => SetOp (Fin 3)) (fun _ : Unit => SetResp)) :
      RobinHoodState (Fin 1) (Fin 3) (Fin 2) 2 :=
    { table := tab, timestamps := ts, threads := fun _ => ph, history := h }
  have hth0 : ∀ tab ts ph h, (mkSt tab ts ph h).threads 0 = ph := fun _ _ _ _ => rfl
  let t0 : Fin 2 → Option (Fin 3) := fun _ => none
  let t1 : Fin 2 → Option (Fin 3) := fun i => if i.val = 0 then some 0 else none
  let t2 : Fin 2 → Option (Fin 3) := fun i => if i.val = 0 then some 0 else some 1
  let ts0 : Fin 2 → ℕ := fun _ => 0
  let ts1 : Fin 2 → ℕ := fun i => if i.val = 0 then 1 else 0
  let ts2 : Fin 2 → ℕ := fun _ => 1
  let h0i : History (Fin 1) (fun _ : Unit => SetOp (Fin 3)) (fun _ : Unit => SetResp) :=
    [Event.inv 0 () (.add 0)]
  let h1 := h0i ++ [Event.resp 0 () (.addRet true)]
  have hr1 : sys.Reachable (mkSt t1 ts1 .idle h1) := by
    have ha0 : sys.Reachable (mkSt t0 ts0 (.addReadTs 0 0 0 0 [] [] []) h0i) := by
      have h := (ProgressSystem.Reachable.init sys).step (lbl := .invoke 0)
        ⟨rfl, Or.inr (Or.inl ⟨0, rfl⟩)⟩
      have he : { sys.init with
          threads := Function.update sys.init.threads 0 (.addReadTs 0 0 0 0 [] [] [])
          history := sys.init.history ++ [Event.inv 0 () (.add 0)] } =
          mkSt t0 ts0 (.addReadTs 0 0 0 0 [] [] []) h0i := by
        apply RobinHoodState.ext <;> first | rfl | (funext i; fin_cases i; rfl)
      exact he ▸ h
    have ha1 : sys.Reachable (mkSt t0 ts0 (.addLoad 0 0 0 0 [(⟨0, by omega⟩, 0)] [] []) h0i) :=
      hstep ha0 (by simp [mkSt]) (by
        rw [robinHoodStep_addReadTs hash shard (hth0 _ _ _ _)]
        apply RobinHoodState.ext
        · rfl
        · rfl
        · funext i; fin_cases i
          simp [mkSt, ts0, advance_eq_add, hash, shard]
        · rfl)
    have ha2 : sys.Reachable (mkSt t0 ts0
        (.addKCas 0 ⟨[(⟨0, by omega⟩, none, some 0)], [(⟨0, by omega⟩, 0, 1)]⟩) h0i) :=
      hstep ha1 (by simp [mkSt]) (by
        rw [robinHoodStep_addLoad hash shard (hth0 _ _ _ _)]
        apply RobinHoodState.ext
        · rfl
        · rfl
        · funext i; fin_cases i
          simp [mkSt, t0, advance_eq_add, hash, shard]
        · rfl)
    have ha3 : sys.Reachable (mkSt t1 ts1 (.returning (.addRet true)) h0i) := by
      refine hstep ha2 (by simp [mkSt]) ?_
      rw [robinHoodStep_addKCas hash shard (hth0 _ _ _ _)]
      apply RobinHoodState.ext
      · funext i; fin_cases i <;> simp [mkSt, t0, t1, ts0]
      · funext i; fin_cases i <;> simp [mkSt, t0, ts0, ts1]
      · funext i; fin_cases i; simp [mkSt, t0, ts0]
      · simp [mkSt, t0, ts0]
    refine hstep ha3 (by simp [mkSt]) ?_
    rw [robinHoodStep_returning hash shard (hth0 _ _ _ _)]
    apply RobinHoodState.ext
    · rfl
    · rfl
    · funext i; fin_cases i; simp [mkSt]
    · simp [mkSt, h1]
  let h1i := h1 ++ [Event.inv 0 () (.add 1)]
  let h2 := h1i ++ [Event.resp 0 () (.addRet true)]
  have hr2 : sys.Reachable (mkSt t2 ts2 .idle h2) := by
    have ha0 : sys.Reachable (mkSt t1 ts1 (.addReadTs 1 1 0 0 [] [] []) h1i) := by
      have h := hr1.step (lbl := .invoke 0) ⟨rfl, Or.inr (Or.inl ⟨1, rfl⟩)⟩
      have he : { mkSt t1 ts1 .idle h1 with
          threads := Function.update (mkSt t1 ts1 .idle h1).threads 0 (.addReadTs 1 1 0 0 [] [] [])
          history := (mkSt t1 ts1 .idle h1).history ++ [Event.inv 0 () (.add 1)] } =
          mkSt t1 ts1 (.addReadTs 1 1 0 0 [] [] []) h1i := by
        apply RobinHoodState.ext <;> first | rfl | (funext i; fin_cases i; rfl)
      exact he ▸ h
    have ha1 : sys.Reachable (mkSt t1 ts1 (.addLoad 1 1 0 0 [(⟨1, by omega⟩, 0)] [] []) h1i) :=
      hstep ha0 (by simp [mkSt]) (by
        rw [robinHoodStep_addReadTs hash shard (hth0 _ _ _ _)]
        apply RobinHoodState.ext
        · rfl
        · rfl
        · funext i; fin_cases i
          simp [mkSt, t1, ts1, advance_eq_add, hash, shard]
        · rfl)
    have ha2 : sys.Reachable (mkSt t1 ts1
        (.addKCas 1 ⟨[(⟨1, by omega⟩, none, some 1)], [(⟨1, by omega⟩, 0, 1)]⟩) h1i) :=
      hstep ha1 (by simp [mkSt]) (by
        rw [robinHoodStep_addLoad hash shard (hth0 _ _ _ _)]
        apply RobinHoodState.ext
        · rfl
        · rfl
        · funext i; fin_cases i
          simp [mkSt, t1, ts1, advance_eq_add, hash, shard]
        · rfl)
    have ha3 : sys.Reachable (mkSt t2 ts2 (.returning (.addRet true)) h1i) := by
      refine hstep ha2 (by simp [mkSt]) ?_
      rw [robinHoodStep_addKCas hash shard (hth0 _ _ _ _)]
      apply RobinHoodState.ext
      · funext i; fin_cases i <;> simp [mkSt, t1, t2, ts1]
      · funext i; fin_cases i <;> simp [mkSt, t1, ts1, ts2]
      · funext i; fin_cases i; simp [mkSt, t1, ts1]
      · simp [mkSt, t1, ts1]
    refine hstep ha3 (by simp [mkSt]) ?_
    rw [robinHoodStep_returning hash shard (hth0 _ _ _ _)]
    apply RobinHoodState.ext
    · rfl
    · rfl
    · funext i; fin_cases i; simp [mkSt]
    · simp [mkSt, h2]
  let h3i := h2 ++ [Event.inv 0 () (.add 2)]
  let sFull := mkSt t2 ts2 (.addReadTs 2 2 0 0 [] [] []) h3i
  have hrFull : sys.Reachable sFull := by
    have h := hr2.step (lbl := .invoke 0) ⟨rfl, Or.inr (Or.inl ⟨2, rfl⟩)⟩
    have he : { mkSt t2 ts2 .idle h2 with
        threads := Function.update (mkSt t2 ts2 .idle h2).threads 0 (.addReadTs 2 2 0 0 [] [] [])
        history := (mkSt t2 ts2 .idle h2).history ++ [Event.inv 0 () (.add 2)] } = sFull := by
      apply RobinHoodState.ext <;> first | rfl | (funext i; fin_cases i; rfl)
    exact he ▸ h
  let c0 := sFull
  let c1 := mkSt t2 ts2 (.addLoad 2 2 0 0 [(⟨0, by omega⟩, 1)] [] []) h3i
  let c2 := mkSt t2 ts2 (.addReadTs 2 2 1 1 [(⟨0, by omega⟩, 1)] [] []) h3i
  let c3 := mkSt t2 ts2 (.addLoad 2 2 1 1 [(⟨0, by omega⟩, 1), (⟨1, by omega⟩, 1)] [] []) h3i
  let c4 := mkSt t2 ts2
    (.addReadTs 2 1 2 1 [(⟨0, by omega⟩, 1), (⟨1, by omega⟩, 1)]
      [⟨1, by omega⟩] [(⟨1, by omega⟩, some 1, some 2)]) h3i
  have hc01 : (robinHoodStep hash shard c0 0).1 = c1 ∧
      (robinHoodStep hash shard c0 0).2 = false := by
    rw [robinHoodStep_addReadTs hash shard (rfl : c0.threads 0 = .addReadTs 2 2 0 0 [] [] [])]
    refine ⟨?_, by simp⟩
    apply RobinHoodState.ext
    · rfl
    · rfl
    · funext i; fin_cases i
      simp [c0, c1, sFull, mkSt, t2, ts2, advance_eq_add, hash, shard]
    · rfl
  have hc12 : (robinHoodStep hash shard c1 0).1 = c2 ∧
      (robinHoodStep hash shard c1 0).2 = false := by
    rw [robinHoodStep_addLoad hash shard
      (rfl : c1.threads 0 = .addLoad 2 2 0 0 [(⟨0, by omega⟩, 1)] [] [])]
    refine ⟨?_, by simp [c1, mkSt, t2, advance_eq_add, hash, dfb_eq_sub_val]⟩
    apply RobinHoodState.ext
    · rfl
    · rfl
    · funext i; fin_cases i
      simp [c1, c2, mkSt, t2, ts2, advance_eq_add, hash, dfb_eq_sub_val]
    · rfl
  have hc23 : (robinHoodStep hash shard c2 0).1 = c3 ∧
      (robinHoodStep hash shard c2 0).2 = false := by
    rw [robinHoodStep_addReadTs hash shard
      (rfl : c2.threads 0 = .addReadTs 2 2 1 1 [(⟨0, by omega⟩, 1)] [] [])]
    refine ⟨?_, by simp⟩
    apply RobinHoodState.ext
    · rfl
    · rfl
    · funext i; fin_cases i
      simp [c2, c3, mkSt, t2, ts2, advance_eq_add, hash, shard, recordShardTs_singleton]
    · rfl
  have hc34 : (robinHoodStep hash shard c3 0).1 = c4 ∧
      (robinHoodStep hash shard c3 0).2 = false := by
    rw [robinHoodStep_addLoad hash shard
      (rfl : c3.threads 0 = .addLoad 2 2 1 1 [(⟨0, by omega⟩, 1), (⟨1, by omega⟩, 1)] [] [])]
    refine ⟨?_, by simp [c3, mkSt, t2, advance_eq_add, hash, dfb_eq_sub_val]⟩
    apply RobinHoodState.ext
    · simp [c3, c4, mkSt, t2, advance_eq_add, hash, dfb_eq_sub_val]
    · simp [c3, c4, mkSt, t2, advance_eq_add, hash, dfb_eq_sub_val]
    · funext i; fin_cases i
      simp [c3, c4, mkSt, t2, ts2, advance_eq_add, hash, shard, dfb_eq_sub_val]
    · simp [c3, c4, mkSt, t2, advance_eq_add, hash, dfb_eq_sub_val]
  have hc40 : (robinHoodStep hash shard c4 0).1 = c0 ∧
      (robinHoodStep hash shard c4 0).2 = false := by
    rw [robinHoodStep_addReadTs hash shard
      (rfl : c4.threads 0 = .addReadTs 2 1 2 1 [(⟨0, by omega⟩, 1), (⟨1, by omega⟩, 1)]
        [⟨1, by omega⟩] [(⟨1, by omega⟩, some 1, some 2)])]
    refine ⟨?_, by simp⟩
    apply RobinHoodState.ext
    · rfl
    · rfl
    · funext i; fin_cases i
      simp [c4, c0, sFull, mkSt]
    · rfl
  have hcyc : sys.soloIter sFull 0 5 = sFull := by
    change (robinHoodStep hash shard (robinHoodStep hash shard (robinHoodStep hash shard
      (robinHoodStep hash shard (robinHoodStep hash shard c0 0).1 0).1 0).1 0).1 0).1 = c0
    rw [hc01.1, hc12.1, hc23.1, hc34.1, hc40.1]
  have hmul : ∀ q : ℕ, sys.soloIter sFull 0 (5 * q) = sFull := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, soloIter_add sys sFull 0 (5 * q) 5, ih, hcyc]
  refine ⟨sFull, hrFull, by simp [sFull, mkSt], fun k => ?_⟩
  have hk_eq : k = 5 * (k / 5) + k % 5 := (Nat.div_add_mod k 5).symm
  rw [hk_eq, soloIter_add sys sFull 0 (5 * (k / 5)) (k % 5), hmul]
  have hmod : k % 5 < 5 := Nat.mod_lt k (by omega)
  interval_cases (k % 5)
  · exact hc01.2
  · change (robinHoodStep hash shard (robinHoodStep hash shard c0 0).1 0).2 = false
    rw [hc01.1]; exact hc12.2
  · change (robinHoodStep hash shard (robinHoodStep hash shard
      (robinHoodStep hash shard c0 0).1 0).1 0).2 = false
    rw [hc01.1, hc12.1]; exact hc23.2
  · change (robinHoodStep hash shard (robinHoodStep hash shard (robinHoodStep hash shard
      (robinHoodStep hash shard c0 0).1 0).1 0).1 0).2 = false
    rw [hc01.1, hc12.1, hc23.1]; exact hc34.2
  · change (robinHoodStep hash shard (robinHoodStep hash shard (robinHoodStep hash shard
      (robinHoodStep hash shard (robinHoodStep hash shard c0 0).1 0).1 0).1 0).1 0).2 = false
    rw [hc01.1, hc12.1, hc23.1, hc34.1]; exact hc40.2

/-! ### Starvation Under Coarse Sharded Timestamps (`¬ IsWaitFree`, Section 3.5) -/

private def starveHash : Fin 2 → Fin 3 := fun k => ⟨k.val, by omega⟩
private def starveShard : Fin 3 → Fin 2 := fun i => ⟨i.val / 2, by omega⟩

private def starveCycleEvs :
    History (Fin 2) (fun _ : Unit => SetOp (Fin 2)) (fun _ : Unit => SetResp) :=
  [Event.inv 1 () (.add 1), Event.resp 1 () (.addRet true),
   Event.inv 1 () (.remove 1), Event.resp 1 () (.removeRet true)]

private def starveHist :
    ℕ → History (Fin 2) (fun _ : Unit => SetOp (Fin 2)) (fun _ : Unit => SetResp)
  | 0 => [Event.inv 0 () (.contains 0)]
  | q + 1 => starveHist q ++ starveCycleEvs

private def starveTab0 : Fin 3 → Option (Fin 2) := fun _ => none
private def starveTab1 : Fin 3 → Option (Fin 2) := fun i => if i.val = 1 then some 1 else none

private def starveMk (tab : Fin 3 → Option (Fin 2)) (ts : ℕ)
    (ph0 ph1 : RobinHoodPhase (Fin 2) (Fin 2) 3)
    (h : History (Fin 2) (fun _ : Unit => SetOp (Fin 2)) (fun _ : Unit => SetResp)) :
    RobinHoodState (Fin 2) (Fin 2) (Fin 2) 3 :=
  { table := tab
    timestamps := fun sh => if sh.val = 0 then ts else 0
    threads := fun p => if p = 0 then ph0 else ph1
    history := h }

private def starveStateOf (q : ℕ) : ℕ → RobinHoodState (Fin 2) (Fin 2) (Fin 2) 3
  | 0 => starveMk starveTab0 (2 * q) (.containsReadTs 0 0 []) .idle (starveHist q)
  | 1 => starveMk starveTab0 (2 * q)
      (.containsLoad 0 0 [(⟨0, by omega⟩, 2 * q)]) .idle (starveHist q)
  | 2 => starveMk starveTab0 (2 * q)
      (.containsCheck 0 [(⟨0, by omega⟩, 2 * q)] 0) .idle (starveHist q)
  | 3 => starveMk starveTab0 (2 * q)
      (.containsCheck 0 [(⟨0, by omega⟩, 2 * q)] 0)
      (.addReadTs 1 1 0 0 [] [] []) (starveHist q ++ [Event.inv 1 () (.add 1)])
  | 4 => starveMk starveTab0 (2 * q)
      (.containsCheck 0 [(⟨0, by omega⟩, 2 * q)] 0)
      (.addLoad 1 1 0 0 [(⟨0, by omega⟩, 2 * q)] [] []) (starveHist q ++ [Event.inv 1 () (.add 1)])
  | 5 => starveMk starveTab0 (2 * q)
      (.containsCheck 0 [(⟨0, by omega⟩, 2 * q)] 0)
      (.addKCas 1 ⟨[(⟨1, by omega⟩, none, some 1)], [(⟨0, by omega⟩, 2 * q, 2 * q + 1)]⟩)
      (starveHist q ++ [Event.inv 1 () (.add 1)])
  | 6 => starveMk starveTab1 (2 * q + 1)
      (.containsCheck 0 [(⟨0, by omega⟩, 2 * q)] 0)
      (.returning (.addRet true)) (starveHist q ++ [Event.inv 1 () (.add 1)])
  | 7 => starveMk starveTab1 (2 * q + 1)
      (.containsCheck 0 [(⟨0, by omega⟩, 2 * q)] 0)
      .idle (starveHist q ++ [Event.inv 1 () (.add 1)] ++ [Event.resp 1 () (.addRet true)])
  | 8 => starveMk starveTab1 (2 * q + 1)
      (.containsCheck 0 [(⟨0, by omega⟩, 2 * q)] 0)
      (.removeReadTs 1 0 [])
      (starveHist q ++ [Event.inv 1 () (.add 1)] ++ [Event.resp 1 () (.addRet true)] ++
        [Event.inv 1 () (.remove 1)])
  | 9 => starveMk starveTab1 (2 * q + 1)
      (.containsCheck 0 [(⟨0, by omega⟩, 2 * q)] 0)
      (.removeLoad 1 0 [(⟨1, by omega⟩, 2 * q + 1)])
      (starveHist q ++ [Event.inv 1 () (.add 1)] ++ [Event.resp 1 () (.addRet true)] ++
        [Event.inv 1 () (.remove 1)])
  | 10 => starveMk starveTab1 (2 * q + 1)
      (.containsCheck 0 [(⟨0, by omega⟩, 2 * q)] 0)
      (.removeShuffleReadTs 1 ⟨1, by omega⟩ 0 1 [(⟨0, by omega⟩, 2 * q + 1)] [⟨0, by omega⟩] [])
      (starveHist q ++ [Event.inv 1 () (.add 1)] ++ [Event.resp 1 () (.addRet true)] ++
        [Event.inv 1 () (.remove 1)])
  | 11 => starveMk starveTab1 (2 * q + 1)
      (.containsCheck 0 [(⟨0, by omega⟩, 2 * q)] 0)
      (.removeShuffleLoad 1 ⟨1, by omega⟩ 0 1
        [(⟨0, by omega⟩, 2 * q + 1), (⟨1, by omega⟩, 0)] [⟨0, by omega⟩] [])
      (starveHist q ++ [Event.inv 1 () (.add 1)] ++ [Event.resp 1 () (.addRet true)] ++
        [Event.inv 1 () (.remove 1)])
  | 12 => starveMk starveTab1 (2 * q + 1)
      (.containsCheck 0 [(⟨0, by omega⟩, 2 * q)] 0)
      (.removeKCas 1 ⟨[(⟨1, by omega⟩, some 1, none)],
        [(⟨0, by omega⟩, 2 * q + 1, 2 * q + 2), (⟨1, by omega⟩, 0, 0)]⟩)
      (starveHist q ++ [Event.inv 1 () (.add 1)] ++ [Event.resp 1 () (.addRet true)] ++
        [Event.inv 1 () (.remove 1)])
  | 13 => starveMk starveTab0 (2 * q + 2)
      (.containsCheck 0 [(⟨0, by omega⟩, 2 * q)] 0)
      (.returning (.removeRet true))
      (starveHist q ++ [Event.inv 1 () (.add 1)] ++ [Event.resp 1 () (.addRet true)] ++
        [Event.inv 1 () (.remove 1)])
  | _ => starveMk starveTab0 (2 * q + 2)
      (.containsCheck 0 [(⟨0, by omega⟩, 2 * q)] 0) .idle (starveHist (q + 1))

private def starveState (m : ℕ) : RobinHoodState (Fin 2) (Fin 2) (Fin 2) 3 :=
  starveStateOf (m / 15) (m % 15)

private def starveLabelOf : ℕ → StepLabel (Fin 2)
  | 0 => .exec 0 false
  | 1 => .exec 0 false
  | 2 => .invoke 1
  | 3 => .exec 1 false
  | 4 => .exec 1 false
  | 5 => .exec 1 false
  | 6 => .exec 1 true
  | 7 => .invoke 1
  | 8 => .exec 1 false
  | 9 => .exec 1 false
  | 10 => .exec 1 false
  | 11 => .exec 1 false
  | 12 => .exec 1 false
  | 13 => .exec 1 true
  | _ => .exec 0 false

private def starveLabel (m : ℕ) : StepLabel (Fin 2) :=
  starveLabelOf (m % 15)

private theorem starveMk_threads_0 (tab : Fin 3 → Option (Fin 2)) (ts : ℕ)
    (ph0 ph1 : RobinHoodPhase (Fin 2) (Fin 2) 3)
    (h : History (Fin 2) (fun _ : Unit => SetOp (Fin 2)) (fun _ : Unit => SetResp)) :
    (starveMk tab ts ph0 ph1 h).threads 0 = ph0 :=
  rfl

private theorem starveMk_threads_1 (tab : Fin 3 → Option (Fin 2)) (ts : ℕ)
    (ph0 ph1 : RobinHoodPhase (Fin 2) (Fin 2) 3)
    (h : History (Fin 2) (fun _ : Unit => SetOp (Fin 2)) (fun _ : Unit => SetResp)) :
    (starveMk tab ts ph0 ph1 h).threads 1 = ph1 :=
  rfl

private theorem starve_valid_lo (q r : ℕ) (hr : r < 7) :
    (robinHoodSystem (Fin 2) (Fin 2) (Fin 2) 3 starveHash starveShard).lts.Tr
      (starveStateOf q r) (starveLabelOf r) (starveStateOf q (r + 1)) := by
  interval_cases r
  · refine ⟨by simp [starveStateOf, starveMk], ?_⟩
    simp only [starveStateOf]
    rw [robinHoodSystem_step,
      robinHoodStep_containsReadTs starveHash starveShard (starveMk_threads_0 ..)]
    apply Prod.ext
    · apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;>
          simp [starveMk, starveHash, starveShard, advance_eq_add]
      · rfl
    · rfl
  · refine ⟨by simp [starveStateOf, starveMk], ?_⟩
    simp only [starveStateOf]
    rw [robinHoodSystem_step,
      robinHoodStep_containsLoad starveHash starveShard (starveMk_threads_0 ..)]
    apply Prod.ext
    · apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;> simp [starveMk, starveTab0]
      · rfl
    · simp [starveMk, starveTab0]
  · refine ⟨by simp [starveStateOf, starveMk], Or.inr (Or.inl ⟨1, ?_⟩)⟩
    apply RobinHoodState.ext
    · rfl
    · rfl
    · funext p; fin_cases p <;> simp [starveStateOf, starveMk]
    · rfl
  · refine ⟨by simp [starveStateOf, starveMk], ?_⟩
    simp only [starveStateOf]
    rw [robinHoodSystem_step,
      robinHoodStep_addReadTs starveHash starveShard (starveMk_threads_1 ..)]
    apply Prod.ext
    · apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;>
          simp [starveMk, starveHash, starveShard, advance_eq_add]
      · rfl
    · simp
  · refine ⟨by simp [starveStateOf, starveMk], ?_⟩
    simp only [starveStateOf]
    rw [robinHoodSystem_step,
      robinHoodStep_addLoad starveHash starveShard (starveMk_threads_1 ..)]
    apply Prod.ext
    · apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;>
          simp [starveMk, starveTab0, starveHash, starveShard, advance_eq_add]
      · rfl
    · simp [starveMk, starveTab0]
  · refine ⟨by simp [starveStateOf, starveMk], ?_⟩
    simp only [starveStateOf]
    rw [robinHoodSystem_step,
      robinHoodStep_addKCas starveHash starveShard (starveMk_threads_1 ..)]
    apply Prod.ext
    · apply RobinHoodState.ext
      · funext i; fin_cases i <;> simp [starveMk, starveTab0, starveTab1]
      · funext sh; fin_cases sh <;> simp [starveMk, starveTab0]
      · funext p; fin_cases p <;> simp [starveMk, starveTab0]
      · simp [starveMk, starveTab0]
    · simp [starveMk, starveTab0]
  · refine ⟨by simp [starveStateOf, starveMk], ?_⟩
    simp only [starveStateOf]
    rw [robinHoodSystem_step,
      robinHoodStep_returning starveHash starveShard (starveMk_threads_1 ..)]
    apply Prod.ext
    · apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;> simp [starveMk]
      · rfl
    · rfl

private theorem starve_valid_hi (q r : ℕ) (hr1 : 7 ≤ r) (hr2 : r < 14) :
    (robinHoodSystem (Fin 2) (Fin 2) (Fin 2) 3 starveHash starveShard).lts.Tr
      (starveStateOf q r) (starveLabelOf r) (starveStateOf q (r + 1)) := by
  interval_cases r
  · refine ⟨by simp [starveStateOf, starveMk], Or.inr (Or.inr ⟨1, ?_⟩)⟩
    apply RobinHoodState.ext
    · rfl
    · rfl
    · funext p; fin_cases p <;> simp [starveStateOf, starveMk]
    · rfl
  · refine ⟨by simp [starveStateOf, starveMk], ?_⟩
    simp only [starveStateOf]
    rw [robinHoodSystem_step,
      robinHoodStep_removeReadTs starveHash starveShard (starveMk_threads_1 ..)]
    apply Prod.ext
    · apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;>
          simp [starveMk, starveHash, starveShard, advance_eq_add]
      · rfl
    · rfl
  · refine ⟨by simp [starveStateOf, starveMk], ?_⟩
    simp only [starveStateOf]
    rw [robinHoodSystem_step,
      robinHoodStep_removeLoad starveHash starveShard (starveMk_threads_1 ..)]
    apply Prod.ext
    · apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;>
          simp [starveMk, starveTab1, starveHash, starveShard, advance_eq_add]
      · rfl
    · simp [starveMk, starveTab1, starveHash, advance_eq_add]
  · refine ⟨by simp [starveStateOf, starveMk], ?_⟩
    simp only [starveStateOf]
    rw [robinHoodSystem_step,
      robinHoodStep_removeShuffleReadTs starveHash starveShard (starveMk_threads_1 ..)]
    apply Prod.ext
    · apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;>
          simp [starveMk, starveShard, advance_eq_add, Fin.add_def, recordShardTs_singleton]
      · rfl
    · simp
  · refine ⟨by simp [starveStateOf, starveMk], ?_⟩
    simp only [starveStateOf]
    rw [robinHoodSystem_step,
      robinHoodStep_removeShuffleLoad starveHash starveShard (starveMk_threads_1 ..)]
    apply Prod.ext
    · apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;>
          simp [starveMk, starveTab1, advance_eq_add, Fin.add_def]
      · rfl
    · simp [starveMk, starveTab1, advance_eq_add, Fin.add_def]
  · refine ⟨by simp [starveStateOf, starveMk], ?_⟩
    simp only [starveStateOf]
    rw [robinHoodSystem_step,
      robinHoodStep_removeKCas starveHash starveShard (starveMk_threads_1 ..)]
    apply Prod.ext
    · apply RobinHoodState.ext
      · funext i; fin_cases i <;> simp [starveMk, starveTab0, starveTab1]
      · funext sh; fin_cases sh <;> simp [starveMk, starveTab1]
      · funext p; fin_cases p <;> simp [starveMk, starveTab1]
      · simp [starveMk, starveTab1]
    · simp [starveMk, starveTab1]
  · refine ⟨by simp [starveStateOf, starveMk], ?_⟩
    simp only [starveStateOf]
    rw [robinHoodSystem_step,
      robinHoodStep_returning starveHash starveShard (starveMk_threads_1 ..)]
    apply Prod.ext
    · apply RobinHoodState.ext
      · rfl
      · rfl
      · funext p; fin_cases p <;> simp [starveMk]
      · simp [starveMk, starveHist, starveCycleEvs, List.append_assoc]
    · rfl

private theorem starve_valid_wrap (q : ℕ) :
    (robinHoodSystem (Fin 2) (Fin 2) (Fin 2) 3 starveHash starveShard).lts.Tr
      (starveStateOf q 14) (starveLabelOf 14) (starveStateOf (q + 1) 0) := by
  refine ⟨by simp [starveStateOf, starveMk], ?_⟩
  simp only [starveStateOf]
  rw [robinHoodSystem_step,
    robinHoodStep_containsCheck starveHash starveShard (starveMk_threads_0 ..)]
  apply Prod.ext
  · apply RobinHoodState.ext
    · simp [starveMk, starveShard]
    · funext sh; fin_cases sh
      · simp [starveMk, starveShard]; omega
      · simp [starveMk, starveShard]
    · funext p; fin_cases p <;> simp [starveMk, starveShard]
    · simp [starveMk, starveShard]
  · simp [starveMk, starveShard]

private theorem starve_valid (m : ℕ) :
    (robinHoodSystem (Fin 2) (Fin 2) (Fin 2) 3 starveHash starveShard).lts.Tr
      (starveState m) (starveLabel m) (starveState (m + 1)) := by
  unfold starveState starveLabel
  have hr_lt : m % 15 < 15 := Nat.mod_lt m (by omega)
  by_cases h14 : m % 15 = 14
  · have hd : (m + 1) / 15 = m / 15 + 1 := by omega
    have hm : (m + 1) % 15 = 0 := by omega
    rw [h14, hd, hm]
    exact starve_valid_wrap (m / 15)
  · have hd : (m + 1) / 15 = m / 15 := by omega
    have hm : (m + 1) % 15 = m % 15 + 1 := by omega
    rw [hd, hm]
    by_cases h7 : m % 15 < 7
    · exact starve_valid_lo (m / 15) (m % 15) h7
    · exact starve_valid_hi (m / 15) (m % 15) (by omega) (by omega)

/-- **Starvation / Non-Wait-Freedom under Coarse Sharded Timestamps** (`main.tex:502`): with `2`
threads, `2` keys, capacity `3` (so `Fintype.card K < n` and both `IsObstructionFree` and
`IsLockFree` hold), and `2` coarse timestamp shards (`S = Fin 2`, `shard i = i / 2`, placing
buckets `0` and `1` on shard `0`), thread `0`'s `Contains 0` can be starved indefinitely by
thread `1` repeatedly inserting and removing the disjoint key `1`. -/
theorem robinHood_not_isWaitFree :
    let hash : Fin 2 → Fin 3 := fun k => ⟨k.val, by omega⟩
    let shard : Fin 3 → Fin 2 := fun i => ⟨i.val / 2, by omega⟩
    let sys := robinHoodSystem (Fin 2) (Fin 2) (Fin 2) 3 hash shard
    sys.IsObstructionFree ∧ sys.IsLockFree ∧ ¬ sys.IsWaitFree := by
  let sys := robinHoodSystem (Fin 2) (Fin 2) (Fin 2) 3 starveHash starveShard
  have hcap : Fintype.card (Fin 2) < 3 := by decide
  refine ⟨robinHood_isObstructionFree hcap starveHash starveShard,
    robinHood_isLockFree hcap starveHash starveShard, fun hwf => ?_⟩
  have hreach0 : sys.Reachable (starveState 0) := by
    have h := (ProgressSystem.Reachable.init sys).step (lbl := .invoke 0)
      ⟨rfl, Or.inl ⟨0, rfl⟩⟩
    have he : { sys.init with
        threads := Function.update sys.init.threads 0 (.containsReadTs 0 0 [])
        history := sys.init.history ++ [Event.inv 0 () (.contains 0)] } = starveState 0 := by
      apply RobinHoodState.ext
      · rfl
      · funext sh; fin_cases sh <;> rfl
      · funext p; fin_cases p <;> rfl
      · rfl
    exact he ▸ h
  let exec : sys.InfiniteExec :=
    { states := starveState
      labels := starveLabel
      reachable_zero := hreach0
      valid := starve_valid }
  have hinf0 : ∀ M ≥ 0, ∃ n ≥ M, (exec.labels n).isExec = true ∧ (exec.labels n).proc = 0 := by
    intro M _
    refine ⟨15 * M, by omega, ?_, ?_⟩
    · simp [exec, starveLabel, starveLabelOf, Nat.mul_mod_right]
    · simp [exec, starveLabel, starveLabelOf, Nat.mul_mod_right]
  obtain ⟨m, _, hm⟩ := hwf exec 0 0
    (by change (starveState 0).threads 0 ≠ .idle; simp [starveState, starveStateOf, starveMk]) hinf0
  dsimp only [exec, starveLabel, starveLabelOf] at hm
  have hr : m % 15 < 15 := Nat.mod_lt m (by omega)
  interval_cases (m % 15) <;> exact nomatch hm

/-! ### Blocking `K-CAS` Parameterization (Section 3.5, `main.tex:502`) -/

/-- Global state of the concurrent Robin Hood hash table parameterized by a **blocking**
(lock-based) `K-CAS` primitive (`main.tex:502`): `kcasLock = some q` indicates that thread `q`
currently holds the `K-CAS` lock and blocks all other threads from completing `K-CAS` operations
or `K-CAS` loads. -/
@[ext]
structure BlockingKCasState (P K S : Type u) (n : ℕ) where
  /-- Underlying concurrent Robin Hood state. -/
  base : RobinHoodState P K S n
  /-- Optional holder of the blocking `K-CAS` lock. -/
  kcasLock : Option P

/-- One step of the blocking-`K-CAS` Robin Hood hash table: if another process holds `kcasLock`,
process `p` spin-waits; if `p` is at a `K-CAS` step and the lock is free, `p` acquires `kcasLock`;
if `p` holds `kcasLock`, `p` executes its `robinHoodStep` and releases `kcasLock`. -/
@[expose]
def blockingKCasStep {P K S : Type u} [DecidableEq P] [DecidableEq K] [DecidableEq S] {n : ℕ}
    (hash : K → Fin n) (shard : Fin n → S)
    (s : BlockingKCasState P K S n) (p : P) : BlockingKCasState P K S n × Bool :=
  match s.kcasLock with
  | some q =>
    if q = p then
      let res := robinHoodStep hash shard s.base p
      ({ base := res.1, kcasLock := none }, res.2)
    else
      (s, false)
  | none =>
    match s.base.threads p with
    | .addKCas _ _ | .removeKCas _ _ =>
      ({ s with kcasLock := some p }, false)
    | _ =>
      let res := robinHoodStep hash shard s.base p
      ({ base := res.1, kcasLock := none }, res.2)

/-- `ProgressSystem` for the concurrent Robin Hood hash table backed by a blocking `K-CAS`
primitive (`main.tex:502`). -/
@[expose]
def blockingKCasRobinHoodSystem (P K S : Type u) [DecidableEq P] [DecidableEq K] [DecidableEq S]
    (n : ℕ) (hash : K → Fin n) (shard : Fin n → S) : ProgressSystem P where
  State := BlockingKCasState P K S n
  init := { base := robinHoodInit P K S n, kcasLock := none }
  Active s p := s.base.threads p ≠ .idle
  Invoke s p s' := s'.kcasLock = s.kcasLock ∧ robinHoodInvoke s.base p s'.base
  step := blockingKCasStep hash shard
  invoke_only_idle := fun ⟨_, h⟩ hact => hact h.1
  active_after_invoke := fun ⟨_, _, h⟩ => by
    rcases h with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ <;>
      simp [h]
  invoke_frame_active := fun ⟨_, _, h⟩ hqp => by
    rcases h with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ <;>
      simp [h, Function.update_of_ne hqp]
  active_after_step_false := by
    intro s p hact hf
    unfold blockingKCasStep at hf ⊢
    cases hlk : s.kcasLock with
    | some q =>
      rw [hlk] at hf; dsimp only at hf ⊢
      by_cases hqp : q = p
      · simp only [hqp, ↓reduceIte] at hf ⊢
        exact (robinHoodSystem P K S n hash shard).active_after_step_false hact hf
      · simp only [hqp, ↓reduceIte]
        exact hact
    | none =>
      rw [hlk] at hf; dsimp only at hf ⊢
      cases htp : s.base.threads p with
      | addKCas _ _ => simpa only [htp] using hact
      | removeKCas _ _ => simpa only [htp] using hact
      | _ =>
        rw [htp] at hf; dsimp only at hf ⊢
        exact (robinHoodSystem P K S n hash shard).active_after_step_false hact hf
  idle_after_step_true := by
    intro s p hact ht
    unfold blockingKCasStep at ht ⊢
    cases hlk : s.kcasLock with
    | some q =>
      rw [hlk] at ht; dsimp only at ht ⊢
      by_cases hqp : q = p
      · simp only [hqp, ↓reduceIte] at ht ⊢
        exact (robinHoodSystem P K S n hash shard).idle_after_step_true hact ht
      · simp only [hqp, ↓reduceIte] at ht; exact Bool.noConfusion ht
    | none =>
      rw [hlk] at ht; dsimp only at ht ⊢
      cases htp : s.base.threads p with
      | addKCas _ _ => rw [htp] at ht; exact Bool.noConfusion ht
      | removeKCas _ _ => rw [htp] at ht; exact Bool.noConfusion ht
      | _ =>
        rw [htp] at ht; dsimp only at ht ⊢
        exact (robinHoodSystem P K S n hash shard).idle_after_step_true hact ht
  step_frame_active := by
    intro s p q hact hqp
    unfold blockingKCasStep
    cases hlk : s.kcasLock with
    | some r =>
      dsimp only
      by_cases hrp : r = p
      · simp only [hrp, ↓reduceIte]
        exact (robinHoodSystem P K S n hash shard).step_frame_active hact hqp
      · simp only [hrp, ↓reduceIte]
    | none =>
      dsimp only
      cases htp : s.base.threads p with
      | addKCas _ _ => rfl
      | removeKCas _ _ => rfl
      | _ =>
        dsimp only
        exact (robinHoodSystem P K S n hash shard).step_frame_active hact hqp

/-- **Blocking `K-CAS` yields a blocking hash table** (`main.tex:502`): if `K-CAS` is blocking,
then a thread stalled while holding the `K-CAS` lock blocks another thread running `Contains` in
isolation, so the hash table is not obstruction-free (nor lock-free or wait-free). -/
theorem blockingKCasRobinHood_not_isObstructionFree :
    let hash : Fin 2 → Fin 3 := fun k => ⟨k.val, by omega⟩
    let shard : Fin 3 → Fin 3 := id
    let sys := blockingKCasRobinHoodSystem (Fin 2) (Fin 2) (Fin 3) 3 hash shard
    ¬ sys.IsObstructionFree := by
  dsimp only
  let hash : Fin 2 → Fin 3 := fun k => ⟨k.val, by omega⟩
  let shard : Fin 3 → Fin 3 := id
  let sys := blockingKCasRobinHoodSystem (Fin 2) (Fin 2) (Fin 3) 3 hash shard
  intro hof
  have hstep : ∀ {st st' : BlockingKCasState (Fin 2) (Fin 2) (Fin 3) 3} (p : Fin 2),
      sys.Reachable st → st.base.threads p ≠ .idle →
      (blockingKCasStep hash shard st p).1 = st' → sys.Reachable st' := fun p hr ha he =>
    he ▸ hr.step (lbl := .exec p (blockingKCasStep hash shard _ p).2) ⟨ha, rfl⟩
  let b0 := robinHoodInit (Fin 2) (Fin 2) (Fin 3) 3
  let h0 : History (Fin 2) (fun _ : Unit => SetOp (Fin 2)) (fun _ : Unit => SetResp) :=
    [Event.inv 0 () (.add 0)]
  let s1 : BlockingKCasState (Fin 2) (Fin 2) (Fin 3) 3 :=
    { base := { b0 with
        threads := Function.update b0.threads 0 (.addReadTs 0 0 0 0 [] [] [])
        history := h0 }
      kcasLock := none }
  have hr1 : sys.Reachable s1 :=
    (ProgressSystem.Reachable.init sys).step (lbl := .invoke 0) ⟨rfl, rfl, Or.inr (Or.inl ⟨0, rfl⟩)⟩
  let s2 : BlockingKCasState (Fin 2) (Fin 2) (Fin 3) 3 :=
    { base := { b0 with
        threads := Function.update b0.threads 0 (.addLoad 0 0 0 0 [(⟨0, by omega⟩, 0)] [] [])
        history := h0 }
      kcasLock := none }
  have hr2 : sys.Reachable s2 :=
    hstep 0 hr1 (by simp [s1]) (by
      have hst : (blockingKCasStep hash shard s1 0).1 =
          { base := (robinHoodStep hash shard s1.base 0).1, kcasLock := none } := by
        simp [blockingKCasStep, s1]
      have hth1 : s1.base.threads 0 = .addReadTs 0 0 0 0 [] [] [] := by simp [s1]
      rw [hst, robinHoodStep_addReadTs hash shard hth1]
      apply BlockingKCasState.ext
      · apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
          simp [s1, s2, b0, advance_eq_add, hash, shard])
      · rfl)
  let s3 : BlockingKCasState (Fin 2) (Fin 2) (Fin 3) 3 :=
    { base := { b0 with
        threads := Function.update b0.threads 0
          (.addKCas 0 ⟨[(⟨0, by omega⟩, none, some 0)], [(⟨0, by omega⟩, 0, 1)]⟩)
        history := h0 }
      kcasLock := none }
  have hr3 : sys.Reachable s3 :=
    hstep 0 hr2 (by simp [s2]) (by
      have hst : (blockingKCasStep hash shard s2 0).1 =
          { base := (robinHoodStep hash shard s2.base 0).1, kcasLock := none } := by
        simp [blockingKCasStep, s2]
      have hth2 : s2.base.threads 0 = .addLoad 0 0 0 0 [(⟨0, by omega⟩, 0)] [] [] := by simp [s2]
      rw [hst, robinHoodStep_addLoad hash shard hth2]
      apply BlockingKCasState.ext
      · apply RobinHoodState.ext <;> first | rfl | (funext p; fin_cases p <;>
          simp [s2, s3, b0, advance_eq_add, hash, shard])
      · rfl)
  let s4 : BlockingKCasState (Fin 2) (Fin 2) (Fin 3) 3 := { s3 with kcasLock := some 0 }
  have hr4 : sys.Reachable s4 :=
    hstep 0 hr3 (by simp [s3]) (by
      apply BlockingKCasState.ext <;> simp [s3, s4, blockingKCasStep])
  let s5 : BlockingKCasState (Fin 2) (Fin 2) (Fin 3) 3 :=
    { base := { s4.base with
        threads := Function.update s4.base.threads 1 (.containsReadTs 0 0 [])
        history := s4.base.history ++ [Event.inv 1 () (.contains 0)] }
      kcasLock := some 0 }
  have hr5 : sys.Reachable s5 :=
    hr4.step (lbl := .invoke 1) ⟨rfl, by simp [s4, s3, b0], Or.inl ⟨0, rfl⟩⟩
  have hspin : ∀ k : ℕ, sys.soloIter s5 1 k = s5 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (blockingKCasStep hash shard (sys.soloIter s5 1 k) 1).1 = s5
      rw [ih]
      simp [blockingKCasStep, s5]
  obtain ⟨k, hk⟩ := hof hr5 1 (by simp [blockingKCasRobinHoodSystem, s5])
  rw [hspin k] at hk
  simp [blockingKCasRobinHoodSystem, blockingKCasStep, s5] at hk

end Papers.arxiv_1809_04339
