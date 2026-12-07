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

public import Papers.arxiv_1809_04339.Linearizability
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Progress Properties of Concurrent `K-CAS` Robin Hood Hashing

This module formalizes the positive progress guarantees of Section 3.5 ("Progress",
`main.tex:501-502`) of Kelly, Pearlmutter, and Maguire's *Concurrent Robin Hood Hashing*, using
`Cslib.Distributed.ConcurrentObjects.ProgressSystem` (`IsObstructionFree`, `IsLockFree`).
Negative progress bounds (full-table divergence, coarse-shard starvation, and blocking `K-CAS`)
live in `ProgressLimits.lean`.

## Main results

* `Papers.arxiv_1809_04339.robinHood_contains_solo_terminates`: solo termination of `Contains`
  (unconditional, even on a full table).
* `Papers.arxiv_1809_04339.robinHood_remove_solo_terminates`: solo termination of `Remove` under
  `RHInv` (unconditional, even on a full table).
* `Papers.arxiv_1809_04339.robinHood_add_solo_terminates`: solo termination of `Add key` whenever
  `key` is present or an empty bucket exists.
* `Papers.arxiv_1809_04339.robinHood_isObstructionFree`: obstruction-freedom of `robinHoodSystem`
  for arbitrary process types `P` when `Fintype.card K < n` (`main.tex:502`).
* `Papers.arxiv_1809_04339.robinHood_isLockFree`: lock-freedom of `robinHoodSystem` over finite
  thread sets `[Finite P]` when `Fintype.card K < n`.
-/

public section

namespace Papers.arxiv_1809_04339

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Solo-Step Helper Lemmas -/

private theorem soloIter_add {P : Type u} (sys : ProgressSystem P) (s : sys.State) (p : P)
    (a b : ℕ) : sys.soloIter s p (a + b) = sys.soloIter (sys.soloIter s p a) p b := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [Nat.add_succ, ProgressSystem.soloIter_succ, ih]

private theorem solo_done_of_step {P : Type u} {sys : ProgressSystem P} {s : sys.State} {p : P}
    (h : ∃ k : ℕ, (sys.step (sys.soloIter (sys.step s p).1 p k) p).2 = true) :
    ∃ k : ℕ, (sys.step (sys.soloIter s p k) p).2 = true := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  rw [Nat.add_comm k 1, soloIter_add]
  exact hk

private theorem solo_done_of_returning {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S}
    {s : RobinHoodState P K S n} {p : P} {resp : SetResp} (htp : s.threads p = .returning resp) :
    ∃ k : ℕ,
      ((robinHoodSystem P K S n hash shard).step
        ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true :=
  ⟨0, by
    change (robinHoodStep hash shard s p).2 = true
    rw [robinHoodStep_returning hash shard htp]⟩

/-! ### Solo Termination of `Contains` -/

private theorem containsCheck_clean_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S} {p : P} (key : K)
    (tsLog : List (Fin n × ℕ)) :
    ∀ (m idx : ℕ) (s : RobinHoodState P K S n),
      tsLog.length - idx ≤ m →
      s.threads p = .containsCheck key tsLog idx →
      (∀ e ∈ tsLog, s.timestamps (shard e.1) = e.2) →
      ∃ k : ℕ,
        ((robinHoodSystem P K S n hash shard).step
          ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true
  | 0, idx, s, hm, htp, _ => by
    have hge : tsLog.length ≤ idx := by omega
    apply solo_done_of_step
    refine solo_done_of_returning (resp := .containsRet false) ?_
    simp only [robinHoodSystem_step, robinHoodStep_containsCheck hash shard htp,
      List.getElem?_eq_none hge, Function.update_self]
  | m + 1, idx, s, hm, htp, hts => by
    cases hget : tsLog[idx]? with
    | none =>
      apply solo_done_of_step
      refine solo_done_of_returning (resp := .containsRet false) ?_
      simp only [robinHoodSystem_step, robinHoodStep_containsCheck hash shard htp, hget,
        Function.update_self]
    | some entry =>
      rcases entry with ⟨i_e, t_e⟩
      have hmem : (i_e, t_e) ∈ tsLog := List.mem_of_getElem? hget
      have hidx_lt : idx < tsLog.length := (List.getElem?_eq_some_iff.mp hget).1
      have hmatch : s.timestamps (shard i_e) = t_e := hts _ hmem
      have hnot_ne : ¬ s.timestamps (shard i_e) ≠ t_e := not_not.mpr hmatch
      apply solo_done_of_step
      refine containsCheck_clean_terminates key tsLog m (idx + 1) _ (by omega) ?_ ?_
      · simp only [robinHoodSystem_step, robinHoodStep_containsCheck hash shard htp, hget, hnot_ne,
          ↓reduceIte, Function.update_self]
      · intro e he
        simp only [robinHoodSystem_step, robinHoodStep_containsCheck hash shard htp, hget, hnot_ne,
          ↓reduceIte]
        exact hts e he

private theorem containsProbe_clean_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S} {p : P} (key : K) :
    ∀ (m dist : ℕ) (tsLog : List (Fin n × ℕ)) (s : RobinHoodState P K S n),
      n - dist ≤ m →
      s.threads p = .containsReadTs key dist tsLog →
      (∀ e ∈ tsLog, s.timestamps (shard e.1) = e.2) →
      ∃ k : ℕ,
        ((robinHoodSystem P K S n hash shard).step
          ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true
  | m, dist, tsLog, s, hm, htp, hts => by
    set i := advance (hash key) dist
    set tsLog' := tsLog ++ [(i, s.timestamps (shard i))]
    have hts' : ∀ e ∈ tsLog', s.timestamps (shard e.1) = e.2 := by
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hts e h1
      · rw [List.mem_singleton.mp h2]
    apply solo_done_of_step
    set s₁ : RobinHoodState P K S n :=
      { s with threads := Function.update s.threads p (.containsLoad key dist tsLog') }
    have hs1 : ((robinHoodSystem P K S n hash shard).step s p).1 = s₁ := by
      simp only [robinHoodSystem_step, robinHoodStep_containsReadTs hash shard htp, s₁, i, tsLog']
      rfl
    have htp1 : s₁.threads p = .containsLoad key dist tsLog' := Function.update_self p _ _
    rw [hs1]
    apply solo_done_of_step
    cases htab : s.table i with
    | none =>
      refine containsCheck_clean_terminates key tsLog' tsLog'.length 0 _ (by omega) ?_ ?_
      · simp only [robinHoodSystem_step, robinHoodStep_containsLoad hash shard htp1, s₁, i, htab,
          Function.update_self]
      · intro e he
        simp only [robinHoodSystem_step, robinHoodStep_containsLoad hash shard htp1, s₁, i, htab]
        exact hts' e he
    | some k =>
      by_cases hkeq : k = key
      · refine solo_done_of_returning (resp := .containsRet true) ?_
        simp only [robinHoodSystem_step, robinHoodStep_containsLoad hash shard htp1, s₁, i, htab,
          hkeq, ↓reduceIte, Function.update_self]
      · by_cases hdf : dfb hash k i < dist
        · refine containsCheck_clean_terminates key tsLog' tsLog'.length 0 _ (by omega) ?_ ?_
          · simp only [robinHoodSystem_step, robinHoodStep_containsLoad hash shard htp1, s₁, i,
              htab, hkeq, hdf, ↓reduceIte, Function.update_self]
          · intro e he
            simp only [robinHoodSystem_step, robinHoodStep_containsLoad hash shard htp1, s₁, i,
              htab, hkeq, hdf, ↓reduceIte]
            exact hts' e he
        · have hdist_lt : dist < n := by
            have := dfb_lt hash k i; omega
          cases m with
          | zero => omega
          | succ m' =>
            refine containsProbe_clean_terminates key m' (dist + 1) tsLog' _ (by omega) ?_ ?_
            · simp only [robinHoodSystem_step, robinHoodStep_containsLoad hash shard htp1, s₁, i,
                htab, hkeq, hdf, ↓reduceIte, Function.update_self]
            · intro e he
              simp only [robinHoodSystem_step, robinHoodStep_containsLoad hash shard htp1, s₁, i,
                htab, hkeq, hdf, ↓reduceIte]
              exact hts' e he

private theorem containsCheck_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S} {p : P} (key : K)
    (tsLog : List (Fin n × ℕ)) :
    ∀ (m idx : ℕ) (s : RobinHoodState P K S n),
      tsLog.length - idx ≤ m →
      s.threads p = .containsCheck key tsLog idx →
      ∃ k : ℕ,
        ((robinHoodSystem P K S n hash shard).step
          ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true
  | 0, idx, s, hm, htp => by
    have hge : tsLog.length ≤ idx := by omega
    apply solo_done_of_step
    refine solo_done_of_returning (resp := .containsRet false) ?_
    simp only [robinHoodSystem_step, robinHoodStep_containsCheck hash shard htp,
      List.getElem?_eq_none hge, Function.update_self]
  | m + 1, idx, s, hm, htp => by
    cases hget : tsLog[idx]? with
    | none =>
      apply solo_done_of_step
      refine solo_done_of_returning (resp := .containsRet false) ?_
      simp only [robinHoodSystem_step, robinHoodStep_containsCheck hash shard htp, hget,
        Function.update_self]
    | some entry =>
      rcases entry with ⟨i_e, t_e⟩
      have hidx_lt : idx < tsLog.length := (List.getElem?_eq_some_iff.mp hget).1
      apply solo_done_of_step
      by_cases heq : s.timestamps (shard i_e) = t_e
      · refine containsCheck_terminates key tsLog m (idx + 1) _ (by omega) ?_
        simp only [robinHoodSystem_step, robinHoodStep_containsCheck hash shard htp, hget, heq,
          ne_eq, not_true_eq_false, ↓reduceIte, Function.update_self]
      · refine containsProbe_clean_terminates key n 0 [] _ (by omega) ?_ (fun _ h => nomatch h)
        simp only [robinHoodSystem_step, robinHoodStep_containsCheck hash shard htp, hget, ne_eq,
          heq, not_false_eq_true, ↓reduceIte, Function.update_self]

private theorem containsLoad_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S} {p : P} (key : K) :
    ∀ (m dist : ℕ) (tsLog : List (Fin n × ℕ)) (s : RobinHoodState P K S n),
      n - dist ≤ m →
      s.threads p = .containsLoad key dist tsLog →
      ∃ k : ℕ,
        ((robinHoodSystem P K S n hash shard).step
          ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true
  | m, dist, tsLog, s, hm, htp => by
    set i := advance (hash key) dist
    apply solo_done_of_step
    cases htab : s.table i with
    | none =>
      refine containsCheck_terminates key tsLog tsLog.length 0 _ (by omega) ?_
      simp only [robinHoodSystem_step, robinHoodStep_containsLoad hash shard htp, i, htab,
        Function.update_self]
    | some k =>
      by_cases hkeq : k = key
      · refine solo_done_of_returning (resp := .containsRet true) ?_
        simp only [robinHoodSystem_step, robinHoodStep_containsLoad hash shard htp, i, htab, hkeq,
          ↓reduceIte, Function.update_self]
      · by_cases hdf : dfb hash k i < dist
        · refine containsCheck_terminates key tsLog tsLog.length 0 _ (by omega) ?_
          simp only [robinHoodSystem_step, robinHoodStep_containsLoad hash shard htp, i, htab, hkeq,
            hdf, ↓reduceIte, Function.update_self]
        · have hdist_lt : dist < n := by have := dfb_lt hash k i; omega
          cases m with
          | zero => omega
          | succ m' =>
            set s₁ : RobinHoodState P K S n :=
              { s with
                  threads := Function.update s.threads p (.containsReadTs key (dist + 1) tsLog) }
            have hs1 : ((robinHoodSystem P K S n hash shard).step s p).1 = s₁ := by
              simp only [robinHoodSystem_step, robinHoodStep_containsLoad hash shard htp, s₁, i,
                htab, hkeq, hdf, ↓reduceIte]
              rfl
            have htp1 : s₁.threads p = .containsReadTs key (dist + 1) tsLog :=
              Function.update_self p _ _
            rw [hs1]
            apply solo_done_of_step
            refine containsLoad_terminates key m' (dist + 1)
              (tsLog ++ [(advance (hash key) (dist + 1),
                s.timestamps (shard (advance (hash key) (dist + 1))))]) _ (by omega) ?_
            simp only [robinHoodSystem_step, robinHoodStep_containsReadTs hash shard htp1, s₁,
              Function.update_self]

/-- **Solo termination of `Contains`** (`main.tex:502`): from any configuration (even a completely
full table), any process executing `Contains` terminates in finitely many isolated steps. -/
theorem robinHood_contains_solo_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S}
    {s : RobinHoodState P K S n} {p : P} {key : K}
    (hph : (∃ d ts, s.threads p = .containsReadTs key d ts) ∨
      (∃ d ts, s.threads p = .containsLoad key d ts) ∨
      (∃ ts idx, s.threads p = .containsCheck key ts idx)) :
    ∃ k : ℕ,
      ((robinHoodSystem P K S n hash shard).step
        ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true := by
  rcases hph with ⟨d, ts, htp⟩ | ⟨d, ts, htp⟩ | ⟨ts, idx, htp⟩
  · apply solo_done_of_step
    refine containsLoad_terminates key (n - d) d
      (ts ++ [(advance (hash key) d, s.timestamps (shard (advance (hash key) d)))]) _ le_rfl ?_
    simp only [robinHoodSystem_step, robinHoodStep_containsReadTs hash shard htp,
      Function.update_self]
  · exact containsLoad_terminates key (n - d) d ts s le_rfl htp
  · exact containsCheck_terminates key ts ts.length idx s (by omega) htp

/-! ### Solo Termination of `Remove` -/

private theorem removeCheck_clean_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S} {p : P} (key : K)
    (tsLog : List (Fin n × ℕ)) :
    ∀ (m idx : ℕ) (s : RobinHoodState P K S n),
      tsLog.length - idx ≤ m →
      s.threads p = .removeCheck key tsLog idx →
      (∀ e ∈ tsLog, s.timestamps (shard e.1) = e.2) →
      ∃ k : ℕ,
        ((robinHoodSystem P K S n hash shard).step
          ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true
  | 0, idx, s, hm, htp, _ => by
    have hge : tsLog.length ≤ idx := by omega
    apply solo_done_of_step
    refine solo_done_of_returning (resp := .removeRet false) ?_
    simp only [robinHoodSystem_step, robinHoodStep_removeCheck hash shard htp,
      List.getElem?_eq_none hge, Function.update_self]
  | m + 1, idx, s, hm, htp, hts => by
    cases hget : tsLog[idx]? with
    | none =>
      apply solo_done_of_step
      refine solo_done_of_returning (resp := .removeRet false) ?_
      simp only [robinHoodSystem_step, robinHoodStep_removeCheck hash shard htp, hget,
        Function.update_self]
    | some entry =>
      rcases entry with ⟨i_e, t_e⟩
      have hmem : (i_e, t_e) ∈ tsLog := List.mem_of_getElem? hget
      have hidx_lt : idx < tsLog.length := (List.getElem?_eq_some_iff.mp hget).1
      have hnot_ne : ¬ s.timestamps (shard i_e) ≠ t_e := not_not.mpr (hts _ hmem)
      apply solo_done_of_step
      refine removeCheck_clean_terminates key tsLog m (idx + 1) _ (by omega) ?_ ?_
      · simp only [robinHoodSystem_step, robinHoodStep_removeCheck hash shard htp, hget, hnot_ne,
          ↓reduceIte, Function.update_self]
      · intro e he
        simp only [robinHoodSystem_step, robinHoodStep_removeCheck hash shard htp, hget, hnot_ne,
          ↓reduceIte]
        exact hts e he

private theorem removeShuffle_clean_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S} {p : P} (key : K)
    (pos : Fin n) {L : ℕ} (hL_lt : L < n) :
    ∀ (m shiftLen : ℕ) (curVal : K) (tsRead : List (S × ℕ)) (modShards : List S)
      (writes : List (Fin n × Option K × Option K)) (s : RobinHoodState P K S n),
      shiftLen ≤ L →
      L - shiftLen ≤ m →
      s.threads p = .removeShuffleReadTs key pos shiftLen curVal tsRead modShards writes →
      s.table (advance pos shiftLen) = some curVal →
      (s.table (advance pos (L + 1)) = none ∨
        ∃ z, s.table (advance pos (L + 1)) = some z ∧ dfb hash z (advance pos (L + 1)) = 0) →
      (∀ op ∈ writes, s.table op.1 = op.2.1) →
      (∀ q ∈ tsRead, s.timestamps q.1 = q.2) →
      ∃ k : ℕ,
        ((robinHoodSystem P K S n hash shard).step
          ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true
  | m, shiftLen, curVal, tsRead, modShards, writes, s, hle, hm, htp, hcur, hstop, hws, hts => by
    have hnot_ge : ¬ shiftLen ≥ n := by omega
    set curSlot := advance pos shiftLen
    set nextPos := advance pos (shiftLen + 1)
    set tsRead' := recordShardTs tsRead (shard nextPos) (s.timestamps (shard nextPos))
    have hts' : ∀ q ∈ tsRead', s.timestamps q.1 = q.2 := by
      intro q hq
      rcases mem_recordShardTs_iff hq with h1 | ⟨rfl, _⟩
      · exact hts q h1
      · rfl
    have hdesc_en : ∀ (w : Fin n × Option K × Option K), s.table w.1 = w.2.1 →
        (KCasDesc.mk (writes ++ [w]) (buildTsOps tsRead' modShards)).enabled
          s.table s.timestamps = true := by
      intro w hw
      refine KCasDesc.enabled_eq_true_iff.mpr ⟨?_, ?_⟩
      · intro op hop
        rcases List.mem_append.mp hop with h1 | h2
        · exact hws op h1
        · rw [List.mem_singleton.mp h2]; exact hw
      · intro op hop
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hop
        exact hts' q hq
    apply solo_done_of_step
    set s₁ : RobinHoodState P K S n :=
      { s with
          threads := Function.update s.threads p
            (.removeShuffleLoad key pos shiftLen curVal tsRead' modShards writes) }
    have hs1 : ((robinHoodSystem P K S n hash shard).step s p).1 = s₁ := by
      simp only [robinHoodSystem_step, robinHoodStep_removeShuffleReadTs hash shard htp, s₁,
        hnot_ge, ↓reduceIte, nextPos, tsRead']
      rfl
    have htp1 : s₁.threads p =
        .removeShuffleLoad key pos shiftLen curVal tsRead' modShards writes :=
      Function.update_self p _ _
    rw [hs1]
    apply solo_done_of_step
    cases htab : s.table nextPos with
    | none =>
      set d : KCasDesc K S n :=
        ⟨writes ++ [(curSlot, some curVal, none)], buildTsOps tsRead' modShards⟩
      have hen : d.enabled s.table s.timestamps = true := hdesc_en (curSlot, some curVal, none) hcur
      set s₂ : RobinHoodState P K S n :=
        { s₁ with threads := Function.update s₁.threads p (.removeKCas key d) }
      have hs2 : ((robinHoodSystem P K S n hash shard).step s₁ p).1 = s₂ := by
        simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp1, s₂, s₁,
          curSlot, nextPos, htab, d]
        rfl
      have htp2 : s₂.threads p = .removeKCas key d := Function.update_self p _ _
      rw [hs2]
      apply solo_done_of_step
      refine solo_done_of_returning (resp := .removeRet true) ?_
      simp only [robinHoodSystem_step, robinHoodStep_removeKCas hash shard htp2, s₂, s₁, hen,
        ↓reduceIte, Function.update_self]
    | some z =>
      by_cases hdz : dfb hash z nextPos = 0
      · set d : KCasDesc K S n :=
          ⟨writes ++ [(curSlot, some curVal, none)], buildTsOps tsRead' modShards⟩
        have hen : d.enabled s.table s.timestamps = true :=
          hdesc_en (curSlot, some curVal, none) hcur
        set s₂ : RobinHoodState P K S n :=
          { s₁ with threads := Function.update s₁.threads p (.removeKCas key d) }
        have hs2 : ((robinHoodSystem P K S n hash shard).step s₁ p).1 = s₂ := by
          simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp1, s₂, s₁,
            curSlot, nextPos, htab, hdz, ↓reduceIte, d]
          rfl
        have htp2 : s₂.threads p = .removeKCas key d := Function.update_self p _ _
        rw [hs2]
        apply solo_done_of_step
        refine solo_done_of_returning (resp := .removeRet true) ?_
        simp only [robinHoodSystem_step, robinHoodStep_removeKCas hash shard htp2, s₂, s₁, hen,
          ↓reduceIte, Function.update_self]
      · have hlt_L : shiftLen < L := by
          by_contra hge
          obtain rfl : shiftLen = L := by omega
          rcases hstop with hnone | ⟨z', hz', hdz'⟩
          · rw [htab] at hnone; exact Option.some_ne_none _ hnone
          · change s.table nextPos = some z' at hz'
            rw [htab] at hz'
            cases Option.some.inj hz'
            exact hdz hdz'
        have hlt_n1 : shiftLen + 1 < n := by omega
        cases m with
        | zero => omega
        | succ m' =>
          refine removeShuffle_clean_terminates key pos hL_lt m' (shiftLen + 1) z tsRead'
            (addModShard modShards (shard nextPos))
            (writes ++ [(curSlot, some curVal, some z)]) _ (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
          · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp1, s₁,
              curSlot, nextPos, htab, hdz, hlt_n1, ↓reduceIte, Function.update_self]
          · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp1, s₁,
              nextPos, htab, hdz, hlt_n1, ↓reduceIte]
          · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp1, s₁,
              nextPos, htab, hdz, hlt_n1, ↓reduceIte]
            exact hstop
          · intro op hop
            simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp1, s₁,
              nextPos, htab, hdz, hlt_n1, ↓reduceIte]
            rcases List.mem_append.mp hop with h1 | h2
            · exact hws op h1
            · rw [List.mem_singleton.mp h2]; exact hcur
          · intro q hq
            simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp1, s₁,
              nextPos, htab, hdz, hlt_n1, ↓reduceIte]
            exact hts' q hq

private theorem removeProbe_clean_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hn : 0 < n) {hash : K → Fin n} {shard : Fin n → S} {p : P}
    (key : K) :
    ∀ (m dist : ℕ) (tsLog : List (Fin n × ℕ)) (s : RobinHoodState P K S n),
      RHInv hash s.table →
      n - dist ≤ m →
      s.threads p = .removeReadTs key dist tsLog →
      (∀ e ∈ tsLog, s.timestamps (shard e.1) = e.2) →
      ∃ k : ℕ,
        ((robinHoodSystem P K S n hash shard).step
          ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true
  | m, dist, tsLog, s, hrh, hm, htp, hts => by
    set i := advance (hash key) dist
    set tsLog' := tsLog ++ [(i, s.timestamps (shard i))]
    have hts' : ∀ e ∈ tsLog', s.timestamps (shard e.1) = e.2 := by
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hts e h1
      · rw [List.mem_singleton.mp h2]
    apply solo_done_of_step
    set s₁ : RobinHoodState P K S n :=
      { s with threads := Function.update s.threads p (.removeLoad key dist tsLog') }
    have hs1 : ((robinHoodSystem P K S n hash shard).step s p).1 = s₁ := by
      simp only [robinHoodSystem_step, robinHoodStep_removeReadTs hash shard htp, s₁, i, tsLog']
      rfl
    have htp1 : s₁.threads p = .removeLoad key dist tsLog' := Function.update_self p _ _
    rw [hs1]
    apply solo_done_of_step
    cases htab : s.table i with
    | none =>
      refine removeCheck_clean_terminates key tsLog' tsLog'.length 0 _ (by omega) ?_ ?_
      · simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp1, s₁, i, htab,
          Function.update_self]
      · intro e he
        simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp1, s₁, i, htab]
        exact hts' e he
    | some k =>
      by_cases hkeq : k = key
      · subst hkeq
        obtain ⟨L, hL_lt, _, hstop⟩ := hrh.exists_shift_stop i
        refine removeShuffle_clean_terminates k i hL_lt L 0 k [(shard i, s.timestamps (shard i))]
          [shard i] [] _ (Nat.zero_le L) (by omega) ?_ ?_ ?_ (fun _ h => nomatch h) ?_
        · simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp1, s₁, i, htab,
            ↓reduceIte, tsLog', List.getLast?_concat, Function.update_self]
        · simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp1, s₁, i, htab,
            ↓reduceIte, advance_zero]
        · simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp1, s₁, i, htab,
            ↓reduceIte]
          exact hstop
        · intro q hq
          simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp1, s₁, i, htab,
            ↓reduceIte]
          rw [List.mem_singleton.mp hq]
      · by_cases hdf : dfb hash k i < dist
        · refine removeCheck_clean_terminates key tsLog' tsLog'.length 0 _ (by omega) ?_ ?_
          · simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp1, s₁, i, htab,
              hkeq, hdf, ↓reduceIte, Function.update_self]
          · intro e he
            simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp1, s₁, i, htab,
              hkeq, hdf, ↓reduceIte]
            exact hts' e he
        · have hdist_lt : dist < n := by have := dfb_lt hash k i; omega
          cases m with
          | zero => omega
          | succ m' =>
            refine removeProbe_clean_terminates hn key m' (dist + 1) tsLog' _ ?_ (by omega) ?_ ?_
            · simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp1, s₁, i,
                htab, hkeq, hdf, ↓reduceIte]
              exact hrh
            · simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp1, s₁, i,
                htab, hkeq, hdf, ↓reduceIte, Function.update_self]
            · intro e he
              simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp1, s₁, i,
                htab, hkeq, hdf, ↓reduceIte]
              exact hts' e he

private theorem removeKCas_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hn : 0 < n) {hash : K → Fin n} {shard : Fin n → S} {p : P}
    (key : K) (desc : KCasDesc K S n) {s : RobinHoodState P K S n}
    (hrh : RHInv hash s.table) (htp : s.threads p = .removeKCas key desc) :
    ∃ k : ℕ,
      ((robinHoodSystem P K S n hash shard).step
        ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true := by
  apply solo_done_of_step
  cases hen : desc.enabled s.table s.timestamps
  · refine removeProbe_clean_terminates hn key n 0 [] _ ?_ (by omega) ?_ (fun _ h => nomatch h)
    · simp only [robinHoodSystem_step, robinHoodStep_removeKCas hash shard htp, hen,
        Bool.false_eq_true, ↓reduceIte]
      exact hrh
    · simp only [robinHoodSystem_step, robinHoodStep_removeKCas hash shard htp, hen,
        Bool.false_eq_true, ↓reduceIte, Function.update_self]
  · refine solo_done_of_returning (resp := .removeRet true) ?_
    simp only [robinHoodSystem_step, robinHoodStep_removeKCas hash shard htp, hen, ↓reduceIte,
      Function.update_self]

private theorem removeShuffleLoad_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hn : 0 < n) {hash : K → Fin n} {shard : Fin n → S} {p : P}
    (key : K) (pos : Fin n) :
    ∀ (m shiftLen : ℕ) (curVal : K) (tsRead : List (S × ℕ)) (modShards : List S)
      (writes : List (Fin n × Option K × Option K)) (s : RobinHoodState P K S n),
      RHInv hash s.table →
      n - shiftLen ≤ m →
      s.threads p = .removeShuffleLoad key pos shiftLen curVal tsRead modShards writes →
      ∃ k : ℕ,
        ((robinHoodSystem P K S n hash shard).step
          ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true
  | m, shiftLen, curVal, tsRead, modShards, writes, s, hrh, hm, htp => by
    set curSlot := advance pos shiftLen
    set nextPos := advance pos (shiftLen + 1)
    apply solo_done_of_step
    cases htab : s.table nextPos with
    | none =>
      refine removeKCas_terminates hn key
        ⟨writes ++ [(curSlot, some curVal, none)], buildTsOps tsRead modShards⟩ ?_ ?_
      · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp, nextPos,
          htab]
        exact hrh
      · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp, curSlot,
          nextPos, htab, Function.update_self]
    | some z =>
      by_cases hdz : dfb hash z nextPos = 0
      · refine removeKCas_terminates hn key
          ⟨writes ++ [(curSlot, some curVal, none)], buildTsOps tsRead modShards⟩ ?_ ?_
        · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp, nextPos,
            htab, hdz, ↓reduceIte]
          exact hrh
        · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp, curSlot,
            nextPos, htab, hdz, ↓reduceIte, Function.update_self]
      · by_cases hlt : shiftLen + 1 < n
        · cases m with
          | zero => omega
          | succ m' =>
            have hnot_ge : ¬ shiftLen + 1 ≥ n := by omega
            set s₁ : RobinHoodState P K S n :=
              { s with
                  threads := Function.update s.threads p
                    (.removeShuffleReadTs key pos (shiftLen + 1) z tsRead
                      (addModShard modShards (shard nextPos))
                      (writes ++ [(curSlot, some curVal, some z)])) }
            have hs1 : ((robinHoodSystem P K S n hash shard).step s p).1 = s₁ := by
              simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp, s₁,
                curSlot, nextPos, htab, hdz, hlt, ↓reduceIte]
              rfl
            have htp1 : s₁.threads p = .removeShuffleReadTs key pos (shiftLen + 1) z tsRead
                (addModShard modShards (shard nextPos))
                (writes ++ [(curSlot, some curVal, some z)]) := Function.update_self p _ _
            rw [hs1]
            apply solo_done_of_step
            refine removeShuffleLoad_terminates hn key pos m' (shiftLen + 1) z
              (recordShardTs tsRead (shard (advance pos (shiftLen + 1 + 1)))
                (s.timestamps (shard (advance pos (shiftLen + 1 + 1)))))
              (addModShard modShards (shard nextPos))
              (writes ++ [(curSlot, some curVal, some z)]) _ ?_ (by omega) ?_
            · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleReadTs hash shard htp1,
                s₁, hnot_ge, ↓reduceIte]
              exact hrh
            · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleReadTs hash shard htp1,
                s₁, hnot_ge, ↓reduceIte, Function.update_self]
        · refine removeProbe_clean_terminates hn key n 0 [] _ ?_ (by omega) ?_
            (fun _ h => nomatch h)
          · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp,
              nextPos, htab, hdz, hlt, ↓reduceIte]
            exact hrh
          · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleLoad hash shard htp,
              nextPos, htab, hdz, hlt, ↓reduceIte, Function.update_self]

private theorem removeShuffleReadTs_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hn : 0 < n) {hash : K → Fin n} {shard : Fin n → S} {p : P}
    (key : K) (pos : Fin n) {shiftLen : ℕ} {curVal : K} {tsRead : List (S × ℕ)}
    {modShards : List S} {writes : List (Fin n × Option K × Option K)}
    {s : RobinHoodState P K S n} (hrh : RHInv hash s.table)
    (htp : s.threads p = .removeShuffleReadTs key pos shiftLen curVal tsRead modShards writes) :
    ∃ k : ℕ,
      ((robinHoodSystem P K S n hash shard).step
        ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true := by
  apply solo_done_of_step
  by_cases hge : shiftLen ≥ n
  · refine removeProbe_clean_terminates hn key n 0 [] _ ?_ (by omega) ?_ (fun _ h => nomatch h)
    · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleReadTs hash shard htp, hge,
        ↓reduceIte]
      exact hrh
    · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleReadTs hash shard htp, hge,
        ↓reduceIte, Function.update_self]
  · refine removeShuffleLoad_terminates hn key pos (n - shiftLen) shiftLen curVal
      (recordShardTs tsRead (shard (advance pos (shiftLen + 1)))
        (s.timestamps (shard (advance pos (shiftLen + 1))))) modShards writes _ ?_ le_rfl ?_
    · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleReadTs hash shard htp, hge,
        ↓reduceIte]
      exact hrh
    · simp only [robinHoodSystem_step, robinHoodStep_removeShuffleReadTs hash shard htp, hge,
        ↓reduceIte, Function.update_self]

private theorem removeCheck_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hn : 0 < n) {hash : K → Fin n} {shard : Fin n → S} {p : P}
    (key : K) (tsLog : List (Fin n × ℕ)) :
    ∀ (m idx : ℕ) (s : RobinHoodState P K S n),
      RHInv hash s.table →
      tsLog.length - idx ≤ m →
      s.threads p = .removeCheck key tsLog idx →
      ∃ k : ℕ,
        ((robinHoodSystem P K S n hash shard).step
          ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true
  | 0, idx, s, _, hm, htp => by
    have hge : tsLog.length ≤ idx := by omega
    apply solo_done_of_step
    refine solo_done_of_returning (resp := .removeRet false) ?_
    simp only [robinHoodSystem_step, robinHoodStep_removeCheck hash shard htp,
      List.getElem?_eq_none hge, Function.update_self]
  | m + 1, idx, s, hrh, hm, htp => by
    cases hget : tsLog[idx]? with
    | none =>
      apply solo_done_of_step
      refine solo_done_of_returning (resp := .removeRet false) ?_
      simp only [robinHoodSystem_step, robinHoodStep_removeCheck hash shard htp, hget,
        Function.update_self]
    | some entry =>
      rcases entry with ⟨i_e, t_e⟩
      have hidx_lt : idx < tsLog.length := (List.getElem?_eq_some_iff.mp hget).1
      apply solo_done_of_step
      by_cases heq : s.timestamps (shard i_e) = t_e
      · refine removeCheck_terminates hn key tsLog m (idx + 1) _ ?_ (by omega) ?_
        · simp only [robinHoodSystem_step, robinHoodStep_removeCheck hash shard htp, hget, heq,
            ne_eq, not_true_eq_false, ↓reduceIte]
          exact hrh
        · simp only [robinHoodSystem_step, robinHoodStep_removeCheck hash shard htp, hget, heq,
            ne_eq, not_true_eq_false, ↓reduceIte, Function.update_self]
      · refine removeProbe_clean_terminates hn key n 0 [] _ ?_ (by omega) ?_
          (fun _ h => nomatch h)
        · simp only [robinHoodSystem_step, robinHoodStep_removeCheck hash shard htp, hget, ne_eq,
            heq, not_false_eq_true, ↓reduceIte]
          exact hrh
        · simp only [robinHoodSystem_step, robinHoodStep_removeCheck hash shard htp, hget, ne_eq,
            heq, not_false_eq_true, ↓reduceIte, Function.update_self]

private theorem removeLoad_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hn : 0 < n) {hash : K → Fin n} {shard : Fin n → S} {p : P}
    (key : K) :
    ∀ (m dist : ℕ) (tsLog : List (Fin n × ℕ)) (s : RobinHoodState P K S n),
      RHInv hash s.table →
      n - dist ≤ m →
      s.threads p = .removeLoad key dist tsLog →
      ∃ k : ℕ,
        ((robinHoodSystem P K S n hash shard).step
          ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true
  | m, dist, tsLog, s, hrh, hm, htp => by
    set i := advance (hash key) dist
    apply solo_done_of_step
    cases htab : s.table i with
    | none =>
      refine removeCheck_terminates hn key tsLog tsLog.length 0 _ ?_ (by omega) ?_
      · simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp, i, htab]
        exact hrh
      · simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp, i, htab,
          Function.update_self]
    | some k =>
      by_cases hkeq : k = key
      · let t0 := match tsLog.getLast? with
          | some (_, t) => t
          | none => s.timestamps (shard i)
        refine removeShuffleReadTs_terminates hn key i (shiftLen := 0) (curVal := key)
          (tsRead := [(shard i, t0)]) (modShards := [shard i]) (writes := []) ?_ ?_
        · simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp, i, htab, hkeq,
            ↓reduceIte]
          exact hrh
        · simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp, i, htab, hkeq,
            ↓reduceIte, Function.update_self, t0]
          rfl
      · by_cases hdf : dfb hash k i < dist
        · refine removeCheck_terminates hn key tsLog tsLog.length 0 _ ?_ (by omega) ?_
          · simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp, i, htab, hkeq,
              hdf, ↓reduceIte]
            exact hrh
          · simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp, i, htab, hkeq,
              hdf, ↓reduceIte, Function.update_self]
        · have hdist_lt : dist < n := by have := dfb_lt hash k i; omega
          cases m with
          | zero => omega
          | succ m' =>
            set s₁ : RobinHoodState P K S n :=
              { s with threads := Function.update s.threads p (.removeReadTs key (dist + 1) tsLog) }
            have hs1 : ((robinHoodSystem P K S n hash shard).step s p).1 = s₁ := by
              simp only [robinHoodSystem_step, robinHoodStep_removeLoad hash shard htp, s₁, i, htab,
                hkeq, hdf, ↓reduceIte]
              rfl
            have htp1 : s₁.threads p = .removeReadTs key (dist + 1) tsLog :=
              Function.update_self p _ _
            rw [hs1]
            apply solo_done_of_step
            refine removeLoad_terminates hn key m' (dist + 1)
              (tsLog ++ [(advance (hash key) (dist + 1),
                s.timestamps (shard (advance (hash key) (dist + 1))))]) _ ?_ (by omega) ?_
            · simp only [robinHoodSystem_step, robinHoodStep_removeReadTs hash shard htp1, s₁]
              exact hrh
            · simp only [robinHoodSystem_step, robinHoodStep_removeReadTs hash shard htp1, s₁,
                Function.update_self]

/-- **Solo termination of `Remove`** (`main.tex:502`): from any configuration satisfying `RHInv`
(even a completely full table), any process executing `Remove` terminates in finitely many
isolated steps. -/
theorem robinHood_remove_solo_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} (hn : 0 < n) {hash : K → Fin n} {shard : Fin n → S}
    {s : RobinHoodState P K S n} {p : P} {key : K} (hrh : RHInv hash s.table)
    (hph : (∃ d ts, s.threads p = .removeReadTs key d ts) ∨
      (∃ d ts, s.threads p = .removeLoad key d ts) ∨
      (∃ ts idx, s.threads p = .removeCheck key ts idx) ∨
      (∃ pos sl cv ts ms ws, s.threads p = .removeShuffleReadTs key pos sl cv ts ms ws) ∨
      (∃ pos sl cv ts ms ws, s.threads p = .removeShuffleLoad key pos sl cv ts ms ws) ∨
      (∃ desc, s.threads p = .removeKCas key desc)) :
    ∃ k : ℕ,
      ((robinHoodSystem P K S n hash shard).step
        ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true := by
  rcases hph with ⟨d, ts, htp⟩ | ⟨d, ts, htp⟩ | ⟨ts, idx, htp⟩ |
    ⟨pos, sl, cv, ts, ms, ws, htp⟩ | ⟨pos, sl, cv, ts, ms, ws, htp⟩ | ⟨desc, htp⟩
  · apply solo_done_of_step
    refine removeLoad_terminates hn key (n - d) d
      (ts ++ [(advance (hash key) d, s.timestamps (shard (advance (hash key) d)))]) _ ?_ le_rfl ?_
    · simp only [robinHoodSystem_step, robinHoodStep_removeReadTs hash shard htp]; exact hrh
    · simp only [robinHoodSystem_step, robinHoodStep_removeReadTs hash shard htp,
        Function.update_self]
  · exact removeLoad_terminates hn key (n - d) d ts s hrh le_rfl htp
  · exact removeCheck_terminates hn key ts ts.length idx s hrh (by omega) htp
  · exact removeShuffleReadTs_terminates hn key pos hrh htp
  · exact removeShuffleLoad_terminates hn key pos (n - sl) sl cv ts ms ws s hrh le_rfl htp
  · exact removeKCas_terminates hn key desc hrh htp

/-! ### Solo Termination of `Add` -/

private theorem addProbe_clean_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S} {p : P} (key : K)
    {M : ℕ} (hM_lt : M < n) :
    ∀ (m stepIdx : ℕ) (activeKey : K) (activeDist : ℕ) (tsRead : List (S × ℕ))
      (modShards : List S) (writes : List (Fin n × Option K × Option K))
      (s : RobinHoodState P K S n),
      stepIdx ≤ M →
      M - stepIdx ≤ m →
      s.threads p = .addReadTs key activeKey stepIdx activeDist tsRead modShards writes →
      (s.table (advance (hash key) M) = some key ∨ s.table (advance (hash key) M) = none) →
      (∀ op ∈ writes, s.table op.1 = op.2.1) →
      (∀ q ∈ tsRead, s.timestamps q.1 = q.2) →
      ∃ k : ℕ,
        ((robinHoodSystem P K S n hash shard).step
          ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true
  | m, stepIdx, activeKey, activeDist, tsRead, modShards, writes, s, hle, hm, htp, hstop, hws,
      hts => by
    have hnot_ge : ¬ stepIdx ≥ n := by omega
    set i := advance (hash key) stepIdx
    set sh := shard i
    set tsRead' := recordShardTs tsRead sh (s.timestamps sh)
    have hts' : ∀ q ∈ tsRead', s.timestamps q.1 = q.2 := by
      intro q hq
      rcases mem_recordShardTs_iff hq with h1 | ⟨rfl, _⟩
      · exact hts q h1
      · rfl
    apply solo_done_of_step
    set s₁ : RobinHoodState P K S n :=
      { s with
          threads := Function.update s.threads p
            (.addLoad key activeKey stepIdx activeDist tsRead' modShards writes) }
    have hs1 : ((robinHoodSystem P K S n hash shard).step s p).1 = s₁ := by
      simp only [robinHoodSystem_step, robinHoodStep_addReadTs hash shard htp, s₁, hnot_ge,
        ↓reduceIte, i, sh, tsRead']
      rfl
    have htp1 : s₁.threads p = .addLoad key activeKey stepIdx activeDist tsRead' modShards writes :=
      Function.update_self p _ _
    rw [hs1]
    apply solo_done_of_step
    cases htab : s.table i with
    | none =>
      set d : KCasDesc K S n :=
        ⟨writes ++ [(i, none, some activeKey)], buildTsOps tsRead' (addModShard modShards sh)⟩
      have hen : d.enabled s.table s.timestamps = true := by
        refine KCasDesc.enabled_eq_true_iff.mpr ⟨?_, ?_⟩
        · intro op hop
          rcases List.mem_append.mp hop with h1 | h2
          · exact hws op h1
          · rw [List.mem_singleton.mp h2]; exact htab
        · intro op hop
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hop
          exact hts' q hq
      set s₂ : RobinHoodState P K S n :=
        { s₁ with threads := Function.update s₁.threads p (.addKCas key d) }
      have hs2 : ((robinHoodSystem P K S n hash shard).step s₁ p).1 = s₂ := by
        simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₂, s₁, i, sh, htab,
          d]
        rfl
      have htp2 : s₂.threads p = .addKCas key d := Function.update_self p _ _
      rw [hs2]
      apply solo_done_of_step
      refine solo_done_of_returning (resp := .addRet true) ?_
      simp only [robinHoodSystem_step, robinHoodStep_addKCas hash shard htp2, s₂, s₁, hen,
        ↓reduceIte, Function.update_self]
    | some k =>
      by_cases hkeq : k = key
      · refine solo_done_of_returning (resp := .addRet false) ?_
        simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, htab, hkeq,
          ↓reduceIte, Function.update_self]
      · have hlt_M : stepIdx < M := by
          by_contra hge
          obtain rfl : stepIdx = M := by omega
          rcases hstop with hsome | hnone
          · change s.table i = some key at hsome
            rw [htab] at hsome
            exact hkeq (Option.some.inj hsome)
          · change s.table i = none at hnone
            rw [htab] at hnone
            exact Option.some_ne_none _ hnone
        cases m with
        | zero => omega
        | succ m' =>
          by_cases hswap : dfb hash k i < activeDist
          · refine addProbe_clean_terminates key hM_lt m' (stepIdx + 1) k (dfb hash k i + 1)
              tsRead' (addModShard modShards sh) (writes ++ [(i, some k, some activeKey)]) _
              (by omega) (by omega) ?_ ?_ ?_ ?_
            · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, sh,
                htab, hkeq, hswap, ↓reduceIte, Function.update_self]
            · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, htab,
                hkeq, hswap, ↓reduceIte]
              exact hstop
            · intro op hop
              simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, htab,
                hkeq, hswap, ↓reduceIte]
              rcases List.mem_append.mp hop with h1 | h2
              · exact hws op h1
              · rw [List.mem_singleton.mp h2]; exact htab
            · intro q hq
              simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, htab,
                hkeq, hswap, ↓reduceIte]
              exact hts' q hq
          · refine addProbe_clean_terminates key hM_lt m' (stepIdx + 1) activeKey (activeDist + 1)
              tsRead' modShards writes _ (by omega) (by omega) ?_ ?_ ?_ ?_
            · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, htab,
                hkeq, hswap, ↓reduceIte, Function.update_self]
            · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, htab,
                hkeq, hswap, ↓reduceIte]
              exact hstop
            · intro op hop
              simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, htab,
                hkeq, hswap, ↓reduceIte]
              exact hws op hop
            · intro q hq
              simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, htab,
                hkeq, hswap, ↓reduceIte]
              exact hts' q hq

private theorem addRestart_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S} {p : P} (key : K)
    {s : RobinHoodState P K S n}
    (hcap : (∃ i : Fin n, s.table i = some key) ∨ (∃ i : Fin n, s.table i = none))
    (htp : s.threads p = .addReadTs key key 0 0 [] [] []) :
    ∃ k : ℕ,
      ((robinHoodSystem P K S n hash shard).step
        ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true := by
  have hex : ∃ M < n, s.table (advance (hash key) M) = some key ∨
      s.table (advance (hash key) M) = none := by
    rcases hcap with ⟨pos, hpos⟩ | ⟨pos, hpos⟩
    · exact ⟨cyclicDist (hash key) pos, cyclicDist_lt _ _,
        Or.inl (by rwa [advance_cyclicDist])⟩
    · exact ⟨cyclicDist (hash key) pos, cyclicDist_lt _ _,
        Or.inr (by rwa [advance_cyclicDist])⟩
  obtain ⟨M, hM_lt, hstop⟩ := hex
  exact addProbe_clean_terminates key hM_lt M 0 key 0 [] [] [] s (Nat.zero_le M) (by omega) htp
    hstop (fun _ h => nomatch h) (fun _ h => nomatch h)

private theorem addKCas_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S} {p : P} (key : K)
    (desc : KCasDesc K S n) {s : RobinHoodState P K S n}
    (hcap : (∃ i : Fin n, s.table i = some key) ∨ (∃ i : Fin n, s.table i = none))
    (htp : s.threads p = .addKCas key desc) :
    ∃ k : ℕ,
      ((robinHoodSystem P K S n hash shard).step
        ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true := by
  apply solo_done_of_step
  cases hen : desc.enabled s.table s.timestamps
  · refine addRestart_terminates key ?_ ?_
    · simp only [robinHoodSystem_step, robinHoodStep_addKCas hash shard htp, hen,
        Bool.false_eq_true, ↓reduceIte]
      exact hcap
    · simp only [robinHoodSystem_step, robinHoodStep_addKCas hash shard htp, hen,
        Bool.false_eq_true, ↓reduceIte, Function.update_self]
  · refine solo_done_of_returning (resp := .addRet true) ?_
    simp only [robinHoodSystem_step, robinHoodStep_addKCas hash shard htp, hen, ↓reduceIte,
      Function.update_self]

private theorem addReadTs_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S} {p : P} (key : K) :
    ∀ (m stepIdx : ℕ) (activeKey : K) (activeDist : ℕ) (tsRead : List (S × ℕ))
      (modShards : List S) (writes : List (Fin n × Option K × Option K))
      (s : RobinHoodState P K S n),
      ((∃ i : Fin n, s.table i = some key) ∨ (∃ i : Fin n, s.table i = none)) →
      n - stepIdx ≤ m →
      s.threads p = .addReadTs key activeKey stepIdx activeDist tsRead modShards writes →
      ∃ k : ℕ,
        ((robinHoodSystem P K S n hash shard).step
          ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true
  | m, stepIdx, activeKey, activeDist, tsRead, modShards, writes, s, hcap, hm, htp => by
    apply solo_done_of_step
    by_cases hge : stepIdx ≥ n
    · refine addRestart_terminates key ?_ ?_
      · simp only [robinHoodSystem_step, robinHoodStep_addReadTs hash shard htp, hge, ↓reduceIte]
        exact hcap
      · simp only [robinHoodSystem_step, robinHoodStep_addReadTs hash shard htp, hge, ↓reduceIte,
          Function.update_self]
    · set i := advance (hash key) stepIdx
      set sh := shard i
      set tsRead' := recordShardTs tsRead sh (s.timestamps sh)
      set s₁ : RobinHoodState P K S n :=
        { s with
            threads := Function.update s.threads p
              (.addLoad key activeKey stepIdx activeDist tsRead' modShards writes) }
      have hs1 : ((robinHoodSystem P K S n hash shard).step s p).1 = s₁ := by
        simp only [robinHoodSystem_step, robinHoodStep_addReadTs hash shard htp, s₁, hge,
          ↓reduceIte, i, sh, tsRead']
        rfl
      have htp1 : s₁.threads p =
          .addLoad key activeKey stepIdx activeDist tsRead' modShards writes :=
        Function.update_self p _ _
      rw [hs1]
      apply solo_done_of_step
      cases htab : s.table i with
      | none =>
        refine addKCas_terminates key
          ⟨writes ++ [(i, none, some activeKey)],
            buildTsOps tsRead' (addModShard modShards sh)⟩ ?_ ?_
        · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, htab]
          exact hcap
        · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, sh, htab,
            Function.update_self]
      | some k =>
        by_cases hkeq : k = key
        · refine solo_done_of_returning (resp := .addRet false) ?_
          simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, htab,
            hkeq, ↓reduceIte, Function.update_self]
        · cases m with
          | zero => omega
          | succ m' =>
            by_cases hswap : dfb hash k i < activeDist
            · refine addReadTs_terminates key m' (stepIdx + 1) k (dfb hash k i + 1) tsRead'
                (addModShard modShards sh) (writes ++ [(i, some k, some activeKey)]) _ ?_
                (by omega) ?_
              · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, htab,
                  hkeq, hswap, ↓reduceIte]
                exact hcap
              · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, sh,
                  htab, hkeq, hswap, ↓reduceIte, Function.update_self]
            · refine addReadTs_terminates key m' (stepIdx + 1) activeKey (activeDist + 1) tsRead'
                modShards writes _ ?_ (by omega) ?_
              · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, htab,
                  hkeq, hswap, ↓reduceIte]
                exact hcap
              · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp1, s₁, i, htab,
                  hkeq, hswap, ↓reduceIte, Function.update_self]

/-- **Solo termination of `Add`** (`main.tex:502, 577`): from any configuration in which either
`key` is already present or at least one bucket is empty, any process executing `Add key`
terminates in finitely many isolated steps. -/
theorem robinHood_add_solo_terminates {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S}
    {s : RobinHoodState P K S n} {p : P} {key : K}
    (hcap : (∃ i : Fin n, s.table i = some key) ∨ (∃ i : Fin n, s.table i = none))
    (hph : (∃ ak si ad ts ms ws, s.threads p = .addReadTs key ak si ad ts ms ws) ∨
      (∃ ak si ad ts ms ws, s.threads p = .addLoad key ak si ad ts ms ws) ∨
      (∃ desc, s.threads p = .addKCas key desc)) :
    ∃ k : ℕ,
      ((robinHoodSystem P K S n hash shard).step
        ((robinHoodSystem P K S n hash shard).soloIter s p k) p).2 = true := by
  rcases hph with ⟨ak, si, ad, ts, ms, ws, htp⟩ | ⟨ak, si, ad, ts, ms, ws, htp⟩ | ⟨desc, htp⟩
  · exact addReadTs_terminates key (n - si) si ak ad ts ms ws s hcap le_rfl htp
  · apply solo_done_of_step
    set i := advance (hash key) si
    cases htab : s.table i with
    | none =>
      refine addKCas_terminates key
        ⟨ws ++ [(i, none, some ak)], buildTsOps ts (addModShard ms (shard i))⟩ ?_ ?_
      · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp, i, htab]
        exact hcap
      · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp, i, htab,
          Function.update_self]
    | some k =>
      by_cases hkeq : k = key
      · refine solo_done_of_returning (resp := .addRet false) ?_
        simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp, i, htab, hkeq,
          ↓reduceIte, Function.update_self]
      · by_cases hswap : dfb hash k i < ad
        · refine addReadTs_terminates key (n - (si + 1)) (si + 1) k (dfb hash k i + 1) ts
            (addModShard ms (shard i)) (ws ++ [(i, some k, some ak)]) _ ?_ le_rfl ?_
          · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp, i, htab, hkeq,
              hswap, ↓reduceIte]
            exact hcap
          · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp, i, htab, hkeq,
              hswap, ↓reduceIte, Function.update_self]
        · refine addReadTs_terminates key (n - (si + 1)) (si + 1) ak (ad + 1) ts ms ws _ ?_
            le_rfl ?_
          · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp, i, htab, hkeq,
              hswap, ↓reduceIte]
            exact hcap
          · simp only [robinHoodSystem_step, robinHoodStep_addLoad hash shard htp, i, htab, hkeq,
              hswap, ↓reduceIte, Function.update_self]
  · exact addKCas_terminates key desc hcap htp

/-! ### Obstruction-Freedom and Lock-Freedom (Section 3.5) -/

/-- **Obstruction-Freedom** (`main.tex:502`): whenever the fixed table capacity strictly exceeds
the cardinality of the key universe (`Fintype.card K < n`, ensuring an empty bucket always exists),
`robinHoodSystem` is obstruction-free for arbitrary process types `P` (including infinite process
sets). -/
theorem robinHood_isObstructionFree {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] [Fintype K] {n : ℕ} (hcap : Fintype.card K < n)
    (hash : K → Fin n) (shard : Fin n → S) :
    (robinHoodSystem P K S n hash shard).IsObstructionFree := by
  intro s hs p hact
  have hn : 0 < n := Nat.zero_lt_of_lt hcap
  have hrh : RHInv hash s.table := robinHood_rhInv_of_reachable hn hs
  have hfree : ∃ i : Fin n, s.table i = none := hrh.exists_none_of_card_lt hcap
  cases htp : s.threads p with
  | idle => exact absurd htp hact
  | returning resp => exact solo_done_of_returning htp
  | containsReadTs key d ts =>
    exact robinHood_contains_solo_terminates (Or.inl ⟨d, ts, htp⟩)
  | containsLoad key d ts =>
    exact robinHood_contains_solo_terminates (Or.inr (Or.inl ⟨d, ts, htp⟩))
  | containsCheck key ts idx =>
    exact robinHood_contains_solo_terminates (Or.inr (Or.inr ⟨ts, idx, htp⟩))
  | addReadTs key ak si ad ts ms ws =>
    exact robinHood_add_solo_terminates (Or.inr hfree) (Or.inl ⟨ak, si, ad, ts, ms, ws, htp⟩)
  | addLoad key ak si ad ts ms ws =>
    exact robinHood_add_solo_terminates (Or.inr hfree)
      (Or.inr (Or.inl ⟨ak, si, ad, ts, ms, ws, htp⟩))
  | addKCas key desc =>
    exact robinHood_add_solo_terminates (Or.inr hfree) (Or.inr (Or.inr ⟨desc, htp⟩))
  | removeReadTs key d ts =>
    exact robinHood_remove_solo_terminates hn hrh (Or.inl ⟨d, ts, htp⟩)
  | removeLoad key d ts =>
    exact robinHood_remove_solo_terminates hn hrh (Or.inr (Or.inl ⟨d, ts, htp⟩))
  | removeCheck key ts idx =>
    exact robinHood_remove_solo_terminates hn hrh (Or.inr (Or.inr (Or.inl ⟨ts, idx, htp⟩)))
  | removeShuffleReadTs key pos sl cv ts ms ws =>
    exact robinHood_remove_solo_terminates hn hrh
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨pos, sl, cv, ts, ms, ws, htp⟩))))
  | removeShuffleLoad key pos sl cv ts ms ws =>
    exact robinHood_remove_solo_terminates hn hrh
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pos, sl, cv, ts, ms, ws, htp⟩)))))
  | removeKCas key desc =>
    exact robinHood_remove_solo_terminates hn hrh
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨desc, htp⟩)))))

/-- Two states present the same local and shared view to process `p`. -/
private def SameView {P K S : Type u} {n : ℕ} (s₁ s₂ : RobinHoodState P K S n) (p : P) : Prop :=
  s₁.table = s₂.table ∧ s₁.timestamps = s₂.timestamps ∧ s₁.threads p = s₂.threads p

private noncomputable def chooseStepGe {Q : ℕ → Prop} (hex : ∀ M, ∃ n ≥ M, Q n) : ℕ → ℕ
  | 0 => Classical.choose (hex 0)
  | k + 1 => Classical.choose (hex (chooseStepGe hex k + 1))

private theorem chooseStepGe_spec {Q : ℕ → Prop} (hex : ∀ M, ∃ n ≥ M, Q n) :
    (∀ k, Q (chooseStepGe hex k)) ∧
      ∀ k₁ k₂, k₁ < k₂ → chooseStepGe hex k₁ < chooseStepGe hex k₂ := by
  have hQ : ∀ k, Q (chooseStepGe hex k) := fun k => by
    cases k with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ k' => exact (Classical.choose_spec (hex (chooseStepGe hex k' + 1))).2
  have hst : ∀ k, chooseStepGe hex k < chooseStepGe hex (k + 1) := fun k => by
    have := (Classical.choose_spec (hex (chooseStepGe hex k + 1))).1
    simp only [chooseStepGe]; omega
  refine ⟨hQ, fun k₁ k₂ hlt => ?_⟩
  induction k₂ with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k₁ < m
    · exact Nat.lt_trans (ih hkm) (hst m)
    · obtain rfl : k₁ = m := by omega
      exact hst k₁

private def countProcSteps {P : Type u} [DecidableEq P] (labels : ℕ → StepLabel P) (p : P)
    (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 =>
    countProcSteps labels p base d + if (labels (base + d)).proc = p then 1 else 0

/-- **Lock-Freedom** (strengthening Section 3.5 under atomic `K-CAS`): over finitely many processes
`[Finite P]` and with `Fintype.card K < n`, `robinHoodSystem` is lock-free (`IsLockFree`). Because
every modification to `(table, timestamps)` transitions the acting thread directly into
`.returning`, shared memory can change at most `|P|` times without an operation completing; once
shared memory stabilizes, any thread taking infinitely many steps follows its exact isolated
`soloIter` trajectory and therefore completes by `robinHood_isObstructionFree`. -/
theorem robinHood_isLockFree {P K S : Type u} [DecidableEq P] [DecidableEq K] [DecidableEq S]
    [Finite P] [Fintype K] {n : ℕ} (hcap : Fintype.card K < n)
    (hash : K → Fin n) (shard : Fin n → S) :
    (robinHoodSystem P K S n hash shard).IsLockFree := by
  set sys := robinHoodSystem P K S n hash shard
  intro exec _ M
  by_contra hnone
  have hno : ∀ m ≥ M, (exec.labels m).isCompleted = false :=
    fun m hm => Bool.of_not_eq_true fun hb => hnone ⟨m, hm, hb⟩
  obtain ⟨N₁, hN₁_M, honly_exec⟩ := exec.eventually_isExec_of_no_completion hno
  have hstep_at : ∀ m ≥ N₁, ∃ p, exec.labels m = .exec p false ∧
      sys.Active (exec.states m) p ∧
      (robinHoodStep hash shard (exec.states m) p).1 = exec.states (m + 1) ∧
      (robinHoodStep hash shard (exec.states m) p).2 = false := by
    intro m hm
    have he := honly_exec m hm
    have hc := hno m (by omega)
    have htr := exec.valid m
    cases hlbl : exec.labels m with
    | invoke _ => simp [hlbl] at he
    | exec p done =>
      rw [hlbl] at hc htr
      simp only [StepLabel.isCompleted_exec] at hc
      subst hc
      exact ⟨p, rfl, htr.1, congrArg Prod.fst htr.2, congrArg Prod.snd htr.2⟩
  have hret_persist : ∀ {n₁ n₂ p}, N₁ ≤ n₁ → n₁ ≤ n₂ →
      (∃ resp, (exec.states n₁).threads p = .returning resp) →
      ∃ resp, (exec.states n₂).threads p = .returning resp := by
    intro n₁ n₂ p hN₁ hle hret
    induction n₂, hle using Nat.le_induction with
    | base => exact hret
    | succ m hlt ih =>
      obtain ⟨q, _, _, hq1, hq2⟩ := hstep_at m (by omega)
      have hpq : p ≠ q := by
        rintro rfl
        have ht := (robinHoodStep_snd_eq_true_iff hash shard (exec.states m) p).mpr ih
        rw [ht] at hq2; exact Bool.noConfusion hq2
      rw [← hq1]
      exact (robinHoodStep_threads_of_ne hash shard (exec.states m) hpq).symm ▸ ih
  have hshared_freeze : ∃ N₂ ≥ N₁, ∀ m ≥ N₂,
      (exec.states (m + 1)).table = (exec.states m).table ∧
      (exec.states (m + 1)).timestamps = (exec.states m).timestamps := by
    by_contra hnot
    push Not at hnot
    have hex_chg : ∀ K₀, ∃ m ≥ K₀, N₁ ≤ m ∧
        ((exec.states (m + 1)).table ≠ (exec.states m).table ∨
         (exec.states (m + 1)).timestamps ≠ (exec.states m).timestamps) := fun K₀ => by
      obtain ⟨m, hm, hbad⟩ := hnot (max N₁ K₀) (Nat.le_max_left _ _)
      refine ⟨m, by omega, by omega, ?_⟩
      by_cases ht : (exec.states (m + 1)).table = (exec.states m).table
      · exact Or.inr (hbad ht)
      · exact Or.inl ht
    let idx := chooseStepGe hex_chg
    obtain ⟨hspec, hmono⟩ := chooseStepGe_spec hex_chg
    obtain ⟨k₁, k₂, hkne, hpeq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k => (exec.labels (idx k)).proc)
    have hconflict : ∀ u v, u < v →
        (exec.labels (idx u)).proc ≠ (exec.labels (idx v)).proc := by
      intro u v huv hpuv
      have hu_N₁ : N₁ ≤ idx u := (hspec u).1
      have huv_idx : idx u < idx v := hmono u v huv
      obtain ⟨pu, hlu, _, hu1, _⟩ := hstep_at (idx u) hu_N₁
      obtain ⟨pv, hlv, _, _, hv2⟩ := hstep_at (idx v) (by omega)
      obtain rfl : pu = pv := by simpa only [hlu, hlv, StepLabel.proc_exec] using hpuv
      have hret_u : ∃ resp, (exec.states (idx u + 1)).threads pu = .returning resp := by
        rw [← hu1]
        exact robinHoodStep_returning_of_shared_ne hash shard (by rw [hu1]; exact (hspec u).2)
      have hret_v := hret_persist (n₁ := idx u + 1) (n₂ := idx v) (by omega) (by omega) hret_u
      have ht := (robinHoodStep_snd_eq_true_iff hash shard (exec.states (idx v)) pu).mpr hret_v
      rw [ht] at hv2; exact Bool.noConfusion hv2
    exact (Nat.lt_or_gt_of_ne hkne).elim (hconflict _ _ · hpeq) (hconflict _ _ · hpeq.symm)
  obtain ⟨N₂, hN₂_N₁, hfrozen⟩ := hshared_freeze
  obtain ⟨p, hinf_p⟩ :=
    Finite.exists_infinite_fiber (fun k : ℕ => (exec.labels (N₂ + k)).proc)
  have hp_unbdd : ∀ K₀, ∃ k ≥ K₀, (exec.labels (N₂ + k)).proc = p := by
    intro K₀
    by_contra hbdd
    refine Set.infinite_coe_iff.mp hinf_p ((Set.finite_lt_nat K₀).subset fun k hk => ?_)
    by_contra hge
    exact hbdd ⟨k, Nat.le_of_not_lt hge, hk⟩
  obtain ⟨k₀, _, hk₀_p⟩ := hp_unbdd 0
  have hp_act_N₂ : sys.Active (exec.states N₂) p := by
    by_contra hidle
    have hstay : ∀ d, ¬ sys.Active (exec.states (N₂ + d)) p := fun d => by
      induction d with
      | zero => exact hidle
      | succ d ih =>
        obtain ⟨q, _, hq_act, hq1, _⟩ := hstep_at (N₂ + d) (by omega)
        have hpq : p ≠ q := fun h => ih (h ▸ hq_act)
        rw [← Nat.add_assoc, ← hq1]
        exact fun hact' => ih ((sys.step_frame_active hq_act hpq).mp hact')
    obtain ⟨q, hlq, hq_act, _, _⟩ := hstep_at (N₂ + k₀) (by omega)
    have : q = p := by simpa only [hlq, StepLabel.proc_exec] using hk₀_p
    exact hstay k₀ (this ▸ hq_act)
  have hsame : ∀ d,
      SameView (exec.states (N₂ + d))
        (sys.soloIter (exec.states N₂) p (countProcSteps exec.labels p N₂ d)) p := by
    intro d
    induction d with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ d ih =>
      obtain ⟨q, hlq, _, hq1, _⟩ := hstep_at (N₂ + d) (by omega)
      rw [← Nat.add_assoc]
      simp only [countProcSteps, hlq, StepLabel.proc_exec]
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte, ProgressSystem.soloIter_succ]
        rw [← hq1]
        exact (robinHoodStep_sameView hash shard ih.1 ih.2.1 ih.2.2).1
      · simp only [hqp, ↓reduceIte]
        obtain ⟨htab_fr, hts_fr⟩ := hfrozen (N₂ + d) (by omega)
        refine ⟨htab_fr.trans ih.1, hts_fr.trans ih.2.1, ?_⟩
        rw [← hq1]
        exact (robinHoodStep_threads_of_ne hash shard (exec.states (N₂ + d))
          (Ne.symm hqp)).trans ih.2.2
  have hcount_reach : ∀ r, ∃ d, countProcSteps exec.labels p N₂ d = r ∧
      (exec.labels (N₂ + d)).proc = p := by
    have hstep_cnt : ∀ r, ∃ d, r ≤ countProcSteps exec.labels p N₂ d := by
      intro r
      induction r with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ r ih =>
        obtain ⟨d₀, hd₀⟩ := ih
        obtain ⟨d₁, hd₁_ge, hd₁_p⟩ := hp_unbdd d₀
        have hmono : ∀ a b, a ≤ b →
            countProcSteps exec.labels p N₂ a ≤ countProcSteps exec.labels p N₂ b := by
          intro a b hab
          induction b, hab using Nat.le_induction with
          | base => exact le_rfl
          | succ m _ ih' => simp only [countProcSteps]; omega
        have hle := hmono d₀ d₁ hd₁_ge
        refine ⟨d₁ + 1, ?_⟩
        simp only [countProcSteps, hd₁_p, ↓reduceIte]; omega
    intro r
    classical
    have hex : ∃ d, r + 1 ≤ countProcSteps exec.labels p N₂ d := hstep_cnt (r + 1)
    let d₁ := Nat.find hex
    have hd₁_ge : r + 1 ≤ countProcSteps exec.labels p N₂ d₁ := Nat.find_spec hex
    have hd₁_pos : 0 < d₁ := by
      by_contra h0
      have hz : d₁ = 0 := by omega
      rw [hz] at hd₁_ge
      simp only [countProcSteps] at hd₁_ge; omega
    let d := d₁ - 1
    have hd_lt : d < d₁ := by omega
    have hd_le : countProcSteps exec.labels p N₂ d ≤ r := by
      have := Nat.find_min hex hd_lt; omega
    have hd1_eq : d₁ = d + 1 := by omega
    rw [hd1_eq] at hd₁_ge
    simp only [countProcSteps] at hd₁_ge
    split_ifs at hd₁_ge with hp
    · exact ⟨d, by omega, hp⟩
    · omega
  obtain ⟨k_done, hk_done⟩ := robinHood_isObstructionFree hcap hash shard (exec.reachable N₂) p
    hp_act_N₂
  obtain ⟨d, hd_cnt, hd_p⟩ := hcount_reach k_done
  obtain ⟨q, hlq, _, _, hq2⟩ := hstep_at (N₂ + d) (by omega)
  have hqp : q = p := by simpa only [hlq, StepLabel.proc_exec] using hd_p
  subst hqp
  have hsv := hsame d
  rw [hd_cnt] at hsv
  have hdone_eq := (robinHoodStep_sameView hash shard hsv.1 hsv.2.1 hsv.2.2).2
  change (robinHoodStep hash shard _ q).2 = true at hk_done
  rw [hdone_eq, hk_done] at hq2
  exact Bool.noConfusion hq2


end Papers.arxiv_1809_04339
