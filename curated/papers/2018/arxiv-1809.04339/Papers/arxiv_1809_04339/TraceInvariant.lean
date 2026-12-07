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

public import Papers.arxiv_1809_04339.TraceEngine

/-!
# Trace Invariant and Transition Step Helpers for Concurrent Robin Hood Hashing

This module defines the trace-indexed forward invariant (`PhaseValid`, `ProcMatch`, `TraceInv`)
relating reachable `robinHoodSystem` states to past timestamp/table observations and linearized
`LinCall` sequences, and proves its preservation across initialization (`traceInv_init`),
operation invocation (`traceInv_invoke`), local phase transitions (`traceInv_local_step`),
linearization steps (`traceInv_linearize_step`), and response emission (`traceInv_returning_step`).

## Main definitions

* `Papers.arxiv_1809_04339.PhaseValid`: phase-specific trace validity invariant for active
  threads in `Contains`, `Add`, and `Remove`.
* `Papers.arxiv_1809_04339.phaseOp`: abstract `SetOp` associated with an active phase.
* `Papers.arxiv_1809_04339.ProcMatch`: per-process history, extension, and call-index invariant.
* `Papers.arxiv_1809_04339.TraceInv`: global inductive trace invariant for `robinHoodSystem`.

## Main results

* `Papers.arxiv_1809_04339.wellFormed_of_procMatch`,
  `Papers.arxiv_1809_04339.traceInv_init`, `Papers.arxiv_1809_04339.traceInv_invoke`,
  `Papers.arxiv_1809_04339.traceInv_local_step`,
  `Papers.arxiv_1809_04339.traceInv_linearize_step`,
  `Papers.arxiv_1809_04339.traceInv_returning_step`.
-/

public section

namespace Papers.arxiv_1809_04339

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Phase-Specific Trace Invariants -/

/-- Local trace invariant for an active non-returning phase of process `p` invoked at step `invT`.
-/
@[expose]
def PhaseValid {P K S : Type u} [DecidableEq S] {n : ℕ}
    (hash : K → Fin n) (shard : Fin n → S)
    (states : ℕ → RobinHoodState P K S n) (actor : ℕ → Option P) (N invT : ℕ) (p : P) :
    RobinHoodPhase K S n → Prop
  | .idle | .returning _ => True
  | .containsReadTs key dist tsLog | .removeReadTs key dist tsLog =>
    ∃ hlen : tsLog.length = dist,
      ∀ j (hj : j < dist),
        tsLog[j]'(by omega) = (advance (hash key) j, (tsLog[j]'(by omega)).2) ∧
        ∃ t_ts t_ld, invT < t_ts ∧ t_ts < t_ld ∧ t_ld < N ∧
          (states t_ts).timestamps (shard (advance (hash key) j)) = (tsLog[j]'(by omega)).2 ∧
          (states t_ld).table (advance (hash key) j) ≠ some key
  | .containsLoad key dist tsLog | .removeLoad key dist tsLog =>
    ∃ hlen : tsLog.length = dist + 1,
      ∃ t_last, invT < t_last ∧ t_last < N ∧ actor t_last = some p ∧
        (states (t_last + 1)).table = (states t_last).table ∧
        tsLog[dist]'(by omega) = (advance (hash key) dist, (tsLog[dist]'(by omega)).2) ∧
        (states t_last).timestamps (shard (advance (hash key) dist)) =
          (tsLog[dist]'(by omega)).2 ∧
        ∀ j (hj : j < dist),
          tsLog[j]'(by omega) = (advance (hash key) j, (tsLog[j]'(by omega)).2) ∧
          ∃ t_ts t_ld, invT < t_ts ∧ t_ts < t_ld ∧ t_ld < t_last ∧
            (states t_ts).timestamps (shard (advance (hash key) j)) = (tsLog[j]'(by omega)).2 ∧
            (states t_ld).table (advance (hash key) j) ≠ some key
  | .containsCheck key tsLog idx | .removeCheck key tsLog idx =>
    ∃ hpos : 0 < tsLog.length,
      let m := tsLog.length - 1
      ∃ t_last t_ld_m, invT < t_last ∧ t_last < t_ld_m ∧ t_ld_m < N ∧
        actor t_last = some p ∧
        (states (t_last + 1)).table = (states t_last).table ∧
        tsLog[m]'(by omega) = (advance (hash key) m, (tsLog[m]'(by omega)).2) ∧
        (states t_last).timestamps (shard (advance (hash key) m)) = (tsLog[m]'(by omega)).2 ∧
        ((states t_ld_m).table (advance (hash key) m) = none ∨
          ∃ x, (states t_ld_m).table (advance (hash key) m) = some x ∧
            dfb hash x (advance (hash key) m) < m) ∧
        (∀ j (hj : j < m),
          tsLog[j]'(by omega) = (advance (hash key) j, (tsLog[j]'(by omega)).2) ∧
          ∃ t_ts t_ld, invT < t_ts ∧ t_ts < t_ld ∧ t_ld < t_last ∧
            (states t_ts).timestamps (shard (advance (hash key) j)) = (tsLog[j]'(by omega)).2 ∧
            (states t_ld).table (advance (hash key) j) ≠ some key) ∧
        (∀ j (hj : j < min idx tsLog.length),
          ∃ t_chk, t_ld_m < t_chk ∧ t_chk < N ∧
            (states t_chk).timestamps (shard (advance (hash key) j)) = (tsLog[j]'(by omega)).2)
  | .addReadTs key activeKey stepIdx activeDist tsRead modShards writes =>
    stepIdx ≤ n ∧
      (tsRead.map Prod.fst).Nodup ∧
      (∀ q ∈ tsRead, ∃ t_ts < N, (states t_ts).timestamps q.1 = q.2) ∧
      (∀ sh ∈ modShards, ∃ t, (sh, t) ∈ tsRead) ∧
      (∀ op ∈ writes, shard op.1 ∈ modShards ∧ ∃ t < stepIdx, op.1 = advance (hash key) t) ∧
      ∃ (loaded : List K) (hlen : loaded.length = stepIdx),
        (∀ t (ht : t < stepIdx), loaded[t]'(by omega) ≠ key) ∧
        (∀ t (ht : t < stepIdx), ∃ t_ts t_ld, t_ts < t_ld ∧ t_ld < N ∧
          (shard (advance (hash key) t),
            (states t_ts).timestamps (shard (advance (hash key) t))) ∈ tsRead ∧
          (states t_ld).table (advance (hash key) t) = some (loaded[t]'(by omega))) ∧
        (∀ T : Fin n → Option K,
          (∀ t (ht : t < stepIdx), T (advance (hash key) t) = some (loaded[t]'(by omega))) →
          ∀ fuel, seqInsertLoop hash (hash key) (stepIdx + fuel) 0 key 0 T =
            seqInsertLoop hash (hash key) fuel stepIdx activeKey activeDist (applyUpdates T writes))
  | .addLoad key activeKey stepIdx activeDist tsRead modShards writes =>
    stepIdx < n ∧
      (tsRead.map Prod.fst).Nodup ∧
      (∀ q ∈ tsRead, ∃ t_ts < N, (states t_ts).timestamps q.1 = q.2) ∧
      (∀ sh ∈ modShards, ∃ t, (sh, t) ∈ tsRead) ∧
      (∀ op ∈ writes, shard op.1 ∈ modShards ∧ ∃ t < stepIdx, op.1 = advance (hash key) t) ∧
      (∃ t, (shard (advance (hash key) stepIdx), t) ∈ tsRead) ∧
      ∃ (loaded : List K) (hlen : loaded.length = stepIdx),
        (∀ t (ht : t < stepIdx), loaded[t]'(by omega) ≠ key) ∧
        (∀ t (ht : t < stepIdx), ∃ t_ts t_ld, t_ts < t_ld ∧ t_ld < N ∧
          (shard (advance (hash key) t),
            (states t_ts).timestamps (shard (advance (hash key) t))) ∈ tsRead ∧
          (states t_ld).table (advance (hash key) t) = some (loaded[t]'(by omega))) ∧
        (∀ T : Fin n → Option K,
          (∀ t (ht : t < stepIdx), T (advance (hash key) t) = some (loaded[t]'(by omega))) →
          ∀ fuel, seqInsertLoop hash (hash key) (stepIdx + fuel) 0 key 0 T =
            seqInsertLoop hash (hash key) fuel stepIdx activeKey activeDist (applyUpdates T writes))
  | .addKCas key desc =>
    ∃ (L : ℕ) (tsRead : List (S × ℕ)) (modShards : List S) (loaded : List K)
      (hlen : loaded.length = L),
      L < n ∧
      (tsRead.map Prod.fst).Nodup ∧
      desc.tsOps = buildTsOps tsRead modShards ∧
      (∀ q ∈ tsRead, ∃ t_ts < N, (states t_ts).timestamps q.1 = q.2) ∧
      (∀ sh ∈ modShards, ∃ t, (sh, t) ∈ tsRead) ∧
      (∀ op ∈ desc.bucketOps, shard op.1 ∈ modShards) ∧
      (∃ v, (advance (hash key) L, none, some v) ∈ desc.bucketOps) ∧
      (∀ t (ht : t < L), loaded[t]'(by omega) ≠ key) ∧
      (∀ t (ht : t < L), ∃ t_ts t_ld, t_ts < t_ld ∧ t_ld < N ∧
        (shard (advance (hash key) t),
          (states t_ts).timestamps (shard (advance (hash key) t))) ∈ tsRead ∧
        (states t_ld).table (advance (hash key) t) = some (loaded[t]'(by omega))) ∧
      (∀ T : Fin n → Option K,
        (∀ t (ht : t < L), T (advance (hash key) t) = some (loaded[t]'(by omega))) →
        T (advance (hash key) L) = none →
        applyUpdates T desc.bucketOps = seqInsertLoop hash (hash key) n 0 key 0 T)
  | .removeShuffleReadTs key pos shiftLen curVal tsRead modShards writes =>
    shiftLen < n ∧
      (tsRead.map Prod.fst).Nodup ∧
      (∀ q ∈ tsRead, ∃ t_ts < N, (states t_ts).timestamps q.1 = q.2) ∧
      (∀ sh ∈ modShards, ∃ t, (sh, t) ∈ tsRead) ∧
      shard (advance pos shiftLen) ∈ modShards ∧
      (∀ op ∈ writes, shard op.1 ∈ modShards ∧ ∃ t < shiftLen, op.1 = advance pos t) ∧
      ∃ (vals : List K) (hlen : vals.length = shiftLen + 1),
        vals[0]'(by omega) = key ∧
        vals[shiftLen]'(by omega) = curVal ∧
        (∀ t (ht : t ≤ shiftLen), ∃ t_ts t_ld, t_ts < t_ld ∧ t_ld < N ∧
          (shard (advance pos t),
            (states t_ts).timestamps (shard (advance pos t))) ∈ tsRead ∧
          (states t_ld).table (advance pos t) = some (vals[t]'(by omega))) ∧
        (∀ t (ht1 : 1 ≤ t) (ht2 : t ≤ shiftLen),
          0 < dfb hash (vals[t]'(by omega)) (advance pos t)) ∧
        (∀ T : Fin n → Option K,
          (∀ t (ht : t ≤ shiftLen), T (advance pos t) = some (vals[t]'(by omega))) →
          Function.update (applyUpdates T writes) (advance pos shiftLen) none =
            backwardShift T pos shiftLen)
  | .removeShuffleLoad key pos shiftLen curVal tsRead modShards writes =>
    shiftLen < n ∧
      (tsRead.map Prod.fst).Nodup ∧
      (∀ q ∈ tsRead, ∃ t_ts < N, (states t_ts).timestamps q.1 = q.2) ∧
      (∀ sh ∈ modShards, ∃ t, (sh, t) ∈ tsRead) ∧
      shard (advance pos shiftLen) ∈ modShards ∧
      (∀ op ∈ writes, shard op.1 ∈ modShards ∧ ∃ t < shiftLen, op.1 = advance pos t) ∧
      (∃ t_ts < N, (shard (advance pos (shiftLen + 1)),
        (states t_ts).timestamps (shard (advance pos (shiftLen + 1)))) ∈ tsRead) ∧
      ∃ (vals : List K) (hlen : vals.length = shiftLen + 1),
        vals[0]'(by omega) = key ∧
        vals[shiftLen]'(by omega) = curVal ∧
        (∀ t (ht : t ≤ shiftLen), ∃ t_ts t_ld, t_ts < t_ld ∧ t_ld < N ∧
          (shard (advance pos t),
            (states t_ts).timestamps (shard (advance pos t))) ∈ tsRead ∧
          (states t_ld).table (advance pos t) = some (vals[t]'(by omega))) ∧
        (∀ t (ht1 : 1 ≤ t) (ht2 : t ≤ shiftLen),
          0 < dfb hash (vals[t]'(by omega)) (advance pos t)) ∧
        (∀ T : Fin n → Option K,
          (∀ t (ht : t ≤ shiftLen), T (advance pos t) = some (vals[t]'(by omega))) →
          Function.update (applyUpdates T writes) (advance pos shiftLen) none =
            backwardShift T pos shiftLen)
  | .removeKCas key desc =>
    ∃ (pos : Fin n) (L : ℕ) (tsRead : List (S × ℕ)) (modShards : List S) (vals : List K)
      (hlen : vals.length = L + 1),
      L < n ∧
      (tsRead.map Prod.fst).Nodup ∧
      desc.tsOps = buildTsOps tsRead modShards ∧
      (∀ q ∈ tsRead, ∃ t_ts < N, (states t_ts).timestamps q.1 = q.2) ∧
      (∀ sh ∈ modShards, ∃ t, (sh, t) ∈ tsRead) ∧
      (∀ op ∈ desc.bucketOps, shard op.1 ∈ modShards) ∧
      vals[0]'(by omega) = key ∧
      (∀ t (ht : t ≤ L), ∃ t_ts t_ld, t_ts < t_ld ∧ t_ld < N ∧
        (shard (advance pos t),
          (states t_ts).timestamps (shard (advance pos t))) ∈ tsRead ∧
        (states t_ld).table (advance pos t) = some (vals[t]'(by omega))) ∧
      (∀ t (ht1 : 1 ≤ t) (ht2 : t ≤ L), 0 < dfb hash (vals[t]'(by omega)) (advance pos t)) ∧
      (∃ t_ts t_ld, t_ts < t_ld ∧ t_ld < N ∧
        (shard (advance pos (L + 1)),
          (states t_ts).timestamps (shard (advance pos (L + 1)))) ∈ tsRead ∧
        ((states t_ld).table (advance pos (L + 1)) = none ∨
          ∃ z, (states t_ld).table (advance pos (L + 1)) = some z ∧
            dfb hash z (advance pos (L + 1)) = 0)) ∧
      (∀ T : Fin n → Option K,
        (∀ t (ht : t ≤ L), T (advance pos t) = some (vals[t]'(by omega))) →
        applyUpdates T desc.bucketOps = backwardShift T pos L)

/-- Operation corresponding to a non-idle, non-returning thread phase. -/
@[expose]
def phaseOp {K S : Type u} {n : ℕ} : RobinHoodPhase K S n → Option (SetOp K)
  | .idle | .returning _ => none
  | .containsReadTs k _ _ | .containsLoad k _ _ | .containsCheck k _ _ => some (.contains k)
  | .addReadTs k _ _ _ _ _ _ | .addLoad k _ _ _ _ _ _ | .addKCas k _ => some (.add k)
  | .removeReadTs k _ _ | .removeLoad k _ _ | .removeCheck k _ _
  | .removeShuffleReadTs k _ _ _ _ _ _ | .removeShuffleLoad k _ _ _ _ _ _
  | .removeKCas k _ => some (.remove k)

/-- Extending `(states, actor)` at index `N` preserves `PhaseValid`. -/
theorem phaseValid_mono {P K S : Type u} [DecidableEq S]
    {n : ℕ} {hash : K → Fin n} {shard : Fin n → S}
    {states states' : ℕ → RobinHoodState P K S n} {actor actor' : ℕ → Option P}
    {N invT : ℕ} {p : P} {ph : RobinHoodPhase K S n}
    (hst : ∀ t ≤ N, states' t = states t) (hact : ∀ t < N, actor' t = actor t)
    (hv : PhaseValid hash shard states actor N invT p ph) :
    PhaseValid hash shard states' actor' (N + 1) invT p ph := by
  cases ph with
  | idle | returning _ => trivial
  | containsReadTs k d log | removeReadTs k d log =>
    obtain ⟨hlen, hbody⟩ := hv
    refine ⟨hlen, fun j hj => ?_⟩
    obtain ⟨h1, t_ts, t_ld, hlt1, hlt2, hlt3, hts, hld⟩ := hbody j hj
    exact ⟨h1, t_ts, t_ld, hlt1, hlt2, by omega, by rwa [hst t_ts (by omega)],
      by rwa [hst t_ld (by omega)]⟩
  | containsLoad k d log | removeLoad k d log =>
    obtain ⟨hlen, t_last, hlt1, hlt2, hact_l, htab_l, hget_d, hts_d, hbody⟩ := hv
    refine ⟨hlen, t_last, hlt1, by omega, by rwa [hact t_last hlt2], ?_, hget_d,
      by rwa [hst t_last (by omega)], fun j hj => ?_⟩
    · rw [hst (t_last + 1) (by omega), hst t_last (by omega)]; exact htab_l
    · obtain ⟨h1, t_ts, t_ld, ha, hb, hc, hts, hld⟩ := hbody j hj
      exact ⟨h1, t_ts, t_ld, ha, hb, hc, by rwa [hst t_ts (by omega)],
        by rwa [hst t_ld (by omega)]⟩
  | containsCheck k log idx | removeCheck k log idx =>
    obtain ⟨hpos, t_last, t_ld_m, h1, h2, h3, hact_l, htab_l, hget_m, hts_m, hcull, hprev, hchk⟩ :=
      hv
    refine ⟨hpos, t_last, t_ld_m, h1, h2, by omega, by rwa [hact t_last (by omega)], ?_, hget_m,
      by rwa [hst t_last (by omega)], ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hst (t_last + 1) (by omega), hst t_last (by omega)]; exact htab_l
    · rwa [hst t_ld_m (by omega)]
    · obtain ⟨hg, t_ts, t_ld, ha, hb, hc, hts, hld⟩ := hprev j hj
      exact ⟨hg, t_ts, t_ld, ha, hb, hc, by rwa [hst t_ts (by omega)],
        by rwa [hst t_ld (by omega)]⟩
    · obtain ⟨t_chk, ha, hb, hts⟩ := hchk j hj
      exact ⟨t_chk, ha, by omega, by rwa [hst t_chk (by omega)]⟩
  | addReadTs k ak si ad tsR ms ws =>
    obtain ⟨hle, hnd, hts, hms, hws, loaded, hlen, hne, hld, hloop⟩ := hv
    refine ⟨hle, hnd, fun q hq => ?_, hms, hws, loaded, hlen, hne, fun t ht => ?_, hloop⟩
    · obtain ⟨t_ts, hlt, heq⟩ := hts q hq
      exact ⟨t_ts, by omega, by rwa [hst t_ts (by omega)]⟩
    · obtain ⟨t_ts, t_ld, ha, hb, hmem, htab⟩ := hld t ht
      exact ⟨t_ts, t_ld, ha, by omega, by rwa [hst t_ts (by omega)], by rwa [hst t_ld (by omega)]⟩
  | addLoad k ak si ad tsR ms ws =>
    obtain ⟨hlt, hnd, hts, hms, hws, hsh, loaded, hlen, hne, hld, hloop⟩ := hv
    refine ⟨hlt, hnd, fun q hq => ?_, hms, hws, hsh, loaded, hlen, hne, fun t ht => ?_, hloop⟩
    · obtain ⟨t_ts, hlt', heq⟩ := hts q hq
      exact ⟨t_ts, by omega, by rwa [hst t_ts (by omega)]⟩
    · obtain ⟨t_ts, t_ld, ha, hb, hmem, htab⟩ := hld t ht
      exact ⟨t_ts, t_ld, ha, by omega, by rwa [hst t_ts (by omega)], by rwa [hst t_ld (by omega)]⟩
  | addKCas k desc =>
    obtain ⟨L, tsR, ms, loaded, hlen, hL, hnd, htsO, hts, hms, hbo, hnone, hne, hld, hloop⟩ := hv
    refine ⟨L, tsR, ms, loaded, hlen, hL, hnd, htsO, fun q hq => ?_, hms, hbo, hnone, hne,
      fun t ht => ?_, hloop⟩
    · obtain ⟨t_ts, hlt, heq⟩ := hts q hq
      exact ⟨t_ts, by omega, by rwa [hst t_ts (by omega)]⟩
    · obtain ⟨t_ts, t_ld, ha, hb, hmem, htab⟩ := hld t ht
      exact ⟨t_ts, t_ld, ha, by omega, by rwa [hst t_ts (by omega)], by rwa [hst t_ld (by omega)]⟩
  | removeShuffleReadTs k pos sl cv tsR ms ws =>
    obtain ⟨hsl, hnd, hts, hms, hsh_m, hws, vals, hlen, hv0, hvl, hld, hdf, hbs⟩ := hv
    refine ⟨hsl, hnd, fun q hq => ?_, hms, hsh_m, hws, vals, hlen, hv0, hvl, fun t ht => ?_,
      hdf, hbs⟩
    · obtain ⟨t_ts, hlt, heq⟩ := hts q hq
      exact ⟨t_ts, by omega, by rwa [hst t_ts (by omega)]⟩
    · obtain ⟨t_ts, t_ld, ha, hb, hmem, htab⟩ := hld t ht
      exact ⟨t_ts, t_ld, ha, by omega, by rwa [hst t_ts (by omega)], by rwa [hst t_ld (by omega)]⟩
  | removeShuffleLoad k pos sl cv tsR ms ws =>
    obtain ⟨hsl, hnd, hts, hms, hsh_m, hws, hnxt, vals, hlen, hv0, hvl, hld, hdf, hbs⟩ := hv
    obtain ⟨t_n, htn_lt, htn_mem⟩ := hnxt
    refine ⟨hsl, hnd, fun q hq => ?_, hms, hsh_m, hws,
      ⟨t_n, by omega, by rwa [hst t_n (by omega)]⟩, vals, hlen, hv0, hvl, fun t ht => ?_,
      hdf, hbs⟩
    · obtain ⟨t_ts, hlt, heq⟩ := hts q hq
      exact ⟨t_ts, by omega, by rwa [hst t_ts (by omega)]⟩
    · obtain ⟨t_ts, t_ld, ha, hb, hmem, htab⟩ := hld t ht
      exact ⟨t_ts, t_ld, ha, by omega, by rwa [hst t_ts (by omega)], by rwa [hst t_ld (by omega)]⟩
  | removeKCas k desc =>
    obtain ⟨pos, L, tsR, ms, vals, hlen, hL, hnd, htsO, hts, hms, hbo, hv0, hld, hdf, hstop,
      hbs⟩ := hv
    obtain ⟨t_s, t_ls, ha, hb, hsmem, hstab⟩ := hstop
    refine ⟨pos, L, tsR, ms, vals, hlen, hL, hnd, htsO, fun q hq => ?_, hms, hbo, hv0,
      fun t ht => ?_, hdf, ⟨t_s, t_ls, ha, by omega, by rwa [hst t_s (by omega)],
        by rwa [hst t_ls (by omega)]⟩, hbs⟩
    · obtain ⟨t_ts, hlt, heq⟩ := hts q hq
      exact ⟨t_ts, by omega, by rwa [hst t_ts (by omega)]⟩
    · obtain ⟨t_ts, t_ld, ha', hb', hmem, htab⟩ := hld t ht
      exact ⟨t_ts, t_ld, ha', by omega, by rwa [hst t_ts (by omega)], by rwa [hst t_ld (by omega)]⟩

/-- Per-process matching between `s.history`, pending response list `R`, linearized calls `L`,
and local execution phase `s.threads p`. -/
@[expose]
def ProcMatch {P K S : Type u} [DecidableEq P] [DecidableEq S] {n : ℕ}
    (hash : K → Fin n) (shard : Fin n → S)
    (states : ℕ → RobinHoodState P K S n) (actor : ℕ → Option P) (N : ℕ)
    (R : History P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp))
    (L : List (LinCall P K)) (p : P) : Prop :=
  let Lp := L.filter fun c => decide (c.call.proc = p)
  (Lp.map LinCall.callIdx = List.range Lp.length) ∧
  (Lp.Pairwise fun c₁ c₂ => c₁.linStep < c₂.linStep) ∧
  match (states N).threads p with
  | .idle =>
    History.procSubhistory R p = [] ∧
    (∀ c ∈ Lp, c.respStep.isSome = true) ∧
    History.procSubhistory (states N).history p = (Lp.map LinCall.call).flatMap OpCall.toEvents
  | .returning resp =>
    History.procSubhistory R p = [.resp p () resp] ∧
    ∃ (prev : List (LinCall P K)) (cl : LinCall P K),
      Lp = prev ++ [cl] ∧
      (∀ c ∈ prev, c.respStep.isSome = true) ∧
      cl.respStep = none ∧
      cl.call.res = resp ∧
      History.procSubhistory (states N).history p =
        (prev.map LinCall.call).flatMap OpCall.toEvents ++ [.inv p () cl.call.op]
  | ph =>
    History.procSubhistory R p = [] ∧
    (∀ c ∈ Lp, c.respStep.isSome = true) ∧
    ∃ (op : SetOp K) (invT : ℕ),
      phaseOp ph = some op ∧
      invT < N ∧
      (∀ c ∈ Lp, c.linStep < invT) ∧
      History.procSubhistory (states N).history p =
        (Lp.map LinCall.call).flatMap OpCall.toEvents ++ [.inv p () op] ∧
      History.invPos (states N).history ⟨p, Lp.length⟩ = some (states invT).history.length ∧
      PhaseValid hash shard states actor N invT p ph

/-- Full forward inductive trace invariant for `robinHoodSystem`. -/
structure TraceInv {P K S : Type u} [DecidableEq P] [DecidableEq K] [DecidableEq S]
    {n : ℕ} (hash : K → Fin n) (shard : Fin n → S)
    (s : RobinHoodState P K S n) : Prop where
  /-- Trace witness packaging states, actors, pending responses `R`, and linearized calls `L`. -/
  witness : ∃ (N : ℕ) (states : ℕ → RobinHoodState P K S n) (actor : ℕ → Option P)
      (R : History P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp))
      (L : List (LinCall P K)),
    states 0 = robinHoodInit P K S n ∧
    states N = s ∧
    (∀ t < N, ∀ sh : S, (states t).timestamps sh ≤ (states (t + 1)).timestamps sh) ∧
    (∀ t < N, ∀ i : Fin n, (states (t + 1)).table i ≠ (states t).table i →
      (states t).timestamps (shard i) < (states (t + 1)).timestamps (shard i)) ∧
    (∀ t < N, (states t).history.length ≤ (states (t + 1)).history.length) ∧
    (∀ t ≤ N, RHInv hash (states t).table) ∧
    (∀ t < N, tableKeys (states (t + 1)).table ≠ tableKeys (states t).table →
      ∃ c ∈ L, c.linStep = t) ∧
    History.IsRespList R ∧
    (∀ c ∈ L, c.invStep < c.linStep ∧ c.linStep < N ∧
      actor c.linStep = some c.call.proc ∧
      (∀ t_r, c.respStep = some t_r → c.linStep < t_r ∧ t_r < N) ∧
      History.invPos s.history ⟨c.call.proc, c.callIdx⟩ = some (states c.invStep).history.length ∧
      (∀ t_r, c.respStep = some t_r →
        History.respPos s.history ⟨c.call.proc, c.callIdx⟩ = some (states t_r).history.length) ∧
      (c.respStep = none → History.respPos s.history ⟨c.call.proc, c.callIdx⟩ = none)) ∧
    (∀ c ∈ L, setStep (tableKeys (states c.linStep).table) c.call.op =
      (tableKeys (states (c.linStep + 1)).table, c.call.res)) ∧
    (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.linStep = c₂.linStep → c₁ = c₂) ∧
    (∀ p : P, ProcMatch hash shard states actor N R L p)

/-- Well-formedness of `(states N).history ++ R` from `ProcMatch`. -/
theorem wellFormed_of_procMatch {P K S : Type u} [DecidableEq P]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S}
    {states : ℕ → RobinHoodState P K S n} {actor : ℕ → Option P} {N : ℕ}
    {R : History P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)}
    {L : List (LinCall P K)}
    (hpm : ∀ p, ProcMatch hash shard states actor N R L p) :
    History.WellFormed ((states N).history ++ R) := by
  intro p
  rw [History.procSubhistory_append]
  obtain ⟨_, _, hmatch⟩ := hpm p
  cases htp : (states N).threads p with
  | idle =>
    rw [htp] at hmatch
    obtain ⟨hR, _, hH⟩ := hmatch
    rw [hR, List.append_nil, hH]
    exact History.isSequential_flatMap_toEvents _
  | returning resp =>
    rw [htp] at hmatch
    obtain ⟨hR, prev, cl, _, _, _, rfl, hH⟩ := hmatch
    rw [hR, hH]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      History.isSequential_append_pair
        (Op := fun _ : Unit => SetOp K) (Resp := fun _ : Unit => SetResp)
        (History.isSequential_flatMap_toEvents _)
        (by rw [History.length_flatMap_toEvents]; omega) p () cl.call.op cl.call.res
  | _ =>
    rw [htp] at hmatch
    obtain ⟨hR, _, op, _, _, _, _, hH, _, _⟩ := hmatch
    rw [hR, List.append_nil, hH]
    exact History.isSequential_flatMap_toEvents_append_inv
      (Op := fun _ : Unit => SetOp K) (Resp := fun _ : Unit => SetResp) _ p () op

private theorem procMatch_frame_nonhist {P K S : Type u} [DecidableEq P]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S}
    {states : ℕ → RobinHoodState P K S n} {actor : ℕ → Option P} {N : ℕ}
    {R : History P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)}
    {L : List (LinCall P K)} {s' : RobinHoodState P K S n} {p q : P}
    (hq_th : s'.threads q = (states N).threads q)
    (hhist : s'.history = (states N).history)
    (hpm : ProcMatch hash shard states actor N R L q) :
    ProcMatch hash shard (extStates states N s') (extActor actor N p) (N + 1) R L q := by
  obtain ⟨hidx, hpw, hmatch⟩ := hpm
  refine ⟨hidx, hpw, ?_⟩
  rw [extStates_succ, hq_th, hhist]
  cases hth : (states N).threads q with
  | idle => rw [hth] at hmatch; exact hmatch
  | returning resp => rw [hth] at hmatch; exact hmatch
  | _ =>
    rw [hth] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hH, hinvP, hv⟩ := hmatch
    refine ⟨hR, hresp, op, invT, hop, by omega, hlin_lt, hH,
      by rwa [extStates_le states N s' (by omega)],
      phaseValid_mono (fun t ht => extStates_le states N s' ht)
        (fun t ht => extActor_lt actor N p ht) hv⟩

private theorem procMatch_frame_append_other {P K S : Type u} [DecidableEq P]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S}
    {states : ℕ → RobinHoodState P K S n} {actor : ℕ → Option P} {N : ℕ}
    {R R' : History P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)}
    {L L' : List (LinCall P K)} {s' : RobinHoodState P K S n} {p q : P}
    {ev : Event P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)}
    (hq_th : s'.threads q = (states N).threads q)
    (hhist : s'.history = (states N).history ++ [ev])
    (hev_ne : ev.proc ≠ q)
    (hRq : History.procSubhistory R' q = History.procSubhistory R q)
    (hLq : L'.filter (fun c => decide (c.call.proc = q)) =
      L.filter (fun c => decide (c.call.proc = q)))
    (hpm : ProcMatch hash shard states actor N R L q) :
    ProcMatch hash shard (extStates states N s') (extActor actor N p) (N + 1) R' L' q := by
  obtain ⟨hidx, hpw, hmatch⟩ := hpm
  have hHq : History.procSubhistory s'.history q = History.procSubhistory (states N).history q := by
    simp only [hhist, History.procSubhistory_append, History.procSubhistory_cons, hev_ne,
      ↓reduceIte, History.procSubhistory_nil, List.append_nil]
  refine ⟨by rwa [hLq], by rwa [hLq], ?_⟩
  rw [extStates_succ, hq_th, hHq, hRq, hLq]
  cases hth : (states N).threads q with
  | idle => rw [hth] at hmatch; exact hmatch
  | returning resp => rw [hth] at hmatch; exact hmatch
  | _ =>
    rw [hth] at hmatch
    obtain ⟨hR, hresp, op, invT, hop, hinv_lt, hlin_lt, hH, hinvP, hv⟩ := hmatch
    refine ⟨hR, hresp, op, invT, hop, by omega, hlin_lt, hH, ?_,
      phaseValid_mono (fun t ht => extStates_le states N s' ht)
        (fun t ht => extActor_lt actor N p ht) hv⟩
    rw [hhist, extStates_le states N s' (by omega)]
    exact invPos_append_of_eq hinvP [ev]

/-! ### Base Case and Generic Step Preservation Lemmas -/

/-- Base case: `robinHoodInit` satisfies `TraceInv`. -/
theorem traceInv_init {P K S : Type u} [DecidableEq P] [DecidableEq K] [DecidableEq S]
    {n : ℕ} (hn : 0 < n) (hash : K → Fin n) (shard : Fin n → S) :
    TraceInv hash shard (robinHoodInit P K S n) := by
  refine ⟨⟨0, fun _ => robinHoodInit P K S n, fun _ => none, [], [], rfl, rfl,
    fun _ h => by omega, fun _ h => by omega, fun _ h => by omega,
    fun _ _ => rhInv_empty hn hash, fun _ h => by omega, nofun,
    fun _ hc => False.elim (List.not_mem_nil hc),
    fun _ hc => False.elim (List.not_mem_nil hc),
    fun _ hc => False.elim (List.not_mem_nil hc), fun p => ?_⟩⟩
  refine ⟨rfl, List.Pairwise.nil, ?_⟩
  simp only [robinHoodInit_threads, robinHoodInit_history, History.procSubhistory_nil,
    List.filter_nil, List.map_nil, List.flatMap_nil]
  exact ⟨trivial, fun _ hc => False.elim (List.not_mem_nil hc), trivial⟩

/-- Preserve `TraceInv` across an `.invoke p` transition. -/
theorem traceInv_invoke {P K S : Type u} [DecidableEq P] [DecidableEq K] [DecidableEq S]
    {n : ℕ} {hash : K → Fin n} {shard : Fin n → S}
    {s s' : RobinHoodState P K S n} {p : P}
    (hinv : TraceInv hash shard s) (htr : robinHoodInvoke s p s') :
    TraceInv hash shard s' := by
  obtain ⟨N, states, actor, R, L, hinit, hsN, hts_m, htab_ts, hhist_m, hrh, hmut, hR_resp,
    hL_b, hL_st, hL_inj, hpm⟩ := hinv.witness
  obtain ⟨hp_idle, hcases⟩ := htr
  have hinv_gen : ∀ (op : SetOp K) (ph : RobinHoodPhase K S n),
      s' = { s with
        threads := Function.update s.threads p ph
        history := s.history ++ [.inv p () op] } →
      phaseOp ph = some op →
      PhaseValid hash shard (extStates states N s') (extActor actor N p) (N + 1) N p ph →
      TraceInv hash shard s' := by
    intro op ph hs'_eq hop_ph hv_ph
    have hs'_tab : s'.table = s.table := by rw [hs'_eq]
    have hs'_ts : s'.timestamps = s.timestamps := by rw [hs'_eq]
    have hs'_hist : s'.history = s.history ++ [.inv p () op] := by rw [hs'_eq]
    refine ⟨⟨N + 1, extStates states N s', extActor actor N p, R, L,
      by rw [extStates_le _ _ _ (Nat.zero_le N), hinit],
      extStates_succ states N s', ?_, ?_, ?_, ?_, ?_, hR_resp, ?_, ?_, hL_inj, ?_⟩⟩
    · intro t ht sh
      by_cases hlt : t < N
      · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]; exact hts_m t hlt sh
      · obtain rfl : t = N := by omega
        rw [extStates_le _ _ _ le_rfl, extStates_succ, hsN, hs'_ts]
    · intro t ht i hne
      by_cases hlt : t < N
      · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)] at hne ⊢
        exact htab_ts t hlt i hne
      · obtain rfl : t = N := by omega
        rw [extStates_le _ _ _ le_rfl, extStates_succ, hsN, hs'_tab] at hne
        exact absurd rfl hne
    · intro t ht
      by_cases hlt : t < N
      · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]; exact hhist_m t hlt
      · obtain rfl : t = N := by omega
        rw [extStates_le _ _ _ le_rfl, extStates_succ, hsN, hs'_hist, List.length_append]
        omega
    · intro t ht
      by_cases hle : t ≤ N
      · rw [extStates_le _ _ _ hle]; exact hrh t hle
      · obtain rfl : t = N + 1 := by omega
        rw [extStates_succ, hs'_tab, ← hsN]; exact hrh N le_rfl
    · intro t ht hne
      by_cases hlt : t < N
      · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)] at hne
        exact hmut t hlt hne
      · obtain rfl : t = N := by omega
        rw [extStates_le _ _ _ le_rfl, extStates_succ, hsN, hs'_tab] at hne
        exact absurd rfl hne
    · intro c hc
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hL_b c hc
      refine ⟨h1, by omega, by rwa [extActor_lt _ _ _ h2],
        fun t_r htr' => ⟨(h4 t_r htr').1, by have := (h4 t_r htr').2; omega⟩, ?_, ?_, ?_⟩
      · rw [hs'_hist, extStates_le _ _ _ (by omega)]
        exact invPos_append_of_eq h5 _
      · intro t_r htr'
        have := (h4 t_r htr').2
        rw [hs'_hist, extStates_le _ _ _ (by omega)]
        exact respPos_append_of_eq (h6 t_r htr') _
      · intro hnone
        have hqp : p ≠ c.call.proc := by
          intro heq
          obtain ⟨_, _, hm⟩ := hpm p
          rw [hsN, hp_idle] at hm
          have hsome := hm.2.1 c (List.mem_filter.mpr ⟨hc, decide_eq_true heq.symm⟩)
          rw [hnone] at hsome
          exact Bool.noConfusion hsome
        rw [hs'_hist, respPos_append_of_ne_proc (by simp [hqp])]
        exact h7 hnone
    · intro c hc
      have hlt := (hL_b c hc).2.1
      rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]
      exact hL_st c hc
    · intro q
      by_cases hqp : q = p
      · subst hqp
        obtain ⟨hidx, hpw, hmatch⟩ := hpm q
        rw [hsN, hp_idle] at hmatch
        obtain ⟨hRq, hresp, hHq⟩ := hmatch
        refine ⟨hidx, hpw, ?_⟩
        rw [extStates_succ]
        have hth' : s'.threads q = ph := by rw [hs'_eq]; exact Function.update_self q ph s.threads
        rw [hth']
        have hinv_p : History.invPos s'.history
            ⟨q, (L.filter fun c => decide (c.call.proc = q)).length⟩ =
            some (extStates states N s' N).history.length := by
          rw [hs'_hist, extStates_le _ _ _ le_rfl, hsN]
          have hlen : (History.procSubhistory s.history q).length =
              2 * (L.filter fun c => decide (c.call.proc = q)).length := by
            rw [hHq, History.length_flatMap_toEvents, List.length_map]
          simpa only [History.invPos, ← hlen, Event.proc_inv] using
            nthProcPos_append_singleton_self s.history (.inv q () op)
        have hHq' : History.procSubhistory s'.history q =
            ((L.filter fun c => decide (c.call.proc = q)).map LinCall.call).flatMap OpCall.toEvents
              ++ [.inv q () op] := by
          simp only [hs'_hist, History.procSubhistory_append, hHq, History.procSubhistory_cons,
            Event.proc_inv, ↓reduceIte, History.procSubhistory_nil]
        have hlin_lt : ∀ c ∈ L.filter (fun c => decide (c.call.proc = q)), c.linStep < N :=
          fun c hc => (hL_b c (List.mem_filter.mp hc).1).2.1
        cases ph with
        | idle => nomatch hop_ph
        | returning _ => nomatch hop_ph
        | _ => exact ⟨hRq, hresp, op, N, hop_ph, Nat.lt_succ_self N, hlin_lt, hHq', hinv_p, hv_ph⟩
      · exact procMatch_frame_append_other
          (by rw [hs'_eq]; dsimp only; rw [Function.update_of_ne hqp, ← hsN])
          (by rw [hs'_hist, hsN]) (by simp [Ne.symm hqp]) rfl rfl (hpm q)
  rcases hcases with ⟨k, hs'_eq⟩ | ⟨k, hs'_eq⟩ | ⟨k, hs'_eq⟩
  · exact hinv_gen (.contains k) (.containsReadTs k 0 []) hs'_eq rfl
      ⟨rfl, fun _ hj => by omega⟩
  · exact hinv_gen (.add k) (.addReadTs k k 0 0 [] [] []) hs'_eq rfl
      ⟨Nat.zero_le n, List.nodup_nil,
        fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h),
        [], rfl, fun _ h => by omega, fun _ h => by omega,
        fun _ _ _ => by rw [Nat.zero_add, applyUpdates_nil]⟩
  · exact hinv_gen (.remove k) (.removeReadTs k 0 []) hs'_eq rfl
      ⟨rfl, fun _ hj => by omega⟩

/-- Shared helper for non-linearizing, non-mutating implementation steps of process `p`. -/
theorem traceInv_local_step {P K S : Type u} [DecidableEq P] [DecidableEq K] [DecidableEq S]
    {n : ℕ} {hash : K → Fin n} {shard : Fin n → S}
    {N : ℕ} {states : ℕ → RobinHoodState P K S n} {actor : ℕ → Option P}
    {R : History P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)}
    {L : List (LinCall P K)} {p : P} {ph' : RobinHoodPhase K S n} {op : SetOp K} {invT : ℕ}
    (hinit : states 0 = robinHoodInit P K S n)
    (hts_m : ∀ t < N, ∀ sh : S, (states t).timestamps sh ≤ (states (t + 1)).timestamps sh)
    (htab_ts : ∀ t < N, ∀ i : Fin n, (states (t + 1)).table i ≠ (states t).table i →
      (states t).timestamps (shard i) < (states (t + 1)).timestamps (shard i))
    (hhist_m : ∀ t < N, (states t).history.length ≤ (states (t + 1)).history.length)
    (hrh : ∀ t ≤ N, RHInv hash (states t).table)
    (hmut : ∀ t < N, tableKeys (states (t + 1)).table ≠ tableKeys (states t).table →
      ∃ c ∈ L, c.linStep = t)
    (hR_resp : History.IsRespList R)
    (hL_b : ∀ c ∈ L, c.invStep < c.linStep ∧ c.linStep < N ∧
      actor c.linStep = some c.call.proc ∧
      (∀ t_r, c.respStep = some t_r → c.linStep < t_r ∧ t_r < N) ∧
      History.invPos (states N).history ⟨c.call.proc, c.callIdx⟩ =
        some (states c.invStep).history.length ∧
      (∀ t_r, c.respStep = some t_r →
        History.respPos (states N).history ⟨c.call.proc, c.callIdx⟩ =
          some (states t_r).history.length) ∧
      (c.respStep = none → History.respPos (states N).history ⟨c.call.proc, c.callIdx⟩ = none))
    (hL_st : ∀ c ∈ L, setStep (tableKeys (states c.linStep).table) c.call.op =
      (tableKeys (states (c.linStep + 1)).table, c.call.res))
    (hL_inj : ∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.linStep = c₂.linStep → c₁ = c₂)
    (hpm : ∀ q, ProcMatch hash shard states actor N R L q)
    (hp_inv : invT < N ∧
      (∀ c ∈ L.filter (fun c => decide (c.call.proc = p)), c.linStep < invT) ∧
      History.procSubhistory R p = [] ∧
      (∀ c ∈ L.filter (fun c => decide (c.call.proc = p)), c.respStep.isSome = true) ∧
      History.procSubhistory (states N).history p =
        ((L.filter fun c => decide (c.call.proc = p)).map LinCall.call).flatMap OpCall.toEvents ++
          [.inv p () op] ∧
      History.invPos (states N).history ⟨p, (L.filter fun c => decide (c.call.proc = p)).length⟩ =
        some (states invT).history.length)
    (hop' : phaseOp ph' = some op)
    (hv' : PhaseValid hash shard
      (extStates states N { states N with threads := Function.update (states N).threads p ph' })
      (extActor actor N p) (N + 1) invT p ph') :
    TraceInv hash shard { states N with threads := Function.update (states N).threads p ph' } := by
  let s' : RobinHoodState P K S n :=
    { states N with threads := Function.update (states N).threads p ph' }
  refine ⟨⟨N + 1, extStates states N s', extActor actor N p, R, L,
    by rw [extStates_le _ _ _ (Nat.zero_le N), hinit], extStates_succ states N s',
    ?_, ?_, ?_, ?_, ?_, hR_resp, ?_, ?_, hL_inj, ?_⟩⟩
  · intro t ht sh
    by_cases hlt : t < N
    · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]; exact hts_m t hlt sh
    · obtain rfl : t = N := by omega
      rw [extStates_le _ _ _ le_rfl, extStates_succ]
  · intro t ht i hne
    by_cases hlt : t < N
    · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)] at hne ⊢
      exact htab_ts t hlt i hne
    · obtain rfl : t = N := by omega
      rw [extStates_le _ _ _ le_rfl, extStates_succ] at hne
      exact absurd rfl hne
  · intro t ht
    by_cases hlt : t < N
    · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]; exact hhist_m t hlt
    · obtain rfl : t = N := by omega
      rw [extStates_le _ _ _ le_rfl, extStates_succ]
  · intro t ht
    by_cases hle : t ≤ N
    · rw [extStates_le _ _ _ hle]; exact hrh t hle
    · obtain rfl : t = N + 1 := by omega
      rw [extStates_succ]; exact hrh N le_rfl
  · intro t ht hne
    by_cases hlt : t < N
    · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)] at hne
      exact hmut t hlt hne
    · obtain rfl : t = N := by omega
      rw [extStates_le _ _ _ le_rfl, extStates_succ] at hne
      exact absurd rfl hne
  · intro c hc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hL_b c hc
    refine ⟨h1, by omega, by rwa [extActor_lt _ _ _ h2],
      fun t_r htr' => ⟨(h4 t_r htr').1, by have := (h4 t_r htr').2; omega⟩,
      by rwa [extStates_le _ _ _ (by omega)],
      fun t_r htr' => by
        have := (h4 t_r htr').2
        rw [extStates_le _ _ _ (by omega)]; exact h6 t_r htr',
      h7⟩
  · intro c hc
    have hlt := (hL_b c hc).2.1
    rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]
    exact hL_st c hc
  · intro q
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨hidx, hpw, _⟩ := hpm q
      refine ⟨hidx, hpw, ?_⟩
      rw [extStates_succ]
      dsimp only [s']
      rw [Function.update_self]
      have hinv_p' : History.invPos (states N).history
          ⟨q, (L.filter fun c => decide (c.call.proc = q)).length⟩ =
          some (extStates states N s' invT).history.length := by
        rw [extStates_le _ _ _ (by omega)]; exact hp_inv.2.2.2.2.2
      cases ph' with
      | idle => nomatch hop'
      | returning _ => nomatch hop'
      | _ =>
        exact ⟨hp_inv.2.2.1, hp_inv.2.2.2.1, op, invT, hop', by omega, hp_inv.2.1,
          hp_inv.2.2.2.2.1, hinv_p', hv'⟩
    · exact procMatch_frame_nonhist (by dsimp only [s']; exact Function.update_of_ne hqp _ _)
        rfl (hpm q)

/-- Shared helper for entering `.returning resp` (linearizing process `p`'s current operation `op`
at step `linT`, with optional table/timestamp update `table'`/`ts'`). -/
theorem traceInv_linearize_step {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S}
    {N : ℕ} {states : ℕ → RobinHoodState P K S n} {actor : ℕ → Option P}
    {R : History P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)}
    {L : List (LinCall P K)} {p : P} {op : SetOp K} {resp : SetResp} {invT linT : ℕ}
    {table' : Fin n → Option K} {ts' : S → ℕ}
    (hinit : states 0 = robinHoodInit P K S n)
    (hts_m : ∀ t < N, ∀ sh : S, (states t).timestamps sh ≤ (states (t + 1)).timestamps sh)
    (htab_ts : ∀ t < N, ∀ i : Fin n, (states (t + 1)).table i ≠ (states t).table i →
      (states t).timestamps (shard i) < (states (t + 1)).timestamps (shard i))
    (hhist_m : ∀ t < N, (states t).history.length ≤ (states (t + 1)).history.length)
    (hrh : ∀ t ≤ N, RHInv hash (states t).table)
    (hmut : ∀ t < N, tableKeys (states (t + 1)).table ≠ tableKeys (states t).table →
      ∃ c ∈ L, c.linStep = t)
    (hR_resp : History.IsRespList R)
    (hL_b : ∀ c ∈ L, c.invStep < c.linStep ∧ c.linStep < N ∧
      actor c.linStep = some c.call.proc ∧
      (∀ t_r, c.respStep = some t_r → c.linStep < t_r ∧ t_r < N) ∧
      History.invPos (states N).history ⟨c.call.proc, c.callIdx⟩ =
        some (states c.invStep).history.length ∧
      (∀ t_r, c.respStep = some t_r →
        History.respPos (states N).history ⟨c.call.proc, c.callIdx⟩ =
          some (states t_r).history.length) ∧
      (c.respStep = none → History.respPos (states N).history ⟨c.call.proc, c.callIdx⟩ = none))
    (hL_st : ∀ c ∈ L, setStep (tableKeys (states c.linStep).table) c.call.op =
      (tableKeys (states (c.linStep + 1)).table, c.call.res))
    (hL_inj : ∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.linStep = c₂.linStep → c₁ = c₂)
    (hpm : ∀ q, ProcMatch hash shard states actor N R L q)
    (hp_inv : invT < N ∧
      (∀ c ∈ L.filter (fun c => decide (c.call.proc = p)), c.linStep < invT) ∧
      History.procSubhistory R p = [] ∧
      (∀ c ∈ L.filter (fun c => decide (c.call.proc = p)), c.respStep.isSome = true) ∧
      History.procSubhistory (states N).history p =
        ((L.filter fun c => decide (c.call.proc = p)).map LinCall.call).flatMap OpCall.toEvents ++
          [.inv p () op] ∧
      History.invPos (states N).history ⟨p, (L.filter fun c => decide (c.call.proc = p)).length⟩ =
        some (states invT).history.length)
    (hts_step : ∀ sh : S, (states N).timestamps sh ≤ ts' sh)
    (htab_step : ∀ i : Fin n, table' i ≠ (states N).table i →
      (states N).timestamps (shard i) < ts' (shard i))
    (hrh' : RHInv hash table')
    (hlin_gt : invT < linT) (hlin_le : linT ≤ N)
    (hlin_act : extActor actor N p linT = some p)
    (hlin_mut : tableKeys table' ≠ tableKeys (states N).table → linT = N)
    (hlin_step : setStep (tableKeys (extStates states N
      { states N with
          table := table', timestamps := ts',
          threads := Function.update (states N).threads p (.returning resp) } linT).table) op =
      (tableKeys (extStates states N
        { states N with
            table := table', timestamps := ts',
            threads := Function.update (states N).threads p (.returning resp) }
          (linT + 1)).table, resp)) :
    TraceInv hash shard
      { states N with
          table := table'
          timestamps := ts'
          threads := Function.update (states N).threads p (.returning resp) } := by
  let s' : RobinHoodState P K S n :=
    { states N with
        table := table'
        timestamps := ts'
        threads := Function.update (states N).threads p (.returning resp) }
  let Lp := L.filter fun c => decide (c.call.proc = p)
  let cNew : LinCall P K := ⟨⟨p, (), op, resp⟩, Lp.length, invT, linT, none⟩
  let L' := L ++ [cNew]
  let R' := R ++ [.resp p () resp]
  have hnew_ne : ∀ c ∈ L, c.linStep ≠ linT := by
    intro c hc heq
    have hlt := (hL_b c hc).2.1
    have hact_c : actor c.linStep = some c.call.proc := (hL_b c hc).2.2.1
    by_cases hltN : linT < N
    · rw [extActor_lt _ _ _ hltN, ← heq, hact_c] at hlin_act
      have hp_eq : c.call.proc = p := Option.some.inj hlin_act
      have hcp : c ∈ Lp := List.mem_filter.mpr ⟨hc, decide_eq_true hp_eq⟩
      have := hp_inv.2.1 c hcp
      omega
    · omega
  have hL'_inj : ∀ c₁ ∈ L', ∀ c₂ ∈ L', c₁.linStep = c₂.linStep → c₁ = c₂ := by
    intro c₁ h₁ c₂ h₂ heq
    rcases List.mem_append.mp h₁ with h₁ | h₁ <;> rcases List.mem_append.mp h₂ with h₂ | h₂
    · exact hL_inj c₁ h₁ c₂ h₂ heq
    · rw [List.mem_singleton.mp h₂] at heq; exact absurd heq (hnew_ne c₁ h₁)
    · rw [List.mem_singleton.mp h₁] at heq; exact absurd heq.symm (hnew_ne c₂ h₂)
    · rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂]
  have hresp_none : History.respPos (states N).history ⟨p, Lp.length⟩ = none := by
    cases hh : History.respPos (states N).history ⟨p, Lp.length⟩ with
    | none => rfl
    | some _ =>
      have hlt := (History.nthProcPos_isSome_iff p (states N).history (2 * Lp.length + 1)).mp
        (by simp only [History.respPos] at hh; rw [hh]; rfl)
      have hHp_eq := hp_inv.2.2.2.2.1
      rw [hHp_eq, List.length_append, History.length_flatMap_toEvents, List.length_map,
        List.length_singleton] at hlt
      change 2 * Lp.length + 1 < 2 * Lp.length + 1 at hlt
      omega
  refine ⟨⟨N + 1, extStates states N s', extActor actor N p, R', L',
    by rw [extStates_le _ _ _ (Nat.zero_le N), hinit], extStates_succ states N s',
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hL'_inj, ?_⟩⟩
  · intro t ht sh
    by_cases hlt : t < N
    · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]; exact hts_m t hlt sh
    · obtain rfl : t = N := by omega
      rw [extStates_le _ _ _ le_rfl, extStates_succ]; exact hts_step sh
  · intro t ht i hne
    by_cases hlt : t < N
    · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)] at hne ⊢
      exact htab_ts t hlt i hne
    · obtain rfl : t = N := by omega
      rw [extStates_le _ _ _ le_rfl, extStates_succ] at hne ⊢
      exact htab_step i hne
  · intro t ht
    by_cases hlt : t < N
    · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]; exact hhist_m t hlt
    · obtain rfl : t = N := by omega
      rw [extStates_le _ _ _ le_rfl, extStates_succ]
  · intro t ht
    by_cases hle : t ≤ N
    · rw [extStates_le _ _ _ hle]; exact hrh t hle
    · obtain rfl : t = N + 1 := by omega
      rw [extStates_succ]; exact hrh'
  · intro t ht hne
    by_cases hlt : t < N
    · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)] at hne
      obtain ⟨c, hc, hlin⟩ := hmut t hlt hne
      exact ⟨c, List.mem_append_left _ hc, hlin⟩
    · obtain rfl : t = N := by omega
      rw [extStates_le _ _ _ le_rfl, extStates_succ] at hne
      exact ⟨cNew, List.mem_append_right _ List.mem_cons_self, hlin_mut hne⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hR_resp e he
    · rw [List.mem_singleton.mp he]; rfl
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hL_b c hc
      refine ⟨h1, by omega, by rwa [extActor_lt _ _ _ h2],
        fun t_r htr' => ⟨(h4 t_r htr').1, by have := (h4 t_r htr').2; omega⟩,
        by rwa [extStates_le _ _ _ (by omega)],
        fun t_r htr' => by
          have := (h4 t_r htr').2
          rw [extStates_le _ _ _ (by omega)]; exact h6 t_r htr',
        h7⟩
    · rw [List.mem_singleton.mp hc]
      dsimp only [cNew]
      refine ⟨hlin_gt, by omega, hlin_act, by rintro _ ⟨⟩, ?_, by rintro _ ⟨⟩,
        fun _ => hresp_none⟩
      rw [extStates_le _ _ _ (by omega)]
      exact hp_inv.2.2.2.2.2
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · have hlt := (hL_b c hc).2.1
      rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]
      exact hL_st c hc
    · rw [List.mem_singleton.mp hc]
      exact hlin_step
  · intro q
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨hidx, hpw, _⟩ := hpm q
      have hLq : L'.filter (fun c => decide (c.call.proc = q)) = Lp ++ [cNew] := by
        simp only [L', List.filter_append, List.filter_cons, List.filter_nil, cNew, decide_true,
          ↓reduceIte, Lp]
      refine ⟨?_, ?_, ?_⟩
      · rw [hLq, List.map_append, List.map_cons, List.map_nil, List.length_append,
          List.length_singleton, List.range_succ, hidx]
      · rw [hLq, List.pairwise_append]
        exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; dsimp only [cNew]
          have := hp_inv.2.1 a ha; have := hlin_gt; omega⟩
      · rw [extStates_succ]
        dsimp only [s']
        rw [Function.update_self]
        refine ⟨?_, Lp, cNew, hLq, hp_inv.2.2.2.1, rfl, rfl, hp_inv.2.2.2.2.1⟩
        simp only [R', History.procSubhistory_append, hp_inv.2.2.1, List.nil_append,
          History.procSubhistory_cons, Event.proc_resp, ↓reduceIte, History.procSubhistory_nil]
    · have hLq : L'.filter (fun c => decide (c.call.proc = q)) =
          L.filter (fun c => decide (c.call.proc = q)) := by
        simp only [L', List.filter_append, List.filter_cons, List.filter_nil, cNew,
          Ne.symm hqp, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      have hRq : History.procSubhistory R' q = History.procSubhistory R q := by
        simp only [R', History.procSubhistory_append, History.procSubhistory_cons, Event.proc_resp,
          Ne.symm hqp, ↓reduceIte, History.procSubhistory_nil, List.append_nil]
      obtain ⟨hidx, hpw, hmatch⟩ := hpm q
      refine ⟨by rwa [hLq], by rwa [hLq], ?_⟩
      rw [extStates_succ]
      dsimp only [s']
      rw [Function.update_of_ne hqp, hRq, hLq]
      cases hth : (states N).threads q with
      | idle => rw [hth] at hmatch; exact hmatch
      | returning r => rw [hth] at hmatch; exact hmatch
      | _ =>
        rw [hth] at hmatch
        obtain ⟨hR, hresp, opq, invTq, hopq, hinv_lt, hlin_lt, hHq, hinvPq, hvq⟩ := hmatch
        refine ⟨hR, hresp, opq, invTq, hopq, by omega, hlin_lt, hHq,
          by rwa [extStates_le _ _ _ (by omega)],
          phaseValid_mono (fun t ht => extStates_le states N s' ht)
            (fun t ht => extActor_lt actor N p ht) hvq⟩

/-- Preserve `TraceInv` across a `.returning resp` step of process `p`. -/
theorem traceInv_returning_step {P K S : Type u} [DecidableEq P] [DecidableEq K]
    [DecidableEq S] {n : ℕ} {hash : K → Fin n} {shard : Fin n → S}
    {N : ℕ} {states : ℕ → RobinHoodState P K S n} {actor : ℕ → Option P}
    {R : History P (fun _ : Unit => SetOp K) (fun _ : Unit => SetResp)}
    {L : List (LinCall P K)} {p : P} {resp : SetResp}
    (hinit : states 0 = robinHoodInit P K S n)
    (hts_m : ∀ t < N, ∀ sh : S, (states t).timestamps sh ≤ (states (t + 1)).timestamps sh)
    (htab_ts : ∀ t < N, ∀ i : Fin n, (states (t + 1)).table i ≠ (states t).table i →
      (states t).timestamps (shard i) < (states (t + 1)).timestamps (shard i))
    (hhist_m : ∀ t < N, (states t).history.length ≤ (states (t + 1)).history.length)
    (hrh : ∀ t ≤ N, RHInv hash (states t).table)
    (hmut : ∀ t < N, tableKeys (states (t + 1)).table ≠ tableKeys (states t).table →
      ∃ c ∈ L, c.linStep = t)
    (hR_resp : History.IsRespList R)
    (hL_b : ∀ c ∈ L, c.invStep < c.linStep ∧ c.linStep < N ∧
      actor c.linStep = some c.call.proc ∧
      (∀ t_r, c.respStep = some t_r → c.linStep < t_r ∧ t_r < N) ∧
      History.invPos (states N).history ⟨c.call.proc, c.callIdx⟩ =
        some (states c.invStep).history.length ∧
      (∀ t_r, c.respStep = some t_r →
        History.respPos (states N).history ⟨c.call.proc, c.callIdx⟩ =
          some (states t_r).history.length) ∧
      (c.respStep = none → History.respPos (states N).history ⟨c.call.proc, c.callIdx⟩ = none))
    (hL_st : ∀ c ∈ L, setStep (tableKeys (states c.linStep).table) c.call.op =
      (tableKeys (states (c.linStep + 1)).table, c.call.res))
    (hL_inj : ∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.linStep = c₂.linStep → c₁ = c₂)
    (hpm : ∀ q, ProcMatch hash shard states actor N R L q)
    (htp : (states N).threads p = .returning resp) :
    TraceInv hash shard
      { states N with
          threads := Function.update (states N).threads p .idle
          history := (states N).history ++ [.resp p () resp] } := by
  let s' : RobinHoodState P K S n :=
    { states N with
        threads := Function.update (states N).threads p .idle
        history := (states N).history ++ [.resp p () resp] }
  let upd : LinCall P K → LinCall P K := fun c =>
    if c.call.proc = p ∧ c.respStep.isNone then { c with respStep := some N } else c
  let L' := L.map upd
  let R' := R.filter fun e => decide (e.proc ≠ p)
  obtain ⟨hidx_p, hpw_p, hmatch_p⟩ := hpm p
  rw [htp] at hmatch_p
  obtain ⟨hRp, prev, cl, hLp_eq, hprev_some, hcl_none, hcl_res, hHp⟩ := hmatch_p
  have hcl_idx : cl.callIdx = prev.length := by
    have hmap := hidx_p
    rw [hLp_eq, List.map_append, List.map_cons, List.map_nil, List.length_append,
      List.length_singleton, List.range_succ] at hmap
    have hlast := congrArg (·[prev.length]?) hmap
    have hlen_m : (prev.map LinCall.callIdx).length = prev.length := by simp
    have hlen_r : (List.range prev.length).length = prev.length := by simp
    rw [List.getElem?_append_right (by omega), hlen_m, Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_append_right (by omega), hlen_r, Nat.sub_self, List.getElem?_cons_zero]
      at hlast
    exact Option.some.inj hlast
  have hupd_id_of_ne : ∀ c ∈ L, c.call.proc ≠ p → upd c = c := by
    intro c _ hne; simp [upd, hne]
  have hupd_id_of_some : ∀ c ∈ L, c.respStep.isSome = true → upd c = c := by
    intro c _ hs; simp only [upd]
    cases hr : c.respStep with
    | none => rw [hr] at hs; exact Bool.noConfusion hs
    | some _ => simp
  have hcl_proc : cl.call.proc = p := by
    have hcl_mem : cl ∈ L.filter (fun c => decide (c.call.proc = p)) := by
      rw [hLp_eq]; exact List.mem_append_right _ List.mem_cons_self
    exact of_decide_eq_true (List.mem_filter.mp hcl_mem).2
  have hupd_cl : upd cl = { cl with respStep := some N } := by
    simp [upd, hcl_proc, hcl_none]
  have hupd_eq_cl : ∀ c ∈ L, c.call.proc = p → c.respStep = none → c = cl := by
    intro c hc hcp hrn
    have hmem : c ∈ L.filter (fun x => decide (x.call.proc = p)) :=
      List.mem_filter.mpr ⟨hc, decide_eq_true hcp⟩
    rw [hLp_eq] at hmem
    rcases List.mem_append.mp hmem with hp_m | hs_m
    · have hs := hprev_some c hp_m
      rw [hrn] at hs; exact Bool.noConfusion hs
    · exact List.mem_singleton.mp hs_m
  have hupd_lin : ∀ c, (upd c).linStep = c.linStep := by
    intro c; dsimp only [upd]; split_ifs <;> rfl
  have hupd_call : ∀ c, (upd c).call = c.call := by
    intro c; dsimp only [upd]; split_ifs <;> rfl
  have hL'_inj : ∀ c₁ ∈ L', ∀ c₂ ∈ L', c₁.linStep = c₂.linStep → c₁ = c₂ := by
    intro c₁ h₁ c₂ h₂ heq
    obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨a₂, ha₂, rfl⟩ := List.mem_map.mp h₂
    rw [hupd_lin, hupd_lin] at heq
    rw [hL_inj a₁ ha₁ a₂ ha₂ heq]
  have hcl_respPos :
      History.respPos s'.history ⟨p, cl.callIdx⟩ = some (states N).history.length := by
    have hlen : (History.procSubhistory (states N).history p).length = 2 * cl.callIdx + 1 := by
      rw [hHp, List.length_append, History.length_flatMap_toEvents, List.length_map,
        List.length_singleton, hcl_idx]
    simpa only [History.respPos, ← hlen, Event.proc_resp, s'] using
      nthProcPos_append_singleton_self (states N).history (.resp p () resp)
  refine ⟨⟨N + 1, extStates states N s', extActor actor N p, R', L',
    by rw [extStates_le _ _ _ (Nat.zero_le N), hinit], extStates_succ states N s',
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hL'_inj, ?_⟩⟩
  · intro t ht sh
    by_cases hlt : t < N
    · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]; exact hts_m t hlt sh
    · obtain rfl : t = N := by omega
      rw [extStates_le _ _ _ le_rfl, extStates_succ]
  · intro t ht i hne
    by_cases hlt : t < N
    · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)] at hne ⊢
      exact htab_ts t hlt i hne
    · obtain rfl : t = N := by omega
      rw [extStates_le _ _ _ le_rfl, extStates_succ] at hne; exact absurd rfl hne
  · intro t ht
    by_cases hlt : t < N
    · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]; exact hhist_m t hlt
    · obtain rfl : t = N := by omega
      rw [extStates_le _ _ _ le_rfl, extStates_succ]
      dsimp only [s']; rw [List.length_append]; omega
  · intro t ht
    by_cases hle : t ≤ N
    · rw [extStates_le _ _ _ hle]; exact hrh t hle
    · obtain rfl : t = N + 1 := by omega
      rw [extStates_succ]; exact hrh N le_rfl
  · intro t ht hne
    by_cases hlt : t < N
    · rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)] at hne
      obtain ⟨c, hc, hlin⟩ := hmut t hlt hne
      exact ⟨upd c, List.mem_map_of_mem hc, by rw [hupd_lin, hlin]⟩
    · obtain rfl : t = N := by omega
      rw [extStates_le _ _ _ le_rfl, extStates_succ] at hne; exact absurd rfl hne
  · intro e he
    exact hR_resp e (List.mem_filter.mp he).1
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hL_b c hc
    by_cases hcond : c.call.proc = p ∧ c.respStep.isNone = true
    · have hrn : c.respStep = none := Option.isNone_iff_eq_none.mp hcond.2
      obtain rfl : c = cl := hupd_eq_cl c hc hcond.1 hrn
      rw [hupd_cl]
      refine ⟨h1, by dsimp only; omega, by dsimp only; rwa [extActor_lt _ _ _ h2],
        fun t_r htr' => by
          dsimp only at htr' ⊢; cases Option.some.inj htr'; exact ⟨h2, Nat.lt_succ_self N⟩,
        ?_, ?_, by rintro ⟨⟩⟩
      · dsimp only
        rw [extStates_le _ _ _ (by omega)]
        exact invPos_append_of_eq h5 _
      · intro t_r htr'
        dsimp only at htr'
        cases Option.some.inj htr'
        rw [extStates_le _ _ _ le_rfl, hcl_proc]
        exact hcl_respPos
    · have hu : upd c = c := by simp only [upd, hcond, ↓reduceIte]
      rw [hu]
      refine ⟨h1, by omega, by rwa [extActor_lt _ _ _ h2],
        fun t_r htr' => ⟨(h4 t_r htr').1, by have := (h4 t_r htr').2; omega⟩,
        by rw [extStates_le _ _ _ (by omega)]; exact invPos_append_of_eq h5 _,
        fun t_r htr' => by
          have := (h4 t_r htr').2
          rw [extStates_le _ _ _ (by omega)]; exact respPos_append_of_eq (h6 t_r htr') _,
        fun hnone => ?_⟩
      have hne_p : p ≠ c.call.proc := fun heq => hcond ⟨heq.symm, by rw [hnone]; rfl⟩
      rw [respPos_append_of_ne_proc (by simp [hne_p])]
      exact h7 hnone
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    rw [hupd_lin, hupd_call]
    have hlt := (hL_b c hc).2.1
    rw [extStates_le _ _ _ (by omega), extStates_le _ _ _ (by omega)]
    exact hL_st c hc
  · intro q
    by_cases hqp : q = p
    · subst hqp
      have hLq : L'.filter (fun c => decide (c.call.proc = q)) =
          prev ++ [{ cl with respStep := some N }] := by
        rw [List.filter_map]
        have hcomp : ((fun c => decide (c.call.proc = q)) ∘ upd) =
            fun c => decide (c.call.proc = q) := by
          funext c; simp [Function.comp_apply, hupd_call]
        rw [hcomp, hLp_eq, List.map_append, List.map_cons, List.map_nil, hupd_cl]
        congr 1
        calc prev.map upd = prev.map id := List.map_congr_left fun c hc =>
              hupd_id_of_some c
                (List.mem_filter.mp (by rw [hLp_eq]; exact List.mem_append_left _ hc)).1
                (hprev_some c hc)
          _ = prev := List.map_id prev
      refine ⟨?_, ?_, ?_⟩
      · rw [hLq, List.map_append, List.map_cons, List.map_nil, List.length_append,
          List.length_singleton, List.range_succ]
        simpa only [hLp_eq, List.map_append, List.map_cons, List.map_nil, List.length_append,
          List.length_singleton, List.range_succ] using hidx_p
      · rw [hLq]
        have hpw' := hpw_p
        rw [hLp_eq, List.pairwise_append] at hpw'
        rw [List.pairwise_append]
        exact ⟨hpw'.1, List.pairwise_singleton _ _, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact hpw'.2.2 a ha cl List.mem_cons_self⟩
      · rw [extStates_succ]
        dsimp only [s']
        rw [Function.update_self, hLq]
        refine ⟨?_, ?_, ?_⟩
        · simp only [R', History.procSubhistory, List.filter_filter, List.filter_eq_nil_iff,
            Bool.and_eq_true, decide_eq_true_eq]
          rintro e _ ⟨heq, hne⟩; exact hne heq
        · intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · exact hprev_some c h1
          · rw [List.mem_singleton.mp h2]; rfl
        · have hobj : cl.call.obj = () := rfl
          simp only [History.procSubhistory_append, hHp, History.procSubhistory_cons,
            Event.proc_resp, ↓reduceIte, History.procSubhistory_nil, List.map_append,
            List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, OpCall.toEvents, hcl_res, hcl_proc, hobj,
            List.append_assoc, List.cons_append, List.nil_append]
    · have hLq : L'.filter (fun c => decide (c.call.proc = q)) =
          L.filter (fun c => decide (c.call.proc = q)) := by
        rw [List.filter_map]
        have hcomp : ((fun c => decide (c.call.proc = q)) ∘ upd) =
            fun c => decide (c.call.proc = q) := by
          funext c; simp [Function.comp_apply, hupd_call]
        rw [hcomp]
        calc (L.filter fun c => decide (c.call.proc = q)).map upd
          _ = (L.filter fun c => decide (c.call.proc = q)).map id :=
            List.map_congr_left fun c hc =>
              let hm := List.mem_filter.mp hc
              hupd_id_of_ne c hm.1 (by rw [of_decide_eq_true hm.2]; exact hqp)
          _ = L.filter fun c => decide (c.call.proc = q) := List.map_id _
      have hRq : History.procSubhistory R' q = History.procSubhistory R q := by
        simp only [R', History.procSubhistory, List.filter_filter]
        exact List.filter_congr fun e _ => by
          by_cases h : e.proc = q <;> simp [h, hqp]
      exact procMatch_frame_append_other
        (by dsimp only [s']; exact Function.update_of_ne hqp _ _) rfl
        (by simp [Ne.symm hqp]) hRq hLq (hpm q)

end Papers.arxiv_1809_04339
