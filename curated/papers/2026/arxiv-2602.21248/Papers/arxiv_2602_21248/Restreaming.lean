module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linus Baumgärtner, Adil Chhabra, Marcelo
   Fonseca Faraj, Christian Schulz, "BuffCut: Prioritized Buffered Streaming Graph
   Partitioning", arXiv:2602.21248, https://arxiv.org/abs/2602.21248. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.MultiPass
public import Papers.arxiv_2602_21248.BuffCut
import Mathlib.Tactic.Linter.Style

/-!
# Section 3.5: Multi-Pass Restreaming for BuffCut (arXiv:2602.21248)

This module formalizes multi-pass restreaming for BuffCut (§3.5, `main.tex:415`; §4,
`main.tex:649`) as an instance of `Cslib.Streaming.MultiPass`
(`CslibFrontier.Computability.Streaming.MultiPass`).

In pass 1, BuffCut executes prioritized buffered streaming (`BuffCutConfig.streamingAlg`).
In every subsequent pass (`≥ 2`), because all vertices already carry valid block assignments,
buffering and prioritization are omitted (`0` priority-queue operations) and vertices are
processed sequentially in batches of size `δ` for multilevel refinement.

## Main definitions

* `Papers.arxiv_2602_21248.RestreamState`: multi-pass streaming state tracking pass index,
  pass-1 buffered state, committed assignment, and refinement batch.
* `Papers.arxiv_2602_21248.BuffCutConfig.restreamingAlg`: multi-pass BuffCut as a
  `Cslib.Streaming.MultiPass`.

## Main results

* `Papers.arxiv_2602_21248.BuffCutConfig.restream_step_preserves_pass1`: during any pass `≥ 2`,
  both `update` and `endPass` leave `pass1` (and all its PQ/update counters) strictly frozen.
* `Papers.arxiv_2602_21248.BuffCutConfig.restreaming_complete_and_no_buffer`: for any `p ≥ 1`
  passes over a full permutation stream `s`, restreaming outputs a complete valid `k`-partition
  of `V`, keeps `st.pass1` frozen at its flushed pass-1 state across passes `2, …, p` (so zero
  priority-queue operations occur after pass 1), and leaves `pq` and `refineBatch` empty.
-/

public section

namespace Papers.arxiv_2602_21248

section Restreaming

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- State for multi-pass restreaming BuffCut (§3.5, `main.tex:415`):
- In pass 0 (`passIdx = 0`), BuffCut runs prioritized buffered streaming (`stepNode` + `flush`).
- In subsequent passes (`passIdx ≥ 1`), all nodes are already assigned; buffering and
  prioritization are omitted (`pass1` and its PQ/update counters remain frozen), and vertices are
  accumulated sequentially into batches of size `δ` and refined via `batchAssign`. -/
structure RestreamState (V : Type*) (k B : ℕ) where
  /-- Zero-indexed pass counter (`0` during pass 1; `≥ 1` during restreaming passes). -/
  passIdx : ℕ
  /-- Pass-1 buffered streaming state (active during `passIdx = 0`, frozen afterwards). -/
  pass1 : BuffCutState V k B
  /-- Current global assignment (initialized from flushed pass 1 at end of pass 1). -/
  currentAssign : V → Option (Fin k)
  /-- Sequential refinement batch for restreaming passes (`passIdx ≥ 1`). -/
  refineBatch : Finset V

namespace BuffCutConfig

variable (cfg : BuffCutConfig V)

/-- Multi-pass restreaming BuffCut packaged as an upstream `Cslib.Streaming.MultiPass`
(`CslibFrontier.Computability.Streaming.MultiPass`, formalizing §3.5 `main.tex:415`). -/
noncomputable def restreamingAlg :
    Cslib.Streaming.MultiPass (RestreamState V cfg.k cfg.buckets) V (V → Option (Fin cfg.k)) where
  init :=
    { passIdx := 0
      pass1 := cfg.initState
      currentAssign := fun _ ↦ none
      refineBatch := ∅ }
  update := fun st v ↦
    if st.passIdx = 0 then
      { st with pass1 := cfg.stepNode st.pass1 v }
    else
      let b1 := insert v st.refineBatch
      if b1.card = cfg.delta then
        let bg := unassignBatch st.currentAssign b1
        { st with
          currentAssign := extendAssign st.currentAssign (cfg.batchAssign bg b1)
          refineBatch := ∅ }
      else
        { st with refineBatch := b1 }
  endPass := fun st ↦
    if st.passIdx = 0 then
      let stf := cfg.flush st.pass1
      { st with
        passIdx := 1
        pass1 := stf
        currentAssign := stf.assigned
        refineBatch := ∅ }
    else
      let assign' :=
        if 0 < st.refineBatch.card then
          let bg := unassignBatch st.currentAssign st.refineBatch
          extendAssign st.currentAssign (cfg.batchAssign bg st.refineBatch)
        else
          st.currentAssign
      { st with
        passIdx := st.passIdx + 1
        currentAssign := assign'
        refineBatch := ∅ }
  output := fun st ↦ st.currentAssign

/-- Step-level non-buffering property (§3.5, `main.tex:415, 649`): during any restreaming pass
(`passIdx > 0`), both `update` and `endPass` leave `pass1` (and all of its PQ state, bucket
arrays, and operation/update counters) strictly frozen. -/
theorem restream_step_preserves_pass1 {st : RestreamState V cfg.k cfg.buckets}
    (hp : 0 < st.passIdx) (v : V) :
    (cfg.restreamingAlg.toAlgorithm.update st v).pass1 = st.pass1 ∧
      (cfg.restreamingAlg.endPass st).pass1 = st.pass1 := by
  have hne0 : st.passIdx ≠ 0 := Nat.ne_of_gt hp
  constructor
  · unfold restreamingAlg
    dsimp only
    rw [ite_eq_right hne0]
    split_ifs <;> rfl
  · unfold restreamingAlg
    dsimp only
    rw [ite_eq_right hne0]

/-- Helper: during restreaming (`passIdx > 0`), `update` preserves complete assignment, keeps
`passIdx` unchanged, and keeps `pass1` strictly frozen. -/
private theorem restream_update_preserves {st : RestreamState V cfg.k cfg.buckets}
    (hp : 0 < st.passIdx) (hcomp : ∀ v : V, (st.currentAssign v).isSome) (s : List V) :
    let st' := cfg.restreamingAlg.toAlgorithm.stateFrom st s
    st'.passIdx = st.passIdx ∧
      (∀ v : V, (st'.currentAssign v).isSome) ∧
      st'.pass1 = st.pass1 := by
  induction s generalizing st with
  | nil => exact ⟨rfl, hcomp, rfl⟩
  | cons u rest ih =>
    simp only [Cslib.Streaming.Algorithm.stateFrom_cons, restreamingAlg]
    have hne0 : st.passIdx ≠ 0 := Nat.ne_of_gt hp
    rw [ite_eq_right hne0]
    by_cases hfull : (insert u st.refineBatch).card = cfg.delta
    · rw [ite_eq_left hfull]
      have hcomp1 : ∀ v : V, (extendAssign st.currentAssign
          (cfg.batchAssign (unassignBatch st.currentAssign (insert u st.refineBatch))
            (insert u st.refineBatch)) v).isSome := fun v ↦ by
        by_cases hv : v ∈ insert u st.refineBatch
        · rw [extendAssign_of_mem _ _ hv]
          rfl
        · rw [extendAssign_of_notMem _ _ hv]
          exact hcomp v
      exact ih hp hcomp1
    · rw [ite_eq_right hfull]
      exact ih hp hcomp

/-- Helper: pass 1 of `restreamingAlg` coincides with one-pass `streamingAlg` on `pass1`. -/
private theorem restream_pass1_stateFrom (st : RestreamState V cfg.k cfg.buckets)
    (hp0 : st.passIdx = 0) (s : List V) :
    let st' := cfg.restreamingAlg.toAlgorithm.stateFrom st s
    st'.passIdx = 0 ∧
      st'.pass1 = cfg.streamingAlg.stateFrom st.pass1 s := by
  induction s generalizing st with
  | nil => exact ⟨hp0, rfl⟩
  | cons u rest ih =>
    simp only [Cslib.Streaming.Algorithm.stateFrom_cons, restreamingAlg, streamingAlg_update]
    rw [ite_eq_left hp0]
    exact ih _ hp0

/-- **Restreaming Theorem (Section 3.5, `main.tex:415`; Section 4, `main.tex:649`)**:
For any number of streaming passes `p ≥ 1` on a full permutation stream `s`, `restreamingAlg`
outputs a complete valid `k`-partition of `V`, keeps `st.pass1` (including its PQ and update
counters) strictly frozen at its flushed pass-1 state `cfg.flush (cfg.streamingAlg.state s)` across
all passes `2, …, p`, and leaves `st.pass1.pq` and `st.refineBatch` empty. -/
theorem restreaming_complete_and_no_buffer {s : List V} (hnd : s.Nodup) (hfull : ∀ v : V, v ∈ s)
    {p : ℕ} (hp : 1 ≤ p) :
    let st := cfg.restreamingAlg.passes s p
    (∃ block : V → Fin cfg.k,
      (∀ v : V, cfg.restreamingAlg.run p s v = some (block v)) ∧
      Set.PairwiseDisjoint (Set.univ : Set (Fin cfg.k)) (blockSet block) ∧
      Finset.univ.biUnion (blockSet block) = Finset.univ) ∧
      st.passIdx = p ∧
      st.pass1 = cfg.flush (cfg.streamingAlg.state s) ∧
      st.pass1.pq.size = 0 ∧
      st.refineBatch = ∅ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  clear hp
  induction m with
  | zero =>
    have h1 := cfg.restream_pass1_stateFrom cfg.restreamingAlg.init rfl s
    dsimp only at h1
    rcases h1 with ⟨hp0, hpass1⟩
    have hst1 :
        cfg.restreamingAlg.passes s (0 + 1) =
          cfg.restreamingAlg.endPass (cfg.restreamingAlg.toAlgorithm.stateFrom
            cfg.restreamingAlg.init s) :=
      Cslib.Streaming.MultiPass.passes_succ _ s 0
    obtain ⟨block, hblock, hpd, hbu⟩ := cfg.complete_partition hnd hfull
    obtain ⟨hinv, _⟩ := cfg.inv_state hnd
    have hflush := cfg.flush_spec hinv
    set mid := cfg.restreamingAlg.toAlgorithm.stateFrom cfg.restreamingAlg.init s
    have hend : cfg.restreamingAlg.endPass mid =
        { mid with
          passIdx := 1
          pass1 := cfg.flush mid.pass1
          currentAssign := (cfg.flush mid.pass1).assigned
          refineBatch := ∅ } := by
      unfold restreamingAlg
      dsimp only
      rw [ite_eq_left hp0]
    have hinit : cfg.restreamingAlg.init.pass1 = cfg.streamingAlg.init := by
      simp only [restreamingAlg, streamingAlg_init]
    have hmid_pass1 : mid.pass1 = cfg.streamingAlg.state s := by
      rw [hpass1, hinit]
      rfl
    dsimp only
    rw [Cslib.Streaming.MultiPass.run, hst1, hend]
    refine ⟨⟨block, fun v ↦ ?_, hpd, hbu⟩, rfl, ?_, ?_, rfl⟩
    · change (cfg.flush mid.pass1).assigned v = some (block v)
      rw [hmid_pass1]
      have hrun := hblock v
      rw [Cslib.Streaming.Algorithm.run, streamingAlg_output] at hrun
      exact hrun
    · simp only [hmid_pass1]
    · dsimp only
      rw [hmid_pass1]
      exact hflush.1
  | succ k ih =>
    rcases ih with ⟨⟨block_prev, hrun_prev, _, _⟩, hpidx, hpass1_prev, hpq0, _⟩
    have hcomp : ∀ v : V, ((cfg.restreamingAlg.passes s (k + 1)).currentAssign v).isSome := by
      intro v
      change (cfg.restreamingAlg.run (k + 1) s v).isSome
      rw [hrun_prev v]
      rfl
    have hpos : 0 < (cfg.restreamingAlg.passes s (k + 1)).passIdx := by omega
    have hstep := cfg.restream_update_preserves hpos hcomp s
    dsimp only at hstep
    rcases hstep with ⟨hp_mid, hcomp_mid, hpass1_mid⟩
    have hsucc :
        cfg.restreamingAlg.passes s (k + 1 + 1) =
          cfg.restreamingAlg.endPass (cfg.restreamingAlg.toAlgorithm.stateFrom
            (cfg.restreamingAlg.passes s (k + 1)) s) :=
      Cslib.Streaming.MultiPass.passes_succ _ s (k + 1)
    set mid := cfg.restreamingAlg.toAlgorithm.stateFrom (cfg.restreamingAlg.passes s (k + 1)) s
    have hne0 : mid.passIdx ≠ 0 := by omega
    have hend : cfg.restreamingAlg.endPass mid =
        { mid with
          passIdx := mid.passIdx + 1
          currentAssign :=
            if 0 < mid.refineBatch.card then
              let bg := unassignBatch mid.currentAssign mid.refineBatch
              extendAssign mid.currentAssign (cfg.batchAssign bg mid.refineBatch)
            else
              mid.currentAssign
          refineBatch := ∅ } := by
      unfold restreamingAlg
      dsimp only
      rw [ite_eq_right hne0]
    dsimp only
    rw [Cslib.Streaming.MultiPass.run, hsucc, hend]
    dsimp only
    have hcomp_end : ∀ v : V,
        ((if 0 < mid.refineBatch.card then
            extendAssign mid.currentAssign
              (cfg.batchAssign (unassignBatch mid.currentAssign mid.refineBatch) mid.refineBatch)
          else mid.currentAssign) v).isSome := fun v ↦ by
      by_cases hrb : 0 < mid.refineBatch.card
      · rw [ite_eq_left hrb]
        by_cases hv : v ∈ mid.refineBatch
        · rw [extendAssign_of_mem _ _ hv]
          rfl
        · rw [extendAssign_of_notMem _ _ hv]
          exact hcomp_mid v
      · rw [ite_eq_right hrb]
        exact hcomp_mid v
    let assignEnd :=
      if 0 < mid.refineBatch.card then
        extendAssign mid.currentAssign
          (cfg.batchAssign (unassignBatch mid.currentAssign mid.refineBatch) mid.refineBatch)
      else mid.currentAssign
    let block : V → Fin cfg.k := fun v ↦ (assignEnd v).get (hcomp_end v)
    refine ⟨⟨block, fun v ↦ ?_, pairwiseDisjoint_blockSet block, biUnion_blockSet block⟩,
      by omega, hpass1_mid.trans hpass1_prev, ?_, rfl⟩
    · change assignEnd v = some (block v)
      exact (Option.some_get (hcomp_end v)).symm
    · rw [hpass1_mid]
      exact hpq0

end BuffCutConfig

end Restreaming

attribute [nolint defsWithUnderscore] RestreamState RestreamState.passIdx RestreamState.pass1
  RestreamState.currentAssign RestreamState.refineBatch BuffCutConfig.restreamingAlg

end Papers.arxiv_2602_21248
