module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández-Pinto, Manuel Bravo,
   Gregory Chockler, Alexey Gotsman, "Fast TetraBFT: Optimizing Latency Where It Matters",
   arXiv:2606.03754, https://arxiv.org/abs/2606.03754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03754.View0Safety

/-!
# Trace-Equivalence Core Construction and Block-Boundary Invariant

This module defines the block-flattened trace transformation mapping any `FastExecution` to an
equivalent sequence of `TetraEvent`s and establishes the inductive block-boundary state invariant
(`BlockInv`) used by `EquivSteps` and `Equiv` to prove Lemma 5 (`lem:equiv`) of `arXiv:2606.03754`.
-/

public section

namespace Papers.arxiv_2606_03754

open Cslib.Distributed.AsyncByzantine (Envelope)

section BlockFlatten

variable {α : Type*}

/-- Cumulative starting index of block `k` in a flattened stream of non-empty event blocks. -/
@[expose] def blockOffset (blocks : ℕ → List α) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockOffset blocks k + (blocks k).length

theorem blockOffset_zero (blocks : ℕ → List α) : blockOffset blocks 0 = 0 := rfl

theorem blockOffset_succ (blocks : ℕ → List α) (k : ℕ) :
    blockOffset blocks (k + 1) = blockOffset blocks k + (blocks k).length := rfl

theorem blockOffset_strictMono {blocks : ℕ → List α} (hne : ∀ k, 0 < (blocks k).length) :
    StrictMono (blockOffset blocks) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [blockOffset_succ]; have := hne k; omega

theorem blockOffset_ge_id {blocks : ℕ → List α} (hne : ∀ k, 0 < (blocks k).length) (k : ℕ) :
    k ≤ blockOffset blocks k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [blockOffset_succ]; have := hne k; omega

theorem exists_lt_blockOffset_succ {blocks : ℕ → List α} (hne : ∀ k, 0 < (blocks k).length)
    (n : ℕ) : ∃ k, n < blockOffset blocks (k + 1) :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (blockOffset_ge_id hne (n + 1))⟩

/-- Block index containing flattened position `n`. -/
@[expose] noncomputable def blockOf (blocks : ℕ → List α) (hne : ∀ k, 0 < (blocks k).length)
    (n : ℕ) : ℕ :=
  Nat.find (exists_lt_blockOffset_succ hne n)

/-- Offset of flattened position `n` within its block `blockOf blocks hne n`. -/
@[expose] noncomputable def subIdx (blocks : ℕ → List α) (hne : ∀ k, 0 < (blocks k).length)
    (n : ℕ) : ℕ :=
  n - blockOffset blocks (blockOf blocks hne n)

theorem lt_blockOffset_succ_blockOf {blocks : ℕ → List α}
    (hne : ∀ k, 0 < (blocks k).length) (n : ℕ) :
    n < blockOffset blocks (blockOf blocks hne n + 1) :=
  Nat.find_spec (exists_lt_blockOffset_succ hne n)

theorem blockOffset_blockOf_le {blocks : ℕ → List α}
    (hne : ∀ k, 0 < (blocks k).length) (n : ℕ) :
    blockOffset blocks (blockOf blocks hne n) ≤ n := by
  cases hk : blockOf blocks hne n with
  | zero => rw [blockOffset_zero]; exact Nat.zero_le n
  | succ k =>
    have hmin := Nat.find_min (exists_lt_blockOffset_succ hne n) (m := k) (by
      unfold blockOf at hk; rw [hk]; exact Nat.lt_succ_self k)
    exact Nat.le_of_not_lt hmin

theorem subIdx_lt {blocks : ℕ → List α} (hne : ∀ k, 0 < (blocks k).length) (n : ℕ) :
    subIdx blocks hne n < (blocks (blockOf blocks hne n)).length := by
  have h1 := blockOffset_blockOf_le hne n
  have h2 := lt_blockOffset_succ_blockOf hne n
  rw [blockOffset_succ] at h2
  unfold subIdx; omega

theorem blockOffset_add_subIdx {blocks : ℕ → List α}
    (hne : ∀ k, 0 < (blocks k).length) (n : ℕ) :
    blockOffset blocks (blockOf blocks hne n) + subIdx blocks hne n = n := by
  have h1 := blockOffset_blockOf_le hne n
  unfold subIdx; omega

theorem blockOf_eq_of_bounds {blocks : ℕ → List α} (hne : ∀ k, 0 < (blocks k).length)
    {n k : ℕ} (hlo : blockOffset blocks k ≤ n) (hhi : n < blockOffset blocks (k + 1)) :
    blockOf blocks hne n = k := by
  have hsm := blockOffset_strictMono hne
  have h1 := blockOffset_blockOf_le hne n
  have h2 := lt_blockOffset_succ_blockOf hne n
  by_contra hne_k
  rcases lt_or_gt_of_ne hne_k with hlt | hgt
  · have : blockOffset blocks (blockOf blocks hne n + 1) ≤ blockOffset blocks k :=
      hsm.monotone (by omega)
    omega
  · have : blockOffset blocks (k + 1) ≤ blockOffset blocks (blockOf blocks hne n) :=
      hsm.monotone (by omega)
    omega

theorem blockOf_add {blocks : ℕ → List α} (hne : ∀ k, 0 < (blocks k).length)
    {k i : ℕ} (hi : i < (blocks k).length) :
    blockOf blocks hne (blockOffset blocks k + i) = k :=
  blockOf_eq_of_bounds hne (Nat.le_add_right _ _) (by rw [blockOffset_succ]; omega)

theorem subIdx_add {blocks : ℕ → List α} (hne : ∀ k, 0 < (blocks k).length)
    {k i : ℕ} (hi : i < (blocks k).length) :
    subIdx blocks hne (blockOffset blocks k + i) = i := by
  unfold subIdx; rw [blockOf_add hne hi]; omega

theorem blockOf_mono {blocks : ℕ → List α} (hne : ∀ k, 0 < (blocks k).length) :
    Monotone (blockOf blocks hne) := by
  intro a b hab
  have hsm := blockOffset_strictMono hne
  have h1 := blockOffset_blockOf_le hne a
  have h2 := lt_blockOffset_succ_blockOf hne b
  by_contra hgt; push Not at hgt
  have : blockOffset blocks (blockOf blocks hne b + 1) ≤
      blockOffset blocks (blockOf blocks hne a) := hsm.monotone (by omega)
  omega

end BlockFlatten

section ApplyTetra

variable {P V : Type*} [DecidableEq P] [DecidableEq V]

/-- Deterministic state update for a single `TetraEvent`. -/
@[expose] def applyTetraEvent (s : P → TetraProcState P V) (ev : TetraEvent P V) :
    P → TetraProcState P V :=
  match ev with
  | .newView p v => Function.update s p ((s p).enterView v)
  | .deliver env => Function.update s env.dest ((s env.dest).receiveMsg env.src env.body)
  | .propose p _ => Function.update s p { s p with proposed := true }
  | .vote1 p x => Function.update s p ((s p).castVote1 x)
  | .vote2 p x => Function.update s p ((s p).castVote2 x)
  | .vote3 p x => Function.update s p ((s p).castVote3 x)
  | .vote4 p x => Function.update s p ((s p).castVote4 x)
  | .decide p _ => Function.update s p { s p with decidedInView := true }
  | .stutter => s

@[simp] theorem applyTetraEvent_newView (s : P → TetraProcState P V) (p : P) (v : ℕ) :
    applyTetraEvent s (.newView p v) = Function.update s p ((s p).enterView v) := rfl

@[simp] theorem applyTetraEvent_deliver (s : P → TetraProcState P V)
    (env : Envelope P (TetraMsg V)) :
    applyTetraEvent s (.deliver env) =
      Function.update s env.dest ((s env.dest).receiveMsg env.src env.body) := rfl

@[simp] theorem applyTetraEvent_propose (s : P → TetraProcState P V) (p : P) (x : V) :
    applyTetraEvent s (.propose p x) = Function.update s p { s p with proposed := true } := rfl

@[simp] theorem applyTetraEvent_vote1 (s : P → TetraProcState P V) (p : P) (x : V) :
    applyTetraEvent s (.vote1 p x) = Function.update s p ((s p).castVote1 x) := rfl

@[simp] theorem applyTetraEvent_vote2 (s : P → TetraProcState P V) (p : P) (x : V) :
    applyTetraEvent s (.vote2 p x) = Function.update s p ((s p).castVote2 x) := rfl

@[simp] theorem applyTetraEvent_vote3 (s : P → TetraProcState P V) (p : P) (x : V) :
    applyTetraEvent s (.vote3 p x) = Function.update s p ((s p).castVote3 x) := rfl

@[simp] theorem applyTetraEvent_vote4 (s : P → TetraProcState P V) (p : P) (x : V) :
    applyTetraEvent s (.vote4 p x) = Function.update s p ((s p).castVote4 x) := rfl

@[simp] theorem applyTetraEvent_decide (s : P → TetraProcState P V) (p : P) (x : V) :
    applyTetraEvent s (.decide p x) = Function.update s p { s p with decidedInView := true } := rfl

@[simp] theorem applyTetraEvent_stutter (s : P → TetraProcState P V) :
    applyTetraEvent s .stutter = s := rfl

theorem foldl_applyTetraEvent_const_of_forall {L : List (TetraEvent P V)} {p : P}
    (hall : ∀ ev ∈ L, ∀ s, (applyTetraEvent s ev) p = s p) (s : P → TetraProcState P V) :
    (L.foldl applyTetraEvent s) p = s p := by
  induction L generalizing s with
  | nil => rfl
  | cons ev tl ih =>
    rw [List.foldl_cons, ih (fun e he ↦ hall e (List.mem_cons_of_mem _ he)) (applyTetraEvent s ev),
      hall ev (List.mem_cons_self ..) s]

end ApplyTetra

section SyncHelpers

variable {P V : Type*} [Fintype P]

/-- Synchronize all stored `PROPOSE` messages of `st` into `p`'s receive buffer (used on
`unlock`). -/
@[expose] noncomputable def syncPropose (p : P) (st : TetraProcState P V) : List (TetraEvent P V) :=
  (Finset.univ : Finset P).toList.filterMap fun s ↦
    (st.rcvdPropose s).map fun e ↦ .deliver ⟨s, p, .propose e⟩

/-- Synchronize all stored `SUGGEST` messages of `st` into `p`'s receive buffer (used on
`unlock`). -/
@[expose] noncomputable def syncSuggest (p : P) (st : TetraProcState P V) : List (TetraEvent P V) :=
  (Finset.univ : Finset P).toList.filterMap fun s ↦
    (st.rcvdSuggest s).map fun m ↦ .deliver ⟨s, p, .suggest m⟩

/-- Synchronize all stored `SUGGEST` messages of `st` for view `st.view` into `p`'s receive buffer
(used right before a locked leader executes `propose`). -/
@[expose] noncomputable def syncSuggestView (p : P) (st : TetraProcState P V) :
    List (TetraEvent P V) :=
  (Finset.univ : Finset P).toList.filterMap fun s ↦
    match st.rcvdSuggest s with
    | some m => if m.view = st.view then some (.deliver ⟨s, p, .suggest m⟩) else none
    | none => none

theorem mem_syncPropose {p : P} {st : TetraProcState P V} {ev : TetraEvent P V}
    (h : ev ∈ syncPropose p st) :
    ∃ u e, st.rcvdPropose u = some e ∧ ev = .deliver ⟨u, p, .propose e⟩ := by
  unfold syncPropose at h; rw [List.mem_filterMap] at h
  obtain ⟨u, _, hu⟩ := h
  cases hc : st.rcvdPropose u with
  | none => rw [hc] at hu; cases hu
  | some e =>
    rw [hc] at hu; simp only [Option.map_some, Option.some.injEq] at hu
    exact ⟨u, e, hc, hu.symm⟩

theorem mem_syncSuggest {p : P} {st : TetraProcState P V} {ev : TetraEvent P V}
    (h : ev ∈ syncSuggest p st) :
    ∃ u m, st.rcvdSuggest u = some m ∧ ev = .deliver ⟨u, p, .suggest m⟩ := by
  unfold syncSuggest at h; rw [List.mem_filterMap] at h
  obtain ⟨u, _, hu⟩ := h
  cases hc : st.rcvdSuggest u with
  | none => rw [hc] at hu; cases hu
  | some m =>
    rw [hc] at hu; simp only [Option.map_some, Option.some.injEq] at hu
    exact ⟨u, m, hc, hu.symm⟩

theorem mem_syncSuggestView {p : P} {st : TetraProcState P V} {ev : TetraEvent P V}
    (h : ev ∈ syncSuggestView p st) :
    ∃ u m, st.rcvdSuggest u = some m ∧ m.view = st.view ∧ ev = .deliver ⟨u, p, .suggest m⟩ := by
  unfold syncSuggestView at h; rw [List.mem_filterMap] at h
  obtain ⟨u, _, hu⟩ := h
  cases hc : st.rcvdSuggest u with
  | none => rw [hc] at hu; cases hu
  | some m =>
    rw [hc] at hu; dsimp only at hu
    split_ifs at hu with hmv
    simp only [Option.some.injEq] at hu; exact ⟨u, m, hc, hmv, hu.symm⟩

end SyncHelpers

section EquivDefs

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
variable {valid : V → Prop} {initLeader : P} {leader : ℕ → P}
variable {f : ℕ} {F : Finset P} {initVal : P → V}

/-- Non-empty block of `TetraEvent`s translating step `k` of a `FastExecution`. -/
@[expose] noncomputable def equivBlock (E : FastExecution valid initLeader leader f F initVal)
    (k : ℕ) : List (TetraEvent P V) :=
  match E.events k with
  | .unlock p =>
    syncPropose p (E.states k p).tetra ++ syncSuggest p (E.states k p).tetra ++ [.stutter]
  | .tetra tev =>
    match tev with
    | .newView p v => [.newView p v]
    | .deliver env =>
      match env.body with
      | .propose _ => if (E.states k env.dest).lock.isSome then [.stutter] else [.deliver env]
      | .suggest _ => if (E.states k env.dest).lock.isSome then [.stutter] else [.deliver env]
      | _ => [.deliver env]
    | .propose p x =>
      if (E.states k p).lock.isSome then
        syncSuggestView p (E.states k p).tetra ++ [.propose p x]
      else
        [.propose p x]
    | .vote1 p x =>
      if (E.states k p).lock.isSome then
        [.deliver ⟨leader (E.states k p).tetra.view, p,
          .propose ⟨(E.states k p).tetra.view, x⟩⟩, .vote1 p x]
      else
        [.vote1 p x]
    | .vote2 p x => [.vote2 p x]
    | .vote3 p x => [.vote3 p x]
    | .vote4 p x => [.vote4 p x]
    | .decide p x => [.decide p x]
    | .stutter => [.stutter]
  | _ => [.stutter]

section EquivBlockAPI
variable {E : FastExecution valid initLeader leader f F initVal}

theorem equivBlock_of_unlock {k : ℕ} {p : P} (h : E.events k = .unlock p) :
    equivBlock E k =
      syncPropose p (E.states k p).tetra ++ syncSuggest p (E.states k p).tetra ++ [.stutter] := by
  simp only [equivBlock, h]
theorem equivBlock_of_non_tetra_ne_unlock {k : ℕ}
    (h : match E.events k with | .unlock _ => False | .tetra _ => False | _ => True) :
    equivBlock E k = [.stutter] := by
  cases he : E.events k <;> rw [he] at h <;>
    first | exact False.elim h | simp only [equivBlock, he]
theorem equivBlock_of_tetra_newView {k : ℕ} {p : P} {v : ℕ}
    (h : E.events k = .tetra (.newView p v)) :
    equivBlock E k = [.newView p v] := by simp only [equivBlock, h]
theorem equivBlock_of_tetra_deliver {k : ℕ} {env : Envelope P (TetraMsg V)}
    (h : E.events k = .tetra (.deliver env)) :
    equivBlock E k =
      match env.body with
      | .propose _ => if (E.states k env.dest).lock.isSome then [.stutter] else [.deliver env]
      | .suggest _ => if (E.states k env.dest).lock.isSome then [.stutter] else [.deliver env]
      | _ => [.deliver env] := by simp only [equivBlock, h]
theorem equivBlock_of_tetra_propose {k : ℕ} {p : P} {x : V}
    (h : E.events k = .tetra (.propose p x)) :
    equivBlock E k =
      if (E.states k p).lock.isSome then
        syncSuggestView p (E.states k p).tetra ++ [.propose p x]
      else [.propose p x] := by simp only [equivBlock, h]
theorem equivBlock_of_tetra_vote1 {k : ℕ} {p : P} {x : V} (h : E.events k = .tetra (.vote1 p x)) :
    equivBlock E k =
      if (E.states k p).lock.isSome then
        [.deliver ⟨leader (E.states k p).tetra.view, p,
          .propose ⟨(E.states k p).tetra.view, x⟩⟩, .vote1 p x]
      else [.vote1 p x] := by simp only [equivBlock, h]

theorem equivBlock_of_tetra_vote2 {k : ℕ} {p : P} {x : V} (h : E.events k = .tetra (.vote2 p x)) :
    equivBlock E k = [.vote2 p x] := by simp only [equivBlock, h]
theorem equivBlock_of_tetra_vote3 {k : ℕ} {p : P} {x : V} (h : E.events k = .tetra (.vote3 p x)) :
    equivBlock E k = [.vote3 p x] := by simp only [equivBlock, h]
theorem equivBlock_of_tetra_vote4 {k : ℕ} {p : P} {x : V} (h : E.events k = .tetra (.vote4 p x)) :
    equivBlock E k = [.vote4 p x] := by simp only [equivBlock, h]
theorem equivBlock_of_tetra_decide {k : ℕ} {p : P} {x : V} (h : E.events k = .tetra (.decide p x)) :
    equivBlock E k = [.decide p x] := by simp only [equivBlock, h]
theorem equivBlock_of_tetra_stutter {k : ℕ} (h : E.events k = .tetra .stutter) :
    equivBlock E k = [.stutter] := by simp only [equivBlock, h]

end EquivBlockAPI

theorem equivBlock_length_pos (E : FastExecution valid initLeader leader f F initVal)
    (k : ℕ) : 0 < (equivBlock E k).length := by
  cases h : E.events k with
  | unlock p => simp [equivBlock, h]
  | tetra tev =>
    cases tev with
    | deliver env =>
      cases hb : env.body <;> simp only [equivBlock, h, hb] <;> (try split_ifs) <;> simp
    | propose p x => simp only [equivBlock, h]; split_ifs <;> simp
    | vote1 p x => simp only [equivBlock, h]; split_ifs <;> simp
    | _ => simp [equivBlock, h]
  | _ => simp [equivBlock, h]

/-- Adjusted initial proposal for process `p` in the equivalent `TetraExecution`: equals `p`'s
`tetra.val` upon entering TetraBFT (if `p` times out), or `initVal p` otherwise. -/
@[expose] noncomputable def equivInitVal (E : FastExecution valid initLeader leader f F initVal)
    (p : P) : V :=
  @dite _ (∃ k, E.events k = .timeout p) (Classical.propDecidable _)
    (fun h ↦ (E.states (Classical.choose h) p).tetra.val)
    (fun _ ↦ initVal p)

theorem equivInitVal_valid (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hinitValid : ∀ p ∉ F, valid (initVal p)) {p : P} (hp : p ∉ F) :
    valid (equivInitVal E p) := by
  unfold equivInitVal
  split_ifs with h
  · exact fast_tetra_val_valid E hres hF hinitValid hp (Classical.choose h)
  · exact hinitValid p hp

theorem equivInitVal_eq_of_started (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) {k : ℕ} (hst : (E.states k p).startedTetra = true) :
    (E.states k p).tetra.val = equivInitVal E p := by
  obtain ⟨j, hjk, hj⟩ := fast_exists_timeout_of_startedTetra E hp hst
  have hex : ∃ k, E.events k = .timeout p := ⟨j, hj⟩
  have hdef : equivInitVal E p = (E.states (Classical.choose hex) p).tetra.val := by
    simp only [equivInitVal, hex, ↓reduceDIte]
  rw [hdef]
  have hto := Classical.choose_spec hex
  have huniq : Classical.choose hex = j := by
    by_contra hne
    wlog hlt : Classical.choose hex < j generalizing j
    · have h1 := fast_startedTetra_after_timeout E hj (by omega : j < Classical.choose hex)
      have hs := E.step_valid (Classical.choose hex); rw [hto] at hs
      rw [hs.2.1] at h1; cases h1
    · have h1 := fast_startedTetra_after_timeout E hto hlt
      have hs := E.step_valid j; rw [hj] at hs
      rw [hs.2.1] at h1; cases h1
  rw [huniq]
  have hs := E.step_valid j; rw [hj] at hs
  have hst1 : (E.states (j + 1) p).startedTetra = true := by rw [hs.2.2]; simp
  have hval1 : (E.states (j + 1) p).tetra.val = (E.states j p).tetra.val := by rw [hs.2.2]; simp
  rw [fast_tetra_val_const_after_started E (by omega : j + 1 ≤ k) hst1, hval1]

/-- Flattened event stream for the equivalent `TetraExecution`. -/
@[expose] noncomputable def equivEvents (E : FastExecution valid initLeader leader f F initVal)
    (n : ℕ) : TetraEvent P V :=
  (equivBlock E (blockOf (equivBlock E) (equivBlock_length_pos E) n))[
    subIdx (equivBlock E) (equivBlock_length_pos E) n]'(subIdx_lt (equivBlock_length_pos E) n)

/-- Flattened timestamp stream for the equivalent `TetraExecution`. -/
@[expose] noncomputable def equivTimes (E : FastExecution valid initLeader leader f F initVal)
    (n : ℕ) : ℝ :=
  E.times (blockOf (equivBlock E) (equivBlock_length_pos E) n)

theorem equivTimes_eq (E : FastExecution valid initLeader leader f F initVal) (n : ℕ) :
    equivTimes E n = E.times (blockOf (equivBlock E) (equivBlock_length_pos E) n) := rfl

/-- Flattened state stream for the equivalent `TetraExecution`. -/
@[expose] noncomputable def equivStates (E : FastExecution valid initLeader leader f F initVal) :
    ℕ → P → TetraProcState P V
  | 0 => fun p ↦ TetraProcState.init (equivInitVal E p)
  | n + 1 => applyTetraEvent (equivStates E n) (equivEvents E n)

theorem equivStates_succ (E : FastExecution valid initLeader leader f F initVal) (n : ℕ) :
    equivStates E (n + 1) = applyTetraEvent (equivStates E n) (equivEvents E n) := rfl

theorem equivEvents_add (E : FastExecution valid initLeader leader f F initVal)
    {k i : ℕ} (hi : i < (equivBlock E k).length) :
    equivEvents E (blockOffset (equivBlock E) k + i) = (equivBlock E k)[i]'hi := by
  unfold equivEvents
  have h1 := blockOf_add (equivBlock_length_pos E) hi
  have h2 := subIdx_add (equivBlock_length_pos E) hi
  simp only [h1, h2]

theorem equivTimes_add (E : FastExecution valid initLeader leader f F initVal)
    {k i : ℕ} (hi : i < (equivBlock E k).length) :
    equivTimes E (blockOffset (equivBlock E) k + i) = E.times k := by
  unfold equivTimes; rw [blockOf_add (equivBlock_length_pos E) hi]

theorem equivStates_add_foldl (E : FastExecution valid initLeader leader f F initVal)
    (k : ℕ) : ∀ i ≤ (equivBlock E k).length,
    equivStates E (blockOffset (equivBlock E) k + i) =
      ((equivBlock E k).take i).foldl applyTetraEvent
        (equivStates E (blockOffset (equivBlock E) k)) := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hilt : i < (equivBlock E k).length := by omega
    rw [← Nat.add_assoc, equivStates, ih (by omega), equivEvents_add E hilt,
      List.take_succ_eq_append_getElem hilt, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem equivStates_blockOffset_succ (E : FastExecution valid initLeader leader f F initVal)
    (k : ℕ) :
    equivStates E (blockOffset (equivBlock E) (k + 1)) =
      (equivBlock E k).foldl applyTetraEvent (equivStates E (blockOffset (equivBlock E) k)) := by
  rw [blockOffset_succ, equivStates_add_foldl E k _ le_rfl, List.take_length]

end EquivDefs

/-! ### Option-view domination and `foldl` helpers -/

section FoldlHelpers

variable {P V : Type*} [DecidableEq P] [DecidableEq V]

/-- `a` is view-dominated by `b`: if `a = some x`, then `b = some y` with `getView x ≤ getView y`,
and equal view forces equality `x = y`. -/
@[expose] def OptDom {α : Type*} (getView : α → ℕ) (a b : Option α) : Prop :=
  ∀ x, a = some x → ∃ y, b = some y ∧ getView x ≤ getView y ∧ (getView x = getView y → x = y)

theorem optDom_refl {α : Type*} (getView : α → ℕ) (a : Option α) :
    OptDom getView a a := fun x hx ↦ ⟨x, hx, le_rfl, fun _ ↦ rfl⟩

theorem optDom_none {α : Type*} (getView : α → ℕ) (b : Option α) :
    OptDom getView none b := fun _ h ↦ by cases h

theorem optDom_updateByView {α : Type*} (getView : α → ℕ)
    {a b : Option α} (h : OptDom getView a b) (inc : α) :
    OptDom getView a (updateByView getView b inc) := by
  intro x hx
  obtain ⟨y, hy, hle, heq⟩ := h x hx
  rw [hy]; simp only [updateByView_some]
  split_ifs with hlt
  · exact ⟨inc, rfl, le_of_lt (lt_of_le_of_lt hle hlt), fun h' ↦ by omega⟩
  · exact ⟨y, rfl, hle, heq⟩

theorem updateByView_of_optDom {α : Type*} (getView : α → ℕ)
    {a : Option α} {y : α} (h : OptDom getView a (some y)) :
    updateByView getView a y = some y := by
  cases a with
  | none => rfl
  | some x =>
    obtain ⟨y', hy', hle, heq⟩ := h x rfl
    cases hy'
    simp only [updateByView_some]
    split_ifs with hlt
    · rfl
    · have : getView x = getView y := by omega
      rw [heq this]

theorem foldl_deliver_other {evs : List (TetraEvent P V)} {p q : P} (hne : q ≠ p)
    (hall : ∀ ev ∈ evs, ∃ env, ev = .deliver env ∧ env.dest = p)
    (s : P → TetraProcState P V) :
    (evs.foldl applyTetraEvent s) q = s q := by
  induction evs generalizing s with
  | nil => rfl
  | cons ev tl ih =>
    rcases hall ev (List.mem_cons_self ..) with ⟨env, rfl, hdest⟩
    rw [List.foldl_cons, ih (fun e he ↦ hall e (List.mem_cons_of_mem _ he))]
    simp [applyTetraEvent, hdest, hne]

theorem foldl_deliver_propose_fields {evs : List (TetraEvent P V)} {p : P}
    (hall : ∀ ev ∈ evs, ∃ s e, ev = .deliver ⟨s, p, .propose e⟩)
    (s : P → TetraProcState P V) :
    let st' := (evs.foldl applyTetraEvent s) p
    st'.val = (s p).val ∧ st'.view = (s p).view ∧ st'.proposed = (s p).proposed ∧
      st'.voted = (s p).voted ∧ st'.sentVote2 = (s p).sentVote2 ∧
      st'.sentVote3 = (s p).sentVote3 ∧ st'.sentVote4 = (s p).sentVote4 ∧
      st'.decidedInView = (s p).decidedInView ∧ st'.v1 = (s p).v1 ∧
      st'.prevV1 = (s p).prevV1 ∧ st'.v2 = (s p).v2 ∧ st'.prevV2 = (s p).prevV2 ∧
      st'.v3 = (s p).v3 ∧ st'.v4 = (s p).v4 ∧ st'.rcvdSuggest = (s p).rcvdSuggest ∧
      st'.rcvdProof = (s p).rcvdProof ∧ st'.rcvdVote1 = (s p).rcvdVote1 ∧
      st'.rcvdVote2 = (s p).rcvdVote2 ∧ st'.rcvdVote3 = (s p).rcvdVote3 ∧
      st'.rcvdVote4 = (s p).rcvdVote4 := by
  induction evs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  | cons ev tl ih =>
    rcases hall ev (List.mem_cons_self ..) with ⟨src, e, rfl⟩
    have htl := ih (fun e' he' ↦ hall e' (List.mem_cons_of_mem _ he'))
      (applyTetraEvent s (.deliver ⟨src, p, .propose e⟩))
    simpa [applyTetraEvent] using htl

theorem foldl_deliver_suggest_fields {evs : List (TetraEvent P V)} {p : P}
    (hall : ∀ ev ∈ evs, ∃ s m, ev = .deliver ⟨s, p, .suggest m⟩)
    (s : P → TetraProcState P V) :
    let st' := (evs.foldl applyTetraEvent s) p
    st'.val = (s p).val ∧ st'.view = (s p).view ∧ st'.proposed = (s p).proposed ∧
      st'.voted = (s p).voted ∧ st'.sentVote2 = (s p).sentVote2 ∧
      st'.sentVote3 = (s p).sentVote3 ∧ st'.sentVote4 = (s p).sentVote4 ∧
      st'.decidedInView = (s p).decidedInView ∧ st'.v1 = (s p).v1 ∧
      st'.prevV1 = (s p).prevV1 ∧ st'.v2 = (s p).v2 ∧ st'.prevV2 = (s p).prevV2 ∧
      st'.v3 = (s p).v3 ∧ st'.v4 = (s p).v4 ∧ st'.rcvdPropose = (s p).rcvdPropose ∧
      st'.rcvdProof = (s p).rcvdProof ∧ st'.rcvdVote1 = (s p).rcvdVote1 ∧
      st'.rcvdVote2 = (s p).rcvdVote2 ∧ st'.rcvdVote3 = (s p).rcvdVote3 ∧
      st'.rcvdVote4 = (s p).rcvdVote4 := by
  induction evs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  | cons ev tl ih =>
    rcases hall ev (List.mem_cons_self ..) with ⟨src, m, rfl⟩
    have htl := ih (fun e' he' ↦ hall e' (List.mem_cons_of_mem _ he'))
      (applyTetraEvent s (.deliver ⟨src, p, .suggest m⟩))
    simpa [applyTetraEvent] using htl

/-- Folding a `filterMap` of `.propose` deliveries over a list `L` updates `rcvdPropose t` iff
`t ∈ L`. -/
theorem foldl_filterMap_propose_rcvd {L : List P} {p : P} {target : TetraProcState P V}
    {s : P → TetraProcState P V}
    (hdom : ∀ t, OptDom VoteEntry.view ((s p).rcvdPropose t) (target.rcvdPropose t))
    (t : P) :
    let evs := L.filterMap fun u ↦ (target.rcvdPropose u).map fun e ↦ .deliver ⟨u, p, .propose e⟩
    ((evs.foldl applyTetraEvent s) p).rcvdPropose t =
      if t ∈ L then target.rcvdPropose t else (s p).rcvdPropose t := by
  induction L generalizing s with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filterMap_cons, List.mem_cons]
    cases ha : target.rcvdPropose a with
    | none =>
      simp only [Option.map_none]
      rw [ih hdom]
      by_cases hta : t = a
      · subst hta
        have hsn : (s p).rcvdPropose t = none := by
          cases hc : (s p).rcvdPropose t with
          | none => rfl
          | some x => obtain ⟨y, hy, _⟩ := hdom t x hc; rw [ha] at hy; cases hy
        by_cases htl : t ∈ tl <;> simp [htl, ha, hsn]
      · simp [hta]
    | some e =>
      simp only [Option.map_some, List.foldl_cons]
      have hdom' : ∀ u, OptDom VoteEntry.view
          ((applyTetraEvent s (.deliver ⟨a, p, .propose e⟩) p).rcvdPropose u)
          (target.rcvdPropose u) := by
        intro u
        simp only [applyTetraEvent, Function.update_self, TetraProcState.receiveMsg_propose]
        by_cases hua : u = a
        · subst hua; simp only [Function.update_self]
          rw [updateByView_of_optDom VoteEntry.view (ha ▸ hdom u), ha]
          exact optDom_refl _ _
        · simp only [Function.update_of_ne hua]; exact hdom u
      rw [ih hdom']
      simp only [applyTetraEvent, Function.update_self, TetraProcState.receiveMsg_propose]
      by_cases hta : t = a
      · subst hta
        simp only [true_or, ↓reduceIte, Function.update_self]
        by_cases htl : t ∈ tl
        · simp [htl]
        · simp [htl, updateByView_of_optDom VoteEntry.view (ha ▸ hdom t), ha]
      · simp [hta]

/-- Folding a `filterMap` of `.suggest` deliveries over a list `L` updates `rcvdSuggest t` iff
`t ∈ L`. -/
theorem foldl_filterMap_suggest_rcvd {L : List P} {p : P} {target : TetraProcState P V}
    {s : P → TetraProcState P V}
    (hdom : ∀ t, OptDom SuggestPayload.view ((s p).rcvdSuggest t) (target.rcvdSuggest t))
    (t : P) :
    let evs := L.filterMap fun u ↦ (target.rcvdSuggest u).map fun m ↦ .deliver ⟨u, p, .suggest m⟩
    ((evs.foldl applyTetraEvent s) p).rcvdSuggest t =
      if t ∈ L then target.rcvdSuggest t else (s p).rcvdSuggest t := by
  induction L generalizing s with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filterMap_cons, List.mem_cons]
    cases ha : target.rcvdSuggest a with
    | none =>
      simp only [Option.map_none]
      rw [ih hdom]
      by_cases hta : t = a
      · subst hta
        have hsn : (s p).rcvdSuggest t = none := by
          cases hc : (s p).rcvdSuggest t with
          | none => rfl
          | some x => obtain ⟨y, hy, _⟩ := hdom t x hc; rw [ha] at hy; cases hy
        by_cases htl : t ∈ tl <;> simp [htl, ha, hsn]
      · simp [hta]
    | some m =>
      simp only [Option.map_some, List.foldl_cons]
      have hdom' : ∀ u, OptDom SuggestPayload.view
          ((applyTetraEvent s (.deliver ⟨a, p, .suggest m⟩) p).rcvdSuggest u)
          (target.rcvdSuggest u) := by
        intro u
        simp only [applyTetraEvent, Function.update_self, TetraProcState.receiveMsg_suggest]
        by_cases hua : u = a
        · subst hua; simp only [Function.update_self]
          rw [updateByView_of_optDom SuggestPayload.view (ha ▸ hdom u), ha]
          exact optDom_refl _ _
        · simp only [Function.update_of_ne hua]; exact hdom u
      rw [ih hdom']
      simp only [applyTetraEvent, Function.update_self, TetraProcState.receiveMsg_suggest]
      by_cases hta : t = a
      · subst hta
        simp only [true_or, ↓reduceIte, Function.update_self]
        by_cases htl : t ∈ tl
        · simp [htl]
        · simp [htl, updateByView_of_optDom SuggestPayload.view (ha ▸ hdom t), ha]
      · simp [hta]

/-- Folding `syncSuggestView` (or any prefix of it) over `L` updates `rcvdSuggest t` to
`target.rcvdSuggest t` whenever `t ∈ L` and `target.rcvdSuggest t` has view `target.view`. -/
theorem foldl_filterMap_suggestView_rcvd {L : List P} {p : P} {target : TetraProcState P V}
    {s : P → TetraProcState P V}
    (hlt : ∀ u m, (s p).rcvdSuggest u = some m → m.view < target.view)
    (t : P) :
    let evs := L.filterMap fun u ↦
      match target.rcvdSuggest u with
      | some m => if m.view = target.view then some (.deliver ⟨u, p, .suggest m⟩) else none
      | none => none
    ((evs.foldl applyTetraEvent s) p).rcvdSuggest t =
      if t ∈ L ∧ ∃ m, target.rcvdSuggest t = some m ∧ m.view = target.view then
        target.rcvdSuggest t
      else (s p).rcvdSuggest t := by
  induction L generalizing s with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filterMap_cons, List.mem_cons]
    cases ha : target.rcvdSuggest a with
    | none =>
      rw [ih hlt]
      by_cases hta : t = a
      · subst hta; simp [ha]
      · simp [hta]
    | some m =>
      by_cases hmv : m.view = target.view
      · simp only [hmv, ↓reduceIte, List.foldl_cons]
        -- After processing `a`, `rcvdSuggest a = some m`; handle `t = a` vs `t ≠ a` cleanly.
        have hstep_a : (applyTetraEvent s (.deliver ⟨a, p, .suggest m⟩) p).rcvdSuggest a =
            some m := by
          simp only [applyTetraEvent, Function.update_self, TetraProcState.receiveMsg_suggest]
          exact updateByView_eq_some_of_lt SuggestPayload.view fun old hold ↦ by
            rw [hmv]; exact hlt a old hold
        have hstep_ne : ∀ u ≠ a,
            (applyTetraEvent s (.deliver ⟨a, p, .suggest m⟩) p).rcvdSuggest u =
              (s p).rcvdSuggest u := by
          intro u hu
          simp [applyTetraEvent, hu]
        -- Note: if `a ∈ tl`, `updateByView` on `some m` with `m` is a no-op!
        -- Prove directly by tracking `u ≠ a` vs `u = a`.
        let s₁ := applyTetraEvent s (.deliver ⟨a, p, .suggest m⟩)
        have hpres_a : ∀ (L' : List P) (s' : P → TetraProcState P V),
            (s' p).rcvdSuggest a = some m →
            ((L'.filterMap fun u ↦ match target.rcvdSuggest u with
              | some m' => if m'.view = target.view then some (.deliver ⟨u, p, .suggest m'⟩)
                else none
              | none => none).foldl applyTetraEvent s' p).rcvdSuggest a = some m := by
          intro L'
          induction L' with
          | nil => intro s' hs'; exact hs'
          | cons b tl' ih' =>
            intro s' hs'
            simp only [List.filterMap_cons]
            cases hb : target.rcvdSuggest b with
            | none => exact ih' s' hs'
            | some m' =>
              dsimp only
              split_ifs with hbv
              · simp only [List.foldl_cons]
                apply ih'
                simp only [applyTetraEvent, Function.update_self, TetraProcState.receiveMsg_suggest]
                by_cases hba : a = b
                · subst hba; rw [ha, Option.some.injEq] at hb; subst hb
                  simp [hs']
                · simp [hba, hs']
              · exact ih' s' hs'
        by_cases hta : t = a
        · subst hta
          rw [hpres_a tl s₁ hstep_a]
          simp [ha, hmv]
        · -- For `t ≠ a`, `a` never alters `rcvdSuggest t`, so fold on `tl` from `s₁` matches `s`.
          have hne_eq : ∀ (L' : List P) (s₁' s₂' : P → TetraProcState P V),
              (s₁' p).rcvdSuggest t = (s₂' p).rcvdSuggest t →
              ((L'.filterMap fun u ↦ match target.rcvdSuggest u with
                | some m' => if m'.view = target.view then some (.deliver ⟨u, p, .suggest m'⟩)
                  else none
                | none => none).foldl applyTetraEvent s₁' p).rcvdSuggest t =
              ((L'.filterMap fun u ↦ match target.rcvdSuggest u with
                | some m' => if m'.view = target.view then some (.deliver ⟨u, p, .suggest m'⟩)
                  else none
                | none => none).foldl applyTetraEvent s₂' p).rcvdSuggest t := by
            intro L'
            induction L' with
            | nil => intro _ _ h; exact h
            | cons b tl' ih' =>
              intro s₁' s₂' heq'
              simp only [List.filterMap_cons]
              cases hb : target.rcvdSuggest b with
              | none => exact ih' s₁' s₂' heq'
              | some m' =>
                dsimp only
                split_ifs with hbv
                · simp only [List.foldl_cons]
                  apply ih'
                  simp only [applyTetraEvent, Function.update_self,
                    TetraProcState.receiveMsg_suggest]
                  by_cases htb : t = b
                  · subst htb; simp [heq']
                  · simp [htb, heq']
                · exact ih' s₁' s₂' heq'
          rw [hne_eq tl s₁ s (hstep_ne t hta), ih hlt]
          simp [hta]
      · simp only [hmv, ↓reduceIte]
        rw [ih hlt]
        by_cases hta : t = a
        · subst hta; simp [ha, hmv]
        · simp [hta]

theorem foldl_syncSuggestView_rcvd [Fintype P] {p : P} {target : TetraProcState P V}
    {s : P → TetraProcState P V}
    (hlt : ∀ u m, (s p).rcvdSuggest u = some m → m.view < target.view)
    {u : P} {m : SuggestPayload V} (hm : target.rcvdSuggest u = some m)
    (hmv : m.view = target.view) :
    ((syncSuggestView p target).foldl applyTetraEvent s p).rcvdSuggest u = some m := by
  have := foldl_filterMap_suggestView_rcvd (L := (Finset.univ : Finset P).toList) hlt u
  simpa [syncSuggestView, Finset.mem_toList, hm, hmv] using this

end FoldlHelpers

/-! ### Monotonicity of `TetraProposePre` under adding same-view `SUGGEST` entries -/

section MonoSuggest

variable {P V : Type*} [Fintype P]
variable {valid : V → Prop} {leader : ℕ → P} {f : ℕ}

theorem tetraProposePre_mono_suggest {p : P} {st₁ st₂ : TetraProcState P V} {x : V}
    (hval : st₂.val = st₁.val) (hview : st₂.view = st₁.view) (hprop : st₂.proposed = st₁.proposed)
    (hsug : ∀ s m, st₁.rcvdSuggest s = some m → m.view = st₁.view → st₂.rcvdSuggest s = some m)
    (hpre : TetraProposePre valid leader f p st₁ x) :
    TetraProposePre valid leader f p st₂ x := by
  rcases hpre with ⟨hv1, hld, hnotp, hvalid, ⟨Q, hQ, hQs⟩, hsafe, hvin⟩
  refine ⟨by omega, by rw [hview]; exact hld, by rw [hprop]; exact hnotp, hvalid,
    ⟨Q, hQ, fun s hs ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨m, hm, hmv⟩ := hQs s hs
    exact ⟨m, hsug s m hm hmv, by omega⟩
  · rw [hview]
    rcases hsafe with hv | ⟨Q', hQ', hno3⟩ | ⟨Q', v', hQ', hv'1, hv'lt, hblk, hbd⟩
    · exact Or.inl hv
    · right; left
      refine ⟨Q', hQ', fun s hs ↦ ?_⟩
      obtain ⟨m, hm, hmv, hno⟩ := hno3 s hs
      exact ⟨m, hsug s m hm hmv, hmv, hno⟩
    · right; right
      refine ⟨Q', v', hQ', hv'1, hv'lt, ?_, fun s hs ↦ ?_⟩
      · obtain ⟨B, hB, hBs⟩ := hblk
        refine ⟨B, hB, fun s hs ↦ ?_⟩
        obtain ⟨m, hm, hmv, hsafeS⟩ := hBs s hs
        exact ⟨m, hsug s m hm hmv, hmv, hsafeS⟩
      · obtain ⟨m, hm, hmv, hbdS⟩ := hbd s hs
        exact ⟨m, hsug s m hm hmv, hmv, hbdS⟩
  · rcases hvin with rfl | ⟨s, m, hm, hmv, hmem⟩
    · exact Or.inl hval.symm
    · exact Or.inr ⟨s, m, hsug s m hm hmv, by omega, hmem⟩

end MonoSuggest

/-! ### Main block-boundary simulation invariant -/

section BlockInvariant

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
variable {valid : V → Prop} {initLeader : P} {leader : ℕ → P}
variable {f : ℕ} {F : Finset P} {initVal : P → V}

/-- State correspondence invariant holding between `equivStates E (blockOffset k) p` and
`E.states k p` for every correct process `p ∉ F`. -/
@[expose] def BlockInv (E : FastExecution valid initLeader leader f F initVal)
    (k : ℕ) (p : P) : Prop :=
  let sim := equivStates E (blockOffset (equivBlock E) k) p
  let fast := E.states k p
  if fast.startedTetra = false then
    sim = TetraProcState.init (equivInitVal E p) ∧
      fast.tetra = TetraProcState.init fast.tetra.val
  else if fast.lock = none then
    sim = fast.tetra
  else
    sim.val = fast.tetra.val ∧ sim.view = fast.tetra.view ∧
      sim.proposed = fast.tetra.proposed ∧ sim.voted = fast.tetra.voted ∧
      sim.sentVote2 = fast.tetra.sentVote2 ∧ sim.sentVote3 = fast.tetra.sentVote3 ∧
      sim.sentVote4 = fast.tetra.sentVote4 ∧ sim.decidedInView = fast.tetra.decidedInView ∧
      sim.v1 = fast.tetra.v1 ∧ sim.prevV1 = fast.tetra.prevV1 ∧
      sim.v2 = fast.tetra.v2 ∧ sim.prevV2 = fast.tetra.prevV2 ∧
      sim.v3 = fast.tetra.v3 ∧ sim.v4 = fast.tetra.v4 ∧
      sim.rcvdProof = fast.tetra.rcvdProof ∧
      sim.rcvdVote1 = fast.tetra.rcvdVote1 ∧ sim.rcvdVote2 = fast.tetra.rcvdVote2 ∧
      sim.rcvdVote3 = fast.tetra.rcvdVote3 ∧ sim.rcvdVote4 = fast.tetra.rcvdVote4 ∧
      (∀ s, OptDom VoteEntry.view (sim.rcvdPropose s) (fast.tetra.rcvdPropose s)) ∧
      (∀ s, OptDom SuggestPayload.view (sim.rcvdSuggest s) (fast.tetra.rcvdSuggest s)) ∧
      (∀ s e, sim.rcvdPropose s = some e →
        e.view ≤ sim.view ∧ (sim.voted = false → e.view < sim.view)) ∧
      (∀ s m, sim.rcvdSuggest s = some m →
        m.view ≤ sim.view ∧ (sim.proposed = false → m.view < sim.view))

theorem blockInv_of_not_started {E : FastExecution valid initLeader leader f F initVal}
    {k : ℕ} {p : P} (hinv : BlockInv E k p) (hst : (E.states k p).startedTetra = false) :
    equivStates E (blockOffset (equivBlock E) k) p = TetraProcState.init (equivInitVal E p) := by
  unfold BlockInv at hinv; simp only [hst, ↓reduceIte] at hinv; exact hinv.1

theorem blockInv_of_unlocked {E : FastExecution valid initLeader leader f F initVal}
    {k : ℕ} {p : P} (hinv : BlockInv E k p) (hst : (E.states k p).startedTetra = true)
    (hlk : (E.states k p).lock = none) :
    equivStates E (blockOffset (equivBlock E) k) p = (E.states k p).tetra := by
  unfold BlockInv at hinv; simp only [hst, hlk, Bool.true_eq_false, ↓reduceIte] at hinv; exact hinv

theorem blockInv_locked_bounds {E : FastExecution valid initLeader leader f F initVal}
    {k : ℕ} {p : P} (hinv : BlockInv E k p) (hst : (E.states k p).startedTetra = true)
    {l : V} (hlk : (E.states k p).lock = some l) :
    let sim := equivStates E (blockOffset (equivBlock E) k) p
    let t := (E.states k p).tetra
    (∀ s, OptDom VoteEntry.view (sim.rcvdPropose s) (t.rcvdPropose s)) ∧
    (∀ s, OptDom SuggestPayload.view (sim.rcvdSuggest s) (t.rcvdSuggest s)) ∧
    (∀ s e, sim.rcvdPropose s = some e →
      e.view ≤ sim.view ∧ (sim.voted = false → e.view < sim.view)) ∧
    (∀ s m, sim.rcvdSuggest s = some m →
      m.view ≤ sim.view ∧ (sim.proposed = false → m.view < sim.view)) := by
  unfold BlockInv at hinv
  simp only [hst, hlk, Bool.true_eq_false, reduceCtorEq, ↓reduceIte] at hinv
  exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Auxiliary lemma: `BlockInv` implies all fields other than `val`/`rcvdPropose`/`rcvdSuggest`
match `(E.states k p).tetra` whenever `startedTetra = true`. -/
theorem blockInv_core_eq {E : FastExecution valid initLeader leader f F initVal}
    {k : ℕ} {p : P} (hinv : BlockInv E k p) (hst : (E.states k p).startedTetra = true) :
    let sim := equivStates E (blockOffset (equivBlock E) k) p
    let t := (E.states k p).tetra
    sim.val = t.val ∧ sim.view = t.view ∧ sim.proposed = t.proposed ∧ sim.voted = t.voted ∧
      sim.sentVote2 = t.sentVote2 ∧ sim.sentVote3 = t.sentVote3 ∧
      sim.sentVote4 = t.sentVote4 ∧ sim.decidedInView = t.decidedInView ∧
      sim.v1 = t.v1 ∧ sim.prevV1 = t.prevV1 ∧ sim.v2 = t.v2 ∧ sim.prevV2 = t.prevV2 ∧
      sim.v3 = t.v3 ∧ sim.v4 = t.v4 ∧ sim.rcvdProof = t.rcvdProof ∧
      sim.rcvdVote1 = t.rcvdVote1 ∧ sim.rcvdVote2 = t.rcvdVote2 ∧
      sim.rcvdVote3 = t.rcvdVote3 ∧ sim.rcvdVote4 = t.rcvdVote4 := by
  unfold BlockInv at hinv
  simp only [hst, Bool.true_eq_false, ↓reduceIte] at hinv
  split_ifs at hinv
  · rw [hinv]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  · rcases hinv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

/-- Helper: every event in `equivBlock E k` modifies only the single acting process `q` of
`E.events k` (so any process `p ≠ q` keeps the exact same simulated state across the block). -/
theorem equivBlock_other_const (E : FastExecution valid initLeader leader f F initVal)
    (k : ℕ) {p : P}
    (hact : ∀ env, E.events k = .tetra (.deliver env) → env.dest ≠ p)
    (hact_nv : ∀ v, E.events k ≠ .tetra (.newView p v))
    (hact_pr : ∀ x, E.events k ≠ .tetra (.propose p x))
    (hact_v1 : ∀ x, E.events k ≠ .tetra (.vote1 p x))
    (hact_v2 : ∀ x, E.events k ≠ .tetra (.vote2 p x))
    (hact_v3 : ∀ x, E.events k ≠ .tetra (.vote3 p x))
    (hact_v4 : ∀ x, E.events k ≠ .tetra (.vote4 p x))
    (hact_dc : ∀ x, E.events k ≠ .tetra (.decide p x))
    (hact_un : E.events k ≠ .unlock p) :
    ∀ i ≤ (equivBlock E k).length,
      equivStates E (blockOffset (equivBlock E) k + i) p =
        equivStates E (blockOffset (equivBlock E) k) p := by
  intro i hi
  rw [equivStates_add_foldl E k i hi]
  apply foldl_applyTetraEvent_const_of_forall
  intro ev hev s
  have hmem : ev ∈ equivBlock E k := List.mem_of_mem_take hev
  cases hek : E.events k with
  | unlock q =>
    simp only [equivBlock, hek, List.mem_append, List.mem_singleton] at hmem
    have hpq : p ≠ q := fun h ↦ hact_un (h ▸ hek)
    rcases hmem with (hp | hs) | rfl
    · obtain ⟨_, _, _, rfl⟩ := mem_syncPropose hp; simp [applyTetraEvent, hpq]
    · obtain ⟨_, _, _, rfl⟩ := mem_syncSuggest hs; simp [applyTetraEvent, hpq]
    · rfl
  | tetra tev =>
    cases tev with
    | newView q v =>
      simp only [equivBlock, hek, List.mem_singleton] at hmem; subst hmem
      have hpq : p ≠ q := fun h ↦ hact_nv v (h ▸ hek)
      simp [applyTetraEvent, hpq]
    | deliver env =>
      have hpd : p ≠ env.dest := (hact env hek).symm
      cases hb : env.body <;> simp only [equivBlock, hek, hb] at hmem <;>
        (try split_ifs at hmem) <;> simp only [List.mem_singleton] at hmem <;>
        subst hmem <;> simp [applyTetraEvent, hpd]
    | propose q x =>
      simp only [equivBlock, hek] at hmem
      have hpq : p ≠ q := fun h ↦ hact_pr x (h ▸ hek)
      split_ifs at hmem
      · simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hs | rfl
        · obtain ⟨_, _, _, _, rfl⟩ := mem_syncSuggestView hs; simp [applyTetraEvent, hpq]
        · simp [applyTetraEvent, hpq]
      · simp only [List.mem_singleton] at hmem; subst hmem; simp [applyTetraEvent, hpq]
    | vote1 q x =>
      simp only [equivBlock, hek] at hmem
      have hpq : p ≠ q := fun h ↦ hact_v1 x (h ▸ hek)
      split_ifs at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp [applyTetraEvent, hpq]
      · simp only [List.mem_singleton] at hmem; subst hmem; simp [applyTetraEvent, hpq]
    | vote2 q x =>
      simp only [equivBlock, hek, List.mem_singleton] at hmem; subst hmem
      have hpq : p ≠ q := fun h ↦ hact_v2 x (h ▸ hek)
      simp [applyTetraEvent, hpq]
    | vote3 q x =>
      simp only [equivBlock, hek, List.mem_singleton] at hmem; subst hmem
      have hpq : p ≠ q := fun h ↦ hact_v3 x (h ▸ hek)
      simp [applyTetraEvent, hpq]
    | vote4 q x =>
      simp only [equivBlock, hek, List.mem_singleton] at hmem; subst hmem
      have hpq : p ≠ q := fun h ↦ hact_v4 x (h ▸ hek)
      simp [applyTetraEvent, hpq]
    | decide q x =>
      simp only [equivBlock, hek, List.mem_singleton] at hmem; subst hmem
      have hpq : p ≠ q := fun h ↦ hact_dc x (h ▸ hek)
      simp [applyTetraEvent, hpq]
    | stutter => simp only [equivBlock, hek, List.mem_singleton] at hmem; subst hmem; rfl
  | _ => simp only [equivBlock, hek, List.mem_singleton] at hmem; subst hmem; rfl

/-- Inductive proof of `BlockInv E k p` for all `k : ℕ` and all correct processes `p ∉ F`. -/
theorem equiv_blockInv (E : FastExecution valid initLeader leader f F initVal)
    {p : P} (hp : p ∉ F) (k : ℕ) : BlockInv E k p := by
  induction k with
  | zero =>
    unfold BlockInv
    rw [blockOffset_zero, equivStates, E.init_eq p hp]
    simp
  | succ k ih =>
    have hstep_other : ∀ (hunch : E.states (k + 1) p = E.states k p)
        (hsame : equivStates E (blockOffset (equivBlock E) (k + 1)) p =
          equivStates E (blockOffset (equivBlock E) k) p), BlockInv E (k + 1) p := by
      intro hunch hsame; unfold BlockInv at ih ⊢; rw [hsame, hunch]; exact ih
    have hs := E.step_valid k
    cases hek : E.events k with
    | sendFastPropose q =>
      rw [hek] at hs; rcases hs with ⟨_, hpre, hsu⟩
      have hblk : equivBlock E k = [.stutter] := by simp [equivBlock, hek]
      have hsim : equivStates E (blockOffset (equivBlock E) (k + 1)) p =
          equivStates E (blockOffset (equivBlock E) k) p := by
        rw [equivStates_blockOffset_succ, hblk]; rfl
      by_cases hpq : p = q
      · subst hpq
        have hst : (E.states k p).startedTetra = false := hpre.2.1
        unfold BlockInv at ih ⊢
        rw [hsim, hsu]; simp only [Function.update_self, hst, ↓reduceIte] at ih ⊢
        exact ih
      · exact hstep_other (by rw [hsu]; simp [hpq]) hsim
    | deliverView0 env =>
      rw [hek] at hs; rcases hs with ⟨_, hsu⟩
      have hblk : equivBlock E k = [.stutter] := by simp [equivBlock, hek]
      have hsim : equivStates E (blockOffset (equivBlock E) (k + 1)) p =
          equivStates E (blockOffset (equivBlock E) k) p := by
        rw [equivStates_blockOffset_succ, hblk]; rfl
      by_cases hpd : p = env.dest
      · subst hpd
        unfold BlockInv at ih ⊢
        rw [hsim, hsu]; simp only [Function.update_self, FastProcState.receiveView0_startedTetra,
          FastProcState.receiveView0_lock, FastProcState.receiveView0_tetra]
        exact ih
      · exact hstep_other (by rw [hsu]; simp [hpd]) hsim
    | vote0 q x =>
      rw [hek] at hs; rcases hs with ⟨_, hpre, hsu⟩
      have hblk : equivBlock E k = [.stutter] := by simp [equivBlock, hek]
      have hsim : equivStates E (blockOffset (equivBlock E) (k + 1)) p =
          equivStates E (blockOffset (equivBlock E) k) p := by
        rw [equivStates_blockOffset_succ, hblk]; rfl
      by_cases hpq : p = q
      · subst hpq; unfold BlockInv at ih ⊢
        rw [hsim, hsu]; simp only [Function.update_self, hpre.1, ↓reduceIte] at ih ⊢; exact ih
      · exact hstep_other (by rw [hsu]; simp [hpq]) hsim
    | lockCommit q x =>
      rw [hek] at hs; rcases hs with ⟨_, hpre, hsu⟩
      have hblk : equivBlock E k = [.stutter] := by simp [equivBlock, hek]
      have hsim : equivStates E (blockOffset (equivBlock E) (k + 1)) p =
          equivStates E (blockOffset (equivBlock E) k) p := by
        rw [equivStates_blockOffset_succ, hblk]; rfl
      by_cases hpq : p = q
      · subst hpq; unfold BlockInv at ih ⊢
        rw [hsim, hsu]; simp only [Function.update_self, FastProcState.lockVal_startedTetra,
          hpre.1, ↓reduceIte] at ih ⊢
        refine ⟨ih.1, ?_⟩
        rw [show ((E.states k p).lockVal x).tetra =
            { (E.states k p).tetra with val := x } from rfl, ih.2]; rfl
      · exact hstep_other (by rw [hsu]; simp [hpq]) hsim
    | decideView0 q x =>
      rw [hek] at hs; rcases hs with ⟨_, _, hsu⟩
      have hblk : equivBlock E k = [.stutter] := by simp [equivBlock, hek]
      have hsim : equivStates E (blockOffset (equivBlock E) (k + 1)) p =
          equivStates E (blockOffset (equivBlock E) k) p := by
        rw [equivStates_blockOffset_succ, hblk]; rfl
      by_cases hpq : p = q
      · subst hpq; unfold BlockInv at ih ⊢; rw [hsim, hsu]; simp only [Function.update_self]
        exact ih
      · exact hstep_other (by rw [hsu]; simp [hpq]) hsim
    | timeout q =>
      rw [hek] at hs; rcases hs with ⟨_, hnotst, hsu⟩
      have hblk : equivBlock E k = [.stutter] := by simp [equivBlock, hek]
      have hsim : equivStates E (blockOffset (equivBlock E) (k + 1)) p =
          equivStates E (blockOffset (equivBlock E) k) p := by
        rw [equivStates_blockOffset_succ, hblk]; rfl
      by_cases hpq : p = q
      · subst hpq
        unfold BlockInv at ih ⊢
        simp only [hnotst, ↓reduceIte] at ih
        have hst1 : (E.states (k + 1) p).startedTetra = true := by rw [hsu]; simp
        have hval : (E.states k p).tetra.val = equivInitVal E p := by
          have := equivInitVal_eq_of_started E hp hst1
          rw [hsu] at this; simpa using this
        have htetra_eq : (E.states (k + 1) p).tetra = TetraProcState.init (equivInitVal E p) := by
          rw [hsu]; simp only [Function.update_self, FastProcState.startTetra_tetra]
          rw [ih.2, hval]
        dsimp only
        rw [hsim, hst1]; simp only [Bool.true_eq_false, ↓reduceIte]
        rw [ih.1, htetra_eq]
        split_ifs
        · rfl
        · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, fun _ ↦ optDom_refl _ _, fun _ ↦ optDom_refl _ _,
            fun _ _ h ↦ by simp at h, fun _ _ h ↦ by simp at h⟩
      · exact hstep_other (by rw [hsu]; simp [hpq]) hsim
    | unlock q =>
      rw [hek] at hs; rcases hs with ⟨_, ⟨hst, l, hlock, _⟩, hsu⟩
      by_cases hpq : p = q
      · subst hpq
        have hblk : equivBlock E k =
            syncPropose p (E.states k p).tetra ++ syncSuggest p (E.states k p).tetra ++
              [.stutter] := by simp [equivBlock, hek]
        unfold BlockInv at ih ⊢
        simp only [hst, hlock, Bool.true_eq_false, reduceCtorEq, ↓reduceIte] at ih
        rw [hsu]; simp only [Function.update_self, hst, Bool.true_eq_false, ↓reduceIte]
        rw [equivStates_blockOffset_succ, hblk]
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, applyTetraEvent]
        let s0 := equivStates E (blockOffset (equivBlock E) k)
        let s1 := (syncPropose p (E.states k p).tetra).foldl applyTetraEvent s0
        let s2 := (syncSuggest p (E.states k p).tetra).foldl applyTetraEvent s1
        have hp_all : ∀ ev ∈ syncPropose p (E.states k p).tetra,
            ∃ s e, ev = .deliver ⟨s, p, .propose e⟩ := by
          intro ev hev; unfold syncPropose at hev; rw [List.mem_filterMap] at hev
          obtain ⟨u, _, hu⟩ := hev
          cases hc : (E.states k p).tetra.rcvdPropose u <;> rw [hc] at hu <;> simp at hu
          exact ⟨u, _, hu.symm⟩
        have hs_all : ∀ ev ∈ syncSuggest p (E.states k p).tetra,
            ∃ s m, ev = .deliver ⟨s, p, .suggest m⟩ := by
          intro ev hev; unfold syncSuggest at hev; rw [List.mem_filterMap] at hev
          obtain ⟨u, _, hu⟩ := hev
          cases hc : (E.states k p).tetra.rcvdSuggest u <;> rw [hc] at hu <;> simp at hu
          exact ⟨u, _, hu.symm⟩
        have hf1 := foldl_deliver_propose_fields hp_all s0
        have hf2 := foldl_deliver_suggest_fields hs_all s1
        have hdom_p : ∀ t, OptDom VoteEntry.view ((s0 p).rcvdPropose t)
            ((E.states k p).tetra.rcvdPropose t) := ih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hdom_s1 : ∀ t, OptDom SuggestPayload.view ((s1 p).rcvdSuggest t)
            ((E.states k p).tetra.rcvdSuggest t) := by
          intro t; rw [hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact ih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t
        have hrp : (s1 p).rcvdPropose = (E.states k p).tetra.rcvdPropose := by
          funext t
          have := foldl_filterMap_propose_rcvd (L := (Finset.univ : Finset P).toList) hdom_p t
          simpa [s1, syncPropose, Finset.mem_toList] using this
        have hrs : (s2 p).rcvdSuggest = (E.states k p).tetra.rcvdSuggest := by
          funext t
          have := foldl_filterMap_suggest_rcvd (L := (Finset.univ : Finset P).toList) hdom_s1 t
          simpa [s2, syncSuggest, Finset.mem_toList] using this
        have hcore : s2 p = (E.states k p).tetra := by
          apply TetraProcState.ext
          · exact hf2.1.trans (hf1.1.trans ih.1)
          · exact hf2.2.1.trans (hf1.2.1.trans ih.2.1)
          · exact hf2.2.2.1.trans (hf1.2.2.1.trans ih.2.2.1)
          · exact hf2.2.2.2.1.trans (hf1.2.2.2.1.trans ih.2.2.2.1)
          · exact hf2.2.2.2.2.1.trans (hf1.2.2.2.2.1.trans ih.2.2.2.2.1)
          · exact hf2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.1.trans ih.2.2.2.2.2.1)
          · exact hf2.2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.2.1.trans ih.2.2.2.2.2.2.1)
          · exact hf2.2.2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.2.2.1.trans ih.2.2.2.2.2.2.2.1)
          · exact hf2.2.2.2.2.2.2.2.2.1.trans (hf1.2.2.2.2.2.2.2.2.1.trans ih.2.2.2.2.2.2.2.2.1)
          · exact hf2.2.2.2.2.2.2.2.2.2.1.trans
              (hf1.2.2.2.2.2.2.2.2.2.1.trans ih.2.2.2.2.2.2.2.2.2.1)
          · exact hf2.2.2.2.2.2.2.2.2.2.2.1.trans
              (hf1.2.2.2.2.2.2.2.2.2.2.1.trans ih.2.2.2.2.2.2.2.2.2.2.1)
          · exact hf2.2.2.2.2.2.2.2.2.2.2.2.1.trans
              (hf1.2.2.2.2.2.2.2.2.2.2.2.1.trans ih.2.2.2.2.2.2.2.2.2.2.2.1)
          · exact hf2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
              (hf1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ih.2.2.2.2.2.2.2.2.2.2.2.2.1)
          · exact hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
              (hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ih.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          · exact hrs
          · exact hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
              (hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          · exact hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hrp
          · exact hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
              (hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          · exact hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
              (hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          · exact hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
              (hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
                ih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          · exact hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
              (hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
                ih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        exact hcore
      · have hunch : E.states (k + 1) p = E.states k p := by rw [hsu]; simp [hpq]
        have hsim := equivBlock_other_const E k (p := p) (fun _ h ↦ by rw [hek] at h; cases h)
          (fun _ h ↦ by rw [hek] at h; cases h) (fun _ h ↦ by rw [hek] at h; cases h)
          (fun _ h ↦ by rw [hek] at h; cases h) (fun _ h ↦ by rw [hek] at h; cases h)
          (fun _ h ↦ by rw [hek] at h; cases h) (fun _ h ↦ by rw [hek] at h; cases h)
          (fun _ h ↦ by rw [hek] at h; cases h)
          (fun h ↦ by rw [hek] at h; exact hpq (by cases h; rfl))
          (equivBlock E k).length le_rfl
        rw [← blockOffset_succ] at hsim
        exact hstep_other hunch hsim
    | tetra tev =>
      rw [hek] at hs
      cases tev with
      | newView q v =>
        rcases hs with ⟨_, hst, hv1, hlt, hsu⟩
        have hblk : equivBlock E k = [.newView q v] := by simp [equivBlock, hek]
        by_cases hpq : p = q
        · subst hpq
          unfold BlockInv at ih ⊢
          rw [equivStates_blockOffset_succ, hblk]
          simp only [List.foldl_cons, List.foldl_nil, applyTetraEvent, Function.update_self]
          rw [hsu]; simp only [Function.update_self, hst, Bool.true_eq_false, ↓reduceIte] at ih ⊢
          split_ifs at ih ⊢
          · rw [ih]
          · rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
              h17, h18, h19, hdp, hds, hbp, hbs⟩
            refine ⟨by simpa using h1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simpa using h9,
              by simpa using h10, by simpa using h11, by simpa using h12, by simpa using h13,
              by simpa using h14, h15, h16, h17, h18, h19, by simpa using hdp, by simpa using hds,
              fun s e he ↦ ?_, fun s m hm ↦ ?_⟩
            · simp only [TetraProcState.enterView_rcvdPropose, TetraProcState.enterView_view,
                TetraProcState.enterView_voted] at he ⊢
              have ⟨hle, _⟩ := hbp s e he; exact ⟨by omega, fun _ ↦ by omega⟩
            · simp only [TetraProcState.enterView_rcvdSuggest, TetraProcState.enterView_view,
                TetraProcState.enterView_proposed] at hm ⊢
              have ⟨hle, _⟩ := hbs s m hm; exact ⟨by omega, fun _ ↦ by omega⟩
        · have hunch : E.states (k + 1) p = E.states k p := by rw [hsu]; simp [hpq]
          have hsim : equivStates E (blockOffset (equivBlock E) (k + 1)) p =
              equivStates E (blockOffset (equivBlock E) k) p := by
            rw [equivStates_blockOffset_succ, hblk]; simp [applyTetraEvent, hpq]
          exact hstep_other hunch hsim
      | deliver env =>
        rcases hs with ⟨_, hst, hsu⟩
        by_cases hpd : p = env.dest
        · subst hpd
          unfold BlockInv at ih ⊢
          rw [hsu]; simp only [Function.update_self, FastProcState.receiveTetra_startedTetra,
            FastProcState.receiveTetra_lock, FastProcState.receiveTetra_tetra,
            hst, Bool.true_eq_false, ↓reduceIte] at ih ⊢
          cases hlk : (E.states k env.dest).lock with
          | none =>
            have hblk : equivBlock E k = [.deliver env] := by
              cases hb : env.body <;> simp [equivBlock, hek, hb, hlk]
            rw [equivStates_blockOffset_succ, hblk]
            rw [hlk] at ih; simp only [↓reduceIte] at ih
            simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, applyTetraEvent,
              Function.update_self, ih]
          | some l =>
            rw [hlk] at ih
            simp only [reduceCtorEq, ↓reduceIte] at ih ⊢
            rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
              h17, h18, h19, hdp, hds, hbp, hbs⟩
            cases hbod : env.body with
            | propose e =>
              have hblk : equivBlock E k = [.stutter] := by simp [equivBlock, hek, hbod, hlk]
              rw [equivStates_blockOffset_succ, hblk]
              simp only [List.foldl_cons, List.foldl_nil, applyTetraEvent,
                TetraProcState.receiveMsg_propose]
              refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                h18, h19, fun s ↦ ?_, hds, hbp, hbs⟩
              by_cases hsrc : s = env.src
              · subst hsrc; simp only [Function.update_self]
                exact optDom_updateByView VoteEntry.view (hdp env.src) e
              · simp only [Function.update_of_ne hsrc]; exact hdp s
            | suggest m =>
              have hblk : equivBlock E k = [.stutter] := by simp [equivBlock, hek, hbod, hlk]
              rw [equivStates_blockOffset_succ, hblk]
              simp only [List.foldl_cons, List.foldl_nil, applyTetraEvent,
                TetraProcState.receiveMsg_suggest]
              refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                h18, h19, hdp, fun s ↦ ?_, hbp, hbs⟩
              by_cases hsrc : s = env.src
              · subst hsrc; simp only [Function.update_self]
                exact optDom_updateByView SuggestPayload.view (hds env.src) m
              · simp only [Function.update_of_ne hsrc]; exact hds s
            | proof m =>
              have hblk : equivBlock E k = [.deliver env] := by simp [equivBlock, hek, hbod]
              rw [equivStates_blockOffset_succ, hblk]
              simp only [List.foldl_cons, List.foldl_nil, applyTetraEvent, Function.update_self,
                hbod, TetraProcState.receiveMsg_proof]
              exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, by rw [h15], h16,
                h17, h18, h19, hdp, hds, hbp, hbs⟩
            | vote1 e =>
              have hblk : equivBlock E k = [.deliver env] := by simp [equivBlock, hek, hbod]
              rw [equivStates_blockOffset_succ, hblk]
              simp only [List.foldl_cons, List.foldl_nil, applyTetraEvent, Function.update_self,
                hbod, TetraProcState.receiveMsg_vote1]
              exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, by rw [h16],
                h17, h18, h19, hdp, hds, hbp, hbs⟩
            | vote2 e =>
              have hblk : equivBlock E k = [.deliver env] := by simp [equivBlock, hek, hbod]
              rw [equivStates_blockOffset_succ, hblk]
              simp only [List.foldl_cons, List.foldl_nil, applyTetraEvent, Function.update_self,
                hbod, TetraProcState.receiveMsg_vote2]
              exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
                by rw [h17], h18, h19, hdp, hds, hbp, hbs⟩
            | vote3 e =>
              have hblk : equivBlock E k = [.deliver env] := by simp [equivBlock, hek, hbod]
              rw [equivStates_blockOffset_succ, hblk]
              simp only [List.foldl_cons, List.foldl_nil, applyTetraEvent, Function.update_self,
                hbod, TetraProcState.receiveMsg_vote3]
              exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                by rw [h18], h19, hdp, hds, hbp, hbs⟩
            | vote4 e =>
              have hblk : equivBlock E k = [.deliver env] := by simp [equivBlock, hek, hbod]
              rw [equivStates_blockOffset_succ, hblk]
              simp only [List.foldl_cons, List.foldl_nil, applyTetraEvent, Function.update_self,
                hbod, TetraProcState.receiveMsg_vote4]
              exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                h18, by rw [h19], hdp, hds, hbp, hbs⟩
        · have hunch : E.states (k + 1) p = E.states k p := by rw [hsu]; simp [hpd]
          have hsim : equivStates E (blockOffset (equivBlock E) (k + 1)) p =
              equivStates E (blockOffset (equivBlock E) k) p := by
            have hblk_cases : equivBlock E k = [.stutter] ∨ equivBlock E k = [.deliver env] := by
              cases hb : env.body <;> simp only [equivBlock, hek, hb] <;>
                (cases (E.states k env.dest).lock <;> simp)
            rcases hblk_cases with hblk | hblk
            · rw [equivStates_blockOffset_succ, hblk]; rfl
            · rw [equivStates_blockOffset_succ, hblk]; simp [applyTetraEvent, hpd]
          exact hstep_other hunch hsim
      | propose q x =>
        rcases hs with ⟨_, ⟨hst, _, hpre⟩, hsu⟩
        by_cases hpq : p = q
        · subst hpq
          unfold BlockInv at ih ⊢
          rw [hsu]; simp only [Function.update_self, hst, Bool.true_eq_false, ↓reduceIte] at ih ⊢
          cases hlk : (E.states k p).lock with
          | none =>
            have hblk : equivBlock E k = [.propose p x] := by simp [equivBlock, hek, hlk]
            rw [equivStates_blockOffset_succ, hblk]
            rw [hlk] at ih; simp only [↓reduceIte] at ih
            simp [applyTetraEvent, ih]
          | some l =>
            have hblk : equivBlock E k =
                syncSuggestView p (E.states k p).tetra ++ [.propose p x] := by
              simp [equivBlock, hek, hlk]
            rw [equivStates_blockOffset_succ, hblk]
            rw [hlk] at ih
            simp only [reduceCtorEq, ↓reduceIte, List.foldl_append, List.foldl_cons,
              List.foldl_nil] at ih ⊢
            rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
              h17, h18, h19, hdp, hds, hbp, hbs⟩
            let s0 := equivStates E (blockOffset (equivBlock E) k)
            let s1 := (syncSuggestView p (E.states k p).tetra).foldl applyTetraEvent s0
            have hs_all : ∀ ev ∈ syncSuggestView p (E.states k p).tetra,
                ∃ u m, ev = .deliver ⟨u, p, .suggest m⟩ := fun _ hev ↦
              let ⟨u, m, _, _, heq⟩ := mem_syncSuggestView hev; ⟨u, m, heq⟩
            have hf1 := foldl_deliver_suggest_fields hs_all s0
            have hlt_s0 : ∀ u m, (s0 p).rcvdSuggest u = some m →
                m.view < (E.states k p).tetra.view := by
              intro u m hm
              have := (hbs u m hm).2 (by rw [h3]; exact hpre.2.2.1)
              omega
            have hrs1 : ∀ t, (s1 p).rcvdSuggest t =
                if ∃ m, (E.states k p).tetra.rcvdSuggest t = some m ∧
                    m.view = (E.states k p).tetra.view then
                  (E.states k p).tetra.rcvdSuggest t
                else (s0 p).rcvdSuggest t := by
              intro t
              have := foldl_filterMap_suggestView_rcvd
                (L := (Finset.univ : Finset P).toList) hlt_s0 t
              simpa [s1, syncSuggestView, Finset.mem_toList] using this
            simp only [applyTetraEvent, Function.update_self]
            refine ⟨hf1.1.trans h1, hf1.2.1.trans h2, trivial, hf1.2.2.2.1.trans h4,
              hf1.2.2.2.2.1.trans h5, hf1.2.2.2.2.2.1.trans h6, hf1.2.2.2.2.2.2.1.trans h7,
              hf1.2.2.2.2.2.2.2.1.trans h8, hf1.2.2.2.2.2.2.2.2.1.trans h9,
              hf1.2.2.2.2.2.2.2.2.2.1.trans h10, hf1.2.2.2.2.2.2.2.2.2.2.1.trans h11,
              hf1.2.2.2.2.2.2.2.2.2.2.2.1.trans h12, hf1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h13,
              hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h14,
              hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h15,
              hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h16,
              hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h17,
              hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h18,
              hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h19,
              fun t ↦ by rw [hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hdp t,
              fun t ↦ by
                rw [hrs1 t]; split_ifs
                · exact optDom_refl _ _
                · exact hds t,
              fun t e he ↦ by
                rw [hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at he
                have ⟨hl1, hl2⟩ := hbp t e he
                exact ⟨by rw [hf1.2.1]; exact hl1, fun hv ↦ by
                  rw [hf1.2.2.2.1] at hv; rw [hf1.2.1]; exact hl2 hv⟩,
              fun t m hm ↦ by
                rw [hrs1 t] at hm; split_ifs at hm with hex
                · obtain ⟨m', hm', hmv'⟩ := hex
                  rw [hm', Option.some.injEq] at hm; subst hm
                  exact ⟨by rw [hf1.2.1, h2, hmv'], fun h ↦ by cases h⟩
                · exact ⟨by rw [hf1.2.1]; exact (hbs t m hm).1, fun h ↦ by cases h⟩⟩
        · have hunch : E.states (k + 1) p = E.states k p := by rw [hsu]; simp [hpq]
          have hsim := equivBlock_other_const E k (p := p) (fun _ h ↦ by rw [hek] at h; cases h)
            (fun _ h ↦ by rw [hek] at h; cases h)
            (fun _ h ↦ by rw [hek] at h; exact hpq (by cases h; rfl))
            (fun _ h ↦ by rw [hek] at h; cases h) (fun _ h ↦ by rw [hek] at h; cases h)
            (fun _ h ↦ by rw [hek] at h; cases h) (fun _ h ↦ by rw [hek] at h; cases h)
            (fun _ h ↦ by rw [hek] at h; cases h) (fun h ↦ by rw [hek] at h; cases h)
            (equivBlock E k).length le_rfl
          rw [← blockOffset_succ] at hsim
          exact hstep_other hunch hsim
      | vote1 q x =>
        rcases hs with ⟨_, ⟨hst, _, hpre⟩, hsu⟩
        by_cases hpq : p = q
        · subst hpq
          unfold BlockInv at ih ⊢
          rw [hsu]; simp only [Function.update_self, hst, Bool.true_eq_false, ↓reduceIte] at ih ⊢
          cases hlk : (E.states k p).lock with
          | none =>
            have hblk : equivBlock E k = [.vote1 p x] := by simp [equivBlock, hek, hlk]
            rw [equivStates_blockOffset_succ, hblk]
            rw [hlk] at ih; simp only [↓reduceIte] at ih
            simp [applyTetraEvent, ih]
          | some l =>
            have hblk : equivBlock E k =
                [.deliver ⟨leader (E.states k p).tetra.view, p,
                  .propose ⟨(E.states k p).tetra.view, x⟩⟩, .vote1 p x] := by
              simp [equivBlock, hek, hlk]
            rw [equivStates_blockOffset_succ, hblk]
            rw [hlk] at ih
            simp only [reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil, applyTetraEvent,
              Function.update_self, TetraProcState.receiveMsg_propose] at ih ⊢
            rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
              h17, h18, h19, hdp, hds, hbp, hbs⟩
            have hup : updateByView VoteEntry.view
                ((equivStates E (blockOffset (equivBlock E) k) p).rcvdPropose
                  (leader (E.states k p).tetra.view))
                ⟨(E.states k p).tetra.view, x⟩ = some ⟨(E.states k p).tetra.view, x⟩ :=
              updateByView_eq_some_of_lt VoteEntry.view fun old hold ↦ by
                have := (hbp _ old hold).2 (by rw [h4]; exact hpre.2.1); dsimp only; omega
            refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, rfl,
              by simpa using h5, by simpa using h6, by simpa using h7, by simpa using h8,
              by simp [h2], by simp [h9, h10, h2], by simpa using h11, by simpa using h12,
              by simpa using h13, by simpa using h14, h15, h16, h17, h18, h19, fun t ↦ ?_,
              by simpa using hds, fun t e he ↦ ?_, by simpa using hbs⟩
            · simp only [TetraProcState.castVote1_rcvdPropose]
              by_cases htl : t = leader (E.states k p).tetra.view
              · subst htl; simp only [Function.update_self, hup]
                rw [hpre.2.2.2.1]; exact optDom_refl _ _
              · simp only [Function.update_of_ne htl]; exact hdp t
            · simp only [TetraProcState.castVote1_rcvdPropose, TetraProcState.castVote1_view,
                TetraProcState.castVote1_voted] at he ⊢
              by_cases htl : t = leader (E.states k p).tetra.view
              · subst htl; simp only [Function.update_self, hup, Option.some.injEq] at he
                subst he; exact ⟨by rw [h2], fun h ↦ by cases h⟩
              · simp only [Function.update_of_ne htl] at he
                exact ⟨(hbp t e he).1, fun h ↦ by cases h⟩
        · have hunch : E.states (k + 1) p = E.states k p := by rw [hsu]; simp [hpq]
          have hsim : equivStates E (blockOffset (equivBlock E) (k + 1)) p =
              equivStates E (blockOffset (equivBlock E) k) p := by
            cases hlk : (E.states k q).lock with
            | none =>
              have hblk : equivBlock E k = [.vote1 q x] := by simp [equivBlock, hek, hlk]
              rw [equivStates_blockOffset_succ, hblk]; simp [applyTetraEvent, hpq]
            | some _ =>
              have hblk : equivBlock E k =
                  [.deliver ⟨leader (E.states k q).tetra.view, q,
                    .propose ⟨(E.states k q).tetra.view, x⟩⟩, .vote1 q x] := by
                simp [equivBlock, hek, hlk]
              rw [equivStates_blockOffset_succ, hblk]; simp [applyTetraEvent, hpq]
          exact hstep_other hunch hsim
      | vote2 q x =>
        rcases hs with ⟨_, hst, _, hsu⟩
        have hblk : equivBlock E k = [.vote2 q x] := by simp [equivBlock, hek]
        by_cases hpq : p = q
        · subst hpq
          unfold BlockInv at ih ⊢
          rw [equivStates_blockOffset_succ, hblk]
          rw [hsu]; simp only [List.foldl_cons, List.foldl_nil, applyTetraEvent,
            Function.update_self, hst, Bool.true_eq_false, ↓reduceIte] at ih ⊢
          split_ifs at ih ⊢
          · rw [ih]
          · rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
              h17, h18, h19, hdp, hds, hbp, hbs⟩
            exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, rfl,
              by simpa using h6, by simpa using h7, by simpa using h8, by simpa using h9,
              by simpa using h10, by simp [h2], by simp [h11, h12, h2], by simpa using h13,
              by simpa using h14, h15, h16, h17, h18, h19, by simpa using hdp, by simpa using hds,
              by simpa using hbp, by simpa using hbs⟩
        · exact hstep_other (by rw [hsu]; simp [hpq]) (by
            rw [equivStates_blockOffset_succ, hblk]; simp [applyTetraEvent, hpq])
      | vote3 q x =>
        rcases hs with ⟨_, hst, _, hsu⟩
        have hblk : equivBlock E k = [.vote3 q x] := by simp [equivBlock, hek]
        by_cases hpq : p = q
        · subst hpq
          unfold BlockInv at ih ⊢
          rw [equivStates_blockOffset_succ, hblk]
          rw [hsu]; simp only [List.foldl_cons, List.foldl_nil, applyTetraEvent,
            Function.update_self, hst, Bool.true_eq_false, ↓reduceIte] at ih ⊢
          split_ifs at ih ⊢
          · rw [ih]
          · rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
              h17, h18, h19, hdp, hds, hbp, hbs⟩
            exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
              by simpa using h5, rfl, by simpa using h7, by simpa using h8, by simpa using h9,
              by simpa using h10, by simpa using h11, by simpa using h12, by simp [h2],
              by simpa using h14, h15, h16, h17, h18, h19, by simpa using hdp, by simpa using hds,
              by simpa using hbp, by simpa using hbs⟩
        · exact hstep_other (by rw [hsu]; simp [hpq]) (by
            rw [equivStates_blockOffset_succ, hblk]; simp [applyTetraEvent, hpq])
      | vote4 q x =>
        rcases hs with ⟨_, hst, _, hsu⟩
        have hblk : equivBlock E k = [.vote4 q x] := by simp [equivBlock, hek]
        by_cases hpq : p = q
        · subst hpq
          unfold BlockInv at ih ⊢
          rw [equivStates_blockOffset_succ, hblk]
          rw [hsu]; simp only [List.foldl_cons, List.foldl_nil, applyTetraEvent,
            Function.update_self, hst, Bool.true_eq_false, ↓reduceIte] at ih ⊢
          split_ifs at ih ⊢
          · rw [ih]
          · rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
              h17, h18, h19, hdp, hds, hbp, hbs⟩
            exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
              by simpa using h5, by simpa using h6, rfl, by simpa using h8, by simpa using h9,
              by simpa using h10, by simpa using h11, by simpa using h12, by simpa using h13,
              by simp [h2], h15, h16, h17, h18, h19, by simpa using hdp, by simpa using hds,
              by simpa using hbp, by simpa using hbs⟩
        · exact hstep_other (by rw [hsu]; simp [hpq]) (by
            rw [equivStates_blockOffset_succ, hblk]; simp [applyTetraEvent, hpq])
      | decide q x =>
        rcases hs with ⟨_, hst, _, hsu⟩
        have hblk : equivBlock E k = [.decide q x] := by simp [equivBlock, hek]
        by_cases hpq : p = q
        · subst hpq
          unfold BlockInv at ih ⊢
          rw [equivStates_blockOffset_succ, hblk]
          rw [hsu]; simp only [List.foldl_cons, List.foldl_nil, applyTetraEvent,
            Function.update_self, hst, Bool.true_eq_false, ↓reduceIte] at ih ⊢
          split_ifs at ih ⊢
          · rw [ih]
          · rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
              h17, h18, h19, hdp, hds, hbp, hbs⟩
            exact ⟨h1, h2, h3, h4, h5, h6, h7, trivial, h9, h10, h11, h12, h13, h14, h15, h16, h17,
              h18, h19, hdp, hds, hbp, hbs⟩
        · exact hstep_other (by rw [hsu]; simp [hpq]) (by
            rw [equivStates_blockOffset_succ, hblk]; simp [applyTetraEvent, hpq])
      | stutter =>
        have hblk : equivBlock E k = [.stutter] := by simp [equivBlock, hek]
        exact hstep_other (by rw [hs]) (by rw [equivStates_blockOffset_succ, hblk]; rfl)

end BlockInvariant

end Papers.arxiv_2606_03754
