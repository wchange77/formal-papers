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

public import Papers.arxiv_2606_03754.EquivCore

/-!
# Trace-Equivalence Step Soundness, Authentication, and Promptness

This module establishes `TetraStep` validity, authenticated channels, and local promptness
(`equiv_prompt_propose`, `equiv_prompt_vote1`, and substep view/vote invariance) for the
block-flattened trace constructed in `EquivCore`, feeding directly into Lemma 5 (`lem:equiv`).
-/

public section

namespace Papers.arxiv_2606_03754

open Cslib.Distributed.AsyncByzantine (Envelope)

section EquivSteps

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
variable {valid : V → Prop} {initLeader : P} {leader : ℕ → P}
variable {f : ℕ} {F : Finset P} {initVal : P → V}

/-! ### Valid steps, channel authentication, and promptness for `equivStates` / `equivEvents` -/

private theorem equiv_index_decomp (E : FastExecution valid initLeader leader f F initVal) (n : ℕ) :
    ∃ k i, i < (equivBlock E k).length ∧
      k = blockOf (equivBlock E) (equivBlock_length_pos E) n ∧
      i = subIdx (equivBlock E) (equivBlock_length_pos E) n ∧
      n = blockOffset (equivBlock E) k + i :=
  ⟨blockOf (equivBlock E) (equivBlock_length_pos E) n,
    subIdx (equivBlock E) (equivBlock_length_pos E) n,
    subIdx_lt (equivBlock_length_pos E) n, rfl, rfl,
    (blockOffset_add_subIdx (equivBlock_length_pos E) n).symm⟩

theorem equivEvents_blockOffset_of_singleton
    (E : FastExecution valid initLeader leader f F initVal)
    {k : ℕ} {ev : TetraEvent P V} (hblk : equivBlock E k = [ev]) :
    equivEvents E (blockOffset (equivBlock E) k) = ev := by
  simpa [hblk] using equivEvents_add E (k := k) (i := 0) (equivBlock_length_pos E k)

private theorem equivBlock_stutter_of_other (E : FastExecution valid initLeader leader f F initVal)
    {k : ℕ} {ev : FastEvent P V} (hek : E.events k = ev)
    (h : match ev with | .unlock _ => False | .tetra _ => False | _ => True) :
    equivBlock E k = [.stutter] := by
  cases ev with
  | unlock _ | tetra _ => exact False.elim h
  | _ => exact equivBlock_of_non_tetra_ne_unlock (by rw [hek]; trivial)

private theorem equivBlock_len1_of_tetra_deliver
    (E : FastExecution valid initLeader leader f F initVal)
    {k : ℕ} {env : Envelope P (TetraMsg V)} (hek : E.events k = .tetra (.deliver env)) :
    (equivBlock E k).length = 1 := by
  rw [equivBlock_of_tetra_deliver hek]
  cases env.body with
  | propose _ | suggest _ => split_ifs <;> rfl
  | _ => rfl

private theorem equivBlock_len1_of_other_tetra
    (E : FastExecution valid initLeader leader f F initVal)
    {k : ℕ} {tev : TetraEvent P V} (hek : E.events k = .tetra tev)
    (h : match tev with | .propose _ _ => False | .vote1 _ _ => False | _ => True) :
    (equivBlock E k).length = 1 := by
  cases tev with
  | newView _ _ => rw [equivBlock_of_tetra_newView hek]; rfl
  | deliver _ => exact equivBlock_len1_of_tetra_deliver E hek
  | propose _ _ => exact False.elim h
  | vote1 _ _ => exact False.elim h
  | vote2 _ _ => rw [equivBlock_of_tetra_vote2 hek]; rfl
  | vote3 _ _ => rw [equivBlock_of_tetra_vote3 hek]; rfl
  | vote4 _ _ => rw [equivBlock_of_tetra_vote4 hek]; rfl
  | decide _ _ => rw [equivBlock_of_tetra_decide hek]; rfl
  | stutter => rw [equivBlock_of_tetra_stutter hek]; rfl

/-- Every flattened step satisfies `TetraStep`. -/
theorem equiv_step_valid (E : FastExecution valid initLeader leader f F initVal) (n : ℕ) :
    TetraStep valid leader f F (equivStates E n) (equivEvents E n) (equivStates E (n + 1)) := by
  obtain ⟨k, i, hi, _, _, hn⟩ := equiv_index_decomp E n
  rw [equivStates_succ]
  have hs := E.step_valid k
  have hev_eq : equivEvents E n = (equivBlock E k)[i]'hi := by
    conv_lhs => rw [hn]; exact equivEvents_add E hi
  cases hek : E.events k with
  | unlock p =>
    rw [hek] at hs; rcases hs with ⟨hpF, _, _⟩
    have hmem : equivEvents E n ∈ equivBlock E k := by rw [hev_eq]; exact List.getElem_mem hi
    rw [equivBlock_of_unlock hek] at hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (hp | hsg) | hst
    · obtain ⟨_, _, _, heq⟩ := mem_syncPropose hp; rw [heq]; exact ⟨hpF, rfl⟩
    · obtain ⟨_, _, _, heq⟩ := mem_syncSuggest hsg; rw [heq]; exact ⟨hpF, rfl⟩
    · rw [hst]; rfl
  | tetra tev =>
    rw [hek] at hs
    cases tev with
    | newView p v =>
      rcases hs with ⟨hpF, hst, hv1, hlt, _⟩
      have hblk := equivBlock_of_tetra_newView hek
      have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
      have hev' : equivEvents E n = .newView p v := by rw [hev_eq]; simp [hi0, hblk]
      rw [hev']
      have hcore := blockInv_core_eq (equiv_blockInv E hpF k) hst
      have hn0 : n = blockOffset (equivBlock E) k := by rw [hn, hi0, Nat.add_zero]
      rw [hn0]; exact ⟨hpF, hv1, by rw [hcore.2.1]; exact hlt, rfl⟩
    | deliver env =>
      rcases hs with ⟨hdF, _, _⟩
      have hmem : equivEvents E n ∈ equivBlock E k := by rw [hev_eq]; exact List.getElem_mem hi
      rw [equivBlock_of_tetra_deliver hek] at hmem
      cases hb : env.body <;> rw [hb] at hmem <;> dsimp only at hmem <;>
        (try split_ifs at hmem) <;> simp only [List.mem_singleton] at hmem <;>
        rw [hmem] <;> first | rfl | exact ⟨hdF, rfl⟩
    | propose p x =>
      rcases hs with ⟨hpF, ⟨hst, _, hpre⟩, _⟩
      have hblk0 := equivBlock_of_tetra_propose hek
      cases hlk : (E.states k p).lock with
      | none =>
        have hblk : equivBlock E k = [.propose p x] := by rw [hblk0, hlk]; rfl
        have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
        have hev' : equivEvents E n = .propose p x := by rw [hev_eq]; simp [hi0, hblk]
        rw [hev']
        have hinv := blockInv_of_unlocked (equiv_blockInv E hpF k) hst hlk
        have hn0 : n = blockOffset (equivBlock E) k := by rw [hn, hi0, Nat.add_zero]
        rw [hn0]; exact ⟨hpF, by rw [hinv]; exact hpre, rfl⟩
      | some l =>
        have hblk : equivBlock E k = syncSuggestView p (E.states k p).tetra ++ [.propose p x] := by
          rw [hblk0, hlk]; rfl
        by_cases hlt_len : i < (syncSuggestView p (E.states k p).tetra).length
        · have hev_mem : equivEvents E n ∈ syncSuggestView p (E.states k p).tetra := by
            rw [hev_eq]; simp [hblk, List.getElem_append_left hlt_len]
          obtain ⟨_, _, _, _, heq⟩ := mem_syncSuggestView hev_mem
          rw [heq]; exact ⟨hpF, rfl⟩
        · have hi_last : i = (syncSuggestView p (E.states k p).tetra).length := by
            rw [hblk, List.length_append, List.length_singleton] at hi; omega
          have hev' : equivEvents E n = .propose p x := by
            rw [hev_eq]; simp [hblk, hi_last]
          rw [hev']
          have hcore := blockInv_core_eq (equiv_blockInv E hpF k) hst
          have hbs := (blockInv_locked_bounds (equiv_blockInv E hpF k) hst hlk).2.2.2
          have htake : (equivBlock E k).take i = syncSuggestView p (E.states k p).tetra := by
            rw [hblk, hi_last, List.take_left]
          have hstate : equivStates E n =
              (syncSuggestView p (E.states k p).tetra).foldl applyTetraEvent
                (equivStates E (blockOffset (equivBlock E) k)) := by
            rw [hn, equivStates_add_foldl E k i (le_of_lt hi), htake]
          have hs_all : ∀ ev ∈ syncSuggestView p (E.states k p).tetra,
              ∃ u m, ev = .deliver ⟨u, p, .suggest m⟩ := fun _ hev ↦
            let ⟨u, m, _, _, heq⟩ := mem_syncSuggestView hev; ⟨u, m, heq⟩
          have hf1 := foldl_deliver_suggest_fields hs_all
            (equivStates E (blockOffset (equivBlock E) k))
          have hlt_s0 : ∀ u m,
              (equivStates E (blockOffset (equivBlock E) k) p).rcvdSuggest u = some m →
              m.view < (E.states k p).tetra.view := by
            intro u m hm
            have := (hbs u m hm).2 (by rw [hcore.2.2.1]; exact hpre.2.2.1)
            rw [hcore.2.1] at this; exact this
          refine ⟨hpF, tetraProposePre_mono_suggest (st₁ := (E.states k p).tetra)
            (by rw [hstate]; exact hf1.1.trans hcore.1)
            (by rw [hstate]; exact hf1.2.1.trans hcore.2.1)
            (by rw [hstate]; exact hf1.2.2.1.trans hcore.2.2.1)
            (fun u m hm hmv ↦ by
              rw [hstate]; exact foldl_syncSuggestView_rcvd hlt_s0 hm hmv) hpre, rfl⟩
    | vote1 p x =>
      rcases hs with ⟨hpF, ⟨hst, _, hpre⟩, _⟩
      have hblk0 := equivBlock_of_tetra_vote1 hek
      cases hlk : (E.states k p).lock with
      | none =>
        have hblk : equivBlock E k = [.vote1 p x] := by rw [hblk0, hlk]; rfl
        have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
        have hev' : equivEvents E n = .vote1 p x := by rw [hev_eq]; simp [hi0, hblk]
        rw [hev']
        have hinv := blockInv_of_unlocked (equiv_blockInv E hpF k) hst hlk
        have hn0 : n = blockOffset (equivBlock E) k := by rw [hn, hi0, Nat.add_zero]
        rw [hn0]; exact ⟨hpF, by rw [hinv]; exact hpre, rfl⟩
      | some l =>
        have hblk : equivBlock E k =
            [.deliver ⟨leader (E.states k p).tetra.view, p,
              .propose ⟨(E.states k p).tetra.view, x⟩⟩, .vote1 p x] := by
          rw [hblk0, hlk]; rfl
        have hi2 : i = 0 ∨ i = 1 := by rw [hblk] at hi; simp at hi; omega
        rcases hi2 with hi0 | hi1
        · have hev' : equivEvents E n =
              .deliver ⟨leader (E.states k p).tetra.view, p,
                .propose ⟨(E.states k p).tetra.view, x⟩⟩ := by
            rw [hev_eq]; simp [hi0, hblk]
          rw [hev']; exact ⟨hpF, rfl⟩
        · have hev' : equivEvents E n = .vote1 p x := by
            rw [hev_eq]; simp [hi1, hblk]
          rw [hev']
          have hcore := blockInv_core_eq (equiv_blockInv E hpF k) hst
          have hbp := (blockInv_locked_bounds (equiv_blockInv E hpF k) hst hlk).2.2.1
          have hst1 : equivStates E n p =
              (equivStates E (blockOffset (equivBlock E) k) p).receiveMsg
                (leader (E.states k p).tetra.view) (.propose ⟨(E.states k p).tetra.view, x⟩) := by
            rw [hn, equivStates_add_foldl E k i (le_of_lt hi), hi1, hblk]; simp
          have hup : updateByView VoteEntry.view
              ((equivStates E (blockOffset (equivBlock E) k) p).rcvdPropose
                (leader (E.states k p).tetra.view))
              ⟨(E.states k p).tetra.view, x⟩ = some ⟨(E.states k p).tetra.view, x⟩ :=
            updateByView_eq_some_of_lt VoteEntry.view fun old hold ↦ by
              have := (hbp _ old hold).2 (by rw [hcore.2.2.2.1]; exact hpre.2.1)
              rw [hcore.2.1] at this; exact this
          refine ⟨hpF, ?_, rfl⟩
          rcases hpre with ⟨hv1, hnotv, hval, _, hprfs, hsafeF⟩
          rw [hst1]
          exact ⟨by simpa [hcore.2.1] using hv1,
            by simpa [hcore.2.2.2.1] using hnotv,
            hval,
            by simp [hcore.2.1, hup],
            by simpa [hcore.2.1, hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hprfs,
            by simpa [hcore.2.1, hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hsafeF⟩
    | vote2 p x =>
      rcases hs with ⟨hpF, hst, hpre, _⟩
      have hblk := equivBlock_of_tetra_vote2 hek
      have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
      have hev' : equivEvents E n = .vote2 p x := by rw [hev_eq]; simp [hi0, hblk]
      rw [hev']
      have hcore := blockInv_core_eq (equiv_blockInv E hpF k) hst
      have hn0 : n = blockOffset (equivBlock E) k := by rw [hn, hi0, Nat.add_zero]
      rw [hn0]
      exact ⟨hpF, by
        rcases hpre with ⟨h1, h2, Q, hQ, hQv⟩
        exact ⟨by rw [hcore.2.1]; exact h1, by rw [hcore.2.2.2.2.1]; exact h2,
          Q, hQ, fun s hs ↦ by
            rw [hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcore.2.1]; exact hQv s hs⟩,
        rfl⟩
    | vote3 p x =>
      rcases hs with ⟨hpF, hst, hpre, _⟩
      have hblk := equivBlock_of_tetra_vote3 hek
      have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
      have hev' : equivEvents E n = .vote3 p x := by rw [hev_eq]; simp [hi0, hblk]
      rw [hev']
      have hcore := blockInv_core_eq (equiv_blockInv E hpF k) hst
      have hn0 : n = blockOffset (equivBlock E) k := by rw [hn, hi0, Nat.add_zero]
      rw [hn0]
      exact ⟨hpF, by
        rcases hpre with ⟨h1, h2, Q, hQ, hQv⟩
        exact ⟨by rw [hcore.2.1]; exact h1, by rw [hcore.2.2.2.2.2.1]; exact h2,
          Q, hQ, fun s hs ↦ by
            rw [hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcore.2.1]; exact hQv s hs⟩,
        rfl⟩
    | vote4 p x =>
      rcases hs with ⟨hpF, hst, hpre, _⟩
      have hblk := equivBlock_of_tetra_vote4 hek
      have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
      have hev' : equivEvents E n = .vote4 p x := by rw [hev_eq]; simp [hi0, hblk]
      rw [hev']
      have hcore := blockInv_core_eq (equiv_blockInv E hpF k) hst
      have hn0 : n = blockOffset (equivBlock E) k := by rw [hn, hi0, Nat.add_zero]
      rw [hn0]
      exact ⟨hpF, by
        rcases hpre with ⟨h1, h2, Q, hQ, hQv⟩
        exact ⟨by rw [hcore.2.1]; exact h1, by rw [hcore.2.2.2.2.2.2.1]; exact h2,
          Q, hQ, fun s hs ↦ by
            rw [hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcore.2.1]; exact hQv s hs⟩,
        rfl⟩
    | decide p x =>
      rcases hs with ⟨hpF, hst, hpre, _⟩
      have hblk := equivBlock_of_tetra_decide hek
      have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
      have hev' : equivEvents E n = .decide p x := by rw [hev_eq]; simp [hi0, hblk]
      rw [hev']
      have hcore := blockInv_core_eq (equiv_blockInv E hpF k) hst
      have hn0 : n = blockOffset (equivBlock E) k := by rw [hn, hi0, Nat.add_zero]
      rw [hn0]
      exact ⟨hpF, by
        rcases hpre with ⟨h1, h2, Q, hQ, hQv⟩
        exact ⟨by rw [hcore.2.1]; exact h1, by rw [hcore.2.2.2.2.2.2.2.1]; exact h2,
          Q, hQ, fun s hs ↦ by
            rw [hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcore.2.1]; exact hQv s hs⟩,
        rfl⟩
    | stutter =>
      have hblk := equivBlock_of_tetra_stutter hek
      have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
      have hev' : equivEvents E n = .stutter := by rw [hev_eq]; simp [hi0, hblk]
      rw [hev']; rfl
  | _ =>
    have hblk := equivBlock_stutter_of_other E hek trivial
    have hi0 : i = 0 := by rw [hblk] at hi; simp at hi; omega
    have hev' : equivEvents E n = .stutter := by rw [hev_eq]; simp [hi0, hblk]
    rw [hev']; rfl

/-- Any TetraBFT message sent in `E` at step `ks` is also sent in `equivEvents E` at an index
inside block `ks` (`< blockOffset (ks + 1)`). -/
theorem equiv_sent_of_fast_sent (E : FastExecution valid initLeader leader f F initVal)
    {ks : ℕ} {env : Envelope P (TetraMsg V)}
    (hsent : FastSentTetraAt leader (E.states ks) (E.events ks) env) :
    ∃ j, blockOffset (equivBlock E) ks ≤ j ∧ j < blockOffset (equivBlock E) (ks + 1) ∧
      TetraSentAt leader (equivStates E j) (equivEvents E j) env := by
  have hs := E.step_valid ks
  cases hek : E.events ks with
  | tetra tev =>
    rw [hek] at hsent hs
    cases tev with
    | newView q v =>
      have hst : (E.states ks q).startedTetra = true := hs.2.1
      have hqF : q ∉ F := hs.1
      have hcore := blockInv_core_eq (equiv_blockInv E hqF ks) hst
      refine ⟨blockOffset (equivBlock E) ks, le_rfl,
        by rw [blockOffset_succ]; exact Nat.lt_add_of_pos_right (equivBlock_length_pos E ks), ?_⟩
      have hev : equivEvents E (blockOffset (equivBlock E) ks) = .newView q v :=
        equivEvents_blockOffset_of_singleton E (equivBlock_of_tetra_newView hek)
      rw [hev, TetraSentAt_newView]
      rw [FastSentTetraAt_tetra, TetraSentAt_newView] at hsent
      simpa [hcore.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.1,
        hcore.2.2.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.2.1,
        hcore.2.2.2.2.2.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hsent
    | propose q x =>
      rcases hs with ⟨hqF, ⟨hst, _, _⟩, _⟩
      have hcore := blockInv_core_eq (equiv_blockInv E hqF ks) hst
      cases hlk : (E.states ks q).lock with
      | none =>
        refine ⟨blockOffset (equivBlock E) ks, le_rfl,
          by rw [blockOffset_succ]; exact Nat.lt_add_of_pos_right (equivBlock_length_pos E ks), ?_⟩
        have hev : equivEvents E (blockOffset (equivBlock E) ks) = .propose q x :=
          equivEvents_blockOffset_of_singleton E (by rw [equivBlock_of_tetra_propose hek, hlk]; rfl)
        rw [hev, TetraSentAt_propose]
        rw [FastSentTetraAt_tetra, TetraSentAt_propose] at hsent
        simpa [hcore.2.1] using hsent
      | some l =>
        have hblk : equivBlock E ks = syncSuggestView q (E.states ks q).tetra ++ [.propose q x] :=
          by rw [equivBlock_of_tetra_propose hek, hlk]; rfl
        let len := (syncSuggestView q (E.states ks q).tetra).length
        have hlt : len < (equivBlock E ks).length := by rw [hblk]; simp [len]
        refine ⟨blockOffset (equivBlock E) ks + len, Nat.le_add_right _ _,
          by rw [blockOffset_succ]; omega, ?_⟩
        have hev : equivEvents E (blockOffset (equivBlock E) ks + len) = .propose q x := by
          rw [equivEvents_add E hlt]; simp [hblk, len]
        have hs_all : ∀ ev ∈ syncSuggestView q (E.states ks q).tetra,
            ∃ u m, ev = .deliver ⟨u, q, .suggest m⟩ := fun _ hev' ↦
          let ⟨u, m, _, _, heq⟩ := mem_syncSuggestView hev'; ⟨u, m, heq⟩
        have hf1 := foldl_deliver_suggest_fields hs_all
          (equivStates E (blockOffset (equivBlock E) ks))
        have hview : (equivStates E (blockOffset (equivBlock E) ks + len) q).view =
            (E.states ks q).tetra.view := by
          rw [equivStates_add_foldl E ks len (le_of_lt hlt), hblk, List.take_left]
          exact hf1.2.1.trans hcore.2.1
        rw [hev, TetraSentAt_propose]
        rw [FastSentTetraAt_tetra, TetraSentAt_propose] at hsent
        simpa [hview] using hsent
    | vote1 q x =>
      rcases hs with ⟨hqF, ⟨hst, _, _⟩, _⟩
      have hcore := blockInv_core_eq (equiv_blockInv E hqF ks) hst
      cases hlk : (E.states ks q).lock with
      | none =>
        refine ⟨blockOffset (equivBlock E) ks, le_rfl,
          by rw [blockOffset_succ]; exact Nat.lt_add_of_pos_right (equivBlock_length_pos E ks), ?_⟩
        have hev : equivEvents E (blockOffset (equivBlock E) ks) = .vote1 q x :=
          equivEvents_blockOffset_of_singleton E (by rw [equivBlock_of_tetra_vote1 hek, hlk]; rfl)
        rw [hev, TetraSentAt_vote1]
        rw [FastSentTetraAt_tetra, TetraSentAt_vote1] at hsent
        simpa [hcore.2.1] using hsent
      | some l =>
        have hblk : equivBlock E ks =
            [.deliver ⟨leader (E.states ks q).tetra.view, q,
              .propose ⟨(E.states ks q).tetra.view, x⟩⟩, .vote1 q x] := by
          rw [equivBlock_of_tetra_vote1 hek, hlk]; rfl
        have hlt : 1 < (equivBlock E ks).length := by rw [hblk]; simp
        refine ⟨blockOffset (equivBlock E) ks + 1, Nat.le_add_right _ _,
          by rw [blockOffset_succ]; omega, ?_⟩
        have hev : equivEvents E (blockOffset (equivBlock E) ks + 1) = .vote1 q x := by
          rw [equivEvents_add E hlt]; simp [hblk]
        have hview : (equivStates E (blockOffset (equivBlock E) ks + 1) q).view =
            (E.states ks q).tetra.view := by
          rw [equivStates_add_foldl E ks 1 (le_of_lt hlt), hblk]; simp [hcore.2.1]
        rw [hev, TetraSentAt_vote1]
        rw [FastSentTetraAt_tetra, TetraSentAt_vote1] at hsent
        simpa [hview] using hsent
    | vote2 q x =>
      rcases hs with ⟨hqF, hst, _, _⟩
      have hcore := blockInv_core_eq (equiv_blockInv E hqF ks) hst
      refine ⟨blockOffset (equivBlock E) ks, le_rfl,
        by rw [blockOffset_succ]; exact Nat.lt_add_of_pos_right (equivBlock_length_pos E ks), ?_⟩
      have hev : equivEvents E (blockOffset (equivBlock E) ks) = .vote2 q x :=
        equivEvents_blockOffset_of_singleton E (equivBlock_of_tetra_vote2 hek)
      rw [hev, TetraSentAt_vote2]
      rw [FastSentTetraAt_tetra, TetraSentAt_vote2] at hsent
      simpa [hcore.2.1] using hsent
    | vote3 q x =>
      rcases hs with ⟨hqF, hst, _, _⟩
      have hcore := blockInv_core_eq (equiv_blockInv E hqF ks) hst
      refine ⟨blockOffset (equivBlock E) ks, le_rfl,
        by rw [blockOffset_succ]; exact Nat.lt_add_of_pos_right (equivBlock_length_pos E ks), ?_⟩
      have hev : equivEvents E (blockOffset (equivBlock E) ks) = .vote3 q x :=
        equivEvents_blockOffset_of_singleton E (equivBlock_of_tetra_vote3 hek)
      rw [hev, TetraSentAt_vote3]
      rw [FastSentTetraAt_tetra, TetraSentAt_vote3] at hsent
      simpa [hcore.2.1] using hsent
    | vote4 q x =>
      rcases hs with ⟨hqF, hst, _, _⟩
      have hcore := blockInv_core_eq (equiv_blockInv E hqF ks) hst
      refine ⟨blockOffset (equivBlock E) ks, le_rfl,
        by rw [blockOffset_succ]; exact Nat.lt_add_of_pos_right (equivBlock_length_pos E ks), ?_⟩
      have hev : equivEvents E (blockOffset (equivBlock E) ks) = .vote4 q x :=
        equivEvents_blockOffset_of_singleton E (equivBlock_of_tetra_vote4 hek)
      rw [hev, TetraSentAt_vote4]
      rw [FastSentTetraAt_tetra, TetraSentAt_vote4] at hsent
      simpa [hcore.2.1] using hsent
    | deliver _ | decide _ _ | stutter => simp at hsent
  | _ => rw [hek] at hsent; cases hsent

/-- Authenticated channels for the flattened execution. -/
theorem equiv_auth_channel (E : FastExecution valid initLeader leader f F initVal)
    (n : ℕ) (env : Envelope P (TetraMsg V))
    (hdel : equivEvents E n = .deliver env) (hsrcF : env.src ∉ F) :
    ∃ j < n, TetraSentAt leader (equivStates E j) (equivEvents E j) env := by
  obtain ⟨k, i, hi, _, _, hn⟩ := equiv_index_decomp E n
  have hmem : TetraEvent.deliver env ∈ equivBlock E k := by
    rw [← hdel, hn, equivEvents_add E hi]; exact List.getElem_mem hi
  have hof_fast : ∀ ks < k, FastSentTetraAt leader (E.states ks) (E.events ks) env →
      ∃ j < n, TetraSentAt leader (equivStates E j) (equivEvents E j) env := by
    intro ks hks hsent
    obtain ⟨j, _, hj_hi, hts⟩ := equiv_sent_of_fast_sent E hsent
    have hlt_n : j < n := by
      have hle : blockOffset (equivBlock E) (ks + 1) ≤ blockOffset (equivBlock E) k :=
        (blockOffset_strictMono (equivBlock_length_pos E)).monotone (by omega)
      omega
    exact ⟨j, hlt_n, hts⟩
  have hs := E.step_valid k
  cases hek : E.events k with
  | unlock p =>
    rw [hek] at hs; rcases hs with ⟨hpF, _, _⟩
    rw [equivBlock_of_unlock hek] at hmem
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hmem
    rcases hmem with hp | hsg
    · obtain ⟨u, e, hc, hde⟩ := mem_syncPropose hp
      cases hde
      obtain ⟨ks, hks, hpr, hvw⟩ := fast_rcvdPropose_auth E hpF hsrcF hc
      exact hof_fast ks hks (by
        rw [hpr, FastSentTetraAt_tetra, TetraSentAt_propose]; exact ⟨rfl, by rw [hvw]⟩)
    · obtain ⟨u, m, hc, hde⟩ := mem_syncSuggest hsg
      cases hde
      obtain ⟨ks, hks, hnv, hld, hmeq⟩ := fast_rcvdSuggest_auth E hpF hsrcF hc
      exact hof_fast ks hks (by
        rw [hnv, FastSentTetraAt_tetra, TetraSentAt_newView]; left
        simp only [Envelope.mk.injEq, TetraMsg.suggest.injEq, true_and]; exact ⟨hld, hmeq⟩)
  | tetra tev =>
    rw [hek] at hs
    cases tev with
    | deliver env' =>
      rw [equivBlock_of_tetra_deliver hek] at hmem
      cases hbod : env'.body <;> simp only [hbod] at hmem <;> (try split_ifs at hmem) <;>
        simp only [List.mem_singleton, reduceCtorEq, TetraEvent.deliver.injEq] at hmem
      all_goals
        subst hmem
        obtain ⟨ks, hks, hsent⟩ := E.auth_tetra k env hek hsrcF
        exact hof_fast ks hks hsent
    | propose p x =>
      rcases hs with ⟨hpF, _, _⟩
      rw [equivBlock_of_tetra_propose hek] at hmem
      split_ifs at hmem
      · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hmem
        obtain ⟨u, m, hc, _, hde⟩ := mem_syncSuggestView hmem
        cases hde
        obtain ⟨ks, hks, hnv, hld, hmeq⟩ := fast_rcvdSuggest_auth E hpF hsrcF hc
        exact hof_fast ks hks (by
          rw [hnv, FastSentTetraAt_tetra, TetraSentAt_newView]; left
          simp only [Envelope.mk.injEq, TetraMsg.suggest.injEq, true_and]; exact ⟨hld, hmeq⟩)
      · simp at hmem
    | vote1 p x =>
      rcases hs with ⟨hpF, ⟨_, _, hpre⟩, _⟩
      rw [equivBlock_of_tetra_vote1 hek] at hmem
      split_ifs at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
          TetraEvent.deliver.injEq] at hmem
        subst hmem
        obtain ⟨ks, hks, hpr, hvw⟩ := fast_rcvdPropose_auth E hpF hsrcF hpre.2.2.2.1
        exact hof_fast ks hks (by
          rw [hpr, FastSentTetraAt_tetra, TetraSentAt_propose]; exact ⟨rfl, by rw [hvw]⟩)
      · simp at hmem
    | newView _ _ => rw [equivBlock_of_tetra_newView hek] at hmem; simp at hmem
    | vote2 _ _ => rw [equivBlock_of_tetra_vote2 hek] at hmem; simp at hmem
    | vote3 _ _ => rw [equivBlock_of_tetra_vote3 hek] at hmem; simp at hmem
    | vote4 _ _ => rw [equivBlock_of_tetra_vote4 hek] at hmem; simp at hmem
    | decide _ _ => rw [equivBlock_of_tetra_decide hek] at hmem; simp at hmem
    | stutter => rw [equivBlock_of_tetra_stutter hek] at hmem; simp at hmem
  | _ => rw [equivBlock_stutter_of_other E hek trivial] at hmem; simp at hmem

/-- Split the end-of-block state at substep `i + 1` via `List.drop`. -/
theorem equivStates_blockOffset_succ_eq_drop
    (E : FastExecution valid initLeader leader f F initVal)
    (k i : ℕ) (hi : i < (equivBlock E k).length) :
    equivStates E (blockOffset (equivBlock E) (k + 1)) =
      ((equivBlock E k).drop (i + 1)).foldl applyTetraEvent
        (equivStates E (blockOffset (equivBlock E) k + i + 1)) := by
  rw [equivStates_blockOffset_succ]
  conv_lhs => rw [← List.take_append_drop (i + 1) (equivBlock E k)]
  rw [List.foldl_append, ← equivStates_add_foldl E k (i + 1) (by omega), ← Nat.add_assoc]

/-- View equality across all substeps inside `equivBlock E k` (only `.newView` changes `view`,
and `.newView` has block length `1`). -/
theorem equivStates_substep_core_eq (E : FastExecution valid initLeader leader f F initVal)
    (k : ℕ) {i : ℕ} (hi : i < (equivBlock E k).length) {p : P} :
    let st := equivStates E (blockOffset (equivBlock E) k + i + 1) p
    let stEnd := equivStates E (blockOffset (equivBlock E) (k + 1)) p
    st.view = stEnd.view ∧ st.sentVote2 = stEnd.sentVote2 ∧ st.sentVote3 = stEnd.sentVote3 ∧
      st.sentVote4 = stEnd.sentVote4 ∧ st.decidedInView = stEnd.decidedInView ∧
      st.rcvdProof = stEnd.rcvdProof ∧ st.rcvdVote1 = stEnd.rcvdVote1 ∧
      st.rcvdVote2 = stEnd.rcvdVote2 ∧ st.rcvdVote3 = stEnd.rcvdVote3 ∧
      st.rcvdVote4 = stEnd.rcvdVote4 := by
  have htail_len : ∀ {L : List (TetraEvent P V)},
      (∀ ev ∈ L, (∃ u e, ev = .deliver ⟨u, p, .propose e⟩) ∨
        (∃ u m, ev = .deliver ⟨u, p, .suggest m⟩) ∨
        (∃ x, ev = .propose p x) ∨ (∃ x, ev = .vote1 p x) ∨ ev = .stutter ∨
        (∀ s, applyTetraEvent s ev p = s p)) →
      ∀ s,
        let a := s p; let b := (L.foldl applyTetraEvent s) p
        a.view = b.view ∧ a.sentVote2 = b.sentVote2 ∧ a.sentVote3 = b.sentVote3 ∧
          a.sentVote4 = b.sentVote4 ∧ a.decidedInView = b.decidedInView ∧
          a.rcvdProof = b.rcvdProof ∧ a.rcvdVote1 = b.rcvdVote1 ∧
          a.rcvdVote2 = b.rcvdVote2 ∧ a.rcvdVote3 = b.rcvdVote3 ∧
          a.rcvdVote4 = b.rcvdVote4 := by
    intro L hL
    induction L with
    | nil => intro s; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons ev tl ih =>
      intro s
      have h1 := ih (fun e he ↦ hL e (List.mem_cons_of_mem _ he)) (applyTetraEvent s ev)
      rcases hL ev (List.mem_cons_self ..) with ⟨u, e, rfl⟩ | ⟨u, m, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ |
        rfl | hother
      · simpa using h1
      · simpa using h1
      · simpa using h1
      · simp only [applyTetraEvent_vote1, Function.update_self] at h1
        exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1,
          (funext (TetraProcState.castVote1_rcvdProof _ _)).symm.trans h1.2.2.2.2.2.1,
          (funext (TetraProcState.castVote1_rcvdVote1 _ _)).symm.trans h1.2.2.2.2.2.2.1,
          (funext (TetraProcState.castVote1_rcvdVote2 _ _)).symm.trans h1.2.2.2.2.2.2.2.1,
          (funext (TetraProcState.castVote1_rcvdVote3 _ _)).symm.trans h1.2.2.2.2.2.2.2.2.1,
          (funext (TetraProcState.castVote1_rcvdVote4 _ _)).symm.trans h1.2.2.2.2.2.2.2.2.2⟩
      · simpa using h1
      · simpa [hother s] using h1
  rw [equivStates_blockOffset_succ_eq_drop E k i hi]
  apply htail_len
  intro ev hev
  have hmem := List.mem_of_mem_drop hev
  -- Note: if `equivBlock E k` has length 1, `drop (i + 1) = []`, so `hmem` is impossible!
  by_cases hlen1 : (equivBlock E k).length = 1
  · have : (equivBlock E k).drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [this] at hev; cases hev
  · cases hek : E.events k with
    | unlock q =>
      rw [equivBlock_of_unlock hek] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      by_cases hpq : p = q
      · subst hpq
        rcases hmem with (hp' | hsg) | rfl
        · obtain ⟨u, e, _, rfl⟩ := mem_syncPropose hp'; exact Or.inl ⟨u, e, rfl⟩
        · obtain ⟨u, m, _, rfl⟩ := mem_syncSuggest hsg; exact Or.inr (Or.inl ⟨u, m, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · right; right; right; right; right; intro s
        rcases hmem with (hp' | hsg) | rfl
        · obtain ⟨_, _, _, rfl⟩ := mem_syncPropose hp'; simp [hpq]
        · obtain ⟨_, _, _, rfl⟩ := mem_syncSuggest hsg; simp [hpq]
        · rfl
    | tetra tev =>
      cases tev with
      | propose q x =>
        rw [equivBlock_of_tetra_propose hek] at hmem hlen1
        split_ifs at hmem hlen1
        · simp only [List.mem_append, List.mem_singleton] at hmem
          by_cases hpq : p = q
          · subst hpq
            rcases hmem with hsg | rfl
            · obtain ⟨u, m, _, _, rfl⟩ := mem_syncSuggestView hsg; exact Or.inr (Or.inl ⟨u, m, rfl⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))
          · right; right; right; right; right; intro s
            rcases hmem with hsg | rfl
            · obtain ⟨_, _, _, _, rfl⟩ := mem_syncSuggestView hsg; simp [hpq]
            · simp [hpq]
        · simp at hlen1
      | vote1 q x =>
        rw [equivBlock_of_tetra_vote1 hek] at hmem hlen1
        split_ifs at hmem hlen1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          by_cases hpq : p = q
          · subst hpq
            rcases hmem with rfl | rfl
            · exact Or.inl ⟨_, _, rfl⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩)))
          · right; right; right; right; right; intro s
            rcases hmem with rfl | rfl <;> simp [hpq]
        · simp at hlen1
      | _ => exact absurd (equivBlock_len1_of_other_tetra E hek trivial) hlen1
    | _ => exact absurd (by rw [equivBlock_stutter_of_other E hek trivial]; rfl) hlen1

/-- Common lift of `E.prompt_vote2..4` and `E.prompt_decide` into the flattened execution. -/
theorem equiv_lift_prompt_view_change (E : FastExecution valid initLeader leader f F initVal)
    {n k k' : ℕ} {p : P} (hp : p ∉ F) (hk : k = blockOf (equivBlock E) (equivBlock_length_pos E) n)
    (hk' : k < k') (ht : E.times k' = E.times k)
    (hv : (E.states k' p).tetra.view ≠ (E.states (k + 1) p).tetra.view)
    (hst1 : (E.states (k + 1) p).startedTetra = true) :
    ∃ n' > n, equivTimes E n' = equivTimes E n ∧
      (equivStates E n' p).view ≠ (equivStates E (n + 1) p).view := by
  let hne := equivBlock_length_pos E
  have hi := subIdx_lt hne n
  have hn : n = blockOffset (equivBlock E) k + subIdx (equivBlock E) hne n := by
    rw [hk]; exact (blockOffset_add_subIdx hne n).symm
  have hsub := equivStates_substep_core_eq E k (hk ▸ hi) (p := p)
  have hcore1 := blockInv_core_eq (equiv_blockInv E hp (k + 1)) hst1
  have hst' : (E.states k' p).startedTetra = true := fast_startedTetra_mono E (by omega) hst1
  have hcore' := blockInv_core_eq (equiv_blockInv E hp k') hst'
  have hn'_gt : n < blockOffset (equivBlock E) k' := by
    have h1 := lt_blockOffset_succ_blockOf hne n
    have h2 : blockOffset (equivBlock E) (k + 1) ≤ blockOffset (equivBlock E) k' :=
      (blockOffset_strictMono hne).monotone (by omega)
    rw [← hk] at h1; omega
  refine ⟨blockOffset (equivBlock E) k', hn'_gt, ?_, ?_⟩
  · have h1 := equivTimes_add E (k := k') (i := 0) (hne k')
    have h2 : equivTimes E n = E.times k := by rw [equivTimes_eq, ← hk]
    simpa [h2, ht] using h1
  · rw [hcore'.2.1]
    have hv1 : (equivStates E (n + 1) p).view = (E.states (k + 1) p).tetra.view := by
      have : n + 1 = blockOffset (equivBlock E) k + subIdx (equivBlock E) hne n + 1 := by omega
      rw [this]; exact hsub.1.trans hcore1.2.1
    rw [hv1]; exact hv

/-- Helper: if `1 ≤ (equivStates E (n + 1) p).view` for `p ∉ F`, then
`(E.states (k + 1) p).startedTetra = true` where `k = blockOf n`. -/
theorem equiv_view_pos_implies_started (E : FastExecution valid initLeader leader f F initVal)
    {n : ℕ} {p : P} (hp : p ∉ F) (hv1 : 1 ≤ (equivStates E (n + 1) p).view) :
    (E.states (blockOf (equivBlock E) (equivBlock_length_pos E) n + 1) p).startedTetra = true := by
  obtain ⟨k, i, hi, hk, _, hn0⟩ := equiv_index_decomp E n
  rw [← hk]
  have hsub := equivStates_substep_core_eq E k hi (p := p)
  rw [show n + 1 = blockOffset (equivBlock E) k + i + 1 by omega] at hv1
  have hv_end : 1 ≤ (equivStates E (blockOffset (equivBlock E) (k + 1)) p).view := by
    rw [← hsub.1]; exact hv1
  by_contra hnot
  have hf : (E.states (k + 1) p).startedTetra = false := by
    cases h : (E.states (k + 1) p).startedTetra with
    | false => rfl
    | true => exact absurd h hnot
  have hinv := blockInv_of_not_started (equiv_blockInv E hp (k + 1)) hf
  rw [hinv] at hv_end; simp at hv_end

private theorem equivStates_substep_eq_tetra_of_unlocked
    (E : FastExecution valid initLeader leader f F initVal)
    {n k i : ℕ} {p : P} (hp : p ∉ F) (hi : i < (equivBlock E k).length)
    (hn : n = blockOffset (equivBlock E) k + i)
    (hst1 : (E.states (k + 1) p).startedTetra = true) (hlk1 : (E.states (k + 1) p).lock = none)
    (hunl : E.events k ≠ .unlock p) :
    equivStates E (n + 1) p = (E.states (k + 1) p).tetra := by
  rw [← blockInv_of_unlocked (equiv_blockInv E hp (k + 1)) hst1 hlk1]
  have hsplit : equivStates E (blockOffset (equivBlock E) (k + 1)) =
      ((equivBlock E k).drop (i + 1)).foldl applyTetraEvent (equivStates E (n + 1)) := by
    rw [show n + 1 = blockOffset (equivBlock E) k + i + 1 by omega]
    exact equivStates_blockOffset_succ_eq_drop E k i hi
  rw [hsplit]
  have hnone_k : (E.states k p).lock = none := by
    rcases fast_lock_step_cases E k p with heq | ⟨_, _, hs'⟩ | ⟨hu, _⟩
    · rw [← heq, hlk1]
    · rw [hs'] at hlk1; cases hlk1
    · exact absurd hu hunl
  symm
  apply foldl_applyTetraEvent_const_of_forall
  intro ev hev s
  have hmem := List.mem_of_mem_drop hev
  by_cases hlen1 : (equivBlock E k).length = 1
  · have : (equivBlock E k).drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [this] at hev; cases hev
  · cases hek : E.events k with
    | unlock q =>
      have hpq : p ≠ q := fun h ↦ hunl (h ▸ hek)
      rw [equivBlock_of_unlock hek] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (hp' | hsg) | rfl
      · obtain ⟨_, _, _, rfl⟩ := mem_syncPropose hp'; simp [hpq]
      · obtain ⟨_, _, _, rfl⟩ := mem_syncSuggest hsg; simp [hpq]
      · rfl
    | tetra tev =>
      cases tev with
      | propose q x' =>
        rw [equivBlock_of_tetra_propose hek] at hmem hlen1
        split_ifs at hmem hlen1 with hq
        · have hpq : p ≠ q := by intro h; subst h; rw [hnone_k] at hq; simp at hq
          simp only [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hsg | rfl
          · obtain ⟨_, _, _, _, rfl⟩ := mem_syncSuggestView hsg; simp [hpq]
          · simp [hpq]
        · simp at hlen1
      | vote1 q x' =>
        rw [equivBlock_of_tetra_vote1 hek] at hmem hlen1
        split_ifs at hmem hlen1 with hq
        · have hpq : p ≠ q := by intro h; subst h; rw [hnone_k] at hq; simp at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> simp [hpq]
        · simp at hlen1
      | _ => exact absurd (equivBlock_len1_of_other_tetra E hek trivial) hlen1
    | _ => exact absurd (by rw [equivBlock_stutter_of_other E hek trivial]; rfl) hlen1

/-- `prompt_propose` for the flattened `TetraExecution` (under `3 * f + 1 ≤ |P|`). -/
theorem equiv_prompt_propose (E : FastExecution valid initLeader leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P)
    (n : ℕ) (p : P) (x : V) (hp : p ∉ F)
    (hpre : TetraProposePre valid leader f p (equivStates E (n + 1) p) x) :
    ∃ n' > n, equivTimes E n' = equivTimes E n ∧
      ((∃ y, equivEvents E n' = .propose p y) ∨
        (equivStates E n' p).view ≠ (equivStates E (n + 1) p).view) := by
  obtain ⟨k, i, hi, hk, _, hn⟩ := equiv_index_decomp E n
  have hne := equivBlock_length_pos E
  have hst1 : (E.states (k + 1) p).startedTetra = true := by
    rw [hk]; exact equiv_view_pos_implies_started E hp hpre.1
  have htimes_n : equivTimes E n = E.times k := by rw [equivTimes_eq, ← hk]
  -- Helper: given `FastProposePre` at `(E.states (k + 1) p)`, lift `E.prompt_propose`.
  have hlift : FastProposePre valid leader f p (E.states (k + 1) p) x →
      ∃ n' > n, equivTimes E n' = equivTimes E n ∧
        ((∃ y, equivEvents E n' = .propose p y) ∨
          (equivStates E n' p).view ≠ (equivStates E (n + 1) p).view) := by
    intro hfpre
    obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_propose k p x hp hfpre
    rcases hact with ⟨y, hy⟩ | hdiff
    · cases hlk' : (E.states k' p).lock with
      | none =>
        have hn'_gt : n < blockOffset (equivBlock E) k' := by
          have h1 : n < blockOffset (equivBlock E) (k + 1) := by
            rw [hk]; exact lt_blockOffset_succ_blockOf hne n
          have h2 : blockOffset (equivBlock E) (k + 1) ≤ blockOffset (equivBlock E) k' :=
            (blockOffset_strictMono hne).monotone (by omega)
          omega
        refine ⟨blockOffset (equivBlock E) k', hn'_gt, ?_,
          Or.inl ⟨y, equivEvents_blockOffset_of_singleton E
            (by rw [equivBlock_of_tetra_propose hy, hlk']; rfl)⟩⟩
        rw [htimes_n, ← hk'_t]; simpa using equivTimes_add E (k := k') (i := 0) (hne k')
      | some l =>
        let len := (syncSuggestView p (E.states k' p).tetra).length
        have hblk' : equivBlock E k' = syncSuggestView p (E.states k' p).tetra ++ [.propose p y] :=
          by rw [equivBlock_of_tetra_propose hy, hlk']; rfl
        have hlt' : len < (equivBlock E k').length := by rw [hblk']; simp [len]
        have hn'_gt : n < blockOffset (equivBlock E) k' + len := by
          have h1 : n < blockOffset (equivBlock E) (k + 1) := by
            rw [hk]; exact lt_blockOffset_succ_blockOf hne n
          have h2 : blockOffset (equivBlock E) (k + 1) ≤ blockOffset (equivBlock E) k' :=
            (blockOffset_strictMono hne).monotone (by omega)
          omega
        refine ⟨blockOffset (equivBlock E) k' + len, hn'_gt, ?_, Or.inl ⟨y, ?_⟩⟩
        · rw [htimes_n, ← hk'_t]; exact equivTimes_add E hlt'
        · rw [equivEvents_add E hlt']; simp [hblk', len]
    · obtain ⟨n', hn', ht', hv'⟩ :=
        equiv_lift_prompt_view_change E hp hk hk'_gt hk'_t hdiff hst1
      exact ⟨n', hn', ht', Or.inr hv'⟩
  -- Case split on whether `(E.states (k + 1) p).lock = none`.
  cases hlk1 : (E.states (k + 1) p).lock with
  | none =>
    -- Either `E.events k = .unlock p` (monotone across syncSuggest) or substep `n + 1` matches end.
    by_cases hunl : E.events k = .unlock p
    · have hs := E.step_valid k; rw [hunl] at hs
      rcases hs with ⟨_, ⟨hstk, l, hlkk, _⟩, hsu⟩
      have hcorek := blockInv_core_eq (equiv_blockInv E hp k) hstk
      have hbs := (blockInv_locked_bounds (equiv_blockInv E hp k) hstk hlkk).2.2.2
      have hblk : equivBlock E k =
          syncPropose p (E.states k p).tetra ++ syncSuggest p (E.states k p).tetra ++ [.stutter] :=
        equivBlock_of_unlock hunl
      -- `syncPropose ++ syncSuggest ++ [.stutter]` preserves `val`, `view`, `proposed` and only
      -- inserts `SUGGEST` entries from `(E.states k p).tetra.rcvdSuggest`.
      have hst_take : ∀ ev ∈ (equivBlock E k).take (i + 1),
          (∃ u e, ev = .deliver ⟨u, p, .propose e⟩) ∨
          (∃ u m, ev = .deliver ⟨u, p, .suggest m⟩ ∧
            (E.states k p).tetra.rcvdSuggest u = some m) ∨ ev = .stutter := by
        intro ev hev
        have hmem := List.mem_of_mem_take hev
        rw [hblk] at hmem; simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with (hp' | hsg) | rfl
        · obtain ⟨u, e, _, rfl⟩ := mem_syncPropose hp'; exact Or.inl ⟨u, e, rfl⟩
        · obtain ⟨u, m, hc, rfl⟩ := mem_syncSuggest hsg; exact Or.inr (Or.inl ⟨u, m, rfl, hc⟩)
        · exact Or.inr (Or.inr rfl)
      have hsub_props :
          (equivStates E (n + 1) p).val = (E.states (k + 1) p).tetra.val ∧
          (equivStates E (n + 1) p).view = (E.states (k + 1) p).tetra.view ∧
          (equivStates E (n + 1) p).proposed = (E.states (k + 1) p).tetra.proposed ∧
          (∀ u m, (equivStates E (n + 1) p).rcvdSuggest u = some m →
            m.view = (equivStates E (n + 1) p).view →
            (E.states (k + 1) p).tetra.rcvdSuggest u = some m) := by
        have hval_k : (E.states (k + 1) p).tetra = (E.states k p).tetra := by rw [hsu]; simp
        rw [hval_k]
        have heq_take : equivStates E (n + 1) =
            ((equivBlock E k).take (i + 1)).foldl applyTetraEvent
              (equivStates E (blockOffset (equivBlock E) k)) := by
          have : n + 1 = blockOffset (equivBlock E) k + (i + 1) := by omega
          rw [this]; exact equivStates_add_foldl E k (i + 1) (by omega)
        have hfold_gen : ∀ (L : List (TetraEvent P V)) (s : P → TetraProcState P V),
            (∀ ev ∈ L, (∃ u e, ev = .deliver ⟨u, p, .propose e⟩) ∨
              (∃ u m, ev = .deliver ⟨u, p, .suggest m⟩ ∧
                (E.states k p).tetra.rcvdSuggest u = some m) ∨ ev = .stutter) →
            (s p).val = (E.states k p).tetra.val →
            (s p).view = (E.states k p).tetra.view →
            (s p).proposed = (E.states k p).tetra.proposed →
            (∀ u m, (s p).rcvdSuggest u = some m → m.view = (E.states k p).tetra.view →
              (E.states k p).tetra.rcvdSuggest u = some m) →
            ((L.foldl applyTetraEvent s) p).val = (E.states k p).tetra.val ∧
            ((L.foldl applyTetraEvent s) p).view = (E.states k p).tetra.view ∧
            ((L.foldl applyTetraEvent s) p).proposed = (E.states k p).tetra.proposed ∧
            (∀ u m, ((L.foldl applyTetraEvent s) p).rcvdSuggest u = some m →
              m.view = (E.states k p).tetra.view →
              (E.states k p).tetra.rcvdSuggest u = some m) := by
          intro L
          induction L with
          | nil => intro s _ hv hvw hpr hs; exact ⟨hv, hvw, hpr, hs⟩
          | cons ev tl ih =>
            intro s hL hv hvw hpr hs'
            rw [List.foldl_cons]
            apply ih _ (fun e he ↦ hL e (List.mem_cons_of_mem _ he))
            · rcases hL ev (List.mem_cons_self ..) with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | rfl <;>
                simpa using hv
            · rcases hL ev (List.mem_cons_self ..) with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | rfl <;>
                simpa using hvw
            · rcases hL ev (List.mem_cons_self ..) with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | rfl <;>
                simpa using hpr
            · intro u m hm hmv
              rcases hL ev (List.mem_cons_self ..) with ⟨u', e', rfl⟩ | ⟨u', m', rfl, hm'⟩ | rfl
              · simp only [applyTetraEvent_deliver, Function.update_self,
                  TetraProcState.receiveMsg_propose] at hm
                exact hs' u m hm hmv
              · simp only [applyTetraEvent_deliver, Function.update_self,
                  TetraProcState.receiveMsg_suggest] at hm
                by_cases hu : u = u'
                · subst hu; simp only [Function.update_self] at hm
                  cases hcur2 : (s p).rcvdSuggest u with
                  | none =>
                    rw [hcur2] at hm; simp only [updateByView_none, Option.some.injEq] at hm
                    subst hm; exact hm'
                  | some old =>
                    rw [hcur2] at hm; simp only [updateByView_some] at hm
                    split_ifs at hm
                    · cases hm; exact hm'
                    · cases hm; exact hs' u m hcur2 hmv
                · simp only [Function.update_of_ne hu] at hm; exact hs' u m hm hmv
              · exact hs' u m hm hmv
        have hfold_prop : ∀ (L : List (TetraEvent P V)) (s : P → TetraProcState P V),
            (∀ ev ∈ L, (∃ u e, ev = .deliver ⟨u, p, .propose e⟩) ∨
              (∃ u m, ev = .deliver ⟨u, p, .suggest m⟩ ∧
                (E.states k p).tetra.rcvdSuggest u = some m) ∨ ev = .stutter) →
            ((L.foldl applyTetraEvent s) p).proposed = (s p).proposed := by
          intro L
          induction L with
          | nil => intro _ _; rfl
          | cons ev tl ih =>
            intro s hL; rw [List.foldl_cons, ih _ (fun e he ↦ hL e (List.mem_cons_of_mem _ he))]
            rcases hL ev (List.mem_cons_self ..) with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | rfl <;> simp
        have hprop_k : (equivStates E (blockOffset (equivBlock E) k) p).proposed = false := by
          have := hfold_prop ((equivBlock E k).take (i + 1))
            (equivStates E (blockOffset (equivBlock E) k)) hst_take
          rw [← heq_take] at this; rw [← this]; exact hpre.2.2.1
        have hres_fold := hfold_gen ((equivBlock E k).take (i + 1))
          (equivStates E (blockOffset (equivBlock E) k)) hst_take hcorek.1 hcorek.2.1 hcorek.2.2.1
          (fun u m hm hmv ↦ by have hlt' := (hbs u m hm).2 hprop_k; omega)
        rw [heq_take]
        exact ⟨hres_fold.1, hres_fold.2.1, hres_fold.2.2.1,
          fun u m hm hmv ↦ hres_fold.2.2.2 u m hm (by rw [← hres_fold.2.1]; exact hmv)⟩
      have hpre1 : TetraProposePre valid leader f p (E.states (k + 1) p).tetra x :=
        tetraProposePre_mono_suggest hsub_props.1.symm hsub_props.2.1.symm hsub_props.2.2.1.symm
          hsub_props.2.2.2 hpre
      exact hlift ⟨hst1, (fun l hl ↦ by rw [hlk1] at hl; cases hl), hpre1⟩
    · have heq_end := equivStates_substep_eq_tetra_of_unlocked E hp hi hn hst1 hlk1 hunl
      rw [heq_end] at hpre
      exact hlift ⟨hst1, (fun l hl ↦ by rw [hlk1] at hl; cases hl), hpre⟩
  | some l =>
    -- `(E.states (k + 1) p).lock = some l`: either strictly before `.propose p _` in `block k`,
    -- or `equivStates (n + 1) p` has `proposed = false` and all `rcvdSuggest` have view `< view`.
    by_cases hpr_k : ∃ y, E.events k = .tetra (.propose p y) ∧ i + 1 < (equivBlock E k).length
    · obtain ⟨y, hy, hlt_i⟩ := hpr_k
      have hlkk : (E.states k p).lock = some l := by
        rcases fast_lock_step_cases E k p with heq | ⟨_, hev, _⟩ | ⟨hev, _⟩
        · rw [← heq, hlk1]
        · rw [hy] at hev; cases hev
        · rw [hy] at hev; cases hev
      have hblk : equivBlock E k = syncSuggestView p (E.states k p).tetra ++ [.propose p y] := by
        rw [equivBlock_of_tetra_propose hy, hlkk]; rfl
      let len := (syncSuggestView p (E.states k p).tetra).length
      have hlt_len : len < (equivBlock E k).length := by rw [hblk]; simp [len]
      have hn'_gt : n < blockOffset (equivBlock E) k + len := by
        rw [hblk, List.length_append, List.length_singleton] at hlt_i; omega
      refine ⟨blockOffset (equivBlock E) k + len, hn'_gt, ?_, Or.inl ⟨y, ?_⟩⟩
      · rw [htimes_n]; exact equivTimes_add E hlt_len
      · rw [equivEvents_add E hlt_len]; simp [hblk, len]
    · exfalso
      have hbs1 := (blockInv_locked_bounds (equiv_blockInv E hp (k + 1)) hst1 hlk1).2.2.2
      have hprops_end :
          (equivStates E (n + 1) p).view =
            (equivStates E (blockOffset (equivBlock E) (k + 1)) p).view ∧
          (equivStates E (n + 1) p).proposed =
            (equivStates E (blockOffset (equivBlock E) (k + 1)) p).proposed ∧
          (equivStates E (n + 1) p).rcvdSuggest =
            (equivStates E (blockOffset (equivBlock E) (k + 1)) p).rcvdSuggest := by
        by_cases hi_end : i + 1 = (equivBlock E k).length
        · have : n + 1 = blockOffset (equivBlock E) (k + 1) := by
            rw [blockOffset_succ]; omega
          rw [this]; exact ⟨rfl, rfl, rfl⟩
        · have hlt_i : i + 1 < (equivBlock E k).length := by omega
          have hsplit : equivStates E (blockOffset (equivBlock E) (k + 1)) =
              ((equivBlock E k).drop (i + 1)).foldl applyTetraEvent (equivStates E (n + 1)) := by
            rw [show n + 1 = blockOffset (equivBlock E) k + i + 1 by omega]
            exact equivStates_blockOffset_succ_eq_drop E k i hi
          rw [hsplit]
          have hall : ∀ ev ∈ (equivBlock E k).drop (i + 1),
              ∀ s, (applyTetraEvent s ev p).view = (s p).view ∧
                (applyTetraEvent s ev p).proposed = (s p).proposed ∧
                (applyTetraEvent s ev p).rcvdSuggest = (s p).rcvdSuggest := by
            intro ev hev s
            have hmem := List.mem_of_mem_drop hev
            have hlen1 : (equivBlock E k).length ≠ 1 := by omega
            cases hek : E.events k with
            | unlock q =>
              have hpq : p ≠ q := by
                intro h; subst h
                have hs := E.step_valid k; rw [hek] at hs
                rw [hs.2.2] at hlk1; simp at hlk1
              rw [equivBlock_of_unlock hek] at hmem
              simp only [List.mem_append, List.mem_singleton] at hmem
              rcases hmem with (hp' | hsg) | rfl
              · obtain ⟨_, _, _, rfl⟩ := mem_syncPropose hp'; simp [hpq]
              · obtain ⟨_, _, _, rfl⟩ := mem_syncSuggest hsg; simp [hpq]
              · exact ⟨rfl, rfl, rfl⟩
            | tetra tev =>
              cases tev with
              | propose q y =>
                have hpq : p ≠ q := by intro h; subst h; exact hpr_k ⟨y, hek, hlt_i⟩
                rw [equivBlock_of_tetra_propose hek] at hmem hlen1
                split_ifs at hmem hlen1
                · simp only [List.mem_append, List.mem_singleton] at hmem
                  rcases hmem with hsg | rfl
                  · obtain ⟨_, _, _, _, rfl⟩ := mem_syncSuggestView hsg; simp [hpq]
                  · simp [hpq]
                · simp at hlen1
              | vote1 q y =>
                rw [equivBlock_of_tetra_vote1 hek] at hmem hlen1
                split_ifs at hmem hlen1
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                  by_cases hpq : p = q
                  · subst hpq; rcases hmem with rfl | rfl
                    · simp
                    · simp only [applyTetraEvent_vote1, Function.update_self]
                      exact ⟨rfl, rfl, funext (TetraProcState.castVote1_rcvdSuggest _ _)⟩
                  · rcases hmem with rfl | rfl <;> simp [hpq]
                · simp at hlen1
              | _ => exact absurd (equivBlock_len1_of_other_tetra E hek trivial) hlen1
            | _ => exact absurd (by rw [equivBlock_stutter_of_other E hek trivial]; rfl) hlen1
          generalize (equivBlock E k).drop (i + 1) = L at hall ⊢
          generalize equivStates E (n + 1) = s0
          induction L generalizing s0 with
          | nil => exact ⟨rfl, rfl, rfl⟩
          | cons ev tl ih =>
            have h1 := hall ev (List.mem_cons_self ..) s0
            have h2 := ih (fun e he ↦ hall e (List.mem_cons_of_mem _ he)) (applyTetraEvent s0 ev)
            rw [List.foldl_cons]
            exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
      obtain ⟨Q, hQ, hQs⟩ := hpre.2.2.2.2.1
      have hQpos : 0 < Q.card := by rw [quorumSize_eq] at hQ; omega
      obtain ⟨s, hsQ⟩ := Finset.card_pos.mp hQpos
      obtain ⟨m, hm, hmv⟩ := hQs s hsQ
      rw [hprops_end.2.2] at hm
      have hlt_m := (hbs1 s m hm).2 (by rw [← hprops_end.2.1]; exact hpre.2.2.1)
      omega

/-- `prompt_vote1` for the flattened `TetraExecution`. -/
theorem equiv_prompt_vote1 (E : FastExecution valid initLeader leader f F initVal)
    (n : ℕ) (p : P) (x : V) (hp : p ∉ F)
    (hpre : TetraVote1Pre valid leader f (equivStates E (n + 1) p) x) :
    ∃ n' > n, equivTimes E n' = equivTimes E n ∧
      ((∃ y, equivEvents E n' = .vote1 p y) ∨
        (equivStates E n' p).view ≠ (equivStates E (n + 1) p).view) := by
  obtain ⟨k, i, hi, hk, _, hn⟩ := equiv_index_decomp E n
  have hne := equivBlock_length_pos E
  have hst1 : (E.states (k + 1) p).startedTetra = true := by
    rw [hk]; exact equiv_view_pos_implies_started E hp hpre.1
  have htimes_n : equivTimes E n = E.times k := by rw [equivTimes_eq, ← hk]
  have hlift : FastVote1Pre valid leader f (E.states (k + 1) p) x →
      ∃ n' > n, equivTimes E n' = equivTimes E n ∧
        ((∃ y, equivEvents E n' = .vote1 p y) ∨
          (equivStates E n' p).view ≠ (equivStates E (n + 1) p).view) := by
    intro hfpre
    obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_vote1 k p x hp hfpre
    rcases hact with ⟨y, hy⟩ | hdiff
    · cases hlk' : (E.states k' p).lock with
      | none =>
        have hn'_gt : n < blockOffset (equivBlock E) k' := by
          have h1 : n < blockOffset (equivBlock E) (k + 1) := by
            rw [hk]; exact lt_blockOffset_succ_blockOf hne n
          have h2 : blockOffset (equivBlock E) (k + 1) ≤ blockOffset (equivBlock E) k' :=
            (blockOffset_strictMono hne).monotone (by omega)
          omega
        refine ⟨blockOffset (equivBlock E) k', hn'_gt, ?_,
          Or.inl ⟨y, equivEvents_blockOffset_of_singleton E
            (by rw [equivBlock_of_tetra_vote1 hy, hlk']; rfl)⟩⟩
        rw [htimes_n, ← hk'_t]; simpa using equivTimes_add E (k := k') (i := 0) (hne k')
      | some l =>
        have hblk' : equivBlock E k' =
            [.deliver ⟨leader (E.states k' p).tetra.view, p,
              .propose ⟨(E.states k' p).tetra.view, y⟩⟩, .vote1 p y] := by
          rw [equivBlock_of_tetra_vote1 hy, hlk']; rfl
        have hlt' : 1 < (equivBlock E k').length := by rw [hblk']; simp
        have hn'_gt : n < blockOffset (equivBlock E) k' + 1 := by
          have h1 : n < blockOffset (equivBlock E) (k + 1) := by
            rw [hk]; exact lt_blockOffset_succ_blockOf hne n
          have h2 : blockOffset (equivBlock E) (k + 1) ≤ blockOffset (equivBlock E) k' :=
            (blockOffset_strictMono hne).monotone (by omega)
          omega
        refine ⟨blockOffset (equivBlock E) k' + 1, hn'_gt, ?_, Or.inl ⟨y, ?_⟩⟩
        · rw [htimes_n, ← hk'_t]; exact equivTimes_add E hlt'
        · rw [equivEvents_add E hlt']; simp [hblk']
    · obtain ⟨n', hn', ht', hv'⟩ :=
        equiv_lift_prompt_view_change E hp hk hk'_gt hk'_t hdiff hst1
      exact ⟨n', hn', ht', Or.inr hv'⟩
  cases hlk1 : (E.states (k + 1) p).lock with
  | none =>
    by_cases hunl : E.events k = .unlock p
    · have hs := E.step_valid k; rw [hunl] at hs
      rcases hs with ⟨_, ⟨hstk, l, hlkk, _⟩, hsu⟩
      have hcorek := blockInv_core_eq (equiv_blockInv E hp k) hstk
      have hbp := (blockInv_locked_bounds (equiv_blockInv E hp k) hstk hlkk).2.2.1
      have hblk : equivBlock E k =
          syncPropose p (E.states k p).tetra ++ syncSuggest p (E.states k p).tetra ++ [.stutter] :=
        equivBlock_of_unlock hunl
      have hval_k : (E.states (k + 1) p).tetra = (E.states k p).tetra := by rw [hsu]; simp
      have hst_take : ∀ ev ∈ (equivBlock E k).take (i + 1),
          (∃ u e, ev = .deliver ⟨u, p, .propose e⟩ ∧
            (E.states k p).tetra.rcvdPropose u = some e) ∨
          (∃ u m, ev = .deliver ⟨u, p, .suggest m⟩) ∨ ev = .stutter := by
        intro ev hev
        have hmem := List.mem_of_mem_take hev
        rw [hblk] at hmem; simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with (hp' | hsg) | rfl
        · obtain ⟨u, e, hc, rfl⟩ := mem_syncPropose hp'; exact Or.inl ⟨u, e, rfl, hc⟩
        · obtain ⟨u, m, _, rfl⟩ := mem_syncSuggest hsg; exact Or.inr (Or.inl ⟨u, m, rfl⟩)
        · exact Or.inr (Or.inr rfl)
      have hfold_v1 : ∀ (L : List (TetraEvent P V)) (s : P → TetraProcState P V),
          (∀ ev ∈ L, (∃ u e, ev = .deliver ⟨u, p, .propose e⟩ ∧
            (E.states k p).tetra.rcvdPropose u = some e) ∨
            (∃ u m, ev = .deliver ⟨u, p, .suggest m⟩) ∨ ev = .stutter) →
          (s p).view = (E.states k p).tetra.view →
          (s p).voted = (E.states k p).tetra.voted →
          (s p).rcvdProof = (E.states k p).tetra.rcvdProof →
          (∀ u e, (s p).rcvdPropose u = some e → e.view = (E.states k p).tetra.view →
            (E.states k p).tetra.rcvdPropose u = some e) →
          ((L.foldl applyTetraEvent s) p).view = (E.states k p).tetra.view ∧
          ((L.foldl applyTetraEvent s) p).voted = (E.states k p).tetra.voted ∧
          ((L.foldl applyTetraEvent s) p).rcvdProof = (E.states k p).tetra.rcvdProof ∧
          (∀ u e, ((L.foldl applyTetraEvent s) p).rcvdPropose u = some e →
            e.view = (E.states k p).tetra.view → (E.states k p).tetra.rcvdPropose u = some e) := by
        intro L
        induction L with
        | nil => intro s _ h1' h2' h3' h4'; exact ⟨h1', h2', h3', h4'⟩
        | cons ev tl ih =>
          intro s hL h1' h2' h3' h4'
          rw [List.foldl_cons]
          apply ih _ (fun e he ↦ hL e (List.mem_cons_of_mem _ he))
          · rcases hL ev (List.mem_cons_self ..) with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ | rfl <;>
              simpa using h1'
          · rcases hL ev (List.mem_cons_self ..) with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ | rfl <;>
              simpa using h2'
          · rcases hL ev (List.mem_cons_self ..) with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ | rfl <;>
              simpa using h3'
          · intro u e he hev
            rcases hL ev (List.mem_cons_self ..) with ⟨u', e', rfl, he'⟩ | ⟨_, _, rfl⟩ | rfl
            · simp only [applyTetraEvent_deliver, Function.update_self,
                TetraProcState.receiveMsg_propose] at he
              by_cases hu : u = u'
              · subst hu; simp only [Function.update_self] at he
                cases hcur : (s p).rcvdPropose u with
                | none => rw [hcur] at he; simp only [updateByView_none, Option.some.injEq] at he
                          subst he; exact he'
                | some old =>
                  rw [hcur] at he; simp only [updateByView_some] at he
                  split_ifs at he
                  · cases he; exact he'
                  · cases he; exact h4' u e hcur hev
              · simp only [Function.update_of_ne hu] at he; exact h4' u e he hev
            · simp only [applyTetraEvent_deliver, Function.update_self,
                TetraProcState.receiveMsg_suggest] at he
              exact h4' u e he hev
            · exact h4' u e he hev
      have hfold_vot : ∀ (L : List (TetraEvent P V)) (s : P → TetraProcState P V),
          (∀ ev ∈ L, (∃ u e, ev = .deliver ⟨u, p, .propose e⟩ ∧
            (E.states k p).tetra.rcvdPropose u = some e) ∨
            (∃ u m, ev = .deliver ⟨u, p, .suggest m⟩) ∨ ev = .stutter) →
          ((L.foldl applyTetraEvent s) p).voted = (s p).voted := by
        intro L
        induction L with
        | nil => intro _ _; rfl
        | cons ev tl ih =>
          intro s hL; rw [List.foldl_cons, ih _ (fun e he ↦ hL e (List.mem_cons_of_mem _ he))]
          rcases hL ev (List.mem_cons_self ..) with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ | rfl <;> simp
      have heq_take : equivStates E (n + 1) =
          ((equivBlock E k).take (i + 1)).foldl applyTetraEvent
            (equivStates E (blockOffset (equivBlock E) k)) := by
        have : n + 1 = blockOffset (equivBlock E) k + (i + 1) := by omega
        rw [this]; exact equivStates_add_foldl E k (i + 1) (by omega)
      have hvot_k : (equivStates E (blockOffset (equivBlock E) k) p).voted = false := by
        have := hfold_vot ((equivBlock E k).take (i + 1))
          (equivStates E (blockOffset (equivBlock E) k)) hst_take
        rw [← heq_take] at this; rw [← this]; exact hpre.2.1
      have hres_f := hfold_v1 ((equivBlock E k).take (i + 1))
        (equivStates E (blockOffset (equivBlock E) k)) hst_take hcorek.2.1 hcorek.2.2.2.1
        hcorek.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun u e he hev ↦ by have := (hbp u e he).2 hvot_k; omega)
      rw [← heq_take] at hres_f
      have hpre1 : TetraVote1Pre valid leader f (E.states (k + 1) p).tetra x := by
        rw [hval_k]
        rcases hpre with ⟨hv1, hnotv, hval, hrcvd, hprfs, hsafeF⟩
        exact ⟨by rw [← hres_f.1]; exact hv1, by rw [← hres_f.2.1]; exact hnotv, hval,
          hres_f.2.2.2 _ _ (by rw [← hres_f.1]; exact hrcvd) rfl,
          by rw [← hres_f.1, ← hres_f.2.2.1]; exact hprfs,
          by rw [← hres_f.1, ← hres_f.2.2.1]; exact hsafeF⟩
      exact hlift ⟨hst1, (fun l hl ↦ by rw [hlk1] at hl; cases hl), hpre1⟩
    · have heq_end := equivStates_substep_eq_tetra_of_unlocked E hp hi hn hst1 hlk1 hunl
      rw [heq_end] at hpre
      exact hlift ⟨hst1, (fun l hl ↦ by rw [hlk1] at hl; cases hl), hpre⟩
  | some l =>
    by_cases hv1_k : ∃ y, E.events k = .tetra (.vote1 p y) ∧ i = 0
    · obtain ⟨y, hy, hi0⟩ := hv1_k
      have hlkk : (E.states k p).lock = some l := by
        rcases fast_lock_step_cases E k p with heq | ⟨_, hev, _⟩ | ⟨hev, _⟩
        · rw [← heq, hlk1]
        · rw [hy] at hev; cases hev
        · rw [hy] at hev; cases hev
      have hblk : equivBlock E k =
          [.deliver ⟨leader (E.states k p).tetra.view, p,
            .propose ⟨(E.states k p).tetra.view, y⟩⟩, .vote1 p y] := by
        rw [equivBlock_of_tetra_vote1 hy, hlkk]; rfl
      have hlt1 : 1 < (equivBlock E k).length := by rw [hblk]; simp
      refine ⟨blockOffset (equivBlock E) k + 1, by omega, ?_, Or.inl ⟨y, ?_⟩⟩
      · rw [htimes_n]; exact equivTimes_add E hlt1
      · rw [equivEvents_add E hlt1]; simp [hblk]
    · exfalso
      have hbp1 := (blockInv_locked_bounds (equiv_blockInv E hp (k + 1)) hst1 hlk1).2.2.1
      have hprops_end :
          (equivStates E (n + 1) p).view =
            (equivStates E (blockOffset (equivBlock E) (k + 1)) p).view ∧
          (equivStates E (n + 1) p).voted =
            (equivStates E (blockOffset (equivBlock E) (k + 1)) p).voted ∧
          (equivStates E (n + 1) p).rcvdPropose =
            (equivStates E (blockOffset (equivBlock E) (k + 1)) p).rcvdPropose := by
        by_cases hi_end : i + 1 = (equivBlock E k).length
        · have : n + 1 = blockOffset (equivBlock E) (k + 1) := by rw [blockOffset_succ]; omega
          rw [this]; exact ⟨rfl, rfl, rfl⟩
        · have hlt_i : i + 1 < (equivBlock E k).length := by omega
          have hsplit : equivStates E (blockOffset (equivBlock E) (k + 1)) =
              ((equivBlock E k).drop (i + 1)).foldl applyTetraEvent (equivStates E (n + 1)) := by
            rw [show n + 1 = blockOffset (equivBlock E) k + i + 1 by omega]
            exact equivStates_blockOffset_succ_eq_drop E k i hi
          rw [hsplit]
          have hall : ∀ ev ∈ (equivBlock E k).drop (i + 1),
              ∀ s, (applyTetraEvent s ev p).view = (s p).view ∧
                (applyTetraEvent s ev p).voted = (s p).voted ∧
                (applyTetraEvent s ev p).rcvdPropose = (s p).rcvdPropose := by
            intro ev hev s
            have hmem := List.mem_of_mem_drop hev
            have hlen1 : (equivBlock E k).length ≠ 1 := by omega
            cases hek : E.events k with
            | unlock q =>
              have hpq : p ≠ q := by
                intro h; subst h; have hs := E.step_valid k; rw [hek] at hs
                rw [hs.2.2] at hlk1; simp at hlk1
              rw [equivBlock_of_unlock hek] at hmem
              simp only [List.mem_append, List.mem_singleton] at hmem
              rcases hmem with (hp' | hsg) | rfl
              · obtain ⟨_, _, _, rfl⟩ := mem_syncPropose hp'; simp [hpq]
              · obtain ⟨_, _, _, rfl⟩ := mem_syncSuggest hsg; simp [hpq]
              · exact ⟨rfl, rfl, rfl⟩
            | tetra tev =>
              cases tev with
              | propose q y =>
                rw [equivBlock_of_tetra_propose hek] at hmem hlen1
                split_ifs at hmem hlen1
                · simp only [List.mem_append, List.mem_singleton] at hmem
                  by_cases hpq : p = q
                  · subst hpq
                    rcases hmem with hsg | rfl
                    · obtain ⟨_, _, _, _, rfl⟩ := mem_syncSuggestView hsg; simp
                    · simp
                  · rcases hmem with hsg | rfl
                    · obtain ⟨_, _, _, _, rfl⟩ := mem_syncSuggestView hsg; simp [hpq]
                    · simp [hpq]
                · simp at hlen1
              | vote1 q y =>
                rw [equivBlock_of_tetra_vote1 hek] at hmem hlen1
                split_ifs at hmem hlen1 with hq
                · have hpq : p ≠ q := by
                    intro h; subst h
                    rw [equivBlock_of_tetra_vote1 hek] at hlt_i
                    simp only [hq, ↓reduceIte] at hlt_i
                    exact hv1_k ⟨y, hek, by simp at hlt_i; omega⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with rfl | rfl <;> simp [hpq]
                · simp at hlen1
              | _ => exact absurd (equivBlock_len1_of_other_tetra E hek trivial) hlen1
            | _ => exact absurd (by rw [equivBlock_stutter_of_other E hek trivial]; rfl) hlen1
          generalize (equivBlock E k).drop (i + 1) = L at hall ⊢
          generalize equivStates E (n + 1) = s0
          induction L generalizing s0 with
          | nil => exact ⟨rfl, rfl, rfl⟩
          | cons ev tl ih =>
            have h1 := hall ev (List.mem_cons_self ..) s0
            have h2 := ih (fun e he ↦ hall e (List.mem_cons_of_mem _ he)) (applyTetraEvent s0 ev)
            rw [List.foldl_cons]
            exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
      have hrcvd := hpre.2.2.2.1
      rw [hprops_end.2.2] at hrcvd
      have hlt_e := (hbp1 _ _ hrcvd).2 (by rw [← hprops_end.2.1]; exact hpre.2.1)
      have hv_eq := hprops_end.1
      dsimp only at hlt_e; omega


end EquivSteps

end Papers.arxiv_2606_03754
