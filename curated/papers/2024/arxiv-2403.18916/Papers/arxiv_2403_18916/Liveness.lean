module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Bora, Pham Duc Minh, Tim A. C.
   Willemse, "Modelling the Raft Distributed Consensus Protocol in mCRL2", arXiv:2403.18916,
   https://arxiv.org/abs/2403.18916, DOI: https://doi.org/10.4204/EPTCS.399.4. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18916.Defs
public import Papers.arxiv_2403_18916.Safety

/-!
# Raft Liveness Properties and Complete Table 1 Verification

This module proves the weak liveness properties and Table 1 verification results of Section 3
(`main.tex:445-588`) of `arXiv:2403.18916`:

## Main results

- `reach_clean_leader`: reusable election execution constructing a clean leader state in term `1`
  from `initState cfg`.
- `leader_reachable` (`main.tex:501-505`): a leader can be elected whenever `2 ≤ N ≤ NetworkSize`
  and `1 ≤ MaxTerm`.
- `two_distinct_leaders_of_two_terms`, `two_distinct_leaders_iff` (`main.tex:507-511`): two
  distinct nodes can be elected leader if and only if `2 ≤ MaxTerm` (for `2 ≤ N ≤ NetworkSize`).
- `alternating_leaders_lfp` (`main.tex:515-520`): the parameterized least fixed point
  `alternatingLeadersFormula` holds for every `MaxTerm` (whenever `2 ≤ N ≤ NetworkSize`).
- `state_machine_safety_liveness` (`main.tex:578-587`): two distinct nodes can commit and expose
  non-empty committed prefixes whenever `2 ≤ N ≤ NetworkSize`, `1 ≤ C`, and `1 ≤ MaxTerm`.
- `table1_all_properties_hold` (`main.tex:445-456`): simultaneous verification of all safety and
  liveness properties across all 8 Table 1 configurations (`table1Configs`).
-/

public section

namespace Papers.arxiv_2403_18916

open Cslib

/-! ## Private Reachability Helpers and Clean-Cluster Election -/

private def Reachable (cfg : RaftConfig) (s₁ s₂ : GlobalState) : Prop :=
  ∃ μs, (raftLTS cfg).MTr s₁ μs s₂

private theorem reachable_refl {cfg : RaftConfig} (s : GlobalState) : Reachable cfg s s :=
  ⟨[], LTS.MTr.refl⟩

private theorem reachable_step {cfg : RaftConfig} {s₁ s₂ : GlobalState} {a : Action}
    (h : RaftStep cfg s₁ a s₂) : Reachable cfg s₁ s₂ :=
  ⟨[a], LTS.MTr.stepL ((raftLTS_tr ..).mpr h) LTS.MTr.refl⟩

private theorem mTr_trans {State Label : Type*} {lts : LTS State Label}
    {s₁ s₂ s₃ : State} {μs₁ μs₂ : List Label}
    (h1 : lts.MTr s₁ μs₁ s₂) (h2 : lts.MTr s₂ μs₂ s₃) :
    lts.MTr s₁ (μs₁ ++ μs₂) s₃ := by
  induction h1 with
  | refl => exact h2
  | stepL htr _ ih => exact LTS.MTr.stepL htr (ih h2)

private theorem reachable_trans {cfg : RaftConfig} {s₁ s₂ s₃ : GlobalState}
    (h1 : Reachable cfg s₁ s₂) (h2 : Reachable cfg s₂ s₃) : Reachable cfg s₁ s₃ := by
  rcases h1 with ⟨μs₁, hm1⟩
  rcases h2 with ⟨μs₂, hm2⟩
  exact ⟨μs₁ ++ μs₂, mTr_trans hm1 hm2⟩

private structure CleanState (cfg : RaftConfig) (t : ℕ) (s : GlobalState) : Prop where
  net : s.network = ∅
  no_reply : ∀ i < cfg.numberOfServers, (s.nodes i).replyToBeSent = none
  not_crashed : ∀ i < cfg.numberOfServers, (s.nodes i).role ≠ .crashed
  term_eq : ∀ i < cfg.numberOfServers, (s.nodes i).currentTerm = t
  empty_log : ∀ i < cfg.numberOfServers, (s.nodes i).log = []
  ci_zero : ∀ i < cfg.numberOfServers, (s.nodes i).commitIndex = 0

private theorem cleanState_init (cfg : RaftConfig) : CleanState cfg 0 (initState cfg) where
  net := by simp
  no_reply _ _ := by simp
  not_crashed _ _ := by simp
  term_eq _ _ := by simp
  empty_log _ _ := by simp
  ci_zero _ _ := by simp

private structure VoteLoopInv (cfg : RaftConfig) (t cand : ℕ) (rem : Finset ℕ)
    (s : GlobalState) : Prop where
  net : s.network = rem.image (fun r => ⟨cand, .requestVoteRequest (t + 1) 0 0, r⟩)
  no_reply : ∀ i < cfg.numberOfServers, (s.nodes i).replyToBeSent = none
  not_crashed : ∀ i < cfg.numberOfServers, (s.nodes i).role ≠ .crashed
  empty_log : ∀ i < cfg.numberOfServers, (s.nodes i).log = []
  ci_zero : ∀ i < cfg.numberOfServers, (s.nodes i).commitIndex = 0
  rem_term : ∀ r ∈ rem, (s.nodes r).currentTerm = t
  done_other : ∀ j < cfg.numberOfServers, j ≠ cand → j ∉ rem →
    (s.nodes j).currentTerm = t + 1 ∧ (s.nodes j).role = .follower
  cand_term : (s.nodes cand).currentTerm = t + 1
  cand_state :
    ((Finset.range cfg.numberOfServers \ rem).card < majority cfg.numberOfServers ∧
      (s.nodes cand).role = .candidate ∧
      (s.nodes cand).voterLog = Finset.range cfg.numberOfServers \ rem) ∨
    (majority cfg.numberOfServers ≤ (Finset.range cfg.numberOfServers \ rem).card ∧
      (s.nodes cand).role = .leader ∧
      (s.nodes cand).nextIndex = (fun _ => 1) ∧
      (s.nodes cand).matchIndex = (fun _ => 0))

private theorem voteLoop_drain {cfg : RaftConfig} {t cand : ℕ}
    (hN : 2 ≤ cfg.numberOfServers) (hK : cfg.numberOfServers ≤ cfg.networkSize)
    (hcand : cand < cfg.numberOfServers) :
    ∀ (rem : Finset ℕ), rem ⊆ Finset.range cfg.numberOfServers \ {cand} →
      ∀ s, VoteLoopInv cfg t cand rem s →
        ∃ s', Reachable cfg s s' ∧ VoteLoopInv cfg t cand ∅ s' ∧
          s'.clientNextID = s.clientNextID := by
  classical
  intro rem
  induction rem using Finset.induction_on with
  | empty =>
    intro _ s hs
    exact ⟨s, reachable_refl s, hs, rfl⟩
  | @insert r rem' hnotMem ih =>
    intro hsub s hs
    have hrMem : r ∈ Finset.range cfg.numberOfServers \ {cand} :=
      hsub (Finset.mem_insert_self r rem')
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hrMem
    obtain ⟨hrLt, hrNe⟩ := hrMem
    have hcandNeR : cand ≠ r := Ne.symm hrNe
    have hsub' : rem' ⊆ Finset.range cfg.numberOfServers \ {cand} :=
      Finset.Subset.trans (Finset.subset_insert r rem') hsub
    let f : ℕ → NetworkPayload := fun x => ⟨cand, .requestVoteRequest (t + 1) 0 0, x⟩
    have hfInj : Function.Injective f := by
      intro x y hxy; exact (NetworkPayload.mk.inj hxy).2.2
    have hfrMem : f r ∈ s.network := by
      rw [hs.net]; exact Finset.mem_image_of_mem f (Finset.mem_insert_self r rem')
    have hfrNotMem : f r ∉ rem'.image f := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro x hx hEq; exact hnotMem (hfInj hEq ▸ hx)
    have herase1 : s.network.erase (f r) = rem'.image f := by
      rw [hs.net, Finset.image_insert, Finset.erase_insert hfrNotMem]
    -- Step 1: r receives RequestVoteRequest from cand
    have hrTerm : (s.nodes r).currentTerm = t := hs.rem_term r (Finset.mem_insert_self r rem')
    have hstep1 := RaftStep.receiveRequestVoteHigher (cfg := cfg) (s := s) (id := r) (msg := f r)
      (t := t + 1) (endIdx := 0) (endTerm := 0)
      hrLt (hs.not_crashed r hrLt) (hs.no_reply r hrLt) hfrMem rfl rfl (by omega)
    set s₁ : GlobalState :=
      { s with
        nodes := Function.update s.nodes r
          (handleRequestVoteHigher r (s.nodes r) cand (t + 1) 0 0)
        network := s.network.erase (f r) }
    have hlogUTD : logUpToDate (s.nodes r).log 0 0 = true := by
      rw [hs.empty_log r hrLt, logUpToDate_eq_true_iff]
      exact Or.inr ⟨lastTerm_nil.symm, le_rfl⟩
    let resp : NetworkPayload := ⟨r, .requestVoteResponse (t + 1) true, cand⟩
    have hnode1 : s₁.nodes r =
        { s.nodes r with
          role := .follower
          currentTerm := t + 1
          votedFor := some cand
          voterLog := ∅
          replyToBeSent := some resp } := by
      simp only [s₁, Function.update_self, handleRequestVoteHigher_eq, hlogUTD, ↓reduceIte, resp]
    have hcard1 : s₁.network.card < cfg.networkSize := by
      have hnet1 : s₁.network = rem'.image f := herase1
      rw [hnet1]
      have hle1 : (rem'.image f).card ≤ rem'.card := Finset.card_image_le
      have hcardSub : (insert r rem').card ≤ (Finset.range cfg.numberOfServers \ {cand}).card :=
        Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotMem,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hcand)),
        Finset.card_range, Finset.card_singleton] at hcardSub
      omega
    -- Step 2: r sends RequestVoteResponse to cand
    have hstep2 := RaftStep.sendReply (cfg := cfg) (s := s₁) (id := r) (msg := resp)
      hrLt (by rw [hnode1]; simp) (by rw [hnode1]) hcard1
    set s₂ : GlobalState :=
      { s₁ with
        nodes := Function.update s₁.nodes r { s₁.nodes r with replyToBeSent := none }
        network := insert resp s₁.network }
    have hrespNotMem : resp ∉ rem'.image f := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro x _ hEq
      have hRpc := (NetworkPayload.mk.inj hEq).2.1
      simp at hRpc
    have herase2 : s₂.network.erase resp = rem'.image f := by
      change (insert resp (s.network.erase (f r))).erase resp = rem'.image f
      rw [herase1, Finset.erase_insert hrespNotMem]
    have hs2Cand : s₂.nodes cand = s.nodes cand := by
      simp only [s₂, s₁, Function.update_of_ne hcandNeR]
    -- Step 3: cand receives RequestVoteResponse from r
    have hstep3 := RaftStep.receiveRequestVoteResponse (cfg := cfg) (s := s₂) (id := cand)
      (msg := resp) (t := t + 1) (granted := true)
      hcand (by rw [hs2Cand]; exact hs.not_crashed cand hcand)
      (by rw [hs2Cand]; exact hs.no_reply cand hcand)
      (Finset.mem_insert_self resp _) rfl rfl (by rw [hs2Cand, hs.cand_term])
    set s₃ : GlobalState :=
      { s₂ with
        nodes := Function.update s₂.nodes cand
          (handleRequestVoteResponse cfg (s₂.nodes cand) r (t + 1) true)
        network := s₂.network.erase resp }
    have hvlEq : insert r (Finset.range cfg.numberOfServers \ insert r rem') =
        Finset.range cfg.numberOfServers \ rem' := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨hx, hnot⟩)
        · exact ⟨hrLt, hnotMem⟩
        · exact ⟨hx, fun h => hnot (Or.inr h)⟩
      · rintro ⟨hx, hnot⟩
        by_cases hxr : x = r
        · exact Or.inl hxr
        · exact Or.inr ⟨hx, fun h => h.elim (fun he => hxr he) hnot⟩
    have hs3CandState :
        ((Finset.range cfg.numberOfServers \ rem').card < majority cfg.numberOfServers ∧
          (s₃.nodes cand).role = .candidate ∧
          (s₃.nodes cand).voterLog = Finset.range cfg.numberOfServers \ rem') ∨
        (majority cfg.numberOfServers ≤ (Finset.range cfg.numberOfServers \ rem').card ∧
          (s₃.nodes cand).role = .leader ∧
          (s₃.nodes cand).nextIndex = (fun _ => 1) ∧
          (s₃.nodes cand).matchIndex = (fun _ => 0)) := by
      simp only [s₃, Function.update_self, hs2Cand, handleRequestVoteResponse_eq, hs.cand_term,
        lt_irrefl, ↓reduceIte]
      rcases hs.cand_state with ⟨_, hrole, hvl⟩ | ⟨hmaj, hrole, hni, hmi⟩
      · simp only [hrole, and_self, ↓reduceIte, hvl, hvlEq, hs.empty_log cand hcand,
          List.length_nil, zero_add]
        by_cases hm : majority cfg.numberOfServers ≤ (Finset.range cfg.numberOfServers \ rem').card
        · right; simp [hm]
        · left; simp [hm]; omega
      · right
        simp only [hrole, reduceCtorEq, false_and, ↓reduceIte]
        have hsubVl : Finset.range cfg.numberOfServers \ insert r rem' ⊆
            Finset.range cfg.numberOfServers \ rem' := by
          intro x hx; simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
          exact ⟨hx.1, fun h => hx.2 (Or.inr h)⟩
        exact ⟨le_trans hmaj (Finset.card_le_card hsubVl), trivial, hni, hmi⟩
    have hs3CandBasic :
        (s₃.nodes cand).replyToBeSent = none ∧
        (s₃.nodes cand).role ≠ .crashed ∧
        (s₃.nodes cand).log = [] ∧
        (s₃.nodes cand).commitIndex = 0 ∧
        (s₃.nodes cand).currentTerm = t + 1 := by
      simp only [s₃, Function.update_self, hs2Cand, handleRequestVoteResponse_eq, hs.cand_term,
        lt_irrefl, ↓reduceIte]
      split_ifs <;>
        simp [hs.no_reply cand hcand, hs.not_crashed cand hcand, hs.empty_log cand hcand,
          hs.ci_zero cand hcand, hs.cand_term]
    have hinv3 : VoteLoopInv cfg t cand rem' s₃ :=
      { net := herase2
        no_reply := fun i hi => by
          by_cases h1 : i = cand
          · subst h1; exact hs3CandBasic.1
          · by_cases h2 : i = r
            · subst h2; simp [s₃, s₂, Function.update_of_ne h1]
            · simp only [s₃, s₂, s₁, Function.update_of_ne h1, Function.update_of_ne h2]
              exact hs.no_reply i hi
        not_crashed := fun i hi => by
          by_cases h1 : i = cand
          · subst h1; exact hs3CandBasic.2.1
          · by_cases h2 : i = r
            · subst h2; simp [s₃, s₂, Function.update_of_ne h1, hnode1]
            · simp only [s₃, s₂, s₁, Function.update_of_ne h1, Function.update_of_ne h2]
              exact hs.not_crashed i hi
        empty_log := fun i hi => by
          by_cases h1 : i = cand
          · subst h1; exact hs3CandBasic.2.2.1
          · by_cases h2 : i = r
            · subst h2; simp [s₃, s₂, Function.update_of_ne h1, hnode1, hs.empty_log i hi]
            · simp only [s₃, s₂, s₁, Function.update_of_ne h1, Function.update_of_ne h2]
              exact hs.empty_log i hi
        ci_zero := fun i hi => by
          by_cases h1 : i = cand
          · subst h1; exact hs3CandBasic.2.2.2.1
          · by_cases h2 : i = r
            · subst h2; simp [s₃, s₂, Function.update_of_ne h1, hnode1, hs.ci_zero i hi]
            · simp only [s₃, s₂, s₁, Function.update_of_ne h1, Function.update_of_ne h2]
              exact hs.ci_zero i hi
        rem_term := fun x hx => by
          have hxMem := hsub' hx
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hxMem
          have hxNeR : x ≠ r := fun h => hnotMem (h ▸ hx)
          simp only [s₃, s₂, s₁, Function.update_of_ne hxMem.2, Function.update_of_ne hxNeR]
          exact hs.rem_term x (Finset.mem_insert_of_mem hx)
        done_other := fun j hj hne hnot' => by
          by_cases h2 : j = r
          · subst h2; simp [s₃, s₂, Function.update_of_ne hne, hnode1]
          · simp only [s₃, s₂, s₁, Function.update_of_ne hne, Function.update_of_ne h2]
            exact hs.done_other j hj hne (by simp [h2, hnot'])
        cand_term := hs3CandBasic.2.2.2.2
        cand_state := hs3CandState }
    obtain ⟨s', hreach', hinv', hcid'⟩ := ih hsub' s₃ hinv3
    exact ⟨s',
      reachable_trans (reachable_step hstep1)
        (reachable_trans (reachable_step hstep2)
          (reachable_trans (reachable_step hstep3) hreach')),
      hinv', hcid'⟩

private theorem elect_leader_from_clean {cfg : RaftConfig} {t cand : ℕ} {s : GlobalState}
    (hN : 2 ≤ cfg.numberOfServers) (hK : cfg.numberOfServers ≤ cfg.networkSize)
    (ht : t < cfg.maxTerm) (hcand : cand < cfg.numberOfServers)
    (hnl : (s.nodes cand).role ≠ .leader) (hclean : CleanState cfg t s) :
    ∃ s', Reachable cfg s s' ∧ CleanState cfg (t + 1) s' ∧
      (s'.nodes cand).role = .leader ∧
      (∀ j < cfg.numberOfServers, j ≠ cand → (s'.nodes j).role = .follower) ∧
      (s'.nodes cand).nextIndex = (fun _ => 1) ∧
      (s'.nodes cand).matchIndex = (fun _ => 0) ∧
      s'.clientNextID = s.clientNextID := by
  classical
  have hstep1 := RaftStep.timeout (cfg := cfg) (s := s) (id := cand)
    hcand (hclean.not_crashed cand hcand) hnl
    (by rw [hclean.term_eq cand hcand]; exact ht)
  set s₁ : GlobalState :=
    { s with
      nodes := Function.update s.nodes cand
        { s.nodes cand with
          role := .candidate
          currentTerm := (s.nodes cand).currentTerm + 1
          votedFor := some cand
          voterLog := {cand}
          replyToBeSent := none } }
  have hstep2 := RaftStep.sendRequestVoteSet (cfg := cfg) (s := s₁) (id := cand)
    hcand (by simp [s₁]) (by simp [s₁])
    (by simp [s₁, hclean.net]; omega)
  set s₂ : GlobalState :=
    { s₁ with
      network := s₁.network ∪ createRequestVoteSet cfg.numberOfServers cand
        (s₁.nodes cand).currentTerm (s₁.nodes cand).log.length (lastTerm (s₁.nodes cand).log)
        (s₁.nodes cand).voterLog }
  have hnet2 : s₂.network = (Finset.range cfg.numberOfServers \ {cand}).image
      (fun r => ⟨cand, .requestVoteRequest (t + 1) 0 0, r⟩) := by
    ext m
    simp only [s₂, s₁, hclean.net, Finset.empty_union, Function.update_self,
      hclean.term_eq cand hcand, hclean.empty_log cand hcand, List.length_nil, lastTerm_nil,
      mem_createRequestVoteSet_iff, Finset.mem_image, Finset.mem_sdiff, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨r, h1, h2, _, h4⟩; exact ⟨r, ⟨h1, h2⟩, h4.symm⟩
    · rintro ⟨r, ⟨h1, h2⟩, h4⟩; exact ⟨r, h1, h2, h2, h4.symm⟩
  have hremEq : Finset.range cfg.numberOfServers \
      (Finset.range cfg.numberOfServers \ {cand}) = {cand} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hnot⟩; by_contra hne; exact hnot ⟨hx, hne⟩
    · rintro rfl; exact ⟨hcand, fun h => h.2 rfl⟩
  have hinv2 : VoteLoopInv cfg t cand (Finset.range cfg.numberOfServers \ {cand}) s₂ :=
    { net := hnet2
      no_reply := fun i hi => by
        by_cases hEq : i = cand
        · subst hEq; simp [s₂, s₁]
        · simp [s₂, s₁, Function.update_of_ne hEq, hclean.no_reply i hi]
      not_crashed := fun i hi => by
        by_cases hEq : i = cand
        · subst hEq; simp [s₂, s₁]
        · simp [s₂, s₁, Function.update_of_ne hEq, hclean.not_crashed i hi]
      empty_log := fun i hi => by
        by_cases hEq : i = cand
        · subst hEq; simp [s₂, s₁, hclean.empty_log i hi]
        · simp [s₂, s₁, Function.update_of_ne hEq, hclean.empty_log i hi]
      ci_zero := fun i hi => by
        by_cases hEq : i = cand
        · subst hEq; simp [s₂, s₁, hclean.ci_zero i hi]
        · simp [s₂, s₁, Function.update_of_ne hEq, hclean.ci_zero i hi]
      rem_term := fun r hr => by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hr
        simp [s₂, s₁, Function.update_of_ne hr.2, hclean.term_eq r hr.1]
      done_other := fun j hj hne hnot => by
        exfalso; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj, by simp [hne]⟩)
      cand_term := by simp [s₂, s₁, hclean.term_eq cand hcand]
      cand_state := Or.inl ⟨by rw [hremEq, Finset.card_singleton, majority_eq]; omega,
        by simp [s₂, s₁], by simp [s₂, s₁, hremEq]⟩ }
  obtain ⟨s', hreach', hinv', hcid'⟩ := voteLoop_drain hN hK hcand _ Finset.Subset.rfl s₂ hinv2
  have hcardAll : majority cfg.numberOfServers ≤ (Finset.range cfg.numberOfServers \ ∅).card := by
    rw [Finset.sdiff_empty, Finset.card_range, majority_eq]; omega
  rcases hinv'.cand_state with ⟨hlt, _, _⟩ | ⟨_, hlead, hni, hmi⟩
  · omega
  · refine ⟨s',
      reachable_trans (reachable_step hstep1) (reachable_trans (reachable_step hstep2) hreach'),
      { net := by simpa using hinv'.net
        no_reply := hinv'.no_reply
        not_crashed := hinv'.not_crashed
        term_eq := fun i hi => by
          by_cases hEq : i = cand
          · subst hEq; exact hinv'.cand_term
          · exact (hinv'.done_other i hi hEq (Finset.notMem_empty i)).1
        empty_log := hinv'.empty_log
        ci_zero := hinv'.ci_zero },
      hlead,
      fun j hj hne => (hinv'.done_other j hj hne (Finset.notMem_empty j)).2,
      hni, hmi, hcid'⟩

/-- From `initState cfg`, node `0` can be elected leader in term `1` with an empty network,
empty logs, zero commit indices, `nextIndex = fun _ => 1`, `matchIndex = fun _ => 0`, and
all other nodes as followers in term `1`. -/
theorem reach_clean_leader (cfg : RaftConfig)
    (hN : 2 ≤ cfg.numberOfServers) (hT : 1 ≤ cfg.maxTerm)
    (hK : cfg.numberOfServers ≤ cfg.networkSize) :
    ∃ s μs, (raftLTS cfg).MTr (initState cfg) μs s ∧
      s.network = ∅ ∧
      s.clientNextID = 1 ∧
      (∀ i < cfg.numberOfServers,
        (s.nodes i).replyToBeSent = none ∧
        (s.nodes i).role ≠ .crashed ∧
        (s.nodes i).currentTerm = 1 ∧
        (s.nodes i).log = [] ∧
        (s.nodes i).commitIndex = 0) ∧
      (s.nodes 0).role = .leader ∧
      (∀ j < cfg.numberOfServers, j ≠ 0 → (s.nodes j).role = .follower) ∧
      (s.nodes 0).nextIndex = (fun _ => 1) ∧
      (s.nodes 0).matchIndex = (fun _ => 0) := by
  obtain ⟨s₁, ⟨μs, hm⟩, hcl, hlead, hfol, hni, hmi, hcid⟩ :=
    elect_leader_from_clean hN hK (by omega : 0 < cfg.maxTerm) (by omega : 0 < cfg.numberOfServers)
      (by simp) (cleanState_init cfg)
  exact ⟨s₁, μs, hm, hcl.net, by simpa using hcid,
    fun i hi => ⟨hcl.no_reply i hi, hcl.not_crashed i hi, hcl.term_eq i hi,
      hcl.empty_log i hi, hcl.ci_zero i hi⟩,
    hlead, hfol, hni, hmi⟩

/-! ## Weak Liveness Properties (`main.tex:499-520`) -/

/-- **Leader Reachability** (`main.tex:501-505`): whenever `2 ≤ numberOfServers ≤ networkSize`
and `1 ≤ maxTerm`, a leader can be elected from the initial state. -/
theorem leader_reachable (cfg : RaftConfig)
    (hN : 2 ≤ cfg.numberOfServers) (hT : 1 ≤ cfg.maxTerm)
    (hK : cfg.numberOfServers ≤ cfg.networkSize) :
    initState cfg ∈ leaderReachableFormula cfg := by
  obtain ⟨s₁, ⟨μs, hm⟩, _, hlead, _, _, _, _⟩ :=
    elect_leader_from_clean hN hK (by omega : 0 < cfg.maxTerm) (by omega : 0 < cfg.numberOfServers)
      (by simp) (cleanState_init cfg)
  rw [mem_leaderReachableFormula_iff]
  exact ⟨μs, s₁, 0, (s₁.nodes 0).currentTerm, s₁, hm,
    (raftLTS_tr ..).mpr (RaftStep.exposeLeader (by omega) hlead)⟩

/-- **Two Distinct Leaders Reachability** (`main.tex:507-511`): whenever
`2 ≤ numberOfServers ≤ networkSize` and `2 ≤ maxTerm`, two distinct nodes can become leader. -/
theorem two_distinct_leaders_of_two_terms (cfg : RaftConfig)
    (hN : 2 ≤ cfg.numberOfServers) (hT : 2 ≤ cfg.maxTerm)
    (hK : cfg.numberOfServers ≤ cfg.networkSize) :
    initState cfg ∈ twoDistinctLeadersFormula cfg := by
  obtain ⟨s₁, ⟨μs₁, hm₁⟩, hcl₁, hlead₁, hfol₁, _, _, _⟩ :=
    elect_leader_from_clean hN hK (by omega : 0 < cfg.maxTerm) (by omega : 0 < cfg.numberOfServers)
      (by simp) (cleanState_init cfg)
  have hnl1 : (s₁.nodes 1).role ≠ .leader := by
    rw [hfol₁ 1 (by omega) (by decide)]; simp
  obtain ⟨s₂, ⟨μs₂, hm₂⟩, _, hlead₂, _, _, _, _⟩ :=
    elect_leader_from_clean hN hK (by omega : 1 < cfg.maxTerm) (by omega : 1 < cfg.numberOfServers)
      hnl1 hcl₁
  rw [mem_twoDistinctLeadersFormula_iff]
  exact ⟨μs₁, s₁, 0, (s₁.nodes 0).currentTerm, s₁, μs₂, s₂, 1, (s₂.nodes 1).currentTerm, s₂,
    hm₁, (raftLTS_tr ..).mpr (RaftStep.exposeLeader (by omega) hlead₁), hm₂, by decide,
    (raftLTS_tr ..).mpr (RaftStep.exposeLeader (by omega) hlead₂)⟩

/-- **Exact Characterization of Two Distinct Leaders** (`main.tex:511`): for any multi-node
cluster with adequate network capacity (`2 ≤ numberOfServers ≤ networkSize`), two distinct
leaders can be elected if and only if `2 ≤ maxTerm`. -/
theorem two_distinct_leaders_iff (cfg : RaftConfig)
    (hN : 2 ≤ cfg.numberOfServers) (hK : cfg.numberOfServers ≤ cfg.networkSize) :
    initState cfg ∈ twoDistinctLeadersFormula cfg ↔ 2 ≤ cfg.maxTerm := by
  constructor
  · intro h
    by_contra hlt
    exact not_two_distinct_leaders_of_maxTerm_le_one cfg (by omega) h
  · intro hT
    exact two_distinct_leaders_of_two_terms cfg hN hT hK

private theorem muParam_alternatingLeaders_of_mTr {cfg : RaftConfig} {p : ℕ × ℕ}
    {s₁ s₂ : GlobalState} {μs : List Action}
    (hm : (raftLTS cfg).MTr s₁ μs s₂) (h₂ : s₂ ∈ muParam (alternatingLeadersOp cfg) p) :
    s₁ ∈ muParam (alternatingLeadersOp cfg) p := by
  induction hm with
  | refl => exact h₂
  | stepL htr _ ih =>
    apply mem_muParam_of_map
    rw [mem_alternatingLeadersOp_iff]
    exact Or.inr (Or.inl (mem_diamondAny_iff.mpr ⟨_, _, htr, ih h₂⟩))

private theorem alternating_leaders_aux {cfg : RaftConfig}
    (hN : 2 ≤ cfg.numberOfServers) (hK : cfg.numberOfServers ≤ cfg.networkSize) :
    ∀ k t id s, cfg.maxTerm - t = k → CleanState cfg t s →
      (∀ j < cfg.numberOfServers, j ≠ id → (s.nodes j).role = .follower) →
      s ∈ muParam (alternatingLeadersOp cfg) (id, t) := by
  intro k
  induction k with
  | zero =>
    intro t id s hk _ _
    apply mem_muParam_of_map
    rw [mem_alternatingLeadersOp_iff]
    exact Or.inl (by omega)
  | succ m ih =>
    intro t id s hk hcl hfol
    let nextId : ℕ := if id = 0 then 1 else 0
    have hne : id ≠ nextId := by
      dsimp only [nextId]; split_ifs <;> omega
    have hnextLt : nextId < cfg.numberOfServers := by
      dsimp only [nextId]; split_ifs <;> omega
    have hnlNext : (s.nodes nextId).role ≠ .leader := by
      rw [hfol nextId hnextLt (Ne.symm hne)]; simp
    obtain ⟨s', ⟨μs, hm⟩, hcl', hlead', hfol', _, _, _⟩ :=
      elect_leader_from_clean hN hK (by omega : t < cfg.maxTerm) hnextLt hnlNext hcl
    have hnextMem : s' ∈ muParam (alternatingLeadersOp cfg) (nextId, t + 1) :=
      ih (t + 1) nextId s' (by omega) hcl' hfol'
    have hs'Mem : s' ∈ muParam (alternatingLeadersOp cfg) (id, t) := by
      apply mem_muParam_of_map
      rw [mem_alternatingLeadersOp_iff]
      exact Or.inr (Or.inr ⟨nextId, (s'.nodes nextId).currentTerm, hne,
        mem_diamondLabel_iff.mpr
          ⟨s', (raftLTS_tr ..).mpr (RaftStep.exposeLeader hnextLt hlead'), hnextMem⟩⟩)
    exact muParam_alternatingLeaders_of_mTr hm hs'Mem

/-- **Alternating Leaders Parameterized Least Fixed Point** (`main.tex:515-520`): for every
multi-node configuration with `2 ≤ numberOfServers ≤ networkSize` and any `maxTerm : ℕ`,
`initState cfg ∈ alternatingLeadersFormula cfg`. -/
theorem alternating_leaders_lfp (cfg : RaftConfig)
    (hN : 2 ≤ cfg.numberOfServers) (hK : cfg.numberOfServers ≤ cfg.networkSize) :
    initState cfg ∈ alternatingLeadersFormula cfg := by
  rw [mem_alternatingLeadersFormula_iff]
  exact alternating_leaders_aux hN hK cfg.maxTerm 0 1 (initState cfg) (by omega)
    (cleanState_init cfg) (fun _ _ _ => by simp)

/-! ## Replication Loop and State Machine Safety Liveness (`main.tex:578-587`) -/

private structure ReplicateLoopInv (cfg : RaftConfig) (e : LogEntry) (rem : Finset ℕ)
    (s : GlobalState) : Prop where
  net : s.network = rem.image (fun r => ⟨0, .appendEntriesRequest 1 0 0 [e] 0, r⟩)
  no_reply : ∀ i < cfg.numberOfServers, (s.nodes i).replyToBeSent = none
  not_crashed : ∀ i < cfg.numberOfServers, (s.nodes i).role ≠ .crashed
  term_one : ∀ i < cfg.numberOfServers, (s.nodes i).currentTerm = 1
  ci_zero : ∀ i < cfg.numberOfServers, (s.nodes i).commitIndex = 0
  lead_role : (s.nodes 0).role = .leader
  lead_log : (s.nodes 0).log = [e]
  rem_log : ∀ r ∈ rem, (s.nodes r).log = []
  done_log : ∀ j < cfg.numberOfServers, j ≠ 0 → j ∉ rem → (s.nodes j).log = [e]
  lead_next : ∀ j < cfg.numberOfServers, j ≠ 0 → j ∉ rem → (s.nodes 0).nextIndex j = 2
  lead_match : ∀ j < cfg.numberOfServers, j ≠ 0 → j ∉ rem → (s.nodes 0).matchIndex j = 1
  lead_next_rem : ∀ r ∈ rem, (s.nodes 0).nextIndex r = 1
  lead_match_rem : ∀ r ∈ rem, (s.nodes 0).matchIndex r = 0
  lead_match_zero : (s.nodes 0).matchIndex 0 = 0

private theorem replicateLoop_drain {cfg : RaftConfig} {e : LogEntry}
    (hN : 2 ≤ cfg.numberOfServers) (hK : cfg.numberOfServers ≤ cfg.networkSize) :
    ∀ (rem : Finset ℕ), rem ⊆ Finset.range cfg.numberOfServers \ {0} →
      ∀ s, ReplicateLoopInv cfg e rem s →
        ∃ s', Reachable cfg s s' ∧ ReplicateLoopInv cfg e ∅ s' := by
  classical
  intro rem
  induction rem using Finset.induction_on with
  | empty =>
    intro _ s hs
    exact ⟨s, reachable_refl s, hs⟩
  | @insert r rem' hnotMem ih =>
    intro hsub s hs
    have hrMem : r ∈ Finset.range cfg.numberOfServers \ {0} :=
      hsub (Finset.mem_insert_self r rem')
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hrMem
    obtain ⟨hrLt, hrNe⟩ := hrMem
    have hzeroNeR : 0 ≠ r := Ne.symm hrNe
    have hsub' : rem' ⊆ Finset.range cfg.numberOfServers \ {0} :=
      Finset.Subset.trans (Finset.subset_insert r rem') hsub
    let f : ℕ → NetworkPayload := fun x => ⟨0, .appendEntriesRequest 1 0 0 [e] 0, x⟩
    have hfInj : Function.Injective f := by
      intro x y hxy; exact (NetworkPayload.mk.inj hxy).2.2
    have hfrMem : f r ∈ s.network := by
      rw [hs.net]; exact Finset.mem_image_of_mem f (Finset.mem_insert_self r rem')
    have hfrNotMem : f r ∉ rem'.image f := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro x hx hEq; exact hnotMem (hfInj hEq ▸ hx)
    have herase1 : s.network.erase (f r) = rem'.image f := by
      rw [hs.net, Finset.image_insert, Finset.erase_insert hfrNotMem]
    -- Step 1: r receives AppendEntriesRequest
    have hstep1 := RaftStep.receiveAppendEntriesRequest (cfg := cfg) (s := s) (id := r)
      (msg := f r) (t := 1) (prevIdx := 0) (prevTerm := 0) (leaderCommit := 0) (entries := [e])
      hrLt (hs.not_crashed r hrLt) (hs.no_reply r hrLt) hfrMem rfl rfl
      (by rw [hs.term_one r hrLt])
    set s₁ : GlobalState :=
      { s with
        nodes := Function.update s.nodes r
          (handleAppendEntriesRequest r (s.nodes r) 0 1 0 0 [e] 0)
        network := s.network.erase (f r) }
    have hlogOk : logOK (s.nodes r).log 0 0 = true := by
      rw [logOK_eq_true_iff]; exact Or.inl rfl
    have hrecLog : reconcileLog (s.nodes r).log 0 [e] = [e] := by
      rw [hs.rem_log r (Finset.mem_insert_self r rem'), reconcileLog_singleton]
      simp
    let resp : NetworkPayload := ⟨r, .appendEntriesResponse 1 true 1, 0⟩
    have hnode1 : s₁.nodes r =
        { s.nodes r with
          role := .follower
          currentTerm := 1
          log := [e]
          commitIndex := 0
          replyToBeSent := some resp } := by
      simp only [s₁, Function.update_self, handleAppendEntriesRequest_eq, hs.term_one r hrLt,
        lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, hlogOk, hrecLog,
        List.length_singleton, zero_add, Nat.zero_min, hs.ci_zero r hrLt, max_self, resp]
    have hcard1 : s₁.network.card < cfg.networkSize := by
      have hnet1 : s₁.network = rem'.image f := herase1
      rw [hnet1]
      have hle1 : (rem'.image f).card ≤ rem'.card := Finset.card_image_le
      have hcardSub : (insert r rem').card ≤ (Finset.range cfg.numberOfServers \ {0}).card :=
        Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotMem,
        Finset.card_sdiff_of_subset
          (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))),
        Finset.card_range, Finset.card_singleton] at hcardSub
      omega
    -- Step 2: r sends AppendEntriesResponse
    have hstep2 := RaftStep.sendReply (cfg := cfg) (s := s₁) (id := r) (msg := resp)
      hrLt (by rw [hnode1]; simp) (by rw [hnode1]) hcard1
    set s₂ : GlobalState :=
      { s₁ with
        nodes := Function.update s₁.nodes r { s₁.nodes r with replyToBeSent := none }
        network := insert resp s₁.network }
    have hrespNotMem : resp ∉ rem'.image f := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro x _ hEq
      have hRpc := (NetworkPayload.mk.inj hEq).2.1
      simp at hRpc
    have herase2 : s₂.network.erase resp = rem'.image f := by
      change (insert resp (s.network.erase (f r))).erase resp = rem'.image f
      rw [herase1, Finset.erase_insert hrespNotMem]
    have hs2Zero : s₂.nodes 0 = s.nodes 0 := by
      simp only [s₂, s₁, Function.update_of_ne hzeroNeR]
    -- Step 3: leader 0 receives AppendEntriesResponse
    have hstep3 := RaftStep.receiveAppendEntriesResponse (cfg := cfg) (s := s₂) (id := 0)
      (msg := resp) (t := 1) (matchIdx := 1) (success := true)
      (by omega) (by rw [hs2Zero]; exact hs.not_crashed 0 (by omega))
      (by rw [hs2Zero]; exact hs.no_reply 0 (by omega))
      (Finset.mem_insert_self resp _) rfl rfl (by rw [hs2Zero, hs.term_one 0 (by omega)])
    set s₃ : GlobalState :=
      { s₂ with
        nodes := Function.update s₂.nodes 0
          (handleAppendEntriesResponse (s₂.nodes 0) r 1 true 1)
        network := s₂.network.erase resp }
    have hnodeZero : s₃.nodes 0 =
        { s.nodes 0 with
          nextIndex := Function.update (s.nodes 0).nextIndex r 2
          matchIndex := Function.update (s.nodes 0).matchIndex r 1 } := by
      simp only [s₃, Function.update_self, hs2Zero, handleAppendEntriesResponse_eq,
        hs.term_one 0 (by omega), lt_irrefl, hs.lead_role, ↓reduceIte,
        hs.lead_next_rem r (Finset.mem_insert_self r rem'),
        hs.lead_match_rem r (Finset.mem_insert_self r rem')]
      rfl
    have hinv3 : ReplicateLoopInv cfg e rem' s₃ :=
      { net := herase2
        no_reply := fun i hi => by
          by_cases h1 : i = 0
          · subst h1; rw [hnodeZero]; exact hs.no_reply 0 (by omega)
          · by_cases h2 : i = r
            · subst h2; simp [s₃, s₂, Function.update_of_ne h1]
            · simp only [s₃, s₂, s₁, Function.update_of_ne h1, Function.update_of_ne h2]
              exact hs.no_reply i hi
        not_crashed := fun i hi => by
          by_cases h1 : i = 0
          · subst h1; rw [hnodeZero]; exact hs.not_crashed 0 (by omega)
          · by_cases h2 : i = r
            · subst h2; simp [s₃, s₂, Function.update_of_ne h1, hnode1]
            · simp only [s₃, s₂, s₁, Function.update_of_ne h1, Function.update_of_ne h2]
              exact hs.not_crashed i hi
        term_one := fun i hi => by
          by_cases h1 : i = 0
          · subst h1; rw [hnodeZero]; exact hs.term_one 0 (by omega)
          · by_cases h2 : i = r
            · subst h2; simp [s₃, s₂, Function.update_of_ne h1, hnode1]
            · simp only [s₃, s₂, s₁, Function.update_of_ne h1, Function.update_of_ne h2]
              exact hs.term_one i hi
        ci_zero := fun i hi => by
          by_cases h1 : i = 0
          · subst h1; rw [hnodeZero]; exact hs.ci_zero 0 (by omega)
          · by_cases h2 : i = r
            · subst h2; simp [s₃, s₂, Function.update_of_ne h1, hnode1]
            · simp only [s₃, s₂, s₁, Function.update_of_ne h1, Function.update_of_ne h2]
              exact hs.ci_zero i hi
        lead_role := by rw [hnodeZero]; exact hs.lead_role
        lead_log := by rw [hnodeZero]; exact hs.lead_log
        rem_log := fun x hx => by
          have hxMem := hsub' hx
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hxMem
          have hxNeR : x ≠ r := fun h => hnotMem (h ▸ hx)
          simp only [s₃, s₂, s₁, Function.update_of_ne hxMem.2, Function.update_of_ne hxNeR]
          exact hs.rem_log x (Finset.mem_insert_of_mem hx)
        done_log := fun j hj hne hnot' => by
          by_cases h2 : j = r
          · subst h2; simp [s₃, s₂, Function.update_of_ne hne, hnode1]
          · simp only [s₃, s₂, s₁, Function.update_of_ne hne, Function.update_of_ne h2]
            exact hs.done_log j hj hne (by simp [h2, hnot'])
        lead_next := fun j hj hne hnot' => by
          rw [hnodeZero]
          by_cases h2 : j = r
          · subst h2; simp
          · simp only [Function.update_of_ne h2]
            exact hs.lead_next j hj hne (by simp [h2, hnot'])
        lead_match := fun j hj hne hnot' => by
          rw [hnodeZero]
          by_cases h2 : j = r
          · subst h2; simp
          · simp only [Function.update_of_ne h2]
            exact hs.lead_match j hj hne (by simp [h2, hnot'])
        lead_next_rem := fun x hx => by
          rw [hnodeZero]
          have hxNeR : x ≠ r := fun h => hnotMem (h ▸ hx)
          simp only [Function.update_of_ne hxNeR]
          exact hs.lead_next_rem x (Finset.mem_insert_of_mem hx)
        lead_match_rem := fun x hx => by
          rw [hnodeZero]
          have hxNeR : x ≠ r := fun h => hnotMem (h ▸ hx)
          simp only [Function.update_of_ne hxNeR]
          exact hs.lead_match_rem x (Finset.mem_insert_of_mem hx)
        lead_match_zero := by
          rw [hnodeZero]
          simp only [Function.update_of_ne hzeroNeR]
          exact hs.lead_match_zero }
    obtain ⟨s', hreach', hinv'⟩ := ih hsub' s₃ hinv3
    exact ⟨s',
      reachable_trans (reachable_step hstep1)
        (reachable_trans (reachable_step hstep2)
          (reachable_trans (reachable_step hstep3) hreach')),
      hinv'⟩

/-- **State Machine Safety Liveness** (`main.tex:578-587`): whenever
`2 ≤ numberOfServers ≤ networkSize`, `1 ≤ numberOfClientRequests`, and `1 ≤ maxTerm`,
the cluster can elect a leader, replicate and commit a client entry, propagate the commit index
to a second server, and expose both committed logs. -/
theorem state_machine_safety_liveness (cfg : RaftConfig)
    (hN : 2 ≤ cfg.numberOfServers) (hC : 1 ≤ cfg.numberOfClientRequests)
    (hT : 1 ≤ cfg.maxTerm) (hK : cfg.numberOfServers ≤ cfg.networkSize) :
    initState cfg ∈ stateMachineSafetyLivenessFormula cfg := by
  classical
  -- Step 1: Elect node 0 in term 1
  obtain ⟨s₁, hreach1, hcl1, hlead1, _, hni1, hmi1, hcid1⟩ :=
    elect_leader_from_clean hN hK (by omega : 0 < cfg.maxTerm) (by omega : 0 < cfg.numberOfServers)
      (by simp) (cleanState_init cfg)
  have hcid1Eq : s₁.clientNextID = 1 := by simpa using hcid1
  -- Step 2: Node 0 accepts client command 1
  have hstepCmd := RaftStep.clientCommand (cfg := cfg) (s := s₁) (id := 0)
    (by omega) hlead1 (hcl1.no_reply 0 (by omega)) (by rw [hcid1Eq]; exact hC)
  let e : LogEntry := ⟨1, 1⟩
  set s₂ : GlobalState :=
    { s₁ with
      clientNextID := s₁.clientNextID + 1
      nodes := Function.update s₁.nodes 0
        { s₁.nodes 0 with
          log := (s₁.nodes 0).log ++ [⟨(s₁.nodes 0).currentTerm, s₁.clientNextID⟩] } }
  have hs2Log0 : (s₂.nodes 0).log = [e] := by
    simp [s₂, hcl1.empty_log 0 (by omega), hcl1.term_eq 0 (by omega), hcid1Eq, e]
  -- Step 3: Node 0 broadcasts AppendEntriesRequest([e])
  have hstepAE1 := RaftStep.sendAppendEntriesSet (cfg := cfg) (s := s₂) (id := 0)
    (by omega) (by simp [s₂, hlead1]) (by simp [s₂, hcl1.no_reply 0 (by omega)])
    (by simp [s₂, hcl1.net]; omega)
  set s₃ : GlobalState :=
    { s₂ with
      network := s₂.network ∪ createAppendEntriesSet cfg.numberOfServers 0
        (s₂.nodes 0).nextIndex (s₂.nodes 0).currentTerm (s₂.nodes 0).log
        (s₂.nodes 0).commitIndex }
  have hnet3 : s₃.network = (Finset.range cfg.numberOfServers \ {0}).image
      (fun r => ⟨0, .appendEntriesRequest 1 0 0 [e] 0, r⟩) := by
    ext m
    have hslice1 : slice [e] 0 1 = [e] := slice_singleton_of_lt (log := [e]) (k := 0) (by simp)
    simp only [s₃, s₂, hcl1.net, Finset.empty_union, Function.update_self, hni1,
      hcl1.term_eq 0 (by omega), hcl1.empty_log 0 (by omega), hcid1Eq, List.nil_append,
      hcl1.ci_zero 0 (by omega), mem_createAppendEntriesSet_iff, createAppendEntriesMsg_eq,
      Finset.mem_image, Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton,
      Nat.sub_self, lt_irrefl, ↓reduceIte, List.length_singleton, min_self, Nat.min_zero]
    change (∃ r, r < cfg.numberOfServers ∧ r ≠ 0 ∧
        m = ⟨0, .appendEntriesRequest 1 0 0 (slice [e] 0 1) 0, r⟩) ↔ _
    rw [hslice1]
    constructor
    · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, ⟨h1, h2⟩, h3.symm⟩
    · rintro ⟨r, ⟨h1, h2⟩, h3⟩; exact ⟨r, h1, h2, h3.symm⟩
  have hinv3 : ReplicateLoopInv cfg e (Finset.range cfg.numberOfServers \ {0}) s₃ :=
    { net := hnet3
      no_reply := fun i hi => by
        by_cases h0 : i = 0
        · subst h0; simp [s₃, s₂, hcl1.no_reply 0 hi]
        · simp [s₃, s₂, Function.update_of_ne h0, hcl1.no_reply i hi]
      not_crashed := fun i hi => by
        by_cases h0 : i = 0
        · subst h0; simp [s₃, s₂, hcl1.not_crashed 0 hi]
        · simp [s₃, s₂, Function.update_of_ne h0, hcl1.not_crashed i hi]
      term_one := fun i hi => by
        by_cases h0 : i = 0
        · subst h0; simp [s₃, s₂, hcl1.term_eq 0 hi]
        · simp [s₃, s₂, Function.update_of_ne h0, hcl1.term_eq i hi]
      ci_zero := fun i hi => by
        by_cases h0 : i = 0
        · subst h0; simp [s₃, s₂, hcl1.ci_zero 0 hi]
        · simp [s₃, s₂, Function.update_of_ne h0, hcl1.ci_zero i hi]
      lead_role := by simp [s₃, s₂, hlead1]
      lead_log := hs2Log0
      rem_log := fun r hr => by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hr
        simp [s₃, s₂, Function.update_of_ne hr.2, hcl1.empty_log r hr.1]
      done_log := fun j hj hne hnot => by
        exfalso; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj, by simp [hne]⟩)
      lead_next := fun j hj hne hnot => by
        exfalso; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj, by simp [hne]⟩)
      lead_match := fun j hj hne hnot => by
        exfalso; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj, by simp [hne]⟩)
      lead_next_rem := fun r _ => by simp [s₃, s₂, hni1]
      lead_match_rem := fun r _ => by simp [s₃, s₂, hmi1]
      lead_match_zero := by simp [s₃, s₂, hmi1] }
  -- Step 4: Drain AppendEntriesRequest/Response across all followers
  obtain ⟨s₄, hreach4, hinv4⟩ := replicateLoop_drain hN hK _ Finset.Subset.rfl s₃ hinv3
  -- Step 5: Node 0 advances commitIndex to 1
  have hagree : findNoOfServersAgree cfg.numberOfServers 1 (s₄.nodes 0).matchIndex =
      cfg.numberOfServers := by
    rw [findNoOfServersAgree_eq]
    have hfilt : (Finset.range cfg.numberOfServers).filter
        (fun j => 1 ≤ (s₄.nodes 0).matchIndex j) =
        Finset.range cfg.numberOfServers \ {0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hge⟩
        refine ⟨hj, ?_⟩
        intro h0; subst h0; rw [hinv4.lead_match_zero] at hge; omega
      · rintro ⟨hj, hne⟩
        exact ⟨hj, by rw [hinv4.lead_match j hj hne (Finset.notMem_empty j)]⟩
    rw [hfilt, Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))),
      Finset.card_range, Finset.card_singleton]
    omega
  have hmaxIdx : findMaxAgreeIndex cfg.numberOfServers (s₄.nodes 0).log.length
      (s₄.nodes 0).matchIndex = 1 := by
    rw [hinv4.lead_log, List.length_singleton, findMaxAgreeIndex_succ, hagree]
    have hmaj : ¬ cfg.numberOfServers < majority cfg.numberOfServers := by
      rw [majority_eq]; omega
    simp [hmaj]
  have hokCI : isAdvanceCommitIndexOk (s₄.nodes 0).log (s₄.nodes 0).commitIndex
      (findMaxAgreeIndex cfg.numberOfServers (s₄.nodes 0).log.length (s₄.nodes 0).matchIndex)
      (s₄.nodes 0).currentTerm := by
    rw [isAdvanceCommitIndexOk_iff, hmaxIdx, hinv4.ci_zero 0 (by omega), hinv4.lead_log,
      hinv4.term_one 0 (by omega)]
    exact ⟨by omega, by simp, by rw [getTerm_of_pos_le (by omega) (by simp)]; rfl⟩
  have hstepCI := RaftStep.advanceCommitIndex (cfg := cfg) (s := s₄) (id := 0)
    (by omega) hinv4.lead_role (hinv4.no_reply 0 (by omega)) hokCI
  set s₅ : GlobalState :=
    { s₄ with
      nodes := Function.update s₄.nodes 0
        { s₄.nodes 0 with
          commitIndex := findMaxAgreeIndex cfg.numberOfServers (s₄.nodes 0).log.length
            (s₄.nodes 0).matchIndex } }
  have hs5CI0 : (s₅.nodes 0).commitIndex = 1 := by simp [s₅, hmaxIdx]
  -- Step 6: Node 0 sends heartbeat with leaderCommit = 1
  have hstepAE2 := RaftStep.sendAppendEntriesSet (cfg := cfg) (s := s₅) (id := 0)
    (by omega) (by simp [s₅, hinv4.lead_role]) (by simp [s₅, hinv4.no_reply 0 (by omega)])
    (by simp [s₅, hinv4.net]; omega)
  set s₆ : GlobalState :=
    { s₅ with
      network := s₅.network ∪ createAppendEntriesSet cfg.numberOfServers 0
        (s₅.nodes 0).nextIndex (s₅.nodes 0).currentTerm (s₅.nodes 0).log
        (s₅.nodes 0).commitIndex }
  let hb1 : NetworkPayload := ⟨0, .appendEntriesRequest 1 1 1 [] 1, 1⟩
  have hhb1Mem : hb1 ∈ s₆.network := by
    simp only [s₆, Finset.mem_union, mem_createAppendEntriesSet_iff]
    right
    refine ⟨1, by omega, by decide, ?_⟩
    rw [createAppendEntriesMsg_eq, hs5CI0]
    simp only [s₅, Function.update_self,
      hinv4.lead_next 1 (by omega) (by decide) (Finset.notMem_empty 1),
      hinv4.term_one 0 (by omega), hinv4.lead_log]
    have hgt1 : getTerm [e] 1 = 1 := by
      rw [getTerm_of_pos_le (by omega) (by simp)]; rfl
    have hnil : slice [e] 1 1 = [] := slice_eq_nil_of_le le_rfl
    simp [hgt1, hnil, hb1]
  -- Step 7: Node 1 receives heartbeat and advances its commitIndex to 1
  have hstepRecv1 := RaftStep.receiveAppendEntriesRequest (cfg := cfg) (s := s₆) (id := 1)
    (msg := hb1) (t := 1) (prevIdx := 1) (prevTerm := 1) (leaderCommit := 1) (entries := [])
    (by omega) (by simp [s₆, s₅, hinv4.not_crashed 1 (by omega)])
    (by simp [s₆, s₅, hinv4.no_reply 1 (by omega)]) hhb1Mem rfl rfl
    (by simp [s₆, s₅, hinv4.term_one 1 (by omega)])
  set s₇ : GlobalState :=
    { s₆ with
      nodes := Function.update s₆.nodes 1
        (handleAppendEntriesRequest 1 (s₆.nodes 1) 0 1 1 1 [] 1)
      network := s₆.network.erase hb1 }
  have hs7CI1 : (s₇.nodes 1).commitIndex = 1 := by
    have hlog1 : (s₆.nodes 1).log = [e] := by
      simp [s₆, s₅, hinv4.done_log 1 (by omega) (by decide) (Finset.notMem_empty 1)]
    have hok1 : logOK (s₆.nodes 1).log 1 1 = true := by
      rw [logOK_eq_true_iff, hlog1]
      right
      refine ⟨by simp, ?_⟩
      rw [getTerm_of_pos_le (by omega) (by simp)]; rfl
    simp only [s₇, Function.update_self, handleAppendEntriesRequest_eq, hok1, ↓reduceIte,
      List.length_nil, add_zero, min_self]
    simp [s₆, s₅, hinv4.ci_zero 1 (by omega)]
  have hs7NC1 : (s₇.nodes 1).role ≠ .crashed := by
    simp [s₇, handleAppendEntriesRequest_eq]
  -- Assemble the stateMachineSafetyLivenessFormula witness
  have hreach5 : Reachable cfg (initState cfg) s₅ :=
    reachable_trans hreach1
      (reachable_trans (reachable_step hstepCmd)
        (reachable_trans (reachable_step hstepAE1)
          (reachable_trans hreach4 (reachable_step hstepCI))))
  have hreach57 : Reachable cfg s₅ s₇ :=
    reachable_trans (reachable_step hstepAE2) (reachable_step hstepRecv1)
  rcases hreach5 with ⟨μs₁, hm₁⟩
  rcases hreach57 with ⟨μs₂, hm₂⟩
  rw [mem_stateMachineSafetyLivenessFormula_iff]
  exact ⟨μs₁, s₅, 0, (s₅.nodes 0).currentTerm, (s₅.nodes 0).commitIndex, (s₅.nodes 0).log, s₅,
    μs₂, s₇, 1, (s₇.nodes 1).currentTerm, (s₇.nodes 1).commitIndex, (s₇.nodes 1).log, s₇,
    hm₁, by omega,
    (raftLTS_tr ..).mpr
      (RaftStep.exposeLog (by omega) (by simp [s₅, hinv4.not_crashed 0 (by omega)])),
    hm₂, by decide, by omega,
    (raftLTS_tr ..).mpr (RaftStep.exposeLog (by omega) hs7NC1)⟩

/-! ## Table 1 Summary Verification (`main.tex:445-456`) -/

/-- **Table 1 Complete Verification** (`main.tex:445-456`): every configuration in `table1Configs`
satisfies Election Safety, full and literal Log Matching, 1-indexed Leader Completeness, full
and literal State Machine Safety, Leader Reachability, Alternating Leaders LFP, State Machine
Safety Liveness, and Two Distinct Leaders iff `2 ≤ maxTerm`. -/
theorem table1_all_properties_hold :
    ∀ cfg ∈ table1Configs,
      initState cfg ∈ electionSafetyFormula cfg ∧
      initState cfg ∈ logMatchingFullFormula cfg ∧
      initState cfg ∈ logMatchingFormula cfg ∧
      initState cfg ∈ leaderCompletenessFormula cfg ∧
      initState cfg ∈ stateMachineSafetyFullFormula cfg ∧
      initState cfg ∈ stateMachineSafetyFormula cfg ∧
      initState cfg ∈ leaderReachableFormula cfg ∧
      initState cfg ∈ alternatingLeadersFormula cfg ∧
      initState cfg ∈ stateMachineSafetyLivenessFormula cfg ∧
      (initState cfg ∈ twoDistinctLeadersFormula cfg ↔ 2 ≤ cfg.maxTerm) := by
  intro cfg hcfg
  obtain ⟨hN, hC, hT, hK⟩ := table1Configs_params cfg hcfg
  refine ⟨election_safety cfg, log_matching_full cfg, log_matching cfg, leader_completeness cfg,
    state_machine_safety_full cfg, state_machine_safety cfg,
    leader_reachable cfg (by omega) hT (by omega),
    alternating_leaders_lfp cfg (by omega) (by omega),
    state_machine_safety_liveness cfg (by omega) hC hT (by omega),
    two_distinct_leaders_iff cfg (by omega) (by omega)⟩

end Papers.arxiv_2403_18916
