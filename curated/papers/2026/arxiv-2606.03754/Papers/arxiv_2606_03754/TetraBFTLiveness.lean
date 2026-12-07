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

public import Papers.arxiv_2606_03754.TetraBFTSafety
import Mathlib.Tactic.Linarith

/-!
# Original TetraBFT Partially Synchronous Liveness

This module proves Liveness for original TetraBFT (§3, Figures 1–2, black code) under partial
synchrony and the `6δ`-overlap view synchronizer (`TetraPartialSync`), unconditionally under
standard Lean axioms. This supplies the upstream TetraBFT liveness theorem invoked by Lemma 7
(`prop:live_tetra`) and Theorem 1 (`thm:liveness`) of `arXiv:2606.03754`.

## Main results

* `tetra_safeValFollower_of_safeValLeader`: if a correct leader's proposal `x` satisfies
  `safeValLeader` in view `v`, then `safeValFollower` holds for `x` at every correct follower
  receiving `PROOF(v, ...)` messages from all correct processes.
* `tetra_liveness`: under `3 * f + 1 ≤ |P|`, `|F| ≤ f`, valid inputs, round-robin leader
  rotation, and `TetraPartialSync`, every correct process eventually decides.
-/

public section

namespace Papers.arxiv_2606_03754

open Cslib.Distributed.AsyncByzantine (Envelope)

section TetraLiveness

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
variable {valid : V → Prop} {leader : ℕ → P} {f : ℕ} {F : Finset P} {initVal : P → V}

/-- Bridge lemma (TetraBFT liveness core): if a correct leader `p₀` satisfies `safeValLeader` for
`x` in view `v`, then at any correct follower `q` that has received `PROOF(v, ...)` from all
correct processes `univ \ F`, `safeValFollower` holds for `x` in view `v`. -/
theorem tetra_safeValFollower_of_safeValLeader (E : TetraExecution valid leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {p₀ q : P} (hp₀ : p₀ ∉ F) (hq : q ∉ F) {kp kq v : ℕ} {x : V}
    (hleader : safeValLeader f v (E.states kp p₀).rcvdSuggest x)
    (hproofs : ∀ s ∈ (Finset.univ \ F), ∃ m, (E.states kq q).rcvdProof s = some m ∧ m.view = v) :
    safeValFollower f v (E.states kq q).rcvdProof x := by
  let C := Finset.univ \ F
  have hC_card : quorumSize P f ≤ C.card := correct_card_ge_quorum hF
  have hblk_of_vote2 : ∀ {b : P} {j₂ : ℕ} {z : V},
      E.events j₂ = .vote2 b z → (E.states j₂ b).view < v →
      blockingSafeProofs f v (E.states kq q).rcvdProof z (E.states j₂ b).view := by
    intro b j₂ z hj₂ hv₂_lt
    obtain ⟨Q₁, hQ₁, hQ₁v⟩ := tetra_vote2_implies_quorum_vote1 E hj₂
    refine ⟨Q₁ \ F, quorum_correct_card_ge_blocking hF hQ₁, fun c hc ↦ ?_⟩
    obtain ⟨hcQ₁, hcF⟩ := Finset.mem_sdiff.mp hc
    have hcC : c ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcF⟩
    obtain ⟨m, hrcvd, hmv⟩ := hproofs c hcC
    obtain ⟨j₁, _, hj₁, hj₁v⟩ := hQ₁v c hcQ₁ hcF
    obtain ⟨jn, _, hnew, hmeq⟩ := tetra_rcvdProof_auth E hq hcF hrcvd
    rw [hmv] at hnew
    have hj₁_lt_jn : j₁ < jn := by
      by_contra hge; push Not at hge
      have h1 : v ≤ (E.states j₁ c).view := by
        by_cases heq : jn = j₁
        · subst heq; rw [hnew] at hj₁; cases hj₁
        · exact tetra_view_ge_after_newView E hnew (by omega)
      omega
    refine ⟨m, hrcvd, hmv, ?_⟩
    rcases tetra_v1_persist E hcF hj₁ jn hj₁_lt_jn with
      ⟨e₁, hv₁, hle₁, hval₁⟩ | ⟨e₁, e₁', hv₁, hpv₁, hle₁, hne₁⟩
    · right; left; exact ⟨e₁, by rw [hmeq]; exact hv₁, by omega, hval₁⟩
    · right; right; exact ⟨e₁, e₁', by rw [hmeq]; exact hv₁, by rw [hmeq]; exact hpv₁,
        by omega, hne₁⟩
  have hvote4_report : ∀ {c : P} {m : ProofPayload V} {e₄ : VoteEntry V},
      c ∈ C → (E.states kq q).rcvdProof c = some m → m.view = v → m.v4 = some e₄ →
      e₄.view < v ∧ ∃ Q₃ : Finset P, quorumSize P f ≤ Q₃.card ∧
        ∀ s ∈ Q₃, s ∉ F → ∃ j₃, E.events j₃ = .vote3 s e₄.val ∧ (E.states j₃ s).view = e₄.view := by
    intro c m e₄ hcC hrcvd hmv hm4
    have hcF : c ∉ F := (Finset.mem_sdiff.mp hcC).2
    obtain ⟨jn, _, hnew, hmeq⟩ := tetra_rcvdProof_auth E hq hcF hrcvd
    rw [hmv] at hnew
    have hsn := E.step_valid jn; rw [hnew] at hsn
    have hjn_lt : (E.states jn c).view < v := hsn.2.2.1
    rw [hmeq] at hm4
    obtain ⟨_, he₄_le, j₄, _, hj₄, hj₄v⟩ := tetra_v4_history E hcF jn e₄ hm4
    obtain ⟨Q₃, hQ₃, hQ₃v⟩ := tetra_vote4_implies_quorum_vote3 E hj₄
    refine ⟨by omega, Q₃, hQ₃, fun s hsQ₃ hsF ↦ ?_⟩
    obtain ⟨j₃, _, hj₃, hj₃v⟩ := hQ₃v s hsQ₃ hsF
    exact ⟨j₃, hj₃, by omega⟩
  rcases hleader with hv1 | ⟨Q_L, hQL, hno3⟩ | ⟨Q_L, v', hQL, hv'_ge, hv'_lt, hblkS, hbd3⟩
  · exact Or.inl hv1
  · right; left
    refine ⟨C, hC_card, fun c hcC ↦ ?_⟩
    obtain ⟨m, hrcvd, hmv⟩ := hproofs c hcC
    refine ⟨m, hrcvd, hmv, fun e₄ hm4 ↦ ?_⟩
    exfalso
    obtain ⟨he₄_lt, Q₃, hQ₃, hQ₃v⟩ := hvote4_report hcC hrcvd hmv hm4
    obtain ⟨s, hs, hsF⟩ := quorum_inter_correct hres hF hQ₃ hQL
    obtain ⟨hsQ₃, hsQL⟩ := Finset.mem_inter.mp hs
    obtain ⟨j₃, hj₃, hj₃v⟩ := hQ₃v s hsQ₃ hsF
    obtain ⟨ms, hrcvd_s, hms_v, hno3_s⟩ := hno3 s hsQL
    obtain ⟨jns, _, hnew_s, hms_eq⟩ := tetra_rcvdSuggest_auth E hp₀ hsF hrcvd_s
    rw [hms_v] at hnew_s
    have hsns := E.step_valid jns; rw [hnew_s] at hsns
    have hjns_lt : (E.states jns s).view < v := hsns.2.2.1
    have hj₃_lt : j₃ < jns := by
      by_contra hge; push Not at hge
      have h1 : v ≤ (E.states j₃ s).view := by
        by_cases heq : jns = j₃
        · subst heq; rw [hnew_s] at hj₃; cases hj₃
        · exact tetra_view_ge_after_newView E hnew_s (by omega)
      omega
    obtain ⟨e₃, he₃, _, _⟩ := tetra_v3_persist E hj₃ jns hj₃_lt
    obtain ⟨_, he₃_le, _⟩ := tetra_v3_history E hsF jns e₃ he₃
    have := hno3_s e₃ (by rw [hms_eq]; exact he₃)
    omega
  · right; right
    refine ⟨C, v', hC_card, hv'_ge, hv'_lt, ?_, ?_⟩
    · intro c hcC
      obtain ⟨m, hrcvd, hmv⟩ := hproofs c hcC
      refine ⟨m, hrcvd, hmv, fun e₄ hm4 ↦ ?_⟩
      obtain ⟨he₄_lt, Q₃, hQ₃, hQ₃v⟩ := hvote4_report hcC hrcvd hmv hm4
      obtain ⟨s, hs, hsF⟩ := quorum_inter_correct hres hF hQ₃ hQL
      obtain ⟨hsQ₃, hsQL⟩ := Finset.mem_inter.mp hs
      obtain ⟨j₃, hj₃, hj₃v⟩ := hQ₃v s hsQ₃ hsF
      obtain ⟨ms, hrcvd_s, hms_v, hbd_s⟩ := hbd3 s hsQL
      obtain ⟨jns, _, hnew_s, hms_eq⟩ := tetra_rcvdSuggest_auth E hp₀ hsF hrcvd_s
      rw [hms_v] at hnew_s
      have hj₃_lt : j₃ < jns := by
        by_contra hge; push Not at hge
        have h1 : v ≤ (E.states j₃ s).view := by
          by_cases heq : jns = j₃
          · subst heq; rw [hnew_s] at hj₃; cases hj₃
          · exact tetra_view_ge_after_newView E hnew_s (by omega)
        omega
      obtain ⟨e₃, he₃, hle₃, heq₃⟩ := tetra_v3_persist E hj₃ jns hj₃_lt
      rw [hj₃v] at hle₃ heq₃
      rcases hbd_s e₃ (by rw [hms_eq]; exact he₃) with hlt | ⟨heqv', hvalx⟩
      · left; omega
      · by_cases hlt' : e₄.view < v'
        · exact Or.inl hlt'
        · have heq4 : e₃.view = e₄.view := by omega
          exact Or.inr ⟨by omega, (heq₃ heq4).symm.trans hvalx⟩
    · obtain ⟨B, hB, hBm⟩ := hblkS
      obtain ⟨b, hbB, hbF⟩ := blocking_has_correct hres hF hB
      obtain ⟨ms, hrcvd_s, hms_v, hsafe_s⟩ := hBm b hbB
      obtain ⟨jns, _, hnew_s, hms_eq⟩ := tetra_rcvdSuggest_auth E hp₀ hbF hrcvd_s
      rw [hms_v] at hnew_s
      have hsns := E.step_valid jns; rw [hnew_s] at hsns
      have hlt_v : (E.states jns b).view < v := hsns.2.2.1
      rcases hsafe_s with hv'1 | ⟨e₂, hv2, hle2, hval2⟩ | ⟨e₂, e₂', hv2, hpv2, hle2', hne2⟩
      · left
        refine ⟨C, le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hC_card, fun c hcC ↦ ?_⟩
        obtain ⟨m, hrcvd, hmv⟩ := hproofs c hcC
        exact ⟨m, hrcvd, hmv, Or.inl hv'1⟩
      · left
        rw [hms_eq] at hv2
        obtain ⟨_, he₂_le, j₂, _, hj₂, hj₂v⟩ := (tetra_v2_history E hbF jns).1 e₂ hv2
        obtain ⟨B₁, hB₁, hB₁m⟩ := hblk_of_vote2 hj₂ (by omega)
        refine ⟨B₁, hB₁, fun c hc ↦ ?_⟩
        obtain ⟨m, hrcvd, hmv, hsp⟩ := hB₁m c hc
        refine ⟨m, hrcvd, hmv, ?_⟩
        rcases hsp with h1 | ⟨e₁, hv1, hle1, hval1⟩ | ⟨e₁, e₁', hv1, hpv1, hle1', hne1⟩
        · exact Or.inl (by omega)
        · right; left; exact ⟨e₁, hv1, by omega, hval1.trans hval2⟩
        · right; right; exact ⟨e₁, e₁', hv1, hpv1, by omega, hne1⟩
      · right
        rw [hms_eq] at hv2 hpv2
        obtain ⟨_, he₂_le, j₂, _, hj₂, hj₂v⟩ := (tetra_v2_history E hbF jns).1 e₂ hv2
        obtain ⟨e₂_dup, he₂_dup, hle_pair, _, j₂', _, hj₂', hj₂'v⟩ :=
          (tetra_v2_history E hbF jns).2 e₂' hpv2
        have hdup : e₂ = e₂_dup := Option.some.inj (hv2.symm.trans he₂_dup)
        subst hdup
        have hstrict : e₂'.view < e₂.view := by
          by_contra hge
          exact hne2 (tetra_vote2_same_view_eq E hres hF hj₂' hj₂ (by omega))
        refine ⟨e₂'.val, e₂.val, e₂'.view, e₂.view, hne2, hle2', hstrict, by omega, ?_, ?_⟩
        · rw [← hj₂'v]; exact hblk_of_vote2 hj₂' (by omega)
        · rw [← hj₂v]; exact hblk_of_vote2 hj₂ (by omega)

private theorem tetra_view_stays_le (E : TetraExecution valid leader f F initVal)
    {p : P} (hp : p ∉ F) {v : ℕ} {T : ℝ}
    (hno : ∀ k v', E.events k = .newView p v' → v < v' → T < E.times k)
    {k : ℕ} (hk : E.times k ≤ T) : (E.states k p).view ≤ v := by
  by_contra hgt; push Not at hgt
  obtain ⟨j, hjk, v', hv', hev⟩ := tetra_exists_newView_of_view_gt E hp hgt
  have h1 := hno j v' hev hv'
  have h2 := E.times_mono (le_of_lt hjk)
  linarith

private inductive TetraFlag
  | proposed | voted | sentVote2 | sentVote3 | sentVote4 | decidedInView

private def TetraFlag.get : TetraFlag → TetraProcState P V → Bool
  | .proposed => (·.proposed)
  | .voted => (·.voted)
  | .sentVote2 => (·.sentVote2)
  | .sentVote3 => (·.sentVote3)
  | .sentVote4 => (·.sentVote4)
  | .decidedInView => (·.decidedInView)

private def TetraFlag.mkEv : TetraFlag → P → V → TetraEvent P V
  | .proposed => TetraEvent.propose
  | .voted => TetraEvent.vote1
  | .sentVote2 => TetraEvent.vote2
  | .sentVote3 => TetraEvent.vote3
  | .sentVote4 => TetraEvent.vote4
  | .decidedInView => TetraEvent.decide

private theorem tetra_flag_flip (E : TetraExecution valid leader f F initVal)
    (fl : TetraFlag) {p : P} {k : ℕ} (hf : fl.get (E.states k p) = false)
    (ht : fl.get (E.states (k + 1) p) = true) :
    ∃ x, E.events k = fl.mkEv p x := by
  have hne : fl.get (E.states (k + 1) p) = fl.get (E.states k p) → False := fun heq => by
    rw [heq, hf] at ht; exact Bool.false_ne_true ht
  have hs := E.step_valid k
  cases hev : E.events k with
  | newView q _ =>
    rw [hev] at hs; rcases hs with ⟨_, _, _, hsu⟩
    by_cases h : p = q
    · subst h; rw [hsu, Function.update_self] at ht; cases fl <;> simp [TetraFlag.get] at ht
    · exact (hne (by rw [hsu, Function.update_of_ne h])).elim
  | deliver env =>
    rw [hev] at hs; rcases hs with ⟨_, hsu⟩
    by_cases h : p = env.dest
    · subst h
      exact (hne (by rw [hsu, Function.update_self]; cases fl <;> simp [TetraFlag.get])).elim
    · exact (hne (by rw [hsu, Function.update_of_ne h])).elim
  | propose q x =>
    rw [hev] at hs; rcases hs with ⟨_, _, hsu⟩
    by_cases h : p = q
    · subst h; cases fl
      · exact ⟨x, rfl⟩
      all_goals exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
    · exact (hne (by rw [hsu, Function.update_of_ne h])).elim
  | vote1 q x =>
    rw [hev] at hs; rcases hs with ⟨_, _, hsu⟩
    by_cases h : p = q
    · subst h; cases fl
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact ⟨x, rfl⟩
      all_goals exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
    · exact (hne (by rw [hsu, Function.update_of_ne h])).elim
  | vote2 q x =>
    rw [hev] at hs; rcases hs with ⟨_, _, hsu⟩
    by_cases h : p = q
    · subst h; cases fl
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact ⟨x, rfl⟩
      all_goals exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
    · exact (hne (by rw [hsu, Function.update_of_ne h])).elim
  | vote3 q x =>
    rw [hev] at hs; rcases hs with ⟨_, _, hsu⟩
    by_cases h : p = q
    · subst h; cases fl
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact ⟨x, rfl⟩
      all_goals exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
    · exact (hne (by rw [hsu, Function.update_of_ne h])).elim
  | vote4 q x =>
    rw [hev] at hs; rcases hs with ⟨_, _, hsu⟩
    by_cases h : p = q
    · subst h; cases fl
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact ⟨x, rfl⟩
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
    · exact (hne (by rw [hsu, Function.update_of_ne h])).elim
  | decide q x =>
    rw [hev] at hs; rcases hs with ⟨_, _, hsu⟩
    by_cases h : p = q
    · subst h; cases fl
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact (hne (by rw [hsu, Function.update_self]; simp [TetraFlag.get])).elim
      · exact ⟨x, rfl⟩
    · exact (hne (by rw [hsu, Function.update_of_ne h])).elim
  | stutter => rw [hev] at hs; exact (hne (by rw [hs])).elim

private theorem tetra_proposed_flip (E : TetraExecution valid leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).proposed = false)
    (ht : (E.states (k + 1) p).proposed = true) :
    ∃ x, E.events k = .propose p x :=
  tetra_flag_flip E .proposed hf ht

private theorem tetra_voted_flip (E : TetraExecution valid leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).voted = false)
    (ht : (E.states (k + 1) p).voted = true) :
    ∃ x, E.events k = .vote1 p x :=
  tetra_flag_flip E .voted hf ht

private theorem tetra_sentVote2_flip (E : TetraExecution valid leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).sentVote2 = false)
    (ht : (E.states (k + 1) p).sentVote2 = true) :
    ∃ x, E.events k = .vote2 p x :=
  tetra_flag_flip E .sentVote2 hf ht

private theorem tetra_sentVote3_flip (E : TetraExecution valid leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).sentVote3 = false)
    (ht : (E.states (k + 1) p).sentVote3 = true) :
    ∃ x, E.events k = .vote3 p x :=
  tetra_flag_flip E .sentVote3 hf ht

private theorem tetra_sentVote4_flip (E : TetraExecution valid leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).sentVote4 = false)
    (ht : (E.states (k + 1) p).sentVote4 = true) :
    ∃ x, E.events k = .vote4 p x :=
  tetra_flag_flip E .sentVote4 hf ht

private theorem tetra_decidedInView_flip (E : TetraExecution valid leader f F initVal)
    {p : P} {k : ℕ} (hf : (E.states k p).decidedInView = false)
    (ht : (E.states (k + 1) p).decidedInView = true) :
    ∃ x, E.events k = .decide p x :=
  tetra_flag_flip E .decidedInView hf ht

/-- Liveness of original TetraBFT (§3, Appendix A): under `3 * f + 1 ≤ |P|`, `|F| ≤ f`, valid
inputs, round-robin leader rotation, and partial synchrony (`TetraPartialSync`), every correct
process eventually decides. -/
theorem tetra_liveness (E : TetraExecution valid leader f F initVal)
    (hres : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (hinitValid : ∀ p ∉ F, valid (initVal p))
    (hrr : ∀ p : P, ∀ v₀ : ℕ, ∃ v ≥ v₀, leader v = p)
    (ps : TetraPartialSync E) :
    ∀ p ∉ F, ∃ x, E.Decided p x := by
  let C : Finset P := Finset.univ \ F
  have hC_card : quorumSize P f ≤ C.card := correct_card_ge_quorum hF
  have hC_pos : 0 < C.card := by rw [quorumSize_eq] at hC_card; omega
  obtain ⟨p₀, hp₀C⟩ := Finset.card_pos.mp hC_pos
  have hp₀F : p₀ ∉ F := (Finset.mem_sdiff.mp hp₀C).2
  obtain ⟨v, hv_sync, hv_leader⟩ := hrr p₀ ps.syncView
  have hv_pos : 1 ≤ v := le_trans ps.sync_view_pos hv_sync
  obtain ⟨t₀, ht₀_gst, henters, hstays⟩ := ps.view_sync v hv_sync
  have hδ_pos := ps.delta_pos
  have hkin_ex : ∀ c ∈ C, ∃ k, E.events k = .newView c v ∧ ps.gst ≤ E.times k ∧ E.times k ≤ t₀ :=
    fun c hc ↦ henters c (Finset.mem_sdiff.mp hc).2
  choose kin hkin_ev hkin_gst hkin_le using hkin_ex
  have hview_eq_v : ∀ {c : P} (hc : c ∈ C) {k : ℕ},
      kin c hc < k → E.times k ≤ t₀ + 6 * ps.δ → (E.states k c).view = v := by
    intro c hc k hlt hkT
    have hcF := (Finset.mem_sdiff.mp hc).2
    have hge := tetra_view_ge_after_newView E (hkin_ev c hc) hlt
    have hle := tetra_view_stays_le E hcF (hstays c hcF) hkT
    omega
  have hview_eq_v_succ : ∀ {c : P} (hc : c ∈ C) {k : ℕ},
      kin c hc ≤ k → E.times k ≤ t₀ + 6 * ps.δ → (E.states (k + 1) c).view = v := by
    intro c hc k hle hkT
    have hcF := (Finset.mem_sdiff.mp hc).2
    have hge : v ≤ (E.states (k + 1) c).view :=
      tetra_view_ge_after_newView E (hkin_ev c hc) (by omega)
    have hle' : (E.states (k + 1) c).view ≤ v := by
      by_contra hgt; push Not at hgt
      obtain ⟨j, hjk, v', hv', hev⟩ := tetra_exists_newView_of_view_gt E hcF hgt
      have h1 := hstays c hcF j v' hev hv'
      have h2 := E.times_mono (show j ≤ k by omega)
      linarith
    omega
  -- Shared extractors and buffer-update equations for the 7 receive buffers.
  let extSug : TetraMsg V → Option (SuggestPayload V) := fun | .suggest pl => some pl | _ => none
  let extPrf : TetraMsg V → Option (ProofPayload V) := fun | .proof pl => some pl | _ => none
  let extProp : TetraMsg V → Option (VoteEntry V) := fun | .propose pl => some pl | _ => none
  let extV1 : TetraMsg V → Option (VoteEntry V) := fun | .vote1 pl => some pl | _ => none
  let extV2 : TetraMsg V → Option (VoteEntry V) := fun | .vote2 pl => some pl | _ => none
  let extV3 : TetraMsg V → Option (VoteEntry V) := fun | .vote3 pl => some pl | _ => none
  let extV4 : TetraMsg V → Option (VoteEntry V) := fun | .vote4 pl => some pl | _ => none
  have hrec_sug : ∀ (st : TetraProcState P V) src msg t,
      (st.receiveMsg src msg).rcvdSuggest t =
        if t = src then (extSug msg).elim (st.rcvdSuggest t)
          (updateByView SuggestPayload.view (st.rcvdSuggest t))
        else st.rcvdSuggest t := by
    intro st src msg t; cases msg <;> by_cases h : t = src <;> simp [extSug, h]
  have hrec_prf : ∀ (st : TetraProcState P V) src msg t,
      (st.receiveMsg src msg).rcvdProof t =
        if t = src then (extPrf msg).elim (st.rcvdProof t)
          (updateByView ProofPayload.view (st.rcvdProof t))
        else st.rcvdProof t := by
    intro st src msg t; cases msg <;> by_cases h : t = src <;> simp [extPrf, h]
  have hrec_prop : ∀ (st : TetraProcState P V) src msg t,
      (st.receiveMsg src msg).rcvdPropose t =
        if t = src then (extProp msg).elim (st.rcvdPropose t)
          (updateByView VoteEntry.view (st.rcvdPropose t))
        else st.rcvdPropose t := by
    intro st src msg t; cases msg <;> by_cases h : t = src <;> simp [extProp, h]
  have hrec_v1 : ∀ (st : TetraProcState P V) src msg t,
      (st.receiveMsg src msg).rcvdVote1 t =
        if t = src then (extV1 msg).elim (st.rcvdVote1 t)
          (updateByView VoteEntry.view (st.rcvdVote1 t))
        else st.rcvdVote1 t := by
    intro st src msg t; cases msg <;> by_cases h : t = src <;> simp [extV1, h]
  have hrec_v2 : ∀ (st : TetraProcState P V) src msg t,
      (st.receiveMsg src msg).rcvdVote2 t =
        if t = src then (extV2 msg).elim (st.rcvdVote2 t)
          (updateByView VoteEntry.view (st.rcvdVote2 t))
        else st.rcvdVote2 t := by
    intro st src msg t; cases msg <;> by_cases h : t = src <;> simp [extV2, h]
  have hrec_v3 : ∀ (st : TetraProcState P V) src msg t,
      (st.receiveMsg src msg).rcvdVote3 t =
        if t = src then (extV3 msg).elim (st.rcvdVote3 t)
          (updateByView VoteEntry.view (st.rcvdVote3 t))
        else st.rcvdVote3 t := by
    intro st src msg t; cases msg <;> by_cases h : t = src <;> simp [extV3, h]
  have hrec_v4 : ∀ (st : TetraProcState P V) src msg t,
      (st.receiveMsg src msg).rcvdVote4 t =
        if t = src then (extV4 msg).elim (st.rcvdVote4 t)
          (updateByView VoteEntry.view (st.rcvdVote4 t))
        else st.rcvdVote4 t := by
    intro st src msg t; cases msg <;> by_cases h : t = src <;> simp [extV4, h]
  -- Step 1: `SUGGEST(v, ...)` delivered from all `c ∈ C` to `p₀` by `t₀ + δ`.
  have hsug_del : ∀ (c : P) (hc : c ∈ C), ∃ k, kin c hc < k ∧
      E.events k = .deliver ⟨c, p₀, .suggest
        ⟨v, (E.states (kin c hc) c).v2, (E.states (kin c hc) c).prevV2,
          (E.states (kin c hc) c).v3⟩⟩ ∧ E.times k ≤ t₀ + ps.δ := by
    intro c hc
    have hcF := (Finset.mem_sdiff.mp hc).2
    have hsent : TetraSentAt leader (E.states (kin c hc)) (E.events (kin c hc))
        ⟨c, p₀, .suggest ⟨v, (E.states (kin c hc) c).v2, (E.states (kin c hc) c).prevV2,
          (E.states (kin c hc) c).v3⟩⟩ := by
      rw [hkin_ev c hc, TetraSentAt_newView]; left; rw [hv_leader]
    obtain ⟨k, hgt, hev, ht⟩ := ps.timely_delivery (kin c hc) _ (hkin_gst c hc) hcF hp₀F hsent
    exact ⟨k, hgt, hev, by linarith [hkin_le c hc]⟩
  choose ksug hksug_gt hksug_ev hksug_le using hsug_del
  obtain ⟨ksug_max, hksug_kin, hksug_all, hksug_t⟩ :=
    exists_sup_step_le E.times_mono (S := C) (g := fun c ↦ if h : c ∈ C then ksug c h else 0)
      (k₀ := kin p₀ hp₀C) (T := t₀ + ps.δ)
      (by linarith [hkin_le p₀ hp₀C]) (fun c hc ↦ by simp [hc, hksug_le c hc])
  have hp₀_has_sug : ∀ c ∈ C, ∃ m, (E.states (ksug_max + 1) p₀).rcvdSuggest c = some m ∧
      m.view = v := by
    intro c hc
    have hcF := (Finset.mem_sdiff.mp hc).2
    have hle : ksug c hc < ksug_max + 1 := by have := hksug_all c hc; simp [hc] at this; omega
    obtain ⟨m, hm, hvm⟩ := tetra_rcvd_ge_after_deliver E (·.rcvdSuggest) SuggestPayload.view
      extSug hrec_sug ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
        fun _ _ ↦ rfl, fun _ ↦ rfl⟩ (hksug_ev c hc) rfl rfl rfl hle
    dsimp only at hvm
    obtain ⟨jn, hjn_lt, hjn_ev, _⟩ := tetra_rcvdSuggest_auth E hp₀F hcF hm
    have hvm_le : m.view ≤ v := by
      by_contra hgt; push Not at hgt
      have h1 := hstays c hcF jn m.view hjn_ev hgt
      have h2 := E.times_mono (show jn ≤ ksug_max by omega); linarith
    exact ⟨m, hm, by omega⟩
  -- Step 2: Leader `p₀` proposes some valid `x` in view `v` by `t₀ + δ`.
  have hv_sug1 : (E.states (ksug_max + 1) p₀).view = v :=
    hview_eq_v_succ hp₀C hksug_kin (by linarith)
  have hprop_ex : ∃ kprop x, E.events kprop = .propose p₀ x ∧ (E.states kprop p₀).view = v ∧
      ps.gst ≤ E.times kprop ∧ E.times kprop ≤ t₀ + ps.δ := by
    by_cases halready : (E.states (ksug_max + 1) p₀).proposed = true
    · have hinit_f : (E.states (kin p₀ hp₀C + 1) p₀).proposed = false := by
        have hs := E.step_valid (kin p₀ hp₀C); rw [hkin_ev p₀ hp₀C] at hs
        rcases hs with ⟨_, _, _, hsu⟩; rw [hsu]; simp
      obtain ⟨kp, hkp_ge, hkp_lt, hf, ht⟩ :=
        exists_bool_flip (g := fun k ↦ (E.states k p₀).proposed) (by omega) hinit_f halready
      obtain ⟨x, hx⟩ := tetra_proposed_flip E hf ht
      have hkp_t : E.times kp ≤ t₀ + ps.δ :=
        le_trans (E.times_mono (show kp ≤ ksug_max by omega)) hksug_t
      exact ⟨kp, x, hx, hview_eq_v hp₀C (by omega) (by linarith),
        le_trans (hkin_gst p₀ hp₀C) (E.times_mono (show kin p₀ hp₀C ≤ kp by omega)), hkp_t⟩
    · have hnot_prop : (E.states (ksug_max + 1) p₀).proposed = false := by
        cases h : (E.states (ksug_max + 1) p₀).proposed <;> simp_all
      have hex_pre : ∃ x, TetraProposePre valid leader f p₀ (E.states (ksug_max + 1) p₀) x := by
        by_cases hno3 : ∀ c ∈ C, ∀ m, (E.states (ksug_max + 1) p₀).rcvdSuggest c = some m →
            m.view = v → noVote3Before v m
        · refine ⟨initVal p₀, by omega, by rw [hv_sug1, hv_leader], hnot_prop,
            hinitValid p₀ hp₀F, ⟨C, hC_card, by rw [hv_sug1]; exact hp₀_has_sug⟩, ?_,
            Or.inl (tetra_val_eq E hp₀F (ksug_max + 1)).symm⟩
          rw [hv_sug1]; right; left
          refine ⟨C, hC_card, fun c hc ↦ ?_⟩
          obtain ⟨m, hm, hmv⟩ := hp₀_has_sug c hc
          exact ⟨m, hm, hmv, hno3 c hc m hm hmv⟩
        · push Not at hno3
          let v3Of (c : P) : ℕ :=
            match (E.states (ksug_max + 1) p₀).rcvdSuggest c with
            | some m => match m.v3 with | some e₃ => e₃.view | none => 0
            | none => 0
          obtain ⟨cstar, hcstar_C, hcstar_max⟩ := Finset.exists_max_image C v3Of ⟨p₀, hp₀C⟩
          have hv3_pos : 0 < v3Of cstar := by
            obtain ⟨c, hcC, m, hm, hmv, hnot⟩ := hno3
            rw [noVote3Before_iff] at hnot; push Not at hnot
            obtain ⟨e₃, he₃, _⟩ := hnot
            have hcF := (Finset.mem_sdiff.mp hcC).2
            obtain ⟨jn, _, _, hmeq⟩ := tetra_rcvdSuggest_auth E hp₀F hcF hm
            have h1 : v3Of c = e₃.view := by dsimp only [v3Of]; rw [hm]; dsimp only; rw [he₃]
            rw [hmeq] at he₃
            obtain ⟨he₃_pos, _⟩ := tetra_v3_history E hcF jn e₃ he₃
            have h2 := hcstar_max c hcC
            omega
          obtain ⟨mstar, hmstar, hmstar_v⟩ := hp₀_has_sug cstar hcstar_C
          have hcstarF := (Finset.mem_sdiff.mp hcstar_C).2
          cases hmstar3 : mstar.v3 with
          | none => simp [v3Of, hmstar, hmstar3] at hv3_pos
          | some e₃ =>
            obtain ⟨jn, _, hnew, hmeq⟩ := tetra_rcvdSuggest_auth E hp₀F hcstarF hmstar
            rw [hmstar_v] at hnew
            have hsn := E.step_valid jn; rw [hnew] at hsn
            have hjn_lt : (E.states jn cstar).view < v := hsn.2.2.1
            have hmstar3_jn : (E.states jn cstar).v3 = some e₃ := by rwa [hmeq] at hmstar3
            obtain ⟨he₃_ge, he₃_le, j₃, _, hj₃, hj₃v⟩ := tetra_v3_history E hcstarF jn e₃ hmstar3_jn
            have hx_valid : valid e₃.val := tetra_vote3_valid E hres hF hj₃
            refine ⟨e₃.val, by omega, by rw [hv_sug1, hv_leader], hnot_prop, hx_valid,
              ⟨C, hC_card, by rw [hv_sug1]; exact hp₀_has_sug⟩, ?_,
              Or.inr ⟨cstar, mstar, hmstar, by rw [hv_sug1]; exact hmstar_v,
                Or.inr (Or.inr ⟨e₃, hmstar3, rfl⟩)⟩⟩
            rw [hv_sug1]; right; right
            refine ⟨C, e₃.view, hC_card, he₃_ge, by omega, ?_, ?_⟩
            · obtain ⟨Q₂, hQ₂, hQ₂v⟩ := tetra_vote3_implies_quorum_vote2 E hj₃
              refine ⟨Q₂ \ F, quorum_correct_card_ge_blocking hF hQ₂, fun c hc ↦ ?_⟩
              obtain ⟨hcQ₂, hcF⟩ := Finset.mem_sdiff.mp hc
              have hcC : c ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcF⟩
              obtain ⟨m, hm, hmv⟩ := hp₀_has_sug c hcC
              obtain ⟨j₂, _, hj₂, hj₂v⟩ := hQ₂v c hcQ₂ hcF
              obtain ⟨jnc, _, hnewc, hmceq⟩ := tetra_rcvdSuggest_auth E hp₀F hcF hm
              rw [hmv] at hnewc
              have hj₂_lt : j₂ < jnc := by
                by_contra hge; push Not at hge
                have h1 : v ≤ (E.states j₂ c).view := by
                  by_cases heq : jnc = j₂
                  · subst heq; rw [hnewc] at hj₂; cases hj₂
                  · exact tetra_view_ge_after_newView E hnewc (by omega)
                omega
              refine ⟨m, hm, hmv, ?_⟩
              rcases tetra_v2_persist E hcF hj₂ jnc hj₂_lt with
                ⟨e₂, hv2, hle2, hval2⟩ | ⟨e₂, e₂', hv2, hpv2, hle2', hne2⟩
              · right; left; exact ⟨e₂, by rw [hmceq]; exact hv2, by omega, hval2⟩
              · right; right; exact ⟨e₂, e₂', by rw [hmceq]; exact hv2, by rw [hmceq]; exact hpv2,
                  by omega, hne2⟩
            · intro c hcC
              obtain ⟨m, hm, hmv⟩ := hp₀_has_sug c hcC
              refine ⟨m, hm, hmv, fun e₃' hm3' ↦ ?_⟩
              have hle' : e₃'.view ≤ e₃.view := by
                have h1 : v3Of c = e₃'.view := by dsimp only [v3Of]; rw [hm]; dsimp only; rw [hm3']
                have h2 : v3Of cstar = e₃.view := by
                  dsimp only [v3Of]; rw [hmstar]; dsimp only; rw [hmstar3]
                have h3 := hcstar_max c hcC
                omega
              by_cases hlt' : e₃'.view < e₃.view
              · exact Or.inl hlt'
              · have hcF := (Finset.mem_sdiff.mp hcC).2
                obtain ⟨jnc, _, _, hmceq⟩ := tetra_rcvdSuggest_auth E hp₀F hcF hm
                rw [hmceq] at hm3'
                obtain ⟨_, _, j₃', _, hj₃', hj₃'v⟩ := tetra_v3_history E hcF jnc e₃' hm3'
                exact Or.inr ⟨by omega, tetra_vote3_same_view_eq E hres hF hj₃' hj₃ (by omega)⟩
      obtain ⟨x, hpre⟩ := hex_pre
      obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_propose ksug_max p₀ x hp₀F hpre
      rcases hact with ⟨y, hy⟩ | hdiff
      · exact ⟨k', y, hy, hview_eq_v hp₀C (by omega) (by linarith),
          le_trans (hkin_gst p₀ hp₀C) (E.times_mono (show kin p₀ hp₀C ≤ k' by omega)), by linarith⟩
      · exact absurd ((hview_eq_v hp₀C (by omega) (by linarith)).trans hv_sug1.symm) hdiff
  obtain ⟨kprop, x, hkprop_ev, hkprop_v, hkprop_gst, hkprop_le⟩ := hprop_ex
  have hs_prop := E.step_valid kprop; rw [hkprop_ev] at hs_prop
  have hx_valid : valid x := hs_prop.2.1.2.2.2.1
  have hx_safeL : safeValLeader f v (E.states kprop p₀).rcvdSuggest x := by
    have := hs_prop.2.1.2.2.2.2.2.1; rwa [hkprop_v] at this
  -- Step 3: Every `q ∈ C` casts `VOTE1(v, x)` by `t₀ + 2 * δ`.
  have hvote1_all : ∀ q ∈ C, ∃ k₁, E.events k₁ = .vote1 q x ∧ (E.states k₁ q).view = v ∧
      ps.gst ≤ E.times k₁ ∧ E.times k₁ ≤ t₀ + 2 * ps.δ := by
    intro q hqC
    have hqF := (Finset.mem_sdiff.mp hqC).2
    have hsent_p : TetraSentAt leader (E.states kprop) (E.events kprop)
        ⟨p₀, q, .propose ⟨v, x⟩⟩ := by
      rw [hkprop_ev, TetraSentAt_propose, hkprop_v]; exact ⟨rfl, rfl⟩
    obtain ⟨kd_p, _, hkd_p_ev, hkd_p_t⟩ :=
      ps.timely_delivery kprop _ hkprop_gst hp₀F hqF hsent_p
    have hprf_del : ∀ (c : P) (hc : c ∈ C), ∃ k, kin c hc < k ∧
        E.events k = .deliver ⟨c, q, .proof
          ⟨v, (E.states (kin c hc) c).v1, (E.states (kin c hc) c).prevV1,
            (E.states (kin c hc) c).v4⟩⟩ ∧ E.times k ≤ t₀ + ps.δ := by
      intro c hc
      have hcF := (Finset.mem_sdiff.mp hc).2
      have hsent : TetraSentAt leader (E.states (kin c hc)) (E.events (kin c hc))
          ⟨c, q, .proof ⟨v, (E.states (kin c hc) c).v1, (E.states (kin c hc) c).prevV1,
            (E.states (kin c hc) c).v4⟩⟩ := by
        rw [hkin_ev c hc, TetraSentAt_newView]; exact Or.inr ⟨rfl, rfl⟩
      obtain ⟨k, hgt, hev, ht⟩ := ps.timely_delivery (kin c hc) _ (hkin_gst c hc) hcF hqF hsent
      exact ⟨k, hgt, hev, by linarith [hkin_le c hc]⟩
    choose kprf hkprf_gt hkprf_ev hkprf_le using hprf_del
    obtain ⟨kmax, hkmax_p, hkmax_prf, hkmax_t⟩ :=
      exists_sup_step_le E.times_mono (S := C) (g := fun c ↦ if h : c ∈ C then kprf c h else 0)
        (k₀ := max (kin q hqC) kd_p) (T := t₀ + 2 * ps.δ)
        (by rcases le_total (kin q hqC) kd_p with h | h <;>
          [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith [hkin_le q hqC])
        (fun c hc ↦ by simp [hc]; linarith [hkprf_le c hc])
    have hkmax_kin : kin q hqC ≤ kmax := le_trans (le_max_left _ _) hkmax_p
    have hkmax_kdp : kd_p ≤ kmax := le_trans (le_max_right _ _) hkmax_p
    have hv_k1 : (E.states (kmax + 1) q).view = v := hview_eq_v_succ hqC hkmax_kin (by linarith)
    have hv1_eq_x : ∀ {k₁ : ℕ} {y : V}, E.events k₁ = .vote1 q y →
        (E.states k₁ q).view = v → y = x := by
      intro k₁ y hk₁ hv₁
      have hs := E.step_valid k₁; rw [hk₁] at hs
      have hrcvd := hs.2.1.2.2.2.1; rw [hv₁, hv_leader] at hrcvd
      obtain ⟨j, _, hj, hjv⟩ := tetra_rcvdPropose_auth E hqF hp₀F hrcvd
      dsimp only at hjv
      exact (tetra_propose_unique_in_view E hj hkprop_ev (by omega)).2
    by_cases hvoted : (E.states (kmax + 1) q).voted = true
    · have hinit_f : (E.states (kin q hqC + 1) q).voted = false := by
        have hs := E.step_valid (kin q hqC); rw [hkin_ev q hqC] at hs
        rcases hs with ⟨_, _, _, hsu⟩; rw [hsu]; simp
      obtain ⟨k₁, hk₁_ge, hk₁_lt, hf, ht⟩ :=
        exists_bool_flip (g := fun k ↦ (E.states k q).voted) (by omega) hinit_f hvoted
      obtain ⟨y, hy⟩ := tetra_voted_flip E hf ht
      have hk₁_t : E.times k₁ ≤ t₀ + 2 * ps.δ :=
        le_trans (E.times_mono (show k₁ ≤ kmax by omega)) hkmax_t
      have hv₁ : (E.states k₁ q).view = v := hview_eq_v hqC (by omega) (by linarith)
      have hyx := hv1_eq_x hy hv₁; subst hyx
      exact ⟨k₁, hy, hv₁, le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k₁ by omega)),
        hk₁_t⟩
    · have hnot_v : (E.states (kmax + 1) q).voted = false := by
        cases h : (E.states (kmax + 1) q).voted <;> simp_all
      have hq_prop : (E.states (kmax + 1) q).rcvdPropose p₀ = some ⟨v, x⟩ := by
        obtain ⟨e₂, he₂, hve₂⟩ := tetra_rcvd_ge_after_deliver E (·.rcvdPropose) VoteEntry.view
          extProp hrec_prop ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
            fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩ hkd_p_ev rfl rfl rfl
          (show kd_p < kmax + 1 by omega)
        dsimp only at hve₂
        obtain ⟨jp, hjp_lt, hjp_ev, hjp_v⟩ := tetra_rcvdPropose_auth E hqF hp₀F he₂
        have hve₂_le : e₂.view ≤ v := by
          have := tetra_view_stays_le E hp₀F (hstays p₀ hp₀F) (k := jp)
            (le_trans (E.times_mono (show jp ≤ kmax by omega)) (by linarith))
          omega
        have hve₂_eq : e₂.view = v := by omega
        have he₂_val : e₂.val = x :=
          (tetra_propose_unique_in_view E hjp_ev hkprop_ev (by omega)).2
        have : e₂ = ⟨v, x⟩ := VoteEntry.ext hve₂_eq he₂_val
        rwa [this] at he₂
      have hq_prfs : ∀ c ∈ C, ∃ m, (E.states (kmax + 1) q).rcvdProof c = some m ∧ m.view = v := by
        intro c hc
        have hcF := (Finset.mem_sdiff.mp hc).2
        have hle : kprf c hc < kmax + 1 := by have := hkmax_prf c hc; simp [hc] at this; omega
        obtain ⟨m, hm, hvm⟩ := tetra_rcvd_ge_after_deliver E (·.rcvdProof) ProofPayload.view
          extPrf hrec_prf ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
            fun _ _ ↦ rfl, fun _ ↦ rfl⟩ (hkprf_ev c hc) rfl rfl rfl hle
        dsimp only at hvm
        obtain ⟨jn, hjn_lt, hjn_ev, _⟩ := tetra_rcvdProof_auth E hqF hcF hm
        have hvm_le : m.view ≤ v := by
          by_contra hgt; push Not at hgt
          have h1 := hstays c hcF jn m.view hjn_ev hgt
          have h2 := E.times_mono (show jn ≤ kmax by omega); linarith
        exact ⟨m, hm, by omega⟩
      have hsafeF := tetra_safeValFollower_of_safeValLeader E hres hF hp₀F hqF hx_safeL hq_prfs
      have hpre1 : TetraVote1Pre valid leader f (E.states (kmax + 1) q) x :=
        ⟨by omega, hnot_v, hx_valid, by rw [hv_k1, hv_leader]; exact hq_prop,
          ⟨C, hC_card, by rw [hv_k1]; exact hq_prfs⟩, by rw [hv_k1]; exact hsafeF⟩
      obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_vote1 kmax q x hqF hpre1
      rcases hact with ⟨y, hy⟩ | hdiff
      · have hv_k' : (E.states k' q).view = v := hview_eq_v hqC (by omega) (by linarith)
        have hyx := hv1_eq_x hy hv_k'; subst hyx
        exact ⟨k', hy, hv_k',
          le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k' by omega)), by linarith⟩
      · exact absurd ((hview_eq_v hqC (by omega) (by linarith)).trans hv_k1.symm) hdiff
  -- Step 4: Every `q ∈ C` casts `VOTE2(v, x)` by `t₀ + 3 * δ`.
  choose kv1 hkv1_ev hkv1_v hkv1_gst hkv1_le using hvote1_all
  have hvote2_all : ∀ q ∈ C, ∃ k₂, E.events k₂ = .vote2 q x ∧ (E.states k₂ q).view = v ∧
      ps.gst ≤ E.times k₂ ∧ E.times k₂ ≤ t₀ + 3 * ps.δ := by
    intro q hqC
    have hqF := (Finset.mem_sdiff.mp hqC).2
    have hdel : ∀ (c : P) (hc : c ∈ C), ∃ k, kv1 c hc < k ∧
        E.events k = .deliver ⟨c, q, .vote1 ⟨v, x⟩⟩ ∧ E.times k ≤ t₀ + 3 * ps.δ := by
      intro c hc
      have hcF := (Finset.mem_sdiff.mp hc).2
      have hsent : TetraSentAt leader (E.states (kv1 c hc)) (E.events (kv1 c hc))
          ⟨c, q, .vote1 ⟨v, x⟩⟩ := by
        rw [hkv1_ev c hc, TetraSentAt_vote1, hkv1_v c hc]; exact ⟨rfl, rfl⟩
      obtain ⟨k, hgt, hev, ht⟩ := ps.timely_delivery (kv1 c hc) _ (hkv1_gst c hc) hcF hqF hsent
      exact ⟨k, hgt, hev, by linarith [hkv1_le c hc]⟩
    choose kd hkd_gt hkd_ev hkd_le using hdel
    obtain ⟨kmax, hkmax_kin, hkmax_all, hkmax_t⟩ :=
      exists_sup_step_le E.times_mono (S := C) (g := fun c ↦ if h : c ∈ C then kd c h else 0)
        (k₀ := kin q hqC) (T := t₀ + 3 * ps.δ)
        (by linarith [hkin_le q hqC]) (fun c hc ↦ by simp [hc, hkd_le c hc])
    have hv_k1 : (E.states (kmax + 1) q).view = v := hview_eq_v_succ hqC hkmax_kin (by linarith)
    by_cases hsent2 : (E.states (kmax + 1) q).sentVote2 = true
    · have hinit_f : (E.states (kin q hqC + 1) q).sentVote2 = false := by
        have hs := E.step_valid (kin q hqC); rw [hkin_ev q hqC] at hs
        rcases hs with ⟨_, _, _, hsu⟩; rw [hsu]; simp
      obtain ⟨k₂, hk₂_ge, hk₂_lt, hf, ht⟩ :=
        exists_bool_flip (g := fun k ↦ (E.states k q).sentVote2) (by omega) hinit_f hsent2
      obtain ⟨y, hy⟩ := tetra_sentVote2_flip E hf ht
      have hk₂_t : E.times k₂ ≤ t₀ + 3 * ps.δ :=
        le_trans (E.times_mono (show k₂ ≤ kmax by omega)) hkmax_t
      have hv₂ : (E.states k₂ q).view = v := hview_eq_v hqC (by omega) (by linarith)
      obtain ⟨Q₁, hQ₁, hQ₁v⟩ := tetra_vote2_implies_quorum_vote1 E hy
      obtain ⟨s, hsQ₁, hsF⟩ := blocking_has_correct hres hF
        (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₁)
      obtain ⟨j₁, _, hj₁, hj₁v⟩ := hQ₁v s hsQ₁ hsF
      have hsC : s ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsF⟩
      have hyx : y = x :=
        (tetra_vote1_unique_in_view E hj₁ (hkv1_ev s hsC) (by rw [hj₁v, hv₂, hkv1_v s hsC])).2
      subst hyx
      exact ⟨k₂, hy, hv₂, le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k₂ by omega)),
        hk₂_t⟩
    · have hnot2 : (E.states (kmax + 1) q).sentVote2 = false := by
        cases h : (E.states (kmax + 1) q).sentVote2 <;> simp_all
      have hrcvd1 : ∀ c ∈ C, (E.states (kmax + 1) q).rcvdVote1 c = some ⟨v, x⟩ := by
        intro c hc
        have hcF := (Finset.mem_sdiff.mp hc).2
        have hle : kd c hc < kmax + 1 := by have := hkmax_all c hc; simp [hc] at this; omega
        obtain ⟨e₂, he₂, hve₂⟩ := tetra_rcvd_ge_after_deliver E (·.rcvdVote1) VoteEntry.view
          extV1 hrec_v1 ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
            fun _ _ ↦ rfl, fun _ ↦ rfl⟩ (hkd_ev c hc) rfl rfl rfl hle
        dsimp only at hve₂
        obtain ⟨j₁, hj₁_lt, hj₁_ev, hj₁_v⟩ := tetra_rcvdVote1_auth E hqF hcF he₂
        have hve₂_le : e₂.view ≤ v := by
          have := tetra_view_stays_le E hcF (hstays c hcF) (k := j₁)
            (le_trans (E.times_mono (show j₁ ≤ kmax by omega)) (by linarith))
          omega
        have hve₂_eq : e₂.view = v := by omega
        have he₂_val : e₂.val = x :=
          (tetra_vote1_unique_in_view E hj₁_ev (hkv1_ev c hc)
            (by rw [hj₁_v, hve₂_eq, hkv1_v c hc])).2
        have : e₂ = ⟨v, x⟩ := VoteEntry.ext hve₂_eq he₂_val
        rwa [this] at he₂
      have hpre2 : TetraVote2Pre f (E.states (kmax + 1) q) x :=
        ⟨by omega, hnot2, C, hC_card, fun c hc ↦ by rw [hv_k1]; exact hrcvd1 c hc⟩
      obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_vote2 kmax q x hqF hpre2
      rcases hact with hev2 | hdiff
      · exact ⟨k', hev2, hview_eq_v hqC (by omega) (by linarith),
          le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k' by omega)), by linarith⟩
      · exact absurd ((hview_eq_v hqC (by omega) (by linarith)).trans hv_k1.symm) hdiff
  -- Step 5: Every `q ∈ C` casts `VOTE3(v, x)` by `t₀ + 4 * δ`.
  choose kv2 hkv2_ev hkv2_v hkv2_gst hkv2_le using hvote2_all
  have hvote3_all : ∀ q ∈ C, ∃ k₃, E.events k₃ = .vote3 q x ∧ (E.states k₃ q).view = v ∧
      ps.gst ≤ E.times k₃ ∧ E.times k₃ ≤ t₀ + 4 * ps.δ := by
    intro q hqC
    have hqF := (Finset.mem_sdiff.mp hqC).2
    have hdel : ∀ (c : P) (hc : c ∈ C), ∃ k, kv2 c hc < k ∧
        E.events k = .deliver ⟨c, q, .vote2 ⟨v, x⟩⟩ ∧ E.times k ≤ t₀ + 4 * ps.δ := by
      intro c hc
      have hcF := (Finset.mem_sdiff.mp hc).2
      have hsent : TetraSentAt leader (E.states (kv2 c hc)) (E.events (kv2 c hc))
          ⟨c, q, .vote2 ⟨v, x⟩⟩ := by
        rw [hkv2_ev c hc, TetraSentAt_vote2, hkv2_v c hc]; exact ⟨rfl, rfl⟩
      obtain ⟨k, hgt, hev, ht⟩ := ps.timely_delivery (kv2 c hc) _ (hkv2_gst c hc) hcF hqF hsent
      exact ⟨k, hgt, hev, by linarith [hkv2_le c hc]⟩
    choose kd hkd_gt hkd_ev hkd_le using hdel
    obtain ⟨kmax, hkmax_kin, hkmax_all, hkmax_t⟩ :=
      exists_sup_step_le E.times_mono (S := C) (g := fun c ↦ if h : c ∈ C then kd c h else 0)
        (k₀ := kin q hqC) (T := t₀ + 4 * ps.δ)
        (by linarith [hkin_le q hqC]) (fun c hc ↦ by simp [hc, hkd_le c hc])
    have hv_k1 : (E.states (kmax + 1) q).view = v := hview_eq_v_succ hqC hkmax_kin (by linarith)
    by_cases hsent3 : (E.states (kmax + 1) q).sentVote3 = true
    · have hinit_f : (E.states (kin q hqC + 1) q).sentVote3 = false := by
        have hs := E.step_valid (kin q hqC); rw [hkin_ev q hqC] at hs
        rcases hs with ⟨_, _, _, hsu⟩; rw [hsu]; simp
      obtain ⟨k₃, hk₃_ge, hk₃_lt, hf, ht⟩ :=
        exists_bool_flip (g := fun k ↦ (E.states k q).sentVote3) (by omega) hinit_f hsent3
      obtain ⟨y, hy⟩ := tetra_sentVote3_flip E hf ht
      have hk₃_t : E.times k₃ ≤ t₀ + 4 * ps.δ :=
        le_trans (E.times_mono (show k₃ ≤ kmax by omega)) hkmax_t
      have hv₃ : (E.states k₃ q).view = v := hview_eq_v hqC (by omega) (by linarith)
      obtain ⟨Q₂, hQ₂, hQ₂v⟩ := tetra_vote3_implies_quorum_vote2 E hy
      obtain ⟨s, hsQ₂, hsF⟩ := blocking_has_correct hres hF
        (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₂)
      obtain ⟨j₂, _, hj₂, hj₂v⟩ := hQ₂v s hsQ₂ hsF
      have hsC : s ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsF⟩
      have hyx : y = x :=
        tetra_vote2_same_view_eq E hres hF hj₂ (hkv2_ev s hsC) (by rw [hj₂v, hv₃, hkv2_v s hsC])
      subst hyx
      exact ⟨k₃, hy, hv₃, le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k₃ by omega)),
        hk₃_t⟩
    · have hnot3 : (E.states (kmax + 1) q).sentVote3 = false := by
        cases h : (E.states (kmax + 1) q).sentVote3 <;> simp_all
      have hrcvd2 : ∀ c ∈ C, (E.states (kmax + 1) q).rcvdVote2 c = some ⟨v, x⟩ := by
        intro c hc
        have hcF := (Finset.mem_sdiff.mp hc).2
        have hle : kd c hc < kmax + 1 := by have := hkmax_all c hc; simp [hc] at this; omega
        obtain ⟨e₂, he₂, hve₂⟩ := tetra_rcvd_ge_after_deliver E (·.rcvdVote2) VoteEntry.view
          extV2 hrec_v2 ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
            fun _ _ ↦ rfl, fun _ ↦ rfl⟩ (hkd_ev c hc) rfl rfl rfl hle
        dsimp only at hve₂
        obtain ⟨j₂, hj₂_lt, hj₂_ev, hj₂_v⟩ := tetra_rcvdVote2_auth E hqF hcF he₂
        have hve₂_le : e₂.view ≤ v := by
          have := tetra_view_stays_le E hcF (hstays c hcF) (k := j₂)
            (le_trans (E.times_mono (show j₂ ≤ kmax by omega)) (by linarith))
          omega
        have hve₂_eq : e₂.view = v := by omega
        have he₂_val : e₂.val = x :=
          tetra_vote2_same_view_eq E hres hF hj₂_ev (hkv2_ev c hc)
            (by rw [hj₂_v, hve₂_eq, hkv2_v c hc])
        have : e₂ = ⟨v, x⟩ := VoteEntry.ext hve₂_eq he₂_val
        rwa [this] at he₂
      have hpre3 : TetraVote3Pre f (E.states (kmax + 1) q) x :=
        ⟨by omega, hnot3, C, hC_card, fun c hc ↦ by rw [hv_k1]; exact hrcvd2 c hc⟩
      obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_vote3 kmax q x hqF hpre3
      rcases hact with hev3 | hdiff
      · exact ⟨k', hev3, hview_eq_v hqC (by omega) (by linarith),
          le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k' by omega)), by linarith⟩
      · exact absurd ((hview_eq_v hqC (by omega) (by linarith)).trans hv_k1.symm) hdiff
  -- Step 6: Every `q ∈ C` casts `VOTE4(v, x)` by `t₀ + 5 * δ`.
  choose kv3 hkv3_ev hkv3_v hkv3_gst hkv3_le using hvote3_all
  have hvote4_all : ∀ q ∈ C, ∃ k₄, E.events k₄ = .vote4 q x ∧ (E.states k₄ q).view = v ∧
      ps.gst ≤ E.times k₄ ∧ E.times k₄ ≤ t₀ + 5 * ps.δ := by
    intro q hqC
    have hqF := (Finset.mem_sdiff.mp hqC).2
    have hdel : ∀ (c : P) (hc : c ∈ C), ∃ k, kv3 c hc < k ∧
        E.events k = .deliver ⟨c, q, .vote3 ⟨v, x⟩⟩ ∧ E.times k ≤ t₀ + 5 * ps.δ := by
      intro c hc
      have hcF := (Finset.mem_sdiff.mp hc).2
      have hsent : TetraSentAt leader (E.states (kv3 c hc)) (E.events (kv3 c hc))
          ⟨c, q, .vote3 ⟨v, x⟩⟩ := by
        rw [hkv3_ev c hc, TetraSentAt_vote3, hkv3_v c hc]; exact ⟨rfl, rfl⟩
      obtain ⟨k, hgt, hev, ht⟩ := ps.timely_delivery (kv3 c hc) _ (hkv3_gst c hc) hcF hqF hsent
      exact ⟨k, hgt, hev, by linarith [hkv3_le c hc]⟩
    choose kd hkd_gt hkd_ev hkd_le using hdel
    obtain ⟨kmax, hkmax_kin, hkmax_all, hkmax_t⟩ :=
      exists_sup_step_le E.times_mono (S := C) (g := fun c ↦ if h : c ∈ C then kd c h else 0)
        (k₀ := kin q hqC) (T := t₀ + 5 * ps.δ)
        (by linarith [hkin_le q hqC]) (fun c hc ↦ by simp [hc, hkd_le c hc])
    have hv_k1 : (E.states (kmax + 1) q).view = v := hview_eq_v_succ hqC hkmax_kin (by linarith)
    by_cases hsent4 : (E.states (kmax + 1) q).sentVote4 = true
    · have hinit_f : (E.states (kin q hqC + 1) q).sentVote4 = false := by
        have hs := E.step_valid (kin q hqC); rw [hkin_ev q hqC] at hs
        rcases hs with ⟨_, _, _, hsu⟩; rw [hsu]; simp
      obtain ⟨k₄, hk₄_ge, hk₄_lt, hf, ht⟩ :=
        exists_bool_flip (g := fun k ↦ (E.states k q).sentVote4) (by omega) hinit_f hsent4
      obtain ⟨y, hy⟩ := tetra_sentVote4_flip E hf ht
      have hk₄_t : E.times k₄ ≤ t₀ + 5 * ps.δ :=
        le_trans (E.times_mono (show k₄ ≤ kmax by omega)) hkmax_t
      have hv₄ : (E.states k₄ q).view = v := hview_eq_v hqC (by omega) (by linarith)
      obtain ⟨Q₃, hQ₃, hQ₃v⟩ := tetra_vote4_implies_quorum_vote3 E hy
      obtain ⟨s, hsQ₃, hsF⟩ := blocking_has_correct hres hF
        (le_trans (by rw [blockingSize_eq, quorumSize_eq]; omega) hQ₃)
      obtain ⟨j₃, _, hj₃, hj₃v⟩ := hQ₃v s hsQ₃ hsF
      have hsC : s ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsF⟩
      have hyx : y = x :=
        tetra_vote3_same_view_eq E hres hF hj₃ (hkv3_ev s hsC) (by rw [hj₃v, hv₄, hkv3_v s hsC])
      subst hyx
      exact ⟨k₄, hy, hv₄, le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k₄ by omega)),
        hk₄_t⟩
    · have hnot4 : (E.states (kmax + 1) q).sentVote4 = false := by
        cases h : (E.states (kmax + 1) q).sentVote4 <;> simp_all
      have hrcvd3 : ∀ c ∈ C, (E.states (kmax + 1) q).rcvdVote3 c = some ⟨v, x⟩ := by
        intro c hc
        have hcF := (Finset.mem_sdiff.mp hc).2
        have hle : kd c hc < kmax + 1 := by have := hkmax_all c hc; simp [hc] at this; omega
        obtain ⟨e₂, he₂, hve₂⟩ := tetra_rcvd_ge_after_deliver E (·.rcvdVote3) VoteEntry.view
          extV3 hrec_v3 ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
            fun _ _ ↦ rfl, fun _ ↦ rfl⟩ (hkd_ev c hc) rfl rfl rfl hle
        dsimp only at hve₂
        obtain ⟨j₃, hj₃_lt, hj₃_ev, hj₃_v⟩ := tetra_rcvdVote3_auth E hqF hcF he₂
        have hve₂_le : e₂.view ≤ v := by
          have := tetra_view_stays_le E hcF (hstays c hcF) (k := j₃)
            (le_trans (E.times_mono (show j₃ ≤ kmax by omega)) (by linarith))
          omega
        have hve₂_eq : e₂.view = v := by omega
        have he₂_val : e₂.val = x :=
          tetra_vote3_same_view_eq E hres hF hj₃_ev (hkv3_ev c hc)
            (by rw [hj₃_v, hve₂_eq, hkv3_v c hc])
        have : e₂ = ⟨v, x⟩ := VoteEntry.ext hve₂_eq he₂_val
        rwa [this] at he₂
      have hpre4 : TetraVote4Pre f (E.states (kmax + 1) q) x :=
        ⟨by omega, hnot4, C, hC_card, fun c hc ↦ by rw [hv_k1]; exact hrcvd3 c hc⟩
      obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_vote4 kmax q x hqF hpre4
      rcases hact with hev4 | hdiff
      · exact ⟨k', hev4, hview_eq_v hqC (by omega) (by linarith),
          le_trans (hkin_gst q hqC) (E.times_mono (show kin q hqC ≤ k' by omega)), by linarith⟩
      · exact absurd ((hview_eq_v hqC (by omega) (by linarith)).trans hv_k1.symm) hdiff
  -- Step 7: Every `q ∈ C` receives `VOTE4(v, x)` from all `c ∈ C` by `t₀ + 6 * δ` and decides.
  choose kv4 hkv4_ev hkv4_v hkv4_gst hkv4_le using hvote4_all
  intro q hqF
  have hqC : q ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqF⟩
  have hdel : ∀ (c : P) (hc : c ∈ C), ∃ k, kv4 c hc < k ∧
      E.events k = .deliver ⟨c, q, .vote4 ⟨v, x⟩⟩ ∧ E.times k ≤ t₀ + 6 * ps.δ := by
    intro c hc
    have hcF := (Finset.mem_sdiff.mp hc).2
    have hsent : TetraSentAt leader (E.states (kv4 c hc)) (E.events (kv4 c hc))
        ⟨c, q, .vote4 ⟨v, x⟩⟩ := by
      rw [hkv4_ev c hc, TetraSentAt_vote4, hkv4_v c hc]; exact ⟨rfl, rfl⟩
    obtain ⟨k, hgt, hev, ht⟩ := ps.timely_delivery (kv4 c hc) _ (hkv4_gst c hc) hcF hqF hsent
    exact ⟨k, hgt, hev, by linarith [hkv4_le c hc]⟩
  choose kd hkd_gt hkd_ev hkd_le using hdel
  obtain ⟨kmax, hkmax_kin, hkmax_all, hkmax_t⟩ :=
    exists_sup_step_le E.times_mono (S := C) (g := fun c ↦ if h : c ∈ C then kd c h else 0)
      (k₀ := kin q hqC) (T := t₀ + 6 * ps.δ)
      (by linarith [hkin_le q hqC]) (fun c hc ↦ by simp [hc, hkd_le c hc])
  have hv_k1 : (E.states (kmax + 1) q).view = v := hview_eq_v_succ hqC hkmax_kin (by linarith)
  by_cases hdec : (E.states (kmax + 1) q).decidedInView = true
  · have hinit_f : (E.states (kin q hqC + 1) q).decidedInView = false := by
      have hs := E.step_valid (kin q hqC); rw [hkin_ev q hqC] at hs
      rcases hs with ⟨_, _, _, hsu⟩; rw [hsu]; simp
    obtain ⟨kd', _, _, hf, ht⟩ :=
      exists_bool_flip (g := fun k ↦ (E.states k q).decidedInView) (by omega) hinit_f hdec
    obtain ⟨y, hy⟩ := tetra_decidedInView_flip E hf ht
    exact ⟨y, (E.states kd' q).view, kd', hy, rfl⟩
  · have hnotd : (E.states (kmax + 1) q).decidedInView = false := by
      cases h : (E.states (kmax + 1) q).decidedInView <;> simp_all
    have hrcvd4 : ∀ c ∈ C, (E.states (kmax + 1) q).rcvdVote4 c = some ⟨v, x⟩ := by
      intro c hc
      have hcF := (Finset.mem_sdiff.mp hc).2
      have hle : kd c hc < kmax + 1 := by have := hkmax_all c hc; simp [hc] at this; omega
      obtain ⟨e₂, he₂, hve₂⟩ := tetra_rcvd_ge_after_deliver E (·.rcvdVote4) VoteEntry.view
        extV4 hrec_v4 ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
          fun _ _ ↦ rfl, fun _ ↦ rfl⟩ (hkd_ev c hc) rfl rfl rfl hle
      dsimp only at hve₂
      obtain ⟨j₄, hj₄_lt, hj₄_ev, hj₄_v⟩ := tetra_rcvdVote4_auth E hqF hcF he₂
      have hve₂_le : e₂.view ≤ v := by
        have := tetra_view_stays_le E hcF (hstays c hcF) (k := j₄)
          (le_trans (E.times_mono (show j₄ ≤ kmax by omega)) (by linarith))
        omega
      have hve₂_eq : e₂.view = v := by omega
      have he₂_val : e₂.val = x :=
        tetra_vote4_same_view_eq E hres hF hj₄_ev (hkv4_ev c hc)
          (by rw [hj₄_v, hve₂_eq, hkv4_v c hc])
      have : e₂ = ⟨v, x⟩ := VoteEntry.ext hve₂_eq he₂_val
      rwa [this] at he₂
    have hpred : TetraDecidePre f (E.states (kmax + 1) q) x :=
      ⟨by omega, hnotd, C, hC_card, fun c hc ↦ by rw [hv_k1]; exact hrcvd4 c hc⟩
    obtain ⟨k', hk'_gt, hk'_t, hact⟩ := E.prompt_decide kmax q x hqF hpred
    rcases hact with hevd | hdiff
    · exact ⟨x, (E.states k' q).view, k', hevd, rfl⟩
    · exact absurd ((hview_eq_v hqC (by omega) (by linarith)).trans hv_k1.symm) hdiff

end TetraLiveness

end Papers.arxiv_2606_03754
