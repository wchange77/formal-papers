module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Bammert, Annalisa Cimatti, Orestis
   Alpos, Giuliano Losa, Christian Cachin, "Monotone Erasure Codes", arXiv:2605.22426 (v1),
   https://arxiv.org/abs/2605.22426v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22426.ByzantineQuorums

/-!
# General Asynchronous Verifiable Information Dispersal (`GAVID`)

This module formalizes Sections 8.2–8.4 (core dispersal and retrieval protocols and security
analysis) of Vivien Bammert, Annalisa Cimatti, Orestis Alpos, Giuliano Losa, and Christian
Cachin, *"Monotone Erasure Codes"*, `arXiv:2605.22426v1`, under standard Lean axioms. Complexity
identities, Merkle-authenticated `GAVID-H`, and Section 8.5 Byzantine reliable broadcast are
formalized in `Papers.arxiv_2605_22426.GavidMerkleBroadcast`.

## Main declarations

* `Papers.arxiv_2605_22426.DisperseOutcome`, `Papers.arxiv_2605_22426.DispersalRun`,
  `Papers.arxiv_2605_22426.IsGavidScheme`: Definition 9 (Termination, Agreement, Availability,
  Correctness) over asynchronous executions with authenticated channels and admissible fault sets.
* `Papers.arxiv_2605_22426.GavidProtocol`, `Papers.arxiv_2605_22426.GavidExec`,
  `Papers.arxiv_2605_22426.exists_gavidExec_honest`,
  `Papers.arxiv_2605_22426.exists_gavidExec_byzantine`: operational model of Algorithms 3 and 4
  (`Disperse` and `Retrieve`) with fair honest and Byzantine adversary execution witnesses.
* `Papers.arxiv_2605_22426.gavid_ready_unique_verifyVec`,
  `Papers.arxiv_2605_22426.gavid_isGavidScheme_on_trace`,
  `Papers.arxiv_2605_22426.gavid_isGavidScheme`,
  `Papers.arxiv_2605_22426.linearGavidProtocol`,
  `Papers.arxiv_2605_22426.linearGavid_isGavidScheme`: Lemma 12 (`D^i = D^j` without hash
  injectivity) and Theorem 13 (`GAVID` implements `IsGavidScheme`, including trace-level
  collision-freedom).
* `Papers.arxiv_2605_22426.gavid_quorum_only_incomplete_counterexample`: explicit `n = 4, f = 1`
  counterexample over `ZMod 5` showing that completeness only for `𝒬` fails GAVID Availability
  when retrieving from a 2-server kernel in `kernelSystem 𝒬`.

## Source correspondence

* Section 8.2, Definition 9 (lines 1833–1858): `DispersalRun`,
  `IsGavidScheme`.
* Section 8.3, Algorithms 3 and 4 (`\label{alg:disperse}`, lines
  1860–1975): `GavidProtocol`, `GavidExec`, `GavidExec.retrieveFile`, `exists_gavidExec_honest`,
  `exists_gavidExec_byzantine`.
* Section 8.4, Lemma 12 (`\label{Lemma: D^i=D^j}`, lines
  1979–1990) and Theorem 13 (`\label{theo:GAVID}`, lines 1993–2026):
  `gavid_ready_unique_verifyVec`, `gavid_isGavidScheme_on_trace`, `gavid_isGavidScheme`,
  `linearGavid_isGavidScheme`, `gavid_quorum_only_incomplete_counterexample`.

## Formalization Notes

* In `arXiv:2605.22426v1`, Section 8.4 (page 20, line 1994) states *"Given an [m,k]-linear
  monotone erasure code for a quorum system 𝒬, GAVID is a general asynchronous verifiable
  information dispersal scheme for 𝒬"*, whereas Sections 8.2–8.3 (lines 1809, 1814, 1862) specify
  a monotone erasure code complete for `𝓚 = kernelSystem 𝒬`.
  `gavid_quorum_only_incomplete_counterexample` exhibits an explicit `[4, 3]` Reed–Solomon code
  over `ZMod 5` on `Fin 4` (`f = 1, q = 3`) complete for `𝒬` that fails Availability on an honest
  2-server kernel in `kernelSystem 𝒬`, whereas `linearGavid_isGavidScheme` holds unconditionally
  under `C.IsComplete (kernelSystem 𝒬)`.
-/

public section

namespace Papers.arxiv_2605_22426

open scoped Matrix

/-! ### Section 8.2: Abstract GAVID specification (Definition 9) -/

/-- Outcome of the dispersal protocol at an honest server. -/
inductive DisperseOutcome : Type
  /-- Terminated and stored verification data together with a valid fragment. -/
  | stored
  /-- Explicitly aborted after detecting an inconsistent dealer encoding. -/
  | aborted
  /-- Failed to terminate dispersal within the modeled schedule. -/
  | pending
  deriving DecidableEq

/-- Fair execution summary for dispersal and retrieval over server set `P` and files `File`. -/
structure DispersalRun (P File : Type*) where
  /-- Admissible set of corrupted servers (`IsAdmissibleFaultSet ℱ corrupted`). -/
  corrupted : Set P
  /-- Designated dealer server initiating dispersal. -/
  dealer : P
  /-- Input file held by the dealer. -/
  dealerInput : File
  /-- Dispersal outcome observed at each server. -/
  disperseOutcome : P → DisperseOutcome
  /-- Retrieval output observed when an honest server invokes retrieval. -/
  retrieveOutput : P → Option File

/-- A GAVID scheme satisfies Termination, Agreement, Availability, and Correctness with respect to
quorum system `𝒬`, fail-prone system `ℱ`, and `kernelSystem 𝒬`. -/
@[expose]
def IsGavidScheme {P File : Type*} (𝒬 ℱ : Set (Set P))
    (ValidRun : DispersalRun P File → Prop) : Prop :=
  ∀ r, ValidRun r → IsAdmissibleFaultSet ℱ r.corrupted →
    (r.dealer ∉ r.corrupted → ∀ p ∉ r.corrupted, r.disperseOutcome p = .stored) ∧
    ((∃ p ∉ r.corrupted, r.disperseOutcome p = .stored) →
      ∀ q ∉ r.corrupted, r.disperseOutcome q = .stored) ∧
    ((∃ K ∈ kernelSystem 𝒬, K ⊆ Set.univ \ r.corrupted ∧
        ∀ p ∈ K, r.disperseOutcome p = .stored) →
      ∀ q ∉ r.corrupted, (r.retrieveOutput q).isSome) ∧
    ((∃ K ∈ kernelSystem 𝒬, K ⊆ Set.univ \ r.corrupted ∧
        ∀ p ∈ K, r.disperseOutcome p = .stored) →
      ∃ f₀ : File,
        (r.dealer ∉ r.corrupted → f₀ = r.dealerInput) ∧
        (∀ q ∉ r.corrupted, ∀ f', r.retrieveOutput q = some f' → f₀ = f'))

/-! ### Section 8.3: Operational model of Protocol `GAVID` (Algorithms 3 & 4) -/

/-- A monotone erasure code has monotone decoding when every superset of a sufficient set decodes
every encoded file to the same file. -/
@[expose]
def MonotoneErasureCode.IsMonotoneDecoding {P File : Type*} {Frag : P → Type*}
    (C : MonotoneErasureCode P File Frag) : Prop :=
  ∀ {B S : Set P}, C.IsSufficient B → B ⊆ S → ∀ f : File,
    C.decode (restrictFragments (C.encode f) S) = some f

/-- Every `[m, k]`-linear monotone erasure code automatically satisfies `IsMonotoneDecoding`. -/
theorem LinearMonotoneErasureCode.isMonotoneDecoding {F P : Type*} [Field F] {k m : ℕ}
    (C : LinearMonotoneErasureCode F P k m) : C.toMonotoneErasureCode.IsMonotoneDecoding :=
  fun {_B _S} hB hsub f ↦ LinearMonotoneErasureCode.IsSufficient.mono hsub hB f

/-- Protocol instance of `GAVID`: quorum/fail-prone systems `(𝒬, ℱ)`, monotone erasure code `C`,
node-indexed digest map `H`, dealer, and dealer input file. -/
structure GavidProtocol (P File Digest : Type*) (Frag : P → Type*) where
  /-- Byzantine quorum family `𝒬`. -/
  quorums : Set (Set P)
  /-- Fail-prone system `ℱ`. -/
  failProne : Set (Set P)
  /-- Underlying monotone erasure code `C`. -/
  code : MonotoneErasureCode P File Frag
  /-- Node-indexed digest function `H p : Option (Frag p) → Digest`. -/
  hash : ∀ p : P, Option (Frag p) → Digest
  /-- Designated dealer server. -/
  dealer : P
  /-- Input file held by the dealer. -/
  dealerInput : File

/-- Verification vector `D = [H(g₁), ..., H(gₙ)]` associated with a file `f`. -/
@[expose]
def GavidProtocol.verifyVec {P File Digest : Type*} {Frag : P → Type*}
    (proto : GavidProtocol P File Digest Frag) (f : File) : P → Digest :=
  fun p ↦ proto.hash p (proto.code.encode f p)

/-- Coordinate evaluation of `GavidProtocol.verifyVec`. -/
@[simp]
theorem GavidProtocol.verifyVec_apply {P File Digest : Type*} {Frag : P → Type*}
    (proto : GavidProtocol P File Digest Frag) (f : File) (p : P) :
    proto.verifyVec f p = proto.hash p (proto.code.encode f p) := rfl

/-- Causal trace of `GAVID` `Disperse` and `Retrieve` over authenticated fair channels. -/
structure GavidExec {P File Digest : Type*} {Frag : P → Type*}
    (proto : GavidProtocol P File Digest Frag) where
  /-- Admissible set of corrupted servers controlled by the adversary. -/
  corrupted : Set P
  /-- Admissibility of `corrupted` under `proto.failProne`. -/
  corrupted_admissible : IsAdmissibleFaultSet proto.failProne corrupted
  /-- Causal step index when honest server `p` broadcasts `(echo, D, g p)`. -/
  echoSentAt : P → (P → Digest) → (∀ s : P, Option (Frag s)) → Option ℕ
  /-- At most one `echo` is ever sent by an honest server. -/
  honest_echo_unique : ∀ p ∉ corrupted, ∀ D₁ g₁ t₁ D₂ g₂ t₂,
    echoSentAt p D₁ g₁ = some t₁ → echoSentAt p D₂ g₂ = some t₂ → D₁ = D₂ ∧ g₁ p = g₂ p
  /-- Fair delivery of an honest dealer's `send` triggers every honest server's `echo`. -/
  fair_dealer_send : proto.dealer ∉ corrupted → ∀ p ∉ corrupted,
    ∃ t, echoSentAt p (proto.verifyVec proto.dealerInput)
      (proto.code.encode proto.dealerInput) = some t
  /-- Subset `E_i[D]` of accepted `echo` senders at honest server `i`. -/
  echoAccepted : P → (P → Digest) → Set P
  /-- Fragment stored in `A_i[D]` for sender `s`. -/
  acceptedFrag : P → (P → Digest) → (s : P) → Option (Frag s)
  /-- Valid digest invariant for `echoAccepted`. -/
  echoAccepted_valid : ∀ p ∉ corrupted, ∀ D s, s ∈ echoAccepted p D →
    proto.hash s (acceptedFrag p D s) = D s
  /-- Authenticated fair delivery of honest `echo` messages. -/
  echoAccepted_honest_iff : ∀ p ∉ corrupted, ∀ s ∉ corrupted, ∀ D,
    s ∈ echoAccepted p D ↔ ∃ g t, echoSentAt s D g = some t
  /-- Causal step at which honest server `p` broadcasts `(ready, D, g_bar)`. -/
  readySentAt : P → (P → Digest) → (∀ s : P, Option (Frag s)) → Option ℕ
  /-- Every `(ready, D, g)` sent by an honest server passes `H p (g p) = D p`. -/
  honest_ready_valid : ∀ p ∉ corrupted, ∀ D g t,
    readySentAt p D g = some t → proto.hash p (g p) = D p
  /-- Subset `R_i[D]` of accepted `ready` senders at honest server `i`. -/
  readyAccepted : P → (P → Digest) → Set P
  /-- Valid digest invariant for `readyAccepted`. -/
  readyAccepted_valid : ∀ p ∉ corrupted, ∀ D s, s ∈ readyAccepted p D →
    proto.hash s (acceptedFrag p D s) = D s
  /-- Authenticated fair delivery of honest `ready` messages. -/
  readyAccepted_honest_iff : ∀ p ∉ corrupted, ∀ s ∉ corrupted, ∀ D,
    s ∈ readyAccepted p D ↔ ∃ g t, readySentAt s D g = some t
  /-- Causal trigger for sending `ready`: either a quorum of `echo`s or a kernel of strictly
  earlier honest `ready`s, together with a valid re-encoded file `fbar`. -/
  readySent_trigger : ∀ p ∉ corrupted, ∀ D g t,
    readySentAt p D g = some t →
    ∃ fbar : File, proto.verifyVec fbar = D ∧ g p = proto.code.encode fbar p ∧
      ((∃ Q ∈ proto.quorums, Q ⊆ echoAccepted p D) ∨
        (∃ K ∈ kernelSystem proto.quorums,
          ∀ s ∈ K, s ∈ readyAccepted p D ∧
            (s ∉ corrupted → ∃ g' t', t' < t ∧ readySentAt s D g' = some t')))
  /-- Fair `ready` emission rule upon receiving a quorum of `echo`s or kernel of `ready`s. -/
  fair_ready_rule : ∀ p ∉ corrupted, ∀ D,
    ((∃ Q ∈ proto.quorums, Q ⊆ echoAccepted p D) ∨
      (∃ K ∈ kernelSystem proto.quorums, K ⊆ readyAccepted p D)) →
    (∃ fbar : File, proto.code.decode (fun l ↦
        if l ∈ echoAccepted p D ∪ readyAccepted p D then acceptedFrag p D l else none) =
        some fbar ∧ proto.verifyVec fbar = D) →
    ∃ g t, readySentAt p D g = some t
  /-- Stored `(D, g_p)` pair upon completing dispersal. -/
  storedPair : (p : P) → Option ((P → Digest) × Option (Frag p))
  /-- Honest server `p` stores `(D, g_p)` only after a reliable set of `ready`s and sending
  `ready` for `D`. -/
  storedPair_spec : ∀ p ∉ corrupted, ∀ D gp,
    storedPair p = some (D, gp) →
    IsReliableSet proto.quorums proto.failProne (readyAccepted p D) ∧
      ∃ g t, readySentAt p D g = some t ∧ g p = gp
  /-- Fair completion: a reliable set of `ready`s together with `ready` sent yields storage. -/
  fair_store : ∀ p ∉ corrupted, ∀ D g t,
    IsReliableSet proto.quorums proto.failProne (readyAccepted p D) →
    readySentAt p D g = some t → (storedPair p).isSome
  /-- Fragments collected by honest retriever `q` during retrieval for verification vector `D`. -/
  retrieveFrag : P → (P → Digest) → (l : P) → Option (Frag l)
  /-- Subset of servers from which honest retriever `q` accepted valid fragments for `D`. -/
  retrieveSet : P → (P → Digest) → Set P
  /-- Digest validity for fragments accepted during retrieval. -/
  retrieveSet_valid : ∀ q ∉ corrupted, ∀ D l, l ∈ retrieveSet q D →
    proto.hash l (retrieveFrag q D l) = D l
  /-- Authenticated delivery during retrieval for honest senders. -/
  retrieveSet_honest_auth : ∀ q ∉ corrupted, ∀ l ∉ corrupted, ∀ D,
    l ∈ retrieveSet q D → storedPair l = some (D, retrieveFrag q D l)
  /-- Verification vector `D` selected by honest retriever `q` once a kernel is reached. -/
  retrieveChosen : P → Option (P → Digest)
  /-- Fair retrieval trigger: if an honest kernel stored `D`, every honest retriever selects some
  `D_ch` whose accepted set contains a kernel. -/
  retrieveChosen_spec : ∀ q ∉ corrupted,
    ((∃ D, ∃ K ∈ kernelSystem proto.quorums, K ⊆ Set.univ \ corrupted ∧
        ∀ l ∈ K, ∃ gl, storedPair l = some (D, gl)) →
      (retrieveChosen q).isSome) ∧
    (∀ D, retrieveChosen q = some D → ∃ K ∈ kernelSystem proto.quorums, K ⊆ retrieveSet q D)

/-- File reconstructed by server `q` during retrieval upon selecting `retrieveChosen q`. -/
@[expose]
noncomputable def GavidExec.retrieveFile {P File Digest : Type*} {Frag : P → Type*}
    {proto : GavidProtocol P File Digest Frag} (ex : GavidExec proto) (q : P) : Option File :=
  match ex.retrieveChosen q with
  | none => none
  | some D => proto.code.decode (fun l ↦
      if l ∈ ex.retrieveSet q D then ex.retrieveFrag q D l else none)

/-- Dispersal outcome of server `p` in `ex`. -/
@[expose]
def GavidExec.disperseOutcome {P File Digest : Type*} {Frag : P → Type*}
    {proto : GavidProtocol P File Digest Frag} (ex : GavidExec proto) (p : P) : DisperseOutcome :=
  if (ex.storedPair p).isSome then .stored else .pending

/-- Server `p` has dispersal outcome `.stored` in `ex` iff `(ex.storedPair p).isSome`. -/
@[simp]
theorem GavidExec.disperseOutcome_eq_stored_iff {P File Digest : Type*} {Frag : P → Type*}
    {proto : GavidProtocol P File Digest Frag} (ex : GavidExec proto) (p : P) :
    ex.disperseOutcome p = .stored ↔ (ex.storedPair p).isSome := by
  dsimp [GavidExec.disperseOutcome]
  split_ifs with h <;> simp [h]

/-- Projects a concrete `GavidExec proto` execution to an abstract `DispersalRun P File`. -/
@[expose]
noncomputable def GavidExec.toDispersalRun {P File Digest : Type*} {Frag : P → Type*}
    {proto : GavidProtocol P File Digest Frag} (ex : GavidExec proto) : DispersalRun P File where
  corrupted := ex.corrupted
  dealer := proto.dealer
  dealerInput := proto.dealerInput
  disperseOutcome := ex.disperseOutcome
  retrieveOutput := ex.retrieveFile

private noncomputable def mkUniformHonestExec {P File Digest : Type*} {Frag : P → Type*} [Finite P]
    (proto : GavidProtocol P File Digest Frag)
    (hBQS : IsByzantineQuorumSystem proto.quorums proto.failProne)
    {B : Set P} (hB : IsAdmissibleFaultSet proto.failProne B)
    (R : Set P) (K : Set P) (hK : K ∈ kernelSystem proto.quorums) (hKR : K ⊆ R)
    (hRhon : R ⊆ Set.univ \ B) : GavidExec proto := by
  classical
  let D₀ : P → Digest := proto.verifyVec proto.dealerInput
  let g₀ : ∀ p : P, Option (Frag p) := proto.code.encode proto.dealerInput
  have hHonRel : IsReliableSet proto.quorums proto.failProne (Set.univ \ B) :=
    isReliableSet_compl_of_subset hBQS hB
  have hQhonest : ∃ Q ∈ proto.quorums, Q ⊆ Set.univ \ B := by
    rcases hBQS.exists_quorum_disjoint hB with ⟨Q, hQ, hdisj⟩
    exact ⟨Q, hQ, fun p hpQ ↦ ⟨trivial, fun hpB ↦ Set.disjoint_left.mp hdisj hpB hpQ⟩⟩
  exact
    { corrupted := B
      corrupted_admissible := hB
      echoSentAt := fun p D g ↦ if p ∉ B ∧ D = D₀ ∧ g = g₀ then some 0 else none
      honest_echo_unique := fun p _ D₁ g₁ _ D₂ g₂ _ h₁ h₂ ↦ by
        by_cases c₁ : p ∉ B ∧ D₁ = D₀ ∧ g₁ = g₀
        · by_cases c₂ : p ∉ B ∧ D₂ = D₀ ∧ g₂ = g₀
          · exact ⟨c₁.2.1.trans c₂.2.1.symm, by rw [c₁.2.2, c₂.2.2]⟩
          · simp [c₂] at h₂
        · simp [c₁] at h₁
      fair_dealer_send := fun _ p hp ↦ ⟨0, by simp [hp, D₀, g₀]⟩
      echoAccepted := fun _ D ↦ if D = D₀ then Set.univ \ B else ∅
      acceptedFrag := fun _ _ s ↦ g₀ s
      echoAccepted_valid := fun p _ D s hs ↦ by
        split_ifs at hs with hD
        · rw [hD]; rfl
        · cases hs
      echoAccepted_honest_iff := fun p _ s hs D ↦ by
        by_cases hD : D = D₀
        · subst hD
          simp only [ite_true, Set.mem_sdiff, Set.mem_univ, true_and]
          exact ⟨fun hsb ↦ ⟨g₀, 0, by simp [hsb]⟩, fun _ ↦ hs⟩
        · simp only [hD, ite_false, Set.mem_empty_iff_false, false_iff, not_exists]
          intro g t h
          split_ifs at h with c
          exact c.2.1
      readySentAt := fun p D g ↦ if p ∉ B ∧ D = D₀ ∧ g = g₀ then some 1 else none
      honest_ready_valid := fun p _ D g t h ↦ by
        split_ifs at h with c
        rw [c.2.1, c.2.2]; rfl
      readyAccepted := fun _ D ↦ if D = D₀ then Set.univ \ B else ∅
      readyAccepted_valid := fun p _ D s hs ↦ by
        split_ifs at hs with hD
        · rw [hD]; rfl
        · cases hs
      readyAccepted_honest_iff := fun p _ s hs D ↦ by
        by_cases hD : D = D₀
        · subst hD
          simp only [ite_true, Set.mem_sdiff, Set.mem_univ, true_and]
          exact ⟨fun hsb ↦ ⟨g₀, 1, by simp [hsb]⟩, fun _ ↦ hs⟩
        · simp only [hD, ite_false, Set.mem_empty_iff_false, false_iff, not_exists]
          intro g t h
          split_ifs at h with c
          exact c.2.1
      readySent_trigger := fun p _ D g t h ↦ by
        by_cases c : p ∉ B ∧ D = D₀ ∧ g = g₀
        · refine ⟨proto.dealerInput, c.2.1.symm, by rw [c.2.2], Or.inl ?_⟩
          rcases hQhonest with ⟨Q, hQ, hQsub⟩
          exact ⟨Q, hQ, by simpa [c.2.1] using hQsub⟩
        · simp [c] at h
      fair_ready_rule := fun p hp D htrig _ ↦ by
        rcases htrig with ⟨Q, hQ, hQsub⟩ | ⟨K', hK', hK'sub⟩
        · by_cases hD : D = D₀
          · subst hD; exact ⟨g₀, 1, by simp [hp]⟩
          · exfalso
            exact (hBQS.nonempty_of_mem_quorum hQ).ne_empty
              (Set.eq_empty_of_subset (by simpa [hD] using hQsub) rfl)
        · by_cases hD : D = D₀
          · subst hD; exact ⟨g₀, 1, by simp [hp]⟩
          · exfalso
            have hK'empty : K' = ∅ := Set.eq_empty_of_subset (by simpa [hD] using hK'sub) rfl
            rcases hBQS.quorum_nonempty with ⟨Q', hQ'⟩
            rcases (hK'empty ▸ hK').prop Q' hQ' with ⟨x, hx, _⟩
            exact hx
      storedPair := fun p ↦ if p ∉ B then some (D₀, g₀ p) else none
      storedPair_spec := fun p hp D gp h ↦ by
        simp only [hp, not_false_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨by simpa using hHonRel, g₀, 1, by simp [hp], rfl⟩
      fair_store := fun p hp _ _ _ _ _ ↦ by simp [hp]
      retrieveFrag := fun _ _ l ↦ g₀ l
      retrieveSet := fun _ D ↦ if D = D₀ then R else ∅
      retrieveSet_valid := fun _ _ D l hl ↦ by
        split_ifs at hl with hD
        · rw [hD]; rfl
        · cases hl
      retrieveSet_honest_auth := fun _ _ l _ D hmem ↦ by
        split_ifs at hmem with hD
        · subst hD; simp [(hRhon hmem).2]
        · cases hmem
      retrieveChosen := fun _ ↦ some D₀
      retrieveChosen_spec := fun _ _ ↦ ⟨fun _ ↦ rfl, fun D hD ↦ by
        rcases Option.some.inj hD with rfl
        exact ⟨K, hK, by simpa using hKR⟩⟩ }

/-- Fair `GavidExec` witness delivering all honest messages in two causal rounds and storing the
dealer's encoded fragments at every uncorrupted server. -/
theorem exists_gavidExec_honest {P File Digest : Type*} {Frag : P → Type*} [Finite P]
    (proto : GavidProtocol P File Digest Frag)
    (hBQS : IsByzantineQuorumSystem proto.quorums proto.failProne)
    {B : Set P} (hB : IsAdmissibleFaultSet proto.failProne B) :
    ∃ ex : GavidExec proto, ex.corrupted = B ∧
      (∀ p ∉ B, ex.storedPair p =
          some (proto.verifyVec proto.dealerInput, proto.code.encode proto.dealerInput p) ∧
        ex.disperseOutcome p = .stored) := by
  rcases hBQS.exists_quorum_disjoint hB with ⟨Q, hQ, hdisj⟩
  have hQsub : Q ⊆ Set.univ \ B :=
    fun p hpQ ↦ ⟨trivial, fun hpB ↦ Set.disjoint_left.mp hdisj hpB hpQ⟩
  rcases exists_kernel_subset_of_mem_quorum hBQS hQ with ⟨K, hK, hKQ⟩
  refine ⟨mkUniformHonestExec proto hBQS hB (Set.univ \ B) K hK (hKQ.trans hQsub)
    Set.Subset.rfl, rfl, ?_⟩
  intro p hp
  simp [mkUniformHonestExec, GavidExec.disperseOutcome, hp]

/-- Fair `GavidExec` witness for a corrupted dealer in which the dealer sends nothing and no honest
server stores any fragment. -/
theorem exists_gavidExec_byzantine {P File Digest : Type*} {Frag : P → Type*}
    (proto : GavidProtocol P File Digest Frag)
    {B : Set P} (hB : IsAdmissibleFaultSet proto.failProne B) (hdealer : proto.dealer ∈ B)
    (hBQS : IsByzantineQuorumSystem proto.quorums proto.failProne) :
    ∃ ex : GavidExec proto, ex.corrupted = B ∧ ∀ p ∉ B, ex.storedPair p = none := by
  have hQne : ∀ Q ∈ proto.quorums, Q.Nonempty := fun _ hQ ↦ hBQS.nonempty_of_mem_quorum hQ
  have hKne : ∀ K ∈ kernelSystem proto.quorums, K.Nonempty := fun K hK ↦ by
    rcases hBQS.quorum_nonempty with ⟨Q, hQ⟩
    rcases hK.prop Q hQ with ⟨p, hpK, _⟩
    exact ⟨p, hpK⟩
  refine ⟨{
    corrupted := B
    corrupted_admissible := hB
    echoSentAt := fun _ _ _ ↦ none
    honest_echo_unique := fun _ _ _ _ _ _ _ _ h₁ _ ↦ by cases h₁
    fair_dealer_send := fun hnd _ _ ↦ absurd hdealer hnd
    echoAccepted := fun _ _ ↦ ∅
    acceptedFrag := fun _ _ _ ↦ none
    echoAccepted_valid := fun _ _ _ _ hs ↦ by cases hs
    echoAccepted_honest_iff := fun _ _ _ _ _ ↦ by simp
    readySentAt := fun _ _ _ ↦ none
    honest_ready_valid := fun _ _ _ _ _ h ↦ by cases h
    readyAccepted := fun _ _ ↦ ∅
    readyAccepted_valid := fun _ _ _ _ hs ↦ by cases hs
    readyAccepted_honest_iff := fun _ _ _ _ _ ↦ by simp
    readySent_trigger := fun _ _ _ _ _ h ↦ by cases h
    fair_ready_rule := fun _ _ _ htrig _ ↦ by
      rcases htrig with ⟨Q, hQ, hQsub⟩ | ⟨K, hK, hKsub⟩
      · exact absurd (Set.eq_empty_of_subset hQsub rfl) (hQne Q hQ).ne_empty
      · exact absurd (Set.eq_empty_of_subset hKsub rfl) (hKne K hK).ne_empty
    storedPair := fun _ ↦ none
    storedPair_spec := fun _ _ _ _ h ↦ by cases h
    fair_store := fun _ _ _ _ _ _ h ↦ by cases h
    retrieveFrag := fun _ _ _ ↦ none
    retrieveSet := fun _ _ ↦ ∅
    retrieveSet_valid := fun _ _ _ _ hl ↦ by cases hl
    retrieveSet_honest_auth := fun _ _ _ _ _ hmem ↦ by cases hmem
    retrieveChosen := fun _ ↦ none
    retrieveChosen_spec := fun _ _ ↦
      ⟨fun ⟨_, K, hK, _, hl⟩ ↦ (by
        rcases hKne K hK with ⟨p, hp⟩
        rcases hl p hp with ⟨_, hst⟩
        cases hst),
      fun _ h ↦ by cases h⟩
  }, rfl, fun _ _ ↦ rfl⟩

/-! ### Section 8.4: Lemma 12 and Theorem 13 (`GAVID` security proof) -/

/-- Uniqueness of verification vectors (`D₁ = D₂`) across honest `ready` messages, proved without
hash injectivity by strong induction on causal step indices. -/
theorem gavid_ready_unique_verifyVec {P File Digest : Type*} {Frag : P → Type*}
    {proto : GavidProtocol P File Digest Frag}
    (hBQS : IsByzantineQuorumSystem proto.quorums proto.failProne)
    (ex : GavidExec proto)
    {p₁ p₂ : P} (hp₁ : p₁ ∉ ex.corrupted) (hp₂ : p₂ ∉ ex.corrupted)
    {D₁ D₂ : P → Digest} {g₁ g₂ : ∀ s : P, Option (Frag s)} {t₁ t₂ : ℕ}
    (hr₁ : ex.readySentAt p₁ D₁ g₁ = some t₁)
    (hr₂ : ex.readySentAt p₂ D₂ g₂ = some t₂) :
    D₁ = D₂ := by
  suffices key : ∀ n : ℕ, ∀ (a b : P), a ∉ ex.corrupted → b ∉ ex.corrupted →
      ∀ (Da Db : P → Digest) (ga gb : ∀ s : P, Option (Frag s)) (ta tb : ℕ),
      ta + tb ≤ n → ex.readySentAt a Da ga = some ta → ex.readySentAt b Db gb = some tb →
      Da = Db from
    key (t₁ + t₂) p₁ p₂ hp₁ hp₂ D₁ D₂ g₁ g₂ t₁ t₂ le_rfl hr₁ hr₂
  intro n
  induction n with
  | zero =>
    intro a b ha hb Da Db ga gb ta tb hsum hra hrb
    rcases ex.readySent_trigger a ha Da ga ta hra with ⟨_, _, _, htrigA⟩
    rcases ex.readySent_trigger b hb Db gb tb hrb with ⟨_, _, _, htrigB⟩
    have hEchoA : ∃ Q ∈ proto.quorums, Q ⊆ ex.echoAccepted a Da := by
      rcases htrigA with hQ | ⟨K, hK, hKsub⟩
      · exact hQ
      · rcases exists_honest_of_mem_kernel hBQS ex.corrupted_admissible hK with ⟨s, hsK, hsh⟩
        rcases (hKsub s hsK).2 hsh with ⟨_, t', ht', _⟩
        omega
    have hEchoB : ∃ Q ∈ proto.quorums, Q ⊆ ex.echoAccepted b Db := by
      rcases htrigB with hQ | ⟨K, hK, hKsub⟩
      · exact hQ
      · rcases exists_honest_of_mem_kernel hBQS ex.corrupted_admissible hK with ⟨s, hsK, hsh⟩
        rcases (hKsub s hsK).2 hsh with ⟨_, t', ht', _⟩
        omega
    rcases hEchoA with ⟨Qa, hQa, hQasub⟩
    rcases hEchoB with ⟨Qb, hQb, hQbsub⟩
    rcases hBQS.exists_honest_mem_inter ex.corrupted_admissible hQa hQb with
      ⟨r, ⟨hrQa, hrQb⟩, hrh⟩
    rcases (ex.echoAccepted_honest_iff a ha r hrh Da).mp (hQasub hrQa) with ⟨ga', tA, htA⟩
    rcases (ex.echoAccepted_honest_iff b hb r hrh Db).mp (hQbsub hrQb) with ⟨gb', tB, htB⟩
    exact (ex.honest_echo_unique r hrh Da ga' tA Db gb' tB htA htB).1
  | succ n ih =>
    intro a b ha hb Da Db ga gb ta tb hsum hra hrb
    rcases ex.readySent_trigger a ha Da ga ta hra with ⟨_, _, _, htrigA⟩
    rcases ex.readySent_trigger b hb Db gb tb hrb with ⟨_, _, _, htrigB⟩
    rcases htrigA with ⟨Qa, hQa, hQasub⟩ | ⟨Ka, hKa, hKasub⟩
    · rcases htrigB with ⟨Qb, hQb, hQbsub⟩ | ⟨Kb, hKb, hKbsub⟩
      · rcases hBQS.exists_honest_mem_inter ex.corrupted_admissible hQa hQb with
          ⟨r, ⟨hrQa, hrQb⟩, hrh⟩
        rcases (ex.echoAccepted_honest_iff a ha r hrh Da).mp (hQasub hrQa) with ⟨ga', tA, htA⟩
        rcases (ex.echoAccepted_honest_iff b hb r hrh Db).mp (hQbsub hrQb) with ⟨gb', tB, htB⟩
        exact (ex.honest_echo_unique r hrh Da ga' tA Db gb' tB htA htB).1
      · rcases exists_honest_of_mem_kernel hBQS ex.corrupted_admissible hKb with ⟨s, hsK, hsh⟩
        rcases (hKbsub s hsK).2 hsh with ⟨gb', tb', htb', hrb'⟩
        exact ih a s ha hsh Da Db ga gb' ta tb' (by omega) hra hrb'
    · rcases exists_honest_of_mem_kernel hBQS ex.corrupted_admissible hKa with ⟨s, hsK, hsh⟩
      rcases (hKasub s hsK).2 hsh with ⟨ga', ta', hta', hra'⟩
      exact ih s b hsh hb Da Db ga' gb ta' tb (by omega) hra' hrb

/-- Collision-freedom on a `GavidExec` trace `ex`: no fragment accepted at an honest server during
dispersal, collected at an honest server during retrieval, or arising as an encoded fragment of a
file collides under `proto.hash p` with `proto.verifyVec f p`. -/
@[expose]
def TraceCollisionFree {P File Digest : Type*} {Frag : P → Type*}
    {proto : GavidProtocol P File Digest Frag} (ex : GavidExec proto) : Prop :=
  ∀ (f : File) (p : P) (g : Option (Frag p)),
    ((∃ q ∉ ex.corrupted, ∃ D,
        (p ∈ ex.echoAccepted q D ∨ p ∈ ex.readyAccepted q D) ∧ ex.acceptedFrag q D p = g) ∨
      (∃ q ∉ ex.corrupted, ∃ D, p ∈ ex.retrieveSet q D ∧ ex.retrieveFrag q D p = g) ∨
      ∃ f' : File, proto.code.encode f' p = g) →
    proto.hash p g = proto.verifyVec f p → g = proto.code.encode f p

/-- Pointwise hash injectivity implies `TraceCollisionFree` for every execution. -/
theorem traceCollisionFree_of_injective {P File Digest : Type*} {Frag : P → Type*}
    {proto : GavidProtocol P File Digest Frag} (ex : GavidExec proto)
    (hInj : ∀ p : P, Function.Injective (proto.hash p)) : TraceCollisionFree ex :=
  fun _ p _ _ h ↦ hInj p h

/-- Under `TraceCollisionFree ex`, an `echo`-accepted fragment matching `verifyVec f l` equals
`proto.code.encode f l`. -/
theorem TraceCollisionFree.eq_of_echoAccepted {P File Digest : Type*} {Frag : P → Type*}
    {proto : GavidProtocol P File Digest Frag} {ex : GavidExec proto} (hCF : TraceCollisionFree ex)
    {f : File} {q l : P} (hq : q ∉ ex.corrupted) {D : P → Digest}
    (hl : l ∈ ex.echoAccepted q D)
    (hdig : proto.hash l (ex.acceptedFrag q D l) = proto.verifyVec f l) :
    ex.acceptedFrag q D l = proto.code.encode f l :=
  hCF f l _ (Or.inl ⟨q, hq, D, Or.inl hl, rfl⟩) hdig

/-- Under `TraceCollisionFree ex`, a `ready`-accepted fragment matching `verifyVec f l` equals
`proto.code.encode f l`. -/
theorem TraceCollisionFree.eq_of_readyAccepted {P File Digest : Type*} {Frag : P → Type*}
    {proto : GavidProtocol P File Digest Frag} {ex : GavidExec proto} (hCF : TraceCollisionFree ex)
    {f : File} {q l : P} (hq : q ∉ ex.corrupted) {D : P → Digest}
    (hl : l ∈ ex.readyAccepted q D)
    (hdig : proto.hash l (ex.acceptedFrag q D l) = proto.verifyVec f l) :
    ex.acceptedFrag q D l = proto.code.encode f l :=
  hCF f l _ (Or.inl ⟨q, hq, D, Or.inr hl, rfl⟩) hdig

/-- Under `TraceCollisionFree ex`, a retrieval-accepted fragment matching `verifyVec f l` equals
`proto.code.encode f l`. -/
theorem TraceCollisionFree.eq_of_retrieveSet {P File Digest : Type*} {Frag : P → Type*}
    {proto : GavidProtocol P File Digest Frag} {ex : GavidExec proto} (hCF : TraceCollisionFree ex)
    {f : File} {q l : P} (hq : q ∉ ex.corrupted) {D : P → Digest}
    (hl : l ∈ ex.retrieveSet q D)
    (hdig : proto.hash l (ex.retrieveFrag q D l) = proto.verifyVec f l) :
    ex.retrieveFrag q D l = proto.code.encode f l :=
  hCF f l _ (Or.inr (Or.inl ⟨q, hq, D, hl, rfl⟩)) hdig

/-- Under `TraceCollisionFree ex`, if `verifyVec f₁ l = verifyVec f₂ l` then the encoded fragments
agree at `l`. -/
theorem TraceCollisionFree.eq_of_encode {P File Digest : Type*} {Frag : P → Type*}
    {proto : GavidProtocol P File Digest Frag} {ex : GavidExec proto} (hCF : TraceCollisionFree ex)
    {f₁ f₂ : File} (l : P) (hdig : proto.verifyVec f₁ l = proto.verifyVec f₂ l) :
    proto.code.encode f₁ l = proto.code.encode f₂ l :=
  hCF f₂ l _ (Or.inr (Or.inr ⟨f₁, rfl⟩)) hdig

private theorem decode_of_agree_kernel {P File : Type*} {Frag : P → Type*}
    {𝒬 : Set (Set P)} {C : MonotoneErasureCode P File Frag}
    (hcomp : C.IsComplete (kernelSystem 𝒬)) (hmono : C.IsMonotoneDecoding)
    (fbar : File) (S : Set P) (u : ∀ p : P, Option (Frag p))
    (hKS : ∃ K ∈ kernelSystem 𝒬, K ⊆ S)
    (hu_mem : ∀ l ∈ S, u l = C.encode fbar l) (hu_not : ∀ l ∉ S, u l = none) :
    C.decode u = some fbar := by
  classical
  rcases hKS with ⟨K, hK, hKsub⟩
  have hu_eq : u = restrictFragments (C.encode fbar) S := funext fun l ↦ by
    by_cases hl : l ∈ S
    · rw [hu_mem l hl, restrictFragments_of_mem _ hl]
    · rw [hu_not l hl, restrictFragments_of_not_mem _ hl]
  rw [hu_eq]
  exact hmono (hcomp K hK) hKsub fbar

/-- Trace-level security of `GAVID`: over finite `P`, given a Byzantine quorum system `(𝒬, ℱ)`, a
monotone erasure code complete for `kernelSystem 𝒬` with monotone decoding, and a
`TraceCollisionFree` execution `ex`, `GAVID` satisfies Termination, Agreement, Availability, and
Correctness. -/
theorem gavid_isGavidScheme_on_trace {P File Digest : Type*} {Frag : P → Type*} [Finite P]
    (proto : GavidProtocol P File Digest Frag)
    (hBQS : IsByzantineQuorumSystem proto.quorums proto.failProne)
    (hcomp : proto.code.IsComplete (kernelSystem proto.quorums))
    (hmono : proto.code.IsMonotoneDecoding)
    (ex : GavidExec proto) (hCF : TraceCollisionFree ex) :
    (proto.dealer ∉ ex.corrupted → ∀ p ∉ ex.corrupted, ex.disperseOutcome p = .stored) ∧
    ((∃ p ∉ ex.corrupted, ex.disperseOutcome p = .stored) →
      ∀ q ∉ ex.corrupted, ex.disperseOutcome q = .stored) ∧
    ((∃ K ∈ kernelSystem proto.quorums, K ⊆ Set.univ \ ex.corrupted ∧
        ∀ p ∈ K, ex.disperseOutcome p = .stored) →
      ∀ q ∉ ex.corrupted, (ex.retrieveFile q).isSome) ∧
    ((∃ K ∈ kernelSystem proto.quorums, K ⊆ Set.univ \ ex.corrupted ∧
        ∀ p ∈ K, ex.disperseOutcome p = .stored) →
      ∃ f₀ : File,
        (proto.dealer ∉ ex.corrupted → f₀ = proto.dealerInput) ∧
        (∀ q ∉ ex.corrupted, ∀ f', ex.retrieveFile q = some f' → f₀ = f')) := by
  classical
  have hStored_ready : ∀ p ∉ ex.corrupted, ex.disperseOutcome p = .stored →
      ∃ D gp g t, ex.storedPair p = some (D, gp) ∧
        IsReliableSet proto.quorums proto.failProne (ex.readyAccepted p D) ∧
        ex.readySentAt p D g = some t ∧ g p = gp := by
    intro p hp hst
    rw [GavidExec.disperseOutcome_eq_stored_iff] at hst
    obtain ⟨⟨D, gp⟩, hpair⟩ := Option.isSome_iff_exists.mp hst
    obtain ⟨hrel, g, t, hready, hgp⟩ := ex.storedPair_spec p hp D gp hpair
    exact ⟨D, gp, g, t, hpair, hrel, hready, hgp⟩
  have hAll_ready_store : ∀ (D : P → Digest),
      (∀ q ∉ ex.corrupted, ∃ gq tq, ex.readySentAt q D gq = some tq) →
      ∀ q ∉ ex.corrupted, ex.disperseOutcome q = .stored := by
    intro D hready q hq
    obtain ⟨gq, tq, hqt⟩ := hready q hq
    have hHonSub : Set.univ \ ex.corrupted ⊆ ex.readyAccepted q D := by
      intro s hs
      rw [ex.readyAccepted_honest_iff q hq s hs.2 D]
      exact hready s hs.2
    have hRelQ : IsReliableSet proto.quorums proto.failProne (ex.readyAccepted q D) :=
      (isReliableSet_compl_of_subset hBQS ex.corrupted_admissible).mono hHonSub
    exact (ex.disperseOutcome_eq_stored_iff q).mpr (ex.fair_store q hq D gq tq hRelQ hqt)
  have hReady_from_trigger : ∀ (f₀ : File) (q : P), q ∉ ex.corrupted →
      ((∃ Q ∈ proto.quorums, Q ⊆ ex.echoAccepted q (proto.verifyVec f₀)) ∨
        (∃ K ∈ kernelSystem proto.quorums, K ⊆ ex.readyAccepted q (proto.verifyVec f₀))) →
      ∃ gq tq, ex.readySentAt q (proto.verifyVec f₀) gq = some tq := by
    intro f₀ q hq htrig
    refine ex.fair_ready_rule q hq (proto.verifyVec f₀) htrig ⟨f₀, ?_, rfl⟩
    have hKsub : ∃ K ∈ kernelSystem proto.quorums,
        K ⊆ ex.echoAccepted q (proto.verifyVec f₀) ∪ ex.readyAccepted q (proto.verifyVec f₀) := by
      rcases htrig with ⟨Q, hQ, hQsub⟩ | ⟨K, hK, hKsub⟩
      · rcases exists_kernel_subset_of_mem_quorum hBQS hQ with ⟨K, hK, hKQ⟩
        exact ⟨K, hK, hKQ.trans (hQsub.trans Set.subset_union_left)⟩
      · exact ⟨K, hK, hKsub.trans Set.subset_union_right⟩
    refine decode_of_agree_kernel hcomp hmono f₀ _ _ hKsub (fun l hl ↦ ?_)
      (fun l hl ↦ by simp [hl])
    simp only [hl, ↓reduceIte]
    rcases hl with hl | hl
    · exact hCF.eq_of_echoAccepted hq hl (ex.echoAccepted_valid q hq _ l hl)
    · exact hCF.eq_of_readyAccepted hq hl (ex.readyAccepted_valid q hq _ l hl)
  have hDealer_allReady : proto.dealer ∉ ex.corrupted →
      ∀ q ∉ ex.corrupted,
        ∃ gq tq, ex.readySentAt q (proto.verifyVec proto.dealerInput) gq = some tq := by
    intro hdealer q hq
    apply hReady_from_trigger proto.dealerInput q hq
    left
    rcases hBQS.exists_quorum_disjoint ex.corrupted_admissible with ⟨Q, hQ, hdisj⟩
    refine ⟨Q, hQ, fun s hsQ ↦ ?_⟩
    have hsh : s ∉ ex.corrupted := fun hsc ↦ Set.disjoint_left.mp hdisj hsc hsQ
    rw [ex.echoAccepted_honest_iff q hq s hsh]
    rcases ex.fair_dealer_send hdealer s hsh with ⟨t, ht⟩
    exact ⟨proto.code.encode proto.dealerInput, t, ht⟩
  have hTerm : proto.dealer ∉ ex.corrupted →
      ∀ p ∉ ex.corrupted, ex.disperseOutcome p = .stored :=
    fun hdealer ↦ hAll_ready_store _ (hDealer_allReady hdealer)
  have hAgree : (∃ p ∉ ex.corrupted, ex.disperseOutcome p = .stored) →
      ∀ q ∉ ex.corrupted, ex.disperseOutcome q = .stored := by
    rintro ⟨p, hp, hst⟩
    obtain ⟨D, _, gp_vec, tp, _, hRel, hready_p, _⟩ := hStored_ready p hp hst
    obtain ⟨f₀, rfl, _, _⟩ := ex.readySent_trigger p hp D gp_vec tp hready_p
    obtain ⟨K, hK, hKsub⟩ := hRel.exists_kernel_subset_diff ex.corrupted_admissible
    refine hAll_ready_store (proto.verifyVec f₀) fun q hq ↦
      hReady_from_trigger f₀ q hq (Or.inr ?_)
    refine ⟨K, hK, fun s hsK ↦ ?_⟩
    have hsh : s ∉ ex.corrupted := (hKsub hsK).2
    rw [ex.readyAccepted_honest_iff q hq s hsh (proto.verifyVec f₀)]
    exact (ex.readyAccepted_honest_iff p hp s hsh (proto.verifyVec f₀)).mp (hKsub hsK).1
  have hAvail : (∃ K ∈ kernelSystem proto.quorums, K ⊆ Set.univ \ ex.corrupted ∧
        ∀ p ∈ K, ex.disperseOutcome p = .stored) →
      ∀ q ∉ ex.corrupted, (ex.retrieveFile q).isSome := by
    rintro ⟨K, hK, hKsub, hKstored⟩ q hq
    rcases hBQS.quorum_nonempty with ⟨Q₀, hQ₀⟩
    rcases hK.prop Q₀ hQ₀ with ⟨p₀, hp₀K, _⟩
    have hp₀h : p₀ ∉ ex.corrupted := (hKsub hp₀K).2
    obtain ⟨D₀, _, gvec₀, t₀, _, _, hready₀, _⟩ := hStored_ready p₀ hp₀h (hKstored p₀ hp₀K)
    have hK_stored_D₀ : ∀ l ∈ K, ∃ gl, ex.storedPair l = some (D₀, gl) := by
      intro l hlK
      have hlh : l ∉ ex.corrupted := (hKsub hlK).2
      obtain ⟨Dl, gpl, gvecl, tl, hstl, _, hreadyl, _⟩ := hStored_ready l hlh (hKstored l hlK)
      exact ⟨gpl, gavid_ready_unique_verifyVec hBQS ex hlh hp₀h hreadyl hready₀ ▸ hstl⟩
    obtain ⟨D_ch, hCh⟩ := Option.isSome_iff_exists.mp
      ((ex.retrieveChosen_spec q hq).1 ⟨D₀, K, hK, hKsub, hK_stored_D₀⟩)
    obtain ⟨K', hK', hK'sub⟩ := (ex.retrieveChosen_spec q hq).2 D_ch hCh
    rcases exists_honest_of_mem_kernel hBQS ex.corrupted_admissible hK' with ⟨s', hs'K', hs'h⟩
    have hsts' := ex.retrieveSet_honest_auth q hq s' hs'h D_ch (hK'sub hs'K')
    obtain ⟨_, gvecs', ts', hreadys', _⟩ := ex.storedPair_spec s' hs'h D_ch _ hsts'
    obtain ⟨f_ch, hf_chD, _, _⟩ := ex.readySent_trigger s' hs'h D_ch gvecs' ts' hreadys'
    have hdec : ex.retrieveFile q = some f_ch := by
      dsimp [GavidExec.retrieveFile]
      rw [hCh]
      refine decode_of_agree_kernel hcomp hmono f_ch (ex.retrieveSet q D_ch) _ ⟨K', hK', hK'sub⟩
        (fun l hl ↦ by
          simp only [hl, ↓reduceIte]
          exact hCF.eq_of_retrieveSet hq hl
            ((ex.retrieveSet_valid q hq D_ch l hl).trans (congrFun hf_chD.symm l)))
        (fun l hl ↦ by simp [hl])
    rw [hdec]
    rfl
  have hCorr : (∃ K ∈ kernelSystem proto.quorums, K ⊆ Set.univ \ ex.corrupted ∧
        ∀ p ∈ K, ex.disperseOutcome p = .stored) →
      ∃ f₀ : File,
        (proto.dealer ∉ ex.corrupted → f₀ = proto.dealerInput) ∧
        (∀ q ∉ ex.corrupted, ∀ f', ex.retrieveFile q = some f' → f₀ = f') := by
    rintro ⟨K, hK, hKsub, hKstored⟩
    rcases hBQS.quorum_nonempty with ⟨Q₀, hQ₀⟩
    rcases hK.prop Q₀ hQ₀ with ⟨p₀, hp₀K, _⟩
    have hp₀h : p₀ ∉ ex.corrupted := (hKsub hp₀K).2
    obtain ⟨D₀, _, gvec₀, t₀, _, _, hready₀, _⟩ := hStored_ready p₀ hp₀h (hKstored p₀ hp₀K)
    obtain ⟨f₀, hf₀D, _, _⟩ := ex.readySent_trigger p₀ hp₀h D₀ gvec₀ t₀ hready₀
    refine ⟨f₀, fun hdealer ↦ ?_, fun q hq f' hret ↦ ?_⟩
    · rcases hDealer_allReady hdealer p₀ hp₀h with ⟨gd, td, hready_d⟩
      have hD_eq := hf₀D.trans (gavid_ready_unique_verifyVec hBQS ex hp₀h hp₀h hready₀ hready_d)
      have hK_agree : restrictFragments (proto.code.encode f₀) K =
          restrictFragments (proto.code.encode proto.dealerInput) K := funext fun l ↦ by
        by_cases hl : l ∈ K
        · rw [restrictFragments_of_mem _ hl, restrictFragments_of_mem _ hl]
          exact hCF.eq_of_encode l (congrFun hD_eq l)
        · rw [restrictFragments_of_not_mem _ hl, restrictFragments_of_not_mem _ hl]
      have hdec₀ : proto.code.decode (restrictFragments (proto.code.encode f₀) K) = some f₀ :=
        hcomp K hK f₀
      have hdec_in :
          proto.code.decode (restrictFragments (proto.code.encode proto.dealerInput) K) =
          some proto.dealerInput := hcomp K hK proto.dealerInput
      rw [hK_agree, hdec_in] at hdec₀
      exact (Option.some.inj hdec₀).symm
    · dsimp [GavidExec.retrieveFile] at hret
      cases hCh : ex.retrieveChosen q with
      | none => rw [hCh] at hret; cases hret
      | some D_ch =>
        rw [hCh] at hret
        dsimp only at hret
        obtain ⟨K', hK', hK'sub⟩ := (ex.retrieveChosen_spec q hq).2 D_ch hCh
        rcases exists_honest_of_mem_kernel hBQS ex.corrupted_admissible hK' with ⟨s', hs'K', hs'h⟩
        have hsts' := ex.retrieveSet_honest_auth q hq s' hs'h D_ch (hK'sub hs'K')
        obtain ⟨_, gvecs', ts', hreadys', _⟩ := ex.storedPair_spec s' hs'h D_ch _ hsts'
        have hDEq := gavid_ready_unique_verifyVec hBQS ex hs'h hp₀h hreadys' hready₀
        have hdec_f₀ : proto.code.decode (fun l ↦
            if l ∈ ex.retrieveSet q D_ch then ex.retrieveFrag q D_ch l else none) = some f₀ :=
          decode_of_agree_kernel hcomp hmono f₀ (ex.retrieveSet q D_ch) _ ⟨K', hK', hK'sub⟩
            (fun l hl ↦ by
              simp only [hl, ↓reduceIte]
              exact hCF.eq_of_retrieveSet hq hl ((ex.retrieveSet_valid q hq D_ch l hl).trans
                (congrFun (hDEq.trans hf₀D.symm) l)))
            (fun l hl ↦ by simp [hl])
        rw [hret] at hdec_f₀
        exact (Option.some.inj hdec_f₀).symm
  exact ⟨hTerm, hAgree, hAvail, hCorr⟩

/-- Pointwise collision-resistant security of `GAVID` for general monotone erasure codes. -/
theorem gavid_isGavidScheme {P File Digest : Type*} {Frag : P → Type*} [Finite P]
    (proto : GavidProtocol P File Digest Frag)
    (hBQS : IsByzantineQuorumSystem proto.quorums proto.failProne)
    (hcomp : proto.code.IsComplete (kernelSystem proto.quorums))
    (hmono : proto.code.IsMonotoneDecoding)
    (hInj : ∀ p : P, Function.Injective (proto.hash p)) :
    IsGavidScheme proto.quorums proto.failProne
      (fun r ↦ ∃ ex : GavidExec proto, ex.toDispersalRun = r) := by
  rintro r ⟨ex, rfl⟩ _
  exact gavid_isGavidScheme_on_trace proto hBQS hcomp hmono ex
    (traceCollisionFree_of_injective ex hInj)

/-- Specialization of `GavidProtocol` to an `[m, k]`-linear monotone erasure code `C`. -/
@[expose]
noncomputable def linearGavidProtocol {F P Digest : Type*} [Field F] {k m : ℕ}
    (𝒬 ℱ : Set (Set P)) (C : LinearMonotoneErasureCode F P k m)
    (H : ∀ p : P, Option (C.NodeCols p → F) → Digest)
    (dealer : P) (dealerInput : Fin k → F) :
    GavidProtocol P (Fin k → F) Digest (fun p ↦ C.NodeCols p → F) where
  quorums := 𝒬
  failProne := ℱ
  code := C.toMonotoneErasureCode
  hash := H
  dealer := dealer
  dealerInput := dealerInput

/-- Linear monotone erasure code instantiation of `GAVID` security under `C.IsComplete
(kernelSystem 𝒬)`. -/
theorem linearGavid_isGavidScheme {F P Digest : Type*} [Field F] [Finite P] {k m : ℕ}
    (𝒬 ℱ : Set (Set P)) (C : LinearMonotoneErasureCode F P k m)
    (hBQS : IsByzantineQuorumSystem 𝒬 ℱ)
    (hcomp : C.IsComplete (kernelSystem 𝒬))
    (H : ∀ p : P, Option (C.NodeCols p → F) → Digest)
    (hInj : ∀ p : P, Function.Injective (H p))
    (dealer : P) (dealerInput : Fin k → F) :
    IsGavidScheme 𝒬 ℱ
      (fun r ↦ ∃ ex : GavidExec (linearGavidProtocol 𝒬 ℱ C H dealer dealerInput),
        ex.toDispersalRun = r) :=
  gavid_isGavidScheme (linearGavidProtocol 𝒬 ℱ C H dealer dealerInput) hBQS hcomp
    C.isMonotoneDecoding hInj

/-! ### Source discrepancy witness: quorum-only completeness fails Availability on kernels -/

/-- Local primality witness for `5`, enabling `Field (ZMod 5)` in the concrete counterexample. -/
local instance instFactPrimeFiveGavid : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Counterexample showing that completeness only for `𝒬` is insufficient for `GAVID`
Availability, whereas completeness for `kernelSystem 𝒬` suffices: on `Fin 4` (`f = 1, q = 3`),
the `[4, 3]` Reed–Solomon threshold code over `ZMod 5` is complete for `𝒬`, yet fails `decode` on
every 2-server kernel in `kernelSystem 𝒬` during retrieval. -/
theorem gavid_quorum_only_incomplete_counterexample :
    let 𝒬 := thresholdAccessStructure (Fin 4) 3
    let ℱ := thresholdAccessStructure (Fin 4) 1
    let α : Fin 4 ↪ ZMod 5 := ⟨fun i ↦ (i.1 : ZMod 5), fun i j hij ↦ Fin.ext (by
      have hv := congrArg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt (by omega : i.1 < 5),
        ZMod.val_natCast_of_lt (by omega : j.1 < 5)] at hv)⟩
    let C : LinearMonotoneErasureCode (ZMod 5) (Fin 4) 3 4 :=
      reedSolomonThresholdCode (by omega) α (Equiv.refl (Fin 4))
    IsByzantineQuorumSystem 𝒬 ℱ ∧
      C.IsComplete 𝒬 ∧
      (∀ K ∈ kernelSystem 𝒬, ¬ C.IsSufficient K) ∧
      ∃ proto : GavidProtocol (Fin 4) (Fin 3 → ZMod 5)
          (Sigma fun p : Fin 4 ↦ Option (C.NodeCols p → ZMod 5))
          (fun p ↦ C.NodeCols p → ZMod 5),
        proto.quorums = 𝒬 ∧ proto.failProne = ℱ ∧ proto.code = C.toMonotoneErasureCode ∧
          ∃ ex : GavidExec proto,
            (∀ p ∉ ex.corrupted, ex.disperseOutcome p = .stored) ∧
            (∃ K ∈ kernelSystem 𝒬, K ⊆ Set.univ \ ex.corrupted ∧
              ∀ p ∈ K, ex.disperseOutcome p = .stored) ∧
            ∃ q ∉ ex.corrupted, ex.retrieveFile q = none := by
  intro 𝒬 ℱ α C
  have hBQS : IsByzantineQuorumSystem 𝒬 ℱ :=
    isByzantineQuorumSystem_thresholdAccessStructure (by decide) (by decide)
  have hCompQ : C.IsComplete 𝒬 :=
    isComplete_reedSolomonThresholdCode (by omega) (by omega) α (Equiv.refl (Fin 4))
  have hKerEq : kernelSystem 𝒬 = thresholdAccessStructure (Fin 4) 2 := by
    simpa using kernelSystem_thresholdAccessStructure (P := Fin 4) (q := 3) (by decide)
  have hKerInsuff : ∀ K ∈ kernelSystem 𝒬, ¬ C.IsSufficient K := by
    intro K hK hSuff
    rw [hKerEq, mem_thresholdAccessStructure_of_finite] at hK
    have hcard : 3 ≤ {j : Fin 4 | j ∈ K}.ncard :=
      (isSufficient_reedSolomonLinearCode_iff (by omega) (by omega) α (Equiv.refl (Fin 4)) K).mp
        hSuff
    have hset : {j : Fin 4 | j ∈ K} = K := rfl
    rw [hset, hK] at hcard
    omega
  let Digest := Sigma fun p : Fin 4 ↦ Option (C.NodeCols p → ZMod 5)
  let f₀ : Fin 3 → ZMod 5 := 0
  let proto : GavidProtocol (Fin 4) (Fin 3 → ZMod 5) Digest (fun p ↦ C.NodeCols p → ZMod 5) :=
    { quorums := 𝒬
      failProne := ℱ
      code := C.toMonotoneErasureCode
      hash := fun p g ↦ ⟨p, g⟩
      dealer := 0
      dealerInput := f₀ }
  let B : Set (Fin 4) := {3}
  obtain ⟨K, hK_eq⟩ : ∃ K : Set (Fin 4), K = {0, 1} := ⟨{0, 1}, rfl⟩
  have hB_adm : IsAdmissibleFaultSet ℱ B :=
    IsAdmissibleFaultSet.of_mem (mem_thresholdAccessStructure_of_finite.mpr (by simp [B]))
  have hK_mem : K ∈ kernelSystem 𝒬 := by
    rw [hKerEq, mem_thresholdAccessStructure_of_finite, hK_eq,
      Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]
  have hK_hon : K ⊆ Set.univ \ B := by
    intro x hx
    rw [hK_eq] at hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [B]
  let ex : GavidExec proto :=
    mkUniformHonestExec proto hBQS hB_adm K K hK_mem Set.Subset.rfl hK_hon
  have hK_rank_lt : (C.setSubmatrix K).rank < 3 := by
    by_contra! hge
    have hle : (C.setSubmatrix K).rank ≤ 3 :=
      (C.setSubmatrix K).rank_le_card_height.trans_eq (Fintype.card_fin 3)
    exact hKerInsuff K hK_mem
      ((C.isSufficient_iff_rank_setSubmatrix_eq K).mpr (le_antisymm hle hge))
  have hRet0 : ex.retrieveFile 0 = none := by
    suffices C.decode (restrictFragments (C.encode f₀) K) = none by
      dsimp [GavidExec.retrieveFile, ex, mkUniformHonestExec, proto]
      refine Eq.trans (congrArg C.decode (funext fun l ↦ ?_)) this
      by_cases hl : l ∈ K <;> simp [hl]
    by_contra hne
    obtain ⟨f', hf'⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨x, _, hxmul, hxf⟩ := C.exists_ne_zero_vecMul_setSubmatrix_eq_zero_of_rank_lt hK_rank_lt
    obtain ⟨hfne, _⟩ := hxf f₀
    have hw_eq := (C.decode_eq_some_iff (restrictFragments (C.encode f₀) K) f').mp hf'
    let S : Type := {j : Fin 4 // (restrictFragments (C.encode f₀) K (C.colAssign j)).isSome}
    have h0_sol : f₀ ᵥ* C.generator.submatrix id (Subtype.val : S → Fin 4) =
        (fun j : S ↦ (restrictFragments (C.encode f₀) K (C.colAssign j.1)).get j.2 ⟨j.1, rfl⟩) := by
      ext ⟨j, hj⟩
      have hjK : C.colAssign j ∈ K := by
        by_contra hnot
        simp [restrictFragments_of_not_mem _ hnot] at hj
      have hu : restrictFragments (C.encode f₀) K (C.colAssign j) =
          some (f₀ ᵥ* C.nodeSubmatrix (C.colAssign j)) := by
        rw [restrictFragments_of_mem _ hjK, C.encode_colAssign]
      have hget : ∀ (o : Option (C.NodeCols (C.colAssign j) → ZMod 5)) (ho : o.isSome)
          (hEqo : o = some (f₀ ᵥ* C.nodeSubmatrix (C.colAssign j))),
          o.get ho ⟨j, rfl⟩ = (f₀ ᵥ* C.nodeSubmatrix (C.colAssign j)) ⟨j, rfl⟩ := by
        rintro _ _ rfl; rfl
      rw [hget _ hj hu]; simp [Matrix.vecMul, dotProduct]
    have hx_zero : x ᵥ* C.generator.submatrix id (Subtype.val : S → Fin 4) = 0 := by
      ext ⟨j, hj⟩
      have hjK : C.colAssign j ∈ K := by
        by_contra hnot
        simp [restrictFragments_of_not_mem _ hnot] at hj
      simpa [Matrix.vecMul, dotProduct] using congrFun hxmul ⟨j, hjK⟩
    have hx_sol : (x + f₀) ᵥ* C.generator.submatrix id (Subtype.val : S → Fin 4) =
        (fun j : S ↦ (restrictFragments (C.encode f₀) K (C.colAssign j)).get j.2 ⟨j.1, rfl⟩) := by
      rw [Matrix.add_vecMul, hx_zero, zero_add, h0_sol]
    exact hfne ((hw_eq.2 (x + f₀) hx_sol).trans (hw_eq.2 f₀ h0_sol).symm)
  have h0_hon : (0 : Fin 4) ∉ ex.corrupted := by
    change (0 : Fin 4) ∉ B
    decide
  refine ⟨hBQS, hCompQ, hKerInsuff, proto, rfl, rfl, rfl, ex, ?_, ?_, 0, h0_hon, hRet0⟩
  · intro p hp
    have hpB : p ∉ B := hp
    simp [ex, mkUniformHonestExec, hpB]
  · refine ⟨K, hK_mem, hK_hon, fun p hpK ↦ ?_⟩
    have hpB : p ∉ B := (hK_hon hpK).2
    simp [ex, mkUniformHonestExec, hpB]

end Papers.arxiv_2605_22426
