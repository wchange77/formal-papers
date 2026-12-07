module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Moser, "Short Voting Codes For
   Practical Code Voting", arXiv:2311.12710, https://arxiv.org/abs/2311.12710. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2311_12710.Protocol
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Vote Secrecy and Everlasting Privacy (`arXiv:2311.12710`, Abstract & §1, §3)

Formalizes the privacy guarantees of Florian Moser, *Short Voting Codes For Practical Code
Voting* (`arXiv:2311.12710`, `main.tex:302-324, 340, 390, 445-532`):

1. **Everlasting privacy of the voter–control-component exchange (`main.tex:321`)**: against an
   unbounded adversary controlling the voter's device, the network, and all `m - 1` dishonest
   control components (`j ≠ h`), the full voting-phase transcript `(corruptPartials, C, vv^(h)_C,
   CA, cv^(h), hCA)` has the exact same distribution for any two plain votes `p₀, p₁ : Plain`.
   We establish zero statistical distance (`Cslib.Probability.StatisticalDistance`), Bayesian
   posterior invariance (`Cslib.Probability.PMF.posteriorDist`), zero distinguishing advantage
   (`Cslib.Crypto.distAdvantage`), and perfect secrecy
   (`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.PerfectlySecret`).
2. **Computational vote secrecy including published `CtE` (`main.tex:304, 321, 390`)**: when the
   adversary additionally observes the published encrypted code table `CtE` and public encryption
   key `encPk`, vote secrecy reduces with a tight 2-step hybrid (via the honest permutation
   transposition `Equiv.swap p₀ p₁`) directly to single-challenge IND-CPA security
   (`Cslib.Crypto.PKE.cpaExperiment`).

## Main definitions

* `Papers.arxiv_2311_12710.VotingTranscriptView`,
  `Papers.arxiv_2311_12710.votingTranscriptDist`,
  `Papers.arxiv_2311_12710.votingTranscriptProg`: adversary view of the voting-phase exchange.
* `Papers.arxiv_2311_12710.shortCodeEncScheme`: `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`
  representing the short-code encoding under `m - 1` corrupt control components.
* `Papers.arxiv_2311_12710.FullVoterView`,
  `Papers.arxiv_2311_12710.voteSecrecyExperiment`: full view including `encPk` and `CtE`.
* `Papers.arxiv_2311_12710.voteSecrecyCPAAdvLeft`,
  `Papers.arxiv_2311_12710.voteSecrecyCPAAdvRight`: explicit `Cslib.Crypto.TwoStage` IND-CPA
  reductions for the 2-step hybrid.

## Main results

* `Papers.arxiv_2311_12710.everlasting_privacy_eq_dist`,
  `Papers.arxiv_2311_12710.everlasting_privacy_statDist_zero`,
  `Papers.arxiv_2311_12710.everlasting_privacy_posterior_eq_prior`,
  `Papers.arxiv_2311_12710.everlasting_privacy_distAdvantage_zero`,
  `Papers.arxiv_2311_12710.shortCodeEncScheme_perfectlySecret`: unconditional everlasting
  privacy of the voter–CC exchange.
* `Papers.arxiv_2311_12710.vote_secrecy_advantage_le_two_cpa`: exact concrete 2-step IND-CPA
  reduction bound for the full view including `CtE`.
* `Papers.arxiv_2311_12710.vote_secrecy_negligible_of_ind_cpa`: asymptotic negligible vote
  secrecy advantage from IND-CPA security of the encryption scheme.
-/

public section

namespace Papers.arxiv_2311_12710

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

/-! ### Honest-component permutation transposition involution -/

/-- Modify only the honest control component `h`'s permutation share by right-multiplying by the
transposition swapping `suf (ptc0 p₀)` and `suf (ptc0 p₁)` (where `suf` is the suffix product
determined strictly by control components `j > h`). All `m - 1` corrupt partial ballots and the
honest component's `ctvv`, `ca`, and `cv` fields are left completely unchanged. -/
def swapHonestPerm {m na nv : ℕ} {Plain Code : Type*}
    [DecidableEq Code] [DecidableEq (Fin m)]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p₀ p₁ : Plain)
    (partials : Fin m → PartialBallot Code na nv) :
    Fin m → PartialBallot Code na nv :=
  let suf := permSuffix (fun i => (partials i).perm) h
  let τ : Equiv.Perm Code := Equiv.swap (suf (ptc0 p₀)) (suf (ptc0 p₁))
  let bh := partials h
  Function.update partials h { bh with perm := bh.perm * τ }

private theorem swapHonestPerm_ne {m na nv : ℕ} {Plain Code : Type*}
    [DecidableEq Code] [DecidableEq (Fin m)]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p₀ p₁ : Plain)
    (partials : Fin m → PartialBallot Code na nv) {j : Fin m} (hj : j ≠ h) :
    swapHonestPerm ptc0 h p₀ p₁ partials j = partials j := by
  simp [swapHonestPerm, hj]

private theorem swapHonestPerm_involutive {m na nv : ℕ} {Plain Code : Type*}
    [DecidableEq Code] [DecidableEq (Fin m)]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p₀ p₁ : Plain) :
    Function.Involutive (swapHonestPerm (na := na) (nv := nv) ptc0 h p₀ p₁) := by
  intro partials
  have hsuf :
      permSuffix (fun i => (swapHonestPerm ptc0 h p₀ p₁ partials i).perm) h =
        permSuffix (fun i => (partials i).perm) h :=
    permSuffix_congr_ne fun j hj =>
      congrArg PartialBallot.perm (swapHonestPerm_ne ptc0 h p₀ p₁ _ hj)
  funext i
  by_cases hi : i = h
  · subst hi
    set partials₁ := swapHonestPerm ptc0 i p₀ p₁ partials
    have houter :
        swapHonestPerm ptc0 i p₀ p₁ partials₁ i =
          { partials₁ i with
            perm := (partials₁ i).perm *
              Equiv.swap (permSuffix (fun j => (partials j).perm) i (ptc0 p₀))
                (permSuffix (fun j => (partials j).perm) i (ptc0 p₁)) } := by
      unfold swapHonestPerm
      simp only [Function.update_self, hsuf]
    rw [houter]
    simp only [partials₁, swapHonestPerm, Function.update_self]
    ext c
    · rfl
    · rfl
    · rfl
    · simp [Equiv.Perm.mul_def]
  · simp [swapHonestPerm, hi]

private theorem swapHonestPerm_ptc_eq {m na nv : ℕ} {Plain Code : Type*}
    [DecidableEq Plain] [DecidableEq Code] [DecidableEq (Fin m)]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p₀ p₁ : Plain)
    (partials : Fin m → PartialBallot Code na nv) :
    (mergePartialBallots ptc0 (swapHonestPerm ptc0 h p₀ p₁ partials)).ptc =
      (Equiv.swap p₀ p₁).trans (mergePartialBallots ptc0 partials).ptc := by
  classical
  ext x
  simp only [mergePartialBallots_ptc, Equiv.trans_apply]
  have hfn :
      (fun i => (swapHonestPerm ptc0 h p₀ p₁ partials i).perm) =
        Function.update (fun i => (partials i).perm) h
          ((partials h).perm *
            Equiv.swap (permSuffix (fun i => (partials i).perm) h (ptc0 p₀))
              (permSuffix (fun i => (partials i).perm) h (ptc0 p₁))) := by
    funext i
    by_cases hi : i = h <;> simp [swapHonestPerm, hi]
  rw [hfn, orderedPermProd_update, orderedPermProd_eq_prefix_mul_suffix _ h]
  simp only [Equiv.Perm.mul_apply]
  set suf := permSuffix (fun i => (partials i).perm) h
  set pre := permPrefix (fun i => (partials i).perm) h
  have hinj : Function.Injective (fun p : Plain => suf (ptc0 p)) :=
    suf.injective.comp ptc0.injective
  by_cases hx₀ : x = p₀
  · subst hx₀; simp [Equiv.swap_apply_left]
  · by_cases hx₁ : x = p₁
    · subst hx₁; simp [Equiv.swap_apply_right]
    · have hne₀ : suf (ptc0 x) ≠ suf (ptc0 p₀) := fun hc => hx₀ (hinj hc)
      have hne₁ : suf (ptc0 x) ≠ suf (ptc0 p₁) := fun hc => hx₁ (hinj hc)
      simp [Equiv.swap_apply_of_ne_of_ne hx₀ hx₁, Equiv.swap_apply_of_ne_of_ne hne₀ hne₁]

private theorem swapHonestPerm_ca_eq {m na nv : ℕ} {Plain Code : Type*}
    [DecidableEq Code] [DecidableEq (Fin m)]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p₀ p₁ : Plain)
    (partials : Fin m → PartialBallot Code na nv) :
    (mergePartialBallots ptc0 (swapHonestPerm ptc0 h p₀ p₁ partials)).ca =
      (mergePartialBallots ptc0 partials).ca := by
  simp only [mergePartialBallots_ca]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = h
  · subst hi; simp [swapHonestPerm]
  · simp [swapHonestPerm, hi]

private theorem swapHonestPerm_ctvv_h_eq {m na nv : ℕ} {Plain Code : Type*}
    [DecidableEq Code] [DecidableEq (Fin m)]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p₀ p₁ : Plain)
    (partials : Fin m → PartialBallot Code na nv) :
    (swapHonestPerm ptc0 h p₀ p₁ partials h).ctvv = (partials h).ctvv := by
  simp [swapHonestPerm]

private theorem swapHonestPerm_cv_h_eq {m na nv : ℕ} {Plain Code : Type*}
    [DecidableEq Code] [DecidableEq (Fin m)]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p₀ p₁ : Plain)
    (partials : Fin m → PartialBallot Code na nv) :
    (swapHonestPerm ptc0 h p₀ p₁ partials h).cv = (partials h).cv := by
  simp [swapHonestPerm]

/-! ### Everlasting privacy of the voter–CC exchange (`main.tex:321`) -/

/-- Complete voting-phase transcript observed by an adversary controlling the voter's device,
the network, and all `m - 1` corrupt control components `j ≠ h` (`main.tex:321, 472-532`). -/
@[ext]
structure VotingTranscriptView (Code Digest : Type) (m na nv : ℕ) (h : Fin m) where
  /-- Partial ballots of all `m - 1` corrupt control components `j ≠ h`. -/
  corruptPartials : (j : Finset.univ.erase h) → PartialBallot Code na nv
  /-- Short voting code `C = PtC(P)` entered on the untrusted voter device. -/
  castCode : Code
  /-- Honest control component `h`'s cast verification share `vv^(h)_C`. -/
  honestVV : ZMod nv
  /-- Confirmation authentication secret `CA` entered by the voter in Protocol 3. -/
  ca : ZMod na
  /-- Honest control component `h`'s confirm verification share `cv^(h)`. -/
  honestCV : ZMod nv
  /-- Published confirmation hash `hCA = Hash(CA)`. -/
  hCA : Digest

/-- Deterministic projection extracting the adversary's `VotingTranscriptView` from partial
ballots and the voter's plain vote `p`. -/
@[expose, simps]
def mkVotingTranscriptView {Plain Code Digest : Type} {m na nv : ℕ}
    (ptc0 : Plain ≃ Code) (hash : ZMod na → Digest) (h : Fin m) (p : Plain)
    (partials : Fin m → PartialBallot Code na nv) :
    VotingTranscriptView Code Digest m na nv h :=
  let B := mergePartialBallots ptc0 partials
  let c := B.ptc p
  { corruptPartials := (Finset.univ.erase h).restrict partials
    castCode := c
    honestVV := (partials h).ctvv c
    ca := B.ca
    honestCV := (partials h).cv
    hCA := hash B.ca }

private theorem mkVotingTranscriptView_swapHonestPerm {Plain Code Digest : Type} {m na nv : ℕ}
    [DecidableEq Code] (ptc0 : Plain ≃ Code) (hash : ZMod na → Digest) (h : Fin m)
    (p₀ p₁ : Plain) (partials : Fin m → PartialBallot Code na nv) :
    mkVotingTranscriptView ptc0 hash h p₁ (swapHonestPerm ptc0 h p₀ p₁ partials) =
      mkVotingTranscriptView ptc0 hash h p₀ partials := by
  classical
  have hcode :
      (mergePartialBallots ptc0 (swapHonestPerm ptc0 h p₀ p₁ partials)).ptc p₁ =
        (mergePartialBallots ptc0 partials).ptc p₀ := by
    rw [swapHonestPerm_ptc_eq, Equiv.trans_apply, Equiv.swap_apply_right]
  apply VotingTranscriptView.ext
  · funext j
    exact swapHonestPerm_ne ptc0 h p₀ p₁ partials (Finset.ne_of_mem_erase j.2)
  · exact hcode
  · simp only [mkVotingTranscriptView_honestVV, hcode, swapHonestPerm_ctvv_h_eq]
  · exact swapHonestPerm_ca_eq ptc0 h p₀ p₁ partials
  · exact swapHonestPerm_cv_h_eq ptc0 h p₀ p₁ partials
  · simp only [mkVotingTranscriptView_hCA, swapHonestPerm_ca_eq]

/-- Distribution of the adversary's voting-phase transcript for plain vote `p`. -/
noncomputable def votingTranscriptDist {Plain Code Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (hash : ZMod na → Digest) (h : Fin m) (p : Plain) :
    PMF (VotingTranscriptView Code Digest m na nv h) :=
  (uniformOfFintype (Fin m → PartialBallot Code na nv)).map
    (mkVotingTranscriptView ptc0 hash h p)

/-- Probabilistic program producing the adversary's voting-phase transcript for plain vote `p`. -/
noncomputable def votingTranscriptProg {Plain Code Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (hash : ZMod na → Digest) (h : Fin m) (p : Plain) :
    ProbComp (VotingTranscriptView Code Digest m na nv h) := do
  let partials ← OracleComp.replicateFin m (genPartialBallotProg Code na nv)
  return mkVotingTranscriptView ptc0 hash h p partials

/-- Evaluating `votingTranscriptProg` yields `votingTranscriptDist`. -/
@[simp]
theorem eval_votingTranscriptProg {Plain Code Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (hash : ZMod na → Digest) (h : Fin m) (p : Plain) :
    ProbComp.eval (votingTranscriptProg (nv := nv) ptc0 hash h p) =
      votingTranscriptDist (nv := nv) ptc0 hash h p := by
  simp only [votingTranscriptProg, votingTranscriptDist, bind_pure_comp, ProbComp.eval_map,
    eval_replicateFin_genPartialBallotProg]

/-- **Everlasting privacy of the voter–CC exchange (`main.tex:321`)**: for any honest control
component `h` and any two plain votes `p₀, p₁ : Plain`, the full voting-phase transcript
observed by an unbounded adversary (controlling the voter's device, network, and all `m - 1`
other control components) has the exact same distribution for `p₀` and `p₁`. -/
theorem everlasting_privacy_eq_dist {Plain Code Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (hash : ZMod na → Digest) (h : Fin m) (p₀ p₁ : Plain) :
    votingTranscriptDist (nv := nv) ptc0 hash h p₀ =
      votingTranscriptDist (nv := nv) ptc0 hash h p₁ := by
  unfold votingTranscriptDist
  let e : Equiv.Perm (Fin m → PartialBallot Code na nv) :=
    (swapHonestPerm_involutive ptc0 h p₀ p₁).toPerm
  have hcomp :
      mkVotingTranscriptView (nv := nv) ptc0 hash h p₀ =
        mkVotingTranscriptView (nv := nv) ptc0 hash h p₁ ∘ e := by
    funext partials
    exact (mkVotingTranscriptView_swapHonestPerm ptc0 hash h p₀ p₁ partials).symm
  rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv]

/-- **Zero statistical distance** between voting-phase transcripts of any two plain votes
(`Cslib.Probability.StatisticalDistance`). -/
theorem everlasting_privacy_statDist_zero {Plain Code Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (hash : ZMod na → Digest) (h : Fin m)
    [Fintype (VotingTranscriptView Code Digest m na nv h)] (p₀ p₁ : Plain) :
    dist (votingTranscriptDist (nv := nv) ptc0 hash h p₀)
      (votingTranscriptDist (nv := nv) ptc0 hash h p₁) = 0 := by
  rw [everlasting_privacy_eq_dist ptc0 hash h p₀ p₁, dist_self]

/-- **Bayesian posterior invariance**: observing the full voting-phase transcript (including
all `m - 1` corrupt partial ballots) leaves any prior distribution on the voter's plain choice
unchanged (`Cslib.Probability.PMF.posteriorDist`). -/
theorem everlasting_privacy_posterior_eq_prior {Plain Code Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (hash : ZMod na → Digest) (h : Fin m)
    (prior : PMF Plain) (v : VotingTranscriptView Code Digest m na nv h)
    (hv : v ∈ (prior.bind (votingTranscriptDist (nv := nv) ptc0 hash h)).support) :
    posteriorDist prior (votingTranscriptDist (nv := nv) ptc0 hash h) v hv = prior :=
  posteriorDist_eq_prior_of_outputIndist prior (votingTranscriptDist (nv := nv) ptc0 hash h)
    (everlasting_privacy_eq_dist ptc0 hash h) v hv

/-- **Zero distinguishing advantage** for any (computationally unbounded) distinguisher observing
the voter–CC exchange (`Cslib.Crypto.distAdvantage`). -/
theorem everlasting_privacy_distAdvantage_zero {Plain Code Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (hash : ZMod na → Digest) (h : Fin m) (p₀ p₁ : Plain)
    (D : VotingTranscriptView Code Digest m na nv h → Experiment) :
    distAdvantage (votingTranscriptProg (nv := nv) ptc0 hash h p₀)
      (votingTranscriptProg (nv := nv) ptc0 hash h p₁) D = 0 := by
  apply distAdvantage_eq_zero_of_eval_eq
  rw [eval_votingTranscriptProg, eval_votingTranscriptProg]
  exact everlasting_privacy_eq_dist ptc0 hash h p₀ p₁

/-- Short voting code assignment packaged as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`
whose "ciphertext" includes BOTH the cast short code `C = PtC(P)` AND all `m - 1` corrupt
control components' partial ballots. -/
noncomputable def shortCodeEncScheme {Plain Code : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (h : Fin m) :
    Protocols.PerfectSecrecy.EncScheme Plain
      (Fin m → PartialBallot Code na nv)
      (Code × ((j : Finset.univ.erase h) → PartialBallot Code na nv)) :=
  Protocols.PerfectSecrecy.EncScheme.ofPure
    (uniformOfFintype (Fin m → PartialBallot Code na nv))
    (fun partials p =>
      ((mergePartialBallots ptc0 partials).ptc p, (Finset.univ.erase h).restrict partials))
    (fun partials ct => (mergePartialBallots ptc0 partials).ptc.symm ct.1)
    (fun _ p => Equiv.symm_apply_apply _ p)

/-- **Perfect secrecy of short voting codes (`Cslib.Crypto.Protocols.PerfectSecrecy`)**: even
with `m - 1` corrupt control components, the short voting code scheme satisfies Shannon's
`PerfectlySecret` definition. -/
theorem shortCodeEncScheme_perfectlySecret {Plain Code : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (h : Fin m) :
    (shortCodeEncScheme (na := na) (nv := nv) ptc0 h).PerfectlySecret := by
  classical
  rw [Protocols.PerfectSecrecy.EncScheme.perfectlySecret_iff_ciphertextIndist]
  intro p₀ p₁
  let e : Equiv.Perm (Fin m → PartialBallot Code na nv) :=
    (swapHonestPerm_involutive ptc0 h p₀ p₁).toPerm
  have hcomp :
      (fun partials =>
        ((mergePartialBallots ptc0 partials).ptc p₀, (Finset.univ.erase h).restrict partials)) =
      (fun partials =>
        ((mergePartialBallots ptc0 partials).ptc p₁, (Finset.univ.erase h).restrict partials)) ∘
        e := by
    funext partials
    apply Prod.ext
    · simp only [Function.comp_apply, e, Function.Involutive.coe_toPerm]
      rw [swapHonestPerm_ptc_eq, Equiv.trans_apply, Equiv.swap_apply_right]
    · funext j
      exact (swapHonestPerm_ne ptc0 h p₀ p₁ partials (Finset.ne_of_mem_erase j.2)).symm
  change (uniformOfFintype (Fin m → PartialBallot Code na nv)).bind
        (fun partials => PMF.pure ((mergePartialBallots ptc0 partials).ptc p₀,
          (Finset.univ.erase h).restrict partials)) =
      (uniformOfFintype (Fin m → PartialBallot Code na nv)).bind
        (fun partials => PMF.pure ((mergePartialBallots ptc0 partials).ptc p₁,
          (Finset.univ.erase h).restrict partials))
  change (uniformOfFintype _).map _ = (uniformOfFintype _).map _
  rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv]

/-! ### Computational vote secrecy via 2-step IND-CPA hybrid (`main.tex:304, 390`) -/

/-- Full view of an adversary controlling the untrusted device, network, and `m - 1` corrupt
control components, including the public encryption key `encPk` and the published encrypted
lookup table `CtE` from Setup (`main.tex:458`). -/
@[ext]
structure FullVoterView (EncPK Code Ciphertext Digest : Type) (m na nv : ℕ) (h : Fin m) where
  /-- Public encryption key `pk` of the tally encryption scheme `E`. -/
  encPk : EncPK
  /-- Complete voting-phase transcript `(corruptPartials, C, vv^(h)_C, CA, cv^(h), hCA)`. -/
  transcript : VotingTranscriptView Code Digest m na nv h
  /-- Published ciphertext table `CtE : C → Ciphertext` from Protocol 1 (`main.tex:458`). -/
  ctE : Code → Ciphertext

/-- Vote-secrecy distinguishing experiment (`b = false` runs with plain vote `p₀`, `b = true`
runs with plain vote `p₁`) against an adversary `D` observing `FullVoterView`. -/
noncomputable def voteSecrecyExperiment
    {EncPK EncSK Plain Code Ciphertext Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (encScheme : PKE EncPK EncSK Plain Ciphertext) (ptc0 : Plain ≃ Code)
    (hash : ZMod na → Digest) (h : Fin m) (p₀ p₁ : Plain)
    (D : FullVoterView EncPK Code Ciphertext Digest m na nv h → Experiment) (b : Bool) :
    Experiment := do
  let keys ← encScheme.keyGen
  let partials ← OracleComp.replicateFin m (genPartialBallotProg Code na nv)
  let B := mergePartialBallots ptc0 partials
  let p := if b then p₁ else p₀
  let ctE ← encryptAllCodes encScheme keys.1 B.ptc
  D ⟨keys.1, mkVotingTranscriptView ptc0 hash h p partials, ctE⟩

/-- First `TwoStage` IND-CPA reduction adversary for the 2-step hybrid: embeds the challenge
ciphertext between `p₀` and `p₁` at `c₁ = B.ptc p₀`, leaving all other entries of `CtE` at
`B.ptc.symm c`. -/
noncomputable def voteSecrecyCPAAdvLeft
    {EncPK EncSK Plain Code Ciphertext Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (encScheme : PKE EncPK EncSK Plain Ciphertext) (ptc0 : Plain ≃ Code)
    (hash : ZMod na → Digest) (h : Fin m) (p₀ p₁ : Plain)
    (D : FullVoterView EncPK Code Ciphertext Digest m na nv h → Experiment) :
    TwoStage EncPK (MessagePair Plain) Ciphertext Bool
      (EncPK × (Fin m → PartialBallot Code na nv)) where
  choose encPk := do
    let partials ← OracleComp.replicateFin m (genPartialBallotProg Code na nv)
    return (⟨p₀, p₁⟩, (encPk, partials))
  guess saved ctStar := do
    let (encPk, partials) := saved
    let B := mergePartialBallots ptc0 partials
    let c₁ := B.ptc p₀
    let ctE ← encryptAllCodesReplace encScheme encPk B.ptc.symm c₁ ctStar
    D ⟨encPk, mkVotingTranscriptView ptc0 hash h p₀ partials, ctE⟩

/-- Second `TwoStage` IND-CPA reduction adversary for the 2-step hybrid: fixes entry `c₁ = B.ptc p₀`
to encrypt `p₁` and embeds the challenge ciphertext between `p₁` and `p₀` at `c₂ = B.ptc p₁`. -/
noncomputable def voteSecrecyCPAAdvRight
    {EncPK EncSK Plain Code Ciphertext Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (encScheme : PKE EncPK EncSK Plain Ciphertext) (ptc0 : Plain ≃ Code)
    (hash : ZMod na → Digest) (h : Fin m) (p₀ p₁ : Plain)
    (D : FullVoterView EncPK Code Ciphertext Digest m na nv h → Experiment) :
    TwoStage EncPK (MessagePair Plain) Ciphertext Bool
      (EncPK × (Fin m → PartialBallot Code na nv)) where
  choose encPk := do
    let partials ← OracleComp.replicateFin m (genPartialBallotProg Code na nv)
    return (⟨p₁, p₀⟩, (encPk, partials))
  guess saved ctStar := do
    let (encPk, partials) := saved
    let B := mergePartialBallots ptc0 partials
    let c₁ := B.ptc p₀
    let c₂ := B.ptc p₁
    let ctE ← encryptAllCodesReplace encScheme encPk (Function.update B.ptc.symm c₁ p₁) c₂ ctStar
    D ⟨encPk, mkVotingTranscriptView ptc0 hash h p₀ partials, ctE⟩

private theorem eval_cpaAdvLeft_false
    {EncPK EncSK Plain Code Ciphertext Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (encScheme : PKE EncPK EncSK Plain Ciphertext) (ptc0 : Plain ≃ Code)
    (hash : ZMod na → Digest) (h : Fin m) (p₀ p₁ : Plain)
    (D : FullVoterView EncPK Code Ciphertext Digest m na nv h → Experiment) :
    ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
        (voteSecrecyCPAAdvLeft encScheme ptc0 hash h p₀ p₁ D) false) =
      ProbComp.eval (voteSecrecyExperiment encScheme ptc0 hash h p₀ p₁ D false) := by
  simp only [PKE.cpaExperiment, lrExperiment, voteSecrecyCPAAdvLeft, voteSecrecyExperiment,
    MessagePair.select_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  refine congrArg (ProbComp.eval encScheme.keyGen).bind (funext fun keys => ?_)
  refine congrArg (ProbComp.eval (OracleComp.replicateFin m _)).bind (funext fun partials => ?_)
  let B := mergePartialBallots ptc0 partials
  have hrep := eval_bind_encryptAllCodesReplace encScheme keys.1 B.ptc.symm (B.ptc p₀) p₀
  have hupd : Function.update B.ptc.symm (B.ptc p₀) p₀ = B.ptc.symm := by
    funext c
    by_cases hc : c = B.ptc p₀
    · subst hc; simp
    · simp [hc]
  rw [hupd, ← encryptAllCodes_eq_with] at hrep
  have hbind :
      ((ProbComp.eval (encScheme.encrypt keys.1 p₀)).bind fun ctStar =>
        (ProbComp.eval (encryptAllCodesReplace encScheme keys.1 B.ptc.symm (B.ptc p₀) ctStar)).bind
          fun ctE => ProbComp.eval (D ⟨keys.1, mkVotingTranscriptView ptc0 hash h p₀ partials,
            ctE⟩)) =
      (ProbComp.eval (do
          let ctStar ← encScheme.encrypt keys.1 p₀
          encryptAllCodesReplace encScheme keys.1 B.ptc.symm (B.ptc p₀) ctStar)).bind fun ctE =>
        ProbComp.eval (D ⟨keys.1, mkVotingTranscriptView ptc0 hash h p₀ partials, ctE⟩) := by
    simp only [ProbComp.eval_bind, PMF.bind_bind]
  rw [hbind, hrep]

private theorem eval_cpaAdvLeft_true_eq_cpaAdvRight_false
    {EncPK EncSK Plain Code Ciphertext Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (encScheme : PKE EncPK EncSK Plain Ciphertext) (ptc0 : Plain ≃ Code)
    (hash : ZMod na → Digest) (h : Fin m) {p₀ p₁ : Plain} (hne : p₀ ≠ p₁)
    (D : FullVoterView EncPK Code Ciphertext Digest m na nv h → Experiment) :
    ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
        (voteSecrecyCPAAdvLeft encScheme ptc0 hash h p₀ p₁ D) true) =
      ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
        (voteSecrecyCPAAdvRight encScheme ptc0 hash h p₀ p₁ D) false) := by
  simp only [PKE.cpaExperiment, lrExperiment, voteSecrecyCPAAdvLeft, voteSecrecyCPAAdvRight,
    MessagePair.select_true, MessagePair.select_false, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  refine congrArg (ProbComp.eval encScheme.keyGen).bind (funext fun keys => ?_)
  refine congrArg (ProbComp.eval (OracleComp.replicateFin m _)).bind (funext fun partials => ?_)
  let B := mergePartialBallots ptc0 partials
  have hcne : B.ptc p₁ ≠ B.ptc p₀ := fun hc => hne (B.ptc.injective hc).symm
  have hupd :
      Function.update (Function.update B.ptc.symm (B.ptc p₀) p₁) (B.ptc p₁) p₁ =
        Function.update B.ptc.symm (B.ptc p₀) p₁ := by
    funext c
    by_cases hc : c = B.ptc p₁
    · subst hc; simp [hcne]
    · simp [hc]
  have hL :
      ((ProbComp.eval (encScheme.encrypt keys.1 p₁)).bind fun ctStar =>
        (ProbComp.eval (encryptAllCodesReplace encScheme keys.1 B.ptc.symm (B.ptc p₀) ctStar)).bind
          fun ctE => ProbComp.eval (D ⟨keys.1, mkVotingTranscriptView ptc0 hash h p₀ partials,
            ctE⟩)) =
      (ProbComp.eval (encryptAllCodesWith encScheme keys.1
          (Function.update B.ptc.symm (B.ptc p₀) p₁))).bind fun ctE =>
        ProbComp.eval (D ⟨keys.1, mkVotingTranscriptView ptc0 hash h p₀ partials, ctE⟩) := by
    rw [← eval_bind_encryptAllCodesReplace encScheme keys.1 B.ptc.symm (B.ptc p₀) p₁]
    simp only [ProbComp.eval_bind, PMF.bind_bind]
  have hR :
      ((ProbComp.eval (encScheme.encrypt keys.1 p₁)).bind fun ctStar =>
        (ProbComp.eval (encryptAllCodesReplace encScheme keys.1
          (Function.update B.ptc.symm (B.ptc p₀) p₁) (B.ptc p₁) ctStar)).bind
          fun ctE => ProbComp.eval (D ⟨keys.1, mkVotingTranscriptView ptc0 hash h p₀ partials,
            ctE⟩)) =
      (ProbComp.eval (encryptAllCodesWith encScheme keys.1
          (Function.update B.ptc.symm (B.ptc p₀) p₁))).bind fun ctE =>
        ProbComp.eval (D ⟨keys.1, mkVotingTranscriptView ptc0 hash h p₀ partials, ctE⟩) := by
    have hrep := eval_bind_encryptAllCodesReplace encScheme keys.1
      (Function.update B.ptc.symm (B.ptc p₀) p₁) (B.ptc p₁) p₁
    rw [hupd] at hrep
    rw [← hrep]
    simp only [ProbComp.eval_bind, PMF.bind_bind]
  rw [hL, hR]

private theorem eval_cpaAdvRight_true
    {EncPK EncSK Plain Code Ciphertext Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (encScheme : PKE EncPK EncSK Plain Ciphertext) (ptc0 : Plain ≃ Code)
    (hash : ZMod na → Digest) (h : Fin m) {p₀ p₁ : Plain} (hne : p₀ ≠ p₁)
    (D : FullVoterView EncPK Code Ciphertext Digest m na nv h → Experiment) :
    ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
        (voteSecrecyCPAAdvRight encScheme ptc0 hash h p₀ p₁ D) true) =
      ProbComp.eval (voteSecrecyExperiment encScheme ptc0 hash h p₀ p₁ D true) := by
  classical
  simp only [PKE.cpaExperiment, lrExperiment, voteSecrecyCPAAdvRight, voteSecrecyExperiment,
    MessagePair.select_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_bind, eval_replicateFin_genPartialBallotProg]
  refine congrArg (ProbComp.eval encScheme.keyGen).bind (funext fun keys => ?_)
  let e : Equiv.Perm (Fin m → PartialBallot Code na nv) :=
    (swapHonestPerm_involutive ptc0 h p₀ p₁).toPerm
  conv_rhs => rw [← uniformOfFintype_bind_equiv e]
  refine congrArg (uniformOfFintype _).bind (funext fun partials => ?_)
  let B := mergePartialBallots ptc0 partials
  let partials' := e partials
  let B' := mergePartialBallots ptc0 partials'
  have hcne : B.ptc p₁ ≠ B.ptc p₀ := fun hc => hne (B.ptc.injective hc).symm
  have hsymm :
      Function.update (Function.update B.ptc.symm (B.ptc p₀) p₁) (B.ptc p₁) p₀ = B'.ptc.symm := by
    have hptc' : B'.ptc = (Equiv.swap p₀ p₁).trans B.ptc :=
      swapHonestPerm_ptc_eq ptc0 h p₀ p₁ partials
    funext c
    rw [hptc', Equiv.symm_trans_apply, Equiv.symm_swap]
    by_cases hc₁ : c = B.ptc p₁
    · subst hc₁; simp [Equiv.swap_apply_right]
    · by_cases hc₀ : c = B.ptc p₀
      · subst hc₀; simp [hc₁, Equiv.swap_apply_left]
      · have hne₀ : B.ptc.symm c ≠ p₀ := fun h => hc₀ (by rw [← h, Equiv.apply_symm_apply])
        have hne₁ : B.ptc.symm c ≠ p₁ := fun h => hc₁ (by rw [← h, Equiv.apply_symm_apply])
        simp [hc₁, hc₀, Equiv.swap_apply_of_ne_of_ne hne₀ hne₁]
  have htr :
      mkVotingTranscriptView ptc0 hash h p₀ partials =
        mkVotingTranscriptView ptc0 hash h p₁ partials' :=
    (mkVotingTranscriptView_swapHonestPerm ptc0 hash h p₀ p₁ partials).symm
  have hL :
      ((ProbComp.eval (encScheme.encrypt keys.1 p₀)).bind fun ctStar =>
        (ProbComp.eval (encryptAllCodesReplace encScheme keys.1
          (Function.update B.ptc.symm (B.ptc p₀) p₁) (B.ptc p₁) ctStar)).bind
          fun ctE => ProbComp.eval (D ⟨keys.1, mkVotingTranscriptView ptc0 hash h p₀ partials,
            ctE⟩)) =
      (ProbComp.eval (encryptAllCodes encScheme keys.1 B'.ptc)).bind fun ctE =>
        ProbComp.eval (D ⟨keys.1, mkVotingTranscriptView ptc0 hash h p₁ partials', ctE⟩) := by
    rw [encryptAllCodes_eq_with, ← hsymm, ← htr,
      ← eval_bind_encryptAllCodesReplace encScheme keys.1
        (Function.update B.ptc.symm (B.ptc p₀) p₁) (B.ptc p₁) p₀]
    simp only [ProbComp.eval_bind, PMF.bind_bind]
  exact hL

/-- **Computational vote secrecy via tight 2-step IND-CPA hybrid (`main.tex:304, 321, 390`)**:
even when the adversary observes the public encryption key `encPk`, the full encrypted lookup
table `CtE`, all `m - 1` corrupt control components' partial ballots, and the voting transcript,
its distinguishing advantage between any two plain votes `p₀` and `p₁` is bounded by the sum of
the IND-CPA advantages of the two explicit `TwoStage` reductions `voteSecrecyCPAAdvLeft` and
`voteSecrecyCPAAdvRight`. -/
theorem vote_secrecy_advantage_le_two_cpa
    {EncPK EncSK Plain Code Ciphertext Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (encScheme : PKE EncPK EncSK Plain Ciphertext) (ptc0 : Plain ≃ Code)
    (hash : ZMod na → Digest) (h : Fin m) (p₀ p₁ : Plain)
    (D : FullVoterView EncPK Code Ciphertext Digest m na nv h → Experiment) :
    Experiment.advantage
        (voteSecrecyExperiment encScheme ptc0 hash h p₀ p₁ D false)
        (voteSecrecyExperiment encScheme ptc0 hash h p₀ p₁ D true) ≤
      Experiment.advantage
        (encScheme.cpaExperiment (fun _ _ _ => true)
          (voteSecrecyCPAAdvLeft encScheme ptc0 hash h p₀ p₁ D) false)
        (encScheme.cpaExperiment (fun _ _ _ => true)
          (voteSecrecyCPAAdvLeft encScheme ptc0 hash h p₀ p₁ D) true) +
      Experiment.advantage
        (encScheme.cpaExperiment (fun _ _ _ => true)
          (voteSecrecyCPAAdvRight encScheme ptc0 hash h p₀ p₁ D) false)
        (encScheme.cpaExperiment (fun _ _ _ => true)
          (voteSecrecyCPAAdvRight encScheme ptc0 hash h p₀ p₁ D) true) := by
  classical
  by_cases heq : p₀ = p₁
  · subst heq
    have hsame :
        voteSecrecyExperiment encScheme ptc0 hash h p₀ p₀ D false =
          voteSecrecyExperiment encScheme ptc0 hash h p₀ p₀ D true := by
      simp [voteSecrecyExperiment]
    rw [hsame, Experiment.advantage, Game.advantage_self]
    exact zero_le
  · simp only [Experiment.advantage]
    rw [← eval_cpaAdvLeft_false encScheme ptc0 hash h p₀ p₁ D,
      ← eval_cpaAdvRight_true encScheme ptc0 hash h heq D]
    calc
      Game.advantage
          (ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
            (voteSecrecyCPAAdvLeft encScheme ptc0 hash h p₀ p₁ D) false))
          (ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
            (voteSecrecyCPAAdvRight encScheme ptc0 hash h p₀ p₁ D) true))
        ≤ Game.advantage
            (ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
              (voteSecrecyCPAAdvLeft encScheme ptc0 hash h p₀ p₁ D) false))
            (ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
              (voteSecrecyCPAAdvLeft encScheme ptc0 hash h p₀ p₁ D) true)) +
          Game.advantage
            (ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
              (voteSecrecyCPAAdvLeft encScheme ptc0 hash h p₀ p₁ D) true))
            (ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
              (voteSecrecyCPAAdvRight encScheme ptc0 hash h p₀ p₁ D) true)) :=
          Game.advantage_triangle _ _ _
      _ = Game.advantage
            (ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
              (voteSecrecyCPAAdvLeft encScheme ptc0 hash h p₀ p₁ D) false))
            (ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
              (voteSecrecyCPAAdvLeft encScheme ptc0 hash h p₀ p₁ D) true)) +
          Game.advantage
            (ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
              (voteSecrecyCPAAdvRight encScheme ptc0 hash h p₀ p₁ D) false))
            (ProbComp.eval (encScheme.cpaExperiment (fun _ _ _ => true)
              (voteSecrecyCPAAdvRight encScheme ptc0 hash h p₀ p₁ D) true)) := by
          rw [eval_cpaAdvLeft_true_eq_cpaAdvRight_false encScheme ptc0 hash h heq D]

/-- **Asymptotic vote secrecy from IND-CPA security**: over a security-parameter family of
public-key encryption schemes `encScheme n`, if both explicit 2-step IND-CPA reductions have
negligible advantage, then the voting protocol's full-view vote-secrecy advantage is negligible
(`Cslib.Crypto.Negligible`). -/
theorem vote_secrecy_negligible_of_ind_cpa
    {EncPK EncSK Plain Code Ciphertext Digest : Type} {m : ℕ}
    {na nv : ℕ → ℕ} [∀ n, NeZero (na n)] [∀ n, NeZero (nv n)]
    [Fintype Code] [DecidableEq Code]
    (encScheme : ℕ → PKE EncPK EncSK Plain Ciphertext) (ptc0 : Plain ≃ Code)
    (hash : (n : ℕ) → ZMod (na n) → Digest) (h : Fin m) (p₀ p₁ : Plain)
    (D : (n : ℕ) → FullVoterView EncPK Code Ciphertext Digest m (na n) (nv n) h → Experiment)
    (hLeft : Negligible fun n =>
      Experiment.advantage
        ((encScheme n).cpaExperiment (fun _ _ _ => true)
          (voteSecrecyCPAAdvLeft (encScheme n) ptc0 (hash n) h p₀ p₁ (D n)) false)
        ((encScheme n).cpaExperiment (fun _ _ _ => true)
          (voteSecrecyCPAAdvLeft (encScheme n) ptc0 (hash n) h p₀ p₁ (D n)) true))
    (hRight : Negligible fun n =>
      Experiment.advantage
        ((encScheme n).cpaExperiment (fun _ _ _ => true)
          (voteSecrecyCPAAdvRight (encScheme n) ptc0 (hash n) h p₀ p₁ (D n)) false)
        ((encScheme n).cpaExperiment (fun _ _ _ => true)
          (voteSecrecyCPAAdvRight (encScheme n) ptc0 (hash n) h p₀ p₁ (D n)) true)) :
    Negligible fun n =>
      Experiment.advantage
        (voteSecrecyExperiment (encScheme n) ptc0 (hash n) h p₀ p₁ (D n) false)
        (voteSecrecyExperiment (encScheme n) ptc0 (hash n) h p₀ p₁ (D n) true) :=
  negligible_of_le (hLeft.add hRight) fun n =>
    vote_secrecy_advantage_le_two_cpa (encScheme n) ptc0 (hash n) h p₀ p₁ (D n)

end Papers.arxiv_2311_12710
