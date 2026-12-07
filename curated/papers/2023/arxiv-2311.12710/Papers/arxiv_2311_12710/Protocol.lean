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

public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Languages.Probabilistic.Vector
public import Papers.arxiv_2311_12710.Ballot
import CslibFrontier.Probability.PMF.Uniform

/-!
# Setup, Voting, and Tally Protocols (`arXiv:2311.12710`, §3.1–§3.3)

Formalizes the protocol parameters (§3), Protocol 1 (Setup phase,
`formal-proto:setup-phase--establish-key-material`), Protocol 2 (Cast vote,
`formal-proto:voting-phase-cast-vote`), Protocol 3 (Confirm vote,
`formal-proto:voting-phase-confirm-vote`), Definition 1 (`C_Agre`, `definition:votescag`),
honest execution completeness, honest-CC state agreement (`main.tex:541`), and universal
verifiability of the tally input (`main.tex:548-550`) from Florian Moser, *Short Voting Codes For
Practical Code Voting* (`arXiv:2311.12710`, `main.tex:380-550`).

## Main definitions

* `Papers.arxiv_2311_12710.ProtocolParams`: election parameters and cryptographic primitives
  reusing `Cslib.Crypto.Signature.Scheme` and `Cslib.Crypto.PKE`.
* `Papers.arxiv_2311_12710.VoterSetup`, `Papers.arxiv_2311_12710.setupVoterProg`,
  `Papers.arxiv_2311_12710.VoterSetup.HonestSetupInv`: Protocol 1 (Setup phase).
* `Papers.arxiv_2311_12710.CCState`, `Papers.arxiv_2311_12710.ccCastSign`,
  `Papers.arxiv_2311_12710.ccCastFinalize`, `Papers.arxiv_2311_12710.voterVerifyCast`,
  `Papers.arxiv_2311_12710.ccConfirm`, `Papers.arxiv_2311_12710.voterVerifyConfirm`:
  Protocols 2 and 3 (Voting phase).
* `Papers.arxiv_2311_12710.TallyProof`, `Papers.arxiv_2311_12710.ValidTallyProof`,
  `Papers.arxiv_2311_12710.InVotesAgre`, `Papers.arxiv_2311_12710.agreedEntriesFromProofs`,
  `Papers.arxiv_2311_12710.votesAgreFromProofs`: Definition 1 (`C_Agre`) and proof-based tally
  extraction.

## Main results

* `Papers.arxiv_2311_12710.mem_support_setupVoterProg_iff`: exact support characterization of
  Protocol 1.
* `Papers.arxiv_2311_12710.setup_decrypt_ctE_ptc_eq`: looking up `C = PtC(P)` and encrypting
  `C * PtC⁻¹` decrypts to the voter's intended plain vote `P`.
* `Papers.arxiv_2311_12710.honest_voting_completeness`: full completeness of Setup, Cast,
  Confirm, and Tally agreement.
* `Papers.arxiv_2311_12710.ccState_agreement_of_trace`: all correctly processing control
  components maintain identical `C_Sync`, `C_Cast`, and `C_Conf` (`main.tex:541`).
* `Papers.arxiv_2311_12710.universal_verifiability_sound`,
  `Papers.arxiv_2311_12710.universal_verifiability_complete`,
  `Papers.arxiv_2311_12710.universal_verifiability_ignore_invalid`: universal
  verifiability and Byzantine robustness of `C_Agre` proof exchange (`main.tex:548-550`).
-/

public section

namespace Papers.arxiv_2311_12710

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Protocol parameters (§3, `main.tex:380-391`) -/

/-- Election parameters and cryptographic primitives from §3 (`main.tex:380-391`):
eligible voter list `\mathbf{Id}`, base bijection `PtC`, hash function `H`, EUF-CMA signature
scheme `S` (`Cslib.Crypto.Signature.Scheme`), and IND-CPA public-key encryption scheme `E`
(`Cslib.Crypto.PKE`). -/
structure ProtocolParams
    (Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type)
    (m na nv : ℕ) where
  /-- Eligible voter identifiers `\mathbf{Id}`. -/
  eligible : Finset Id
  /-- Base plain-to-code bijection `PtC : P ≃ C`. -/
  ptc0 : Plain ≃ Code
  /-- Pre-image resistant hash function `H : ℤ_{n_a} → Digest`. -/
  hash : ZMod na → Digest
  /-- EUF-CMA signature scheme `S` over `(Id, E)` messages. -/
  sigScheme : Signature.Scheme SigPK SigSK (Id × Ciphertext) Sig
  /-- IND-CPA public-key encryption scheme `E` over plain votes `Plain`. -/
  encScheme : PKE EncPK EncSK Plain Ciphertext

/-! ### Protocol 1: Setup phase (`main.tex:445-464`) -/

/-- Per-voter output of Protocol 1 (Setup phase, `main.tex:445-464`): the merged ballot `B` sent
to the voter, the `m` partial ballots `b^(i)` sent to `CC^(i)`, the authentication hash
`hCA = Hash(CA)`, and the code-to-ciphertext lookup table `CtE`. -/
@[ext]
structure VoterSetup (Plain Code Ciphertext Digest : Type) (m na nv : ℕ) where
  /-- Merged voter ballot `B = (CtVV, CA, CV, PtC)`. -/
  ballot : Ballot Plain Code na nv
  /-- Control component partial ballots `b^(1), ..., b^(m)`. -/
  partials : Fin m → PartialBallot Code na nv
  /-- Published hash `hCA = Hash(CA)`. -/
  hCA : Digest
  /-- Published ciphertext table `CtE(C) = Enc(C * PtC⁻¹)`. -/
  ctE : Code → Ciphertext

/-- Encrypt `msgOf c` independently for every `c : Code` using `encScheme.encrypt encPk`. -/
noncomputable def encryptAllCodesWith {EncPK EncSK Plain Code Ciphertext : Type}
    [Fintype Code] (encScheme : PKE EncPK EncSK Plain Ciphertext)
    (encPk : EncPK) (msgOf : Code → Plain) : ProbComp (Code → Ciphertext) := do
  let e := Fintype.equivFin Code
  let vec ← OracleComp.pi (fun i : Fin (Fintype.card Code) =>
    encScheme.encrypt encPk (msgOf (e.symm i)))
  return fun c => vec (e c)

/-- Encrypt `ptc.symm c` independently for every `c : Code` using `encScheme.encrypt encPk`. -/
noncomputable def encryptAllCodes {EncPK EncSK Plain Code Ciphertext : Type}
    [Fintype Code] (encScheme : PKE EncPK EncSK Plain Ciphertext)
    (encPk : EncPK) (ptc : Plain ≃ Code) : ProbComp (Code → Ciphertext) :=
  encryptAllCodesWith encScheme encPk ptc.symm

/-- `encryptAllCodes` is `encryptAllCodesWith` evaluated on `ptc.symm`. -/
theorem encryptAllCodes_eq_with {EncPK EncSK Plain Code Ciphertext : Type}
    [Fintype Code] (encScheme : PKE EncPK EncSK Plain Ciphertext)
    (encPk : EncPK) (ptc : Plain ≃ Code) :
    encryptAllCodes encScheme encPk ptc = encryptAllCodesWith encScheme encPk ptc.symm := by
  rfl

/-- Encrypt `msgOf c` for all `c : Code` and overwrite entry `c₀` with a given ciphertext
`ctStar` (used in hybrid reductions for vote secrecy). -/
noncomputable def encryptAllCodesReplace {EncPK EncSK Plain Code Ciphertext : Type}
    [Fintype Code] [DecidableEq Code] (encScheme : PKE EncPK EncSK Plain Ciphertext)
    (encPk : EncPK) (msgOf : Code → Plain) (c₀ : Code) (ctStar : Ciphertext) :
    ProbComp (Code → Ciphertext) := do
  let ctE ← encryptAllCodesWith encScheme encPk msgOf
  return Function.update ctE c₀ ctStar

private theorem eval_pi_map_update_congr {n : ℕ} {α : Fin n → Type}
    (p q : (i : Fin n) → ProbComp (α i)) (j : Fin n) (x : α j)
    (heq : ∀ i, i ≠ j → ProbComp.eval (p i) = ProbComp.eval (q i)) :
    (ProbComp.eval (OracleComp.pi p)).map (fun r => Function.update r j x) =
      (ProbComp.eval (OracleComp.pi q)).map (fun r => Function.update r j x) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [OracleComp.pi_succ, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind,
        PMF.map_comp, Function.comp_def, Fin.update_cons_zero, PMF.bind_const]
      congr 1
      exact ProbComp.eval_pi_congr fun i => heq i.succ (Fin.succ_ne_zero i)
    | succ k =>
      simp only [OracleComp.pi_succ, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind,
        PMF.map_comp, Function.comp_def, ← Fin.cons_update]
      rw [heq 0 (Fin.succ_ne_zero k).symm]
      refine congrArg (ProbComp.eval (q 0)).bind (funext fun y => ?_)
      have hsub := ih (fun i => p i.succ) (fun i => q i.succ) k x
        (fun i hi => heq i.succ (fun h => hi (Fin.succ_injective _ h)))
      simpa only [PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map (Fin.cons y)) hsub

/-- Sampling `ctStar ← encScheme.encrypt encPk m` and placing it at coordinate `c₀` via
`encryptAllCodesReplace` has the exact same distribution as `encryptAllCodesWith` on
`Function.update msgOf c₀ m`. -/
theorem eval_bind_encryptAllCodesReplace {EncPK EncSK Plain Code Ciphertext : Type}
    [Fintype Code] [DecidableEq Code] (encScheme : PKE EncPK EncSK Plain Ciphertext)
    (encPk : EncPK) (msgOf : Code → Plain) (c₀ : Code) (m : Plain) :
    ProbComp.eval (do
        let ctStar ← encScheme.encrypt encPk m
        encryptAllCodesReplace encScheme encPk msgOf c₀ ctStar) =
      ProbComp.eval (encryptAllCodesWith encScheme encPk (Function.update msgOf c₀ m)) := by
  let e := Fintype.equivFin Code
  let p : Fin (Fintype.card Code) → ProbComp Ciphertext :=
    fun i => encScheme.encrypt encPk (msgOf (e.symm i))
  let q : Fin (Fintype.card Code) → ProbComp Ciphertext :=
    fun i => encScheme.encrypt encPk (Function.update msgOf c₀ m (e.symm i))
  have hre : ∀ ctStar : Ciphertext,
      (fun ctE : Code → Ciphertext => Function.update ctE c₀ ctStar) ∘
          (fun (vec : Fin (Fintype.card Code) → Ciphertext) c => vec (e c)) =
        (fun (vec : Fin (Fintype.card Code) → Ciphertext) c => vec (e c)) ∘
          (fun vec => Function.update vec (e c₀) ctStar) := by
    intro ctStar
    funext vec c
    simp only [Function.comp_apply]
    by_cases hc : c = c₀
    · subst hc; simp
    · have hne : e c ≠ e c₀ := fun h => hc (e.injective h)
      simp [hc, hne]
  have hcongr : ∀ ctStar : Ciphertext,
      (ProbComp.eval (OracleComp.pi p)).map (fun vec => Function.update vec (e c₀) ctStar) =
        (ProbComp.eval (OracleComp.pi q)).map (fun vec => Function.update vec (e c₀) ctStar) := by
    intro ctStar
    refine eval_pi_map_update_congr p q (e c₀) ctStar fun i hi => ?_
    have hne : e.symm i ≠ c₀ := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
    simp [p, q, hne]
  have hq0 : q (e c₀) = encScheme.encrypt encPk m := by
    simp [q, e]
  simp only [encryptAllCodesReplace, encryptAllCodesWith, bind_pure_comp, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.map_comp]
  have hstep :
      (ProbComp.eval (encScheme.encrypt encPk m)).bind (fun ctStar =>
        (ProbComp.eval (OracleComp.pi p)).map
          ((fun ctE => Function.update ctE c₀ ctStar) ∘ fun vec c => vec (e c))) =
      ((ProbComp.eval (q (e c₀))).bind (fun ctStar =>
        (ProbComp.eval (OracleComp.pi q)).map
          (fun vec => Function.update vec (e c₀) ctStar))).map (fun vec c => vec (e c)) := by
    rw [hq0, PMF.map_bind]
    refine congrArg (ProbComp.eval (encScheme.encrypt encPk m)).bind (funext fun ctStar => ?_)
    rw [hre ctStar, ← PMF.map_comp, hcongr ctStar]
  simpa [p, q, e] using hstep.trans (congrArg (PMF.map fun vec c => vec (e c))
    (ProbComp.eval_bind_pi_update q (e c₀)))

/-- Sampling `m` independent partial ballots via `OracleComp.replicateFin` evaluates to the
uniform distribution on `Fin m → PartialBallot Code na nv`. -/
theorem eval_replicateFin_genPartialBallotProg (m : ℕ) (Code : Type)
    [Fintype Code] [DecidableEq Code] (na nv : ℕ) [NeZero na] [NeZero nv] :
    ProbComp.eval (OracleComp.replicateFin m (genPartialBallotProg Code na nv)) =
      uniformOfFintype (Fin m → PartialBallot Code na nv) := by
  rw [OracleComp.replicateFin_eq_pi, ProbComp.eval_pi]
  ext f
  simp only [PMF.pi_apply, eval_genPartialBallotProg, genPartialBallotPMF_apply,
    uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, ENNReal.inv_pow, Nat.cast_pow]

/-- A table `ctE : Code → Ciphertext` is in the support of `encryptAllCodes` if and only if each
entry `ctE c` is in the support of `encScheme.encrypt encPk (ptc.symm c)`. -/
theorem mem_support_encryptAllCodes_iff {EncPK EncSK Plain Code Ciphertext : Type}
    [Fintype Code] (encScheme : PKE EncPK EncSK Plain Ciphertext)
    (encPk : EncPK) (ptc : Plain ≃ Code) (ctE : Code → Ciphertext) :
    ctE ∈ (ProbComp.eval (encryptAllCodes encScheme encPk ptc)).support ↔
      ∀ c : Code, ctE c ∈ (ProbComp.eval (encScheme.encrypt encPk (ptc.symm c))).support := by
  let e := Fintype.equivFin Code
  have heval :
      ProbComp.eval (encryptAllCodes encScheme encPk ptc) =
        (ProbComp.eval (OracleComp.pi (fun i : Fin (Fintype.card Code) =>
          encScheme.encrypt encPk (ptc.symm (e.symm i))))).map (fun vec c => vec (e c)) := by
    simp [encryptAllCodes, encryptAllCodesWith, bind_pure_comp, e]
  rw [heval, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨vec, hvec, rfl⟩ c
    have hmem := (ProbComp.mem_support_pi_iff _ vec).mp hvec (e c)
    simpa [e] using hmem
  · intro h
    refine ⟨fun i => ctE (e.symm i),
      (ProbComp.mem_support_pi_iff _ _).mpr fun i => h (e.symm i), ?_⟩
    funext c
    simp [e]

/-- Protocol 1 (`formal-proto:setup-phase--establish-key-material`, `main.tex:445-464`) executed
for a single voter: generates `m` independent partial ballots, merges them into `B`, computes
`hCA = Hash(CA)`, and encrypts `PtC⁻¹(c)` for each `c ∈ C`. -/
noncomputable def setupVoterProg
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (encPk : EncPK) : ProbComp (VoterSetup Plain Code Ciphertext Digest m na nv) := do
  let partials ← OracleComp.replicateFin m (genPartialBallotProg Code na nv)
  let ballot := mergePartialBallots params.ptc0 partials
  let hCA := params.hash ballot.ca
  let ctE ← encryptAllCodes params.encScheme encPk ballot.ptc
  return ⟨ballot, partials, hCA, ctE⟩

/-- Structural invariant characterizing every valid output of Protocol 1 (`setupVoterProg`). -/
def VoterSetup.HonestSetupInv
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (encPk : EncPK) (setup : VoterSetup Plain Code Ciphertext Digest m na nv) : Prop :=
  setup.ballot = mergePartialBallots params.ptc0 setup.partials ∧
  setup.hCA = params.hash setup.ballot.ca ∧
  ∀ c : Code, setup.ctE c ∈
    (ProbComp.eval (params.encScheme.encrypt encPk (setup.ballot.ptc.symm c))).support

/-- Field-level characterization of `VoterSetup.HonestSetupInv`. -/
theorem VoterSetup.honestSetupInv_iff
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (encPk : EncPK) (setup : VoterSetup Plain Code Ciphertext Digest m na nv) :
    setup.HonestSetupInv params encPk ↔
      setup.ballot = mergePartialBallots params.ptc0 setup.partials ∧
      setup.hCA = params.hash setup.ballot.ca ∧
      ∀ c : Code, setup.ctE c ∈
        (ProbComp.eval (params.encScheme.encrypt encPk (setup.ballot.ptc.symm c))).support := by rfl

/-- Exact support characterization of Protocol 1 (`setupVoterProg`). -/
theorem mem_support_setupVoterProg_iff
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (encPk : EncPK) (setup : VoterSetup Plain Code Ciphertext Digest m na nv) :
    setup ∈ (ProbComp.eval (setupVoterProg params encPk)).support ↔
      setup.HonestSetupInv params encPk := by
  simp only [setupVoterProg, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff]
  constructor
  · rintro ⟨partials, _, ctE, hctE, heq⟩
    have hballot : setup.ballot = mergePartialBallots params.ptc0 partials := by
      rw [heq]
    have hparts : setup.partials = partials := by
      rw [heq]
    have hhca : setup.hCA = params.hash (mergePartialBallots params.ptc0 partials).ca := by
      rw [heq]
    have hcte : setup.ctE = ctE := by
      rw [heq]
    refine ⟨by rw [hballot, hparts], by rw [hhca, hballot], ?_⟩
    intro c
    rw [hcte, hballot]
    exact (mem_support_encryptAllCodes_iff params.encScheme encPk _ ctE).mp hctE c
  · rintro ⟨hballot, hhca, hctE⟩
    refine ⟨setup.partials, ?_, setup.ctE, ?_, ?_⟩
    · rw [OracleComp.replicateFin_eq_pi, ProbComp.mem_support_pi_iff]
      intro i
      rw [eval_genPartialBallotProg]
      exact mem_support_genPartialBallotPMF _
    · rw [mem_support_encryptAllCodes_iff]
      intro c
      simpa [hballot] using hctE c
    · exact VoterSetup.ext hballot rfl (by rw [hhca, hballot]) rfl

/-- **Encoding correctness of Protocol 1 (`main.tex:458, 481`)**: when `E` is correct and setup is
honest, looking up the voter's short code `C = PtC(P)` and retrieving `CtE(C)` yields a ciphertext
that decrypts to the voter's exact plain vote `P`. -/
theorem setup_decrypt_ctE_ptc_eq
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    {params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv}
    (hEnc : params.encScheme.Correct)
    {encPk : EncPK} {encSk : EncSK}
    (hkeys : (encPk, encSk) ∈ (ProbComp.eval params.encScheme.keyGen).support)
    {setup : VoterSetup Plain Code Ciphertext Digest m na nv}
    (hSetup : setup.HonestSetupInv params encPk) (p : Plain) :
    params.encScheme.decrypt encSk (setup.ctE (setup.ballot.ptc p)) = some p := by
  have hmem := hSetup.2.2 (setup.ballot.ptc p)
  rw [Equiv.symm_apply_apply] at hmem
  exact hEnc (encPk, encSk) hkeys p (setup.ctE (setup.ballot.ptc p)) hmem

/-! ### Protocols 2 & 3: Control component state & transitions (`main.tex:467-536`) -/

/-- Local state of one control component during Protocols 2 and 3 (`main.tex:472-532`) and for
constructing tally proofs in §3.3 (`main.tex:548`). -/
@[ext]
structure CCState (Id Ciphertext Sig : Type) (m na : ℕ) where
  /-- Set `C_Sync` of voter identifiers that have initiated casting (`main.tex:489`). -/
  cSync : Finset Id
  /-- Map `C_Cast` of cast ciphertexts `(Id, E)` (`main.tex:498`), at most one per `Id`. -/
  cCast : Id → Option Ciphertext
  /-- Map `C_Conf` of confirmed ciphertexts `(Id, E)` (`main.tex:525`). -/
  cConf : Id → Option Ciphertext
  /-- Collected valid signatures `{σ^(j)}` on `(Id, E)` for cast votes (`main.tex:496, 548`). -/
  castSigs : Id → Option (Fin m → Sig)
  /-- Collected confirmation secrets `CA` for confirmed votes (`main.tex:522, 548`). -/
  confAuth : Id → Option (ZMod na)

/-- Initial empty control-component state before the voting phase starts. -/
@[expose, simps]
def CCState.empty (Id Ciphertext Sig : Type) (m na : ℕ) : CCState Id Ciphertext Sig m na where
  cSync := ∅
  cCast := fun _ => none
  cConf := fun _ => none
  castSigs := fun _ => none
  confAuth := fun _ => none

/-- Protocol 2, first half (`main.tex:486-491`): on receiving `(id, c)`, an honest control
component checks `id ∈ eligible` and `id ∉ st.cSync`, inserts `id` into `cSync`, looks up
`e = ctE id c`, and signs `(id, e)`. Returns `none` if any assertion fails. -/
noncomputable def ccCastSign
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (ctE : Id → Code → Ciphertext) (sk : SigSK)
    (st : CCState Id Ciphertext Sig m na) (id : Id) (c : Code) :
    Option (CCState Id Ciphertext Sig m na × ProbComp Sig) :=
  if id ∈ params.eligible ∧ id ∉ st.cSync then
    let st' : CCState Id Ciphertext Sig m na :=
      { st with cSync := insert id st.cSync }
    some (st', params.sigScheme.sign sk (id, ctE id c))
  else
    none

/-- Protocol 2, second half (`main.tex:496-501`): after exchanging signatures `{σ^(j)}`, an honest
control component verifies all `m` signatures on `(id, ctE id c)`, records `(id, ctE id c)` in
`cCast` together with the signatures, and outputs `vv^(i) = (partial id).ctvv c`. -/
def ccCastFinalize
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (partialBallot : Id → PartialBallot Code na nv)
    (ctE : Id → Code → Ciphertext) (st : CCState Id Ciphertext Sig m na)
    (id : Id) (c : Code) (sigs : Fin m → Sig) :
    Option (CCState Id Ciphertext Sig m na × ZMod nv) :=
  let e := ctE id c
  if id ∈ params.eligible ∧ id ∈ st.cSync ∧ st.cCast id = none ∧
      ∀ j : Fin m, params.sigScheme.verify (pk j) (id, e) (sigs j) = true then
    let st' : CCState Id Ciphertext Sig m na :=
      { st with
        cCast := Function.update st.cCast id (some e)
        castSigs := Function.update st.castSigs id (some sigs) }
    some (st', (partialBallot id).ctvv c)
  else
    none

/-- Voter's verification check at the end of Protocol 2 (`main.tex:504-505`):
asserts `VV = ⊕_{i=1}^m vv^(i)`. -/
def voterVerifyCast {Plain Code : Type*} {m na nv : ℕ}
    (B : Ballot Plain Code na nv) (c : Code) (vvs : Fin m → ZMod nv) : Prop :=
  B.ctvv c = ∑ i : Fin m, vvs i

/-- Protocol 3 (`formal-proto:voting-phase-confirm-vote`, `main.tex:510-532`): on receiving
`(id, ca)`, an honest control component asserts `(id, e) ∈ C_Cast` and `Hash(ca) = hCA id`,
records `(id, e)` in `C_Conf` along with `ca`, and outputs `cv^(i) = (partial id).cv`. -/
def ccConfirm
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (hCA : Id → Digest) (partialBallot : Id → PartialBallot Code na nv)
    (st : CCState Id Ciphertext Sig m na) (id : Id) (ca : ZMod na) :
    Option (CCState Id Ciphertext Sig m na × ZMod nv) :=
  match st.cCast id with
  | none => none
  | some e =>
    if params.hash ca = hCA id then
      let st' : CCState Id Ciphertext Sig m na :=
        { st with
          cConf := Function.update st.cConf id (some e)
          confAuth := Function.update st.confAuth id (some ca) }
      some (st', (partialBallot id).cv)
    else
      none

/-- Semantic characterization of `ccConfirm` succeeding. -/
theorem ccConfirm_eq_some_iff
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (hCA : Id → Digest) (partialBallot : Id → PartialBallot Code na nv)
    (st st' : CCState Id Ciphertext Sig m na) (id : Id) (ca : ZMod na) (cvShare : ZMod nv) :
    ccConfirm params hCA partialBallot st id ca = some (st', cvShare) ↔
      ∃ e, st.cCast id = some e ∧ params.hash ca = hCA id ∧
        st' = { st with
          cConf := Function.update st.cConf id (some e)
          confAuth := Function.update st.confAuth id (some ca) } ∧
        cvShare = (partialBallot id).cv := by
  unfold ccConfirm
  cases hcast : st.cCast id with
  | none => simp
  | some e =>
    by_cases hhca : params.hash ca = hCA id
    · simp only [hhca, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, exists_eq_left', true_and]
      tauto
    · simp [hhca]

/-- Voter's verification check at the end of Protocol 3 (`main.tex:530`):
asserts `CV = ⊕_{i=1}^m cv^(i)`. -/
def voterVerifyConfirm {Plain Code : Type*} {m na nv : ℕ}
    (B : Ballot Plain Code na nv) (cvs : Fin m → ZMod nv) : Prop :=
  B.cv = ∑ i : Fin m, cvs i

/-! ### Tally phase & Definition 1 (`definition:votescag`, `main.tex:538-550`) -/

/-- A self-contained proof accompanying a confirmed vote during the tally phase (`main.tex:548`):
the voter identifier `Id`, ciphertext `E`, confirmation authentication secret `CA`, and one
signature `σ^(i)` from each control component `i ∈ [1, m]`. -/
@[ext]
structure TallyProof (Id Ciphertext Sig : Type) (m na : ℕ) where
  /-- Eligible voter identifier `Id`. -/
  voter : Id
  /-- Encrypted vote `E`. -/
  ciphertext : Ciphertext
  /-- Confirmation authentication secret `CA ∈ ℤ_{n_a}`. -/
  ca : ZMod na
  /-- Control-component signatures `{σ^(i)}` over `(Id, E)`. -/
  sigs : Fin m → Sig

instance TallyProof.instDecidableEq {Id Ciphertext Sig : Type} {m na : ℕ}
    [DecidableEq Id] [DecidableEq Ciphertext] [DecidableEq Sig] :
    DecidableEq (TallyProof Id Ciphertext Sig m na) := fun p₁ p₂ =>
  decidable_of_iff
    (p₁.voter = p₂.voter ∧ p₁.ciphertext = p₂.ciphertext ∧ p₁.ca = p₂.ca ∧ p₁.sigs = p₂.sigs)
    ⟨fun ⟨h1, h2, h3, h4⟩ => TallyProof.ext h1 h2 h3 h4,
      fun h => by subst h; exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Validity of a `TallyProof` against public election data `(eligible, pk, hCA)`:
`Id` is eligible, `Hash(CA) = hCA_Id`, and every `σ^(i)` verifies on `(Id, E)` under `pk^(i)`. -/
def ValidTallyProof
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest)
    (proof : TallyProof Id Ciphertext Sig m na) : Prop :=
  proof.voter ∈ params.eligible ∧
  params.hash proof.ca = hCA proof.voter ∧
  ∀ i : Fin m, params.sigScheme.verify (pk i) (proof.voter, proof.ciphertext) (proof.sigs i) = true

/-- Field-level characterization of `ValidTallyProof`. -/
theorem validTallyProof_iff
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest)
    (proof : TallyProof Id Ciphertext Sig m na) :
    ValidTallyProof params pk hCA proof ↔
      proof.voter ∈ params.eligible ∧
      params.hash proof.ca = hCA proof.voter ∧
      ∀ i : Fin m,
        params.sigScheme.verify (pk i) (proof.voter, proof.ciphertext)
          (proof.sigs i) = true := by rfl

/-- Per-voter membership in `C_Agre`: `(id, e)` has an eligible voter `id`, a known preimage `CA`
of `hCA id`, and a valid signature from every control component `i ∈ [1, m]`. -/
def InVotesAgreForVoter
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (id : Id) (e : Ciphertext) : Prop :=
  id ∈ params.eligible ∧
  (∃ ca : ZMod na, params.hash ca = hCA id) ∧
  ∀ i : Fin m, ∃ σ : Sig, params.sigScheme.verify (pk i) (id, e) σ = true

/-- **Definition 1 (`definition:votescag`, `main.tex:543-546`)**: `C_Agre` contains all ciphertext
entries `E` for which there exists an eligible voter `Id` whose `CA` is known (`Hash(CA) = hCA`)
and from every control component `i ∈ [1, m]` there exists a valid signature `σ^(i)` over
`(Id, E)`. -/
def InVotesAgre
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (e : Ciphertext) : Prop :=
  ∃ id : Id, InVotesAgreForVoter params pk hCA id e

/-- A ciphertext satisfies Definition 1 (`InVotesAgre`) if and only if there exists a valid
`TallyProof` for it. -/
theorem inVotesAgre_iff_exists_validTallyProof
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (e : Ciphertext) :
    InVotesAgre params pk hCA e ↔
      ∃ proof : TallyProof Id Ciphertext Sig m na,
        proof.ciphertext = e ∧ ValidTallyProof params pk hCA proof := by
  constructor
  · rintro ⟨id, hid, ⟨ca, hca⟩, hsigs⟩
    choose sigs hsigs using hsigs
    exact ⟨⟨id, e, ca, sigs⟩, rfl, hid, hca, hsigs⟩
  · rintro ⟨proof, rfl, hid, hca, hsigs⟩
    exact ⟨proof.voter, hid, ⟨proof.ca, hca⟩, fun i => ⟨proof.sigs i, hsigs i⟩⟩

/-- Extract a `TallyProof` for voter `id` from an honest control component's local state after
confirmation (`main.tex:548`). -/
def CCState.extractProof {Id Ciphertext Sig : Type} {m na : ℕ}
    (st : CCState Id Ciphertext Sig m na) (id : Id) :
    Option (TallyProof Id Ciphertext Sig m na) :=
  match st.cConf id, st.confAuth id, st.castSigs id with
  | some e, some ca, some sigs => some ⟨id, e, ca, sigs⟩
  | _, _, _ => none

/-- The deduplicated set of agreed `(Id, E)` entries computed by any control component or
third-party auditor from a pool of `TallyProof`s (`main.tex:548-550`). -/
noncomputable def agreedEntriesFromProofs
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest)
    (proofs : Finset (TallyProof Id Ciphertext Sig m na)) :
    Finset (Id × Ciphertext) := by
  classical
  exact (proofs.filter fun p => ValidTallyProof params pk hCA p).image fun p =>
    (p.voter, p.ciphertext)

/-- The set of agreed ciphertexts `C_Agre` computed from a pool of `TallyProof`s (`main.tex:548`).
-/
noncomputable def votesAgreFromProofs
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest)
    (proofs : Finset (TallyProof Id Ciphertext Sig m na)) :
    Finset Ciphertext := by
  classical
  exact (agreedEntriesFromProofs params pk hCA proofs).image Prod.snd

/-- Membership characterization of `agreedEntriesFromProofs`. -/
theorem mem_agreedEntriesFromProofs_iff
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest)
    (proofs : Finset (TallyProof Id Ciphertext Sig m na)) (id : Id) (e : Ciphertext) :
    (id, e) ∈ agreedEntriesFromProofs params pk hCA proofs ↔
      ∃ p ∈ proofs, p.voter = id ∧ p.ciphertext = e ∧ ValidTallyProof params pk hCA p := by
  classical
  unfold agreedEntriesFromProofs
  simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨p, ⟨hp, hval⟩, h1, h2⟩
    exact ⟨p, hp, h1, h2, hval⟩
  · rintro ⟨p, hp, h1, h2, hval⟩
    exact ⟨p, ⟨hp, hval⟩, h1, h2⟩

/-- `votesAgreFromProofs` has cardinality at most `agreedEntriesFromProofs`. -/
theorem card_votesAgreFromProofs_le
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest)
    (proofs : Finset (TallyProof Id Ciphertext Sig m na)) :
    (votesAgreFromProofs params pk hCA proofs).card ≤
      (agreedEntriesFromProofs params pk hCA proofs).card := by
  classical
  simpa [votesAgreFromProofs] using
    Finset.card_image_le (s := agreedEntriesFromProofs params pk hCA proofs) (f := Prod.snd)

/-! ### Honest execution completeness (`§3.1–§3.3`) -/

/-- **Honest execution completeness of Protocols 1, 2, 3 and Tally (`main.tex:445-550`)**:
when Setup is honest, `S` and `E` are correct, and an eligible voter `id` casts plain vote `p`
using `c = B.ptc p` and confirms with `B.ca` across all `m` honest control components:
1. every CC accepts the cast request and generates a valid signature on `(id, e)`;
2. every CC finalizes the cast and returns `vv^(i)` passing `voterVerifyCast`;
3. every CC confirms `(id, e)` and returns `cv^(i)` passing `voterVerifyConfirm`;
4. every CC extracts a `ValidTallyProof` witnessing `InVotesAgre e`, and `decrypt e = some p`. -/
theorem honest_voting_completeness
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    {params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv}
    (hSig : params.sigScheme.Correct) (hEnc : params.encScheme.Correct)
    {encPk : EncPK} {encSk : EncSK}
    (hEncKeys : (encPk, encSk) ∈ (ProbComp.eval params.encScheme.keyGen).support)
    {pk : Fin m → SigPK} {sk : Fin m → SigSK}
    (hSigKeys : ∀ i : Fin m, (pk i, sk i) ∈ (ProbComp.eval params.sigScheme.keyGen).support)
    {setup : Id → VoterSetup Plain Code Ciphertext Digest m na nv}
    (hSetup : ∀ id, (setup id).HonestSetupInv params encPk)
    {id : Id} (hid : id ∈ params.eligible) (p : Plain)
    {st : Fin m → CCState Id Ciphertext Sig m na}
    (hFresh : ∀ i : Fin m, id ∉ (st i).cSync ∧ (st i).cCast id = none)
    {sigs : Fin m → Sig}
    (hSigs : ∀ i : Fin m, sigs i ∈
      (ProbComp.eval (params.sigScheme.sign (sk i)
        (id, (setup id).ctE ((setup id).ballot.ptc p)))).support) :
    let c := (setup id).ballot.ptc p
    let e := (setup id).ctE c
    ∃ (stCast stConf : Fin m → CCState Id Ciphertext Sig m na)
      (vvs cvs : Fin m → ZMod nv),
      (∀ i : Fin m,
        ∃ stSync sigProg,
          ccCastSign params (fun v => (setup v).ctE) (sk i) (st i) id c =
            some (stSync, sigProg) ∧
          sigs i ∈ (ProbComp.eval sigProg).support ∧
          ccCastFinalize params pk (fun v => (setup v).partials i) (fun v => (setup v).ctE)
            stSync id c sigs = some (stCast i, vvs i) ∧
          ccConfirm params (fun v => (setup v).hCA) (fun v => (setup v).partials i)
            (stCast i) id (setup id).ballot.ca = some (stConf i, cvs i) ∧
          ∃ proof, (stConf i).extractProof id = some proof ∧
            proof.ciphertext = e ∧
            ValidTallyProof params pk (fun v => (setup v).hCA) proof) ∧
      voterVerifyCast (setup id).ballot c vvs ∧
      voterVerifyConfirm (setup id).ballot cvs ∧
      InVotesAgre params pk (fun v => (setup v).hCA) e ∧
      params.encScheme.decrypt encSk e = some p := by
  intro c e
  have hVer : ∀ j : Fin m, params.sigScheme.verify (pk j) (id, e) (sigs j) = true := fun j =>
    hSig (pk j, sk j) (hSigKeys j) (id, e) (sigs j) (hSigs j)
  let stSyncFn : Fin m → CCState Id Ciphertext Sig m na := fun i =>
    { st i with cSync := insert id (st i).cSync }
  let stCastFn : Fin m → CCState Id Ciphertext Sig m na := fun i =>
    { stSyncFn i with
      cCast := Function.update (stSyncFn i).cCast id (some e)
      castSigs := Function.update (stSyncFn i).castSigs id (some sigs) }
  let stConfFn : Fin m → CCState Id Ciphertext Sig m na := fun i =>
    { stCastFn i with
      cConf := Function.update (stCastFn i).cConf id (some e)
      confAuth := Function.update (stCastFn i).confAuth id (some (setup id).ballot.ca) }
  let vvs : Fin m → ZMod nv := fun i => ((setup id).partials i).ctvv c
  let cvs : Fin m → ZMod nv := fun i => ((setup id).partials i).cv
  refine ⟨stCastFn, stConfFn, vvs, cvs, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨stSyncFn i, params.sigScheme.sign (sk i) (id, e), ?_, hSigs i, ?_, ?_, ?_⟩
    · simp [ccCastSign, hid, (hFresh i).1, stSyncFn, e]
    · simp [ccCastFinalize, hid, (hFresh i).2, hVer, stSyncFn, stCastFn, vvs, e]
    · have hhca : params.hash (setup id).ballot.ca = (setup id).hCA := (hSetup id).2.1.symm
      simp [ccConfirm, stCastFn, stConfFn, hhca, cvs]
    · refine ⟨⟨id, e, (setup id).ballot.ca, sigs⟩, ?_, rfl, hid, (hSetup id).2.1.symm, hVer⟩
      simp [CCState.extractProof, stConfFn, stCastFn]
  · unfold voterVerifyCast
    rw [(hSetup id).1]
    rfl
  · unfold voterVerifyConfirm
    rw [(hSetup id).1]
    rfl
  · exact ⟨id, hid, ⟨(setup id).ballot.ca, (hSetup id).2.1.symm⟩, fun i => ⟨sigs i, hVer i⟩⟩
  · exact setup_decrypt_ctE_ptc_eq hEnc hEncKeys (hSetup id) p

/-! ### Control component state agreement & universal verifiability (`§3.3`, `main.tex:541-550`) -/

/-- A protocol action processed by a control component during the voting phase. -/
inductive CCAction (Id Code Sig : Type) (m na : ℕ) where
  /-- Begin casting for `(id, c)` (Protocol 2, L486-491). -/
  | castSign (id : Id) (c : Code)
  /-- Finalize casting for `(id, c)` with collected signatures `sigs` (Protocol 2, L496-499). -/
  | castFinalize (id : Id) (c : Code) (sigs : Fin m → Sig)
  /-- Confirm vote for `id` with confirmation secret `ca` (Protocol 3, L521-526). -/
  | confirm (id : Id) (ca : ZMod na)

/-- Voter identifier targeted by a `CCAction`. -/
@[expose]
def CCAction.voter {Id Code Sig : Type} {m na : ℕ} : CCAction Id Code Sig m na → Id
  | .castSign id _ => id
  | .castFinalize id _ _ => id
  | .confirm id _ => id

/-- Deterministic state-transition component of an honest control component on one `CCAction`
(matching `ccCastSign`, `ccCastFinalize`, `ccConfirm` on the shared public state). -/
def ccStateStep
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (st : CCState Id Ciphertext Sig m na) (act : CCAction Id Code Sig m na) :
    CCState Id Ciphertext Sig m na :=
  match act with
  | .castSign id _ =>
    if id ∈ params.eligible ∧ id ∉ st.cSync then
      { st with cSync := insert id st.cSync }
    else st
  | .castFinalize id c sigs =>
    let e := ctE id c
    if id ∈ params.eligible ∧ id ∈ st.cSync ∧ st.cCast id = none ∧
        ∀ j : Fin m, params.sigScheme.verify (pk j) (id, e) (sigs j) = true then
      { st with
        cCast := Function.update st.cCast id (some e)
        castSigs := Function.update st.castSigs id (some sigs) }
    else st
  | .confirm id ca =>
    match st.cCast id with
    | none => st
    | some e =>
      if params.hash ca = hCA id then
        { st with
          cConf := Function.update st.cConf id (some e)
          confAuth := Function.update st.confAuth id (some ca) }
      else st

/-- Stateful execution step of an honest control component calling `ccCastSign`,
`ccCastFinalize`, and `ccConfirm` with its own private signing key `sk` and private partial
ballots `partialBallot`, leaving the state unchanged if a step's assertions fail. -/
noncomputable def ccExecStep
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (sk : SigSK) (partialBallot : Id → PartialBallot Code na nv)
    (st : CCState Id Ciphertext Sig m na) (act : CCAction Id Code Sig m na) :
    CCState Id Ciphertext Sig m na :=
  match act with
  | .castSign id c =>
    match ccCastSign params ctE sk st id c with
    | some (st', _) => st'
    | none => st
  | .castFinalize id c sigs =>
    match ccCastFinalize params pk partialBallot ctE st id c sigs with
    | some (st', _) => st'
    | none => st
  | .confirm id ca =>
    match ccConfirm params hCA partialBallot st id ca with
    | some (st', _) => st'
    | none => st

/-- Evaluating `ccStateStep` on `.confirm id ca` when `st.cCast id = some e` and
`params.hash ca = hCA id`. -/
theorem ccStateStep_confirm_eq
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (st : CCState Id Ciphertext Sig m na) (id : Id) (ca : ZMod na) (e : Ciphertext)
    (hcast : st.cCast id = some e) (hhca : params.hash ca = hCA id) :
    ccStateStep params pk hCA ctE st (.confirm id ca) =
      { st with
        cConf := Function.update st.cConf id (some e)
        confAuth := Function.update st.confAuth id (some ca) } := by
  have hh : params.hash ca = hCA id := hhca
  simp [ccStateStep, hcast, hh]

/-- Run a trace of actions on an initial `CCState`. -/
def ccRunTrace
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (st : CCState Id Ciphertext Sig m na) (trace : List (CCAction Id Code Sig m na)) :
    CCState Id Ciphertext Sig m na :=
  trace.foldl (ccStateStep params pk hCA ctE) st

/-- Execute a trace of protocol actions on an honest control component parameterized by its private
signing key `sk` and private partial ballots `partialBallot`. -/
noncomputable def ccExecTrace
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (sk : SigSK) (partialBallot : Id → PartialBallot Code na nv)
    (st : CCState Id Ciphertext Sig m na) (trace : List (CCAction Id Code Sig m na)) :
    CCState Id Ciphertext Sig m na :=
  trace.foldl (ccExecStep params pk hCA ctE sk partialBallot) st

/-- An honest control component's state transition `ccExecStep` is independent of its private
signing key `sk` and private `partialBallot`, coinciding with `ccStateStep`. -/
theorem ccExecStep_eq_ccStateStep
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (sk : SigSK) (partialBallot : Id → PartialBallot Code na nv)
    (st : CCState Id Ciphertext Sig m na) (act : CCAction Id Code Sig m na) :
    ccExecStep params pk hCA ctE sk partialBallot st act =
      ccStateStep params pk hCA ctE st act := by
  cases act with
  | castSign id c =>
    by_cases hcond : id ∈ params.eligible ∧ id ∉ st.cSync <;>
      simp [ccExecStep, ccCastSign, ccStateStep, hcond]
  | castFinalize id c sigs =>
    simp only [ccExecStep, ccCastFinalize, ccStateStep]
    split_ifs <;> rfl
  | confirm id ca =>
    simp only [ccExecStep, ccConfirm, ccStateStep]
    cases st.cCast id with
    | none => rfl
    | some e =>
      split_ifs <;> rfl

/-- Executing a trace via `ccExecTrace` with any private `(sk, partialBallot)` produces the same
`CCState` as `ccRunTrace`. -/
theorem ccExecTrace_eq_ccRunTrace
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (sk : SigSK) (partialBallot : Id → PartialBallot Code na nv)
    (st : CCState Id Ciphertext Sig m na) (trace : List (CCAction Id Code Sig m na)) :
    ccExecTrace params pk hCA ctE sk partialBallot st trace =
      ccRunTrace params pk hCA ctE st trace := by
  unfold ccExecTrace ccRunTrace
  induction trace generalizing st with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, ccExecStep_eq_ccStateStep params pk hCA ctE sk partialBallot]
    exact ih _

/-- State invariant preserved by every honest control component step: every cast or confirmed
entry is backed by an eligible voter, valid signatures from all `m` CCs, and (when confirmed)
a matching `CA` preimage. -/
def CCState.ValidInv
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (st : CCState Id Ciphertext Sig m na) : Prop :=
  (∀ id ∈ st.cSync, id ∈ params.eligible) ∧
  (∀ id e, st.cCast id = some e →
    id ∈ st.cSync ∧ (∃ c : Code, e = ctE id c) ∧
    ∃ sigs, st.castSigs id = some sigs ∧
      ∀ j : Fin m, params.sigScheme.verify (pk j) (id, e) (sigs j) = true) ∧
  (∀ id e, st.cConf id = some e →
    st.cCast id = some e ∧ ∃ ca, st.confAuth id = some ca ∧ params.hash ca = hCA id)

/-- The empty state satisfies `CCState.ValidInv`. -/
theorem ccState_empty_validInv
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext) :
    (CCState.empty Id Ciphertext Sig m na).ValidInv params pk hCA ctE := by
  refine ⟨fun _ h => (Finset.notMem_empty _ h).elim, ?_, ?_⟩
  · intro _ _ h; simp [CCState.empty] at h
  · intro _ _ h; simp [CCState.empty] at h

/-- Every `ccStateStep` preserves `CCState.ValidInv`. -/
theorem ccStateStep_preserves_validInv
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    {st : CCState Id Ciphertext Sig m na}
    (hInv : st.ValidInv params pk hCA ctE) (act : CCAction Id Code Sig m na) :
    (ccStateStep params pk hCA ctE st act).ValidInv params pk hCA ctE := by
  rcases hInv with ⟨hSync, hCast, hConf⟩
  cases act with
  | castSign id c =>
    simp only [ccStateStep]
    split_ifs with hcond
    · refine ⟨?_, ?_, hConf⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hcond.1
        · exact hSync v hv'
      · intro v e hv
        obtain ⟨hs, hc, hsigs⟩ := hCast v e hv
        exact ⟨Finset.mem_insert_of_mem hs, hc, hsigs⟩
    · exact ⟨hSync, hCast, hConf⟩
  | castFinalize id c sigs =>
    simp only [ccStateStep]
    split_ifs with hcond
    · rcases hcond with ⟨_, hidSync, hCastNone, hVer⟩
      refine ⟨hSync, ?_, ?_⟩
      · intro v e hv
        by_cases hveq : v = id
        · subst hveq
          simp only [Function.update_self, Option.some.injEq] at hv
          subst hv
          exact ⟨hidSync, ⟨c, rfl⟩, ⟨sigs, by simp, hVer⟩⟩
        · simp only [Function.update_of_ne hveq] at hv
          obtain ⟨hs, hc, s, hsEq, hsVer⟩ := hCast v e hv
          exact ⟨hs, hc, ⟨s, by simp [hveq, hsEq], hsVer⟩⟩
      · intro v e hv
        obtain ⟨hcast, hauth⟩ := hConf v e hv
        have hne : v ≠ id := by
          rintro rfl
          rw [hCastNone] at hcast
          cases hcast
        exact ⟨by simp [hne, hcast], hauth⟩
    · exact ⟨hSync, hCast, hConf⟩
  | confirm id ca =>
    simp only [ccStateStep]
    cases hcastId : st.cCast id with
    | none => exact ⟨hSync, hCast, hConf⟩
    | some e₀ =>
      split_ifs with hhca
      · refine ⟨hSync, hCast, ?_⟩
        intro v e hv
        by_cases hveq : v = id
        · subst hveq
          simp only [Function.update_self, Option.some.injEq] at hv
          subst hv
          exact ⟨hcastId, ⟨ca, by simp, hhca⟩⟩
        · simp only [Function.update_of_ne hveq] at hv
          obtain ⟨hvc, ca', hca', hh⟩ := hConf v e hv
          exact ⟨hvc, ⟨ca', by simp [hveq, hca'], hh⟩⟩
      · exact ⟨hSync, hCast, hConf⟩

/-- Any trace starting from `CCState.empty` preserves `CCState.ValidInv`. -/
theorem ccRunTrace_validInv
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (trace : List (CCAction Id Code Sig m na)) :
    (ccRunTrace params pk hCA ctE (CCState.empty Id Ciphertext Sig m na) trace).ValidInv
      params pk hCA ctE := by
  unfold ccRunTrace
  induction trace using List.reverseRecOn with
  | nil => exact ccState_empty_validInv params pk hCA ctE
  | append_singleton xs x ih =>
    rw [List.foldl_concat]
    exact ccStateStep_preserves_validInv params pk hCA ctE ih x

private theorem ccStateStep_castSign_fields
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (st : CCState Id Ciphertext Sig m na) (id : Id) (c : Code) :
    (ccStateStep params pk hCA ctE st (.castSign id c)).cCast = st.cCast ∧
    (ccStateStep params pk hCA ctE st (.castSign id c)).cConf = st.cConf ∧
    (ccStateStep params pk hCA ctE st (.castSign id c)).castSigs = st.castSigs ∧
    (ccStateStep params pk hCA ctE st (.castSign id c)).confAuth = st.confAuth := by
  simp only [ccStateStep]
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem ccStateStep_confirm_none
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (st : CCState Id Ciphertext Sig m na) (id : Id) (ca : ZMod na)
    (h : st.cCast id = none) :
    ccStateStep params pk hCA ctE st (.confirm id ca) = st := by
  simp [ccStateStep, h]

private theorem ccStateStep_confirm_some
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (st : CCState Id Ciphertext Sig m na) (id : Id) (ca : ZMod na) (e : Ciphertext)
    (h : st.cCast id = some e) :
    ccStateStep params pk hCA ctE st (.confirm id ca) =
      if params.hash ca = hCA id then
        { st with
          cConf := Function.update st.cConf id (some e)
          confAuth := Function.update st.confAuth id (some ca) }
      else st := by
  simp [ccStateStep, h]

private theorem ccStateStep_comm_of_ne
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (st : CCState Id Ciphertext Sig m na)
    {a b : CCAction Id Code Sig m na} (hne : a.voter ≠ b.voter) :
    ccStateStep params pk hCA ctE (ccStateStep params pk hCA ctE st a) b =
      ccStateStep params pk hCA ctE (ccStateStep params pk hCA ctE st b) a := by
  cases a with
  | castSign id₁ c₁ =>
    cases b with
    | castSign id₂ c₂ =>
      simp only [CCAction.voter] at hne
      by_cases h1 : id₁ ∈ params.eligible ∧ id₁ ∉ st.cSync <;>
        by_cases h2 : id₂ ∈ params.eligible ∧ id₂ ∉ st.cSync <;>
        simp [ccStateStep, h1, h2, hne, hne.symm, Finset.insert_comm]
    | castFinalize id₂ c₂ sigs₂ =>
      simp only [CCAction.voter] at hne
      by_cases h1 : id₁ ∈ params.eligible ∧ id₁ ∉ st.cSync <;>
        by_cases h2 : id₂ ∈ params.eligible ∧ id₂ ∈ st.cSync ∧ st.cCast id₂ = none ∧
          ∀ j : Fin m, params.sigScheme.verify (pk j) (id₂, ctE id₂ c₂) (sigs₂ j) = true <;>
        simp [ccStateStep, h1, h2, hne.symm]
    | confirm id₂ ca₂ =>
      have hcs := (ccStateStep_castSign_fields params pk hCA ctE st id₁ c₁).1
      cases hcast : st.cCast id₂ with
      | none =>
        rw [ccStateStep_confirm_none params pk hCA ctE _ id₂ ca₂ (hcs ▸ hcast),
          ccStateStep_confirm_none params pk hCA ctE st id₂ ca₂ hcast]
      | some e₂ =>
        rw [ccStateStep_confirm_some params pk hCA ctE _ id₂ ca₂ e₂ (hcs ▸ hcast),
          ccStateStep_confirm_some params pk hCA ctE st id₂ ca₂ e₂ hcast]
        by_cases h1 : id₁ ∈ params.eligible ∧ id₁ ∉ st.cSync <;>
          by_cases h2 : params.hash ca₂ = hCA id₂ <;>
          simp [ccStateStep, h1, h2]
  | castFinalize id₁ c₁ sigs₁ =>
    cases b with
    | castSign id₂ c₂ =>
      simp only [CCAction.voter] at hne
      by_cases h1 : id₁ ∈ params.eligible ∧ id₁ ∈ st.cSync ∧ st.cCast id₁ = none ∧
          ∀ j : Fin m, params.sigScheme.verify (pk j) (id₁, ctE id₁ c₁) (sigs₁ j) = true <;>
        by_cases h2 : id₂ ∈ params.eligible ∧ id₂ ∉ st.cSync <;>
        simp [ccStateStep, h1, h2, hne]
    | castFinalize id₂ c₂ sigs₂ =>
      simp only [CCAction.voter] at hne
      by_cases h1 : id₁ ∈ params.eligible ∧ id₁ ∈ st.cSync ∧ st.cCast id₁ = none ∧
          ∀ j : Fin m, params.sigScheme.verify (pk j) (id₁, ctE id₁ c₁) (sigs₁ j) = true <;>
        by_cases h2 : id₂ ∈ params.eligible ∧ id₂ ∈ st.cSync ∧ st.cCast id₂ = none ∧
          ∀ j : Fin m, params.sigScheme.verify (pk j) (id₂, ctE id₂ c₂) (sigs₂ j) = true <;>
        simp [ccStateStep, h1, h2, hne, hne.symm, Function.update_comm hne]
    | confirm id₂ ca₂ =>
      simp only [CCAction.voter] at hne
      have hcf_cast :
          (ccStateStep params pk hCA ctE st (.castFinalize id₁ c₁ sigs₁)).cCast id₂ =
            st.cCast id₂ := by
        simp only [ccStateStep]
        split_ifs <;> simp [hne.symm]
      cases hcast : st.cCast id₂ with
      | none =>
        rw [ccStateStep_confirm_none params pk hCA ctE _ id₂ ca₂ (hcf_cast ▸ hcast),
          ccStateStep_confirm_none params pk hCA ctE st id₂ ca₂ hcast]
      | some e₂ =>
        rw [ccStateStep_confirm_some params pk hCA ctE _ id₂ ca₂ e₂ (hcf_cast ▸ hcast),
          ccStateStep_confirm_some params pk hCA ctE st id₂ ca₂ e₂ hcast]
        by_cases h1 : id₁ ∈ params.eligible ∧ id₁ ∈ st.cSync ∧ st.cCast id₁ = none ∧
            ∀ j : Fin m, params.sigScheme.verify (pk j) (id₁, ctE id₁ c₁) (sigs₁ j) = true <;>
          by_cases h2 : params.hash ca₂ = hCA id₂ <;>
          simp [ccStateStep, h1, h2]
  | confirm id₁ ca₁ =>
    cases b with
    | castSign id₂ c₂ =>
      have hcs := (ccStateStep_castSign_fields params pk hCA ctE st id₂ c₂).1
      cases hcast : st.cCast id₁ with
      | none =>
        rw [ccStateStep_confirm_none params pk hCA ctE st id₁ ca₁ hcast,
          ccStateStep_confirm_none params pk hCA ctE _ id₁ ca₁ (hcs ▸ hcast)]
      | some e₁ =>
        rw [ccStateStep_confirm_some params pk hCA ctE st id₁ ca₁ e₁ hcast,
          ccStateStep_confirm_some params pk hCA ctE _ id₁ ca₁ e₁ (hcs ▸ hcast)]
        by_cases h1 : params.hash ca₁ = hCA id₁ <;>
          by_cases h2 : id₂ ∈ params.eligible ∧ id₂ ∉ st.cSync <;>
          simp [ccStateStep, h1, h2]
    | castFinalize id₂ c₂ sigs₂ =>
      simp only [CCAction.voter] at hne
      have hcf_cast :
          (ccStateStep params pk hCA ctE st (.castFinalize id₂ c₂ sigs₂)).cCast id₁ =
            st.cCast id₁ := by
        simp only [ccStateStep]
        split_ifs <;> simp [hne]
      cases hcast : st.cCast id₁ with
      | none =>
        rw [ccStateStep_confirm_none params pk hCA ctE st id₁ ca₁ hcast,
          ccStateStep_confirm_none params pk hCA ctE _ id₁ ca₁ (hcf_cast ▸ hcast)]
      | some e₁ =>
        rw [ccStateStep_confirm_some params pk hCA ctE st id₁ ca₁ e₁ hcast,
          ccStateStep_confirm_some params pk hCA ctE _ id₁ ca₁ e₁ (hcf_cast ▸ hcast)]
        by_cases h1 : params.hash ca₁ = hCA id₁ <;>
          by_cases h2 : id₂ ∈ params.eligible ∧ id₂ ∈ st.cSync ∧ st.cCast id₂ = none ∧
            ∀ j : Fin m, params.sigScheme.verify (pk j) (id₂, ctE id₂ c₂) (sigs₂ j) = true <;>
          simp [ccStateStep, h1, h2]
    | confirm id₂ ca₂ =>
      simp only [CCAction.voter] at hne
      cases hcast1 : st.cCast id₁ with
      | none =>
        cases hcast2 : st.cCast id₂ with
        | none =>
          rw [ccStateStep_confirm_none params pk hCA ctE st id₁ ca₁ hcast1,
            ccStateStep_confirm_none params pk hCA ctE st id₂ ca₂ hcast2,
            ccStateStep_confirm_none params pk hCA ctE st id₁ ca₁ hcast1]
        | some e₂ =>
          rw [ccStateStep_confirm_none params pk hCA ctE st id₁ ca₁ hcast1,
            ccStateStep_confirm_some params pk hCA ctE st id₂ ca₂ e₂ hcast2]
          by_cases h2 : params.hash ca₂ = hCA id₂
          · simp only [h2, ↓reduceIte]
            rw [ccStateStep_confirm_none params pk hCA ctE _ id₁ ca₁ (by simpa using hcast1)]
          · simp [h2, ccStateStep_confirm_none params pk hCA ctE st id₁ ca₁ hcast1]
      | some e₁ =>
        cases hcast2 : st.cCast id₂ with
        | none =>
          rw [ccStateStep_confirm_some params pk hCA ctE st id₁ ca₁ e₁ hcast1,
            ccStateStep_confirm_none params pk hCA ctE st id₂ ca₂ hcast2]
          by_cases h1 : params.hash ca₁ = hCA id₁
          · simp only [h1, ↓reduceIte]
            rw [ccStateStep_confirm_none params pk hCA ctE _ id₂ ca₂ (by simpa using hcast2),
              ccStateStep_confirm_some params pk hCA ctE st id₁ ca₁ e₁ hcast1]
            simp [h1]
          · simp [h1, ccStateStep_confirm_none params pk hCA ctE st id₂ ca₂ hcast2,
              ccStateStep_confirm_some params pk hCA ctE st id₁ ca₁ e₁ hcast1]
        | some e₂ =>
          rw [ccStateStep_confirm_some params pk hCA ctE st id₁ ca₁ e₁ hcast1,
            ccStateStep_confirm_some params pk hCA ctE st id₂ ca₂ e₂ hcast2]
          by_cases h1 : params.hash ca₁ = hCA id₁ <;>
            by_cases h2 : params.hash ca₂ = hCA id₂
          · simp only [h1, h2, ↓reduceIte]
            rw [ccStateStep_confirm_some params pk hCA ctE _ id₂ ca₂ e₂ (by simpa using hcast2),
              ccStateStep_confirm_some params pk hCA ctE _ id₁ ca₁ e₁ (by simpa using hcast1)]
            simp [h1, h2, Function.update_comm hne]
          · simp only [h1, h2, ↓reduceIte]
            rw [ccStateStep_confirm_some params pk hCA ctE _ id₂ ca₂ e₂ (by simpa using hcast2),
              ccStateStep_confirm_some params pk hCA ctE st id₁ ca₁ e₁ hcast1]
            simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte]
            rw [ccStateStep_confirm_some params pk hCA ctE st id₂ ca₂ e₂ hcast2,
              ccStateStep_confirm_some params pk hCA ctE _ id₁ ca₁ e₁ (by simpa using hcast1)]
            simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte]
            rw [ccStateStep_confirm_some params pk hCA ctE st id₂ ca₂ e₂ hcast2,
              ccStateStep_confirm_some params pk hCA ctE st id₁ ca₁ e₁ hcast1]
            simp [h1, h2]

private theorem list_filter_eq_cons {α : Type*} (p : α → Bool) :
    ∀ (l : List α) {a : α} {t : List α},
      l.filter p = a :: t →
      ∃ pref suf, l = pref ++ a :: suf ∧ (∀ x ∈ pref, p x = false) ∧ t = suf.filter p
  | [], _, _, h => by simp at h
  | x :: xs, a, t, h => by
    by_cases hx : p x = true
    · simp only [List.filter_cons, hx, ↓reduceIte, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], xs, rfl, fun _ hmem => by simp at hmem, rfl⟩
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      simp only [List.filter_cons, hxf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pref, suf, rfl, hpref, ht⟩ := list_filter_eq_cons p xs h
      refine ⟨x :: pref, suf, rfl, ?_, ht⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hxf
      · exact hpref y hy'

private theorem ccRunTrace_append_cons_comm
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (st : CCState Id Ciphertext Sig m na)
    (pref suf : List (CCAction Id Code Sig m na)) (a : CCAction Id Code Sig m na)
    (hne : ∀ x ∈ pref, x.voter ≠ a.voter) :
    ccRunTrace params pk hCA ctE st (pref ++ a :: suf) =
      ccRunTrace params pk hCA ctE (ccStateStep params pk hCA ctE st a) (pref ++ suf) := by
  induction pref generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, ccRunTrace, List.foldl_cons] at ih ⊢
    have hxne : x.voter ≠ a.voter := hne x (by simp)
    rw [← ccStateStep_comm_of_ne params pk hCA ctE st hxne]
    exact ih (ccStateStep params pk hCA ctE st x) fun y hy => hne y (by simp [hy])

private theorem ccRunTrace_eq_of_filter_voter_eq
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext) :
    ∀ (trace₁ : List (CCAction Id Code Sig m na))
      (st : CCState Id Ciphertext Sig m na)
      (trace₂ : List (CCAction Id Code Sig m na)),
      (∀ id : Id,
        trace₁.filter (fun a => decide (a.voter = id)) =
          trace₂.filter (fun a => decide (a.voter = id))) →
      ccRunTrace params pk hCA ctE st trace₁ = ccRunTrace params pk hCA ctE st trace₂
  | [], st, [], _ => rfl
  | [], st, b :: bs, h => by
    have hb := h b.voter
    simp at hb
  | a :: rest₁, st, trace₂, h => by
    have ha := h a.voter
    simp only [List.filter_cons, decide_true, ↓reduceIte] at ha
    obtain ⟨pref, suf, rfl, hpref, hsuf⟩ :=
      list_filter_eq_cons (fun x => decide (x.voter = a.voter)) trace₂ ha.symm
    have hrest : ∀ id : Id,
        rest₁.filter (fun x => decide (x.voter = id)) =
          (pref ++ suf).filter (fun x => decide (x.voter = id)) := by
      intro id
      by_cases hid : a.voter = id
      · subst hid
        have hprefEmpty : pref.filter (fun x => decide (x.voter = a.voter)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp [hpref x hx]
        rw [List.filter_append, hprefEmpty, List.nil_append]
        exact hsuf
      · have hid' := h id
        have hne1 : decide (a.voter = id) = false := decide_eq_false hid
        simp only [List.filter_cons, hne1, Bool.false_eq_true, ↓reduceIte,
          List.filter_append] at hid' ⊢
        exact hid'
    rw [ccRunTrace_append_cons_comm params pk hCA ctE st pref suf a
      (fun x hx => by simpa using hpref x hx)]
    simpa [ccRunTrace] using
      ccRunTrace_eq_of_filter_voter_eq params pk hCA ctE rest₁
        (ccStateStep params pk hCA ctE st a) (pref ++ suf) hrest

/-- **Honest CC state agreement (`main.tex:541`)**: two honest control components starting from
`CCState.empty` with (possibly distinct) private signing keys `sk₁, sk₂` and private partial
ballots `pb₁, pb₂`, executing Protocols 2 and 3 (`ccExecTrace`) on traces `trace₁, trace₂` that
preserve per-voter action order (allowing arbitrary interleaving across distinct voters), reach the
exact same `cSync`, `cCast`, and `cConf` (indeed, identical `CCState`). -/
theorem ccState_agreement_of_trace
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (sk₁ sk₂ : SigSK) (pb₁ pb₂ : Id → PartialBallot Code na nv)
    (trace₁ trace₂ : List (CCAction Id Code Sig m na))
    (hOrder : ∀ id : Id,
      trace₁.filter (fun a => decide (a.voter = id)) =
        trace₂.filter (fun a => decide (a.voter = id))) :
    let st₁ := ccExecTrace params pk hCA ctE sk₁ pb₁ (CCState.empty Id Ciphertext Sig m na) trace₁
    let st₂ := ccExecTrace params pk hCA ctE sk₂ pb₂ (CCState.empty Id Ciphertext Sig m na) trace₂
    st₁ = st₂ ∧ st₁.cSync = st₂.cSync ∧ st₁.cCast = st₂.cCast ∧ st₁.cConf = st₂.cConf := by
  have heq :
      ccExecTrace params pk hCA ctE sk₁ pb₁ (CCState.empty Id Ciphertext Sig m na) trace₁ =
        ccExecTrace params pk hCA ctE sk₂ pb₂ (CCState.empty Id Ciphertext Sig m na) trace₂ := by
    rw [ccExecTrace_eq_ccRunTrace, ccExecTrace_eq_ccRunTrace]
    exact ccRunTrace_eq_of_filter_voter_eq params pk hCA ctE trace₁
      (CCState.empty Id Ciphertext Sig m na) trace₂ hOrder
  exact ⟨heq, congrArg CCState.cSync heq, congrArg CCState.cCast heq, congrArg CCState.cConf heq⟩

/-- Every confirmed entry `(id, e)` in an honest control component satisfying `ValidInv` yields a
`ValidTallyProof` via `extractProof`, hence satisfies `InVotesAgreForVoter` and `InVotesAgre`. -/
theorem ccState_extractProof_valid
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    {st : CCState Id Ciphertext Sig m na}
    (hInv : st.ValidInv params pk hCA ctE) {id : Id} {e : Ciphertext}
    (hConf : st.cConf id = some e) :
    ∃ proof, st.extractProof id = some proof ∧
      proof.voter = id ∧ proof.ciphertext = e ∧
      ValidTallyProof params pk hCA proof ∧
      InVotesAgre params pk hCA e := by
  rcases hInv with ⟨hSync, hCast, hConfInv⟩
  obtain ⟨hCastId, ca, hca, hhca⟩ := hConfInv id e hConf
  obtain ⟨hSyncId, _, sigs, hsigs, hVer⟩ := hCast id e hCastId
  have hidElig : id ∈ params.eligible := hSync id hSyncId
  refine ⟨⟨id, e, ca, sigs⟩, ?_, rfl, rfl, ⟨hidElig, hhca, hVer⟩,
    ⟨id, hidElig, ⟨ca, hhca⟩, fun i => ⟨sigs i, hVer i⟩⟩⟩
  simp [CCState.extractProof, hConf, hca, hsigs]

/-- **Universal verifiability — soundness (`main.tex:548-550`)**: every entry in
`agreedEntriesFromProofs` (and `votesAgreFromProofs`) computed by any verifier satisfies
Definition 1 (`InVotesAgreForVoter` / `InVotesAgre`), even if dishonest control components inject
arbitrary forged or malformed proofs. -/
theorem universal_verifiability_sound
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest)
    (proofs : Finset (TallyProof Id Ciphertext Sig m na)) :
    (∀ id e, (id, e) ∈ agreedEntriesFromProofs params pk hCA proofs →
      InVotesAgreForVoter params pk hCA id e) ∧
    (∀ e, e ∈ votesAgreFromProofs params pk hCA proofs →
      InVotesAgre params pk hCA e) := by
  classical
  have h1 : ∀ id e, (id, e) ∈ agreedEntriesFromProofs params pk hCA proofs →
      InVotesAgreForVoter params pk hCA id e := by
    intro id e hmem
    unfold agreedEntriesFromProofs at hmem
    rcases Finset.mem_image.mp hmem with ⟨proof, hfilt, heq⟩
    have hval := (Finset.mem_filter.mp hfilt).2
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨hval.1, ⟨proof.ca, hval.2.1⟩, fun i => ⟨proof.sigs i, hval.2.2 i⟩⟩
  refine ⟨h1, ?_⟩
  intro e hmem
  unfold votesAgreFromProofs at hmem
  rcases Finset.mem_image.mp hmem with ⟨⟨id, e'⟩, hpair, rfl⟩
  exact ⟨id, h1 id e' hpair⟩

/-- **Universal verifiability — monotonicity & Byzantine completeness (`main.tex:548-550`)**:
whenever an honest control component holds a confirmed vote `(id, e)` and broadcasts its valid
proof `proof`, any proof pool `proofs` containing `proof` (regardless of arbitrary additions or
omissions by dishonest control components) includes `(id, e)` in `agreedEntriesFromProofs` and
`e` in `votesAgreFromProofs`. -/
theorem universal_verifiability_complete
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest)
    {proofs : Finset (TallyProof Id Ciphertext Sig m na)}
    {proof : TallyProof Id Ciphertext Sig m na}
    (hmem : proof ∈ proofs) (hval : ValidTallyProof params pk hCA proof) :
    (proof.voter, proof.ciphertext) ∈ agreedEntriesFromProofs params pk hCA proofs ∧
    proof.ciphertext ∈ votesAgreFromProofs params pk hCA proofs := by
  classical
  have hpair : (proof.voter, proof.ciphertext) ∈ agreedEntriesFromProofs params pk hCA proofs := by
    unfold agreedEntriesFromProofs
    exact Finset.mem_image.mpr ⟨proof, Finset.mem_filter.mpr ⟨hmem, hval⟩, rfl⟩
  refine ⟨hpair, ?_⟩
  unfold votesAgreFromProofs
  exact Finset.mem_image.mpr ⟨(proof.voter, proof.ciphertext), hpair, rfl⟩

/-- **Byzantine robustness of proof exchange (`main.tex:548`)**: adding invalid proofs submitted
by dishonest control components leaves `agreedEntriesFromProofs` and `votesAgreFromProofs`
unchanged. -/
theorem universal_verifiability_ignore_invalid
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq (TallyProof Id Ciphertext Sig m na)]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest)
    (honestProofs bogusProofs : Finset (TallyProof Id Ciphertext Sig m na))
    (hbogus : ∀ p ∈ bogusProofs, ¬ ValidTallyProof params pk hCA p) :
    agreedEntriesFromProofs params pk hCA (honestProofs ∪ bogusProofs) =
      agreedEntriesFromProofs params pk hCA honestProofs ∧
    votesAgreFromProofs params pk hCA (honestProofs ∪ bogusProofs) =
      votesAgreFromProofs params pk hCA honestProofs := by
  classical
  have hfilt :
      (honestProofs ∪ bogusProofs).filter (fun p => ValidTallyProof params pk hCA p) =
        honestProofs.filter (fun p => ValidTallyProof params pk hCA p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp | hp, hval⟩
      · exact ⟨hp, hval⟩
      · exact (hbogus p hp hval).elim
    · rintro ⟨hp, hval⟩
      exact ⟨Or.inl hp, hval⟩
  have hEntries :
      agreedEntriesFromProofs params pk hCA (honestProofs ∪ bogusProofs) =
        agreedEntriesFromProofs params pk hCA honestProofs := by
    unfold agreedEntriesFromProofs
    convert congrArg (Finset.image fun p => (p.voter, p.ciphertext)) hfilt
  refine ⟨hEntries, ?_⟩
  unfold votesAgreFromProofs
  rw [hEntries]

end Papers.arxiv_2311_12710
