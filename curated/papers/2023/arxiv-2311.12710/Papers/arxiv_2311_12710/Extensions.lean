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

public import Papers.arxiv_2311_12710.Verifiability
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Extensions and Joint Protocol Non-Vacuity (`arXiv:2311.12710`, §3.4)

Formalizes the protocol extensions of Florian Moser, *Short Voting Codes For Practical Code
Voting* (`arXiv:2311.12710`, §3.4, `main.tex:552-593`), together with unconditional non-degenerate
joint-hypothesis witnesses for all protocol predicates:

1. **Multi-issue `k`-out-of-`n` elections with varying eligibility (`main.tex:562-570`)**:
   independent voting-code sets and permutations per issue, `k`-out-of-`n` eligibility-aware vote
   validation, uniform ballot secrecy under at least one honest control component, and separate
   per-issue tallying.
2. **Audit of the setup component (`protocol:extensions:audit-setup`, `main.tex:572-578`)**:
   deterministic verification check for audited voters, secrecy of unaudited ballots when at least
   one control component generates its partial ballot honestly, and the exact hypergeometric
   cheating-detection probability `1 - C(N + n - c, n) / C(N + n, n)` (including certainty for
   `c > N` and the linear lower bound `n / (N + n)` for `c ≥ 1`).
3. **Concrete non-degenerate joint witnesses**: an unconditional witness on `m = 3` control
   components, `Plain = Code = Fin 3` (`Yes`/`No`/`Abstain`, non-abelian `S_3`), `n_a = 17`,
   `n_v = 13`, `|Id| = 5` with 4 eligible voters and 1 ineligible voter, simultaneously satisfying
   `PKE.Correct`, `Signature.Scheme.Correct`, `VoterSetup.HonestSetupInv`, `ValidTallyProof`,
   `InVotesAgre`, `ValidVerifiableTally`, `HonestCCLogInv`, `ValidMultiIssueVote`, and
   `SetupAuditCheck`.

## Main definitions

* `Papers.arxiv_2311_12710.MultiIssueConfig`: multi-issue `k`-out-of-`n` election configuration
  with per-issue eligibility sets, base bijections, and selection counts.
* `Papers.arxiv_2311_12710.MultiIssuePartialBallot`,
  `Papers.arxiv_2311_12710.MultiIssueBallot`,
  `Papers.arxiv_2311_12710.mergeMultiIssuePartialBallots`: multi-issue partial/merged ballots
  and deterministic merging.
* `Papers.arxiv_2311_12710.ValidMultiIssueVote`,
  `Papers.arxiv_2311_12710.separateIssueTally`: eligibility-aware `k`-out-of-`n` vote validation
  and separate per-issue tallying.
* `Papers.arxiv_2311_12710.SetupAuditCheck`,
  `Papers.arxiv_2311_12710.setupAuditDetectProb`,
  `Papers.arxiv_2311_12710.setupAuditMissProb`: deterministic setup-audit verification predicate
  and hypergeometric audit detection/miss probabilities.

## Main results

* `Papers.arxiv_2311_12710.mergeMultiIssue_uniform_of_honest_cc`: multi-issue ballot merging
  yields the exact uniform distribution whenever at least one control component is honest.
* `Papers.arxiv_2311_12710.validMultiIssueVote_ptc_image_iff`: encoding `k` plain choices per
  eligible issue through `B.ptc` passes multi-issue vote validation if and only if the plain
  choices satisfy eligibility and cardinality constraints.
* `Papers.arxiv_2311_12710.setupAuditCheck_iff_honestSetupInv`: deterministic setup audit
  completeness and soundness against `VoterSetup.HonestSetupInv`.
* `Papers.arxiv_2311_12710.setup_audit_secrecy_of_honest_cc`: unaudited voters retain exact
  uniform ballot secrecy whenever at least one control component generates its partial ballot
  honestly (`main.tex:576`).
* `Papers.arxiv_2311_12710.setupAudit_miss_prob_eq`,
  `Papers.arxiv_2311_12710.setupAudit_detect_prob_eq`,
  `Papers.arxiv_2311_12710.setupAudit_detect_prob_eq_one_of_gt`,
  `Papers.arxiv_2311_12710.setupAudit_detect_prob_ge_linear`: exact hypergeometric detection
  formulas and bounds for the setup audit (`main.tex:578`).
* `Papers.arxiv_2311_12710.protocol_joint_nonvacuity`: unconditional non-degenerate joint
  witness across all protocol structures and predicates.
-/

public section

namespace Papers.arxiv_2311_12710

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal

/-! ### Multi-issue `k`-out-of-`n` elections with varying eligibility (`main.tex:562-570`) -/

/-- Configuration for a multi-issue `k`-out-of-`n` election with varying voter eligibility
(`main.tex:562-568`). -/
structure MultiIssueConfig (Id Issue : Type) (Plain Code : Issue → Type) where
  /-- Eligible voter identifiers per issue `j`. -/
  eligible : Issue → Finset Id
  /-- Base plain-to-code bijection `PtC_j : P_j ≃ C_j` for each issue `j`. -/
  ptc0 : ∀ j : Issue, Plain j ≃ Code j
  /-- Required number `k_j` of selected voting options out of `|C_j|` for issue `j`. -/
  selectCount : Issue → ℕ

/-- Per-control-component partial ballot for a multi-issue election (`main.tex:565`): carries an
independent verification map and permutation share for every issue, alongside shared `ca`, `cv`. -/
@[ext]
structure MultiIssuePartialBallot (Issue : Type) (Code : Issue → Type) (na nv : ℕ) where
  /-- Per-issue code-to-vote-verification map `Ctvv_j : C_j → ℤ_{n_v}`. -/
  ctvv : ∀ j : Issue, Code j → ZMod nv
  /-- Confirm-authentication share `ca ∈ ℤ_{n_a}`. -/
  ca : ZMod na
  /-- Confirm-verification share `cv ∈ ℤ_{n_v}`. -/
  cv : ZMod nv
  /-- Per-issue voting-code permutation share `p_j ∈ P_{|C_j|}`. -/
  perm : ∀ j : Issue, Equiv.Perm (Code j)

/-- Merged voter ballot for a multi-issue election (`main.tex:565`). -/
@[ext]
structure MultiIssueBallot (Issue : Type) (Plain Code : Issue → Type) (na nv : ℕ) where
  /-- Per-issue merged verification map `CtVV_j : C_j → ℤ_{n_v}`. -/
  ctvv : ∀ j : Issue, Code j → ZMod nv
  /-- Confirm authentication secret `CA ∈ ℤ_{n_a}`. -/
  ca : ZMod na
  /-- Confirm verification code `CV ∈ ℤ_{n_v}`. -/
  cv : ZMod nv
  /-- Per-issue voter bijection `PtC_j : P_j ≃ C_j`. -/
  ptc : ∀ j : Issue, Plain j ≃ Code j

/-- Equivalence between `MultiIssuePartialBallot` and its 4-tuple of fields. -/
@[expose, simps]
def MultiIssuePartialBallot.equivTuple (Issue : Type) (Code : Issue → Type) (na nv : ℕ) :
    MultiIssuePartialBallot Issue Code na nv ≃
      (∀ j : Issue, Code j → ZMod nv) × ZMod na × ZMod nv × (∀ j : Issue, Equiv.Perm (Code j))
    where
  toFun b := (b.ctvv, b.ca, b.cv, b.perm)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `MultiIssueBallot` and its 4-tuple of fields. -/
@[expose, simps]
def MultiIssueBallot.equivTuple (Issue : Type) (Plain Code : Issue → Type) (na nv : ℕ) :
    MultiIssueBallot Issue Plain Code na nv ≃
      (∀ j : Issue, Code j → ZMod nv) × ZMod na × ZMod nv × (∀ j : Issue, Plain j ≃ Code j) where
  toFun B := (B.ctvv, B.ca, B.cv, B.ptc)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance MultiIssuePartialBallot.instFintype
    {Issue : Type} {Code : Issue → Type} [Fintype Issue] [DecidableEq Issue]
    [∀ j, Fintype (Code j)] [∀ j, DecidableEq (Code j)] {na nv : ℕ} [NeZero na] [NeZero nv] :
    Fintype (MultiIssuePartialBallot Issue Code na nv) :=
  Fintype.ofEquiv _ (MultiIssuePartialBallot.equivTuple Issue Code na nv).symm

instance MultiIssuePartialBallot.instNonempty
    {Issue : Type} {Code : Issue → Type} {na nv : ℕ} :
    Nonempty (MultiIssuePartialBallot Issue Code na nv) :=
  ⟨⟨fun _ _ => 0, 0, 0, fun _ => 1⟩⟩

noncomputable instance MultiIssueBallot.instFintype
    {Issue : Type} {Plain Code : Issue → Type} [Fintype Issue] [DecidableEq Issue]
    [∀ j, Fintype (Plain j)] [∀ j, DecidableEq (Plain j)]
    [∀ j, Fintype (Code j)] [∀ j, DecidableEq (Code j)] {na nv : ℕ} [NeZero na] [NeZero nv] :
    Fintype (MultiIssueBallot Issue Plain Code na nv) :=
  Fintype.ofEquiv _ (MultiIssueBallot.equivTuple Issue Plain Code na nv).symm

/-- Deterministically merge `m` multi-issue partial ballots (`main.tex:565`). -/
@[expose, simps]
def mergeMultiIssuePartialBallots {Issue : Type} {Plain Code : Issue → Type} {m na nv : ℕ}
    (ptc0 : ∀ j : Issue, Plain j ≃ Code j)
    (partials : Fin m → MultiIssuePartialBallot Issue Code na nv) :
    MultiIssueBallot Issue Plain Code na nv where
  ctvv j c := ∑ i : Fin m, (partials i).ctvv j c
  ca := ∑ i : Fin m, (partials i).ca
  cv := ∑ i : Fin m, (partials i).cv
  ptc j := (ptc0 j).trans (orderedPermProd fun i => (partials i).perm j)

/-- Holding all other `m - 1` multi-issue partial ballots fixed, `mergeMultiIssuePartialBallots`
defines an explicit bijection from control component `h`'s partial ballot to the merged
multi-issue ballot. -/
def mergeMultiIssueUpdateEquiv {Issue : Type} {Plain Code : Issue → Type} {m na nv : ℕ}
    (ptc0 : ∀ j : Issue, Plain j ≃ Code j)
    (partials : Fin m → MultiIssuePartialBallot Issue Code na nv) (h : Fin m) :
    MultiIssuePartialBallot Issue Code na nv ≃ MultiIssueBallot Issue Plain Code na nv where
  toFun b := mergeMultiIssuePartialBallots ptc0 (Function.update partials h b)
  invFun B :=
    { ctvv := fun j c => B.ctvv j c - ∑ i ∈ Finset.univ.erase h, (partials i).ctvv j c
      ca := B.ca - ∑ i ∈ Finset.univ.erase h, (partials i).ca
      cv := B.cv - ∑ i ∈ Finset.univ.erase h, (partials i).cv
      perm := fun j =>
        (permPrefix (fun i => (partials i).perm j) h)⁻¹ *
          ((ptc0 j).symm.trans (B.ptc j)) *
          (permSuffix (fun i => (partials i).perm j) h)⁻¹ }
  left_inv b := by
    ext j c
    · simp only [mergeMultiIssuePartialBallots_ctvv]
      rw [← Finset.add_sum_erase Finset.univ
        (fun i => (Function.update partials h b i).ctvv j c) (Finset.mem_univ h)]
      have hrest :
          ∑ i ∈ Finset.univ.erase h, (Function.update partials h b i).ctvv j c =
            ∑ i ∈ Finset.univ.erase h, (partials i).ctvv j c :=
        Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [hrest, Function.update_self, add_sub_cancel_right]
    · simp only [mergeMultiIssuePartialBallots_ca]
      rw [← Finset.add_sum_erase Finset.univ
        (fun i => (Function.update partials h b i).ca) (Finset.mem_univ h)]
      have hrest :
          ∑ i ∈ Finset.univ.erase h, (Function.update partials h b i).ca =
            ∑ i ∈ Finset.univ.erase h, (partials i).ca :=
        Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [hrest, Function.update_self, add_sub_cancel_right]
    · simp only [mergeMultiIssuePartialBallots_cv]
      rw [← Finset.add_sum_erase Finset.univ
        (fun i => (Function.update partials h b i).cv) (Finset.mem_univ h)]
      have hrest :
          ∑ i ∈ Finset.univ.erase h, (Function.update partials h b i).cv =
            ∑ i ∈ Finset.univ.erase h, (partials i).cv :=
        Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [hrest, Function.update_self, add_sub_cancel_right]
    · simp only [mergeMultiIssuePartialBallots_ptc]
      have htrans :
          (ptc0 j).symm.trans ((ptc0 j).trans
            (orderedPermProd fun i => (Function.update partials h b i).perm j)) =
            orderedPermProd fun i => (Function.update partials h b i).perm j := by
        ext y; simp
      rw [htrans]
      have hfun : (fun i => (Function.update partials h b i).perm j) =
          Function.update (fun i => (partials i).perm j) h (b.perm j) := by
        funext i
        by_cases hi : i = h
        · subst hi; simp
        · simp [hi]
      rw [hfun, orderedPermProd_update, mul_assoc, mul_inv_cancel_right, inv_mul_cancel_left]
  right_inv B := by
    let b0 : MultiIssuePartialBallot Issue Code na nv :=
      { ctvv := fun j c => B.ctvv j c - ∑ i ∈ Finset.univ.erase h, (partials i).ctvv j c
        ca := B.ca - ∑ i ∈ Finset.univ.erase h, (partials i).ca
        cv := B.cv - ∑ i ∈ Finset.univ.erase h, (partials i).cv
        perm := fun j =>
          (permPrefix (fun i => (partials i).perm j) h)⁻¹ *
            ((ptc0 j).symm.trans (B.ptc j)) *
            (permSuffix (fun i => (partials i).perm j) h)⁻¹ }
    change mergeMultiIssuePartialBallots ptc0 (Function.update partials h b0) = B
    ext j x
    · simp only [mergeMultiIssuePartialBallots_ctvv]
      rw [← Finset.add_sum_erase Finset.univ
        (fun i => (Function.update partials h b0 i).ctvv j x) (Finset.mem_univ h)]
      have hrest :
          ∑ i ∈ Finset.univ.erase h, (Function.update partials h b0 i).ctvv j x =
            ∑ i ∈ Finset.univ.erase h, (partials i).ctvv j x :=
        Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [hrest, Function.update_self]
      simp [b0, sub_add_cancel]
    · simp only [mergeMultiIssuePartialBallots_ca]
      rw [← Finset.add_sum_erase Finset.univ
        (fun i => (Function.update partials h b0 i).ca) (Finset.mem_univ h)]
      have hrest :
          ∑ i ∈ Finset.univ.erase h, (Function.update partials h b0 i).ca =
            ∑ i ∈ Finset.univ.erase h, (partials i).ca :=
        Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [hrest, Function.update_self]
      simp [b0, sub_add_cancel]
    · simp only [mergeMultiIssuePartialBallots_cv]
      rw [← Finset.add_sum_erase Finset.univ
        (fun i => (Function.update partials h b0 i).cv) (Finset.mem_univ h)]
      have hrest :
          ∑ i ∈ Finset.univ.erase h, (Function.update partials h b0 i).cv =
            ∑ i ∈ Finset.univ.erase h, (partials i).cv :=
        Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      rw [hrest, Function.update_self]
      simp [b0, sub_add_cancel]
    · simp only [mergeMultiIssuePartialBallots_ptc]
      have hfun :
          (fun i => (Function.update partials h b0 i).perm j) =
            Function.update (fun i => (partials i).perm j) h (b0.perm j) := by
        funext i
        by_cases hi : i = h
        · subst hi; simp
        · simp [hi]
      rw [hfun, orderedPermProd_update]
      have hcancel :
          permPrefix (fun i => (partials i).perm j) h *
              b0.perm j *
              permSuffix (fun i => (partials i).perm j) h =
            (ptc0 j).symm.trans (B.ptc j) := by
        simp only [b0]
        rw [← mul_assoc (permPrefix (fun i => (partials i).perm j) h),
          ← mul_assoc (permPrefix (fun i => (partials i).perm j) h),
          mul_inv_cancel, one_mul, mul_assoc, inv_mul_cancel, mul_one]
      rw [hcancel]
      simp

/-- **Multi-issue ballot uniformity under at least one honest control component**
(`main.tex:565, 576`): for any fixed partial ballots of all `m - 1` corrupt control components,
drawing honest control component `h`'s multi-issue partial ballot uniformly yields the exact
uniform distribution on `MultiIssueBallot`. -/
theorem mergeMultiIssue_uniform_of_honest_cc
    {Issue : Type} {Plain Code : Issue → Type} {m na nv : ℕ}
    [Fintype Issue] [DecidableEq Issue]
    [∀ j, Fintype (Plain j)] [∀ j, DecidableEq (Plain j)]
    [∀ j, Fintype (Code j)] [∀ j, DecidableEq (Code j)]
    [NeZero na] [NeZero nv]
    (ptc0 : ∀ j : Issue, Plain j ≃ Code j)
    (partials : Fin m → MultiIssuePartialBallot Issue Code na nv) (h : Fin m) :
    let _ : Nonempty (MultiIssueBallot Issue Plain Code na nv) :=
      ⟨⟨fun _ _ => 0, 0, 0, ptc0⟩⟩
    (uniformOfFintype (MultiIssuePartialBallot Issue Code na nv)).map
        (fun b => mergeMultiIssuePartialBallots ptc0 (Function.update partials h b)) =
      uniformOfFintype (MultiIssueBallot Issue Plain Code na nv) := by
  let _ : Nonempty (MultiIssueBallot Issue Plain Code na nv) := ⟨⟨fun _ _ => 0, 0, 0, ptc0⟩⟩
  exact uniformOfFintype_map_equiv (mergeMultiIssueUpdateEquiv ptc0 partials h)

/-- Extended vote validation for multi-issue `k`-out-of-`n` elections with varying voter
eligibility (`main.tex:566-568`): a voter `id`'s submitted choice sets are valid iff for every
eligible issue `j` exactly `cfg.selectCount j` distinct voting codes are submitted, and for every
ineligible issue `j` no codes are submitted (`∅`). -/
def ValidMultiIssueVote {Id Issue : Type} {Plain Code : Issue → Type} [DecidableEq Id]
    (cfg : MultiIssueConfig Id Issue Plain Code) (id : Id)
    (choices : ∀ j : Issue, Finset (Code j)) : Prop :=
  ∀ j : Issue,
    if id ∈ cfg.eligible j then (choices j).card = cfg.selectCount j
    else choices j = ∅

/-- Mapping plain choices through a multi-issue ballot's bijections `B.ptc j` passes
`ValidMultiIssueVote` if and only if the plain choices satisfy the exact eligibility and
`k`-out-of-`n` cardinality constraints (`main.tex:566-568`). -/
theorem validMultiIssueVote_ptc_image_iff {Id Issue : Type} {Plain Code : Issue → Type}
    [DecidableEq Id] [∀ j, DecidableEq (Code j)]
    {na nv : ℕ} (cfg : MultiIssueConfig Id Issue Plain Code)
    (B : MultiIssueBallot Issue Plain Code na nv) (id : Id)
    (plainChoices : ∀ j : Issue, Finset (Plain j)) :
    ValidMultiIssueVote cfg id (fun j => (plainChoices j).image (B.ptc j)) ↔
      ∀ j : Issue,
        if id ∈ cfg.eligible j then (plainChoices j).card = cfg.selectCount j
        else plainChoices j = ∅ := by
  constructor <;> intro h j
  · have hj := h j
    by_cases helig : id ∈ cfg.eligible j
    · simp only [helig, ↓reduceIte] at hj ⊢
      rwa [Finset.card_image_of_injective _ (B.ptc j).injective] at hj
    · simp only [helig, ↓reduceIte] at hj ⊢
      exact Finset.image_eq_empty.mp hj
  · have hj := h j
    by_cases helig : id ∈ cfg.eligible j
    · simp only [helig, ↓reduceIte] at hj ⊢
      rw [Finset.card_image_of_injective _ (B.ptc j).injective, hj]
    · simp only [helig, ↓reduceIte] at hj ⊢
      rw [hj, Finset.image_empty]

/-- Per-issue separate tally (`main.tex:570`): tallies issue `j` independently by aggregating
selected plain choices strictly over voters in `voters ∩ cfg.eligible j`. -/
def separateIssueTally {Id Issue : Type} {Plain Code : Issue → Type} [DecidableEq Id]
    (cfg : MultiIssueConfig Id Issue Plain Code) (voters : Finset Id)
    (votes : Id → ∀ j : Issue, Finset (Plain j)) (j : Issue) : Multiset (Plain j) :=
  ((voters ∩ cfg.eligible j).val.map fun id => (votes id j).val).join

/-- Separate per-issue tallying (`main.tex:570`) depends only on voters eligible for issue `j` and
only on their selections for issue `j`, leaking no eligibility or vote data from other issues. -/
theorem separateIssueTally_congr {Id Issue : Type} {Plain Code : Issue → Type} [DecidableEq Id]
    (cfg : MultiIssueConfig Id Issue Plain Code) (voters : Finset Id)
    (votes₁ votes₂ : Id → ∀ j : Issue, Finset (Plain j)) (j : Issue)
    (hagree : ∀ id ∈ voters, id ∈ cfg.eligible j → votes₁ id j = votes₂ id j) :
    separateIssueTally cfg voters votes₁ j = separateIssueTally cfg voters votes₂ j := by
  unfold separateIssueTally
  congr 1
  refine Multiset.map_congr rfl fun id hid => ?_
  have hmem : id ∈ voters ∩ cfg.eligible j := Finset.mem_def.mpr hid
  rw [Finset.mem_inter] at hmem
  rw [hagree id hmem.1 hmem.2]

/-! ### Audit of the setup component (`protocol:extensions:audit-setup`, `main.tex:572-578`) -/

/-- Deterministic setup-audit verification predicate (`main.tex:576-578`): once control components
publish their partial ballots `partials` for an audited voter identifier `id`, any auditor checks
that the setup component computed `B = MergePartialBallots(partials)`, `hCA = Hash(B.ca)`, and
valid encryptions `ctE c` of `B.ptc.symm c` for every code `c : Code`. -/
def SetupAuditCheck
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (encPk : EncPK)
    (partials : Fin m → PartialBallot Code na nv)
    (B : Ballot Plain Code na nv) (hCA : Digest) (ctE : Code → Ciphertext) : Prop :=
  B = mergePartialBallots params.ptc0 partials ∧
  hCA = params.hash B.ca ∧
  ∀ c : Code, ctE c ∈ (ProbComp.eval (params.encScheme.encrypt encPk (B.ptc.symm c))).support

/-- Soundness and completeness of `SetupAuditCheck`: a voter's setup output passes the setup audit
check for `partials` if and only if `⟨partials, B, hCA, ctE⟩` satisfies `VoterSetup.HonestSetupInv`
(`main.tex:578`). -/
theorem setupAuditCheck_iff_honestSetupInv
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (encPk : EncPK) (setup : VoterSetup Plain Code Ciphertext Digest m na nv) :
    SetupAuditCheck params encPk setup.partials setup.ballot setup.hCA setup.ctE ↔
      setup.HonestSetupInv params encPk := by
  rw [SetupAuditCheck, VoterSetup.honestSetupInv_iff params encPk setup]

/-- **Secrecy of unaudited ballots under setup audit (`main.tex:576-578`)**: when every control
component generates independent partial ballots `all : Id → Fin m → PartialBallot Code na nv` and
publishes all partial ballots for audited voters `v ∈ audited`, while an adversary additionally
controls all `m - 1` corrupt control components `j ≠ h` across every voter, the merged ballot
`B_id = MergePartialBallots(all id)` of any unaudited voter (`id ∉ audited`) is uniformly
distributed and stochastically independent of the adversary's full audit view. -/
theorem setup_audit_secrecy_of_honest_cc
    {Id Plain Code : Type} {m na nv : ℕ}
    [Fintype Id] [DecidableEq Id] [Fintype Plain] [DecidableEq Plain]
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (audited : Finset Id) {id : Id} (hUnaudited : id ∉ audited)
    (h : Fin m) :
    let _ : Nonempty (Ballot Plain Code na nv) := Ballot.nonempty_of_equiv ptc0
    (uniformOfFintype (Id → Fin m → PartialBallot Code na nv)).map
        (fun all =>
          (mergePartialBallots ptc0 (all id),
            (fun v (j : Finset.univ.erase h) => all v j.1),
            (fun v : audited => all v.1 h))) =
      uniformOfFintype
        (Ballot Plain Code na nv ×
          (Id → (j : Finset.univ.erase h) → PartialBallot Code na nv) ×
          ((v : audited) → PartialBallot Code na nv)) := by
  let _ : Nonempty (Ballot Plain Code na nv) := Ballot.nonempty_of_equiv ptc0
  let Corrupt := Id → (j : Finset.univ.erase h) → PartialBallot Code na nv
  let Audited := (v : audited) → PartialBallot Code na nv
  let Other := {v : Id // v ≠ id ∧ v ∉ audited} → PartialBallot Code na nv
  let View := Corrupt × Audited
  let baseOf (corrupt : Corrupt) : Fin m → PartialBallot Code na nv := fun k =>
    if hk : k = h then ⟨fun _ => 0, 0, 0, 1⟩
    else corrupt id ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
  let e : (Id → Fin m → PartialBallot Code na nv) ≃ (Ballot Plain Code na nv × View) × Other :=
    { toFun := fun all =>
        ((mergePartialBallots ptc0 (all id),
          ((fun v j => all v j.1), (fun v => all v.1 h))),
         fun v => all v.1 h)
      invFun := fun ⟨⟨B, corrupt, aud⟩, other⟩ v j =>
        if hj : j = h then
          if hv : v = id then (mergePartialBallotsUpdateEquiv ptc0 (baseOf corrupt) h).symm B
          else if ha : v ∈ audited then aud ⟨v, ha⟩
          else other ⟨v, hv, ha⟩
        else corrupt v ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
      left_inv := fun all => by
        funext v j
        by_cases hj : j = h
        · subst hj
          by_cases hv : v = id
          · subst hv
            simp only [↓reduceDIte]
            have hupd :
                Function.update (baseOf fun v (k : Finset.univ.erase j) => all v k.1) j
                    (all v j) = all v := by
              funext k
              by_cases hk : k = j
              · subst hk; simp
              · simp [baseOf, hk]
            have hB :
                mergePartialBallots ptc0 (all v) =
                  (mergePartialBallotsUpdateEquiv ptc0
                    (baseOf fun v (k : Finset.univ.erase j) => all v k.1) j) (all v j) := by
              rw [mergePartialBallotsUpdateEquiv_apply, hupd]
            rw [hB, Equiv.symm_apply_apply]
          · by_cases ha : v ∈ audited <;> simp [hv, ha]
        · simp [hj]
      right_inv := fun ⟨⟨B, corrupt, aud⟩, other⟩ => by
        apply Prod.ext
        · apply Prod.ext
          · have hrow :
                (fun j : Fin m =>
                    if hj : j = h then
                      (mergePartialBallotsUpdateEquiv ptc0 (baseOf corrupt) h).symm B
                    else corrupt id ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩) =
                  Function.update (baseOf corrupt) h
                    ((mergePartialBallotsUpdateEquiv ptc0 (baseOf corrupt) h).symm B) := by
              funext j
              by_cases hj : j = h
              · subst hj; simp
              · simp [baseOf, hj]
            simp only [↓reduceDIte]
            rw [hrow, ← mergePartialBallotsUpdateEquiv_apply]
            exact (mergePartialBallotsUpdateEquiv ptc0 (baseOf corrupt) h).apply_symm_apply B
          · apply Prod.ext
            · funext v j
              simp [Finset.ne_of_mem_erase j.2]
            · funext ⟨v, hv⟩
              have hne : v ≠ id := fun heq => hUnaudited (heq ▸ hv)
              simp [hne, hv]
        · funext ⟨v, hv, ha⟩
          simp [hv, ha] }
  have hcomp :
      (fun all : Id → Fin m → PartialBallot Code na nv =>
          (mergePartialBallots ptc0 (all id),
            (fun v (j : Finset.univ.erase h) => all v j.1),
            (fun v : audited => all v.1 h))) =
        Prod.fst ∘ e := rfl
  have hmap_const : ∀ a : Ballot Plain Code na nv × View,
      (uniformOfFintype Other).map (fun _ => a) = PMF.pure a := fun a => by
    simp only [PMF.map, Function.comp_def, PMF.bind_const]
  rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv e,
    ← uniformOfFintype_prod (Ballot Plain Code na nv × View) Other, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, hmap_const, PMF.bind_pure]
  rfl

/-- Number of `n`-element audit subsets of `total` that miss every corrupted voter in `bad`
(`main.tex:578`). -/
theorem setupAudit_miss_card_eq {Id : Type} [DecidableEq Id]
    (total bad : Finset Id) (hsub : bad ⊆ total) (n : ℕ) :
    ((total.powersetCard n).filter (fun A => Disjoint A bad)).card =
      (total.card - bad.card).choose n := by
  have hfilt : (total.powersetCard n).filter (fun A => Disjoint A bad) =
      (total \ bad).powersetCard n := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
    tauto
  rw [hfilt, Finset.card_powersetCard, Finset.card_sdiff_of_subset hsub]

private theorem powersetCard_nonempty {Id : Type} {total : Finset Id} {n : ℕ}
    (hn : n ≤ total.card) :
    Nonempty {A : Finset Id // A ∈ total.powersetCard n} :=
  let ⟨A, hA⟩ := Finset.exists_subset_card_eq hn
  ⟨⟨A, Finset.mem_powersetCard.mpr hA⟩⟩

/-- Probability that a uniformly chosen `n`-element audit subset `A ⊆ total` misses every
corrupted voter in `bad` (`main.tex:578`), modeled over `PMF.uniformOfFintype`. -/
noncomputable def setupAuditMissProb {Id : Type} [DecidableEq Id]
    (total bad : Finset Id) (n : ℕ) (hn : n ≤ total.card) : ℝ≥0 :=
  Game.succProbability
    ((@uniformOfFintype {A : Finset Id // A ∈ total.powersetCard n} _
      (powersetCard_nonempty hn)).map fun A => decide (Disjoint A.1 bad))

/-- Probability that a uniformly chosen `n`-element audit subset `A ⊆ total` detects at least one
corrupted voter in `bad` (`main.tex:578`), modeled over `PMF.uniformOfFintype`. -/
noncomputable def setupAuditDetectProb {Id : Type} [DecidableEq Id]
    (total bad : Finset Id) (n : ℕ) (hn : n ≤ total.card) : ℝ≥0 :=
  Game.succProbability
    ((@uniformOfFintype {A : Finset Id // A ∈ total.powersetCard n} _
      (powersetCard_nonempty hn)).map fun A => decide (¬ Disjoint A.1 bad))

/-- `setupAuditDetectProb` and `setupAuditMissProb` sum to `1`. -/
theorem setupAudit_detect_add_miss {Id : Type} [DecidableEq Id]
    (total bad : Finset Id) (n : ℕ) (hn : n ≤ total.card) :
    setupAuditDetectProb total bad n hn + setupAuditMissProb total bad n hn = 1 := by
  have hnot :
      ((@uniformOfFintype {A : Finset Id // A ∈ total.powersetCard n} _
          (powersetCard_nonempty hn)).map fun A => decide (Disjoint A.1 bad)) =
        ((@uniformOfFintype {A : Finset Id // A ∈ total.powersetCard n} _
          (powersetCard_nonempty hn)).map fun A => decide (¬ Disjoint A.1 bad)).map Bool.not := by
    rw [PMF.map_comp]
    congr 1
    funext A
    by_cases h : Disjoint A.1 bad <;> simp [h]
  unfold setupAuditDetectProb setupAuditMissProb
  rw [hnot, Game.succProbability_not, Game.succProbability_add_failProbability]

/-- Exact hypergeometric miss probability of the setup audit (`main.tex:578`): for `|total| = N + n`
and `|bad| = c` corrupted voter setups (`bad ⊆ total`), auditing `n` uniformly chosen voters misses
all `c` bad setups with probability exact `C(|total| - c, n) / C(|total|, n)`. -/
theorem setupAudit_miss_prob_eq {Id : Type} [DecidableEq Id]
    (total bad : Finset Id) (hsub : bad ⊆ total) (n : ℕ) (hn : n ≤ total.card) :
    setupAuditMissProb total bad n hn =
      (((total.card - bad.card).choose n : ℕ) : ℝ≥0) / ((total.card.choose n : ℕ) : ℝ≥0) := by
  let α := {A : Finset Id // A ∈ total.powersetCard n}
  let _ : Nonempty α := powersetCard_nonempty hn
  have hcard : Fintype.card α = total.card.choose n := by
    rw [Fintype.card_coe, Finset.card_powersetCard]
  have hfilter :
      (Finset.univ.filter fun A : α => Disjoint A.1 bad).card =
        (total.card - bad.card).choose n := by
    rw [← setupAudit_miss_card_eq total bad hsub n]
    refine Finset.card_bij (fun (A : α) _ => A.1) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      exact Finset.mem_filter.mpr ⟨A.2, hA⟩
    · intro A₁ _ A₂ _ heq
      exact Subtype.ext heq
    · intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hmem, hdisj⟩
      exact ⟨⟨A, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj⟩, rfl⟩
  have htrue :
      ((@uniformOfFintype α _ (powersetCard_nonempty hn)).map
          fun A => decide (Disjoint A.1 bad)) true =
        (((total.card - bad.card).choose n : ℕ) : ℝ≥0∞) /
          ((total.card.choose n : ℕ) : ℝ≥0∞) := by
    rw [PMF.map_apply, tsum_fintype]
    calc
      _ = ∑ _a ∈ Finset.univ.filter (fun A : α => Disjoint A.1 bad),
            ((Fintype.card α : ℝ≥0∞)⁻¹) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h : Disjoint a.1 bad <;> simp [h, uniformOfFintype_apply]
      _ = (((total.card - bad.card).choose n : ℕ) : ℝ≥0∞) /
            ((total.card.choose n : ℕ) : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, hfilter, hcard, div_eq_mul_inv]
  unfold setupAuditMissProb
  simp only [Game.succProbability]
  rw [htrue, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast, ENNReal.toNNReal_natCast]

/-- **Exact hypergeometric detection probability of the setup audit (`main.tex:578`)**:
with `|total| = N + n` voters, `|bad| = c` corrupted voter setups, and `n` uniformly audited
voters, the detection probability is exact `1 - C(|total| - c, n) / C(|total|, n)`. -/
theorem setupAudit_detect_prob_eq {Id : Type} [DecidableEq Id]
    (total bad : Finset Id) (hsub : bad ⊆ total) (n : ℕ) (hn : n ≤ total.card) :
    setupAuditDetectProb total bad n hn =
      1 - (((total.card - bad.card).choose n : ℕ) : ℝ≥0) / ((total.card.choose n : ℕ) : ℝ≥0) := by
  have hsum := setupAudit_detect_add_miss total bad n hn
  rw [setupAudit_miss_prob_eq total bad hsub n hn] at hsum
  exact eq_tsub_of_add_eq hsum

/-- **Certain detection when `c > N` (`|total| - |bad| < n`)**: if more than `|total| - n` voters
were corrupted by the setup component, every `n`-voter audit detects cheating with probability `1`.
-/
theorem setupAudit_detect_prob_eq_one_of_gt {Id : Type} [DecidableEq Id]
    (total bad : Finset Id) (hsub : bad ⊆ total) (n : ℕ) (hn : n ≤ total.card)
    (hgt : total.card - bad.card < n) :
    setupAuditDetectProb total bad n hn = 1 := by
  rw [setupAudit_detect_prob_eq total bad hsub n hn, Nat.choose_eq_zero_of_lt hgt]
  simp

private theorem mul_choose_pred_eq {M n : ℕ} (hM : 1 ≤ M) (hn : n ≤ M) :
    M * (M - 1).choose n = (M - n) * M.choose n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hM)
  simp only [Nat.succ_sub_one]
  by_cases hlt : n ≤ m
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlt
    have hm1 : m + 1 - n = k + 1 := by omega
    rw [hm1]
    have h1 := Nat.add_one_mul_choose_eq m k
    have hsym1 : m.choose k = m.choose n := by
      rw [← Nat.choose_symm (by omega : k ≤ m)]
      congr 1; omega
    have hsym2 : (m + 1).choose (k + 1) = (m + 1).choose n := by
      rw [← Nat.choose_symm (by omega : k + 1 ≤ m + 1)]
      congr 1; omega
    rw [hsym1, hsym2] at h1
    linarith
  · have heq : n = m + 1 := by omega
    subst heq
    simp

/-- **Linear lower bound on setup-audit cheating detection (`main.tex:578`)**: if at least `1`
voter setup is corrupted (`1 ≤ |bad|`) and `n` voters out of `|total|` are audited uniformly, then
the cheating detection probability is at least `n / |total|`. -/
theorem setupAudit_detect_prob_ge_linear {Id : Type} [DecidableEq Id]
    (total bad : Finset Id) (hsub : bad ⊆ total) (n : ℕ) (hn : n ≤ total.card)
    (hbad : 1 ≤ bad.card) :
    (n : ℝ≥0) / (total.card : ℝ≥0) ≤ setupAuditDetectProb total bad n hn := by
  rw [setupAudit_detect_prob_eq total bad hsub n hn]
  have hM : 1 ≤ total.card := le_trans hbad (Finset.card_le_card hsub)
  have hMpos : (0 : ℝ≥0) < (total.card : ℝ≥0) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hM
  have hCpos : (0 : ℝ≥0) < ((total.card.choose n : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.choose_pos hn
  have hle_choose : (total.card - bad.card).choose n ≤ (total.card - 1).choose n :=
    Nat.choose_le_choose n (Nat.sub_le_sub_left hbad total.card)
  have hident : total.card * (total.card - 1).choose n =
      (total.card - n) * total.card.choose n :=
    mul_choose_pred_eq hM hn
  have hstep1 :
      (((total.card - bad.card).choose n : ℕ) : ℝ≥0) / ((total.card.choose n : ℕ) : ℝ≥0) ≤
        (((total.card - 1).choose n : ℕ) : ℝ≥0) / ((total.card.choose n : ℕ) : ℝ≥0) := by
    gcongr
  have hstep2 :
      (((total.card - 1).choose n : ℕ) : ℝ≥0) / ((total.card.choose n : ℕ) : ℝ≥0) =
        ((total.card - n : ℕ) : ℝ≥0) / (total.card : ℝ≥0) := by
    rw [div_eq_div_iff (ne_of_gt hCpos) (ne_of_gt hMpos)]
    have hcast :
        (((total.card - 1).choose n : ℕ) : ℝ≥0) * (total.card : ℝ≥0) =
          ((total.card - n : ℕ) : ℝ≥0) * ((total.card.choose n : ℕ) : ℝ≥0) := by
      exact_mod_cast (by rw [mul_comm, hident] :
        (total.card - 1).choose n * total.card = (total.card - n) * total.card.choose n)
    exact hcast
  have hstep3 :
      (n : ℝ≥0) / (total.card : ℝ≥0) +
        ((total.card - n : ℕ) : ℝ≥0) / (total.card : ℝ≥0) = 1 := by
    rw [← add_div]
    have hadd : (n : ℝ≥0) + ((total.card - n : ℕ) : ℝ≥0) = (total.card : ℝ≥0) := by
      exact_mod_cast Nat.add_sub_of_le hn
    rw [hadd, div_self (ne_of_gt hMpos)]
  have hstep4 :
      (n : ℝ≥0) / (total.card : ℝ≥0) =
        1 - ((total.card - n : ℕ) : ℝ≥0) / (total.card : ℝ≥0) :=
    eq_tsub_of_add_eq hstep3
  rw [hstep4]
  exact tsub_le_tsub_left (hstep2 ▸ hstep1) 1

/-- Detection probability when the audit set is the union `A_h ∪ ⋃_{j ≠ h} A_j` of per-CC audit
subsets (`main.tex:578`): corrupt control components `j ≠ h` choose arbitrary subsets
`corruptChoices j`, while honest control component `h` uniformly chooses an `nh`-element subset
`A_h` from `total`. -/
noncomputable def setupAuditUnionDetectProb {Id : Type} [DecidableEq Id] {m : ℕ}
    (total bad : Finset Id) (h : Fin m) (corruptChoices : Fin m → Finset Id)
    (nh : ℕ) (hnh : nh ≤ total.card) : ℝ≥0 :=
  let corruptUnion := (Finset.univ.erase h).biUnion corruptChoices
  Game.succProbability
    ((@uniformOfFintype {A : Finset Id // A ∈ total.powersetCard nh} _
      (powersetCard_nonempty hnh)).map fun A =>
        decide (¬ Disjoint (A.1 ∪ corruptUnion) bad))

/-- Adding arbitrary audit subsets from the `m - 1` corrupt control components can only increase the
detection probability above the honest control component's `nh`-voter random audit. -/
theorem setupAudit_detect_prob_le_union {Id : Type} [DecidableEq Id] {m : ℕ}
    (total bad : Finset Id) (h : Fin m) (corruptChoices : Fin m → Finset Id)
    (nh : ℕ) (hnh : nh ≤ total.card) :
    setupAuditDetectProb total bad nh hnh ≤
      setupAuditUnionDetectProb total bad h corruptChoices nh hnh := by
  let α := {A : Finset Id // A ∈ total.powersetCard nh}
  let _ : Nonempty α := powersetCard_nonempty hnh
  let μ : PMF α := @uniformOfFintype α _ (powersetCard_nonempty hnh)
  let corruptUnion := (Finset.univ.erase h).biUnion corruptChoices
  have hle :
      (μ.map fun A => decide (¬ Disjoint A.1 bad)) true ≤
        (μ.map fun A => decide (¬ Disjoint (A.1 ∪ corruptUnion) bad)) true := by
    simp only [PMF.map_apply, tsum_fintype]
    refine Finset.sum_le_sum fun A _ => ?_
    by_cases hdisj : Disjoint A.1 bad
    · simp [hdisj]
    · have hunion : ¬ Disjoint (A.1 ∪ corruptUnion) bad :=
        fun hd => hdisj (Finset.disjoint_union_left.mp hd).1
      simp [hdisj, hunion]
  unfold setupAuditDetectProb setupAuditUnionDetectProb Game.succProbability
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle

/-- **Certain detection in per-CC union setup audit (`main.tex:578`)**: if `|total| - |bad| < nh`,
then the union of per-CC audit subsets detects cheating with probability `1` regardless of the
`m - 1` corrupt control components' choices. -/
theorem setupAudit_union_detect_prob_eq_one_of_gt {Id : Type} [DecidableEq Id] {m : ℕ}
    (total bad : Finset Id) (hsub : bad ⊆ total) (h : Fin m)
    (corruptChoices : Fin m → Finset Id) (nh : ℕ) (hnh : nh ≤ total.card)
    (hgt : total.card - bad.card < nh) :
    setupAuditUnionDetectProb total bad h corruptChoices nh hnh = 1 := by
  refine le_antisymm (Game.succProbability_le_one _) ?_
  rw [← setupAudit_detect_prob_eq_one_of_gt total bad hsub nh hnh hgt]
  exact setupAudit_detect_prob_le_union total bad h corruptChoices nh hnh

/-- **Linear lower bound for per-CC union setup audit (`main.tex:578`)**: if at least `1` voter
setup is corrupted (`1 ≤ |bad|`) and honest control component `h` uniformly audits `nh` voters from
`total`, then the per-CC union audit detects cheating with probability at least `nh / |total|`. -/
theorem setupAudit_union_detect_prob_ge_linear {Id : Type} [DecidableEq Id] {m : ℕ}
    (total bad : Finset Id) (hsub : bad ⊆ total) (h : Fin m)
    (corruptChoices : Fin m → Finset Id) (nh : ℕ) (hnh : nh ≤ total.card)
    (hbad : 1 ≤ bad.card) :
    (nh : ℝ≥0) / (total.card : ℝ≥0) ≤
      setupAuditUnionDetectProb total bad h corruptChoices nh hnh :=
  le_trans (setupAudit_detect_prob_ge_linear total bad hsub nh hnh hbad)
    (setupAudit_detect_prob_le_union total bad h corruptChoices nh hnh)

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

/-- Concrete randomized public-key encryption scheme on `Fin 3` (`Yes`/`No`/`Abstain`,
`main.tex:387`) with `Fin 3` key space used inside the joint non-vacuity witness. -/
private noncomputable def witnessPKE : PKE (Fin 3) (Fin 3) (Fin 3) (Fin 3 × Fin 3) where
  keyGen := do
    let k ← ProbComp.uniform (Fin 3)
    return (k, k)
  encrypt pk p := do
    let r ← ProbComp.uniform (Fin 3)
    return (r, p + r + pk)
  decrypt sk ct := some (ct.2 - ct.1 - sk)

private theorem witnessPKE_correct : witnessPKE.Correct := by
  intro ⟨pk, sk⟩ hkey p ct hct
  simp only [witnessPKE, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey hct
  rcases hkey with ⟨k, _, hk⟩
  injection hk with hpk hsk
  subst hpk; subst hsk
  rcases hct with ⟨r, _, rfl⟩
  simp only [witnessPKE]
  abel

/-- Concrete deterministic signature scheme keyed by `ZMod 17` over `Fin 5 × (Fin 3 × Fin 3)`
used purely inside the joint non-vacuity witness. -/
private noncomputable def witnessSigScheme :
    Signature.Scheme (ZMod 17) (ZMod 17) (Fin 5 × (Fin 3 × Fin 3))
      (ZMod 17 × (Fin 5 × (Fin 3 × Fin 3))) where
  keyGen := do
    let k ← ProbComp.uniform (ZMod 17)
    return (k, k)
  sign sk msg := return (sk, msg)
  verify pk msg σ := decide (σ = (pk, msg))

private theorem witnessSigScheme_correct : witnessSigScheme.Correct := by
  intro ⟨pk, sk⟩ hkey msg σ hσ
  simp only [witnessSigScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey hσ
  rcases hkey with ⟨k, _, hk⟩
  injection hk with hpk hsk
  subst hpk; subst hsk; subst hσ
  simp [witnessSigScheme]

/-- Concrete election parameters with `m = 3` control components, `Plain = Code = Fin 3`
(`Yes`/`No`/`Abstain`, non-abelian `S_3`), `n_a = 17`, `n_v = 13`, `Id = Fin 5`, and
`eligible = {0, 1, 2, 3}` (leaving `4 ∉ eligible`). -/
private noncomputable def witnessParams :
    ProtocolParams (Fin 5) (Fin 3) (Fin 3) (Fin 3 × Fin 3) (ZMod 17) (ZMod 17) (ZMod 17)
      (ZMod 17 × (Fin 5 × (Fin 3 × Fin 3))) (Fin 3) (Fin 3) 3 17 13 where
  eligible := {0, 1, 2, 3}
  ptc0 := Equiv.refl (Fin 3)
  hash := id
  sigScheme := witnessSigScheme
  encScheme := witnessPKE

/-- **Unconditional non-degenerate joint-hypothesis witness**: simultaneously instantiates
`m = 3` control components, `Plain = Code = Fin 3` (`Yes`/`No`/`Abstain`, non-abelian `S_3`),
`n_a = 17`, `n_v = 13`, `|Id| = 5` with 4 eligible voters `{0, 1, 2, 3}` and 1 ineligible voter
`4`, witnessing `PKE.Correct`, `Signature.Scheme.Correct`, non-trivial `HonestSetupInv` (with
non-identity permutations), `ValidTallyProof`, `InVotesAgre`, `ValidVerifiableTally` agreeing with
`tallied_as_recorded` on `{0, 1}`, non-empty `HonestCCLogInv`, multi-issue `ValidMultiIssueVote`,
and `SetupAuditCheck`. -/
theorem protocol_joint_nonvacuity :
    ∃ (params : ProtocolParams (Fin 5) (Fin 3) (Fin 3) (Fin 3 × Fin 3) (ZMod 17)
        (ZMod 17) (ZMod 17) (ZMod 17 × (Fin 5 × (Fin 3 × Fin 3))) (Fin 3) (Fin 3) 3 17 13)
      (pk : Fin 3 → ZMod 17) (sk : Fin 3 → ZMod 17)
      (encPk encSk : Fin 3)
      (setup : Fin 5 → VoterSetup (Fin 3) (Fin 3) (Fin 3 × Fin 3) (ZMod 17) 3 17 13)
      (proofs : Finset (TallyProof (Fin 5) (Fin 3 × Fin 3)
        (ZMod 17 × (Fin 5 × (Fin 3 × Fin 3))) 3 17))
      (tally : Multiset (Fin 3))
      (log : List ((Fin 5 × (Fin 3 × Fin 3)) × (ZMod 17 × (Fin 5 × (Fin 3 × Fin 3)))))
      (cfg : MultiIssueConfig (Fin 5) (Fin 2) (fun _ => Fin 3) (fun _ => Fin 3))
      (choices : Fin 2 → Finset (Fin 3)),
      params.encScheme.Correct ∧
      params.sigScheme.Correct ∧
      (encPk, encSk) ∈ (ProbComp.eval params.encScheme.keyGen).support ∧
      (∀ i : Fin 3, (pk i, sk i) ∈ (ProbComp.eval params.sigScheme.keyGen).support) ∧
      params.eligible.card = 4 ∧
      (4 : Fin 5) ∉ params.eligible ∧
      (∀ id ∈ params.eligible, (setup id).HonestSetupInv params encPk) ∧
      (setup 0).ballot.ptc ≠ Equiv.refl (Fin 3) ∧
      (∀ pr ∈ proofs,
        ValidTallyProof params pk (fun id => (setup id).hCA) pr ∧
        InVotesAgre params pk (fun id => (setup id).hCA) pr.ciphertext) ∧
      proofs.card = 2 ∧
      ValidVerifiableTally params.encScheme encSk
        (agreedEntriesFromProofs params pk (fun id => (setup id).hCA) proofs) tally ∧
      tally = {(0 : Fin 3), (1 : Fin 3)} ∧
      log.length = 2 ∧
      HonestCCLogInv params.eligible (fun id => (setup id).ctE) log ∧
      ValidMultiIssueVote cfg 0 choices ∧
      SetupAuditCheck params encPk (setup 0).partials
        (setup 0).ballot (setup 0).hCA (setup 0).ctE := by
  classical
  let encPk : Fin 3 := 1
  let encSk : Fin 3 := 1
  let pk : Fin 3 → ZMod 17 := fun i => (i.val + 1 : ZMod 17)
  let sk : Fin 3 → ZMod 17 := pk
  let p0 : PartialBallot (Fin 3) 17 13 :=
    ⟨fun c => (c.val + 1 : ZMod 13), 5, 3, Equiv.swap 0 1⟩
  let p1 : PartialBallot (Fin 3) 17 13 :=
    ⟨fun c => (c.val + 2 : ZMod 13), 7, 4, Equiv.swap 1 2⟩
  let p2 : PartialBallot (Fin 3) 17 13 :=
    ⟨fun c => (c.val + 3 : ZMod 13), 2, 5, Equiv.refl (Fin 3)⟩
  let partials : Fin 3 → PartialBallot (Fin 3) 17 13 := ![p0, p1, p2]
  let B : Ballot (Fin 3) (Fin 3) 17 13 := mergePartialBallots (Equiv.refl (Fin 3)) partials
  let ctE : Fin 3 → Fin 3 × Fin 3 := fun c => (1, B.ptc.symm c + 1 + encPk)
  let voterSetup : VoterSetup (Fin 3) (Fin 3) (Fin 3 × Fin 3) (ZMod 17) 3 17 13 :=
    { ballot := B, partials := partials, hCA := B.ca, ctE := ctE }
  let setup : Fin 5 → VoterSetup (Fin 3) (Fin 3) (Fin 3 × Fin 3) (ZMod 17) 3 17 13 :=
    fun _ => voterSetup
  let e0 : Fin 3 × Fin 3 := ctE (B.ptc 0)
  let e1 : Fin 3 × Fin 3 := ctE (B.ptc 1)
  let pr0 : TallyProof (Fin 5) (Fin 3 × Fin 3) (ZMod 17 × (Fin 5 × (Fin 3 × Fin 3))) 3 17 :=
    ⟨0, e0, B.ca, fun i => (pk i, (0, e0))⟩
  let pr1 : TallyProof (Fin 5) (Fin 3 × Fin 3) (ZMod 17 × (Fin 5 × (Fin 3 × Fin 3))) 3 17 :=
    ⟨1, e1, B.ca, fun i => (pk i, (1, e1))⟩
  let proofs : Finset (TallyProof (Fin 5) (Fin 3 × Fin 3)
      (ZMod 17 × (Fin 5 × (Fin 3 × Fin 3))) 3 17) := {pr0, pr1}
  let tally : Multiset (Fin 3) := {(0 : Fin 3), (1 : Fin 3)}
  let log : List ((Fin 5 × (Fin 3 × Fin 3)) × (ZMod 17 × (Fin 5 × (Fin 3 × Fin 3)))) :=
    [((0, e0), (pk 0, (0, e0))), ((1, e1), (pk 0, (1, e1)))]
  let cfg : MultiIssueConfig (Fin 5) (Fin 2) (fun _ => Fin 3) (fun _ => Fin 3) :=
    ⟨fun j => if j = 0 then {0, 1, 2, 3} else {0, 1}, fun _ => Equiv.refl (Fin 3),
      fun j => if j = 0 then 1 else 2⟩
  let choices : ∀ j : Fin 2, Finset (Fin 3) := fun j => if j = 0 then {0} else {0, 1}
  have hSetup0 : voterSetup.HonestSetupInv witnessParams encPk := by
    rw [VoterSetup.honestSetupInv_iff]
    refine ⟨rfl, rfl, fun c => ?_⟩
    simp only [voterSetup, witnessParams, witnessPKE, ctE, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    exact ⟨1, by simp [uniformOfFintype_apply], rfl⟩
  have hBptc_ne : B.ptc ≠ Equiv.refl (Fin 3) := by
    intro heq
    have h0 := congrArg (fun f : Fin 3 ≃ Fin 3 => f 0) heq
    have hval : B.ptc 0 = 1 := by
      have hswap : (Equiv.swap (0 : Fin 3) 1) ((Equiv.swap (1 : Fin 3) 2) 0) = 1 := by decide
      simpa [B, mergePartialBallots_ptc, orderedPermProd_succ, orderedPermProd_zero,
        partials, p0, p1, p2] using hswap
    rw [hval] at h0
    exact absurd h0 (by decide)
  have hpr0_valid : ValidTallyProof witnessParams pk (fun id => (setup id).hCA) pr0 := by
    rw [validTallyProof_iff]
    refine ⟨by decide, rfl, fun i => ?_⟩
    simp [witnessParams, witnessSigScheme, pr0]
  have hpr1_valid : ValidTallyProof witnessParams pk (fun id => (setup id).hCA) pr1 := by
    rw [validTallyProof_iff]
    refine ⟨by decide, rfl, fun i => ?_⟩
    simp [witnessParams, witnessSigScheme, pr1]
  have hne_pr : pr0 ≠ pr1 := by
    intro h
    have hv : pr0.voter = pr1.voter := congrArg TallyProof.voter h
    exact absurd hv (by decide)
  have hne_ent : ((0 : Fin 5), e0) ≠ ((1 : Fin 5), e1) := by
    intro h
    exact absurd (congrArg Prod.fst h) (by decide)
  have hagreed :
      agreedEntriesFromProofs witnessParams pk (fun id => (setup id).hCA) proofs =
        {((0 : Fin 5), e0), ((1 : Fin 5), e1)} := by
    ext ⟨id, e⟩
    rw [mem_agreedEntriesFromProofs_iff]
    constructor
    · rintro ⟨pr, hmem, hv, hct, _⟩
      simp only [proofs, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · subst hv; subst hct; simp [pr0]
      · subst hv; subst hct; simp [pr1]
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨pr0, by simp [proofs], rfl, rfl, hpr0_valid⟩
      · exact ⟨pr1, by simp [proofs], rfl, rfl, hpr1_valid⟩
  have hTally :
      ValidVerifiableTally witnessParams.encScheme encSk
        (agreedEntriesFromProofs witnessParams pk (fun id => (setup id).hCA) proofs) tally := by
    rw [hagreed, validVerifiableTally_iff]
    have hval_pair :
        ({((0 : Fin 5), e0), ((1 : Fin 5), e1)} : Finset (Fin 5 × (Fin 3 × Fin 3))).val =
          ((0 : Fin 5), e0) ::ₘ {((1 : Fin 5), e1)} := by
      rw [Finset.insert_val_of_notMem (by simp [Finset.mem_singleton, hne_ent])]
      rfl
    rw [hval_pair]
    simp only [tally, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      witnessParams, witnessPKE, e0, e1, ctE, encPk, encSk, Equiv.symm_apply_apply]
    decide
  refine ⟨witnessParams, pk, sk, encPk, encSk, setup, proofs, tally, log, cfg, choices,
    witnessPKE_correct, witnessSigScheme_correct, ?_, ?_, ?_, ?_, ?_, hBptc_ne, ?_, ?_, hTally,
    rfl, rfl, ?_, ?_,
    (setupAuditCheck_iff_honestSetupInv witnessParams encPk voterSetup).mpr hSetup0⟩
  · simp only [witnessParams, witnessPKE, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨encPk, by simp [uniformOfFintype_apply], rfl⟩
  · intro i
    simp only [witnessParams, witnessSigScheme, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨pk i, by simp [uniformOfFintype_apply], rfl⟩
  · decide
  · decide
  · intro id _
    exact hSetup0
  · intro pr hmem
    simp only [proofs, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨hpr0_valid,
        (inVotesAgre_iff_exists_validTallyProof _ _ _ _).mpr ⟨pr0, rfl, hpr0_valid⟩⟩
    · exact ⟨hpr1_valid,
        (inVotesAgre_iff_exists_validTallyProof _ _ _ _).mpr ⟨pr1, rfl, hpr1_valid⟩⟩
  · exact Finset.card_pair hne_pr
  · rw [honestCCLogInv_iff]
    refine ⟨?_, ?_⟩
    · intro entry hentry
      simp only [log, List.mem_cons, List.not_mem_nil, or_false] at hentry
      rcases hentry with rfl | rfl
      · exact ⟨by decide, B.ptc 0, rfl⟩
      · exact ⟨by decide, B.ptc 1, rfl⟩
    · simp [log]
  · intro j
    fin_cases j <;> decide

end Papers.arxiv_2311_12710
