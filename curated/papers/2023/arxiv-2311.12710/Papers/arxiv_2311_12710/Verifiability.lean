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

public import CslibFrontier.Crypto.Game.Inversion
public import Papers.arxiv_2311_12710.Protocol
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Cast-as-Intended, Recorded-as-Cast, Eligibility, and Tallied-as-Recorded (`arXiv:2311.12710`)

Formalizes the verifiability guarantees of Florian Moser, *Short Voting Codes For Practical Code
Voting* (`arXiv:2311.12710`, `main.tex:304, 340, 384-390, 472-550`):

1. **Cast-as-intended single-try soundness (`main.tex:385, 487-505`)**: if the honest control
   component `h` does not release `vv^(h)_C` for the voter's intended code `C = PtC(P)` (e.g.,
   because a deviating code `C' ≠ C` was submitted), any adversary controlling the voter's device,
   the network, and all `m - 1` corrupt control components guesses `VV_C = ∑_i vv^(i)_C` with
   probability exactly `1 / n_v`.
2. **Recorded-as-cast single-try soundness (`main.tex:385, 510-532`)**: if the honest control
   component `h` does not confirm the vote in `C_Conf`, any adversary guesses `CV = ∑_i cv^(i)`
   with probability exactly `1 / n_v`; conversely, whenever `h` outputs `cv^(h)`, it holds a
   `ValidTallyProof` witnessing `InVotesAgre e` (Definition 1).
3. **Abstaining-voter protection via hash pre-image resistance (`main.tex:384, 522, 545`)**: an
   adversary forging a valid confirmation secret `CA'` with `Hash(CA') = hCA` for an abstaining
   voter reduces with exact probability equality to `Cslib.Crypto.inversionExperiment`.
4. **Eligibility verifiability, at-most-one-vote-per-voter, and cast-as-intended signature binding
   via EUF-CMA (`main.tex:304, 340, 487-498, 543-550`)**: modeling honest CC `h`'s signing policy
   (`honestCCSigner`) via `Cslib.Crypto.Signer`, we prove both structural invariants (at most one
   agreed ciphertext per eligible voter, `|C_Agre| ≤ |Ids|`, cast binding) and exact reductions of
   eligibility violations, double-voting, and cast-vote substitution to
   `Cslib.Crypto.Signature.Scheme.eufCmaExperiment`.
5. **Tallied-as-recorded (`main.tex:538-550`)**: under honest setup, encryption correctness, and a
   sound verifiable tally on `C_Agre`, the final tally equals the exact multiset of intended plain
   votes of the confirmed voters.

## Main results

* `Papers.arxiv_2311_12710.cast_as_intended_guessing_prob`: exact `1 / n_v` single-try cast
  verification soundness bound.
* `Papers.arxiv_2311_12710.recorded_as_cast_guessing_prob`: exact `1 / n_v` single-try
  confirmation verification soundness bound.
* `Papers.arxiv_2311_12710.recorded_as_cast_of_honest_cc_confirm`: honest CC confirmation
  unconditionally implies `InVotesAgre` (Definition 1).
* `Papers.arxiv_2311_12710.abstaining_voter_preimage_eq_inversion`: exact reduction of forging
  an abstaining voter's `CA` to `Cslib.Crypto.inversionExperiment`.
* `Papers.arxiv_2311_12710.eligibility_and_uniqueness_of_honestCC_log`,
  `Papers.arxiv_2311_12710.votesAgre_card_le_eligible`: structural eligibility, uniqueness, and
  cardinality bounds.
* `Papers.arxiv_2311_12710.eligibility_violation_le_eufCma`,
  `Papers.arxiv_2311_12710.cast_substitution_le_eufCma`: exact EUF-CMA reductions against
  `Cslib.Crypto.Signature.Scheme.eufCmaExperiment`.
* `Papers.arxiv_2311_12710.tallied_as_recorded`: exact tallied-as-recorded theorem.
-/

public section

namespace Papers.arxiv_2311_12710

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal

/-! ### Uniform single-try guessing lemma over `ZMod n` (`main.tex:385`) -/

private theorem uniform_zmod_guess_true_eq_inv {n : ℕ} [NeZero n]
    (offset : ZMod n) (guess : PMF (ZMod n)) :
    ((uniformOfFintype (ZMod n)).bind fun x =>
        guess.bind fun g => PMF.pure (decide (x + offset = g))) true =
      (n : ℝ≥0∞)⁻¹ := by
  rw [PMF.bind_comm, PMF.bind_apply]
  have hinner : ∀ g : ZMod n,
      ((uniformOfFintype (ZMod n)).bind fun x => PMF.pure (decide (x + offset = g))) true =
        (n : ℝ≥0∞)⁻¹ := by
    intro g
    rw [PMF.bind_apply, tsum_eq_single (g - offset)]
    · simp [uniformOfFintype_apply, ZMod.card]
    · intro x hx
      have hne : x + offset ≠ g := fun heq => hx (by rw [← heq, add_sub_cancel_right])
      simp [hne]
  simp only [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- General shift-invariance single-try guessing lemma: if a `ZMod n` shift `shift` is a
bijection on `α` for every `δ`, leaves `view` invariant, and shifts `target` by `+ δ`, then any
adversary given `view a` guesses `target a` with probability exactly `1 / n`. -/
private theorem succProbability_eq_inv_of_shift {α β : Type} [Fintype α] [Nonempty α]
    {n : ℕ} [NeZero n] (shift : ZMod n → α → α)
    (hbij : ∀ δ, Function.Bijective (shift δ))
    (view : α → β) (hview : ∀ δ a, view (shift δ a) = view a)
    (target : α → ZMod n) (htarget : ∀ δ a, target (shift δ a) = δ + target a)
    (guess : β → PMF (ZMod n)) :
    Game.succProbability
        ((uniformOfFintype α).bind fun a =>
          (guess (view a)).bind fun g => PMF.pure (decide (target a = g))) =
      (n : ℝ≥0)⁻¹ := by
  have hshift :
      ((uniformOfFintype α).bind fun a =>
          (guess (view a)).bind fun g => PMF.pure (decide (target a = g))) =
        (uniformOfFintype (ZMod n)).bind fun δ =>
          (uniformOfFintype α).bind fun a =>
            (guess (view a)).bind fun g => PMF.pure (decide (δ + target a = g)) := by
    have hconst : ∀ δ : ZMod n,
        ((uniformOfFintype α).bind fun a =>
            (guess (view a)).bind fun g => PMF.pure (decide (δ + target a = g))) =
          (uniformOfFintype α).bind fun a =>
            (guess (view a)).bind fun g => PMF.pure (decide (target a = g)) := by
      intro δ
      refine uniformOfFintype_bind_bijective (hbij δ) fun a => ?_
      rw [hview δ a, htarget δ a]
    simp only [hconst, PMF.bind_const]
  have htrue :
      ((uniformOfFintype α).bind fun a =>
          (guess (view a)).bind fun g => PMF.pure (decide (target a = g))) true =
        (n : ℝ≥0∞)⁻¹ := by
    rw [hshift, PMF.bind_comm, PMF.bind_apply]
    have hinner : ∀ a : α,
        ((uniformOfFintype (ZMod n)).bind fun δ =>
            (guess (view a)).bind fun g => PMF.pure (decide (δ + target a = g))) true =
          (n : ℝ≥0∞)⁻¹ := fun a => uniform_zmod_guess_true_eq_inv (target a) (guess (view a))
    simp only [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp only [Game.succProbability, htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-! ### Cast-as-intended single-try soundness (`main.tex:385, 487-505`) -/

/-- Adversarial view when honest CC `h` has NOT released `(partials h).ctvv c` for the voter's
intended code `c = B.ptc p`: all `m - 1` corrupt partial ballots, honest CC `h`'s `(ca, cv, perm)`,
and honest CC `h`'s `ctvv` map with only the intended entry `B.ptc p` masked to `none`
(`main.tex:385, 487-505`). -/
@[ext]
structure CastDeviationView (Code : Type) (m na nv : ℕ) (h : Fin m) where
  /-- Partial ballots of all `m - 1` corrupt control components `j ≠ h`. -/
  corruptPartials : (j : Finset.univ.erase h) → PartialBallot Code na nv
  /-- Honest control component `h`'s `ca` share. -/
  honestCA : ZMod na
  /-- Honest control component `h`'s `cv` share. -/
  honestCV : ZMod nv
  /-- Honest control component `h`'s permutation share (determining `B.ptc` and `B.ptc p`). -/
  honestPerm : Equiv.Perm Code
  /-- Honest control component `h`'s `ctvv` entries on every code `c' ≠ B.ptc p` (`none` at
  `B.ptc p`). -/
  honestCtvvMasked : Code → Option (ZMod nv)

/-- Build `CastDeviationView` from `partials` by erasing only `(partials h).ctvv (B.ptc p)`. -/
def mkCastDeviationView {Plain Code : Type} {m na nv : ℕ} [DecidableEq Code]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p : Plain)
    (partials : Fin m → PartialBallot Code na nv) :
    CastDeviationView Code m na nv h :=
  let c := (mergePartialBallots ptc0 partials).ptc p
  { corruptPartials := (Finset.univ.erase h).restrict partials
    honestCA := (partials h).ca
    honestCV := (partials h).cv
    honestPerm := (partials h).perm
    honestCtvvMasked := fun x => if x = c then none else some ((partials h).ctvv x) }

/-- Cast-as-intended single-try attack experiment (`main.tex:385, 487-505`): samples honest setup
partial ballots, gives the adversary `mkCastDeviationView` (everything except honest CC `h`'s
verification share `(partials h).ctvv (B.ptc p)`), and checks whether the adversary's output
shares `vvs` pass `voterVerifyCast B (B.ptc p) vvs`. -/
noncomputable def castDeviatingExperiment {Plain Code : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p : Plain)
    (A : CastDeviationView Code m na nv h → ProbComp (Fin m → ZMod nv)) :
    Experiment := do
  let partials ← OracleComp.replicateFin m (genPartialBallotProg Code na nv)
  let B := mergePartialBallots ptc0 partials
  let vvs ← A (mkCastDeviationView ptc0 h p partials)
  return decide (B.ctvv (B.ptc p) = ∑ i : Fin m, vvs i)

private def shiftCastSecret {Plain Code : Type} {m na nv : ℕ} [DecidableEq Code]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p : Plain) (δ : ZMod nv)
    (partials : Fin m → PartialBallot Code na nv) :
    Fin m → PartialBallot Code na nv :=
  let c := (mergePartialBallots ptc0 partials).ptc p
  Function.update partials h
    { partials h with
      ctvv := fun x => if x = c then δ + (partials h).ctvv x else (partials h).ctvv x }

private theorem shiftCastSecret_ptc {Plain Code : Type} {m na nv : ℕ} [DecidableEq Code]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p : Plain) (δ : ZMod nv)
    (partials : Fin m → PartialBallot Code na nv) :
    (mergePartialBallots ptc0 (shiftCastSecret ptc0 h p δ partials)).ptc =
      (mergePartialBallots ptc0 partials).ptc := by
  simp only [mergePartialBallots_ptc]
  congr 2
  funext i
  by_cases hi : i = h
  · subst hi; simp [shiftCastSecret]
  · simp [shiftCastSecret, hi]

private theorem shiftCastSecret_self_ctvv {Plain Code : Type} {m na nv : ℕ} [DecidableEq Code]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p : Plain) (δ : ZMod nv)
    (partials : Fin m → PartialBallot Code na nv) (x : Code) :
    (shiftCastSecret ptc0 h p δ partials h).ctvv x =
      if x = (mergePartialBallots ptc0 partials).ptc p then
        δ + (partials h).ctvv x
      else (partials h).ctvv x := by
  simp [shiftCastSecret]

private theorem shiftCastSecret_bijective {Plain Code : Type} {m na nv : ℕ} [DecidableEq Code]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p : Plain) (δ : ZMod nv) :
    Function.Bijective (shiftCastSecret (na := na) (nv := nv) ptc0 h p δ) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨shiftCastSecret ptc0 h p (-δ), ?_, ?_⟩
  · intro partials
    funext i
    by_cases hi : i = h
    · subst hi
      ext x
      · rw [shiftCastSecret_self_ctvv, shiftCastSecret_ptc, shiftCastSecret_self_ctvv]
        by_cases hx : x = (mergePartialBallots ptc0 partials).ptc p
        · simp only [hx, ↓reduceIte, neg_add_cancel_left]
        · simp only [hx, ↓reduceIte]
      · simp [shiftCastSecret]
      · simp [shiftCastSecret]
      · simp [shiftCastSecret]
    · simp [shiftCastSecret, hi]
  · intro partials
    funext i
    by_cases hi : i = h
    · subst hi
      ext x
      · rw [shiftCastSecret_self_ctvv, shiftCastSecret_ptc, shiftCastSecret_self_ctvv]
        by_cases hx : x = (mergePartialBallots ptc0 partials).ptc p
        · simp only [hx, ↓reduceIte, add_neg_cancel_left]
        · simp only [hx, ↓reduceIte]
      · simp [shiftCastSecret]
      · simp [shiftCastSecret]
      · simp [shiftCastSecret]
    · simp [shiftCastSecret, hi]

private theorem mkCastDeviationView_shift {Plain Code : Type} {m na nv : ℕ} [DecidableEq Code]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p : Plain) (δ : ZMod nv)
    (partials : Fin m → PartialBallot Code na nv) :
    mkCastDeviationView ptc0 h p (shiftCastSecret ptc0 h p δ partials) =
      mkCastDeviationView ptc0 h p partials := by
  apply CastDeviationView.ext
  · funext j
    simp [mkCastDeviationView, shiftCastSecret, Finset.restrict, Finset.ne_of_mem_erase j.2]
  · simp [mkCastDeviationView, shiftCastSecret]
  · simp [mkCastDeviationView, shiftCastSecret]
  · simp [mkCastDeviationView, shiftCastSecret]
  · funext x
    simp only [mkCastDeviationView]
    rw [shiftCastSecret_ptc, shiftCastSecret_self_ctvv]
    by_cases hx : x = (mergePartialBallots ptc0 partials).ptc p
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]

private theorem mergePartialBallots_ctvv_shift {Plain Code : Type} {m na nv : ℕ} [DecidableEq Code]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p : Plain) (δ : ZMod nv)
    (partials : Fin m → PartialBallot Code na nv) :
    (mergePartialBallots ptc0 (shiftCastSecret ptc0 h p δ partials)).ctvv
        ((mergePartialBallots ptc0 (shiftCastSecret ptc0 h p δ partials)).ptc p) =
      δ + (mergePartialBallots ptc0 partials).ctvv ((mergePartialBallots ptc0 partials).ptc p) := by
  rw [shiftCastSecret_ptc]
  simp only [mergePartialBallots_ctvv]
  rw [← Finset.add_sum_erase Finset.univ
      (fun i => (shiftCastSecret ptc0 h p δ partials i).ctvv
        ((mergePartialBallots ptc0 partials).ptc p))
      (Finset.mem_univ h),
    ← Finset.add_sum_erase Finset.univ
      (fun i => (partials i).ctvv ((mergePartialBallots ptc0 partials).ptc p))
      (Finset.mem_univ h)]
  have hrest :
      ∑ j ∈ Finset.univ.erase h,
          (shiftCastSecret ptc0 h p δ partials j).ctvv
            ((mergePartialBallots ptc0 partials).ptc p) =
        ∑ j ∈ Finset.univ.erase h,
          (partials j).ctvv ((mergePartialBallots ptc0 partials).ptc p) :=
    Finset.sum_congr rfl fun j hj => by simp [shiftCastSecret, Finset.ne_of_mem_erase hj]
  rw [hrest]
  simp [shiftCastSecret, add_assoc]

private theorem eval_castDeviatingExperiment {Plain Code : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p : Plain)
    (A : CastDeviationView Code m na nv h → ProbComp (Fin m → ZMod nv)) :
    ProbComp.eval (castDeviatingExperiment ptc0 h p A) =
      (uniformOfFintype (Fin m → PartialBallot Code na nv)).bind fun partials =>
        ((ProbComp.eval (A (mkCastDeviationView ptc0 h p partials))).map fun vvs =>
          ∑ i : Fin m, vvs i).bind fun g =>
            PMF.pure (decide ((mergePartialBallots ptc0 partials).ctvv
              ((mergePartialBallots ptc0 partials).ptc p) = g)) := by
  simp only [castDeviatingExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_replicateFin_genPartialBallotProg]
  refine congrArg (uniformOfFintype _).bind (funext fun partials => ?_)
  rw [PMF.bind_map]
  rfl

/-- **Cast-as-intended single-try soundness (`main.tex:385, 487-505`)**: if honest control
component `h` does not release `vv^(h)_C` for the voter's intended code `C = B.ptc p`, then ANY
adversary (even given all `m - 1` corrupt partial ballots, all other `vv^(h)_{C'}` for `C' ≠ C`,
`ca^(h)`, `cv^(h)`, and `p^(h)`) convinces the voter with probability **exact `1 / n_v`**. -/
theorem cast_as_intended_guessing_prob {Plain Code : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (h : Fin m) (p : Plain)
    (A : CastDeviationView Code m na nv h → ProbComp (Fin m → ZMod nv)) :
    Experiment.succProbability (castDeviatingExperiment ptc0 h p A) = (nv : ℝ≥0)⁻¹ := by
  rw [Experiment.succProbability, eval_castDeviatingExperiment]
  have hres := succProbability_eq_inv_of_shift
    (α := Fin m → PartialBallot Code na nv)
    (β := CastDeviationView Code m na nv h)
    (n := nv)
    (shiftCastSecret ptc0 h p)
    (shiftCastSecret_bijective ptc0 h p) (mkCastDeviationView ptc0 h p)
    (mkCastDeviationView_shift ptc0 h p)
    (fun partials => (mergePartialBallots ptc0 partials).ctvv
      ((mergePartialBallots ptc0 partials).ptc p))
    (mergePartialBallots_ctvv_shift ptc0 h p)
    (fun v => (ProbComp.eval (A v)).map fun vvs => ∑ i : Fin m, vvs i)
  rw [← hres]

/-! ### Recorded-as-cast single-try soundness (`main.tex:385, 510-532`) -/

/-- Adversarial view when honest CC `h` has NOT confirmed voter `id` (hence never released
`(partials h).cv`): all `m - 1` corrupt partial ballots plus honest CC `h`'s entire `ctvv`, `ca`,
and `perm` (`main.tex:385, 510-532`). -/
@[ext]
structure UnconfirmedView (Code : Type) (m na nv : ℕ) (h : Fin m) where
  /-- Partial ballots of all `m - 1` corrupt control components `j ≠ h`. -/
  corruptPartials : (j : Finset.univ.erase h) → PartialBallot Code na nv
  /-- Honest control component `h`'s full `ctvv` map. -/
  honestCtvv : Code → ZMod nv
  /-- Honest control component `h`'s `ca` share. -/
  honestCA : ZMod na
  /-- Honest control component `h`'s permutation share. -/
  honestPerm : Equiv.Perm Code

/-- Extract `UnconfirmedView` from `partials` (omitting only `(partials h).cv`). -/
def mkUnconfirmedView {Code : Type} {m na nv : ℕ} (h : Fin m)
    (partials : Fin m → PartialBallot Code na nv) :
    UnconfirmedView Code m na nv h where
  corruptPartials := (Finset.univ.erase h).restrict partials
  honestCtvv := (partials h).ctvv
  honestCA := (partials h).ca
  honestPerm := (partials h).perm

/-- Recorded-as-cast single-try attack experiment (`main.tex:385, 510-532`): gives the adversary
everything except `(partials h).cv` and tests whether its output `cvs` passes
`voterVerifyConfirm B cvs`. -/
noncomputable def confirmUnconfirmedExperiment {Plain Code : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (h : Fin m)
    (A : UnconfirmedView Code m na nv h → ProbComp (Fin m → ZMod nv)) :
    Experiment := do
  let partials ← OracleComp.replicateFin m (genPartialBallotProg Code na nv)
  let B := mergePartialBallots ptc0 partials
  let cvs ← A (mkUnconfirmedView h partials)
  return decide (B.cv = ∑ i : Fin m, cvs i)

private def shiftConfirmSecret {Code : Type} {m na nv : ℕ}
    (h : Fin m) (δ : ZMod nv)
    (partials : Fin m → PartialBallot Code na nv) :
    Fin m → PartialBallot Code na nv :=
  Function.update partials h { partials h with cv := δ + (partials h).cv }

private theorem shiftConfirmSecret_bijective {Code : Type} {m na nv : ℕ}
    (h : Fin m) (δ : ZMod nv) :
    Function.Bijective (shiftConfirmSecret (Code := Code) (na := na) (nv := nv) h δ) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨shiftConfirmSecret h (-δ), ?_, ?_⟩
  · intro partials
    funext i
    by_cases hi : i = h
    · subst hi
      ext x <;> simp [shiftConfirmSecret, neg_add_cancel_left]
    · simp [shiftConfirmSecret, hi]
  · intro partials
    funext i
    by_cases hi : i = h
    · subst hi
      ext x <;> simp [shiftConfirmSecret, add_neg_cancel_left]
    · simp [shiftConfirmSecret, hi]

private theorem mkUnconfirmedView_shift {Code : Type} {m na nv : ℕ}
    (h : Fin m) (δ : ZMod nv) (partials : Fin m → PartialBallot Code na nv) :
    mkUnconfirmedView h (shiftConfirmSecret h δ partials) = mkUnconfirmedView h partials := by
  apply UnconfirmedView.ext
  · funext j
    simp [mkUnconfirmedView, shiftConfirmSecret, Finset.restrict, Finset.ne_of_mem_erase j.2]
  · simp [mkUnconfirmedView, shiftConfirmSecret]
  · simp [mkUnconfirmedView, shiftConfirmSecret]
  · simp [mkUnconfirmedView, shiftConfirmSecret]

private theorem mergePartialBallots_cv_shift {Plain Code : Type} {m na nv : ℕ}
    (ptc0 : Plain ≃ Code) (h : Fin m) (δ : ZMod nv)
    (partials : Fin m → PartialBallot Code na nv) :
    (mergePartialBallots ptc0 (shiftConfirmSecret h δ partials)).cv =
      δ + (mergePartialBallots ptc0 partials).cv := by
  simp only [mergePartialBallots_cv]
  rw [← Finset.add_sum_erase Finset.univ
      (fun i => (shiftConfirmSecret h δ partials i).cv) (Finset.mem_univ h),
    ← Finset.add_sum_erase Finset.univ (fun i => (partials i).cv) (Finset.mem_univ h)]
  have hrest :
      ∑ j ∈ Finset.univ.erase h, (shiftConfirmSecret h δ partials j).cv =
        ∑ j ∈ Finset.univ.erase h, (partials j).cv :=
    Finset.sum_congr rfl fun j hj => by simp [shiftConfirmSecret, Finset.ne_of_mem_erase hj]
  rw [hrest]
  simp [shiftConfirmSecret, add_assoc]

private theorem eval_confirmUnconfirmedExperiment {Plain Code : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (h : Fin m)
    (A : UnconfirmedView Code m na nv h → ProbComp (Fin m → ZMod nv)) :
    ProbComp.eval (confirmUnconfirmedExperiment ptc0 h A) =
      (uniformOfFintype (Fin m → PartialBallot Code na nv)).bind fun partials =>
        ((ProbComp.eval (A (mkUnconfirmedView h partials))).map fun cvs =>
          ∑ i : Fin m, cvs i).bind fun g =>
            PMF.pure (decide ((mergePartialBallots ptc0 partials).cv = g)) := by
  simp only [confirmUnconfirmedExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_replicateFin_genPartialBallotProg]
  refine congrArg (uniformOfFintype _).bind (funext fun partials => ?_)
  rw [PMF.bind_map]
  rfl

/-- **Recorded-as-cast single-try soundness (`main.tex:385, 510-532`)**: if honest control
component `h` does not confirm voter `id` (never releasing `cv^(h)`), ANY adversary (even given
all `m - 1` corrupt partial ballots plus honest CC `h`'s `ctvv`, `ca`, and `perm`) convinces the
voter that their vote was confirmed with probability **exact `1 / n_v`**. -/
theorem recorded_as_cast_guessing_prob {Plain Code : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (h : Fin m)
    (A : UnconfirmedView Code m na nv h → ProbComp (Fin m → ZMod nv)) :
    Experiment.succProbability (confirmUnconfirmedExperiment ptc0 h A) = (nv : ℝ≥0)⁻¹ := by
  rw [Experiment.succProbability, eval_confirmUnconfirmedExperiment]
  have hres := succProbability_eq_inv_of_shift
    (α := Fin m → PartialBallot Code na nv)
    (β := UnconfirmedView Code m na nv h)
    (n := nv)
    (shiftConfirmSecret h)
    (shiftConfirmSecret_bijective h) (mkUnconfirmedView h)
    (mkUnconfirmedView_shift h)
    (fun partials => (mergePartialBallots ptc0 partials).cv)
    (mergePartialBallots_cv_shift ptc0 h)
    (fun v => (ProbComp.eval (A v)).map fun cvs => ∑ i : Fin m, cvs i)
  rw [← hres]

/-- **Recorded-as-cast when honest CC `h` confirms (`main.tex:521-528, 543-548`)**: whenever an
honest control component in a valid state confirms `(id, ca)` via `ccConfirm` and releases
`cv^(h)`, its updated state holds a `ValidTallyProof` witnessing `InVotesAgre e` (Definition 1),
where `some e = st.cCast id`. -/
theorem recorded_as_cast_of_honest_cc_confirm
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    [DecidableEq Id] [DecidableEq Digest]
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (partialBallot : Id → PartialBallot Code na nv)
    {st st' : CCState Id Ciphertext Sig m na}
    (hInv : st.ValidInv params pk hCA ctE)
    {id : Id} {ca : ZMod na} {cvShare : ZMod nv}
    (hConf : ccConfirm params hCA partialBallot st id ca = some (st', cvShare)) :
    ∃ e proof,
      st.cCast id = some e ∧
      st'.cConf id = some e ∧
      st'.extractProof id = some proof ∧
      proof.voter = id ∧
      proof.ciphertext = e ∧
      ValidTallyProof params pk hCA proof ∧
      InVotesAgre params pk hCA e := by
  obtain ⟨e, hcast, hhca, rfl, _⟩ :=
    (ccConfirm_eq_some_iff params hCA partialBallot st st' id ca cvShare).mp hConf
  have hInv' :
      ({ st with
          cConf := Function.update st.cConf id (some e)
          confAuth := Function.update st.confAuth id (some ca) } :
        CCState Id Ciphertext Sig m na).ValidInv params pk hCA ctE := by
    rw [← ccStateStep_confirm_eq params pk hCA ctE st id ca e hcast hhca]
    exact ccStateStep_preserves_validInv params pk hCA ctE hInv (.confirm id ca)
  have hcConf :
      ({ st with
          cConf := Function.update st.cConf id (some e)
          confAuth := Function.update st.confAuth id (some ca) } :
        CCState Id Ciphertext Sig m na).cConf id = some e := by
    simp
  obtain ⟨proof, hextr, hv, hct, hval, hagre⟩ :=
    ccState_extractProof_valid params pk hCA ctE hInv' hcConf
  exact ⟨e, proof, hcast, hcConf, hextr, hv, hct, hval, hagre⟩

/-! ### Abstaining-voter protection via hash pre-image resistance (`main.tex:384, 522, 545`) -/

/-- Adversarial view for an abstaining voter (who never submits `CA`): all `m - 1` corrupt
partial ballots (including all corrupt `ca^(j)`), honest CC `h`'s `ctvv`, `cv`, and `perm`,
and the published hash `hCA = Hash(CA)`. -/
@[ext]
structure AbstainingVoterView (Code Digest : Type) (m na nv : ℕ) (h : Fin m) where
  /-- Partial ballots of all `m - 1` corrupt control components `j ≠ h`. -/
  corruptPartials : (j : Finset.univ.erase h) → PartialBallot Code na nv
  /-- Honest control component `h`'s `ctvv` map. -/
  honestCtvv : Code → ZMod nv
  /-- Honest control component `h`'s `cv` share. -/
  honestCV : ZMod nv
  /-- Honest control component `h`'s permutation share. -/
  honestPerm : Equiv.Perm Code
  /-- Published confirmation hash `hCA = Hash(CA)`. -/
  hCA : Digest

/-- Extract `AbstainingVoterView` from `partials` and `hash`. -/
def mkAbstainingVoterView {Plain Code Digest : Type} {m na nv : ℕ}
    (ptc0 : Plain ≃ Code) (hash : ZMod na → Digest) (h : Fin m)
    (partials : Fin m → PartialBallot Code na nv) :
    AbstainingVoterView Code Digest m na nv h where
  corruptPartials := (Finset.univ.erase h).restrict partials
  honestCtvv := (partials h).ctvv
  honestCV := (partials h).cv
  honestPerm := (partials h).perm
  hCA := hash (mergePartialBallots ptc0 partials).ca

/-- Abstaining-voter confirmation forgery experiment: the adversary observes `AbstainingVoterView`
and wins if it outputs any `ca' : ZMod na` satisfying `Hash(ca') = hCA` (required by Protocol 3
L522 and Definition 1 L545). -/
noncomputable def abstainingVoterConfirmExperiment {Plain Code Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv] [BEq Digest]
    (ptc0 : Plain ≃ Code) (hash : ZMod na → Digest) (h : Fin m)
    (A : AbstainingVoterView Code Digest m na nv h → ProbComp (ZMod na)) :
    Experiment := do
  let partials ← OracleComp.replicateFin m (genPartialBallotProg Code na nv)
  let B := mergePartialBallots ptc0 partials
  let ca' ← A (mkAbstainingVoterView ptc0 hash h partials)
  return hash ca' == hash B.ca

/-- Explicit hash pre-image inverter reducing `abstainingVoterConfirmExperiment` directly to
`Cslib.Crypto.inversionExperiment`. -/
noncomputable def abstainingToInverter {Code Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv]
    (h : Fin m)
    (A : AbstainingVoterView Code Digest m na nv h → ProbComp (ZMod na))
    (d : Digest) : ProbComp (ZMod na) := do
  let corrupt ← ProbComp.uniform ((j : Finset.univ.erase h) → PartialBallot Code na nv)
  let ctvv ← ProbComp.uniform (Code → ZMod nv)
  let cv ← ProbComp.uniform (ZMod nv)
  let perm ← ProbComp.uniform (Equiv.Perm Code)
  A ⟨corrupt, ctvv, cv, perm, d⟩

/-- **Abstaining-voter protection (`main.tex:384, 522, 545`)**: forging a confirmation secret `CA'`
passing `Hash(CA') = hCA` for an abstaining voter has the **exact same distribution** (and hence
exact same success probability) as `Cslib.Crypto.inversionExperiment` on uniform `ZMod na` for
`abstainingToInverter`. -/
theorem abstaining_voter_preimage_eq_inversion {Plain Code Digest : Type} {m na nv : ℕ}
    [Fintype Code] [DecidableEq Code] [NeZero na] [NeZero nv] [BEq Digest]
    (ptc0 : Plain ≃ Code) (hash : ZMod na → Digest) (h : Fin m)
    (A : AbstainingVoterView Code Digest m na nv h → ProbComp (ZMod na)) :
    ProbComp.eval (abstainingVoterConfirmExperiment ptc0 hash h A) =
      ProbComp.eval (inversionExperiment (ProbComp.uniform (ZMod na)) hash
        (abstainingToInverter h A)) := by
  classical
  let CorruptTy := (j : Finset.univ.erase h) → PartialBallot Code na nv
  let Rest := CorruptTy × (Code → ZMod nv) × ZMod nv × Equiv.Perm Code
  let offsetOf (r : Rest) : ZMod na :=
    ∑ j ∈ Finset.univ.erase h,
      if hj : j = h then (0 : ZMod na)
      else (r.1 ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).ca
  let splitEquiv : (Fin m → PartialBallot Code na nv) ≃ ZMod na × Rest :=
    { toFun := fun partials =>
        ((mergePartialBallots ptc0 partials).ca,
          ((Finset.univ.erase h).restrict partials,
            (partials h).ctvv, (partials h).cv, (partials h).perm))
      invFun := fun ⟨caTotal, r⟩ i =>
        if hi : i = h then ⟨r.2.1, caTotal - offsetOf r, r.2.2.1, r.2.2.2⟩
        else r.1 ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
      left_inv := fun partials => by
        funext i
        by_cases hi : i = h
        · subst hi
          ext c
          · simp
          · simp only [↓reduceDIte, mergePartialBallots_ca]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hrest :
                offsetOf ((Finset.univ.erase i).restrict partials,
                  (partials i).ctvv, (partials i).cv, (partials i).perm) =
                  ∑ j ∈ Finset.univ.erase i, (partials j).ca := by
              refine Finset.sum_congr rfl fun j hj => ?_
              simp [Finset.ne_of_mem_erase hj, Finset.restrict]
            rw [hrest, add_sub_cancel_right]
          · simp
          · simp
        · simp [hi, Finset.restrict]
      right_inv := fun ⟨caTotal, r⟩ => by
        apply Prod.ext
        · simp only [mergePartialBallots_ca]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
          simp only [↓reduceDIte]
          have hrest :
              ∑ j ∈ Finset.univ.erase h,
                  (if hj : j = h then
                    { ctvv := r.2.1, ca := caTotal - offsetOf r, cv := r.2.2.1, perm := r.2.2.2 }
                  else r.1 ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).ca =
                offsetOf r := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp [Finset.ne_of_mem_erase hj]
          rw [hrest, sub_add_cancel]
        · rcases r with ⟨corrupt, ctvv, cv, perm⟩
          apply Prod.ext
          · funext j
            simp [Finset.restrict, Finset.ne_of_mem_erase j.2]
          · simp }
  have hrhs :
      ProbComp.eval (inversionExperiment (ProbComp.uniform (ZMod na)) hash
        (abstainingToInverter h A)) =
      (uniformOfFintype (ZMod na × Rest)).bind fun ⟨caTotal, r⟩ =>
        (ProbComp.eval (A ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, hash caTotal⟩)).map
          fun ca' => hash ca' == hash caTotal := by
    simp only [ProbComp.eval_inversionExperiment, inversionExperiment_eq_bind_map,
      ProbComp.eval_uniform]
    rw [← uniformOfFintype_prod (ZMod na) Rest, PMF.bind_bind]
    refine congrArg (uniformOfFintype (ZMod na)).bind (funext fun caTotal => ?_)
    rw [PMF.bind_map]
    simp only [abstainingToInverter, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind]
    rw [← uniformOfFintype_prod CorruptTy ((Code → ZMod nv) × ZMod nv × Equiv.Perm Code),
      PMF.bind_bind]
    refine congrArg (uniformOfFintype CorruptTy).bind (funext fun corrupt => ?_)
    rw [PMF.bind_map,
      ← uniformOfFintype_prod (Code → ZMod nv) (ZMod nv × Equiv.Perm Code), PMF.bind_bind]
    refine congrArg (uniformOfFintype (Code → ZMod nv)).bind (funext fun ctvv => ?_)
    rw [PMF.bind_map, ← uniformOfFintype_prod (ZMod nv) (Equiv.Perm Code), PMF.bind_bind]
    refine congrArg (uniformOfFintype (ZMod nv)).bind (funext fun cv => ?_)
    rw [PMF.bind_map]
    rfl
  rw [hrhs]
  simp only [abstainingVoterConfirmExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_replicateFin_genPartialBallotProg]
  refine uniformOfFintype_bind_bijective splitEquiv.bijective fun partials => ?_
  simp only [splitEquiv, Equiv.coe_fn_mk, mkAbstainingVoterView, PMF.map]
  rfl

/-! ### Eligibility, at-most-one-vote-per-voter, and cast-binding via EUF-CMA -/

/-- Signing policy of honest control component `h` during Protocol 2 (`main.tex:486-491`):
signs `(id, e)` if and only if `id ∈ eligible`, `id` has never been signed before
(`id ∉ C_Sync`), and `e = ctE id c` for some valid short code `c : Code`. -/
noncomputable def honestCCSigner {Id Code Ciphertext SigSK Sig : Type}
    (eligible : Finset Id) (ctE : Id → Code → Ciphertext)
    (sign : SigSK → Id × Ciphertext → ProbComp Sig) :
    Signer SigSK (Id × Ciphertext) Sig :=
  fun sk log msg =>
    @ite _ (msg.1 ∈ eligible ∧
        msg.1 ∉ log.map (fun ((id, _), _) => id) ∧
        ∃ c : Code, msg.2 = ctE msg.1 c) (Classical.propDecidable _)
      (some (sign sk msg))
      none

/-- Invariant satisfied by every log produced by `honestCCSigner`: every signed entry `(id, e)`
belongs to an eligible voter with `e = ctE id c`, and the voter IDs in the log are pairwise
distinct (`Nodup`). -/
def HonestCCLogInv {Id Code Ciphertext Sig : Type}
    (eligible : Finset Id) (ctE : Id → Code → Ciphertext)
    (log : List ((Id × Ciphertext) × Sig)) : Prop :=
  (∀ entry ∈ log, entry.1.1 ∈ eligible ∧ ∃ c : Code, entry.1.2 = ctE entry.1.1 c) ∧
  (log.map fun ((id, _), _) => id).Nodup

/-- Field-level characterization of `HonestCCLogInv`. -/
theorem honestCCLogInv_iff {Id Code Ciphertext Sig : Type}
    (eligible : Finset Id) (ctE : Id → Code → Ciphertext)
    (log : List ((Id × Ciphertext) × Sig)) :
    HonestCCLogInv eligible ctE log ↔
      (∀ entry ∈ log, entry.1.1 ∈ eligible ∧ ∃ c : Code, entry.1.2 = ctE entry.1.1 c) ∧
      (log.map fun ((id, _), _) => id).Nodup := by
  rfl

private theorem honestCCSigner_logInv_from {Id Code Ciphertext SigSK Sig α : Type}
    [Inhabited Sig]
    (eligible : Finset Id) (ctE : Id → Code → Ciphertext)
    (sign : SigSK → Id × Ciphertext → ProbComp Sig) (sk : SigSK)
    (prog : ProbOracleComp (fun _ : Id × Ciphertext => Sig) α)
    (log : List ((Id × Ciphertext) × Sig))
    (hlog : HonestCCLogInv eligible ctE log)
    {z : α × List ((Id × Ciphertext) × Sig)}
    (hz : z ∈ (ProbComp.eval ((prog.runState
      (ProbOracleComp.logOracle (honestCCSigner eligible ctE sign sk))).run log)).support) :
    HonestCCLogInv eligible ctE z.2 := by
  classical
  induction prog using OracleComp.induction generalizing log with
  | pure a =>
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hz
    rw [hz]
    exact hlog
  | query_bind q cont ih =>
    cases q with
    | inl n =>
      have hstep :
          ProbOracleComp.runState
              (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont)
              (ProbOracleComp.logOracle (honestCCSigner eligible ctE sign sk)) =
            StateT.lift (ProbComp.unifFin n) >>= fun x =>
              ProbOracleComp.runState (cont x)
                (ProbOracleComp.logOracle (honestCCSigner eligible ctE sign sk)) := by
        simp [ProbOracleComp.runState]
      rw [hstep, StateT.run_bind] at hz
      have hlift :
          (StateT.lift (ProbComp.unifFin n) :
              StateT (List ((Id × Ciphertext) × Sig)) ProbComp _).run log =
            (fun x => (x, log)) <$> ProbComp.unifFin n := by
        simp [StateT.lift, StateT.run, bind_pure_comp]
      rw [hlift, ProbComp.eval_bind, ProbComp.eval_map, PMF.mem_support_bind_iff] at hz
      rcases hz with ⟨⟨x, log'⟩, hfst, hcont⟩
      rw [PMF.mem_support_map_iff] at hfst
      rcases hfst with ⟨x', _, hpair⟩
      rcases Prod.mk.inj hpair with ⟨hx, hl⟩
      rw [← hx, ← hl] at hcont
      exact ih x' log hlog hcont
    | inr msg =>
      have hstep :
          ProbOracleComp.runState
              (PFunctor.FreeM.bind (OracleComp.query (Sum.inr msg)) cont)
              (ProbOracleComp.logOracle (honestCCSigner eligible ctE sign sk)) =
            ProbOracleComp.logOracle (honestCCSigner eligible ctE sign sk) msg >>= fun σ =>
              ProbOracleComp.runState (cont σ)
                (ProbOracleComp.logOracle (honestCCSigner eligible ctE sign sk)) := by
        simp [ProbOracleComp.runState]
      rw [hstep, StateT.run_bind, ProbOracleComp.logOracle_run] at hz
      simp only [honestCCSigner] at hz
      split_ifs at hz with hcond
      · simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.mem_support_bind_iff,
          PMF.mem_support_map_iff] at hz
        rcases hz with ⟨⟨σ, log'⟩, ⟨σ', _, hpair⟩, hcont⟩
        rcases Prod.mk.inj hpair with ⟨hσ, hl⟩
        rw [← hσ, ← hl] at hcont
        have hlog' : HonestCCLogInv eligible ctE (log ++ [(msg, σ')]) := by
          refine ⟨?_, ?_⟩
          · intro entry hentry
            rcases List.mem_append.mp hentry with h1 | h2
            · exact hlog.1 entry h1
            · rcases List.mem_singleton.mp h2 with rfl
              exact ⟨hcond.1, hcond.2.2⟩
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hlog.2, List.nodup_singleton _, ?_⟩
            intro a ha b hb heq
            rcases List.mem_singleton.mp hb with rfl
            subst heq
            exact hcond.2.1 ha
        exact ih σ' (log ++ [(msg, σ')]) hlog' hcont
      · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hz
        rcases hz with ⟨⟨σ, log'⟩, hpair, hcont⟩
        rcases Prod.mk.inj hpair with ⟨hσ, hl⟩
        rw [hσ, hl] at hcont
        exact ih default log hlog hcont

/-- Every supported run of any oracle adversary against `honestCCSigner` produces a log satisfying
`HonestCCLogInv`. -/
theorem honestCCSigner_logInv {Id Code Ciphertext SigSK Sig α : Type}
    [Inhabited Sig]
    (eligible : Finset Id) (ctE : Id → Code → Ciphertext)
    (sign : SigSK → Id × Ciphertext → ProbComp Sig) (sk : SigSK)
    (A : ProbOracleComp (fun _ : Id × Ciphertext => Sig) α)
    {z : α × List ((Id × Ciphertext) × Sig)}
    (hz : z ∈ (ProbComp.eval (A.runLogWith (honestCCSigner eligible ctE sign sk))).support) :
    HonestCCLogInv eligible ctE z.2 :=
  honestCCSigner_logInv_from eligible ctE sign sk A []
    ⟨fun _ h => (List.not_mem_nil h).elim, List.nodup_nil⟩ hz

private theorem honestCCLogInv_unique_ciphertext {Id Code Ciphertext Sig : Type}
    {eligible : Finset Id} {ctE : Id → Code → Ciphertext}
    {log : List ((Id × Ciphertext) × Sig)}
    (hLog : HonestCCLogInv eligible ctE log)
    {id : Id} {e₁ e₂ : Ciphertext}
    (h₁ : (id, e₁) ∈ log.map Prod.fst) (h₂ : (id, e₂) ∈ log.map Prod.fst) :
    e₁ = e₂ := by
  rcases List.mem_map.mp h₁ with ⟨entry₁, hmem₁, heq₁⟩
  rcases List.mem_map.mp h₂ with ⟨entry₂, hmem₂, heq₂⟩
  rcases List.mem_iff_getElem.mp hmem₁ with ⟨i₁, hi₁, hget₁⟩
  rcases List.mem_iff_getElem.mp hmem₂ with ⟨i₂, hi₂, hget₂⟩
  let l := log.map fun ((v, _), _) => v
  have hi₁' : i₁ < l.length := by simpa [l] using hi₁
  have hi₂' : i₂ < l.length := by simpa [l] using hi₂
  have hid_eq : l[i₁]'hi₁' = l[i₂]'hi₂' := by
    simp only [l, List.getElem_map, hget₁, hget₂]
    have h1 : entry₁.1.1 = id := congrArg Prod.fst heq₁
    have h2 : entry₂.1.1 = id := congrArg Prod.fst heq₂
    exact h1.trans h2.symm
  have hfin : (⟨i₁, hi₁'⟩ : Fin l.length) = ⟨i₂, hi₂'⟩ :=
    (List.nodup_iff_injective_getElem.mp hLog.2) hid_eq
  have hi_eq : i₁ = i₂ := congrArg Fin.val hfin
  subst hi_eq
  have hentry : entry₁ = entry₂ := hget₁.symm.trans hget₂
  have h1 : entry₁.1.2 = e₁ := congrArg Prod.snd heq₁
  have h2 : entry₂.1.2 = e₂ := congrArg Prod.snd heq₂
  rw [← h1, hentry, h2]

/-- **Structural eligibility, at-most-one-vote-per-voter, and cast-binding**: if every proof in
`proofs` whose honest-CC signature verifies was issued in an `HonestCCLogInv` log, then:
1. every agreed entry `(id, e)` has `id ∈ eligible` and `e = ctE id c` for some `c : Code`;
2. every voter `id` has at most one agreed ciphertext (`(id, e₁), (id, e₂) ∈ agreed → e₁ = e₂`);
3. if honest CC `h` signed `(id, e₀)` for `id`, then any agreed `(id, e)` satisfies `e = e₀`. -/
theorem eligibility_and_uniqueness_of_honestCC_log
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    {log : List ((Id × Ciphertext) × Sig)}
    (hLog : HonestCCLogInv params.eligible ctE log)
    {proofs : Finset (TallyProof Id Ciphertext Sig m na)}
    (hNoForge : ∀ p ∈ proofs, ValidTallyProof params pk hCA p →
      (p.voter, p.ciphertext) ∈ log.map Prod.fst) :
    (∀ id e, (id, e) ∈ agreedEntriesFromProofs params pk hCA proofs →
      id ∈ params.eligible ∧ ∃ c : Code, e = ctE id c) ∧
    (∀ id e₁ e₂,
      (id, e₁) ∈ agreedEntriesFromProofs params pk hCA proofs →
      (id, e₂) ∈ agreedEntriesFromProofs params pk hCA proofs → e₁ = e₂) ∧
    (∀ id e₀ e,
      (id, e₀) ∈ log.map Prod.fst →
      (id, e) ∈ agreedEntriesFromProofs params pk hCA proofs → e = e₀) := by
  have hInLog : ∀ id e, (id, e) ∈ agreedEntriesFromProofs params pk hCA proofs →
      (id, e) ∈ log.map Prod.fst := by
    intro id e hmem
    obtain ⟨proof, hp, rfl, rfl, hval⟩ :=
      (mem_agreedEntriesFromProofs_iff params pk hCA proofs id e).mp hmem
    exact hNoForge proof hp hval
  refine ⟨?_, ?_, ?_⟩
  · intro id e hmem
    rcases List.mem_map.mp (hInLog id e hmem) with ⟨entry, hentry, heq⟩
    have ⟨he, hc⟩ := hLog.1 entry hentry
    have h1 : entry.1.1 = id := congrArg Prod.fst heq
    have h2 : entry.1.2 = e := congrArg Prod.snd heq
    rw [← h1, ← h2]
    exact ⟨he, hc⟩
  · intro id e₁ e₂ h₁ h₂
    exact honestCCLogInv_unique_ciphertext hLog (hInLog id e₁ h₁) (hInLog id e₂ h₂)
  · intro id e₀ e h₀ h
    exact honestCCLogInv_unique_ciphertext hLog (hInLog id e h) h₀

/-- **Eligibility cardinality bound**: under `HonestCCLogInv` and no honest-CC signature forgeries,
the number of agreed votes cannot exceed the number of eligible voters (`|C_Agre| ≤ |Ids|`). -/
theorem votesAgre_card_le_eligible
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    {log : List ((Id × Ciphertext) × Sig)}
    (hLog : HonestCCLogInv params.eligible ctE log)
    {proofs : Finset (TallyProof Id Ciphertext Sig m na)}
    (hNoForge : ∀ p ∈ proofs, ValidTallyProof params pk hCA p →
      (p.voter, p.ciphertext) ∈ log.map Prod.fst) :
    (agreedEntriesFromProofs params pk hCA proofs).card ≤ params.eligible.card ∧
    (votesAgreFromProofs params pk hCA proofs).card ≤ params.eligible.card := by
  obtain ⟨hElig, hUniq, _⟩ :=
    eligibility_and_uniqueness_of_honestCC_log params pk hCA ctE hLog hNoForge
  have hcardEntries :
      (agreedEntriesFromProofs params pk hCA proofs).card ≤ params.eligible.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx
      exact (hElig x.1 x.2 hx).1
    · intro x hx y hy hxy
      exact Prod.ext hxy (hUniq x.1 x.2 y.2 hx (hxy ▸ hy))
  exact ⟨hcardEntries, (card_votesAgreFromProofs_le params pk hCA proofs).trans hcardEntries⟩

/-- **Unconditional confirmed-vote agreement across arbitrary honest-CC states (`main.tex:541`)**:
if two honest control components in `CCState.ValidInv` states accept only signatures under `pk h`
that were issued in an `HonestCCLogInv` log (e.g., via EUF-CMA unforgeability), then for every
voter `id` confirmed at both components (`st₁.cConf id = some e₁`, `st₂.cConf id = some e₂`),
they agree on the exact same ciphertext `e₁ = e₂` regardless of trace ordering or adversarial
noise. -/
theorem ccState_confirmed_agree_of_noForge
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    (params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv)
    (pk : Fin m → SigPK) (hCA : Id → Digest) (ctE : Id → Code → Ciphertext)
    (h : Fin m) {log : List ((Id × Ciphertext) × Sig)}
    (hLog : HonestCCLogInv params.eligible ctE log)
    {st₁ st₂ : CCState Id Ciphertext Sig m na}
    (hInv₁ : st₁.ValidInv params pk hCA ctE) (hInv₂ : st₂.ValidInv params pk hCA ctE)
    (hNoForge : ∀ id e σ,
      params.sigScheme.verify (pk h) (id, e) σ = true →
      (id, e) ∈ log.map Prod.fst)
    {id : Id} {e₁ e₂ : Ciphertext}
    (hc₁ : st₁.cConf id = some e₁) (hc₂ : st₂.cConf id = some e₂) :
    e₁ = e₂ := by
  obtain ⟨proof₁, _, hv₁, hct₁, hval₁, _⟩ :=
    ccState_extractProof_valid params pk hCA ctE hInv₁ hc₁
  obtain ⟨proof₂, _, hv₂, hct₂, hval₂, _⟩ :=
    ccState_extractProof_valid params pk hCA ctE hInv₂ hc₂
  have h1 : (id, e₁) ∈ log.map Prod.fst :=
    hNoForge id e₁ (proof₁.sigs h)
      (hv₁ ▸ hct₁ ▸ ((validTallyProof_iff params pk hCA proof₁).mp hval₁).2.2 h)
  have h2 : (id, e₂) ∈ log.map Prod.fst :=
    hNoForge id e₂ (proof₂.sigs h)
      (hv₂ ▸ hct₂ ▸ ((validTallyProof_iff params pk hCA proof₂).mp hval₂).2.2 h)
  exact honestCCLogInv_unique_ciphertext hLog h1 h2

/-! ### Exact EUF-CMA reduction for honest-CC policy (`Cslib.Crypto.Signature.Scheme`) -/

private noncomputable def honestCCSimHandler {Id Code Ciphertext Sig : Type}
    [Inhabited Sig]
    (eligible : Finset Id) (ctE : Id → Code → Ciphertext) :
    (q : ℕ ⊕ Id × Ciphertext) →
      StateT (List Id) (ProbOracleComp (fun _ : Id × Ciphertext => Sig))
        (probOracleSpec (fun _ : Id × Ciphertext => Sig) q) :=
  OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
    (fun msg seen =>
      @ite _ (msg.1 ∈ eligible ∧ msg.1 ∉ seen ∧ ∃ c : Code, msg.2 = ctE msg.1 c)
        (Classical.propDecidable _)
        ((fun σ => (σ, seen ++ [msg.1])) <$> ProbOracleComp.query msg)
        (pure (default, seen)))

/-- Transform any adversary `A` interacting with `honestCCSigner` into a standard
`Cslib.Crypto.Signature.Forger` interacting with the unrestricted EUF-CMA signing oracle
(`Signer.ofSign sigScheme.sign`) by locally enforcing `id ∈ eligible`, `id ∉ cSync`, and
`∃ c, e = ctE id c` before forwarding queries. -/
noncomputable def simulateHonestCCForEUFCMA {Id Code Ciphertext SigPK Sig : Type}
    [Inhabited Sig]
    (eligible : Finset Id) (ctE : Id → Code → Ciphertext)
    (A : Signature.Forger SigPK (Id × Ciphertext) Sig) :
    Signature.Forger SigPK (Id × Ciphertext) Sig :=
  fun pk =>
    Prod.fst <$>
      (OracleComp.interpret (honestCCSimHandler eligible ctE) (A pk)).run []

private theorem eval_runLogWith_simulateHonestCC {Id Code Ciphertext SigSK Sig α : Type}
    [Inhabited Sig]
    (eligible : Finset Id) (ctE : Id → Code → Ciphertext)
    (sign : SigSK → Id × Ciphertext → ProbComp Sig) (sk : SigSK)
    (prog : ProbOracleComp (fun _ : Id × Ciphertext => Sig) α)
    (log : List ((Id × Ciphertext) × Sig)) :
    ProbComp.eval ((ProbOracleComp.runState
        (Prod.fst <$>
          (OracleComp.interpret (honestCCSimHandler eligible ctE) prog).run
            (log.map fun ((id, _), _) => id))
        (ProbOracleComp.logOracle (Signer.ofSign sign sk))).run log) =
      ProbComp.eval ((ProbOracleComp.runState prog
        (ProbOracleComp.logOracle (honestCCSigner eligible ctE sign sk))).run log) := by
  classical
  induction prog using OracleComp.induction generalizing log with
  | pure a =>
    simp [ProbOracleComp.runState]
  | query_bind q cont ih =>
    cases q with
    | inl n =>
      have hL :
          (OracleComp.interpret (honestCCSimHandler eligible ctE)
              (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont)).run
                (log.map fun ((id, _), _) => id) =
            ProbOracleComp.sample (ProbComp.unifFin n) >>= fun x =>
              (OracleComp.interpret (honestCCSimHandler eligible ctE) (cont x)).run
                (log.map fun ((id, _), _) => id) := by
        simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
          OracleComp.interpret_query, StateT.run_bind]
        have hq :
            (honestCCSimHandler (Sig := Sig) eligible ctE (Sum.inl n)).run
                (log.map fun ((id, _), _) => id) =
              (fun x => (x, log.map fun ((id, _), _) => id)) <$>
                ProbOracleComp.sample (ProbComp.unifFin n) := by
          simp [honestCCSimHandler, StateT.lift, StateT.run, bind_pure_comp]
        rw [hq, bind_map_left]
      have hR :
          ProbOracleComp.runState
              (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont)
              (ProbOracleComp.logOracle (honestCCSigner eligible ctE sign sk)) =
            StateT.lift (ProbComp.unifFin n) >>= fun x =>
              ProbOracleComp.runState (cont x)
                (ProbOracleComp.logOracle (honestCCSigner eligible ctE sign sk)) := by
        simp [ProbOracleComp.runState]
      rw [hL, hR, map_bind, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        StateT.run_bind, StateT.run_bind]
      have hlift :
          (StateT.lift (ProbComp.unifFin n) :
              StateT (List ((Id × Ciphertext) × Sig)) ProbComp _).run log =
            (fun x => (x, log)) <$> ProbComp.unifFin n := by
        simp [StateT.lift, StateT.run, bind_pure_comp]
      rw [hlift]
      simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
      exact congrArg (ProbComp.eval (ProbComp.unifFin n)).bind (funext fun x => ih x log)
    | inr msg =>
      have hL :
          (OracleComp.interpret (honestCCSimHandler eligible ctE)
              (PFunctor.FreeM.bind (OracleComp.query (Sum.inr msg)) cont)).run
                (log.map fun ((id, _), _) => id) =
            (honestCCSimHandler eligible ctE (Sum.inr msg)).run
              (log.map fun ((id, _), _) => id) >>= fun p =>
              (OracleComp.interpret (honestCCSimHandler eligible ctE) (cont p.1)).run p.2 := by
        simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
          OracleComp.interpret_query, StateT.run_bind]
      have hR :
          ProbOracleComp.runState
              (PFunctor.FreeM.bind (OracleComp.query (Sum.inr msg)) cont)
              (ProbOracleComp.logOracle (honestCCSigner eligible ctE sign sk)) =
            ProbOracleComp.logOracle (honestCCSigner eligible ctE sign sk) msg >>= fun σ =>
              ProbOracleComp.runState (cont σ)
                (ProbOracleComp.logOracle (honestCCSigner eligible ctE sign sk)) := by
        simp [ProbOracleComp.runState]
      rw [hL, hR, map_bind, ProbOracleComp.runState_bind, StateT.run_bind, StateT.run_bind,
        ProbOracleComp.logOracle_run]
      have hstep :
          (honestCCSimHandler eligible ctE (Sum.inr msg)).run
              (log.map fun ((id, _), _) => id) =
            @ite _ (msg.1 ∈ eligible ∧ msg.1 ∉ (log.map fun ((id, _), _) => id) ∧
                ∃ c : Code, msg.2 = ctE msg.1 c) (Classical.propDecidable _)
              ((fun σ => (σ, (log.map fun ((id, _), _) => id) ++ [msg.1])) <$>
                ProbOracleComp.query msg)
              (pure ((default : Sig), log.map fun ((id, _), _) => id)) := rfl
      rw [hstep]
      simp only [honestCCSigner]
      split_ifs with hcond
      · simp only [ProbOracleComp.runState_map, ProbOracleComp.runState_query,
          StateT.run_map, ProbOracleComp.logOracle_run, Signer.ofSign_apply,
          ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
        refine congrArg (ProbComp.eval (sign sk msg)).bind (funext fun σ => ?_)
        have hseen :
            (log.map fun ((id, _), _) => id) ++ [msg.1] =
              ((log ++ [(msg, σ)]).map fun ((id, _), _) => id) := by
          simp
        simpa only [Function.comp_apply, hseen, ProbOracleComp.runState_map, StateT.run_map,
          ProbComp.eval_map] using ih σ (log ++ [(msg, σ)])
      · simp only [ProbOracleComp.runState_pure, StateT.run_pure,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
        exact ih default log

/-- Exact equivalence between existential forgery against `honestCCSigner` and `eufCmaExperiment`
for the simulated forger `simulateHonestCCForEUFCMA`. -/
theorem eval_honestCCForge_eq_eufCma {Id Code Ciphertext SigPK SigSK Sig : Type}
    [DecidableEq Id] [DecidableEq Ciphertext] [Inhabited Sig]
    (eligible : Finset Id) (ctE : Id → Code → Ciphertext)
    (sigScheme : Signature.Scheme SigPK SigSK (Id × Ciphertext) Sig)
    (A : Signature.Forger SigPK (Id × Ciphertext) Sig) :
    ProbComp.eval (forgeExperiment sigScheme.keyGen
        (honestCCSigner eligible ctE sigScheme.sign) (fun pk _ => sigScheme.verify pk)
        freshMessage A) =
      ProbComp.eval (sigScheme.eufCmaExperiment (simulateHonestCCForEUFCMA eligible ctE A)) := by
  simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, ProbComp.eval_bind,
    ProbComp.eval_pure]
  refine congrArg (ProbComp.eval sigScheme.keyGen).bind (funext fun ⟨pk, sk⟩ => ?_)
  have hrun := eval_runLogWith_simulateHonestCC eligible ctE sigScheme.sign sk (A pk) []
  simpa only [ProbOracleComp.runLogWith, simulateHonestCCForEUFCMA, List.map_nil] using
    congrArg (fun p => p.bind fun ⟨⟨m, σ⟩, log⟩ =>
      PMF.pure (sigScheme.verify pk m σ && freshMessage m σ log)) hrun.symm

/-- **Eligibility violation reduction to EUF-CMA (`main.tex:304, 340, 545`)**: any adversary
interacting with honest CC `h`'s signing oracle (`honestCCSigner`) that produces a verifying
signature on `(id, e)` with `id ∉ eligible` OR `∀ c, e ≠ ctE id c` succeeds with probability at
most `(sigScheme.eufCmaExperiment (simulateHonestCCForEUFCMA eligible ctE A)).succProbability`. -/
theorem eligibility_violation_le_eufCma {Id Code Ciphertext SigPK SigSK Sig : Type}
    [DecidableEq Id] [DecidableEq Ciphertext] [Inhabited Sig]
    (eligible : Finset Id) (ctE : Id → Code → Ciphertext)
    (sigScheme : Signature.Scheme SigPK SigSK (Id × Ciphertext) Sig)
    (A : Signature.Forger SigPK (Id × Ciphertext) Sig) :
    let badPred : (Id × Ciphertext) → Sig → List ((Id × Ciphertext) × Sig) → Bool :=
      fun msg _ _ =>
        @decide (msg.1 ∉ eligible ∨ ∀ c : Code, msg.2 ≠ ctE msg.1 c)
          (Classical.propDecidable _)
    Experiment.succProbability (forgeExperiment sigScheme.keyGen
        (honestCCSigner eligible ctE sigScheme.sign) (fun pk _ => sigScheme.verify pk)
        badPred A) ≤
      Experiment.succProbability
        (sigScheme.eufCmaExperiment (simulateHonestCCForEUFCMA eligible ctE A)) := by
  classical
  intro badPred
  rw [Experiment.succProbability, Experiment.succProbability,
    ← eval_honestCCForge_eq_eufCma eligible ctE sigScheme A]
  apply Game.succProbability_mono
  simp only [forgeExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨pk, sk⟩ _ =>
    PMF.bind_apply_mono_on_support _ _ fun ⟨⟨msg, σ⟩, log⟩ hout => ?_
  have hInv := honestCCSigner_logInv eligible ctE sigScheme.sign sk (A pk) hout
  cases hbad : badPred msg σ log
  · simp
  · have hfresh : freshMessage msg σ log = true := by
      simp only [freshMessage, decide_eq_true_eq]
      intro hmem
      rcases List.mem_map.mp hmem with ⟨entry, hentry, heq⟩
      have ⟨hElig, c, hc⟩ := hInv.1 entry hentry
      rw [heq] at hElig hc
      have hbadP : msg.1 ∉ eligible ∨ ∀ c : Code, msg.2 ≠ ctE msg.1 c := by
        simpa [badPred] using hbad
      rcases hbadP with hnotElig | hnoCode
      · exact hnotElig hElig
      · exact hnoCode c hc
    simp [hfresh]

/-- **Cast-as-intended substitution & double-voting reduction to EUF-CMA**
(`main.tex:304, 487-498`): any adversary interacting with honest CC `h`'s signing oracle
(`honestCCSigner`) that outputs a verifying signature on `(id, e)` while honest CC `h` previously
signed a DIFFERENT ciphertext `e₀ ≠ e` for the same voter `id` succeeds with probability at most
`(sigScheme.eufCmaExperiment (simulateHonestCCForEUFCMA eligible ctE A)).succProbability`. -/
theorem cast_substitution_le_eufCma {Id Code Ciphertext SigPK SigSK Sig : Type}
    [DecidableEq Id] [DecidableEq Ciphertext] [Inhabited Sig]
    (eligible : Finset Id) (ctE : Id → Code → Ciphertext)
    (sigScheme : Signature.Scheme SigPK SigSK (Id × Ciphertext) Sig)
    (A : Signature.Forger SigPK (Id × Ciphertext) Sig) :
    let substPred : (Id × Ciphertext) → Sig → List ((Id × Ciphertext) × Sig) → Bool :=
      fun msg _ log =>
        @decide (∃ e₀ : Ciphertext, e₀ ≠ msg.2 ∧ (msg.1, e₀) ∈ log.map Prod.fst)
          (Classical.propDecidable _)
    Experiment.succProbability (forgeExperiment sigScheme.keyGen
        (honestCCSigner eligible ctE sigScheme.sign) (fun pk _ => sigScheme.verify pk)
        substPred A) ≤
      Experiment.succProbability
        (sigScheme.eufCmaExperiment (simulateHonestCCForEUFCMA eligible ctE A)) := by
  classical
  intro substPred
  rw [Experiment.succProbability, Experiment.succProbability,
    ← eval_honestCCForge_eq_eufCma eligible ctE sigScheme A]
  apply Game.succProbability_mono
  simp only [forgeExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨pk, sk⟩ _ =>
    PMF.bind_apply_mono_on_support _ _ fun ⟨⟨msg, σ⟩, log⟩ hout => ?_
  have hInv := honestCCSigner_logInv eligible ctE sigScheme.sign sk (A pk) hout
  cases hsub : substPred msg σ log
  · simp
  · have hfresh : freshMessage msg σ log = true := by
      simp only [freshMessage, decide_eq_true_eq]
      intro hmem
      have hsubP : ∃ e₀ : Ciphertext, e₀ ≠ msg.2 ∧ (msg.1, e₀) ∈ log.map Prod.fst := by
        simpa [substPred] using hsub
      rcases hsubP with ⟨e₀, hne, hmem₀⟩
      exact hne (honestCCLogInv_unique_ciphertext hInv hmem₀ hmem)
    simp [hfresh]

/-! ### Tallied-as-recorded (`main.tex:538-550`) -/

/-- Soundness predicate for the privacy-preserving verifiable tally mechanism (§3.3,
`main.tex:550`): the tallied multiset of plain votes `tally` decrypts the ciphertext multiset of
`agreedEntries` accurately under `encSk`. -/
def ValidVerifiableTally {Id EncPK EncSK Plain Ciphertext : Type}
    (encScheme : PKE EncPK EncSK Plain Ciphertext) (encSk : EncSK)
    (agreedEntries : Finset (Id × Ciphertext)) (tally : Multiset Plain) : Prop :=
  tally.map some = (agreedEntries.val.map Prod.snd).map (encScheme.decrypt encSk)

/-- Characterization of `ValidVerifiableTally`. -/
theorem validVerifiableTally_iff {Id EncPK EncSK Plain Ciphertext : Type}
    (encScheme : PKE EncPK EncSK Plain Ciphertext) (encSk : EncSK)
    (agreedEntries : Finset (Id × Ciphertext)) (tally : Multiset Plain) :
    ValidVerifiableTally encScheme encSk agreedEntries tally ↔
      tally.map some = (agreedEntries.val.map Prod.snd).map (encScheme.decrypt encSk) := by
  rfl

/-- **Tallied-as-recorded (`main.tex:304, 340, 538-550`)**: under honest setup, encryption
correctness, cast-as-intended agreement (`e = ctE id (B.ptc (intended id))` for each agreed entry),
and a sound verifiable tally mechanism, the final election tally equals the exact multiset of
intended plain votes of the confirmed voters. -/
theorem tallied_as_recorded
    {Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK : Type} {m na nv : ℕ}
    {params : ProtocolParams Id Plain Code Ciphertext Digest SigPK SigSK Sig EncPK EncSK m na nv}
    (hEnc : params.encScheme.Correct)
    {encPk : EncPK} {encSk : EncSK}
    (hEncKeys : (encPk, encSk) ∈ (ProbComp.eval params.encScheme.keyGen).support)
    {setup : Id → VoterSetup Plain Code Ciphertext Digest m na nv}
    (hSetup : ∀ id ∈ params.eligible, (setup id).HonestSetupInv params encPk)
    (intended : Id → Plain)
    {agreedEntries : Finset (Id × Ciphertext)}
    (hCast : ∀ entry ∈ agreedEntries,
      entry.1 ∈ params.eligible ∧
      entry.2 = (setup entry.1).ctE ((setup entry.1).ballot.ptc (intended entry.1)))
    {tally : Multiset Plain}
    (hTally : ValidVerifiableTally params.encScheme encSk agreedEntries tally) :
    tally = (agreedEntries.val.map Prod.fst).map intended := by
  have hmap : tally.map some = ((agreedEntries.val.map Prod.fst).map intended).map some := by
    rw [hTally, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun entry hentry => ?_
    obtain ⟨hElig, hct⟩ := hCast entry (Finset.mem_def.mpr hentry)
    simp only [Function.comp_apply, hct]
    exact setup_decrypt_ctE_ptc_eq hEnc hEncKeys (hSetup entry.1 hElig) (intended entry.1)
  exact Multiset.map_injective (Option.some_injective Plain) hmap

end Papers.arxiv_2311_12710
