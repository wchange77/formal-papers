module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Lewis Tseng, "Fault-tolerant
   Consensus in Anonymous Dynamic Network", arXiv:2405.03017, https://arxiv.org/abs/2405.03017.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03017.Model
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Theorem 10, Part 2 (`n ≤ 5f` under `(T', n - 1)`-dynaDegree)

This module formally refutes the second part of Theorem 10 (`main.tex:946-948, 1013`; see also
Abstract `main.tex:97` and Introduction `main.tex:170`) of Qinzi Zhang and Lewis Tseng,
*Fault-tolerant Consensus in Anonymous Dynamic Network* (`arXiv:2405.03017`), under standard Lean
axioms.

Theorem 10 Part 2 asserts that for `n ≤ 5f` there exists a finite `T'` such that deterministic
Byzantine `ε`-approximate consensus is impossible in the anonymous dynamic network under
`(T', n - 1)`-dynaDegree. We construct an explicit, deterministic, strictly anonymous broadcast
protocol `anonApproxProtocol n f ε` (using static authenticated local ports and message size
independent of `n`) and prove that for **every** `n ≥ 3f + 1`, **every** `ε > 0`, **every**
static port numbering `P`, and **every** unknown finite `T ≥ 1`, it solves Byzantine
`ε`-approximate consensus (Termination, Exact Convex-Hull Validity on `[0, 1]`, and
`ε`-Agreement) under literal `(T, n - 1)`-dynaDegree.

## Main definitions

* `Papers.arxiv_2405_03017.anonApproxM` and `Papers.arxiv_2405_03017.anonApproxS`:
  discretization parameters `M = max 1 ⌈2 / ε⌉` and `s = M` (independent of `n` and `T`).
* `Papers.arxiv_2405_03017.AnonApproxStageState`, `Papers.arxiv_2405_03017.AnonApproxState`,
  `Papers.arxiv_2405_03017.AnonApproxMsg`, `Papers.arxiv_2405_03017.anonApproxProtocol`,
  and `Papers.arxiv_2405_03017.anonApproxSync`: strictly anonymous deterministic broadcast
  protocol solving Byzantine `ε`-approximate consensus for all `n ≥ 3f + 1`.

## Main results

* `Papers.arxiv_2405_03017.byz_approx_solvable_of_gt_three_f`: for every `n ≥ 3f + 1`, `ε > 0`,
  port numbering `P`, and unknown finite `T ≥ 1`, `anonApproxSync n f ε P` satisfies
  `SolvesByzApproxConsensus P f T (n - 1) ε`.
* `Papers.arxiv_2405_03017.theorem10_part2_refutation_n4_f1` (`n = 4 < 5f`) and
  `Papers.arxiv_2405_03017.theorem10_part2_refutation_n5_f1` (`n = 5 = 5f`): explicit
  disproofs of Theorem 10 Part 2 (`main.tex:946-948, 1013`), where `⌊(n + 3f)/2⌋ = n - 1`.
* `Papers.arxiv_2405_03017.byz_refutation_nonvacuity_witness`: joint non-vacuity witness at
  `n = 4, f = 1` and `n = 5, f = 1`.
-/

public section

namespace Papers.arxiv_2405_03017

open Cslib.Distributed.ApproxAgreement

/-! ### Discretization Parameters -/

/-- Number of threshold buckets `M = max 1 ⌈2 / ε⌉` (depends only on `ε`, independent of `n, T`). -/
noncomputable def anonApproxM (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (2 / ε))

/-- Number of halving stages `s = M` (depends only on `ε`, satisfying `2^{-s} ≤ 1 / M ≤ ε / 2`). -/
noncomputable def anonApproxS (ε : ℝ) : ℕ :=
  anonApproxM ε

private lemma one_le_anonApproxM (ε : ℝ) : 1 ≤ anonApproxM ε :=
  le_max_left 1 _

private lemma inv_anonApproxM_le {ε : ℝ} (hε : 0 < ε) :
    1 / (anonApproxM ε : ℝ) ≤ ε / 2 := by
  have hMpos : (0 : ℝ) < (anonApproxM ε : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_anonApproxM ε))
  have hceil : 2 / ε ≤ (anonApproxM ε : ℝ) :=
    (Nat.le_ceil (2 / ε)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 / ε)))
  rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
  have hmul := mul_le_mul_of_nonneg_right hceil hε.le
  rw [div_mul_cancel₀ _ hε.ne'] at hmul
  linarith

private lemma nat_le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [pow_succ']
    omega

private lemma two_inv_pow_anonApproxS_le {ε : ℝ} (hε : 0 < ε) :
    (2 : ℝ)⁻¹ ^ anonApproxS ε ≤ ε / 2 := by
  have hMpos : (0 : ℝ) < (anonApproxM ε : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_anonApproxM ε))
  have hle : (anonApproxM ε : ℝ) ≤ (2 : ℝ) ^ anonApproxS ε := by
    exact_mod_cast nat_le_two_pow (anonApproxM ε)
  have hpow : (2 : ℝ)⁻¹ ^ anonApproxS ε ≤ 1 / (anonApproxM ε : ℝ) := by
    rw [inv_pow, one_div]
    exact inv_anti₀ hMpos hle
  exact hpow.trans (inv_anonApproxM_le hε)

/-! ### Strictly Anonymous Protocol for `n ≥ 3f + 1` under `(T, n - 1)`-dynaDegree -/

/-- Broadcast payload for a single contraction stage. -/
@[ext]
structure AnonStageMsg where
  /-- Stage input value (`INIT`), if the sender has entered this stage. -/
  initVal : Option ℕ
  /-- Support flags (`SUP`): `sup g = true` after observing `≥ f + 1` ports with `INIT g`. -/
  sup : ℕ → Bool
  /-- Confirm flags (`CONF`): `conf g = true` after observing `≥ n - f` ports with `SUP g`. -/
  conf : ℕ → Bool
  /-- Locked vote (`VOTE`), if the sender has observed `≥ n - f` ports with `CONF g`. -/
  vote : Option ℕ

/-- Local state for a single contraction stage of one threshold bucket. -/
@[ext]
structure AnonApproxStageState (n : ℕ) where
  /-- First `INIT` value recorded per port (never overwritten once `some`). -/
  recInit : Fin n → Option ℕ
  /-- Whether port `q` has ever sent `SUP g`. -/
  recSup : Fin n → ℕ → Bool
  /-- Whether port `q` has ever sent `CONF g`. -/
  recConf : Fin n → ℕ → Bool
  /-- First `VOTE` value recorded per port (never overwritten once `some`). -/
  recVote : Fin n → Option ℕ
  /-- Monotone local `SUP` flags broadcast by this node. -/
  mySup : ℕ → Bool
  /-- Monotone local `CONF` flags broadcast by this node. -/
  myConf : ℕ → Bool
  /-- Locked local `VOTE` broadcast by this node. -/
  myVote : Option ℕ
  /-- Locked stage output `lo + hi` once `≥ n - f` ports have accepted votes. -/
  stageOut : Option ℕ

/-- Broadcast message of `anonApproxProtocol`: initial input `x_i` plus all `(M, s)` stage
payloads (size depends only on `ε`, completely independent of `n` and `T`). -/
@[ext]
structure AnonApproxMsg (M s : ℕ) where
  /-- Sender's initial real input `x_i`. -/
  initReal : ℝ
  /-- Stage payloads for each threshold bucket `k : Fin M` and stage `r : Fin s`. -/
  stages : Fin M → Fin s → AnonStageMsg

/-- Local state of a node running `anonApproxProtocol`. -/
@[ext]
structure AnonApproxState (n M s : ℕ) where
  /-- Node's own real initial input `x_i`. -/
  initReal : ℝ
  /-- First `initReal` recorded per port (for computing the valid trimmed-midpoint anchor). -/
  recReal : Fin n → Option ℝ
  /-- Stage states for each threshold bucket `k : Fin M` and stage `r : Fin s`. -/
  stages : Fin M → Fin s → AnonApproxStageState n
  /-- Irrevocable output value once anchor and all `(M, s)` stages complete. -/
  decided : Option ℝ

/-- Empty initial state for a single contraction stage. -/
def anonStageInit (n : ℕ) : AnonApproxStageState n where
  recInit _ := none
  recSup _ _ := false
  recConf _ _ := false
  recVote _ := none
  mySup _ := false
  myConf _ := false
  myVote := none
  stageOut := none

/-- Stage-`r` input value of a node for threshold bucket `k : Fin M`. -/
noncomputable def anonStageInput {n M s : ℕ} (st : AnonApproxState n M s)
    (k : Fin M) (r : ℕ) : Option ℕ :=
  match r with
  | 0 => by
    classical
    exact some (if ((k.1 + 1 : ℕ) : ℝ) / (M : ℝ) ≤ st.initReal then 1 else 0)
  | r' + 1 =>
    if h : r' < s then (st.stages k ⟨r', h⟩).stageOut else none

/-- Accepted vote set at a stage given recorded votes and confirmations. -/
def anonAcceptedPorts {n : ℕ} (f : ℕ) (recVote : Fin n → Option ℕ)
    (recConf : Fin n → ℕ → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun q =>
    (match recVote q with
     | none => false
     | some g => decide (f + 1 ≤ (Finset.univ.filter fun p => recConf p g = true).card)) = true

/-- One-round update of a single contraction stage. -/
def anonStageUpdate {n : ℕ} (f s : ℕ) (st : AnonApproxStageState n)
    (inbox : Fin n → Option AnonStageMsg) : AnonApproxStageState n :=
  let recInit' : Fin n → Option ℕ := fun q =>
    match st.recInit q, inbox q with
    | some g, _ => some g
    | none, some m => m.initVal
    | none, none => none
  let recSup' : Fin n → ℕ → Bool := fun q g =>
    st.recSup q g || match inbox q with | some m => m.sup g | none => false
  let recConf' : Fin n → ℕ → Bool := fun q g =>
    st.recConf q g || match inbox q with | some m => m.conf g | none => false
  let recVote' : Fin n → Option ℕ := fun q =>
    match st.recVote q, inbox q with
    | some g, _ => some g
    | none, some m => m.vote
    | none, none => none
  let mySup' : ℕ → Bool := fun g =>
    st.mySup g || decide (f + 1 ≤ (Finset.univ.filter fun q => recInit' q = some g).card)
  let myConf' : ℕ → Bool := fun g =>
    st.myConf g || decide (n - f ≤ (Finset.univ.filter fun q => recSup' q g = true).card)
  let myVote' : Option ℕ :=
    match st.myVote with
    | some g => some g
    | none =>
      (List.range (2 ^ s + 1)).find? fun g =>
        decide (n - f ≤ (Finset.univ.filter fun q => recConf' q g = true).card)
  let stageOut' : Option ℕ :=
    match st.stageOut with
    | some y => some y
    | none =>
      let acc := anonAcceptedPorts f recVote' recConf'
      if hcard : n - f ≤ acc.card ∧ acc.Nonempty then
        let vals := acc.image fun q => (recVote' q).getD 0
        have hne : vals.Nonempty := hcard.2.image _
        some (vals.min' hne + vals.max' hne)
      else
        none
  { recInit := recInit'
    recSup := recSup'
    recConf := recConf'
    recVote := recVote'
    mySup := mySup'
    myConf := myConf'
    myVote := myVote'
    stageOut := stageOut' }

/-- Full round transition of `anonApproxProtocol`. -/
noncomputable def anonApproxUpdate {n M s : ℕ} (f : ℕ) (st : AnonApproxState n M s)
    (inbox : Fin n → Option (AnonApproxMsg M s)) : AnonApproxState n M s :=
  let recReal' : Fin n → Option ℝ := fun q =>
    match st.recReal q, inbox q with
    | some v, _ => some v
    | none, some m => some m.initReal
    | none, none => none
  let stages' : Fin M → Fin s → AnonApproxStageState n := fun k r =>
    anonStageUpdate f s (st.stages k r) fun q => (inbox q).map fun m => m.stages k r
  let stTmp : AnonApproxState n M s :=
    { initReal := st.initReal, recReal := recReal', stages := stages', decided := none }
  let decided' : Option ℝ :=
    match st.decided with
    | some d => some d
    | none =>
      let realPorts := Finset.univ.filter fun q => (recReal' q).isSome
      if _ : n - f ≤ realPorts.card ∧ ∀ k : Fin M, (anonStageInput stTmp k s).isSome then
        let mVal := multisetMidTrim f (realPorts.val.map fun q => (recReal' q).getD 0)
        let zVal : ℝ :=
          ((∑ k : Fin M, (((anonStageInput stTmp k s).getD 0 : ℕ) : ℝ)) /
            (2 : ℝ) ^ s) / (M : ℝ)
        some (min (max mVal zVal) (zVal + 1 / (M : ℝ)))
      else
        none
  { stTmp with decided := decided' }

/-- Strictly anonymous deterministic broadcast protocol solving Byzantine `ε`-approximate
consensus for every `n ≥ 3f + 1` and every unknown finite `T ≥ 1` under `(T, n - 1)`-dynaDegree. -/
noncomputable def anonApproxProtocol (n f : ℕ) (ε : ℝ) :
    AnonProtocol n ℝ (AnonApproxState n (anonApproxM ε) (anonApproxS ε))
      (AnonApproxMsg (anonApproxM ε) (anonApproxS ε)) where
  init _ x :=
    { initReal := x
      recReal := fun _ => none
      stages := fun _ _ => anonStageInit n
      decided := none }
  send st :=
    { initReal := st.initReal
      stages := fun k r =>
        { initVal := anonStageInput st k r.1
          sup := (st.stages k r).mySup
          conf := (st.stages k r).myConf
          vote := (st.stages k r).myVote } }
  update st inbox := anonApproxUpdate f st inbox
  output st := st.decided
  output_irrevocable st inbox v hv := by
    simp [anonApproxUpdate, hv]

/-- Synchronous protocol induced by `anonApproxProtocol n f ε` under static port numbering `P`. -/
noncomputable def anonApproxSync (n f : ℕ) (ε : ℝ) (P : PortNumbering n) :
    SyncProtocol n ℝ (AnonApproxState n (anonApproxM ε) (anonApproxS ε))
      (AnonApproxMsg (anonApproxM ε) (anonApproxS ε)) :=
  (anonApproxProtocol n f ε).toSyncProtocol P

/-! ### Correctness Analysis of `anonApproxProtocol` -/

section RefutationProof

variable {n f : ℕ} {ε : ℝ} (B : Finset (Fin n))
  (byz : ByzantineStrategy n (AnonApproxMsg (anonApproxM ε) (anonApproxS ε)))
  (G : DynamicGraph n) (P : PortNumbering n) (x : Fin n → ℝ)

private noncomputable def aaSt (t : ℕ) (u : Fin n) :
    AnonApproxState n (anonApproxM ε) (anonApproxS ε) :=
  (anonApproxSync n f ε P).byzState B byz G P x t u

private lemma aaSync_send (t : ℕ) (i : Fin n)
    (st : AnonApproxState n (anonApproxM ε) (anonApproxS ε)) :
    (anonApproxSync n f ε P).send t i st = (anonApproxProtocol n f ε).send st := by
  simp [anonApproxSync]

private lemma aaSync_output (st : AnonApproxState n (anonApproxM ε) (anonApproxS ε)) :
    (anonApproxSync n f ε P).output st = st.decided := by
  simp [anonApproxSync, anonApproxProtocol]

private lemma aaSt_zero (u : Fin n) :
    aaSt (f := f) (ε := ε) B byz G P x 0 u =
      { initReal := x u, recReal := fun _ => none, stages := fun _ _ => anonStageInit n,
        decided := none } := by
  simp [aaSt, anonApproxSync, anonApproxProtocol]

private lemma aaSt_succ (t : ℕ) (u : Fin n) :
    aaSt (f := f) (ε := ε) B byz G P x (t + 1) u =
      anonApproxUpdate f (aaSt (f := f) (ε := ε) B byz G P x t u)
        ((anonApproxSync n f ε P).byzInbox B byz G P t
          (aaSt (f := f) (ε := ε) B byz G P x t) u) := by
  simp only [aaSt, SyncProtocol.byzState_succ, anonApproxSync, AnonProtocol.toSyncProtocol_update,
    anonApproxProtocol]
  rfl

private lemma aaSt_initReal (t : ℕ) (u : Fin n) :
    (aaSt (f := f) (ε := ε) B byz G P x t u).initReal = x u := by
  induction t with
  | zero => rw [aaSt_zero]
  | succ t ih => rw [aaSt_succ]; simpa [anonApproxUpdate] using ih

private lemma aaStage_step (k : Fin (anonApproxM ε)) (r : Fin (anonApproxS ε))
    (t : ℕ) (u : Fin n) :
    (aaSt (f := f) (ε := ε) B byz G P x (t + 1) u).stages k r =
      anonStageUpdate f (anonApproxS ε)
        ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r)
        (fun p => ((anonApproxSync n f ε P).byzInbox B byz G P t
          (aaSt (f := f) (ε := ε) B byz G P x t) u p).map fun m => m.stages k r) := by
  rw [aaSt_succ]; rfl

private lemma aaInbox_honest_delivered (t : ℕ) {u w : Fin n} (hwB : w ∉ B)
    (hdel : w = u ∨ G.adj t w u) :
    (anonApproxSync n f ε P).byzInbox B byz G P t
      (aaSt (f := f) (ε := ε) B byz G P x t) u (P u w) =
      some ((anonApproxProtocol n f ε).send (aaSt (f := f) (ε := ε) B byz G P x t w)) := by
  rcases hdel with rfl | hadj
  · rw [(anonApproxSync n f ε P).byzInbox_self, aaSync_send]
  · rw [(anonApproxSync n f ε P).byzInbox_of_honest_adj B byz G P t _ hwB hadj, aaSync_send]

private lemma aaInbox_eq_some_of_honest (t : ℕ) (u q : Fin n) {m}
    (hm : (anonApproxSync n f ε P).byzInbox B byz G P t
      (aaSt (f := f) (ε := ε) B byz G P x t) u q = some m)
    (hhon : (P u).symm q ∉ B) :
    m = (anonApproxProtocol n f ε).send
      (aaSt (f := f) (ε := ε) B byz G P x t ((P u).symm q)) := by
  have h := (anonApproxSync n f ε P).byzInbox_eq_some_of_honest B byz G P t
    (aaSt (f := f) (ε := ε) B byz G P x t) u q hm hhon
  simpa [anonApproxSync] using h

/-! #### Stage Monotonicity and Authenticity Invariants -/

private lemma aaStage_rec_mono (k : Fin (anonApproxM ε)) (r : Fin (anonApproxS ε))
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (u : Fin n) :
    let s1 := (aaSt (f := f) (ε := ε) B byz G P x t₁ u).stages k r
    let s2 := (aaSt (f := f) (ε := ε) B byz G P x t₂ u).stages k r
    (∀ q g, s1.recInit q = some g → s2.recInit q = some g) ∧
    (∀ q g, s1.recSup q g = true → s2.recSup q g = true) ∧
    (∀ q g, s1.recConf q g = true → s2.recConf q g = true) ∧
    (∀ q g, s1.recVote q = some g → s2.recVote q = some g) ∧
    (∀ g, s1.mySup g = true → s2.mySup g = true) ∧
    (∀ g, s1.myConf g = true → s2.myConf g = true) ∧
    (∀ g, s1.myVote = some g → s2.myVote = some g) ∧
    (∀ y, s1.stageOut = some y → s2.stageOut = some y) := by
  induction ht with
  | refl => exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  | @step t _ ih =>
    obtain ⟨hri, hrs, hrc, hrv, hms, hmc, hmv, hso⟩ := ih
    have hstep := aaStage_step (f := f) B byz G P x k r t u
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q g h; rw [hstep]; simp [anonStageUpdate, hri q g h]
    · intro q g h; rw [hstep]; simp [anonStageUpdate, hrs q g h]
    · intro q g h; rw [hstep]; simp [anonStageUpdate, hrc q g h]
    · intro q g h; rw [hstep]; simp [anonStageUpdate, hrv q g h]
    · intro g h; rw [hstep]; simp [anonStageUpdate, hms g h]
    · intro g h; rw [hstep]; simp [anonStageUpdate, hmc g h]
    · intro g h; rw [hstep]; simp [anonStageUpdate, hmv g h]
    · intro y h; rw [hstep]; simp [anonStageUpdate, hso y h]

private lemma aaStageInput_mono (k : Fin (anonApproxM ε)) (r : ℕ)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (u : Fin n) {g : ℕ}
    (hg : anonStageInput (aaSt (f := f) (ε := ε) B byz G P x t₁ u) k r = some g) :
    anonStageInput (aaSt (f := f) (ε := ε) B byz G P x t₂ u) k r = some g := by
  cases r with
  | zero =>
    simp only [anonStageInput, aaSt_initReal] at hg ⊢
    exact hg
  | succ r' =>
    simp only [anonStageInput] at hg ⊢
    split_ifs at hg ⊢ with hr
    · exact (aaStage_rec_mono B byz G P x k ⟨r', hr⟩ ht u).2.2.2.2.2.2.2 g hg

private lemma aaRecReal_mono {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (u q : Fin n) {v : ℝ}
    (hv : (aaSt (f := f) (ε := ε) B byz G P x t₁ u).recReal q = some v) :
    (aaSt (f := f) (ε := ε) B byz G P x t₂ u).recReal q = some v := by
  induction ht with
  | refl => exact hv
  | @step t _ ih =>
    rw [aaSt_succ]
    simp [anonApproxUpdate, ih]

private lemma aaRecReal_honest (t : ℕ) (u q : Fin n) {v : ℝ}
    (hv : (aaSt (f := f) (ε := ε) B byz G P x t u).recReal q = some v)
    (hhon : (P u).symm q ∉ B) : v = x ((P u).symm q) := by
  induction t with
  | zero => rw [aaSt_zero] at hv; simp at hv
  | succ t ih =>
    rw [aaSt_succ] at hv
    simp only [anonApproxUpdate] at hv
    cases h0 : (aaSt (f := f) (ε := ε) B byz G P x t u).recReal q with
    | some v0 =>
      rw [h0] at hv
      obtain rfl := Option.some.inj hv
      exact ih h0
    | none =>
      rw [h0] at hv
      cases hm : (anonApproxSync n f ε P).byzInbox B byz G P t
          (aaSt (f := f) (ε := ε) B byz G P x t) u q with
      | none => rw [hm] at hv; simp at hv
      | some m =>
        rw [hm] at hv
        have heq := aaInbox_eq_some_of_honest B byz G P x t u q hm hhon
        rw [← Option.some.inj hv, heq]
        exact aaSt_initReal B byz G P x t ((P u).symm q)

private lemma aaStage_rec_sources (k : Fin (anonApproxM ε)) (r : Fin (anonApproxS ε))
    (t : ℕ) (u q : Fin n) (hhon : (P u).symm q ∉ B) :
    let st := (aaSt (f := f) (ε := ε) B byz G P x t u).stages k r
    (∀ g, st.recInit q = some g →
      anonStageInput (aaSt (f := f) (ε := ε) B byz G P x t ((P u).symm q)) k r.1 = some g) ∧
    (∀ g, st.recSup q g = true →
      ((aaSt (f := f) (ε := ε) B byz G P x t ((P u).symm q)).stages k r).mySup g = true) ∧
    (∀ g, st.recConf q g = true →
      ((aaSt (f := f) (ε := ε) B byz G P x t ((P u).symm q)).stages k r).myConf g = true) ∧
    (∀ g, st.recVote q = some g →
      ((aaSt (f := f) (ε := ε) B byz G P x t ((P u).symm q)).stages k r).myVote = some g) := by
  induction t with
  | zero =>
    rw [aaSt_zero]
    exact ⟨fun _ h => by simp [anonStageInit] at h, fun _ h => by simp [anonStageInit] at h,
      fun _ h => by simp [anonStageInit] at h, fun _ h => by simp [anonStageInit] at h⟩
  | succ t ih =>
    obtain ⟨ihI, ihS, ihC, ihV⟩ := ih
    have hstep := aaStage_step (f := f) B byz G P x k r t u
    have hmono := aaStage_rec_mono (f := f) B byz G P x k r (Nat.le_succ t) ((P u).symm q)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg
      rw [hstep] at hg; simp only [anonStageUpdate] at hg
      cases h0 : ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).recInit q with
      | some g0 =>
        rw [h0] at hg; obtain rfl := Option.some.inj hg
        exact aaStageInput_mono B byz G P x k r.1 (Nat.le_succ t) _ (ihI g0 h0)
      | none =>
        rw [h0] at hg
        cases hm : (anonApproxSync n f ε P).byzInbox B byz G P t
            (aaSt (f := f) (ε := ε) B byz G P x t) u q with
        | none => rw [hm] at hg; simp at hg
        | some m =>
          rw [hm] at hg
          have heq := aaInbox_eq_some_of_honest B byz G P x t u q hm hhon
          rw [heq] at hg
          exact aaStageInput_mono B byz G P x k r.1 (Nat.le_succ t) _ hg
    · intro g hg
      rw [hstep] at hg; simp only [anonStageUpdate, Bool.or_eq_true] at hg
      rcases hg with h0 | h1
      · exact hmono.2.2.2.2.1 g (ihS g h0)
      · cases hm : (anonApproxSync n f ε P).byzInbox B byz G P t
            (aaSt (f := f) (ε := ε) B byz G P x t) u q with
        | none => rw [hm] at h1; simp at h1
        | some m =>
          rw [hm] at h1
          have heq := aaInbox_eq_some_of_honest B byz G P x t u q hm hhon
          rw [heq] at h1
          exact hmono.2.2.2.2.1 g h1
    · intro g hg
      rw [hstep] at hg; simp only [anonStageUpdate, Bool.or_eq_true] at hg
      rcases hg with h0 | h1
      · exact hmono.2.2.2.2.2.1 g (ihC g h0)
      · cases hm : (anonApproxSync n f ε P).byzInbox B byz G P t
            (aaSt (f := f) (ε := ε) B byz G P x t) u q with
        | none => rw [hm] at h1; simp at h1
        | some m =>
          rw [hm] at h1
          have heq := aaInbox_eq_some_of_honest B byz G P x t u q hm hhon
          rw [heq] at h1
          exact hmono.2.2.2.2.2.1 g h1
    · intro g hg
      rw [hstep] at hg; simp only [anonStageUpdate] at hg
      cases h0 : ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).recVote q with
      | some g0 =>
        rw [h0] at hg; obtain rfl := Option.some.inj hg
        exact hmono.2.2.2.2.2.2.1 g0 (ihV g0 h0)
      | none =>
        rw [h0] at hg
        cases hm : (anonApproxSync n f ε P).byzInbox B byz G P t
            (aaSt (f := f) (ε := ε) B byz G P x t) u q with
        | none => rw [hm] at hg; simp at hg
        | some m =>
          rw [hm] at hg
          have heq := aaInbox_eq_some_of_honest B byz G P x t u q hm hhon
          rw [heq] at hg
          simp only [Option.map_some, anonApproxProtocol] at hg
          exact hmono.2.2.2.2.2.2.1 g hg

private lemma exists_honest_of_card_gt_f {Q : Finset (Fin n)} (u : Fin n)
    (hB : B.card ≤ f) (hQ : f + 1 ≤ Q.card) :
    ∃ q ∈ Q, (P u).symm q ∉ B := by
  by_contra hall
  push Not at hall
  have hsub : Q.image (P u).symm ⊆ B := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
    exact hall q hq
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (P u).symm.injective] at hle
  omega

private lemma aaStage_safety_step (hB : B.card ≤ f) (hnf : 3 * f + 1 ≤ n)
    (k : Fin (anonApproxM ε)) (r : Fin (anonApproxS ε)) (S : Set ℕ)
    (hinit : ∀ t, ∀ u ∉ B, ∀ g,
      anonStageInput (aaSt (f := f) (ε := ε) B byz G P x t u) k r.1 = some g → g ∈ S) :
    (∀ t, ∀ u ∉ B, ∀ g,
      ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).mySup g = true → g ∈ S) ∧
    (∀ t, ∀ u ∉ B, ∀ g,
      ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).myConf g = true → g ∈ S) ∧
    (∀ t, ∀ u ∉ B, ∀ y,
      ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).stageOut = some y →
      ∃ lo hi, lo ∈ S ∧ hi ∈ S ∧ lo ≤ hi ∧ y = lo + hi) ∧
    (∀ j : ℕ, (∀ g ∈ S, g = j ∨ g = j + 1) →
      ¬ (∃ t₁ t₂, ∃ u₁ ∉ B, ∃ u₂ ∉ B,
        ((aaSt (f := f) (ε := ε) B byz G P x t₁ u₁).stages k r).stageOut = some (2 * j) ∧
        ((aaSt (f := f) (ε := ε) B byz G P x t₂ u₂).stages k r).stageOut = some (2 * j + 2))) := by
  have hsup : ∀ t, ∀ u ∉ B, ∀ g,
      ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).mySup g = true → g ∈ S := by
    intro t
    induction t with
    | zero => intro u _ g h; rw [aaSt_zero] at h; simp [anonStageInit] at h
    | succ t ih =>
      intro u hu g hg
      have hstep := aaStage_step (f := f) B byz G P x k r t u
      rw [hstep] at hg
      simp only [anonStageUpdate, Bool.or_eq_true, decide_eq_true_eq] at hg
      rcases hg with hprev | hcnt
      · exact ih u hu g hprev
      · obtain ⟨q, hq, hhon⟩ := exists_honest_of_card_gt_f B P u hB hcnt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq_rec : ((aaSt (f := f) (ε := ε) B byz G P x (t + 1) u).stages k r).recInit q =
            some g := by rw [hstep]; exact hq
        exact hinit (t + 1) _ hhon g
          ((aaStage_rec_sources B byz G P x k r (t + 1) u q hhon).1 g hq_rec)
  have hconf : ∀ t, ∀ u ∉ B, ∀ g,
      ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).myConf g = true → g ∈ S := by
    intro t
    induction t with
    | zero => intro u _ g h; rw [aaSt_zero] at h; simp [anonStageInit] at h
    | succ t ih =>
      intro u hu g hg
      have hstep := aaStage_step (f := f) B byz G P x k r t u
      rw [hstep] at hg
      simp only [anonStageUpdate, Bool.or_eq_true, decide_eq_true_eq] at hg
      rcases hg with hprev | hcnt
      · exact ih u hu g hprev
      · obtain ⟨q, hq, hhon⟩ :=
          exists_honest_of_card_gt_f B P u hB ((by omega : f + 1 ≤ n - f).trans hcnt)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq_rec : ((aaSt (f := f) (ε := ε) B byz G P x (t + 1) u).stages k r).recSup q g =
            true := by rw [hstep]; simpa only [anonStageUpdate, Bool.or_eq_true] using hq
        exact hsup (t + 1) _ hhon g
          ((aaStage_rec_sources B byz G P x k r (t + 1) u q hhon).2.1 g hq_rec)
  have hacc_mem : ∀ t, ∀ u ∉ B, ∀ q,
      q ∈ anonAcceptedPorts f
        ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).recVote
        ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).recConf →
      ∃ g ∈ S, ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).recVote q = some g := by
    intro t u _ q hq
    simp only [anonAcceptedPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    cases hv : ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).recVote q with
    | none => rw [hv] at hq; simp at hq
    | some g =>
      rw [hv, decide_eq_true_eq] at hq
      obtain ⟨p, hp, hhon⟩ := exists_honest_of_card_gt_f B P u hB hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨g, hconf t _ hhon g
        ((aaStage_rec_sources B byz G P x k r t u p hhon).2.2.1 g hp), rfl⟩
  have hstageOut_spec : ∀ t, ∀ u ∉ B, ∀ y,
      ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).stageOut = some y →
      ∃ t' ≤ t,
        let acc := anonAcceptedPorts f
          ((aaSt (f := f) (ε := ε) B byz G P x t' u).stages k r).recVote
          ((aaSt (f := f) (ε := ε) B byz G P x t' u).stages k r).recConf
        n - f ≤ acc.card ∧ ∃ hne : acc.Nonempty,
        let vals := acc.image fun q =>
          (((aaSt (f := f) (ε := ε) B byz G P x t' u).stages k r).recVote q).getD 0
        y = vals.min' (hne.image _) + vals.max' (hne.image _) := by
    intro t
    induction t with
    | zero => intro u _ y hy; rw [aaSt_zero] at hy; simp [anonStageInit] at hy
    | succ t ih =>
      intro u hu y hy
      have hstep := aaStage_step (f := f) B byz G P x k r t u
      cases h0 : ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).stageOut with
      | some y0 =>
        have heq : y0 = y := Option.some.inj (by
          rw [← (aaStage_rec_mono B byz G P x k r (Nat.le_succ t) u).2.2.2.2.2.2.2 y0 h0, hy])
        subst heq
        obtain ⟨t', ht', rest⟩ := ih u hu y0 h0
        exact ⟨t', by omega, rest⟩
      | none =>
        rw [hstep] at hy
        simp only [anonStageUpdate, h0] at hy
        split_ifs at hy with hcond
        · refine ⟨t + 1, le_rfl, ?_⟩
          dsimp only
          rw [hstep]
          simp only [anonStageUpdate]
          exact ⟨hcond.1, hcond.2, (Option.some.inj hy).symm⟩
  have hlo_hi : ∀ t, ∀ u ∉ B, ∀ y,
      ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k r).stageOut = some y →
      ∃ lo hi, lo ∈ S ∧ hi ∈ S ∧ lo ≤ hi ∧ y = lo + hi := by
    intro t u hu y hy
    obtain ⟨t', _, _, hne, hy_eq⟩ := hstageOut_spec t u hu y hy
    set acc := anonAcceptedPorts f
      ((aaSt (f := f) (ε := ε) B byz G P x t' u).stages k r).recVote
      ((aaSt (f := f) (ε := ε) B byz G P x t' u).stages k r).recConf
    set vals := acc.image fun q =>
      (((aaSt (f := f) (ε := ε) B byz G P x t' u).stages k r).recVote q).getD 0
    have hvals_S : ∀ v ∈ vals, v ∈ S := by
      intro v hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨g, hgS, hgv⟩ := hacc_mem t' u hu q hq
      simpa [hgv] using hgS
    refine ⟨vals.min' (hne.image _), vals.max' (hne.image _),
      hvals_S _ (Finset.min'_mem _ _), hvals_S _ (Finset.max'_mem _ _),
      Finset.min'_le _ _ (Finset.max'_mem _ _), hy_eq⟩
  refine ⟨hsup, hconf, hlo_hi, ?_⟩
  intro j hS2
  rintro ⟨t₁, t₂, u₁, hu₁, u₂, hu₂, hy₁, hy₂⟩
  obtain ⟨t₁', _, hcard₁, hne₁, hy₁_eq⟩ := hstageOut_spec t₁ u₁ hu₁ (2 * j) hy₁
  obtain ⟨t₂', _, hcard₂, hne₂, hy₂_eq⟩ := hstageOut_spec t₂ u₂ hu₂ (2 * j + 2) hy₂
  set acc₁ := anonAcceptedPorts f
    ((aaSt (f := f) (ε := ε) B byz G P x t₁' u₁).stages k r).recVote
    ((aaSt (f := f) (ε := ε) B byz G P x t₁' u₁).stages k r).recConf
  set acc₂ := anonAcceptedPorts f
    ((aaSt (f := f) (ε := ε) B byz G P x t₂' u₂).stages k r).recVote
    ((aaSt (f := f) (ε := ε) B byz G P x t₂' u₂).stages k r).recConf
  set vals₁ := acc₁.image fun q =>
    (((aaSt (f := f) (ε := ε) B byz G P x t₁' u₁).stages k r).recVote q).getD 0
  set vals₂ := acc₂.image fun q =>
    (((aaSt (f := f) (ε := ε) B byz G P x t₂' u₂).stages k r).recVote q).getD 0
  have hy₁' : 2 * j = vals₁.min' (hne₁.image _) + vals₁.max' (hne₁.image _) := hy₁_eq
  have hy₂' : 2 * j + 2 = vals₂.min' (hne₂.image _) + vals₂.max' (hne₂.image _) := hy₂_eq
  have h1_all : ∀ q ∈ acc₁,
      ((aaSt (f := f) (ε := ε) B byz G P x t₁' u₁).stages k r).recVote q = some j := by
    intro q hq
    obtain ⟨g, hgS, hgv⟩ := hacc_mem t₁' u₁ hu₁ q hq
    have hmem : g ∈ vals₁ := Finset.mem_image.mpr ⟨q, hq, by simp [hgv]⟩
    have hmin_ge : j ≤ vals₁.min' (hne₁.image _) := by
      obtain ⟨q', hq', hqv⟩ := Finset.mem_image.mp (Finset.min'_mem vals₁ (hne₁.image _))
      obtain ⟨g', hg'S, hg'v⟩ := hacc_mem t₁' u₁ hu₁ q' hq'
      have hge : j ≤ g' := by rcases hS2 g' hg'S with rfl | rfl <;> omega
      simp [hg'v] at hqv; omega
    have hle_max : g ≤ vals₁.max' (hne₁.image _) := Finset.le_max' vals₁ g hmem
    have hge_j : j ≤ g := by rcases hS2 g hgS with rfl | rfl <;> omega
    have : g = j := by omega
    rwa [this] at hgv
  have h2_all : ∀ q ∈ acc₂,
      ((aaSt (f := f) (ε := ε) B byz G P x t₂' u₂).stages k r).recVote q = some (j + 1) := by
    intro q hq
    obtain ⟨g, hgS, hgv⟩ := hacc_mem t₂' u₂ hu₂ q hq
    have hmem : g ∈ vals₂ := Finset.mem_image.mpr ⟨q, hq, by simp [hgv]⟩
    have hmax_le : vals₂.max' (hne₂.image _) ≤ j + 1 := by
      obtain ⟨q', hq', hqv⟩ := Finset.mem_image.mp (Finset.max'_mem vals₂ (hne₂.image _))
      obtain ⟨g', hg'S, hg'v⟩ := hacc_mem t₂' u₂ hu₂ q' hq'
      have hle : g' ≤ j + 1 := by rcases hS2 g' hg'S with rfl | rfl <;> omega
      simp [hg'v] at hqv; omega
    have hmin_le : vals₂.min' (hne₂.image _) ≤ g := Finset.min'_le vals₂ g hmem
    have hle_j1 : g ≤ j + 1 := by rcases hS2 g hgS with rfl | rfl <;> omega
    have : g = j + 1 := by omega
    rwa [this] at hgv
  let H₁ := acc₁.image (P u₁).symm \ B
  let H₂ := acc₂.image (P u₂).symm \ B
  have hdisj : Disjoint H₁ H₂ := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [H₁, H₂, Finset.mem_sdiff, Finset.mem_image] at hw1 hw2
    obtain ⟨⟨q₁, hq₁, rfl⟩, hwB⟩ := hw1
    obtain ⟨⟨q₂, hq₂, hqeq⟩, _⟩ := hw2
    have hv1 := (aaStage_rec_sources B byz G P x k r t₁' u₁ q₁ hwB).2.2.2 j (h1_all q₁ hq₁)
    have hv2 := (aaStage_rec_sources B byz G P x k r t₂' u₂ q₂ (hqeq ▸ hwB)).2.2.2 (j + 1)
      (h2_all q₂ hq₂)
    rw [hqeq] at hv2
    rcases le_total t₁' t₂' with hle | hle
    · have hv1' := (aaStage_rec_mono B byz G P x k r hle ((P u₁).symm q₁)).2.2.2.2.2.2.1 j hv1
      rw [hv2] at hv1'; simp at hv1'
    · have hv2' := (aaStage_rec_mono B byz G P x k r hle ((P u₁).symm q₁)).2.2.2.2.2.2.1 (j + 1) hv2
      rw [hv1] at hv2'; simp at hv2'
  have hH1_card : n - f - B.card ≤ H₁.card := by
    have h1 : (acc₁.image (P u₁).symm).card ≤ H₁.card + B.card := by
      have hsub : acc₁.image (P u₁).symm ⊆ H₁ ∪ B := fun w hw => by
        by_cases hwB : w ∈ B
        · exact Finset.mem_union_right _ hwB
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwB⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ (P u₁).symm.injective] at h1
    omega
  have hH2_card : n - f - B.card ≤ H₂.card := by
    have h2 : (acc₂.image (P u₂).symm).card ≤ H₂.card + B.card := by
      have hsub : acc₂.image (P u₂).symm ⊆ H₂ ∪ B := fun w hw => by
        by_cases hwB : w ∈ B
        · exact Finset.mem_union_right _ hwB
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwB⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ (P u₂).symm.injective] at h2
    omega
  have hunion_le : (H₁ ∪ H₂).card ≤ Bᶜ.card := by
    refine Finset.card_le_card fun w hw => ?_
    simp only [Finset.mem_union, H₁, H₂, Finset.mem_sdiff, Finset.mem_compl] at hw ⊢
    rcases hw with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_compl, Fintype.card_fin] at hunion_le
  have : B.card ≤ n := (Finset.card_le_univ B).trans (by simp)
  omega

/-! #### Stage Liveness (Termination in `4 * T` Rounds per Stage) -/

private lemma aaStage_liveness_step {T : ℕ} (hB : B.card ≤ f) (hnf : 3 * f + 1 ≤ n)
    (hG : SatisfiesDynaDegree G B T (n - 1)) (k : Fin (anonApproxM ε)) (r : Fin (anonApproxS ε))
    (t₀ j : ℕ) (hj : j + 1 ≤ 2 ^ anonApproxS ε)
    (hready : ∀ u ∉ B, ∃ g, (g = j ∨ g = j + 1) ∧
      anonStageInput (aaSt (f := f) (ε := ε) B byz G P x t₀ u) k r.1 = some g) :
    ∀ u ∉ B, ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + 4 * T) u).stages k r).stageOut.isSome := by
  classical
  have hT : 1 ≤ T := hG.T_pos
  have hBc_card : 2 * f + 1 ≤ Bᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have : B.card ≤ n := (Finset.card_le_univ B).trans (by simp)
    omega
  -- Helper: any honest sender `w ∉ B` delivers to honest `u ∉ B` in any `T`-round window.
  have hdeliv_win : ∀ a, ∀ u ∉ B, ∀ w ∉ B,
      ∃ r', a ≤ r' ∧ r' < a + T ∧ (w = u ∨ G.adj r' w u) := by
    intro a u hu w _
    by_cases hwu : w = u
    · exact ⟨a, le_rfl, by omega, Or.inl hwu⟩
    · obtain ⟨r', hr1, hr2, hadj⟩ := exists_round_adj_of_dynaDegree_pred hG a hu hwu
      exact ⟨r', hr1, hr2, Or.inr hadj⟩
  have hcard_img : ∀ (u : Fin n) (W : Finset (Fin n)) (Q : Fin n → Prop) [DecidablePred Q],
      (∀ w ∈ W, Q (P u w)) → W.card ≤ (Finset.univ.filter Q).card := by
    intro u W Q _ hW
    have hle := Finset.card_le_card (s := W.image (P u)) (t := Finset.univ.filter Q) fun q hq => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW w hw⟩
    rwa [Finset.card_image_of_injective _ (P u).injective] at hle
  -- Step 1: By pigeonhole on `{j, j + 1}`, some `g* ∈ {j, j + 1}` has `≥ f + 1` honest senders.
  let S0 := Bᶜ.filter fun w =>
    anonStageInput (aaSt (f := f) (ε := ε) B byz G P x t₀ w) k r.1 = some j
  let S1 := Bᶜ.filter fun w =>
    anonStageInput (aaSt (f := f) (ε := ε) B byz G P x t₀ w) k r.1 = some (j + 1)
  have hcover : Bᶜ ⊆ S0 ∪ S1 := fun w hw => by
    obtain ⟨g, hg, hgin⟩ := hready w (Finset.mem_compl.mp hw)
    rcases hg with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hgin⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hgin⟩)
  have hcard_sum : Bᶜ.card ≤ S0.card + S1.card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hpig : ∃ gStar : ℕ, gStar ≤ 2 ^ anonApproxS ε ∧
      f + 1 ≤ (Bᶜ.filter fun w =>
        anonStageInput (aaSt (f := f) (ε := ε) B byz G P x t₀ w) k r.1 = some gStar).card := by
    by_cases h0 : f + 1 ≤ S0.card
    · exact ⟨j, by omega, h0⟩
    · exact ⟨j + 1, hj, by change f + 1 ≤ S1.card; omega⟩
  obtain ⟨gStar, hgStar_le, hgStar_cnt⟩ := hpig
  -- By round `t₀ + T`, every honest `u` has `mySup gStar = true`.
  have hsup_all : ∀ u ∉ B,
      ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + T) u).stages k r).mySup gStar = true := by
    intro u hu
    let W := Bᶜ.filter fun w =>
      anonStageInput (aaSt (f := f) (ε := ε) B byz G P x t₀ w) k r.1 = some gStar
    have hcard_ge : f + 1 ≤ (Finset.univ.filter fun q =>
        ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + T) u).stages k r).recInit q =
          some gStar).card := by
      refine hgStar_cnt.trans (hcard_img u W _ fun w hw => ?_)
      simp only [W, Finset.mem_filter, Finset.mem_compl] at hw
      obtain ⟨r', hr1, hr2, hdel⟩ := hdeliv_win t₀ u hu w hw.1
      have hrec_r' : ((aaSt (f := f) (ε := ε) B byz G P x (r' + 1) u).stages k r).recInit (P u w) =
          some gStar := by
        rw [aaStage_step]; simp only [anonStageUpdate]
        cases hprev : ((aaSt (f := f) (ε := ε) B byz G P x r' u).stages k r).recInit (P u w) with
        | some g0 =>
          have hsrc := (aaStage_rec_sources B byz G P x k r r' u (P u w) (by simpa using hw.1)).1
            g0 hprev
          rw [Equiv.symm_apply_apply, aaStageInput_mono B byz G P x k r.1 hr1 w hw.2] at hsrc
          exact hsrc.symm
        | none =>
          rw [aaInbox_honest_delivered B byz G P x r' hw.1 hdel]
          exact aaStageInput_mono B byz G P x k r.1 hr1 w hw.2
      exact (aaStage_rec_mono B byz G P x k r (by omega : r' + 1 ≤ t₀ + T) u).1 _ _ hrec_r'
    have ht1 : t₀ + T = (t₀ + T - 1) + 1 := by omega
    rw [ht1] at hcard_ge ⊢; rw [aaStage_step] at hcard_ge ⊢
    simp only [anonStageUpdate, Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hcard_ge
  have hconf_all : ∀ u ∉ B,
      ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + 2 * T) u).stages k r).myConf gStar = true := by
    intro u hu
    have hcard_ge : n - f ≤ (Finset.univ.filter fun q =>
        ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + 2 * T) u).stages k r).recSup q gStar =
          true).card := by
      have hBc_ge : n - f ≤ Bᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
      refine hBc_ge.trans (hcard_img u Bᶜ _ fun w hw => ?_)
      have hwB := Finset.mem_compl.mp hw
      obtain ⟨r', hr1, hr2, hdel⟩ := hdeliv_win (t₀ + T) u hu w hwB
      have hrec_r' : ((aaSt (f := f) (ε := ε) B byz G P x (r' + 1) u).stages k r).recSup (P u w)
          gStar = true := by
        rw [aaStage_step]; simp only [anonStageUpdate, Bool.or_eq_true]; right
        rw [aaInbox_honest_delivered B byz G P x r' hwB hdel]
        exact (aaStage_rec_mono B byz G P x k r hr1 w).2.2.2.2.1 gStar (hsup_all w hwB)
      exact (aaStage_rec_mono B byz G P x k r (by omega : r' + 1 ≤ t₀ + 2 * T) u).2.1 _ _ hrec_r'
    have ht2 : t₀ + 2 * T = (t₀ + 2 * T - 1) + 1 := by omega
    rw [ht2] at hcard_ge ⊢; rw [aaStage_step] at hcard_ge ⊢
    simp only [anonStageUpdate, Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hcard_ge
  have hvote_all : ∀ u ∉ B,
      ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + 3 * T) u).stages k r).myVote.isSome := by
    intro u hu
    have hcard_ge : n - f ≤ (Finset.univ.filter fun q =>
        ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + 3 * T) u).stages k r).recConf q gStar =
          true).card := by
      have hBc_ge : n - f ≤ Bᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
      refine hBc_ge.trans (hcard_img u Bᶜ _ fun w hw => ?_)
      have hwB := Finset.mem_compl.mp hw
      obtain ⟨r', hr1, hr2, hdel⟩ := hdeliv_win (t₀ + 2 * T) u hu w hwB
      have hrec_r' : ((aaSt (f := f) (ε := ε) B byz G P x (r' + 1) u).stages k r).recConf (P u w)
          gStar = true := by
        rw [aaStage_step]; simp only [anonStageUpdate, Bool.or_eq_true]; right
        rw [aaInbox_honest_delivered B byz G P x r' hwB hdel]
        exact (aaStage_rec_mono B byz G P x k r hr1 w).2.2.2.2.2.1 gStar (hconf_all w hwB)
      exact (aaStage_rec_mono B byz G P x k r (by omega : r' + 1 ≤ t₀ + 3 * T) u).2.2.1 _ _ hrec_r'
    have ht3 : t₀ + 3 * T = (t₀ + 3 * T - 1) + 1 := by omega
    rw [ht3] at hcard_ge ⊢; rw [aaStage_step] at hcard_ge ⊢
    simp only [anonStageUpdate] at hcard_ge ⊢
    cases hprev : ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + 3 * T - 1) u).stages k r).myVote with
    | some g => simp
    | none =>
      rw [Option.isSome_iff_ne_none]; intro hnone
      have hall_false := List.find?_eq_none.mp hnone gStar (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq] at hall_false; exact hall_false hcard_ge
  -- Any honest vote `myVote = some g` at round `t` implies `≥ f + 1` honest nodes have `myConf g`.
  have hvote_conf_honest : ∀ t, ∀ w ∉ B, ∀ g,
      ((aaSt (f := f) (ε := ε) B byz G P x t w).stages k r).myVote = some g →
      f + 1 ≤ (Bᶜ.filter fun z =>
        ((aaSt (f := f) (ε := ε) B byz G P x t z).stages k r).myConf g = true).card := by
    intro t
    induction t with
    | zero => intro w _ g h; rw [aaSt_zero] at h; simp [anonStageInit] at h
    | succ t ih =>
      intro w hw g hg
      cases h0 : ((aaSt (f := f) (ε := ε) B byz G P x t w).stages k r).myVote with
      | some g0 =>
        have heq : g0 = g := Option.some.inj (by
          rw [← (aaStage_rec_mono B byz G P x k r (Nat.le_succ t) w).2.2.2.2.2.2.1 g0 h0, hg])
        subst heq
        refine (ih w hw g0 h0).trans (Finset.card_le_card fun z hz => ?_)
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, (aaStage_rec_mono B byz G P x k r (Nat.le_succ t) z).2.2.2.2.2.1 g0 hz.2⟩
      | none =>
        have hstep := aaStage_step (f := f) B byz G P x k r t w
        rw [hstep] at hg
        simp only [anonStageUpdate, h0] at hg
        have hpred := List.find?_some hg
        rw [decide_eq_true_eq] at hpred
        set Q := Finset.univ.filter fun q =>
          ((aaSt (f := f) (ε := ε) B byz G P x (t + 1) w).stages k r).recConf q g = true
        have hQcard : n - f ≤ Q.card := by
          simpa only [Q, hstep, anonStageUpdate] using hpred
        have hsub : Q.image (P w).symm \ B ⊆ Bᶜ.filter fun z =>
            ((aaSt (f := f) (ε := ε) B byz G P x (t + 1) z).stages k r).myConf g = true := by
          intro z hz
          simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
            Finset.mem_compl] at hz ⊢
          obtain ⟨⟨q, hqQ, rfl⟩, hzB⟩ := hz
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hqQ
          exact ⟨hzB, (aaStage_rec_sources B byz G P x k r (t + 1) w q hzB).2.2.1 g hqQ⟩
        have hcard_sdiff : n - f - B.card ≤ (Q.image (P w).symm \ B).card := by
          have hle1 : (Q.image (P w).symm).card ≤ (Q.image (P w).symm \ B).card + B.card := by
            refine (Finset.card_le_card fun z hz => ?_).trans (Finset.card_union_le _ _)
            by_cases hzB : z ∈ B
            · exact Finset.mem_union_right _ hzB
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzB⟩)
          rw [Finset.card_image_of_injective _ (P w).symm.injective] at hle1; omega
        exact (by omega : f + 1 ≤ n - f - B.card).trans
          (hcard_sdiff.trans (Finset.card_le_card hsub))
  -- Step 4: By round `t₀ + 4 * T`, every honest `u` accepts all `|Bᶜ| ≥ n - f` honest votes.
  intro u hu
  have hacc_card : n - f ≤ (anonAcceptedPorts f
      ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + 4 * T) u).stages k r).recVote
      ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + 4 * T) u).stages k r).recConf).card := by
    have hBc_ge : n - f ≤ Bᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
    refine hBc_ge.trans ?_
    have hsub : Bᶜ.image (P u) ⊆ anonAcceptedPorts f
        ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + 4 * T) u).stages k r).recVote
        ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + 4 * T) u).stages k r).recConf := by
      intro q hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      have hwB := Finset.mem_compl.mp hw
      obtain ⟨gw, hgw⟩ := Option.isSome_iff_exists.mp (hvote_all w hwB)
      obtain ⟨r', hr1, hr2, hdel⟩ := hdeliv_win (t₀ + 3 * T) u hu w hwB
      have hrv_r' : ((aaSt (f := f) (ε := ε) B byz G P x (r' + 1) u).stages k r).recVote (P u w) =
          some gw := by
        rw [aaStage_step]; simp only [anonStageUpdate]
        cases hprev : ((aaSt (f := f) (ε := ε) B byz G P x r' u).stages k r).recVote (P u w) with
        | some g0 =>
          have hsrc := (aaStage_rec_sources B byz G P x k r r' u (P u w) (by simpa using hwB)).2.2.2
            g0 hprev
          rw [Equiv.symm_apply_apply,
            (aaStage_rec_mono B byz G P x k r hr1 w).2.2.2.2.2.2.1 gw hgw] at hsrc
          exact hsrc.symm
        | none =>
          rw [aaInbox_honest_delivered B byz G P x r' hwB hdel]
          exact (aaStage_rec_mono B byz G P x k r hr1 w).2.2.2.2.2.2.1 gw hgw
      have hrv_end :=
        (aaStage_rec_mono B byz G P x k r (by omega : r' + 1 ≤ t₀ + 4 * T) u).2.2.2.1 _ _ hrv_r'
      set Z := Bᶜ.filter fun z =>
        ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + 3 * T) z).stages k r).myConf gw = true
      have hrc_cnt : f + 1 ≤ (Finset.univ.filter fun p =>
          ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + 4 * T) u).stages k r).recConf p gw =
            true).card := by
        refine (hvote_conf_honest (t₀ + 3 * T) w hwB gw hgw).trans (hcard_img u Z _ fun z hz => ?_)
        simp only [Z, Finset.mem_filter, Finset.mem_compl] at hz
        obtain ⟨r'', hr1', hr2', hdel'⟩ := hdeliv_win (t₀ + 3 * T) u hu z hz.1
        have hrc_r'' : ((aaSt (f := f) (ε := ε) B byz G P x (r'' + 1) u).stages k r).recConf (P u z)
            gw = true := by
          rw [aaStage_step]; simp only [anonStageUpdate, Bool.or_eq_true]; right
          rw [aaInbox_honest_delivered B byz G P x r'' hz.1 hdel']
          exact (aaStage_rec_mono B byz G P x k r hr1' z).2.2.2.2.2.1 gw hz.2
        exact (aaStage_rec_mono B byz G P x k r (by omega : r'' + 1 ≤ t₀ + 4 * T) u).2.2.1 _ _
          hrc_r''
      simp only [anonAcceptedPorts, Finset.mem_filter, Finset.mem_univ, true_and, hrv_end,
        decide_eq_true_eq]
      exact hrc_cnt
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (P u).injective] at hle
  have ht4 : t₀ + 4 * T = (t₀ + 4 * T - 1) + 1 := by omega
  rw [ht4] at hacc_card ⊢
  rw [aaStage_step] at hacc_card ⊢
  simp only [anonStageUpdate] at hacc_card ⊢
  cases hprev : ((aaSt (f := f) (ε := ε) B byz G P x (t₀ + 4 * T - 1) u).stages k r).stageOut with
  | some y => simp
  | none =>
    split_ifs with hcond
    · simp
    · exfalso
      exact hcond ⟨hacc_card, Finset.card_pos.mp (by omega)⟩

/-! #### Multi-Stage Induction over `r = 0 .. s` -/

private lemma aaStages_inductive (hB : B.card ≤ f) (hnf : 3 * f + 1 ≤ n)
    (k : Fin (anonApproxM ε)) (r : ℕ) (hr : r ≤ anonApproxS ε) :
    (∃ j : ℕ, j + 1 ≤ 2 ^ r ∧ ∀ t, ∀ u ∉ B, ∀ g,
      anonStageInput (aaSt (f := f) (ε := ε) B byz G P x t u) k r = some g →
      g = j ∨ g = j + 1) ∧
    ((∀ u ∉ B, x u < ((k.1 + 1 : ℕ) : ℝ) / (anonApproxM ε : ℝ)) →
      ∀ t, ∀ u ∉ B, ∀ g,
        anonStageInput (aaSt (f := f) (ε := ε) B byz G P x t u) k r = some g → g = 0) ∧
    ((∀ u ∉ B, ((k.1 + 1 : ℕ) : ℝ) / (anonApproxM ε : ℝ) ≤ x u) →
      ∀ t, ∀ u ∉ B, ∀ g,
        anonStageInput (aaSt (f := f) (ε := ε) B byz G P x t u) k r = some g → g = 2 ^ r) := by
  induction r with
  | zero =>
    refine ⟨⟨0, by norm_num, fun t u _ g hg => ?_⟩, ?_, ?_⟩
    · simp only [anonStageInput, aaSt_initReal] at hg
      obtain rfl := Option.some.inj hg
      split_ifs <;> simp
    · intro hlt t u hu g hg
      simp only [anonStageInput, aaSt_initReal] at hg
      have hnot : ¬ ((k.1 + 1 : ℕ) : ℝ) / (anonApproxM ε : ℝ) ≤ x u := not_le.mpr (hlt u hu)
      simp only [hnot, ↓reduceIte] at hg
      exact (Option.some.inj hg).symm
    · intro hge t u hu g hg
      simp only [anonStageInput, aaSt_initReal] at hg
      simp only [hge u hu, ↓reduceIte] at hg
      exact (Option.some.inj hg).symm
  | succ r ih =>
    obtain ⟨⟨j, hj, h2v⟩, hunan0, hunan1⟩ := ih (Nat.le_of_succ_le hr)
    have hr_lt : r < anonApproxS ε := by omega
    have hsafe := aaStage_safety_step B byz G P x hB hnf k ⟨r, hr_lt⟩ {g | g = j ∨ g = j + 1} h2v
    refine ⟨?_, ?_, ?_⟩
    · -- Either no honest node ever gets `2 * j`, or no honest node ever gets `2 * j + 2`.
      by_cases hex : ∃ t, ∃ u ∉ B,
          ((aaSt (f := f) (ε := ε) B byz G P x t u).stages k ⟨r, hr_lt⟩).stageOut = some (2 * j)
      · refine ⟨2 * j, by rw [pow_succ']; omega, fun t u hu g hg => ?_⟩
        simp only [anonStageInput, hr_lt, ↓reduceDIte] at hg
        obtain ⟨lo, hi, hlo, hhi, hle, rfl⟩ := hsafe.2.2.1 t u hu g hg
        have hno2 : lo + hi ≠ 2 * j + 2 := by
          intro heq
          obtain ⟨t₁, u₁, hu₁, h1⟩ := hex
          exact hsafe.2.2.2 j (fun _ h => h) ⟨t₁, t, u₁, hu₁, u, hu, h1, heq ▸ hg⟩
        rcases hlo with rfl | rfl <;> rcases hhi with rfl | rfl <;> omega
      · push Not at hex
        refine ⟨2 * j + 1, by rw [pow_succ']; omega, fun t u hu g hg => ?_⟩
        simp only [anonStageInput, hr_lt, ↓reduceDIte] at hg
        obtain ⟨lo, hi, hlo, hhi, hle, rfl⟩ := hsafe.2.2.1 t u hu g hg
        have hno0 : lo + hi ≠ 2 * j := fun heq => hex t u hu (heq ▸ hg)
        rcases hlo with rfl | rfl <;> rcases hhi with rfl | rfl <;> omega
    · intro hlt t u hu g hg
      have hsafe0 := aaStage_safety_step B byz G P x hB hnf k ⟨r, hr_lt⟩ {0} (hunan0 hlt)
      simp only [anonStageInput, hr_lt, ↓reduceDIte] at hg
      obtain ⟨lo, hi, hlo, hhi, _, rfl⟩ := hsafe0.2.2.1 t u hu g hg
      simp only [Set.mem_singleton_iff] at hlo hhi
      omega
    · intro hge t u hu g hg
      have hsafe1 := aaStage_safety_step B byz G P x hB hnf k ⟨r, hr_lt⟩ {2 ^ r} (hunan1 hge)
      simp only [anonStageInput, hr_lt, ↓reduceDIte] at hg
      obtain ⟨lo, hi, hlo, hhi, _, rfl⟩ := hsafe1.2.2.1 t u hu g hg
      simp only [Set.mem_singleton_iff] at hlo hhi
      rw [pow_succ']; omega

private lemma aaStages_live {T : ℕ} (hB : B.card ≤ f) (hnf : 3 * f + 1 ≤ n)
    (hG : SatisfiesDynaDegree G B T (n - 1)) (k : Fin (anonApproxM ε)) (r : ℕ)
    (hr : r ≤ anonApproxS ε) :
    ∀ u ∉ B, (anonStageInput (aaSt (f := f) (ε := ε) B byz G P x (4 * r * T) u) k r).isSome := by
  induction r with
  | zero => intro u _; simp [anonStageInput]
  | succ r ih =>
    have hr_lt : r < anonApproxS ε := by omega
    obtain ⟨⟨j, hj, h2v⟩, _, _⟩ := aaStages_inductive B byz G P x hB hnf k r (Nat.le_of_succ_le hr)
    have hj_le : j + 1 ≤ 2 ^ anonApproxS ε :=
      hj.trans (Nat.pow_le_pow_right (by omega) (Nat.le_of_succ_le hr))
    have hready : ∀ u ∉ B, ∃ g, (g = j ∨ g = j + 1) ∧
        anonStageInput (aaSt (f := f) (ε := ε) B byz G P x (4 * r * T) u) k r = some g := by
      intro u hu
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (ih (Nat.le_of_succ_le hr) u hu)
      exact ⟨g, h2v _ u hu g hg, hg⟩
    have hstep := aaStage_liveness_step B byz G P x hB hnf hG k ⟨r, hr_lt⟩ (4 * r * T) j hj_le
      hready
    intro u hu
    have htime : 4 * (r + 1) * T = 4 * r * T + 4 * T := by ring
    rw [htime]
    simp only [anonStageInput, hr_lt, ↓reduceDIte]
    exact hstep u hu

/-! #### Termination, Validity, and `ε`-Agreement of `anonApproxProtocol` -/

private lemma aaDecided_spec {t : ℕ} {u : Fin n} {d : ℝ}
    (hd : (aaSt (f := f) (ε := ε) B byz G P x t u).decided = some d) :
    ∃ t' ≤ t,
      let st' := aaSt (f := f) (ε := ε) B byz G P x t' u
      let realPorts := Finset.univ.filter fun q => (st'.recReal q).isSome
      n - f ≤ realPorts.card ∧
      (∀ k : Fin (anonApproxM ε), (anonStageInput st' k (anonApproxS ε)).isSome) ∧
      let mVal := multisetMidTrim f (realPorts.val.map fun q => (st'.recReal q).getD 0)
      let zVal : ℝ :=
        ((∑ k : Fin (anonApproxM ε),
          (((anonStageInput st' k (anonApproxS ε)).getD 0 : ℕ) : ℝ)) /
          (2 : ℝ) ^ anonApproxS ε) / (anonApproxM ε : ℝ)
      d = min (max mVal zVal) (zVal + 1 / (anonApproxM ε : ℝ)) := by
  induction t with
  | zero => rw [aaSt_zero] at hd; simp at hd
  | succ t ih =>
    cases h0 : (aaSt (f := f) (ε := ε) B byz G P x t u).decided with
    | some d0 =>
      have hmono := (anonApproxSync n f ε P).byzState_output_mono B byz G P x (Nat.le_succ t) u d0
        (by rw [aaSync_output]; exact h0)
      rw [aaSync_output] at hmono
      change (aaSt (f := f) (ε := ε) B byz G P x (t + 1) u).decided = some d0 at hmono
      rw [hd] at hmono
      obtain rfl := Option.some.inj hmono
      obtain ⟨t', ht', rest⟩ := ih h0
      exact ⟨t', by omega, rest⟩
    | none =>
      rw [aaSt_succ] at hd
      simp only [anonApproxUpdate, h0] at hd
      split_ifs at hd with hcond
      · refine ⟨t + 1, le_rfl, ?_⟩
        dsimp only
        rw [aaSt_succ]
        exact ⟨hcond.1, hcond.2, (Option.some.inj hd).symm⟩

/-- **Termination of `anonApproxProtocol`**: under literal `(T, n - 1)`-dynaDegree and
`n ≥ 3f + 1`, every fault-free node outputs by round `(4 * s + 1) * T`. -/
theorem anonApprox_termination {T : ℕ} (hB : B.card ≤ f) (hnf : 3 * f + 1 ≤ n)
    (hG : SatisfiesDynaDegree G B T (n - 1)) (u : Fin n) (hu : u ∉ B) :
    ∃ v, (anonApproxSync n f ε P).output
      ((anonApproxSync n f ε P).byzState B byz G P x ((4 * anonApproxS ε + 1) * T) u) = some v := by
  have hT : 1 ≤ T := hG.T_pos
  have hSpos : 1 ≤ anonApproxS ε := one_le_anonApproxM ε
  set tEnd := (4 * anonApproxS ε + 1) * T
  have htEnd_ge_T : T ≤ tEnd := Nat.le_mul_of_pos_left T (by omega)
  have htEnd_ge_4sT : 4 * anonApproxS ε * T ≤ tEnd := by
    have : tEnd = 4 * anonApproxS ε * T + T := by ring
    omega
  have hreal_all : ∀ w ∉ B,
      ((aaSt (f := f) (ε := ε) B byz G P x tEnd u).recReal (P u w)).isSome := by
    intro w hwB
    have hdel : ∃ r', 0 ≤ r' ∧ r' < T ∧ (w = u ∨ G.adj r' w u) := by
      by_cases hwu : w = u
      · exact ⟨0, le_rfl, by omega, Or.inl hwu⟩
      · obtain ⟨r', hr1, hr2, hadj⟩ := exists_round_adj_of_dynaDegree_pred hG 0 hu hwu
        exact ⟨r', hr1, by omega, Or.inr hadj⟩
    obtain ⟨r', _, hr2, hdel'⟩ := hdel
    have hr1_some : ((aaSt (f := f) (ε := ε) B byz G P x (r' + 1) u).recReal (P u w)).isSome := by
      rw [aaSt_succ]; simp only [anonApproxUpdate]
      cases hprev : (aaSt (f := f) (ε := ε) B byz G P x r' u).recReal (P u w) with
      | some v => simp
      | none => rw [aaInbox_honest_delivered B byz G P x r' hwB hdel']; simp
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hr1_some
    exact Option.isSome_iff_exists.mpr
      ⟨v, aaRecReal_mono B byz G P x (by omega : r' + 1 ≤ tEnd) u (P u w) hv⟩
  have hreal_card : n - f ≤ (Finset.univ.filter fun q =>
      ((aaSt (f := f) (ε := ε) B byz G P x tEnd u).recReal q).isSome).card := by
    have hsub : Bᶜ.image (P u) ⊆ Finset.univ.filter fun q =>
        ((aaSt (f := f) (ε := ε) B byz G P x tEnd u).recReal q).isSome := fun q hq => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreal_all w (Finset.mem_compl.mp hw)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (P u).injective, Finset.card_compl,
      Fintype.card_fin] at hle
    omega
  have hstages_all : ∀ k : Fin (anonApproxM ε),
      (anonStageInput (aaSt (f := f) (ε := ε) B byz G P x tEnd u) k (anonApproxS ε)).isSome := by
    intro k
    have hlive := aaStages_live B byz G P x hB hnf hG k (anonApproxS ε) le_rfl u hu
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hlive
    exact Option.isSome_iff_exists.mpr
      ⟨g, aaStageInput_mono B byz G P x k (anonApproxS ε) htEnd_ge_4sT u hg⟩
  have htEnd_pos : tEnd = (tEnd - 1) + 1 := by omega
  rw [aaSync_output]
  change ∃ v, (aaSt (f := f) (ε := ε) B byz G P x tEnd u).decided = some v
  suffices h : (aaSt (f := f) (ε := ε) B byz G P x tEnd u).decided.isSome by
    exact Option.isSome_iff_exists.mp h
  rw [htEnd_pos] at hreal_card hstages_all ⊢
  rw [aaSt_succ] at hreal_card hstages_all ⊢
  simp only [anonApproxUpdate] at hreal_card hstages_all ⊢
  cases hprev : (aaSt (f := f) (ε := ε) B byz G P x (tEnd - 1) u).decided with
  | some d => simp
  | none =>
    split_ifs with hcond
    · simp
    · exfalso
      exact hcond ⟨hreal_card, hstages_all⟩

/-- **Validity of `anonApproxProtocol`**: every fault-free output lies in the exact convex hull
`[lo, hi]` of the fault-free initial inputs (on `[0, 1]`). -/
theorem anonApprox_validity (hB : B.card ≤ f) (hnf : 3 * f + 1 ≤ n)
    {lo hi : ℝ} (hx01 : ∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1)
    (hx : ∀ k ∉ B, x k ∈ Set.Icc lo hi)
    {u : Fin n} (hu : u ∉ B) {t : ℕ} {d : ℝ}
    (hd : (anonApproxSync n f ε P).output
      ((anonApproxSync n f ε P).byzState B byz G P x t u) = some d) :
    d ∈ Set.Icc lo hi := by
  classical
  have hMpos : (0 : ℝ) < (anonApproxM ε : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_anonApproxM ε))
  have h2spos : (0 : ℝ) < (2 : ℝ) ^ anonApproxS ε := by positivity
  rw [aaSync_output] at hd
  change (aaSt (f := f) (ε := ε) B byz G P x t u).decided = some d at hd
  obtain ⟨t', _, hreal_card, hstages, hd_eq⟩ := aaDecided_spec B byz G P x hd
  set st' := aaSt (f := f) (ε := ε) B byz G P x t' u
  set realPorts := Finset.univ.filter fun q => (st'.recReal q).isSome
  set mVal := multisetMidTrim f (realPorts.val.map fun q => (st'.recReal q).getD 0)
  set zVal : ℝ :=
    ((∑ k : Fin (anonApproxM ε),
      (((anonStageInput st' k (anonApproxS ε)).getD 0 : ℕ) : ℝ)) /
      (2 : ℝ) ^ anonApproxS ε) / (anonApproxM ε : ℝ)
  -- `L₀ = min_{w ∉ B} x w`, `R₀ = max_{w ∉ B} x w` satisfy `lo ≤ L₀ ≤ R₀ ≤ hi`, `0 ≤ L₀ ≤ R₀ ≤ 1`.
  have hBc_ne : Bᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl, Fintype.card_fin]
    have : B.card ≤ n := (Finset.card_le_univ B).trans (by simp); omega)
  set valsH := Bᶜ.image x
  have hvalsH_ne : valsH.Nonempty := hBc_ne.image x
  set L₀ := valsH.min' hvalsH_ne
  set R₀ := valsH.max' hvalsH_ne
  have hL₀_ge : lo ≤ L₀ ∧ 0 ≤ L₀ := by
    obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp (Finset.min'_mem valsH hvalsH_ne)
    dsimp only [L₀]; rw [← hwx]
    exact ⟨(hx w (Finset.mem_compl.mp hw)).1, (hx01 w (Finset.mem_compl.mp hw)).1⟩
  have hR₀_le : R₀ ≤ hi ∧ R₀ ≤ 1 := by
    obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp (Finset.max'_mem valsH hvalsH_ne)
    dsimp only [R₀]; rw [← hwx]
    exact ⟨(hx w (Finset.mem_compl.mp hw)).2, (hx01 w (Finset.mem_compl.mp hw)).2⟩
  have hL₀_le_x : ∀ w ∉ B, L₀ ≤ x w := fun w hw =>
    Finset.min'_le valsH (x w) (Finset.mem_image.mpr ⟨w, Finset.mem_compl.mpr hw, rfl⟩)
  have hx_le_R₀ : ∀ w ∉ B, x w ≤ R₀ := fun w hw =>
    Finset.le_max' valsH (x w) (Finset.mem_image.mpr ⟨w, Finset.mem_compl.mpr hw, rfl⟩)
  have hL₀_le_R₀ : L₀ ≤ R₀ := Finset.min'_le valsH R₀ (Finset.max'_mem valsH hvalsH_ne)
  -- 1. Anchor `mVal ∈ [L₀, R₀]` via `multisetMidTrim_map_mem_Icc`.
  have hmVal_mem : mVal ∈ Set.Icc L₀ R₀ := by
    set S := realPorts.image (P u).symm
    set vals : Fin n → ℝ := fun w => (st'.recReal (P u w)).getD 0
    have hmap : S.val.map vals = realPorts.val.map (fun q => (st'.recReal q).getD 0) := by
      have h1 : S.val = realPorts.val.map (P u).symm := Finset.image_val_of_injOn
        (fun a _ b _ h => (P u).symm.injective h)
      rw [h1, Multiset.map_map]
      exact Multiset.map_congr rfl fun q _ => by simp [vals]
    rw [show mVal = multisetMidTrim f (S.val.map vals) by simp only [mVal, hmap]]
    refine multisetMidTrim_map_mem_Icc (F := B) (S := S) hB ?_ fun w hwS hwB => ?_
    · rw [Finset.card_image_of_injective _ (P u).symm.injective]; omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hwS
      simp only [realPorts, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq
      have hveq := aaRecReal_honest B byz G P x t' u q hv hwB
      have hval_eq : vals ((P u).symm q) = x ((P u).symm q) := by
        simp [vals, hv, hveq]
      rw [hval_eq]
      exact ⟨hL₀_le_x _ hwB, hx_le_R₀ _ hwB⟩
  -- 2. Upper bound `zVal ≤ R₀`.
  have hz_le_R₀ : zVal ≤ R₀ := by
    let Khi := Nat.floor ((anonApproxM ε : ℝ) * R₀)
    have hMR_nonneg : 0 ≤ (anonApproxM ε : ℝ) * R₀ := by
      have : 0 ≤ R₀ := hL₀_ge.2.trans hL₀_le_R₀
      positivity
    have hKhi_le : (Khi : ℝ) ≤ (anonApproxM ε : ℝ) * R₀ := Nat.floor_le hMR_nonneg
    have hterm_le : ∀ k : Fin (anonApproxM ε),
        (((anonStageInput st' k (anonApproxS ε)).getD 0 : ℕ) : ℝ) ≤
          if k.1 < Khi then (2 : ℝ) ^ anonApproxS ε else 0 := by
      intro k
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (hstages k)
      obtain ⟨⟨j, hj, h2v⟩, hunan0, _⟩ :=
        aaStages_inductive B byz G P x hB hnf k (anonApproxS ε) le_rfl
      rw [hg, Option.getD_some]
      by_cases hlt : k.1 < Khi
      · simp only [hlt, ↓reduceIte]
        have hg_le : g ≤ 2 ^ anonApproxS ε := by
          rcases h2v t' u hu g hg with rfl | rfl <;> omega
        exact_mod_cast hg_le
      · simp only [hlt, ↓reduceIte]
        have hgt : ∀ w ∉ B, x w < ((k.1 + 1 : ℕ) : ℝ) / (anonApproxM ε : ℝ) := by
          intro w hw
          have h1 : Khi < k.1 + 1 := by omega
          have h2 : (anonApproxM ε : ℝ) * R₀ < ((k.1 + 1 : ℕ) : ℝ) := by
            have hf := Nat.lt_floor_add_one ((anonApproxM ε : ℝ) * R₀)
            have hle : (Khi : ℝ) + 1 ≤ ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast h1
            linarith
          have h3 : R₀ < ((k.1 + 1 : ℕ) : ℝ) / (anonApproxM ε : ℝ) := by
            rw [lt_div_iff₀ hMpos]; linarith
          exact (hx_le_R₀ w hw).trans_lt h3
        have hg0 := hunan0 hgt t' u hu g hg
        simp [hg0]
    have hsum_le : (∑ k : Fin (anonApproxM ε),
        (((anonStageInput st' k (anonApproxS ε)).getD 0 : ℕ) : ℝ)) ≤
        (Khi : ℝ) * (2 : ℝ) ^ anonApproxS ε := by
      calc (∑ k : Fin (anonApproxM ε),
            (((anonStageInput st' k (anonApproxS ε)).getD 0 : ℕ) : ℝ))
          ≤ ∑ k : Fin (anonApproxM ε), (if k.1 < Khi then (2 : ℝ) ^ anonApproxS ε else 0) :=
            Finset.sum_le_sum fun k _ => hterm_le k
        _ = ((Finset.univ.filter fun k : Fin (anonApproxM ε) => k.1 < Khi).card : ℝ) *
              (2 : ℝ) ^ anonApproxS ε := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Khi : ℝ) * (2 : ℝ) ^ anonApproxS ε := by
            refine mul_le_mul_of_nonneg_right ?_ h2spos.le
            have hcard_le : (Finset.univ.filter fun k : Fin (anonApproxM ε) => k.1 < Khi).card ≤
                Khi := by
              let fEmb : Fin (min Khi (anonApproxM ε)) ↪ Fin (anonApproxM ε) :=
                ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by
                  have hv := congrArg (Fin.val : Fin (anonApproxM ε) → ℕ) h
                  exact hv)⟩
              have hsub : (Finset.univ.filter fun k : Fin (anonApproxM ε) => k.1 < Khi) ⊆
                  (Finset.univ : Finset (Fin (min Khi (anonApproxM ε)))).map fEmb := by
                intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                exact Finset.mem_map.mpr ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
              omega
            exact_mod_cast hcard_le
    dsimp only [zVal]
    rw [div_le_iff₀ hMpos, div_le_iff₀ h2spos]
    calc _ ≤ (Khi : ℝ) * (2 : ℝ) ^ anonApproxS ε := hsum_le
      _ ≤ ((anonApproxM ε : ℝ) * R₀) * (2 : ℝ) ^ anonApproxS ε :=
          mul_le_mul_of_nonneg_right hKhi_le h2spos.le
      _ = R₀ * (anonApproxM ε : ℝ) * (2 : ℝ) ^ anonApproxS ε := by ring
  -- 3. Lower bound `L₀ ≤ zVal + 1 / M`.
  have hL₀_le_z : L₀ ≤ zVal + 1 / (anonApproxM ε : ℝ) := by
    let Klo := Nat.floor ((anonApproxM ε : ℝ) * L₀)
    have hKlo_le_M : Klo ≤ anonApproxM ε := by
      have h1 : (anonApproxM ε : ℝ) * L₀ ≤ (anonApproxM ε : ℝ) := by
        nlinarith [hL₀_le_R₀, hR₀_le.2, hMpos]
      exact Nat.floor_le_of_le h1
    have hterm_ge : ∀ k : Fin (anonApproxM ε),
        (if k.1 < Klo then (2 : ℝ) ^ anonApproxS ε else 0) ≤
          (((anonStageInput st' k (anonApproxS ε)).getD 0 : ℕ) : ℝ) := by
      intro k
      split_ifs with hlt
      · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (hstages k)
        obtain ⟨_, _, hunan1⟩ := aaStages_inductive B byz G P x hB hnf k (anonApproxS ε) le_rfl
        have hge_all : ∀ w ∉ B, ((k.1 + 1 : ℕ) : ℝ) / (anonApproxM ε : ℝ) ≤ x w := by
          intro w hw
          have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (Klo : ℝ) := by
            exact_mod_cast (by omega : k.1 + 1 ≤ Klo)
          have hfl : (Klo : ℝ) ≤ (anonApproxM ε : ℝ) * L₀ :=
            Nat.floor_le (mul_nonneg hMpos.le hL₀_ge.2)
          have hdiv : ((k.1 + 1 : ℕ) : ℝ) / (anonApproxM ε : ℝ) ≤ L₀ := by
            rw [div_le_iff₀ hMpos]; linarith
          exact hdiv.trans (hL₀_le_x w hw)
        have hg_eq := hunan1 hge_all t' u hu g hg
        rw [hg, Option.getD_some, hg_eq]
        exact_mod_cast le_rfl
      · positivity
    have hcard_Klo : (Finset.univ.filter fun k : Fin (anonApproxM ε) => k.1 < Klo).card = Klo := by
      let fEmb : Fin Klo ↪ Fin (anonApproxM ε) :=
        ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by
          have hv := congrArg (Fin.val : Fin (anonApproxM ε) → ℕ) h
          exact hv)⟩
      have heq : (Finset.univ.filter fun k : Fin (anonApproxM ε) => k.1 < Klo) =
          (Finset.univ : Finset (Fin Klo)).map fEmb := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h => ⟨⟨k.1, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => by
          have : i.1 = k.1 := congrArg Fin.val hi; omega⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsum_ge : (Klo : ℝ) * (2 : ℝ) ^ anonApproxS ε ≤
        ∑ k : Fin (anonApproxM ε),
          (((anonStageInput st' k (anonApproxS ε)).getD 0 : ℕ) : ℝ) := by
      calc (Klo : ℝ) * (2 : ℝ) ^ anonApproxS ε
          = ((Finset.univ.filter fun k : Fin (anonApproxM ε) => k.1 < Klo).card : ℝ) *
              (2 : ℝ) ^ anonApproxS ε := by rw [hcard_Klo]
        _ = ∑ k : Fin (anonApproxM ε), (if k.1 < Klo then (2 : ℝ) ^ anonApproxS ε else 0) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun k _ => hterm_ge k
    have hz_ge : (Klo : ℝ) / (anonApproxM ε : ℝ) ≤ zVal := by
      dsimp only [zVal]
      rw [div_le_div_iff_of_pos_right hMpos, le_div_iff₀ h2spos]
      exact hsum_ge
    have hlt_fl : (anonApproxM ε : ℝ) * L₀ < (Klo : ℝ) + 1 := Nat.lt_floor_add_one _
    have hL_lt : L₀ < (Klo : ℝ) / (anonApproxM ε : ℝ) + 1 / (anonApproxM ε : ℝ) := by
      rw [← add_div, lt_div_iff₀ hMpos]; linarith
    linarith
  -- Combine clamping inequalities!
  rw [hd_eq]
  refine ⟨?_, ?_⟩
  · exact hL₀_ge.1.trans (le_min (hmVal_mem.1.trans (le_max_left _ _)) hL₀_le_z)
  · exact (min_le_left _ _).trans ((max_le hmVal_mem.2 hz_le_R₀).trans hR₀_le.1)

/-- **`ε`-Agreement of `anonApproxProtocol`**: any two fault-free outputs lie within `ε`. -/
theorem anonApprox_eps_agreement (hε : 0 < ε) (hB : B.card ≤ f) (hnf : 3 * f + 1 ≤ n)
    {u v : Fin n} (hu : u ∉ B) (hv : v ∉ B) {t₁ t₂ : ℕ} {d₁ d₂ : ℝ}
    (hd₁ : (anonApproxSync n f ε P).output
      ((anonApproxSync n f ε P).byzState B byz G P x t₁ u) = some d₁)
    (hd₂ : (anonApproxSync n f ε P).output
      ((anonApproxSync n f ε P).byzState B byz G P x t₂ v) = some d₂) :
    |d₁ - d₂| ≤ ε := by
  have hMpos : (0 : ℝ) < (anonApproxM ε : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_anonApproxM ε))
  have h2spos : (0 : ℝ) < (2 : ℝ) ^ anonApproxS ε := by positivity
  rw [aaSync_output] at hd₁ hd₂
  change (aaSt (f := f) (ε := ε) B byz G P x t₁ u).decided = some d₁ at hd₁
  change (aaSt (f := f) (ε := ε) B byz G P x t₂ v).decided = some d₂ at hd₂
  obtain ⟨t₁', _, _, hst₁, hd₁_eq⟩ := aaDecided_spec B byz G P x hd₁
  obtain ⟨t₂', _, _, hst₂, hd₂_eq⟩ := aaDecided_spec B byz G P x hd₂
  set st₁ := aaSt (f := f) (ε := ε) B byz G P x t₁' u
  set st₂ := aaSt (f := f) (ε := ε) B byz G P x t₂' v
  set z₁ : ℝ :=
    ((∑ k : Fin (anonApproxM ε),
      (((anonStageInput st₁ k (anonApproxS ε)).getD 0 : ℕ) : ℝ)) /
      (2 : ℝ) ^ anonApproxS ε) / (anonApproxM ε : ℝ)
  set z₂ : ℝ :=
    ((∑ k : Fin (anonApproxM ε),
      (((anonStageInput st₂ k (anonApproxS ε)).getD 0 : ℕ) : ℝ)) /
      (2 : ℝ) ^ anonApproxS ε) / (anonApproxM ε : ℝ)
  have hinv_nonneg : (0 : ℝ) ≤ 1 / (anonApproxM ε : ℝ) := by positivity
  have hclamp₁ : z₁ ≤ d₁ ∧ d₁ ≤ z₁ + 1 / (anonApproxM ε : ℝ) := by
    rw [hd₁_eq]
    exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  have hclamp₂ : z₂ ≤ d₂ ∧ d₂ ≤ z₂ + 1 / (anonApproxM ε : ℝ) := by
    rw [hd₂_eq]
    exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  have hz_diff : |z₁ - z₂| ≤ (2 : ℝ)⁻¹ ^ anonApproxS ε := by
    have hterm_diff : ∀ k : Fin (anonApproxM ε),
        |(((anonStageInput st₁ k (anonApproxS ε)).getD 0 : ℕ) : ℝ) -
          (((anonStageInput st₂ k (anonApproxS ε)).getD 0 : ℕ) : ℝ)| ≤ 1 := by
      intro k
      obtain ⟨g₁, hg₁⟩ := Option.isSome_iff_exists.mp (hst₁ k)
      obtain ⟨g₂, hg₂⟩ := Option.isSome_iff_exists.mp (hst₂ k)
      obtain ⟨⟨j, _, h2v⟩, _, _⟩ :=
        aaStages_inductive B byz G P x hB hnf k (anonApproxS ε) le_rfl
      rw [hg₁, hg₂, Option.getD_some, Option.getD_some]
      rcases h2v t₁' u hu g₁ hg₁ with rfl | rfl <;>
        rcases h2v t₂' v hv g₂ hg₂ with rfl | rfl <;>
        simp
    have hsum_diff :
        |∑ k : Fin (anonApproxM ε),
          ((((anonStageInput st₁ k (anonApproxS ε)).getD 0 : ℕ) : ℝ) -
            (((anonStageInput st₂ k (anonApproxS ε)).getD 0 : ℕ) : ℝ))| ≤
          (anonApproxM ε : ℝ) := by
      calc |∑ k : Fin (anonApproxM ε), _|
          ≤ ∑ k : Fin (anonApproxM ε),
              |(((anonStageInput st₁ k (anonApproxS ε)).getD 0 : ℕ) : ℝ) -
                (((anonStageInput st₂ k (anonApproxS ε)).getD 0 : ℕ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin (anonApproxM ε), (1 : ℝ) := Finset.sum_le_sum fun k _ => hterm_diff k
        _ = (anonApproxM ε : ℝ) := by simp
    have hrewrite : z₁ - z₂ =
        ((∑ k : Fin (anonApproxM ε),
          ((((anonStageInput st₁ k (anonApproxS ε)).getD 0 : ℕ) : ℝ) -
            (((anonStageInput st₂ k (anonApproxS ε)).getD 0 : ℕ) : ℝ))) /
          (2 : ℝ) ^ anonApproxS ε) / (anonApproxM ε : ℝ) := by
      dsimp only [z₁, z₂]
      rw [← sub_div, ← sub_div, ← Finset.sum_sub_distrib]
    rw [hrewrite, abs_div, abs_div, abs_of_pos hMpos, abs_of_pos h2spos, inv_pow]
    rw [div_le_iff₀ hMpos, div_le_iff₀ h2spos]
    calc _ ≤ (anonApproxM ε : ℝ) := hsum_diff
      _ = ((2 : ℝ) ^ anonApproxS ε)⁻¹ * (anonApproxM ε : ℝ) * (2 : ℝ) ^ anonApproxS ε := by
          field_simp
  have h1 := two_inv_pow_anonApproxS_le hε
  have h2 := inv_anonApproxM_le hε
  rw [abs_le] at hz_diff ⊢
  constructor <;> linarith

end RefutationProof

/-! ### Main Positive Result and Explicit Refutations of Theorem 10, Part 2 -/

/-- **Complete Solvability of Byzantine Approximate Consensus for `n ≥ 3f + 1` under
`(T, n - 1)`-dynaDegree**: for every `n ≥ 3f + 1`, every `ε > 0`, every static port numbering
`P`, and every unknown finite `T ≥ 1`, the strictly anonymous broadcast protocol
`anonApproxProtocol n f ε` solves Byzantine `ε`-approximate consensus under literal
`(T, n - 1)`-dynaDegree. -/
theorem byz_approx_solvable_of_gt_three_f {n f T : ℕ} {ε : ℝ} (hnf : 3 * f + 1 ≤ n)
    (hε : 0 < ε) (P : PortNumbering n) :
    (anonApproxSync n f ε P).SolvesByzApproxConsensus P f T (n - 1) ε where
  termination B hB byz G hG x _ i hi := by
    obtain ⟨v, hv⟩ := anonApprox_termination B byz G P x hB hnf hG i hi
    exact ⟨(4 * anonApproxS ε + 1) * T, v, hv⟩
  validity B hB byz G _ x lo hi hx01 hIcc i hiB t v hv :=
    anonApprox_validity B byz G P x hB hnf hx01 hIcc hiB hv
  agreement B hB byz G _ x _ i hi j hj t₁ t₂ v₁ v₂ hv₁ hv₂ :=
    anonApprox_eps_agreement B byz G P x hε hB hnf hi hj hv₁ hv₂

/-- **Refutation of Theorem 10, Part 2 at `n = 4, f = 1` (`main.tex:946-948, 1013`)**:
here `n = 4 < 5f` (violating both literal `$n \ge 5f$` at `main.tex:947` and `$n > 5f$` at
`main.tex:97, 170, 1013`), `⌊(n + 3f)/2⌋ = 3 = n - 1`, yet for EVERY `ε > 0`, EVERY static port
numbering `P`, and EVERY finite `T' ≥ 1`, the strictly anonymous broadcast protocol
`anonApproxProtocol 4 1 ε` solves Byzantine `ε`-approximate consensus under `(T', 3)`-dynaDegree. -/
theorem theorem10_part2_refutation_n4_f1 {ε : ℝ} (hε : 0 < ε) (P : PortNumbering 4) :
    (4 : ℕ) < 5 * 1 ∧ (4 + 3 * 1) / 2 = 4 - 1 ∧
    ¬ (∃ T' : ℕ, 1 ≤ T' ∧
      ¬ (anonApproxSync 4 1 ε P).SolvesByzApproxConsensus P 1 T' (4 - 1) ε) := by
  refine ⟨by omega, by omega, ?_⟩
  rintro ⟨T', _, hnot⟩
  exact hnot (byz_approx_solvable_of_gt_three_f (n := 4) (f := 1) (T := T') (by omega) hε P)

/-- **Refutation of Theorem 10, Part 2 at `n = 5, f = 1` (`main.tex:97, 170, 1013`)**:
here `n = 5 = 5f` (`n ≤ 5f`), `⌊(n + 3f)/2⌋ = 4 = n - 1`, yet for EVERY `ε > 0`, EVERY static
port numbering `P`, and EVERY finite `T' ≥ 1`, the strictly anonymous broadcast protocol
`anonApproxProtocol 5 1 ε` solves Byzantine `ε`-approximate consensus under `(T', 4)`-dynaDegree. -/
theorem theorem10_part2_refutation_n5_f1 {ε : ℝ} (hε : 0 < ε) (P : PortNumbering 5) :
    (5 : ℕ) ≤ 5 * 1 ∧ (5 + 3 * 1) / 2 = 5 - 1 ∧
    ¬ (∃ T' : ℕ, 1 ≤ T' ∧
      ¬ (anonApproxSync 5 1 ε P).SolvesByzApproxConsensus P 1 T' (5 - 1) ε) := by
  refine ⟨by omega, by omega, ?_⟩
  rintro ⟨T', _, hnot⟩
  exact hnot (byz_approx_solvable_of_gt_three_f (n := 5) (f := 1) (T := T') (by omega) hε P)

/-- Joint non-vacuity witness for the Theorem 10 Part 2 refutation: at both `n = 4, f = 1` and
`n = 5, f = 1` with `ε = 1 / 4`, `T = 2`, complete dynamic graphs, and nonempty Byzantine sets
`B = {3}` / `B = {4}`, all standing hypotheses of the `(T, n - 1)`-dynaDegree Byzantine model are
jointly inhabited. -/
theorem byz_refutation_nonvacuity_witness :
    let ε : ℝ := 1 / 4
    let B4 : Finset (Fin 4) := {3}
    let B5 : Finset (Fin 5) := {4}
    (0 : ℝ) < ε ∧
    B4.card ≤ 1 ∧ SatisfiesDynaDegreeStrict (DynamicGraph.complete 4) B4 2 (4 - 1) ∧
    (anonApproxSync 4 1 ε (PortNumbering.id 4)).SolvesByzApproxConsensus
      (PortNumbering.id 4) 1 2 (4 - 1) ε ∧
    B5.card ≤ 1 ∧ SatisfiesDynaDegreeStrict (DynamicGraph.complete 5) B5 2 (5 - 1) ∧
    (anonApproxSync 5 1 ε (PortNumbering.id 5)).SolvesByzApproxConsensus
      (PortNumbering.id 5) 1 2 (5 - 1) ε := by
  refine ⟨by norm_num, by simp, ⟨by omega, satisfiesDynaDegree_complete _ (by omega) le_rfl⟩,
    byz_approx_solvable_of_gt_three_f (by omega) (by norm_num) _,
    by simp, ⟨by omega, satisfiesDynaDegree_complete _ (by omega) le_rfl⟩,
    byz_approx_solvable_of_gt_three_f (by omega) (by norm_num) _⟩

end Papers.arxiv_2405_03017
