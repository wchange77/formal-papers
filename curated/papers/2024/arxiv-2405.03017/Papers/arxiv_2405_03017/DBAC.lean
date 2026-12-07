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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Byzantine Approximate Consensus (Algorithm DBAC)

This module formalizes Algorithm 2 (`alg:BACR`) and Section 5 (`sec:byz`) of Qinzi Zhang and
Lewis Tseng, *Fault-tolerant Consensus in Anonymous Dynamic Network* (`arXiv:2405.03017`),
under standard Lean axioms. It reuses `Cslib.Distributed.ApproxAgreement.multisetMidTrim`,
`midTrim_eq_endpoints`, and `multisetMidTrim_map_mem_Icc` from
`CslibFrontier.Computability.Distributed.ApproxAgreement.TrimmedMidpoint`.

## Main definitions

* `Papers.arxiv_2405_03017.DBACState`, `Papers.arxiv_2405_03017.DBACMsg`,
  `Papers.arxiv_2405_03017.dbacProtocol`: faithful anonymous broadcast formalization of
  Algorithm 2 (DBAC, `main.tex:490-562`), with `dbac_low_high_midpoint_eq_midTrim` proving
  equivalence of the `(R_{i,low}, R_{i,high})` update rule with `midTrim f`.
* `Papers.arxiv_2405_03017.dbacPend`: termination phase `⌈log(ε) / log(1 - 2^{-n})⌉`
  (`eq:p-end-byz`, `main.tex:876`).
* `Papers.arxiv_2405_03017.dbacCount` (`k(t, p)`),
  `Papers.arxiv_2405_03017.dbacMultisetAt` (`V_t^(p)`),
  `Papers.arxiv_2405_03017.dbacPhaseMultiset` (`V^(p)`): Definitions 8–10 (`def:k_t`,
  `main.tex:645-662`).
* `Papers.arxiv_2405_03017.dbacSeqA`, `Papers.arxiv_2405_03017.dbacSeqB`: recursive
  bounding sequences `a_k^p`, `A_k^p` (`main.tex:742-760`).

## Main results

* `Papers.arxiv_2405_03017.dbac_termination`: repaired Theorem 4 (`thm:smallbac-termination`,
  `main.tex:626-633`) under fault-free `(T, ⌊(n+3f)/2⌋)`-dynaDegree and `n ≥ 5f + 1`.
* `Papers.arxiv_2405_03017.dbac_remark_properties`: Remark 2 (`rmk:bac`, `main.tex:665-681`).
* `Papers.arxiv_2405_03017.dbac_weak_validity` and `Papers.arxiv_2405_03017.dbac_validity`:
  Lemma 5 (`lem:BACR-weak-validity`, `main.tex:688-724`) and convex-hull validity.
* `Papers.arxiv_2405_03017.dbac_agreement_bounds`: repaired Lemma 6 (`lem:BACR-agreement`)
  using the median-aligned pivot `w_{⌊(n-f)/2⌋+1}^p` for all `n ≥ 5f + 1`.
* `Papers.arxiv_2405_03017.dbac_convergence_rate`, `Papers.arxiv_2405_03017.dbac_eps_agreement`,
  and `Papers.arxiv_2405_03017.dbac_solvesByzApproxConsensusFF`: Theorem 7 (`main.tex:861-880`)
  and full Byzantine approximate consensus correctness, plus joint non-vacuity witness
  `dbac_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2405_03017

open Cslib.Distributed.ApproxAgreement

/-! ### Equivalence of `(R_{i,low}, R_{i,high})` and `midTrim` -/

/-- The list of `f + 1` smallest elements of `xs` (`R_{i,low}`, `main.tex:614`). -/
noncomputable def dbacLowList (f : ℕ) (xs : List ℝ) : List ℝ :=
  (sortLE xs).take (f + 1)

/-- The list of `f + 1` largest elements of `xs` (`R_{i,high}`, `main.tex:614`). -/
noncomputable def dbacHighList (f : ℕ) (xs : List ℝ) : List ℝ :=
  (sortLE xs).drop (xs.length - (f + 1))

/-- For any list `xs` of length `> 2f`, `(max(R_{i,low}) + min(R_{i,high})) / 2` equals
`Cslib.Distributed.ApproxAgreement.midTrim f xs` (`main.tex:522, 802`). -/
theorem dbac_low_high_midpoint_eq_midTrim {f : ℕ} {xs : List ℝ} (h2f : 2 * f < xs.length) :
    have hlo : (dbacLowList f xs).length = f + 1 := by
      simp [dbacLowList, length_sortLE]; omega
    have hhi : (dbacHighList f xs).length = f + 1 := by
      simp [dbacHighList, length_sortLE]; omega
    ((dbacLowList f xs)[f]'(by omega) + (dbacHighList f xs)[0]'(by omega)) / 2 =
      midTrim f xs := by
  intro hlo hhi
  rw [midTrim_eq_endpoints h2f]
  have h1 : (dbacLowList f xs)[f]'(by omega) = (sortLE xs)[f]'(by rw [length_sortLE]; omega) := by
    simp [dbacLowList]
  have h2 : (dbacHighList f xs)[0]'(by omega) =
      (sortLE xs)[xs.length - 1 - f]'(by rw [length_sortLE]; omega) := by
    simp only [dbacHighList, List.getElem_drop, add_zero]
    congr 1
    omega
  rw [h1, h2]

/-- Explicit endpoint formula for `multisetMidTrim f S` via `mSort S` when `2 * f < S.card`. -/
theorem multisetMidTrim_eq_mSort_endpoints {f : ℕ} {S : Multiset ℝ} (h2f : 2 * f < S.card) :
    multisetMidTrim f S =
      ((mSort S)[f]'(by rw [length_mSort]; omega) +
        (mSort S)[S.card - 1 - f]'(by rw [length_mSort]; omega)) / 2 := by
  induction S using Quot.inductionOn with
  | h xs =>
    change multisetMidTrim f (Multiset.ofList xs) =
      ((mSort (Multiset.ofList xs))[f]'_ +
        (mSort (Multiset.ofList xs))[xs.length - 1 - f]'_) / 2
    rw [multisetMidTrim_coe]
    simp only [mSort_coe]
    exact midTrim_eq_endpoints h2f

/-! ### Algorithm 2: DBAC (`alg:BACR`, `main.tex:490-562`) -/

/-- Broadcast message in Algorithm DBAC: current state value and phase index. -/
@[ext]
structure DBACMsg where
  /-- Current state value `v_i`. -/
  val : ℝ
  /-- Current phase index `p_i`. -/
  phase : ℕ

/-- Local state of a node running Algorithm DBAC (`main.tex:497-505, 614`). -/
@[ext]
structure DBACState (n : ℕ) where
  /-- Local port index corresponding to this node itself (`R_i[i] = 1`). -/
  selfPort : Fin n
  /-- Current state value `v_i`. -/
  val : ℝ
  /-- Current phase index `p_i`. -/
  phase : ℕ
  /-- Set of local ports recorded in the current phase (`R_i`, always contains `selfPort`). -/
  received : Finset (Fin n)
  /-- Value recorded per port in `received`. -/
  storedVal : Fin n → ℝ
  /-- Irrevocable output value once `phase ≥ pEnd`. -/
  decided : Option ℝ

/-- Quorum size `⌊(n + 3f) / 2⌋ + 1` for Algorithm DBAC (`main.tex:521`). -/
def dbacQuorum (n f : ℕ) : ℕ :=
  (n + 3 * f) / 2 + 1

/-- Explicit formula for `dbacQuorum n f`. -/
theorem dbacQuorum_eq (n f : ℕ) : dbacQuorum n f = (n + 3 * f) / 2 + 1 := by rfl

/-- Termination phase `p_end = ⌈log(ε) / log(1 - 2^{-n})⌉` for Algorithm DBAC
(`eq:p-end-byz`, `main.tex:876`). -/
noncomputable def dbacPend (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log ε / Real.log (1 - (2 : ℝ)⁻¹ ^ n))

/-- Positivity of the DBAC contraction factor `1 - 2^{-n}` for `n ≥ 1`. -/
theorem one_sub_two_inv_pow_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < 1 - (2 : ℝ)⁻¹ ^ n := by
  have hle : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hn
  linarith [show (2 : ℝ)⁻¹ ^ 1 = 1 / 2 by norm_num]

/-- Upper bound `1 - 2^{-n} < 1` for every `n`. -/
theorem one_sub_two_inv_pow_lt_one (n : ℕ) :
    1 - (2 : ℝ)⁻¹ ^ n < 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  linarith

/-- After `dbacPend n ε` phases, `(1 - 2^{-n})^{p_end} ≤ ε`. -/
theorem dbac_rate_pow_pend_le {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) :
    (1 - (2 : ℝ)⁻¹ ^ n) ^ dbacPend n ε ≤ ε := by
  set r : ℝ := 1 - (2 : ℝ)⁻¹ ^ n
  have hr_pos : 0 < r := one_sub_two_inv_pow_pos hn
  have hr_lt : r < 1 := one_sub_two_inv_pow_lt_one n
  have hlog_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt
  have hceil : Real.log ε / Real.log r ≤ (dbacPend n ε : ℝ) := Nat.le_ceil _
  have hmul : (dbacPend n ε : ℝ) * Real.log r ≤ Real.log ε := by
    have := mul_le_mul_of_nonpos_right hceil hlog_neg.le
    rwa [div_mul_cancel₀ _ hlog_neg.ne] at this
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log hε, ← Real.log_pow, Real.exp_log (by positivity)] at hexp
  exact hexp

/-- Reset helper for DBAC (`Reset()`, `main.tex:536-540`), retaining the node's own state value
at `selfPort` (`R_i[i] = 1`). -/
noncomputable def dbacReset {n : ℕ} (pEnd : ℕ) (selfPort : Fin n) (val : ℝ) (phase : ℕ)
    (decided : Option ℝ) : DBACState n where
  selfPort := selfPort
  val := val
  phase := phase
  received := {selfPort}
  storedVal := fun _ => val
  decided := match decided with
    | some d => some d
    | none => if pEnd ≤ phase then some val else none

/-- `selfPort` field of `dbacReset`. -/
@[simp] theorem dbacReset_selfPort {n : ℕ} (pEnd : ℕ) (sp : Fin n) (v : ℝ) (p : ℕ)
    (d : Option ℝ) : (dbacReset pEnd sp v p d).selfPort = sp := by rfl

/-- `val` field of `dbacReset`. -/
@[simp] theorem dbacReset_val {n : ℕ} (pEnd : ℕ) (sp : Fin n) (v : ℝ) (p : ℕ)
    (d : Option ℝ) : (dbacReset pEnd sp v p d).val = v := by rfl

/-- `phase` field of `dbacReset`. -/
@[simp] theorem dbacReset_phase {n : ℕ} (pEnd : ℕ) (sp : Fin n) (v : ℝ) (p : ℕ)
    (d : Option ℝ) : (dbacReset pEnd sp v p d).phase = p := by rfl

/-- `received` field of `dbacReset`. -/
@[simp] theorem dbacReset_received {n : ℕ} (pEnd : ℕ) (sp : Fin n) (v : ℝ) (p : ℕ)
    (d : Option ℝ) : (dbacReset pEnd sp v p d).received = {sp} := by rfl

/-- `storedVal` field of `dbacReset`. -/
@[simp] theorem dbacReset_storedVal {n : ℕ} (pEnd : ℕ) (sp : Fin n) (v : ℝ) (p : ℕ)
    (d : Option ℝ) (q : Fin n) : (dbacReset pEnd sp v p d).storedVal q = v := by rfl

/-- `decided` field of `dbacReset` when previously undecided. -/
@[simp] theorem dbacReset_decided_none {n : ℕ} (pEnd : ℕ) (sp : Fin n) (v : ℝ) (p : ℕ) :
    (dbacReset pEnd sp v p none).decided = if pEnd ≤ p then some v else none := by rfl

/-- `decided` field of `dbacReset` when already decided. -/
@[simp] theorem dbacReset_decided_some {n : ℕ} (pEnd : ℕ) (sp : Fin n) (v : ℝ) (p : ℕ) (d : ℝ) :
    (dbacReset pEnd sp v p (some d)).decided = some d := by rfl

/-- Inner-loop accumulator for DBAC (`main.tex:515-527`): processes ports in order until either
all ports are scanned or the quorum `⌊(n + 3f) / 2⌋ + 1` is reached, triggering at most one
phase advance per round (matching the atomic round semantics of Lemma 5 at `main.tex:713` and
Lemma 6 at `main.tex:802`). -/
noncomputable def dbacStepAcc {n : ℕ} (f pEnd : ℕ) (acc : DBACState n × Bool)
    (port : Fin n) (msg : Option DBACMsg) : DBACState n × Bool :=
  if acc.2 then acc
  else
    match msg with
    | none => acc
    | some m =>
      let s := acc.1
      if s.phase ≤ m.phase ∧ port ∉ s.received then
        let received' := insert port s.received
        let storedVal' := Function.update s.storedVal port m.val
        if dbacQuorum n f ≤ received'.card then
          let v' := multisetMidTrim f (received'.val.map storedVal')
          (dbacReset pEnd s.selfPort v' (s.phase + 1) s.decided, true)
        else
          ({ s with received := received', storedVal := storedVal' }, false)
      else
        acc

/-- Full round transition of Algorithm DBAC (`main.tex:515-532`). -/
noncomputable def dbacUpdate {n : ℕ} (f pEnd : ℕ) (s : DBACState n)
    (inbox : Fin n → Option DBACMsg) : DBACState n :=
  ((List.finRange n).foldl (fun acc port => dbacStepAcc f pEnd acc port (inbox port)) (s, false)).1

private lemma dbacStepAcc_true {n : ℕ} (f pEnd : ℕ) (s : DBACState n) (port : Fin n)
    (msg : Option DBACMsg) : dbacStepAcc f pEnd (s, true) port msg = (s, true) := by
  simp [dbacStepAcc]

private lemma dbacFoldl_true {n : ℕ} (f pEnd : ℕ) (inbox : Fin n → Option DBACMsg)
    (ps : List (Fin n)) (s : DBACState n) :
    ps.foldl (fun acc port => dbacStepAcc f pEnd acc port (inbox port)) (s, true) = (s, true) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.foldl_cons, dbacStepAcc_true, ih]

private lemma dbacStepAcc_decided_of_some {n : ℕ} (f pEnd : ℕ) (acc : DBACState n × Bool)
    (port : Fin n) (msg : Option DBACMsg) {d : ℝ} (hd : acc.1.decided = some d) :
    (dbacStepAcc f pEnd acc port msg).1.decided = some d := by
  unfold dbacStepAcc
  split_ifs with hdone
  · exact hd
  · cases msg with
    | none => exact hd
    | some m =>
      dsimp only
      split_ifs <;> simp [dbacReset, hd]

private lemma dbacUpdate_decided_of_some {n : ℕ} (f pEnd : ℕ) (s : DBACState n)
    (inbox : Fin n → Option DBACMsg) {d : ℝ} (hd : s.decided = some d) :
    (dbacUpdate f pEnd s inbox).decided = some d := by
  unfold dbacUpdate
  suffices ∀ (ps : List (Fin n)) (acc : DBACState n × Bool), acc.1.decided = some d →
      (ps.foldl (fun a p => dbacStepAcc f pEnd a p (inbox p)) acc).1.decided = some d from
    this (List.finRange n) (s, false) hd
  intro ps
  induction ps with
  | nil => intro acc h; exact h
  | cons p ps ih => intro acc h; exact ih _ (dbacStepAcc_decided_of_some f pEnd acc p (inbox p) h)

/-- **Algorithm 2 (`alg:BACR`, `main.tex:490-562`)** as a strictly anonymous deterministic
broadcast protocol parameterized by `f` and `pEnd`. -/
noncomputable def dbacProtocol (n f pEnd : ℕ) : AnonProtocol n ℝ (DBACState n) DBACMsg where
  init selfPort x := dbacReset pEnd selfPort x 0 none
  send s := ⟨s.val, s.phase⟩
  update s inbox := dbacUpdate f pEnd s inbox
  output s := s.decided
  output_irrevocable s inbox _ hv := dbacUpdate_decided_of_some f pEnd s inbox hv

/-- Shorthand for the DBAC synchronous protocol under port numbering `P`. -/
noncomputable def dbacSync (n f pEnd : ℕ) (P : PortNumbering n) :
    SyncProtocol n ℝ (DBACState n) DBACMsg :=
  (dbacProtocol n f pEnd).toSyncProtocol P

/-- Initial state projection for `dbacSync`. -/
theorem dbacSync_init (n f pEnd : ℕ) (P : PortNumbering n) (i : Fin n) (v : ℝ) :
    (dbacSync n f pEnd P).init i v = dbacReset pEnd (P i i) v 0 none := by
  simp [dbacSync, dbacProtocol]

/-- Broadcast message projection for `dbacSync`. -/
theorem dbacSync_send (n f pEnd : ℕ) (P : PortNumbering n) (t : ℕ) (i : Fin n)
    (s : DBACState n) : (dbacSync n f pEnd P).send t i s = ⟨s.val, s.phase⟩ := by
  rw [dbacSync, AnonProtocol.toSyncProtocol_send (dbacProtocol n f pEnd) P t i s]
  rfl

/-- Round update projection for `dbacSync`. -/
theorem dbacSync_update (n f pEnd : ℕ) (P : PortNumbering n) (t : ℕ) (i : Fin n)
    (s : DBACState n) (inbox : Fin n → Option DBACMsg) :
    (dbacSync n f pEnd P).update t i s inbox = dbacUpdate f pEnd s inbox := by
  rw [dbacSync, AnonProtocol.toSyncProtocol_update (dbacProtocol n f pEnd) P t i s inbox]
  rfl

/-- Output projection for `dbacSync`. -/
theorem dbacSync_output (n f pEnd : ℕ) (P : PortNumbering n) (s : DBACState n) :
    (dbacSync n f pEnd P).output s = s.decided := by
  rw [dbacSync, AnonProtocol.toSyncProtocol_output (dbacProtocol n f pEnd) P s]
  rfl

/-! ### Exact Specification of One Round Transition (`dbacUpdate_spec`) -/

private lemma dbacFoldl_spec {n : ℕ} (f pEnd : ℕ) (hq : 1 < dbacQuorum n f)
    (inbox : Fin n → Option DBACMsg) (ps : List (Fin n)) (s₀ : DBACState n)
    (hcard : s₀.received.card < dbacQuorum n f) :
    let res := ps.foldl (fun a p => dbacStepAcc f pEnd a p (inbox p)) (s₀, false)
    res.1.selfPort = s₀.selfPort ∧
    res.1.received.card < dbacQuorum n f ∧
    (res.2 = false →
      res.1.phase = s₀.phase ∧ res.1.val = s₀.val ∧ res.1.decided = s₀.decided ∧
      s₀.received ⊆ res.1.received ∧
      (∀ q ∈ res.1.received, q ∈ s₀.received ∨
        ∃ m, q ∈ ps ∧ inbox q = some m ∧ s₀.phase ≤ m.phase ∧ res.1.storedVal q = m.val) ∧
      (∀ q ∈ s₀.received, res.1.storedVal q = s₀.storedVal q) ∧
      (∀ q ∈ ps, ∀ m, inbox q = some m → s₀.phase ≤ m.phase → q ∈ res.1.received)) ∧
    (res.2 = true →
      res.1.phase = s₀.phase + 1 ∧
      res.1.received = {s₀.selfPort} ∧
      res.1.storedVal = (fun _ => res.1.val) ∧
      (∀ d, s₀.decided = some d → res.1.decided = some d) ∧
      (s₀.decided = none →
        res.1.decided = if pEnd ≤ s₀.phase + 1 then some res.1.val else none) ∧
      ∃ (R : Finset (Fin n)) (vals : Fin n → ℝ),
        R.card = dbacQuorum n f ∧
        s₀.received ⊆ R ∧
        (∀ q ∈ s₀.received, vals q = s₀.storedVal q) ∧
        (∀ q ∈ R, q ∈ s₀.received ∨
          ∃ m, q ∈ ps ∧ inbox q = some m ∧ s₀.phase ≤ m.phase ∧ vals q = m.val) ∧
        res.1.val = multisetMidTrim f (R.val.map vals)) := by
  induction ps generalizing s₀ with
  | nil =>
    refine ⟨rfl, hcard, fun _ => ⟨rfl, rfl, rfl, Finset.Subset.rfl, fun q hq' => Or.inl hq',
      fun _ _ => rfl, fun _ hp => by simp at hp⟩, fun h => by simp at h⟩
  | cons port ps ih =>
    simp only [List.foldl_cons]
    by_cases hact : ∃ msg, inbox port = some msg ∧ s₀.phase ≤ msg.phase ∧ port ∉ s₀.received
    · obtain ⟨msg, hmsg, hpm, hnot⟩ := hact
      have hcond : s₀.phase ≤ msg.phase ∧ port ∉ s₀.received := ⟨hpm, hnot⟩
      rw [hmsg]
      set R₁ := insert port s₀.received
      set vals₁ := Function.update s₀.storedVal port msg.val
      have hR₁_card : R₁.card = s₀.received.card + 1 := Finset.card_insert_of_notMem hnot
      by_cases hfull : dbacQuorum n f ≤ R₁.card
      · set v' := multisetMidTrim f (R₁.val.map vals₁)
        have hstep : dbacStepAcc f pEnd (s₀, false) port (some msg) =
            (dbacReset pEnd s₀.selfPort v' (s₀.phase + 1) s₀.decided, true) := by
          unfold dbacStepAcc; dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte, hcond]
          change (if dbacQuorum n f ≤ R₁.card then _ else _) = _
          simp only [hfull, ↓reduceIte]; rfl
        rw [hstep, dbacFoldl_true]
        refine ⟨rfl, by simp only [dbacReset_received, Finset.card_singleton]; omega,
          fun h => by simp at h, fun _ => ?_⟩
        refine ⟨rfl, rfl, rfl, fun d hd => by simp [dbacReset, hd],
          fun hnone => by simp [dbacReset_decided_none, hnone], R₁, vals₁, by omega,
          Finset.subset_insert port s₀.received, ?_, ?_, rfl⟩
        · intro q hq0
          have hqne : q ≠ port := fun h => hnot (h ▸ hq0)
          simp [vals₁, hqne]
        · intro q hq1
          rcases Finset.mem_insert.mp hq1 with rfl | hq0
          · exact Or.inr ⟨msg, List.mem_cons_self, hmsg, hpm, by simp [vals₁]⟩
          · exact Or.inl hq0
      · set s₁ : DBACState n := { s₀ with received := R₁, storedVal := vals₁ }
        have hstep : dbacStepAcc f pEnd (s₀, false) port (some msg) = (s₁, false) := by
          unfold dbacStepAcc; dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte, hcond]
          change (if dbacQuorum n f ≤ R₁.card then _ else _) = _
          simp only [hfull, ↓reduceIte]; rfl
        rw [hstep]
        have hcard₁ : s₁.received.card < dbacQuorum n f := by
          change R₁.card < dbacQuorum n f; omega
        obtain ⟨hsp, hclt, hfalse, htrue⟩ := ih s₁ hcard₁
        refine ⟨hsp, hclt, fun hf => ?_, fun ht => ?_⟩
        · obtain ⟨hp, hv, hd, hsub, hmem, hkeep, hall⟩ := hfalse hf
          refine ⟨hp, hv, hd, (Finset.subset_insert port s₀.received).trans hsub, ?_, ?_, ?_⟩
          · intro q hq'
            rcases hmem q hq' with hq1 | ⟨m, hqps, hm, hpm', hval⟩
            · rcases Finset.mem_insert.mp hq1 with rfl | hq0
              · exact Or.inr ⟨msg, List.mem_cons_self, hmsg, hpm,
                  by rw [hkeep q hq1]; simp [s₁, vals₁]⟩
              · exact Or.inl hq0
            · exact Or.inr ⟨m, List.mem_cons_of_mem port hqps, hm, hpm', hval⟩
          · intro q hq0
            have hqne : q ≠ port := fun h => hnot (h ▸ hq0)
            rw [hkeep q (Finset.mem_insert_of_mem hq0)]
            simp [s₁, vals₁, hqne]
          · intro q hqps m hm hpm'
            rcases List.mem_cons.mp hqps with rfl | hqps'
            · exact hsub (Finset.mem_insert_self q s₀.received)
            · exact hall q hqps' m hm hpm'
        · obtain ⟨hp, hrec, hst, hd1, hd2, R, vals, hRcard, hRsub, hRkeep, hRmem, hRval⟩ :=
            htrue ht
          refine ⟨hp, hrec, hst, hd1, hd2, R, vals, hRcard,
            (Finset.subset_insert port s₀.received).trans hRsub, ?_, ?_, hRval⟩
          · intro q hq0
            have hqne : q ≠ port := fun h => hnot (h ▸ hq0)
            rw [hRkeep q (Finset.mem_insert_of_mem hq0)]
            simp [s₁, vals₁, hqne]
          · intro q hqR
            rcases hRmem q hqR with hq1 | ⟨m, hqps, hm, hpm', hval⟩
            · rcases Finset.mem_insert.mp hq1 with rfl | hq0
              · exact Or.inr ⟨msg, List.mem_cons_self, hmsg, hpm,
                  by rw [hRkeep q hq1]; simp [s₁, vals₁]⟩
              · exact Or.inl hq0
            · exact Or.inr ⟨m, List.mem_cons_of_mem port hqps, hm, hpm', hval⟩
    · have hstep : dbacStepAcc f pEnd (s₀, false) port (inbox port) = (s₀, false) := by
        cases hmsg : inbox port with
        | none => simp [dbacStepAcc]
        | some msg =>
          have hnc : ¬ (s₀.phase ≤ msg.phase ∧ port ∉ s₀.received) := fun hc =>
            hact ⟨msg, hmsg, hc.1, hc.2⟩
          unfold dbacStepAcc; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, hnc]
      rw [hstep]
      obtain ⟨hsp, hclt, hfalse, htrue⟩ := ih s₀ hcard
      refine ⟨hsp, hclt, fun hf => ?_, fun ht => ?_⟩
      · obtain ⟨hp, hv, hd, hsub, hmem, hkeep, hall⟩ := hfalse hf
        refine ⟨hp, hv, hd, hsub, fun q hq' => ?_, hkeep, fun q hqps m hm hpm => ?_⟩
        · rcases hmem q hq' with h0 | ⟨m, hqps, hm, hpm, hval⟩
          · exact Or.inl h0
          · exact Or.inr ⟨m, List.mem_cons_of_mem port hqps, hm, hpm, hval⟩
        · rcases List.mem_cons.mp hqps with rfl | hqps'
          · by_contra hnot
            exact hact ⟨m, hm, hpm, fun h0 => hnot (hsub h0)⟩
          · exact hall q hqps' m hm hpm
      · obtain ⟨hp, hrec, hst, hd1, hd2, R, vals, hRcard, hRsub, hRkeep, hRmem, hRval⟩ := htrue ht
        refine ⟨hp, hrec, hst, hd1, hd2, R, vals, hRcard, hRsub, hRkeep, fun q hqR => ?_, hRval⟩
        rcases hRmem q hqR with h0 | ⟨m, hqps, hm, hpm, hval⟩
        · exact Or.inl h0
        · exact Or.inr ⟨m, List.mem_cons_of_mem port hqps, hm, hpm, hval⟩

/-- Clean round-level dichotomy for `dbacUpdate`: either node stays in `s₀.phase` (recording all
messages with phase `≥ s₀.phase`) or advances by exactly `1` to `s₀.phase + 1` via `multisetMidTrim`
on a quorum `R` of exact size `dbacQuorum n f`. -/
theorem dbacUpdate_spec {n : ℕ} (f pEnd : ℕ) (hq : 1 < dbacQuorum n f)
    (inbox : Fin n → Option DBACMsg) (s₀ : DBACState n)
    (hcard : s₀.received.card < dbacQuorum n f) :
    let s₁ := dbacUpdate f pEnd s₀ inbox
    s₁.selfPort = s₀.selfPort ∧
    s₁.received.card < dbacQuorum n f ∧
    ((s₁.phase = s₀.phase ∧ s₁.val = s₀.val ∧ s₁.decided = s₀.decided ∧
      s₀.received ⊆ s₁.received ∧
      (∀ q ∈ s₁.received, q ∈ s₀.received ∨
        ∃ m, inbox q = some m ∧ s₀.phase ≤ m.phase ∧ s₁.storedVal q = m.val) ∧
      (∀ q ∈ s₀.received, s₁.storedVal q = s₀.storedVal q) ∧
      (∀ q : Fin n, ∀ m, inbox q = some m → s₀.phase ≤ m.phase → q ∈ s₁.received)) ∨
    (s₁.phase = s₀.phase + 1 ∧
      s₁.received = {s₀.selfPort} ∧
      s₁.storedVal = (fun _ => s₁.val) ∧
      (∀ d, s₀.decided = some d → s₁.decided = some d) ∧
      (s₀.decided = none → s₁.decided = if pEnd ≤ s₀.phase + 1 then some s₁.val else none) ∧
      ∃ (R : Finset (Fin n)) (vals : Fin n → ℝ),
        R.card = dbacQuorum n f ∧
        s₀.received ⊆ R ∧
        (∀ q ∈ s₀.received, vals q = s₀.storedVal q) ∧
        (∀ q ∈ R, q ∈ s₀.received ∨
          ∃ m, inbox q = some m ∧ s₀.phase ≤ m.phase ∧ vals q = m.val) ∧
        s₁.val = multisetMidTrim f (R.val.map vals))) := by
  have h := dbacFoldl_spec f pEnd hq inbox (List.finRange n) s₀ hcard
  obtain ⟨hsp, hclt, hfalse, htrue⟩ := h
  refine ⟨hsp, hclt, ?_⟩
  cases hb : ((List.finRange n).foldl
      (fun a p => dbacStepAcc f pEnd a p (inbox p)) (s₀, false)).2 with
  | false =>
    left
    obtain ⟨hp, hv, hd, hsub, hmem, hkeep, hall⟩ := hfalse hb
    refine ⟨hp, hv, hd, hsub, fun q hq' => ?_, hkeep,
      fun q m hm hpm => hall q (List.mem_finRange q) m hm hpm⟩
    rcases hmem q hq' with h0 | ⟨m, _, hm, hpm, hval⟩
    · exact Or.inl h0
    · exact Or.inr ⟨m, hm, hpm, hval⟩
  | true =>
    right
    obtain ⟨hp, hrec, hst, hd1, hd2, R, vals, hRcard, hRsub, hRkeep, hRmem, hRval⟩ := htrue hb
    refine ⟨hp, hrec, hst, hd1, hd2, R, vals, hRcard, hRsub, hRkeep, fun q hqR => ?_, hRval⟩
    rcases hRmem q hqR with h0 | ⟨m, _, hm, hpm, hval⟩
    · exact Or.inl h0
    · exact Or.inr ⟨m, hm, hpm, hval⟩

/-! ### Execution Invariants, Termination (Theorem 4), Remark 2, and Lemma 5 -/

section DBACAnalysis

variable {n : ℕ} (f pEnd : ℕ) (B : Finset (Fin n)) (byz : ByzantineStrategy n DBACMsg)
  (G : DynamicGraph n) (P : PortNumbering n) (x : Fin n → ℝ)

/-- Shorthand for DBAC state at round `t` and node `u`. -/
noncomputable def dbacSt (t : ℕ) (u : Fin n) : DBACState n :=
  (dbacSync n f pEnd P).byzState B byz G P x t u

/-- Definitional bridge between `dbacSt` and `SyncProtocol.byzState`. -/
theorem dbacSt_eq (t : ℕ) (u : Fin n) :
    dbacSt f pEnd B byz G P x t u = (dbacSync n f pEnd P).byzState B byz G P x t u := by rfl

/-- Initial state of DBAC at round `0`. -/
theorem dbacSt_zero (u : Fin n) :
    dbacSt f pEnd B byz G P x 0 u = dbacReset pEnd (P u u) (x u) 0 none := by
  simp only [dbacSt, SyncProtocol.byzState_zero, dbacSync_init]

/-- One-round step equation for `dbacSt`. -/
theorem dbacSt_succ (t : ℕ) (u : Fin n) :
    dbacSt f pEnd B byz G P x (t + 1) u =
      dbacUpdate f pEnd (dbacSt f pEnd B byz G P x t u)
        ((dbacSync n f pEnd P).byzInbox B byz G P t (dbacSt f pEnd B byz G P x t) u) := by
  simp only [dbacSt, SyncProtocol.byzState_succ, dbacSync_update]
  rfl

/-- Global round-by-round invariant of DBAC for `2 ≤ n` (so `1 < dbacQuorum n f`). -/
theorem dbacSt_inv (hn2 : 2 ≤ n) (t : ℕ) (u : Fin n) :
    let st := dbacSt f pEnd B byz G P x t u
    st.selfPort = P u u ∧
    P u u ∈ st.received ∧
    st.received.card < dbacQuorum n f ∧
    st.storedVal (P u u) = st.val ∧
    (∀ q ∈ st.received, (P u).symm q ∉ B →
      ∃ t' ≤ t, st.phase ≤ (dbacSt f pEnd B byz G P x t' ((P u).symm q)).phase ∧
        st.storedVal q = (dbacSt f pEnd B byz G P x t' ((P u).symm q)).val) ∧
    (pEnd ≤ st.phase → st.decided.isSome) ∧
    (∀ d, st.decided = some d → pEnd ≤ st.phase) := by
  have hq : 1 < dbacQuorum n f := by rw [dbacQuorum_eq]; omega
  induction t with
  | zero =>
    have h0 := dbacSt_zero f pEnd B byz G P x u
    rw [h0]
    refine ⟨rfl, Finset.mem_singleton_self _, by simp [dbacReset_received]; omega, rfl, ?_, ?_, ?_⟩
    · intro q hq' _
      have hqp : q = P u u := Finset.mem_singleton.mp hq'
      subst hqp
      refine ⟨0, le_rfl, ?_, ?_⟩
      · rw [Equiv.symm_apply_apply, h0]
      · rw [Equiv.symm_apply_apply, h0]; rfl
    · intro hp
      have hp0 : pEnd = 0 := by simp only [dbacReset_phase] at hp; omega
      simp [dbacReset_decided_none, hp0]
    · intro d hd
      rw [dbacReset_decided_none] at hd
      split_ifs at hd with hp
      · exact hp
  | succ t ih =>
    obtain ⟨hsp, hself, hcard, hsv, hsrc, hdec1, hdec2⟩ := ih
    have hstep := dbacSt_succ f pEnd B byz G P x t u
    rw [hstep]
    obtain ⟨hsp1, hcard1, hstay | hadv⟩ := dbacUpdate_spec f pEnd hq _ _ hcard
    · obtain ⟨hp, hv, hd, hsub, hmem, hkeep, _⟩ := hstay
      refine ⟨hsp1.trans hsp, hsub hself, hcard1, (hkeep _ hself).trans (hsv.trans hv.symm),
        ?_, fun hge => hd ▸ hdec1 (hp ▸ hge), fun d hdd => hp ▸ hdec2 d (hd ▸ hdd)⟩
      intro q hq1 hhon
      rcases hmem q hq1 with hq0 | ⟨m, hm, hpm, hval⟩
      · obtain ⟨t', ht', hph', hv'⟩ := hsrc q hq0 hhon
        exact ⟨t', by omega, hp ▸ hph', (hkeep q hq0).trans hv'⟩
      · have hsend := (dbacSync n f pEnd P).byzInbox_eq_some_of_honest B byz G P t
          (dbacSt f pEnd B byz G P x t) u q hm hhon
        rw [dbacSync_send] at hsend
        refine ⟨t, Nat.le_succ t, ?_, ?_⟩
        · rw [hp]; rw [hsend] at hpm; exact hpm
        · rw [hval, hsend]
    · obtain ⟨hp, hrec, hst, hd1, hd2, _⟩ := hadv
      refine ⟨hsp1.trans hsp, by rw [hrec, hsp]; exact Finset.mem_singleton_self _, hcard1,
        by rw [hst], ?_, ?_, ?_⟩
      · intro q hq1 _
        rw [hrec, hsp, Finset.mem_singleton] at hq1
        subst hq1
        refine ⟨t + 1, le_rfl, ?_, ?_⟩
        · rw [Equiv.symm_apply_apply, hstep]
        · rw [Equiv.symm_apply_apply, hstep, hst]
      · intro hge
        cases hdec0 : (dbacSt f pEnd B byz G P x t u).decided with
        | some d => rw [hd1 d hdec0]; simp
        | none => rw [hd2 hdec0]; simp [hp ▸ hge]
      · intro d hdd
        cases hdec0 : (dbacSt f pEnd B byz G P x t u).decided with
        | some d0 =>
          have := hdec2 d0 hdec0
          omega
        | none =>
          rw [hd2 hdec0] at hdd
          split_ifs at hdd with hge
          · omega

/-- In each round, a node's DBAC phase increases by `0` or `1`. -/
theorem dbacSt_phase_step (hn2 : 2 ≤ n) (t : ℕ) (u : Fin n) :
    (dbacSt f pEnd B byz G P x t u).phase ≤ (dbacSt f pEnd B byz G P x (t + 1) u).phase ∧
    (dbacSt f pEnd B byz G P x (t + 1) u).phase ≤ (dbacSt f pEnd B byz G P x t u).phase + 1 := by
  have hq : 1 < dbacQuorum n f := by rw [dbacQuorum_eq]; omega
  have hcard := (dbacSt_inv f pEnd B byz G P x hn2 t u).2.2.1
  rw [dbacSt_succ]
  obtain ⟨_, _, hstay | hadv⟩ := dbacUpdate_spec f pEnd hq
    ((dbacSync n f pEnd P).byzInbox B byz G P t (dbacSt f pEnd B byz G P x t) u) _ hcard
  · omega
  · omega

private lemma dbacSt_phase_mono (hn2 : 2 ≤ n) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (u : Fin n) :
    (dbacSt f pEnd B byz G P x t₁ u).phase ≤ (dbacSt f pEnd B byz G P x t₂ u).phase := by
  induction ht with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (dbacSt_phase_step f pEnd B byz G P x hn2 k u).1

private lemma dbacSt_stay_of_phase_eq (hn2 : 2 ≤ n) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (u : Fin n)
    (hp : (dbacSt f pEnd B byz G P x t₁ u).phase = (dbacSt f pEnd B byz G P x t₂ u).phase) :
    (dbacSt f pEnd B byz G P x t₁ u).val = (dbacSt f pEnd B byz G P x t₂ u).val ∧
    (dbacSt f pEnd B byz G P x t₁ u).received ⊆ (dbacSt f pEnd B byz G P x t₂ u).received := by
  have hq : 1 < dbacQuorum n f := by rw [dbacQuorum_eq]; omega
  induction ht with
  | refl => exact ⟨rfl, Finset.Subset.rfl⟩
  | @step k hle ih =>
    have h1 := dbacSt_phase_mono f pEnd B byz G P x hn2 hle u
    have h2 := (dbacSt_phase_step f pEnd B byz G P x hn2 k u).1
    have hk : (dbacSt f pEnd B byz G P x t₁ u).phase = (dbacSt f pEnd B byz G P x k u).phase :=
      le_antisymm h1 (hp ▸ h2)
    have hk1 : (dbacSt f pEnd B byz G P x (k + 1) u).phase =
        (dbacSt f pEnd B byz G P x k u).phase :=
      le_antisymm (hp ▸ h1) h2
    obtain ⟨ihv, ihsub⟩ := ih hk
    have hcard := (dbacSt_inv f pEnd B byz G P x hn2 k u).2.2.1
    rw [dbacSt_succ] at hk1 ⊢
    obtain ⟨_, _, hstay | hadv⟩ := dbacUpdate_spec f pEnd hq
      ((dbacSync n f pEnd P).byzInbox B byz G P k (dbacSt f pEnd B byz G P x k) u) _ hcard
    · exact ⟨ihv.trans hstay.2.1.symm, ihsub.trans hstay.2.2.2.1⟩
    · omega

private lemma dbacSt_advance_quorum (hn2 : 2 ≤ n) {t p : ℕ} {u : Fin n}
    (hp0 : (dbacSt f pEnd B byz G P x t u).phase = p)
    (hp1 : (dbacSt f pEnd B byz G P x (t + 1) u).phase = p + 1) :
    ∃ (S : Finset (Fin n)) (vals : Fin n → ℝ),
      S.card = dbacQuorum n f ∧
      (dbacSt f pEnd B byz G P x (t + 1) u).val = multisetMidTrim f (S.val.map vals) ∧
      ∀ w ∈ S, w ∉ B → ∃ t' ≤ t, p ≤ (dbacSt f pEnd B byz G P x t' w).phase ∧
        vals w = (dbacSt f pEnd B byz G P x t' w).val := by
  have hq : 1 < dbacQuorum n f := by rw [dbacQuorum_eq]; omega
  obtain ⟨_, _, hcard, _, hsrc, _, _⟩ := dbacSt_inv f pEnd B byz G P x hn2 t u
  rw [dbacSt_succ] at hp1 ⊢
  obtain ⟨_, _, hstay | hadv⟩ := dbacUpdate_spec f pEnd hq
    ((dbacSync n f pEnd P).byzInbox B byz G P t (dbacSt f pEnd B byz G P x t) u) _ hcard
  · omega
  · obtain ⟨_, _, _, _, _, R, rvals, hRcard, _, hRkeep, hRmem, hRval⟩ := hadv
    set S := R.image (P u).symm
    set vals : Fin n → ℝ := fun w => rvals (P u w)
    have hScard : S.card = dbacQuorum n f := by
      rw [Finset.card_image_of_injective _ (P u).symm.injective, hRcard]
    have hmap : S.val.map vals = R.val.map rvals := by
      have h1 : S.val = R.val.map (P u).symm := Finset.image_val_of_injOn
        (fun a _ b _ h => (P u).symm.injective h)
      rw [h1, Multiset.map_map]
      exact Multiset.map_congr rfl fun q _ => by simp [vals]
    refine ⟨S, vals, hScard, by rw [hmap, hRval], fun w hwS hwB => ?_⟩
    obtain ⟨q, hqR, rfl⟩ := Finset.mem_image.mp hwS
    rcases hRmem q hqR with hq0 | ⟨m, hm, hpm, hmv⟩
    · obtain ⟨t', ht', hph', hv'⟩ := hsrc q hq0 hwB
      exact ⟨t', ht', hp0 ▸ hph', by simp [vals, hRkeep q hq0, hv']⟩
    · have hsend := (dbacSync n f pEnd P).byzInbox_eq_some_of_honest B byz G P t
        (dbacSt f pEnd B byz G P x t) u q hm hwB
      rw [dbacSync_send] at hsend
      refine ⟨t, le_rfl, ?_, ?_⟩
      · rw [← hp0]; rw [hsend] at hpm; exact hpm
      · simp [vals, hmv, hsend]

/-! ### Repaired Theorem 4 (`thm:smallbac-termination`, `main.tex:626-633`) -/

/-- Phase progress of DBAC under fault-free `(T, ⌊(n + 3f) / 2⌋)`-dynaDegree: every fault-free
node reaches phase `≥ p` by round `p * T`. -/
theorem dbac_phase_progress (hn2 : 2 ≤ n) {T : ℕ}
    (hG : SatisfiesFaultFreeDynaDegree G B T ((n + 3 * f) / 2)) (p : ℕ) :
    ∀ u ∉ B, p ≤ (dbacSt f pEnd B byz G P x (p * T) u).phase := by
  have hq : 1 < dbacQuorum n f := by rw [dbacQuorum_eq]; omega
  induction p with
  | zero => intro u _; exact Nat.zero_le _
  | succ p ih =>
    intro u hu
    by_contra hlt
    push Not at hlt
    have hstart : p ≤ (dbacSt f pEnd B byz G P x (p * T) u).phase := ih u hu
    have hphase_eq : ∀ r, p * T ≤ r → r ≤ (p + 1) * T →
        (dbacSt f pEnd B byz G P x r u).phase = p := by
      intro r hr1 hr2
      have h1 := dbacSt_phase_mono f pEnd B byz G P x hn2 hr1 u
      have h2 := dbacSt_phase_mono f pEnd B byz G P x hn2 hr2 u
      omega
    set S := G.aggHonestInNeighbors B T (p * T) u
    have hScard : (n + 3 * f) / 2 ≤ S.card := hG.deg_ge (p * T) u hu
    have hsub : insert (P u u) (S.image (P u)) ⊆
        (dbacSt f pEnd B byz G P x ((p + 1) * T) u).received := by
      intro port hport
      rcases Finset.mem_insert.mp hport with rfl | hmem
      · exact (dbacSt_inv f pEnd B byz G P x hn2 ((p + 1) * T) u).2.1
      · obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨hwB, r, hr1, hr2, hadj⟩ := (G.mem_aggHonestInNeighbors B T (p * T) u w).mp hwS
        have hr1_le : r + 1 ≤ (p + 1) * T := by
          have : (p + 1) * T = p * T + T := by ring
          omega
        have hw_ph : p ≤ (dbacSt f pEnd B byz G P x r w).phase :=
          (ih w hwB).trans (dbacSt_phase_mono f pEnd B byz G P x hn2 hr1 w)
        have hpr : (dbacSt f pEnd B byz G P x r u).phase = p :=
          hphase_eq r hr1 (Nat.le_of_succ_le hr1_le)
        have hpr1 : (dbacSt f pEnd B byz G P x (r + 1) u).phase = p :=
          hphase_eq (r + 1) (Nat.le_succ_of_le hr1) hr1_le
        have hinbox : (dbacSync n f pEnd P).byzInbox B byz G P r
            (dbacSt f pEnd B byz G P x r) u (P u w) =
            some ⟨(dbacSt f pEnd B byz G P x r w).val,
              (dbacSt f pEnd B byz G P x r w).phase⟩ := by
          have h := (dbacSync n f pEnd P).byzInbox_of_honest_adj B byz G P r
            (dbacSt f pEnd B byz G P x r) hwB hadj
          simpa [dbacSync_send] using h
        have hin_r1 : P u w ∈ (dbacSt f pEnd B byz G P x (r + 1) u).received := by
          have hcard := (dbacSt_inv f pEnd B byz G P x hn2 r u).2.2.1
          rw [dbacSt_succ] at hpr1 ⊢
          obtain ⟨_, _, hstay | hadv⟩ := dbacUpdate_spec f pEnd hq
            ((dbacSync n f pEnd P).byzInbox B byz G P r (dbacSt f pEnd B byz G P x r) u) _ hcard
          · exact hstay.2.2.2.2.2.2 (P u w) _ hinbox (by rw [hpr]; exact hw_ph)
          · omega
        have hpT_le : p * T ≤ (p + 1) * T := Nat.mul_le_mul_right T (Nat.le_succ p)
        exact (dbacSt_stay_of_phase_eq f pEnd B byz G P x hn2 hr1_le u
          (by rw [hpr1, hphase_eq ((p + 1) * T) hpT_le le_rfl])).2 hin_r1
    have hu_not_img : P u u ∉ S.image (P u) := by
      intro hmem
      obtain ⟨w, hwS, hw_eq⟩ := Finset.mem_image.mp hmem
      have hwu : w = u := (P u).injective hw_eq
      subst hwu
      obtain ⟨_, r, _, _, hadj⟩ := (G.mem_aggHonestInNeighbors B T (p * T) w w).mp hwS
      exact G.irrefl r w hadj
    have hcard_ge : dbacQuorum n f ≤
        (dbacSt f pEnd B byz G P x ((p + 1) * T) u).received.card := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu_not_img,
        Finset.card_image_of_injective _ (P u).injective] at h1
      rw [dbacQuorum_eq]
      omega
    have hcard_lt := (dbacSt_inv f pEnd B byz G P x hn2 ((p + 1) * T) u).2.2.1
    omega

/-- **Repaired Theorem 4 (`thm:smallbac-termination`, `main.tex:626-633`)**: under fault-free
`(T, ⌊(n + 3f) / 2⌋)`-dynaDegree and `n ≥ 2`, every fault-free node terminates and outputs by
round `pEnd * T`. -/
theorem dbac_termination (hn2 : 2 ≤ n) {T : ℕ}
    (hG : SatisfiesFaultFreeDynaDegree G B T ((n + 3 * f) / 2)) (u : Fin n) (hu : u ∉ B) :
    ∃ v, (dbacSync n f pEnd P).output
      ((dbacSync n f pEnd P).byzState B byz G P x (pEnd * T) u) = some v := by
  have hph := dbac_phase_progress f pEnd B byz G P x hn2 hG pEnd u hu
  have hdec := (dbacSt_inv f pEnd B byz G P x hn2 (pEnd * T) u).2.2.2.2.2.1 hph
  rw [dbacSync_output]
  exact Option.isSome_iff_exists.mp hdec

/-! ### Definitions 8–10 (`def:k_t`), Remark 2 (`rmk:bac`), and Lemma 5 -/

/-- Earliest round at which node `u` reaches phase `≥ p` (equals `0` if `u` never reaches `p`). -/
noncomputable def dbacEntryRound (u : Fin n) (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, p ≤ (dbacSt f pEnd B byz G P x t u).phase then Nat.find h else 0

/-- The unique phase-`p` state value `v_u^p` of a fault-free node `u` (`main.tex:635-637`). -/
noncomputable def dbacPhaseVal (u : Fin n) (p : ℕ) : ℝ :=
  (dbacSt f pEnd B byz G P x (dbacEntryRound f pEnd B byz G P x u p) u).val

/-- Set of fault-free nodes in phase `≥ p` at the start of round `t` (`def:k_t`,
`main.tex:657-662`). -/
noncomputable def dbacNodesAt (t p : ℕ) : Finset (Fin n) := by
  classical
  exact Bᶜ.filter fun u => p ≤ (dbacSt f pEnd B byz G P x t u).phase

/-- **Definition 10 (`def:k_t`, `main.tex:659`)**: `k(t, p)` is the number of fault-free nodes in
phase `≥ p` at the start of round `t`. -/
noncomputable def dbacCount (t p : ℕ) : ℕ :=
  (dbacNodesAt f pEnd B byz G P x t p).card

/-- **Definition 10 (`def:k_t`, `main.tex:661`)**: `V_t^(p)` is the multiset of phase-`p` state
values of fault-free nodes in phase `≥ p` at the start of round `t`. -/
noncomputable def dbacMultisetAt (t p : ℕ) : Multiset ℝ :=
  (dbacNodesAt f pEnd B byz G P x t p).val.map (fun u => dbacPhaseVal f pEnd B byz G P x u p)

/-- Multiset `V^(p)` of phase-`p` state values of all fault-free nodes (`main.tex:635-637`). -/
noncomputable def dbacPhaseMultiset (p : ℕ) : Multiset ℝ :=
  Bᶜ.val.map (fun u => dbacPhaseVal f pEnd B byz G P x u p)

/-- Explicit formula for `dbacPhaseMultiset`. -/
theorem dbacPhaseMultiset_eq (p : ℕ) :
    dbacPhaseMultiset f pEnd B byz G P x p =
      Bᶜ.val.map (fun u => dbacPhaseVal f pEnd B byz G P x u p) := by rfl

/-- At `dbacEntryRound u p`, node `u` has exact phase `p` (whenever it ever reaches `p`). -/
theorem dbacEntryRound_phase_eq (hn2 : 2 ≤ n) {u : Fin n} {p : ℕ}
    (h : ∃ t, p ≤ (dbacSt f pEnd B byz G P x t u).phase) :
    (dbacSt f pEnd B byz G P x (dbacEntryRound f pEnd B byz G P x u p) u).phase = p := by
  classical
  simp only [dbacEntryRound, h, ↓reduceDIte]
  set t₀ := Nat.find h
  have ht₀ : p ≤ (dbacSt f pEnd B byz G P x t₀ u).phase := Nat.find_spec h
  cases ht₀_eq : t₀ with
  | zero =>
    have h0 : (dbacSt f pEnd B byz G P x 0 u).phase = 0 := by
      rw [dbacSt_zero, dbacReset_phase]
    rw [ht₀_eq] at ht₀
    omega
  | succ k =>
    have hlt : (dbacSt f pEnd B byz G P x k u).phase < p := by
      have hmin := Nat.find_min h (by omega : k < t₀)
      omega
    have hstep := (dbacSt_phase_step f pEnd B byz G P x hn2 k u).2
    rw [ht₀_eq] at ht₀
    omega

/-- Minimality of `dbacEntryRound u p`: if node `u` is in phase `≥ p` at round `t`, then
`dbacEntryRound u p ≤ t`. -/
theorem dbacEntryRound_le (u : Fin n) {p t : ℕ}
    (ht : p ≤ (dbacSt f pEnd B byz G P x t u).phase) :
    dbacEntryRound f pEnd B byz G P x u p ≤ t := by
  classical
  have h : ∃ t', p ≤ (dbacSt f pEnd B byz G P x t' u).phase := ⟨t, ht⟩
  simp only [dbacEntryRound, h, ↓reduceDIte]
  exact Nat.find_min' h ht

/-- Whenever node `u` is in phase `p` at round `t`, its state value equals `dbacPhaseVal u p`. -/
theorem dbacSt_val_eq_dbacPhaseVal (hn2 : 2 ≤ n) {t p : ℕ} {u : Fin n}
    (hp : (dbacSt f pEnd B byz G P x t u).phase = p) :
    (dbacSt f pEnd B byz G P x t u).val = dbacPhaseVal f pEnd B byz G P x u p := by
  have hle := dbacEntryRound_le f pEnd B byz G P x u hp.ge
  have heq := dbacEntryRound_phase_eq f pEnd B byz G P x hn2 ⟨t, hp.ge⟩
  exact (dbacSt_stay_of_phase_eq f pEnd B byz G P x hn2 hle u (heq.trans hp.symm)).1.symm

/-- Every node's phase-`0` value equals its initial input `x u`. -/
theorem dbacPhaseVal_zero (hn2 : 2 ≤ n) (u : Fin n) :
    dbacPhaseVal f pEnd B byz G P x u 0 = x u := by
  have h0 : (dbacSt f pEnd B byz G P x 0 u).phase = 0 := by
    rw [dbacSt_zero, dbacReset_phase]
  rw [← dbacSt_val_eq_dbacPhaseVal f pEnd B byz G P x hn2 h0, dbacSt_zero, dbacReset_val]

private lemma dbacSt_decided_eq_dbacPhaseVal (hn2 : 2 ≤ n) {t : ℕ} {u : Fin n} {d : ℝ}
    (hd : (dbacSt f pEnd B byz G P x t u).decided = some d) :
    d = dbacPhaseVal f pEnd B byz G P x u pEnd := by
  classical
  have hex : ∃ k, (dbacSt f pEnd B byz G P x k u).decided.isSome := ⟨t, by simp [hd]⟩
  set k₀ := Nat.find hex
  obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
  change (dbacSt f pEnd B byz G P x k₀ u).decided = some d₀ at hd₀
  have hk₀_le : k₀ ≤ t := Nat.find_min' hex (by simp [hd])
  have hd_eq : d₀ = d := by
    have hmono := (dbacSync n f pEnd P).byzState_output_mono B byz G P x hk₀_le u d₀
      (by rw [dbacSync_output]; exact hd₀)
    rw [dbacSync_output] at hmono
    change (dbacSt f pEnd B byz G P x t u).decided = some d₀ at hmono
    rw [hd] at hmono
    exact (Option.some.inj hmono).symm
  subst hd_eq
  have hq : 1 < dbacQuorum n f := by rw [dbacQuorum_eq]; omega
  cases hk₀ : k₀ with
  | zero =>
    rw [hk₀, dbacSt_zero, dbacReset_decided_none] at hd₀
    split_ifs at hd₀ with hp0
    · have hpEnd0 : pEnd = 0 := by omega
      subst hpEnd0
      rw [dbacPhaseVal_zero f 0 B byz G P x hn2 u]
      exact (Option.some.inj hd₀).symm
  | succ k =>
    have hprev_not : ¬ (dbacSt f pEnd B byz G P x k u).decided.isSome :=
      Nat.find_min hex (by omega : k < k₀)
    have hprev_none : (dbacSt f pEnd B byz G P x k u).decided = none :=
      Option.not_isSome_iff_eq_none.mp hprev_not
    have hprev_lt : (dbacSt f pEnd B byz G P x k u).phase < pEnd := by
      by_contra hge
      push Not at hge
      exact hprev_not ((dbacSt_inv f pEnd B byz G P x hn2 k u).2.2.2.2.2.1 hge)
    have hcard := (dbacSt_inv f pEnd B byz G P x hn2 k u).2.2.1
    rw [hk₀, dbacSt_succ] at hd₀
    obtain ⟨_, _, hstay | hadv⟩ := dbacUpdate_spec f pEnd hq
      ((dbacSync n f pEnd P).byzInbox B byz G P k (dbacSt f pEnd B byz G P x k) u) _ hcard
    · rw [hstay.2.2.1, hprev_none] at hd₀; simp at hd₀
    · obtain ⟨hp1, _, _, _, hd2, _⟩ := hadv
      rw [hd2 hprev_none] at hd₀
      split_ifs at hd₀ with hge
      · have hpeq : (dbacSt f pEnd B byz G P x (k + 1) u).phase = pEnd := by
          rw [dbacSt_succ, hp1]; omega
        rw [← dbacSt_val_eq_dbacPhaseVal f pEnd B byz G P x hn2 hpeq, dbacSt_succ]
        exact (Option.some.inj hd₀).symm

/-- **Remark 2 (`rmk:bac`, `main.tex:665-681`)**: all four structural properties of `k(t, p)`
and `V_t^(p)` (monotonicity in `t`, anti-monotonicity in `p`, initial values at `t = 0`, and
exhaustion at `tEnd = pEnd * T` under fault-free dynaDegree). -/
theorem dbac_remark_properties (hn2 : 2 ≤ n) {T : ℕ}
    (hG : SatisfiesFaultFreeDynaDegree G B T ((n + 3 * f) / 2)) :
    (∀ p t₁ t₂, t₁ ≤ t₂ →
      dbacCount f pEnd B byz G P x t₁ p ≤ dbacCount f pEnd B byz G P x t₂ p ∧
      dbacMultisetAt f pEnd B byz G P x t₁ p ≤ dbacMultisetAt f pEnd B byz G P x t₂ p) ∧
    (∀ t p q, p ≤ q →
      dbacCount f pEnd B byz G P x t q ≤ dbacCount f pEnd B byz G P x t p) ∧
    (dbacCount f pEnd B byz G P x 0 0 = Bᶜ.card ∧
      dbacMultisetAt f pEnd B byz G P x 0 0 = dbacPhaseMultiset f pEnd B byz G P x 0 ∧
      ∀ p, 0 < p → dbacCount f pEnd B byz G P x 0 p = 0 ∧
        dbacMultisetAt f pEnd B byz G P x 0 p = 0) ∧
    (∀ p ≤ pEnd,
      dbacCount f pEnd B byz G P x (pEnd * T) p = Bᶜ.card ∧
      dbacMultisetAt f pEnd B byz G P x (pEnd * T) p = dbacPhaseMultiset f pEnd B byz G P x p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p t₁ t₂ ht
    have hsub : dbacNodesAt f pEnd B byz G P x t₁ p ⊆ dbacNodesAt f pEnd B byz G P x t₂ p := by
      intro u hu
      simp only [dbacNodesAt, Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.trans (dbacSt_phase_mono f pEnd B byz G P x hn2 ht u)⟩
    exact ⟨Finset.card_le_card hsub, Multiset.map_le_map (Finset.val_le_iff.mpr hsub)⟩
  · intro t p q hpq
    refine Finset.card_le_card fun u hu => ?_
    simp only [dbacNodesAt, Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, hpq.trans hu.2⟩
  · have h0 : dbacNodesAt f pEnd B byz G P x 0 0 = Bᶜ := by
      ext u; simp [dbacNodesAt]
    refine ⟨by simp [dbacCount, h0], by simp [dbacMultisetAt, dbacPhaseMultiset, h0],
      fun p hp => ?_⟩
    have hemp : dbacNodesAt f pEnd B byz G P x 0 p = ∅ := by
      ext u
      simp only [dbacNodesAt, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
      intro _
      rw [dbacSt_zero, dbacReset_phase]
      exact hp
    simp [dbacCount, dbacMultisetAt, hemp]
  · intro p hp
    have hall : dbacNodesAt f pEnd B byz G P x (pEnd * T) p = Bᶜ := by
      ext u
      simp only [dbacNodesAt, Finset.mem_filter, and_iff_left_iff_imp]
      intro hu
      exact hp.trans (dbac_phase_progress f pEnd B byz G P x hn2 hG pEnd u
        (Finset.mem_compl.mp hu))
    simp [dbacCount, dbacMultisetAt, dbacPhaseMultiset, hall]

private lemma mem_mInterval_iff_Icc_bounds {S : Multiset ℝ} {y : ℝ} (hy : y ∈ mInterval S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≤ y ∧ y ≤ b := by
  have hS : S ≠ 0 := by
    intro h0; subst h0; rw [mInterval_zero] at hy; exact hy
  rw [mInterval_eq_Icc hS] at hy
  exact ⟨mMin S, mMin_mem hS, mMax S, mMax_mem hS, hy.1, hy.2⟩

/-- **Lemma 5 (`lem:BACR-weak-validity`, `eq:BAC-lem-validity`, `main.tex:688-718`)**:
for every round `t ≥ 0` and phases `0 ≤ p ≤ q`, `interval(V_t^(q)) ⊆ interval(V_t^(p))`
(proved using `Cslib.Distributed.ApproxAgreement.multisetMidTrim_map_mem_Icc`). -/
theorem dbac_weak_validity (hn2 : 2 ≤ n) (hB : B.card ≤ f) (hnf : 5 * f + 1 ≤ n)
    (t : ℕ) : ∀ p q : ℕ, p ≤ q →
    mInterval (dbacMultisetAt f pEnd B byz G P x t q) ⊆
      mInterval (dbacMultisetAt f pEnd B byz G P x t p) := by
  induction t with
  | zero =>
    intro p q hpq
    by_cases hq0 : q = 0
    · subst hq0
      have hp0 : p = 0 := by omega
      subst hp0
      exact Set.Subset.rfl
    · have hemp : dbacNodesAt f pEnd B byz G P x 0 q = ∅ := by
        ext u
        simp only [dbacNodesAt, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
        intro _
        rw [dbacSt_zero, dbacReset_phase]
        omega
      simp [dbacMultisetAt, hemp, mInterval_zero]
  | succ t ih =>
    have hstep_sub : ∀ p : ℕ,
        mInterval (dbacMultisetAt f pEnd B byz G P x (t + 1) (p + 1)) ⊆
          mInterval (dbacMultisetAt f pEnd B byz G P x t p) := by
      intro p
      apply mInterval_subset_of_forall_mem
      intro v hv
      obtain ⟨u, hu_val, rfl⟩ := Multiset.mem_map.mp hv
      have hu := Finset.mem_def.mpr hu_val
      simp only [dbacNodesAt, Finset.mem_filter, Finset.mem_compl] at hu
      obtain ⟨huB, hu_ph1⟩ := hu
      by_cases hprev : p + 1 ≤ (dbacSt f pEnd B byz G P x t u).phase
      · have hmem_t : dbacPhaseVal f pEnd B byz G P x u (p + 1) ∈
            dbacMultisetAt f pEnd B byz G P x t (p + 1) := by
          refine Multiset.mem_map.mpr ⟨u, Finset.mem_def.mp ?_, rfl⟩
          simp only [dbacNodesAt, Finset.mem_filter, Finset.mem_compl]
          exact ⟨huB, hprev⟩
        exact ih p (p + 1) (Nat.le_succ p) (mem_mInterval_of_mem hmem_t)
      · have hstep_u := (dbacSt_phase_step f pEnd B byz G P x hn2 t u).2
        have hph0 : (dbacSt f pEnd B byz G P x t u).phase = p := by omega
        have hph1 : (dbacSt f pEnd B byz G P x (t + 1) u).phase = p + 1 := by omega
        obtain ⟨S, vals, hScard, hval1, hsrc⟩ :=
          dbacSt_advance_quorum f pEnd B byz G P x hn2 hph0 hph1
        have hval_eq : dbacPhaseVal f pEnd B byz G P x u (p + 1) =
            multisetMidTrim f (S.val.map vals) := by
          rw [← dbacSt_val_eq_dbacPhaseVal f pEnd B byz G P x hn2 hph1, hval1]
        have hVtp_ne : dbacMultisetAt f pEnd B byz G P x t p ≠ 0 := by
          have hu_mem : dbacPhaseVal f pEnd B byz G P x u p ∈
              dbacMultisetAt f pEnd B byz G P x t p := by
            refine Multiset.mem_map.mpr ⟨u, Finset.mem_def.mp ?_, rfl⟩
            simp only [dbacNodesAt, Finset.mem_filter, Finset.mem_compl]
            exact ⟨huB, hph0.ge⟩
          intro h0; simp [h0] at hu_mem
        rw [hval_eq, mInterval_eq_Icc hVtp_ne]
        refine multisetMidTrim_map_mem_Icc (F := B) (S := S) hB ?_ fun w hwS hwB => ?_
        · rw [hScard, dbacQuorum_eq]; omega
        · obtain ⟨t', ht', hpw, hvw⟩ := hsrc w hwS hwB
          set q := (dbacSt f pEnd B byz G P x t' w).phase
          have hmem_t : vals w ∈ dbacMultisetAt f pEnd B byz G P x t q := by
            refine Multiset.mem_map.mpr ⟨w, Finset.mem_def.mp ?_, ?_⟩
            · simp only [dbacNodesAt, Finset.mem_filter, Finset.mem_compl]
              exact ⟨hwB, dbacSt_phase_mono f pEnd B byz G P x hn2 ht' w⟩
            · rw [hvw, dbacSt_val_eq_dbacPhaseVal f pEnd B byz G P x hn2 rfl]
          have hin := ih p q hpw (mem_mInterval_of_mem hmem_t)
          rwa [mInterval_eq_Icc hVtp_ne] at hin
    have hstep1 : ∀ p : ℕ,
        mInterval (dbacMultisetAt f pEnd B byz G P x (t + 1) (p + 1)) ⊆
          mInterval (dbacMultisetAt f pEnd B byz G P x (t + 1) p) := by
      intro p
      refine (hstep_sub p).trans (mInterval_mono fun v hv => ?_)
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hv
      have hu' := Finset.mem_def.mpr hu
      simp only [dbacNodesAt, Finset.mem_filter] at hu'
      refine Multiset.mem_map.mpr ⟨u, Finset.mem_def.mp ?_, rfl⟩
      simp only [dbacNodesAt, Finset.mem_filter]
      exact ⟨hu'.1, hu'.2.trans (dbacSt_phase_step f pEnd B byz G P x hn2 t u).1⟩
    intro p q hpq
    induction hpq with
    | refl => exact Set.Subset.rfl
    | @step k _ ihk => exact (hstep1 k).trans ihk

/-- **Validity of DBAC (`main.tex:721-724`)**: every fault-free output of DBAC lies in the convex
hull of the fault-free initial inputs. -/
theorem dbac_validity (hn2 : 2 ≤ n) (hB : B.card ≤ f) (hnf : 5 * f + 1 ≤ n)
    {lo hi : ℝ} (hx : ∀ k ∉ B, x k ∈ Set.Icc lo hi)
    {u : Fin n} (hu : u ∉ B) {t : ℕ} {d : ℝ}
    (hd : (dbacSync n f pEnd P).output
      ((dbacSync n f pEnd P).byzState B byz G P x t u) = some d) :
    d ∈ Set.Icc lo hi := by
  rw [dbacSync_output] at hd
  have hp_ge : pEnd ≤ (dbacSt f pEnd B byz G P x t u).phase :=
    (dbacSt_inv f pEnd B byz G P x hn2 t u).2.2.2.2.2.2 d hd
  have hd_eq := dbacSt_decided_eq_dbacPhaseVal f pEnd B byz G P x hn2 hd
  have hmem_t : d ∈ dbacMultisetAt f pEnd B byz G P x t pEnd := by
    refine Multiset.mem_map.mpr ⟨u, Finset.mem_def.mp ?_, hd_eq.symm⟩
    simp only [dbacNodesAt, Finset.mem_filter, Finset.mem_compl]
    exact ⟨hu, hp_ge⟩
  have hin0 := dbac_weak_validity f pEnd B byz G P x hn2 hB hnf t 0 pEnd (Nat.zero_le _)
    (mem_mInterval_of_mem hmem_t)
  obtain ⟨a, ha, b, hb, had, hdb⟩ := mem_mInterval_iff_Icc_bounds hin0
  obtain ⟨ua, hua, rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨ub, hub, rfl⟩ := Multiset.mem_map.mp hb
  have hua' := Finset.mem_def.mpr hua
  have hub' := Finset.mem_def.mpr hub
  simp only [dbacNodesAt, Finset.mem_filter, Finset.mem_compl] at hua' hub'
  rw [dbacPhaseVal_zero f pEnd B byz G P x hn2 ua] at had
  rw [dbacPhaseVal_zero f pEnd B byz G P x hn2 ub] at hdb
  exact ⟨(hx ua hua'.1).1.trans had, hdb.trans (hx ub hub'.1).2⟩

/-! ### Definition 11, Repaired Lemma 6 (`lem:BACR-agreement`), and Theorem 7 -/

/-- **Definition 11 (`main.tex:742-748`)**: lower bounding sequence `a_k` starting from pivot `wp`,
`a_0 = wp`, `a_{k+1} = (a_k + w₁) / 2`. -/
noncomputable def dbacSeqA (w₁ wp : ℝ) : ℕ → ℝ
  | 0 => wp
  | k + 1 => (dbacSeqA w₁ wp k + w₁) / 2

/-- **Definition 11 (`main.tex:742-748`)**: upper bounding sequence `A_k` starting from pivot `wp`,
`A_0 = wp`, `A_{k+1} = (A_k + wh) / 2`. -/
noncomputable def dbacSeqB (wh wp : ℝ) : ℕ → ℝ
  | 0 => wp
  | k + 1 => (dbacSeqB wh wp k + wh) / 2

/-- Base step of `dbacSeqA`. -/
@[simp] theorem dbacSeqA_zero (w₁ wp : ℝ) : dbacSeqA w₁ wp 0 = wp := by rfl

/-- Recursive step of `dbacSeqA`. -/
@[simp] theorem dbacSeqA_succ (w₁ wp : ℝ) (k : ℕ) :
    dbacSeqA w₁ wp (k + 1) = (dbacSeqA w₁ wp k + w₁) / 2 := by rfl

/-- Base step of `dbacSeqB`. -/
@[simp] theorem dbacSeqB_zero (wh wp : ℝ) : dbacSeqB wh wp 0 = wp := by rfl

/-- Recursive step of `dbacSeqB`. -/
@[simp] theorem dbacSeqB_succ (wh wp : ℝ) (k : ℕ) :
    dbacSeqB wh wp (k + 1) = (dbacSeqB wh wp k + wh) / 2 := by rfl

/-- Closed form of `dbacSeqA`. -/
theorem dbacSeqA_closed_form (w₁ wp : ℝ) (k : ℕ) :
    dbacSeqA w₁ wp k = w₁ + (2 : ℝ)⁻¹ ^ k * (wp - w₁) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [dbacSeqA_succ, ih, pow_succ']; ring

/-- Closed form of `dbacSeqB`. -/
theorem dbacSeqB_closed_form (wh wp : ℝ) (k : ℕ) :
    dbacSeqB wh wp k = wh + (2 : ℝ)⁻¹ ^ k * (wp - wh) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [dbacSeqB_succ, ih, pow_succ']; ring

/-- Bounds `w₁ ≤ dbacSeqA w₁ wp k ≤ wp` when `w₁ ≤ wp`. -/
theorem dbacSeqA_bounds {w₁ wp : ℝ} (h : w₁ ≤ wp) (k : ℕ) :
    w₁ ≤ dbacSeqA w₁ wp k ∧ dbacSeqA w₁ wp k ≤ wp := by
  rw [dbacSeqA_closed_form]
  have hpow_pos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
  have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  constructor <;> nlinarith

/-- Bounds `wp ≤ dbacSeqB wh wp k ≤ wh` when `wp ≤ wh`. -/
theorem dbacSeqB_bounds {wh wp : ℝ} (h : wp ≤ wh) (k : ℕ) :
    wp ≤ dbacSeqB wh wp k ∧ dbacSeqB wh wp k ≤ wh := by
  rw [dbacSeqB_closed_form]
  have hpow_pos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
  have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  constructor <;> nlinarith

/-- Exact width formula `A_k - a_k = (1 - 2^{-k})(w_h - w₁)`. -/
theorem dbacSeqB_sub_dbacSeqA (w₁ wp wh : ℝ) (k : ℕ) :
    dbacSeqB wh wp k - dbacSeqA w₁ wp k = (1 - (2 : ℝ)⁻¹ ^ k) * (wh - w₁) := by
  rw [dbacSeqA_closed_form, dbacSeqB_closed_form]
  ring

/-- Number of fault-free nodes that reach phase `p + 1` strictly before node `u`. -/
noncomputable def dbacStrictRank (p : ℕ) (u : Fin n) : ℕ := by
  classical
  exact (Bᶜ.filter fun w =>
    dbacEntryRound f pEnd B byz G P x w (p + 1) <
      dbacEntryRound f pEnd B byz G P x u (p + 1)).card

/-- Characterization of `dbacStrictRank = 0`: node `u` is among the first fault-free nodes to
enter phase `p + 1`. -/
theorem dbacStrictRank_eq_zero_iff (p : ℕ) (u : Fin n) :
    dbacStrictRank f pEnd B byz G P x p u = 0 ↔
      ∀ w ∉ B, dbacEntryRound f pEnd B byz G P x u (p + 1) ≤
        dbacEntryRound f pEnd B byz G P x w (p + 1) := by
  classical
  simp only [dbacStrictRank, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_compl,
    not_lt]

private lemma countP_map_finset {α β : Type*} (S : Finset α) (g : α → β)
    (P : β → Prop) [DecidablePred P] [DecidablePred fun a => P (g a)] :
    (S.val.map g).countP P = (S.filter fun a => P (g a)).card := by
  rw [Multiset.countP_map, Finset.card_def, Finset.filter_val]
  convert rfl

private lemma dbac_midTrim_contraction_step {S : Finset (Fin n)} {vals : Fin n → ℝ}
    {V : Multiset ℝ} {f' : ℕ} (hB : B.card ≤ f') (hnf : 5 * f' + 1 ≤ n)
    (hVcard_eq : V.card = Bᶜ.card) (hScard : S.card = dbacQuorum n f')
    {w₁ wp wh a A : ℝ} (hVcard_ge : n - f' ≤ V.card)
    (hw₁_eq : w₁ = (mSort V)[0]'(by rw [length_mSort]; omega))
    (hwp_eq : wp = (mSort V)[(n - f') / 2]'(by rw [length_mSort]; omega))
    (hwh_eq : wh = (mSort V)[V.card - 1]'(by rw [length_mSort]; omega))
    (ha_bounds : w₁ ≤ a ∧ a ≤ wp) (hA_bounds : wp ≤ A ∧ A ≤ wh)
    (g : Fin n → ℝ) (hVg : V = Bᶜ.val.map g)
    (hhon : ∀ w ∈ S, w ∉ B → vals w = g w ∨ vals w ∈ Set.Icc a A) :
    multisetMidTrim f' (S.val.map vals) ∈ Set.Icc ((a + w₁) / 2) ((A + wh) / 2) := by
  classical
  have hlen : (mSort V).length = V.card := length_mSort V
  have hB_add_V : B.card + V.card = n := by
    rw [hVcard_eq, Finset.card_compl, Fintype.card_fin]
    have : B.card ≤ n := (Finset.card_le_univ B).trans (by simp); omega
  set M := S.val.map vals
  have hMcard : M.card = dbacQuorum n f' := by simp [M, hScard]
  have h2f : 2 * f' < M.card := by rw [hMcard, dbacQuorum_eq]; omega
  have hMlen : (mSort M).length = M.card := length_mSort M
  have hsplit_card : ∀ (Q : Fin n → Prop) [DecidablePred Q],
      (S.filter Q).card ≤ (S ∩ B).card + ((S \ B).filter Q).card := fun Q _ => by
    refine (Finset.card_le_card fun w hw => ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_filter] at hw
    by_cases hwB : w ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw.1, hwB⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1, hwB⟩, hw.2⟩)
  have hmemV : ∀ w ∉ B, g w ∈ V := fun w hwB => by
    rw [hVg]; exact Multiset.mem_map.mpr ⟨w, Finset.mem_def.mp (Finset.mem_compl.mpr hwB), rfl⟩
  have hcnt_lt_w1 : M.countP (fun y => y < w₁) ≤ f' := by
    rw [countP_map_finset]
    refine (Finset.card_le_card fun w hw => ?_).trans hB
    simp only [Finset.mem_filter] at hw; by_contra hwB
    rcases hhon w hw.1 hwB with hvw | hIcc
    · have hw1_min := hw₁_eq.trans (mSort_zero_eq_mMin (by omega))
      linarith [mMin_le_of_mem (hmemV w hwB), hw1_min, hvw, hw.2]
    · linarith [ha_bounds.1, hIcc.1, hw.2]
  have hcnt_lt_a : M.countP (fun y => y < a) ≤ M.card - 1 - f' := by
    rw [countP_map_finset]
    have hsp := hsplit_card (fun w => vals w < a)
    have hSB : (S ∩ B).card ≤ f' := (Finset.card_le_card Finset.inter_subset_right).trans hB
    have hSH : ((S \ B).filter fun w => vals w < a).card ≤ (n - f') / 2 := by
      have hsubV : ((S \ B).filter fun w => vals w < a) ⊆ Bᶜ.filter fun w => g w < wp := by
        intro w hw; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_compl] at hw ⊢
        rcases hhon w hw.1.1 hw.1.2 with hvw | hIcc
        · exact ⟨hw.1.2, by linarith [hvw, hw.2, ha_bounds.2]⟩
        · linarith [hIcc.1, hw.2]
      have hle := countP_lt_mSort_getElem_le V (k := (n - f') / 2) (by omega)
      rw [← hwp_eq, hVg, countP_map_finset] at hle
      exact (Finset.card_le_card hsubV).trans hle
    rw [hMcard, dbacQuorum_eq]; omega
  have hcnt_gt_wh : M.countP (fun y => wh < y) ≤ f' := by
    rw [countP_map_finset]
    refine (Finset.card_le_card fun w hw => ?_).trans hB
    simp only [Finset.mem_filter] at hw; by_contra hwB
    rcases hhon w hw.1 hwB with hvw | hIcc
    · have hwh_max : wh = mMax V := by
        rw [hwh_eq]; simpa [hlen] using mSort_last_eq_mMax (S := V) (by omega)
      linarith [le_mMax_of_mem (hmemV w hwB), hwh_max, hvw, hw.2]
    · linarith [hA_bounds.2, hIcc.2, hw.2]
  have hcnt_gt_A : M.countP (fun y => A < y) ≤ M.card - 1 - f' := by
    rw [countP_map_finset]
    have hsp := hsplit_card (fun w => A < vals w)
    have hSB : (S ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    have hSH : ((S \ B).filter fun w => A < vals w).card ≤ V.card - 1 - (n - f') / 2 := by
      have hsubV : ((S \ B).filter fun w => A < vals w) ⊆ Bᶜ.filter fun w => wp < g w := by
        intro w hw; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_compl] at hw ⊢
        rcases hhon w hw.1.1 hw.1.2 with hvw | hIcc
        · exact ⟨hw.1.2, by linarith [hvw, hw.2, hA_bounds.1]⟩
        · linarith [hIcc.2, hw.2]
      have hVcnt : (Bᶜ.filter fun w => wp < g w).card = V.countP (fun y => wp < y) := by
        rw [hVg, countP_map_finset]
      have hle := countP_gt_mSort_getElem_le V (k := (n - f') / 2) (by omega)
      rw [← hwp_eq] at hle
      exact (Finset.card_le_card hsubV).trans (hVcnt ▸ hle)
    rw [hMcard, dbacQuorum_eq]; omega
  have hlo1 : w₁ ≤ (mSort M)[f']'(by omega) := le_mSort_getElem_of_countP_lt (by omega) hcnt_lt_w1
  have hlo2 : a ≤ (mSort M)[M.card - 1 - f']'(by omega) :=
    le_mSort_getElem_of_countP_lt (by omega) hcnt_lt_a
  have hhi1 : (mSort M)[f']'(by omega) ≤ A := mSort_getElem_le_of_countP_gt (by omega) hcnt_gt_A
  have hhi2 : (mSort M)[M.card - 1 - f']'(by omega) ≤ wh :=
    mSort_getElem_le_of_countP_gt (by omega) (by omega)
  rw [multisetMidTrim_eq_mSort_endpoints h2f]
  exact ⟨by linarith, by linarith⟩

private lemma dbac_entryRound_quorum (hn2 : 2 ≤ n) {T : ℕ}
    (hG : SatisfiesFaultFreeDynaDegree G B T ((n + 3 * f) / 2)) {p : ℕ} {u : Fin n} (hu : u ∉ B) :
    ∃ (t : ℕ) (S : Finset (Fin n)) (vals : Fin n → ℝ),
      dbacEntryRound f pEnd B byz G P x u (p + 1) = t + 1 ∧
      S.card = dbacQuorum n f ∧
      dbacPhaseVal f pEnd B byz G P x u (p + 1) = multisetMidTrim f (S.val.map vals) ∧
      ∀ w ∈ S, w ∉ B → ∃ t' ≤ t, p ≤ (dbacSt f pEnd B byz G P x t' w).phase ∧
        vals w = (dbacSt f pEnd B byz G P x t' w).val := by
  have hu_reach : ∃ t, p + 1 ≤ (dbacSt f pEnd B byz G P x t u).phase :=
    ⟨(p + 1) * T, dbac_phase_progress f pEnd B byz G P x hn2 hG (p + 1) u hu⟩
  set tu := dbacEntryRound f pEnd B byz G P x u (p + 1)
  have htu_ph : (dbacSt f pEnd B byz G P x tu u).phase = p + 1 :=
    dbacEntryRound_phase_eq f pEnd B byz G P x hn2 hu_reach
  have htu_pos : 0 < tu := by
    by_contra h0
    have : tu = 0 := by omega
    rw [this, dbacSt_zero, dbacReset_phase] at htu_ph
    omega
  set t := tu - 1
  have htu_eq : tu = t + 1 := by omega
  have hph0 : (dbacSt f pEnd B byz G P x t u).phase = p := by
    have hlt : (dbacSt f pEnd B byz G P x t u).phase < p + 1 := by
      by_contra hge
      push Not at hge
      have hle := dbacEntryRound_le f pEnd B byz G P x u hge
      omega
    have hstep := (dbacSt_phase_step f pEnd B byz G P x hn2 t u).2
    rw [htu_eq] at htu_ph
    omega
  obtain ⟨S, vals, hScard, hval1, hsrc⟩ :=
    dbacSt_advance_quorum f pEnd B byz G P x hn2 hph0 (htu_eq ▸ htu_ph)
  refine ⟨t, S, vals, htu_eq, hScard, ?_, hsrc⟩
  change (dbacSt f pEnd B byz G P x tu u).val = _
  rw [htu_eq, hval1]

/-- **Repaired Lemma 6 (`lem:BACR-agreement`, `eq:BAC-thm-agreement`, `main.tex:765-858`)**:
with `n ≥ 5f + 1` and the median-aligned initial pivot `wp = (mSort V^(p))[⌊(n - f) / 2⌋]`
(which equals `w_{2f+1}^p` when `n = 5f + 1` and repairs the `n ≥ 5f + 3` discrepancy
demonstrated in `dbac_lemma6_counterexample_literal_pivot`), every fault-free node `u ∉ B` with
strict chronological rank `≤ k` satisfies `v_u^{p+1} ∈ [a_{k+1}^p, A_{k+1}^p]`. -/
theorem dbac_agreement_bounds (hn2 : 2 ≤ n) {T : ℕ} (hB : B.card ≤ f) (hnf : 5 * f + 1 ≤ n)
    (hG : SatisfiesFaultFreeDynaDegree G B T ((n + 3 * f) / 2)) (p : ℕ) :
    let V := dbacPhaseMultiset f pEnd B byz G P x p
    have hVcard : n - f ≤ V.card := by
      simp only [V, dbacPhaseMultiset, Multiset.card_map, ← Finset.card_def, Finset.card_compl,
        Fintype.card_fin]
      omega
    have hlen : (mSort V).length = V.card := length_mSort V
    let w₁ := (mSort V)[0]'(by omega)
    let wp := (mSort V)[(n - f) / 2]'(by omega)
    let wh := (mSort V)[V.card - 1]'(by omega)
    ∀ k : ℕ, ∀ u ∉ B, dbacStrictRank f pEnd B byz G P x p u ≤ k →
      dbacPhaseVal f pEnd B byz G P x u (p + 1) ∈
        Set.Icc (dbacSeqA w₁ wp (k + 1)) (dbacSeqB wh wp (k + 1)) := by
  intro V hVcard hlen w₁ wp wh
  have hw₁_le_wp : w₁ ≤ wp := mSort_getElem_mono V (by omega) (by omega) (Nat.zero_le _)
  have hwp_le_wh : wp ≤ wh := mSort_getElem_mono V (by omega) (by omega) (by omega)
  have hV_card_eq : V.card = Bᶜ.card := by simp [V, dbacPhaseMultiset]
  intro k
  induction k with
  | zero =>
    intro u hu hrank
    obtain ⟨t, S, vals, htu_eq, hScard, hval_eq, hsrc⟩ :=
      dbac_entryRound_quorum f pEnd B byz G P x hn2 hG hu
    rw [hval_eq, dbacSeqA_succ, dbacSeqA_zero, dbacSeqB_succ, dbacSeqB_zero]
    refine dbac_midTrim_contraction_step B hB hnf hV_card_eq hScard hVcard
      rfl rfl rfl ⟨hw₁_le_wp, le_rfl⟩ ⟨le_rfl, hwp_le_wh⟩
      (fun w => dbacPhaseVal f pEnd B byz G P x w p) rfl fun w hwS hwB => Or.inl ?_
    obtain ⟨t', ht', hpw, hvw⟩ := hsrc w hwS hwB
    have hpw_le : (dbacSt f pEnd B byz G P x t' w).phase ≤ p := by
      by_contra hgt
      push Not at hgt
      have hw_le := dbacEntryRound_le f pEnd B byz G P x w
        (by omega : p + 1 ≤ (dbacSt f pEnd B byz G P x t' w).phase)
      have hrank0 : dbacStrictRank f pEnd B byz G P x p u = 0 := by omega
      have hle_u := (dbacStrictRank_eq_zero_iff f pEnd B byz G P x p u).mp hrank0 w hwB
      omega
    have hpw_eq : (dbacSt f pEnd B byz G P x t' w).phase = p := by omega
    rw [hvw, dbacSt_val_eq_dbacPhaseVal f pEnd B byz G P x hn2 hpw_eq]
  | succ k ih =>
    intro u hu hrank
    obtain ⟨t, S, vals, htu_eq, hScard, hval_eq, hsrc⟩ :=
      dbac_entryRound_quorum f pEnd B byz G P x hn2 hG hu
    set ak := dbacSeqA w₁ wp (k + 1)
    set Ak := dbacSeqB wh wp (k + 1)
    rw [hval_eq, dbacSeqA_succ, dbacSeqB_succ]
    refine dbac_midTrim_contraction_step B hB hnf hV_card_eq hScard hVcard
      rfl rfl rfl (dbacSeqA_bounds hw₁_le_wp (k + 1)) (dbacSeqB_bounds hwp_le_wh (k + 1))
      (fun w => dbacPhaseVal f pEnd B byz G P x w p) rfl fun w hwS hwB => ?_
    obtain ⟨t', ht', hpw, hvw⟩ := hsrc w hwS hwB
    set q := (dbacSt f pEnd B byz G P x t' w).phase
    rcases hpw.eq_or_lt with hqp | hqgt
    · left
      rw [hvw, dbacSt_val_eq_dbacPhaseVal f pEnd B byz G P x hn2 hqp.symm]
    · right
      have hmem_q : vals w ∈ dbacMultisetAt f pEnd B byz G P x t q := by
        refine Multiset.mem_map.mpr ⟨w, Finset.mem_def.mp ?_, ?_⟩
        · simp only [dbacNodesAt, Finset.mem_filter, Finset.mem_compl]
          exact ⟨hwB, dbacSt_phase_mono f pEnd B byz G P x hn2 ht' w⟩
        · rw [hvw, dbacSt_val_eq_dbacPhaseVal f pEnd B byz G P x hn2 rfl]
      have hin_p1 := dbac_weak_validity f pEnd B byz G P x hn2 hB hnf t (p + 1) q (by omega)
        (mem_mInterval_of_mem hmem_q)
      have hall_in : ∀ y ∈ dbacMultisetAt f pEnd B byz G P x t (p + 1), y ∈ Set.Icc ak Ak := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
        have hz' := Finset.mem_def.mpr hz
        simp only [dbacNodesAt, Finset.mem_filter, Finset.mem_compl] at hz'
        have hz_lt : dbacEntryRound f pEnd B byz G P x z (p + 1) <
            dbacEntryRound f pEnd B byz G P x u (p + 1) := by
          have := dbacEntryRound_le f pEnd B byz G P x z hz'.2
          omega
        classical
        have hsub_rk : (Bᶜ.filter fun v =>
            dbacEntryRound f pEnd B byz G P x v (p + 1) <
              dbacEntryRound f pEnd B byz G P x z (p + 1)) ⊂
            (Bᶜ.filter fun v =>
              dbacEntryRound f pEnd B byz G P x v (p + 1) <
                dbacEntryRound f pEnd B byz G P x u (p + 1)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun v hv => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter] at hv ⊢
            exact ⟨hv.1, hv.2.trans hz_lt⟩
          · have hz_in : z ∈ Bᶜ.filter (fun v =>
                dbacEntryRound f pEnd B byz G P x v (p + 1) <
                  dbacEntryRound f pEnd B byz G P x u (p + 1)) := by
              simp only [Finset.mem_filter, Finset.mem_compl]
              exact ⟨hz'.1, hz_lt⟩
            rw [← heq] at hz_in
            simp at hz_in
        have hrz : dbacStrictRank f pEnd B byz G P x p z ≤ k := by
          have hlt_card := Finset.card_lt_card hsub_rk
          change dbacStrictRank f pEnd B byz G P x p z <
            dbacStrictRank f pEnd B byz G P x p u at hlt_card
          omega
        exact ih z hz'.1 hrz
      obtain ⟨a, ha, b, hb, hav, hvb⟩ := mem_mInterval_iff_Icc_bounds hin_p1
      exact ⟨(hall_in a ha).1.trans hav, hvb.trans (hall_in b hb).2⟩

/-- **Convergence rate of DBAC (`main.tex:866-872`)**: Algorithm DBAC has convergence rate
`1 - 2^{-n}` under fault-free `(T, ⌊(n + 3f) / 2⌋)`-dynaDegree and `n ≥ 5f + 1`. -/
theorem dbac_convergence_rate (hn2 : 2 ≤ n) {T : ℕ} (hB : B.card ≤ f) (hnf : 5 * f + 1 ≤ n)
    (hG : SatisfiesFaultFreeDynaDegree G B T ((n + 3 * f) / 2)) :
    HasConvergenceRate (fun p => dbacPhaseMultiset f pEnd B byz G P x p)
      (1 - (2 : ℝ)⁻¹ ^ n) := by
  refine ⟨⟨(one_sub_two_inv_pow_pos (by omega)).le, (one_sub_two_inv_pow_lt_one n).le⟩,
    fun p => ?_⟩
  set V := dbacPhaseMultiset f pEnd B byz G P x p
  have hVcard : n - f ≤ V.card := by
    simp only [V, dbacPhaseMultiset, Multiset.card_map, ← Finset.card_def, Finset.card_compl,
      Fintype.card_fin]
    omega
  have hlen : (mSort V).length = V.card := length_mSort V
  set w₁ := (mSort V)[0]'(by omega)
  set wp := (mSort V)[(n - f) / 2]'(by omega)
  set wh := (mSort V)[V.card - 1]'(by omega)
  have hw₁_le_wp : w₁ ≤ wp := mSort_getElem_mono V (by omega) (by omega) (Nat.zero_le _)
  have hwp_le_wh : wp ≤ wh := mSort_getElem_mono V (by omega) (by omega) (by omega)
  have hbounds := dbac_agreement_bounds f pEnd B byz G P x hn2 hB hnf hG p
  have hall : ∀ y ∈ dbacPhaseMultiset f pEnd B byz G P x (p + 1),
      y ∈ Set.Icc (dbacSeqA w₁ wp n) (dbacSeqB wh wp n) := by
    intro y hy
    obtain ⟨u, hu_val, rfl⟩ := Multiset.mem_map.mp hy
    have hu : u ∉ B := Finset.mem_compl.mp (Finset.mem_def.mpr hu_val)
    have hrank_lt : dbacStrictRank f pEnd B byz G P x p u < n := by
      classical
      have hsub : (Bᶜ.filter fun w =>
          dbacEntryRound f pEnd B byz G P x w (p + 1) <
            dbacEntryRound f pEnd B byz G P x u (p + 1)) ⊆ Finset.univ.erase u := by
        intro w hw
        simp only [Finset.mem_filter] at hw
        exact Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ w⟩
      have hlt := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin] at hlt
      change (Bᶜ.filter _).card < n
      omega
    have hin := hbounds (n - 1) u hu (by omega)
    have hn1 : n - 1 + 1 = n := by omega
    simpa only [hn1] using hin
  have hab : dbacSeqA w₁ wp n ≤ dbacSeqB wh wp n :=
    (dbacSeqA_bounds hw₁_le_wp n).2.trans (dbacSeqB_bounds hwp_le_wh n).1
  have hrng := mRange_le_of_subset_Icc hab hall
  rw [dbacSeqB_sub_dbacSeqA] at hrng
  have hmin : w₁ = mMin V := mSort_zero_eq_mMin (by omega)
  have hmax : wh = mMax V := by simpa [hlen] using mSort_last_eq_mMax (S := V) (by omega)
  rw [mRange_eq_sub V, ← hmin, ← hmax]
  exact hrng

/-- **Theorem 7 (`main.tex:861-880`, `eq:p-end-byz`)**: Algorithm DBAC with
`pEnd = ⌈log(ε) / log(1 - 2^{-n})⌉` satisfies `ε`-agreement under fault-free
`(T, ⌊(n + 3f) / 2⌋)`-dynaDegree and `n ≥ 5f + 1`. -/
theorem dbac_eps_agreement (hn2 : 2 ≤ n) {T : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hB : B.card ≤ f) (hnf : 5 * f + 1 ≤ n)
    (hG : SatisfiesFaultFreeDynaDegree G B T ((n + 3 * f) / 2))
    (hx : ∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1)
    {u v : Fin n} (hu : u ∉ B) (hv : v ∉ B) {t₁ t₂ : ℕ} {d₁ d₂ : ℝ}
    (hd₁ : (dbacSync n f (dbacPend n ε) P).output
      ((dbacSync n f (dbacPend n ε) P).byzState B byz G P x t₁ u) = some d₁)
    (hd₂ : (dbacSync n f (dbacPend n ε) P).output
      ((dbacSync n f (dbacPend n ε) P).byzState B byz G P x t₂ v) = some d₂) :
    |d₁ - d₂| ≤ ε := by
  have hrate := dbac_convergence_rate f (dbacPend n ε) B byz G P x hn2 hB hnf hG
  have hrng_p := mRange_le_pow_mul_of_hasConvergenceRate hrate (dbacPend n ε)
  have hrng0 : mRange (dbacPhaseMultiset f (dbacPend n ε) B byz G P x 0) ≤ 1 := by
    have h := mRange_le_of_subset_Icc
      (S := dbacPhaseMultiset f (dbacPend n ε) B byz G P x 0)
      (a := (0 : ℝ)) (b := 1) (by norm_num) (fun y hy => by
        obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy
        rw [dbacPhaseVal_zero f (dbacPend n ε) B byz G P x hn2 k]
        exact hx k (Finset.mem_compl.mp (Finset.mem_def.mpr hk)))
    linarith
  rw [dbacSync_output] at hd₁ hd₂
  have hd₁_eq := dbacSt_decided_eq_dbacPhaseVal f (dbacPend n ε) B byz G P x hn2 hd₁
  have hd₂_eq := dbacSt_decided_eq_dbacPhaseVal f (dbacPend n ε) B byz G P x hn2 hd₂
  have hmem₁ : d₁ ∈ dbacPhaseMultiset f (dbacPend n ε) B byz G P x (dbacPend n ε) :=
    Multiset.mem_map.mpr ⟨u, Finset.mem_def.mp (Finset.mem_compl.mpr hu), hd₁_eq.symm⟩
  have hmem₂ : d₂ ∈ dbacPhaseMultiset f (dbacPend n ε) B byz G P x (dbacPend n ε) :=
    Multiset.mem_map.mpr ⟨v, Finset.mem_def.mp (Finset.mem_compl.mpr hv), hd₂_eq.symm⟩
  have hbase_nonneg : 0 ≤ (1 - (2 : ℝ)⁻¹ ^ n) ^ dbacPend n ε :=
    pow_nonneg (one_sub_two_inv_pow_pos (by omega)).le _
  calc |d₁ - d₂|
      ≤ mRange (dbacPhaseMultiset f (dbacPend n ε) B byz G P x (dbacPend n ε)) :=
        abs_sub_le_mRange hmem₁ hmem₂
    _ ≤ (1 - (2 : ℝ)⁻¹ ^ n) ^ dbacPend n ε *
          mRange (dbacPhaseMultiset f (dbacPend n ε) B byz G P x 0) := hrng_p
    _ ≤ (1 - (2 : ℝ)⁻¹ ^ n) ^ dbacPend n ε * 1 :=
        mul_le_mul_of_nonneg_left hrng0 hbase_nonneg
    _ = (1 - (2 : ℝ)⁻¹ ^ n) ^ dbacPend n ε := mul_one _
    _ ≤ ε := dbac_rate_pow_pend_le (by omega) hε

end DBACAnalysis

/-- **Complete Byzantine Approximate Consensus Correctness of Algorithm DBAC**:
for every `n ≥ 2`, `n ≥ 5f + 1`, `ε > 0`, every static port numbering `P`, and every unknown
finite `T ≥ 1`, Algorithm DBAC solves Byzantine `ε`-approximate consensus under fault-free
`(T, ⌊(n + 3f) / 2⌋)`-dynaDegree. -/
theorem dbac_solvesByzApproxConsensusFF {n f T : ℕ} {ε : ℝ} (hn2 : 2 ≤ n) (hnf : 5 * f + 1 ≤ n)
    (hε : 0 < ε) (P : PortNumbering n) :
    (dbacSync n f (dbacPend n ε) P).SolvesByzApproxConsensusFF P f T ((n + 3 * f) / 2) ε where
  termination B _ byz G hG x _ i hi := by
    obtain ⟨v, hv⟩ := dbac_termination f (dbacPend n ε) B byz G P x hn2 hG i hi
    exact ⟨dbacPend n ε * T, v, hv⟩
  validity B hB byz G _ x lo hi _ hIcc i hi t v hv :=
    dbac_validity f (dbacPend n ε) B byz G P x hn2 hB hnf hIcc hi hv
  agreement B hB byz G hG x hx i hi j hj t₁ t₂ v₁ v₂ hv₁ hv₂ :=
    dbac_eps_agreement f B byz G P x hn2 hε hB hnf hG hx hi hj hv₁ hv₂

/-- Joint non-vacuity witness for DBAC: on `n = 6, f = 1, T = 1, ε = 1/2` with complete graph
and one Byzantine node, all hypotheses of `dbac_solvesByzApproxConsensusFF` are jointly
inhabited. -/
theorem dbac_nonvacuity_witness :
    let n := 6
    let f := 1
    let T := 1
    let ε : ℝ := 1 / 2
    let B : Finset (Fin 6) := {5}
    let P := PortNumbering.id 6
    2 ≤ n ∧ 5 * f + 1 ≤ n ∧ (0 : ℝ) < ε ∧ B.card ≤ f ∧
    SatisfiesFaultFreeDynaDegree (DynamicGraph.complete 6) B T ((n + 3 * f) / 2) ∧
    (dbacSync n f (dbacPend n ε) P).SolvesByzApproxConsensusFF P f T ((n + 3 * f) / 2) ε := by
  refine ⟨by omega, by omega, by norm_num, by simp, ?_,
    dbac_solvesByzApproxConsensusFF (by omega) (by omega) (by norm_num) _⟩
  exact satisfiesFaultFreeDynaDegree_complete {5} le_rfl (by simp)

end Papers.arxiv_2405_03017
