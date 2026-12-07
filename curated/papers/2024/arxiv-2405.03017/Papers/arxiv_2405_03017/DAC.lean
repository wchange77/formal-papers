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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crash-Tolerant Approximate Consensus (Algorithm DAC)

This module formalizes Algorithm 1 (`alg:DAC`) and Section 4 (`sec:crash`) of Qinzi Zhang and
Lewis Tseng, *Fault-tolerant Consensus in Anonymous Dynamic Network* (`arXiv:2405.03017`),
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2405_03017.DACState`, `Papers.arxiv_2405_03017.DACMsg`,
  `Papers.arxiv_2405_03017.dacProtocol`: faithful anonymous broadcast formalization of
  Algorithm 1 (DAC, `main.tex:332-398`).
* `Papers.arxiv_2405_03017.dacPend`: termination phase `⌈log_{1/2}(ε)⌉` (`eq:p-end-crash`,
  `main.tex:600`).
* `Papers.arxiv_2405_03017.dacPhaseMultiset`, `Papers.arxiv_2405_03017.dacTargetIcc`:
  phase-`p` state multiset `V^(p)` including skipped phases (`def:ACR-Vp`, `def:ACR-vp-skip`,
  `main.tex:444-456`) and the contraction interval of Lemma 1 (`eq:SmallAC-lem`, `main.tex:483`).

## Main results

* `Papers.arxiv_2405_03017.dac_termination_counterexample_literal_dynaDegree`: compiling
  counterexample showing that under literal Definition 1 (`main.tex:245`, where incoming
  neighbors may be crashed), DAC does not terminate for `n = 3, f = 1, T = 1`.
* `Papers.arxiv_2405_03017.dac_termination`: repaired termination in at most `T * pEnd` rounds
  under fault-free `(T, ⌊n/2⌋)`-dynaDegree and `n ≥ 2f + 1` (`n ≥ 2`).
* `Papers.arxiv_2405_03017.dac_phase_advance_mem_Icc`: Claim 2 (`claim:AC-trim`,
  `main.tex:564-575`).
* `Papers.arxiv_2405_03017.dac_phase_subset_Icc`: Lemma 1 (`eq:SmallAC-lem`,
  `main.tex:478-485`).
* `Papers.arxiv_2405_03017.dac_convergence_rate_half`: Remark 1 (`main.tex:582-591`),
  establishing convergence rate `1/2`.
* `Papers.arxiv_2405_03017.dac_eps_agreement`, `Papers.arxiv_2405_03017.dac_validity`,
  and `Papers.arxiv_2405_03017.dac_solvesCrashApproxConsensusFF`: Theorem 3
  (`thm:DAC-converge`, `main.tex:595-602`) and full crash-tolerant approximate consensus
  correctness, plus joint non-vacuity witness `dac_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2405_03017

/-! ### Algorithm 1: DAC (`alg:DAC`, `main.tex:332-398`) -/

/-- Broadcast message in Algorithm DAC: current state value `val` and phase index `phase`.
Sender distinction uses the local receiving port (`main.tex:355, 422`). -/
@[ext]
structure DACMsg where
  /-- Current state value `v_i`. -/
  val : ℝ
  /-- Current phase index `p_i`. -/
  phase : ℕ

/-- Local state of a node running Algorithm DAC (`main.tex:337-394`). -/
@[ext]
structure DACState (n : ℕ) where
  /-- Local port index corresponding to this node itself (`R_i[i] = 1`). -/
  selfPort : Fin n
  /-- Current state value `v_i`. -/
  val : ℝ
  /-- Minimum phase-`phase` value observed so far (`v_{min,i}`). -/
  vMin : ℝ
  /-- Maximum phase-`phase` value observed so far (`v_{max,i}`). -/
  vMax : ℝ
  /-- Current phase index `p_i`. -/
  phase : ℕ
  /-- Set of local ports from which a phase-`phase` state has been recorded (`R_i`). -/
  received : Finset (Fin n)
  /-- Irrevocable output value once `phase ≥ pEnd`. -/
  decided : Option ℝ

/-- Termination phase `p_end = ⌈log_{1/2}(ε)⌉` for Algorithm DAC (`eq:p-end-crash`,
`main.tex:600`). -/
noncomputable def dacPend (ε : ℝ) : ℕ :=
  Nat.ceil (Real.logb (1 / 2 : ℝ) ε)

/-- `(1 / 2) ^ dacPend ε ≤ ε` for every `ε > 0`. -/
theorem half_pow_dacPend_le {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 : ℝ) ^ dacPend ε ≤ ε := by
  have hlog_neg : Real.log (1 / 2 : ℝ) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  have hceil : Real.logb (1 / 2 : ℝ) ε ≤ (dacPend ε : ℝ) := Nat.le_ceil _
  rw [Real.logb] at hceil
  have hmul : (dacPend ε : ℝ) * Real.log (1 / 2 : ℝ) ≤ Real.log ε := by
    have := mul_le_mul_of_nonpos_right hceil hlog_neg.le
    rwa [div_mul_cancel₀ _ hlog_neg.ne] at this
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log hε, ← Real.log_pow, Real.exp_log (by positivity)] at hexp
  exact hexp

/-- Reset helper (`Reset()`, `main.tex:382-385`) resetting `R_i` to `{selfPort}` and `vMin`/`vMax`
to `val`, recording output if `phase ≥ pEnd` and not yet decided. -/
noncomputable def dacReset {n : ℕ} (pEnd : ℕ) (selfPort : Fin n) (val : ℝ) (phase : ℕ)
    (decided : Option ℝ) : DACState n where
  selfPort := selfPort
  val := val
  vMin := val
  vMax := val
  phase := phase
  received := {selfPort}
  decided := match decided with
    | some d => some d
    | none => if pEnd ≤ phase then some val else none

/-- Single-port processing step of the inner loop of Algorithm DAC (`main.tex:355-378`). -/
noncomputable def dacStepPort {n : ℕ} (pEnd : ℕ) (s : DACState n) (port : Fin n)
    (msg : Option DACMsg) : DACState n :=
  match msg with
  | none => s
  | some m =>
    if s.phase < m.phase then
      dacReset pEnd s.selfPort m.val m.phase s.decided
    else if m.phase = s.phase ∧ port ∉ s.received then
      let received' := insert port s.received
      let vMin' := min s.vMin m.val
      let vMax' := max s.vMax m.val
      if n / 2 + 1 ≤ received'.card then
        dacReset pEnd s.selfPort ((vMin' + vMax') / 2) (s.phase + 1) s.decided
      else
        { s with vMin := vMin', vMax := vMax', received := received' }
    else
      s

/-- Full round transition of Algorithm DAC processing all local ports `0, ..., n - 1`. -/
noncomputable def dacUpdate {n : ℕ} (pEnd : ℕ) (s : DACState n)
    (inbox : Fin n → Option DACMsg) : DACState n :=
  (List.finRange n).foldl (fun st port => dacStepPort pEnd st port (inbox port)) s

private lemma dacStepPort_decided_of_some {n : ℕ} (pEnd : ℕ) (s : DACState n) (port : Fin n)
    (msg : Option DACMsg) {d : ℝ} (hd : s.decided = some d) :
    (dacStepPort pEnd s port msg).decided = some d := by
  cases msg with
  | none => exact hd
  | some m =>
    simp only [dacStepPort]
    split_ifs <;> simp [dacReset, hd]

private lemma dacStepPort_selfPort {n : ℕ} (pEnd : ℕ) (s : DACState n) (port : Fin n)
    (msg : Option DACMsg) : (dacStepPort pEnd s port msg).selfPort = s.selfPort := by
  cases msg with
  | none => rfl
  | some m =>
    simp only [dacStepPort]
    split_ifs <;> rfl

private lemma dacStepPort_phase_mono {n : ℕ} (pEnd : ℕ) (s : DACState n) (port : Fin n)
    (msg : Option DACMsg) : s.phase ≤ (dacStepPort pEnd s port msg).phase := by
  cases msg with
  | none => exact le_rfl
  | some m =>
    simp only [dacStepPort]
    split_ifs with h1 h2 h3
    · simp only [dacReset]; omega
    · simp only [dacReset]; omega
    · exact le_rfl
    · exact le_rfl

private lemma dacStepPort_val_eq_of_phase_eq {n : ℕ} (pEnd : ℕ) (s : DACState n) (port : Fin n)
    (msg : Option DACMsg) (h : (dacStepPort pEnd s port msg).phase = s.phase) :
    (dacStepPort pEnd s port msg).val = s.val := by
  cases msg with
  | none => rfl
  | some m =>
    simp only [dacStepPort] at h ⊢
    split_ifs at h ⊢ with h1 h2 h3
    · simp only [dacReset] at h; omega
    · simp only [dacReset] at h; omega
    · rfl
    · rfl

private lemma dacStepPort_received_card_lt {n : ℕ} (hn2 : 2 ≤ n) (pEnd : ℕ) (s : DACState n)
    (port : Fin n) (msg : Option DACMsg) (hs : s.received.card < n / 2 + 1) :
    (dacStepPort pEnd s port msg).received.card < n / 2 + 1 := by
  cases msg with
  | none => exact hs
  | some m =>
    simp only [dacStepPort]
    split_ifs with h1 h2 h3
    · simp only [dacReset, Finset.card_singleton]; omega
    · simp only [dacReset, Finset.card_singleton]; omega
    · simp only; omega
    · exact hs

private lemma dacStepPort_received_subset_of_phase_eq {n : ℕ} (pEnd : ℕ) (s : DACState n)
    (port : Fin n) (msg : Option DACMsg) (h : (dacStepPort pEnd s port msg).phase = s.phase) :
    s.received ⊆ (dacStepPort pEnd s port msg).received := by
  cases msg with
  | none => exact Finset.Subset.rfl
  | some m =>
    simp only [dacStepPort] at h ⊢
    split_ifs at h ⊢ with h1 h2 h3
    · simp only [dacReset] at h; omega
    · simp only [dacReset] at h; omega
    · exact Finset.subset_insert port s.received
    · exact Finset.Subset.rfl

private lemma dacStepPort_decided_of_phase_ge {n : ℕ} (pEnd : ℕ) (s : DACState n) (port : Fin n)
    (msg : Option DACMsg) (hs : pEnd ≤ s.phase → s.decided.isSome) :
    pEnd ≤ (dacStepPort pEnd s port msg).phase → (dacStepPort pEnd s port msg).decided.isSome := by
  cases msg with
  | none => exact hs
  | some m =>
    simp only [dacStepPort]
    split_ifs with h1 h2 h3
    · intro hp
      simp only [dacReset] at hp ⊢
      cases hd : s.decided <;> simp [hp]
    · intro hp
      simp only [dacReset] at hp ⊢
      cases hd : s.decided <;> simp [hp]
    · exact hs
    · exact hs

private lemma dacStepPort_decided_eq_val_first {n : ℕ} (pEnd : ℕ) (s : DACState n) (port : Fin n)
    (msg : Option DACMsg) (hnone : s.decided = none) {d : ℝ}
    (hd : (dacStepPort pEnd s port msg).decided = some d) :
    d = (dacStepPort pEnd s port msg).val ∧ pEnd ≤ (dacStepPort pEnd s port msg).phase := by
  cases msg with
  | none => simp [dacStepPort, hnone] at hd
  | some m =>
    simp only [dacStepPort] at hd ⊢
    split_ifs at hd ⊢ with h1 h2 h3
    · simp only [dacReset, hnone] at hd ⊢
      split_ifs at hd with hp
      · exact ⟨(Option.some.inj hd).symm, hp⟩
    · simp only [dacReset, hnone] at hd ⊢
      split_ifs at hd with hp
      · exact ⟨(Option.some.inj hd).symm, hp⟩
    · simp [hnone] at hd
    · simp [hnone] at hd

private lemma dacUpdate_decided_of_some {n : ℕ} (pEnd : ℕ) (s : DACState n)
    (inbox : Fin n → Option DACMsg) {d : ℝ} (hd : s.decided = some d) :
    (dacUpdate pEnd s inbox).decided = some d := by
  unfold dacUpdate
  generalize List.finRange n = ps
  induction ps generalizing s with
  | nil => exact hd
  | cons p ps ih => exact ih _ (dacStepPort_decided_of_some pEnd s p (inbox p) hd)

/-- **Algorithm 1 (`alg:DAC`, `main.tex:332-398`)** as a strictly anonymous deterministic
broadcast protocol parameterized by `pEnd`. -/
noncomputable def dacProtocol (n pEnd : ℕ) : AnonProtocol n ℝ (DACState n) DACMsg where
  init selfPort x := dacReset pEnd selfPort x 0 none
  send s := ⟨s.val, s.phase⟩
  update s inbox := dacUpdate pEnd s inbox
  output s := s.decided
  output_irrevocable s inbox _ hv := dacUpdate_decided_of_some pEnd s inbox hv

/-- Shorthand for the DAC synchronous protocol under port numbering `P`. -/
noncomputable def dacSync (n pEnd : ℕ) (P : PortNumbering n) :
    SyncProtocol n ℝ (DACState n) DACMsg :=
  (dacProtocol n pEnd).toSyncProtocol P

private lemma dacSync_init (n pEnd : ℕ) (P : PortNumbering n) (i : Fin n) (v : ℝ) :
    (dacSync n pEnd P).init i v = dacReset pEnd (P i i) v 0 none := by
  simp [dacSync, dacProtocol]

private lemma dacSync_send (n pEnd : ℕ) (P : PortNumbering n) (t : ℕ) (i : Fin n)
    (s : DACState n) : (dacSync n pEnd P).send t i s = ⟨s.val, s.phase⟩ := by
  simp [dacSync, dacProtocol]

private lemma dacSync_update (n pEnd : ℕ) (P : PortNumbering n) (t : ℕ) (i : Fin n)
    (s : DACState n) (inbox : Fin n → Option DACMsg) :
    (dacSync n pEnd P).update t i s inbox = dacUpdate pEnd s inbox := by
  simp [dacSync, dacProtocol]

private lemma dacSync_output (n pEnd : ℕ) (P : PortNumbering n) (s : DACState n) :
    (dacSync n pEnd P).output s = s.decided := by
  simp [dacSync, dacProtocol]

/-! ### Sub-Step Execution Trace for Fine-Grained Analysis -/

section DACAnalysis

variable {n : ℕ} (pEnd : ℕ) (B : Finset (Fin n)) (C : CrashPattern n B)
  (G : DynamicGraph n) (P : PortNumbering n) (x : Fin n → ℝ)

/-- State of node `u` after processing the first `k` local ports in round `t` of DAC
(frozen once `¬ C.aliveAt t u`). -/
noncomputable def dacSubstate (t k : ℕ) (u : Fin n) : DACState n := by
  classical
  exact if C.aliveAt t u then
    ((List.finRange n).take k).foldl
      (fun st port =>
        dacStepPort pEnd st port
          ((dacSync n pEnd P).crashInbox B C G P t
            ((dacSync n pEnd P).crashState B C G P x t) u port))
      ((dacSync n pEnd P).crashState B C G P x t u)
  else (dacSync n pEnd P).crashState B C G P x t u

/-- Linearized sub-step state at single index `m = t * n + k` (for `n ≥ 1`). -/
noncomputable def dacAt (_hn : 1 ≤ n) (m : ℕ) (u : Fin n) : DACState n :=
  dacSubstate pEnd B C G P x (m / n) (m % n) u

private lemma dacSubstate_zero (t : ℕ) (u : Fin n) :
    dacSubstate pEnd B C G P x t 0 u = (dacSync n pEnd P).crashState B C G P x t u := by
  classical
  simp [dacSubstate]

private lemma dacSubstate_n (t : ℕ) (u : Fin n) :
    dacSubstate pEnd B C G P x t n u = (dacSync n pEnd P).crashState B C G P x (t + 1) u := by
  classical
  have htake : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (by simp)
  by_cases ha : C.aliveAt t u
  · simp [dacSubstate, ha, htake, SyncProtocol.crashState_succ_of_alive _ B C G P x t ha,
      dacSync, AnonProtocol.toSyncProtocol_update, dacProtocol, dacUpdate]
  · simp [dacSubstate, ha, SyncProtocol.crashState_succ_of_not_alive _ B C G P x t ha]

private lemma dacSubstate_succ_of_alive (t : ℕ) {k : ℕ} (hk : k < n) (u : Fin n)
    (ha : C.aliveAt t u) :
    dacSubstate pEnd B C G P x t (k + 1) u =
      dacStepPort pEnd (dacSubstate pEnd B C G P x t k u) ⟨k, hk⟩
        ((dacSync n pEnd P).crashInbox B C G P t
          ((dacSync n pEnd P).crashState B C G P x t) u ⟨k, hk⟩) := by
  classical
  have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [hk])]
    simp
  simp only [dacSubstate, ha, ↓reduceIte, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma dacSubstate_succ_of_not_alive (t : ℕ) (k : ℕ) (u : Fin n)
    (ha : ¬ C.aliveAt t u) :
    dacSubstate pEnd B C G P x t (k + 1) u = dacSubstate pEnd B C G P x t k u := by
  classical
  simp [dacSubstate, ha]

private lemma dacAt_mul (hn : 1 ≤ n) (t : ℕ) (u : Fin n) :
    dacAt pEnd B C G P x hn (t * n) u = (dacSync n pEnd P).crashState B C G P x t u := by
  have hpos : 0 < n := by omega
  simp [dacAt, Nat.mul_div_cancel t hpos, Nat.mul_mod_left, dacSubstate_zero]

private lemma dacAt_succ_of_alive (hn : 1 ≤ n) (m : ℕ) (u : Fin n)
    (ha : C.aliveAt (m / n) u) :
    dacAt pEnd B C G P x hn (m + 1) u =
      dacStepPort pEnd (dacAt pEnd B C G P x hn m u) ⟨m % n, Nat.mod_lt m (by omega)⟩
        ((dacSync n pEnd P).crashInbox B C G P (m / n)
          ((dacSync n pEnd P).crashState B C G P x (m / n)) u
          ⟨m % n, Nat.mod_lt m (by omega)⟩) := by
  have hpos : 0 < n := by omega
  have hlt : m % n < n := Nat.mod_lt m hpos
  have hm_eq : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
  by_cases hlast : m % n + 1 = n
  · have hm1 : m + 1 = n * (m / n + 1) := by
      calc m + 1 = n * (m / n) + (m % n + 1) := by omega
        _ = n * (m / n) + n := by rw [hlast]
        _ = n * (m / n + 1) := by ring
    have hdiv : (m + 1) / n = m / n + 1 := by
      rw [hm1, Nat.mul_div_cancel_left _ hpos]
    have hmod : (m + 1) % n = 0 := by
      rw [hm1, Nat.mul_mod_right]
    simp only [dacAt, hdiv, hmod, dacSubstate_zero]
    rw [← dacSubstate_n pEnd B C G P x (m / n) u]
    have hsub := dacSubstate_succ_of_alive pEnd B C G P x (m / n) hlt u ha
    simpa only [hlast] using hsub
  · have hlt1 : m % n + 1 < n := by omega
    have hm1 : m + 1 = n * (m / n) + (m % n + 1) := by omega
    have hdiv : (m + 1) / n = m / n := by
      rw [hm1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt1, add_zero]
    have hmod : (m + 1) % n = m % n + 1 := by
      rw [hm1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
    simp only [dacAt, hdiv, hmod]
    exact dacSubstate_succ_of_alive pEnd B C G P x (m / n) hlt u ha

private lemma dacAt_succ_of_not_alive (hn : 1 ≤ n) (m : ℕ) (u : Fin n)
    (ha : ¬ C.aliveAt (m / n) u) :
    dacAt pEnd B C G P x hn (m + 1) u = dacAt pEnd B C G P x hn m u := by
  have hpos : 0 < n := by omega
  have hlt : m % n < n := Nat.mod_lt m hpos
  have hm_eq : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
  by_cases hlast : m % n + 1 = n
  · have hm1 : m + 1 = n * (m / n + 1) := by
      calc m + 1 = n * (m / n) + (m % n + 1) := by omega
        _ = n * (m / n) + n := by rw [hlast]
        _ = n * (m / n + 1) := by ring
    have hdiv : (m + 1) / n = m / n + 1 := by
      rw [hm1, Nat.mul_div_cancel_left _ hpos]
    have hmod : (m + 1) % n = 0 := by
      rw [hm1, Nat.mul_mod_right]
    simp only [dacAt, hdiv, hmod, dacSubstate_zero]
    rw [← dacSubstate_n pEnd B C G P x (m / n) u]
    classical
    simp [dacSubstate, ha]
  · have hlt1 : m % n + 1 < n := by omega
    have hm1 : m + 1 = n * (m / n) + (m % n + 1) := by omega
    have hdiv : (m + 1) / n = m / n := by
      rw [hm1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt1, add_zero]
    have hmod : (m + 1) % n = m % n + 1 := by
      rw [hm1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
    simp only [dacAt, hdiv, hmod]
    exact dacSubstate_succ_of_not_alive pEnd B C G P x (m / n) (m % n) u ha

private lemma dacAt_zero (hn : 1 ≤ n) (u : Fin n) :
    dacAt pEnd B C G P x hn 0 u = dacReset pEnd (P u u) (x u) 0 none := by
  rw [← Nat.zero_mul n, dacAt_mul, SyncProtocol.crashState_zero]
  simp [dacSync, AnonProtocol.toSyncProtocol_init, dacProtocol]

private lemma dacAt_selfPort (hn : 1 ≤ n) (m : ℕ) (u : Fin n) :
    (dacAt pEnd B C G P x hn m u).selfPort = P u u := by
  induction m with
  | zero => rw [dacAt_zero]; rfl
  | succ m ih =>
    by_cases ha : C.aliveAt (m / n) u
    · rw [dacAt_succ_of_alive _ _ _ _ _ _ _ _ _ ha, dacStepPort_selfPort, ih]
    · rw [dacAt_succ_of_not_alive _ _ _ _ _ _ _ _ _ ha, ih]

private lemma dacAt_phase_mono (hn : 1 ≤ n) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : Fin n) :
    (dacAt pEnd B C G P x hn m₁ u).phase ≤ (dacAt pEnd B C G P x hn m₂ u).phase := by
  induction hm with
  | refl => exact le_rfl
  | @step k _ ih =>
    by_cases ha : C.aliveAt (k / n) u
    · exact ih.trans (by
        rw [dacAt_succ_of_alive _ _ _ _ _ _ _ _ _ ha]
        exact dacStepPort_phase_mono ..)
    · rwa [dacAt_succ_of_not_alive _ _ _ _ _ _ _ _ _ ha]

private lemma dacAt_val_eq_of_phase_eq (hn : 1 ≤ n) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : Fin n)
    (hp : (dacAt pEnd B C G P x hn m₁ u).phase = (dacAt pEnd B C G P x hn m₂ u).phase) :
    (dacAt pEnd B C G P x hn m₁ u).val = (dacAt pEnd B C G P x hn m₂ u).val := by
  induction hm with
  | refl => rfl
  | @step k hle ih =>
    have h1 := dacAt_phase_mono pEnd B C G P x hn hle u
    have h2 := dacAt_phase_mono pEnd B C G P x hn (Nat.le_succ k) u
    have hk : (dacAt pEnd B C G P x hn m₁ u).phase = (dacAt pEnd B C G P x hn k u).phase :=
      le_antisymm h1 (hp ▸ h2)
    have hk1 : (dacAt pEnd B C G P x hn (k + 1) u).phase =
        (dacAt pEnd B C G P x hn k u).phase :=
      le_antisymm (hp ▸ h1) h2
    rw [ih hk]
    by_cases ha : C.aliveAt (k / n) u
    · rw [dacAt_succ_of_alive _ _ _ _ _ _ _ _ _ ha] at hk1 ⊢
      exact (dacStepPort_val_eq_of_phase_eq _ _ _ _ hk1).symm
    · rw [dacAt_succ_of_not_alive _ _ _ _ _ _ _ _ _ ha]

private lemma dacAt_received_card_lt (hn2 : 2 ≤ n) (m : ℕ) (u : Fin n) :
    (dacAt pEnd B C G P x (by omega) m u).received.card < n / 2 + 1 := by
  induction m with
  | zero =>
    rw [dacAt_zero]
    simp only [dacReset, Finset.card_singleton]
    omega
  | succ m ih =>
    by_cases ha : C.aliveAt (m / n) u
    · rw [dacAt_succ_of_alive _ _ _ _ _ _ _ _ _ ha]
      exact dacStepPort_received_card_lt hn2 _ _ _ _ ih
    · rwa [dacAt_succ_of_not_alive _ _ _ _ _ _ _ _ _ ha]

private lemma dacAt_received_subset_of_phase_eq (hn : 1 ≤ n) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (u : Fin n)
    (hp : (dacAt pEnd B C G P x hn m₁ u).phase = (dacAt pEnd B C G P x hn m₂ u).phase) :
    (dacAt pEnd B C G P x hn m₁ u).received ⊆ (dacAt pEnd B C G P x hn m₂ u).received := by
  induction hm with
  | refl => exact Finset.Subset.rfl
  | @step k hle ih =>
    have h1 := dacAt_phase_mono pEnd B C G P x hn hle u
    have h2 := dacAt_phase_mono pEnd B C G P x hn (Nat.le_succ k) u
    have hk : (dacAt pEnd B C G P x hn m₁ u).phase = (dacAt pEnd B C G P x hn k u).phase :=
      le_antisymm h1 (hp ▸ h2)
    have hk1 : (dacAt pEnd B C G P x hn (k + 1) u).phase =
        (dacAt pEnd B C G P x hn k u).phase :=
      le_antisymm (hp ▸ h1) h2
    refine (ih hk).trans ?_
    by_cases ha : C.aliveAt (k / n) u
    · rw [dacAt_succ_of_alive _ _ _ _ _ _ _ _ _ ha] at hk1 ⊢
      exact dacStepPort_received_subset_of_phase_eq _ _ _ _ hk1
    · rw [dacAt_succ_of_not_alive _ _ _ _ _ _ _ _ _ ha]

private lemma dacAt_decided_of_phase_ge (hn : 1 ≤ n) (m : ℕ) (u : Fin n) :
    pEnd ≤ (dacAt pEnd B C G P x hn m u).phase →
      (dacAt pEnd B C G P x hn m u).decided.isSome := by
  induction m with
  | zero =>
    rw [dacAt_zero]
    intro hp
    simp only [dacReset] at hp ⊢
    simp [hp]
  | succ m ih =>
    by_cases ha : C.aliveAt (m / n) u
    · rw [dacAt_succ_of_alive _ _ _ _ _ _ _ _ _ ha]
      exact dacStepPort_decided_of_phase_ge _ _ _ _ ih
    · rwa [dacAt_succ_of_not_alive _ _ _ _ _ _ _ _ _ ha]

private lemma dacAt_decided_mono (hn : 1 ≤ n) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : Fin n) {d : ℝ}
    (hd : (dacAt pEnd B C G P x hn m₁ u).decided = some d) :
    (dacAt pEnd B C G P x hn m₂ u).decided = some d := by
  induction hm with
  | refl => exact hd
  | @step k _ ih =>
    by_cases ha : C.aliveAt (k / n) u
    · rw [dacAt_succ_of_alive _ _ _ _ _ _ _ _ _ ha]; exact dacStepPort_decided_of_some _ _ _ _ ih
    · rwa [dacAt_succ_of_not_alive _ _ _ _ _ _ _ _ _ ha]

/-! ### Phase-`p` State Multiset `V^(p)` (`def:ACR-Vp`, `def:ACR-vp-skip`) -/

/-- Node `u` reaches phase `≥ p` at some step of the DAC execution. -/
def dacReachesPhase (hn : 1 ≤ n) (u : Fin n) (p : ℕ) : Prop :=
  ∃ m : ℕ, p ≤ (dacAt pEnd B C G P x hn m u).phase

/-- Set of nodes that reach phase `≥ p` (i.e. do not crash before reaching phase `p`,
matching `def:ACR-Vp`, `main.tex:446`). -/
noncomputable def dacPhaseNodes (hn : 1 ≤ n) (p : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u => dacReachesPhase pEnd B C G P x hn u p

/-- The earliest sub-step at which node `u` has phase `≥ p`. -/
noncomputable def dacEntryStep (hn : 1 ≤ n) (u : Fin n) (p : ℕ) : ℕ := by
  classical
  exact if h : dacReachesPhase pEnd B C G P x hn u p then Nat.find h else 0

/-- **Definitions 5–6 (`def:ACR-Vp`, `def:ACR-vp-skip`, `main.tex:444-453`)**: the phase-`p`
state value `v_u^p` of node `u`. If `u` visits phase `p`, this is its unique phase-`p` state
value; if `u` skips phase `p` by jumping to `q > p`, this equals `v_u^q`. -/
noncomputable def dacPhaseVal (hn : 1 ≤ n) (u : Fin n) (p : ℕ) : ℝ :=
  (dacAt pEnd B C G P x hn (dacEntryStep pEnd B C G P x hn u p) u).val

/-- The multiset `V^(p)` of phase-`p` state values of all nodes reaching phase `≥ p`
(`main.tex:444-456`). -/
noncomputable def dacPhaseMultiset (hn : 1 ≤ n) (p : ℕ) : Multiset ℝ :=
  (dacPhaseNodes pEnd B C G P x hn p).val.map (fun u => dacPhaseVal pEnd B C G P x hn u p)

private lemma dacEntryStep_spec (hn : 1 ≤ n) {u : Fin n} {p : ℕ}
    (h : dacReachesPhase pEnd B C G P x hn u p) :
    p ≤ (dacAt pEnd B C G P x hn (dacEntryStep pEnd B C G P x hn u p) u).phase := by
  classical
  simp only [dacEntryStep, h, ↓reduceDIte]
  exact Nat.find_spec h

private lemma dacEntryStep_min (hn : 1 ≤ n) {u : Fin n} {p m : ℕ}
    (hm : p ≤ (dacAt pEnd B C G P x hn m u).phase) :
    dacEntryStep pEnd B C G P x hn u p ≤ m := by
  classical
  have h : dacReachesPhase pEnd B C G P x hn u p := ⟨m, hm⟩
  simp only [dacEntryStep, h, ↓reduceDIte]
  exact Nat.find_min' h hm

private lemma dacAt_val_eq_dacPhaseVal (hn : 1 ≤ n) {m : ℕ} {u : Fin n} {p : ℕ}
    (hp : (dacAt pEnd B C G P x hn m u).phase = p) :
    (dacAt pEnd B C G P x hn m u).val = dacPhaseVal pEnd B C G P x hn u p := by
  have hreach : dacReachesPhase pEnd B C G P x hn u p := ⟨m, hp.ge⟩
  have hle := dacEntryStep_min pEnd B C G P x hn hp.ge
  have hge := dacEntryStep_spec pEnd B C G P x hn hreach
  have hmono := dacAt_phase_mono pEnd B C G P x hn hle u
  have heq : (dacAt pEnd B C G P x hn (dacEntryStep pEnd B C G P x hn u p) u).phase =
      (dacAt pEnd B C G P x hn m u).phase := by omega
  exact (dacAt_val_eq_of_phase_eq pEnd B C G P x hn hle u heq).symm

/-- When node `u` decides `d`, `d` equals `dacPhaseVal u pEnd` (and `u` reaches phase `pEnd`). -/
private lemma dacAt_decided_eq_dacPhaseVal (hn : 1 ≤ n) {m : ℕ} {u : Fin n} {d : ℝ}
    (hd : (dacAt pEnd B C G P x hn m u).decided = some d) :
    dacReachesPhase pEnd B C G P x hn u pEnd ∧ d = dacPhaseVal pEnd B C G P x hn u pEnd := by
  classical
  have hex : ∃ k, (dacAt pEnd B C G P x hn k u).decided.isSome := ⟨m, by simp [hd]⟩
  set k₀ := Nat.find hex
  have hk₀_some : (dacAt pEnd B C G P x hn k₀ u).decided.isSome := Nat.find_spec hex
  obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.mp hk₀_some
  have hk₀_le : k₀ ≤ m := Nat.find_min' hex (by simp [hd])
  have hd_eq : d₀ = d := by
    have := dacAt_decided_mono pEnd B C G P x hn hk₀_le u hd₀
    rw [hd] at this
    exact (Option.some.inj this).symm
  subst hd_eq
  cases hk₀ : k₀ with
  | zero =>
    rw [hk₀, dacAt_zero] at hd₀
    simp only [dacReset] at hd₀
    split_ifs at hd₀ with hp0
    · have hpEnd0 : pEnd = 0 := by omega
      subst hpEnd0
      have hd0 : d₀ = x u := (Option.some.inj hd₀).symm
      have h0 : (dacAt 0 B C G P x hn 0 u).phase = 0 := by rw [dacAt_zero]; rfl
      have hval := dacAt_val_eq_dacPhaseVal 0 B C G P x hn h0
      rw [dacAt_zero] at hval
      exact ⟨⟨0, Nat.zero_le _⟩, hd0.trans hval⟩
  | succ k =>
    have hprev_not : ¬ (dacAt pEnd B C G P x hn k u).decided.isSome :=
      Nat.find_min hex (by omega : k < k₀)
    have hprev_none : (dacAt pEnd B C G P x hn k u).decided = none :=
      Option.not_isSome_iff_eq_none.mp hprev_not
    have hprev_lt : (dacAt pEnd B C G P x hn k u).phase < pEnd := by
      by_contra hge
      push Not at hge
      exact hprev_not (dacAt_decided_of_phase_ge pEnd B C G P x hn k u hge)
    have ha : C.aliveAt (k / n) u := by
      by_contra hna
      have heq := dacAt_succ_of_not_alive pEnd B C G P x hn k u hna
      rw [hk₀, heq, hprev_none] at hd₀
      simp at hd₀
    rw [hk₀, dacAt_succ_of_alive _ _ _ _ _ _ _ _ _ ha] at hd₀
    obtain ⟨hd_val, hp_ge⟩ := dacStepPort_decided_eq_val_first pEnd _ _ _ hprev_none hd₀
    rw [← dacAt_succ_of_alive _ _ _ _ _ _ _ _ _ ha] at hd_val hp_ge
    have hreach : dacReachesPhase pEnd B C G P x hn u pEnd := ⟨k + 1, hp_ge⟩
    have hentry_eq : dacEntryStep pEnd B C G P x hn u pEnd = k + 1 := by
      apply le_antisymm
      · exact dacEntryStep_min pEnd B C G P x hn hp_ge
      · by_contra hlt
        push Not at hlt
        have hle : dacEntryStep pEnd B C G P x hn u pEnd ≤ k := by omega
        have hmono := dacAt_phase_mono pEnd B C G P x hn hle u
        have hspec := dacEntryStep_spec pEnd B C G P x hn hreach
        omega
    refine ⟨hreach, ?_⟩
    rw [hd_val, dacPhaseVal, hentry_eq]

/-- Phase-`0` state value of every node `u` is its initial input `x u`. -/
theorem dacPhaseVal_zero (hn : 1 ≤ n) (u : Fin n) :
    dacPhaseVal pEnd B C G P x hn u 0 = x u := by
  have h0 : (dacAt pEnd B C G P x hn 0 u).phase = 0 := by rw [dacAt_zero]; rfl
  have hval := dacAt_val_eq_dacPhaseVal pEnd B C G P x hn h0
  rw [← hval, dacAt_zero]
  rfl

/-- Every node reaches phase `0`, so `V^(0)` is the multiset of all initial inputs. -/
theorem dacPhaseMultiset_zero (hn : 1 ≤ n) :
    dacPhaseMultiset pEnd B C G P x hn 0 = Finset.univ.val.map x := by
  have hnodes : dacPhaseNodes pEnd B C G P x hn 0 = Finset.univ := by
    ext u
    simp only [dacPhaseNodes, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨0, Nat.zero_le _⟩
  simp only [dacPhaseMultiset, hnodes]
  exact Multiset.map_congr rfl fun u _ => dacPhaseVal_zero pEnd B C G P x hn u

/-- If node `u` crashes at round `tc` (`C.crashRound u = some tc`) while still at phase `< p`,
then `u` never reaches phase `p` and is excluded from `dacPhaseNodes p` (`def:ACR-Vp`,
`main.tex:446-448`). -/
theorem not_mem_dacPhaseNodes_of_crash_before (hn : 1 ≤ n) {u : Fin n} {tc p : ℕ}
    (hcrash : C.crashRound u = some tc)
    (hlt : ((dacSync n pEnd P).crashState B C G P x tc u).phase < p) :
    u ∉ dacPhaseNodes pEnd B C G P x hn p := by
  have hfrozen : ∀ m : ℕ, tc * n ≤ m →
      (dacAt pEnd B C G P x hn m u).phase =
        ((dacSync n pEnd P).crashState B C G P x tc u).phase := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero =>
      rw [Nat.add_zero, dacAt_mul]
    | succ d ih =>
      have hna : ¬ C.aliveAt ((tc * n + d) / n) u := by
        have hpos : 0 < n := by omega
        have hle : tc ≤ (tc * n + d) / n := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpos]
          exact Nat.le_add_left tc (d / n)
        exact C.not_aliveAt_of_crashRound hcrash hle
      rw [← Nat.add_assoc, dacAt_succ_of_not_alive _ _ _ _ _ _ _ _ _ hna]
      exact ih (by omega)
  intro hu
  simp only [dacPhaseNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ⟨m, hm⟩
  rcases le_total m (tc * n) with hmle | hmge
  · have hmono := dacAt_phase_mono pEnd B C G P x hn hmle u
    rw [dacAt_mul] at hmono
    omega
  · rw [hfrozen m hmge] at hm
    omega

/-- **Buffer invariant**: at every step `m`, every port `j ∈ received` of node `u` came from a
node `w = (P u).symm j` that was in phase `st.phase` at some step `m' ≤ m`, and `vMin`/`vMax` are
the exact minimum and maximum of `{v_w^{st.phase} | j ∈ received}`. -/
private lemma dacAt_buffer_inv (hn : 1 ≤ n) (m : ℕ) (u : Fin n) :
    let st := dacAt pEnd B C G P x hn m u
    st.selfPort ∈ st.received ∧
    (∀ j ∈ st.received, ∃ m' ≤ m, (dacAt pEnd B C G P x hn m' ((P u).symm j)).phase = st.phase) ∧
    (∀ j ∈ st.received, st.vMin ≤ dacPhaseVal pEnd B C G P x hn ((P u).symm j) st.phase ∧
      dacPhaseVal pEnd B C G P x hn ((P u).symm j) st.phase ≤ st.vMax) ∧
    (∃ j ∈ st.received, dacPhaseVal pEnd B C G P x hn ((P u).symm j) st.phase = st.vMin) ∧
    (∃ j ∈ st.received, dacPhaseVal pEnd B C G P x hn ((P u).symm j) st.phase = st.vMax) := by
  induction m with
  | zero =>
    rw [dacAt_zero]
    simp only [dacReset, Finset.mem_singleton]
    refine ⟨trivial, ?_, ?_, ?_, ?_⟩
    · intro j hj
      subst hj
      refine ⟨0, le_rfl, ?_⟩
      rw [Equiv.symm_apply_apply, dacAt_zero]; rfl
    · intro j hj
      subst hj
      rw [Equiv.symm_apply_apply, dacPhaseVal_zero]
      exact ⟨le_rfl, le_rfl⟩
    · exact ⟨P u u, rfl, by rw [Equiv.symm_apply_apply, dacPhaseVal_zero]⟩
    · exact ⟨P u u, rfl, by rw [Equiv.symm_apply_apply, dacPhaseVal_zero]⟩
  | succ m ih =>
    by_cases ha : C.aliveAt (m / n) u
    swap
    · rw [dacAt_succ_of_not_alive _ _ _ _ _ _ _ _ _ ha]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      exact ⟨h1, fun j hj => by obtain ⟨m', hm', hp⟩ := h2 j hj; exact ⟨m', by omega, hp⟩,
        h3, h4, h5⟩
    set st := dacAt pEnd B C G P x hn m u
    set port : Fin n := ⟨m % n, Nat.mod_lt m (by omega)⟩
    set inbox := (dacSync n pEnd P).crashInbox B C G P (m / n)
      ((dacSync n pEnd P).crashState B C G P x (m / n)) u
    have hsucc : dacAt pEnd B C G P x hn (m + 1) u = dacStepPort pEnd st port (inbox port) :=
      dacAt_succ_of_alive pEnd B C G P x hn m u ha
    rw [hsucc]
    have hsp : st.selfPort = P u u := dacAt_selfPort pEnd B C G P x hn m u
    cases hmsg : inbox port with
    | none =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      exact ⟨h1, fun j hj => by obtain ⟨m', hm', hp⟩ := h2 j hj; exact ⟨m', by omega, hp⟩,
        h3, h4, h5⟩
    | some msg =>
      set w := (P u).symm port
      have hm0_le : (m / n) * n ≤ m := Nat.div_mul_le_self m n
      have hmsg_eq : msg = ⟨(dacAt pEnd B C G P x hn ((m / n) * n) w).val,
          (dacAt pEnd B C G P x hn ((m / n) * n) w).phase⟩ := by
        have hin := (dacSync n pEnd P).crashInbox_eq_some_sender B C G P (m / n)
          ((dacSync n pEnd P).crashState B C G P x (m / n)) u port hmsg
        simpa [dacSync, AnonProtocol.toSyncProtocol_send, dacProtocol, dacAt_mul, w] using hin
      have hw_phase : (dacAt pEnd B C G P x hn ((m / n) * n) w).phase = msg.phase := by
        rw [hmsg_eq]
      have hw_val : dacPhaseVal pEnd B C G P x hn w msg.phase = msg.val := by
        rw [← dacAt_val_eq_dacPhaseVal pEnd B C G P x hn hw_phase, hmsg_eq]
      simp only [dacStepPort]
      split_ifs with h1 h2 h3
      · have hu_phase : (dacAt pEnd B C G P x hn (m + 1) u).phase = msg.phase := by
          simp [hsucc, dacStepPort, hmsg, h1, dacReset]
        have hu_val : (dacAt pEnd B C G P x hn (m + 1) u).val = msg.val := by
          simp [hsucc, dacStepPort, hmsg, h1, dacReset]
        have hu_pv : dacPhaseVal pEnd B C G P x hn u msg.phase = msg.val := by
          rw [← dacAt_val_eq_dacPhaseVal pEnd B C G P x hn hu_phase, hu_val]
        simp only [dacReset, Finset.mem_singleton]
        refine ⟨trivial,
          fun j hj => by
            subst hj; rw [hsp, Equiv.symm_apply_apply]; exact ⟨m + 1, le_rfl, hu_phase⟩,
          fun j hj => by subst hj; rw [hsp, Equiv.symm_apply_apply, hu_pv]; exact ⟨le_rfl, le_rfl⟩,
          ⟨st.selfPort, rfl, by rw [hsp, Equiv.symm_apply_apply, hu_pv]⟩,
          ⟨st.selfPort, rfl, by rw [hsp, Equiv.symm_apply_apply, hu_pv]⟩⟩
      · have hu_phase : (dacAt pEnd B C G P x hn (m + 1) u).phase = st.phase + 1 := by
          rw [hsucc]
          simp only [dacStepPort, hmsg]
          split_ifs; rfl
        have hu_val : (dacAt pEnd B C G P x hn (m + 1) u).val =
            (min st.vMin msg.val + max st.vMax msg.val) / 2 := by
          rw [hsucc]
          simp only [dacStepPort, hmsg]
          split_ifs; rfl
        have hu_pv : dacPhaseVal pEnd B C G P x hn u (st.phase + 1) =
            (min st.vMin msg.val + max st.vMax msg.val) / 2 := by
          rw [← dacAt_val_eq_dacPhaseVal pEnd B C G P x hn hu_phase, hu_val]
        simp only [dacReset, Finset.mem_singleton]
        refine ⟨trivial,
          fun j hj => by
            subst hj; rw [hsp, Equiv.symm_apply_apply]; exact ⟨m + 1, le_rfl, hu_phase⟩,
          fun j hj => by subst hj; rw [hsp, Equiv.symm_apply_apply, hu_pv]; exact ⟨le_rfl, le_rfl⟩,
          ⟨st.selfPort, rfl, by rw [hsp, Equiv.symm_apply_apply, hu_pv]⟩,
          ⟨st.selfPort, rfl, by rw [hsp, Equiv.symm_apply_apply, hu_pv]⟩⟩
      · obtain ⟨hself, hreach, hbounds, ⟨jmin, hjmin, hvmin⟩, ⟨jmax, hjmax, hvmax⟩⟩ := ih
        have hpeq : msg.phase = st.phase := h2.1
        rw [hpeq] at hw_phase hw_val
        refine ⟨Finset.mem_insert_of_mem hself, ?_, ?_, ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact ⟨(m / n) * n, by omega, hw_phase⟩
          · obtain ⟨m', hm', hp'⟩ := hreach j hj'
            exact ⟨m', by omega, hp'⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · rw [hw_val]
            exact ⟨min_le_right _ _, le_max_right _ _⟩
          · obtain ⟨hl, hr⟩ := hbounds j hj'
            exact ⟨(min_le_left _ _).trans hl, hr.trans (le_max_left _ _)⟩
        · rcases le_total st.vMin msg.val with hle | hle
          · exact ⟨jmin, Finset.mem_insert_of_mem hjmin, by rw [hvmin, min_eq_left hle]⟩
          · exact ⟨port, Finset.mem_insert_self _ _, by rw [hw_val, min_eq_right hle]⟩
        · rcases le_total st.vMax msg.val with hle | hle
          · exact ⟨port, Finset.mem_insert_self _ _, by rw [hw_val, max_eq_right hle]⟩
          · exact ⟨jmax, Finset.mem_insert_of_mem hjmax, by rw [hvmax, max_eq_left hle]⟩
      · obtain ⟨hself, hreach, hbounds, hmin, hmax⟩ := ih
        exact ⟨hself,
          fun j hj => by obtain ⟨m', hm', hp'⟩ := hreach j hj; exact ⟨m', by omega, hp'⟩,
          hbounds, hmin, hmax⟩

/-! ### Claim 2 (`claim:AC-trim`), Lemma 1 (`eq:SmallAC-lem`), and Remark 1 -/

/-- The contraction interval of Lemma 1 (`eq:SmallAC-lem`, `main.tex:483`) for phase `p`,
using 0-based indices into `mSort V^(p)`:
`[(w_0 + w_{⌊n/2⌋}) / 2, (w_{n_p - ⌊n/2⌋ - 1} + w_{n_p - 1}) / 2]`. -/
noncomputable def dacTargetIcc (hn : 1 ≤ n) (p : ℕ)
    (hnp : n / 2 + 1 ≤ (dacPhaseMultiset pEnd B C G P x hn p).card) : Set ℝ :=
  let W := mSort (dacPhaseMultiset pEnd B C G P x hn p)
  have hlen : W.length = (dacPhaseMultiset pEnd B C G P x hn p).card := length_mSort _
  Set.Icc
    ((W[0]'(by omega) + W[n / 2]'(by omega)) / 2)
    ((W[W.length - n / 2 - 1]'(by omega) + W[W.length - 1]'(by omega)) / 2)

/-- **Claim 2 (`claim:AC-trim`, `main.tex:564-575`)**: if a node updates from phase `p` to
phase `p + 1` by collecting at least `⌊n/2⌋ + 1` distinct phase-`p` states, then its new value
`(min + max) / 2` lies in `dacTargetIcc p`. -/
theorem dac_phase_advance_mem_Icc (hn : 1 ≤ n) (p : ℕ)
    {S : Finset (Fin n)} (hS_sub : S ⊆ dacPhaseNodes pEnd B C G P x hn p)
    (hS_card : n / 2 + 1 ≤ S.card) :
    have hnp : n / 2 + 1 ≤ (dacPhaseMultiset pEnd B C G P x hn p).card := by
      simpa [dacPhaseMultiset] using hS_card.trans (Finset.card_le_card hS_sub)
    let T := S.val.map (fun u => dacPhaseVal pEnd B C G P x hn u p)
    (mMin T + mMax T) / 2 ∈ dacTargetIcc pEnd B C G P x hn p hnp := by
  intro hnp T
  set V := dacPhaseMultiset pEnd B C G P x hn p
  have hTS : T ≤ V := Multiset.map_le_map (Finset.val_le_iff.mpr hS_sub)
  have hTV : T.card ≤ V.card := Multiset.card_le_card hTS
  have hTcard : T.card = S.card := by simp [T]
  have h1 : 1 ≤ T.card := by omega
  have hlen : (mSort V).length = V.card := length_mSort V
  obtain ⟨hlo1, hlo2, hhi1, hhi2⟩ := submultiset_mMin_mMax_bounds hTS h1
  have hmid1 : (mSort V)[n / 2]'(by omega) ≤ mMax T :=
    (mSort_getElem_mono V (by omega) (by omega) (by omega)).trans hlo2
  have hmid2 : mMin T ≤ (mSort V)[(mSort V).length - n / 2 - 1]'(by omega) :=
    hhi1.trans (mSort_getElem_mono V (by omega) (by omega) (by omega))
  have hhi2' : mMax T ≤ (mSort V)[(mSort V).length - 1]'(by omega) := by
    convert hhi2 using 2; omega
  simp only [dacTargetIcc, Set.mem_Icc]
  constructor <;> linarith

/-- Key invariant: for every sub-step `m`, every node `u`, and every phase `p < (dacAt m u).phase`,
`(dacAt m u).val ∈ dacTargetIcc p`. -/
private lemma dacAt_val_mem_targetIcc (hn : 1 ≤ n)
    (hnp_all : ∀ p, n / 2 + 1 ≤ (dacPhaseMultiset pEnd B C G P x hn p).card)
    (m : ℕ) (u : Fin n) (p : ℕ) (hp : p < (dacAt pEnd B C G P x hn m u).phase) :
    (dacAt pEnd B C G P x hn m u).val ∈ dacTargetIcc pEnd B C G P x hn p (hnp_all p) := by
  induction m using Nat.strong_induction_on generalizing u p with
  | ind m ih =>
    cases m with
    | zero =>
      have h0 : (dacAt pEnd B C G P x hn 0 u).phase = 0 := by rw [dacAt_zero]; rfl
      omega
    | succ k =>
      by_cases ha : C.aliveAt (k / n) u
      swap
      · rw [dacAt_succ_of_not_alive _ _ _ _ _ _ _ _ _ ha] at hp ⊢
        exact ih k (Nat.lt_succ_self k) u p hp
      set st := dacAt pEnd B C G P x hn k u
      set port : Fin n := ⟨k % n, Nat.mod_lt k (by omega)⟩
      have hsucc := dacAt_succ_of_alive pEnd B C G P x hn k u ha
      change dacAt pEnd B C G P x hn (k + 1) u =
        dacStepPort pEnd st port ((dacSync n pEnd P).crashInbox B C G P (k / n)
          ((dacSync n pEnd P).crashState B C G P x (k / n)) u port) at hsucc
      rw [hsucc] at hp ⊢
      cases hmsg : (dacSync n pEnd P).crashInbox B C G P (k / n)
          ((dacSync n pEnd P).crashState B C G P x (k / n)) u port with
      | none =>
        rw [hmsg] at hp
        simp only [dacStepPort] at hp ⊢
        exact ih k (Nat.lt_succ_self k) u p hp
      | some msg =>
        rw [hmsg] at hp
        set w := (P u).symm port
        have hk0_le : (k / n) * n ≤ k := Nat.div_mul_le_self k n
        have hmsg_eq : msg = ⟨(dacAt pEnd B C G P x hn ((k / n) * n) w).val,
            (dacAt pEnd B C G P x hn ((k / n) * n) w).phase⟩ := by
          have hin := (dacSync n pEnd P).crashInbox_eq_some_sender B C G P (k / n)
            ((dacSync n pEnd P).crashState B C G P x (k / n)) u port hmsg
          simpa [dacSync_send, dacAt_mul, w] using hin
        simp only [dacStepPort] at hp ⊢
        split_ifs at hp ⊢ with h1 h2 h3
        · simp only [dacReset] at hp ⊢
          have hpw : p < (dacAt pEnd B C G P x hn ((k / n) * n) w).phase := by
            rw [hmsg_eq] at hp; exact hp
          rw [hmsg_eq]
          exact ih ((k / n) * n) (by omega) w p hpw
        · simp only [dacReset] at hp ⊢
          set r := st.phase
          have hpr : p ≤ r := by omega
          obtain ⟨hself, hreach, hbounds, ⟨jmin, hjmin, hvmin⟩, ⟨jmax, hjmax, hvmax⟩⟩ :=
            dacAt_buffer_inv pEnd B C G P x hn k u
          have hw_phase : (dacAt pEnd B C G P x hn ((k / n) * n) w).phase = r := by
            rw [hmsg_eq] at h2; exact h2.1
          have hw_val : dacPhaseVal pEnd B C G P x hn w r = msg.val := by
            rw [← dacAt_val_eq_dacPhaseVal pEnd B C G P x hn hw_phase, hmsg_eq]
          rcases hpr.eq_or_lt with hpeq | hplt
          · subst hpeq
            set R' := insert port st.received
            set S := R'.image (P u).symm
            have hS_sub : S ⊆ dacPhaseNodes pEnd B C G P x hn r := by
              intro z hz
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
              simp only [dacPhaseNodes, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact ⟨(k / n) * n, hw_phase.ge⟩
              · obtain ⟨m', _, hp'⟩ := hreach j hj'
                exact ⟨m', hp'.ge⟩
            have hS_card : n / 2 + 1 ≤ S.card := by
              rwa [Finset.card_image_of_injective _ (P u).symm.injective]
            set T := S.val.map (fun z => dacPhaseVal pEnd B C G P x hn z r)
            have hTne : T ≠ 0 := by
              have hcard : T.card = S.card := by simp [T]
              intro h; rw [h] at hcard; simp at hcard; omega
            have hmin_eq : min st.vMin msg.val = mMin T := by
              apply le_antisymm
              · obtain ⟨z, hz, hzeq⟩ := Multiset.mem_map.mp (mMin_mem hTne)
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
                rw [← hzeq]
                rcases Finset.mem_insert.mp hj with rfl | hj'
                · rw [hw_val]; exact min_le_right _ _
                · exact (min_le_left _ _).trans (hbounds j hj').1
              · refine le_min ?_ ?_
                · rw [← hvmin]
                  exact mMin_le_of_mem (Multiset.mem_map.mpr
                    ⟨(P u).symm jmin, Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hjmin),
                      rfl⟩)
                · rw [← hw_val]
                  exact mMin_le_of_mem (Multiset.mem_map.mpr
                    ⟨w, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), rfl⟩)
            have hmax_eq : max st.vMax msg.val = mMax T := by
              apply le_antisymm
              · refine max_le ?_ ?_
                · rw [← hvmax]
                  exact le_mMax_of_mem (Multiset.mem_map.mpr
                    ⟨(P u).symm jmax, Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hjmax),
                      rfl⟩)
                · rw [← hw_val]
                  exact le_mMax_of_mem (Multiset.mem_map.mpr
                    ⟨w, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), rfl⟩)
              · obtain ⟨z, hz, hzeq⟩ := Multiset.mem_map.mp (mMax_mem hTne)
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
                rw [← hzeq]
                rcases Finset.mem_insert.mp hj with rfl | hj'
                · rw [hw_val]; exact le_max_right _ _
                · exact (hbounds j hj').2.trans (le_max_left _ _)
            rw [hmin_eq, hmax_eq]
            exact dac_phase_advance_mem_Icc pEnd B C G P x hn r hS_sub hS_card
          · obtain ⟨m_min, hm_min_le, hph_min⟩ := hreach jmin hjmin
            obtain ⟨m_max, hm_max_le, hph_max⟩ := hreach jmax hjmax
            have hvmin_in : st.vMin ∈ dacTargetIcc pEnd B C G P x hn p (hnp_all p) := by
              rw [← hvmin, ← dacAt_val_eq_dacPhaseVal pEnd B C G P x hn hph_min]
              exact ih m_min (by omega) ((P u).symm jmin) p (hph_min.symm ▸ hplt)
            have hvmax_in : st.vMax ∈ dacTargetIcc pEnd B C G P x hn p (hnp_all p) := by
              rw [← hvmax, ← dacAt_val_eq_dacPhaseVal pEnd B C G P x hn hph_max]
              exact ih m_max (by omega) ((P u).symm jmax) p (hph_max.symm ▸ hplt)
            have hmsg_in : msg.val ∈ dacTargetIcc pEnd B C G P x hn p (hnp_all p) := by
              rw [hmsg_eq]
              exact ih ((k / n) * n) (by omega) w p (by omega)
            simp only [dacTargetIcc, Set.mem_Icc] at hvmin_in hvmax_in hmsg_in ⊢
            have hmin_lo : _ ≤ min st.vMin msg.val := le_min hvmin_in.1 hmsg_in.1
            have hmax_lo : _ ≤ max st.vMax msg.val := hvmax_in.1.trans (le_max_left _ _)
            have hmin_hi : min st.vMin msg.val ≤ _ := (min_le_left _ _).trans hvmin_in.2
            have hmax_hi : max st.vMax msg.val ≤ _ := max_le hvmax_in.2 hmsg_in.2
            constructor <;> linarith
        · exact ih k (Nat.lt_succ_self k) u p hp
        · exact ih k (Nat.lt_succ_self k) u p hp

/-- **Lemma 1 (`eq:SmallAC-lem`, `main.tex:478-485`)**: every phase-`(p + 1)` state value in
`V^(p+1)` (and hence every chronological prefix `V_k^(p+1)`) lies in `dacTargetIcc p`. -/
theorem dac_phase_subset_Icc (hn : 1 ≤ n)
    (hnp_all : ∀ p, n / 2 + 1 ≤ (dacPhaseMultiset pEnd B C G P x hn p).card)
    (p : ℕ) {v : ℝ} (hv : v ∈ dacPhaseMultiset pEnd B C G P x hn (p + 1)) :
    v ∈ dacTargetIcc pEnd B C G P x hn p (hnp_all p) := by
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hv
  have hu' : u ∈ dacPhaseNodes pEnd B C G P x hn (p + 1) := Finset.mem_def.mpr hu
  have hreach : dacReachesPhase pEnd B C G P x hn u (p + 1) := by
    simp only [dacPhaseNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
    exact hu'
  have hspec := dacEntryStep_spec pEnd B C G P x hn hreach
  exact dacAt_val_mem_targetIcc pEnd B C G P x hn hnp_all
    (dacEntryStep pEnd B C G P x hn u (p + 1)) u p (by omega)

/-- **Remark 1 (`main.tex:582-591`)**: Algorithm DAC has convergence rate `1/2`:
`range(V^(p+1)) ≤ (1/2) * range(V^(p))` for every `p ≥ 0`. -/
theorem dac_convergence_rate_half (hn : 1 ≤ n)
    (hnp_all : ∀ p, n / 2 + 1 ≤ (dacPhaseMultiset pEnd B C G P x hn p).card) :
    HasConvergenceRate (fun p => dacPhaseMultiset pEnd B C G P x hn p) (1 / 2 : ℝ) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun p => ?_⟩
  set V := dacPhaseMultiset pEnd B C G P x hn p
  have hlen : (mSort V).length = V.card := length_mSort V
  have hnp : n / 2 + 1 ≤ V.card := hnp_all p
  have hcard_le : V.card ≤ n := by
    simp only [V, dacPhaseMultiset, Multiset.card_map, ← Finset.card_def]
    exact (Finset.card_le_univ _).trans (by simp)
  have hidx_le : (mSort V).length - n / 2 - 1 ≤ n / 2 := by omega
  have hw_mid : (mSort V)[(mSort V).length - n / 2 - 1]'(by omega) ≤
      (mSort V)[n / 2]'(by omega) :=
    mSort_getElem_mono V (by omega) (by omega) hidx_le
  have hw_lo : (mSort V)[0]'(by omega) ≤ (mSort V)[(mSort V).length - n / 2 - 1]'(by omega) :=
    mSort_getElem_mono V (by omega) (by omega) (Nat.zero_le _)
  have hw_hi : (mSort V)[n / 2]'(by omega) ≤ (mSort V)[(mSort V).length - 1]'(by omega) :=
    mSort_getElem_mono V (by omega) (by omega) (by omega)
  have hab : ((mSort V)[0]'(by omega) + (mSort V)[n / 2]'(by omega)) / 2 ≤
      ((mSort V)[(mSort V).length - n / 2 - 1]'(by omega) +
        (mSort V)[(mSort V).length - 1]'(by omega)) / 2 := by
    linarith
  have hrng : mRange (dacPhaseMultiset pEnd B C G P x hn (p + 1)) ≤
      ((mSort V)[(mSort V).length - n / 2 - 1]'(by omega) +
        (mSort V)[(mSort V).length - 1]'(by omega)) / 2 -
      ((mSort V)[0]'(by omega) + (mSort V)[n / 2]'(by omega)) / 2 :=
    mRange_le_of_subset_Icc hab (fun v hv => dac_phase_subset_Icc pEnd B C G P x hn hnp_all p hv)
  have hmin : (mSort V)[0]'(by omega) = mMin V := mSort_zero_eq_mMin (by omega)
  have hmax : (mSort V)[(mSort V).length - 1]'(by omega) = mMax V := mSort_last_eq_mMax (by omega)
  rw [mRange_eq_sub V]
  linarith

/-! ### Convex-Hull Validity of DAC (`main.tex:434`) -/

/-- Every state value (and stored `vMin`, `vMax`) in DAC remains inside any closed interval
`[lo, hi]` containing all initial inputs (`main.tex:434`). -/
private lemma dacAt_mem_Icc_init (hn : 1 ≤ n) {lo hi : ℝ} (hx : ∀ k, x k ∈ Set.Icc lo hi)
    (m : ℕ) (u : Fin n) :
    (dacAt pEnd B C G P x hn m u).val ∈ Set.Icc lo hi ∧
    (dacAt pEnd B C G P x hn m u).vMin ∈ Set.Icc lo hi ∧
    (dacAt pEnd B C G P x hn m u).vMax ∈ Set.Icc lo hi := by
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    cases m with
    | zero =>
      rw [dacAt_zero]
      exact ⟨hx u, hx u, hx u⟩
    | succ k =>
      by_cases ha : C.aliveAt (k / n) u
      swap
      · rw [dacAt_succ_of_not_alive _ _ _ _ _ _ _ _ _ ha]
        exact ih k (Nat.lt_succ_self k) u
      set st := dacAt pEnd B C G P x hn k u
      set port : Fin n := ⟨k % n, Nat.mod_lt k (by omega)⟩
      rw [dacAt_succ_of_alive _ _ _ _ _ _ _ _ _ ha]
      obtain ⟨hval, hmin, hmax⟩ := ih k (Nat.lt_succ_self k) u
      cases hmsg : (dacSync n pEnd P).crashInbox B C G P (k / n)
          ((dacSync n pEnd P).crashState B C G P x (k / n)) u port with
      | none =>
        exact ⟨hval, hmin, hmax⟩
      | some msg =>
        set w := (P u).symm port
        have hk0_le : (k / n) * n ≤ k := Nat.div_mul_le_self k n
        have hmsg_val : msg.val = (dacAt pEnd B C G P x hn ((k / n) * n) w).val := by
          have hin := (dacSync n pEnd P).crashInbox_eq_some_sender B C G P (k / n)
            ((dacSync n pEnd P).crashState B C G P x (k / n)) u port hmsg
          have := congrArg DACMsg.val hin
          simpa [dacSync_send, dacAt_mul, w] using this
        have hmsg_in : msg.val ∈ Set.Icc lo hi := by
          rw [hmsg_val]; exact (ih ((k / n) * n) (by omega) w).1
        simp only [dacStepPort]
        split_ifs
        · exact ⟨hmsg_in, hmsg_in, hmsg_in⟩
        · have hmin' : min st.vMin msg.val ∈ Set.Icc lo hi :=
            ⟨le_min hmin.1 hmsg_in.1, (min_le_left _ _).trans hmin.2⟩
          have hmax' : max st.vMax msg.val ∈ Set.Icc lo hi :=
            ⟨hmax.1.trans (le_max_left _ _), max_le hmax.2 hmsg_in.2⟩
          have havg : (min st.vMin msg.val + max st.vMax msg.val) / 2 ∈ Set.Icc lo hi :=
            ⟨by linarith [hmin'.1, hmax'.1], by linarith [hmin'.2, hmax'.2]⟩
          exact ⟨havg, havg, havg⟩
        · exact ⟨hval, ⟨le_min hmin.1 hmsg_in.1, (min_le_left _ _).trans hmin.2⟩,
            ⟨hmax.1.trans (le_max_left _ _), max_le hmax.2 hmsg_in.2⟩⟩
        · exact ⟨hval, hmin, hmax⟩

/-- **Validity of DAC (`main.tex:434`)**: every output of DAC lies in the convex hull of the
initial inputs. -/
theorem dac_validity (hn : 1 ≤ n) {lo hi : ℝ} (hx : ∀ k, x k ∈ Set.Icc lo hi)
    (u : Fin n) (t : ℕ) (v : ℝ)
    (hv : (dacSync n pEnd P).output ((dacSync n pEnd P).crashState B C G P x t u) = some v) :
    v ∈ Set.Icc lo hi := by
  rw [← dacAt_mul pEnd B C G P x hn t u] at hv
  simp only [dacSync, AnonProtocol.toSyncProtocol_output, dacProtocol] at hv
  obtain ⟨_, rfl⟩ := dacAt_decided_eq_dacPhaseVal pEnd B C G P x hn hv
  exact (dacAt_mem_Icc_init pEnd B C G P x hn hx _ u).1

/-! ### Repaired Termination of DAC under Fault-Free `(T, ⌊n/2⌋)`-dynaDegree -/

/-- Phase progress of DAC: under fault-free `(T, ⌊n/2⌋)`-dynaDegree and `n ≥ 2`, every
fault-free node reaches phase `≥ p` by round `p * T`. -/
theorem dac_phase_progress (hn2 : 2 ≤ n) {T : ℕ}
    (hG : SatisfiesFaultFreeDynaDegree G B T (n / 2)) (p : ℕ) :
    ∀ u ∉ B, p ≤ ((dacSync n pEnd P).crashState B C G P x (p * T) u).phase := by
  have hn : 1 ≤ n := by omega
  induction p with
  | zero =>
    intro u _
    exact Nat.zero_le _
  | succ p ih =>
    intro u hu
    by_contra hlt
    push Not at hlt
    have hstart : p ≤ ((dacSync n pEnd P).crashState B C G P x (p * T) u).phase := ih u hu
    -- Node `u` remains at phase `p` throughout the entire window `[p*T, (p+1)*T]`.
    have hphase_eq : ∀ m, p * T * n ≤ m → m ≤ (p + 1) * T * n →
        (dacAt pEnd B C G P x hn m u).phase = p := by
      intro m hlo hhi
      have h1 := dacAt_phase_mono pEnd B C G P x hn hlo u
      have h2 := dacAt_phase_mono pEnd B C G P x hn hhi u
      rw [dacAt_mul] at h1 h2
      omega
    set S := G.aggHonestInNeighbors B T (p * T) u
    have hScard : n / 2 ≤ S.card := hG.deg_ge (p * T) u hu
    have hsub : insert (P u u) (S.image (P u)) ⊆
        (dacAt pEnd B C G P x hn ((p + 1) * T * n) u).received := by
      intro port hport
      rcases Finset.mem_insert.mp hport with rfl | hmem
      · rw [← dacAt_selfPort pEnd B C G P x hn ((p + 1) * T * n) u]
        exact (dacAt_buffer_inv pEnd B C G P x hn ((p + 1) * T * n) u).1
      · obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨hwB, r, hr1, hr2, hadj⟩ := (G.mem_aggHonestInNeighbors B T (p * T) u w).mp hwS
        have hwu : w ≠ u := fun h => G.irrefl r u (h ▸ hadj)
        have hw_ph : p ≤ ((dacSync n pEnd P).crashState B C G P x r w).phase := by
          have := ih w hwB
          have hmono := dacAt_phase_mono pEnd B C G P x hn (Nat.mul_le_mul_right n hr1) w
          rw [dacAt_mul, dacAt_mul] at hmono
          exact this.trans hmono
        set m := r * n + (P u w).1
        have hm_lo : p * T * n ≤ m := by
          have : p * T * n ≤ r * n := Nat.mul_le_mul_right n hr1
          omega
        have hm1_hi : m + 1 ≤ (p + 1) * T * n := by
          have h1 : r + 1 ≤ (p + 1) * T := by
            have : (p + 1) * T = p * T + T := by ring
            omega
          have h2 : (r + 1) * n ≤ (p + 1) * T * n := Nat.mul_le_mul_right n h1
          have h3 : (P u w).1 < n := (P u w).isLt
          have h4 : (r + 1) * n = r * n + n := by ring
          omega
        have hm_ph : (dacAt pEnd B C G P x hn m u).phase = p :=
          hphase_eq m hm_lo (Nat.le_of_succ_le hm1_hi)
        have hm1_ph : (dacAt pEnd B C G P x hn (m + 1) u).phase = p :=
          hphase_eq (m + 1) (Nat.le_succ_of_le hm_lo) hm1_hi
        have hdiv : m / n = r := by
          have hlt' : (P u w).1 < n := (P u w).isLt
          calc (r * n + (P u w).1) / n = (n * r + (P u w).1) / n := by rw [Nat.mul_comm]
            _ = r + (P u w).1 / n := Nat.mul_add_div (by omega) r _
            _ = r := by rw [Nat.div_eq_of_lt hlt', add_zero]
        have hmod : (⟨m % n, Nat.mod_lt m (by omega)⟩ : Fin n) = P u w := by
          apply Fin.ext
          change (r * n + (P u w).1) % n = (P u w).1
          rw [Nat.mul_comm r n, Nat.mul_add_mod, Nat.mod_eq_of_lt (P u w).isLt]
        have hinbox : (dacSync n pEnd P).crashInbox B C G P r
            ((dacSync n pEnd P).crashState B C G P x r) u (P u w) =
            some ⟨((dacSync n pEnd P).crashState B C G P x r w).val,
              ((dacSync n pEnd P).crashState B C G P x r w).phase⟩ := by
          have h := (dacSync n pEnd P).crashInbox_of_adj B C G P r
            ((dacSync n pEnd P).crashState B C G P x r) hadj (C.honest_transmits r hwB u)
          simpa [dacSync, AnonProtocol.toSyncProtocol_send, dacProtocol] using h
        have hin_m1 : P u w ∈ (dacAt pEnd B C G P x hn (m + 1) u).received := by
          have hstep := dacAt_succ_of_alive pEnd B C G P x hn m u
            (by rw [hdiv]; exact C.honest_aliveAt r hu)
          rw [hdiv, hmod, hinbox] at hstep
          rw [hstep] at hm1_ph ⊢
          simp only [dacStepPort] at hm1_ph ⊢
          split_ifs at hm1_ph ⊢ with h1 h2 h3
          · simp only [dacReset] at hm1_ph; omega
          · simp only [dacReset] at hm1_ph; omega
          · exact Finset.mem_insert_self _ _
          · by_contra hnot
            exact h2 ⟨by omega, hnot⟩
        have hpT_le : p * T * n ≤ (p + 1) * T * n :=
          Nat.mul_le_mul_right n (Nat.mul_le_mul_right T (Nat.le_succ p))
        have hsub_end := dacAt_received_subset_of_phase_eq pEnd B C G P x hn hm1_hi u
          (by rw [hm1_ph, hphase_eq ((p + 1) * T * n) hpT_le le_rfl])
        exact hsub_end hin_m1
    have hu_not_img : P u u ∉ S.image (P u) := by
      intro hmem
      obtain ⟨w, hwS, hw_eq⟩ := Finset.mem_image.mp hmem
      have hwu : w = u := (P u).injective hw_eq
      subst hwu
      obtain ⟨_, r, _, _, hadj⟩ := (G.mem_aggHonestInNeighbors B T (p * T) w w).mp hwS
      exact G.irrefl r w hadj
    have hcard_ge : n / 2 + 1 ≤
        (dacAt pEnd B C G P x hn ((p + 1) * T * n) u).received.card := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu_not_img,
        Finset.card_image_of_injective _ (P u).injective] at h1
      omega
    have hcard_lt := dacAt_received_card_lt pEnd B C G P x hn2 ((p + 1) * T * n) u
    omega

/-- **Termination of DAC** under fault-free `(T, ⌊n/2⌋)`-dynaDegree (`main.tex:434`, repaired
from literal `def:ddegree` L245): every fault-free node outputs by round `pEnd * T`. -/
theorem dac_termination (hn2 : 2 ≤ n) {T : ℕ}
    (hG : SatisfiesFaultFreeDynaDegree G B T (n / 2)) (u : Fin n) (hu : u ∉ B) :
    ∃ v, (dacSync n pEnd P).output
      ((dacSync n pEnd P).crashState B C G P x (pEnd * T) u) = some v := by
  have hn : 1 ≤ n := by omega
  have hph := dac_phase_progress pEnd B C G P x hn2 hG pEnd u hu
  rw [← dacAt_mul pEnd B C G P x hn (pEnd * T) u] at hph ⊢
  simp only [dacSync, AnonProtocol.toSyncProtocol_output, dacProtocol]
  exact Option.isSome_iff_exists.mp (dacAt_decided_of_phase_ge pEnd B C G P x hn _ u hph)

/-- **Theorem 3 (`thm:DAC-converge`, `eq:p-end-crash`, `main.tex:595-602`)**: Algorithm DAC
with `pEnd = ⌈log_{1/2}(ε)⌉` satisfies `ε`-agreement under fault-free `(T, ⌊n/2⌋)`-dynaDegree
and `n ≥ 2f + 1` (`n ≥ 2`). -/
theorem dac_eps_agreement (hn2 : 2 ≤ n) {f T : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hB : B.card ≤ f) (hnf : 2 * f + 1 ≤ n)
    (hG : SatisfiesFaultFreeDynaDegree G B T (n / 2))
    (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1)
    {u v : Fin n} {t₁ t₂ : ℕ} {d₁ d₂ : ℝ}
    (hd₁ : (dacSync n (dacPend ε) P).output
      ((dacSync n (dacPend ε) P).crashState B C G P x t₁ u) = some d₁)
    (hd₂ : (dacSync n (dacPend ε) P).output
      ((dacSync n (dacPend ε) P).crashState B C G P x t₂ v) = some d₂) :
    |d₁ - d₂| ≤ ε := by
  have hn : 1 ≤ n := by omega
  have hnp_all : ∀ p, n / 2 + 1 ≤ (dacPhaseMultiset (dacPend ε) B C G P x hn p).card := by
    intro p
    have hsub : Bᶜ ⊆ dacPhaseNodes (dacPend ε) B C G P x hn p := by
      intro w hw
      simp only [Finset.mem_compl] at hw
      simp only [dacPhaseNodes, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p * T * n, by rw [dacAt_mul]; exact dac_phase_progress _ B C G P x hn2 hG p w hw⟩
    have hcard_compl : Bᶜ.card = n - B.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hcard_le := Finset.card_le_card hsub
    simp only [dacPhaseMultiset, Multiset.card_map, ← Finset.card_def]
    omega
  have hrate := dac_convergence_rate_half (dacPend ε) B C G P x hn hnp_all
  have hrng_p := mRange_le_pow_mul_of_hasConvergenceRate hrate (dacPend ε)
  have hrng0 : mRange (dacPhaseMultiset (dacPend ε) B C G P x hn 0) ≤ 1 := by
    rw [dacPhaseMultiset_zero]
    have h := mRange_le_of_subset_Icc (S := Finset.univ.val.map x) (a := (0 : ℝ)) (b := 1)
      (by norm_num) (fun y hy => by
        obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hy
        exact hx k)
    linarith
  rw [← dacAt_mul (dacPend ε) B C G P x hn t₁ u] at hd₁
  rw [← dacAt_mul (dacPend ε) B C G P x hn t₂ v] at hd₂
  simp only [dacSync, AnonProtocol.toSyncProtocol_output, dacProtocol] at hd₁ hd₂
  obtain ⟨hr₁, rfl⟩ := dacAt_decided_eq_dacPhaseVal (dacPend ε) B C G P x hn hd₁
  obtain ⟨hr₂, rfl⟩ := dacAt_decided_eq_dacPhaseVal (dacPend ε) B C G P x hn hd₂
  have hmem₁ : dacPhaseVal (dacPend ε) B C G P x hn u (dacPend ε) ∈
      dacPhaseMultiset (dacPend ε) B C G P x hn (dacPend ε) := by
    refine Multiset.mem_map.mpr ⟨u, Finset.mem_def.mp ?_, rfl⟩
    simp only [dacPhaseNodes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hr₁
  have hmem₂ : dacPhaseVal (dacPend ε) B C G P x hn v (dacPend ε) ∈
      dacPhaseMultiset (dacPend ε) B C G P x hn (dacPend ε) := by
    refine Multiset.mem_map.mpr ⟨v, Finset.mem_def.mp ?_, rfl⟩
    simp only [dacPhaseNodes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hr₂
  calc |dacPhaseVal (dacPend ε) B C G P x hn u (dacPend ε) -
        dacPhaseVal (dacPend ε) B C G P x hn v (dacPend ε)|
      ≤ mRange (dacPhaseMultiset (dacPend ε) B C G P x hn (dacPend ε)) :=
        abs_sub_le_mRange hmem₁ hmem₂
    _ ≤ (1 / 2 : ℝ) ^ dacPend ε * mRange (dacPhaseMultiset (dacPend ε) B C G P x hn 0) := hrng_p
    _ ≤ (1 / 2 : ℝ) ^ dacPend ε * 1 :=
        mul_le_mul_of_nonneg_left hrng0 (by positivity)
    _ = (1 / 2 : ℝ) ^ dacPend ε := mul_one _
    _ ≤ ε := half_pow_dacPend_le hε

end DACAnalysis

/-- **Complete Crash-Tolerant Approximate Consensus Correctness of Algorithm DAC**:
for every `n ≥ 2`, `n ≥ 2f + 1`, `ε > 0`, every static port numbering `P`, and every unknown
finite `T ≥ 1`, Algorithm DAC solves crash-tolerant `ε`-approximate consensus under fault-free
`(T, ⌊n/2⌋)`-dynaDegree. -/
theorem dac_solvesCrashApproxConsensusFF {n f T : ℕ} {ε : ℝ} (hn2 : 2 ≤ n) (hnf : 2 * f + 1 ≤ n)
    (hε : 0 < ε) (P : PortNumbering n) :
    (dacSync n (dacPend ε) P).SolvesCrashApproxConsensusFF P f T (n / 2) ε where
  termination B _ C G hG x _ i hi := by
    obtain ⟨v, hv⟩ := dac_termination (dacPend ε) B C G P x hn2 hG i hi
    exact ⟨dacPend ε * T, v, hv⟩
  validity B _ C G _ x lo hi _ hIcc i _ t v hv :=
    dac_validity (dacPend ε) B C G P x (by omega) hIcc i t v hv
  agreement B hB C G hG x hx _ _ _ _ _ _ _ _ hv₁ hv₂ :=
    dac_eps_agreement B C G P x hn2 hε hB hnf hG hx hv₁ hv₂

/-! ### Counterexample to DAC Termination under Literal Definition 1 (`main.tex:245`) -/

/-- The 3-node static graph `{(2, 0), (2, 1)}` where only crashed node `2` has outgoing links to
the fault-free nodes `0` and `1`. -/
def dacCounterexampleGraph : DynamicGraph 3 :=
  DynamicGraph.ofAdj (fun _ u v => u = 2 ∧ v ≠ 2) (fun _ _ h => h.2 h.1)

/-- **Discrepancy counterexample (`main.tex:245, 434`)**: under literal Definition 1 (where
incoming neighbors need not be fault-free), for `n = 3, f = 1, T = 1, D = ⌊3/2⌋ = 1`, node `2`
crashes immediately at round `0`, `dacCounterexampleGraph` satisfies strict literal `(1, 1)`-
dynaDegree, yet Algorithm DAC (with any `pEnd ≥ 1`) never advances past phase `0` and never
outputs at fault-free nodes `0` and `1`. -/
theorem dac_termination_counterexample_literal_dynaDegree {pEnd : ℕ} (hp : 1 ≤ pEnd) :
    let B : Finset (Fin 3) := {2}
    let C := CrashPattern.immediate B
    let P := PortNumbering.id 3
    let x : Fin 3 → ℝ := fun _ => 0
    B.card ≤ 1 ∧ 2 * 1 + 1 ≤ 3 ∧
    SatisfiesDynaDegreeStrict dacCounterexampleGraph B 1 (3 / 2) ∧
    (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ t : ℕ, ∀ u : Fin 3, u ∉ B →
      ((dacSync 3 pEnd P).crashState B C dacCounterexampleGraph P x t u).phase = 0 ∧
      (dacSync 3 pEnd P).output
        ((dacSync 3 pEnd P).crashState B C dacCounterexampleGraph P x t u) = none := by
  intro B C P x
  refine ⟨by simp [B], by omega, ?_, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
  · refine ⟨by omega, ⟨le_rfl, by omega, fun t v hv => ?_⟩⟩
    have hv2 : v ≠ 2 := by simpa [B] using hv
    have hmem : (2 : Fin 3) ∈ dacCounterexampleGraph.aggInNeighbors 1 t v := by
      rw [DynamicGraph.mem_aggInNeighbors]
      exact ⟨t, le_rfl, by omega, by simp [dacCounterexampleGraph, hv2]⟩
    exact Finset.one_le_card.mpr ⟨2, hmem⟩
  · have hstate : ∀ t : ℕ, ∀ u : Fin 3, u ∉ B →
        (dacSync 3 pEnd P).crashState B C dacCounterexampleGraph P x t u =
          dacReset pEnd u 0 0 none := by
      intro t
      induction t with
      | zero =>
        intro u _
        rw [SyncProtocol.crashState_zero]
        simp [dacSync, AnonProtocol.toSyncProtocol_init, dacProtocol, P, x]
      | succ t ih =>
        intro u hu
        have hu_init := ih u hu
        have hstep : ∀ port : Fin 3,
            dacStepPort pEnd (dacReset pEnd u 0 0 none) port
              ((dacSync 3 pEnd P).crashInbox B C dacCounterexampleGraph P t
                ((dacSync 3 pEnd P).crashState B C dacCounterexampleGraph P x t) u port) =
            dacReset pEnd u 0 0 none := by
          intro port
          by_cases hpu : port = u
          · subst hpu
            have hself := (dacSync 3 pEnd P).crashInbox_self B C dacCounterexampleGraph P t
              ((dacSync 3 pEnd P).crashState B C dacCounterexampleGraph P x t) port
            have hpi : P port port = port := by simp [P]
            rw [hpi] at hself
            rw [hself, dacSync_send, hu_init]
            simp [dacStepPort, dacReset]
          · have hnot : ¬ (dacCounterexampleGraph.adj t ((P u).symm port) u ∧
                C.transmits t ((P u).symm port) u) := by
              simp only [P, PortNumbering.id_apply, Equiv.refl_symm, Equiv.refl_apply,
                dacCounterexampleGraph, DynamicGraph.adj_ofAdj]
              rintro ⟨⟨rfl, _⟩, htr⟩
              exact CrashPattern.immediate_not_transmits t (by simp [B]) u htr
            have hne : (P u).symm port ≠ u := by
              simpa [P, PortNumbering.id_apply] using hpu
            have hnone := (dacSync 3 pEnd P).crashInbox_of_not_deliver B C dacCounterexampleGraph
              P t ((dacSync 3 pEnd P).crashState B C dacCounterexampleGraph P x t) hne hnot
            rw [hnone]
            rfl
        rw [SyncProtocol.crashState_succ_of_alive _ B C dacCounterexampleGraph P x t
          (C.honest_aliveAt t hu), dacSync_update, hu_init]
        unfold dacUpdate
        have hfin : List.finRange 3 = [0, 1, 2] := by decide
        rw [hfin]
        simp only [List.foldl_cons, List.foldl_nil, hstep]
    intro t u hu
    rw [hstate t u hu]
    have hnotle : ¬ pEnd ≤ 0 := by omega
    simp [dacSync, AnonProtocol.toSyncProtocol_output, dacProtocol, dacReset, hnotle]

/-- Joint non-vacuity witness for DAC: on `n = 3, f = 1, T = 1, ε = 1/2` with complete graph and
one faulty node, all hypotheses of `dac_solvesCrashApproxConsensusFF` and `dac_termination` are
jointly inhabited and produce agreeing valid outputs. -/
theorem dac_nonvacuity_witness :
    let n := 3
    let f := 1
    let T := 1
    let ε : ℝ := 1 / 2
    let B : Finset (Fin 3) := {2}
    let P := PortNumbering.id 3
    2 ≤ n ∧ 2 * f + 1 ≤ n ∧ (0 : ℝ) < ε ∧ B.card ≤ f ∧
    SatisfiesFaultFreeDynaDegree (DynamicGraph.complete 3) B T (n / 2) ∧
    (dacSync n (dacPend ε) P).SolvesCrashApproxConsensusFF P f T (n / 2) ε := by
  refine ⟨by omega, by omega, by norm_num, by simp, ?_,
    dac_solvesCrashApproxConsensusFF (by omega) (by omega) (by norm_num) _⟩
  exact satisfiesFaultFreeDynaDegree_complete {2} le_rfl (by simp)

end Papers.arxiv_2405_03017
