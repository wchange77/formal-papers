module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyi Nie, Nian Si, Zijie Zhou, "A
   Queueing-Theoretic Framework for Stability Analysis of LLM Inference with KV Cache Memory
   Constraints", arXiv:2605.04595 (v1), https://arxiv.org/abs/2605.04595v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LLM Inference Queueing State Carriers, KV Cache Footprints, and Service Parameters

Core state carriers, lifetime cumulative KV cache usage $g(s, o)$, remaining cumulative memory
demand $v_i(t)$, single-step KV cache demand, valid joint request-size distributions, critical
processing rate $\mu$, and memory slack $\delta$ for `arXiv:2605.04595v1` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2605_04595.ActiveRequest`, `Papers.arxiv_2605_04595.QueueState`,
  `Papers.arxiv_2605_04595.ValidRequestDist`: uncompleted LLM requests with chunked prefill and
  decode progress, KV cache memory capacity invariant, and valid joint request-size laws.
- `Papers.arxiv_2605_04595.lifetimeMemory`, `Papers.arxiv_2605_04595.remDemand`,
  `Papers.arxiv_2605_04595.stepDemand`, `Papers.arxiv_2605_04595.unprocessedTokens`: lifetime
  cumulative memory usage $g(s, o)$, remaining cumulative memory demand $v_i(t)$, single-step KV
  cache demand, and unprocessed token backlog.
- `Papers.arxiv_2605_04595.processingRate`, `Papers.arxiv_2605_04595.memorySlack`: critical
  processing rate $\mu = M / (\bar{b}\,\mathbb{E}[g(s,o)])$ and memory slack
  $\delta = \mathrm{ess\,sup}_{s,o}(s+o)/M$.

## Source correspondence

Source files: `model.tex`,
`theory.tex`,
and `proof.tex`.

## Formalization Notes

In `proof.tex` lines 98--109, the two algebraic closed forms for
$v_i(t)$ overcount the defining arithmetic series in lines 90--96 by $c_i^t \hat{s}$ in the
prefill branch and by $s_i + d_i^t$ in the decode branch; see `remDemand_lt_eq_closedForm`,
`remDemand_ge_eq_closedForm`, `proof_tex_branch1_discrepancy`, `proof_tex_branch2_discrepancy`,
and `proof_tex_closedForm_counterexamples`, and `README.md#formalization-notes`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2605_04595

/-! ### 1. Request and Queue State Carriers -/

/-- An uncompleted LLM inference request with chunk size `sHat`, prompt token length `promptLen`,
decode token length `decodeLen`, completed prefill chunks `prefillDone`, completed decode tokens
`decodeDone`, and GPU KV cache residency flag `inGPU`. -/
structure ActiveRequest (sHat : ℕ) where
  /-- Input prompt length $s_i > 0$ in tokens. -/
  promptLen : ℕ
  /-- Output decode length $o_i > 0$ in tokens. -/
  decodeLen : ℕ
  /-- Number of completed prefill chunks $c_i \in \{0, \dots, s_i/\hat{s}\}$. -/
  prefillDone : ℕ
  /-- Number of completed output decode tokens $d_i \in \{0, \dots, o_i\}$. -/
  decodeDone : ℕ
  /-- Whether this request's KV cache is currently resident on the GPU. -/
  inGPU : Bool
  /-- Prompt length is strictly positive. -/
  promptLen_pos : 0 < promptLen
  /-- Decode length is strictly positive. -/
  decodeLen_pos : 0 < decodeLen
  /-- Chunk size `sHat` divides `promptLen`. -/
  chunk_dvd : sHat ∣ promptLen
  /-- Completed prefill chunks do not exceed `promptLen / sHat`. -/
  prefillDone_le : prefillDone ≤ promptLen / sHat
  /-- Completed decode tokens do not exceed `decodeLen`. -/
  decodeDone_le : decodeDone ≤ decodeLen
  /-- During the prefill phase, no decode tokens have been generated. -/
  decode_zero_of_prefill_lt : prefillDone < promptLen / sHat → decodeDone = 0
  /-- Waiting requests (`prefillDone = 0`) occupy no GPU KV cache. -/
  inGPU_zero_of_prefill_zero : prefillDone = 0 → inGPU = false
  /-- The request still has at least one unprocessed chunk or decode token. -/
  uncompleted : prefillDone < promptLen / sHat ∨ decodeDone < decodeLen

namespace ActiveRequest

/-- Extensionality for `ActiveRequest` via its five natural/boolean coordinates. -/
@[ext]
theorem ext {sHat : ℕ} {r₁ r₂ : ActiveRequest sHat}
    (h₁ : r₁.promptLen = r₂.promptLen) (h₂ : r₁.decodeLen = r₂.decodeLen)
    (h₃ : r₁.prefillDone = r₂.prefillDone) (h₄ : r₁.decodeDone = r₂.decodeDone)
    (h₅ : r₁.inGPU = r₂.inGPU) : r₁ = r₂ := by
  cases r₁; cases r₂; simp only [mk.injEq]; exact ⟨h₁, h₂, h₃, h₄, h₅⟩

/-- Injects `ActiveRequest sHat` into `ℕ × ℕ × ℕ × ℕ × Bool`. -/
def toProd {sHat : ℕ} (r : ActiveRequest sHat) : ℕ × ℕ × ℕ × ℕ × Bool :=
  (r.promptLen, r.decodeLen, r.prefillDone, r.decodeDone, r.inGPU)

/-- Injectivity of `ActiveRequest.toProd`. -/
theorem toProd_injective (sHat : ℕ) :
    Function.Injective (toProd (sHat := sHat)) := by
  intro r₁ r₂ h
  simp only [toProd, Prod.mk.injEq] at h
  exact ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- `ActiveRequest sHat` is countable for every chunk size `sHat`. -/
instance instCountable (sHat : ℕ) : Countable (ActiveRequest sHat) :=
  Function.Injective.countable (toProd_injective sHat)

/-- Decidable equality on `ActiveRequest sHat`. -/
instance instDecidableEq (sHat : ℕ) : DecidableEq (ActiveRequest sHat) :=
  Function.Injective.decidableEq (toProd_injective sHat)

end ActiveRequest

/-- Constructs a newly arrived waiting request (`prefillDone = 0`, `decodeDone = 0`,
`inGPU = false`) of prompt length `s` and decode length `o`. -/
def waitingRequest (sHat s o : ℕ) (hs : 0 < s) (ho : 0 < o) (hdvd : sHat ∣ s) :
    ActiveRequest sHat where
  promptLen := s
  decodeLen := o
  prefillDone := 0
  decodeDone := 0
  inGPU := false
  promptLen_pos := hs
  decodeLen_pos := ho
  chunk_dvd := hdvd
  prefillDone_le := Nat.zero_le _
  decodeDone_le := Nat.zero_le _
  decode_zero_of_prefill_lt := fun _ ↦ rfl
  inGPU_zero_of_prefill_zero := fun _ ↦ rfl
  uncompleted := Or.inr ho

@[simp]
theorem waitingRequest_promptLen (sHat s o : ℕ) (hs : 0 < s) (ho : 0 < o) (hdvd : sHat ∣ s) :
    (waitingRequest sHat s o hs ho hdvd).promptLen = s := by
  rw [waitingRequest]

@[simp]
theorem waitingRequest_decodeLen (sHat s o : ℕ) (hs : 0 < s) (ho : 0 < o) (hdvd : sHat ∣ s) :
    (waitingRequest sHat s o hs ho hdvd).decodeLen = o := by
  rw [waitingRequest]

@[simp]
theorem waitingRequest_prefillDone (sHat s o : ℕ) (hs : 0 < s) (ho : 0 < o) (hdvd : sHat ∣ s) :
    (waitingRequest sHat s o hs ho hdvd).prefillDone = 0 := by
  rw [waitingRequest]

@[simp]
theorem waitingRequest_decodeDone (sHat s o : ℕ) (hs : 0 < s) (ho : 0 < o) (hdvd : sHat ∣ s) :
    (waitingRequest sHat s o hs ho hdvd).decodeDone = 0 := by
  rw [waitingRequest]

@[simp]
theorem waitingRequest_inGPU (sHat s o : ℕ) (hs : 0 < s) (ho : 0 < o) (hdvd : sHat ∣ s) :
    (waitingRequest sHat s o hs ho hdvd).inGPU = false := by
  rw [waitingRequest]

/-- GPU KV cache memory currently occupied by request `r` (`c_i * sHat + d_i` if resident in GPU
memory, or `0` if waiting or swapped out). -/
def gpuMemory (sHat : ℕ) (r : ActiveRequest sHat) : ℝ :=
  if r.inGPU then ((r.prefillDone * sHat + r.decodeDone : ℕ) : ℝ) else 0

/-- Definitional expansion of `gpuMemory`. -/
theorem gpuMemory_def (sHat : ℕ) :
    gpuMemory sHat = fun r ↦
      if r.inGPU then ((r.prefillDone * sHat + r.decodeDone : ℕ) : ℝ) else 0 := by
  funext r; rw [gpuMemory]

/-- Pointwise evaluation of `gpuMemory`. -/
theorem gpuMemory_apply (sHat : ℕ) (r : ActiveRequest sHat) :
    gpuMemory sHat r =
      if r.inGPU then ((r.prefillDone * sHat + r.decodeDone : ℕ) : ℝ) else 0 := by
  rw [gpuMemory]

/-- `gpuMemory` is always nonnegative. -/
theorem gpuMemory_nonneg (sHat : ℕ) (r : ActiveRequest sHat) : 0 ≤ gpuMemory sHat r := by
  rw [gpuMemory_apply]
  split_ifs <;> positivity

/-- A newly arrived waiting request occupies `0` GPU memory. -/
@[simp]
theorem gpuMemory_waitingRequest (sHat s o : ℕ) (hs : 0 < s) (ho : 0 < o) (hdvd : sHat ∣ s) :
    gpuMemory sHat (waitingRequest sHat s o hs ho hdvd) = 0 := by
  simp [gpuMemory_apply]

/-- Number of unprocessed tokens of request `r`: `(s - c * sHat) + (o - d)`. -/
def unprocessedTokens (sHat : ℕ) (r : ActiveRequest sHat) : ℕ :=
  (r.promptLen - r.prefillDone * sHat) + (r.decodeLen - r.decodeDone)

/-- Definitional expansion of `unprocessedTokens`. -/
theorem unprocessedTokens_def (sHat : ℕ) :
    unprocessedTokens sHat = fun r ↦
      (r.promptLen - r.prefillDone * sHat) + (r.decodeLen - r.decodeDone) := by
  funext r; rw [unprocessedTokens]

/-- Pointwise evaluation of `unprocessedTokens`. -/
theorem unprocessedTokens_apply (sHat : ℕ) (r : ActiveRequest sHat) :
    unprocessedTokens sHat r =
      (r.promptLen - r.prefillDone * sHat) + (r.decodeLen - r.decodeDone) := by
  rw [unprocessedTokens]

/-- Every uncompleted request has at least `1` unprocessed token when `0 < sHat`. -/
theorem one_le_unprocessedTokens {sHat : ℕ} (hsHat : 0 < sHat) (r : ActiveRequest sHat) :
    1 ≤ unprocessedTokens sHat r := by
  rw [unprocessedTokens_apply]
  rcases r.uncompleted with hc | hd
  · have hmul : (r.prefillDone + 1) * sHat ≤ (r.promptLen / sHat) * sHat :=
      Nat.mul_le_mul_right sHat hc
    have hdiv : (r.promptLen / sHat) * sHat ≤ r.promptLen := Nat.div_mul_le_self _ _
    have h1 : 1 ≤ sHat := hsHat
    have hlt : r.prefillDone * sHat < r.promptLen := by nlinarith
    omega
  · omega

/-- Unprocessed tokens of a waiting request equal `s + o`. -/
@[simp]
theorem unprocessedTokens_waitingRequest (sHat s o : ℕ) (hs : 0 < s) (ho : 0 < o)
    (hdvd : sHat ∣ s) :
    unprocessedTokens sHat (waitingRequest sHat s o hs ho hdvd) = s + o := by
  simp [unprocessedTokens_apply]

/-- Discrete-time state of the LLM inference queue under chunk size `sHat` and KV cache capacity
`M`: the list of uncompleted requests together with the GPU KV cache capacity bound. -/
structure QueueState (sHat : ℕ) (M : ℝ) where
  /-- Uncompleted requests currently in the system ($S^{(t)} \cup W^{(t)}$). -/
  requests : List (ActiveRequest sHat)
  /-- End-of-slot GPU KV cache memory usage does not exceed `M`. -/
  mem_le : (requests.map (gpuMemory sHat)).sum ≤ M

namespace QueueState

/-- Extensionality for `QueueState` via its underlying request list. -/
@[ext]
theorem ext {sHat : ℕ} {M : ℝ} {x y : QueueState sHat M}
    (h : x.requests = y.requests) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

/-- Injectivity of `QueueState.requests`. -/
theorem requests_injective (sHat : ℕ) (M : ℝ) :
    Function.Injective (QueueState.requests (sHat := sHat) (M := M)) :=
  fun _ _ h ↦ ext h

/-- `QueueState sHat M` is countable. -/
instance instCountable (sHat : ℕ) (M : ℝ) : Countable (QueueState sHat M) :=
  Function.Injective.countable (requests_injective sHat M)

/-- Decidable equality on `QueueState sHat M`. -/
instance instDecidableEq (sHat : ℕ) (M : ℝ) : DecidableEq (QueueState sHat M) :=
  Function.Injective.decidableEq (requests_injective sHat M)

/-- Discrete measurable space on `QueueState sHat M`. -/
instance instMeasurableSpace (sHat : ℕ) (M : ℝ) : MeasurableSpace (QueueState sHat M) := ⊤

/-- Singletons in `QueueState sHat M` are measurable. -/
instance instMeasurableSingletonClass (sHat : ℕ) (M : ℝ) :
    MeasurableSingletonClass (QueueState sHat M) :=
  ⟨fun _ ↦ trivial⟩

end QueueState

/-- The empty queue state with zero active or waiting requests. -/
def emptyQueue (sHat : ℕ) {M : ℝ} (hM : 0 ≤ M) : QueueState sHat M where
  requests := []
  mem_le := by simpa using hM

@[simp]
theorem emptyQueue_requests (sHat : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    (emptyQueue sHat hM).requests = [] := by
  rw [emptyQueue]

/-- Total number of uncompleted requests $|S^{(t)} \cup W^{(t)}|$ in queue state `x`. -/
def requestCount {sHat : ℕ} {M : ℝ} (x : QueueState sHat M) : ℕ :=
  x.requests.length

@[simp]
theorem requestCount_apply {sHat : ℕ} {M : ℝ} (x : QueueState sHat M) :
    requestCount x = x.requests.length := by
  rw [requestCount]

/-- Total number of unprocessed tokens across all requests in queue state `x`. -/
def totalUnprocessedTokens (sHat : ℕ) {M : ℝ} (x : QueueState sHat M) : ℕ :=
  (x.requests.map (unprocessedTokens sHat)).sum

/-- Definitional expansion of `totalUnprocessedTokens`. -/
theorem totalUnprocessedTokens_def (sHat : ℕ) {M : ℝ} (x : QueueState sHat M) :
    totalUnprocessedTokens sHat x = (x.requests.map (unprocessedTokens sHat)).sum := by
  rw [totalUnprocessedTokens]

@[simp]
theorem totalUnprocessedTokens_emptyQueue (sHat : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    totalUnprocessedTokens sHat (emptyQueue sHat hM) = 0 := by
  simp [totalUnprocessedTokens_def]

/-! ### 2. Lifetime Cumulative Memory Usage and Remaining Demand -/

private lemma sum_Icc_succ_eq_nat (a b : ℕ) :
    (∑ j ∈ Finset.Icc (a + 1) b, j) * 2 =
      if a ≤ b then (b - a) * (a + b + 1) else 0 := by
  induction b with
  | zero =>
    by_cases h : a ≤ 0
    · obtain rfl : a = 0 := Nat.eq_zero_of_le_zero h
      simp
    · simp [h]
  | succ b ih =>
    by_cases h : a ≤ b
    · have h1 : a + 1 ≤ b + 1 := by omega
      have h2 : a ≤ b + 1 := by omega
      rw [Finset.sum_Icc_succ_top h1, add_mul, ih, ite_eq_left_iff.mpr fun h' ↦ absurd h h',
        ite_eq_left_iff.mpr fun h' ↦ absurd h2 h']
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      subst hk
      have hsub1 : a + k - a = k := by omega
      have hsub2 : a + k + 1 - a = k + 1 := by omega
      rw [hsub1, hsub2]
      ring
    · have hgt : b < a := Nat.lt_of_not_ge h
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hlt0
      · simp
      · have hnot : ¬ a ≤ b + 1 := Nat.not_le_of_gt hlt0
        have hlt : b + 1 < a + 1 := Nat.lt_succ_of_lt hlt0
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hnot, Finset.Icc_eq_empty_of_lt hlt,
          Finset.sum_empty, zero_mul]

private lemma sum_Icc_one_eq_nat (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, j) * 2 = n * (n + 1) := by
  simpa using sum_Icc_succ_eq_nat 0 n

private lemma cast_div_of_dvd {a b : ℕ} (hdvd : b ∣ a) (hb : b ≠ 0) :
    ((a / b : ℕ) : ℝ) = (a : ℝ) / b := by
  have hmul : ((a / b : ℕ) : ℝ) * b = a := by exact_mod_cast Nat.div_mul_cancel hdvd
  have hb_r : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  exact (eq_div_iff hb_r).mpr hmul

/-- Exact integer lifetime cumulative KV cache memory usage $g(s, o)$ of a request with prompt
length `s`, decode length `o`, and chunk size `sHat`. -/
def lifetimeMemoryNat (sHat s o : ℕ) : ℕ :=
  sHat * ((s / sHat) * (s / sHat + 1) / 2) + (o * s + o * (o + 1) / 2)

/-- Lifetime cumulative KV cache memory usage $g(s, o)$ in `ℝ`. -/
def lifetimeMemory (sHat s o : ℕ) : ℝ :=
  (lifetimeMemoryNat sHat s o : ℝ)

/-- Definitional expansion of `lifetimeMemory`. -/
theorem lifetimeMemory_def (sHat s o : ℕ) :
    lifetimeMemory sHat s o = (lifetimeMemoryNat sHat s o : ℝ) := by
  rw [lifetimeMemory]

/-- `lifetimeMemory` is always nonnegative. -/
theorem lifetimeMemory_nonneg (sHat s o : ℕ) : 0 ≤ lifetimeMemory sHat s o := by
  rw [lifetimeMemory_def]
  exact Nat.cast_nonneg _

/-- `lifetimeMemory` equals the exact sum of chunked prefill and decode KV cache footprints:
`∑_{j=1}^{s/sHat} j * sHat + ∑_{j=1}^o (s + j)`. -/
theorem lifetimeMemory_eq_sum (sHat s o : ℕ) :
    lifetimeMemory sHat s o =
      (∑ j ∈ Finset.Icc 1 (s / sHat), ((j * sHat : ℕ) : ℝ)) +
        ∑ j ∈ Finset.Icc 1 o, ((s + j : ℕ) : ℝ) := by
  rw [lifetimeMemory_def, lifetimeMemoryNat]
  have hpre : ((s / sHat) * (s / sHat + 1) / 2 : ℕ) = ∑ j ∈ Finset.Icc 1 (s / sHat), j := by
    have h2 := sum_Icc_one_eq_nat (s / sHat)
    omega
  have hdec : o * s + o * (o + 1) / 2 = ∑ j ∈ Finset.Icc 1 o, (s + j) := by
    have h2 := sum_Icc_one_eq_nat o
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
    omega
  have hnat :
      sHat * ((s / sHat) * (s / sHat + 1) / 2) + (o * s + o * (o + 1) / 2) =
        (∑ j ∈ Finset.Icc 1 (s / sHat), j * sHat) + ∑ j ∈ Finset.Icc 1 o, (s + j) := by
    rw [hpre, hdec, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm sHat j
  rw [hnat, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]

/-- Closed-form identity $g(s, o) = \frac{(1 + s/\hat{s})s + 2os + (1 + o)o}{2}$ when
`sHat ∣ s`. -/
theorem lifetimeMemory_eq_formula {sHat s o : ℕ} (hdvd : sHat ∣ s) :
    lifetimeMemory sHat s o =
      ((1 + (s : ℝ) / sHat) * s + 2 * o * s + (1 + o) * o) / 2 := by
  rw [lifetimeMemory_def]
  have hev2 : 2 ∣ o * (o + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self o)
  have hd2 : (o * (o + 1) / 2) * 2 = o * (o + 1) := Nat.div_mul_cancel hev2
  rcases eq_or_ne sHat 0 with rfl | hsHat
  · rw [zero_dvd_iff] at hdvd
    subst hdvd
    have hnat : lifetimeMemoryNat 0 0 o * 2 = o * (o + 1) := by
      simpa [lifetimeMemoryNat] using hd2
    have hcast : ((lifetimeMemoryNat 0 0 o * 2 : ℕ) : ℝ) = ((o * (o + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    simp only [Nat.cast_zero, div_zero, add_zero, mul_zero]
    linarith
  · have hev1 : 2 ∣ (s / sHat) * (s / sHat + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self _)
    have hd1 : ((s / sHat) * (s / sHat + 1) / 2) * 2 = (s / sHat) * (s / sHat + 1) :=
      Nat.div_mul_cancel hev1
    have hnat : lifetimeMemoryNat sHat s o * 2 =
        s * (s / sHat + 1) + 2 * (o * s) + o * (o + 1) := by
      calc lifetimeMemoryNat sHat s o * 2
          = sHat * (((s / sHat) * (s / sHat + 1) / 2) * 2) + 2 * (o * s) +
              (o * (o + 1) / 2) * 2 := by rw [lifetimeMemoryNat]; ring
        _ = (sHat * (s / sHat)) * (s / sHat + 1) + 2 * (o * s) + o * (o + 1) := by
              rw [hd1, hd2]; ring
        _ = s * (s / sHat + 1) + 2 * (o * s) + o * (o + 1) := by
              rw [Nat.mul_div_cancel' hdvd]
    have hcast : ((lifetimeMemoryNat sHat s o * 2 : ℕ) : ℝ) =
        ((s * (s / sHat + 1) + 2 * (o * s) + o * (o + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hdiv_s : ((s / sHat : ℕ) : ℝ) = (s : ℝ) / sHat := cast_div_of_dvd hdvd hsHat
    push_cast at hcast
    rw [hdiv_s] at hcast
    linarith

/-- Every request with `0 < o` has `1 ≤ g(s, o)`. -/
theorem one_le_lifetimeMemory {sHat s o : ℕ} (ho : 0 < o) :
    1 ≤ lifetimeMemory sHat s o := by
  rw [lifetimeMemory_eq_sum]
  have h1 : (1 : ℝ) ≤ ∑ j ∈ Finset.Icc 1 o, ((s + j : ℕ) : ℝ) := by
    have hmem : 1 ∈ Finset.Icc 1 o := Finset.mem_Icc.mpr ⟨le_rfl, ho⟩
    have hle := Finset.single_le_sum (f := fun j ↦ ((s + j : ℕ) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) hmem
    have h2 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s + 1)
    exact h2.trans hle
  have h0 : 0 ≤ ∑ j ∈ Finset.Icc 1 (s / sHat), ((j * sHat : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith

/-- Linear lower bound `s + o ≤ g(s, o)` whenever `0 < o`. -/
theorem add_le_lifetimeMemory {sHat s o : ℕ} (ho : 0 < o) :
    ((s + o : ℕ) : ℝ) ≤ lifetimeMemory sHat s o := by
  rw [lifetimeMemory_def, lifetimeMemoryNat]
  have hnat : s + o ≤ sHat * ((s / sHat) * (s / sHat + 1) / 2) + (o * s + o * (o + 1) / 2) := by
    have h1 : o ≤ o * (o + 1) / 2 := by
      have hev : 2 ∣ o * (o + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self o)
      have hd : (o * (o + 1) / 2) * 2 = o * (o + 1) := Nat.div_mul_cancel hev
      nlinarith
    have h2 : s ≤ o * s := Nat.le_mul_of_pos_left s ho
    omega
  exact_mod_cast hnat

/-- Quadratic upper bound $g(s, o) \le (s + o)^2$. -/
theorem lifetimeMemory_le_sq (sHat s o : ℕ) :
    lifetimeMemory sHat s o ≤ ((s + o : ℕ) : ℝ) ^ 2 := by
  rw [lifetimeMemory_def, lifetimeMemoryNat]
  have h2 : sHat * ((s / sHat) * (s / sHat + 1) / 2) ≤ s * s := by
    have hev : 2 ∣ (s / sHat) * (s / sHat + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self _)
    rcases eq_or_ne (s / sHat) 0 with h0 | hpos
    · simp [h0]
    · have hle1 : (s / sHat) * (s / sHat + 1) / 2 ≤ (s / sHat) * (s / sHat) := by
        have hmul : ((s / sHat) * (s / sHat + 1) / 2) * 2 = (s / sHat) * (s / sHat + 1) :=
          Nat.div_mul_cancel hev
        have hge : 1 ≤ s / sHat := Nat.pos_of_ne_zero hpos
        nlinarith
      calc sHat * ((s / sHat) * (s / sHat + 1) / 2)
          ≤ sHat * ((s / sHat) * (s / sHat)) := Nat.mul_le_mul_left sHat hle1
        _ = (sHat * (s / sHat)) * (s / sHat) := by ring
        _ ≤ s * s := Nat.mul_le_mul (Nat.mul_div_le s sHat) (Nat.div_le_self s sHat)
  have h3 : o * (o + 1) / 2 ≤ o * o := by
    have hev : 2 ∣ o * (o + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self o)
    rcases eq_or_ne o 0 with rfl | ho
    · simp
    · have hmul : (o * (o + 1) / 2) * 2 = o * (o + 1) := Nat.div_mul_cancel hev
      have hge : 1 ≤ o := Nat.pos_of_ne_zero ho
      nlinarith
  have hnat : sHat * ((s / sHat) * (s / sHat + 1) / 2) + (o * s + o * (o + 1) / 2) ≤
      (s + o) ^ 2 := by
    nlinarith
  exact_mod_cast hnat

/-- Exact natural-number remaining cumulative memory demand $v_i(t)$ of request `r`. -/
def remDemandNat (sHat : ℕ) (r : ActiveRequest sHat) : ℕ :=
  if r.prefillDone < r.promptLen / sHat then
    (∑ j ∈ Finset.Icc (r.prefillDone + 1) (r.promptLen / sHat), j * sHat) +
      ∑ j ∈ Finset.Icc 1 r.decodeLen, (r.promptLen + j)
  else
    ∑ j ∈ Finset.Icc (r.decodeDone + 1) r.decodeLen, (r.promptLen + j)

/-- Remaining cumulative KV cache memory demand $v_i(t)$ of request `r` in `ℝ`. -/
def remDemand (sHat : ℕ) (r : ActiveRequest sHat) : ℝ :=
  (remDemandNat sHat r : ℝ)

/-- Definitional expansion of `remDemand`. -/
theorem remDemand_def (sHat : ℕ) :
    remDemand sHat = fun r ↦ (remDemandNat sHat r : ℝ) := by
  funext r; rw [remDemand]

/-- Pointwise evaluation of `remDemand`. -/
theorem remDemand_apply (sHat : ℕ) (r : ActiveRequest sHat) :
    remDemand sHat r = (remDemandNat sHat r : ℝ) := by
  rw [remDemand]

/-- `remDemand` is always nonnegative. -/
theorem remDemand_nonneg (sHat : ℕ) (r : ActiveRequest sHat) : 0 ≤ remDemand sHat r := by
  rw [remDemand_apply]
  exact Nat.cast_nonneg _

/-- Total outstanding KV cache memory demand $V(x) = \sum_{r \in x} v_r$ across all requests in
queue state `x`. -/
def totalRemDemand (sHat : ℕ) {M : ℝ} (x : QueueState sHat M) : ℝ :=
  (x.requests.map (remDemand sHat)).sum

/-- Definitional expansion of `totalRemDemand`. -/
theorem totalRemDemand_def (sHat : ℕ) {M : ℝ} (x : QueueState sHat M) :
    totalRemDemand sHat x = (x.requests.map (remDemand sHat)).sum := by
  rw [totalRemDemand]

/-- Total outstanding demand of the empty queue is `0`. -/
@[simp]
theorem totalRemDemand_emptyQueue (sHat : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    totalRemDemand sHat (emptyQueue sHat hM) = 0 := by
  simp [totalRemDemand_def]

/-- `totalRemDemand` is always nonnegative. -/
theorem totalRemDemand_nonneg (sHat : ℕ) {M : ℝ} (x : QueueState sHat M) :
    0 ≤ totalRemDemand sHat x := by
  rw [totalRemDemand_def]
  exact List.sum_nonneg fun y hy ↦ by
    rcases List.mem_map.mp hy with ⟨r, _, rfl⟩
    exact remDemand_nonneg sHat r

/-- For a waiting request (`c = 0`, `d = 0`), remaining demand equals `lifetimeMemory sHat s o`
when `0 < sHat`. -/
theorem remDemand_waitingRequest {sHat s o : ℕ} (hsHat : 0 < sHat) (hs : 0 < s) (ho : 0 < o)
    (hdvd : sHat ∣ s) :
    remDemand sHat (waitingRequest sHat s o hs ho hdvd) = lifetimeMemory sHat s o := by
  have hdiv : 0 < s / sHat := Nat.div_pos (Nat.le_of_dvd hs hdvd) hsHat
  rw [remDemand_apply, remDemandNat, waitingRequest_prefillDone, waitingRequest_promptLen,
    waitingRequest_decodeLen, ite_eq_left_iff.mpr fun h ↦ absurd hdiv h, lifetimeMemory_eq_sum]
  push_cast
  rfl

/-- Exact closed-form evaluation of `remDemand` during the prefill phase
(`r.prefillDone < r.promptLen / sHat`), repairing the off-by-one arithmetic-progression formula in
the compiled appendix proof. -/
theorem remDemand_lt_eq_closedForm {sHat : ℕ} (r : ActiveRequest sHat)
    (hc : r.prefillDone < r.promptLen / sHat) :
    remDemand sHat r =
      (((r.prefillDone + 1 : ℝ) * sHat + r.promptLen) *
        ((r.promptLen : ℝ) / sHat - r.prefillDone)) / 2 +
        r.decodeLen * r.promptLen + (1 + r.decodeLen) * r.decodeLen / 2 := by
  have hsHat : 0 < sHat := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hc
  rw [remDemand_apply]
  have hsum1 := sum_Icc_succ_eq_nat r.prefillDone (r.promptLen / sHat)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hc.le h] at hsum1
  have hmul : (∑ j ∈ Finset.Icc (r.prefillDone + 1) (r.promptLen / sHat), j * sHat) * 2 =
      ((r.prefillDone + 1) * sHat + r.promptLen) * (r.promptLen / sHat - r.prefillDone) := by
    calc (∑ j ∈ Finset.Icc (r.prefillDone + 1) (r.promptLen / sHat), j * sHat) * 2
        = ((∑ j ∈ Finset.Icc (r.prefillDone + 1) (r.promptLen / sHat), j) * 2) * sHat := by
            rw [← Finset.sum_mul]; ring
      _ = ((r.promptLen / sHat - r.prefillDone) * (r.prefillDone + r.promptLen / sHat + 1)) *
            sHat := by rw [hsum1]
      _ = ((r.prefillDone + 1) * sHat + (r.promptLen / sHat) * sHat) *
            (r.promptLen / sHat - r.prefillDone) := by ring
      _ = ((r.prefillDone + 1) * sHat + r.promptLen) * (r.promptLen / sHat - r.prefillDone) := by
            rw [Nat.div_mul_cancel r.chunk_dvd]
  have hsum2 := sum_Icc_one_eq_nat r.decodeLen
  have hdec : (∑ j ∈ Finset.Icc 1 r.decodeLen, (r.promptLen + j)) * 2 =
      2 * (r.decodeLen * r.promptLen) + r.decodeLen * (r.decodeLen + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul,
      add_mul, hsum2]
    ring
  have htot : remDemandNat sHat r * 2 =
      ((r.prefillDone + 1) * sHat + r.promptLen) * (r.promptLen / sHat - r.prefillDone) +
        (2 * (r.decodeLen * r.promptLen) + r.decodeLen * (r.decodeLen + 1)) := by
    rw [remDemandNat, ite_eq_left_iff.mpr fun h ↦ absurd hc h, add_mul, hmul, hdec]
  have hcast : ((remDemandNat sHat r * 2 : ℕ) : ℝ) =
      (((r.prefillDone + 1) * sHat + r.promptLen) * (r.promptLen / sHat - r.prefillDone) +
        (2 * (r.decodeLen * r.promptLen) + r.decodeLen * (r.decodeLen + 1)) : ℕ) := by
    exact_mod_cast htot
  have hdiv_r : ((r.promptLen / sHat : ℕ) : ℝ) = (r.promptLen : ℝ) / sHat :=
    cast_div_of_dvd r.chunk_dvd hsHat.ne'
  have hsub_r : ((r.promptLen / sHat - r.prefillDone : ℕ) : ℝ) =
      (r.promptLen : ℝ) / sHat - r.prefillDone := by
    rw [Nat.cast_sub hc.le, hdiv_r]
  push_cast at hcast
  rw [hsub_r] at hcast
  linarith

/-- Exact closed-form evaluation of `remDemand` during the decode phase
(`r.promptLen / sHat ≤ r.prefillDone`), repairing the off-by-one arithmetic-progression formula in
the compiled appendix proof. -/
theorem remDemand_ge_eq_closedForm {sHat : ℕ} (r : ActiveRequest sHat)
    (hc : r.promptLen / sHat ≤ r.prefillDone) :
    remDemand sHat r =
      r.promptLen * ((r.decodeLen : ℝ) - r.decodeDone) +
        (((r.decodeLen : ℝ) - r.decodeDone) * (r.decodeLen + r.decodeDone + 1)) / 2 := by
  rw [remDemand_apply]
  have hsum := sum_Icc_succ_eq_nat r.decodeDone r.decodeLen
  rw [ite_eq_left_iff.mpr fun h ↦ absurd r.decodeDone_le h] at hsum
  have hdec : remDemandNat sHat r * 2 =
      2 * (r.promptLen * (r.decodeLen - r.decodeDone)) +
        (r.decodeLen - r.decodeDone) * (r.decodeDone + r.decodeLen + 1) := by
    rw [remDemandNat, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hc),
      Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show r.decodeLen + 1 - (r.decodeDone + 1) = r.decodeLen - r.decodeDone by omega,
      smul_eq_mul, add_mul, hsum]
    ring
  have hsub_r : ((r.decodeLen - r.decodeDone : ℕ) : ℝ) = (r.decodeLen : ℝ) - r.decodeDone :=
    Nat.cast_sub r.decodeDone_le
  have hcast : ((remDemandNat sHat r * 2 : ℕ) : ℝ) =
      (2 * (r.promptLen * (r.decodeLen - r.decodeDone)) +
        (r.decodeLen - r.decodeDone) * (r.decodeDone + r.decodeLen + 1) : ℕ) := by
    exact_mod_cast hdec
  push_cast at hcast
  rw [hsub_r] at hcast
  linarith

/-- Exact discrepancy of the prefill-branch algebraic simplification: the printed expression
exceeds the true remaining demand `remDemand sHat r` by `c * sHat`. -/
theorem proof_tex_branch1_discrepancy {sHat : ℕ} (r : ActiveRequest sHat)
    (hc : r.prefillDone < r.promptLen / sHat) :
    ((r.prefillDone : ℝ) * sHat + r.promptLen) *
        ((r.promptLen : ℝ) / sHat - r.prefillDone + 1) / 2 +
        r.decodeLen * r.promptLen + (1 + r.decodeLen) * r.decodeLen / 2 =
      remDemand sHat r + (r.prefillDone : ℝ) * sHat := by
  have hsHat : 0 < sHat := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hc
  rw [remDemand_lt_eq_closedForm r hc]
  have hs : (sHat : ℝ) * ((r.promptLen : ℝ) / sHat) = r.promptLen := by
    have hdiv : ((r.promptLen / sHat : ℕ) : ℝ) = (r.promptLen : ℝ) / sHat :=
      cast_div_of_dvd r.chunk_dvd hsHat.ne'
    rw [← hdiv]
    exact_mod_cast Nat.mul_div_cancel' r.chunk_dvd
  calc ((r.prefillDone : ℝ) * sHat + r.promptLen) *
          ((r.promptLen : ℝ) / sHat - r.prefillDone + 1) / 2 +
          r.decodeLen * r.promptLen + (1 + r.decodeLen) * r.decodeLen / 2
      = (((r.prefillDone + 1 : ℝ) * sHat + r.promptLen) *
            ((r.promptLen : ℝ) / sHat - r.prefillDone)) / 2 +
          r.decodeLen * r.promptLen + (1 + r.decodeLen) * r.decodeLen / 2 +
          (r.prefillDone : ℝ) * sHat +
          (r.promptLen - (sHat : ℝ) * ((r.promptLen : ℝ) / sHat)) / 2 := by ring
    _ = (((r.prefillDone + 1 : ℝ) * sHat + r.promptLen) *
            ((r.promptLen : ℝ) / sHat - r.prefillDone)) / 2 +
          r.decodeLen * r.promptLen + (1 + r.decodeLen) * r.decodeLen / 2 +
          (r.prefillDone : ℝ) * sHat := by rw [hs]; ring

/-- Exact discrepancy of the decode-branch algebraic simplification: the printed expression
exceeds the true remaining demand `remDemand sHat r` by `s + d` (strictly positive for every valid
request). -/
theorem proof_tex_branch2_discrepancy {sHat : ℕ} (r : ActiveRequest sHat)
    (hc : r.promptLen / sHat ≤ r.prefillDone) :
    (r.promptLen : ℝ) * ((r.decodeLen : ℝ) - r.decodeDone + 1) +
        (((r.decodeLen : ℝ) - r.decodeDone + 1) * (r.decodeLen + r.decodeDone)) / 2 =
      remDemand sHat r + ((r.promptLen : ℝ) + r.decodeDone) := by
  rw [remDemand_ge_eq_closedForm r hc]
  ring

/-- Concrete counterexample witnessing that both printed algebraic closed forms strictly overcount
the remaining memory demand defined by the arithmetic series (`sHat = 1`, `s = 2`, `o = 2`). -/
theorem proof_tex_closedForm_counterexamples :
    ∃ (r₁ r₂ : ActiveRequest 1),
      r₁.prefillDone < r₁.promptLen / 1 ∧
      remDemand 1 r₁ <
        ((r₁.prefillDone : ℝ) * (1 : ℕ) + r₁.promptLen) *
          ((r₁.promptLen : ℝ) / (1 : ℕ) - r₁.prefillDone + 1) / 2 +
          r₁.decodeLen * r₁.promptLen + (1 + r₁.decodeLen) * r₁.decodeLen / 2 ∧
      r₂.promptLen / 1 ≤ r₂.prefillDone ∧
      remDemand 1 r₂ <
        (r₂.promptLen : ℝ) * ((r₂.decodeLen : ℝ) - r₂.decodeDone + 1) +
          (((r₂.decodeLen : ℝ) - r₂.decodeDone + 1) * (r₂.decodeLen + r₂.decodeDone)) / 2 := by
  let r₁ : ActiveRequest 1 :=
    { promptLen := 2
      decodeLen := 2
      prefillDone := 1
      decodeDone := 0
      inGPU := true
      promptLen_pos := by decide
      decodeLen_pos := by decide
      chunk_dvd := one_dvd 2
      prefillDone_le := by decide
      decodeDone_le := by decide
      decode_zero_of_prefill_lt := fun _ ↦ rfl
      inGPU_zero_of_prefill_zero := fun h ↦ absurd h (by decide)
      uncompleted := Or.inl (by decide) }
  let r₂ : ActiveRequest 1 :=
    { promptLen := 2
      decodeLen := 2
      prefillDone := 2
      decodeDone := 1
      inGPU := true
      promptLen_pos := by decide
      decodeLen_pos := by decide
      chunk_dvd := one_dvd 2
      prefillDone_le := by decide
      decodeDone_le := by decide
      decode_zero_of_prefill_lt := fun h ↦ absurd h (by decide)
      inGPU_zero_of_prefill_zero := fun h ↦ absurd h (by decide)
      uncompleted := Or.inr (by decide) }
  have hc₁ : r₁.prefillDone < r₁.promptLen / 1 := by decide
  have hc₂ : r₂.promptLen / 1 ≤ r₂.prefillDone := by decide
  refine ⟨r₁, r₂, hc₁, ?_, hc₂, ?_⟩
  · rw [proof_tex_branch1_discrepancy r₁ hc₁]
    have hpos : (0 : ℝ) < (r₁.prefillDone : ℝ) * (1 : ℕ) := by
      change (0 : ℝ) < (1 : ℕ) * (1 : ℕ)
      positivity
    linarith
  · rw [proof_tex_branch2_discrepancy r₂ hc₂]
    have hpos : (0 : ℝ) < (r₂.promptLen : ℝ) + r₂.decodeDone := by
      change (0 : ℝ) < (2 : ℕ) + (1 : ℕ)
      positivity
    linarith

/-! ### 3. Single-Step Request Transitions and Telescoping Identities -/

/-- Natural-number KV cache memory occupied by request `r` during a batch step in which it is
scheduled: `(c + 1) * sHat` in the prefill phase, or `s + d + 1` in the decode phase. -/
def stepDemandNat (sHat : ℕ) (r : ActiveRequest sHat) : ℕ :=
  if r.prefillDone < r.promptLen / sHat then
    (r.prefillDone + 1) * sHat
  else
    r.promptLen + (r.decodeDone + 1)

/-- Single-step KV cache memory requirement of request `r` in `ℝ`. -/
def stepDemand (sHat : ℕ) (r : ActiveRequest sHat) : ℝ :=
  (stepDemandNat sHat r : ℝ)

/-- Definitional expansion of `stepDemand`. -/
theorem stepDemand_def (sHat : ℕ) :
    stepDemand sHat = fun r ↦ (stepDemandNat sHat r : ℝ) := by
  funext r; rw [stepDemand]

/-- Pointwise evaluation of `stepDemand`. -/
theorem stepDemand_apply (sHat : ℕ) (r : ActiveRequest sHat) :
    stepDemand sHat r = (stepDemandNat sHat r : ℝ) := by
  rw [stepDemand]

/-- `stepDemand` is always nonnegative. -/
theorem stepDemand_nonneg (sHat : ℕ) (r : ActiveRequest sHat) : 0 ≤ stepDemand sHat r := by
  rw [stepDemand_apply]
  exact Nat.cast_nonneg _

/-- Advances request `r` by one scheduled slot: processes the next prefill chunk if
`r.prefillDone < r.promptLen / sHat`, or generates the next decode token otherwise, returning `none`
when the final decode token is completed and its KV cache is released. -/
def advanceRequest (sHat : ℕ) (r : ActiveRequest sHat) : Option (ActiveRequest sHat) :=
  if hc : r.prefillDone < r.promptLen / sHat then
    some
      { promptLen := r.promptLen
        decodeLen := r.decodeLen
        prefillDone := r.prefillDone + 1
        decodeDone := 0
        inGPU := true
        promptLen_pos := r.promptLen_pos
        decodeLen_pos := r.decodeLen_pos
        chunk_dvd := r.chunk_dvd
        prefillDone_le := hc
        decodeDone_le := Nat.zero_le _
        decode_zero_of_prefill_lt := fun _ ↦ rfl
        inGPU_zero_of_prefill_zero := fun h ↦ absurd h (Nat.succ_ne_zero _)
        uncompleted := Or.inr r.decodeLen_pos }
  else if hd : r.decodeDone + 1 < r.decodeLen then
    some
      { promptLen := r.promptLen
        decodeLen := r.decodeLen
        prefillDone := r.prefillDone
        decodeDone := r.decodeDone + 1
        inGPU := true
        promptLen_pos := r.promptLen_pos
        decodeLen_pos := r.decodeLen_pos
        chunk_dvd := r.chunk_dvd
        prefillDone_le := r.prefillDone_le
        decodeDone_le := hd.le
        decode_zero_of_prefill_lt := fun hlt ↦ absurd hlt hc
        inGPU_zero_of_prefill_zero := fun h0 ↦ by
          exfalso
          rcases eq_or_ne sHat 0 with hs0 | hspos
          · have hp0 : r.promptLen = 0 := zero_dvd_iff.mp (hs0 ▸ r.chunk_dvd)
            exact r.promptLen_pos.ne' hp0
          · have hdiv_pos : 0 < r.promptLen / sHat :=
              Nat.div_pos (Nat.le_of_dvd r.promptLen_pos r.chunk_dvd) (Nat.pos_of_ne_zero hspos)
            exact hc (h0 ▸ hdiv_pos)
        uncompleted := Or.inr hd }
  else
    none

/-- Swaps an unscheduled request `r` out of GPU KV cache (`inGPU := false`) while preserving its
completed chunk and token counts. -/
def swapOutRequest (sHat : ℕ) (r : ActiveRequest sHat) : ActiveRequest sHat where
  promptLen := r.promptLen
  decodeLen := r.decodeLen
  prefillDone := r.prefillDone
  decodeDone := r.decodeDone
  inGPU := false
  promptLen_pos := r.promptLen_pos
  decodeLen_pos := r.decodeLen_pos
  chunk_dvd := r.chunk_dvd
  prefillDone_le := r.prefillDone_le
  decodeDone_le := r.decodeDone_le
  decode_zero_of_prefill_lt := r.decode_zero_of_prefill_lt
  inGPU_zero_of_prefill_zero := fun _ ↦ rfl
  uncompleted := r.uncompleted

@[simp]
theorem swapOutRequest_promptLen (sHat : ℕ) (r : ActiveRequest sHat) :
    (swapOutRequest sHat r).promptLen = r.promptLen := by
  rw [swapOutRequest]

@[simp]
theorem swapOutRequest_decodeLen (sHat : ℕ) (r : ActiveRequest sHat) :
    (swapOutRequest sHat r).decodeLen = r.decodeLen := by
  rw [swapOutRequest]

@[simp]
theorem swapOutRequest_prefillDone (sHat : ℕ) (r : ActiveRequest sHat) :
    (swapOutRequest sHat r).prefillDone = r.prefillDone := by
  rw [swapOutRequest]

@[simp]
theorem swapOutRequest_decodeDone (sHat : ℕ) (r : ActiveRequest sHat) :
    (swapOutRequest sHat r).decodeDone = r.decodeDone := by
  rw [swapOutRequest]

@[simp]
theorem swapOutRequest_inGPU (sHat : ℕ) (r : ActiveRequest sHat) :
    (swapOutRequest sHat r).inGPU = false := by
  rw [swapOutRequest]

/-- Swapping out a request leaves its GPU memory equal to `0`. -/
@[simp]
theorem gpuMemory_swapOutRequest (sHat : ℕ) (r : ActiveRequest sHat) :
    gpuMemory sHat (swapOutRequest sHat r) = 0 := by
  simp [gpuMemory_apply]

/-- Swapping out a request preserves its remaining demand `remDemand`. -/
@[simp]
theorem remDemand_swapOutRequest (sHat : ℕ) (r : ActiveRequest sHat) :
    remDemand sHat (swapOutRequest sHat r) = remDemand sHat r := by
  rw [remDemand_apply, remDemand_apply, remDemandNat, remDemandNat]
  simp

/-- Swapping out a request preserves its single-step demand `stepDemand`. -/
@[simp]
theorem stepDemand_swapOutRequest (sHat : ℕ) (r : ActiveRequest sHat) :
    stepDemand sHat (swapOutRequest sHat r) = stepDemand sHat r := by
  rw [stepDemand_apply, stepDemand_apply, stepDemandNat, stepDemandNat]
  simp

/-- Swapping out a request preserves its unprocessed token count. -/
@[simp]
theorem unprocessedTokens_swapOutRequest (sHat : ℕ) (r : ActiveRequest sHat) :
    unprocessedTokens sHat (swapOutRequest sHat r) = unprocessedTokens sHat r := by
  simp [unprocessedTokens_apply]

/-- Advancing a request preserves `(promptLen, decodeLen)`. -/
theorem advanceRequest_promptLen_decodeLen {sHat : ℕ} {r r' : ActiveRequest sHat}
    (h : advanceRequest sHat r = some r') :
    r'.promptLen = r.promptLen ∧ r'.decodeLen = r.decodeLen := by
  rw [advanceRequest] at h
  split_ifs at h with hc hd
  · cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩

/-- If `advanceRequest sHat r = some r'`, then `gpuMemory sHat r' = stepDemand sHat r`. -/
theorem gpuMemory_of_advanceRequest_eq_some {sHat : ℕ} {r r' : ActiveRequest sHat}
    (h : advanceRequest sHat r = some r') :
    gpuMemory sHat r' = stepDemand sHat r := by
  rw [advanceRequest] at h
  split_ifs at h with hc hd
  · cases h
    simp [gpuMemory_apply, stepDemand_apply, stepDemandNat, hc]
  · cases h
    simp only [gpuMemory_apply, ↓reduceIte, stepDemand_apply, stepDemandNat, hc]
    have hpeq : r.prefillDone = r.promptLen / sHat :=
      le_antisymm r.prefillDone_le (not_lt.mp hc)
    rw [hpeq, Nat.div_mul_cancel r.chunk_dvd]

/-- End-of-slot GPU memory of `advanceRequest sHat r` is bounded above by `stepDemand sHat r`. -/
theorem gpuMemory_advanceRequest_le (sHat : ℕ) (r : ActiveRequest sHat) :
    Option.elim (advanceRequest sHat r) 0 (gpuMemory sHat) ≤ stepDemand sHat r := by
  cases h : advanceRequest sHat r with
  | none =>
    simp only [Option.elim_none]
    exact stepDemand_nonneg sHat r
  | some r' =>
    simp only [Option.elim_some, gpuMemory_of_advanceRequest_eq_some h, le_refl]

private lemma sum_Icc_head_tail {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc a b, f j = f a + ∑ j ∈ Finset.Icc (a + 1) b, f j := by
  have heq1 : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : a ∉ Finset.Icc (a + 1) b := by
    simp
  rw [heq1, Finset.sum_insert hnot]

/-- Exact natural-number single-step telescoping identity for `remDemandNat`. -/
theorem remDemandNat_eq_stepDemandNat_add_advance (sHat : ℕ) (r : ActiveRequest sHat) :
    remDemandNat sHat r =
      stepDemandNat sHat r + Option.elim (advanceRequest sHat r) 0 (remDemandNat sHat) := by
  rw [remDemandNat, stepDemandNat, advanceRequest]
  split_ifs with hc hd
  · simp only [Option.elim_some, remDemandNat]
    split_ifs with hnext
    · rw [sum_Icc_head_tail hc (fun j ↦ j * sHat), add_assoc]
    · have hpeq : r.prefillDone + 1 = r.promptLen / sHat := by omega
      rw [hpeq, Finset.Icc_self, Finset.sum_singleton]
  · simp only [Option.elim_some, remDemandNat,
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hc]
    exact sum_Icc_head_tail (by omega : r.decodeDone + 1 ≤ r.decodeLen) (fun j ↦ r.promptLen + j)
  · have hdeq : r.decodeDone + 1 = r.decodeLen := by
      have hlt : r.decodeDone < r.decodeLen := r.uncompleted.resolve_left hc
      omega
    simp only [Option.elim_none, add_zero, hdeq, Finset.Icc_self, Finset.sum_singleton]

/-- Exact single-step telescoping identity: advancing request `r` reduces its remaining memory
demand `remDemand sHat r` by exactly `stepDemand sHat r`. -/
theorem remDemand_eq_stepDemand_add_advance (sHat : ℕ) (r : ActiveRequest sHat) :
    remDemand sHat r =
      stepDemand sHat r + Option.elim (advanceRequest sHat r) 0 (remDemand sHat) := by
  have hnat := remDemandNat_eq_stepDemandNat_add_advance sHat r
  rw [remDemand_apply, stepDemand_apply]
  cases h : advanceRequest sHat r with
  | none =>
    rw [h, Option.elim_none, add_zero] at hnat
    simp [hnat]
  | some r' =>
    rw [h, Option.elim_some] at hnat
    simp only [Option.elim_some, remDemand_apply]
    exact_mod_cast hnat

/-- Advancing request `r` strictly decreases its remaining natural-number memory demand when
`0 < sHat`. -/
theorem advanceRequest_remDemandNat_lt {sHat : ℕ} (hsHat : 0 < sHat) {r r' : ActiveRequest sHat}
    (h : advanceRequest sHat r = some r') :
    remDemandNat sHat r' < remDemandNat sHat r := by
  have htele := remDemandNat_eq_stepDemandNat_add_advance sHat r
  rw [h, Option.elim_some] at htele
  have hpos : 0 < stepDemandNat sHat r := by
    rw [stepDemandNat]
    split_ifs
    · exact Nat.mul_pos (Nat.succ_pos _) hsHat
    · omega
  omega

/-- Every scheduled request consumes at least `1` unit of KV cache memory when `0 < sHat`. -/
theorem one_le_stepDemand {sHat : ℕ} (hsHat : 0 < sHat) (r : ActiveRequest sHat) :
    1 ≤ stepDemand sHat r := by
  rw [stepDemand_apply, stepDemandNat]
  have h1 : 1 ≤ if r.prefillDone < r.promptLen / sHat then (r.prefillDone + 1) * sHat
      else r.promptLen + (r.decodeDone + 1) := by
    split_ifs
    · exact Nat.mul_pos (Nat.succ_pos _) hsHat
    · omega
  exact_mod_cast h1

/-- Single-step KV cache demand of request `r` never exceeds `r.promptLen + r.decodeLen`. -/
theorem stepDemand_le_add (sHat : ℕ) (r : ActiveRequest sHat) :
    stepDemand sHat r ≤ (r.promptLen + r.decodeLen : ℕ) := by
  rw [stepDemand_apply, stepDemandNat]
  have hle : (if r.prefillDone < r.promptLen / sHat then (r.prefillDone + 1) * sHat
      else r.promptLen + (r.decodeDone + 1)) ≤ r.promptLen + r.decodeLen := by
    split_ifs with hc
    · have hmul : (r.prefillDone + 1) * sHat ≤ (r.promptLen / sHat) * sHat :=
        Nat.mul_le_mul_right sHat hc
      have hdiv : (r.promptLen / sHat) * sHat ≤ r.promptLen := Nat.div_mul_le_self _ _
      omega
    · have hlt : r.decodeDone < r.decodeLen := r.uncompleted.resolve_left hc
      omega
  exact_mod_cast hle

/-- Every uncompleted request has at least `1` unit of remaining KV cache demand when `0 < sHat`. -/
theorem one_le_remDemand {sHat : ℕ} (hsHat : 0 < sHat) (r : ActiveRequest sHat) :
    1 ≤ remDemand sHat r := by
  rw [remDemand_eq_stepDemand_add_advance]
  have h1 := one_le_stepDemand hsHat r
  have h2 : (0 : ℝ) ≤ Option.elim (advanceRequest sHat r) 0 (remDemand sHat) := by
    cases advanceRequest sHat r with
    | none => simp
    | some r' => exact remDemand_nonneg sHat r'
  linarith

/-- Remaining demand of request `r` is bounded below by its unprocessed token count. -/
theorem unprocessedTokens_le_remDemand {sHat : ℕ} (r : ActiveRequest sHat) :
    (unprocessedTokens sHat r : ℝ) ≤ remDemand sHat r := by
  rw [unprocessedTokens_apply, remDemand_apply, remDemandNat]
  have hnat : (r.promptLen - r.prefillDone * sHat) + (r.decodeLen - r.decodeDone) ≤
      if r.prefillDone < r.promptLen / sHat then
        (∑ j ∈ Finset.Icc (r.prefillDone + 1) (r.promptLen / sHat), j * sHat) +
          ∑ j ∈ Finset.Icc 1 r.decodeLen, (r.promptLen + j)
      else
        ∑ j ∈ Finset.Icc (r.decodeDone + 1) r.decodeLen, (r.promptLen + j) := by
    split_ifs with hc
    · have hd0 : r.decodeDone = 0 := r.decode_zero_of_prefill_lt hc
      have h1 : (r.promptLen / sHat - r.prefillDone) * sHat ≤
          ∑ j ∈ Finset.Icc (r.prefillDone + 1) (r.promptLen / sHat), j * sHat := by
        calc (r.promptLen / sHat - r.prefillDone) * sHat
            = ∑ _j ∈ Finset.Icc (r.prefillDone + 1) (r.promptLen / sHat), sHat := by
              rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
              congr 1
              omega
          _ ≤ ∑ j ∈ Finset.Icc (r.prefillDone + 1) (r.promptLen / sHat), j * sHat := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj1 : 1 ≤ j := by
                have := (Finset.mem_Icc.mp hj).1
                omega
              simpa using Nat.mul_le_mul_right sHat hj1
      have hsub_eq : r.promptLen - r.prefillDone * sHat =
          (r.promptLen / sHat - r.prefillDone) * sHat := by
        rw [Nat.sub_mul, Nat.div_mul_cancel r.chunk_dvd]
      have h2 : r.decodeLen ≤ ∑ j ∈ Finset.Icc 1 r.decodeLen, (r.promptLen + j) := by
        calc r.decodeLen
            = ∑ _j ∈ Finset.Icc 1 r.decodeLen, (1 : ℕ) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one]
          _ ≤ ∑ j ∈ Finset.Icc 1 r.decodeLen, (r.promptLen + j) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have := (Finset.mem_Icc.mp hj).1
              omega
      rw [hd0, Nat.sub_zero, hsub_eq]
      exact Nat.add_le_add h1 h2
    · have hpeq : r.prefillDone = r.promptLen / sHat :=
        le_antisymm r.prefillDone_le (not_lt.mp hc)
      have hp0 : r.promptLen - r.prefillDone * sHat = 0 := by
        rw [hpeq, Nat.div_mul_cancel r.chunk_dvd, Nat.sub_self]
      have h2 : r.decodeLen - r.decodeDone ≤
          ∑ j ∈ Finset.Icc (r.decodeDone + 1) r.decodeLen, (r.promptLen + j) := by
        calc r.decodeLen - r.decodeDone
            = ∑ _j ∈ Finset.Icc (r.decodeDone + 1) r.decodeLen, (1 : ℕ) := by
              rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
              have := r.decodeDone_le
              omega
          _ ≤ ∑ j ∈ Finset.Icc (r.decodeDone + 1) r.decodeLen, (r.promptLen + j) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have := (Finset.mem_Icc.mp hj).1
              omega
      omega
  exact_mod_cast hnat

/-- Remaining demand of request `r` is bounded above by its lifetime cumulative demand
`lifetimeMemory sHat r.promptLen r.decodeLen`. -/
theorem remDemand_le_lifetimeMemory (sHat : ℕ) (r : ActiveRequest sHat) :
    remDemand sHat r ≤ lifetimeMemory sHat r.promptLen r.decodeLen := by
  rw [remDemand_apply, lifetimeMemory_def, lifetimeMemoryNat, remDemandNat]
  have hpre : ((r.promptLen / sHat) * (r.promptLen / sHat + 1) / 2 : ℕ) =
      ∑ j ∈ Finset.Icc 1 (r.promptLen / sHat), j := by
    have h2 := sum_Icc_one_eq_nat (r.promptLen / sHat)
    omega
  have hdec : r.decodeLen * r.promptLen + r.decodeLen * (r.decodeLen + 1) / 2 =
      ∑ j ∈ Finset.Icc 1 r.decodeLen, (r.promptLen + j) := by
    have h2 := sum_Icc_one_eq_nat r.decodeLen
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
    omega
  have hlife : sHat * ((r.promptLen / sHat) * (r.promptLen / sHat + 1) / 2) +
      (r.decodeLen * r.promptLen + r.decodeLen * (r.decodeLen + 1) / 2) =
      (∑ j ∈ Finset.Icc 1 (r.promptLen / sHat), j * sHat) +
        ∑ j ∈ Finset.Icc 1 r.decodeLen, (r.promptLen + j) := by
    rw [hpre, hdec, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm sHat j
  rw [hlife]
  have hnat :
      (if r.prefillDone < r.promptLen / sHat then
        (∑ j ∈ Finset.Icc (r.prefillDone + 1) (r.promptLen / sHat), j * sHat) +
          ∑ j ∈ Finset.Icc 1 r.decodeLen, (r.promptLen + j)
      else
        ∑ j ∈ Finset.Icc (r.decodeDone + 1) r.decodeLen, (r.promptLen + j)) ≤
      (∑ j ∈ Finset.Icc 1 (r.promptLen / sHat), j * sHat) +
        ∑ j ∈ Finset.Icc 1 r.decodeLen, (r.promptLen + j) := by
    split_ifs with hc
    · exact Nat.add_le_add_right
        (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left (Nat.succ_pos _))) _
    · exact (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left (Nat.succ_pos _))).trans
        (Nat.le_add_left _ _)
  exact_mod_cast hnat

/-- Total unprocessed tokens in state `x` are bounded above by `totalRemDemand sHat x`. -/
theorem totalUnprocessedTokens_le_totalRemDemand (sHat : ℕ) {M : ℝ}
    (x : QueueState sHat M) :
    (totalUnprocessedTokens sHat x : ℝ) ≤ totalRemDemand sHat x := by
  rw [totalUnprocessedTokens_def, totalRemDemand_def]
  induction x.requests with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith [unprocessedTokens_le_remDemand r]

/-- Request count in state `x` is bounded above by `totalRemDemand sHat x` when `0 < sHat`. -/
theorem requestCount_le_totalRemDemand {sHat : ℕ} (hsHat : 0 < sHat) {M : ℝ}
    (x : QueueState sHat M) :
    (requestCount x : ℝ) ≤ totalRemDemand sHat x := by
  rw [requestCount_apply, totalRemDemand_def]
  induction x.requests with
  | nil => simp
  | cons r rs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith [one_le_remDemand hsHat r]

/-- Total unprocessed tokens in state `x` are at least `requestCount x` when `0 < sHat`. -/
theorem requestCount_le_totalUnprocessedTokens {sHat : ℕ} (hsHat : 0 < sHat) {M : ℝ}
    (x : QueueState sHat M) :
    requestCount x ≤ totalUnprocessedTokens sHat x := by
  rw [requestCount_apply, totalUnprocessedTokens_def]
  induction x.requests with
  | nil => simp
  | cons r rs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := one_le_unprocessedTokens hsHat r
    omega

/-! ### 4. Joint Request Distribution, Critical Processing Rate, and Memory Slack -/

/-- Extended-real essential supremum $\mathrm{ess\,sup}_{s,o}(s + o)$ under `reqPMF`. -/
noncomputable def maxRequestTokens (reqPMF : PMF (ℕ × ℕ)) : ℝ≥0∞ :=
  essSup (fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ≥0∞)) reqPMF.toMeasure

/-- Definitional expansion of `maxRequestTokens`. -/
theorem maxRequestTokens_def (reqPMF : PMF (ℕ × ℕ)) :
    maxRequestTokens reqPMF =
      essSup (fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ≥0∞)) reqPMF.toMeasure := by
  rw [maxRequestTokens]

/-- Real-valued essential supremum $\mathrm{ess\,sup}_{s,o}(s + o)$ (guarded by
`maxRequestTokens reqPMF ≠ ⊤`). -/
noncomputable def maxRequestTokensReal (reqPMF : PMF (ℕ × ℕ)) : ℝ :=
  (maxRequestTokens reqPMF).toReal

/-- Definitional expansion of `maxRequestTokensReal`. -/
theorem maxRequestTokensReal_def (reqPMF : PMF (ℕ × ℕ)) :
    maxRequestTokensReal reqPMF = (maxRequestTokens reqPMF).toReal := by
  rw [maxRequestTokensReal]

/-- Standing model assumptions on the joint prompt-length and decode-length distribution `reqPMF`
for chunk size `sHat`: `0 < sHat`, every `(s, o)` in `reqPMF.support` satisfies `0 < s`, `0 < o`,
and `sHat ∣ s`, and the essential supremum $\mathrm{ess\,sup}(s + o)$ is finite. -/
structure ValidRequestDist (sHat : ℕ) (reqPMF : PMF (ℕ × ℕ)) : Prop where
  /-- Chunk size $\hat{s}$ is strictly positive. -/
  sHat_pos : 0 < sHat
  /-- Every supported request has positive prompt length $s > 0$. -/
  prompt_pos : ∀ p ∈ reqPMF.support, 0 < p.1
  /-- Every supported request has positive decode length $o > 0$. -/
  decode_pos : ∀ p ∈ reqPMF.support, 0 < p.2
  /-- Chunk size $\hat{s}$ divides every supported prompt length $s$. -/
  chunk_dvd : ∀ p ∈ reqPMF.support, sHat ∣ p.1
  /-- Essential supremum of $s + o$ under `reqPMF` is finite. -/
  essSup_ne_top : maxRequestTokens reqPMF ≠ ⊤

/-- Expected lifetime cumulative memory demand $\mathbb{E}_{(s, o) \sim p}[g(s, o)]$. -/
noncomputable def expectedLifetimeMemory (sHat : ℕ) (reqPMF : PMF (ℕ × ℕ)) : ℝ :=
  ∑' p : ℕ × ℕ, (reqPMF p).toReal * lifetimeMemory sHat p.1 p.2

/-- Definitional expansion of `expectedLifetimeMemory`. -/
theorem expectedLifetimeMemory_def (sHat : ℕ) (reqPMF : PMF (ℕ × ℕ)) :
    expectedLifetimeMemory sHat reqPMF =
      ∑' p : ℕ × ℕ, (reqPMF p).toReal * lifetimeMemory sHat p.1 p.2 := by
  rw [expectedLifetimeMemory]

/-- Critical processing rate $\mu = \frac{M}{\bar{b}\,\mathbb{E}_{s,o}[g(s, o)]}$. -/
noncomputable def processingRate (M bBar : ℝ) (sHat : ℕ) (reqPMF : PMF (ℕ × ℕ)) : ℝ :=
  M / (bBar * expectedLifetimeMemory sHat reqPMF)

/-- Definitional expansion of `processingRate`. -/
theorem processingRate_def (M bBar : ℝ) (sHat : ℕ) (reqPMF : PMF (ℕ × ℕ)) :
    processingRate M bBar sHat reqPMF = M / (bBar * expectedLifetimeMemory sHat reqPMF) := by
  rw [processingRate]

/-- Memory slack $\delta = \frac{\mathrm{ess\,sup}_{s,o}(s + o)}{M}$. -/
noncomputable def memorySlack (M : ℝ) (reqPMF : PMF (ℕ × ℕ)) : ℝ :=
  maxRequestTokensReal reqPMF / M

/-- Definitional expansion of `memorySlack`. -/
theorem memorySlack_def (M : ℝ) (reqPMF : PMF (ℕ × ℕ)) :
    memorySlack M reqPMF = maxRequestTokensReal reqPMF / M := by
  rw [memorySlack]

/-- Under `maxRequestTokens reqPMF ≠ ⊤`, every `(s, o) ∈ reqPMF.support` satisfies
`s + o ≤ maxRequestTokensReal reqPMF`. -/
theorem add_le_maxRequestTokensReal_of_mem_support {reqPMF : PMF (ℕ × ℕ)}
    (hbdd : maxRequestTokens reqPMF ≠ ⊤) {p : ℕ × ℕ} (hp : p ∈ reqPMF.support) :
    ((p.1 + p.2 : ℕ) : ℝ) ≤ maxRequestTokensReal reqPMF := by
  have hae : ∀ᵐ q ∂reqPMF.toMeasure,
      ((q.1 + q.2 : ℕ) : ℝ≥0∞) ≤ maxRequestTokens reqPMF := by
    rw [maxRequestTokens_def]
    exact ae_le_essSup
  have hle_enn : ((p.1 + p.2 : ℕ) : ℝ≥0∞) ≤ maxRequestTokens reqPMF := by
    by_contra hnot
    have hsub : ({p} : Set (ℕ × ℕ)) ⊆
        {q : ℕ × ℕ | ¬ ((q.1 + q.2 : ℕ) : ℝ≥0∞) ≤ maxRequestTokens reqPMF} := by
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      exact hnot
    have hzero : reqPMF.toMeasure {p} = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p)] at hzero
    exact (reqPMF.mem_support_iff p).mp hp hzero
  have hle_real := ENNReal.toReal_mono hbdd hle_enn
  rw [ENNReal.toReal_natCast, ← maxRequestTokensReal_def] at hle_real
  exact hle_real

/-- If `reqPMF` is supported on pairs with `0 < s` and `0 < o` and has finite essential supremum,
then `2 ≤ maxRequestTokensReal reqPMF`. -/
theorem two_le_maxRequestTokensReal {reqPMF : PMF (ℕ × ℕ)}
    (hpos : ∀ p ∈ reqPMF.support, 0 < p.1 ∧ 0 < p.2)
    (hbdd : maxRequestTokens reqPMF ≠ ⊤) :
    2 ≤ maxRequestTokensReal reqPMF := by
  obtain ⟨p, hp⟩ := reqPMF.support_nonempty
  obtain ⟨h1, h2⟩ := hpos p hp
  have hle := add_le_maxRequestTokensReal_of_mem_support hbdd hp
  have h2le : (2 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p.1 + p.2)
  exact h2le.trans hle

/-- Under `ValidRequestDist sHat reqPMF` and `0 < M`, the memory slack `memorySlack M reqPMF` is
strictly positive. -/
theorem memorySlack_pos {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF)
    {M : ℝ} (hM : 0 < M) : 0 < memorySlack M reqPMF := by
  rw [memorySlack_def]
  have h2 := two_le_maxRequestTokensReal (fun p hp ↦ ⟨hv.prompt_pos p hp, hv.decode_pos p hp⟩)
    hv.essSup_ne_top
  exact div_pos (by linarith) hM

/-- Under `ValidRequestDist sHat reqPMF`, `(reqPMF p).toReal * lifetimeMemory sHat p.1 p.2` is
summable and `0 < expectedLifetimeMemory sHat reqPMF`. -/
theorem summable_and_pos_expectedLifetimeMemory {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) :
    Summable (fun p : ℕ × ℕ ↦ (reqPMF p).toReal * lifetimeMemory sHat p.1 p.2) ∧
      0 < expectedLifetimeMemory sHat reqPMF := by
  set B : ℝ := maxRequestTokensReal reqPMF
  have hprob : Summable (fun p : ℕ × ℕ ↦ (reqPMF p).toReal) := by
    have h1 : ∑' p : ℕ × ℕ, reqPMF p = 1 := reqPMF.tsum_coe
    exact ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  have hsumm : Summable (fun p : ℕ × ℕ ↦ (reqPMF p).toReal * lifetimeMemory sHat p.1 p.2) := by
    refine Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg ENNReal.toReal_nonneg (lifetimeMemory_nonneg sHat p.1 p.2))
      (fun p ↦ ?_) (hprob.mul_right (B ^ 2))
    by_cases hp : p ∈ reqPMF.support
    · have hadd : ((p.1 + p.2 : ℕ) : ℝ) ≤ B :=
        add_le_maxRequestTokensReal_of_mem_support hv.essSup_ne_top hp
      have hgm : lifetimeMemory sHat p.1 p.2 ≤ B ^ 2 :=
        (lifetimeMemory_le_sq sHat p.1 p.2).trans
          (sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (p.1 + p.2)]) hadd)
      exact mul_le_mul_of_nonneg_left hgm ENNReal.toReal_nonneg
    · have hp0 : reqPMF p = 0 := (reqPMF.apply_eq_zero_iff p).mpr hp
      simp [hp0]
  refine ⟨hsumm, ?_⟩
  obtain ⟨p₀, hp₀⟩ := reqPMF.support_nonempty
  have hp₀_pos : 0 < (reqPMF p₀).toReal :=
    ENNReal.toReal_pos ((reqPMF.apply_pos_iff p₀).2 hp₀).ne' (reqPMF.apply_ne_top p₀)
  have hg₀_pos : 1 ≤ lifetimeMemory sHat p₀.1 p₀.2 :=
    one_le_lifetimeMemory (hv.decode_pos p₀ hp₀)
  have hterm_pos : 0 < (reqPMF p₀).toReal * lifetimeMemory sHat p₀.1 p₀.2 :=
    mul_pos hp₀_pos (by linarith)
  rw [expectedLifetimeMemory_def]
  exact lt_of_lt_of_le hterm_pos
    (hsumm.le_tsum p₀ fun p _ ↦
      mul_nonneg ENNReal.toReal_nonneg (lifetimeMemory_nonneg sHat p.1 p.2))

/-- Under `ValidRequestDist sHat reqPMF`, `lifetimeMemory sHat p.1 p.2` is integrable under
`reqPMF.toMeasure` and its Bochner integral equals `expectedLifetimeMemory sHat reqPMF`. -/
theorem integrable_and_integral_lifetimeMemory {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) :
    Integrable (fun p : ℕ × ℕ ↦ lifetimeMemory sHat p.1 p.2) reqPMF.toMeasure ∧
      (∫ p, lifetimeMemory sHat p.1 p.2 ∂reqPMF.toMeasure) =
        expectedLifetimeMemory sHat reqPMF := by
  set B : ℝ := maxRequestTokensReal reqPMF
  have hae : ∀ᵐ p ∂reqPMF.toMeasure, ‖lifetimeMemory sHat p.1 p.2‖ ≤ B ^ 2 := by
    have hsupp : ∀ p ∈ reqPMF.support, ‖lifetimeMemory sHat p.1 p.2‖ ≤ B ^ 2 := by
      intro p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (lifetimeMemory_nonneg sHat p.1 p.2)]
      have hadd := add_le_maxRequestTokensReal_of_mem_support hv.essSup_ne_top hp
      exact (lifetimeMemory_le_sq sHat p.1 p.2).trans
        (sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (p.1 + p.2)]) hadd)
    rw [ae_iff]
    have hdisj : Disjoint reqPMF.support
        {p : ℕ × ℕ | ¬ ‖lifetimeMemory sHat p.1 p.2‖ ≤ B ^ 2} :=
      Set.disjoint_left.mpr fun p hp hnot ↦ hnot (hsupp p hp)
    exact (PMF.toMeasure_apply_eq_zero_iff reqPMF
      (MeasurableSet.of_discrete)).mpr hdisj
  have hint : Integrable (fun p : ℕ × ℕ ↦ lifetimeMemory sHat p.1 p.2) reqPMF.toMeasure :=
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable (B ^ 2) hae
  refine ⟨hint, ?_⟩
  rw [PMF.integral_eq_tsum reqPMF _ hint, expectedLifetimeMemory_def]
  exact tsum_congr fun p ↦ smul_eq_mul _ _

/-- Under `ValidRequestDist sHat reqPMF`, `0 < M`, and `0 < bBar`, the critical processing rate
`processingRate M bBar sHat reqPMF` is strictly positive. -/
theorem processingRate_pos {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF)
    {M bBar : ℝ} (hM : 0 < M) (hb : 0 < bBar) :
    0 < processingRate M bBar sHat reqPMF := by
  rw [processingRate_def]
  exact div_pos hM (mul_pos hb (summable_and_pos_expectedLifetimeMemory hv).2)

/-- Equivalent drift-inequality characterization of the stability threshold
`lam < processingRate M bBar sHat reqPMF * (1 - memorySlack M reqPMF)`. -/
theorem lt_processingRate_mul_one_sub_iff {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) {M bBar lam : ℝ} (hb : 0 < bBar) :
    lam < processingRate M bBar sHat reqPMF * (1 - memorySlack M reqPMF) ↔
      lam * bBar * expectedLifetimeMemory sHat reqPMF < M * (1 - memorySlack M reqPMF) := by
  have hexp : 0 < expectedLifetimeMemory sHat reqPMF :=
    (summable_and_pos_expectedLifetimeMemory hv).2
  have hden : 0 < bBar * expectedLifetimeMemory sHat reqPMF := mul_pos hb hexp
  rw [processingRate_def, div_mul_eq_mul_div, lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Equivalent drift-inequality characterization of the overload threshold
`processingRate M bBar sHat reqPMF < lam`. -/
theorem processingRate_lt_iff {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) {M bBar lam : ℝ} (hb : 0 < bBar) :
    processingRate M bBar sHat reqPMF < lam ↔
      M / bBar < lam * expectedLifetimeMemory sHat reqPMF := by
  have hexp : 0 < expectedLifetimeMemory sHat reqPMF :=
    (summable_and_pos_expectedLifetimeMemory hv).2
  have hden : 0 < bBar * expectedLifetimeMemory sHat reqPMF := mul_pos hb hexp
  rw [processingRate_def, div_lt_iff₀ hden, div_lt_iff₀ hb]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2605_04595
