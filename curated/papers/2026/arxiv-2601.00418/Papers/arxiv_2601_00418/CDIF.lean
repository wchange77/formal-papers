module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajwal Panth, Sahaj Raj Malla, "Secure,
   Verifiable, and Scalable Multi-Client Data Sharing via Consensus-Based Privacy-Preserving
   Data Distribution", arXiv:2601.00418, https://arxiv.org/abs/2601.00418. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Game
public import Mathlib.Data.FinEnum
public import Papers.arxiv_2601_00418.Correctness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Consensus-Dependent Integrity and Fairness (Theorem 2)

Formalizes the analysis of Theorem 2 (`thm:cdif`, `main.tex:388-407`) of Panth and Malla
(`arXiv:2601.00418`).

## Main results

### Refutations of literal Theorem 2 (`thm:cdif`)
- `Papers.arxiv_2601_00418.cdif_refutation_zero_sum_evasion`:
  for every prime `p`, dimension `D ≥ 2`, `N ≥ 2`, invertible consensus layer `j + 1`, and
  arbitrary hash `H : ZMod p → α` (even injective), a single corrupted client `C_j` can emit
  a deviated vector `L' ≠ L*_j` that preserves the scalar coordinate sum after `C_{j+1}`'s
  decryption, matching `σ_{S,j+1}` with certainty (`0%` detection)
- `Papers.arxiv_2601_00418.cdif_refutation_full_chain_evasion`:
  when all subsequent clients `m > j` use `{+, -}`, a single corrupted client `C_j` evades
  every honest step checksum in the chain and causes the protocol to output `.ok (L₀ + e)` with
  a corrupted aggregate `L₀ + e ≠ L₀`
- `Papers.arxiv_2601_00418.cdif_refutation_random_oracle_prob_zero`:
  even over a uniformly random `κ`-bit hash `H : ZMod p → BitVec κ`, detection probability of
  the zero-sum deviation is `0 < 1 - 2^(-κ)` for all `κ ≥ 1`
- `Papers.arxiv_2601_00418.cdif_refutation_last_client`:
  even for `D = 1`, when the last client `C_{N-1}` is corrupted (`f = 1`), it recovers the exact
  aggregate `L₀` from `L*_{N-1}` while no subsequent honest client exists to detect withholding
- `Papers.arxiv_2601_00418.cdif_refutation_colluding_cancellation`:
  even for `D = 1` and injective `H`, two corrupted clients (`f = 2`, `N ≥ 3`) can deviate and
  cancel each other's deviation so the protocol succeeds, refuting the literal "if and only if
  all clients follow the protocol faithfully" biconditional
- `Papers.arxiv_2601_00418.cdif_standing_hypotheses_nonvacuity`:
  concrete unconditional witness (`p = 7, N = 3, D = 2, κ = 8`) inhabiting all standing
  hypotheses and exhibiting silent full-chain corruption

### Sound core and repaired positive guarantees
- `Papers.arxiv_2601_00418.step_deviation_propagates`:
  any deviation `L' ≠ L*_j` propagates deterministically across any invertible layer `j + 1`
- `Papers.arxiv_2601_00418.cdif_atomic_abort_propagation`:
  once any honest client aborts, the sequential protocol terminates with `.aborted`
- `Papers.arxiv_2601_00418.cdif_repaired_collision_of_undetected`:
  under a full-vector checksum `H_vec : (Fin D → ZMod p) → α` (matching `σ_S` when `D = 1`),
  any undetected deviation at `C_{j+1}` yields an explicit hash collision
- `Papers.arxiv_2601_00418.cdif_repaired_full_vector_random_oracle_detection` and
  `Papers.arxiv_2601_00418.cdif_scalar_random_oracle_detection`:
  under a uniformly random `κ`-bit hash, a full-vector checksum (and the paper's `σ_S` for
  `D = 1`) detects any deviation from `L*_j` at honest `C_{j+1}` with exact probability
  `1 - 2^(-κ)`
-/

public section

namespace Papers.arxiv_2601_00418

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Part 1: Sound Algebraic Propagation and Atomic Abort -/

/-- Sound algebraic step of Theorem 2 (`main.tex:396-398`): across any invertible consensus layer,
distinct incoming vectors produce distinct outgoing vectors with certainty. -/
theorem step_deviation_propagates {p D : ℕ} [Fact p.Prime] {θ : OpCode}
    {k : Fin D → ZMod p} (hk : VecOpInvertible θ k)
    {v v' : Fin D → ZMod p} (hne : v ≠ v') :
    applyOpVec θ v k ≠ applyOpVec θ v' k :=
  fun h => hne (applyOpVec_injective hk h)

/-- Atomic abort propagation (`main.tex:406`): once prefix `k` of sequential execution returns
`.aborted j`, every longer prefix `m ≥ k` (and hence the full `runProtocol`) returns `.aborted j`,
preventing any subsequent client from releasing a final aggregate. -/
theorem cdif_atomic_abort_prefix {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (σS : Fin N → α) (τ : ℕ) (actions : Fin N → ClientAction p D)
    (LC : Fin D → ZMod p) {k : ℕ} (hk : k ≤ N) {j : Fin N}
    (hab : runProtocolPrefix H θ kc σS τ actions LC k hk = .aborted j) :
    ∀ (m : ℕ) (hm : m ≤ N), k ≤ m →
      runProtocolPrefix H θ kc σS τ actions LC m hm = .aborted j := by
  intro m hm hkm
  induction m with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0
    exact hab
  | succ m ih =>
    by_cases hlt : k ≤ m
    · rw [runProtocolPrefix_succ, ih (Nat.le_of_succ_le hm) hlt]
    · have heq : k = m + 1 := by omega
      subst heq
      exact hab

/-- Corollary for `runProtocol`: if prefix `k ≤ N` aborts at client `j`, then `runProtocol`
returns `.aborted j`. -/
theorem cdif_atomic_abort_propagation {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (σS : Fin N → α) (τ : ℕ) (actions : Fin N → ClientAction p D)
    (LC : Fin D → ZMod p) {k : ℕ} (hk : k ≤ N) {j : Fin N}
    (hab : runProtocolPrefix H θ kc σS τ actions LC k hk = .aborted j) :
    runProtocol H θ kc σS τ actions LC = .aborted j := by
  rw [runProtocol_eq_prefix]
  exact cdif_atomic_abort_prefix H θ kc σS τ actions LC hk hab N le_rfl hk

/-- If prefix `j` produces `prev`, client `j` is honest, and the recomputed step checksum
disagrees with `σS j`, then `runProtocol` aborts immediately at client `j`. -/
theorem cdif_honest_step_aborts_on_mismatch {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (H : ZMod p → α) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (σS : Fin N → α) (τ : ℕ) (actions : Fin N → ClientAction p D)
    (LC : Fin D → ZMod p) (j : Fin N) (prev : Fin D → ZMod p)
    (hpre : runProtocolPrefix H θ kc σS τ actions LC j.val (Nat.le_of_lt j.isLt) = .ok prev)
    (hhon : actions j = .honest)
    (hmis : stepChecksum H (applyOpVec (θ j) prev (kc j)) ≠ σS j) :
    runProtocol H θ kc σS τ actions LC = .aborted j := by
  have hj1 : j.val + 1 ≤ N := j.isLt
  have hstep : runProtocolPrefix H θ kc σS τ actions LC (j.val + 1) hj1 = .aborted j := by
    rw [runProtocolPrefix_succ, hpre]
    have hidx : (⟨j.val, hj1⟩ : Fin N) = j := Fin.eta j _
    simp only [hidx, hhon, validateWithRetries_const, hmis, ↓reduceIte]
  exact cdif_atomic_abort_propagation H θ kc σS τ actions LC hj1 hstep

/-! ### Part 2: Refutations of Literal Theorem 2 (`thm:cdif`, `main.tex:388-407`) -/

/-- Canonical zero-sum perturbation vector `e = (1, -1, 0, ..., 0) ∈ 𝔽_p^D` (used for `D ≥ 2`). -/
def zeroSumPerturb {p D : ℕ} : Fin D → ZMod p :=
  fun d =>
    if d.val = 0 then 1
    else if d.val = 1 then -1
    else 0

/-- For any prime `p` and `D ≥ 2`, `zeroSumPerturb ≠ 0`. -/
theorem zeroSumPerturb_ne_zero {p D : ℕ} [Fact p.Prime] (hD : 2 ≤ D) :
    (zeroSumPerturb : Fin D → ZMod p) ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [zeroSumPerturb, ↓reduceIte, Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- The coordinate sum of `zeroSumPerturb` is identically `0` in `𝔽_p` for every `D ≥ 2`. -/
theorem coordSum_zeroSumPerturb {p D : ℕ} (hD : 2 ≤ D) :
    coordSum (zeroSumPerturb : Fin D → ZMod p) = 0 := by
  rw [coordSum_apply]
  let d0 : Fin D := ⟨0, by omega⟩
  let d1 : Fin D := ⟨1, by omega⟩
  have hne : d0 ≠ d1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [d0, d1] at hv
  have hsum : ∑ d : Fin D, (zeroSumPerturb : Fin D → ZMod p) d =
      zeroSumPerturb d0 + zeroSumPerturb d1 := by
    rw [← Finset.sum_pair hne]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro d _ hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    have h0 : d.val ≠ 0 := fun h => hd.1 (Fin.ext h)
    have h1 : d.val ≠ 1 := fun h => hd.2 (Fin.ext h)
    simp [zeroSumPerturb, h0, h1]
  rw [hsum]
  simp [zeroSumPerturb, d0, d1]

/-- Key-compensated perturbation vector for any invertible consensus layer `(θ, k)`:
applying `applyOpVec θ _ k` maps `v + compensatedPerturb θ k` to
`applyOpVec θ v k + zeroSumPerturb`. -/
def compensatedPerturb {p D : ℕ} [Fact p.Prime]
    (θ : OpCode) (k : Fin D → ZMod p) : Fin D → ZMod p :=
  match θ with
  | .add | .sub => zeroSumPerturb
  | .mul => fun d =>
      if d.val = 0 then (k d)⁻¹
      else if d.val = 1 then -(k d)⁻¹
      else 0
  | .div => fun d =>
      if d.val = 0 then k d
      else if d.val = 1 then -k d
      else 0

/-- Key algebraic identity: adding `compensatedPerturb` before layer `(θ, k)` shifts the layer
output by exactly `zeroSumPerturb`. -/
theorem applyOpVec_add_compensatedPerturb {p D : ℕ} [Fact p.Prime]
    (θ : OpCode) (k : Fin D → ZMod p) (hk : VecOpInvertible θ k) (v : Fin D → ZMod p) :
    applyOpVec θ (v + compensatedPerturb θ k) k =
      applyOpVec θ v k + zeroSumPerturb := by
  funext d
  rw [Pi.add_apply, applyOpVec_apply, applyOpVec_apply, Pi.add_apply]
  cases θ with
  | add =>
    simp only [applyOp_add, compensatedPerturb]
    ring
  | sub =>
    simp only [applyOp_sub, compensatedPerturb]
    ring
  | mul =>
    have hne : k d ≠ 0 :=
      (opInvertible_iff .mul (k d)).mp ((vecOpInvertible_iff .mul k).mp hk d) (Or.inl rfl)
    simp only [applyOp_mul, compensatedPerturb, zeroSumPerturb]
    split_ifs <;> simp [add_mul, inv_mul_cancel₀ hne]
  | div =>
    have hne : k d ≠ 0 :=
      (opInvertible_iff .div (k d)).mp ((vecOpInvertible_iff .div k).mp hk d) (Or.inr rfl)
    simp only [applyOp_div, compensatedPerturb, zeroSumPerturb]
    split_ifs <;> simp [add_div, neg_div, div_self hne]

/-- For additive or subtractive layers, `zeroSumPerturb` itself passes unchanged through
`applyOpVec` without requiring any knowledge of the consensus key `k`. -/
theorem applyOpVec_add_zeroSumPerturb_of_add_sub {p D : ℕ} [Fact p.Prime]
    {θ : OpCode} (hθ : θ = .add ∨ θ = .sub) (k v : Fin D → ZMod p) :
    applyOpVec θ (v + zeroSumPerturb) k = applyOpVec θ v k + zeroSumPerturb := by
  funext d
  rcases hθ with rfl | rfl <;>
    simp only [Pi.add_apply, applyOpVec_apply, applyOp_add, applyOp_sub] <;> ring

/-- **Refutation 1 of literal Theorem 2 (`thm:cdif`, `main.tex:388-407`)**:
For every prime `p`, dimension `D ≥ 2`, `N ≥ 2`, client index `j` with `j + 1 < N`, invertible
consensus keys, and arbitrary hash function `H : ZMod p → α` (even injective), there exists a
deviated message `L' ≠ L*_j` sent by a single corrupted client `C_j` (`f = 1`) such that:
1. the honest next client `C_{j+1}` computes a strictly corrupted state `L'_{j+1} ≠ L*_{j+1}`,
2. its scalar coordinate sum equals the honest coordinate sum, and
3. its step checksum matches `σ_{S,j+1}` identically (`0%` detection by `C_{j+1}`). -/
theorem cdif_refutation_zero_sum_evasion {N p D : ℕ} [Fact p.Prime] {α : Type*}
    (hD : 2 ≤ D) (H : ZMod p → α) (L₀ : Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc)
    (j : Fin N) (hj : j.val + 1 < N) :
    let jNext : Fin N := ⟨j.val + 1, hj⟩
    let Lstar_j := encryptState L₀ θ kc j.succ
    let Lstar_next := encryptState L₀ θ kc jNext.succ
    ∃ L' : Fin D → ZMod p,
      L' ≠ Lstar_j ∧
      applyOpVec (θ jNext) L' (kc jNext) ≠ Lstar_next ∧
      coordSum (applyOpVec (θ jNext) L' (kc jNext)) = coordSum Lstar_next ∧
      stepChecksum H (applyOpVec (θ jNext) L' (kc jNext)) =
        coordStepChecksums H L₀ θ kc jNext := by
  intro jNext Lstar_j Lstar_next
  let e := compensatedPerturb (θ jNext) (kc jNext)
  have hcast : j.succ = jNext.castSucc := by ext; rfl
  have hhon : applyOpVec (θ jNext) Lstar_j (kc jNext) = Lstar_next := by
    dsimp only [Lstar_j, Lstar_next]
    rw [hcast, encryptState_castSucc]
    exact applyOpVec_applyInvOpVec (hinv.layer jNext) _
  have hsum : coordSum (applyOpVec (θ jNext) (Lstar_j + e) (kc jNext)) = coordSum Lstar_next := by
    rw [applyOpVec_add_compensatedPerturb (θ jNext) (kc jNext) (hinv.layer jNext) Lstar_j, hhon,
      coordSum_apply, coordSum_apply]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have hzero : ∑ d : Fin D, (zeroSumPerturb : Fin D → ZMod p) d = 0 := by
      simpa [coordSum_apply] using coordSum_zeroSumPerturb (p := p) hD
    rw [hzero, add_zero]
  refine ⟨Lstar_j + e, ?_, ?_, hsum, ?_⟩
  · intro heq
    have hshift := applyOpVec_add_compensatedPerturb (θ jNext) (kc jNext)
      (hinv.layer jNext) Lstar_j
    rw [heq] at hshift
    have hz : (zeroSumPerturb : Fin D → ZMod p) = 0 := by
      have := congrArg (fun u => u - applyOpVec (θ jNext) Lstar_j (kc jNext)) hshift
      simpa using this.symm
    exact zeroSumPerturb_ne_zero hD hz
  · rw [applyOpVec_add_compensatedPerturb (θ jNext) (kc jNext) (hinv.layer jNext) Lstar_j, hhon]
    intro heq
    have hz : (zeroSumPerturb : Fin D → ZMod p) = 0 := by
      have := congrArg (fun u => u - Lstar_next) heq
      simpa using this
    exact zeroSumPerturb_ne_zero hD hz
  · rw [coordStepChecksums_apply, stepChecksum_eq, stepChecksum_eq]
    congr 1
    simpa [coordSum_apply] using hsum

/-- **Refutation 1b of literal Theorem 2 (`thm:cdif`, `main.tex:388-407`)**:
Full-chain silent corruption by a single corrupted client (`f = 1`) for any `D ≥ 2`, prime `p`,
and arbitrary hash `H`. When all clients `m > j` use `{+, -}`, client `j` adds
`zeroSumPerturb` (independent of all subsequent keys); every honest client in the chain
passes its step checksum, no abort occurs, and `runProtocol` releases the corrupted final
aggregate `L₀ + zeroSumPerturb ≠ L₀`. -/
theorem cdif_refutation_full_chain_evasion {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (hD : 2 ≤ D) (H : ZMod p → α) (L₀ : Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc)
    (τ : ℕ) (j : Fin N) (hj : j.val + 1 < N)
    (haddsub : ∀ m : Fin N, j.val < m.val → θ m = .add ∨ θ m = .sub) :
    let actions : Fin N → ClientAction p D := fun m =>
      if m = j then
        .deviate (fun prev => some (applyOpVec (θ j) prev (kc j) + zeroSumPerturb))
      else .honest
    runProtocol H θ kc (coordStepChecksums H L₀ θ kc) τ actions
      (consensusLockedVec L₀ θ kc) = .ok (L₀ + zeroSumPerturb) ∧
      L₀ + zeroSumPerturb ≠ L₀ := by
  intro actions
  have hprefix : ∀ (k : ℕ) (hk : k ≤ N),
      runProtocolPrefix H θ kc (coordStepChecksums H L₀ θ kc) τ actions
        (consensusLockedVec L₀ θ kc) k hk =
        .ok (if k ≤ j.val then encryptState L₀ θ kc ⟨k, Nat.lt_succ_of_le hk⟩
             else encryptState L₀ θ kc ⟨k, Nat.lt_succ_of_le hk⟩ + zeroSumPerturb) := by
    intro k hk
    induction k with
    | zero =>
      rw [runProtocolPrefix_zero, consensusLockedVec_eq]
      simp
    | succ k ih =>
      rw [runProtocolPrefix_succ, ih (Nat.le_of_succ_le hk)]
      set idx : Fin N := ⟨k, hk⟩
      have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (N + 1)) =
          idx.castSucc := rfl
      have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = idx.succ := rfl
      have hcancel : applyOpVec (θ idx) (encryptState L₀ θ kc idx.castSucc) (kc idx) =
          encryptState L₀ θ kc idx.succ := by
        rw [encryptState_castSucc]
        exact applyOpVec_applyInvOpVec (hinv.layer idx) _
      by_cases hlt : k < j.val
      · have hle1 : k ≤ j.val := Nat.le_of_lt hlt
        have hle2 : k + 1 ≤ j.val := hlt
        have hne : idx ≠ j := fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt hlt)
        have hact : actions idx = .honest := by simp [actions, hne]
        simp only [hle1, hle2, ↓reduceIte, hact, validateWithRetries_const, hcast, hcancel,
          coordStepChecksums_apply, hsucc]
      · by_cases heq : k = j.val
        · have hle1 : k ≤ j.val := le_of_eq heq
          have hnle2 : ¬ (k + 1 ≤ j.val) := by omega
          have hidx_eq : idx = j := Fin.ext heq
          have hact : actions idx =
              .deviate (fun prev => some (applyOpVec (θ j) prev (kc j) + zeroSumPerturb)) := by
            simp [actions, hidx_eq]
          simp only [hle1, hnle2, ↓reduceIte, hact, hcast, hsucc]
          rw [← hidx_eq, hcancel]
        · have hgt : j.val < k := by omega
          have hnle1 : ¬ (k ≤ j.val) := by omega
          have hnle2 : ¬ (k + 1 ≤ j.val) := by omega
          have hne : idx ≠ j := fun h => absurd (congrArg Fin.val h) (by omega)
          have hact : actions idx = .honest := by simp [actions, hne]
          have hshift := applyOpVec_add_zeroSumPerturb_of_add_sub (haddsub idx hgt)
            (kc idx) (encryptState L₀ θ kc idx.castSucc)
          rw [hcancel] at hshift
          have hchk : stepChecksum H (encryptState L₀ θ kc idx.succ + zeroSumPerturb) =
              coordStepChecksums H L₀ θ kc idx := by
            rw [coordStepChecksums_apply, stepChecksum_eq, stepChecksum_eq]
            congr 1
            simp only [Pi.add_apply, Finset.sum_add_distrib]
            have hzero : ∑ d : Fin D, (zeroSumPerturb : Fin D → ZMod p) d = 0 := by
              simpa [coordSum_apply] using coordSum_zeroSumPerturb (p := p) hD
            rw [hzero, add_zero]
          simp only [hnle1, hnle2, ↓reduceIte, hact, validateWithRetries_const, hcast, hshift,
            hchk, hsucc]
  refine ⟨?_, ?_⟩
  · rw [runProtocol_eq_prefix, hprefix N le_rfl]
    have hnle : ¬ (N ≤ j.val) := by omega
    have hlast : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := rfl
    simp only [hnle, ↓reduceIte, hlast, encryptState_last]
  · intro heq
    have hz : (zeroSumPerturb : Fin D → ZMod p) = 0 := by
      have := congrArg (fun u => u - L₀) heq
      simpa using this
    exact zeroSumPerturb_ne_zero hD hz

/-- **Refutation 1c of literal Theorem 2 (`thm:cdif`, `main.tex:388-407`)**:
Even over a uniformly random `κ`-bit hash function `H ← Unif(𝔽_p → BitVec κ)` (ideal Random
Oracle), the probability that honest client `C_{j+1}` detects the zero-sum deviation via `σ_S`
is exactly `0`, strictly below the claimed `1 - 2^(-κ)` for every `κ ≥ 1`. -/
theorem cdif_refutation_random_oracle_prob_zero {N p D κ : ℕ} [Fact p.Prime]
    (hD : 2 ≤ D) (hκ : 1 ≤ κ) (L₀ : Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc) (j : Fin N) (hj : j.val + 1 < N) :
    let jNext : Fin N := ⟨j.val + 1, hj⟩
    let Lstar_j := encryptState L₀ θ kc j.succ
    let L' := Lstar_j + compensatedPerturb (θ jNext) (kc jNext)
    let detectGame : Game :=
      (PMF.uniformOfFintype (ZMod p → BitVec κ)).map fun H =>
        decide (stepChecksum H (applyOpVec (θ jNext) L' (kc jNext)) ≠
          coordStepChecksums H L₀ θ kc jNext)
    Game.succProbability detectGame = 0 ∧
      (Game.succProbability detectGame : ℝ) < 1 - ((2 ^ κ : ℕ) : ℝ)⁻¹ := by
  intro jNext Lstar_j L' detectGame
  have hcast : j.succ = jNext.castSucc := by ext; rfl
  have hhon : applyOpVec (θ jNext) Lstar_j (kc jNext) = encryptState L₀ θ kc jNext.succ := by
    dsimp only [Lstar_j]
    rw [hcast, encryptState_castSucc]
    exact applyOpVec_applyInvOpVec (hinv.layer jNext) _
  have hsum_eq : coordSum (applyOpVec (θ jNext) L' (kc jNext)) =
      coordSum (encryptState L₀ θ kc jNext.succ) := by
    dsimp only [L']
    rw [applyOpVec_add_compensatedPerturb (θ jNext) (kc jNext) (hinv.layer jNext) Lstar_j, hhon,
      coordSum_apply, coordSum_apply]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have hzero : ∑ d : Fin D, (zeroSumPerturb : Fin D → ZMod p) d = 0 := by
      simpa [coordSum_apply] using coordSum_zeroSumPerturb (p := p) hD
    rw [hzero, add_zero]
  have hconst : ∀ H : ZMod p → BitVec κ,
      decide (stepChecksum H (applyOpVec (θ jNext) L' (kc jNext)) ≠
        coordStepChecksums H L₀ θ kc jNext) = false := by
    intro H
    rw [decide_eq_false_iff_not, not_not, coordStepChecksums_apply,
      stepChecksum_eq, stepChecksum_eq]
    congr 1
    simpa [coordSum_apply] using hsum_eq
  have hgame : detectGame = PMF.pure false := by
    dsimp only [detectGame]
    have hfun : (fun H : ZMod p → BitVec κ =>
        decide (stepChecksum H (applyOpVec (θ jNext) L' (kc jNext)) ≠
          coordStepChecksums H L₀ θ kc jNext)) = Function.const _ false := funext hconst
    rw [hfun, PMF.map_const]
  have hprob : Game.succProbability detectGame = 0 := by
    rw [hgame]
    simp [Game.succProbability]
  refine ⟨hprob, ?_⟩
  rw [hprob]
  simp only [NNReal.coe_zero, sub_pos]
  have h2 : (1 : ℝ) < ((2 ^ κ : ℕ) : ℝ) := by
    exact_mod_cast (Nat.one_lt_two_pow (Nat.ne_of_gt hκ))
  exact inv_lt_one_of_one_lt₀ h2

/-- **Refutation 2 of literal Theorem 2 (`thm:cdif`, `main.tex:388-407`)**:
Even in the scalar case `D = 1`, when the single corrupted client (`f = 1`) is the last client
`C_{N-1}`:
1. all `N - 1` preceding honest clients complete and pass `L*_{N-1}` to `C_{N-1}`,
2. `C_{N-1}` recovers the exact final aggregate `L₀` locally from `L*_{N-1}`,
3. if `C_{N-1}` withholds (`none`), `runProtocol` aborts so no honest client obtains `L₀`, and
4. no subsequent client index `> N - 1` exists in `Fin N`. -/
theorem cdif_refutation_last_client {N p D : ℕ} [Fact p.Prime] {α : Type*} [DecidableEq α]
    (hN : 1 ≤ N) (H : ZMod p → α) (L₀ : Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc) (τ : ℕ) :
    let lastClient : Fin N := ⟨N - 1, by omega⟩
    let actions : Fin N → ClientAction p D := fun m =>
      if m = lastClient then .deviate (fun _ => none) else .honest
    let prevState := encryptState L₀ θ kc lastClient.castSucc
    runProtocolPrefix H θ kc (coordStepChecksums H L₀ θ kc) τ actions
      (consensusLockedVec L₀ θ kc) (N - 1) (Nat.sub_le N 1) = .ok prevState ∧
    applyOpVec (θ lastClient) prevState (kc lastClient) = L₀ ∧
    runProtocol H θ kc (coordStepChecksums H L₀ θ kc) τ actions
      (consensusLockedVec L₀ θ kc) = .aborted lastClient ∧
    (¬ ∃ m : Fin N, lastClient.val < m.val) := by
  intro lastClient actions prevState
  have hpre : ∀ (k : ℕ) (hk : k ≤ N - 1),
      runProtocolPrefix H θ kc (coordStepChecksums H L₀ θ kc) τ actions
        (consensusLockedVec L₀ θ kc) k (le_trans hk (Nat.sub_le N 1)) =
        .ok (encryptState L₀ θ kc ⟨k, by omega⟩) := by
    intro k hk
    induction k with
    | zero =>
      rw [runProtocolPrefix_zero, consensusLockedVec_eq]
      rfl
    | succ k ih =>
      rw [runProtocolPrefix_succ, ih (Nat.le_of_succ_le hk)]
      set idx : Fin N := ⟨k, le_trans hk (Nat.sub_le N 1)⟩
      have hne : idx ≠ lastClient := by
        intro h
        have hv : k = N - 1 := congrArg Fin.val h
        omega
      have hact : actions idx = .honest := by simp [actions, hne]
      have hcast : (⟨k, by omega⟩ : Fin (N + 1)) = idx.castSucc := rfl
      have hsucc : (⟨k + 1, by omega⟩ : Fin (N + 1)) = idx.succ := rfl
      have hcancel : applyOpVec (θ idx) (encryptState L₀ θ kc idx.castSucc) (kc idx) =
          encryptState L₀ θ kc idx.succ := by
        rw [encryptState_castSucc]
        exact applyOpVec_applyInvOpVec (hinv.layer idx) _
      simp only [hact, validateWithRetries_const, hcast, hcancel, coordStepChecksums_apply,
        hsucc, ↓reduceIte]
  have hpreLast := hpre (N - 1) le_rfl
  have hrec : applyOpVec (θ lastClient) prevState (kc lastClient) = L₀ := by
    dsimp only [prevState]
    rw [encryptState_castSucc, applyOpVec_applyInvOpVec (hinv.layer lastClient)]
    have hsuccLast : lastClient.succ = Fin.last N := by
      ext
      simp only [Fin.val_succ, Fin.val_last, lastClient]
      omega
    rw [hsuccLast, encryptState_last]
  have hrun : runProtocol H θ kc (coordStepChecksums H L₀ θ kc) τ actions
      (consensusLockedVec L₀ θ kc) = .aborted lastClient := by
    rw [runProtocol_eq_prefix]
    have hNstep : N = (N - 1) + 1 := by omega
    have hEq : runProtocolPrefix H θ kc (coordStepChecksums H L₀ θ kc) τ actions
        (consensusLockedVec L₀ θ kc) N le_rfl =
        runProtocolPrefix H θ kc (coordStepChecksums H L₀ θ kc) τ actions
          (consensusLockedVec L₀ θ kc) ((N - 1) + 1) (by omega) := by
      congr 1
    rw [hEq, runProtocolPrefix_succ, hpreLast]
    have hidx : (⟨N - 1, by omega⟩ : Fin N) = lastClient := rfl
    simp [hidx, actions]
  have hnoNext : ¬ ∃ m : Fin N, lastClient.val < m.val := by
    rintro ⟨m, hm⟩
    have := m.isLt
    dsimp only [lastClient] at hm
    omega
  exact ⟨hpreLast, hrec, hrun, hnoNext⟩

/-- **Refutation 3 of literal Theorem 2 (`thm:cdif`, `main.tex:388-407`)**:
Even in the scalar case `D = 1` with any injective hash `H`, for any `N ≥ 3` and `f = 2`
corrupted clients (`C_0` and `C_1`), `C_0` can deviate from the honest state (`L' ≠ L*_1`) and
`C_1` can deviate from applying `∘_{θ_1} k_{c,1}` to its input by restoring `L*_2`; all remaining
honest clients succeed and `runProtocol` returns `.ok L₀`. This directly refutes the literal
"protocol execution succeeds if and only if all clients follow the protocol faithfully" claim. -/
theorem cdif_refutation_colluding_cancellation {N p D : ℕ} [Fact p.Prime] {α : Type*}
    [DecidableEq α] (hN : 3 ≤ N) (hD : 1 ≤ D) (H : ZMod p → α) (L₀ : Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc) (τ : ℕ) :
    let c0 : Fin N := ⟨0, by omega⟩
    let c1 : Fin N := ⟨1, by omega⟩
    let bad0 : Fin D → ZMod p := encryptState L₀ θ kc c0.succ + (fun _ => 1)
    let actions : Fin N → ClientAction p D := fun m =>
      if m = c0 then .deviate (fun _ => some bad0)
      else if m = c1 then .deviate (fun _ => some (encryptState L₀ θ kc c1.succ))
      else .honest
    bad0 ≠ encryptState L₀ θ kc c0.succ ∧
      applyOpVec (θ c1) bad0 (kc c1) ≠ encryptState L₀ θ kc c1.succ ∧
      runProtocol H θ kc (coordStepChecksums H L₀ θ kc) τ actions
        (consensusLockedVec L₀ θ kc) = .ok L₀ := by
  intro c0 c1 bad0 actions
  have hbad0 : bad0 ≠ encryptState L₀ θ kc c0.succ := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [bad0, Pi.add_apply] at h0
    have h1 : (1 : ZMod p) = 0 := by
      have := congrArg (fun x => x - encryptState L₀ θ kc c0.succ ⟨0, by omega⟩) h0
      simp at this
    exact one_ne_zero h1
  have hbad1 : applyOpVec (θ c1) bad0 (kc c1) ≠ encryptState L₀ θ kc c1.succ := by
    have hcast : c0.succ = c1.castSucc := by ext; rfl
    have hhon : applyOpVec (θ c1) (encryptState L₀ θ kc c0.succ) (kc c1) =
        encryptState L₀ θ kc c1.succ := by
      rw [hcast, encryptState_castSucc]
      exact applyOpVec_applyInvOpVec (hinv.layer c1) _
    rw [← hhon]
    exact step_deviation_propagates (hinv.layer c1) hbad0
  have hpre : ∀ (k : ℕ) (hk : k ≤ N), 2 ≤ k →
      runProtocolPrefix H θ kc (coordStepChecksums H L₀ θ kc) τ actions
        (consensusLockedVec L₀ θ kc) k hk =
        .ok (encryptState L₀ θ kc ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k hk h2k
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k = 1
      · subst hk2
        rw [runProtocolPrefix_succ, runProtocolPrefix_succ, runProtocolPrefix_zero]
        have hc0 : (⟨0, Nat.le_of_succ_le hk⟩ : Fin N) = c0 := rfl
        have hc1 : (⟨1, hk⟩ : Fin N) = c1 := rfl
        have hc10 : c1 ≠ c0 := by
          intro h
          have hv := congrArg Fin.val h
          simp [c0, c1] at hv
        simp only [hc0, hc1, actions, ↓reduceIte, hc10]
        rfl
      · have hge : 2 ≤ k := by omega
        rw [runProtocolPrefix_succ, ih (Nat.le_of_succ_le hk) hge]
        set idx : Fin N := ⟨k, hk⟩
        have hne0 : idx ≠ c0 := by
          intro h
          have hv : k = 0 := congrArg Fin.val h
          omega
        have hne1 : idx ≠ c1 := by
          intro h
          have hv : k = 1 := congrArg Fin.val h
          omega
        have hact : actions idx = .honest := by simp [actions, hne0, hne1]
        have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (N + 1)) =
            idx.castSucc := rfl
        have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = idx.succ := rfl
        have hcancel : applyOpVec (θ idx) (encryptState L₀ θ kc idx.castSucc) (kc idx) =
            encryptState L₀ θ kc idx.succ := by
          rw [encryptState_castSucc]
          exact applyOpVec_applyInvOpVec (hinv.layer idx) _
        simp only [hact, validateWithRetries_const, hcast, hcancel, coordStepChecksums_apply,
          hsucc, ↓reduceIte]
  refine ⟨hbad0, hbad1, ?_⟩
  rw [runProtocol_eq_prefix, hpre N le_rfl (by omega)]
  have hlast : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := rfl
  rw [hlast, encryptState_last]

/-- Concrete unconditional standing-hypothesis non-vacuity witness paired with the
refutations of Theorem 2 (`p = 7, N = 3, D = 2, κ = 8`): all standing hypotheses of Sections 3–5
(`Fact p.Prime`, `OverflowCondition`, `ConsensusKeysInvertible`, non-vanishing aggregate,
injective 8-bit hash `H`) hold simultaneously, and a single corrupted client `C_0` (`f = 1`)
silently corrupts the released aggregate without triggering any abort. -/
theorem cdif_standing_hypotheses_nonvacuity :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ (H : ZMod 7 → BitVec 8) (keys : Fin 3 → ObfKey 7 2)
      (data : Fin 3 → Fin 2 → ZMod 7)
      (θ : Fin 3 → OpCode) (kc : Fin 3 → Fin 2 → ZMod 7)
      (actions : Fin 3 → ClientAction 7 2),
      Function.Injective H ∧
      OverflowCondition data keys ∧
      ConsensusKeysInvertible θ kc ∧
      (∀ d : Fin 2, initialAggregate (obfuscateAll keys data) d ≠ 0) ∧
      (let L₀ := initialAggregate (obfuscateAll keys data)
       ∃ Lbad : Fin 2 → ZMod 7,
         Lbad ≠ L₀ ∧
         runProtocol H θ kc (coordStepChecksums H L₀ θ kc) 3 actions
           (consensusLockedVec L₀ θ kc) = .ok Lbad) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let H : ZMod 7 → BitVec 8 := fun x => BitVec.ofNat 8 x.val
  let u2 : (ZMod 7)ˣ := Units.mkOfMulEqOne 2 4 (by decide)
  let u3 : (ZMod 7)ˣ := Units.mkOfMulEqOne 3 5 (by decide)
  let u5 : (ZMod 7)ˣ := Units.mkOfMulEqOne 5 3 (by decide)
  let keys : Fin 3 → ObfKey 7 2 :=
    ![⟨u2, ![1, 1]⟩, ⟨u3, ![1, 1]⟩, ⟨u5, ![0, 1]⟩]
  let data : Fin 3 → Fin 2 → ZMod 7 :=
    ![![1, 2], ![2, 1], ![1, 1]]
  let θ : Fin 3 → OpCode := ![.mul, .add, .sub]
  let kc : Fin 3 → Fin 2 → ZMod 7 := ![![2, 3], ![4, 5], ![1, 6]]
  let actions : Fin 3 → ClientAction 7 2 := fun m =>
    if m = (0 : Fin 3) then
      .deviate (fun prev => some (applyOpVec (θ 0) prev (kc 0) + zeroSumPerturb))
    else .honest
  have hH : Function.Injective H := by
    intro a b hab
    have hval : a.val = b.val := by
      have := congrArg BitVec.toNat hab
      simp only [H, BitVec.toNat_ofNat] at this
      have ha : a.val < 2 ^ 8 := lt_trans a.val_lt (by decide)
      have hb : b.val < 2 ^ 8 := lt_trans b.val_lt (by decide)
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact ZMod.val_injective 7 hval
  have hov : OverflowCondition data keys := by
    rw [overflowCondition_iff]
    intro i j d d'
    fin_cases i <;> fin_cases j <;> fin_cases d <;> fin_cases d' <;> decide
  have hinv : ConsensusKeysInvertible θ kc := by
    rw [consensusKeysInvertible_iff]
    intro i
    rw [vecOpInvertible_iff]
    intro d
    rw [opInvertible_iff]
    fin_cases i <;> fin_cases d <;> decide
  have hnz : ∀ d : Fin 2, initialAggregate (obfuscateAll keys data) d ≠ 0 := by
    intro d
    fin_cases d
    · rw [initialAggregate_apply, Fin.sum_univ_three]
      simp only [obfuscateAll_apply, obfuscate_apply, keys, data, u2, u3, u5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      decide
    · rw [initialAggregate_apply, Fin.sum_univ_three]
      simp only [obfuscateAll_apply, obfuscate_apply, keys, data, u2, u3, u5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      decide
  refine ⟨H, keys, data, θ, kc, actions, hH, hov, hinv, hnz, ?_⟩
  have haddsub : ∀ m : Fin 3, (0 : Fin 3).val < m.val → θ m = .add ∨ θ m = .sub := by
    intro m hm
    fin_cases m
    · simp at hm
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hev := cdif_refutation_full_chain_evasion (by decide : 2 ≤ 2) H
    (initialAggregate (obfuscateAll keys data)) θ kc hinv 3 (0 : Fin 3) (by decide) haddsub
  exact ⟨initialAggregate (obfuscateAll keys data) + zeroSumPerturb, hev.2, hev.1⟩

/-! ### Part 3: Repaired Positive Guarantees (Full-Vector Checksum / Scalar `D = 1` Case) -/

/-- Exact random-oracle collision probability for any two distinct inputs `x ≠ y` in a finite
domain `X` hashed uniformly into a nonempty finite digest space `Y`:
`Pr_{H ← Unif(X → Y)}[H(x) = H(y)] = |Y|⁻¹` and `Pr[H(x) ≠ H(y)] = 1 - |Y|⁻¹`. -/
theorem uniform_hash_collision_prob {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {x y : X} (hxy : x ≠ y) :
    let collGame : Game :=
      (PMF.uniformOfFintype (X → Y)).map (fun H => decide (H x = H y))
    let detGame : Game :=
      (PMF.uniformOfFintype (X → Y)).map (fun H => decide (H x ≠ H y))
    Game.succProbability collGame = ((Fintype.card Y : ℕ) : ℝ≥0)⁻¹ ∧
      Game.succProbability detGame = 1 - ((Fintype.card Y : ℕ) : ℝ≥0)⁻¹ := by
  intro collGame detGame
  let equivColl : {H : X → Y // H x = H y} ≃ ({z : X // z ≠ y} → Y) :=
    { toFun := fun H z => H.val z.val
      invFun := fun g =>
        ⟨fun z => if hz : z = y then g ⟨x, hxy⟩ else g ⟨z, hz⟩, by
          simp [hxy]⟩
      left_inv := fun H => by
        ext z
        by_cases hz : z = y
        · simp [hz, H.property]
        · simp [hz]
      right_inv := fun g => by
        ext z
        simp [z.property] }
  have hcardSub : Fintype.card {z : X // z ≠ y} + 1 = Fintype.card X := by
    have h := Fintype.card_subtype_compl (fun z : X => z = y)
    have h1 : Fintype.card {z : X // z = y} = 1 := Fintype.card_unique
    have hne_eq : Fintype.card {z : X // z ≠ y} = Fintype.card {z : X // ¬ z = y} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  have hcardColl : Fintype.card {H : X → Y // H x = H y} =
      Fintype.card Y ^ Fintype.card {z : X // z ≠ y} := by
    rw [Fintype.card_congr equivColl, Fintype.card_fun]
  have hcardAll : Fintype.card (X → Y) =
      Fintype.card Y * Fintype.card {H : X → Y // H x = H y} := by
    rw [Fintype.card_fun, hcardColl, ← hcardSub, pow_succ']
  have hposY : 0 < Fintype.card Y := Fintype.card_pos
  have hposColl : 0 < Fintype.card {H : X → Y // H x = H y} := by
    rw [hcardColl]
    exact pow_pos hposY _
  have happly : collGame true = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    dsimp only [collGame]
    rw [PMF.map_apply, tsum_fintype]
    calc
      _ = ∑ H ∈ Finset.univ.filter (fun H : X → Y => H x = H y),
            (Fintype.card (X → Y) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun H _ => ?_
        by_cases h : H x = H y <;> simp [h, PMF.uniformOfFintype_apply]
      _ = (Fintype.card {H : X → Y // H x = H y} : ℝ≥0∞) * (Fintype.card (X → Y) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
      _ = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
        rw [hcardAll, Nat.cast_mul, ENNReal.mul_inv
          (Or.inl (Nat.cast_ne_zero.mpr (ne_of_gt hposY)))
          (Or.inl (ENNReal.natCast_ne_top _)), mul_left_comm,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hposColl))
            (ENNReal.natCast_ne_top _), mul_one]
  have hsuccColl : Game.succProbability collGame = ((Fintype.card Y : ℕ) : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, happly, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  have hdetNot : detGame = collGame.map Bool.not := by
    dsimp only [detGame, collGame]
    rw [PMF.map_comp]
    congr 1
  have hsuccDet : Game.succProbability detGame = 1 - ((Fintype.card Y : ℕ) : ℝ≥0)⁻¹ := by
    rw [hdetNot, Game.succProbability_not, Game.failProbability_eq, hsuccColl]
  exact ⟨hsuccColl, hsuccDet⟩

private theorem card_bitVec (κ : ℕ) : Fintype.card (BitVec κ) = 2 ^ κ := by
  let e : BitVec κ ≃ Fin (2 ^ κ) :=
    { toFun := BitVec.toFin
      invFun := BitVec.ofFin
      left_inv := BitVec.ofFin_toFin
      right_inv := BitVec.toFin_ofFin }
  rw [Fintype.card_congr e, Fintype.card_fin]

private theorem next_step_deviates {N p D : ℕ} [Fact p.Prime]
    (L₀ : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc) (j : Fin N) (hj : j.val + 1 < N)
    {L' : Fin D → ZMod p} (hdev : L' ≠ encryptState L₀ θ kc j.succ) :
    let jNext : Fin N := ⟨j.val + 1, hj⟩
    applyOpVec (θ jNext) L' (kc jNext) ≠ encryptState L₀ θ kc jNext.succ := by
  intro jNext
  have hcast : j.succ = jNext.castSucc := by ext; rfl
  have hhon : applyOpVec (θ jNext) (encryptState L₀ θ kc j.succ) (kc jNext) =
      encryptState L₀ θ kc jNext.succ := by
    rw [hcast, encryptState_castSucc]
    exact applyOpVec_applyInvOpVec (hinv.layer jNext) _
  rw [← hhon]
  exact step_deviation_propagates (hinv.layer jNext) hdev

/-- Repaired collision-reduction guarantee: under a full-vector checksum
`H_vec : (Fin D → ZMod p) → α`, if corrupted client `C_j` (`j + 1 < N`) deviates to `L' ≠ L*_j`
and honest client `C_{j+1}` fails to detect the deviation across an invertible layer, then the
outgoing pair `(L'_{j+1}, L*_{j+1})` is an explicit collision of `H_vec`. -/
theorem cdif_repaired_collision_of_undetected {N p D : ℕ} [Fact p.Prime] {α : Type*}
    (H_vec : (Fin D → ZMod p) → α) (L₀ : Fin D → ZMod p)
    (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc)
    (j : Fin N) (hj : j.val + 1 < N)
    {L' : Fin D → ZMod p} (hdev : L' ≠ encryptState L₀ θ kc j.succ)
    (hmatch : H_vec (applyOpVec (θ ⟨j.val + 1, hj⟩) L' (kc ⟨j.val + 1, hj⟩)) =
      H_vec (encryptState L₀ θ kc (⟨j.val + 1, hj⟩ : Fin N).succ)) :
    let jNext : Fin N := ⟨j.val + 1, hj⟩
    applyOpVec (θ jNext) L' (kc jNext) ≠ encryptState L₀ θ kc jNext.succ ∧
      H_vec (applyOpVec (θ jNext) L' (kc jNext)) =
        H_vec (encryptState L₀ θ kc jNext.succ) :=
  ⟨next_step_deviates L₀ θ kc hinv j hj hdev, hmatch⟩

/-- Repaired random-oracle detection theorem: hashing the full state vector with a uniformly
random `κ`-bit hash `H_vec ← Unif(𝔽_p^D → BitVec κ)` causes honest client `C_{j+1}` (`j + 1 < N`)
to detect any deviation `L' ≠ L*_j` across an invertible layer with exact probability
`1 - 2^(-κ)`. -/
theorem cdif_repaired_full_vector_random_oracle_detection {N p D κ : ℕ} [Fact p.Prime]
    (L₀ : Fin D → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin D → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc) (j : Fin N) (hj : j.val + 1 < N)
    {L' : Fin D → ZMod p} (hdev : L' ≠ encryptState L₀ θ kc j.succ) :
    let jNext : Fin N := ⟨j.val + 1, hj⟩
    let detGame : Game :=
      (PMF.uniformOfFintype ((Fin D → ZMod p) → BitVec κ)).map fun H_vec =>
        decide (H_vec (applyOpVec (θ jNext) L' (kc jNext)) ≠
          H_vec (encryptState L₀ θ kc jNext.succ))
    Game.succProbability detGame = 1 - ((2 ^ κ : ℕ) : ℝ≥0)⁻¹ := by
  intro jNext detGame
  have hne : applyOpVec (θ jNext) L' (kc jNext) ≠ encryptState L₀ θ kc jNext.succ :=
    next_step_deviates L₀ θ kc hinv j hj hdev
  have hprob := (uniform_hash_collision_prob (Y := BitVec κ) hne).2
  simpa [detGame, card_bitVec] using hprob

/-- Scalar (`D = 1`) random-oracle detection theorem for the paper's actual step checksum `σ_S`:
when `D = 1`, `coordSum` is bijective, so under a uniformly random `κ`-bit hash
`H ← Unif(𝔽_p → BitVec κ)`, any deviation `L' ≠ L*_j` by `C_j` (`j + 1 < N`) is detected by
honest client `C_{j+1}` via `σ_S` with exact probability `1 - 2^(-κ)`. -/
theorem cdif_scalar_random_oracle_detection {N p κ : ℕ} [Fact p.Prime]
    (L₀ : Fin 1 → ZMod p) (θ : Fin N → OpCode) (kc : Fin N → Fin 1 → ZMod p)
    (hinv : ConsensusKeysInvertible θ kc) (j : Fin N) (hj : j.val + 1 < N)
    {L' : Fin 1 → ZMod p} (hdev : L' ≠ encryptState L₀ θ kc j.succ) :
    let jNext : Fin N := ⟨j.val + 1, hj⟩
    let detGame : Game :=
      (PMF.uniformOfFintype (ZMod p → BitVec κ)).map fun H =>
        decide (stepChecksum H (applyOpVec (θ jNext) L' (kc jNext)) ≠
          coordStepChecksums H L₀ θ kc jNext)
    Game.succProbability detGame = 1 - ((2 ^ κ : ℕ) : ℝ≥0)⁻¹ := by
  intro jNext detGame
  have hne : applyOpVec (θ jNext) L' (kc jNext) ≠ encryptState L₀ θ kc jNext.succ :=
    next_step_deviates L₀ θ kc hinv j hj hdev
  have hsum_ne : coordSum (applyOpVec (θ jNext) L' (kc jNext)) ≠
      coordSum (encryptState L₀ θ kc jNext.succ) := by
    intro hsum
    apply hne
    funext d
    fin_cases d
    simpa [coordSum_apply] using hsum
  have hprob := (uniform_hash_collision_prob (Y := BitVec κ) hsum_ne).2
  have hdetEq : detGame =
      (PMF.uniformOfFintype (ZMod p → BitVec κ)).map fun H =>
        decide (H (coordSum (applyOpVec (θ jNext) L' (kc jNext))) ≠
          H (coordSum (encryptState L₀ θ kc jNext.succ))) := by
    dsimp only [detGame]
    congr 1
    funext H
    rw [coordStepChecksums_apply, stepChecksum_eq, stepChecksum_eq, coordSum_apply, coordSum_apply]
  rw [hdetEq]
  simpa [card_bitVec] using hprob

end Papers.arxiv_2601_00418
