module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Muca Cirone, Cristopher Salvi,
   "ParallelFlow: Parallelizing Linear Transformers via Flow Discretization", arXiv:2504.00492
   (v1), https://arxiv.org/abs/2504.00492v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00492.TensorInversion
import Mathlib.Tactic

/-!
# Signature-Kernel-Inspired Antidiagonal Delta-Rule Solver

This module formalizes the two-dimensional Goursat recurrence, its partial-sum representation and
diagonal correspondence with the low-rank delta-rule propagator factors, antidiagonal dependency
independence, and the rolling-antidiagonal parallel chunk algorithm from Section 3.2, Appendix A.3,
and Figure 2 of `arXiv:2504.00492v1` under standard Lean axioms.

## Main declarations

- `sigDeltaGrid`, `sigDeltaGrid_zero`, `sigDeltaGrid_diag`, `sigDeltaGrid_step_lt`,
  `sigDeltaGrid_gt`: two-dimensional Goursat recurrence parameterized by initial row `X`, driver
  `A`, and keys `B`.
- `sigDeltaGrid_eq_partial_sum`, `sigDeltaGrid_diag_eq_discreteW`,
  `sigDeltaGrid_diag_eq_discreteU`: partial-sum formula for `n ≤ k` and identification of the
  diagonal entries with `discreteW` (for `X = A`) and `discreteU` (for `X = A_tilde`).
- `antidiagIndex`, `antidiagSlice`, `antidiagSlice_eq_of_prev`: antidiagonal decomposition and
  intra-antidiagonal dependency independence.
- `SigDeltaRollState`, `sigDeltaRollInit`, `sigDeltaRollStep`, `sigDeltaRollStateAt`,
  `sigDeltaRollStateAt_inv`, `sigDeltaDiagFactors`, `chunkSigDeltaRuleOptim`,
  `chunkSigDeltaRuleOptim_eq_discreteLowRankState`,
  `chunkSigDeltaRuleOptim_eq_chunkTensorInvDeltaRule`: rolling-antidiagonal chunk solver and
  equivalence with `discreteLowRankState` and `chunkTensorInvDeltaRule`.
- `benchmarkSigDelta_eq_discreteLowRankState`, `benchmarkSigDelta_eval`: non-degenerate
  `L = 3, R = 2, d = 2` verification across antidiagonal sweeps `i = 0, …, 4`.

## Source correspondence

- Theorem 3.5 (`theo:sig_delta`, Section 3.2, lines 456–475) and Appendix A.3
  (`app:sig_algo_proofs`, lines 870–941): `sigDeltaGrid`, `sigDeltaGrid_eq_partial_sum`,
  `sigDeltaGrid_diag_eq_discreteW`, `sigDeltaGrid_diag_eq_discreteU`.
- Section 3.2 antidiagonal parallelism remark (lines 481–483): `antidiagIndex`, `antidiagSlice`,
  `antidiagSlice_eq_of_prev`.
- Figure 2 (`sig_Delta_code_optimal.tex`, `chunk_sigDeltaRule_optim`,
  lines 25–88): `SigDeltaRollState`, `sigDeltaRollInit`, `sigDeltaRollStep`,
  `sigDeltaRollStateAt`, `sigDeltaDiagFactors`, `chunkSigDeltaRuleOptim`,
  `chunkSigDeltaRuleOptim_eq_discreteLowRankState`,
  `chunkSigDeltaRuleOptim_eq_chunkTensorInvDeltaRule`.

## Formalization Notes

- Figure 2 (`sig_Delta_code_optimal.tex`, line 84, included in
  `main.tex` of `arXiv:2504.00492v1`): as in Figure 1, `temp = U + einsum(W, S_0, "t i k, k m ->
  t i m")` contracts `W` with `S_0` rather than `S_0ᵀ`, whereas line 83 (`# S_1 = S_0 + ( U +
  (W @ S_0.T)).T @ B`) and Theorem 3.3 use `S_0ᵀ`. Formalized with `S_0ᵀ` in
  `chunkSigDeltaRuleOptim`; see `untransposed_contraction_ne_discreteLowRankState` in
  `Papers.arxiv_2504_00492.TensorInversion` for the counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2504_00492

open scoped Matrix

/-! ### Two-Dimensional Goursat Grid Recurrence -/

section GoursatGrid

variable {d R : ℕ}

/-- Two-dimensional Goursat grid `W(t_m, t_k)` parameterized by an initial first-row sequence
`X : ℕ → Matrix (Fin d) (Fin R) ℝ` (taken to be `A` for `W` and `A_tilde` for `U`), driver
sequence `A`, and key sequence `B`. Entries above the diagonal (`k < m`) vanish. -/
def sigDeltaGrid (X A B : ℕ → Matrix (Fin d) (Fin R) ℝ) : ℕ → ℕ → Matrix (Fin d) (Fin R) ℝ
  | 0, k => X k
  | m + 1, k =>
    if k < m + 1 then 0
    else if k = m + 1 then
      sigDeltaGrid X A B m (m + 1) + sigDeltaGrid X A B m m * (B m)ᵀ * A (m + 1)
    else
      sigDeltaGrid X A B m k + sigDeltaGrid X A B (m + 1) (k - 1) -
        sigDeltaGrid X A B m (k - 1) + sigDeltaGrid X A B m m * (B m)ᵀ * (A k - A (k - 1))
termination_by m k => (m, k)

/-- First-row boundary condition `W(t_0, t_k) = X_{t_k}`. -/
@[simp]
theorem sigDeltaGrid_zero (X A B : ℕ → Matrix (Fin d) (Fin R) ℝ) (k : ℕ) :
    sigDeltaGrid X A B 0 k = X k := by
  rw [sigDeltaGrid]

/-- Vanishing of entries strictly above the diagonal (`k < m`). -/
@[simp]
theorem sigDeltaGrid_gt (X A B : ℕ → Matrix (Fin d) (Fin R) ℝ) {m k : ℕ} (hkm : k < m) :
    sigDeltaGrid X A B m k = 0 := by
  cases m with
  | zero => exact absurd hkm (Nat.not_lt_zero k)
  | succ m => simp [sigDeltaGrid, hkm]

/-- Diagonal step `W(t_{m+1}, t_{m+1}) = W(t_m, t_{m+1}) + W(t_m, t_m) B_{t_m}ᵀ A_{t_{m+1}}`. -/
theorem sigDeltaGrid_diag (X A B : ℕ → Matrix (Fin d) (Fin R) ℝ) (m : ℕ) :
    sigDeltaGrid X A B (m + 1) (m + 1) =
      sigDeltaGrid X A B m (m + 1) + sigDeltaGrid X A B m m * (B m)ᵀ * A (m + 1) := by
  rw [sigDeltaGrid]; simp

/-- Interior Goursat recurrence for `m < k`:
`W(t_{m+1}, t_{k+1}) = W(t_m, t_{k+1}) + W(t_{m+1}, t_k) - W(t_m, t_k) +
  W(t_m, t_m) B_{t_m}ᵀ (A_{t_{k+1}} - A_{t_k})`. -/
theorem sigDeltaGrid_step_lt (X A B : ℕ → Matrix (Fin d) (Fin R) ℝ) {m k : ℕ} (hmk : m < k) :
    sigDeltaGrid X A B (m + 1) (k + 1) =
      sigDeltaGrid X A B m (k + 1) + sigDeltaGrid X A B (m + 1) k -
        sigDeltaGrid X A B m k + sigDeltaGrid X A B m m * (B m)ᵀ * (A (k + 1) - A k) := by
  have h1 : ¬ k + 1 < m + 1 := by omega
  have h2 : k ≠ m := Nat.ne_of_gt hmk
  rw [sigDeltaGrid]; simp [h1, h2]

/-- Interior Goursat recurrence written with `k - 1` when `m + 1 < k`. -/
theorem sigDeltaGrid_of_succ_lt (X A B : ℕ → Matrix (Fin d) (Fin R) ℝ) {m k : ℕ}
    (hmk : m + 1 < k) :
    sigDeltaGrid X A B (m + 1) k =
      sigDeltaGrid X A B m k + sigDeltaGrid X A B (m + 1) (k - 1) -
        sigDeltaGrid X A B m (k - 1) + sigDeltaGrid X A B m m * (B m)ᵀ * (A k - A (k - 1)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact sigDeltaGrid_step_lt X A B (by omega)

/-- Partial-sum representation of `sigDeltaGrid X A B n k` for all `n ≤ k` (Appendix A.3):
`W(t_n, t_k) = X_{t_k} + ∑_{m = 0}^{n - 1} W(t_m, t_m) B_{t_m}ᵀ A_{t_k}`. -/
theorem sigDeltaGrid_eq_partial_sum (X A B : ℕ → Matrix (Fin d) (Fin R) ℝ) {n k : ℕ}
    (hnk : n ≤ k) :
    sigDeltaGrid X A B n k =
      X k + ∑ m ∈ Finset.range n, sigDeltaGrid X A B m m * (B m)ᵀ * A k := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnk
    simp
  | succ k ih_k =>
    induction n with
    | zero => simp
    | succ n ih_n =>
      have hnk' : n ≤ k := Nat.le_of_succ_le_succ hnk
      have ihn := ih_n (Nat.le_succ_of_le hnk')
      rcases Nat.lt_or_eq_of_le hnk' with hlt | rfl
      · rw [sigDeltaGrid_step_lt X A B hlt, ihn,
          ih_k (Nat.succ_le_of_lt hlt), ih_k hnk', Finset.sum_range_succ,
          Finset.sum_range_succ, Matrix.mul_sub]
        abel_nf
      · rw [sigDeltaGrid_diag, ihn, Finset.sum_range_succ, add_assoc]

/-- Diagonal entries of `sigDeltaGrid A A B` solve the implicit `discreteW` recurrence
(Theorem 3.5). -/
theorem sigDeltaGrid_diag_eq_discreteW (A B : ℕ → Matrix (Fin d) (Fin R) ℝ) (k : ℕ) :
    sigDeltaGrid A A B k k = discreteW A B k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [sigDeltaGrid_eq_partial_sum A A B le_rfl, discreteW_def]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [ih m (Finset.mem_range.mp hm)]

/-- Diagonal entries of `sigDeltaGrid A_tilde A B` solve the implicit inhomogeneous `discreteU`
recurrence. -/
theorem sigDeltaGrid_diag_eq_discreteU (A A_tilde B : ℕ → Matrix (Fin d) (Fin R) ℝ) (k : ℕ) :
    sigDeltaGrid A_tilde A B k k = discreteU A A_tilde B k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [sigDeltaGrid_eq_partial_sum A_tilde A B le_rfl, discreteU_def]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [ih m (Finset.mem_range.mp hm)]

end GoursatGrid

/-! ### Antidiagonal Dependency Independence -/

section Antidiagonal

variable {d R : ℕ}

/-- Antidiagonal index `i = m + k` of grid cell `(m, k)`. -/
def antidiagIndex (m k : ℕ) : ℕ := m + k

/-- Unfolding lemma for `antidiagIndex`. -/
theorem antidiagIndex_def (m k : ℕ) : antidiagIndex m k = m + k := rfl

/-- Slice of `sigDeltaGrid X A B` along antidiagonal `i = m + k`, indexed by row `m` with column
`k = i - m` in the lower-triangular region `m ≤ i - m` (and `0` elsewhere). -/
def antidiagSlice (X A B : ℕ → Matrix (Fin d) (Fin R) ℝ) (i m : ℕ) :
    Matrix (Fin d) (Fin R) ℝ :=
  if m ≤ i - m then sigDeltaGrid X A B m (i - m) else 0

/-- Unfolding lemma for `antidiagSlice`. -/
theorem antidiagSlice_def (X A B : ℕ → Matrix (Fin d) (Fin R) ℝ) (i m : ℕ) :
    antidiagSlice X A B i m = if m ≤ i - m then sigDeltaGrid X A B m (i - m) else 0 := rfl

/-- On valid lower-triangular indices `m ≤ i - m`, `antidiagSlice` evaluates to `sigDeltaGrid`. -/
@[simp]
theorem antidiagSlice_of_le (X A B : ℕ → Matrix (Fin d) (Fin R) ℝ) {i m : ℕ} (hm : m ≤ i - m) :
    antidiagSlice X A B i m = sigDeltaGrid X A B m (i - m) := by
  simp [antidiagSlice, hm]

/-- Above the diagonal (`i - m < m`), `antidiagSlice` vanishes. -/
@[simp]
theorem antidiagSlice_of_gt (X A B : ℕ → Matrix (Fin d) (Fin R) ℝ) {i m : ℕ} (hm : i - m < m) :
    antidiagSlice X A B i m = 0 := by
  simp [antidiagSlice, not_le.mpr hm]

/-- Intra-antidiagonal dependency independence (Section 3.2): for every `i ≥ 1` and `m ≤ i - m`,
`antidiagSlice X A B i m` is determined exclusively by `X`, `A`, `B`, the two preceding
antidiagonal slices `antidiagSlice X A B (i - 1)` and `antidiagSlice X A B (i - 2)`, and
diagonal entries `sigDeltaGrid X A B r r` with `2 * r ≤ i - 2`, with zero references to any
other entry on antidiagonal `i`. -/
theorem antidiagSlice_eq_of_prev (X A B : ℕ → Matrix (Fin d) (Fin R) ℝ) {i m : ℕ}
    (hi : 1 ≤ i) (hm : m ≤ i - m) :
    antidiagSlice X A B i m =
      match m with
      | 0 => X i
      | m' + 1 =>
        if i = 2 * (m' + 1) then
          antidiagSlice X A B (i - 1) m' +
            sigDeltaGrid X A B m' m' * (B m')ᵀ * A (m' + 1)
        else
          antidiagSlice X A B (i - 1) m' + antidiagSlice X A B (i - 1) (m' + 1) -
            antidiagSlice X A B (i - 2) m' +
            sigDeltaGrid X A B m' m' * (B m')ᵀ * (A (i - (m' + 1)) - A (i - (m' + 1) - 1)) := by
  rw [antidiagSlice_of_le X A B hm]
  cases m with
  | zero => simp
  | succ m' =>
    dsimp only
    split_ifs with heq
    · have hk : i - (m' + 1) = m' + 1 := by omega
      have hprev : m' ≤ (i - 1) - m' := by omega
      have hcol : (i - 1) - m' = m' + 1 := by omega
      rw [hk, sigDeltaGrid_diag, antidiagSlice_of_le X A B hprev, hcol]
    · have hgt : m' + 1 < i - (m' + 1) := by omega
      have hp1 : m' ≤ (i - 1) - m' := by omega
      have hp2 : m' + 1 ≤ (i - 1) - (m' + 1) := by omega
      have hp3 : m' ≤ (i - 2) - m' := by omega
      have hc1 : (i - 1) - m' = i - (m' + 1) := by omega
      have hc2 : (i - 1) - (m' + 1) = i - (m' + 1) - 1 := by omega
      have hc3 : (i - 2) - m' = i - (m' + 1) - 1 := by omega
      rw [sigDeltaGrid_of_succ_lt X A B hgt, antidiagSlice_of_le X A B hp1,
        antidiagSlice_of_le X A B hp2, antidiagSlice_of_le X A B hp3, hc1, hc2, hc3]

end Antidiagonal

/-! ### Rolling-Antidiagonal Chunk Algorithm (`chunk_sigDeltaRule_optim`) -/

section RollingAlgorithm

variable {L d R : ℕ}

/-- Rolling three-buffer state for `chunk_sigDeltaRule_optim` (Figure 2): `prev2` and `prev1`
store the two preceding antidiagonals indexed by row `m : Fin L`, and `diag` accumulates the
diagonal factors `W(t_t, t_t)` for `t : Fin L`. -/
structure SigDeltaRollState (L d R : ℕ) where
  /-- Antidiagonal slice at sweep `i - 2`. -/
  prev2 : Fin L → Matrix (Fin d) (Fin R) ℝ
  /-- Antidiagonal slice at sweep `i - 1`. -/
  prev1 : Fin L → Matrix (Fin d) (Fin R) ℝ
  /-- Accumulated diagonal entries `W(t_t, t_t)` up to sweep `i`. -/
  diag : Fin L → Matrix (Fin d) (Fin R) ℝ

/-- Initial rolling state at sweep `i = 0`, seeding row `0` of `prev1` and `diag` with `X_0`. -/
def sigDeltaRollInit (X : Fin L → Matrix (Fin d) (Fin R) ℝ) : SigDeltaRollState L d R where
  prev2 := fun _ => 0
  prev1 := fun m => if m.1 = 0 then extendSeq X 0 else 0
  diag := fun m => if m.1 = 0 then extendSeq X 0 else 0

/-- Unfolding lemma for `sigDeltaRollInit`. -/
theorem sigDeltaRollInit_def (X : Fin L → Matrix (Fin d) (Fin R) ℝ) :
    sigDeltaRollInit X =
      { prev2 := fun _ => 0
        prev1 := fun m => if m.1 = 0 then extendSeq X 0 else 0
        diag := fun m => if m.1 = 0 then extendSeq X 0 else 0 } := rfl

/-- Single rolling-antidiagonal sweep advancing from antidiagonal `i - 1` to antidiagonal `i`
(`i ≥ 1`), updating all active entries `m ≤ i - m` with `i - m < L` in parallel and recording
diagonal entry `t = i / 2` when `i` is even. -/
def sigDeltaRollStep (X A B : Fin L → Matrix (Fin d) (Fin R) ℝ)
    (st : SigDeltaRollState L d R) (i : ℕ) : SigDeltaRollState L d R :=
  let next : Fin L → Matrix (Fin d) (Fin R) ℝ := fun m =>
    if hact : m.1 ≤ i - m.1 ∧ i - m.1 < L then
      match hm : m.1 with
      | 0 => extendSeq X i
      | m' + 1 =>
        let mPrev : Fin L := ⟨m', by omega⟩
        if i = 2 * (m' + 1) then
          st.prev1 mPrev + st.diag mPrev * (extendSeq B m')ᵀ * extendSeq A (m' + 1)
        else
          let k := i - (m' + 1)
          st.prev1 mPrev + st.prev1 m - st.prev2 mPrev +
            st.diag mPrev * (extendSeq B m')ᵀ * (extendSeq A k - extendSeq A (k - 1))
    else 0
  { prev2 := st.prev1
    prev1 := next
    diag := fun t => if i = 2 * t.1 then next t else st.diag t }

/-- Rolling state after `n` antidiagonal sweeps (`i = 0, 1, …, n`). -/
def sigDeltaRollStateAt (X A B : Fin L → Matrix (Fin d) (Fin R) ℝ) :
    ℕ → SigDeltaRollState L d R
  | 0 => sigDeltaRollInit X
  | n + 1 => sigDeltaRollStep X A B (sigDeltaRollStateAt X A B n) (n + 1)

/-- At `n = 0`, `sigDeltaRollStateAt` equals `sigDeltaRollInit`. -/
@[simp]
theorem sigDeltaRollStateAt_zero (X A B : Fin L → Matrix (Fin d) (Fin R) ℝ) :
    sigDeltaRollStateAt X A B 0 = sigDeltaRollInit X := rfl

/-- Step transition of `sigDeltaRollStateAt` from `n` to `n + 1`. -/
@[simp]
theorem sigDeltaRollStateAt_succ (X A B : Fin L → Matrix (Fin d) (Fin R) ℝ) (n : ℕ) :
    sigDeltaRollStateAt X A B (n + 1) =
      sigDeltaRollStep X A B (sigDeltaRollStateAt X A B n) (n + 1) := rfl

/-- Loop invariant for `sigDeltaRollStateAt`: at sweep `i`, `prev1` matches `sigDeltaGrid` on
active cells `m ≤ i - m ∧ i - m < L`, `prev2` matches antidiagonal `i - 1`, and `diag t` matches
`sigDeltaGrid ... t t` for all `2 * t ≤ i`. -/
theorem sigDeltaRollStateAt_inv (X A B : Fin L → Matrix (Fin d) (Fin R) ℝ) (i : ℕ) :
    (∀ m : Fin L, m.1 ≤ i - m.1 → i - m.1 < L →
      (sigDeltaRollStateAt X A B i).prev1 m =
        sigDeltaGrid (extendSeq X) (extendSeq A) (extendSeq B) m.1 (i - m.1)) ∧
    (∀ m : Fin L, 1 ≤ i → m.1 ≤ (i - 1) - m.1 → (i - 1) - m.1 < L →
      (sigDeltaRollStateAt X A B i).prev2 m =
        sigDeltaGrid (extendSeq X) (extendSeq A) (extendSeq B) m.1 ((i - 1) - m.1)) ∧
    (∀ t : Fin L, 2 * t.1 ≤ i →
      (sigDeltaRollStateAt X A B i).diag t =
        sigDeltaGrid (extendSeq X) (extendSeq A) (extendSeq B) t.1 t.1) := by
  induction i with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro m hm _
      have hm0 : m.1 = 0 := by omega
      simp [sigDeltaRollInit, hm0]
    · intro _ hi; omega
    · intro t ht
      have ht0 : t.1 = 0 := by omega
      simp [sigDeltaRollInit, ht0]
  | succ i ih =>
    rcases ih with ⟨ih1, ih2, ihd⟩
    have hstep1 : ∀ m : Fin L, m.1 ≤ i + 1 - m.1 → i + 1 - m.1 < L →
        (sigDeltaRollStateAt X A B (i + 1)).prev1 m =
          sigDeltaGrid (extendSeq X) (extendSeq A) (extendSeq B) m.1 (i + 1 - m.1) := by
      intro m hm1 hm2
      obtain ⟨mv, hmv⟩ := m
      simp only at hm1 hm2
      simp only [sigDeltaRollStateAt_succ, sigDeltaRollStep, hm1, hm2, and_self, ↓reduceDIte]
      cases mv with
      | zero => simp
      | succ m' =>
        dsimp only
        have hmPrev : m' < L := by omega
        split_ifs with heq
        · have hk : i + 1 - (m' + 1) = m' + 1 := by omega
          have hp1 : m' ≤ i - m' := by omega
          have hp2 : i - m' < L := by omega
          have hc : i - m' = m' + 1 := by omega
          have hd : 2 * m' ≤ i := by omega
          rw [hk, sigDeltaGrid_diag, ih1 ⟨m', hmPrev⟩ hp1 hp2, hc, ihd ⟨m', hmPrev⟩ hd]
        · have hgt : m' + 1 < i + 1 - (m' + 1) := by omega
          have hi1 : 1 ≤ i := by omega
          have hp1 : m' ≤ i - m' := by omega
          have hp2 : i - m' < L := by omega
          have hq1 : m' + 1 ≤ i - (m' + 1) := by omega
          have hq2 : i - (m' + 1) < L := by omega
          have hr1 : m' ≤ i - 1 - m' := by omega
          have hr2 : i - 1 - m' < L := by omega
          have hd : 2 * m' ≤ i := by omega
          have hc1 : i - m' = i + 1 - (m' + 1) := by omega
          have hc2 : i - (m' + 1) = i + 1 - (m' + 1) - 1 := by omega
          have hc3 : i - 1 - m' = i + 1 - (m' + 1) - 1 := by omega
          rw [sigDeltaGrid_of_succ_lt _ _ _ hgt, ih1 ⟨m', hmPrev⟩ hp1 hp2,
            ih1 ⟨m' + 1, hmv⟩ hq1 hq2, ih2 ⟨m', hmPrev⟩ hi1 hr1 hr2,
            ihd ⟨m', hmPrev⟩ hd, hc1, hc2, hc3]
    refine ⟨hstep1, ?_, ?_⟩
    · intro m _ hm1 hm2
      exact ih1 m hm1 hm2
    · intro t ht
      rw [sigDeltaRollStateAt_succ]
      change (if i + 1 = 2 * t.1 then (sigDeltaRollStateAt X A B (i + 1)).prev1 t
        else (sigDeltaRollStateAt X A B i).diag t) =
        sigDeltaGrid (extendSeq X) (extendSeq A) (extendSeq B) t.1 t.1
      split_ifs with heq
      · have h1 : t.1 ≤ i + 1 - t.1 := by omega
        have h2 : i + 1 - t.1 < L := by omega
        have hc : i + 1 - t.1 = t.1 := by omega
        rw [hstep1 t h1 h2, hc]
      · exact ihd t (by omega)

/-- Diagonal factors `W(t_t, t_t)` (`t : Fin L`) produced by running `2 * L - 2` sweeps of the
rolling-antidiagonal solver. -/
def sigDeltaDiagFactors (X A B : Fin L → Matrix (Fin d) (Fin R) ℝ) :
    Fin L → Matrix (Fin d) (Fin R) ℝ :=
  (sigDeltaRollStateAt X A B (2 * L - 2)).diag

/-- Unfolding lemma for `sigDeltaDiagFactors`. -/
theorem sigDeltaDiagFactors_def (X A B : Fin L → Matrix (Fin d) (Fin R) ℝ) :
    sigDeltaDiagFactors X A B = (sigDeltaRollStateAt X A B (2 * L - 2)).diag := rfl

/-- Every entry `t : Fin L` of `sigDeltaDiagFactors X A B` equals the diagonal grid entry
`sigDeltaGrid (extendSeq X) (extendSeq A) (extendSeq B) t.1 t.1`. -/
theorem sigDeltaDiagFactors_eq_grid (X A B : Fin L → Matrix (Fin d) (Fin R) ℝ) (t : Fin L) :
    sigDeltaDiagFactors X A B t =
      sigDeltaGrid (extendSeq X) (extendSeq A) (extendSeq B) t.1 t.1 :=
  (sigDeltaRollStateAt_inv X A B (2 * L - 2)).2.2 t (by omega)

/-- `sigDeltaDiagFactors A A B` computes `discreteW (extendSeq A) (extendSeq B)` on `Fin L`. -/
theorem sigDeltaDiagFactors_W_eq_discreteW (A B : Fin L → Matrix (Fin d) (Fin R) ℝ) (t : Fin L) :
    sigDeltaDiagFactors A A B t = discreteW (extendSeq A) (extendSeq B) t.1 := by
  rw [sigDeltaDiagFactors_eq_grid, sigDeltaGrid_diag_eq_discreteW]

/-- `sigDeltaDiagFactors A_tilde A B` computes `discreteU (extendSeq A) (extendSeq A_tilde)
(extendSeq B)` on `Fin L`. -/
theorem sigDeltaDiagFactors_U_eq_discreteU (A A_tilde B : Fin L → Matrix (Fin d) (Fin R) ℝ)
    (t : Fin L) :
    sigDeltaDiagFactors A_tilde A B t =
      discreteU (extendSeq A) (extendSeq A_tilde) (extendSeq B) t.1 := by
  rw [sigDeltaDiagFactors_eq_grid, sigDeltaGrid_diag_eq_discreteU]

/-- Signature-kernel-inspired rolling-antidiagonal chunk delta-rule algorithm
(`chunk_sigDeltaRule_optim`, Figure 2): computes `W` and `U` along antidiagonals without
explicit matrix inversion and contracts `S_0 + (U + W * S_0ᵀ)ᵀ * B`. -/
def chunkSigDeltaRuleOptim (A A_tilde B : Fin L → Matrix (Fin d) (Fin R) ℝ)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let W := sigDeltaDiagFactors A A B
  let U := sigDeltaDiagFactors A_tilde A B
  S_0 + (toChunkTensor U + toChunkTensor W * S_0ᵀ)ᵀ * toChunkTensor B

/-- Unfolding lemma for `chunkSigDeltaRuleOptim`. -/
theorem chunkSigDeltaRuleOptim_def (A A_tilde B : Fin L → Matrix (Fin d) (Fin R) ℝ)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) :
    chunkSigDeltaRuleOptim A A_tilde B S_0 =
      S_0 + (toChunkTensor (sigDeltaDiagFactors A_tilde A B) +
        toChunkTensor (sigDeltaDiagFactors A A B) * S_0ᵀ)ᵀ * toChunkTensor B := rfl

/-- Equivalence between `chunkSigDeltaRuleOptim` and the `L`-step discrete low-rank delta-rule
recurrence `discreteLowRankState`. -/
theorem chunkSigDeltaRuleOptim_eq_discreteLowRankState
    (A A_tilde B : Fin L → Matrix (Fin d) (Fin R) ℝ) (S_0 : Matrix (Fin d) (Fin d) ℝ) :
    chunkSigDeltaRuleOptim A A_tilde B S_0 =
      discreteLowRankState (extendSeq A) (extendSeq A_tilde) (extendSeq B) S_0 L := by
  have hU : sigDeltaDiagFactors A_tilde A B =
      fun t : Fin L => discreteU (extendSeq A) (extendSeq A_tilde) (extendSeq B) t.1 :=
    funext (sigDeltaDiagFactors_U_eq_discreteU A A_tilde B)
  have hW : sigDeltaDiagFactors A A B =
      fun t : Fin L => discreteW (extendSeq A) (extendSeq B) t.1 :=
    funext (sigDeltaDiagFactors_W_eq_discreteW A B)
  rw [chunkSigDeltaRuleOptim_def, highRankDeltaState_eq_tensor_form, hU, hW]

/-- Equivalence between the rolling-antidiagonal solver `chunkSigDeltaRuleOptim` (Figure 2) and
the forward-substitution tensor-inversion solver `chunkTensorInvDeltaRule` (Figure 1). -/
theorem chunkSigDeltaRuleOptim_eq_chunkTensorInvDeltaRule
    (A A_tilde B : Fin L → Matrix (Fin d) (Fin R) ℝ) (S_0 : Matrix (Fin d) (Fin d) ℝ) :
    chunkSigDeltaRuleOptim A A_tilde B S_0 = chunkTensorInvDeltaRule A A_tilde B S_0 := by
  rw [chunkSigDeltaRuleOptim_eq_discreteLowRankState,
    chunkTensorInvDeltaRule_eq_discreteLowRankState]

/-- On an empty chunk (`L = 0`), `chunkSigDeltaRuleOptim` returns the initial state `S_0`. -/
@[simp]
theorem chunkSigDeltaRuleOptim_zero_length (A A_tilde B : Fin 0 → Matrix (Fin d) (Fin R) ℝ)
    (S_0 : Matrix (Fin d) (Fin d) ℝ) : chunkSigDeltaRuleOptim A A_tilde B S_0 = S_0 := by
  rw [chunkSigDeltaRuleOptim_eq_discreteLowRankState, discreteLowRankState_zero]

end RollingAlgorithm

/-! ### Non-Degenerate Benchmark (`L = 3, R = 2, d = 2`) -/

section Benchmark

/-- Non-zero `L = 3, R = 2, d = 2` driver sequence `A` for the antidiagonal benchmark. -/
def benchSigA : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![1, 0; 0, 0]
  | 1 => !![0, 1; 0, 0]
  | 2 => !![0, 0; 1, 1]

/-- Non-zero `L = 3, R = 2, d = 2` inhomogeneous driver `A_tilde` for the benchmark. -/
def benchSigATilde : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![1, 1; 0, 0]

/-- Non-zero `L = 3, R = 2, d = 2` key sequence `B` for the antidiagonal benchmark. -/
def benchSigB : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![1, 0; 1, 0]
  | 1 => !![0, 1; 0, 1]
  | 2 => !![1, 1; 0, 1]

/-- Non-zero initial state `S_0 ∈ ℝ^{2 × 2}` for the antidiagonal benchmark. -/
def benchSigS0 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 3]

/-- Non-degenerate `L = 3, R = 2, d = 2` benchmark verifying that `chunkSigDeltaRuleOptim`
(running antidiagonal sweeps `i = 0, …, 4`) agrees with the 3-step discrete recurrence
`discreteLowRankState`. -/
theorem benchmarkSigDelta_eq_discreteLowRankState :
    chunkSigDeltaRuleOptim benchSigA benchSigATilde benchSigB benchSigS0 =
      discreteLowRankState (extendSeq benchSigA) (extendSeq benchSigATilde) (extendSeq benchSigB)
        benchSigS0 3 :=
  chunkSigDeltaRuleOptim_eq_discreteLowRankState benchSigA benchSigATilde benchSigB benchSigS0

/-- Explicit numerical evaluation of the `L = 3, R = 2, d = 2` benchmark state after 3 steps,
confirming non-trivial state evolution across all antidiagonal sweeps. -/
theorem benchmarkSigDelta_eval :
    chunkSigDeltaRuleOptim benchSigA benchSigATilde benchSigB benchSigS0 = !![33, 21; 6, 6] := by
  rw [benchmarkSigDelta_eq_discreteLowRankState]
  have hs1 :
      discreteLowRankState (extendSeq benchSigA) (extendSeq benchSigATilde) (extendSeq benchSigB)
        benchSigS0 1 = !![5, 4; 0, 3] := by
    simp only [discreteLowRankState_succ, discreteLowRankState_zero, discreteLowRankStep_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [extendSeq_def, benchSigA, benchSigATilde, benchSigB, benchSigS0,
        Matrix.vecHead, Matrix.vecTail] <;>
      norm_num
  have hs2 :
      discreteLowRankState (extendSeq benchSigA) (extendSeq benchSigATilde) (extendSeq benchSigB)
        benchSigS0 2 = !![11, 10; 0, 3] := by
    rw [discreteLowRankState_succ, hs1, discreteLowRankStep_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [extendSeq_def, benchSigA, benchSigATilde, benchSigB,
        Matrix.vecHead, Matrix.vecTail] <;>
      norm_num
  rw [discreteLowRankState_succ, hs2, discreteLowRankStep_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extendSeq_def, benchSigA, benchSigATilde, benchSigB,
      Matrix.vecHead, Matrix.vecTail] <;>
    norm_num

end Benchmark

end Papers.arxiv_2504_00492
