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

public import Papers.arxiv_2504_00492.LinearAttention
public import Papers.arxiv_2504_00492.LowRankFlow
public import Papers.arxiv_2504_00492.ProductOfExponentials
public import Papers.arxiv_2504_00492.SignatureDelta
public import Papers.arxiv_2504_00492.TensorInversion
import Mathlib.Tactic

/-!
# Complexity Comparison and End-to-End ParallelFlow Unification

This module formalizes the operation-count and memory-footprint bounds from Section 1.2,
Table 1 (`tab:comparison`), Section 3.1, Section 3.2, Figure 1, and Figure 2 of Nicola Muca
Cirone and Cristopher Salvi, *"ParallelFlow: Parallelizing Linear Transformers via Flow
Discretization"* (`arXiv:2504.00492v1`), together with an end-to-end unification theorem linking
the discrete low-rank recurrence, tensor-inversion solver, signature-inspired antidiagonal
solver, and rank-one DeltaNet specialization under standard Lean axioms.

## Main declarations

- `parallelFormFlops`, `recurrentFormFlops`, `recurrentFormFlops_le_parallelFormFlops`:
  Section 1.2 FLOP counts $\mathcal{O}(L^2 d + L d^2)$ vs. $\mathcal{O}(L d^2)$ for parallel and
  recurrent linear attention.
- `chunkAlgorithmMemory`, `tensorInvSeqOps`, `sigDeltaSeqOps`, `tensorInvParSteps`,
  `sigDeltaParSteps`: Table 1 (`tab:comparison`) memory, sequential operation, and parallel
  critical-path bounds for `tensorInv` and `sigDelta`.
- `sigDeltaSeqOps_le_tensorInvSeqOps`, `sigDeltaSeqOps_lt_tensorInvSeqOps`,
  `sigDeltaParSteps_le_tensorInvParSteps`, `sigDeltaParSteps_lt_tensorInvParSteps`: formal
  dominance and strict $L$-factor scaling improvements of `sigDelta` over `tensorInv`.
- `parallelFlow_end_to_end_equivalence`, `parallelFlow_rankOne_deltaNet_unification`, and
  `joint_nondegenerate_witness`: end-to-end consistency and non-vacuity across all discrete and
  algorithmic modules on a concrete $L = 3, R = 2, d = 2$ instance.

## Source correspondence

- Section 1.2 (`Sequential vs parallel form tradeoffs`, lines 133–134): `parallelFormFlops`,
  `recurrentFormFlops`, `recurrentFormFlops_le_parallelFormFlops`.
- Table 1 (`tab:comparison`, lines 178–191), Section 3.1 (line 444), Section 3.2 (line 451),
  Figure 1 (`algorithm_code.tex`, lines 32–34), and Figure 2 (`sig_Delta_code_optimal.tex`,
  lines 32–34): `chunkAlgorithmMemory`, `tensorInvSeqOps`, `sigDeltaSeqOps`,
  `tensorInvParSteps`, `sigDeltaParSteps`, `sigDeltaSeqOps_le_tensorInvSeqOps`,
  `sigDeltaSeqOps_lt_tensorInvSeqOps`, `sigDeltaParSteps_le_tensorInvParSteps`,
  `sigDeltaParSteps_lt_tensorInvParSteps`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_00492

/-! ### Section 1.2: Recurrent vs. Parallel Linear Attention FLOPs -/

section LinearAttentionComplexity

/-- Leading FLOP count `L^2 * d + L * d^2` of the parallel causal-masked linear attention form
`O = ((Q * Kᵀ) ⊙ M) * V` for sequence length `L` and feature dimension `d`. -/
def parallelFormFlops (L d : ℕ) : ℕ :=
  L ^ 2 * d + L * d ^ 2

/-- Unfolding lemma for `parallelFormFlops`. -/
theorem parallelFormFlops_def (L d : ℕ) :
    parallelFormFlops L d = L ^ 2 * d + L * d ^ 2 :=
  rfl

/-- Leading FLOP count `L * d^2` of the sequential recurrent linear attention update
`S_t = S_{t-1} + v_t k_tᵀ` for sequence length `L` and feature dimension `d`. -/
def recurrentFormFlops (L d : ℕ) : ℕ :=
  L * d ^ 2

/-- Unfolding lemma for `recurrentFormFlops`. -/
theorem recurrentFormFlops_def (L d : ℕ) :
    recurrentFormFlops L d = L * d ^ 2 :=
  rfl

/-- The recurrent form requires no more operations than the parallel causal-masked form. -/
theorem recurrentFormFlops_le_parallelFormFlops (L d : ℕ) :
    recurrentFormFlops L d ≤ parallelFormFlops L d :=
  Nat.le_add_left _ _

/-- For positive sequence length `1 ≤ L` and dimension `1 ≤ d`, the parallel causal-masked form
requires strictly more operations than the recurrent form. -/
theorem recurrentFormFlops_lt_parallelFormFlops {L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) :
    recurrentFormFlops L d < parallelFormFlops L d := by
  rw [recurrentFormFlops_def, parallelFormFlops_def]
  have hpos : 0 < L ^ 2 * d := Nat.mul_pos (Nat.pow_pos hL) hd
  omega

end LinearAttentionComplexity

/-! ### Table 1: Intra-Chunk Memory, Sequential, and Parallel Scaling -/

section IntraChunkComplexity

/-- Leading memory footprint `L^2 * R^2 + L * R * d + d^2` shared by `chunk_tensorInv_deltaRule`
and `chunk_sigDeltaRule_optim` for chunk length `L`, rank `R`, and state dimension `d`. -/
def chunkAlgorithmMemory (L R d : ℕ) : ℕ :=
  L ^ 2 * R ^ 2 + L * R * d + d ^ 2

/-- Unfolding lemma for `chunkAlgorithmMemory`. -/
theorem chunkAlgorithmMemory_def (L R d : ℕ) :
    chunkAlgorithmMemory L R d = L ^ 2 * R ^ 2 + L * R * d + d ^ 2 :=
  rfl

/-- Leading sequential operation count `L^2 * R * (d^2 + R * d + L * R^2)` of the forward-
substitution tensor-inversion algorithm `chunk_tensorInv_deltaRule`. -/
def tensorInvSeqOps (L R d : ℕ) : ℕ :=
  L ^ 2 * R * (d ^ 2 + R * d + L * R ^ 2)

/-- Unfolding lemma for `tensorInvSeqOps`. -/
theorem tensorInvSeqOps_def (L R d : ℕ) :
    tensorInvSeqOps L R d = L ^ 2 * R * (d ^ 2 + R * d + L * R ^ 2) :=
  rfl

/-- Leading sequential operation count `L^2 * R * (d^2 + R * d + R)` of the signature-inspired
antidiagonal algorithm `chunk_sigDeltaRule_optim`. -/
def sigDeltaSeqOps (L R d : ℕ) : ℕ :=
  L ^ 2 * R * (d ^ 2 + R * d + R)

/-- Unfolding lemma for `sigDeltaSeqOps`. -/
theorem sigDeltaSeqOps_def (L R d : ℕ) :
    sigDeltaSeqOps L R d = L ^ 2 * R * (d ^ 2 + R * d + R) :=
  rfl

/-- Leading parallel critical-path step count `L^2 * R + d` of `chunk_tensorInv_deltaRule`. -/
def tensorInvParSteps (L R d : ℕ) : ℕ :=
  L ^ 2 * R + d

/-- Unfolding lemma for `tensorInvParSteps`. -/
theorem tensorInvParSteps_def (L R d : ℕ) :
    tensorInvParSteps L R d = L ^ 2 * R + d :=
  rfl

/-- Leading parallel critical-path step count `L * R + d` of `chunk_sigDeltaRule_optim`. -/
def sigDeltaParSteps (L R d : ℕ) : ℕ :=
  L * R + d

/-- Unfolding lemma for `sigDeltaParSteps`. -/
theorem sigDeltaParSteps_def (L R d : ℕ) :
    sigDeltaParSteps L R d = L * R + d :=
  rfl

/-- For any `1 ≤ L`, the sequential operation bound `sigDeltaSeqOps` is at most
`tensorInvSeqOps`. -/
theorem sigDeltaSeqOps_le_tensorInvSeqOps {L : ℕ} (hL : 1 ≤ L) (R d : ℕ) :
    sigDeltaSeqOps L R d ≤ tensorInvSeqOps L R d := by
  rw [sigDeltaSeqOps_def, tensorInvSeqOps_def]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  calc
    R = 1 * R := (Nat.one_mul R).symm
    _ ≤ L * (R * R) := Nat.mul_le_mul hL (Nat.le_mul_self R)
    _ = L * R ^ 2 := by rw [sq]

/-- When `2 ≤ L` and `1 ≤ R`, `sigDeltaSeqOps` is strictly smaller than `tensorInvSeqOps`,
reflecting the elimination of the $\mathcal{O}(L^3 R^3)$ triangular inversion term. -/
theorem sigDeltaSeqOps_lt_tensorInvSeqOps {L R : ℕ} (hL : 2 ≤ L) (hR : 1 ≤ R) (d : ℕ) :
    sigDeltaSeqOps L R d < tensorInvSeqOps L R d := by
  rw [sigDeltaSeqOps_def, tensorInvSeqOps_def]
  have houter : 0 < L ^ 2 * R := Nat.mul_pos (Nat.pow_pos (by omega)) hR
  apply Nat.mul_lt_mul_of_pos_left _ houter
  apply Nat.add_lt_add_left
  have hR2 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR
  calc
    R = 1 * R := (Nat.one_mul R).symm
    _ ≤ 1 * R ^ 2 := Nat.mul_le_mul_left 1 (by rw [sq]; exact Nat.le_mul_self R)
    _ < L * R ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) hR2

/-- Across all `L, R, d`, the parallel step count `sigDeltaParSteps` is at most
`tensorInvParSteps`. -/
theorem sigDeltaParSteps_le_tensorInvParSteps (L R d : ℕ) :
    sigDeltaParSteps L R d ≤ tensorInvParSteps L R d := by
  rw [sigDeltaParSteps_def, tensorInvParSteps_def]
  apply Nat.add_le_add_right
  calc
    L * R ≤ (L * L) * R := Nat.mul_le_mul_right R (Nat.le_mul_self L)
    _ = L ^ 2 * R := by rw [sq]

/-- When `2 ≤ L` and `1 ≤ R`, `sigDeltaParSteps` is strictly smaller than `tensorInvParSteps`,
establishing the order-of-magnitude reduction from $\mathcal{O}(L^2 R + d)$ to
$\mathcal{O}(L R + d)$ in chunk length `L`. -/
theorem sigDeltaParSteps_lt_tensorInvParSteps {L R : ℕ} (hL : 2 ≤ L) (hR : 1 ≤ R) (d : ℕ) :
    sigDeltaParSteps L R d < tensorInvParSteps L R d := by
  rw [sigDeltaParSteps_def, tensorInvParSteps_def]
  apply Nat.add_lt_add_right
  have hL2 : L < L ^ 2 := by
    calc
      L = L * 1 := (Nat.mul_one L).symm
      _ < L * L := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = L ^ 2 := by rw [sq]
  exact Nat.mul_lt_mul_of_pos_right hL2 hR

end IntraChunkComplexity

/-! ### End-to-End Unification and Joint Non-Vacuity Witness -/

section Unification

variable {L d R : ℕ}

/-- **End-to-end equivalence** across all three discrete intra-chunk formulations: the
rolling-antidiagonal solver `chunkSigDeltaRuleOptim`, the forward-substitution tensor-inversion
solver `chunkTensorInvDeltaRule`, and the sequential `L`-step low-rank state recurrence
`discreteLowRankState` compute the exact same `d × d` terminal state matrix. -/
theorem parallelFlow_end_to_end_equivalence
    (A A_tilde B : Fin L → Matrix (Fin d) (Fin R) ℝ) (S_0 : Matrix (Fin d) (Fin d) ℝ) :
    chunkSigDeltaRuleOptim A A_tilde B S_0 =
      discreteLowRankState (extendSeq A) (extendSeq A_tilde) (extendSeq B) S_0 L ∧
    chunkTensorInvDeltaRule A A_tilde B S_0 =
      discreteLowRankState (extendSeq A) (extendSeq A_tilde) (extendSeq B) S_0 L :=
  ⟨chunkSigDeltaRuleOptim_eq_discreteLowRankState A A_tilde B S_0,
    chunkTensorInvDeltaRule_eq_discreteLowRankState A A_tilde B S_0⟩

/-- **Rank-one DeltaNet unification**: on a length-`L` chunk with scalar learning rates `β`,
keys `k`, and values `v`, `chunkSigDeltaRuleOptim` applied to `A_t = β_t k_t`,
`Ã_t = -β_t v_t`, and `B_t = -k_t` reproduces the `L`-step DeltaNet recurrence `deltaNetState`. -/
theorem parallelFlow_rankOne_deltaNet_unification
    (β : Fin L → ℝ) (k v : Fin L → Fin d → ℝ) (S_0 : Matrix (Fin d) (Fin d) ℝ) :
    chunkSigDeltaRuleOptim
      (fun t => rankOneFactor (β t • k t))
      (fun t => rankOneFactor (-β t • v t))
      (fun t => rankOneFactor (-k t))
      S_0 =
      deltaNetState
        (fun n => if hn : n < L then β ⟨n, hn⟩ else 0)
        (fun n => if hn : n < L then k ⟨n, hn⟩ else 0)
        (fun n => if hn : n < L then v ⟨n, hn⟩ else 0)
        S_0 L := by
  rw [chunkSigDeltaRuleOptim_eq_discreteLowRankState,
    deltaNetState_eq_lowRankState]
  have hstep :
      ∀ n : ℕ,
        discreteLowRankState
          (extendSeq fun t : Fin L => rankOneFactor (β t • k t))
          (extendSeq fun t : Fin L => rankOneFactor (-β t • v t))
          (extendSeq fun t : Fin L => rankOneFactor (-k t))
          S_0 n =
        rankOneLowRankState
          (fun t => rankOneFactor ((if hn : t < L then β ⟨t, hn⟩ else 0) •
            (if hn : t < L then k ⟨t, hn⟩ else 0)))
          (fun t => rankOneFactor (-(if hn : t < L then β ⟨t, hn⟩ else 0) •
            (if hn : t < L then v ⟨t, hn⟩ else 0)))
          (fun t => rankOneFactor (-(if hn : t < L then k ⟨t, hn⟩ else 0)))
          S_0 n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [discreteLowRankState_succ, rankOneLowRankState_succ, ih, discreteLowRankStep_def,
        rankOneLowRankStep_def]
      by_cases hn : n < L
      · simp [extendSeq_def, hn]
      · simp only [extendSeq_def, hn, ↓reduceDIte, rankOneFactor_def]
        ext i j; simp [Matrix.mul_apply]
  exact hstep L

/-- **Joint intended-domain consistency witness (`L = 3, R = 2, d = 2`)**: on a genuine
higher-rank (`R = 2`), multi-step (`L = 3`), non-symmetric initial-state (`S_0 = !![2, 1; 0, 3]`)
instance, `chunkSigDeltaRuleOptim`, `chunkTensorInvDeltaRule`, and `discreteLowRankState` all
evaluate to `!![33, 21; 6, 6]`, while `sigDelta` achieves strictly fewer sequential operations
(`144 < 252`) and strictly fewer parallel critical-path steps (`8 < 20`) than `tensorInv`. -/
theorem joint_nondegenerate_witness :
    chunkSigDeltaRuleOptim benchSigA benchSigATilde benchSigB benchSigS0 = !![33, 21; 6, 6] ∧
    chunkTensorInvDeltaRule benchSigA benchSigATilde benchSigB benchSigS0 = !![33, 21; 6, 6] ∧
    discreteLowRankState (extendSeq benchSigA) (extendSeq benchSigATilde) (extendSeq benchSigB)
      benchSigS0 3 = !![33, 21; 6, 6] ∧
    sigDeltaSeqOps 3 2 2 < tensorInvSeqOps 3 2 2 ∧
    sigDeltaParSteps 3 2 2 < tensorInvParSteps 3 2 2 := by
  refine ⟨benchmarkSigDelta_eval, ?_, ?_, ?_, ?_⟩
  · rw [← chunkSigDeltaRuleOptim_eq_chunkTensorInvDeltaRule]
    exact benchmarkSigDelta_eval
  · rw [← benchmarkSigDelta_eq_discreteLowRankState]
    exact benchmarkSigDelta_eval
  · exact sigDeltaSeqOps_lt_tensorInvSeqOps (by omega) (by omega) 2
  · exact sigDeltaParSteps_lt_tensorInvParSteps (by omega) (by omega) 2

end Unification

end Papers.arxiv_2504_00492
