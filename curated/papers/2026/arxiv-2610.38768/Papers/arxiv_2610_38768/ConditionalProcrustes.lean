module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Karolina Prawda,
   "Structured Pruning of Feedback Delay Networks", arXiv:2610.38768 (v1),
   https://arxiv.org/abs/2610.38768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Analysis.Matrix.SpecialOrthogonalProcrustes
public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2610_38768.StagedOrthogonal

/-!
# Exact Conditional Procrustes Updates and Alternating Sweeps

This module formalizes Section III.B (*Exact Conditional Projection*) and the block-coordinate
sweep dynamics of Algorithm 1 from Facundo Franchino and Karolina Prawda,
*"Structured Pruning of Feedback Delay Networks"* (`arXiv:2610.38768v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `frobeniusNormSq`, `frobeniusNormSq_sub_eq_of_mem_orthogonalGroup`: the squared Frobenius norm
  identity `‖A - S‖_F^2 = 2N - 2 tr(Aᵀ S)` (`\eqref{eq:frob_trace}`) for orthogonal `A, S ∈ O(N)`.
- `stagedPrefixMatrix`, `stagedSuffixMatrix`, `layerEnvMatrix`, `blockEnvMatrix`,
  `trace_transpose_mul_stagedMatrix_eq_sum_block`: the layer environment matrix
  `G_ℓ = P_ℓ M_< Aᵀ M_>` and exact trace decomposition
  `tr(Aᵀ S) = ∑_{k=0}^{Q-1} tr(G_{ℓ k} W_{ℓ k})` (`\eqref{eq:environment}`).
- `exactBlockSign`, `exactBlockUpdate`, `trace_mul_le_exactBlockUpdate`,
  `exactBlockUpdateUnconstrained`, `trace_mul_le_exactBlockUpdate_unconstrained`: Theorem 2
  (*Exact block update*, `\eqref{eq:procrustes}`), globally maximizing `tr(G_{ℓ k} W)` over
  `{W ∈ O(b) : det W = δ}` (`δ ∈ {-1, 1}`) and over all of `O(b)`.
- `pairwiseAtan2Angle`, `trace_mul_givensRotation_le_pairwiseAtan2Angle`,
  `trace_mul_givensRotation_eq_zero_of_degenerate`: Corollary 1 (*Pairwise atan2 update*,
  `\eqref{eq:atan2}`) for `b = 2` Givens rotations `R(θ)`.
- `updateLayerBlocksFixedDet`, `updateLayerBlocksUnconstrained`, `updateLayerBlocksPairwise`,
  `forwardBackwardSweepFixedDet`, `forwardBackwardSweepUnconstrained`,
  `forwardBackwardSweepPairwise`, `tendsto_trace_iterate_forwardBackwardSweep`: layer-wise and
  forward-backward sweep monotonicity and objective convergence (Section III.B & Algorithm 1).

## Source correspondence

- Section III.B, Eq. (6) (`\eqref{eq:frob_trace}`): `frobeniusNormSq`,
  `frobeniusNormSq_of_mem_orthogonalGroup`, `frobeniusNormSq_sub_eq_of_mem_orthogonalGroup`,
  `frobeniusNormSq_sub_le_iff_trace_ge`, `trace_transpose_mul_le_card`.
- Section III.B, Eq. (7) (`\eqref{eq:environment}`): `stagedPrefixMatrix`, `stagedSuffixMatrix`,
  `stagedMatrix_eq_suffix_mul_layer_mul_prefix`, `layerEnvMatrix`, `blockEnvMatrix`,
  `trace_transpose_mul_stagedMatrix_eq_sum_block`.
- Section III.B, Theorem 2 (`\eqref{eq:procrustes}`): `exactBlockSign`, `exactBlockUpdate`,
  `exactBlockUpdate_mem_orthogonalGroup`, `det_exactBlockUpdate`, `trace_mul_le_exactBlockUpdate`,
  `exactBlockUpdateUnconstrained`, `trace_mul_le_exactBlockUpdate_unconstrained`.
- Section III.B, Corollary 1 (`\eqref{eq:atan2}`): `trace_mul_givensRotation_eq`,
  `pairwiseAtan2Angle`, `trace_mul_givensRotation_le_pairwiseAtan2Angle`,
  `trace_mul_givensRotation_eq_zero_of_degenerate`.
- Section III.B & Section IV, Algorithm 1 (`\label{alg:projection}`):
  `trace_transpose_mul_stagedMatrix_le_updateLayerBlocksFixedDet`,
  `trace_transpose_mul_stagedMatrix_le_forwardBackwardSweepFixedDet`,
  `tendsto_trace_iterate_forwardBackwardSweep`.

## Formalization notes: None.
-/

@[expose] public section

namespace Papers.arxiv_2610_38768

open scoped Matrix

/-! ### Frobenius Norm and Trace Objective (`\eqref{eq:frob_trace}`) -/

/-- Entrywise squared Frobenius norm `‖A‖_F^2 = ∑_{i,j} A_{ij}^2`. -/
def frobeniusNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2

/-- Definitional expansion of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq A = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := rfl

/-- Squared Frobenius norm equals `tr(Aᵀ A)`. -/
theorem frobeniusNormSq_eq_trace_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq A = (Aᵀ * A).trace := by
  rw [frobeniusNormSq_def, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.diag_apply, Matrix.mul_apply, sq]

/-- Every real orthogonal matrix `A ∈ O(N)` satisfies `‖A‖_F^2 = N`. -/
theorem frobeniusNormSq_of_mem_orthogonalGroup {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    frobeniusNormSq A = (N : ℝ) := by
  rw [frobeniusNormSq_eq_trace_transpose_mul_self,
    (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hA, Matrix.trace_one, Fintype.card_fin]

/-- **Frobenius-to-trace identity** (`\eqref{eq:frob_trace}`): for orthogonal `A, S ∈ O(N)`,
`‖A - S‖_F^2 = 2N - 2 tr(Aᵀ S)`. -/
theorem frobeniusNormSq_sub_eq_of_mem_orthogonalGroup {N : ℕ}
    {A S : Matrix (Fin N) (Fin N) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hS : S ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    frobeniusNormSq (A - S) = 2 * (N : ℝ) - 2 * (Aᵀ * S).trace := by
  have hAtA : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hA
  have hStS : Sᵀ * S = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hS
  have htr : ((A - S)ᵀ * (A - S)).trace =
      (Aᵀ * A).trace + (Sᵀ * S).trace - 2 * (Aᵀ * S).trace := by
    have hmul : (A - S)ᵀ * (A - S) = Aᵀ * A - Aᵀ * S - Sᵀ * A + Sᵀ * S := by
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      abel
    have hsymm : (Sᵀ * A).trace = (Aᵀ * S).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hsymm]
    ring
  rw [frobeniusNormSq_eq_trace_transpose_mul_self, htr, hAtA, hStS, Matrix.trace_one,
    Fintype.card_fin]
  ring

/-- Minimizing squared Frobenius error `‖A - S‖_F^2` over orthogonal `S ∈ O(N)` is equivalent to
maximizing `tr(Aᵀ S)`. -/
theorem frobeniusNormSq_sub_le_iff_trace_ge {N : ℕ}
    {A S₁ S₂ : Matrix (Fin N) (Fin N) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hS₁ : S₁ ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hS₂ : S₂ ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    frobeniusNormSq (A - S₂) ≤ frobeniusNormSq (A - S₁) ↔
      (Aᵀ * S₁).trace ≤ (Aᵀ * S₂).trace := by
  rw [frobeniusNormSq_sub_eq_of_mem_orthogonalGroup hA hS₂,
    frobeniusNormSq_sub_eq_of_mem_orthogonalGroup hA hS₁]
  constructor <;> intro h <;> linarith

/-- Upper bound `tr(Aᵀ S) ≤ N` for any orthogonal matrices `A, S ∈ O(N)`. -/
theorem trace_transpose_mul_le_card {N : ℕ}
    {A S : Matrix (Fin N) (Fin N) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hS : S ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    (Aᵀ * S).trace ≤ (N : ℝ) := by
  have hnonneg : 0 ≤ frobeniusNormSq (A - S) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [frobeniusNormSq_sub_eq_of_mem_orthogonalGroup hA hS] at hnonneg
  linarith

/-! ### Layer Environment Matrix and Block Trace Decomposition (`\eqref{eq:environment}`) -/

/-- Ordered product `Φ_{m_{r-1}} ⋯ Φ_{m_0}` of stage layers indexed by a list
`ms : List (Fin L)`. -/
def stageListProd {Q b L : ℕ}
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) :
    List (Fin L) → Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ
  | [] => 1
  | m :: ms => stageListProd W π ms * stageLayerMatrix (W m) (π m)

private theorem stageListProd_mem_orthogonalGroup {Q b L : ℕ}
    {W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ}
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b))
    (hW : ∀ ℓ k, W ℓ k ∈ Matrix.orthogonalGroup (Fin b) ℝ) :
    ∀ ms : List (Fin L), stageListProd W π ms ∈ Matrix.orthogonalGroup (Fin (Q * b)) ℝ
  | [] => Submonoid.one_mem _
  | m :: ms =>
      Submonoid.mul_mem _
        (stageListProd_mem_orthogonalGroup π hW ms)
        (stageLayerMatrix_mem_orthogonalGroup (π m) (hW m))

private theorem stageListProd_append {Q b L : ℕ}
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b))
    (ms₁ ms₂ : List (Fin L)) :
    stageListProd W π (ms₁ ++ ms₂) = stageListProd W π ms₂ * stageListProd W π ms₁ := by
  induction ms₁ with
  | nil => simp [stageListProd]
  | cons m ms₁ ih => simp [stageListProd, ih, Matrix.mul_assoc]

private theorem stageListProd_finRange {Q b : ℕ} :
    {L : ℕ} →
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ) →
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) →
    stageListProd W π (List.finRange L) = stagedMatrix W π
  | 0, _, _ => by rw [stagedMatrix_zero]; rfl
  | L + 1, W, π => by
      have hrange : List.finRange (L + 1) =
          (List.finRange L).map Fin.castSucc ++ [Fin.last L] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_finRange, List.length_append, List.length_map,
            List.length_finRange, List.length_singleton] at h1 h2 ⊢
          by_cases hi : i < L
          · rw [List.getElem_append_left (by simp [hi])]
            simp
          · have heq : i = L := by omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            simp only [List.getElem_singleton]
            exact Fin.ext rfl
      have hmap : ∀ ms : List (Fin L),
          stageListProd W π (ms.map Fin.castSucc) =
            stageListProd (fun ℓ ↦ W ℓ.castSucc) (fun ℓ ↦ π ℓ.castSucc) ms := by
        intro ms
        induction ms with
        | nil => rfl
        | cons m ms ih => simp [stageListProd, ih]
      rw [hrange, stageListProd_append, stageListProd, stageListProd, Matrix.one_mul, hmap,
        stageListProd_finRange, stagedMatrix_succ]

/-- Prefix layer product `M_< = Φ_{ℓ-1} ⋯ Φ_0` (empty product yields `1`). -/
def stagedPrefixMatrix {Q b L : ℕ}
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) (ℓ : Fin L) :
    Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ :=
  stageListProd W π ((List.finRange L).take ℓ.1)

/-- Suffix layer product `M_> = Φ_{L-1} ⋯ Φ_{ℓ+1}` (empty product yields `1`). -/
def stagedSuffixMatrix {Q b L : ℕ}
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) (ℓ : Fin L) :
    Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ :=
  stageListProd W π ((List.finRange L).drop (ℓ.1 + 1))

/-- Every prefix layer product `M_<` is orthogonal. -/
theorem stagedPrefixMatrix_mem_orthogonalGroup {Q b L : ℕ}
    {W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ}
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b))
    (hW : ∀ ℓ k, W ℓ k ∈ Matrix.orthogonalGroup (Fin b) ℝ) (ℓ : Fin L) :
    stagedPrefixMatrix W π ℓ ∈ Matrix.orthogonalGroup (Fin (Q * b)) ℝ :=
  stageListProd_mem_orthogonalGroup π hW _

/-- Every suffix layer product `M_>` is orthogonal. -/
theorem stagedSuffixMatrix_mem_orthogonalGroup {Q b L : ℕ}
    {W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ}
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b))
    (hW : ∀ ℓ k, W ℓ k ∈ Matrix.orthogonalGroup (Fin b) ℝ) (ℓ : Fin L) :
    stagedSuffixMatrix W π ℓ ∈ Matrix.orthogonalGroup (Fin (Q * b)) ℝ :=
  stageListProd_mem_orthogonalGroup π hW _

/-- Factoring the staged operator around layer `ℓ`: `S = M_> (B_ℓ P_ℓ) M_<`. -/
theorem stagedMatrix_eq_suffix_mul_layer_mul_prefix {Q b L : ℕ}
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) (ℓ : Fin L) :
    stagedMatrix W π =
      stagedSuffixMatrix W π ℓ * stageLayerMatrix (W ℓ) (π ℓ) * stagedPrefixMatrix W π ℓ := by
  have hlen : ℓ.1 < (List.finRange L).length := by simp
  have hdrop : (List.finRange L).drop ℓ.1 = ℓ :: (List.finRange L).drop (ℓ.1 + 1) := by
    rw [List.drop_eq_getElem_cons hlen]
    simp
  have hsplit : List.finRange L =
      (List.finRange L).take ℓ.1 ++ (ℓ :: (List.finRange L).drop (ℓ.1 + 1)) := by
    rw [← hdrop, List.take_append_drop]
  rw [← stageListProd_finRange, hsplit, stageListProd_append, stageListProd,
    stagedSuffixMatrix, stagedPrefixMatrix, Matrix.mul_assoc]

/-- Layer environment matrix `G_ℓ = P_ℓ M_< Aᵀ M_>` (`\eqref{eq:environment}`). -/
def layerEnvMatrix {Q b L : ℕ}
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) (ℓ : Fin L) :
    Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ :=
  gatherMatrix (π ℓ) * stagedPrefixMatrix W π ℓ * Aᵀ * stagedSuffixMatrix W π ℓ

/-- The `k`-th `b × b` diagonal block `G_{ℓ k}` of the layer environment matrix `G_ℓ`. -/
def blockEnvMatrix {Q b L : ℕ}
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) (ℓ : Fin L) (k : Fin Q) :
    Matrix (Fin b) (Fin b) ℝ :=
  Matrix.of fun r j ↦
    layerEnvMatrix A W π ℓ (blockIndexEquiv Q b (k, r)) (blockIndexEquiv Q b (k, j))

/-- Trace of `G_ℓ B_ℓ` decomposes as the sum of blockwise traces
`∑_{k=0}^{Q-1} tr(G_{ℓ k} W_{ℓ k})`. -/
theorem trace_layerEnvMatrix_mul_blockDiagMatrix {Q b L : ℕ}
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) (ℓ : Fin L) :
    (layerEnvMatrix A W π ℓ * blockDiagMatrix (W ℓ)).trace =
      ∑ k : Fin Q, (blockEnvMatrix A W π ℓ k * W ℓ k).trace := by
  rw [Matrix.trace, ← Equiv.sum_comp (blockIndexEquiv Q b), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, blockEnvMatrix, Matrix.of_apply]
  rw [← Equiv.sum_comp (blockIndexEquiv Q b), Fintype.sum_prod_type, Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockDiagMatrix_apply_block]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [blockDiagMatrix_apply_of_ne (W ℓ) hk', mul_zero]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- **Block trace decomposition** (`\eqref{eq:environment}`): isolating layer `ℓ` yields
`tr(Aᵀ S) = ∑_{k=0}^{Q-1} tr(G_{ℓ k} W_{ℓ k})`. -/
theorem trace_transpose_mul_stagedMatrix_eq_sum_block {Q b L : ℕ}
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) (ℓ : Fin L) :
    (Aᵀ * stagedMatrix W π).trace =
      ∑ k : Fin Q, (blockEnvMatrix A W π ℓ k * W ℓ k).trace := by
  rw [stagedMatrix_eq_suffix_mul_layer_mul_prefix W π ℓ, stageLayerMatrix_def]
  have hcyc :
      (Aᵀ * (stagedSuffixMatrix W π ℓ * (blockDiagMatrix (W ℓ) * gatherMatrix (π ℓ)) *
        stagedPrefixMatrix W π ℓ)).trace =
      (layerEnvMatrix A W π ℓ * blockDiagMatrix (W ℓ)).trace := by
    calc
      (Aᵀ * (stagedSuffixMatrix W π ℓ * (blockDiagMatrix (W ℓ) * gatherMatrix (π ℓ)) *
          stagedPrefixMatrix W π ℓ)).trace
          = ((Aᵀ * stagedSuffixMatrix W π ℓ * blockDiagMatrix (W ℓ)) *
              (gatherMatrix (π ℓ) * stagedPrefixMatrix W π ℓ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((gatherMatrix (π ℓ) * stagedPrefixMatrix W π ℓ) *
              (Aᵀ * stagedSuffixMatrix W π ℓ * blockDiagMatrix (W ℓ))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (layerEnvMatrix A W π ℓ * blockDiagMatrix (W ℓ)).trace := by
            simp only [layerEnvMatrix, Matrix.mul_assoc]
  rw [hcyc, trace_layerEnvMatrix_mul_blockDiagMatrix]

/-! ### Theorem 2: Exact Block Update (`\eqref{eq:procrustes}`) -/

/-- Determinant correction sign `δ * det(V Uᵀ)` in Theorem 2 (`\eqref{eq:procrustes}`). -/
def exactBlockSign {b : ℕ} (D : Matrix.FullSVD b b) (δ : ℝ) : ℝ :=
  δ * (D.V * D.Uᵀ).det

/-- Exact conditional block update `W⋆ = V D_δ Uᵀ` (`\eqref{eq:procrustes}`) from a full SVD
`G = U Σ Vᵀ` and target determinant sign `δ ∈ {-1, 1}`. -/
def exactBlockUpdate {b : ℕ} (D : Matrix.FullSVD b b) (δ : ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  D.V * Matrix.kabschDiag b (exactBlockSign D δ) * D.Uᵀ

/-- Unconstrained exact block update `W⋆ = V Uᵀ` over all of `O(b)`. -/
def exactBlockUpdateUnconstrained {b : ℕ} (D : Matrix.FullSVD b b) : Matrix (Fin b) (Fin b) ℝ :=
  D.V * D.Uᵀ

private lemma transpose_mem_orthogonalGroup_of_mem {b : ℕ} {U : Matrix (Fin b) (Fin b) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin b) ℝ) :
    Uᵀ ∈ Matrix.orthogonalGroup (Fin b) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin b) ℝ).mp hU

/-- For `δ ∈ {-1, 1}`, `exactBlockUpdate D δ` lies in the orthogonal group `O(b)`. -/
theorem exactBlockUpdate_mem_orthogonalGroup {b : ℕ} {D : Matrix.FullSVD b b}
    {G : Matrix (Fin b) (Fin b) ℝ} (hD : D.IsFullSVD G) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    exactBlockUpdate D δ ∈ Matrix.orthogonalGroup (Fin b) ℝ := by
  have hVU : D.V * D.Uᵀ ∈ Matrix.orthogonalGroup (Fin b) ℝ :=
    Submonoid.mul_mem _ hD.2.1 (transpose_mem_orthogonalGroup_of_mem hD.1)
  have hsq : (exactBlockSign D δ) ^ 2 = 1 := by
    rw [exactBlockSign, mul_pow]
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hVU with hdet | hdet <;>
      rcases hδ with rfl | rfl <;> rw [hdet] <;> norm_num
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ hD.2.1 (Matrix.kabschDiag_mem_orthogonalGroup hsq))
    (transpose_mem_orthogonalGroup_of_mem hD.1)

/-- For `1 ≤ b` and `δ ∈ {-1, 1}`, `exactBlockUpdate D δ` has determinant `δ`. -/
theorem det_exactBlockUpdate {b : ℕ} (hb : 1 ≤ b) {D : Matrix.FullSVD b b}
    {G : Matrix (Fin b) (Fin b) ℝ} (hD : D.IsFullSVD G) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    (exactBlockUpdate D δ).det = δ := by
  have hVU : D.V * D.Uᵀ ∈ Matrix.orthogonalGroup (Fin b) ℝ :=
    Submonoid.mul_mem _ hD.2.1 (transpose_mem_orthogonalGroup_of_mem hD.1)
  rw [exactBlockUpdate, Matrix.det_mul, Matrix.det_mul, Matrix.det_kabschDiag hb, exactBlockSign]
  have hmul : D.V.det * (δ * (D.V * D.Uᵀ).det) * D.Uᵀ.det =
      δ * (D.V * D.Uᵀ).det ^ 2 := by
    rw [Matrix.det_mul]; ring
  rw [hmul]
  rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hVU with hdet | hdet <;>
    rcases hδ with rfl | rfl <;> rw [hdet] <;> norm_num

private lemma fullSVD_sigmaMatrix_eq_diagonal {b : ℕ} (D : Matrix.FullSVD b b) :
    D.sigmaMatrix = Matrix.diagonal fun i : Fin b ↦ D.s (Fin.cast (min_self b).symm i) := by
  ext i j
  rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp only [↓reduceDIte, ↓reduceIte]; rfl
  · have hval : i.1 ≠ j.1 := fun hv ↦ h (Fin.ext hv)
    simp [h, hval]

/-- **Theorem 2 (Exact block update, `\eqref{eq:procrustes}`)**: for any full SVD `G = U Σ Vᵀ`,
any fixed determinant sign `δ ∈ {-1, 1}`, and any `W ∈ O(b)` with `det W = δ`,
`tr(G W) ≤ tr(G W⋆)` where `W⋆ = V D_δ Uᵀ`. -/
theorem trace_mul_le_exactBlockUpdate {b : ℕ} {D : Matrix.FullSVD b b}
    {G W : Matrix (Fin b) (Fin b) ℝ} (hD : D.IsFullSVD G)
    (hW : W ∈ Matrix.orthogonalGroup (Fin b) ℝ) {δ : ℝ}
    (hWdet : W.det = δ) :
    (G * W).trace ≤ (G * exactBlockUpdate D δ).trace := by
  have hD' := hD
  rcases hD with ⟨hU, hV, hs, hanti, hG⟩
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin b) ℝ).mp hU
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin b) ℝ).mp hV
  let Q : Matrix (Fin b) (Fin b) ℝ := D.Vᵀ * W * D.U
  let d : Fin b → ℝ := fun i ↦ D.s (Fin.cast (min_self b).symm i)
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin b) ℝ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (transpose_mem_orthogonalGroup_of_mem hV) hW) hU
  have hQ_det : Q.det = exactBlockSign D δ := by
    rw [exactBlockSign]
    simp only [Q, Matrix.det_mul, Matrix.det_transpose, hWdet]
    ring
  have hd_nonneg : ∀ i : Fin b, 0 ≤ d i := fun i ↦ hs _
  have hd_anti : Antitone d := fun i j hij ↦ hanti (show Fin.cast (min_self b).symm i ≤
    Fin.cast (min_self b).symm j from hij)
  have htr_W : (G * W).trace = ∑ i : Fin b, d i * Q i i := by
    rw [hG, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_diagonal D]
    calc
      (D.U * Matrix.diagonal d * D.Vᵀ * W).trace
          = ((D.U * Matrix.diagonal d) * (D.Vᵀ * W)).trace := by simp only [Matrix.mul_assoc]
      _ = ((D.Vᵀ * W) * (D.U * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
      _ = (Q * Matrix.diagonal d).trace := by simp only [Q, Matrix.mul_assoc]
      _ = ∑ i : Fin b, d i * Q i i := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
            refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have htr_star : (G * exactBlockUpdate D δ).trace =
      ∑ i : Fin b, (if (i : ℕ) + 1 = b then exactBlockSign D δ else 1) * d i := by
    rw [hG, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_diagonal D, exactBlockUpdate]
    calc
      (D.U * Matrix.diagonal d * D.Vᵀ *
          (D.V * Matrix.kabschDiag b (exactBlockSign D δ) * D.Uᵀ)).trace
          = (D.U * (Matrix.diagonal d * (D.Vᵀ * D.V) *
              Matrix.kabschDiag b (exactBlockSign D δ)) * D.Uᵀ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (D.Uᵀ * D.U * (Matrix.diagonal d * Matrix.kabschDiag b (exactBlockSign D δ))).trace := by
            rw [hVtV, Matrix.mul_one, Matrix.trace_mul_cycle]
      _ = (Matrix.diagonal d * Matrix.kabschDiag b (exactBlockSign D δ)).trace := by
            rw [hUtU, Matrix.one_mul]
      _ = ∑ i : Fin b, (if (i : ℕ) + 1 = b then exactBlockSign D δ else 1) * d i := by
            rw [Matrix.kabschDiag_def, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
            refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [htr_W, htr_star, ← hQ_det]
  exact Matrix.sum_mul_diag_le_of_antitone_of_mem_orthogonalGroup hd_nonneg hd_anti hQ_orth

/-- When `δ = det(V Uᵀ)`, `exactBlockUpdate D δ` reduces to `V Uᵀ` (`\eqref{eq:procrustes}`). -/
theorem exactBlockUpdate_eq_unconstrained {b : ℕ} {D : Matrix.FullSVD b b}
    {G : Matrix (Fin b) (Fin b) ℝ} (hD : D.IsFullSVD G) :
    exactBlockUpdate D (D.V * D.Uᵀ).det = exactBlockUpdateUnconstrained D := by
  have hVU : D.V * D.Uᵀ ∈ Matrix.orthogonalGroup (Fin b) ℝ :=
    Submonoid.mul_mem _ hD.2.1 (transpose_mem_orthogonalGroup_of_mem hD.1)
  have hsign : exactBlockSign D (D.V * D.Uᵀ).det = 1 := by
    rw [exactBlockSign]
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hVU with hdet | hdet <;>
      rw [hdet] <;> norm_num
  rw [exactBlockUpdate, hsign, Matrix.kabschDiag_one, Matrix.mul_one,
    exactBlockUpdateUnconstrained]

/-- Unconstrained `exactBlockUpdateUnconstrained D = V Uᵀ` lies in `O(b)`. -/
theorem exactBlockUpdateUnconstrained_mem_orthogonalGroup {b : ℕ} {D : Matrix.FullSVD b b}
    {G : Matrix (Fin b) (Fin b) ℝ} (hD : D.IsFullSVD G) :
    exactBlockUpdateUnconstrained D ∈ Matrix.orthogonalGroup (Fin b) ℝ :=
  Submonoid.mul_mem _ hD.2.1 (transpose_mem_orthogonalGroup_of_mem hD.1)

/-- **Theorem 2 (Unconstrained `O(b)` case, `\eqref{eq:procrustes}`)**: when both orientation
components are admitted, `W⋆ = V Uᵀ` globally maximizes `tr(G W)` over all `W ∈ O(b)`. -/
theorem trace_mul_le_exactBlockUpdate_unconstrained {b : ℕ} {D : Matrix.FullSVD b b}
    {G W : Matrix (Fin b) (Fin b) ℝ} (hD : D.IsFullSVD G)
    (hW : W ∈ Matrix.orthogonalGroup (Fin b) ℝ) :
    (G * W).trace ≤ (G * exactBlockUpdateUnconstrained D).trace := by
  rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hW with hdet | hdet
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [Matrix.trace]
    · have hVU : D.V * D.Uᵀ ∈ Matrix.orthogonalGroup (Fin b) ℝ :=
        Submonoid.mul_mem _ hD.2.1 (transpose_mem_orthogonalGroup_of_mem hD.1)
      have hsign : (D.V * D.Uᵀ).det = 1 ∨ (D.V * D.Uᵀ).det = -1 :=
        TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hVU
      rcases hsign with hpos | hneg
      · have hle := trace_mul_le_exactBlockUpdate hD hW hdet
        rwa [← hpos, exactBlockUpdate_eq_unconstrained hD] at hle
      · have hD' := hD
        rcases hD with ⟨hU, hV, hs, hanti, hG⟩
        have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin b) ℝ).mp hU
        have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin b) ℝ).mp hV
        let Q : Matrix (Fin b) (Fin b) ℝ := D.Vᵀ * W * D.U
        let d : Fin b → ℝ := fun i ↦ D.s (Fin.cast (min_self b).symm i)
        have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin b) ℝ :=
          Submonoid.mul_mem _ (Submonoid.mul_mem _ (transpose_mem_orthogonalGroup_of_mem hV) hW) hU
        have htr_W : (G * W).trace = ∑ i : Fin b, d i * Q i i := by
          rw [hG, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_diagonal D]
          calc
            (D.U * Matrix.diagonal d * D.Vᵀ * W).trace
                = ((D.U * Matrix.diagonal d) * (D.Vᵀ * W)).trace := by simp only [Matrix.mul_assoc]
            _ = ((D.Vᵀ * W) * (D.U * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
            _ = (Q * Matrix.diagonal d).trace := by simp only [Q, Matrix.mul_assoc]
            _ = ∑ i : Fin b, d i * Q i i := by
                  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
                  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        have htr_star : (G * exactBlockUpdateUnconstrained D).trace = ∑ i : Fin b, d i := by
          rw [hG, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_diagonal D,
            exactBlockUpdateUnconstrained]
          calc
            (D.U * Matrix.diagonal d * D.Vᵀ * (D.V * D.Uᵀ)).trace
                = (D.U * (Matrix.diagonal d * (D.Vᵀ * D.V)) * D.Uᵀ).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (D.Uᵀ * D.U * Matrix.diagonal d).trace := by
                  rw [hVtV, Matrix.mul_one, Matrix.trace_mul_cycle]
            _ = (Matrix.diagonal d).trace := by rw [hUtU, Matrix.one_mul]
            _ = ∑ i : Fin b, d i := Matrix.trace_diagonal d
        rw [htr_W, htr_star]
        exact Matrix.sum_mul_diag_le_of_mem_orthogonalGroup (fun i ↦ hs _) hQ_orth
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [Matrix.trace]
    · have hVU : D.V * D.Uᵀ ∈ Matrix.orthogonalGroup (Fin b) ℝ :=
        Submonoid.mul_mem _ hD.2.1 (transpose_mem_orthogonalGroup_of_mem hD.1)
      have hsign : (D.V * D.Uᵀ).det = 1 ∨ (D.V * D.Uᵀ).det = -1 :=
        TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hVU
      rcases hsign with hpos | hneg
      · have hD' := hD
        rcases hD with ⟨hU, hV, hs, hanti, hG⟩
        have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin b) ℝ).mp hU
        have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin b) ℝ).mp hV
        let Q : Matrix (Fin b) (Fin b) ℝ := D.Vᵀ * W * D.U
        let d : Fin b → ℝ := fun i ↦ D.s (Fin.cast (min_self b).symm i)
        have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin b) ℝ :=
          Submonoid.mul_mem _ (Submonoid.mul_mem _ (transpose_mem_orthogonalGroup_of_mem hV) hW) hU
        have htr_W : (G * W).trace = ∑ i : Fin b, d i * Q i i := by
          rw [hG, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_diagonal D]
          calc
            (D.U * Matrix.diagonal d * D.Vᵀ * W).trace
                = ((D.U * Matrix.diagonal d) * (D.Vᵀ * W)).trace := by simp only [Matrix.mul_assoc]
            _ = ((D.Vᵀ * W) * (D.U * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
            _ = (Q * Matrix.diagonal d).trace := by simp only [Q, Matrix.mul_assoc]
            _ = ∑ i : Fin b, d i * Q i i := by
                  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
                  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        have htr_star : (G * exactBlockUpdateUnconstrained D).trace = ∑ i : Fin b, d i := by
          rw [hG, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_diagonal D,
            exactBlockUpdateUnconstrained]
          calc
            (D.U * Matrix.diagonal d * D.Vᵀ * (D.V * D.Uᵀ)).trace
                = (D.U * (Matrix.diagonal d * (D.Vᵀ * D.V)) * D.Uᵀ).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (D.Uᵀ * D.U * Matrix.diagonal d).trace := by
                  rw [hVtV, Matrix.mul_one, Matrix.trace_mul_cycle]
            _ = (Matrix.diagonal d).trace := by rw [hUtU, Matrix.one_mul]
            _ = ∑ i : Fin b, d i := Matrix.trace_diagonal d
        rw [htr_W, htr_star]
        exact Matrix.sum_mul_diag_le_of_mem_orthogonalGroup (fun i ↦ hs _) hQ_orth
      · have hle := trace_mul_le_exactBlockUpdate hD hW hdet
        rwa [← hneg, exactBlockUpdate_eq_unconstrained hD] at hle

/-! ### Corollary 1: Pairwise `atan2` Update (`\eqref{eq:atan2}`) -/

/-- Exact trace expansion `tr(G R(θ)) = (G_{00} + G_{11}) cos θ + (G_{01} - G_{10}) sin θ`
for a `2 × 2` matrix `G` and Givens rotation `R(θ)`. -/
theorem trace_mul_givensRotation_eq (G : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    (G * givensRotation θ).trace =
      (G 0 0 + G 1 1) * Real.cos θ + (G 0 1 - G 1 0) * Real.sin θ := by
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
    givensRotation_zero_zero, givensRotation_zero_one, givensRotation_one_zero,
    givensRotation_one_one]
  ring

/-- Optimal pairwise rotation angle `θ⋆ = atan2(G_{01} - G_{10}, G_{00} + G_{11})`
(`\eqref{eq:atan2}`). -/
noncomputable def pairwiseAtan2Angle (G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.arctan2 (G 0 1 - G 1 0) (G 0 0 + G 1 1)

/-- At `θ⋆ = pairwiseAtan2Angle G`, `tr(G R(θ⋆))` equals
`√((G_{00} + G_{11})^2 + (G_{01} - G_{10})^2)`. -/
theorem trace_mul_givensRotation_eq_sqrt (G : Matrix (Fin 2) (Fin 2) ℝ) :
    (G * givensRotation (pairwiseAtan2Angle G)).trace =
      Real.sqrt ((G 0 0 + G 1 1) ^ 2 + (G 0 1 - G 1 0) ^ 2) := by
  set x : ℝ := G 0 0 + G 1 1
  set y : ℝ := G 0 1 - G 1 0
  set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  rw [trace_mul_givensRotation_eq, pairwiseAtan2Angle]
  by_cases hr : r = 0
  · have hxy : x ^ 2 + y ^ 2 = 0 := by
      have hsq : r ^ 2 = 0 := by rw [hr]; norm_num
      rwa [Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))] at hsq
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    dsimp only [x, y] at hx hy
    simp [hx, hy, hr]
  · have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hmul :
        r * (x * Real.cos (Real.arctan2 y x) + y * Real.sin (Real.arctan2 y x)) = r * r := by
      calc
        r * (x * Real.cos (Real.arctan2 y x) + y * Real.sin (Real.arctan2 y x))
            = x * (r * Real.cos (Real.arctan2 y x)) + y * (r * Real.sin (Real.arctan2 y x)) := by
              ring
        _ = x * x + y * y := by
              rw [Real.norm_mul_cos_arctan2 y x, Real.norm_mul_sin_arctan2 y x]
        _ = x ^ 2 + y ^ 2 := by ring
        _ = r * r := by rw [← sq, Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))]
    exact mul_left_cancel₀ hr hmul

/-- **Corollary 1 (Pairwise `atan2` update, `\eqref{eq:atan2}`)**: `θ⋆ = pairwiseAtan2Angle G`
globally maximizes `θ ↦ tr(G R(θ))` over all `θ ∈ ℝ`. -/
theorem trace_mul_givensRotation_le_pairwiseAtan2Angle (G : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    (G * givensRotation θ).trace ≤ (G * givensRotation (pairwiseAtan2Angle G)).trace := by
  set x : ℝ := G 0 0 + G 1 1
  set y : ℝ := G 0 1 - G 1 0
  rw [trace_mul_givensRotation_eq, trace_mul_givensRotation_eq_sqrt]
  have hcs : (x * Real.cos θ + y * Real.sin θ) ^ 2 ≤ x ^ 2 + y ^ 2 := by
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hident :
        (x ^ 2 + y ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
          (x * Real.cos θ + y * Real.sin θ) ^ 2 =
        (x * Real.sin θ - y * Real.cos θ) ^ 2 := by ring
    nlinarith [sq_nonneg (x * Real.sin θ - y * Real.cos θ)]
  exact Real.le_sqrt_of_sq_le hcs

/-- Degenerate case of Corollary 1: if `G_{00} + G_{11} = 0` and `G_{01} - G_{10} = 0`, then
`tr(G R(θ)) = 0` for every angle `θ ∈ ℝ` (every angle is optimal). -/
theorem trace_mul_givensRotation_eq_zero_of_degenerate {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hx : G 0 0 + G 1 1 = 0) (hy : G 0 1 - G 1 0 = 0) (θ : ℝ) :
    (G * givensRotation θ).trace = 0 := by
  rw [trace_mul_givensRotation_eq, hx, hy]
  ring

/-! ### Alternating Layer Updates and Forward-Backward Sweep Convergence (Algorithm 1) -/

/-- Update all `Q` blocks of layer `ℓ` using Theorem 2 with fixed determinant sign `δ ∈ {-1, 1}`. -/
noncomputable def updateLayerBlocksFixedDet {Q b L : ℕ}
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b))
    (ℓ : Fin L) (δ : ℝ) :
    Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ :=
  fun ℓ' k ↦
    if ℓ' = ℓ then
      exactBlockUpdate (Matrix.canonicalFullSVD (blockEnvMatrix A W π ℓ k)) δ
    else
      W ℓ' k

/-- Update all `Q` blocks of layer `ℓ` using Theorem 2 in unconstrained `O(b)`. -/
noncomputable def updateLayerBlocksUnconstrained {Q b L : ℕ}
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b))
    (ℓ : Fin L) :
    Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ :=
  fun ℓ' k ↦
    if ℓ' = ℓ then
      exactBlockUpdateUnconstrained (Matrix.canonicalFullSVD (blockEnvMatrix A W π ℓ k))
    else
      W ℓ' k

/-- Update all `Q` blocks of layer `ℓ` using Corollary 1 (`b = 2` Givens rotations). -/
noncomputable def updateLayerBlocksPairwise {Q L : ℕ}
    (A : Matrix (Fin (Q * 2)) (Fin (Q * 2)) ℝ)
    (W : Fin L → Fin Q → Matrix (Fin 2) (Fin 2) ℝ)
    (π : Fin L → Fin Q × Fin 2 ≃ Fin (Q * 2))
    (ℓ : Fin L) :
    Fin L → Fin Q → Matrix (Fin 2) (Fin 2) ℝ :=
  fun ℓ' k ↦
    if ℓ' = ℓ then
      givensRotation (pairwiseAtan2Angle (blockEnvMatrix A W π ℓ k))
    else
      W ℓ' k

private theorem stageListProd_congr {Q b L : ℕ}
    {W₁ W₂ : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ}
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) :
    ∀ (ms : List (Fin L)), (∀ ℓ ∈ ms, W₁ ℓ = W₂ ℓ) →
      stageListProd W₁ π ms = stageListProd W₂ π ms
  | [], _ => rfl
  | m :: ms, h => by
      simp only [stageListProd]
      rw [h m (List.mem_cons_self ..),
        stageListProd_congr π ms fun ℓ hℓ ↦ h ℓ (List.mem_cons_of_mem _ hℓ)]

private theorem layerEnvMatrix_eq_of_other_layers_eq {Q b L : ℕ}
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    {W₁ W₂ : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ}
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) (ℓ : Fin L)
    (hother : ∀ ℓ' : Fin L, ℓ' ≠ ℓ → W₁ ℓ' = W₂ ℓ') :
    layerEnvMatrix A W₁ π ℓ = layerEnvMatrix A W₂ π ℓ := by
  have hpre : stagedPrefixMatrix W₁ π ℓ = stagedPrefixMatrix W₂ π ℓ := by
    refine stageListProd_congr π _ fun ℓ' hmem ↦ hother ℓ' fun heq ↦ ?_
    subst heq
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    simp only [List.length_take, List.length_finRange, lt_min_iff] at hi
    have hval := congrArg Fin.val hget
    simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast] at hval
    omega
  have hsuf : stagedSuffixMatrix W₁ π ℓ = stagedSuffixMatrix W₂ π ℓ := by
    refine stageListProd_congr π _ fun ℓ' hmem ↦ hother ℓ' fun heq ↦ ?_
    subst heq
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hval := congrArg Fin.val hget
    simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast] at hval
    omega
  simp only [layerEnvMatrix, hpre, hsuf]

private theorem blockEnvMatrix_eq_of_other_layers_eq {Q b L : ℕ}
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    {W₁ W₂ : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ}
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) (ℓ : Fin L) (k : Fin Q)
    (hother : ∀ ℓ' : Fin L, ℓ' ≠ ℓ → W₁ ℓ' = W₂ ℓ') :
    blockEnvMatrix A W₁ π ℓ k = blockEnvMatrix A W₂ π ℓ k := by
  ext r j
  simp only [blockEnvMatrix, Matrix.of_apply,
    layerEnvMatrix_eq_of_other_layers_eq A π ℓ hother]

/-- Updating layer `ℓ` via `updateLayerBlocksFixedDet` preserves blockwise orthogonality and
determinant sign `δ`. -/
theorem updateLayerBlocksFixedDet_mem_orthogonalGroup {Q b L : ℕ} (hb : 1 ≤ b)
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    {W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ}
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) (ℓ : Fin L) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hW : ∀ ℓ' k, W ℓ' k ∈ Matrix.orthogonalGroup (Fin b) ℝ ∧ (W ℓ' k).det = δ) :
    ∀ ℓ' k,
      updateLayerBlocksFixedDet A W π ℓ δ ℓ' k ∈ Matrix.orthogonalGroup (Fin b) ℝ ∧
      (updateLayerBlocksFixedDet A W π ℓ δ ℓ' k).det = δ := by
  intro ℓ' k
  simp only [updateLayerBlocksFixedDet]
  split_ifs with hℓ
  · have hSVD := Matrix.isFullSVD_canonicalFullSVD (blockEnvMatrix A W π ℓ k)
    exact ⟨exactBlockUpdate_mem_orthogonalGroup hSVD hδ, det_exactBlockUpdate hb hSVD hδ⟩
  · exact hW ℓ' k

/-- Single-layer trace monotonicity for `updateLayerBlocksFixedDet` (Section III.B). -/
theorem trace_transpose_mul_stagedMatrix_le_updateLayerBlocksFixedDet {Q b L : ℕ}
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    {W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ}
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) (ℓ : Fin L) {δ : ℝ}
    (hW : ∀ ℓ' k, W ℓ' k ∈ Matrix.orthogonalGroup (Fin b) ℝ ∧ (W ℓ' k).det = δ) :
    (Aᵀ * stagedMatrix W π).trace ≤
      (Aᵀ * stagedMatrix (updateLayerBlocksFixedDet A W π ℓ δ) π).trace := by
  let W' := updateLayerBlocksFixedDet A W π ℓ δ
  have hother : ∀ ℓ' : Fin L, ℓ' ≠ ℓ → W' ℓ' = W ℓ' := fun ℓ' hne ↦ by
    funext k; simp [W', updateLayerBlocksFixedDet, hne]
  rw [trace_transpose_mul_stagedMatrix_eq_sum_block A W π ℓ,
    trace_transpose_mul_stagedMatrix_eq_sum_block A W' π ℓ]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [blockEnvMatrix_eq_of_other_layers_eq A π ℓ k hother]
  have hW'k : W' ℓ k =
      exactBlockUpdate (Matrix.canonicalFullSVD (blockEnvMatrix A W π ℓ k)) δ := by
    simp [W', updateLayerBlocksFixedDet]
  rw [hW'k]
  exact trace_mul_le_exactBlockUpdate
    (Matrix.isFullSVD_canonicalFullSVD (blockEnvMatrix A W π ℓ k))
    (hW ℓ k).1 (hW ℓ k).2

/-- Single-layer trace monotonicity for `updateLayerBlocksUnconstrained` (Section III.B). -/
theorem trace_transpose_mul_stagedMatrix_le_updateLayerBlocksUnconstrained {Q b L : ℕ}
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    {W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ}
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) (ℓ : Fin L)
    (hW : ∀ ℓ' k, W ℓ' k ∈ Matrix.orthogonalGroup (Fin b) ℝ) :
    (Aᵀ * stagedMatrix W π).trace ≤
      (Aᵀ * stagedMatrix (updateLayerBlocksUnconstrained A W π ℓ) π).trace := by
  let W' := updateLayerBlocksUnconstrained A W π ℓ
  have hother : ∀ ℓ' : Fin L, ℓ' ≠ ℓ → W' ℓ' = W ℓ' := fun ℓ' hne ↦ by
    funext k; simp [W', updateLayerBlocksUnconstrained, hne]
  rw [trace_transpose_mul_stagedMatrix_eq_sum_block A W π ℓ,
    trace_transpose_mul_stagedMatrix_eq_sum_block A W' π ℓ]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [blockEnvMatrix_eq_of_other_layers_eq A π ℓ k hother]
  have hW'k : W' ℓ k =
      exactBlockUpdateUnconstrained (Matrix.canonicalFullSVD (blockEnvMatrix A W π ℓ k)) := by
    simp [W', updateLayerBlocksUnconstrained]
  rw [hW'k]
  exact trace_mul_le_exactBlockUpdate_unconstrained
    (Matrix.isFullSVD_canonicalFullSVD (blockEnvMatrix A W π ℓ k)) (hW ℓ k)

/-- Forward-backward sweep over all `L` layers (`0, ..., L - 1, L - 1, ..., 0`, Algorithm 1) with
fixed block determinant sign `δ ∈ {-1, 1}`. -/
noncomputable def forwardBackwardSweepFixedDet {Q b L : ℕ}
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) (δ : ℝ)
    (W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ) :
    Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ :=
  let schedule : List (Fin L) := List.finRange L ++ (List.finRange L).reverse
  schedule.foldl (fun acc ℓ ↦ updateLayerBlocksFixedDet A acc π ℓ δ) W

/-- Forward-backward sweep preserves blockwise orthogonality and determinant sign `δ`. -/
theorem forwardBackwardSweepFixedDet_mem_orthogonalGroup {Q b L : ℕ} (hb : 1 ≤ b)
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    {W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ}
    (hW : ∀ ℓ k, W ℓ k ∈ Matrix.orthogonalGroup (Fin b) ℝ ∧ (W ℓ k).det = δ) :
    ∀ ℓ k,
      forwardBackwardSweepFixedDet A π δ W ℓ k ∈ Matrix.orthogonalGroup (Fin b) ℝ ∧
      (forwardBackwardSweepFixedDet A π δ W ℓ k).det = δ := by
  unfold forwardBackwardSweepFixedDet
  generalize List.finRange L ++ (List.finRange L).reverse = sched
  induction sched generalizing W with
  | nil => exact hW
  | cons ℓ rest ih =>
      simp only [List.foldl_cons]
      exact ih (updateLayerBlocksFixedDet_mem_orthogonalGroup hb A π ℓ hδ hW)

/-- **Forward-backward sweep monotonicity** (Section III.B & Algorithm 1): a complete sweep
never decreases `tr(Aᵀ S)`. -/
theorem trace_transpose_mul_stagedMatrix_le_forwardBackwardSweepFixedDet {Q b L : ℕ} (hb : 1 ≤ b)
    (A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    {W : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ}
    (hW : ∀ ℓ k, W ℓ k ∈ Matrix.orthogonalGroup (Fin b) ℝ ∧ (W ℓ k).det = δ) :
    (Aᵀ * stagedMatrix W π).trace ≤
      (Aᵀ * stagedMatrix (forwardBackwardSweepFixedDet A π δ W) π).trace := by
  unfold forwardBackwardSweepFixedDet
  generalize List.finRange L ++ (List.finRange L).reverse = sched
  induction sched generalizing W with
  | nil => exact le_rfl
  | cons ℓ rest ih =>
      simp only [List.foldl_cons]
      have h1 := trace_transpose_mul_stagedMatrix_le_updateLayerBlocksFixedDet A π ℓ hW
      exact h1.trans (ih (updateLayerBlocksFixedDet_mem_orthogonalGroup hb A π ℓ hδ hW))

/-- **Objective convergence of alternating sweeps** (Section III.B): for any orthogonal target `A`
and initial orthogonal blocks `W₀`, iterating `forwardBackwardSweepFixedDet` produces a monotone
non-decreasing sequence of trace values bounded above by `Q * b`, which converges in `ℝ`. -/
theorem tendsto_trace_iterate_forwardBackwardSweep {Q b L : ℕ} (hb : 1 ≤ b)
    {A : Matrix (Fin (Q * b)) (Fin (Q * b)) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin (Q * b)) ℝ)
    (π : Fin L → Fin Q × Fin b ≃ Fin (Q * b)) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    {W₀ : Fin L → Fin Q → Matrix (Fin b) (Fin b) ℝ}
    (hW₀ : ∀ ℓ k, W₀ ℓ k ∈ Matrix.orthogonalGroup (Fin b) ℝ ∧ (W₀ ℓ k).det = δ) :
    let obj : ℕ → ℝ := fun t ↦
      (Aᵀ * stagedMatrix ((forwardBackwardSweepFixedDet A π δ)^[t] W₀) π).trace
    Monotone obj ∧
      (∀ t, obj t ≤ ((Q * b : ℕ) : ℝ)) ∧
      Filter.Tendsto obj Filter.atTop (nhds (⨆ t, obj t)) := by
  intro obj
  have hiter_orth : ∀ t ℓ k,
      ((forwardBackwardSweepFixedDet A π δ)^[t] W₀) ℓ k ∈ Matrix.orthogonalGroup (Fin b) ℝ ∧
      (((forwardBackwardSweepFixedDet A π δ)^[t] W₀) ℓ k).det = δ := by
    intro t
    induction t with
    | zero => exact hW₀
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact forwardBackwardSweepFixedDet_mem_orthogonalGroup hb A π hδ ih
  have hmono : Monotone obj := by
    refine monotone_nat_of_le_succ fun t ↦ ?_
    dsimp only [obj]
    rw [Function.iterate_succ_apply']
    exact trace_transpose_mul_stagedMatrix_le_forwardBackwardSweepFixedDet hb A π hδ (hiter_orth t)
  have hbdd : ∀ t, obj t ≤ ((Q * b : ℕ) : ℝ) := fun t ↦
    trace_transpose_mul_le_card hA
      (stagedMatrix_mem_orthogonalGroup _ π fun ℓ k ↦ (hiter_orth t ℓ k).1)
  exact ⟨hmono, hbdd, tendsto_atTop_ciSup hmono ⟨((Q * b : ℕ) : ℝ), Set.forall_mem_range.mpr hbdd⟩⟩

end Papers.arxiv_2610_38768
