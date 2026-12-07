module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Fang Li, Mary Wootters, "Improved
   Bounds on Access-Redundancy Tradeoffs in Quantized Linear Computations", arXiv:2508.00183
   (v1), https://arxiv.org/abs/2508.00183. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_00183.BlockLowerBound

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field

/-!
# Approximate Recovery Protocols, Covering-Code Schemes, and Block Discarding

This module formalizes the constructive and block-discarding results of Section IV (`v2/approx.tex`)
of Ching-Fang Li and Mary Wootters, *Improved Bounds on Access-Redundancy Tradeoffs in Quantized
Linear Computations* (`arXiv:2508.00183v1`), building on `ApproxProtocol` and `l2SqNorm` in
`Papers.arxiv_2508_00183.Defs`:

1. **Euclidean space link, access clamping, and Kronecker block replication**:
   - Identification of `l2SqNorm` with `EuclideanSpace ℝ (Fin k)` (`l2SqNorm_eq_norm_sq`), query
     clamping (`ApproxProtocol.monoAccess_min_len`), and $m$-fold Kronecker block replication
     (`ApproxProtocol.blockReplicate`, `ApproxProtocol.isApproxFeasiblePair_of_approxProtocol`,
     Section IV.A.3).
2. **Repaired Proposition 1: covering-code constructions (Section IV.A.1)**:
   - Systematic (`systematicApproxCoveringProtocol`, `isPmOneApproxFeasiblePair_systematicCovering`,
     `isPmOneApproxFeasiblePair_systematicCovering_signCoveringRadius`) and non-systematic
     (`nonSystematicApproxCoveringProtocol`, `isPmOneApproxFeasiblePair_nonSystematicCovering`,
     `isPmOneApproxFeasiblePair_nonSystematicCovering_signCoveringRadius`) approximate
     covering-code protocols, with the missing hypotheses $r + b \le k_0$ and $2r \le k_0$
     restored for arbitrary (not necessarily complement-closed) covering codes.
3. **Proposition 2: discarding blocks for general block protocols (Section IV.A.2)**:
   - Block-discarding protocol for arbitrary `BlockProtocol k₀ n₀ ℓ₀ m`
     (`discardBlocksBlockApproxProtocol`) and `PmOneProtocol k₀ n₀ ℓ₀`
     (`discardBlocksApproxProtocol`), proving Proposition 2 in full generality
     (`isPmOneApproxFeasiblePair_discardBlocks_of_blockFamily`,
     `isPmOneApproxFeasiblePair_discardBlocks`,
     `isPmOneApproxFeasiblePair_discardBlocks_of_family`).
4. **Section IV.B: exceeding the exact lower bound at $\varepsilon = 0.1$**:
   - Witness $(6 / 5, 3 / 10)$ (`isPmOneApproxFeasiblePair_one_tenth_six_fifths_three_tenths`,
     `qaryEntropyBase_two_six_fifths_three_tenths_lt`,
     `not_isPmOneFeasiblePair_six_fifths_three_tenths`).

## Main declarations

- `Papers.arxiv_2508_00183.l2SqNorm_eq_norm_sq`,
  `Papers.arxiv_2508_00183.ApproxProtocol.monoAccess_min_len`,
  `Papers.arxiv_2508_00183.ApproxProtocol.blockReplicate`,
  `Papers.arxiv_2508_00183.ApproxProtocol.isApproxFeasiblePair_of_approxProtocol`
- `Papers.arxiv_2508_00183.systematicApproxCoveringProtocol`,
  `Papers.arxiv_2508_00183.nonSystematicApproxCoveringProtocol`,
  `Papers.arxiv_2508_00183.isPmOneApproxFeasiblePair_systematicCovering`,
  `Papers.arxiv_2508_00183.isPmOneApproxFeasiblePair_nonSystematicCovering`,
  `Papers.arxiv_2508_00183.isPmOneApproxFeasiblePair_systematicCovering_signCoveringRadius`,
  `Papers.arxiv_2508_00183.isPmOneApproxFeasiblePair_nonSystematicCovering_signCoveringRadius`
- `Papers.arxiv_2508_00183.discardBlocksBlockApproxProtocol`,
  `Papers.arxiv_2508_00183.discardBlocksApproxProtocol`,
  `Papers.arxiv_2508_00183.isPmOneApproxFeasiblePair_discardBlocks_of_blockFamily`,
  `Papers.arxiv_2508_00183.isPmOneApproxFeasiblePair_discardBlocks`,
  `Papers.arxiv_2508_00183.isPmOneApproxFeasiblePair_discardBlocks_of_family`
- `Papers.arxiv_2508_00183.isPmOneApproxFeasiblePair_one_tenth_six_fifths_three_tenths`,
  `Papers.arxiv_2508_00183.qaryEntropyBase_two_six_fifths_three_tenths_lt`,
  `Papers.arxiv_2508_00183.not_isPmOneFeasiblePair_six_fifths_three_tenths`

## Source correspondence

- `v2/approx.tex`:
  - Lines 14–27 (Proposition 1): repaired systematic and non-systematic covering-code protocols.
  - Lines 31–36 (Proposition 2): `discardBlocksBlockApproxProtocol`,
    `isPmOneApproxFeasiblePair_discardBlocks_of_blockFamily`.
  - Lines 40–41 (Section IV.A.3): `ApproxProtocol.blockReplicate`,
    `ApproxProtocol.isApproxFeasiblePair_of_approxProtocol`.
  - Lines 44–45 (Section IV.B): `not_isPmOneFeasiblePair_six_fifths_three_tenths`.

## Formalization Notes

Proposition 1 (`v2/approx.tex:14-17`) omits `r + b ≤ k₀` (Part 1) and `2 * r ≤ k₀` (Part 2) for
covering codes not closed under complement; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_00183

open Filter Finset Function Matrix Set
open scoped Kronecker Matrix Topology

/-! ### 1. Euclidean space norm link, access clamping, and block replication -/

/-- `l2SqNorm v` equals the squared norm in `EuclideanSpace ℝ (Fin k)`. -/
theorem l2SqNorm_eq_norm_sq {k : ℕ} (v : Fin k → ℝ) :
    l2SqNorm v = ‖(WithLp.equiv 2 (Fin k → ℝ)).symm v‖ ^ 2 := by
  rw [l2SqNorm_def, EuclideanSpace.real_norm_sq_eq]
  rfl

namespace ApproxProtocol

variable {A : Finset ℝ} {ε : ℝ} {k n ℓ k₀ n₀ ℓ₀ : ℕ}

/-- Any `ApproxProtocol A ε k n ℓ` also satisfies the clamped query budget `min ℓ n`. -/
def monoAccess_min_len (P : ApproxProtocol A ε k n ℓ) : ApproxProtocol A ε k n (min ℓ n) where
  encodingMatrix := P.encodingMatrix
  decodingMatrix := P.decodingMatrix
  col_l2SqNorm_sub_le := P.col_l2SqNorm_sub_le
  col_hammingNorm_le w :=
    le_min (P.col_hammingNorm_le w) ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))

/-- The $m$-fold Kronecker block encoding matrix
$\mathbf{D} = \mathbf{I}_m \otimes \mathbf{M} \in \mathbb{R}^{(m k_0) \times (m n_0)}$. -/
def blockEncodingMatrix (P₀ : ApproxProtocol A ε k₀ n₀ ℓ₀) (m : ℕ) :
    Matrix (Fin (m * k₀)) (Fin (m * n₀)) ℝ :=
  ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ P₀.encodingMatrix).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm

theorem blockEncodingMatrix_def (P₀ : ApproxProtocol A ε k₀ n₀ ℓ₀) (m : ℕ) :
    P₀.blockEncodingMatrix m =
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ P₀.encodingMatrix).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by rfl

@[simp, grind =]
theorem blockEncodingMatrix_apply (P₀ : ApproxProtocol A ε k₀ n₀ ℓ₀) (m : ℕ)
    (i : Fin (m * k₀)) (j : Fin (m * n₀)) :
    P₀.blockEncodingMatrix m i j =
      if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
        P₀.encodingMatrix (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      else 0 := by
  simp [blockEncodingMatrix, kroneckerMap_apply, Matrix.one_apply]

/-- The $m$-fold block decoding matrix
$\mathbf{A} \in \mathbb{R}^{(m n_0) \times \lvert\mathcal{A}\rvert^{m k_0}}$. -/
def blockDecodingMatrix (P₀ : ApproxProtocol A ε k₀ n₀ ℓ₀) (m : ℕ) :
    Matrix (Fin (m * n₀)) (Fin (m * k₀) → A) ℝ :=
  Matrix.of fun j w ↦
    P₀.decodingMatrix (finProdFinEquiv.symm j).2
      (Protocol.blockWord m k₀ w (finProdFinEquiv.symm j).1)

theorem blockDecodingMatrix_def (P₀ : ApproxProtocol A ε k₀ n₀ ℓ₀) (m : ℕ) :
    P₀.blockDecodingMatrix m =
      Matrix.of fun j w ↦
        P₀.decodingMatrix (finProdFinEquiv.symm j).2
          (Protocol.blockWord m k₀ w (finProdFinEquiv.symm j).1) := by rfl

@[simp, grind =]
theorem blockDecodingMatrix_apply (P₀ : ApproxProtocol A ε k₀ n₀ ℓ₀) (m : ℕ)
    (j : Fin (m * n₀)) (w : Fin (m * k₀) → A) :
    P₀.blockDecodingMatrix m j w =
      P₀.decodingMatrix (finProdFinEquiv.symm j).2
        (Protocol.blockWord m k₀ w (finProdFinEquiv.symm j).1) := by rfl

private lemma hammingNorm_comp_finProdFinEquiv {m n₀ : ℕ} (f : Fin m → Fin n₀ → ℝ) :
    hammingNorm (fun j : Fin (m * n₀) ↦ f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) =
      ∑ b : Fin m, hammingNorm (f b) := by
  have h := Equiv.hammingNorm_comp finProdFinEquiv
    (fun j : Fin (m * n₀) ↦ f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
  rw [← h]
  have hcomp : ((fun j : Fin (m * n₀) ↦ f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) ∘
      ⇑finProdFinEquiv) = fun p : Fin m × Fin n₀ ↦ f p.1 p.2 := by
    ext p; dsimp only [Function.comp_apply]; rw [Equiv.symm_apply_apply]
  rw [hcomp]; simp only [hammingNorm, Finset.card_filter]; rw [Fintype.sum_prod_type]

/-- Given a single approximate block protocol `P₀ : ApproxProtocol A ε k₀ n₀ ℓ₀`, its $m$-fold
block replication $\mathbf{D} = \mathbf{I}_m \otimes \mathbf{M}$ forms an $\varepsilon$-approximate
protocol with parameters $(m k_0, m n_0, m \ell_0)$ (`v2/approx.tex` lines 20 and 41). -/
def blockReplicate (P₀ : ApproxProtocol A ε k₀ n₀ ℓ₀) (m : ℕ) :
    ApproxProtocol A ε (m * k₀) (m * n₀) (m * ℓ₀) where
  encodingMatrix := P₀.blockEncodingMatrix m
  decodingMatrix := P₀.blockDecodingMatrix m
  col_l2SqNorm_sub_le w := by
    have hmul : ∀ i : Fin (m * k₀),
        (P₀.blockEncodingMatrix m * P₀.blockDecodingMatrix m) i w =
          (P₀.encodingMatrix * P₀.decodingMatrix) (finProdFinEquiv.symm i).2
            (Protocol.blockWord m k₀ w (finProdFinEquiv.symm i).1) := by
      intro i
      simp only [Matrix.mul_apply, blockEncodingMatrix_apply, blockDecodingMatrix_apply]
      rw [← finProdFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      have hinner : ∀ b : Fin m,
          (∑ j₀ : Fin n₀,
            (if (finProdFinEquiv.symm i).1 = b then
              P₀.encodingMatrix (finProdFinEquiv.symm i).2 j₀ else 0) *
              P₀.decodingMatrix j₀ (Protocol.blockWord m k₀ w b)) =
          if (finProdFinEquiv.symm i).1 = b then
            ∑ j₀ : Fin n₀,
              P₀.encodingMatrix (finProdFinEquiv.symm i).2 j₀ *
                P₀.decodingMatrix j₀ (Protocol.blockWord m k₀ w b)
          else 0 := fun b ↦ by
        split_ifs with hb
        · rfl
        · simp
      simp_rw [hinner]; simp
    simp only [l2SqNorm_def, hmul]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply]
    calc ∑ b : Fin m, ∑ i₀ : Fin k₀,
          (targetMatrix A (m * k₀) (finProdFinEquiv (b, i₀)) w -
            (P₀.encodingMatrix * P₀.decodingMatrix) i₀ (Protocol.blockWord m k₀ w b)) ^ 2
        = ∑ b : Fin m,
            l2SqNorm (fun i₀ : Fin k₀ ↦
              targetMatrix A k₀ i₀ (Protocol.blockWord m k₀ w b) -
                (P₀.encodingMatrix * P₀.decodingMatrix) i₀ (Protocol.blockWord m k₀ w b)) := by
          simp only [l2SqNorm_def, targetMatrix_apply, Protocol.blockWord_apply]
      _ ≤ ∑ _b : Fin m, ε * (k₀ : ℝ) :=
          Finset.sum_le_sum fun b _ ↦ P₀.col_l2SqNorm_sub_le (Protocol.blockWord m k₀ w b)
      _ = ε * ((m * k₀ : ℕ) : ℝ) := by simp [Nat.cast_mul, mul_left_comm]
  col_hammingNorm_le w := by
    dsimp [blockDecodingMatrix]
    rw [hammingNorm_comp_finProdFinEquiv
      (fun b j₀ ↦ P₀.decodingMatrix j₀ (Protocol.blockWord m k₀ w b))]
    calc ∑ b : Fin m, hammingNorm (fun j₀ ↦ P₀.decodingMatrix j₀ (Protocol.blockWord m k₀ w b))
        ≤ ∑ _b : Fin m, ℓ₀ := Finset.sum_le_sum fun b _ ↦ P₀.col_hammingNorm_le _
      _ = m * ℓ₀ := by simp

@[simp]
theorem blockReplicate_encodingMatrix (P₀ : ApproxProtocol A ε k₀ n₀ ℓ₀) (m : ℕ) :
    (P₀.blockReplicate m).encodingMatrix = P₀.blockEncodingMatrix m := by rfl

@[simp]
theorem blockReplicate_decodingMatrix (P₀ : ApproxProtocol A ε k₀ n₀ ℓ₀) (m : ℕ) :
    (P₀.blockReplicate m).decodingMatrix = P₀.blockDecodingMatrix m := by rfl

/-- Any single $\varepsilon$-approximate block protocol with parameters $(k_0, n_0, \ell_0)$ and
$k_0 \ge 1$ generates an infinite family of block protocols showing that
$(n_0 / k_0, \ell_0 / k_0)$ is $\varepsilon$-approximately $\mathcal{A}$-feasible
(`v2/approx.tex` lines 20 and 41). -/
theorem isApproxFeasiblePair_of_approxProtocol (P₀ : ApproxProtocol A ε k₀ n₀ ℓ₀)
    (hk₀ : 1 ≤ k₀) :
    IsApproxFeasiblePair A ε ((n₀ : ℝ) / (k₀ : ℝ), (ℓ₀ : ℝ) / (k₀ : ℝ)) := by
  rw [isApproxFeasiblePair_def]
  refine ⟨fun m ↦ (m + 1) * k₀, fun m ↦ (m + 1) * n₀, fun m ↦ (m + 1) * ℓ₀,
    fun a b hab ↦ Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hab) hk₀,
    fun m ↦ ⟨P₀.blockReplicate (m + 1)⟩, ?_⟩
  refine tendsto_const_nhds.congr fun m ↦ ?_
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  ext <;> { dsimp; rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hm] }

end ApproxProtocol

/-! ### 2. Repaired Proposition 1: covering-code constructions (Section IV.A.1) -/

/-- Given `IsSignCoveringCode C r` and `IsAntipodalSelector C C_hat`, for every
$\mathbf{w} \in \{\pm 1\}^{k_0}$ there exists $\mathbf{c}_0 \in \hat{\mathcal{C}}$ and a sign
choice whose Hamming distance to $\mathbf{w}$ is at most $\min(r, k_0 / 2)$. -/
theorem exists_mem_antipodalSelector_hammingDist_le_min {k₀ r : ℕ}
    {C C_hat : Finset (Fin k₀ → pmOneAlphabet)} (hCov : IsSignCoveringCode C r)
    (hA : IsAntipodalSelector C C_hat) (w : Fin k₀ → pmOneAlphabet) :
    ∃ c₀ ∈ C_hat,
      hammingDist w c₀ ≤ min r (k₀ / 2) ∨ hammingDist w (negSignVec c₀) ≤ min r (k₀ / 2) := by
  rcases chooseSignedCodeword hCov hA w with ⟨⟨c₀, sgn⟩, hsel⟩
  dsimp only at hsel
  have hsum := hammingDist_add_hammingDist_negSignVec w c₀.1
  refine ⟨c₀.1, c₀.2, ?_⟩
  rcases hsel with ⟨_, hd⟩ | ⟨_, hd⟩
  · by_cases hle : hammingDist w c₀.1 ≤ k₀ / 2
    · exact Or.inl (le_min hd hle)
    · exact Or.inr (le_min (by omega) (by omega))
  · by_cases hle : hammingDist w (negSignVec c₀.1) ≤ k₀ / 2
    · exact Or.inr (le_min hd hle)
    · exact Or.inl (le_min (by omega) (by omega))

private lemma weighted_residual_sq_bound {K B T : ℝ} (hKB : 0 < K + B) (hT : 0 ≤ T)
    (hBK : B ≤ K) :
    (B - T) * (1 + (K - B) / (K + B)) ^ 2 + (K + T) * (1 - (K - B) / (K + B)) ^ 2 ≤
      4 * B * K / (K + B) := by
  have hne : K + B ≠ 0 := hKB.ne'
  have hEq :
      (B - T) * (1 + (K - B) / (K + B)) ^ 2 + (K + T) * (1 - (K - B) / (K + B)) ^ 2 =
        (4 * B * K - 4 * T * (K - B)) / (K + B) := by
    field_simp [hne]; ring
  rw [hEq]
  exact div_le_div_of_nonneg_right (by nlinarith) hKB.le

section ApproxCoveringConstructions

variable {k₀ r : ℕ} {C C_hat : Finset (Fin k₀ → pmOneAlphabet)}

/-- The signed codeword $\bar{\mathbf{c}} = s \mathbf{c}_0 \in \{\pm 1\}^{k_0}$ chosen for
$\mathbf{w} \in \{\pm 1\}^{k_0}$ by `chooseSignedCodeword`. -/
noncomputable def signedTargetVec (hCov : IsSignCoveringCode C r)
    (hA : IsAntipodalSelector C C_hat) (w : Fin k₀ → pmOneAlphabet) : Fin k₀ → pmOneAlphabet :=
  let sel := chooseSignedCodeword hCov hA w
  if sel.1.2 = 1 then sel.1.1.1 else negSignVec sel.1.1.1

theorem signedTargetVec_def (hCov : IsSignCoveringCode C r)
    (hA : IsAntipodalSelector C C_hat) (w : Fin k₀ → pmOneAlphabet) :
    signedTargetVec hCov hA w =
      let sel := chooseSignedCodeword hCov hA w
      if sel.1.2 = 1 then sel.1.1.1 else negSignVec sel.1.1.1 := by rfl

/-- The set of coordinates where $\mathbf{w}$ and `signedTargetVec hCov hA w` differ. -/
noncomputable def signedDiffFinset (hCov : IsSignCoveringCode C r)
    (hA : IsAntipodalSelector C C_hat) (w : Fin k₀ → pmOneAlphabet) : Finset (Fin k₀) :=
  Finset.univ.filter fun i : Fin k₀ ↦ w i ≠ signedTargetVec hCov hA w i

theorem signedDiffFinset_def (hCov : IsSignCoveringCode C r)
    (hA : IsAntipodalSelector C C_hat) (w : Fin k₀ → pmOneAlphabet) :
    signedDiffFinset hCov hA w =
      Finset.univ.filter fun i : Fin k₀ ↦ w i ≠ signedTargetVec hCov hA w i := by rfl

/-- Every sign vector $\mathbf{w}$ differs from its chosen signed codeword in at most $r$
coordinates. -/
theorem card_signedDiffFinset_le (hCov : IsSignCoveringCode C r)
    (hA : IsAntipodalSelector C C_hat) (w : Fin k₀ → pmOneAlphabet) :
    (signedDiffFinset hCov hA w).card ≤ r := by
  let sel := chooseSignedCodeword hCov hA w
  rcases sel.2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · simpa [signedDiffFinset, signedTargetVec, sel, hs, hammingDist] using hd
  · have hne : sel.1.2 ≠ 1 := by linarith
    simpa [signedDiffFinset, signedTargetVec, sel, hne, hammingDist] using hd

private lemma sgn_mul_coe_codeword_eq_signedTargetVec (hCov : IsSignCoveringCode C r)
    (hA : IsAntipodalSelector C C_hat) (w : Fin k₀ → pmOneAlphabet) (i : Fin k₀) :
    (chooseSignedCodeword hCov hA w).1.2 *
        (((chooseSignedCodeword hCov hA w).1.1.1 i : pmOneAlphabet) : ℝ) =
      (signedTargetVec hCov hA w i : ℝ) := by
  let sel := chooseSignedCodeword hCov hA w
  rcases sel.2 with ⟨hs, _⟩ | ⟨hs, _⟩
  · simp [signedTargetVec, sel, hs]
  · have hne : sel.1.2 ≠ 1 := by linarith
    have hneg := coe_negSignVec_apply sel.1.1.1 i
    change sel.1.2 * (sel.1.1.1 i : ℝ) =
      ((if sel.1.2 = 1 then sel.1.1.1 else negSignVec sel.1.1.1) i : ℝ)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), hs, hneg]
    ring

private lemma l2SqNorm_sub_signedTargetVec_subset {I : Finset (Fin k₀)} {α : ℝ}
    (hCov : IsSignCoveringCode C r) (hA : IsAntipodalSelector C C_hat)
    (w : Fin k₀ → pmOneAlphabet) (hIsub : I ⊆ signedDiffFinset hCov hA w) :
    l2SqNorm (fun i ↦ targetMatrix pmOneAlphabet k₀ i w -
        if i ∈ I then (w i : ℝ) else α * (signedTargetVec hCov hA w i : ℝ)) =
      ((signedDiffFinset hCov hA w \ I).card : ℝ) * (1 + α) ^ 2 +
        ((Finset.univ \ signedDiffFinset hCov hA w).card : ℝ) * (1 - α) ^ 2 := by
  let Sdiff := signedDiffFinset hCov hA w
  have hterm_sq : ∀ i : Fin k₀,
      (targetMatrix pmOneAlphabet k₀ i w -
        if i ∈ I then (w i : ℝ) else α * (signedTargetVec hCov hA w i : ℝ)) ^ 2 =
      if i ∈ I then 0 else if i ∈ Sdiff then (1 + α) ^ 2 else (1 - α) ^ 2 := fun i ↦ by
    rw [targetMatrix_apply]
    by_cases hiI : i ∈ I
    · simp [hiI]
    · simp only [hiI, ↓reduceIte]
      have hsq : (w i : ℝ) ^ 2 = 1 := sq_coe_pmOneAlphabet (w i)
      by_cases hiD : i ∈ Sdiff
      · have hne : w i ≠ signedTargetVec hCov hA w i := (Finset.mem_filter.mp hiD).2
        have hneg : (signedTargetVec hCov hA w i : ℝ) = -(w i : ℝ) := coe_eq_neg_of_ne hne.symm
        simp only [hiD, ↓reduceIte, hneg]
        calc ((w i : ℝ) - α * -(w i : ℝ)) ^ 2 = (w i : ℝ) ^ 2 * (1 + α) ^ 2 := by ring
          _ = (1 + α) ^ 2 := by rw [hsq, one_mul]
      · have hEq : w i = signedTargetVec hCov hA w i := by
          by_contra hne; exact hiD (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        have hval : (signedTargetVec hCov hA w i : ℝ) = (w i : ℝ) :=
          congrArg (fun a : pmOneAlphabet ↦ (a : ℝ)) hEq.symm
        simp only [hiD, ↓reduceIte, hval]
        calc ((w i : ℝ) - α * (w i : ℝ)) ^ 2 = (w i : ℝ) ^ 2 * (1 - α) ^ 2 := by ring
          _ = (1 - α) ^ 2 := by rw [hsq, one_mul]
  simp only [l2SqNorm_def, hterm_sq]
  rw [← Finset.sum_sdiff (Finset.subset_univ Sdiff), ← Finset.sum_sdiff hIsub]
  have h1 : ∑ i ∈ Finset.univ \ Sdiff,
      (if i ∈ I then (0 : ℝ) else if i ∈ Sdiff then (1 + α) ^ 2 else (1 - α) ^ 2) =
      ((Finset.univ \ Sdiff).card : ℝ) * (1 - α) ^ 2 := by
    have hcongr : ∀ i ∈ Finset.univ \ Sdiff,
        (if i ∈ I then (0 : ℝ) else if i ∈ Sdiff then (1 + α) ^ 2 else (1 - α) ^ 2) =
          (1 - α) ^ 2 := fun i hi ↦ by
      have hiD : i ∉ Sdiff := (Finset.mem_sdiff.mp hi).2
      have hiI : i ∉ I := fun h ↦ hiD (hIsub h)
      simp [hiI, hiD]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have h2a : ∑ i ∈ Sdiff \ I,
      (if i ∈ I then (0 : ℝ) else if i ∈ Sdiff then (1 + α) ^ 2 else (1 - α) ^ 2) =
      ((Sdiff \ I).card : ℝ) * (1 + α) ^ 2 := by
    have hcongr : ∀ i ∈ Sdiff \ I,
        (if i ∈ I then (0 : ℝ) else if i ∈ Sdiff then (1 + α) ^ 2 else (1 - α) ^ 2) =
          (1 + α) ^ 2 := fun i hi ↦ by
      simp [(Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have h2b : ∑ i ∈ I,
      (if i ∈ I then (0 : ℝ) else if i ∈ Sdiff then (1 + α) ^ 2 else (1 - α) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [hi]
  linarith

/-- A subset $\mathcal{I} \subseteq \mathrm{signedDiffFinset}(\mathbf{w})$ of size
$\min(\lvert\mathrm{signedDiffFinset}(\mathbf{w})\rvert, r - b) \le r - b$ queried among the
systematic coordinates in Proposition 1 Part 1 (`v2/approx.tex` lines 21–22). -/
noncomputable def chooseApproxDiffSubset (hCov : IsSignCoveringCode C r)
    (hA : IsAntipodalSelector C C_hat) (b : ℕ) (w : Fin k₀ → pmOneAlphabet) : Finset (Fin k₀) :=
  (Finset.exists_subset_card_eq
    (Nat.min_le_left (signedDiffFinset hCov hA w).card (r - b))).choose

/-- `chooseApproxDiffSubset` is a subset of `signedDiffFinset hCov hA w`. -/
theorem chooseApproxDiffSubset_subset (hCov : IsSignCoveringCode C r)
    (hA : IsAntipodalSelector C C_hat) (b : ℕ) (w : Fin k₀ → pmOneAlphabet) :
    chooseApproxDiffSubset hCov hA b w ⊆ signedDiffFinset hCov hA w :=
  (Finset.exists_subset_card_eq
    (Nat.min_le_left (signedDiffFinset hCov hA w).card (r - b))).choose_spec.1

@[simp]
theorem card_chooseApproxDiffSubset (hCov : IsSignCoveringCode C r)
    (hA : IsAntipodalSelector C C_hat) (b : ℕ) (w : Fin k₀ → pmOneAlphabet) :
    (chooseApproxDiffSubset hCov hA b w).card =
      min (signedDiffFinset hCov hA w).card (r - b) :=
  (Finset.exists_subset_card_eq
    (Nat.min_le_left (signedDiffFinset hCov hA w).card (r - b))).choose_spec.2

/-- The chosen subset `chooseApproxDiffSubset` has cardinality at most $r - b$. -/
theorem card_chooseApproxDiffSubset_le (hCov : IsSignCoveringCode C r)
    (hA : IsAntipodalSelector C C_hat) (b : ℕ) (w : Fin k₀ → pmOneAlphabet) :
    (chooseApproxDiffSubset hCov hA b w).card ≤ r - b := by
  rw [card_chooseApproxDiffSubset]; exact Nat.min_le_right _ _

/-- The scaling coefficient $\alpha = \frac{k_0 - r - b}{k_0 - r + b}$ (or $1$ when all difference
coordinates are corrected) in Proposition 1 Part 1 (`v2/approx.tex` line 25). -/
noncomputable def approxCoveringAlpha (k₀ r b d : ℕ) : ℝ :=
  if d ≤ r - b then 1
  else (((k₀ - r : ℕ) : ℝ) - (b : ℝ)) / (((k₀ - r : ℕ) : ℝ) + (b : ℝ))

theorem approxCoveringAlpha_def (k₀ r b d : ℕ) :
    approxCoveringAlpha k₀ r b d =
      if d ≤ r - b then 1
      else (((k₀ - r : ℕ) : ℝ) - (b : ℝ)) / (((k₀ - r : ℕ) : ℝ) + (b : ℝ)) := by rfl

/-- Decoding matrix for the systematic approximate covering-code protocol with parameters
$(k_0, k_0 + \hat{c}, r - b + 1)$ (`v2/approx.tex` lines 20–25). -/
noncomputable def systematicApproxCoveringDecoding {c_hat : ℕ} (e : Fin c_hat ≃ C_hat)
    (hCov : IsSignCoveringCode C r) (hA : IsAntipodalSelector C C_hat) (b : ℕ) :
    Matrix (Fin (k₀ + c_hat)) (Fin k₀ → pmOneAlphabet) ℝ :=
  Matrix.of fun j w ↦
    let sel := chooseSignedCodeword hCov hA w
    let c₀ := sel.1.1
    let sgn := sel.1.2
    let I := chooseApproxDiffSubset hCov hA b w
    let α := approxCoveringAlpha k₀ r b (signedDiffFinset hCov hA w).card
    if h : j.1 < k₀ then
      if (⟨j.1, h⟩ : Fin k₀) ∈ I then (w ⟨j.1, h⟩ : ℝ) - sgn * α * (c₀.1 ⟨j.1, h⟩ : ℝ) else 0
    else
      if ⟨j.1 - k₀, by omega⟩ = e.symm c₀ then sgn * α else 0

/-- Single-block systematic approximate covering-code protocol
$\mathbf{M} = (\mathbf{I}_{k_0} \mid \mathbf{B})$ with parameters
$(k_0, k_0 + \hat{c}, r - b + 1)$ (`v2/approx.tex` Proposition 1 Part 1, lines 14–15 and 19–25). -/
noncomputable def systematicApproxCoveringProtocol {c_hat : ℕ} (e : Fin c_hat ≃ C_hat)
    (hCov : IsSignCoveringCode C r) (hA : IsAntipodalSelector C C_hat) {b : ℕ} (hb : b < r)
    (hrb : r + b ≤ k₀) {ε : ℝ}
    (hε : ((4 * b * (k₀ - r) : ℕ) : ℝ) / ((k₀ * (k₀ - r + b) : ℕ) : ℝ) ≤ ε) :
    PmOneApproxProtocol ε k₀ (k₀ + c_hat) (r - b + 1) where
  encodingMatrix := systematicCoveringEncoding e
  decodingMatrix := systematicApproxCoveringDecoding e hCov hA b
  col_l2SqNorm_sub_le w := by
    classical
    let sel := chooseSignedCodeword hCov hA w
    let c₀ := sel.1.1
    let sgn := sel.1.2
    let Sdiff := signedDiffFinset hCov hA w
    let I := chooseApproxDiffSubset hCov hA b w
    let α := approxCoveringAlpha k₀ r b Sdiff.card
    have hmul : ∀ i : Fin k₀,
        (systematicCoveringEncoding e * systematicApproxCoveringDecoding e hCov hA b) i w =
          if i ∈ I then (w i : ℝ) else α * (signedTargetVec hCov hA w i : ℝ) := fun i ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_add]
      have hleft : ∑ j : Fin k₀,
          systematicCoveringEncoding e i (Fin.castAdd c_hat j) *
            systematicApproxCoveringDecoding e hCov hA b (Fin.castAdd c_hat j) w =
          if i ∈ I then (w i : ℝ) - sgn * α * (c₀.1 i : ℝ) else 0 := by
        have hterm : ∀ j : Fin k₀,
            systematicCoveringEncoding e i (Fin.castAdd c_hat j) *
              systematicApproxCoveringDecoding e hCov hA b (Fin.castAdd c_hat j) w =
            if j = i then if i ∈ I then (w i : ℝ) - sgn * α * (c₀.1 i : ℝ) else 0 else 0 :=
          fun j ↦ by
            simp only [systematicCoveringEncoding_apply, systematicApproxCoveringDecoding,
              Matrix.of_apply, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta]
            by_cases hj : j = i
            · subst hj; simp [c₀, sgn, sel, I, α, Sdiff]
            · have hne : i.1 ≠ j.1 := fun hval ↦ hj (Fin.ext hval.symm)
              simp [hj, hne]
        simp_rw [hterm]; simp
      have hright : ∑ j : Fin c_hat,
          systematicCoveringEncoding e i (Fin.natAdd k₀ j) *
            systematicApproxCoveringDecoding e hCov hA b (Fin.natAdd k₀ j) w =
          sgn * α * (c₀.1 i : ℝ) := by
        have hterm : ∀ j : Fin c_hat,
            systematicCoveringEncoding e i (Fin.natAdd k₀ j) *
              systematicApproxCoveringDecoding e hCov hA b (Fin.natAdd k₀ j) w =
            if j = e.symm c₀ then (e j).1 i * (sgn * α) else 0 := fun j ↦ by
          have hnot : ¬((Fin.natAdd k₀ j).1 < k₀) := by simp [Fin.natAdd]
          have hsub : (⟨(Fin.natAdd k₀ j).1 - k₀, by omega⟩ : Fin c_hat) = j := by
            ext; simp [Fin.natAdd]
          simp only [systematicCoveringEncoding_apply, systematicApproxCoveringDecoding,
            Matrix.of_apply, hnot, ↓reduceDIte, hsub, mul_ite, mul_zero, coeSignVec_apply]; rfl
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ (e.symm c₀)]
        simp [c₀, sgn, sel, α, Sdiff]; ring
      rw [hleft, hright]
      have hsgn := sgn_mul_coe_codeword_eq_signedTargetVec hCov hA w i
      by_cases hi : i ∈ I
      · simp [hi]
      · simp only [hi, ↓reduceIte, zero_add]
        calc sgn * α * (c₀.1 i : ℝ) = α * (sgn * (c₀.1 i : ℝ)) := by ring
          _ = α * (signedTargetVec hCov hA w i : ℝ) := by rw [hsgn]
    have hIsub : I ⊆ Sdiff := chooseApproxDiffSubset_subset hCov hA b w
    simp_rw [hmul]
    rw [l2SqNorm_sub_signedTargetVec_subset hCov hA w hIsub]
    have hd_le_r : Sdiff.card ≤ r := card_signedDiffFinset_le hCov hA w
    have hI_card : I.card = min Sdiff.card (r - b) := card_chooseApproxDiffSubset hCov hA b w
    have hk₀_pos : 0 < (k₀ : ℝ) := by
      have : 1 ≤ k₀ := by omega
      positivity
    have hbound :
        ((Sdiff \ I).card : ℝ) * (1 + α) ^ 2 +
          ((Finset.univ \ Sdiff).card : ℝ) * (1 - α) ^ 2 ≤
        4 * (b : ℝ) * ((k₀ - r : ℕ) : ℝ) / (((k₀ - r : ℕ) : ℝ) + (b : ℝ)) := by
      by_cases hle : Sdiff.card ≤ r - b
      · have hα1 : α = 1 := by simp [α, approxCoveringAlpha, hle]
        have hcard0 : (Sdiff \ I).card = 0 := by
          rw [Finset.card_sdiff_of_subset hIsub, hI_card, Nat.min_eq_left hle, Nat.sub_self]
        rw [hcard0, hα1]
        simp only [Nat.cast_zero, zero_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, add_zero]
        positivity
      · have h1b : 1 ≤ b := by omega
        have hK_pos : 0 < ((k₀ - r : ℕ) : ℝ) + (b : ℝ) := by positivity
        have hα : α = (((k₀ - r : ℕ) : ℝ) - (b : ℝ)) / (((k₀ - r : ℕ) : ℝ) + (b : ℝ)) := by
          simp [α, approxCoveringAlpha, hle]
        have hcard1 : ((Sdiff \ I).card : ℝ) = (b : ℝ) - ((r - Sdiff.card : ℕ) : ℝ) := by
          rw [Finset.card_sdiff_of_subset hIsub, hI_card, Nat.min_eq_right (le_of_not_ge hle)]
          have : Sdiff.card - (r - b) + (r - Sdiff.card) = b := by omega
          exact eq_sub_iff_add_eq.mpr (by exact_mod_cast this)
        have hcard2 : ((Finset.univ \ Sdiff).card : ℝ) =
            ((k₀ - r : ℕ) : ℝ) + ((r - Sdiff.card : ℕ) : ℝ) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ Sdiff), Finset.card_univ,
            Fintype.card_fin]
          have : k₀ - Sdiff.card = (k₀ - r) + (r - Sdiff.card) := by omega
          exact_mod_cast this
        rw [hcard1, hcard2, hα]
        refine weighted_residual_sq_bound hK_pos (Nat.cast_nonneg _) ?_
        have : b ≤ k₀ - r := by omega
        exact_mod_cast this
    refine hbound.trans ?_
    have hcast : ((4 * b * (k₀ - r) : ℕ) : ℝ) / ((k₀ * (k₀ - r + b) : ℕ) : ℝ) =
        (4 * (b : ℝ) * ((k₀ - r : ℕ) : ℝ) / (((k₀ - r : ℕ) : ℝ) + (b : ℝ))) / (k₀ : ℝ) := by
      push_cast; rw [div_div]; ring_nf
    exact (div_le_iff₀ hk₀_pos).mp (hcast ▸ hε)
  col_hammingNorm_le w := by
    classical
    let sel := chooseSignedCodeword hCov hA w
    let c₀ := sel.1.1
    let I := chooseApproxDiffSubset hCov hA b w
    let codeNode : Fin (k₀ + c_hat) := Fin.natAdd k₀ (e.symm c₀)
    have hsub : (Finset.univ.filter fun j : Fin (k₀ + c_hat) ↦
        systematicApproxCoveringDecoding e hCov hA b j w ≠ 0) ⊆
        insert codeNode (I.map ⟨Fin.castAdd c_hat, Fin.castAdd_injective k₀ c_hat⟩) := by
      intro j hj
      have hj' : systematicApproxCoveringDecoding e hCov hA b j w ≠ 0 :=
        (Finset.mem_filter.mp hj).2
      dsimp [systematicApproxCoveringDecoding] at hj'
      by_cases hlt : j.1 < k₀
      · simp only [hlt, ↓reduceDIte, ite_eq_right_iff, Classical.not_imp] at hj'
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, hj'.1, by ext; rfl⟩)
      · simp only [hlt, ↓reduceDIte, ite_eq_right_iff, Classical.not_imp] at hj'
        have hidx : (⟨j.1 - k₀, by omega⟩ : Fin c_hat) = e.symm c₀ := hj'.1
        have hjEq : j = codeNode := by
          ext; have hval := congrArg Fin.val hidx; dsimp [codeNode, Fin.natAdd] at hval ⊢; omega
        exact hjEq ▸ Finset.mem_insert_self _ _
    calc hammingNorm (fun j ↦ systematicApproxCoveringDecoding e hCov hA b j w)
        ≤ (insert codeNode
            (I.map ⟨Fin.castAdd c_hat, Fin.castAdd_injective k₀ c_hat⟩)).card :=
          Finset.card_le_card hsub
      _ ≤ (I.map ⟨Fin.castAdd c_hat, Fin.castAdd_injective k₀ c_hat⟩).card + 1 :=
          Finset.card_insert_le _ _
      _ = I.card + 1 := by rw [Finset.card_map]
      _ ≤ r - b + 1 := Nat.add_le_add_right (card_chooseApproxDiffSubset_le hCov hA b w) 1

/-- **Repaired Proposition 1, Part 1** (`v2/approx.tex` lines 14–15 and 19–25): given a covering
code $\mathcal{C} \subseteq \{\pm 1\}^{k_0}$ of covering radius $r \ge 1$, an antipodal selector
$\hat{\mathcal{C}} \subseteq \mathcal{C}$ of cardinality $\hat{c} = \lvert\hat{\mathcal{C}}\rvert$,
and $b \in \{0, \dots, r - 1\}$ with $r + b \le k_0$, the pair
$((k_0 + \hat{c}) / k_0, (r - b + 1) / k_0)$ is $\varepsilon$-approximately $\{\pm 1\}$-feasible
for any $\varepsilon \ge \frac{4 b (k_0 - r)}{k_0 (k_0 - r + b)}$. -/
theorem isPmOneApproxFeasiblePair_systematicCovering
    (hCov : IsSignCoveringCode C r) (hA : IsAntipodalSelector C C_hat) {b : ℕ} (hb : b < r)
    (hrb : r + b ≤ k₀) {ε : ℝ}
    (hε : ((4 * b * (k₀ - r) : ℕ) : ℝ) / ((k₀ * (k₀ - r + b) : ℕ) : ℝ) ≤ ε) :
    IsPmOneApproxFeasiblePair ε
      (((k₀ + C_hat.card : ℕ) : ℝ) / k₀, ((r - b + 1 : ℕ) : ℝ) / k₀) := by
  have hk₀ : 1 ≤ k₀ := by omega
  have e : Fin C_hat.card ≃ C_hat :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe C_hat)).symm
  rw [isPmOneApproxFeasiblePair_def]
  exact
    (systematicApproxCoveringProtocol e hCov hA hb hrb hε).isApproxFeasiblePair_of_approxProtocol
      hk₀

/-- Non-systematic block encoding matrix $\mathbf{M} = \mathbf{B} \in
\mathbb{R}^{k_0 \times \hat{c}}$ (`v2/approx.tex` line 26). -/
def nonSystematicCoveringEncoding {c_hat : ℕ} (e : Fin c_hat ≃ C_hat) :
    Matrix (Fin k₀) (Fin c_hat) ℝ :=
  Matrix.of fun i j ↦ coeSignVec (e j).1 i

theorem nonSystematicCoveringEncoding_def {c_hat : ℕ} (e : Fin c_hat ≃ C_hat) :
    nonSystematicCoveringEncoding e = Matrix.of fun i j ↦ coeSignVec (e j).1 i := by rfl

@[simp, grind =]
theorem nonSystematicCoveringEncoding_apply {c_hat : ℕ} (e : Fin c_hat ≃ C_hat)
    (i : Fin k₀) (j : Fin c_hat) :
    nonSystematicCoveringEncoding e i j = ((e j).1 i : ℝ) := by
  rw [nonSystematicCoveringEncoding_def, Matrix.of_apply, coeSignVec_apply]

/-- Decoding matrix for the non-systematic approximate covering-code protocol with parameters
$(k_0, \hat{c}, 1)$ (`v2/approx.tex` line 26). -/
noncomputable def nonSystematicApproxCoveringDecoding {c_hat : ℕ} (e : Fin c_hat ≃ C_hat)
    (hCov : IsSignCoveringCode C r) (hA : IsAntipodalSelector C C_hat) :
    Matrix (Fin c_hat) (Fin k₀ → pmOneAlphabet) ℝ :=
  Matrix.of fun j w ↦
    let sel := chooseSignedCodeword hCov hA w
    let c₀ := sel.1.1
    let sgn := sel.1.2
    let α := (((k₀ - r : ℕ) : ℝ) - (r : ℝ)) / (((k₀ - r : ℕ) : ℝ) + (r : ℝ))
    if j = e.symm c₀ then sgn * α else 0

/-- Single-block non-systematic approximate covering-code protocol $\mathbf{M} = \mathbf{B}$ with
parameters $(k_0, \hat{c}, 1)$ (`v2/approx.tex` Proposition 1 Part 2, lines 16 and 26). -/
noncomputable def nonSystematicApproxCoveringProtocol {c_hat : ℕ} (e : Fin c_hat ≃ C_hat)
    (hCov : IsSignCoveringCode C r) (hA : IsAntipodalSelector C C_hat) (hk₀ : 1 ≤ k₀)
    (hr : 2 * r ≤ k₀) {ε : ℝ}
    (hε : ((4 * r * (k₀ - r) : ℕ) : ℝ) / ((k₀ ^ 2 : ℕ) : ℝ) ≤ ε) :
    PmOneApproxProtocol ε k₀ c_hat 1 where
  encodingMatrix := nonSystematicCoveringEncoding e
  decodingMatrix := nonSystematicApproxCoveringDecoding e hCov hA
  col_l2SqNorm_sub_le w := by
    classical
    let sel := chooseSignedCodeword hCov hA w
    let c₀ := sel.1.1
    let sgn := sel.1.2
    let Sdiff := signedDiffFinset hCov hA w
    let α := (((k₀ - r : ℕ) : ℝ) - (r : ℝ)) / (((k₀ - r : ℕ) : ℝ) + (r : ℝ))
    have hmul : ∀ i : Fin k₀,
        (nonSystematicCoveringEncoding e * nonSystematicApproxCoveringDecoding e hCov hA) i w =
          if i ∈ (∅ : Finset (Fin k₀)) then (w i : ℝ)
          else α * (signedTargetVec hCov hA w i : ℝ) := fun i ↦ by
      rw [Matrix.mul_apply]
      have hterm : ∀ j : Fin c_hat,
          nonSystematicCoveringEncoding e i j * nonSystematicApproxCoveringDecoding e hCov hA j w =
          if j = e.symm c₀ then (e j).1 i * (sgn * α) else 0 := fun j ↦ by
        simp only [nonSystematicCoveringEncoding_apply, nonSystematicApproxCoveringDecoding,
          Matrix.of_apply, mul_ite, mul_zero]; rfl
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ (e.symm c₀)]
      simp only [Finset.mem_univ, ↓reduceIte, Equiv.apply_symm_apply, Finset.notMem_empty]
      have hsgn := sgn_mul_coe_codeword_eq_signedTargetVec hCov hA w i
      calc (c₀.1 i : ℝ) * (sgn * α) = α * (sgn * (c₀.1 i : ℝ)) := by ring
        _ = α * (signedTargetVec hCov hA w i : ℝ) := by rw [hsgn]
    simp_rw [hmul]
    rw [l2SqNorm_sub_signedTargetVec_subset hCov hA w (Finset.empty_subset Sdiff),
      Finset.sdiff_empty]
    have hd_le_r : Sdiff.card ≤ r := card_signedDiffFinset_le hCov hA w
    have hk₀_pos : 0 < (k₀ : ℝ) := by positivity
    have hK_eq : ((k₀ - r : ℕ) : ℝ) + (r : ℝ) = (k₀ : ℝ) := by
      have : k₀ - r + r = k₀ := by omega
      exact_mod_cast this
    have hK_pos : 0 < ((k₀ - r : ℕ) : ℝ) + (r : ℝ) := by linarith
    have hcard1 : (Sdiff.card : ℝ) = (r : ℝ) - ((r - Sdiff.card : ℕ) : ℝ) := by
      have : Sdiff.card + (r - Sdiff.card) = r := by omega
      exact eq_sub_iff_add_eq.mpr (by exact_mod_cast this)
    have hcard2 : ((Finset.univ \ Sdiff).card : ℝ) =
        ((k₀ - r : ℕ) : ℝ) + ((r - Sdiff.card : ℕ) : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Sdiff), Finset.card_univ,
        Fintype.card_fin]
      have : k₀ - Sdiff.card = (k₀ - r) + (r - Sdiff.card) := by omega
      exact_mod_cast this
    rw [hcard1, hcard2]
    have hbound :
        ((r : ℝ) - ((r - Sdiff.card : ℕ) : ℝ)) * (1 + α) ^ 2 +
          (((k₀ - r : ℕ) : ℝ) + ((r - Sdiff.card : ℕ) : ℝ)) * (1 - α) ^ 2 ≤
        4 * (r : ℝ) * ((k₀ - r : ℕ) : ℝ) / (((k₀ - r : ℕ) : ℝ) + (r : ℝ)) := by
      refine weighted_residual_sq_bound hK_pos (Nat.cast_nonneg _) ?_
      have : r ≤ k₀ - r := by omega
      exact_mod_cast this
    refine hbound.trans ?_
    rw [hK_eq]
    have hcast : ((4 * r * (k₀ - r) : ℕ) : ℝ) / ((k₀ ^ 2 : ℕ) : ℝ) =
        (4 * (r : ℝ) * ((k₀ - r : ℕ) : ℝ) / (k₀ : ℝ)) / (k₀ : ℝ) := by
      push_cast; rw [div_div, sq]
    exact (div_le_iff₀ hk₀_pos).mp (hcast ▸ hε)
  col_hammingNorm_le w := by
    classical
    let sel := chooseSignedCodeword hCov hA w
    let c₀ := sel.1.1
    have hsub : (Finset.univ.filter fun j : Fin c_hat ↦
        nonSystematicApproxCoveringDecoding e hCov hA j w ≠ 0) ⊆ {e.symm c₀} := by
      intro j hj
      have hj' : nonSystematicApproxCoveringDecoding e hCov hA j w ≠ 0 :=
        (Finset.mem_filter.mp hj).2
      dsimp [nonSystematicApproxCoveringDecoding] at hj'
      simp only [ite_eq_right_iff, Classical.not_imp] at hj'
      exact Finset.mem_singleton.mpr hj'.1
    exact (Finset.card_le_card hsub).trans (by simp)

/-- **Repaired Proposition 1, Part 2** (`v2/approx.tex` lines 16 and 26): given a covering code
$\mathcal{C} \subseteq \{\pm 1\}^{k_0}$ of covering radius $r$ with $1 \le k_0$ and $2 r \le k_0$
and an antipodal selector $\hat{\mathcal{C}} \subseteq \mathcal{C}$ of cardinality
$\hat{c} = \lvert\hat{\mathcal{C}}\rvert$, the pair $(\hat{c} / k_0, 1 / k_0)$ is
$\varepsilon$-approximately $\{\pm 1\}$-feasible for any
$\varepsilon \ge \frac{4 r (k_0 - r)}{k_0^2}$. -/
theorem isPmOneApproxFeasiblePair_nonSystematicCovering
    (hCov : IsSignCoveringCode C r) (hA : IsAntipodalSelector C C_hat) (hk₀ : 1 ≤ k₀)
    (hr : 2 * r ≤ k₀) {ε : ℝ}
    (hε : ((4 * r * (k₀ - r) : ℕ) : ℝ) / ((k₀ ^ 2 : ℕ) : ℝ) ≤ ε) :
    IsPmOneApproxFeasiblePair ε (((C_hat.card : ℕ) : ℝ) / k₀, 1 / (k₀ : ℝ)) := by
  have e : Fin C_hat.card ≃ C_hat :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe C_hat)).symm
  rw [isPmOneApproxFeasiblePair_def]
  simpa only [Nat.cast_one] using
    (nonSystematicApproxCoveringProtocol e hCov hA hk₀ hr hε).isApproxFeasiblePair_of_approxProtocol
      hk₀

/-- **Proposition 1, Part 1 (Complement-Closed Covering Radius Form)** (`v2/approx.tex` lines
14–15): given a complement-closed covering code $\mathcal{C} \subseteq \{\pm 1\}^{k_0}$ with
covering radius $r = r(\mathcal{C}) \ge 1$, an antipodal selector
$\hat{\mathcal{C}} \subseteq \mathcal{C}$ of size $\hat{c} = \lvert\hat{\mathcal{C}}\rvert$, and
$b \in \{0, \dots, r - 1\}$, the pair $((k_0 + \hat{c}) / k_0, (r - b + 1) / k_0)$ is
$\varepsilon$-approximately $\{\pm 1\}$-feasible with
$\varepsilon = \frac{4 b (k_0 - r)}{k_0 (k_0 - r + b)}$. -/
theorem isPmOneApproxFeasiblePair_systematicCovering_signCoveringRadius
    (hA : IsAntipodalSelector C C_hat) (hCompl : ∀ c ∈ C, negSignVec c ∈ C)
    (hr : 1 ≤ signCoveringRadius C) {b : ℕ} (hb : b < signCoveringRadius C) :
    IsPmOneApproxFeasiblePair
      (((4 * b * (k₀ - signCoveringRadius C) : ℕ) : ℝ) /
        ((k₀ * (k₀ - signCoveringRadius C + b) : ℕ) : ℝ))
      (((k₀ + C_hat.card : ℕ) : ℝ) / k₀,
        ((signCoveringRadius C - b + 1 : ℕ) : ℝ) / k₀) := by
  have hC : C.Nonempty := nonempty_of_one_le_signCoveringRadius hr
  have h2r : 2 * signCoveringRadius C ≤ k₀ := two_mul_signCoveringRadius_le hC hCompl
  exact isPmOneApproxFeasiblePair_systematicCovering
    (isSignCoveringCode_signCoveringRadius hC) hA hb (by omega) le_rfl

/-- **Proposition 1, Part 2 (Complement-Closed Covering Radius Form)** (`v2/approx.tex` line 16):
given a complement-closed covering code $\mathcal{C} \subseteq \{\pm 1\}^{k_0}$ with covering
radius $r = r(\mathcal{C}) \ge 1$ and an antipodal selector
$\hat{\mathcal{C}} \subseteq \mathcal{C}$ of size $\hat{c} = \lvert\hat{\mathcal{C}}\rvert$, the
pair $(\hat{c} / k_0, 1 / k_0)$ is $\varepsilon$-approximately $\{\pm 1\}$-feasible with
$\varepsilon = \frac{4 r (k_0 - r)}{k_0^2}$. -/
theorem isPmOneApproxFeasiblePair_nonSystematicCovering_signCoveringRadius
    (hA : IsAntipodalSelector C C_hat) (hCompl : ∀ c ∈ C, negSignVec c ∈ C)
    (hr : 1 ≤ signCoveringRadius C) :
    IsPmOneApproxFeasiblePair
      (((4 * signCoveringRadius C * (k₀ - signCoveringRadius C) : ℕ) : ℝ) /
        ((k₀ ^ 2 : ℕ) : ℝ))
      (((C_hat.card : ℕ) : ℝ) / k₀, 1 / (k₀ : ℝ)) := by
  have hC : C.Nonempty := nonempty_of_one_le_signCoveringRadius hr
  have h2r : 2 * signCoveringRadius C ≤ k₀ := two_mul_signCoveringRadius_le hC hCompl
  exact isPmOneApproxFeasiblePair_nonSystematicCovering
    (isSignCoveringCode_signCoveringRadius hC) hA (by omega) h2r le_rfl

end ApproxCoveringConstructions

/-! ### 3. Proposition 2: discarding blocks for general block protocols (Section IV.A.2) -/

section DiscardBlocks

variable {k₀ n₀ ℓ₀ : ℕ}

/-- Encoding matrix $\mathbf{D} \in \mathbb{R}^{(m k_0) \times (m' n_0)}$ retaining the first $m'$
blocks of a block encoding matrix $\mathbf{I}_m \otimes \mathbf{M}$ (`v2/approx.tex` line 35). -/
def discardBlocksBlockEncoding (M : Matrix (Fin k₀) (Fin n₀) ℝ) (m m' : ℕ) :
    Matrix (Fin (m * k₀)) (Fin (m' * n₀)) ℝ :=
  Matrix.of fun i j ↦
    if (finProdFinEquiv.symm i).1.1 = (finProdFinEquiv.symm j).1.1 then
      M (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    else 0

theorem discardBlocksBlockEncoding_def (M : Matrix (Fin k₀) (Fin n₀) ℝ) (m m' : ℕ) :
    discardBlocksBlockEncoding M m m' =
      Matrix.of fun i j ↦
        if (finProdFinEquiv.symm i).1.1 = (finProdFinEquiv.symm j).1.1 then
          M (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
        else 0 := by rfl

@[simp, grind =]
theorem discardBlocksBlockEncoding_apply (M : Matrix (Fin k₀) (Fin n₀) ℝ) (m m' : ℕ)
    (i : Fin (m * k₀)) (j : Fin (m' * n₀)) :
    discardBlocksBlockEncoding M m m' i j =
      if (finProdFinEquiv.symm i).1.1 = (finProdFinEquiv.symm j).1.1 then
        M (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      else 0 := by rfl

/-- Decoding matrix $\mathbf{A} \in \mathbb{R}^{(m' n_0) \times 2^{m k_0}}$ retaining the first $m'$
blocks ($m' \le m$) of a general `BlockProtocol k₀ n₀ ℓ₀ m` (`v2/approx.tex` line 35). -/
def discardBlocksBlockDecoding {m : ℕ} (P : BlockProtocol k₀ n₀ ℓ₀ m) (m' : ℕ) (hm' : m' ≤ m) :
    Matrix (Fin (m' * n₀)) (Fin (m * k₀) → pmOneAlphabet) ℝ :=
  Matrix.of fun j w ↦
    let p := finProdFinEquiv.symm j
    P.decodingMatrix (finProdFinEquiv (Fin.castLE hm' p.1, p.2)) w

theorem discardBlocksBlockDecoding_def {m : ℕ} (P : BlockProtocol k₀ n₀ ℓ₀ m) (m' : ℕ)
    (hm' : m' ≤ m) :
    discardBlocksBlockDecoding P m' hm' =
      Matrix.of fun j w ↦
        let p := finProdFinEquiv.symm j
        P.decodingMatrix (finProdFinEquiv (Fin.castLE hm' p.1, p.2)) w := by rfl

@[simp, grind =]
theorem discardBlocksBlockDecoding_apply {m : ℕ} (P : BlockProtocol k₀ n₀ ℓ₀ m) (m' : ℕ)
    (hm' : m' ≤ m) (j : Fin (m' * n₀)) (w : Fin (m * k₀) → pmOneAlphabet) :
    discardBlocksBlockDecoding P m' hm' j w =
      P.decodingMatrix (finProdFinEquiv (Fin.castLE hm' (finProdFinEquiv.symm j).1,
        (finProdFinEquiv.symm j).2)) w := by rfl

/-- Retaining the first $m - \lfloor\varepsilon m\rfloor$ blocks of an arbitrary
`P : BlockProtocol k₀ n₀ ℓ₀ m` gives an $\varepsilon$-approximation protocol with parameters
$(m k_0, (m - \lfloor\varepsilon m\rfloor) n_0, (m - \lfloor\varepsilon m\rfloor) \ell_0)$
(`v2/approx.tex` Proposition 2 proof, line 35). -/
noncomputable def discardBlocksBlockApproxProtocol {m : ℕ} (P : BlockProtocol k₀ n₀ ℓ₀ m)
    (ε : ℝ) (hε0 : 0 ≤ ε) :
    PmOneApproxProtocol ε (m * k₀)
      ((m - ⌊ε * (m : ℝ)⌋₊) * n₀) ((m - ⌊ε * (m : ℝ)⌋₊) * ℓ₀) where
  encodingMatrix := discardBlocksBlockEncoding P.blockMatrix m (m - ⌊ε * (m : ℝ)⌋₊)
  decodingMatrix := discardBlocksBlockDecoding P (m - ⌊ε * (m : ℝ)⌋₊) (Nat.sub_le m _)
  col_l2SqNorm_sub_le w := by
    set m' := m - ⌊ε * (m : ℝ)⌋₊
    have hm' : m' ≤ m := Nat.sub_le m _
    have hmul : ∀ i : Fin (m * k₀),
        (discardBlocksBlockEncoding P.blockMatrix m m' *
            discardBlocksBlockDecoding P m' hm') i w =
          if (finProdFinEquiv.symm i).1.1 < m' then (w i : ℝ) else 0 := fun i ↦ by
      simp only [Matrix.mul_apply, discardBlocksBlockEncoding_apply,
        discardBlocksBlockDecoding_apply]
      rw [← finProdFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      by_cases hlt : (finProdFinEquiv.symm i).1.1 < m'
      · simp only [hlt, ↓reduceIte]
        let b' : Fin m' := ⟨(finProdFinEquiv.symm i).1.1, hlt⟩
        have hcast : Fin.castLE hm' b' = (finProdFinEquiv.symm i).1 := by ext; rfl
        have hinner : ∀ x : Fin m',
            (∑ j₀ : Fin n₀,
              (if (finProdFinEquiv.symm i).1.1 = x.1 then
                P.blockMatrix (finProdFinEquiv.symm i).2 j₀ else 0) *
              P.decodingMatrix (finProdFinEquiv (Fin.castLE hm' x, j₀)) w) =
            if x = b' then
              ∑ j₀ : Fin n₀,
                P.blockMatrix (finProdFinEquiv.symm i).2 j₀ *
                  P.decodingMatrix (finProdFinEquiv (Fin.castLE hm' x, j₀)) w
            else 0 := fun x ↦ by
          by_cases hx : x = b'
          · subst hx
            have hEq : (finProdFinEquiv.symm i).1.1 = b'.1 := rfl
            simp only [hEq, ↓reduceIte]
          · have hne : (finProdFinEquiv.symm i).1.1 ≠ x.1 := fun hval ↦ hx (Fin.ext hval.symm)
            simp only [hx, hne, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        simp_rw [hinner]
        rw [Finset.sum_ite_eq' Finset.univ b']
        simp only [Finset.mem_univ, ↓reduceIte, hcast]
        have hfull := congrFun (congrFun P.mul_eq_targetMatrix i) w
        rw [← P.encodingMatrix_def, Matrix.mul_apply, targetMatrix_apply,
          ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at hfull
        have hfull_inner : ∀ b : Fin m,
            (∑ j₀ : Fin n₀,
              P.encodingMatrix i (finProdFinEquiv (b, j₀)) *
                P.decodingMatrix (finProdFinEquiv (b, j₀)) w) =
            if b = (finProdFinEquiv.symm i).1 then
              ∑ j₀ : Fin n₀,
                P.blockMatrix (finProdFinEquiv.symm i).2 j₀ *
                  P.decodingMatrix (finProdFinEquiv (b, j₀)) w
            else 0 := fun b ↦ by
          by_cases hb : b = (finProdFinEquiv.symm i).1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
            refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
            have h1 : (finProdFinEquiv.symm i).1 =
                (finProdFinEquiv.symm (finProdFinEquiv (b, j₀))).1 := by
              rw [Equiv.symm_apply_apply]; exact hb.symm
            have h2 : (finProdFinEquiv.symm (finProdFinEquiv (b, j₀))).2 = j₀ := by
              rw [Equiv.symm_apply_apply]
            rw [BlockProtocol.encodingMatrix_apply, ite_eq_left_of_eq_true _ _ (eq_true h1), h2]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
            refine Finset.sum_eq_zero fun j₀ _ ↦ ?_
            have h1 : (finProdFinEquiv.symm i).1 ≠
                (finProdFinEquiv.symm (finProdFinEquiv (b, j₀))).1 := by
              rw [Equiv.symm_apply_apply]; exact Ne.symm hb
            rw [BlockProtocol.encodingMatrix_apply, ite_eq_right_of_eq_false _ _ (eq_false h1),
              zero_mul]
        simp_rw [hfull_inner] at hfull
        rw [Finset.sum_ite_eq' Finset.univ (finProdFinEquiv.symm i).1] at hfull
        simp only [Finset.mem_univ, ↓reduceIte] at hfull
        exact hfull
      · simp only [hlt, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun j₀ _ ↦ ?_
        have hne : (finProdFinEquiv.symm i).1.1 ≠ x.1 := by omega
        simp only [hne, ↓reduceIte, zero_mul]
    have hterm_sq : ∀ i : Fin (m * k₀),
        (targetMatrix pmOneAlphabet (m * k₀) i w -
          (discardBlocksBlockEncoding P.blockMatrix m m' *
              discardBlocksBlockDecoding P m' hm') i w) ^ 2 =
        if (finProdFinEquiv.symm i).1.1 < m' then 0 else 1 := fun i ↦ by
      rw [targetMatrix_apply, hmul i]
      by_cases hlt : (finProdFinEquiv.symm i).1.1 < m'
      · simp only [hlt, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
      · simp only [hlt, ↓reduceIte, sub_zero, sq_coe_pmOneAlphabet (w i)]
    have hsum_eq :
        l2SqNorm (fun i ↦ targetMatrix pmOneAlphabet (m * k₀) i w -
            (discardBlocksBlockEncoding P.blockMatrix m (m - ⌊ε * (m : ℝ)⌋₊) *
              discardBlocksBlockDecoding P (m - ⌊ε * (m : ℝ)⌋₊) (Nat.sub_le m _)) i w) =
          ∑ b : Fin m, ∑ _i₀ : Fin k₀, (if b.1 < m' then (0 : ℝ) else 1) := by
      rw [l2SqNorm_def, Finset.sum_congr rfl fun i _ ↦ hterm_sq i, ← finProdFinEquiv.sum_comp,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i₀ _ ↦ ?_
      rw [Equiv.symm_apply_apply]
    rw [hsum_eq]
    have hblock_sum :
        (∑ b : Fin m, ∑ _i₀ : Fin k₀, (if b.1 < m' then (0 : ℝ) else 1)) =
          ((m - m' : ℕ) : ℝ) * (k₀ : ℝ) := by
      have hinner : ∀ b : Fin m,
          (∑ _i₀ : Fin k₀, (if b.1 < m' then (0 : ℝ) else 1)) =
            (if b.1 < m' then (0 : ℝ) else 1) * (k₀ : ℝ) := fun b ↦ by simp [mul_comm]
      simp_rw [hinner, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (p := fun b : Fin m ↦ b.1 < m')
      have hcard_lt : (Finset.univ.filter fun b : Fin m ↦ b.1 < m').card = m' := by
        have hbij : (Finset.univ.filter fun b : Fin m ↦ b.1 < m') =
            (Finset.univ : Finset (Fin m')).map ⟨Fin.castLE hm', Fin.castLE_injective hm'⟩ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          exact ⟨fun hb ↦ ⟨⟨b.1, hb⟩, rfl⟩, fun ⟨b', hb'⟩ ↦ hb' ▸ b'.2⟩
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at hpart
      have : (Finset.univ.filter fun b : Fin m ↦ ¬b.1 < m').card = m - m' := by omega
      exact_mod_cast this
    rw [hblock_sum]
    have hsub_le : m - m' ≤ ⌊ε * (m : ℝ)⌋₊ := by dsimp [m']; omega
    have hfloor_le : ((m - m' : ℕ) : ℝ) ≤ ε * (m : ℝ) :=
      (Nat.cast_le.mpr hsub_le).trans (Nat.floor_le (by positivity))
    calc ((m - m' : ℕ) : ℝ) * (k₀ : ℝ)
        ≤ (ε * (m : ℝ)) * (k₀ : ℝ) :=
          mul_le_mul_of_nonneg_right hfloor_le (Nat.cast_nonneg k₀)
      _ = ε * ((m * k₀ : ℕ) : ℝ) := by push_cast; ring
  col_hammingNorm_le w := by
    let m' := m - ⌊ε * (m : ℝ)⌋₊
    have hm' : m' ≤ m := Nat.sub_le m _
    dsimp [discardBlocksBlockDecoding]
    rw [ApproxProtocol.hammingNorm_comp_finProdFinEquiv
      (fun b' j₀ ↦ P.decodingMatrix (finProdFinEquiv (Fin.castLE hm' b', j₀)) w)]
    calc ∑ b' : Fin m',
          hammingNorm (fun j₀ ↦ P.decodingMatrix (finProdFinEquiv (Fin.castLE hm' b', j₀)) w)
        ≤ ∑ _b' : Fin m', ℓ₀ :=
          Finset.sum_le_sum fun b' _ ↦ P.block_hammingNorm_le w (Fin.castLE hm' b')
      _ = m' * ℓ₀ := by simp

/-- Retaining the first $m - \lfloor\varepsilon m\rfloor$ blocks of an $m$-fold block replication
of `P₀ : PmOneProtocol k₀ n₀ ℓ₀` gives an $\varepsilon$-approximation protocol with parameters
$(m k_0, (m - \lfloor\varepsilon m\rfloor) n_0, (m - \lfloor\varepsilon m\rfloor) \ell_0)$
(`v2/approx.tex` Proposition 2 proof, line 35). -/
noncomputable def discardBlocksApproxProtocol (P₀ : PmOneProtocol k₀ n₀ ℓ₀) (ε : ℝ)
    (hε0 : 0 ≤ ε) (m : ℕ) :
    PmOneApproxProtocol ε (m * k₀)
      ((m - ⌊ε * (m : ℝ)⌋₊) * n₀) ((m - ⌊ε * (m : ℝ)⌋₊) * ℓ₀) :=
  discardBlocksBlockApproxProtocol (P₀.toBlockProtocol m) ε hε0

private lemma tendsto_one_sub_floor_div_of_tendsto {m : ℕ → ℕ} (hm_atTop : Tendsto m atTop atTop)
    (hm_pos : ∀ a, 1 ≤ m a) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Tendsto (fun a : ℕ ↦ ((m a - ⌊ε * (m a : ℝ)⌋₊ : ℕ) : ℝ) / (m a : ℝ))
      atTop (nhds (1 - ε)) := by
  have hm_real : Tendsto (fun a : ℕ ↦ (m a : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm_atTop
  have hinv : Tendsto (fun a : ℕ ↦ (1 : ℝ) / (m a : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hm_real
  have hlow : Tendsto (fun _ : ℕ ↦ (1 - ε) + 0) atTop (nhds (1 - ε)) := by
    rw [add_zero]; exact tendsto_const_nhds
  have hhigh : Tendsto (fun a : ℕ ↦ (1 - ε) + (1 : ℝ) / (m a : ℝ))
      atTop (nhds (1 - ε)) := by simpa using (tendsto_const_nhds (x := 1 - ε)).add hinv
  have hle_m : ∀ a : ℕ, ⌊ε * (m a : ℝ)⌋₊ ≤ m a := fun a ↦ by
    have ha_pos : (0 : ℝ) < (m a : ℝ) := by exact_mod_cast hm_pos a
    have hfloor_le : (⌊ε * (m a : ℝ)⌋₊ : ℝ) ≤ ε * (m a : ℝ) := Nat.floor_le (by positivity)
    exact le_of_lt (Nat.cast_lt.mp (hfloor_le.trans_lt (by nlinarith)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun a ↦ ?_) (fun a ↦ ?_)
  · have ha_pos : (0 : ℝ) < (m a : ℝ) := by exact_mod_cast hm_pos a
    rw [add_zero, Nat.cast_sub (hle_m a), sub_div, div_self ha_pos.ne']
    linarith [(div_le_iff₀ ha_pos).mpr (Nat.floor_le (by positivity) :
      (⌊ε * (m a : ℝ)⌋₊ : ℝ) ≤ ε * (m a : ℝ))]
  · have ha_pos : (0 : ℝ) < (m a : ℝ) := by exact_mod_cast hm_pos a
    have hlt_floor : ε * (m a : ℝ) - 1 < (⌊ε * (m a : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    rw [Nat.cast_sub (hle_m a), sub_div, div_self ha_pos.ne']
    have hdiv := div_le_div_of_nonneg_right hlt_floor.le ha_pos.le
    rw [sub_div, mul_div_cancel_right₀ _ ha_pos.ne'] at hdiv
    linarith

private lemma exists_strictMono_subseq_mul {k₀ m : ℕ → ℕ} (hk₀ : ∀ i, 1 ≤ k₀ i)
    (hm : Tendsto m atTop atTop) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ StrictMono (fun a ↦ m (idx a) * k₀ (idx a)) ∧
      ∀ a, 1 ≤ m (idx a) := by
  have hmk : Tendsto (fun i ↦ m i * k₀ i) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ Nat.le_mul_of_pos_right (m i) (hk₀ i)) hm
  have hex0 : ∃ i : ℕ, 1 ≤ m i := (hm.eventually (eventually_ge_atTop 1)).exists
  have hnext : ∀ prev : ℕ, ∃ i : ℕ,
      prev < i ∧ m prev * k₀ prev < m i * k₀ i ∧ 1 ≤ m i := fun prev ↦
    ((eventually_gt_atTop prev).and
      ((hmk.eventually (eventually_gt_atTop (m prev * k₀ prev))).and
        (hm.eventually (eventually_ge_atTop 1)))).exists
  let idx : ℕ → ℕ := Nat.rec hex0.choose (fun _ prev ↦ (hnext prev).choose)
  refine ⟨idx, strictMono_nat_of_lt_succ fun a ↦ (hnext (idx a)).choose_spec.1,
    strictMono_nat_of_lt_succ fun a ↦ (hnext (idx a)).choose_spec.2.1, fun a ↦ ?_⟩
  cases a with
  | zero => exact hex0.choose_spec
  | succ a => exact (hnext (idx a)).choose_spec.2.2

/-- **Proposition 2 (General Block Constructions)** (`v2/approx.tex` lines 31–36): given any
sequence of general `BlockProtocol (k₀ i) (n₀ i) (ℓ₀ i) (m i)` with $k_0(i) \ge 1$, block counts
$m_i \to \infty$, and $(n_0(i)/k_0(i), \ell_0(i)/k_0(i)) \to (\nu, \lambda)$, discarding
$\lfloor\varepsilon m_i\rfloor$ blocks achieves the $\varepsilon$-approximately feasible pair
$((1 - \varepsilon)\nu, (1 - \varepsilon)\lambda)$ for any $\varepsilon \in [0, 1)$. -/
theorem isPmOneApproxFeasiblePair_discardBlocks_of_blockFamily
    {k₀ n₀ ℓ₀ m : ℕ → ℕ} (hk₀ : ∀ i, 1 ≤ k₀ i) (hm : Tendsto m atTop atTop)
    (P : ∀ i, BlockProtocol (k₀ i) (n₀ i) (ℓ₀ i) (m i)) {p : ℝ × ℝ}
    (hlim : Tendsto (fun i ↦ ((n₀ i : ℝ) / (k₀ i : ℝ), (ℓ₀ i : ℝ) / (k₀ i : ℝ)))
      atTop (nhds p))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsPmOneApproxFeasiblePair ε ((1 - ε) * p.1, (1 - ε) * p.2) := by
  obtain ⟨idx, hidx_mono, hmk_mono, hm_pos⟩ := exists_strictMono_subseq_mul hk₀ hm
  have hrat : Tendsto
      (fun a : ℕ ↦ ((m (idx a) - ⌊ε * (m (idx a) : ℝ)⌋₊ : ℕ) : ℝ) / (m (idx a) : ℝ))
      atTop (nhds (1 - ε)) :=
    tendsto_one_sub_floor_div_of_tendsto (hm.comp hidx_mono.tendsto_atTop) hm_pos hε0 hε1
  have hlim_sub := hlim.comp hidx_mono.tendsto_atTop
  rw [Prod.tendsto_iff] at hlim_sub
  rw [isPmOneApproxFeasiblePair_def, isApproxFeasiblePair_def]
  refine ⟨fun a ↦ m (idx a) * k₀ (idx a),
    fun a ↦ (m (idx a) - ⌊ε * (m (idx a) : ℝ)⌋₊) * n₀ (idx a),
    fun a ↦ (m (idx a) - ⌊ε * (m (idx a) : ℝ)⌋₊) * ℓ₀ (idx a),
    hmk_mono, fun a ↦ ⟨discardBlocksBlockApproxProtocol (P (idx a)) ε hε0⟩, ?_⟩
  rw [Prod.tendsto_iff]
  refine ⟨(hrat.mul hlim_sub.1).congr fun a ↦ ?_, (hrat.mul hlim_sub.2).congr fun a ↦ ?_⟩ <;>
    { dsimp [Function.comp_apply]; rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm] }

/-- **Proposition 2 (Single Block Generator)** (`v2/approx.tex` lines 31–36): given a block
protocol `P₀ : PmOneProtocol k₀ n₀ ℓ₀` with $k_0 \ge 1$ achieving the feasible pair
$(\nu, \lambda) = (n_0 / k_0, \ell_0 / k_0)$ and any $\varepsilon \in [0, 1)$, discarding
$\lfloor\varepsilon m\rfloor$ blocks yields a family of $\varepsilon$-approximation protocols
achieving $((1 - \varepsilon)(n_0 / k_0), (1 - \varepsilon)(\ell_0 / k_0))$. -/
theorem isPmOneApproxFeasiblePair_discardBlocks (P₀ : PmOneProtocol k₀ n₀ ℓ₀) (hk₀ : 1 ≤ k₀)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsPmOneApproxFeasiblePair ε
      ((1 - ε) * ((n₀ : ℝ) / (k₀ : ℝ)), (1 - ε) * ((ℓ₀ : ℝ) / (k₀ : ℝ))) :=
  isPmOneApproxFeasiblePair_discardBlocks_of_blockFamily
    (k₀ := fun _ ↦ k₀) (n₀ := fun _ ↦ n₀) (ℓ₀ := fun _ ↦ ℓ₀) (m := fun m ↦ m + 1)
    (fun _ ↦ hk₀) (tendsto_add_atTop_nat 1) (fun m ↦ P₀.toBlockProtocol (m + 1))
    tendsto_const_nhds hε0 hε1

/-- **Proposition 2 (Family of Single-Block Protocols)** (`v2/approx.tex` lines 31–36): given
any sequence of single-block protocols `P i : PmOneProtocol (k₀ i) (n₀ i) (ℓ₀ i)` with
$k_0(i) \ge 1$ whose redundancy and access ratios converge to $(\nu, \lambda)$, and any
$\varepsilon \in [0, 1)$, discarding $\lfloor\varepsilon m_i\rfloor$ blocks achieves
$((1 - \varepsilon)\nu, (1 - \varepsilon)\lambda)$. -/
theorem isPmOneApproxFeasiblePair_discardBlocks_of_family
    {k₀ n₀ ℓ₀ : ℕ → ℕ} (hk₀ : ∀ i, 1 ≤ k₀ i)
    (P : ∀ i, PmOneProtocol (k₀ i) (n₀ i) (ℓ₀ i)) {p : ℝ × ℝ}
    (hlim : Tendsto (fun i ↦ ((n₀ i : ℝ) / (k₀ i : ℝ), (ℓ₀ i : ℝ) / (k₀ i : ℝ)))
      atTop (nhds p))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsPmOneApproxFeasiblePair ε ((1 - ε) * p.1, (1 - ε) * p.2) :=
  isPmOneApproxFeasiblePair_discardBlocks_of_blockFamily hk₀ (tendsto_add_atTop_nat 1)
    (fun i ↦ (P i).toBlockProtocol (i + 1)) hlim hε0 hε1

end DiscardBlocks

/-! ### 4. Section IV.B: outperforming the exact lower bound at $\varepsilon = 0.1$ -/

/-- Applying Proposition 2 (block discarding) at $\varepsilon = 0.1 = 1 / 10$ to the $k_0 = 3$
non-systematic full-cube block protocol (`nonSystematicFullProtocol 3`) achieves the
$0.1$-approximately $\{\pm 1\}$-feasible pair $(\nu, \lambda) = (6 / 5, 3 / 10) = (1.2, 0.3)$
(`v2/approx.tex` Section IV.B, lines 44–45). -/
theorem isPmOneApproxFeasiblePair_one_tenth_six_fifths_three_tenths :
    IsPmOneApproxFeasiblePair (1 / 10) (6 / 5, 3 / 10) := by
  have h := isPmOneApproxFeasiblePair_discardBlocks
    (nonSystematicFullProtocol 3 (by decide)) (by decide)
    (ε := 1 / 10) (by norm_num) (by norm_num)
  have hEq :
      ((1 - (1 / 10 : ℝ)) * (((2 ^ (3 - 1) : ℕ) : ℝ) / (3 : ℕ)),
        (1 - (1 / 10 : ℝ)) * ((1 : ℝ) / (3 : ℕ))) = (6 / 5, 3 / 10) := by
    ext <;> norm_num
  simp only [Nat.cast_one] at h
  rwa [hEq] at h

/-- At the $0.1$-approximately feasible pair $(\nu, \lambda) = (6 / 5, 3 / 10) = (1.2, 0.3)$,
the base-$2$ binary entropy satisfies
$H_2(\lambda / \nu) = H_2(1 / 4) < 5 / 6 = 1 / \nu$, strictly going below the baseline
exact-recovery lower bound $H_2(\lambda / \nu) \ge 1 / \nu$ of Corollary 1
(`v2/approx.tex` Section IV.B, lines 44–45). -/
theorem binEntropy_div_log_two_six_fifths_three_tenths_lt :
    Real.binEntropy ((3 / 10 : ℝ) / (6 / 5 : ℝ)) / Real.log 2 < 1 / (6 / 5 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrat : ((3 / 10 : ℝ) / (6 / 5 : ℝ)) = 1 / 4 := by norm_num
  have h1sub : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; norm_num
  have hlog_quarter : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, hlog4]; ring
  have hlog_three_quarters : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), hlog4]
  have hent : Real.binEntropy (1 / 4 : ℝ) = 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1sub, Real.negMulLog_def]
    dsimp only
    rw [hlog_quarter, hlog_three_quarters]; ring
  have hpow : Real.log ((2 : ℝ) ^ (14 : ℕ)) < Real.log ((3 : ℝ) ^ (9 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow
  norm_num at hpow
  rw [hrat, hent, div_lt_iff₀ hlog2_pos]
  linarith

/-- Normalized `Real.qaryEntropyBase 2` version of
`binEntropy_div_log_two_six_fifths_three_tenths_lt`. -/
theorem qaryEntropyBase_two_six_fifths_three_tenths_lt :
    Real.qaryEntropyBase 2 ((3 / 10 : ℝ) / (6 / 5 : ℝ)) < 1 / (6 / 5 : ℝ) := by
  rw [qaryEntropyBase_two_eq_binEntropy_div]
  exact binEntropy_div_log_two_six_fifths_three_tenths_lt

/-- By Corollary 1 (`one_div_le_qaryEntropyBase_of_isPmOneFeasiblePair`) and
`qaryEntropyBase_two_six_fifths_three_tenths_lt`, the pair $(\nu, \lambda) = (6 / 5, 3 / 10)$ is
$0.1$-approximately $\{\pm 1\}$-feasible via block discarding yet impossible for any exact
$\{\pm 1\}$-protocol (`v2/approx.tex` Section IV.B, lines 44–45). -/
theorem not_isPmOneFeasiblePair_six_fifths_three_tenths :
    IsPmOneApproxFeasiblePair (1 / 10) (6 / 5, 3 / 10) ∧
      ¬IsPmOneFeasiblePair (6 / 5, 3 / 10) := by
  refine ⟨isPmOneApproxFeasiblePair_one_tenth_six_fifths_three_tenths, fun hfeas ↦ ?_⟩
  have hcor := one_div_le_qaryEntropyBase_of_isPmOneFeasiblePair hfeas (by norm_num)
  have hlt := qaryEntropyBase_two_six_fifths_three_tenths_lt
  linarith

end Papers.arxiv_2508_00183
