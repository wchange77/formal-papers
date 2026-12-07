module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Tian, Misha E. Kilmer, Eric Miller,
   Abani Patra, "Tensor BM-Decomposition for Compression and Analysis of Video Data",
   arXiv:2306.09201 (v1), https://arxiv.org/abs/2306.09201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09201.GenerativeModel
public import Papers.arxiv_2306_09201.MatrixConnections
public import Papers.arxiv_2306_09201.RegularizedALS
public import Papers.arxiv_2306_09201.UnregularizedALS

/-!
# End-to-End Video Surveillance BMD Pipeline and Initialization Error Chains

This module connects the generative spatiotemporal surveillance video models, spatiotemporal
slice-based SVD (SS-SVD) Phase I initialization, unregularized and regularized alternating
least-squares (ALS) Phase II iterations, storage and relative-error metrics, and
background/foreground separation from Sections 4–8 and Supplement Section 4.2 of Fan Tian, Misha E.
Kilmer, Eric Miller, and Abani Patra, *Tensor BM-Decomposition for Compression and Analysis of
Video Data* (`arXiv:2306.09201v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09201.bmdBg`, `Papers.arxiv_2306_09201.bmdFg`,
  `Papers.arxiv_2306_09201.bmp_eq_bmdBg_add_bmdFg`,
  `Papers.arxiv_2306_09201.bmRank_bmdBg_le_one`, `Papers.arxiv_2306_09201.bmRank_bmdFg_le`:
  splitting of a rank-`(ℓ + 1)` BMD into its first BM-rank-`1` stationary background term and the
  sum of its `ℓ` foreground motion terms.
- `Papers.arxiv_2306_09201.bmdStorageRatio`, `Papers.arxiv_2306_09201.bmdRelativeError`,
  `Papers.arxiv_2306_09201.bmdStorageRatio_simulatedVideo`,
  `Papers.arxiv_2306_09201.bmdRelativeError_eq_zero_iff`: BMD factor storage ratio and Frobenius
  reconstruction relative error.
- `Papers.arxiv_2306_09201.ssSvdInit`, `Papers.arxiv_2306_09201.bmp_ssSvdInit`,
  `Papers.arxiv_2306_09201.frobNorm3_bmdAlsIter_ssSvdInit_le_chain`,
  `Papers.arxiv_2306_09201.not_forall_frobNorm3_bmdAlsIter_ssSvdInit_lt`,
  `Papers.arxiv_2306_09201.exists_frobNorm3_bmdAlsIter_ssSvdInit_lt_chain`,
  `Papers.arxiv_2306_09201.bmdRelativeError_bmdAlsIter_ssSvdInit_antitone`: SS-SVD Phase I
  initialization for BMD-ALS, the unconditional non-strict three-level Frobenius approximation
  error hierarchy comparing BMD-ALS iterates, identity-transform $\star_M$ tensor SVD
  (`slicewiseSVDApprox`), and truncated matrix SVD of `lateralUnfold`, an equality witness showing
  strict `<` cannot hold universally, and a `2 × 2 × 2` strict-separation witness achieving `<` at
  both links simultaneously.
- `Papers.arxiv_2306_09201.ssSvdRegInit`,
  `Papers.arxiv_2306_09201.genTwoObjVideo_regAls_ssSvd_convergence`,
  `Papers.arxiv_2306_09201.exists_twoObjVideo_regAls_ssSvd_convergence`: end-to-end global
  critical-point convergence and background/foreground separation for regularized `BMD-ALS_{SVD}`
  applied to the two-object moving-foreground generative video model, together with a concrete
  `3 × 3 × 3` witness.

## Source correspondence

- `bmp_paper.tex`, lines 350–353, 502–505, 538–548, and `table.tex`, lines 11–21: Phase I
  SS-SVD starting guess, storage and relative reconstruction error, `BMD-ALS_{SVD}`
  background/foreground splitting
  $\mathcal{X}^{\mathrm{bg}}_{\mathrm{BMD}} + \mathcal{X}^{\mathrm{fg}}_{\mathrm{BMD}}$, and
  simulated two-object surveillance experiments.
- `Supplement.tex`, lines 249–263 (Supplement Section 4.2): comparison chain between `k`-step
  BMD-ALS initialized from SS-SVD, the `ℓ`-term `M = I` tensor SVD (`slicewiseSVDApprox`), and the
  `ℓ`-term truncated matrix SVD of the unstacked lateral unfolding.

## Formalization Notes

- `Supplement.tex`, line 259 (Supplement Section 4.2 / Appendix D.2): the displayed comparison
  writes a strict inequality `<` between the `k`-step BMD-ALS error initialized from SS-SVD and the
  `ℓ`-term `M = I` tensor SVD error `‖X - slicewiseSVDApprox X ℓ‖_F`. Even when `X` has strictly
  positive SS-SVD truncation error `0 < frobNorm3 (X - slicewiseSVDApprox X 1)` and admits an exact
  BM-rank-`1` factorization (`bmRank X = 1`, `maxFrontalRank X = 2`), `ssSvdInit X 1` can lie at a
  stationary fixed point of BMD-ALS so equality holds for every `k : ℕ`
  (`not_forall_frobNorm3_bmdAlsIter_ssSvdInit_lt`). The unconditionally valid bound is `≤`
  (`frobNorm3_bmdAlsIter_ssSvdInit_le_chain`), while strict inequality at both links of the
  three-level hierarchy holds on non-stationary tensors
  (`exists_frobNorm3_bmdAlsIter_ssSvdInit_lt_chain`). Regularized ALS weight positivity conditions
  follow `RegularizedSubproblems.lean` and `RegularizedALS.lean`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2306_09201

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

/-! ### BMD Background and Foreground Separation -/

section BgFgSeparation

variable {m p n ℓ : ℕ} {R : Type*}

/-- Stationary background reconstruction `bmOuter (lateralMat A 0) (frontalMat B 0)
(horizontalMat C 0)` extracted from the leading index `0` of a rank-`(ℓ + 1)` BMD factor triple. -/
def bmdBg [Semiring R] (A : Tensor3 m (ℓ + 1) n R) (B : Tensor3 m p (ℓ + 1) R)
    (C : Tensor3 (ℓ + 1) p n R) : Tensor3 m p n R :=
  bmOuter (lateralMat A 0) (frontalMat B 0) (horizontalMat C 0)

/-- Definitional formula for `bmdBg`. -/
theorem bmdBg_def [Semiring R] (A : Tensor3 m (ℓ + 1) n R) (B : Tensor3 m p (ℓ + 1) R)
    (C : Tensor3 (ℓ + 1) p n R) :
    bmdBg A B C = bmOuter (lateralMat A 0) (frontalMat B 0) (horizontalMat C 0) := rfl

/-- Foreground motion reconstruction summing the remaining `ℓ` `bmOuter` components `t.succ`
(`1 ≤ t.succ ≤ ℓ`) of a rank-`(ℓ + 1)` BMD factor triple. -/
def bmdFg [Semiring R] (A : Tensor3 m (ℓ + 1) n R) (B : Tensor3 m p (ℓ + 1) R)
    (C : Tensor3 (ℓ + 1) p n R) : Tensor3 m p n R :=
  ∑ t : Fin ℓ, bmOuter (lateralMat A t.succ) (frontalMat B t.succ) (horizontalMat C t.succ)

/-- Definitional formula for `bmdFg`. -/
theorem bmdFg_def [Semiring R] (A : Tensor3 m (ℓ + 1) n R) (B : Tensor3 m p (ℓ + 1) R)
    (C : Tensor3 (ℓ + 1) p n R) :
    bmdFg A B C =
      ∑ t : Fin ℓ, bmOuter (lateralMat A t.succ) (frontalMat B t.succ) (horizontalMat C t.succ) :=
  rfl

/-- Every rank-`(ℓ + 1)` BM-product decomposes as `bmdBg A B C + bmdFg A B C`. -/
theorem bmp_eq_bmdBg_add_bmdFg [Semiring R] (A : Tensor3 m (ℓ + 1) n R)
    (B : Tensor3 m p (ℓ + 1) R) (C : Tensor3 (ℓ + 1) p n R) :
    bmp A B C = bmdBg A B C + bmdFg A B C := by
  rw [bmp_eq_sum_bmOuter, Fin.sum_univ_succ, bmdBg_def, bmdFg_def]

/-- The BMD background component `bmdBg A B C` has BM-rank at most `1`. -/
theorem bmRank_bmdBg_le_one [Semiring R] (A : Tensor3 m (ℓ + 1) n R)
    (B : Tensor3 m p (ℓ + 1) R) (C : Tensor3 (ℓ + 1) p n R) :
    bmRank (bmdBg A B C) ≤ 1 := by
  rw [bmdBg_def]; exact bmRank_bmOuter_le_one _ _ _

/-- The BMD foreground component `bmdFg A B C` has BM-rank at most `ℓ`. -/
theorem bmRank_bmdFg_le [Semiring R] (A : Tensor3 m (ℓ + 1) n R)
    (B : Tensor3 m p (ℓ + 1) R) (C : Tensor3 (ℓ + 1) p n R) :
    bmRank (bmdFg A B C) ≤ ℓ := by
  rw [bmdFg_def]
  calc bmRank (∑ t : Fin ℓ,
        bmOuter (lateralMat A t.succ) (frontalMat B t.succ) (horizontalMat C t.succ))
      ≤ ∑ _t : Fin ℓ, 1 :=
        (bmRank_sum_le Finset.univ _).trans
          (Finset.sum_le_sum fun _ _ ↦ bmRank_bmOuter_le_one _ _ _)
    _ = ℓ := by simp

end BgFgSeparation

/-! ### BMD Storage Ratio and Relative Reconstruction Error -/

section Metrics

/-- Compressed-to-uncompressed entry count ratio `(mℓn + mpℓ + ℓpn) / (mpn)` of a rank-`ℓ` BMD of
an `m × p × n` tensor. -/
noncomputable def bmdStorageRatio (m p n ℓ : ℕ) : ℝ :=
  ((m * ℓ * n + m * p * ℓ + ℓ * p * n : ℕ) : ℝ) / ((m * p * n : ℕ) : ℝ)

/-- Definitional formula for `bmdStorageRatio`. -/
theorem bmdStorageRatio_def (m p n ℓ : ℕ) :
    bmdStorageRatio m p n ℓ =
      ((m * ℓ * n + m * p * ℓ + ℓ * p * n : ℕ) : ℝ) / ((m * p * n : ℕ) : ℝ) := rfl

/-- On a nonempty tensor grid (`0 < m`, `0 < p`, `0 < n`), `bmdStorageRatio m p n ℓ < 1` holds if
and only if the compressed parameter count `m * ℓ * n + m * p * ℓ + ℓ * p * n` is strictly smaller
than `m * p * n`. -/
theorem bmdStorageRatio_lt_one_iff {m p n ℓ : ℕ} (hm : 0 < m) (hp : 0 < p) (hn : 0 < n) :
    bmdStorageRatio m p n ℓ < 1 ↔ m * ℓ * n + m * p * ℓ + ℓ * p * n < m * p * n := by
  have hpos : (0 : ℝ) < ((m * p * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hm hp) hn
  rw [bmdStorageRatio_def, div_lt_one hpos]
  exact_mod_cast Iff.rfl

/-- Exact storage ratio `11 / 75` (`≈ 0.1467`) for a `50 × 30 × 50` video tensor at target BM-rank
`ℓ = 2`. -/
theorem bmdStorageRatio_simulatedVideo : bmdStorageRatio 50 30 50 2 = 11 / 75 := by
  rw [bmdStorageRatio_def]; norm_num

/-- Relative Frobenius reconstruction error `‖X - Xhat‖_F / ‖X‖_F` of an approximation `Xhat` to a
third-order tensor `X`. -/
noncomputable def bmdRelativeError {m p n : ℕ} (X Xhat : Tensor3 m p n ℝ) : ℝ :=
  frobNorm3 (X - Xhat) / frobNorm3 X

/-- Definitional formula for `bmdRelativeError`. -/
theorem bmdRelativeError_def {m p n : ℕ} (X Xhat : Tensor3 m p n ℝ) :
    bmdRelativeError X Xhat = frobNorm3 (X - Xhat) / frobNorm3 X := rfl

/-- Nonnegativity of `bmdRelativeError`. -/
theorem bmdRelativeError_nonneg {m p n : ℕ} (X Xhat : Tensor3 m p n ℝ) :
    0 ≤ bmdRelativeError X Xhat :=
  div_nonneg (frobNorm3_nonneg _) (frobNorm3_nonneg _)

/-- For a nonzero target tensor `X ≠ 0`, `bmdRelativeError X Xhat = 0` holds if and only if
`Xhat = X`. -/
theorem bmdRelativeError_eq_zero_iff {m p n : ℕ} {X Xhat : Tensor3 m p n ℝ} (hX : X ≠ 0) :
    bmdRelativeError X Xhat = 0 ↔ Xhat = X := by
  have hnorm : frobNorm3 X ≠ 0 := fun h0 ↦ hX (frobNorm3_eq_zero_iff.mp h0)
  rw [bmdRelativeError_def, div_eq_zero_iff, or_iff_left hnorm, frobNorm3_eq_zero_iff, sub_eq_zero,
    eq_comm]

end Metrics

/-! ### Phase I SS-SVD Initialization and Supplement Section 4.2 Error Hierarchy -/

section SSSVDInitChain

variable {m p n : ℕ}

/-- Phase I spatiotemporal slicewise SVD (SS-SVD) factor triple `(A₀, B₀, C₀)` initializing rank-`ℓ`
BMD-ALS (`BMD-ALS_{SVD}`). -/
noncomputable def ssSvdInit (X : Tensor3 m p n ℝ) (ℓ : ℕ) :
    Tensor3 m ℓ n ℝ × Tensor3 m p ℓ ℝ × Tensor3 ℓ p n ℝ :=
  (slice2bmdA (slicewiseW X ℓ), ones3 m p ℓ ℝ, slice2bmdC (slicewiseV X ℓ))

/-- Definitional formula for `ssSvdInit`. -/
theorem ssSvdInit_def (X : Tensor3 m p n ℝ) (ℓ : ℕ) :
    ssSvdInit X ℓ = (slice2bmdA (slicewiseW X ℓ), ones3 m p ℓ ℝ, slice2bmdC (slicewiseV X ℓ)) := rfl

/-- The BM-product of the Phase I starting guess `ssSvdInit X ℓ` equals `slicewiseSVDApprox X ℓ`. -/
@[simp] theorem bmp_ssSvdInit (X : Tensor3 m p n ℝ) (ℓ : ℕ) :
    bmp (ssSvdInit X ℓ).1 (ssSvdInit X ℓ).2.1 (ssSvdInit X ℓ).2.2 = slicewiseSVDApprox X ℓ := by
  rw [ssSvdInit_def]; exact (slicewiseSVDApprox_eq_bmp X ℓ).symm

/-- Initial BMD-ALS squared residual at `ssSvdInit X ℓ` equals the squared Frobenius error of
`slicewiseSVDApprox X ℓ`. -/
theorem bmdObj_ssSvdInit (X : Tensor3 m p n ℝ) (ℓ : ℕ) :
    bmdObj X (ssSvdInit X ℓ).1 (ssSvdInit X ℓ).2.1 (ssSvdInit X ℓ).2.2 =
      frobNormSq3 (X - slicewiseSVDApprox X ℓ) := by
  rw [bmdObj_def, bmp_ssSvdInit]

/-- Three-level Frobenius error hierarchy: at every ALS iteration `k : ℕ` starting from
`ssSvdInit X ℓ`, the BMD-ALS reconstruction error is bounded above by the `ℓ`-term
identity-transform $\star_M$ tensor SVD error `frobNorm3 (X - slicewiseSVDApprox X ℓ)`, which is in
turn bounded above by `‖lateralUnfold X - (lateralUnfold X).truncatedSVD ℓ‖`. -/
theorem frobNorm3_bmdAlsIter_ssSvdInit_le_chain (X : Tensor3 m p n ℝ) (ℓ k : ℕ) :
    let init := ssSvdInit X ℓ
    let s := bmdAlsIter X init.1 init.2.1 init.2.2 k
    frobNorm3 (X - bmp s.1 s.2.1 s.2.2) ≤ frobNorm3 (X - slicewiseSVDApprox X ℓ) ∧
      frobNorm3 (X - slicewiseSVDApprox X ℓ) ≤
        ‖lateralUnfold X - (lateralUnfold X).truncatedSVD ℓ‖ := by
  intro init s
  refine ⟨?_, frobNorm3_sub_slicewiseSVDApprox_le_lateralUnfold X ℓ⟩
  have hant : bmdObj X s.1 s.2.1 s.2.2 ≤ bmdObj X init.1 init.2.1 init.2.2 := by
    simpa [init, s] using antitone_bmdObj_bmdAlsIter X init.1 init.2.1 init.2.2 (Nat.zero_le k)
  rw [bmdObj_def, bmdObj_ssSvdInit] at hant
  rw [frobNorm3_def, frobNorm3_def]
  exact Real.sqrt_le_sqrt hant

private theorem det_eq_zero_of_rank_le_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hr : M.rank ≤ 1) :
    M 0 0 * M 1 1 = M 0 1 * M 1 0 := by
  have hdet : M.det = 0 := by
    by_contra hne
    have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hne)
    have h2 : 2 ≤ M.rank := calc
      2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
      _ = (M * M⁻¹).rank := by rw [hmul]
      _ ≤ M.rank := Matrix.rank_mul_le_left M M⁻¹
    omega
  rw [Matrix.det_fin_two] at hdet; linarith

private theorem sos_m1_bound {a b c d : ℝ} (hdet : a * d = b * c) :
    1 ≤ (2 - a) ^ 2 + b ^ 2 + c ^ 2 + (1 - d) ^ 2 ∧
      ((2 - a) ^ 2 + b ^ 2 + c ^ 2 + (1 - d) ^ 2 ≤ 1 →
        a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
  have hid : ((2 - a) ^ 2 + b ^ 2 + c ^ 2 + (1 - d) ^ 2) - 1 =
      ((a - 2) + d / 2) ^ 2 + (3 / 4) * d ^ 2 + (b - c / 2) ^ 2 + (3 / 4) * c ^ 2 -
        (a * d - b * c) := by ring
  rw [sub_eq_zero.mpr hdet, sub_zero] at hid
  have hge : 1 ≤ (2 - a) ^ 2 + b ^ 2 + c ^ 2 + (1 - d) ^ 2 := by
    linarith [sq_nonneg ((a - 2) + d / 2), sq_nonneg d, sq_nonneg (b - c / 2), sq_nonneg c]
  refine ⟨hge, fun hle ↦ ?_⟩
  have hd0 : d = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg ((a - 2) + d / 2), sq_nonneg (b - c / 2), sq_nonneg c]) (sq_nonneg d))
  have hc0 : c = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg ((a - 2) + d / 2), sq_nonneg d, sq_nonneg (b - c / 2)]) (sq_nonneg c))
  have ha2 : (a - 2) + d / 2 = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg d, sq_nonneg (b - c / 2), sq_nonneg c]) (sq_nonneg _))
  have hb0 : b - c / 2 = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg ((a - 2) + d / 2), sq_nonneg d, sq_nonneg c]) (sq_nonneg _))
  exact ⟨by linarith, by linarith, hc0, hd0⟩

private theorem pinv_mulVec_eq_zero_of_eq_zero {d : ℕ} {M : Matrix (Fin d) (Fin 1) ℝ}
    (hM : M = 0) (b : Fin d → ℝ) : M.pinv *ᵥ b = 0 := by
  have hls : M.IsLeastSquaresSol (WithLp.toLp 2 b) 0 := by
    rw [Matrix.isLeastSquaresSol_iff]; intro y; simp [hM]
  have hle := Matrix.norm_pinv_toEuclideanLin_le hls
  rw [norm_zero] at hle
  exact congrArg (WithLp.ofLp (p := 2)) (norm_le_zero_iff.mp hle)

/-- Non-universality of strict improvement over SS-SVD: there exists a nonzero `2 × 2 × 2` real
tensor `X` (both frontal slices equal to `diag(2, 1)`) with `bmRank X = 1`, `maxFrontalRank X = 2`,
and strictly positive SS-SVD truncation error `0 < frobNorm3 (X - slicewiseSVDApprox X 1)` (`= √2`)
such that at every BMD-ALS iteration `k : ℕ` initialized from `ssSvdInit X 1`,
`frobNorm3 (X - bmp s.1 s.2.1 s.2.2) = frobNorm3 (X - slicewiseSVDApprox X 1)` (hence strict `<`
fails for every `k : ℕ`). -/
theorem not_forall_frobNorm3_bmdAlsIter_ssSvdInit_lt :
    ∃ X : Tensor3 2 2 2 ℝ, X ≠ 0 ∧ bmRank X = 1 ∧ maxFrontalRank X = 2 ∧
      0 < frobNorm3 (X - slicewiseSVDApprox X 1) ∧
      ∀ k : ℕ,
        let init := ssSvdInit X 1
        let s := bmdAlsIter X init.1 init.2.1 init.2.2 k
        frobNorm3 (X - bmp s.1 s.2.1 s.2.2) = frobNorm3 (X - slicewiseSVDApprox X 1) ∧
          ¬ frobNorm3 (X - bmp s.1 s.2.1 s.2.2) < frobNorm3 (X - slicewiseSVDApprox X 1) := by
  let X : Tensor3 2 2 2 ℝ := fun i j _ ↦
    if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  have hX_ne : X ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun (congrFun h0 0) 0) 0; simp [X] at h
  have hbm : bmRank X = 1 := by
    refine le_antisymm ((bmRank_le_iff).mpr ⟨fun i _ _ ↦ if i = 0 then 2 else 1,
      fun i j _ ↦ if i = j then 1 else 0, fun _ _ _ ↦ 1, ?_⟩) ?_
    · ext i j r; fin_cases i <;> fin_cases j <;> simp [X, bmp_apply]
    · exact Nat.pos_of_ne_zero fun h0 ↦ hX_ne (bmRank_eq_zero_iff.mp h0)
  have hmfr : maxFrontalRank X = 2 := by
    refine le_antisymm ?_ ?_
    · rw [maxFrontalRank_def]
      exact Finset.sup_le fun r _ ↦ by simpa using (frontalMat X r).rank_le_card_height
    · have hr0 : ¬ (frontalMat X 0).rank ≤ 1 := fun hle ↦ by
        have hd := det_eq_zero_of_rank_le_one hle; simp [X] at hd
      have h2 : 2 ≤ (frontalMat X 0).rank := by omega
      rw [maxFrontalRank_def]
      exact h2.trans (Finset.le_sup (f := fun r ↦ (frontalMat X r).rank) (Finset.mem_univ 0))
  let S := slicewiseSVDApprox X 1
  let Y : Tensor3 2 2 2 ℝ := fun i j _ ↦ if i = 0 ∧ j = 0 then 2 else 0
  have hY_rank : ∀ r : Fin 2, (frontalMat Y r).rank ≤ 1 := fun r ↦ by
    let u : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 2 else 0
    let v : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 1 else 0
    have hf : frontalMat Y r = u * vᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y, u, v, Matrix.mul_apply]
    rw [hf]; exact (Matrix.rank_mul_le_left _ _).trans (by simpa using u.rank_le_card_width)
  have hXY_sq : frobNormSq3 (X - Y) = 2 := by
    rw [frobNormSq3_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, Real.norm_eq_abs, sq_abs, X, Y,
      one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]; norm_num
  have hXS_le2 : frobNormSq3 (X - S) ≤ 2 := by
    have hle := frobNorm3_sub_slicewiseSVDApprox_le_of_rank_le X hY_rank
    have hsq := pow_le_pow_left₀ (frobNorm3_nonneg _) hle 2
    rw [frobNorm3_sq, frobNorm3_sq, hXY_sq] at hsq; exact hsq
  have hS_rank : ∀ r : Fin 2, (frontalMat S r).rank ≤ 1 := fun r ↦ by
    have hfac : frontalMat S r = slicewiseW X 1 r * (slicewiseV X 1 r)ᵀ := by
      ext i j; simp [S, slicewiseSVDApprox_eq_bmp, bmp_apply, Matrix.mul_apply]
    rw [hfac]; exact (Matrix.rank_mul_le_left _ _).trans
      (by simpa using (slicewiseW X 1 r).rank_le_card_width)
  have hdet0 := det_eq_zero_of_rank_le_one (hS_rank 0)
  have hdet1 := det_eq_zero_of_rank_le_one (hS_rank 1)
  simp only [frontalMat_apply] at hdet0 hdet1
  have hXS_expand : frobNormSq3 (X - S) =
      ((2 - S 0 0 0) ^ 2 + S 0 1 0 ^ 2 + S 1 0 0 ^ 2 + (1 - S 1 1 0) ^ 2) +
      ((2 - S 0 0 1) ^ 2 + S 0 1 1 ^ 2 + S 1 0 1 ^ 2 + (1 - S 1 1 1) ^ 2) := by
    rw [frobNormSq3_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, Real.norm_eq_abs, sq_abs, X,
      one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]; ring
  have hm0 := sos_m1_bound hdet0; have hm1 := sos_m1_bound hdet1
  have hXS_eq2 : frobNormSq3 (X - S) = 2 := le_antisymm hXS_le2 (by linarith [hm0.1, hm1.1])
  have hS0 := hm0.2 (by linarith [hm1.1]); have hS1 := hm1.2 (by linarith [hm0.1])
  have hS_val : S = Y := by
    ext i j r; fin_cases i <;> fin_cases j <;> fin_cases r <;>
      simp [Y, hS0.1, hS0.2.1, hS0.2.2.1, hS0.2.2.2, hS1.1, hS1.2.1, hS1.2.2.1, hS1.2.2.2]
  have hXS_pos : 0 < frobNorm3 (X - S) := by
    rw [frobNorm3_def, hXS_eq2]; exact Real.sqrt_pos.mpr (by norm_num)
  let init := ssSvdInit X 1
  have hzero_iter : ∀ k : ℕ,
      let s := bmdAlsIter X init.1 init.2.1 init.2.2 k
      (∀ r : Fin 2, s.1 1 0 r = 0) ∧ (∀ r : Fin 2, s.2.2 0 1 r = 0) := by
    intro k; induction k with
    | zero =>
      dsimp only [bmdAlsIter_zero]
      have hbmp0 : ∀ i j r, init.1 i 0 r * init.2.2 0 j r = Y i j r := fun i j r ↦ by
        have h := congrFun (congrFun (congrFun (bmp_ssSvdInit X 1) i) j) r
        change bmp init.1 init.2.1 init.2.2 i j r = S i j r at h
        rw [hS_val] at h
        simpa [init, ssSvdInit_def, bmp_apply, ones3_apply] using h
      refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
      · have h00 : init.1 0 0 r * init.2.2 0 0 r = 2 := by simpa [Y] using hbmp0 0 0 r
        have h10 : init.1 1 0 r * init.2.2 0 0 r = 0 := by simpa [Y] using hbmp0 1 0 r
        have hc0 : init.2.2 0 0 r ≠ 0 := fun hc ↦ by simp [hc] at h00
        exact (mul_eq_zero.mp h10).resolve_right hc0
      · have h00 : init.1 0 0 r * init.2.2 0 0 r = 2 := by simpa [Y] using hbmp0 0 0 r
        have h01 : init.1 0 0 r * init.2.2 0 1 r = 0 := by simpa [Y] using hbmp0 0 1 r
        have ha0 : init.1 0 0 r ≠ 0 := fun ha ↦ by simp [ha] at h00
        exact (mul_eq_zero.mp h01).resolve_left ha0
    | succ k ih =>
      set s := bmdAlsIter X init.1 init.2.1 init.2.2 k
      let B' := bmdUpdateB X s.1 s.2.2
      let C' := bmdUpdateC X s.1 B'
      have hB1 : ∀ j : Fin 2, B' 1 j 0 = 0 := fun j ↦ by
        have hM : matBlock s.1 s.2.2 1 j = 0 := by ext r t; simp [Subsingleton.elim t 0, ih.1 r]
        exact congrFun (pinv_mulVec_eq_zero_of_eq_zero hM _) 0
      have hBi1 : ∀ i : Fin 2, B' i 1 0 = 0 := fun i ↦ by
        have hM : matBlock s.1 s.2.2 i 1 = 0 := by ext r t; simp [Subsingleton.elim t 0, ih.2 r]
        exact congrFun (pinv_mulVec_eq_zero_of_eq_zero hM _) 0
      have hC' : ∀ r : Fin 2, C' 0 1 r = 0 := fun r ↦ by
        dsimp only [C']; rw [bmdUpdateC_def, transpose3Sq_apply]
        have hM : matBlock (transpose3 B') (transpose3 s.1) 1 r = 0 := by
          ext i t; simp [Subsingleton.elim t 0, hBi1 i]
        exact congrFun (pinv_mulVec_eq_zero_of_eq_zero hM _) 0
      have hA' : ∀ r : Fin 2, bmdUpdateA X B' C' 1 0 r = 0 := fun r ↦ by
        rw [bmdUpdateA_def, transpose3_apply]
        have hM : matBlock (transpose3Sq C') (transpose3Sq B') r 1 = 0 := by
          ext j t; simp [Subsingleton.elim t 0, hB1 j]
        exact congrFun (pinv_mulVec_eq_zero_of_eq_zero hM _) 0
      exact ⟨hA', hC'⟩
  refine ⟨X, hX_ne, hbm, hmfr, hXS_pos, fun k ↦ ?_⟩
  set s := bmdAlsIter X init.1 init.2.1 init.2.2 k
  have hz0 : s.1 1 0 0 = 0 := (hzero_iter k).1 0
  have hz1 : s.1 1 0 1 = 0 := (hzero_iter k).1 1
  have hge2 : 2 ≤ frobNormSq3 (X - bmp s.1 s.2.1 s.2.2) := by
    rw [frobNormSq3_def]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i ↦ ∑ j : Fin 2, ∑ r : Fin 2, ‖(X - bmp s.1 s.2.1 s.2.2) i j r‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ (1 : Fin 2)))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j ↦ ∑ r : Fin 2, ‖(X - bmp s.1 s.2.1 s.2.2) 1 j r‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 2)))
    simp only [Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, Real.norm_eq_abs, sq_abs, X, bmp_apply,
      Fin.sum_univ_one, hz0, hz1, zero_mul, sub_zero, one_ne_zero, and_self, ↓reduceIte]
    norm_num
  have hge_norm : frobNorm3 (X - S) ≤ frobNorm3 (X - bmp s.1 s.2.1 s.2.2) := by
    rw [frobNorm3_def, frobNorm3_def, hXS_eq2]; exact Real.sqrt_le_sqrt hge2
  have heq := le_antisymm (frobNorm3_bmdAlsIter_ssSvdInit_le_chain X 1 k).1 hge_norm
  exact ⟨heq, by rw [heq]; exact lt_irrefl _⟩

private def strictChainTensor : Tensor3 2 2 2 ℝ :=
  fun i j r ↦ if r = 0 then (if i = j then 3 else 1)
    else (if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0)

private theorem sos_m0_bound {a b c d : ℝ} (hdet : a * d = b * c) :
    4 ≤ (3 - a) ^ 2 + (1 - b) ^ 2 + (1 - c) ^ 2 + (3 - d) ^ 2 ∧
      ((3 - a) ^ 2 + (1 - b) ^ 2 + (1 - c) ^ 2 + (3 - d) ^ 2 ≤ 4 →
        a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2) := by
  let u := (a + b + c + d) / 2
  let v := (a - b + c - d) / 2
  let w := (a + b - c - d) / 2
  let z := (a - b - c + d) / 2
  have hid : ((3 - a) ^ 2 + (1 - b) ^ 2 + (1 - c) ^ 2 + (3 - d) ^ 2) - 4 =
      ((u - 4) + z / 2) ^ 2 + (3 / 4) * z ^ 2 + (v - w / 2) ^ 2 + (3 / 4) * w ^ 2 -
        (a * d - b * c) := by dsimp [u, v, w, z]; ring
  rw [sub_eq_zero.mpr hdet, sub_zero] at hid
  have hge : 4 ≤ (3 - a) ^ 2 + (1 - b) ^ 2 + (1 - c) ^ 2 + (3 - d) ^ 2 := by
    linarith [sq_nonneg ((u - 4) + z / 2), sq_nonneg z, sq_nonneg (v - w / 2), sq_nonneg w]
  refine ⟨hge, fun hle ↦ ?_⟩
  have hz0 : z = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg ((u - 4) + z / 2), sq_nonneg (v - w / 2), sq_nonneg w]) (sq_nonneg z))
  have hw0 : w = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg ((u - 4) + z / 2), sq_nonneg z, sq_nonneg (v - w / 2)]) (sq_nonneg w))
  have hu4 : (u - 4) + z / 2 = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg z, sq_nonneg (v - w / 2), sq_nonneg w]) (sq_nonneg _))
  have hv0 : v - w / 2 = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg ((u - 4) + z / 2), sq_nonneg z, sq_nonneg w]) (sq_nonneg _))
  dsimp [u, v, w, z] at hz0 hw0 hu4 hv0
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem six_le_lateral_of_orth {c s' : ℝ} (hunit : s' ^ 2 + c ^ 2 = 1)
    (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (h₀ : -s' * a₀ + c * b₀ = 0) (h₁ : -s' * a₁ + c * b₁ = 0)
    (h₂ : -s' * a₂ + c * b₂ = 0) (h₃ : -s' * a₃ + c * b₃ = 0) :
    6 ≤ ((3 - a₀) ^ 2 + (1 - b₀) ^ 2) + ((1 - a₁) ^ 2 + (3 - b₁) ^ 2) +
        ((2 - a₂) ^ 2 + (0 - b₂) ^ 2) + ((0 - a₃) ^ 2 + (1 - b₃) ^ 2) := by
  have hrow : ∀ (x y a b : ℝ), -s' * a + c * b = 0 →
      (-s' * x + c * y) ^ 2 ≤ (x - a) ^ 2 + (y - b) ^ 2 := fun x y a b hab ↦ by
    have hcs : ((x - a) ^ 2 + (y - b) ^ 2) * (s' ^ 2 + c ^ 2) -
        (-s' * x + c * y - (-s' * a + c * b)) ^ 2 =
        (c * (x - a) + s' * (y - b)) ^ 2 := by ring
    rw [hunit, mul_one, hab, sub_zero] at hcs
    linarith [sq_nonneg (c * (x - a) + s' * (y - b))]
  have hsum : (-s' * 3 + c * 1) ^ 2 + (-s' * 1 + c * 3) ^ 2 +
      (-s' * 2 + c * 0) ^ 2 + (-s' * 0 + c * 1) ^ 2 =
      6 * (s' ^ 2 + c ^ 2) + 2 * (2 * s' - (3 / 2) * c) ^ 2 + (1 / 2) * c ^ 2 := by ring
  rw [hunit, mul_one] at hsum
  linarith [hrow 3 1 a₀ b₀ h₀, hrow 1 3 a₁ b₁ h₁, hrow 2 0 a₂ b₂ h₂, hrow 0 1 a₃ b₃ h₃,
    sq_nonneg (2 * s' - (3 / 2) * c), sq_nonneg c]

private theorem exists_orth_of_rank_le_one {L : Matrix (Fin (2 * 2)) (Fin 2) ℝ}
    (hL_rank : L.rank ≤ 1) :
    ∃ c s' : ℝ, s' ^ 2 + c ^ 2 = 1 ∧ ∀ q : Fin (2 * 2), -s' * L q 0 + c * L q 1 = 0 := by
  by_cases hcol0 : ∀ q : Fin (2 * 2), L q 0 = 0
  · exact ⟨0, 1, by norm_num, fun q ↦ by simp [hcol0 q]⟩
  · push Not at hcol0
    obtain ⟨q₀, hq₀⟩ := hcol0
    let N := Real.sqrt (L q₀ 0 ^ 2 + L q₀ 1 ^ 2)
    have hN_sq : 0 < L q₀ 0 ^ 2 + L q₀ 1 ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hq₀) (sq_nonneg _)
    refine ⟨L q₀ 0 / N, L q₀ 1 / N, ?_, fun q ↦ ?_⟩
    · rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hN_sq.le, add_comm, div_self hN_sq.ne']
    · let P : Matrix (Fin 2) (Fin (2 * 2)) ℝ :=
        Matrix.of fun i s ↦ if s = (if i = 0 then q₀ else q) then 1 else 0
      have hPL_rank : (P * L).rank ≤ 1 := (Matrix.rank_mul_le_right P L).trans hL_rank
      have hminor := det_eq_zero_of_rank_le_one hPL_rank
      have hPL_val : ∀ (i j : Fin 2), (P * L) i j = L (if i = 0 then q₀ else q) j := fun i j ↦ by
        rw [Matrix.mul_apply, Finset.sum_eq_single (if i = 0 then q₀ else q)]
        · simp [P]
        · intro s _ hs; simp [P, hs]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [hPL_val 0 0, hPL_val 1 1, hPL_val 0 1, hPL_val 1 0] at hminor
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hminor
      have hnum : -(L q₀ 1) * L q 0 + L q₀ 0 * L q 1 = 0 := by linarith
      calc -(L q₀ 1 / N) * L q 0 + (L q₀ 0 / N) * L q 1
          = (-(L q₀ 1) * L q 0 + L q₀ 0 * L q 1) / N := by ring
        _ = 0 := by rw [hnum, zero_div]

private theorem six_le_frob_sub_of_orth (L : Matrix (Fin (2 * 2)) (Fin 2) ℝ) {c s' : ℝ}
    (hunit : s' ^ 2 + c ^ 2 = 1) (horth_q : ∀ q : Fin (2 * 2), -s' * L q 0 + c * L q 1 = 0) :
    6 ≤ ‖lateralUnfold strictChainTensor - L‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two]
  rw [← Equiv.sum_comp (colMajorEquiv 2 2), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply, lateralUnfold_colMajorEquiv,
    Real.norm_eq_abs, sq_abs, strictChainTensor, one_ne_zero, zero_ne_one, and_self, and_false,
    false_and, ↓reduceIte]
  let q00 := colMajorEquiv 2 2 (0, 0)
  let q10 := colMajorEquiv 2 2 (1, 0)
  let q01 := colMajorEquiv 2 2 (0, 1)
  let q11 := colMajorEquiv 2 2 (1, 1)
  have h6 := six_le_lateral_of_orth hunit
    (L q00 0) (L q00 1) (L q10 0) (L q10 1) (L q01 0) (L q01 1) (L q11 0) (L q11 1)
    (horth_q q00) (horth_q q10) (horth_q q01) (horth_q q11)
  dsimp only [q00, q10, q01, q11] at h6
  linarith

/-- Strict three-level Frobenius error hierarchy witness: there exists a `2 × 2 × 2` real tensor
`X` such that at target rank `ℓ = 1` and after `k = 1` sweep of BMD-ALS initialized from
`ssSvdInit X 1`, both links of the hierarchy hold with strict inequality:
`frobNorm3 (X - bmp s.1 s.2.1 s.2.2) < frobNorm3 (X - slicewiseSVDApprox X 1) <
  ‖lateralUnfold X - (lateralUnfold X).truncatedSVD 1‖`. -/
theorem exists_frobNorm3_bmdAlsIter_ssSvdInit_lt_chain :
    ∃ X : Tensor3 2 2 2 ℝ,
      let init := ssSvdInit X 1
      let s := bmdAlsIter X init.1 init.2.1 init.2.2 1
      frobNorm3 (X - bmp s.1 s.2.1 s.2.2) < frobNorm3 (X - slicewiseSVDApprox X 1) ∧
        frobNorm3 (X - slicewiseSVDApprox X 1) <
          ‖lateralUnfold X - (lateralUnfold X).truncatedSVD 1‖ := by
  refine ⟨strictChainTensor, ?_⟩
  let X := strictChainTensor
  let S := slicewiseSVDApprox X 1
  have hS_rank : ∀ r : Fin 2, (frontalMat S r).rank ≤ 1 := fun r ↦ by
    have hfac : frontalMat S r = slicewiseW X 1 r * (slicewiseV X 1 r)ᵀ := by
      ext i j; simp [S, slicewiseSVDApprox_eq_bmp, bmp_apply, Matrix.mul_apply]
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using (slicewiseW X 1 r).rank_le_card_width)
  have hdet0 := det_eq_zero_of_rank_le_one (hS_rank 0)
  have hdet1 := det_eq_zero_of_rank_le_one (hS_rank 1)
  simp only [frontalMat_apply] at hdet0 hdet1
  let Y : Tensor3 2 2 2 ℝ := fun i j r ↦
    if r = 0 then 2 else if i = 0 ∧ j = 0 then 2 else 0
  have hY_rank : ∀ r : Fin 2, (frontalMat Y r).rank ≤ 1 := fun r ↦ by
    fin_cases r
    · change (frontalMat Y 0).rank ≤ 1
      let u : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
      let v : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
      have hf : frontalMat Y 0 = u * vᵀ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Y, u, v, Matrix.mul_apply]
      rw [hf]; exact (Matrix.rank_mul_le_left _ _).trans (by simpa using u.rank_le_card_width)
    · change (frontalMat Y 1).rank ≤ 1
      let u : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 2 else 0
      let v : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 1 else 0
      have hf : frontalMat Y 1 = u * vᵀ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Y, u, v, Matrix.mul_apply]
      rw [hf]; exact (Matrix.rank_mul_le_left _ _).trans (by simpa using u.rank_le_card_width)
  have hXY_sq : frobNormSq3 (X - Y) = 5 := by
    rw [frobNormSq3_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, Real.norm_eq_abs, sq_abs, X,
      strictChainTensor, Y, one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]
    norm_num
  have hXS_le5 : frobNormSq3 (X - S) ≤ 5 := by
    have hle := frobNorm3_sub_slicewiseSVDApprox_le_of_rank_le X hY_rank
    have hsq := pow_le_pow_left₀ (frobNorm3_nonneg _) hle 2
    rw [frobNorm3_sq, frobNorm3_sq, hXY_sq] at hsq
    exact hsq
  have hXS_expand : frobNormSq3 (X - S) =
      ((3 - S 0 0 0) ^ 2 + (1 - S 0 1 0) ^ 2 + (1 - S 1 0 0) ^ 2 + (3 - S 1 1 0) ^ 2) +
      ((2 - S 0 0 1) ^ 2 + S 0 1 1 ^ 2 + S 1 0 1 ^ 2 + (1 - S 1 1 1) ^ 2) := by
    rw [frobNormSq3_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, Real.norm_eq_abs, sq_abs, X,
      strictChainTensor, one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]
    ring
  have hm0 := sos_m0_bound hdet0
  have hm1 := sos_m1_bound hdet1
  have hXS_eq5 : frobNormSq3 (X - S) = 5 := le_antisymm hXS_le5 (by linarith [hm0.1, hm1.1])
  have hS0 := hm0.2 (by linarith [hm1.1])
  have hS1 := hm1.2 (by linarith [hm0.1])
  have hS_val : S = Y := by
    ext i j r; fin_cases i <;> fin_cases j <;> fin_cases r <;>
      simp [Y, hS0.1, hS0.2.1, hS0.2.2.1, hS0.2.2.2, hS1.1, hS1.2.1, hS1.2.2.1, hS1.2.2.2]
  let Btest : Tensor3 2 2 1 ℝ := fun i j _ ↦
    if i = 0 ∧ j = 0 then 5 / 4 else if i = 1 ∧ j = 1 then 3 / 2 else 1 / 2
  have hbmp_Btest : bmp (ssSvdInit X 1).1 Btest (ssSvdInit X 1).2.2 =
      fun i j r ↦ Btest i j 0 * Y i j r := by
    ext i j r
    have hinit_bmp := congr_fun (congr_fun (congr_fun (bmp_ssSvdInit X 1) i) j) r
    change bmp (ssSvdInit X 1).1 (ones3 2 2 1 ℝ) (ssSvdInit X 1).2.2 i j r = S i j r at hinit_bmp
    rw [hS_val] at hinit_bmp
    simp only [bmp_apply, Fin.sum_univ_one, ones3_apply] at hinit_bmp ⊢
    calc (ssSvdInit X 1).1 i 0 r * Btest i j 0 * (ssSvdInit X 1).2.2 0 j r
        = Btest i j 0 * ((ssSvdInit X 1).1 i 0 r * 1 * (ssSvdInit X 1).2.2 0 j r) := by ring
      _ = Btest i j 0 * Y i j r := by rw [hinit_bmp]
  have htest_cost : bmdObj X (ssSvdInit X 1).1 Btest (ssSvdInit X 1).2.2 = 3 / 2 := by
    rw [bmdObj_def, hbmp_Btest, frobNormSq3_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, Real.norm_eq_abs, sq_abs, X,
      strictChainTensor, Btest, Y, one_ne_zero, zero_ne_one, and_self, and_false, false_and,
      ↓reduceIte]
    norm_num
  have hals_le : (let init := ssSvdInit X 1
      let s := bmdAlsIter X init.1 init.2.1 init.2.2 1
      bmdObj X s.1 s.2.1 s.2.2) ≤ 3 / 2 := by
    let init := ssSvdInit X 1
    have hm := bmdAlsStep_monotonic_chain X init.1 init.2.1 init.2.2
    exact hm.1.trans (hm.2.1.trans ((bmdObj_bmdUpdateB_le X init.1 Btest init.2.2).trans_eq
      htest_cost))
  obtain ⟨c, s', hunit, horth_q⟩ :=
    exists_orth_of_rank_le_one (Matrix.rank_truncatedSVD_le (lateralUnfold X) 1)
  have hlat_sq : 6 ≤ ‖lateralUnfold X - (lateralUnfold X).truncatedSVD 1‖ ^ 2 :=
    six_le_frob_sub_of_orth _ hunit horth_q
  refine ⟨?_, ?_⟩
  · rw [frobNorm3_def, frobNorm3_def]
    refine Real.sqrt_lt_sqrt (frobNormSq3_nonneg _) ?_
    change frobNormSq3 (X - bmp _ _ _) < frobNormSq3 (X - S)
    rw [← bmdObj_def, hXS_eq5]
    exact hals_le.trans_lt (by norm_num)
  · have h5 : frobNorm3 (X - S) = Real.sqrt 5 := by rw [frobNorm3_def, hXS_eq5]
    change frobNorm3 (X - S) < ‖lateralUnfold X - (lateralUnfold X).truncatedSVD 1‖
    rw [h5, ← Real.sqrt_sq (norm_nonneg (lateralUnfold X - (lateralUnfold X).truncatedSVD 1))]
    exact Real.sqrt_lt_sqrt (by norm_num) (lt_of_lt_of_le (by norm_num) hlat_sq)

/-- The relative reconstruction error `bmdRelativeError X (bmp A^k B^k C^k)` along unregularized
`BMD-ALS_{SVD}` is monotonically non-increasing in the iteration count `k`. -/
theorem bmdRelativeError_bmdAlsIter_ssSvdInit_antitone (X : Tensor3 m p n ℝ) (ℓ : ℕ) :
    let init := ssSvdInit X ℓ
    Antitone (fun k ↦
      let s := bmdAlsIter X init.1 init.2.1 init.2.2 k
      bmdRelativeError X (bmp s.1 s.2.1 s.2.2)) := by
  intro init k₁ k₂ hk
  have hobj := antitone_bmdObj_bmdAlsIter X init.1 init.2.1 init.2.2 hk
  dsimp only at hobj ⊢
  rw [bmdObj_def, bmdObj_def] at hobj
  rw [bmdRelativeError_def, bmdRelativeError_def]
  exact div_le_div_of_nonneg_right
    (by rw [frobNorm3_def, frobNorm3_def]; exact Real.sqrt_le_sqrt hobj) (frobNorm3_nonneg X)

end SSSVDInitChain

/-! ### End-to-End `BMD-ALS_{SVD}` Regularized Convergence on Generative Surveillance Videos -/

section GenerativeRegALSPipeline

variable {m p n : ℕ}

/-- Packed Euclidean initial parameter vector `ω₀ ∈ RegParamSpace m p n ℓ` for regularized
`BMD-ALS_{SVD}` from `(slice2bmdA (slicewiseW T ℓ), ones3 m p ℓ ℝ, slice2bmdC (slicewiseV T ℓ))`. -/
noncomputable def ssSvdRegInit (T : Tensor3 m p n ℝ) (ℓ : ℕ) : RegParamSpace m p n ℓ :=
  regPack (slice2bmdA (slicewiseW T ℓ)) (ones3 m p ℓ ℝ) (slice2bmdC (slicewiseV T ℓ))

/-- Definitional formula for `ssSvdRegInit`. -/
theorem ssSvdRegInit_def (T : Tensor3 m p n ℝ) (ℓ : ℕ) :
    ssSvdRegInit T ℓ =
      regPack (slice2bmdA (slicewiseW T ℓ)) (ones3 m p ℓ ℝ) (slice2bmdC (slicewiseV T ℓ)) := rfl

/-- Unpacking `ssSvdRegInit T ℓ` and taking `bmp` recovers `slicewiseSVDApprox T ℓ`. -/
@[simp] theorem bmp_regUnpack_ssSvdRegInit (T : Tensor3 m p n ℝ) (ℓ : ℕ) :
    bmp (regUnpackA (ssSvdRegInit T ℓ)) (regUnpackB (ssSvdRegInit T ℓ))
      (regUnpackC (ssSvdRegInit T ℓ)) = slicewiseSVDApprox T ℓ := by
  rw [ssSvdRegInit_def, regUnpackA_regPack, regUnpackB_regPack, regUnpackC_regPack]
  exact (slicewiseSVDApprox_eq_bmp T ℓ).symm

/-- End-to-end `BMD-ALS_{SVD}` pipeline theorem for the two-object generative surveillance video
model: for any background image `X`, foreground intensities `α₁`, `α₂`, trajectories `(I₁, J₁)` and
`(I₂, J₂)`, target rank `ℓ + 1`, and positive regularization weights `(∀ t, 0 < lam t)`, `0 < β`,
`0 < γ`, the tensor `T := genTwoObjVideoTensor X α₁ α₂ I₁ J₁ I₂ J₂` has BM-rank at most `3`, and
the SS-SVD-initialized regularized ALS sequence
`ω := regAlsIterParam T lam β γ (ssSvdRegInit T (ℓ + 1))` starts at `slicewiseSVDApprox T (ℓ + 1)`,
has summable step lengths, and converges to a critical point `ωStar` whose unpacked BMD splits into
a BM-rank-`≤ 1` background tensor plus a BM-rank-`≤ ℓ` foreground tensor. -/
theorem genTwoObjVideo_regAls_ssSvd_convergence (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ)
    (I₁ : Fin p → Finset (Fin m)) (J₁ : Fin p → Finset (Fin n))
    (I₂ : Fin p → Finset (Fin m)) (J₂ : Fin p → Finset (Fin n)) (ℓ : ℕ)
    {lam : Fin (ℓ + 1) → ℝ} (hlam : ∀ t, 0 < lam t) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    let T := genTwoObjVideoTensor X α₁ α₂ I₁ J₁ I₂ J₂
    let ω := regAlsIterParam T lam β γ (ssSvdRegInit T (ℓ + 1))
    bmRank T ≤ 3 ∧
      bmp (regUnpackA (ω 0)) (regUnpackB (ω 0)) (regUnpackC (ω 0)) =
        slicewiseSVDApprox T (ℓ + 1) ∧
      Summable (fun k ↦ ‖ω (k + 1) - ω k‖) ∧
      ∃ ωStar : RegParamSpace m p n (ℓ + 1),
        Tendsto ω atTop (𝓝 ωStar) ∧
        gradient (regParamObj T lam β γ) ωStar = 0 ∧
        fderiv ℝ (regParamObj T lam β γ) ωStar = 0 ∧
        let AStar := regUnpackA ωStar
        let BStar := regUnpackB ωStar
        let CStar := regUnpackC ωStar
        bmp AStar BStar CStar = bmdBg AStar BStar CStar + bmdFg AStar BStar CStar ∧
          bmRank (bmdBg AStar BStar CStar) ≤ 1 ∧
          bmRank (bmdFg AStar BStar CStar) ≤ ℓ := by
  intro T ω
  have hinit :
      bmp (regUnpackA (ω 0)) (regUnpackB (ω 0)) (regUnpackC (ω 0)) =
        slicewiseSVDApprox T (ℓ + 1) := by
    dsimp only [ω]; rw [regAlsIterParam_zero, bmp_regUnpack_ssSvdRegInit]
  obtain ⟨hsumm, ωStar, hlim, hgrad, hfderiv, _⟩ :=
    regAlsIterParam_converges_to_critical_point T hlam hβ hγ (ssSvdRegInit T (ℓ + 1))
  exact ⟨bmRank_genTwoObjVideoTensor_le_three X α₁ α₂ I₁ J₁ I₂ J₂, hinit, hsumm, ωStar, hlim,
     hgrad, hfderiv, bmp_eq_bmdBg_add_bmdFg _ _ _, bmRank_bmdBg_le_one _ _ _,
     bmRank_bmdFg_le _ _ _⟩

/-- Concrete `3 × 3 × 3` two-object moving-foreground surveillance video witness instantiating the
full `BMD-ALS_{SVD}` pipeline with disjoint object trajectories, `T ≠ 0`, `1 < bmRank T ≤ 3`, and
regularization weights `lam = ![1 / 100, 1]`, `β = γ = 1`. -/
theorem exists_twoObjVideo_regAls_ssSvd_convergence :
    ∃ (X : Matrix (Fin 3) (Fin 3) ℝ) (α₁ α₂ : ℝ)
      (I₁ : Fin 3 → Finset (Fin 3)) (J₁ : Fin 3 → Finset (Fin 3))
      (I₂ : Fin 3 → Finset (Fin 3)) (J₂ : Fin 3 → Finset (Fin 3)),
      (∀ k, Disjoint (I₁ k ×ˢ J₁ k) (I₂ k ×ˢ J₂ k)) ∧
      let T := genTwoObjVideoTensor X α₁ α₂ I₁ J₁ I₂ J₂
      let lam : Fin 2 → ℝ := ![1 / 100, 1]
      let ω := regAlsIterParam T lam 1 1 (ssSvdRegInit T 2)
      T ≠ 0 ∧ 1 < bmRank T ∧ bmRank T ≤ 3 ∧
        bmp (regUnpackA (ω 0)) (regUnpackB (ω 0)) (regUnpackC (ω 0)) = slicewiseSVDApprox T 2 ∧
        Summable (fun k ↦ ‖ω (k + 1) - ω k‖) ∧
        ∃ ωStar : RegParamSpace 3 3 3 2,
          Tendsto ω atTop (𝓝 ωStar) ∧
          gradient (regParamObj T lam 1 1) ωStar = 0 ∧
          fderiv ℝ (regParamObj T lam 1 1) ωStar = 0 := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := onesMat 3 3 ℝ
  let I₁ : Fin 3 → Finset (Fin 3) := fun _ ↦ {0}
  let J₁ : Fin 3 → Finset (Fin 3) := fun k ↦ {k}
  let I₂ : Fin 3 → Finset (Fin 3) := fun _ ↦ {2}
  let J₂ : Fin 3 → Finset (Fin 3) := fun k ↦ {k}
  refine ⟨X, 2, 3, I₁, J₁, I₂, J₂, ?_, ?_⟩
  · intro k
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [I₁, I₂, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    have h02 : (0 : Fin 3) = 2 := hp₁.1.symm.trans hp₂.1
    omega
  · dsimp only
    let T := genTwoObjVideoTensor X 2 3 I₁ J₁ I₂ J₂
    let lam : Fin 2 → ℝ := ![1 / 100, 1]
    have hlam : ∀ t : Fin 2, 0 < lam t := fun t ↦ by fin_cases t <;> norm_num [lam]
    have hdisj : ∀ k : Fin 3, Disjoint (I₁ k ×ˢ J₁ k) (I₂ k ×ˢ J₂ k) := fun k ↦ by
      rw [Finset.disjoint_left]; intro p hp₁ hp₂
      simp only [I₁, I₂, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      have h02 : (0 : Fin 3) = 2 := hp₁.1.symm.trans hp₂.1; omega
    have hT000 : T 0 0 0 = 2 := by
      dsimp [T]; rw [genTwoObjVideoTensor_apply X 2 3 hdisj]; simp [I₁, J₁]
    have hT011 : T 0 1 1 = 2 := by
      dsimp [T]; rw [genTwoObjVideoTensor_apply X 2 3 hdisj]; simp [I₁, J₁]
    have hT001 : T 0 0 1 = 1 := by
      dsimp [T]; rw [genTwoObjVideoTensor_apply X 2 3 hdisj]; simp [I₁, J₁, I₂, J₂, X]
    have hT010 : T 0 1 0 = 1 := by
      dsimp [T]; rw [genTwoObjVideoTensor_apply X 2 3 hdisj]; simp [I₁, J₁, I₂, J₂, X]
    have hT101 : T 1 0 1 = 1 := by
      dsimp [T]; rw [genTwoObjVideoTensor_apply X 2 3 hdisj]; simp [I₁, J₁, I₂, J₂, X]
    have hT110 : T 1 1 0 = 1 := by
      dsimp [T]; rw [genTwoObjVideoTensor_apply X 2 3 hdisj]; simp [I₁, J₁, I₂, J₂, X]
    have hT100 : T 1 0 0 = 1 := by
      dsimp [T]; rw [genTwoObjVideoTensor_apply X 2 3 hdisj]; simp [I₁, J₁, I₂, J₂, X]
    have hT111 : T 1 1 1 = 1 := by
      dsimp [T]; rw [genTwoObjVideoTensor_apply X 2 3 hdisj]; simp [I₁, J₁, I₂, J₂, X]
    have hne0 : T ≠ 0 := fun h0 ↦ by
      have h := congrFun (congrFun (congrFun h0 0) 0) 0; rw [hT000] at h; norm_num at h
    have hgt1 : 1 < bmRank T := by
      by_contra hle1; push Not at hle1
      obtain ⟨A, B, C, hEq⟩ := bmRank_le_iff.mp hle1
      have hv : ∀ i j k : Fin 3, T i j k = A i 0 k * B i j 0 * C 0 j k := fun i j k ↦ by
        simpa [bmp_apply] using congrFun (congrFun (congrFun hEq i) j) k
      have hid :
          T 0 0 0 * T 0 1 1 * T 1 0 1 * T 1 1 0 = T 0 0 1 * T 0 1 0 * T 1 0 0 * T 1 1 1 := by
        rw [hv 0 0 0, hv 0 1 1, hv 1 0 1, hv 1 1 0, hv 0 0 1, hv 0 1 0, hv 1 0 0, hv 1 1 1]; ring
      rw [hT000, hT011, hT101, hT110, hT001, hT010, hT100, hT111] at hid
      norm_num at hid
    obtain ⟨hle3, hinit, hsumm, ωStar, hlim, hgrad, hfderiv, _⟩ :=
      genTwoObjVideo_regAls_ssSvd_convergence X 2 3 I₁ J₁ I₂ J₂ 1 hlam one_pos one_pos
    exact ⟨hne0, hgt1, hle3, hinit, hsumm, ωStar, hlim, hgrad, hfderiv⟩

end GenerativeRegALSPipeline

end Papers.arxiv_2306_09201
