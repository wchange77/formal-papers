module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pumiao Yan, Jiwon Jeong, Naomi Sagan,
   Tsachy Weissman, "Universal Discrete Filtering With Lookahead or Delay", arXiv:2501.10609,
   https://arxiv.org/abs/2501.10609, DOI: https://doi.org/10.1109/tit.2025.3633236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Discrete Memoryless Channel Matrices, Bayes Estimators, and Probability Vectors

Core finite-alphabet channel, posterior, Bayes estimator, probability-vector, and discrete
memoryless channel (DMC) definitions and basic API lemmas for `arXiv:2501.10609`.

## Main declarations

- **Channel matrices & inverse-transpose**: `Papers.arxiv_2501_10609.IsChannelMatrix`,
  `Papers.arxiv_2501_10609.IsInvertibleChannel`, `Papers.arxiv_2501_10609.invTranspose`,
  `Papers.arxiv_2501_10609.invTransposeMax`, `Papers.arxiv_2501_10609.channelConstC1`,
  `Papers.arxiv_2501_10609.channelConstC2`, `Papers.arxiv_2501_10609.channelConstC3`,
  `Papers.arxiv_2501_10609.l1_invTranspose_mulVec_sub_le`.
- **Posterior & Bayes**: `Papers.arxiv_2501_10609.channelPosterior`,
  `Papers.arxiv_2501_10609.bayesEstimator`, `Papers.arxiv_2501_10609.lossMax`,
  `Papers.arxiv_2501_10609.channelBayesEstimator`,
  `Papers.arxiv_2501_10609.bayes_score_sub_le_lossMax_mul_l1`.
- **Probability vectors & DMC models**: `Papers.arxiv_2501_10609.probVec`,
  `Papers.arxiv_2501_10609.condProbVec`, `Papers.arxiv_2501_10609.IsDMCPair`,
  `Papers.arxiv_2501_10609.IsDMCSeq`, `Papers.arxiv_2501_10609.IsDMCProcess`,
  `Papers.arxiv_2501_10609.integral_comp_eq_sum`,
  `Papers.arxiv_2501_10609.integral_eq_sum_cond_fiber`.

## Source correspondence

Corresponds to `main.tex` Section II (Eqs. (1)–(4)), Section III, Section V,
and Appendix A (`\label{lem:Bayes_bound}`, constants $C_1(\Pi), C_2(\Pi), C_3(\Pi)$).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2501_10609

/-! ### 1. Channel matrices and inverse-transpose calculus -/

section ChannelMatrix

/-- A DMC matrix `M : Matrix AX AZ ℝ` has nonnegative entries and unit row sums. -/
class IsChannelMatrix {AX AZ : Type*} [Fintype AZ] (M : Matrix AX AZ ℝ) : Prop where
  /-- Every transition probability entry is nonnegative. -/
  entry_nonneg : ∀ x z, 0 ≤ M x z
  /-- Every row of transition probabilities sums to `1`. -/
  row_sum_eq_one : ∀ x, ∑ z : AZ, M x z = 1

/-- Every entry of a channel matrix is at most `1`. -/
lemma IsChannelMatrix.entry_le_one {AX AZ : Type*} [Fintype AZ] {M : Matrix AX AZ ℝ}
    [IsChannelMatrix M] (x : AX) (z : AZ) : M x z ≤ 1 := by
  rw [← IsChannelMatrix.row_sum_eq_one (M := M) x]
  exact Finset.single_le_sum (fun z' _ ↦ IsChannelMatrix.entry_nonneg x z') (Finset.mem_univ z)

/-- Absolute value of a channel matrix entry equals the entry itself. -/
@[simp] lemma IsChannelMatrix.abs_entry_eq {AX AZ : Type*} [Fintype AZ] {M : Matrix AX AZ ℝ}
    [IsChannelMatrix M] (x : AX) (z : AZ) : |M x z| = M x z :=
  abs_of_nonneg (IsChannelMatrix.entry_nonneg x z)

/-- The sum of all absolute entries of a channel matrix equals `|AX|`. -/
theorem sum_col_l1_eq_card {AX AZ : Type*} [Fintype AX] [Fintype AZ] (M : Matrix AX AZ ℝ)
    [IsChannelMatrix M] : ∑ z : AZ, ∑ x : AX, |M x z| = (Fintype.card AX : ℝ) := by
  rw [Finset.sum_comm]
  simp [IsChannelMatrix.row_sum_eq_one]

/-- An invertible channel matrix is a channel matrix whose transpose is a bijection on vectors. -/
class IsInvertibleChannel {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (M : Matrix AX AZ ℝ) : Prop extends IsChannelMatrix M where
  /-- Multiplication by `Mᵀ` defines a linear bijection `(AX → ℝ) → (AZ → ℝ)`. -/
  bijective_mulVec_transpose : Function.Bijective (Matrix.mulVecLin Mᵀ)

/-- A square channel matrix that is a matrix unit is an `IsInvertibleChannel`. -/
lemma IsInvertibleChannel.of_isUnit {A : Type*} [Fintype A] [DecidableEq A]
    {M : Matrix A A ℝ} [IsChannelMatrix M] (h : IsUnit M) : IsInvertibleChannel M where
  bijective_mulVec_transpose := by
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp h
    refine ⟨fun v₁ v₂ hv ↦ ?_, fun w ↦ ⟨(M⁻¹)ᵀ.mulVec w, ?_⟩⟩
    · simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv M hdet] using congrArg (Matrix.mulVecLin (M⁻¹)ᵀ) hv
    · simp [Matrix.mulVec_transpose, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hdet]

/-- For an invertible channel, the input and output alphabets have the same cardinality. -/
theorem IsInvertibleChannel.card_eq {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    {M : Matrix AX AZ ℝ} [IsInvertibleChannel M] : Fintype.card AX = Fintype.card AZ := by
  let e : (AX → ℝ) ≃ₗ[ℝ] (AZ → ℝ) := LinearEquiv.ofBijective (Matrix.mulVecLin Mᵀ)
    (IsInvertibleChannel.bijective_mulVec_transpose (M := M))
  simpa [Module.finrank_fintype_fun_eq_card] using e.finrank_eq

/-- Inverse-transpose matrix $\Pi^{-\top}$ of `M` when `Mᵀ.mulVecLin` is bijective (`0` else). -/
noncomputable def invTranspose {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (M : Matrix AX AZ ℝ) : Matrix AX AZ ℝ := by
  classical
  exact if h : Function.Bijective (Matrix.mulVecLin Mᵀ) then
    LinearMap.toMatrix (Pi.basisFun ℝ AZ) (Pi.basisFun ℝ AX)
      (LinearEquiv.ofBijective (Matrix.mulVecLin Mᵀ) h).symm.toLinearMap
  else 0

private lemma mulVec_toMatrix_pi_basisFun {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (f : (n → ℝ) →ₗ[ℝ] (m → ℝ)) (w : n → ℝ) :
    (LinearMap.toMatrix (Pi.basisFun ℝ n) (Pi.basisFun ℝ m) f).mulVec w = f w := by
  have hrep : ((Pi.basisFun ℝ n).repr w : n → ℝ) = w := by
    ext j
    exact Pi.basisFun_repr ℝ n w j
  have hmv := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ n) (Pi.basisFun ℝ m) f w
  rw [hrep] at hmv
  ext i
  exact (congrFun hmv i).trans (Pi.basisFun_repr ℝ m (f w) i)

/-- Definitional characterization of `invTranspose M` under bijectivity of `Mᵀ.mulVecLin`. -/
lemma invTranspose_def {AX AZ : Type*} [Fintype AX] [Fintype AZ] [DecidableEq AZ]
    {M : Matrix AX AZ ℝ} (h : Function.Bijective (Matrix.mulVecLin Mᵀ)) :
    invTranspose M = LinearMap.toMatrix (Pi.basisFun ℝ AZ) (Pi.basisFun ℝ AX)
      (LinearEquiv.ofBijective (Matrix.mulVecLin Mᵀ) h).symm.toLinearMap := by
  unfold invTranspose
  split_ifs
  convert rfl

private lemma invTranspose_mulVec_eq_symm {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    {M : Matrix AX AZ ℝ} (h : Function.Bijective (Matrix.mulVecLin Mᵀ)) (w : AZ → ℝ) :
    (invTranspose M).mulVec w = (LinearEquiv.ofBijective (Matrix.mulVecLin Mᵀ) h).symm w := by
  classical
  rw [invTranspose_def h]
  exact mulVec_toMatrix_pi_basisFun _ w

/-- Left-inverse vector action $(\Pi^{-\top})(\Pi^\top v) = v$ for an invertible channel. -/
theorem invTranspose_mulVec_transpose_mulVec {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    {M : Matrix AX AZ ℝ} [IsInvertibleChannel M] (v : AX → ℝ) :
    (invTranspose M).mulVec (Mᵀ.mulVec v) = v := by
  have h := IsInvertibleChannel.bijective_mulVec_transpose (M := M)
  rw [invTranspose_mulVec_eq_symm h]
  exact (LinearEquiv.ofBijective (Matrix.mulVecLin Mᵀ) h).symm_apply_apply v

/-- Right-inverse vector action $\Pi^\top (\Pi^{-\top} w) = w$ for an invertible channel. -/
theorem transpose_mulVec_invTranspose_mulVec {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    {M : Matrix AX AZ ℝ} [IsInvertibleChannel M] (w : AZ → ℝ) :
    Mᵀ.mulVec ((invTranspose M).mulVec w) = w := by
  have h := IsInvertibleChannel.bijective_mulVec_transpose (M := M)
  rw [invTranspose_mulVec_eq_symm h]
  exact (LinearEquiv.ofBijective (Matrix.mulVecLin Mᵀ) h).apply_symm_apply w

/-- Equivalence characterization $\Pi^\top p_X = p_Z \iff p_X = \Pi^{-\top} p_Z$. -/
@[simp] theorem mulVec_transpose_eq_iff {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    {M : Matrix AX AZ ℝ} [IsInvertibleChannel M] {pX : AX → ℝ} {pZ : AZ → ℝ} :
    Mᵀ.mulVec pX = pZ ↔ pX = (invTranspose M).mulVec pZ :=
  ⟨fun h ↦ by rw [← h, invTranspose_mulVec_transpose_mulVec],
   fun h ↦ by rw [h, transpose_mulVec_invTranspose_mulVec]⟩

/-- Column-orthogonality normalization $\sum_{x} \Pi(x, z)\,\Pi^{-\top}(x, z) = 1$. -/
@[simp] theorem sum_mul_invTranspose_col {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    {M : Matrix AX AZ ℝ} [IsInvertibleChannel M] (z : AZ) :
    ∑ x : AX, M x z * invTranspose M x z = 1 := by
  classical
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
    congrFun (transpose_mulVec_invTranspose_mulVec (M := M) (Pi.single z (1 : ℝ))) z

/-- For a square invertible matrix `M`, `invTranspose M = (M⁻¹)ᵀ`. -/
@[simp] theorem invTranspose_eq_transpose_inv {A : Type*} [Fintype A] [DecidableEq A]
    {M : Matrix A A ℝ} (h : IsUnit M) : invTranspose M = (M⁻¹)ᵀ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp h
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hmul' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hbij : Function.Bijective (Matrix.mulVecLin Mᵀ) :=
    ⟨fun _ _ hv ↦ by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose,
        Matrix.vecMul_vecMul, hmul'] using congrArg (Matrix.mulVecLin (M⁻¹)ᵀ) hv,
     fun w ↦ ⟨(M⁻¹)ᵀ.mulVec w, by simp [Matrix.mulVec_transpose, Matrix.vecMul_vecMul, hmul]⟩⟩
  ext i j
  have hcol := congrFun (invTranspose_mulVec_eq_symm hbij (Pi.single j (1 : ℝ))) i
  have hsymm : (LinearEquiv.ofBijective (Matrix.mulVecLin Mᵀ) hbij).symm (Pi.single j (1 : ℝ)) =
      (M⁻¹)ᵀ.mulVec (Pi.single j (1 : ℝ)) := by
    let he := LinearEquiv.ofBijective (Matrix.mulVecLin Mᵀ) hbij
    apply he.injective
    change he (he.symm (Pi.single j (1 : ℝ))) = he ((M⁻¹)ᵀ.mulVec (Pi.single j (1 : ℝ)))
    rw [he.apply_symm_apply]
    change Pi.single j 1 = Mᵀ.mulVec ((M⁻¹)ᵀ.mulVec (Pi.single j 1))
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hmul, Matrix.transpose_one, Matrix.one_mulVec]
  rw [hsymm] at hcol
  simpa [Matrix.mulVec_single_one] using hcol

/-- Maximum absolute entry $|\Pi^{-\top}|_{\max}$ of `invTranspose M`. -/
noncomputable def invTransposeMax {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (M : Matrix AX AZ ℝ) : ℝ := sSup (Set.range fun p : AX × AZ ↦ |invTranspose M p.1 p.2|)

/-- Definitional unfolding of `invTransposeMax`. -/
lemma invTransposeMax_def {AX AZ : Type*} [Fintype AX] [Fintype AZ] (M : Matrix AX AZ ℝ) :
    invTransposeMax M = sSup (Set.range fun p : AX × AZ ↦ |invTranspose M p.1 p.2|) := by
  unfold invTransposeMax
  rfl

/-- `invTransposeMax M` is nonnegative. -/
lemma invTransposeMax_nonneg {AX AZ : Type*} [Fintype AX] [Fintype AZ] (M : Matrix AX AZ ℝ) :
    0 ≤ invTransposeMax M := by
  by_cases hne : Nonempty (AX × AZ)
  · obtain ⟨p⟩ := hne
    exact (abs_nonneg _).trans (le_csSup (Set.finite_range _).bddAbove ⟨p, rfl⟩)
  · rw [invTransposeMax_def, Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hne), Real.sSup_empty]

/-- Every entry `|invTranspose M x z|` is bounded by `invTransposeMax M`. -/
lemma abs_invTranspose_le_invTransposeMax {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (M : Matrix AX AZ ℝ) (x : AX) (z : AZ) : |invTranspose M x z| ≤ invTransposeMax M :=
  le_csSup (Set.finite_range _).bddAbove ⟨(x, z), rfl⟩

/-- Column lower bound $1 \le |\Pi^{-\top}|_{\max} \sum_x |\Pi(x, z)|$ for an invertible channel. -/
theorem one_le_invTransposeMax_mul_col_sum {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    {M : Matrix AX AZ ℝ} [IsInvertibleChannel M] (z : AZ) :
    1 ≤ invTransposeMax M * ∑ x : AX, |M x z| := by
  calc (1 : ℝ) = ∑ x : AX, M x z * invTranspose M x z :=
        (sum_mul_invTranspose_col (M := M) z).symm
    _ ≤ ∑ x : AX, |M x z| * |invTranspose M x z| := by
        simpa only [abs_mul] using
          Finset.sum_le_sum fun x _ ↦ le_abs_self (M x z * invTranspose M x z)
    _ ≤ ∑ x : AX, |M x z| * invTransposeMax M := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (abs_invTranspose_le_invTransposeMax M x z) (abs_nonneg _)
    _ = invTransposeMax M * ∑ x : AX, |M x z| := by rw [← Finset.sum_mul, mul_comm]

/-- Channel constant $C_1(\Pi) = |\Pi^{-\top}|_{\max} \cdot |\mathcal{A}_X|$. -/
noncomputable def channelConstC1 {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (M : Matrix AX AZ ℝ) : ℝ := invTransposeMax M * (Fintype.card AX : ℝ)

/-- Definitional unfolding of `channelConstC1`. -/
lemma channelConstC1_def {AX AZ : Type*} [Fintype AX] [Fintype AZ] (M : Matrix AX AZ ℝ) :
    channelConstC1 M = invTransposeMax M * (Fintype.card AX : ℝ) := by
  unfold channelConstC1
  rfl

/-- `channelConstC1 M` is nonnegative. -/
lemma channelConstC1_nonneg {AX AZ : Type*} [Fintype AX] [Fintype AZ] (M : Matrix AX AZ ℝ) :
    0 ≤ channelConstC1 M := mul_nonneg (invTransposeMax_nonneg M) (Nat.cast_nonneg _)

/-- Row-wise $\ell_1$ bound on $(\Pi^{-\top}) \Delta$. -/
theorem abs_sum_invTranspose_mul_le {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (M : Matrix AX AZ ℝ) (x : AX) (Δ : AZ → ℝ) :
    |∑ z : AZ, invTranspose M x z * Δ z| ≤ invTransposeMax M * ∑ z : AZ, |Δ z| := by
  calc |∑ z : AZ, invTranspose M x z * Δ z|
      ≤ ∑ z : AZ, |invTranspose M x z| * |Δ z| := by
        simpa only [abs_mul] using
          Finset.abs_sum_le_sum_abs (fun z ↦ invTranspose M x z * Δ z) Finset.univ
    _ ≤ ∑ z : AZ, invTransposeMax M * |Δ z| := Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_right (abs_invTranspose_le_invTransposeMax M x z) (abs_nonneg _)
    _ = invTransposeMax M * ∑ z : AZ, |Δ z| := by rw [← Finset.mul_sum]

/-- $\ell_1$ contraction bound $\|\Pi^{-\top}(q_1 - q_2)\|_1 \le C_1(\Pi) \|q_1 - q_2\|_1$. -/
theorem l1_invTranspose_mulVec_sub_le {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (M : Matrix AX AZ ℝ) (q₁ q₂ : AZ → ℝ) :
    ∑ x : AX, |(invTranspose M).mulVec q₁ x - (invTranspose M).mulVec q₂ x| ≤
      channelConstC1 M * ∑ z : AZ, |q₁ z - q₂ z| := by
  calc ∑ x : AX, |(invTranspose M).mulVec q₁ x - (invTranspose M).mulVec q₂ x|
      ≤ ∑ _ : AX, invTransposeMax M * ∑ z : AZ, |q₁ z - q₂ z| := Finset.sum_le_sum fun x _ ↦ by
        rw [show (invTranspose M).mulVec q₁ x - (invTranspose M).mulVec q₂ x =
          ∑ z : AZ, invTranspose M x z * (q₁ z - q₂ z) by
          simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]]
        exact abs_sum_invTranspose_mul_le M x (fun z ↦ q₁ z - q₂ z)
    _ = channelConstC1 M * ∑ z : AZ, |q₁ z - q₂ z| := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, channelConstC1_def]
        ring

/-- Channel constant $C_2(\Pi) = 3\sqrt{2}\,|\Pi^{-\top}|_{\max}\,|\mathcal{A}_X|$. -/
noncomputable def channelConstC2 {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (M : Matrix AX AZ ℝ) : ℝ := 3 * Real.sqrt 2 * invTransposeMax M * (Fintype.card AX : ℝ)

/-- Definitional unfolding of `channelConstC2`. -/
lemma channelConstC2_def {AX AZ : Type*} [Fintype AX] [Fintype AZ] (M : Matrix AX AZ ℝ) :
    channelConstC2 M = 3 * Real.sqrt 2 * invTransposeMax M * (Fintype.card AX : ℝ) := by
  unfold channelConstC2
  rfl

/-- `channelConstC2 M` is nonnegative. -/
lemma channelConstC2_nonneg {AX AZ : Type*} [Fintype AX] [Fintype AZ] (M : Matrix AX AZ ℝ) :
    0 ≤ channelConstC2 M :=
  mul_nonneg (mul_nonneg (by positivity) (invTransposeMax_nonneg M)) (Nat.cast_nonneg _)

/-- Channel constant $C_3(\Pi) = |\Pi^{-\top}|_{\max}\,|\mathcal{A}_X|\,2^{|\mathcal{A}_Z|}
\sqrt{\pi / 2}$. -/
noncomputable def channelConstC3 {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (M : Matrix AX AZ ℝ) : ℝ :=
  invTransposeMax M * (Fintype.card AX : ℝ) * (2 : ℝ) ^ Fintype.card AZ * Real.sqrt (Real.pi / 2)

/-- Definitional unfolding of `channelConstC3`. -/
lemma channelConstC3_def {AX AZ : Type*} [Fintype AX] [Fintype AZ] (M : Matrix AX AZ ℝ) :
    channelConstC3 M = invTransposeMax M * (Fintype.card AX : ℝ) * (2 : ℝ) ^ Fintype.card AZ *
      Real.sqrt (Real.pi / 2) := by
  unfold channelConstC3
  rfl

/-- `channelConstC3 M` is nonnegative. -/
lemma channelConstC3_nonneg {AX AZ : Type*} [Fintype AX] [Fintype AZ] (M : Matrix AX AZ ℝ) :
    0 ≤ channelConstC3 M :=
  mul_nonneg (mul_nonneg (mul_nonneg (invTransposeMax_nonneg M) (Nat.cast_nonneg _))
    (by positivity)) (Real.sqrt_nonneg _)

end ChannelMatrix

/-! ### 2. Channel posterior map F(q, Π, z) and Bayes estimator -/

section PosteriorAndBayes

private lemma choose_eq_of_iff {α : Type*} {p q : α → Prop} (hp : ∃ a, p a) (hq : ∃ a, q a)
    (hpq : ∀ a, p a ↔ q a) : hp.choose = hq.choose := by
  have h : p = q := funext fun a ↦ propext (hpq a)
  subst h
  rfl

/-- Channel posterior map $F(q, \Pi, z)(x) = \Pi(x, z)\, (\Pi^{-\top} q)(x) / q(z)$. -/
noncomputable def channelPosterior {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (q : AZ → ℝ) (M : Matrix AX AZ ℝ) (z : AZ) : AX → ℝ :=
  fun x ↦ (M x z * (invTranspose M).mulVec q x) / q z

/-- Definitional unfolding of `channelPosterior`. -/
lemma channelPosterior_def {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (q : AZ → ℝ) (M : Matrix AX AZ ℝ) (z : AZ) :
    channelPosterior q M z = fun x ↦ (M x z * (invTranspose M).mulVec q x) / q z := by
  unfold channelPosterior
  rfl

/-- Pointwise formula for `channelPosterior q M z x`. -/
@[simp, grind =] lemma channelPosterior_apply {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    (q : AZ → ℝ) (M : Matrix AX AZ ℝ) (z : AZ) (x : AX) :
    channelPosterior q M z x = (M x z * (invTranspose M).mulVec q x) / q z := by
  unfold channelPosterior
  rfl

/-- When `q z ≠ 0`, `channelPosterior q M z` sums to `1` over `x : AX`. -/
theorem sum_channelPosterior_eq_one {AX AZ : Type*} [Fintype AX] [Fintype AZ]
    {M : Matrix AX AZ ℝ} [IsInvertibleChannel M] {q : AZ → ℝ} {z : AZ} (hqz : q z ≠ 0) :
    ∑ x : AX, channelPosterior q M z x = 1 := by
  simp_rw [channelPosterior_apply, ← Finset.sum_div]
  have hnum : ∑ x : AX, M x z * (invTranspose M).mulVec q x = q z := by
    simpa [Matrix.mulVec, dotProduct] using
      congrFun (transpose_mulVec_invTranspose_mulVec (M := M) q) z
  rw [hnum, div_self hqz]

/-- Bayes optimal estimator $\hat{X}_B(v) \in \arg\min_{\hat{x}} \sum_x \Lambda(x, \hat{x})
v(x)$. -/
noncomputable def bayesEstimator {AX AHat : Type*} [Fintype AX] [Fintype AHat] [Nonempty AHat]
    (Λ : AX → AHat → ℝ) (v : AX → ℝ) : AHat := by
  classical
  exact (Finset.univ.exists_min_image (fun xHat : AHat ↦ ∑ x : AX, Λ x xHat * v x)
    Finset.univ_nonempty).choose

/-- Definitional unfolding of `bayesEstimator`. -/
lemma bayesEstimator_def {AX AHat : Type*} [Fintype AX] [Fintype AHat] [Nonempty AHat]
    (Λ : AX → AHat → ℝ) (v : AX → ℝ) :
    bayesEstimator Λ v = (Finset.univ.exists_min_image
      (fun xHat : AHat ↦ ∑ x : AX, Λ x xHat * v x) Finset.univ_nonempty).choose := by
  unfold bayesEstimator
  rfl

/-- Optimality property of `bayesEstimator Λ v`. -/
theorem bayesEstimator_le {AX AHat : Type*} [Fintype AX] [Fintype AHat] [Nonempty AHat]
    (Λ : AX → AHat → ℝ) (v : AX → ℝ) (xHat : AHat) :
    ∑ x : AX, Λ x (bayesEstimator Λ v) * v x ≤ ∑ x : AX, Λ x xHat * v x :=
  (Finset.univ.exists_min_image (fun y : AHat ↦ ∑ x : AX, Λ x y * v x)
    Finset.univ_nonempty).choose_spec.2 xHat (Finset.mem_univ xHat)

/-- Positive scalar homogeneity $\hat{X}_B(c v) = \hat{X}_B(v)$ for `0 < c`. -/
theorem bayesEstimator_smul_of_pos {AX AHat : Type*} [Fintype AX] [Fintype AHat] [Nonempty AHat]
    (Λ : AX → AHat → ℝ) (v : AX → ℝ) {c : ℝ} (hc : 0 < c) :
    bayesEstimator Λ (c • v) = bayesEstimator Λ v := by
  unfold bayesEstimator
  refine choose_eq_of_iff _ _ fun xHat ↦ ?_
  simp only [Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
  refine forall₂_congr fun y _ ↦ ?_
  simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum, mul_le_mul_iff_right₀ hc]

/-- Positive division invariance $\hat{X}_B(v / c) = \hat{X}_B(v)$ for `0 < c`. -/
theorem bayesEstimator_div_of_pos {AX AHat : Type*} [Fintype AX] [Fintype AHat] [Nonempty AHat]
    (Λ : AX → AHat → ℝ) (v : AX → ℝ) {c : ℝ} (hc : 0 < c) :
    bayesEstimator Λ (fun x ↦ v x / c) = bayesEstimator Λ v := by
  rw [show (fun x ↦ v x / c) = c⁻¹ • v by ext x; simp [div_eq_inv_mul]]
  exact bayesEstimator_smul_of_pos Λ v (inv_pos.mpr hc)

/-- Maximum loss $\Lambda_{\max} = \sup_{(x, \hat{x})} \Lambda(x, \hat{x})$. -/
noncomputable def lossMax {AX AHat : Type*} (Λ : AX → AHat → ℝ) : ℝ :=
  sSup (Set.range fun p : AX × AHat ↦ Λ p.1 p.2)

/-- Definitional unfolding of `lossMax`. -/
lemma lossMax_def {AX AHat : Type*} (Λ : AX → AHat → ℝ) :
    lossMax Λ = sSup (Set.range fun p : AX × AHat ↦ Λ p.1 p.2) := by
  unfold lossMax
  rfl

/-- Every loss value `Λ x xHat` is bounded above by `lossMax Λ`. -/
lemma le_lossMax {AX AHat : Type*} [Finite AX] [Finite AHat] (Λ : AX → AHat → ℝ)
    (x : AX) (xHat : AHat) : Λ x xHat ≤ lossMax Λ :=
  le_csSup (Set.finite_range _).bddAbove ⟨(x, xHat), rfl⟩

/-- `lossMax Λ` is nonnegative when `Λ` is nonnegative. -/
lemma lossMax_nonneg {AX AHat : Type*} [Finite AX] [Finite AHat] {Λ : AX → AHat → ℝ}
    (hΛ : ∀ x xHat, 0 ≤ Λ x xHat) : 0 ≤ lossMax Λ := by
  by_cases hne : Nonempty (AX × AHat)
  · obtain ⟨⟨x, xHat⟩⟩ := hne
    exact (hΛ x xHat).trans (le_lossMax Λ x xHat)
  · rw [lossMax_def, Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hne), Real.sSup_empty]

/-- Difference of two loss entries is bounded by `lossMax Λ` when `Λ` is nonnegative. -/
lemma abs_sub_le_lossMax {AX AHat : Type*} [Finite AX] [Finite AHat] {Λ : AX → AHat → ℝ}
    (hΛ : ∀ x xHat, 0 ≤ Λ x xHat) (x : AX) (xHat₁ xHat₂ : AHat) :
    |Λ x xHat₁ - Λ x xHat₂| ≤ lossMax Λ :=
  abs_sub_le_iff.mpr ⟨by linarith [hΛ x xHat₂, le_lossMax Λ x xHat₁],
    by linarith [hΛ x xHat₁, le_lossMax Λ x xHat₂]⟩

/-- Channel Bayes estimator $\hat{X}_B(F(q, \Pi, z))$. -/
noncomputable def channelBayesEstimator {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (q : AZ → ℝ) (z : AZ) : AHat := bayesEstimator Λ (channelPosterior q M z)

/-- Definitional unfolding of `channelBayesEstimator`. -/
lemma channelBayesEstimator_def {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ] [Fintype AHat]
    [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ) (q : AZ → ℝ) (z : AZ) :
    channelBayesEstimator Λ M q z = bayesEstimator Λ (channelPosterior q M z) := by
  unfold channelBayesEstimator
  rfl

/-- Evaluation equation for `channelBayesEstimator`. -/
@[simp, grind =] lemma channelBayesEstimator_apply {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    (q : AZ → ℝ) (z : AZ) :
    channelBayesEstimator Λ M q z = bayesEstimator Λ (channelPosterior q M z) := by
  unfold channelBayesEstimator
  rfl

/-- When `0 < q z`, the denominator cancels in `channelBayesEstimator`. -/
theorem channelBayesEstimator_eq_bayesEstimator_mul {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    {q : AZ → ℝ} {z : AZ} (hqz : 0 < q z) :
    channelBayesEstimator Λ M q z =
      bayesEstimator Λ (fun x ↦ M x z * (invTranspose M).mulVec q x) := by
  rw [channelBayesEstimator_apply, channelPosterior_def]
  exact bayesEstimator_div_of_pos Λ _ hqz

/-- Perturbation bound for the Bayes estimator:
$\lambda_{\hat{X}_B(v_2)}^\top v_1 - \lambda_{\hat{X}_B(v_1)}^\top v_1 \le
\Lambda_{\max} \|v_1 - v_2\|_1$. -/
theorem bayes_score_sub_le_lossMax_mul_l1 {AX AHat : Type*} [Fintype AX] [Fintype AHat]
    [Nonempty AHat] {Λ : AX → AHat → ℝ} (hΛ : ∀ x xHat, 0 ≤ Λ x xHat) (v₁ v₂ : AX → ℝ) :
    ∑ x : AX, Λ x (bayesEstimator Λ v₂) * v₁ x - ∑ x : AX, Λ x (bayesEstimator Λ v₁) * v₁ x ≤
      lossMax Λ * ∑ x : AX, |v₁ x - v₂ x| := by
  have hmin := sub_nonpos.mpr (bayesEstimator_le Λ v₂ (bayesEstimator Λ v₁))
  calc ∑ x : AX, Λ x (bayesEstimator Λ v₂) * v₁ x - ∑ x : AX, Λ x (bayesEstimator Λ v₁) * v₁ x
      ≤ ∑ x : AX, (Λ x (bayesEstimator Λ v₂) - Λ x (bayesEstimator Λ v₁)) * (v₁ x - v₂ x) := by
        simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
        linarith
    _ ≤ ∑ x : AX, |Λ x (bayesEstimator Λ v₂) - Λ x (bayesEstimator Λ v₁)| * |v₁ x - v₂ x| := by
        simpa only [abs_mul] using
          Finset.sum_le_sum fun x _ ↦ le_abs_self ((Λ x _ - Λ x _) * (v₁ x - v₂ x))
    _ ≤ ∑ x : AX, lossMax Λ * |v₁ x - v₂ x| := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_right
          (abs_sub_le_lossMax hΛ x (bayesEstimator Λ v₂) (bayesEstimator Λ v₁)) (abs_nonneg _)
    _ = lossMax Λ * ∑ x : AX, |v₁ x - v₂ x| := by rw [← Finset.mul_sum]

end PosteriorAndBayes

/-! ### 3. Probability vectors, expectations, and discrete memoryless channels -/

section ProbabilityVectorsAndDMC

/-- Real-valued probability vector $a \mapsto \mu(\{X = a\})$ of a random variable `X`. -/
noncomputable def probVec {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → α) :
    α → ℝ := fun a ↦ μ.real {ω | X ω = a}

/-- Definitional unfolding of `probVec`. -/
lemma probVec_def {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → α) :
    probVec μ X = fun a ↦ μ.real {ω | X ω = a} := by
  unfold probVec
  rfl

/-- Pointwise evaluation of `probVec`. -/
@[simp, grind =] lemma probVec_apply {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → α) (a : α) : probVec μ X a = μ.real {ω | X ω = a} := by
  unfold probVec
  rfl

/-- `probVec` entries are nonnegative. -/
lemma probVec_nonneg {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → α) (a : α) :
    0 ≤ probVec μ X a := measureReal_nonneg

/-- `probVec` entries are at most `1` under a probability measure. -/
lemma probVec_le_one {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (a : α) : probVec μ X a ≤ 1 := measureReal_le_one

/-- `probVec μ X` sums to `1` for an a.e.-measurable finite-valued random variable. -/
theorem sum_probVec_eq_one {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α}
    (hX : AEMeasurable X μ) : ∑ a : α, probVec μ X a = 1 := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset α) (fun a ↦ {ω | X ω = a}) :=
    fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
  rw [← probReal_univ (μ := μ), show (Set.univ : Set Ω) = ⋃ a ∈ Finset.univ, {ω | X ω = a} by
    ext ω; simp]
  exact (measureReal_biUnion_finset₀ hdisj.aedisjoint fun a _ ↦
    hX.nullMeasurable (measurableSet_singleton a)).symm

/-- Joint `probVec μ (X, Y)` vanishes at `(a, b)` when `μ.real {Y = b} = 0`. -/
lemma probVec_pair_eq_zero_of_snd {Ω α β : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (X : Ω → α) (Y : Ω → β) {b : β}
    (hb : μ.real {ω | Y ω = b} = 0) (a : α) :
    probVec μ (fun ω ↦ (X ω, Y ω)) (a, b) = 0 :=
  le_antisymm ((measureReal_mono fun _ h ↦ by
    simp only [Set.mem_ofPred_eq, Prod.ext_iff] at h; exact h.2).trans_eq hb) measureReal_nonneg

/-- Real-valued conditional probability vector $a \mapsto \mu(X = a \mid Y = b)$ (`0` if
$\mu(Y = b) = 0$). -/
noncomputable def condProbVec {Ω α β : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → α) (Y : Ω → β) (b : β) : α → ℝ :=
  fun a ↦ μ.real {ω | X ω = a ∧ Y ω = b} / μ.real {ω | Y ω = b}

/-- Definitional unfolding of `condProbVec`. -/
lemma condProbVec_def {Ω α β : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → α) (Y : Ω → β) (b : β) :
    condProbVec μ X Y b = fun a ↦ μ.real {ω | X ω = a ∧ Y ω = b} / μ.real {ω | Y ω = b} := by
  unfold condProbVec
  rfl

/-- Pointwise evaluation of `condProbVec`. -/
@[simp, grind =] lemma condProbVec_apply {Ω α β : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → α) (Y : Ω → β) (b : β) (a : α) :
    condProbVec μ X Y b a = μ.real {ω | X ω = a ∧ Y ω = b} / μ.real {ω | Y ω = b} := by
  unfold condProbVec
  rfl

/-- `condProbVec` entries are nonnegative. -/
lemma condProbVec_nonneg {Ω α β : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → α) (Y : Ω → β) (b : β) (a : α) : 0 ≤ condProbVec μ X Y b a :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- `condProbVec` entries are at most `1` under a finite measure. -/
lemma condProbVec_le_one {Ω α β : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → α) (Y : Ω → β) (b : β) (a : α) : condProbVec μ X Y b a ≤ 1 := by
  rw [condProbVec_apply]
  rcases eq_or_ne (μ.real {ω | Y ω = b}) 0 with hb | hb
  · simp [hb]
  · exact div_le_one_of_le₀ (measureReal_mono fun _ h ↦ h.2) measureReal_nonneg

/-- Conditional probability vector sums to `1` on every positive-probability fiber. -/
theorem sum_condProbVec_eq_one {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α}
    (hX : AEMeasurable X μ) {Y : Ω → β} {b : β} (hb : μ.real {ω | Y ω = b} ≠ 0) :
    ∑ a : α, condProbVec μ X Y b a = 1 := by
  simp_rw [condProbVec_apply, ← Finset.sum_div]
  let ν : Measure Ω := μ.restrict {ω | Y ω = b}
  have hmeas_X : ∀ a : α, NullMeasurableSet {ω | X ω = a} ν := fun a ↦
    (hX.nullMeasurable (measurableSet_singleton a)).mono_ac
      Measure.restrict_le_self.absolutelyContinuous
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset α) (fun a ↦ {ω | X ω = a}) :=
    fun _ _ _ _ hac ↦ Set.disjoint_left.mpr fun _ ha hc ↦ hac (ha.symm.trans hc)
  have hsum : ∑ a : α, ν.real {ω | X ω = a} = ν.real Set.univ := by
    rw [show (Set.univ : Set Ω) = ⋃ a ∈ Finset.univ, {ω | X ω = a} by ext ω; simp]
    exact (measureReal_biUnion_finset₀ hdisj.aedisjoint fun a _ ↦ hmeas_X a).symm
  simp_rw [fun a ↦ show μ.real {ω | X ω = a ∧ Y ω = b} = ν.real {ω | X ω = a} by
    rw [Measure.real, Measure.real, Measure.restrict_apply₀ (hmeas_X a)]; rfl]
  rw [hsum, show ν.real Set.univ = μ.real {ω | Y ω = b} by
    rw [Measure.real, Measure.real, Measure.restrict_apply_univ], div_self hb]

/-- Real-valued conditional measure of a null-measurable set `S` given event `E`. -/
lemma cond_real_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E S : Set Ω} (hS : NullMeasurableSet S μ) :
    (μ[|E]).real S = μ.real (E ∩ S) / μ.real E := by
  rw [Measure.real, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply₀ (hS.mono_ac Measure.restrict_le_self.absolutelyContinuous),
    ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm, div_eq_inv_mul, Measure.real,
    Measure.real]

/-- The `probVec` of `X` under conditioned measure `μ[|{Y = b}]` equals `condProbVec μ X Y b`. -/
lemma probVec_cond_eq_condProbVec {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} {X : Ω → α}
    (hX : AEMeasurable X μ) (Y : Ω → β) (b : β) :
    probVec (μ[|{ω | Y ω = b}]) X = condProbVec μ X Y b := by
  ext a
  have hS : NullMeasurableSet {ω | X ω = a} μ := hX.nullMeasurable (measurableSet_singleton a)
  rw [probVec_apply, condProbVec_apply, cond_real_of_nullMeasurable μ hS]
  congr 2
  ext ω
  simp [and_comm]

/-- Any real function composed with an a.e.-measurable finite-valued map is integrable. -/
lemma integrable_comp_of_aemeasurable {Ω γ : Type*} [MeasurableSpace Ω] [Finite γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : Ω → γ} (hφ : AEMeasurable φ μ) (f : γ → ℝ) : Integrable (fun ω ↦ f (φ ω)) μ :=
  (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable hφ).mp Integrable.of_finite

/-- Expectation of `f ∘ φ` over a finite measurable target equals the `probVec`-weighted sum. -/
theorem integral_comp_eq_sum {Ω γ : Type*} [MeasurableSpace Ω] [Fintype γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : Ω → γ} (hφ : AEMeasurable φ μ) (f : γ → ℝ) :
    ∫ ω, f (φ ω) ∂μ = ∑ y : γ, probVec μ φ y * f y := by
  rw [← integral_map hφ (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, probVec_apply, Measure.real,
    Measure.map_apply_of_aemeasurable hφ (measurableSet_singleton y)]
  rfl

private lemma measure_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (ν : ι → Measure Ω) (s : Finset ι) (E : Set Ω) : (∑ i ∈ s, ν i) E = ∑ i ∈ s, ν i E := by
  classical
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih => simp only [Finset.sum_cons, add_apply, ih]

/-- Law of total expectation over the fibers of an a.e.-measurable finite-valued variable `G`. -/
theorem integral_eq_sum_cond_fiber {Ω γ : Type*} [MeasurableSpace Ω] [Fintype γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : Ω → γ} (hG : AEMeasurable G μ) {f : Ω → ℝ} (hf : Integrable f μ) :
    ∫ ω, f ω ∂μ = ∑ y : γ, probVec μ G y * ∫ ω, f ω ∂(μ[|{ω | G ω = y}]) := by
  have hsum_meas : ∑ y : γ, μ {ω | G ω = y} • μ[|{ω | G ω = y}] = μ := by
    ext E hE
    rw [measure_finset_sum_apply]
    calc ∑ y : γ, (μ {ω | G ω = y} • μ[|{ω | G ω = y}]) E = ∑ y : γ, μ ({ω | G ω = y} ∩ E) :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [smul_apply, smul_eq_mul, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
              Measure.restrict_apply₀ hE.nullMeasurableSet, Set.inter_comm]
            rcases eq_or_ne (μ {ω | G ω = y}) 0 with hy0 | hy0
            · simp [hy0, measure_mono_null Set.inter_subset_left hy0]
            · rw [← mul_assoc, ENNReal.mul_inv_cancel hy0 (measure_ne_top μ _), one_mul]
      _ = μ E := by
          have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset γ) (fun y ↦ {ω | G ω = y} ∩ E) :=
            fun _ _ _ _ hy ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hy (h₁.1.symm.trans h₂.1)
          have huniv : (⋃ y ∈ (Finset.univ : Finset γ), {ω | G ω = y} ∩ E) = E := by ext ω; simp
          conv_rhs => rw [← huniv]
          exact (measure_biUnion_finset₀ hdisj.aedisjoint fun y _ ↦
            (hG.nullMeasurable (measurableSet_singleton y)).inter hE.nullMeasurableSet).symm
  conv_lhs => rw [← hsum_meas]
  rw [integral_finsetSum_measure fun y _ ↦ by
    rcases eq_or_ne (μ {ω | G ω = y}) 0 with hy0 | hy0
    · simp [hy0]
    · exact hf.mono_measure (by
        rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hy0 (measure_ne_top μ _),
          one_smul]
        exact Measure.restrict_le_self)]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [integral_smul_measure, probVec_apply, Measure.real, smul_eq_mul]

/-- Single-letter discrete memoryless channel (DMC) pair `(X, Z)` connected via channel `M`. -/
class IsDMCPair {Ω AX AZ : Type*} [MeasurableSpace Ω] [MeasurableSpace AX] [MeasurableSpace AZ]
    (μ : Measure Ω) (M : Matrix AX AZ ℝ) (X : Ω → AX) (Z : Ω → AZ) : Prop where
  /-- A.e. measurability of the clean symbol `X`. -/
  aemeasurable_X : AEMeasurable X μ
  /-- A.e. measurability of the noisy symbol `Z`. -/
  aemeasurable_Z : AEMeasurable Z μ
  /-- Joint mass factorization `μ.real {X = x ∧ Z = z} = μ.real {X = x} * M x z`. -/
  joint_prob : ∀ x z, μ.real {ω | X ω = x ∧ Z ω = z} = μ.real {ω | X ω = x} * M x z

/-- Finite-length DMC sequence $(X^n, Z^n)$ connected via channel `M`. -/
class IsDMCSeq {Ω AX AZ : Type*} {n : ℕ} [MeasurableSpace Ω] [MeasurableSpace AX]
    [MeasurableSpace AZ] (μ : Measure Ω) (M : Matrix AX AZ ℝ)
    (X : Fin n → Ω → AX) (Z : Fin n → Ω → AZ) : Prop where
  /-- Coordinatewise a.e. measurability of the clean sequence `X`. -/
  aemeasurable_X : ∀ t, AEMeasurable (X t) μ
  /-- Coordinatewise a.e. measurability of the noisy sequence `Z`. -/
  aemeasurable_Z : ∀ t, AEMeasurable (Z t) μ
  /-- Memoryless joint cylinder factorization across all `n` coordinates. -/
  joint_prob : ∀ (x : Fin n → AX) (z : Fin n → AZ),
    μ.real {ω | (∀ t, X t ω = x t) ∧ (∀ t, Z t ω = z t)} =
      μ.real {ω | ∀ t, X t ω = x t} * ∏ t : Fin n, M (x t) (z t)

/-- Infinite-horizon DMC process $(X, Z)$ connected via channel `M`. -/
class IsDMCProcess {Ω AX AZ : Type*} [MeasurableSpace Ω] [MeasurableSpace AX] [MeasurableSpace AZ]
    (μ : Measure Ω) (M : Matrix AX AZ ℝ) (X : ℕ → Ω → AX) (Z : ℕ → Ω → AZ) : Prop where
  /-- Coordinatewise a.e. measurability of the clean process `X`. -/
  aemeasurable_X : ∀ t, AEMeasurable (X t) μ
  /-- Coordinatewise a.e. measurability of the noisy process `Z`. -/
  aemeasurable_Z : ∀ t, AEMeasurable (Z t) μ
  /-- Memoryless joint cylinder factorization on every finite horizon `n`. -/
  joint_prob : ∀ (n : ℕ) (x : Fin n → AX) (z : Fin n → AZ),
    μ.real {ω | (∀ t : Fin n, X t.1 ω = x t) ∧ (∀ t : Fin n, Z t.1 ω = z t)} =
      μ.real {ω | ∀ t : Fin n, X t.1 ω = x t} * ∏ t : Fin n, M (x t) (z t)

/-- Restrict an infinite-horizon DMC process to any finite prefix `m`. -/
lemma IsDMCProcess.toIsDMCSeq {Ω AX AZ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace AX] [MeasurableSpace AZ] {μ : Measure Ω} {M : Matrix AX AZ ℝ}
    {X : ℕ → Ω → AX} {Z : ℕ → Ω → AZ} (h : IsDMCProcess μ M X Z) (m : ℕ) :
    IsDMCSeq μ M (fun t : Fin m ↦ X t.1) (fun t : Fin m ↦ Z t.1) where
  aemeasurable_X t := h.aemeasurable_X t.1
  aemeasurable_Z t := h.aemeasurable_Z t.1
  joint_prob := h.joint_prob m

/-- The cylinder `{ω | (fun i ↦ Y i ω) = v}` is null-measurable for coordinatewise
a.e.-measurable `Y`. -/
lemma nullMeasurable_pi_eq {Ω α : Type*} {m : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure Ω} {Y : Fin m → Ω → α} (hY : ∀ i, AEMeasurable (Y i) μ) (v : Fin m → α) :
    NullMeasurableSet {ω | (fun i ↦ Y i ω) = v} μ := by
  rw [show {ω | (fun i ↦ Y i ω) = v} = ⋂ i : Fin m, Y i ⁻¹' {v i} by ext ω; simp [funext_iff]]
  exact NullMeasurableSet.iInter fun i ↦ (hY i).nullMeasurable (measurableSet_singleton _)

/-- Distinct tuple fibers `{ω | (fun i ↦ Y i ω) = v}` are pairwise disjoint. -/
lemma pairwiseDisjoint_pi_eq {Ω α : Type*} {m : ℕ} (Y : Fin m → Ω → α) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin m → α)) (fun v ↦ {ω | (fun i ↦ Y i ω) = v}) := by
  intro v₁ _ v₂ _ hv
  rw [Function.onFun, Set.disjoint_left]
  intro ω h₁ h₂
  exact hv (h₁.symm.trans h₂)

end ProbabilityVectorsAndDMC

end Papers.arxiv_2501_10609
