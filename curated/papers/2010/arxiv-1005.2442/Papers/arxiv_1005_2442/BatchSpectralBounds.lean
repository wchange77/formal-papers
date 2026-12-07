module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilin Mo and Bruno Sinopoli, "Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations", arXiv:1005.2442 (v1), https://arxiv.org/abs/1005.2442v1. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1005_2442.BatchKalman

/-!
# Batch Spectral Bounds and Covariance Sandwich

Inverse and spectral Loewner bounds for `batchF`, positivity of
`batchTildeTGram`, and uniform Loewner equivalence between `intermittentRiccati` and
`(batchTildeTGram)⁻¹` in Mo–Sinopoli (`arXiv:1005.2442v1`,
Section V.A).

## Main declarations

All declarations live in `namespace Papers.arxiv_1005_2442`:

- `batchFInv`, `batchF_mul_batchFInv`, `batchFInv_mul_batchF`, `batchF_inv_eq`, `isUnit_batchF`,
  `posDef_batchF_mul_conjTranspose`, `batchF_mul_conjTranspose_bounds`, `lemma_bound`.
- `posDef_batchTildeTGram`, `batchGamma_mul_conjTranspose`, `batchG_mul_conjTranspose_le`,
  `batchNoiseCov_bounds`, `batchMaskedNoiseCov_bounds`,
  `intermittentRiccati_bounds_batchTildeTGram_inv`, `lemma_pseudoinv`.

## Source correspondence (`journal2009kalman.tex`)

- `\label{lemma:bound}` (448–455, 478–513): `batchFInv`–`lemma_bound`.
- `\label{lemma:pseudoinv}` (457–465, 515–542): `posDef_batchTildeTGram`–`lemma_pseudoinv`.

## Formalization Notes: None. -/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Matrix ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder

/-! ### 1. Loewner Order and Quadratic-Form Helpers -/

section Helpers

private lemma ofReal_nonneg_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 ≤ r) : (0 : 𝕜) ≤ r :=
  RCLike.nonneg_iff.mpr ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

private lemma ofReal_pos_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 < r) : (0 : 𝕜) < r :=
  RCLike.pos_iff.mpr ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

private lemma smul_one_le_smul_one_of_le {α 𝕜 : Type*} [DecidableEq α] [RCLike 𝕜] {a b : ℝ}
    (hab : a ≤ b) : (a : 𝕜) • (1 : Matrix α α 𝕜) ≤ (b : 𝕜) • (1 : Matrix α α 𝕜) := by
  rw [le_iff, ← sub_smul, ← RCLike.ofReal_sub]
  exact PosSemidef.one.smul (ofReal_nonneg_rclike (sub_nonneg.mpr hab))

private lemma mul_conj_le_mul_conj {α β 𝕜 : Type*} [Fintype α] [Finite β] [RCLike 𝕜]
    {A B : Matrix α α 𝕜} (hAB : A ≤ B) (M : Matrix β α 𝕜) : M * A * Mᴴ ≤ M * B * Mᴴ := by
  rw [le_iff]; simpa only [Matrix.mul_sub, Matrix.sub_mul] using hAB.mul_mul_conjTranspose_same M

private lemma mul_conj_le_mul_smul_one {α β 𝕜 : Type*} [Fintype α] [DecidableEq α] [Finite β]
    [DecidableEq β] [RCLike 𝕜] {A : Matrix α α 𝕜} {M : Matrix β α 𝕜} {a b : ℝ} (ha : 0 ≤ a)
    (hA : A ≤ (a : 𝕜) • 1) (hM : M * Mᴴ ≤ (b : 𝕜) • 1) :
    M * A * Mᴴ ≤ ((a * b : ℝ) : 𝕜) • 1 := by
  have h1 := mul_conj_le_mul_conj hA M; rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h1
  refine h1.trans ?_; rw [RCLike.ofReal_mul, ← smul_smul, le_iff, ← smul_sub]
  exact hM.smul (ofReal_nonneg_rclike ha)

private lemma conj_mul_le_conj_mul {α β 𝕜 : Type*} [Fintype α] [Finite β] [RCLike 𝕜]
    {A B : Matrix α α 𝕜} (hAB : A ≤ B) (T : Matrix α β 𝕜) : Tᴴ * A * T ≤ Tᴴ * B * T := by
  rw [le_iff]; simpa only [Matrix.mul_sub, Matrix.sub_mul] using hAB.conjTranspose_mul_mul_same T

private lemma inv_smul_posDef_of_pos {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [RCLike 𝕜]
    {M : Matrix α α 𝕜} (hM : M.PosDef) {c : ℝ} (hc : 0 < c) :
    ((c : 𝕜) • M)⁻¹ = ((c⁻¹ : ℝ) : 𝕜) • M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.ofReal_inv,
    mul_inv_cancel₀ (by simpa [map_eq_zero] using hc.ne'), one_smul,
    mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM.isUnit)]

private lemma re_dotProduct_star_self {α 𝕜 : Type*} [Fintype α] [RCLike 𝕜] (y : α → 𝕜) :
    RCLike.re (star y ⬝ᵥ y) = ∑ p : α, ‖y p‖ ^ 2 := by
  rw [dotProduct, map_sum]; refine Finset.sum_congr rfl fun p _ ↦ by
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]; simp

private lemma posSemidef_re_trace_nonneg {α 𝕜 : Type*} [Fintype α] [RCLike 𝕜]
    {M : Matrix α α 𝕜} (hM : M.PosSemidef) : 0 ≤ RCLike.re M.trace := by
  classical
  rw [hM.1.trace_eq_sum_eigenvalues, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hM.eigenvalues_nonneg i

private lemma smul_one_le_of_isHermitian {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [RCLike 𝕜]
    {M : Matrix α α 𝕜} (hM : M.IsHermitian) (c : ℝ)
    (hc : ∀ x : α → 𝕜, c * (∑ p : α, ‖x p‖ ^ 2) ≤ RCLike.re (star x ⬝ᵥ (M *ᵥ x))) :
    (c : 𝕜) • (1 : Matrix α α 𝕜) ≤ M := by
  have hS : ((c : 𝕜) • (1 : Matrix α α 𝕜)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, RCLike.conj_ofReal]
  rw [le_iff]; refine PosSemidef.of_dotProduct_mulVec_nonneg (hM.sub hS) fun x ↦
    RCLike.nonneg_iff.mpr ⟨by
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        map_sub, RCLike.re_ofReal_mul, re_dotProduct_star_self, sub_nonneg]; exact hc x, by
      rw [← RCLike.conj_eq_iff_im, ← RCLike.star_def]
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star,
        Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show star ((M - (c : 𝕜) • 1) i j) = (M - (c : 𝕜) • 1) j i by
        simpa [conjTranspose_apply] using congrFun (congrFun (hM.sub hS).eq j) i]; ring⟩

private lemma le_smul_one_of_isHermitian {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [RCLike 𝕜]
    {M : Matrix α α 𝕜} (hM : M.IsHermitian) (c : ℝ)
    (hc : ∀ x : α → 𝕜, RCLike.re (star x ⬝ᵥ (M *ᵥ x)) ≤ c * (∑ p : α, ‖x p‖ ^ 2)) :
    M ≤ (c : 𝕜) • (1 : Matrix α α 𝕜) := by
  have h := smul_one_le_of_isHermitian hM.neg (-c) fun x ↦ by
    simpa [neg_mulVec, dotProduct_neg, map_neg, neg_mul] using neg_le_neg (hc x)
  rwa [le_iff, RCLike.ofReal_neg, neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
    ← le_iff] at h

end Helpers

/-! ### 2. Explicit Inverse and Spectral Loewner Bounds for `batchF` -/

section BatchFInverseAndBounds

/-- Explicit two-diagonal inverse `F_k⁻¹` of `batchF A k`: block `(r, c)` is `A` on the diagonal
`c.1 = r.1`, `-1` on the first subdiagonal `r.1.1 = c.1.1 + 1`, and `0` elsewhere. -/
def batchFInv {n 𝕜 : Type*} [DecidableEq n] [Zero 𝕜] [One 𝕜] [Neg 𝕜]
    (A : Matrix n n 𝕜) (k : ℕ) : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) 𝕜 :=
  Matrix.of fun r c ↦ if c.1 = r.1 then A r.2 c.2
    else if r.1.1 = c.1.1 + 1 then -(1 : Matrix n n 𝕜) r.2 c.2 else 0

lemma batchFInv_def {n 𝕜 : Type*} [DecidableEq n] [Zero 𝕜] [One 𝕜] [Neg 𝕜]
    (A : Matrix n n 𝕜) (k : ℕ) : batchFInv A k = Matrix.of fun r c ↦ if c.1 = r.1
      then A r.2 c.2 else if r.1.1 = c.1.1 + 1 then -(1 : Matrix n n 𝕜) r.2 c.2 else 0 := rfl

@[simp, grind =] lemma batchFInv_apply {n 𝕜 : Type*} [DecidableEq n] [Zero 𝕜] [One 𝕜] [Neg 𝕜]
    (A : Matrix n n 𝕜) (k : ℕ) (r c : Fin (k + 1) × n) : batchFInv A k r c = if c.1 = r.1
      then A r.2 c.2 else if r.1.1 = c.1.1 + 1 then -(1 : Matrix n n 𝕜) r.2 c.2 else 0 := rfl

/-- Right-inverse identity `F_k * F_k⁻¹ = 1` for invertible `A`. -/
theorem batchF_mul_batchFInv {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (k : ℕ) : batchF A k * batchFInv A k = 1 := by
  have hAinvA : A⁻¹ * A = 1 := nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, batchF_apply, batchFInv_apply]
  by_cases hj : j.1 + 1 < k + 1
  · let j' : Fin (k + 1) := ⟨j.1 + 1, hj⟩
    have hne : j ≠ j' := fun h ↦ by have := congrArg Fin.val h; dsimp [j'] at this; omega
    rw [Finset.sum_eq_add_of_mem j j' (Finset.mem_univ _) (Finset.mem_univ _) hne fun l _ hl ↦ by
      simp [hl.1.symm, show l.1 ≠ j.1 + 1 from fun h ↦ hl.2 (Fin.ext h)]]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [not_le.mpr hij, show ¬ j' ≤ i by rw [Fin.le_def]; dsimp [j']; omega, hij.ne]
    · simpa only [le_rfl, ↓reduceIte, Nat.sub_self, zero_add, pow_one, zero_mul, add_zero,
        show ¬ j' ≤ i by rw [Fin.le_def]; dsimp [j']; omega, Finset.sum_const_zero,
        Matrix.mul_apply, Matrix.one_apply, Prod.mk.injEq, true_and] using
        congrFun (congrFun hAinvA a) b
    · simp only [hij.le, show j' ≤ i by rw [Fin.le_def]; exact hij, ↓reduceIte, hne,
        show j'.1 = j.1 + 1 from rfl]
      rw [show (∑ d : n, (A⁻¹ ^ (i.1 - j.1 + 1)) a d * A d b) = (A⁻¹ ^ (i.1 - j.1)) a b from by
          simpa only [Matrix.mul_apply] using congrFun (congrFun (show A⁻¹ ^ (i.1 - j.1 + 1) *
            A = A⁻¹ ^ (i.1 - j.1) by rw [pow_succ, Matrix.mul_assoc, hAinvA, Matrix.mul_one]) a) b,
        show (∑ d : n, (A⁻¹ ^ (i.1 - j'.1 + 1)) a d * (-(1 : Matrix n n 𝕜) d b)) =
          -(A⁻¹ ^ (i.1 - j.1)) a b from by
          rw [show i.1 - j'.1 + 1 = i.1 - j.1 by dsimp [j']; omega]; simp [Matrix.one_apply],
        add_neg_cancel, Matrix.one_apply, ite_eq_right_iff.mpr (by simp [hij.ne'])]
  · rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj.symm, show l.1 ≠ j.1 + 1 by omega])
      (by simp)]
    by_cases hij : i = j
    · subst hij; simpa only [le_rfl, ↓reduceIte, Nat.sub_self, zero_add, pow_one,
        Matrix.mul_apply, Matrix.one_apply, Prod.mk.injEq, true_and] using
        congrFun (congrFun hAinvA a) b
    · simp [show ¬ j ≤ i from by rw [Fin.le_def]; omega, hij]

/-- Left-inverse identity `F_k⁻¹ * F_k = 1` for invertible `A`. -/
theorem batchFInv_mul_batchF {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (k : ℕ) : batchFInv A k * batchF A k = 1 :=
  (Matrix.inv_eq_right_inv (batchF_mul_batchFInv hA k)) ▸ Matrix.nonsing_inv_mul _
    (isUnit_iff_exists_inv.mpr ⟨(batchFInv A k).det, by
      rw [← Matrix.det_mul, batchF_mul_batchFInv hA k, Matrix.det_one]⟩)

/-- Explicit matrix inverse `(batchF A k)⁻¹ = batchFInv A k` for invertible `A`. -/
theorem batchF_inv_eq {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (k : ℕ) : (batchF A k)⁻¹ = batchFInv A k :=
  Matrix.inv_eq_right_inv (batchF_mul_batchFInv hA k)

/-- Invertibility of `batchF A k` whenever `A` is invertible. -/
theorem isUnit_batchF {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (k : ℕ) : IsUnit (batchF A k) :=
  ⟨⟨batchF A k, batchFInv A k, batchF_mul_batchFInv hA k, batchFInv_mul_batchF hA k⟩, rfl⟩

/-- Positive definiteness of `batchF A k * (batchF A k)ᴴ` whenever `A` is invertible. -/
theorem posDef_batchF_mul_conjTranspose {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (k : ℕ) : (batchF A k * (batchF A k)ᴴ).PosDef := by
  simpa only [conjTranspose_conjTranspose] using PosDef.conjTranspose_mul_self (batchF A k)ᴴ
    (mulVec_injective_iff_isUnit.mpr (by
      simpa only [← star_eq_conjTranspose] using (isUnit_batchF hA k).star))

private lemma batchF_mul_conjTranspose_inv {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (k : ℕ) :
    (batchF A k * (batchF A k)ᴴ)⁻¹ = (batchFInv A k)ᴴ * batchFInv A k := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (batchF A k)ᴴ, ← conjTranspose_mul,
    batchFInv_mul_batchF hA k, conjTranspose_one, Matrix.one_mul, batchF_mul_batchFInv hA k]

private lemma scalar_chain_sq_bounds {𝕜 : Type*} [NormedRing 𝕜]
    {μ : 𝕜} (hμ : 1 < ‖μ‖) (hμmul : ∀ z : 𝕜, ‖μ * z‖ = ‖μ‖ * ‖z‖) {k : ℕ}
    (f : Fin (k + 1) → 𝕜) :
    (‖μ‖ - 1) ^ 2 * ∑ c : Fin (k + 1), ‖f c‖ ^ 2 ≤
      ‖μ * f 0‖ ^ 2 + ∑ s : Fin k, ‖μ * f s.succ - f s.castSucc‖ ^ 2 ∧
    ‖μ * f 0‖ ^ 2 + ∑ s : Fin k, ‖μ * f s.succ - f s.castSucc‖ ^ 2 ≤
      (‖μ‖ + 1) ^ 2 * ∑ c : Fin (k + 1), ‖f c‖ ^ 2 := by
  set r : ℝ := ‖μ‖; have hr0 : 0 < r := lt_trans zero_lt_one hμ
  set S : ℝ := ∑ c : Fin (k + 1), ‖f c‖ ^ 2
  have hsucc : ∑ s : Fin k, ‖f s.succ‖ ^ 2 = S - ‖f 0‖ ^ 2 := by
    linarith [Fin.sum_univ_succ (fun c : Fin (k + 1) ↦ ‖f c‖ ^ 2)]
  have hcast : ∑ s : Fin k, ‖f s.castSucc‖ ^ 2 = S - ‖f (Fin.last k)‖ ^ 2 := by
    linarith [Fin.sum_univ_castSucc (fun c : Fin (k + 1) ↦ ‖f c‖ ^ 2)]
  have h0 : ‖μ * f 0‖ ^ 2 = r ^ 2 * ‖f 0‖ ^ 2 := by rw [hμmul, mul_pow]
  have hstep : ∀ s : Fin k, (r ^ 2 - r) * ‖f s.succ‖ ^ 2 - (r - 1) * ‖f s.castSucc‖ ^ 2 ≤
      ‖μ * f s.succ - f s.castSucc‖ ^ 2 ∧ ‖μ * f s.succ - f s.castSucc‖ ^ 2 ≤
      (r ^ 2 + r) * ‖f s.succ‖ ^ 2 + (r + 1) * ‖f s.castSucc‖ ^ 2 := fun s ↦ by
    set x := ‖f s.succ‖; set y := ‖f s.castSucc‖
    have ht1 : (r * x - y) ^ 2 ≤ ‖μ * f s.succ - f s.castSucc‖ ^ 2 := by
      rw [← hμmul (f s.succ), ← sq_abs (‖μ * f s.succ‖ - y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
    have ht2 : ‖μ * f s.succ - f s.castSucc‖ ^ 2 ≤ (r * x + y) ^ 2 := by
      rw [← hμmul (f s.succ)]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    exact ⟨by nlinarith [sq_nonneg (r * x - r * y), show r * ((r * x - y) ^ 2 -
        ((r ^ 2 - r) * x ^ 2 - (r - 1) * y ^ 2)) = (r * x - r * y) ^ 2 by ring],
      by nlinarith [sq_nonneg (r * x - r * y), show r * ((r ^ 2 + r) * x ^ 2 +
        (r + 1) * y ^ 2 - (r * x + y) ^ 2) = (r * x - r * y) ^ 2 by ring]⟩
  exact ⟨by have h := Finset.sum_le_sum (s := Finset.univ) fun s _hs ↦ (hstep s).1
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsucc, hcast] at h
            nlinarith [sq_nonneg ‖f 0‖, sq_nonneg ‖f (Fin.last k)‖],
         by have h := Finset.sum_le_sum (s := Finset.univ) fun s _hs ↦ (hstep s).2
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsucc, hcast] at h
            nlinarith [sq_nonneg ‖f 0‖, sq_nonneg ‖f (Fin.last k)‖]⟩

private lemma batchFInv_diagonal_mulVec_zero {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] (lam : n → 𝕜) (k : ℕ) (x : Fin (k + 1) × n → 𝕜) (j : n) :
    (batchFInv (diagonal lam) k *ᵥ x) (0, j) = lam j * x (0, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, batchFInv_apply]
  rw [Finset.sum_eq_single (0 : Fin (k + 1)) (fun c _ hc ↦ by simp [hc]) (by simp)]
  simpa [Matrix.mulVec, dotProduct] using mulVec_diagonal lam (fun d ↦ x (0, d)) j

private lemma batchFInv_diagonal_mulVec_succ {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕜] (lam : n → 𝕜) (k : ℕ) (x : Fin (k + 1) × n → 𝕜) (s : Fin k) (j : n) :
    (batchFInv (diagonal lam) k *ᵥ x) (s.succ, j) = lam j * x (s.succ, j) - x (s.castSucc, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, batchFInv_apply]
  have hne : s.succ ≠ s.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [Finset.sum_eq_add_of_mem s.succ s.castSucc (Finset.mem_univ _) (Finset.mem_univ _) hne
    fun c _ hc ↦ by simp [hc.1, show s.1 ≠ c.1 from fun h ↦ hc.2 (Fin.ext h.symm)]]
  simp only [↓reduceIte, hne.symm, Fin.val_succ, Fin.val_castSucc, neg_mul, Finset.sum_neg_distrib,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  rw [show (∑ d : n, diagonal lam j d * x (s.succ, d)) = lam j * x (s.succ, j) from by
    simpa [Matrix.mulVec, dotProduct] using mulVec_diagonal lam (fun d ↦ x (s.succ, d)) j,
    sub_eq_add_neg]

private lemma isUnit_diagonal_of_ne_zero {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    {lam : n → 𝕜} (hlam : ∀ i : n, lam i ≠ 0) : IsUnit (diagonal lam) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [det_diagonal, isUnit_iff_ne_zero]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlam i

/-- General-index spectral Loewner sandwich on `F_k F_k^H`: for
`A = \mathrm{diag}(\lambda_i)_{i \in n}` with uniform radial bounds `1 < r_lo ≤ ‖\lambda_i‖ ≤ r_hi`,
`(r_hi + 1)^{-2} I ≤ F_k F_k^H ≤ (r_lo - 1)^{-2} I`. -/
theorem batchF_mul_conjTranspose_bounds {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {lam : n → 𝕜} {r_lo r_hi : ℝ} (hr_lo : 1 < r_lo) (hr_le : r_lo ≤ r_hi)
    (hlam : ∀ i : n, r_lo ≤ ‖lam i‖ ∧ ‖lam i‖ ≤ r_hi) (k : ℕ) :
    ((((r_hi + 1) ^ 2)⁻¹ : ℝ) : 𝕜) •
        (1 : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) 𝕜) ≤
      batchF (diagonal lam) k * (batchF (diagonal lam) k)ᴴ ∧
    batchF (diagonal lam) k * (batchF (diagonal lam) k)ᴴ ≤
      ((((r_lo - 1) ^ 2)⁻¹ : ℝ) : 𝕜) •
        (1 : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) 𝕜) := by
  have hA : IsUnit (diagonal lam) :=
    isUnit_diagonal_of_ne_zero fun i ↦ norm_ne_zero_iff.mp (by linarith [(hlam i).1])
  set F := batchF (diagonal lam) k
  set M := (batchFInv (diagonal lam) k)ᴴ * batchFInv (diagonal lam) k
  have hFinv_eq : (F * Fᴴ)⁻¹ = M := batchF_mul_conjTranspose_inv hA k
  have hFF_pd : (F * Fᴴ).PosDef := posDef_batchF_mul_conjTranspose hA k
  have hM_quad : ∀ x : Fin (k + 1) × n → 𝕜, RCLike.re (star x ⬝ᵥ (M *ᵥ x)) = ∑ j : n,
      (‖lam j * x (0, j)‖ ^ 2 + ∑ s : Fin k, ‖lam j * x (s.succ, j) - x (s.castSucc, j)‖ ^ 2) :=
    fun x ↦ by
      rw [show star x ⬝ᵥ (M *ᵥ x) = star (batchFInv (diagonal lam) k *ᵥ x) ⬝ᵥ
          (batchFInv (diagonal lam) k *ᵥ x) by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star],
        re_dotProduct_star_self, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_succ]
      simp_rw [batchFInv_diagonal_mulVec_zero, batchFInv_diagonal_mulVec_succ]
  have hM_lo : (((r_lo - 1) ^ 2 : ℝ) : 𝕜) • 1 ≤ M :=
    smul_one_le_of_isHermitian (isHermitian_conjTranspose_mul_self _) _ fun x ↦ by
      rw [hM_quad, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (by linarith) (by linarith [(hlam j).1]) 2) (Finset.sum_nonneg fun c _ ↦ sq_nonneg _))
        (scalar_chain_sq_bounds (lt_of_lt_of_le hr_lo (hlam j).1) (norm_mul _ ·) (x ⟨·, j⟩)).1
  have hM_hi : M ≤ (((r_hi + 1) ^ 2 : ℝ) : 𝕜) • 1 :=
    le_smul_one_of_isHermitian (isHermitian_conjTranspose_mul_self _) _ fun x ↦ by
      rw [hM_quad, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ le_trans (scalar_chain_sq_bounds
        (lt_of_lt_of_le hr_lo (hlam j).1) (norm_mul _ ·) (x ⟨·, j⟩)).2
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith [(hlam j).2]) 2)
          (Finset.sum_nonneg fun c _ ↦ sq_nonneg _))
  have hFF_ii : (F * Fᴴ)⁻¹⁻¹ = F * Fᴴ :=
    nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hFF_pd.isUnit)
  exact ⟨by have h := inv_le_inv_of_posDef hFF_pd.inv (hFinv_eq ▸ hM_hi)
            rwa [hFF_ii, inv_smul_posDef_of_pos PosDef.one (sq_pos_of_pos (by linarith)),
              inv_one] at h,
         by have h := inv_le_inv_of_posDef (PosDef.one.smul (ofReal_pos_rclike
              (sq_pos_of_pos (by linarith)))) (hFinv_eq ▸ hM_lo)
            rwa [hFF_ii, inv_smul_posDef_of_pos PosDef.one (sq_pos_of_pos (by linarith)),
              inv_one] at h⟩

/-- **Spectral Loewner bounds on `F_k F_k^H`**: for `A = diagonal lam` with
`|\lambda_0| \ge \cdots \ge |\lambda_{d-1}| > 1`,
`(|\lambda_0| + 1)^{-2} I \le F_k F_k^H \le (|\lambda_{d-1}| - 1)^{-2} I`. -/
theorem lemma_bound {d : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hd : 0 < d) (lam : Fin d → 𝕜)
    (hanti : ∀ a b : Fin d, a ≤ b → ‖lam b‖ ≤ ‖lam a‖)
    (hgt : 1 < ‖lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩‖) (k : ℕ) :
    ((((‖lam ⟨0, hd⟩‖ + 1) ^ 2)⁻¹ : ℝ) : 𝕜) •
        (1 : Matrix (Fin (k + 1) × Fin d) (Fin (k + 1) × Fin d) 𝕜) ≤
      batchF (diagonal lam) k * (batchF (diagonal lam) k)ᴴ ∧
    batchF (diagonal lam) k * (batchF (diagonal lam) k)ᴴ ≤
      ((((‖lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩‖ - 1) ^ 2)⁻¹ : ℝ) : 𝕜) •
        (1 : Matrix (Fin (k + 1) × Fin d) (Fin (k + 1) × Fin d) 𝕜) :=
  batchF_mul_conjTranspose_bounds hgt
    (hanti ⟨0, hd⟩ ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ (Fin.le_def.mpr (Nat.zero_le _)))
    (fun i ↦ ⟨hanti i ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ (Nat.le_sub_one_of_lt i.2),
      hanti ⟨0, hd⟩ i (Fin.le_def.mpr (Nat.zero_le _))⟩) k

end BatchFInverseAndBounds

/-! ### 3. Gram Positivity and Error-Covariance Equivalence -/

section PseudoinverseSandwich

private lemma batchTildeT_mulVec_injective {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [CommRing 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) (C : Matrix m n 𝕜)
    (γ : ℕ → Bool) (k : ℕ) : Function.Injective (batchTildeT A C γ k).mulVec := fun x y hxy ↦
  (mulVec_injective_of_isUnit ((isUnit_nonsing_inv_iff.mpr hA).pow (k + 1))) (funext fun a ↦ by
    have h := congrFun hxy ⟨Sum.inr a, batchActivePred_inr γ k a⟩
    simpa only [Matrix.mulVec, dotProduct, batchTildeT_apply, batchT_inr] using h)

/-- Positive definiteness of the compressed regressor Gram matrix
`\widetilde T_k^H \widetilde T_k` whenever `A` is invertible. -/
theorem posDef_batchTildeTGram {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) (C : Matrix m n 𝕜)
    (γ : ℕ → Bool) (k : ℕ) : (batchTildeTGram A C γ k).PosDef := by
  rw [batchTildeTGram_def]
  exact PosDef.conjTranspose_mul_self _ (batchTildeT_mulVec_injective hA C γ k)

/-- Row-selection identity `\Gamma_k \Gamma_k^H = I`. -/
theorem batchGamma_mul_conjTranspose (m n : Type*) {𝕜 : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜] (γ : ℕ → Bool) (k : ℕ) :
    batchGamma (𝕜 := 𝕜) m n γ k * (batchGamma (𝕜 := 𝕜) m n γ k)ᴴ = 1 := by
  ext r₁ r₂; simp only [Matrix.mul_apply, conjTranspose_apply, batchGamma_apply]
  rw [Finset.sum_eq_single r₁.1 (fun c _ hc ↦ by simp [hc.symm]) (by simp)]
  by_cases h12 : r₁ = r₂
  · subst h12; simp
  · simp [h12, show r₂.1 ≠ r₁.1 from fun h ↦ h12 (Subtype.ext h.symm)]

private lemma batchG_conjTranspose_mulVec {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [CommRing 𝕜] [StarRing 𝕜] (C : Matrix m n 𝕜) (k : ℕ) (x : (Fin (k + 1) × m) ⊕ n → 𝕜)
    (c : Fin (k + 1)) (d : n) : ((batchG C k)ᴴ *ᵥ x) (c, d) =
      (Cᴴ *ᵥ (fun a ↦ x (Sum.inl (c, a)))) d + if c.1 = k then x (Sum.inr d) else 0 := by
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, batchG_inl, batchG_inr]
  congr 1
  · rw [Finset.sum_eq_single c (fun i _ hi ↦ by simp [hi]) (by simp)]; simp
  · by_cases hck : c.1 = k
    · simp only [hck, ↓reduceIte, Matrix.one_apply]
      rw [Finset.sum_eq_single d (fun a _ had ↦ by simp [had]) (by simp)]; simp
    · simp [hck]

/-- Uniform upper Loewner bound on `G_k G_k^H` independent of the horizon `k`. -/
theorem batchG_mul_conjTranspose_le {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [RCLike 𝕜] (C : Matrix m n 𝕜) (k : ℕ) :
    batchG C k * (batchG C k)ᴴ ≤
      ((2 * RCLike.re (C * Cᴴ).trace + 2 : ℝ) : 𝕜) •
        (1 : Matrix ((Fin (k + 1) × m) ⊕ n) ((Fin (k + 1) × m) ⊕ n) 𝕜) := by
  set tC := RCLike.re (C * Cᴴ).trace
  have htC_psd : (C * Cᴴ).PosSemidef := by
    simpa only [Matrix.mul_one] using PosSemidef.one.mul_mul_conjTranspose_same C
  have htC_nn := posSemidef_re_trace_nonneg htC_psd
  refine le_smul_one_of_isHermitian (isHermitian_mul_conjTranspose_self (batchG C k)) _ fun x ↦ ?_
  rw [show star x ⬝ᵥ ((batchG C k * (batchG C k)ᴴ) *ᵥ x) =
      star ((batchG C k)ᴴ *ᵥ x) ⬝ᵥ ((batchG C k)ᴴ *ᵥ x) by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← conjTranspose_conjTranspose (batchG C k),
      ← star_mulVec]; simp only [conjTranspose_conjTranspose],
    re_dotProduct_star_self, Fintype.sum_prod_type]
  have hsum_pt : ∑ c : Fin (k + 1), ∑ d : n, ‖((batchG C k)ᴴ *ᵥ x) (c, d)‖ ^ 2 ≤
      2 * (∑ c : Fin (k + 1), ∑ d : n, ‖(Cᴴ *ᵥ (fun a ↦ x (Sum.inl (c, a)))) d‖ ^ 2) +
        2 * (∑ c : Fin (k + 1), ∑ d : n, ‖if c.1 = k then x (Sum.inr d) else 0‖ ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
    rw [batchG_conjTranspose_mulVec]; linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le
      ((Cᴴ *ᵥ (fun a ↦ x (Sum.inl (c, a)))) d) (if c.1 = k then x (Sum.inr d) else 0)) 2,
      sq_nonneg (‖(Cᴴ *ᵥ (fun a ↦ x (Sum.inl (c, a)))) d‖ -
        ‖if c.1 = k then x (Sum.inr d) else 0‖)]
  have hterm1 : ∑ c : Fin (k + 1), ∑ d : n, ‖(Cᴴ *ᵥ (fun a ↦ x (Sum.inl (c, a)))) d‖ ^ 2 ≤
      tC * ∑ c : Fin (k + 1), ∑ a : m, ‖x (Sum.inl (c, a))‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
    set u := fun a ↦ x (Sum.inl (c, a))
    have hnn := (RCLike.nonneg_iff.mp ((le_iff.mp (posSemidef_le_re_trace_smul_one htC_psd))
      |>.dotProduct_mulVec_nonneg u)).1
    rwa [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      map_sub, RCLike.re_ofReal_mul, re_dotProduct_star_self, sub_nonneg, show RCLike.re (star u ⬝ᵥ
      ((C * Cᴴ) *ᵥ u)) = ∑ d : n, ‖(Cᴴ *ᵥ u) d‖ ^ 2 from (by
        rw [← re_dotProduct_star_self (Cᴴ *ᵥ u)]; congr 1
        rw [← mulVec_mulVec, dotProduct_mulVec, show star u ᵥ* C = star (Cᴴ *ᵥ u) from by
          rw [star_mulVec, conjTranspose_conjTranspose]])] at hnn
  have hterm2 : ∑ c : Fin (k + 1), ∑ d : n, ‖if c.1 = k then x (Sum.inr d) else 0‖ ^ 2 =
      ∑ d : n, ‖x (Sum.inr d)‖ ^ 2 := by
    rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩ (fun c _ hc ↦ by
        simp [show c.1 ≠ k from fun h ↦ hc (Fin.ext h)]) (by simp)]; simp
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  nlinarith [Finset.sum_nonneg (s := Finset.univ) fun c _ ↦ Finset.sum_nonneg (s := Finset.univ)
    fun (a : m) _ ↦ sq_nonneg ‖x (Sum.inl (c, a))‖, Finset.sum_nonneg (s := Finset.univ)
    fun (d : n) _ ↦ sq_nonneg ‖x (Sum.inr d)‖]

private lemma posSemidef_batchQBlk {n 𝕜 : Type*} [Finite n] [RCLike 𝕜]
    {Q : Matrix n n 𝕜} (hQ : Q.PosSemidef) (k : ℕ) : (batchQBlk Q k).PosSemidef := by
  have := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext a b; rw [conjTranspose_apply, batchQBlk_apply, batchQBlk_apply]
    by_cases hab : a.1 = b.1 <;> simp [hab, Ne.symm, hQ.1.apply a.2 b.2]) fun x ↦ ?_
  rw [dotProduct, Fintype.sum_prod_type]; refine Finset.sum_nonneg fun i _ ↦ ?_
  convert hQ.dotProduct_mulVec_nonneg (fun a ↦ x (i, a)) using 1
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, batchQBlk_apply, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (star (x (i, a)) * ·) ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp

private lemma posSemidef_batchRBlk {n m 𝕜 : Type*} [Finite n] [Finite m] [RCLike 𝕜]
    {S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hS₀ : S₀.PosSemidef) (hR : R.PosSemidef) (k : ℕ) :
    (batchRBlk S₀ R k).PosSemidef := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext x y; match x, y with
    | Sum.inl ⟨i, a⟩, Sum.inl ⟨j, b⟩ =>
      simp only [conjTranspose_apply, batchRBlk_inl_inl, RCLike.star_def]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; rw [← RCLike.star_def, hR.1.apply]
      · simp [hij, Ne.symm hij]
    | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ =>
      simp only [conjTranspose_apply, batchRBlk_inl_inr, batchRBlk_inr_inl, star_zero]
    | Sum.inr a, Sum.inr b =>
      simp only [conjTranspose_apply, batchRBlk_inr_inr, RCLike.star_def]
      rw [← RCLike.star_def, hS₀.1.apply]) fun x ↦ ?_
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (by
    convert hS₀.dotProduct_mulVec_nonneg (fun a ↦ x (Sum.inr a)) using 1
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type])
  convert hR.dotProduct_mulVec_nonneg (fun a ↦ x (Sum.inl (i, a))) using 1
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type,
    batchRBlk_inl_inl, batchRBlk_inl_inr, zero_mul, Finset.sum_const_zero, add_zero, ite_mul]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (star (x (Sum.inl (i, a))) * ·) ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp

private lemma batchRBlk_mono {n m 𝕜 : Type*} [Finite n] [Finite m] [RCLike 𝕜]
    {S₁ S₂ : Matrix n n 𝕜} {R₁ R₂ : Matrix m m 𝕜} (hS : S₁ ≤ S₂) (hR : R₁ ≤ R₂) (k : ℕ) :
    batchRBlk S₁ R₁ k ≤ batchRBlk S₂ R₂ k := by
  rw [le_iff, show batchRBlk S₂ R₂ k - batchRBlk S₁ R₁ k = batchRBlk (S₂ - S₁) (R₂ - R₁) k by
    ext (⟨i, a⟩ | a) (⟨j, b⟩ | b) <;> simp; by_cases hij : i = j <;> simp [hij]]
  exact posSemidef_batchRBlk hS hR k

private lemma batchRBlk_smul_one {n m 𝕜 : Type*} [DecidableEq n] [DecidableEq m] [CommRing 𝕜]
    (c : 𝕜) (k : ℕ) : batchRBlk (c • (1 : Matrix n n 𝕜)) (c • (1 : Matrix m m 𝕜)) k =
      c • (1 : Matrix ((Fin (k + 1) × m) ⊕ n) ((Fin (k + 1) × m) ⊕ n) 𝕜) := by
  ext (⟨i, a⟩ | a) (⟨j, b⟩ | b) <;> simp [Matrix.one_apply]; by_cases hij : i = j <;> simp [hij]

/-- Uniform Loewner bounds on `batchNoiseCov (diagonal lam) C Q S₀ R k` independent of `k`. -/
theorem batchNoiseCov_bounds {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Finite m]
    [DecidableEq m] [RCLike 𝕜] {lam : n → 𝕜} (hlam : ∀ i : n, 1 < ‖lam i‖)
    (C : Matrix m n 𝕜) {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosSemidef)
    (hS₀ : S₀.PosDef) (hR : R.PosDef) :
    ∃ α_lo > (0 : ℝ), ∃ α_hi > (0 : ℝ), ∀ k : ℕ,
      (α_lo : 𝕜) • (1 : Matrix ((Fin (k + 1) × m) ⊕ n) ((Fin (k + 1) × m) ⊕ n) 𝕜) ≤
        batchNoiseCov (diagonal lam) C Q S₀ R k ∧
      batchNoiseCov (diagonal lam) C Q S₀ R k ≤
        (α_hi : 𝕜) • (1 : Matrix ((Fin (k + 1) × m) ⊕ n) ((Fin (k + 1) × m) ⊕ n) 𝕜) := by
  have := Fintype.ofFinite m
  obtain ⟨r_lo, r_hi, hr_lo, hr_le, hr_bounds⟩ :
      ∃ r_lo r_hi : ℝ, 1 < r_lo ∧ r_lo ≤ r_hi ∧ ∀ i : n, r_lo ≤ ‖lam i‖ ∧ ‖lam i‖ ≤ r_hi := by
    by_cases hne : Nonempty n
    · obtain ⟨i₀⟩ := hne; have hu : (Finset.univ : Finset n).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      exact ⟨Finset.univ.inf' hu (‖lam ·‖), Finset.univ.sup' hu (‖lam ·‖),
        (Finset.lt_inf'_iff hu).mpr fun i _ ↦ hlam i,
        (Finset.inf'_le (‖lam ·‖) (Finset.mem_univ i₀)).trans
          (Finset.le_sup' (‖lam ·‖) (Finset.mem_univ i₀)),
        fun i ↦ ⟨Finset.inf'_le (‖lam ·‖) (Finset.mem_univ i),
          Finset.le_sup' (‖lam ·‖) (Finset.mem_univ i)⟩⟩
    · exact ⟨2, 2, by norm_num, le_rfl, fun i ↦ IsEmpty.elim (not_nonempty_iff.mp hne) i⟩
  obtain ⟨s_lo, hs_lo, s_hi, hs_hi, hS_lo, hS_hi⟩ := posDef_exists_bounds_smul_one hS₀
  obtain ⟨m_lo, hm_lo, m_hi, _, hR_lo, hR_hi⟩ := posDef_exists_bounds_smul_one hR
  set q_hi := RCLike.re Q.trace; have hq_nn : 0 ≤ q_hi := posSemidef_re_trace_nonneg hQ
  set b_lo := min s_lo m_lo; set b_hi := max s_hi m_hi
  set g_hi := 2 * RCLike.re (C * Cᴴ).trace + 2; set f_hi := ((r_lo - 1) ^ 2)⁻¹
  have hg_hi_nn : 0 ≤ g_hi := by
    have := posSemidef_re_trace_nonneg (show (C * Cᴴ).PosSemidef by
      simpa only [Matrix.mul_one] using PosSemidef.one.mul_mul_conjTranspose_same C); linarith
  refine ⟨b_lo, lt_min hs_lo hm_lo, q_hi * f_hi * g_hi + b_hi,
    by have : 0 < b_hi := lt_max_of_lt_left hs_hi; positivity, fun k ↦ ⟨?_, ?_⟩⟩
  · have hRblk_lo : (b_lo : 𝕜) • 1 ≤ batchRBlk S₀ R k := by
      rw [← batchRBlk_smul_one (b_lo : 𝕜) k]
      exact batchRBlk_mono ((smul_one_le_smul_one_of_le (min_le_left s_lo m_lo)).trans hS_lo)
        ((smul_one_le_smul_one_of_le (min_le_right s_lo m_lo)).trans hR_lo) k
    rw [batchNoiseCov_def]; rw [le_iff] at hRblk_lo ⊢; rw [add_sub_assoc]
    exact (((posSemidef_batchQBlk hQ k).mul_mul_conjTranspose_same _).mul_mul_conjTranspose_same
      _).add hRblk_lo
  · have hQblk_le : batchQBlk Q k ≤ (q_hi : 𝕜) • 1 := by
      rw [le_iff, show (q_hi : 𝕜) • (1 : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) 𝕜) -
          batchQBlk Q k = batchQBlk ((q_hi : 𝕜) • 1 - Q) k by
        ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]]
      exact posSemidef_batchQBlk (posSemidef_le_re_trace_smul_one hQ) k
    have hRblk_hi : batchRBlk S₀ R k ≤ (b_hi : 𝕜) • 1 := by
      rw [← batchRBlk_smul_one (b_hi : 𝕜) k]
      exact batchRBlk_mono (hS_hi.trans (smul_one_le_smul_one_of_le (le_max_left s_hi m_hi)))
        (hR_hi.trans (smul_one_le_smul_one_of_le (le_max_right s_hi m_hi))) k
    rw [batchNoiseCov_def]; have hsum := add_le_add (mul_conj_le_mul_smul_one (mul_nonneg hq_nn
      (inv_nonneg.mpr (sq_nonneg _))) (mul_conj_le_mul_smul_one hq_nn hQblk_le
      (batchF_mul_conjTranspose_bounds hr_lo hr_le hr_bounds k).2)
      (batchG_mul_conjTranspose_le C k)) hRblk_hi
    rwa [← add_smul, ← RCLike.ofReal_add] at hsum

/-- Uniform Loewner bounds on `batchMaskedNoiseCov (diagonal lam) C Q S₀ R γ k` independent of
`γ` and `k`. -/
theorem batchMaskedNoiseCov_bounds {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [RCLike 𝕜] {lam : n → 𝕜} (hlam : ∀ i : n, 1 < ‖lam i‖)
    (C : Matrix m n 𝕜) {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosSemidef)
    (hS₀ : S₀.PosDef) (hR : R.PosDef) :
    ∃ α_lo > (0 : ℝ), ∃ α_hi > (0 : ℝ), ∀ (γ : ℕ → Bool) (k : ℕ),
      (α_lo : 𝕜) • (1 : Matrix (ActiveBatchRow m n γ k) (ActiveBatchRow m n γ k) 𝕜) ≤
        batchMaskedNoiseCov (diagonal lam) C Q S₀ R γ k ∧
      batchMaskedNoiseCov (diagonal lam) C Q S₀ R γ k ≤
        (α_hi : 𝕜) • (1 : Matrix (ActiveBatchRow m n γ k) (ActiveBatchRow m n γ k) 𝕜) := by
  obtain ⟨α_lo, hα_lo, α_hi, hα_hi, hcov⟩ := batchNoiseCov_bounds hlam C hQ hS₀ hR
  refine ⟨α_lo, hα_lo, α_hi, hα_hi, fun γ k ↦ ?_⟩
  have hGG := batchGamma_mul_conjTranspose m n (𝕜 := 𝕜) γ k; rw [batchMaskedNoiseCov_def]
  exact ⟨by have h := mul_conj_le_mul_conj (hcov k).1 (batchGamma m n γ k)
            rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hGG] at h,
         by have h := mul_conj_le_mul_conj (hcov k).2 (batchGamma m n γ k)
            rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hGG] at h⟩

/-- Uniform Loewner bounds on `intermittentRiccati (diagonal lam) C Q S₀ R γ (k + 1)` in terms
of `(batchTildeTGram (diagonal lam) C γ k)⁻¹` for `Q ≥ 0` and `S₀, R > 0`. -/
theorem intermittentRiccati_bounds_batchTildeTGram_inv {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] {lam : n → 𝕜} (hlam : ∀ i : n, 1 < ‖lam i‖)
    (C : Matrix m n 𝕜) {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosSemidef)
    (hS₀ : S₀.PosDef) (hR : R.PosDef) :
    ∃ α_lo > (0 : ℝ), ∃ α_hi > (0 : ℝ), ∀ (γ : ℕ → Bool) (k : ℕ),
      (α_lo : 𝕜) • (batchTildeTGram (diagonal lam) C γ k)⁻¹ ≤
        intermittentRiccati (diagonal lam) C Q S₀ R γ (k + 1) ∧
      intermittentRiccati (diagonal lam) C Q S₀ R γ (k + 1) ≤
        (α_hi : 𝕜) • (batchTildeTGram (diagonal lam) C γ k)⁻¹ := by
  have hA : IsUnit (diagonal lam) :=
    isUnit_diagonal_of_ne_zero fun i ↦ norm_ne_zero_iff.mp (by linarith [hlam i])
  obtain ⟨α_lo, hα_lo, α_hi, hα_hi, hcov⟩ := batchMaskedNoiseCov_bounds hlam C hQ hS₀ hR
  refine ⟨α_lo, hα_lo, α_hi, hα_hi, fun γ k ↦ ?_⟩
  have hinv_hi := inv_le_inv_of_posDef (PosDef.one.smul (ofReal_pos_rclike hα_lo)) (hcov γ k).1
  have hinv_lo := inv_le_inv_of_posDef
    (posDef_batchMaskedNoiseCov (diagonal lam) C hQ hS₀ hR γ k) (hcov γ k).2
  rw [inv_smul_posDef_of_pos PosDef.one hα_lo, inv_one] at hinv_hi
  rw [inv_smul_posDef_of_pos PosDef.one hα_hi, inv_one] at hinv_lo
  have hgram_lo : ((α_hi⁻¹ : ℝ) : 𝕜) • batchTildeTGram (diagonal lam) C γ k ≤
      batchInfoMatrix (diagonal lam) C Q S₀ R γ k := by
    have h := conj_mul_le_conj_mul hinv_lo (batchTildeT (diagonal lam) C γ k)
    rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← batchTildeTGram_def,
      ← batchInfoMatrix_def] at h
  have hgram_hi : batchInfoMatrix (diagonal lam) C Q S₀ R γ k ≤
      ((α_lo⁻¹ : ℝ) : 𝕜) • batchTildeTGram (diagonal lam) C γ k := by
    have h := conj_mul_le_conj_mul hinv_hi (batchTildeT (diagonal lam) C γ k)
    rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← batchTildeTGram_def,
      ← batchInfoMatrix_def] at h
  have hTG_pd := posDef_batchTildeTGram hA C γ k
  rw [intermittentRiccati_eq_batchInfoMatrix_inv hA C hQ hS₀ hR γ k]
  exact ⟨by have h := inv_le_inv_of_posDef (posDef_batchInfoMatrix hA C hQ hS₀ hR γ k) hgram_hi
            rwa [inv_smul_posDef_of_pos hTG_pd (inv_pos.mpr hα_lo), inv_inv] at h,
         by have h := inv_le_inv_of_posDef
              (hTG_pd.smul (ofReal_pos_rclike (𝕜 := 𝕜) (inv_pos.mpr hα_hi))) hgram_lo
            rwa [inv_smul_posDef_of_pos hTG_pd (inv_pos.mpr hα_hi), inv_inv] at h⟩

/-- **Uniform pseudoinverse Loewner sandwich**: for `A = diagonal lam` with `1 < ‖lam i‖` and
`Q, S₀, R > 0`, there exist `0 < \underline\alpha, \overline\alpha` with
`\underline\alpha (\widetilde T_k^H \widetilde T_k)^{-1} ≤ P_{k+1} ≤ \overline\alpha
(\widetilde T_k^H \widetilde T_k)^{-1}` uniformly in `γ, k`. -/
theorem lemma_pseudoinv {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [RCLike 𝕜] {lam : n → 𝕜} (hlam : ∀ i : n, 1 < ‖lam i‖) (C : Matrix m n 𝕜)
    {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef) :
    ∃ α_lo > (0 : ℝ), ∃ α_hi > (0 : ℝ), ∀ (γ : ℕ → Bool) (k : ℕ),
      (α_lo : 𝕜) • (batchTildeTGram (diagonal lam) C γ k)⁻¹ ≤
        intermittentRiccati (diagonal lam) C Q S₀ R γ (k + 1) ∧
      intermittentRiccati (diagonal lam) C Q S₀ R γ (k + 1) ≤
        (α_hi : 𝕜) • (batchTildeTGram (diagonal lam) C γ k)⁻¹ :=
  intermittentRiccati_bounds_batchTildeTGram_inv hlam C hQ.posSemidef hS₀ hR

end PseudoinverseSandwich

end Papers.arxiv_1005_2442
