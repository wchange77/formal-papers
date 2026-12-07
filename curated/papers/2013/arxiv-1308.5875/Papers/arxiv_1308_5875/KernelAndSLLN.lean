module

public import Papers.arxiv_1308_5875.Defs
public import PaperLib.Probability.MonteCarlo.AdaptiveStrongLaw
public import PaperLib.Probability.MonteCarlo.CovGaussianRWMH

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isambi S. Mbalawata, Simo Särkkä, Matti
   Vihola, Heikki Haario, "Adaptive Metropolis Algorithm Using Variational Bayesian Adaptive
   Kalman Filter", arXiv:1308.5875, https://arxiv.org/abs/1308.5875. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Kernel Diminishing Adaptation and Strong Law of Large Numbers for VBAM

Formalizes the Frobenius-norm diminishing covariance adaptation lemma (Lemma 8), the
Robbins–Monro log-scale step bound (Eq. (7)), the uniform transition-kernel difference bound
(Lemma 9), the jointly measurable parameterized VBAM Markov kernel, the strong law of large numbers
(Theorem 1 core), 1D Student-`t` proposal reversibility/invariance helpers (Remark 10), and a
non-vacuous witness on `ℝ^2` from Mbalawata–Särkkä–Vihola–Haario (`arXiv:1308.5875`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix ENNReal RealInnerProductSpace

namespace Papers.arxiv_1308_5875

/-! ### 1. Frobenius Norm Helper and Lemma 8 (`lem:sigmadifference`) -/

/-- Frobenius norm `‖A‖_F = (∑ i, ∑ j, (A i j)^2)^{1/2}` of a real `d × d` matrix. -/
def frobNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j) ^ 2)

/-- Definitional unfolding of `frobNorm`. -/
theorem frobNorm_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm A = Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) := by rfl

/-- The Frobenius norm is nonnegative. -/
theorem frobNorm_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

/-- The Frobenius norm of the zero matrix is zero. -/
@[simp]
theorem frobNorm_zero {d : ℕ} : frobNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [frobNorm]

/-- The Frobenius norm is invariant under negation. -/
@[simp]
theorem frobNorm_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : frobNorm (-A) = frobNorm A := by
  simp [frobNorm]

/-- Positive homogeneity of the Frobenius norm: `‖c • A‖_F = |c| * ‖A‖_F`. -/
theorem frobNorm_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  have hsum : ∑ i : Fin d, ∑ j : Fin d, ((c • A) i j) ^ 2 =
      c ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
    simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [frobNorm_def, frobNorm_def, hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality for the Frobenius norm. -/
theorem frobNorm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hA : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (B i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : (∑ p : Fin d × Fin d, A p.1 p.2 * B p.1 p.2) ^ 2 ≤
      (∑ p : Fin d × Fin d, (A p.1 p.2) ^ 2) * (∑ p : Fin d × Fin d, (B p.1 p.2) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Fin d × Fin d ↦ A p.1 p.2) (fun p : Fin d × Fin d ↦ B p.1 p.2)
  have hprod : ∑ p : Fin d × Fin d, A p.1 p.2 * B p.1 p.2 ≤
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) *
        Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (B i j) ^ 2) := by
    rw [← Real.sqrt_mul hA]
    refine Real.le_sqrt_of_sq_le ?_
    simpa only [Fintype.sum_prod_type] using hcs
  rw [frobNorm_def, frobNorm_def, frobNorm_def]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hexp : ∑ i : Fin d, ∑ j : Fin d, ((A + B) i j) ^ 2 =
      (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) +
        2 * (∑ p : Fin d × Fin d, A p.1 p.2 * B p.1 p.2) +
        (∑ i : Fin d, ∑ j : Fin d, (B i j) ^ 2) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  linarith

/-- Explicit coordinate formula for `frobNorm (A - B)`. -/
theorem frobNorm_sub_eq_sqrt {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A - B) = Real.sqrt (∑ i, ∑ j, (A i j - B i j) ^ 2) := by
  simp [frobNorm]

/-- If `0 ≤ A ≤ mu₂ • 1` in the Loewner order (`0 ≤ mu₂`), then `‖A‖_F ≤ √d * mu₂`. -/
theorem frobNorm_le_of_posSemidef_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {mu₂ : ℝ}
    (hA_psd : A.PosSemidef) (hmu : 0 ≤ mu₂)
    (hA_hi : (mu₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - A).PosSemidef) :
    frobNorm A ≤ Real.sqrt d * mu₂ := by
  have hH : A.IsHermitian := hA_psd.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := hH.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal hH.eigenvalues
  have hU_mul' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hAspec : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  have hAT : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hH.eq
  have htr_eq : ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 = ∑ i : Fin d, (hH.eigenvalues i) ^ 2 := by
    have h1 : ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 = (Aᵀ * A).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsq : Aᵀ * A = U * (D * D) * Uᴴ := by
      rw [hAT, hAspec]
      calc (U * D * Uᴴ) * (U * D * Uᴴ) = U * D * (Uᴴ * U) * D * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, hsq, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul]
    simp [D, Matrix.trace, sq]
  have heig_nonneg : ∀ i : Fin d, 0 ≤ hH.eigenvalues i := fun i ↦
    hA_psd.eigenvalues_nonneg i
  have heig_le : ∀ i : Fin d, hH.eigenvalues i ≤ mu₂ := fun i ↦ by
    let v : EuclideanSpace ℝ (Fin d) := hH.eigenvectorBasis i
    have hv_norm : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hsq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq v, EuclideanSpace.inner_eq_star_dotProduct]; simp
      rw [hsq, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hv_eig : v.ofLp ⬝ᵥ A.mulVec v.ofLp = hH.eigenvalues i := by
      have he := hH.eigenvalues_eq i
      simp only [RCLike.re_to_real, star_trivial] at he
      simpa only [v, dotProduct_comm] using he.symm
    have hq := hA_hi.dotProduct_mulVec_nonneg v.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, hv_eig] at hq
    linarith
  have hsum_le : ∑ i : Fin d, (hH.eigenvalues i) ^ 2 ≤ (d : ℝ) * mu₂ ^ 2 := by
    calc ∑ i : Fin d, (hH.eigenvalues i) ^ 2
        ≤ ∑ _i : Fin d, mu₂ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (heig_nonneg i) (heig_le i) 2
      _ = (d : ℝ) * mu₂ ^ 2 := by simp
  rw [frobNorm_def, htr_eq]
  calc Real.sqrt (∑ i : Fin d, (hH.eigenvalues i) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * mu₂ ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt d * mu₂ := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hmu]

private lemma posSemidef_of_isFeasibleCov {d : ℕ} {mu₁ mu₂ : ℝ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hmu₁ : 0 < mu₁) (hfeas : IsFeasibleCov mu₁ mu₂ Sigma) : Sigma.PosSemidef := by
  have hI : (mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hmu₁.le
  rw [show Sigma = (Sigma - mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
      mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ) by abel]
  exact hfeas.1.add hI

private lemma posDef_of_isFeasibleCov {d : ℕ} {mu₁ mu₂ : ℝ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hmu₁ : 0 < mu₁) (hfeas : IsFeasibleCov mu₁ mu₂ Sigma) : Sigma.PosDef := by
  have hI : (mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hmu₁
  have hH : Sigma.IsHermitian := by
    rw [show Sigma = (Sigma - mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ) by abel]
    exact hfeas.1.isHermitian.add hI.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have h1 := hfeas.1.dotProduct_mulVec_nonneg x
  have h2 := hI.dotProduct_mulVec_pos hx
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h1
  simp only [star_trivial] at h2 ⊢; linarith

/-- Exact algebraic fixed-point difference identity for `vbakfInnerStepRepaired` when `ρ = 1`,
`B = 1`, and `ν_k = ν_{k-1} + 1` with `ν_{k-1} + 1 - d - 1 ≠ 0`. -/
theorem vbakfInnerStepRepaired_sigma_sub {n d : ℕ}
    (P_pred : Matrix (Fin n) (Fin n) ℝ) (m_pred : Fin n → ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ) (nuPrev : ℝ)
    (SigmaPrev : Matrix (Fin d) (Fin d) ℝ) (st : VBAKFInnerState n d)
    (hnu : nuPrev + 1 - d - 1 ≠ 0) :
    let stNext := vbakfInnerStepRepaired P_pred m_pred H y nuPrev (nuPrev + 1) SigmaPrev st
    stNext.Sigma - SigmaPrev =
      (nuPrev + 1 - d - 1)⁻¹ •
        (-SigmaPrev + H * stNext.cov * Hᵀ +
          Matrix.vecMulVec (y - H *ᵥ stNext.mean) (y - H *ᵥ stNext.mean)) := by
  intro stNext
  ext i j
  simp only [stNext, vbakfInnerStepRepaired_def, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  field_simp [hnu]
  ring

/-- Exact algebraic fixed-point difference identity for `vbakfInnerStepLiteral` when `ρ = 1`,
`B = 1`, and `ν_k = ν_{k-1} + 1` with `ν_{k-1} + 1 - d - 1 ≠ 0`. -/
theorem vbakfInnerStepLiteral_sigma_sub {n d : ℕ}
    (P_pred : Matrix (Fin n) (Fin n) ℝ) (m_pred : Fin n → ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ) (nuPrev : ℝ)
    (SigmaPrev : Matrix (Fin d) (Fin d) ℝ) (st : VBAKFInnerState n d)
    (hnu : nuPrev + 1 - d - 1 ≠ 0) :
    let stNext := vbakfInnerStepLiteral P_pred m_pred H y nuPrev (nuPrev + 1) SigmaPrev st
    stNext.Sigma - SigmaPrev =
      (nuPrev + 1 - d - 1)⁻¹ •
        (-SigmaPrev + H * stNext.cov * Hᵀ +
          Matrix.vecMulVec (y - H *ᵥ stNext.mean) (y - H *ᵥ stNext.mean)) := by
  intro stNext
  ext i j
  simp only [stNext, vbakfInnerStepLiteral_def, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  field_simp [hnu]
  ring

/-- **Diminishing covariance increments (Lemma 8)**: if at each step `k ≥ 1` either truncation
keeps `Sigma k = Sigma (k - 1)` or `Sigma k` satisfies the VB-AKF fixed-point equation with
`ρ = 1`, `B = 1`, and `nu k = nu (k - 1) + 1 > d + 1`, and the Frobenius norms of `Sigma (k - 1)`,
`H k * P k * (H k)ᵀ`, and the outer product `(y k - H k *ᵥ m k) (y k - H k *ᵥ m k)ᵀ` are
uniformly bounded by `cSigma`, `cP`, `cXi`, then
`‖Sigma k - Sigma (k - 1)‖_F ≤ (cSigma + cP + cXi) * (nu k - d - 1)⁻¹`. -/
theorem lem_sigmadifference {n d : ℕ}
    (Sigma : ℕ → Matrix (Fin d) (Fin d) ℝ) (nu : ℕ → ℝ)
    (H : ℕ → Matrix (Fin d) (Fin n) ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (y : ℕ → Fin d → ℝ) (m : ℕ → Fin n → ℝ)
    {cSigma cP cXi : ℝ} (hcSigma : 0 ≤ cSigma) (hcP : 0 ≤ cP) (hcXi : 0 ≤ cXi)
    (hnu_pos : ∀ k ≥ 1, (d : ℝ) + 1 < nu k)
    (hstep : ∀ k ≥ 1, Sigma k = Sigma (k - 1) ∨
      (nu k = nu (k - 1) + 1 ∧
        Sigma k = ((nu (k - 1) - d - 1) / (nu k - d - 1)) • Sigma (k - 1) +
          (1 / (nu k - d - 1)) • (H k * P k * (H k)ᵀ) +
          (1 / (nu k - d - 1)) •
            Matrix.vecMulVec (y k - H k *ᵥ m k) (y k - H k *ᵥ m k)))
    (hSigma_bdd : ∀ k ≥ 1, frobNorm (Sigma (k - 1)) ≤ cSigma)
    (hP_bdd : ∀ k ≥ 1, frobNorm (H k * P k * (H k)ᵀ) ≤ cP)
    (hXi_bdd : ∀ k ≥ 1,
      frobNorm (Matrix.vecMulVec (y k - H k *ᵥ m k) (y k - H k *ᵥ m k)) ≤ cXi) :
    ∀ k ≥ 1, frobNorm (Sigma k - Sigma (k - 1)) ≤ (cSigma + cP + cXi) * (nu k - d - 1)⁻¹ := by
  intro k hk
  have hden : 0 < nu k - d - 1 := by linarith [hnu_pos k hk]
  rcases hstep k hk with htrunc | ⟨hnu_step, hfp⟩
  · rw [htrunc, sub_self, frobNorm_zero]
    positivity
  · have hdiff : Sigma k - Sigma (k - 1) =
        (nu k - d - 1)⁻¹ •
          (-Sigma (k - 1) + H k * P k * (H k)ᵀ +
            Matrix.vecMulVec (y k - H k *ᵥ m k) (y k - H k *ᵥ m k)) := by
      ext i j
      rw [hfp]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      have hne : nu k - d - 1 ≠ 0 := hden.ne'
      rw [hnu_step] at hne ⊢
      field_simp [hne]
      ring
    rw [hdiff, frobNorm_smul, abs_of_pos (inv_pos.mpr hden), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hden.le)
    calc frobNorm (-Sigma (k - 1) + H k * P k * (H k)ᵀ +
            Matrix.vecMulVec (y k - H k *ᵥ m k) (y k - H k *ᵥ m k))
        ≤ frobNorm (-Sigma (k - 1) + H k * P k * (H k)ᵀ) +
            frobNorm (Matrix.vecMulVec (y k - H k *ᵥ m k) (y k - H k *ᵥ m k)) :=
          frobNorm_add_le _ _
      _ ≤ (frobNorm (-Sigma (k - 1)) + frobNorm (H k * P k * (H k)ᵀ)) +
            frobNorm (Matrix.vecMulVec (y k - H k *ᵥ m k) (y k - H k *ᵥ m k)) := by
          gcongr; exact frobNorm_add_le _ _
      _ = frobNorm (Sigma (k - 1)) + frobNorm (H k * P k * (H k)ᵀ) +
            frobNorm (Matrix.vecMulVec (y k - H k *ᵥ m k) (y k - H k *ᵥ m k)) := by
          rw [frobNorm_neg]
      _ ≤ cSigma + cP + cXi := by
          linarith [hSigma_bdd k hk, hP_bdd k hk, hXi_bdd k hk]

/-- Summability of the harmonic-weighted VB-AKF step sizes `((k + 1)⁻¹ * (nu (k + 1) - d - 1)⁻¹)`
when `nu k = nu₀ + k` with `d + 1 < nu₀`. -/
theorem summable_inv_mul_vbakfWeight {d : ℕ} {nu₀ : ℝ} {nu : ℕ → ℝ}
    (hnu0 : (d : ℝ) + 1 < nu₀) (hnu : ∀ k : ℕ, nu k = nu₀ + k) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * (nu (k + 1) - d - 1)⁻¹) := by
  have hsum_sq : Summable (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) ^ 2)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact h.congr fun k ↦ by push_cast; rfl
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hsum_sq
  · have hpos : 0 < nu (k + 1) - d - 1 := by rw [hnu]; push_cast; linarith
    positivity
  · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hge : (k : ℝ) + 1 ≤ nu (k + 1) - d - 1 := by rw [hnu]; push_cast; linarith
    have hinv : (nu (k + 1) - d - 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
      inv_anti₀ hk1 hge
    calc ((k : ℝ) + 1)⁻¹ * (nu (k + 1) - d - 1)⁻¹
        ≤ ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr hk1.le)
      _ = 1 / ((k : ℝ) + 1) ^ 2 := by rw [one_div, sq, mul_inv]

/-! ### 2. Robbins–Monro Scale Update Bound -/

private lemma abs_exp_sub_one_le_exp_one_mul_abs {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - 1| ≤ Real.exp 1 * |t| := by
  have h1e : (1 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hexp_le : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr hlt.le
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), neg_sub, abs_of_neg hlt]
    have h1 : 1 - Real.exp t ≤ -t := by linarith [Real.add_one_le_exp t]
    nlinarith
  · simp
  · have ht1 : t ≤ 1 := (le_abs_self t).trans ht
    have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp hgt.le
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_ge), abs_of_pos hgt]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hgt
      Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
    rw [Real.exp_zero, sub_zero] at hslope
    have hce : Real.exp c ≤ Real.exp 1 := Real.exp_le_exp.mpr (hc.2.le.trans ht1)
    have hmul : Real.exp t - 1 = Real.exp c * t := by
      have := congrArg (· * t) hslope.symm
      rwa [div_mul_cancel₀ _ hgt.ne'] at this
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hce hgt.le

/-- **Robbins–Monro log-scale step bound**: for `0 < deltaLambda ≤ 1`,
`lamPrev ∈ [deltaLambda, deltaLambda⁻¹]`, `alphaBar, alphaK ∈ [0, 1]`, and `0 ≤ gammaK`, the
truncated log-scale update satisfies
`|vbamScaleUpdate deltaLambda alphaBar gammaK alphaK lamPrev - lamPrev| ≤
  (deltaLambda⁻¹ * exp 1) * gammaK`. -/
theorem abs_vbamScaleUpdate_sub_le {deltaLambda alphaBar gammaK alphaK lamPrev : ℝ}
    (hdelta : 0 < deltaLambda) (hdelta1 : deltaLambda ≤ 1)
    (hlam : lamPrev ∈ Set.Icc deltaLambda deltaLambda⁻¹)
    (halphaBar : alphaBar ∈ Set.Icc (0 : ℝ) 1) (halphaK : alphaK ∈ Set.Icc (0 : ℝ) 1)
    (hgamma : 0 ≤ gammaK) :
    |vbamScaleUpdate deltaLambda alphaBar gammaK alphaK lamPrev - lamPrev| ≤
      (deltaLambda⁻¹ * Real.exp 1) * gammaK := by
  have hdelta_le_inv : deltaLambda ≤ deltaLambda⁻¹ :=
    hdelta1.trans ((one_le_inv₀ hdelta).mpr hdelta1)
  have h1e : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rcases le_or_gt gammaK 1 with hgamma1 | hgamma1
  · have halpha_diff : |alphaK - alphaBar| ≤ 1 := abs_le.mpr
      ⟨by linarith [halphaBar.2, halphaK.1], by linarith [halphaBar.1, halphaK.2]⟩
    have ht_le : |gammaK * (alphaK - alphaBar)| ≤ gammaK := by
      rw [abs_mul, abs_of_nonneg hgamma]
      exact (mul_le_mul_of_nonneg_left halpha_diff hgamma).trans_eq (mul_one gammaK)
    have hcl := abs_clampInterval_sub_le (y := lamPrev * Real.exp (gammaK * (alphaK - alphaBar)))
      hlam
    rw [vbamScaleUpdate_def]
    calc |clampInterval deltaLambda deltaLambda⁻¹
            (lamPrev * Real.exp (gammaK * (alphaK - alphaBar))) - lamPrev|
        ≤ |lamPrev * Real.exp (gammaK * (alphaK - alphaBar)) - lamPrev| := hcl
      _ = lamPrev * |Real.exp (gammaK * (alphaK - alphaBar)) - 1| := by
          rw [show lamPrev * Real.exp (gammaK * (alphaK - alphaBar)) - lamPrev =
              lamPrev * (Real.exp (gammaK * (alphaK - alphaBar)) - 1) by ring, abs_mul,
            abs_of_pos (lt_of_lt_of_le hdelta hlam.1)]
      _ ≤ deltaLambda⁻¹ * (Real.exp 1 * |gammaK * (alphaK - alphaBar)|) :=
          mul_le_mul hlam.2 (abs_exp_sub_one_le_exp_one_mul_abs (ht_le.trans hgamma1))
            (abs_nonneg _) (inv_nonneg.mpr hdelta.le)
      _ ≤ deltaLambda⁻¹ * (Real.exp 1 * gammaK) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ht_le (Real.exp_pos 1).le) (inv_nonneg.mpr hdelta.le)
      _ = (deltaLambda⁻¹ * Real.exp 1) * gammaK := by ring
  · have hmem : vbamScaleUpdate deltaLambda alphaBar gammaK alphaK lamPrev ∈
        Set.Icc deltaLambda deltaLambda⁻¹ := clampInterval_mem_Icc hdelta_le_inv _
    have hdiff : |vbamScaleUpdate deltaLambda alphaBar gammaK alphaK lamPrev - lamPrev| ≤
        deltaLambda⁻¹ :=
      abs_le.mpr ⟨by linarith [hmem.1, hlam.2], by linarith [hmem.2, hlam.1]⟩
    have hinv_nn : 0 ≤ deltaLambda⁻¹ := inv_nonneg.mpr hdelta.le
    calc |vbamScaleUpdate deltaLambda alphaBar gammaK alphaK lamPrev - lamPrev|
        ≤ deltaLambda⁻¹ := hdiff
      _ = (deltaLambda⁻¹ * 1) * 1 := by ring
      _ ≤ (deltaLambda⁻¹ * Real.exp 1) * gammaK :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1e hinv_nn) hgamma1.le zero_le_one
            (mul_nonneg hinv_nn (Real.exp_pos 1).le)

/-! ### 3. Lemma 9 (`lem:kernel-diff`) -/

private lemma isFeasibleCov_smul_of_mem_Icc {d : ℕ} {deltaLambda mu₁ mu₂ lam : ℝ}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hdelta : 0 < deltaLambda) (hmu₁ : 0 < mu₁)
    (hmu₁₂ : mu₁ ≤ mu₂) (hlam : lam ∈ Set.Icc deltaLambda deltaLambda⁻¹)
    (hfeas : IsFeasibleCov mu₁ mu₂ Sigma) :
    IsFeasibleCov (deltaLambda * mu₁) (deltaLambda⁻¹ * mu₂) (lam • Sigma) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le hdelta hlam.1
  have hmu₂ : 0 < mu₂ := lt_of_lt_of_le hmu₁ hmu₁₂
  constructor
  · have heq : lam • Sigma - (deltaLambda * mu₁) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        lam • (Sigma - mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          ((lam - deltaLambda) * mu₁) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact (hfeas.1.smul hlam_pos.le).add
      (Matrix.PosSemidef.one.smul (mul_nonneg (sub_nonneg.mpr hlam.1) hmu₁.le))
  · have heq : (deltaLambda⁻¹ * mu₂) • (1 : Matrix (Fin d) (Fin d) ℝ) - lam • Sigma =
        lam • (mu₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - Sigma) +
          ((deltaLambda⁻¹ - lam) * mu₂) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact (hfeas.2.smul hlam_pos.le).add
      (Matrix.PosSemidef.one.smul (mul_nonneg (sub_nonneg.mpr hlam.2) hmu₂.le))

private lemma tvDist_vbamKernel_le_split {d : ℕ} {piHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpi : Measurable piHat) {deltaLambda mu₁ mu₂ : ℝ} (hdelta : 0 < deltaLambda)
    (hdelta1 : deltaLambda ≤ 1) (hmu₁ : 0 < mu₁) (hmu₁₂ : mu₁ ≤ mu₂)
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ∈ Set.Icc deltaLambda deltaLambda⁻¹)
    (hlam₂ : lam₂ ∈ Set.Icc deltaLambda deltaLambda⁻¹)
    {Sigma₁ Sigma₂ : Matrix (Fin d) (Fin d) ℝ}
    (hSigma₁ : IsFeasibleCov mu₁ mu₂ Sigma₁) (hSigma₂ : IsFeasibleCov mu₁ mu₂ Sigma₂)
    (theta : EuclideanSpace ℝ (Fin d)) :
    tvDist (vbamKernel piHat lam₁ Sigma₁ theta) (vbamKernel piHat lam₂ Sigma₂ theta) ≤
      (Real.sqrt (deltaLambda⁻¹ * mu₂ / 2) /
          ((deltaLambda * mu₁) * Real.sqrt (deltaLambda * mu₁))) *
        (|lam₁ - lam₂| * (Real.sqrt d * mu₂) + deltaLambda⁻¹ * frobNorm (Sigma₁ - Sigma₂)) := by
  have hdelta_le_inv : deltaLambda ≤ deltaLambda⁻¹ :=
    hdelta1.trans ((one_le_inv₀ hdelta).mpr hdelta1)
  have hmu₁' : 0 < deltaLambda * mu₁ := mul_pos hdelta hmu₁
  have hmu₁₂' : deltaLambda * mu₁ ≤ deltaLambda⁻¹ * mu₂ :=
    mul_le_mul hdelta_le_inv hmu₁₂ hmu₁.le (inv_nonneg.mpr hdelta.le)
  have h1 := isFeasibleCov_smul_of_mem_Icc hdelta hmu₁ hmu₁₂ hlam₁ hSigma₁
  have h2 := isFeasibleCov_smul_of_mem_Icc hdelta hmu₁ hmu₁₂ hlam₂ hSigma₂
  have htv := tvDist_covGaussianRWMHKernel_le_frobenius hpi hmu₁' hmu₁₂' h1.1 h1.2 h2.1 h2.2 theta
  have hfro_eq : Real.sqrt (∑ i, ∑ j, ((lam₁ • Sigma₁) i j - (lam₂ • Sigma₂) i j) ^ 2) =
      frobNorm (lam₁ • Sigma₁ - lam₂ • Sigma₂) := (frobNorm_sub_eq_sqrt _ _).symm
  rw [hfro_eq] at htv
  have hsplit : lam₁ • Sigma₁ - lam₂ • Sigma₂ =
      (lam₁ - lam₂) • Sigma₁ + lam₂ • (Sigma₁ - Sigma₂) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hSigma₁_frob : frobNorm Sigma₁ ≤ Real.sqrt d * mu₂ :=
    frobNorm_le_of_posSemidef_le (posSemidef_of_isFeasibleCov hmu₁ hSigma₁)
      (lt_of_lt_of_le hmu₁ hmu₁₂).le hSigma₁.2
  have hlam₂_abs : |lam₂| ≤ deltaLambda⁻¹ := by
    rw [abs_of_pos (lt_of_lt_of_le hdelta hlam₂.1)]; exact hlam₂.2
  have hfro_le : frobNorm (lam₁ • Sigma₁ - lam₂ • Sigma₂) ≤
      |lam₁ - lam₂| * (Real.sqrt d * mu₂) + deltaLambda⁻¹ * frobNorm (Sigma₁ - Sigma₂) := by
    rw [hsplit]
    calc frobNorm ((lam₁ - lam₂) • Sigma₁ + lam₂ • (Sigma₁ - Sigma₂))
        ≤ frobNorm ((lam₁ - lam₂) • Sigma₁) + frobNorm (lam₂ • (Sigma₁ - Sigma₂)) :=
          frobNorm_add_le _ _
      _ = |lam₁ - lam₂| * frobNorm Sigma₁ + |lam₂| * frobNorm (Sigma₁ - Sigma₂) := by
          rw [frobNorm_smul, frobNorm_smul]
      _ ≤ |lam₁ - lam₂| * (Real.sqrt d * mu₂) + deltaLambda⁻¹ * frobNorm (Sigma₁ - Sigma₂) :=
          add_le_add (mul_le_mul_of_nonneg_left hSigma₁_frob (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hlam₂_abs (frobNorm_nonneg _))
  exact htv.trans (mul_le_mul_of_nonneg_left hfro_le (by positivity))

/-- **Uniform kernel difference bound in total variation (Lemma 9)**: if the feasible covariance
and scale sequences satisfy `‖Σ_k - Σ_{k-1}‖_F ≤ cSigmaDiff * a_k` and
`|λ_k - λ_{k-1}| ≤ cLambda * γ_k`, then there exists `cD > 0` independent of `k` and `θ` such
that `tvDist (Π_{λ_k Σ_k}(θ, ·)) (Π_{λ_{k-1} Σ_{k-1}}(θ, ·)) ≤ cD * (a_k + γ_k)`. -/
theorem lem_kernel_diff_tvDist {d : ℕ} {piHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpi : Measurable piHat) {deltaLambda mu₁ mu₂ : ℝ} (hdelta : 0 < deltaLambda)
    (hdelta1 : deltaLambda ≤ 1) (hmu₁ : 0 < mu₁) (hmu₁₂ : mu₁ ≤ mu₂)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc deltaLambda deltaLambda⁻¹)
    (Sigma : ℕ → Matrix (Fin d) (Fin d) ℝ) (hSigma : ∀ k, IsFeasibleCov mu₁ mu₂ (Sigma k))
    (a gamma : ℕ → ℝ) (ha : ∀ k ≥ 1, 0 ≤ a k) (hgamma : ∀ k ≥ 1, 0 ≤ gamma k)
    {cSigmaDiff cLambda : ℝ} (hcSigma : 0 ≤ cSigmaDiff) (hcLambda : 0 ≤ cLambda)
    (hSigma_diff : ∀ k ≥ 1, frobNorm (Sigma k - Sigma (k - 1)) ≤ cSigmaDiff * a k)
    (hlam_diff : ∀ k ≥ 1, |lam k - lam (k - 1)| ≤ cLambda * gamma k) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ k ≥ 1, ∀ theta : EuclideanSpace ℝ (Fin d),
      tvDist (vbamKernel piHat (lam k) (Sigma k) theta)
        (vbamKernel piHat (lam (k - 1)) (Sigma (k - 1)) theta) ≤ cD * (a k + gamma k) := by
  let cDelta : ℝ := Real.sqrt (deltaLambda⁻¹ * mu₂ / 2) /
    ((deltaLambda * mu₁) * Real.sqrt (deltaLambda * mu₁))
  have hcDelta_pos : 0 < cDelta := by
    have hmu₂ : 0 < mu₂ := lt_of_lt_of_le hmu₁ hmu₁₂
    dsimp only [cDelta]; positivity
  let cD : ℝ := cDelta * (deltaLambda⁻¹ * cSigmaDiff + cLambda * (Real.sqrt d * mu₂) + 1)
  have hcD_pos : 0 < cD := by
    have hmu₂ : 0 < mu₂ := lt_of_lt_of_le hmu₁ hmu₁₂
    dsimp only [cD]; positivity
  refine ⟨cD, hcD_pos, fun k hk theta ↦ ?_⟩
  have h1 := tvDist_vbamKernel_le_split hpi hdelta hdelta1 hmu₁ hmu₁₂ (hlam k) (hlam (k - 1))
    (hSigma k) (hSigma (k - 1)) theta
  have hmu₂ : 0 < mu₂ := lt_of_lt_of_le hmu₁ hmu₁₂
  have hinner : |lam k - lam (k - 1)| * (Real.sqrt d * mu₂) +
      deltaLambda⁻¹ * frobNorm (Sigma k - Sigma (k - 1)) ≤
      (deltaLambda⁻¹ * cSigmaDiff + cLambda * (Real.sqrt d * mu₂) + 1) * (a k + gamma k) := by
    have hA : |lam k - lam (k - 1)| * (Real.sqrt d * mu₂) ≤
        cLambda * (Real.sqrt d * mu₂) * gamma k := by
      calc |lam k - lam (k - 1)| * (Real.sqrt d * mu₂)
          ≤ (cLambda * gamma k) * (Real.sqrt d * mu₂) :=
            mul_le_mul_of_nonneg_right (hlam_diff k hk) (by positivity)
        _ = cLambda * (Real.sqrt d * mu₂) * gamma k := by ring
    have hB : deltaLambda⁻¹ * frobNorm (Sigma k - Sigma (k - 1)) ≤
        deltaLambda⁻¹ * cSigmaDiff * a k := by
      calc deltaLambda⁻¹ * frobNorm (Sigma k - Sigma (k - 1))
          ≤ deltaLambda⁻¹ * (cSigmaDiff * a k) :=
            mul_le_mul_of_nonneg_left (hSigma_diff k hk) (inv_nonneg.mpr hdelta.le)
        _ = deltaLambda⁻¹ * cSigmaDiff * a k := by ring
    have ha_nn : 0 ≤ a k := ha k hk
    have hgamma_nn : 0 ≤ gamma k := hgamma k hk
    nlinarith [mul_nonneg (inv_nonneg.mpr hdelta.le) hcSigma,
      mul_nonneg hcLambda (mul_nonneg (Real.sqrt_nonneg d) hmu₂.le)]
  exact h1.trans
    ((mul_le_mul_of_nonneg_left hinner hcDelta_pos.le).trans_eq (by dsimp only [cD]; ring))

/-- **Uniform kernel difference bound on bounded observables (Lemma 9, integral form)**:
there exists `cD > 0` independent of `k`, `θ`, and `f` such that for all `k ≥ 1`, all `θ`,
and every measurable `f` with `|f| ≤ 1`,
`|Π_{λ_k Σ_k} f(θ) - Π_{λ_{k-1} Σ_{k-1}} f(θ)| ≤ (2 * cD) * (a_k + γ_k)`. -/
theorem lem_kernel_diff_integral {d : ℕ} {piHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpi : Measurable piHat) {deltaLambda mu₁ mu₂ : ℝ} (hdelta : 0 < deltaLambda)
    (hdelta1 : deltaLambda ≤ 1) (hmu₁ : 0 < mu₁) (hmu₁₂ : mu₁ ≤ mu₂)
    (lam : ℕ → ℝ) (hlam : ∀ k, lam k ∈ Set.Icc deltaLambda deltaLambda⁻¹)
    (Sigma : ℕ → Matrix (Fin d) (Fin d) ℝ) (hSigma : ∀ k, IsFeasibleCov mu₁ mu₂ (Sigma k))
    (a gamma : ℕ → ℝ) (ha : ∀ k ≥ 1, 0 ≤ a k) (hgamma : ∀ k ≥ 1, 0 ≤ gamma k)
    {cSigmaDiff cLambda : ℝ} (hcSigma : 0 ≤ cSigmaDiff) (hcLambda : 0 ≤ cLambda)
    (hSigma_diff : ∀ k ≥ 1, frobNorm (Sigma k - Sigma (k - 1)) ≤ cSigmaDiff * a k)
    (hlam_diff : ∀ k ≥ 1, |lam k - lam (k - 1)| ≤ cLambda * gamma k) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ k ≥ 1, ∀ theta : EuclideanSpace ℝ (Fin d),
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
        |(∫ x, f x ∂(vbamKernel piHat (lam k) (Sigma k) theta)) -
            ∫ x, f x ∂(vbamKernel piHat (lam (k - 1)) (Sigma (k - 1)) theta)| ≤
          (2 * cD) * (a k + gamma k) := by
  obtain ⟨cD, hcD, htv⟩ := lem_kernel_diff_tvDist hpi hdelta hdelta1 hmu₁ hmu₁₂ lam hlam Sigma
    hSigma a gamma ha hgamma hcSigma hcLambda hSigma_diff hlam_diff
  refine ⟨cD, hcD, fun k hk theta f hf hf_bdd ↦ ?_⟩
  have hpd : ∀ j : ℕ, (lam j • Sigma j).PosDef := fun j ↦
    (posDef_of_isFeasibleCov hmu₁ (hSigma j)).smul (lt_of_lt_of_le hdelta (hlam j).1)
  have : IsMarkovKernel (vbamKernel piHat (lam k) (Sigma k)) :=
    isMarkovKernel_covGaussianRWMHKernel hpi (hpd k)
  have : IsMarkovKernel (vbamKernel piHat (lam (k - 1)) (Sigma (k - 1))) :=
    isMarkovKernel_covGaussianRWMHKernel hpi (hpd (k - 1))
  have hint := abs_integral_sub_integral_le_mul_tvDist
    (α := vbamKernel piHat (lam k) (Sigma k) theta)
    (β := vbamKernel piHat (lam (k - 1)) (Sigma (k - 1)) theta) hf hf_bdd
  rw [one_mul] at hint
  have hle := htv k hk theta
  have hnn : 0 ≤ a k + gamma k := add_nonneg (ha k hk) (hgamma k hk)
  nlinarith

/-! ### 4. Jointly Measurable Parameterized VBAM Kernel and Theorem 1 (`th:slln` Core) -/

/-- Feasible VBAM parameter space: pairs `(λ, Σ)` with `λ ∈ [deltaLambda, deltaLambda⁻¹]` and
`mu₁ • 1 ≤ Σ ≤ mu₂ • 1`. -/
abbrev FeasibleVBAMParam (d : ℕ) (deltaLambda mu₁ mu₂ : ℝ) :=
  {p : ℝ × Matrix (Fin d) (Fin d) ℝ //
    p.1 ∈ Set.Icc deltaLambda deltaLambda⁻¹ ∧ IsFeasibleCov mu₁ mu₂ p.2}

private lemma continuous_covGaussianRWStepPDF_joint {d : ℕ} {deltaLambda mu₁ mu₂ : ℝ}
    (hdelta : 0 < deltaLambda) (hmu₁ : 0 < mu₁) :
    Continuous (fun q : (FeasibleVBAMParam d deltaLambda mu₁ mu₂ × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      covGaussianRWStepPDF (q.1.1.1.1 • q.1.1.1.2) q.1.2 q.2) := by
  let S : FeasibleVBAMParam d deltaLambda mu₁ mu₂ → Matrix (Fin d) (Fin d) ℝ :=
    fun ϑ ↦ ϑ.1.1 • ϑ.1.2
  have hS_cont : Continuous S := by
    have h1 : Continuous (fun ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ↦ ϑ.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have h2 : Continuous (fun ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ↦ ϑ.1.2) :=
      continuous_snd.comp continuous_subtype_val
    exact h1.smul h2
  have hS_det_pos : ∀ ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂, 0 < (S ϑ).det := fun ϑ ↦
    ((posDef_of_isFeasibleCov hmu₁ ϑ.2.2).smul (lt_of_lt_of_le hdelta ϑ.2.1.1)).det_pos
  have hdet_cont : Continuous (fun ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ↦ (S ϑ).det) :=
    hS_cont.matrix_det
  have hinv_cont : Continuous (fun ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ↦ (S ϑ)⁻¹) := by
    have heq : (fun ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ↦ (S ϑ)⁻¹) =
        fun ϑ ↦ (S ϑ).det⁻¹ • (S ϑ).adjugate := by
      ext ϑ i j; rw [Matrix.inv_def]; simp
    rw [heq]
    exact (hdet_cont.inv₀ fun ϑ ↦ (hS_det_pos ϑ).ne').smul hS_cont.matrix_adjugate
  have hfun : (fun q : (FeasibleVBAMParam d deltaLambda mu₁ mu₂ × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      covGaussianRWStepPDF (q.1.1.1.1 • q.1.1.1.2) q.1.2 q.2) =
      fun q ↦ (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
        (S q.1.1).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(∑ i : Fin d, ∑ j : Fin d,
          (q.2 i - q.1.2 i) * ((S q.1.1)⁻¹ i j * (q.2 j - q.1.2 j))) / 2) := by
    ext ⟨⟨ϑ, x⟩, y⟩
    simp only [covGaussianRWStepPDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def, S]
    congr 3
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, PiLp.sub_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun]
  have hdet_rpow : Continuous (fun q : (FeasibleVBAMParam d deltaLambda mu₁ mu₂ ×
        EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      (S q.1.1).det ^ (-(1 : ℝ) / 2)) :=
    (hdet_cont.comp (continuous_fst.comp continuous_fst)).rpow continuous_const
      (fun q ↦ Or.inl (hS_det_pos q.1.1).ne')
  let Q := (FeasibleVBAMParam d deltaLambda mu₁ mu₂ × EuclideanSpace ℝ (Fin d)) ×
    EuclideanSpace ℝ (Fin d)
  have hsum_cont : ∀ (s : Finset (Fin d)) (f : Fin d → Q → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun a : Q ↦ ∑ i ∈ s, f i a) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hquad : Continuous (fun q : Q ↦
      ∑ i : Fin d, ∑ j : Fin d,
        (q.2 i - q.1.2 i) * ((S q.1.1)⁻¹ i j * (q.2 j - q.1.2 j))) := by
    refine hsum_cont Finset.univ _ fun i _ ↦ hsum_cont Finset.univ _ fun j _ ↦ ?_
    have hi : Continuous (fun q : Q ↦ q.2 i - q.1.2 i) :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd).sub
        ((PiLp.continuous_apply 2 _ i).comp (continuous_snd.comp continuous_fst))
    have hj : Continuous (fun q : Q ↦ q.2 j - q.1.2 j) :=
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd).sub
        ((PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp continuous_fst))
    have hij : Continuous (fun q : Q ↦ (S q.1.1)⁻¹ i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (hinv_cont.comp (continuous_fst.comp continuous_fst)))
    exact hi.mul (hij.mul hj)
  exact (continuous_const.mul hdet_rpow).mul (Real.continuous_exp.comp (hquad.neg.div_const 2))

/-- **Jointly measurable parameterized VBAM Markov transition kernel** mapping
`((λ, Σ), θ)` to `vbamKernel piHat λ Σ θ` on `FeasibleVBAMParam d deltaLambda mu₁ mu₂ × ℝ^d`. -/
def vbamParamKernel {d : ℕ} (piHat : EuclideanSpace ℝ (Fin d) → ℝ) (hpi : Measurable piHat)
    {deltaLambda mu₁ mu₂ : ℝ} (hdelta : 0 < deltaLambda) (hmu₁ : 0 < mu₁) :
    Kernel (FeasibleVBAMParam d deltaLambda mu₁ mu₂ × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) where
  toFun p := vbamKernel piHat p.1.1.1 p.1.1.2 p.2
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    let p_target : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (piHat z)
    let α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      targetRatioAcceptProb p_target
    have hα_meas : Measurable (Function.uncurry α) :=
      measurable_uncurry_targetRatioAcceptProb hpi.ennreal_ofReal
    let q : (FeasibleVBAMParam d deltaLambda mu₁ mu₂ × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun p y ↦ ENNReal.ofReal (covGaussianRWStepPDF (p.1.1.1 • p.1.1.2) p.2 y)
    have hq_meas : Measurable (Function.uncurry q) :=
      (continuous_covGaussianRWStepPDF_joint hdelta hmu₁).measurable.ennreal_ofReal
    have heval : (fun p : FeasibleVBAMParam d deltaLambda mu₁ mu₂ × EuclideanSpace ℝ (Fin d) ↦
        vbamKernel piHat p.1.1.1 p.1.1.2 p.2 A) =
        fun p ↦ (∫⁻ y in A, q p y * α p.2 y ∂volume) +
          A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) p.2 *
            ∫⁻ y, q p y * (1 - α p.2 y) ∂volume := by
      ext ⟨ϑ, x⟩
      let qϑ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        fun z w ↦ ENNReal.ofReal (covGaussianRWStepPDF (ϑ.1.1 • ϑ.1.2) z w)
      have hqϑ_meas : Measurable (Function.uncurry qϑ) :=
        (measurable_uncurry_covGaussianRWStepPDF (ϑ.1.1 • ϑ.1.2)).ennreal_ofReal
      have : IsSFiniteKernel (proposalDensityKernel volume qϑ) :=
        isSFiniteKernel_proposalDensityKernel volume (fun _ _ ↦ ENNReal.ofReal_ne_top)
      have hsub_meas : Measurable (fun y ↦ 1 - α x y) :=
        measurable_const.sub hα_meas.of_uncurry_left
      rw [vbamKernel_def, covGaussianRWMHKernel_def,
        mhKernel_eq_acceptRejectKernel_of_symm volume hpi.ennreal_ofReal hqϑ_meas
          (fun z w ↦ congrArg ENNReal.ofReal (covGaussianRWStepPDF_symm _ z w))
          (fun _ _ ↦ ENNReal.ofReal_ne_top),
        acceptRejectKernel_apply' _ hα_meas x hA,
        proposalDensityKernel_apply volume hqϑ_meas x,
        setLIntegral_withDensity_eq_setLIntegral_mul volume hqϑ_meas.of_uncurry_left
          hα_meas.of_uncurry_left hA,
        lintegral_withDensity_eq_lintegral_mul volume hqϑ_meas.of_uncurry_left hsub_meas]
      rfl
    rw [heval]
    have hterm1 : Measurable (fun p : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ×
        EuclideanSpace ℝ (Fin d) ↦ ∫⁻ y in A, q p y * α p.2 y ∂volume) := by
      have hα_prod : Measurable (fun r : (FeasibleVBAMParam d deltaLambda mu₁ mu₂ ×
          EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ α r.1.2 r.2) :=
        hα_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      exact (hq_meas.mul hα_prod).lintegral_prod_right'
    have hterm2 : Measurable (fun p : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ×
        EuclideanSpace ℝ (Fin d) ↦ ∫⁻ y, q p y * (1 - α p.2 y) ∂volume) := by
      have hα_prod : Measurable (fun r : (FeasibleVBAMParam d deltaLambda mu₁ mu₂ ×
          EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ 1 - α r.1.2 r.2) :=
        measurable_const.sub
          (hα_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact (hq_meas.mul hα_prod).lintegral_prod_right'
    have hind : Measurable (fun p : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ×
        EuclideanSpace ℝ (Fin d) ↦
        A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) p.2) :=
      (measurable_const.indicator hA).comp measurable_snd
    exact hterm1.add (hind.mul hterm2)

/-- Pointwise evaluation of `vbamParamKernel`. -/
@[simp]
theorem vbamParamKernel_apply {d : ℕ} (piHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (hpi : Measurable piHat) {deltaLambda mu₁ mu₂ : ℝ} (hdelta : 0 < deltaLambda) (hmu₁ : 0 < mu₁)
    (ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂) (x : EuclideanSpace ℝ (Fin d)) :
    vbamParamKernel piHat hpi hdelta hmu₁ (ϑ, x) = vbamKernel piHat ϑ.1.1 ϑ.1.2 x := by rfl

/-- Fixing the parameter `ϑ` in `vbamParamKernel` recovers `vbamKernel piHat ϑ.1.1 ϑ.1.2`. -/
theorem sliceKernel_vbamParamKernel_apply {d : ℕ} (piHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (hpi : Measurable piHat) {deltaLambda mu₁ mu₂ : ℝ} (hdelta : 0 < deltaLambda) (hmu₁ : 0 < mu₁)
    (ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂) (x : EuclideanSpace ℝ (Fin d)) :
    sliceKernel (vbamParamKernel piHat hpi hdelta hmu₁) ϑ x = vbamKernel piHat ϑ.1.1 ϑ.1.2 x :=
  sliceKernel_apply _ ϑ x

/-- `vbamParamKernel` is a Markov kernel. -/
theorem isMarkovKernel_vbamParamKernel {d : ℕ} (piHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (hpi : Measurable piHat) {deltaLambda mu₁ mu₂ : ℝ} (hdelta : 0 < deltaLambda)
    (hmu₁ : 0 < mu₁) :
    IsMarkovKernel (vbamParamKernel (mu₂ := mu₂) piHat hpi hdelta hmu₁) := by
  refine ⟨fun ⟨ϑ, x⟩ ↦ ?_⟩
  have hpd : (ϑ.1.1 • ϑ.1.2).PosDef :=
    (posDef_of_isFeasibleCov hmu₁ ϑ.2.2).smul (lt_of_lt_of_le hdelta ϑ.2.1.1)
  have := isMarkovKernel_covGaussianRWMHKernel hpi hpd
  exact IsMarkovKernel.isProbabilityMeasure x

/-- **Strong Law of Large Numbers for VBAM under diminishing adaptation (Theorem 1 core)**:
for a bounded, compactly supported target density `piHat` (`0 ≤ piHat ≤ M_pi`, `0 < ∫ piHat`,
`piHat x = 0` for `‖x‖ > R`) and an adapted feasible VBAM chain `(Θ_k, X_k)` starting in
`{x | 0 < piHat x}` with diminishing covariance and scale increments satisfying
`∑ a_k / (k + 1) < ∞` and `∑ gamma_k / (k + 1) < ∞`, the Cesàro averages
`n⁻¹ * ∑_{k=1}^n f(X_k)` converge almost surely to `∫ f dπ` for every bounded measurable `f`. -/
theorem th_slln_of_diminishing {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {piHat : EuclideanSpace ℝ (Fin d) → ℝ} (hpi : Measurable piHat)
    {M_pi R deltaLambda mu₁ mu₂ : ℝ} (hM_pos : 0 < M_pi) (hdelta : 0 < deltaLambda)
    (hdelta1 : deltaLambda ≤ 1) (hmu₁ : 0 < mu₁) (hmu₁₂ : mu₁ ≤ mu₂)
    (hpi_nonneg : ∀ x, 0 ≤ piHat x) (hpi_le : ∀ x, piHat x ≤ M_pi)
    (hpi_int_pos : 0 < ∫ x, piHat x ∂volume)
    (hR_supp : ∀ x, R < ‖x‖ → piHat x = 0)
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ k, Measurable[ℱ k] (X k))
    {Θ_proc : ℕ → Ω → FeasibleVBAMParam d deltaLambda mu₁ mu₂}
    (hΘ_meas : ∀ k, Measurable[ℱ k] (Θ_proc k))
    (hX0 : ∀ᵐ ω ∂P, 0 < piHat (X 0 ω))
    (hstep : ∀ k ⦃A : Set (EuclideanSpace ℝ (Fin d))⦄, MeasurableSet A →
      P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
        fun ω ↦ (vbamParamKernel piHat hpi hdelta hmu₁ (Θ_proc k ω, X k ω)).real A)
    {a gamma : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k) (hgamma_nn : ∀ k, 0 ≤ gamma k)
    {cSigma cLambda : Ω → ℝ} (hcSigma_nn : ∀ ω, 0 ≤ cSigma ω) (hcLambda_nn : ∀ ω, 0 ≤ cLambda ω)
    (hdim : ∀ᵐ ω ∂P, ∀ k : ℕ,
      frobNorm ((Θ_proc (k + 1) ω).1.2 - (Θ_proc k ω).1.2) ≤ cSigma ω * a k ∧
        |(Θ_proc (k + 1) ω).1.1 - (Θ_proc k ω).1.1| ≤ cLambda ω * gamma k)
    (ha_sum : Summable (fun k : ℕ ↦ a k / ((k : ℝ) + 1)))
    (hgamma_sum : Summable (fun k : ℕ ↦ gamma k / ((k : ℝ) + 1)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {C_f : ℝ} (hf_bdd : ∀ x, |f x| ≤ C_f) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, f (X k ω))
      atTop (𝓝 (∫ x, f x ∂(normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (piHat x))))) :=
  by
  let K := vbamParamKernel (mu₂ := mu₂) piHat hpi hdelta hmu₁
  have : IsMarkovKernel K := isMarkovKernel_vbamParamKernel (mu₂ := mu₂) piHat hpi hdelta hmu₁
  let π := normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (piHat x))
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 < piHat x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hpi
  have hpi_int : Integrable piHat volume := by
    by_contra hni; rw [integral_undef hni] at hpi_int_pos; exact lt_irrefl 0 hpi_int_pos
  have hZ_eq : ∫⁻ x, ENNReal.ofReal (piHat x) ∂volume = ENNReal.ofReal (∫ x, piHat x ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hpi_int (ae_of_all volume hpi_nonneg)).symm
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_normalizedDensityMeasure
      (by rw [hZ_eq, ENNReal.ofReal_pos]; exact hpi_int_pos)
      (by rw [hZ_eq]; exact ENNReal.ofReal_ne_top)
  have hpiS : π Sᶜ = 0 := by
    rw [normalizedDensityMeasure_apply volume _ hS.compl]
    have hzero : ∫⁻ x in Sᶜ, ENNReal.ofReal (piHat x) ∂volume = 0 :=
      (setLIntegral_eq_zero_iff hS.compl hpi.ennreal_ofReal).mpr
        (ae_of_all volume fun x hx ↦ ENNReal.ofReal_of_nonpos (not_lt.mp hx))
    rw [hzero, mul_zero]
  have hstay : ∀ ϑ x, x ∈ S → K (ϑ, x) Sᶜ = 0 := fun ϑ x hx ↦
    covGaussianRWMHKernel_apply_support_compl hpi hx
  have hslice_eq : ∀ ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂,
      sliceKernel K ϑ = vbamKernel piHat ϑ.1.1 ϑ.1.2 := fun ϑ ↦ by
    ext x A hA; rw [sliceKernel_vbamParamKernel_apply]
  have hinv : ∀ ϑ, (sliceKernel K ϑ).Invariant π := fun ϑ ↦ by
    rw [hslice_eq ϑ]
    have hpd : (ϑ.1.1 • ϑ.1.2).PosDef :=
      (posDef_of_isFeasibleCov hmu₁ ϑ.2.2).smul (lt_of_lt_of_le hdelta ϑ.2.1.1)
    exact invariant_covGaussianRWMHKernel hpi hpd
  have hdelta_le_inv : deltaLambda ≤ deltaLambda⁻¹ :=
    hdelta1.trans ((one_le_inv₀ hdelta).mpr hdelta1)
  have hmu₁' : 0 < deltaLambda * mu₁ := mul_pos hdelta hmu₁
  have hmu₁₂' : deltaLambda * mu₁ ≤ deltaLambda⁻¹ * mu₂ :=
    mul_le_mul hdelta_le_inv hmu₁₂ hmu₁.le (inv_nonneg.mpr hdelta.le)
  let ε : ℝ := ((∫ x, piHat x ∂volume) / M_pi) *
    (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
    (deltaLambda⁻¹ * mu₂) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
    Real.exp (-2 * R ^ 2 / (deltaLambda * mu₁))
  have hmu₂ : 0 < mu₂ := lt_of_lt_of_le hmu₁ hmu₁₂
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hdoeb : ∀ ϑ, IsSmallSetDoeblinMinorized (sliceKernel K ϑ) S ε π := fun ϑ ↦ by
    rw [hslice_eq ϑ]
    have hfeas' := isFeasibleCov_smul_of_mem_Icc hdelta hmu₁ hmu₁₂ ϑ.2.1 ϑ.2.2
    exact (isSmallSetDoeblinMinorized_covGaussianRWMHKernel hpi hM_pos hmu₁' hmu₁₂'
      hpi_nonneg hpi_le hpi_int_pos hR_supp hfeas'.1 hfeas'.2).2
  let cDelta : ℝ := Real.sqrt (deltaLambda⁻¹ * mu₂ / 2) /
    ((deltaLambda * mu₁) * Real.sqrt (deltaLambda * mu₁))
  have hcDelta_pos : 0 < cDelta := by dsimp only [cDelta]; positivity
  let D : ℕ → Ω → ℝ := fun k ω ↦
    cDelta * (cLambda ω * (Real.sqrt d * mu₂) * gamma k + deltaLambda⁻¹ * cSigma ω * a k)
  have hD_nn : ∀ k ω, 0 ≤ D k ω := fun k ω ↦ by
    dsimp only [D]
    have h1 := hcLambda_nn ω
    have h2 := hcSigma_nn ω
    have h3 := hgamma_nn k
    have h4 := ha_nn k
    positivity
  have hD_bound : ∀ᵐ ω ∂P, ∀ k, ∀ y ∈ S,
      tvDist (K (Θ_proc (k + 1) ω, y)) (K (Θ_proc k ω, y)) ≤ D k ω := by
    refine hdim.mono fun ω hω k y _ ↦ ?_
    obtain ⟨hSigmak, hlamk⟩ := hω k
    have htv := tvDist_vbamKernel_le_split hpi hdelta hdelta1 hmu₁ hmu₁₂
      (Θ_proc (k + 1) ω).2.1 (Θ_proc k ω).2.1 (Θ_proc (k + 1) ω).2.2 (Θ_proc k ω).2.2 y
    refine htv.trans ?_
    dsimp only [D, cDelta]
    refine mul_le_mul_of_nonneg_left ?_ hcDelta_pos.le
    refine add_le_add ?_ ?_
    · calc |(Θ_proc (k + 1) ω).1.1 - (Θ_proc k ω).1.1| * (Real.sqrt d * mu₂)
          ≤ (cLambda ω * gamma k) * (Real.sqrt d * mu₂) :=
            mul_le_mul_of_nonneg_right hlamk (by positivity)
        _ = cLambda ω * (Real.sqrt d * mu₂) * gamma k := by ring
    · calc deltaLambda⁻¹ * frobNorm ((Θ_proc (k + 1) ω).1.2 - (Θ_proc k ω).1.2)
          ≤ deltaLambda⁻¹ * (cSigma ω * a k) :=
            mul_le_mul_of_nonneg_left hSigmak (inv_nonneg.mpr hdelta.le)
        _ = deltaLambda⁻¹ * cSigma ω * a k := by ring
  have hD_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ D k ω / ((k : ℝ) + 1)) :=
    ae_of_all P fun ω ↦ by
      have h1 := hgamma_sum.mul_left (cDelta * (cLambda ω * (Real.sqrt d * mu₂)))
      have h2 := ha_sum.mul_left (cDelta * (deltaLambda⁻¹ * cSigma ω))
      exact (h1.add h2).congr fun k ↦ by dsimp only [D]; ring
  exact ae_tendsto_cesaro_adaptiveMarkov hS hpiS hstay hinv hε_pos hdoeb
    hX_meas hΘ_meas hX0 hstep hD_nn hD_bound hD_sum hf_meas hf_bdd

/-! ### 5. Remark 10 on Student-`t` Proposal Kernel (1D Reversibility/Invariance) -/

/-- The radial Student-`t` step weight `studentTRWStepPDF` (evaluating the 1D Student-`t` density
on `‖y - x‖`) is jointly measurable on `ℝ^d × ℝ^d`. -/
theorem measurable_uncurry_studentTRWStepPDF {d : ℕ} (nu : ℝ) :
    Measurable (Function.uncurry (studentTRWStepPDF (d := d) nu)) := by
  have heq : Function.uncurry (studentTRWStepPDF (d := d) nu) =
      fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        TauCeti.Probability.studentTPDFReal nu ‖p.2 - p.1‖ := by
    ext ⟨x, y⟩; rfl
  rw [heq]
  exact (TauCeti.Probability.measurable_studentTPDFReal nu).comp
    (continuous_norm.comp (continuous_snd.sub continuous_fst)).measurable

/-- In dimension `d = 1`, for `nu > 0`, the Student-`t` random-walk step density integrates to `1`
against Lebesgue measure from every starting state `x`. -/
theorem lintegral_studentTRWStepPDF_finOne_eq_one {nu : ℝ} (hnu : 0 < nu)
    (x : EuclideanSpace ℝ (Fin 1)) :
    ∫⁻ y, ENNReal.ofReal (studentTRWStepPDF nu x y) ∂volume = 1 := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let φ : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans e
  have htoLp : MeasurePreserving ⇑(MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) volume volume := by
    simpa [MeasurableEquiv.coe_toLp] using PiLp.volume_preserving_toLp (Fin 1)
  have hφ_mp : MeasurePreserving φ volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (MeasurePreserving.symm (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) htoLp)
  have hφ_eq : ∀ z : EuclideanSpace ℝ (Fin 1), φ z = z 0 := fun z ↦ by
    simp [φ, e, Fin.default_eq_zero]
  have hnorm_eq : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y - x‖ = |φ y - φ x| := fun y ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
    simp [hφ_eq, Real.norm_eq_abs]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (studentTRWStepPDF nu x y)) =
      fun y ↦ TauCeti.Probability.studentTPDF nu (φ y - φ x) := by
    ext y
    rw [studentTRWStepPDF_def, hnorm_eq y, TauCeti.Probability.studentTPDF_eq_ofReal]
    congr 1
    rcases le_or_gt 0 (φ y - φ x) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, TauCeti.Probability.studentTPDFReal_neg]
  rw [hfun]
  have h1 := hφ_mp.lintegral_comp_emb φ.measurableEmbedding
    (fun u : ℝ ↦ TauCeti.Probability.studentTPDF nu (u - φ x))
  rw [h1]
  have hshift := (measurePreserving_sub_right (volume : Measure ℝ) (φ x)).lintegral_comp_emb
    (Homeomorph.subRight (φ x)).measurableEmbedding (TauCeti.Probability.studentTPDF nu)
  rw [hshift]
  exact TauCeti.Probability.lintegral_studentTPDF_eq_one hnu

/-- Random-walk Metropolis–Hastings kernel built from the radial Student-`t` weight
`studentTRWStepPDF nu` (normalizing to a Markov kernel in dimension `d = 1`, see
`isMarkovKernel_studentTRWMHKernel_finOne` and `invariant_studentTRWMHKernel_finOne`). -/
def studentTRWMHKernel {d : ℕ} (piHat : EuclideanSpace ℝ (Fin d) → ℝ) (nu : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  mhKernel volume (fun x ↦ ENNReal.ofReal (piHat x))
    (fun x y ↦ ENNReal.ofReal (studentTRWStepPDF nu x y))

/-- Definitional unfolding of `studentTRWMHKernel`. -/
theorem studentTRWMHKernel_def {d : ℕ} (piHat : EuclideanSpace ℝ (Fin d) → ℝ) (nu : ℝ) :
    studentTRWMHKernel piHat nu =
      mhKernel volume (fun x ↦ ENNReal.ofReal (piHat x))
        (fun x y ↦ ENNReal.ofReal (studentTRWStepPDF nu x y)) := by rfl

/-- Because `studentTRWStepPDF` is symmetric, `studentTRWMHKernel` reduces to an accept–reject
kernel with the symmetric target-ratio acceptance probability. -/
theorem studentTRWMHKernel_eq_acceptRejectKernel {d : ℕ}
    {piHat : EuclideanSpace ℝ (Fin d) → ℝ} (hpi : Measurable piHat) (nu : ℝ) :
    studentTRWMHKernel piHat nu =
      acceptRejectKernel
        (proposalDensityKernel volume (fun x y ↦ ENNReal.ofReal (studentTRWStepPDF nu x y)))
        (targetRatioAcceptProb (fun x ↦ ENNReal.ofReal (piHat x))) :=
  mhKernel_eq_acceptRejectKernel_of_symm volume hpi.ennreal_ofReal
    (measurable_uncurry_studentTRWStepPDF nu).ennreal_ofReal
    (fun x y ↦ congrArg ENNReal.ofReal (studentTRWStepPDF_symm nu x y))
    (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- `studentTRWMHKernel` is reversible with respect to the normalized target density measure. -/
theorem isReversible_studentTRWMHKernel {d : ℕ} {piHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpi : Measurable piHat) (nu : ℝ) :
    (studentTRWMHKernel piHat nu).IsReversible
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (piHat x))) :=
  isReversible_mhKernel_normalizedDensityMeasure volume hpi.ennreal_ofReal
    (measurable_uncurry_studentTRWStepPDF nu).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- In dimension `d = 1` with `nu > 0`, `studentTRWMHKernel` is a Markov kernel. -/
theorem isMarkovKernel_studentTRWMHKernel_finOne {piHat : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hpi : Measurable piHat) {nu : ℝ} (hnu : 0 < nu) :
    IsMarkovKernel (studentTRWMHKernel piHat nu) :=
  isMarkovKernel_mhKernel volume hpi.ennreal_ofReal
    (measurable_uncurry_studentTRWStepPDF nu).ennreal_ofReal
    (lintegral_studentTRWStepPDF_finOne_eq_one hnu)

/-- In dimension `d = 1` with `nu > 0`, the normalized target density measure is invariant under
`studentTRWMHKernel`. -/
theorem invariant_studentTRWMHKernel_finOne {piHat : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hpi : Measurable piHat) {nu : ℝ} (hnu : 0 < nu) :
    (studentTRWMHKernel piHat nu).Invariant
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (piHat x))) :=
  invariant_mhKernel_normalizedDensityMeasure volume hpi.ennreal_ofReal
    (measurable_uncurry_studentTRWStepPDF nu).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (lintegral_studentTRWStepPDF_finOne_eq_one hnu)

/-! ### 6. Non-Vacuous Witness -/

/-- **Unconditional non-vacuity witness for Lemma 9**: on `ℝ^2` with target
`piHat = 1_{closedBall 0 1}`, `deltaLambda = 1 / 2`, `mu₁ = 1 / 2`, `mu₂ = 2`, non-constant scale
and non-scalar covariance sequences `(lam_k, Sigma_k)`, and `a_k = gamma_k = 1 / (k + 1)`, all
hypotheses of `lem_kernel_diff_tvDist` and `lem_kernel_diff_integral` hold simultaneously with
`cD > 0`. -/
theorem lem_kernel_diff_nonvacuous_witness :
    ∃ (piHat : EuclideanSpace ℝ (Fin 2) → ℝ) (deltaLambda mu₁ mu₂ cSigmaDiff cLambda cD : ℝ)
      (lam a gamma : ℕ → ℝ) (Sigma : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      Measurable piHat ∧ 0 < deltaLambda ∧ deltaLambda ≤ 1 ∧ 0 < mu₁ ∧ mu₁ ≤ mu₂ ∧
      0 ≤ cSigmaDiff ∧ 0 ≤ cLambda ∧ 0 < cD ∧
      lam 1 ≠ lam 0 ∧ Sigma 1 ≠ Sigma 0 ∧
      (∀ k, lam k ∈ Set.Icc deltaLambda deltaLambda⁻¹) ∧
      (∀ k, IsFeasibleCov mu₁ mu₂ (Sigma k)) ∧
      (∀ k ≥ 1, 0 ≤ a k) ∧ (∀ k ≥ 1, 0 ≤ gamma k) ∧
      (∀ k ≥ 1, frobNorm (Sigma k - Sigma (k - 1)) ≤ cSigmaDiff * a k) ∧
      (∀ k ≥ 1, |lam k - lam (k - 1)| ≤ cLambda * gamma k) ∧
      (∀ k ≥ 1, ∀ theta : EuclideanSpace ℝ (Fin 2),
        tvDist (vbamKernel piHat (lam k) (Sigma k) theta)
          (vbamKernel piHat (lam (k - 1)) (Sigma (k - 1)) theta) ≤ cD * (a k + gamma k)) := by
  let piHat : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator 1
  have hpi_meas : Measurable piHat := measurable_const.indicator measurableSet_closedBall
  let lam : ℕ → ℝ := fun k ↦ 1 + (1 / 2 : ℝ) / ((k : ℝ) + 1)
  let Sigma : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ Matrix.diagonal ![1 + (1 / 2 : ℝ) / ((k : ℝ) + 1), 1]
  let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let gamma : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hlam : ∀ k, lam k ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 : ℝ)⁻¹ := fun k ↦ by
    dsimp only [lam]
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hle : (1 / 2 : ℝ) / ((k : ℝ) + 1) ≤ 1 / 2 :=
      div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    constructor <;> norm_num <;> linarith
  have hSigma : ∀ k, IsFeasibleCov (1 / 2 : ℝ) 2 (Sigma k) := fun k ↦ by
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hle : (1 / 2 : ℝ) / ((k : ℝ) + 1) ≤ 1 / 2 :=
      div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    constructor
    · rw [show Sigma k - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal ![1 / 2 + (1 / 2 : ℝ) / ((k : ℝ) + 1), 1 / 2] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Sigma] <;> ring]
      exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> dsimp <;> linarith
    · rw [show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Sigma k =
          Matrix.diagonal ![1 - (1 / 2 : ℝ) / ((k : ℝ) + 1), 1] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Sigma] <;> ring]
      exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> dsimp <;> linarith
  have hstep_abs : ∀ k ≥ 1, |lam k - lam (k - 1)| ≤ 1 * gamma k := fun k hk ↦ by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    dsimp only [lam, gamma]
    simp only [Nat.add_sub_cancel, one_mul]
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj2 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) + 1 := by positivity
    have hsub : (1 + (1 / 2 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1)) -
        (1 + (1 / 2 : ℝ) / ((j : ℝ) + 1)) =
        -((1 / 2 : ℝ) / (((j : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1))) := by
      push_cast; field_simp; ring
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (mul_pos hj1 hj2) hj2]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hSigma_diff : ∀ k ≥ 1, frobNorm (Sigma k - Sigma (k - 1)) ≤ 1 * a k := fun k hk ↦ by
    have hfro : frobNorm (Sigma k - Sigma (k - 1)) = |lam k - lam (k - 1)| := by
      have hsq : ∑ i : Fin 2, ∑ j : Fin 2, ((Sigma k - Sigma (k - 1)) i j) ^ 2 =
          (lam k - lam (k - 1)) ^ 2 := by
        simp [Fin.sum_univ_two, Sigma, lam]
      rw [frobNorm_def, hsq, Real.sqrt_sq_eq_abs]
    rw [hfro]
    exact hstep_abs k hk
  obtain ⟨cD, hcD, htv⟩ := lem_kernel_diff_tvDist hpi_meas
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 2)
    lam hlam Sigma hSigma a gamma
    (fun k _ ↦ by dsimp only [a]; positivity) (fun k _ ↦ by dsimp only [gamma]; positivity)
    zero_le_one zero_le_one hSigma_diff hstep_abs
  have hlam_ne : lam 1 ≠ lam 0 := by norm_num [lam]
  have hSig_ne : Sigma 1 ≠ Sigma 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    norm_num [Sigma] at h0
  exact ⟨piHat, 1 / 2, 1 / 2, 2, 1, 1, cD, lam, a, gamma, Sigma,
    hpi_meas, by norm_num, by norm_num, by norm_num, by norm_num,
    zero_le_one, zero_le_one, hcD, hlam_ne, hSig_ne, hlam, hSigma,
    fun k _ ↦ by dsimp only [a]; positivity, fun k _ ↦ by dsimp only [gamma]; positivity,
    hSigma_diff, hstep_abs, htv⟩

end Papers.arxiv_1308_5875
