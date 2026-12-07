module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Brüggemann and Robert R. Bitmead, "Exponential convergence of recursive least squares with
forgetting factor for multiple-output systems", arXiv:2003.07334,
https://arxiv.org/abs/2003.07334v1. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2003_07334.Defs

/-!
# Source Statement Discrepancies and Counterexamples (`arXiv:2003.07334v1`)

Standalone Lean counterexamples on genuine `Matrix (Fin 1) (Fin 1) ℝ` carriers satisfying all
standing assumptions of `arXiv:2003.07334v1` (`0 < lam < 1`, `T.PosDef`, `P_init.PosDef`,
and `y (k + 1) = (ψ k)ᵀ *ᵥ θ = rlsOutput ψ θ k`) for the literal statement discrepancies in
`autosam.tex`.

## Main declarations

* `exists_isPersistentlyExcitingLiteral_not_isPersistentlyExciting`: separates the literal
  quantifier order in  (`IsPersistentlyExcitingLiteral`) from uniform persistence
  of excitation (`IsPersistentlyExciting`).
* `exists_rlsError_no_exp_decay_of_isPersistentlyExcitingLiteral`: shows that under
  `IsPersistentlyExcitingLiteral` and all standing RLSFF assumptions, the estimation error fails
  to converge to `0` or decay exponentially.
* `exists_pe_cov_lower_bound_fails_at_S`: refutes the covariance lower bound at `k = S`
  (and the `j = 0` window sum and explicit `γ` formula at `k = S`) when `S > 0`.
* `exists_exp_decay_rhs_typo_false`: refutes the literal right-hand side `|\tilde\theta_k|^2`
  printed in the proof's final display.
* `exists_pe_unweighted_cost_nonunique_at_S`: shows that at finite `k = S`, the
  unregularized cost `rlsWeightedCost` can vanish identically (having non-unique minimizers) while
  `rlsEstimate` differs from `θ`.
* `exists_pe_rlsEstimate_ne_unregularized_minimizer`: shows that even with `S = 0` and
  constant excitation `ψ k = 1`, `rlsEstimate` differs from the unique unregularized minimizer `θ`
  at every finite `k`, minimizing `rlsRegWeightedCost` instead.

## Source correspondence

From `autosam.tex` (`arXiv:2003.07334v1`):

*  (lines 153-158):
  `exists_isPersistentlyExcitingLiteral_not_isPersistentlyExciting`,
  `exists_rlsError_no_exp_decay_of_isPersistentlyExcitingLiteral`.
*  (lines 161-166):
  `exists_pe_unweighted_cost_nonunique_at_S`,
  `exists_pe_rlsEstimate_ne_unregularized_minimizer`.
* `\eqref{eq:PinvLB}` and proof of  (lines 253-261, 328):
  `exists_pe_cov_lower_bound_fails_at_S`,
  `exists_exp_decay_rhs_typo_false`.

## Formalization Notes

*  states "for some constant $S$ and all $j$ there exist positive constants $\alpha$
  and $\beta$" (`IsPersistentlyExcitingLiteral`), whereas uniform constants independent of $j$
  (`IsPersistentlyExciting`) are needed for exponential convergence.
*  asserts for $k \ge S$ that the RLSFF algorithm converges to the value
  $\theta$ minimizing the unregularized cost $\sum_{i=1}^k \lambda^{k-i}|y_i - \psi_{i-1}^T
  \theta|_{T^{-1}}^2$. At finite $k = S$ that cost can have singular Gram matrix and non-unique
  minimizers, and at any finite $k$ with $P_{-1} > 0$ the algorithm equals the minimizer of the
  $P_{-1}$-regularized cost `rlsRegWeightedCost`, approaching $\theta$ asymptotically.
* `\eqref{eq:PinvLB}` and the proof of  assert the uniform
  lower bound on $P_{k-1}^{-1}$ (and the resulting explicit constant $\gamma$) for all $k \ge S$,
  whereas $P_{k-1}^{-1}$ accumulates $k$ excitation steps and the bound holds only for $k \ge S+1$
  (and line 328 prints $|\tilde\theta_k|^2$ on the right-hand side instead of $|\tilde\theta_0|^2$).
-/

public section

namespace Papers.arxiv_2003_07334

open Matrix

open scoped MatrixOrder

section ScalarHelpers

private noncomputable def rlsTrueOutput (ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
    (θ : Fin 1 → ℝ) : ℕ → (Fin 1 → ℝ)
  | 0 => 0
  | k + 1 => rlsOutput ψ θ k

private lemma rlsTrueOutput_succ (ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
    (θ : Fin 1 → ℝ) (k : ℕ) :
    rlsTrueOutput ψ θ (k + 1) = rlsOutput ψ θ k := by rfl

private noncomputable def scalarSeqInv (p₀ lam : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => p₀⁻¹
  | k + 1 => lam * scalarSeqInv p₀ lam a k + a k ^ 2

private lemma scalarSeqInv_pos {p₀ lam : ℝ} (hp : 0 < p₀) (hlam : 0 < lam)
    (a : ℕ → ℝ) (k : ℕ) : 0 < scalarSeqInv p₀ lam a k := by
  induction k with
  | zero => exact inv_pos.mpr hp
  | succ k ih =>
    dsimp [scalarSeqInv]
    positivity

private lemma scalar_smul_one_inv {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_left_inv ?_
  simp [smul_smul, hc]

private lemma scalar_smul_one_le_iff {a b : ℝ} :
    a • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ b • (1 : Matrix (Fin 1) (Fin 1) ℝ) ↔ a ≤ b := by
  constructor
  · intro h
    rw [Matrix.le_iff] at h
    have hq := h.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ 1)
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at hq
    have hdot : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
      simp [dotProduct]
    rw [hdot, mul_one, mul_one, sub_nonneg] at hq
    exact hq
  · intro hab
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hab)

private lemma scalar_smul_one_eigenvalues {c : ℝ}
    (h : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian) (i : Fin 1) :
    h.eigenvalues i = c := by
  rw [Matrix.IsHermitian.eigenvalues_eq h i]
  have hmv : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ⇑(h.eigenvectorBasis i) =
      c • ⇑(h.eigenvectorBasis i) := by
    simp [smul_mulVec]
  rw [hmv, dotProduct_smul, smul_eq_mul, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    h.eigenvectorBasis.orthonormal.1 i]
  simp

private lemma scalar_smul_one_minEigenvalue {c : ℝ}
    (h : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian) :
    Finset.univ.inf' Finset.univ_nonempty h.eigenvalues = c := by
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (scalar_smul_one_eigenvalues h 0)
  · exact Finset.le_inf' _ _ fun i _ ↦ (scalar_smul_one_eigenvalues h i).ge

private lemma scalar_smul_one_maxEigenvalue {c : ℝ}
    (h : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian) :
    Finset.univ.sup' Finset.univ_nonempty h.eigenvalues = c := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun i _ ↦ (scalar_smul_one_eigenvalues h i).le
  · exact (scalar_smul_one_eigenvalues h 0).symm.le.trans
      (Finset.le_sup' _ (Finset.mem_univ 0))

private lemma rlsCovPrev_scalar_one {p₀ lam : ℝ} (hp : 0 < p₀) (hlam : 0 < lam)
    (a : ℕ → ℝ) (k : ℕ) :
    rlsCovPrev (fun j ↦ a j • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) lam (p₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) k =
      (scalarSeqInv p₀ lam a k)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  induction k with
  | zero =>
    rw [rlsCovPrev_zero]
    simp [scalarSeqInv]
  | succ k ih =>
    rw [rlsCovPrev_succ, ih, rlsCovStep_apply, rlsGainDenomStep_apply]
    set q := scalarSeqInv p₀ lam a k
    have hq : 0 < q := scalarSeqInv_pos hp hlam a k
    set d := lam + q⁻¹ * a k ^ 2
    have hd : d ≠ 0 := by positivity
    have hdenom :
        lam • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          (a k • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *
            (q⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            (a k • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
          d • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp only [d, transpose_smul, transpose_one, mul_smul_comm, mul_one,
        smul_smul, ← add_smul]
      congr 1
      ring
    rw [hdenom, scalar_smul_one_inv hd]
    have hsub :
        (1 : Matrix (Fin 1) (Fin 1) ℝ) -
            (q⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
              (a k • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
              (d⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
              (a k • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ =
          (1 - q⁻¹ * a k * d⁻¹ * a k) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp only [transpose_smul, transpose_one, mul_smul_comm, mul_one, smul_smul]
      nth_rw 1 [← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)]
      rw [← sub_smul]
      congr 1
      ring
    rw [hsub, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, smul_smul]
    congr 1
    dsimp only [scalarSeqInv]
    have hq0 : q ≠ 0 := hq.ne'
    have hlam0 : lam ≠ 0 := hlam.ne'
    have hden0 : lam * q + a k ^ 2 ≠ 0 := by positivity
    have hd_eq : d = (lam * q + a k ^ 2) / q := by
      dsimp only [d]
      field_simp
    change lam⁻¹ * q⁻¹ * (1 - q⁻¹ * a k * d⁻¹ * a k) = (lam * q + a k ^ 2)⁻¹
    rw [hd_eq]
    field_simp
    ring

private lemma rlsError_scalar_one {p₀ lam : ℝ} (hp : 0 < p₀) (hlam : 0 < lam)
    (a : ℕ → ℝ) {y : ℕ → (Fin 1 → ℝ)} (θ θ₀ : Fin 1 → ℝ)
    (hy : ∀ k, y (k + 1) = rlsOutput (fun j ↦ a j • (1 : Matrix (Fin 1) (Fin 1) ℝ)) θ k)
    (k : ℕ) :
    rlsError (fun j ↦ a j • (1 : Matrix (Fin 1) (Fin 1) ℝ)) y
        (1 : Matrix (Fin 1) (Fin 1) ℝ) lam (p₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) θ θ₀ k =
      (lam ^ k * p₀⁻¹ / scalarSeqInv p₀ lam a k) • (θ - θ₀) := by
  let ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun j ↦ a j • 1
  let T : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P_init : Matrix (Fin 1) (Fin 1) ℝ := p₀ • 1
  induction k with
  | zero =>
    rw [rlsError_zero]
    simp [scalarSeqInv, hp.ne']
  | succ k ih =>
    rw [rlsError_succ, rlsGainDenom_apply, rlsGainDenomStep_apply, rlsCovPrev_scalar_one hp hlam]
    set q := scalarSeqInv p₀ lam a k
    have hq : 0 < q := scalarSeqInv_pos hp hlam a k
    set d := lam + q⁻¹ * a k ^ 2
    have hd : d ≠ 0 := by positivity
    have hyk :
        y (k + 1) - (ψ k)ᵀ *ᵥ rlsEstimate ψ y T lam P_init θ₀ k =
          (ψ k)ᵀ *ᵥ rlsError ψ y T lam P_init θ θ₀ k := by
      rw [hy k, rlsOutput_apply, rlsError_apply, mulVec_sub]
    have hdenom :
        lam • T + (ψ k)ᵀ * (q⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * ψ k =
          d • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp only [ψ, T, d, transpose_smul, transpose_one, mul_smul_comm, mul_one,
        smul_smul, ← add_smul]
      congr 1
      ring
    rw [hyk, hdenom, scalar_smul_one_inv hd, mulVec_mulVec]
    have hmat :
        (q⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * ψ k *
            (d⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (ψ k)ᵀ =
          (q⁻¹ * a k ^ 2 * d⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp only [ψ, transpose_smul, transpose_one, mul_smul_comm, mul_one, smul_smul]
      congr 1
      ring
    rw [hmat, smul_mulVec, one_mulVec, ih]
    conv_lhs =>
      lhs
      rw [← one_smul ℝ ((lam ^ k * p₀⁻¹ / q) • (θ - θ₀))]
    rw [← sub_smul, smul_smul]
    change ((1 - q⁻¹ * a k ^ 2 * d⁻¹) * (lam ^ k * p₀⁻¹ / q)) • (θ - θ₀) =
      (lam ^ (k + 1) * p₀⁻¹ / (lam * q + a k ^ 2)) • (θ - θ₀)
    congr 1
    have hq0 : q ≠ 0 := hq.ne'
    have hlam0 : lam ≠ 0 := hlam.ne'
    have hden0 : lam * q + a k ^ 2 ≠ 0 := by positivity
    have hd_eq : d = (lam * q + a k ^ 2) / q := by
      dsimp only [d]
      field_simp
    rw [hd_eq]
    field_simp
    ring

private noncomputable def decayAmp (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k

private lemma decayAmp_seqInv (k : ℕ) :
    scalarSeqInv 1 (1 / 2) decayAmp k = (1 / 2 : ℝ) ^ k * (5 - 4 * (1 / 2 : ℝ) ^ k) := by
  induction k with
  | zero => norm_num [scalarSeqInv]
  | succ k ih =>
    rw [scalarSeqInv, ih]
    dsimp [decayAmp]
    have hpow : ((2 : ℝ)⁻¹ ^ k) ^ 2 = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
      rw [sq, one_div]
    rw [hpow, pow_succ]
    ring

private lemma decayPsi_isLiteral :
    IsPersistentlyExcitingLiteral (fun k ↦ decayAmp k • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [isPersistentlyExcitingLiteral_iff]
  refine ⟨0, fun j ↦ ⟨(4 : ℝ)⁻¹ ^ j, by positivity, (4 : ℝ)⁻¹ ^ j, by positivity, ?_⟩⟩
  simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, transpose_smul,
    transpose_one, mul_smul_comm, mul_one, smul_smul]
  have hsq : decayAmp j * decayAmp j = (4 : ℝ)⁻¹ ^ j := by
    dsimp [decayAmp]
    rw [← mul_pow]
    norm_num
  rw [hsq]
  exact ⟨le_rfl, le_rfl⟩

private lemma decayPsi_not_uniform :
    ¬ IsPersistentlyExciting (fun k ↦ decayAmp k • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [isPersistentlyExciting_iff]
  rintro ⟨S, α, hα, β, -, hPE⟩
  rw [isPersistentlyExcitingWith_iff] at hPE
  have hfour : (4 : ℝ)⁻¹ < 1 := by norm_num
  have hpos : 0 < α / ((S : ℝ) + 1) := div_pos hα (by positivity)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos hfour
  have hlo := (hPE j).1
  have hsum :
      ∑ i ∈ Finset.Icc j (j + S),
          (decayAmp i • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            (decayAmp i • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ =
        (∑ i ∈ Finset.Icc j (j + S), (4 : ℝ)⁻¹ ^ i) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [transpose_smul, transpose_one, mul_smul_comm, mul_one, smul_smul]
    congr 1
    dsimp [decayAmp]
    rw [← mul_pow]
    norm_num
  rw [hsum, scalar_smul_one_le_iff] at hlo
  have hterm : ∀ i ∈ Finset.Icc j (j + S), (4 : ℝ)⁻¹ ^ i ≤ (4 : ℝ)⁻¹ ^ j := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact pow_le_pow_of_le_one (by positivity) hfour.le hi.1
  have hcard : (Finset.Icc j (j + S)).card = S + 1 := by
    rw [Nat.card_Icc]
    omega
  have hupper : ∑ i ∈ Finset.Icc j (j + S), (4 : ℝ)⁻¹ ^ i ≤ ((S : ℝ) + 1) * (4 : ℝ)⁻¹ ^ j := by
    calc ∑ i ∈ Finset.Icc j (j + S), (4 : ℝ)⁻¹ ^ i
        ≤ ∑ _i ∈ Finset.Icc j (j + S), (4 : ℝ)⁻¹ ^ j := Finset.sum_le_sum hterm
      _ = ((S : ℝ) + 1) * (4 : ℝ)⁻¹ ^ j := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring
  have hlt : ((S : ℝ) + 1) * (4 : ℝ)⁻¹ ^ j < α :=
    (lt_div_iff₀' (by positivity)).mp hj
  linarith

private lemma decayPsi_error_dot_ge (k : ℕ) :
    (1 / 25 : ℝ) ≤
      (rlsError (fun j ↦ decayAmp j • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (rlsTrueOutput (fun j ↦ decayAmp j • 1) (fun _ ↦ 1))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2)
          ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 1) 0 k) ⬝ᵥ
        (rlsError (fun j ↦ decayAmp j • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (rlsTrueOutput (fun j ↦ decayAmp j • 1) (fun _ ↦ 1))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2)
          ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 1) 0 k) := by
  have herr := rlsError_scalar_one (p₀ := 1) (lam := 1 / 2) one_pos (by norm_num)
    decayAmp (fun _ ↦ 1) 0 (rlsTrueOutput_succ _ _) k
  rw [herr, decayAmp_seqInv]
  have hdot : ((fun _ : Fin 1 ↦ (1 : ℝ)) - 0) ⬝ᵥ ((fun _ : Fin 1 ↦ (1 : ℝ)) - 0) = 1 := by
    simp [dotProduct]
  rw [dotProduct_smul, smul_dotProduct, hdot, smul_eq_mul, smul_eq_mul, mul_one]
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hfac_pos : 0 < 5 - 4 * (1 / 2 : ℝ) ^ k := by linarith
  have hfac_le : 5 - 4 * (1 / 2 : ℝ) ^ k ≤ 5 := by linarith
  have hratio :
      (1 / 2 : ℝ) ^ k * 1⁻¹ / ((1 / 2 : ℝ) ^ k * (5 - 4 * (1 / 2 : ℝ) ^ k)) =
        (5 - 4 * (1 / 2 : ℝ) ^ k)⁻¹ := by
    field_simp [hpow_pos.ne']
  rw [hratio]
  have hge : (1 / 5 : ℝ) ≤ (5 - 4 * (1 / 2 : ℝ) ^ k)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hfac_pos hfac_le
  nlinarith

private lemma stepAmp_isPE :
    IsPersistentlyExcitingWith
      (fun k ↦ (if k = 0 then (0 : ℝ) else 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 1 2 := by
  rw [isPersistentlyExcitingWith_iff]
  intro j
  have hsum :
      ∑ i ∈ Finset.Icc j (j + 1),
          ((if i = 0 then (0 : ℝ) else 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            ((if i = 0 then (0 : ℝ) else 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ =
        (∑ i ∈ Finset.Icc j (j + 1), (if i = 0 then (0 : ℝ) else 1)) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hsum, scalar_smul_one_le_iff, scalar_smul_one_le_iff]
  have hIcc : Finset.Icc j (j + 1) = {j, j + 1} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIcc, Finset.sum_pair (by omega)]
  rcases j with _ | j <;> norm_num

private lemma constOne_isPE :
    IsPersistentlyExcitingWith
      (fun _ : ℕ ↦ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1 1 := by
  rw [isPersistentlyExcitingWith_iff]
  intro j
  simp

end ScalarHelpers

/-- **Erratum 1a (, `autosam.tex` lines 153-158)**: the literal quantifier order
`∃ S, ∀ j, ∃ α > 0, ∃ β > 0, ...` (`IsPersistentlyExcitingLiteral`) does not imply uniform
persistence of excitation (`IsPersistentlyExciting`). -/
theorem exists_isPersistentlyExcitingLiteral_not_isPersistentlyExciting :
    ∃ ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
      IsPersistentlyExcitingLiteral ψ ∧ ¬ IsPersistentlyExciting ψ :=
  ⟨fun k ↦ decayAmp k • (1 : Matrix (Fin 1) (Fin 1) ℝ), decayPsi_isLiteral, decayPsi_not_uniform⟩

/-- **Erratum 1b ( and , `autosam.tex`
lines 153-158, 230-235)**: under all standing RLSFF assumptions (`0 < lam < 1`, `T.PosDef`,
`P_init.PosDef`, `∀ k, y (k + 1) = rlsOutput ψ θ k`) together with the literal quantifier order
`IsPersistentlyExcitingLiteral ψ`, the estimation error can remain bounded away from `0` and fail
to decay exponentially. -/
theorem exists_rlsError_no_exp_decay_of_isPersistentlyExcitingLiteral :
    ∃ (ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (T P_init : Matrix (Fin 1) (Fin 1) ℝ)
      (lam : ℝ) (θ θ₀ : Fin 1 → ℝ) (y : ℕ → (Fin 1 → ℝ)),
      0 < lam ∧ lam < 1 ∧ T.PosDef ∧ P_init.PosDef ∧
        IsPersistentlyExcitingLiteral ψ ∧ ¬ IsPersistentlyExciting ψ ∧
        (∀ k, y (k + 1) = rlsOutput ψ θ k) ∧
        (∀ k : ℕ,
          (1 / 25 : ℝ) ≤
            (rlsError ψ y T lam P_init θ θ₀ k) ⬝ᵥ (rlsError ψ y T lam P_init θ θ₀ k)) ∧
        ¬ (∃ S : ℕ, ∃ γ > (0 : ℝ), ∀ k ≥ S,
          (rlsError ψ y T lam P_init θ θ₀ k) ⬝ᵥ (rlsError ψ y T lam P_init θ θ₀ k) ≤
            γ * lam ^ k * ((θ - θ₀) ⬝ᵥ (θ - θ₀))) := by
  let ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ decayAmp k • 1
  refine ⟨ψ, 1, (1 : ℝ) • 1, 1 / 2, fun _ ↦ 1, 0, rlsTrueOutput ψ (fun _ ↦ 1),
    by norm_num, by norm_num, Matrix.PosDef.one, Matrix.PosDef.one.smul one_pos,
    decayPsi_isLiteral, decayPsi_not_uniform, rlsTrueOutput_succ ψ _,
    decayPsi_error_dot_ge, ?_⟩
  rintro ⟨S, γ, hγ, hdec⟩
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 25) hγ) hhalf
  let k := max S k₀
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k₀ :=
    pow_le_pow_of_le_one (by norm_num) hhalf.le (le_max_right S k₀)
  have h1 := decayPsi_error_dot_ge k
  have h2 := hdec k (le_max_left S k₀)
  have hdot : ((fun _ : Fin 1 ↦ (1 : ℝ)) - 0) ⬝ᵥ ((fun _ : Fin 1 ↦ (1 : ℝ)) - 0) = 1 := by
    simp [dotProduct]
  rw [hdot, mul_one] at h2
  have hlt : γ * (1 / 2 : ℝ) ^ k < 1 / 25 := by
    have hk₀' : γ * (1 / 2 : ℝ) ^ k₀ < 1 / 25 := by
      simpa [mul_comm] using (lt_div_iff₀ hγ).mp hk₀
    exact (mul_le_mul_of_nonneg_left hpow_le hγ.le).trans_lt hk₀'
  linarith

/-- **Erratum 2a (`\eqref{eq:PinvLB}` and proof of ,
`autosam.tex` lines 253-261, 328)**: under uniform persistence of excitation with `S = 1`,
`0 < lam < 1`, `T.PosDef`, `P_init.PosDef`, and `y (k + 1) = rlsOutput ψ θ k`, both the
covariance lower bound `\eqref{eq:PinvLB}` and the proof's `j = 0` window sum and explicit `γ`
error bound fail at `k = S` (they hold starting at `k = S + 1`). -/
theorem exists_pe_cov_lower_bound_fails_at_S :
    ∃ (ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (T P_init : Matrix (Fin 1) (Fin 1) ℝ)
      (lam : ℝ) (θ θ₀ : Fin 1 → ℝ) (y : ℕ → (Fin 1 → ℝ)) (S : ℕ) (α β : ℝ)
      (hT : T.PosDef) (hP : P_init.PosDef),
      0 < lam ∧ lam < 1 ∧ 0 < α ∧ 0 < β ∧ 0 < S ∧
        IsPersistentlyExcitingWith ψ S α β ∧
        (∀ k, y (k + 1) = rlsOutput ψ θ k) ∧
        (let c := (Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues *
            α * (lam⁻¹ - 1)) / (lam⁻¹ ^ (S + 1) - 1)
         let γ := c⁻¹ * Finset.univ.sup' Finset.univ_nonempty hP.inv.isHermitian.eigenvalues
         ¬ (c • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ (rlsCovPrev ψ T lam P_init S)⁻¹) ∧
         ¬ ((Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues * α) •
               (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
             ∑ r ∈ Finset.range (S + 1), (rlsCovPrev ψ T lam P_init r)⁻¹) ∧
         γ * lam ^ S * ((θ - θ₀) ⬝ᵥ (θ - θ₀)) <
           (rlsError ψ y T lam P_init θ θ₀ S) ⬝ᵥ (rlsError ψ y T lam P_init θ θ₀ S)) := by
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
  let ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ a k • 1
  let T : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P_init : Matrix (Fin 1) (Fin 1) ℝ := (100 : ℝ) • 1
  have hT : T.PosDef := Matrix.PosDef.one
  have hP : P_init.PosDef := Matrix.PosDef.one.smul (by norm_num)
  refine ⟨ψ, T, P_init, 1 / 2, fun _ ↦ 1, 0, rlsTrueOutput ψ (fun _ ↦ 1), 1, 1, 2, hT, hP,
    by norm_num, by norm_num, by norm_num, by norm_num, by omega, stepAmp_isPE,
    rlsTrueOutput_succ ψ _, ?_⟩
  have hTinv : T⁻¹ = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [T]
  have hPinv : P_init⁻¹ = ((100 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    scalar_smul_one_inv (by norm_num)
  have hlmin : Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues = 1 := by
    simp only [hTinv]
    exact scalar_smul_one_minEigenvalue _
  have hlmax :
      Finset.univ.sup' Finset.univ_nonempty hP.inv.isHermitian.eigenvalues = (100 : ℝ)⁻¹ := by
    simp only [hPinv]
    exact scalar_smul_one_maxEigenvalue _
  have hP0 : rlsCovPrev ψ T (1 / 2) P_init 0 = (100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [rlsCovPrev_zero]
  have hP1 : rlsCovPrev ψ T (1 / 2) P_init 1 = (200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hcov := rlsCovPrev_scalar_one (p₀ := 100) (lam := 1 / 2) (by norm_num) (by norm_num) a 1
    have hq1 : scalarSeqInv 100 (1 / 2) a 1 = (200 : ℝ)⁻¹ := by
      simp [scalarSeqInv, a]
      norm_num
    change rlsCovPrev (fun j ↦ a j • 1) 1 (1 / 2) ((100 : ℝ) • 1) 1 = (200 : ℝ) • 1
    rw [hcov, hq1, inv_inv]
  have hP0_inv : (rlsCovPrev ψ T (1 / 2) P_init 0)⁻¹ = ((100 : ℝ)⁻¹) • 1 := by
    rw [hP0, scalar_smul_one_inv (by norm_num)]
  have hP1_inv : (rlsCovPrev ψ T (1 / 2) P_init 1)⁻¹ = ((200 : ℝ)⁻¹) • 1 := by
    rw [hP1, scalar_smul_one_inv (by norm_num)]
  have hc_val :
      (Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues * 1 *
          ((1 / 2 : ℝ)⁻¹ - 1)) / ((1 / 2 : ℝ)⁻¹ ^ (1 + 1) - 1) = (1 / 3 : ℝ) := by
    rw [hlmin]
    norm_num
  have hgamma_val :
      ((Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues * 1 *
          ((1 / 2 : ℝ)⁻¹ - 1)) / ((1 / 2 : ℝ)⁻¹ ^ (1 + 1) - 1))⁻¹ *
          Finset.univ.sup' Finset.univ_nonempty hP.inv.isHermitian.eigenvalues = (3 / 100 : ℝ) := by
    rw [hc_val, hlmax]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hc_val, hP1_inv, scalar_smul_one_le_iff]
    norm_num
  · rw [hlmin, mul_one, Finset.sum_range_succ, Finset.sum_range_one, hP0_inv, hP1_inv, ← add_smul,
      scalar_smul_one_le_iff]
    norm_num
  · have herr := rlsError_scalar_one (p₀ := 100) (lam := 1 / 2) (by norm_num) (by norm_num)
      a (fun _ ↦ 1) 0 (rlsTrueOutput_succ _ _) 1
    have hq1 : scalarSeqInv 100 (1 / 2) a 1 = (200 : ℝ)⁻¹ := by
      simp [scalarSeqInv, a]
      norm_num
    have hdot : ((fun _ : Fin 1 ↦ (1 : ℝ)) - 0) ⬝ᵥ ((fun _ : Fin 1 ↦ (1 : ℝ)) - 0) = 1 := by
      simp [dotProduct]
    change
      (((Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues * 1 *
            ((1 / 2 : ℝ)⁻¹ - 1)) / ((1 / 2 : ℝ)⁻¹ ^ (1 + 1) - 1))⁻¹ *
          Finset.univ.sup' Finset.univ_nonempty hP.inv.isHermitian.eigenvalues) *
          (1 / 2 : ℝ) ^ 1 * (((fun _ : Fin 1 ↦ (1 : ℝ)) - 0) ⬝ᵥ ((fun _ : Fin 1 ↦ (1 : ℝ)) - 0)) <
        (rlsError ψ (rlsTrueOutput ψ (fun _ ↦ 1)) T (1 / 2) P_init (fun _ ↦ 1) 0 1) ⬝ᵥ
          (rlsError ψ (rlsTrueOutput ψ (fun _ ↦ 1)) T (1 / 2) P_init (fun _ ↦ 1) 0 1)
    rw [hgamma_val, herr, hq1, dotProduct_smul, smul_dotProduct, hdot, smul_eq_mul, smul_eq_mul]
    norm_num

/-- **Erratum 2b (proof display typo, `autosam.tex` line 328)**: the proof's final display prints
`|\tilde\theta_k|^2 ≤ γ λ^k |\tilde\theta_k|^2` (with `|\tilde\theta_k|^2` on the right-hand side
instead of `|\tilde\theta_0|^2`), which fails for `k ≥ 1` whenever `γ λ^k < 1` and
`\tilde\theta_k ≠ 0`. -/
theorem exists_exp_decay_rhs_typo_false :
    ∃ (ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (T P_init : Matrix (Fin 1) (Fin 1) ℝ)
      (lam : ℝ) (θ θ₀ : Fin 1 → ℝ) (y : ℕ → (Fin 1 → ℝ)) (S : ℕ) (α β : ℝ)
      (hT : T.PosDef) (hP : P_init.PosDef),
      0 < lam ∧ lam < 1 ∧ 0 < α ∧ 0 < β ∧
        IsPersistentlyExcitingWith ψ S α β ∧
        (∀ k, y (k + 1) = rlsOutput ψ θ k) ∧
        (let c := (Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues *
            α * (lam⁻¹ - 1)) / (lam⁻¹ ^ (S + 1) - 1)
         let γ := c⁻¹ * Finset.univ.sup' Finset.univ_nonempty hP.inv.isHermitian.eigenvalues
         ∀ k : ℕ, 1 ≤ k →
           γ * lam ^ k *
               ((rlsError ψ y T lam P_init θ θ₀ k) ⬝ᵥ (rlsError ψ y T lam P_init θ θ₀ k)) <
             (rlsError ψ y T lam P_init θ θ₀ k) ⬝ᵥ (rlsError ψ y T lam P_init θ θ₀ k)) := by
  let ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 : ℝ) • 1
  let T : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P_init : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • 1
  have hT : T.PosDef := Matrix.PosDef.one
  have hP : P_init.PosDef := Matrix.PosDef.one.smul one_pos
  refine ⟨ψ, T, P_init, 1 / 2, fun _ ↦ 1, 0, rlsTrueOutput ψ (fun _ ↦ 1), 0, 1, 1, hT, hP,
    by norm_num, by norm_num, one_pos, one_pos, constOne_isPE, rlsTrueOutput_succ ψ _, ?_⟩
  have hTinv : T⁻¹ = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [T]
  have hPinv : P_init⁻¹ = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [P_init]
  have hlmin : Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues = 1 := by
    simp only [hTinv]
    exact scalar_smul_one_minEigenvalue _
  have hlmax : Finset.univ.sup' Finset.univ_nonempty hP.inv.isHermitian.eigenvalues = 1 := by
    simp only [hPinv]
    exact scalar_smul_one_maxEigenvalue _
  have hgamma_val :
      ((Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues * 1 *
          ((1 / 2 : ℝ)⁻¹ - 1)) / ((1 / 2 : ℝ)⁻¹ ^ (0 + 1) - 1))⁻¹ *
          Finset.univ.sup' Finset.univ_nonempty hP.inv.isHermitian.eigenvalues = 1 := by
    rw [hlmin, hlmax]
    norm_num
  dsimp only
  intro k hk
  have herr := rlsError_scalar_one (p₀ := 1) (lam := 1 / 2) one_pos (by norm_num)
    (fun _ ↦ 1) (fun _ ↦ 1) 0 (rlsTrueOutput_succ _ _) k
  have hq_pos : 0 < scalarSeqInv 1 (1 / 2) (fun _ ↦ 1) k :=
    scalarSeqInv_pos one_pos (by norm_num) _ k
  have hdot : ((fun _ : Fin 1 ↦ (1 : ℝ)) - 0) ⬝ᵥ ((fun _ : Fin 1 ↦ (1 : ℝ)) - 0) = 1 := by
    simp [dotProduct]
  have herr_pos :
      0 < (rlsError ψ (rlsTrueOutput ψ (fun _ ↦ 1)) T (1 / 2) P_init (fun _ ↦ 1) 0 k) ⬝ᵥ
        (rlsError ψ (rlsTrueOutput ψ (fun _ ↦ 1)) T (1 / 2) P_init (fun _ ↦ 1) 0 k) := by
    rw [herr, dotProduct_smul, smul_dotProduct, hdot, smul_eq_mul, smul_eq_mul, mul_one]
    have hc_pos : 0 < (1 / 2 : ℝ) ^ k * 1⁻¹ / scalarSeqInv 1 (1 / 2) (fun _ ↦ 1) k := by
      positivity
    exact mul_pos hc_pos hc_pos
  have hlam_k : (1 / 2 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  change
    (((Finset.univ.inf' Finset.univ_nonempty hT.inv.isHermitian.eigenvalues * 1 *
          ((1 / 2 : ℝ)⁻¹ - 1)) / ((1 / 2 : ℝ)⁻¹ ^ (0 + 1) - 1))⁻¹ *
        Finset.univ.sup' Finset.univ_nonempty hP.inv.isHermitian.eigenvalues) *
        (1 / 2 : ℝ) ^ k *
        ((rlsError ψ (rlsTrueOutput ψ (fun _ ↦ 1)) T (1 / 2) P_init (fun _ ↦ 1) 0 k) ⬝ᵥ
          (rlsError ψ (rlsTrueOutput ψ (fun _ ↦ 1)) T (1 / 2) P_init (fun _ ↦ 1) 0 k)) <
      (rlsError ψ (rlsTrueOutput ψ (fun _ ↦ 1)) T (1 / 2) P_init (fun _ ↦ 1) 0 k) ⬝ᵥ
        (rlsError ψ (rlsTrueOutput ψ (fun _ ↦ 1)) T (1 / 2) P_init (fun _ ↦ 1) 0 k)
  rw [hgamma_val, one_mul]
  exact mul_lt_of_lt_one_left herr_pos hlam_k

/-- **Erratum 3a (, `autosam.tex` lines 161-166)**: at `k = S`, even
under uniform persistence of excitation and all standing assumptions, the unregularized cost
`rlsWeightedCost` can vanish identically (every `ϑ` is a minimizer, not uniquely `θ`) while
`rlsEstimate` differs from `θ`. -/
theorem exists_pe_unweighted_cost_nonunique_at_S :
    ∃ (ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (T P_init : Matrix (Fin 1) (Fin 1) ℝ)
      (lam : ℝ) (θ θ₀ : Fin 1 → ℝ) (y : ℕ → (Fin 1 → ℝ)) (S : ℕ) (α β : ℝ),
      0 < lam ∧ lam < 1 ∧ 0 < α ∧ 0 < β ∧ 0 < S ∧
        T.PosDef ∧ P_init.PosDef ∧
        IsPersistentlyExcitingWith ψ S α β ∧
        (∀ k, y (k + 1) = rlsOutput ψ θ k) ∧
        (∀ ϑ : Fin 1 → ℝ, rlsWeightedCost ψ y T lam S ϑ = 0) ∧
        rlsEstimate ψ y T lam P_init θ₀ S ≠ θ := by
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
  let ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ a k • 1
  refine ⟨ψ, 1, (1 : ℝ) • 1, 1 / 2, fun _ ↦ 1, 0, rlsTrueOutput ψ (fun _ ↦ 1), 1, 1, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by omega, Matrix.PosDef.one,
    Matrix.PosDef.one.smul one_pos, stepAmp_isPE, rlsTrueOutput_succ ψ _, ?_, ?_⟩
  · intro ϑ
    rw [rlsWeightedCost_def]
    simp [ψ, rlsTrueOutput, rlsOutput_apply, a]
  · intro heq
    have herr := rlsError_scalar_one (p₀ := 1) (lam := 1 / 2) one_pos (by norm_num)
      a (fun _ ↦ 1) 0 (rlsTrueOutput_succ _ _) 1
    have hq1 : scalarSeqInv 1 (1 / 2) a 1 = 1 / 2 := by
      simp [scalarSeqInv, a]
    have hzero : rlsError ψ (rlsTrueOutput ψ (fun _ ↦ 1)) 1 (1 / 2) ((1 : ℝ) • 1)
        (fun _ ↦ 1) 0 1 = 0 := by
      rw [rlsError_apply, heq, sub_self]
    rw [hzero] at herr
    have h0 := congrFun herr 0
    rw [hq1] at h0
    norm_num at h0

/-- **Erratum 3b (, `autosam.tex` lines 161-166)**: even for `S = 0` and
constant excitation `ψ k = 1` (so `θ` uniquely minimizes `rlsWeightedCost` for every `k ≥ 1`),
`rlsEstimate` differs from `θ` at every finite `k` because it minimizes the regularized cost
`rlsRegWeightedCost`. -/
theorem exists_pe_rlsEstimate_ne_unregularized_minimizer :
    ∃ (ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (T P_init : Matrix (Fin 1) (Fin 1) ℝ)
      (lam : ℝ) (θ θ₀ : Fin 1 → ℝ) (y : ℕ → (Fin 1 → ℝ)) (S : ℕ) (α β : ℝ),
      0 < lam ∧ lam < 1 ∧ 0 < α ∧ 0 < β ∧
        T.PosDef ∧ P_init.PosDef ∧
        IsPersistentlyExcitingWith ψ S α β ∧
        (∀ k, y (k + 1) = rlsOutput ψ θ k) ∧
        (∀ k : ℕ, 1 ≤ k →
          (∀ ϑ : Fin 1 → ℝ, rlsWeightedCost ψ y T lam k ϑ = 0 ↔ ϑ = θ) ∧
          (∀ ϑ : Fin 1 → ℝ, 0 ≤ rlsWeightedCost ψ y T lam k ϑ)) ∧
        (∀ k : ℕ, rlsEstimate ψ y T lam P_init θ₀ k ≠ θ) ∧
        (∀ k : ℕ, 1 ≤ k →
          rlsWeightedCost ψ y T lam k θ <
            rlsWeightedCost ψ y T lam k (rlsEstimate ψ y T lam P_init θ₀ k)) ∧
        rlsRegWeightedCost ψ y T lam P_init θ₀ 1 (rlsEstimate ψ y T lam P_init θ₀ 1) <
          rlsRegWeightedCost ψ y T lam P_init θ₀ 1 θ := by
  let ψ : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 : ℝ) • 1
  let y := rlsTrueOutput ψ (fun _ ↦ 1)
  have hcost : ∀ k : ℕ, ∀ ϑ : Fin 1 → ℝ,
      rlsWeightedCost ψ y (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) k ϑ =
        (∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (k - 1 - i)) * (1 - ϑ 0) ^ 2 := by
    intro k ϑ
    rw [rlsWeightedCost_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [y, rlsTrueOutput_succ, rlsOutput_apply, ψ, one_smul, transpose_one, one_mulVec,
      inv_one, dotProduct, Fin.sum_univ_one, Fin.isValue, Pi.sub_apply]
    ring
  have hnonneg : ∀ k : ℕ, ∀ ϑ : Fin 1 → ℝ,
      0 ≤ rlsWeightedCost ψ y (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) k ϑ := by
    intro k ϑ
    rw [hcost]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (k - 1 - i) :=
      Finset.sum_nonneg fun i _ ↦ pow_nonneg (by norm_num) _
    exact mul_nonneg hsum_nn (sq_nonneg _)
  have huniq : ∀ k : ℕ, 1 ≤ k →
      (∀ ϑ : Fin 1 → ℝ, rlsWeightedCost ψ y (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) k ϑ = 0 ↔
        ϑ = fun _ ↦ 1) := by
    intro k hk ϑ
    rw [hcost]
    have hsum_pos : 0 < ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (k - 1 - i) := by
      refine Finset.sum_pos (fun i _ ↦ pow_pos (by norm_num) _) ?_
      exact ⟨0, Finset.mem_range.mpr hk⟩
    rw [mul_eq_zero, or_iff_right hsum_pos.ne', sq_eq_zero_iff, sub_eq_zero]
    constructor
    · intro h
      ext i
      fin_cases i
      exact h.symm
    · intro h
      rw [h]
  have hne : ∀ k : ℕ,
      rlsEstimate ψ y (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) ((1 : ℝ) • 1) 0 k ≠ fun _ ↦ 1 := by
    intro k heq
    have herr := rlsError_scalar_one (p₀ := 1) (lam := 1 / 2) one_pos (by norm_num)
      (fun _ ↦ 1) (fun _ ↦ 1) 0 (rlsTrueOutput_succ _ _) k
    have hzero : rlsError ψ y (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) ((1 : ℝ) • 1)
        (fun _ ↦ 1) 0 k = 0 := by
      rw [rlsError_apply, heq, sub_self]
    rw [hzero] at herr
    have h0 := congrFun herr 0
    have hq_pos : 0 < scalarSeqInv 1 (1 / 2) (fun _ ↦ 1) k :=
      scalarSeqInv_pos one_pos (by norm_num) _ k
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, sub_zero, mul_one] at h0
    have hpos : 0 < (1 / 2 : ℝ) ^ k * 1⁻¹ / scalarSeqInv 1 (1 / 2) (fun _ ↦ 1) k := by
      positivity
    linarith
  refine ⟨ψ, 1, (1 : ℝ) • 1, 1 / 2, fun _ ↦ 1, 0, y, 0, 1, 1, by norm_num, by norm_num,
    one_pos, one_pos, Matrix.PosDef.one, Matrix.PosDef.one.smul one_pos, constOne_isPE,
    rlsTrueOutput_succ ψ _, fun k hk ↦ ⟨huniq k hk, hnonneg k⟩, hne, ?_, ?_⟩
  · intro k hk
    have hz : rlsWeightedCost ψ y (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) k (fun _ ↦ 1) = 0 :=
      (huniq k hk _).mpr rfl
    rw [hz]
    refine lt_of_le_of_ne (hnonneg k _) ?_
    intro heq
    exact hne k ((huniq k hk _).mp heq.symm)
  · have herr1 := rlsError_scalar_one (p₀ := 1) (lam := 1 / 2) one_pos (by norm_num)
      (fun _ ↦ 1) (fun _ ↦ 1) 0 (rlsTrueOutput_succ _ _) 1
    have hq1 : scalarSeqInv 1 (1 / 2) (fun _ ↦ 1) 1 = 3 / 2 := by
      simp [scalarSeqInv]
      norm_num
    have hest1 : rlsEstimate ψ y (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) ((1 : ℝ) • 1) 0 1 0 =
        2 / 3 := by
      have h0 := congrFun herr1 0
      rw [rlsError_apply] at h0
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_zero, mul_one, hq1] at h0
      linarith
    rw [rlsRegWeightedCost_def, rlsRegWeightedCost_def, hcost, hcost]
    have hmat1 : (((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹) = 1 := by simp
    have hprior_est :
        ((rlsEstimate ψ y (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) ((1 : ℝ) • 1) 0 1 - 0) ⬝ᵥ
            (((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *ᵥ
              (rlsEstimate ψ y (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) ((1 : ℝ) • 1) 0 1 - 0))) =
          (2 / 3 : ℝ) ^ 2 := by
      rw [hmat1, one_mulVec, sub_zero, dotProduct, Fin.sum_univ_one]
      rw [hest1]
      ring
    have hprior_theta :
        (((fun _ : Fin 1 ↦ (1 : ℝ)) - 0) ⬝ᵥ
            (((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *ᵥ
              ((fun _ : Fin 1 ↦ (1 : ℝ)) - 0))) = 1 := by
      simp [dotProduct]
    rw [hprior_est, hprior_theta, hest1]
    simp only [Finset.sum_range_one, Nat.sub_self, pow_zero]
    norm_num

end Papers.arxiv_2003_07334
