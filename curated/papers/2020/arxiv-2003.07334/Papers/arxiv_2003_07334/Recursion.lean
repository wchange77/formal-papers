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
# Covariance Recursion, Woodbury Identity, and Cost Minimization (`arXiv:2003.07334`)

Recursive equivalence between the covariance update (`rlsCovStep`, `rlsCov`) and
the information-matrix recursion (`rlsCovInv`), positive definiteness along the trajectory,
exact quadratic completion of the regularized weighted least-squares cost
(`rlsRegWeightedCost`), and finite-horizon and asymptotic optimality for the unregularized
weighted least-squares objective (`rlsWeightedCost`).

## Main declarations

* `rlsCovInv`: information matrix trajectory $P_{k-1}^{-1}$ updated via
  $Q_{k+1} = \lambda Q_k + \psi_k T^{-1} \psi_k^T$ from $Q_0 = P_{-1}^{-1}$.
* `rlsGram`: unregularized exponentially weighted regressor Gram matrix
  $\sum_{i=0}^{k-1} \lambda^{k-1-i} \psi_i T^{-1} \psi_i^T$.
* `posDef_rlsCovInv`, `posDef_rlsGainDenomStep`, `posDef_rlsGainDenom`,
  `posDef_rlsCovPrev`, `posDef_rlsCov`: positive definiteness along the trajectory.
* `rlsCovStep_eq_inv`, `rlsCovPrev_eq_inv_rlsCovInv`, `rlsCov_inv_eq`:
  Woodbury equivalence between the covariance recursion and the information-matrix recursion.
* `rlsInfoVec`, `rlsCovInv_mulVec_rlsEstimate`: recursive information vector
  satisfying $P_{k-1}^{-1} \hat\theta_k = b_k$.
* `rlsRegWeightedCost_eq_add_quad`, `isMinOn_rlsRegWeightedCost_iff_eq_rlsEstimate`:
  quadratic completion and unique global optimality of $\hat\theta_k$ for the regularized cost.
* `posDef_rlsGram`, `rlsWeightedCost_sub_rlsRegWeightedCost`,
  `isMinOn_rlsWeightedCost_iff_eq_theta_of_posDef`, `tendsto_rlsEstimate_rlsOutput`:
  Gram positive definiteness for $k \ge S + 1$ under persistence of excitation, discrepancy
  against the unregularized cost, and convergence in the noiseless linear model
  $y_{k+1} = \psi_k^T \theta$ (expressed via `y (k + 1) = rlsOutput ψ θ k`).

## Source correspondence

From `autosam.tex` (`arXiv:2003.07334v1`):

* , : `rlsCovInv`,
  `rlsCovStep_eq_inv`, `rlsCovPrev_eq_inv_rlsCovInv`, `rlsCov_inv_eq`,
  `rlsCov_inv_succ`.
* : `rlsRegWeightedCost_eq_add_quad`,
  `isMinOn_rlsRegWeightedCost_iff_eq_rlsEstimate`, `posDef_rlsGram`,
  `isMinOn_rlsWeightedCost_rlsOutput_theta`,
  `isMinOn_rlsWeightedCost_iff_eq_theta_of_posDef`,
  `tendsto_rlsEstimate_rlsOutput`.

## Formalization Notes

* In , the unregularized Gram matrix `rlsGram` is guaranteed positive
  definite for $k \ge S + 1$ (since the persistence-of-excitation window of length $S$ spans
  $S + 1$ indices), whereas at $k = S$ it need not be positive definite; moreover, at finite
  horizon $k$, `rlsEstimate` uniquely minimizes the regularized objective
  `rlsRegWeightedCost` rather than the unregularized `rlsWeightedCost`.
-/

public section

namespace Papers.arxiv_2003_07334

open Matrix

open scoped MatrixOrder

section Helpers

private lemma posSemidef_mul_inv_mul_transpose {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] {T : Matrix n n ℝ} (hT : T.PosDef) (A : Matrix m n ℝ) :
    (A * T⁻¹ * Aᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hT.inv.posSemidef.mul_mul_conjTranspose_same A

private lemma posSemidef_transpose_mul_mul {m n : Type*} [Fintype m] [Finite n]
    {P : Matrix m m ℝ} (hP : P.PosDef) (A : Matrix m n ℝ) :
    (Aᵀ * P * A).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hP.posSemidef.conjTranspose_mul_mul_same A

private lemma isUnit_det_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) : IsUnit A.det :=
  isUnit_iff_ne_zero.mpr hA.det_pos.ne'

private lemma dotProduct_mulVec_comm_of_isHermitian {m : Type*} [Fintype m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (u v : m → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA.isSymm.eq]

private lemma sub_dotProduct_mulVec_sub {m : Type*} [Fintype m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (u v : m → ℝ) :
    (u - v) ⬝ᵥ (A *ᵥ (u - v)) =
      u ⬝ᵥ (A *ᵥ u) - 2 * (u ⬝ᵥ (A *ᵥ v)) + v ⬝ᵥ (A *ᵥ v) := by
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_mulVec_comm_of_isHermitian hA v u]
  ring

private lemma step_quad_expansion {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {T : Matrix n n ℝ} (hT : T.PosDef) (Ψ : Matrix m n ℝ) (z : n → ℝ) (ϑ : m → ℝ) :
    (z - Ψᵀ *ᵥ ϑ) ⬝ᵥ (T⁻¹ *ᵥ (z - Ψᵀ *ᵥ ϑ)) =
      ϑ ⬝ᵥ ((Ψ * T⁻¹ * Ψᵀ) *ᵥ ϑ) - 2 * (ϑ ⬝ᵥ ((Ψ * T⁻¹) *ᵥ z)) + z ⬝ᵥ (T⁻¹ *ᵥ z) := by
  rw [sub_dotProduct_mulVec_sub hT.inv.isHermitian z (Ψᵀ *ᵥ ϑ)]
  have hquad : (Ψᵀ *ᵥ ϑ) ⬝ᵥ (T⁻¹ *ᵥ (Ψᵀ *ᵥ ϑ)) = ϑ ⬝ᵥ ((Ψ * T⁻¹ * Ψᵀ) *ᵥ ϑ) := by
    nth_rw 1 [mulVec_transpose]
    rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc Ψ T⁻¹ Ψᵀ]
  have hcross : z ⬝ᵥ (T⁻¹ *ᵥ (Ψᵀ *ᵥ ϑ)) = ϑ ⬝ᵥ ((Ψ * T⁻¹) *ᵥ z) := by
    rw [dotProduct_mulVec_comm_of_isHermitian hT.inv.isHermitian, mulVec_transpose,
      ← dotProduct_mulVec, mulVec_mulVec]
  rw [hquad, hcross]
  ring

private lemma spectral_diag_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosDef) {f : n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hB.isHermitian.eigenvectorUnitary
      (diagonal f)).PosSemidef := by
  rw [Unitary.conjStarAlgAut_apply]
  exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
    (Unitary.isUnit_coe (U := hB.isHermitian.eigenvectorUnitary))).mpr
    (posSemidef_diagonal_iff.mpr hf)

private lemma spectral_smul_one_eq {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosDef) (c : ℝ) :
    c • (1 : Matrix n n ℝ) =
      (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ) * diagonal (fun _ ↦ c) *
        star (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ) := by
  rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    ← Unitary.coe_star, Unitary.coe_mul_star_self]

private lemma exists_pos_smul_one_le_of_posDef {n : Type*} [Finite n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosDef) :
    ∃ μ > (0 : ℝ), μ • (1 : Matrix n n ℝ) ≤ B := by
  classical
  have _inst : Fintype n := Fintype.ofFinite n
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, zero_lt_one, (Subsingleton.elim ((1 : ℝ) • (1 : Matrix n n ℝ)) B).le⟩
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty hB.isHermitian.eigenvalues
    let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hB.isHermitian.eigenvalues
    refine ⟨μ, by dsimp only [μ]; rw [hi₀]; exact hB.eigenvalues_pos i₀, ?_⟩
    rw [le_iff]
    have hspec : B - μ • (1 : Matrix n n ℝ) =
        Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hB.isHermitian.eigenvectorUnitary
          (diagonal (fun i ↦ hB.isHermitian.eigenvalues i - μ)) := by
      rw [Unitary.conjStarAlgAut_apply]
      conv_lhs =>
        rw [hB.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply,
          spectral_smul_one_eq hB μ]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      rfl
    rw [hspec]
    exact spectral_diag_posSemidef hB
      (fun i ↦ sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i)))

private lemma exists_le_pos_smul_one_of_posDef {n : Type*} [Finite n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosDef) :
    ∃ M > (0 : ℝ), B ≤ M • (1 : Matrix n n ℝ) := by
  classical
  have _inst : Fintype n := Fintype.ofFinite n
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, zero_lt_one, (Subsingleton.elim B ((1 : ℝ) • (1 : Matrix n n ℝ))).le⟩
  · let M : ℝ := Finset.univ.sup' Finset.univ_nonempty hB.isHermitian.eigenvalues
    have hMpos : 0 < M :=
      lt_of_lt_of_le (hB.eigenvalues_pos (Classical.arbitrary n))
        (Finset.le_sup' hB.isHermitian.eigenvalues (Finset.mem_univ _))
    refine ⟨M, hMpos, ?_⟩
    rw [le_iff]
    have hspec : M • (1 : Matrix n n ℝ) - B =
        Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hB.isHermitian.eigenvectorUnitary
          (diagonal (fun i ↦ M - hB.isHermitian.eigenvalues i)) := by
      rw [Unitary.conjStarAlgAut_apply]
      conv_lhs =>
        rw [hB.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply,
          spectral_smul_one_eq hB M]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      rfl
    rw [hspec]
    exact spectral_diag_posSemidef hB
      (fun i ↦ sub_nonneg.mpr (Finset.le_sup' _ (Finset.mem_univ i)))

private lemma dotProduct_self_le_of_smul_one_le {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} {c : ℝ} (hc : 0 < c) (hQ : c • (1 : Matrix m m ℝ) ≤ Q)
    (u v : m → ℝ) (hQuv : Q *ᵥ u = v) :
    c ^ 2 * (u ⬝ᵥ u) ≤ v ⬝ᵥ v := by
  have h1 : c * (u ⬝ᵥ u) ≤ u ⬝ᵥ v := by
    have hpsd := (le_iff.mp hQ).dotProduct_mulVec_nonneg u
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, hQuv, sub_nonneg] at hpsd
    exact hpsd
  have h2 : 0 ≤ (c • u - v) ⬝ᵥ (c • u - v) := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg (c • u - v)
  have h3 : (c • u - v) ⬝ᵥ (c • u - v) =
      c ^ 2 * (u ⬝ᵥ u) - 2 * c * (u ⬝ᵥ v) + (v ⬝ᵥ v) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v u]
    ring
  rw [h3] at h2
  nlinarith

private lemma isMinOn_iff_eq_of_eq_add_quad {m : Type*} [Fintype m]
    {f : (m → ℝ) → ℝ} {Q : Matrix m m ℝ} (hQ : Q.PosDef) (est ϑ : m → ℝ)
    (hquad : ∀ w, f w = f est + (w - est) ⬝ᵥ (Q *ᵥ (w - est))) :
    IsMinOn f Set.univ ϑ ↔ ϑ = est := by
  constructor
  · intro hmin
    by_contra hne
    have hle : f ϑ ≤ f est := isMinOn_univ_iff.mp hmin est
    rw [hquad ϑ] at hle
    have hpos : 0 < (ϑ - est) ⬝ᵥ (Q *ᵥ (ϑ - est)) := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl
    refine isMinOn_univ_iff.mpr fun w ↦ ?_
    rw [hquad w]
    have hnn : 0 ≤ (w - ϑ) ⬝ᵥ (Q *ᵥ (w - ϑ)) := by
      simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (w - ϑ)
    linarith

end Helpers

section InformationMatrix

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- Unregularized exponentially weighted regressor Gram matrix
$\sum_{i=0}^{k-1} \lambda^{k-1-i} \psi_i T^{-1} \psi_i^T$. -/
noncomputable def rlsGram (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (k : ℕ) : Matrix m m ℝ :=
  ∑ i ∈ Finset.range k, lam ^ (k - 1 - i) • (ψ i * T⁻¹ * (ψ i)ᵀ)

lemma rlsGram_def (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ) (k : ℕ) :
    rlsGram ψ T lam k =
      ∑ i ∈ Finset.range k, lam ^ (k - 1 - i) • (ψ i * T⁻¹ * (ψ i)ᵀ) := by rfl

/-- At horizon `0`, the unregularized Gram matrix vanishes. -/
@[simp, grind =]
lemma rlsGram_zero (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ) :
    rlsGram ψ T lam 0 = 0 := by
  simp [rlsGram_def]

/-- Recursive update of `rlsGram` from horizon `k` to `k + 1`. -/
theorem rlsGram_succ (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ) (k : ℕ) :
    rlsGram ψ T lam (k + 1) = lam • rlsGram ψ T lam k + ψ k * T⁻¹ * (ψ k)ᵀ := by
  rw [rlsGram_def, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
  congr 1
  rw [rlsGram_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hsub : k - i = (k - 1 - i) + 1 := by omega
  rw [smul_smul, hsub, pow_succ']

/-- Under positive-definite `T` and `0 ≤ lam`, `rlsGram` is positive semidefinite at every
horizon `k`. -/
theorem posSemidef_rlsGram [Finite m] {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ} {lam : ℝ}
    (hT : T.PosDef) (hlam : 0 ≤ lam) (k : ℕ) :
    (rlsGram ψ T lam k).PosSemidef := by
  rw [rlsGram_def]
  exact posSemidef_sum _ fun i _ ↦
    (posSemidef_mul_inv_mul_transpose hT (ψ i)).smul (pow_nonneg hlam _)

section WithM

variable [Fintype m] [DecidableEq m]

/-- Recursive information matrix $Q_k = P_{k-1}^{-1}$ initialized at $Q_0 = P_{-1}^{-1}$ and
updated via $Q_{k+1} = \lambda Q_k + \psi_k T^{-1} \psi_k^T$. -/
noncomputable def rlsCovInv (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) : ℕ → Matrix m m ℝ
  | 0 => P_init⁻¹
  | k + 1 => lam • rlsCovInv ψ T lam P_init k + ψ k * T⁻¹ * (ψ k)ᵀ

@[simp, grind =]
lemma rlsCovInv_zero (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) :
    rlsCovInv ψ T lam P_init 0 = P_init⁻¹ := by rfl

@[simp, grind =]
lemma rlsCovInv_succ (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (k : ℕ) :
    rlsCovInv ψ T lam P_init (k + 1) =
      lam • rlsCovInv ψ T lam P_init k + ψ k * T⁻¹ * (ψ k)ᵀ := by rfl

lemma rlsCovInv_def (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) :
    rlsCovInv ψ T lam P_init 0 = P_init⁻¹ ∧
      ∀ k, rlsCovInv ψ T lam P_init (k + 1) =
        lam • rlsCovInv ψ T lam P_init k + ψ k * T⁻¹ * (ψ k)ᵀ := by
  exact ⟨rfl, fun _ ↦ rfl⟩

/-- Decomposition of `rlsCovInv` into the decaying prior term and the unregularized Gram matrix. -/
theorem rlsCovInv_eq_smul_add_rlsGram (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (k : ℕ) :
    rlsCovInv ψ T lam P_init k = lam ^ k • P_init⁻¹ + rlsGram ψ T lam k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rlsCovInv_succ, ih, smul_add, smul_smul, ← pow_succ', rlsGram_succ, add_assoc]

/-- Closed-form sum expansion $P_{k-1}^{-1} = \lambda^k P_{-1}^{-1} + \sum_{i=0}^{k-1}
\lambda^{k-1-i} \psi_i T^{-1} \psi_i^T$. -/
theorem rlsCovInv_eq_sum (ψ : ℕ → Matrix m n ℝ) (T : Matrix n n ℝ) (lam : ℝ)
    (P_init : Matrix m m ℝ) (k : ℕ) :
    rlsCovInv ψ T lam P_init k =
      lam ^ k • P_init⁻¹ + ∑ i ∈ Finset.range k, lam ^ (k - 1 - i) • (ψ i * T⁻¹ * (ψ i)ᵀ) := by
  rw [rlsCovInv_eq_smul_add_rlsGram, rlsGram_def]

/-- Under positive-definite `T` and `P_init` and `0 < lam`, every information matrix
`rlsCovInv ψ T lam P_init k` is positive definite. -/
theorem posDef_rlsCovInv {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ} {lam : ℝ}
    {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    (rlsCovInv ψ T lam P_init k).PosDef := by
  induction k with
  | zero =>
    rw [rlsCovInv_zero]
    exact hP.inv
  | succ k ih =>
    rw [rlsCovInv_succ]
    exact (ih.smul hlam).add_posSemidef (posSemidef_mul_inv_mul_transpose hT (ψ k))

/-- Under positive-definite `T` and `P_init` and `0 < lam`, every information matrix
`rlsCovInv ψ T lam P_init k` is invertible. -/
theorem isUnit_rlsCovInv {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ} {lam : ℝ}
    {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    IsUnit (rlsCovInv ψ T lam P_init k) :=
  (posDef_rlsCovInv hT hP hlam k).isUnit

end WithM

omit [Fintype n] [DecidableEq n] in
/-- Under positive-definite `T` and `P` and `0 < lam`, the single-step gain denominator
`rlsGainDenomStep ψ T lam P k` is positive definite. -/
theorem posDef_rlsGainDenomStep [Fintype m] [Finite n] {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ}
    {lam : ℝ} {P : Matrix m m ℝ} (hT : T.PosDef) (hP : P.PosDef) (hlam : 0 < lam) (k : ℕ) :
    (rlsGainDenomStep ψ T lam P k).PosDef := by
  rw [rlsGainDenomStep_apply]
  exact (hT.smul hlam).add_posSemidef (posSemidef_transpose_mul_mul hP (ψ k))

/-- Under positive-definite `T` and `P` and `0 < lam`, the single-step gain denominator
`rlsGainDenomStep ψ T lam P k` is invertible. -/
theorem isUnit_rlsGainDenomStep [Fintype m] {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ} {lam : ℝ}
    {P : Matrix m m ℝ} (hT : T.PosDef) (hP : P.PosDef) (hlam : 0 < lam) (k : ℕ) :
    IsUnit (rlsGainDenomStep ψ T lam P k) :=
  (posDef_rlsGainDenomStep hT hP hlam k).isUnit

end InformationMatrix

section WoodburyEquivalence

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

section Step

variable {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ} {lam : ℝ} {P : Matrix m m ℝ}

/-- Algebraic cancellation identity $(\lambda P^{-1} + \psi_k T^{-1} \psi_k^T) P \psi_k =
\psi_k T^{-1} (\lambda T + \psi_k^T P \psi_k)$ for positive-definite `T` and `P`. -/
theorem smul_inv_add_mul_inv_transpose_mul_mul (hT : T.PosDef) (hP : P.PosDef) (k : ℕ) :
    (lam • P⁻¹ + ψ k * T⁻¹ * (ψ k)ᵀ) * P * ψ k =
      ψ k * T⁻¹ * rlsGainDenomStep ψ T lam P k := by
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_det_of_posDef hP)
  have hTinv : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T (isUnit_det_of_posDef hT)
  rw [rlsGainDenomStep_apply, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    hPinv, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc (ψ k) T⁻¹ T,
    hTinv, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- Right-multiplying by the inverse gain denominator gives
$(\lambda P^{-1} + \psi_k T^{-1} \psi_k^T) (P \psi_k D_k^{-1}) = \psi_k T^{-1}$. -/
theorem smul_inv_add_mul_inv_transpose_mul_gain (hT : T.PosDef) (hP : P.PosDef)
    (hlam : 0 < lam) (k : ℕ) :
    (lam • P⁻¹ + ψ k * T⁻¹ * (ψ k)ᵀ) *
        (P * ψ k * (rlsGainDenomStep ψ T lam P k)⁻¹) =
      ψ k * T⁻¹ := by
  have hDinv : rlsGainDenomStep ψ T lam P k * (rlsGainDenomStep ψ T lam P k)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef (posDef_rlsGainDenomStep hT hP hlam k))
  calc
    (lam • P⁻¹ + ψ k * T⁻¹ * (ψ k)ᵀ) * (P * ψ k * (rlsGainDenomStep ψ T lam P k)⁻¹)
        = ((lam • P⁻¹ + ψ k * T⁻¹ * (ψ k)ᵀ) * P * ψ k) *
            (rlsGainDenomStep ψ T lam P k)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (ψ k * T⁻¹ * rlsGainDenomStep ψ T lam P k) * (rlsGainDenomStep ψ T lam P k)⁻¹ := by
          rw [smul_inv_add_mul_inv_transpose_mul_mul hT hP k]
    _ = ψ k * T⁻¹ * (rlsGainDenomStep ψ T lam P k * (rlsGainDenomStep ψ T lam P k)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = ψ k * T⁻¹ := by rw [hDinv, Matrix.mul_one]

/-- Direct Woodbury verification:
$(\lambda P^{-1} + \psi_k T^{-1} \psi_k^T) \cdot
\mathrm{rlsCovStep}(\psi, T, \lambda, P, k) = I$. -/
theorem smul_inv_add_mul_inv_transpose_mul_rlsCovStep (hT : T.PosDef) (hP : P.PosDef)
    (hlam : 0 < lam) (k : ℕ) :
    (lam • P⁻¹ + ψ k * T⁻¹ * (ψ k)ᵀ) * rlsCovStep ψ T lam P k = 1 := by
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_det_of_posDef hP)
  have hgain := smul_inv_add_mul_inv_transpose_mul_gain (ψ := ψ) hT hP hlam k
  rw [rlsCovStep_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub]
  have h1 : (lam • P⁻¹ + ψ k * T⁻¹ * (ψ k)ᵀ) * P =
      lam • 1 + ψ k * T⁻¹ * (ψ k)ᵀ * P := by
    rw [Matrix.add_mul, Matrix.smul_mul, hPinv]
  have h2 : (lam • P⁻¹ + ψ k * T⁻¹ * (ψ k)ᵀ) *
      (P * ψ k * (rlsGainDenomStep ψ T lam P k)⁻¹ * (ψ k)ᵀ * P) =
      ψ k * T⁻¹ * (ψ k)ᵀ * P := by
    calc
      (lam • P⁻¹ + ψ k * T⁻¹ * (ψ k)ᵀ) *
          (P * ψ k * (rlsGainDenomStep ψ T lam P k)⁻¹ * (ψ k)ᵀ * P)
          = ((lam • P⁻¹ + ψ k * T⁻¹ * (ψ k)ᵀ) *
              (P * ψ k * (rlsGainDenomStep ψ T lam P k)⁻¹)) * ((ψ k)ᵀ * P) := by
            simp only [Matrix.mul_assoc]
      _ = (ψ k * T⁻¹) * ((ψ k)ᵀ * P) := by rw [hgain]
      _ = ψ k * T⁻¹ * (ψ k)ᵀ * P := by simp only [Matrix.mul_assoc]
  rw [h1, h2, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

/-- Woodbury inverse formula for one covariance step:
$\mathrm{rlsCovStep}(\psi, T, \lambda, P, k) = (\lambda P^{-1} + \psi_k T^{-1} \psi_k^T)^{-1}$. -/
theorem rlsCovStep_eq_inv (hT : T.PosDef) (hP : P.PosDef) (hlam : 0 < lam) (k : ℕ) :
    rlsCovStep ψ T lam P k = (lam • P⁻¹ + ψ k * T⁻¹ * (ψ k)ᵀ)⁻¹ :=
  (Matrix.inv_eq_right_inv (smul_inv_add_mul_inv_transpose_mul_rlsCovStep hT hP hlam k)).symm

/-- Inverse of a single covariance step:
$(\mathrm{rlsCovStep}(\psi, T, \lambda, P, k))^{-1} = \lambda P^{-1} + \psi_k T^{-1} \psi_k^T$. -/
theorem rlsCovStep_inv (hT : T.PosDef) (hP : P.PosDef) (hlam : 0 < lam) (k : ℕ) :
    (rlsCovStep ψ T lam P k)⁻¹ = lam • P⁻¹ + ψ k * T⁻¹ * (ψ k)ᵀ :=
  Matrix.inv_eq_left_inv (smul_inv_add_mul_inv_transpose_mul_rlsCovStep hT hP hlam k)

/-- A single covariance step preserves positive definiteness. -/
theorem posDef_rlsCovStep (hT : T.PosDef) (hP : P.PosDef) (hlam : 0 < lam) (k : ℕ) :
    (rlsCovStep ψ T lam P k).PosDef := by
  rw [rlsCovStep_eq_inv hT hP hlam k]
  exact ((hP.inv.smul hlam).add_posSemidef (posSemidef_mul_inv_mul_transpose hT (ψ k))).inv

/-- A single covariance step preserves invertibility. -/
theorem isUnit_rlsCovStep (hT : T.PosDef) (hP : P.PosDef) (hlam : 0 < lam) (k : ℕ) :
    IsUnit (rlsCovStep ψ T lam P k) :=
  (posDef_rlsCovStep hT hP hlam k).isUnit

end Step

section Trajectory

variable {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ} {lam : ℝ} {P_init : Matrix m m ℝ}

/-- Trajectory equivalence between the Riccati covariance `rlsCovPrev` and the inverse of
`rlsCovInv`: $P_{k-1} = Q_k^{-1}$ for every $k \in \mathbb{N}$. -/
theorem rlsCovPrev_eq_inv_rlsCovInv (hT : T.PosDef) (hP : P_init.PosDef)
    (hlam : 0 < lam) (k : ℕ) :
    rlsCovPrev ψ T lam P_init k = (rlsCovInv ψ T lam P_init k)⁻¹ := by
  induction k with
  | zero =>
    rw [rlsCovPrev_zero, rlsCovInv_zero, Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_of_posDef hP)]
  | succ k ih =>
    have hQk : (rlsCovInv ψ T lam P_init k).PosDef := posDef_rlsCovInv hT hP hlam k
    have hPk : (rlsCovPrev ψ T lam P_init k).PosDef := by rw [ih]; exact hQk.inv
    have hPkinv : (rlsCovPrev ψ T lam P_init k)⁻¹ = rlsCovInv ψ T lam P_init k := by
      rw [ih, Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_of_posDef hQk)]
    rw [rlsCovPrev_succ, rlsCovStep_eq_inv hT hPk hlam k, hPkinv, rlsCovInv_succ]

/-- Every shifted covariance matrix `rlsCovPrev ψ T lam P_init k` is positive definite. -/
theorem posDef_rlsCovPrev (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    (rlsCovPrev ψ T lam P_init k).PosDef := by
  rw [rlsCovPrev_eq_inv_rlsCovInv hT hP hlam k]
  exact (posDef_rlsCovInv hT hP hlam k).inv

/-- Every shifted covariance matrix `rlsCovPrev ψ T lam P_init k` is invertible. -/
theorem isUnit_rlsCovPrev (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    IsUnit (rlsCovPrev ψ T lam P_init k) :=
  (posDef_rlsCovPrev hT hP hlam k).isUnit

/-- Every RLSFF covariance matrix `rlsCov ψ T lam P_init k` is positive definite. -/
theorem posDef_rlsCov (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    (rlsCov ψ T lam P_init k).PosDef := by
  rw [rlsCov_apply]
  exact posDef_rlsCovPrev hT hP hlam (k + 1)

/-- Every RLSFF covariance matrix `rlsCov ψ T lam P_init k` is invertible. -/
theorem isUnit_rlsCov (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    IsUnit (rlsCov ψ T lam P_init k) :=
  (posDef_rlsCov hT hP hlam k).isUnit

/-- Every RLSFF gain denominator `rlsGainDenom ψ T lam P_init k` is positive definite. -/
theorem posDef_rlsGainDenom (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    (rlsGainDenom ψ T lam P_init k).PosDef := by
  rw [rlsGainDenom_apply]
  exact posDef_rlsGainDenomStep hT (posDef_rlsCovPrev hT hP hlam k) hlam k

/-- Every RLSFF gain denominator `rlsGainDenom ψ T lam P_init k` is invertible. -/
theorem isUnit_rlsGainDenom (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    IsUnit (rlsGainDenom ψ T lam P_init k) :=
  (posDef_rlsGainDenom hT hP hlam k).isUnit

/-- Inverse identification $Q_k = P_{k-1}^{-1}$. -/
theorem rlsCovInv_eq_inv_rlsCovPrev (hT : T.PosDef) (hP : P_init.PosDef)
    (hlam : 0 < lam) (k : ℕ) :
    rlsCovInv ψ T lam P_init k = (rlsCovPrev ψ T lam P_init k)⁻¹ := by
  rw [rlsCovPrev_eq_inv_rlsCovInv hT hP hlam k,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_of_posDef (posDef_rlsCovInv hT hP hlam k))]

/-- Left-right inverse identity $P_{k-1} P_{k-1}^{-1} = I$. -/
theorem rlsCovPrev_mul_rlsCovInv (hT : T.PosDef) (hP : P_init.PosDef)
    (hlam : 0 < lam) (k : ℕ) :
    rlsCovPrev ψ T lam P_init k * rlsCovInv ψ T lam P_init k = 1 := by
  rw [rlsCovPrev_eq_inv_rlsCovInv hT hP hlam k]
  exact Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef (posDef_rlsCovInv hT hP hlam k))

/-- Right-left inverse identity $P_{k-1}^{-1} P_{k-1} = I$. -/
theorem rlsCovInv_mul_rlsCovPrev (hT : T.PosDef) (hP : P_init.PosDef)
    (hlam : 0 < lam) (k : ℕ) :
    rlsCovInv ψ T lam P_init k * rlsCovPrev ψ T lam P_init k = 1 := by
  rw [rlsCovPrev_eq_inv_rlsCovInv hT hP hlam k]
  exact Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef (posDef_rlsCovInv hT hP hlam k))

/-- Recursive inverse update $P_k^{-1} = \lambda P_{k-1}^{-1} + \psi_k T^{-1} \psi_k^T$ on
`rlsCovPrev`. -/
theorem rlsCovPrev_inv_succ (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    (rlsCovPrev ψ T lam P_init (k + 1))⁻¹ =
      lam • (rlsCovPrev ψ T lam P_init k)⁻¹ + ψ k * T⁻¹ * (ψ k)ᵀ := by
  rw [← rlsCovInv_eq_inv_rlsCovPrev hT hP hlam (k + 1),
    ← rlsCovInv_eq_inv_rlsCovPrev hT hP hlam k, rlsCovInv_succ]

/-- Recursive inverse identity for `rlsCov`:
$P_k^{-1} = \lambda P_{k-1}^{-1} + \psi_k T^{-1} \psi_k^T$. -/
theorem rlsCov_inv_eq (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    (rlsCov ψ T lam P_init k)⁻¹ =
      lam • (rlsCovPrev ψ T lam P_init k)⁻¹ + ψ k * T⁻¹ * (ψ k)ᵀ := by
  rw [rlsCov_apply]
  exact rlsCovPrev_inv_succ hT hP hlam k

/-- Initial inverse covariance identity
$P_0^{-1} = \lambda P_{-1}^{-1} + \psi_0 T^{-1} \psi_0^T$. -/
theorem rlsCov_inv_zero (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) :
    (rlsCov ψ T lam P_init 0)⁻¹ = lam • P_init⁻¹ + ψ 0 * T⁻¹ * (ψ 0)ᵀ := by
  rw [rlsCov_inv_eq hT hP hlam 0, rlsCovPrev_zero]

/-- Successor inverse covariance recursion
$P_{k+1}^{-1} = \lambda P_k^{-1} + \psi_{k+1} T^{-1} \psi_{k+1}^T$. -/
theorem rlsCov_inv_succ (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    (rlsCov ψ T lam P_init (k + 1))⁻¹ =
      lam • (rlsCov ψ T lam P_init k)⁻¹ + ψ (k + 1) * T⁻¹ * (ψ (k + 1))ᵀ := by
  rw [rlsCov_inv_eq hT hP hlam (k + 1), rlsCov_apply]

/-- Identification $P_k = Q_{k+1}^{-1}$. -/
theorem rlsCov_eq_inv_rlsCovInv (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    rlsCov ψ T lam P_init k = (rlsCovInv ψ T lam P_init (k + 1))⁻¹ := by
  rw [rlsCov_apply]
  exact rlsCovPrev_eq_inv_rlsCovInv hT hP hlam (k + 1)

/-- Identification $Q_{k+1} = P_k^{-1}$. -/
theorem rlsCovInv_succ_eq_inv_rlsCov (hT : T.PosDef) (hP : P_init.PosDef)
    (hlam : 0 < lam) (k : ℕ) :
    rlsCovInv ψ T lam P_init (k + 1) = (rlsCov ψ T lam P_init k)⁻¹ := by
  rw [rlsCov_apply]
  exact rlsCovInv_eq_inv_rlsCovPrev hT hP hlam (k + 1)

end Trajectory

end WoodburyEquivalence

section InformationVector

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- Unregularized exponentially weighted normal-equations vector
$\sum_{i=0}^{k-1} \lambda^{k-1-i} \psi_i T^{-1} y_{i+1}$. -/
noncomputable def rlsUnregInfoVec (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    (T : Matrix n n ℝ) (lam : ℝ) (k : ℕ) : m → ℝ :=
  ∑ i ∈ Finset.range k, lam ^ (k - 1 - i) • ((ψ i * T⁻¹) *ᵥ y (i + 1))

lemma rlsUnregInfoVec_def (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    (T : Matrix n n ℝ) (lam : ℝ) (k : ℕ) :
    rlsUnregInfoVec ψ y T lam k =
      ∑ i ∈ Finset.range k, lam ^ (k - 1 - i) • ((ψ i * T⁻¹) *ᵥ y (i + 1)) := by rfl

@[simp, grind =]
lemma rlsUnregInfoVec_zero (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    (T : Matrix n n ℝ) (lam : ℝ) :
    rlsUnregInfoVec ψ y T lam 0 = 0 := by
  simp [rlsUnregInfoVec_def]

/-- Recursive update of `rlsUnregInfoVec` from horizon `k` to `k + 1`. -/
theorem rlsUnregInfoVec_succ (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    (T : Matrix n n ℝ) (lam : ℝ) (k : ℕ) :
    rlsUnregInfoVec ψ y T lam (k + 1) =
      lam • rlsUnregInfoVec ψ y T lam k + (ψ k * T⁻¹) *ᵥ y (k + 1) := by
  rw [rlsUnregInfoVec_def, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    one_smul]
  congr 1
  rw [rlsUnregInfoVec_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hsub : k - i = (k - 1 - i) + 1 := by omega
  rw [smul_smul, hsub, pow_succ']

section WithM

variable [Fintype m] [DecidableEq m]

/-- Recursive information vector $b_k$ initialized at $b_0 = P_{-1}^{-1} \theta_0$ and updated
via $b_{k+1} = \lambda b_k + \psi_k T^{-1} y_{k+1}$. -/
noncomputable def rlsInfoVec (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) : ℕ → (m → ℝ)
  | 0 => P_init⁻¹ *ᵥ θ₀
  | k + 1 => lam • rlsInfoVec ψ y T lam P_init θ₀ k + (ψ k * T⁻¹) *ᵥ y (k + 1)

@[simp, grind =]
lemma rlsInfoVec_zero (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) :
    rlsInfoVec ψ y T lam P_init θ₀ 0 = P_init⁻¹ *ᵥ θ₀ := by rfl

@[simp, grind =]
lemma rlsInfoVec_succ (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) (k : ℕ) :
    rlsInfoVec ψ y T lam P_init θ₀ (k + 1) =
      lam • rlsInfoVec ψ y T lam P_init θ₀ k + (ψ k * T⁻¹) *ᵥ y (k + 1) := by rfl

lemma rlsInfoVec_def (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) :
    rlsInfoVec ψ y T lam P_init θ₀ 0 = P_init⁻¹ *ᵥ θ₀ ∧
      ∀ k, rlsInfoVec ψ y T lam P_init θ₀ (k + 1) =
        lam • rlsInfoVec ψ y T lam P_init θ₀ k + (ψ k * T⁻¹) *ᵥ y (k + 1) := by
  exact ⟨rfl, fun _ ↦ rfl⟩

/-- Decomposition of `rlsInfoVec` into the decaying prior term and `rlsUnregInfoVec`. -/
theorem rlsInfoVec_eq_smul_add_rlsUnregInfoVec (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    (T : Matrix n n ℝ) (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) (k : ℕ) :
    rlsInfoVec ψ y T lam P_init θ₀ k =
      lam ^ k • (P_init⁻¹ *ᵥ θ₀) + rlsUnregInfoVec ψ y T lam k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rlsInfoVec_succ, ih, smul_add, smul_smul, ← pow_succ', rlsUnregInfoVec_succ, add_assoc]

/-- Closed-form sum expansion of the recursive information vector `rlsInfoVec`. -/
theorem rlsInfoVec_eq_sum (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ)
    (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ) (k : ℕ) :
    rlsInfoVec ψ y T lam P_init θ₀ k =
      lam ^ k • (P_init⁻¹ *ᵥ θ₀) +
        ∑ i ∈ Finset.range k, lam ^ (k - 1 - i) • ((ψ i * T⁻¹) *ᵥ y (i + 1)) := by
  rw [rlsInfoVec_eq_smul_add_rlsUnregInfoVec, rlsUnregInfoVec_def]

/-- Exact algebraic normal-equations identity $P_{k-1}^{-1} \hat\theta_k = b_k$ for every
$k \in \mathbb{N}$. -/
theorem rlsCovInv_mulVec_rlsEstimate (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    (T : Matrix n n ℝ) (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ)
    (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    rlsCovInv ψ T lam P_init k *ᵥ rlsEstimate ψ y T lam P_init θ₀ k =
      rlsInfoVec ψ y T lam P_init θ₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    set P := rlsCovPrev ψ T lam P_init k
    set est := rlsEstimate ψ y T lam P_init θ₀ k
    have hPpos : P.PosDef := posDef_rlsCovPrev hT hP hlam k
    have hQeq : rlsCovInv ψ T lam P_init k = P⁻¹ :=
      rlsCovInv_eq_inv_rlsCovPrev hT hP hlam k
    have hgain : rlsCovInv ψ T lam P_init (k + 1) *
        (P * ψ k * (rlsGainDenom ψ T lam P_init k)⁻¹) = ψ k * T⁻¹ := by
      rw [rlsCovInv_succ, hQeq, rlsGainDenom_apply]
      exact smul_inv_add_mul_inv_transpose_mul_gain hT hPpos hlam k
    rw [rlsEstimate_succ, mulVec_add, mulVec_mulVec, hgain]
    have hfirst : rlsCovInv ψ T lam P_init (k + 1) *ᵥ est =
        lam • (rlsCovInv ψ T lam P_init k *ᵥ est) + (ψ k * T⁻¹) *ᵥ ((ψ k)ᵀ *ᵥ est) := by
      rw [rlsCovInv_succ, add_mulVec, smul_mulVec, mulVec_mulVec]
    rw [hfirst, ih, rlsInfoVec_succ, add_assoc, ← mulVec_add, add_sub_cancel]

/-- Exact closed-form representation $\hat\theta_k = P_{k-1} b_k$ for every $k \in \mathbb{N}$. -/
theorem rlsEstimate_eq_cov_mulVec_info (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    (T : Matrix n n ℝ) (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ)
    (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    rlsEstimate ψ y T lam P_init θ₀ k =
      rlsCovPrev ψ T lam P_init k *ᵥ rlsInfoVec ψ y T lam P_init θ₀ k := by
  rw [← rlsCovInv_mulVec_rlsEstimate ψ y T lam P_init θ₀ hT hP hlam k, mulVec_mulVec,
    rlsCovPrev_mul_rlsCovInv hT hP hlam k, one_mulVec]

end WithM

end InformationVector

section RegularizedCostMinimization

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ) (lam : ℝ)
  (P_init : Matrix m m ℝ) (θ₀ : m → ℝ)

/-- Quadratic expansion of the regularized weighted least-squares cost `rlsRegWeightedCost`. -/
theorem rlsRegWeightedCost_eq_quad_form {T : Matrix n n ℝ} {P_init : Matrix m m ℝ}
    (hT : T.PosDef) (hP : P_init.PosDef) (k : ℕ) (ϑ : m → ℝ) :
    rlsRegWeightedCost ψ y T lam P_init θ₀ k ϑ =
      ϑ ⬝ᵥ (rlsCovInv ψ T lam P_init k *ᵥ ϑ) -
        2 * (ϑ ⬝ᵥ rlsInfoVec ψ y T lam P_init θ₀ k) +
        rlsRegWeightedCost ψ y T lam P_init θ₀ k 0 := by
  induction k with
  | zero =>
    rw [rlsRegWeightedCost_zero, rlsRegWeightedCost_zero, zero_sub, neg_dotProduct,
      mulVec_neg, dotProduct_neg, neg_neg, rlsCovInv_zero, rlsInfoVec_zero]
    exact sub_dotProduct_mulVec_sub hP.inv.isHermitian ϑ θ₀
  | succ k ih =>
    rw [rlsRegWeightedCost_succ, rlsRegWeightedCost_succ (ϑ := 0), ih, mulVec_zero, sub_zero,
      rlsCovInv_succ, rlsInfoVec_succ, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      step_quad_expansion hT (ψ k) (y (k + 1)) ϑ]
    ring

/-- Completing the square for the regularized weighted least-squares cost around
`rlsEstimate`. -/
theorem rlsRegWeightedCost_eq_add_quad {T : Matrix n n ℝ} {lam : ℝ} {P_init : Matrix m m ℝ}
    (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) (ϑ : m → ℝ) :
    rlsRegWeightedCost ψ y T lam P_init θ₀ k ϑ =
      rlsRegWeightedCost ψ y T lam P_init θ₀ k (rlsEstimate ψ y T lam P_init θ₀ k) +
        (ϑ - rlsEstimate ψ y T lam P_init θ₀ k) ⬝ᵥ
          (rlsCovInv ψ T lam P_init k *ᵥ (ϑ - rlsEstimate ψ y T lam P_init θ₀ k)) := by
  set est := rlsEstimate ψ y T lam P_init θ₀ k
  set Q := rlsCovInv ψ T lam P_init k
  have hQ : Q.IsHermitian := (posDef_rlsCovInv hT hP hlam k).isHermitian
  have hQest : Q *ᵥ est = rlsInfoVec ψ y T lam P_init θ₀ k :=
    rlsCovInv_mulVec_rlsEstimate ψ y T lam P_init θ₀ hT hP hlam k
  rw [rlsRegWeightedCost_eq_quad_form ψ y lam θ₀ hT hP k ϑ,
    rlsRegWeightedCost_eq_quad_form ψ y lam θ₀ hT hP k est,
    sub_dotProduct_mulVec_sub hQ ϑ est, hQest]
  ring

/-- `rlsEstimate` achieves value at most `rlsRegWeightedCost ... ϑ` for all `ϑ`. -/
theorem rlsRegWeightedCost_rlsEstimate_le {T : Matrix n n ℝ} {lam : ℝ} {P_init : Matrix m m ℝ}
    (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) (ϑ : m → ℝ) :
    rlsRegWeightedCost ψ y T lam P_init θ₀ k (rlsEstimate ψ y T lam P_init θ₀ k) ≤
      rlsRegWeightedCost ψ y T lam P_init θ₀ k ϑ := by
  rw [rlsRegWeightedCost_eq_add_quad ψ y θ₀ hT hP hlam k ϑ]
  have hnn : 0 ≤ (ϑ - rlsEstimate ψ y T lam P_init θ₀ k) ⬝ᵥ
      (rlsCovInv ψ T lam P_init k *ᵥ (ϑ - rlsEstimate ψ y T lam P_init θ₀ k)) := by
    simpa only [star_trivial] using
      (posDef_rlsCovInv hT hP hlam k).posSemidef.dotProduct_mulVec_nonneg
        (ϑ - rlsEstimate ψ y T lam P_init θ₀ k)
  linarith

/-- Strict inequality in `rlsRegWeightedCost` away from `rlsEstimate`. -/
theorem rlsRegWeightedCost_rlsEstimate_lt {ψ : ℕ → Matrix m n ℝ} {y : ℕ → (n → ℝ)}
    {T : Matrix n n ℝ} {lam : ℝ} {P_init : Matrix m m ℝ} {θ₀ : m → ℝ}
    (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) {ϑ : m → ℝ}
    (hne : ϑ ≠ rlsEstimate ψ y T lam P_init θ₀ k) :
    rlsRegWeightedCost ψ y T lam P_init θ₀ k (rlsEstimate ψ y T lam P_init θ₀ k) <
      rlsRegWeightedCost ψ y T lam P_init θ₀ k ϑ := by
  rw [rlsRegWeightedCost_eq_add_quad ψ y θ₀ hT hP hlam k ϑ]
  have hpos : 0 < (ϑ - rlsEstimate ψ y T lam P_init θ₀ k) ⬝ᵥ
      (rlsCovInv ψ T lam P_init k *ᵥ (ϑ - rlsEstimate ψ y T lam P_init θ₀ k)) := by
    simpa only [star_trivial] using
      (posDef_rlsCovInv hT hP hlam k).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- `rlsEstimate` is a global minimizer of `rlsRegWeightedCost` for every horizon `k`. -/
theorem isMinOn_rlsRegWeightedCost_rlsEstimate {T : Matrix n n ℝ} {lam : ℝ}
    {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) :
    IsMinOn (rlsRegWeightedCost ψ y T lam P_init θ₀ k) Set.univ
      (rlsEstimate ψ y T lam P_init θ₀ k) :=
  isMinOn_univ_iff.mpr (rlsRegWeightedCost_rlsEstimate_le ψ y θ₀ hT hP hlam k)

/-- `rlsEstimate` is the unique global minimizer of `rlsRegWeightedCost` for every horizon `k`. -/
theorem isMinOn_rlsRegWeightedCost_iff_eq_rlsEstimate {ψ : ℕ → Matrix m n ℝ} {y : ℕ → (n → ℝ)}
    {T : Matrix n n ℝ} {lam : ℝ} {P_init : Matrix m m ℝ} {θ₀ : m → ℝ}
    (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (k : ℕ) (ϑ : m → ℝ) :
    IsMinOn (rlsRegWeightedCost ψ y T lam P_init θ₀ k) Set.univ ϑ ↔
      ϑ = rlsEstimate ψ y T lam P_init θ₀ k :=
  isMinOn_iff_eq_of_eq_add_quad (posDef_rlsCovInv hT hP hlam k) _ ϑ
    (rlsRegWeightedCost_eq_add_quad ψ y θ₀ hT hP hlam k)

end RegularizedCostMinimization

section UnregularizedCost

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Exact finite-horizon difference between `rlsWeightedCost` and `rlsRegWeightedCost`. -/
theorem rlsWeightedCost_sub_rlsRegWeightedCost [DecidableEq m] (ψ : ℕ → Matrix m n ℝ)
    (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ) (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ)
    (k : ℕ) (ϑ : m → ℝ) :
    rlsWeightedCost ψ y T lam k ϑ - rlsRegWeightedCost ψ y T lam P_init θ₀ k ϑ =
      -(lam ^ k * ((ϑ - θ₀) ⬝ᵥ (P_init⁻¹ *ᵥ (ϑ - θ₀)))) := by
  rw [rlsRegWeightedCost_def]
  ring

/-- Exact finite-horizon difference `rlsRegWeightedCost - rlsWeightedCost`. -/
theorem rlsRegWeightedCost_sub_rlsWeightedCost [DecidableEq m] (ψ : ℕ → Matrix m n ℝ)
    (y : ℕ → (n → ℝ)) (T : Matrix n n ℝ) (lam : ℝ) (P_init : Matrix m m ℝ) (θ₀ : m → ℝ)
    (k : ℕ) (ϑ : m → ℝ) :
    rlsRegWeightedCost ψ y T lam P_init θ₀ k ϑ - rlsWeightedCost ψ y T lam k ϑ =
      lam ^ k * ((ϑ - θ₀) ⬝ᵥ (P_init⁻¹ *ᵥ (ϑ - θ₀))) := by
  rw [rlsRegWeightedCost_def]
  ring

/-- Under positive-definite `T` and `0 ≤ lam`, `rlsWeightedCost` is nonnegative. -/
theorem rlsWeightedCost_nonneg (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    {T : Matrix n n ℝ} {lam : ℝ} (hT : T.PosDef) (hlam : 0 ≤ lam) (k : ℕ) (ϑ : m → ℝ) :
    0 ≤ rlsWeightedCost ψ y T lam k ϑ := by
  rw [rlsWeightedCost_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hlam _) ?_
  simpa only [star_trivial] using
    hT.inv.posSemidef.dotProduct_mulVec_nonneg (y i - (ψ (i - 1))ᵀ *ᵥ ϑ)

/-- Quadratic expansion of the unregularized weighted cost `rlsWeightedCost`. -/
theorem rlsWeightedCost_eq_quad_form (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    {T : Matrix n n ℝ} (lam : ℝ) (hT : T.PosDef) (k : ℕ) (ϑ : m → ℝ) :
    rlsWeightedCost ψ y T lam k ϑ =
      ϑ ⬝ᵥ (rlsGram ψ T lam k *ᵥ ϑ) -
        2 * (ϑ ⬝ᵥ rlsUnregInfoVec ψ y T lam k) +
        rlsWeightedCost ψ y T lam k 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rlsWeightedCost_succ, rlsWeightedCost_succ (ϑ := 0), ih, mulVec_zero, sub_zero,
      rlsGram_succ, rlsUnregInfoVec_succ, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      step_quad_expansion hT (ψ k) (y (k + 1)) ϑ]
    ring

/-- Unregularized weighted cost for any output sequence `y` matching `y (k + 1) = rlsOutput ψ θ k`
expressed as a quadratic form in `ϑ - θ` with matrix `rlsGram`. -/
theorem rlsWeightedCost_rlsOutput_eq_quad (ψ : ℕ → Matrix m n ℝ) {y : ℕ → (n → ℝ)}
    {θ : m → ℝ} (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) (T : Matrix n n ℝ) (lam : ℝ)
    (k : ℕ) (ϑ : m → ℝ) :
    rlsWeightedCost ψ y T lam k ϑ =
      (ϑ - θ) ⬝ᵥ (rlsGram ψ T lam k *ᵥ (ϑ - θ)) := by
  rw [rlsWeightedCost_eq_sum_range, rlsGram_def, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hy i, rlsOutput_apply, smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hdiff : (ψ i)ᵀ *ᵥ θ - (ψ i)ᵀ *ᵥ ϑ = -((ψ i)ᵀ *ᵥ (ϑ - θ)) := by rw [mulVec_sub, neg_sub]
  rw [hdiff, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  nth_rw 1 [mulVec_transpose]
  rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (ψ i)]

/-- For any output sequence satisfying `y (k + 1) = rlsOutput ψ θ k`, the unregularized cost
attains its minimum value `0` at `θ`. -/
theorem rlsWeightedCost_rlsOutput_min_zero (ψ : ℕ → Matrix m n ℝ) {y : ℕ → (n → ℝ)}
    {θ : m → ℝ} (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) {T : Matrix n n ℝ} {lam : ℝ}
    (hT : T.PosDef) (hlam : 0 ≤ lam) (k : ℕ) :
    rlsWeightedCost ψ y T lam k θ = 0 ∧
      ∀ ϑ : m → ℝ, 0 ≤ rlsWeightedCost ψ y T lam k ϑ :=
  ⟨by simp [rlsWeightedCost_rlsOutput_eq_quad ψ hy],
    fun ϑ ↦ rlsWeightedCost_nonneg ψ y hT hlam k ϑ⟩

/-- For any output sequence satisfying `y (k + 1) = rlsOutput ψ θ k`, `θ` globally minimizes
`rlsWeightedCost` for every horizon `k`. -/
theorem isMinOn_rlsWeightedCost_rlsOutput_theta (ψ : ℕ → Matrix m n ℝ) {y : ℕ → (n → ℝ)}
    {θ : m → ℝ} (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) {T : Matrix n n ℝ} {lam : ℝ}
    (hT : T.PosDef) (hlam : 0 ≤ lam) (k : ℕ) :
    IsMinOn (rlsWeightedCost ψ y T lam k) Set.univ θ := by
  refine isMinOn_univ_iff.mpr fun ϑ ↦ ?_
  rw [(rlsWeightedCost_rlsOutput_min_zero ψ hy hT hlam k).1]
  exact (rlsWeightedCost_rlsOutput_min_zero ψ hy hT hlam k).2 ϑ

end UnregularizedCost

section PersistenceAndLemma1

variable {m n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma pe_window_lower_bound {ψ : ℕ → Matrix m n ℝ} {S : ℕ} {α β : ℝ}
    [DecidableEq m] (hPE : IsPersistentlyExcitingWith ψ S α β) (j : ℕ) :
    α • (1 : Matrix m m ℝ) ≤ ∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ :=
  ((isPersistentlyExcitingWith_iff ψ S α β).mp hPE j).1

/-- Uniform Loewner lower bound $c I \le \mathrm{rlsGram}(\psi, T, \lambda, k)$ for all
$k \ge S + 1$ under persistence of excitation. -/
theorem exists_pos_smul_one_le_rlsGram [Finite m] [DecidableEq m] {ψ : ℕ → Matrix m n ℝ}
    {T : Matrix n n ℝ} {lam : ℝ} {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hlam : 0 < lam)
    (hα : 0 < α) (hPE : IsPersistentlyExcitingWith ψ S α β) :
    ∃ c > (0 : ℝ), ∀ {k : ℕ}, S + 1 ≤ k → c • (1 : Matrix m m ℝ) ≤ rlsGram ψ T lam k := by
  obtain ⟨μ, hμpos, hμle⟩ := exists_pos_smul_one_le_of_posDef hT.inv
  let c₀ : ℝ := min (lam ^ S) 1
  have hc₀ : 0 < c₀ := lt_min (pow_pos hlam S) zero_lt_one
  refine ⟨c₀ * μ * α, mul_pos (mul_pos hc₀ hμpos) hα, fun {k} hk ↦ ?_⟩
  let j : ℕ := k - 1 - S
  have hsub : Finset.Icc j (j + S) ⊆ Finset.range k := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  have hlam_le : ∀ i ∈ Finset.Icc j (j + S), c₀ ≤ lam ^ (k - 1 - i) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    rcases le_total lam 1 with hlam1 | hlam1
    · exact (min_le_left _ _).trans (pow_le_pow_of_le_one hlam.le hlam1 (by omega))
    · exact (min_le_right _ _).trans (one_le_pow₀ hlam1)
  have hterm_le : ∀ i ∈ Finset.Icc j (j + S),
      (c₀ * μ) • (ψ i * (ψ i)ᵀ) ≤ lam ^ (k - 1 - i) • (ψ i * T⁻¹ * (ψ i)ᵀ) := fun i hi ↦ by
    have hTsub : μ • (ψ i * (ψ i)ᵀ) ≤ ψ i * T⁻¹ * (ψ i)ᵀ := by
      rw [le_iff]
      have hsub_mat : ψ i * T⁻¹ * (ψ i)ᵀ - μ • (ψ i * (ψ i)ᵀ) =
          ψ i * (T⁻¹ - μ • (1 : Matrix n n ℝ)) * (ψ i)ᴴ := by
        rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [hsub_mat]
      exact (le_iff.mp hμle).mul_mul_conjTranspose_same (ψ i)
    have hc_le : (c₀ * μ) • (ψ i * (ψ i)ᵀ) ≤ c₀ • (ψ i * T⁻¹ * (ψ i)ᵀ) := by
      rw [mul_smul, le_iff, ← smul_sub]
      exact (le_iff.mp hTsub).smul hc₀.le
    refine hc_le.trans ?_
    rw [le_iff, ← sub_smul]
    exact (posSemidef_mul_inv_mul_transpose hT (ψ i)).smul (sub_nonneg.mpr (hlam_le i hi))
  have hsum_win : (c₀ * μ * α) • (1 : Matrix m m ℝ) ≤
      ∑ i ∈ Finset.Icc j (j + S), lam ^ (k - 1 - i) • (ψ i * T⁻¹ * (ψ i)ᵀ) := by
    calc
      (c₀ * μ * α) • (1 : Matrix m m ℝ) = (c₀ * μ) • (α • (1 : Matrix m m ℝ)) := by
        rw [smul_smul]
      _ ≤ (c₀ * μ) • ∑ i ∈ Finset.Icc j (j + S), ψ i * (ψ i)ᵀ := by
        rw [le_iff, ← smul_sub]
        exact (le_iff.mp (pe_window_lower_bound hPE j)).smul (mul_pos hc₀ hμpos).le
      _ = ∑ i ∈ Finset.Icc j (j + S), (c₀ * μ) • (ψ i * (ψ i)ᵀ) := Finset.smul_sum
      _ ≤ ∑ i ∈ Finset.Icc j (j + S), lam ^ (k - 1 - i) • (ψ i * T⁻¹ * (ψ i)ᵀ) := by
        rw [le_iff, ← Finset.sum_sub_distrib]
        exact posSemidef_sum _ fun i hi ↦ le_iff.mp (hterm_le i hi)
  refine hsum_win.trans ?_
  rw [rlsGram_def, le_iff, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  exact posSemidef_sum _ fun i _ ↦
    (posSemidef_mul_inv_mul_transpose hT (ψ i)).smul (pow_nonneg hlam.le _)

/-- Under persistence of excitation of window `S`, the unregularized Gram matrix `rlsGram` is
positive definite for every horizon `k ≥ S + 1`. -/
theorem posDef_rlsGram [Finite m] [DecidableEq m] {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ}
    {lam : ℝ} {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hlam : 0 < lam) (hα : 0 < α)
    (hPE : IsPersistentlyExcitingWith ψ S α β) {k : ℕ} (hk : S + 1 ≤ k) :
    (rlsGram ψ T lam k).PosDef := by
  obtain ⟨c, hc, hle⟩ := exists_pos_smul_one_le_rlsGram hT hlam hα hPE
  have heq : rlsGram ψ T lam k = c • (1 : Matrix m m ℝ) + (rlsGram ψ T lam k - c • 1) := by
    abel
  rw [heq]
  exact (PosDef.one.smul hc).add_posSemidef (le_iff.mp (hle hk))

variable [Fintype m] [DecidableEq m]

/-- Under persistence of excitation, `rlsGram ψ T lam k` is invertible for every `k ≥ S + 1`. -/
theorem isUnit_rlsGram {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ} {lam : ℝ}
    {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hlam : 0 < lam) (hα : 0 < α)
    (hPE : IsPersistentlyExcitingWith ψ S α β) {k : ℕ} (hk : S + 1 ≤ k) :
    IsUnit (rlsGram ψ T lam k) :=
  (posDef_rlsGram hT hlam hα hPE hk).isUnit

/-- Uniform Loewner lower bound $c I \le \mathrm{rlsCovInv}(\psi, T, \lambda, P_{-1}, k)$ for
all $k \ge S + 1$ under persistence of excitation. -/
theorem exists_pos_smul_one_le_rlsCovInv {ψ : ℕ → Matrix m n ℝ} {T : Matrix n n ℝ} {lam : ℝ}
    {P_init : Matrix m m ℝ} {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hP : P_init.PosDef)
    (hlam : 0 < lam) (hα : 0 < α) (hPE : IsPersistentlyExcitingWith ψ S α β) :
    ∃ c > (0 : ℝ), ∀ {k : ℕ}, S + 1 ≤ k →
      c • (1 : Matrix m m ℝ) ≤ rlsCovInv ψ T lam P_init k := by
  obtain ⟨c, hc, hle⟩ := exists_pos_smul_one_le_rlsGram hT hlam hα hPE
  refine ⟨c, hc, fun {k} hk ↦ (hle hk).trans ?_⟩
  rw [rlsCovInv_eq_smul_add_rlsGram, le_iff, add_sub_cancel_right]
  exact hP.inv.posSemidef.smul (pow_nonneg hlam.le k)

/-- For `k ≥ S + 1` under persistence of excitation and `y (k + 1) = rlsOutput ψ θ k`, `θ` is
the unique global minimizer of `rlsWeightedCost ψ y T lam k`. -/
theorem isMinOn_rlsWeightedCost_iff_eq_theta_of_posDef {ψ : ℕ → Matrix m n ℝ}
    {y : ℕ → (n → ℝ)} {θ : m → ℝ} (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k)
    {T : Matrix n n ℝ} {lam : ℝ} {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hlam : 0 < lam)
    (hα : 0 < α) (hPE : IsPersistentlyExcitingWith ψ S α β) {k : ℕ} (hk : S + 1 ≤ k)
    (ϑ : m → ℝ) :
    IsMinOn (rlsWeightedCost ψ y T lam k) Set.univ ϑ ↔ ϑ = θ :=
  isMinOn_iff_eq_of_eq_add_quad (posDef_rlsGram hT hlam hα hPE hk) θ ϑ fun w ↦ by
    rw [rlsWeightedCost_rlsOutput_eq_quad ψ hy,
      (rlsWeightedCost_rlsOutput_min_zero ψ hy hT hlam.le k).1, zero_add]

/-- Unregularized weighted least-squares parameter estimate
$(\sum_{i=0}^{k-1} \lambda^{k-1-i} \psi_i T^{-1} \psi_i^T)^{-1}
(\sum_{i=0}^{k-1} \lambda^{k-1-i} \psi_i T^{-1} y_{i+1})$. -/
noncomputable def rlsUnregEstimate (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    (T : Matrix n n ℝ) (lam : ℝ) (k : ℕ) : m → ℝ :=
  (rlsGram ψ T lam k)⁻¹ *ᵥ rlsUnregInfoVec ψ y T lam k

lemma rlsUnregEstimate_def (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    (T : Matrix n n ℝ) (lam : ℝ) (k : ℕ) :
    rlsUnregEstimate ψ y T lam k = (rlsGram ψ T lam k)⁻¹ *ᵥ rlsUnregInfoVec ψ y T lam k := by
  rfl

/-- Normal equation satisfied by `rlsUnregEstimate` when `k ≥ S + 1` under persistence of
excitation. -/
theorem rlsGram_mulVec_rlsUnregEstimate (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    {T : Matrix n n ℝ} {lam : ℝ} {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hlam : 0 < lam)
    (hα : 0 < α) (hPE : IsPersistentlyExcitingWith ψ S α β) {k : ℕ} (hk : S + 1 ≤ k) :
    rlsGram ψ T lam k *ᵥ rlsUnregEstimate ψ y T lam k = rlsUnregInfoVec ψ y T lam k := by
  rw [rlsUnregEstimate_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef (posDef_rlsGram hT hlam hα hPE hk)),
    one_mulVec]

/-- Completing the square for `rlsWeightedCost` around `rlsUnregEstimate` for `k ≥ S + 1` under
persistence of excitation. -/
theorem rlsWeightedCost_eq_add_quad_of_posDef (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    {T : Matrix n n ℝ} {lam : ℝ} {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hlam : 0 < lam)
    (hα : 0 < α) (hPE : IsPersistentlyExcitingWith ψ S α β) {k : ℕ} (hk : S + 1 ≤ k)
    (ϑ : m → ℝ) :
    rlsWeightedCost ψ y T lam k ϑ =
      rlsWeightedCost ψ y T lam k (rlsUnregEstimate ψ y T lam k) +
        (ϑ - rlsUnregEstimate ψ y T lam k) ⬝ᵥ
          (rlsGram ψ T lam k *ᵥ (ϑ - rlsUnregEstimate ψ y T lam k)) := by
  set est := rlsUnregEstimate ψ y T lam k
  set G := rlsGram ψ T lam k
  have hG : G.IsHermitian := (posDef_rlsGram hT hlam hα hPE hk).isHermitian
  have hGest : G *ᵥ est = rlsUnregInfoVec ψ y T lam k :=
    rlsGram_mulVec_rlsUnregEstimate ψ y hT hlam hα hPE hk
  rw [rlsWeightedCost_eq_quad_form ψ y lam hT k ϑ,
    rlsWeightedCost_eq_quad_form ψ y lam hT k est, sub_dotProduct_mulVec_sub hG ϑ est, hGest]
  ring

/-- For general output sequences `y`, `rlsUnregEstimate` is the unique global minimizer of
`rlsWeightedCost` whenever `k ≥ S + 1` under persistence of excitation. -/
theorem isMinOn_rlsWeightedCost_iff_eq_rlsUnregEstimate (ψ : ℕ → Matrix m n ℝ) (y : ℕ → (n → ℝ))
    {T : Matrix n n ℝ} {lam : ℝ} {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hlam : 0 < lam)
    (hα : 0 < α) (hPE : IsPersistentlyExcitingWith ψ S α β) {k : ℕ} (hk : S + 1 ≤ k)
    (ϑ : m → ℝ) :
    IsMinOn (rlsWeightedCost ψ y T lam k) Set.univ ϑ ↔ ϑ = rlsUnregEstimate ψ y T lam k :=
  isMinOn_iff_eq_of_eq_add_quad (posDef_rlsGram hT hlam hα hPE hk) _ ϑ
    (rlsWeightedCost_eq_add_quad_of_posDef ψ y hT hlam hα hPE hk)

/-- For any output sequence satisfying `y (k + 1) = rlsOutput ψ θ k`, `rlsUnregEstimate` equals
`θ` for all $k \ge S + 1$ under persistence of excitation. -/
theorem rlsUnregEstimate_rlsOutput_eq (ψ : ℕ → Matrix m n ℝ) {y : ℕ → (n → ℝ)}
    {θ : m → ℝ} (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) {T : Matrix n n ℝ} {lam : ℝ}
    {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hlam : 0 < lam) (hα : 0 < α)
    (hPE : IsPersistentlyExcitingWith ψ S α β) {k : ℕ} (hk : S + 1 ≤ k) :
    rlsUnregEstimate ψ y T lam k = θ :=
  ((isMinOn_rlsWeightedCost_iff_eq_rlsUnregEstimate ψ y hT hlam hα hPE hk θ).mp
    (isMinOn_rlsWeightedCost_rlsOutput_theta ψ hy hT hlam.le k)).symm

/-- Exact discrepancy identity between the regularized RLSFF estimate `rlsEstimate` and the
unregularized least-squares minimizer `rlsUnregEstimate` for general outputs `y`. -/
theorem rlsCovInv_mulVec_rlsEstimate_sub_rlsUnregEstimate (ψ : ℕ → Matrix m n ℝ)
    (y : ℕ → (n → ℝ)) {T : Matrix n n ℝ} {lam : ℝ} {P_init : Matrix m m ℝ} (θ₀ : m → ℝ)
    {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (hα : 0 < α)
    (hPE : IsPersistentlyExcitingWith ψ S α β) {k : ℕ} (hk : S + 1 ≤ k) :
    rlsCovInv ψ T lam P_init k *ᵥ
        (rlsEstimate ψ y T lam P_init θ₀ k - rlsUnregEstimate ψ y T lam k) =
      lam ^ k • (P_init⁻¹ *ᵥ (θ₀ - rlsUnregEstimate ψ y T lam k)) := by
  rw [mulVec_sub, rlsCovInv_mulVec_rlsEstimate ψ y T lam P_init θ₀ hT hP hlam k,
    rlsInfoVec_eq_smul_add_rlsUnregInfoVec, rlsCovInv_eq_smul_add_rlsGram, add_mulVec,
    rlsGram_mulVec_rlsUnregEstimate ψ y hT hlam hα hPE hk, smul_mulVec,
    add_sub_add_right_eq_sub, ← smul_sub, ← mulVec_sub]

/-- Squared-Euclidean $O(\lambda^{2k})$ bound on the discrepancy between `rlsEstimate` and
`rlsUnregEstimate` for general outputs `y` under persistence of excitation. -/
theorem dotProduct_self_rlsEstimate_sub_rlsUnregEstimate_le (ψ : ℕ → Matrix m n ℝ)
    (y : ℕ → (n → ℝ)) {T : Matrix n n ℝ} {lam : ℝ} {P_init : Matrix m m ℝ} (θ₀ : m → ℝ)
    {S : ℕ} {α β : ℝ} (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (hα : 0 < α)
    (hPE : IsPersistentlyExcitingWith ψ S α β) :
    ∃ C > (0 : ℝ), ∀ {k : ℕ}, S + 1 ≤ k →
      let d := rlsEstimate ψ y T lam P_init θ₀ k - rlsUnregEstimate ψ y T lam k
      let v := θ₀ - rlsUnregEstimate ψ y T lam k
      d ⬝ᵥ d ≤ C * (lam ^ (2 * k)) * (v ⬝ᵥ v) := by
  obtain ⟨c, hc, hQ⟩ := exists_pos_smul_one_le_rlsCovInv (P_init := P_init) hT hP hlam hα hPE
  have hPinv2 : (P_init⁻¹ * P_init⁻¹).PosDef := by
    have h := PosDef.one.mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_iff_isUnit.mpr hP.inv.isUnit)
    simpa only [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial,
      hP.inv.isHermitian.isSymm.eq] using h
  obtain ⟨M, hM, hPinv⟩ := exists_le_pos_smul_one_of_posDef hPinv2
  refine ⟨M / c ^ 2, div_pos hM (sq_pos_of_pos hc), fun {k} hk ↦ ?_⟩
  dsimp only
  set d := rlsEstimate ψ y T lam P_init θ₀ k - rlsUnregEstimate ψ y T lam k
  set v := θ₀ - rlsUnregEstimate ψ y T lam k
  have h1 := dotProduct_self_le_of_smul_one_le hc (hQ hk) d _
    (rlsCovInv_mulVec_rlsEstimate_sub_rlsUnregEstimate ψ y θ₀ hT hP hlam hα hPE hk)
  have hw : (lam ^ k • (P_init⁻¹ *ᵥ v)) ⬝ᵥ (lam ^ k • (P_init⁻¹ *ᵥ v)) =
      lam ^ (2 * k) * ((P_init⁻¹ *ᵥ v) ⬝ᵥ (P_init⁻¹ *ᵥ v)) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_add,
      ← two_mul]
  have hPbound : (P_init⁻¹ *ᵥ v) ⬝ᵥ (P_init⁻¹ *ᵥ v) ≤ M * (v ⬝ᵥ v) := by
    have hpsd := (le_iff.mp hPinv).dotProduct_mulVec_nonneg v
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hpsd
    have hsym : (P_init⁻¹ *ᵥ v) ⬝ᵥ (P_init⁻¹ *ᵥ v) =
        v ⬝ᵥ ((P_init⁻¹ * P_init⁻¹) *ᵥ v) := by
      nth_rw 1 [← hP.inv.isHermitian.isSymm.eq]
      rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]
    exact hsym.le.trans hpsd
  rw [hw] at h1
  have h2 : d ⬝ᵥ d * c ^ 2 ≤ lam ^ (2 * k) * (M * (v ⬝ᵥ v)) := by
    nlinarith [h1.trans (mul_le_mul_of_nonneg_left hPbound (pow_nonneg hlam.le _))]
  calc
    d ⬝ᵥ d ≤ (lam ^ (2 * k) * (M * (v ⬝ᵥ v))) / c ^ 2 := (le_div_iff₀ (sq_pos_of_pos hc)).mpr h2
    _ = M / c ^ 2 * lam ^ (2 * k) * (v ⬝ᵥ v) := by ring

/-- Exact normal-equations identity $P_{k-1}^{-1} \tilde\theta_k = \lambda^k P_{-1}^{-1}
\tilde\theta_0$ in the noiseless linear model `y (k + 1) = rlsOutput ψ θ k`. -/
theorem rlsCovInv_mulVec_rlsError_rlsOutput (ψ : ℕ → Matrix m n ℝ) {y : ℕ → (n → ℝ)}
    {θ : m → ℝ} (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) (θ₀ : m → ℝ)
    {T : Matrix n n ℝ} {lam : ℝ} {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef)
    (hlam : 0 < lam) (k : ℕ) :
    rlsCovInv ψ T lam P_init k *ᵥ rlsError ψ y T lam P_init θ θ₀ k =
      lam ^ k • (P_init⁻¹ *ᵥ (θ - θ₀)) := by
  rw [rlsError_apply, mulVec_sub, rlsCovInv_mulVec_rlsEstimate ψ y T lam P_init θ₀ hT hP hlam k,
    rlsCovInv_eq_smul_add_rlsGram, rlsInfoVec_eq_smul_add_rlsUnregInfoVec, add_mulVec,
    smul_mulVec]
  have hgram : rlsGram ψ T lam k *ᵥ θ = rlsUnregInfoVec ψ y T lam k := by
    rw [rlsGram_def, rlsUnregInfoVec_def, sum_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mulVec, ← mulVec_mulVec, ← rlsOutput_apply ψ θ i, ← hy i]
  rw [hgram, add_sub_add_right_eq_sub, ← smul_sub, ← mulVec_sub]

/-- Exact closed-form expression $\tilde\theta_k = \lambda^k P_{k-1} P_{-1}^{-1} \tilde\theta_0$
for the estimation error in the noiseless linear model `y (k + 1) = rlsOutput ψ θ k`. -/
theorem rlsError_rlsOutput_eq (ψ : ℕ → Matrix m n ℝ) {y : ℕ → (n → ℝ)}
    {θ : m → ℝ} (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) (θ₀ : m → ℝ)
    {T : Matrix n n ℝ} {lam : ℝ} {P_init : Matrix m m ℝ} (hT : T.PosDef) (hP : P_init.PosDef)
    (hlam : 0 < lam) (k : ℕ) :
    rlsError ψ y T lam P_init θ θ₀ k =
      lam ^ k • (rlsCovPrev ψ T lam P_init k *ᵥ (P_init⁻¹ *ᵥ (θ - θ₀))) := by
  rw [← mulVec_smul, ← rlsCovInv_mulVec_rlsError_rlsOutput ψ hy θ₀ hT hP hlam k, mulVec_mulVec,
    rlsCovPrev_mul_rlsCovInv hT hP hlam k, one_mulVec]

/-- Exponential decay bound on the squared Euclidean norm of `rlsError` in the noiseless linear
model `y (k + 1) = rlsOutput ψ θ k` under persistence of excitation. -/
theorem dotProduct_self_rlsError_rlsOutput_le {ψ : ℕ → Matrix m n ℝ} {y : ℕ → (n → ℝ)}
    {θ : m → ℝ} (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) (θ₀ : m → ℝ)
    {T : Matrix n n ℝ} {lam : ℝ} {P_init : Matrix m m ℝ} {S : ℕ} {α β : ℝ}
    (hT : T.PosDef) (hP : P_init.PosDef) (hlam : 0 < lam) (hα : 0 < α)
    (hPE : IsPersistentlyExcitingWith ψ S α β) :
    ∃ C > (0 : ℝ), ∀ {k : ℕ}, S + 1 ≤ k →
      let e := rlsError ψ y T lam P_init θ θ₀ k
      e ⬝ᵥ e ≤ C * (lam ^ (2 * k)) * ((P_init⁻¹ *ᵥ (θ - θ₀)) ⬝ᵥ (P_init⁻¹ *ᵥ (θ - θ₀))) := by
  obtain ⟨c, hc, hQ⟩ := exists_pos_smul_one_le_rlsCovInv (P_init := P_init) hT hP hlam hα hPE
  refine ⟨c⁻¹ ^ 2, sq_pos_of_pos (inv_pos.mpr hc), fun {k} hk ↦ ?_⟩
  dsimp only
  set e := rlsError ψ y T lam P_init θ θ₀ k
  set w := P_init⁻¹ *ᵥ (θ - θ₀)
  have h1 := dotProduct_self_le_of_smul_one_le hc (hQ hk) e (lam ^ k • w)
    (rlsCovInv_mulVec_rlsError_rlsOutput ψ hy θ₀ hT hP hlam k)
  have hw : (lam ^ k • w) ⬝ᵥ (lam ^ k • w) = lam ^ (2 * k) * (w ⬝ᵥ w) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_add,
      ← two_mul]
  rw [hw] at h1
  have h1' : e ⬝ᵥ e * c ^ 2 ≤ lam ^ (2 * k) * (w ⬝ᵥ w) := by linarith
  calc
    e ⬝ᵥ e ≤ (lam ^ (2 * k) * (w ⬝ᵥ w)) / c ^ 2 := (le_div_iff₀ (sq_pos_of_pos hc)).mpr h1'
    _ = c⁻¹ ^ 2 * lam ^ (2 * k) * (w ⬝ᵥ w) := by rw [div_eq_mul_inv, inv_pow]; ring

/-- Asymptotic convergence of `rlsEstimate` to `θ` in the noiseless linear model
`y (k + 1) = rlsOutput ψ θ k` under persistence of excitation (`0 < lam < 1`). -/
theorem tendsto_rlsEstimate_rlsOutput {ψ : ℕ → Matrix m n ℝ} {y : ℕ → (n → ℝ)}
    {T : Matrix n n ℝ} {lam : ℝ} {P_init : Matrix m m ℝ} {θ : m → ℝ}
    (hy : ∀ k, y (k + 1) = rlsOutput ψ θ k) (θ₀ : m → ℝ)
    (hT : T.PosDef) (hP : P_init.PosDef) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hPE : IsPersistentlyExciting ψ) :
    Filter.Tendsto (rlsEstimate ψ y T lam P_init θ₀) Filter.atTop (nhds θ) := by
  rcases (isPersistentlyExciting_iff ψ).mp hPE with ⟨S, α, hα, β, _, hPEwith⟩
  obtain ⟨C, _, hbound⟩ := dotProduct_self_rlsError_rlsOutput_le hy θ₀ hT hP hlam0 hα hPEwith
  set w := P_init⁻¹ *ᵥ (θ - θ₀)
  have herr : Filter.Tendsto (rlsError ψ y T lam P_init θ θ₀) Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hpow : Filter.Tendsto (fun k : ℕ ↦ C * (lam ^ (2 * k)) * (w ⬝ᵥ w))
        Filter.atTop (nhds 0) := by
      have hlam2 : lam ^ 2 < 1 := by nlinarith
      have hpow0 : Filter.Tendsto (fun k : ℕ ↦ (lam ^ 2) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg lam) hlam2
      simpa only [pow_mul, mul_zero, zero_mul] using
        (tendsto_const_nhds.mul hpow0).mul tendsto_const_nhds
    have hsq0 : Filter.Tendsto
        (fun k : ℕ ↦ (rlsError ψ y T lam P_init θ θ₀ k i) ^ 2) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
        (Filter.Eventually.of_forall fun k ↦ sq_nonneg _) ?_
      rw [Filter.eventually_atTop]
      refine ⟨S + 1, fun k hk ↦ ?_⟩
      have hsingle : (rlsError ψ y T lam P_init θ θ₀ k i) ^ 2 ≤
          rlsError ψ y T lam P_init θ θ₀ k ⬝ᵥ rlsError ψ y T lam P_init θ θ₀ k := by
        rw [dotProduct, sq]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      exact hsingle.trans (hbound hk)
    have hnorm : Filter.Tendsto (fun k : ℕ ↦ ‖rlsError ψ y T lam P_init θ θ₀ k i‖)
        Filter.atTop (nhds 0) := by
      simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsq0.sqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hsub : rlsEstimate ψ y T lam P_init θ₀ =
      fun k ↦ θ - rlsError ψ y T lam P_init θ θ₀ k := by
    funext k
    rw [rlsError_apply, sub_sub_cancel]
  rw [hsub]
  simpa only [sub_zero] using tendsto_const_nhds.sub herr

end PersistenceAndLemma1

end Papers.arxiv_2003_07334
